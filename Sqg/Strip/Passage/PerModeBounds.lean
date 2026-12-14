/-
`sqg.tex`, Section 9 (`s:passage`, §§9.1–9.6, lines 1620–1880):
Per-mode `H1D S.P.lo S.P.hi j` passage solvers on `[D.s₀, D.s_e]` for all low frequencies
`0 ≤ k ≤ 3/2` and arbitrary bounded `AEStronglyMeasurable` forcing `F`:
1. `L¹` mild-ODE stability (`linear_banach_ode_L1_stability`), dense `L¹` extension of
   linear solvers from `ContinuousOn` (`L1_extend_from_continuousOn`), and measurable-forcing
   vertical `H^j(E)` recovery (`graph_vertical_recovery_bound_measurable`).
2. Mode-0 solver (`mode_zero_graph_solver`) and very-small-`k` (`0 < k ≤ Q^{-3010}`) skew-cancelled
   pair bound & graph solver (`very_small_k_pair_bound`, `very_small_k_graph_solver`).
3. Frozen growing-mode linear functional `frozenGrowCoord` (exact left eigenvector of
   `pairOp(κ_f, 0)` with eigenvalue `S.sigma κ_f 0`, logarithmic operator norm), isometric
   rotation `rotPairCLM`, and `H1D.inclCLM`-consistent eigenlift (`eigenLiftPair_H1D`).
-/
import Sqg.Strip.Passage.PairPassageMain
import Sqg.Strip.Passage.GraphModeOp

open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace SQG.PassageAux

/-! ### Part 1: `L¹` ODE stability, dense `L¹` extension, and measurable vertical recovery -/

/-- Fast `AEStronglyMeasurable` on `Icc a b` from `ContinuousOn` (uses `ℝ`'s second-countability
directly without searching for second-countability of the codomain `E`). -/
lemma continuousOn_aestronglyMeasurable_Icc {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] {a b : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) : AEStronglyMeasurable f (volume.restrict (Icc a b)) :=
  @ContinuousOn.aestronglyMeasurable ℝ E _ _ _ (secondCountableTopologyEither_of_left ℝ E) _ _ f (Icc a b) volume hf measurableSet_Icc

/-- Helper: `τ ↦ ‖f τ‖ / wt τ` is `AEStronglyMeasurable` on `Icc a b` when `f` is `AEStronglyMeasurable`
and `wt` is continuous and positive on `Icc a b`. -/
lemma aestronglyMeasurable_norm_div_Icc {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {f : ℝ → E} {wt : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (hwt_cont : ContinuousOn wt (Icc a b)) (hwt_pos : ∀ τ ∈ Icc a b, 0 < wt τ) :
    AEStronglyMeasurable (fun τ => ‖f τ‖ / wt τ) (volume.restrict (Icc a b)) := by
  refine (hf.norm.mul (continuousOn_aestronglyMeasurable_Icc
    (hwt_cont.inv₀ fun τ hτ => (hwt_pos τ hτ).ne'))).congr ?_
  exact ae_of_all _ fun τ => (div_eq_mul_inv ‖f τ‖ (wt τ)).symm

/-- **Two-sided `L¹` stability for linear Banach-space mild ODEs**:
if `y₁, y₂ : C(Icc a b, E)` solve `y_i(t) = y_{0i} + ∫_{t₀}^t (A τ (y_i τ) + F_i τ)` with
the same strongly measurable bounded operator family `‖A τ‖ ≤ M_A` and bounded strongly
measurable forcings `F₁, F₂`, then for all `t ∈ Icc a b`:
`‖y₁ t - y₂ t‖ ≤ 2 * exp ((2 * M_A + 1) * (b - a)) * (‖y₀₁ - y₀₂‖ + ∫ τ in a..b, ‖F₁ τ - F₂ τ‖)`. -/
theorem linear_banach_ode_L1_stability {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t₀ M_A M_F : ℝ} (hab : a ≤ b) (ht₀ : t₀ ∈ Icc a b) (hMA : 0 ≤ M_A) (_hMF : 0 ≤ M_F)
    (A : ℝ → (E →L[ℝ] E)) (F₁ F₂ : ℝ → E)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hF₁_meas : AEStronglyMeasurable F₁ (volume.restrict (Icc a b)))
    (hF₂_meas : AEStronglyMeasurable F₂ (volume.restrict (Icc a b)))
    (hA_bd : ∀ τ ∈ Icc a b, ‖A τ‖ ≤ M_A)
    (hF₁_bd : ∀ τ ∈ Icc a b, ‖F₁ τ‖ ≤ M_F)
    (hF₂_bd : ∀ τ ∈ Icc a b, ‖F₂ τ‖ ≤ M_F)
    (y₀₁ y₀₂ : E) (y₁ y₂ : C(Icc a b, E))
    (hy₁ : ∀ t : Icc a b, y₁ t = y₀₁ + ∫ τ in t₀..(t : ℝ), (A τ (y₁ (Set.projIcc a b hab τ)) + F₁ τ))
    (hy₂ : ∀ t : Icc a b, y₂ t = y₀₂ + ∫ τ in t₀..(t : ℝ), (A τ (y₂ (Set.projIcc a b hab τ)) + F₂ τ)) :
    ∀ t : Icc a b,
      ‖y₁ t - y₂ t‖ ≤
        2 * exp ((2 * M_A + 1) * (b - a)) * (‖y₀₁ - y₀₂‖ + ∫ τ in a..b, ‖F₁ τ - F₂ τ‖) := by
  set lam : ℝ := 2 * M_A + 1
  have hlam_pos : 0 < lam := by positivity
  let proj := Set.projIcc a b hab
  have hint_rhs : ∀ (y : C(Icc a b, E)) (F : ℝ → E),
      AEStronglyMeasurable F (volume.restrict (Icc a b)) → (∀ τ ∈ Icc a b, ‖F τ‖ ≤ M_F) →
      ∀ s₁ s₂ : ℝ, s₁ ∈ Icc a b → s₂ ∈ Icc a b →
        IntervalIntegrable (fun τ => A τ (y (proj τ)) + F τ) volume s₁ s₂ := by
    intro y F hFm hFb s₁ s₂ hs₁ hs₂
    have hsub : uIcc s₁ s₂ ⊆ Icc a b := uIcc_subset_Icc hs₁ hs₂
    have hAz_m : AEStronglyMeasurable (fun τ => A τ (y (proj τ))) (volume.restrict (Icc a b)) :=
      (isBoundedBilinearMap_apply.continuous).comp_aestronglyMeasurable
        (hA_meas.prodMk (y.continuous.comp continuous_projIcc).aestronglyMeasurable)
    have hAz_int : IntegrableOn (fun τ => A τ (y (proj τ))) (Icc a b) volume := by
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_A * ‖y‖)).mono' hAz_m ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      exact ((A τ).le_opNorm _).trans (mul_le_mul (hA_bd τ hτ) (ContinuousMap.norm_coe_le_norm y _) (norm_nonneg _) hMA)
    have hF_int : IntegrableOn F (Icc a b) volume := by
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_F)).mono' hFm ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact hFb τ hτ
    exact (intervalIntegrable_iff.2 ((hAz_int.add hF_int).mono_set (Ioc_subset_Icc_self.trans hsub)))
  have hFdiff_int_Icc : IntegrableOn (fun τ => ‖F₁ τ - F₂ τ‖) (Icc a b) volume := by
    refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := 2 * M_F)).mono'
      (hF₁_meas.sub hF₂_meas).norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    calc ‖F₁ τ - F₂ τ‖ ≤ ‖F₁ τ‖ + ‖F₂ τ‖ := norm_sub_le _ _
      _ ≤ M_F + M_F := add_le_add (hF₁_bd τ hτ) (hF₂_bd τ hτ)
      _ = 2 * M_F := by ring
  have hFdiff_ii : ∀ s₁ s₂, s₁ ∈ Icc a b → s₂ ∈ Icc a b →
      IntervalIntegrable (fun τ => ‖F₁ τ - F₂ τ‖) volume s₁ s₂ := fun s₁ s₂ hs₁ hs₂ => by
    rw [intervalIntegrable_iff]
    exact hFdiff_int_Icc.mono_set (Ioc_subset_Icc_self.trans (uIcc_subset_Icc hs₁ hs₂))
  let g : C(Icc a b, E) :=
    ⟨fun t => exp (-(lam * |(t : ℝ) - t₀|)) • (y₁ t - y₂ t),
      (continuous_exp.comp (continuous_const.mul ((continuous_subtypeVal.sub continuous_const).abs)).neg).smul
        (y₁.continuous.sub y₂.continuous)⟩
  set R : ℝ := ‖y₀₁ - y₀₂‖ + ∫ τ in a..b, ‖F₁ τ - F₂ τ‖
  have hR_nn : 0 ≤ R := add_nonneg (norm_nonneg _)
    (intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _)
  have hg_le : ‖g‖ ≤ R + (1 / 2 : ℝ) * ‖g‖ := by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
    change ‖exp (-(lam * |(t : ℝ) - t₀|)) • (y₁ t - y₂ t)‖ ≤ R + (1 / 2 : ℝ) * ‖g‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    have hsub : y₁ t - y₂ t = (y₀₁ - y₀₂) + ∫ τ in t₀..(t : ℝ),
        ((A τ (y₁ (proj τ)) + F₁ τ) - (A τ (y₂ (proj τ)) + F₂ τ)) := by
      have h1 : y₁ t = y₀₁ + ∫ τ in t₀..(t : ℝ), (A τ (y₁ (proj τ)) + F₁ τ) := hy₁ t
      have h2 : y₂ t = y₀₂ + ∫ τ in t₀..(t : ℝ), (A τ (y₂ (proj τ)) + F₂ τ) := hy₂ t
      rw [h1, h2, add_sub_add_comm, ← intervalIntegral.integral_sub (hint_rhs y₁ F₁ hF₁_meas hF₁_bd t₀ t ht₀ t.2)
        (hint_rhs y₂ F₂ hF₂_meas hF₂_bd t₀ t ht₀ t.2)]
    rw [hsub]
    have hexp_le1 : exp (-(lam * |(t : ℝ) - t₀|)) ≤ 1 :=
      exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hlam_pos.le (abs_nonneg _)))
    have hbd_int : ∀ τ ∈ uIcc t₀ (t : ℝ),
        ‖(A τ (y₁ (proj τ)) + F₁ τ) - (A τ (y₂ (proj τ)) + F₂ τ)‖ ≤
          ‖F₁ τ - F₂ τ‖ + (M_A * ‖g‖) * exp (lam * |τ - t₀|) := fun τ hτ => by
      have hτ_Icc : τ ∈ Icc a b := (uIcc_subset_Icc ht₀ t.2) hτ
      have hp_val : (proj τ : ℝ) = τ := by simp [proj, Set.projIcc_of_mem hab hτ_Icc]
      have hdecomp : (A τ (y₁ (proj τ)) + F₁ τ) - (A τ (y₂ (proj τ)) + F₂ τ) =
          (F₁ τ - F₂ τ) + A τ (y₁ (proj τ) - y₂ (proj τ)) := by rw [map_sub]; abel
      rw [hdecomp]
      have hy_diff : ‖y₁ (proj τ) - y₂ (proj τ)‖ ≤ ‖g‖ * exp (lam * |τ - t₀|) := by
        have hgp := ContinuousMap.norm_coe_le_norm g (proj τ)
        change ‖exp (-(lam * |(proj τ : ℝ) - t₀|)) • (y₁ (proj τ) - y₂ (proj τ))‖ ≤ ‖g‖ at hgp
        rw [hp_val, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)] at hgp
        have hmul := mul_le_mul_of_nonneg_right hgp (exp_pos (lam * |τ - t₀|)).le
        have hcan : exp (-(lam * |τ - t₀|)) * ‖y₁ (proj τ) - y₂ (proj τ)‖ * exp (lam * |τ - t₀|) =
            ‖y₁ (proj τ) - y₂ (proj τ)‖ := by
          calc _ = (exp (-(lam * |τ - t₀|)) * exp (lam * |τ - t₀|)) * ‖y₁ (proj τ) - y₂ (proj τ)‖ := by ring
            _ = 1 * ‖y₁ (proj τ) - y₂ (proj τ)‖ := by rw [← exp_add, neg_add_cancel, exp_zero]
            _ = _ := one_mul _
        linarith
      calc ‖(F₁ τ - F₂ τ) + A τ (y₁ (proj τ) - y₂ (proj τ))‖
          ≤ ‖F₁ τ - F₂ τ‖ + ‖A τ (y₁ (proj τ) - y₂ (proj τ))‖ := norm_add_le _ _
        _ ≤ ‖F₁ τ - F₂ τ‖ + ‖A τ‖ * ‖y₁ (proj τ) - y₂ (proj τ)‖ :=
            add_le_add le_rfl (ContinuousLinearMap.le_opNorm _ _)
        _ ≤ ‖F₁ τ - F₂ τ‖ + M_A * (‖g‖ * exp (lam * |τ - t₀|)) :=
            add_le_add le_rfl (mul_le_mul (hA_bd τ hτ_Icc) hy_diff (norm_nonneg _) hMA)
        _ = ‖F₁ τ - F₂ τ‖ + (M_A * ‖g‖) * exp (lam * |τ - t₀|) := by ring
    have hint_e : IntervalIntegrable (fun τ => (M_A * ‖g‖) * exp (lam * |τ - t₀|)) volume t₀ t :=
      (continuous_const.mul (continuous_exp.comp
        (continuous_const.mul ((continuous_id.sub continuous_const).abs)))).intervalIntegrable _ _
    have hint_F_sub : ∀ s₁ s₂ : ℝ, a ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ b →
        (∫ τ in s₁..s₂, ‖F₁ τ - F₂ τ‖) ≤ ∫ τ in a..b, ‖F₁ τ - F₂ τ‖ := fun s₁ s₂ h1 h12 h2 => by
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals
        (hFdiff_ii a s₁ (left_mem_Icc.2 hab) ⟨h1, h12.trans h2⟩)
        (hFdiff_ii s₁ s₂ ⟨h1, h12.trans h2⟩ ⟨h1.trans h12, h2⟩)
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals
        (hFdiff_ii a s₂ (left_mem_Icc.2 hab) ⟨h1.trans h12, h2⟩)
        (hFdiff_ii s₂ b ⟨h1.trans h12, h2⟩ (right_mem_Icc.2 hab))
      have hnn1 : 0 ≤ ∫ τ in a..s₁, ‖F₁ τ - F₂ τ‖ :=
        intervalIntegral.integral_nonneg h1 fun _ _ => norm_nonneg _
      have hnn2 : 0 ≤ ∫ τ in s₂..b, ‖F₁ τ - F₂ τ‖ :=
        intervalIntegral.integral_nonneg h2 fun _ _ => norm_nonneg _
      linarith
    have hint_norm : ‖∫ τ in t₀..(t : ℝ),
          ((A τ (y₁ (proj τ)) + F₁ τ) - (A τ (y₂ (proj τ)) + F₂ τ))‖ ≤
        (∫ τ in a..b, ‖F₁ τ - F₂ τ‖) +
          (M_A * ‖g‖) * |∫ τ in t₀..(t : ℝ), exp (lam * |τ - t₀|)| := by
      rcases le_total t₀ t with hle | hle
      · have hni := intervalIntegral.norm_integral_le_of_norm_le hle
          (Filter.Eventually.of_forall fun τ hτ => hbd_int τ (by rw [uIcc_of_le hle]; exact Ioc_subset_Icc_self hτ))
          ((hFdiff_ii t₀ t ht₀ t.2).add hint_e)
        rw [intervalIntegral.integral_add (hFdiff_ii t₀ t ht₀ t.2) hint_e,
          intervalIntegral.integral_const_mul] at hni
        have hpos_int : 0 ≤ ∫ τ in t₀..(t : ℝ), exp (lam * |τ - t₀|) :=
          intervalIntegral.integral_nonneg hle fun _ _ => (exp_pos _).le
        rw [abs_of_nonneg hpos_int]
        exact hni.trans (add_le_add (hint_F_sub t₀ t ht₀.1 hle t.2.2) le_rfl)
      · rw [intervalIntegral.integral_symm, norm_neg]
        have hni := intervalIntegral.norm_integral_le_of_norm_le hle
          (Filter.Eventually.of_forall fun τ hτ => hbd_int τ (by rw [uIcc_comm, uIcc_of_le hle]; exact Ioc_subset_Icc_self hτ))
          ((hFdiff_ii t₀ t ht₀ t.2).add hint_e).symm
        rw [intervalIntegral.integral_add (hFdiff_ii t t₀ t.2 ht₀) hint_e.symm,
          intervalIntegral.integral_const_mul] at hni
        have hpos_int : 0 ≤ ∫ τ in (t : ℝ)..t₀, exp (lam * |τ - t₀|) :=
          intervalIntegral.integral_nonneg hle fun _ _ => (exp_pos _).le
        have hrhs : |∫ τ in t₀..(t : ℝ), exp (lam * |τ - t₀|)| = ∫ τ in (t : ℝ)..t₀, exp (lam * |τ - t₀|) := by
          rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonneg hpos_int]
        rw [hrhs]
        exact hni.trans (add_le_add (hint_F_sub t t₀ t.2.1 hle ht₀.2) le_rfl)
    have hbi := bielecki_exp_integral_le (t₀ := t₀) (t := (t : ℝ)) hlam_pos
    have hMA_le : M_A / lam ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hlam_pos two_pos]; dsimp only [lam]; linarith
    calc exp (-(lam * |(t : ℝ) - t₀|)) *
          ‖(y₀₁ - y₀₂) + ∫ τ in t₀..(t : ℝ),
            ((A τ (y₁ (proj τ)) + F₁ τ) - (A τ (y₂ (proj τ)) + F₂ τ))‖
        ≤ exp (-(lam * |(t : ℝ) - t₀|)) *
          (‖y₀₁ - y₀₂‖ + ((∫ τ in a..b, ‖F₁ τ - F₂ τ‖) +
            (M_A * ‖g‖) * |∫ τ in t₀..(t : ℝ), exp (lam * |τ - t₀|)|)) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl hint_norm)) (exp_pos _).le
      _ = exp (-(lam * |(t : ℝ) - t₀|)) * R +
          (M_A * ‖g‖) * (exp (-(lam * |(t : ℝ) - t₀|)) * |∫ τ in t₀..(t : ℝ), exp (lam * |τ - t₀|)|) := by
          dsimp only [R]; ring
      _ ≤ 1 * R + (M_A * ‖g‖) * (1 / lam) :=
          add_le_add (mul_le_mul_of_nonneg_right hexp_le1 hR_nn)
            (mul_le_mul_of_nonneg_left hbi (mul_nonneg hMA (norm_nonneg _)))
      _ = R + (M_A / lam) * ‖g‖ := by ring
      _ ≤ R + (1 / 2 : ℝ) * ‖g‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hMA_le (norm_nonneg _))
  have hg_bd : ‖g‖ ≤ 2 * R := by linarith
  intro t
  have hgt : exp (-(lam * |(t : ℝ) - t₀|)) * ‖y₁ t - y₂ t‖ ≤ ‖g‖ := by
    have := ContinuousMap.norm_coe_le_norm g t
    change ‖exp (-(lam * |(t : ℝ) - t₀|)) • (y₁ t - y₂ t)‖ ≤ ‖g‖ at this
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)] at this
  have hdist_t : |(t : ℝ) - t₀| ≤ b - a := by
    rw [abs_le]; constructor <;> linarith [t.2.1, t.2.2, ht₀.1, ht₀.2]
  have hexp_mono : exp (lam * |(t : ℝ) - t₀|) ≤ exp (lam * (b - a)) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_left hdist_t hlam_pos.le)
  have hmul := mul_le_mul_of_nonneg_right hgt (exp_pos (lam * |(t : ℝ) - t₀|)).le
  have hcan : exp (-(lam * |(t : ℝ) - t₀|)) * ‖y₁ t - y₂ t‖ * exp (lam * |(t : ℝ) - t₀|) = ‖y₁ t - y₂ t‖ := by
    calc _ = (exp (-(lam * |(t : ℝ) - t₀|)) * exp (lam * |(t : ℝ) - t₀|)) * ‖y₁ t - y₂ t‖ := by ring
      _ = 1 * ‖y₁ t - y₂ t‖ := by rw [← exp_add, neg_add_cancel, exp_zero]
      _ = _ := one_mul _
  calc ‖y₁ t - y₂ t‖ ≤ ‖g‖ * exp (lam * |(t : ℝ) - t₀|) := by linarith
    _ ≤ (2 * R) * exp (lam * (b - a)) := mul_le_mul hg_bd hexp_mono (exp_pos _).le (by positivity)
    _ = 2 * exp (lam * (b - a)) * R := by ring

/-- Helper: `L¹` norm on `volume.restrict (Icc a b)` equals `∫ τ in a..b, ‖x τ‖`. -/
lemma L1_Icc_norm_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) (x : Lp E 1 (volume.restrict (Icc a b))) :
    ‖x‖ = ∫ τ in a..b, ‖(x : ℝ → E) τ‖ := by
  rw [L1.norm_eq_integral_norm x, intervalIntegral.integral_of_le hab,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]

/-- Helper: for any bounded strongly measurable `f : ℝ → E` on `Icc a b`, `MemLp f 1 (volume.restrict (Icc a b))`. -/
lemma memLp_one_Icc_of_bdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b M : ℝ} {f : ℝ → E}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (hf_bd : ∀ τ ∈ Icc a b, ‖f τ‖ ≤ M) :
    MemLp f 1 (volume.restrict (Icc a b)) := by
  have : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by simp [Real.volume_Icc]⟩
  refine MemLp.of_bound hf_meas M ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact hf_bd τ hτ

/-- Helper: approximate any `f ∈ MemLp 1 (volume.restrict (Icc a b))` in `L¹` by a globally
continuous function `g : ℝ → E`. -/
lemma exists_continuous_L1_approx_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) {f : ℝ → E}
    (hf : MemLp f 1 (volume.restrict (Icc a b))) :
    ∃ g : ℝ → E, Continuous g ∧ (∫ τ in a..b, ‖f τ - g τ‖) ≤ ε := by
  have hε_ne : ENNReal.ofReal ε ≠ 0 := by simp [hε]
  obtain ⟨g, _, hle, hg_cont, hg_mem⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le (by simp) hε_ne
  refine ⟨g, hg_cont, ?_⟩
  have hsub_mem : MemLp (f - g) 1 (volume.restrict (Icc a b)) := hf.sub hg_mem
  have hint_eq : (∫ τ in a..b, ‖f τ - g τ‖) = ‖hsub_mem.toLp (f - g)‖ := by
    rw [L1_Icc_norm_eq_intervalIntegral hab, intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo,
      ← MeasureTheory.integral_Icc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hsub_mem.coeFn_toLp] with τ hτ
    rw [hτ, Pi.sub_apply]
  rw [hint_eq, Lp.norm_toLp]
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal hε.le] at htoReal

/-- **Dense `L¹` extension of a linear solver from `ContinuousOn` functions to `Lp E 1 (Icc a b)`**:
given `T₀ : (ℝ → E) → F` linear on `{g | ContinuousOn g (Icc a b)}` with
`‖T₀ g‖ ≤ K * ∫ τ in a..b, ‖g τ‖`, produces a continuous linear map
`T : Lp E 1 (volume.restrict (Icc a b)) →L[ℝ] F` extending `T₀` on all `ContinuousOn` functions
and preserving any weighted `L¹` bound `ψ (T₀ g) ≤ C * ∫ τ in a..b, ‖g τ‖ / wt τ`! -/
theorem L1_extend_from_continuousOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (T₀ : (ℝ → E) → F)
    (hT₀_lin : ∀ (g₁ g₂ : ℝ → E) (t : ℝ),
      ContinuousOn g₁ (Icc a b) → ContinuousOn g₂ (Icc a b) →
      T₀ (fun τ => g₁ τ + t • g₂ τ) = T₀ g₁ + t • T₀ g₂)
    (hT₀_bd : ∀ g : ℝ → E, ContinuousOn g (Icc a b) → ‖T₀ g‖ ≤ K * ∫ τ in a..b, ‖g τ‖) :
    ∃ T : Lp E 1 (volume.restrict (Icc a b)) →L[ℝ] F,
      ‖T‖ ≤ K ∧
      (∀ (g : ℝ → E), ContinuousOn g (Icc a b) → ∀ (hmem : MemLp g 1 (volume.restrict (Icc a b))),
        T (hmem.toLp g) = T₀ g) ∧
      (∀ (wt : ℝ → ℝ) (ψ : F → ℝ) (C : ℝ),
        ContinuousOn wt (Icc a b) → (∀ τ ∈ Icc a b, 0 < wt τ) →
        Continuous ψ → 0 ≤ C →
        (∀ g : ℝ → E, ContinuousOn g (Icc a b) → ψ (T₀ g) ≤ C * ∫ τ in a..b, ‖g τ‖ / wt τ) →
        ∀ x : Lp E 1 (volume.restrict (Icc a b)), ψ (T x) ≤ C * ∫ τ in a..b, ‖(x : ℝ → E) τ‖ / wt τ) := by
  let μ := volume.restrict (Icc a b)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  -- Helper: `T₀ g₁ = T₀ g₂` whenever `g₁ =ᵐ[μ] g₂` and both are `ContinuousOn`!
  have hT₀_congr : ∀ {g₁ g₂ : ℝ → E}, ContinuousOn g₁ (Icc a b) → ContinuousOn g₂ (Icc a b) →
      g₁ =ᵐ[μ] g₂ → T₀ g₁ = T₀ g₂ := by
    intro g₁ g₂ hg₁ hg₂ hae
    have hsub : T₀ (fun τ => g₁ τ + (-1 : ℝ) • g₂ τ) = T₀ g₁ + (-1 : ℝ) • T₀ g₂ :=
      hT₀_lin g₁ g₂ (-1) hg₁ hg₂
    have hbd := hT₀_bd (fun τ => g₁ τ + (-1 : ℝ) • g₂ τ) (hg₁.add (continuousOn_const.smul hg₂))
    have hzero : (∫ τ in a..b, ‖g₁ τ + (-1 : ℝ) • g₂ τ‖) = 0 := by
      rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_Icc_eq_integral_Ioo]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with τ hτ
      change ‖g₁ τ + (-1 : ℝ) • g₂ τ‖ = 0
      rw [hτ, neg_one_smul, add_neg_cancel, norm_zero]
    rw [hzero, mul_zero, hsub, neg_one_smul, ← sub_eq_add_neg] at hbd
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hbd)
  -- Submodule `S` of `Lp E 1 μ` consisting of elements represented by `ContinuousOn · (Icc a b)`
  let S : Submodule ℝ (Lp E 1 μ) :=
    { carrier := {x | ∃ g : ℝ → E, ContinuousOn g (Icc a b) ∧ (x : ℝ → E) =ᵐ[μ] g}
      zero_mem' := ⟨fun _ => 0, continuousOn_const, Lp.coeFn_zero E 1 μ⟩
      add_mem' := by
        rintro x y ⟨gx, hgx, hx⟩ ⟨gy, hgy, hy⟩
        refine ⟨fun τ => gx τ + gy τ, hgx.add hgy, ?_⟩
        filter_upwards [Lp.coeFn_add x y, hx, hy] with τ h1 h2 h3
        rw [h1, Pi.add_apply, h2, h3]
      smul_mem' := by
        rintro r x ⟨gx, hgx, hx⟩
        refine ⟨fun τ => r • gx τ, continuousOn_const.smul hgx, ?_⟩
        filter_upwards [Lp.coeFn_smul r x, hx] with τ h1 h2
        rw [h1, Pi.smul_apply, h2] }
  -- Density of `S` in `Lp E 1 μ`
  have hS_dense : Dense (S : Set (Lp E 1 μ)) := by
    rw [Metric.dense_iff]
    intro x ε hε
    obtain ⟨g, hg_cont, hgle⟩ := exists_continuous_L1_approx_Icc hab (half_pos hε) (Lp.memLp x)
    have hg_mem : MemLp g 1 μ := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
      exact memLp_one_Icc_of_bdd hg_cont.aestronglyMeasurable hM
    refine ⟨hg_mem.toLp g, ?_, ⟨g, hg_cont.continuousOn, hg_mem.coeFn_toLp⟩⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, L1_Icc_norm_eq_intervalIntegral hab]
    have hcongr : (∫ τ in a..b, ‖((x - hg_mem.toLp g : Lp E 1 μ) : ℝ → E) τ‖) =
        ∫ τ in a..b, ‖(x : ℝ → E) τ - g τ‖ := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub x (hg_mem.toLp g), hg_mem.coeFn_toLp] with τ h1 h2
      rw [h1, Pi.sub_apply, h2]
    rw [hcongr]; linarith
  -- Build bounded linear map `T_S : S →L[ℝ] F`
  let rep : S → (ℝ → E) := fun x => x.2.choose
  have hrep_cont : ∀ x : S, ContinuousOn (rep x) (Icc a b) := fun x => x.2.choose_spec.1
  have hrep_ae : ∀ x : S, ((x.1 : Lp E 1 μ) : ℝ → E) =ᵐ[μ] rep x := fun x => x.2.choose_spec.2
  have hTS_eq : ∀ (x : S) (g : ℝ → E), ContinuousOn g (Icc a b) → ((x.1 : Lp E 1 μ) : ℝ → E) =ᵐ[μ] g →
      T₀ (rep x) = T₀ g := fun x g hg hae =>
    hT₀_congr (hrep_cont x) hg ((hrep_ae x).symm.trans hae)
  let T_S : S →L[ℝ] F :=
    LinearMap.mkContinuous
      { toFun := fun x => T₀ (rep x)
        map_add' := fun x y => by
          have hae : (((x + y : S).1 : Lp E 1 μ) : ℝ → E) =ᵐ[μ] fun τ => rep x τ + (1 : ℝ) • rep y τ := by
            filter_upwards [Lp.coeFn_add x.1 y.1, hrep_ae x, hrep_ae y] with τ h1 h2 h3
            change ((x.1 + y.1 : Lp E 1 μ) : ℝ → E) τ = rep x τ + (1 : ℝ) • rep y τ
            rw [h1, Pi.add_apply, h2, h3, one_smul]
          have h1 := hTS_eq (x + y) (fun τ => rep x τ + (1 : ℝ) • rep y τ)
            ((hrep_cont x).add (continuousOn_const.smul (hrep_cont y))) hae
          rw [h1, hT₀_lin (rep x) (rep y) 1 (hrep_cont x) (hrep_cont y), one_smul]
        map_smul' := fun r x => by
          have hae : (((r • x : S).1 : Lp E 1 μ) : ℝ → E) =ᵐ[μ] fun τ => (0 : E) + r • rep x τ := by
            filter_upwards [Lp.coeFn_smul r x.1, hrep_ae x] with τ h1 h2
            change ((r • x.1 : Lp E 1 μ) : ℝ → E) τ = (0 : E) + r • rep x τ
            rw [h1, Pi.smul_apply, h2, zero_add]
          have h0 : T₀ (fun _ => (0 : E)) = 0 := by
            have := hT₀_bd (fun _ => 0) continuousOn_const
            simp only [norm_zero, intervalIntegral.integral_zero, mul_zero, norm_le_zero_iff] at this
            exact this
          have h1 := hTS_eq (r • x) (fun τ => (0 : E) + r • rep x τ)
            (continuousOn_const.add (continuousOn_const.smul (hrep_cont x))) hae
          rw [RingHom.id_apply, h1, hT₀_lin (fun _ => (0 : E)) (rep x) r continuousOn_const (hrep_cont x), h0, zero_add] }
      K
      (fun x => by
        change ‖T₀ (rep x)‖ ≤ K * ‖x.1‖
        rw [L1_Icc_norm_eq_intervalIntegral hab]
        have hcongr : (∫ τ in a..b, ‖rep x τ‖) = ∫ τ in a..b, ‖(x.1 : ℝ → E) τ‖ := by
          rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
            MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
          refine integral_congr_ae ?_
          filter_upwards [hrep_ae x] with τ hτ; rw [hτ]
        rw [← hcongr]
        exact hT₀_bd (rep x) (hrep_cont x))
  let T : Lp E 1 μ →L[ℝ] F := T_S.extend S.subtypeL
  have hT_ext : ∀ x : S, T x.1 = T_S x := fun x =>
    T_S.extend_eq hS_dense.denseRange_subtypeVal isometry_subtypeVal.isUniformInducing x
  refine ⟨T, ?_, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound T hK fun x => ?_
    have hcl : IsClosed {z : Lp E 1 μ | ‖T z‖ ≤ K * ‖z‖} :=
      isClosed_le (T.continuous.norm) (continuous_const.mul continuous_norm)
    have hsub : (S : Set (Lp E 1 μ)) ⊆ {z | ‖T z‖ ≤ K * ‖z‖} := fun y hy => by
      change ‖T y‖ ≤ K * ‖y‖
      rw [hT_ext ⟨y, hy⟩]
      exact (T_S.le_opNorm ⟨y, hy⟩).trans (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hK _) (norm_nonneg _))
    exact (hcl.closure_subset_iff.2 hsub) (by rw [hS_dense.closure_eq]; trivial)
  · intro g hg hmem
    have hmemS : hmem.toLp g ∈ S := ⟨g, hg, hmem.coeFn_toLp⟩
    rw [hT_ext ⟨hmem.toLp g, hmemS⟩]
    exact hTS_eq ⟨hmem.toLp g, hmemS⟩ g hg hmem.coeFn_toLp
  · intro wt ψ C hwt_cont hwt_pos hψ_cont hC hbound x
    -- `y ↦ ∫ τ in a..b, ‖(y : ℝ → E) τ‖ / wt τ` is continuous on `Lp E 1 μ` (Lipschitz with constant `m_wt⁻¹`)!
    have hwt_min : ∃ m_wt : ℝ, 0 < m_wt ∧ ∀ τ ∈ Icc a b, m_wt ≤ wt τ := by
      obtain ⟨τ₀, hτ₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.2 hab⟩ hwt_cont
      exact ⟨wt τ₀, hwt_pos τ₀ hτ₀, fun τ hτ => hmin hτ⟩
    obtain ⟨m_wt, hmwt_pos, hmwt⟩ := hwt_min
    let Φ : Lp E 1 μ → ℝ := fun y => ∫ τ in a..b, ‖(y : ℝ → E) τ‖ / wt τ
    have hΦ_cont : Continuous Φ := by
      refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal m_wt⁻¹) fun y₁ y₂ => ?_).continuous
      rw [Real.coe_toNNReal _ (inv_pos.2 hmwt_pos).le, Real.dist_eq, dist_eq_norm,
        L1_Icc_norm_eq_intervalIntegral hab]
      have hint_w : ∀ y : Lp E 1 μ, IntegrableOn (fun τ => ‖(y : ℝ → E) τ‖ / wt τ) (Icc a b) volume := fun y => by
        refine ((memLp_one_iff_integrable.1 (Lp.memLp y)).norm.const_mul m_wt⁻¹).mono'
          ((Lp.aestronglyMeasurable y).norm.mul (continuousOn_aestronglyMeasurable_Icc
            (hwt_cont.inv₀ fun τ hτ => (hwt_pos τ hτ).ne'))) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (hwt_pos τ hτ).le), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hmwt_pos (hmwt τ hτ)) (norm_nonneg _)
      dsimp only [Φ]
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_of_le hab,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo,
        ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← integral_sub (hint_w y₁) (hint_w y₂),
        ← integral_const_mul]
      calc |∫ τ in Icc a b, (‖(y₁ : ℝ → E) τ‖ / wt τ - ‖(y₂ : ℝ → E) τ‖ / wt τ)|
          ≤ ∫ τ in Icc a b, |‖(y₁ : ℝ → E) τ‖ / wt τ - ‖(y₂ : ℝ → E) τ‖ / wt τ| := abs_integral_le_integral_abs
        _ ≤ ∫ τ in Icc a b, m_wt⁻¹ * ‖((y₁ - y₂ : Lp E 1 μ) : ℝ → E) τ‖ := by
            refine integral_mono_ae ((hint_w y₁).sub (hint_w y₂)).abs
              ((memLp_one_iff_integrable.1 (Lp.memLp (y₁ - y₂))).norm.const_mul m_wt⁻¹) ?_
            filter_upwards [Lp.coeFn_sub y₁ y₂, ae_restrict_mem measurableSet_Icc] with τ hsub hτ
            rw [hsub, Pi.sub_apply, ← sub_div, abs_div, abs_of_pos (hwt_pos τ hτ), div_eq_inv_mul]
            exact mul_le_mul (inv_anti₀ hmwt_pos (hmwt τ hτ)) (abs_norm_sub_norm_le _ _)
              (abs_nonneg _) (inv_pos.2 hmwt_pos).le
    have hcl : IsClosed {z : Lp E 1 μ | ψ (T z) ≤ C * Φ z} :=
      isClosed_le (hψ_cont.comp T.continuous) (continuous_const.mul hΦ_cont)
    have hsub : (S : Set (Lp E 1 μ)) ⊆ {z | ψ (T z) ≤ C * Φ z} := fun y hy => by
      change ψ (T y) ≤ C * Φ y
      rw [hT_ext ⟨y, hy⟩]
      change ψ (T₀ (rep ⟨y, hy⟩)) ≤ C * ∫ τ in a..b, ‖(y : ℝ → E) τ‖ / wt τ
      have hcongr : (∫ τ in a..b, ‖rep ⟨y, hy⟩ τ‖ / wt τ) = ∫ τ in a..b, ‖(y : ℝ → E) τ‖ / wt τ := by
        rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [hrep_ae ⟨y, hy⟩] with τ hτ; rw [hτ]
      rw [← hcongr]
      exact hbound (rep ⟨y, hy⟩) (hrep_cont ⟨y, hy⟩)
    exact (hcl.closure_subset_iff.2 hsub) (by rw [hS_dense.closure_eq]; trivial)

/-- Helper: `τ ↦ if h : 0 < κ τ then graphOpPair hS j h (B τ) else 0` is `ContinuousOn (Icc s_a s_b)`
whenever `κ, B` are `ContinuousOn (Icc s_a s_b)` and `κ > 0` on `Icc s_a s_b`. -/
lemma continuousOn_graphOpPair_path {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (j : ℕ)
    {s_a s_b : ℝ} {κ B : ℝ → ℝ}
    (hκ_cont : ContinuousOn κ (Icc s_a s_b)) (hB_cont : ContinuousOn B (Icc s_a s_b))
    (hκ_pos : ∀ t ∈ Icc s_a s_b, 0 < κ t) :
    ContinuousOn (fun τ => if h : 0 < κ τ then graphOpPair hS j h (B τ) else 0) (Icc s_a s_b) := by
  obtain ⟨C_lip, hClip_nn, hClip⟩ := graphOpPair_sub_opNorm_le hS j
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  have hκ0 : 0 < κ t₀ := hκ_pos t₀ ht₀
  have hκc := (Metric.continuousOn_iff.1 hκ_cont) t₀ ht₀
  have hBc := (Metric.continuousOn_iff.1 hB_cont) t₀ ht₀
  set κ_lo : ℝ := κ t₀ / 2
  set κ_hi : ℝ := 2 * κ t₀
  have hκlo_pos : 0 < κ_lo := by positivity
  set M_c : ℝ := C_lip * (1 + (|B t₀| + 1) + κ_lo⁻¹ + κ_hi * κ_lo⁻¹) + 1
  have hMc_pos : 0 < M_c := by positivity
  set η_κ : ℝ := min (κ t₀ / 2) (ε / (4 * M_c))
  set η_B : ℝ := min 1 (ε / (4 * M_c * (κ t₀ + 1)))
  obtain ⟨δ₁, hδ₁, hκ_d⟩ := hκc η_κ (lt_min (by positivity) (by positivity))
  obtain ⟨δ₂, hδ₂, hB_d⟩ := hBc η_B (lt_min zero_lt_one (by positivity))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdt => ?_⟩
  have hκt : 0 < κ t := hκ_pos t ht
  rw [dist_eq_norm, dite_eq_left hκt, dite_eq_left hκ0]
  have hdκ : |κ t - κ t₀| < η_κ := by
    have := hκ_d t ht (lt_of_lt_of_le hdt (min_le_left _ _)); rwa [Real.dist_eq] at this
  have hdB : |B t - B t₀| < η_B := by
    have := hB_d t ht (lt_of_lt_of_le hdt (min_le_right _ _)); rwa [Real.dist_eq] at this
  have hκ_lo_le : κ_lo ≤ min (κ t₀) (κ t) := le_min (by dsimp [κ_lo]; linarith) (by
    have := (abs_lt.1 (lt_of_lt_of_le hdκ (min_le_left _ _))).1; dsimp [κ_lo]; linarith)
  have hκ_hi_ge : max (κ t₀) (κ t) ≤ κ_hi := max_le (by dsimp [κ_hi]; linarith) (by
    have := (abs_lt.1 (lt_of_lt_of_le hdκ (min_le_left _ _))).2; dsimp [κ_hi]; linarith)
  have hBt_le : |B t| ≤ |B t₀| + 1 := by
    have h1 := (abs_sub_abs_le_abs_sub (B t) (B t₀)).trans (lt_of_lt_of_le hdB (min_le_left _ _)).le
    linarith
  have hlog_le : log (max (κ t₀) (κ t) / min (κ t₀) (κ t)) ≤ |κ t - κ t₀| / κ_lo := by
    have hmin_pos : 0 < min (κ t₀) (κ t) := lt_of_lt_of_le hκlo_pos hκ_lo_le
    have h1 := Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hκ0 (le_max_left (κ t₀) (κ t))) hmin_pos)
    have hdiff : max (κ t₀) (κ t) - min (κ t₀) (κ t) = |κ t - κ t₀| := by
      rcases le_total (κ t₀) (κ t) with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]
      · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (sub_nonpos.2 h), neg_sub]
    have h2 : max (κ t₀) (κ t) / min (κ t₀) (κ t) - 1 = |κ t - κ t₀| / min (κ t₀) (κ t) := by
      rw [div_sub_one hmin_pos.ne', hdiff]
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_left (abs_nonneg _) hκlo_pos hκ_lo_le)
  have hinv_le : (min (κ t₀) (κ t))⁻¹ ≤ κ_lo⁻¹ := inv_anti₀ hκlo_pos hκ_lo_le
  have hbound := hClip hκ0 hκt (B t₀) (B t)
  have hterm1 : |κ t - κ t₀| * (1 + |B t| + (min (κ t₀) (κ t))⁻¹) ≤
      |κ t - κ t₀| * (1 + (|B t₀| + 1) + κ_lo⁻¹) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hterm3 : max (κ t₀) (κ t) * log (max (κ t₀) (κ t) / min (κ t₀) (κ t)) ≤
      κ_hi * (|κ t - κ t₀| * κ_lo⁻¹) := by
    have hlog_nn : 0 ≤ log (max (κ t₀) (κ t) / min (κ t₀) (κ t)) :=
      log_nonneg ((one_le_div (lt_min hκ0 hκt)).2 (le_trans (min_le_left _ _) (le_max_left _ _)))
    calc _ ≤ κ_hi * log (max (κ t₀) (κ t) / min (κ t₀) (κ t)) :=
          mul_le_mul_of_nonneg_right hκ_hi_ge hlog_nn
      _ ≤ κ_hi * (|κ t - κ t₀| / κ_lo) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = κ_hi * (|κ t - κ t₀| * κ_lo⁻¹) := by rw [div_eq_mul_inv]
  have hcomb : C_lip * (|κ t - κ t₀| * (1 + |B t| + (min (κ t₀) (κ t))⁻¹) +
        κ t₀ * |B t - B t₀| + max (κ t₀) (κ t) * log (max (κ t₀) (κ t) / min (κ t₀) (κ t))) ≤
      M_c * |κ t - κ t₀| + M_c * (κ t₀ + 1) * |B t - B t₀| := by
    have hC_le1 : C_lip * (1 + (|B t₀| + 1) + κ_lo⁻¹ + κ_hi * κ_lo⁻¹) ≤ M_c := by dsimp [M_c]; linarith
    have hC_le2 : C_lip * κ t₀ ≤ M_c * (κ t₀ + 1) := by
      have hC_leM : C_lip ≤ M_c := by
        dsimp [M_c]
        have : 0 ≤ κ_hi * κ_lo⁻¹ := by positivity
        nlinarith [abs_nonneg (B t₀), inv_pos.2 hκlo_pos]
      nlinarith
    calc C_lip * (|κ t - κ t₀| * (1 + |B t| + (min (κ t₀) (κ t))⁻¹) +
            κ t₀ * |B t - B t₀| + max (κ t₀) (κ t) * log (max (κ t₀) (κ t) / min (κ t₀) (κ t)))
        ≤ C_lip * (|κ t - κ t₀| * (1 + (|B t₀| + 1) + κ_lo⁻¹) +
            κ t₀ * |B t - B t₀| + κ_hi * (|κ t - κ t₀| * κ_lo⁻¹)) :=
          mul_le_mul_of_nonneg_left (by linarith) hClip_nn
      _ = (C_lip * (1 + (|B t₀| + 1) + κ_lo⁻¹ + κ_hi * κ_lo⁻¹)) * |κ t - κ t₀| +
          (C_lip * κ t₀) * |B t - B t₀| := by ring
      _ ≤ M_c * |κ t - κ t₀| + M_c * (κ t₀ + 1) * |B t - B t₀| :=
          add_le_add (mul_le_mul_of_nonneg_right hC_le1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hC_le2 (abs_nonneg _))
  have h1 : M_c * |κ t - κ t₀| < ε / 4 := by
    have hd1 : |κ t - κ t₀| < ε / (4 * M_c) := lt_of_lt_of_le hdκ (min_le_right _ _)
    calc M_c * |κ t - κ t₀| < M_c * (ε / (4 * M_c)) := mul_lt_mul_of_pos_left hd1 hMc_pos
      _ = ε / 4 := by field_simp [hMc_pos.ne']
  have h2 : M_c * (κ t₀ + 1) * |B t - B t₀| < ε / 4 := by
    have hd2 : |B t - B t₀| < ε / (4 * M_c * (κ t₀ + 1)) := lt_of_lt_of_le hdB (min_le_right _ _)
    have hpos : 0 < M_c * (κ t₀ + 1) := by positivity
    calc M_c * (κ t₀ + 1) * |B t - B t₀|
        < M_c * (κ t₀ + 1) * (ε / (4 * M_c * (κ t₀ + 1))) := mul_lt_mul_of_pos_left hd2 hpos
      _ = ε / 4 := by field_simp [hMc_pos.ne', (by linarith : (0 : ℝ) < κ t₀ + 1).ne']
  linarith

/-- **Measurable-forcing vertical `H^j(E)` recovery (`sqg.tex` §9.5, `(e:triangular)`):**
exact same inequality as `GraphModeOp.graph_vertical_recovery_bound`, lifted to arbitrary
bounded `AEStronglyMeasurable` forcing `F` via `L¹` approximation + `linear_banach_ode_L1_stability`! -/
theorem graph_vertical_recovery_bound_measurable {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (j : ℕ) :
    ∃ K_j : ℝ, 0 < K_j ∧ ∀ {s_a s_b s_star : ℝ} (hsab : s_a ≤ s_b) (hss : s_star ∈ Icc s_a s_b)
      {κ B wt : ℝ → ℝ},
      ContinuousOn κ (Icc s_a s_b) → ContinuousOn B (Icc s_a s_b) →
      (∀ t ∈ Icc s_a s_b, 0 < κ t) → (∀ t ∈ Icc s_a s_b, 0 ≤ B t) →
      ContinuousOn wt (Icc s_a s_b) → (∀ t ∈ Icc s_a s_b, 0 < wt t) →
      MonotoneOn wt (Icc s_a s_b) →
      (∀ t ∈ Icc s_a s_star, wt t = wt s_star) →
      ∀ {F : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j} {M_F : ℝ},
      AEStronglyMeasurable F (volume.restrict (Icc s_a s_b)) →
      (∀ t ∈ Icc s_a s_b, ‖F t‖ ≤ M_F) →
      ∀ (ab : C(Icc s_a s_b, H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j)),
      (∀ t : Icc s_a s_b,
        ab t = ab ⟨s_star, hss⟩ + ∫ τ in s_star..(t : ℝ),
          ((if h : 0 < κ τ then graphOpPair hS j h (B τ) else 0) (ab (Set.projIcc s_a s_b hsab τ)) + F τ)) →
      ∀ s : Icc s_a s_b,
        ‖ab s‖ / wt s ≤ K_j * (1 + ∫ t in s_a..s_b, κ t * (1 + B t)) ^ j *
          (‖ab ⟨s_star, hss⟩‖ / wt s_star +
            ∫ t in s_a..s_b,
              (‖toPair1CLM hS j (ab (Set.projIcc s_a s_b hsab t))‖ +
               ‖toPair2CLM hS j (ab (Set.projIcc s_a s_b hsab t))‖ +
               ‖F t‖) / wt t) := by
  obtain ⟨K_j, hKj_pos, hrec⟩ := graph_vertical_recovery_bound hS j
  refine ⟨K_j, hKj_pos, fun {s_a s_b s_star} hsab hss {κ B wt} hκ_cont hB_cont hκ_pos hB_nn
      hω_cont hω_pos hω_mono hω_const {F M_F} hF_meas hF_bd ab hmild s => ?_⟩
  let Aop : ℝ → ((H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) →L[ℝ]
      (H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j)) :=
    fun τ => if h : 0 < κ τ then graphOpPair hS j h (B τ) else 0
  have hA_cont : ContinuousOn Aop (Icc s_a s_b) :=
    continuousOn_graphOpPair_path hS j hκ_cont hB_cont hκ_pos
  obtain ⟨M_A0, hMA0⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont
  set M_A : ℝ := max M_A0 0
  have hMA_nn : 0 ≤ M_A := le_max_right _ _
  have hA_bd : ∀ τ ∈ Icc s_a s_b, ‖Aop τ‖ ≤ M_A := fun τ hτ => (hMA0 τ hτ).trans (le_max_left _ _)
  have hA_meas : AEStronglyMeasurable Aop (volume.restrict (Icc s_a s_b)) :=
    continuousOn_aestronglyMeasurable_Icc hA_cont
  have hω_min : ∃ m_ω : ℝ, 0 < m_ω ∧ ∀ t ∈ Icc s_a s_b, m_ω ≤ wt t := by
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨s_a, left_mem_Icc.2 hsab⟩ hω_cont
    exact ⟨wt t₀, hω_pos t₀ ht₀, fun t ht => hmin ht⟩
  obtain ⟨m_ω, hmω_pos, hmω⟩ := hω_min
  set Pref : ℝ := K_j * (1 + ∫ t in s_a..s_b, κ t * (1 + B t)) ^ j
  have hPref_pos : 0 < Pref := by
    have hnn : 0 ≤ ∫ t in s_a..s_b, κ t * (1 + B t) :=
      intervalIntegral.integral_nonneg hsab fun t ht => mul_nonneg (hκ_pos t ht).le (by linarith [hB_nn t ht])
    dsimp [Pref]; positivity
  set C_stab : ℝ := 2 * exp ((2 * M_A + 1) * (s_b - s_a))
  have hCstab_pos : 0 < C_stab := by positivity
  set C_tot : ℝ := m_ω⁻¹ * C_stab + Pref * m_ω⁻¹ * (1 + (‖toPair1CLM hS j‖ + ‖toPair2CLM hS j‖) * (s_b - s_a) * C_stab) + 1
  have hCtot_pos : 0 < C_tot := by
    have hlen : 0 ≤ s_b - s_a := sub_nonneg.2 hsab
    dsimp [C_tot]; positivity
  have hF_mem : MemLp F 1 (volume.restrict (Icc s_a s_b)) := memLp_one_Icc_of_bdd hF_meas hF_bd
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ : ℝ := ε / C_tot
  have hδ_pos : 0 < δ := div_pos hε hCtot_pos
  obtain ⟨G, hG_cont, hG_L1⟩ := exists_continuous_L1_approx_Icc hsab hδ_pos hF_mem
  obtain ⟨M_G0, hMG0⟩ := isCompact_Icc.exists_bound_of_continuousOn hG_cont.continuousOn
  set M_both : ℝ := max (max M_F M_G0) 0
  have hMF_le : ∀ τ ∈ Icc s_a s_b, ‖F τ‖ ≤ M_both := fun τ hτ =>
    (hF_bd τ hτ).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hMG_le : ∀ τ ∈ Icc s_a s_b, ‖G τ‖ ≤ M_both := fun τ hτ =>
    (hMG0 τ hτ).trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨abG, habG_mild, _⟩ := linear_banach_ode_exists_unique hsab hss hMA_nn (le_max_right _ _)
    Aop G hA_meas (hG_cont.aestronglyMeasurable) hA_bd hMG_le (ab ⟨s_star, hss⟩)
  have habG_star : abG ⟨s_star, hss⟩ = ab ⟨s_star, hss⟩ := by
    have := habG_mild ⟨s_star, hss⟩; simpa using this
  have hdiff_ab : ∀ t : Icc s_a s_b, ‖ab t - abG t‖ ≤ C_stab * δ := fun t => by
    have hst := linear_banach_ode_L1_stability hsab hss hMA_nn (le_max_right _ _)
      Aop F G hA_meas hF_meas hG_cont.aestronglyMeasurable hA_bd hMF_le hMG_le
      (ab ⟨s_star, hss⟩) (ab ⟨s_star, hss⟩) ab abG hmild habG_mild t
    rw [sub_self, norm_zero, zero_add] at hst
    exact hst.trans (mul_le_mul_of_nonneg_left hG_L1 hCstab_pos.le)
  have hrecG := hrec hsab hss hκ_cont hB_cont hκ_pos hB_nn hω_cont hω_pos hω_mono hω_const
    hG_cont.continuousOn abG (fun t => by rw [habG_star]; exact habG_mild t) s
  rw [habG_star] at hrecG
  have hLHS : ‖ab s‖ / wt s ≤ ‖abG s‖ / wt s + m_ω⁻¹ * (C_stab * δ) := by
    have htri : ‖ab s‖ ≤ ‖abG s‖ + ‖ab s - abG s‖ := by
      have := norm_add_le (abG s) (ab s - abG s); rwa [add_sub_cancel] at this
    calc ‖ab s‖ / wt s ≤ (‖abG s‖ + ‖ab s - abG s‖) / wt s :=
          div_le_div_of_nonneg_right htri (hω_pos s s.2).le
      _ = ‖abG s‖ / wt s + ‖ab s - abG s‖ / wt s := add_div _ _ _
      _ ≤ ‖abG s‖ / wt s + (C_stab * δ) / m_ω :=
          add_le_add le_rfl (div_le_div₀ (by positivity) (hdiff_ab s) hmω_pos (hmω s s.2))
      _ = ‖abG s‖ / wt s + m_ω⁻¹ * (C_stab * δ) := by rw [div_eq_inv_mul (C_stab * δ)]
  -- Compare integrals on the RHS
  let proj := Set.projIcc s_a s_b hsab
  have hpair_cont : ∀ (u : C(Icc s_a s_b, H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j)),
      IntervalIntegrable (fun t => (‖toPair1CLM hS j (u (proj t))‖ + ‖toPair2CLM hS j (u (proj t))‖) / wt t)
        volume s_a s_b := fun u =>
    ((((toPair1CLM hS j).continuous.comp (u.continuous.comp continuous_projIcc)).norm.continuousOn.add
      ((toPair2CLM hS j).continuous.comp (u.continuous.comp continuous_projIcc)).norm.continuousOn).div
      hω_cont fun t ht => (hω_pos t ht).ne').intervalIntegrable_of_Icc hsab
  have hF_w_int : IntervalIntegrable (fun t => ‖F t‖ / wt t) volume s_a s_b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hsab]
    refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_both / m_ω)).mono'
      (aestronglyMeasurable_norm_div_Icc hF_meas hω_cont hω_pos) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (hω_pos t ht).le)]
    exact div_le_div₀ (le_max_right _ _) (hMF_le t ht) hmω_pos (hmω t ht)
  have hG_w_int : IntervalIntegrable (fun t => ‖G t‖ / wt t) volume s_a s_b :=
    (hG_cont.continuousOn.norm.div hω_cont fun t ht => (hω_pos t ht).ne').intervalIntegrable_of_Icc hsab
  have hFG_diff_int : IntervalIntegrable (fun t => ‖F t - G t‖) volume s_a s_b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hsab]
    exact (memLp_one_iff_integrable.1 (hF_mem.sub (memLp_one_Icc_of_bdd hG_cont.aestronglyMeasurable hMG_le))).norm
  have hint_cmp :
      (∫ t in s_a..s_b, (‖toPair1CLM hS j (abG (proj t))‖ + ‖toPair2CLM hS j (abG (proj t))‖ + ‖G t‖) / wt t) ≤
      (∫ t in s_a..s_b, (‖toPair1CLM hS j (ab (proj t))‖ + ‖toPair2CLM hS j (ab (proj t))‖ + ‖F t‖) / wt t) +
      m_ω⁻¹ * (1 + (‖toPair1CLM hS j‖ + ‖toPair2CLM hS j‖) * (s_b - s_a) * C_stab) * δ := by
    have hsplitG : (∫ t in s_a..s_b, (‖toPair1CLM hS j (abG (proj t))‖ + ‖toPair2CLM hS j (abG (proj t))‖ + ‖G t‖) / wt t) =
        (∫ t in s_a..s_b, (‖toPair1CLM hS j (abG (proj t))‖ + ‖toPair2CLM hS j (abG (proj t))‖) / wt t) +
        (∫ t in s_a..s_b, ‖G t‖ / wt t) := by
      rw [← intervalIntegral.integral_add (hpair_cont abG) hG_w_int]
      exact intervalIntegral.integral_congr fun t _ => add_div _ _ _
    have hsplitF : (∫ t in s_a..s_b, (‖toPair1CLM hS j (ab (proj t))‖ + ‖toPair2CLM hS j (ab (proj t))‖ + ‖F t‖) / wt t) =
        (∫ t in s_a..s_b, (‖toPair1CLM hS j (ab (proj t))‖ + ‖toPair2CLM hS j (ab (proj t))‖) / wt t) +
        (∫ t in s_a..s_b, ‖F t‖ / wt t) := by
      rw [← intervalIntegral.integral_add (hpair_cont ab) hF_w_int]
      exact intervalIntegral.integral_congr fun t _ => add_div _ _ _
    have hcmp1 : (∫ t in s_a..s_b, (‖toPair1CLM hS j (abG (proj t))‖ + ‖toPair2CLM hS j (abG (proj t))‖) / wt t) ≤
        (∫ t in s_a..s_b, (‖toPair1CLM hS j (ab (proj t))‖ + ‖toPair2CLM hS j (ab (proj t))‖) / wt t) +
        m_ω⁻¹ * ((‖toPair1CLM hS j‖ + ‖toPair2CLM hS j‖) * (s_b - s_a) * C_stab) * δ := by
      have hmono := intervalIntegral.integral_mono_on hsab (hpair_cont abG)
        ((hpair_cont ab).add intervalIntegrable_const) (fun t ht => by
          have hp1 : ‖toPair1CLM hS j (abG (proj t))‖ ≤ ‖toPair1CLM hS j (ab (proj t))‖ + ‖toPair1CLM hS j‖ * (C_stab * δ) := by
            have h1 := norm_add_le (toPair1CLM hS j (ab (proj t))) (toPair1CLM hS j (abG (proj t) - ab (proj t)))
            rw [← map_add, add_sub_cancel] at h1
            refine h1.trans (add_le_add le_rfl (((toPair1CLM hS j).le_opNorm _).trans ?_))
            rw [norm_sub_rev]
            exact mul_le_mul_of_nonneg_left (hdiff_ab (proj t)) (norm_nonneg _)
          have hp2 : ‖toPair2CLM hS j (abG (proj t))‖ ≤ ‖toPair2CLM hS j (ab (proj t))‖ + ‖toPair2CLM hS j‖ * (C_stab * δ) := by
            have h1 := norm_add_le (toPair2CLM hS j (ab (proj t))) (toPair2CLM hS j (abG (proj t) - ab (proj t)))
            rw [← map_add, add_sub_cancel] at h1
            refine h1.trans (add_le_add le_rfl (((toPair2CLM hS j).le_opNorm _).trans ?_))
            rw [norm_sub_rev]
            exact mul_le_mul_of_nonneg_left (hdiff_ab (proj t)) (norm_nonneg _)
          calc (‖toPair1CLM hS j (abG (proj t))‖ + ‖toPair2CLM hS j (abG (proj t))‖) / wt t
              ≤ (‖toPair1CLM hS j (ab (proj t))‖ + ‖toPair2CLM hS j (ab (proj t))‖ +
                  (‖toPair1CLM hS j‖ + ‖toPair2CLM hS j‖) * (C_stab * δ)) / wt t :=
                div_le_div_of_nonneg_right (by linarith) (hω_pos t ht).le
            _ = (‖toPair1CLM hS j (ab (proj t))‖ + ‖toPair2CLM hS j (ab (proj t))‖) / wt t +
                ((‖toPair1CLM hS j‖ + ‖toPair2CLM hS j‖) * (C_stab * δ)) / wt t := add_div _ _ _
            _ ≤ (‖toPair1CLM hS j (ab (proj t))‖ + ‖toPair2CLM hS j (ab (proj t))‖) / wt t +
                ((‖toPair1CLM hS j‖ + ‖toPair2CLM hS j‖) * (C_stab * δ)) / m_ω :=
                add_le_add le_rfl (div_le_div₀ (by positivity) le_rfl hmω_pos (hmω t ht)))
      rw [intervalIntegral.integral_add (hpair_cont ab) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul] at hmono
      exact hmono.trans_eq (by rw [div_eq_inv_mul]; ring)
    have hcmp2 : (∫ t in s_a..s_b, ‖G t‖ / wt t) ≤ (∫ t in s_a..s_b, ‖F t‖ / wt t) + m_ω⁻¹ * δ := by
      have hmono := intervalIntegral.integral_mono_on hsab hG_w_int
        (hF_w_int.add (hFG_diff_int.const_mul m_ω⁻¹)) (fun t ht => by
          have htri : ‖G t‖ ≤ ‖F t‖ + ‖F t - G t‖ := by
            have := norm_add_le (F t) (G t - F t); rwa [add_sub_cancel, norm_sub_rev] at this
          calc ‖G t‖ / wt t ≤ (‖F t‖ + ‖F t - G t‖) / wt t := div_le_div_of_nonneg_right htri (hω_pos t ht).le
            _ = ‖F t‖ / wt t + ‖F t - G t‖ / wt t := add_div _ _ _
            _ ≤ ‖F t‖ / wt t + ‖F t - G t‖ / m_ω :=
                add_le_add le_rfl (div_le_div₀ (norm_nonneg _) le_rfl hmω_pos (hmω t ht))
            _ = ‖F t‖ / wt t + m_ω⁻¹ * ‖F t - G t‖ := by rw [div_eq_inv_mul ‖F t - G t‖])
      rw [intervalIntegral.integral_add hF_w_int (hFG_diff_int.const_mul m_ω⁻¹),
        intervalIntegral.integral_const_mul] at hmono
      exact hmono.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hG_L1 (inv_pos.2 hmω_pos).le))
    rw [hsplitG, hsplitF]; linarith
  calc ‖ab s‖ / wt s ≤ ‖abG s‖ / wt s + m_ω⁻¹ * (C_stab * δ) := hLHS
    _ ≤ Pref * (‖ab ⟨s_star, hss⟩‖ / wt s_star +
          ∫ t in s_a..s_b, (‖toPair1CLM hS j (abG (proj t))‖ + ‖toPair2CLM hS j (abG (proj t))‖ + ‖G t‖) / wt t) +
        m_ω⁻¹ * (C_stab * δ) := add_le_add hrecG le_rfl
    _ ≤ Pref * (‖ab ⟨s_star, hss⟩‖ / wt s_star +
          ((∫ t in s_a..s_b, (‖toPair1CLM hS j (ab (proj t))‖ + ‖toPair2CLM hS j (ab (proj t))‖ + ‖F t‖) / wt t) +
            m_ω⁻¹ * (1 + (‖toPair1CLM hS j‖ + ‖toPair2CLM hS j‖) * (s_b - s_a) * C_stab) * δ)) +
        m_ω⁻¹ * (C_stab * δ) :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hint_cmp) hPref_pos.le) le_rfl
    _ = Pref * (‖ab ⟨s_star, hss⟩‖ / wt s_star +
          ∫ t in s_a..s_b, (‖toPair1CLM hS j (ab (proj t))‖ + ‖toPair2CLM hS j (ab (proj t))‖ + ‖F t‖) / wt t) +
        (m_ω⁻¹ * C_stab + Pref * m_ω⁻¹ * (1 + (‖toPair1CLM hS j‖ + ‖toPair2CLM hS j‖) * (s_b - s_a) * C_stab)) * δ := by
        ring
    _ ≤ Pref * (‖ab ⟨s_star, hss⟩‖ / wt s_star +
          ∫ t in s_a..s_b, (‖toPair1CLM hS j (ab (proj t))‖ + ‖toPair2CLM hS j (ab (proj t))‖ + ‖F t‖) / wt t) +
        C_tot * δ := by
        have hCle : m_ω⁻¹ * C_stab + Pref * m_ω⁻¹ * (1 + (‖toPair1CLM hS j‖ + ‖toPair2CLM hS j‖) * (s_b - s_a) * C_stab) ≤ C_tot := by
          dsimp [C_tot]; linarith
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hCle hδ_pos.le)
    _ = Pref * (‖ab ⟨s_star, hss⟩‖ / wt s_star +
          ∫ t in s_a..s_b, (‖toPair1CLM hS j (ab (proj t))‖ + ‖toPair2CLM hS j (ab (proj t))‖ + ‖F t‖) / wt t) + ε := by
        dsimp [δ]; rw [mul_div_cancel₀ _ hCtot_pos.ne']

/-! ### Part 2: Mode 0 and very-small-`k` (`0 < k ≤ Q^{-3010}`) graph solvers -/

/-- **Mode-0 graph solver** (`Z_0(s) = ∫_{s₀}^s F τ dτ` on `H1D S.P.lo S.P.hi j`):
linear, continuous on `Icc s₀ s_e`, commutes with `H1D.inclCLM`, and satisfies
`‖Z_0 s‖ / wt s ≤ ∫ τ in s₀..s_e, ‖F τ‖ / wt τ` for any positive nondecreasing `wt`. -/
def modeZeroSol {lo hi : ℝ} (j : ℕ) (s₀ : ℝ) (F : ℝ → H1D lo hi j) (s : ℝ) : H1D lo hi j :=
  ∫ τ in s₀..s, F τ

lemma modeZeroSol_props {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {s₀ s_e : ℝ} (hs0e : s₀ ≤ s_e) {wt : ℝ → ℝ}
    (hwt_cont : ContinuousOn wt (Icc s₀ s_e)) (hwt_pos : ∀ t ∈ Icc s₀ s_e, 0 < wt t)
    (hwt_mono : MonotoneOn wt (Icc s₀ s_e)) :
    (∀ (j : ℕ) (F₁ F₂ : ℝ → H1D lo hi j) (c : ℝ) (M₁ M₂ : ℝ),
      AEStronglyMeasurable F₁ (volume.restrict (Icc s₀ s_e)) → (∀ τ ∈ Icc s₀ s_e, ‖F₁ τ‖ ≤ M₁) →
      AEStronglyMeasurable F₂ (volume.restrict (Icc s₀ s_e)) → (∀ τ ∈ Icc s₀ s_e, ‖F₂ τ‖ ≤ M₂) →
      ∀ s ∈ Icc s₀ s_e,
        modeZeroSol j s₀ (fun τ => F₁ τ + c • F₂ τ) s =
          modeZeroSol j s₀ F₁ s + c • modeZeroSol j s₀ F₂ s) ∧
    (∀ {i j : ℕ} (hij : i ≤ j) (F : ℝ → H1D lo hi j) (M : ℝ),
      AEStronglyMeasurable F (volume.restrict (Icc s₀ s_e)) → (∀ τ ∈ Icc s₀ s_e, ‖F τ‖ ≤ M) →
      ∀ s ∈ Icc s₀ s_e,
        H1D.inclCLM hlo hlt hij (modeZeroSol j s₀ F s) =
          modeZeroSol i s₀ (fun τ => H1D.inclCLM hlo hlt hij (F τ)) s) ∧
    (∀ (j : ℕ) (F : ℝ → H1D lo hi j) (M : ℝ),
      AEStronglyMeasurable F (volume.restrict (Icc s₀ s_e)) → (∀ τ ∈ Icc s₀ s_e, ‖F τ‖ ≤ M) →
      ContinuousOn (modeZeroSol j s₀ F) (Icc s₀ s_e) ∧
      (∀ s₁ ∈ Icc s₀ s_e, ∀ s₂ ∈ Icc s₀ s_e,
        IntervalIntegrable F volume s₁ s₂ ∧
        modeZeroSol j s₀ F s₂ - modeZeroSol j s₀ F s₁ = ∫ τ in s₁..s₂, F τ) ∧
      (∀ s ∈ Icc s₀ s_e,
        ‖modeZeroSol j s₀ F s‖ / wt s ≤ ∫ τ in s₀..s_e, ‖F τ‖ / wt τ)) := by
  have hint_of : ∀ {j : ℕ} {F : ℝ → H1D lo hi j} {M : ℝ},
      AEStronglyMeasurable F (volume.restrict (Icc s₀ s_e)) → (∀ τ ∈ Icc s₀ s_e, ‖F τ‖ ≤ M) →
      ∀ s₁ ∈ Icc s₀ s_e, ∀ s₂ ∈ Icc s₀ s_e, IntervalIntegrable F volume s₁ s₂ := by
    intro j F M hFm hFb s₁ hs₁ s₂ hs₂
    rw [intervalIntegrable_iff]
    exact IntegrableOn.mono_set (memLp_one_iff_integrable.1 (memLp_one_Icc_of_bdd hFm hFb))
      (Ioc_subset_Icc_self.trans (uIcc_subset_Icc hs₁ hs₂))
  refine ⟨?_, ?_, ?_⟩
  · intro j F₁ F₂ c M₁ M₂ h1m h1b h2m h2b s hs
    unfold modeZeroSol
    change (∫ τ in s₀..s, (F₁ τ + c • F₂ τ)) = _
    have h2s : IntervalIntegrable (fun τ => c • F₂ τ) volume s₀ s :=
      (hint_of h2m h2b s₀ (left_mem_Icc.2 hs0e) s hs).smul c
    rw [intervalIntegral.integral_add (hint_of h1m h1b s₀ (left_mem_Icc.2 hs0e) s hs) h2s,
      intervalIntegral.integral_smul]
  · intro i j hij F M hFm hFb s hs
    unfold modeZeroSol
    exact ((H1D.inclCLM hlo hlt hij).intervalIntegral_comp_comm
      (hint_of hFm hFb s₀ (left_mem_Icc.2 hs0e) s hs)).symm
  · intro j F M hFm hFb
    have hM_nn : 0 ≤ M := (norm_nonneg (F s₀)).trans (hFb s₀ (left_mem_Icc.2 hs0e))
    have hcont : ContinuousOn (modeZeroSol j s₀ F) (Icc s₀ s_e) := by
      rw [Metric.continuousOn_iff]
      intro t ht ε hε
      refine ⟨ε / (M + 1), div_pos hε (by linarith), fun s hs hds => ?_⟩
      rw [dist_eq_norm]
      have hsub : modeZeroSol j s₀ F s - modeZeroSol j s₀ F t = ∫ τ in t..s, F τ := by
        unfold modeZeroSol
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hint_of hFm hFb s₀ (left_mem_Icc.2 hs0e) t ht) (hint_of hFm hFb t ht s hs)
        exact (eq_sub_of_add_eq' hadd).symm
      rw [hsub]
      have hnbd : ‖∫ τ in t..s, F τ‖ ≤ M * |s - t| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ =>
          hFb τ ((uIcc_subset_Icc ht hs) (uIoc_subset_uIcc hτ))
      have hds' : |s - t| < ε / (M + 1) := by rwa [Real.dist_eq] at hds
      calc ‖∫ τ in t..s, F τ‖ ≤ M * |s - t| := hnbd
        _ ≤ (M + 1) * |s - t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hds' (by linarith)
        _ = ε := mul_div_cancel₀ _ (by linarith)
    refine ⟨hcont, fun s₁ hs₁ s₂ hs₂ => ⟨hint_of hFm hFb s₁ hs₁ s₂ hs₂, ?_⟩, fun s hs => ?_⟩
    · unfold modeZeroSol
      exact (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
        (hint_of hFm hFb s₀ (left_mem_Icc.2 hs0e) s₁ hs₁) (hint_of hFm hFb s₁ hs₁ s₂ hs₂))).symm
    · have hω_min : ∃ m_ω : ℝ, 0 < m_ω ∧ ∀ t ∈ Icc s₀ s_e, m_ω ≤ wt t := by
        obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨s₀, left_mem_Icc.2 hs0e⟩ hwt_cont
        exact ⟨wt t₀, hwt_pos t₀ ht₀, fun t ht => hmin ht⟩
      obtain ⟨m_ω, hmω_pos, hmω⟩ := hω_min
      have hF_w_int : ∀ a₁ a₂, a₁ ∈ Icc s₀ s_e → a₂ ∈ Icc s₀ s_e →
          IntervalIntegrable (fun τ => ‖F τ‖ / wt τ) volume a₁ a₂ := fun a₁ a₂ ha₁ ha₂ => by
        rw [intervalIntegrable_iff]
        have hIcc : IntegrableOn (fun τ => ‖F τ‖ / wt τ) (Icc s₀ s_e) volume := by
          refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M / m_ω)).mono'
            (aestronglyMeasurable_norm_div_Icc hFm hwt_cont hwt_pos) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (hwt_pos τ hτ).le)]
          exact div_le_div₀ hM_nn (hFb τ hτ) hmω_pos (hmω τ hτ)
        exact hIcc.mono_set (Ioc_subset_Icc_self.trans (uIcc_subset_Icc ha₁ ha₂))
      have h1 : ‖modeZeroSol j s₀ F s‖ ≤ ∫ τ in s₀..s, ‖F τ‖ :=
        intervalIntegral.norm_integral_le_integral_norm hs.1
      have h2 : (∫ τ in s₀..s, ‖F τ‖) / wt s ≤ ∫ τ in s₀..s, ‖F τ‖ / wt τ := by
        rw [div_eq_inv_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hs.1
          (((hint_of hFm hFb s₀ (left_mem_Icc.2 hs0e) s hs).norm).const_mul (wt s)⁻¹)
          (hF_w_int s₀ s (left_mem_Icc.2 hs0e) hs) fun τ hτ => ?_
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (hwt_pos τ ⟨hτ.1, hτ.2.trans hs.2⟩) (hwt_mono ⟨hτ.1, hτ.2.trans hs.2⟩ hs hτ.2))
          (norm_nonneg _)
      have h3 : (∫ τ in s₀..s, ‖F τ‖ / wt τ) ≤ ∫ τ in s₀..s_e, ‖F τ‖ / wt τ := by
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          (hF_w_int s₀ s (left_mem_Icc.2 hs0e) hs) (hF_w_int s s_e hs (right_mem_Icc.2 hs0e))
        have hnn : 0 ≤ ∫ τ in s..s_e, ‖F τ‖ / wt τ :=
          intervalIntegral.integral_nonneg hs.2 fun τ hτ =>
            div_nonneg (norm_nonneg _) (hwt_pos τ ⟨hs.1.trans hτ.1, hτ.2⟩).le
        linarith
      calc ‖modeZeroSol j s₀ F s‖ / wt s ≤ (∫ τ in s₀..s, ‖F τ‖) / wt s :=
            div_le_div_of_nonneg_right h1 (hwt_pos s hs).le
        _ ≤ ∫ τ in s₀..s, ‖F τ‖ / wt τ := h2
        _ ≤ ∫ τ in s₀..s_e, ‖F τ‖ / wt τ := h3

/-- Exact `B • opMultY` splitting of `opDCLM` and `opKCLM` (from `opDCLM_sub_eq` / `opKCLM_sub_eq`). -/
lemma opDK_split_multY {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ B : ℝ}
    (hκ : 0 < κ) (hB : 0 ≤ B) :
    opDCLM hS hκ hB = B • opMultY hS + opDCLM hS hκ le_rfl ∧
    opKCLM hS hκ hB = B • opMultY hS + opKCLM hS hκ le_rfl := by
  have hzero_symm : ∀ (K : ℝ × ℝ → ℝ) (hK : ContinuousOn K (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi)),
      (∀ p, K p = 0) → symmIntOpCLM hS.strip.lo_lt_hi.le K hK = 0 := fun K hK h0 => by
    ext e : 1; refine L2Eplus.ext ?_
    filter_upwards [symmIntOpCLM_coeFn hS.strip.lo_lt_hi.le K hK e,
      ae_μEplus_iff.1 (Lp.coeFn_zero ℝ 2 (μEplus S.P.lo S.P.hi))] with y h1 h2
    have h0e : ((0 : L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi) e : L2Eplus S.P.lo S.P.hi) = 0 := rfl
    rw [h1, h0e, h2]; simp [h0]
  constructor
  · have h := opDCLM_sub_eq hS hκ hκ le_rfl hB
    rw [sub_zero, hzero_symm _ _ (fun p => by simp), add_zero] at h
    exact eq_add_of_sub_eq h
  · have h := opKCLM_sub_eq hS hκ hκ le_rfl hB
    rw [sub_zero, hzero_symm _ _ (fun p => by simp), add_zero] at h
    exact eq_add_of_sub_eq h

/-- **Very-small-`k` (`0 < k ≤ D.Q ^ (-3010 : ℝ)`) skew-cancelled `L²` pair bound (`sqg.tex` l.1629):**
cancelling the symmetric `κ * B • opMultY` term via `skew_pair_energy_cancel` leaves only
`C_p * κ * ellRaw κ`, whose integral over `[D.s₀, D.s_e]` is `≤ 11 * C_p * Q^{-7} ≤ 11 * C_p`,
yielding a uniform weighted `L²` bound `‖ef s‖ / D.wt s ≤ C_sm * ∫ ‖g‖ / D.wt` for ALL
bounded `AEStronglyMeasurable` forcing `g` and `ef(D.s₀) = 0`! -/
theorem very_small_k_pair_bound {S : Shear} {c C cr Cr α₀ C_fr : ℝ} (hS : GoodShear S c C) :
    ∃ C_sm L₀ : ℝ, 0 < C_sm ∧ 1 ≤ L₀ ∧
      ∀ (D : SmoothCoeffsData S cr Cr α₀ C_fr), L₀ ≤ D.L →
        ∀ {k : ℝ} (hk : 0 < k), k ≤ D.Q ^ (-3010 : ℝ) →
          let M := D.toSmoothMode hk le_rfl (D.s0_lt_se hS) le_rfl
          ∀ {g : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi} {M_g : ℝ},
            AEStronglyMeasurable g (volume.restrict (Icc D.s₀ D.s_e)) →
            (∀ τ ∈ Icc D.s₀ D.s_e, ‖g τ‖ ≤ M_g) →
            ∀ (ef : C(Icc D.s₀ D.s_e, L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi)),
              ef ⟨D.s₀, left_mem_Icc.2 (D.s0_lt_se hS).le⟩ = 0 →
              (∀ t : Icc D.s₀ D.s_e,
                ef t = ∫ τ in D.s₀..(t : ℝ),
                  (pairOp (M.κ τ) (opDExt hS M τ) (opKExt hS M τ)
                    (ef (Set.projIcc D.s₀ D.s_e (D.s0_lt_se hS).le τ)) + g τ)) →
              ∀ s : Icc D.s₀ D.s_e,
                ‖ef s‖ / D.wt s ≤ C_sm * ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ := by
  obtain ⟨C_p, hCp_pos, hCp⟩ := opDK_opNorm_le_blocks hS
  set C_sm : ℝ := 2 * exp (22 * C_p)
  set L₀ : ℝ := exp 1
  refine ⟨C_sm, L₀, by positivity, one_le_exp zero_le_one, fun D hL {k} hk hk_hi => ?_⟩
  have hQ_ge2 : 2 ≤ D.Q := by
    rw [D.hQ_eq]
    have hlog : 1 ≤ log D.L := by
      calc (1 : ℝ) = log (exp 1) := (log_exp 1).symm
        _ ≤ log D.L := log_le_log (exp_pos 1) hL
    have hsq : 1 ≤ log D.L ^ 2 := by nlinarith
    exact (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ exp 1).trans (exp_le_exp.2 hsq)
  have hs0e : D.s₀ < D.s_e := D.s0_lt_se hS
  let M := D.toSmoothMode hk le_rfl hs0e le_rfl
  let I := Icc D.s₀ D.s_e
  let proj := Set.projIcc D.s₀ D.s_e hs0e.le
  let Aop := fun τ => pairOp (M.κ τ) (opDExt hS M τ) (opKExt hS M τ)
  have hAop_cont : ContinuousOn Aop I := continuousOn_pairOpExt hS M
  -- First prove the bound for `ContinuousOn g I` via `skew_pair_energy_cancel` + `two_sided_sqrt_gronwall`!
  have hcont_case : ∀ (g : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi),
      ContinuousOn g I →
      ∀ (ef : C(I, L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi)),
        ef ⟨D.s₀, left_mem_Icc.2 hs0e.le⟩ = 0 →
        (∀ t : I, ef t = ∫ τ in D.s₀..(t : ℝ), (Aop τ (ef (proj τ)) + g τ)) →
        ∀ s : I, ‖ef s‖ / D.wt s ≤ C_sm * ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ := by
    intro g hg_cont ef hef0 hmild s
    have hmild' : ∀ t : I, ef t = ef ⟨D.s₀, left_mem_Icc.2 hs0e.le⟩ +
        ∫ τ in D.s₀..(t : ℝ), (Aop τ (ef (proj τ)) + g τ) := fun t => by rw [hef0, zero_add]; exact hmild t
    have hd_ef := linear_banach_ode_hasDerivWithinAt hs0e.le (left_mem_Icc.2 hs0e.le) Aop g hAop_cont hg_cont ef hmild'
    let r : ℝ → ℝ := fun t => 2 * C_p * (M.κ t * ellRaw (M.κ t))
    have hr_cont : ContinuousOn r I := by
      have hell_cont : ContinuousOn (fun t => ellRaw (M.κ t)) I := by
        unfold ellRaw
        exact continuousOn_const.add (ContinuousOn.sup
          ((continuousOn_const.div M.κ_cont fun t ht => (M.κ_pos t ht).ne').log fun t ht =>
            ne_of_gt (div_pos one_pos (M.κ_pos t ht))) continuousOn_const)
      exact continuousOn_const.mul (M.κ_cont.mul hell_cont)
    have hr_nn : ∀ t ∈ I, 0 ≤ r t := fun t ht =>
      mul_nonneg (by positivity) (mul_nonneg (M.κ_pos t ht).le (ellRaw_pos _).le)
    let e_fn : ℝ → L2Eplus S.P.lo S.P.hi := fun t => (ef (proj t)).1
    let f_fn : ℝ → L2Eplus S.P.lo S.P.hi := fun t => (ef (proj t)).2
    let En : ℝ → ℝ := fun t => ‖e_fn t‖ ^ 2 + ‖f_fn t‖ ^ 2
    have hde : ∀ t ∈ I, HasDerivWithinAt e_fn (Aop t (ef (proj t)) + g t).1 I t := fun t ht =>
      (ContinuousLinearMap.fst ℝ (L2Eplus S.P.lo S.P.hi) (L2Eplus S.P.lo S.P.hi)).hasFDerivAt.comp_hasDerivWithinAt t (hd_ef t ht)
    have hdf : ∀ t ∈ I, HasDerivWithinAt f_fn (Aop t (ef (proj t)) + g t).2 I t := fun t ht =>
      (ContinuousLinearMap.snd ℝ (L2Eplus S.P.lo S.P.hi) (L2Eplus S.P.lo S.P.hi)).hasFDerivAt.comp_hasDerivWithinAt t (hd_ef t ht)
    let En' : ℝ → ℝ := fun t =>
      2 * ⟪e_fn t, (Aop t (ef (proj t)) + g t).1⟫ + 2 * ⟪f_fn t, (Aop t (ef (proj t)) + g t).2⟫
    have hdEn : ∀ t ∈ I, HasDerivWithinAt En (En' t) I t := fun t ht => by
      have hsum := ((hde t ht).inner ℝ (hde t ht)).add ((hdf t ht).inner ℝ (hdf t ht))
      have heq : ((fun τ => ⟪e_fn τ, e_fn τ⟫) + fun τ => ⟪f_fn τ, f_fn τ⟫) = En := by
        ext τ; simp [Pi.add_apply, En]
      rw [heq] at hsum
      convert hsum using 1
      dsimp only [En']; rw [real_inner_comm _ (e_fn t), real_inner_comm _ (f_fn t)]; ring
    have hEn'_bd : ∀ t ∈ I, |En' t| ≤ 2 * r t * En t + 2 * √(En t) * (2 * ‖g t‖) := fun t ht => by
      have hκt := M.κ_pos t ht
      have hBt := M.B_nn ht
      have hDK := opDK_split_multY hS hκt hBt
      have hDeq : opDExt hS M t = opDCLM hS hκt hBt := opDExt_eq hS M ht
      have hKeq : opKExt hS M t = opKCLM hS hκt hBt := opKExt_eq hS M ht
      -- Rewrite `(Aop t (ef (proj t)) + g t)` in skew-cancelled form!
      let R1 : L2Eplus S.P.lo S.P.hi := M.κ t • opKCLM hS hκt le_rfl (f_fn t) + (g t).1
      let R2 : L2Eplus S.P.lo S.P.hi := -(M.κ t • opDCLM hS hκt le_rfl (e_fn t)) + (g t).2
      have h1_eq : (Aop t (ef (proj t)) + g t).1 = (M.κ t * M.B t) • opMultY hS (f_fn t) + R1 := by
        dsimp only [Aop, R1, f_fn]; rw [Prod.fst_add, pairOp_apply, hKeq, hDK.2]
        change M.κ t • (M.B t • opMultY hS (ef (proj t)).2 + opKCLM hS hκt le_rfl (ef (proj t)).2) + (g t).1 = _
        rw [smul_add, smul_smul]; abel
      have h2_eq : (Aop t (ef (proj t)) + g t).2 = -((M.κ t * M.B t) • opMultY hS (e_fn t)) + R2 := by
        dsimp only [Aop, R2, e_fn]; rw [Prod.snd_add, pairOp_apply, hDeq, hDK.1]; dsimp only
        rw [neg_smul]
        change -(M.κ t • (M.B t • opMultY hS (ef (proj t)).1 + opDCLM hS hκt le_rfl (ef (proj t)).1)) + (g t).2 = _
        rw [smul_add, smul_smul, neg_add]; abel
      have hcancel := skew_pair_energy_cancel (opMultY hS) (fun x y => opMultY_isSymmetric hS x y)
        (M.κ t * M.B t) (e_fn t) (f_fn t) R1 R2
      dsimp only at hcancel
      have hEn'_eq : En' t = 2 * ⟪e_fn t, R1⟫ + 2 * ⟪f_fn t, R2⟫ := by
        dsimp only [En']; rw [h1_eq, h2_eq]; exact hcancel
      rw [hEn'_eq]
      have he_le : ‖e_fn t‖ ≤ √(En t) := by
        nth_rw 1 [← sqrt_sq (norm_nonneg _)]; exact sqrt_le_sqrt (by dsimp [En]; linarith [sq_nonneg ‖f_fn t‖])
      have hf_le : ‖f_fn t‖ ≤ √(En t) := by
        nth_rw 1 [← sqrt_sq (norm_nonneg _)]; exact sqrt_le_sqrt (by dsimp [En]; linarith [sq_nonneg ‖e_fn t‖])
      have hsqE : √(En t) * √(En t) = En t := mul_self_sqrt (by dsimp [En]; positivity)
      have hDK0 := hCp hκt le_rfl
      rw [add_zero, mul_one] at hDK0
      have hR1 : ‖R1‖ ≤ (1 / 2 : ℝ) * r t * √(En t) + ‖g t‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ (norm_fst_le (g t)))
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκt]
        calc M.κ t * ‖opKCLM hS hκt le_rfl (f_fn t)‖
            ≤ M.κ t * (‖opKCLM hS hκt le_rfl‖ * ‖f_fn t‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hκt.le
          _ ≤ M.κ t * ((C_p * ellRaw (M.κ t)) * √(En t)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hDK0.2 hf_le (norm_nonneg _) (by have := ellRaw_pos (M.κ t); positivity)) hκt.le
          _ = (1 / 2 : ℝ) * r t * √(En t) := by dsimp [r]; ring
      have hR2 : ‖R2‖ ≤ (1 / 2 : ℝ) * r t * √(En t) + ‖g t‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ (norm_snd_le (g t)))
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hκt]
        calc M.κ t * ‖opDCLM hS hκt le_rfl (e_fn t)‖
            ≤ M.κ t * (‖opDCLM hS hκt le_rfl‖ * ‖e_fn t‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hκt.le
          _ ≤ M.κ t * ((C_p * ellRaw (M.κ t)) * √(En t)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hDK0.1 he_le (norm_nonneg _) (by have := ellRaw_pos (M.κ t); positivity)) hκt.le
          _ = (1 / 2 : ℝ) * r t * √(En t) := by dsimp [r]; ring
      have hi1 : |⟪e_fn t, R1⟫| ≤ (1 / 2 : ℝ) * r t * En t + √(En t) * ‖g t‖ := by
        calc |⟪e_fn t, R1⟫| ≤ ‖e_fn t‖ * ‖R1‖ := abs_real_inner_le_norm _ _
          _ ≤ √(En t) * ((1 / 2 : ℝ) * r t * √(En t) + ‖g t‖) := mul_le_mul he_le hR1 (norm_nonneg _) (sqrt_nonneg _)
          _ = (1 / 2 : ℝ) * r t * (√(En t) * √(En t)) + √(En t) * ‖g t‖ := by ring
          _ = (1 / 2 : ℝ) * r t * En t + √(En t) * ‖g t‖ := by rw [hsqE]
      have hi2 : |⟪f_fn t, R2⟫| ≤ (1 / 2 : ℝ) * r t * En t + √(En t) * ‖g t‖ := by
        calc |⟪f_fn t, R2⟫| ≤ ‖f_fn t‖ * ‖R2‖ := abs_real_inner_le_norm _ _
          _ ≤ √(En t) * ((1 / 2 : ℝ) * r t * √(En t) + ‖g t‖) := mul_le_mul hf_le hR2 (norm_nonneg _) (sqrt_nonneg _)
          _ = (1 / 2 : ℝ) * r t * (√(En t) * √(En t)) + √(En t) * ‖g t‖ := by ring
          _ = (1 / 2 : ℝ) * r t * En t + √(En t) * ‖g t‖ := by rw [hsqE]
      have habs := abs_add_le (2 * ⟪e_fn t, R1⟫) (2 * ⟪f_fn t, R2⟫)
      rw [abs_mul (2 : ℝ), abs_mul (2 : ℝ), show |(2 : ℝ)| = 2 by norm_num] at habs; linarith
    -- Bound `∫_{D.s₀}^s r ≤ 22 * C_p` using `very_small_k_direct_cost` + `mul_ellRaw_mono`!
    have hint_r : (∫ t in D.s₀..D.s_e, r t) ≤ 22 * C_p := by
      have hlam_s0 : D.lam D.s₀ = D.Q ^ (3000 : ℝ) := by
        rw [D.hlam_s0, show (3000 : ℝ) = (3000 : ℕ) by norm_num, rpow_natCast]
      have hvsk := (very_small_k_direct_cost hQ_ge2 hk hk_hi (D.hlam_pos D.s₀ (left_mem_Icc.2 hs0e.le))
        hlam_s0.le (by simpa [rpow_two] using D.se_sub_s0_le hS)).2
      have hQ_neg7 : D.Q ^ (-7 : ℝ) ≤ 1 := by
        rw [rpow_neg D.Q_pos.le]
        exact inv_le_one_of_one_le₀ (one_le_rpow D.Q_ge_one (by norm_num))
      have hmono := intervalIntegral.integral_mono_on hs0e.le (hr_cont.intervalIntegrable_of_Icc hs0e.le)
        (intervalIntegrable_const (μ := volume)) (fun t ht => by
          have hκ_le : M.κ t ≤ k * D.lam D.s₀ := mul_le_mul_of_nonneg_left
            (D.lam_antitone (left_mem_Icc.2 hs0e.le) ht ht.1) hk.le
          exact mul_le_mul_of_nonneg_left (mul_ellRaw_mono (M.κ_pos t ht) hκ_le) (by positivity))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      calc ∫ t in D.s₀..D.s_e, r t
          ≤ (D.s_e - D.s₀) * (2 * C_p * ((k * D.lam D.s₀) * ellRaw (k * D.lam D.s₀))) := hmono
        _ = 2 * C_p * ((D.s_e - D.s₀) * ((k * D.lam D.s₀) * ellRaw (k * D.lam D.s₀))) := by ring
        _ ≤ 2 * C_p * (11 * D.Q ^ (-7 : ℝ)) := mul_le_mul_of_nonneg_left hvsk (by positivity)
        _ ≤ 2 * C_p * 11 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 22 * C_p := by ring
    -- Apply `two_sided_sqrt_gronwall` on `[D.s₀, s]` (restricting via `s.2`!)
    have hgron : √(En s) ≤ C_sm * ∫ τ in D.s₀..(s : ℝ), ‖g τ‖ := by
      rcases eq_or_lt_of_le s.2.1 with hs_eq | hs_lt
      · have hs_pt : s = ⟨D.s₀, left_mem_Icc.2 hs0e.le⟩ := Subtype.ext hs_eq.symm
        have hEn0 : En s = 0 := by
          dsimp [En, e_fn, f_fn, proj]; rw [Set.projIcc_of_mem hs0e.le s.2, hs_pt, hef0]; simp
        rw [hEn0, sqrt_zero, hs_eq, intervalIntegral.integral_same, mul_zero]
      · have hsub_s : Icc D.s₀ (s : ℝ) ⊆ I := Icc_subset_Icc le_rfl s.2.2
        have hg_s := two_sided_sqrt_gronwall (left_mem_Icc.2 hs_lt.le) (right_mem_Icc.2 hs_lt.le)
          (fun t _ => by dsimp [En]; positivity)
          (fun t ht => (hdEn t (hsub_s ht)).mono hsub_s)
          (hr_cont.mono hsub_s) ((continuousOn_const.mul hg_cont.norm).mono hsub_s)
          (fun t ht => hr_nn t (hsub_s ht)) (fun t _ => mul_nonneg two_pos.le (norm_nonneg _))
          (fun t ht => hEn'_bd t (hsub_s ht))
        have hEn0 : En D.s₀ = 0 := by
          dsimp [En, e_fn, f_fn, proj]
          rw [Set.projIcc_of_mem hs0e.le (left_mem_Icc.2 hs0e.le), hef0]; simp
        rw [hEn0, sqrt_zero, zero_add, intervalIntegral.integral_const_mul] at hg_s
        have hr_sub : (∫ τ in D.s₀..(s : ℝ), r τ) ≤ ∫ τ in D.s₀..D.s_e, r τ := by
          have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            ((hr_cont.mono hsub_s).intervalIntegrable_of_Icc hs_lt.le)
            ((hr_cont.mono (Icc_subset_Icc s.2.1 le_rfl)).intervalIntegrable_of_Icc s.2.2)
          have hnn : 0 ≤ ∫ τ in (s : ℝ)..D.s_e, r τ :=
            intervalIntegral.integral_nonneg s.2.2 fun τ hτ => hr_nn τ ⟨s.2.1.trans hτ.1, hτ.2⟩
          linarith
        have hexp_le : exp (∫ τ in D.s₀..(s : ℝ), r τ) ≤ exp (22 * C_p) :=
          exp_le_exp.2 (hr_sub.trans hint_r)
        have hg_nn : 0 ≤ ∫ τ in D.s₀..(s : ℝ), ‖g τ‖ :=
          intervalIntegral.integral_nonneg hs_lt.le fun _ _ => norm_nonneg _
        have hg_s' : √(En s) ≤ exp (∫ τ in D.s₀..(s : ℝ), r τ) * (2 * ∫ τ in D.s₀..(s : ℝ), ‖g τ‖) := by
          simpa [r, intervalIntegral.integral_const_mul] using hg_s
        calc √(En s) ≤ exp (∫ τ in D.s₀..(s : ℝ), r τ) * (2 * ∫ τ in D.s₀..(s : ℝ), ‖g τ‖) := hg_s'
          _ ≤ exp (22 * C_p) * (2 * ∫ τ in D.s₀..(s : ℝ), ‖g τ‖) :=
              mul_le_mul_of_nonneg_right hexp_le (by positivity)
          _ = C_sm * ∫ τ in D.s₀..(s : ℝ), ‖g τ‖ := by dsimp [C_sm]; ring
    have hnorm_s : ‖ef s‖ ≤ √(En s) := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · nth_rw 1 [← sqrt_sq (norm_nonneg _)]; apply sqrt_le_sqrt
        dsimp [En, e_fn, proj]; rw [Set.projIcc_of_mem hs0e.le s.2]; linarith [sq_nonneg ‖f_fn s‖]
      · nth_rw 1 [← sqrt_sq (norm_nonneg _)]; apply sqrt_le_sqrt
        dsimp [En, f_fn, proj]; rw [Set.projIcc_of_mem hs0e.le s.2]; linarith [sq_nonneg ‖e_fn s‖]
    have hwt_pres := weight_forward_preservation s.2.1 (by positivity : (0 : ℝ) ≤ C_sm) le_rfl
      (fun w _ => D.wt_pos w) ((D.wt_mono hS).monotoneOn _)
      (hg_cont.norm.mono (Icc_subset_Icc le_rfl s.2.2))
      (D.wt_continuous.continuousOn.mono (Icc_subset_Icc le_rfl s.2.2))
      (fun _ _ => norm_nonneg _)
      (show ‖ef s‖ ≤ C_sm * (0 + ∫ τ in D.s₀..(s : ℝ), ‖g τ‖) by rw [zero_add]; exact hnorm_s.trans hgron)
    rw [zero_div, zero_add] at hwt_pres
    have htail : (∫ τ in D.s₀..(s : ℝ), ‖g τ‖ / D.wt τ) ≤ ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ := by
      have hcw := hg_cont.norm.div D.wt_continuous.continuousOn fun w _ => (D.wt_pos w).ne'
      have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hcw.mono (Icc_subset_Icc le_rfl s.2.2)).intervalIntegrable_of_Icc s.2.1)
        ((hcw.mono (Icc_subset_Icc s.2.1 le_rfl)).intervalIntegrable_of_Icc s.2.2)
      have hnn : 0 ≤ ∫ τ in (s : ℝ)..D.s_e, ‖g τ‖ / D.wt τ :=
        intervalIntegral.integral_nonneg s.2.2 fun τ _ => div_nonneg (norm_nonneg _) (D.wt_pos τ).le
      dsimp only [Pi.div_apply] at hsp
      linarith
    exact hwt_pres.trans (mul_le_mul_of_nonneg_left htail (by positivity))
  -- Lift from `ContinuousOn g` to arbitrary bounded `AEStronglyMeasurable g` via `L¹` approximation!
  dsimp only
  intro g M_g hg_meas hg_bd ef hef0 hmild s
  obtain ⟨M_A0, hMA0⟩ := isCompact_Icc.exists_bound_of_continuousOn hAop_cont
  set M_A : ℝ := max M_A0 0
  have hMA_nn : 0 ≤ M_A := le_max_right _ _
  have hA_bd : ∀ τ ∈ I, ‖Aop τ‖ ≤ M_A := fun τ hτ => (hMA0 τ hτ).trans (le_max_left _ _)
  have hA_meas : AEStronglyMeasurable Aop (volume.restrict I) := continuousOn_aestronglyMeasurable_Icc hAop_cont
  set m_ω : ℝ := D.wt D.s₀
  have hmω_pos : 0 < m_ω := D.wt_pos D.s₀
  have hmω : ∀ τ ∈ I, m_ω ≤ D.wt τ := fun τ hτ => D.wt_mono hS hτ.1
  set C_stab : ℝ := 2 * exp ((2 * M_A + 1) * (D.s_e - D.s₀))
  set C_tot : ℝ := m_ω⁻¹ * (C_stab + C_sm) + 1
  have hCtot_pos : 0 < C_tot := by positivity
  have hg_mem : MemLp g 1 (volume.restrict I) := memLp_one_Icc_of_bdd hg_meas hg_bd
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ : ℝ := ε / C_tot
  have hδ_pos : 0 < δ := div_pos hε hCtot_pos
  obtain ⟨G, hG_cont, hG_L1⟩ := exists_continuous_L1_approx_Icc hs0e.le hδ_pos hg_mem
  obtain ⟨M_G0, hMG0⟩ := isCompact_Icc.exists_bound_of_continuousOn hG_cont.continuousOn
  set M_both : ℝ := max (max M_g M_G0) 0
  have hg_le : ∀ τ ∈ I, ‖g τ‖ ≤ M_both := fun τ hτ => (hg_bd τ hτ).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hG_le : ∀ τ ∈ I, ‖G τ‖ ≤ M_both := fun τ hτ => (hMG0 τ hτ).trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨efG, hefG_mild, _⟩ := linear_banach_ode_exists_unique hs0e.le (left_mem_Icc.2 hs0e.le)
    hMA_nn (le_max_right _ _) Aop G hA_meas hG_cont.aestronglyMeasurable hA_bd hG_le 0
  have hefG0 : efG ⟨D.s₀, left_mem_Icc.2 hs0e.le⟩ = 0 := by simpa using hefG_mild ⟨D.s₀, left_mem_Icc.2 hs0e.le⟩
  have hdiff_s := linear_banach_ode_L1_stability hs0e.le (left_mem_Icc.2 hs0e.le) hMA_nn (le_max_right _ _)
    Aop g G hA_meas hg_meas hG_cont.aestronglyMeasurable hA_bd hg_le hG_le 0 0 ef efG
    (fun t => by rw [zero_add]; exact hmild t) hefG_mild s
  rw [sub_self, norm_zero, zero_add] at hdiff_s
  have hdiff_s' : ‖ef s - efG s‖ ≤ C_stab * δ := hdiff_s.trans (mul_le_mul_of_nonneg_left hG_L1 (by positivity))
  have hbdG := hcont_case G hG_cont.continuousOn efG hefG0 (fun t => by simpa using hefG_mild t) s
  have hg_w_int : IntervalIntegrable (fun τ => ‖g τ‖ / D.wt τ) volume D.s₀ D.s_e := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs0e.le]
    refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_both / m_ω)).mono'
      (aestronglyMeasurable_norm_div_Icc hg_meas D.wt_continuous.continuousOn fun τ _ => D.wt_pos τ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (D.wt_pos τ).le)]
    exact div_le_div₀ (le_max_right _ _) (hg_le τ hτ) hmω_pos (hmω τ hτ)
  have hG_w_int : IntervalIntegrable (fun τ => ‖G τ‖ / D.wt τ) volume D.s₀ D.s_e :=
    (hG_cont.continuousOn.norm.div D.wt_continuous.continuousOn fun τ _ => (D.wt_pos τ).ne').intervalIntegrable_of_Icc hs0e.le
  have hdiff_ii : IntervalIntegrable (fun τ => ‖g τ - G τ‖) volume D.s₀ D.s_e := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs0e.le]
    exact (memLp_one_iff_integrable.1 (hg_mem.sub (memLp_one_Icc_of_bdd hG_cont.aestronglyMeasurable hG_le))).norm
  have hG_int_le : (∫ τ in D.s₀..D.s_e, ‖G τ‖ / D.wt τ) ≤ (∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) + m_ω⁻¹ * δ := by
    have hmono := intervalIntegral.integral_mono_on hs0e.le hG_w_int (hg_w_int.add (hdiff_ii.const_mul m_ω⁻¹))
      fun τ hτ => by
        have htri : ‖G τ‖ ≤ ‖g τ‖ + ‖g τ - G τ‖ := by
          have := norm_add_le (g τ) (G τ - g τ); rwa [add_sub_cancel, norm_sub_rev] at this
        calc ‖G τ‖ / D.wt τ ≤ (‖g τ‖ + ‖g τ - G τ‖) / D.wt τ := div_le_div_of_nonneg_right htri (D.wt_pos τ).le
          _ = ‖g τ‖ / D.wt τ + ‖g τ - G τ‖ / D.wt τ := add_div _ _ _
          _ ≤ ‖g τ‖ / D.wt τ + ‖g τ - G τ‖ / m_ω :=
              add_le_add le_rfl (div_le_div₀ (norm_nonneg _) le_rfl hmω_pos (hmω τ hτ))
          _ = ‖g τ‖ / D.wt τ + m_ω⁻¹ * ‖g τ - G τ‖ := by rw [div_eq_inv_mul ‖g τ - G τ‖]
    rw [intervalIntegral.integral_add hg_w_int (hdiff_ii.const_mul m_ω⁻¹),
      intervalIntegral.integral_const_mul] at hmono
    exact hmono.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hG_L1 (inv_pos.2 hmω_pos).le))
  have hLHS : ‖ef s‖ / D.wt s ≤ ‖efG s‖ / D.wt s + m_ω⁻¹ * C_stab * δ := by
    have htri : ‖ef s‖ ≤ ‖efG s‖ + ‖ef s - efG s‖ := by
      have := norm_add_le (efG s) (ef s - efG s); rwa [add_sub_cancel] at this
    calc ‖ef s‖ / D.wt s ≤ (‖efG s‖ + ‖ef s - efG s‖) / D.wt s := div_le_div_of_nonneg_right htri (D.wt_pos s).le
      _ = ‖efG s‖ / D.wt s + ‖ef s - efG s‖ / D.wt s := add_div _ _ _
      _ ≤ ‖efG s‖ / D.wt s + (C_stab * δ) / m_ω :=
          add_le_add le_rfl (div_le_div₀ (by positivity) hdiff_s' hmω_pos (hmω s s.2))
      _ = ‖efG s‖ / D.wt s + m_ω⁻¹ * C_stab * δ := by rw [div_eq_inv_mul (C_stab * δ)]; ring
  calc ‖ef s‖ / D.wt s ≤ ‖efG s‖ / D.wt s + m_ω⁻¹ * C_stab * δ := hLHS
    _ ≤ C_sm * ((∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) + m_ω⁻¹ * δ) + m_ω⁻¹ * C_stab * δ :=
        add_le_add (hbdG.trans (mul_le_mul_of_nonneg_left hG_int_le (by positivity))) le_rfl
    _ = C_sm * (∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) + (m_ω⁻¹ * (C_stab + C_sm)) * δ := by ring
    _ ≤ C_sm * (∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) + C_tot * δ := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by dsimp [C_tot]; linarith) hδ_pos.le)
    _ = C_sm * (∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) + ε := by dsimp [δ]; rw [mul_div_cancel₀ _ hCtot_pos.ne']

/-! ### Part 3: Pair inclusion, isometric rotation `rotPairCLM`, `frozenGrowCoord`, and `eigenLiftPair` -/

/-- Pair-product inclusion `H1D lo hi j × H1D lo hi j →L[ℝ] H1D lo hi i × H1D lo hi i` for `i ≤ j`. -/
def inclPairCLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {i j : ℕ} (hij : i ≤ j) :
    (H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) →L[ℝ]
      (H1D S.P.lo S.P.hi i × H1D S.P.lo S.P.hi i) :=
  ((H1D.inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi hij).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((H1D.inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi hij).comp (ContinuousLinearMap.snd ℝ _ _))

@[simp] lemma inclPairCLM_apply {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {i j : ℕ} (hij : i ≤ j)
    (ab : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) :
    inclPairCLM hS hij ab =
      (H1D.inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi hij ab.1,
       H1D.inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi hij ab.2) := rfl

lemma inclPairCLM_graphOpPair {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {i j : ℕ} (hij : i ≤ j)
    {κ : ℝ} (hκ : 0 < κ) (B : ℝ) (ab : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) :
    inclPairCLM hS hij (graphOpPair hS j hκ B ab) = graphOpPair hS i hκ B (inclPairCLM hS hij ab) :=
  graphOpPair_inclCLM hS hij hκ B ab

lemma toPair1CLM_inclPairCLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {i j : ℕ} (hij : i ≤ j)
    (ab : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) :
    toPair1CLM hS i (inclPairCLM hS hij ab) = toPair1CLM hS j ab := by
  have h0 : ∀ u : H1D S.P.lo S.P.hi j,
      H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi i 0
        (H1D.inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi hij u) =
      H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 u := fun u => by
    ext1
    filter_upwards [H1D.derivL2CLM_coeFn hS.strip.lo_pos hS.strip.lo_lt_hi i 0 (Nat.zero_le i) _,
      H1D.derivL2CLM_coeFn hS.strip.lo_pos hS.strip.lo_lt_hi j 0 (Nat.zero_le j) u,
      (H1D.inclCLM_derivRep hS.strip.lo_pos hS.strip.lo_lt_hi hij u 0 (Nat.zero_le i)).1] with y h1 h2 h3
    rw [h1, h2, h3]
  apply Prod.ext <;> simp only [toPair1CLM_apply, inclPairCLM_apply, h0]

lemma toPair2CLM_inclPairCLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {i j : ℕ} (hij : i ≤ j)
    (ab : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) :
    toPair2CLM hS i (inclPairCLM hS hij ab) = toPair2CLM hS j ab := by
  have h0 : ∀ u : H1D S.P.lo S.P.hi j,
      H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi i 0
        (H1D.inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi hij u) =
      H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 u := fun u => by
    ext1
    filter_upwards [H1D.derivL2CLM_coeFn hS.strip.lo_pos hS.strip.lo_lt_hi i 0 (Nat.zero_le i) _,
      H1D.derivL2CLM_coeFn hS.strip.lo_pos hS.strip.lo_lt_hi j 0 (Nat.zero_le j) u,
      (H1D.inclCLM_derivRep hS.strip.lo_pos hS.strip.lo_lt_hi hij u 0 (Nat.zero_le i)).1] with y h1 h2 h3
    rw [h1, h2, h3]
  apply Prod.ext <;> simp only [toPair2CLM_apply, inclPairCLM_apply, h0]

/-- Isometric 90-degree rotation `(a, b) ↦ (b, -a)` on `H1D j × H1D j`:
commutes with `graphOpPair` and `inclPairCLM`, and swaps `(toPair2, toPair1) ↦ (toPair1, -toPair2)`. -/
def rotPairCLM {S : Shear} {c C : ℝ} (_hS : GoodShear S c C) (j : ℕ) :
    (H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) →L[ℝ]
      (H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) :=
  (ContinuousLinearMap.snd ℝ _ _).prod (-(ContinuousLinearMap.fst ℝ _ _))

@[simp] lemma rotPairCLM_apply {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (j : ℕ)
    (ab : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) :
    rotPairCLM hS j ab = (ab.2, -ab.1) := rfl

lemma rotPairCLM_norm {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (j : ℕ)
    (ab : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) :
    ‖rotPairCLM hS j ab‖ = ‖ab‖ := by
  simp only [rotPairCLM_apply, Prod.norm_def, norm_neg, max_comm]

lemma rotPairCLM_graphOpPair {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (j : ℕ)
    {κ : ℝ} (hκ : 0 < κ) (B : ℝ) (ab : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) :
    rotPairCLM hS j (graphOpPair hS j hκ B ab) = graphOpPair hS j hκ B (rotPairCLM hS j ab) := by
  apply Prod.ext <;> simp [rotPairCLM_apply, graphOpPair_apply]

lemma rotPairCLM_inclPairCLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {i j : ℕ} (hij : i ≤ j)
    (ab : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) :
    inclPairCLM hS hij (rotPairCLM hS j ab) = rotPairCLM hS i (inclPairCLM hS hij ab) := by
  apply Prod.ext <;> simp [rotPairCLM_apply, inclPairCLM_apply]

lemma toPair_rotPairCLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (j : ℕ)
    (ab : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) :
    toPair2CLM hS j (rotPairCLM hS j ab) = toPair1CLM hS j ab ∧
    toPair1CLM hS j (rotPairCLM hS j ab) = -toPair2CLM hS j ab := by
  constructor
  · apply Prod.ext <;> simp [toPair2CLM_apply, toPair1CLM_apply, rotPairCLM_apply]
  · apply Prod.ext <;> simp [toPair2CLM_apply, toPair1CLM_apply, rotPairCLM_apply]

/-- Frozen growing-mode linear functional on `L2Eplus × L2Eplus`:
`frozenGrowCoord hS κ (e, f) = (S.zOf κ 0 / 2) * (⟪pOfL2 hS κ 0, e⟫ + ⟪qOfL2 hS κ 0, f⟫)`.
On `toPair2 (a, b)` this equals `S.growRe κ a b`, and on `toPair1 (a, b)` this equals `-S.growIm κ a b`! -/
def frozenGrowCoord {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (κ : ℝ) :
    (L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) →L[ℝ] ℝ :=
  (S.zOf κ 0 / 2) •
    ((innerSL ℝ (pOfL2 hS κ 0)).comp (ContinuousLinearMap.fst ℝ _ _) +
     (innerSL ℝ (qOfL2 hS κ 0)).comp (ContinuousLinearMap.snd ℝ _ _))

@[simp] lemma frozenGrowCoord_apply {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (κ : ℝ)
    (v : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) :
    frozenGrowCoord hS κ v =
      (S.zOf κ 0 / 2) * (⟪pOfL2 hS κ 0, v.1⟫ + ⟪qOfL2 hS κ 0, v.2⟫) := rfl

lemma frozenGrowCoord_props {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ : ℝ}
    (hκ : 0 < κ) (hΔ : S.Delta κ 0 < 0) :
    frozenGrowCoord hS κ (qOfL2 hS κ 0, pOfL2 hS κ 0) = 1 ∧
    (∀ v : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi,
      frozenGrowCoord hS κ (pairOp κ (opDCLM hS hκ le_rfl) (opKCLM hS hκ le_rfl) v) =
        S.sigma κ 0 * frozenGrowCoord hS κ v) := by
  have htr := crit_triple_props hS hκ le_rfl hΔ
  have hz_pos : 0 < S.zOf κ 0 := htr.1
  have hDq := htr.2.2.1
  have hKP := htr.2.2.2.1
  have hqP := htr.2.2.2.2.2.2.1
  constructor
  · rw [frozenGrowCoord_apply]; dsimp only
    rw [real_inner_comm (qOfL2 hS κ 0) (pOfL2 hS κ 0), hqP]
    field_simp [hz_pos.ne']; ring
  · intro v
    simp only [frozenGrowCoord_apply, pairOp_apply, inner_smul_right, Shear.sigma]
    have h1 : ⟪pOfL2 hS κ 0, opKCLM hS hκ le_rfl v.2⟫ = S.zOf κ 0 * ⟪qOfL2 hS κ 0, v.2⟫ := by
      have hsym : ⟪opKCLM hS hκ le_rfl (pOfL2 hS κ 0), v.2⟫ = ⟪pOfL2 hS κ 0, opKCLM hS hκ le_rfl v.2⟫ :=
        opKCLM_isSymmetric hS hκ le_rfl (pOfL2 hS κ 0) v.2
      rw [← hsym, hKP, inner_smul_left, conj_trivial]
    have h2 : ⟪qOfL2 hS κ 0, opDCLM hS hκ le_rfl v.1⟫ = -S.zOf κ 0 * ⟪pOfL2 hS κ 0, v.1⟫ := by
      have hsym : ⟪opDCLM hS hκ le_rfl (qOfL2 hS κ 0), v.1⟫ = ⟪qOfL2 hS κ 0, opDCLM hS hκ le_rfl v.1⟫ :=
        opDCLM_isSymmetric hS hκ le_rfl (qOfL2 hS κ 0) v.1
      rw [← hsym, hDq, inner_smul_left, conj_trivial]
    rw [h1, h2]; ring

/-- Uniform operator-norm bound for `frozenGrowCoord hS κ` when `S.Delta κ 0 < 0`:
`‖frozenGrowCoord hS κ‖ ≤ C_fg * (1 + κ⁻¹) * ellRaw κ` (via `opKCLM_blocks_hilbert` + `vartheta`). -/
lemma frozenGrowCoord_opNorm_le {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ C_fg : ℝ, 0 < C_fg ∧ ∀ {κ : ℝ}, 0 < κ → S.Delta κ 0 < 0 →
      ‖frozenGrowCoord hS κ‖ ≤ C_fg * (1 + κ⁻¹) * ellRaw κ := by
  obtain ⟨C_p, hCp_pos, hCp⟩ := opDK_opNorm_le_blocks hS
  have hc_pos : 0 < c := hS.c_pos
  set C_fg : ℝ := C_p / √c + 1
  refine ⟨C_fg, by positivity, fun {κ} hκ hΔ => ?_⟩
  have htr := crit_triple_props hS hκ le_rfl hΔ
  have hz_pos : 0 < S.zOf κ 0 := htr.1
  have hDq := htr.2.2.1
  have hKP := htr.2.2.2.1
  have hPKP := htr.2.2.2.2.2.1
  have hqP := htr.2.2.2.2.2.2.1
  have hDK := hCp hκ le_rfl
  rw [add_zero, mul_one] at hDK
  have hP_pos : 0 < ‖pOfL2 hS κ 0‖ := by
    by_contra h0; push Not at h0
    have hP0 : pOfL2 hS κ 0 = 0 := norm_le_zero_iff.1 h0
    rw [hP0, inner_zero_right] at hqP
    linarith [inv_pos.2 hz_pos]
  have hq_pos : 0 < ‖qOfL2 hS κ 0‖ := by
    by_contra h0; push Not at h0
    have hq0 : qOfL2 hS κ 0 = 0 := norm_le_zero_iff.1 h0
    rw [hq0, inner_zero_left] at hqP
    linarith [inv_pos.2 hz_pos]
  have hP_bd : ‖pOfL2 hS κ 0‖ ≤ (√c)⁻¹ * (1 + κ⁻¹) := by
    have hcoerc := (opKCLM_blocks_hilbert hS hκ le_rfl (pOfL2 hS κ 0)).1
    rw [add_zero, div_one, hPKP] at hcoerc
    have hcs : ⟪uVec hS, pOfL2 hS κ 0⟫ ^ 2 ≤ ‖pOfL2 hS κ 0‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (uVec hS) (pOfL2 hS κ 0)) 2
      rwa [sq_abs, mul_pow, uVec_norm hS, one_pow, one_mul] at h1
    have hvt_le1 : vartheta κ 0 ≤ 1 := min_le_left (1 : ℝ) _
    have hmono : vartheta κ 0 * ‖pOfL2 hS κ 0‖ ^ 2 ≤
        vartheta κ 0 * ⟪uVec hS, pOfL2 hS κ 0⟫ ^ 2 + (‖pOfL2 hS κ 0‖ ^ 2 - ⟪uVec hS, pOfL2 hS κ 0⟫ ^ 2) := by
      nlinarith
    have hc_vt : c * vartheta κ 0 * ‖pOfL2 hS κ 0‖ ^ 2 ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left hmono hc_pos.le]
    have hell1 : 1 ≤ ell κ := by unfold ell; linarith [le_max_right (log (1 / κ)) (0 : ℝ)]
    have hvt_lo : min 1 (κ ^ 2) ≤ vartheta κ 0 := by
      unfold vartheta
      exact le_min (min_le_left (1 : ℝ) (κ ^ 2)) ((min_le_right (1 : ℝ) (κ ^ 2)).trans (by nlinarith [sq_nonneg κ]))
    have hmin_le : c * min 1 (κ ^ 2) * ‖pOfL2 hS κ 0‖ ^ 2 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvt_lo hc_pos.le) (sq_nonneg ‖pOfL2 hS κ 0‖)
      linarith
    rcases le_total 1 κ with hκ1 | hκ1
    · have hmin1 : min 1 (κ ^ 2) = 1 := min_eq_left (one_le_pow₀ hκ1)
      rw [hmin1, mul_one] at hmin_le
      have h1 : ‖pOfL2 hS κ 0‖ ≤ (√c)⁻¹ :=
        (sq_le_sq₀ (norm_nonneg _) (inv_pos.2 (sqrt_pos.2 hc_pos)).le).1 (by
          rw [inv_pow, sq_sqrt hc_pos.le, inv_eq_one_div, le_div_iff₀ hc_pos]; linarith)
      exact h1.trans (le_mul_of_one_le_right (inv_pos.2 (sqrt_pos.2 hc_pos)).le (by linarith [inv_pos.2 hκ]))
    · have hmink : min 1 (κ ^ 2) = κ ^ 2 := min_eq_right (by nlinarith)
      rw [hmink] at hmin_le
      have h1 : ‖pOfL2 hS κ 0‖ ≤ (√c)⁻¹ * κ⁻¹ :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (by
          rw [mul_pow, inv_pow, inv_pow, sq_sqrt hc_pos.le, ← mul_inv, inv_eq_one_div,
            le_div_iff₀ (mul_pos hc_pos (sq_pos_of_pos hκ))]
          nlinarith)
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 (sqrt_pos.2 hc_pos)).le)
  have hzP_le : S.zOf κ 0 * ‖pOfL2 hS κ 0‖ ≤ C_p * ellRaw κ * ‖qOfL2 hS κ 0‖ := by
    have h1 := congrArg norm hDq
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hz_pos] at h1
    rw [← h1]
    exact ((opDCLM hS hκ le_rfl).le_opNorm _).trans (mul_le_mul_of_nonneg_right hDK.1 (norm_nonneg _))
  have hzq_le : S.zOf κ 0 * ‖qOfL2 hS κ 0‖ ≤ C_p * ellRaw κ * ‖pOfL2 hS κ 0‖ := by
    have h1 := congrArg norm hKP
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hz_pos] at h1
    rw [← h1]
    exact ((opKCLM hS hκ le_rfl).le_opNorm _).trans (mul_le_mul_of_nonneg_right hDK.2 (norm_nonneg _))
  have hz_le : S.zOf κ 0 ≤ C_p * ellRaw κ := by
    have hprod : (S.zOf κ 0) ^ 2 * (‖qOfL2 hS κ 0‖ * ‖pOfL2 hS κ 0‖) ≤
        (C_p * ellRaw κ) ^ 2 * (‖qOfL2 hS κ 0‖ * ‖pOfL2 hS κ 0‖) := by
      calc (S.zOf κ 0) ^ 2 * (‖qOfL2 hS κ 0‖ * ‖pOfL2 hS κ 0‖)
          = (S.zOf κ 0 * ‖pOfL2 hS κ 0‖) * (S.zOf κ 0 * ‖qOfL2 hS κ 0‖) := by ring
        _ ≤ (C_p * ellRaw κ * ‖qOfL2 hS κ 0‖) * (C_p * ellRaw κ * ‖pOfL2 hS κ 0‖) :=
            mul_le_mul hzP_le hzq_le (by positivity) (by have := ellRaw_pos κ; positivity)
        _ = (C_p * ellRaw κ) ^ 2 * (‖qOfL2 hS κ 0‖ * ‖pOfL2 hS κ 0‖) := by ring
    have hsq := le_of_mul_le_mul_right hprod (mul_pos hq_pos hP_pos)
    exact (sq_le_sq₀ hz_pos.le (by have := ellRaw_pos κ; positivity)).1 hsq
  have hzP_num : S.zOf κ 0 * ‖pOfL2 hS κ 0‖ ≤ (C_p / √c) * (1 + κ⁻¹) * ellRaw κ := by
    calc S.zOf κ 0 * ‖pOfL2 hS κ 0‖ ≤ (C_p * ellRaw κ) * ((√c)⁻¹ * (1 + κ⁻¹)) :=
          mul_le_mul hz_le hP_bd (norm_nonneg _) (by have := ellRaw_pos κ; positivity)
      _ = (C_p / √c) * (1 + κ⁻¹) * ellRaw κ := by rw [div_eq_mul_inv]; ring
  have hzq_num : S.zOf κ 0 * ‖qOfL2 hS κ 0‖ ≤ (C_p / √c) * (1 + κ⁻¹) * ellRaw κ := by
    calc S.zOf κ 0 * ‖qOfL2 hS κ 0‖ ≤ C_p * ellRaw κ * ((√c)⁻¹ * (1 + κ⁻¹)) :=
          hzq_le.trans (mul_le_mul_of_nonneg_left hP_bd (by have := ellRaw_pos κ; positivity))
      _ = (C_p / √c) * (1 + κ⁻¹) * ellRaw κ := by rw [div_eq_mul_inv]; ring
  refine ContinuousLinearMap.opNorm_le_bound _ (by have := ellRaw_pos κ; positivity) fun v => ?_
  rw [Real.norm_eq_abs, frozenGrowCoord_apply, abs_mul, abs_of_pos (half_pos hz_pos)]
  calc (S.zOf κ 0 / 2) * |⟪pOfL2 hS κ 0, v.1⟫ + ⟪qOfL2 hS κ 0, v.2⟫|
      ≤ (S.zOf κ 0 / 2) * (|⟪pOfL2 hS κ 0, v.1⟫| + |⟪qOfL2 hS κ 0, v.2⟫|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ ≤ (S.zOf κ 0 / 2) * (‖pOfL2 hS κ 0‖ * ‖v.1‖ + ‖qOfL2 hS κ 0‖ * ‖v.2‖) :=
        mul_le_mul_of_nonneg_left (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)) (by positivity)
    _ ≤ (S.zOf κ 0 / 2) * (‖pOfL2 hS κ 0‖ * ‖v‖ + ‖qOfL2 hS κ 0‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (norm_snd_le v) (norm_nonneg _))) (by positivity)
    _ = ((S.zOf κ 0 * ‖pOfL2 hS κ 0‖ + S.zOf κ 0 * ‖qOfL2 hS κ 0‖) / 2) * ‖v‖ := by ring
    _ ≤ ((C_p / √c) * (1 + κ⁻¹) * ellRaw κ) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)
    _ ≤ (C_fg * (1 + κ⁻¹) * ellRaw κ) * ‖v‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
        have h1 : C_p / √c ≤ C_fg := by dsimp [C_fg]; linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (ellRaw_pos κ).le

/-- Uniform `L²` norm bound on `(qOfL2 hS κ B, pOfL2 hS κ B)` whenever `S.Delta κ B < 0`:
`‖qOfL2‖ + ‖pOfL2‖ ≤ C_qp * (1 + (S.zOf κ B)⁻¹) * (1 + B) * (1 + κ⁻¹) * ellRaw κ` and
`S.zOf κ B ≤ C_qp * (1 + B) * ellRaw κ`. -/
lemma crit_qP_norm_le {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ C_qp : ℝ, 0 < C_qp ∧ ∀ {κ B : ℝ}, 0 < κ → 0 ≤ B → S.Delta κ B < 0 →
      ‖qOfL2 hS κ B‖ + ‖pOfL2 hS κ B‖ ≤ C_qp * (1 + (S.zOf κ B)⁻¹) * (1 + B) * (1 + κ⁻¹) * ellRaw κ ∧
      S.zOf κ B ≤ C_qp * (1 + B) * ellRaw κ := by
  obtain ⟨C_p, hCp_pos, hCp⟩ := opDK_opNorm_le_blocks hS
  have hc_pos : 0 < c := hS.c_pos
  set C_qp : ℝ := (C_p + 1) / √c + C_p + 1
  refine ⟨C_qp, by positivity, fun {κ B} hκ hB hΔ => ?_⟩
  have htr := crit_triple_props hS hκ hB hΔ
  have hz_pos : 0 < S.zOf κ B := htr.1
  have hDq := htr.2.2.1
  have hKP := htr.2.2.2.1
  have hPKP := htr.2.2.2.2.2.1
  have hqP := htr.2.2.2.2.2.2.1
  have hDK := hCp hκ hB
  have hP_pos : 0 < ‖pOfL2 hS κ B‖ := by
    by_contra h0; push Not at h0
    rw [norm_le_zero_iff.1 h0, inner_zero_right] at hqP; linarith [inv_pos.2 hz_pos]
  have hq_pos : 0 < ‖qOfL2 hS κ B‖ := by
    by_contra h0; push Not at h0
    rw [norm_le_zero_iff.1 h0, inner_zero_left] at hqP; linarith [inv_pos.2 hz_pos]
  have hP_bd : ‖pOfL2 hS κ B‖ ≤ (√c)⁻¹ * (1 + κ⁻¹) := by
    have hcoerc := (opKCLM_blocks_hilbert hS hκ hB (pOfL2 hS κ B)).1
    rw [hPKP] at hcoerc
    have h1B : (1 : ℝ) ≤ 1 + B := by linarith
    have hdiv_le1 : 1 / (1 + B) ≤ 1 := div_le_one_of_le₀ h1B (by linarith)
    have hcs : ⟪uVec hS, pOfL2 hS κ B⟫ ^ 2 ≤ ‖pOfL2 hS κ B‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (uVec hS) (pOfL2 hS κ B)) 2
      rwa [sq_abs, mul_pow, uVec_norm hS, one_pow, one_mul] at h1
    have hvt_le1 : vartheta κ B ≤ 1 := min_le_left (1 : ℝ) _
    have hmono : vartheta κ B * ‖pOfL2 hS κ B‖ ^ 2 ≤
        vartheta κ B * ⟪uVec hS, pOfL2 hS κ B⟫ ^ 2 + (‖pOfL2 hS κ B‖ ^ 2 - ⟪uVec hS, pOfL2 hS κ B⟫ ^ 2) := by
      nlinarith
    have hc_vt : c * vartheta κ B * ‖pOfL2 hS κ B‖ ^ 2 ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left hmono hc_pos.le]
    have hell1 : 1 ≤ ell κ := by unfold ell; linarith [le_max_right (log (1 / κ)) (0 : ℝ)]
    have hvt_lo : min 1 (κ ^ 2) ≤ vartheta κ B := by
      unfold vartheta
      exact le_min (min_le_left (1 : ℝ) (κ ^ 2)) ((min_le_right (1 : ℝ) (κ ^ 2)).trans (by nlinarith [sq_nonneg κ]))
    have hmin_le : c * min 1 (κ ^ 2) * ‖pOfL2 hS κ B‖ ^ 2 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvt_lo hc_pos.le) (sq_nonneg ‖pOfL2 hS κ B‖)
      linarith
    rcases le_total 1 κ with hκ1 | hκ1
    · have hmin1 : min 1 (κ ^ 2) = 1 := min_eq_left (one_le_pow₀ hκ1)
      rw [hmin1, mul_one] at hmin_le
      have h1 : ‖pOfL2 hS κ B‖ ≤ (√c)⁻¹ :=
        (sq_le_sq₀ (norm_nonneg _) (inv_pos.2 (sqrt_pos.2 hc_pos)).le).1 (by
          rw [inv_pow, sq_sqrt hc_pos.le, inv_eq_one_div, le_div_iff₀ hc_pos]; linarith)
      exact h1.trans (le_mul_of_one_le_right (inv_pos.2 (sqrt_pos.2 hc_pos)).le (by linarith [inv_pos.2 hκ]))
    · have hmink : min 1 (κ ^ 2) = κ ^ 2 := min_eq_right (by nlinarith)
      rw [hmink] at hmin_le
      have h1 : ‖pOfL2 hS κ B‖ ≤ (√c)⁻¹ * κ⁻¹ :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (by
          rw [mul_pow, inv_pow, inv_pow, sq_sqrt hc_pos.le, ← mul_inv, inv_eq_one_div,
            le_div_iff₀ (mul_pos hc_pos (sq_pos_of_pos hκ))]
          nlinarith)
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 (sqrt_pos.2 hc_pos)).le)
  have hzq_le : S.zOf κ B * ‖qOfL2 hS κ B‖ ≤ C_p * (1 + B) * ellRaw κ * ‖pOfL2 hS κ B‖ := by
    have h1 := congrArg norm hKP
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hz_pos] at h1
    rw [← h1]
    exact ((opKCLM hS hκ hB).le_opNorm _).trans (mul_le_mul_of_nonneg_right hDK.2 (norm_nonneg _))
  have hzP_le : S.zOf κ B * ‖pOfL2 hS κ B‖ ≤ C_p * (1 + B) * ellRaw κ * ‖qOfL2 hS κ B‖ := by
    have h1 := congrArg norm hDq
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hz_pos] at h1
    rw [← h1]
    exact ((opDCLM hS hκ hB).le_opNorm _).trans (mul_le_mul_of_nonneg_right hDK.1 (norm_nonneg _))
  have hz_le : S.zOf κ B ≤ C_p * (1 + B) * ellRaw κ := by
    have hprod : (S.zOf κ B) ^ 2 * (‖qOfL2 hS κ B‖ * ‖pOfL2 hS κ B‖) ≤
        (C_p * (1 + B) * ellRaw κ) ^ 2 * (‖qOfL2 hS κ B‖ * ‖pOfL2 hS κ B‖) := by
      calc _ = (S.zOf κ B * ‖pOfL2 hS κ B‖) * (S.zOf κ B * ‖qOfL2 hS κ B‖) := by ring
        _ ≤ (C_p * (1 + B) * ellRaw κ * ‖qOfL2 hS κ B‖) * (C_p * (1 + B) * ellRaw κ * ‖pOfL2 hS κ B‖) :=
            mul_le_mul hzP_le hzq_le (by positivity) (by have := ellRaw_pos κ; positivity)
        _ = _ := by ring
    exact (sq_le_sq₀ hz_pos.le (by have := ellRaw_pos κ; positivity)).1
      (le_of_mul_le_mul_right hprod (mul_pos hq_pos hP_pos))
  have hq_bd : ‖qOfL2 hS κ B‖ ≤ (C_p / √c) * (S.zOf κ B)⁻¹ * (1 + B) * (1 + κ⁻¹) * ellRaw κ := by
    have h1 := mul_le_mul_of_nonneg_left hzq_le (inv_pos.2 hz_pos).le
    rw [← mul_assoc, inv_mul_cancel₀ hz_pos.ne', one_mul] at h1
    calc ‖qOfL2 hS κ B‖ ≤ (S.zOf κ B)⁻¹ * (C_p * (1 + B) * ellRaw κ * ((√c)⁻¹ * (1 + κ⁻¹))) :=
          h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP_bd (by have := ellRaw_pos κ; positivity)) (inv_pos.2 hz_pos).le)
      _ = (C_p / √c) * (S.zOf κ B)⁻¹ * (1 + B) * (1 + κ⁻¹) * ellRaw κ := by rw [div_eq_mul_inv]; ring
  have h1B : 1 ≤ 1 + B := by linarith
  have hell1 : 1 ≤ ellRaw κ := ellRaw_ge_one κ
  have h1z : 1 ≤ 1 + (S.zOf κ B)⁻¹ := by linarith [inv_pos.2 hz_pos]
  have hzinv : (S.zOf κ B)⁻¹ ≤ 1 + (S.zOf κ B)⁻¹ := by linarith
  constructor
  · have hP1 : ‖pOfL2 hS κ B‖ ≤ (1 / √c) * (1 + (S.zOf κ B)⁻¹) * (1 + B) * (1 + κ⁻¹) * ellRaw κ := by
      have hge1 : 1 ≤ (1 + (S.zOf κ B)⁻¹) * (1 + B) * ellRaw κ :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1z h1B) hell1
      calc ‖pOfL2 hS κ B‖ ≤ (1 / √c) * (1 + κ⁻¹) * 1 := by rw [one_div, mul_one]; exact hP_bd
        _ ≤ (1 / √c) * (1 + κ⁻¹) * ((1 + (S.zOf κ B)⁻¹) * (1 + B) * ellRaw κ) :=
            mul_le_mul_of_nonneg_left hge1 (by positivity)
        _ = (1 / √c) * (1 + (S.zOf κ B)⁻¹) * (1 + B) * (1 + κ⁻¹) * ellRaw κ := by ring
    have hq1 : ‖qOfL2 hS κ B‖ ≤ (C_p / √c) * (1 + (S.zOf κ B)⁻¹) * (1 + B) * (1 + κ⁻¹) * ellRaw κ :=
      hq_bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hzinv (by positivity)) (by linarith)) (by positivity)) (ellRaw_pos κ).le)
    have hsum_c : (C_p + 1) / √c ≤ C_qp := by dsimp [C_qp]; linarith
    calc ‖qOfL2 hS κ B‖ + ‖pOfL2 hS κ B‖
        ≤ ((C_p + 1) / √c) * (1 + (S.zOf κ B)⁻¹) * (1 + B) * (1 + κ⁻¹) * ellRaw κ := by
          have : (C_p / √c) * (1 + (S.zOf κ B)⁻¹) * (1 + B) * (1 + κ⁻¹) * ellRaw κ +
              (1 / √c) * (1 + (S.zOf κ B)⁻¹) * (1 + B) * (1 + κ⁻¹) * ellRaw κ =
              ((C_p + 1) / √c) * (1 + (S.zOf κ B)⁻¹) * (1 + B) * (1 + κ⁻¹) * ellRaw κ := by ring
          linarith
      _ ≤ C_qp * (1 + (S.zOf κ B)⁻¹) * (1 + B) * (1 + κ⁻¹) * ellRaw κ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsum_c (by positivity)) (by linarith)) (by positivity)) (ellRaw_pos κ).le
  · have hC : C_p ≤ C_qp := by dsimp [C_qp]; linarith [div_nonneg (by linarith : (0 : ℝ) ≤ C_p + 1) (sqrt_nonneg c)]
    exact hz_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by linarith)) (ellRaw_pos κ).le)

/-- Canonical `H1D.inclCLM`-consistent eigenlift pair `(W_re, W_im)` for `(κ, B)` with `S.Delta κ B < 0`:
returns `W_re, W_im` at every order `j ≤ m` with exact `H1D.inclCLM` compatibility, exact
`eigenLiftPair_props`, and uniform polynomial bound in `(1 + B + z, 1 + κ⁻¹, ‖q‖ + ‖P‖)`. -/
lemma exists_eigenLiftH1D_family {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (m : ℕ) :
    ∃ C_lift : ℝ, 0 < C_lift ∧
      ∀ {κ B : ℝ} (hκ : 0 < κ), 0 ≤ B → S.Delta κ B < 0 →
        ∃ (W_re W_im : ∀ j : ℕ, j ≤ m → H1D S.P.lo S.P.hi j),
          (∀ {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m),
            H1D.inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi hij (W_re j hj) = W_re i (hij.trans hj) ∧
            H1D.inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi hij (W_im j hj) = W_im i (hij.trans hj)) ∧
          (∀ (j : ℕ) (hj : j ≤ m),
            let z := S.zOf κ B
            let q := qOfL2 hS κ B
            let P := pOfL2 hS κ B
            (1 ≤ j → ∀ y ∈ symE S.P.lo S.P.hi,
              H1D.derivRep S.P.lo S.P.hi j (W_re j hj) 0 y =
                (S.UB B y * GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) |y| -
                  z * (Real.sign y * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) |y|)) /
                  (S.UB B y ^ 2 + z ^ 2) ∧
              H1D.derivRep S.P.lo S.P.hi j (W_im j hj) 0 y =
                (S.UB B y * (Real.sign y * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) |y|) +
                  z * GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) |y|) /
                  (S.UB B y ^ 2 + z ^ 2)) ∧
            graphOpSingle hS j hκ B (W_re j hj) = (-z) • W_im j hj ∧
            graphOpSingle hS j hκ B (W_im j hj) = z • W_re j hj ∧
            evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 (W_re j hj)) = q ∧
            oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 (W_re j hj)) = 0 ∧
            evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 (W_im j hj)) = 0 ∧
            oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 (W_im j hj)) = P ∧
            ‖W_re j hj‖ + ‖W_im j hj‖ ≤
              C_lift * (1 + B + z) ^ ((2 * m + 1) * m) * (1 + κ⁻¹) ^ (m + 1) * (‖q‖ + ‖P‖)) := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  obtain ⟨C_m, hCm_pos, hlift_m⟩ := exists_eigenLiftH1D hS m
  set C_inc : ℝ := (∑ r : Fin (m + 1), ‖H1D.inclCLM hlo hlt (Nat.lt_succ_iff.1 r.2)‖) + 1
  refine ⟨C_inc * C_m, by positivity, fun {κ B} hκ hB hΔ => ?_⟩
  have htr := crit_triple_props hS hκ hB hΔ
  obtain ⟨Wre_m, Wim_m, hre_ae, him_ae, _, hMre_m, hMim_m, hev_re, hodd_re, hev_im, hodd_im, hnorm_m⟩ :=
    hlift_m hκ hB htr.1 htr.2.2.1 htr.2.2.2.1
  let W_re : ∀ j : ℕ, j ≤ m → H1D S.P.lo S.P.hi j := fun j hj => H1D.inclCLM hlo hlt hj Wre_m
  let W_im : ∀ j : ℕ, j ≤ m → H1D S.P.lo S.P.hi j := fun j hj => H1D.inclCLM hlo hlt hj Wim_m
  have hL2_re : ∀ (j : ℕ) (hj : j ≤ m),
      H1D.derivL2CLM hlo hlt j 0 (W_re j hj) = H1D.derivL2CLM hlo hlt m 0 Wre_m := fun j hj => by
    ext1
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) _,
      H1D.derivL2CLM_coeFn hlo hlt m 0 (Nat.zero_le m) _,
      (H1D.inclCLM_derivRep hlo hlt hj Wre_m 0 (Nat.zero_le j)).1] with y h1 h2 h3
    rw [h1, h2, h3]
  have hL2_im : ∀ (j : ℕ) (hj : j ≤ m),
      H1D.derivL2CLM hlo hlt j 0 (W_im j hj) = H1D.derivL2CLM hlo hlt m 0 Wim_m := fun j hj => by
    ext1
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) _,
      H1D.derivL2CLM_coeFn hlo hlt m 0 (Nat.zero_le m) _,
      (H1D.inclCLM_derivRep hlo hlt hj Wim_m 0 (Nat.zero_le j)).1] with y h1 h2 h3
    rw [h1, h2, h3]
  refine ⟨W_re, W_im, fun {i j} hij hj => ⟨?_, ?_⟩, fun j hj => ?_⟩
  · refine H1D.ext_of_derivL2_zero hlo hlt i ?_
    ext1
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt i 0 (Nat.zero_le i) _,
      H1D.derivL2CLM_coeFn hlo hlt i 0 (Nat.zero_le i) _,
      (H1D.inclCLM_derivRep hlo hlt hij (W_re j hj) 0 (Nat.zero_le i)).1,
      (H1D.inclCLM_derivRep hlo hlt hj Wre_m 0 (Nat.zero_le j)).1,
      (H1D.inclCLM_derivRep hlo hlt (hij.trans hj) Wre_m 0 (Nat.zero_le i)).1] with y h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]
  · refine H1D.ext_of_derivL2_zero hlo hlt i ?_
    ext1
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt i 0 (Nat.zero_le i) _,
      H1D.derivL2CLM_coeFn hlo hlt i 0 (Nat.zero_le i) _,
      (H1D.inclCLM_derivRep hlo hlt hij (W_im j hj) 0 (Nat.zero_le i)).1,
      (H1D.inclCLM_derivRep hlo hlt hj Wim_m 0 (Nat.zero_le j)).1,
      (H1D.inclCLM_derivRep hlo hlt (hij.trans hj) Wim_m 0 (Nat.zero_le i)).1] with y h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hj1 y hy
      have hm1 : 1 ≤ m := hj1.trans hj
      -- Obtain pointwise equality at `j` from `exists_eigenLiftH1D hS j` + `H1D.ext_of_derivL2_zero`!
      obtain ⟨_, _, hlift_j⟩ := exists_eigenLiftH1D hS j
      obtain ⟨Wre_j, Wim_j, hre_j_ae, him_j_ae, hpt_j, _, _, _, _, _, _, _⟩ :=
        hlift_j hκ hB htr.1 htr.2.2.1 htr.2.2.2.1
      have heq_re : W_re j hj = Wre_j := by
        refine H1D.ext_of_derivL2_zero hlo hlt j ?_
        rw [hL2_re j hj]; ext1
        filter_upwards [H1D.derivL2CLM_coeFn hlo hlt m 0 (Nat.zero_le m) Wre_m,
          H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) Wre_j, hre_ae, hre_j_ae] with t h1 h2 h3 h4
        rw [h1, h2, h3, h4]
      have heq_im : W_im j hj = Wim_j := by
        refine H1D.ext_of_derivL2_zero hlo hlt j ?_
        rw [hL2_im j hj]; ext1
        filter_upwards [H1D.derivL2CLM_coeFn hlo hlt m 0 (Nat.zero_le m) Wim_m,
          H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) Wim_j, him_ae, him_j_ae] with t h1 h2 h3 h4
        rw [h1, h2, h3, h4]
      rw [heq_re, heq_im]; exact hpt_j hj1 y hy
    · dsimp only [W_re, W_im]; rw [← graphOpSingle_inclCLM hS hj hκ B Wre_m, hMre_m, map_smul]
    · dsimp only [W_re, W_im]; rw [← graphOpSingle_inclCLM hS hj hκ B Wim_m, hMim_m, map_smul]
    · rw [hL2_re j hj]; exact hev_re
    · rw [hL2_re j hj]; exact hodd_re
    · rw [hL2_im j hj]; exact hev_im
    · rw [hL2_im j hj]; exact hodd_im
    · have hinc_le : ‖H1D.inclCLM hlo hlt hj‖ ≤ C_inc := by
        have h1 := Finset.single_le_sum
          (f := fun r : Fin (m + 1) => ‖H1D.inclCLM hlo hlt (Nat.lt_succ_iff.1 r.2)‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m + 1)))
        dsimp only [C_inc]; linarith
      calc ‖W_re j hj‖ + ‖W_im j hj‖
          ≤ ‖H1D.inclCLM hlo hlt hj‖ * ‖Wre_m‖ + ‖H1D.inclCLM hlo hlt hj‖ * ‖Wim_m‖ :=
            add_le_add ((H1D.inclCLM hlo hlt hj).le_opNorm _) ((H1D.inclCLM hlo hlt hj).le_opNorm _)
        _ = ‖H1D.inclCLM hlo hlt hj‖ * (‖Wre_m‖ + ‖Wim_m‖) := by ring
        _ ≤ C_inc * (C_m * (1 + B + S.zOf κ B) ^ ((2 * m + 1) * m) * (1 + κ⁻¹) ^ (m + 1) *
              (‖qOfL2 hS κ B‖ + ‖pOfL2 hS κ B‖)) :=
            mul_le_mul hinc_le hnorm_m (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = (C_inc * C_m) * (1 + B + S.zOf κ B) ^ ((2 * m + 1) * m) * (1 + κ⁻¹) ^ (m + 1) *
              (‖qOfL2 hS κ B‖ + ‖pOfL2 hS κ B‖) := by ring

/-! ### Part 4: Very-small-`k` and mid-frequency unified `H1D j` graph solvers -/

/-- **Very-small-`k` (`0 < k ≤ D.Q ^ (-3010 : ℝ)`) `H1D j` graph solver** for all `j ≤ m`:
linear, `H1D.inclCLM`-consistent across `i ≤ j ≤ m`, exact mild ODE with `Z(D.s₀) = 0`,
and uniform weighted bound `‖Z s‖ / D.wt s ≤ D.Q ^ C_sm * ∫ ‖F‖ / D.wt`! -/
theorem very_small_k_graph_solver {S : Shear} {c C cr Cr α₀ C_fr : ℝ} (hS : GoodShear S c C)
    (hCr : 0 ≤ Cr) (m : ℕ) :
    ∃ C_sm L₀ : ℝ, 0 < C_sm ∧ 1 ≤ L₀ ∧
      ∀ (D : SmoothCoeffsData S cr Cr α₀ C_fr), L₀ ≤ D.L →
        ∀ {k : ℝ}, 0 < k → k ≤ D.Q ^ (-3010 : ℝ) →
          ∃ ZSol : ∀ (j : ℕ), j ≤ m →
              (ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) →
              C(Icc D.s₀ D.s_e, H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j),
            -- 1. Linearity in `F`
            (∀ (j : ℕ) (hj : j ≤ m) (F₁ F₂ : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j)
              (t M₁ M₂ : ℝ),
              AEStronglyMeasurable F₁ (volume.restrict (Icc D.s₀ D.s_e)) → (∀ τ ∈ Icc D.s₀ D.s_e, ‖F₁ τ‖ ≤ M₁) →
              AEStronglyMeasurable F₂ (volume.restrict (Icc D.s₀ D.s_e)) → (∀ τ ∈ Icc D.s₀ D.s_e, ‖F₂ τ‖ ≤ M₂) →
              ∀ s : Icc D.s₀ D.s_e,
                ZSol j hj (fun τ => F₁ τ + t • F₂ τ) s = ZSol j hj F₁ s + t • ZSol j hj F₂ s) ∧
            -- 2. Exact `H1D.inclCLM` consistency across `i ≤ j ≤ m`
            (∀ {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) (F : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) (M : ℝ),
              AEStronglyMeasurable F (volume.restrict (Icc D.s₀ D.s_e)) → (∀ τ ∈ Icc D.s₀ D.s_e, ‖F τ‖ ≤ M) →
              ∀ s : Icc D.s₀ D.s_e,
                inclPairCLM hS hij (ZSol j hj F s) = ZSol i (hij.trans hj) (fun τ => inclPairCLM hS hij (F τ)) s) ∧
            -- 3. Exact mild ODE, zero initial value, and weighted `H1D j` bound
            (∀ (j : ℕ) (hj : j ≤ m) (F : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) (M : ℝ),
              AEStronglyMeasurable F (volume.restrict (Icc D.s₀ D.s_e)) → (∀ τ ∈ Icc D.s₀ D.s_e, ‖F τ‖ ≤ M) →
              ZSol j hj F ⟨D.s₀, left_mem_Icc.2 (D.s0_lt_se hS).le⟩ = 0 ∧
              (∀ t : Icc D.s₀ D.s_e,
                ZSol j hj F t = ∫ τ in D.s₀..(t : ℝ),
                  ((if h : 0 < k * D.lam τ then graphOpPair hS j h (D.B τ) else 0)
                    (ZSol j hj F (Set.projIcc D.s₀ D.s_e (D.s0_lt_se hS).le τ)) + F τ)) ∧
              ∀ s : Icc D.s₀ D.s_e,
                ‖ZSol j hj F s‖ / D.wt s ≤ D.Q ^ C_sm * ∫ τ in D.s₀..D.s_e, ‖F τ‖ / D.wt τ) := by
  classical
  obtain ⟨C_pair, L_pair, hCpair_pos, hLpair1, hpair⟩ := very_small_k_pair_bound (S := S) (cr := cr) (Cr := Cr) (α₀ := α₀) (C_fr := C_fr) hS
  have hrec_all : ∀ j : Fin (m + 1), ∃ K_j : ℝ, 0 < K_j ∧
      ∀ {s_a s_b s_star : ℝ} (hsab : s_a ≤ s_b) (hss : s_star ∈ Icc s_a s_b)
        {κ B wt : ℝ → ℝ},
        ContinuousOn κ (Icc s_a s_b) → ContinuousOn B (Icc s_a s_b) →
        (∀ t ∈ Icc s_a s_b, 0 < κ t) → (∀ t ∈ Icc s_a s_b, 0 ≤ B t) →
        ContinuousOn wt (Icc s_a s_b) → (∀ t ∈ Icc s_a s_b, 0 < wt t) →
        MonotoneOn wt (Icc s_a s_b) → (∀ t ∈ Icc s_a s_star, wt t = wt s_star) →
        ∀ {F : ℝ → H1D S.P.lo S.P.hi j.1 × H1D S.P.lo S.P.hi j.1} {M_F : ℝ},
        AEStronglyMeasurable F (volume.restrict (Icc s_a s_b)) →
        (∀ t ∈ Icc s_a s_b, ‖F t‖ ≤ M_F) →
        ∀ (ab : C(Icc s_a s_b, H1D S.P.lo S.P.hi j.1 × H1D S.P.lo S.P.hi j.1)),
        (∀ t : Icc s_a s_b, ab t = ab ⟨s_star, hss⟩ + ∫ τ in s_star..(t : ℝ),
          ((if h : 0 < κ τ then graphOpPair hS j.1 h (B τ) else 0) (ab (Set.projIcc s_a s_b hsab τ)) + F τ)) →
        ∀ s : Icc s_a s_b,
          ‖ab s‖ / wt s ≤ K_j * (1 + ∫ t in s_a..s_b, κ t * (1 + B t)) ^ j.1 *
            (‖ab ⟨s_star, hss⟩‖ / wt s_star +
              ∫ t in s_a..s_b,
                (‖toPair1CLM hS j.1 (ab (Set.projIcc s_a s_b hsab t))‖ +
                 ‖toPair2CLM hS j.1 (ab (Set.projIcc s_a s_b hsab t))‖ + ‖F t‖) / wt t) :=
    fun j => graph_vertical_recovery_bound_measurable hS j.1
  choose K_rec hKrec_pos hKrec using hrec_all
  set K_max : ℝ := (∑ j : Fin (m + 1), K_rec j) + 1
  set P_max : ℝ := (∑ j : Fin (m + 1), (‖toPair1CLM hS j.1‖ + ‖toPair2CLM hS j.1‖)) + 1
  set C_const : ℝ := K_max * (2 + Cr) ^ m * (C_pair * P_max + 1) + 1
  set C_sm : ℝ := 1500 * (m : ℝ) + 4
  set L₀ : ℝ := max L_pair (exp (|(0 : ℝ)| + |log (1 / C_const)| + 1))
  have hL0_ge1 : 1 ≤ L₀ := hLpair1.trans (le_max_left _ _)
  refine ⟨C_sm, L₀, by positivity, hL0_ge1, fun D hL {k} hk hk_hi => ?_⟩
  have hs0e : D.s₀ < D.s_e := D.s0_lt_se hS
  let I := Icc D.s₀ D.s_e
  let proj := Set.projIcc D.s₀ D.s_e hs0e.le
  let M_mode := D.toSmoothMode hk le_rfl hs0e le_rfl
  have hκ_cont : ContinuousOn (fun τ => k * D.lam τ) I :=
    continuousOn_const.mul (fun t ht => (D.hlam_deriv t ht).continuousWithinAt)
  have hB_cont : ContinuousOn D.B I := fun t ht => (D.hB_deriv t ht).continuousWithinAt
  have hκ_pos : ∀ τ ∈ I, 0 < k * D.lam τ := fun τ hτ => mul_pos hk (D.hlam_pos τ hτ)
  have hB_nn : ∀ τ ∈ I, 0 ≤ D.B τ := fun τ hτ => (D.hB_pos τ hτ).le
  have hKm_pos : 0 < K_max := by
    dsimp [K_max]; linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (m + 1)))) fun r _ => (hKrec_pos r).le]
  have hPm_pos : 0 < P_max := by
    dsimp [P_max]; linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (m + 1)))) fun r _ =>
      add_nonneg (norm_nonneg (toPair1CLM hS r.1)) (norm_nonneg (toPair2CLM hS r.1))]
  have hCconst_pos : 0 < C_const := by dsimp [C_const]; positivity
  have hCconst_le_Q : C_const ≤ D.Q := by
    have h1 := rpow_le_mul_Q (L := D.L) (p := 0) (ε := 1 / C_const) (by positivity) ((le_max_right _ _).trans hL)
    rw [rpow_zero, ← D.hQ_eq, one_div_mul_eq_div, le_div_iff₀ hCconst_pos] at h1
    linarith
  -- Define `ZSol j hj F` via `linear_banach_ode_exists_unique` (returning 0 if `F` is not bounded measurable)
  let Aop : ∀ j : ℕ, ℝ → ((H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) →L[ℝ]
      (H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j)) :=
    fun j τ => if h : 0 < k * D.lam τ then graphOpPair hS j h (D.B τ) else 0
  have hA_cont : ∀ j : ℕ, ContinuousOn (Aop j) I := fun j =>
    continuousOn_graphOpPair_path hS j hκ_cont hB_cont hκ_pos
  have hZ_ex : ∀ (j : ℕ) (F : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j),
      AEStronglyMeasurable F (volume.restrict I) → (∃ M, ∀ τ ∈ I, ‖F τ‖ ≤ M) →
      ∃! z : C(I, H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j),
        ∀ t : I, z t = 0 + ∫ τ in D.s₀..(t : ℝ), (Aop j τ (z (proj τ)) + F τ) := fun j F hFm ⟨M, hFb⟩ => by
    obtain ⟨M_A0, hMA0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA_cont j)
    exact linear_banach_ode_exists_unique hs0e.le (left_mem_Icc.2 hs0e.le) (le_max_right M_A0 0)
      (le_max_right M 0) (Aop j) F (continuousOn_aestronglyMeasurable_Icc (hA_cont j)) hFm
      (fun τ hτ => (hMA0 τ hτ).trans (le_max_left _ _)) (fun τ hτ => (hFb τ hτ).trans (le_max_left _ _)) 0
  let ZSol : ∀ (j : ℕ), j ≤ m →
      (ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) →
      C(I, H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) := fun j _ F =>
    if h : AEStronglyMeasurable F (volume.restrict I) ∧ ∃ M, ∀ τ ∈ I, ‖F τ‖ ≤ M then
      (hZ_ex j F h.1 h.2).choose
    else 0
  have hZ_spec : ∀ (j : ℕ) (hj : j ≤ m) (F : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j)
      (hFm : AEStronglyMeasurable F (volume.restrict I)) (hFb : ∃ M, ∀ τ ∈ I, ‖F τ‖ ≤ M),
      (∀ t : I, ZSol j hj F t = 0 + ∫ τ in D.s₀..(t : ℝ), (Aop j τ (ZSol j hj F (proj τ)) + F τ)) ∧
      (∀ z : C(I, H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j),
        (∀ t : I, z t = 0 + ∫ τ in D.s₀..(t : ℝ), (Aop j τ (z (proj τ)) + F τ)) → z = ZSol j hj F) := by
    intro j hj F hFm hFb
    have hcond : AEStronglyMeasurable F (volume.restrict I) ∧ ∃ M, ∀ τ ∈ I, ‖F τ‖ ≤ M := ⟨hFm, hFb⟩
    dsimp only [ZSol]; rw [dite_eq_left hcond]
    exact ⟨(hZ_ex j F hFm hFb).choose_spec.1, (hZ_ex j F hFm hFb).choose_spec.2⟩
  have hint_A : ∀ (j : ℕ) (z : C(I, H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j))
      (F : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) (M : ℝ),
      AEStronglyMeasurable F (volume.restrict I) → (∀ τ ∈ I, ‖F τ‖ ≤ M) →
      ∀ t : I, IntervalIntegrable (fun τ => Aop j τ (z (proj τ)) + F τ) volume D.s₀ t := by
    intro j z F M hFm hFb t
    obtain ⟨M_A0, hMA0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA_cont j)
    have hAz_c : ContinuousOn (fun τ => Aop j τ (z (proj τ))) I :=
      (hA_cont j).clm_apply (z.continuous.comp continuous_projIcc).continuousOn
    have hF_ii : IntervalIntegrable F volume D.s₀ t := by
      rw [intervalIntegrable_iff]
      exact IntegrableOn.mono_set (memLp_one_iff_integrable.1 (memLp_one_Icc_of_bdd hFm hFb))
        (Ioc_subset_Icc_self.trans (uIcc_subset_Icc (left_mem_Icc.2 hs0e.le) t.2))
    exact ((hAz_c.mono (Icc_subset_Icc le_rfl t.2.2)).intervalIntegrable_of_Icc t.2.1).add hF_ii
  refine ⟨ZSol, ?_, ?_, ?_⟩
  · -- 1. Linearity
    intro j hj F₁ F₂ t M₁ M₂ h1m h1b h2m h2b s
    have hcomb_m : AEStronglyMeasurable (fun τ => F₁ τ + t • F₂ τ) (volume.restrict I) :=
      h1m.add (h2m.const_smul t)
    have hcomb_b : ∃ M, ∀ τ ∈ I, ‖F₁ τ + t • F₂ τ‖ ≤ M := ⟨max M₁ 0 + |t| * max M₂ 0, fun τ hτ => by
      refine (norm_add_le _ _).trans (add_le_add ((h1b τ hτ).trans (le_max_left _ _)) ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((h2b τ hτ).trans (le_max_left _ _)) (abs_nonneg _)⟩
    have hlin := linear_banach_ode_linear hs0e.le (left_mem_Icc.2 hs0e.le) (Aop j) F₁ F₂ 0 0 t
      (ZSol j hj F₁) (ZSol j hj F₂)
      (hint_A j _ F₁ M₁ h1m h1b) (hint_A j _ F₂ M₂ h2m h2b)
      (hZ_spec j hj F₁ h1m ⟨M₁, h1b⟩).1 (hZ_spec j hj F₂ h2m ⟨M₂, h2b⟩).1
    simp only [smul_zero, add_zero] at hlin
    have heq := (hZ_spec j hj _ hcomb_m hcomb_b).2 (ZSol j hj F₁ + t • ZSol j hj F₂)
      (fun u => by simpa [zero_add] using hlin u)
    exact congrArg (fun f : C(I, _) => f s) heq.symm
  · -- 2. `inclPairCLM` consistency
    intro i j hij hj F M hFm hFb s
    have hinc_m : AEStronglyMeasurable (fun τ => inclPairCLM hS hij (F τ)) (volume.restrict I) :=
      (inclPairCLM hS hij).continuous.comp_aestronglyMeasurable hFm
    have hinc_b : ∃ M', ∀ τ ∈ I, ‖inclPairCLM hS hij (F τ)‖ ≤ M' :=
      ⟨‖inclPairCLM hS hij‖ * max M 0, fun τ hτ => ((inclPairCLM hS hij).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((hFb τ hτ).trans (le_max_left _ _)) (norm_nonneg _))⟩
    have hcomm : ∀ τ ∈ I, ∀ z, inclPairCLM hS hij (Aop j τ z) = Aop i τ (inclPairCLM hS hij z) := by
      intro τ hτ z; dsimp only [Aop]
      rw [dite_eq_left (hκ_pos τ hτ), dite_eq_left (hκ_pos τ hτ)]
      exact inclPairCLM_graphOpPair hS hij (hκ_pos τ hτ) (D.B τ) z
    have hintw := graph_weight_intertwines_mild hs0e.le (left_mem_Icc.2 hs0e.le) (inclPairCLM hS hij)
      (Aop j) (Aop i) F (fun τ => inclPairCLM hS hij (F τ)) hcomm (fun _ _ => rfl)
      (ZSol j hj F) 0 (hint_A j _ F M hFm hFb) (hZ_spec j hj F hFm ⟨M, hFb⟩).1
    rw [map_zero] at hintw
    let z_i : C(I, H1D S.P.lo S.P.hi i × H1D S.P.lo S.P.hi i) :=
      ⟨fun u => inclPairCLM hS hij (ZSol j hj F u), (inclPairCLM hS hij).continuous.comp (ZSol j hj F).continuous⟩
    have heq := (hZ_spec i (hij.trans hj) _ hinc_m hinc_b).2 z_i hintw
    exact congrArg (fun f : C(I, _) => f s) heq
  · -- 3. Mild ODE, zero at `D.s₀`, and weighted `H1D j` bound
    intro j hj F M hFm hFb
    have hsp := (hZ_spec j hj F hFm ⟨M, hFb⟩).1
    have h0 : ZSol j hj F ⟨D.s₀, left_mem_Icc.2 hs0e.le⟩ = 0 := by simpa using hsp ⟨D.s₀, left_mem_Icc.2 hs0e.le⟩
    refine ⟨h0, fun t => by simpa using hsp t, fun s => ?_⟩
    -- Intertwine `toPair1CLM` and `toPair2CLM` to apply `very_small_k_pair_bound`!
    have hpair_bd : ∀ (P_clm : (H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) →L[ℝ]
        (L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi)),
        (∀ τ ∈ I, ∀ z, P_clm (Aop j τ z) = pairOp (M_mode.κ τ) (opDExt hS M_mode τ) (opKExt hS M_mode τ) (P_clm z)) →
        ∀ u : I, ‖P_clm (ZSol j hj F u)‖ / D.wt u ≤
          C_pair * ‖P_clm‖ * ∫ τ in D.s₀..D.s_e, ‖F τ‖ / D.wt τ := by
      intro P_clm hcomm u
      let ef : C(I, L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) :=
        ⟨fun t => P_clm (ZSol j hj F t), P_clm.continuous.comp (ZSol j hj F).continuous⟩
      have hintw := graph_weight_intertwines_mild hs0e.le (left_mem_Icc.2 hs0e.le) P_clm
        (Aop j) (fun τ => pairOp (M_mode.κ τ) (opDExt hS M_mode τ) (opKExt hS M_mode τ))
        F (fun τ => P_clm (F τ)) hcomm (fun _ _ => rfl)
        (ZSol j hj F) 0 (hint_A j _ F M hFm hFb) hsp
      simp only [map_zero, zero_add] at hintw
      have hef0 : ef ⟨D.s₀, left_mem_Icc.2 hs0e.le⟩ = 0 := by dsimp [ef]; rw [h0, map_zero]
      have hPF_m : AEStronglyMeasurable (fun τ => P_clm (F τ)) (volume.restrict I) :=
        P_clm.continuous.comp_aestronglyMeasurable hFm
      have hPF_b : ∀ τ ∈ I, ‖P_clm (F τ)‖ ≤ ‖P_clm‖ * max M 0 := fun τ hτ =>
        (P_clm.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hFb τ hτ).trans (le_max_left _ _)) (norm_nonneg _))
      have hbd := hpair D ((le_max_left _ _).trans hL) hk hk_hi hPF_m hPF_b ef hef0 hintw u
      have hF_w_int : IntervalIntegrable (fun τ => ‖F τ‖ / D.wt τ) volume D.s₀ D.s_e := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs0e.le]
        refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := max M 0 / D.wt D.s₀)).mono'
          (aestronglyMeasurable_norm_div_Icc hFm D.wt_continuous.continuousOn fun τ _ => D.wt_pos τ) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (D.wt_pos τ).le)]
        exact div_le_div₀ (le_max_right _ _) ((hFb τ hτ).trans (le_max_left _ _)) (D.wt_pos D.s₀) (D.wt_mono hS hτ.1)
      have hPF_w_int : IntervalIntegrable (fun τ => ‖P_clm (F τ)‖ / D.wt τ) volume D.s₀ D.s_e := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs0e.le]
        refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := ‖P_clm‖ * max M 0 / D.wt D.s₀)).mono'
          (aestronglyMeasurable_norm_div_Icc hPF_m D.wt_continuous.continuousOn fun τ _ => D.wt_pos τ) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (D.wt_pos τ).le)]
        exact div_le_div₀ (by positivity) (hPF_b τ hτ) (D.wt_pos D.s₀) (D.wt_mono hS hτ.1)
      have hmono := intervalIntegral.integral_mono_on hs0e.le hPF_w_int (hF_w_int.const_mul ‖P_clm‖)
        fun τ _ => by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (P_clm.le_opNorm _) (D.wt_pos τ).le
      rw [intervalIntegral.integral_const_mul] at hmono
      calc ‖P_clm (ZSol j hj F u)‖ / D.wt u ≤ C_pair * ∫ τ in D.s₀..D.s_e, ‖P_clm (F τ)‖ / D.wt τ := hbd
        _ ≤ C_pair * (‖P_clm‖ * ∫ τ in D.s₀..D.s_e, ‖F τ‖ / D.wt τ) :=
            mul_le_mul_of_nonneg_left hmono hCpair_pos.le
        _ = C_pair * ‖P_clm‖ * ∫ τ in D.s₀..D.s_e, ‖F τ‖ / D.wt τ := by ring
    have hp1 := hpair_bd (toPair1CLM hS j) (fun τ hτ z => by
      dsimp only [Aop]; rw [dite_eq_left (hκ_pos τ hτ), opDExt_eq hS M_mode hτ, opKExt_eq hS M_mode hτ]
      exact toPair1CLM_graphOpPair hS j (hκ_pos τ hτ) (hB_nn τ hτ) z)
    have hp2 := hpair_bd (toPair2CLM hS j) (fun τ hτ z => by
      dsimp only [Aop]; rw [dite_eq_left (hκ_pos τ hτ), opDExt_eq hS M_mode hτ, opKExt_eq hS M_mode hτ]
      exact toPair2CLM_graphOpPair hS j (hκ_pos τ hτ) (hB_nn τ hτ) z)
    -- Apply `graph_vertical_recovery_bound_measurable` with `s_star = D.s₀`, `wt = D.wt`!
    have hrec_j := hKrec ⟨j, Nat.lt_succ_of_le hj⟩ hs0e.le (left_mem_Icc.2 hs0e.le)
      hκ_cont hB_cont hκ_pos hB_nn D.wt_continuous.continuousOn (fun τ _ => D.wt_pos τ)
      ((D.wt_mono hS).monotoneOn _) (fun τ hτ => by rw [le_antisymm hτ.2 hτ.1])
      hFm hFb (ZSol j hj F) (fun t => by rw [h0]; exact hsp t) s
    rw [h0, norm_zero, zero_div, zero_add] at hrec_j
    -- Bound `1 + ∫_{D.s₀}^{D.s_e} (k * D.lam t) * (1 + D.B t) ≤ (2 + Cr) * D.Q ^ 1500`!
    have hJ_bd : 1 + ∫ t in D.s₀..D.s_e, (k * D.lam t) * (1 + D.B t) ≤ (2 + Cr) * D.Q ^ (1500 : ℝ) := by
      have hQpos : 0 < D.Q := D.Q_pos
      have hQ1 : 1 ≤ D.Q := D.Q_ge_one
      have hint_le : (∫ t in D.s₀..D.s_e, (k * D.lam t) * (1 + D.B t)) ≤ (1 + Cr) * D.Q ^ (1500 : ℝ) := by
        have hmono := intervalIntegral.integral_mono_on hs0e.le
          ((hκ_cont.mul (continuousOn_const.add hB_cont)).intervalIntegrable_of_Icc hs0e.le)
          (intervalIntegrable_const (μ := volume)) (fun t ht => by
            have hlam_le : D.lam t ≤ D.Q ^ (3000 : ℝ) := by
              calc D.lam t ≤ D.lam D.s₀ := D.lam_antitone (left_mem_Icc.2 hs0e.le) ht ht.1
                _ = D.Q ^ 3000 := D.hlam_s0
                _ = D.Q ^ (3000 : ℝ) := by rw [show (3000 : ℝ) = (3000 : ℕ) by norm_num, rpow_natCast]
            have hκ_le : k * D.lam t ≤ D.Q ^ (-10 : ℝ) := by
              calc k * D.lam t ≤ D.Q ^ (-3010 : ℝ) * D.Q ^ (3000 : ℝ) :=
                    mul_le_mul hk_hi hlam_le (D.hlam_pos t ht).le (by positivity)
                _ = D.Q ^ (-10 : ℝ) := by rw [← rpow_add hQpos]; norm_num
            have hB_le : D.B t ≤ Cr * D.Q ^ (1499 : ℝ) := by
              have h1 := (D.hB_bd t ht).2
              have hsq : √(D.lam t) ≤ D.Q ^ (1500 : ℝ) := by
                rw [sqrt_eq_rpow]
                calc D.lam t ^ (1 / 2 : ℝ) ≤ (D.Q ^ (3000 : ℝ)) ^ (1 / 2 : ℝ) :=
                      rpow_le_rpow (D.hlam_pos t ht).le hlam_le (by norm_num)
                  _ = D.Q ^ (1500 : ℝ) := by rw [← rpow_mul hQpos.le]; norm_num
              calc D.B t ≤ Cr * √(D.lam t) / D.Q := h1
                _ ≤ Cr * D.Q ^ (1500 : ℝ) / D.Q := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hCr) hQpos.le
                _ = Cr * D.Q ^ (1499 : ℝ) := by
                    rw [mul_div_assoc, ← rpow_sub_one hQpos.ne']; norm_num
            have h1B : 1 + D.B t ≤ (1 + Cr) * D.Q ^ (1499 : ℝ) := by
              have h1Q : 1 ≤ D.Q ^ (1499 : ℝ) := one_le_rpow hQ1 (by norm_num)
              nlinarith
            calc (k * D.lam t) * (1 + D.B t)
                ≤ D.Q ^ (-10 : ℝ) * ((1 + Cr) * D.Q ^ (1499 : ℝ)) :=
                  mul_le_mul hκ_le h1B (by linarith [D.hB_pos t ht]) (by positivity)
              _ = (1 + Cr) * (D.Q ^ (-10 : ℝ) * D.Q ^ (1499 : ℝ)) := by ring
              _ = (1 + Cr) * D.Q ^ (1489 : ℝ) := by rw [← rpow_add hQpos]; norm_num)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        have hlen : D.s_e - D.s₀ ≤ D.Q ^ (2 : ℝ) := by simpa [rpow_two] using D.se_sub_s0_le hS
        calc ∫ t in D.s₀..D.s_e, (k * D.lam t) * (1 + D.B t)
            ≤ (D.s_e - D.s₀) * ((1 + Cr) * D.Q ^ (1489 : ℝ)) := hmono
          _ ≤ D.Q ^ (2 : ℝ) * ((1 + Cr) * D.Q ^ (1489 : ℝ)) :=
              mul_le_mul_of_nonneg_right hlen (by positivity)
          _ = (1 + Cr) * (D.Q ^ (2 : ℝ) * D.Q ^ (1489 : ℝ)) := by ring
          _ = (1 + Cr) * D.Q ^ (1491 : ℝ) := by rw [← rpow_add hQpos]; norm_num
          _ ≤ (1 + Cr) * D.Q ^ (1500 : ℝ) :=
              mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hQ1 (by norm_num)) (by positivity)
      have h1Q : 1 ≤ D.Q ^ (1500 : ℝ) := one_le_rpow hQ1 (by norm_num)
      linarith
    -- Bound the RHS integral `∫ (‖toPair1‖ + ‖toPair2‖ + ‖F‖) / D.wt`
    have hF_w_int : IntervalIntegrable (fun τ => ‖F τ‖ / D.wt τ) volume D.s₀ D.s_e := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs0e.le]
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := max M 0 / D.wt D.s₀)).mono'
        (aestronglyMeasurable_norm_div_Icc hFm D.wt_continuous.continuousOn fun τ _ => D.wt_pos τ) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (D.wt_pos τ).le)]
      exact div_le_div₀ (le_max_right _ _) ((hFb τ hτ).trans (le_max_left _ _)) (D.wt_pos D.s₀) (D.wt_mono hS hτ.1)
    have hp_cont : IntervalIntegrable (fun t => (‖toPair1CLM hS j (ZSol j hj F (proj t))‖ +
        ‖toPair2CLM hS j (ZSol j hj F (proj t))‖) / D.wt t) volume D.s₀ D.s_e :=
      ((((toPair1CLM hS j).continuous.comp ((ZSol j hj F).continuous.comp continuous_projIcc)).norm.continuousOn.add
        ((toPair2CLM hS j).continuous.comp ((ZSol j hj F).continuous.comp continuous_projIcc)).norm.continuousOn).div
        D.wt_continuous.continuousOn fun t _ => (D.wt_pos t).ne').intervalIntegrable_of_Icc hs0e.le
    set IF : ℝ := ∫ τ in D.s₀..D.s_e, ‖F τ‖ / D.wt τ
    have hIF_nn : 0 ≤ IF := intervalIntegral.integral_nonneg hs0e.le fun τ _ => div_nonneg (norm_nonneg _) (D.wt_pos τ).le
    have hP_le : ‖toPair1CLM hS j‖ + ‖toPair2CLM hS j‖ ≤ P_max := by
      have h1 := Finset.single_le_sum (f := fun r : Fin (m + 1) => ‖toPair1CLM hS r.1‖ + ‖toPair2CLM hS r.1‖)
        (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m + 1)))
      dsimp only [P_max]; linarith
    have hK_le : K_rec ⟨j, Nat.lt_succ_of_le hj⟩ ≤ K_max := by
      have h1 := Finset.single_le_sum (f := fun r : Fin (m + 1) => K_rec r)
        (fun r _ => (hKrec_pos r).le) (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m + 1)))
      dsimp only [K_max]; linarith
    have hint_rhs : (∫ t in D.s₀..D.s_e, (‖toPair1CLM hS j (ZSol j hj F (proj t))‖ +
          ‖toPair2CLM hS j (ZSol j hj F (proj t))‖ + ‖F t‖) / D.wt t) ≤
        ((C_pair * P_max + 1) * D.Q ^ (2 : ℝ)) * IF := by
      have hsp : (∫ t in D.s₀..D.s_e, (‖toPair1CLM hS j (ZSol j hj F (proj t))‖ +
            ‖toPair2CLM hS j (ZSol j hj F (proj t))‖ + ‖F t‖) / D.wt t) =
          (∫ t in D.s₀..D.s_e, (‖toPair1CLM hS j (ZSol j hj F (proj t))‖ +
            ‖toPair2CLM hS j (ZSol j hj F (proj t))‖) / D.wt t) + IF := by
        rw [← intervalIntegral.integral_add hp_cont hF_w_int]
        exact intervalIntegral.integral_congr fun t _ => add_div _ _ _
      rw [hsp]
      have hmono := intervalIntegral.integral_mono_on hs0e.le hp_cont intervalIntegrable_const fun t ht => by
        have hp_wt : D.wt t = D.wt (proj t) := by
          have : (proj t : ℝ) = t := by simp [proj, Set.projIcc_of_mem hs0e.le ht]
          rw [this]
        rw [add_div, hp_wt]
        calc ‖toPair1CLM hS j (ZSol j hj F (proj t))‖ / D.wt (proj t) +
              ‖toPair2CLM hS j (ZSol j hj F (proj t))‖ / D.wt (proj t)
            ≤ C_pair * ‖toPair1CLM hS j‖ * IF + C_pair * ‖toPair2CLM hS j‖ * IF :=
              add_le_add (hp1 (proj t)) (hp2 (proj t))
          _ = C_pair * (‖toPair1CLM hS j‖ + ‖toPair2CLM hS j‖) * IF := by ring
          _ ≤ C_pair * P_max * IF :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_le hCpair_pos.le) hIF_nn
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hlen : D.s_e - D.s₀ ≤ D.Q ^ (2 : ℝ) := by simpa [rpow_two] using D.se_sub_s0_le hS
      have h1Q2 : 1 ≤ D.Q ^ (2 : ℝ) := one_le_rpow D.Q_ge_one (by norm_num)
      calc _ ≤ (D.s_e - D.s₀) * (C_pair * P_max * IF) + IF := add_le_add hmono le_rfl
        _ ≤ D.Q ^ (2 : ℝ) * (C_pair * P_max * IF) + D.Q ^ (2 : ℝ) * IF :=
            add_le_add (mul_le_mul_of_nonneg_right hlen (by positivity)) (le_mul_of_one_le_left hIF_nn h1Q2)
        _ = ((C_pair * P_max + 1) * D.Q ^ (2 : ℝ)) * IF := by ring
    have hpow_J : (1 + ∫ t in D.s₀..D.s_e, (k * D.lam t) * (1 + D.B t)) ^ j ≤
        (2 + Cr) ^ m * D.Q ^ (1500 * (m : ℝ)) := by
      have h1_le : 1 ≤ (2 + Cr) * D.Q ^ (1500 : ℝ) :=
        one_le_mul_of_one_le_of_one_le (by linarith) (one_le_rpow D.Q_ge_one (by norm_num))
      calc (1 + ∫ t in D.s₀..D.s_e, (k * D.lam t) * (1 + D.B t)) ^ j
          ≤ ((2 + Cr) * D.Q ^ (1500 : ℝ)) ^ j :=
            pow_le_pow_left₀ (by
              have : 0 ≤ ∫ t in D.s₀..D.s_e, (k * D.lam t) * (1 + D.B t) :=
                intervalIntegral.integral_nonneg hs0e.le fun t ht => mul_nonneg (hκ_pos t ht).le (by linarith [hB_nn t ht])
              linarith) hJ_bd j
        _ ≤ ((2 + Cr) * D.Q ^ (1500 : ℝ)) ^ m := pow_le_pow_right₀ h1_le hj
        _ = (2 + Cr) ^ m * (D.Q ^ (1500 : ℝ)) ^ m := mul_pow _ _ _
        _ = (2 + Cr) ^ m * D.Q ^ (1500 * (m : ℝ)) := by
            rw [← rpow_natCast (D.Q ^ (1500 : ℝ)) m, ← rpow_mul D.Q_pos.le]
    calc ‖ZSol j hj F s‖ / D.wt s
        ≤ K_rec ⟨j, Nat.lt_succ_of_le hj⟩ * (1 + ∫ t in D.s₀..D.s_e, (k * D.lam t) * (1 + D.B t)) ^ j *
            (∫ t in D.s₀..D.s_e, (‖toPair1CLM hS j (ZSol j hj F (proj t))‖ +
              ‖toPair2CLM hS j (ZSol j hj F (proj t))‖ + ‖F t‖) / D.wt t) := hrec_j
      _ ≤ (K_max * ((2 + Cr) ^ m * D.Q ^ (1500 * (m : ℝ)))) * (((C_pair * P_max + 1) * D.Q ^ (2 : ℝ)) * IF) := by
          have hJ_nn : 0 ≤ (1 + ∫ t in D.s₀..D.s_e, (k * D.lam t) * (1 + D.B t)) ^ j := by
            have : 0 ≤ ∫ t in D.s₀..D.s_e, (k * D.lam t) * (1 + D.B t) :=
              intervalIntegral.integral_nonneg hs0e.le fun t ht => mul_nonneg (hκ_pos t ht).le (by linarith [hB_nn t ht])
            positivity
          refine mul_le_mul (mul_le_mul hK_le hpow_J hJ_nn hKm_pos.le) hint_rhs
            (intervalIntegral.integral_nonneg hs0e.le fun t _ => div_nonneg (by positivity) (D.wt_pos t).le)
            (mul_nonneg hKm_pos.le (mul_nonneg (pow_nonneg (by linarith) _) (rpow_pos_of_pos D.Q_pos _).le))
      _ = (K_max * (2 + Cr) ^ m * (C_pair * P_max + 1)) * (D.Q ^ (1500 * (m : ℝ)) * D.Q ^ (2 : ℝ)) * IF := by ring
      _ ≤ D.Q * D.Q ^ (1500 * (m : ℝ) + 2) * IF := by
          rw [← rpow_add D.Q_pos]
          have hC1 : K_max * (2 + Cr) ^ m * (C_pair * P_max + 1) ≤ D.Q :=
            (by dsimp [C_const]; linarith : K_max * (2 + Cr) ^ m * (C_pair * P_max + 1) ≤ C_const).trans hCconst_le_Q
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 (rpow_pos_of_pos D.Q_pos _).le) hIF_nn
      _ = D.Q ^ (1500 * (m : ℝ) + 3) * IF := by
          rw [show D.Q * D.Q ^ (1500 * (m : ℝ) + 2) = D.Q ^ (1 : ℝ) * D.Q ^ (1500 * (m : ℝ) + 2) by rw [rpow_one],
            ← rpow_add D.Q_pos]; congr 2; ring
      _ ≤ D.Q ^ C_sm * IF :=
          mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le D.Q_ge_one (by dsimp [C_sm]; linarith)) hIF_nn

lemma prod10_ge_factor {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ : ℝ}
    (h1 : 1 ≤ a₁) (h2 : 1 ≤ a₂) (h3 : 1 ≤ a₃) (h4 : 1 ≤ a₄) (h5 : 1 ≤ a₅)
    (h6 : 1 ≤ a₆) (h7 : 1 ≤ a₇) (h8 : 1 ≤ a₈) (h9 : 1 ≤ a₉) (h10 : 1 ≤ a₁₀) :
    1 ≤ a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ ∧
    ∀ {b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ : ℝ},
      (0 ≤ b₁ ∧ b₁ ≤ a₁) → (0 ≤ b₂ ∧ b₂ ≤ a₂) → (0 ≤ b₃ ∧ b₃ ≤ a₃) → (0 ≤ b₄ ∧ b₄ ≤ a₄) → (0 ≤ b₅ ∧ b₅ ≤ a₅) →
      (0 ≤ b₆ ∧ b₆ ≤ a₆) → (0 ≤ b₇ ∧ b₇ ≤ a₇) → (0 ≤ b₈ ∧ b₈ ≤ a₈) → (0 ≤ b₉ ∧ b₉ ≤ a₉) → (0 ≤ b₁₀ ∧ b₁₀ ≤ a₁₀) →
      b₁ * b₂ * b₃ * b₄ * b₅ * b₆ * b₇ * b₈ * b₉ * b₁₀ ≤ a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈ * a₉ * a₁₀ := by
  have ha1 : 0 ≤ a₁ := by linarith
  have ha2 : 0 ≤ a₂ := by linarith
  have ha3 : 0 ≤ a₃ := by linarith
  have ha4 : 0 ≤ a₄ := by linarith
  have ha5 : 0 ≤ a₅ := by linarith
  have ha6 : 0 ≤ a₆ := by linarith
  have ha7 : 0 ≤ a₇ := by linarith
  have ha8 : 0 ≤ a₈ := by linarith
  have ha9 : 0 ≤ a₉ := by linarith
  have ha10 : 0 ≤ a₁₀ := by linarith
  constructor
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4) h5) h6) h7) h8) h9) h10
  · intro b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10
    have m2 := mul_le_mul hb1.2 hb2.2 hb2.1 ha1
    have m3 := mul_le_mul m2 hb3.2 hb3.1 (mul_nonneg ha1 ha2)
    have m4 := mul_le_mul m3 hb4.2 hb4.1 (mul_nonneg (mul_nonneg ha1 ha2) ha3)
    have m5 := mul_le_mul m4 hb5.2 hb5.1 (by positivity)
    have m6 := mul_le_mul m5 hb6.2 hb6.1 (by positivity)
    have m7 := mul_le_mul m6 hb7.2 hb7.1 (by positivity)
    have m8 := mul_le_mul m7 hb8.2 hb8.1 (by positivity)
    have m9 := mul_le_mul m8 hb9.2 hb9.1 (by positivity)
    exact mul_le_mul m9 hb10.2 hb10.1 (by positivity)


end SQG.PassageAux
