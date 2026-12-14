/-
High-frequency Galerkin ODE engine for Lemma `l:earlyall` (`sqg.tex` §10.1, lines 1896–1941):

1. **SOT-measurable linear Banach ODE solver** (`linear_banach_ode_sot_exists_unique`,
   `linear_banach_ode_sot_linear`, `linear_banach_ode_sot_lipschitz`): global two-sided mild ODE
   well-posedness for bounded operator families `A(τ) : E →L[ℝ] E` that are only strongly operator
   measurable (`∀ v, AEStronglyMeasurable (fun τ => A τ v)`).
2. **Carathéodory measurability into `L2E` and `H1D`** (`aestronglyMeasurable_intervalIntegral_of_caratheodory`,
   `aestronglyMeasurable_H1D_of_pointwise`): upgrades pointwise measurability of `s ↦ u(s)(y)` on
   `symE lo hi` directly to `AEStronglyMeasurable` in `H1D lo hi j` (`1 ≤ j`) via exact FTC
   cell-average projections in `L2E lo hi` (zero `SeparableSpace`/Pettis overhead).
3. **Finite high-frequency Galerkin space `GalH lo hi N K r`** on modes `3N/2 < n ≤ K`:
   exact synthesis `galSynth`, projection `galProj`, horizontal derivative `galDxCLM`, exact
   Parseval `HasWeakDxy` / `weakL2Raw` identities, modewise flat operator `galFlatOp` matching
   `flatL_finset_trigSum`, bounded SOT-measurable perturbation operator `galPertOp`, and the
   canonical Galerkin mild solution `galHighSol`.
-/
import Sqg.Strip.Cyl.Commutator
import Sqg.Strip.Passage.GraphModeOp

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal BigOperators Classical

noncomputable section

namespace SQG.Cyl

open SQG.PassageAux

/-! ### Part 1: SOT-measurable linear Banach ODE solver -/

section SOTBanachODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Measurability helper for finite product types `∀ i : ι, F i`. -/
lemma aestronglyMeasurable_finPi {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype ι] {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {f : α → ∀ i : ι, F i} (hf : ∀ i : ι, AEStronglyMeasurable (fun x => f x i) μ) :
    AEStronglyMeasurable f μ := by
  have heq : f = ∑ i : ι, fun x => Pi.single i (f x i) := by
    ext x j
    simp [Finset.sum_apply]
  rw [heq]
  refine Finset.aestronglyMeasurable_sum Finset.univ fun i _ => ?_
  have hcont_single : Continuous (fun v : F i => (Pi.single i v : ∀ j : ι, F j)) :=
    continuous_pi fun j => by
      by_cases hji : j = i
      · subst hji; simp only [Pi.single_eq_same]; exact continuous_id
      · simp [Pi.single_eq_of_ne hji, continuous_const]
  exact hcont_single.comp_aestronglyMeasurable (hf i)

omit [CompleteSpace E] in
/-- If `A : ℝ → (E →L[ℝ] E)` is uniformly bounded and strongly operator measurable on `Icc a b`,
and `z : C(Icc a b, E)` is continuous, then `τ ↦ A τ (z (projIcc a b hab τ))` is
`AEStronglyMeasurable` on `volume.restrict (Icc a b)`. -/
theorem aestronglyMeasurable_sot_apply {a b M_A : ℝ} (hab : a ≤ b) (hMA : 0 ≤ M_A)
    (A : ℝ → (E →L[ℝ] E))
    (hA_sot : ∀ v : E, AEStronglyMeasurable (fun τ => A τ v) (volume.restrict (Icc a b)))
    (hA_bd : ∀ τ ∈ Icc a b, ‖A τ‖ ≤ M_A)
    (z : C(Icc a b, E)) :
    AEStronglyMeasurable (fun τ => A τ (z (Set.projIcc a b hab τ))) (volume.restrict (Icc a b)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hμ0 : volume.restrict (Icc a a) = 0 := by
      rw [Icc_self, Measure.restrict_eq_zero]; exact measure_singleton a
    rw [hμ0]; exact aestronglyMeasurable_zero_measure _
  -- Partition `Icc a b` into `n + 1` uniform subintervals of width `h n = (b - a) / (n + 1)`.
  let h : ℕ → ℝ := fun n => (b - a) / ((n : ℝ) + 1)
  have hh_pos : ∀ n : ℕ, 0 < h n := fun n => div_pos (sub_pos.2 hlt) (by positivity)
  let cell : ℕ → ℕ → Set ℝ := fun n k =>
    if k = n then Icc (a + (k : ℝ) * h n) b
    else Ico (a + (k : ℝ) * h n) (a + ((k : ℝ) + 1) * h n)
  have hcell_meas : ∀ n k, MeasurableSet (cell n k) := fun n k => by
    dsimp only [cell]; split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Ico]
  let pt : ℕ → ℕ → Icc a b := fun n k => Set.projIcc a b hab (a + (k : ℝ) * h n)
  let g : ℕ → ℝ → E := fun n τ =>
    ∑ k ∈ Finset.range (n + 1), (cell n k).indicator (fun t => A t (z (pt n k))) τ
  have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) (volume.restrict (Icc a b)) := fun n => by
    have hfun : g n = ∑ k ∈ Finset.range (n + 1),
        (fun τ => (cell n k).indicator (fun t => A t (z (pt n k))) τ) := by
      ext τ; simp [g, Finset.sum_apply]
    rw [hfun]
    exact Finset.aestronglyMeasurable_sum _ fun k _ => (hA_sot (z (pt n k))).indicator (hcell_meas n k)
  -- For every `τ ∈ Icc a b` and `n : ℕ`, `τ` lies in a unique `cell n k` with `|τ - pt n k| ≤ h n`.
  have hcell_unique : ∀ (n : ℕ) (τ : ℝ), τ ∈ Icc a b →
      ∃ k ∈ Finset.range (n + 1),
        τ ∈ cell n k ∧
        (∀ j ∈ Finset.range (n + 1), τ ∈ cell n j → j = k) ∧
        |τ - (pt n k : ℝ)| ≤ h n := by
    intro n τ hτ
    have hhn : 0 < h n := hh_pos n
    have hgrid_end : a + ((n : ℝ) + 1) * h n = b := by
      dsimp only [h]; field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]; ring
    -- Pick `k = min n ⌊(τ - a) / h n⌋.toNat`
    let k : ℕ := min n ⌊(τ - a) / h n⌋.toNat
    have hk_le_n : k ≤ n := min_le_left _ _
    have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hk_le_n)
    have hq_nn : 0 ≤ (τ - a) / h n := div_nonneg (sub_nonneg.2 hτ.1) hhn.le
    have hfl_nn : 0 ≤ ⌊(τ - a) / h n⌋ := Int.floor_nonneg.2 hq_nn
    have hfl_coe : ((⌊(τ - a) / h n⌋.toNat : ℕ) : ℝ) = (⌊(τ - a) / h n⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hfl_nn
    have hτ_in : τ ∈ cell n k := by
      dsimp only [cell]
      by_cases hkn : k = n
      · simp only [hkn, ↓reduceIte, mem_Icc]
        refine ⟨?_, hτ.2⟩
        have hle_fl : (n : ℝ) ≤ (⌊(τ - a) / h n⌋ : ℝ) := by
          rw [← hfl_coe]
          have : n ≤ ⌊(τ - a) / h n⌋.toNat := by
            have hk_eq : min n ⌊(τ - a) / h n⌋.toNat = n := hkn
            exact min_eq_left_iff.1 hk_eq
          exact_mod_cast this
        have h1 : (n : ℝ) ≤ (τ - a) / h n := hle_fl.trans (Int.floor_le _)
        have h2 := (le_div_iff₀ hhn).1 h1
        linarith
      · simp only [hkn, ↓reduceIte, mem_Ico]
        have hlt_n : ⌊(τ - a) / h n⌋.toNat < n := by
          have : k < n := lt_of_le_of_ne hk_le_n hkn
          by_contra hge
          have hmin : k = n := min_eq_left (not_lt.1 hge)
          exact hkn hmin
        have hk_eq : (k : ℝ) = (⌊(τ - a) / h n⌋ : ℝ) := by
          have : k = ⌊(τ - a) / h n⌋.toNat := min_eq_right hlt_n.le
          rw [this, hfl_coe]
        rw [hk_eq]
        have h1 : (⌊(τ - a) / h n⌋ : ℝ) ≤ (τ - a) / h n := Int.floor_le _
        have h2 : (τ - a) / h n < (⌊(τ - a) / h n⌋ : ℝ) + 1 := Int.lt_floor_add_one _
        exact ⟨by linarith [(le_div_iff₀ hhn).1 h1], by linarith [(div_lt_iff₀ hhn).1 h2]⟩
    have huniq : ∀ j ∈ Finset.range (n + 1), τ ∈ cell n j → j = k := by
      intro j hj hτj
      have hj_le : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      by_contra hne
      have hdisj : ∀ u v : ℕ, u < v → v ≤ n → ¬ (τ ∈ cell n u ∧ τ ∈ cell n v) := by
        intro u v huv hvn ⟨hu, hv⟩
        have hu_ne : u ≠ n := by omega
        dsimp only [cell] at hu hv
        rw [ite_eq_right_iff.2 fun h => (hu_ne h).elim] at hu
        have hu_lt : τ < a + ((u : ℝ) + 1) * h n := hu.2
        have hv_ge : a + (v : ℝ) * h n ≤ τ := by
          split_ifs at hv <;> exact hv.1
        have huv' : (u : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast huv
        nlinarith [hhn]
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · exact hdisj j k hlt' hk_le_n ⟨hτj, hτ_in⟩
      · exact hdisj k j hgt' hj_le ⟨hτ_in, hτj⟩
    have hpt_eq : (pt n k : ℝ) = a + (k : ℝ) * h n := by
      have hge_a : a ≤ a + (k : ℝ) * h n := by nlinarith [Nat.cast_nonneg (α := ℝ) k, hhn]
      have hle_b : a + (k : ℝ) * h n ≤ b := by
        have hk_le' : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (show k ≤ n + 1 by omega)
        have := mul_le_mul_of_nonneg_right hk_le' hhn.le
        linarith
      exact congrArg Subtype.val (Set.projIcc_of_mem hab ⟨hge_a, hle_b⟩)
    have hdist : |τ - (pt n k : ℝ)| ≤ h n := by
      rw [hpt_eq]
      dsimp only [cell] at hτ_in
      by_cases hkn : k = n
      · simp only [hkn, ↓reduceIte, mem_Icc] at hτ_in
        rw [hkn, abs_of_nonneg (sub_nonneg.2 hτ_in.1)]
        linarith
      · simp only [hkn, ↓reduceIte, mem_Ico] at hτ_in
        rw [abs_of_nonneg (sub_nonneg.2 hτ_in.1)]
        linarith [hτ_in.2]
    exact ⟨k, hk_mem, hτ_in, huniq, hdist⟩
  -- Pointwise convergence `g n τ → A τ (z (projIcc τ))` for every `τ ∈ Icc a b`.
  refine aestronglyMeasurable_of_tendsto_ae atTop hg_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hz_cont := Metric.continuous_iff.1 z.continuous ⟨τ, hτ⟩ (ε / (M_A + 1)) (by positivity)
  obtain ⟨δ, hδ, hδ_z⟩ := hz_cont
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨k, hk_mem, hτk, huniq, hdist⟩ := hcell_unique n τ hτ
  have hgn_eq : g n τ = A τ (z (pt n k)) := by
    dsimp only [g]
    rw [Finset.sum_eq_single k]
    · exact Set.indicator_of_mem hτk _
    · intro j hj hjk
      exact Set.indicator_of_notMem (fun hmem => hjk (huniq j hj hmem)) _
    · intro hk_not; exact (hk_not hk_mem).elim
  have hproj_eq : Set.projIcc a b hab τ = ⟨τ, hτ⟩ := Set.projIcc_of_mem hab hτ
  rw [hgn_eq, hproj_eq, dist_eq_norm, ← map_sub]
  have hhn_lt : h n < δ := by
    have hn_gt : (b - a) / δ < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast (show N₀ ≤ n + 1 by omega))
    dsimp only [h]
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hδ).1 hn_gt
    linarith
  have hdist_sub : dist (pt n k) ⟨τ, hτ⟩ < δ := by
    change dist (pt n k : ℝ) τ < δ
    rw [Real.dist_eq, abs_sub_comm]
    exact lt_of_le_of_lt hdist hhn_lt
  have hz_lt : ‖z (pt n k) - z ⟨τ, hτ⟩‖ < ε / (M_A + 1) := by
    simpa [dist_eq_norm] using hδ_z (pt n k) hdist_sub
  calc ‖A τ (z (pt n k) - z ⟨τ, hτ⟩)‖
      ≤ ‖A τ‖ * ‖z (pt n k) - z ⟨τ, hτ⟩‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ M_A * ‖z (pt n k) - z ⟨τ, hτ⟩‖ := mul_le_mul_of_nonneg_right (hA_bd τ hτ) (norm_nonneg _)
    _ ≤ (M_A + 1) * ‖z (pt n k) - z ⟨τ, hτ⟩‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (M_A + 1) * (ε / (M_A + 1)) := mul_lt_mul_of_pos_left hz_lt (by positivity)
    _ = ε := by field_simp [show M_A + 1 ≠ 0 by positivity]

/-- Global two-sided linear mild ODE existence and uniqueness for **SOT-measurable** bounded
operator families `A : ℝ → (E →L[ℝ] E)` and strongly measurable bounded forcing `F : ℝ → E`. -/
theorem linear_banach_ode_sot_exists_unique {a b t₀ M_A M_F : ℝ} (hab : a ≤ b)
    (ht₀ : t₀ ∈ Icc a b) (hMA : 0 ≤ M_A) (_hMF : 0 ≤ M_F)
    (A : ℝ → (E →L[ℝ] E)) (F : ℝ → E)
    (hA_sot : ∀ v : E, AEStronglyMeasurable (fun τ => A τ v) (volume.restrict (Icc a b)))
    (hF_meas : AEStronglyMeasurable F (volume.restrict (Icc a b)))
    (hA_bd : ∀ τ ∈ Icc a b, ‖A τ‖ ≤ M_A)
    (hF_bd : ∀ τ ∈ Icc a b, ‖F τ‖ ≤ M_F)
    (y₀ : E) :
    ∃! y : C(Icc a b, E), ∀ t : Icc a b,
      y t = y₀ + ∫ τ in t₀..(t : ℝ), (A τ (y (Set.projIcc a b hab τ)) + F τ) := by
  set lam : ℝ := 2 * M_A + 1
  have hlam_pos : 0 < lam := by positivity
  have hint_rhs : ∀ (z : C(Icc a b, E)) (s₁ s₂ : ℝ), s₁ ∈ Icc a b → s₂ ∈ Icc a b →
      IntervalIntegrable (fun τ => A τ (z (Set.projIcc a b hab τ)) + F τ) volume s₁ s₂ := by
    intro z s₁ s₂ hs₁ hs₂
    have hsub : uIcc s₁ s₂ ⊆ Icc a b := uIcc_subset_Icc hs₁ hs₂
    have hAz_meas : AEStronglyMeasurable (fun τ => A τ (z (Set.projIcc a b hab τ)))
        (volume.restrict (Icc a b)) :=
      aestronglyMeasurable_sot_apply hab hMA A hA_sot hA_bd z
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
  let V : C(Icc a b, E) → C(Icc a b, E) := fun z =>
    ⟨fun t => y₀ + ∫ τ in t₀..(t : ℝ), (A τ (z (Set.projIcc a b hab τ)) + F τ), by
      have hcont_int : ContinuousOn
          (fun x => ∫ τ in t₀..x, (A τ (z (Set.projIcc a b hab τ)) + F τ)) (Icc a b) := by
        have h1 := intervalIntegral.continuousOn_primitive_interval'
          (hint_rhs z a b (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab))
          (by rw [uIcc_of_le hab]; exact ht₀)
        rwa [uIcc_of_le hab] at h1
      exact continuous_const.add (hcont_int.comp_continuous continuous_subtypeVal fun t => t.2)⟩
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
      rw [add_sub_add_right_eq_sub, ← map_sub, ← smul_sub]; rfl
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
          (Filter.Eventually.of_forall fun τ hτ => hbd_integrand τ (by rwa [uIoc_of_ge hle]))
          hint_exp.symm
        rw [intervalIntegral.integral_const_mul] at hni
        have hpos_int : 0 ≤ ∫ τ in (t : ℝ)..t₀, exp (lam * |τ - t₀|) :=
          intervalIntegral.integral_nonneg hle fun _ _ => (exp_pos _).le
        have habs_eq : |∫ τ in t₀..(t : ℝ), exp (lam * |τ - t₀|)| = ∫ τ in (t : ℝ)..t₀, exp (lam * |τ - t₀|) := by
          rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonneg hpos_int]
        rwa [habs_eq]
    calc exp (-(lam * |(t : ℝ) - t₀|)) *
          ‖∫ τ in t₀..(t : ℝ), A τ (exp (lam * |(Set.projIcc a b hab τ : ℝ) - t₀|) •
            ((g₁ - g₂) (Set.projIcc a b hab τ)))‖
        ≤ exp (-(lam * |(t : ℝ) - t₀|)) * ((M_A * ‖g₁ - g₂‖) * |∫ τ in t₀..(t : ℝ), exp (lam * |τ - t₀|)|) :=
          mul_le_mul_of_nonneg_left h2 (exp_pos _).le
      _ = (M_A * ‖g₁ - g₂‖) * (exp (-(lam * |(t : ℝ) - t₀|)) * |∫ τ in t₀..(t : ℝ), exp (lam * |τ - t₀|)|) := by ring
      _ ≤ (M_A * ‖g₁ - g₂‖) * (1 / lam) := mul_le_mul_of_nonneg_left hbi (by positivity)
      _ = (M_A / lam) * ‖g₁ - g₂‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖g₁ - g₂‖ := mul_le_mul_of_nonneg_right hMA_le (norm_nonneg _)
  let gstar : C(Icc a b, E) := hT_contr.fixedPoint T
  have hgstar_fix : T gstar = gstar := hT_contr.fixedPoint_isFixedPt
  let ystar : C(Icc a b, E) := Φ gstar
  have hystar_fix : V ystar = ystar := by
    have h1 : Φ (T gstar) = Φ gstar := congrArg Φ hgstar_fix
    rwa [show Φ (T gstar) = V (Φ gstar) from hinv_Φ (V (Φ gstar))] at h1
  refine ⟨ystar, fun t => (ContinuousMap.congr_fun hystar_fix t).symm, fun y hy => ?_⟩
  have hVy : V y = y := by ext t; exact (hy t).symm
  have hTfix : T (Φinv y) = Φinv y := by
    change Φinv (V (Φ (Φinv y))) = Φinv y
    rw [hinv_Φ, hVy]
  have heq_g : Φinv y = gstar := hT_contr.fixedPoint_unique hTfix
  calc y = Φ (Φinv y) := (hinv_Φ y).symm
    _ = Φ gstar := congrArg Φ heq_g

/-- Linearity of the unique SOT-measurable mild ODE solution in `(F, y₀)`. -/
theorem linear_banach_ode_sot_linear {a b t₀ M_A M_F₁ M_F₂ : ℝ} (hab : a ≤ b)
    (ht₀ : t₀ ∈ Icc a b) (hMA : 0 ≤ M_A) (_hMF₁ : 0 ≤ M_F₁) (_hMF₂ : 0 ≤ M_F₂)
    (A : ℝ → (E →L[ℝ] E)) (F₁ F₂ : ℝ → E) (c : ℝ)
    (hA_sot : ∀ v : E, AEStronglyMeasurable (fun τ => A τ v) (volume.restrict (Icc a b)))
    (hF₁_meas : AEStronglyMeasurable F₁ (volume.restrict (Icc a b)))
    (hF₂_meas : AEStronglyMeasurable F₂ (volume.restrict (Icc a b)))
    (hA_bd : ∀ τ ∈ Icc a b, ‖A τ‖ ≤ M_A)
    (hF₁_bd : ∀ τ ∈ Icc a b, ‖F₁ τ‖ ≤ M_F₁)
    (hF₂_bd : ∀ τ ∈ Icc a b, ‖F₂ τ‖ ≤ M_F₂)
    (y₀₁ y₀₂ : E) (y₁ y₂ y : C(Icc a b, E))
    (hy₁ : ∀ t : Icc a b, y₁ t = y₀₁ + ∫ τ in t₀..(t : ℝ), (A τ (y₁ (Set.projIcc a b hab τ)) + F₁ τ))
    (hy₂ : ∀ t : Icc a b, y₂ t = y₀₂ + ∫ τ in t₀..(t : ℝ), (A τ (y₂ (Set.projIcc a b hab τ)) + F₂ τ))
    (hy : ∀ t : Icc a b, y t = (y₀₁ + c • y₀₂) +
      ∫ τ in t₀..(t : ℝ), (A τ (y (Set.projIcc a b hab τ)) + (F₁ τ + c • F₂ τ))) :
    y = y₁ + c • y₂ := by
  have hint_one : ∀ (z : C(Icc a b, E)) (G : ℝ → E) (M_G : ℝ),
      AEStronglyMeasurable G (volume.restrict (Icc a b)) → (∀ τ ∈ Icc a b, ‖G τ‖ ≤ M_G) →
      ∀ t : Icc a b, IntervalIntegrable (fun τ => A τ (z (Set.projIcc a b hab τ)) + G τ) volume t₀ (t : ℝ) := by
    intro z G M_G hG_m hG_b t
    have hAz_m := aestronglyMeasurable_sot_apply hab hMA A hA_sot hA_bd z
    have hAz_i : IntegrableOn (fun τ => A τ (z (Set.projIcc a b hab τ))) (Icc a b) volume := by
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_A * ‖z‖)).mono' hAz_m ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hA_bd τ hτ) (ContinuousMap.norm_coe_le_norm z _) (norm_nonneg _) hMA)
    have hG_i : IntegrableOn G (Icc a b) volume := by
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := max M_G 0)).mono' hG_m ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      exact (hG_b τ hτ).trans (le_max_left _ _)
    exact ((hAz_i.add hG_i).mono_set (uIcc_subset_Icc ht₀ t.2)).intervalIntegrable
  have hcomb : ∀ t : Icc a b, (y₁ + c • y₂) t = (y₀₁ + c • y₀₂) +
      ∫ τ in t₀..(t : ℝ), (A τ ((y₁ + c • y₂) (Set.projIcc a b hab τ)) + (F₁ τ + c • F₂ τ)) := by
    intro t
    change y₁ t + c • y₂ t = _
    rw [hy₁ t, hy₂ t, smul_add, ← intervalIntegral.integral_smul, add_add_add_comm]
    congr 1
    have h2_smul : IntervalIntegrable (fun τ => c • (A τ (y₂ (Set.projIcc a b hab τ)) + F₂ τ)) volume t₀ (t : ℝ) :=
      ⟨(hint_one y₂ F₂ M_F₂ hF₂_meas hF₂_bd t).1.smul c, (hint_one y₂ F₂ M_F₂ hF₂_meas hF₂_bd t).2.smul c⟩
    rw [← intervalIntegral.integral_add (hint_one y₁ F₁ M_F₁ hF₁_meas hF₁_bd t) h2_smul]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    change (A τ (y₁ (Set.projIcc a b hab τ)) + F₁ τ) + c • (A τ (y₂ (Set.projIcc a b hab τ)) + F₂ τ) =
      A τ (y₁ (Set.projIcc a b hab τ) + c • y₂ (Set.projIcc a b hab τ)) + (F₁ τ + c • F₂ τ)
    rw [map_add, map_smul, smul_add]; abel
  have huniq := linear_banach_ode_sot_exists_unique hab ht₀ hMA (by positivity : 0 ≤ M_F₁ + |c| * M_F₂)
    A (fun τ => F₁ τ + c • F₂ τ) hA_sot (hF₁_meas.add (hF₂_meas.const_smul c)) hA_bd
    (fun τ hτ => (norm_add_le _ _).trans (add_le_add (hF₁_bd τ hτ)
      (by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hF₂_bd τ hτ) (abs_nonneg _))))
    (y₀₁ + c • y₀₂)
  exact huniq.unique hy hcomb

omit [CompleteSpace E] in
/-- Interval-difference formula & Lipschitz bound for an SOT-measurable mild ODE solution. -/
theorem linear_banach_ode_sot_sub_and_lip {a b t₀ M_A M_F : ℝ} (hab : a ≤ b)
    (ht₀ : t₀ ∈ Icc a b) (hMA : 0 ≤ M_A) (_hMF : 0 ≤ M_F)
    (A : ℝ → (E →L[ℝ] E)) (F : ℝ → E)
    (hA_sot : ∀ v : E, AEStronglyMeasurable (fun τ => A τ v) (volume.restrict (Icc a b)))
    (hF_meas : AEStronglyMeasurable F (volume.restrict (Icc a b)))
    (hA_bd : ∀ τ ∈ Icc a b, ‖A τ‖ ≤ M_A)
    (hF_bd : ∀ τ ∈ Icc a b, ‖F τ‖ ≤ M_F)
    (y₀ : E) (y : C(Icc a b, E))
    (hy : ∀ t : Icc a b, y t = y₀ + ∫ τ in t₀..(t : ℝ), (A τ (y (Set.projIcc a b hab τ)) + F τ)) :
    (∀ s₁ s₂ : Icc a b,
      IntervalIntegrable (fun τ => A τ (y (Set.projIcc a b hab τ)) + F τ) volume (s₁ : ℝ) (s₂ : ℝ) ∧
      y s₂ - y s₁ = ∫ τ in (s₁ : ℝ)..(s₂ : ℝ), (A τ (y (Set.projIcc a b hab τ)) + F τ) ∧
      ‖y s₂ - y s₁‖ ≤ (M_A * ‖y‖ + M_F) * |(s₂ : ℝ) - (s₁ : ℝ)|) := by
  have hint_all : IntegrableOn (fun τ => A τ (y (Set.projIcc a b hab τ)) + F τ) (Icc a b) volume := by
    have hAz_m := aestronglyMeasurable_sot_apply hab hMA A hA_sot hA_bd y
    have hAz_i : IntegrableOn (fun τ => A τ (y (Set.projIcc a b hab τ))) (Icc a b) volume := by
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_A * ‖y‖)).mono' hAz_m ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hA_bd τ hτ) (ContinuousMap.norm_coe_le_norm y _) (norm_nonneg _) hMA)
    have hF_i : IntegrableOn F (Icc a b) volume := by
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_F)).mono' hF_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      exact hF_bd τ hτ
    exact hAz_i.add hF_i
  intro s₁ s₂
  have hi12 : IntervalIntegrable (fun τ => A τ (y (Set.projIcc a b hab τ)) + F τ) volume (s₁ : ℝ) (s₂ : ℝ) :=
    (hint_all.mono_set (uIcc_subset_Icc s₁.2 s₂.2)).intervalIntegrable
  have hi01 : IntervalIntegrable (fun τ => A τ (y (Set.projIcc a b hab τ)) + F τ) volume t₀ (s₁ : ℝ) :=
    (hint_all.mono_set (uIcc_subset_Icc ht₀ s₁.2)).intervalIntegrable
  have hdiff : y s₂ - y s₁ = ∫ τ in (s₁ : ℝ)..(s₂ : ℝ), (A τ (y (Set.projIcc a b hab τ)) + F τ) := by
    rw [hy s₂, hy s₁, add_sub_add_left_eq_sub]
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi01 hi12
    rw [← hadd]; abel
  refine ⟨hi12, hdiff, ?_⟩
  rw [hdiff]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => ?_
  have hτ_Icc : τ ∈ Icc a b := (uIoc_subset_uIcc.trans (uIcc_subset_Icc s₁.2 s₂.2)) hτ
  calc ‖A τ (y (Set.projIcc a b hab τ)) + F τ‖
      ≤ ‖A τ (y (Set.projIcc a b hab τ))‖ + ‖F τ‖ := norm_add_le _ _
    _ ≤ ‖A τ‖ * ‖y (Set.projIcc a b hab τ)‖ + M_F :=
        add_le_add (ContinuousLinearMap.le_opNorm _ _) (hF_bd τ hτ_Icc)
    _ ≤ M_A * ‖y‖ + M_F :=
        add_le_add (mul_le_mul (hA_bd τ hτ_Icc) (ContinuousMap.norm_coe_le_norm y _) (norm_nonneg _) hMA) le_rfl

end SOTBanachODE

/-! ### Part 2: Carathéodory measurability into `ℝ`, `L2E`, and `H1D` -/

/-- Riemann-sum measurability of a parameter-dependent interval integral `s ↦ ∫ x in a..b, f s x`
when `x ↦ f s x` is continuous on `Icc a b` for each `s ∈ I` and `s ↦ f s x` is
`AEStronglyMeasurable` on `volume.restrict I` for each `x ∈ Icc a b`. -/
theorem aestronglyMeasurable_intervalIntegral_of_caratheodory {a b : ℝ} (hab : a ≤ b)
    {I : Set ℝ} (hI : MeasurableSet I) {f : ℝ → ℝ → ℝ}
    (hf_cont : ∀ s ∈ I, ContinuousOn (f s) (Icc a b))
    (hf_meas : ∀ x ∈ Icc a b, AEStronglyMeasurable (fun s => f s x) (volume.restrict I)) :
    AEStronglyMeasurable (fun s => ∫ x in a..b, f s x) (volume.restrict I) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [intervalIntegral.integral_same]; exact aestronglyMeasurable_const
  -- Approximate `∫_a^b f s x dx` by left-endpoint Riemann sums `R n s`.
  let h : ℕ → ℝ := fun n => (b - a) / ((n : ℝ) + 1)
  have hh_pos : ∀ n : ℕ, 0 < h n := fun n => div_pos (sub_pos.2 hlt) (by positivity)
  let xpt : ℕ → ℕ → ℝ := fun n k => a + (k : ℝ) * h n
  have hxpt_mem : ∀ n k, k ≤ n → xpt n k ∈ Icc a b := fun n k hk => by
    have hhn := hh_pos n
    have hk' : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (show k ≤ n + 1 by omega)
    refine ⟨by dsimp [xpt]; nlinarith [Nat.cast_nonneg (α := ℝ) k], ?_⟩
    dsimp [xpt, h]
    have h1 : (k : ℝ) * ((b - a) / ((n : ℝ) + 1)) ≤ ((n : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right hk' hhn.le
    have h2 : ((n : ℝ) + 1) * ((b - a) / ((n : ℝ) + 1)) = b - a := by
      field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
    linarith
  let R : ℕ → ℝ → ℝ := fun n s =>
    ∑ k ∈ Finset.range (n + 1), h n * f s (xpt n k)
  have hR_meas : ∀ n : ℕ, AEStronglyMeasurable (R n) (volume.restrict I) := fun n => by
    have hfun : R n = ∑ k ∈ Finset.range (n + 1), (fun s => h n * f s (xpt n k)) := by
      ext s; simp [R, Finset.sum_apply]
    rw [hfun]
    exact Finset.aestronglyMeasurable_sum _ fun k hk =>
      (hf_meas (xpt n k) (hxpt_mem n k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))).const_mul (h n)
  refine aestronglyMeasurable_of_tendsto_ae atTop hR_meas ?_
  filter_upwards [ae_restrict_mem hI] with s hs
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (hf_cont s hs)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_uc⟩ := huc (ε / (b - a + 1)) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨N₀, fun n hn => ?_⟩
  have hhn_pos : 0 < h n := hh_pos n
  have hhn_lt : h n < δ := by
    have hn_gt : (b - a) / δ < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast (show N₀ ≤ n + 1 by omega))
    dsimp only [h]
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hδ).1 hn_gt
    linarith
  -- Split `∫_a^b f s x dx = ∑_{k=0}^n ∫_{x_k}^{x_{k+1}} f s x dx`
  have hsplit : ∀ m : ℕ, m ≤ n + 1 →
      (∫ x in a..(xpt n m), f s x) =
        ∑ k ∈ Finset.range m, ∫ x in (xpt n k)..(xpt n (k + 1)), f s x := by
    intro m
    induction m with
    | zero => intro _; simp [xpt]
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have hsub1 : uIcc a (xpt n m) ⊆ Icc a b := by
        have h1 : a ≤ xpt n m := by dsimp [xpt]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have h2 : xpt n m ≤ b := by
          have hm' : (m : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (show m ≤ n + 1 by omega)
          have h3 : (m : ℝ) * h n ≤ ((n : ℝ) + 1) * h n := mul_le_mul_of_nonneg_right hm' hhn_pos.le
          have h4 : ((n : ℝ) + 1) * h n = b - a := by dsimp [h]; field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
          dsimp [xpt]; linarith
        rw [uIcc_of_le h1]; exact Icc_subset_Icc le_rfl h2
      have hsub2 : uIcc (xpt n m) (xpt n (m + 1)) ⊆ Icc a b := by
        have h1 : a ≤ xpt n m := by dsimp [xpt]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
        have h12 : xpt n m ≤ xpt n (m + 1) := by dsimp [xpt]; push_cast; linarith
        have h2 : xpt n (m + 1) ≤ b := by
          have hm' : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hm
          have h3 : ((m + 1 : ℕ) : ℝ) * h n ≤ ((n : ℝ) + 1) * h n := mul_le_mul_of_nonneg_right hm' hhn_pos.le
          have h4 : ((n : ℝ) + 1) * h n = b - a := by dsimp [h]; field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
          dsimp [xpt]; linarith
        rw [uIcc_of_le h12]; exact Icc_subset_Icc h1 h2
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((hf_cont s hs).mono hsub1).intervalIntegrable
        ((hf_cont s hs).mono hsub2).intervalIntegrable).symm
  have hxpt_end : xpt n (n + 1) = b := by
    dsimp [xpt, h]; push_cast; field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]; ring
  have hint_eq := hsplit (n + 1) le_rfl
  rw [hxpt_end] at hint_eq
  rw [Real.dist_eq, hint_eq]
  have hdiff_sum : R n s - ∑ k ∈ Finset.range (n + 1), ∫ x in (xpt n k)..(xpt n (k + 1)), f s x =
      ∑ k ∈ Finset.range (n + 1), ∫ x in (xpt n k)..(xpt n (k + 1)), (f s (xpt n k) - f s x) := by
    dsimp only [R]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hstep : xpt n (k + 1) - xpt n k = h n := by dsimp [xpt]; push_cast; ring
    have hsub_k : uIcc (xpt n k) (xpt n (k + 1)) ⊆ Icc a b := by
      have h1 : a ≤ xpt n k := (hxpt_mem n k hk_le).1
      have h12 : xpt n k ≤ xpt n (k + 1) := by linarith
      have h2 : xpt n (k + 1) ≤ b := by
        have hk' : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (show k + 1 ≤ n + 1 by omega)
        have h3 : ((k + 1 : ℕ) : ℝ) * h n ≤ ((n : ℝ) + 1) * h n := mul_le_mul_of_nonneg_right hk' hhn_pos.le
        have h4 : ((n : ℝ) + 1) * h n = b - a := by dsimp [h]; field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
        dsimp [xpt]; linarith
      rw [uIcc_of_le h12]; exact Icc_subset_Icc h1 h2
    rw [intervalIntegral.integral_sub intervalIntegrable_const (((hf_cont s hs).mono hsub_k).intervalIntegrable),
      intervalIntegral.integral_const, smul_eq_mul, hstep]
  rw [hdiff_sum]
  have hterm_le : ∀ k ∈ Finset.range (n + 1),
      |∫ x in (xpt n k)..(xpt n (k + 1)), (f s (xpt n k) - f s x)| ≤ h n * (ε / (b - a + 1)) := by
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hstep : xpt n (k + 1) - xpt n k = h n := by dsimp [xpt]; push_cast; ring
    have hle_k : xpt n k ≤ xpt n (k + 1) := by linarith
    have hsub_k : Icc (xpt n k) (xpt n (k + 1)) ⊆ Icc a b := by
      refine Icc_subset_Icc (hxpt_mem n k hk_le).1 ?_
      have hk' : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (show k + 1 ≤ n + 1 by omega)
      have h3 : ((k + 1 : ℕ) : ℝ) * h n ≤ ((n : ℝ) + 1) * h n := mul_le_mul_of_nonneg_right hk' hhn_pos.le
      have h4 : ((n : ℝ) + 1) * h n = b - a := by dsimp [h]; field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
      dsimp [xpt]; linarith
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := xpt n k) (b := xpt n (k + 1))
      (C := ε / (b - a + 1)) (f := fun x => f s (xpt n k) - f s x) fun x hx => by
        rw [uIoc_of_le hle_k] at hx
        have hx_mem : x ∈ Icc a b := hsub_k ⟨hx.1.le, hx.2⟩
        have hdx : dist (xpt n k) x < δ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hx.1.le)]
          exact lt_of_le_of_lt (by linarith [hx.2]) hhn_lt
        have hfx := hδ_uc (xpt n k) (hxpt_mem n k hk_le) x hx_mem hdx
        simpa [Real.dist_eq, Real.norm_eq_abs] using hfx.le
    rw [Real.norm_eq_abs, hstep, abs_of_pos hhn_pos] at hbd
    linarith
  calc |∑ k ∈ Finset.range (n + 1), ∫ x in (xpt n k)..(xpt n (k + 1)), (f s (xpt n k) - f s x)|
      ≤ ∑ k ∈ Finset.range (n + 1), |∫ x in (xpt n k)..(xpt n (k + 1)), (f s (xpt n k) - f s x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (n + 1), (h n * (ε / (b - a + 1))) := Finset.sum_le_sum hterm_le
    _ = ((n : ℝ) + 1) * (h n * (ε / (b - a + 1))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ = (b - a) * (ε / (b - a + 1)) := by
        dsimp only [h]; field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
    _ < (b - a + 1) * (ε / (b - a + 1)) := by
        exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = ε := by field_simp [show b - a + 1 ≠ 0 by linarith]

/-! #### Exact cell-average projection on `L2E lo hi` and `H1D` Carathéodory measurability -/

/-- Indicator vector `χ_S ∈ L2E lo hi` for a measurable set `S ⊆ ℝ`. -/
def indL2E {lo hi : ℝ} (hlo : 0 < lo) (S : Set ℝ) (hS : MeasurableSet S) : L2E lo hi :=
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
  ((memLp_const (1 : ℝ)).indicator hS.nullMeasurableSet).toLp (S.indicator (fun _ => (1 : ℝ)))

lemma indL2E_coeFn {lo hi : ℝ} (hlo : 0 < lo) (S : Set ℝ) (hS : MeasurableSet S) :
    ((indL2E hlo S hS : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
      S.indicator (fun _ => (1 : ℝ)) := by
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
  exact ((memLp_const (1 : ℝ)).indicator hS.nullMeasurableSet).coeFn_toLp

/-- Uniform partition cell `k ∈ {0, ..., M}` of `[lo, hi]` (width `h = (hi - lo) / (M + 1)`). -/
def symCellPos (lo hi : ℝ) (M k : ℕ) : Set ℝ :=
  let h := (hi - lo) / ((M : ℝ) + 1)
  if k = M then Icc (lo + (k : ℝ) * h) hi
  else Ico (lo + (k : ℝ) * h) (lo + ((k : ℝ) + 1) * h)

/-- Symmetric negative cell `k ∈ {0, ..., M}` of `[-hi, -lo]`. -/
def symCellNeg (lo hi : ℝ) (M k : ℕ) : Set ℝ :=
  let h := (hi - lo) / ((M : ℝ) + 1)
  if k = M then Icc (-hi) (-(lo + (k : ℝ) * h))
  else Ioc (-(lo + ((k : ℝ) + 1) * h)) (-(lo + (k : ℝ) * h))

lemma measurableSet_symCellPos (lo hi : ℝ) (M k : ℕ) : MeasurableSet (symCellPos lo hi M k) := by
  unfold symCellPos; split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Ico]

lemma measurableSet_symCellNeg (lo hi : ℝ) (M k : ℕ) : MeasurableSet (symCellNeg lo hi M k) := by
  unfold symCellNeg; split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Ioc]

/-- Exact piecewise-constant cell-average operator `cellAvg lo hi M : L2E lo hi → L2E lo hi`
averaging over the `2(M + 1)` uniform subintervals of `symE lo hi = [-hi, -lo] ∪ [lo, hi]`. -/
def cellAvg {lo hi : ℝ} (hlo : 0 < lo) (M : ℕ) (w : L2E lo hi) : L2E lo hi :=
  let h := (hi - lo) / ((M : ℝ) + 1)
  (∑ k ∈ Finset.range (M + 1),
    (h⁻¹ * ∫ t in (lo + (k : ℝ) * h)..(lo + ((k : ℝ) + 1) * h), (w : ℝ → ℝ) t) •
      indL2E hlo (symCellPos lo hi M k) (measurableSet_symCellPos lo hi M k)) +
  (∑ k ∈ Finset.range (M + 1),
    (h⁻¹ * ∫ t in (-(lo + ((k : ℝ) + 1) * h))..(-(lo + (k : ℝ) * h)), (w : ℝ → ℝ) t) •
      indL2E hlo (symCellNeg lo hi M k) (measurableSet_symCellNeg lo hi M k))

private lemma cellAvg_sub {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (M : ℕ) (u v : L2E lo hi) :
    cellAvg hlo M (u - v) = cellAvg hlo M u - cellAvg hlo M v := by
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
  have hu_int : IntegrableOn (u : ℝ → ℝ) (symE lo hi) volume := (Lp.memLp u).integrable one_le_two
  have hv_int : IntegrableOn (v : ℝ → ℝ) (symE lo hi) volume := (Lp.memLp v).integrable one_le_two
  set h := (hi - lo) / ((M : ℝ) + 1)
  have hh_pos : 0 < h := div_pos (sub_pos.2 hlt) (by positivity)
  have hsub_pos : ∀ k ∈ Finset.range (M + 1),
      uIoc (lo + (k : ℝ) * h) (lo + ((k : ℝ) + 1) * h) ⊆ symE lo hi := fun k hk => by
    have hk_le : k ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hle : lo + (k : ℝ) * h ≤ lo + ((k : ℝ) + 1) * h := by linarith
    rw [uIoc_of_le hle, symE_eq_union hlo]
    intro t ht
    refine Or.inr ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) k, ht.1], ?_⟩
    have hk1 : ((k : ℝ) + 1) ≤ (M : ℝ) + 1 := by exact_mod_cast (show k + 1 ≤ M + 1 by omega)
    have h1 : ((k : ℝ) + 1) * h ≤ ((M : ℝ) + 1) * h := mul_le_mul_of_nonneg_right hk1 hh_pos.le
    have h2 : ((M : ℝ) + 1) * h = hi - lo := by dsimp [h]; field_simp [show ((M : ℝ) + 1) ≠ 0 by positivity]
    linarith [ht.2]
  have hsub_neg : ∀ k ∈ Finset.range (M + 1),
      uIoc (-(lo + ((k : ℝ) + 1) * h)) (-(lo + (k : ℝ) * h)) ⊆ symE lo hi := fun k hk => by
    have hk_le : k ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hle : -(lo + ((k : ℝ) + 1) * h) ≤ -(lo + (k : ℝ) * h) := by linarith
    rw [uIoc_of_le hle, symE_eq_union hlo]
    intro t ht
    refine Or.inl ⟨?_, by nlinarith [Nat.cast_nonneg (α := ℝ) k, ht.2]⟩
    have hk1 : ((k : ℝ) + 1) ≤ (M : ℝ) + 1 := by exact_mod_cast (show k + 1 ≤ M + 1 by omega)
    have h1 : ((k : ℝ) + 1) * h ≤ ((M : ℝ) + 1) * h := mul_le_mul_of_nonneg_right hk1 hh_pos.le
    have h2 : ((M : ℝ) + 1) * h = hi - lo := by dsimp [h]; field_simp [show ((M : ℝ) + 1) ≠ 0 by positivity]
    linarith [ht.1]
  have hint_sub : ∀ (a₁ b₁ : ℝ), uIoc a₁ b₁ ⊆ symE lo hi →
      (∫ t in a₁..b₁, ((u - v : L2E lo hi) : ℝ → ℝ) t) =
        (∫ t in a₁..b₁, (u : ℝ → ℝ) t) - ∫ t in a₁..b₁, (v : ℝ → ℝ) t := fun a₁ b₁ hsub => by
    have hae : ∀ᵐ t ∂volume, t ∈ uIoc a₁ b₁ →
        ((u - v : L2E lo hi) : ℝ → ℝ) t = (u : ℝ → ℝ) t - (v : ℝ → ℝ) t :=
      (ae_restrict_iff' measurableSet_uIoc).1 (ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_sub u v))
    rw [intervalIntegral.integral_congr_ae hae,
      intervalIntegral.integral_sub (intervalIntegrable_iff.2 (hu_int.mono_set hsub))
        (intervalIntegrable_iff.2 (hv_int.mono_set hsub))]
  change (∑ k ∈ Finset.range (M + 1),
      (h⁻¹ * ∫ t in (lo + (k : ℝ) * h)..(lo + ((k : ℝ) + 1) * h), ((u - v : L2E lo hi) : ℝ → ℝ) t) •
        indL2E hlo (symCellPos lo hi M k) (measurableSet_symCellPos lo hi M k)) +
    (∑ k ∈ Finset.range (M + 1),
      (h⁻¹ * ∫ t in (-(lo + ((k : ℝ) + 1) * h))..(-(lo + (k : ℝ) * h)), ((u - v : L2E lo hi) : ℝ → ℝ) t) •
        indL2E hlo (symCellNeg lo hi M k) (measurableSet_symCellNeg lo hi M k)) = _
  have h1 : (∑ k ∈ Finset.range (M + 1),
      (h⁻¹ * ∫ t in (lo + (k : ℝ) * h)..(lo + ((k : ℝ) + 1) * h), ((u - v : L2E lo hi) : ℝ → ℝ) t) •
        indL2E (hi := hi) hlo (symCellPos lo hi M k) (measurableSet_symCellPos lo hi M k)) =
      (∑ k ∈ Finset.range (M + 1),
        (h⁻¹ * ∫ t in (lo + (k : ℝ) * h)..(lo + ((k : ℝ) + 1) * h), (u : ℝ → ℝ) t) •
          indL2E (hi := hi) hlo (symCellPos lo hi M k) (measurableSet_symCellPos lo hi M k)) -
      (∑ k ∈ Finset.range (M + 1),
        (h⁻¹ * ∫ t in (lo + (k : ℝ) * h)..(lo + ((k : ℝ) + 1) * h), (v : ℝ → ℝ) t) •
          indL2E (hi := hi) hlo (symCellPos lo hi M k) (measurableSet_symCellPos lo hi M k)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hint_sub _ _ (hsub_pos k hk), mul_sub, sub_smul]
  have h2 : (∑ k ∈ Finset.range (M + 1),
      (h⁻¹ * ∫ t in (-(lo + ((k : ℝ) + 1) * h))..(-(lo + (k : ℝ) * h)), ((u - v : L2E lo hi) : ℝ → ℝ) t) •
        indL2E (hi := hi) hlo (symCellNeg lo hi M k) (measurableSet_symCellNeg lo hi M k)) =
      (∑ k ∈ Finset.range (M + 1),
        (h⁻¹ * ∫ t in (-(lo + ((k : ℝ) + 1) * h))..(-(lo + (k : ℝ) * h)), (u : ℝ → ℝ) t) •
          indL2E (hi := hi) hlo (symCellNeg lo hi M k) (measurableSet_symCellNeg lo hi M k)) -
      (∑ k ∈ Finset.range (M + 1),
        (h⁻¹ * ∫ t in (-(lo + ((k : ℝ) + 1) * h))..(-(lo + (k : ℝ) * h)), (v : ℝ → ℝ) t) •
          indL2E (hi := hi) hlo (symCellNeg lo hi M k) (measurableSet_symCellNeg lo hi M k)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hint_sub _ _ (hsub_neg k hk), mul_sub, sub_smul]
  rw [h1, h2]; unfold cellAvg; dsimp only; abel

private lemma cellAvg_coeFn_ae {lo hi : ℝ} (hlo : 0 < lo) (M : ℕ) (w : L2E lo hi) :
    let h := (hi - lo) / ((M : ℝ) + 1)
    ((cellAvg hlo M w : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
      fun y =>
        (∑ k ∈ Finset.range (M + 1),
          (h⁻¹ * ∫ t in (lo + (k : ℝ) * h)..(lo + ((k : ℝ) + 1) * h), (w : ℝ → ℝ) t) *
            (symCellPos lo hi M k).indicator (fun _ => (1 : ℝ)) y) +
        (∑ k ∈ Finset.range (M + 1),
          (h⁻¹ * ∫ t in (-(lo + ((k : ℝ) + 1) * h))..(-(lo + (k : ℝ) * h)), (w : ℝ → ℝ) t) *
            (symCellNeg lo hi M k).indicator (fun _ => (1 : ℝ)) y) := by
  intro h
  have hsum_ae : ∀ (s : Finset ℕ) (c : ℕ → ℝ) (S : ℕ → Set ℝ) (hS : ∀ k, MeasurableSet (S k)),
      ((∑ k ∈ s, c k • indL2E hlo (S k) (hS k) : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
        fun y => ∑ k ∈ s, c k * (S k).indicator (fun _ => (1 : ℝ)) y := by
    intro s c S hS
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (symE lo hi))] with y hy
      rw [Finset.sum_empty, Finset.sum_empty, hy]; rfl
    | insert k s hk ih =>
      rw [Finset.sum_insert hk]
      filter_upwards [Lp.coeFn_add (c k • indL2E hlo (S k) (hS k)) (∑ j ∈ s, c j • indL2E hlo (S j) (hS j)),
        Lp.coeFn_smul (c k) (indL2E hlo (S k) (hS k)), indL2E_coeFn hlo (S k) (hS k), ih] with y h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Finset.sum_insert hk]
  unfold cellAvg
  dsimp only
  filter_upwards [Lp.coeFn_add
      (∑ k ∈ Finset.range (M + 1),
        (h⁻¹ * ∫ t in (lo + (k : ℝ) * h)..(lo + ((k : ℝ) + 1) * h), (w : ℝ → ℝ) t) •
          indL2E (hi := hi) hlo (symCellPos lo hi M k) (measurableSet_symCellPos lo hi M k))
      (∑ k ∈ Finset.range (M + 1),
        (h⁻¹ * ∫ t in (-(lo + ((k : ℝ) + 1) * h))..(-(lo + (k : ℝ) * h)), (w : ℝ → ℝ) t) •
          indL2E (hi := hi) hlo (symCellNeg lo hi M k) (measurableSet_symCellNeg lo hi M k)),
    hsum_ae (Finset.range (M + 1)) _ (symCellPos lo hi M) (measurableSet_symCellPos lo hi M),
    hsum_ae (Finset.range (M + 1)) _ (symCellNeg lo hi M) (measurableSet_symCellNeg lo hi M)] with y h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]

/-- `cellAvg` is a contraction on `L2E lo hi`: `‖cellAvg hlo M w‖ ≤ ‖w‖`. -/
lemma cellAvg_norm_le {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (M : ℕ) (w : L2E lo hi) :
    ‖cellAvg hlo M w‖ ≤ ‖w‖ := by
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
  set h := (hi - lo) / ((M : ℝ) + 1)
  have hh_pos : 0 < h := div_pos (sub_pos.2 hlt) (by positivity)
  have hgrid_end : lo + ((M : ℝ) + 1) * h = hi := by
    dsimp [h]; field_simp [show ((M : ℝ) + 1) ≠ 0 by positivity]; ring
  -- Helper: Cauchy–Schwarz on a cell `[a₁, b₁]` of length `h`: `(h⁻¹ ∫_{a₁}^{b₁} w)² * h ≤ ∫_{a₁}^{b₁} w²`.
  have hcs_cell : ∀ (a₁ b₁ : ℝ), b₁ - a₁ = h → Icc a₁ b₁ ⊆ symE lo hi →
      (h⁻¹ * ∫ t in a₁..b₁, (w : ℝ → ℝ) t) ^ 2 * h ≤ ∫ t in a₁..b₁, (w : ℝ → ℝ) t ^ 2 := by
    intro a₁ b₁ hlen hsub
    have hab : a₁ ≤ b₁ := by linarith
    have hw_L2 : MemLp (w : ℝ → ℝ) 2 (volume.restrict (Icc a₁ b₁)) :=
      (Lp.memLp w).mono_measure (Measure.restrict_mono hsub le_rfl)
    have h1_L2 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict (Icc a₁ b₁)) := by
      have : IsFiniteMeasure (volume.restrict (Icc a₁ b₁)) := ⟨by simp⟩
      exact memLp_const 1
    have hcs := abs_real_inner_le_norm (h1_L2.toLp (fun _ => (1 : ℝ))) (hw_L2.toLp (w : ℝ → ℝ))
    have hinner : ⟪h1_L2.toLp (fun _ => (1 : ℝ)), hw_L2.toLp (w : ℝ → ℝ)⟫ = ∫ t in a₁..b₁, (w : ℝ → ℝ) t := by
      rw [L2.inner_def, intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine integral_congr_ae ?_
      filter_upwards [h1_L2.coeFn_toLp, hw_L2.coeFn_toLp] with t h1 h2
      rw [h1, h2]; simp
    have hnorm1 : ‖h1_L2.toLp (fun _ => (1 : ℝ))‖ ^ 2 = h := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have heq : (∫ t in Icc a₁ b₁, ⟪(h1_L2.toLp (fun _ => (1 : ℝ)) : ℝ → ℝ) t,
            (h1_L2.toLp (fun _ => (1 : ℝ)) : ℝ → ℝ) t⟫) = ∫ _ in Icc a₁ b₁, (1 : ℝ) := by
        refine integral_congr_ae ?_
        filter_upwards [h1_L2.coeFn_toLp] with t ht
        rw [ht]; simp
      rw [heq, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), hlen]
    have hnormw : ‖hw_L2.toLp (w : ℝ → ℝ)‖ ^ 2 = ∫ t in a₁..b₁, (w : ℝ → ℝ) t ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hab,
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine integral_congr_ae ?_
      filter_upwards [hw_L2.coeFn_toLp] with t ht; simp [ht, sq]
    rw [hinner] at hcs
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [sq_abs, mul_pow, hnorm1, hnormw] at hsq
    calc (h⁻¹ * ∫ t in a₁..b₁, (w : ℝ → ℝ) t) ^ 2 * h
        = (∫ t in a₁..b₁, (w : ℝ → ℝ) t) ^ 2 * h⁻¹ := by field_simp [hh_pos.ne']
      _ ≤ (h * ∫ t in a₁..b₁, (w : ℝ → ℝ) t ^ 2) * h⁻¹ :=
          mul_le_mul_of_nonneg_right hsq (inv_nonneg.2 hh_pos.le)
      _ = ∫ t in a₁..b₁, (w : ℝ → ℝ) t ^ 2 := by field_simp [hh_pos.ne']
  -- Compute `‖cellAvg hlo M w‖²` via pairwise disjointness of all `2(M+1)` cells.
  have hpos_disj : ∀ k₁ k₂, k₁ ∈ Finset.range (M + 1) → k₂ ∈ Finset.range (M + 1) → k₁ ≠ k₂ →
      Disjoint (symCellPos lo hi M k₁) (symCellPos lo hi M k₂) := by
    intro k₁ k₂ hk₁ hk₂ hne
    rw [Set.disjoint_left]
    intro y h1 h2
    have hord : ∀ u v, u < v → v ≤ M → y ∈ symCellPos lo hi M u → y ∈ symCellPos lo hi M v → False := by
      intro u v huv hvM hu hv
      unfold symCellPos at hu hv
      rw [ite_eq_right_iff.2 fun h => by omega] at hu
      have hv_ge : lo + (v : ℝ) * h ≤ y := by split_ifs at hv <;> exact hv.1
      have huv' : (u : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast huv
      nlinarith [hu.2, hh_pos]
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · exact hord k₁ k₂ hlt' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk₂)) h1 h2
    · exact hord k₂ k₁ hgt' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk₁)) h2 h1
  have hneg_disj : ∀ k₁ k₂, k₁ ∈ Finset.range (M + 1) → k₂ ∈ Finset.range (M + 1) → k₁ ≠ k₂ →
      Disjoint (symCellNeg lo hi M k₁) (symCellNeg lo hi M k₂) := by
    intro k₁ k₂ hk₁ hk₂ hne
    rw [Set.disjoint_left]
    intro y h1 h2
    have hord : ∀ u v, u < v → v ≤ M → y ∈ symCellNeg lo hi M u → y ∈ symCellNeg lo hi M v → False := by
      intro u v huv hvM hu hv
      unfold symCellNeg at hu hv
      rw [ite_eq_right_iff.2 fun h => by omega] at hu
      have hv_le : y ≤ -(lo + (v : ℝ) * h) := by split_ifs at hv <;> exact hv.2
      have huv' : (u : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast huv
      nlinarith [hu.1, hh_pos]
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · exact hord k₁ k₂ hlt' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk₂)) h1 h2
    · exact hord k₂ k₁ hgt' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk₁)) h2 h1
  have hpn_disj : ∀ k₁ k₂, k₁ ∈ Finset.range (M + 1) → k₂ ∈ Finset.range (M + 1) →
      Disjoint (symCellPos lo hi M k₁) (symCellNeg lo hi M k₂) := by
    intro k₁ k₂ _ _
    rw [Set.disjoint_left]
    intro y h1 h2
    unfold symCellPos at h1; unfold symCellNeg at h2
    have h1_ge : lo + (k₁ : ℝ) * h ≤ y := by split_ifs at h1 <;> exact h1.1
    have h2_le : y ≤ -(lo + (k₂ : ℝ) * h) := by split_ifs at h2 <;> exact h2.2
    nlinarith [Nat.cast_nonneg (α := ℝ) k₁, Nat.cast_nonneg (α := ℝ) k₂, hh_pos, hlo]
  have hcell_vol_pos : ∀ k ∈ Finset.range (M + 1),
      (volume (symCellPos lo hi M k)).toReal = h ∧ symCellPos lo hi M k ⊆ symE lo hi := by
    intro k hk
    have hk_le : k ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    unfold symCellPos
    split_ifs with hkM
    · subst hkM
      have h1 : hi - (lo + (k : ℝ) * h) = h := by linarith [hgrid_end]
      refine ⟨by rw [Real.volume_Icc, h1, ENNReal.toReal_ofReal hh_pos.le], ?_⟩
      rw [symE_eq_union hlo]
      exact (Icc_subset_Icc (by nlinarith [Nat.cast_nonneg (α := ℝ) k, hh_pos]) le_rfl).trans subset_union_right
    · have h1 : lo + ((k : ℝ) + 1) * h - (lo + (k : ℝ) * h) = h := by ring
      refine ⟨by rw [Real.volume_Ico, h1, ENNReal.toReal_ofReal hh_pos.le], ?_⟩
      have hk1 : ((k : ℝ) + 1) ≤ (M : ℝ) + 1 := by exact_mod_cast (show k + 1 ≤ M + 1 by omega)
      rw [symE_eq_union hlo]
      exact (Ico_subset_Icc_self.trans (Icc_subset_Icc (by nlinarith [Nat.cast_nonneg (α := ℝ) k, hh_pos])
        (by nlinarith [hgrid_end, hh_pos]))).trans subset_union_right
  have hcell_vol_neg : ∀ k ∈ Finset.range (M + 1),
      (volume (symCellNeg lo hi M k)).toReal = h ∧ symCellNeg lo hi M k ⊆ symE lo hi := by
    intro k hk
    have hk_le : k ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    unfold symCellNeg
    split_ifs with hkM
    · subst hkM
      have h1 : -(lo + (k : ℝ) * h) - -hi = h := by linarith [hgrid_end]
      refine ⟨by rw [Real.volume_Icc, h1, ENNReal.toReal_ofReal hh_pos.le], ?_⟩
      rw [symE_eq_union hlo]
      exact (Icc_subset_Icc le_rfl (by nlinarith [Nat.cast_nonneg (α := ℝ) k, hh_pos])).trans subset_union_left
    · have h1 : -(lo + (k : ℝ) * h) - -(lo + ((k : ℝ) + 1) * h) = h := by ring
      refine ⟨by rw [Real.volume_Ioc, h1, ENNReal.toReal_ofReal hh_pos.le], ?_⟩
      have hk1 : ((k : ℝ) + 1) ≤ (M : ℝ) + 1 := by exact_mod_cast (show k + 1 ≤ M + 1 by omega)
      rw [symE_eq_union hlo]
      exact (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by nlinarith [hgrid_end, hh_pos])
        (by nlinarith [Nat.cast_nonneg (α := ℝ) k, hh_pos]))).trans subset_union_left
  -- Compute `‖cellAvg hlo M w‖ ^ 2` directly by integrating the squared pointwise sum.
  set cp : ℕ → ℝ := fun k => h⁻¹ * ∫ t in (lo + (k : ℝ) * h)..(lo + ((k : ℝ) + 1) * h), (w : ℝ → ℝ) t
  set cn : ℕ → ℝ := fun k => h⁻¹ * ∫ t in (-(lo + ((k : ℝ) + 1) * h))..(-(lo + (k : ℝ) * h)), (w : ℝ → ℝ) t
  have hsq_avg : ‖cellAvg hlo M w‖ ^ 2 =
      (∑ k ∈ Finset.range (M + 1), cp k ^ 2 * h) + (∑ k ∈ Finset.range (M + 1), cn k ^ 2 * h) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hpt_sq : ∀ᵐ y ∂(volume.restrict (symE lo hi)),
        ⟪((cellAvg hlo M w : L2E lo hi) : ℝ → ℝ) y, ((cellAvg hlo M w : L2E lo hi) : ℝ → ℝ) y⟫ =
          (∑ k ∈ Finset.range (M + 1), (symCellPos lo hi M k).indicator (fun _ => cp k ^ 2) y) +
          (∑ k ∈ Finset.range (M + 1), (symCellNeg lo hi M k).indicator (fun _ => cn k ^ 2) y) := by
      filter_upwards [cellAvg_coeFn_ae hlo M w] with y hy
      simp only [RCLike.inner_apply, conj_trivial, hy]
      by_cases hp : ∃ k ∈ Finset.range (M + 1), y ∈ symCellPos lo hi M k
      · obtain ⟨k, hk, hyk⟩ := hp
        have hsum1 : (∑ j ∈ Finset.range (M + 1), cp j * (symCellPos lo hi M j).indicator (fun _ => (1 : ℝ)) y) = cp k := by
          rw [Finset.sum_eq_single k]
          · simp [hyk]
          · intro j hj hjk; rw [Set.indicator_of_notMem (Set.disjoint_left.1 (hpos_disj k j hk hj hjk.symm) hyk), mul_zero]
          · intro h; exact (h hk).elim
        have hsum2 : (∑ j ∈ Finset.range (M + 1), cn j * (symCellNeg lo hi M j).indicator (fun _ => (1 : ℝ)) y) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [Set.indicator_of_notMem (Set.disjoint_left.1 (hpn_disj k j hk hj) hyk), mul_zero]
        have hsum3 : (∑ j ∈ Finset.range (M + 1), (symCellPos lo hi M j).indicator (fun _ => cp j ^ 2) y) = cp k ^ 2 := by
          rw [Finset.sum_eq_single k]
          · simp [hyk]
          · intro j hj hjk; rw [Set.indicator_of_notMem (Set.disjoint_left.1 (hpos_disj k j hk hj hjk.symm) hyk)]
          · intro h; exact (h hk).elim
        have hsum4 : (∑ j ∈ Finset.range (M + 1), (symCellNeg lo hi M j).indicator (fun _ => cn j ^ 2) y) = 0 :=
          Finset.sum_eq_zero fun j hj =>
            Set.indicator_of_notMem (Set.disjoint_left.1 (hpn_disj k j hk hj) hyk) _
        rw [hsum1, hsum2, hsum3, hsum4]; ring
      · by_cases hn : ∃ k ∈ Finset.range (M + 1), y ∈ symCellNeg lo hi M k
        · obtain ⟨k, hk, hyk⟩ := hn
          have hsum1 : (∑ j ∈ Finset.range (M + 1), cp j * (symCellPos lo hi M j).indicator (fun _ => (1 : ℝ)) y) = 0 :=
            Finset.sum_eq_zero fun j hj => by
              rw [Set.indicator_of_notMem (fun h => hp ⟨j, hj, h⟩), mul_zero]
          have hsum2 : (∑ j ∈ Finset.range (M + 1), cn j * (symCellNeg lo hi M j).indicator (fun _ => (1 : ℝ)) y) = cn k := by
            rw [Finset.sum_eq_single k]
            · simp [hyk]
            · intro j hj hjk; rw [Set.indicator_of_notMem (Set.disjoint_left.1 (hneg_disj k j hk hj hjk.symm) hyk), mul_zero]
            · intro h; exact (h hk).elim
          have hsum3 : (∑ j ∈ Finset.range (M + 1), (symCellPos lo hi M j).indicator (fun _ => cp j ^ 2) y) = 0 :=
            Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (fun h => hp ⟨j, hj, h⟩) _
          have hsum4 : (∑ j ∈ Finset.range (M + 1), (symCellNeg lo hi M j).indicator (fun _ => cn j ^ 2) y) = cn k ^ 2 := by
            rw [Finset.sum_eq_single k]
            · simp [hyk]
            · intro j hj hjk; rw [Set.indicator_of_notMem (Set.disjoint_left.1 (hneg_disj k j hk hj hjk.symm) hyk)]
            · intro h; exact (h hk).elim
          rw [hsum1, hsum2, hsum3, hsum4]; ring
        · have h1 : (∑ j ∈ Finset.range (M + 1), cp j * (symCellPos lo hi M j).indicator (fun _ => (1 : ℝ)) y) = 0 :=
            Finset.sum_eq_zero fun j hj => by rw [Set.indicator_of_notMem (fun h => hp ⟨j, hj, h⟩), mul_zero]
          have h2 : (∑ j ∈ Finset.range (M + 1), cn j * (symCellNeg lo hi M j).indicator (fun _ => (1 : ℝ)) y) = 0 :=
            Finset.sum_eq_zero fun j hj => by rw [Set.indicator_of_notMem (fun h => hn ⟨j, hj, h⟩), mul_zero]
          have h3 : (∑ j ∈ Finset.range (M + 1), (symCellPos lo hi M j).indicator (fun _ => cp j ^ 2) y) = 0 :=
            Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (fun h => hp ⟨j, hj, h⟩) _
          have h4 : (∑ j ∈ Finset.range (M + 1), (symCellNeg lo hi M j).indicator (fun _ => cn j ^ 2) y) = 0 :=
            Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (fun h => hn ⟨j, hj, h⟩) _
          rw [h1, h2, h3, h4]; ring
    rw [integral_congr_ae hpt_sq]
    have hint_p : ∀ k ∈ Finset.range (M + 1),
        Integrable (fun y => (symCellPos lo hi M k).indicator (fun _ => cp k ^ 2) y)
          (volume.restrict (symE lo hi)) := fun k _ =>
      (integrable_const _).indicator (measurableSet_symCellPos lo hi M k)
    have hint_n : ∀ k ∈ Finset.range (M + 1),
        Integrable (fun y => (symCellNeg lo hi M k).indicator (fun _ => cn k ^ 2) y)
          (volume.restrict (symE lo hi)) := fun k _ =>
      (integrable_const _).indicator (measurableSet_symCellNeg lo hi M k)
    have hint_sum_eq : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℝ),
        (∀ k ∈ s, Integrable (f k) (volume.restrict (symE lo hi))) →
        Integrable (fun y => ∑ k ∈ s, f k y) (volume.restrict (symE lo hi)) ∧
        (∫ y in symE lo hi, ∑ k ∈ s, f k y) = ∑ k ∈ s, ∫ y in symE lo hi, f k y := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert k s hk ih =>
        have hrew : (fun y => ∑ j ∈ insert k s, f j y) = fun y => f k y + ∑ j ∈ s, f j y :=
          funext fun y => Finset.sum_insert hk
        have hih := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
        have hfk := hf k (Finset.mem_insert_self k s)
        rw [hrew]
        exact ⟨hfk.add hih.1, by rw [integral_add hfk hih.1, hih.2, Finset.sum_insert hk]⟩
    rw [integral_add (hint_sum_eq _ _ hint_p).1 (hint_sum_eq _ _ hint_n).1,
      (hint_sum_eq _ _ hint_p).2, (hint_sum_eq _ _ hint_n).2]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [setIntegral_indicator (measurableSet_symCellPos lo hi M k),
        Set.inter_eq_right.2 (hcell_vol_pos k hk).2, setIntegral_const, smul_eq_mul, Measure.real,
        (hcell_vol_pos k hk).1, mul_comm]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [setIntegral_indicator (measurableSet_symCellNeg lo hi M k),
        Set.inter_eq_right.2 (hcell_vol_neg k hk).2, setIntegral_const, smul_eq_mul, Measure.real,
        (hcell_vol_neg k hk).1, mul_comm]
  -- Bound the two sums by `∫_{lo}^{hi} w² + ∫_{-hi}^{-lo} w² = ‖w‖²`.
  have hw2_int : IntegrableOn (fun t => (w : ℝ → ℝ) t ^ 2) (symE lo hi) volume := (Lp.memLp w).integrable_sq
  have hsum_pos_eq : (∑ k ∈ Finset.range (M + 1), ∫ t in (lo + (k : ℝ) * h)..(lo + ((k : ℝ) + 1) * h), (w : ℝ → ℝ) t ^ 2) =
      ∫ t in lo..hi, (w : ℝ → ℝ) t ^ 2 := by
    have hsplit : ∀ m : ℕ, m ≤ M + 1 →
        (∑ k ∈ Finset.range m, ∫ t in (lo + (k : ℝ) * h)..(lo + ((k : ℝ) + 1) * h), (w : ℝ → ℝ) t ^ 2) =
          ∫ t in lo..(lo + (m : ℝ) * h), (w : ℝ → ℝ) t ^ 2 := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ih (by omega)]
        have hm1 : ((m : ℝ) + 1) ≤ (M : ℝ) + 1 := by exact_mod_cast hm
        have hsub1 : uIoc lo (lo + (m : ℝ) * h) ⊆ symE lo hi := by
          rw [uIoc_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) m, hh_pos]), symE_eq_union hlo]
          exact (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by nlinarith [hgrid_end, hh_pos]))).trans subset_union_right
        have hsub2 : uIoc (lo + (m : ℝ) * h) (lo + ((m : ℝ) + 1) * h) ⊆ symE lo hi := by
          rw [uIoc_of_le (by linarith), symE_eq_union hlo]
          exact (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by nlinarith [Nat.cast_nonneg (α := ℝ) m, hh_pos])
            (by nlinarith [hgrid_end, hh_pos]))).trans subset_union_right
        simpa [Nat.cast_add, Nat.cast_one] using
          intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_iff.2 (hw2_int.mono_set hsub1))
            (intervalIntegrable_iff.2 (hw2_int.mono_set hsub2))
    simpa [Nat.cast_add, Nat.cast_one, hgrid_end] using hsplit (M + 1) le_rfl
  have hsum_neg_eq : (∑ k ∈ Finset.range (M + 1),
        ∫ t in (-(lo + ((k : ℝ) + 1) * h))..(-(lo + (k : ℝ) * h)), (w : ℝ → ℝ) t ^ 2) =
      ∫ t in (-hi)..(-lo), (w : ℝ → ℝ) t ^ 2 := by
    have hsplit : ∀ m : ℕ, m ≤ M + 1 →
        (∑ k ∈ Finset.range m,
          ∫ t in (-(lo + ((k : ℝ) + 1) * h))..(-(lo + (k : ℝ) * h)), (w : ℝ → ℝ) t ^ 2) =
          ∫ t in (-(lo + (m : ℝ) * h))..(-lo), (w : ℝ → ℝ) t ^ 2 := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ih (by omega), add_comm]
        have hm1 : ((m : ℝ) + 1) ≤ (M : ℝ) + 1 := by exact_mod_cast hm
        have hsub1 : uIoc (-(lo + ((m : ℝ) + 1) * h)) (-(lo + (m : ℝ) * h)) ⊆ symE lo hi := by
          rw [uIoc_of_le (by linarith), symE_eq_union hlo]
          exact (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by nlinarith [hgrid_end, hh_pos])
            (by nlinarith [Nat.cast_nonneg (α := ℝ) m, hh_pos]))).trans subset_union_left
        have hsub2 : uIoc (-(lo + (m : ℝ) * h)) (-lo) ⊆ symE lo hi := by
          rw [uIoc_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) m, hh_pos]), symE_eq_union hlo]
          exact (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by nlinarith [hgrid_end, hh_pos]) le_rfl)).trans subset_union_left
        simpa [Nat.cast_add, Nat.cast_one] using
          intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_iff.2 (hw2_int.mono_set hsub1))
            (intervalIntegrable_iff.2 (hw2_int.mono_set hsub2))
    simpa [Nat.cast_add, Nat.cast_one, hgrid_end] using hsplit (M + 1) le_rfl
  have hnorm_w_sq : ‖w‖ ^ 2 = (∫ t in lo..hi, (w : ℝ → ℝ) t ^ 2) + ∫ t in (-hi)..(-lo), (w : ℝ → ℝ) t ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    set fw : ℝ → ℝ := (w : ℝ → ℝ)
    have hfw_int : IntegrableOn (fun y => fw y ^ 2) (symE lo hi) volume := hw2_int
    have hrew : (∫ y in symE lo hi, ⟪fw y, fw y⟫) = ∫ y in symE lo hi, fw y ^ 2 :=
      setIntegral_congr_fun (measurableSet_symE hlo) fun y _ => by simp [sq]
    rw [hrew, symE_eq_union hlo,
      setIntegral_union (Set.disjoint_left.2 fun y h1 h2 => by linarith [h1.2, h2.1, hlo])
        measurableSet_Icc
        (hfw_int.mono_set (by rw [symE_eq_union hlo]; exact subset_union_left))
        (hfw_int.mono_set (by rw [symE_eq_union hlo]; exact subset_union_right)),
      add_comm, intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le (by linarith : -hi ≤ -lo),
      Measure.restrict_congr_set Ioc_ae_eq_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hsq_le : ‖cellAvg hlo M w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [hsq_avg, hnorm_w_sq, ← hsum_pos_eq, ← hsum_neg_eq]
    refine add_le_add (Finset.sum_le_sum fun k hk => ?_) (Finset.sum_le_sum fun k hk => ?_)
    · have hk1 : ((k : ℝ) + 1) ≤ (M : ℝ) + 1 := by exact_mod_cast (Finset.mem_range.1 hk)
      refine hcs_cell _ _ (by ring) ?_
      rw [symE_eq_union hlo]
      exact (Icc_subset_Icc (by nlinarith [Nat.cast_nonneg (α := ℝ) k, hh_pos])
        (by nlinarith [hgrid_end, hh_pos])).trans subset_union_right
    · have hk1 : ((k : ℝ) + 1) ≤ (M : ℝ) + 1 := by exact_mod_cast (Finset.mem_range.1 hk)
      refine hcs_cell _ _ (by ring) ?_
      rw [symE_eq_union hlo]
      exact (Icc_subset_Icc (by nlinarith [hgrid_end, hh_pos])
        (by nlinarith [Nat.cast_nonneg (α := ℝ) k, hh_pos])).trans subset_union_left
  nlinarith [norm_nonneg (cellAvg hlo M w), norm_nonneg w]

/-- Strong `L²` convergence `cellAvg hlo M w → w` as `M → ∞` for EVERY `w : L2E lo hi`. -/
theorem tendsto_cellAvg_L2E {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (w : L2E lo hi) :
    Tendsto (fun M => cellAvg hlo M w) atTop (𝓝 w) := by
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
  -- Step 1: Convergence for any continuous `g : ℝ → ℝ` with `MemLp g 2 (volume.restrict (symE lo hi))`.
  have hcont_conv : ∀ (g : ℝ → ℝ) (hg_cont : Continuous g)
      (hg_lp : MemLp g 2 (volume.restrict (symE lo hi))),
      Tendsto (fun M => cellAvg hlo M (hg_lp.toLp g)) atTop (𝓝 (hg_lp.toLp g)) := by
    intro g hg_cont hg_lp
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hvolE : (volume (symE lo hi)).toReal ≤ 2 * (hi - lo) := by
      rw [symE_eq_union hlo]
      have h1 : volume (Icc (-hi) (-lo) ∪ Icc lo hi) ≤ volume (Icc (-hi) (-lo)) + volume (Icc lo hi) :=
        measure_union_le _ _
      have h2 : volume (Icc (-hi) (-lo)) = ENNReal.ofReal (hi - lo) := by rw [Real.volume_Icc]; congr 1; ring
      have h3 : volume (Icc lo hi) = ENNReal.ofReal (hi - lo) := Real.volume_Icc
      rw [h2, h3, ← ENNReal.ofReal_add (sub_pos.2 hlt).le (sub_pos.2 hlt).le] at h1
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rw [ENNReal.toReal_ofReal (by linarith)] at hto
      linarith
    have huc := (isCompact_symE (hi := hi) hlo).uniformContinuousOn_of_continuous hg_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    set Cvol : ℝ := √(2 * (hi - lo)) + 1
    have hCvol_pos : 0 < Cvol := by positivity
    obtain ⟨δ, hδ, hδ_uc⟩ := huc (ε / Cvol) (by positivity)
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((hi - lo) / δ)
    refine ⟨M₀, fun M hM => ?_⟩
    set h := (hi - lo) / ((M : ℝ) + 1)
    have hh_pos : 0 < h := div_pos (sub_pos.2 hlt) (by positivity)
    have hh_lt : h < δ := by
      have hM_gt : (hi - lo) / δ < (M : ℝ) + 1 :=
        lt_of_lt_of_le hM₀ (by exact_mod_cast (show M₀ ≤ M + 1 by omega))
      dsimp [h]
      rw [div_lt_iff₀ (by positivity)]
      linarith [(div_lt_iff₀ hδ).1 hM_gt]
    have hgrid_end : lo + ((M : ℝ) + 1) * h = hi := by
      dsimp [h]; field_simp [show ((M : ℝ) + 1) ≠ 0 by positivity]; ring
    -- On every cell, `|cellAvg - g| ≤ ε / Cvol` pointwise a.e. on `symE lo hi`.
    have hpt_bd : ∀ᵐ y ∂(volume.restrict (symE lo hi)),
        |((cellAvg hlo M (hg_lp.toLp g) - hg_lp.toLp g : L2E lo hi) : ℝ → ℝ) y| ≤ ε / Cvol := by
      filter_upwards [ae_restrict_mem (measurableSet_symE hlo),
        Lp.coeFn_sub (cellAvg hlo M (hg_lp.toLp g)) (hg_lp.toLp g),
        cellAvg_coeFn_ae hlo M (hg_lp.toLp g), hg_lp.coeFn_toLp] with y hy hsub havg hgl
      rw [hsub, Pi.sub_apply, havg, hgl]
      have hsub_int : ∀ (a₁ b₁ : ℝ), a₁ < b₁ → b₁ - a₁ = h → Icc a₁ b₁ ⊆ symE lo hi → y ∈ Icc a₁ b₁ →
          |h⁻¹ * (∫ t in a₁..b₁, ((hg_lp.toLp g : L2E lo hi) : ℝ → ℝ) t) - g y| ≤ ε / Cvol := by
        intro a₁ b₁ hab hlen hsubE hyab
        have hae : ∀ᵐ t ∂volume, t ∈ uIoc a₁ b₁ → ((hg_lp.toLp g : L2E lo hi) : ℝ → ℝ) t = g t :=
          (ae_restrict_iff' measurableSet_uIoc).1
            (ae_restrict_of_ae_restrict_of_subset
              (by rw [uIoc_of_le hab.le]; exact Ioc_subset_Icc_self.trans hsubE) hg_lp.coeFn_toLp)
        rw [intervalIntegral.integral_congr_ae hae]
        have hgy_eq : g y = h⁻¹ * ∫ _t in a₁..b₁, g y := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hlen]; field_simp [hh_pos.ne']
        conv_lhs => rw [hgy_eq]
        rw [← mul_sub, ← intervalIntegral.integral_sub (hg_cont.intervalIntegrable _ _) intervalIntegrable_const,
          abs_mul, abs_of_pos (inv_pos.2 hh_pos)]
        have hni := intervalIntegral.norm_integral_le_of_norm_le_const (a := a₁) (b := b₁) (C := ε / Cvol)
          (f := fun t => g t - g y) fun t ht => by
            rw [uIoc_of_le hab.le] at ht
            have ht_mem : t ∈ symE lo hi := hsubE ⟨ht.1.le, ht.2⟩
            have hdt : dist t y < δ := by
              rw [Real.dist_eq]
              have habs : |t - y| ≤ h := by
                rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hyab.1, hyab.2, hlen]
              exact lt_of_le_of_lt habs hh_lt
            simpa [Real.dist_eq, Real.norm_eq_abs] using (hδ_uc t ht_mem y hy hdt).le
        rw [Real.norm_eq_abs, hlen, abs_of_pos hh_pos] at hni
        calc h⁻¹ * |∫ t in a₁..b₁, (g t - g y)|
            ≤ h⁻¹ * (ε / Cvol * h) := mul_le_mul_of_nonneg_left hni (inv_nonneg.2 hh_pos.le)
          _ = ε / Cvol := by field_simp [hh_pos.ne']
      -- Locate `y ∈ symE lo hi` in its unique cell (either `symCellPos` or `symCellNeg`).
      rw [symE_eq_union hlo] at hy
      rcases hy with hy_neg | hy_pos
      · -- `y ∈ Icc (-hi) (-lo)`: let `k = min M ⌊(-y - lo) / h⌋.toNat`
        let k : ℕ := min M ⌊(-y - lo) / h⌋.toNat
        have hk_le : k ≤ M := min_le_left _ _
        have hk_mem : k ∈ Finset.range (M + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hk_le)
        have hq_nn : 0 ≤ (-y - lo) / h := div_nonneg (by linarith [hy_neg.2]) hh_pos.le
        have hfl_coe : ((⌊(-y - lo) / h⌋.toNat : ℕ) : ℝ) = (⌊(-y - lo) / h⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.2 hq_nn)
        have hy_in : y ∈ symCellNeg lo hi M k := by
          unfold symCellNeg
          by_cases hkM : k = M
          · simp only [hkM, ↓reduceIte, mem_Icc]
            refine ⟨hy_neg.1, ?_⟩
            have hle_fl : (M : ℝ) ≤ (⌊(-y - lo) / h⌋ : ℝ) := by
              rw [← hfl_coe]; exact_mod_cast (min_eq_left_iff.1 hkM)
            have h1 := (le_div_iff₀ hh_pos).1 (hle_fl.trans (Int.floor_le _))
            linarith
          · simp only [hkM, ↓reduceIte, mem_Ioc]
            have hlt_M : ⌊(-y - lo) / h⌋.toNat < M := by
              by_contra hge; exact hkM (min_eq_left (not_lt.1 hge))
            have hk_eq : (k : ℝ) = (⌊(-y - lo) / h⌋ : ℝ) := by
              rw [show k = ⌊(-y - lo) / h⌋.toNat from min_eq_right hlt_M.le, hfl_coe]
            rw [hk_eq]
            have h1 := (le_div_iff₀ hh_pos).1 (Int.floor_le ((-y - lo) / h))
            have h2 := (div_lt_iff₀ hh_pos).1 (Int.lt_floor_add_one ((-y - lo) / h))
            exact ⟨by linarith, by linarith⟩
        have hpos0 : (∑ j ∈ Finset.range (M + 1),
            (h⁻¹ * ∫ t in (lo + (j : ℝ) * h)..(lo + ((j : ℝ) + 1) * h), ((hg_lp.toLp g : L2E lo hi) : ℝ → ℝ) t) *
              (symCellPos lo hi M j).indicator (fun _ => (1 : ℝ)) y) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            have hnot : y ∉ symCellPos lo hi M j := by
              unfold symCellPos; intro hmem
              have : lo + (j : ℝ) * h ≤ y := by split_ifs at hmem <;> exact hmem.1
              nlinarith [hy_neg.2, Nat.cast_nonneg (α := ℝ) j, hh_pos, hlo]
            rw [Set.indicator_of_notMem hnot, mul_zero]
        have hneg_val : (∑ j ∈ Finset.range (M + 1),
            (h⁻¹ * ∫ t in (-(lo + ((j : ℝ) + 1) * h))..(-(lo + (j : ℝ) * h)), ((hg_lp.toLp g : L2E lo hi) : ℝ → ℝ) t) *
              (symCellNeg lo hi M j).indicator (fun _ => (1 : ℝ)) y) =
            h⁻¹ * ∫ t in (-(lo + ((k : ℝ) + 1) * h))..(-(lo + (k : ℝ) * h)), ((hg_lp.toLp g : L2E lo hi) : ℝ → ℝ) t := by
          rw [Finset.sum_eq_single k]
          · simp [hy_in]
          · intro j hj hjk
            have hnot : y ∉ symCellNeg lo hi M j := by
              intro hmem
              have hj_le : j ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
              have hord : ∀ u v, u < v → v ≤ M → y ∈ symCellNeg lo hi M u → y ∈ symCellNeg lo hi M v → False := by
                intro u v huv _ hu hv
                unfold symCellNeg at hu hv
                rw [ite_eq_right_iff.2 fun h => by omega] at hu
                have hv_le : y ≤ -(lo + (v : ℝ) * h) := by split_ifs at hv <;> exact hv.2
                have huv' : (u : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast huv
                nlinarith [hu.1, hh_pos]
              rcases lt_or_gt_of_ne hjk with hlt' | hgt'
              · exact hord j k hlt' hk_le hmem hy_in
              · exact hord k j hgt' hj_le hy_in hmem
            rw [Set.indicator_of_notMem hnot, mul_zero]
          · intro h; exact (h hk_mem).elim
        rw [hpos0, zero_add, hneg_val]
        have hk1 : ((k : ℝ) + 1) ≤ (M : ℝ) + 1 := by exact_mod_cast (show k + 1 ≤ M + 1 by omega)
        have hcell_sub : Icc (-(lo + ((k : ℝ) + 1) * h)) (-(lo + (k : ℝ) * h)) ⊆ symE lo hi := by
          rw [symE_eq_union hlo]
          exact (Icc_subset_Icc (by nlinarith [hgrid_end, hh_pos])
            (by nlinarith [Nat.cast_nonneg (α := ℝ) k, hh_pos])).trans subset_union_left
        have hy_cell : y ∈ Icc (-(lo + ((k : ℝ) + 1) * h)) (-(lo + (k : ℝ) * h)) := by
          unfold symCellNeg at hy_in
          split_ifs at hy_in with hkM
          · rw [hkM]; exact ⟨by linarith [hy_in.1, hgrid_end], by rw [hkM] at hy_in; exact hy_in.2⟩
          · exact ⟨hy_in.1.le, hy_in.2⟩
        exact hsub_int _ _ (by linarith) (by ring) hcell_sub hy_cell
      · -- `y ∈ Icc lo hi`: let `k = min M ⌊(y - lo) / h⌋.toNat`
        let k : ℕ := min M ⌊(y - lo) / h⌋.toNat
        have hk_le : k ≤ M := min_le_left _ _
        have hk_mem : k ∈ Finset.range (M + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hk_le)
        have hq_nn : 0 ≤ (y - lo) / h := div_nonneg (sub_nonneg.2 hy_pos.1) hh_pos.le
        have hfl_coe : ((⌊(y - lo) / h⌋.toNat : ℕ) : ℝ) = (⌊(y - lo) / h⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.2 hq_nn)
        have hy_in : y ∈ symCellPos lo hi M k := by
          unfold symCellPos
          by_cases hkM : k = M
          · simp only [hkM, ↓reduceIte, mem_Icc]
            refine ⟨?_, hy_pos.2⟩
            have hle_fl : (M : ℝ) ≤ (⌊(y - lo) / h⌋ : ℝ) := by
              rw [← hfl_coe]; exact_mod_cast (min_eq_left_iff.1 hkM)
            have h1 := (le_div_iff₀ hh_pos).1 (hle_fl.trans (Int.floor_le _))
            linarith
          · simp only [hkM, ↓reduceIte, mem_Ico]
            have hlt_M : ⌊(y - lo) / h⌋.toNat < M := by
              by_contra hge; exact hkM (min_eq_left (not_lt.1 hge))
            have hk_eq : (k : ℝ) = (⌊(y - lo) / h⌋ : ℝ) := by
              rw [show k = ⌊(y - lo) / h⌋.toNat from min_eq_right hlt_M.le, hfl_coe]
            rw [hk_eq]
            have h1 := (le_div_iff₀ hh_pos).1 (Int.floor_le ((y - lo) / h))
            have h2 := (div_lt_iff₀ hh_pos).1 (Int.lt_floor_add_one ((y - lo) / h))
            exact ⟨by linarith, by linarith⟩
        have hneg0 : (∑ j ∈ Finset.range (M + 1),
            (h⁻¹ * ∫ t in (-(lo + ((j : ℝ) + 1) * h))..(-(lo + (j : ℝ) * h)), ((hg_lp.toLp g : L2E lo hi) : ℝ → ℝ) t) *
              (symCellNeg lo hi M j).indicator (fun _ => (1 : ℝ)) y) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            have hnot : y ∉ symCellNeg lo hi M j := by
              unfold symCellNeg; intro hmem
              have : y ≤ -(lo + (j : ℝ) * h) := by split_ifs at hmem <;> exact hmem.2
              nlinarith [hy_pos.1, Nat.cast_nonneg (α := ℝ) j, hh_pos, hlo]
            rw [Set.indicator_of_notMem hnot, mul_zero]
        have hpos_val : (∑ j ∈ Finset.range (M + 1),
            (h⁻¹ * ∫ t in (lo + (j : ℝ) * h)..(lo + ((j : ℝ) + 1) * h), ((hg_lp.toLp g : L2E lo hi) : ℝ → ℝ) t) *
              (symCellPos lo hi M j).indicator (fun _ => (1 : ℝ)) y) =
            h⁻¹ * ∫ t in (lo + (k : ℝ) * h)..(lo + ((k : ℝ) + 1) * h), ((hg_lp.toLp g : L2E lo hi) : ℝ → ℝ) t := by
          rw [Finset.sum_eq_single k]
          · simp [hy_in]
          · intro j hj hjk
            have hnot : y ∉ symCellPos lo hi M j := by
              intro hmem
              have hj_le : j ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
              have hord : ∀ u v, u < v → v ≤ M → y ∈ symCellPos lo hi M u → y ∈ symCellPos lo hi M v → False := by
                intro u v huv _ hu hv
                unfold symCellPos at hu hv
                rw [ite_eq_right_iff.2 fun h => by omega] at hu
                have hv_ge : lo + (v : ℝ) * h ≤ y := by split_ifs at hv <;> exact hv.1
                have huv' : (u : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast huv
                nlinarith [hu.2, hh_pos]
              rcases lt_or_gt_of_ne hjk with hlt' | hgt'
              · exact hord j k hlt' hk_le hmem hy_in
              · exact hord k j hgt' hj_le hy_in hmem
            rw [Set.indicator_of_notMem hnot, mul_zero]
          · intro h; exact (h hk_mem).elim
        rw [hneg0, add_zero, hpos_val]
        have hk1 : ((k : ℝ) + 1) ≤ (M : ℝ) + 1 := by exact_mod_cast (show k + 1 ≤ M + 1 by omega)
        have hcell_sub : Icc (lo + (k : ℝ) * h) (lo + ((k : ℝ) + 1) * h) ⊆ symE lo hi := by
          rw [symE_eq_union hlo]
          exact (Icc_subset_Icc (by nlinarith [Nat.cast_nonneg (α := ℝ) k, hh_pos])
            (by nlinarith [hgrid_end, hh_pos])).trans subset_union_right
        have hy_cell : y ∈ Icc (lo + (k : ℝ) * h) (lo + ((k : ℝ) + 1) * h) := by
          unfold symCellPos at hy_in
          split_ifs at hy_in with hkM
          · rw [hkM]; exact ⟨by rw [hkM] at hy_in; exact hy_in.1, by linarith [hy_in.2, hgrid_end]⟩
          · exact ⟨hy_in.1, hy_in.2.le⟩
        exact hsub_int _ _ (by linarith) (by ring) hcell_sub hy_cell
    -- Integrate the pointwise bound over `symE lo hi`.
    rw [dist_eq_norm]
    have hsq : ‖cellAvg hlo M (hg_lp.toLp g) - hg_lp.toLp g‖ ^ 2 ≤ (2 * (hi - lo)) * (ε / Cvol) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      calc ∫ y in symE lo hi, ⟪((cellAvg hlo M (hg_lp.toLp g) - hg_lp.toLp g : L2E lo hi) : ℝ → ℝ) y,
              ((cellAvg hlo M (hg_lp.toLp g) - hg_lp.toLp g : L2E lo hi) : ℝ → ℝ) y⟫
          ≤ ∫ _ in symE lo hi, (ε / Cvol) ^ 2 := by
            refine integral_mono_ae ((Lp.memLp (cellAvg hlo M (hg_lp.toLp g) - hg_lp.toLp g)).integrable_sq.congr (by
              filter_upwards with y; simp [sq])) (integrable_const _) ?_
            filter_upwards [hpt_bd] with y hy
            simp only [RCLike.inner_apply, conj_trivial]
            have h1 := pow_le_pow_left₀ (abs_nonneg _) hy 2
            rwa [sq_abs, sq] at h1
        _ = (volume (symE lo hi)).toReal * (ε / Cvol) ^ 2 := by rw [setIntegral_const, smul_eq_mul, Measure.real]
        _ ≤ (2 * (hi - lo)) * (ε / Cvol) ^ 2 := mul_le_mul_of_nonneg_right hvolE (sq_nonneg _)
    have hnorm_le : ‖cellAvg hlo M (hg_lp.toLp g) - hg_lp.toLp g‖ ≤ √(2 * (hi - lo)) * (ε / Cvol) := by
      have hrhs_nn : 0 ≤ √(2 * (hi - lo)) * (ε / Cvol) := by positivity
      have hsq' : ‖cellAvg hlo M (hg_lp.toLp g) - hg_lp.toLp g‖ ^ 2 ≤ (√(2 * (hi - lo)) * (ε / Cvol)) ^ 2 := by
        rw [mul_pow, sq_sqrt (by linarith)]; exact hsq
      nlinarith [norm_nonneg (cellAvg hlo M (hg_lp.toLp g) - hg_lp.toLp g)]
    calc ‖cellAvg hlo M (hg_lp.toLp g) - hg_lp.toLp g‖
        ≤ √(2 * (hi - lo)) * (ε / Cvol) := hnorm_le
      _ < Cvol * (ε / Cvol) := mul_lt_mul_of_pos_right (by dsimp [Cvol]; linarith) (by positivity)
      _ = ε := by field_simp [hCvol_pos.ne']
  -- Step 2: Density of continuous functions in `L2E lo hi` + `‖cellAvg M‖ ≤ 1`.
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, _, hdist_g, hg_cont, hg_lp⟩ :=
    (Lp.memLp w).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ENNReal) ≠ ⊤)
      (ENNReal.ofReal_pos.2 (show 0 < ε / 3 by positivity)).ne'
  have hwg_norm : ‖w - hg_lp.toLp g‖ ≤ ε / 3 := by
    rw [Lp.norm_def]
    have heq : eLpNorm ((w - hg_lp.toLp g : L2E lo hi) : ℝ → ℝ) 2 (volume.restrict (symE lo hi)) =
        eLpNorm ((w : ℝ → ℝ) - g) 2 (volume.restrict (symE lo hi)) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub w (hg_lp.toLp g), hg_lp.coeFn_toLp] with y h1 h2
      rw [h1, Pi.sub_apply, h2, Pi.sub_apply]
    rw [heq]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist_g
    rwa [ENNReal.toReal_ofReal (by positivity)] at hto
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.1 (hcont_conv g hg_cont hg_lp) (ε / 3) (by positivity)
  refine ⟨M₀, fun M hM => ?_⟩
  rw [dist_eq_norm]
  have htri : cellAvg hlo M w - w =
      cellAvg hlo M (w - hg_lp.toLp g) + (cellAvg hlo M (hg_lp.toLp g) - hg_lp.toLp g) - (w - hg_lp.toLp g) := by
    rw [cellAvg_sub hlo hlt M w (hg_lp.toLp g)]; abel
  rw [htri]
  have h1 := cellAvg_norm_le hlo hlt M (w - hg_lp.toLp g)
  have h2 : ‖cellAvg hlo M (hg_lp.toLp g) - hg_lp.toLp g‖ < ε / 3 := by
    simpa [dist_eq_norm] using hM₀ M hM
  calc ‖cellAvg hlo M (w - hg_lp.toLp g) + (cellAvg hlo M (hg_lp.toLp g) - hg_lp.toLp g) - (w - hg_lp.toLp g)‖
      ≤ ‖cellAvg hlo M (w - hg_lp.toLp g) + (cellAvg hlo M (hg_lp.toLp g) - hg_lp.toLp g)‖ + ‖w - hg_lp.toLp g‖ :=
        norm_sub_le _ _
    _ ≤ ‖cellAvg hlo M (w - hg_lp.toLp g)‖ + ‖cellAvg hlo M (hg_lp.toLp g) - hg_lp.toLp g‖ + ‖w - hg_lp.toLp g‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Exact FTC identity for `H1D.derivRep`: for `r < j` and `a₁, b₁` in the same connected component
of `symE lo hi`, `∫ t in a₁..b₁, H1D.derivRep lo hi j u (r + 1) t = derivRep r b₁ - derivRep r a₁`. -/
lemma H1D.integral_derivRep_succ {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j : ℕ)
    (u : H1D lo hi j) {r : ℕ} (hr : r < j) {a₁ b₁ : ℝ}
    (hcomp : (a₁ ∈ Icc lo hi ∧ b₁ ∈ Icc lo hi) ∨ (a₁ ∈ Icc (-hi) (-lo) ∧ b₁ ∈ Icc (-hi) (-lo))) :
    (∫ t in a₁..b₁, H1D.derivRep lo hi j u (r + 1) t) =
      H1D.derivRep lo hi j u r b₁ - H1D.derivRep lo hi j u r a₁ := by
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
  have hint_E : IntegrableOn (H1D.derivRep lo hi j u (r + 1)) (symE lo hi) volume :=
    (H1D.derivRep_memLp hlo hlt j u (r + 1) (by omega)).integrable one_le_two
  have hstep_eq : ∀ y ∈ symE lo hi,
      H1D.derivRep lo hi j u r y =
        H1D.antiderivStep lo (u.2 ⟨r, hr⟩) (H1D.derivRep lo hi j u (r + 1)) y := fun y _ => by
    unfold H1D.derivRep
    have hk : j - (r + 1) < j := by omega
    have hidx : j - r = (j - (r + 1)) + 1 := by omega
    have hsub : j - (j - (r + 1) + 1) = r := by omega
    rw [hidx, H1D.downRep]
    simp only [hk, ↓reduceDIte, hsub]
  rcases hcomp with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have haE : a₁ ∈ symE lo hi := by rw [symE_eq_union hlo]; exact Or.inr ha
    have hbE : b₁ ∈ symE lo hi := by rw [symE_eq_union hlo]; exact Or.inr hb
    have ha0 : 0 ≤ a₁ := hlo.le.trans ha.1
    have hb0 : 0 ≤ b₁ := hlo.le.trans hb.1
    rw [hstep_eq b₁ hbE, hstep_eq a₁ haE]
    unfold H1D.antiderivStep
    simp only [hb0, ha0, ↓reduceIte, add_sub_add_left_eq_sub]
    have h1 := (intervalIntegrable_of_integrableOn_symE hlo hint_E haE).1 ha0
    have h2 : IntervalIntegrable (H1D.derivRep lo hi j u (r + 1)) volume a₁ b₁ := by
      rw [intervalIntegrable_iff]
      refine hint_E.mono_set ?_
      rw [symE_eq_union hlo]
      exact (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)).trans subset_union_right
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    linarith
  · have haE : a₁ ∈ symE lo hi := by rw [symE_eq_union hlo]; exact Or.inl ha
    have hbE : b₁ ∈ symE lo hi := by rw [symE_eq_union hlo]; exact Or.inl hb
    have ha0 : a₁ < 0 := lt_of_le_of_lt ha.2 (neg_lt_zero.2 hlo)
    have hb0 : b₁ < 0 := lt_of_le_of_lt hb.2 (neg_lt_zero.2 hlo)
    rw [hstep_eq b₁ hbE, hstep_eq a₁ haE]
    unfold H1D.antiderivStep
    simp only [not_le.2 hb0, not_le.2 ha0, ↓reduceIte, add_sub_add_left_eq_sub]
    have h1 := (intervalIntegrable_of_integrableOn_symE hlo hint_E haE).2 ha0
    have h2 : IntervalIntegrable (H1D.derivRep lo hi j u (r + 1)) volume a₁ b₁ := by
      rw [intervalIntegrable_iff]
      refine hint_E.mono_set ?_
      rw [symE_eq_union hlo]
      exact (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)).trans subset_union_left
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    linarith

/-- **Carathéodory measurability into `H1D lo hi j`** (`1 ≤ j`):
if `u : ℝ → H1D lo hi j` has `s ↦ H1D.derivRep lo hi j (u s) 0 y` `AEStronglyMeasurable` on
`volume.restrict I` for every `y ∈ symE lo hi`, then `u : ℝ → H1D lo hi j` is
`AEStronglyMeasurable (volume.restrict I)`. -/
theorem aestronglyMeasurable_H1D_of_pointwise {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {j : ℕ} (hj : 1 ≤ j) {I : Set ℝ} (_hI : MeasurableSet I) {u : ℝ → H1D lo hi j}
    (hpt0 : ∀ y ∈ symE lo hi,
      AEStronglyMeasurable (fun s => H1D.derivRep lo hi j (u s) 0 y) (volume.restrict I)) :
    AEStronglyMeasurable u (volume.restrict I) := by
  -- Step 1: By induction on `r < j`, `s ↦ H1D.derivRep lo hi j (u s) r y` is `AEStronglyMeasurable`
  -- for every `y ∈ symE lo hi`.
  have hpt : ∀ r : ℕ, r < j → ∀ y ∈ symE lo hi,
      AEStronglyMeasurable (fun s => H1D.derivRep lo hi j (u s) r y) (volume.restrict I) := by
    intro r
    induction r with
    | zero => intro _ y hy; exact hpt0 y hy
    | succ r ih =>
      intro hr1 y hy
      have hr : r < j := by omega
      have hih := ih hr
      -- Choose a sequence `y_n ∈ symE lo hi` in the same component approaching `y` with `y_n ≠ y`.
      have hcomp_ex : ∃ (seq : ℕ → ℝ),
          (∀ n, seq n ∈ symE lo hi ∧ seq n ≠ y ∧
            ((y ∈ Icc lo hi ∧ seq n ∈ Icc lo hi) ∨ (y ∈ Icc (-hi) (-lo) ∧ seq n ∈ Icc (-hi) (-lo)))) ∧
          Tendsto seq atTop (𝓝 y) := by
        rw [symE_eq_union hlo] at hy
        rcases hy with hy_neg | hy_pos
        · by_cases hy_top : y < -lo
          · refine ⟨fun n => y + (-lo - y) / ((n : ℝ) + 2), fun n => ?_, ?_⟩
            · have hstep : 0 < (-lo - y) / ((n : ℝ) + 2) := div_pos (sub_pos.2 hy_top) (by positivity)
              have hle : (-lo - y) / ((n : ℝ) + 2) ≤ -lo - y :=
                div_le_self (sub_pos.2 hy_top).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
              have hmem : y + (-lo - y) / ((n : ℝ) + 2) ∈ Icc (-hi) (-lo) :=
                ⟨by linarith [hy_neg.1], by linarith⟩
              exact ⟨by rw [symE_eq_union hlo]; exact Or.inl hmem, by linarith, Or.inr ⟨hy_neg, hmem⟩⟩
            · have h0 : Tendsto (fun n : ℕ => (-lo - y) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              simpa using tendsto_const_nhds.add h0
          · refine ⟨fun n => y - (hi - lo) / ((n : ℝ) + 2), fun n => ?_, ?_⟩
            · have hy_eq : y = -lo := le_antisymm hy_neg.2 (not_lt.1 hy_top)
              have hstep : 0 < (hi - lo) / ((n : ℝ) + 2) := div_pos (sub_pos.2 hlt) (by positivity)
              have hle : (hi - lo) / ((n : ℝ) + 2) ≤ hi - lo :=
                div_le_self (sub_pos.2 hlt).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
              have hmem : y - (hi - lo) / ((n : ℝ) + 2) ∈ Icc (-hi) (-lo) :=
                ⟨by linarith [hy_eq], by linarith [hy_eq]⟩
              exact ⟨by rw [symE_eq_union hlo]; exact Or.inl hmem, by linarith, Or.inr ⟨hy_neg, hmem⟩⟩
            · have h0 : Tendsto (fun n : ℕ => (hi - lo) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              simpa using tendsto_const_nhds.sub h0
        · by_cases hy_top : y < hi
          · refine ⟨fun n => y + (hi - y) / ((n : ℝ) + 2), fun n => ?_, ?_⟩
            · have hstep : 0 < (hi - y) / ((n : ℝ) + 2) := div_pos (sub_pos.2 hy_top) (by positivity)
              have hle : (hi - y) / ((n : ℝ) + 2) ≤ hi - y :=
                div_le_self (sub_pos.2 hy_top).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
              have hmem : y + (hi - y) / ((n : ℝ) + 2) ∈ Icc lo hi :=
                ⟨by linarith [hy_pos.1], by linarith⟩
              exact ⟨by rw [symE_eq_union hlo]; exact Or.inr hmem, by linarith, Or.inl ⟨hy_pos, hmem⟩⟩
            · have h0 : Tendsto (fun n : ℕ => (hi - y) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              simpa using tendsto_const_nhds.add h0
          · refine ⟨fun n => y - (hi - lo) / ((n : ℝ) + 2), fun n => ?_, ?_⟩
            · have hy_eq : y = hi := le_antisymm hy_pos.2 (not_lt.1 hy_top)
              have hstep : 0 < (hi - lo) / ((n : ℝ) + 2) := div_pos (sub_pos.2 hlt) (by positivity)
              have hle : (hi - lo) / ((n : ℝ) + 2) ≤ hi - lo :=
                div_le_self (sub_pos.2 hlt).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
              have hmem : y - (hi - lo) / ((n : ℝ) + 2) ∈ Icc lo hi :=
                ⟨by linarith [hy_eq], by linarith [hy_eq]⟩
              exact ⟨by rw [symE_eq_union hlo]; exact Or.inr hmem, by linarith, Or.inl ⟨hy_pos, hmem⟩⟩
            · have h0 : Tendsto (fun n : ℕ => (hi - lo) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              simpa using tendsto_const_nhds.sub h0
      obtain ⟨seq, hseq, hseq_tend⟩ := hcomp_ex
      let dq : ℕ → ℝ → ℝ := fun n s =>
        (seq n - y)⁻¹ * (H1D.derivRep lo hi j (u s) r (seq n) - H1D.derivRep lo hi j (u s) r y)
      have hdq_meas : ∀ n, AEStronglyMeasurable (dq n) (volume.restrict I) := fun n =>
        ((hih (seq n) (hseq n).1).sub (hih y hy)).const_mul (seq n - y)⁻¹
      refine aestronglyMeasurable_of_tendsto_ae atTop hdq_meas (Eventually.of_forall fun s => ?_)
      -- For every fixed `s`, `dq n s → derivRep (r + 1) y` by continuity of `derivRep (r + 1)`.
      have hcont_r1 : ContinuousOn (H1D.derivRep lo hi j (u s) (r + 1)) (symE lo hi) :=
        H1D.derivRep_continuousOn hlo hlt j (u s) (r + 1) hr1
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, hδ_c⟩ := Metric.continuousOn_iff.1 hcont_r1 y hy (ε / 2) (half_pos hε)
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hseq_tend δ hδ
      refine ⟨N₀, fun n hn => ?_⟩
      have hne : seq n - y ≠ 0 := sub_ne_zero.2 (hseq n).2.1
      have hftc := H1D.integral_derivRep_succ hlo hlt j (u s) hr (hseq n).2.2
      rw [Real.dist_eq]
      dsimp only [dq]
      rw [← hftc]
      have hconst : H1D.derivRep lo hi j (u s) (r + 1) y =
          (seq n - y)⁻¹ * ∫ _t in y..(seq n), H1D.derivRep lo hi j (u s) (r + 1) y := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp [hne]
      conv_lhs => rw [hconst]
      have hsub_uIcc : uIcc y (seq n) ⊆ symE lo hi := by
        rw [symE_eq_union hlo]
        rcases (hseq n).2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (uIcc_subset_Icc h1 h2).trans subset_union_right
        · exact (uIcc_subset_Icc h1 h2).trans subset_union_left
      rw [← mul_sub, ← intervalIntegral.integral_sub ((hcont_r1.mono hsub_uIcc).intervalIntegrable)
        intervalIntegrable_const, abs_mul, abs_inv]
      have hdist_n : |seq n - y| < δ := by simpa [Real.dist_eq] using hN₀ n hn
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := seq n)
        (C := ε / 2) (f := fun t => H1D.derivRep lo hi j (u s) (r + 1) t - H1D.derivRep lo hi j (u s) (r + 1) y)
        fun t ht => by
          have ht_u : t ∈ uIcc y (seq n) := uIoc_subset_uIcc ht
          have ht_E : t ∈ symE lo hi := hsub_uIcc ht_u
          have hty : |t - y| < δ := by
            have hle : |t - y| ≤ |seq n - y| := by
              rcases le_total y (seq n) with hle' | hle'
              · rw [uIcc_of_le hle'] at ht_u
                rw [abs_of_nonneg (sub_nonneg.2 ht_u.1), abs_of_nonneg (sub_nonneg.2 hle')]
                linarith [ht_u.2]
              · rw [uIcc_of_ge hle'] at ht_u
                rw [abs_of_nonpos (sub_nonpos.2 ht_u.2), abs_of_nonpos (sub_nonpos.2 hle')]
                linarith [ht_u.1]
            exact lt_of_le_of_lt hle hdist_n
          have hc := hδ_c t ht_E (by simpa [Real.dist_eq] using hty)
          simpa [Real.dist_eq, Real.norm_eq_abs] using hc.le
      rw [Real.norm_eq_abs] at hbd
      calc |seq n - y|⁻¹ * |∫ t in y..(seq n), (H1D.derivRep lo hi j (u s) (r + 1) t -
              H1D.derivRep lo hi j (u s) (r + 1) y)|
          ≤ |seq n - y|⁻¹ * (ε / 2 * |seq n - y|) :=
            mul_le_mul_of_nonneg_left hbd (inv_nonneg.2 (abs_nonneg _))
        _ = ε / 2 := by field_simp [abs_ne_zero.2 hne]
        _ < ε := half_lt_self hε
  -- Step 2: Measurability of the endpoint tuple `s ↦ (u s).2 : ℝ → (Fin j → ℝ × ℝ)`.
  have hlo_mem_pos : lo ∈ symE lo hi := by rw [symE_eq_union hlo]; exact Or.inr ⟨le_rfl, hlt.le⟩
  have hlo_mem_neg : -lo ∈ symE lo hi := by rw [symE_eq_union hlo]; exact Or.inl ⟨by linarith, le_rfl⟩
  have hbdry_meas : AEStronglyMeasurable (fun s => (u s).2) (volume.restrict I) := by
    refine aestronglyMeasurable_finPi fun r => ?_
    have hneg_eq : ∀ s, ((u s).2 r).1 = H1D.derivRep lo hi j (u s) r.1 (-lo) := fun s => by
      unfold H1D.derivRep
      have hk : j - (r.1 + 1) < j := by omega
      have hidx : j - r.1 = (j - (r.1 + 1)) + 1 := by omega
      have hsub : j - (j - (r.1 + 1) + 1) = r.1 := by omega
      rw [hidx, H1D.downRep]; simp only [hk, ↓reduceDIte, hsub, H1D.antiderivStep,
        not_le.2 (neg_lt_zero.2 hlo), ↓reduceIte, intervalIntegral.integral_same, add_zero]
    have hpos_eq : ∀ s, ((u s).2 r).2 = H1D.derivRep lo hi j (u s) r.1 lo := fun s => by
      unfold H1D.derivRep
      have hk : j - (r.1 + 1) < j := by omega
      have hidx : j - r.1 = (j - (r.1 + 1)) + 1 := by omega
      have hsub : j - (j - (r.1 + 1) + 1) = r.1 := by omega
      rw [hidx, H1D.downRep]; simp only [hk, ↓reduceDIte, hsub, H1D.antiderivStep,
        hlo.le, ↓reduceIte, intervalIntegral.integral_same, add_zero]
    have h1 : AEStronglyMeasurable (fun s => ((u s).2 r).1) (volume.restrict I) := by
      simp_rw [hneg_eq]; exact hpt r.1 r.2 (-lo) hlo_mem_neg
    have h2 : AEStronglyMeasurable (fun s => ((u s).2 r).2) (volume.restrict I) := by
      simp_rw [hpos_eq]; exact hpt r.1 r.2 lo hlo_mem_pos
    exact h1.prodMk h2
  -- Step 3: Measurability of top derivative `s ↦ (u s).1 : ℝ → L2E lo hi` via `cellAvg` + FTC!
  have htop_meas : AEStronglyMeasurable (fun s => (u s).1) (volume.restrict I) := by
    have havg_meas : ∀ M : ℕ, AEStronglyMeasurable (fun s => cellAvg hlo M (u s).1) (volume.restrict I) := by
      intro M
      set h := (hi - lo) / ((M : ℝ) + 1)
      have hh_pos : 0 < h := div_pos (sub_pos.2 hlt) (by positivity)
      have hgrid_end : lo + ((M : ℝ) + 1) * h = hi := by
        dsimp [h]; field_simp [show ((M : ℝ) + 1) ≠ 0 by positivity]; ring
      have hjm : j - 1 < j := by omega
      have hjm1 : (j - 1) + 1 = j := by omega
      have hrew : (fun s => cellAvg hlo M (u s).1) = fun s =>
          (∑ k ∈ Finset.range (M + 1),
            (h⁻¹ * (H1D.derivRep lo hi j (u s) (j - 1) (lo + ((k : ℝ) + 1) * h) -
                    H1D.derivRep lo hi j (u s) (j - 1) (lo + (k : ℝ) * h))) •
              indL2E hlo (symCellPos lo hi M k) (measurableSet_symCellPos lo hi M k)) +
          (∑ k ∈ Finset.range (M + 1),
            (h⁻¹ * (H1D.derivRep lo hi j (u s) (j - 1) (-(lo + (k : ℝ) * h)) -
                    H1D.derivRep lo hi j (u s) (j - 1) (-(lo + ((k : ℝ) + 1) * h)))) •
              indL2E hlo (symCellNeg lo hi M k) (measurableSet_symCellNeg lo hi M k)) := by
        ext1 s
        unfold cellAvg
        dsimp only
        congr 1
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hk1 : ((k : ℝ) + 1) ≤ (M : ℝ) + 1 := by exact_mod_cast (Finset.mem_range.1 hk)
          have ha_mem : lo + (k : ℝ) * h ∈ Icc lo hi :=
            ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) k, hh_pos], by nlinarith [hgrid_end, hh_pos]⟩
          have hb_mem : lo + ((k : ℝ) + 1) * h ∈ Icc lo hi :=
            ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) k, hh_pos], by nlinarith [hgrid_end, hh_pos]⟩
          have hftc := H1D.integral_derivRep_succ hlo hlt j (u s) hjm (Or.inl ⟨ha_mem, hb_mem⟩)
          rw [hjm1, H1D.derivRep_top] at hftc
          rw [hftc]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hk1 : ((k : ℝ) + 1) ≤ (M : ℝ) + 1 := by exact_mod_cast (Finset.mem_range.1 hk)
          have ha_mem : -(lo + ((k : ℝ) + 1) * h) ∈ Icc (-hi) (-lo) :=
            ⟨by nlinarith [hgrid_end, hh_pos], by nlinarith [Nat.cast_nonneg (α := ℝ) k, hh_pos]⟩
          have hb_mem : -(lo + (k : ℝ) * h) ∈ Icc (-hi) (-lo) :=
            ⟨by nlinarith [hgrid_end, hh_pos], by nlinarith [Nat.cast_nonneg (α := ℝ) k, hh_pos]⟩
          have hftc := H1D.integral_derivRep_succ hlo hlt j (u s) hjm (Or.inr ⟨ha_mem, hb_mem⟩)
          rw [hjm1, H1D.derivRep_top] at hftc
          rw [hftc]
      rw [hrew]
      have hpos_m : AEStronglyMeasurable (fun s => ∑ k ∈ Finset.range (M + 1),
          (h⁻¹ * (H1D.derivRep lo hi j (u s) (j - 1) (lo + ((k : ℝ) + 1) * h) -
                  H1D.derivRep lo hi j (u s) (j - 1) (lo + (k : ℝ) * h))) •
            indL2E (hi := hi) hlo (symCellPos lo hi M k) (measurableSet_symCellPos lo hi M k)) (volume.restrict I) := by
        have hfun : (fun s => ∑ k ∈ Finset.range (M + 1),
            (h⁻¹ * (H1D.derivRep lo hi j (u s) (j - 1) (lo + ((k : ℝ) + 1) * h) -
                    H1D.derivRep lo hi j (u s) (j - 1) (lo + (k : ℝ) * h))) •
              indL2E (hi := hi) hlo (symCellPos lo hi M k) (measurableSet_symCellPos lo hi M k)) =
          ∑ k ∈ Finset.range (M + 1), (fun s : ℝ =>
            (h⁻¹ * (H1D.derivRep lo hi j (u s) (j - 1) (lo + ((k : ℝ) + 1) * h) -
                    H1D.derivRep lo hi j (u s) (j - 1) (lo + (k : ℝ) * h))) •
              indL2E (hi := hi) hlo (symCellPos lo hi M k) (measurableSet_symCellPos lo hi M k)) := by
          funext s; simp only [Finset.sum_apply]
        rw [hfun]
        refine Finset.aestronglyMeasurable_sum _ fun k hk => ?_
        have hk1 : ((k : ℝ) + 1) ≤ (M : ℝ) + 1 := by exact_mod_cast (Finset.mem_range.1 hk)
        have haE : lo + (k : ℝ) * h ∈ symE lo hi := by
          rw [symE_eq_union hlo]; exact Or.inr ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) k, hh_pos], by nlinarith [hgrid_end, hh_pos]⟩
        have hbE : lo + ((k : ℝ) + 1) * h ∈ symE lo hi := by
          rw [symE_eq_union hlo]; exact Or.inr ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) k, hh_pos], by nlinarith [hgrid_end, hh_pos]⟩
        exact (((hpt (j - 1) hjm _ hbE).sub (hpt (j - 1) hjm _ haE)).const_mul h⁻¹).smul aestronglyMeasurable_const
      have hneg_m : AEStronglyMeasurable (fun s => ∑ k ∈ Finset.range (M + 1),
          (h⁻¹ * (H1D.derivRep lo hi j (u s) (j - 1) (-(lo + (k : ℝ) * h)) -
                  H1D.derivRep lo hi j (u s) (j - 1) (-(lo + ((k : ℝ) + 1) * h)))) •
            indL2E (hi := hi) hlo (symCellNeg lo hi M k) (measurableSet_symCellNeg lo hi M k)) (volume.restrict I) := by
        have hfun : (fun s => ∑ k ∈ Finset.range (M + 1),
            (h⁻¹ * (H1D.derivRep lo hi j (u s) (j - 1) (-(lo + (k : ℝ) * h)) -
                    H1D.derivRep lo hi j (u s) (j - 1) (-(lo + ((k : ℝ) + 1) * h)))) •
              indL2E (hi := hi) hlo (symCellNeg lo hi M k) (measurableSet_symCellNeg lo hi M k)) =
          ∑ k ∈ Finset.range (M + 1), (fun s : ℝ =>
            (h⁻¹ * (H1D.derivRep lo hi j (u s) (j - 1) (-(lo + (k : ℝ) * h)) -
                    H1D.derivRep lo hi j (u s) (j - 1) (-(lo + ((k : ℝ) + 1) * h)))) •
              indL2E (hi := hi) hlo (symCellNeg lo hi M k) (measurableSet_symCellNeg lo hi M k)) := by
          funext s; simp only [Finset.sum_apply]
        rw [hfun]
        refine Finset.aestronglyMeasurable_sum _ fun k hk => ?_
        have hk1 : ((k : ℝ) + 1) ≤ (M : ℝ) + 1 := by exact_mod_cast (Finset.mem_range.1 hk)
        have haE : -(lo + ((k : ℝ) + 1) * h) ∈ symE lo hi := by
          rw [symE_eq_union hlo]; exact Or.inl ⟨by nlinarith [hgrid_end, hh_pos], by nlinarith [Nat.cast_nonneg (α := ℝ) k, hh_pos]⟩
        have hbE : -(lo + (k : ℝ) * h) ∈ symE lo hi := by
          rw [symE_eq_union hlo]; exact Or.inl ⟨by nlinarith [hgrid_end, hh_pos], by nlinarith [Nat.cast_nonneg (α := ℝ) k, hh_pos]⟩
        exact (((hpt (j - 1) hjm _ hbE).sub (hpt (j - 1) hjm _ haE)).const_mul h⁻¹).smul aestronglyMeasurable_const
      exact hpos_m.add hneg_m
    exact aestronglyMeasurable_of_tendsto_ae atTop havg_meas
      (Eventually.of_forall fun s => tendsto_cellAvg_L2E hlo hlt (u s).1)
  exact htop_meas.prodMk hbdry_meas

/-! ### Part 3: High-frequency Galerkin space `GalH`, exact Parseval weak derivatives, and `galProj` -/

/-- Uniqueness of strong `L²(cylMeas)` weak derivatives via density of `C^∞_c(cylOpen)`. -/
lemma hasWeakDxy_unique {N lo hi : ℝ} (hN : 0 < N) (hlo : 0 < lo) (hlt : lo < hi) {i j : ℕ}
    {f : ℝ × ℝ → ℝ} {w₁ w₂ : Lp ℝ 2 (cylMeas N lo hi)}
    (h1 : HasWeakDxy N lo hi i j f w₁) (h2 : HasWeakDxy N lo hi i j f w₂) :
    w₁ = w₂ := by
  have : IsFiniteMeasure (cylMeas N lo hi) := isFiniteMeasure_cylMeas hlo
  have hsub_zero : ∀ ψ : ℝ × ℝ → ℝ, IsCylTest N lo hi ψ →
      ∫ q, ((w₁ - w₂ : Lp ℝ 2 (cylMeas N lo hi)) : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi) = 0 := by
    intro ψ hψ
    have hint1 : Integrable (fun q => (w₁ : ℝ × ℝ → ℝ) q * ψ q) (cylMeas N lo hi) :=
      (Lp.memLp w₁).integrable_mul (isCylTest_memLp hlo hψ)
    have hint2 : Integrable (fun q => (w₂ : ℝ × ℝ → ℝ) q * ψ q) (cylMeas N lo hi) :=
      (Lp.memLp w₂).integrable_mul (isCylTest_memLp hlo hψ)
    have hcongr : (∫ q, ((w₁ - w₂ : Lp ℝ 2 (cylMeas N lo hi)) : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi)) =
        (∫ q, (w₁ : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi)) -
        (∫ q, (w₂ : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi)) := by
      rw [← integral_sub hint1 hint2]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub w₁ w₂] with q hq
      rw [hq, Pi.sub_apply]; ring
    rw [hcongr]
    have hne : ((-1 : ℝ) ^ (i + j)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have heq := (h1 ψ hψ).symm.trans (h2 ψ hψ)
    have hdiff : (-1 : ℝ) ^ (i + j) *
        ((∫ q, (w₁ : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi)) -
         (∫ q, (w₂ : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi))) = 0 := by linarith
    rcases mul_eq_zero.1 hdiff with h0 | h0
    · exact absurd h0 hne
    · exact h0
  -- Transfer to `C^∞_c(cylOpen N lo hi)` via `exists_cylTest_of_compact_open`
  set d : Lp ℝ 2 (cylMeas N lo hi) := w₁ - w₂
  set fd : ℝ × ℝ → ℝ := (d : ℝ × ℝ → ℝ)
  have hfd_int : IntegrableOn fd (cylOpen N lo hi) volume := by
    have h1 : Integrable fd (cylMeas N lo hi) := (Lp.memLp d).integrable one_le_two
    rwa [cylMeas_eq_restrict_open hlo] at h1
  have hd_loc : LocallyIntegrableOn fd (cylOpen N lo hi) volume := hfd_int.locallyIntegrableOn
  have hae_open : ∀ᵐ q ∂volume, q ∈ cylOpen N lo hi → fd q = 0 := by
    refine (isOpen_cylOpen N lo hi).ae_eq_zero_of_integral_contDiff_smul_eq_zero hd_loc fun g hg_cd hg_supp hg_sub => ?_
    obtain ⟨ψ, hψ_test, hψ_eq⟩ := exists_cylTest_of_compact_open hN hlo hlt hg_cd hg_supp hg_sub
    have h0 : ∫ q, fd q * ψ q ∂(cylMeas N lo hi) = 0 := hsub_zero ψ hψ_test
    rw [cylMeas_eq_restrict_open hlo] at h0
    have hfull : (∫ q, g q • fd q) = ∫ q in cylOpen N lo hi, fd q * ψ q := by
      rw [← integral_indicator (isOpen_cylOpen N lo hi).measurableSet]
      congr 1; ext q
      by_cases hq : q ∈ cylOpen N lo hi
      · simp [hq, hψ_eq q hq, smul_eq_mul, mul_comm]
      · have hg0 : g q = 0 := by by_contra hne; exact hq (hg_sub (subset_tsupport g hne))
        simp [hq, hg0]
    rw [hfull, h0]
  have hd0 : d = 0 := by
    refine Lp.ext ?_
    have hae_d : ∀ᵐ q ∂(cylMeas N lo hi), fd q = 0 := by
      rw [cylMeas_eq_restrict_open hlo, ae_restrict_iff' (isOpen_cylOpen N lo hi).measurableSet]
      exact hae_open
    filter_upwards [hae_d, Lp.coeFn_zero ℝ 2 (cylMeas N lo hi)] with q h1 h2
    rw [h2]; exact h1
  exact sub_eq_zero.1 hd0

/-- Converse norm bound: if `HasWeakDxy N lo hi i j f w` and `weakL2Raw N lo hi i j f ≤ ofReal A`,
then `‖w‖ ≤ A`. -/
lemma norm_le_of_hasWeakDxy_weakL2Raw {N lo hi : ℝ} (hN : 0 < N) (hlo : 0 < lo) (hlt : lo < hi)
    {i j : ℕ} {f : ℝ × ℝ → ℝ} {w : Lp ℝ 2 (cylMeas N lo hi)} {A : ℝ} (hA : 0 ≤ A)
    (hf_int : IntegrableOn f (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume)
    (hw : HasWeakDxy N lo hi i j f w)
    (hweak : weakL2Raw N lo hi i j f ≤ ENNReal.ofReal A) :
    ‖w‖ ≤ A := by
  obtain ⟨w', hw'_norm, hw'⟩ := exists_hasWeakDxy_of_weakL2Raw hlo hA hf_int hweak
  rwa [hasWeakDxy_unique hN hlo hlt hw hw']

/-- High-frequency Galerkin mode index set `{n ≤ K | 3N < 2n}`. -/
def highFinset (N K : ℕ) : Finset ℕ :=
  (Finset.range (K + 1)).filter (fun n => 3 * N < 2 * n)

lemma mem_highFinset {N K n : ℕ} : n ∈ highFinset N K ↔ n ≤ K ∧ 3 * N < 2 * n := by
  simp [highFinset]

lemma highFinset_pos {N K n : ℕ} (hN : 1 ≤ N) (hn : n ∈ highFinset N K) :
    1 ≤ n ∧ n ≤ K ∧ 3 * N < 2 * n := by
  obtain ⟨hK, hgt⟩ := mem_highFinset.1 hn
  exact ⟨by omega, hK, hgt⟩

/-- Finite high-frequency Galerkin Banach space on modes `n ∈ highFinset N K` with vertical
regularity `H1D lo hi r × H1D lo hi r`. -/
abbrev GalH (lo hi : ℝ) (N K r : ℕ) : Type :=
  ∀ _ : {n : ℕ // n ∈ highFinset N K}, H1D lo hi r × H1D lo hi r

/-- Forgetful vertical inclusion `GalH lo hi N K r₂ →L[ℝ] GalH lo hi N K r₁` (`r₁ ≤ r₂`). -/
def galInclCLM {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (N K : ℕ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    GalH lo hi N K r₂ →L[ℝ] GalH lo hi N K r₁ :=
  ContinuousLinearMap.pi fun n =>
    (((H1D.inclCLM hlo hlt hr).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      ((H1D.inclCLM hlo hlt hr).comp (ContinuousLinearMap.snd ℝ _ _))).comp
        (ContinuousLinearMap.proj n)

/-- Synthesis of a Galerkin vector `U : GalH lo hi N K r` as a real function on the cylinder
(zero outside `symE lo hi` so `U ↦ galSynth N K r U` is globally linear on `ℝ × ℝ`). -/
def galSynth {lo hi : ℝ} (N K r : ℕ) (U : GalH lo hi N K r) (q : ℝ × ℝ) : ℝ :=
  if q.2 ∈ symE lo hi then
    ∑ n : {n : ℕ // n ∈ highFinset N K},
      (H1D.derivRep lo hi r (U n).1 0 q.2 * cos ((n.1 : ℝ) * q.1 / N) +
       H1D.derivRep lo hi r (U n).2 0 q.2 * sin ((n.1 : ℝ) * q.1 / N))
  else 0

lemma galSynth_of_mem {lo hi : ℝ} (N K r : ℕ) (U : GalH lo hi N K r) {q : ℝ × ℝ}
    (hq : q.2 ∈ symE lo hi) :
    galSynth N K r U q = ∑ n : {n : ℕ // n ∈ highFinset N K},
      (H1D.derivRep lo hi r (U n).1 0 q.2 * cos ((n.1 : ℝ) * q.1 / N) +
       H1D.derivRep lo hi r (U n).2 0 q.2 * sin ((n.1 : ℝ) * q.1 / N)) := by
  unfold galSynth; simp [hq]

lemma galSynth_zero {lo hi : ℝ} (hlo : 0 < lo) (_hlt : lo < hi) (N K : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (q : ℝ × ℝ) :
    galSynth N K r (0 : GalH lo hi N K r) q = 0 := by
  unfold galSynth
  split_ifs with hq
  · refine Finset.sum_eq_zero fun n _ => ?_
    have h0 : H1D.derivRep lo hi r (0 : H1D lo hi r) 0 q.2 = 0 := by
      have h := H1D.derivRep_smul_pt hlo r (0 : ℝ) (0 : H1D lo hi r) (r := 0) (by omega) hq
      simpa using h
    change H1D.derivRep lo hi r (0 : H1D lo hi r) 0 q.2 * _ +
      H1D.derivRep lo hi r (0 : H1D lo hi r) 0 q.2 * _ = 0
    rw [h0]; ring
  · rfl

lemma galSynth_add {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (N K : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (U V : GalH lo hi N K r) (q : ℝ × ℝ) :
    galSynth N K r (U + V) q = galSynth N K r U q + galSynth N K r V q := by
  unfold galSynth
  split_ifs with hq
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    change H1D.derivRep lo hi r ((U n).1 + (V n).1) 0 q.2 * _ +
        H1D.derivRep lo hi r ((U n).2 + (V n).2) 0 q.2 * _ = _
    rw [H1D.derivRep_add_pt hlo hlt r (U n).1 (V n).1 (by omega) hq,
      H1D.derivRep_add_pt hlo hlt r (U n).2 (V n).2 (by omega) hq]
    ring
  · ring

lemma galSynth_smul {lo hi : ℝ} (hlo : 0 < lo) (N K : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (c : ℝ) (U : GalH lo hi N K r) (q : ℝ × ℝ) :
    galSynth N K r (c • U) q = c * galSynth N K r U q := by
  unfold galSynth
  split_ifs with hq
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    change H1D.derivRep lo hi r (c • (U n).1) 0 q.2 * _ +
        H1D.derivRep lo hi r (c • (U n).2) 0 q.2 * _ = _
    rw [H1D.derivRep_smul_pt hlo r c (U n).1 (by omega) hq,
      H1D.derivRep_smul_pt hlo r c (U n).2 (by omega) hq]
    ring
  · ring

lemma galSynth_sub {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (N K : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (U V : GalH lo hi N K r) (q : ℝ × ℝ) :
    galSynth N K r (U - V) q = galSynth N K r U q - galSynth N K r V q := by
  have h1 : U - V = U + (-1 : ℝ) • V := by ext n <;> simp [sub_eq_add_neg]
  rw [h1, galSynth_add hlo hlt N K hr U ((-1 : ℝ) • V) q, galSynth_smul hlo N K hr (-1) V q]
  ring

lemma galSynth_inclCLM {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (N K : ℕ) {r₁ r₂ : ℕ}
    (hr₁ : 1 ≤ r₁) (hr : r₁ ≤ r₂) (U : GalH lo hi N K r₂) (q : ℝ × ℝ) :
    galSynth N K r₁ (galInclCLM hlo hlt N K hr U) q = galSynth N K r₂ U q := by
  unfold galSynth
  split_ifs with hq
  · refine Finset.sum_congr rfl fun n _ => ?_
    change H1D.derivRep lo hi r₁ (H1D.inclCLM hlo hlt hr (U n).1) 0 q.2 * _ +
        H1D.derivRep lo hi r₁ (H1D.inclCLM hlo hlt hr (U n).2) 0 q.2 * _ = _
    rw [(H1D.inclCLM_derivRep hlo hlt hr (U n).1 0 (Nat.zero_le _)).2 (by omega) q.2 hq,
      (H1D.inclCLM_derivRep hlo hlt hr (U n).2 0 (Nat.zero_le _)).2 (by omega) q.2 hq]
  · rfl

lemma perXRaw_galSynth {lo hi : ℝ} {N K r : ℕ} (hN : 1 ≤ N) (U : GalH lo hi N K r) :
    PerXRaw (N : ℝ) (galSynth N K r U) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  intro q
  unfold galSynth
  split_ifs with hq
  · refine Finset.sum_congr rfl fun n _ => ?_
    have harg : (n.1 : ℝ) * (q.1 + 2 * π * N) / N = (n.1 : ℝ) * q.1 / N + (n.1 : ℕ) * (2 * π) := by
      field_simp [hNpos.ne']
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  · rfl

lemma continuousOn_galSynth {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (N K : ℕ) {r : ℕ}
    (hr : 1 ≤ r) (U : GalH lo hi N K r) :
    ContinuousOn (galSynth N K r U) (univ ×ˢ symE lo hi) := by
  have hsum_cont : ∀ (s : Finset {n : ℕ // n ∈ highFinset N K})
      (f : {n : ℕ // n ∈ highFinset N K} → ℝ × ℝ → ℝ),
      (∀ n ∈ s, ContinuousOn (f n) (univ ×ˢ symE lo hi)) →
      ContinuousOn (fun q => ∑ n ∈ s, f n q) (univ ×ˢ symE lo hi) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | insert a s ha ih =>
      have hrew : (fun q => ∑ n ∈ insert a s, f n q) = fun q => f a q + ∑ n ∈ s, f n q :=
        funext fun q => Finset.sum_insert ha
      rw [hrew]
      exact (hf a (Finset.mem_insert_self a s)).add (ih fun n hn => hf n (Finset.mem_insert_of_mem hn))
  refine (hsum_cont Finset.univ _ fun n _ => ?_).congr fun q hq => galSynth_of_mem N K r U hq.2
  have h1 : ContinuousOn (fun q : ℝ × ℝ => H1D.derivRep lo hi r (U n).1 0 q.2) (univ ×ˢ symE lo hi) :=
    (H1D.derivRep_continuousOn hlo hlt r (U n).1 0 (by omega)).comp continuousOn_snd (fun _ h => h.2)
  have h2 : ContinuousOn (fun q : ℝ × ℝ => H1D.derivRep lo hi r (U n).2 0 q.2) (univ ×ˢ symE lo hi) :=
    (H1D.derivRep_continuousOn hlo hlt r (U n).2 0 (by omega)).comp continuousOn_snd (fun _ h => h.2)
  have hc : ContinuousOn (fun q : ℝ × ℝ => cos ((n.1 : ℝ) * q.1 / N)) (univ ×ˢ symE lo hi) :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_fst).div_const (N : ℝ))).continuousOn
  have hs : ContinuousOn (fun q : ℝ × ℝ => sin ((n.1 : ℝ) * q.1 / N)) (univ ×ˢ symE lo hi) :=
    (Real.continuous_sin.comp ((continuous_const.mul continuous_fst).div_const (N : ℝ))).continuousOn
  exact (h1.mul hc).add (h2.mul hs)

/-- Pointwise evaluation `U ↦ galSynth N K r U q` as a continuous linear functional on `GalH`. -/
def galSynth_evalCLM {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (N K : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (q : ℝ × ℝ) (hq : q.2 ∈ symE lo hi) : GalH lo hi N K r →L[ℝ] ℝ :=
  ∑ n : {n : ℕ // n ∈ highFinset N K},
    (cos ((n.1 : ℝ) * q.1 / N) •
        ((H1D.evalCLM hlo hlt r 0 (by omega) q.2 hq).comp (ContinuousLinearMap.fst ℝ _ _)).comp
          (ContinuousLinearMap.proj n) +
     sin ((n.1 : ℝ) * q.1 / N) •
        ((H1D.evalCLM hlo hlt r 0 (by omega) q.2 hq).comp (ContinuousLinearMap.snd ℝ _ _)).comp
          (ContinuousLinearMap.proj n))

lemma galSynth_evalCLM_apply {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (N K : ℕ) {r : ℕ}
    (hr : 1 ≤ r) (q : ℝ × ℝ) (hq : q.2 ∈ symE lo hi) (U : GalH lo hi N K r) :
    galSynth_evalCLM hlo hlt N K hr q hq U = galSynth N K r U q := by
  have hclm_sum : ∀ (s : Finset {n : ℕ // n ∈ highFinset N K})
      (L : {n : ℕ // n ∈ highFinset N K} → GalH lo hi N K r →L[ℝ] ℝ),
      (∑ n ∈ s, L n) U = ∑ n ∈ s, L n U := by
    intro s L
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (congrArg (L a U + ·) ih)
  rw [galSynth_of_mem N K r U hq]
  unfold galSynth_evalCLM
  rw [hclm_sum Finset.univ]
  refine Finset.sum_congr rfl fun n _ => ?_
  change cos ((n.1 : ℝ) * q.1 / N) * H1D.derivRep lo hi r (U n).1 0 q.2 +
      sin ((n.1 : ℝ) * q.1 / N) * H1D.derivRep lo hi r (U n).2 0 q.2 = _
  ring

/-- Horizontal differentiation `galDxCLM : GalH lo hi N K r →L[ℝ] GalH lo hi N K r`. -/
def galDxCLM {lo hi : ℝ} (N K r : ℕ) : GalH lo hi N K r →L[ℝ] GalH lo hi N K r :=
  ContinuousLinearMap.pi fun n =>
    ((((n.1 : ℝ) / N) • ContinuousLinearMap.snd ℝ (H1D lo hi r) (H1D lo hi r)).prod
      ((-((n.1 : ℝ) / N)) • ContinuousLinearMap.fst ℝ (H1D lo hi r) (H1D lo hi r))).comp
        (ContinuousLinearMap.proj n)

lemma galDxCLM_apply {lo hi : ℝ} (N K r : ℕ) (U : GalH lo hi N K r)
    (n : {n : ℕ // n ∈ highFinset N K}) :
    galDxCLM N K r U n = (((n.1 : ℝ) / N) • (U n).2, (-((n.1 : ℝ) / N)) • (U n).1) := rfl

lemma galDxCLM_norm_le {lo hi : ℝ} {N K r : ℕ} (hN : 1 ≤ N) :
    ‖(galDxCLM (lo := lo) (hi := hi) N K r)‖ ≤ (K : ℝ) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun U => ?_
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro n
  rw [galDxCLM_apply, Prod.norm_def]
  have hnK : (n.1 : ℝ) / N ≤ (K : ℝ) / N :=
    div_le_div_of_nonneg_right (Nat.cast_le.2 (mem_highFinset.1 n.2).1) hNpos.le
  have hUn : ‖U n‖ ≤ ‖U‖ := norm_le_pi_norm U n
  refine max_le ?_ ?_
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul hnK ((norm_snd_le (U n)).trans hUn) (norm_nonneg _) (by positivity)
  · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul hnK ((norm_fst_le (U n)).trans hUn) (norm_nonneg _) (by positivity)

lemma dxRaw_galSynth {lo hi : ℝ} (hlo : 0 < lo) (N K : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (U : GalH lo hi N K r) (q : ℝ × ℝ) :
    dxRaw (galSynth N K r U) q = galSynth N K r (galDxCLM N K r U) q := by
  unfold dxRaw
  by_cases hq : q.2 ∈ symE lo hi
  · rw [galSynth_of_mem N K r (galDxCLM N K r U) hq]
    have hfun : (fun x => galSynth N K r U (x, q.2)) = fun x =>
        ∑ n : {n : ℕ // n ∈ highFinset N K},
          (H1D.derivRep lo hi r (U n).1 0 q.2 * cos ((n.1 : ℝ) * x / N) +
           H1D.derivRep lo hi r (U n).2 0 q.2 * sin ((n.1 : ℝ) * x / N)) :=
      funext fun x => galSynth_of_mem N K r U hq
    rw [hfun]
    have hderiv : ∀ n : {n : ℕ // n ∈ highFinset N K},
        HasDerivAt (fun x => H1D.derivRep lo hi r (U n).1 0 q.2 * cos ((n.1 : ℝ) * x / N) +
            H1D.derivRep lo hi r (U n).2 0 q.2 * sin ((n.1 : ℝ) * x / N))
          (H1D.derivRep lo hi r (galDxCLM N K r U n).1 0 q.2 * cos ((n.1 : ℝ) * q.1 / N) +
           H1D.derivRep lo hi r (galDxCLM N K r U n).2 0 q.2 * sin ((n.1 : ℝ) * q.1 / N)) q.1 := by
      intro n
      have harg : ∀ x : ℝ, (n.1 : ℝ) * x / N = ((n.1 : ℝ) / N) * x := fun x => by ring
      simp_rw [harg]
      have hd := hasDerivAt_trigPair ((n.1 : ℝ) / N)
        (H1D.derivRep lo hi r (U n).1 0 q.2) (H1D.derivRep lo hi r (U n).2 0 q.2) q.1
      rw [galDxCLM_apply, H1D.derivRep_smul_pt hlo r _ (U n).2 (by omega) hq,
        H1D.derivRep_smul_pt hlo r _ (U n).1 (by omega) hq]
      convert hd using 1; ring
    exact (HasDerivAt.fun_sum fun n _ => hderiv n).deriv
  · have hfun : (fun x => galSynth N K r U (x, q.2)) = fun _ => (0 : ℝ) :=
      funext fun x => by unfold galSynth; simp [hq]
    rw [hfun, deriv_const]; unfold galSynth; simp [hq]

private lemma intervalIntegral_fun_sum_gal {ι : Type*} (s : Finset ι) {a b : ℝ}
    (f : ι → ℝ → ℝ) (hf : ∀ m ∈ s, IntervalIntegrable (f m) volume a b) :
    IntervalIntegrable (fun x => ∑ m ∈ s, f m x) volume a b ∧
    (∫ x in a..b, ∑ m ∈ s, f m x) = ∑ m ∈ s, ∫ x in a..b, f m x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    have hrew : (fun x => ∑ m ∈ insert c s, f m x) = fun x => f c x + ∑ m ∈ s, f m x :=
      funext fun x => Finset.sum_insert hc
    have hih := ih fun m hm => hf m (Finset.mem_insert_of_mem hm)
    have hfc := hf c (Finset.mem_insert_self c s)
    rw [hrew]
    exact ⟨hfc.add hih.1, by rw [intervalIntegral.integral_add hfc hih.1, hih.2, Finset.sum_insert hc]⟩

/-- Exact orthogonality of Fourier modes of `galSynth U` on `y ∈ symE lo hi`. -/
lemma galSynth_modes {lo hi : ℝ} {N K r : ℕ} (hN : 1 ≤ N) (U : GalH lo hi N K r)
    {y : ℝ} (hy : y ∈ symE lo hi) :
    cylMode0 N (galSynth N K r U) y = 0 ∧
    (∀ n : ℕ, 1 ≤ n →
      cylModeC N (galSynth N K r U) n y =
        (if hn : n ∈ highFinset N K then H1D.derivRep lo hi r (U ⟨n, hn⟩).1 0 y else 0) ∧
      cylModeS N (galSynth N K r U) n y =
        (if hn : n ∈ highFinset N K then H1D.derivRep lo hi r (U ⟨n, hn⟩).2 0 y else 0)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hpiN : (π * N) ≠ 0 := by positivity
  have hslice : ∀ x, galSynth N K r U (x, y) = ∑ m : {n : ℕ // n ∈ highFinset N K},
      (H1D.derivRep lo hi r (U m).1 0 y * cos ((m.1 : ℝ) * x / N) +
       H1D.derivRep lo hi r (U m).2 0 y * sin ((m.1 : ℝ) * x / N)) := fun x =>
    galSynth_of_mem N K r U hy
  have hint_sum : ∀ (f : {n : ℕ // n ∈ highFinset N K} → ℝ → ℝ),
      (∀ m, Continuous (f m)) →
      (∫ x in (0 : ℝ)..(2 * π * N), ∑ m : {n : ℕ // n ∈ highFinset N K}, f m x) =
        ∑ m : {n : ℕ // n ∈ highFinset N K}, ∫ x in (0 : ℝ)..(2 * π * N), f m x := fun f hf =>
    (intervalIntegral_fun_sum_gal Finset.univ f fun m _ => (hf m).intervalIntegrable _ _).2
  constructor
  · unfold cylMode0; simp_rw [hslice]
    rw [hint_sum (fun m x => H1D.derivRep lo hi r (U m).1 0 y * cos ((m.1 : ℝ) * x / N) +
        H1D.derivRep lo hi r (U m).2 0 y * sin ((m.1 : ℝ) * x / N)) fun m => by fun_prop]
    have h0 : (∑ m : {n : ℕ // n ∈ highFinset N K},
        ∫ x in (0 : ℝ)..(2 * π * N),
          (H1D.derivRep lo hi r (U m).1 0 y * cos ((m.1 : ℝ) * x / N) +
           H1D.derivRep lo hi r (U m).2 0 y * sin ((m.1 : ℝ) * x / N))) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      have hm1 : 1 ≤ m.1 := (highFinset_pos hN m.2).1
      have hc_int : IntervalIntegrable (fun x => H1D.derivRep lo hi r (U m).1 0 y * cos ((m.1 : ℝ) * x / N)) volume 0 (2 * π * N) :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have hs_int : IntervalIntegrable (fun x => H1D.derivRep lo hi r (U m).2 0 y * sin ((m.1 : ℝ) * x / N)) volume 0 (2 * π * N) :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hc_int hs_int,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hc := integral_cos_int_div N hN (m.1 : ℤ) (by omega)
      have hs := integral_sin_int_div N hN (m.1 : ℤ)
      simp only [Int.cast_natCast] at hc hs
      rw [hc, hs]; ring
    rw [h0, mul_zero]
  · intro n hn1
    constructor
    · unfold cylModeC; simp_rw [hslice]
      have hrew : (fun x => (∑ m : {m : ℕ // m ∈ highFinset N K},
            (H1D.derivRep lo hi r (U m).1 0 y * cos ((m.1 : ℝ) * x / N) +
             H1D.derivRep lo hi r (U m).2 0 y * sin ((m.1 : ℝ) * x / N))) * cos ((n : ℝ) * x / N)) =
          fun x => ∑ m : {m : ℕ // m ∈ highFinset N K},
            (H1D.derivRep lo hi r (U m).1 0 y * (cos ((m.1 : ℝ) * x / N) * cos ((n : ℝ) * x / N)) +
             H1D.derivRep lo hi r (U m).2 0 y * (sin ((m.1 : ℝ) * x / N) * cos ((n : ℝ) * x / N))) := by
        ext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew, hint_sum _ fun m => by fun_prop]
      have hterm : ∀ m : {m : ℕ // m ∈ highFinset N K},
          (∫ x in (0 : ℝ)..(2 * π * N),
            (H1D.derivRep lo hi r (U m).1 0 y * (cos ((m.1 : ℝ) * x / N) * cos ((n : ℝ) * x / N)) +
             H1D.derivRep lo hi r (U m).2 0 y * (sin ((m.1 : ℝ) * x / N) * cos ((n : ℝ) * x / N)))) =
          if m.1 = n then π * N * H1D.derivRep lo hi r (U m).1 0 y else 0 := by
        intro m
        have hm1 : 1 ≤ m.1 := (highFinset_pos hN m.2).1
        have hc_int : IntervalIntegrable (fun x => H1D.derivRep lo hi r (U m).1 0 y * (cos ((m.1 : ℝ) * x / N) * cos ((n : ℝ) * x / N))) volume 0 (2 * π * N) :=
          (by fun_prop : Continuous _).intervalIntegrable _ _
        have hs_int : IntervalIntegrable (fun x => H1D.derivRep lo hi r (U m).2 0 y * (sin ((m.1 : ℝ) * x / N) * cos ((n : ℝ) * x / N))) volume 0 (2 * π * N) :=
          (by fun_prop : Continuous _).intervalIntegrable _ _
        have hsc : (∫ x in (0 : ℝ)..(2 * π * N), sin ((m.1 : ℝ) * x / N) * cos ((n : ℝ) * x / N)) = 0 := by
          have h1 : (fun x => sin ((m.1 : ℝ) * x / N) * cos ((n : ℝ) * x / N)) =
              fun x => cos ((n : ℝ) * x / N) * sin ((m.1 : ℝ) * x / N) := funext fun _ => mul_comm _ _
          rw [h1, integral_cos_mul_sin N hN n m.1]
        rw [intervalIntegral.integral_add hc_int hs_int,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          hsc, mul_zero, add_zero, integral_cos_mul_cos N hN m.1 n hm1 hn1]
        split_ifs <;> ring
      simp_rw [hterm]
      by_cases hn : n ∈ highFinset N K
      · simp only [hn, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨n, hn⟩]
        · simp only [↓reduceIte]; field_simp [hpiN]
        · intro m _ hne
          have : m.1 ≠ n := fun h => hne (Subtype.ext h)
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hn, ↓reduceDIte]
        rw [Finset.sum_eq_zero fun m _ => by
          have : m.1 ≠ n := fun h => hn (h ▸ m.2)
          simp [this], mul_zero]
    · unfold cylModeS; simp_rw [hslice]
      have hrew : (fun x => (∑ m : {m : ℕ // m ∈ highFinset N K},
            (H1D.derivRep lo hi r (U m).1 0 y * cos ((m.1 : ℝ) * x / N) +
             H1D.derivRep lo hi r (U m).2 0 y * sin ((m.1 : ℝ) * x / N))) * sin ((n : ℝ) * x / N)) =
          fun x => ∑ m : {m : ℕ // m ∈ highFinset N K},
            (H1D.derivRep lo hi r (U m).1 0 y * (cos ((m.1 : ℝ) * x / N) * sin ((n : ℝ) * x / N)) +
             H1D.derivRep lo hi r (U m).2 0 y * (sin ((m.1 : ℝ) * x / N) * sin ((n : ℝ) * x / N))) := by
        ext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew, hint_sum _ fun m => by fun_prop]
      have hterm : ∀ m : {m : ℕ // m ∈ highFinset N K},
          (∫ x in (0 : ℝ)..(2 * π * N),
            (H1D.derivRep lo hi r (U m).1 0 y * (cos ((m.1 : ℝ) * x / N) * sin ((n : ℝ) * x / N)) +
             H1D.derivRep lo hi r (U m).2 0 y * (sin ((m.1 : ℝ) * x / N) * sin ((n : ℝ) * x / N)))) =
          if m.1 = n then π * N * H1D.derivRep lo hi r (U m).2 0 y else 0 := by
        intro m
        have hm1 : 1 ≤ m.1 := (highFinset_pos hN m.2).1
        have hc_int : IntervalIntegrable (fun x => H1D.derivRep lo hi r (U m).1 0 y * (cos ((m.1 : ℝ) * x / N) * sin ((n : ℝ) * x / N))) volume 0 (2 * π * N) :=
          (by fun_prop : Continuous _).intervalIntegrable _ _
        have hs_int : IntervalIntegrable (fun x => H1D.derivRep lo hi r (U m).2 0 y * (sin ((m.1 : ℝ) * x / N) * sin ((n : ℝ) * x / N))) volume 0 (2 * π * N) :=
          (by fun_prop : Continuous _).intervalIntegrable _ _
        rw [intervalIntegral.integral_add hc_int hs_int,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_cos_mul_sin N hN m.1 n, mul_zero, zero_add,
          integral_sin_mul_sin N hN m.1 n hm1 hn1]
        split_ifs <;> ring
      simp_rw [hterm]
      by_cases hn : n ∈ highFinset N K
      · simp only [hn, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨n, hn⟩]
        · simp only [↓reduceIte]; field_simp [hpiN]
        · intro m _ hne
          have : m.1 ≠ n := fun h => hne (Subtype.ext h)
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hn, ↓reduceDIte]
        rw [Finset.sum_eq_zero fun m _ => by
          have : m.1 ≠ n := fun h => hn (h ▸ m.2)
          simp [this], mul_zero]

/-! #### Extracted helpers for `galSynth_hasWeakDxy_parseval` -/

private lemma trigDerivPair_norm_sq (k : ℝ) (i : ℕ) (a b : ℝ) :
    (trigDerivPair k i (a, b)).1 ^ 2 + (trigDerivPair k i (a, b)).2 ^ 2 =
      k ^ (2 * i) * (a ^ 2 + b ^ 2) := by
  induction i generalizing a b with
  | zero => simp [trigDerivPair]
  | succ i ih =>
    change (trigDerivPair k i (k * b, -(k * a))).1 ^ 2 + (trigDerivPair k i (k * b, -(k * a))).2 ^ 2 = _
    rw [ih (k * b) (-(k * a))]
    have hpow : k ^ (2 * (i + 1)) = k ^ (2 * i) * k ^ 2 := by rw [← pow_add, mul_add, mul_one]
    rw [hpow]; ring

private lemma trigDerivPair_memLp_symE {lo hi : ℝ} (k : ℝ) (i : ℕ) {a b : ℝ → ℝ}
    (ha : MemLp a 2 (volume.restrict (symE lo hi))) (hb : MemLp b 2 (volume.restrict (symE lo hi))) :
    MemLp (fun y => (trigDerivPair k i (a y, b y)).1) 2 (volume.restrict (symE lo hi)) ∧
    MemLp (fun y => (trigDerivPair k i (a y, b y)).2) 2 (volume.restrict (symE lo hi)) := by
  induction i generalizing a b with
  | zero => exact ⟨ha, hb⟩
  | succ i ih => exact ih (hb.const_mul k) (ha.const_mul k).neg

private lemma trigDerivPair_continuousOn_symE {lo hi : ℝ} (k : ℝ) (i : ℕ) {a b : ℝ → ℝ}
    (ha : ContinuousOn a (symE lo hi)) (hb : ContinuousOn b (symE lo hi)) :
    ContinuousOn (fun y => (trigDerivPair k i (a y, b y)).1) (symE lo hi) ∧
    ContinuousOn (fun y => (trigDerivPair k i (a y, b y)).2) (symE lo hi) := by
  induction i generalizing a b with
  | zero => exact ⟨ha, hb⟩
  | succ i ih => exact ih (continuousOn_const.mul hb) (continuousOn_const.mul ha).neg

lemma memLp_cyl_prod_trig {N lo hi : ℝ} {g h : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (symE lo hi))) (hh : Continuous h) (hh1 : ∀ x, |h x| ≤ 1) :
    MemLp (fun q : ℝ × ℝ => g q.2 * h q.1) 2 (cylMeas N lo hi) := by
  have hm : AEStronglyMeasurable (fun q : ℝ × ℝ => g q.2 * h q.1) (cylMeas N lo hi) :=
    (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      (hh.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  have hprod : Integrable (fun q : ℝ × ℝ => (1 : ℝ) * g q.2 ^ 2) (cylMeas N lo hi) := by
    unfold cylMeas; exact (integrable_const (1 : ℝ)).mul_prod hg.integrable_sq
  have hsq_int : Integrable (fun q : ℝ × ℝ => (g q.2 * h q.1) ^ 2) (cylMeas N lo hi) := by
    refine hprod.mono' (hm.pow 2) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, one_mul]
    have hle1 : h q.1 ^ 2 ≤ 1 := by nlinarith [abs_le.1 (hh1 q.1)]
    exact mul_le_of_le_one_right (sq_nonneg _) hle1
  exact (memLp_two_iff_integrable_sq hm).2 hsq_int

lemma cylTest_trig_integral_isTest1D {N lo hi : ℝ} (hN : 0 < N)
    {ψ : ℝ × ℝ → ℝ} (hψ : IsCylTest N lo hi ψ) (j : ℕ) {trig : ℝ → ℝ} (htrig : Continuous trig) :
    IsTest1D lo hi (fun y => ∫ x in (0 : ℝ)..(2 * π * N), trig x * ψ (x, y)) ∧
    ∀ y, iteratedDeriv j (fun t => ∫ x in (0 : ℝ)..(2 * π * N), trig x * ψ (x, t)) y =
      ∫ x in (0 : ℝ)..(2 * π * N), trig x * iteratedDeriv j (fun t => ψ (x, t)) y := by
  have hderiv1 : ∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ φ → ∀ y,
      HasDerivAt (fun t => ∫ x in (0 : ℝ)..(2 * π * N), trig x * φ (x, t))
        (∫ x in (0 : ℝ)..(2 * π * N), trig x * deriv (fun t => φ (x, t)) y) y := by
    intro φ hφ y
    have hφy_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => deriv (fun t => φ (q.1, t)) q.2) := by
      have heq : (fun q : ℝ × ℝ => deriv (fun t => φ (q.1, t)) q.2) = fun q => fderiv ℝ φ q (0, 1) := by
        ext q
        exact ((hφ.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.2
          ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
      rw [heq]
      exact (contDiff_infty.2 fun k =>
        (contDiff_succ_iff_fderiv.1 (hφ.of_le (by simp : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ ∞))).2.2).clm_apply
          contDiff_const
    have hcomp : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ Icc (y - 1) (y + 1)) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
      ((htrig.comp continuous_fst).mul hφy_cd.continuous).continuousOn
    have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun t x => trig x * φ (x, t)) (F' := fun t x => trig x * deriv (fun s => φ (x, s)) t)
      (s := Metric.ball y 1) (bound := fun _ => max M 0) (Metric.ball_mem_nhds y zero_lt_one)
      (Eventually.of_forall fun t =>
        (htrig.mul (hφ.continuous.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
      ((htrig.mul (hφ.continuous.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _)
      (htrig.mul (hφy_cd.continuous.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
      (Eventually.of_forall fun x hx t ht => by
        rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)] at hx
        have ht_mem : t ∈ Icc (y - 1) (y + 1) := by
          have := abs_lt.1 (by simpa [Real.dist_eq] using Metric.mem_ball.1 ht)
          exact ⟨by linarith, by linarith⟩
        exact (hM (x, t) ⟨⟨hx.1.le, hx.2⟩, ht_mem⟩).trans (le_max_left _ _))
      intervalIntegrable_const
      (Eventually.of_forall fun x _ t _ =>
        ((hφ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t).hasDerivAt.const_mul (trig x))
    exact hdom.2
  have hcd_all : ∀ (k : ℕ) (φ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ φ →
      ContDiff ℝ (k : ℕ) (fun y => ∫ x in (0 : ℝ)..(2 * π * N), trig x * φ (x, y)) := by
    intro k
    induction k with
    | zero =>
      intro φ hφ; rw [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.2 fun y => (hderiv1 φ hφ y).continuousAt
    | succ k ih =>
      intro φ hφ
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      have hφy_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => deriv (fun t => φ (q.1, t)) q.2) := by
        have heq : (fun q : ℝ × ℝ => deriv (fun t => φ (q.1, t)) q.2) = fun q => fderiv ℝ φ q (0, 1) := by
          ext q
          exact ((hφ.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.2
            ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
        rw [heq]
        exact (contDiff_infty.2 fun m =>
          (contDiff_succ_iff_fderiv.1 (hφ.of_le (by simp : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ ∞))).2.2).clm_apply
            contDiff_const
      refine ⟨fun y => (hderiv1 φ hφ y).differentiableAt, fun h => absurd h (by simp), ?_⟩
      have hdeq : deriv (fun y => ∫ x in (0 : ℝ)..(2 * π * N), trig x * φ (x, y)) =
          fun y => ∫ x in (0 : ℝ)..(2 * π * N), trig x * deriv (fun t => φ (x, t)) y :=
        funext fun y => (hderiv1 φ hφ y).deriv
      rw [hdeq]; exact ih _ hφy_cd
  have hiter : ∀ (k : ℕ) (φ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ φ → ∀ y,
      iteratedDeriv k (fun t => ∫ x in (0 : ℝ)..(2 * π * N), trig x * φ (x, t)) y =
        ∫ x in (0 : ℝ)..(2 * π * N), trig x * iteratedDeriv k (fun t => φ (x, t)) y := by
    intro k
    induction k with
    | zero => intro φ _ y; simp [iteratedDeriv_zero]
    | succ k ih =>
      intro φ hφ y
      have hφy_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => deriv (fun t => φ (q.1, t)) q.2) := by
        have heq : (fun q : ℝ × ℝ => deriv (fun t => φ (q.1, t)) q.2) = fun q => fderiv ℝ φ q (0, 1) := by
          ext q
          exact ((hφ.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.2
            ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
        rw [heq]
        exact (contDiff_infty.2 fun m =>
          (contDiff_succ_iff_fderiv.1 (hφ.of_le (by simp : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ ∞))).2.2).clm_apply
            contDiff_const
      rw [iteratedDeriv_succ']
      have hdeq : deriv (fun t => ∫ x in (0 : ℝ)..(2 * π * N), trig x * φ (x, t)) =
          fun t => ∫ x in (0 : ℝ)..(2 * π * N), trig x * deriv (fun s => φ (x, s)) t :=
        funext fun t => (hderiv1 φ hφ t).deriv
      rw [hdeq, ih _ hφy_cd y]
      refine intervalIntegral.integral_congr fun x _ => by rw [iteratedDeriv_succ']
  obtain ⟨δ, hδ, hsupp⟩ := hψ.2.2
  exact ⟨⟨contDiff_infty.2 fun m => hcd_all m ψ hψ.1, δ, hδ, fun y hy => by
    have h0 : ∀ x, trig x * ψ (x, y) = 0 := fun x => by rw [hsupp (x, y) hy, mul_zero]
    simp [h0]⟩, hiter j ψ hψ.1⟩

private lemma hibp_trigDerivPair_H1D {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {r j : ℕ}
    (hr : 1 ≤ r) (hj : j ≤ r) (k : ℝ) (i : ℕ) (u₁ u₂ : H1D lo hi r)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : IsTest1D lo hi φ₁) (hφ₂ : IsTest1D lo hi φ₂) :
    (∫ y in symE lo hi,
      ((trigDerivPair k i (H1D.derivRep lo hi r u₁ 0 y, H1D.derivRep lo hi r u₂ 0 y)).1 * iteratedDeriv j φ₁ y +
       (trigDerivPair k i (H1D.derivRep lo hi r u₁ 0 y, H1D.derivRep lo hi r u₂ 0 y)).2 * iteratedDeriv j φ₂ y)) =
    (-1 : ℝ) ^ j * ∫ y in symE lo hi,
      ((trigDerivPair k i (H1D.derivRep lo hi r u₁ j y, H1D.derivRep lo hi r u₂ j y)).1 * φ₁ y +
       (trigDerivPair k i (H1D.derivRep lo hi r u₁ j y, H1D.derivRep lo hi r u₂ j y)).2 * φ₂ y) := by
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
  induction i generalizing u₁ u₂ with
  | zero =>
    simp only [trigDerivPair]
    have hi1 : IntegrableOn (fun y => H1D.derivRep lo hi r u₁ 0 y * iteratedDeriv j φ₁ y) (symE lo hi) volume :=
      ((H1D.derivRep_continuousOn hlo hlt r u₁ 0 (by omega)).mul
        (contDiff_infty_iteratedDeriv_1d hφ₁.1 j).continuous.continuousOn).integrableOn_compact
          (isCompact_symE (hi := hi) hlo)
    have hi2 : IntegrableOn (fun y => H1D.derivRep lo hi r u₂ 0 y * iteratedDeriv j φ₂ y) (symE lo hi) volume :=
      ((H1D.derivRep_continuousOn hlo hlt r u₂ 0 (by omega)).mul
        (contDiff_infty_iteratedDeriv_1d hφ₂.1 j).continuous.continuousOn).integrableOn_compact
          (isCompact_symE (hi := hi) hlo)
    have hmem_c : ∀ {g : ℝ → ℝ}, Continuous g → MemLp g 2 (volume.restrict (symE lo hi)) := fun {g} hg => by
      obtain ⟨M, hM⟩ := (isCompact_symE (hi := hi) hlo).exists_bound_of_continuousOn hg.continuousOn
      refine MemLp.of_bound hg.aestronglyMeasurable (max M 0) ?_
      filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
      exact (hM y hy).trans (le_max_left _ _)
    have hj1 : IntegrableOn (fun y => H1D.derivRep lo hi r u₁ j y * φ₁ y) (symE lo hi) volume :=
      (H1D.derivRep_memLp hlo hlt r u₁ j hj).integrable_mul (hmem_c hφ₁.1.continuous)
    have hj2 : IntegrableOn (fun y => H1D.derivRep lo hi r u₂ j y * φ₂ y) (symE lo hi) volume :=
      (H1D.derivRep_memLp hlo hlt r u₂ j hj).integrable_mul (hmem_c hφ₂.1.continuous)
    rw [integral_add hi1 hi2, integral_add hj1 hj2,
      H1D.ibp hlo hlt r u₁ j hj hφ₁, H1D.ibp hlo hlt r u₂ j hj hφ₂]; ring
  | succ i ih =>
    have hstep_ae : ∀ (c : ℝ) (u : H1D lo hi r) (m : ℕ) (hm : m ≤ r),
        (fun y => H1D.derivRep lo hi r (c • u) m y) =ᵐ[volume.restrict (symE lo hi)]
          fun y => c * H1D.derivRep lo hi r u m y := fun c u m hm =>
      (H1D.downRep_smul hlo r c u (r - m) (by omega)).1
    have hl_eq : (∫ y in symE lo hi,
        ((trigDerivPair k (i + 1) (H1D.derivRep lo hi r u₁ 0 y, H1D.derivRep lo hi r u₂ 0 y)).1 * iteratedDeriv j φ₁ y +
         (trigDerivPair k (i + 1) (H1D.derivRep lo hi r u₁ 0 y, H1D.derivRep lo hi r u₂ 0 y)).2 * iteratedDeriv j φ₂ y)) =
        ∫ y in symE lo hi,
        ((trigDerivPair k i (H1D.derivRep lo hi r (k • u₂) 0 y, H1D.derivRep lo hi r ((-k) • u₁) 0 y)).1 * iteratedDeriv j φ₁ y +
         (trigDerivPair k i (H1D.derivRep lo hi r (k • u₂) 0 y, H1D.derivRep lo hi r ((-k) • u₁) 0 y)).2 * iteratedDeriv j φ₂ y) := by
      refine integral_congr_ae ?_
      filter_upwards [hstep_ae k u₂ 0 (Nat.zero_le r), hstep_ae (-k) u₁ 0 (Nat.zero_le r)] with y h1 h2
      change (trigDerivPair k i (k * H1D.derivRep lo hi r u₂ 0 y, -(k * H1D.derivRep lo hi r u₁ 0 y))).1 * _ +
          (trigDerivPair k i (k * H1D.derivRep lo hi r u₂ 0 y, -(k * H1D.derivRep lo hi r u₁ 0 y))).2 * _ = _
      rw [h1, h2, show -(k * H1D.derivRep lo hi r u₁ 0 y) = (-k) * H1D.derivRep lo hi r u₁ 0 y by ring]
    have hr_eq : (∫ y in symE lo hi,
        ((trigDerivPair k (i + 1) (H1D.derivRep lo hi r u₁ j y, H1D.derivRep lo hi r u₂ j y)).1 * φ₁ y +
         (trigDerivPair k (i + 1) (H1D.derivRep lo hi r u₁ j y, H1D.derivRep lo hi r u₂ j y)).2 * φ₂ y)) =
        ∫ y in symE lo hi,
        ((trigDerivPair k i (H1D.derivRep lo hi r (k • u₂) j y, H1D.derivRep lo hi r ((-k) • u₁) j y)).1 * φ₁ y +
         (trigDerivPair k i (H1D.derivRep lo hi r (k • u₂) j y, H1D.derivRep lo hi r ((-k) • u₁) j y)).2 * φ₂ y) := by
      refine integral_congr_ae ?_
      filter_upwards [hstep_ae k u₂ j hj, hstep_ae (-k) u₁ j hj] with y h1 h2
      change (trigDerivPair k i (k * H1D.derivRep lo hi r u₂ j y, -(k * H1D.derivRep lo hi r u₁ j y))).1 * _ +
          (trigDerivPair k i (k * H1D.derivRep lo hi r u₂ j y, -(k * H1D.derivRep lo hi r u₁ j y))).2 * _ = _
      rw [h1, h2, show -(k * H1D.derivRep lo hi r u₁ j y) = (-k) * H1D.derivRep lo hi r u₁ j y by ring]
    rw [hl_eq, hr_eq]
    exact ih (k • u₂) ((-k) • u₁)

private lemma setIntegral_symE_finset_sum {lo hi : ℝ} {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ n ∈ s, IntegrableOn (f n) (symE lo hi) volume) :
    IntegrableOn (fun y => ∑ n ∈ s, f n y) (symE lo hi) volume ∧
    (∫ y in symE lo hi, ∑ n ∈ s, f n y) = ∑ n ∈ s, ∫ y in symE lo hi, f n y := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun y => ∑ n ∈ insert a s, f n y) = fun y => f a y + ∑ n ∈ s, f n y :=
      funext fun y => Finset.sum_insert ha
    have hih := ih fun n hn => hf n (Finset.mem_insert_of_mem hn)
    have hfa := hf a (Finset.mem_insert_self a s)
    rw [hrew]
    exact ⟨hfa.add hih.1, by rw [integral_add hfa hih.1, hih.2, Finset.sum_insert ha]⟩

private def galWFun {lo hi : ℝ} (N K r : ℕ) (U : GalH lo hi N K r) (i j : ℕ) (q : ℝ × ℝ) : ℝ :=
  ∑ n : {n : ℕ // n ∈ highFinset N K},
    ((trigDerivPair ((n.1 : ℝ) / N) i
        (H1D.derivRep lo hi r (U n).1 j q.2, H1D.derivRep lo hi r (U n).2 j q.2)).1 *
        cos ((n.1 : ℝ) * q.1 / N) +
     (trigDerivPair ((n.1 : ℝ) / N) i
        (H1D.derivRep lo hi r (U n).1 j q.2, H1D.derivRep lo hi r (U n).2 j q.2)).2 *
        sin ((n.1 : ℝ) * q.1 / N))

private lemma galWFun_memLp {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {N K r : ℕ}
    (U : GalH lo hi N K r) (i j : ℕ) (hj : j ≤ r) :
    MemLp (galWFun N K r U i j) 2 (cylMeas (N : ℝ) lo hi) := by
  let term : {n : ℕ // n ∈ highFinset N K} → ℝ × ℝ → ℝ := fun n q =>
    (trigDerivPair ((n.1 : ℝ) / N) i
      (H1D.derivRep lo hi r (U n).1 j q.2, H1D.derivRep lo hi r (U n).2 j q.2)).1 *
      cos ((n.1 : ℝ) * q.1 / N) +
    (trigDerivPair ((n.1 : ℝ) / N) i
      (H1D.derivRep lo hi r (U n).1 j q.2, H1D.derivRep lo hi r (U n).2 j q.2)).2 *
      sin ((n.1 : ℝ) * q.1 / N)
  have hw_term_lp : ∀ n, MemLp (term n) 2 (cylMeas (N : ℝ) lo hi) := fun n => by
    obtain ⟨h1_lp, h2_lp⟩ := trigDerivPair_memLp_symE ((n.1 : ℝ) / N) i
      (H1D.derivRep_memLp hlo hlt r (U n).1 j hj) (H1D.derivRep_memLp hlo hlt r (U n).2 j hj)
    have h1 := memLp_cyl_prod_trig (N := (N : ℝ)) (h := fun x => cos ((n.1 : ℝ) * x / N)) h1_lp
      (by fun_prop) (fun x => abs_cos_le_one _)
    have h2 := memLp_cyl_prod_trig (N := (N : ℝ)) (h := fun x => sin ((n.1 : ℝ) * x / N)) h2_lp
      (by fun_prop) (fun x => abs_sin_le_one _)
    exact h1.add h2
  have hsum_lp : ∀ (s : Finset {n : ℕ // n ∈ highFinset N K}),
      MemLp (fun q => ∑ n ∈ s, term n q) 2 (cylMeas (N : ℝ) lo hi) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine (MemLp.zero (p := 2) (μ := cylMeas (N : ℝ) lo hi)).ae_eq ?_
      exact Eventually.of_forall fun q => by simp
    | insert a s ha ih =>
      have hrew : (fun q => ∑ n ∈ insert a s, term n q) = fun q => term a q + ∑ n ∈ s, term n q :=
        funext fun q => Finset.sum_insert ha
      rw [hrew]; exact (hw_term_lp a).add ih
  change MemLp (fun q => ∑ n ∈ Finset.univ, term n q) 2 (cylMeas (N : ℝ) lo hi)
  exact hsum_lp Finset.univ

private lemma ibp_x_mode_gal {N : ℕ} (hN : 1 ≤ N) {lo hi : ℝ} (n : ℕ) (y : ℝ) :
    ∀ (i' : ℕ) (φ : ℝ × ℝ → ℝ), IsCylTest (N : ℝ) lo hi φ → ∀ (a b : ℝ),
      (∫ x in (0 : ℝ)..(2 * π * N),
        (a * cos (((n : ℝ) / N) * x) + b * sin (((n : ℝ) / N) * x)) * dxyRaw i' 0 φ (x, y)) =
      (-1 : ℝ) ^ i' * ∫ x in (0 : ℝ)..(2 * π * N),
        ((trigDerivPair ((n : ℝ) / N) i' (a, b)).1 * cos (((n : ℝ) / N) * x) +
         (trigDerivPair ((n : ℝ) / N) i' (a, b)).2 * sin (((n : ℝ) / N) * x)) * φ (x, y)
  | 0, _φ, _, _a, _b => by simp [dxyRaw_zero_zero, trigDerivPair]
  | i' + 1, φ, hφ, a, b => by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    have hstep : ∀ x, dxyRaw (i' + 1) 0 φ (x, y) =
        dxyRaw i' 0 (fun p => deriv (fun t => φ (t, p.2)) p.1) (x, y) := fun x =>
      dxyRaw_succ_x i' hφ.1 (x, y)
    simp_rw [hstep]
    rw [ibp_x_mode_gal hN n y i' (fun p => deriv (fun t => φ (t, p.2)) p.1) (isCylTest_deriv_x hφ) a b]
    set p := trigDerivPair ((n : ℝ) / N) i' (a, b)
    have hibp1 := ibp_per_one (N := (N : ℝ))
      (u := fun x => p.1 * cos (((n : ℝ) / N) * x) + p.2 * sin (((n : ℝ) / N) * x))
      (u' := fun x => (((n : ℝ) / N) * p.2) * cos (((n : ℝ) / N) * x) +
        (-(((n : ℝ) / N) * p.1)) * sin (((n : ℝ) / N) * x))
      (φ := fun x => φ (x, y))
      (fun x => hasDerivAt_trigPair ((n : ℝ) / N) p.1 p.2 x) (by fun_prop)
      (by
        have harg2 : ((n : ℝ) / N) * (2 * π * N) = 0 + (n : ℕ) * (2 * π) := by
          field_simp [hNpos.ne']; ring
        rw [harg2, mul_zero, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi])
      (hφ.1.comp (contDiff_id.prodMk contDiff_const)) (by simpa using hφ.2.1 (0, y))
    have hcomm : ∀ (k : ℝ) (r' : ℕ) (a' b' : ℝ),
        (((k * (trigDerivPair k r' (a', b')).2), -(k * (trigDerivPair k r' (a', b')).1)) : ℝ × ℝ) =
          trigDerivPair k (r' + 1) (a', b') := by
      intro k r'; induction r' with
      | zero => intro a' b'; rfl
      | succ r' ihr => intro a' b'; exact ihr (k * b') (-(k * a'))
    rw [hibp1, ← hcomm ((n : ℝ) / N) i' a b]
    simp only [p, pow_succ]; ring

private lemma dxyRaw_split_y_gal {N lo hi : ℝ} (i : ℕ) :
    ∀ (j' : ℕ) (φ : ℝ × ℝ → ℝ), IsCylTest N lo hi φ →
      (∀ p, dxyRaw i j' φ p = dxyRaw i 0 (fun q => iteratedDeriv j' (fun t => φ (q.1, t)) q.2) p) ∧
      IsCylTest N lo hi (fun q => iteratedDeriv j' (fun t => φ (q.1, t)) q.2)
  | 0, φ, hφ => ⟨fun p => by simp [iteratedDeriv_zero], by simpa [iteratedDeriv_zero] using hφ⟩
  | j' + 1, φ, hφ => by
    have h1 := dxyRaw_split_y_gal i j' (fun p => deriv (fun t => φ (p.1, t)) p.2) (isCylTest_deriv_y hφ)
    have hiter : (fun p : ℝ × ℝ => iteratedDeriv j' (fun t => deriv (fun s => φ (p.1, s)) t) p.2) =
        fun p : ℝ × ℝ => iteratedDeriv (j' + 1) (fun t => φ (p.1, t)) p.2 := by
      ext p; rw [iteratedDeriv_succ']
    exact ⟨fun p => by rw [dxyRaw_succ_y i j' hφ.1 p, h1.1 p, hiter], hiter ▸ h1.2⟩

private lemma galSynth_hasWeakDxy {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (U : GalH lo hi N K r) (i j : ℕ) (hj : j ≤ r) :
    HasWeakDxy (N : ℝ) lo hi i j (galSynth N K r U)
      ((galWFun_memLp hlo hlt U i j hj).toLp (galWFun N K r U i j)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hmeas_eq : cylMeas (N : ℝ) lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hw_lp := galWFun_memLp hlo hlt U i j hj
  intro ψ hψ
  have hU_cont := continuousOn_galSynth hlo hlt N K hr U
  have hint_lhs : Integrable (fun q => galSynth N K r U q * dxyRaw i j ψ q) (cylMeas (N : ℝ) lo hi) := by
    rw [hmeas_eq]
    exact (((hU_cont.mul (contDiff_dxyRaw i j hψ.1).continuous.continuousOn).mono
      (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hint_rhs : Integrable (fun q => galWFun N K r U i j q * ψ q) (cylMeas (N : ℝ) lo hi) :=
    hw_lp.integrable_mul (isCylTest_memLp hlo hψ)
  have hrhs_congr : (∫ q, (hw_lp.toLp (galWFun N K r U i j) : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) lo hi)) =
      ∫ q, galWFun N K r U i j q * ψ q ∂(cylMeas (N : ℝ) lo hi) := by
    refine integral_congr_ae ?_
    filter_upwards [hw_lp.coeFn_toLp] with q hq; rw [hq]
  rw [hrhs_congr]
  change (∫ q, galSynth N K r U q * dxyRaw i j ψ q ∂((volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict (symE lo hi)))) =
    (-1 : ℝ) ^ (i + j) * ∫ q, galWFun N K r U i j q * ψ q ∂((volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict (symE lo hi)))
  rw [MeasureTheory.integral_prod_symm _ hint_lhs, MeasureTheory.integral_prod_symm _ hint_rhs]
  have hsplit_y := dxyRaw_split_y_gal i j ψ hψ
  have hlhs_y : ∀ y ∈ symE lo hi, (∫ x in Ioc (0 : ℝ) (2 * π * N), galSynth N K r U (x, y) * dxyRaw i j ψ (x, y)) =
      (-1 : ℝ) ^ i * ∑ n : {n : ℕ // n ∈ highFinset N K},
        ((trigDerivPair ((n.1 : ℝ) / N) i
            (H1D.derivRep lo hi r (U n).1 0 y, H1D.derivRep lo hi r (U n).2 0 y)).1 *
            (∫ x in (0 : ℝ)..(2 * π * N), cos ((n.1 : ℝ) * x / N) * iteratedDeriv j (fun t => ψ (x, t)) y) +
         (trigDerivPair ((n.1 : ℝ) / N) i
            (H1D.derivRep lo hi r (U n).1 0 y, H1D.derivRep lo hi r (U n).2 0 y)).2 *
            (∫ x in (0 : ℝ)..(2 * π * N), sin ((n.1 : ℝ) * x / N) * iteratedDeriv j (fun t => ψ (x, t)) y)) := by
    intro y hy
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)]
    have hrew : (fun x => galSynth N K r U (x, y) * dxyRaw i j ψ (x, y)) =
        fun x => ∑ n : {n : ℕ // n ∈ highFinset N K},
          (H1D.derivRep lo hi r (U n).1 0 y * cos ((n.1 : ℝ) * x / N) +
           H1D.derivRep lo hi r (U n).2 0 y * sin ((n.1 : ℝ) * x / N)) * dxyRaw i j ψ (x, y) := by
      ext x; rw [galSynth_of_mem N K r U hy]; exact Finset.sum_mul _ _ _
    rw [hrew, (intervalIntegral_fun_sum_gal Finset.univ
      (fun n x => (H1D.derivRep lo hi r (U n).1 0 y * cos ((n.1 : ℝ) * x / N) +
        H1D.derivRep lo hi r (U n).2 0 y * sin ((n.1 : ℝ) * x / N)) * dxyRaw i j ψ (x, y))
      fun n _ => ((by fun_prop : Continuous _).mul
        ((contDiff_dxyRaw i j hψ.1).continuous.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _).2]
    have hmode_ibp : ∀ n : {n : ℕ // n ∈ highFinset N K},
        (∫ x in (0 : ℝ)..(2 * π * N),
          (H1D.derivRep lo hi r (U n).1 0 y * cos ((n.1 : ℝ) * x / N) +
           H1D.derivRep lo hi r (U n).2 0 y * sin ((n.1 : ℝ) * x / N)) * dxyRaw i j ψ (x, y)) =
        (-1 : ℝ) ^ i *
          ((trigDerivPair ((n.1 : ℝ) / N) i
              (H1D.derivRep lo hi r (U n).1 0 y, H1D.derivRep lo hi r (U n).2 0 y)).1 *
              (∫ x in (0 : ℝ)..(2 * π * N), cos ((n.1 : ℝ) * x / N) * iteratedDeriv j (fun t => ψ (x, t)) y) +
           (trigDerivPair ((n.1 : ℝ) / N) i
              (H1D.derivRep lo hi r (U n).1 0 y, H1D.derivRep lo hi r (U n).2 0 y)).2 *
              (∫ x in (0 : ℝ)..(2 * π * N), sin ((n.1 : ℝ) * x / N) * iteratedDeriv j (fun t => ψ (x, t)) y)) := by
      intro n
      have harg : ∀ x : ℝ, (n.1 : ℝ) * x / N = ((n.1 : ℝ) / N) * x := fun x => by ring
      simp_rw [hsplit_y.1, harg]
      rw [ibp_x_mode_gal hN n.1 y i _ hsplit_y.2]
      congr 1
      have hcont_ψj : Continuous (fun x => iteratedDeriv j (fun t => ψ (x, t)) y) :=
        hsplit_y.2.1.continuous.comp (continuous_id.prodMk continuous_const)
      have hrew2 : (fun x =>
          ((trigDerivPair ((n.1 : ℝ) / N) i
              (H1D.derivRep lo hi r (U n).1 0 y, H1D.derivRep lo hi r (U n).2 0 y)).1 * cos (((n.1 : ℝ) / N) * x) +
           (trigDerivPair ((n.1 : ℝ) / N) i
              (H1D.derivRep lo hi r (U n).1 0 y, H1D.derivRep lo hi r (U n).2 0 y)).2 * sin (((n.1 : ℝ) / N) * x)) *
            iteratedDeriv j (fun t => ψ (x, t)) y) =
          fun x =>
            (trigDerivPair ((n.1 : ℝ) / N) i
              (H1D.derivRep lo hi r (U n).1 0 y, H1D.derivRep lo hi r (U n).2 0 y)).1 *
              (cos (((n.1 : ℝ) / N) * x) * iteratedDeriv j (fun t => ψ (x, t)) y) +
            (trigDerivPair ((n.1 : ℝ) / N) i
              (H1D.derivRep lo hi r (U n).1 0 y, H1D.derivRep lo hi r (U n).2 0 y)).2 *
              (sin (((n.1 : ℝ) / N) * x) * iteratedDeriv j (fun t => ψ (x, t)) y) := funext fun _ => by ring
      have hci1 : IntervalIntegrable (fun x =>
          (trigDerivPair ((n.1 : ℝ) / N) i
            (H1D.derivRep lo hi r (U n).1 0 y, H1D.derivRep lo hi r (U n).2 0 y)).1 *
            (cos (((n.1 : ℝ) / N) * x) * iteratedDeriv j (fun t => ψ (x, t)) y)) volume 0 (2 * π * N) :=
        (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hcont_ψj)).intervalIntegrable _ _
      have hci2 : IntervalIntegrable (fun x =>
          (trigDerivPair ((n.1 : ℝ) / N) i
            (H1D.derivRep lo hi r (U n).1 0 y, H1D.derivRep lo hi r (U n).2 0 y)).2 *
            (sin (((n.1 : ℝ) / N) * x) * iteratedDeriv j (fun t => ψ (x, t)) y)) volume 0 (2 * π * N) :=
        (continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hcont_ψj)).intervalIntegrable _ _
      rw [hrew2, intervalIntegral.integral_add hci1 hci2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp_rw [hmode_ibp]; rw [← Finset.mul_sum]
  have hrhs_y : ∀ y : ℝ, (∫ x in Ioc (0 : ℝ) (2 * π * N), galWFun N K r U i j (x, y) * ψ (x, y)) =
      ∑ n : {n : ℕ // n ∈ highFinset N K},
        ((trigDerivPair ((n.1 : ℝ) / N) i
            (H1D.derivRep lo hi r (U n).1 j y, H1D.derivRep lo hi r (U n).2 j y)).1 *
            (∫ x in (0 : ℝ)..(2 * π * N), cos ((n.1 : ℝ) * x / N) * ψ (x, y)) +
         (trigDerivPair ((n.1 : ℝ) / N) i
            (H1D.derivRep lo hi r (U n).1 j y, H1D.derivRep lo hi r (U n).2 j y)).2 *
            (∫ x in (0 : ℝ)..(2 * π * N), sin ((n.1 : ℝ) * x / N) * ψ (x, y))) := by
    intro y
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)]
    have hrew : (fun x => galWFun N K r U i j (x, y) * ψ (x, y)) =
        fun x => ∑ n : {n : ℕ // n ∈ highFinset N K},
          ((trigDerivPair ((n.1 : ℝ) / N) i
              (H1D.derivRep lo hi r (U n).1 j y, H1D.derivRep lo hi r (U n).2 j y)).1 *
              (cos ((n.1 : ℝ) * x / N) * ψ (x, y)) +
           (trigDerivPair ((n.1 : ℝ) / N) i
              (H1D.derivRep lo hi r (U n).1 j y, H1D.derivRep lo hi r (U n).2 j y)).2 *
              (sin ((n.1 : ℝ) * x / N) * ψ (x, y))) := by
      ext x; unfold galWFun; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
    have hcont_ψ : Continuous (fun x => ψ (x, y)) := hψ.1.continuous.comp (continuous_id.prodMk continuous_const)
    rw [hrew, (intervalIntegral_fun_sum_gal Finset.univ
      (fun n x => (trigDerivPair ((n.1 : ℝ) / N) i
          (H1D.derivRep lo hi r (U n).1 j y, H1D.derivRep lo hi r (U n).2 j y)).1 *
          (cos ((n.1 : ℝ) * x / N) * ψ (x, y)) +
        (trigDerivPair ((n.1 : ℝ) / N) i
          (H1D.derivRep lo hi r (U n).1 j y, H1D.derivRep lo hi r (U n).2 j y)).2 *
          (sin ((n.1 : ℝ) * x / N) * ψ (x, y)))
      fun n _ => (((continuous_const.mul ((by fun_prop : Continuous _).mul hcont_ψ)).add
        (continuous_const.mul ((by fun_prop : Continuous _).mul hcont_ψ)))).intervalIntegrable _ _).2]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hci1 : IntervalIntegrable (fun x =>
        (trigDerivPair ((n.1 : ℝ) / N) i
          (H1D.derivRep lo hi r (U n).1 j y, H1D.derivRep lo hi r (U n).2 j y)).1 *
          (cos ((n.1 : ℝ) * x / N) * ψ (x, y))) volume 0 (2 * π * N) :=
      (continuous_const.mul ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const (N : ℝ))).mul hcont_ψ)).intervalIntegrable _ _
    have hci2 : IntervalIntegrable (fun x =>
        (trigDerivPair ((n.1 : ℝ) / N) i
          (H1D.derivRep lo hi r (U n).1 j y, H1D.derivRep lo hi r (U n).2 j y)).2 *
          (sin ((n.1 : ℝ) * x / N) * ψ (x, y))) volume 0 (2 * π * N) :=
      (continuous_const.mul ((Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const (N : ℝ))).mul hcont_ψ)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hci1 hci2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [setIntegral_congr_fun (measurableSet_symE hlo) hlhs_y]
  simp_rw [hrhs_y]
  have hmem_cont_symE : ∀ {g : ℝ → ℝ}, Continuous g → MemLp g 2 (volume.restrict (symE lo hi)) := fun {g} hg => by
    have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
    obtain ⟨M, hM⟩ := (isCompact_symE (hi := hi) hlo).exists_bound_of_continuousOn hg.continuousOn
    refine MemLp.of_bound hg.aestronglyMeasurable (max M 0) ?_
    filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
    exact (hM y hy).trans (le_max_left _ _)
  have hlhs_int_y : ∀ n : {n : ℕ // n ∈ highFinset N K},
      IntegrableOn (fun y =>
        (trigDerivPair ((n.1 : ℝ) / N) i
          (H1D.derivRep lo hi r (U n).1 0 y, H1D.derivRep lo hi r (U n).2 0 y)).1 *
          (∫ x in (0 : ℝ)..(2 * π * N), cos ((n.1 : ℝ) * x / N) * iteratedDeriv j (fun t => ψ (x, t)) y) +
        (trigDerivPair ((n.1 : ℝ) / N) i
          (H1D.derivRep lo hi r (U n).1 0 y, H1D.derivRep lo hi r (U n).2 0 y)).2 *
          (∫ x in (0 : ℝ)..(2 * π * N), sin ((n.1 : ℝ) * x / N) * iteratedDeriv j (fun t => ψ (x, t)) y))
        (symE lo hi) volume := fun n => by
    obtain ⟨hφC, hφC_d⟩ := cylTest_trig_integral_isTest1D hNpos hψ j (trig := fun x => cos ((n.1 : ℝ) * x / N)) (by fun_prop)
    obtain ⟨hφS, hφS_d⟩ := cylTest_trig_integral_isTest1D hNpos hψ j (trig := fun x => sin ((n.1 : ℝ) * x / N)) (by fun_prop)
    have hctd := trigDerivPair_continuousOn_symE ((n.1 : ℝ) / N) i
      (H1D.derivRep_continuousOn hlo hlt r (U n).1 0 (by omega))
      (H1D.derivRep_continuousOn hlo hlt r (U n).2 0 (by omega))
    simp_rw [← hφC_d, ← hφS_d]
    exact ((hctd.1.mul (contDiff_infty_iteratedDeriv_1d hφC.1 j).continuous.continuousOn).add
      (hctd.2.mul (contDiff_infty_iteratedDeriv_1d hφS.1 j).continuous.continuousOn)).integrableOn_compact
        (isCompact_symE (hi := hi) hlo)
  have hrhs_int_y : ∀ n : {n : ℕ // n ∈ highFinset N K},
      IntegrableOn (fun y =>
        (trigDerivPair ((n.1 : ℝ) / N) i
          (H1D.derivRep lo hi r (U n).1 j y, H1D.derivRep lo hi r (U n).2 j y)).1 *
          (∫ x in (0 : ℝ)..(2 * π * N), cos ((n.1 : ℝ) * x / N) * ψ (x, y)) +
        (trigDerivPair ((n.1 : ℝ) / N) i
          (H1D.derivRep lo hi r (U n).1 j y, H1D.derivRep lo hi r (U n).2 j y)).2 *
          (∫ x in (0 : ℝ)..(2 * π * N), sin ((n.1 : ℝ) * x / N) * ψ (x, y)))
        (symE lo hi) volume := fun n => by
    obtain ⟨hφC, _⟩ := cylTest_trig_integral_isTest1D hNpos hψ j (trig := fun x => cos ((n.1 : ℝ) * x / N)) (by fun_prop)
    obtain ⟨hφS, _⟩ := cylTest_trig_integral_isTest1D hNpos hψ j (trig := fun x => sin ((n.1 : ℝ) * x / N)) (by fun_prop)
    have hlt_td := trigDerivPair_memLp_symE ((n.1 : ℝ) / N) i
      (H1D.derivRep_memLp hlo hlt r (U n).1 j hj) (H1D.derivRep_memLp hlo hlt r (U n).2 j hj)
    exact (hlt_td.1.integrable_mul (hmem_cont_symE hφC.1.continuous)).add
      (hlt_td.2.integrable_mul (hmem_cont_symE hφS.1.continuous))
  rw [integral_const_mul,
    (setIntegral_symE_finset_sum Finset.univ _ fun n _ => hlhs_int_y n).2,
    (setIntegral_symE_finset_sum Finset.univ _ fun n _ => hrhs_int_y n).2,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  obtain ⟨hφC, hφC_d⟩ := cylTest_trig_integral_isTest1D hNpos hψ j (trig := fun x => cos ((n.1 : ℝ) * x / N)) (by fun_prop)
  obtain ⟨hφS, hφS_d⟩ := cylTest_trig_integral_isTest1D hNpos hψ j (trig := fun x => sin ((n.1 : ℝ) * x / N)) (by fun_prop)
  have hibp_n := hibp_trigDerivPair_H1D hlo hlt hr hj ((n.1 : ℝ) / N) i (U n).1 (U n).2 hφC hφS
  simp_rw [hφC_d, hφS_d] at hibp_n
  rw [hibp_n, ← mul_assoc, pow_add]

private lemma galWFun_norm_sq {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {N K r : ℕ}
    (hN : 1 ≤ N) (U : GalH lo hi N K r) (i j : ℕ) (hj : j ≤ r) :
    ‖(galWFun_memLp hlo hlt U i j hj).toLp (galWFun N K r U i j)‖ ^ 2 =
      π * N * ∑ n : {n : ℕ // n ∈ highFinset N K},
        ((n.1 : ℝ) / N) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt r j (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (U n).2‖ ^ 2) := by
  have hw_lp := galWFun_memLp hlo hlt U i j hj
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hcongr : (∫ q, ⟪(hw_lp.toLp (galWFun N K r U i j) : ℝ × ℝ → ℝ) q,
      (hw_lp.toLp (galWFun N K r U i j) : ℝ × ℝ → ℝ) q⟫ ∂(cylMeas (N : ℝ) lo hi)) =
      ∫ q, galWFun N K r U i j q ^ 2 ∂(cylMeas (N : ℝ) lo hi) := by
    refine integral_congr_ae ?_
    filter_upwards [hw_lp.coeFn_toLp] with q hq; rw [hq]; simp [sq]
  rw [hcongr]
  have hw2_int : Integrable (fun q => galWFun N K r U i j q ^ 2) (cylMeas (N : ℝ) lo hi) := hw_lp.integrable_sq
  change (∫ q, galWFun N K r U i j q ^ 2 ∂((volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict (symE lo hi)))) = _
  rw [MeasureTheory.integral_prod_symm _ hw2_int]
  have hinner_x : ∀ y : ℝ, (∫ x in Ioc (0 : ℝ) (2 * π * N), galWFun N K r U i j (x, y) ^ 2) =
      π * N * ∑ n : {n : ℕ // n ∈ highFinset N K},
        ((n.1 : ℝ) / N) ^ (2 * i) *
          (H1D.derivRep lo hi r (U n).1 j y ^ 2 + H1D.derivRep lo hi r (U n).2 j y ^ 2) := by
    intro y
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)]
    let a_n : ℕ → ℝ := fun m =>
      if hm : m ∈ highFinset N K then
        (trigDerivPair ((m : ℝ) / N) i
          (H1D.derivRep lo hi r (U ⟨m, hm⟩).1 j y, H1D.derivRep lo hi r (U ⟨m, hm⟩).2 j y)).1
      else 0
    let b_n : ℕ → ℝ := fun m =>
      if hm : m ∈ highFinset N K then
        (trigDerivPair ((m : ℝ) / N) i
          (H1D.derivRep lo hi r (U ⟨m, hm⟩).1 j y, H1D.derivRep lo hi r (U ⟨m, hm⟩).2 j y)).2
      else 0
    have hrew : (fun x => galWFun N K r U i j (x, y) ^ 2) =
        fun x => (∑ m ∈ highFinset N K, (a_n m * cos ((m : ℝ) * x / N) + b_n m * sin ((m : ℝ) * x / N))) ^ 2 := by
      ext x; congr 1; unfold galWFun
      rw [← Finset.sum_attach (highFinset N K)]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [a_n, b_n, n.2, ↓reduceDIte]
    rw [hrew, integral_sq_trigSum N hN (highFinset N K) (fun m hm => (highFinset_pos hN hm).1) a_n b_n]
    congr 1
    rw [← Finset.sum_attach (highFinset N K)]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [a_n, b_n, n.2, ↓reduceDIte]
    exact trigDerivPair_norm_sq ((n.1 : ℝ) / N) i _ _
  simp_rw [hinner_x]
  rw [integral_const_mul]
  congr 1
  rw [(setIntegral_symE_finset_sum (lo := lo) (hi := hi) Finset.univ
    (fun n y => ((n.1 : ℝ) / N) ^ (2 * i) *
      (H1D.derivRep lo hi r (U n).1 j y ^ 2 + H1D.derivRep lo hi r (U n).2 j y ^ 2))
    fun n _ => by
      have h1 : IntegrableOn (fun y => H1D.derivRep lo hi r (U n).1 j y ^ 2) (symE lo hi) volume :=
        (H1D.derivRep_memLp hlo hlt r (U n).1 j hj).integrable_sq
      have h2 : IntegrableOn (fun y => H1D.derivRep lo hi r (U n).2 j y ^ 2) (symE lo hi) volume :=
        (H1D.derivRep_memLp hlo hlt r (U n).2 j hj).integrable_sq
      exact (h1.add h2).const_mul (((n.1 : ℝ) / N) ^ (2 * i))).2]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_const_mul,
    integral_add (H1D.derivRep_memLp hlo hlt r (U n).1 j hj).integrable_sq
      (H1D.derivRep_memLp hlo hlt r (U n).2 j hj).integrable_sq]
  congr 1; congr 1
  · rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r j hj (U n).1] with y hy; rw [hy]; simp [sq]
  · rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r j hj (U n).2] with y hy; rw [hy]; simp [sq]

/-- Exact strong `L²` weak derivative and Parseval norm formula for `∂_x^i ∂_y^j (galSynth U)`. -/
theorem galSynth_hasWeakDxy_parseval {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (U : GalH lo hi N K r) (i j : ℕ) (hj : j ≤ r) :
    ∃ W : Lp ℝ 2 (cylMeas (N : ℝ) lo hi),
      HasWeakDxy (N : ℝ) lo hi i j (galSynth N K r U) W ∧
      ‖W‖ ^ 2 = π * N * ∑ n : {n : ℕ // n ∈ highFinset N K},
        ((n.1 : ℝ) / N) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt r j (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (U n).2‖ ^ 2) :=
  ⟨_, galSynth_hasWeakDxy hlo hlt hN hr U i j hj, galWFun_norm_sq hlo hlt hN U i j hj⟩

/-- `H1D` uniqueness from pointwise equality of `derivRep 0` on `symE lo hi`. -/
lemma H1D.eq_of_derivRep_zero_eq {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (r : ℕ)
    {u v : H1D lo hi r} (h : ∀ y ∈ symE lo hi, H1D.derivRep lo hi r u 0 y = H1D.derivRep lo hi r v 0 y) :
    u = v := by
  refine H1D.ext_of_derivL2_zero hlo hlt r (Lp.ext ?_)
  filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le r) u,
    H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le r) v,
    ae_restrict_mem (measurableSet_symE hlo)] with y h1 h2 hy
  rw [h1, h2, h y hy]

/-- Every Fourier mode `cylModeC N f n`, `cylModeS N f n` (`n ≥ 1`) of a continuous `HmLeRaw r`
function lifts uniquely into `H1D lo hi r` (`1 ≤ r`). -/
lemma exists_H1D_of_cylMode {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {N r n : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (hn : 1 ≤ n) {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf_cont : ContinuousOn f (univ ×ˢ symE lo hi)) (hf_hm : HmLeRaw (N : ℝ) lo hi r f A) :
    (∃ u : H1D lo hi r, ∀ y ∈ symE lo hi, H1D.derivRep lo hi r u 0 y = cylModeC N f n y) ∧
    (∃ v : H1D lo hi r, ∀ y ∈ symE lo hi, H1D.derivRep lo hi r v 0 y = cylModeS N f n y) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hpiN_pos : 0 < π * N := by positivity
  have hmeas_eq : cylMeas (N : ℝ) lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hf_int : IntegrableOn f (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
    ((hf_cont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hmode_lift : ∀ (trig : ℝ → ℝ),
      ContDiff ℝ ∞ trig →
      (∀ x, trig (x + 2 * π * N) = trig x) →
      (∫ x in (0 : ℝ)..(2 * π * N), trig x ^ 2) = π * N →
      ∃ u : H1D lo hi r, ∀ y ∈ symE lo hi,
        H1D.derivRep lo hi r u 0 y = (π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * trig x := by
    intro trig htrig_cd htrig_per htrig_sq
    let g : ℝ → ℝ := fun y => (π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * trig x
    have hg_cont : ContinuousOn g (symE lo hi) := by
      have hint_cont : ContinuousOn (fun y => ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * trig x) (symE lo hi) := by
        rw [Metric.continuousOn_iff]
        intro y₀ hy₀ ε hε
        have hcomp : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) :=
          isCompact_Icc.prod (isCompact_symE (hi := hi) hlo)
        have huc := hcomp.uniformContinuousOn_of_continuous
          ((hf_cont.mul (htrig_cd.continuous.comp continuous_fst).continuousOn).mono
            (prod_mono (subset_univ _) subset_rfl))
        rw [Metric.uniformContinuousOn_iff] at huc
        obtain ⟨δ, hδ, hδ_uc⟩ := huc (ε / (2 * π * N + 1)) (by positivity)
        refine ⟨δ, hδ, fun y hy hdy => ?_⟩
        rw [Real.dist_eq]
        have hi1 : IntervalIntegrable (fun x => f (x, y) * trig x) volume 0 (2 * π * N) :=
          (((hf_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).mul
            htrig_cd.continuous.continuousOn)).intervalIntegrable
        have hi2 : IntervalIntegrable (fun x => f (x, y₀) * trig x) volume 0 (2 * π * N) :=
          (((hf_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy₀⟩).mul
            htrig_cd.continuous.continuousOn)).intervalIntegrable
        rw [← intervalIntegral.integral_sub hi1 hi2]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π * N)
          (C := ε / (2 * π * N + 1)) (f := fun x => f (x, y) * trig x - f (x, y₀) * trig x) fun x hx => by
            rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)] at hx
            have hdist : dist (x, y) (x, y₀) < δ := by
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hdy
            have h1 := hδ_uc (x, y) ⟨⟨hx.1.le, hx.2⟩, hy⟩ (x, y₀) ⟨⟨hx.1.le, hx.2⟩, hy₀⟩ hdist
            simpa [Real.dist_eq, Real.norm_eq_abs] using h1.le
        rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * π * N)] at hbd
        calc |∫ x in (0 : ℝ)..(2 * π * N), (f (x, y) * trig x - f (x, y₀) * trig x)|
            ≤ ε / (2 * π * N + 1) * (2 * π * N) := hbd
          _ < ε / (2 * π * N + 1) * (2 * π * N + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
          _ = ε := by field_simp [show (2 * π * N + 1 : ℝ) ≠ 0 by positivity]
      exact continuousOn_const.mul hint_cont
    have hweak : ∀ (k : Fin (r + 1)) (φ : ℝ → ℝ), IsTest1D lo hi φ →
        |∫ y in symE lo hi, g y * iteratedDeriv k.1 φ y| ≤
          (A / √(π * N)) * √(∫ y in symE lo hi, φ y ^ 2) := by
      intro k φ hφ
      obtain ⟨w, hw_norm, hw⟩ := exists_hasWeakDxy_of_weakL2Raw hlo hA hf_int
        (weakL2Raw_le_of_hmLeRaw hA (by omega : 0 + k.1 ≤ r) hf_hm)
      let Ψ : ℝ × ℝ → ℝ := fun q => φ q.2 * trig q.1
      have hΨ_test : IsCylTest (N : ℝ) lo hi Ψ := by
        refine ⟨(hφ.1.comp contDiff_snd).mul (htrig_cd.comp contDiff_fst),
          fun q => by dsimp [Ψ]; rw [htrig_per], ?_⟩
        obtain ⟨δ, hδ, hs⟩ := hφ.2
        exact ⟨δ, hδ, fun q hq => by dsimp [Ψ]; rw [hs q.2 hq, zero_mul]⟩
      have hdxy_Ψ : ∀ q, dxyRaw 0 k.1 Ψ q = iteratedDeriv k.1 φ q.2 * trig q.1 := by
        intro q
        have hsp := (dxyRaw_split_y_gal (N := (N : ℝ)) (lo := lo) (hi := hi) 0 k.1 Ψ hΨ_test).1 q
        rw [hsp, dxyRaw_zero_zero]
        have h1 : (fun t => φ t * trig q.1) = fun t => trig q.1 * φ t := funext fun _ => mul_comm _ _
        rw [h1, iteratedDeriv_const_mul (trig q.1) (hφ.1.contDiffAt.of_le (by simp))]; ring
      have hΨ_lp := isCylTest_memLp hlo hΨ_test
      have hΨ_sq : ‖hΨ_lp.toLp Ψ‖ ^ 2 = (π * N) * ∫ y in symE lo hi, φ y ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hcongr : (∫ q, ⟪(hΨ_lp.toLp Ψ : ℝ × ℝ → ℝ) q, (hΨ_lp.toLp Ψ : ℝ × ℝ → ℝ) q⟫ ∂(cylMeas (N : ℝ) lo hi)) =
            ∫ q, Ψ q ^ 2 ∂(cylMeas (N : ℝ) lo hi) := by
          refine integral_congr_ae ?_
          filter_upwards [hΨ_lp.coeFn_toLp] with q hq; rw [hq]; simp [sq]
        rw [hcongr]
        change (∫ q, Ψ q ^ 2 ∂((volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict (symE lo hi)))) = _
        rw [MeasureTheory.integral_prod_symm _ hΨ_lp.integrable_sq]
        have hinner : ∀ y, (∫ x in Ioc (0 : ℝ) (2 * π * N), Ψ (x, y) ^ 2) = (π * N) * φ y ^ 2 := fun y => by
          rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)]
          have hrew : (fun x => Ψ (x, y) ^ 2) = fun x => φ y ^ 2 * trig x ^ 2 := funext fun _ => by dsimp [Ψ]; ring
          rw [hrew, intervalIntegral.integral_const_mul, htrig_sq]; ring
        simp_rw [hinner, integral_const_mul]
      have hΨ_norm : ‖hΨ_lp.toLp Ψ‖ = √(π * N) * √(∫ y in symE lo hi, φ y ^ 2) := by
        rw [← sqrt_sq (norm_nonneg _), hΨ_sq, sqrt_mul hpiN_pos.le]
      have hpair : ∫ q, f q * dxyRaw 0 k.1 Ψ q ∂(cylMeas (N : ℝ) lo hi) =
          (π * N) * ∫ y in symE lo hi, g y * iteratedDeriv k.1 φ y := by
        have hint_f : Integrable (fun q => f q * dxyRaw 0 k.1 Ψ q) (cylMeas (N : ℝ) lo hi) := by
          rw [hmeas_eq]
          exact (((hf_cont.mul (contDiff_dxyRaw 0 k.1 hΨ_test.1).continuous.continuousOn).mono
            (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
            (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
        change (∫ q, f q * dxyRaw 0 k.1 Ψ q ∂((volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict (symE lo hi)))) = _
        rw [MeasureTheory.integral_prod_symm _ hint_f]
        have hinner : ∀ y, (∫ x in Ioc (0 : ℝ) (2 * π * N), f (x, y) * dxyRaw 0 k.1 Ψ (x, y)) =
            (π * N) * (g y * iteratedDeriv k.1 φ y) := fun y => by
          rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)]
          have hrew : (fun x => f (x, y) * dxyRaw 0 k.1 Ψ (x, y)) =
              fun x => iteratedDeriv k.1 φ y * (f (x, y) * trig x) := funext fun x => by rw [hdxy_Ψ]; ring
          rw [hrew, intervalIntegral.integral_const_mul]
          dsimp [g]; field_simp [hpiN_pos.ne']
        simp_rw [hinner, integral_const_mul]
      have hinner_w : ∫ q, (w : ℝ × ℝ → ℝ) q * Ψ q ∂(cylMeas (N : ℝ) lo hi) = ⟪w, hΨ_lp.toLp Ψ⟫ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hΨ_lp.coeFn_toLp] with q hq
        rw [hq]; simp [mul_comm]
      have hcs : |(π * N) * ∫ y in symE lo hi, g y * iteratedDeriv k.1 φ y| ≤
          A * (√(π * N) * √(∫ y in symE lo hi, φ y ^ 2)) := by
        rw [← hpair, hw Ψ hΨ_test, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hinner_w, ← hΨ_norm]
        exact (abs_real_inner_le_norm w (hΨ_lp.toLp Ψ)).trans (mul_le_mul_of_nonneg_right hw_norm (norm_nonneg _))
      rw [abs_mul, abs_of_pos hpiN_pos] at hcs
      have hsq_piN : π * N = √(π * N) * √(π * N) := (mul_self_sqrt hpiN_pos.le).symm
      have hdiv := (le_div_iff₀' hpiN_pos).2 hcs
      refine hdiv.trans_eq ?_
      have hsq_r : π * N = √(π * N) ^ 2 := (sq_sqrt hpiN_pos.le).symm
      calc A * (√(π * N) * √(∫ y in symE lo hi, φ y ^ 2)) / (π * N)
          = A * (√(π * N) * √(∫ y in symE lo hi, φ y ^ 2)) / (√(π * N) ^ 2) := by rw [← hsq_r]
        _ = A / √(π * N) * √(∫ y in symE lo hi, φ y ^ 2) := by field_simp [(sqrt_pos.2 hpiN_pos).ne']
    obtain ⟨u, _, hu_pt, _⟩ := H1D.exists_of_weak_bounds hlo hlt r hg_cont
      (A := fun _ => A / √(π * N)) (fun _ => by positivity) hweak
    exact ⟨u, hu_pt hr⟩
  constructor
  · exact hmode_lift (fun x => cos ((n : ℝ) * x / N))
      (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const (N : ℝ)))
      (fun x => by
        have harg : (n : ℝ) * (x + 2 * π * N) / N = (n : ℝ) * x / N + (n : ℕ) * (2 * π) := by field_simp [hNpos.ne']
        rw [harg, Real.cos_add_nat_mul_two_pi])
      (by simpa [sq] using integral_cos_mul_cos N hN n n hn hn)
  · exact hmode_lift (fun x => sin ((n : ℝ) * x / N))
      (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const (N : ℝ)))
      (fun x => by
        have harg : (n : ℝ) * (x + 2 * π * N) / N = (n : ℝ) * x / N + (n : ℕ) * (2 * π) := by field_simp [hNpos.ne']
        rw [harg, Real.sin_add_nat_mul_two_pi])
      (by simpa [sq] using integral_sin_mul_sin N hN n n hn hn)

/-- Canonical Galerkin projection `f ↦ GalH lo hi N K r` lifting Fourier modes `n ∈ highFinset N K`
uniquely into `H1D lo hi r × H1D lo hi r` (returns `0` on modes that do not lie in `H1D`). -/
def galProj {lo hi : ℝ} (N K r : ℕ) (f : ℝ × ℝ → ℝ) : GalH lo hi N K r :=
  fun n =>
    (if h : ∃ u : H1D lo hi r, ∀ y ∈ symE lo hi, H1D.derivRep lo hi r u 0 y = cylModeC N f n.1 y
     then h.choose else 0,
     if h : ∃ v : H1D lo hi r, ∀ y ∈ symE lo hi, H1D.derivRep lo hi r v 0 y = cylModeS N f n.1 y
     then h.choose else 0)

lemma galProj_derivRep_zero {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf_cont : ContinuousOn f (univ ×ˢ symE lo hi)) (hf_hm : HmLeRaw (N : ℝ) lo hi r f A)
    (n : {n : ℕ // n ∈ highFinset N K}) {y : ℝ} (hy : y ∈ symE lo hi) :
    H1D.derivRep lo hi r (galProj N K r f n).1 0 y = cylModeC N f n.1 y ∧
    H1D.derivRep lo hi r (galProj N K r f n).2 0 y = cylModeS N f n.1 y := by
  obtain ⟨hc, hs⟩ := exists_H1D_of_cylMode hlo hlt hN hr (highFinset_pos hN n.2).1 hA hf_cont hf_hm
  unfold galProj
  simp only [hc, hs, ↓reduceDIte]
  exact ⟨hc.choose_spec y hy, hs.choose_spec y hy⟩

lemma galSynth_galProj {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf_cont : ContinuousOn f (univ ×ˢ symE lo hi)) (hf_hm : HmLeRaw (N : ℝ) lo hi r f A)
    {q : ℝ × ℝ} (hq : q.2 ∈ symE lo hi) :
    galSynth (lo := lo) (hi := hi) N K r (galProj (lo := lo) (hi := hi) N K r f) q =
      cylProj N (highFinset N K : Set ℕ) f q := by
  rw [galSynth_of_mem N K r (galProj N K r f) hq]
  unfold cylProj
  rw [tsum_eq_sum (s := highFinset N K) fun n hn => by simp [hn]]
  rw [← Finset.sum_attach (highFinset N K)]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hn1 : 1 ≤ n.1 := (highFinset_pos hN n.2).1
  have hn0 : n.1 ≠ 0 := by omega
  obtain ⟨h1, h2⟩ := galProj_derivRep_zero hlo hlt hN hr hA hf_cont hf_hm n hq
  simp only [Finset.mem_coe, n.2, ↓reduceIte, hn0, h1, h2]

lemma galProj_galSynth {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {N K r : ℕ}
    (hN : 1 ≤ N) (_hr : 1 ≤ r) (U : GalH lo hi N K r) :
    galProj N K r (galSynth N K r U) = U := by
  funext n
  have hn1 : 1 ≤ n.1 := (highFinset_pos hN n.2).1
  have hc_ex : ∃ u : H1D lo hi r, ∀ y ∈ symE lo hi, H1D.derivRep lo hi r u 0 y = cylModeC N (galSynth N K r U) n.1 y :=
    ⟨(U n).1, fun y hy => by rw [((galSynth_modes hN U hy).2 n.1 hn1).1]; simp [n.2]⟩
  have hs_ex : ∃ v : H1D lo hi r, ∀ y ∈ symE lo hi, H1D.derivRep lo hi r v 0 y = cylModeS N (galSynth N K r U) n.1 y :=
    ⟨(U n).2, fun y hy => by rw [((galSynth_modes hN U hy).2 n.1 hn1).2]; simp [n.2]⟩
  unfold galProj
  simp only [hc_ex, hs_ex, ↓reduceDIte]
  refine Prod.ext (H1D.eq_of_derivRep_zero_eq hlo hlt r fun y hy => ?_)
    (H1D.eq_of_derivRep_zero_eq hlo hlt r fun y hy => ?_)
  · rw [hc_ex.choose_spec y hy, ((galSynth_modes hN U hy).2 n.1 hn1).1]; simp [n.2]
  · rw [hs_ex.choose_spec y hy, ((galSynth_modes hN U hy).2 n.1 hn1).2]; simp [n.2]

lemma galProj_add {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) {f g : ℝ × ℝ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf_cont : ContinuousOn f (univ ×ˢ symE lo hi)) (hf_hm : HmLeRaw (N : ℝ) lo hi r f A)
    (hg_cont : ContinuousOn g (univ ×ˢ symE lo hi)) (hg_hm : HmLeRaw (N : ℝ) lo hi r g B) :
    galProj (lo := lo) (hi := hi) N K r (fun q => f q + g q) =
      galProj N K r f + galProj N K r g := by
  have hfg_int_f : IntegrableOn f (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
    ((hf_cont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hfg_int_g : IntegrableOn g (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
    ((hg_cont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hfg_hm := hmLeRaw_add hlo hA hB hfg_int_f hfg_int_g hf_hm hg_hm
  have hfg_cont : ContinuousOn (fun q => f q + g q) (univ ×ˢ symE lo hi) := hf_cont.add hg_cont
  funext n
  refine Prod.ext (H1D.eq_of_derivRep_zero_eq hlo hlt r fun y hy => ?_)
    (H1D.eq_of_derivRep_zero_eq hlo hlt r fun y hy => ?_)
  · rw [(galProj_derivRep_zero hlo hlt hN hr (by positivity) hfg_cont hfg_hm n hy).1]
    change _ = H1D.derivRep lo hi r ((galProj N K r f n).1 + (galProj N K r g n).1) 0 y
    rw [H1D.derivRep_add_pt hlo hlt r _ _ (by omega) hy,
      (galProj_derivRep_zero hlo hlt hN hr hA hf_cont hf_hm n hy).1,
      (galProj_derivRep_zero hlo hlt hN hr hB hg_cont hg_hm n hy).1]
    unfold cylModeC
    have hcf : Continuous (fun x => f (x, y) * cos ((n.1 : ℝ) * x / N)) :=
      (continuousOn_univ.1 (hf_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩)).mul (by fun_prop)
    have hcg : Continuous (fun x => g (x, y) * cos ((n.1 : ℝ) * x / N)) :=
      (continuousOn_univ.1 (hg_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩)).mul (by fun_prop)
    have hrew : (fun x => (f (x, y) + g (x, y)) * cos ((n.1 : ℝ) * x / N)) =
        fun x => f (x, y) * cos ((n.1 : ℝ) * x / N) + g (x, y) * cos ((n.1 : ℝ) * x / N) := funext fun _ => by ring
    rw [hrew, intervalIntegral.integral_add (hcf.intervalIntegrable _ _) (hcg.intervalIntegrable _ _)]; ring
  · rw [(galProj_derivRep_zero hlo hlt hN hr (by positivity) hfg_cont hfg_hm n hy).2]
    change _ = H1D.derivRep lo hi r ((galProj N K r f n).2 + (galProj N K r g n).2) 0 y
    rw [H1D.derivRep_add_pt hlo hlt r _ _ (by omega) hy,
      (galProj_derivRep_zero hlo hlt hN hr hA hf_cont hf_hm n hy).2,
      (galProj_derivRep_zero hlo hlt hN hr hB hg_cont hg_hm n hy).2]
    unfold cylModeS
    have hcf : Continuous (fun x => f (x, y) * sin ((n.1 : ℝ) * x / N)) :=
      (continuousOn_univ.1 (hf_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩)).mul (by fun_prop)
    have hcg : Continuous (fun x => g (x, y) * sin ((n.1 : ℝ) * x / N)) :=
      (continuousOn_univ.1 (hg_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩)).mul (by fun_prop)
    have hrew : (fun x => (f (x, y) + g (x, y)) * sin ((n.1 : ℝ) * x / N)) =
        fun x => f (x, y) * sin ((n.1 : ℝ) * x / N) + g (x, y) * sin ((n.1 : ℝ) * x / N) := funext fun _ => by ring
    rw [hrew, intervalIntegral.integral_add (hcf.intervalIntegrable _ _) (hcg.intervalIntegrable _ _)]; ring

lemma galProj_smul {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (c : ℝ) {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf_cont : ContinuousOn f (univ ×ˢ symE lo hi)) (hf_hm : HmLeRaw (N : ℝ) lo hi r f A) :
    galProj (lo := lo) (hi := hi) N K r (fun q => c * f q) = c • galProj N K r f := by
  have hcf_hm := hmLeRaw_smul c hA hf_hm
  have hcf_cont : ContinuousOn (fun q => c * f q) (univ ×ˢ symE lo hi) := continuousOn_const.mul hf_cont
  funext n
  refine Prod.ext (H1D.eq_of_derivRep_zero_eq hlo hlt r fun y hy => ?_)
    (H1D.eq_of_derivRep_zero_eq hlo hlt r fun y hy => ?_)
  · rw [(galProj_derivRep_zero hlo hlt hN hr (by positivity) hcf_cont hcf_hm n hy).1]
    change _ = H1D.derivRep lo hi r (c • (galProj N K r f n).1) 0 y
    rw [H1D.derivRep_smul_pt hlo r c _ (by omega) hy,
      (galProj_derivRep_zero hlo hlt hN hr hA hf_cont hf_hm n hy).1]
    unfold cylModeC
    have hrew : (fun x => c * f (x, y) * cos ((n.1 : ℝ) * x / N)) =
        fun x => c * (f (x, y) * cos ((n.1 : ℝ) * x / N)) := funext fun _ => by ring
    rw [hrew, intervalIntegral.integral_const_mul]; ring
  · rw [(galProj_derivRep_zero hlo hlt hN hr (by positivity) hcf_cont hcf_hm n hy).2]
    change _ = H1D.derivRep lo hi r (c • (galProj N K r f n).2) 0 y
    rw [H1D.derivRep_smul_pt hlo r c _ (by omega) hy,
      (galProj_derivRep_zero hlo hlt hN hr hA hf_cont hf_hm n hy).2]
    unfold cylModeS
    have hrew : (fun x => c * f (x, y) * sin ((n.1 : ℝ) * x / N)) =
        fun x => c * (f (x, y) * sin ((n.1 : ℝ) * x / N)) := funext fun _ => by ring
    rw [hrew, intervalIntegral.integral_const_mul]; ring

lemma galProj_inclCLM {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {N K r₁ r₂ : ℕ}
    (hN : 1 ≤ N) (hr₁ : 1 ≤ r₁) (hr : r₁ ≤ r₂) {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf_cont : ContinuousOn f (univ ×ˢ symE lo hi)) (hf_hm : HmLeRaw (N : ℝ) lo hi r₂ f A) :
    galInclCLM hlo hlt N K hr (galProj N K r₂ f) = galProj N K r₁ f := by
  have hf_hm1 := hmLeRaw_mono_order hr hf_hm
  funext n
  refine Prod.ext (H1D.eq_of_derivRep_zero_eq hlo hlt r₁ fun y hy => ?_)
    (H1D.eq_of_derivRep_zero_eq hlo hlt r₁ fun y hy => ?_)
  · change H1D.derivRep lo hi r₁ (H1D.inclCLM hlo hlt hr (galProj N K r₂ f n).1) 0 y = _
    rw [(H1D.inclCLM_derivRep hlo hlt hr _ 0 (Nat.zero_le _)).2 (by omega) y hy,
      (galProj_derivRep_zero hlo hlt hN (by omega) hA hf_cont hf_hm n hy).1,
      (galProj_derivRep_zero hlo hlt hN hr₁ hA hf_cont hf_hm1 n hy).1]
  · change H1D.derivRep lo hi r₁ (H1D.inclCLM hlo hlt hr (galProj N K r₂ f n).2) 0 y = _
    rw [(H1D.inclCLM_derivRep hlo hlt hr _ 0 (Nat.zero_le _)).2 (by omega) y hy,
      (galProj_derivRep_zero hlo hlt hN (by omega) hA hf_cont hf_hm n hy).2,
      (galProj_derivRep_zero hlo hlt hN hr₁ hA hf_cont hf_hm1 n hy).2]

/-- **Exact Parseval bound on `galProj`** (period-uniform and `K`-uniform!):
for every `(i, j)` with `i + j ≤ r`, the Parseval `L²` sum of `(n/N)^i ∂_y^j (galProj f)_n` is `≤ A²`. -/
theorem galProj_parseval_le {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf_cont : ContinuousOn f (univ ×ˢ symE lo hi)) (hf_hm : HmLeRaw (N : ℝ) lo hi r f A)
    {i j : ℕ} (hij : i + j ≤ r) :
    π * N * ∑ n : {n : ℕ // n ∈ highFinset N K},
      ((n.1 : ℝ) / N) ^ (2 * i) *
        (‖H1D.derivL2CLM hlo hlt r j (galProj N K r f n).1‖ ^ 2 +
         ‖H1D.derivL2CLM hlo hlt r j (galProj N K r f n).2‖ ^ 2) ≤ A ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hmeas_eq : cylMeas (N : ℝ) lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hf_int : IntegrableOn f (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
    ((hf_cont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  -- `weakL2Raw i j (cylProj (highFinset N K) f) ≤ ofReal A` via `weakL2Raw_cylProj_finite_bernstein` with `d = 0`!
  have hS_bd : ∀ n ∈ (highFinset N K : Set ℕ), (n : ℝ) / N ≤ (K : ℝ) / N := fun n hn =>
    div_le_div_of_nonneg_right (Nat.cast_le.2 (mem_highFinset.1 hn).1) hNpos.le
  have hproj_weak : weakL2Raw (N : ℝ) lo hi i j (cylProj N (highFinset N K : Set ℕ) f) ≤ ENNReal.ofReal A := by
    have h1 := weakL2Raw_cylProj_finite_bernstein hN hlo (R := (K : ℝ) / N) (by positivity) hA hS_bd hf_int 0
      (weakL2Raw_le_of_hmLeRaw hA hij hf_hm)
    simpa using h1
  -- Identify `cylProj (highFinset N K) f` with `galSynth (galProj f)` on `cylMeas`!
  have hweak_eq : weakL2Raw (N : ℝ) lo hi i j
      (galSynth (lo := lo) (hi := hi) N K r (galProj (lo := lo) (hi := hi) N K r f)) =
      weakL2Raw (N : ℝ) lo hi i j (cylProj N (highFinset N K : Set ℕ) f) := by
    unfold weakL2Raw
    refine iSup_congr fun ψ => ?_
    congr 2
    refine integral_congr_ae ?_
    have hae_cyl : ∀ᵐ q ∂(cylMeas (N : ℝ) lo hi), q.2 ∈ symE lo hi := by
      rw [hmeas_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq; exact hq.2
    filter_upwards [hae_cyl] with q hq
    rw [galSynth_galProj hlo hlt hN hr hA hf_cont hf_hm hq]
  obtain ⟨W, hW_weak, hW_sq⟩ := galSynth_hasWeakDxy_parseval hlo hlt hN hr (galProj N K r f) i j (by omega)
  have hU_int : IntegrableOn (galSynth N K r (galProj N K r f)) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
    (((continuousOn_galSynth hlo hlt N K hr (galProj N K r f)).mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hW_le : ‖W‖ ≤ A :=
    norm_le_of_hasWeakDxy_weakL2Raw hNpos hlo hlt hA hU_int hW_weak (hweak_eq ▸ hproj_weak)
  rw [← hW_sq]
  exact pow_le_pow_left₀ (norm_nonneg W) hW_le 2

/-- Uniform `GalH` norm bound on `galProj` in terms of `A` (with `C(lo, hi, r)` independent of `N, K`). -/
lemma exists_galProj_norm_bound {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {r : ℕ} (hr : 1 ≤ r) :
    ∃ C > 0, ∀ {N K : ℕ}, 1 ≤ N → ∀ {f : ℝ × ℝ → ℝ} {A : ℝ}, 0 ≤ A →
      ContinuousOn f (univ ×ˢ symE lo hi) → HmLeRaw (N : ℝ) lo hi r f A →
      ‖galProj (lo := lo) (hi := hi) N K r f‖ ≤ C * A / √(π * N) := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := H1D.norm_le_sum_derivL2 hlo hlt r
  set C : ℝ := (C₁ + 1) * ((r + 1 : ℕ) : ℝ)
  refine ⟨C, by positivity, fun {N K} hN {f A} hA hf_cont hf_hm => ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hpiN_pos : 0 < π * N := by positivity
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro n
  have hcomp : ∀ u : H1D lo hi r, (∀ j : Fin (r + 1), ‖H1D.derivL2CLM hlo hlt r j.1 u‖ ≤ A / √(π * N)) →
      ‖u‖ ≤ C * A / √(π * N) := fun u hu => by
    calc ‖u‖ ≤ C₁ * ∑ j : Fin (r + 1), ‖H1D.derivL2CLM hlo hlt r j.1 u‖ := hC₁ u
      _ ≤ (C₁ + 1) * ∑ _j : Fin (r + 1), (A / √(π * N)) :=
          mul_le_mul (by linarith) (Finset.sum_le_sum fun j _ => hu j)
            (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = C * A / √(π * N) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; dsimp [C]; ring
  have hj_bd : ∀ j : Fin (r + 1),
      ‖H1D.derivL2CLM hlo hlt r j.1 (galProj N K r f n).1‖ ≤ A / √(π * N) ∧
      ‖H1D.derivL2CLM hlo hlt r j.1 (galProj N K r f n).2‖ ≤ A / √(π * N) := fun j => by
    have hpar := galProj_parseval_le hlo hlt hN hr (K := K) hA hf_cont hf_hm (i := 0) (j := j.1) (by omega)
    have hsingle : (‖H1D.derivL2CLM hlo hlt r j.1 (galProj N K r f n).1‖ ^ 2 +
        ‖H1D.derivL2CLM hlo hlt r j.1 (galProj N K r f n).2‖ ^ 2) ≤
        ∑ m : {m : ℕ // m ∈ highFinset N K}, ((m.1 : ℝ) / N) ^ (2 * 0) *
          (‖H1D.derivL2CLM hlo hlt r j.1 (galProj N K r f m).1‖ ^ 2 +
           ‖H1D.derivL2CLM hlo hlt r j.1 (galProj N K r f m).2‖ ^ 2) := by
      have hterm := Finset.single_le_sum (f := fun m : {m : ℕ // m ∈ highFinset N K} =>
          ((m.1 : ℝ) / N) ^ (2 * 0) *
            (‖H1D.derivL2CLM hlo hlt r j.1 (galProj N K r f m).1‖ ^ 2 +
             ‖H1D.derivL2CLM hlo hlt r j.1 (galProj N K r f m).2‖ ^ 2))
        (fun _ _ => by positivity) (Finset.mem_univ n)
      simpa using hterm
    have hsq_sum : (π * N) * (‖H1D.derivL2CLM hlo hlt r j.1 (galProj N K r f n).1‖ ^ 2 +
        ‖H1D.derivL2CLM hlo hlt r j.1 (galProj N K r f n).2‖ ^ 2) ≤ A ^ 2 :=
      (mul_le_mul_of_nonneg_left hsingle hpiN_pos.le).trans hpar
    have h1_sq : ‖H1D.derivL2CLM hlo hlt r j.1 (galProj N K r f n).1‖ ^ 2 ≤ (A / √(π * N)) ^ 2 := by
      rw [div_pow, sq_sqrt hpiN_pos.le, le_div_iff₀ hpiN_pos]
      nlinarith [sq_nonneg ‖H1D.derivL2CLM hlo hlt r j.1 (galProj N K r f n).2‖]
    have h2_sq : ‖H1D.derivL2CLM hlo hlt r j.1 (galProj N K r f n).2‖ ^ 2 ≤ (A / √(π * N)) ^ 2 := by
      rw [div_pow, sq_sqrt hpiN_pos.le, le_div_iff₀ hpiN_pos]
      nlinarith [sq_nonneg ‖H1D.derivL2CLM hlo hlt r j.1 (galProj N K r f n).1‖]
    have hdiv_nn : 0 ≤ A / √(π * N) := by positivity
    exact ⟨by nlinarith [norm_nonneg (H1D.derivL2CLM hlo hlt r j.1 (galProj N K r f n).1)],
      by nlinarith [norm_nonneg (H1D.derivL2CLM hlo hlt r j.1 (galProj N K r f n).2)]⟩
  rw [Prod.norm_def]
  exact max_le (hcomp _ fun j => (hj_bd j).1) (hcomp _ fun j => (hj_bd j).2)

/-- **Carathéodory measurability of `s ↦ galProj N K r (f s)`** from pointwise measurability of `f`. -/
theorem aestronglyMeasurable_galProj {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) {I : Set ℝ} (hI : MeasurableSet I) {f : ℝ → ℝ × ℝ → ℝ}
    (hf_hm : ∀ s ∈ I, ∃ A ≥ 0, ContinuousOn (f s) (univ ×ˢ symE lo hi) ∧ HmLeRaw (N : ℝ) lo hi r (f s) A)
    (hf_meas : ∀ q : ℝ × ℝ, q.2 ∈ symE lo hi → AEStronglyMeasurable (fun s => f s q) (volume.restrict I)) :
    AEStronglyMeasurable (fun s => galProj (lo := lo) (hi := hi) N K r (f s)) (volume.restrict I) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  refine aestronglyMeasurable_finPi fun n => ?_
  refine (aestronglyMeasurable_H1D_of_pointwise hlo hlt hr hI fun y hy => ?_).prodMk
    (aestronglyMeasurable_H1D_of_pointwise hlo hlt hr hI fun y hy => ?_)
  · have hcongr : (fun s => H1D.derivRep lo hi r (galProj N K r (f s) n).1 0 y) =ᵐ[volume.restrict I]
        fun s => cylModeC N (f s) n.1 y := by
      filter_upwards [ae_restrict_mem hI] with s hs
      obtain ⟨A, hA, hc, hhm⟩ := hf_hm s hs
      exact (galProj_derivRep_zero hlo hlt hN hr hA hc hhm n hy).1
    refine AEStronglyMeasurable.congr ?_ hcongr.symm
    unfold cylModeC
    refine (aestronglyMeasurable_intervalIntegral_of_caratheodory (by positivity : (0 : ℝ) ≤ 2 * π * N) hI
      (fun s hs => ?_) (fun x _ => (hf_meas (x, y) hy).mul aestronglyMeasurable_const)).const_mul _
    obtain ⟨_, _, hc, _⟩ := hf_hm s hs
    exact (hc.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).mul
      (by fun_prop : Continuous _).continuousOn
  · have hcongr : (fun s => H1D.derivRep lo hi r (galProj N K r (f s) n).2 0 y) =ᵐ[volume.restrict I]
        fun s => cylModeS N (f s) n.1 y := by
      filter_upwards [ae_restrict_mem hI] with s hs
      obtain ⟨A, hA, hc, hhm⟩ := hf_hm s hs
      exact (galProj_derivRep_zero hlo hlt hN hr hA hc hhm n hy).2
    refine AEStronglyMeasurable.congr ?_ hcongr.symm
    unfold cylModeS
    refine (aestronglyMeasurable_intervalIntegral_of_caratheodory (by positivity : (0 : ℝ) ≤ 2 * π * N) hI
      (fun s hs => ?_) (fun x _ => (hf_meas (x, y) hy).mul aestronglyMeasurable_const)).const_mul _
    obtain ⟨_, _, hc, _⟩ := hf_hm s hs
    exact (hc.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).mul
      (by fun_prop : Continuous _).continuousOn

/-! ### Part 4: Galerkin flat operator, perturbation operator, and canonical mild ODE solution -/

/-- Modewise flat linearized graph operator `galFlatOp` on `GalH S.P.lo S.P.hi N K r`. -/
def galFlatOp {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (N K r : ℕ) (hN : 1 ≤ N)
    {lam : ℝ} (hlam : 0 < lam) (B : ℝ) :
    GalH S.P.lo S.P.hi N K r →L[ℝ] GalH S.P.lo S.P.hi N K r :=
  ContinuousLinearMap.pi fun n =>
    have hκ : 0 < lam * (n.1 : ℝ) / N := by
      have hn1 : 1 ≤ n.1 := (highFinset_pos hN n.2).1
      positivity
    (graphOpPair hS r hκ B).comp (ContinuousLinearMap.proj n)

lemma galFlatOp_apply {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (N K r : ℕ) (hN : 1 ≤ N)
    {lam : ℝ} (hlam : 0 < lam) (B : ℝ) (U : GalH S.P.lo S.P.hi N K r)
    (n : {n : ℕ // n ∈ highFinset N K}) :
    galFlatOp hS N K r hN hlam B U n =
      graphOpPair hS r (show 0 < lam * (n.1 : ℝ) / N by
        have := (highFinset_pos hN n.2).1; positivity) B (U n) := rfl

lemma galFlatOp_inclCLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (N K : ℕ) (hN : 1 ≤ N)
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {lam : ℝ} (hlam : 0 < lam) (B : ℝ) (U : GalH S.P.lo S.P.hi N K r₂) :
    galInclCLM hS.strip.lo_pos hS.strip.lo_lt_hi N K hr (galFlatOp hS N K r₂ hN hlam B U) =
      galFlatOp hS N K r₁ hN hlam B (galInclCLM hS.strip.lo_pos hS.strip.lo_lt_hi N K hr U) := by
  funext n
  have hκ : 0 < lam * (n.1 : ℝ) / N := by have := (highFinset_pos hN n.2).1; positivity
  exact graphOpPair_inclCLM hS hr hκ B (U n)

/-- Exact identity `flatL ϱ S.P lam B (galSynth U) q = galSynth (galFlatOp U) q` for all `q.2 ∈ S.P.E`! -/
theorem flatL_galSynth (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N K r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) {lam : ℝ} (hlam : 0 < lam) (B : ℝ)
    (U : GalH S.P.lo S.P.hi N K r) {q : ℝ × ℝ} (hq : q.2 ∈ S.P.E) :
    flatL ϱ S.P lam B (galSynth N K r U) q =
      galSynth N K r (galFlatOp hS N K r hN hlam B U) q := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  have hp_cd := profileP_contDiff hS.strip
  have hp_z := profileP_zero_outside hS.strip
  let a : ℕ → ℝ → ℝ := fun n y =>
    if y ∈ symE S.P.lo S.P.hi then
      (if hn : n ∈ highFinset N K then H1D.derivRep S.P.lo S.P.hi r (U ⟨n, hn⟩).1 0 y else 0)
    else 0
  let b : ℕ → ℝ → ℝ := fun n y =>
    if y ∈ symE S.P.lo S.P.hi then
      (if hn : n ∈ highFinset N K then H1D.derivRep S.P.lo S.P.hi r (U ⟨n, hn⟩).2 0 y else 0)
    else 0
  have hZ_eq : galSynth N K r U = fun p => (0 : ℝ) + ∑ n ∈ Finset.Icc 1 K,
      (a n p.2 * cos ((n : ℝ) * p.1 / N) + b n p.2 * sin ((n : ℝ) * p.1 / N)) := by
    ext p
    rw [zero_add]
    unfold galSynth
    split_ifs with hp
    · have hsub : highFinset N K ⊆ Finset.Icc 1 K := fun n hn =>
        Finset.mem_Icc.2 ⟨(highFinset_pos hN hn).1, (highFinset_pos hN hn).2.1⟩
      symm
      rw [← Finset.sum_subset hsub (fun n _ hn => by simp [a, b, hp, hn]),
        ← Finset.sum_attach (highFinset N K)]
      refine Finset.sum_congr rfl fun n _ => by simp [a, b, hp, n.2]
    · exact (Finset.sum_eq_zero fun n _ => by simp [a, b, hp]).symm
  rw [hZ_eq]
  have ha_lp : ∀ n ∈ Finset.Icc 1 K, MemLp (a n) 2 (volume.restrict S.P.E) := fun n _ => by
    by_cases hn : n ∈ highFinset N K
    · refine (H1D.derivRep_memLp hlo hlt r (U ⟨n, hn⟩).1 0 (Nat.zero_le r)).ae_eq ?_
      filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
      simp [a, hy, hn]
    · have heq : a n = (0 : ℝ → ℝ) := funext fun y => by dsimp [a]; split_ifs <;> simp
      rw [heq]; exact MemLp.zero
  have hb_lp : ∀ n ∈ Finset.Icc 1 K, MemLp (b n) 2 (volume.restrict S.P.E) := fun n _ => by
    by_cases hn : n ∈ highFinset N K
    · refine (H1D.derivRep_memLp hlo hlt r (U ⟨n, hn⟩).2 0 (Nat.zero_le r)).ae_eq ?_
      filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
      simp [b, hy, hn]
    · have heq : b n = (0 : ℝ → ℝ) := funext fun y => by dsimp [b]; split_ifs <;> simp
      rw [heq]; exact MemLp.zero
  rw [flatL_finset_trigSum ϱ hS hlam B hN K (fun _ : ℝ => (0 : ℝ)) a b
    (MemLp.zero (p := 2) (μ := volume.restrict S.P.E)) ha_lp hb_lp q hq]
  have hsingle_pt : ∀ {κ : ℝ} (hκ : 0 < κ) (u : H1D S.P.lo S.P.hi r),
      H1D.derivRep S.P.lo S.P.hi r (graphOpSingle hS r hκ B u) 0 q.2 =
        S.UB B q.2 * H1D.derivRep S.P.lo S.P.hi r u 0 q.2 -
        ∫ y' in S.P.E, gker κ (q.2 - y') * (S.P.p y' * H1D.derivRep S.P.lo S.P.hi r u 0 y') := by
    intro κ hκ u
    have hsub_u : graphOpSingle hS r hκ B u =
        H1D.mulSmoothCLM hlo hlt r (S.UB B) (stripUB_contDiff hS B) u +
        (-1 : ℝ) • gkerConvH1D hlo hlt r hκ S.P.p hp_cd u := by
      unfold graphOpSingle; simp [sub_eq_add_neg]
    rw [hsub_u, H1D.derivRep_add_pt hlo hlt r _ _ (by omega) hq,
      H1D.derivRep_smul_pt hlo r (-1) _ (by omega) hq,
      (H1D.mulSmoothCLM_derivRep hlo hlt r (S.UB B) (stripUB_contDiff hS B) u 0 (Nat.zero_le r)).2 (by omega) q.2 hq,
      (gkerConvH1D_derivRep hlo hlt r hκ S.P.p hp_cd hp_z u 0 (Nat.zero_le r)).2 (by omega) q.2 hq]
    simp only [Nat.zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, Nat.sub_self,
      iteratedDeriv_zero, one_mul, neg_one_mul, ← sub_eq_add_neg]
    congr 1
    refine setIntegral_congr_fun (measurableSet_symE hlo) fun y' hy' => ?_
    rw [(H1D.mulSmoothCLM_derivRep hlo hlt r S.P.p hp_cd u 0 (Nat.zero_le r)).2 (by omega) y' hy']
    simp only [Nat.zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, Nat.sub_self,
      iteratedDeriv_zero, one_mul]
    rfl
  have hsub : highFinset N K ⊆ Finset.Icc 1 K := fun n hn =>
    Finset.mem_Icc.2 ⟨(highFinset_pos hN hn).1, (highFinset_pos hN hn).2.1⟩
  rw [← Finset.sum_subset hsub (fun n _ hn => by
    have ha0 : ∀ y, a n y = 0 := fun y => by dsimp [a]; split_ifs <;> simp
    have hb0 : ∀ y, b n y = 0 := fun y => by dsimp [b]; split_ifs <;> simp
    simp [ha0, hb0])]
  rw [galSynth_of_mem N K r (galFlatOp hS N K r hN hlam B U) hq]
  rw [← Finset.sum_attach (highFinset N K)]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hκ : 0 < lam * (n.1 : ℝ) / N := by have := (highFinset_pos hN n.2).1; positivity
  rw [galFlatOp_apply, graphOpPair_apply]
  have hneg_smul : -((lam * (n.1 : ℝ) / N) • graphOpSingle hS r hκ B (U n).2) =
      (-(lam * (n.1 : ℝ) / N)) • graphOpSingle hS r hκ B (U n).2 := (neg_smul _ _).symm
  rw [hneg_smul, H1D.derivRep_smul_pt hlo r _ _ (by omega) hq,
    H1D.derivRep_smul_pt hlo r _ _ (by omega) hq,
    hsingle_pt hκ (U n).1, hsingle_pt hκ (U n).2]
  have ha_eq : ∀ y ∈ symE S.P.lo S.P.hi, a n.1 y = H1D.derivRep S.P.lo S.P.hi r (U n).1 0 y :=
    fun y hy => by simp [a, hy, n.2]
  have hb_eq : ∀ y ∈ symE S.P.lo S.P.hi, b n.1 y = H1D.derivRep S.P.lo S.P.hi r (U n).2 0 y :=
    fun y hy => by simp [b, hy, n.2]
  have hint_a : (∫ y' in S.P.E, gker (lam * (n.1 : ℝ) / N) (q.2 - y') * (S.P.p y' * a n.1 y')) =
      ∫ y' in S.P.E, gker (lam * (n.1 : ℝ) / N) (q.2 - y') * (S.P.p y' * H1D.derivRep S.P.lo S.P.hi r (U n).1 0 y') :=
    setIntegral_congr_fun (measurableSet_symE hlo) fun y' hy' => by rw [ha_eq y' hy']
  have hint_b : (∫ y' in S.P.E, gker (lam * (n.1 : ℝ) / N) (q.2 - y') * (S.P.p y' * b n.1 y')) =
      ∫ y' in S.P.E, gker (lam * (n.1 : ℝ) / N) (q.2 - y') * (S.P.p y' * H1D.derivRep S.P.lo S.P.hi r (U n).2 0 y') :=
    setIntegral_congr_fun (measurableSet_symE hlo) fun y' hy' => by rw [hb_eq y' hy']
  rw [ha_eq q.2 hq, hb_eq q.2 hq, hint_a, hint_b]
  ring

/-- Norm bound and SOT-measurability of `galFlatOp` on `Icc s₀ s_e`. -/
lemma galFlatOp_norm_and_sot {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (N K r : ℕ) (hN : 1 ≤ N)
    {s₀ s_e : ℝ} (_hs : s₀ ≤ s_e) {lam B : ℝ → ℝ}
    (hlam_cont : ContinuousOn lam (Icc s₀ s_e)) (hB_cont : ContinuousOn B (Icc s₀ s_e))
    (hlam_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s) :
    ∃ M_flat ≥ 0,
      (∀ s ∈ Icc s₀ s_e, ‖(if h : 0 < lam s then galFlatOp hS N K r hN h (B s) else 0)‖ ≤ M_flat) ∧
      (∀ U : GalH S.P.lo S.P.hi N K r,
        AEStronglyMeasurable (fun s => (if h : 0 < lam s then galFlatOp hS N K r hN h (B s) else 0) U)
          (volume.restrict (Icc s₀ s_e))) := by
  obtain ⟨C_op, hCop_nn, hCop⟩ := graphOpPair_opNorm_le hS r
  obtain ⟨Mlam, hMlam⟩ := isCompact_Icc.exists_bound_of_continuousOn hlam_cont
  obtain ⟨MB, hMB⟩ := isCompact_Icc.exists_bound_of_continuousOn hB_cont
  set M_flat : ℝ := C_op * (max Mlam 0 * (K : ℝ) / N * (1 + max MB 0) + 1)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  refine ⟨M_flat, by positivity, fun s hs_mem => ?_, fun U => ?_⟩
  · have hl : 0 < lam s := hlam_pos s hs_mem
    simp only [hl, ↓reduceDIte]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun U => ?_
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro n
    rw [galFlatOp_apply]
    have hκ : 0 < lam s * (n.1 : ℝ) / N := by have := (highFinset_pos hN n.2).1; positivity
    have h1 := ContinuousLinearMap.le_opNorm (graphOpPair hS r hκ (B s)) (U n)
    have h2 := hCop hκ (B s)
    have hlam_le : lam s ≤ max Mlam 0 :=
      (le_abs_self _).trans ((show |lam s| ≤ Mlam by simpa [Real.norm_eq_abs] using hMlam s hs_mem).trans (le_max_left _ _))
    have hB_le : |B s| ≤ max MB 0 :=
      (show |B s| ≤ MB by simpa [Real.norm_eq_abs] using hMB s hs_mem).trans (le_max_left _ _)
    have hκ_le : lam s * (n.1 : ℝ) / N ≤ max Mlam 0 * (K : ℝ) / N := by
      refine div_le_div_of_nonneg_right ?_ hNpos.le
      exact mul_le_mul hlam_le (Nat.cast_le.2 (mem_highFinset.1 n.2).1) (Nat.cast_nonneg _) (le_max_right _ _)
    have hfac : C_op * (lam s * (n.1 : ℝ) / N * (1 + |B s|) + 1) ≤ M_flat := by
      dsimp [M_flat]
      gcongr
    exact h1.trans (mul_le_mul (h2.trans hfac) (norm_le_pi_norm U n) (norm_nonneg _) (by positivity))
  · refine aestronglyMeasurable_finPi fun n => ?_
    have hκ_cont : ContinuousOn (fun s => lam s * (n.1 : ℝ) / N) (Icc s₀ s_e) :=
      (hlam_cont.mul continuousOn_const).div_const (N : ℝ)
    have hκ_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s * (n.1 : ℝ) / N := fun s hs_m => by
      have := hlam_pos s hs_m; have := (highFinset_pos hN n.2).1; positivity
    have hcont_op := continuousOn_graphOpPair hS r hκ_cont hB_cont hκ_pos
    have hcont_val : ContinuousOn (fun s => (if h : 0 < lam s * (n.1 : ℝ) / N then
        graphOpPair hS r h (B s) else 0) (U n)) (Icc s₀ s_e) :=
      (ContinuousLinearMap.apply ℝ _ (U n)).continuous.comp_continuousOn hcont_op
    refine (hcont_val.aestronglyMeasurable measurableSet_Icc).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs_m
    have hl : 0 < lam s := hlam_pos s hs_m
    have hκ : 0 < lam s * (n.1 : ℝ) / N := hκ_pos s hs_m
    simp only [hl, hκ, ↓reduceDIte, galFlatOp_apply]

/-- Raw perturbation hypotheses at order `r` (`3 ≤ r`), directly satisfied by `EarlyPert.OK` at `r ∈ {m-1, m}`. -/
structure RawPertOK (lo hi : ℝ) (N r : ℕ) (I : Set ℝ) (ε : ℝ)
    (csm cr : ℝ → ℝ × ℝ → ℝ) (R : ℝ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) : Prop where
  ε_nn : 0 ≤ ε
  csm_per : ∀ s ∈ I, PerXRaw (N : ℝ) (csm s)
  csm_cd : ∀ s ∈ I, ContDiffOn ℝ (r : ℕ) (csm s) (univ ×ˢ symE lo hi)
  csm_bd : ∀ s ∈ I, ∀ k ≤ r, ∀ q ∈ univ ×ˢ symE lo hi,
    ‖iteratedFDerivWithin ℝ k (csm s) (univ ×ˢ symE lo hi) q‖ ≤ ε
  cr_per : ∀ s ∈ I, PerXRaw (N : ℝ) (cr s)
  cr_cont : ∀ s ∈ I, ContinuousOn (cr s) (univ ×ˢ symE lo hi)
  cr_hm : ∀ s ∈ I, HmLeRaw (N : ℝ) lo hi r (cr s) ε
  R_lin : ∀ s ∈ I, ∀ (f g : ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ), q.2 ∈ symE lo hi →
    R s (fun p => f p + t * g p) q = R s f q + t * R s g q
  R_bd : ∀ s ∈ I, ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), 0 ≤ A → PerXRaw (N : ℝ) f →
    ContinuousOn f (univ ×ˢ symE lo hi) → HmLeRaw (N : ℝ) lo hi r f A →
    PerXRaw (N : ℝ) (R s f) ∧ ContinuousOn (R s f) (univ ×ˢ symE lo hi) ∧ HmLeRaw (N : ℝ) lo hi r (R s f) (ε * A)
  meas : ∀ q : ℝ × ℝ, q.2 ∈ symE lo hi →
    AEStronglyMeasurable (fun s => csm s q) (volume.restrict I) ∧
    AEStronglyMeasurable (fun s => cr s q) (volume.restrict I) ∧
    ∀ f : ℝ × ℝ → ℝ, AEStronglyMeasurable (fun s => R s f q) (volume.restrict I)

/-- `HmLeRaw` bound on `galSynth U` in terms of `‖U‖` (at fixed `N, K, r`). -/
lemma exists_galSynth_hmLeRaw_bound {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) :
    ∃ C_s ≥ 0, ∀ U : GalH lo hi N K r,
      HmLeRaw (N : ℝ) lo hi r (galSynth N K r U) (C_s * ‖U‖) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hbd_j : ∀ j : Fin (r + 1), ∃ B_j ≥ 0, ∀ u : H1D lo hi r, ‖H1D.derivL2CLM hlo hlt r j.1 u‖ ≤ B_j * ‖u‖ :=
    fun j => ⟨‖H1D.derivL2CLM hlo hlt r j.1‖, norm_nonneg _, fun u => ContinuousLinearMap.le_opNorm _ u⟩
  choose B_j hBj_nn hBj using hbd_j
  set Bmax : ℝ := ∑ j : Fin (r + 1), B_j j
  have hBmax_nn : 0 ≤ Bmax := Finset.sum_nonneg fun j _ => hBj_nn j
  set Rmax : ℝ := max ((K : ℝ) / N) 1
  set C₀ : ℝ := √(π * N * (highFinset N K).card * 2) * Rmax ^ r * Bmax
  set C_s : ℝ := ((r + 1 : ℕ) : ℝ) * C₀
  refine ⟨C_s, by positivity, fun U => ?_⟩
  have hmeas_eq : cylMeas (N : ℝ) lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hU_int : Integrable (galSynth N K r U) (cylMeas (N : ℝ) lo hi) := by
    rw [hmeas_eq]
    exact (((continuousOn_galSynth hlo hlt N K hr U).mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hrew : C_s * ‖U‖ = ((r + 1 : ℕ) : ℝ) * (C₀ * ‖U‖) := by dsimp [C_s]; ring
  rw [hrew]
  refine hmLeRaw_of_forall_weakL2Raw (by positivity) hU_int fun i j hij => ?_
  obtain ⟨W, hW_weak, hW_sq⟩ := galSynth_hasWeakDxy_parseval hlo hlt hN hr U i j (by omega)
  refine (weakL2Raw_le_of_hasWeakDxy hlo hW_weak).trans (ENNReal.ofReal_le_ofReal ?_)
  have hBj_le : B_j ⟨j, by omega⟩ ≤ Bmax :=
    Finset.single_le_sum (fun k _ => hBj_nn k) (Finset.mem_univ _)
  have hW_sq_le : ‖W‖ ^ 2 ≤ (C₀ * ‖U‖) ^ 2 := by
    rw [hW_sq]
    have hterm_le : ∀ n : {n : ℕ // n ∈ highFinset N K},
        ((n.1 : ℝ) / N) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt r j (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (U n).2‖ ^ 2) ≤
        2 * (Rmax ^ r * Bmax * ‖U‖) ^ 2 := fun n => by
      have hnK : (n.1 : ℝ) / N ≤ Rmax :=
        (div_le_div_of_nonneg_right (Nat.cast_le.2 (mem_highFinset.1 n.2).1) hNpos.le).trans (le_max_left _ _)
      have hpow : ((n.1 : ℝ) / N) ^ (2 * i) ≤ (Rmax ^ r) ^ 2 := by
        rw [← pow_mul, mul_comm r 2]
        exact (pow_le_pow_left₀ (by positivity) hnK (2 * i)).trans
          (pow_le_pow_right₀ (le_max_right _ _) (by omega))
      have h1 : ‖H1D.derivL2CLM hlo hlt r j (U n).1‖ ≤ Bmax * ‖U‖ :=
        (hBj ⟨j, by omega⟩ (U n).1).trans (mul_le_mul hBj_le ((norm_fst_le (U n)).trans (norm_le_pi_norm U n)) (norm_nonneg _) hBmax_nn)
      have h2 : ‖H1D.derivL2CLM hlo hlt r j (U n).2‖ ≤ Bmax * ‖U‖ :=
        (hBj ⟨j, by omega⟩ (U n).2).trans (mul_le_mul hBj_le ((norm_snd_le (U n)).trans (norm_le_pi_norm U n)) (norm_nonneg _) hBmax_nn)
      have hsum2 : ‖H1D.derivL2CLM hlo hlt r j (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (U n).2‖ ^ 2 ≤
          2 * (Bmax * ‖U‖) ^ 2 := by
        have s1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        have s2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        linarith
      calc ((n.1 : ℝ) / N) ^ (2 * i) *
            (‖H1D.derivL2CLM hlo hlt r j (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (U n).2‖ ^ 2)
          ≤ (Rmax ^ r) ^ 2 * (2 * (Bmax * ‖U‖) ^ 2) := mul_le_mul hpow hsum2 (by positivity) (by positivity)
        _ = 2 * (Rmax ^ r * Bmax * ‖U‖) ^ 2 := by ring
    have hcard : (Finset.univ : Finset {n : ℕ // n ∈ highFinset N K}).card = (highFinset N K).card := by
      simp
    calc π * N * ∑ n : {n : ℕ // n ∈ highFinset N K},
            ((n.1 : ℝ) / N) ^ (2 * i) *
              (‖H1D.derivL2CLM hlo hlt r j (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (U n).2‖ ^ 2)
        ≤ π * N * ∑ _n : {n : ℕ // n ∈ highFinset N K}, (2 * (Rmax ^ r * Bmax * ‖U‖) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hterm_le n) (by positivity)
      _ = (π * N * (highFinset N K).card * 2) * (Rmax ^ r * Bmax * ‖U‖) ^ 2 := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
      _ = (C₀ * ‖U‖) ^ 2 := by
          dsimp [C₀]
          simp only [mul_pow, sq_sqrt (by positivity : (0 : ℝ) ≤ π * N * (highFinset N K).card * 2)]
          ring
  nlinarith [norm_nonneg W, show 0 ≤ C₀ * ‖U‖ by positivity]

/-- Construct the bounded SOT-measurable perturbation operator `galPertOp s : GalH →L[ℝ] GalH`
corresponding to `U ↦ P_{H,K}(-(c(s) ∂_x(galSynth U)) + R(s)(galSynth U))`. -/
theorem exists_galPertOp {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 3 ≤ r) {I : Set ℝ} (hI : MeasurableSet I) {ε : ℝ}
    {csm cr : ℝ → ℝ × ℝ → ℝ} {R : ℝ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ}
    (hpt : RawPertOK lo hi N r I ε csm cr R) :
    ∃ (P : ℝ → (GalH lo hi N K r →L[ℝ] GalH lo hi N K r)) (M_P : ℝ),
      0 ≤ M_P ∧
      (∀ s ∈ I, ‖P s‖ ≤ M_P) ∧
      (∀ s ∈ I, ∀ U : GalH lo hi N K r,
        P s U = galProj N K r (fun q => -((csm s q + cr s q) * dxRaw (galSynth N K r U) q) + R s (galSynth N K r U) q)) ∧
      (∀ U : GalH lo hi N K r, AEStronglyMeasurable (fun s => P s U) (volume.restrict I)) := by
  have hr1 : 1 ≤ r := by omega
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  obtain ⟨C_hm, hChm_pos, hChm⟩ := hmLeRaw_mul_hm (lo := lo) (hi := hi) hlo hlt (m := r) hr
  obtain ⟨C_s, hCs_nn, hCs⟩ := exists_galSynth_hmLeRaw_bound hlo hlt (N := N) (K := K) hN hr1
  obtain ⟨C_p, hCp_pos, hCp⟩ := exists_galProj_norm_bound hlo hlt hr1
  -- Uniform `HmLeRaw r` bound on the perturbation image of `galSynth U`:
  set C_cm : ℝ := ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r
  set M_raw : ℝ := ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (C_cm * ε * (C_s * ((K : ℝ) / N)) + C_hm * ε * (C_s * ((K : ℝ) / N))) + ε * C_s)
  have hMraw_nn : 0 ≤ M_raw := by have := hpt.ε_nn; positivity
  have hpert_hm : ∀ s ∈ I, ∀ U : GalH lo hi N K r,
      ContinuousOn (fun q => -((csm s q + cr s q) * dxRaw (galSynth N K r U) q) + R s (galSynth N K r U) q)
        (univ ×ˢ symE lo hi) ∧
      HmLeRaw (N : ℝ) lo hi r
        (fun q => -((csm s q + cr s q) * dxRaw (galSynth N K r U) q) + R s (galSynth N K r U) q)
        (M_raw * ‖U‖) := by
    intro s hs U
    have hU_per := perXRaw_galSynth hN U
    have hU_cont := continuousOn_galSynth hlo hlt N K hr1 U
    have hU_hm := hCs U
    have hDx_per := perXRaw_galSynth hN (galDxCLM N K r U)
    have hDx_cont := continuousOn_galSynth hlo hlt N K hr1 (galDxCLM N K r U)
    have hDx_norm : ‖galDxCLM N K r U‖ ≤ (K : ℝ) / N * ‖U‖ :=
      (ContinuousLinearMap.le_opNorm _ U).trans (mul_le_mul_of_nonneg_right (galDxCLM_norm_le hN) (norm_nonneg U))
    have hDx_hm : HmLeRaw (N : ℝ) lo hi r (galSynth N K r (galDxCLM N K r U)) (C_s * ((K : ℝ) / N) * ‖U‖) :=
      hmLeRaw_mono_bound (by positivity) (by nlinarith [hCs_nn, hDx_norm]) (hCs (galDxCLM N K r U))
    have hdx_eq_on : ∀ q ∈ univ ×ˢ symE lo hi,
        dxRaw (galSynth N K r U) q = galSynth N K r (galDxCLM N K r U) q := fun q _ =>
      dxRaw_galSynth hlo N K hr1 U q
    have hdx_cont' : ContinuousOn (dxRaw (galSynth N K r U)) (univ ×ˢ symE lo hi) :=
      hDx_cont.congr hdx_eq_on
    have hmeas_eq : cylMeas (N : ℝ) lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
      rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
    have hdx_int : IntegrableOn (galSynth N K r (galDxCLM N K r U)) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
      ((hDx_cont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    have h1_hm := hmLeRaw_mul_cm hN1 hlo hlt hpt.ε_nn (by positivity) (hpt.csm_per s hs) (hpt.csm_cd s hs)
      (hpt.csm_bd s hs) hdx_int hDx_hm
    have h2_hm := hChm N hN (cr s) (galSynth N K r (galDxCLM N K r U)) ε (C_s * ((K : ℝ) / N) * ‖U‖)
      hpt.ε_nn (by positivity) (hpt.cr_per s hs) (hpt.cr_cont s hs) (hpt.cr_hm s hs) hDx_per hDx_cont hDx_hm
    have h1_int : IntegrableOn (fun q => csm s q * galSynth N K r (galDxCLM N K r U) q)
        (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
      ((((hpt.csm_cd s hs).continuousOn.mul hDx_cont).mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    have h2_int : IntegrableOn (fun q => cr s q * galSynth N K r (galDxCLM N K r U) q)
        (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
      ((((hpt.cr_cont s hs).mul hDx_cont).mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    have hε := hpt.ε_nn
    have h12_hm := hmLeRaw_add hlo (by positivity) (by positivity) h1_int h2_int h1_hm h2_hm
    have hneg_hm := hmLeRaw_smul (-1 : ℝ) (by positivity) h12_hm
    have hR_ok := hpt.R_bd s hs (galSynth N K r U) (C_s * ‖U‖) (by positivity) hU_per hU_cont hU_hm
    have hneg_int : IntegrableOn (fun q => (-1 : ℝ) * (csm s q * galSynth N K r (galDxCLM N K r U) q +
        cr s q * galSynth N K r (galDxCLM N K r U) q)) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume := by
      show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hneg_hm.1
    have hR_int : IntegrableOn (R s (galSynth N K r U)) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume := by
      show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hR_ok.2.2.1
    have htot_hm := hmLeRaw_add hlo (by positivity) (by positivity) hneg_int hR_int hneg_hm hR_ok.2.2
    have hae_eq : (fun q => -((csm s q + cr s q) * dxRaw (galSynth N K r U) q) + R s (galSynth N K r U) q) =ᵐ[cylMeas (N : ℝ) lo hi]
        fun q => (-1 : ℝ) * (csm s q * galSynth N K r (galDxCLM N K r U) q +
          cr s q * galSynth N K r (galDxCLM N K r U) q) + R s (galSynth N K r U) q := by
      rw [hmeas_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      rw [hdx_eq_on q ⟨trivial, hq.2⟩]; ring
    have htot_cont : ContinuousOn (fun q => -((csm s q + cr s q) * dxRaw (galSynth N K r U) q) +
        R s (galSynth N K r U) q) (univ ×ˢ symE lo hi) :=
      (((hpt.csm_cd s hs).continuousOn.add (hpt.cr_cont s hs)).mul hdx_cont').neg.add hR_ok.2.1
    have htot_hm' : HmLeRaw (N : ℝ) lo hi r
        (fun q => -((csm s q + cr s q) * dxRaw (galSynth N K r U) q) + R s (galSynth N K r U) q)
        (M_raw * ‖U‖) := by
      refine ⟨htot_hm.1.congr hae_eq.symm, ?_⟩
      have hsq_eq : hmSqRaw (N : ℝ) lo hi r r
          (fun q => -((csm s q + cr s q) * dxRaw (galSynth N K r U) q) + R s (galSynth N K r U) q) =
          hmSqRaw (N : ℝ) lo hi r r
            (fun q => (-1 : ℝ) * (csm s q * galSynth N K r (galDxCLM N K r U) q +
              cr s q * galSynth N K r (galDxCLM N K r U) q) + R s (galSynth N K r U) q) := by
        unfold hmSqRaw
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        congr 1; unfold weakL2Raw
        refine iSup_congr fun ψ => ?_; congr 2
        refine integral_congr_ae ?_
        filter_upwards [hae_eq] with q hq; rw [hq]
      rw [hsq_eq]
      refine htot_hm.2.trans (ENNReal.ofReal_le_ofReal ?_)
      have hrew : ((((r + 1 : ℕ) : ℝ) * (|-1| * (((r + 1 : ℕ) : ℝ) *
          (((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * ε * (C_s * ((K : ℝ) / N) * ‖U‖) +
            C_hm * ε * (C_s * ((K : ℝ) / N) * ‖U‖))) + ε * (C_s * ‖U‖)))) = M_raw * ‖U‖ := by
        rw [abs_neg, abs_one, one_mul]; dsimp [M_raw, C_cm]; ring
      rw [hrew]
    exact ⟨htot_cont, htot_hm'⟩
  -- Build `P s : GalH →L[ℝ] GalH` on `s ∈ I` (and `0` outside `I`).
  set M_P : ℝ := C_p * M_raw / √(π * N)
  have hP_s : ∀ s ∈ I, ∃ L : GalH lo hi N K r →L[ℝ] GalH lo hi N K r,
      ‖L‖ ≤ M_P ∧ ∀ U : GalH lo hi N K r,
        L U = galProj N K r (fun q => -((csm s q + cr s q) * dxRaw (galSynth N K r U) q) + R s (galSynth N K r U) q) := by
    intro s hs
    let fop : GalH lo hi N K r → ℝ × ℝ → ℝ := fun U q =>
      -((csm s q + cr s q) * dxRaw (galSynth N K r U) q) + R s (galSynth N K r U) q
    have hadd_f : ∀ U V q, q.2 ∈ symE lo hi → fop (U + V) q = fop U q + fop V q := fun U V q hq => by
      dsimp only [fop]
      have hdx : dxRaw (galSynth N K r (U + V)) q = dxRaw (galSynth N K r U) q + dxRaw (galSynth N K r V) q := by
        rw [dxRaw_galSynth hlo N K hr1 (U + V) q, map_add, galSynth_add hlo hlt N K hr1,
          ← dxRaw_galSynth hlo N K hr1 U q, ← dxRaw_galSynth hlo N K hr1 V q]
      have hsyn : galSynth N K r (U + V) = fun p => galSynth N K r U p + (1 : ℝ) * galSynth N K r V p :=
        funext fun p => by rw [one_mul]; exact galSynth_add hlo hlt N K hr1 U V p
      rw [hdx, hsyn, hpt.R_lin s hs (galSynth N K r U) (galSynth N K r V) 1 q hq]; ring
    have hsmul_f : ∀ (c : ℝ) U q, q.2 ∈ symE lo hi → fop (c • U) q = c * fop U q := fun c U q hq => by
      dsimp only [fop]
      have hdx : dxRaw (galSynth N K r (c • U)) q = c * dxRaw (galSynth N K r U) q := by
        rw [dxRaw_galSynth hlo N K hr1 (c • U) q, map_smul, galSynth_smul hlo N K hr1,
          ← dxRaw_galSynth hlo N K hr1 U q]
      have hsyn : galSynth N K r (c • U) = fun p => (0 : ℝ × ℝ → ℝ) p + c * galSynth N K r U p :=
        funext fun p => by rw [Pi.zero_apply, zero_add]; exact galSynth_smul hlo N K hr1 c U p
      have hR0 : R s (0 : ℝ × ℝ → ℝ) q = 0 := by
        have h0 := hpt.R_lin s hs (0 : ℝ × ℝ → ℝ) (0 : ℝ × ℝ → ℝ) 1 q hq
        have heq0 : (fun p : ℝ × ℝ => (0 : ℝ × ℝ → ℝ) p + (1 : ℝ) * (0 : ℝ × ℝ → ℝ) p) = (0 : ℝ × ℝ → ℝ) :=
          funext fun _ => by simp
        rw [heq0] at h0; linarith
      rw [hdx, hsyn, hpt.R_lin s hs 0 (galSynth N K r U) c q hq, hR0]; ring
    have hgalProj_congr : ∀ {f g : ℝ × ℝ → ℝ}, (∀ q, q.2 ∈ symE lo hi → f q = g q) →
        galProj (lo := lo) (hi := hi) N K r f = galProj N K r g := fun {f g} hfg => by
      have hmC : ∀ n y, y ∈ symE lo hi → cylModeC N f n y = cylModeC N g n y := fun n y hy => by
        unfold cylModeC; congr 1
        exact intervalIntegral.integral_congr fun x _ => by rw [hfg (x, y) hy]
      have hmS : ∀ n y, y ∈ symE lo hi → cylModeS N f n y = cylModeS N g n y := fun n y hy => by
        unfold cylModeS; congr 1
        exact intervalIntegral.integral_congr fun x _ => by rw [hfg (x, y) hy]
      funext n
      unfold galProj
      refine Prod.ext ?_ ?_
      · have hiff : (∃ u : H1D lo hi r, ∀ y ∈ symE lo hi, H1D.derivRep lo hi r u 0 y = cylModeC N f n.1 y) ↔
            (∃ u : H1D lo hi r, ∀ y ∈ symE lo hi, H1D.derivRep lo hi r u 0 y = cylModeC N g n.1 y) :=
          ⟨fun ⟨u, hu⟩ => ⟨u, fun y hy => (hu y hy).trans (hmC n.1 y hy)⟩,
           fun ⟨u, hu⟩ => ⟨u, fun y hy => (hu y hy).trans (hmC n.1 y hy).symm⟩⟩
        by_cases h : ∃ u : H1D lo hi r, ∀ y ∈ symE lo hi, H1D.derivRep lo hi r u 0 y = cylModeC N f n.1 y
        · have h' := hiff.1 h
          simp only [h, h', ↓reduceDIte]
          exact H1D.eq_of_derivRep_zero_eq hlo hlt r fun y hy =>
            (h.choose_spec y hy).trans ((hmC n.1 y hy).trans (h'.choose_spec y hy).symm)
        · have h' : ¬ ∃ u : H1D lo hi r, ∀ y ∈ symE lo hi, H1D.derivRep lo hi r u 0 y = cylModeC N g n.1 y :=
            fun x => h (hiff.2 x)
          simp only [h, h', ↓reduceDIte]
      · have hiff : (∃ v : H1D lo hi r, ∀ y ∈ symE lo hi, H1D.derivRep lo hi r v 0 y = cylModeS N f n.1 y) ↔
            (∃ v : H1D lo hi r, ∀ y ∈ symE lo hi, H1D.derivRep lo hi r v 0 y = cylModeS N g n.1 y) :=
          ⟨fun ⟨v, hv⟩ => ⟨v, fun y hy => (hv y hy).trans (hmS n.1 y hy)⟩,
           fun ⟨v, hv⟩ => ⟨v, fun y hy => (hv y hy).trans (hmS n.1 y hy).symm⟩⟩
        by_cases h : ∃ v : H1D lo hi r, ∀ y ∈ symE lo hi, H1D.derivRep lo hi r v 0 y = cylModeS N f n.1 y
        · have h' := hiff.1 h
          simp only [h, h', ↓reduceDIte]
          exact H1D.eq_of_derivRep_zero_eq hlo hlt r fun y hy =>
            (h.choose_spec y hy).trans ((hmS n.1 y hy).trans (h'.choose_spec y hy).symm)
        · have h' : ¬ ∃ v : H1D lo hi r, ∀ y ∈ symE lo hi, H1D.derivRep lo hi r v 0 y = cylModeS N g n.1 y :=
            fun x => h (hiff.2 x)
          simp only [h, h', ↓reduceDIte]
    let L : GalH lo hi N K r →L[ℝ] GalH lo hi N K r :=
      LinearMap.mkContinuous
        { toFun := fun U => galProj N K r (fop U)
          map_add' := fun U V => by
            rw [hgalProj_congr (hadd_f U V)]
            exact galProj_add hlo hlt hN hr1 (by positivity) (by positivity)
              (hpert_hm s hs U).1 (hpert_hm s hs U).2 (hpert_hm s hs V).1 (hpert_hm s hs V).2
          map_smul' := fun c U => by
            rw [RingHom.id_apply, hgalProj_congr (hsmul_f c U)]
            exact galProj_smul hlo hlt hN hr1 c (by positivity) (hpert_hm s hs U).1 (hpert_hm s hs U).2 }
        M_P fun U => by
          change ‖galProj N K r (fop U)‖ ≤ M_P * ‖U‖
          have h1 := hCp (K := K) hN (by positivity : 0 ≤ M_raw * ‖U‖) (hpert_hm s hs U).1 (hpert_hm s hs U).2
          refine h1.trans_eq ?_; dsimp [M_P]; ring
    exact ⟨L, LinearMap.mkContinuous_norm_le _ (by positivity) _, fun _ => rfl⟩
  let P : ℝ → (GalH lo hi N K r →L[ℝ] GalH lo hi N K r) := fun s =>
    if h : s ∈ I then (hP_s s h).choose else 0
  refine ⟨P, M_P, by positivity, fun s hs => ?_, fun s hs U => ?_, fun U => ?_⟩
  · dsimp only [P]; simp only [hs, ↓reduceDIte]; exact (hP_s s hs).choose_spec.1
  · dsimp only [P]; simp only [hs, ↓reduceDIte]; exact (hP_s s hs).choose_spec.2 U
  · have hcongr : (fun s => P s U) =ᵐ[volume.restrict I]
        fun s => galProj N K r (fun q => -((csm s q + cr s q) * dxRaw (galSynth N K r U) q) +
          R s (galSynth N K r U) q) := by
      filter_upwards [ae_restrict_mem hI] with s hs
      dsimp only [P]; simp only [hs, ↓reduceDIte]; exact (hP_s s hs).choose_spec.2 U
    refine (aestronglyMeasurable_galProj hlo hlt hN hr1 hI
      (fun s hs => ⟨M_raw * ‖U‖, by positivity, (hpert_hm s hs U).1, (hpert_hm s hs U).2⟩)
      fun q hq => ?_).congr hcongr.symm
    obtain ⟨hm1, hm2, hm3⟩ := hpt.meas q hq
    exact (((hm1.add hm2).mul aestronglyMeasurable_const).neg).add (hm3 (galSynth N K r U))

/-- **Canonical High-Frequency Galerkin Mild Solution** on `Icc s₀ s_e` with `U(s₀) = 0`:
exists, is unique, linear in `F`, satisfies the projected cylinder mild equation pointwise on
`univ ×ˢ S.P.E`, and commutes with `galInclCLM` across vertical regularity orders `3 ≤ r₁ ≤ r₂`. -/
theorem galHighSol_exists_unique (_ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N K r : ℕ} (hN : 1 ≤ N) (hr : 3 ≤ r) {s₀ s_e : ℝ} (hs : s₀ ≤ s_e)
    {lam B : ℝ → ℝ} (hlam_cont : ContinuousOn lam (Icc s₀ s_e))
    (hB_cont : ContinuousOn B (Icc s₀ s_e)) (hlam_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s)
    {ε : ℝ} {csm cr : ℝ → ℝ × ℝ → ℝ} {R : ℝ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ}
    (hpt : RawPertOK S.P.lo S.P.hi N r (Icc s₀ s_e) ε csm cr R)
    {F : ℝ → ℝ × ℝ → ℝ} {AF : ℝ} (hAF : 0 ≤ AF)
    (hF_cont : ∀ s ∈ Icc s₀ s_e, ContinuousOn (F s) (univ ×ˢ S.P.E))
    (hF_hm : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) AF)
    (hF_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s q) (volume.restrict (Icc s₀ s_e))) :
    ∃! U : C(Icc s₀ s_e, GalH S.P.lo S.P.hi N K r),
      U ⟨s₀, left_mem_Icc.2 hs⟩ = 0 ∧
      (∀ t : Icc s₀ s_e,
        U t = ∫ τ in s₀..(t : ℝ),
          ((if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) (U (Set.projIcc s₀ s_e hs τ)) +
           galProj N K r (fun q =>
             -((csm τ q + cr τ q) * dxRaw (galSynth N K r (U (Set.projIcc s₀ s_e hs τ))) q) +
             R τ (galSynth N K r (U (Set.projIcc s₀ s_e hs τ))) q) +
           galProj N K r (F τ))) := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  have hr1 : 1 ≤ r := by omega
  obtain ⟨M_flat, hMf_nn, hMf_bd, hMf_sot⟩ :=
    galFlatOp_norm_and_sot hS N K r hN hs hlam_cont hB_cont hlam_pos
  obtain ⟨P, M_P, hMp_nn, hMp_bd, hP_eq, hP_sot⟩ :=
    exists_galPertOp hlo hlt hN hr measurableSet_Icc hpt
  obtain ⟨C_p, hCp_pos, hCp⟩ := exists_galProj_norm_bound hlo hlt hr1
  let A : ℝ → (GalH S.P.lo S.P.hi N K r →L[ℝ] GalH S.P.lo S.P.hi N K r) :=
    fun τ => (if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) + P τ
  let G : ℝ → GalH S.P.lo S.P.hi N K r := fun τ => galProj N K r (F τ)
  have hA_sot : ∀ v, AEStronglyMeasurable (fun τ => A τ v) (volume.restrict (Icc s₀ s_e)) :=
    fun v => (hMf_sot v).add (hP_sot v)
  have hA_bd : ∀ τ ∈ Icc s₀ s_e, ‖A τ‖ ≤ M_flat + M_P := fun τ hτ =>
    (norm_add_le _ _).trans (add_le_add (hMf_bd τ hτ) (hMp_bd τ hτ))
  have hG_meas : AEStronglyMeasurable G (volume.restrict (Icc s₀ s_e)) :=
    aestronglyMeasurable_galProj hlo hlt hN hr1 measurableSet_Icc
      (fun s hs_m => ⟨AF, hAF, hF_cont s hs_m, hF_hm s hs_m⟩) hF_meas
  have hG_bd : ∀ τ ∈ Icc s₀ s_e, ‖G τ‖ ≤ C_p * AF / √(π * N) := fun τ hτ =>
    hCp hN hAF (hF_cont τ hτ) (hF_hm τ hτ)
  obtain ⟨U, hU_eq, hU_uniq⟩ := linear_banach_ode_sot_exists_unique hs (left_mem_Icc.2 hs)
    (add_nonneg hMf_nn hMp_nn) (by positivity) A G hA_sot hG_meas hA_bd hG_bd 0
  have hrew_int : ∀ (V : C(Icc s₀ s_e, GalH S.P.lo S.P.hi N K r)) (t : Icc s₀ s_e),
      (∫ τ in s₀..(t : ℝ), (A τ (V (Set.projIcc s₀ s_e hs τ)) + G τ)) =
      ∫ τ in s₀..(t : ℝ),
        ((if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) (V (Set.projIcc s₀ s_e hs τ)) +
         galProj N K r (fun q =>
           -((csm τ q + cr τ q) * dxRaw (galSynth N K r (V (Set.projIcc s₀ s_e hs τ))) q) +
           R τ (galSynth N K r (V (Set.projIcc s₀ s_e hs τ))) q) +
         galProj N K r (F τ)) := by
    intro V t
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    have hτ_Icc : τ ∈ Icc s₀ s_e := uIcc_subset_Icc (left_mem_Icc.2 hs) t.2 hτ
    change ((if h : 0 < lam τ then galFlatOp hS N K r hN h (B τ) else 0) (V (Set.projIcc s₀ s_e hs τ)) +
      P τ (V (Set.projIcc s₀ s_e hs τ))) + G τ = _
    rw [hP_eq τ hτ_Icc]
  refine ⟨U, ⟨by simpa using hU_eq ⟨s₀, left_mem_Icc.2 hs⟩, fun t => ?_⟩, fun V ⟨_, hV⟩ => ?_⟩
  · simpa [hrew_int U t] using hU_eq t
  · refine hU_uniq V fun t => ?_
    simpa [hrew_int V t] using hV t

end SQG.Cyl





