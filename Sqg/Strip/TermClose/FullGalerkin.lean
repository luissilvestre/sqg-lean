/-
`sqg.tex`, Section 10.2 (`p:terminal`, lines 1963–2106):
Full-band Galerkin ODE engine (`0 ≤ n ≤ K`) for `(e:terminal)`, elementary Hilbert-space
mild energy/decay identities, exact weighted-mode intertwining with `FrozenBands.flatModeOpCLM`,
eigenfunction lifting `liftZGal` into `FullGalH`, and SOT-measurable forward IVP existence,
uniqueness, linearity, and band-projected `ModeVec` mild ODE equations.

Strictly upstream of `Sqg/Strip/Terminal.lean`; zero local `sorry`s.
-/
import Sqg.Strip.TermClose.DxTRegularity
import Sqg.Strip.TermClose.FrozenBands
import Sqg.Strip.Cyl.HighGalerkin
import Sqg.Strip.Passage.EarlyLowAssembly

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal ENNReal BigOperators Classical

noncomputable section

namespace SQG.TermClose

open SQG SQG.Cyl SQG.PassageAux

/-! ### Part 1: Elementary Hilbert-space mild energy identity & decay bound -/

section MildEnergy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Mild energy identity** in any real Hilbert space `H`: for a symmetric bounded operator
`M : H →L[ℝ] H`, if `w : C(Icc a b, H)` satisfies `w s₂ - w s₁ = ∫ τ in s₁..s₂, w' τ` with
`w'` bounded and `AEStronglyMeasurable` on `Icc a b`, then
`⟪w s₂, M (w s₂)⟫ - ⟪w s₁, M (w s₁)⟫ = 2 * ∫ τ in s₁..s₂, ⟪w' τ, M (w (projIcc τ))⟫`. -/
theorem hilbert_mild_energy_eq {a b : ℝ} (hab : a ≤ b)
    (M : H →L[ℝ] H) (hMsym : ∀ x y : H, ⟪x, M y⟫ = ⟪M x, y⟫)
    (w : C(Icc a b, H)) (w' : ℝ → H) (C' : ℝ) (hC' : 0 ≤ C')
    (hw'_m : AEStronglyMeasurable w' (volume.restrict (Icc a b)))
    (hw'_bd : ∀ τ ∈ Icc a b, ‖w' τ‖ ≤ C')
    (hmild : ∀ s₁ s₂ : Icc a b, w s₂ - w s₁ = ∫ τ in (s₁ : ℝ)..(s₂ : ℝ), w' τ)
    {s₁ s₂ : Icc a b} (hle : (s₁ : ℝ) ≤ (s₂ : ℝ)) :
    ⟪w s₂, M (w s₂)⟫ - ⟪w s₁, M (w s₁)⟫ =
      2 * ∫ τ in (s₁ : ℝ)..(s₂ : ℝ), ⟪w' τ, M (w (Set.projIcc a b hab τ))⟫ := by
  have hsub : Icc (s₁ : ℝ) (s₂ : ℝ) ⊆ Icc a b := Icc_subset_Icc s₁.2.1 s₂.2.2
  have hw'_int : IntegrableOn w' (Icc (s₁ : ℝ) (s₂ : ℝ)) volume := by
    refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := C')).mono'
      (hw'_m.mono_set hsub) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact hw'_bd τ (hsub hτ)
  have hw'_ii : IntervalIntegrable w' volume (s₁ : ℝ) (s₂ : ℝ) :=
    (hw'_int.mono_set (by rw [uIcc_of_le hle])).intervalIntegrable
  -- Express `⟪w s₂, M (w s₂)⟫ - ⟪w s₁, M (w s₁)⟫ = 2 ⟪Δ, M (w s₁)⟫ + ⟪Δ, M Δ⟫` where `Δ = ∫_{s₁}^{s₂} w'`:
  set Δ : H := w s₂ - w s₁
  have hΔ : Δ = ∫ τ in (s₁ : ℝ)..(s₂ : ℝ), w' τ := hmild s₁ s₂
  have halg : ⟪w s₂, M (w s₂)⟫ - ⟪w s₁, M (w s₁)⟫ =
      2 * ⟪Δ, M (w s₁)⟫ + ⟪Δ, M Δ⟫ := by
    have hw2 : w s₂ = w s₁ + Δ := by dsimp only [Δ]; abel
    rw [hw2, map_add, inner_add_left, inner_add_right, inner_add_right, hMsym (w s₁) Δ,
      real_inner_comm (M (w s₁)) Δ]
    ring
  -- Step 1: `⟪Δ, M (w s₁)⟫ = ∫ τ in s₁..s₂, ⟪w' τ, M (w s₁)⟫`:
  have hterm1 : ⟪Δ, M (w s₁)⟫ = ∫ τ in (s₁ : ℝ)..(s₂ : ℝ), ⟪w' τ, M (w s₁)⟫ := by
    rw [hΔ]
    let L : H →L[ℝ] ℝ := (innerSL ℝ (M (w s₁))).comp (ContinuousLinearMap.id ℝ H)
    have hcomm := L.intervalIntegral_comp_comm hw'_ii
    simpa [L, real_inner_comm] using hcomm.symm
  -- Step 2: `⟪Δ, M Δ⟫ = 2 * ∫ τ in s₁..s₂, ⟪w' τ, M (∫ u in s₁..τ, w' u)⟫` by 2D Fubini on `[s₁, s₂]²`:
  let S : Set ℝ := Icc (s₁ : ℝ) (s₂ : ℝ)
  have hS_meas : MeasurableSet S := measurableSet_Icc
  let F : ℝ × ℝ → ℝ := fun p => ⟪w' p.1, M (w' p.2)⟫
  have hF_m : AEStronglyMeasurable F ((volume.restrict S).prod (volume.restrict S)) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => w' p.1)
        ((volume.restrict S).prod (volume.restrict S)) :=
      (hw'_m.mono_set hsub).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => M (w' p.2))
        ((volume.restrict S).prod (volume.restrict S)) :=
      M.continuous.comp_aestronglyMeasurable
        ((hw'_m.mono_set hsub).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    exact h1.inner h2
  have hF_int : Integrable F ((volume.restrict S).prod (volume.restrict S)) := by
    have hfin : IsFiniteMeasure ((volume.restrict S).prod (volume.restrict S)) :=
      @Measure.prod.instIsFiniteMeasure _ _ _ _ _ _
        ⟨by simp [S, Real.volume_Icc]⟩ ⟨by simp [S, Real.volume_Icc]⟩
    refine (integrable_const (C' * (‖M‖ * C'))).mono' hF_m ?_
    have hmem_fst : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict S).prod (volume.restrict S)), p.1 ∈ S :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hS_meas)
    have hmem_snd : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict S).prod (volume.restrict S)), p.2 ∈ S :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hS_meas)
    filter_upwards [hmem_fst, hmem_snd] with p hp1 hp2
    rw [Real.norm_eq_abs]
    calc |⟪w' p.1, M (w' p.2)⟫| ≤ ‖w' p.1‖ * ‖M (w' p.2)‖ := abs_real_inner_le_norm _ _
      _ ≤ C' * (‖M‖ * C') := mul_le_mul (hw'_bd p.1 (hsub hp1))
          ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hw'_bd p.2 (hsub hp2)) (norm_nonneg M)))
          (norm_nonneg _) hC'
  have hF_sym : ∀ p : ℝ × ℝ, F p.swap = F p := fun p => by
    dsimp only [F, Prod.swap]; rw [real_inner_comm, hMsym]
  -- Evaluate `∫ p, F p = ⟪Δ, M Δ⟫`:
  have hF_tot : ∫ p : ℝ × ℝ, F p ∂((volume.restrict S).prod (volume.restrict S)) = ⟪Δ, M Δ⟫ := by
    rw [integral_prod F hF_int]
    dsimp only [F]
    have hinner : ∀ x : ℝ, (∫ y in S, ⟪w' x, M (w' y)⟫) = ⟪w' x, M Δ⟫ := fun x => by
      rw [show (∫ y in S, ⟪w' x, M (w' y)⟫) = ∫ y in (s₁ : ℝ)..(s₂ : ℝ), ⟪w' x, M (w' y)⟫ from by
        rw [intervalIntegral.integral_of_le hle, Measure.restrict_congr_set Ioc_ae_eq_Icc]]
      let L : H →L[ℝ] ℝ := (innerSL ℝ (w' x)).comp M
      have hcomm := L.intervalIntegral_comp_comm hw'_ii
      rw [hΔ]; exact hcomm
    simp_rw [hinner]
    rw [show (∫ x in S, ⟪w' x, M Δ⟫) = ∫ x in (s₁ : ℝ)..(s₂ : ℝ), ⟪w' x, M Δ⟫ from by
      rw [intervalIntegral.integral_of_le hle, Measure.restrict_congr_set Ioc_ae_eq_Icc]]
    let L : H →L[ℝ] ℝ := innerSL ℝ (M Δ)
    have hcomm := L.intervalIntegral_comp_comm hw'_ii
    calc (∫ x in (s₁ : ℝ)..(s₂ : ℝ), ⟪w' x, M Δ⟫)
        = ∫ x in (s₁ : ℝ)..(s₂ : ℝ), L (w' x) := by
          refine intervalIntegral.integral_congr fun x _ => ?_
          dsimp only [L]; exact real_inner_comm _ _
      _ = L (∫ x in (s₁ : ℝ)..(s₂ : ℝ), w' x) := hcomm
      _ = ⟪∫ x in (s₁ : ℝ)..(s₂ : ℝ), w' x, M Δ⟫ := real_inner_comm _ _
      _ = ⟪Δ, M Δ⟫ := by rw [← hΔ]
  -- Split `S × S` into `{p | p.2 ≤ p.1}` and `{p | p.1 < p.2}` (equal by symmetry `hF_sym`!):
  let T₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  let T₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  have hT₁_m : MeasurableSet T₁ := measurableSet_le measurable_snd measurable_fst
  have hT₂_m : MeasurableSet T₂ := measurableSet_lt measurable_fst measurable_snd
  have hsplit : ∫ p : ℝ × ℝ, F p ∂((volume.restrict S).prod (volume.restrict S)) =
      (∫ p in T₁, F p ∂((volume.restrict S).prod (volume.restrict S))) +
      (∫ p in T₂, F p ∂((volume.restrict S).prod (volume.restrict S))) := by
    have hunion : T₁ ∪ T₂ = univ := by
      ext p; simp only [T₁, T₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_or_gt p.2 p.1
    have hdisj : Disjoint T₁ T₂ := Set.disjoint_left.2 fun p h1 h2 =>
      not_lt_of_ge (show p.2 ≤ p.1 from h1) (show p.1 < p.2 from h2)
    rw [← setIntegral_univ, ← hunion, setIntegral_union hdisj hT₂_m hF_int.integrableOn hF_int.integrableOn]
  have hT₁_eq_T₂ : (∫ p in T₂, F p ∂((volume.restrict S).prod (volume.restrict S))) =
      ∫ p in T₁, F p ∂((volume.restrict S).prod (volume.restrict S)) := by
    let μ := (volume.restrict S).prod (volume.restrict S)
    have hmp : MeasurePreserving Prod.swap μ μ := Measure.measurePreserving_swap
    have hpre : Prod.swap ⁻¹' T₂ = {p : ℝ × ℝ | p.2 < p.1} := rfl
    have hswap := hmp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding F T₂
    rw [hpre] at hswap
    rw [← hswap]
    have hdiag_null : μ {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      have h1 : (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
        have hzero : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x => by
          have heq : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
          rw [heq]; simp
        simp
      have hle_m : μ ≤ volume := by
        dsimp only [μ]; rw [Measure.volume_eq_prod]
        exact Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
      exact measure_mono_null subset_rfl (le_antisymm ((hle_m _).trans_eq h1) bot_le)
    have hae_set : ({p : ℝ × ℝ | p.2 < p.1} : Set (ℝ × ℝ)) =ᵐ[μ] T₁ := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨measure_mono_null (fun p hp => by exfalso; exact hp.2 (le_of_lt (show p.2 < p.1 from hp.1))) measure_empty,
        measure_mono_null (fun p hp => ?_) hdiag_null⟩
      have h1 : p.2 ≤ p.1 := hp.1
      have h2 : ¬ p.2 < p.1 := hp.2
      exact (le_antisymm h1 (le_of_not_gt h2)).symm
    rw [setIntegral_congr_set hae_set]
    exact setIntegral_congr_fun hT₁_m fun p _ => hF_sym p
  -- Evaluate `∫ p in T₁, F p = ∫ τ in s₁..s₂, ⟪w' τ, M (∫ u in s₁..τ, w' u)⟫`:
  have hT₁_val : (∫ p in T₁, F p ∂((volume.restrict S).prod (volume.restrict S))) =
      ∫ τ in (s₁ : ℝ)..(s₂ : ℝ), ⟪w' τ, M (∫ u in (s₁ : ℝ)..τ, w' u)⟫ := by
    rw [← integral_indicator hT₁_m, integral_prod _ (hF_int.indicator hT₁_m)]
    rw [show (∫ x in S, ∫ y in S, T₁.indicator F (x, y)) =
        ∫ x in (s₁ : ℝ)..(s₂ : ℝ), ∫ y in S, T₁.indicator F (x, y) from by
      rw [intervalIntegral.integral_of_le hle, Measure.restrict_congr_set Ioc_ae_eq_Icc]]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le hle] at hτ
    have hslice : (∫ y in S, T₁.indicator F (τ, y)) = ∫ y in (s₁ : ℝ)..τ, ⟪w' τ, M (w' y)⟫ := by
      have hind : (fun y : ℝ => T₁.indicator F (τ, y)) = (Iic τ).indicator (fun y => ⟪w' τ, M (w' y)⟫) := by
        ext y; by_cases h : y ≤ τ <;> simp [T₁, F, h]
      rw [hind, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        show Iic τ ∩ S = Icc (s₁ : ℝ) τ from by
          ext y; simp only [mem_inter_iff, mem_Iic, S, mem_Icc]
          exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hτ.2⟩⟩,
        intervalIntegral.integral_of_le hτ.1, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    rw [hslice]
    have hw'_ii_τ : IntervalIntegrable w' volume (s₁ : ℝ) τ :=
      (hw'_int.mono_set (by rw [uIcc_of_le hτ.1]; exact Icc_subset_Icc le_rfl hτ.2)).intervalIntegrable
    let L : H →L[ℝ] ℝ := (innerSL ℝ (w' τ)).comp M
    exact L.intervalIntegral_comp_comm hw'_ii_τ
  -- Combine `hterm1`, `hF_tot`, `hsplit`, `hT₁_eq_T₂`, `hT₁_val`:
  have hterm2 : ⟪Δ, M Δ⟫ = 2 * ∫ τ in (s₁ : ℝ)..(s₂ : ℝ), ⟪w' τ, M (∫ u in (s₁ : ℝ)..τ, w' u)⟫ := by
    rw [← hF_tot, hsplit, hT₁_eq_T₂, hT₁_val]; ring
  have hint1 : IntervalIntegrable (fun τ => ⟪w' τ, M (w s₁)⟫) volume (s₁ : ℝ) (s₂ : ℝ) := by
    have hmeas1 : AEStronglyMeasurable (fun τ => ⟪w' τ, M (w s₁)⟫) (volume.restrict S) :=
      (hw'_m.mono_set hsub).inner aestronglyMeasurable_const
    have hint_on1 : IntegrableOn (fun τ => ⟪w' τ, M (w s₁)⟫) S volume := by
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := C' * ‖M (w s₁)‖)).mono' hmeas1 ?_
      filter_upwards [ae_restrict_mem hS_meas] with τ hτ
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hw'_bd τ (hsub hτ)) (norm_nonneg _))
    exact (hint_on1.mono_set (by rw [uIcc_of_le hle])).intervalIntegrable
  have hint2 : IntervalIntegrable (fun τ => ⟪w' τ, M (w (Set.projIcc a b hab τ) - w s₁)⟫)
      volume (s₁ : ℝ) (s₂ : ℝ) := by
    have hcont_sub : Continuous (fun τ : ℝ => M (w (Set.projIcc a b hab τ) - w s₁)) :=
      M.continuous.comp ((w.continuous.comp continuous_projIcc).sub continuous_const)
    have hmeas2 : AEStronglyMeasurable (fun τ => ⟪w' τ, M (w (Set.projIcc a b hab τ) - w s₁)⟫)
        (volume.restrict S) := (hw'_m.mono_set hsub).inner hcont_sub.aestronglyMeasurable
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := (s₁ : ℝ)) (b := (s₂ : ℝ))).exists_bound_of_continuousOn
      hcont_sub.continuousOn
    have hint_on : IntegrableOn (fun τ => ⟪w' τ, M (w (Set.projIcc a b hab τ) - w s₁)⟫) S volume := by
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := C' * max K 0)).mono' hmeas2 ?_
      filter_upwards [ae_restrict_mem hS_meas] with τ hτ
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hw'_bd τ (hsub hτ))
        ((hK τ hτ).trans (le_max_left _ _)) (norm_nonneg _) hC')
    exact (hint_on.mono_set (by rw [uIcc_of_le hle])).intervalIntegrable
  have hcongr2 : (∫ τ in (s₁ : ℝ)..(s₂ : ℝ), ⟪w' τ, M (∫ u in (s₁ : ℝ)..τ, w' u)⟫) =
      ∫ τ in (s₁ : ℝ)..(s₂ : ℝ), ⟪w' τ, M (w (Set.projIcc a b hab τ) - w s₁)⟫ := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le hle] at hτ
    have hτ_ab : τ ∈ Icc a b := hsub hτ
    have hproj : (Set.projIcc a b hab τ : ℝ) = τ := by simp [Set.projIcc_of_mem hab hτ_ab]
    have hm := hmild s₁ (Set.projIcc a b hab τ)
    rw [hproj] at hm
    rw [hm]
  rw [halg, hterm1, hterm2, hcongr2, ← mul_add, ← intervalIntegral.integral_add hint1 hint2]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ => ?_
  rw [← inner_add_right, ← map_add, add_sub_cancel]

/-- **Mild differential-inequality decay bound** (12-line compactness-maximum proof):
if `E : ℝ → ℝ` is continuous and nonnegative on `[a, b]`, `h > 0`, `B ≥ 0`, and for all
`s₁ ≤ s₂` in `[a, b]` we have `E s₂ - E s₁ ≤ ∫ τ in s₁..s₂, (-h * E τ + 2 * B * √(E τ))`,
then `√(E s) ≤ √(E a) + (2 / h) * B` for all `s ∈ [a, b]`. -/
theorem mild_energy_decay_bound {a b h B : ℝ} (hab : a ≤ b) (hh : 0 < h) (hB : 0 ≤ B)
    {E : ℝ → ℝ} (hE_cont : ContinuousOn E (Icc a b)) (hE_nn : ∀ s ∈ Icc a b, 0 ≤ E s)
    (hineq : ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b, s₁ ≤ s₂ →
      E s₂ - E s₁ ≤ ∫ τ in s₁..s₂, (-h * E τ + 2 * B * √(E τ))) :
    ∀ s ∈ Icc a b, √(E s) ≤ √(E a) + (2 / h) * B := by
  have hne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
  obtain ⟨sstar, hsstar, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hE_cont
  have hroot_le : √(E sstar) ≤ √(E a) + (2 / h) * B := by
    by_contra hgt; push Not at hgt
    have hstrict_a : √(E a) < √(E sstar) := by
      have : 0 ≤ (2 / h) * B := by positivity
      linarith
    have hsa : a < sstar := lt_of_le_of_ne hsstar.1 fun heq => by rw [← heq] at hstrict_a; exact lt_irrefl _ hstrict_a
    have hgt_B : (2 / h) * B < √(E sstar) := by linarith [Real.sqrt_nonneg (E a)]
    have hval_pos : 0 < √(E sstar) := lt_of_le_of_lt (by positivity) hgt_B
    have hneg_at : -h * E sstar + 2 * B * √(E sstar) < 0 := by
      have hfac : -h * E sstar + 2 * B * √(E sstar) = √(E sstar) * (2 * B - h * √(E sstar)) := by
        have hsq : E sstar = √(E sstar) * √(E sstar) := (Real.mul_self_sqrt (hE_nn sstar hsstar)).symm
        calc -h * E sstar + 2 * B * √(E sstar)
            = -h * (√(E sstar) * √(E sstar)) + 2 * B * √(E sstar) := by rw [← hsq]
          _ = √(E sstar) * (2 * B - h * √(E sstar)) := by ring
      rw [hfac]
      have h1 : 2 * B < h * √(E sstar) := by
        have := (div_lt_iff₀ hh).1 (show 2 * B / h < √(E sstar) by linarith [show 2 * B / h = (2 / h) * B by ring])
        linarith
      nlinarith
    have hcont_g : ContinuousOn (fun τ => -h * E τ + 2 * B * √(E τ)) (Icc a b) :=
      (continuousOn_const.mul hE_cont).add (continuousOn_const.mul hE_cont.sqrt)
    have hev : {τ | -h * E τ + 2 * B * √(E τ) < 0} ∈ 𝓝[Icc a b] sstar :=
      (hcont_g sstar hsstar).eventually (isOpen_Iio.mem_nhds hneg_at)
    obtain ⟨δ, hδ, hδ_neg⟩ := Metric.mem_nhdsWithin_iff.1 hev
    let s₁ : ℝ := max a (sstar - δ / 2)
    have hs₁_lt : s₁ < sstar := max_lt hsa (by linarith)
    have hs₁_mem : s₁ ∈ Icc a b := ⟨le_max_left _ _, hs₁_lt.le.trans hsstar.2⟩
    have hE_diff_nn : 0 ≤ E sstar - E s₁ := sub_nonneg.2 (hmax hs₁_mem)
    have hneg_on : ∀ τ ∈ Icc s₁ sstar, -h * E τ + 2 * B * √(E τ) < 0 := fun τ hτ => by
      have hτ_ab : τ ∈ Icc a b := ⟨hs₁_mem.1.trans hτ.1, hτ.2.trans hsstar.2⟩
      have hdist : dist τ sstar < δ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hτ.2]), neg_sub]
        have : sstar - δ / 2 ≤ τ := (le_max_right _ _).trans hτ.1
        linarith
      exact hδ_neg ⟨Metric.mem_ball.2 hdist, hτ_ab⟩
    have hint_neg : (∫ τ in s₁..sstar, (-h * E τ + 2 * B * √(E τ))) < 0 := by
      have hg_cont : ContinuousOn (fun τ => -h * E τ + 2 * B * √(E τ)) (Icc s₁ sstar) :=
        hcont_g.mono (Icc_subset_Icc hs₁_mem.1 hsstar.2)
      obtain ⟨τ₀, hτ₀, hmax_g⟩ := isCompact_Icc.exists_isMaxOn ⟨s₁, left_mem_Icc.mpr hs₁_lt.le⟩ hg_cont
      set M₀ := -h * E τ₀ + 2 * B * √(E τ₀)
      have hM₀_neg : M₀ < 0 := hneg_on τ₀ hτ₀
      have hle_int : (∫ τ in s₁..sstar, (-h * E τ + 2 * B * √(E τ))) ≤ ∫ _τ in s₁..sstar, M₀ :=
        intervalIntegral.integral_mono_on hs₁_lt.le (hg_cont.intervalIntegrable_of_Icc hs₁_lt.le)
          intervalIntegrable_const fun τ hτ => hmax_g hτ
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle_int
      have hprod_neg : (sstar - s₁) * M₀ < 0 := mul_neg_of_pos_of_neg (sub_pos.2 hs₁_lt) hM₀_neg
      linarith
    have hcontra := hineq s₁ hs₁_mem sstar hsstar hs₁_lt.le
    linarith
  intro s hs
  exact (Real.sqrt_le_sqrt (hmax hs)).trans hroot_le

end MildEnergy

/-! ### Part 2: Full-band Galerkin space `FullGalH`, synthesis, projection, and `ModeVec` bridge -/

private lemma withLp_prod_norm_sq {α β : Type*} [NormedAddCommGroup α] [NormedAddCommGroup β]
    (p : WithLp 2 (α × β)) : ‖p‖ ^ 2 = ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 := by
  rw [WithLp.prod_norm_eq_of_L2]
  exact Real.sq_sqrt (by positivity)

private lemma continuous_sum_fg {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Full-band Galerkin Banach space on modes `0, 1, …, K` with vertical `H^r(E)` regularity. -/
abbrev FullGalH (lo hi : ℝ) (K r : ℕ) :=
  H1D lo hi r × (∀ _ : {n : ℕ // n ∈ Finset.Icc 1 K}, H1D lo hi r × H1D lo hi r)

/-- Inclusion CLM `FullGalH lo hi K r₂ →L[ℝ] FullGalH lo hi K r₁` (`r₁ ≤ r₂`). -/
def fullGalInclCLM {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (K : ℕ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    FullGalH lo hi K r₂ →L[ℝ] FullGalH lo hi K r₁ :=
  let inc := H1D.inclCLM hlo hlt hr
  (inc.comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((ContinuousLinearMap.pi fun n : {n : ℕ // n ∈ Finset.Icc 1 K} =>
      ((inc.comp (ContinuousLinearMap.fst ℝ _ _)).prod
        (inc.comp (ContinuousLinearMap.snd ℝ _ _))).comp
        (ContinuousLinearMap.proj n)).comp (ContinuousLinearMap.snd ℝ _ _))

/-- Horizontal derivative CLM `∂_x` on `FullGalH lo hi K r` (`0 ↦ 0`, `(a_n, b_n) ↦ ((n/N) b_n, -(n/N) a_n)`). -/
def fullGalDxCLM {lo hi : ℝ} (N K r : ℕ) :
    FullGalH lo hi K r →L[ℝ] FullGalH lo hi K r :=
  (0 : FullGalH lo hi K r →L[ℝ] H1D lo hi r).prod
    ((ContinuousLinearMap.pi fun n : {n : ℕ // n ∈ Finset.Icc 1 K} =>
      let w : ℝ := (n.1 : ℝ) / (N : ℝ)
      ((w • ContinuousLinearMap.snd ℝ (H1D lo hi r) (H1D lo hi r)).prod
        ((-w) • ContinuousLinearMap.fst ℝ (H1D lo hi r) (H1D lo hi r))).comp
        (ContinuousLinearMap.proj n)).comp (ContinuousLinearMap.snd ℝ _ _))

/-- Synthesis `fullGalSynth` from `FullGalH` to cylinder functions (wrapping `trigSumH1D`). -/
def fullGalSynth {lo hi : ℝ} (N K r : ℕ) (U : FullGalH lo hi K r) (q : ℝ × ℝ) : ℝ :=
  trigSumH1D N K r U.1
    (fun n => if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).1 else 0)
    (fun n => if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).2 else 0) q

/-- Mode projection `fullGalProj` from cylinder functions into `FullGalH` (wrapping `extractH1D`). -/
def fullGalProj (lo hi : ℝ) (N K r : ℕ) (f : ℝ × ℝ → ℝ) : FullGalH lo hi K r :=
  (extractH1D lo hi r (fMode0Raw N f),
    fun n => (extractH1D lo hi r (fModeCosRaw N n.1 f),
              extractH1D lo hi r (fModeSinRaw N n.1 f)))

lemma fullGalSynth_perX {lo hi : ℝ} {N K r : ℕ} (hN : 1 ≤ N) (U : FullGalH lo hi K r) :
    PerX (N : ℝ) (fullGalSynth N K r U) :=
  trigSumH1D_perX hN r _ _ _

lemma fullGalSynth_continuousOn {P : Profile} (hP : P.IsStrip) {N K r : ℕ} (hr : 1 ≤ r)
    (U : FullGalH P.lo P.hi K r) :
    ContinuousOn (fullGalSynth N K r U) (univ ×ˢ P.E) :=
  trigSumH1D_continuousOn hP hr _ _ _

private lemma H1D_derivRep_neg_pt {lo hi : ℝ} (hlo : 0 < lo) (r : ℕ)
    (u : H1D lo hi r) (hr : 1 ≤ r) {y : ℝ} (hy : y ∈ symE lo hi) :
    H1D.derivRep lo hi r (-u) 0 y = -H1D.derivRep lo hi r u 0 y := by
  rw [show -u = (-1 : ℝ) • u from (neg_one_smul ℝ u).symm, H1D.derivRep_smul_pt hlo r (-1) u hr hy]
  ring

private lemma H1D_derivRep_sub_pt {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (r : ℕ)
    (u v : H1D lo hi r) (hr : 1 ≤ r) {y : ℝ} (hy : y ∈ symE lo hi) :
    H1D.derivRep lo hi r (u - v) 0 y = H1D.derivRep lo hi r u 0 y - H1D.derivRep lo hi r v 0 y := by
  rw [sub_eq_add_neg, H1D.derivRep_add_pt hlo hlt r u (-v) hr hy, H1D_derivRep_neg_pt hlo r v hr hy]
  ring

private lemma intervalIntegral_sum_fg {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    have hfk : IntervalIntegrable (f k) volume a b := hf k (Finset.mem_insert_self k t)
    have hft : ∀ i ∈ t, IntervalIntegrable (f i) volume a b := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_i : IntervalIntegrable (fun x => ∑ i ∈ t, f i x) volume a b := by
      clear hk ih hfk hf
      induction t using Finset.induction_on with
      | empty => simp
      | @insert j u hj ihu =>
        have h1 : (fun x => ∑ i ∈ insert j u, f i x) = fun x => f j x + ∑ i ∈ u, f i x := by
          funext x; exact Finset.sum_insert hj
        rw [h1]
        exact (hft j (Finset.mem_insert_self j u)).add (ihu fun i hi => hft i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert k t, f i x) = fun x => f k x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert hk
    rw [heq, intervalIntegral.integral_add hfk hsum_i, ih hft, Finset.sum_insert hk]

private lemma integrable_sum_fg {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    have heq : (fun x => ∑ i ∈ insert k t, f i x) = fun x => f k x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert hk
    rw [heq]
    exact (hf k (Finset.mem_insert_self k t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_fg {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    have heq : (fun x => ∑ i ∈ insert k t, f i x) = fun x => f k x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert hk
    have hft : ∀ i ∈ t, Integrable (f i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [heq, integral_add (hf k (Finset.mem_insert_self k t)) (integrable_sum_fg t f hft), ih hft,
      Finset.sum_insert hk]

private lemma hmLe_add_fg {N : ℝ} {P : Profile} (hP : P.IsStrip) {m : ℕ}
    {f g : ℝ × ℝ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : HmLe N P m f A) (hg : HmLe N P m g B) :
    HmLe N P m (fun q => f q + g q) (((m + 1 : ℕ) : ℝ) * (A + B)) := by
  have hcyl : cylMeasure N P = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
    unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; rfl
  have hfi : IntegrableOn f (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) volume := by
    rw [IntegrableOn, ← hcyl]; exact hf.1
  have hgi : IntegrableOn g (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) volume := by
    rw [IntegrableOn, ← hcyl]; exact hg.1
  exact hmLeRaw_add hP.lo_pos hA hB hfi hgi hf hg

private lemma fullGalH_norm_le_of_weighted_sq {lo hi : ℝ} {N K r : ℕ} (hN : 1 ≤ N)
    {U : FullGalH lo hi K r} {C A : ℝ} (hC : 0 < C) (hA : 0 ≤ A)
    (hpars : (2 * π * (N : ℝ)) * ‖U.1‖ ^ 2 +
        (π * (N : ℝ)) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, (‖(U.2 n).1‖ ^ 2 + ‖(U.2 n).2‖ ^ 2) ≤
        C * A ^ 2) :
    ‖U‖ ≤ (√C / √(π * (N : ℝ))) * A := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hpiN : 0 < π * (N : ℝ) := by positivity
  set B : ℝ := (√C / √(π * (N : ℝ))) * A
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hB_sq : (π * (N : ℝ)) * B ^ 2 = C * A ^ 2 := by
    dsimp only [B]
    rw [mul_pow, div_pow, Real.sq_sqrt hC.le, Real.sq_sqrt hpiN.le]
    field_simp [hpiN.ne']
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · have hnn : 0 ≤ (π * (N : ℝ)) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K}, (‖(U.2 n).1‖ ^ 2 + ‖(U.2 n).2‖ ^ 2) :=
      mul_nonneg hpiN.le (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    have h2 : (π * (N : ℝ)) * ‖U.1‖ ^ 2 ≤ (2 * π * (N : ℝ)) * ‖U.1‖ ^ 2 := by
      nlinarith [sq_nonneg ‖U.1‖]
    have h1 : (π * (N : ℝ)) * ‖U.1‖ ^ 2 ≤ (π * (N : ℝ)) * B ^ 2 := by linarith
    exact (sq_le_sq₀ (norm_nonneg _) hB_nn).1 (le_of_mul_le_mul_left h1 hpiN)
  · rw [pi_norm_le_iff_of_nonneg hB_nn]
    intro n
    rw [Prod.norm_def]
    have hsingle : ‖(U.2 n).1‖ ^ 2 + ‖(U.2 n).2‖ ^ 2 ≤
        ∑ k : {k : ℕ // k ∈ Finset.Icc 1 K}, (‖(U.2 k).1‖ ^ 2 + ‖(U.2 k).2‖ ^ 2) :=
      Finset.single_le_sum
        (f := fun k : {k : ℕ // k ∈ Finset.Icc 1 K} => ‖(U.2 k).1‖ ^ 2 + ‖(U.2 k).2‖ ^ 2)
        (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ n)
    have h0_nn : 0 ≤ (2 * π * (N : ℝ)) * ‖U.1‖ ^ 2 := by positivity
    have h2 : (π * (N : ℝ)) * (‖(U.2 n).1‖ ^ 2 + ‖(U.2 n).2‖ ^ 2) ≤
        (π * (N : ℝ)) * ∑ k : {k : ℕ // k ∈ Finset.Icc 1 K}, (‖(U.2 k).1‖ ^ 2 + ‖(U.2 k).2‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsingle hpiN.le
    have h1 : (π * (N : ℝ)) * (‖(U.2 n).1‖ ^ 2 + ‖(U.2 n).2‖ ^ 2) ≤ (π * (N : ℝ)) * B ^ 2 := by linarith
    have hterm : ‖(U.2 n).1‖ ^ 2 + ‖(U.2 n).2‖ ^ 2 ≤ B ^ 2 := le_of_mul_le_mul_left h1 hpiN
    refine max_le ?_ ?_
    · exact (sq_le_sq₀ (norm_nonneg _) hB_nn).1 (by linarith [sq_nonneg ‖(U.2 n).2‖])
    · exact (sq_le_sq₀ (norm_nonneg _) hB_nn).1 (by linarith [sq_nonneg ‖(U.2 n).1‖])

lemma fullGalSynth_add {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {N K r : ℕ} (hr : 1 ≤ r)
    (U V : FullGalH lo hi K r) {q : ℝ × ℝ} (hq : q.2 ∈ symE lo hi) :
    fullGalSynth N K r (U + V) q = fullGalSynth N K r U q + fullGalSynth N K r V q := by
  unfold fullGalSynth trigSumH1D
  rw [Prod.fst_add, H1D.derivRep_add_pt hlo hlt r U.1 V.1 hr hq]
  have hsum : ∑ n ∈ Finset.Icc 1 K,
      (H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then ((U + V).2 ⟨n, h⟩).1 else 0) 0 q.2 *
        cos ((n : ℝ) * q.1 / N) +
       H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then ((U + V).2 ⟨n, h⟩).2 else 0) 0 q.2 *
        sin ((n : ℝ) * q.1 / N)) =
      (∑ n ∈ Finset.Icc 1 K,
        (H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).1 else 0) 0 q.2 *
          cos ((n : ℝ) * q.1 / N) +
         H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).2 else 0) 0 q.2 *
          sin ((n : ℝ) * q.1 / N))) +
      (∑ n ∈ Finset.Icc 1 K,
        (H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).1 else 0) 0 q.2 *
          cos ((n : ℝ) * q.1 / N) +
         H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then (V.2 ⟨n, h⟩).2 else 0) 0 q.2 *
          sin ((n : ℝ) * q.1 / N))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [dite_eq_left hn, Prod.snd_add, Pi.add_apply, Prod.fst_add]
    rw [H1D.derivRep_add_pt hlo hlt r _ _ hr hq, H1D.derivRep_add_pt hlo hlt r _ _ hr hq]
    ring
  rw [hsum]; ring

lemma fullGalSynth_smul {lo hi : ℝ} (hlo : 0 < lo) {N K r : ℕ} (hr : 1 ≤ r)
    (t : ℝ) (U : FullGalH lo hi K r) {q : ℝ × ℝ} (hq : q.2 ∈ symE lo hi) :
    fullGalSynth N K r (t • U) q = t * fullGalSynth N K r U q := by
  unfold fullGalSynth trigSumH1D
  rw [Prod.smul_fst, H1D.derivRep_smul_pt hlo r t U.1 hr hq, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [dite_eq_left hn, Prod.smul_snd, Pi.smul_apply, Prod.smul_fst]
  rw [H1D.derivRep_smul_pt hlo r t _ hr hq, H1D.derivRep_smul_pt hlo r t _ hr hq]
  ring

lemma fullGalSynth_zero {lo hi : ℝ} (hlo : 0 < lo) {N K r : ℕ} (hr : 1 ≤ r)
    {q : ℝ × ℝ} (hq : q.2 ∈ symE lo hi) :
    fullGalSynth N K r (0 : FullGalH lo hi K r) q = 0 := by
  have := fullGalSynth_smul (N := N) (K := K) hlo hr 0 (0 : FullGalH lo hi K r) hq
  simpa using this

lemma fullGalSynth_sub {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {N K r : ℕ} (hr : 1 ≤ r)
    (U V : FullGalH lo hi K r) {q : ℝ × ℝ} (hq : q.2 ∈ symE lo hi) :
    fullGalSynth N K r (U - V) q = fullGalSynth N K r U q - fullGalSynth N K r V q := by
  rw [sub_eq_add_neg, fullGalSynth_add hlo hlt hr _ _ hq,
    show -V = (-1 : ℝ) • V from (neg_one_smul ℝ V).symm,
    fullGalSynth_smul hlo hr (-1) V hq]
  ring

lemma fullGalSynth_inclCLM {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {N K r₁ r₂ : ℕ}
    (hr₁ : 1 ≤ r₁) (hr : r₁ ≤ r₂) (U : FullGalH lo hi K r₂) {q : ℝ × ℝ} (hq : q.2 ∈ symE lo hi) :
    fullGalSynth N K r₁ (fullGalInclCLM hlo hlt K hr U) q = fullGalSynth N K r₂ U q := by
  unfold fullGalSynth trigSumH1D
  congr 1
  · exact (H1D.inclCLM_derivRep hlo hlt hr U.1 0 (Nat.zero_le r₁)).2 hr₁ q.2 hq
  · refine Finset.sum_congr rfl fun n hn => ?_
    simp only [dite_eq_left hn, fullGalInclCLM, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
    rw [(H1D.inclCLM_derivRep hlo hlt hr (U.2 ⟨n, hn⟩).1 0 (Nat.zero_le r₁)).2 hr₁ q.2 hq,
        (H1D.inclCLM_derivRep hlo hlt hr (U.2 ⟨n, hn⟩).2 0 (Nat.zero_le r₁)).2 hr₁ q.2 hq]

/-- Pointwise evaluation CLM `U ↦ fullGalSynth N K r U q` for `q.2 ∈ symE lo hi`. -/
def fullGalEvalCLM {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (N K r : ℕ) (hr : 1 ≤ r)
    (q : ℝ × ℝ) (hq : q.2 ∈ symE lo hi) : FullGalH lo hi K r →L[ℝ] ℝ :=
  let ev := H1D.evalCLM hlo hlt r 0 hr q.2 hq
  (ev.comp (ContinuousLinearMap.fst ℝ _ _)) +
    ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
      ((cos ((n.1 : ℝ) * q.1 / N) • (ev.comp (ContinuousLinearMap.fst ℝ _ _))) +
       (sin ((n.1 : ℝ) * q.1 / N) • (ev.comp (ContinuousLinearMap.snd ℝ _ _)))).comp
        ((ContinuousLinearMap.proj n).comp (ContinuousLinearMap.snd ℝ _ _))

lemma fullGalEvalCLM_apply {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (N K r : ℕ) (hr : 1 ≤ r)
    (q : ℝ × ℝ) (hq : q.2 ∈ symE lo hi) (U : FullGalH lo hi K r) :
    fullGalEvalCLM hlo hlt N K r hr q hq U = fullGalSynth N K r U q := by
  have hsum : ∀ (s : Finset {n : ℕ // n ∈ Finset.Icc 1 K}) (L : {n : ℕ // n ∈ Finset.Icc 1 K} → FullGalH lo hi K r →L[ℝ] ℝ),
      (∑ i ∈ s, L i) U = ∑ i ∈ s, L i U := by
    intro s L; classical
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (L a U + ·) ih
  unfold fullGalEvalCLM fullGalSynth trigSumH1D
  change H1D.evalCLM hlo hlt r 0 hr q.2 hq U.1 + (∑ n ∈ (Finset.univ : Finset {n : ℕ // n ∈ Finset.Icc 1 K}),
      ((cos ((n.1 : ℝ) * q.1 / N) • (H1D.evalCLM hlo hlt r 0 hr q.2 hq).comp (ContinuousLinearMap.fst ℝ _ _)) +
       (sin ((n.1 : ℝ) * q.1 / N) • (H1D.evalCLM hlo hlt r 0 hr q.2 hq).comp (ContinuousLinearMap.snd ℝ _ _))).comp
        ((ContinuousLinearMap.proj n).comp (ContinuousLinearMap.snd ℝ _ _))) U = _
  rw [H1D.evalCLM_apply, hsum Finset.univ, ← Finset.sum_attach (Finset.Icc 1 K)]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  change cos ((n.1 : ℝ) * q.1 / N) * H1D.evalCLM hlo hlt r 0 hr q.2 hq (U.2 n).1 +
      sin ((n.1 : ℝ) * q.1 / N) * H1D.evalCLM hlo hlt r 0 hr q.2 hq (U.2 n).2 = _
  dsimp only
  rw [H1D.evalCLM_apply, H1D.evalCLM_apply, dite_eq_left n.2, dite_eq_left n.2]; ring

/-- Exact horizontal derivative identity `dxFn (fullGalSynth U) q = fullGalSynth (fullGalDxCLM U) q`. -/
lemma dxFn_fullGalSynth {lo hi : ℝ} (hlo : 0 < lo) {N K r : ℕ} (hr : 1 ≤ r)
    (U : FullGalH lo hi K r) {q : ℝ × ℝ} (hq : q.2 ∈ symE lo hi) :
    dxFn (fullGalSynth N K r U) q = fullGalSynth N K r (fullGalDxCLM N K r U) q := by
  have hterm : ∀ n ∈ Finset.Icc 1 K,
      HasDerivAt (fun x : ℝ =>
          H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).1 else 0) 0 q.2 *
            cos ((n : ℝ) * x / N) +
          H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).2 else 0) 0 q.2 *
            sin ((n : ℝ) * x / N))
        (H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then ((fullGalDxCLM N K r U).2 ⟨n, h⟩).1 else 0) 0 q.2 *
            cos ((n : ℝ) * q.1 / N) +
         H1D.derivRep lo hi r (if h : n ∈ Finset.Icc 1 K then ((fullGalDxCLM N K r U).2 ⟨n, h⟩).2 else 0) 0 q.2 *
            sin ((n : ℝ) * q.1 / N)) q.1 := fun n hn => by
    have hlin : HasDerivAt (fun x : ℝ => (n : ℝ) * x / (N : ℝ)) ((n : ℝ) / (N : ℝ)) q.1 := by
      have h1 := ((hasDerivAt_id q.1).const_mul (n : ℝ)).div_const (N : ℝ)
      simpa [mul_one] using h1
    have hc := (Real.hasDerivAt_cos ((n : ℝ) * q.1 / N)).comp q.1 hlin |>.const_mul
      (H1D.derivRep lo hi r (U.2 ⟨n, hn⟩).1 0 q.2)
    have hs := (Real.hasDerivAt_sin ((n : ℝ) * q.1 / N)).comp q.1 hlin |>.const_mul
      (H1D.derivRep lo hi r (U.2 ⟨n, hn⟩).2 0 q.2)
    have hadd := hc.add hs
    simp only [dite_eq_left hn, fullGalDxCLM, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_snd']
    change HasDerivAt _
      (H1D.derivRep lo hi r (((n : ℝ) / N) • (U.2 ⟨n, hn⟩).2) 0 q.2 * cos ((n : ℝ) * q.1 / N) +
       H1D.derivRep lo hi r (-((n : ℝ) / N) • (U.2 ⟨n, hn⟩).1) 0 q.2 * sin ((n : ℝ) * q.1 / N)) q.1
    rw [H1D.derivRep_smul_pt hlo r _ _ hr hq, H1D.derivRep_smul_pt hlo r _ _ hr hq]
    convert hadd using 1
    · funext x; simp only [Pi.add_apply, Function.comp_apply]
    · ring
  have hsum := HasDerivAt.fun_sum hterm
  have hfull := (hasDerivAt_const q.1 (H1D.derivRep lo hi r U.1 0 q.2)).add hsum
  have h0_zero : H1D.derivRep lo hi r (fullGalDxCLM N K r U).1 0 q.2 = 0 := by
    change H1D.derivRep lo hi r 0 0 q.2 = 0
    have := H1D.derivRep_smul_pt hlo r 0 (0 : H1D lo hi r) hr hq
    simpa using this
  unfold dxFn fullGalSynth trigSumH1D
  rw [h0_zero, zero_add]
  convert hfull.deriv using 1
  simp

/-- `fullGalSynth N K r U` is `ContDiffOn ℝ ((r - 1 : ℕ) : WithTop ℕ∞)` on `univ ×ˢ P.E` (hence `C¹`
for `r ≥ 2`!). -/
lemma fullGalSynth_contDiffOn {P : Profile} (hP : P.IsStrip) {N K r : ℕ} (hr : 2 ≤ r)
    (U : FullGalH P.lo P.hi K r) :
    ContDiffOn ℝ ((r - 1 : ℕ) : WithTop ℕ∞) (fullGalSynth N K r U) (univ ×ˢ P.E) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have h1d : ∀ u : H1D P.lo P.hi r,
      ContDiffOn ℝ ((r - 1 : ℕ) : WithTop ℕ∞) (H1D.derivRep P.lo P.hi r u 0) P.E := fun u => by
    obtain ⟨⟨hpos, _⟩, ⟨hneg, _⟩⟩ := H1D_contDiffOn_derivRep_branches hlo hlt r u (r - 1) 0 (by omega)
    intro y hy
    rw [hE] at hy
    rcases hy with h1 | h2
    · have hy0 : y ∈ Iio (0 : ℝ) := Set.mem_Iio.2 (by linarith [h1.2, hlo])
      have hmem : Icc (-P.hi) (-P.lo) ∈ 𝓝[P.E] y := by
        rw [hE]
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hy0), self_mem_nhdsWithin] with t ht0 htE
        rcases htE with h | h
        · exact h
        · exfalso; linarith [h.1, hlo, Set.mem_Iio.1 ht0]
      exact (hneg y h1).mono_of_mem_nhdsWithin hmem
    · have hy0 : y ∈ Ioi (0 : ℝ) := Set.mem_Ioi.2 (lt_of_lt_of_le hlo h2.1)
      have hmem : Icc P.lo P.hi ∈ 𝓝[P.E] y := by
        rw [hE]
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hy0), self_mem_nhdsWithin] with t ht0 htE
        rcases htE with h | h
        · exfalso; linarith [h.2, hlo, Set.mem_Ioi.1 ht0]
        · exact h
      exact (hpos y h2).mono_of_mem_nhdsWithin hmem
  have hcomp_y : ∀ u : H1D P.lo P.hi r,
      ContDiffOn ℝ ((r - 1 : ℕ) : WithTop ℕ∞) (fun q : ℝ × ℝ => H1D.derivRep P.lo P.hi r u 0 q.2)
        (univ ×ˢ P.E) := fun u =>
    (h1d u).comp contDiff_snd.contDiffOn fun q hq => hq.2
  have hcos_cd : ∀ n : ℕ, ContDiff ℝ ((r - 1 : ℕ) : WithTop ℕ∞) (fun q : ℝ × ℝ => cos ((n : ℝ) * q.1 / N)) := fun n =>
    (Real.contDiff_cos.of_le le_top).comp (((contDiff_const.mul contDiff_fst).div_const _))
  have hsin_cd : ∀ n : ℕ, ContDiff ℝ ((r - 1 : ℕ) : WithTop ℕ∞) (fun q : ℝ × ℝ => sin ((n : ℝ) * q.1 / N)) := fun n =>
    (Real.contDiff_sin.of_le le_top).comp (((contDiff_const.mul contDiff_fst).div_const _))
  unfold fullGalSynth trigSumH1D
  refine (hcomp_y U.1).add (ContDiffOn.sum fun n _ => ?_)
  exact ((hcomp_y _).mul (hcos_cd n).contDiffOn).add ((hcomp_y _).mul (hsin_cd n).contDiffOn)

/-- Fixed-`(N, K)` `HmLe N P r` bound for `fullGalSynth N K r U`:
`∃ C_K > 0, ∀ U, HmLe N P r (fullGalSynth N K r U) (C_K * ‖U‖)`.
Obtained in 20 lines by splitting `0 ≤ n ≤ min K (3 N / 2)` (`EarlyLowAssembly.hmLe_trigSum_H1D`)
and `3 N / 2 < n ≤ K` (`HighGalerkin.exists_galSynth_hmLeRaw_bound`)! -/
lemma exists_fullGalSynth_hmLe_bound {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ U : FullGalH P.lo P.hi K r,
      HmLe (N : ℝ) P r (fullGalSynth N K r U) (C_K * ‖U‖) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  obtain ⟨C_syn, hCsyn_pos, hSyn⟩ := hmLe_trigSum_H1D hP r hr
  obtain ⟨C_hi, hChi_pos, hHi⟩ := exists_galSynth_hmLeRaw_bound hlo hlt (N := N) (K := K) (r := r) hN hr
  let M : ℕ := min K (3 * N / 2)
  have hM_le : M ≤ 3 * N / 2 := min_le_right _ _
  have hM_leK : M ≤ K := min_le_left _ _
  let C_low : ℝ := C_syn * √((2 * π * (N : ℝ)) + (π * (N : ℝ)) * (2 * (M : ℝ)))
  have hClow_pos : 0 < C_low := by
    dsimp only [C_low]
    refine mul_pos hCsyn_pos (Real.sqrt_pos.2 (by positivity))
  refine ⟨((r + 1 : ℕ) : ℝ) * (C_low + C_hi), mul_pos (Nat.cast_pos.2 (by omega)) (add_pos_of_pos_of_nonneg hClow_pos hChi_pos), fun U => ?_⟩
  let aLow : ℕ → H1D P.lo P.hi r := fun n => if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).1 else 0
  let bLow : ℕ → H1D P.lo P.hi r := fun n => if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).2 else 0
  let Uhi : GalH P.lo P.hi N K r := fun n =>
    U.2 ⟨n.1, Finset.mem_Icc.2 ⟨(highFinset_pos hN n.2).1, (highFinset_pos hN n.2).2.1⟩⟩
  have hUhi_norm : ‖Uhi‖ ≤ ‖U‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg U)]
    intro n
    exact (norm_le_pi_norm U.2 ⟨n.1, Finset.mem_Icc.2 ⟨(highFinset_pos hN n.2).1, (highFinset_pos hN n.2).2.1⟩⟩).trans
      (norm_snd_le U)
  have hlow_hm : HmLe (N : ℝ) P r (trigSumH1D N M r U.1 aLow bLow) (C_low * ‖U‖) := by
    have h1 := hSyn hN hM_le U.1 aLow bLow
    refine hmLeRaw_mono_bound (by positivity) ?_ h1
    have hnorm0 : ‖U.1‖ ^ 2 ≤ ‖U‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le U) 2
    have hsum_le : ∑ n ∈ Finset.Icc 1 M, (‖aLow n‖ ^ 2 + ‖bLow n‖ ^ 2) ≤ (2 * (M : ℝ)) * ‖U‖ ^ 2 := by
      have hterm : ∀ n ∈ Finset.Icc 1 M, ‖aLow n‖ ^ 2 + ‖bLow n‖ ^ 2 ≤ 2 * ‖U‖ ^ 2 := fun n hn => by
        have hnK : n ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hn).1, (Finset.mem_Icc.1 hn).2.trans hM_leK⟩
        simp only [aLow, bLow, dite_eq_left hnK]
        have ha : ‖(U.2 ⟨n, hnK⟩).1‖ ^ 2 ≤ ‖U‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le _).trans ((norm_le_pi_norm U.2 _).trans (norm_snd_le U))) 2
        have hb : ‖(U.2 ⟨n, hnK⟩).2‖ ^ 2 ≤ ‖U‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le _).trans ((norm_le_pi_norm U.2 _).trans (norm_snd_le U))) 2
        linarith
      calc ∑ n ∈ Finset.Icc 1 M, (‖aLow n‖ ^ 2 + ‖bLow n‖ ^ 2)
          ≤ ∑ _n ∈ Finset.Icc 1 M, (2 * ‖U‖ ^ 2) := Finset.sum_le_sum hterm
        _ = ((Finset.Icc 1 M).card : ℝ) * (2 * ‖U‖ ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (2 * (M : ℝ)) * ‖U‖ ^ 2 := by rw [Nat.card_Icc, show M + 1 - 1 = M by omega]; ring
    have hrad : (2 * π * (N : ℝ)) * ‖U.1‖ ^ 2 + (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (‖aLow n‖ ^ 2 + ‖bLow n‖ ^ 2) ≤
        ((2 * π * (N : ℝ)) + (π * (N : ℝ)) * (2 * (M : ℝ))) * ‖U‖ ^ 2 := by
      have h1' : (2 * π * (N : ℝ)) * ‖U.1‖ ^ 2 ≤ (2 * π * (N : ℝ)) * ‖U‖ ^ 2 := by gcongr
      have h2' : (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (‖aLow n‖ ^ 2 + ‖bLow n‖ ^ 2) ≤
          (π * (N : ℝ)) * ((2 * (M : ℝ)) * ‖U‖ ^ 2) := by gcongr
      linarith
    calc C_syn * √((2 * π * (N : ℝ)) * ‖U.1‖ ^ 2 + (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (‖aLow n‖ ^ 2 + ‖bLow n‖ ^ 2))
        ≤ C_syn * √(((2 * π * (N : ℝ)) + (π * (N : ℝ)) * (2 * (M : ℝ))) * ‖U‖ ^ 2) := by
          gcongr
      _ = C_syn * (√((2 * π * (N : ℝ)) + (π * (N : ℝ)) * (2 * (M : ℝ))) * ‖U‖) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg U)]
      _ = C_low * ‖U‖ := by dsimp only [C_low]; ring
  have hhi_hm : HmLe (N : ℝ) P r (galSynth N K r Uhi) (C_hi * ‖U‖) :=
    hmLeRaw_mono_bound (by positivity) (mul_le_mul_of_nonneg_left hUhi_norm hChi_pos) (hHi Uhi)
  have hsum_hm := hmLe_add_fg hP (by positivity) (by positivity) hlow_hm hhi_hm
  -- Show `fullGalSynth N K r U q = trigSumH1D N M r U.1 aLow bLow q + galSynth N K r Uhi q` for all `q.2 ∈ P.E`!
  have hEq : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      fullGalSynth N K r U q = trigSumH1D N M r U.1 aLow bLow q + galSynth N K r Uhi q := fun q hq => by
    unfold fullGalSynth trigSumH1D
    rw [galSynth_of_mem N K r Uhi hq]
    have hdisj : Disjoint (Finset.Icc 1 M) (highFinset N K) := by
      refine Finset.disjoint_left.2 fun n h1 h2 => ?_
      have hn1 : n ≤ 3 * N / 2 := (Finset.mem_Icc.1 h1).2.trans hM_le
      have hn2 : 3 * N < 2 * n := (mem_highFinset.1 h2).2
      omega
    have hunion : Finset.Icc 1 M ∪ highFinset N K = Finset.Icc 1 K := by
      ext n; simp only [Finset.mem_union, Finset.mem_Icc, mem_highFinset]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans hM_leK⟩
        · exact ⟨by omega, h1⟩
      · rintro ⟨h1, h2⟩
        by_cases h : 2 * n ≤ 3 * N
        · left; exact ⟨h1, le_min h2 (by omega)⟩
        · right; exact ⟨h2, by omega⟩
    have hsum_split : ∑ n ∈ Finset.Icc 1 K,
        (H1D.derivRep P.lo P.hi r (aLow n) 0 q.2 * cos ((n : ℝ) * q.1 / N) +
         H1D.derivRep P.lo P.hi r (bLow n) 0 q.2 * sin ((n : ℝ) * q.1 / N)) =
        (∑ n ∈ Finset.Icc 1 M,
          (H1D.derivRep P.lo P.hi r (aLow n) 0 q.2 * cos ((n : ℝ) * q.1 / N) +
           H1D.derivRep P.lo P.hi r (bLow n) 0 q.2 * sin ((n : ℝ) * q.1 / N))) +
        (∑ n ∈ highFinset N K,
          (H1D.derivRep P.lo P.hi r (aLow n) 0 q.2 * cos ((n : ℝ) * q.1 / N) +
           H1D.derivRep P.lo P.hi r (bLow n) 0 q.2 * sin ((n : ℝ) * q.1 / N))) := by
      rw [← hunion, Finset.sum_union hdisj]
    change H1D.derivRep P.lo P.hi r U.1 0 q.2 +
        ∑ n ∈ Finset.Icc 1 K,
          (H1D.derivRep P.lo P.hi r (aLow n) 0 q.2 * cos ((n : ℝ) * q.1 / N) +
           H1D.derivRep P.lo P.hi r (bLow n) 0 q.2 * sin ((n : ℝ) * q.1 / N)) = _
    rw [hsum_split, add_assoc]
    congr 1; congr 1
    rw [← Finset.sum_attach (highFinset N K)]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hnK : n.1 ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨(highFinset_pos hN n.2).1, (highFinset_pos hN n.2).2.1⟩
    simp only [aLow, bLow, dite_eq_left hnK, Uhi]
  have hcongr_hm : HmLe (N : ℝ) P r (fullGalSynth N K r U) (((r + 1 : ℕ) : ℝ) * (C_low * ‖U‖ + C_hi * ‖U‖)) := by
    have hae : (fun q => trigSumH1D N M r U.1 aLow bLow q + galSynth N K r Uhi q) =ᵐ[cylMeasure (N : ℝ) P]
        fullGalSynth N K r U := by
      have hcyl : cylMeasure (N : ℝ) P = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ P.E) := by
        unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      rw [hcyl]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      exact (hEq q hq.2).symm
    refine ⟨hsum_hm.1.congr hae, ?_⟩
    have hweak_eq : ∀ i j : ℕ, weakL2 (N : ℝ) P i j (fullGalSynth N K r U) =
        weakL2 (N : ℝ) P i j (fun q => trigSumH1D N M r U.1 aLow bLow q + galSynth N K r Uhi q) := fun i j => by
      unfold weakL2
      refine iSup_congr fun ψ => congrArg ENNReal.ofReal (congrArg abs (integral_congr_ae ?_))
      filter_upwards [hae] with q hq; rw [hq]
    unfold hmSq at hsum_hm ⊢
    simp_rw [hweak_eq]
    exact hsum_hm.2
  exact hmLeRaw_mono_bound (by positivity) (le_of_eq (by ring)) hcongr_hm

/-- **Projection bound, pointwise representation, and linearity for `fullGalProj`:**
wraps `EarlyLowAssembly.extractModes_of_hmLe` cleanly! -/
theorem fullGalProj_props {P : Profile} (hP : P.IsStrip) (r : ℕ) (hr : 1 ≤ r) :
    ∃ C_ext : ℝ, 0 < C_ext ∧
      ∀ {N K : ℕ} (_hN : 1 ≤ N) {f : ℝ × ℝ → ℝ} {A : ℝ} (_hA : 0 ≤ A),
        ContinuousOn f (univ ×ˢ P.E) → HmLe (N : ℝ) P r f A →
        let U := fullGalProj P.lo P.hi N K r f
        (∀ y ∈ P.E, H1D.derivRep P.lo P.hi r U.1 0 y = fMode0Raw N f y) ∧
        (∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, ∀ y ∈ P.E,
          H1D.derivRep P.lo P.hi r (U.2 n).1 0 y = fModeCosRaw N n.1 f y ∧
          H1D.derivRep P.lo P.hi r (U.2 n).2 0 y = fModeSinRaw N n.1 f y) ∧
        (2 * π * (N : ℝ)) * ‖U.1‖ ^ 2 +
          (π * (N : ℝ)) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
            (‖(U.2 n).1‖ ^ 2 + ‖(U.2 n).2‖ ^ 2) ≤ C_ext * A ^ 2 ∧
        ‖U‖ ≤ (√C_ext / √(π * (N : ℝ))) * A := by
  obtain ⟨C_ext, hC_pos, hExt⟩ := extractModes_of_hmLe hP r hr
  refine ⟨C_ext, hC_pos, fun {N K} hN {f A} hA hf_cont hf_hm => ?_⟩
  obtain ⟨h0, hcs, hpars⟩ := hExt hN (M := K) hA hf_cont hf_hm
  have hsum_eq : (∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
      (‖((fullGalProj P.lo P.hi N K r f).2 n).1‖ ^ 2 + ‖((fullGalProj P.lo P.hi N K r f).2 n).2‖ ^ 2)) =
      ∑ n ∈ Finset.Icc 1 K,
        (‖extractH1D P.lo P.hi r (fModeCosRaw N n f)‖ ^ 2 + ‖extractH1D P.lo P.hi r (fModeSinRaw N n f)‖ ^ 2) := by
    rw [← Finset.sum_attach (Finset.Icc 1 K)]; rfl
  have hparsU : (2 * π * (N : ℝ)) * ‖(fullGalProj P.lo P.hi N K r f).1‖ ^ 2 +
      (π * (N : ℝ)) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
        (‖((fullGalProj P.lo P.hi N K r f).2 n).1‖ ^ 2 + ‖((fullGalProj P.lo P.hi N K r f).2 n).2‖ ^ 2) ≤
      C_ext * A ^ 2 := by
    rw [hsum_eq]; exact hpars
  exact ⟨h0, fun n y hy => hcs n.1 n.2 y hy, hparsU,
    fullGalH_norm_le_of_weighted_sq hN hC_pos hA hparsU⟩

/-- Exact linearity of `fullGalProj` on `ContinuousOn` + `HmLe N P r` functions. -/
lemma fullGalProj_add_smul {P : Profile} (hP : P.IsStrip) {N K r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    {f g : ℝ × ℝ → ℝ} {Af Ag : ℝ} (hAf : 0 ≤ Af) (hAg : 0 ≤ Ag)
    (hf_c : ContinuousOn f (univ ×ˢ P.E)) (hg_c : ContinuousOn g (univ ×ˢ P.E))
    (hf_h : HmLe (N : ℝ) P r f Af) (hg_h : HmLe (N : ℝ) P r g Ag) (t : ℝ) :
    fullGalProj P.lo P.hi N K r (fun q => f q + t * g q) =
      fullGalProj P.lo P.hi N K r f + t • fullGalProj P.lo P.hi N K r g := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  obtain ⟨_, _, hExt⟩ := fullGalProj_props hP r hr
  obtain ⟨hf0, hfcs, _, _⟩ := hExt (K := K) hN hAf hf_c hf_h
  obtain ⟨hg0, hgcs, _, _⟩ := hExt (K := K) hN hAg hg_c hg_h
  have h2piN : (0 : ℝ) ≤ 2 * π * N := by positivity
  have hint_f : ∀ y ∈ P.E, ∀ w : ℝ → ℝ, Continuous w →
      IntervalIntegrable (fun x => f (x, y) * w x) volume 0 (2 * π * N) := fun y hy w hw =>
    (((hf_c.comp (continuous_id.prodMk continuous_const).continuousOn fun x _ => ⟨trivial, hy⟩).mul
      hw.continuousOn).mono (subset_univ _)).intervalIntegrable_of_Icc h2piN
  have hint_g : ∀ y ∈ P.E, ∀ w : ℝ → ℝ, Continuous w →
      IntervalIntegrable (fun x => g (x, y) * w x) volume 0 (2 * π * N) := fun y hy w hw =>
    (((hg_c.comp (continuous_id.prodMk continuous_const).continuousOn fun x _ => ⟨trivial, hy⟩).mul
      hw.continuousOn).mono (subset_univ _)).intervalIntegrable_of_Icc h2piN
  have h0_eq : ∀ y ∈ P.E, fMode0Raw N (fun q => f q + t * g q) y = fMode0Raw N f y + t * fMode0Raw N g y := fun y hy => by
    unfold fMode0Raw
    have h1 := hint_f y hy (fun _ => 1) continuous_const
    have h2 := hint_g y hy (fun _ => 1) continuous_const
    simp only [mul_one] at h1 h2
    rw [intervalIntegral.integral_add h1 (h2.const_mul t), intervalIntegral.integral_const_mul]; ring
  have hcos_eq : ∀ (n : ℕ), ∀ y ∈ P.E,
      fModeCosRaw N n (fun q => f q + t * g q) y = fModeCosRaw N n f y + t * fModeCosRaw N n g y := fun n y hy => by
    unfold fModeCosRaw
    have heq : (fun x => (f (x, y) + t * g (x, y)) * cos ((n : ℝ) * x / N)) =
        fun x => f (x, y) * cos ((n : ℝ) * x / N) + t * (g (x, y) * cos ((n : ℝ) * x / N)) := by
      funext x; ring
    rw [heq, intervalIntegral.integral_add (hint_f y hy _ (by fun_prop))
      ((hint_g y hy _ (by fun_prop)).const_mul t), intervalIntegral.integral_const_mul]; ring
  have hsin_eq : ∀ (n : ℕ), ∀ y ∈ P.E,
      fModeSinRaw N n (fun q => f q + t * g q) y = fModeSinRaw N n f y + t * fModeSinRaw N n g y := fun n y hy => by
    unfold fModeSinRaw
    have heq : (fun x => (f (x, y) + t * g (x, y)) * sin ((n : ℝ) * x / N)) =
        fun x => f (x, y) * sin ((n : ℝ) * x / N) + t * (g (x, y) * sin ((n : ℝ) * x / N)) := by
      funext x; ring
    rw [heq, intervalIntegral.integral_add (hint_f y hy _ (by fun_prop))
      ((hint_g y hy _ (by fun_prop)).const_mul t), intervalIntegral.integral_const_mul]; ring
  apply Prod.ext
  · refine extractH1D_eq_unique hlo hlt fun y hy => ?_
    rw [Prod.fst_add, Prod.smul_fst, H1D.derivRep_add_pt hlo hlt r _ _ hr hy,
      H1D.derivRep_smul_pt hlo r t _ hr hy, hf0 y hy, hg0 y hy, h0_eq y hy]
  · funext n
    apply Prod.ext
    · refine extractH1D_eq_unique hlo hlt fun y hy => ?_
      rw [Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply, Prod.fst_add, Prod.smul_fst,
        H1D.derivRep_add_pt hlo hlt r _ _ hr hy, H1D.derivRep_smul_pt hlo r t _ hr hy,
        (hfcs n y hy).1, (hgcs n y hy).1, hcos_eq n.1 y hy]
    · refine extractH1D_eq_unique hlo hlt fun y hy => ?_
      rw [Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply, Prod.snd_add, Prod.smul_snd,
        H1D.derivRep_add_pt hlo hlt r _ _ hr hy, H1D.derivRep_smul_pt hlo r t _ hr hy,
        (hfcs n y hy).2, (hgcs n y hy).2, hsin_eq n.1 y hy]

/-- Exact idempotence `fullGalProj (fullGalSynth U) = U`. -/
lemma fullGalProj_fullGalSynth {P : Profile} (hP : P.IsStrip) {N K r : ℕ} (hN : 1 ≤ N) (_hr : 1 ≤ r)
    (U : FullGalH P.lo P.hi K r) :
    fullGalProj P.lo P.hi N K r (fullGalSynth N K r U) = U := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have h2piN_ne : (2 * π * (N : ℝ)) ≠ 0 := by positivity
  have hpiN_ne : (π * (N : ℝ)) ≠ 0 := by positivity
  have hint_trig : ∀ (w : ℝ → ℝ), Continuous w → ∀ y : ℝ,
      (∫ x in (0 : ℝ)..(2 * π * N), fullGalSynth N K r U (x, y) * w x) =
      H1D.derivRep P.lo P.hi r U.1 0 y * (∫ x in (0 : ℝ)..(2 * π * N), w x) +
      ∑ k ∈ Finset.Icc 1 K,
        (H1D.derivRep P.lo P.hi r (if h : k ∈ Finset.Icc 1 K then (U.2 ⟨k, h⟩).1 else 0) 0 y *
          (∫ x in (0 : ℝ)..(2 * π * N), cos ((k : ℝ) * x / N) * w x) +
         H1D.derivRep P.lo P.hi r (if h : k ∈ Finset.Icc 1 K then (U.2 ⟨k, h⟩).2 else 0) 0 y *
          (∫ x in (0 : ℝ)..(2 * π * N), sin ((k : ℝ) * x / N) * w x)) := fun w hw y => by
    have hexp : (fun x => fullGalSynth N K r U (x, y) * w x) =
        fun x => H1D.derivRep P.lo P.hi r U.1 0 y * w x +
          ∑ k ∈ Finset.Icc 1 K,
            (H1D.derivRep P.lo P.hi r (if h : k ∈ Finset.Icc 1 K then (U.2 ⟨k, h⟩).1 else 0) 0 y *
              (cos ((k : ℝ) * x / N) * w x) +
             H1D.derivRep P.lo P.hi r (if h : k ∈ Finset.Icc 1 K then (U.2 ⟨k, h⟩).2 else 0) 0 y *
              (sin ((k : ℝ) * x / N) * w x)) := by
      funext x; unfold fullGalSynth trigSumH1D; rw [add_mul, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    have hsum_cont : Continuous (fun x => ∑ k ∈ Finset.Icc 1 K,
        (H1D.derivRep P.lo P.hi r (if h : k ∈ Finset.Icc 1 K then (U.2 ⟨k, h⟩).1 else 0) 0 y *
          (cos ((k : ℝ) * x / N) * w x) +
         H1D.derivRep P.lo P.hi r (if h : k ∈ Finset.Icc 1 K then (U.2 ⟨k, h⟩).2 else 0) 0 y *
          (sin ((k : ℝ) * x / N) * w x))) :=
      continuous_sum_fg (Finset.Icc 1 K)
        (fun k x =>
          H1D.derivRep P.lo P.hi r (if h : k ∈ Finset.Icc 1 K then (U.2 ⟨k, h⟩).1 else 0) 0 y *
            (cos ((k : ℝ) * x / N) * w x) +
          H1D.derivRep P.lo P.hi r (if h : k ∈ Finset.Icc 1 K then (U.2 ⟨k, h⟩).2 else 0) 0 y *
            (sin ((k : ℝ) * x / N) * w x))
        fun k _ =>
          (continuous_const.mul ((by fun_prop : Continuous fun x => cos ((k : ℝ) * x / N)).mul hw)).add
          (continuous_const.mul ((by fun_prop : Continuous fun x => sin ((k : ℝ) * x / N)).mul hw))
    rw [hexp, intervalIntegral.integral_add ((hw.const_mul _).intervalIntegrable _ _)
      (hsum_cont.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,
      intervalIntegral_sum_fg (Finset.Icc 1 K)
        (fun k x =>
          H1D.derivRep P.lo P.hi r (if h : k ∈ Finset.Icc 1 K then (U.2 ⟨k, h⟩).1 else 0) 0 y *
            (cos ((k : ℝ) * x / N) * w x) +
          H1D.derivRep P.lo P.hi r (if h : k ∈ Finset.Icc 1 K then (U.2 ⟨k, h⟩).2 else 0) 0 y *
            (sin ((k : ℝ) * x / N) * w x))
        0 (2 * π * N) fun k _ =>
          ((continuous_const.mul ((by fun_prop : Continuous fun x => cos ((k : ℝ) * x / N)).mul hw)).add
           (continuous_const.mul ((by fun_prop : Continuous fun x => sin ((k : ℝ) * x / N)).mul hw))).intervalIntegrable _ _]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hi1 : IntervalIntegrable (fun x =>
        H1D.derivRep P.lo P.hi r (if h : k ∈ Finset.Icc 1 K then (U.2 ⟨k, h⟩).1 else 0) 0 y *
          (cos ((k : ℝ) * x / N) * w x)) volume 0 (2 * π * N) :=
      (by fun_prop : Continuous fun x =>
        H1D.derivRep P.lo P.hi r (if h : k ∈ Finset.Icc 1 K then (U.2 ⟨k, h⟩).1 else 0) 0 y *
          (cos ((k : ℝ) * x / N) * w x)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x =>
        H1D.derivRep P.lo P.hi r (if h : k ∈ Finset.Icc 1 K then (U.2 ⟨k, h⟩).2 else 0) 0 y *
          (sin ((k : ℝ) * x / N) * w x)) volume 0 (2 * π * N) :=
      (by fun_prop : Continuous fun x =>
        H1D.derivRep P.lo P.hi r (if h : k ∈ Finset.Icc 1 K then (U.2 ⟨k, h⟩).2 else 0) 0 y *
          (sin ((k : ℝ) * x / N) * w x)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  apply Prod.ext
  · refine extractH1D_eq_unique hlo hlt fun y _ => ?_
    unfold fMode0Raw
    have h1 := hint_trig (fun _ => 1) continuous_const y
    simp only [mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    rw [h1]
    have hsum0 : ∑ k ∈ Finset.Icc 1 K,
        (H1D.derivRep P.lo P.hi r (if h : k ∈ Finset.Icc 1 K then (U.2 ⟨k, h⟩).1 else 0) 0 y *
          (∫ x in (0 : ℝ)..(2 * π * N), cos ((k : ℝ) * x / N)) +
         H1D.derivRep P.lo P.hi r (if h : k ∈ Finset.Icc 1 K then (U.2 ⟨k, h⟩).2 else 0) 0 y *
          (∫ x in (0 : ℝ)..(2 * π * N), sin ((k : ℝ) * x / N))) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
      rw [show (∫ x in (0 : ℝ)..(2 * π * N), cos ((k : ℝ) * x / N)) = 0 from by
            simpa using integral_cos_int_div N hN (k : ℤ) (by omega),
          show (∫ x in (0 : ℝ)..(2 * π * N), sin ((k : ℝ) * x / N)) = 0 from by
            simpa using integral_sin_int_div N hN (k : ℤ)]
      ring
    rw [hsum0, add_zero]; field_simp [h2piN_ne]
  · funext n
    have hn1 : 1 ≤ n.1 := (Finset.mem_Icc.1 n.2).1
    apply Prod.ext
    · refine extractH1D_eq_unique hlo hlt fun y _ => ?_
      unfold fModeCosRaw
      rw [hint_trig (fun x => cos ((n.1 : ℝ) * x / N)) (by fun_prop) y]
      rw [show (∫ x in (0 : ℝ)..(2 * π * N), cos ((n.1 : ℝ) * x / N)) = 0 from by
            simpa using integral_cos_int_div N hN (n.1 : ℤ) (by omega),
          mul_zero, zero_add]
      rw [Finset.sum_eq_single n.1]
      · simp only [dite_eq_left n.2]
        have hsc : (∫ x in (0 : ℝ)..(2 * π * N), sin ((n.1 : ℝ) * x / N) * cos ((n.1 : ℝ) * x / N)) = 0 := by
          have : (fun x => sin ((n.1 : ℝ) * x / N) * cos ((n.1 : ℝ) * x / N)) =
              fun x => cos ((n.1 : ℝ) * x / N) * sin ((n.1 : ℝ) * x / N) := by funext x; ring
          rw [this, integral_cos_mul_sin N hN n.1 n.1]
        rw [integral_cos_mul_cos N hN n.1 n.1 hn1 hn1, ite_eq_left rfl, hsc, mul_zero, add_zero]
        field_simp [hpiN_ne]
      · intro k hk hne
        have hsc : (∫ x in (0 : ℝ)..(2 * π * N), sin ((k : ℝ) * x / N) * cos ((n.1 : ℝ) * x / N)) = 0 := by
          have : (fun x => sin ((k : ℝ) * x / N) * cos ((n.1 : ℝ) * x / N)) =
              fun x => cos ((n.1 : ℝ) * x / N) * sin ((k : ℝ) * x / N) := by funext x; ring
          rw [this, integral_cos_mul_sin N hN n.1 k]
        rw [integral_cos_mul_cos N hN k n.1 (Finset.mem_Icc.1 hk).1 hn1, ite_eq_right hne, hsc]; ring
      · intro hnot; exact absurd n.2 hnot
    · refine extractH1D_eq_unique hlo hlt fun y _ => ?_
      unfold fModeSinRaw
      rw [hint_trig (fun x => sin ((n.1 : ℝ) * x / N)) (by fun_prop) y]
      rw [show (∫ x in (0 : ℝ)..(2 * π * N), sin ((n.1 : ℝ) * x / N)) = 0 from by
            simpa using integral_sin_int_div N hN (n.1 : ℤ),
          mul_zero, zero_add]
      rw [Finset.sum_eq_single n.1]
      · simp only [dite_eq_left n.2]
        rw [integral_cos_mul_sin N hN n.1 n.1,
          integral_sin_mul_sin N hN n.1 n.1 hn1 hn1, ite_eq_left rfl, mul_zero, zero_add]
        field_simp [hpiN_ne]
      · intro k hk hne
        rw [integral_cos_mul_sin N hN k n.1,
          integral_sin_mul_sin N hN k n.1 (Finset.mem_Icc.1 hk).1 hn1, ite_eq_right hne]; ring
      · intro hnot; exact absurd n.2 hnot

/-- **Time-measurability of `s ↦ fullGalProj (f s)`** into `FullGalH` from pointwise measurability
of `s ↦ f s p` + spatial `ContinuousOn` + uniform `HmLe N P r` bound! -/
theorem aestronglyMeasurable_fullGalProj {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) {I : Set ℝ} (hI : MeasurableSet I)
    {f : ℝ → ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hcont : ∀ s ∈ I, ContinuousOn (f s) (univ ×ˢ P.E))
    (hhm : ∀ s ∈ I, HmLe (N : ℝ) P r (f s) A)
    (hmeas : ∀ p : ℝ × ℝ, p.2 ∈ P.E → AEStronglyMeasurable (fun s => f s p) (volume.restrict I)) :
    AEStronglyMeasurable (fun s => fullGalProj P.lo P.hi N K r (f s)) (volume.restrict I) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have h2piN : (0 : ℝ) ≤ 2 * π * N := by positivity
  obtain ⟨C_ext, hC_pos, hExt⟩ := fullGalProj_props hP r hr
  have hmode_m : ∀ (w : ℝ → ℝ), Continuous w → ∀ y ∈ P.E,
      AEStronglyMeasurable (fun s => ∫ x in (0 : ℝ)..(2 * π * N), f s (x, y) * w x) (volume.restrict I) :=
    fun w hw y hy =>
      aestronglyMeasurable_intervalIntegral_Icc (F := fun s x => f s (x, y) * w x) hI h2piN
        (fun s hs => (((hcont s hs).comp (continuous_id.prodMk continuous_const).continuousOn
          fun x _ => ⟨trivial, hy⟩).mul hw.continuousOn).mono (subset_univ _))
        (fun x _ => (hmeas (x, y) hy).mul aestronglyMeasurable_const)
  have h0_m : AEStronglyMeasurable (fun s => (fullGalProj P.lo P.hi N K r (f s)).1) (volume.restrict I) := by
    refine PassageAux.aestronglyMeasurable_H1D_of_pointwise hlo hlt hr fun y hy => ?_
    have hm := (hmode_m (fun _ => 1) continuous_const y hy).const_mul (2 * π * (N : ℝ))⁻¹
    refine hm.congr ?_
    filter_upwards [ae_restrict_mem hI] with s hs
    have hrep := (hExt (K := K) hN hA (hcont s hs) (hhm s hs)).1 y hy
    rw [hrep]; unfold fMode0Raw; simp
  have hpi_m : AEStronglyMeasurable (fun s => (fullGalProj P.lo P.hi N K r (f s)).2) (volume.restrict I) := by
    refine aestronglyMeasurable_finPi fun n => ?_
    have hc_m : AEStronglyMeasurable (fun s => ((fullGalProj P.lo P.hi N K r (f s)).2 n).1) (volume.restrict I) := by
      refine PassageAux.aestronglyMeasurable_H1D_of_pointwise hlo hlt hr fun y hy => ?_
      have hm := (hmode_m (fun x => cos ((n.1 : ℝ) * x / N)) (by fun_prop) y hy).const_mul (π * (N : ℝ))⁻¹
      refine hm.congr ?_
      filter_upwards [ae_restrict_mem hI] with s hs
      exact ((hExt (K := K) hN hA (hcont s hs) (hhm s hs)).2.1 n y hy).1.symm
    have hs_m : AEStronglyMeasurable (fun s => ((fullGalProj P.lo P.hi N K r (f s)).2 n).2) (volume.restrict I) := by
      refine PassageAux.aestronglyMeasurable_H1D_of_pointwise hlo hlt hr fun y hy => ?_
      have hm := (hmode_m (fun x => sin ((n.1 : ℝ) * x / N)) (by fun_prop) y hy).const_mul (π * (N : ℝ))⁻¹
      refine hm.congr ?_
      filter_upwards [ae_restrict_mem hI] with s hs
      exact ((hExt (K := K) hN hA (hcont s hs) (hhm s hs)).2.1 n y hy).2.symm
    exact hc_m.prodMk hs_m
  exact h0_m.prodMk hpi_m

/-- Modewise flat linearized graph operator `fullGalFlatOp` on `FullGalH S.P.lo S.P.hi K r`
(mode `0 ↦ 0`, mode `n ≥ 1 ↦ graphOpPair hS r (lam * n / N) B`). -/
def fullGalFlatOp {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (N K r : ℕ) (hN : 1 ≤ N)
    {lam : ℝ} (hlam : 0 < lam) (B : ℝ) :
    FullGalH S.P.lo S.P.hi K r →L[ℝ] FullGalH S.P.lo S.P.hi K r :=
  (0 : FullGalH S.P.lo S.P.hi K r →L[ℝ] H1D S.P.lo S.P.hi r).prod
    ((ContinuousLinearMap.pi fun n : {n : ℕ // n ∈ Finset.Icc 1 K} =>
      have hκ : 0 < lam * (n.1 : ℝ) / N := by
        have hn1 : 1 ≤ n.1 := (Finset.mem_Icc.1 n.2).1
        positivity
      (graphOpPair hS r hκ B).comp (ContinuousLinearMap.proj n)).comp
      (ContinuousLinearMap.snd ℝ _ _))

/-- Exact identity `flatL ϱ S.P lam B (fullGalSynth U) q = fullGalSynth (fullGalFlatOp U) q`! -/
theorem flatL_fullGalSynth (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N K r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) {lam : ℝ} (hlam : 0 < lam) (B : ℝ)
    (U : FullGalH S.P.lo S.P.hi K r) {q : ℝ × ℝ} (hq : q.2 ∈ S.P.E) :
    flatL ϱ S.P lam B (fullGalSynth N K r U) q =
      fullGalSynth N K r (fullGalFlatOp hS N K r hN hlam B U) q := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  have hp_cd := profileP_contDiff hS.strip
  have hp_z := profileP_zero_outside hS.strip
  let a₀ : ℝ → ℝ := fun y => H1D.derivRep S.P.lo S.P.hi r U.1 0 y
  let a : ℕ → ℝ → ℝ := fun n y =>
    if h : n ∈ Finset.Icc 1 K then H1D.derivRep S.P.lo S.P.hi r (U.2 ⟨n, h⟩).1 0 y else 0
  let b : ℕ → ℝ → ℝ := fun n y =>
    if h : n ∈ Finset.Icc 1 K then H1D.derivRep S.P.lo S.P.hi r (U.2 ⟨n, h⟩).2 0 y else 0
  have ha0_lp : MemLp a₀ 2 (volume.restrict S.P.E) :=
    H1D.derivRep_memLp hlo hlt r U.1 0 (Nat.zero_le r)
  have ha_lp : ∀ n ∈ Finset.Icc 1 K, MemLp (a n) 2 (volume.restrict S.P.E) := fun n hn => by
    have heq : a n = H1D.derivRep S.P.lo S.P.hi r (U.2 ⟨n, hn⟩).1 0 := funext fun y => dite_eq_left hn
    rw [heq]; exact H1D.derivRep_memLp hlo hlt r (U.2 ⟨n, hn⟩).1 0 (Nat.zero_le r)
  have hb_lp : ∀ n ∈ Finset.Icc 1 K, MemLp (b n) 2 (volume.restrict S.P.E) := fun n hn => by
    have heq : b n = H1D.derivRep S.P.lo S.P.hi r (U.2 ⟨n, hn⟩).2 0 := funext fun y => dite_eq_left hn
    rw [heq]; exact H1D.derivRep_memLp hlo hlt r (U.2 ⟨n, hn⟩).2 0 (Nat.zero_le r)
  have hZ_eq : fullGalSynth N K r U = fun p =>
      a₀ p.2 + ∑ n ∈ Finset.Icc 1 K,
        (a n p.2 * cos ((n : ℝ) * p.1 / N) + b n p.2 * sin ((n : ℝ) * p.1 / N)) := by
    funext p; unfold fullGalSynth trigSumH1D
    congr 1; refine Finset.sum_congr rfl fun n hn => by simp only [a, b, dite_eq_left hn]
  rw [hZ_eq]
  have hflat := flatL_finset_trigSum ϱ hS hlam B hN K a₀ a b ha0_lp ha_lp hb_lp q hq
  rw [hflat]
  unfold fullGalSynth trigSumH1D
  have h0_zero : H1D.derivRep S.P.lo S.P.hi r (fullGalFlatOp hS N K r hN hlam B U).1 0 q.2 = 0 := by
    change H1D.derivRep S.P.lo S.P.hi r 0 0 q.2 = 0
    have := H1D.derivRep_smul_pt hlo r 0 (0 : H1D S.P.lo S.P.hi r) hr hq
    simpa using this
  rw [h0_zero, zero_add]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
  have hκ : 0 < lam * (n : ℝ) / N := by positivity
  simp only [dite_eq_left hn, fullGalFlatOp, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply, graphOpPair_apply]
  rw [H1D_derivRep_neg_pt hlo r _ hr hq, H1D.derivRep_smul_pt hlo r _ _ hr hq,
    H1D.derivRep_smul_pt hlo r _ _ hr hq,
    graphOpSingle_derivRep_zero_pt hS hr hκ B (U.2 ⟨n, hn⟩).2 hq,
    graphOpSingle_derivRep_zero_pt hS hr hκ B (U.2 ⟨n, hn⟩).1 hq]
  have ha_eq : ∀ y, a n y = H1D.derivRep S.P.lo S.P.hi r (U.2 ⟨n, hn⟩).1 0 y := fun y => dite_eq_left hn
  have hb_eq : ∀ y, b n y = H1D.derivRep S.P.lo S.P.hi r (U.2 ⟨n, hn⟩).2 0 y := fun y => dite_eq_left hn
  simp_rw [ha_eq, hb_eq]
  ring

/-- Weight multiplication CLM `u ↦ (y ↦ Real.sign y * P.φ y * derivL2 0 u y)` from `H1D P.lo P.hi r` to `L2E P.lo P.hi`. -/
def wtdH1DCLM {P : Profile} (hP : P.IsStrip) (r : ℕ) :
    H1D P.lo P.hi r →L[ℝ] L2E P.lo P.hi :=
  let hlo := hP.lo_pos
  let hlt := hP.lo_lt_hi
  let Mφ : ℝ := max (sSup ((fun y => |P.φ y|) '' P.E)) 1
  have hφ_bd : ∀ y ∈ P.E, |P.φ y| ≤ Mφ := fun y hy => by
    have hcomp : IsCompact ((fun t => |P.φ t|) '' P.E) :=
      (isCompact_symE hlo).image hP.φ_smooth.continuous.abs
    exact (le_csSup hcomp.bddAbove ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  have hMφ_pos : 0 < Mφ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let mulW : L2E P.lo P.hi →L[ℝ] L2E P.lo P.hi :=
    have hmem : ∀ u : L2E P.lo P.hi,
        MemLp (fun y => Real.sign y * P.φ y * (u : ℝ → ℝ) y) 2 (volume.restrict (symE P.lo P.hi)) := fun u => by
      have hm_sg : Measurable Real.sign := by
        have : Real.sign = fun y => if y < 0 then -1 else if 0 < y then 1 else 0 := by
          funext y; rcases lt_trichotomy y 0 with h | rfl | h
          · simp [Real.sign_of_neg h, h]
          · simp
          · simp [Real.sign_of_pos h, h, not_lt.2 h.le]
        rw [this]
        exact Measurable.ite measurableSet_Iio measurable_const
          (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
      have hm : AEStronglyMeasurable (fun y => Real.sign y * P.φ y * (u : ℝ → ℝ) y)
          (volume.restrict (symE P.lo P.hi)) :=
        ((hm_sg.mul hP.φ_smooth.continuous.measurable).aestronglyMeasurable).mul (Lp.aestronglyMeasurable u)
      refine (Lp.memLp u).norm.const_mul Mφ |>.mono' hm ?_
      filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
      have hsg1 : |Real.sign y| ≤ 1 := by
        rcases lt_trichotomy y 0 with h | rfl | h
        · rw [Real.sign_of_neg h]; norm_num
        · simp
        · rw [Real.sign_of_pos h]; norm_num
      calc |Real.sign y| * |P.φ y| * |(u : ℝ → ℝ) y|
          ≤ 1 * Mφ * |(u : ℝ → ℝ) y| := by
            have := hφ_bd y hy
            gcongr
        _ = Mφ * |(u : ℝ → ℝ) y| := by rw [one_mul]
    LinearMap.mkContinuous
      { toFun := fun u => (hmem u).toLp _
        map_add' := fun u v => by
          refine Lp.ext ?_
          filter_upwards [MemLp.coeFn_toLp (hmem (u + v)),
            Lp.coeFn_add ((hmem u).toLp _) ((hmem v).toLp _),
            MemLp.coeFn_toLp (hmem u), MemLp.coeFn_toLp (hmem v),
            Lp.coeFn_add u v] with y h1 h2 h3 h4 h5
          rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]; ring
        map_smul' := fun t u => by
          refine Lp.ext ?_
          filter_upwards [MemLp.coeFn_toLp (hmem (t • u)),
            Lp.coeFn_smul t ((hmem u).toLp _),
            MemLp.coeFn_toLp (hmem u), Lp.coeFn_smul t u] with y h1 h2 h3 h4
          rw [h1, RingHom.id_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.smul_apply, smul_eq_mul]; ring }
      Mφ
      (fun u => by
        refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [L2E_norm_sq_eq_symE hlo, mul_pow, L2E_norm_sq_eq_symE hlo, ← integral_const_mul]
        have heq : (∫ y in symE P.lo P.hi, ((hmem u).toLp _ : ℝ → ℝ) y ^ 2) =
            ∫ y in symE P.lo P.hi, (Real.sign y * P.φ y * (u : ℝ → ℝ) y) ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp (hmem u)] with y hy; rw [hy]
        rw [heq]
        refine setIntegral_mono_on (hmem u).integrable_sq ((Lp.memLp u).integrable_sq.const_mul _)
          (measurableSet_symE hlo) fun y hy => ?_
        have hsg2 : Real.sign y ^ 2 ≤ 1 := by
          rcases lt_trichotomy y 0 with h | rfl | h
          · rw [Real.sign_of_neg h]; norm_num
          · simp
          · rw [Real.sign_of_pos h]; norm_num
        have hφ2 : P.φ y ^ 2 ≤ Mφ ^ 2 := by
          rw [← sq_abs (P.φ y)]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bd y hy) 2
        rw [mul_pow, mul_pow]
        have h1 : Real.sign y ^ 2 * P.φ y ^ 2 ≤ 1 * Mφ ^ 2 :=
          mul_le_mul hsg2 hφ2 (sq_nonneg _) zero_le_one
        nlinarith [sq_nonneg ((u : ℝ → ℝ) y)])
  mulW.comp (H1D.derivL2CLM hlo hlt r 0)

lemma wtdH1DCLM_coeFn {P : Profile} (hP : P.IsStrip) (r : ℕ) (u : H1D P.lo P.hi r) :
    ((wtdH1DCLM hP r u : L2E P.lo P.hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE P.lo P.hi)]
      fun y => Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r u 0 y := by
  dsimp only [wtdH1DCLM, ContinuousLinearMap.comp_apply, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  filter_upwards [MemLp.coeFn_toLp (f := fun y => Real.sign y * P.φ y *
      ((H1D.derivL2CLM hP.lo_pos hP.lo_lt_hi r 0 u : L2E P.lo P.hi) : ℝ → ℝ) y) _,
    H1D.derivL2CLM_coeFn hP.lo_pos hP.lo_lt_hi r 0 (Nat.zero_le r) u]
    with y h1 h2
  rw [h1, h2]

/-- Exact match: `evenPartCLM (wtdH1DCLM u) = evenSignL2CLM (derivL2CLM 0 u)` and
`oddPartCLM (wtdH1DCLM u) = oddSignL2CLM (derivL2CLM 0 u)`! -/
lemma even_odd_wtdH1DCLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (r : ℕ)
    (u : H1D S.P.lo S.P.hi r) :
    evenPartCLM hS.strip.lo_pos hS.strip.lo_lt_hi.le (wtdH1DCLM hS.strip r u) =
      evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 u) ∧
    oddPartCLM hS.strip.lo_pos hS.strip.lo_lt_hi.le (wtdH1DCLM hS.strip r u) =
      oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi r 0 u) := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  have hsub : Icc S.P.lo S.P.hi ⊆ symE S.P.lo S.P.hi := by
    rw [symE_eq_union hlo]; exact subset_union_right
  have hmp_neg : MeasurePreserving (fun y : ℝ => -y) (volume.restrict (symE S.P.lo S.P.hi))
      (volume.restrict (symE S.P.lo S.P.hi)) := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' symE S.P.lo S.P.hi = symE S.P.lo S.P.hi := by
      ext y; simp [symE]
    have h := (Measure.measurePreserving_neg volume).restrict_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (symE S.P.lo S.P.hi)
    rwa [hpre] at h
  have hw_pos := ae_mono (Measure.restrict_mono hsub le_rfl) (wtdH1DCLM_coeFn hS.strip r u)
  have hw_neg := ae_mono (Measure.restrict_mono hsub le_rfl)
    (hmp_neg.quasiMeasurePreserving.ae (wtdH1DCLM_coeFn hS.strip r u))
  have hd_pos := ae_mono (Measure.restrict_mono hsub le_rfl)
    (H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le r) u)
  have hd_neg := ae_mono (Measure.restrict_mono hsub le_rfl)
    (hmp_neg.quasiMeasurePreserving.ae (H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le r) u))
  constructor
  · refine L2Eplus.ext ?_
    filter_upwards [evenPartCLM_coeFn hlo hlt.le (wtdH1DCLM hS.strip r u),
      evenSignL2CLM_coeFn hS (H1D.derivL2CLM hlo hlt r 0 u),
      hw_pos, hw_neg, hd_pos, hd_neg, ae_restrict_mem measurableSet_Icc] with y he1 he2 hwp hwn hdp hdn hy
    have hypos : 0 < y := lt_of_lt_of_le hlo hy.1
    rw [he1, he2, hwp, hwn, hdp, hdn, Real.sign_of_pos hypos, Real.sign_of_neg (neg_lt_zero.2 hypos),
      hS.strip.φ_even y]; ring
  · refine L2Eplus.ext ?_
    filter_upwards [oddPartCLM_coeFn hlo hlt.le (wtdH1DCLM hS.strip r u),
      oddSignL2CLM_coeFn hS (H1D.derivL2CLM hlo hlt r 0 u),
      hw_pos, hw_neg, hd_pos, hd_neg, ae_restrict_mem measurableSet_Icc] with y ho1 ho2 hwp hwn hdp hdn hy
    have hypos : 0 < y := lt_of_lt_of_le hlo hy.1
    rw [ho1, ho2, hwp, hwn, hdp, hdn, Real.sign_of_pos hypos, Real.sign_of_neg (neg_lt_zero.2 hypos),
      hS.strip.φ_even y]; ring

/-- **Weighted-mode extraction CLM** `fullGalToModeVec B hB : FullGalH →L[ℝ] ModeVec S.P B`
for any band `B ⊆ Finset.Icc 1 K`. -/
def fullGalToModeVec {P : Profile} (hP : P.IsStrip) (K r : ℕ)
    (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K) :
    FullGalH P.lo P.hi K r →L[ℝ] ModeVec P B :=
  let W := wtdH1DCLM hP r
  let pairToMode : (H1D P.lo P.hi r × H1D P.lo P.hi r) →L[ℝ] ModeH P :=
    LinearMap.mkContinuous
      { toFun := fun ab => WithLp.toLp 2 (W ab.1, W ab.2)
        map_add' := fun x y => by apply WithLp.ofLp_injective; apply Prod.ext <;> simp [map_add]
        map_smul' := fun t x => by apply WithLp.ofLp_injective; apply Prod.ext <;> simp [map_smul] }
      (√2 * ‖W‖)
      (fun ab => by
        have hsq : ‖WithLp.toLp 2 (W ab.1, W ab.2)‖ ^ 2 ≤ (√2 * ‖W‖ * ‖ab‖) ^ 2 := by
          rw [withLp_prod_norm_sq, mul_pow, mul_pow, Real.sq_sqrt two_pos.le]
          dsimp only [WithLp.ofLp_toLp]
          have h1 : ‖W ab.1‖ ^ 2 ≤ (‖W‖ * ‖ab‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((W.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (norm_fst_le ab) (norm_nonneg W))) 2
          have h2 : ‖W ab.2‖ ^ 2 ≤ (‖W‖ * ‖ab‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((W.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (norm_snd_le ab) (norm_nonneg W))) 2
          rw [mul_pow] at h1 h2; linarith
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq)
  LinearMap.mkContinuous
    { toFun := fun U => WithLp.toLp 2 fun n : B => pairToMode (U.2 ⟨n.1, hB n.2⟩)
      map_add' := fun U V => by
        ext n; change pairToMode ((U + V).2 ⟨n.1, hB n.2⟩) = pairToMode (U.2 _) + pairToMode (V.2 _)
        exact map_add pairToMode _ _
      map_smul' := fun t U => by
        ext n; change pairToMode ((t • U).2 ⟨n.1, hB n.2⟩) = t • pairToMode (U.2 _)
        exact map_smul pairToMode t _ }
    (√(B.card : ℝ) * (√2 * ‖W‖))
    (fun U => by
      have hsq : ‖WithLp.toLp 2 (fun n : B => pairToMode (U.2 ⟨n.1, hB n.2⟩))‖ ^ 2 ≤
          (√(B.card : ℝ) * (√2 * ‖W‖) * ‖U‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have hterm : ∀ n : B, ‖pairToMode (U.2 ⟨n.1, hB n.2⟩)‖ ^ 2 ≤ (√2 * ‖W‖ * ‖U‖) ^ 2 := fun n => by
          have h1 : ‖pairToMode (U.2 ⟨n.1, hB n.2⟩)‖ ≤ √2 * ‖W‖ * ‖U‖ := by
            calc ‖pairToMode (U.2 ⟨n.1, hB n.2⟩)‖
                ≤ ‖pairToMode‖ * ‖U.2 ⟨n.1, hB n.2⟩‖ := pairToMode.le_opNorm _
              _ ≤ (√2 * ‖W‖) * ‖U‖ := mul_le_mul
                  (LinearMap.mkContinuous_norm_le _ (by positivity) _)
                  ((norm_le_pi_norm U.2 ⟨n.1, hB n.2⟩).trans (norm_snd_le U))
                  (norm_nonneg _) (by positivity)
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        calc ∑ n : B, ‖pairToMode (U.2 ⟨n.1, hB n.2⟩)‖ ^ 2
            ≤ ∑ _n : B, (√2 * ‖W‖ * ‖U‖) ^ 2 := Finset.sum_le_sum fun n _ => hterm n
          _ = (B.card : ℝ) * (√2 * ‖W‖ * ‖U‖) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          _ = (√(B.card : ℝ) * (√2 * ‖W‖) * ‖U‖) ^ 2 := by
              symm; rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq)

/-- **Exact intertwining** between `fullGalFlatOp` (unweighted `H1D`) and `FrozenBands.flatModeOpCLM`
(weighted `ModeH`) on EVERY mode `n ∈ B ⊆ Finset.Icc 1 K`! -/
theorem fullGalToModeVec_flatOp {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N K r : ℕ} (hN : 1 ≤ N) {lamf : ℝ} (hlamf : 0 < lamf)
    (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K) (U : FullGalH S.P.lo S.P.hi K r) (n : B) :
    fullGalToModeVec hS.strip K r B hB (fullGalFlatOp hS N K r hN hlamf 0 U) n =
      flatModeOpCLM hS (show 0 < lamf * (n.1 : ℝ) / N by
        have := (Finset.mem_Icc.1 (hB n.2)).1; positivity)
        (fullGalToModeVec hS.strip K r B hB U n) := by
  have hn1 : 1 ≤ n.1 := (Finset.mem_Icc.1 (hB n.2)).1
  have hκ : 0 < lamf * (n.1 : ℝ) / N := by positivity
  -- Apply `toPair12CLM` (injective because `ofPair12CLM` is a left inverse!) to both sides:
  have hinj : Function.Injective (toPair12CLM hS.strip) :=
    Function.LeftInverse.injective (ofPair12_toPair12 hS.strip)
  apply hinj
  rw [toPair12_flatModeOpCLM hS hκ]
  -- Compare Pair 1 and Pair 2 using `even_odd_wtdH1DCLM` + `toPair1CLM_graphOpPair` / `toPair2CLM_graphOpPair`!
  let ab := U.2 ⟨n.1, hB n.2⟩
  have h1 := toPair1CLM_graphOpPair hS r hκ le_rfl ab
  have h2 := toPair2CLM_graphOpPair hS r hκ le_rfl ab
  have hpair_eq : ∀ v : H1D S.P.lo S.P.hi r × H1D S.P.lo S.P.hi r,
      toPair12CLM hS.strip (WithLp.toLp 2 (wtdH1DCLM hS.strip r v.1, wtdH1DCLM hS.strip r v.2)) =
        WithLp.toLp 2 (WithLp.toLp 2 (toPair1CLM hS r v), WithLp.toLp 2 (toPair2CLM hS r v)) := fun v => by
    apply WithLp.ofLp_injective; apply Prod.ext
    · apply WithLp.ofLp_injective; apply Prod.ext
      · exact (even_odd_wtdH1DCLM hS r v.2).1
      · exact (even_odd_wtdH1DCLM hS r v.1).2
    · apply WithLp.ofLp_injective; apply Prod.ext
      · exact (even_odd_wtdH1DCLM hS r v.1).1
      · exact congrArg Neg.neg (even_odd_wtdH1DCLM hS r v.2).2
  change toPair12CLM hS.strip
      (WithLp.toLp 2 (wtdH1DCLM hS.strip r (graphOpPair hS r hκ 0 ab).1,
        wtdH1DCLM hS.strip r (graphOpPair hS r hκ 0 ab).2)) =
    WithLp.toLp 2
      (pairOpW hS hκ (toPair12CLM hS.strip (WithLp.toLp 2 (wtdH1DCLM hS.strip r ab.1, wtdH1DCLM hS.strip r ab.2))).ofLp.1,
       pairOpW hS hκ (toPair12CLM hS.strip (WithLp.toLp 2 (wtdH1DCLM hS.strip r ab.1, wtdH1DCLM hS.strip r ab.2))).ofLp.2)
  rw [hpair_eq (graphOpPair hS r hκ 0 ab), hpair_eq ab]
  apply WithLp.ofLp_injective; apply Prod.ext
  · apply WithLp.ofLp_injective; exact h1
  · apply WithLp.ofLp_injective; exact h2

/-- **Exact Parseval identity** for `wtdFn S.P (fullGalSynth N K r U)` in `L²(cylMeasure N S.P)`! -/
lemma wtdFn_fullGalSynth_L2_sq {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (U : FullGalH P.lo P.hi K r) :
    (∫ q, (wtdFn P (fullGalSynth N K r U) q) ^ 2 ∂(cylMeasure (N : ℝ) P)) =
      (2 * π * (N : ℝ)) * ‖wtdH1DCLM hP r U.1‖ ^ 2 +
      (π * (N : ℝ)) * ‖fullGalToModeVec hP K r (Finset.Icc 1 K) subset_rfl U‖ ^ 2 := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hcont : ContinuousOn (fun q : ℝ × ℝ => (wtdFn P (fullGalSynth N K r U) q) ^ 2) (univ ×ˢ P.E) := by
    have hsg : ContinuousOn (fun q : ℝ × ℝ => Real.sign q.2) (univ ×ˢ P.E) := by
      intro p hp
      have hne : p.2 ≠ 0 := by intro h0; have := hp.2.1; rw [h0, abs_zero] at this; linarith
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact (continuousAt_const.congr (by
          filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds h1] with q hq
          exact (Real.sign_of_neg hq).symm)).continuousWithinAt
      · exact (continuousAt_const.congr (by
          filter_upwards [((isOpen_Ioi (a := (0 : ℝ))).preimage continuous_snd).mem_nhds h2] with q hq
          exact (Real.sign_of_pos hq).symm)).continuousWithinAt
    exact ((hsg.mul (hP.φ_smooth.continuous.comp continuous_snd).continuousOn).mul
      (fullGalSynth_continuousOn hP hr U)).pow 2
  have hK : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) := isCompact_Icc.prod (isCompact_symE hlo)
  obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn (hcont.mono (Set.prod_mono (subset_univ _) subset_rfl))
  have hint : Integrable (fun q : ℝ × ℝ => (wtdFn P (fullGalSynth N K r U) q) ^ 2) (cylMeasure (N : ℝ) P) := by
    have hfin : IsFiniteMeasure (cylMeasure (N : ℝ) P) := isFiniteMeasure_cylMeas hlo
    have hcyl_eq : cylMeasure (N : ℝ) P = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
      unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; rfl
    refine (integrable_const (max M0 0)).mono' ?_ ?_
    · rw [hcyl_eq]
      exact (hcont.mono (Set.prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
        (measurableSet_Ioc.prod (measurableSet_symE hlo))
    · rw [hcyl_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      exact (hM0 q ⟨⟨hq.1.1.le, hq.1.2⟩, hq.2⟩).trans (le_max_left _ _)
  unfold cylMeasure
  rw [integral_prod_symm _ hint]
  -- Evaluate the inner `x`-integral for each `y ∈ P.E` by orthogonality of `{1, cos(nx/N), sin(nx/N)}`:
  have hinner : ∀ y : ℝ,
      (∫ x in Ioc (0 : ℝ) (2 * π * N), (wtdFn P (fullGalSynth N K r U) (x, y)) ^ 2) =
      (2 * π * (N : ℝ)) * (Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r U.1 0 y) ^ 2 +
      (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 K,
        ((Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).1 else 0) 0 y) ^ 2 +
         (Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).2 else 0) 0 y) ^ 2) := fun y => by
    rw [← intervalIntegral.integral_of_le (by positivity)]
    set c0 := Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r U.1 0 y
    let ca : ℕ → ℝ := fun n => Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).1 else 0) 0 y
    let cb : ℕ → ℝ := fun n => Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).2 else 0) 0 y
    have hval : ∀ x, wtdFn P (fullGalSynth N K r U) (x, y) =
        c0 + ∑ n ∈ Finset.Icc 1 K, (ca n * cos ((n : ℝ) * x / N) + cb n * sin ((n : ℝ) * x / N)) := fun x => by
      unfold wtdFn fullGalSynth trigSumH1D
      rw [mul_add, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun n _ => by dsimp only [ca, cb]; ring
    simp_rw [hval]
    have hparse : (∫ x in (0 : ℝ)..(2 * π * N),
        (c0 + ∑ n ∈ Finset.Icc 1 K, (ca n * cos ((n : ℝ) * x / N) + cb n * sin ((n : ℝ) * x / N))) ^ 2) =
        (2 * π * (N : ℝ)) * c0 ^ 2 + (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 K, (ca n ^ 2 + cb n ^ 2) := by
      let f_x : ℝ → ℝ := fun x =>
        c0 + ∑ n ∈ Finset.Icc 1 K, (ca n * cos ((n : ℝ) * x / N) + cb n * sin ((n : ℝ) * x / N))
      have hf_cont : Continuous f_x :=
        continuous_const.add (continuous_sum_fg (Finset.Icc 1 K)
          (fun n x => ca n * cos ((n : ℝ) * x / N) + cb n * sin ((n : ℝ) * x / N))
          fun n _ =>
            (continuous_const.mul (by fun_prop : Continuous fun x => cos ((n : ℝ) * x / N))).add
            (continuous_const.mul (by fun_prop : Continuous fun x => sin ((n : ℝ) * x / N))))
      have hsq : (fun x => f_x x ^ 2) = fun x =>
          c0 * f_x x + ∑ n ∈ Finset.Icc 1 K, (ca n * (f_x x * cos ((n : ℝ) * x / N)) +
            cb n * (f_x x * sin ((n : ℝ) * x / N))) := by
        funext x; dsimp only [f_x]; rw [sq, add_mul, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun n _ => by ring
      have hterm_int : ∀ (w : ℝ → ℝ), Continuous w →
          (∫ x in (0 : ℝ)..(2 * π * N), f_x x * w x) =
          c0 * (∫ x in (0 : ℝ)..(2 * π * N), w x) +
          ∑ k ∈ Finset.Icc 1 K,
            (ca k * (∫ x in (0 : ℝ)..(2 * π * N), cos ((k : ℝ) * x / N) * w x) +
             cb k * (∫ x in (0 : ℝ)..(2 * π * N), sin ((k : ℝ) * x / N) * w x)) := fun w hw => by
        have hexp : (fun x => f_x x * w x) = fun x => c0 * w x +
            ∑ k ∈ Finset.Icc 1 K, (ca k * (cos ((k : ℝ) * x / N) * w x) + cb k * (sin ((k : ℝ) * x / N) * w x)) := by
          funext x; dsimp only [f_x]; rw [add_mul, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun k _ => by ring
        have hsc : Continuous (fun x => ∑ k ∈ Finset.Icc 1 K,
            (ca k * (cos ((k : ℝ) * x / N) * w x) + cb k * (sin ((k : ℝ) * x / N) * w x))) :=
          continuous_sum_fg (Finset.Icc 1 K)
            (fun k x => ca k * (cos ((k : ℝ) * x / N) * w x) + cb k * (sin ((k : ℝ) * x / N) * w x))
            fun k _ =>
              (((by fun_prop : Continuous fun x => cos ((k : ℝ) * x / N)).mul hw).const_mul (ca k)).add
              (((by fun_prop : Continuous fun x => sin ((k : ℝ) * x / N)).mul hw).const_mul (cb k))
        rw [hexp, intervalIntegral.integral_add ((hw.const_mul c0).intervalIntegrable _ _)
          (hsc.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul,
          intervalIntegral_sum_fg (Finset.Icc 1 K)
            (fun k x => ca k * (cos ((k : ℝ) * x / N) * w x) + cb k * (sin ((k : ℝ) * x / N) * w x))
            0 (2 * π * N) fun k _ =>
              ((((by fun_prop : Continuous fun x => cos ((k : ℝ) * x / N)).mul hw).const_mul (ca k)).add
               (((by fun_prop : Continuous fun x => sin ((k : ℝ) * x / N)).mul hw).const_mul (cb k))).intervalIntegrable _ _]
        congr 1; refine Finset.sum_congr rfl fun k _ => ?_
        have hi1 : IntervalIntegrable (fun x => ca k * (cos ((k : ℝ) * x / N) * w x)) volume 0 (2 * π * N) :=
          (by fun_prop : Continuous fun x => ca k * (cos ((k : ℝ) * x / N) * w x)).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun x => cb k * (sin ((k : ℝ) * x / N) * w x)) volume 0 (2 * π * N) :=
          (by fun_prop : Continuous fun x => cb k * (sin ((k : ℝ) * x / N) * w x)).intervalIntegrable _ _
        rw [intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have h0_val : (∫ x in (0 : ℝ)..(2 * π * N), f_x x) = (2 * π * (N : ℝ)) * c0 := by
        have h1 := hterm_int (fun _ => 1) continuous_const
        simp only [mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
        rw [h1, Finset.sum_eq_zero fun k hk => by
          have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
          rw [show (∫ x in (0 : ℝ)..(2 * π * N), cos ((k : ℝ) * x / N)) = 0 from by
                simpa using integral_cos_int_div N hN (k : ℤ) (by omega),
              show (∫ x in (0 : ℝ)..(2 * π * N), sin ((k : ℝ) * x / N)) = 0 from by
                simpa using integral_sin_int_div N hN (k : ℤ)]
          ring, add_zero]; ring
      have hcos_val : ∀ n ∈ Finset.Icc 1 K,
          (∫ x in (0 : ℝ)..(2 * π * N), f_x x * cos ((n : ℝ) * x / N)) = (π * (N : ℝ)) * ca n := fun n hn => by
        have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
        rw [hterm_int _ (by fun_prop),
          show (∫ x in (0 : ℝ)..(2 * π * N), cos ((n : ℝ) * x / N)) = 0 from by
            simpa using integral_cos_int_div N hN (n : ℤ) (by omega),
          mul_zero, zero_add, Finset.sum_eq_single n]
        · have hsc : (∫ x in (0 : ℝ)..(2 * π * N), sin ((n : ℝ) * x / N) * cos ((n : ℝ) * x / N)) = 0 := by
            have : (fun x => sin ((n : ℝ) * x / N) * cos ((n : ℝ) * x / N)) =
                fun x => cos ((n : ℝ) * x / N) * sin ((n : ℝ) * x / N) := by funext x; ring
            rw [this, integral_cos_mul_sin N hN n n]
          rw [integral_cos_mul_cos N hN n n hn1 hn1, ite_eq_left rfl, hsc]; ring
        · intro k hk hne
          have hsc : (∫ x in (0 : ℝ)..(2 * π * N), sin ((k : ℝ) * x / N) * cos ((n : ℝ) * x / N)) = 0 := by
            have : (fun x => sin ((k : ℝ) * x / N) * cos ((n : ℝ) * x / N)) =
                fun x => cos ((n : ℝ) * x / N) * sin ((k : ℝ) * x / N) := by funext x; ring
            rw [this, integral_cos_mul_sin N hN n k]
          rw [integral_cos_mul_cos N hN k n (Finset.mem_Icc.1 hk).1 hn1, ite_eq_right hne, hsc]; ring
        · intro hnot; exact absurd hn hnot
      have hsin_val : ∀ n ∈ Finset.Icc 1 K,
          (∫ x in (0 : ℝ)..(2 * π * N), f_x x * sin ((n : ℝ) * x / N)) = (π * (N : ℝ)) * cb n := fun n hn => by
        have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
        rw [hterm_int _ (by fun_prop),
          show (∫ x in (0 : ℝ)..(2 * π * N), sin ((n : ℝ) * x / N)) = 0 from by
            simpa using integral_sin_int_div N hN (n : ℤ),
          mul_zero, zero_add, Finset.sum_eq_single n]
        · rw [integral_cos_mul_sin N hN n n, integral_sin_mul_sin N hN n n hn1 hn1, ite_eq_left rfl]; ring
        · intro k hk hne
          rw [integral_cos_mul_sin N hN k n, integral_sin_mul_sin N hN k n (Finset.mem_Icc.1 hk).1 hn1, ite_eq_right hne]; ring
        · intro hnot; exact absurd hn hnot
      have hsq_cont : Continuous (fun x => ∑ n ∈ Finset.Icc 1 K,
          (ca n * (f_x x * cos ((n : ℝ) * x / N)) + cb n * (f_x x * sin ((n : ℝ) * x / N)))) :=
        continuous_sum_fg (Finset.Icc 1 K)
          (fun n x => ca n * (f_x x * cos ((n : ℝ) * x / N)) + cb n * (f_x x * sin ((n : ℝ) * x / N)))
          fun n _ =>
            ((hf_cont.mul (by fun_prop : Continuous fun x => cos ((n : ℝ) * x / N))).const_mul (ca n)).add
            ((hf_cont.mul (by fun_prop : Continuous fun x => sin ((n : ℝ) * x / N))).const_mul (cb n))
      change (∫ x in (0 : ℝ)..(2 * π * N), f_x x ^ 2) = _
      rw [hsq, intervalIntegral.integral_add ((hf_cont.const_mul c0).intervalIntegrable _ _)
        (hsq_cont.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, h0_val,
        intervalIntegral_sum_fg (Finset.Icc 1 K)
          (fun n x => ca n * (f_x x * cos ((n : ℝ) * x / N)) + cb n * (f_x x * sin ((n : ℝ) * x / N)))
          0 (2 * π * N) fun n _ =>
            (((hf_cont.mul (by fun_prop : Continuous fun x => cos ((n : ℝ) * x / N))).const_mul (ca n)).add
             ((hf_cont.mul (by fun_prop : Continuous fun x => sin ((n : ℝ) * x / N))).const_mul (cb n))).intervalIntegrable _ _]
      rw [Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hi1 : IntervalIntegrable (fun x => ca n * (f_x x * cos ((n : ℝ) * x / N))) volume 0 (2 * π * N) :=
          (by fun_prop : Continuous fun x => ca n * (f_x x * cos ((n : ℝ) * x / N))).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun x => cb n * (f_x x * sin ((n : ℝ) * x / N))) volume 0 (2 * π * N) :=
          (by fun_prop : Continuous fun x => cb n * (f_x x * sin ((n : ℝ) * x / N))).intervalIntegrable _ _
        rw [intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          hcos_val n hn, hsin_val n hn]
        ring
    exact hparse
  simp_rw [hinner]
  -- Integrate in `y ∈ P.E` using `wtdH1DCLM_coeFn` and `L2E_norm_sq_eq_symE`:
  have hint_w : ∀ u : H1D P.lo P.hi r,
      IntegrableOn (fun y => (Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r u 0 y) ^ 2) P.E volume ∧
      (∫ y in P.E, (Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r u 0 y) ^ 2) = ‖wtdH1DCLM hP r u‖ ^ 2 := fun u => by
    have hae : (fun y => (Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r u 0 y) ^ 2) =ᵐ[volume.restrict (symE P.lo P.hi)]
        fun y => ((wtdH1DCLM hP r u : L2E P.lo P.hi) : ℝ → ℝ) y ^ 2 := by
      filter_upwards [wtdH1DCLM_coeFn hP r u] with y hy; rw [hy]
    refine ⟨(Lp.memLp (wtdH1DCLM hP r u)).integrable_sq.congr hae.symm, ?_⟩
    rw [L2E_norm_sq_eq_symE hlo]
    exact integral_congr_ae hae
  have hsum_term_int : ∀ n ∈ Finset.Icc 1 K,
      Integrable (fun y =>
        (Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).1 else 0) 0 y) ^ 2 +
        (Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).2 else 0) 0 y) ^ 2)
        (volume.restrict P.E) := fun n _ =>
    Integrable.add (hint_w _).1 (hint_w _).1
  have hsum_int : IntegrableOn (fun y => ∑ n ∈ Finset.Icc 1 K,
      ((Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).1 else 0) 0 y) ^ 2 +
       (Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).2 else 0) 0 y) ^ 2)) P.E volume :=
    integrable_sum_fg (μ := volume.restrict P.E) (Finset.Icc 1 K)
      (fun n y =>
        (Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).1 else 0) 0 y) ^ 2 +
        (Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).2 else 0) 0 y) ^ 2)
      hsum_term_int
  rw [integral_add ((hint_w U.1).1.const_mul _) (hsum_int.const_mul _),
    integral_const_mul, integral_const_mul, (hint_w U.1).2,
    integral_sum_fg (μ := volume.restrict P.E) (Finset.Icc 1 K)
      (fun n y =>
        (Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).1 else 0) 0 y) ^ 2 +
        (Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (if h : n ∈ Finset.Icc 1 K then (U.2 ⟨n, h⟩).2 else 0) 0 y) ^ 2)
      hsum_term_int]
  congr 1; congr 1
  rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_attach (Finset.Icc 1 K)]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [dite_eq_left n.2]
  rw [integral_add (hint_w _).1 (hint_w _).1, (hint_w _).2, (hint_w _).2]
  change _ = ‖WithLp.toLp 2 (wtdH1DCLM hP r (U.2 n).1, wtdH1DCLM hP r (U.2 n).2)‖ ^ 2
  rw [withLp_prod_norm_sq]

/-- **Eigenfunction lifting `liftZGal` into `FullGalH`:**
for `ApStrict S lv lamf N Ap`, `K ≥ 3 N / 2`, `r ≥ 1`, and coefficients `α β : ℕ → ℝ`,
constructs `U : FullGalH S.P.lo S.P.hi K r` (linear in `α, β`!) whose synthesis equals
`liftZ S lamf N Ap α β` pointwise on `univ ×ˢ S.P.E`! -/
theorem exists_liftZGal {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (r : ℕ) (hr : 1 ≤ r) :
    ∃ L_lift : ℝ, ∀ {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {N K : ℕ} {Ap : Finset ℕ},
      L_lift ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → 1 ≤ N →
      ApStrict S lv lamf N Ap → 3 * N / 2 ≤ K →
      ∃ liftMap : (ℕ → ℝ) → (ℕ → ℝ) → FullGalH S.P.lo S.P.hi K r,
        (∀ α β α' β' t,
          liftMap (fun n => α n + t * α' n) (fun n => β n + t * β' n) =
            liftMap α β + t • liftMap α' β') ∧
        (∀ α β, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
          fullGalSynth N K r (liftMap α β) p = liftZ S lamf N Ap α β p) ∧
        (∀ α β, (liftMap α β).1 = 0 ∧
          ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ Ap → (liftMap α β).2 n = 0) := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  have hlamC_pos : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨L_lam, hLam⟩ := tuned_lamf_ge_two_thirds hS
  obtain ⟨C_lift, hClift_pos, hLift⟩ := exists_eigenLiftH1D hS r
  refine ⟨max L_lam 2, fun {lv lamf q Pv N K Ap} hL _hlv hT hN hAp hK => ?_⟩
  have hL_pos : 0 < lv.L := by linarith [le_max_right L_lam 2]
  have hlamf_ge : 2 / 3 * S.lamC ≤ lamf := hLam.2 ((le_max_left L_lam 2).trans hL) hT
  have hlamf_pos : 0 < lamf := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hAp_ok : ApOK S lv lamf N Ap := fun n hn => ⟨((hAp n).1 hn).1, ((hAp n).1 hn).2.le⟩
  have hAp_sub : Ap ⊆ Finset.Icc 1 K := fun n hn => by
    have hn1 : 1 ≤ n := (hAp_ok n hn).1
    have h2n := apOK_le_three_halves hS hN hL_pos hlamf_ge hn1 (hAp_ok n hn).2
    exact Finset.mem_Icc.2 ⟨hn1, by omega⟩
  -- For each `n ∈ Ap`, pick `(Wre n, Wim n) : H1D × H1D` matching `(z_n)⁻¹ * (waveFre, waveFim)`:
  have hpick : ∀ n : ℕ, n ∈ Ap →
      ∃ Wre Wim : H1D S.P.lo S.P.hi r,
        ∀ y ∈ S.P.E,
          H1D.derivRep S.P.lo S.P.hi r Wre 0 y =
            (S.zOf (lamf * n / N) 0)⁻¹ *
              waveFre S (lamf * n / N) (S.zOf (lamf * n / N) 0)
                (S.qOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0) y ∧
          H1D.derivRep S.P.lo S.P.hi r Wim 0 y =
            (S.zOf (lamf * n / N) 0)⁻¹ *
              waveFim S (lamf * n / N) (S.zOf (lamf * n / N) 0)
                (S.qOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0) y := fun n hn => by
    have hn1 : 1 ≤ n := (hAp_ok n hn).1
    have hκ : 0 < lamf * (n : ℝ) / N := by positivity
    have hsig_pos : 0 < S.sigma (lamf * (n : ℝ) / N) 0 := by
      have hh_pos : 0 < lv.h lamf := by unfold Level.h; positivity
      linarith [((hAp n).1 hn).2]
    have hcrit_ex : ∃ z' q' P', S.IsCritical (lamf * (n : ℝ) / N) 0 z' q' P' := by
      by_contra hno
      have hz0 : S.zOf (lamf * (n : ℝ) / N) 0 = 0 := by unfold Shear.zOf; exact dite_eq_right_iff.2 fun h => absurd h hno
      have hs0 : S.sigma (lamf * (n : ℝ) / N) 0 = 0 := by unfold Shear.sigma; rw [hz0, mul_zero]
      linarith
    have hΔ : S.Delta (lamf * (n : ℝ) / N) 0 < 0 := (critical_iff hS _ 0 hκ le_rfl).1 hcrit_ex
    have htr := crit_triple_props hS hκ le_rfl hΔ
    have hcr := S.isCritical_choice (lamf * (n : ℝ) / N) 0 hcrit_ex
    obtain ⟨Wre, Wim, _, _, hpt, _, _, _, _, _, _, _⟩ :=
      hLift hκ le_rfl htr.1 htr.2.2.1 htr.2.2.2.1
    refine ⟨Wre, Wim, eigenLiftH1D_eq_waveF hS hκ hcr (hpt hr)⟩
  classical
  let Wre : ℕ → H1D S.P.lo S.P.hi r := fun n => if h : n ∈ Ap then (hpick n h).choose else 0
  let Wim : ℕ → H1D S.P.lo S.P.hi r := fun n => if h : n ∈ Ap then (hpick n h).choose_spec.choose else 0
  have hW_eq : ∀ n (hn : n ∈ Ap), ∀ y ∈ S.P.E,
      H1D.derivRep S.P.lo S.P.hi r (Wre n) 0 y =
        (S.zOf (lamf * n / N) 0)⁻¹ *
          waveFre S (lamf * n / N) (S.zOf (lamf * n / N) 0)
            (S.qOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0) y ∧
      H1D.derivRep S.P.lo S.P.hi r (Wim n) 0 y =
        (S.zOf (lamf * n / N) 0)⁻¹ *
          waveFim S (lamf * n / N) (S.zOf (lamf * n / N) 0)
            (S.qOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0) y := fun n hn => by
    simp only [Wre, Wim, dite_eq_left hn]
    exact (hpick n hn).choose_spec.choose_spec
  let liftMap : (ℕ → ℝ) → (ℕ → ℝ) → FullGalH S.P.lo S.P.hi K r := fun α β =>
    (0, fun n => if n.1 ∈ Ap then
        (α n.1 • Wre n.1 - β n.1 • Wim n.1,
         -(β n.1 • Wre n.1 + α n.1 • Wim n.1))
      else 0)
  refine ⟨liftMap, ?_, ?_, ?_⟩
  · intro α β α' β' t
    apply Prod.ext
    · simp [liftMap]
    · funext n
      dsimp only [liftMap]
      by_cases hn : n.1 ∈ Ap
      · simp only [Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply, hn, ite_true]
        apply Prod.ext
        · simp only [Prod.fst_add, Prod.smul_fst]; module
        · simp only [Prod.snd_add, Prod.smul_snd]; module
      · simp [hn]
  · intro α β p hp
    unfold fullGalSynth trigSumH1D liftZ
    have h0z : H1D.derivRep S.P.lo S.P.hi r (liftMap α β).1 0 p.2 = 0 := by
      change H1D.derivRep S.P.lo S.P.hi r 0 0 p.2 = 0
      simpa using H1D.derivRep_smul_pt hlo r 0 (0 : H1D S.P.lo S.P.hi r) hr hp
    rw [h0z, zero_add]
    rw [← Finset.sum_subset hAp_sub (fun n hn hnot => by
      simp only [dite_eq_left hn, liftMap, hnot, ite_false]
      have hz : H1D.derivRep S.P.lo S.P.hi r 0 0 p.2 = 0 := by
        simpa using H1D.derivRep_smul_pt hlo r 0 (0 : H1D S.P.lo S.P.hi r) hr hp
      simp [hz])]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnK : n ∈ Finset.Icc 1 K := hAp_sub hn
    simp only [dite_eq_left hnK, liftMap, hn, ite_true]
    rw [H1D_derivRep_sub_pt hlo hlt r _ _ hr hp, H1D_derivRep_neg_pt hlo r _ hr hp,
      H1D.derivRep_add_pt hlo hlt r _ _ hr hp,
      H1D.derivRep_smul_pt hlo r _ _ hr hp, H1D.derivRep_smul_pt hlo r _ _ hr hp,
      H1D.derivRep_smul_pt hlo r _ _ hr hp, H1D.derivRep_smul_pt hlo r _ _ hr hp,
      (hW_eq n hn p.2 hp).1, (hW_eq n hn p.2 hp).2]
    ring
  · intro α β
    exact ⟨rfl, fun n hn => by simp [liftMap, hn]⟩

/-! ### Part 3: Local upstream `LateRefData`, `IsTerminalSolData`, and full-band Galerkin IVP -/

/-- Local upstream mirror of `SQG.LateRef` (strictly upstream of `Sqg/Strip/Terminal.lean`). -/
structure LateRefData where
  k : Option ℝ
  lam : ℝ → ℝ
  Bhat : ℝ → ℝ
  Φ : ℝ → ℝ × ℝ → ℝ × ℝ
  Z : ℝ → ℝ × ℝ → ℝ
  cr : ℝ → ℝ × ℝ → ℝ

/-- Local upstream mirror of `SQG.LateRef.OK`. -/
structure LateRefData.OK (rf : LateRefData) (N : ℕ) (P : Profile) (m : ℕ) (J : Set ℝ) (lv : Level)
    (lamf C₀ ε : ℝ) : Prop where
  kind : KindOK (lv.L ^ 28) rf.k
  split : ∃ Z₁ Z₂ : ℝ → ℝ × ℝ → ℝ, ∀ s ∈ J,
    (∀ p : ℝ × ℝ, p.2 ∈ P.E → rf.Z s p = Z₁ s p + Z₂ s p) ∧
    (∃ a b : ℝ → ℝ, ∀ p : ℝ × ℝ, Z₁ s p = a p.2 * cos p.1 + b p.2 * sin p.1) ∧
    CmLe P (m + 2) (Z₁ s) (C₀ / lv.L ^ 22) ∧
    PerX N (Z₂ s) ∧ CmLe P (m + 2) (Z₂ s) (1 / lv.L ^ 28)
  coef : ∀ s ∈ J, PerX N (rf.Φ s) ∧ ∃ b : ℝ, FieldCmLe (m + 2) (rf.Φ s) b ∧
    |rf.lam s - lamf| + |rf.Bhat s| + b ≤ 1 / lv.L ^ 28
  cr_bd : ∀ s ∈ J, HmGraph N P m (rf.cr s) ε
  meas : AEStronglyMeasurable rf.lam (volume.restrict J) ∧
    AEStronglyMeasurable rf.Bhat (volume.restrict J) ∧
    ∀ p : ℝ × ℝ, AEStronglyMeasurable (fun s => rf.Z s p) (volume.restrict J) ∧
      AEStronglyMeasurable (fun s => rf.cr s p) (volume.restrict J) ∧
      AEStronglyMeasurable (fun s => rf.Φ s p) (volume.restrict J)

/-- Local upstream mirror of `SQG.HmContOn`. -/
def HmContOnData (N : ℝ) (P : Profile) (i : ℕ) (I : Set ℝ) (f : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ∀ s₁ ∈ I, ∀ ε > 0, ∃ δ > 0, ∀ s ∈ I, |s - s₁| < δ →
    HmLe N P i (fun p => f s p - f s₁ p) ε

/-- Local upstream mirror of `SQG.IsTerminalSol`. -/
structure IsTerminalSolData (ϱ : GevreyBump) (S : Shear) (lv : Level) (lamf : ℝ) (N : ℕ)
    (Ap : Finset ℕ) (rf : LateRefData) (i : ℕ) (fI : ℝ × ℝ → ℝ) (F : ℝ → ℝ × ℝ → ℝ)
    (f : ℝ → ℝ × ℝ → ℝ) (α β : ℕ → ℝ) : Prop where
  src : Src N S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) f
  cont : HmContOnData N S.P (i - 1) (Icc (lv.se lamf) 0) f
  eqn : MildSol S.P (Icc (lv.se lamf) 0)
    (lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F) f
  init : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → f (lv.se lamf) p = fI p + liftZ S lamf N Ap α β p
  final : ProjEq S lamf N Ap (f 0) (fun _ => 0) (fun _ => 0)

/-- **Exact linearity of `dxT ϱ k lam P Z q a` in `q`** for ANY `σ > 0`, `lam ∈ [σ / 2, 2 * σ]`,
and both `k = some d` (`d ≥ max (4 * (P.hi + 1)) 12`) and `k = none`! -/
theorem dxT_add_smul_anyLam (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) {σ : ℝ} (hσ : 0 < σ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {N : ℕ} {k : Option ℝ} {lam : ℝ} {Z Zs q₁ q₂ : ℝ × ℝ → ℝ} {δ : ℝ} (t : ℝ),
        1 ≤ N → KindOK (max (4 * (P.hi + 1)) 12) k → (σ / 2 ≤ lam ∧ lam ≤ 2 * σ) →
        (∀ p : ℝ × ℝ, p.2 ∈ P.E → Z p = Zs p) →
        PerX (N : ℝ) Zs → 0 ≤ δ → δ ≤ ε → CmLe P 2 Zs δ →
        PerX (N : ℝ) q₁ → ContDiffOn ℝ (1 : ℕ) q₁ (univ ×ˢ P.E) →
        PerX (N : ℝ) q₂ → ContDiffOn ℝ (1 : ℕ) q₂ (univ ×ˢ P.E) →
        ∀ a : ℝ × ℝ, a.2 ∈ P.E →
          dxT ϱ k lam P Z (fun r => q₁ r + t * q₂ r) a =
            dxT ϱ k lam P Z q₁ a + t * dxT ϱ k lam P Z q₂ a := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE]; exact measurableSet_Icc.union measurableSet_Icc
  obtain ⟨ε₁, hε₁, hCont1⟩ := dxT_some_continuousOn_and_diff ϱ hP
  obtain ⟨ε₂, hε₂, hTend1⟩ := dxT_tendsto_scale1 ϱ hP
  obtain ⟨C_sc, hC_sc, hSc⟩ := cmLe_scaleX hP 2
  obtain ⟨C_ext2, hC2_pos, hExt2⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt 2
  let K_sc : ℝ := C_sc * (max 1 (2 * σ)) ^ 2
  have hK_sc : 0 < K_sc := by dsimp only [K_sc]; positivity
  let ε_tot : ℝ := min (min ε₁ ε₂) (4 * C_ext2)⁻¹ / K_sc
  refine ⟨ε_tot, div_pos (lt_min (lt_min hε₁ hε₂) (by positivity)) hK_sc, ?_⟩
  intro N k lam Z Zs q₁ q₂ δ t hN hk ⟨hlam_lo, hlam_hi⟩ hZ_eq hZs_per hδ0 hδε hZs_cm hq1_per hq1_cd hq2_per hq2_cd a ha
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hlam_pos : 0 < lam := by linarith
  let Zsc : ℝ × ℝ → ℝ := fun w => Zs (lam * w.1, w.2)
  let q1sc : ℝ × ℝ → ℝ := fun w => q₁ (lam * w.1, w.2)
  let q2sc : ℝ × ℝ → ℝ := fun w => q₂ (lam * w.1, w.2)
  have hZsc_per : PerX ((N : ℝ) / lam) Zsc := fun w => by
    dsimp only [Zsc]; rw [show lam * (w.1 + 2 * π * ((N : ℝ) / lam)) = lam * w.1 + 2 * π * (N : ℝ) by
      field_simp [hlam_pos.ne']]; exact hZs_per (lam * w.1, w.2)
  have hq1sc_per : PerX ((N : ℝ) / lam) q1sc := fun w => by
    dsimp only [q1sc]; rw [show lam * (w.1 + 2 * π * ((N : ℝ) / lam)) = lam * w.1 + 2 * π * (N : ℝ) by
      field_simp [hlam_pos.ne']]; exact hq1_per (lam * w.1, w.2)
  have hq2sc_per : PerX ((N : ℝ) / lam) q2sc := fun w => by
    dsimp only [q2sc]; rw [show lam * (w.1 + 2 * π * ((N : ℝ) / lam)) = lam * w.1 + 2 * π * (N : ℝ) by
      field_simp [hlam_pos.ne']]; exact hq2_per (lam * w.1, w.2)
  have hLsc : ContDiff ℝ ∞ (fun w : ℝ × ℝ => (lam * w.1, w.2)) :=
    (contDiff_const.mul contDiff_fst).prodMk contDiff_snd
  have hq1sc_cd : ContDiffOn ℝ (1 : ℕ) q1sc (univ ×ˢ P.E) :=
    hq1_cd.comp (hLsc.of_le (by simp)).contDiffOn fun w hw => ⟨trivial, hw.2⟩
  have hq2sc_cd : ContDiffOn ℝ (1 : ℕ) q2sc (univ ×ˢ P.E) :=
    hq2_cd.comp (hLsc.of_le (by simp)).contDiffOn fun w hw => ⟨trivial, hw.2⟩
  have hZsc_cm : CmLe P 2 Zsc (K_sc * δ) := cmLe_mono (hSc hlam_pos hδ0 hZs_cm) (by
    have hpow : (max 1 lam) ^ 2 ≤ (max 1 (2 * σ)) ^ 2 :=
      pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) (max_le_max_left 1 hlam_hi) 2
    dsimp only [K_sc]; gcongr)
  have hδs : K_sc * δ ≤ min (min ε₁ ε₂) (4 * C_ext2)⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_left hδε hK_sc.le
    rwa [mul_div_cancel₀ _ hK_sc.ne'] at h1
  -- Step 1: At `lam = 1`, `dxT (some d)` is linear in `(q1sc, q2sc)` for all `d ≥ 4 * (P.hi + 1)`:
  have hlin_some1 : ∀ (d : ℝ), 4 * (P.hi + 1) ≤ d →
      dxT ϱ (some d) 1 P Zsc (fun w => q1sc w + t * q2sc w) (a.1 / lam, a.2) =
        dxT ϱ (some d) 1 P Zsc q1sc (a.1 / lam, a.2) +
        t * dxT ϱ (some d) 1 P Zsc q2sc (a.1 / lam, a.2) := by
    intro d hd
    have hd_pos : 0 < d := by linarith [hlo, hlt]
    -- Show `Tcut ϱ d 1 P Zsc (q1sc + t * q2sc) (x, a.2) = Tcut ... q1sc (x, a.2) + t * Tcut ... q2sc (x, a.2)` for all `x`:
    have hZsc_lip : ∀ p₁ p₂ : ℝ × ℝ, p₁.2 ∈ P.E → p₂.2 ∈ P.E →
        |Zsc p₁ - Zsc p₂| ≤ (1 / 4) * ‖p₁ - p₂‖ := by
      let Ze := StripExt.stripExtOp P.lo P.hi hlo hlt 2 Zsc
      have hZe := hExt2 Zsc (K_sc * δ) (by positivity) (by rw [← hE]; exact hZsc_cm.1)
        (fun i hi p hp => by rw [← hE]; exact hZsc_cm.2 i hi p (by rwa [← hE] at hp))
      have hC_le : C_ext2 * (K_sc * δ) ≤ 1 / 4 := by
        have h1 := mul_le_mul_of_nonneg_left (hδs.trans (min_le_right _ _)) hC2_pos.le
        have hcancel : C_ext2 * (4 * C_ext2)⁻¹ = 1 / 4 := by field_simp [hC2_pos.ne']
        linarith
      intro p₁ p₂ hp₁ hp₂
      have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := Ze) (f' := fderiv ℝ Ze)
        (s := univ) (C := 1 / 4) (x := p₂) (y := p₁)
        (fun w _ => (hZe.1.differentiable (by simp) w).hasFDerivAt.hasFDerivWithinAt)
        (fun w _ => by rw [← norm_iteratedFDeriv_one]; exact (hZe.2 1 (by omega) w).trans hC_le)
        convex_univ trivial trivial
      dsimp only [Ze] at h
      rw [StripExt.stripExtOp_eq_of_mem hlo hlt 2 Zsc (by rw [← hE]; exact hp₁),
          StripExt.stripExtOp_eq_of_mem hlo hlt 2 Zsc (by rw [← hE]; exact hp₂),
          Real.norm_eq_abs] at h
      exact h
    -- Integrability of `p ↦ Gcut ϱ d (x - p.1, a.2 - p.2 + Zsc (x, a.2) - Zsc p) * q p` on `univ ×ˢ P.E` for any bounded continuous `q`:
    have hint_2d : ∀ (q : ℝ × ℝ → ℝ), PerX ((N : ℝ) / lam) q → ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E) →
        ∀ x : ℝ, Integrable (fun p : ℝ × ℝ =>
          Gcut ϱ d (x - p.1, a.2 - p.2 + Zsc (x, a.2) - Zsc p) * q p)
          ((volume : Measure ℝ).prod (volume.restrict P.E)) := fun q hq_p hq_c x => by
      have hNlam_pos : 0 < (N : ℝ) / lam := div_pos hN_pos hlam_pos
      have h2piN : 0 < 2 * π * ((N : ℝ) / lam) := by positivity
      have hK : IsCompact (Icc (0 : ℝ) (2 * π * ((N : ℝ) / lam)) ×ˢ P.E) := isCompact_Icc.prod (isCompact_symE hlo)
      obtain ⟨Mq, hMq⟩ := hK.exists_bound_of_continuousOn (hq_c.continuousOn.mono (Set.prod_mono (subset_univ _) subset_rfl))
      have hq_bdd : ∀ p : ℝ × ℝ, p.2 ∈ P.E → |q p| ≤ max Mq 0 := fun p hp => by
        have hper : Function.Periodic (fun u => q (u, p.2)) (2 * π * ((N : ℝ) / lam)) := fun u => hq_p (u, p.2)
        let k0 : ℤ := -⌊p.1 / (2 * π * ((N : ℝ) / lam))⌋
        have hp0 : (p.1 + k0 * (2 * π * ((N : ℝ) / lam)), p.2) ∈ Icc (0 : ℝ) (2 * π * ((N : ℝ) / lam)) ×ˢ P.E := ⟨⟨by
          dsimp only [k0]; push_cast
          have := (le_div_iff₀ h2piN).1 (Int.floor_le (p.1 / (2 * π * ((N : ℝ) / lam)))); linarith, by
          dsimp only [k0]; push_cast
          have := (div_lt_iff₀ h2piN).1 (Int.lt_floor_add_one (p.1 / (2 * π * ((N : ℝ) / lam)))); linarith⟩, hp⟩
        have heq := hper.int_mul k0 p.1
        rw [← heq]
        have hm := hMq _ hp0; rw [Real.norm_eq_abs] at hm; exact hm.trans (le_max_left _ _)
      -- Dominate by `2 * (2π)⁻¹ * max Mq 0 * (if |x - p.1| ≤ d ∧ |a.2 - p.2| ≤ 2 P.hi then (rad (x - p.1, a.2 - p.2))⁻¹ else 0)`:
      let rad : ℝ × ℝ → ℝ := fun w => √(w.1 ^ 2 + w.2 ^ 2)
      let R : ℝ := max 1 (max d (2 * P.hi))
      have hR1 : 1 ≤ R := le_max_left _ _
      obtain ⟨henv, _⟩ := SmoothVel.integrable_strip_env hR1
      have hbox : Integrable (fun w : ℝ × ℝ => if |w.1| ≤ d ∧ |w.2| ≤ 2 * P.hi then (rad w)⁻¹ else 0) volume := by
        have h1 : Integrable ((univ ×ˢ Icc (-R) R).indicator (fun z : ℝ × ℝ =>
            if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹)) volume :=
          (integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Icc)).2 henv
        have hrad_m : Measurable rad := ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt.measurable
        have hmeas : Measurable (fun w : ℝ × ℝ => if |w.1| ≤ d ∧ |w.2| ≤ 2 * P.hi then (rad w)⁻¹ else 0) :=
          Measurable.ite ((measurableSet_le (continuous_abs.comp continuous_fst).measurable measurable_const).inter
            (measurableSet_le (continuous_abs.comp continuous_snd).measurable measurable_const)) hrad_m.inv measurable_const
        refine (h1.const_mul (max 1 (d ^ 2))).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
        have hnn : 0 ≤ (if |w.1| ≤ d ∧ |w.2| ≤ 2 * P.hi then (rad w)⁻¹ else 0) := by
          split_ifs; exact inv_nonneg.2 (Real.sqrt_nonneg _); exact le_rfl
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        by_cases hw : |w.1| ≤ d ∧ |w.2| ≤ 2 * P.hi
        · simp only [hw, and_self, ite_true]
          have hmem : w ∈ (univ : Set ℝ) ×ˢ Icc (-R) R :=
            ⟨trivial, abs_le.1 (hw.2.trans ((le_max_right _ _).trans (le_max_right _ _)))⟩
          rw [Set.indicator_of_mem hmem]
          by_cases hr : rad w ≤ 1
          · simp only [hr, ite_true]; exact le_mul_of_one_le_left (inv_nonneg.2 (Real.sqrt_nonneg _)) (le_max_left _ _)
          · simp only [hr, ite_false]
            have hinv1 : (rad w)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_not_ge hr)
            by_cases hx1 : |w.1| ≤ 1
            · simp only [hx1, ite_true]; linarith [le_max_left (1 : ℝ) (d ^ 2)]
            · simp only [hx1, ite_false]
              have hxpos : 0 < |w.1| := lt_of_lt_of_le zero_lt_one (le_of_not_ge hx1)
              have hsq : |w.1| ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hxpos.le hw.1 2
              calc (rad w)⁻¹ ≤ 1 := hinv1
                _ = |w.1| ^ 2 * (|w.1| ^ 2)⁻¹ := by field_simp [hxpos.ne']
                _ ≤ d ^ 2 * (|w.1| ^ 2)⁻¹ := by gcongr
                _ ≤ max 1 (d ^ 2) * (|w.1| ^ 2)⁻¹ := by gcongr; exact le_max_right _ _
        · simp only [hw, ite_false]
          refine mul_nonneg (by positivity) ?_
          by_cases hmem : w ∈ (univ : Set ℝ) ×ˢ Icc (-R) R
          · rw [Set.indicator_of_mem hmem]; split_ifs
            · exact inv_nonneg.2 (Real.sqrt_nonneg _)
            · exact zero_le_one
            · positivity
          · rw [Set.indicator_of_notMem hmem]
      have hdom : Integrable (fun p : ℝ × ℝ => (2 * (2 * π)⁻¹ * max Mq 0) *
          (if |x - p.1| ≤ d ∧ |a.2 - p.2| ≤ 2 * P.hi then (rad (x - p.1, a.2 - p.2))⁻¹ else 0))
          ((volume : Measure ℝ).prod (volume.restrict P.E)) := by
        have hshift := ((Measure.measurePreserving_sub_left (volume : Measure (ℝ × ℝ)) (x, a.2)).integrable_comp_emb
          (Homeomorph.subLeft (x, a.2)).measurableEmbedding).2 hbox
        have hle_m : ((volume : Measure ℝ).prod (volume.restrict P.E)) ≤ (volume : Measure (ℝ × ℝ)) := by
          rw [Measure.volume_eq_prod]; exact Measure.prod_mono le_rfl Measure.restrict_le_self
        exact (hshift.mono_measure hle_m).const_mul (2 * (2 * π)⁻¹ * max Mq 0)
      have hmeas_g : AEStronglyMeasurable (fun p : ℝ × ℝ =>
          Gcut ϱ d (x - p.1, a.2 - p.2 + Zsc (x, a.2) - Zsc p) * q p)
          ((volume : Measure ℝ).prod (volume.restrict P.E)) := by
        have hμ_eq : ((volume : Measure ℝ).prod (volume.restrict P.E)) = volume.restrict (univ ×ˢ P.E) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
        rw [hμ_eq]
        have hZ_m : AEStronglyMeasurable Zsc (volume.restrict (univ ×ˢ P.E)) :=
          hZsc_cm.1.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod hE_meas)
        have hq_m : AEStronglyMeasurable q (volume.restrict (univ ×ˢ P.E)) :=
          hq_c.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod hE_meas)
        have hpair : AEStronglyMeasurable (fun p : ℝ × ℝ => (x - p.1, a.2 - p.2 + Zsc (x, a.2) - Zsc p))
            (volume.restrict (univ ×ˢ P.E)) :=
          (continuous_const.sub continuous_fst).aestronglyMeasurable.prodMk
            (((continuous_const.sub continuous_snd).add continuous_const).aestronglyMeasurable.sub hZ_m)
        have hG_m : Measurable (Gcut ϱ d) := NearPot.Gcut_measurable ϱ d
        exact (hG_m.comp_aemeasurable hpair.aemeasurable).aestronglyMeasurable.mul hq_m
      refine hdom.mono' hmeas_g ?_
      have hμ_eq : ((volume : Measure ℝ).prod (volume.restrict P.E)) = volume.restrict (univ ×ˢ P.E) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      rw [hμ_eq]
      have hae_ne : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (univ ×ˢ P.E)), p ≠ (x, a.2) :=
        ae_restrict_of_ae (by rw [ae_iff]; simp)
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hE_meas), hae_ne] with p hp hne
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d _)]
      by_cases hx1 : |x - p.1| ≤ d
      · have hy2 : |a.2 - p.2| ≤ 2 * P.hi := (abs_sub _ _).trans (by linarith [ha.2, hp.2.2])
        simp only [hx1, hy2, and_self, ite_true]
        have hr_pos : 0 < rad (x - p.1, a.2 - p.2) := by
          dsimp only [rad]; refine Real.sqrt_pos.2 ?_
          by_contra hle; push Not at hle
          exact hne (Prod.ext (by nlinarith [sq_nonneg (a.2 - p.2)]) (by nlinarith [sq_nonneg (x - p.1)]))
        have hZd : |Zsc (x, a.2) - Zsc p| ≤ (1 / 2) * rad (x - p.1, a.2 - p.2) := by
          have h1 := hZsc_lip (x, a.2) p ha hp.2
          have h2 : ‖(x, a.2) - p‖ ≤ rad (x - p.1, a.2 - p.2) := by
            rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
            dsimp only [rad]
            refine max_le ?_ ?_
            · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (a.2 - p.2)])
            · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (x - p.1)])
          linarith [Real.sqrt_nonneg ((x - p.1) ^ 2 + (a.2 - p.2) ^ 2)]
        have hrad_ge : rad (x - p.1, a.2 - p.2) / 2 ≤
            rad (x - p.1, a.2 - p.2 + Zsc (x, a.2) - Zsc p) := by
          have hsq : rad (x - p.1, a.2 - p.2) ^ 2 ≤
              (rad (x - p.1, a.2 - p.2 + Zsc (x, a.2) - Zsc p) + |Zsc (x, a.2) - Zsc p|) ^ 2 := by
            set u := x - p.1; set v := a.2 - p.2; set h := Zsc (x, a.2) - Zsc p
            have h1 : |v| ≤ |v + h| + |h| := by simpa [add_sub_cancel_right] using abs_sub (v + h) h
            have h2 : |v + h| ≤ √(u ^ 2 + (v + h) ^ 2) := by
              rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
            have h3 : v ^ 2 ≤ (|v + h| + |h|) ^ 2 := by rw [← sq_abs v]; exact pow_le_pow_left₀ (abs_nonneg v) h1 2
            have h4 : (|v + h| + |h|) ^ 2 = (v + h) ^ 2 + 2 * |v + h| * |h| + h ^ 2 := by rw [add_sq, sq_abs, sq_abs]
            dsimp only [rad]
            rw [show v + Zsc (x, a.2) - Zsc p = v + h by dsimp only [h]; ring,
              Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (by positivity), sq_abs]
            have h5 : 2 * |v + h| * |h| ≤ 2 * √(u ^ 2 + (v + h) ^ 2) * |h| := by gcongr
            nlinarith [abs_nonneg h]
          have htri := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1 hsq
          linarith
        have hinv : (rad (x - p.1, a.2 - p.2 + Zsc (x, a.2) - Zsc p))⁻¹ ≤
            2 * (rad (x - p.1, a.2 - p.2))⁻¹ := by
          have h1 := inv_anti₀ (by positivity : 0 < rad (x - p.1, a.2 - p.2) / 2) hrad_ge
          simpa [div_eq_mul_inv, mul_comm] using h1
        have hG_le : Gcut ϱ d (x - p.1, a.2 - p.2 + Zsc (x, a.2) - Zsc p) ≤
            2 * (2 * π)⁻¹ * (rad (x - p.1, a.2 - p.2))⁻¹ := by
          unfold Gcut
          have hϱ1 : ϱ.toFun ((x - p.1) / d) ≤ 1 := (ϱ.range _).2
          have hϱ2 : ϱ.toFun ((a.2 - p.2 + Zsc (x, a.2) - Zsc p) / d) ≤ 1 := (ϱ.range _).2
          rw [div_eq_mul_inv, mul_inv]
          calc ϱ.toFun ((x - p.1) / d) * ϱ.toFun ((a.2 - p.2 + Zsc (x, a.2) - Zsc p) / d) *
                ((2 * π)⁻¹ * (rad (x - p.1, a.2 - p.2 + Zsc (x, a.2) - Zsc p))⁻¹)
              ≤ 1 * 1 * ((2 * π)⁻¹ * (2 * (rad (x - p.1, a.2 - p.2))⁻¹)) := by
                have hnn1 := (ϱ.range ((x - p.1) / d)).1
                have hnn2 := (ϱ.range ((a.2 - p.2 + Zsc (x, a.2) - Zsc p) / d)).1
                have hnn3 : 0 ≤ (rad (x - p.1, a.2 - p.2 + Zsc (x, a.2) - Zsc p))⁻¹ :=
                  inv_nonneg.2 (Real.sqrt_nonneg _)
                gcongr
            _ = 2 * (2 * π)⁻¹ * (rad (x - p.1, a.2 - p.2))⁻¹ := by ring
        calc Gcut ϱ d (x - p.1, a.2 - p.2 + Zsc (x, a.2) - Zsc p) * |q p|
            ≤ (2 * (2 * π)⁻¹ * (rad (x - p.1, a.2 - p.2))⁻¹) * max Mq 0 := by
              exact mul_le_mul hG_le (hq_bdd p hp.2) (abs_nonneg _)
                (mul_nonneg (by positivity) (inv_nonneg.2 (Real.sqrt_nonneg _)))
          _ = 2 * (2 * π)⁻¹ * max Mq 0 * (rad (x - p.1, a.2 - p.2))⁻¹ := by ring
      · obtain ⟨r0, hr0, hsupp⟩ := ϱ.support
        have h0 : ϱ.toFun ((x - p.1) / d) = 0 := hsupp _ (le_of_lt (by
          rw [abs_div, abs_of_pos hd_pos]; exact lt_of_lt_of_le hr0 ((one_le_div hd_pos).2 (le_of_not_ge hx1))))
        simp only [Gcut, h0, zero_mul, zero_div, hx1, false_and, ite_false, mul_zero, le_rfl]
    have hTc_eq : ∀ x : ℝ,
        Tcut ϱ d 1 P Zsc (fun w => q1sc w + t * q2sc w) (x, a.2) =
          Tcut ϱ d 1 P Zsc q1sc (x, a.2) + t * Tcut ϱ d 1 P Zsc q2sc (x, a.2) := fun x => by
      have hi1 := hint_2d q1sc hq1sc_per hq1sc_cd x
      have hi2 := hint_2d q2sc hq2sc_per hq2sc_cd x
      have hT1 : Tcut ϱ d 1 P Zsc q1sc (x, a.2) =
          ∫ p : ℝ × ℝ, Gcut ϱ d (x - p.1, a.2 - p.2 + Zsc (x, a.2) - Zsc p) * q1sc p
            ∂((volume : Measure ℝ).prod (volume.restrict P.E)) := by
        rw [integral_prod _ hi1]; unfold Tcut; simp only [div_one]
      have hT2 : Tcut ϱ d 1 P Zsc q2sc (x, a.2) =
          ∫ p : ℝ × ℝ, Gcut ϱ d (x - p.1, a.2 - p.2 + Zsc (x, a.2) - Zsc p) * q2sc p
            ∂((volume : Measure ℝ).prod (volume.restrict P.E)) := by
        rw [integral_prod _ hi2]; unfold Tcut; simp only [div_one]
      have hi12 : Integrable (fun p : ℝ × ℝ =>
          Gcut ϱ d (x - p.1, a.2 - p.2 + Zsc (x, a.2) - Zsc p) * (q1sc p + t * q2sc p))
          ((volume : Measure ℝ).prod (volume.restrict P.E)) :=
        (hi1.add (hi2.const_mul t)).congr (Eventually.of_forall fun p => by dsimp only [Pi.add_apply]; ring)
      have hT12 : Tcut ϱ d 1 P Zsc (fun w => q1sc w + t * q2sc w) (x, a.2) =
          ∫ p : ℝ × ℝ, Gcut ϱ d (x - p.1, a.2 - p.2 + Zsc (x, a.2) - Zsc p) * (q1sc p + t * q2sc p)
            ∂((volume : Measure ℝ).prod (volume.restrict P.E)) := by
        rw [integral_prod _ hi12]; unfold Tcut; simp only [div_one]
      rw [hT12, hT1, hT2, ← integral_const_mul, ← integral_add hi1 (hi2.const_mul t)]
      refine integral_congr_ae (Eventually.of_forall fun p => by dsimp only [Pi.add_apply]; ring)
    have hdiff1 := (hCont1 (div_pos hN_pos hlam_pos) hd (by positivity)
      (hδs.trans ((min_le_left _ _).trans (min_le_left _ _))) hZsc_cm hq1sc_per hq1sc_cd).2 (a.1 / lam, a.2) ha
    have hdiff2 := (hCont1 (div_pos hN_pos hlam_pos) hd (by positivity)
      (hδs.trans ((min_le_left _ _).trans (min_le_left _ _))) hZsc_cm hq2sc_per hq2sc_cd).2 (a.1 / lam, a.2) ha
    dsimp only [dxT]
    have hfun : (fun x => Tcut ϱ d 1 P Zsc (fun w => q1sc w + t * q2sc w) (x, a.2)) =
        (fun x => Tcut ϱ d 1 P Zsc q1sc (x, a.2)) + fun x => t * Tcut ϱ d 1 P Zsc q2sc (x, a.2) :=
      funext hTc_eq
    rw [hfun, deriv_add hdiff1 (hdiff2.const_mul t), deriv_const_mul t hdiff2]
  -- Step 2: Finish for both `k = some d` and `k = none` via `dxT_congr_Z` + `dxT_scaleX_cut` + `dxT_tendsto_scale1`:
  rw [dxT_congr_Z ϱ k lam P hZ_eq ha, dxT_congr_Z ϱ k lam P hZ_eq ha, dxT_congr_Z ϱ k lam P hZ_eq ha]
  cases k with
  | some d =>
    have hd : 4 * (P.hi + 1) ≤ d := (le_max_left _ _).trans hk
    have h1 := dxT_scaleX_cut ϱ d hlam_pos P Zs (fun r => q₁ r + t * q₂ r) a
    have h2 := dxT_scaleX_cut ϱ d hlam_pos P Zs q₁ a
    have h3 := dxT_scaleX_cut ϱ d hlam_pos P Zs q₂ a
    have hlin := hlin_some1 d hd
    have hmul : lam * dxT ϱ (some d) lam P Zs (fun r => q₁ r + t * q₂ r) a =
        lam * (dxT ϱ (some d) lam P Zs q₁ a + t * dxT ϱ (some d) lam P Zs q₂ a) := by
      rw [h1, mul_add, mul_left_comm lam t, h2, h3]; exact hlin
    exact mul_left_cancel₀ hlam_pos.ne' hmul
  | none =>
    have hq12_per : PerX ((N : ℝ) / lam) (fun w => q1sc w + t * q2sc w) := fun w => by
      dsimp only; rw [hq1sc_per w, hq2sc_per w]
    have hq12_cd : ContDiffOn ℝ (1 : ℕ) (fun w => q1sc w + t * q2sc w) (univ ×ˢ P.E) :=
      hq1sc_cd.add (contDiffOn_const.mul hq2sc_cd)
    have ht1 := (hTend1 (div_pos hN_pos hlam_pos) hZsc_per (by positivity)
      (hδs.trans ((min_le_left _ _).trans (min_le_right _ _))) hZsc_cm hq1sc_per hq1sc_cd).1 (a.1 / lam, a.2) ha
    have ht2 := (hTend1 (div_pos hN_pos hlam_pos) hZsc_per (by positivity)
      (hδs.trans ((min_le_left _ _).trans (min_le_right _ _))) hZsc_cm hq2sc_per hq2sc_cd).1 (a.1 / lam, a.2) ha
    have ht12 := (hTend1 (div_pos hN_pos hlam_pos) hZsc_per (by positivity)
      (hδs.trans ((min_le_left _ _).trans (min_le_right _ _))) hZsc_cm hq12_per hq12_cd).1 (a.1 / lam, a.2) ha
    have hscale_lim : ∀ (q : ℝ × ℝ → ℝ) (qsc : ℝ × ℝ → ℝ),
        (∀ w, qsc w = q (lam * w.1, w.2)) →
        Tendsto (fun d' => dxT ϱ (some d') 1 P Zsc qsc (a.1 / lam, a.2)) atTop
          (𝓝 (dxT ϱ none 1 P Zsc qsc (a.1 / lam, a.2))) →
        dxT ϱ none lam P Zs q a = lam⁻¹ * dxT ϱ none 1 P Zsc qsc (a.1 / lam, a.2) := fun q qsc hqsc ht => by
      have ht_lam : Tendsto (fun d' => dxT ϱ (some d') lam P Zs q a) atTop
          (𝓝 (lam⁻¹ * dxT ϱ none 1 P Zsc qsc (a.1 / lam, a.2))) := by
        refine (ht.const_mul lam⁻¹).congr fun d' => ?_
        have hsc := dxT_scaleX_cut ϱ d' hlam_pos P Zs q a
        have hqeq : (fun w : ℝ × ℝ => q (lam * w.1, w.2)) = qsc := funext fun w => (hqsc w).symm
        rw [hqeq] at hsc
        rw [← hsc, inv_mul_cancel_left₀ hlam_pos.ne']
      exact ht_lam.limUnder_eq
    have hnone1 : dxT ϱ none 1 P Zsc (fun w => q1sc w + t * q2sc w) (a.1 / lam, a.2) =
        dxT ϱ none 1 P Zsc q1sc (a.1 / lam, a.2) + t * dxT ϱ none 1 P Zsc q2sc (a.1 / lam, a.2) := by
      have ht_sum : Tendsto (fun d' => dxT ϱ (some d') 1 P Zsc (fun w => q1sc w + t * q2sc w) (a.1 / lam, a.2)) atTop
          (𝓝 (dxT ϱ none 1 P Zsc q1sc (a.1 / lam, a.2) + t * dxT ϱ none 1 P Zsc q2sc (a.1 / lam, a.2))) := by
        refine (ht1.add (ht2.const_mul t)).congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (4 * (P.hi + 1))] with d' hd'
        exact (hlin_some1 d' hd').symm
      exact tendsto_nhds_unique ht12 ht_sum
    rw [hscale_lim (fun r => q₁ r + t * q₂ r) (fun w => q1sc w + t * q2sc w) (fun _ => rfl) ht12,
      hscale_lim q₁ q1sc (fun _ => rfl) ht1, hscale_lim q₂ q2sc (fun _ => rfl) ht2, hnone1]
    ring

private lemma cubic_nest_le {x a b c d : ℝ} (hx : 1 ≤ x) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    x * (x * (x * (a + b) + c) + d) ≤ x ^ 3 * (a + b + c + d) := by
  have hx2 : x ≤ x ^ 2 := by nlinarith
  have hx3 : x ^ 2 ≤ x ^ 3 := by nlinarith
  have hx13 : x ≤ x ^ 3 := hx2.trans hx3
  nlinarith

private lemma fullGalProj_congr_onE {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) {f g : ℝ × ℝ → ℝ} {Ag : ℝ} (hAg : 0 ≤ Ag)
    (hg_c : ContinuousOn g (univ ×ˢ P.E)) (hg_h : HmLe (N : ℝ) P r g Ag)
    (heq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → f q = g q) :
    fullGalProj P.lo P.hi N K r f = fullGalProj P.lo P.hi N K r g := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  obtain ⟨_, _, hExt⟩ := fullGalProj_props hP r hr
  obtain ⟨he0, hecs, _, _⟩ := hExt (K := K) hN hAg hg_c hg_h
  unfold fullGalProj
  apply Prod.ext
  · exact extractH1D_eq_unique hlo hlt fun y hy => (he0 y hy).trans (by
      unfold fMode0Raw; congr 1; exact intervalIntegral.integral_congr fun x _ => (heq (x, y) hy).symm)
  · funext n; apply Prod.ext
    · exact extractH1D_eq_unique hlo hlt fun y hy => (hecs n y hy).1.trans (by
        unfold fModeCosRaw; congr 1; exact intervalIntegral.integral_congr fun x _ => by rw [heq (x, y) hy])
    · exact extractH1D_eq_unique hlo hlt fun y hy => (hecs n y hy).2.trans (by
        unfold fModeSinRaw; congr 1; exact intervalIntegral.integral_congr fun x _ => by rw [heq (x, y) hy])

private noncomputable def fullGalProj_mkCLM {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (raw : FullGalH P.lo P.hi K r → ℝ × ℝ → ℝ)
    {M_raw C_ext : ℝ} (hM_raw : 0 ≤ M_raw) (_hC_ext : 0 < C_ext)
    (hExt : ∀ {N' K' : ℕ} (_hN' : 1 ≤ N') {f : ℝ × ℝ → ℝ} {A : ℝ} (_hA : 0 ≤ A),
      ContinuousOn f (univ ×ˢ P.E) → HmLe (N' : ℝ) P r f A →
      let U := fullGalProj P.lo P.hi N' K' r f
      (∀ y ∈ P.E, H1D.derivRep P.lo P.hi r U.1 0 y = fMode0Raw N' f y) ∧
      (∀ n : {n : ℕ // n ∈ Finset.Icc 1 K'}, ∀ y ∈ P.E,
        H1D.derivRep P.lo P.hi r (U.2 n).1 0 y = fModeCosRaw N' n.1 f y ∧
        H1D.derivRep P.lo P.hi r (U.2 n).2 0 y = fModeSinRaw N' n.1 f y) ∧
      (2 * π * (N' : ℝ)) * ‖U.1‖ ^ 2 +
        (π * (N' : ℝ)) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K'},
          (‖(U.2 n).1‖ ^ 2 + ‖(U.2 n).2‖ ^ 2) ≤ C_ext * A ^ 2 ∧
      ‖U‖ ≤ (√C_ext / √(π * (N' : ℝ))) * A)
    (hprops : ∀ U : FullGalH P.lo P.hi K r,
      ContinuousOn (raw U) (univ ×ˢ P.E) ∧ HmLe (N : ℝ) P r (raw U) (M_raw * ‖U‖))
    (hlin : ∀ (U V : FullGalH P.lo P.hi K r) (t : ℝ) (p : ℝ × ℝ), p.2 ∈ P.E →
      raw (U + t • V) p = raw U p + t * raw V p) :
    FullGalH P.lo P.hi K r →L[ℝ] FullGalH P.lo P.hi K r :=
  let hlo := hP.lo_pos
  let hlt := hP.lo_lt_hi
  LinearMap.mkContinuous
    { toFun := fun U => fullGalProj P.lo P.hi N K r (raw U)
      map_add' := fun U V => by
        have h1 := fullGalProj_add_smul hP (K := K) hN hr (mul_nonneg hM_raw (norm_nonneg U))
          (mul_nonneg hM_raw (norm_nonneg V))
          (hprops U).1 (hprops V).1 (hprops U).2 (hprops V).2 1
        have hV1 : HmLe (N : ℝ) P r (fun q => (1 : ℝ) * raw V q) (M_raw * ‖V‖) := by
          have h := hmLeRaw_smul (1 : ℝ) (mul_nonneg hM_raw (norm_nonneg V)) (hprops V).2
          have h' : HmLeRaw (N : ℝ) P.lo P.hi r (fun q => (1 : ℝ) * raw V q) (M_raw * ‖V‖) := by
            simpa only [abs_one, one_mul] using h
          exact h'
        have hsum_c : ContinuousOn (fun q => raw U q + (1 : ℝ) * raw V q) (univ ×ˢ P.E) :=
          (hprops U).1.add ((continuousOn_const (c := (1 : ℝ))).mul (hprops V).1)
        have hsum_h := hmLe_add_fg hP (mul_nonneg hM_raw (norm_nonneg U))
          (mul_nonneg hM_raw (norm_nonneg V)) (hprops U).2 hV1
        have hcongr := fullGalProj_congr_onE hP (K := K) hN hr
          (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg hM_raw (norm_nonneg U)) (mul_nonneg hM_raw (norm_nonneg V))))
          hsum_c hsum_h (fun q hq => by have h := hlin U V 1 q hq; simpa [one_smul] using h)
        rw [hcongr, h1, one_smul]
      map_smul' := fun t U => by
        have h0_hm : HmLe (N : ℝ) P r (fun _ => (0 : ℝ)) 0 :=
          ⟨integrable_zero _ _ _, by unfold hmSq weakL2; simp⟩
        have h1 := fullGalProj_add_smul hP (K := K) hN hr le_rfl (mul_nonneg hM_raw (norm_nonneg U))
          continuousOn_const (hprops U).1 h0_hm (hprops U).2 t
        have h0_proj : fullGalProj P.lo P.hi N K r (fun _ => (0 : ℝ)) = 0 := by
          unfold fullGalProj
          have hz_rep : ∀ y ∈ P.E, H1D.derivRep P.lo P.hi r (0 : H1D P.lo P.hi r) 0 y = 0 := fun y hy => by
            simpa using H1D.derivRep_smul_pt hlo r 0 (0 : H1D P.lo P.hi r) hr hy
          apply Prod.ext
          · exact extractH1D_eq_unique hlo hlt fun y hy => by
              simp only [Prod.fst_zero]; rw [hz_rep y hy]; simp [fMode0Raw]
          · funext n; apply Prod.ext
            · exact extractH1D_eq_unique hlo hlt fun y hy => by
                simp only [Prod.snd_zero, Pi.zero_apply, Prod.fst_zero]; rw [hz_rep y hy]; simp [fModeCosRaw]
            · exact extractH1D_eq_unique hlo hlt fun y hy => by
                simp only [Prod.snd_zero, Pi.zero_apply]; rw [hz_rep y hy]; simp [fModeSinRaw]
        have hraw0 : ∀ q : ℝ × ℝ, q.2 ∈ P.E → raw 0 q = 0 := fun q hq => by
          have h := hlin 0 0 1 q hq; rw [one_smul, add_zero, one_mul] at h; linarith
        have hsum_c : ContinuousOn (fun q => (0 : ℝ) + t * raw U q) (univ ×ˢ P.E) :=
          (continuousOn_const (c := (0 : ℝ))).add ((continuousOn_const (c := t)).mul (hprops U).1)
        have hsum_h := hmLe_add_fg hP le_rfl (mul_nonneg (abs_nonneg t) (mul_nonneg hM_raw (norm_nonneg U)))
          h0_hm (hmLeRaw_smul t (mul_nonneg hM_raw (norm_nonneg U)) (hprops U).2)
        have hcongr := fullGalProj_congr_onE hP (K := K) hN hr (f := raw (t • U))
          (mul_nonneg (Nat.cast_nonneg _) (add_nonneg le_rfl (mul_nonneg (abs_nonneg t) (mul_nonneg hM_raw (norm_nonneg U)))))
          hsum_c hsum_h (fun q hq => by have h := hlin 0 U t q hq; rw [zero_add, hraw0 q hq] at h; exact h)
        rw [hcongr, h1, h0_proj, zero_add, RingHom.id_apply] }
    ((√C_ext / √(π * (N : ℝ))) * M_raw)
    (fun U => by
      have hbd := (hExt (K' := K) hN (mul_nonneg hM_raw (norm_nonneg U)) (hprops U).1 (hprops U).2).2.2.2
      change ‖fullGalProj P.lo P.hi N K r (raw U)‖ ≤ (√C_ext / √(π * (N : ℝ))) * M_raw * ‖U‖
      exact hbd.trans (le_of_eq (by ring)))

private lemma fullGalProj_mkCLM_apply {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (raw : FullGalH P.lo P.hi K r → ℝ × ℝ → ℝ)
    {M_raw C_ext : ℝ} (hM_raw : 0 ≤ M_raw) (hC_ext : 0 < C_ext) (hExt) (hprops) (hlin)
    (U : FullGalH P.lo P.hi K r) :
    fullGalProj_mkCLM hP hN hr raw hM_raw hC_ext hExt hprops hlin U =
      fullGalProj P.lo P.hi N K r (raw U) := rfl

private lemma fullGalProj_mkCLM_norm_le {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (raw : FullGalH P.lo P.hi K r → ℝ × ℝ → ℝ)
    {M_raw C_ext : ℝ} (hM_raw : 0 ≤ M_raw) (hC_ext : 0 < C_ext) (hExt) (hprops) (hlin) :
    ‖fullGalProj_mkCLM hP hN hr raw hM_raw hC_ext hExt hprops hlin‖ ≤
      (√C_ext / √(π * (N : ℝ))) * M_raw := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hM_raw) fun U => ?_
  rw [fullGalProj_mkCLM_apply]
  have hbd := (hExt (K' := K) hN (mul_nonneg hM_raw (norm_nonneg U)) (hprops U).1 (hprops U).2).2.2.2
  exact hbd.trans (le_of_eq (by ring))

/-- **Full-band Galerkin forward IVP solver** on `J = Icc (lv.se lamf) 0` for `(e:terminal)`:
for `m ≥ 8`, `i ∈ {m - 1, m}`, `K ≥ 3 N / 2`, `L ≥ L₀`, `rf.OK ... ε` (`0 ≤ ε`),
produces the SOT-measurable bounded linear operator family `A_K(s) : FullGalH →L[ℝ] FullGalH`
matching `fullGalProj (linF ... (fullGalSynth U) - rf.cr s * dxFn (fullGalSynth U))`,
and for every initial datum `U₀ : FullGalH` and source `F` (`Src N S.P i J ...`), yields a
**unique** `U : C(J, FullGalH S.P.lo S.P.hi K i)` solving the full-band Galerkin mild ODE! -/
theorem fullGal_lateIVP_exists_unique (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (m : ℕ) (hm : 8 ≤ m) (C₀ : ℝ) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {N K i : ℕ} {rf : LateRefData} {ε : ℝ},
        L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → 1 ≤ N → 3 * N / 2 ≤ K →
        (i = m - 1 ∨ i = m) → 0 ≤ ε →
        rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ ε →
        ∃ (Aop : ℝ → FullGalH S.P.lo S.P.hi K i →L[ℝ] FullGalH S.P.lo S.P.hi K i) (M_A : ℝ),
          0 ≤ M_A ∧
          (∀ s ∈ Icc (lv.se lamf) 0, ‖Aop s‖ ≤ M_A) ∧
          (∀ U : FullGalH S.P.lo S.P.hi K i,
            AEStronglyMeasurable (fun s => Aop s U) (volume.restrict (Icc (lv.se lamf) 0))) ∧
          (∀ s ∈ Icc (lv.se lamf) 0, ∀ U : FullGalH S.P.lo S.P.hi K i,
            Aop s U = fullGalProj S.P.lo S.P.hi N K i
              (fun p => linF ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s)
                (fullGalSynth N K i U) p -
                rf.cr s p * dxFn (fullGalSynth N K i U) p)) ∧
          (∀ (U₀ : FullGalH S.P.lo S.P.hi K i) (F : ℝ → ℝ × ℝ → ℝ),
            Src N S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F →
            ∃ hse : lv.se lamf ≤ 0,
            ∃! U : C(Icc (lv.se lamf) 0, FullGalH S.P.lo S.P.hi K i),
              ∀ t : Icc (lv.se lamf) 0,
                U t = U₀ + ∫ τ in (lv.se lamf)..(t : ℝ),
                  (Aop τ (U (Set.projIcc (lv.se lamf) 0 hse τ)) +
                    fullGalProj S.P.lo S.P.hi N K i (F τ))) := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hσ : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨L_lam, hLam⟩ := tuned_lamf_ge_two_thirds hS
  obtain ⟨c₁, C₁, L_gap, hc₁, hC₁, hLgap1, hGap⟩ := Terminal.tuned_gap hS
  obtain ⟨L_S, hLS1, hS_bd⟩ := Terminal.level_S_bound hS 1 zero_lt_one
  -- Operator bounds at BOTH `i = m - 1` and `i = m` (note `7 ≤ m - 1` since `8 ≤ m`!):
  obtain ⟨C_dec, ε_dec, d_dec, hC_dec, hε_dec, hd_dec, hDec⟩ :=
    cSmOp_and_mMultOp_shift_decomp_anyLam ϱ hP hσ m (by omega) 1 zero_lt_one
  obtain ⟨C_R0_1, ε_R0_1, d_R0_1, hCR0_1, hεR0_1, hdR0_1, hR0_1⟩ :=
    R0Op_hmLeJ_bound_anyLam ϱ hP hσ (m - 1) (by omega) 1 zero_lt_one
  obtain ⟨C_R0_2, ε_R0_2, d_R0_2, hCR0_2, hεR0_2, hdR0_2, hR0_2⟩ :=
    R0Op_hmLeJ_bound_anyLam ϱ hP hσ m (by omega) 1 zero_lt_one
  obtain ⟨ε_cR0, d_cR0, hε_cR0, hd_cR0, hContR0⟩ :=
    R0Op_RvOp_continuousOn_anyLam ϱ hP hσ m (by omega) 1 zero_lt_one
  obtain ⟨ε_meas, d_meas, hε_meas, hd_meas, hMeas⟩ :=
    aestronglyMeasurable_graphAZ_and_linF ϱ hP hσ m (by omega) 1 zero_lt_one
  obtain ⟨ε_lin, hε_lin, hDxT_lin⟩ := dxT_add_smul_anyLam ϱ hP hσ
  obtain ⟨C_hm1, hChm1_pos, hMulHm1⟩ := hmLeRaw_mul_hm hlo hlt (m := m - 1) (by omega)
  obtain ⟨C_hm2, hChm2_pos, hMulHm2⟩ := hmLeRaw_mul_hm hlo hlt (m := m) (by omega)
  obtain ⟨C_ext1, hCext1_pos, hExt1⟩ := fullGalProj_props hP (m - 1) (by omega)
  obtain ⟨C_ext2, hCext2_pos, hExt2⟩ := fullGalProj_props hP m (by omega)
  -- Choose `L₀` large enough for all `ε` and `d₀` thresholds and `lam ∈ [lamC/2, 2*lamC]`:
  let ε_all : ℝ := min (min ε_dec (min ε_R0_1 ε_R0_2)) (min ε_cR0 (min ε_meas ε_lin))
  have hε_all : 0 < ε_all :=
    lt_min (lt_min hε_dec (lt_min hεR0_1 hεR0_2)) (lt_min hε_cR0 (lt_min hε_meas hε_lin))
  let d_all : ℝ := max (max d_dec (max d_R0_1 d_R0_2)) (max (max d_cR0 d_meas) (max (4 * (S.P.hi + 1)) 12))
  let L₀ : ℝ := max (max (max L_lam L_gap) (max L_S 2))
    (max (max ((max C₀ 0 + 1) / ε_all + 1) (d_all + 1)) (6 / S.lamC + 1))
  refine ⟨L₀, ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _), ?_⟩
  intro lv lamf q Pv N K i rf ε hL hlv hT hN hK hi hε hrf
  have hL2 : 2 ≤ lv.L := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hL
  have hL1 : 1 ≤ lv.L := by linarith
  have hL_pos : 0 < lv.L := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hi7 : 7 ≤ i := by omega
  have hi2 : 2 ≤ i := by omega
  have hi1 : 1 ≤ i := by omega
  have hlamf_ge : 2 / 3 * S.lamC ≤ lamf := hLam.2
    ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL) hT
  have hgap := hGap lv.L lamf q Pv
    ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL) hT
  have hSbd := hS_bd lv lamf q Pv
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hL) hlv.Q_eq hT
  have hlamf_le : lamf ≤ S.lamC := by
    have : 0 ≤ c₁ * (lv.L ^ 12)⁻¹ ^ 2 := by positivity
    linarith [hgap.1]
  have hlamf_band : S.lamC / 2 ≤ lamf ∧ lamf ≤ 2 * S.lamC := ⟨by linarith, by linarith⟩
  have hlamf_pos : 0 < lamf := by linarith
  have hse_neg : lv.se lamf < 0 := by unfold Level.se; linarith [hSbd.2.1]
  have hse_le : lv.se lamf ≤ 0 := hse_neg.le
  set J : Set ℝ := Icc (lv.se lamf) 0
  have hJ_meas : MeasurableSet J := measurableSet_Icc
  -- Unpack `rf.split`, `rf.coef`, `rf.kind`, and smallness of `δ₁ + δ₂ ≤ ε_all`, `d_all ≤ L^28`:
  obtain ⟨Z₁, Z₂, hZsp⟩ := hrf.split
  have hL28_ge : max d_all (6 / S.lamC) ≤ lv.L ^ (28 : ℕ) := by
    have h1 : lv.L ≤ lv.L ^ (28 : ℕ) := by
      have : lv.L ^ (1 : ℕ) ≤ lv.L ^ (28 : ℕ) := pow_le_pow_right₀ hL1 (by omega)
      simpa using this
    have h2 : d_all ≤ lv.L := by
      have := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL)
      linarith
    have h3 : 6 / S.lamC ≤ lv.L := by
      have := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
      linarith
    exact (max_le h2 h3).trans h1
  have hkind_all : KindOK d_all rf.k := by
    cases hk : rf.k with
    | none => trivial
    | some d =>
      have hd := hrf.kind
      rw [hk] at hd
      exact ((le_max_left _ _).trans hL28_ge).trans (by simpa [KindOK] using hd)
  have hL_ge_ratio : (max C₀ 0 + 1) / ε_all ≤ lv.L := by
    have := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL)
    linarith
  have hδ1_nn : 0 ≤ max C₀ 0 / lv.L ^ 22 := by positivity
  have hδ2_nn : 0 ≤ 1 / lv.L ^ 28 := by positivity
  have hδ_sum_le : max C₀ 0 / lv.L ^ 22 + 1 / lv.L ^ 28 ≤ ε_all := by
    have hL22 : lv.L ≤ lv.L ^ 22 := by
      have : lv.L ^ (1 : ℕ) ≤ lv.L ^ (22 : ℕ) := pow_le_pow_right₀ hL1 (by omega)
      simpa using this
    have hL28 : lv.L ≤ lv.L ^ 28 := by
      have : lv.L ^ (1 : ℕ) ≤ lv.L ^ (28 : ℕ) := pow_le_pow_right₀ hL1 (by omega)
      simpa using this
    have h1 : max C₀ 0 / lv.L ^ 22 ≤ max C₀ 0 / lv.L :=
      div_le_div_of_nonneg_left (le_max_right _ _) hL_pos hL22
    have h2 : 1 / lv.L ^ 28 ≤ 1 / lv.L :=
      div_le_div_of_nonneg_left zero_le_one hL_pos hL28
    have h3 : (max C₀ 0 + 1) / lv.L ≤ ε_all := by
      rw [div_le_iff₀ hL_pos]
      have := (div_le_iff₀ hε_all).1 hL_ge_ratio
      linarith
    have hadd : max C₀ 0 / lv.L + 1 / lv.L = (max C₀ 0 + 1) / lv.L := by ring
    linarith
  have hlam_band : ∀ s ∈ J, S.lamC / 2 ≤ rf.lam s ∧ rf.lam s ≤ 2 * S.lamC := fun s hs => by
    obtain ⟨_, b, hb_cm, hb_le⟩ := hrf.coef s hs
    have hb_nn : 0 ≤ b := (norm_nonneg _).trans (hb_cm.2 0 (Nat.zero_le _) (0, 0))
    have hdiff : |rf.lam s - lamf| ≤ 1 / lv.L ^ 28 := by linarith [abs_nonneg (rf.Bhat s)]
    have hinv_le : 1 / lv.L ^ 28 ≤ S.lamC / 6 := by
      have h6 : 6 / S.lamC ≤ lv.L ^ 28 := (le_max_right _ _).trans hL28_ge
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := (div_le_iff₀ hσ).1 h6
      linarith
    have hab := abs_le.1 (hdiff.trans hinv_le)
    exact ⟨by linarith [hlamf_ge], by linarith [hlamf_le]⟩
  -- Auxiliary fixed-`K` bounds for `fullGalSynth`, `fullGalDxCLM`, `fullGalFlatOp`, and `fullGalProj`:
  obtain ⟨C_synK, hCsynK_pos, hSynK⟩ := exists_fullGalSynth_hmLe_bound hP (N := N) (K := K) (r := i) hN hi1
  obtain ⟨C_exti, hCexti_pos, hExti⟩ := fullGalProj_props hP i hi1
  obtain ⟨C_hmi, hChmi_pos, hMulHmi⟩ := hmLeRaw_mul_hm hlo hlt (m := i) (by omega)
  have hR0_i : ∃ C_R0 : ℝ, 0 < C_R0 ∧
      ∀ s ∈ J, ∀ U : FullGalH S.P.lo S.P.hi K i,
        HmLe (N : ℝ) S.P i (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s)
          (fullGalSynth N K i U)) (C_R0 * (C_synK * ‖U‖)) := by
    have hrun : ∀ (C_R0 ε_R0 d_R0 : ℝ), 0 < C_R0 → ε_all ≤ ε_R0 → d_R0 ≤ d_all →
        (∀ {N' : ℕ} {k' : Option ℝ} {lamf' lam' Bhat' : ℝ} {Φ' : ℝ × ℝ → ℝ × ℝ}
          {Z' Z₁' Z₂' f' : ℝ × ℝ → ℝ} {a' b' : ℝ → ℝ} {δ₁' δ₂' bΦ' A' : ℝ} {J' : ℕ},
          1 ≤ N' → (1 : ℝ) ≤ (N' : ℝ) → KindOK d_R0 k' →
          (S.lamC / 2 ≤ lamf' ∧ lamf' ≤ 2 * S.lamC) → (S.lamC / 2 ≤ lam' ∧ lam' ≤ 2 * S.lamC) →
          (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → Z' p = Z₁' p + Z₂' p) →
          (∀ p : ℝ × ℝ, Z₁' p = a' p.2 * cos p.1 + b' p.2 * sin p.1) →
          CmLe S.P (i + 2) Z₁' δ₁' → PerX (N' : ℝ) Z₂' → CmLe S.P (i + 2) Z₂' δ₂' →
          PerX (N' : ℝ) Φ' → FieldCmLe (i + 2) Φ' bΦ' →
          0 ≤ δ₁' → 0 ≤ δ₂' → 0 ≤ bΦ' → δ₁' + δ₂' ≤ ε_R0 →
          PerX (N' : ℝ) f' → ContDiffOn ℝ ((i - 1 : ℕ) : WithTop ℕ∞) f' (univ ×ˢ S.P.E) → 0 ≤ A' →
          J' ≤ i → HmLeJ (N' : ℝ) S.P i J' f' A' →
          let dInv := match k' with | some d => d⁻¹ | none => 0
          let rem := δ₁' ^ 2 + δ₂' + dInv + |lam' - lamf'| + |Bhat'| + bΦ'
          HmLeJ (N' : ℝ) S.P i J' (R0Op ϱ k' S.P lamf' lam' Bhat' Φ' Z' f')
            (C_R0 * (δ₁' + rem) * A')) →
        ∃ C_R : ℝ, 0 < C_R ∧ ∀ s ∈ J, ∀ U : FullGalH S.P.lo S.P.hi K i,
          HmLe (N : ℝ) S.P i (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s)
            (fullGalSynth N K i U)) (C_R * (C_synK * ‖U‖)) := by
      intro C_R0 ε_R0 d_R0 hCR0 hεR hdR hBound
      let M_fac : ℝ := max C₀ 0 / lv.L ^ 22 + ((max C₀ 0 / lv.L ^ 22) ^ 2 + 1 / lv.L ^ 28 + 1 / lv.L ^ 28 + 1 / lv.L ^ 28) + 1
      refine ⟨C_R0 * M_fac, by dsimp only [M_fac]; positivity, fun s hs U => ?_⟩
      obtain ⟨hZeq, ⟨as, bs, hZ1⟩, hZ1c, hZ2p, hZ2c⟩ := hZsp s hs
      obtain ⟨hΦp, bΦ, hΦc, hb_le⟩ := hrf.coef s hs
      have hbΦ_nn : 0 ≤ bΦ := (norm_nonneg _).trans (hΦc.2 0 (Nat.zero_le _) (0, 0))
      have hk_R0 : KindOK d_R0 rf.k := by
        cases hk : rf.k with
        | none => trivial
        | some d =>
          have hd := hkind_all; rw [hk] at hd; exact hdR.trans hd
      have hZ1c' : CmLe S.P (i + 2) (Z₁ s) (max C₀ 0 / lv.L ^ 22) :=
        cmLe_of_le (by omega) (cmLe_mono hZ1c (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))
      have hZ2c' : CmLe S.P (i + 2) (Z₂ s) (1 / lv.L ^ 28) := cmLe_of_le (by omega) hZ2c
      have hΦc' : FieldCmLe (i + 2) (rf.Φ s) bΦ :=
        ⟨hΦc.1.of_le (Nat.cast_le.2 (by omega)), fun j hj q => hΦc.2 j (by omega) q⟩
      have hres := hBound (Bhat' := rf.Bhat s) (J' := i) hN hN1 hk_R0 hlamf_band (hlam_band s hs) hZeq hZ1 hZ1c' hZ2p hZ2c' hΦp hΦc'
        hδ1_nn hδ2_nn hbΦ_nn (hδ_sum_le.trans hεR) (fullGalSynth_perX hN U)
        (fullGalSynth_contDiffOn hP hi2 U) (by positivity) le_rfl (hSynK U)
      have hopt_nn : 0 ≤ (match rf.k with | some d => d⁻¹ | none => 0) := by
        cases hk : rf.k with
        | none => exact le_rfl
        | some d =>
          have hd := hrf.kind; rw [hk] at hd
          have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd
          exact inv_nonneg.2 hd_pos.le
      have hfac_nn : 0 ≤ C_R0 * (max C₀ 0 / lv.L ^ 22 + ((max C₀ 0 / lv.L ^ 22) ^ 2 + 1 / lv.L ^ 28 +
          (match rf.k with | some d => d⁻¹ | none => 0) + |rf.lam s - lamf| + |rf.Bhat s| + bΦ)) * (C_synK * ‖U‖) := by
        have hsum_nn : 0 ≤ max C₀ 0 / lv.L ^ 22 + ((max C₀ 0 / lv.L ^ 22) ^ 2 + 1 / lv.L ^ 28 +
            (match rf.k with | some d => d⁻¹ | none => 0) + |rf.lam s - lamf| + |rf.Bhat s| + bΦ) := by
          linarith [hδ1_nn, sq_nonneg (max C₀ 0 / lv.L ^ 22), hδ2_nn, hopt_nn, abs_nonneg (rf.lam s - lamf), abs_nonneg (rf.Bhat s), hbΦ_nn]
        exact mul_nonneg (mul_nonneg hCR0.le hsum_nn) (by positivity)
      refine hmLeRaw_mono_bound hfac_nn ?_ hres
      have hopt : (match rf.k with | some d => d⁻¹ | none => 0) ≤ 1 / lv.L ^ 28 := by
        cases hk : rf.k with
        | none => positivity
        | some d =>
          have hd := hrf.kind; rw [hk] at hd
          rw [one_div]; exact inv_anti₀ (by positivity) hd
      have hle_fac : (max C₀ 0 / lv.L ^ 22 + ((max C₀ 0 / lv.L ^ 22) ^ 2 + 1 / lv.L ^ 28 +
            (match rf.k with | some d => d⁻¹ | none => 0) + |rf.lam s - lamf| + |rf.Bhat s| + bΦ)) ≤ M_fac := by
        dsimp only [M_fac]; linarith
      have hnnA : 0 ≤ C_synK * ‖U‖ := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_fac hCR0.le) hnnA
    rcases hi with rfl | rfl
    · exact hrun C_R0_1 ε_R0_1 d_R0_1 hCR0_1
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hR0_1
    · exact hrun C_R0_2 ε_R0_2 d_R0_2 hCR0_2
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hR0_2
  obtain ⟨C_R0, hCR0_pos, hR0_bd⟩ := hR0_i
  -- Smooth `cSmOp` (evaluated at `Z₁ s + Z₂ s`, which agrees with `rf.Z s` on `S.P.E`) has global `PerX N` and `CmLe S.P (m + 1)`:
  let M_csm : ℝ := C_dec * (max C₀ 0 / lv.L ^ 22 + ((max C₀ 0 / lv.L ^ 22) ^ 2 + 1 / lv.L ^ 28 + 1 / lv.L ^ 28 + 1 / lv.L ^ 28) + 1)
  have hMcsm_pos : 0 < M_csm := by dsimp only [M_csm]; positivity
  have hcSm_props : ∀ s ∈ J,
      (∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) p =
          cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (fun q => Z₁ s q + Z₂ s q) p) ∧
      PerX (N : ℝ) (cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (fun q => Z₁ s q + Z₂ s q)) ∧
      CmLe S.P (m + 1) (cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (fun q => Z₁ s q + Z₂ s q)) M_csm ∧
      CmLe S.P (m + 1) (cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s)) M_csm := fun s hs => by
    obtain ⟨hZeq, ⟨as, bs, hZ1⟩, hZ1c, hZ2p, hZ2c⟩ := hZsp s hs
    obtain ⟨hΦp, bΦ, hΦc, hb_le⟩ := hrf.coef s hs
    have hbΦ_nn : 0 ≤ bΦ := (norm_nonneg _).trans (hΦc.2 0 (Nat.zero_le _) (0, 0))
    have hk_dec : KindOK d_dec rf.k := by
      cases hk : rf.k with
      | none => trivial
      | some d => have hd := hkind_all; rw [hk] at hd; exact ((le_max_left _ _).trans (le_max_left _ _)).trans hd
    have hZ1c' : CmLe S.P (m + 2) (Z₁ s) (max C₀ 0 / lv.L ^ 22) :=
      cmLe_mono hZ1c (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    have hdec := hDec N rf.k lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (Z₁ s) (Z₂ s) as bs
      (max C₀ 0 / lv.L ^ 22) (1 / lv.L ^ 28) bΦ hN hN1 hk_dec hlamf_band (hlam_band s hs)
      hZeq hZ1 hZ1c' hZ2p hZ2c hΦp hΦc hδ1_nn hδ2_nn hbΦ_nn
      (hδ_sum_le.trans ((min_le_left _ _).trans (min_le_left _ _)))
    obtain ⟨hcongrZ, ⟨_, _, hper_s, _, hcm, _, _⟩, _⟩ := hdec
    have hopt : (match rf.k with | some d => d⁻¹ | none => 0) ≤ 1 / lv.L ^ 28 := by
      cases hk : rf.k with
      | none => positivity
      | some d =>
        have hd := hrf.kind; rw [hk] at hd; rw [one_div]; exact inv_anti₀ (by positivity) hd
    have hle_csm : max C₀ 0 / lv.L ^ 22 + ((max C₀ 0 / lv.L ^ 22) ^ 2 + 1 / lv.L ^ 28 +
          (match rf.k with | some d => d⁻¹ | none => 0) + |rf.lam s - lamf| + |rf.Bhat s| + bΦ) ≤
        max C₀ 0 / lv.L ^ 22 + ((max C₀ 0 / lv.L ^ 22) ^ 2 + 1 / lv.L ^ 28 + 1 / lv.L ^ 28 + 1 / lv.L ^ 28) + 1 := by
      linarith
    have hcmZ : CmLe S.P (m + 1) (cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s)) M_csm :=
      cmLe_mono hcm (mul_le_mul_of_nonneg_left hle_csm hC_dec.le)
    exact ⟨fun p hp => (hcongrZ p hp).1, hper_s, cmLe_congr (fun p hp => (hcongrZ p hp.2).1.symm) hcmZ, hcmZ⟩
  -- For any `s ∈ J` and `U : FullGalH`, define `rawOp s U` and prove `ContinuousOn` + `HmLe i` + `PerX` + linearity!
  let rawOp : ℝ → FullGalH S.P.lo S.P.hi K i → ℝ × ℝ → ℝ := fun s U p =>
    linF ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K i U) p -
      rf.cr s p * dxFn (fullGalSynth N K i U) p
  let M_flat : ℝ := ‖fullGalFlatOp hS N K i hN hlamf_pos 0‖
  let M_dx : ℝ := ‖fullGalDxCLM (lo := S.P.lo) (hi := S.P.hi) N K i‖
  let M_raw : ℝ := ((i + 1 : ℕ) : ℝ) ^ 3 *
    (C_synK * M_flat + ((i + 1 : ℕ) : ℝ) * (2 : ℝ) ^ i * M_csm * (C_synK * M_dx) +
      C_hmi * ε * (C_synK * M_dx) + C_R0 * C_synK)
  have hMraw_nn : 0 ≤ M_raw := by dsimp only [M_raw]; positivity
  have hraw_props : ∀ s ∈ J, ∀ U : FullGalH S.P.lo S.P.hi K i,
      ContinuousOn (rawOp s U) (univ ×ˢ S.P.E) ∧
      HmLe (N : ℝ) S.P i (rawOp s U) (M_raw * ‖U‖) := by
    intro s hs U
    have hlam_pos : 0 < rf.lam s := by linarith [(hlam_band s hs).1]
    obtain ⟨hZeq, ⟨as, bs, hZ1⟩, hZ1c, hZ2p, hZ2c⟩ := hZsp s hs
    obtain ⟨hΦp, bΦ, hΦc, _⟩ := hrf.coef s hs
    have hbΦ_nn : 0 ≤ bΦ := (norm_nonneg _).trans (hΦc.2 0 (Nat.zero_le _) (0, 0))
    obtain ⟨hcsm_eq, hcsm_per, hcsm_cm_s, hcsm_cm_Z⟩ := hcSm_props s hs
    -- Differentiability of `graphAZ` and `fullGalSynth U` in `x` on `univ ×ˢ S.P.E`:
    have hAZ_diff : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        DifferentiableAt ℝ (fun x => graphAZ ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2)) p.1 := fun p hp => by
      have h1d : ContDiffOn ℝ (1 : ℕ) (fun x : ℝ => cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2)) univ :=
        (hcsm_cm_Z.1.of_le (by exact_mod_cast (show 1 ≤ m + 1 by omega))).comp
          (contDiff_id.prodMk contDiff_const).contDiffOn fun x _ => ⟨trivial, hp⟩
      have hd := (h1d.differentiableOn (by simp) p.1 trivial).differentiableAt Filter.univ_mem
      have hfun : (fun x => graphAZ ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2)) =
          fun x => (rf.lam s)⁻¹ * (cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2) + lamf * stripU S.P p.2) := by
        funext x; unfold cSmOp; field_simp [hlam_pos.ne']; ring
      rw [hfun]; exact (hd.add (differentiableAt_const _)).const_mul _
    have hf_cd1 : ContDiffOn ℝ (1 : ℕ) (fullGalSynth N K i U) (univ ×ˢ S.P.E) :=
      (fullGalSynth_contDiffOn hP hi2 U).of_le (by exact_mod_cast (show 1 ≤ i - 1 by omega))
    have hf_diff : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → DifferentiableAt ℝ (fun x => fullGalSynth N K i U (x, p.2)) p.1 := fun p hp =>
      ((hf_cd1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x _ => ⟨trivial, hp⟩).differentiableOn
        (by simp) p.1 trivial).differentiableAt Filter.univ_mem
    -- Pointwise exact decomposition of `rawOp s U` on `univ ×ˢ S.P.E`:
    let g_flat := fullGalSynth N K i (fullGalFlatOp hS N K i hN hlamf_pos 0 U)
    let g_dx := fullGalSynth N K i (fullGalDxCLM N K i U)
    let g_csm := fun p => -(cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (fun q => Z₁ s q + Z₂ s q) p * g_dx p)
    let g_cr := fun p => -(rf.cr s p * g_dx p)
    let g_R0 := R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K i U)
    have hraw_eq : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → rawOp s U p = g_flat p + g_csm p + g_cr p + g_R0 p := fun p hp => by
      have hdec := lateRHSFn_decomp_unweighted ϱ hS rf.k lamf rf.lam rf.Bhat rf.Φ rf.Z rf.cr (fun _ _ => 0) s
        (fullGalSynth N K i U) p (hAZ_diff p hp) (hf_diff p hp)
      have h1 : rawOp s U p = lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr (fun _ _ => 0) s (fullGalSynth N K i U) p := by
        unfold rawOp lateRHSFn; ring
      rw [h1, hdec, flatL_fullGalSynth ϱ hS hN hi1 hlamf_pos 0 U hp,
        dxFn_fullGalSynth hlo hi1 U hp, hcsm_eq p hp]
      dsimp only [g_flat, g_csm, g_cr, g_R0, g_dx]; ring
    -- Continuity of each piece on `univ ×ˢ S.P.E`:
    have hg_flat_c : ContinuousOn g_flat (univ ×ˢ S.P.E) := fullGalSynth_continuousOn hP hi1 _
    have hg_dx_c : ContinuousOn g_dx (univ ×ˢ S.P.E) := fullGalSynth_continuousOn hP hi1 _
    have hg_csm_c : ContinuousOn g_csm (univ ×ˢ S.P.E) := (hcsm_cm_s.1.continuousOn.mul hg_dx_c).neg
    have hg_cr_c : ContinuousOn g_cr (univ ×ˢ S.P.E) := ((hrf.cr_bd s hs).c1.continuousOn.mul hg_dx_c).neg
    have hg_R0_c : ContinuousOn g_R0 (univ ×ˢ S.P.E) := by
      have hk_cR0 : KindOK d_cR0 rf.k := by
        cases hk : rf.k with
        | none => trivial
        | some d =>
          have hd := hkind_all; rw [hk] at hd
          exact (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hd
      have hZ1c' : CmLe S.P (m + 2) (Z₁ s) (max C₀ 0 / lv.L ^ 22) :=
        cmLe_mono hZ1c (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
      exact (hContR0 hN hN1 hk_cR0 hlamf_band (hlam_band s hs) hZeq hZ1 hZ1c' hZ2p hZ2c hΦp hΦc
        hδ1_nn hδ2_nn hbΦ_nn (hδ_sum_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (fullGalSynth_perX hN U) hf_cd1).1
    have hcont : ContinuousOn (rawOp s U) (univ ×ˢ S.P.E) :=
      (((hg_flat_c.add hg_csm_c).add hg_cr_c).add hg_R0_c).congr fun p hp => hraw_eq p hp.2
    -- `HmLe N S.P i` bound for each of the 4 pieces:
    have hg_flat_hm : HmLe (N : ℝ) S.P i g_flat (C_synK * M_flat * ‖U‖) :=
      hmLeRaw_mono_bound (by positivity) (by
        have h1 : ‖fullGalFlatOp hS N K i hN hlamf_pos 0 U‖ ≤ M_flat * ‖U‖ :=
          (fullGalFlatOp hS N K i hN hlamf_pos 0).le_opNorm U
        calc C_synK * ‖fullGalFlatOp hS N K i hN hlamf_pos 0 U‖
            ≤ C_synK * (M_flat * ‖U‖) := mul_le_mul_of_nonneg_left h1 hCsynK_pos.le
          _ = C_synK * M_flat * ‖U‖ := by ring) (hSynK _)
    have hg_dx_hm : HmLe (N : ℝ) S.P i g_dx (C_synK * M_dx * ‖U‖) :=
      hmLeRaw_mono_bound (by positivity) (by
        have h1 : ‖fullGalDxCLM (lo := S.P.lo) (hi := S.P.hi) N K i U‖ ≤ M_dx * ‖U‖ :=
          (fullGalDxCLM (lo := S.P.lo) (hi := S.P.hi) N K i).le_opNorm U
        calc C_synK * ‖fullGalDxCLM (lo := S.P.lo) (hi := S.P.hi) N K i U‖
            ≤ C_synK * (M_dx * ‖U‖) := mul_le_mul_of_nonneg_left h1 hCsynK_pos.le
          _ = C_synK * M_dx * ‖U‖ := by ring) (hSynK _)
    have hg_dx_int : IntegrableOn g_dx (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume :=
      ((hg_dx_c.mono (Set.prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (Set.prod_mono Ioc_subset_Icc_self subset_rfl)
    have hg_csm_hm : HmLe (N : ℝ) S.P i g_csm (((i + 1 : ℕ) : ℝ) * (2 : ℝ) ^ i * M_csm * (C_synK * M_dx) * ‖U‖) := by
      have hcsm_i : CmLe S.P i (cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (fun q => Z₁ s q + Z₂ s q)) M_csm :=
        cmLe_of_le (by omega) hcsm_cm_s
      have hmul := hmLeRaw_mul_cm hN1 hlo hlt hMcsm_pos.le (by positivity) hcsm_per hcsm_i.1 hcsm_i.2 hg_dx_int hg_dx_hm
      have hneg := hmLeRaw_smul (-1 : ℝ) (by positivity) hmul
      have hneg' : HmLeRaw (N : ℝ) S.P.lo S.P.hi i g_csm
          (((i + 1 : ℕ) : ℝ) * (2 : ℝ) ^ i * M_csm * (C_synK * M_dx * ‖U‖)) := by
        simpa [g_csm] using hneg
      exact hmLeRaw_mono_bound (by positivity) (le_of_eq (by ring)) hneg'
    have hg_cr_hm : HmLe (N : ℝ) S.P i g_cr (C_hmi * ε * (C_synK * M_dx) * ‖U‖) := by
      have hcr_i : HmLe (N : ℝ) S.P i (rf.cr s) ε := hmLeRaw_mono_order (by omega) (hrf.cr_bd s hs).bound
      have hmul := hMulHmi N hN (rf.cr s) g_dx ε (C_synK * M_dx * ‖U‖) hε (by positivity)
        (hrf.cr_bd s hs).per (hrf.cr_bd s hs).c1.continuousOn hcr_i
        (fullGalSynth_perX hN _) hg_dx_c hg_dx_hm
      have hneg := hmLeRaw_smul (-1 : ℝ) (by positivity) hmul
      have hneg' : HmLeRaw (N : ℝ) S.P.lo S.P.hi i g_cr (C_hmi * ε * (C_synK * M_dx * ‖U‖)) := by
        simpa [g_cr] using hneg
      exact hmLeRaw_mono_bound (by positivity) (le_of_eq (by ring)) hneg'
    have hg_R0_hm : HmLe (N : ℝ) S.P i g_R0 (C_R0 * C_synK * ‖U‖) :=
      hmLeRaw_mono_bound (by positivity) (le_of_eq (by ring)) (hR0_bd s hs U)
    have hsum3 := hmLe_add_fg hP (by positivity) (by positivity)
      (hmLe_add_fg hP (by positivity) (by positivity)
        (hmLe_add_fg hP (by positivity) (by positivity) hg_flat_hm hg_csm_hm) hg_cr_hm) hg_R0_hm
    have hae : (fun p => g_flat p + g_csm p + g_cr p + g_R0 p) =ᵐ[cylMeasure (N : ℝ) S.P] rawOp s U := by
      have hcyl : cylMeasure (N : ℝ) S.P = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ S.P.E) := by
        unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      rw [hcyl]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with p hp
      exact (hraw_eq p hp.2).symm
    have hraw_hm : HmLe (N : ℝ) S.P i (rawOp s U) (M_raw * ‖U‖) := by
      have hi_ge1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i + 1)
      have hbound_le : ((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) *
            (C_synK * M_flat * ‖U‖ + ((i + 1 : ℕ) : ℝ) * (2 : ℝ) ^ i * M_csm * (C_synK * M_dx) * ‖U‖) +
            C_hmi * ε * (C_synK * M_dx) * ‖U‖) + C_R0 * C_synK * ‖U‖) ≤ M_raw * ‖U‖ := by
        have h := cubic_nest_le hi_ge1 (a := C_synK * M_flat * ‖U‖)
          (b := ((i + 1 : ℕ) : ℝ) * (2 : ℝ) ^ i * M_csm * (C_synK * M_dx) * ‖U‖)
          (c := C_hmi * ε * (C_synK * M_dx) * ‖U‖) (d := C_R0 * C_synK * ‖U‖)
          (by positivity) (by positivity)
        exact h.trans (le_of_eq (by dsimp only [M_raw]; ring))
      have hweq : ∀ p' q' : ℕ, weakL2Raw (N : ℝ) S.P.lo S.P.hi p' q' (rawOp s U) =
          weakL2Raw (N : ℝ) S.P.lo S.P.hi p' q' (fun p => g_flat p + g_csm p + g_cr p + g_R0 p) := fun p' q' => by
        unfold weakL2Raw
        refine iSup_congr fun ψ => congrArg ENNReal.ofReal (congrArg abs (integral_congr_ae ?_))
        filter_upwards [hae] with p hp; rw [hp]
      have hraw_eq_hm : HmLeRaw (N : ℝ) S.P.lo S.P.hi i (rawOp s U)
          (((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) *
            (C_synK * M_flat * ‖U‖ + ((i + 1 : ℕ) : ℝ) * (2 : ℝ) ^ i * M_csm * (C_synK * M_dx) * ‖U‖) +
            C_hmi * ε * (C_synK * M_dx) * ‖U‖) + C_R0 * C_synK * ‖U‖)) := by
        refine ⟨hsum3.1.congr hae, ?_⟩
        unfold hmSqRaw at hsum3 ⊢; simp_rw [hweq]; exact hsum3.2
      exact hmLeRaw_mono_bound (by positivity) hbound_le hraw_eq_hm
    exact ⟨hcont, hraw_hm⟩
  -- Linearity of `rawOp s U` in `U` on `univ ×ˢ S.P.E`:
  have hraw_lin : ∀ s ∈ J, ∀ (U V : FullGalH S.P.lo S.P.hi K i) (t : ℝ), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      rawOp s (U + t • V) p = rawOp s U p + t * rawOp s V p := by
    intro s hs U V t p hp
    have hlam_pos : 0 < rf.lam s := by linarith [(hlam_band s hs).1]
    obtain ⟨hZeq, ⟨as, bs, hZ1⟩, hZ1c, hZ2p, hZ2c⟩ := hZsp s hs
    obtain ⟨_, _, _, hcsm_cm_Z⟩ := hcSm_props s hs
    have hAZ_diff : DifferentiableAt ℝ (fun x => graphAZ ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2)) p.1 := by
      have h1d : ContDiffOn ℝ (1 : ℕ) (fun x : ℝ => cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2)) univ :=
        (hcsm_cm_Z.1.of_le (by exact_mod_cast (show 1 ≤ m + 1 by omega))).comp
          (contDiff_id.prodMk contDiff_const).contDiffOn fun x _ => ⟨trivial, hp⟩
      have hd := (h1d.differentiableOn (by simp) p.1 trivial).differentiableAt Filter.univ_mem
      have hfun : (fun x => graphAZ ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2)) =
          fun x => (rf.lam s)⁻¹ * (cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2) + lamf * stripU S.P p.2) := by
        funext x; unfold cSmOp; field_simp [hlam_pos.ne']; ring
      rw [hfun]; exact (hd.add (differentiableAt_const _)).const_mul _
    have hfU_cd1 : ContDiffOn ℝ (1 : ℕ) (fullGalSynth N K i U) (univ ×ˢ S.P.E) :=
      (fullGalSynth_contDiffOn hP hi2 U).of_le (by exact_mod_cast (show 1 ≤ i - 1 by omega))
    have hfV_cd1 : ContDiffOn ℝ (1 : ℕ) (fullGalSynth N K i V) (univ ×ˢ S.P.E) :=
      (fullGalSynth_contDiffOn hP hi2 V).of_le (by exact_mod_cast (show 1 ≤ i - 1 by omega))
    have hfu_diff : DifferentiableAt ℝ (fun x => fullGalSynth N K i U (x, p.2)) p.1 :=
      ((hfU_cd1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x _ => ⟨trivial, hp⟩).differentiableOn
        (by simp) p.1 trivial).differentiableAt Filter.univ_mem
    have hfv_diff : DifferentiableAt ℝ (fun x => fullGalSynth N K i V (x, p.2)) p.1 :=
      ((hfV_cd1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x _ => ⟨trivial, hp⟩).differentiableOn
        (by simp) p.1 trivial).differentiableAt Filter.univ_mem
    have hdx_lin : dxFn (fullGalSynth N K i (U + t • V)) p =
        dxFn (fullGalSynth N K i U) p + t * dxFn (fullGalSynth N K i V) p := by
      rw [dxFn_fullGalSynth hlo hi1 (U + t • V) hp, map_add, map_smul,
        fullGalSynth_add hlo hlt hi1 _ _ hp, fullGalSynth_smul hlo hi1 t _ hp,
        dxFn_fullGalSynth hlo hi1 U hp, dxFn_fullGalSynth hlo hi1 V hp]
    -- Linearity of `dxT` at `rf.k` on `P.p * (fullGalSynth (U + t • V))` via `dxT_add_smul_anyLam`:
    have hdxT_lin : dxT ϱ rf.k (rf.lam s) S.P (rf.Z s) (fun q => S.P.p q.2 * fullGalSynth N K i (U + t • V) q) p =
        dxT ϱ rf.k (rf.lam s) S.P (rf.Z s) (fun q => S.P.p q.2 * fullGalSynth N K i U q) p +
        t * dxT ϱ rf.k (rf.lam s) S.P (rf.Z s) (fun q => S.P.p q.2 * fullGalSynth N K i V q) p := by
      have hp_sm : ContDiff ℝ ∞ S.P.p := by
        have : S.P.p = fun y => -deriv S.P.b y := funext fun y => by rw [hP.b_deriv]; ring
        rw [this]; exact (contDiff_infty_iff_deriv.1 hP.b_smooth).2.neg
      have hp_cd1 : ContDiffOn ℝ (1 : ℕ) (fun q : ℝ × ℝ => S.P.p q.2) (univ ×ˢ S.P.E) :=
        ((hp_sm.of_le (by simp)).comp contDiff_snd).contDiffOn
      have hk_lin : KindOK (max (4 * (S.P.hi + 1)) 12) rf.k := by
        cases hk : rf.k with
        | none => trivial
        | some d =>
          have hd := hkind_all; rw [hk] at hd
          exact ((le_max_right _ _).trans (le_max_right _ _)).trans hd
      have hZs_per : PerX (N : ℝ) (fun q => Z₁ s q + Z₂ s q) := fun q => by
        dsimp only
        have h1 : Z₁ s (q.1 + 2 * π * (N : ℝ), q.2) = Z₁ s q := by
          rw [hZ1, hZ1, show q.1 + 2 * π * (N : ℝ) = q.1 + (N : ℕ) * (2 * π) by ring,
            Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
        rw [h1, hZ2p q]
      have hZs_cm2 : CmLe S.P 2 (fun q => Z₁ s q + Z₂ s q) (max C₀ 0 / lv.L ^ 22 + 1 / lv.L ^ 28) :=
        cmLe_of_le (by omega) (cmLe_add hP
          (cmLe_mono hZ1c (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))) hZ2c)
      have hcongr_q : dxT ϱ rf.k (rf.lam s) S.P (rf.Z s)
            (fun q => S.P.p q.2 * fullGalSynth N K i (U + t • V) q) p =
          dxT ϱ rf.k (rf.lam s) S.P (rf.Z s)
            (fun q => S.P.p q.2 * fullGalSynth N K i U q + t * (S.P.p q.2 * fullGalSynth N K i V q)) p := by
        have hT_eq : ∀ d : ℝ, ∀ x : ℝ,
            Tcut ϱ d (rf.lam s) S.P (rf.Z s) (fun q => S.P.p q.2 * fullGalSynth N K i (U + t • V) q) (x, p.2) =
            Tcut ϱ d (rf.lam s) S.P (rf.Z s)
              (fun q => S.P.p q.2 * fullGalSynth N K i U q + t * (S.P.p q.2 * fullGalSynth N K i V q)) (x, p.2) := fun d x => by
          unfold Tcut
          refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
          refine setIntegral_congr_fun (measurableSet_symE hlo) fun y' hy' => ?_
          dsimp only
          rw [fullGalSynth_add hlo hlt hi1 U (t • V) (q := (x', y')) hy',
            fullGalSynth_smul hlo hi1 t V (q := (x', y')) hy']; ring
        cases rf.k with
        | some d => unfold dxT; simp_rw [hT_eq d]
        | none => unfold dxT; simp_rw [hT_eq]
      rw [hcongr_q]
      exact hDxT_lin t hN hk_lin (hlam_band s hs) hZeq hZs_per (by positivity)
        (hδ_sum_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
        hZs_cm2 (fun q => by dsimp only; rw [fullGalSynth_perX hN U q]) (hp_cd1.mul hfU_cd1)
        (fun q => by dsimp only; rw [fullGalSynth_perX hN V q]) (hp_cd1.mul hfV_cd1) p hp
    unfold rawOp linF
    have hsyn_add : ∀ x, fullGalSynth N K i (U + t • V) (x, p.2) =
        fullGalSynth N K i U (x, p.2) + t * fullGalSynth N K i V (x, p.2) := fun x => by
      rw [fullGalSynth_add hlo hlt hi1 U (t • V) (q := (x, p.2)) hp,
        fullGalSynth_smul hlo hi1 t V (q := (x, p.2)) hp]
    have hmul_eq : (fun x => graphAZ ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2) *
          fullGalSynth N K i (U + t • V) (x, p.2)) =
        fun x => graphAZ ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2) * fullGalSynth N K i U (x, p.2) +
          t * (graphAZ ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2) * fullGalSynth N K i V (x, p.2)) := by
      funext x; rw [hsyn_add x]; ring
    rw [hmul_eq]
    have hdm : deriv (fun x => graphAZ ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2) * fullGalSynth N K i U (x, p.2) +
          t * (graphAZ ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2) * fullGalSynth N K i V (x, p.2))) p.1 =
        deriv (fun x => graphAZ ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2) * fullGalSynth N K i U (x, p.2)) p.1 +
        t * deriv (fun x => graphAZ ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2) * fullGalSynth N K i V (x, p.2)) p.1 := by
      have hd1 := (HasDerivAt.fun_mul hAZ_diff.hasDerivAt hfu_diff.hasDerivAt).differentiableAt
      have hd2 := (HasDerivAt.fun_mul hAZ_diff.hasDerivAt hfv_diff.hasDerivAt).differentiableAt
      rw [show (fun x => graphAZ ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2) * fullGalSynth N K i U (x, p.2) +
            t * (graphAZ ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2) * fullGalSynth N K i V (x, p.2))) =
          (fun x => graphAZ ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2) * fullGalSynth N K i U (x, p.2)) +
          fun x => t * (graphAZ ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2) * fullGalSynth N K i V (x, p.2)) from rfl,
        deriv_add hd1 (hd2.const_mul t), deriv_const_mul t hd2]
    rw [hdm, hdxT_lin, hdx_lin, hsyn_add p.1]; ring
  -- Construct `Aop s : FullGalH →L[ℝ] FullGalH` for `s ∈ J` (and `0` outside `J`):
  let M_A : ℝ := (√C_exti / √(π * (N : ℝ))) * M_raw
  have hMA_nn : 0 ≤ M_A := mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hMraw_nn
  let Aop : ℝ → FullGalH S.P.lo S.P.hi K i →L[ℝ] FullGalH S.P.lo S.P.hi K i := fun s =>
    if hs : s ∈ J then
      fullGalProj_mkCLM hP hN hi1 (rawOp s) hMraw_nn hCexti_pos hExti (hraw_props s hs) (hraw_lin s hs)
    else 0
  have hAop_bd : ∀ s ∈ J, ‖Aop s‖ ≤ M_A := fun s hs => by
    dsimp only [Aop]; rw [dite_eq_left hs]
    exact fullGalProj_mkCLM_norm_le hP hN hi1 (rawOp s) hMraw_nn hCexti_pos hExti (hraw_props s hs) (hraw_lin s hs)
  have hAop_apply : ∀ s ∈ J, ∀ U : FullGalH S.P.lo S.P.hi K i,
      Aop s U = fullGalProj S.P.lo S.P.hi N K i (rawOp s U) := fun s hs U => by
    dsimp only [Aop]; rw [dite_eq_left hs]
    exact fullGalProj_mkCLM_apply hP hN hi1 (rawOp s) hMraw_nn hCexti_pos hExti (hraw_props s hs) (hraw_lin s hs) U
  have hAop_sot : ∀ U : FullGalH S.P.lo S.P.hi K i,
      AEStronglyMeasurable (fun s => Aop s U) (volume.restrict J) := fun U => by
    have hk_meas : KindOK d_meas rf.k := by
      cases hk : rf.k with
      | none => trivial
      | some d =>
        have hd := hkind_all; rw [hk] at hd
        exact (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hd
    have hpt_m : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        AEStronglyMeasurable (fun s => rawOp s U p) (volume.restrict J) := fun p hp =>
      (hMeas hJ_meas hN hN1 hk_meas hlamf_band hrf.meas.1 hrf.meas.2.1 hlam_band hrf.meas.2.2
        (fun s hs => by
          obtain ⟨h1, h2, h3, h4, h5⟩ := hZsp s hs
          obtain ⟨h6, b, h7, hb⟩ := hrf.coef s hs
          have hb_nn : 0 ≤ b := (norm_nonneg _).trans (h7.2 0 (Nat.zero_le _) (0, 0))
          have hb_le : b ≤ 1 / lv.L ^ 28 := by linarith [abs_nonneg (rf.lam s - lamf), abs_nonneg (rf.Bhat s)]
          exact ⟨h1, h2, cmLe_mono h3 (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)),
            h4, h5, h6, ⟨h7.1, fun j hj q => (h7.2 j hj q).trans hb_le⟩⟩)
        hδ1_nn hδ2_nn hδ2_nn (hδ_sum_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        (fullGalSynth_perX hN U)
        ((fullGalSynth_contDiffOn hP hi2 U).of_le (by exact_mod_cast (show 1 ≤ i - 1 by omega))) p hp).2.2.2.2
    have hproj_m : AEStronglyMeasurable (fun s => fullGalProj S.P.lo S.P.hi N K i (rawOp s U)) (volume.restrict J) :=
      aestronglyMeasurable_fullGalProj hP hN hi1 hJ_meas (mul_nonneg hMraw_nn (norm_nonneg U))
        (fun s hs => (hraw_props s hs U).1) (fun s hs => (hraw_props s hs U).2) hpt_m
    refine hproj_m.congr ?_
    filter_upwards [ae_restrict_mem hJ_meas] with s hs
    exact (hAop_apply s hs U).symm
  refine ⟨Aop, M_A, hMA_nn, hAop_bd, hAop_sot, hAop_apply, ?_⟩
  intro U₀ F hF_src
  -- Unpack `Src` on `F` to get `AEStronglyMeasurable` and uniform bound on `fullGalProj (F s)`!
  obtain ⟨B_F, hBF_hm⟩ := hF_src.bdd
  have hΩ_le : ∀ s ∈ J, lv.Omega lamf (lv.se lamf) s ≤ lv.Omega lamf (lv.se lamf) 0 := fun s hs => by
    unfold Level.Omega
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hSbd.1.le)
  have hF_unif : ∀ s ∈ J, HmLe (N : ℝ) S.P i (F s) (|B_F| * lv.Omega lamf (lv.se lamf) 0) := fun s hs => by
    have hΩ_pos : 0 ≤ lv.Omega lamf (lv.se lamf) s := (exp_pos _).le
    refine hmLeRaw_mono_bound (abs_nonneg (B_F * lv.Omega lamf (lv.se lamf) s))
      (by rw [abs_mul, abs_of_nonneg hΩ_pos]; exact mul_le_mul_of_nonneg_left (hΩ_le s hs) (abs_nonneg B_F))
      ⟨(hBF_hm s hs).1, by
        have hsq : |B_F * lv.Omega lamf (lv.se lamf) s| ^ 2 = (B_F * lv.Omega lamf (lv.se lamf) s) ^ 2 := sq_abs _
        rw [hsq]; exact (hBF_hm s hs).2⟩
  have hΩ0_nn : 0 ≤ lv.Omega lamf (lv.se lamf) 0 := (exp_pos _).le
  have hBFΩ_nn : 0 ≤ |B_F| * lv.Omega lamf (lv.se lamf) 0 := mul_nonneg (abs_nonneg B_F) hΩ0_nn
  let M_F : ℝ := (√C_exti / √(π * (N : ℝ))) * (|B_F| * lv.Omega lamf (lv.se lamf) 0)
  have hMF_nn : 0 ≤ M_F := mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hBFΩ_nn
  have hF_meas : AEStronglyMeasurable (fun s => fullGalProj S.P.lo S.P.hi N K i (F s)) (volume.restrict J) :=
    aestronglyMeasurable_fullGalProj hP hN hi1 hJ_meas hBFΩ_nn
      (fun s hs => hF_src.cont s hs) hF_unif (fun p hp => hF_src.meas p hp)
  have hF_bd : ∀ s ∈ J, ‖fullGalProj S.P.lo S.P.hi N K i (F s)‖ ≤ M_F := fun s hs =>
    (hExti (K := K) hN hBFΩ_nn (hF_src.cont s hs) (hF_unif s hs)).2.2.2
  exact ⟨hse_le, linear_banach_ode_sot_exists_unique hse_le (left_mem_Icc.mpr hse_le) hMA_nn hMF_nn
    Aop (fun s => fullGalProj S.P.lo S.P.hi N K i (F s)) hAop_sot hF_meas hAop_bd hF_bd U₀⟩

/-- Exact weighted-mode identification: for any `ContinuousOn` + `HmLe N P r` function `g`,
the `n`-th component of `fullGalToModeVec B hB (fullGalProj g)` has cosine/sine `L2E` entries
equal a.e. on `P.E` to `fModeCosRaw N n (wtdFn P g)` and `fModeSinRaw N n (wtdFn P g)`! -/
lemma fullGalToModeVec_fullGalProj_coeFn {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K)
    {g : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hg_c : ContinuousOn g (univ ×ˢ P.E)) (hg_hm : HmLe (N : ℝ) P r g A) (n : B) :
    (((fullGalToModeVec hP K r B hB (fullGalProj P.lo P.hi N K r g) n).ofLp.1 : L2E P.lo P.hi) : ℝ → ℝ)
      =ᵐ[volume.restrict P.E] fModeCosRaw N n.1 (wtdFn P g) ∧
    (((fullGalToModeVec hP K r B hB (fullGalProj P.lo P.hi N K r g) n).ofLp.2 : L2E P.lo P.hi) : ℝ → ℝ)
      =ᵐ[volume.restrict P.E] fModeSinRaw N n.1 (wtdFn P g) := by
  obtain ⟨_, _, hExt⟩ := fullGalProj_props hP r hr
  obtain ⟨_, hcs, _, _⟩ := hExt (K := K) hN hA hg_c hg_hm
  have hcomm_c : ∀ y : ℝ, Real.sign y * P.φ y * fModeCosRaw N n.1 g y = fModeCosRaw N n.1 (wtdFn P g) y := fun y => by
    unfold fModeCosRaw wtdFn
    rw [mul_left_comm (Real.sign y * P.φ y), ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun x _ => by ring
  have hcomm_s : ∀ y : ℝ, Real.sign y * P.φ y * fModeSinRaw N n.1 g y = fModeSinRaw N n.1 (wtdFn P g) y := fun y => by
    unfold fModeSinRaw wtdFn
    rw [mul_left_comm (Real.sign y * P.φ y), ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun x _ => by ring
  constructor
  · filter_upwards [wtdH1DCLM_coeFn hP r ((fullGalProj P.lo P.hi N K r g).2 ⟨n.1, hB n.2⟩).1,
      ae_restrict_mem (measurableSet_symE hP.lo_pos)] with y hy hyE
    change ((wtdH1DCLM hP r ((fullGalProj P.lo P.hi N K r g).2 ⟨n.1, hB n.2⟩).1 : L2E P.lo P.hi) : ℝ → ℝ) y = _
    rw [hy, (hcs ⟨n.1, hB n.2⟩ y hyE).1, hcomm_c y]
  · filter_upwards [wtdH1DCLM_coeFn hP r ((fullGalProj P.lo P.hi N K r g).2 ⟨n.1, hB n.2⟩).2,
      ae_restrict_mem (measurableSet_symE hP.lo_pos)] with y hy hyE
    change ((wtdH1DCLM hP r ((fullGalProj P.lo P.hi N K r g).2 ⟨n.1, hB n.2⟩).2 : L2E P.lo P.hi) : ℝ → ℝ) y = _
    rw [hy, (hcs ⟨n.1, hB n.2⟩ y hyE).2, hcomm_s y]

/-- **Exact `L²` norm bound on `fullGalToModeVec B hB (fullGalProj g)`** from `HmLe N P 0 (wtdFn g) A`:
`(π N) * ‖fullGalToModeVec B hB (fullGalProj g)‖² ≤ A²`! (Bessel's inequality on band `B`!) -/
lemma fullGalToModeVec_fullGalProj_norm_le {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K)
    {g : ℝ × ℝ → ℝ} {Ar A0 : ℝ} (hAr : 0 ≤ Ar) (hA0 : 0 ≤ A0)
    (hg_per : PerX (N : ℝ) g) (hg_c : ContinuousOn g (univ ×ˢ P.E)) (hg_hm : HmLe (N : ℝ) P r g Ar)
    (hw_hm0 : HmLe (N : ℝ) P 0 (wtdFn P g) A0) :
    √(π * (N : ℝ)) * ‖fullGalToModeVec hP K r B hB (fullGalProj P.lo P.hi N K r g)‖ ≤ A0 := by
  have hlo := hP.lo_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hpiN : 0 < π * (N : ℝ) := by positivity
  -- Use Bessel's inequality in `L²(cylMeasure N P)` for `wtdFn P g` against its own `B`-projection `w_B`!
  let V : ModeVec P B := fullGalToModeVec hP K r B hB (fullGalProj P.lo P.hi N K r g)
  -- For each `y ∈ P.E`, let `c_n(y) = fModeCosRaw N n (wtdFn P g) y`, `s_n(y) = fModeSinRaw N n (wtdFn P g) y`.
  -- By `0 ≤ ∫_0^{2πN} (wtdFn P g (x, y) - ∑_{n ∈ B} (c_n(y) cos + s_n(y) sin))^2 dx`,
  -- `(π N) ∑_{n ∈ B} (c_n(y)² + s_n(y)²) ≤ ∫_0^{2πN} (wtdFn P g (x, y))² dx`!
  have hpt_bessel : ∀ y ∈ P.E,
      (π * (N : ℝ)) * ∑ n ∈ B,
        (fModeCosRaw N n (wtdFn P g) y ^ 2 + fModeSinRaw N n (wtdFn P g) y ^ 2) ≤
      ∫ x in (0 : ℝ)..(2 * π * N), (wtdFn P g (x, y)) ^ 2 := fun y hy => by
    have hwg_c : Continuous (fun x => wtdFn P g (x, y)) := by
      have h1 : Continuous (fun x : ℝ => g (x, y)) :=
        continuousOn_univ.1 (hg_c.comp ((continuous_id.prodMk continuous_const).continuousOn (s := univ)) fun x _ => ⟨trivial, hy⟩)
      unfold wtdFn
      exact h1.const_mul (Real.sign y * P.φ y)
    let S_x : ℝ → ℝ := fun x => ∑ n ∈ B,
      (fModeCosRaw N n (wtdFn P g) y * cos ((n : ℝ) * x / N) +
       fModeSinRaw N n (wtdFn P g) y * sin ((n : ℝ) * x / N))
    have hcos_c : ∀ k : ℕ, Continuous (fun x : ℝ => cos ((k : ℝ) * x / N)) := fun k => by fun_prop
    have hsin_c : ∀ k : ℕ, Continuous (fun x : ℝ => sin ((k : ℝ) * x / N)) := fun k => by fun_prop
    have hlin_ii : ∀ (a b : ℝ) (u v : ℝ → ℝ), Continuous u → Continuous v →
        (∫ x in (0 : ℝ)..(2 * π * N), (a * u x + b * v x)) =
        a * (∫ x in (0 : ℝ)..(2 * π * N), u x) + b * (∫ x in (0 : ℝ)..(2 * π * N), v x) :=
      fun a b u v hu hv => by
        rw [intervalIntegral.integral_add ((hu.const_mul a).intervalIntegrable _ _)
          ((hv.const_mul b).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hS_c : Continuous S_x :=
      continuous_sum_fg B
        (fun n x => fModeCosRaw N n (wtdFn P g) y * cos ((n : ℝ) * x / N) +
          fModeSinRaw N n (wtdFn P g) y * sin ((n : ℝ) * x / N))
        fun n _ => ((hcos_c n).const_mul _).add ((hsin_c n).const_mul _)
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..(2 * π * N), (wtdFn P g (x, y) - S_x x) ^ 2 :=
      intervalIntegral.integral_nonneg (by positivity) fun x _ => sq_nonneg _
    have hexp : (fun x => (wtdFn P g (x, y) - S_x x) ^ 2) =
        fun x => (wtdFn P g (x, y)) ^ 2 - 2 * (wtdFn P g (x, y) * S_x x) + S_x x ^ 2 := by
      funext x; ring
    have hcross : (∫ x in (0 : ℝ)..(2 * π * N), wtdFn P g (x, y) * S_x x) =
        (π * (N : ℝ)) * ∑ n ∈ B,
          (fModeCosRaw N n (wtdFn P g) y ^ 2 + fModeSinRaw N n (wtdFn P g) y ^ 2) := by
      have h1 : (fun x => wtdFn P g (x, y) * S_x x) = fun x => ∑ n ∈ B,
          (fModeCosRaw N n (wtdFn P g) y * (wtdFn P g (x, y) * cos ((n : ℝ) * x / N)) +
           fModeSinRaw N n (wtdFn P g) y * (wtdFn P g (x, y) * sin ((n : ℝ) * x / N))) := by
        funext x; dsimp only [S_x]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
      rw [h1, intervalIntegral_sum_fg B
        (fun n x =>
          fModeCosRaw N n (wtdFn P g) y * (wtdFn P g (x, y) * cos ((n : ℝ) * x / N)) +
          fModeSinRaw N n (wtdFn P g) y * (wtdFn P g (x, y) * sin ((n : ℝ) * x / N)))
        0 (2 * π * N) fun n _ =>
          (((hwg_c.mul (hcos_c n)).const_mul _).add
           ((hwg_c.mul (hsin_c n)).const_mul _)).intervalIntegrable _ _,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hlin_ii _ _ (fun x => wtdFn P g (x, y) * cos ((n : ℝ) * x / N))
        (fun x => wtdFn P g (x, y) * sin ((n : ℝ) * x / N))
        (hwg_c.mul (hcos_c n)) (hwg_c.mul (hsin_c n))]
      have hc : (∫ x in (0 : ℝ)..(2 * π * N), wtdFn P g (x, y) * cos ((n : ℝ) * x / N)) =
          (π * (N : ℝ)) * fModeCosRaw N n (wtdFn P g) y := by
        unfold fModeCosRaw; field_simp [hpiN.ne']
      have hs : (∫ x in (0 : ℝ)..(2 * π * N), wtdFn P g (x, y) * sin ((n : ℝ) * x / N)) =
          (π * (N : ℝ)) * fModeSinRaw N n (wtdFn P g) y := by
        unfold fModeSinRaw; field_simp [hpiN.ne']
      rw [hc, hs]; ring
    have hSsq : (∫ x in (0 : ℝ)..(2 * π * N), S_x x ^ 2) =
        (π * (N : ℝ)) * ∑ n ∈ B,
          (fModeCosRaw N n (wtdFn P g) y ^ 2 + fModeSinRaw N n (wtdFn P g) y ^ 2) := by
      have h1 : (fun x => S_x x ^ 2) = fun x => ∑ n ∈ B,
          (fModeCosRaw N n (wtdFn P g) y * (S_x x * cos ((n : ℝ) * x / N)) +
           fModeSinRaw N n (wtdFn P g) y * (S_x x * sin ((n : ℝ) * x / N))) := by
        funext x; rw [sq]; dsimp only [S_x]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ => by ring
      rw [h1, intervalIntegral_sum_fg B
        (fun n x =>
          fModeCosRaw N n (wtdFn P g) y * (S_x x * cos ((n : ℝ) * x / N)) +
          fModeSinRaw N n (wtdFn P g) y * (S_x x * sin ((n : ℝ) * x / N)))
        0 (2 * π * N) fun n _ =>
          (((hS_c.mul (hcos_c n)).const_mul _).add
           ((hS_c.mul (hsin_c n)).const_mul _)).intervalIntegrable _ _,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.1 (hB hn)).1
      rw [hlin_ii _ _ (fun x => S_x x * cos ((n : ℝ) * x / N))
        (fun x => S_x x * sin ((n : ℝ) * x / N))
        (hS_c.mul (hcos_c n)) (hS_c.mul (hsin_c n))]
      have hSc : (∫ x in (0 : ℝ)..(2 * π * N), S_x x * cos ((n : ℝ) * x / N)) =
          (π * (N : ℝ)) * fModeCosRaw N n (wtdFn P g) y := by
        have hx : (fun x => S_x x * cos ((n : ℝ) * x / N)) = fun x => ∑ k ∈ B,
            (fModeCosRaw N k (wtdFn P g) y * (cos ((k : ℝ) * x / N) * cos ((n : ℝ) * x / N)) +
             fModeSinRaw N k (wtdFn P g) y * (sin ((k : ℝ) * x / N) * cos ((n : ℝ) * x / N))) := by
          funext x; dsimp only [S_x]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [hx, intervalIntegral_sum_fg B
          (fun k x =>
            fModeCosRaw N k (wtdFn P g) y * (cos ((k : ℝ) * x / N) * cos ((n : ℝ) * x / N)) +
            fModeSinRaw N k (wtdFn P g) y * (sin ((k : ℝ) * x / N) * cos ((n : ℝ) * x / N)))
          0 (2 * π * N) fun k _ =>
            ((((hcos_c k).mul (hcos_c n)).const_mul _).add
             (((hsin_c k).mul (hcos_c n)).const_mul _)).intervalIntegrable _ _,
          Finset.sum_eq_single n]
        · rw [hlin_ii _ _ (fun x => cos ((n : ℝ) * x / N) * cos ((n : ℝ) * x / N))
            (fun x => sin ((n : ℝ) * x / N) * cos ((n : ℝ) * x / N))
            ((hcos_c n).mul (hcos_c n)) ((hsin_c n).mul (hcos_c n)),
            integral_cos_mul_cos N hN n n hn1 hn1, ite_eq_left rfl,
            show (∫ x in (0 : ℝ)..(2 * π * N), sin ((n : ℝ) * x / N) * cos ((n : ℝ) * x / N)) = 0 from by
              rw [show (fun x => sin ((n : ℝ) * x / N) * cos ((n : ℝ) * x / N)) =
                fun x => cos ((n : ℝ) * x / N) * sin ((n : ℝ) * x / N) from by funext x; ring]
              exact integral_cos_mul_sin N hN n n]
          ring
        · intro k hk hne
          rw [hlin_ii _ _ (fun x => cos ((k : ℝ) * x / N) * cos ((n : ℝ) * x / N))
            (fun x => sin ((k : ℝ) * x / N) * cos ((n : ℝ) * x / N))
            ((hcos_c k).mul (hcos_c n)) ((hsin_c k).mul (hcos_c n)),
            integral_cos_mul_cos N hN k n (Finset.mem_Icc.1 (hB hk)).1 hn1, ite_eq_right hne,
            show (∫ x in (0 : ℝ)..(2 * π * N), sin ((k : ℝ) * x / N) * cos ((n : ℝ) * x / N)) = 0 from by
              rw [show (fun x => sin ((k : ℝ) * x / N) * cos ((n : ℝ) * x / N)) =
                fun x => cos ((n : ℝ) * x / N) * sin ((k : ℝ) * x / N) from by funext x; ring]
              exact integral_cos_mul_sin N hN n k]
          ring
        · intro hnot; exact absurd hn hnot
      have hSs : (∫ x in (0 : ℝ)..(2 * π * N), S_x x * sin ((n : ℝ) * x / N)) =
          (π * (N : ℝ)) * fModeSinRaw N n (wtdFn P g) y := by
        have hx : (fun x => S_x x * sin ((n : ℝ) * x / N)) = fun x => ∑ k ∈ B,
            (fModeCosRaw N k (wtdFn P g) y * (cos ((k : ℝ) * x / N) * sin ((n : ℝ) * x / N)) +
             fModeSinRaw N k (wtdFn P g) y * (sin ((k : ℝ) * x / N) * sin ((n : ℝ) * x / N))) := by
          funext x; dsimp only [S_x]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [hx, intervalIntegral_sum_fg B
          (fun k x =>
            fModeCosRaw N k (wtdFn P g) y * (cos ((k : ℝ) * x / N) * sin ((n : ℝ) * x / N)) +
            fModeSinRaw N k (wtdFn P g) y * (sin ((k : ℝ) * x / N) * sin ((n : ℝ) * x / N)))
          0 (2 * π * N) fun k _ =>
            ((((hcos_c k).mul (hsin_c n)).const_mul _).add
             (((hsin_c k).mul (hsin_c n)).const_mul _)).intervalIntegrable _ _,
          Finset.sum_eq_single n]
        · rw [hlin_ii _ _ (fun x => cos ((n : ℝ) * x / N) * sin ((n : ℝ) * x / N))
            (fun x => sin ((n : ℝ) * x / N) * sin ((n : ℝ) * x / N))
            ((hcos_c n).mul (hsin_c n)) ((hsin_c n).mul (hsin_c n)),
            integral_cos_mul_sin N hN n n,
            integral_sin_mul_sin N hN n n hn1 hn1, ite_eq_left rfl]
          ring
        · intro k hk hne
          rw [hlin_ii _ _ (fun x => cos ((k : ℝ) * x / N) * sin ((n : ℝ) * x / N))
            (fun x => sin ((k : ℝ) * x / N) * sin ((n : ℝ) * x / N))
            ((hcos_c k).mul (hsin_c n)) ((hsin_c k).mul (hsin_c n)),
            integral_cos_mul_sin N hN k n,
            integral_sin_mul_sin N hN k n (Finset.mem_Icc.1 (hB hk)).1 hn1, ite_eq_right hne]
          ring
        · intro hnot; exact absurd hn hnot
      rw [hSc, hSs]; ring
    have hwg_sq_ii : IntervalIntegrable (fun x => (wtdFn P g (x, y)) ^ 2) volume 0 (2 * π * N) :=
      (by fun_prop : Continuous fun x => (wtdFn P g (x, y)) ^ 2).intervalIntegrable _ _
    have hS_sq_ii : IntervalIntegrable (fun x => S_x x ^ 2) volume 0 (2 * π * N) :=
      (by fun_prop : Continuous fun x => S_x x ^ 2).intervalIntegrable _ _
    have h2_ii : IntervalIntegrable (fun x => 2 * (wtdFn P g (x, y) * S_x x)) volume 0 (2 * π * N) :=
      ((hwg_c.mul hS_c).const_mul 2).intervalIntegrable _ _
    have hsub_ii : IntervalIntegrable (fun x => (wtdFn P g (x, y)) ^ 2 - 2 * (wtdFn P g (x, y) * S_x x))
        volume 0 (2 * π * N) := hwg_sq_ii.sub h2_ii
    rw [hexp, intervalIntegral.integral_add hsub_ii hS_sq_ii,
      intervalIntegral.integral_sub hwg_sq_ii h2_ii,
      intervalIntegral.integral_const_mul, hcross, hSsq] at hnn
    linarith
  -- Integrate `hpt_bessel` over `y ∈ P.E` and bound RHS by `A0 ^ 2` via `HmLe 0`:
  have hwg_cont : ContinuousOn (wtdFn P g) (univ ×ˢ P.E) := by
    have hsg : ContinuousOn (fun q : ℝ × ℝ => Real.sign q.2) (univ ×ˢ P.E) := by
      intro p hp
      have hne : p.2 ≠ 0 := by intro h0; have := hp.2.1; rw [h0, abs_zero] at this; linarith
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact (continuousAt_const.congr (by
          filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds h1] with q hq
          exact (Real.sign_of_neg hq).symm)).continuousWithinAt
      · exact (continuousAt_const.congr (by
          filter_upwards [((isOpen_Ioi (a := (0 : ℝ))).preimage continuous_snd).mem_nhds h2] with q hq
          exact (Real.sign_of_pos hq).symm)).continuousWithinAt
    exact (hsg.mul (hP.φ_smooth.continuous.comp continuous_snd).continuousOn).mul hg_c
  have hK : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) := isCompact_Icc.prod (isCompact_symE hlo)
  obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn (hwg_cont.mono (Set.prod_mono (subset_univ _) subset_rfl))
  have hwg_mem : MemLp (wtdFn P g) 2 (cylMeas (N : ℝ) P.lo P.hi) := by
    have hfin : IsFiniteMeasure (cylMeas (N : ℝ) P.lo P.hi) := isFiniteMeasure_cylMeas hlo
    have hcyl : cylMeas (N : ℝ) P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
      unfold cylMeas; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine MemLp.of_bound ?_ (max M0 0) ?_
    · rw [hcyl]
      exact (hwg_cont.mono (Set.prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
        (measurableSet_Ioc.prod (measurableSet_symE hlo))
    · rw [hcyl]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      exact (hM0 q ⟨⟨hq.1.1.le, hq.1.2⟩, hq.2⟩).trans (le_max_left _ _)
  have hint_wg : Integrable (fun q => (wtdFn P g q) ^ 2) (cylMeasure (N : ℝ) P) := hwg_mem.integrable_sq
  have hL2_le : (∫ q, (wtdFn P g q) ^ 2 ∂(cylMeasure (N : ℝ) P)) ≤ A0 ^ 2 := by
    have hweak := weakL2Raw_le_of_hmLeRaw (i := 0) (j := 0) (m := 0) hA0 (by omega) hw_hm0
    have hwg_per : PerXRaw (N : ℝ) (wtdFn P g) := fun q => by unfold wtdFn; rw [hg_per q]
    have hwd : HasWeakDxy (N : ℝ) P.lo P.hi 0 0 (wtdFn P g) (hwg_mem.toLp (wtdFn P g)) := by
      intro ψ _
      simp only [Nat.add_zero, pow_zero, one_mul]
      have hd0 : dxyRaw 0 0 ψ = ψ := by funext q; unfold dxyRaw; simp
      rw [hd0]
      refine integral_congr_ae ?_
      filter_upwards [hwg_mem.coeFn_toLp] with q hq; rw [hq]
    have hnorm := norm_toLp_le_of_hasWeakDxy_continuousOn hNpos hlo hP.lo_lt_hi hA0 hwg_per hwg_cont hwg_mem hwd hweak
    have hsq : (∫ q, (wtdFn P g q) ^ 2 ∂(cylMeasure (N : ℝ) P)) = ‖hwg_mem.toLp (wtdFn P g)‖ ^ 2 := by
      change (∫ q, (wtdFn P g q) ^ 2 ∂(cylMeas (N : ℝ) P.lo P.hi)) = _
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hwg_mem.coeFn_toLp] with q hq
      rw [hq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [hsq]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hint_lhs : IntegrableOn (fun y => (π * (N : ℝ)) * ∑ n ∈ B,
      (fModeCosRaw N n (wtdFn P g) y ^ 2 + fModeSinRaw N n (wtdFn P g) y ^ 2)) P.E volume := by
    refine (integrable_sum_fg (μ := volume.restrict P.E) B
      (fun n y => fModeCosRaw N n (wtdFn P g) y ^ 2 + fModeSinRaw N n (wtdFn P g) y ^ 2)
      fun n _ => ?_).const_mul _
    have hc := (continuousOn_fModeRaw hN hP hwg_cont).2.1 n
    have hs := (continuousOn_fModeRaw hN hP hwg_cont).2.2 n
    exact ((hc.pow 2).add (hs.pow 2)).integrableOn_compact (isCompact_symE hlo)
  have hint_rhs : IntegrableOn (fun y => ∫ x in (0 : ℝ)..(2 * π * N), (wtdFn P g (x, y)) ^ 2) P.E volume := by
    have h1 := hint_wg.integral_prod_right
    refine h1.congr (Eventually.of_forall fun y => ?_)
    exact (intervalIntegral.integral_of_le (by positivity)).symm
  have hmono := setIntegral_mono_on hint_lhs hint_rhs (measurableSet_symE hlo) hpt_bessel
  have hrhs_eq : (∫ y in P.E, ∫ x in (0 : ℝ)..(2 * π * N), (wtdFn P g (x, y)) ^ 2) =
      ∫ q, (wtdFn P g q) ^ 2 ∂(cylMeasure (N : ℝ) P) := by
    unfold cylMeasure; rw [integral_prod_symm _ hint_wg]
    refine setIntegral_congr_fun (measurableSet_symE hlo) fun y _ => ?_
    exact intervalIntegral.integral_of_le (by positivity)
  have hlhs_eq : (∫ y in P.E, (π * (N : ℝ)) * ∑ n ∈ B,
      (fModeCosRaw N n (wtdFn P g) y ^ 2 + fModeSinRaw N n (wtdFn P g) y ^ 2)) =
      (π * (N : ℝ)) * ‖V‖ ^ 2 := by
    rw [integral_const_mul, integral_sum_fg (μ := volume.restrict P.E) B
      (fun n y => fModeCosRaw N n (wtdFn P g) y ^ 2 + fModeSinRaw N n (wtdFn P g) y ^ 2)
      fun n _ =>
        (((continuousOn_fModeRaw hN hP hwg_cont).2.1 n).pow 2 |>.add
          (((continuousOn_fModeRaw hN hP hwg_cont).2.2 n).pow 2)).integrableOn_compact (isCompact_symE hlo)]
    congr 1
    rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_attach B]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [withLp_prod_norm_sq (V n), L2E_norm_sq_eq_symE hlo, L2E_norm_sq_eq_symE hlo]
    obtain ⟨hae_c, hae_s⟩ := fullGalToModeVec_fullGalProj_coeFn hP hN hr B hB hAr hg_c hg_hm n
    have hci : Integrable (fun y => fModeCosRaw N n.1 (wtdFn P g) y ^ 2) (volume.restrict P.E) :=
      (((continuousOn_fModeRaw hN hP hwg_cont).2.1 n.1).pow 2).integrableOn_compact (isCompact_symE hlo)
    have hsi : Integrable (fun y => fModeSinRaw N n.1 (wtdFn P g) y ^ 2) (volume.restrict P.E) :=
      (((continuousOn_fModeRaw hN hP hwg_cont).2.2 n.1).pow 2).integrableOn_compact (isCompact_symE hlo)
    rw [integral_add hci hsi]
    congr 1
    · exact integral_congr_ae (by filter_upwards [hae_c] with y hy; rw [hy])
    · exact integral_congr_ae (by filter_upwards [hae_s] with y hy; rw [hy])
  refine (sq_le_sq₀ (by positivity) hA0).1 ?_
  rw [mul_pow, Real.sq_sqrt hpiN.le, ← hlhs_eq]
  exact hmono.trans (hrhs_eq.le.trans hL2_le)

/-- Modewise diagonal flat operator `bandFlatOpCLM` on `ModeVec S.P B` acting on mode `n : B`
by `FrozenBands.flatModeOpCLM hS (lamf * n / N)`. -/
noncomputable def bandFlatOpCLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N K : ℕ} (hN : 1 ≤ N) {lamf : ℝ} (hlamf : 0 < lamf)
    (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K) :
    ModeVec S.P B →L[ℝ] ModeVec S.P B :=
  let hκ : ∀ n : B, 0 < lamf * (n.1 : ℝ) / N := fun n => by
    have hn1 : 1 ≤ n.1 := (Finset.mem_Icc.1 (hB n.2)).1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
    positivity
  let M : ℝ := ∑ n : B, ‖flatModeOpCLM hS (hκ n)‖
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  LinearMap.mkContinuous
    { toFun := fun V => WithLp.toLp 2 (fun n : B => flatModeOpCLM hS (hκ n) (V n))
      map_add' := fun V W => by
        apply WithLp.ofLp_injective; funext n; exact map_add (flatModeOpCLM hS (hκ n)) (V n) (W n)
      map_smul' := fun t V => by
        apply WithLp.ofLp_injective; funext n; exact map_smul (flatModeOpCLM hS (hκ n)) t (V n) }
    M
    (fun V => by
      have hsq : ‖WithLp.toLp 2 (fun n : B => flatModeOpCLM hS (hκ n) (V n))‖ ^ 2 ≤ (M * ‖V‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow]
        have hterm : ∀ n : B, ‖flatModeOpCLM hS (hκ n) (V n)‖ ^ 2 ≤ (‖flatModeOpCLM hS (hκ n)‖ * ‖V‖) ^ 2 := fun n => by
          have h1 : ‖flatModeOpCLM hS (hκ n) (V n)‖ ≤ ‖flatModeOpCLM hS (hκ n)‖ * ‖V‖ :=
            ((flatModeOpCLM hS (hκ n)).le_opNorm (V n)).trans
              (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le V n) (norm_nonneg _))
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        calc ∑ n : B, ‖flatModeOpCLM hS (hκ n) (V n)‖ ^ 2
            ≤ ∑ n : B, (‖flatModeOpCLM hS (hκ n)‖ ^ 2 * ‖V‖ ^ 2) := by
              refine Finset.sum_le_sum fun n _ => ?_
              rw [← mul_pow]; exact hterm n
          _ = (∑ n : B, ‖flatModeOpCLM hS (hκ n)‖ ^ 2) * ‖V‖ ^ 2 := (Finset.sum_mul _ _ _).symm
          _ ≤ M ^ 2 * ‖V‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              have hle : ∀ n : B, ‖flatModeOpCLM hS (hκ n)‖ ^ 2 ≤ ‖flatModeOpCLM hS (hκ n)‖ * M := fun n => by
                rw [sq]
                exact mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum (f := fun k : B => ‖flatModeOpCLM hS (hκ k)‖)
                    (fun _ _ => norm_nonneg _) (Finset.mem_univ n)) (norm_nonneg _)
              calc ∑ n : B, ‖flatModeOpCLM hS (hκ n)‖ ^ 2
                  ≤ ∑ n : B, (‖flatModeOpCLM hS (hκ n)‖ * M) := Finset.sum_le_sum fun n _ => hle n
                _ = M * M := (Finset.sum_mul _ _ _).symm
                _ = M ^ 2 := (sq M).symm
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM_nn (norm_nonneg V))).1 hsq)

lemma bandFlatOpCLM_apply {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N K : ℕ} (hN : 1 ≤ N) {lamf : ℝ} (hlamf : 0 < lamf)
    (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K) (V : ModeVec S.P B) (n : B) :
    bandFlatOpCLM hS hN hlamf B hB V n =
      flatModeOpCLM hS (show 0 < lamf * (n.1 : ℝ) / N by
        have := (Finset.mem_Icc.1 (hB n.2)).1; positivity) (V n) := rfl

/-- Exact intertwining `fullGalToModeVec B hB (fullGalFlatOp ... U) = bandFlatOpCLM B hB (fullGalToModeVec B hB U)`. -/
lemma fullGalToModeVec_comp_flatOp {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N K r : ℕ} (hN : 1 ≤ N) {lamf : ℝ} (hlamf : 0 < lamf)
    (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K) (U : FullGalH S.P.lo S.P.hi K r) :
    fullGalToModeVec hS.strip K r B hB (fullGalFlatOp hS N K r hN hlamf 0 U) =
      bandFlatOpCLM hS hN hlamf B hB (fullGalToModeVec hS.strip K r B hB U) := by
  apply WithLp.ofLp_injective; funext n
  exact fullGalToModeVec_flatOp hS hN hlamf B hB U n

/-- **Band-projected mild ODE:** projecting a `FullGalH` mild ODE
`U t = U₀ + ∫_a^t (fullGalFlatOp U(τ) + rem(τ)) dτ` onto ANY band `B ⊆ Finset.Icc 1 K`
yields the exact `ModeVec S.P B` mild ODE with flat operator `bandFlatOpCLM` and forcing
`fullGalToModeVec B hB (rem τ)`! -/
theorem fullGal_mild_band_proj {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N K r : ℕ} (hN : 1 ≤ N) {lamf : ℝ} (hlamf : 0 < lamf)
    (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K) {a b : ℝ} (hab : a ≤ b)
    (U : C(Icc a b, FullGalH S.P.lo S.P.hi K r)) (U₀ : FullGalH S.P.lo S.P.hi K r)
    (rhs rem : ℝ → FullGalH S.P.lo S.P.hi K r) (M_rhs : ℝ) (_hM : 0 ≤ M_rhs)
    (hrhs_m : AEStronglyMeasurable rhs (volume.restrict (Icc a b)))
    (hrhs_bd : ∀ τ ∈ Icc a b, ‖rhs τ‖ ≤ M_rhs)
    (hmild : ∀ t : Icc a b, U t = U₀ + ∫ τ in a..(t : ℝ), rhs τ)
    (hsplit : ∀ τ ∈ Icc a b, rhs τ =
      fullGalFlatOp hS N K r hN hlamf 0 (U (Set.projIcc a b hab τ)) + rem τ) :
    let W : C(Icc a b, ModeVec S.P B) :=
      ⟨fun t => fullGalToModeVec hS.strip K r B hB (U t),
        (fullGalToModeVec hS.strip K r B hB).continuous.comp U.continuous⟩
    ∀ s₁ s₂ : Icc a b,
      W s₂ - W s₁ = ∫ τ in (s₁ : ℝ)..(s₂ : ℝ),
        (bandFlatOpCLM hS hN hlamf B hB (W (Set.projIcc a b hab τ)) +
          fullGalToModeVec hS.strip K r B hB (rem τ)) := by
  intro W s₁ s₂
  have hrhs_int : IntegrableOn rhs (Icc a b) volume := by
    refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_rhs)).mono' hrhs_m ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact hrhs_bd τ hτ
  have hii_a_s1 : IntervalIntegrable rhs volume a (s₁ : ℝ) :=
    (hrhs_int.mono_set (by rw [uIcc_of_le s₁.2.1]; exact Icc_subset_Icc le_rfl s₁.2.2)).intervalIntegrable
  have hii_a_s2 : IntervalIntegrable rhs volume a (s₂ : ℝ) :=
    (hrhs_int.mono_set (by rw [uIcc_of_le s₂.2.1]; exact Icc_subset_Icc le_rfl s₂.2.2)).intervalIntegrable
  have hii_s1_s2 : IntervalIntegrable rhs volume (s₁ : ℝ) (s₂ : ℝ) := by
    have hsub : uIcc (s₁ : ℝ) (s₂ : ℝ) ⊆ Icc a b := uIcc_subset_Icc s₁.2 s₂.2
    exact (hrhs_int.mono_set hsub).intervalIntegrable
  have hU_diff : U s₂ - U s₁ = ∫ τ in (s₁ : ℝ)..(s₂ : ℝ), rhs τ := by
    rw [hmild s₂, hmild s₁, add_sub_add_left_eq_sub, sub_eq_iff_eq_add',
      intervalIntegral.integral_add_adjacent_intervals hii_a_s1 hii_s1_s2]
  have hW_diff : W s₂ - W s₁ = ∫ τ in (s₁ : ℝ)..(s₂ : ℝ), fullGalToModeVec hS.strip K r B hB (rhs τ) := by
    change fullGalToModeVec hS.strip K r B hB (U s₂) - fullGalToModeVec hS.strip K r B hB (U s₁) = _
    rw [← map_sub, hU_diff]
    exact ((fullGalToModeVec hS.strip K r B hB).intervalIntegral_comp_comm hii_s1_s2).symm
  rw [hW_diff]
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  have hτ_ab : τ ∈ Icc a b := uIcc_subset_Icc s₁.2 s₂.2 hτ
  rw [hsplit τ hτ_ab, map_add, fullGalToModeVec_comp_flatOp hS hN hlamf B hB]
  rfl

/-- Exact projection split of the late-time RHS on `fullGalSynth N K r U`:
`fullGalProj (linF ... f - cr * dxFn f) = fullGalFlatOp ... U + fullGalProj (-(cSmOp + cr) * dxFn f + R0Op f)`! -/
lemma fullGalProj_lateRHS_split (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N K r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (k : Option ℝ) {lamf : ℝ} (hlamf : 0 < lamf)
    (lam Bhat : ℝ → ℝ) (Φ : ℝ → ℝ × ℝ → ℝ × ℝ) (Z cr : ℝ → ℝ × ℝ → ℝ) (s : ℝ)
    (U : FullGalH S.P.lo S.P.hi K r)
    (hAZ_diff : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      DifferentiableAt ℝ (fun x => graphAZ ϱ k S.P (lam s) (Bhat s) (Φ s) (Z s) (x, p.2)) p.1)
    (hf_diff : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      DifferentiableAt ℝ (fun x => fullGalSynth N K r U (x, p.2)) p.1)
    {A_rem : ℝ} (hA_rem : 0 ≤ A_rem)
    (hrem_c : ContinuousOn (fun p =>
        -(cSmOp ϱ k S.P lamf (lam s) (Bhat s) (Φ s) (Z s) p + cr s p) *
          dxFn (fullGalSynth N K r U) p +
        R0Op ϱ k S.P lamf (lam s) (Bhat s) (Φ s) (Z s) (fullGalSynth N K r U) p) (univ ×ˢ S.P.E))
    (hrem_h : HmLe (N : ℝ) S.P r (fun p =>
        -(cSmOp ϱ k S.P lamf (lam s) (Bhat s) (Φ s) (Z s) p + cr s p) *
          dxFn (fullGalSynth N K r U) p +
        R0Op ϱ k S.P lamf (lam s) (Bhat s) (Φ s) (Z s) (fullGalSynth N K r U) p) A_rem) :
    fullGalProj S.P.lo S.P.hi N K r
      (fun p => linF ϱ k S.P (lam s) (Bhat s) (Φ s) (Z s) (fullGalSynth N K r U) p -
        cr s p * dxFn (fullGalSynth N K r U) p) =
      fullGalFlatOp hS N K r hN hlamf 0 U +
        fullGalProj S.P.lo S.P.hi N K r (fun p =>
          -(cSmOp ϱ k S.P lamf (lam s) (Bhat s) (Φ s) (Z s) p + cr s p) *
            dxFn (fullGalSynth N K r U) p +
          R0Op ϱ k S.P lamf (lam s) (Bhat s) (Φ s) (Z s) (fullGalSynth N K r U) p) := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  let g_flat := fullGalSynth N K r (fullGalFlatOp hS N K r hN hlamf 0 U)
  let g_rem : ℝ × ℝ → ℝ := fun p =>
    -(cSmOp ϱ k S.P lamf (lam s) (Bhat s) (Φ s) (Z s) p + cr s p) *
      dxFn (fullGalSynth N K r U) p +
    R0Op ϱ k S.P lamf (lam s) (Bhat s) (Φ s) (Z s) (fullGalSynth N K r U) p
  let g_lhs : ℝ × ℝ → ℝ := fun p =>
    linF ϱ k S.P (lam s) (Bhat s) (Φ s) (Z s) (fullGalSynth N K r U) p -
      cr s p * dxFn (fullGalSynth N K r U) p
  have heq : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → g_lhs p = g_flat p + 1 * g_rem p := fun p hp => by
    have hdec := lateRHSFn_decomp_unweighted ϱ hS k lamf lam Bhat Φ Z cr (fun _ _ => 0) s
      (fullGalSynth N K r U) p (hAZ_diff p hp) (hf_diff p hp)
    have h1 : g_lhs p = lateRHSFn ϱ k S.P lam Bhat Φ Z cr (fun _ _ => 0) s (fullGalSynth N K r U) p := by
      dsimp only [g_lhs]; unfold lateRHSFn; ring
    rw [h1, hdec, flatL_fullGalSynth ϱ hS hN hr hlamf 0 U hp]
    dsimp only [g_flat, g_rem]; ring
  obtain ⟨C_synK, hCsynK_pos, hSynK⟩ := exists_fullGalSynth_hmLe_bound hP (N := N) (K := K) (r := r) hN hr
  have hflat_c : ContinuousOn g_flat (univ ×ˢ S.P.E) := fullGalSynth_continuousOn hP hr _
  have hflat_h := hSynK (fullGalFlatOp hS N K r hN hlamf 0 U)
  have hadd := fullGalProj_add_smul hP (K := K) hN hr (by positivity) hA_rem hflat_c hrem_c hflat_h hrem_h 1
  have hcongr : fullGalProj S.P.lo S.P.hi N K r g_lhs =
      fullGalProj S.P.lo S.P.hi N K r (fun p => g_flat p + 1 * g_rem p) := by
    obtain ⟨_, _, hExt⟩ := fullGalProj_props hP r hr
    have hsum_c : ContinuousOn (fun p => g_flat p + (1 : ℝ) * g_rem p) (univ ×ˢ S.P.E) :=
      hflat_c.add ((continuousOn_const (c := (1 : ℝ))).mul hrem_c)
    have hrem1 : HmLe (N : ℝ) S.P r (fun p => (1 : ℝ) * g_rem p) A_rem := by
      have h := hmLeRaw_smul (1 : ℝ) hA_rem hrem_h
      have h' : HmLeRaw (N : ℝ) S.P.lo S.P.hi r (fun p => (1 : ℝ) * g_rem p) A_rem := by
        simpa only [abs_one, one_mul] using h
      exact h'
    have hsum_h := hmLe_add_fg hP (by positivity) hA_rem hflat_h hrem1
    obtain ⟨he0, hecs, _, _⟩ := hExt (K := K) hN (by positivity) hsum_c hsum_h
    unfold fullGalProj
    apply Prod.ext
    · exact extractH1D_eq_unique hlo hlt fun y hy => (he0 y hy).trans (by
        unfold fMode0Raw; congr 1; exact intervalIntegral.integral_congr fun x _ => (heq (x, y) hy).symm)
    · funext n; apply Prod.ext
      · exact extractH1D_eq_unique hlo hlt fun y hy => (hecs n y hy).1.trans (by
          unfold fModeCosRaw; congr 1; exact intervalIntegral.integral_congr fun x _ => by rw [heq (x, y) hy])
      · exact extractH1D_eq_unique hlo hlt fun y hy => (hecs n y hy).2.trans (by
          unfold fModeSinRaw; congr 1; exact intervalIntegral.integral_congr fun x _ => by rw [heq (x, y) hy])
  change fullGalProj S.P.lo S.P.hi N K r g_lhs =
    fullGalFlatOp hS N K r hN hlamf 0 U + fullGalProj S.P.lo S.P.hi N K r g_rem
  rw [hcongr, hadd, one_smul, fullGalProj_fullGalSynth hP hN hr]

end SQG.TermClose
