/-
Adiabatic unstable passage (`sqg.tex` §§9.3–9.4, 9.6), terminal subcritical frozen-semigroup
Duhamel bound (§9.6, `σ_f < h`), and unified per-mode pair passage solver on
`L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi`.

Parts:
1. Continuity of `opGevDerivK`/`opGodDerivK`/`opBe`/`opBo`, Hilbert-space critical triple
   `(critZ, qOfL2, pOfL2)` with complement coercivity (`Spectrum.complement`) and uniform
   `(z, ‖q‖, ‖P‖)` bounds (`Spectrum.deep` + `Spectrum.nearcrit`), and moving-basis
   differentiation + energy cancellation (`SpectralDeriv.critical_pair_hasDerivAt`,
   `AdiabaticODE.basis_deriv_decomp`, `AdiabaticODE.basis_deriv_energy_cancel`).
2. Exact `(x₁, x₂, u₊, u₋, E_c, E_Y)` energy derivatives (`pair_adiabatic_energy_derivs`),
   Riccati cone invariance (`riccati_cone_invariant`) and sharp alignment cone
   (`riccati_sharp_align_cone`), ambient shooting mixed solver `pair_adiabatic_mixed`
   (`v = v_inh + ((b - u₊(v_inh)(s_p)) / u_hom(s_p)) • v_hom`), and both unweighted
   (`backward_exp_kernel_ode`) and weighted (`WeightAlign.weighted_backward_ode_bound`) bounds.
3. Terminal subcritical (`σ_f < h`) frozen-semigroup bound via `NormedSpace.exp` +
   `Spectrum.frozen_{small,joint,away}` + `WeightAlign.duhamel_small_perturbation`.
-/
import Sqg.Strip.Passage.PairPassage

open Real Set MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace SQG.PassageAux

/-! ### Part 1: Continuity of `opGevDerivK`/`opGodDerivK` and critical triple in `L2Eplus` -/

/-- Continuity of `κ ↦ opGevDerivK hS κ` on `ℝ` (from joint continuity of `gkerDerivK` and
Heine–Cantor uniform continuity on compact rectangles). -/
lemma continuous_opGevDerivK {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    Continuous (opGevDerivK hS) := by
  have hlo : S.P.lo ≤ S.P.hi := hS.strip.lo_lt_hi.le
  have hlen : 0 < S.P.hi - S.P.lo := sub_pos.2 hS.strip.lo_lt_hi
  let K : ℝ → ℝ × ℝ → ℝ := fun κ p =>
    S.P.φ p.1 * (gkerDerivK κ (p.1 - p.2) + gkerDerivK κ (p.1 + p.2)) * S.P.φ p.2
  have hK_cont : Continuous (fun q : ℝ × (ℝ × ℝ) => K q.1 q.2) := by
    dsimp only [K]
    exact (((hS.strip.φ_smooth.continuous.comp (continuous_fst.comp continuous_snd)).mul
      ((continuous_comp_triple_sub continuous_gkerDerivK_joint).add
        (continuous_comp_triple_add continuous_gkerDerivK_joint))).mul
      (hS.strip.φ_smooth.continuous.comp (continuous_snd.comp continuous_snd)))
  rw [Metric.continuous_iff]
  intro κ₀ ε hε
  let rect : Set (ℝ × (ℝ × ℝ)) := Icc (κ₀ - 1) (κ₀ + 1) ×ˢ (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi)
  have huc := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) : IsCompact rect).uniformContinuousOn_of_continuous
    hK_cont.continuousOn
  have hε' : 0 < ε / (2 * (S.P.hi - S.P.lo)) := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / (2 * (S.P.hi - S.P.lo))) hε'
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun κ hκ => ?_⟩
  rw [dist_eq_norm]
  have hκ_mem : κ ∈ Icc (κ₀ - 1) (κ₀ + 1) := by
    have h1 : |κ - κ₀| < 1 := by rw [← Real.dist_eq]; exact lt_of_lt_of_le hκ (min_le_right _ _)
    have h2 := abs_lt.1 h1; exact ⟨by linarith, by linarith⟩
  have hκ0_mem : κ₀ ∈ Icc (κ₀ - 1) (κ₀ + 1) := ⟨by linarith, by linarith⟩
  have hdiff_cont : ContinuousOn (fun p => K κ p - K κ₀ p) (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi) :=
    ((hK_cont.comp (continuous_const.prodMk continuous_id)).sub
      (hK_cont.comp (continuous_const.prodMk continuous_id))).continuousOn
  have hdiff_eq : opGevDerivK hS κ - opGevDerivK hS κ₀ =
      symmIntOpCLM hlo (fun p => K κ p - K κ₀ p) hdiff_cont := by
    ext e : 1
    apply Lp.ext_iff.2
    rw [EventuallyEq, ae_μEplus_iff]
    have hK_c : ∀ r : ℝ, ContinuousOn (K r) (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi) := fun r =>
      (hK_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    have h1 : ((opGevDerivK hS κ e : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict (Icc S.P.lo S.P.hi)]
        fun y => ∫ y' in S.P.lo..S.P.hi, K κ (y, y') * (e : ℝ → ℝ) y' :=
      symmIntOpCLM_coeFn hlo (K κ) (hK_c κ) e
    have h2 : ((opGevDerivK hS κ₀ e : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict (Icc S.P.lo S.P.hi)]
        fun y => ∫ y' in S.P.lo..S.P.hi, K κ₀ (y, y') * (e : ℝ → ℝ) y' :=
      symmIntOpCLM_coeFn hlo (K κ₀) (hK_c κ₀) e
    have h3 := symmIntOpCLM_coeFn hlo (fun p => K κ p - K κ₀ p) hdiff_cont e
    have hsub := Lp.coeFn_sub (opGevDerivK hS κ e) (opGevDerivK hS κ₀ e)
    rw [EventuallyEq, ae_μEplus_iff] at hsub
    filter_upwards [hsub, h1, h2, h3] with y hys hy1 hy2 hy3
    change ((opGevDerivK hS κ e - opGevDerivK hS κ₀ e : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) y = _
    rw [hys, Pi.sub_apply, hy1, hy2, hy3]
    have he_int : IntegrableOn (e : ℝ → ℝ) (Icc S.P.lo S.P.hi) volume :=
      (memLp_μEplus_iff.1 (Lp.memLp e)).integrable one_le_two
    have hint_f : ∀ r : ℝ, IntervalIntegrable (fun y' => K r (y, y') * (e : ℝ → ℝ) y') volume S.P.lo S.P.hi := by
      intro r
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlo]
      have hKc : ContinuousOn (fun y' => K r (y, y')) (Icc S.P.lo S.P.hi) :=
        (hK_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hKc
      refine (he_int.norm.const_mul (max M 0)).mono'
        (hKc.aestronglyMeasurable measurableSet_Icc |>.mul he_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hM y' hy').trans (le_max_left _ _)) (abs_nonneg _)
    rw [← intervalIntegral.integral_sub (hint_f κ) (hint_f κ₀)]
    exact intervalIntegral.integral_congr fun y' _ => by ring
  rw [hdiff_eq]
  have hbd : ∀ p ∈ Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi, |K κ p - K κ₀ p| ≤ ε / (2 * (S.P.hi - S.P.lo)) := by
    intro p hp
    have hd : dist (κ, p) (κ₀, p) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact lt_of_lt_of_le hκ (min_le_left _ _)
    have hlt := hδ (κ, p) ⟨hκ_mem, hp⟩ (κ₀, p) ⟨hκ0_mem, hp⟩ hd
    rw [Real.dist_eq] at hlt
    exact hlt.le
  calc ‖symmIntOpCLM hlo (fun p => K κ p - K κ₀ p) hdiff_cont‖
      ≤ ε / (2 * (S.P.hi - S.P.lo)) * (S.P.hi - S.P.lo) :=
        symmIntOpCLM_opNorm_le hlo _ hdiff_cont hε'.le hbd
    _ = ε / 2 := by field_simp [hlen.ne']
    _ < ε := half_lt_self hε

/-- Continuity of `κ ↦ opGodDerivK hS κ` on `ℝ`. -/
lemma continuous_opGodDerivK {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    Continuous (opGodDerivK hS) := by
  have hlo : S.P.lo ≤ S.P.hi := hS.strip.lo_lt_hi.le
  have hlen : 0 < S.P.hi - S.P.lo := sub_pos.2 hS.strip.lo_lt_hi
  let K : ℝ → ℝ × ℝ → ℝ := fun κ p =>
    S.P.φ p.1 * (gkerDerivK κ (p.1 - p.2) - gkerDerivK κ (p.1 + p.2)) * S.P.φ p.2
  have hK_cont : Continuous (fun q : ℝ × (ℝ × ℝ) => K q.1 q.2) := by
    dsimp only [K]
    exact (((hS.strip.φ_smooth.continuous.comp (continuous_fst.comp continuous_snd)).mul
      ((continuous_comp_triple_sub continuous_gkerDerivK_joint).sub
        (continuous_comp_triple_add continuous_gkerDerivK_joint))).mul
      (hS.strip.φ_smooth.continuous.comp (continuous_snd.comp continuous_snd)))
  rw [Metric.continuous_iff]
  intro κ₀ ε hε
  have huc := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
      IsCompact (Icc (κ₀ - 1) (κ₀ + 1) ×ˢ (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi))).uniformContinuousOn_of_continuous
    hK_cont.continuousOn
  have hε' : 0 < ε / (2 * (S.P.hi - S.P.lo)) := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / (2 * (S.P.hi - S.P.lo))) hε'
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun κ hκ => ?_⟩
  rw [dist_eq_norm]
  have hκ_mem : κ ∈ Icc (κ₀ - 1) (κ₀ + 1) := by
    have h1 : |κ - κ₀| < 1 := by rw [← Real.dist_eq]; exact lt_of_lt_of_le hκ (min_le_right _ _)
    have h2 := abs_lt.1 h1; exact ⟨by linarith, by linarith⟩
  have hκ0_mem : κ₀ ∈ Icc (κ₀ - 1) (κ₀ + 1) := ⟨by linarith, by linarith⟩
  have hdiff_cont : ContinuousOn (fun p => K κ p - K κ₀ p) (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi) :=
    ((hK_cont.comp (continuous_const.prodMk continuous_id)).sub
      (hK_cont.comp (continuous_const.prodMk continuous_id))).continuousOn
  have hdiff_eq : opGodDerivK hS κ - opGodDerivK hS κ₀ =
      symmIntOpCLM hlo (fun p => K κ p - K κ₀ p) hdiff_cont := by
    ext e : 1
    apply Lp.ext_iff.2
    rw [EventuallyEq, ae_μEplus_iff]
    have hK_c : ∀ r : ℝ, ContinuousOn (K r) (Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi) := fun r =>
      (hK_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    have h1 : ((opGodDerivK hS κ e : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict (Icc S.P.lo S.P.hi)]
        fun y => ∫ y' in S.P.lo..S.P.hi, K κ (y, y') * (e : ℝ → ℝ) y' :=
      symmIntOpCLM_coeFn hlo (K κ) (hK_c κ) e
    have h2 : ((opGodDerivK hS κ₀ e : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict (Icc S.P.lo S.P.hi)]
        fun y => ∫ y' in S.P.lo..S.P.hi, K κ₀ (y, y') * (e : ℝ → ℝ) y' :=
      symmIntOpCLM_coeFn hlo (K κ₀) (hK_c κ₀) e
    have h3 := symmIntOpCLM_coeFn hlo (fun p => K κ p - K κ₀ p) hdiff_cont e
    have hsub := Lp.coeFn_sub (opGodDerivK hS κ e) (opGodDerivK hS κ₀ e)
    rw [EventuallyEq, ae_μEplus_iff] at hsub
    filter_upwards [hsub, h1, h2, h3] with y hys hy1 hy2 hy3
    change ((opGodDerivK hS κ e - opGodDerivK hS κ₀ e : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) y = _
    rw [hys, Pi.sub_apply, hy1, hy2, hy3]
    have he_int : IntegrableOn (e : ℝ → ℝ) (Icc S.P.lo S.P.hi) volume :=
      (memLp_μEplus_iff.1 (Lp.memLp e)).integrable one_le_two
    have hint_f : ∀ r : ℝ, IntervalIntegrable (fun y' => K r (y, y') * (e : ℝ → ℝ) y') volume S.P.lo S.P.hi := by
      intro r
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlo]
      have hKc : ContinuousOn (fun y' => K r (y, y')) (Icc S.P.lo S.P.hi) :=
        (hK_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hKc
      refine (he_int.norm.const_mul (max M 0)).mono'
        (hKc.aestronglyMeasurable measurableSet_Icc |>.mul he_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hM y' hy').trans (le_max_left _ _)) (abs_nonneg _)
    rw [← intervalIntegral.integral_sub (hint_f κ) (hint_f κ₀)]
    exact intervalIntegral.integral_congr fun y' _ => by ring
  rw [hdiff_eq]
  have hbd : ∀ p ∈ Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi, |K κ p - K κ₀ p| ≤ ε / (2 * (S.P.hi - S.P.lo)) := by
    intro p hp
    have hd : dist (κ, p) (κ₀, p) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact lt_of_lt_of_le hκ (min_le_left _ _)
    have hlt := hδ (κ, p) ⟨hκ_mem, hp⟩ (κ₀, p) ⟨hκ0_mem, hp⟩ hd
    rw [Real.dist_eq] at hlt
    exact hlt.le
  calc ‖symmIntOpCLM hlo (fun p => K κ p - K κ₀ p) hdiff_cont‖
      ≤ ε / (2 * (S.P.hi - S.P.lo)) * (S.P.hi - S.P.lo) :=
        symmIntOpCLM_opNorm_le hlo _ hdiff_cont hε'.le hbd
    _ = ε / 2 := by field_simp [hlen.ne']
    _ < ε := half_lt_self hε

lemma continuousOn_opBe {S : Shear} {c C s_a s_b cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_a s_b cr Cr) : ContinuousOn (opBe hS M) (Icc s_a s_b) :=
  (M.dB_cont.smul continuousOn_const).add
    (M.η_cont.smul ((continuous_opGevDerivK hS).comp_continuousOn M.κ_cont))

lemma continuousOn_opBo {S : Shear} {c C s_a s_b cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_a s_b cr Cr) : ContinuousOn (opBo hS M) (Icc s_a s_b) :=
  (M.dB_cont.smul continuousOn_const).add
    (M.η_cont.smul ((continuous_opGodDerivK hS).comp_continuousOn M.κ_cont))

/-- Helper: `S.ip` agrees for a.e.-equal functions on `Eplus = Icc lo hi`. -/
private lemma ip_congr_ae_Eplus {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf : f₁ =ᵐ[volume.restrict S.P.Eplus] f₂)
    (hg : g₁ =ᵐ[volume.restrict S.P.Eplus] g₂) :
    S.ip f₁ g₁ = S.ip f₂ g₂ := by
  unfold Shear.ip; congr 1
  rw [intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le, intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hf, hg] with y hyf hyg
  rw [hyf, hyg]

/-- Helper: `S.opD κ B` and `S.opK κ B` respect a.e. equality on `S.P.Eplus`. -/
private lemma opDK_congr_ae_Eplus {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (κ B : ℝ)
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

open Classical in
/-- Canonical `L2Eplus` critical vector `q(κ, B)` (zero outside `Δ < 0`). -/
def qOfL2 {S : Shear} {c C : ℝ} (_hS : GoodShear S c C) (κ B : ℝ) : L2Eplus S.P.lo S.P.hi :=
  if h : ∃ z q Pv, S.IsCritical κ B z q Pv then
    (memLp_μEplus_iff.2 h.choose_spec.choose_spec.choose_spec.q_L2).toLp h.choose_spec.choose
  else 0

open Classical in
/-- Canonical `L2Eplus` critical vector `P(κ, B)` (zero outside `Δ < 0`). -/
def pOfL2 {S : Shear} {c C : ℝ} (_hS : GoodShear S c C) (κ B : ℝ) : L2Eplus S.P.lo S.P.hi :=
  if h : ∃ z q Pv, S.IsCritical κ B z q Pv then
    (memLp_μEplus_iff.2 h.choose_spec.choose_spec.choose_spec.P_L2).toLp h.choose_spec.choose_spec.choose
  else 0

/-- Complete Hilbert-space characterization of the canonical critical triple
`(S.zOf κ B, qOfL2 hS κ B, pOfL2 hS κ B)` whenever `S.Delta κ B < 0`. -/
lemma crit_triple_props {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ B : ℝ}
    (hκ : 0 < κ) (hB : 0 ≤ B) (hΔ : S.Delta κ B < 0) :
    let z := S.zOf κ B
    let q := qOfL2 hS κ B
    let P := pOfL2 hS κ B
    0 < z ∧
    S.IsCritical κ B z (q : ℝ → ℝ) (P : ℝ → ℝ) ∧
    opDCLM hS hκ hB q = (-z) • P ∧
    opKCLM hS hκ hB P = z • q ∧
    ⟪q, opDCLM hS hκ hB q⟫ = -1 ∧
    ⟪P, opKCLM hS hκ hB P⟫ = 1 ∧
    ⟪q, P⟫ = z⁻¹ ∧
    0 < ⟪uVec hS, q⟫ := by
  have hex : ∃ z q Pv, S.IsCritical κ B z q Pv := (critical_iff hS κ B hκ hB).2 hΔ
  set z0 := hex.choose
  set q0 := hex.choose_spec.choose
  set P0 := hex.choose_spec.choose_spec.choose
  have hcr0 : S.IsCritical κ B z0 q0 P0 := hex.choose_spec.choose_spec.choose_spec
  have hz_eq : S.zOf κ B = z0 := zOf_eq hS κ B hκ hB hcr0
  have hq_def : qOfL2 hS κ B = (memLp_μEplus_iff.2 hcr0.q_L2).toLp q0 := by
    unfold qOfL2; exact dite_eq_left_of_eq_true (eq_true hex)
  have hP_def : pOfL2 hS κ B = (memLp_μEplus_iff.2 hcr0.P_L2).toLp P0 := by
    unfold pOfL2; exact dite_eq_left_of_eq_true (eq_true hex)
  have hq_ae : ((qOfL2 hS κ B : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] q0 := by
    rw [hq_def]; exact ae_μEplus_iff.1 (MemLp.coeFn_toLp _)
  have hP_ae : ((pOfL2 hS κ B : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] P0 := by
    rw [hP_def]; exact ae_μEplus_iff.1 (MemLp.coeFn_toLp _)
  have hDq : opDCLM hS hκ hB (qOfL2 hS κ B) = (-(S.zOf κ B)) • pOfL2 hS κ B := by
    apply Lp.ext_iff.2; rw [EventuallyEq, ae_μEplus_iff]
    have h1 := opDCLM_coeFn hS hκ hB (qOfL2 hS κ B)
    have h2 : S.opD κ B (qOfL2 hS κ B : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] S.opD κ B q0 :=
      (opDK_congr_ae_Eplus hS κ B hq_ae).1
    have h3 : S.opD κ B q0 =ᵐ[volume.restrict S.P.Eplus] fun y => -z0 * P0 y := hcr0.eqD
    have hsm := Lp.coeFn_smul (-(S.zOf κ B)) (pOfL2 hS κ B)
    rw [EventuallyEq, ae_μEplus_iff] at hsm
    filter_upwards [h1, h2, h3, hsm, hP_ae] with y hy1 hy2 hy3 hysm hyP
    rw [hy1, hy2, hy3, hysm, Pi.smul_apply, smul_eq_mul, hz_eq, hyP]
  have hKP : opKCLM hS hκ hB (pOfL2 hS κ B) = (S.zOf κ B) • qOfL2 hS κ B := by
    apply Lp.ext_iff.2; rw [EventuallyEq, ae_μEplus_iff]
    have h1 := opKCLM_coeFn hS hκ hB (pOfL2 hS κ B)
    have h2 : S.opK κ B (pOfL2 hS κ B : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] S.opK κ B P0 :=
      (opDK_congr_ae_Eplus hS κ B hP_ae).2
    have h3 : S.opK κ B P0 =ᵐ[volume.restrict S.P.Eplus] fun y => z0 * q0 y := hcr0.eqK
    have hsm := Lp.coeFn_smul (S.zOf κ B) (qOfL2 hS κ B)
    rw [EventuallyEq, ae_μEplus_iff] at hsm
    filter_upwards [h1, h2, h3, hsm, hq_ae] with y hy1 hy2 hy3 hysm hyq
    rw [hy1, hy2, hy3, hysm, Pi.smul_apply, smul_eq_mul, hz_eq, hyq]
  have hqDq : ⟪qOfL2 hS κ B, opDCLM hS hκ hB (qOfL2 hS κ B)⟫ = -1 := by
    rw [opDCLM_inner hS hκ hB]
    rw [ip_congr_ae_Eplus hS hq_ae (opDK_congr_ae_Eplus hS κ B hq_ae).1]
    exact hcr0.norm
  have hqP : ⟪qOfL2 hS κ B, pOfL2 hS κ B⟫ = (S.zOf κ B)⁻¹ := by
    have h1 : ⟪qOfL2 hS κ B, opDCLM hS hκ hB (qOfL2 hS κ B)⟫ = -(S.zOf κ B) * ⟪qOfL2 hS κ B, pOfL2 hS κ B⟫ := by
      rw [hDq, inner_smul_right]
    rw [hqDq] at h1
    have hz_pos : 0 < S.zOf κ B := by rw [hz_eq]; exact hcr0.z_pos
    field_simp [hz_pos.ne']; linarith
  have hPKP : ⟪pOfL2 hS κ B, opKCLM hS hκ hB (pOfL2 hS κ B)⟫ = 1 := by
    rw [hKP, inner_smul_right, real_inner_comm (qOfL2 hS κ B) (pOfL2 hS κ B), hqP]
    have hz_pos : 0 < S.zOf κ B := by rw [hz_eq]; exact hcr0.z_pos
    exact mul_inv_cancel₀ hz_pos.ne'
  have huq : 0 < ⟪uVec hS, qOfL2 hS κ B⟫ := by
    rw [uVec_inner_eq hS, ip_congr_ae_Eplus hS EventuallyEq.rfl hq_ae]
    exact hcr0.sign
  have hcrL2 : S.IsCritical κ B (S.zOf κ B) ((qOfL2 hS κ B : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ)
      ((pOfL2 hS κ B : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) := by
    refine ⟨by rw [hz_eq]; exact hcr0.z_pos, memLp_μEplus_iff.1 (Lp.memLp _),
      memLp_μEplus_iff.1 (Lp.memLp _), ?_, ?_, ?_, ?_⟩
    · filter_upwards [(opDK_congr_ae_Eplus hS κ B hq_ae).1, hcr0.eqD, hP_ae] with y hy1 hy2 hy3
      rw [hy1, hy2, hz_eq, hy3]
    · filter_upwards [(opDK_congr_ae_Eplus hS κ B hP_ae).2, hcr0.eqK, hq_ae] with y hy1 hy2 hy3
      rw [hy1, hy2, hz_eq, hy3]
    · rw [← opDCLM_inner hS hκ hB]; exact hqDq
    · rw [← uVec_inner_eq hS]; exact huq
  exact ⟨by rw [hz_eq]; exact hcr0.z_pos, hcrL2, hDq, hKP, hqDq, hPKP, hqP, huq⟩

/-- `Spectrum.complement` lifted directly to `L2Eplus`: throughout `Δ < 0`,
`c_c (1 + B) ‖e‖² ≤ ⟪e, D e⟫ ≤ C_c (1 + B) ‖e‖²` for `e ⊥ P`, and
`c_c (1 + B) ‖f‖² ≤ ⟪f, K f⟫ ≤ C_c (1 + B) ‖f‖²` for `f ⊥ q`. -/
lemma crit_complement_bounds {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ c_c C_c : ℝ, 0 < c_c ∧ 0 < C_c ∧ ∀ {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B),
      S.Delta κ B < 0 →
      (∀ e : L2Eplus S.P.lo S.P.hi, ⟪e, pOfL2 hS κ B⟫ = 0 →
        c_c * (1 + B) * ‖e‖ ^ 2 ≤ ⟪e, opDCLM hS hκ hB e⟫ ∧
        ⟪e, opDCLM hS hκ hB e⟫ ≤ C_c * (1 + B) * ‖e‖ ^ 2) ∧
      (∀ f : L2Eplus S.P.lo S.P.hi, ⟪f, qOfL2 hS κ B⟫ = 0 →
        c_c * (1 + B) * ‖f‖ ^ 2 ≤ ⟪f, opKCLM hS hκ hB f⟫ ∧
        ⟪f, opKCLM hS hκ hB f⟫ ≤ C_c * (1 + B) * ‖f‖ ^ 2) := by
  obtain ⟨c', C', hc'_pos, hcomp⟩ := complement hS
  refine ⟨c', max C' 1, hc'_pos, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun {κ B} hκ hB hΔ => ?_⟩
  have hcr := (crit_triple_props hS hκ hB hΔ).2.1
  have h1 := hcomp κ B (S.zOf κ B) (qOfL2 hS κ B : ℝ → ℝ) (pOfL2 hS κ B : ℝ → ℝ) hκ hB hcr
  have h1B : 0 ≤ 1 + B := by linarith
  constructor
  · intro e he
    have he' : S.ip (e : ℝ → ℝ) (pOfL2 hS κ B : ℝ → ℝ) = 0 := by rwa [← L2Eplus_inner_eq_ip hS]
    have h2 := h1.1 (e : ℝ → ℝ) (memLp_μEplus_iff.1 (Lp.memLp e)) he'
    rw [← opDCLM_inner hS hκ hB, ← L2Eplus_inner_eq_ip hS, real_inner_self_eq_norm_sq] at h2
    exact ⟨h2.1, h2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h1B) (sq_nonneg _))⟩
  · intro f hf
    have hf' : S.ip (f : ℝ → ℝ) (qOfL2 hS κ B : ℝ → ℝ) = 0 := by rwa [← L2Eplus_inner_eq_ip hS]
    have h2 := h1.2 (f : ℝ → ℝ) (memLp_μEplus_iff.1 (Lp.memLp f)) hf'
    rw [← opKCLM_inner hS hκ hB, ← L2Eplus_inner_eq_ip hS, real_inner_self_eq_norm_sq] at h2
    exact ⟨h2.1, h2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h1B) (sq_nonneg _))⟩

/-- Uniform quantitative bounds on `(z, ‖q‖, ‖P‖)` across the ENTIRE unstable region `Δ < 0`
(combining `Spectrum.deep` and `Spectrum.nearcrit`):
- `z * ‖q‖ ≤ C_z * √(1 + B)` and `z * ‖P‖ ≤ C_z * √((1 + B) * ellRaw κ)`
- `c_z * min 1 κ * √(min 1 |Δ|) ≤ z ≤ C_z * (1 + B) * ellRaw κ`
- `‖q‖ ≤ C_z / √((1 + B) * min 1 |Δ|)` and `‖P‖ ≤ C_z / (min 1 κ * √(1 + B))`. -/
lemma crit_z_norm_bounds {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ c_z C_z : ℝ, 0 < c_z ∧ 0 < C_z ∧ ∀ {κ B : ℝ}, 0 < κ → 0 ≤ B →
      S.Delta κ B < 0 →
      S.zOf κ B * ‖qOfL2 hS κ B‖ ≤ C_z * √(1 + B) ∧
      S.zOf κ B * ‖pOfL2 hS κ B‖ ≤ C_z * √((1 + B) * ellRaw κ) ∧
      c_z * min 1 κ * √(min 1 |S.Delta κ B|) ≤ S.zOf κ B ∧
      S.zOf κ B ≤ C_z * (1 + B) * ellRaw κ ∧
      ‖qOfL2 hS κ B‖ ≤ C_z / √((1 + B) * min 1 |S.Delta κ B|) ∧
      ‖pOfL2 hS κ B‖ ≤ C_z / (min 1 κ * √(1 + B)) := by
  obtain ⟨M₀, cd, Cd, hcd_pos, hdeep⟩ := deep hS
  set M₁ := max M₀ 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨cn, Cn, hcn_pos, hnear⟩ := nearcrit hS M₁
  have hφ_pos : 0 < S.P.normSqφ := shear_normSqφ_pos hS
  set A_m : ℝ := max (S.P.normSqφ / π) 1
  have hAm_pos : 0 < A_m := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set C_Δ : ℝ := max C 0 + M₁ + 1
  have hCΔ_pos : 0 < C_Δ := by positivity
  set Cd' := max Cd 1
  set Cn' := max Cn 1
  have hCd'_pos : 0 < Cd' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCn'_pos : 0 < Cn' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set c_z : ℝ := min (cd * √M₁) cn
  have hcz_pos : 0 < c_z := lt_min (by positivity) hcn_pos
  set C_z : ℝ := max (Cd' * √Cd' * √A_m + 1) (Cn' * √Cn' * √C_Δ + 1)
  have hCz_pos : 0 < C_z := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨c_z, C_z, hcz_pos, hCz_pos, fun {κ B} hκ hB hΔ => ?_⟩
  have h1B : 0 < 1 + B := by linarith
  have h1B_ge : 1 ≤ 1 + B := by linarith
  have hell_ge : 1 ≤ ellRaw κ := ellRaw_ge_one κ
  have hminκ_pos : 0 < min 1 κ := lt_min zero_lt_one hκ
  have hminκ_le1 : min 1 κ ≤ 1 := min_le_left _ _
  have hΔ_abs_pos : 0 < |S.Delta κ B| := abs_pos.2 hΔ.ne
  have hminΔ_pos : 0 < min 1 |S.Delta κ B| := lt_min zero_lt_one hΔ_abs_pos
  have hminΔ_le1 : min 1 |S.Delta κ B| ≤ 1 := min_le_left _ _
  have htr := crit_triple_props hS hκ hB hΔ
  have hz_pos : 0 < S.zOf κ B := htr.1
  have hcr := htr.2.1
  have hq_ip : S.ip (qOfL2 hS κ B : ℝ → ℝ) (qOfL2 hS κ B : ℝ → ℝ) = ‖qOfL2 hS κ B‖ ^ 2 := by
    rw [← L2Eplus_inner_eq_ip hS, real_inner_self_eq_norm_sq]
  have hP_ip : S.ip (pOfL2 hS κ B : ℝ → ℝ) (pOfL2 hS κ B : ℝ → ℝ) = ‖pOfL2 hS κ B‖ ^ 2 := by
    rw [← L2Eplus_inner_eq_ip hS, real_inner_self_eq_norm_sq]
  have hvt_lo : (min 1 κ) ^ 2 ≤ vartheta κ B := by
    unfold vartheta
    have h1 : (min 1 κ) ^ 2 ≤ 1 := by nlinarith [hminκ_pos.le, hminκ_le1]
    have h2 : (min 1 κ) ^ 2 ≤ κ ^ 2 * ell κ := by
      have hmin_le : min 1 κ ≤ κ := min_le_right _ _
      have hsq : (min 1 κ) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ hminκ_pos.le hmin_le 2
      have hell1 : 1 ≤ ell κ := ellRaw_ge_one κ
      nlinarith [sq_nonneg κ]
    exact le_min h1 (by linarith)
  have hvt_le1 : vartheta κ B ≤ 1 := min_le_left _ _
  have hvt_pos : 0 < vartheta κ B := lt_of_lt_of_le (sq_pos_of_pos hminκ_pos) hvt_lo
  have hm_le_ell : S.mstar κ B ≤ A_m * ellRaw κ := by
    unfold Shear.mstar
    have hlog_le : max (log (1 / κ)) 0 ≤ ellRaw κ := by unfold ellRaw; linarith
    have hinv : (1 + B)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1B_ge
    calc S.P.normSqφ / (π * (1 + B)) * max (log (1 / κ)) 0
        = (S.P.normSqφ / π) * ((1 + B)⁻¹ * max (log (1 / κ)) 0) := by
          rw [div_mul_eq_div_div, div_eq_mul_inv]; ring
      _ ≤ A_m * (1 * ellRaw κ) :=
          mul_le_mul (le_max_left _ _) (mul_le_mul hinv hlog_le (le_max_right _ _) zero_le_one)
            (mul_nonneg (inv_pos.2 h1B).le (le_max_right _ _)) hAm_pos.le
      _ = A_m * ellRaw κ := by ring
  rcases le_or_gt M₁ (S.mstar κ B) with hm_hi | hm_lo
  · -- Deep regime: `M₀ ≤ M₁ ≤ m_*`
    have hd := hdeep κ B (S.zOf κ B) (qOfL2 hS κ B : ℝ → ℝ) (pOfL2 hS κ B : ℝ → ℝ)
      hκ hB hcr ((le_max_left _ _).trans hm_hi)
    rw [hq_ip, hP_ip] at hd
    have hm_pos : 0 < S.mstar κ B := lt_of_lt_of_le hM₁_pos hm_hi
    have hz_hi : S.zOf κ B ≤ Cd' * (1 + B) * √(S.mstar κ B * vartheta κ B) :=
      hd.1.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h1B.le) (sqrt_nonneg _))
    have hq_hi : ‖qOfL2 hS κ B‖ ≤ √Cd' / √((1 + B) * S.mstar κ B) := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [div_pow, sq_sqrt hCd'_pos.le, sq_sqrt (by positivity)]
      exact hd.2.1.2.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    have hP_hi : ‖pOfL2 hS κ B‖ ≤ √Cd' / √((1 + B) * vartheta κ B) := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [div_pow, sq_sqrt hCd'_pos.le, sq_sqrt (by positivity)]
      exact hd.2.2.2.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    have hCd_le_Cz : Cd' * √Cd' ≤ C_z := by
      have h1 : 1 ≤ √A_m := by rw [← sqrt_one]; exact sqrt_le_sqrt (le_max_right _ _)
      have h2 : Cd' * √Cd' ≤ Cd' * √Cd' * √A_m := le_mul_of_one_le_right (by positivity) h1
      exact le_trans (by linarith) (le_max_left _ _)
    have hCdAm_le_Cz : Cd' * √Cd' * √A_m ≤ C_z := le_trans (by linarith) (le_max_left _ _)
    have h1 : S.zOf κ B * ‖qOfL2 hS κ B‖ ≤ C_z * √(1 + B) := by
      calc S.zOf κ B * ‖qOfL2 hS κ B‖
          ≤ (Cd' * (1 + B) * √(S.mstar κ B * vartheta κ B)) * (√Cd' / √((1 + B) * S.mstar κ B)) :=
            mul_le_mul hz_hi hq_hi (norm_nonneg _) (by positivity)
        _ = Cd' * √Cd' * √(1 + B) * √(vartheta κ B) := by
            rw [sqrt_mul hm_pos.le, sqrt_mul h1B.le]
            field_simp [(sqrt_pos.2 h1B).ne', (sqrt_pos.2 hm_pos).ne']
            rw [sq_sqrt h1B.le]
        _ ≤ Cd' * √Cd' * √(1 + B) * 1 :=
            mul_le_mul_of_nonneg_left (by rw [← sqrt_one]; exact sqrt_le_sqrt hvt_le1) (by positivity)
        _ ≤ C_z * √(1 + B) := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hCd_le_Cz (sqrt_nonneg _)
    have h2 : S.zOf κ B * ‖pOfL2 hS κ B‖ ≤ C_z * √((1 + B) * ellRaw κ) := by
      calc S.zOf κ B * ‖pOfL2 hS κ B‖
          ≤ (Cd' * (1 + B) * √(S.mstar κ B * vartheta κ B)) * (√Cd' / √((1 + B) * vartheta κ B)) :=
            mul_le_mul hz_hi hP_hi (norm_nonneg _) (by positivity)
        _ = Cd' * √Cd' * √(1 + B) * √(S.mstar κ B) := by
            rw [sqrt_mul hm_pos.le, sqrt_mul h1B.le]
            field_simp [(sqrt_pos.2 h1B).ne', (sqrt_pos.2 hvt_pos).ne']
            rw [sq_sqrt h1B.le]
        _ ≤ Cd' * √Cd' * √(1 + B) * √(A_m * ellRaw κ) :=
            mul_le_mul_of_nonneg_left (sqrt_le_sqrt hm_le_ell) (by positivity)
        _ = (Cd' * √Cd' * √A_m) * √((1 + B) * ellRaw κ) := by
            rw [sqrt_mul hAm_pos.le, sqrt_mul h1B.le]; ring
        _ ≤ C_z * √((1 + B) * ellRaw κ) := mul_le_mul_of_nonneg_right hCdAm_le_Cz (sqrt_nonneg _)
    have h3 : c_z * min 1 κ * √(min 1 |S.Delta κ B|) ≤ S.zOf κ B := by
      have hcz1 : c_z ≤ cd * √M₁ := min_le_left _ _
      have hsq1 : √(min 1 |S.Delta κ B|) ≤ 1 := (sqrt_le_sqrt hminΔ_le1).trans (by rw [sqrt_one])
      have hsq2 : √M₁ * min 1 κ ≤ √(S.mstar κ B * vartheta κ B) := by
        rw [sqrt_mul hm_pos.le]
        exact mul_le_mul (sqrt_le_sqrt hm_hi) (by rw [← sqrt_sq hminκ_pos.le]; exact sqrt_le_sqrt hvt_lo)
          hminκ_pos.le (sqrt_nonneg _)
      calc c_z * min 1 κ * √(min 1 |S.Delta κ B|)
          ≤ (cd * √M₁) * min 1 κ * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hcz1 hminκ_pos.le) hsq1 (sqrt_nonneg _) (by positivity)
        _ = cd * 1 * (√M₁ * min 1 κ) := by ring
        _ ≤ cd * (1 + B) * √(S.mstar κ B * vartheta κ B) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1B_ge hcd_pos.le) hsq2 (by positivity) (by positivity)
        _ ≤ S.zOf κ B := hd.1.1
    have h4 : S.zOf κ B ≤ C_z * (1 + B) * ellRaw κ := by
      have hsq_ell : √(S.mstar κ B * vartheta κ B) ≤ √A_m * ellRaw κ := by
        calc √(S.mstar κ B * vartheta κ B) ≤ √(A_m * ellRaw κ * 1) :=
              sqrt_le_sqrt (mul_le_mul hm_le_ell hvt_le1 hvt_pos.le (by positivity))
          _ = √A_m * √(ellRaw κ) := by rw [mul_one, sqrt_mul hAm_pos.le]
          _ ≤ √A_m * ellRaw κ := mul_le_mul_of_nonneg_left
              (calc √(ellRaw κ) ≤ √(ellRaw κ ^ 2) := sqrt_le_sqrt (by
                  rw [sq]; exact le_mul_of_one_le_right (ellRaw_pos κ).le hell_ge)
                _ = ellRaw κ := sqrt_sq (ellRaw_pos κ).le) (sqrt_nonneg _)
      have hCd_Am : Cd' * √A_m ≤ C_z := by
        have h1 : 1 ≤ √Cd' := (by rw [← sqrt_one]; exact sqrt_le_sqrt (le_max_right _ _))
        have h2 : Cd' ≤ Cd' * √Cd' := le_mul_of_one_le_right hCd'_pos.le h1
        exact (mul_le_mul_of_nonneg_right h2 (sqrt_nonneg _)).trans hCdAm_le_Cz
      calc S.zOf κ B ≤ Cd' * (1 + B) * (√A_m * ellRaw κ) :=
            hz_hi.trans (mul_le_mul_of_nonneg_left hsq_ell (by positivity))
        _ = (Cd' * √A_m) * (1 + B) * ellRaw κ := by ring
        _ ≤ C_z * (1 + B) * ellRaw κ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCd_Am h1B.le) (ellRaw_pos _).le
    have h5 : ‖qOfL2 hS κ B‖ ≤ C_z / √((1 + B) * min 1 |S.Delta κ B|) := by
      have h1 : √Cd' ≤ C_z := by
        have hge1 : 1 ≤ Cd' := le_max_right _ _
        calc √Cd' = 1 * √Cd' := (one_mul _).symm
          _ ≤ Cd' * √Cd' := mul_le_mul_of_nonneg_right hge1 (sqrt_nonneg _)
          _ ≤ C_z := hCd_le_Cz
      have hden : √((1 + B) * min 1 |S.Delta κ B|) ≤ √((1 + B) * S.mstar κ B) :=
        sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hminΔ_le1.trans ((le_max_right M₀ 1).trans hm_hi)) h1B.le)
      exact hq_hi.trans (div_le_div₀ hCz_pos.le h1 (sqrt_pos.2 (mul_pos h1B hminΔ_pos)) hden)
    have h6 : ‖pOfL2 hS κ B‖ ≤ C_z / (min 1 κ * √(1 + B)) := by
      have h1 : √Cd' ≤ C_z := by
        have hge1 : 1 ≤ Cd' := le_max_right _ _
        calc √Cd' = 1 * √Cd' := (one_mul _).symm
          _ ≤ Cd' * √Cd' := mul_le_mul_of_nonneg_right hge1 (sqrt_nonneg _)
          _ ≤ C_z := hCd_le_Cz
      have hden : min 1 κ * √(1 + B) ≤ √((1 + B) * vartheta κ B) := by
        rw [sqrt_mul h1B.le, mul_comm]
        exact mul_le_mul_of_nonneg_left (by rw [← sqrt_sq hminκ_pos.le]; exact sqrt_le_sqrt hvt_lo) (sqrt_nonneg _)
      exact hP_hi.trans (div_le_div₀ hCz_pos.le h1 (by positivity) hden)
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · -- Near-critical regime: `m_* < M₁`
    have hn := hnear κ B (S.zOf κ B) (qOfL2 hS κ B : ℝ → ℝ) (pOfL2 hS κ B : ℝ → ℝ) hκ hB hcr hm_lo.le
    rw [hq_ip, hP_ip] at hn
    have hΔ_le : |S.Delta κ B| ≤ C_Δ := by
      rw [abs_of_neg hΔ]
      have hlow : ∀ v : L2Eplus S.P.lo S.P.hi, -(max C 0 + M₁) * ‖v‖ ^ 2 ≤ ⟪v, opDCLM hS hκ hB v⟫ / (1 + B) := by
        intro v
        have h1 := (abs_le.1 ((opDCLM_blocks_hilbert hS hκ hB).1 v v)).1
        have huv : ⟪uVec hS, v⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
          have := abs_real_inner_le_norm (uVec hS) v; rw [uVec_norm, one_mul] at this
          have := pow_le_pow_left₀ (abs_nonneg _) this 2; rwa [sq_abs] at this
        have hms_nn : 0 ≤ S.mstar κ B := by
          unfold Shear.mstar; have := le_max_right (log (1 / κ)) 0; positivity
        rw [real_inner_comm (uVec hS) v] at h1
        have hterm : S.mstar κ B * ⟪uVec hS, v⟫ * ⟪uVec hS, v⟫ ≤ M₁ * ‖v‖ ^ 2 := by
          rw [mul_assoc, ← sq]; exact mul_le_mul hm_lo.le huv (sq_nonneg _) hM₁_pos.le
        have hC_le : C * ‖v‖ * ‖v‖ ≤ max C 0 * ‖v‖ ^ 2 := by
          rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
        linarith
      have hne : ({a | ∃ e, S.L2 e ∧ S.ip e e = 1 ∧ a = S.ip e (S.opD κ B e) / (1 + B)} : Set ℝ).Nonempty :=
        ⟨S.ip S.u (S.opD κ B S.u) / (1 + B), S.u, shear_u_L2 hS, shear_u_ip hS, rfl⟩
      have hge : -(max C 0 + M₁) ≤ S.Delta κ B := by
        unfold Shear.Delta
        refine le_csInf hne fun a ⟨w, hwL, hw1, ha⟩ => ?_
        set x : L2Eplus S.P.lo S.P.hi := (memLp_μEplus_iff.2 hwL).toLp w
        have hx_ae : (x : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] w := ae_μEplus_iff.1 (MemLp.coeFn_toLp _)
        have hx_n : ‖x‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq, L2Eplus_inner_eq_ip hS, ip_congr_ae_Eplus hS hx_ae hx_ae, hw1]
        have hx_D : ⟪x, opDCLM hS hκ hB x⟫ / (1 + B) = a := by
          rw [ha, opDCLM_inner hS hκ hB, ip_congr_ae_Eplus hS hx_ae (opDK_congr_ae_Eplus hS κ B hx_ae).1]
        have := hlow x; rw [hx_n, mul_one, hx_D] at this; exact this
      dsimp [C_Δ]; linarith
    have hz_hi : S.zOf κ B ≤ Cn' * (1 + B) * √|S.Delta κ B| :=
      hn.1.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h1B.le) (sqrt_nonneg _))
    have hq_hi : ‖qOfL2 hS κ B‖ ≤ √Cn' / √((1 + B) * |S.Delta κ B|) := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [div_pow, sq_sqrt hCn'_pos.le, sq_sqrt (by positivity)]
      exact hn.2.1.2.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    have hP_hi : ‖pOfL2 hS κ B‖ ≤ √Cn' / √(1 + B) := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [div_pow, sq_sqrt hCn'_pos.le, sq_sqrt h1B.le]
      exact hn.2.2.2.trans (div_le_div_of_nonneg_right (le_max_left _ _) h1B.le)
    have hCn_le_Cz : Cn' * √Cn' ≤ C_z := by
      have h1 : 1 ≤ √C_Δ := by rw [← sqrt_one]; exact sqrt_le_sqrt (by dsimp [C_Δ]; linarith [le_max_right C 0])
      have h2 : Cn' * √Cn' ≤ Cn' * √Cn' * √C_Δ := le_mul_of_one_le_right (by positivity) h1
      exact le_trans (by linarith) (le_max_right _ _)
    have hCnΔ_le_Cz : Cn' * √Cn' * √C_Δ ≤ C_z := le_trans (by linarith) (le_max_right _ _)
    have h1 : S.zOf κ B * ‖qOfL2 hS κ B‖ ≤ C_z * √(1 + B) := by
      calc S.zOf κ B * ‖qOfL2 hS κ B‖
          ≤ (Cn' * (1 + B) * √|S.Delta κ B|) * (√Cn' / √((1 + B) * |S.Delta κ B|)) :=
            mul_le_mul hz_hi hq_hi (norm_nonneg _) (by positivity)
        _ = Cn' * √Cn' * √(1 + B) := by
            rw [sqrt_mul h1B.le]
            field_simp [(sqrt_pos.2 h1B).ne', (sqrt_pos.2 hΔ_abs_pos).ne']
            rw [sq_sqrt h1B.le]
        _ ≤ C_z * √(1 + B) := mul_le_mul_of_nonneg_right hCn_le_Cz (sqrt_nonneg _)
    have h2 : S.zOf κ B * ‖pOfL2 hS κ B‖ ≤ C_z * √((1 + B) * ellRaw κ) := by
      calc S.zOf κ B * ‖pOfL2 hS κ B‖
          ≤ (Cn' * (1 + B) * √|S.Delta κ B|) * (√Cn' / √(1 + B)) :=
            mul_le_mul hz_hi hP_hi (norm_nonneg _) (by positivity)
        _ = Cn' * √Cn' * √|S.Delta κ B| * √(1 + B) := by
            field_simp [(sqrt_pos.2 h1B).ne']
            rw [sq_sqrt h1B.le]
        _ ≤ (Cn' * √Cn' * √C_Δ) * √(1 + B) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hΔ_le) (by positivity)) (sqrt_nonneg _)
        _ ≤ C_z * √((1 + B) * ellRaw κ) :=
            mul_le_mul hCnΔ_le_Cz (sqrt_le_sqrt (le_mul_of_one_le_right h1B.le hell_ge)) (sqrt_nonneg _) hCz_pos.le
    have h3 : c_z * min 1 κ * √(min 1 |S.Delta κ B|) ≤ S.zOf κ B := by
      have hcz2 : c_z ≤ cn := min_le_right _ _
      calc c_z * min 1 κ * √(min 1 |S.Delta κ B|)
          ≤ cn * 1 * √|S.Delta κ B| :=
            mul_le_mul (mul_le_mul hcz2 hminκ_le1 hminκ_pos.le hcn_pos.le)
              (sqrt_le_sqrt (min_le_right _ _)) (sqrt_nonneg _) (by positivity)
        _ ≤ cn * (1 + B) * √|S.Delta κ B| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1B_ge hcn_pos.le) (sqrt_nonneg _)
        _ ≤ S.zOf κ B := hn.1.1
    have h4 : S.zOf κ B ≤ C_z * (1 + B) * ellRaw κ := by
      have hCnΔ : Cn' * √C_Δ ≤ C_z := by
        have h1 : 1 ≤ √Cn' := (by rw [← sqrt_one]; exact sqrt_le_sqrt (le_max_right _ _))
        have h2 : Cn' ≤ Cn' * √Cn' := le_mul_of_one_le_right hCn'_pos.le h1
        exact (mul_le_mul_of_nonneg_right h2 (sqrt_nonneg _)).trans hCnΔ_le_Cz
      calc S.zOf κ B ≤ Cn' * (1 + B) * √C_Δ :=
            hz_hi.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hΔ_le) (by positivity))
        _ = (Cn' * √C_Δ) * (1 + B) * 1 := by ring
        _ ≤ C_z * (1 + B) * ellRaw κ :=
            mul_le_mul (mul_le_mul_of_nonneg_right hCnΔ h1B.le) hell_ge zero_le_one (by positivity)
    have h5 : ‖qOfL2 hS κ B‖ ≤ C_z / √((1 + B) * min 1 |S.Delta κ B|) := by
      have h1 : √Cn' ≤ C_z := by
        have hge1 : 1 ≤ Cn' := le_max_right _ _
        calc √Cn' = 1 * √Cn' := (one_mul _).symm
          _ ≤ Cn' * √Cn' := mul_le_mul_of_nonneg_right hge1 (sqrt_nonneg _)
          _ ≤ C_z := hCn_le_Cz
      have hden : √((1 + B) * min 1 |S.Delta κ B|) ≤ √((1 + B) * |S.Delta κ B|) :=
        sqrt_le_sqrt (mul_le_mul_of_nonneg_left (min_le_right _ _) h1B.le)
      exact hq_hi.trans (div_le_div₀ hCz_pos.le h1 (sqrt_pos.2 (mul_pos h1B hminΔ_pos)) hden)
    have h6 : ‖pOfL2 hS κ B‖ ≤ C_z / (min 1 κ * √(1 + B)) := by
      have h1 : √Cn' ≤ C_z := by
        have hge1 : 1 ≤ Cn' := le_max_right _ _
        calc √Cn' = 1 * √Cn' := (one_mul _).symm
          _ ≤ Cn' * √Cn' := mul_le_mul_of_nonneg_right hge1 (sqrt_nonneg _)
          _ ≤ C_z := hCn_le_Cz
      have hden : min 1 κ * √(1 + B) ≤ √(1 + B) := by nlinarith [sqrt_nonneg (1 + B)]
      exact hP_hi.trans (div_le_div₀ hCz_pos.le h1 (by positivity) hden)
    exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Named moving critical triple along a `SmoothMode` (prevents `whnf` unfolding). -/
def critZExt (S : Shear) {s_m s_p cr Cr : ℝ} (M : SmoothMode s_m s_p cr Cr) (t : ℝ) : ℝ :=
  S.zOf (M.κExt t) (M.BExt t)

def critQExt {S : Shear} {c C s_m s_p cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_m s_p cr Cr) (t : ℝ) : L2Eplus S.P.lo S.P.hi :=
  qOfL2 hS (M.κExt t) (M.BExt t)

def critPExt {S : Shear} {c C s_m s_p cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_m s_p cr Cr) (t : ℝ) : L2Eplus S.P.lo S.P.hi :=
  pOfL2 hS (M.κExt t) (M.BExt t)

def critSigma (S : Shear) {s_m s_p cr Cr : ℝ} (M : SmoothMode s_m s_p cr Cr) (t : ℝ) : ℝ :=
  M.κ t * S.zOf (M.κ t) (M.B t)

def critBe {S : Shear} {c C s_m s_p cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_m s_p cr Cr) (t : ℝ) : ℝ :=
  ⟪critQExt hS M t, opBe hS M t (critQExt hS M t)⟫

def critBo {S : Shear} {c C s_m s_p cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_m s_p cr Cr) (t : ℝ) : ℝ :=
  ⟪critPExt hS M t, opBo hS M t (critPExt hS M t)⟫

/-- Moving-basis differentiation and exact energy cancellation (`sqg.tex` §9.3, `(e:basisderiv)`,
`(e:tilde)`) at every `t ∈ Icc s_m s_p` where `S.Delta (M.κ t) (M.B t) < 0`. -/
theorem adiabatic_basis_derivs {S : Shear} {c C cr Cr : ℝ} (hS : GoodShear S c C) (hCr : 0 ≤ Cr) :
    ∃ C_1 C_K : ℝ, 0 ≤ C_1 ∧ 0 ≤ C_K ∧
      ∀ {s_m s_p : ℝ} (M : SmoothMode s_m s_p cr Cr) {t : ℝ}, t ∈ Icc s_m s_p →
        S.Delta (M.κ t) (M.B t) < 0 →
        ∃ (z' : ℝ) (q' P' : L2Eplus S.P.lo S.P.hi),
          HasDerivAt (critZExt S M) z' t ∧
          HasDerivAt (critQExt hS M) q' t ∧
          HasDerivAt (critPExt hS M) P' t ∧
          (2 * ⟪q', opDExt hS M t (critQExt hS M t)⟫ - critBe hS M t = 0) ∧
          (2 * ⟪P', opKExt hS M t (critPExt hS M t)⟫ - critBo hS M t = 0) ∧
          (opDExt hS M t q' - opBe hS M t (critQExt hS M t) =
            (-z') • critPExt hS M t - critZExt S M t • P') ∧
          (opKExt hS M t P' - opBo hS M t (critPExt hS M t) =
            z' • critQExt hS M t + critZExt S M t • q') ∧
          z' / critZExt S M t = (critBe hS M t - critBo hS M t) / 2 ∧
          0 ≤ critBe hS M t ∧ 0 ≤ critBo hS M t ∧ critBo hS M t ≤ C_K * M.η t ∧
          let qtilde := q' + (critBe hS M t / 2) • critQExt hS M t
          let Ptilde := P' - (critBo hS M t / 2) • critPExt hS M t
          ⟪qtilde, critPExt hS M t⟫ = 0 ∧
          ⟪Ptilde, critQExt hS M t⟫ = 0 ∧
          0 ≤ ⟪qtilde, opDExt hS M t qtilde⟫ ∧
          0 ≤ ⟪Ptilde, opKExt hS M t Ptilde⟫ ∧
          ⟪qtilde, opDExt hS M t qtilde⟫ + ⟪Ptilde, opKExt hS M t Ptilde⟫ ≤
            2 * C_1 * M.η t * (critBe hS M t + critBo hS M t) := by
  obtain ⟨c_c, C_c, hcc_pos, _, hcomp⟩ := crit_complement_bounds hS
  obtain ⟨C_D, C_K, hCD_nn, hCK_nn, hdec⟩ := opDK_decreasing_bounds hS hCr
  set C_1 : ℝ := max (C_D / c_c) C_K
  have hC1_nn : 0 ≤ C_1 := le_trans hCK_nn (le_max_right _ _)
  refine ⟨C_1, C_K, hC1_nn, hCK_nn, fun {s_m s_p} M {t} ht hΔ => ?_⟩
  have hκt := M.κ_pos t ht
  have hBt := M.B_nn ht
  have h1B : 0 < 1 + M.B t := by linarith
  have hc := hS.c_pos
  have hvt_pos : 0 < vartheta (M.κ t) (M.B t) := by
    unfold vartheta
    exact lt_min zero_lt_one (add_pos_of_nonneg_of_pos hBt (mul_pos (sq_pos_of_pos hκt) (ellRaw_pos _)))
  have hD_coerc : ∀ x : L2Eplus S.P.lo S.P.hi, ⟪uVec hS, x⟫ = 0 →
      (c * (1 + M.B t)) * ‖x‖ ^ 2 ≤ ⟪x, opDExt hS M t x⟫ := fun x hx => by
    rw [opDExt_eq hS M ht]
    have h1 := (opDCLM_blocks_hilbert hS hκt hBt).2 x hx
    rw [le_div_iff₀ h1B] at h1; linarith
  have hK_lo : ∀ x : L2Eplus S.P.lo S.P.hi,
      (c * vartheta (M.κ t) (M.B t) * (1 + M.B t)) * ‖x‖ ^ 2 ≤ ⟪x, opKExt hS M t x⟫ := fun x => by
    rw [opKExt_eq hS M ht]
    have h1 := (opKCLM_blocks_hilbert hS hκt hBt x).1
    rw [le_div_iff₀ h1B] at h1
    have hvt_le1 : vartheta (M.κ t) (M.B t) ≤ 1 := min_le_left _ _
    have hux : ⟪uVec hS, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
      have := abs_real_inner_le_norm (uVec hS) x; rw [uVec_norm, one_mul] at this
      have := pow_le_pow_left₀ (abs_nonneg _) this 2; rwa [sq_abs] at this
    have hq : vartheta (M.κ t) (M.B t) * ‖x‖ ^ 2 ≤
        vartheta (M.κ t) (M.B t) * ⟪uVec hS, x⟫ ^ 2 + (‖x‖ ^ 2 - ⟪uVec hS, x⟫ ^ 2) := by
      nlinarith
    have hmul : c * (vartheta (M.κ t) (M.B t) * ‖x‖ ^ 2) * (1 + M.B t) ≤
        c * (vartheta (M.κ t) (M.B t) * ⟪uVec hS, x⟫ ^ 2 + (‖x‖ ^ 2 - ⟪uVec hS, x⟫ ^ 2)) * (1 + M.B t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hc.le) h1B.le
    linarith
  have hK_hi : ∀ x : L2Eplus S.P.lo S.P.hi,
      ⟪x, opKExt hS M t x⟫ ≤ (max C 1 * (1 + M.B t)) * ‖x‖ ^ 2 := fun x => by
    rw [opKExt_eq hS M ht]
    have h1 := (opKCLM_blocks_hilbert hS hκt hBt x).2
    rw [div_le_iff₀ h1B] at h1
    have hvt_le1 : vartheta (M.κ t) (M.B t) ≤ 1 := min_le_left _ _
    have hux : ⟪uVec hS, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
      have := abs_real_inner_le_norm (uVec hS) x; rw [uVec_norm, one_mul] at this
      have := pow_le_pow_left₀ (abs_nonneg _) this 2; rwa [sq_abs] at this
    have hq_nn : 0 ≤ vartheta (M.κ t) (M.B t) * ⟪uVec hS, x⟫ ^ 2 + (‖x‖ ^ 2 - ⟪uVec hS, x⟫ ^ 2) := by
      linarith [mul_nonneg hvt_pos.le (sq_nonneg ⟪uVec hS, x⟫)]
    have hq_le : vartheta (M.κ t) (M.B t) * ⟪uVec hS, x⟫ ^ 2 + (‖x‖ ^ 2 - ⟪uVec hS, x⟫ ^ 2) ≤ ‖x‖ ^ 2 := by
      nlinarith [sq_nonneg ⟪uVec hS, x⟫]
    have hC_le : C ≤ max C 1 := le_max_left _ _
    have hC_nn : 0 ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
    have h2 : C * (vartheta (M.κ t) (M.B t) * ⟪uVec hS, x⟫ ^ 2 + (‖x‖ ^ 2 - ⟪uVec hS, x⟫ ^ 2)) ≤ max C 1 * ‖x‖ ^ 2 :=
      mul_le_mul hC_le hq_le hq_nn hC_nn
    nlinarith
  have hcrit_ev : ∀ᶠ τ in 𝓝 t,
      0 < critZExt S M τ ∧
      opDExt hS M τ (critQExt hS M τ) = -(critZExt S M τ) • critPExt hS M τ ∧
      opKExt hS M τ (critPExt hS M τ) = critZExt S M τ • critQExt hS M τ ∧
      ⟪critQExt hS M τ, opDExt hS M τ (critQExt hS M τ)⟫ = -1 ∧
      0 < ⟪uVec hS, critQExt hS M τ⟫ := by
    have hΔ_ev : ∀ᶠ τ in 𝓝 t, S.Delta (M.κExt τ) (M.BExt τ) < 0 := by
      have h0 : S.Delta (M.κExt t) (M.BExt t) < 0 := by rw [M.κExt_eq ht, M.BExt_eq ht]; exact hΔ
      exact (continuousAt_deltaExt hS M ht).eventually (Iio_mem_nhds h0)
    filter_upwards [M.κExt_pos_eventually ht, M.BExt_pos_eventually ht, hΔ_ev] with τ hκτ hBτ hΔτ
    have htr := crit_triple_props hS hκτ hBτ.le hΔτ
    have hDτ : opDExt hS M τ = opDCLM hS hκτ hBτ.le := by
      unfold opDExt; simp only [hκτ, hBτ.le, and_self, ↓reduceDIte]
    have hKτ : opKExt hS M τ = opKCLM hS hκτ hBτ.le := by
      unfold opKExt; simp only [hκτ, hBτ.le, and_self, ↓reduceDIte]
    dsimp only [critZExt, critQExt, critPExt]
    rw [hDτ, hKτ]
    exact ⟨htr.1, htr.2.2.1, htr.2.2.2.1, htr.2.2.2.2.1, htr.2.2.2.2.2.2.2⟩
  obtain ⟨z', q', P', hdz, hdq, hdP, hq_d, hP_d, hDq_d, hKP_d, _⟩ :=
    critical_pair_hasDerivAt (uVec_norm hS) (mul_pos hc h1B) (by positivity)
      (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) h1B)
      (opDExt_symm_eventually hS M ht) (opKExt_symm_eventually hS M ht)
      hD_coerc hK_lo hK_hi (hasDerivAt_opDExt hS M ht) (hasDerivAt_opKExt hS M ht) hcrit_ev
  have htr_t := crit_triple_props hS hκt hBt hΔ
  have hz_pos : 0 < critZExt S M t := by dsimp [critZExt]; rw [M.κExt_eq ht, M.BExt_eq ht]; exact htr_t.1
  have hq_eq_t : critQExt hS M t = qOfL2 hS (M.κ t) (M.B t) := by
    dsimp [critQExt]; rw [M.κExt_eq ht, M.BExt_eq ht]
  have hP_eq_t : critPExt hS M t = pOfL2 hS (M.κ t) (M.B t) := by
    dsimp [critPExt]; rw [M.κExt_eq ht, M.BExt_eq ht]
  have hDq_t : opDExt hS M t (critQExt hS M t) = (-critZExt S M t) • critPExt hS M t := by
    rw [opDExt_eq hS M ht, hq_eq_t, hP_eq_t]; dsimp [critZExt]; rw [M.κExt_eq ht, M.BExt_eq ht]; exact htr_t.2.2.1
  have hKP_t : opKExt hS M t (critPExt hS M t) = critZExt S M t • critQExt hS M t := by
    rw [opKExt_eq hS M ht, hq_eq_t, hP_eq_t]; dsimp [critZExt]; rw [M.κExt_eq ht, M.BExt_eq ht]; exact htr_t.2.2.2.1
  have hqDq_t : ⟪critQExt hS M t, opDExt hS M t (critQExt hS M t)⟫ = -1 := by
    rw [opDExt_eq hS M ht, hq_eq_t]; exact htr_t.2.2.2.2.1
  have hPKP_t : ⟪critPExt hS M t, opKExt hS M t (critPExt hS M t)⟫ = 1 := by
    rw [opKExt_eq hS M ht, hP_eq_t]; exact htr_t.2.2.2.2.2.1
  -- Rewrite the 4 differentiated identities using `D' = -opBe` and `K' = -opBo`
  have hq_d' : 2 * ⟪q', opDExt hS M t (critQExt hS M t)⟫ - critBe hS M t = 0 := by
    have h1 : ⟪critQExt hS M t, (-(opBe hS M t)) (critQExt hS M t)⟫ = -(critBe hS M t) := by
      change ⟪critQExt hS M t, -(opBe hS M t (critQExt hS M t))⟫ = _
      rw [inner_neg_right]; rfl
    rw [h1] at hq_d; linarith
  have hP_d' : 2 * ⟪P', opKExt hS M t (critPExt hS M t)⟫ - critBo hS M t = 0 := by
    have h1 : ⟪critPExt hS M t, (-(opBo hS M t)) (critPExt hS M t)⟫ = -(critBo hS M t) := by
      change ⟪critPExt hS M t, -(opBo hS M t (critPExt hS M t))⟫ = _
      rw [inner_neg_right]; rfl
    rw [h1] at hP_d; linarith
  have hDq_d' : opDExt hS M t q' - opBe hS M t (critQExt hS M t) =
      (-z') • critPExt hS M t - critZExt S M t • P' := by
    simpa [sub_eq_add_neg] using hDq_d
  have hKP_d' : opKExt hS M t P' - opBo hS M t (critPExt hS M t) =
      z' • critQExt hS M t + critZExt S M t • q' := by
    simpa [sub_eq_add_neg] using hKP_d
  have hDs : ∀ x y, ⟪opDExt hS M t x, y⟫ = ⟪x, opDExt hS M t y⟫ := fun x y => by
    rw [opDExt_eq hS M ht]; exact opDCLM_isSymmetric hS hκt hBt x y
  have hBes : ∀ x y, ⟪opBe hS M t x, y⟫ = ⟪x, opBe hS M t y⟫ := fun x y => by
    change ⟪M.dB t • opMultY hS x + M.η t • opGevDerivK hS (M.κ t) x, y⟫ =
      ⟪x, M.dB t • opMultY hS y + M.η t • opGevDerivK hS (M.κ t) y⟫
    rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      conj_trivial, conj_trivial]
    have h1 : ⟪opMultY hS x, y⟫ = ⟪x, opMultY hS y⟫ := opMultY_isSymmetric hS x y
    have h2 : ⟪opGevDerivK hS (M.κ t) x, y⟫ = ⟪x, opGevDerivK hS (M.κ t) y⟫ :=
      opGevDerivK_isSymmetric hS (M.κ t) x y
    rw [h1, h2]
  have hBos : ∀ x y, ⟪opBo hS M t x, y⟫ = ⟪x, opBo hS M t y⟫ := fun x y => by
    change ⟪M.dB t • opMultY hS x + M.η t • opGodDerivK hS (M.κ t) x, y⟫ =
      ⟪x, M.dB t • opMultY hS y + M.η t • opGodDerivK hS (M.κ t) y⟫
    rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      conj_trivial, conj_trivial]
    have h1 : ⟪opMultY hS x, y⟫ = ⟪x, opMultY hS y⟫ := opMultY_isSymmetric hS x y
    have h2 : ⟪opGodDerivK hS (M.κ t) x, y⟫ = ⟪x, opGodDerivK hS (M.κ t) y⟫ :=
      opGodDerivK_isSymmetric hS (M.κ t) x y
    rw [h1, h2]
  have hBe_pos : ∀ x, 0 ≤ ⟪x, opBe hS M t x⟫ := fun x =>
    (hdec hκt hBt (M.η_pos t ht).le (M.dB_nn ht) (M.dB_hi t ht) x).1.1
  have hBo_pos : ∀ x, 0 ≤ ⟪x, opBo hS M t x⟫ := fun x =>
    (hdec hκt hBt (M.η_pos t ht).le (M.dB_nn ht) (M.dB_hi t ht) x).2.1
  have hbo_le : critBo hS M t ≤ C_K * M.η t := by
    have h1 := (hdec hκt hBt (M.η_pos t ht).le (M.dB_nn ht) (M.dB_hi t ht) (critPExt hS M t)).2.2
    have h2 : ⟪critPExt hS M t, opKCLM hS hκt hBt (critPExt hS M t)⟫ = 1 := by
      rw [← opKExt_eq hS M ht]; exact hPKP_t
    rw [h2, mul_one] at h1
    exact h1
  have hdecomp := basis_deriv_decomp (opDExt hS M t) (opKExt hS M t) (opBe hS M t) (opBo hS M t)
    (critQExt hS M t) (critPExt hS M t) q' P' hz_pos hDs hDq_t hKP_t hqDq_t hq_d' hP_d' hDq_d'
  set qtilde := q' + (critBe hS M t / 2) • critQExt hS M t
  set Ptilde := P' - (critBo hS M t / 2) • critPExt hS M t
  have hqtP : ⟪qtilde, critPExt hS M t⟫ = 0 := hdecomp.2.1
  have hPtq : ⟪Ptilde, critQExt hS M t⟫ = 0 := hdecomp.2.2.1
  have hcomp_t := hcomp hκt hBt hΔ
  have hqt_D_lo : c_c * (1 + M.B t) * ‖qtilde‖ ^ 2 ≤ ⟪qtilde, opDExt hS M t qtilde⟫ := by
    rw [opDExt_eq hS M ht]; exact (hcomp_t.1 qtilde (by rwa [← hP_eq_t])).1
  have hPt_K_lo : c_c * (1 + M.B t) * ‖Ptilde‖ ^ 2 ≤ ⟪Ptilde, opKExt hS M t Ptilde⟫ := by
    rw [opKExt_eq hS M ht]; exact (hcomp_t.2 Ptilde (by rwa [← hq_eq_t])).1
  have hqt_D_nn : 0 ≤ ⟪qtilde, opDExt hS M t qtilde⟫ := le_trans (by positivity) hqt_D_lo
  have hPt_K_nn : 0 ≤ ⟪Ptilde, opKExt hS M t Ptilde⟫ := le_trans (by positivity) hPt_K_lo
  have hBe_dom : ⟪qtilde, opBe hS M t qtilde⟫ ≤ C_1 * M.η t * ⟪qtilde, opDExt hS M t qtilde⟫ := by
    have h1 := (hdec hκt hBt (M.η_pos t ht).le (M.dB_nn ht) (M.dB_hi t ht) qtilde).1.2
    have h2 : C_D / c_c ≤ C_1 := le_max_left _ _
    have h3 : C_D * M.η t * (1 + M.B t) * ‖qtilde‖ ^ 2 =
        (C_D / c_c) * M.η t * (c_c * (1 + M.B t) * ‖qtilde‖ ^ 2) := by field_simp [hcc_pos.ne']
    have h4 : ⟪qtilde, opBe hS M t qtilde⟫ ≤ C_D * M.η t * (1 + M.B t) * ‖qtilde‖ ^ 2 := h1
    calc ⟪qtilde, opBe hS M t qtilde⟫
        ≤ (C_D / c_c) * M.η t * (c_c * (1 + M.B t) * ‖qtilde‖ ^ 2) := by linarith
      _ ≤ C_1 * M.η t * ⟪qtilde, opDExt hS M t qtilde⟫ :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2 (M.η_pos t ht).le) hqt_D_lo
            (by positivity) (mul_nonneg hC1_nn (M.η_pos t ht).le)
  have hBo_dom : ⟪Ptilde, opBo hS M t Ptilde⟫ ≤ C_1 * M.η t * ⟪Ptilde, opKExt hS M t Ptilde⟫ := by
    have h1 : ⟪Ptilde, opBo hS M t Ptilde⟫ ≤ C_K * M.η t * ⟪Ptilde, opKExt hS M t Ptilde⟫ := by
      rw [opKExt_eq hS M ht]
      exact (hdec hκt hBt (M.η_pos t ht).le (M.dB_nn ht) (M.dB_hi t ht) Ptilde).2.2
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (M.η_pos t ht).le) hPt_K_nn)
  have hcancel := basis_deriv_energy_cancel (opDExt hS M t) (opKExt hS M t) (opBe hS M t) (opBo hS M t)
    (critQExt hS M t) (critPExt hS M t) q' P' hz_pos hDs hBes hBos hBe_pos hBo_pos
    hDq_t hKP_t hqDq_t hq_d' hP_d' hDq_d' hKP_d' hC1_nn (M.η_pos t ht).le
    hqt_D_nn hPt_K_nn hBe_dom hBo_dom
  exact ⟨z', q', P', hdz, hdq, hdP, hq_d', hP_d', hDq_d', hKP_d', hdecomp.2.2.2,
    hBe_pos _, hBo_pos _, hbo_le, hqtP, hPtq, hqt_D_nn, hPt_K_nn, hcancel.2⟩

/-! ### Part 2a: Adiabatic coordinates, Minkowski bound, and exact energy derivatives (`sqg.tex` §9.3) -/

/-- Cauchy–Schwarz for a symmetric operator positive semidefinite on the 2-plane `span{x, y}`. -/
lemma symm_pos_cauchy_schwarz_subspace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (hT_sym : ∀ a b, ⟪T a, b⟫ = ⟪a, T b⟫) {x y : H}
    (hpos : ∀ t : ℝ, 0 ≤ ⟪x + t • y, T (x + t • y)⟫) (hy_pos : 0 ≤ ⟪y, T y⟫) :
    ⟪x, T y⟫ ^ 2 ≤ ⟪x, T x⟫ * ⟪y, T y⟫ := by
  have hquad : ∀ t : ℝ, 0 ≤ ⟪x, T x⟫ + 2 * t * ⟪x, T y⟫ + t ^ 2 * ⟪y, T y⟫ := fun t => by
    have h := hpos t
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, conj_trivial] at h
    have hsym : ⟪y, T x⟫ = ⟪x, T y⟫ := by rw [← hT_sym, real_inner_comm]
    rw [hsym] at h; linarith
  by_cases hy0 : ⟪y, T y⟫ = 0
  · have hlin : ∀ t : ℝ, 0 ≤ ⟪x, T x⟫ + 2 * t * ⟪x, T y⟫ := fun t => by
      have := hquad t; rw [hy0, mul_zero, add_zero] at this; exact this
    have h0 : ⟪x, T y⟫ = 0 := by
      by_contra hne
      have hbad := hlin (-(⟪x, T x⟫ + 1) / (2 * ⟪x, T y⟫))
      have hsimp : 2 * (-(⟪x, T x⟫ + 1) / (2 * ⟪x, T y⟫)) * ⟪x, T y⟫ = -(⟪x, T x⟫ + 1) := by
        field_simp [hne]
      linarith
    rw [h0, hy0]; norm_num
  · have hy_gt : 0 < ⟪y, T y⟫ := lt_of_le_of_ne hy_pos (Ne.symm hy0)
    have hdisc := hquad (-(⟪x, T y⟫ / ⟪y, T y⟫))
    have hmul := mul_nonneg hdisc hy_gt.le
    have hid : (⟪x, T x⟫ + 2 * -(⟪x, T y⟫ / ⟪y, T y⟫) * ⟪x, T y⟫ +
        (-(⟪x, T y⟫ / ⟪y, T y⟫)) ^ 2 * ⟪y, T y⟫) * ⟪y, T y⟫ =
        ⟪x, T x⟫ * ⟪y, T y⟫ - ⟪x, T y⟫ ^ 2 := by
      field_simp [hy_gt.ne']; ring
    linarith

/-- Adiabatic coordinates `(x₁, x₂, u₊, u₋, e_c, f_c, E_c, E_Y)` along a `SmoothMode`. -/
def adiabX1 {S : Shear} {c C s_m s_p cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_m s_p cr Cr) (t : ℝ)
    (v : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) : ℝ :=
  critZExt S M t * ⟪critPExt hS M t, v.1⟫

def adiabX2 {S : Shear} {c C s_m s_p cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_m s_p cr Cr) (t : ℝ)
    (v : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) : ℝ :=
  critZExt S M t * ⟪critQExt hS M t, v.2⟫

def adiabUp {S : Shear} {c C s_m s_p cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_m s_p cr Cr) (t : ℝ)
    (v : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) : ℝ :=
  (adiabX1 hS M t v + adiabX2 hS M t v) / 2

def adiabUm {S : Shear} {c C s_m s_p cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_m s_p cr Cr) (t : ℝ)
    (v : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) : ℝ :=
  (adiabX1 hS M t v - adiabX2 hS M t v) / 2

def adiabEcVec {S : Shear} {c C s_m s_p cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_m s_p cr Cr) (t : ℝ)
    (v : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) : L2Eplus S.P.lo S.P.hi :=
  v.1 - adiabX1 hS M t v • critQExt hS M t

def adiabFcVec {S : Shear} {c C s_m s_p cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_m s_p cr Cr) (t : ℝ)
    (v : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) : L2Eplus S.P.lo S.P.hi :=
  v.2 - adiabX2 hS M t v • critPExt hS M t

def adiabEc {S : Shear} {c C s_m s_p cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_m s_p cr Cr) (t : ℝ)
    (v : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) : ℝ :=
  ⟪adiabEcVec hS M t v, opDExt hS M t (adiabEcVec hS M t v)⟫ +
  ⟪adiabFcVec hS M t v, opKExt hS M t (adiabFcVec hS M t v)⟫

def adiabEY {S : Shear} {c C s_m s_p cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_m s_p cr Cr) (t : ℝ)
    (v : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) : ℝ :=
  adiabUm hS M t v ^ 2 + adiabEc hS M t v

/-- Algebraic properties of the adiabatic coordinates at any `t ∈ Icc s_m s_p` with `Δ < 0`:
orthogonality, quadratic identity `E_c = ⟪e, D e⟫ + ⟪f, K f⟫ + x₁² - x₂²`, nonnegativity,
and Minkowski triangle inequality `√E_Y(v + w) ≤ √E_Y(v) + √E_Y(w)`. -/
lemma adiab_coord_props {S : Shear} {c C s_m s_p cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_m s_p cr Cr) {t : ℝ} (ht : t ∈ Icc s_m s_p)
    (hΔ : S.Delta (M.κ t) (M.B t) < 0) :
    (∀ v, ⟪adiabEcVec hS M t v, critPExt hS M t⟫ = 0 ∧
      ⟪adiabFcVec hS M t v, critQExt hS M t⟫ = 0) ∧
    (∀ v, adiabEc hS M t v =
      ⟪v.1, opDExt hS M t v.1⟫ + ⟪v.2, opKExt hS M t v.2⟫ +
      adiabX1 hS M t v ^ 2 - adiabX2 hS M t v ^ 2) ∧
    (∀ v, 0 ≤ adiabEc hS M t v ∧ 0 ≤ adiabEY hS M t v) ∧
    (∀ v w, √(adiabEY hS M t (v + w)) ≤ √(adiabEY hS M t v) + √(adiabEY hS M t w)) ∧
    (∀ (a : ℝ) v, adiabEY hS M t (a • v) = a ^ 2 * adiabEY hS M t v) := by
  have hκt := M.κ_pos t ht
  have hBt := M.B_nn ht
  have h1B : 0 < 1 + M.B t := by linarith
  have htr := crit_triple_props hS hκt hBt hΔ
  obtain ⟨c_c, _, hcc_pos, _, hcomp⟩ := crit_complement_bounds hS
  have hcomp_t := hcomp hκt hBt hΔ
  have hz_eq : critZExt S M t = S.zOf (M.κ t) (M.B t) := by dsimp [critZExt]; rw [M.κExt_eq ht, M.BExt_eq ht]
  have hq_eq : critQExt hS M t = qOfL2 hS (M.κ t) (M.B t) := by dsimp [critQExt]; rw [M.κExt_eq ht, M.BExt_eq ht]
  have hP_eq : critPExt hS M t = pOfL2 hS (M.κ t) (M.B t) := by dsimp [critPExt]; rw [M.κExt_eq ht, M.BExt_eq ht]
  have hz_pos : 0 < critZExt S M t := by rw [hz_eq]; exact htr.1
  have hqP : ⟪critQExt hS M t, critPExt hS M t⟫ = (critZExt S M t)⁻¹ := by
    rw [hq_eq, hP_eq, hz_eq]; exact htr.2.2.2.2.2.2.1
  have hDq : opDExt hS M t (critQExt hS M t) = (-critZExt S M t) • critPExt hS M t := by
    rw [opDExt_eq hS M ht, hq_eq, hP_eq, hz_eq]; exact htr.2.2.1
  have hKP : opKExt hS M t (critPExt hS M t) = critZExt S M t • critQExt hS M t := by
    rw [opKExt_eq hS M ht, hq_eq, hP_eq, hz_eq]; exact htr.2.2.2.1
  have hqDq : ⟪critQExt hS M t, opDExt hS M t (critQExt hS M t)⟫ = -1 := by
    rw [opDExt_eq hS M ht, hq_eq]; exact htr.2.2.2.2.1
  have hPKP : ⟪critPExt hS M t, opKExt hS M t (critPExt hS M t)⟫ = 1 := by
    rw [opKExt_eq hS M ht, hP_eq]; exact htr.2.2.2.2.2.1
  have hDs : ∀ a b, ⟪opDExt hS M t a, b⟫ = ⟪a, opDExt hS M t b⟫ := fun a b => by
    rw [opDExt_eq hS M ht]; exact opDCLM_isSymmetric hS hκt hBt a b
  have hKs : ∀ a b, ⟪opKExt hS M t a, b⟫ = ⟪a, opKExt hS M t b⟫ := fun a b => by
    rw [opKExt_eq hS M ht]; exact opKCLM_isSymmetric hS hκt hBt a b
  have horth : ∀ v, ⟪adiabEcVec hS M t v, critPExt hS M t⟫ = 0 ∧
      ⟪adiabFcVec hS M t v, critQExt hS M t⟫ = 0 := fun v => by
    constructor
    · unfold adiabEcVec adiabX1
      rw [inner_sub_left, inner_smul_left, conj_trivial, hqP, real_inner_comm (critPExt hS M t) v.1]
      field_simp [hz_pos.ne']; ring
    · unfold adiabFcVec adiabX2
      rw [inner_sub_left, inner_smul_left, conj_trivial, real_inner_comm (critQExt hS M t) (critPExt hS M t),
        hqP, real_inner_comm (critQExt hS M t) v.2]
      field_simp [hz_pos.ne']; ring
  have hquad : ∀ v, adiabEc hS M t v =
      ⟪v.1, opDExt hS M t v.1⟫ + ⟪v.2, opKExt hS M t v.2⟫ +
      adiabX1 hS M t v ^ 2 - adiabX2 hS M t v ^ 2 := fun v => by
    unfold adiabEc adiabEcVec adiabFcVec
    rw [map_sub, map_sub, map_smul, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
    simp only [conj_trivial, hqDq, hPKP]
    have h1 : ⟪v.1, opDExt hS M t (critQExt hS M t)⟫ = -(adiabX1 hS M t v) := by
      rw [hDq, inner_smul_right, real_inner_comm (critPExt hS M t) v.1]; unfold adiabX1; ring
    have h2 : ⟪critQExt hS M t, opDExt hS M t v.1⟫ = -(adiabX1 hS M t v) := by
      rw [← hDs, real_inner_comm, h1]
    have h3 : ⟪v.2, opKExt hS M t (critPExt hS M t)⟫ = adiabX2 hS M t v := by
      rw [hKP, inner_smul_right, real_inner_comm (critQExt hS M t) v.2]; rfl
    have h4 : ⟪critPExt hS M t, opKExt hS M t v.2⟫ = adiabX2 hS M t v := by
      rw [← hKs, real_inner_comm, h3]
    rw [h1, h2, h3, h4]; ring
  have hD_nn : ∀ e, ⟪e, critPExt hS M t⟫ = 0 → 0 ≤ ⟪e, opDExt hS M t e⟫ := fun e he => by
    rw [opDExt_eq hS M ht]
    exact le_trans (by positivity) (hcomp_t.1 e (by rwa [← hP_eq])).1
  have hK_nn : ∀ f, ⟪f, critQExt hS M t⟫ = 0 → 0 ≤ ⟪f, opKExt hS M t f⟫ := fun f hf => by
    rw [opKExt_eq hS M ht]
    exact le_trans (by positivity) (hcomp_t.2 f (by rwa [← hq_eq])).1
  have hnn : ∀ v, 0 ≤ adiabEc hS M t v ∧ 0 ≤ adiabEY hS M t v := fun v => by
    have hEc : 0 ≤ adiabEc hS M t v := add_nonneg (hD_nn _ (horth v).1) (hK_nn _ (horth v).2)
    exact ⟨hEc, add_nonneg (sq_nonneg _) hEc⟩
  have hmink : ∀ v w, √(adiabEY hS M t (v + w)) ≤ √(adiabEY hS M t v) + √(adiabEY hS M t w) := fun v w => by
    have hlin_x1 : adiabX1 hS M t (v + w) = adiabX1 hS M t v + adiabX1 hS M t w := by
      unfold adiabX1; change critZExt S M t * ⟪critPExt hS M t, v.1 + w.1⟫ = _; rw [inner_add_right]; ring
    have hlin_x2 : adiabX2 hS M t (v + w) = adiabX2 hS M t v + adiabX2 hS M t w := by
      unfold adiabX2; change critZExt S M t * ⟪critQExt hS M t, v.2 + w.2⟫ = _; rw [inner_add_right]; ring
    have hlin_um : adiabUm hS M t (v + w) = adiabUm hS M t v + adiabUm hS M t w := by
      unfold adiabUm; rw [hlin_x1, hlin_x2]; ring
    have hlin_ec : adiabEcVec hS M t (v + w) = adiabEcVec hS M t v + adiabEcVec hS M t w := by
      unfold adiabEcVec; change (v.1 + w.1) - adiabX1 hS M t (v + w) • critQExt hS M t = _
      rw [hlin_x1, add_smul]; abel
    have hlin_fc : adiabFcVec hS M t (v + w) = adiabFcVec hS M t v + adiabFcVec hS M t w := by
      unfold adiabFcVec; change (v.2 + w.2) - adiabX2 hS M t (v + w) • critPExt hS M t = _
      rw [hlin_x2, add_smul]; abel
    have hcs_D : ⟪adiabEcVec hS M t v, opDExt hS M t (adiabEcVec hS M t w)⟫ ^ 2 ≤
        ⟪adiabEcVec hS M t v, opDExt hS M t (adiabEcVec hS M t v)⟫ *
        ⟪adiabEcVec hS M t w, opDExt hS M t (adiabEcVec hS M t w)⟫ := by
      refine symm_pos_cauchy_schwarz_subspace (opDExt hS M t) hDs (fun s => hD_nn _ ?_) (hD_nn _ (horth w).1)
      rw [inner_add_left, inner_smul_left, conj_trivial, (horth v).1, (horth w).1]; ring
    have hcs_K : ⟪adiabFcVec hS M t v, opKExt hS M t (adiabFcVec hS M t w)⟫ ^ 2 ≤
        ⟪adiabFcVec hS M t v, opKExt hS M t (adiabFcVec hS M t v)⟫ *
        ⟪adiabFcVec hS M t w, opKExt hS M t (adiabFcVec hS M t w)⟫ := by
      refine symm_pos_cauchy_schwarz_subspace (opKExt hS M t) hKs (fun s => hK_nn _ ?_) (hK_nn _ (horth w).2)
      rw [inner_add_left, inner_smul_left, conj_trivial, (horth v).2, (horth w).2]; ring
    set a₁ := adiabUm hS M t v
    set b₁ := adiabUm hS M t w
    set d_v := ⟪adiabEcVec hS M t v, opDExt hS M t (adiabEcVec hS M t v)⟫
    set d_w := ⟪adiabEcVec hS M t w, opDExt hS M t (adiabEcVec hS M t w)⟫
    set k_v := ⟪adiabFcVec hS M t v, opKExt hS M t (adiabFcVec hS M t v)⟫
    set k_w := ⟪adiabFcVec hS M t w, opKExt hS M t (adiabFcVec hS M t w)⟫
    have hd_v : 0 ≤ d_v := hD_nn _ (horth v).1
    have hd_w : 0 ≤ d_w := hD_nn _ (horth w).1
    have hk_v : 0 ≤ k_v := hK_nn _ (horth v).2
    have hk_w : 0 ≤ k_w := hK_nn _ (horth w).2
    have hcs_D' : ⟪adiabEcVec hS M t v, opDExt hS M t (adiabEcVec hS M t w)⟫ ≤ √d_v * √d_w :=
      le_of_sq_le_sq (hcs_D.trans (by rw [mul_pow, sq_sqrt hd_v, sq_sqrt hd_w])) (by positivity)
    have hcs_K' : ⟪adiabFcVec hS M t v, opKExt hS M t (adiabFcVec hS M t w)⟫ ≤ √k_v * √k_w :=
      le_of_sq_le_sq (hcs_K.trans (by rw [mul_pow, sq_sqrt hk_v, sq_sqrt hk_w])) (by positivity)
    have hcs3 : a₁ * b₁ + √d_v * √d_w + √k_v * √k_w ≤ √(adiabEY hS M t v) * √(adiabEY hS M t w) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, sq_sqrt (hnn v).2, sq_sqrt (hnn w).2]
      have h1 : adiabEY hS M t v = a₁ ^ 2 + d_v + k_v := by unfold adiabEY adiabEc; ring
      have h2 : adiabEY hS M t w = b₁ ^ 2 + d_w + k_w := by unfold adiabEY adiabEc; ring
      rw [h1, h2]
      have hsq1 : 0 ≤ (a₁ * √d_w - b₁ * √d_v) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (a₁ * √k_w - b₁ * √k_v) ^ 2 := sq_nonneg _
      have hsq3 : 0 ≤ (√d_v * √k_w - √k_v * √d_w) ^ 2 := sq_nonneg _
      have hsdv : √d_v ^ 2 = d_v := sq_sqrt hd_v
      have hsdw : √d_w ^ 2 = d_w := sq_sqrt hd_w
      have hskv : √k_v ^ 2 = k_v := sq_sqrt hk_v
      have hskw : √k_w ^ 2 = k_w := sq_sqrt hk_w
      nlinarith
    refine (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).1 ?_
    rw [sq_sqrt (hnn (v + w)).2, add_sq, sq_sqrt (hnn v).2, sq_sqrt (hnn w).2]
    have hexp : adiabEY hS M t (v + w) = adiabEY hS M t v + adiabEY hS M t w +
        2 * (a₁ * b₁ + ⟪adiabEcVec hS M t v, opDExt hS M t (adiabEcVec hS M t w)⟫ +
          ⟪adiabFcVec hS M t v, opKExt hS M t (adiabFcVec hS M t w)⟫) := by
      unfold adiabEY adiabEc
      rw [hlin_um, hlin_ec, hlin_fc, map_add, map_add, inner_add_left, inner_add_right, inner_add_right,
        inner_add_left, inner_add_right, inner_add_right]
      have hsymD : ⟪adiabEcVec hS M t w, opDExt hS M t (adiabEcVec hS M t v)⟫ =
          ⟪adiabEcVec hS M t v, opDExt hS M t (adiabEcVec hS M t w)⟫ := by
        rw [← hDs, real_inner_comm]
      have hsymK : ⟪adiabFcVec hS M t w, opKExt hS M t (adiabFcVec hS M t v)⟫ =
          ⟪adiabFcVec hS M t v, opKExt hS M t (adiabFcVec hS M t w)⟫ := by
        rw [← hKs, real_inner_comm]
      rw [hsymD, hsymK]; ring
    linarith
  have hsmul : ∀ (a : ℝ) v, adiabEY hS M t (a • v) = a ^ 2 * adiabEY hS M t v := fun a v => by
    have hx1 : adiabX1 hS M t (a • v) = a * adiabX1 hS M t v := by
      unfold adiabX1; change critZExt S M t * ⟪critPExt hS M t, a • v.1⟫ = _; rw [inner_smul_right]; ring
    have hx2 : adiabX2 hS M t (a • v) = a * adiabX2 hS M t v := by
      unfold adiabX2; change critZExt S M t * ⟪critQExt hS M t, a • v.2⟫ = _; rw [inner_smul_right]; ring
    have hum : adiabUm hS M t (a • v) = a * adiabUm hS M t v := by unfold adiabUm; rw [hx1, hx2]; ring
    have hec : adiabEcVec hS M t (a • v) = a • adiabEcVec hS M t v := by
      unfold adiabEcVec; change a • v.1 - adiabX1 hS M t (a • v) • critQExt hS M t = _
      rw [hx1, smul_sub, smul_smul]
    have hfc : adiabFcVec hS M t (a • v) = a • adiabFcVec hS M t v := by
      unfold adiabFcVec; change a • v.2 - adiabX2 hS M t (a • v) • critPExt hS M t = _
      rw [hx2, smul_sub, smul_smul]
    unfold adiabEY adiabEc
    rw [hum, hec, hfc, map_smul, map_smul, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right]
    simp only [conj_trivial]; ring
  exact ⟨horth, hquad, hnn, hmink, hsmul⟩

/-- Uniform source bound for `adiabUp` and `√(adiabEY)` in terms of `‖v‖` (NO `1/|Δ|` or `1/κ` loss!). -/
lemma adiab_source_norm_bounds {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ C_src : ℝ, 0 < C_src ∧ ∀ {s_m s_p cr Cr : ℝ} (M : SmoothMode s_m s_p cr Cr)
      {t : ℝ}, t ∈ Icc s_m s_p → S.Delta (M.κ t) (M.B t) < 0 →
      ∀ v : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi,
        |adiabUp hS M t v| ≤ C_src * √((1 + M.B t) * ellRaw (M.κ t)) * ‖v‖ ∧
        √(adiabEY hS M t v) ≤ C_src * √((1 + M.B t) * ellRaw (M.κ t)) * ‖v‖ := by
  obtain ⟨_, C_z, _, hCz_pos, hzbd⟩ := crit_z_norm_bounds hS
  obtain ⟨C_p, hCp_pos, hDK_n⟩ := opDK_opNorm_le_blocks hS
  set C_src : ℝ := C_z + √(2 * C_p + 2 * C_z ^ 2) + 1
  have hCsrc_pos : 0 < C_src := by positivity
  refine ⟨C_src, hCsrc_pos, fun {s_m s_p cr Cr} M {t} ht hΔ v => ?_⟩
  have hκt := M.κ_pos t ht
  have hBt := M.B_nn ht
  have h1B : 0 < 1 + M.B t := by linarith
  have hell_ge : 1 ≤ ellRaw (M.κ t) := ellRaw_ge_one _
  have hzb := hzbd hκt hBt hΔ
  have hDK := hDK_n hκt hBt
  have hz_eq : critZExt S M t = S.zOf (M.κ t) (M.B t) := by dsimp [critZExt]; rw [M.κExt_eq ht, M.BExt_eq ht]
  have hq_eq : critQExt hS M t = qOfL2 hS (M.κ t) (M.B t) := by dsimp [critQExt]; rw [M.κExt_eq ht, M.BExt_eq ht]
  have hP_eq : critPExt hS M t = pOfL2 hS (M.κ t) (M.B t) := by dsimp [critPExt]; rw [M.κExt_eq ht, M.BExt_eq ht]
  have hz_pos : 0 < S.zOf (M.κ t) (M.B t) := (crit_triple_props hS hκt hBt hΔ).1
  have hx1_le : |adiabX1 hS M t v| ≤ C_z * √((1 + M.B t) * ellRaw (M.κ t)) * ‖v‖ := by
    unfold adiabX1; rw [hz_eq, hP_eq, abs_mul, abs_of_pos hz_pos]
    calc S.zOf (M.κ t) (M.B t) * |⟪pOfL2 hS (M.κ t) (M.B t), v.1⟫|
        ≤ S.zOf (M.κ t) (M.B t) * (‖pOfL2 hS (M.κ t) (M.B t)‖ * ‖v.1‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hz_pos.le
      _ = (S.zOf (M.κ t) (M.B t) * ‖pOfL2 hS (M.κ t) (M.B t)‖) * ‖v.1‖ := by ring
      _ ≤ (C_z * √((1 + M.B t) * ellRaw (M.κ t))) * ‖v‖ :=
          mul_le_mul hzb.2.1 (norm_fst_le v) (norm_nonneg _) (by positivity)
  have hx2_le : |adiabX2 hS M t v| ≤ C_z * √((1 + M.B t) * ellRaw (M.κ t)) * ‖v‖ := by
    unfold adiabX2; rw [hz_eq, hq_eq, abs_mul, abs_of_pos hz_pos]
    calc S.zOf (M.κ t) (M.B t) * |⟪qOfL2 hS (M.κ t) (M.B t), v.2⟫|
        ≤ S.zOf (M.κ t) (M.B t) * (‖qOfL2 hS (M.κ t) (M.B t)‖ * ‖v.2‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hz_pos.le
      _ = (S.zOf (M.κ t) (M.B t) * ‖qOfL2 hS (M.κ t) (M.B t)‖) * ‖v.2‖ := by ring
      _ ≤ (C_z * √(1 + M.B t)) * ‖v‖ :=
          mul_le_mul hzb.1 (norm_snd_le v) (norm_nonneg _) (by positivity)
      _ ≤ (C_z * √((1 + M.B t) * ellRaw (M.κ t))) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (sqrt_le_sqrt (le_mul_of_one_le_right h1B.le hell_ge)) hCz_pos.le) (norm_nonneg _)
  have hup_le : |adiabUp hS M t v| ≤ C_src * √((1 + M.B t) * ellRaw (M.κ t)) * ‖v‖ := by
    unfold adiabUp
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have htri := (abs_add_le (adiabX1 hS M t v) (adiabX2 hS M t v)).trans (add_le_add hx1_le hx2_le)
    have hCz_le : C_z ≤ C_src := by dsimp [C_src]; linarith [sqrt_nonneg (2 * C_p + 2 * C_z ^ 2)]
    have h1 : |adiabX1 hS M t v + adiabX2 hS M t v| / 2 ≤ C_z * √((1 + M.B t) * ellRaw (M.κ t)) * ‖v‖ := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCz_le (sqrt_nonneg _)) (norm_nonneg _))
  have hum_le : |adiabUm hS M t v| ≤ C_z * √((1 + M.B t) * ellRaw (M.κ t)) * ‖v‖ := by
    unfold adiabUm
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have htri := (abs_sub (adiabX1 hS M t v) (adiabX2 hS M t v)).trans (add_le_add hx1_le hx2_le)
    linarith
  have hprops := adiab_coord_props hS M ht hΔ
  have hEY_le : adiabEY hS M t v ≤ (2 * C_p + 2 * C_z ^ 2) * ((1 + M.B t) * ellRaw (M.κ t)) * ‖v‖ ^ 2 := by
    unfold adiabEY
    rw [hprops.2.1 v, opDExt_eq hS M ht, opKExt_eq hS M ht]
    have hD1 : ⟪v.1, opDCLM hS hκt hBt v.1⟫ ≤ C_p * ((1 + M.B t) * ellRaw (M.κ t)) * ‖v‖ ^ 2 := by
      calc ⟪v.1, opDCLM hS hκt hBt v.1⟫
          ≤ ‖v.1‖ * ‖opDCLM hS hκt hBt v.1‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        _ ≤ ‖v.1‖ * (‖opDCLM hS hκt hBt‖ * ‖v.1‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖opDCLM hS hκt hBt‖ * ‖v.1‖ ^ 2 := by ring
        _ ≤ (C_p * (1 + M.B t) * ellRaw (M.κ t)) * ‖v‖ ^ 2 :=
            mul_le_mul hDK.1 (pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le _) 2) (sq_nonneg _) (by positivity)
        _ = C_p * ((1 + M.B t) * ellRaw (M.κ t)) * ‖v‖ ^ 2 := by ring
    have hK2 : ⟪v.2, opKCLM hS hκt hBt v.2⟫ ≤ C_p * ((1 + M.B t) * ellRaw (M.κ t)) * ‖v‖ ^ 2 := by
      calc ⟪v.2, opKCLM hS hκt hBt v.2⟫
          ≤ ‖v.2‖ * ‖opKCLM hS hκt hBt v.2‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        _ ≤ ‖v.2‖ * (‖opKCLM hS hκt hBt‖ * ‖v.2‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖opKCLM hS hκt hBt‖ * ‖v.2‖ ^ 2 := by ring
        _ ≤ (C_p * (1 + M.B t) * ellRaw (M.κ t)) * ‖v‖ ^ 2 :=
            mul_le_mul hDK.2 (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le _) 2) (sq_nonneg _) (by positivity)
        _ = C_p * ((1 + M.B t) * ellRaw (M.κ t)) * ‖v‖ ^ 2 := by ring
    have hx1_sq : adiabX1 hS M t v ^ 2 ≤ C_z ^ 2 * ((1 + M.B t) * ellRaw (M.κ t)) * ‖v‖ ^ 2 := by
      rw [← sq_abs]
      calc |adiabX1 hS M t v| ^ 2 ≤ (C_z * √((1 + M.B t) * ellRaw (M.κ t)) * ‖v‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hx1_le 2
        _ = C_z ^ 2 * ((1 + M.B t) * ellRaw (M.κ t)) * ‖v‖ ^ 2 := by
            rw [mul_pow, mul_pow, sq_sqrt (by positivity)]
    have hum_sq : adiabUm hS M t v ^ 2 ≤ C_z ^ 2 * ((1 + M.B t) * ellRaw (M.κ t)) * ‖v‖ ^ 2 := by
      rw [← sq_abs]
      calc |adiabUm hS M t v| ^ 2 ≤ (C_z * √((1 + M.B t) * ellRaw (M.κ t)) * ‖v‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hum_le 2
        _ = C_z ^ 2 * ((1 + M.B t) * ellRaw (M.κ t)) * ‖v‖ ^ 2 := by
            rw [mul_pow, mul_pow, sq_sqrt (by positivity)]
    linarith [sq_nonneg (adiabX2 hS M t v)]
  have hsqEY : √(adiabEY hS M t v) ≤ C_src * √((1 + M.B t) * ellRaw (M.κ t)) * ‖v‖ := by
    have hle1 : √(adiabEY hS M t v) ≤ √(2 * C_p + 2 * C_z ^ 2) * √((1 + M.B t) * ellRaw (M.κ t)) * ‖v‖ := by
      refine (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).1 ?_
      rw [sq_sqrt (hprops.2.2.1 v).2, mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
      exact hEY_le
    have hle2 : √(2 * C_p + 2 * C_z ^ 2) ≤ C_src := by dsimp [C_src]; linarith
    exact hle1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle2 (sqrt_nonneg _)) (norm_nonneg _))
  exact ⟨hup_le, hsqEY⟩

/-- Helper: pointwise coupling bounds for `γ_e, γ_o, β_e, β_o` in `pair_adiabatic_energy_derivs`. -/
private lemma adiab_coupling_bounds {S : Shear} {c C cr Cr : ℝ} (hS : GoodShear S c C)
    {c_c C_c C_D C_K C_1 : ℝ} (hcc_pos : 0 < c_c) (hCD_nn : 0 ≤ C_D) (hCK_nn : 0 ≤ C_K) (hC1_nn : 0 ≤ C_1)
    (hcomp : ∀ {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B), S.Delta κ B < 0 →
      (∀ e, ⟪e, pOfL2 hS κ B⟫ = 0 → c_c * (1 + B) * ‖e‖ ^ 2 ≤ ⟪e, opDCLM hS hκ hB e⟫ ∧
        ⟪e, opDCLM hS hκ hB e⟫ ≤ C_c * (1 + B) * ‖e‖ ^ 2) ∧
      (∀ f, ⟪f, qOfL2 hS κ B⟫ = 0 → c_c * (1 + B) * ‖f‖ ^ 2 ≤ ⟪f, opKCLM hS hκ hB f⟫ ∧
        ⟪f, opKCLM hS hκ hB f⟫ ≤ C_c * (1 + B) * ‖f‖ ^ 2))
    (hdec : ∀ {κ B η dB : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B), 0 ≤ η → 0 ≤ dB → dB ≤ Cr * η * B →
      ∀ e : L2Eplus S.P.lo S.P.hi,
        (0 ≤ ⟪e, (dB • opMultY hS + η • opGevDerivK hS κ) e⟫ ∧
         ⟪e, (dB • opMultY hS + η • opGevDerivK hS κ) e⟫ ≤ C_D * η * (1 + B) * ‖e‖ ^ 2) ∧
        (0 ≤ ⟪e, (dB • opMultY hS + η • opGodDerivK hS κ) e⟫ ∧
         ⟪e, (dB • opMultY hS + η • opGodDerivK hS κ) e⟫ ≤ C_K * η * ⟪e, opKCLM hS hκ hB e⟫))
    {s_m s_p : ℝ} (M : SmoothMode s_m s_p cr Cr) {t : ℝ} (ht : t ∈ Icc s_m s_p)
    (hΔt : S.Delta (M.κ t) (M.B t) < 0)
    (v : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi)
    {qtilde Ptilde : L2Eplus S.P.lo S.P.hi}
    (hqtP : ⟪qtilde, critPExt hS M t⟫ = 0) (hPtq : ⟪Ptilde, critQExt hS M t⟫ = 0)
    (hqt_D_nn : 0 ≤ ⟪qtilde, opDExt hS M t qtilde⟫) (hPt_K_nn : 0 ≤ ⟪Ptilde, opKExt hS M t Ptilde⟫)
    (hcancel : ⟪qtilde, opDExt hS M t qtilde⟫ + ⟪Ptilde, opKExt hS M t Ptilde⟫ ≤
      2 * C_1 * M.η t * (critBe hS M t + critBo hS M t)) :
    let C_0 : ℝ := √(2 * C_1) + √(C_D / c_c) + √C_K + 1
    let ec := adiabEcVec hS M t v
    let fc := adiabFcVec hS M t v
    let EY := adiabEY hS M t v
    let sum := M.η t + critBe hS M t + critBo hS M t
    |⟪ec, opDExt hS M t qtilde⟫| ≤ √(2 * C_1) * sum * √EY ∧
    |⟪fc, opKExt hS M t Ptilde⟫| ≤ √(2 * C_1) * sum * √EY ∧
    |⟪ec, opBe hS M t (critQExt hS M t) - opDExt hS M t qtilde⟫| ≤ C_0 * sum * √EY ∧
    |⟪fc, opKExt hS M t Ptilde - opBo hS M t (critPExt hS M t)⟫| ≤ C_0 * sum * √EY := by
  dsimp only
  have hκt := M.κ_pos t ht
  have hBt := M.B_nn ht
  have h1B : 0 < 1 + M.B t := by linarith
  have hη_nn := (M.η_pos t ht).le
  have hcomp_t := hcomp hκt hBt hΔt
  have hprops := adiab_coord_props hS M ht hΔt
  have hq_eq : critQExt hS M t = qOfL2 hS (M.κ t) (M.B t) := by dsimp [critQExt]; rw [M.κExt_eq ht, M.BExt_eq ht]
  have hP_eq : critPExt hS M t = pOfL2 hS (M.κ t) (M.B t) := by dsimp [critPExt]; rw [M.κExt_eq ht, M.BExt_eq ht]
  have hDs : ∀ a b, ⟪opDExt hS M t a, b⟫ = ⟪a, opDExt hS M t b⟫ := fun a b => by
    rw [opDExt_eq hS M ht]; exact opDCLM_isSymmetric hS hκt hBt a b
  have hKs : ∀ a b, ⟪opKExt hS M t a, b⟫ = ⟪a, opKExt hS M t b⟫ := fun a b => by
    rw [opKExt_eq hS M ht]; exact opKCLM_isSymmetric hS hκt hBt a b
  set ec := adiabEcVec hS M t v
  set fc := adiabFcVec hS M t v
  set Ec := adiabEc hS M t v
  set EY := adiabEY hS M t v
  set be := critBe hS M t
  set bo := critBo hS M t
  set sum := M.η t + be + bo
  set C_0 : ℝ := √(2 * C_1) + √(C_D / c_c) + √C_K + 1
  have hbe_nn : 0 ≤ be := (hdec hκt hBt hη_nn (M.dB_nn ht) (M.dB_hi t ht) (critQExt hS M t)).1.1
  have hbo_nn : 0 ≤ bo := (hdec hκt hBt hη_nn (M.dB_nn ht) (M.dB_hi t ht) (critPExt hS M t)).2.1
  have hsum_nn : 0 ≤ sum := by dsimp [sum]; linarith
  have hEc_nn : 0 ≤ Ec := (hprops.2.2.1 v).1
  have hEY_nn : 0 ≤ EY := (hprops.2.2.1 v).2
  have hEc_le_EY : Ec ≤ EY := by dsimp [EY, adiabEY]; linarith [sq_nonneg (adiabUm hS M t v)]
  have hD_ec_nn : 0 ≤ ⟪ec, opDExt hS M t ec⟫ := by
    rw [opDExt_eq hS M ht]; exact le_trans (by positivity) (hcomp_t.1 ec (by rw [← hP_eq]; exact (hprops.1 v).1)).1
  have hK_fc_nn : 0 ≤ ⟪fc, opKExt hS M t fc⟫ := by
    rw [opKExt_eq hS M ht]; exact le_trans (by positivity) (hcomp_t.2 fc (by rw [← hq_eq]; exact (hprops.1 v).2)).1
  have hD_ec_le : ⟪ec, opDExt hS M t ec⟫ ≤ Ec := by dsimp [Ec, adiabEc]; linarith
  have hK_fc_le : ⟪fc, opKExt hS M t fc⟫ ≤ Ec := by dsimp [Ec, adiabEc]; linarith
  have hη_bebo : M.η t * (be + bo) ≤ sum ^ 2 := by dsimp [sum]; nlinarith
  have hγe_bd : |⟪ec, opDExt hS M t qtilde⟫| ≤ √(2 * C_1) * sum * √EY := by
    have hcs := symm_pos_cauchy_schwarz_subspace (opDExt hS M t) hDs
      (fun s => by
        rw [opDExt_eq hS M ht]
        refine le_trans (by positivity) (hcomp_t.1 (ec + s • qtilde) ?_).1
        rw [← hP_eq, inner_add_left, inner_smul_left, conj_trivial, (hprops.1 v).1, hqtP]; ring) hqt_D_nn
    rw [← sq_abs] at hcs
    have hqt_le : ⟪qtilde, opDExt hS M t qtilde⟫ ≤ 2 * C_1 * (M.η t * (be + bo)) := by linarith
    have hsq_le : ⟪ec, opDExt hS M t ec⟫ * ⟪qtilde, opDExt hS M t qtilde⟫ ≤ (√(2 * C_1) * sum * √EY) ^ 2 := by
      calc ⟪ec, opDExt hS M t ec⟫ * ⟪qtilde, opDExt hS M t qtilde⟫
          ≤ EY * (2 * C_1 * (M.η t * (be + bo))) :=
            mul_le_mul (hD_ec_le.trans hEc_le_EY) hqt_le hqt_D_nn hEY_nn
        _ ≤ EY * (2 * C_1 * sum ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη_bebo (by positivity)) hEY_nn
        _ = (√(2 * C_1) * sum * √EY) ^ 2 := by
            rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt hEY_nn]; ring
    exact le_of_sq_le_sq (hcs.trans hsq_le) (by positivity)
  have hγo_bd : |⟪fc, opKExt hS M t Ptilde⟫| ≤ √(2 * C_1) * sum * √EY := by
    have hcs := symm_pos_cauchy_schwarz_subspace (opKExt hS M t) hKs
      (fun s => by
        rw [opKExt_eq hS M ht]
        refine le_trans (by positivity) (hcomp_t.2 (fc + s • Ptilde) ?_).1
        rw [← hq_eq, inner_add_left, inner_smul_left, conj_trivial, (hprops.1 v).2, hPtq]; ring) hPt_K_nn
    rw [← sq_abs] at hcs
    have hPt_le : ⟪Ptilde, opKExt hS M t Ptilde⟫ ≤ 2 * C_1 * (M.η t * (be + bo)) := by linarith
    have hsq_le : ⟪fc, opKExt hS M t fc⟫ * ⟪Ptilde, opKExt hS M t Ptilde⟫ ≤ (√(2 * C_1) * sum * √EY) ^ 2 := by
      calc ⟪fc, opKExt hS M t fc⟫ * ⟪Ptilde, opKExt hS M t Ptilde⟫
          ≤ EY * (2 * C_1 * (M.η t * (be + bo))) :=
            mul_le_mul (hK_fc_le.trans hEc_le_EY) hPt_le hPt_K_nn hEY_nn
        _ ≤ EY * (2 * C_1 * sum ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη_bebo (by positivity)) hEY_nn
        _ = (√(2 * C_1) * sum * √EY) ^ 2 := by
            rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt hEY_nn]; ring
    exact le_of_sq_le_sq (hcs.trans hsq_le) (by positivity)
  have hBe_ec_bd : |⟪ec, opBe hS M t (critQExt hS M t)⟫| ≤ √(C_D / c_c) * sum * √EY := by
    have hBe_sym : ∀ a b, ⟪opBe hS M t a, b⟫ = ⟪a, opBe hS M t b⟫ := fun a b => by
      change ⟪M.dB t • opMultY hS a + M.η t • opGevDerivK hS (M.κ t) a, b⟫ =
        ⟪a, M.dB t • opMultY hS b + M.η t • opGevDerivK hS (M.κ t) b⟫
      rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
      simp only [conj_trivial]
      have h1 : ⟪opMultY hS a, b⟫ = ⟪a, opMultY hS b⟫ := opMultY_isSymmetric hS a b
      have h2 : ⟪opGevDerivK hS (M.κ t) a, b⟫ = ⟪a, opGevDerivK hS (M.κ t) b⟫ := opGevDerivK_isSymmetric hS (M.κ t) a b
      rw [h1, h2]
    have hBe_pos : ∀ x, 0 ≤ ⟪x, opBe hS M t x⟫ := fun x =>
      (hdec hκt hBt hη_nn (M.dB_nn ht) (M.dB_hi t ht) x).1.1
    have hcs := symm_pos_cauchy_schwarz (opBe hS M t) hBe_sym hBe_pos ec (critQExt hS M t)
    rw [← sq_abs] at hcs
    have hec_Be : ⟪ec, opBe hS M t ec⟫ ≤ (C_D / c_c) * M.η t * EY := by
      have h1 : ⟪ec, opBe hS M t ec⟫ ≤ C_D * M.η t * (1 + M.B t) * ‖ec‖ ^ 2 :=
        (hdec hκt hBt hη_nn (M.dB_nn ht) (M.dB_hi t ht) ec).1.2
      have h2 : c_c * (1 + M.B t) * ‖ec‖ ^ 2 ≤ ⟪ec, opDExt hS M t ec⟫ := by
        rw [opDExt_eq hS M ht]; exact (hcomp_t.1 ec (by rw [← hP_eq]; exact (hprops.1 v).1)).1
      have h3 : C_D * M.η t * (1 + M.B t) * ‖ec‖ ^ 2 = (C_D / c_c) * M.η t * (c_c * (1 + M.B t) * ‖ec‖ ^ 2) := by
        field_simp [hcc_pos.ne']
      calc ⟪ec, opBe hS M t ec⟫ ≤ (C_D / c_c) * M.η t * (c_c * (1 + M.B t) * ‖ec‖ ^ 2) := by linarith
        _ ≤ (C_D / c_c) * M.η t * EY := mul_le_mul_of_nonneg_left (h2.trans (hD_ec_le.trans hEc_le_EY)) (by positivity)
    have hsq_le : ⟪ec, opBe hS M t ec⟫ * be ≤ (√(C_D / c_c) * sum * √EY) ^ 2 := by
      have h1 : M.η t * be ≤ sum ^ 2 := by dsimp [sum]; nlinarith
      calc ⟪ec, opBe hS M t ec⟫ * be ≤ ((C_D / c_c) * M.η t * EY) * be := mul_le_mul_of_nonneg_right hec_Be hbe_nn
        _ = (C_D / c_c) * (M.η t * be) * EY := by ring
        _ ≤ (C_D / c_c) * sum ^ 2 * EY :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hEY_nn
        _ = (√(C_D / c_c) * sum * √EY) ^ 2 := by
            rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt hEY_nn]
    exact le_of_sq_le_sq (hcs.trans hsq_le) (by positivity)
  have hBo_fc_bd : |⟪fc, opBo hS M t (critPExt hS M t)⟫| ≤ √C_K * sum * √EY := by
    have hBo_sym : ∀ a b, ⟪opBo hS M t a, b⟫ = ⟪a, opBo hS M t b⟫ := fun a b => by
      change ⟪M.dB t • opMultY hS a + M.η t • opGodDerivK hS (M.κ t) a, b⟫ =
        ⟪a, M.dB t • opMultY hS b + M.η t • opGodDerivK hS (M.κ t) b⟫
      rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
      simp only [conj_trivial]
      have h1 : ⟪opMultY hS a, b⟫ = ⟪a, opMultY hS b⟫ := opMultY_isSymmetric hS a b
      have h2 : ⟪opGodDerivK hS (M.κ t) a, b⟫ = ⟪a, opGodDerivK hS (M.κ t) b⟫ := opGodDerivK_isSymmetric hS (M.κ t) a b
      rw [h1, h2]
    have hBo_pos : ∀ x, 0 ≤ ⟪x, opBo hS M t x⟫ := fun x =>
      (hdec hκt hBt hη_nn (M.dB_nn ht) (M.dB_hi t ht) x).2.1
    have hcs := symm_pos_cauchy_schwarz (opBo hS M t) hBo_sym hBo_pos fc (critPExt hS M t)
    rw [← sq_abs] at hcs
    have hfc_Bo : ⟪fc, opBo hS M t fc⟫ ≤ C_K * M.η t * EY := by
      have h1 : ⟪fc, opBo hS M t fc⟫ ≤ C_K * M.η t * ⟪fc, opKExt hS M t fc⟫ := by
        rw [opKExt_eq hS M ht]; exact (hdec hκt hBt hη_nn (M.dB_nn ht) (M.dB_hi t ht) fc).2.2
      exact h1.trans (mul_le_mul_of_nonneg_left (hK_fc_le.trans hEc_le_EY) (by positivity))
    have hsq_le : ⟪fc, opBo hS M t fc⟫ * bo ≤ (√C_K * sum * √EY) ^ 2 := by
      have h1 : M.η t * bo ≤ sum ^ 2 := by dsimp [sum]; nlinarith
      calc ⟪fc, opBo hS M t fc⟫ * bo ≤ (C_K * M.η t * EY) * bo := mul_le_mul_of_nonneg_right hfc_Bo hbo_nn
        _ = C_K * (M.η t * bo) * EY := by ring
        _ ≤ C_K * sum ^ 2 * EY := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCK_nn) hEY_nn
        _ = (√C_K * sum * √EY) ^ 2 := by rw [mul_pow, mul_pow, sq_sqrt hCK_nn, sq_sqrt hEY_nn]
    exact le_of_sq_le_sq (hcs.trans hsq_le) (by positivity)
  have hβe_le : |⟪ec, opBe hS M t (critQExt hS M t) - opDExt hS M t qtilde⟫| ≤ C_0 * sum * √EY := by
    rw [inner_sub_right]
    have h1 := (abs_sub _ _).trans (add_le_add hBe_ec_bd hγe_bd)
    have h2 : √(C_D / c_c) + √(2 * C_1) ≤ C_0 := by dsimp [C_0]; linarith [sqrt_nonneg C_K]
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hsum_nn) (sqrt_nonneg EY)
    linarith
  have hβo_le : |⟪fc, opKExt hS M t Ptilde - opBo hS M t (critPExt hS M t)⟫| ≤ C_0 * sum * √EY := by
    rw [inner_sub_right]
    have h1 := (abs_sub _ _).trans (add_le_add hγo_bd hBo_fc_bd)
    have h2 : √(2 * C_1) + √C_K ≤ C_0 := by dsimp [C_0]; linarith [sqrt_nonneg (C_D / c_c)]
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hsum_nn) (sqrt_nonneg EY)
    linarith
  exact ⟨hγe_bd, hγo_bd, hβe_le, hβo_le⟩

/-- Helper: exact Cauchy–Schwarz source inner product bound for `E_Y'`. -/
private lemma adiab_src_inner_bound {S : Shear} {c C s_m s_p cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_m s_p cr Cr) {t : ℝ} (ht : t ∈ Icc s_m s_p)
    (hΔt : S.Delta (M.κ t) (M.B t) < 0)
    (v w : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) :
    2 * adiabUm hS M t v * adiabUm hS M t w +
    2 * ⟪w.1, opDExt hS M t (adiabEcVec hS M t v)⟫ +
    2 * ⟪w.2, opKExt hS M t (adiabFcVec hS M t v)⟫ ≤
    2 * √(adiabEY hS M t w) * √(adiabEY hS M t v) := by
  have hκt := M.κ_pos t ht
  have hBt := M.B_nn ht
  have h1B : 0 < 1 + M.B t := by linarith
  have htr := crit_triple_props hS hκt hBt hΔt
  obtain ⟨c_c, _, hcc_pos, _, hcomp⟩ := crit_complement_bounds hS
  have hcomp_t := hcomp hκt hBt hΔt
  have hprops := adiab_coord_props hS M ht hΔt
  have hz_eq : critZExt S M t = S.zOf (M.κ t) (M.B t) := by dsimp [critZExt]; rw [M.κExt_eq ht, M.BExt_eq ht]
  have hq_eq : critQExt hS M t = qOfL2 hS (M.κ t) (M.B t) := by dsimp [critQExt]; rw [M.κExt_eq ht, M.BExt_eq ht]
  have hP_eq : critPExt hS M t = pOfL2 hS (M.κ t) (M.B t) := by dsimp [critPExt]; rw [M.κExt_eq ht, M.BExt_eq ht]
  have hDq_t : opDExt hS M t (critQExt hS M t) = (-critZExt S M t) • critPExt hS M t := by
    rw [opDExt_eq hS M ht, hq_eq, hP_eq, hz_eq]; exact htr.2.2.1
  have hKP_t : opKExt hS M t (critPExt hS M t) = critZExt S M t • critQExt hS M t := by
    rw [opKExt_eq hS M ht, hq_eq, hP_eq, hz_eq]; exact htr.2.2.2.1
  have hDs : ∀ a b, ⟪opDExt hS M t a, b⟫ = ⟪a, opDExt hS M t b⟫ := fun a b => by
    rw [opDExt_eq hS M ht]; exact opDCLM_isSymmetric hS hκt hBt a b
  have hKs : ∀ a b, ⟪opKExt hS M t a, b⟫ = ⟪a, opKExt hS M t b⟫ := fun a b => by
    rw [opKExt_eq hS M ht]; exact opKCLM_isSymmetric hS hκt hBt a b
  set ec := adiabEcVec hS M t v
  set fc := adiabFcVec hS M t v
  have hg_ec : ⟪w.1, opDExt hS M t ec⟫ = ⟪adiabEcVec hS M t w, opDExt hS M t ec⟫ := by
    unfold adiabEcVec; rw [inner_sub_left, inner_smul_left, conj_trivial]
    have h0 : ⟪critQExt hS M t, opDExt hS M t ec⟫ = 0 := by
      rw [← hDs, hDq_t, inner_smul_left, conj_trivial, real_inner_comm ec, (hprops.1 v).1, mul_zero]
    rw [h0, mul_zero, sub_zero]
  have hg_fc : ⟪w.2, opKExt hS M t fc⟫ = ⟪adiabFcVec hS M t w, opKExt hS M t fc⟫ := by
    unfold adiabFcVec; rw [inner_sub_left, inner_smul_left, conj_trivial]
    have h0 : ⟪critPExt hS M t, opKExt hS M t fc⟫ = 0 := by
      rw [← hKs, hKP_t, inner_smul_left, conj_trivial, real_inner_comm fc, (hprops.1 v).2, mul_zero]
    rw [h0, mul_zero, sub_zero]
  set dg := ⟪adiabEcVec hS M t w, opDExt hS M t (adiabEcVec hS M t w)⟫
  set kg := ⟪adiabFcVec hS M t w, opKExt hS M t (adiabFcVec hS M t w)⟫
  set de := ⟪ec, opDExt hS M t ec⟫
  set ke := ⟪fc, opKExt hS M t fc⟫
  have hdg_nn : 0 ≤ dg := by
    dsimp only [dg]; rw [opDExt_eq hS M ht]; exact le_trans (by positivity) (hcomp_t.1 _ (by rw [← hP_eq]; exact (hprops.1 w).1)).1
  have hkg_nn : 0 ≤ kg := by
    dsimp only [kg]; rw [opKExt_eq hS M ht]; exact le_trans (by positivity) (hcomp_t.2 _ (by rw [← hq_eq]; exact (hprops.1 w).2)).1
  have hde_nn : 0 ≤ de := by
    dsimp only [de]; rw [opDExt_eq hS M ht]; exact le_trans (by positivity) (hcomp_t.1 _ (by rw [← hP_eq]; exact (hprops.1 v).1)).1
  have hke_nn : 0 ≤ ke := by
    dsimp only [ke]; rw [opKExt_eq hS M ht]; exact le_trans (by positivity) (hcomp_t.2 _ (by rw [← hq_eq]; exact (hprops.1 v).2)).1
  have hcs1 : ⟪adiabEcVec hS M t w, opDExt hS M t ec⟫ ≤ √dg * √de := by
    have hcs := symm_pos_cauchy_schwarz_subspace (opDExt hS M t) hDs
      (fun s => by
        rw [opDExt_eq hS M ht]
        refine le_trans (by positivity) (hcomp_t.1 (adiabEcVec hS M t w + s • ec) ?_).1
        rw [← hP_eq, inner_add_left, inner_smul_left, conj_trivial, (hprops.1 w).1, (hprops.1 v).1]; ring) hde_nn
    exact le_of_sq_le_sq (hcs.trans (by rw [mul_pow, sq_sqrt hdg_nn, sq_sqrt hde_nn])) (by positivity)
  have hcs2 : ⟪adiabFcVec hS M t w, opKExt hS M t fc⟫ ≤ √kg * √ke := by
    have hcs := symm_pos_cauchy_schwarz_subspace (opKExt hS M t) hKs
      (fun s => by
        rw [opKExt_eq hS M ht]
        refine le_trans (by positivity) (hcomp_t.2 (adiabFcVec hS M t w + s • fc) ?_).1
        rw [← hq_eq, inner_add_left, inner_smul_left, conj_trivial, (hprops.1 w).2, (hprops.1 v).2]; ring) hke_nn
    exact le_of_sq_le_sq (hcs.trans (by rw [mul_pow, sq_sqrt hkg_nn, sq_sqrt hke_nn])) (by positivity)
  have hcs3 : adiabUm hS M t v * adiabUm hS M t w + √dg * √de + √kg * √ke ≤
      √(adiabEY hS M t w) * √(adiabEY hS M t v) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_sqrt (hprops.2.2.1 w).2, sq_sqrt (hprops.2.2.1 v).2]
    have h1 : adiabEY hS M t v = adiabUm hS M t v ^ 2 + de + ke := by dsimp [adiabEY, adiabEc, de, ke, ec, fc]; ring
    have h2 : adiabEY hS M t w = adiabUm hS M t w ^ 2 + dg + kg := by dsimp [adiabEY, adiabEc, dg, kg]; ring
    rw [h1, h2]
    have hq1 : 0 ≤ (adiabUm hS M t v * √dg - adiabUm hS M t w * √de) ^ 2 := sq_nonneg _
    have hq2 : 0 ≤ (adiabUm hS M t v * √kg - adiabUm hS M t w * √ke) ^ 2 := sq_nonneg _
    have hq3 : 0 ≤ (√dg * √ke - √kg * √de) ^ 2 := sq_nonneg _
    have hsdg : √dg ^ 2 = dg := sq_sqrt hdg_nn
    have hskg : √kg ^ 2 = kg := sq_sqrt hkg_nn
    have hsde : √de ^ 2 = de := sq_sqrt hde_nn
    have hske : √ke ^ 2 = ke := sq_sqrt hke_nn
    nlinarith
  rw [hg_ec, hg_fc]; linarith

/-- Explicit linear coupling functional `β_Y(t, q', P', v)` in `u₊' = (σ + (b_e - b_o)/4) u₊ + β_Y + u₊(g)`. -/
def adiabBetaY {S : Shear} {c C s_m s_p cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_m s_p cr Cr) (t : ℝ) (q' P' : L2Eplus S.P.lo S.P.hi)
    (v : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) : ℝ :=
  let be := critBe hS M t
  let bo := critBo hS M t
  let qtilde := q' + (be / 2) • critQExt hS M t
  let Ptilde := P' - (bo / 2) • critPExt hS M t
  ((be + bo) / 4) * adiabUm hS M t v +
    (⟪adiabEcVec hS M t v, opBe hS M t (critQExt hS M t) - opDExt hS M t qtilde⟫ +
     ⟪adiabFcVec hS M t v, opKExt hS M t Ptilde - opBo hS M t (critPExt hS M t)⟫) / 2

lemma adiabBetaY_sub_smul {S : Shear} {c C s_m s_p cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_m s_p cr Cr) (t : ℝ) (q' P' : L2Eplus S.P.lo S.P.hi)
    (a : ℝ) (v w : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) :
    adiabBetaY hS M t q' P' (v - a • w) = adiabBetaY hS M t q' P' v - a * adiabBetaY hS M t q' P' w := by
  have hx1 : adiabX1 hS M t (v - a • w) = adiabX1 hS M t v - a * adiabX1 hS M t w := by
    unfold adiabX1; change critZExt S M t * ⟪critPExt hS M t, v.1 - a • w.1⟫ = _
    rw [inner_sub_right, inner_smul_right]; ring
  have hx2 : adiabX2 hS M t (v - a • w) = adiabX2 hS M t v - a * adiabX2 hS M t w := by
    unfold adiabX2; change critZExt S M t * ⟪critQExt hS M t, v.2 - a • w.2⟫ = _
    rw [inner_sub_right, inner_smul_right]; ring
  have hum : adiabUm hS M t (v - a • w) = adiabUm hS M t v - a * adiabUm hS M t w := by
    unfold adiabUm; rw [hx1, hx2]; ring
  have hec : adiabEcVec hS M t (v - a • w) = adiabEcVec hS M t v - a • adiabEcVec hS M t w := by
    unfold adiabEcVec; change (v.1 - a • w.1) - adiabX1 hS M t (v - a • w) • critQExt hS M t = _
    rw [hx1, sub_smul, smul_sub, smul_smul]; abel
  have hfc : adiabFcVec hS M t (v - a • w) = adiabFcVec hS M t v - a • adiabFcVec hS M t w := by
    unfold adiabFcVec; change (v.2 - a • w.2) - adiabX2 hS M t (v - a • w) • critPExt hS M t = _
    rw [hx2, sub_smul, smul_sub, smul_smul]; abel
  unfold adiabBetaY
  dsimp only
  rw [hum, hec, hfc, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]; ring

set_option maxHeartbeats 400000 in
/-- **Exact adiabatic energy & coordinate derivatives (`sqg.tex` §9.3, `(e:split)`):**
for ANY differentiable curve `ef : ℝ → H × H` solving `ef'(t) = pairOp (M.κ t) (opDExt t) (opKExt t) (ef t) + g t`
on `Icc s_m s_p` where `S.Delta (M.κ t) (M.B t) < 0` (no continuity assumption on `g`!),
letting `ℰ(t) := C_E * (η(t) + b_e(t) + b_o(t))`:
1. `u₊(t)` has derivative `σ(t) * u₊(t) + ((b_e - b_o)/4) * u₊(t) + adiabBetaY t q' P' (ef t) + adiabUp t (g t)`
   where `|(b_e - b_o)/4| ≤ ℰ(t)/2` and `|adiabBetaY t q' P' (ef t)| ≤ ℰ(t) * √(E_Y(t))` (for the canonical
   basis derivatives `q', P'` independent of `ef` and `g`!).
2. `E_Y(t)` has derivative `EY'(t) ≤ 2 * ℰ(t) * (|u₊(t)| + √(E_Y(t))) * √(E_Y(t)) + 2 * √(E_Y(g t)) * √(E_Y(t))`. -/
theorem pair_adiabatic_energy_derivs {S : Shear} {c C cr Cr : ℝ} (hS : GoodShear S c C) (hCr : 0 ≤ Cr) :
    ∃ C_E : ℝ, 0 < C_E ∧
      ∀ {s_m s_p : ℝ} (M : SmoothMode s_m s_p cr Cr),
        (∀ t ∈ Icc s_m s_p, S.Delta (M.κ t) (M.B t) < 0) →
        ∀ t ∈ Icc s_m s_p, ∃ (q' P' : L2Eplus S.P.lo S.P.hi),
          ∀ (ef g : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi),
          HasDerivWithinAt ef (pairOp (M.κ t) (opDExt hS M t) (opKExt hS M t) (ef t) + g t) (Icc s_m s_p) t →
          let ℰ : ℝ → ℝ := fun τ => C_E * (M.η τ + critBe hS M τ + critBo hS M τ)
          let u_p : ℝ → ℝ := fun τ => adiabUp hS M τ (ef τ)
          let E_Y : ℝ → ℝ := fun τ => adiabEY hS M τ (ef τ)
          HasDerivWithinAt u_p
            (critSigma S M t * u_p t + ((critBe hS M t - critBo hS M t) / 4) * u_p t +
              adiabBetaY hS M t q' P' (ef t) + adiabUp hS M t (g t)) (Icc s_m s_p) t ∧
          |(critBe hS M t - critBo hS M t) / 4| ≤ ℰ t / 2 ∧
          |adiabBetaY hS M t q' P' (ef t)| ≤ ℰ t * √(E_Y t) ∧
          ∃ EY' : ℝ, HasDerivWithinAt E_Y EY' (Icc s_m s_p) t ∧
            EY' ≤ 2 * ℰ t * (|u_p t| + √(E_Y t)) * √(E_Y t) + 2 * √(adiabEY hS M t (g t)) * √(E_Y t) := by
  obtain ⟨c_c, C_c, hcc_pos, _, hcomp⟩ := crit_complement_bounds hS
  obtain ⟨C_D, C_K, hCD_nn, hCK_nn, hdec⟩ := opDK_decreasing_bounds hS hCr
  obtain ⟨C_1, _, hC1_nn, _, hbasis⟩ := adiabatic_basis_derivs hS hCr
  set C_0 : ℝ := √(2 * C_1) + √(C_D / c_c) + √C_K + 1
  have hC0_pos : 0 < C_0 := by positivity
  set C_E : ℝ := 4 * C_0 + 2
  have hCE_pos : 0 < C_E := by positivity
  refine ⟨C_E, hCE_pos, fun {s_m s_p} M hΔ t ht => ?_⟩
  let I := Icc s_m s_p
  let Aop := fun τ => pairOp (M.κ τ) (opDExt hS M τ) (opKExt hS M τ)
  have hκt := M.κ_pos t ht
  have hBt := M.B_nn ht
  have h1B : 0 < 1 + M.B t := by linarith
  have hΔt := hΔ t ht
  have htr := crit_triple_props hS hκt hBt hΔt
  have hcomp_t := hcomp hκt hBt hΔt
  have hprops := adiab_coord_props hS M ht hΔt
  obtain ⟨z', q', P', hdz, hdq, hdP, hq_d, hP_d, hDq_d, hKP_d, _, hbe_nn, hbo_nn, _,
    hqtP, hPtq, hqt_D_nn, hPt_K_nn, hcancel⟩ := hbasis M ht hΔt
  refine ⟨q', P', fun ef g hd_ef => ?_⟩
  dsimp only
  let e_fn : ℝ → L2Eplus S.P.lo S.P.hi := fun τ => (ef τ).1
  let f_fn : ℝ → L2Eplus S.P.lo S.P.hi := fun τ => (ef τ).2
  have hde : HasDerivWithinAt e_fn (Aop t (ef t) + g t).1 I t :=
    (ContinuousLinearMap.fst ℝ (L2Eplus S.P.lo S.P.hi) (L2Eplus S.P.lo S.P.hi)).hasFDerivAt.comp_hasDerivWithinAt t hd_ef
  have hdf : HasDerivWithinAt f_fn (Aop t (ef t) + g t).2 I t :=
    (ContinuousLinearMap.snd ℝ (L2Eplus S.P.lo S.P.hi) (L2Eplus S.P.lo S.P.hi)).hasFDerivAt.comp_hasDerivWithinAt t hd_ef
  have hz_eq : critZExt S M t = S.zOf (M.κ t) (M.B t) := by dsimp [critZExt]; rw [M.κExt_eq ht, M.BExt_eq ht]
  have hq_eq : critQExt hS M t = qOfL2 hS (M.κ t) (M.B t) := by dsimp [critQExt]; rw [M.κExt_eq ht, M.BExt_eq ht]
  have hP_eq : critPExt hS M t = pOfL2 hS (M.κ t) (M.B t) := by dsimp [critPExt]; rw [M.κExt_eq ht, M.BExt_eq ht]
  have hDq_t : opDExt hS M t (critQExt hS M t) = (-critZExt S M t) • critPExt hS M t := by
    rw [opDExt_eq hS M ht, hq_eq, hP_eq, hz_eq]; exact htr.2.2.1
  have hKP_t : opKExt hS M t (critPExt hS M t) = critZExt S M t • critQExt hS M t := by
    rw [opKExt_eq hS M ht, hq_eq, hP_eq, hz_eq]; exact htr.2.2.2.1
  have hDs : ∀ a b, ⟪opDExt hS M t a, b⟫ = ⟪a, opDExt hS M t b⟫ := fun a b => by
    rw [opDExt_eq hS M ht]; exact opDCLM_isSymmetric hS hκt hBt a b
  have hKs : ∀ a b, ⟪opKExt hS M t a, b⟫ = ⟪a, opKExt hS M t b⟫ := fun a b => by
    rw [opKExt_eq hS M ht]; exact opKCLM_isSymmetric hS hκt hBt a b
  set x₁ := adiabX1 hS M t (ef t)
  set x₂ := adiabX2 hS M t (ef t)
  set up := adiabUp hS M t (ef t)
  set um := adiabUm hS M t (ef t)
  set ec := adiabEcVec hS M t (ef t)
  set fc := adiabFcVec hS M t (ef t)
  set Ec := adiabEc hS M t (ef t)
  set EY := adiabEY hS M t (ef t)
  set σ := critSigma S M t
  set be := critBe hS M t
  set bo := critBo hS M t
  set qtilde := q' + (be / 2) • critQExt hS M t
  set Ptilde := P' - (bo / 2) • critPExt hS M t
  set β_e : ℝ := ⟪ec, opBe hS M t (critQExt hS M t) - opDExt hS M t qtilde⟫
  set β_o : ℝ := ⟪fc, opKExt hS M t Ptilde - opBo hS M t (critPExt hS M t)⟫
  have hdx1 : HasDerivWithinAt (fun τ => adiabX1 hS M τ (ef τ))
      (σ * x₂ + (be / 2) * x₁ + β_e + adiabX1 hS M t (g t)) I t := by
    have h1 : HasDerivWithinAt (fun τ => adiabX1 hS M τ (ef τ))
        (z' * ⟪critPExt hS M t, e_fn t⟫ +
          critZExt S M t * (⟪critPExt hS M t, (Aop t (ef t) + g t).1⟫ + ⟪P', e_fn t⟫)) I t :=
      (hdz.hasDerivWithinAt (s := I)).mul ((hdP.hasDerivWithinAt (s := I)).inner ℝ hde)
    refine h1.congr_deriv ?_
    have hP_comb : z' • critPExt hS M t + critZExt S M t • P' =
        opBe hS M t (critQExt hS M t) - opDExt hS M t q' := by
      have hsub := congrArg Neg.neg hDq_d
      rw [neg_sub, neg_sub, neg_smul, sub_neg_eq_add, add_comm] at hsub
      exact hsub.symm
    have he_split : e_fn t = ec + x₁ • critQExt hS M t := by dsimp only [ec, adiabEcVec, e_fn, x₁]; abel
    have hterm_zP : z' * ⟪critPExt hS M t, e_fn t⟫ + critZExt S M t * ⟪P', e_fn t⟫ = (be / 2) * x₁ + β_e := by
      calc z' * ⟪critPExt hS M t, e_fn t⟫ + critZExt S M t * ⟪P', e_fn t⟫
          = ⟪z' • critPExt hS M t + critZExt S M t • P', e_fn t⟫ := by
            rw [inner_add_left, inner_smul_left, inner_smul_left]; simp only [conj_trivial]
        _ = ⟪opBe hS M t (critQExt hS M t) - opDExt hS M t q', ec + x₁ • critQExt hS M t⟫ := by rw [hP_comb, he_split]
        _ = ⟪ec, opBe hS M t (critQExt hS M t) - opDExt hS M t q'⟫ +
            x₁ * (be - ⟪critQExt hS M t, opDExt hS M t q'⟫) := by
            rw [inner_add_right, inner_smul_right, real_inner_comm ec, inner_sub_left,
              real_inner_comm (critQExt hS M t) (opBe hS M t (critQExt hS M t)),
              real_inner_comm (critQExt hS M t) (opDExt hS M t q')]; rfl
        _ = (be / 2) * x₁ + β_e := by
            have hq'D : ⟪critQExt hS M t, opDExt hS M t q'⟫ = be / 2 := by rw [← hDs, real_inner_comm]; linarith
            have hec_Dq : ⟪ec, opDExt hS M t (critQExt hS M t)⟫ = 0 := by
              rw [hDq_t, inner_smul_right, (hprops.1 (ef t)).1, mul_zero]
            have hqt_eq : opDExt hS M t q' = opDExt hS M t qtilde - (be / 2) • opDExt hS M t (critQExt hS M t) := by
              dsimp only [qtilde]; rw [map_add, map_smul]; abel
            have hec_eq : ⟪ec, opBe hS M t (critQExt hS M t) - opDExt hS M t q'⟫ = β_e := by
              dsimp only [β_e]; rw [hqt_eq, inner_sub_right, inner_sub_right, inner_sub_right,
                inner_smul_right, hec_Dq, mul_zero, sub_zero]
            rw [hq'D, hec_eq]; ring
    have hterm_e' : critZExt S M t * ⟪critPExt hS M t, (Aop t (ef t) + g t).1⟫ =
        σ * x₂ + adiabX1 hS M t (g t) := by
      change critZExt S M t * ⟪critPExt hS M t, M.κ t • opKExt hS M t (f_fn t) + (g t).1⟫ = _
      rw [inner_add_right, inner_smul_right, ← hKs, hKP_t, inner_smul_left, conj_trivial]
      unfold adiabX1; dsimp only [σ, critSigma, x₂, adiabX2, f_fn]; rw [hz_eq]; ring
    linarith
  have hdx2 : HasDerivWithinAt (fun τ => adiabX2 hS M τ (ef τ))
      (σ * x₁ - (bo / 2) * x₂ + β_o + adiabX2 hS M t (g t)) I t := by
    have h1 : HasDerivWithinAt (fun τ => adiabX2 hS M τ (ef τ))
        (z' * ⟪critQExt hS M t, f_fn t⟫ +
          critZExt S M t * (⟪critQExt hS M t, (Aop t (ef t) + g t).2⟫ + ⟪q', f_fn t⟫)) I t :=
      (hdz.hasDerivWithinAt (s := I)).mul ((hdq.hasDerivWithinAt (s := I)).inner ℝ hdf)
    refine h1.congr_deriv ?_
    have hf_split : f_fn t = fc + x₂ • critPExt hS M t := by dsimp only [fc, adiabFcVec, f_fn, x₂]; abel
    have hterm_zq : z' * ⟪critQExt hS M t, f_fn t⟫ + critZExt S M t * ⟪q', f_fn t⟫ = -(bo / 2) * x₂ + β_o := by
      calc z' * ⟪critQExt hS M t, f_fn t⟫ + critZExt S M t * ⟪q', f_fn t⟫
          = ⟪z' • critQExt hS M t + critZExt S M t • q', f_fn t⟫ := by
            rw [inner_add_left, inner_smul_left, inner_smul_left]; simp only [conj_trivial]
        _ = ⟪opKExt hS M t P' - opBo hS M t (critPExt hS M t), fc + x₂ • critPExt hS M t⟫ := by rw [← hKP_d, hf_split]
        _ = ⟪fc, opKExt hS M t P' - opBo hS M t (critPExt hS M t)⟫ +
            x₂ * (⟪critPExt hS M t, opKExt hS M t P'⟫ - bo) := by
            rw [inner_add_right, inner_smul_right, real_inner_comm fc, inner_sub_left,
              real_inner_comm (critPExt hS M t) (opKExt hS M t P'),
              real_inner_comm (critPExt hS M t) (opBo hS M t (critPExt hS M t))]; rfl
        _ = -(bo / 2) * x₂ + β_o := by
            have hP'K : ⟪critPExt hS M t, opKExt hS M t P'⟫ = bo / 2 := by rw [← hKs, real_inner_comm]; linarith
            have hfc_KP : ⟪fc, opKExt hS M t (critPExt hS M t)⟫ = 0 := by
              rw [hKP_t, inner_smul_right, (hprops.1 (ef t)).2, mul_zero]
            have hPt_eq : opKExt hS M t P' = opKExt hS M t Ptilde + (bo / 2) • opKExt hS M t (critPExt hS M t) := by
              dsimp only [Ptilde]; rw [map_sub, map_smul]; abel
            have hfc_eq : ⟪fc, opKExt hS M t P' - opBo hS M t (critPExt hS M t)⟫ = β_o := by
              dsimp only [β_o]; rw [hPt_eq, inner_sub_right, inner_add_right, inner_smul_right,
                hfc_KP, mul_zero, add_zero, inner_sub_right]
            rw [hP'K, hfc_eq]; ring
    have hterm_f' : critZExt S M t * ⟪critQExt hS M t, (Aop t (ef t) + g t).2⟫ =
        σ * x₁ + adiabX2 hS M t (g t) := by
      change critZExt S M t * ⟪critQExt hS M t, (-(M.κ t)) • opDExt hS M t (e_fn t) + (g t).2⟫ = _
      rw [inner_add_right, inner_smul_right, ← hDs, hDq_t, inner_smul_left, conj_trivial]
      unfold adiabX2; dsimp only [σ, critSigma, x₁, adiabX1, e_fn]; rw [hz_eq]; ring
    linarith
  have hβY_eq : adiabBetaY hS M t q' P' (ef t) = ((be + bo) / 4) * um + (β_e + β_o) / 2 := rfl
  have hdup : HasDerivWithinAt (fun τ => adiabUp hS M τ (ef τ))
      (σ * up + ((be - bo) / 4) * up + adiabBetaY hS M t q' P' (ef t) + adiabUp hS M t (g t)) I t := by
    have h1 : HasDerivWithinAt (fun τ => adiabUp hS M τ (ef τ)) _ I t := (hdx1.add hdx2).div_const 2
    refine h1.congr_deriv ?_
    rw [hβY_eq]; dsimp only [up, um, adiabUp, adiabUm]; ring
  set um' : ℝ := -σ * um + ((be - bo) / 4) * um + ((be + bo) / 4) * up + (β_e - β_o) / 2 + adiabUm hS M t (g t)
  have hdum : HasDerivWithinAt (fun τ => adiabUm hS M τ (ef τ)) um' I t := by
    have h1 : HasDerivWithinAt (fun τ => adiabUm hS M τ (ef τ)) _ I t := (hdx1.sub hdx2).div_const 2
    refine h1.congr_deriv ?_
    dsimp only [um', up, um, adiabUp, adiabUm]; ring
  set Ec' : ℝ := -⟪ec, opBe hS M t ec⟫ - ⟪fc, opBo hS M t fc⟫ -
      2 * x₁ * ⟪ec, opDExt hS M t qtilde⟫ - 2 * x₂ * ⟪fc, opKExt hS M t Ptilde⟫ +
      2 * ⟪(g t).1, opDExt hS M t ec⟫ + 2 * ⟪(g t).2, opKExt hS M t fc⟫
  have hdEc : HasDerivWithinAt (fun τ => adiabEc hS M τ (ef τ)) Ec' I t := by
    have hEq_on : EqOn (fun τ => adiabEc hS M τ (ef τ))
        (fun τ => ⟪e_fn τ, opDExt hS M τ (e_fn τ)⟫ + ⟪f_fn τ, opKExt hS M τ (f_fn τ)⟫ +
          adiabX1 hS M τ (ef τ) ^ 2 - adiabX2 hS M τ (ef τ) ^ 2) I :=
      fun τ hτ => (adiab_coord_props hS M hτ (hΔ τ hτ)).2.1 (ef τ)
    have hdD := hasDerivWithinAt_quad_form hde (hasDerivAt_opDExt hS M ht) (fun a b => (hDs a b).symm)
    have hdK := hasDerivWithinAt_quad_form hdf (hasDerivAt_opKExt hS M ht) (fun a b => (hKs a b).symm)
    have hdx1_sq : HasDerivWithinAt (fun τ => adiabX1 hS M τ (ef τ) ^ 2)
        (2 * x₁ * (σ * x₂ + (be / 2) * x₁ + β_e + adiabX1 hS M t (g t))) I t :=
      (hdx1.pow 2).congr_deriv (by ring)
    have hdx2_sq : HasDerivWithinAt (fun τ => adiabX2 hS M τ (ef τ) ^ 2)
        (2 * x₂ * (σ * x₁ - (bo / 2) * x₂ + β_o + adiabX2 hS M t (g t))) I t :=
      (hdx2.pow 2).congr_deriv (by ring)
    have hsum := ((hdD.add hdK).add hdx1_sq).sub hdx2_sq
    refine (hsum.congr hEq_on (hEq_on ht)).congr_deriv ?_
    have he_split : e_fn t = ec + x₁ • critQExt hS M t := by dsimp [ec, adiabEcVec, e_fn, x₁]; abel
    have hf_split : f_fn t = fc + x₂ • critPExt hS M t := by dsimp [fc, adiabFcVec, f_fn, x₂]; abel
    have hBe_sym : ∀ a b, ⟪opBe hS M t a, b⟫ = ⟪a, opBe hS M t b⟫ := fun a b => by
      change ⟪M.dB t • opMultY hS a + M.η t • opGevDerivK hS (M.κ t) a, b⟫ =
        ⟪a, M.dB t • opMultY hS b + M.η t • opGevDerivK hS (M.κ t) b⟫
      rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
      simp only [conj_trivial]
      have h1 : ⟪opMultY hS a, b⟫ = ⟪a, opMultY hS b⟫ := opMultY_isSymmetric hS a b
      have h2 : ⟪opGevDerivK hS (M.κ t) a, b⟫ = ⟪a, opGevDerivK hS (M.κ t) b⟫ := opGevDerivK_isSymmetric hS (M.κ t) a b
      rw [h1, h2]
    have hBo_sym : ∀ a b, ⟪opBo hS M t a, b⟫ = ⟪a, opBo hS M t b⟫ := fun a b => by
      change ⟪M.dB t • opMultY hS a + M.η t • opGodDerivK hS (M.κ t) a, b⟫ =
        ⟪a, M.dB t • opMultY hS b + M.η t • opGodDerivK hS (M.κ t) b⟫
      rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
      simp only [conj_trivial]
      have h1 : ⟪opMultY hS a, b⟫ = ⟪a, opMultY hS b⟫ := opMultY_isSymmetric hS a b
      have h2 : ⟪opGodDerivK hS (M.κ t) a, b⟫ = ⟪a, opGodDerivK hS (M.κ t) b⟫ := opGodDerivK_isSymmetric hS (M.κ t) a b
      rw [h1, h2]
    have hBe_exp : ⟪e_fn t, opBe hS M t (e_fn t)⟫ =
        ⟪ec, opBe hS M t ec⟫ + 2 * x₁ * ⟪ec, opBe hS M t (critQExt hS M t)⟫ + x₁ ^ 2 * be := by
      rw [he_split, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
      simp only [conj_trivial]
      have hs : ⟪critQExt hS M t, opBe hS M t ec⟫ = ⟪ec, opBe hS M t (critQExt hS M t)⟫ := by
        rw [← hBe_sym, real_inner_comm]
      rw [hs]; dsimp [be, critBe]; ring
    have hBo_exp : ⟪f_fn t, opBo hS M t (f_fn t)⟫ =
        ⟪fc, opBo hS M t fc⟫ + 2 * x₂ * ⟪fc, opBo hS M t (critPExt hS M t)⟫ + x₂ ^ 2 * bo := by
      rw [hf_split, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
      simp only [conj_trivial]
      have hs : ⟪critPExt hS M t, opBo hS M t fc⟫ = ⟪fc, opBo hS M t (critPExt hS M t)⟫ := by
        rw [← hBo_sym, real_inner_comm]
      rw [hs]; dsimp [bo, critBo]; ring
    have hg1_exp : ⟪(g t).1, opDExt hS M t (e_fn t)⟫ + x₁ * adiabX1 hS M t (g t) = ⟪(g t).1, opDExt hS M t ec⟫ := by
      rw [he_split, map_add, map_smul, inner_add_right, inner_smul_right, hDq_t, inner_smul_right,
        real_inner_comm (critPExt hS M t) (g t).1]
      unfold adiabX1; ring
    have hg2_exp : ⟪(g t).2, opKExt hS M t (f_fn t)⟫ - x₂ * adiabX2 hS M t (g t) = ⟪(g t).2, opKExt hS M t fc⟫ := by
      rw [hf_split, map_add, map_smul, inner_add_right, inner_smul_right, hKP_t, inner_smul_right,
        real_inner_comm (critQExt hS M t) (g t).2]
      unfold adiabX2; ring
    have hpair_cancel :
        2 * ⟪(Aop t (ef t) + g t).1, opDExt hS M t (e_fn t)⟫ + ⟪e_fn t, (-opBe hS M t) (e_fn t)⟫ +
        (2 * ⟪(Aop t (ef t) + g t).2, opKExt hS M t (f_fn t)⟫ + ⟪f_fn t, (-opBo hS M t) (f_fn t)⟫) =
        -⟪e_fn t, opBe hS M t (e_fn t)⟫ - ⟪f_fn t, opBo hS M t (f_fn t)⟫ +
        2 * ⟪(g t).1, opDExt hS M t (e_fn t)⟫ + 2 * ⟪(g t).2, opKExt hS M t (f_fn t)⟫ := by
      change 2 * ⟪M.κ t • opKExt hS M t (f_fn t) + (g t).1, opDExt hS M t (e_fn t)⟫ +
        ⟪e_fn t, -(opBe hS M t (e_fn t))⟫ +
        (2 * ⟪(-(M.κ t)) • opDExt hS M t (e_fn t) + (g t).2, opKExt hS M t (f_fn t)⟫ +
        ⟪f_fn t, -(opBo hS M t (f_fn t))⟫) = _
      rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
        inner_neg_right, inner_neg_right, real_inner_comm (opDExt hS M t (e_fn t)) (opKExt hS M t (f_fn t))]
      ring
    have hβe_exp : β_e = ⟪ec, opBe hS M t (critQExt hS M t)⟫ - ⟪ec, opDExt hS M t qtilde⟫ := by
      dsimp only [β_e]; rw [inner_sub_right]
    have hβo_exp : β_o = ⟪fc, opKExt hS M t Ptilde⟫ - ⟪fc, opBo hS M t (critPExt hS M t)⟫ := by
      dsimp only [β_o]; rw [inner_sub_right]
    dsimp only [Ec']
    rw [hpair_cancel, hBe_exp, hBo_exp, hβe_exp, hβo_exp, ← hg1_exp, ← hg2_exp]; ring
  set EY' : ℝ := 2 * um * um' + Ec'
  have hdEY : HasDerivWithinAt (fun τ => adiabEY hS M τ (ef τ)) EY' I t := by
    have h1 : HasDerivWithinAt (fun τ => adiabEY hS M τ (ef τ)) _ I t := (hdum.pow 2).add hdEc
    refine h1.congr_deriv ?_; dsimp only [EY']; ring
  obtain ⟨hγe_bd, hγo_bd, hβe_le, hβo_le⟩ := adiab_coupling_bounds hS hcc_pos hCD_nn hCK_nn hC1_nn
    hcomp hdec M ht hΔt (ef t) hqtP hPtq hqt_D_nn hPt_K_nn hcancel
  have hη_nn := (M.η_pos t ht).le
  have hsum_nn : 0 ≤ M.η t + be + bo := by linarith
  have hEY_nn : 0 ≤ EY := (hprops.2.2.1 (ef t)).2
  have hum_le : |um| ≤ √EY := by
    rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (by linarith [show EY = um ^ 2 + Ec from rfl, (hprops.2.2.1 (ef t)).1])
  have hsrc_bd : 2 * um * adiabUm hS M t (g t) + 2 * ⟪(g t).1, opDExt hS M t ec⟫ + 2 * ⟪(g t).2, opKExt hS M t fc⟫ ≤
      2 * √(adiabEY hS M t (g t)) * √EY :=
    adiab_src_inner_bound hS M ht hΔt (ef t) (g t)
  refine ⟨hdup, ?_, ?_, EY', hdEY, ?_⟩
  · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 : |be - bo| ≤ be + bo := by rw [abs_le]; constructor <;> linarith
    have h2 : 1 ≤ C_E := by dsimp [C_E]; linarith
    nlinarith
  · rw [hβY_eq]
    have htri := abs_add_le (((be + bo) / 4) * um) ((β_e + β_o) / 2)
    rw [abs_mul, abs_div, abs_of_nonneg (add_nonneg hbe_nn hbo_nn), abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at htri
    have h1 : (be + bo) / 4 * |um| ≤ (M.η t + be + bo) * √EY := by
      have : (be + bo) / 4 ≤ M.η t + be + bo := by linarith
      exact mul_le_mul this hum_le (abs_nonneg _) hsum_nn
    have h2 : |β_e + β_o| / 2 ≤ C_0 * (M.η t + be + bo) * √EY := by
      have := (abs_add_le β_e β_o).trans (add_le_add hβe_le hβo_le); linarith
    have h3 : (1 + C_0) ≤ C_E := by dsimp [C_E]; linarith
    have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hsum_nn) (sqrt_nonneg EY)
    linarith
  · have hBe_ec_nn : 0 ≤ ⟪ec, opBe hS M t ec⟫ := (hdec hκt hBt hη_nn (M.dB_nn ht) (M.dB_hi t ht) ec).1.1
    have hBo_fc_nn : 0 ≤ ⟪fc, opBo hS M t fc⟫ := (hdec hκt hBt hη_nn (M.dB_nn ht) (M.dB_hi t ht) fc).2.1
    have hσ_nn : 0 ≤ σ := mul_nonneg hκt.le htr.1.le
    have hdrop1 : -2 * σ * um ^ 2 ≤ 0 := by nlinarith [sq_nonneg um]
    have hx1_abs : |x₁| ≤ |up| + √EY := by
      have hx1_eq : x₁ = up + um := by dsimp [up, um, adiabUp, adiabUm]; ring
      rw [hx1_eq]; exact (abs_add_le up um).trans (add_le_add le_rfl hum_le)
    have hx2_abs : |x₂| ≤ |up| + √EY := by
      have hx2_eq : x₂ = up - um := by dsimp [up, um, adiabUp, adiabUm]; ring
      rw [hx2_eq]; exact (abs_sub up um).trans (add_le_add le_rfl hum_le)
    have ht1 : 2 * um * (((be - bo) / 4) * um) ≤ (M.η t + be + bo) * √EY * √EY := by
      have h1 : |be - bo| / 2 ≤ M.η t + be + bo := by
        have : |be - bo| ≤ be + bo := by rw [abs_le]; constructor <;> linarith
        linarith
      have h2 : um ^ 2 ≤ EY := by linarith [show EY = um ^ 2 + Ec from rfl, (hprops.2.2.1 (ef t)).1]
      calc 2 * um * (((be - bo) / 4) * um) = ((be - bo) / 2) * um ^ 2 := by ring
        _ ≤ (|be - bo| / 2) * um ^ 2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self _) two_pos.le) (sq_nonneg _)
        _ ≤ (M.η t + be + bo) * EY := mul_le_mul h1 h2 (sq_nonneg _) hsum_nn
        _ = (M.η t + be + bo) * √EY * √EY := by rw [mul_assoc, mul_self_sqrt hEY_nn]
    have ht2 : 2 * um * (((be + bo) / 4) * up) ≤ (M.η t + be + bo) * |up| * √EY := by
      have h1 : (be + bo) / 2 ≤ M.η t + be + bo := by linarith
      calc 2 * um * (((be + bo) / 4) * up) = ((be + bo) / 2) * (um * up) := by ring
        _ ≤ ((be + bo) / 2) * (|um| * |up|) :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by rw [abs_mul])) (by linarith)
        _ ≤ (M.η t + be + bo) * (√EY * |up|) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_right hum_le (abs_nonneg _)) (by positivity) hsum_nn
        _ = (M.η t + be + bo) * |up| * √EY := by ring
    have ht3 : 2 * um * ((β_e - β_o) / 2) ≤ 2 * C_0 * (M.η t + be + bo) * √EY * √EY := by
      calc 2 * um * ((β_e - β_o) / 2) = um * (β_e - β_o) := by ring
        _ ≤ |um| * |β_e - β_o| := (le_abs_self _).trans (by rw [abs_mul])
        _ ≤ √EY * (2 * C_0 * (M.η t + be + bo) * √EY) :=
            mul_le_mul hum_le ((abs_sub _ _).trans (by linarith [hβe_le, hβo_le])) (abs_nonneg _) (sqrt_nonneg _)
        _ = 2 * C_0 * (M.η t + be + bo) * √EY * √EY := by ring
    have ht4 : -(2 * x₁ * ⟪ec, opDExt hS M t qtilde⟫) ≤
        2 * C_0 * (M.η t + be + bo) * (|up| + √EY) * √EY := by
      have h1 : -(2 * x₁ * ⟪ec, opDExt hS M t qtilde⟫) ≤ 2 * |x₁| * |⟪ec, opDExt hS M t qtilde⟫| := by
        have := neg_le_abs (2 * x₁ * ⟪ec, opDExt hS M t qtilde⟫)
        rwa [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at this
      have hC1_le : √(2 * C_1) ≤ C_0 := by dsimp [C_0]; linarith [sqrt_nonneg (C_D / c_c), sqrt_nonneg C_K]
      have hγ' : |⟪ec, opDExt hS M t qtilde⟫| ≤ C_0 * (M.η t + be + bo) * √EY :=
        hγe_bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1_le hsum_nn) (sqrt_nonneg _))
      calc -(2 * x₁ * ⟪ec, opDExt hS M t qtilde⟫) ≤ 2 * |x₁| * |⟪ec, opDExt hS M t qtilde⟫| := h1
        _ ≤ 2 * (|up| + √EY) * (C_0 * (M.η t + be + bo) * √EY) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hx1_abs two_pos.le) hγ' (abs_nonneg _) (by positivity)
        _ = 2 * C_0 * (M.η t + be + bo) * (|up| + √EY) * √EY := by ring
    have ht5 : -(2 * x₂ * ⟪fc, opKExt hS M t Ptilde⟫) ≤
        2 * C_0 * (M.η t + be + bo) * (|up| + √EY) * √EY := by
      have h1 : -(2 * x₂ * ⟪fc, opKExt hS M t Ptilde⟫) ≤ 2 * |x₂| * |⟪fc, opKExt hS M t Ptilde⟫| := by
        have := neg_le_abs (2 * x₂ * ⟪fc, opKExt hS M t Ptilde⟫)
        rwa [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at this
      have hC1_le : √(2 * C_1) ≤ C_0 := by dsimp [C_0]; linarith [sqrt_nonneg (C_D / c_c), sqrt_nonneg C_K]
      have hγ' : |⟪fc, opKExt hS M t Ptilde⟫| ≤ C_0 * (M.η t + be + bo) * √EY :=
        hγo_bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1_le hsum_nn) (sqrt_nonneg _))
      calc -(2 * x₂ * ⟪fc, opKExt hS M t Ptilde⟫) ≤ 2 * |x₂| * |⟪fc, opKExt hS M t Ptilde⟫| := h1
        _ ≤ 2 * (|up| + √EY) * (C_0 * (M.η t + be + bo) * √EY) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hx2_abs two_pos.le) hγ' (abs_nonneg _) (by positivity)
        _ = 2 * C_0 * (M.η t + be + bo) * (|up| + √EY) * √EY := by ring
    have hcoef_bd : (6 * C_0 + 1) * (M.η t + be + bo) * (|up| + √EY) * √EY ≤
        2 * (C_E * (M.η t + be + bo)) * (|up| + √EY) * √EY := by
      have h1 : 6 * C_0 + 1 ≤ 2 * C_E := by dsimp [C_E]; linarith
      have hnn_f : 0 ≤ (M.η t + be + bo) * (|up| + √EY) * √EY := by positivity
      calc (6 * C_0 + 1) * (M.η t + be + bo) * (|up| + √EY) * √EY
          = (6 * C_0 + 1) * ((M.η t + be + bo) * (|up| + √EY) * √EY) := by ring
        _ ≤ (2 * C_E) * ((M.η t + be + bo) * (|up| + √EY) * √EY) := mul_le_mul_of_nonneg_right h1 hnn_f
        _ = 2 * (C_E * (M.η t + be + bo)) * (|up| + √EY) * √EY := by ring
    have hsplit : EY' = -2 * σ * um ^ 2 +
        2 * um * (((be - bo) / 4) * um) + 2 * um * (((be + bo) / 4) * up) +
        2 * um * ((β_e - β_o) / 2) - ⟪ec, opBe hS M t ec⟫ - ⟪fc, opBo hS M t fc⟫ +
        (-(2 * x₁ * ⟪ec, opDExt hS M t qtilde⟫)) + (-(2 * x₂ * ⟪fc, opKExt hS M t Ptilde⟫)) +
        (2 * um * adiabUm hS M t (g t) + 2 * ⟪(g t).1, opDExt hS M t ec⟫ + 2 * ⟪(g t).2, opKExt hS M t fc⟫) := by
      dsimp only [EY', um', Ec']; ring
    have h1_extra : 0 ≤ 2 * C_0 * (M.η t + be + bo) * |up| * √EY := by positivity
    linarith [hsplit, hdrop1, ht1, ht2, ht3, ht4, ht5, hsrc_bd, hcoef_bd, hBe_ec_nn, hBo_fc_nn, h1_extra]

/-! ### Part 2b: Backward exponential-kernel inequality, Riccati cones, and ambient shooting (`sqg.tex` §9.4, 9.6) -/

/-- Backward exponential-kernel ODE inequality (no continuity assumption on `u'`, `α`, or `g_u`!):
if `u' = σ u + r_rem` where `|r_rem t| ≤ r t * |u t| + G t` with `σ, r, G` continuous (`σ, r, G ≥ 0`), then
`|u s| ≤ exp (∫ w in s..s_p, r w) * (exp (-(∫ w in s..s_p, σ w)) * |u s_p| + ∫ v in s..s_p, exp (-(∫ w in s..v, σ w)) * G v)`. -/
lemma backward_exp_kernel_ode_ineq {u u' σ r G : ℝ → ℝ} {s_m s_p : ℝ} (_hs : s_m ≤ s_p)
    (hu_deriv : ∀ t ∈ Icc s_m s_p, HasDerivWithinAt u (u' t) (Icc s_m s_p) t)
    (hσ_cont : ContinuousOn σ (Icc s_m s_p)) (hr_cont : ContinuousOn r (Icc s_m s_p))
    (hG_cont : ContinuousOn G (Icc s_m s_p))
    (hσ_nn : ∀ t ∈ Icc s_m s_p, 0 ≤ σ t) (hr_nn : ∀ t ∈ Icc s_m s_p, 0 ≤ r t)
    (hG_nn : ∀ t ∈ Icc s_m s_p, 0 ≤ G t)
    (hode : ∀ t ∈ Icc s_m s_p, |u' t - σ t * u t| ≤ r t * |u t| + G t) :
    ∀ s ∈ Icc s_m s_p,
      |u s| ≤ exp (∫ w in s..s_p, r w) *
        (exp (-(∫ w in s..s_p, σ w)) * |u s_p| +
          ∫ v in s..s_p, exp (-(∫ w in s..v, σ w)) * G v) := by
  intro s hs_m
  let I := Icc s_m s_p
  let I_s := Icc s s_p
  have hs_le : s ≤ s_p := hs_m.2
  have hsub : I_s ⊆ I := Icc_subset_Icc hs_m.1 le_rfl
  let proj : ℝ → ℝ := fun t => (Set.projIcc s s_p hs_le t : ℝ)
  have hproj_cont : Continuous proj := continuous_subtypeVal.comp continuous_projIcc
  have hproj_mem : ∀ t, proj t ∈ I_s := fun t => (Set.projIcc s s_p hs_le t).2
  have hproj_eq : ∀ t ∈ I_s, proj t = t := fun t ht => congrArg Subtype.val (Set.projIcc_of_mem hs_le ht)
  let σ_e : ℝ → ℝ := fun t => σ (proj t)
  let r_e : ℝ → ℝ := fun t => r (proj t)
  let G_e : ℝ → ℝ := fun t => G (proj t)
  have hσ_e : Continuous σ_e := (hσ_cont.mono hsub).comp_continuous hproj_cont hproj_mem
  have hr_e : Continuous r_e := (hr_cont.mono hsub).comp_continuous hproj_cont hproj_mem
  have hG_e : Continuous G_e := (hG_cont.mono hsub).comp_continuous hproj_cont hproj_mem
  let S_fn : ℝ → ℝ := fun t => ∫ w in s..t, σ_e w
  let R_fn : ℝ → ℝ := fun t => ∫ w in s..t, r_e w
  have hS_at : ∀ t, HasDerivAt S_fn (σ_e t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hσ_e.intervalIntegrable _ _)
      (hσ_e.stronglyMeasurableAtFilter _ _) hσ_e.continuousAt
  have hR_at : ∀ t, HasDerivAt R_fn (r_e t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hr_e.intervalIntegrable _ _)
      (hr_e.stronglyMeasurableAtFilter _ _) hr_e.continuousAt
  have hS_eq : ∀ t ∈ I_s, S_fn t = ∫ w in s..t, σ w := fun t ht =>
    intervalIntegral.integral_congr fun w hw => by
      rw [uIcc_of_le ht.1] at hw
      exact congrArg σ (hproj_eq w ⟨hw.1, hw.2.trans ht.2⟩)
  have hR_eq : ∀ t ∈ I_s, R_fn t = ∫ w in s..t, r w := fun t ht =>
    intervalIntegral.integral_congr fun w hw => by
      rw [uIcc_of_le ht.1] at hw
      exact congrArg r (hproj_eq w ⟨hw.1, hw.2.trans ht.2⟩)
  have hS_cont : Continuous S_fn := continuous_iff_continuousAt.mpr fun t => (hS_at t).continuousAt
  have hR_cont : Continuous R_fn := continuous_iff_continuousAt.mpr fun t => (hR_at t).continuousAt
  have hu_cont : ContinuousOn u I_s := fun t ht => (hu_deriv t (hsub ht)).continuousWithinAt.mono hsub
  have hR_le : ∀ v ∈ I_s, R_fn v ≤ R_fn s_p := fun v hv => by
    rw [hR_eq v hv, hR_eq s_p (right_mem_Icc.mpr hs_le)]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hr_cont.mono (Icc_subset_Icc hs_m.1 hv.2)).intervalIntegrable_of_Icc (μ := volume) hv.1)
      ((hr_cont.mono (Icc_subset_Icc (hs_m.1.trans hv.1) le_rfl)).intervalIntegrable_of_Icc (μ := volume) hv.2)
    have hnn : 0 ≤ ∫ w in v..s_p, r w := intervalIntegral.integral_nonneg hv.2 fun w hw =>
      hr_nn w (hsub ⟨hv.1.trans hw.1, hw.2⟩)
    linarith
  -- Step 1: For every `δ > 0`, show `|u s| ≤ RHS + δ * C_δ`.
  have hδ_bound : ∀ δ : ℝ, 0 < δ →
      |u s| ≤ exp (∫ w in s..s_p, r w) *
        (exp (-(∫ w in s..s_p, σ w)) * |u s_p| +
          ∫ v in s..s_p, exp (-(∫ w in s..v, σ w)) * G v) +
        δ * (exp (∫ w in s..s_p, r w) *
          (exp (-(∫ w in s..s_p, σ w)) +
            ∫ v in s..s_p, exp (-(∫ w in s..v, σ w)) * σ v)) := by
    intro δ hδ
    let y : ℝ → ℝ := fun t => √(u t ^ 2 + δ ^ 2)
    let φ : ℝ → ℝ := fun t => exp (R_fn t - S_fn t)
    let g_int : ℝ → ℝ := fun v => φ v * (G_e v + σ_e v * δ)
    let J_fn : ℝ → ℝ := fun t => ∫ v in s..t, g_int v
    let F : ℝ → ℝ := fun t => φ t * y t + J_fn t
    have hφ_cont : Continuous φ := continuous_exp.comp (hR_cont.sub hS_cont)
    have hg_int_cont : Continuous g_int := hφ_cont.mul (hG_e.add (hσ_e.mul continuous_const))
    have hJ_at : ∀ t, HasDerivAt J_fn (g_int t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right (hg_int_cont.intervalIntegrable _ _)
        (hg_int_cont.stronglyMeasurableAtFilter _ _) hg_int_cont.continuousAt
    have hJ_cont : Continuous J_fn := continuous_iff_continuousAt.mpr fun t => (hJ_at t).continuousAt
    have hy_cont : ContinuousOn y I_s :=
      continuous_sqrt.comp_continuousOn ((hu_cont.pow 2).add continuousOn_const)
    have hF_cont : ContinuousOn F I_s := (hφ_cont.continuousOn.mul hy_cont).add hJ_cont.continuousOn
    have hF_deriv_Ioo : ∀ t ∈ Ioo s s_p,
        HasDerivAt F (φ t * ((r t - σ t) * y t + u t * u' t / y t + G t + σ t * δ)) t := by
      intro t ht
      have ht_s : t ∈ I_s := Ioo_subset_Icc_self ht
      have hdu : HasDerivAt u (u' t) t :=
        ((hu_deriv t (hsub ht_s)).mono hsub).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have hpos : 0 < u t ^ 2 + δ ^ 2 := by positivity
      have hdy : HasDerivAt y (u t * u' t / y t) t := by
        have h1 := ((hdu.pow 2).add_const (δ ^ 2)).sqrt hpos.ne'
        refine h1.congr_deriv ?_
        change (2 : ℝ) * u t ^ (2 - 1) * u' t / (2 * √(u t ^ 2 + δ ^ 2)) = u t * u' t / √(u t ^ 2 + δ ^ 2)
        have hsq_pos : 0 < √(u t ^ 2 + δ ^ 2) := sqrt_pos.mpr hpos
        field_simp [hsq_pos.ne']; ring
      have hdφ : HasDerivAt φ ((r t - σ t) * φ t) t := by
        have h1 := ((hR_at t).sub (hS_at t)).exp
        refine h1.congr_deriv ?_
        change exp (R_fn t - S_fn t) * (r_e t - σ_e t) = (r t - σ t) * exp (R_fn t - S_fn t)
        dsimp only [r_e, σ_e]; rw [hproj_eq t ht_s]; ring
      have hdJ : HasDerivAt J_fn (φ t * (G t + σ t * δ)) t := by
        have h1 := hJ_at t
        refine h1.congr_deriv ?_
        dsimp only [g_int, G_e, σ_e]; rw [hproj_eq t ht_s]
      have h1 := (hdφ.mul hdy).add hdJ
      refine h1.congr_deriv ?_; ring
    have hF_mono : MonotoneOn F I_s := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc s s_p) hF_cont ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact (hF_deriv_Ioo t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hF_deriv_Ioo t ht).deriv]
        have ht_s : t ∈ I_s := Ioo_subset_Icc_self ht
        have ht_I : t ∈ I := hsub ht_s
        have hyt_pos : 0 < y t := sqrt_pos.mpr (by positivity)
        have hφ_pos : 0 < φ t := exp_pos _
        refine mul_nonneg hφ_pos.le ?_
        have hode_t := hode t ht_I
        have hσt := hσ_nn t ht_I
        have hrt := hr_nn t ht_I
        have hGt := hG_nn t ht_I
        have hu_le_y : |u t| ≤ y t := by
          rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (by linarith [sq_nonneg δ])
        have hδ_le_y : δ ≤ y t := by
          rw [← sqrt_sq hδ.le]; exact sqrt_le_sqrt (by linarith [sq_nonneg (u t)])
        have hy_sq : y t ^ 2 = u t ^ 2 + δ ^ 2 := sq_sqrt (by positivity)
        have hcross : -(r t * u t ^ 2 + G t * |u t|) ≤ u t * (u' t - σ t * u t) := by
          have h1 : |u t * (u' t - σ t * u t)| ≤ r t * u t ^ 2 + G t * |u t| := by
            rw [abs_mul]
            calc |u t| * |u' t - σ t * u t| ≤ |u t| * (r t * |u t| + G t) :=
                  mul_le_mul_of_nonneg_left hode_t (abs_nonneg _)
              _ = r t * |u t| ^ 2 + G t * |u t| := by ring
              _ = r t * u t ^ 2 + G t * |u t| := by rw [sq_abs]
          linarith [(neg_abs_le (u t * (u' t - σ t * u t)))]
        have hnum : 0 ≤ (r t - σ t) * y t ^ 2 + u t * u' t + G t * y t + σ t * δ * y t := by
          have h1 : u t * u' t = σ t * u t ^ 2 + u t * (u' t - σ t * u t) := by ring
          have h2 : r t * u t ^ 2 ≤ r t * y t ^ 2 :=
            mul_le_mul_of_nonneg_left (by linarith [sq_nonneg δ]) hrt
          have h3 : G t * |u t| ≤ G t * y t := mul_le_mul_of_nonneg_left hu_le_y hGt
          have h4 : σ t * δ ^ 2 ≤ σ t * δ * y t := by
            calc σ t * δ ^ 2 = (σ t * δ) * δ := by ring
              _ ≤ (σ t * δ) * y t := mul_le_mul_of_nonneg_left hδ_le_y (mul_nonneg hσt hδ.le)
              _ = σ t * δ * y t := by ring
          nlinarith [hy_sq]
        have heq : (r t - σ t) * y t + u t * u' t / y t + G t + σ t * δ =
            ((r t - σ t) * y t ^ 2 + u t * u' t + G t * y t + σ t * δ * y t) / y t := by
          field_simp [hyt_pos.ne']
        rw [heq]
        exact div_nonneg hnum hyt_pos.le
    have hFs_le : F s ≤ F s_p := hF_mono (left_mem_Icc.mpr hs_le) (right_mem_Icc.mpr hs_le) hs_le
    have hFs_eq : F s = y s := by
      dsimp only [F, φ, J_fn, R_fn, S_fn]
      simp [intervalIntegral.integral_same]
    have hus_le : |u s| ≤ y s := by
      rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (by linarith [sq_nonneg δ])
    have hysp_le : y s_p ≤ |u s_p| + δ := by
      have h1 : u s_p ^ 2 + δ ^ 2 ≤ (|u s_p| + δ) ^ 2 := by
        rw [add_sq, sq_abs]; nlinarith [abs_nonneg (u s_p)]
      exact (sqrt_le_sqrt h1).trans_eq (sqrt_sq (by positivity))
    have hφsp : φ s_p = exp (∫ w in s..s_p, r w) * exp (-(∫ w in s..s_p, σ w)) := by
      dsimp only [φ]
      rw [hR_eq s_p (right_mem_Icc.mpr hs_le), hS_eq s_p (right_mem_Icc.mpr hs_le), sub_eq_add_neg, exp_add]
    have hJ_le : J_fn s_p ≤ exp (∫ w in s..s_p, r w) *
        ((∫ v in s..s_p, exp (-(∫ w in s..v, σ w)) * G v) +
          δ * (∫ v in s..s_p, exp (-(∫ w in s..v, σ w)) * σ v)) := by
      have hnegS_cont : ContinuousOn (fun v => -(∫ w in s..v, σ w)) I_s :=
        hS_cont.neg.continuousOn.congr fun v hv => by
          show -(∫ w in s..v, σ w) = -S_fn v
          rw [hS_eq v hv]
      have hc1 : ContinuousOn (fun v => exp (-(∫ w in s..v, σ w)) * G v) I_s :=
        (continuous_exp.comp_continuousOn hnegS_cont).mul (hG_cont.mono hsub)
      have hc2 : ContinuousOn (fun v => δ * (exp (-(∫ w in s..v, σ w)) * σ v)) I_s :=
        continuousOn_const.mul ((continuous_exp.comp_continuousOn hnegS_cont).mul (hσ_cont.mono hsub))
      have hsplit_int : exp (∫ w in s..s_p, r w) *
          ((∫ v in s..s_p, exp (-(∫ w in s..v, σ w)) * G v) +
            δ * (∫ v in s..s_p, exp (-(∫ w in s..v, σ w)) * σ v)) =
          ∫ v in s..s_p, exp (∫ w in s..s_p, r w) * (exp (-(∫ w in s..v, σ w)) * (G v + σ v * δ)) := by
        rw [← intervalIntegral.integral_const_mul δ,
          ← intervalIntegral.integral_add (hc1.intervalIntegrable_of_Icc (μ := volume) hs_le)
            (hc2.intervalIntegrable_of_Icc (μ := volume) hs_le),
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun v _ => ?_; ring
      rw [hsplit_int]
      have hcR : ContinuousOn (fun v => exp (∫ w in s..s_p, r w) *
          (exp (-(∫ w in s..v, σ w)) * (G v + σ v * δ))) I_s :=
        continuousOn_const.mul ((continuous_exp.comp_continuousOn hnegS_cont).mul
          ((hG_cont.mono hsub).add ((hσ_cont.mono hsub).mul continuousOn_const)))
      refine intervalIntegral.integral_mono_on hs_le
        (hg_int_cont.intervalIntegrable _ _)
        (hcR.intervalIntegrable_of_Icc (μ := volume) hs_le)
        fun v hv => ?_
      dsimp only [g_int, φ, G_e, σ_e]
      rw [hproj_eq v hv, sub_eq_add_neg, exp_add, hS_eq v hv, ← hR_eq s_p (right_mem_Icc.mpr hs_le)]
      have hfac_nn : 0 ≤ exp (-(∫ w in s..v, σ w)) * (G v + σ v * δ) :=
        mul_nonneg (exp_pos _).le (add_nonneg (hG_nn v (hsub hv)) (mul_nonneg (hσ_nn v (hsub hv)) hδ.le))
      calc exp (R_fn v) * exp (-(∫ w in s..v, σ w)) * (G v + σ v * δ)
          = exp (R_fn v) * (exp (-(∫ w in s..v, σ w)) * (G v + σ v * δ)) := by ring
        _ ≤ exp (R_fn s_p) * (exp (-(∫ w in s..v, σ w)) * (G v + σ v * δ)) :=
            mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hR_le v hv)) hfac_nn
    have hterm1 : φ s_p * y s_p ≤ exp (∫ w in s..s_p, r w) * (exp (-(∫ w in s..s_p, σ w)) * (|u s_p| + δ)) := by
      rw [hφsp, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hysp_le (exp_pos _).le) (exp_pos _).le
    have hFsp_eq : F s_p = φ s_p * y s_p + J_fn s_p := rfl
    linarith [hus_le, hFs_eq, hFs_le, hFsp_eq, hterm1, hJ_le]
  -- Step 2: Send `δ → 0⁺`.
  set C_δ := exp (∫ w in s..s_p, r w) *
    (exp (-(∫ w in s..s_p, σ w)) + ∫ v in s..s_p, exp (-(∫ w in s..v, σ w)) * σ v)
  have hCδ_nn : 0 ≤ C_δ := by
    refine mul_nonneg (exp_pos _).le (add_nonneg (exp_pos _).le ?_)
    exact intervalIntegral.integral_nonneg hs_le fun v hv =>
      mul_nonneg (exp_pos _).le (hσ_nn v (hsub hv))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε / (C_δ + 1)
  have hδ_pos : 0 < δ := div_pos hε (by linarith)
  have hδC : δ * C_δ ≤ ε := by
    have h1 : C_δ / (C_δ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc δ * C_δ = ε * (C_δ / (C_δ + 1)) := by dsimp [δ]; ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left h1 hε.le
      _ = ε := mul_one ε
  linarith [hδ_bound δ hδ_pos]

/-- Weighted backward ODE inequality (no continuity assumption on `u'` or perturbation!):
combining `backward_exp_kernel_ode_ineq` with `weight_backkernel_absorption` gives
`|u s| / wt s ≤ 2 * exp(∫_s^{s_e} r) * (|u s_e| / wt s_e + ∫_s^{s_e} G v / wt v dv)`. -/
lemma weighted_backward_ode_ineq {u u' σ r G wt : ℝ → ℝ} {s_m s_b s_e h δ : ℝ}
    (hmb : s_m ≤ s_b) (hbe : s_b ≤ s_e) (hδ : 0 ≤ δ) (hδ_small : (s_e - s_b) * δ ≤ log 2)
    (hωb_pos : 0 < wt s_b)
    (hω_const : ∀ t ∈ Icc s_m s_b, wt t = wt s_b)
    (hω_exp : ∀ t ∈ Icc s_b s_e, wt t = wt s_b * exp (h * (t - s_b)))
    (hu_deriv : ∀ s ∈ Icc s_m s_e, HasDerivWithinAt u (u' s) (Icc s_m s_e) s)
    (hσ_cont : ContinuousOn σ (Icc s_m s_e))
    (hr_cont : ContinuousOn r (Icc s_m s_e))
    (hG_cont : ContinuousOn G (Icc s_m s_e))
    (hσ_nn : ∀ t ∈ Icc s_m s_e, 0 ≤ σ t)
    (hr_nn : ∀ t ∈ Icc s_m s_e, 0 ≤ r t)
    (hG_nn : ∀ t ∈ Icc s_m s_e, 0 ≤ G t)
    (hode : ∀ s ∈ Icc s_m s_e, |u' s - σ s * u s| ≤ r s * |u s| + G s)
    (hσ_lo : ∀ t ∈ Icc s_b s_e, h - δ ≤ σ t) :
    ∀ s ∈ Icc s_m s_e,
      |u s| / wt s ≤ 2 * exp (∫ w in s..s_e, r w) *
        (|u s_e| / wt s_e + ∫ v in s..s_e, G v / wt v) := by
  have hme : s_m ≤ s_e := hmb.trans hbe
  have hω_pos : ∀ t ∈ Icc s_m s_e, 0 < wt t := fun t ht => by
    rcases le_total t s_b with hle | hge
    · rw [hω_const t ⟨ht.1, hle⟩]; exact hωb_pos
    · rw [hω_exp t ⟨hge, ht.2⟩]; positivity
  have hω_cont : ContinuousOn wt (Icc s_m s_e) := by
    have hformula : EqOn wt (fun t => wt s_b * exp (h * max (t - s_b) 0)) (Icc s_m s_e) := by
      intro t ht; dsimp only
      rcases le_total t s_b with hle | hge
      · rw [hω_const t ⟨ht.1, hle⟩, max_eq_right (by linarith), mul_zero, exp_zero, mul_one]
      · rw [hω_exp t ⟨hge, ht.2⟩, max_eq_left (by linarith)]
    have hc : Continuous (fun t => wt s_b * exp (h * max (t - s_b) 0)) := by fun_prop
    exact hc.continuousOn.congr hformula
  intro s hs
  have hback := backward_exp_kernel_ode_ineq hme hu_deriv hσ_cont hr_cont hG_cont hσ_nn hr_nn hG_nn hode s hs
  have hωs : 0 < wt s := hω_pos s hs
  have hωe : 0 < wt s_e := hω_pos s_e (right_mem_Icc.mpr hme)
  have hσ_nn_mb : ∀ t ∈ Icc s_m s_b, 0 ≤ σ t := fun t ht => hσ_nn t ⟨ht.1, ht.2.trans hbe⟩
  have habs_e : exp (-(∫ w in s..s_e, σ w)) / wt s ≤ 2 / wt s_e := by
    have h := weight_backkernel_absorption hmb hbe hδ hδ_small hωb_pos hω_const hω_exp hσ_cont hσ_nn_mb hσ_lo
      hs (right_mem_Icc.mpr hme) hs.2
    rw [div_le_div_iff₀ hωs hωe]
    rw [div_mul_eq_mul_div, div_le_iff₀ hωs] at h
    linarith
  have hterm1 : exp (-(∫ w in s..s_e, σ w)) * |u s_e| / wt s ≤ 2 * (|u s_e| / wt s_e) := by
    calc exp (-(∫ w in s..s_e, σ w)) * |u s_e| / wt s
        = (exp (-(∫ w in s..s_e, σ w)) / wt s) * |u s_e| := by ring
      _ ≤ (2 / wt s_e) * |u s_e| := mul_le_mul_of_nonneg_right habs_e (abs_nonneg _)
      _ = 2 * (|u s_e| / wt s_e) := by ring
  have hsub : Icc s s_e ⊆ Icc s_m s_e := Icc_subset_Icc hs.1 le_rfl
  have hSig_cont : ContinuousOn (fun v => ∫ w in s..v, σ w) (Icc s s_e) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval'
      ((hσ_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) hs.2)
      (by rw [uIcc_of_le hs.2]; exact left_mem_Icc.mpr hs.2)
    rwa [uIcc_of_le hs.2] at h1
  have hterm2 : (∫ v in s..s_e, exp (-(∫ w in s..v, σ w)) * G v) / wt s ≤
      2 * (∫ v in s..s_e, G v / wt v) := by
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_const_mul]
    have hcL : ContinuousOn (fun v => exp (-(∫ w in s..v, σ w)) * G v / wt s) (Icc s s_e) :=
      ((continuous_exp.comp_continuousOn hSig_cont.neg).mul (hG_cont.mono hsub)).div_const (wt s)
    have hcR : ContinuousOn (fun v => 2 * (G v / wt v)) (Icc s s_e) :=
      continuousOn_const.mul ((hG_cont.mono hsub).div (hω_cont.mono hsub) fun v hv => (hω_pos v (hsub hv)).ne')
    refine intervalIntegral.integral_mono_on hs.2 (hcL.intervalIntegrable_of_Icc (μ := volume) hs.2)
      (hcR.intervalIntegrable_of_Icc (μ := volume) hs.2) fun v hv => ?_
    have hωv : 0 < wt v := hω_pos v (hsub hv)
    have habs_v : exp (-(∫ w in s..v, σ w)) / wt s ≤ 2 / wt v := by
      have h := weight_backkernel_absorption hmb hbe hδ hδ_small hωb_pos hω_const hω_exp hσ_cont hσ_nn_mb hσ_lo
        hs (hsub hv) hv.1
      rw [div_le_div_iff₀ hωs hωv]
      rw [div_mul_eq_mul_div, div_le_iff₀ hωs] at h
      linarith
    calc exp (-(∫ w in s..v, σ w)) * G v / wt s
        = (exp (-(∫ w in s..v, σ w)) / wt s) * G v := by ring
      _ ≤ (2 / wt v) * G v := mul_le_mul_of_nonneg_right habs_v (hG_nn v (hsub hv))
      _ = 2 * (G v / wt v) := by ring
  calc |u s| / wt s
      ≤ exp (∫ w in s..s_e, r w) *
          (exp (-(∫ w in s..s_e, σ w)) * |u s_e| + ∫ v in s..s_e, exp (-(∫ w in s..v, σ w)) * G v) / wt s :=
        div_le_div_of_nonneg_right hback hωs.le
    _ = exp (∫ w in s..s_e, r w) *
          (exp (-(∫ w in s..s_e, σ w)) * |u s_e| / wt s +
            (∫ v in s..s_e, exp (-(∫ w in s..v, σ w)) * G v) / wt s) := by ring
    _ ≤ exp (∫ w in s..s_e, r w) * (2 * (|u s_e| / wt s_e) + 2 * (∫ v in s..s_e, G v / wt v)) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (exp_pos _).le
    _ = 2 * exp (∫ w in s..s_e, r w) * (|u s_e| / wt s_e + ∫ v in s..s_e, G v / wt v) := by ring

/-- Continuity of the critical triple and adiabatic cost functions on `Icc s_m s_p` where `Δ < 0`. -/
lemma continuousOn_crit_aux {S : Shear} {c C s_m s_p cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_m s_p cr Cr)
    (hΔ : ∀ t ∈ Icc s_m s_p, S.Delta (M.κ t) (M.B t) < 0) :
    ContinuousOn (critZExt S M) (Icc s_m s_p) ∧
    ContinuousOn (critQExt hS M) (Icc s_m s_p) ∧
    ContinuousOn (critPExt hS M) (Icc s_m s_p) ∧
    ContinuousOn (critSigma S M) (Icc s_m s_p) ∧
    ContinuousOn (critBe hS M) (Icc s_m s_p) ∧
    ContinuousOn (critBo hS M) (Icc s_m s_p) := by
  have hCr : 0 ≤ max Cr 0 := le_max_right _ _
  let M' : SmoothMode s_m s_p cr (max Cr 0) :=
    { M with
      hcrCr := M.hcrCr.trans (le_max_left _ _)
      dB_hi := fun t ht => (M.dB_hi t ht).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (M.η_pos t ht).le) (M.B_nn ht)) }
  obtain ⟨_, _, _, _, hbasis⟩ := adiabatic_basis_derivs hS hCr
  have hcz : ContinuousOn (critZExt S M) (Icc s_m s_p) := fun t ht => by
    obtain ⟨z', _, _, hdz, _⟩ := hbasis M' ht (hΔ t ht)
    exact hdz.continuousAt.continuousWithinAt
  have hcq : ContinuousOn (critQExt hS M) (Icc s_m s_p) := fun t ht => by
    obtain ⟨_, q', _, _, hdq, _⟩ := hbasis M' ht (hΔ t ht)
    exact hdq.continuousAt.continuousWithinAt
  have hcp : ContinuousOn (critPExt hS M) (Icc s_m s_p) := fun t ht => by
    obtain ⟨_, _, P', _, _, hdP, _⟩ := hbasis M' ht (hΔ t ht)
    exact hdP.continuousAt.continuousWithinAt
  have hcσ : ContinuousOn (critSigma S M) (Icc s_m s_p) :=
    M.κ_cont.mul (hcz.congr fun t ht => by dsimp only [critZExt]; rw [M.κExt_eq ht, M.BExt_eq ht])
  have hcbe : ContinuousOn (critBe hS M) (Icc s_m s_p) :=
    hcq.inner ((continuousOn_opBe hS M).clm_apply hcq)
  have hcbo : ContinuousOn (critBo hS M) (Icc s_m s_p) :=
    hcp.inner ((continuousOn_opBo hS M).clm_apply hcp)
  exact ⟨hcz, hcq, hcp, hcσ, hcbe, hcbo⟩

/-- Pointwise and integral bounds on `critBe` and `critBo` (`sqg.tex` `(e:bcost)`, l.1717–1720). -/
lemma crit_cost_bounds {S : Shear} {c C cr Cr : ℝ} (hS : GoodShear S c C) (hCr : 0 ≤ Cr) :
    ∃ C_be C_K : ℝ, 0 < C_be ∧ 0 ≤ C_K ∧
      ∀ {s_m s_p : ℝ} (M : SmoothMode s_m s_p cr Cr),
        (∀ t ∈ Icc s_m s_p, S.Delta (M.κ t) (M.B t) < 0) →
        (∀ t ∈ Icc s_m s_p,
          0 ≤ critBe hS M t ∧
          critBe hS M t ≤ (C_be / min 1 |S.Delta (M.κ t) (M.B t)|) * M.η t ∧
          0 ≤ critBo hS M t ∧
          critBo hS M t ≤ C_K * M.η t) ∧
        (∀ {Q A : ℝ}, s_m ≤ s_p → 1 ≤ Q → 0 ≤ A →
          Q ^ (-A) ≤ critZExt S M s_m → critZExt S M s_p ≤ Q ^ A →
          ∫ t in s_m..s_p, (M.η t + critBe hS M t + critBo hS M t) ≤
            (1 + 2 * C_K) * (∫ t in s_m..s_p, M.η t) + 4 * A * log Q) := by
  obtain ⟨C_D, C_K, hCD_nn, hCK_nn, hdec⟩ := opDK_decreasing_bounds hS hCr
  obtain ⟨_, C_z, _, hCz_pos, hz_bds⟩ := crit_z_norm_bounds hS
  obtain ⟨_, _, _, _, hbasis⟩ := adiabatic_basis_derivs hS hCr
  set C_be : ℝ := C_D * C_z ^ 2 + 1
  have hCbe_pos : 0 < C_be := by positivity
  refine ⟨C_be, C_K, hCbe_pos, hCK_nn, fun {s_m s_p} M hΔ => ?_⟩
  have hpt : ∀ t ∈ Icc s_m s_p,
      0 ≤ critBe hS M t ∧
      critBe hS M t ≤ (C_be / min 1 |S.Delta (M.κ t) (M.B t)|) * M.η t ∧
      0 ≤ critBo hS M t ∧
      critBo hS M t ≤ C_K * M.η t := by
    intro t ht
    have hκ := M.κ_pos t ht
    have hB := M.B_nn ht
    have hΔt := hΔ t ht
    have hη := (M.η_pos t ht).le
    have h1B : 0 < 1 + M.B t := by linarith
    have hΔ_pos : 0 < |S.Delta (M.κ t) (M.B t)| := abs_pos.2 hΔt.ne
    have hmin_pos : 0 < min 1 |S.Delta (M.κ t) (M.B t)| := lt_min zero_lt_one hΔ_pos
    have hdec_q := (hdec hκ hB hη (M.dB_nn ht) (M.dB_hi t ht) (critQExt hS M t)).1
    have hdec_P := (hdec hκ hB hη (M.dB_nn ht) (M.dB_hi t ht) (critPExt hS M t)).2
    have htr := crit_triple_props hS hκ hB hΔt
    have hq_bd := (hz_bds hκ hB hΔt).2.2.2.2.1
    have hq_sq : ‖critQExt hS M t‖ ^ 2 ≤ C_z ^ 2 / ((1 + M.B t) * min 1 |S.Delta (M.κ t) (M.B t)|) := by
      have h1 : ‖critQExt hS M t‖ ≤ C_z / √((1 + M.B t) * min 1 |S.Delta (M.κ t) (M.B t)|) := by
        simpa [critQExt, M.κExt_eq ht, M.BExt_eq ht] using hq_bd
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rwa [div_pow, sq_sqrt (mul_pos h1B hmin_pos).le] at h2
    have hbe_le : critBe hS M t ≤ (C_be / min 1 |S.Delta (M.κ t) (M.B t)|) * M.η t := by
      have h1 : critBe hS M t ≤ C_D * M.η t * (1 + M.B t) * ‖critQExt hS M t‖ ^ 2 := hdec_q.2
      have h2 : C_D * M.η t * (1 + M.B t) * (C_z ^ 2 / ((1 + M.B t) * min 1 |S.Delta (M.κ t) (M.B t)|)) =
          (C_D * C_z ^ 2 / min 1 |S.Delta (M.κ t) (M.B t)|) * M.η t := by
        field_simp [h1B.ne', hmin_pos.ne']
      calc critBe hS M t ≤ C_D * M.η t * (1 + M.B t) * ‖critQExt hS M t‖ ^ 2 := h1
        _ ≤ C_D * M.η t * (1 + M.B t) * (C_z ^ 2 / ((1 + M.B t) * min 1 |S.Delta (M.κ t) (M.B t)|)) :=
            mul_le_mul_of_nonneg_left hq_sq (by positivity)
        _ = (C_D * C_z ^ 2 / min 1 |S.Delta (M.κ t) (M.B t)|) * M.η t := h2
        _ ≤ (C_be / min 1 |S.Delta (M.κ t) (M.B t)|) * M.η t := by
            refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hmin_pos.le) hη
            dsimp [C_be]; linarith
    have hbo_le : critBo hS M t ≤ C_K * M.η t := by
      have hKP : ⟪critPExt hS M t, opKCLM hS hκ hB (critPExt hS M t)⟫ = 1 := by
        simpa [critPExt, M.κExt_eq ht, M.BExt_eq ht] using htr.2.2.2.2.2.1
      have h1 := hdec_P.2
      rw [hKP, mul_one] at h1
      exact h1
    exact ⟨hdec_q.1, hbe_le, hdec_P.1, hbo_le⟩
  refine ⟨hpt, fun {Q A} hs hQ hA hz_lo hz_hi => ?_⟩
  have hcont := continuousOn_crit_aux hS M hΔ
  have hz_pos : ∀ t ∈ Icc s_m s_p, 0 < critZExt S M t := fun t ht => by
    have h := (crit_triple_props hS (M.κ_pos t ht) (M.B_nn ht) (hΔ t ht)).1
    simpa [critZExt, M.κExt_eq ht, M.BExt_eq ht] using h
  -- Extract pointwise `z'` via `Classical.choose` from `adiabatic_basis_derivs`
  have hz_ex : ∀ t ∈ Icc s_m s_p, ∃ z' : ℝ,
      HasDerivWithinAt (critZExt S M) z' (Icc s_m s_p) t ∧
      z' / critZExt S M t = (critBe hS M t - critBo hS M t) / 2 := fun t ht => by
    obtain ⟨z', _, _, hdz, _, _, _, _, _, _, hlog, _⟩ := hbasis M ht (hΔ t ht)
    exact ⟨z', hdz.hasDerivWithinAt, hlog⟩
  let z'fn : ℝ → ℝ := fun t => if ht : t ∈ Icc s_m s_p then (hz_ex t ht).choose else 0
  have hz_deriv : ∀ t ∈ Icc s_m s_p, HasDerivWithinAt (critZExt S M) (z'fn t) (Icc s_m s_p) t := fun t ht => by
    dsimp only [z'fn]; rw [dite_eq_left_of_eq_true (eq_true ht)]; exact (hz_ex t ht).choose_spec.1
  have hlog_eq : ∀ t ∈ Icc s_m s_p, z'fn t / critZExt S M t = (critBe hS M t - critBo hS M t) / 2 := fun t ht => by
    dsimp only [z'fn]; rw [dite_eq_left_of_eq_true (eq_true ht)]; exact (hz_ex t ht).choose_spec.2
  exact integral_bcost hs hQ hA hz_pos hz_deriv hz_lo hz_hi hlog_eq M.η_cont hcont.2.2.2.2.1 hcont.2.2.2.2.2
    fun t ht => (hpt t ht).2.2.2

/-- Norm recovery from adiabatic coordinates (`sqg.tex` §9.4, `(e:permode)` & `(e:alignmode)`):
recovers both the misalignment norm `‖v - u₊(v) • (q, P)‖` from `√(E_Y(v))` alone, and `‖v‖` from
`|u₊(v)| + √(E_Y(v))`, with explicit factor `C_norm / (min 1 κ * √((1 + B) * min 1 |Δ|))`. -/
lemma adiab_norm_recovery {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ C_norm : ℝ, 0 < C_norm ∧
      ∀ {s_m s_p cr Cr : ℝ} (M : SmoothMode s_m s_p cr Cr) {t : ℝ},
        t ∈ Icc s_m s_p → S.Delta (M.κ t) (M.B t) < 0 →
        ∀ v : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi,
          ‖v - adiabUp hS M t v • (critQExt hS M t, critPExt hS M t)‖ ≤
            (C_norm / (min 1 (M.κ t) * √((1 + M.B t) * min 1 |S.Delta (M.κ t) (M.B t)|))) *
              √(adiabEY hS M t v) ∧
          ‖v‖ ≤
            (C_norm / (min 1 (M.κ t) * √((1 + M.B t) * min 1 |S.Delta (M.κ t) (M.B t)|))) *
              (|adiabUp hS M t v| + √(adiabEY hS M t v)) := by
  obtain ⟨c_c, _, hcc_pos, _, hcomp⟩ := crit_complement_bounds hS
  obtain ⟨_, C_z, _, hCz_pos, hz_bds⟩ := crit_z_norm_bounds hS
  set C_norm : ℝ := 2 * (C_z + 1 / √c_c)
  have hCn_pos : 0 < C_norm := by positivity
  refine ⟨C_norm, hCn_pos, fun {s_m s_p cr Cr} M {t} ht hΔt v => ?_⟩
  have hκ := M.κ_pos t ht
  have hB := M.B_nn ht
  have h1B : 0 < 1 + M.B t := by linarith
  have hminκ_pos : 0 < min 1 (M.κ t) := lt_min zero_lt_one hκ
  have hminκ_le1 : min 1 (M.κ t) ≤ 1 := min_le_left _ _
  have hΔ_pos : 0 < |S.Delta (M.κ t) (M.B t)| := abs_pos.2 hΔt.ne
  have hminΔ_pos : 0 < min 1 |S.Delta (M.κ t) (M.B t)| := lt_min zero_lt_one hΔ_pos
  have hminΔ_le1 : min 1 |S.Delta (M.κ t) (M.B t)| ≤ 1 := min_le_left _ _
  have hsqΔ_le1 : √(min 1 |S.Delta (M.κ t) (M.B t)|) ≤ 1 :=
    (sqrt_le_sqrt hminΔ_le1).trans (by rw [sqrt_one])
  set denom := min 1 (M.κ t) * √((1 + M.B t) * min 1 |S.Delta (M.κ t) (M.B t)|)
  have hden_pos : 0 < denom := by positivity
  have hprops := adiab_coord_props hS M ht hΔt
  have hcomp_t := hcomp hκ hB hΔt
  have hz_t := hz_bds hκ hB hΔt
  set q := critQExt hS M t
  set P := critPExt hS M t
  set up := adiabUp hS M t v
  set um := adiabUm hS M t v
  set ec := adiabEcVec hS M t v
  set fc := adiabFcVec hS M t v
  set EY := adiabEY hS M t v
  have hEY_nn : 0 ≤ EY := (hprops.2.2.1 v).2
  have hEc_nn : 0 ≤ adiabEc hS M t v := (hprops.2.2.1 v).1
  have hum_le : |um| ≤ √EY := by
    rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (by linarith [show EY = um ^ 2 + adiabEc hS M t v from rfl])
  have hq_le : ‖q‖ ≤ C_z / denom := by
    have h1 : ‖q‖ ≤ C_z / √((1 + M.B t) * min 1 |S.Delta (M.κ t) (M.B t)|) := by
      simpa [q, critQExt, M.κExt_eq ht, M.BExt_eq ht] using hz_t.2.2.2.2.1
    refine h1.trans (div_le_div_of_nonneg_left hCz_pos.le hden_pos ?_)
    exact mul_le_of_le_one_left (sqrt_nonneg _) hminκ_le1
  have hP_le : ‖P‖ ≤ C_z / denom := by
    have h1 : ‖P‖ ≤ C_z / (min 1 (M.κ t) * √(1 + M.B t)) := by
      simpa [P, critPExt, M.κExt_eq ht, M.BExt_eq ht] using hz_t.2.2.2.2.2
    refine h1.trans (div_le_div_of_nonneg_left hCz_pos.le hden_pos ?_)
    dsimp [denom]
    rw [sqrt_mul h1B.le, ← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) hsqΔ_le1
  have hden_le_1B : denom ≤ √(1 + M.B t) := by
    dsimp [denom]
    calc min 1 (M.κ t) * √((1 + M.B t) * min 1 |S.Delta (M.κ t) (M.B t)|)
        ≤ 1 * √((1 + M.B t) * 1) :=
          mul_le_mul hminκ_le1 (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hminΔ_le1 h1B.le))
            (sqrt_nonneg _) zero_le_one
      _ = √(1 + M.B t) := by rw [one_mul, mul_one]
  have hD_ec_ge : c_c * (1 + M.B t) * ‖ec‖ ^ 2 ≤ ⟪ec, opDExt hS M t ec⟫ := by
    have hP_ec : ⟪ec, pOfL2 hS (M.κ t) (M.B t)⟫ = 0 := by
      simpa [P, critPExt, M.κExt_eq ht, M.BExt_eq ht] using (hprops.1 v).1
    have h' := (hcomp_t.1 ec hP_ec).1
    simpa [opDExt, M.κExt_eq ht, M.BExt_eq ht, dite_eq_left_of_eq_true (eq_true (And.intro hκ hB))] using h'
  have hK_fc_ge : c_c * (1 + M.B t) * ‖fc‖ ^ 2 ≤ ⟪fc, opKExt hS M t fc⟫ := by
    have hq_fc : ⟪fc, qOfL2 hS (M.κ t) (M.B t)⟫ = 0 := by
      simpa [q, critQExt, M.κExt_eq ht, M.BExt_eq ht] using (hprops.1 v).2
    have h' := (hcomp_t.2 fc hq_fc).1
    simpa [opKExt, M.κExt_eq ht, M.BExt_eq ht, dite_eq_left_of_eq_true (eq_true (And.intro hκ hB))] using h'
  have hec_le : ‖ec‖ ≤ (1 / √c_c) / denom * √EY := by
    have h2 : ⟪ec, opDExt hS M t ec⟫ ≤ EY := by
      have hK_nn : 0 ≤ ⟪fc, opKExt hS M t fc⟫ := le_trans (by positivity) hK_fc_ge
      linarith [show EY = um ^ 2 + adiabEc hS M t v from rfl,
        show adiabEc hS M t v = ⟪ec, opDExt hS M t ec⟫ + ⟪fc, opKExt hS M t fc⟫ from rfl, sq_nonneg um]
    have h3 : ‖ec‖ ≤ √EY / √(c_c * (1 + M.B t)) := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [div_pow, sq_sqrt hEY_nn, sq_sqrt (mul_pos hcc_pos h1B).le, le_div_iff₀ (mul_pos hcc_pos h1B)]
      linarith
    calc ‖ec‖ ≤ √EY / (√c_c * √(1 + M.B t)) := by rwa [sqrt_mul hcc_pos.le] at h3
      _ = (1 / √c_c) / √(1 + M.B t) * √EY := by ring
      _ ≤ (1 / √c_c) / denom * √EY :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le_1B) (sqrt_nonneg _)
  have hfc_le : ‖fc‖ ≤ (1 / √c_c) / denom * √EY := by
    have h2 : ⟪fc, opKExt hS M t fc⟫ ≤ EY := by
      have hD_nn : 0 ≤ ⟪ec, opDExt hS M t ec⟫ := le_trans (by positivity) hD_ec_ge
      linarith [show EY = um ^ 2 + adiabEc hS M t v from rfl,
        show adiabEc hS M t v = ⟪ec, opDExt hS M t ec⟫ + ⟪fc, opKExt hS M t fc⟫ from rfl, sq_nonneg um]
    have h3 : ‖fc‖ ≤ √EY / √(c_c * (1 + M.B t)) := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [div_pow, sq_sqrt hEY_nn, sq_sqrt (mul_pos hcc_pos h1B).le, le_div_iff₀ (mul_pos hcc_pos h1B)]
      linarith
    calc ‖fc‖ ≤ √EY / (√c_c * √(1 + M.B t)) := by rwa [sqrt_mul hcc_pos.le] at h3
      _ = (1 / √c_c) / √(1 + M.B t) * √EY := by ring
      _ ≤ (1 / √c_c) / denom * √EY :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le_1B) (sqrt_nonneg _)
  have hv1_sub : v.1 - up • q = um • q + ec := by
    have hx1 : adiabX1 hS M t v = up + um := by dsimp [up, um, adiabUp, adiabUm]; ring
    change v.1 - up • q = um • q + (v.1 - adiabX1 hS M t v • q)
    rw [hx1]; module
  have hv2_sub : v.2 - up • P = (-um) • P + fc := by
    have hx2 : adiabX2 hS M t v = up - um := by dsimp [up, um, adiabUp, adiabUm]; ring
    change v.2 - up • P = (-um) • P + (v.2 - adiabX2 hS M t v • P)
    rw [hx2]; module
  have hsub1 : ‖v.1 - up • q‖ ≤ (C_z + 1 / √c_c) / denom * √EY := by
    calc ‖v.1 - up • q‖ = ‖um • q + ec‖ := by rw [hv1_sub]
      _ ≤ ‖um • q‖ + ‖ec‖ := norm_add_le _ _
      _ = |um| * ‖q‖ + ‖ec‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ √EY * (C_z / denom) + (1 / √c_c) / denom * √EY :=
          add_le_add (mul_le_mul hum_le hq_le (norm_nonneg _) (sqrt_nonneg _)) hec_le
      _ = (C_z + 1 / √c_c) / denom * √EY := by ring
  have hsub2 : ‖v.2 - up • P‖ ≤ (C_z + 1 / √c_c) / denom * √EY := by
    calc ‖v.2 - up • P‖ = ‖(-um) • P + fc‖ := by rw [hv2_sub]
      _ ≤ ‖(-um) • P‖ + ‖fc‖ := norm_add_le _ _
      _ = |um| * ‖P‖ + ‖fc‖ := by rw [norm_smul, Real.norm_eq_abs, abs_neg]
      _ ≤ √EY * (C_z / denom) + (1 / √c_c) / denom * √EY :=
          add_le_add (mul_le_mul hum_le hP_le (norm_nonneg _) (sqrt_nonneg _)) hfc_le
      _ = (C_z + 1 / √c_c) / denom * √EY := by ring
  have hmis : ‖v - up • (q, P)‖ ≤ (C_norm / denom) * √EY := by
    have hle : ‖v - up • (q, P)‖ ≤ (C_z + 1 / √c_c) / denom * √EY := by
      rw [Prod.norm_def]
      exact max_le hsub1 hsub2
    refine hle.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hden_pos.le) (sqrt_nonneg _))
    dsimp [C_norm]; linarith [hCz_pos, sqrt_pos.2 hcc_pos]
  refine ⟨hmis, ?_⟩
  have hqP_norm : ‖(q, P)‖ ≤ C_z / denom := by
    rw [Prod.norm_def]; exact max_le hq_le hP_le
  have h1 : ‖v‖ ≤ ‖v - up • (q, P)‖ + |up| * ‖(q, P)‖ := by
    have := norm_add_le (v - up • (q, P)) (up • (q, P))
    rw [sub_add_cancel, norm_smul, Real.norm_eq_abs] at this
    exact this
  have h2 : |up| * ‖(q, P)‖ ≤ (C_norm / denom) * |up| := by
    calc |up| * ‖(q, P)‖ ≤ |up| * (C_z / denom) := mul_le_mul_of_nonneg_left hqP_norm (abs_nonneg _)
      _ ≤ |up| * (C_norm / denom) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hden_pos.le) (abs_nonneg _)
          dsimp [C_norm]; linarith [hCz_pos, one_div_pos.2 (sqrt_pos.2 hcc_pos)]
      _ = (C_norm / denom) * |up| := by ring
  linarith

/-- Forward adiabatic energy bound on ANY interval `[s_m, s_p]` where `Δ < 0` (NO `σ ≥ 100 ℰ`
assumption needed! Used on `[s_+, s']` in `sqg.tex` §9.4 l.1765):
`√(u₊(s)² + E_Y(s)) ≤ exp(∫_{s_m}^s (σ + 2 ℰ)) * (√(u₊(s_m)² + E_Y(s_m)) + ∫_{s_m}^s √(u₊(g)² + E_Y(g)))`. -/
lemma pair_adiabatic_forward_bound {S : Shear} {c C cr Cr : ℝ} (hS : GoodShear S c C) (hCr : 0 ≤ Cr) :
    ∃ C_E C_src : ℝ, 0 < C_E ∧ 0 < C_src ∧
      ∀ {s_m s_p : ℝ} (_hs : s_m ≤ s_p) (M : SmoothMode s_m s_p cr Cr),
        (∀ t ∈ Icc s_m s_p, S.Delta (M.κ t) (M.B t) < 0) →
        ∀ {ef g : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi},
          ContinuousOn g (Icc s_m s_p) →
          (∀ t ∈ Icc s_m s_p, HasDerivWithinAt ef
            (pairOp (M.κ t) (opDExt hS M t) (opKExt hS M t) (ef t) + g t) (Icc s_m s_p) t) →
          let ℰ : ℝ → ℝ := fun τ => C_E * (M.η τ + critBe hS M τ + critBo hS M τ)
          let F_src : ℝ → ℝ := fun τ => C_src * √((1 + M.B τ) * ellRaw (M.κ τ)) * ‖g τ‖
          ∀ s ∈ Icc s_m s_p,
            √(adiabUp hS M s (ef s) ^ 2 + adiabEY hS M s (ef s)) ≤
              exp (∫ w in s_m..s, (critSigma S M w + 2 * ℰ w)) *
                (√(adiabUp hS M s_m (ef s_m) ^ 2 + adiabEY hS M s_m (ef s_m)) +
                  ∫ w in s_m..s, F_src w) := by
  obtain ⟨C_E, hCE_pos, hderiv⟩ := pair_adiabatic_energy_derivs hS hCr
  obtain ⟨C_s, hCs_pos, hsrc⟩ := adiab_source_norm_bounds hS
  refine ⟨C_E, 2 * C_s, hCE_pos, by positivity, fun {s_m s_p} hs M hΔ {ef g} hg_cont hef_d => ?_⟩
  dsimp only
  let I := Icc s_m s_p
  let ℰ : ℝ → ℝ := fun τ => C_E * (M.η τ + critBe hS M τ + critBo hS M τ)
  let F_src : ℝ → ℝ := fun τ => (2 * C_s) * √((1 + M.B τ) * ellRaw (M.κ τ)) * ‖g τ‖
  let Etot : ℝ → ℝ := fun τ => adiabUp hS M τ (ef τ) ^ 2 + adiabEY hS M τ (ef τ)
  have hcont_c := continuousOn_crit_aux hS M hΔ
  have hℰ_cont : ContinuousOn ℰ I :=
    continuousOn_const.mul ((M.η_cont.add hcont_c.2.2.2.2.1).add hcont_c.2.2.2.2.2)
  have hF_cont : ContinuousOn F_src I := by
    refine (continuousOn_const.mul (continuous_sqrt.comp_continuousOn ?_)).mul hg_cont.norm
    exact (continuousOn_const.add M.B_cont).mul (continuousOn_ellRaw_κ M)
  have hr_cont : ContinuousOn (fun w => critSigma S M w + 2 * ℰ w) I :=
    hcont_c.2.2.2.1.add (continuousOn_const.mul hℰ_cont)
  have hEtot_nn : ∀ t ∈ I, 0 ≤ Etot t := fun t ht =>
    add_nonneg (sq_nonneg _) (((adiab_coord_props hS M ht (hΔ t ht)).2.2.1 (ef t)).2)
  have hσ_nn : ∀ t ∈ I, 0 ≤ critSigma S M t := fun t ht => by
    have h1 := (crit_triple_props hS (M.κ_pos t ht) (M.B_nn ht) (hΔ t ht)).1
    exact mul_nonneg (M.κ_pos t ht).le h1.le
  have hℰ_nn : ∀ t ∈ I, 0 ≤ ℰ t := fun t ht => by
    obtain ⟨_, _, _, _, hd⟩ := opDK_decreasing_bounds hS hCr
    have hbe_nn : 0 ≤ critBe hS M t :=
      (hd (M.κ_pos t ht) (M.B_nn ht) (M.η_pos t ht).le (M.dB_nn ht) (M.dB_hi t ht) (critQExt hS M t)).1.1
    have hbo_nn : 0 ≤ critBo hS M t :=
      (hd (M.κ_pos t ht) (M.B_nn ht) (M.η_pos t ht).le (M.dB_nn ht) (M.dB_hi t ht) (critPExt hS M t)).2.1
    exact mul_nonneg hCE_pos.le (by linarith [(M.η_pos t ht).le])
  have hF_nn : ∀ t ∈ I, 0 ≤ F_src t := fun t _ => by positivity
  have hEtot_deriv : ∀ t ∈ I, ∃ E' : ℝ, HasDerivWithinAt Etot E' I t ∧
      E' ≤ 2 * (critSigma S M t + 2 * ℰ t) * Etot t + 2 * F_src t * √(Etot t) := by
    intro t ht
    obtain ⟨q', P', hstep⟩ := hderiv M hΔ t ht
    obtain ⟨hdup, hbeo_le, hβY_le, EY', hdEY, hEY'_le⟩ := hstep ef g (hef_d t ht)
    set up := adiabUp hS M t (ef t)
    set EY := adiabEY hS M t (ef t)
    have hEY_nn : 0 ≤ EY := ((adiab_coord_props hS M ht (hΔ t ht)).2.2.1 (ef t)).2
    have hup_le : |up| ≤ √(Etot t) := by
      rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (by linarith [show Etot t = up ^ 2 + EY from rfl])
    have hEY_le : √EY ≤ √(Etot t) := sqrt_le_sqrt (by linarith [show Etot t = up ^ 2 + EY from rfl, sq_nonneg up])
    have hsrc_t := hsrc M ht (hΔ t ht) (g t)
    set s_g := C_s * √((1 + M.B t) * ellRaw (M.κ t)) * ‖g t‖
    have hsg_nn : 0 ≤ s_g := by positivity
    have hF_eq : F_src t = 2 * s_g := by dsimp [F_src, s_g]; ring
    set up' := critSigma S M t * up + (critBe hS M t - critBo hS M t) / 4 * up +
      adiabBetaY hS M t q' P' (ef t) + adiabUp hS M t (g t)
    refine ⟨2 * up * up' + EY', ?_, ?_⟩
    · have h1 := (hdup.pow 2).add hdEY
      refine h1.congr_deriv ?_; ring
    · have h1 : 2 * up * up' ≤ 2 * critSigma S M t * up ^ 2 + ℰ t * up ^ 2 +
          2 * ℰ t * |up| * √EY + 2 * s_g * |up| := by
        have ha : 2 * up * ((critBe hS M t - critBo hS M t) / 4 * up) ≤ ℰ t * up ^ 2 := by
          have := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hbeo_le) (sq_nonneg up)
          linarith
        have hb : 2 * up * adiabBetaY hS M t q' P' (ef t) ≤ 2 * ℰ t * |up| * √EY := by
          have hmul : up * adiabBetaY hS M t q' P' (ef t) ≤ |up| * (ℰ t * √EY) :=
            (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hβY_le (abs_nonneg _))
          linarith
        have hc : 2 * up * adiabUp hS M t (g t) ≤ 2 * s_g * |up| := by
          have hmul : up * adiabUp hS M t (g t) ≤ |up| * s_g :=
            (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hsrc_t.1 (abs_nonneg _))
          linarith
        have hexp : 2 * up * up' = 2 * critSigma S M t * up ^ 2 +
            2 * up * ((critBe hS M t - critBo hS M t) / 4 * up) +
            2 * up * adiabBetaY hS M t q' P' (ef t) + 2 * up * adiabUp hS M t (g t) := by
          dsimp only [up']; ring
        linarith
      have h2 : 2 * √(adiabEY hS M t (g t)) * √EY ≤ 2 * s_g * √(Etot t) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsrc_t.2 two_pos.le) hEY_le (sqrt_nonneg _) (by positivity)
      have h3 : 2 * s_g * |up| ≤ 2 * s_g * √(Etot t) := mul_le_mul_of_nonneg_left hup_le (by positivity)
      have h4 : 2 * |up| * √EY ≤ up ^ 2 + EY := by
        have := sq_nonneg (|up| - √EY)
        rw [sub_sq, sq_abs, sq_sqrt hEY_nn] at this; linarith
      have h5 : ℰ t * (up ^ 2 + 4 * |up| * √EY + 2 * EY) ≤ 4 * ℰ t * Etot t := by
        have hEt : Etot t = up ^ 2 + EY := rfl
        have h' : up ^ 2 + 4 * |up| * √EY + 2 * EY ≤ 4 * Etot t := by linarith [sq_nonneg up]
        exact (mul_le_mul_of_nonneg_left h' (hℰ_nn t ht)).trans_eq (by ring)
      have h6 : 2 * critSigma S M t * up ^ 2 ≤ 2 * critSigma S M t * Etot t :=
        mul_le_mul_of_nonneg_left (by linarith [show Etot t = up ^ 2 + EY from rfl]) (by linarith [hσ_nn t ht])
      have h7 : 2 * ℰ t * (|up| + √EY) * √EY = 2 * ℰ t * |up| * √EY + 2 * ℰ t * EY := by
        calc 2 * ℰ t * (|up| + √EY) * √EY = 2 * ℰ t * |up| * √EY + 2 * ℰ t * (√EY * √EY) := by ring
          _ = 2 * ℰ t * |up| * √EY + 2 * ℰ t * EY := by rw [mul_self_sqrt hEY_nn]
      rw [hF_eq]
      linarith [hEY'_le]
  -- Regularize `y_δ(t) = √(Etot t + δ²)` and apply `forward_gronwall_ode`, then send `δ → 0⁺`!
  intro s hs_m
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set E_exp := exp (∫ w in s_m..s, (critSigma S M w + 2 * ℰ w))
  have hEexp_pos : 0 < E_exp := exp_pos _
  set δ := ε / (E_exp + 1)
  have hδ_pos : 0 < δ := div_pos hε (by linarith)
  let y : ℝ → ℝ := fun t => √(Etot t + δ ^ 2)
  let y' : ℝ → ℝ := fun t =>
    if ht : t ∈ I then (hEtot_deriv t ht).choose / (2 * y t) else 0
  have hy_deriv : ∀ t ∈ I, HasDerivWithinAt y (y' t) I t := fun t ht => by
    dsimp only [y']
    rw [dite_eq_left_of_eq_true (eq_true ht)]
    have hpos : 0 < Etot t + δ ^ 2 := by linarith [hEtot_nn t ht, sq_pos_of_pos hδ_pos]
    have h1 := ((hEtot_deriv t ht).choose_spec.1.add_const (δ ^ 2)).sqrt hpos.ne'
    refine h1.congr_deriv ?_; dsimp only [y]
  have hy_ode : ∀ t ∈ I, y' t ≤ (critSigma S M t + 2 * ℰ t) * y t + F_src t := fun t ht => by
    dsimp only [y']
    rw [dite_eq_left_of_eq_true (eq_true ht)]
    have hy_pos : 0 < y t := sqrt_pos.2 (by linarith [hEtot_nn t ht, sq_pos_of_pos hδ_pos])
    rw [div_le_iff₀ (mul_pos two_pos hy_pos)]
    have h1 := (hEtot_deriv t ht).choose_spec.2
    have hsq_le : √(Etot t) ≤ y t := sqrt_le_sqrt (by linarith [sq_nonneg δ])
    have hE_le : Etot t ≤ y t ^ 2 := by
      rw [sq_sqrt (by linarith [hEtot_nn t ht, sq_nonneg δ])]; linarith [sq_nonneg δ]
    have hr_nn : 0 ≤ critSigma S M t + 2 * ℰ t := add_nonneg (hσ_nn t ht) (by linarith [hℰ_nn t ht])
    have h2 : 2 * (critSigma S M t + 2 * ℰ t) * Etot t ≤ 2 * (critSigma S M t + 2 * ℰ t) * y t ^ 2 :=
      mul_le_mul_of_nonneg_left hE_le (by linarith)
    have h3 : 2 * F_src t * √(Etot t) ≤ 2 * F_src t * y t :=
      mul_le_mul_of_nonneg_left hsq_le (by linarith [hF_nn t ht])
    nlinarith
  have hgron := forward_gronwall_ode hs hy_deriv hr_cont hF_cont
    (fun t ht => add_nonneg (hσ_nn t ht) (by linarith [hℰ_nn t ht])) hF_nn hy_ode s hs_m
  have hle1 : √(Etot s) ≤ y s := sqrt_le_sqrt (by linarith [sq_nonneg δ])
  have hle0 : y s_m ≤ √(Etot s_m) + δ := by
    have h1 : Etot s_m + δ ^ 2 ≤ (√(Etot s_m) + δ) ^ 2 := by
      rw [add_sq, sq_sqrt (hEtot_nn s_m (left_mem_Icc.mpr hs))]
      nlinarith [sqrt_nonneg (Etot s_m)]
    exact (sqrt_le_sqrt h1).trans_eq (sqrt_sq (by positivity))
  have hδE : E_exp * δ ≤ ε := by
    have h1 : E_exp / (E_exp + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc E_exp * δ = ε * (E_exp / (E_exp + 1)) := by dsimp [δ]; ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left h1 hε.le
      _ = ε := mul_one ε
  have h2 := mul_le_mul_of_nonneg_left (add_le_add_right hle0 (∫ w in s_m..s, F_src w)) hEexp_pos.le
  linarith

/-- Classical existence and uniqueness of `HasDerivWithinAt` solutions to the pair ODE
`v' = pairOp (M.κ t) (opDExt t) (opKExt t) v + g t` on `Icc s_m s_p`. -/
lemma pair_ode_exists {S : Shear} {c C s_m s_p cr Cr : ℝ} (hS : GoodShear S c C)
    (hs : s_m ≤ s_p) (M : SmoothMode s_m s_p cr Cr)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc s_m s_p)
    {g : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi} (hg_cont : ContinuousOn g (Icc s_m s_p))
    (v₀ : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) :
    ∃ v : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi,
      ContinuousOn v (Icc s_m s_p) ∧
      v t₀ = v₀ ∧
      ∀ t ∈ Icc s_m s_p, HasDerivWithinAt v
        (pairOp (M.κ t) (opDExt hS M t) (opKExt hS M t) (v t) + g t) (Icc s_m s_p) t := by
  let A : ℝ → (L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) →L[ℝ]
      (L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) :=
    fun τ => pairOp (M.κ τ) (opDExt hS M τ) (opKExt hS M τ)
  have hA_cont : ContinuousOn A (Icc s_m s_p) := continuousOn_pairOpExt hS M
  have hA_bdd : ∃ M_A : ℝ, 0 ≤ M_A ∧ ∀ τ ∈ Icc s_m s_p, ‖A τ‖ ≤ M_A := by
    obtain ⟨M_A, hMA⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont
    exact ⟨max M_A 0, le_max_right _ _, fun τ hτ => (hMA τ hτ).trans (le_max_left _ _)⟩
  have hg_bdd : ∃ M_g : ℝ, 0 ≤ M_g ∧ ∀ τ ∈ Icc s_m s_p, ‖g τ‖ ≤ M_g := by
    obtain ⟨M_g, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
    exact ⟨max M_g 0, le_max_right _ _, fun τ hτ => (hMg τ hτ).trans (le_max_left _ _)⟩
  obtain ⟨M_A, hMA_nn, hMA⟩ := hA_bdd
  obtain ⟨M_g, hMg_nn, hMg⟩ := hg_bdd
  obtain ⟨y, hy_sol, _⟩ := linear_banach_ode_exists_unique hs ht₀ hMA_nn hMg_nn A g
    (hA_cont.aestronglyMeasurable measurableSet_Icc) (hg_cont.aestronglyMeasurable measurableSet_Icc)
    hMA hMg v₀
  have hy_t0 : y ⟨t₀, ht₀⟩ = v₀ := by
    have h := hy_sol ⟨t₀, ht₀⟩
    simpa [intervalIntegral.integral_same] using h
  have hy_sol' : ∀ t : Icc s_m s_p,
      y t = y ⟨t₀, ht₀⟩ + ∫ τ in t₀..(t : ℝ), (A τ (y (Set.projIcc s_m s_p hs τ)) + g τ) := by
    intro t; rw [hy_t0]; exact hy_sol t
  have hderiv := linear_banach_ode_hasDerivWithinAt hs ht₀ A g hA_cont hg_cont y hy_sol'
  refine ⟨fun t => y (Set.projIcc s_m s_p hs t), ?_, ?_, hderiv⟩
  · exact (y.continuous.comp continuous_projIcc).continuousOn
  · dsimp only; rw [Set.projIcc_of_mem hs ht₀, hy_t0]

lemma pair_ode_unique {S : Shear} {c C s_m s_p cr Cr : ℝ} (hS : GoodShear S c C)
    (_hs : s_m ≤ s_p) (M : SmoothMode s_m s_p cr Cr)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc s_m s_p)
    {v₁ v₂ g : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi}
    (hv₁ : ∀ t ∈ Icc s_m s_p, HasDerivWithinAt v₁
      (pairOp (M.κ t) (opDExt hS M t) (opKExt hS M t) (v₁ t) + g t) (Icc s_m s_p) t)
    (hv₂ : ∀ t ∈ Icc s_m s_p, HasDerivWithinAt v₂
      (pairOp (M.κ t) (opDExt hS M t) (opKExt hS M t) (v₂ t) + g t) (Icc s_m s_p) t)
    (hinit : v₁ t₀ = v₂ t₀) :
    ∀ t ∈ Icc s_m s_p, v₁ t = v₂ t := by
  let A := fun τ => pairOp (M.κ τ) (opDExt hS M τ) (opKExt hS M τ)
  obtain ⟨M_A, hMA⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_pairOpExt hS M)
  set r₀ : ℝ := max M_A 0
  have hr₀_nn : 0 ≤ r₀ := le_max_right _ _
  let d : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi := fun t => v₁ t - v₂ t
  let En : ℝ → ℝ := fun t => ‖(d t).1‖ ^ 2 + ‖(d t).2‖ ^ 2
  have hd_d : ∀ t ∈ Icc s_m s_p, HasDerivWithinAt d (A t (d t)) (Icc s_m s_p) t := fun t ht => by
    have h1 := (hv₁ t ht).sub (hv₂ t ht)
    refine h1.congr_deriv ?_
    dsimp only [d]; rw [map_sub]; abel
  let En' : ℝ → ℝ := fun t => 2 * ⟪(d t).1, (A t (d t)).1⟫ + 2 * ⟪(d t).2, (A t (d t)).2⟫
  have hEn_d : ∀ t ∈ Icc s_m s_p, HasDerivWithinAt En (En' t) (Icc s_m s_p) t := fun t ht => by
    have hd1 := (ContinuousLinearMap.fst ℝ (L2Eplus S.P.lo S.P.hi) (L2Eplus S.P.lo S.P.hi)).hasFDerivAt.comp_hasDerivWithinAt t (hd_d t ht)
    have hd2 := (ContinuousLinearMap.snd ℝ (L2Eplus S.P.lo S.P.hi) (L2Eplus S.P.lo S.P.hi)).hasFDerivAt.comp_hasDerivWithinAt t (hd_d t ht)
    have h1 : HasDerivWithinAt (fun τ => ⟪(d τ).1, (d τ).1⟫ + ⟪(d τ).2, (d τ).2⟫) (En' t) (Icc s_m s_p) t := by
      have h := (hd1.inner ℝ hd1).add (hd2.inner ℝ hd2)
      refine h.congr_deriv ?_
      change ⟪(d t).1, (A t (d t)).1⟫ + ⟪(A t (d t)).1, (d t).1⟫ +
          (⟪(d t).2, (A t (d t)).2⟫ + ⟪(A t (d t)).2, (d t).2⟫) =
        2 * ⟪(d t).1, (A t (d t)).1⟫ + 2 * ⟪(d t).2, (A t (d t)).2⟫
      rw [real_inner_comm (d t).1 (A t (d t)).1, real_inner_comm (d t).2 (A t (d t)).2]; ring
    refine h1.congr (fun τ _ => by dsimp only [En]; rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]) ?_
    dsimp only [En]; rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hEn'_bd : ∀ t ∈ Icc s_m s_p, |En' t| ≤ 2 * (2 * r₀) * En t + 2 * √(En t) * 0 := by
    intro t ht
    rw [mul_zero, add_zero]
    have hA_t : ‖A t‖ ≤ r₀ := (hMA t ht).trans (le_max_left _ _)
    have hAd : ‖A t (d t)‖ ≤ r₀ * ‖d t‖ := (ContinuousLinearMap.le_opNorm (A t) (d t)).trans
      (mul_le_mul_of_nonneg_right hA_t (norm_nonneg _))
    have hdn : ‖d t‖ ≤ √(En t) := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · rw [← sqrt_sq (norm_nonneg _)]; exact sqrt_le_sqrt (by linarith [sq_nonneg ‖(d t).2‖])
      · rw [← sqrt_sq (norm_nonneg _)]; exact sqrt_le_sqrt (by linarith [sq_nonneg ‖(d t).1‖])
    have h1 : |⟪(d t).1, (A t (d t)).1⟫| ≤ r₀ * En t := by
      have ha : ‖(d t).1‖ ≤ √(En t) := (le_max_left _ _).trans hdn
      have hb : ‖(A t (d t)).1‖ ≤ r₀ * √(En t) :=
        ((le_max_left _ _).trans hAd).trans (mul_le_mul_of_nonneg_left hdn hr₀_nn)
      calc |⟪(d t).1, (A t (d t)).1⟫| ≤ ‖(d t).1‖ * ‖(A t (d t)).1‖ := abs_real_inner_le_norm _ _
        _ ≤ √(En t) * (r₀ * √(En t)) := mul_le_mul ha hb (norm_nonneg _) (sqrt_nonneg _)
        _ = r₀ * (√(En t) * √(En t)) := by ring
        _ = r₀ * En t := by rw [mul_self_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    have h2 : |⟪(d t).2, (A t (d t)).2⟫| ≤ r₀ * En t := by
      have ha : ‖(d t).2‖ ≤ √(En t) := (le_max_right _ _).trans hdn
      have hb : ‖(A t (d t)).2‖ ≤ r₀ * √(En t) :=
        ((le_max_right _ _).trans hAd).trans (mul_le_mul_of_nonneg_left hdn hr₀_nn)
      calc |⟪(d t).2, (A t (d t)).2⟫| ≤ ‖(d t).2‖ * ‖(A t (d t)).2‖ := abs_real_inner_le_norm _ _
        _ ≤ √(En t) * (r₀ * √(En t)) := mul_le_mul ha hb (norm_nonneg _) (sqrt_nonneg _)
        _ = r₀ * (√(En t) * √(En t)) := by ring
        _ = r₀ * En t := by rw [mul_self_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    calc |En' t| ≤ |2 * ⟪(d t).1, (A t (d t)).1⟫| + |2 * ⟪(d t).2, (A t (d t)).2⟫| := abs_add_le _ _
      _ = 2 * |⟪(d t).1, (A t (d t)).1⟫| + 2 * |⟪(d t).2, (A t (d t)).2⟫| := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos]
      _ ≤ 2 * (r₀ * En t) + 2 * (r₀ * En t) := add_le_add (by linarith) (by linarith)
      _ = 2 * (2 * r₀) * En t := by ring
  intro t ht
  have hgr := two_sided_sqrt_gronwall ht₀ ht (fun τ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    hEn_d continuousOn_const continuousOn_const (fun _ _ => mul_nonneg two_pos.le hr₀_nn) (fun _ _ => le_rfl)
    hEn'_bd
  have hEn0 : ‖(d t₀).1‖ ^ 2 + ‖(d t₀).2‖ ^ 2 = 0 := by dsimp [d]; rw [hinit, sub_self]; simp
  rw [hEn0, sqrt_zero, intervalIntegral.integral_zero, add_zero, mul_zero] at hgr
  have hEn_zero : En t = 0 := by
    have hnn : 0 ≤ En t := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hsq : √(En t) = 0 := le_antisymm hgr (sqrt_nonneg _)
    have := congrArg (· ^ 2) hsq
    rwa [sq_sqrt hnn, zero_pow two_ne_zero] at this
  have h1 : ‖(d t).1‖ = 0 := by nlinarith [sq_nonneg ‖(d t).1‖, sq_nonneg ‖(d t).2‖, norm_nonneg (d t).1]
  have h2 : ‖(d t).2‖ = 0 := by nlinarith [sq_nonneg ‖(d t).1‖, sq_nonneg ‖(d t).2‖, norm_nonneg (d t).2]
  have hd0 : d t = 0 := Prod.ext (norm_eq_zero.1 h1) (norm_eq_zero.1 h2)
  exact sub_eq_zero.1 hd0

/-- **Homogeneous adiabatic Riccati cone invariance, sharp alignment cone, and log-growth rate
(`sqg.tex` §9.4 l.1784–1788 & §9.6 `(e:aligncone)`):**
under `100 * ℰ ≤ σ` on `[s_m, s_p]` (where `Δ < 0`), the unique homogeneous solution `v_hom` with
`v_hom(s_m) = (q(s_m), P(s_m))` satisfies:
1. `1 ≤ u₊(v_hom)(t)` and `√(E_Y(v_hom)(t)) ≤ (1/10) * u₊(v_hom)(t)` on `[s_m, s_p]`,
2. sharp alignment decay on any `[s_b, s_p]` with `h/2 ≤ σ` and `ℰ ≤ ε₀`,
3. `|log(u_hom(s_p) / u_hom(s)) - ∫_s^{s_p} σ| ≤ ∫_s^{s_p} ℰ` on `[s_m, s_p]`. -/
lemma pair_adiabatic_hom_cone {S : Shear} {c C cr Cr : ℝ} (hS : GoodShear S c C) (hCr : 0 ≤ Cr)
    {C_E : ℝ} (hCE_pos : 0 < C_E)
    (hderiv : ∀ {s_m s_p : ℝ} (M : SmoothMode s_m s_p cr Cr),
      (∀ t ∈ Icc s_m s_p, S.Delta (M.κ t) (M.B t) < 0) →
      ∀ t ∈ Icc s_m s_p, ∃ (q' P' : L2Eplus S.P.lo S.P.hi),
        ∀ (ef g : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi),
        HasDerivWithinAt ef (pairOp (M.κ t) (opDExt hS M t) (opKExt hS M t) (ef t) + g t) (Icc s_m s_p) t →
        let ℰ : ℝ → ℝ := fun τ => C_E * (M.η τ + critBe hS M τ + critBo hS M τ)
        let u_p : ℝ → ℝ := fun τ => adiabUp hS M τ (ef τ)
        let E_Y : ℝ → ℝ := fun τ => adiabEY hS M τ (ef τ)
        HasDerivWithinAt u_p
          (critSigma S M t * u_p t + ((critBe hS M t - critBo hS M t) / 4) * u_p t +
            adiabBetaY hS M t q' P' (ef t) + adiabUp hS M t (g t)) (Icc s_m s_p) t ∧
        |(critBe hS M t - critBo hS M t) / 4| ≤ ℰ t / 2 ∧
        |adiabBetaY hS M t q' P' (ef t)| ≤ ℰ t * √(E_Y t) ∧
        ∃ EY' : ℝ, HasDerivWithinAt E_Y EY' (Icc s_m s_p) t ∧
          EY' ≤ 2 * ℰ t * (|u_p t| + √(E_Y t)) * √(E_Y t) + 2 * √(adiabEY hS M t (g t)) * √(E_Y t))
    {s_m s_p : ℝ} (hs : s_m ≤ s_p) (M : SmoothMode s_m s_p cr Cr)
    (hΔ : ∀ t ∈ Icc s_m s_p, S.Delta (M.κ t) (M.B t) < 0)
    (hdom : ∀ t ∈ Icc s_m s_p, 100 * (C_E * (M.η t + critBe hS M t + critBo hS M t)) ≤ critSigma S M t) :
    let ℰ : ℝ → ℝ := fun τ => C_E * (M.η τ + critBe hS M τ + critBo hS M τ)
    ∃ v_hom : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi,
      ContinuousOn v_hom (Icc s_m s_p) ∧
      v_hom s_m = (critQExt hS M s_m, critPExt hS M s_m) ∧
      (∀ t ∈ Icc s_m s_p, HasDerivWithinAt v_hom
        (pairOp (M.κ t) (opDExt hS M t) (opKExt hS M t) (v_hom t)) (Icc s_m s_p) t) ∧
      (∀ t ∈ Icc s_m s_p, 1 ≤ adiabUp hS M t (v_hom t) ∧
        √(adiabEY hS M t (v_hom t)) ≤ (1 / 10) * adiabUp hS M t (v_hom t)) ∧
      (∀ {s_b h ε₀ : ℝ}, s_b ∈ Icc s_m s_p → 0 < h → 0 ≤ ε₀ →
        (∀ t ∈ Icc s_b s_p, h / 2 ≤ critSigma S M t ∧ ℰ t ≤ ε₀) →
        ∀ s ∈ Icc s_b s_p,
          √(adiabEY hS M s (v_hom s)) / adiabUp hS M s (v_hom s) ≤
            (1 / 10) * exp (-(h / 2) * (s - s_b)) + 4 * ε₀ / h) ∧
      (∀ s ∈ Icc s_m s_p,
        |log (adiabUp hS M s_p (v_hom s_p) / adiabUp hS M s (v_hom s)) -
          ∫ w in s..s_p, critSigma S M w| ≤ ∫ w in s..s_p, ℰ w) := by
  dsimp only
  let I := Icc s_m s_p
  let ℰ : ℝ → ℝ := fun τ => C_E * (M.η τ + critBe hS M τ + critBo hS M τ)
  obtain ⟨v_hom, hv_cont, hv_init, hv_deriv0⟩ :=
    pair_ode_exists hS hs M (left_mem_Icc.mpr hs) (continuousOn_const (c := (0 : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi)))
      (critQExt hS M s_m, critPExt hS M s_m)
  have hv_deriv : ∀ t ∈ I, HasDerivWithinAt v_hom
      (pairOp (M.κ t) (opDExt hS M t) (opKExt hS M t) (v_hom t)) I t := fun t ht => by
    simpa [add_zero] using hv_deriv0 t ht
  let u : ℝ → ℝ := fun τ => adiabUp hS M τ (v_hom τ)
  let EY : ℝ → ℝ := fun τ => adiabEY hS M τ (v_hom τ)
  have hEY_nn : ∀ t ∈ I, 0 ≤ EY t := fun t ht => ((adiab_coord_props hS M ht (hΔ t ht)).2.2.1 (v_hom t)).2
  have hℰ_nn : ∀ t ∈ I, 0 ≤ ℰ t := fun t ht => by
    obtain ⟨_, _, _, _, hd⟩ := opDK_decreasing_bounds hS hCr
    have hbe_nn : 0 ≤ critBe hS M t :=
      (hd (M.κ_pos t ht) (M.B_nn ht) (M.η_pos t ht).le (M.dB_nn ht) (M.dB_hi t ht) (critQExt hS M t)).1.1
    have hbo_nn : 0 ≤ critBo hS M t :=
      (hd (M.κ_pos t ht) (M.B_nn ht) (M.η_pos t ht).le (M.dB_nn ht) (M.dB_hi t ht) (critPExt hS M t)).2.1
    exact mul_nonneg hCE_pos.le (by linarith [(M.η_pos t ht).le])
  -- Initial values: `u s_m = 1` and `EY s_m = 0`
  have hsm_mem : s_m ∈ I := left_mem_Icc.mpr hs
  have hu_init : u s_m = 1 := by
    have htr := crit_triple_props hS (M.κ_pos s_m hsm_mem) (M.B_nn hsm_mem) (hΔ s_m hsm_mem)
    have hqp : ⟪critQExt hS M s_m, critPExt hS M s_m⟫ = (critZExt S M s_m)⁻¹ := by
      simpa [critQExt, critPExt, critZExt, M.κExt_eq hsm_mem, M.BExt_eq hsm_mem] using htr.2.2.2.2.2.2.1
    have hz_ne : critZExt S M s_m ≠ 0 := by
      have : 0 < critZExt S M s_m := by simpa [critZExt, M.κExt_eq hsm_mem, M.BExt_eq hsm_mem] using htr.1
      exact this.ne'
    dsimp only [u, adiabUp, adiabX1, adiabX2]
    rw [hv_init]; dsimp only
    rw [real_inner_comm (critQExt hS M s_m) (critPExt hS M s_m), hqp, mul_inv_cancel₀ hz_ne]; ring
  have hEY_init : EY s_m = 0 := by
    have htr := crit_triple_props hS (M.κ_pos s_m hsm_mem) (M.B_nn hsm_mem) (hΔ s_m hsm_mem)
    have hqp : ⟪critQExt hS M s_m, critPExt hS M s_m⟫ = (critZExt S M s_m)⁻¹ := by
      simpa [critQExt, critPExt, critZExt, M.κExt_eq hsm_mem, M.BExt_eq hsm_mem] using htr.2.2.2.2.2.2.1
    have hz_ne : critZExt S M s_m ≠ 0 := by
      have : 0 < critZExt S M s_m := by simpa [critZExt, M.κExt_eq hsm_mem, M.BExt_eq hsm_mem] using htr.1
      exact this.ne'
    have hx1 : adiabX1 hS M s_m (v_hom s_m) = 1 := by
      dsimp only [adiabX1]; rw [hv_init]; dsimp only
      rw [real_inner_comm (critQExt hS M s_m) (critPExt hS M s_m), hqp, mul_inv_cancel₀ hz_ne]
    have hx2 : adiabX2 hS M s_m (v_hom s_m) = 1 := by
      dsimp only [adiabX2]; rw [hv_init]; dsimp only; rw [hqp, mul_inv_cancel₀ hz_ne]
    have hum : adiabUm hS M s_m (v_hom s_m) = 0 := by dsimp only [adiabUm]; rw [hx1, hx2]; ring
    have hec : adiabEcVec hS M s_m (v_hom s_m) = 0 := by
      dsimp only [adiabEcVec]; rw [hx1, hv_init]; dsimp only; rw [one_smul, sub_self]
    have hfc : adiabFcVec hS M s_m (v_hom s_m) = 0 := by
      dsimp only [adiabFcVec]; rw [hx2, hv_init]; dsimp only; rw [one_smul, sub_self]
    dsimp only [EY, adiabEY, adiabEc]; rw [hum, hec, hfc]; simp
  -- Extract pointwise derivatives of `u` and `EY`
  have hstep_ex : ∀ t ∈ I, ∃ u' EY' : ℝ,
      HasDerivWithinAt u u' I t ∧
      |u' - critSigma S M t * u t| ≤ (ℰ t / 2) * |u t| + ℰ t * √(EY t) ∧
      HasDerivWithinAt EY EY' I t ∧
      EY' ≤ 2 * ℰ t * (|u t| + √(EY t)) * √(EY t) := by
    intro t ht
    obtain ⟨q', P', hst⟩ := hderiv M hΔ t ht
    obtain ⟨hdup, hbeo, hβY, EY', hdEY, hEY'⟩ := hst v_hom (fun _ => 0) (hv_deriv0 t ht)
    have hup0 : adiabUp hS M t 0 = 0 := by simp [adiabUp, adiabX1, adiabX2]
    have hEY0 : adiabEY hS M t 0 = 0 := by simp [adiabEY, adiabUm, adiabEc, adiabEcVec, adiabFcVec, adiabX1, adiabX2]
    rw [hup0, add_zero] at hdup
    rw [hEY0, sqrt_zero, mul_zero, zero_mul, add_zero] at hEY'
    set u' := critSigma S M t * u t + (critBe hS M t - critBo hS M t) / 4 * u t +
      adiabBetaY hS M t q' P' (v_hom t)
    refine ⟨u', EY', hdup, ?_, hdEY, hEY'⟩
    have hdiff : u' - critSigma S M t * u t =
        (critBe hS M t - critBo hS M t) / 4 * u t + adiabBetaY hS M t q' P' (v_hom t) := by
      dsimp only [u']; ring
    rw [hdiff]
    calc |(critBe hS M t - critBo hS M t) / 4 * u t + adiabBetaY hS M t q' P' (v_hom t)|
        ≤ |(critBe hS M t - critBo hS M t) / 4 * u t| + |adiabBetaY hS M t q' P' (v_hom t)| := abs_add_le _ _
      _ = |(critBe hS M t - critBo hS M t) / 4| * |u t| + |adiabBetaY hS M t q' P' (v_hom t)| := by rw [abs_mul]
      _ ≤ (ℰ t / 2) * |u t| + ℰ t * √(EY t) :=
          add_le_add (mul_le_mul_of_nonneg_right hbeo (abs_nonneg _)) hβY
  let u' : ℝ → ℝ := fun t => if ht : t ∈ I then (hstep_ex t ht).choose else 0
  let EY' : ℝ → ℝ := fun t => if ht : t ∈ I then (hstep_ex t ht).choose_spec.choose else 0
  have hu_d : ∀ t ∈ I, HasDerivWithinAt u (u' t) I t := fun t ht => by
    dsimp only [u']; rw [dite_eq_left_of_eq_true (eq_true ht)]; exact (hstep_ex t ht).choose_spec.choose_spec.1
  have hu_ode : ∀ t ∈ I, |u' t - critSigma S M t * u t| ≤ (ℰ t / 2) * |u t| + ℰ t * √(EY t) := fun t ht => by
    dsimp only [u']; rw [dite_eq_left_of_eq_true (eq_true ht)]; exact (hstep_ex t ht).choose_spec.choose_spec.2.1
  have hEY_d : ∀ t ∈ I, HasDerivWithinAt EY (EY' t) I t := fun t ht => by
    dsimp only [EY']; rw [dite_eq_left_of_eq_true (eq_true ht)]; exact (hstep_ex t ht).choose_spec.choose_spec.2.2.1
  have hEY_ode : ∀ t ∈ I, EY' t ≤ 2 * ℰ t * (|u t| + √(EY t)) * √(EY t) := fun t ht => by
    dsimp only [EY']; rw [dite_eq_left_of_eq_true (eq_true ht)]; exact (hstep_ex t ht).choose_spec.choose_spec.2.2.2
  have hu_cont : ContinuousOn u I := fun t ht => (hu_d t ht).continuousWithinAt
  -- Key regularized Riccati function `g_δ(t) = √(EY t + (1/10)²) / u t` on any subinterval `[s_m, s₁]` with `u > 0`
  let δ₀ : ℝ := 1 / 10
  have hδ₀_pos : 0 < δ₀ := by positivity
  let R : ℝ → ℝ := fun t => √(EY t + δ₀ ^ 2)
  let g_ric : ℝ → ℝ := fun t => R t / u t
  let g_ric' : ℝ → ℝ := fun t => ((EY' t / (2 * R t)) * u t - R t * u' t) / u t ^ 2
  have hric_on : ∀ {s₁ : ℝ}, s₁ ∈ I → (∀ t ∈ Icc s_m s₁, 0 < u t) →
      (∀ t ∈ Icc s_m s₁, HasDerivWithinAt g_ric (g_ric' t) (Icc s_m s₁) t ∧
        g_ric' t ≤ -(critSigma S M t * g_ric t) + ℰ t * (1 + g_ric t) ^ 2) ∧
      (∀ t ∈ Icc s_m s₁, g_ric t ≤ 1 / 10 ∧ 1 ≤ u t) := by
    intro s₁ hs₁ hu_pos
    have hsub : Icc s_m s₁ ⊆ I := Icc_subset_Icc le_rfl hs₁.2
    have hric_step : ∀ t ∈ Icc s_m s₁, HasDerivWithinAt g_ric (g_ric' t) (Icc s_m s₁) t ∧
        g_ric' t ≤ -(critSigma S M t * g_ric t) + ℰ t * (1 + g_ric t) ^ 2 := by
      intro t ht
      have htI : t ∈ I := hsub ht
      have hut : 0 < u t := hu_pos t ht
      have hRt_pos : 0 < R t := sqrt_pos.2 (by linarith [hEY_nn t htI, sq_pos_of_pos hδ₀_pos])
      have hEY_le_R : √(EY t) ≤ R t := sqrt_le_sqrt (by linarith [sq_nonneg δ₀])
      have hdR : HasDerivWithinAt R (EY' t / (2 * R t)) (Icc s_m s₁) t := by
        have h1 := (((hEY_d t htI).mono hsub).add_const (δ₀ ^ 2)).sqrt (by linarith [hEY_nn t htI, sq_pos_of_pos hδ₀_pos])
        refine h1.congr_deriv ?_; dsimp only [R]
      have hdg : HasDerivWithinAt g_ric (g_ric' t) (Icc s_m s₁) t :=
        hdR.div ((hu_d t htI).mono hsub) hut.ne'
      refine ⟨hdg, ?_⟩
      have hℰt : 0 ≤ ℰ t := hℰ_nn t htI
      have hR'_le : EY' t / (2 * R t) ≤ ℰ t * (u t + R t) := by
        rw [div_le_iff₀ (mul_pos two_pos hRt_pos)]
        have h1 := hEY_ode t htI
        rw [abs_of_pos hut] at h1
        have h2 : 2 * ℰ t * (u t + √(EY t)) * √(EY t) ≤ 2 * ℰ t * (u t + R t) * R t :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
            hEY_le_R (sqrt_nonneg _) (by positivity)
        linarith
      have hu'_ge : critSigma S M t * u t - (ℰ t / 2) * u t - ℰ t * R t ≤ u' t := by
        have h1 := (abs_le.1 (hu_ode t htI)).1
        rw [abs_of_pos hut] at h1
        have h2 : ℰ t * √(EY t) ≤ ℰ t * R t := mul_le_mul_of_nonneg_left hEY_le_R hℰt
        linarith
      have hnum : (EY' t / (2 * R t)) * u t - R t * u' t ≤
          -(critSigma S M t * R t * u t) + ℰ t * (u t + R t) ^ 2 := by
        have h1 : (EY' t / (2 * R t)) * u t ≤ ℰ t * (u t + R t) * u t :=
          mul_le_mul_of_nonneg_right hR'_le hut.le
        have h2 : R t * (critSigma S M t * u t - (ℰ t / 2) * u t - ℰ t * R t) ≤ R t * u' t :=
          mul_le_mul_of_nonneg_left hu'_ge hRt_pos.le
        have h3 : 0 ≤ (ℰ t / 2) * u t * R t := by positivity
        nlinarith
      dsimp only [g_ric', g_ric]
      rw [div_le_iff₀ (sq_pos_of_pos hut)]
      have hrhs : (-(critSigma S M t * (R t / u t)) + ℰ t * (1 + R t / u t) ^ 2) * u t ^ 2 =
          -(critSigma S M t * R t * u t) + ℰ t * (u t + R t) ^ 2 := by
        field_simp [hut.ne']
      linarith
    have hg_init : g_ric s_m ≤ 1 / 10 := by
      dsimp only [g_ric, R, δ₀]
      rw [hEY_init, zero_add, hu_init, div_one, sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    have hg_le : ∀ t ∈ Icc s_m s₁, g_ric t ≤ 1 / 10 :=
      riccati_cone_invariant hs₁.1 hg_init (fun t ht => (hric_step t ht).1)
        (fun t ht => hℰ_nn t (hsub ht))
        (fun t ht => hdom t (hsub ht))
        (fun t ht => (hric_step t ht).2)
    -- Now `u` is monotone nondecreasing on `[s_m, s₁]`, so `1 = u s_m ≤ u t`!
    have hu_mono : MonotoneOn u (Icc s_m s₁) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc s_m s₁) (hu_cont.mono hsub) ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        exact (((hu_d t (hsub (Ioo_subset_Icc_self ht))).mono hsub).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have htc := Ioo_subset_Icc_self ht
        have htI := hsub htc
        rw [(((hu_d t htI).mono hsub).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]
        have hut : 0 < u t := hu_pos t htc
        have hEY_le : √(EY t) ≤ (1 / 10) * u t := by
          have h1 := hg_le t htc
          dsimp only [g_ric] at h1
          rw [div_le_iff₀ hut] at h1
          exact (sqrt_le_sqrt (by linarith [sq_nonneg δ₀])).trans h1
        have h1 := (abs_le.1 (hu_ode t htI)).1
        rw [abs_of_pos hut] at h1
        have h2 : ℰ t * √(EY t) ≤ ℰ t * ((1 / 10) * u t) := mul_le_mul_of_nonneg_left hEY_le (hℰ_nn t htI)
        have h3 : 100 * ℰ t * u t ≤ critSigma S M t * u t := mul_le_mul_of_nonneg_right (hdom t htI) hut.le
        have h4 : 0 ≤ ℰ t * u t := mul_nonneg (hℰ_nn t htI) hut.le
        linarith
    exact ⟨hric_step, fun t ht => ⟨hg_le t ht, by
      have := hu_mono (left_mem_Icc.mpr hs₁.1) ht ht.1
      linarith [hu_init]⟩⟩
  -- Bootstrap `u t > 1/2` on ALL of `Icc s_m s_p`!
  have hu_pos_all : ∀ t ∈ I, 0 < u t := by
    by_contra hnot
    push Not at hnot
    let Tset := {t ∈ I | u t ≤ 1 / 2}
    have hT_ne : Tset.Nonempty := by
      obtain ⟨t, ht, hle⟩ := hnot
      exact ⟨t, ht, by linarith⟩
    have hT_bdd : BddBelow Tset := ⟨s_m, fun t ht => ht.1.1⟩
    set t₁ := sInf Tset
    have hT_closed : IsClosed Tset :=
      hu_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have ht₁_mem : t₁ ∈ Tset := hT_closed.csInf_mem hT_ne hT_bdd
    have ht₁_gt : s_m < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun heq => by
      have := ht₁_mem.2; rw [← heq, hu_init] at this; linarith
    have hu_t1_ge : 1 / 2 ≤ u t₁ := by
      by_contra hlt; push Not at hlt
      have hc : ContinuousWithinAt u (Icc s_m t₁) t₁ :=
        (hu_cont t₁ ht₁_mem.1).mono (Icc_subset_Icc le_rfl ht₁_mem.1.2)
      have hnhds : {t | u t < 1 / 2} ∈ 𝓝[Icc s_m t₁] t₁ := hc (Iio_mem_nhds hlt)
      rw [Metric.mem_nhdsWithin_iff] at hnhds
      obtain ⟨r, hr_pos, hr_sub⟩ := hnhds
      set t' := max s_m (t₁ - r / 2)
      have ht'_lt : t' < t₁ := max_lt ht₁_gt (by linarith)
      have ht'_mem : t' ∈ Icc s_m t₁ := ⟨le_max_left _ _, ht'_lt.le⟩
      have ht'_dist : dist t' t₁ < r := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]
        have : t₁ - r / 2 ≤ t' := le_max_right _ _
        linarith
      have ht'_T : t' ∈ Tset := ⟨⟨ht'_mem.1, ht'_mem.2.trans ht₁_mem.1.2⟩, (hr_sub ⟨ht'_dist, ht'_mem⟩).le⟩
      exact not_lt_of_ge (csInf_le hT_bdd ht'_T) ht'_lt
    have hu_pos_t1 : ∀ t ∈ Icc s_m t₁, 0 < u t := fun t ht => by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · linarith
      · by_contra hle; push Not at hle
        have ht_T : t ∈ Tset := ⟨⟨ht.1, ht.2.trans ht₁_mem.1.2⟩, by linarith⟩
        exact not_lt_of_ge (csInf_le hT_bdd ht_T) hlt
    have h1 := ((hric_on ht₁_mem.1 hu_pos_t1).2 t₁ (right_mem_Icc.mpr ht₁_mem.1.1)).2
    linarith [ht₁_mem.2]
  -- Apply `hric_on` on ALL of `Icc s_m s_p`!
  obtain ⟨hric_all, hcone_all⟩ := hric_on (right_mem_Icc.mpr hs) hu_pos_all
  refine ⟨v_hom, hv_cont, hv_init, hv_deriv, ?_, ?_, ?_⟩
  · intro t ht
    refine ⟨(hcone_all t ht).2, ?_⟩
    have h1 := (hcone_all t ht).1
    dsimp only [g_ric] at h1
    rw [div_le_iff₀ (hu_pos_all t ht)] at h1
    exact (sqrt_le_sqrt (by linarith [sq_nonneg δ₀])).trans h1
  · intro s_b h ε₀ hsb hh hε₀ hbd s hs_m
    have hsub : Icc s_b s_p ⊆ I := Icc_subset_Icc hsb.1 le_rfl
    have hsharp := riccati_sharp_align_cone hsb.2 hh hε₀
      (fun t ht => (hric_all t (hsub ht)).1.mono hsub)
      (fun t ht => div_nonneg (sqrt_nonneg _) (hu_pos_all t (hsub ht)).le)
      (fun t ht => (hcone_all t (hsub ht)).1)
      (fun t ht => (hbd t ht).1)
      (fun t ht => (hbd t ht).2)
      (fun t ht => (hric_all t (hsub ht)).2) s hs_m
    exact (div_le_div_of_nonneg_right (sqrt_le_sqrt (by linarith [sq_nonneg δ₀])) (hu_pos_all s (hsub hs_m)).le).trans hsharp
  · -- Log-ratio bound `|log(u s_p / u s) - ∫_s^{s_p} σ| ≤ ∫_s^{s_p} ℰ`
    intro s hs_m
    have hs_le : s ≤ s_p := hs_m.2
    have hsub : Icc s s_p ⊆ I := Icc_subset_Icc hs_m.1 le_rfl
    have hcont := continuousOn_crit_aux hS M hΔ
    have hσ_cont : ContinuousOn (critSigma S M) (Icc s s_p) := hcont.2.2.2.1.mono hsub
    have hℰ_cont : ContinuousOn ℰ (Icc s s_p) :=
      (continuousOn_const.mul ((M.η_cont.add hcont.2.2.2.2.1).add hcont.2.2.2.2.2)).mono hsub
    let proj : ℝ → ℝ := fun t => (Set.projIcc s s_p hs_le t : ℝ)
    have hproj_cont : Continuous proj := continuous_subtypeVal.comp continuous_projIcc
    have hproj_mem : ∀ t, proj t ∈ Icc s s_p := fun t => (Set.projIcc s s_p hs_le t).2
    have hproj_eq : ∀ t ∈ Icc s s_p, proj t = t := fun t ht => congrArg Subtype.val (Set.projIcc_of_mem hs_le ht)
    have hσ_e : Continuous (fun t => critSigma S M (proj t)) := hσ_cont.comp_continuous hproj_cont hproj_mem
    have hℰ_e : Continuous (fun t => ℰ (proj t)) := hℰ_cont.comp_continuous hproj_cont hproj_mem
    let S_fn : ℝ → ℝ := fun t => ∫ w in s..t, critSigma S M (proj w)
    let E_fn : ℝ → ℝ := fun t => ∫ w in s..t, ℰ (proj w)
    have hS_at : ∀ t, HasDerivAt S_fn (critSigma S M (proj t)) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right (hσ_e.intervalIntegrable _ _)
        (hσ_e.stronglyMeasurableAtFilter _ _) hσ_e.continuousAt
    have hE_at : ∀ t, HasDerivAt E_fn (ℰ (proj t)) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right (hℰ_e.intervalIntegrable _ _)
        (hℰ_e.stronglyMeasurableAtFilter _ _) hℰ_e.continuousAt
    have hS_eq : S_fn s_p = ∫ w in s..s_p, critSigma S M w :=
      intervalIntegral.integral_congr fun w hw => by rw [uIcc_of_le hs_le] at hw; rw [hproj_eq w hw]
    have hE_eq : E_fn s_p = ∫ w in s..s_p, ℰ w :=
      intervalIntegral.integral_congr fun w hw => by rw [uIcc_of_le hs_le] at hw; rw [hproj_eq w hw]
    have hS_cont : Continuous S_fn := continuous_iff_continuousAt.mpr fun t => (hS_at t).continuousAt
    have hE_cont : Continuous E_fn := continuous_iff_continuousAt.mpr fun t => (hE_at t).continuousAt
    have hlog_cont : ContinuousOn (fun t => log (u t)) (Icc s s_p) :=
      fun t ht => ((hu_cont.mono hsub) t ht).log (hu_pos_all t (hsub ht)).ne'
    have hlog_deriv : ∀ t ∈ Ioo s s_p, HasDerivAt (fun x => log (u x)) (u' t / u t) t := fun t ht => by
      have htc := Ioo_subset_Icc_self ht
      exact (((hu_d t (hsub htc)).mono hsub).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).log (hu_pos_all t (hsub htc)).ne'
    have hrate_bd : ∀ t ∈ Icc s s_p, |u' t / u t - critSigma S M t| ≤ ℰ t := fun t ht => by
      have htI := hsub ht
      have hut : 0 < u t := hu_pos_all t htI
      have hEY_le : √(EY t) ≤ (1 / 10) * u t := by
        have h1 := (hcone_all t htI).1; dsimp only [g_ric] at h1; rw [div_le_iff₀ hut] at h1
        exact (sqrt_le_sqrt (by linarith [sq_nonneg δ₀])).trans h1
      have h1 := hu_ode t htI
      rw [abs_of_pos hut] at h1
      have h2 : |u' t - critSigma S M t * u t| ≤ ℰ t * u t := by
        have := mul_le_mul_of_nonneg_left hEY_le (hℰ_nn t htI)
        have : 0 ≤ ℰ t * u t := mul_nonneg (hℰ_nn t htI) hut.le
        linarith
      have heq : u' t / u t - critSigma S M t = (u' t - critSigma S M t * u t) / u t := by
        field_simp [hut.ne']
      rw [heq, abs_div, abs_of_pos hut, div_le_iff₀ hut]; exact h2
    -- Upper bound: `log u - S_fn - E_fn` is antitone
    have hup : log (u s_p) - log (u s) - S_fn s_p ≤ E_fn s_p := by
      have hanti : AntitoneOn (fun t => log (u t) - S_fn t - E_fn t) (Icc s s_p) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc s s_p)
          ((hlog_cont.sub hS_cont.continuousOn).sub hE_cont.continuousOn) ?_ ?_
        · intro t ht; rw [interior_Icc] at ht
          exact (((hlog_deriv t ht).sub (hS_at t)).sub (hE_at t)).differentiableAt.differentiableWithinAt
        · intro t ht; rw [interior_Icc] at ht
          have htc := Ioo_subset_Icc_self ht
          have hd : HasDerivAt (fun x => log (u x) - S_fn x - E_fn x)
              (u' t / u t - critSigma S M (proj t) - ℰ (proj t)) t :=
            ((hlog_deriv t ht).sub (hS_at t)).sub (hE_at t)
          rw [hd.deriv, hproj_eq t htc]
          linarith [(abs_le.1 (hrate_bd t htc)).2]
      have h := hanti (left_mem_Icc.mpr hs_le) (right_mem_Icc.mpr hs_le) hs_le
      simp only [S_fn, E_fn, intervalIntegral.integral_same, sub_zero] at h
      linarith
    -- Lower bound: `log u - S_fn + E_fn` is monotone
    have hlo : -E_fn s_p ≤ log (u s_p) - log (u s) - S_fn s_p := by
      have hmono : MonotoneOn (fun t => log (u t) - S_fn t + E_fn t) (Icc s s_p) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc s s_p)
          ((hlog_cont.sub hS_cont.continuousOn).add hE_cont.continuousOn) ?_ ?_
        · intro t ht; rw [interior_Icc] at ht
          exact (((hlog_deriv t ht).sub (hS_at t)).add (hE_at t)).differentiableAt.differentiableWithinAt
        · intro t ht; rw [interior_Icc] at ht
          have htc := Ioo_subset_Icc_self ht
          have hd : HasDerivAt (fun x => log (u x) - S_fn x + E_fn x)
              (u' t / u t - critSigma S M (proj t) + ℰ (proj t)) t :=
            ((hlog_deriv t ht).sub (hS_at t)).add (hE_at t)
          rw [hd.deriv, hproj_eq t htc]
          linarith [(abs_le.1 (hrate_bd t htc)).1]
      have h := hmono (left_mem_Icc.mpr hs_le) (right_mem_Icc.mpr hs_le) hs_le
      simp only [S_fn, E_fn, intervalIntegral.integral_same, sub_zero, add_zero] at h
      linarith
    rw [Real.log_div (hu_pos_all s_p (right_mem_Icc.mpr hs)).ne' (hu_pos_all s hs_m).ne', ← hS_eq, ← hE_eq, abs_le]
    exact ⟨hlo, hup⟩

lemma adiabUp_add {S : Shear} {c C s_m s_p cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_m s_p cr Cr) (t : ℝ)
    (v w : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) :
    adiabUp hS M t (v + w) = adiabUp hS M t v + adiabUp hS M t w := by
  unfold adiabUp adiabX1 adiabX2
  change (critZExt S M t * ⟪critPExt hS M t, v.1 + w.1⟫ + critZExt S M t * ⟪critQExt hS M t, v.2 + w.2⟫) / 2 = _
  rw [inner_add_right, inner_add_right]; ring

lemma adiabUp_sub {S : Shear} {c C s_m s_p cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_m s_p cr Cr) (t : ℝ)
    (v w : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) :
    adiabUp hS M t (v - w) = adiabUp hS M t v - adiabUp hS M t w := by
  unfold adiabUp adiabX1 adiabX2
  change (critZExt S M t * ⟪critPExt hS M t, v.1 - w.1⟫ + critZExt S M t * ⟪critQExt hS M t, v.2 - w.2⟫) / 2 = _
  rw [inner_sub_right, inner_sub_right]; ring

lemma adiabUp_smul {S : Shear} {c C s_m s_p cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_m s_p cr Cr) (t : ℝ) (a : ℝ)
    (v : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) :
    adiabUp hS M t (a • v) = a * adiabUp hS M t v := by
  unfold adiabUp adiabX1 adiabX2
  change (critZExt S M t * ⟪critPExt hS M t, a • v.1⟫ + critZExt S M t * ⟪critQExt hS M t, a • v.2⟫) / 2 = _
  rw [inner_smul_right, inner_smul_right]; ring

set_option maxHeartbeats 400000 in
/-- **Adiabatic unstable mixed-boundary linear solver (`sqg.tex` §9.4 `(e:mixed)` & §9.6 `(e:backkernel)`):**
for any smooth mode on `[s_m, s_p]` with `Δ < 0` and `100 * ℰ ≤ σ`, there is a UNIQUE linear
solution `v(g, b)` of `v' = pairOp (M.κ t) (opDExt t) (opKExt t) v + g t` with
`v(s_m) ∈ ℝ • (q(s_m), P(s_m))` and `adiabUp(s_p, v(s_p)) = b`, satisfying:
1. **Unweighted coordinate bound** on `[s_m, s_p]`:
   `|u₊(v)(s)| + √(E_Y(v)(s)) ≤ 10 * exp(4 * ∫_{s_m}^{s_p} ℰ) * (|b| + ∫_{s_m}^{s_p} F_src(g))`,
2. **Weighted coordinate bound** on `[s_m, s_p]` under `weight_backkernel_absorption` hypotheses
   (`wt` constant on `[s_m, s_b]` and `wt(t) = wt(s_b) * exp(h * (t - s_b))` on `[s_b, s_p]`):
   `(|u₊(v)(s)| + √(E_Y(v)(s))) / wt(s) ≤ 10 * exp(4 * ∫_{s_m}^{s_p} ℰ) * (|b| / wt(s_p) + ∫_{s_m}^{s_p} F_src(g) / wt)`,
3. **Homogeneous sharp alignment** (`g = 0`) on `[s_b, s_p]` when `h/2 ≤ σ` and `ℰ ≤ ε₀`:
   `√(E_Y(v)(s)) ≤ |u₊(v)(s)| * ((1/10) * exp(-(h/2) * (s - s_b)) + 4 * ε₀ / h)` and
   `|log(|u₊(v)(s_p)| / |u₊(v)(s)|) - ∫_s^{s_p} σ| ≤ ∫_s^{s_p} ℰ` (for `b ≠ 0`, and exact ratio `u₊(v)(s) = b * (u_hom(s) / u_hom(s_p))`). -/
theorem pair_adiabatic_mixed {S : Shear} {c C cr Cr : ℝ} (hS : GoodShear S c C) (hCr : 0 ≤ Cr) :
    ∃ C_E C_src C_norm C_be C_K : ℝ, 0 < C_E ∧ 0 < C_src ∧ 0 < C_norm ∧ 0 < C_be ∧ 0 ≤ C_K ∧
      ∀ {s_m s_p : ℝ} (_hs : s_m ≤ s_p) (M : SmoothMode s_m s_p cr Cr),
        (∀ t ∈ Icc s_m s_p, S.Delta (M.κ t) (M.B t) < 0) →
        let ℰ : ℝ → ℝ := fun τ => C_E * (M.η τ + critBe hS M τ + critBo hS M τ)
        (∀ t ∈ Icc s_m s_p, 0 ≤ critBe hS M t ∧
          critBe hS M t ≤ (C_be / min 1 |S.Delta (M.κ t) (M.B t)|) * M.η t ∧
          0 ≤ critBo hS M t ∧ critBo hS M t ≤ C_K * M.η t) ∧
        (∀ {Q A : ℝ}, 1 ≤ Q → 0 ≤ A →
          Q ^ (-A) ≤ critZExt S M s_m → critZExt S M s_p ≤ Q ^ A →
          ∫ t in s_m..s_p, ℰ t ≤ C_E * ((1 + 2 * C_K) * (∫ t in s_m..s_p, M.η t) + 4 * A * log Q)) ∧
        (∀ t ∈ Icc s_m s_p, ∀ v,
          ‖v - adiabUp hS M t v • (critQExt hS M t, critPExt hS M t)‖ ≤
            (C_norm / (min 1 (M.κ t) * √((1 + M.B t) * min 1 |S.Delta (M.κ t) (M.B t)|))) * √(adiabEY hS M t v) ∧
          ‖v‖ ≤
            (C_norm / (min 1 (M.κ t) * √((1 + M.B t) * min 1 |S.Delta (M.κ t) (M.B t)|))) *
              (|adiabUp hS M t v| + √(adiabEY hS M t v))) ∧
        ((∀ t ∈ Icc s_m s_p, 100 * ℰ t ≤ critSigma S M t) →
          ∀ (g : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) (b : ℝ),
            ContinuousOn g (Icc s_m s_p) →
            let F_src : ℝ → ℝ := fun τ => C_src * √((1 + M.B τ) * ellRaw (M.κ τ)) * ‖g τ‖
            ∃ v : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi,
              ContinuousOn v (Icc s_m s_p) ∧
              (∃ c_m : ℝ, v s_m = c_m • (critQExt hS M s_m, critPExt hS M s_m)) ∧
              adiabUp hS M s_p (v s_p) = b ∧
              (∀ t ∈ Icc s_m s_p, HasDerivWithinAt v
                (pairOp (M.κ t) (opDExt hS M t) (opKExt hS M t) (v t) + g t) (Icc s_m s_p) t) ∧
              -- Uniqueness (gives linearity in `(g, b)` immediately!)
              (∀ w : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi,
                (∃ c_m : ℝ, w s_m = c_m • (critQExt hS M s_m, critPExt hS M s_m)) →
                adiabUp hS M s_p (w s_p) = b →
                (∀ t ∈ Icc s_m s_p, HasDerivWithinAt w
                  (pairOp (M.κ t) (opDExt hS M t) (opKExt hS M t) (w t) + g t) (Icc s_m s_p) t) →
                ∀ t ∈ Icc s_m s_p, w t = v t) ∧
              -- Unweighted bound
              (∀ s ∈ Icc s_m s_p,
                |adiabUp hS M s (v s)| + √(adiabEY hS M s (v s)) ≤
                  10 * exp (4 * ∫ w in s_m..s_p, ℰ w) * (|b| + ∫ w in s_m..s_p, F_src w)) ∧
              -- Weighted bound under `weight_backkernel_absorption`
              (∀ {wt : ℝ → ℝ} {s_b h δ : ℝ},
                s_m ≤ s_b → s_b ≤ s_p → 0 ≤ h → 0 ≤ δ → (s_p - s_b) * δ ≤ log 2 →
                0 < wt s_b →
                (∀ t ∈ Icc s_m s_b, wt t = wt s_b) →
                (∀ t ∈ Icc s_b s_p, wt t = wt s_b * exp (h * (t - s_b))) →
                (∀ t ∈ Icc s_b s_p, h - δ ≤ critSigma S M t) →
                ∀ s ∈ Icc s_m s_p,
                  (|adiabUp hS M s (v s)| + √(adiabEY hS M s (v s))) / wt s ≤
                    10 * exp (4 * ∫ w in s_m..s_p, ℰ w) *
                      (|b| / wt s_p + ∫ w in s_m..s_p, F_src w / wt w)) ∧
              -- Homogeneous (`g = 0`) sharp alignment + exact growth factor
              ((∀ t ∈ Icc s_m s_p, g t = 0) →
                ∀ {s_b h ε₀ : ℝ}, s_b ∈ Icc s_m s_p → 0 < h → 0 ≤ ε₀ →
                  (∀ t ∈ Icc s_b s_p, h / 2 ≤ critSigma S M t ∧ ℰ t ≤ ε₀) →
                  ∀ s ∈ Icc s_b s_p,
                    √(adiabEY hS M s (v s)) ≤
                      |adiabUp hS M s (v s)| * ((1 / 10) * exp (-(h / 2) * (s - s_b)) + 4 * ε₀ / h) ∧
                    ∃ r_s : ℝ, 0 < r_s ∧ adiabUp hS M s (v s) = b * r_s ∧
                      |(-log r_s) - ∫ w in s..s_p, critSigma S M w| ≤ ∫ w in s..s_p, ℰ w)) := by
  obtain ⟨C_E, hCE_pos, hderiv⟩ := pair_adiabatic_energy_derivs hS hCr
  obtain ⟨C_src, hCsrc_pos, hsrc⟩ := adiab_source_norm_bounds hS
  obtain ⟨C_norm, hCnorm_pos, hnorm⟩ := adiab_norm_recovery hS
  obtain ⟨C_be, C_K, hCbe_pos, hCK_nn, hcost⟩ := crit_cost_bounds hS hCr
  refine ⟨C_E, C_src, C_norm, C_be, C_K, hCE_pos, hCsrc_pos, hCnorm_pos, hCbe_pos, hCK_nn,
    fun {s_m s_p} hs M hΔ => ?_⟩
  dsimp only
  let I := Icc s_m s_p
  let ℰ : ℝ → ℝ := fun τ => C_E * (M.η τ + critBe hS M τ + critBo hS M τ)
  obtain ⟨hcost_pt, hcost_int⟩ := hcost M hΔ
  refine ⟨hcost_pt, ?_, fun t ht => hnorm M ht (hΔ t ht), ?_⟩
  · intro Q A hQ hA hz_lo hz_hi
    have h1 := hcost_int hs hQ hA hz_lo hz_hi
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left h1 hCE_pos.le
  · intro hdom g b hg_cont
    let F_src : ℝ → ℝ := fun τ => C_src * √((1 + M.B τ) * ellRaw (M.κ τ)) * ‖g τ‖
    have hcont_c := continuousOn_crit_aux hS M hΔ
    have hσ_cont : ContinuousOn (critSigma S M) I := hcont_c.2.2.2.1
    have hℰ_cont : ContinuousOn ℰ I :=
      continuousOn_const.mul ((M.η_cont.add hcont_c.2.2.2.2.1).add hcont_c.2.2.2.2.2)
    have hF_cont : ContinuousOn F_src I := by
      refine (continuousOn_const.mul (continuous_sqrt.comp_continuousOn ?_)).mul hg_cont.norm
      exact (continuousOn_const.add M.B_cont).mul (continuousOn_ellRaw_κ M)
    have hσ_nn : ∀ t ∈ I, 0 ≤ critSigma S M t := fun t ht =>
      mul_nonneg (M.κ_pos t ht).le (crit_triple_props hS (M.κ_pos t ht) (M.B_nn ht) (hΔ t ht)).1.le
    have hℰ_nn : ∀ t ∈ I, 0 ≤ ℰ t := fun t ht =>
      mul_nonneg hCE_pos.le (by linarith [(M.η_pos t ht).le, (hcost_pt t ht).1, (hcost_pt t ht).2.2.1])
    have hF_nn : ∀ t ∈ I, 0 ≤ F_src t := fun t _ => by positivity
    -- Step 1: Homogeneous solution `v_hom` and inhomogeneous solution `v_inh` (`v_inh s_m = 0`)
    obtain ⟨v_hom, hvh_cont, hvh_init, hvh_deriv, hvh_cone, hvh_sharp, hvh_log⟩ :=
      pair_adiabatic_hom_cone hS hCr hCE_pos hderiv hs M hΔ hdom
    obtain ⟨v_inh, hvi_cont, hvi_init, hvi_deriv⟩ :=
      pair_ode_exists hS hs M (left_mem_Icc.mpr hs) hg_cont 0
    have hsp_mem : s_p ∈ I := right_mem_Icc.mpr hs
    have hsm_mem : s_m ∈ I := left_mem_Icc.mpr hs
    let u_hom : ℝ → ℝ := fun τ => adiabUp hS M τ (v_hom τ)
    have huh_ge1 : ∀ t ∈ I, 1 ≤ u_hom t := fun t ht => (hvh_cone t ht).1
    have huh_pos : ∀ t ∈ I, 0 < u_hom t := fun t ht => lt_of_lt_of_le zero_lt_one (huh_ge1 t ht)
    -- Step 2: Ambient shooting linear combination `v = v_inh + c_m • v_hom`
    set c_m : ℝ := (b - adiabUp hS M s_p (v_inh s_p)) / u_hom s_p
    let v : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi := fun t => v_inh t + c_m • v_hom t
    have hv_deriv : ∀ t ∈ I, HasDerivWithinAt v
        (pairOp (M.κ t) (opDExt hS M t) (opKExt hS M t) (v t) + g t) I t := fun t ht => by
      have h1 := (hvi_deriv t ht).add ((hvh_deriv t ht).const_smul c_m)
      refine h1.congr_deriv ?_
      dsimp only [v]; rw [map_add, map_smul]; abel
    have hv_cont : ContinuousOn v I := fun t ht => (hv_deriv t ht).continuousWithinAt
    have hv_init : v s_m = c_m • (critQExt hS M s_m, critPExt hS M s_m) := by
      dsimp only [v]; rw [hvi_init, zero_add, hvh_init]
    have hv_end : adiabUp hS M s_p (v s_p) = b := by
      dsimp only [v]
      rw [adiabUp_add, adiabUp_smul]
      change adiabUp hS M s_p (v_inh s_p) + c_m * u_hom s_p = b
      dsimp only [c_m]
      field_simp [(huh_pos s_p hsp_mem).ne']; ring
    -- Step 3: Uniqueness
    have hv_uniq : ∀ w : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi,
        (∃ c_w : ℝ, w s_m = c_w • (critQExt hS M s_m, critPExt hS M s_m)) →
        adiabUp hS M s_p (w s_p) = b →
        (∀ t ∈ I, HasDerivWithinAt w
          (pairOp (M.κ t) (opDExt hS M t) (opKExt hS M t) (w t) + g t) I t) →
        ∀ t ∈ I, w t = v t := by
      intro w ⟨c_w, hw_init⟩ hw_end hw_deriv
      have hdiff_eq : ∀ t ∈ I, w t - v t = (c_w - c_m) • v_hom t := by
        refine pair_ode_unique hS hs M hsm_mem (g := fun _ => 0) ?_ ?_ ?_
        · intro t ht
          have h1 := (hw_deriv t ht).sub (hv_deriv t ht)
          refine h1.congr_deriv ?_; rw [map_sub, add_zero]; abel
        · intro t ht
          have h1 := (hvh_deriv t ht).const_smul (c_w - c_m)
          refine h1.congr_deriv ?_; rw [map_smul, add_zero]
        · rw [hw_init, hv_init, hvh_init, sub_smul]
      have hsp_eq := hdiff_eq s_p hsp_mem
      have hup_diff : adiabUp hS M s_p (w s_p - v s_p) = 0 := by
        rw [adiabUp_sub, hw_end, hv_end, sub_self]
      have hup_smul : adiabUp hS M s_p ((c_w - c_m) • v_hom s_p) = (c_w - c_m) * u_hom s_p :=
        adiabUp_smul hS M s_p (c_w - c_m) (v_hom s_p)
      rw [hsp_eq, hup_smul] at hup_diff
      have hcm_eq : c_w - c_m = 0 := (mul_eq_zero.1 hup_diff).resolve_right (huh_pos s_p hsp_mem).ne'
      intro t ht
      have := hdiff_eq t ht; rw [hcm_eq, zero_smul] at this; exact sub_eq_zero.1 this
    -- Step 4: Ambient triangular decoupling `w_dec t = v t - (u_v t / u_hom t) • v_hom t`
    let u_v : ℝ → ℝ := fun τ => adiabUp hS M τ (v τ)
    let α : ℝ → ℝ := fun τ => u_v τ / u_hom τ
    let w_dec : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi := fun τ => v τ - α τ • v_hom τ
    have hw_init : w_dec s_m = 0 := by
      have hup_v_sm : u_v s_m = c_m * u_hom s_m := by
        dsimp only [u_v, u_hom]; rw [hv_init, hvh_init, adiabUp_smul]
      dsimp only [w_dec, α]
      rw [hup_v_sm, mul_div_cancel_right₀ c_m (huh_pos s_m hsm_mem).ne', hv_init, hvh_init, sub_self]
    have hup_w : ∀ t ∈ I, adiabUp hS M t (w_dec t) = 0 := fun t ht => by
      dsimp only [w_dec, α]
      rw [adiabUp_sub, adiabUp_smul]
      change u_v t - (u_v t / u_hom t) * u_hom t = 0
      rw [div_mul_cancel₀ _ (huh_pos t ht).ne', sub_self]
    -- Pointwise derivative of `E_Y(w_dec)` and `u_v`
    have hdec_pt : ∀ t ∈ I,
        ∃ u_v' EY_w' : ℝ,
          HasDerivWithinAt u_v u_v' I t ∧
          |u_v' - critSigma S M t * u_v t| ≤ ℰ t * |u_v t| + (ℰ t * √(adiabEY hS M t (w_dec t)) + F_src t) ∧
          HasDerivWithinAt (fun τ => adiabEY hS M τ (w_dec τ)) EY_w' I t ∧
          EY_w' ≤ 2 * (2 * ℰ t) * adiabEY hS M t (w_dec t) + 2 * (2 * F_src t) * √(adiabEY hS M t (w_dec t)) := by
      intro t ht
      obtain ⟨q', P', hst⟩ := hderiv M hΔ t ht
      obtain ⟨hdup_v, hbeo_le, _, _, _, _⟩ := hst v g (hv_deriv t ht)
      obtain ⟨hdup_h, _, hβh_le, _, _, _⟩ := hst v_hom (fun _ => 0) (by simpa [add_zero] using hvh_deriv t ht)
      have hup0 : adiabUp hS M t 0 = 0 := by simp [adiabUp, adiabX1, adiabX2]
      rw [hup0, add_zero] at hdup_h
      have huh_t : 0 < u_hom t := huh_pos t ht
      set α' : ℝ := (adiabBetaY hS M t q' P' (w_dec t) + adiabUp hS M t (g t)) / u_hom t
      have hdα : HasDerivWithinAt α α' I t := by
        have h1 := hdup_v.div hdup_h huh_t.ne'
        refine h1.congr_deriv ?_
        have hβ_sub : adiabBetaY hS M t q' P' (w_dec t) =
            adiabBetaY hS M t q' P' (v t) - α t * adiabBetaY hS M t q' P' (v_hom t) :=
          adiabBetaY_sub_smul hS M t q' P' (α t) (v t) (v_hom t)
        have hne : adiabUp hS M t (v_hom t) ≠ 0 := huh_t.ne'
        dsimp only [α', α, u_v, u_hom] at hβ_sub ⊢
        rw [hβ_sub]; field_simp [hne]; ring
      let g_w : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi := fun τ => g τ - α' • v_hom τ
      have hdw : HasDerivWithinAt w_dec
          (pairOp (M.κ t) (opDExt hS M t) (opKExt hS M t) (w_dec t) + g_w t) I t := by
        have h1 := (hv_deriv t ht).sub (hdα.smul (hvh_deriv t ht))
        refine h1.congr_deriv ?_
        dsimp only [w_dec, g_w]; rw [map_sub, map_smul]; abel
      obtain ⟨_, _, hβw_le, EY_w', hdEYw, hEYw'_le⟩ := hst w_dec g_w hdw
      set u_v' := critSigma S M t * u_v t + (critBe hS M t - critBo hS M t) / 4 * u_v t +
        adiabBetaY hS M t q' P' (v t) + adiabUp hS M t (g t)
      have hprops_t := adiab_coord_props hS M ht (hΔ t ht)
      have hsrc_t := hsrc M ht (hΔ t ht) (g t)
      have hEYw_nn : 0 ≤ adiabEY hS M t (w_dec t) := (hprops_t.2.2.1 (w_dec t)).2
      have hcone_t : √(adiabEY hS M t (v_hom t)) ≤ (1 / 10) * u_hom t := (hvh_cone t ht).2
      -- Bound `|u_v' - σ u_v|` using `β_Y(v) = β_Y(w_dec) + (u_v / u_hom) * β_Y(v_hom)`
      have hβv_eq : adiabBetaY hS M t q' P' (v t) =
          adiabBetaY hS M t q' P' (w_dec t) + α t * adiabBetaY hS M t q' P' (v_hom t) := by
        have := adiabBetaY_sub_smul hS M t q' P' (α t) (v t) (v_hom t)
        dsimp only [w_dec]; linarith
      have huv_ode : |u_v' - critSigma S M t * u_v t| ≤
          ℰ t * |u_v t| + (ℰ t * √(adiabEY hS M t (w_dec t)) + F_src t) := by
        have hdiff : u_v' - critSigma S M t * u_v t =
            (critBe hS M t - critBo hS M t) / 4 * u_v t + α t * adiabBetaY hS M t q' P' (v_hom t) +
            adiabBetaY hS M t q' P' (w_dec t) + adiabUp hS M t (g t) := by
          dsimp only [u_v']; rw [hβv_eq]; ring
        have hterm1 : |(critBe hS M t - critBo hS M t) / 4 * u_v t| ≤ (ℰ t / 2) * |u_v t| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hbeo_le (abs_nonneg _)
        have hterm2 : |α t * adiabBetaY hS M t q' P' (v_hom t)| ≤ (ℰ t / 10) * |u_v t| := by
          rw [abs_mul]; dsimp only [α]; rw [abs_div, abs_of_pos huh_t]
          have h1 : |adiabBetaY hS M t q' P' (v_hom t)| ≤ ℰ t * ((1 / 10) * u_hom t) :=
            hβh_le.trans (mul_le_mul_of_nonneg_left hcone_t (hℰ_nn t ht))
          calc |u_v t| / u_hom t * |adiabBetaY hS M t q' P' (v_hom t)|
              ≤ |u_v t| / u_hom t * (ℰ t * ((1 / 10) * u_hom t)) :=
                mul_le_mul_of_nonneg_left h1 (div_nonneg (abs_nonneg _) huh_t.le)
            _ = (ℰ t / 10) * |u_v t| := by field_simp [huh_t.ne']
        have h3 : 0 ≤ ℰ t * |u_v t| := mul_nonneg (hℰ_nn t ht) (abs_nonneg _)
        rw [hdiff]
        have htri : |(critBe hS M t - critBo hS M t) / 4 * u_v t + α t * adiabBetaY hS M t q' P' (v_hom t) +
            adiabBetaY hS M t q' P' (w_dec t) + adiabUp hS M t (g t)| ≤
            |(critBe hS M t - critBo hS M t) / 4 * u_v t| + |α t * adiabBetaY hS M t q' P' (v_hom t)| +
            |adiabBetaY hS M t q' P' (w_dec t)| + |adiabUp hS M t (g t)| :=
          (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
            (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
        linarith [hterm1, hterm2, hβw_le, hsrc_t.1]
      -- Bound `EY_w'` using `adiabUp(w_dec) = 0` and Minkowski on `g_w = g - α' • v_hom`!
      have hEYw'_bd : EY_w' ≤
          2 * (2 * ℰ t) * adiabEY hS M t (w_dec t) + 2 * (2 * F_src t) * √(adiabEY hS M t (w_dec t)) := by
        have hgw_sq : √(adiabEY hS M t (g_w t)) ≤ (1 / 10) * ℰ t * √(adiabEY hS M t (w_dec t)) + (11 / 10) * F_src t := by
          have hmink : √(adiabEY hS M t (g t + (-α') • v_hom t)) ≤
              √(adiabEY hS M t (g t)) + √(adiabEY hS M t ((-α') • v_hom t)) :=
            hprops_t.2.2.2.1 (g t) ((-α') • v_hom t)
          have hgw_eq : g_w t = g t + (-α') • v_hom t := by dsimp only [g_w]; module
          have hscale : √(adiabEY hS M t ((-α') • v_hom t)) = |α'| * √(adiabEY hS M t (v_hom t)) := by
            rw [hprops_t.2.2.2.2, sqrt_mul (sq_nonneg _), sqrt_sq_eq_abs, abs_neg]
          have hα'_le : |α'| ≤ (ℰ t * √(adiabEY hS M t (w_dec t)) + F_src t) / u_hom t := by
            dsimp only [α']; rw [abs_div, abs_of_pos huh_t]
            exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hβw_le hsrc_t.1)) huh_t.le
          have hℰt_nn : 0 ≤ ℰ t := hℰ_nn t ht
          have hFt_nn : 0 ≤ F_src t := hF_nn t ht
          have hprod : |α'| * √(adiabEY hS M t (v_hom t)) ≤
              (1 / 10) * (ℰ t * √(adiabEY hS M t (w_dec t)) + F_src t) := by
            calc |α'| * √(adiabEY hS M t (v_hom t))
                ≤ ((ℰ t * √(adiabEY hS M t (w_dec t)) + F_src t) / u_hom t) * ((1 / 10) * u_hom t) :=
                  mul_le_mul hα'_le hcone_t (sqrt_nonneg _) (by positivity)
              _ = (1 / 10) * (ℰ t * √(adiabEY hS M t (w_dec t)) + F_src t) := by
                  field_simp [huh_t.ne']
          rw [hgw_eq]
          linarith [hmink, hscale, hprod, hsrc_t.2]
        have hupw0 : adiabUp hS M t (w_dec t) = 0 := hup_w t ht
        dsimp only at hEYw'_le
        rw [hupw0, abs_zero, zero_add] at hEYw'_le
        have hmul1 : 2 * ℰ t * √(adiabEY hS M t (w_dec t)) * √(adiabEY hS M t (w_dec t)) =
            2 * ℰ t * adiabEY hS M t (w_dec t) := by
          rw [mul_assoc, mul_self_sqrt hEYw_nn]
        have hmul2 : 2 * √(adiabEY hS M t (g_w t)) * √(adiabEY hS M t (w_dec t)) ≤
            (2 / 10) * ℰ t * adiabEY hS M t (w_dec t) + (22 / 10) * F_src t * √(adiabEY hS M t (w_dec t)) := by
          calc 2 * √(adiabEY hS M t (g_w t)) * √(adiabEY hS M t (w_dec t))
              ≤ 2 * ((1 / 10) * ℰ t * √(adiabEY hS M t (w_dec t)) + (11 / 10) * F_src t) * √(adiabEY hS M t (w_dec t)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgw_sq two_pos.le) (sqrt_nonneg _)
            _ = (2 / 10) * ℰ t * (√(adiabEY hS M t (w_dec t)) * √(adiabEY hS M t (w_dec t))) +
                  (22 / 10) * F_src t * √(adiabEY hS M t (w_dec t)) := by ring
            _ = (2 / 10) * ℰ t * adiabEY hS M t (w_dec t) +
                  (22 / 10) * F_src t * √(adiabEY hS M t (w_dec t)) := by rw [mul_self_sqrt hEYw_nn]
        have hnn1 : 0 ≤ ℰ t * adiabEY hS M t (w_dec t) := mul_nonneg (hℰ_nn t ht) hEYw_nn
        have hnn2 : 0 ≤ F_src t * √(adiabEY hS M t (w_dec t)) := mul_nonneg (hF_nn t ht) (sqrt_nonneg _)
        linarith
      exact ⟨u_v', EY_w', hdup_v, huv_ode, hdEYw, hEYw'_bd⟩
    -- Step 5: Forward Grönwall on `√(E_Y(w_dec))`!
    let M_w : ℝ → ℝ := fun s => 2 * exp (2 * ∫ w in s_m..s, ℰ w) * ∫ w in s_m..s, F_src w
    have hEYw_le_Mw : ∀ s ∈ I, √(adiabEY hS M s (w_dec s)) ≤ M_w s := by
      intro s hs_m
      refine le_of_forall_pos_le_add fun ε hε => ?_
      set E_e := exp (∫ w in s_m..s, (2 * ℰ w))
      set δ := ε / (E_e + 1)
      have hδ_pos : 0 < δ := div_pos hε (by linarith [exp_pos (∫ w in s_m..s, (2 * ℰ w))])
      let y : ℝ → ℝ := fun t => √(adiabEY hS M t (w_dec t) + δ ^ 2)
      let y' : ℝ → ℝ := fun t => if ht : t ∈ I then (hdec_pt t ht).choose_spec.choose / (2 * y t) else 0
      have hy_d : ∀ t ∈ I, HasDerivWithinAt y (y' t) I t := fun t ht => by
        dsimp only [y']; rw [dite_eq_left_of_eq_true (eq_true ht)]
        have hEY_nn : 0 ≤ adiabEY hS M t (w_dec t) := ((adiab_coord_props hS M ht (hΔ t ht)).2.2.1 (w_dec t)).2
        have h1 := ((hdec_pt t ht).choose_spec.choose_spec.2.2.1.add_const (δ ^ 2)).sqrt
          (by linarith [sq_pos_of_pos hδ_pos])
        refine h1.congr_deriv ?_; dsimp only [y]
      have hy_ode : ∀ t ∈ I, y' t ≤ (2 * ℰ t) * y t + 2 * F_src t := fun t ht => by
        dsimp only [y']; rw [dite_eq_left_of_eq_true (eq_true ht)]
        have hEY_nn : 0 ≤ adiabEY hS M t (w_dec t) := ((adiab_coord_props hS M ht (hΔ t ht)).2.2.1 (w_dec t)).2
        have hy_pos : 0 < y t := sqrt_pos.2 (by linarith [sq_pos_of_pos hδ_pos])
        rw [div_le_iff₀ (mul_pos two_pos hy_pos)]
        have h1 := (hdec_pt t ht).choose_spec.choose_spec.2.2.2
        have hsq_le : √(adiabEY hS M t (w_dec t)) ≤ y t := sqrt_le_sqrt (by linarith [sq_nonneg δ])
        have hE_le : adiabEY hS M t (w_dec t) ≤ y t ^ 2 := by
          rw [sq_sqrt (by linarith [sq_nonneg δ])]; linarith [sq_nonneg δ]
        have h2 : 2 * (2 * ℰ t) * adiabEY hS M t (w_dec t) ≤ 2 * (2 * ℰ t) * y t ^ 2 :=
          mul_le_mul_of_nonneg_left hE_le (by linarith [hℰ_nn t ht])
        have h3 : 2 * (2 * F_src t) * √(adiabEY hS M t (w_dec t)) ≤ 2 * (2 * F_src t) * y t :=
          mul_le_mul_of_nonneg_left hsq_le (by linarith [hF_nn t ht])
        nlinarith
      have h2ℰ_cont : ContinuousOn (fun t => 2 * ℰ t) I := continuousOn_const.mul hℰ_cont
      have h2F_cont : ContinuousOn (fun t => 2 * F_src t) I := continuousOn_const.mul hF_cont
      have hgr := forward_gronwall_ode hs hy_d h2ℰ_cont h2F_cont
        (fun t ht => mul_nonneg two_pos.le (hℰ_nn t ht))
        (fun t ht => mul_nonneg two_pos.le (hF_nn t ht)) hy_ode s hs_m
      have hEY0 : adiabEY hS M s_m (w_dec s_m) = 0 := by
        rw [hw_init]; simp [adiabEY, adiabUm, adiabEc, adiabEcVec, adiabFcVec, adiabX1, adiabX2]
      have hy0 : y s_m = δ := by dsimp only [y]; rw [hEY0, zero_add, sqrt_sq hδ_pos.le]
      rw [hy0, intervalIntegral.integral_const_mul 2 ℰ, intervalIntegral.integral_const_mul 2 F_src] at hgr
      have hle1 : √(adiabEY hS M s (w_dec s)) ≤ y s := sqrt_le_sqrt (by linarith [sq_nonneg δ])
      have hδE : exp (2 * ∫ w in s_m..s, ℰ w) * δ ≤ ε := by
        have hEe_eq : E_e = exp (2 * ∫ w in s_m..s, ℰ w) := by
          dsimp only [E_e]; rw [intervalIntegral.integral_const_mul]
        rw [← hEe_eq]
        have h1 : E_e / (E_e + 1) ≤ 1 := (div_le_one (by linarith [exp_pos (∫ w in s_m..s, 2 * ℰ w)])).mpr (by linarith)
        calc E_e * δ = ε * (E_e / (E_e + 1)) := by dsimp [δ]; ring
          _ ≤ ε * 1 := mul_le_mul_of_nonneg_left h1 hε.le
          _ = ε := mul_one ε
      dsimp only [M_w]; linarith
    -- Continuity and ODE inequality for `u_v` with continuous `G = ℰ * M_w + F_src`
    have hEint_cont : ContinuousOn (fun s => ∫ w in s_m..s, ℰ w) I := by
      have h1 := intervalIntegral.continuousOn_primitive_interval'
        (hℰ_cont.intervalIntegrable_of_Icc (μ := volume) hs)
        (by rw [uIcc_of_le hs]; exact left_mem_Icc.mpr hs)
      rwa [uIcc_of_le hs] at h1
    have hFint_cont : ContinuousOn (fun s => ∫ w in s_m..s, F_src w) I := by
      have h1 := intervalIntegral.continuousOn_primitive_interval'
        (hF_cont.intervalIntegrable_of_Icc (μ := volume) hs)
        (by rw [uIcc_of_le hs]; exact left_mem_Icc.mpr hs)
      rwa [uIcc_of_le hs] at h1
    have hMw_cont : ContinuousOn M_w I :=
      (continuousOn_const.mul (continuous_exp.comp_continuousOn (continuousOn_const.mul hEint_cont))).mul hFint_cont
    have hMw_nn : ∀ t ∈ I, 0 ≤ M_w t := fun t ht =>
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht.1 fun w hw => hF_nn w ⟨hw.1, hw.2.trans ht.2⟩)
    let G_u : ℝ → ℝ := fun t => ℰ t * M_w t + F_src t
    have hGu_cont : ContinuousOn G_u I := (hℰ_cont.mul hMw_cont).add hF_cont
    have hGu_nn : ∀ t ∈ I, 0 ≤ G_u t := fun t ht => add_nonneg (mul_nonneg (hℰ_nn t ht) (hMw_nn t ht)) (hF_nn t ht)
    let u_v' : ℝ → ℝ := fun t => if ht : t ∈ I then (hdec_pt t ht).choose else 0
    have huv_d : ∀ t ∈ I, HasDerivWithinAt u_v (u_v' t) I t := fun t ht => by
      dsimp only [u_v']; rw [dite_eq_left_of_eq_true (eq_true ht)]; exact (hdec_pt t ht).choose_spec.choose_spec.1
    have huv_ode : ∀ t ∈ I, |u_v' t - critSigma S M t * u_v t| ≤ ℰ t * |u_v t| + G_u t := fun t ht => by
      dsimp only [u_v', G_u]; rw [dite_eq_left_of_eq_true (eq_true ht)]
      have h1 := (hdec_pt t ht).choose_spec.choose_spec.2.1
      have h2 := mul_le_mul_of_nonneg_left (hEYw_le_Mw t ht) (hℰ_nn t ht)
      linarith
    -- Recover `√(E_Y(v)(s)) ≤ M_w s + (1/10) * |u_v s|` from `v = w_dec + (u_v / u_hom) • v_hom`!
    have hEYv_le : ∀ s ∈ I, √(adiabEY hS M s (v s)) ≤ M_w s + (1 / 10) * |u_v s| := fun s hs_m => by
      have hprops_s := adiab_coord_props hS M hs_m (hΔ s hs_m)
      have hv_eq : v s = w_dec s + α s • v_hom s := by dsimp only [w_dec]; abel
      have h1 : √(adiabEY hS M s (v s)) ≤ √(adiabEY hS M s (w_dec s)) + √(adiabEY hS M s (α s • v_hom s)) := by
        rw [hv_eq]; exact hprops_s.2.2.2.1 _ _
      have h2 : √(adiabEY hS M s (α s • v_hom s)) ≤ (1 / 10) * |u_v s| := by
        rw [hprops_s.2.2.2.2, sqrt_mul (sq_nonneg _), sqrt_sq_eq_abs]
        dsimp only [α]; rw [abs_div, abs_of_pos (huh_pos s hs_m)]
        calc |u_v s| / u_hom s * √(adiabEY hS M s (v_hom s))
            ≤ |u_v s| / u_hom s * ((1 / 10) * u_hom s) :=
              mul_le_mul_of_nonneg_left (hvh_cone s hs_m).2 (div_nonneg (abs_nonneg _) (huh_pos s hs_m).le)
          _ = (1 / 10) * |u_v s| := by field_simp [(huh_pos s hs_m).ne']
      linarith [hEYw_le_Mw s hs_m]
    -- Integral monotonicity helpers on `Icc s_m s_p`
    set E_tot := ∫ w in s_m..s_p, ℰ w
    have hEtot_nn : 0 ≤ E_tot := intervalIntegral.integral_nonneg hs hℰ_nn
    have hE_mono_left : ∀ s ∈ I, ∫ w in s_m..s, ℰ w ≤ E_tot := fun s hs_m => by
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        ((hℰ_cont.mono (Icc_subset_Icc le_rfl hs_m.2)).intervalIntegrable_of_Icc (μ := volume) hs_m.1)
        ((hℰ_cont.mono (Icc_subset_Icc hs_m.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) hs_m.2)
      have hnn : 0 ≤ ∫ w in s..s_p, ℰ w :=
        intervalIntegral.integral_nonneg hs_m.2 fun w hw => hℰ_nn w ⟨hs_m.1.trans hw.1, hw.2⟩
      dsimp only [E_tot]; linarith
    have hE_mono_right : ∀ s ∈ I, ∫ w in s..s_p, ℰ w ≤ E_tot := fun s hs_m => by
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        ((hℰ_cont.mono (Icc_subset_Icc le_rfl hs_m.2)).intervalIntegrable_of_Icc (μ := volume) hs_m.1)
        ((hℰ_cont.mono (Icc_subset_Icc hs_m.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) hs_m.2)
      have hnn : 0 ≤ ∫ w in s_m..s, ℰ w :=
        intervalIntegral.integral_nonneg hs_m.1 fun w hw => hℰ_nn w ⟨hw.1, hw.2.trans hs_m.2⟩
      dsimp only [E_tot]; linarith
    have hF_mono_left : ∀ s ∈ I, ∫ w in s_m..s, F_src w ≤ ∫ w in s_m..s_p, F_src w := fun s hs_m => by
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        ((hF_cont.mono (Icc_subset_Icc le_rfl hs_m.2)).intervalIntegrable_of_Icc (μ := volume) hs_m.1)
        ((hF_cont.mono (Icc_subset_Icc hs_m.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) hs_m.2)
      have hnn : 0 ≤ ∫ w in s..s_p, F_src w :=
        intervalIntegral.integral_nonneg hs_m.2 fun w hw => hF_nn w ⟨hs_m.1.trans hw.1, hw.2⟩
      linarith
    have hEtot_le_exp : E_tot ≤ exp E_tot := (Real.add_one_le_exp E_tot).trans' (by linarith)
    refine ⟨v, hv_cont, ⟨c_m, hv_init⟩, hv_end, hv_deriv, hv_uniq, ?_, ?_, ?_⟩
    · -- Unweighted bound
      intro s hs_m
      have hback := backward_exp_kernel_ode_ineq hs huv_d hσ_cont hℰ_cont hGu_cont hσ_nn hℰ_nn hGu_nn huv_ode s hs_m
      have hexpσ_le1 : ∀ v_t ∈ Icc s s_p, exp (-(∫ w in s..v_t, critSigma S M w)) ≤ 1 := fun v_t hvt =>
        exp_le_one_iff.2 (neg_nonpos.2 (intervalIntegral.integral_nonneg hvt.1 fun w hw =>
          hσ_nn w ⟨hs_m.1.trans hw.1, hw.2.trans hvt.2⟩))
      set F_tot := ∫ w in s_m..s_p, F_src w
      have hFtot_nn : 0 ≤ F_tot := intervalIntegral.integral_nonneg hs hF_nn
      have hMw_le : ∀ t ∈ I, M_w t ≤ 2 * exp (2 * E_tot) * F_tot := fun t ht =>
        mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [hE_mono_left t ht])) two_pos.le)
          (hF_mono_left t ht) (intervalIntegral.integral_nonneg ht.1 fun w hw => hF_nn w ⟨hw.1, hw.2.trans ht.2⟩) (by positivity)
      have hint_Gu : ∫ v_t in s..s_p, exp (-(∫ w in s..v_t, critSigma S M w)) * G_u v_t ≤
          (1 + 2 * exp (3 * E_tot)) * F_tot := by
        have hsub : Icc s s_p ⊆ I := Icc_subset_Icc hs_m.1 le_rfl
        have hSig_cont : ContinuousOn (fun v_t => ∫ w in s..v_t, critSigma S M w) (Icc s s_p) := by
          have h1 := intervalIntegral.continuousOn_primitive_interval'
            ((hσ_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) hs_m.2)
            (by rw [uIcc_of_le hs_m.2]; exact left_mem_Icc.mpr hs_m.2)
          rwa [uIcc_of_le hs_m.2] at h1
        have hle1 : ∫ v_t in s..s_p, exp (-(∫ w in s..v_t, critSigma S M w)) * G_u v_t ≤ ∫ v_t in s..s_p, G_u v_t := by
          refine intervalIntegral.integral_mono_on hs_m.2
            (((continuous_exp.comp_continuousOn hSig_cont.neg).mul (hGu_cont.mono hsub)).intervalIntegrable_of_Icc (μ := volume) hs_m.2)
            ((hGu_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) hs_m.2) fun v_t hvt => ?_
          exact (mul_le_mul_of_nonneg_right (hexpσ_le1 v_t hvt) (hGu_nn v_t (hsub hvt))).trans_eq (one_mul _)
        have hle2 : ∫ v_t in s..s_p, G_u v_t ≤ ∫ v_t in s_m..s_p, G_u v_t := by
          have hsp := intervalIntegral.integral_add_adjacent_intervals
            ((hGu_cont.mono (Icc_subset_Icc le_rfl hs_m.2)).intervalIntegrable_of_Icc (μ := volume) hs_m.1)
            ((hGu_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) hs_m.2)
          have hnn : 0 ≤ ∫ w in s_m..s, G_u w :=
            intervalIntegral.integral_nonneg hs_m.1 fun w hw => hGu_nn w ⟨hw.1, hw.2.trans hs_m.2⟩
          linarith
        have hle3 : ∫ v_t in s_m..s_p, G_u v_t ≤ (2 * exp (2 * E_tot) * F_tot) * E_tot + F_tot := by
          have hc_em : ContinuousOn (fun v_t => ℰ v_t * M_w v_t) I := hℰ_cont.mul hMw_cont
          dsimp only [G_u]
          rw [intervalIntegral.integral_add (hc_em.intervalIntegrable_of_Icc (μ := volume) hs)
            (hF_cont.intervalIntegrable_of_Icc (μ := volume) hs)]
          have h1 : ∫ v_t in s_m..s_p, ℰ v_t * M_w v_t ≤ ∫ v_t in s_m..s_p, (2 * exp (2 * E_tot) * F_tot) * ℰ v_t := by
            refine intervalIntegral.integral_mono_on hs
              (hc_em.intervalIntegrable_of_Icc (μ := volume) hs)
              ((continuousOn_const.mul hℰ_cont).intervalIntegrable_of_Icc (μ := volume) hs) fun t ht => ?_
            calc ℰ t * M_w t ≤ ℰ t * (2 * exp (2 * E_tot) * F_tot) :=
                  mul_le_mul_of_nonneg_left (hMw_le t ht) (hℰ_nn t ht)
              _ = (2 * exp (2 * E_tot) * F_tot) * ℰ t := by ring
          rw [intervalIntegral.integral_const_mul] at h1
          linarith
        have h3E : exp (2 * E_tot) * E_tot ≤ exp (3 * E_tot) := by
          calc exp (2 * E_tot) * E_tot ≤ exp (2 * E_tot) * exp E_tot :=
                mul_le_mul_of_nonneg_left hEtot_le_exp (exp_pos _).le
            _ = exp (3 * E_tot) := by rw [← exp_add]; congr 1; ring
        have hle4 : (2 * exp (2 * E_tot) * F_tot) * E_tot ≤ 2 * exp (3 * E_tot) * F_tot := by
          calc (2 * exp (2 * E_tot) * F_tot) * E_tot = 2 * (exp (2 * E_tot) * E_tot) * F_tot := by ring
            _ ≤ 2 * exp (3 * E_tot) * F_tot := by nlinarith
        linarith
      have huv_le : |u_v s| ≤ 3 * exp (4 * E_tot) * (|b| + F_tot) := by
        have h1 : exp (∫ w in s..s_p, ℰ w) ≤ exp E_tot := exp_le_exp.2 (hE_mono_right s hs_m)
        have h2 : exp (-(∫ w in s..s_p, critSigma S M w)) * |u_v s_p| ≤ |b| := by
          have : u_v s_p = b := hv_end
          rw [this]
          exact (mul_le_mul_of_nonneg_right (hexpσ_le1 s_p (right_mem_Icc.mpr hs_m.2)) (abs_nonneg b)).trans_eq (one_mul _)
        have h3 : 1 ≤ exp (3 * E_tot) := one_le_exp (by linarith)
        have h4 : exp E_tot * (|b| + (1 + 2 * exp (3 * E_tot)) * F_tot) ≤
            3 * exp (4 * E_tot) * (|b| + F_tot) := by
          have hmul : exp E_tot * exp (3 * E_tot) = exp (4 * E_tot) := by rw [← exp_add]; congr 1; ring
          have hE1 : exp E_tot ≤ exp (4 * E_tot) := exp_le_exp.2 (by linarith)
          have hF1 : exp E_tot * ((1 + 2 * exp (3 * E_tot)) * F_tot) ≤ 3 * exp (4 * E_tot) * F_tot := by
            have : exp E_tot * (1 + 2 * exp (3 * E_tot)) ≤ 3 * exp (4 * E_tot) := by linarith
            calc exp E_tot * ((1 + 2 * exp (3 * E_tot)) * F_tot)
                = (exp E_tot * (1 + 2 * exp (3 * E_tot))) * F_tot := by ring
              _ ≤ (3 * exp (4 * E_tot)) * F_tot := mul_le_mul_of_nonneg_right this hFtot_nn
              _ = 3 * exp (4 * E_tot) * F_tot := by ring
          have hb1 : exp E_tot * |b| ≤ 3 * exp (4 * E_tot) * |b| :=
            mul_le_mul_of_nonneg_right (by linarith [exp_pos (4 * E_tot)]) (abs_nonneg b)
          linarith
        have hinner_nn : 0 ≤ exp (-(∫ w in s..s_p, critSigma S M w)) * |u_v s_p| +
            ∫ v_t in s..s_p, exp (-(∫ w in s..v_t, critSigma S M w)) * G_u v_t :=
          add_nonneg (by positivity) (intervalIntegral.integral_nonneg hs_m.2 fun v_t hvt =>
            mul_nonneg (exp_pos _).le (hGu_nn v_t ⟨hs_m.1.trans hvt.1, hvt.2⟩))
        calc |u_v s| ≤ exp (∫ w in s..s_p, ℰ w) *
              (exp (-(∫ w in s..s_p, critSigma S M w)) * |u_v s_p| +
                ∫ v_t in s..s_p, exp (-(∫ w in s..v_t, critSigma S M w)) * G_u v_t) := hback
          _ ≤ exp E_tot * (|b| + (1 + 2 * exp (3 * E_tot)) * F_tot) :=
              mul_le_mul h1 (add_le_add h2 hint_Gu) hinner_nn (exp_pos _).le
          _ ≤ 3 * exp (4 * E_tot) * (|b| + F_tot) := h4
      have hMw_s : M_w s ≤ 2 * exp (4 * E_tot) * F_tot :=
        (hMw_le s hs_m).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) two_pos.le) hFtot_nn)
      have hEYs := hEYv_le s hs_m
      have hbF_nn : 0 ≤ exp (4 * E_tot) * |b| := mul_nonneg (exp_pos _).le (abs_nonneg b)
      have hFF_nn : 0 ≤ exp (4 * E_tot) * F_tot := mul_nonneg (exp_pos _).le hFtot_nn
      linarith
    · -- Weighted bound under `weight_backkernel_absorption`
      intro wt s_b h δ hmb hbe hh_nn hδ hδ_small hwtb_pos hwt_const hwt_exp hσ_lo s hs_m
      have hwt_pos : ∀ t ∈ I, 0 < wt t := fun t ht => by
        rcases le_total t s_b with hle | hge
        · rw [hwt_const t ⟨ht.1, hle⟩]; exact hwtb_pos
        · rw [hwt_exp t ⟨hge, ht.2⟩]; positivity
      have hwt_mono : MonotoneOn wt I := by
        intro t₁ ht₁ t₂ ht₂ h12
        have hform : ∀ t ∈ I, wt t = wt s_b * exp (h * max (t - s_b) 0) := fun t ht => by
          rcases le_total t s_b with hle | hge
          · rw [hwt_const t ⟨ht.1, hle⟩, max_eq_right (by linarith), mul_zero, exp_zero, mul_one]
          · rw [hwt_exp t ⟨hge, ht.2⟩, max_eq_left (by linarith)]
        rw [hform t₁ ht₁, hform t₂ ht₂]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_left
          (max_le_max_right 0 (by linarith)) hh_nn)) hwtb_pos.le
      have hwt_cont : ContinuousOn wt I := by
        have hform : EqOn wt (fun t => wt s_b * exp (h * max (t - s_b) 0)) I := fun t ht => by
          dsimp only
          rcases le_total t s_b with hle | hge
          · rw [hwt_const t ⟨ht.1, hle⟩, max_eq_right (by linarith), mul_zero, exp_zero, mul_one]
          · rw [hwt_exp t ⟨hge, ht.2⟩, max_eq_left (by linarith)]
        have hc : Continuous (fun t => wt s_b * exp (h * max (t - s_b) 0)) := by fun_prop
        exact hc.continuousOn.congr hform
      have hFw_cont : ContinuousOn (fun w => F_src w / wt w) I :=
        hF_cont.div hwt_cont fun w hw => (hwt_pos w hw).ne'
      set FW_tot := ∫ w in s_m..s_p, F_src w / wt w
      have hFWtot_nn : 0 ≤ FW_tot := intervalIntegral.integral_nonneg hs fun w hw =>
        div_nonneg (hF_nn w hw) (hwt_pos w hw).le
      have hMw_div_le : ∀ t ∈ I, M_w t / wt t ≤ 2 * exp (2 * E_tot) * FW_tot := by
        intro t ht
        have hsub : Icc s_m t ⊆ I := Icc_subset_Icc le_rfl ht.2
        have hfp := weight_forward_preservation ht.1 (by positivity : 0 ≤ 2 * exp (2 * ∫ w in s_m..t, ℰ w))
          le_rfl (fun w hw => hwt_pos w (hsub hw)) (hwt_mono.mono hsub)
          (hF_cont.mono hsub) (hwt_cont.mono hsub) (fun w hw => hF_nn w (hsub hw))
          (show M_w t ≤ 2 * exp (2 * ∫ w in s_m..t, ℰ w) * (0 + ∫ w in s_m..t, F_src w) by dsimp [M_w]; ring_nf; rfl)
        rw [zero_div, zero_add] at hfp
        have hFW_mono : ∫ w in s_m..t, F_src w / wt w ≤ FW_tot := by
          have hsp := intervalIntegral.integral_add_adjacent_intervals
            ((hFw_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) ht.1)
            ((hFw_cont.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) ht.2)
          have hnn : 0 ≤ ∫ w in t..s_p, F_src w / wt w :=
            intervalIntegral.integral_nonneg ht.2 fun w hw =>
              div_nonneg (hF_nn w ⟨ht.1.trans hw.1, hw.2⟩) (hwt_pos w ⟨ht.1.trans hw.1, hw.2⟩).le
          linarith
        exact hfp.trans (mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [hE_mono_left t ht])) two_pos.le)
          hFW_mono (intervalIntegral.integral_nonneg ht.1 fun w hw => div_nonneg (hF_nn w (hsub hw)) (hwt_pos w (hsub hw)).le)
          (by positivity))
      have hback := weighted_backward_ode_ineq hmb hbe hδ hδ_small hwtb_pos hwt_const hwt_exp
        huv_d hσ_cont hℰ_cont hGu_cont hσ_nn hℰ_nn hGu_nn huv_ode hσ_lo s hs_m
      have hint_Gw : ∫ v_t in s..s_p, G_u v_t / wt v_t ≤ (1 + 2 * exp (3 * E_tot)) * FW_tot := by
        have hGw_cont : ContinuousOn (fun v_t => G_u v_t / wt v_t) I :=
          hGu_cont.div hwt_cont fun w hw => (hwt_pos w hw).ne'
        have hle1 : ∫ v_t in s..s_p, G_u v_t / wt v_t ≤ ∫ v_t in s_m..s_p, G_u v_t / wt v_t := by
          have hsp := intervalIntegral.integral_add_adjacent_intervals
            ((hGw_cont.mono (Icc_subset_Icc le_rfl hs_m.2)).intervalIntegrable_of_Icc (μ := volume) hs_m.1)
            ((hGw_cont.mono (Icc_subset_Icc hs_m.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) hs_m.2)
          have hnn : 0 ≤ ∫ w in s_m..s, G_u w / wt w :=
            intervalIntegral.integral_nonneg hs_m.1 fun w hw =>
              div_nonneg (hGu_nn w ⟨hw.1, hw.2.trans hs_m.2⟩) (hwt_pos w ⟨hw.1, hw.2.trans hs_m.2⟩).le
          linarith
        have hc_emw : ContinuousOn (fun v_t => ℰ v_t * (M_w v_t / wt v_t)) I :=
          hℰ_cont.mul (hMw_cont.div hwt_cont fun w hw => (hwt_pos w hw).ne')
        have hsplit : ∫ v_t in s_m..s_p, G_u v_t / wt v_t =
            (∫ v_t in s_m..s_p, ℰ v_t * (M_w v_t / wt v_t)) + FW_tot := by
          have h1 : ∀ v_t, G_u v_t / wt v_t = ℰ v_t * (M_w v_t / wt v_t) + F_src v_t / wt v_t := fun v_t => by
            dsimp only [G_u]; ring
          rw [intervalIntegral.integral_congr fun v_t _ => h1 v_t,
            intervalIntegral.integral_add (hc_emw.intervalIntegrable_of_Icc (μ := volume) hs)
              (hFw_cont.intervalIntegrable_of_Icc (μ := volume) hs)]
        have hle2 : ∫ v_t in s_m..s_p, ℰ v_t * (M_w v_t / wt v_t) ≤ (2 * exp (2 * E_tot) * FW_tot) * E_tot := by
          have h1 : ∫ v_t in s_m..s_p, ℰ v_t * (M_w v_t / wt v_t) ≤
              ∫ v_t in s_m..s_p, (2 * exp (2 * E_tot) * FW_tot) * ℰ v_t := by
            refine intervalIntegral.integral_mono_on hs
              (hc_emw.intervalIntegrable_of_Icc (μ := volume) hs)
              ((continuousOn_const.mul hℰ_cont).intervalIntegrable_of_Icc (μ := volume) hs) fun t ht => ?_
            calc ℰ t * (M_w t / wt t) ≤ ℰ t * (2 * exp (2 * E_tot) * FW_tot) :=
                  mul_le_mul_of_nonneg_left (hMw_div_le t ht) (hℰ_nn t ht)
              _ = (2 * exp (2 * E_tot) * FW_tot) * ℰ t := by ring
          rwa [intervalIntegral.integral_const_mul] at h1
        have h3E : exp (2 * E_tot) * E_tot ≤ exp (3 * E_tot) := by
          calc exp (2 * E_tot) * E_tot ≤ exp (2 * E_tot) * exp E_tot :=
                mul_le_mul_of_nonneg_left hEtot_le_exp (exp_pos _).le
            _ = exp (3 * E_tot) := by rw [← exp_add]; congr 1; ring
        have hle3 : (2 * exp (2 * E_tot) * FW_tot) * E_tot ≤ 2 * exp (3 * E_tot) * FW_tot := by
          calc (2 * exp (2 * E_tot) * FW_tot) * E_tot = 2 * (exp (2 * E_tot) * E_tot) * FW_tot := by ring
            _ ≤ 2 * exp (3 * E_tot) * FW_tot := by nlinarith
        linarith
      have huv_w_le : |u_v s| / wt s ≤ 6 * exp (4 * E_tot) * (|b| / wt s_p + FW_tot) := by
        have h1 : exp (∫ w in s..s_p, ℰ w) ≤ exp E_tot := exp_le_exp.2 (hE_mono_right s hs_m)
        have huv_sp : u_v s_p = b := hv_end
        rw [huv_sp] at hback
        have hinner_nn : 0 ≤ |b| / wt s_p + ∫ v_t in s..s_p, G_u v_t / wt v_t :=
          add_nonneg (div_nonneg (abs_nonneg _) (hwt_pos s_p hsp_mem).le)
            (intervalIntegral.integral_nonneg hs_m.2 fun v_t hvt =>
              div_nonneg (hGu_nn v_t ⟨hs_m.1.trans hvt.1, hvt.2⟩) (hwt_pos v_t ⟨hs_m.1.trans hvt.1, hvt.2⟩).le)
        have hmul : exp E_tot * exp (3 * E_tot) = exp (4 * E_tot) := by rw [← exp_add]; congr 1; ring
        have hE1 : exp E_tot ≤ exp (4 * E_tot) := exp_le_exp.2 (by linarith)
        have hb_nn : 0 ≤ |b| / wt s_p := div_nonneg (abs_nonneg _) (hwt_pos s_p hsp_mem).le
        have h4 : 2 * exp E_tot * (|b| / wt s_p + (1 + 2 * exp (3 * E_tot)) * FW_tot) ≤
            6 * exp (4 * E_tot) * (|b| / wt s_p + FW_tot) := by
          have ha : 2 * exp E_tot * (|b| / wt s_p) ≤ 6 * exp (4 * E_tot) * (|b| / wt s_p) :=
            mul_le_mul_of_nonneg_right (by linarith [exp_pos (4 * E_tot)]) hb_nn
          have hb' : 2 * exp E_tot * ((1 + 2 * exp (3 * E_tot)) * FW_tot) ≤ 6 * exp (4 * E_tot) * FW_tot := by
            have : 2 * exp E_tot * (1 + 2 * exp (3 * E_tot)) ≤ 6 * exp (4 * E_tot) := by linarith
            calc 2 * exp E_tot * ((1 + 2 * exp (3 * E_tot)) * FW_tot)
                = (2 * exp E_tot * (1 + 2 * exp (3 * E_tot))) * FW_tot := by ring
              _ ≤ (6 * exp (4 * E_tot)) * FW_tot := mul_le_mul_of_nonneg_right this hFWtot_nn
              _ = 6 * exp (4 * E_tot) * FW_tot := by ring
          linarith
        calc |u_v s| / wt s ≤ 2 * exp (∫ w in s..s_p, ℰ w) * (|b| / wt s_p + ∫ v_t in s..s_p, G_u v_t / wt v_t) := hback
          _ ≤ 2 * exp E_tot * (|b| / wt s_p + (1 + 2 * exp (3 * E_tot)) * FW_tot) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 two_pos.le) (add_le_add le_rfl hint_Gw) hinner_nn (by positivity)
          _ ≤ 6 * exp (4 * E_tot) * (|b| / wt s_p + FW_tot) := h4
      have hEY_w : √(adiabEY hS M s (v s)) / wt s ≤ M_w s / wt s + (1 / 10) * (|u_v s| / wt s) := by
        have h1 := div_le_div_of_nonneg_right (hEYv_le s hs_m) (hwt_pos s hs_m).le
        linarith [show (M_w s + 1 / 10 * |u_v s|) / wt s = M_w s / wt s + 1 / 10 * (|u_v s| / wt s) by ring]
      have hMw_s : M_w s / wt s ≤ 2 * exp (4 * E_tot) * FW_tot :=
        (hMw_div_le s hs_m).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) two_pos.le) hFWtot_nn)
      have hsplit : (|u_v s| + √(adiabEY hS M s (v s))) / wt s = |u_v s| / wt s + √(adiabEY hS M s (v s)) / wt s := by ring
      have hb_nn : 0 ≤ exp (4 * E_tot) * (|b| / wt s_p) := mul_nonneg (exp_pos _).le (div_nonneg (abs_nonneg _) (hwt_pos s_p hsp_mem).le)
      have hFW_nn : 0 ≤ exp (4 * E_tot) * FW_tot := mul_nonneg (exp_pos _).le hFWtot_nn
      rw [hsplit]; linarith
    · -- Homogeneous (`g = 0`) sharp alignment + exact growth ratio
      intro hg0 s_b h ε₀ hsb hh hε₀ hbd s hs_m
      have hvi_zero : ∀ t ∈ I, v_inh t = 0 := by
        refine pair_ode_unique hS hs M hsm_mem (g := fun _ => 0) ?_ ?_ hvi_init
        · intro t ht; simpa [hg0 t ht] using hvi_deriv t ht
        · intro t _
          exact (hasDerivWithinAt_const t I (0 : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi)).congr_deriv
            (by rw [map_zero, add_zero])
      have hsub : Icc s_b s_p ⊆ I := Icc_subset_Icc hsb.1 le_rfl
      have hsI : s ∈ I := hsub hs_m
      have hcm_eq : c_m = b / u_hom s_p := by
        dsimp only [c_m]
        have : adiabUp hS M s_p (v_inh s_p) = 0 := by
          rw [hvi_zero s_p hsp_mem]; simp [adiabUp, adiabX1, adiabX2]
        rw [this, sub_zero]
      have hv_eq : v s = (b / u_hom s_p) • v_hom s := by
        dsimp only [v]; rw [hvi_zero s hsI, zero_add, hcm_eq]
      have huv_eq : u_v s = b * (u_hom s / u_hom s_p) := by
        dsimp only [u_v]; rw [hv_eq, adiabUp_smul]
        change (b / u_hom s_p) * u_hom s = b * (u_hom s / u_hom s_p); ring
      have hEYv_eq : √(adiabEY hS M s (v s)) = |u_v s| * (√(adiabEY hS M s (v_hom s)) / u_hom s) := by
        have hprops_s := adiab_coord_props hS M hsI (hΔ s hsI)
        rw [hv_eq, hprops_s.2.2.2.2, sqrt_mul (sq_nonneg _), sqrt_sq_eq_abs, huv_eq]
        rw [abs_div, abs_mul, abs_div, abs_of_pos (huh_pos s_p hsp_mem), abs_of_pos (huh_pos s hsI)]
        field_simp [(huh_pos s hsI).ne', (huh_pos s_p hsp_mem).ne']
      refine ⟨?_, u_hom s / u_hom s_p, div_pos (huh_pos s hsI) (huh_pos s_p hsp_mem), huv_eq, ?_⟩
      · rw [hEYv_eq]
        exact mul_le_mul_of_nonneg_left (hvh_sharp hsb hh hε₀ hbd s hs_m) (abs_nonneg _)
      · have hlog_neg : -log (u_hom s / u_hom s_p) = log (u_hom s_p / u_hom s) := by
          rw [Real.log_div (huh_pos s hsI).ne' (huh_pos s_p hsp_mem).ne',
            Real.log_div (huh_pos s_p hsp_mem).ne' (huh_pos s hsI).ne']; ring
        rw [hlog_neg]
        exact hvh_log s hsI

end SQG.PassageAux
