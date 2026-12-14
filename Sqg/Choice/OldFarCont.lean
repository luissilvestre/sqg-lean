/-
Time-continuity and uniform convergence in the input for:
* `lv.farXY ϱ F t dd (f t)` (`V1_ok` and the second term of `V0o_ok`), via the jointly continuous
  rotated periodic far kernel `perRotFarKernel` (`Sqg.Choice.FarKernelPer`);
* `lv.Bstar F` (continuous on `[0, lv.T]` and uniformly continuous in `F`);
* `lv.oldFar F t (P t) z - mulP (M t) z` (`V0o_ok`, first term), via the explicit linear area bound
  on the symmetric difference of nearby rotated rectangles and uniform continuity/boundedness of
  `velKernel` on compact off-lattice sets.
-/
import Sqg.Choice.FarKernelPer

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace SQG

namespace ChoiceAux

open FarKernelAux KernelAux _root_.SQG.Repr

/-! ### 1. Square `UniqueDiffOn` and oddness of `farXY` -/

lemma uniqueDiffOn_sqr {ρ : ℝ} (hρ : 0 < ρ) : UniqueDiffOn ℝ (sqr ρ) := by
  have heq : sqr ρ = Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ := by
    ext ⟨x, y⟩; simp only [sqr, mem_ofPred_eq, abs_le, mem_prod, mem_Icc]
  rw [heq]
  exact (uniqueDiffOn_Icc (by linarith : -ρ < ρ)).prod (uniqueDiffOn_Icc (by linarith : -ρ < ρ))

lemma isCompact_sqr (ρ : ℝ) : IsCompact (sqr ρ) := by
  have heq : sqr ρ = Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ := by
    ext ⟨x, y⟩; simp only [sqr, mem_ofPred_eq, abs_le, mem_prod, mem_Icc]
  rw [heq]
  exact isCompact_Icc.prod isCompact_Icc

lemma iteratedFDerivWithin_sqr_eq {ρ : ℝ} (hρ : 0 < ρ) {V : ℝ × ℝ → ℝ × ℝ}
    (hV : ContDiff ℝ ∞ V) (n : ℕ) {p : ℝ × ℝ} (hp : p ∈ sqr ρ) :
    iteratedFDerivWithin ℝ n V (sqr ρ) p = iteratedFDeriv ℝ n V p := by
  have h1 : ContDiffWithinAt ℝ n V (sqr ρ) p :=
    (hV.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)).contDiffWithinAt
  exact iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_sqr hρ)
    (hV.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) hp

/-- If `f` is even, smooth, and periodic, then `lv.farXY ϱ F t dd f` is odd. -/
lemma farXY_odd_of_even (ϱ : GevreyBump) (lv : Level) (F : ℝ → Mat2) (t : ℝ)
    {dd : ℝ} (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2)
    (hδ : 0 < lv.delta F t) (hdd : 0 < dd) (hsmall : lv.delta F t * dd < 1 / 8)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic2 f) (heven : ∀ z, f (-z) = f z)
    (p : ℝ × ℝ) :
    lv.farXY ϱ F t dd f (-p) = -lv.farXY ϱ F t dd f p := by
  have hcs := frame_e_sq_sum hpos
  rw [farXY_eq_integral_perRotFarKernel ϱ lv F t hpos hδ hdd hsmall hf hper (-p),
    farXY_eq_integral_perRotFarKernel ϱ lv F t hpos hδ hdd hsmall hf hper p, ← integral_neg]
  have hcell_neg : Neg.neg ⁻¹' cell = cell := by
    ext ⟨x, y⟩; simp only [mem_preimage, cell, mem_prod, mem_Icc, Prod.fst_neg, Prod.snd_neg]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hneg := (Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))).setIntegral_preimage_emb
    (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
    (fun y => f y • perRotFarKernel ϱ (Frame.e F t 0) (Frame.e F t 1) (lv.delta F t) dd
      (lv.chart F t (-p) - y)) cell
  rw [hcell_neg] at hneg
  rw [← hneg]
  refine setIntegral_congr_fun Repr.measurableSet_cell fun y _ => ?_
  have hchart_neg : lv.chart F t (-p) = -lv.chart F t p := by
    show (chartCLM lv F t) (-p) = -(chartCLM lv F t) p
    exact map_neg (chartCLM lv F t) p
  rw [heven y, hchart_neg, show -lv.chart F t p - -y = -(lv.chart F t p - y) by abel,
    perRotFarKernel_odd ϱ hcs hδ hdd hsmall, smul_neg]

/-! ### 2. `farXY` time-continuity and uniform convergence in `(F, f)` -/

/-- Continuity of `Frame.e F t` and `lv.delta F t` on `Icc 0 lv.T`. -/
lemma frame_e_and_delta_continuousOn (lv : Level) {M F : ℝ → Mat2}
    (hF : IsLinearFlow M lv.T F) (hMtr : ∀ t ∈ Icc 0 lv.T, (M t).trace = 0) :
    ContinuousOn (fun t => (Frame.e F t 0, Frame.e F t 1)) (Icc 0 lv.T) ∧
    ContinuousOn (lv.delta F) (Icc 0 lv.T) := by
  have hFc := linearFlow_continuousOn hF
  have hgc := frame_g_continuousOn hF
  have hgne : ∀ t ∈ Icc 0 lv.T, Frame.g F t ≠ 0 := fun t ht => (hF.g_pos hMtr ht).ne'
  have hF00 : ContinuousOn (fun t => F t 0 0) (Icc 0 lv.T) :=
    (show Continuous (fun A : Mat2 => A 0 0) by fun_prop).comp_continuousOn hFc
  have hF10 : ContinuousOn (fun t => F t 1 0) (Icc 0 lv.T) :=
    (show Continuous (fun A : Mat2 => A 1 0) by fun_prop).comp_continuousOn hFc
  constructor
  · exact (hF00.div hgc hgne).prodMk (hF10.div hgc hgne)
  · exact continuousOn_const.div hgc hgne

/-- Helper: positive lower and finite upper bounds for `lv.delta F` on `Icc 0 lv.T`. -/
lemma delta_bounds_on_Icc (lv : Level) {M F : ℝ → Mat2} (hT : 0 ≤ lv.T) (hw : 0 < lv.w)
    (hF : IsLinearFlow M lv.T F) (hMtr : ∀ t ∈ Icc 0 lv.T, (M t).trace = 0)
    {dd : ℝ} (hsmall : ∀ t ∈ Icc 0 lv.T, lv.delta F t * dd < 1 / 8) :
    ∃ δ_min δ_max : ℝ, 0 < δ_min ∧ δ_max * dd < 1 / 8 ∧
      ∀ t ∈ Icc 0 lv.T, δ_min ≤ lv.delta F t ∧ lv.delta F t ≤ δ_max := by
  have hδc := (frame_e_and_delta_continuousOn lv hF hMtr).2
  have hδpos : ∀ t ∈ Icc 0 lv.T, 0 < lv.delta F t := fun t ht =>
    div_pos hw (hF.g_pos hMtr ht)
  obtain ⟨δ_min, hδ_min_pos, hδ_lo⟩ := continuousOn_pos_lower hT hδc hδpos
  have hne : (Icc 0 lv.T).Nonempty := ⟨0, left_mem_Icc.2 hT⟩
  obtain ⟨t_max, ht_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hδc
  refine ⟨δ_min, lv.delta F t_max, hδ_min_pos, hsmall t_max ht_max, fun t ht =>
    ⟨hδ_lo t ht, hmax ht⟩⟩

/-- Uniform time-continuity of `iteratedFDerivWithin ℝ n (lv.farXY ϱ F t dd (f t))` on `sqr ρ`. -/
theorem farXY_cont_in_t (ϱ : GevreyBump) (lv : Level) {M F : ℝ → Mat2}
    (hT : 0 ≤ lv.T) (hw : 0 < lv.w) (hF : IsLinearFlow M lv.T F)
    (hMtr : ∀ t ∈ Icc 0 lv.T, (M t).trace = 0)
    {dd ρ : ℝ} (hdd : 0 < dd) (hρ : 0 < ρ)
    (hsmall : ∀ t ∈ Icc 0 lv.T, lv.delta F t * dd < 1 / 8)
    {f : ℝ → ℝ × ℝ → ℝ}
    (hf_sm : ∀ t ∈ Icc 0 lv.T, ContDiff ℝ ∞ (f t))
    (hf_per : ∀ t ∈ Icc 0 lv.T, Periodic2 (f t))
    (hf_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => f q.1 q.2) (Icc 0 lv.T ×ˢ cell)) :
    ∀ (n : ℕ), ∀ t₀ ∈ Icc 0 lv.T, ∀ ε > 0, ∃ η > 0, ∀ t ∈ Icc 0 lv.T, |t - t₀| < η →
      ∀ p ∈ sqr ρ,
        ‖iteratedFDerivWithin ℝ n (lv.farXY ϱ F t dd (f t)) (sqr ρ) p -
          iteratedFDerivWithin ℝ n (lv.farXY ϱ F t₀ dd (f t₀)) (sqr ρ) p‖ ≤ ε := by
  obtain ⟨δ_min, δ_max, hδ_min, hδ_max_sm, hδ_bd⟩ := delta_bounds_on_Icc lv hT hw hF hMtr hsmall
  have ⟨he_c, hδ_c⟩ := frame_e_and_delta_continuousOn lv hF hMtr
  intro n t₀ ht₀ ε hε
  -- Joint continuity of the integrand `(t, p, y) ↦ f t y • K_n(e(t), δ(t), p, y)` on compact `Icc 0 T × (sqr ρ × cell)`
  let K_n : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) [×n]→L[ℝ] (ℝ × ℝ) := fun q =>
    iteratedFDeriv ℝ n
      (fun p' => perRotFarKernel ϱ q.1.1.1 q.1.1.2 q.1.2 dd
        (q.1.2 • mulP (rotMat q.1.1.1 q.1.1.2) p' - q.2.2)) q.2.1
  have hKn_c := continuousOn_iteratedFDeriv_perRotFarKernel ϱ hdd hδ_min hδ_max_sm n
  let Φ : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) [×n]→L[ℝ] (ℝ × ℝ) := fun q =>
    f q.1 q.2.2 • K_n (((Frame.e F q.1 0, Frame.e F q.1 1), lv.delta F q.1), (q.2.1, q.2.2))
  let S_comp : Set (ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) := Icc 0 lv.T ×ˢ (sqr ρ ×ˢ cell)
  have hS_comp : IsCompact S_comp := isCompact_Icc.prod ((isCompact_sqr ρ).prod Repr.isCompact_cell)
  have hΦ_c : ContinuousOn Φ S_comp := by
    have hf_map : ContinuousOn (fun q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) => f q.1 q.2.2) S_comp :=
      hf_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
        (fun q hq => ⟨hq.1, hq.2.2⟩)
    have harg_c : ContinuousOn (fun q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) =>
        (((Frame.e F q.1 0, Frame.e F q.1 1), lv.delta F q.1), (q.2.1, q.2.2))) S_comp :=
      ((he_c.comp continuous_fst.continuousOn (fun (q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) (hq : q ∈ S_comp) => hq.1)).prodMk
        (hδ_c.comp continuous_fst.continuousOn (fun (q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) (hq : q ∈ S_comp) => hq.1))).prodMk
        continuous_snd.continuousOn
    have hmaps : MapsTo (fun q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) =>
        (((Frame.e F q.1 0, Frame.e F q.1 1), lv.delta F q.1), (q.2.1, q.2.2))) S_comp
        (({cs : ℝ × ℝ | cs.1 ^ 2 + cs.2 ^ 2 = 1} ×ˢ Icc δ_min δ_max) ×ˢ (univ ×ˢ cell)) := by
      rintro ⟨t, p, y⟩ ⟨ht, _, hy⟩
      have hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2 := by
        have hg := hF.g_pos hMtr ht
        unfold Frame.g at hg
        exact Real.sqrt_pos.1 hg
      exact ⟨⟨frame_e_sq_sum hpos, hδ_bd t ht⟩, ⟨mem_univ p, hy⟩⟩
    exact hf_map.smul (hKn_c.comp harg_c hmaps)
  have hΦ_uc : UniformContinuousOn Φ S_comp := hS_comp.uniformContinuousOn_of_continuous hΦ_c
  set V_cell : ℝ := volume.real cell + 1
  have hV_pos : 0 < V_cell := by
    have : 0 ≤ volume.real cell := ENNReal.toReal_nonneg
    linarith
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1 hΦ_uc (ε / V_cell) (div_pos hε hV_pos)
  refine ⟨η, hη, fun t ht htt₀ p hp => ?_⟩
  -- Rewrite both derivatives as `cell`-integrals of `Φ`
  have hrepr : ∀ s ∈ Icc 0 lv.T,
      iteratedFDerivWithin ℝ n (lv.farXY ϱ F s dd (f s)) (sqr ρ) p =
        ∫ y in cell, Φ (s, (p, y)) := fun s hs => by
    have hg := hF.g_pos hMtr hs
    have hpos : 0 < F s 0 0 ^ 2 + F s 1 0 ^ 2 := Real.sqrt_pos.1 hg
    have hcs := frame_e_sq_sum hpos
    have hδs : 0 < lv.delta F s := div_pos hw hg
    have hsm_s := hsmall s hs
    have hfar_eq : lv.farXY ϱ F s dd (f s) =
        fun q => ∫ y in cell, f s y • perRotFarKernel ϱ (Frame.e F s 0) (Frame.e F s 1)
          (lv.delta F s) dd (lv.delta F s • mulP (rotMat (Frame.e F s 0) (Frame.e F s 1)) q - y) :=
      funext (farXY_eq_integral_perRotFarKernel ϱ lv F s hpos hδs hdd hsm_s (hf_sm s hs) (hf_per s hs))
    obtain ⟨hcd, hfd⟩ := contDiff_and_iteratedFDeriv_rotConv ϱ hcs hδs hdd hsm_s (hf_sm s hs).continuous
    rw [hfar_eq, iteratedFDerivWithin_sqr_eq hρ hcd n hp, hfd n p]
  rw [hrepr t ht, hrepr t₀ ht₀]
  have hIt : IntegrableOn (fun y => Φ (t, (p, y))) cell :=
    (hΦ_c.comp (continuous_const (y := t).prodMk (continuous_const (y := p).prodMk continuous_id)).continuousOn
      (fun y hy => ⟨ht, hp, hy⟩)).integrableOn_compact Repr.isCompact_cell
  have hIt₀ : IntegrableOn (fun y => Φ (t₀, (p, y))) cell :=
    (hΦ_c.comp (continuous_const (y := t₀).prodMk (continuous_const (y := p).prodMk continuous_id)).continuousOn
      (fun y hy => ⟨ht₀, hp, hy⟩)).integrableOn_compact Repr.isCompact_cell
  rw [← integral_sub hIt hIt₀]
  have hbd : ∀ y ∈ cell, ‖Φ (t, (p, y)) - Φ (t₀, (p, y))‖ ≤ ε / V_cell := fun y hy => by
    have hd : dist (t, (p, y)) (t₀, (p, y)) < η := by
      simp only [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt htt₀ hη
    have h := huc (t, (p, y)) ⟨ht, hp, hy⟩ (t₀, (p, y)) ⟨ht₀, hp, hy⟩ hd
    rw [dist_eq_norm] at h
    exact h.le
  have hmono := (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on (hIt.sub hIt₀).norm
      (continuousOn_const.integrableOn_compact Repr.isCompact_cell) Repr.measurableSet_cell hbd)
  rw [setIntegral_const, smul_eq_mul] at hmono
  calc ‖∫ y in cell, (Φ (t, (p, y)) - Φ (t₀, (p, y)))‖
      ≤ volume.real cell * (ε / V_cell) := hmono
    _ ≤ V_cell * (ε / V_cell) := mul_le_mul_of_nonneg_right (by linarith) (div_pos hε hV_pos).le
    _ = ε := mul_div_cancel₀ ε hV_pos.ne'

/-- Uniform convergence `FieldTendsto lv.T ρ` for `lv.farXY ϱ (Fn n) t dd (fn n t)`. -/
theorem farXY_tendsto (ϱ : GevreyBump) (lv : Level)
    {Mn Fn : ℕ → ℝ → Mat2} {M F : ℝ → Mat2}
    (hT : 0 ≤ lv.T) (hw : 0 < lv.w)
    (hFn : ∀ n, IsLinearFlow (Mn n) lv.T (Fn n))
    (hMntr : ∀ n, ∀ t ∈ Icc 0 lv.T, (Mn n t).trace = 0)
    (hF : IsLinearFlow M lv.T F)
    (hMtr : ∀ t ∈ Icc 0 lv.T, (M t).trace = 0)
    (hcF : MatTendstoUniformly lv.T Fn F)
    {dd ρ : ℝ} (hdd : 0 < dd) (hρ : 0 < ρ)
    (hsmall : ∀ t ∈ Icc 0 lv.T, lv.delta F t * dd < 1 / 8)
    {fn : ℕ → ℝ → ℝ × ℝ → ℝ} {f : ℝ → ℝ × ℝ → ℝ}
    (hfn_sm : ∀ n, ∀ t ∈ Icc 0 lv.T, ContDiff ℝ ∞ (fn n t))
    (hfn_per : ∀ n, ∀ t ∈ Icc 0 lv.T, Periodic2 (fn n t))
    (hf_sm : ∀ t ∈ Icc 0 lv.T, ContDiff ℝ ∞ (f t))
    (hf_per : ∀ t ∈ Icc 0 lv.T, Periodic2 (f t))
    (hf_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => f q.1 q.2) (Icc 0 lv.T ×ˢ cell))
    (hfn_conv : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, ∀ y ∈ cell, |fn n t y - f t y| ≤ ε) :
    FieldTendsto lv.T ρ (fun n t => lv.farXY ϱ (Fn n) t dd (fn n t))
      (fun t => lv.farXY ϱ F t dd (f t)) := by
  obtain ⟨δ_min, δ_max, hδ_min, hδ_max_sm, hδ_bd⟩ := delta_bounds_on_Icc lv hT hw hF hMtr hsmall
  set δ_lo : ℝ := δ_min / 2
  set δ_hi : ℝ := (δ_max + 1 / (8 * dd)) / 2
  have hδ_lo : 0 < δ_lo := half_pos hδ_min
  have hδ_hi_sm : δ_hi * dd < 1 / 8 := by
    have : δ_max < 1 / (8 * dd) := by rw [lt_div_iff₀ (by positivity)]; linarith
    have : δ_hi < 1 / (8 * dd) := by unfold δ_hi; linarith
    calc δ_hi * dd < (1 / (8 * dd)) * dd := mul_lt_mul_of_pos_right this hdd
      _ = 1 / 8 := by field_simp [hdd.ne']
  have hgap : 0 < min (δ_min / 2) ((1 / (8 * dd) - δ_max) / 2) := by
    refine lt_min (half_pos hδ_min) ?_
    have : δ_max < 1 / (8 * dd) := by rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  obtain ⟨N_δ, hN_δ⟩ := delta_tendsto lv hT hF hMtr hcF
    (min (δ_min / 2) ((1 / (8 * dd) - δ_max) / 2)) hgap
  have hδn_bd : ∀ n ≥ N_δ, ∀ t ∈ Icc 0 lv.T, δ_lo ≤ lv.delta (Fn n) t ∧ lv.delta (Fn n) t ≤ δ_hi := by
    intro n hn t ht
    have hd := hN_δ n hn t ht
    have h1 := (abs_le.1 hd).1
    have h2 := (abs_le.1 hd).2
    have hlo := (hδ_bd t ht).1
    have hhi := (hδ_bd t ht).2
    constructor
    · have : -(δ_min / 2) ≤ lv.delta (Fn n) t - lv.delta F t := (neg_le_neg (min_le_left _ _)).trans h1
      dsimp only [δ_lo]; linarith
    · have : lv.delta (Fn n) t - lv.delta F t ≤ (1 / (8 * dd) - δ_max) / 2 := h2.trans (min_le_right _ _)
      dsimp only [δ_hi]; linarith
  -- Uniform bound on `|f t y|` on compact `Icc 0 T × cell`
  obtain ⟨Bf, hBf⟩ := (isCompact_Icc.prod Repr.isCompact_cell).exists_bound_of_continuousOn hf_cont
  set Bf1 : ℝ := max Bf 0 + 1
  have hBf1_pos : 0 < Bf1 := by positivity
  have hf_bd : ∀ t ∈ Icc 0 lv.T, ∀ y ∈ cell, |f t y| ≤ Bf1 := fun t ht y hy =>
    (Real.norm_eq_abs _ ▸ hBf (t, y) ⟨ht, hy⟩).trans (by linarith [le_max_left Bf 0])
  intro k ε hε
  let K_k : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) [×k]→L[ℝ] (ℝ × ℝ) := fun q =>
    iteratedFDeriv ℝ k
      (fun p' => perRotFarKernel ϱ q.1.1.1 q.1.1.2 q.1.2 dd
        (q.1.2 • mulP (rotMat q.1.1.1 q.1.1.2) p' - q.2.2)) q.2.1
  let D_comp : Set (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
    (({cs : ℝ × ℝ | cs.1 ^ 2 + cs.2 ^ 2 = 1} ×ˢ Icc δ_lo δ_hi) ×ˢ (sqr ρ ×ˢ cell))
  have hS1_comp : IsCompact {cs : ℝ × ℝ | cs.1 ^ 2 + cs.2 ^ 2 = 1} := by
    have hsub : {cs : ℝ × ℝ | cs.1 ^ 2 + cs.2 ^ 2 = 1} ⊆ sqr 1 := fun cs hcs => by
      have hcs' : cs.1 ^ 2 + cs.2 ^ 2 = 1 := hcs
      have h1 : |cs.1| ≤ 1 := by
        rw [← Real.sqrt_sq (abs_nonneg cs.1), sq_abs]
        exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg cs.2])).trans_eq Real.sqrt_one
      have h2 : |cs.2| ≤ 1 := by
        rw [← Real.sqrt_sq (abs_nonneg cs.2), sq_abs]
        exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg cs.1])).trans_eq Real.sqrt_one
      exact ⟨h1, h2⟩
    have hcl : IsClosed {cs : ℝ × ℝ | cs.1 ^ 2 + cs.2 ^ 2 = 1} :=
      isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
    exact (isCompact_sqr 1).of_isClosed_subset hcl hsub
  have hD_comp : IsCompact D_comp :=
    (hS1_comp.prod isCompact_Icc).prod ((isCompact_sqr ρ).prod Repr.isCompact_cell)
  have hKk_c : ContinuousOn K_k D_comp :=
    (continuousOn_iteratedFDeriv_perRotFarKernel ϱ hdd hδ_lo hδ_hi_sm k).mono
      (prod_mono Subset.rfl (prod_mono (subset_univ _) Subset.rfl))
  obtain ⟨MK, hMK⟩ := hD_comp.exists_bound_of_continuousOn hKk_c
  set MK1 : ℝ := max MK 0 + 1
  have hMK1_pos : 0 < MK1 := by positivity
  set V_cell : ℝ := volume.real cell + 1
  have hV_pos : 0 < V_cell := by
    have : 0 ≤ volume.real cell := ENNReal.toReal_nonneg; linarith
  have hKk_uc : UniformContinuousOn K_k D_comp := hD_comp.uniformContinuousOn_of_continuous hKk_c
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1 hKk_uc
    (ε / (2 * V_cell * Bf1)) (by positivity)
  obtain ⟨N_f, hN_f⟩ := hfn_conv (ε / (2 * V_cell * MK1)) (by positivity)
  obtain ⟨N_e0, hN_e0⟩ := frame_e_tendsto hT hF hMtr hcF 0 (η / 2) (half_pos hη)
  obtain ⟨N_e1, hN_e1⟩ := frame_e_tendsto hT hF hMtr hcF 1 (η / 2) (half_pos hη)
  obtain ⟨N_d, hN_d⟩ := delta_tendsto lv hT hF hMtr hcF (η / 2) (half_pos hη)
  refine ⟨max (max N_δ N_f) (max (max N_e0 N_e1) N_d), fun n hn t ht p hp => ?_⟩
  have hn_δ : N_δ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_f : N_f ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_e0 : N_e0 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hn)
  have hn_e1 : N_e1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hn)
  have hn_d : N_d ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hposF : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2 := Real.sqrt_pos.1 (hF.g_pos hMtr ht)
  have hposFn : 0 < Fn n t 0 0 ^ 2 + Fn n t 1 0 ^ 2 := Real.sqrt_pos.1 ((hFn n).g_pos (hMntr n) ht)
  have hδF_pos : 0 < lv.delta F t := div_pos hw (hF.g_pos hMtr ht)
  have hδFn_pos : 0 < lv.delta (Fn n) t := div_pos hw ((hFn n).g_pos (hMntr n) ht)
  have hδFn_sm : lv.delta (Fn n) t * dd < 1 / 8 :=
    (mul_le_mul_of_nonneg_right (hδn_bd n hn_δ t ht).2 hdd.le).trans_lt hδ_hi_sm
  -- Rewrite both derivatives as `cell`-integrals
  have hrewF : iteratedFDerivWithin ℝ k (lv.farXY ϱ F t dd (f t)) (sqr ρ) p =
      ∫ y in cell, f t y • K_k (((Frame.e F t 0, Frame.e F t 1), lv.delta F t), (p, y)) := by
    have hfar_eq : lv.farXY ϱ F t dd (f t) =
        fun q => ∫ y in cell, f t y • perRotFarKernel ϱ (Frame.e F t 0) (Frame.e F t 1)
          (lv.delta F t) dd (lv.delta F t • mulP (rotMat (Frame.e F t 0) (Frame.e F t 1)) q - y) :=
      funext (farXY_eq_integral_perRotFarKernel ϱ lv F t hposF hδF_pos hdd (hsmall t ht) (hf_sm t ht) (hf_per t ht))
    obtain ⟨hcd, hfd⟩ := contDiff_and_iteratedFDeriv_rotConv ϱ (frame_e_sq_sum hposF) hδF_pos hdd
      (hsmall t ht) (hf_sm t ht).continuous
    rw [hfar_eq, iteratedFDerivWithin_sqr_eq hρ hcd k hp, hfd k p]
  have hrewFn : iteratedFDerivWithin ℝ k (lv.farXY ϱ (Fn n) t dd (fn n t)) (sqr ρ) p =
      ∫ y in cell, fn n t y • K_k (((Frame.e (Fn n) t 0, Frame.e (Fn n) t 1), lv.delta (Fn n) t), (p, y)) := by
    have hfar_eq : lv.farXY ϱ (Fn n) t dd (fn n t) =
        fun q => ∫ y in cell, fn n t y • perRotFarKernel ϱ (Frame.e (Fn n) t 0) (Frame.e (Fn n) t 1)
          (lv.delta (Fn n) t) dd (lv.delta (Fn n) t • mulP (rotMat (Frame.e (Fn n) t 0) (Frame.e (Fn n) t 1)) q - y) :=
      funext (farXY_eq_integral_perRotFarKernel ϱ lv (Fn n) t hposFn hδFn_pos hdd hδFn_sm
        (hfn_sm n t ht) (hfn_per n t ht))
    obtain ⟨hcd, hfd⟩ := contDiff_and_iteratedFDeriv_rotConv ϱ (frame_e_sq_sum hposFn) hδFn_pos hdd
      hδFn_sm (hfn_sm n t ht).continuous
    rw [hfar_eq, iteratedFDerivWithin_sqr_eq hρ hcd k hp, hfd k p]
  rw [hrewFn, hrewF]
  have hmemF : ∀ y ∈ cell, (((Frame.e F t 0, Frame.e F t 1), lv.delta F t), (p, y)) ∈ D_comp :=
    fun y hy => ⟨⟨frame_e_sq_sum hposF, ⟨by dsimp only [δ_lo]; linarith [(hδ_bd t ht).1], by
      have : δ_max < 1 / (8 * dd) := by rw [lt_div_iff₀ (by positivity)]; linarith
      dsimp only [δ_hi]; linarith [(hδ_bd t ht).2]⟩⟩, ⟨hp, hy⟩⟩
  have hmemFn : ∀ y ∈ cell, (((Frame.e (Fn n) t 0, Frame.e (Fn n) t 1), lv.delta (Fn n) t), (p, y)) ∈ D_comp :=
    fun y hy => ⟨⟨frame_e_sq_sum hposFn, hδn_bd n hn_δ t ht⟩, ⟨hp, hy⟩⟩
  have hIF : IntegrableOn (fun y => f t y • K_k (((Frame.e F t 0, Frame.e F t 1), lv.delta F t), (p, y))) cell :=
    ((hf_sm t ht).continuous.continuousOn.smul
      (hKk_c.comp (continuous_const.prodMk (continuous_const (y := p).prodMk continuous_id)).continuousOn
        hmemF)).integrableOn_compact Repr.isCompact_cell
  have hIFn : IntegrableOn (fun y => fn n t y • K_k (((Frame.e (Fn n) t 0, Frame.e (Fn n) t 1), lv.delta (Fn n) t), (p, y))) cell :=
    ((hfn_sm n t ht).continuous.continuousOn.smul
      (hKk_c.comp (continuous_const.prodMk (continuous_const (y := p).prodMk continuous_id)).continuousOn
        hmemFn)).integrableOn_compact Repr.isCompact_cell
  rw [← integral_sub hIFn hIF]
  have hpt : ∀ y ∈ cell,
      ‖fn n t y • K_k (((Frame.e (Fn n) t 0, Frame.e (Fn n) t 1), lv.delta (Fn n) t), (p, y)) -
        f t y • K_k (((Frame.e F t 0, Frame.e F t 1), lv.delta F t), (p, y))‖ ≤ ε / V_cell := fun y hy => by
    set qn := (((Frame.e (Fn n) t 0, Frame.e (Fn n) t 1), lv.delta (Fn n) t), (p, y))
    set q := (((Frame.e F t 0, Frame.e F t 1), lv.delta F t), (p, y))
    have hsplit : fn n t y • K_k qn - f t y • K_k q =
        (fn n t y - f t y) • K_k qn + f t y • (K_k qn - K_k q) := by
      rw [sub_smul, smul_sub]; abel
    rw [hsplit]
    have h1 : ‖(fn n t y - f t y) • K_k qn‖ ≤ ε / (2 * V_cell) := by
      rw [norm_smul, Real.norm_eq_abs]
      have hKbd : ‖K_k qn‖ ≤ MK1 := (hMK qn (hmemFn y hy)).trans (by linarith [le_max_left MK 0])
      calc |fn n t y - f t y| * ‖K_k qn‖
          ≤ (ε / (2 * V_cell * MK1)) * MK1 :=
            mul_le_mul (hN_f n hn_f t ht y hy) hKbd (norm_nonneg _) (by positivity)
        _ = ε / (2 * V_cell) := by field_simp [hV_pos.ne', hMK1_pos.ne']
    have h2 : ‖f t y • (K_k qn - K_k q)‖ ≤ ε / (2 * V_cell) := by
      rw [norm_smul, Real.norm_eq_abs]
      have hdist : dist qn q < η := by
        simp only [qn, q, Prod.dist_eq, dist_self, Real.dist_eq, max_lt_iff]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hη⟩
        · linarith [hN_e0 n hn_e0 t ht]
        · linarith [hN_e1 n hn_e1 t ht]
        · linarith [hN_d n hn_d t ht]
      have hKdiff : ‖K_k qn - K_k q‖ ≤ ε / (2 * V_cell * Bf1) := by
        have h := huc qn (hmemFn y hy) q (hmemF y hy) hdist
        rw [dist_eq_norm] at h
        exact h.le
      calc |f t y| * ‖K_k qn - K_k q‖
          ≤ Bf1 * (ε / (2 * V_cell * Bf1)) :=
            mul_le_mul (hf_bd t ht y hy) hKdiff (norm_nonneg _) hBf1_pos.le
        _ = ε / (2 * V_cell) := by field_simp [hV_pos.ne', hBf1_pos.ne']
    have := (norm_add_le _ _).trans (add_le_add h1 h2)
    linarith [show ε / (2 * V_cell) + ε / (2 * V_cell) = ε / V_cell by ring]
  have hmono := (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on (hIFn.sub hIF).norm
      (continuousOn_const.integrableOn_compact Repr.isCompact_cell) Repr.measurableSet_cell hpt)
  rw [setIntegral_const, smul_eq_mul] at hmono
  calc ‖∫ y in cell, (fn n t y • K_k (((Frame.e (Fn n) t 0, Frame.e (Fn n) t 1), lv.delta (Fn n) t), (p, y)) -
        f t y • K_k (((Frame.e F t 0, Frame.e F t 1), lv.delta F t), (p, y)))‖
      ≤ volume.real cell * (ε / V_cell) := hmono
    _ ≤ V_cell * (ε / V_cell) := mul_le_mul_of_nonneg_right (by linarith) (div_pos hε hV_pos).le
    _ = ε := mul_div_cancel₀ ε hV_pos.ne'

/-- Multiplying a time-continuous smooth field on `sqr ρ` by a continuous scalar function of `t`
preserves time-continuity in every `C^n`. -/
lemma smul_gevrey_cont {T ρ : ℝ} (hρ : 0 < ρ)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 T))
    {V : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hV_sm : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (V t))
    (hV_cont : ∀ n : ℕ, ∀ t₀ ∈ Icc 0 T, ∀ ε > 0, ∃ η > 0, ∀ t ∈ Icc 0 T, |t - t₀| < η →
      ∀ p ∈ sqr ρ, ‖iteratedFDerivWithin ℝ n (V t) (sqr ρ) p -
        iteratedFDerivWithin ℝ n (V t₀) (sqr ρ) p‖ ≤ ε)
    (n : ℕ) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ t ∈ Icc 0 T, |t - t₀| < η → ∀ p ∈ sqr ρ,
      ‖iteratedFDerivWithin ℝ n (fun p' => c t • V t p') (sqr ρ) p -
        iteratedFDerivWithin ℝ n (fun p' => c t₀ • V t₀ p') (sqr ρ) p‖ ≤ ε := by
  have hVt₀_c : ContinuousOn (iteratedFDeriv ℝ n (V t₀)) (sqr ρ) :=
    ((hV_sm t₀ ht₀).continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)).continuousOn
  obtain ⟨BV, hBV⟩ := (isCompact_sqr ρ).exists_bound_of_continuousOn hVt₀_c
  set BV1 : ℝ := max BV 0 + 1
  have hBV1 : 0 < BV1 := by positivity
  set C1 : ℝ := |c t₀| + 2
  have hC1 : 0 < C1 := by positivity
  obtain ⟨η1, hη1, hV_uc⟩ := hV_cont n t₀ ht₀ (ε / (2 * C1)) (by positivity)
  have hc_at := Metric.continuousWithinAt_iff.1 (hc t₀ ht₀) (min 1 (ε / (2 * BV1)))
    (lt_min one_pos (by positivity))
  obtain ⟨η2, hη2, hc_ball⟩ := hc_at
  refine ⟨min η1 η2, lt_min hη1 hη2, fun t ht htt₀ p hp => ?_⟩
  have hcd_t : ContDiffAt ℝ n (V t) p := ((hV_sm t ht).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
  have hcd_t₀ : ContDiffAt ℝ n (V t₀) p := ((hV_sm t₀ ht₀).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
  have hrew : ∀ (s : ℝ) (hs : s ∈ Icc 0 T),
      iteratedFDerivWithin ℝ n (fun p' => c s • V s p') (sqr ρ) p =
        c s • iteratedFDerivWithin ℝ n (V s) (sqr ρ) p := fun s hs => by
    rw [iteratedFDerivWithin_sqr_eq hρ ((hV_sm s hs).const_smul (c s)) n hp,
      iteratedFDerivWithin_sqr_eq hρ (hV_sm s hs) n hp]
    change iteratedFDeriv ℝ n (c s • V s) p = c s • iteratedFDeriv ℝ n (V s) p
    exact iteratedFDeriv_const_smul_apply ((hV_sm s hs).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
  rw [hrew t ht, hrew t₀ ht₀]
  have hsplit : c t • iteratedFDerivWithin ℝ n (V t) (sqr ρ) p -
      c t₀ • iteratedFDerivWithin ℝ n (V t₀) (sqr ρ) p =
      c t • (iteratedFDerivWithin ℝ n (V t) (sqr ρ) p - iteratedFDerivWithin ℝ n (V t₀) (sqr ρ) p) +
      (c t - c t₀) • iteratedFDerivWithin ℝ n (V t₀) (sqr ρ) p := by
    rw [smul_sub, sub_smul]; abel
  rw [hsplit]
  have hcdiff : |c t - c t₀| < min 1 (ε / (2 * BV1)) := by
    have := hc_ball ht (by rw [Real.dist_eq]; exact htt₀.trans_le (min_le_right _ _))
    rwa [Real.dist_eq] at this
  have hct_le : |c t| ≤ C1 := by
    have htri := abs_sub_abs_le_abs_sub (c t) (c t₀)
    have : |c t - c t₀| ≤ 1 := hcdiff.le.trans (min_le_left _ _)
    linarith
  have ht1 : ‖c t • (iteratedFDerivWithin ℝ n (V t) (sqr ρ) p -
      iteratedFDerivWithin ℝ n (V t₀) (sqr ρ) p)‖ ≤ ε / 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |c t| * ‖iteratedFDerivWithin ℝ n (V t) (sqr ρ) p - iteratedFDerivWithin ℝ n (V t₀) (sqr ρ) p‖
        ≤ C1 * (ε / (2 * C1)) :=
          mul_le_mul hct_le (hV_uc t ht (htt₀.trans_le (min_le_left _ _)) p hp) (norm_nonneg _) hC1.le
      _ = ε / 2 := by field_simp [hC1.ne']
  have ht2 : ‖(c t - c t₀) • iteratedFDerivWithin ℝ n (V t₀) (sqr ρ) p‖ ≤ ε / 2 := by
    rw [norm_smul, Real.norm_eq_abs, iteratedFDerivWithin_sqr_eq hρ (hV_sm t₀ ht₀) n hp]
    calc |c t - c t₀| * ‖iteratedFDeriv ℝ n (V t₀) p‖
        ≤ (ε / (2 * BV1)) * BV1 :=
          mul_le_mul (hcdiff.le.trans (min_le_right _ _)) ((hBV p hp).trans (by linarith [le_max_left BV 0]))
            (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp [hBV1.ne']
  linarith [norm_add_le
    (c t • (iteratedFDerivWithin ℝ n (V t) (sqr ρ) p - iteratedFDerivWithin ℝ n (V t₀) (sqr ρ) p))
    ((c t - c t₀) • iteratedFDerivWithin ℝ n (V t₀) (sqr ρ) p)]

/-- Multiplying a `FieldTendsto` sequence by uniformly convergent continuous scalars preserves `FieldTendsto`. -/
lemma smul_fieldTendsto {T ρ : ℝ} (hρ : 0 < ρ)
    {cn : ℕ → ℝ → ℝ} {c : ℝ → ℝ}
    (hc : ContinuousOn c (Icc 0 T))
    (hcc : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, |cn n t - c t| ≤ ε)
    {Vn : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ} {V : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hVn_sm : ∀ n, ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (Vn n t))
    (hV_sm : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (V t))
    (hV_cont : ∀ n : ℕ, ∀ t₀ ∈ Icc 0 T, ∀ ε > 0, ∃ η > 0, ∀ t ∈ Icc 0 T, |t - t₀| < η →
      ∀ p ∈ sqr ρ, ‖iteratedFDerivWithin ℝ n (V t) (sqr ρ) p -
        iteratedFDerivWithin ℝ n (V t₀) (sqr ρ) p‖ ≤ ε)
    (hVt : FieldTendsto T ρ Vn V) :
    FieldTendsto T ρ (fun n t p => cn n t • Vn n t p) (fun t p => c t • V t p) := by
  obtain ⟨Bc, hBc⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  set Bc1 : ℝ := max Bc 0 + 2
  have hBc1 : 0 < Bc1 := by positivity
  intro k ε hε
  -- Uniform bound on `‖iteratedFDerivWithin ℝ k (V t) (sqr ρ) p‖` for `(t, p) ∈ Icc 0 T × sqr ρ`
  have hV_joint : ContinuousOn (fun q : ℝ × (ℝ × ℝ) =>
      iteratedFDerivWithin ℝ k (V q.1) (sqr ρ) q.2) (Icc 0 T ×ˢ sqr ρ) := by
    rintro ⟨t₀, p₀⟩ ⟨ht₀, hp₀⟩
    rw [Metric.continuousWithinAt_iff]
    intro δ hδ
    obtain ⟨η1, hη1, h1⟩ := hV_cont k t₀ ht₀ (δ / 2) (half_pos hδ)
    have hsp : ContinuousOn (iteratedFDeriv ℝ k (V t₀)) (sqr ρ) :=
      ((hV_sm t₀ ht₀).continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)).continuousOn
    obtain ⟨η2, hη2, h2⟩ := Metric.continuousWithinAt_iff.1 (hsp p₀ hp₀) (δ / 2) (half_pos hδ)
    refine ⟨min η1 η2, lt_min hη1 hη2, fun ⟨t, p⟩ ⟨ht, hp⟩ hdist => ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hdist
    have hd1 : ‖iteratedFDerivWithin ℝ k (V t) (sqr ρ) p - iteratedFDerivWithin ℝ k (V t₀) (sqr ρ) p‖ ≤ δ / 2 :=
      h1 t ht (by rw [← Real.dist_eq]; exact hdist.1.trans_le (min_le_left _ _)) p hp
    have hd2 : ‖iteratedFDerivWithin ℝ k (V t₀) (sqr ρ) p - iteratedFDerivWithin ℝ k (V t₀) (sqr ρ) p₀‖ < δ / 2 := by
      rw [iteratedFDerivWithin_sqr_eq hρ (hV_sm t₀ ht₀) k hp,
        iteratedFDerivWithin_sqr_eq hρ (hV_sm t₀ ht₀) k hp₀, ← dist_eq_norm]
      exact h2 hp (hdist.2.trans_le (min_le_right _ _))
    rw [dist_eq_norm]
    have htr := norm_sub_le_norm_sub_add_norm_sub
      (iteratedFDerivWithin ℝ k (V t) (sqr ρ) p)
      (iteratedFDerivWithin ℝ k (V t₀) (sqr ρ) p)
      (iteratedFDerivWithin ℝ k (V t₀) (sqr ρ) p₀)
    linarith
  obtain ⟨BV, hBV⟩ := (isCompact_Icc.prod (isCompact_sqr ρ)).exists_bound_of_continuousOn hV_joint
  set BV1 : ℝ := max BV 0 + 1
  have hBV1 : 0 < BV1 := by positivity
  obtain ⟨N1, hN1⟩ := hcc (min 1 (ε / (2 * BV1))) (lt_min one_pos (by positivity))
  obtain ⟨N2, hN2⟩ := hVt k (ε / (2 * Bc1)) (by positivity)
  refine ⟨max N1 N2, fun n hn t ht p hp => ?_⟩
  have hrew_n : iteratedFDerivWithin ℝ k (fun p' => cn n t • Vn n t p') (sqr ρ) p =
      cn n t • iteratedFDerivWithin ℝ k (Vn n t) (sqr ρ) p := by
    rw [iteratedFDerivWithin_sqr_eq hρ ((hVn_sm n t ht).const_smul (cn n t)) k hp,
      iteratedFDerivWithin_sqr_eq hρ (hVn_sm n t ht) k hp]
    change iteratedFDeriv ℝ k (cn n t • Vn n t) p = cn n t • iteratedFDeriv ℝ k (Vn n t) p
    exact iteratedFDeriv_const_smul_apply ((hVn_sm n t ht).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
  have hrew : iteratedFDerivWithin ℝ k (fun p' => c t • V t p') (sqr ρ) p =
      c t • iteratedFDerivWithin ℝ k (V t) (sqr ρ) p := by
    rw [iteratedFDerivWithin_sqr_eq hρ ((hV_sm t ht).const_smul (c t)) k hp,
      iteratedFDerivWithin_sqr_eq hρ (hV_sm t ht) k hp]
    change iteratedFDeriv ℝ k (c t • V t) p = c t • iteratedFDeriv ℝ k (V t) p
    exact iteratedFDeriv_const_smul_apply ((hV_sm t ht).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
  rw [hrew_n, hrew]
  have hsplit : cn n t • iteratedFDerivWithin ℝ k (Vn n t) (sqr ρ) p -
      c t • iteratedFDerivWithin ℝ k (V t) (sqr ρ) p =
      cn n t • (iteratedFDerivWithin ℝ k (Vn n t) (sqr ρ) p - iteratedFDerivWithin ℝ k (V t) (sqr ρ) p) +
      (cn n t - c t) • iteratedFDerivWithin ℝ k (V t) (sqr ρ) p := by
    rw [smul_sub, sub_smul]; abel
  rw [hsplit]
  have hc_diff := hN1 n (le_trans (le_max_left _ _) hn) t ht
  have hcn_le : |cn n t| ≤ Bc1 := by
    have hct : |c t| ≤ Bc := Real.norm_eq_abs _ ▸ hBc t ht
    have htri := abs_sub_abs_le_abs_sub (cn n t) (c t)
    linarith [hc_diff.trans (min_le_left _ _), le_max_left Bc 0]
  have ht1 : ‖cn n t • (iteratedFDerivWithin ℝ k (Vn n t) (sqr ρ) p -
      iteratedFDerivWithin ℝ k (V t) (sqr ρ) p)‖ ≤ ε / 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |cn n t| * ‖iteratedFDerivWithin ℝ k (Vn n t) (sqr ρ) p - iteratedFDerivWithin ℝ k (V t) (sqr ρ) p‖
        ≤ Bc1 * (ε / (2 * Bc1)) :=
          mul_le_mul hcn_le (hN2 n (le_trans (le_max_right _ _) hn) t ht p hp) (norm_nonneg _) hBc1.le
      _ = ε / 2 := by field_simp [hBc1.ne']
  have ht2 : ‖(cn n t - c t) • iteratedFDerivWithin ℝ k (V t) (sqr ρ) p‖ ≤ ε / 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |cn n t - c t| * ‖iteratedFDerivWithin ℝ k (V t) (sqr ρ) p‖
        ≤ (ε / (2 * BV1)) * BV1 :=
          mul_le_mul (hc_diff.trans (min_le_right _ _)) ((hBV (t, p) ⟨ht, hp⟩).trans (by linarith [le_max_left BV 0]))
            (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp [hBV1.ne']
  linarith [norm_add_le
    (cn n t • (iteratedFDerivWithin ℝ k (Vn n t) (sqr ρ) p - iteratedFDerivWithin ℝ k (V t) (sqr ρ) p))
    ((cn n t - c t) • iteratedFDerivWithin ℝ k (V t) (sqr ρ) p)]

/-! ### 3. Continuity and uniform convergence of `lv.Bstar F` -/

lemma Bstar_continuousOn (lv : Level) {M F : ℝ → Mat2}
    (hF : IsLinearFlow M lv.T F) (hMtr : ∀ t ∈ Icc 0 lv.T, (M t).trace = 0) :
    ContinuousOn (lv.Bstar F) (Icc 0 lv.T) := by
  have hgc := frame_g_continuousOn hF
  have hgne : ∀ t ∈ Icc 0 lv.T, Frame.g F t ≠ 0 := fun t ht => (hF.g_pos hMtr ht).ne'
  set cQ : ℝ := 2 + 2 * lv.Q ^ 100
  -- Rewrite `Bstar F t = g(t)^2 * (1 / R^2 + cQ * ∫_t^T g(u)^{-2} du)`
  have hrew : ∀ t ∈ Icc 0 lv.T, lv.Bstar F t =
      Frame.g F t ^ 2 * ((lv.R F ^ 2)⁻¹ + cQ * ∫ u in t..lv.T, (Frame.g F u ^ 2)⁻¹) := by
    intro t _
    unfold Level.Bstar
    have : ∫ u in t..lv.T, Frame.g F t ^ 2 / Frame.g F u ^ 2 * cQ =
        Frame.g F t ^ 2 * (cQ * ∫ u in t..lv.T, (Frame.g F u ^ 2)⁻¹) := by
      have heq : (fun u => Frame.g F t ^ 2 / Frame.g F u ^ 2 * cQ) =
          fun u => (Frame.g F t ^ 2 * cQ) * (Frame.g F u ^ 2)⁻¹ := by
        funext u; ring
      rw [heq, intervalIntegral.integral_const_mul]; ring
    change Frame.g F t ^ 2 / lv.R F ^ 2 + ∫ u in t..lv.T, Frame.g F t ^ 2 / Frame.g F u ^ 2 * cQ = _
    rw [this]; ring
  have hinv_c : ContinuousOn (fun u => (Frame.g F u ^ 2)⁻¹) (Icc 0 lv.T) :=
    (hgc.pow 2).inv₀ fun u hu => pow_ne_zero 2 (hgne u hu)
  have hint_c : ContinuousOn (fun t => ∫ u in t..lv.T, (Frame.g F u ^ 2)⁻¹) (Icc 0 lv.T) := by
    have hsplit : ∀ t ∈ Icc 0 lv.T, (∫ u in t..lv.T, (Frame.g F u ^ 2)⁻¹) =
        (∫ u in (0 : ℝ)..lv.T, (Frame.g F u ^ 2)⁻¹) - ∫ u in (0 : ℝ)..t, (Frame.g F u ^ 2)⁻¹ := by
      intro t ht
      have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := 0) (b := t) (c := lv.T)
        (hinv_c.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
        (hinv_c.mono (by rw [uIcc_of_le ht.2]; exact Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable
      linarith
    have hprim : ContinuousOn (fun t => ∫ u in (0 : ℝ)..t, (Frame.g F u ^ 2)⁻¹) (Icc 0 lv.T) := by
      have hbd := isCompact_Icc.exists_bound_of_continuousOn hinv_c
      obtain ⟨B, hB⟩ := hbd
      set B1 := max B 0 + 1
      have hB1 : 0 < B1 := by positivity
      intro t₀ ht₀
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨ε / B1, div_pos hε hB1, fun t ht hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hsub : (∫ u in (0 : ℝ)..t, (Frame.g F u ^ 2)⁻¹) - ∫ u in (0 : ℝ)..t₀, (Frame.g F u ^ 2)⁻¹ =
          ∫ u in t₀..t, (Frame.g F u ^ 2)⁻¹ := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := 0) (b := t₀) (c := t)
          (hinv_c.mono (by rw [uIcc_of_le ht₀.1]; exact Icc_subset_Icc le_rfl ht₀.2)).intervalIntegrable
          (hinv_c.mono (uIcc_subset_Icc ht₀ ht)).intervalIntegrable
        linarith
      rw [hsub]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := B1) fun u hu => by
        have hu' : u ∈ Icc 0 lv.T := uIcc_subset_Icc ht₀ ht (Ioc_subset_Icc_self hu)
        exact (hB u hu').trans (by linarith [le_max_left B 0])
      rw [Real.norm_eq_abs] at hle
      calc |∫ u in t₀..t, (Frame.g F u ^ 2)⁻¹| ≤ B1 * |t - t₀| := hle
        _ < B1 * (ε / B1) := mul_lt_mul_of_pos_left hdist hB1
        _ = ε := mul_div_cancel₀ ε hB1.ne'
    exact (continuousOn_const.sub hprim).congr hsplit
  exact ((hgc.pow 2).mul (continuousOn_const.add (continuousOn_const.mul hint_c))).congr hrew

attribute [local irreducible] Level.Dstar

lemma Bstar_tendsto (lv : Level) {M F : ℝ → Mat2} (hT : 0 ≤ lv.T)
    (hF : IsLinearFlow M lv.T F) (hMtr : ∀ t ∈ Icc 0 lv.T, (M t).trace = 0)
    {Fn : ℕ → ℝ → Mat2}
    (hFn_c : ∀ n, ContinuousOn (Frame.g (Fn n)) (Icc 0 lv.T))
    (hcF : MatTendstoUniformly lv.T Fn F) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |lv.Bstar (Fn n) t - lv.Bstar F t| ≤ ε := by
  have hgc := frame_g_continuousOn hF
  have hg_pos : ∀ t ∈ Icc 0 lv.T, 0 < Frame.g F t := fun t ht => hF.g_pos hMtr ht
  have hgt := frame_g_tendsto hcF
  obtain ⟨cQ, hcQ_eq⟩ : ∃ c : ℝ, c = 2 + 2 * lv.Q ^ 100 := ⟨_, rfl⟩
  have hcQ_pos : 0 < cQ := by
    rw [hcQ_eq]; positivity
  have hg2_c : ContinuousOn (fun t => Frame.g F t ^ 2) (Icc 0 lv.T) := hgc.pow 2
  obtain ⟨Bg, hBg_nn, hBg⟩ := continuousOn_bound hgc
  have hg2_t : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |Frame.g (Fn n) t ^ 2 - Frame.g F t ^ 2| ≤ ε := by
    have hmul := real_tendsto_unif_mul hBg_nn hBg_nn hBg hBg hgt hgt
    intro ε hε
    obtain ⟨N, hN⟩ := hmul ε hε
    exact ⟨N, fun n hn t ht => by simpa [sq] using hN n hn t ht⟩
  obtain ⟨m_g2, hm_g2, hgm2⟩ := continuousOn_pos_lower hT hg2_c (fun t ht => pow_pos (hg_pos t ht) 2)
  have hinv_t : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |(Frame.g (Fn n) t ^ 2)⁻¹ - (Frame.g F t ^ 2)⁻¹| ≤ ε :=
    real_tendsto_unif_inv hm_g2 hgm2 hg2_t
  have hinv_c : ContinuousOn (fun t => (Frame.g F t ^ 2)⁻¹) (Icc 0 lv.T) :=
    hg2_c.inv₀ fun t ht => (pow_pos (hg_pos t ht) 2).ne'
  -- Uniform convergence of `t ↦ ∫_t^T (g (Fn n) u ^ 2)⁻¹` to `t ↦ ∫_t^T (g F u ^ 2)⁻¹`
  have hint_t : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |(∫ u in t..lv.T, (Frame.g (Fn n) u ^ 2)⁻¹) - ∫ u in t..lv.T, (Frame.g F u ^ 2)⁻¹| ≤ ε := by
    intro ε hε
    obtain ⟨N1, hN1⟩ := hg2_t (m_g2 / 2) (half_pos hm_g2)
    obtain ⟨N2, hN2⟩ := hinv_t (ε / (lv.T + 1)) (by positivity)
    refine ⟨max N1 N2, fun n hn t ht => ?_⟩
    have hn1 := le_trans (le_max_left _ _) hn
    have hn2 := le_trans (le_max_right _ _) hn
    have hgn_inv_c : ContinuousOn (fun u => (Frame.g (Fn n) u ^ 2)⁻¹) (Icc 0 lv.T) :=
      ((hFn_c n).pow 2).inv₀ fun u hu => by
        change Frame.g (Fn n) u ^ 2 ≠ 0
        have h1 := hN1 n hn1 u hu
        have h2 := hgm2 u hu
        have : m_g2 / 2 ≤ Frame.g (Fn n) u ^ 2 := by linarith [(abs_le.1 h1).1]
        linarith
    have hsub_int : (∫ u in t..lv.T, (Frame.g (Fn n) u ^ 2)⁻¹) - ∫ u in t..lv.T, (Frame.g F u ^ 2)⁻¹ =
        ∫ u in t..lv.T, ((Frame.g (Fn n) u ^ 2)⁻¹ - (Frame.g F u ^ 2)⁻¹) :=
      (intervalIntegral.integral_sub
        (hgn_inv_c.mono (by rw [uIcc_of_le ht.2]; exact Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable
        (hinv_c.mono (by rw [uIcc_of_le ht.2]; exact Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable).symm
    rw [hsub_int]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (lv.T + 1)) fun u hu => by
      rw [uIoc_of_le ht.2] at hu
      rw [Real.norm_eq_abs]
      exact hN2 n hn2 u ⟨ht.1.trans hu.1.le, hu.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.2)] at hle
    calc |∫ u in t..lv.T, ((Frame.g (Fn n) u ^ 2)⁻¹ - (Frame.g F u ^ 2)⁻¹)|
        ≤ (ε / (lv.T + 1)) * (lv.T - t) := hle
      _ ≤ (ε / (lv.T + 1)) * (lv.T + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [ht.1]) (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hBstar_rew : ∀ (G : ℝ → Mat2) (t : ℝ), lv.Bstar G t =
      Frame.g G t ^ 2 * ((lv.R G ^ 2)⁻¹ + cQ * ∫ u in t..lv.T, (Frame.g G u ^ 2)⁻¹) := by
    intro G t
    unfold Level.Bstar
    rw [← hcQ_eq]
    have : ∫ u in t..lv.T, Frame.g G t ^ 2 / Frame.g G u ^ 2 * cQ =
        Frame.g G t ^ 2 * (cQ * ∫ u in t..lv.T, (Frame.g G u ^ 2)⁻¹) := by
      have heq : (fun u => Frame.g G t ^ 2 / Frame.g G u ^ 2 * cQ) =
          fun u => (Frame.g G t ^ 2 * cQ) * (Frame.g G u ^ 2)⁻¹ := by
        funext u; ring
      rw [heq, intervalIntegral.integral_const_mul]; ring
    rw [this]; ring
  have hint_c : ContinuousOn (fun t => ∫ u in t..lv.T, (Frame.g F u ^ 2)⁻¹) (Icc 0 lv.T) := by
    have hbc := Bstar_continuousOn lv hF hMtr
    have heq : ∀ t ∈ Icc 0 lv.T, (∫ u in t..lv.T, (Frame.g F u ^ 2)⁻¹) =
        (lv.Bstar F t / Frame.g F t ^ 2 - (lv.R F ^ 2)⁻¹) / cQ := fun t ht => by
      have hgne : Frame.g F t ≠ 0 := (hg_pos t ht).ne'
      rw [hBstar_rew F t]
      field_simp [hgne, hcQ_pos.ne']
      ring
    exact (((hbc.div hg2_c fun t ht => (pow_pos (hg_pos t ht) 2).ne').sub continuousOn_const).div_const
      cQ).congr heq
  -- Combine `g(t)^2 * (R^{-2} + cQ ∫_t^T g^{-2})`
  have hRinv_t : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |((lv.R (Fn n) ^ 2)⁻¹ : ℝ) - (lv.R F ^ 2)⁻¹| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hinv_t ε hε
    exact ⟨N, fun n hn _ _ => hN n hn lv.T (right_mem_Icc.2 hT)⟩
  have hQ_t : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |cQ * (∫ u in t..lv.T, (Frame.g (Fn n) u ^ 2)⁻¹) -
        cQ * (∫ u in t..lv.T, (Frame.g F u ^ 2)⁻¹)| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hint_t (ε / cQ) (div_pos hε hcQ_pos)
    refine ⟨N, fun n hn t ht => ?_⟩
    rw [← mul_sub, abs_mul, abs_of_pos hcQ_pos]
    exact (mul_le_mul_of_nonneg_left (hN n hn t ht) hcQ_pos.le).trans_eq (mul_div_cancel₀ ε hcQ_pos.ne')
  have hsum_t := real_tendsto_unif_add hRinv_t hQ_t
  obtain ⟨Bg2, hBg2_nn, hBg2⟩ := continuousOn_bound hg2_c
  obtain ⟨Bsum, hBsum_nn, hBsum⟩ :=
    continuousOn_bound (continuousOn_const.add (continuousOn_const.mul hint_c) :
      ContinuousOn (fun t => (lv.R F ^ 2)⁻¹ + cQ * ∫ u in t..lv.T, (Frame.g F u ^ 2)⁻¹) (Icc 0 lv.T))
  have hprod_t := real_tendsto_unif_mul hBg2_nn hBsum_nn hBg2 hBsum hg2_t hsum_t
  intro ε hε
  obtain ⟨N, hN⟩ := hprod_t ε hε
  refine ⟨N, fun n hn t ht => ?_⟩
  rw [hBstar_rew (Fn n) t, hBstar_rew F t]
  exact hN n hn t ht

/-! ### 4. Symmetric-difference area bound for nearby rotated rectangles -/

/-- Rotated open rectangle `{y | |(Oᵗ y).1| < R₁ ∧ |(Oᵗ y).2| < R₂}`. -/
def rotRect (c s R₁ R₂ : ℝ) : Set (ℝ × ℝ) :=
  {y : ℝ × ℝ | |(mulP (rotMat c s).transpose y).1| < R₁ ∧ |(mulP (rotMat c s).transpose y).2| < R₂}

lemma omegaPhys_eq_rotRect (lv : Level) (F : ℝ → Mat2) (t ξ : ℝ) (hδ : 0 < lv.delta F t) :
    lv.OmegaPhys F t ξ =
      rotRect (Frame.e F t 0) (Frame.e F t 1) (lv.delta F t * ξ * lv.Bstar F t)
        (lv.delta F t * ξ) := by
  ext y
  simp only [Level.OmegaPhys, Level.OmegaXY, Level.chartInv, rotRect, mem_ofPred_eq,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hδ]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have := mul_lt_mul_of_pos_left h1 hδ
      rwa [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul, ← mul_assoc] at this
    · have := mul_lt_mul_of_pos_left h2 hδ
      rwa [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] at this
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have := mul_lt_mul_of_pos_left h1 (inv_pos.2 hδ)
      rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul] at this
    · have := mul_lt_mul_of_pos_left h2 (inv_pos.2 hδ)
      rwa [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul] at this

lemma measurableSet_rotRect (c s R₁ R₂ : ℝ) : MeasurableSet (rotRect c s R₁ R₂) := by
  have hc1 : Continuous (fun y : ℝ × ℝ => |(mulP (rotMat c s).transpose y).1|) :=
    (continuous_fst.comp (mulPCLM (rotMat c s).transpose).continuous).abs
  have hc2 : Continuous (fun y : ℝ × ℝ => |(mulP (rotMat c s).transpose y).2|) :=
    (continuous_snd.comp (mulPCLM (rotMat c s).transpose).continuous).abs
  exact (isOpen_lt hc1 continuous_const).measurableSet.inter
    (isOpen_lt hc2 continuous_const).measurableSet

/-- **Area bound on the difference of two nearby rotated rectangles** (`sqg.tex` line 887). -/
lemma volume_diff_rotRect_le {c s R₁ R₂ c' s' R₁' R₂' R_max η : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1)
    (hR_max : 0 ≤ R_max)
    (hR₁_le : R₁ ≤ R_max) (hR₂_le : R₂ ≤ R_max)
    (hη_nn : 0 ≤ η)
    (hclose : |c - c'| + |s - s'| + |R₁ - R₁'| + |R₂ - R₂'| ≤ η) :
    volume.real (rotRect c s R₁ R₂ \ rotRect c' s' R₁' R₂') ≤
      8 * R_max * (2 * R_max + 1) * η := by
  set Δ : ℝ := (2 * R_max + 1) * η
  have hΔ_nn : 0 ≤ Δ := by positivity
  -- Image of `rotRect c s R₁ R₂ \ rotRect c' s' R₁' R₂'` under `Oᵗ` lies in 4 thin strips
  let S1 : Set (ℝ × ℝ) := Icc (R₁ - Δ) R₁ ×ˢ Icc (-R_max) R_max
  let S2 : Set (ℝ × ℝ) := Icc (-R₁) (-(R₁ - Δ)) ×ˢ Icc (-R_max) R_max
  let S3 : Set (ℝ × ℝ) := Icc (-R_max) R_max ×ˢ Icc (R₂ - Δ) R₂
  let S4 : Set (ℝ × ℝ) := Icc (-R_max) R_max ×ˢ Icc (-R₂) (-(R₂ - Δ))
  let U : Set (ℝ × ℝ) := (S1 ∪ S2) ∪ (S3 ∪ S4)
  have hsub : rotRect c s R₁ R₂ \ rotRect c' s' R₁' R₂' ⊆
      mulP (rotMat c s).transpose ⁻¹' U := by
    rintro y ⟨⟨hy1, hy2⟩, hnot⟩
    set u : ℝ × ℝ := mulP (rotMat c s).transpose y
    have hu1 : |u.1| < R₁ := hy1
    have hu2 : |u.2| < R₂ := hy2
    have hy_norm : ‖y‖ ≤ 2 * R_max := by
      have hel : elen y = elen u := (elen_mulP_rotMat_transpose hcs y).symm
      have hu_norm : ‖u‖ ≤ R_max := max_le (hu1.le.trans hR₁_le) (hu2.le.trans hR₂_le)
      calc ‖y‖ ≤ elen y := norm_le_elen y
        _ = elen u := hel
        _ ≤ 2 * ‖u‖ := elen_le u
        _ ≤ 2 * R_max := mul_le_mul_of_nonneg_left hu_norm (by norm_num)
    have hdiff1 : |(mulP (rotMat c' s').transpose y).1 - u.1| ≤ 2 * R_max * η := by
      have heq : (mulP (rotMat c' s').transpose y).1 - u.1 = (c' - c) * y.1 + (s' - s) * y.2 := by
        simp only [u, mulP, rotMat, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
      rw [heq]
      calc |(c' - c) * y.1 + (s' - s) * y.2|
          ≤ |c' - c| * |y.1| + |s' - s| * |y.2| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ |c' - c| * (2 * R_max) + |s' - s| * (2 * R_max) :=
            add_le_add (mul_le_mul_of_nonneg_left ((norm_fst_le y).trans hy_norm) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left ((norm_snd_le y).trans hy_norm) (abs_nonneg _))
        _ = (|c - c'| + |s - s'|) * (2 * R_max) := by rw [abs_sub_comm c' c, abs_sub_comm s' s]; ring
        _ ≤ η * (2 * R_max) :=
            mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (R₁ - R₁'), abs_nonneg (R₂ - R₂')]) (by linarith)
        _ = 2 * R_max * η := by ring
    have hdiff2 : |(mulP (rotMat c' s').transpose y).2 - u.2| ≤ 2 * R_max * η := by
      have heq : (mulP (rotMat c' s').transpose y).2 - u.2 = -(s' - s) * y.1 + (c' - c) * y.2 := by
        simp only [u, mulP, rotMat, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
      rw [heq]
      calc |-(s' - s) * y.1 + (c' - c) * y.2|
          ≤ |-(s' - s)| * |y.1| + |c' - c| * |y.2| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ = |s - s'| * |y.1| + |c - c'| * |y.2| := by rw [abs_neg, abs_sub_comm s' s, abs_sub_comm c' c]
        _ ≤ |s - s'| * (2 * R_max) + |c - c'| * (2 * R_max) :=
            add_le_add (mul_le_mul_of_nonneg_left ((norm_fst_le y).trans hy_norm) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left ((norm_snd_le y).trans hy_norm) (abs_nonneg _))
        _ ≤ η * (2 * R_max) := by
            have : |s - s'| + |c - c'| ≤ η := by linarith [abs_nonneg (R₁ - R₁'), abs_nonneg (R₂ - R₂')]
            nlinarith
        _ = 2 * R_max * η := by ring
    have hor : R₁' ≤ |(mulP (rotMat c' s').transpose y).1| ∨ R₂' ≤ |(mulP (rotMat c' s').transpose y).2| := by
      by_contra hc; push Not at hc; exact hnot hc
    have hu1_Rm : u.1 ∈ Icc (-R_max) R_max := abs_le.1 (hu1.le.trans hR₁_le)
    have hu2_Rm : u.2 ∈ Icc (-R_max) R_max := abs_le.1 (hu2.le.trans hR₂_le)
    rcases hor with h1 | h2
    · have hge : R₁ - Δ ≤ |u.1| := by
        have htri := abs_sub_abs_le_abs_sub (mulP (rotMat c' s').transpose y).1 u.1
        have hR : |R₁ - R₁'| ≤ η := by linarith [abs_nonneg (c - c'), abs_nonneg (s - s'), abs_nonneg (R₂ - R₂')]
        have : R₁ - R₁' ≤ η := (le_abs_self _).trans hR
        unfold Δ; linarith
      left
      rcases le_or_gt 0 u.1 with hnn | hneg
      · left; exact ⟨⟨by rwa [abs_of_nonneg hnn] at hge, (abs_le.1 hu1.le).2⟩, hu2_Rm⟩
      · right; exact ⟨⟨(abs_le.1 hu1.le).1, by rw [abs_of_neg hneg] at hge; linarith⟩, hu2_Rm⟩
    · have hge : R₂ - Δ ≤ |u.2| := by
        have htri := abs_sub_abs_le_abs_sub (mulP (rotMat c' s').transpose y).2 u.2
        have hR : |R₂ - R₂'| ≤ η := by linarith [abs_nonneg (c - c'), abs_nonneg (s - s'), abs_nonneg (R₁ - R₁')]
        have : R₂ - R₂' ≤ η := (le_abs_self _).trans hR
        unfold Δ; linarith
      right
      rcases le_or_gt 0 u.2 with hnn | hneg
      · left; exact ⟨hu1_Rm, ⟨by rwa [abs_of_nonneg hnn] at hge, (abs_le.1 hu2.le).2⟩⟩
      · right; exact ⟨hu1_Rm, ⟨(abs_le.1 hu2.le).1, by rw [abs_of_neg hneg] at hge; linarith⟩⟩
  have hmp : MeasurePreserving (mulP (rotMat c s).transpose) volume volume := by
    rw [rotMat_transpose]; exact measurePreserving_mulP_rotMat (by linarith [neg_sq s])
  have hbox : ∀ a b c' d' : ℝ, a ≤ b → c' ≤ d' →
      volume (Icc a b ×ˢ Icc c' d') = ENNReal.ofReal ((b - a) * (d' - c')) := fun a b c' d' hab hcd => by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (sub_nonneg.2 hab)]
  have hvol_S1 : volume S1 = ENNReal.ofReal (Δ * (2 * R_max)) := by
    rw [hbox _ _ _ _ (by linarith) (by linarith)]; congr 1; ring
  have hvol_S2 : volume S2 = ENNReal.ofReal (Δ * (2 * R_max)) := by
    rw [hbox _ _ _ _ (by linarith) (by linarith)]; congr 1; ring
  have hvol_S3 : volume S3 = ENNReal.ofReal ((2 * R_max) * Δ) := by
    rw [hbox _ _ _ _ (by linarith) (by linarith)]; congr 1; ring
  have hvol_S4 : volume S4 = ENNReal.ofReal ((2 * R_max) * Δ) := by
    rw [hbox _ _ _ _ (by linarith) (by linarith)]; congr 1; ring
  have hU_meas : MeasurableSet U :=
    ((measurableSet_Icc.prod measurableSet_Icc).union (measurableSet_Icc.prod measurableSet_Icc)).union
      ((measurableSet_Icc.prod measurableSet_Icc).union (measurableSet_Icc.prod measurableSet_Icc))
  have hU_le : volume U ≤ ENNReal.ofReal (8 * R_max * Δ) := by
    calc volume U
        ≤ volume (S1 ∪ S2) + volume (S3 ∪ S4) := measure_union_le _ _
      _ ≤ (volume S1 + volume S2) + (volume S3 + volume S4) :=
          add_le_add (measure_union_le _ _) (measure_union_le _ _)
      _ = ENNReal.ofReal (Δ * (2 * R_max)) + ENNReal.ofReal (Δ * (2 * R_max)) +
          (ENNReal.ofReal ((2 * R_max) * Δ) + ENNReal.ofReal ((2 * R_max) * Δ)) := by
          rw [hvol_S1, hvol_S2, hvol_S3, hvol_S4]
      _ = ENNReal.ofReal (8 * R_max * Δ) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hpre : volume (mulP (rotMat c s).transpose ⁻¹' U) = volume U := hmp.measure_preimage hU_meas.nullMeasurableSet
  have hle_enn : volume (rotRect c s R₁ R₂ \ rotRect c' s' R₁' R₂') ≤ ENNReal.ofReal (8 * R_max * Δ) :=
    (measure_mono hsub).trans (hpre ▸ hU_le)
  have hle_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rw [ENNReal.toReal_ofReal (by positivity)] at hle_real
  exact hle_real.trans_eq (by unfold Δ; ring)

/-! ### 5. Continuity and uniform convergence of the `oldFar` term in `V₀^o` -/

/-- The compact off-lattice annulus `{w | r ≤ elen w ∧ |w.1| ≤ π + 1/2 ∧ |w.2| ≤ π + 1/2}`
is contained in `offLattice`, so `velKernel` is bounded and uniformly continuous on it. -/
private lemma velKernel_compact_offLattice {r : ℝ} (hr : 0 < r) :
    let K_off : Set (ℝ × ℝ) := {w : ℝ × ℝ | r ≤ elen w ∧ |w.1| ≤ π + 1 / 2 ∧ |w.2| ≤ π + 1 / 2}
    IsCompact K_off ∧ ContinuousOn velKernel K_off := by
  let K_off : Set (ℝ × ℝ) := {w : ℝ × ℝ | r ≤ elen w ∧ |w.1| ≤ π + 1 / 2 ∧ |w.2| ≤ π + 1 / 2}
  have helen_c : Continuous elen := by unfold elen; fun_prop
  have hcl : IsClosed K_off :=
    (isClosed_le continuous_const helen_c).inter
      ((isClosed_le continuous_fst.abs continuous_const).inter
        (isClosed_le continuous_snd.abs continuous_const))
  have hsub_sqr : K_off ⊆ sqr (π + 1 / 2) := fun w hw => ⟨hw.2.1, hw.2.2⟩
  have hcomp : IsCompact K_off := (isCompact_sqr (π + 1 / 2)).of_isClosed_subset hcl hsub_sqr
  have hsub_off : K_off ⊆ offLattice := by
    rintro w ⟨hge, h1, h2⟩ m hm
    have hlat : latticePt m = (2 * π * (m.1 : ℝ), 2 * π * (m.2 : ℝ)) := rfl
    rw [hlat] at hm
    by_cases hm0 : m = (0, 0)
    · subst hm0
      have hw0 : w = 0 := by ext <;> simp [hm]
      rw [hw0] at hge
      simp [elen] at hge
      linarith
    · have hne : m.1 ≠ 0 ∨ m.2 ≠ 0 := by
        by_contra hc; push Not at hc; exact hm0 (Prod.ext hc.1 hc.2)
      rcases hne with hm1 | hm2
      · have h1m : (1 : ℝ) ≤ |(m.1 : ℝ)| := by exact_mod_cast Int.one_le_abs hm1
        have hw1 : |w.1| = 2 * π * |(m.1 : ℝ)| := by
          rw [congrArg Prod.fst hm, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        nlinarith [pi_gt_three]
      · have h2m : (1 : ℝ) ≤ |(m.2 : ℝ)| := by exact_mod_cast Int.one_le_abs hm2
        have hw2 : |w.2| = 2 * π * |(m.2 : ℝ)| := by
          rw [congrArg Prod.snd hm, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        nlinarith [pi_gt_three]
  exact ⟨hcomp, velKernel_contDiffOn.continuousOn.mono hsub_off⟩

/-- Core quantitative comparison between two `oldFar` integrals. -/
private lemma norm_oldFar_sub_le {c s R₁ R₂ c' s' R₁' R₂' r_sep R_max η M_P M_K δ_P δ_K : ℝ}
    {P P' : ℝ × ℝ → ℝ} {z z' : ℝ × ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (hcs' : c' ^ 2 + s' ^ 2 = 1)
    (hr : 0 < r_sep) (hR_max : 0 ≤ R_max) (hη : 0 ≤ η)
    (hMP : 0 ≤ M_P) (hMK : 0 ≤ M_K) (hδP : 0 ≤ δ_P) (hδK : 0 ≤ δ_K)
    (hR1 : r_sep ≤ R₁ ∧ R₁ ≤ R_max) (hR2 : r_sep ≤ R₂ ∧ R₂ ≤ R_max)
    (hR1' : r_sep ≤ R₁' ∧ R₁' ≤ R_max) (hR2' : r_sep ≤ R₂' ∧ R₂' ≤ R_max)
    (hclose : |c - c'| + |s - s'| + |R₁ - R₁'| + |R₂ - R₂'| ≤ η)
    (hz : ‖z‖ ≤ min (min R₁ R₂ / 4) (1 / 2)) (hz' : ‖z'‖ ≤ min (min R₁' R₂' / 4) (1 / 2))
    (hP_cont : Continuous P) (hP'_cont : Continuous P')
    (hP_bd : ∀ y ∈ cell, |P y| ≤ M_P) (hP'_bd : ∀ y ∈ cell, |P' y| ≤ M_P)
    (hP_diff : ∀ y ∈ cell, |P y - P' y| ≤ δ_P)
    (hK_bd : ∀ w : ℝ × ℝ, r_sep / 2 ≤ elen w → |w.1| ≤ π + 1 / 2 → |w.2| ≤ π + 1 / 2 → ‖velKernel w‖ ≤ M_K)
    (hK_diff : ∀ y ∈ cell, r_sep / 2 ≤ elen (z - y) → r_sep / 2 ≤ elen (z' - y) →
      ‖velKernel (z - y) - velKernel (z' - y)‖ ≤ δ_K) :
    ‖(∫ y in cell, (rotRect c s R₁ R₂)ᶜ.indicator P y • velKernel (z - y)) -
      ∫ y in cell, (rotRect c' s' R₁' R₂')ᶜ.indicator P' y • velKernel (z' - y)‖ ≤
      volume.real cell * (δ_P * M_K + M_P * δ_K) +
        (16 * R_max * (2 * R_max + 1) * η) * (M_P * M_K) := by
  let Ω := rotRect c s R₁ R₂
  let Ω' := rotRect c' s' R₁' R₂'
  have hΩ_m : MeasurableSet Ω := measurableSet_rotRect c s R₁ R₂
  have hΩ'_m : MeasurableSet Ω' := measurableSet_rotRect c' s' R₁' R₂'
  -- Separation helper: for `y ∉ rotRect ca sa Ra₁ Ra₂`, `min Ra₁ Ra₂ ≤ elen y`
  have hsep_of_not : ∀ {ca sa Ra₁ Ra₂ : ℝ}, ca ^ 2 + sa ^ 2 = 1 →
      ∀ {y : ℝ × ℝ}, y ∉ rotRect ca sa Ra₁ Ra₂ → min Ra₁ Ra₂ ≤ elen y := by
    intro ca sa Ra₁ Ra₂ hca y hy
    have hor : Ra₁ ≤ |(mulP (rotMat ca sa).transpose y).1| ∨ Ra₂ ≤ |(mulP (rotMat ca sa).transpose y).2| := by
      by_contra hc; push Not at hc; exact hy hc
    rw [← elen_mulP_rotMat_transpose hca y]
    rcases hor with h | h
    · exact ((min_le_left Ra₁ Ra₂).trans h).trans ((Real.norm_eq_abs _ ▸ norm_fst_le _).trans (norm_le_elen _))
    · exact ((min_le_right Ra₁ Ra₂).trans h).trans ((Real.norm_eq_abs _ ▸ norm_snd_le _).trans (norm_le_elen _))
  have hzy_in : ∀ {Ra₁ Ra₂ : ℝ}, r_sep ≤ Ra₁ → r_sep ≤ Ra₂ →
      ∀ {w : ℝ × ℝ}, ‖w‖ ≤ min (min Ra₁ Ra₂ / 4) (1 / 2) →
      ∀ {y : ℝ × ℝ}, y ∈ cell → min Ra₁ Ra₂ ≤ elen y →
      r_sep / 2 ≤ elen (w - y) ∧ |(w - y).1| ≤ π + 1 / 2 ∧ |(w - y).2| ≤ π + 1 / 2 := by
    intro Ra₁ Ra₂ hRa1 hRa2 w hw y hy hy_el
    have hmin_ge : r_sep ≤ min Ra₁ Ra₂ := le_min hRa1 hRa2
    have hw_el : elen w ≤ min Ra₁ Ra₂ / 2 := (elen_le w).trans (by linarith [hw.trans (min_le_left _ _)])
    have htri : elen y ≤ elen w + elen (w - y) := by
      have h1 : elen y = elen (w - (w - y)) := by congr 1; abel
      have h2 : elen (w + -(w - y)) ≤ elen w + elen (-(w - y)) := by
        unfold elen
        have hcs_sq : (w.1 * (-(w - y)).1 + w.2 * (-(w - y)).2) ^ 2 ≤
            (w.1 ^ 2 + w.2 ^ 2) * ((-(w - y)).1 ^ 2 + (-(w - y)).2 ^ 2) := by
          nlinarith [sq_nonneg (w.1 * (-(w - y)).2 - w.2 * (-(w - y)).1)]
        have hprod : w.1 * (-(w - y)).1 + w.2 * (-(w - y)).2 ≤
            √(w.1 ^ 2 + w.2 ^ 2) * √((-(w - y)).1 ^ 2 + (-(w - y)).2 ^ 2) := by
          rw [← Real.sqrt_mul (by positivity)]
          exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs_sq)
        rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
        apply Real.sqrt_le_sqrt
        rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        simp only [Prod.fst_add, Prod.snd_add]
        nlinarith
      have hneg_el : elen (-(w - y)) = elen (w - y) := by
        show √((-(w.1 - y.1)) ^ 2 + (-(w.2 - y.2)) ^ 2) = √((w.1 - y.1) ^ 2 + (w.2 - y.2) ^ 2)
        simp only [neg_sq]
      rw [h1, sub_eq_add_neg]; exact h2.trans_eq (by rw [hneg_el])
    have hw1 : |w.1| ≤ 1 / 2 := (Real.norm_eq_abs w.1 ▸ norm_fst_le w).trans (hw.trans (min_le_right _ _))
    have hw2 : |w.2| ≤ 1 / 2 := (Real.norm_eq_abs w.2 ▸ norm_snd_le w).trans (hw.trans (min_le_right _ _))
    refine ⟨by linarith, ?_, ?_⟩
    · change |w.1 - y.1| ≤ π + 1 / 2
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [abs_le.2 hy.1])
    · change |w.2 - y.2| ≤ π + 1 / 2
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [abs_le.2 hy.2])
  -- Integrability of both terms on `cell`
  have hK_off := velKernel_compact_offLattice (half_pos hr)
  have hint_gen : ∀ {ca sa Ra₁ Ra₂ : ℝ}, ca ^ 2 + sa ^ 2 = 1 → r_sep ≤ Ra₁ → r_sep ≤ Ra₂ →
      ∀ {Q : ℝ × ℝ → ℝ}, Continuous Q → ∀ {w : ℝ × ℝ}, ‖w‖ ≤ min (min Ra₁ Ra₂ / 4) (1 / 2) →
      IntegrableOn (fun y => (rotRect ca sa Ra₁ Ra₂)ᶜ.indicator Q y • velKernel (w - y)) cell := by
    intro ca sa Ra₁ Ra₂ hca hRa1 hRa2 Q hQ w hw
    have hm_set : MeasurableSet (rotRect ca sa Ra₁ Ra₂)ᶜ := (measurableSet_rotRect ca sa Ra₁ Ra₂).compl
    have hrew : (fun y => (rotRect ca sa Ra₁ Ra₂)ᶜ.indicator Q y • velKernel (w - y)) =
        (rotRect ca sa Ra₁ Ra₂)ᶜ.indicator (fun y => Q y • velKernel (w - y)) := by
      funext y; by_cases hy : y ∈ (rotRect ca sa Ra₁ Ra₂)ᶜ <;> simp [indicator, hy]
    rw [hrew, integrableOn_indicator_iff hm_set.nullMeasurableSet, inter_comm]
    have hcont : ContinuousOn (fun y => Q y • velKernel (w - y)) (cell ∩ (rotRect ca sa Ra₁ Ra₂)ᶜ) := by
      refine hQ.continuousOn.smul (hK_off.2.comp (continuous_const.sub continuous_id).continuousOn ?_)
      rintro y ⟨hy_c, hy_out⟩
      exact hzy_in hRa1 hRa2 hw hy_c (hsep_of_not hca hy_out)
    obtain ⟨BQ, hBQ⟩ := Repr.isCompact_cell.exists_bound_of_continuousOn hQ.continuousOn
    refine IntegrableOn.of_bound (measure_mono inter_subset_left |>.trans_lt (Repr.isCompact_cell.measure_lt_top (μ := volume)))
      (hcont.aestronglyMeasurable (Repr.measurableSet_cell.inter hm_set))
      ((max BQ 0 + 1) * M_K) ?_
    refine (ae_restrict_iff' (Repr.measurableSet_cell.inter hm_set)).2 (Eventually.of_forall fun y hy => ?_)
    have hK := hzy_in hRa1 hRa2 hw hy.1 (hsep_of_not hca hy.2)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ((Real.norm_eq_abs _ ▸ hBQ y hy.1).trans (by linarith [le_max_left BQ 0]))
      (hK_bd _ hK.1 hK.2.1 hK.2.2) (norm_nonneg _) (by positivity)
  have hI1 := hint_gen hcs hR1.1 hR2.1 hP_cont hz
  have hI2 := hint_gen hcs' hR1'.1 hR2'.1 hP'_cont hz'
  rw [← integral_sub hI1 hI2]
  let D_sym : Set (ℝ × ℝ) := (Ω \ Ω') ∪ (Ω' \ Ω)
  have hDsym_m : MeasurableSet D_sym := (hΩ_m.diff hΩ'_m).union (hΩ'_m.diff hΩ_m)
  have hpt : ∀ y ∈ cell,
      ‖Ωᶜ.indicator P y • velKernel (z - y) - Ω'ᶜ.indicator P' y • velKernel (z' - y)‖ ≤
        (δ_P * M_K + M_P * δ_K) + D_sym.indicator (fun _ => M_P * M_K) y := by
    intro y hy
    by_cases h1 : y ∈ Ω <;> by_cases h2 : y ∈ Ω'
    · simp only [indicator, mem_compl_iff, h1, h2, not_true_eq_false, ↓reduceIte, zero_smul, sub_self, norm_zero]
      by_cases hd : y ∈ D_sym <;> simp only [hd, ↓reduceIte] <;>
        linarith [mul_nonneg hδP hMK, mul_nonneg hMP hδK, mul_nonneg hMP hMK]
    · have hmem : y ∈ D_sym := Or.inl ⟨h1, h2⟩
      simp only [indicator, mem_compl_iff, h1, h2, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        zero_smul, zero_sub, norm_neg, hmem]
      have hK := hzy_in hR1'.1 hR2'.1 hz' hy (hsep_of_not hcs' h2)
      rw [norm_smul, Real.norm_eq_abs]
      have : |P' y| * ‖velKernel (z' - y)‖ ≤ M_P * M_K :=
        mul_le_mul (hP'_bd y hy) (hK_bd _ hK.1 hK.2.1 hK.2.2) (norm_nonneg _) hMP
      linarith [mul_nonneg hδP hMK, mul_nonneg hMP hδK]
    · have hmem : y ∈ D_sym := Or.inr ⟨h2, h1⟩
      simp only [indicator, mem_compl_iff, h1, h2, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        zero_smul, sub_zero, hmem]
      have hK := hzy_in hR1.1 hR2.1 hz hy (hsep_of_not hcs h1)
      rw [norm_smul, Real.norm_eq_abs]
      have : |P y| * ‖velKernel (z - y)‖ ≤ M_P * M_K :=
        mul_le_mul (hP_bd y hy) (hK_bd _ hK.1 hK.2.1 hK.2.2) (norm_nonneg _) hMP
      linarith [mul_nonneg hδP hMK, mul_nonneg hMP hδK]
    · simp only [indicator, mem_compl_iff, h1, h2, not_false_eq_true, ↓reduceIte]
      have hK1 := hzy_in hR1.1 hR2.1 hz hy (hsep_of_not hcs h1)
      have hK2 := hzy_in hR1'.1 hR2'.1 hz' hy (hsep_of_not hcs' h2)
      have hsplit : P y • velKernel (z - y) - P' y • velKernel (z' - y) =
          (P y - P' y) • velKernel (z - y) + P' y • (velKernel (z - y) - velKernel (z' - y)) := by
        rw [sub_smul, smul_sub]; abel
      rw [hsplit]
      have t1 : ‖(P y - P' y) • velKernel (z - y)‖ ≤ δ_P * M_K := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hP_diff y hy) (hK_bd _ hK1.1 hK1.2.1 hK1.2.2) (norm_nonneg _) hδP
      have t2 : ‖P' y • (velKernel (z - y) - velKernel (z' - y))‖ ≤ M_P * δ_K := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hP'_bd y hy) (hK_diff y hy hK1.1 hK2.1) (norm_nonneg _) hMP
      have htri := norm_add_le ((P y - P' y) • velKernel (z - y))
        (P' y • (velKernel (z - y) - velKernel (z' - y)))
      by_cases hd : y ∈ D_sym <;> simp only [hd, ↓reduceIte] <;>
        linarith [mul_nonneg hMP hMK]
  have hI_R1 : IntegrableOn (fun _ : ℝ × ℝ => δ_P * M_K + M_P * δ_K) cell :=
    continuousOn_const.integrableOn_compact Repr.isCompact_cell
  have hI_R2 : IntegrableOn (D_sym.indicator (fun _ => M_P * M_K)) cell :=
    (continuousOn_const.integrableOn_compact Repr.isCompact_cell).indicator hDsym_m
  have hmono := (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on (hI1.sub hI2).norm (hI_R1.add hI_R2) Repr.measurableSet_cell hpt)
  change ‖∫ y in cell, (Ωᶜ.indicator P y • velKernel (z - y) - Ω'ᶜ.indicator P' y • velKernel (z' - y))‖ ≤
    ∫ y in cell, ((δ_P * M_K + M_P * δ_K) + D_sym.indicator (fun _ => M_P * M_K) y) at hmono
  rw [integral_add hI_R1 hI_R2, setIntegral_const, smul_eq_mul,
    setIntegral_indicator hDsym_m, setIntegral_const, smul_eq_mul] at hmono
  have hclose' : |c' - c| + |s' - s| + |R₁' - R₁| + |R₂' - R₂| ≤ η := by
    rwa [abs_sub_comm c' c, abs_sub_comm s' s, abs_sub_comm R₁' R₁, abs_sub_comm R₂' R₂]
  have hvol1 := volume_diff_rotRect_le hcs hR_max hR1.2 hR2.2 hη hclose
  have hvol2 := volume_diff_rotRect_le hcs' hR_max hR1'.2 hR2'.2 hη hclose'
  have hvol_Dsym : volume.real (cell ∩ D_sym) ≤ 16 * R_max * (2 * R_max + 1) * η := by
    have h1 : volume (cell ∩ D_sym) ≤ volume (Ω \ Ω') + volume (Ω' \ Ω) :=
      (measure_mono inter_subset_right).trans (measure_union_le _ _)
    have hfin1 : volume (Ω \ Ω') ≠ ⊤ := by
      have hsub : Ω \ Ω' ⊆ mulP (rotMat c s).transpose ⁻¹' sqr R_max := fun y hy =>
        ⟨(hy.1.1.le.trans hR1.2), (hy.1.2.le.trans hR2.2)⟩
      have hmp : MeasurePreserving (mulP (rotMat c s).transpose) volume volume := by
        rw [rotMat_transpose]; exact measurePreserving_mulP_rotMat (by linarith [neg_sq s])
      have hpre := hmp.measure_preimage (isCompact_sqr R_max).measurableSet.nullMeasurableSet
      exact ((measure_mono hsub).trans_lt (hpre ▸ (isCompact_sqr R_max).measure_lt_top)).ne
    have hfin2 : volume (Ω' \ Ω) ≠ ⊤ := by
      have hsub : Ω' \ Ω ⊆ mulP (rotMat c' s').transpose ⁻¹' sqr R_max := fun y hy =>
        ⟨(hy.1.1.le.trans hR1'.2), (hy.1.2.le.trans hR2'.2)⟩
      have hmp : MeasurePreserving (mulP (rotMat c' s').transpose) volume volume := by
        rw [rotMat_transpose]; exact measurePreserving_mulP_rotMat (by linarith [neg_sq s'])
      have hpre := hmp.measure_preimage (isCompact_sqr R_max).measurableSet.nullMeasurableSet
      exact ((measure_mono hsub).trans_lt (hpre ▸ (isCompact_sqr R_max).measure_lt_top)).ne
    have hr_le := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin1, hfin2⟩) h1
    rw [ENNReal.toReal_add hfin1 hfin2] at hr_le
    change volume.real (cell ∩ D_sym) ≤ volume.real (Ω \ Ω') + volume.real (Ω' \ Ω) at hr_le
    linarith
  have hterm2 : volume.real (cell ∩ D_sym) * (M_P * M_K) ≤
      (16 * R_max * (2 * R_max + 1) * η) * (M_P * M_K) :=
    mul_le_mul_of_nonneg_right hvol_Dsym (mul_nonneg hMP hMK)
  linarith

/-- Joint continuity of `(t, p) ↦ lv.oldFar F t (P t) (lv.chart F t p)` on `Icc 0 lv.T ×ˢ sqr ρ`. -/
private lemma oldFar_chart_continuousOn (lv : Level) {M F : ℝ → Mat2} (hT : 0 ≤ lv.T) (hw : 0 < lv.w)
    (hF : IsLinearFlow M lv.T F) (hMtr : ∀ t ∈ Icc 0 lv.T, (M t).trace = 0)
    {ρ : ℝ} (hρ_Ds : 2 * ρ ≤ lv.Dstar / 64)
    (hB_lo : ∀ t ∈ Icc 0 lv.T, 1 / 4 ≤ lv.Bstar F t)
    (hR_hi : ∀ t ∈ Icc 0 lv.T, lv.delta F t * lv.Dstar * lv.Bstar F t ≤ 1 / 4 ∧
      lv.delta F t * lv.Dstar ≤ 1 / 4)
    {P : ℝ → ℝ × ℝ → ℝ}
    (hP_sm : ∀ t ∈ Icc 0 lv.T, Continuous (P t))
    (hP_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => P q.1 q.2) (Icc 0 lv.T ×ˢ cell)) :
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) => lv.oldFar F q.1 (P q.1) (lv.chart F q.1 q.2))
      (Icc 0 lv.T ×ˢ sqr ρ) := by
  obtain ⟨Ds, hDs_def⟩ : ∃ d : ℝ, d = lv.Dstar := ⟨_, rfl⟩
  have hDs_pos : 0 < Ds := hDs_def ▸ (exp_pos _).trans_le (D_le_Dstar lv)
  rw [← hDs_def] at hρ_Ds hR_hi
  have ⟨he_c, hδ_c⟩ := frame_e_and_delta_continuousOn lv hF hMtr
  have hδ_pos : ∀ t ∈ Icc 0 lv.T, 0 < lv.delta F t := fun t ht => div_pos hw (hF.g_pos hMtr ht)
  obtain ⟨δ_min, hδ_min, hδ_lo⟩ := continuousOn_pos_lower hT hδ_c hδ_pos
  set r_sep : ℝ := δ_min * Ds / 4
  have hr : 0 < r_sep := by positivity
  have hR_lo : ∀ t ∈ Icc 0 lv.T, r_sep ≤ lv.delta F t * Ds * lv.Bstar F t ∧
      r_sep ≤ lv.delta F t * Ds := fun t ht => by
    have hd := hδ_lo t ht
    have hB := hB_lo t ht
    have hδDs : δ_min * Ds ≤ lv.delta F t * Ds := mul_le_mul_of_nonneg_right hd hDs_pos.le
    refine ⟨?_, by dsimp only [r_sep]; linarith [mul_pos hδ_min hDs_pos]⟩
    calc r_sep = (δ_min * Ds) * (1 / 4) := by dsimp only [r_sep]; ring
      _ ≤ (lv.delta F t * Ds) * lv.Bstar F t :=
          mul_le_mul hδDs hB (by norm_num) (mul_nonneg (hδ_pos t ht).le hDs_pos.le)
  have hK_off := velKernel_compact_offLattice (half_pos hr)
  obtain ⟨MK, hMK⟩ := hK_off.1.exists_bound_of_continuousOn hK_off.2
  set MK1 : ℝ := max MK 0 + 1
  have hMK1 : 0 < MK1 := by positivity
  have hK_uc : UniformContinuousOn velKernel
      {w : ℝ × ℝ | r_sep / 2 ≤ elen w ∧ |w.1| ≤ π + 1 / 2 ∧ |w.2| ≤ π + 1 / 2} :=
    hK_off.1.uniformContinuousOn_of_continuous hK_off.2
  obtain ⟨MP, hMP⟩ := (isCompact_Icc.prod Repr.isCompact_cell).exists_bound_of_continuousOn hP_cont
  set MP1 : ℝ := max MP 0 + 1
  have hMP1 : 0 < MP1 := by positivity
  have hP_bd : ∀ t ∈ Icc 0 lv.T, ∀ y ∈ cell, |P t y| ≤ MP1 := fun t ht y hy =>
    (Real.norm_eq_abs _ ▸ hMP (t, y) ⟨ht, hy⟩).trans (by linarith [le_max_left MP 0])
  have hchart_le : ∀ t ∈ Icc 0 lv.T, ∀ p ∈ sqr ρ,
      ‖lv.chart F t p‖ ≤ min (min (lv.delta F t * Ds * lv.Bstar F t) (lv.delta F t * Ds) / 4) (1 / 2) :=
    fun t ht p hp => by
      have hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2 := Real.sqrt_pos.1 (hF.g_pos hMtr ht)
      have hδpos : 0 < lv.delta F t := hδ_pos t ht
      have hp_norm : ‖p‖ ≤ ρ := max_le hp.1 hp.2
      have hnorm : ‖lv.chart F t p‖ ≤ 2 * ρ * lv.delta F t := by
        calc ‖lv.chart F t p‖ = |lv.delta F t| * ‖mulP (rotMat (Frame.e F t 0) (Frame.e F t 1)) p‖ := norm_smul _ _
          _ ≤ lv.delta F t * (2 * ‖p‖) := by
              rw [abs_of_pos hδpos]
              exact mul_le_mul_of_nonneg_left
                ((mulPCLM _).le_opNorm p |>.trans (mul_le_mul_of_nonneg_right
                  (norm_mulPCLM_rotMat_le (frame_e_sq_sum hpos)) (norm_nonneg p))) hδpos.le
          _ ≤ 2 * ρ * lv.delta F t := by nlinarith
      have h2ρ_le : 2 * ρ * lv.delta F t ≤ (lv.delta F t * Ds) / 64 := by
        have h1 : 2 * ρ ≤ Ds / 64 := hρ_Ds
        calc 2 * ρ * lv.delta F t ≤ (Ds / 64) * lv.delta F t := mul_le_mul_of_nonneg_right h1 hδpos.le
          _ = (lv.delta F t * Ds) / 64 := by ring
      have hR1_ge : lv.delta F t * Ds / 4 ≤ lv.delta F t * Ds * lv.Bstar F t := by
        have := mul_le_mul_of_nonneg_left (hB_lo t ht) (mul_nonneg hδpos.le hDs_pos.le)
        linarith
      have hmin_ge : lv.delta F t * Ds / 4 ≤ min (lv.delta F t * Ds * lv.Bstar F t) (lv.delta F t * Ds) :=
        le_min hR1_ge (by linarith [mul_pos hδpos hDs_pos])
      have hR2_hi : lv.delta F t * Ds ≤ 1 / 4 := (hR_hi t ht).2
      have hδDs_pos : 0 < lv.delta F t * Ds := mul_pos hδpos hDs_pos
      exact hnorm.trans (le_min (by linarith) (by linarith))
  have hB_c := Bstar_continuousOn lv hF hMtr
  have hR1_c : ContinuousOn (fun t => lv.delta F t * Ds * lv.Bstar F t) (Icc 0 lv.T) :=
    (hδ_c.mul continuousOn_const).mul hB_c
  have hR2_c : ContinuousOn (fun t => lv.delta F t * Ds) (Icc 0 lv.T) :=
    hδ_c.mul continuousOn_const
  have hch_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => lv.chart F q.1 q.2) (Icc 0 lv.T ×ˢ sqr ρ) := by
    have hO_c : ContinuousOn (fun t => mulPCLM (Frame.O F t)) (Icc 0 lv.T) :=
      continuous_mulPCLM.comp_continuousOn (frame_O_continuousOn hF hMtr)
    exact (hδ_c.comp continuous_fst.continuousOn (fun (q : ℝ × (ℝ × ℝ)) (hq : q ∈ Icc 0 lv.T ×ˢ sqr ρ) => hq.1)).smul
      ((hO_c.comp continuous_fst.continuousOn (fun (q : ℝ × (ℝ × ℝ)) (hq : q ∈ Icc 0 lv.T ×ˢ sqr ρ) => hq.1)).clm_apply
        continuous_snd.continuousOn)
  have hP_uc := (isCompact_Icc.prod Repr.isCompact_cell).uniformContinuousOn_of_continuous hP_cont
  rintro ⟨t₀, p₀⟩ ⟨ht₀, hp₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set V_cell : ℝ := volume.real cell + 1
  have hV_pos : 0 < V_cell := by have : 0 ≤ volume.real cell := ENNReal.toReal_nonneg; linarith
  obtain ⟨ηK, hηK, hucK⟩ := Metric.uniformContinuousOn_iff.1 hK_uc (ε / (4 * V_cell * MP1)) (by positivity)
  obtain ⟨ηP, hηP, hucP⟩ := Metric.uniformContinuousOn_iff.1 hP_uc (ε / (4 * V_cell * MK1)) (by positivity)
  set η_rect : ℝ := ε / (64 * (MP1 * MK1))
  have hη_rect : 0 < η_rect := by positivity
  obtain ⟨d1, hd1, hch_nb⟩ := Metric.continuousWithinAt_iff.1 (hch_c (t₀, p₀) ⟨ht₀, hp₀⟩) ηK hηK
  have hquad_c : ContinuousOn (fun t =>
      |Frame.e F t 0 - Frame.e F t₀ 0| + |Frame.e F t 1 - Frame.e F t₀ 1| +
      |lv.delta F t * Ds * lv.Bstar F t - lv.delta F t₀ * Ds * lv.Bstar F t₀| +
      |lv.delta F t * Ds - lv.delta F t₀ * Ds|) (Icc 0 lv.T) :=
    ((((continuous_fst.comp_continuousOn he_c).sub continuousOn_const).abs.add
      (((continuous_snd.comp_continuousOn he_c).sub continuousOn_const).abs)).add
      ((hR1_c.sub continuousOn_const).abs)).add
      ((hR2_c.sub continuousOn_const).abs)
  obtain ⟨d2, hd2, hq_nb⟩ := Metric.continuousWithinAt_iff.1 (hquad_c t₀ ht₀) η_rect hη_rect
  refine ⟨min (min d1 d2) ηP, lt_min (lt_min hd1 hd2) hηP, fun ⟨t, p⟩ ⟨ht, hp⟩ hdist => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hpos_t : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2 := Real.sqrt_pos.1 (hF.g_pos hMtr ht)
  have hpos_t₀ : 0 < F t₀ 0 0 ^ 2 + F t₀ 1 0 ^ 2 := Real.sqrt_pos.1 (hF.g_pos hMtr ht₀)
  have hδt : 0 < lv.delta F t := hδ_pos t ht
  have hδt₀ : 0 < lv.delta F t₀ := hδ_pos t₀ ht₀
  have hq_val := hq_nb ht (hdist.1.trans_le ((min_le_left (min d1 d2) ηP).trans (min_le_right d1 d2)))
  simp only [sub_self, abs_zero, add_zero, Real.dist_eq, sub_zero] at hq_val
  have hclose : |Frame.e F t 0 - Frame.e F t₀ 0| + |Frame.e F t 1 - Frame.e F t₀ 1| +
      |lv.delta F t * Ds * lv.Bstar F t - lv.delta F t₀ * Ds * lv.Bstar F t₀| +
      |lv.delta F t * Ds - lv.delta F t₀ * Ds| ≤ η_rect :=
    (le_abs_self _).trans hq_val.le
  have hd1_lt : dist (t, p) (t₀, p₀) < d1 := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hdist.1.trans_le ((min_le_left (min d1 d2) ηP).trans (min_le_left d1 d2)),
      hdist.2.trans_le ((min_le_left (min d1 d2) ηP).trans (min_le_left d1 d2))⟩
  have hch_d : dist (lv.chart F t p) (lv.chart F t₀ p₀) < ηK := hch_nb (x := (t, p)) ⟨ht, hp⟩ hd1_lt
  rw [dist_eq_norm]
  unfold Level.oldFar
  rw [← hDs_def, omegaPhys_eq_rotRect lv F t Ds hδt, omegaPhys_eq_rotRect lv F t₀ Ds hδt₀]
  have hle := norm_oldFar_sub_le (R_max := 1 / 2) (η := η_rect) (M_P := MP1) (M_K := MK1)
    (δ_P := ε / (4 * V_cell * MK1)) (δ_K := ε / (4 * V_cell * MP1))
    (frame_e_sq_sum hpos_t) (frame_e_sq_sum hpos_t₀) hr (by norm_num) hη_rect.le
    hMP1.le hMK1.le (by positivity) (by positivity)
    ⟨(hR_lo t ht).1, (hR_hi t ht).1.trans (by norm_num)⟩
    ⟨(hR_lo t ht).2, (hR_hi t ht).2.trans (by norm_num)⟩
    ⟨(hR_lo t₀ ht₀).1, (hR_hi t₀ ht₀).1.trans (by norm_num)⟩
    ⟨(hR_lo t₀ ht₀).2, (hR_hi t₀ ht₀).2.trans (by norm_num)⟩
    hclose (hchart_le t ht p hp) (hchart_le t₀ ht₀ p₀ hp₀)
    (hP_sm t ht) (hP_sm t₀ ht₀) (hP_bd t ht) (hP_bd t₀ ht₀)
    (fun y hy => by
      have hd : dist (t, y) (t₀, y) < ηP := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hdist.1.trans_le (min_le_right _ _)
      have h := hucP (t, y) ⟨ht, hy⟩ (t₀, y) ⟨ht₀, hy⟩ hd
      rw [Real.dist_eq] at h
      exact h.le)
    (fun w hw1 hw2 hw3 => (hMK w ⟨hw1, hw2, hw3⟩).trans (by linarith [le_max_left MK 0]))
    (fun y hy h1 h2 => by
      have hzy1 : |(lv.chart F t p - y).1| ≤ π + 1 / 2 ∧ |(lv.chart F t p - y).2| ≤ π + 1 / 2 := by
        have hz := (hchart_le t ht p hp).trans (min_le_right _ _)
        have hz1 : |(lv.chart F t p).1| ≤ 1 / 2 := (Real.norm_eq_abs _ ▸ norm_fst_le _).trans hz
        have hz2 : |(lv.chart F t p).2| ≤ 1 / 2 := (Real.norm_eq_abs _ ▸ norm_snd_le _).trans hz
        exact ⟨by change |(_ : ℝ) - _| ≤ _; rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [abs_le.2 hy.1]),
               by change |(_ : ℝ) - _| ≤ _; rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [abs_le.2 hy.2])⟩
      have hzy2 : |(lv.chart F t₀ p₀ - y).1| ≤ π + 1 / 2 ∧ |(lv.chart F t₀ p₀ - y).2| ≤ π + 1 / 2 := by
        have hz := (hchart_le t₀ ht₀ p₀ hp₀).trans (min_le_right _ _)
        have hz1 : |(lv.chart F t₀ p₀).1| ≤ 1 / 2 := (Real.norm_eq_abs _ ▸ norm_fst_le _).trans hz
        have hz2 : |(lv.chart F t₀ p₀).2| ≤ 1 / 2 := (Real.norm_eq_abs _ ▸ norm_snd_le _).trans hz
        exact ⟨by change |(_ : ℝ) - _| ≤ _; rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [abs_le.2 hy.1]),
               by change |(_ : ℝ) - _| ≤ _; rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [abs_le.2 hy.2])⟩
      have hdz : dist (lv.chart F t p - y) (lv.chart F t₀ p₀ - y) < ηK := by
        rwa [dist_eq_norm, sub_sub_sub_cancel_right, ← dist_eq_norm]
      have h := hucK _ ⟨h1, hzy1.1, hzy1.2⟩ _ ⟨h2, hzy2.1, hzy2.2⟩ hdz
      rw [dist_eq_norm] at h
      exact h.le)
  refine hle.trans_lt ?_
  have ht1 : volume.real cell * (ε / (4 * V_cell * MK1) * MK1 + MP1 * (ε / (4 * V_cell * MP1))) ≤ ε / 2 := by
    have hsum : ε / (4 * V_cell * MK1) * MK1 + MP1 * (ε / (4 * V_cell * MP1)) = ε / (2 * V_cell) := by
      field_simp [hV_pos.ne', hMK1.ne', hMP1.ne']; ring
    rw [hsum]
    calc volume.real cell * (ε / (2 * V_cell)) ≤ V_cell * (ε / (2 * V_cell)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 2 := by field_simp [hV_pos.ne']
  have ht2 : 16 * (1 / 2 : ℝ) * (2 * (1 / 2 : ℝ) + 1) * η_rect * (MP1 * MK1) = ε / 4 := by
    unfold η_rect; field_simp [hMP1.ne', hMK1.ne']; ring
  linarith

/-- Continuity in space and uniform continuity in time of the first term of `V₀^o`:
`p ↦ (lv.delta F t)⁻¹ • lv.frameV F t (fun z => lv.oldFar F t (P t) z - mulP (M t) z) p`. -/
theorem oldFar_term_cont (lv : Level) {M F : ℝ → Mat2} (hT : 0 ≤ lv.T) (hw : 0 < lv.w)
    (hMc : ContinuousOn M (Icc 0 lv.T))
    (hF : IsLinearFlow M lv.T F) (hMtr : ∀ t ∈ Icc 0 lv.T, (M t).trace = 0)
    {ρ : ℝ} (hρ_Ds : 2 * ρ ≤ lv.Dstar / 64)
    (hB_lo : ∀ t ∈ Icc 0 lv.T, 1 / 4 ≤ lv.Bstar F t)
    (hR_hi : ∀ t ∈ Icc 0 lv.T, lv.delta F t * lv.Dstar * lv.Bstar F t ≤ 1 / 4 ∧
      lv.delta F t * lv.Dstar ≤ 1 / 4)
    {P : ℝ → ℝ × ℝ → ℝ}
    (hP_sm : ∀ t ∈ Icc 0 lv.T, Continuous (P t))
    (hP_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => P q.1 q.2) (Icc 0 lv.T ×ˢ cell)) :
    let V : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p =>
      (lv.delta F t)⁻¹ • lv.frameV F t (fun z => lv.oldFar F t (P t) z - mulP (M t) z) p
    (∀ t ∈ Icc 0 lv.T, ContinuousOn (V t) (sqr ρ)) ∧
    ∀ t₀ ∈ Icc 0 lv.T, ∀ ε > 0, ∃ η > 0, ∀ t ∈ Icc 0 lv.T, |t - t₀| < η →
      ∀ p ∈ sqr ρ, ‖V t p - V t₀ p‖ ≤ ε := by
  intro V
  have hδ_c := (frame_e_and_delta_continuousOn lv hF hMtr).2
  have hδ_pos : ∀ t ∈ Icc 0 lv.T, 0 < lv.delta F t := fun t ht => div_pos hw (hF.g_pos hMtr ht)
  have holdFar_cont := oldFar_chart_continuousOn lv hT hw hF hMtr hρ_Ds hB_lo hR_hi hP_sm hP_cont
  -- Hence `V : (t, p) ↦ V t p` is jointly continuous on compact `Icc 0 T × sqr ρ`!
  have hV_joint : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => V q.1 q.2) (Icc 0 lv.T ×ˢ sqr ρ) := by
    have hδne : ∀ t ∈ Icc 0 lv.T, lv.delta F t ≠ 0 := fun t ht => (hδ_pos t ht).ne'
    have hOt_c : ContinuousOn (fun t => mulPCLM (Frame.O F t).transpose) (Icc 0 lv.T) :=
      continuous_mulPCLM.comp_continuousOn
        ((show Continuous (fun A : Mat2 => A.transpose) by fun_prop).comp_continuousOn
          (frame_O_continuousOn hF hMtr))
    have hch_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => lv.chart F q.1 q.2) (Icc 0 lv.T ×ˢ sqr ρ) := by
      have hO_c : ContinuousOn (fun t => mulPCLM (Frame.O F t)) (Icc 0 lv.T) :=
        continuous_mulPCLM.comp_continuousOn (frame_O_continuousOn hF hMtr)
      exact (hδ_c.comp continuous_fst.continuousOn (fun (q : ℝ × (ℝ × ℝ)) (hq : q ∈ Icc 0 lv.T ×ˢ sqr ρ) => hq.1)).smul
        ((hO_c.comp continuous_fst.continuousOn (fun (q : ℝ × (ℝ × ℝ)) (hq : q ∈ Icc 0 lv.T ×ˢ sqr ρ) => hq.1)).clm_apply
          continuous_snd.continuousOn)
    have hMch_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => mulP (M q.1) (lv.chart F q.1 q.2))
        (Icc 0 lv.T ×ˢ sqr ρ) :=
      ((continuous_mulPCLM.comp_continuousOn hMc).comp continuous_fst.continuousOn
        (fun (q : ℝ × (ℝ × ℝ)) (hq : q ∈ Icc 0 lv.T ×ˢ sqr ρ) => hq.1)).clm_apply hch_c
    exact ((hδ_c.inv₀ hδne).comp continuous_fst.continuousOn
        (fun (q : ℝ × (ℝ × ℝ)) (hq : q ∈ Icc 0 lv.T ×ˢ sqr ρ) => hq.1)).smul
      ((hOt_c.comp continuous_fst.continuousOn
        (fun (q : ℝ × (ℝ × ℝ)) (hq : q ∈ Icc 0 lv.T ×ˢ sqr ρ) => hq.1)).clm_apply (holdFar_cont.sub hMch_c))
  constructor
  · intro t ht
    have hcomp := hV_joint.comp (continuous_const (y := t).prodMk continuous_id).continuousOn
      (fun (p : ℝ × ℝ) (hp : p ∈ sqr ρ) => show (t, p) ∈ Icc 0 lv.T ×ˢ sqr ρ from ⟨ht, hp⟩)
    exact hcomp
  · have huc := (isCompact_Icc.prod (isCompact_sqr ρ)).uniformContinuousOn_of_continuous hV_joint
    intro t₀ ht₀ ε hε
    obtain ⟨η, hη, h⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
    refine ⟨η, hη, fun t ht htt₀ p hp => ?_⟩
    have hd : dist (t, p) (t₀, p) < η := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]; exact htt₀
    have h' := h (t, p) ⟨ht, hp⟩ (t₀, p) ⟨ht₀, hp⟩ hd
    rw [dist_eq_norm] at h'
    exact h'.le

/-- Uniform convergence in `(t, p) ∈ Icc 0 lv.T × sqr ρ` of the first term of `V₀^o`. -/
theorem oldFar_term_tendsto (lv : Level)
    {Mn Fn : ℕ → ℝ → Mat2} {M F : ℝ → Mat2} (hT : 0 ≤ lv.T) (hw : 0 < lv.w)
    (hMc : ContinuousOn M (Icc 0 lv.T))
    (hFn : ∀ n, IsLinearFlow (Mn n) lv.T (Fn n))
    (hMntr : ∀ n, ∀ t ∈ Icc 0 lv.T, (Mn n t).trace = 0)
    (hF : IsLinearFlow M lv.T F) (hMtr : ∀ t ∈ Icc 0 lv.T, (M t).trace = 0)
    (hcM : MatTendstoUniformly lv.T Mn M) (hcF : MatTendstoUniformly lv.T Fn F)
    {ρ : ℝ} (hρ_nn : 0 ≤ ρ)
    (hρ_Ds : 2 * ρ ≤ lv.Dstar / 64)
    (hB_lo : ∀ t ∈ Icc 0 lv.T, 1 / 4 ≤ lv.Bstar F t)
    (hR_hi : ∀ t ∈ Icc 0 lv.T, lv.delta F t * lv.Dstar * lv.Bstar F t ≤ 1 / 4 ∧
      lv.delta F t * lv.Dstar ≤ 1 / 4)
    {Pn : ℕ → ℝ → ℝ × ℝ → ℝ} {P : ℝ → ℝ × ℝ → ℝ}
    (hPn_sm : ∀ n, ∀ t ∈ Icc 0 lv.T, Continuous (Pn n t))
    (hP_sm : ∀ t ∈ Icc 0 lv.T, Continuous (P t))
    (hP_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => P q.1 q.2) (Icc 0 lv.T ×ˢ cell))
    (hPn_conv : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, ∀ y ∈ cell, |Pn n t y - P t y| ≤ ε) :
    let V : (ℝ → Mat2) → (ℝ → Mat2) → (ℝ → ℝ × ℝ → ℝ) → ℝ → ℝ × ℝ → ℝ × ℝ :=
      fun M' F' P' t p => (lv.delta F' t)⁻¹ • lv.frameV F' t (fun z => lv.oldFar F' t (P' t) z - mulP (M' t) z) p
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, ∀ p ∈ sqr ρ,
      ‖V (Mn n) (Fn n) (Pn n) t p - V M F P t p‖ ≤ ε := by
  intro V ε hε
  obtain ⟨Ds, hDs_def⟩ : ∃ d : ℝ, d = lv.Dstar := ⟨_, rfl⟩
  have hDs_pos : 0 < Ds := hDs_def ▸ (exp_pos _).trans_le (D_le_Dstar lv)
  rw [← hDs_def] at hρ_Ds hR_hi
  have ⟨he_c, hδ_c⟩ := frame_e_and_delta_continuousOn lv hF hMtr
  have hB_c := Bstar_continuousOn lv hF hMtr
  have hδ_pos : ∀ t ∈ Icc 0 lv.T, 0 < lv.delta F t := fun t ht => div_pos hw (hF.g_pos hMtr ht)
  obtain ⟨δ_min, hδ_min, hδ_lo⟩ := continuousOn_pos_lower hT hδ_c hδ_pos
  set r_sep : ℝ := δ_min * Ds / 16
  have hr : 0 < r_sep := by positivity
  have hδ_t := delta_tendsto lv hT hF hMtr hcF
  have hB_t := Bstar_tendsto lv hT hF hMtr (fun n => frame_g_continuousOn (hFn n)) hcF
  have hR2_c : ContinuousOn (fun t => lv.delta F t * Ds) (Icc 0 lv.T) :=
    hδ_c.mul continuousOn_const
  have hR2_t : ∀ ε' > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |lv.delta (Fn n) t * Ds - lv.delta F t * Ds| ≤ ε' := fun ε' hε' => by
    obtain ⟨N, hN⟩ := hδ_t (ε' / Ds) (div_pos hε' hDs_pos)
    refine ⟨N, fun n hn t ht => ?_⟩
    rw [← sub_mul, abs_mul, abs_of_pos hDs_pos]
    exact (mul_le_mul_of_nonneg_right (hN n hn t ht) hDs_pos.le).trans_eq (div_mul_cancel₀ ε' hDs_pos.ne')
  obtain ⟨BR2, hBR2_nn, hBR2⟩ := continuousOn_bound hR2_c
  obtain ⟨BB, hBB_nn, hBB⟩ := continuousOn_bound hB_c
  have hR1_t : ∀ ε' > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |lv.delta (Fn n) t * Ds * lv.Bstar (Fn n) t - lv.delta F t * Ds * lv.Bstar F t| ≤ ε' :=
    real_tendsto_unif_mul hBR2_nn hBB_nn hBR2 hBB hR2_t hB_t
  -- Uniform bounds on `P`, `velKernel` on `K_off(r_sep / 2)`, `M`, and `δ`
  have hK_off := velKernel_compact_offLattice (half_pos hr)
  obtain ⟨MK, hMK⟩ := hK_off.1.exists_bound_of_continuousOn hK_off.2
  set MK1 : ℝ := max MK 0 + 1
  have hMK1 : 0 < MK1 := by positivity
  have hK_uc := hK_off.1.uniformContinuousOn_of_continuous hK_off.2
  obtain ⟨MP, hMP⟩ := (isCompact_Icc.prod Repr.isCompact_cell).exists_bound_of_continuousOn hP_cont
  set MP1 : ℝ := max MP 0 + 2
  have hMP1 : 0 < MP1 := by positivity
  have hP_bd : ∀ t ∈ Icc 0 lv.T, ∀ y ∈ cell, |P t y| ≤ MP1 := fun t ht y hy =>
    (Real.norm_eq_abs _ ▸ hMP (t, y) ⟨ht, hy⟩).trans (by linarith [le_max_left MP 0])
  obtain ⟨BM, hBM⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuous_mulPCLM.comp_continuousOn hMc)
  set BM1 : ℝ := max BM 0 + 1
  have hBM1 : 0 < BM1 := by positivity
  have hM_op : ∀ t ∈ Icc 0 lv.T, ‖mulPCLM (M t)‖ ≤ BM1 := fun t ht =>
    (hBM t ht).trans (by linarith [le_max_left BM 0])
  obtain ⟨Bδ, hBδ⟩ := isCompact_Icc.exists_bound_of_continuousOn hδ_c
  set Bδ1 : ℝ := max Bδ 0 + 1
  have hBδ1 : 0 < Bδ1 := by positivity
  -- Uniform convergence of `chart (Fn n) t p → chart F t p`
  have hchart_conv : ∀ ε' > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, ∀ p ∈ sqr ρ,
      ‖lv.chart (Fn n) t p - lv.chart F t p‖ ≤ ε' := fun ε' hε' => by
    set R2 : ℝ := ρ + 1
    have hR2p : 0 < R2 := by positivity
    obtain ⟨N1, hN1⟩ := hδ_t (ε' / (4 * R2)) (by positivity)
    obtain ⟨N2, hN2⟩ := frame_e_tendsto hT hF hMtr hcF 0 (ε' / (4 * Bδ1 * R2)) (by positivity)
    obtain ⟨N3, hN3⟩ := frame_e_tendsto hT hF hMtr hcF 1 (ε' / (4 * Bδ1 * R2)) (by positivity)
    refine ⟨max (max N1 N2) N3, fun n hn t ht p hp => ?_⟩
    have hn1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn3 := le_trans (le_max_right _ _) hn
    have hposn : 0 < Fn n t 0 0 ^ 2 + Fn n t 1 0 ^ 2 := Real.sqrt_pos.1 ((hFn n).g_pos (hMntr n) ht)
    have hp_le : ‖p‖ ≤ R2 := (max_le hp.1 hp.2).trans (by dsimp only [R2]; linarith)
    have hsplit : lv.chart (Fn n) t p - lv.chart F t p =
        (lv.delta (Fn n) t - lv.delta F t) • mulP (rotMat (Frame.e (Fn n) t 0) (Frame.e (Fn n) t 1)) p +
        lv.delta F t • (mulP (rotMat (Frame.e (Fn n) t 0) (Frame.e (Fn n) t 1)) p -
          mulP (rotMat (Frame.e F t 0) (Frame.e F t 1)) p) := by
      change lv.delta (Fn n) t • _ - lv.delta F t • _ = _; rw [sub_smul, smul_sub]; abel
    rw [hsplit]
    have ht1 : ‖(lv.delta (Fn n) t - lv.delta F t) •
        mulP (rotMat (Frame.e (Fn n) t 0) (Frame.e (Fn n) t 1)) p‖ ≤ ε' / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hOp : ‖mulP (rotMat (Frame.e (Fn n) t 0) (Frame.e (Fn n) t 1)) p‖ ≤ 2 * R2 :=
        ((mulPCLM _).le_opNorm p).trans (mul_le_mul (norm_mulPCLM_rotMat_le (frame_e_sq_sum hposn)) hp_le
          (norm_nonneg p) (by norm_num))
      calc |lv.delta (Fn n) t - lv.delta F t| * ‖mulP (rotMat (Frame.e (Fn n) t 0) (Frame.e (Fn n) t 1)) p‖
          ≤ (ε' / (4 * R2)) * (2 * R2) := mul_le_mul (hN1 n hn1 t ht) hOp (norm_nonneg _) (by positivity)
        _ = ε' / 2 := by field_simp [hR2p.ne']; ring
    have ht2 : ‖lv.delta F t • (mulP (rotMat (Frame.e (Fn n) t 0) (Frame.e (Fn n) t 1)) p -
        mulP (rotMat (Frame.e F t 0) (Frame.e F t 1)) p)‖ ≤ ε' / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδ_pos t ht)]
      have hδle : lv.delta F t ≤ Bδ1 :=
        (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hBδ t ht).trans (by linarith [le_max_left Bδ 0]))
      have hdiff_O : ‖mulP (rotMat (Frame.e (Fn n) t 0) (Frame.e (Fn n) t 1)) p -
          mulP (rotMat (Frame.e F t 0) (Frame.e F t 1)) p‖ ≤
          (|Frame.e (Fn n) t 0 - Frame.e F t 0| + |Frame.e (Fn n) t 1 - Frame.e F t 1|) * R2 := by
        rw [Prod.norm_def, max_le_iff]
        have hp1 : |p.1| ≤ R2 := (Real.norm_eq_abs p.1 ▸ norm_fst_le p).trans hp_le
        have hp2 : |p.2| ≤ R2 := (Real.norm_eq_abs p.2 ▸ norm_snd_le p).trans hp_le
        constructor
        · show |(Frame.e (Fn n) t 0 * p.1 + -Frame.e (Fn n) t 1 * p.2) -
              (Frame.e F t 0 * p.1 + -Frame.e F t 1 * p.2)| ≤ _
          have heq : (Frame.e (Fn n) t 0 * p.1 + -Frame.e (Fn n) t 1 * p.2) -
              (Frame.e F t 0 * p.1 + -Frame.e F t 1 * p.2) =
              (Frame.e (Fn n) t 0 - Frame.e F t 0) * p.1 + -(Frame.e (Fn n) t 1 - Frame.e F t 1) * p.2 := by ring
          rw [heq]
          calc |(Frame.e (Fn n) t 0 - Frame.e F t 0) * p.1 + -(Frame.e (Fn n) t 1 - Frame.e F t 1) * p.2|
              ≤ |Frame.e (Fn n) t 0 - Frame.e F t 0| * |p.1| + |Frame.e (Fn n) t 1 - Frame.e F t 1| * |p.2| := by
                refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_neg]
            _ ≤ |Frame.e (Fn n) t 0 - Frame.e F t 0| * R2 + |Frame.e (Fn n) t 1 - Frame.e F t 1| * R2 :=
                add_le_add (mul_le_mul_of_nonneg_left hp1 (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left hp2 (abs_nonneg _))
            _ = _ := by ring
        · show |(Frame.e (Fn n) t 1 * p.1 + Frame.e (Fn n) t 0 * p.2) -
              (Frame.e F t 1 * p.1 + Frame.e F t 0 * p.2)| ≤ _
          have heq : (Frame.e (Fn n) t 1 * p.1 + Frame.e (Fn n) t 0 * p.2) -
              (Frame.e F t 1 * p.1 + Frame.e F t 0 * p.2) =
              (Frame.e (Fn n) t 1 - Frame.e F t 1) * p.1 + (Frame.e (Fn n) t 0 - Frame.e F t 0) * p.2 := by ring
          rw [heq]
          calc |(Frame.e (Fn n) t 1 - Frame.e F t 1) * p.1 + (Frame.e (Fn n) t 0 - Frame.e F t 0) * p.2|
              ≤ |Frame.e (Fn n) t 1 - Frame.e F t 1| * |p.1| + |Frame.e (Fn n) t 0 - Frame.e F t 0| * |p.2| := by
                refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
            _ ≤ |Frame.e (Fn n) t 1 - Frame.e F t 1| * R2 + |Frame.e (Fn n) t 0 - Frame.e F t 0| * R2 :=
                add_le_add (mul_le_mul_of_nonneg_left hp1 (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left hp2 (abs_nonneg _))
            _ = _ := by ring
      have hesum : |Frame.e (Fn n) t 0 - Frame.e F t 0| + |Frame.e (Fn n) t 1 - Frame.e F t 1| ≤
          ε' / (2 * Bδ1 * R2) := by
        have := add_le_add (hN2 n hn2 t ht) (hN3 n hn3 t ht)
        linarith [show ε' / (4 * Bδ1 * R2) + ε' / (4 * Bδ1 * R2) = ε' / (2 * Bδ1 * R2) by ring]
      calc lv.delta F t * ‖mulP (rotMat (Frame.e (Fn n) t 0) (Frame.e (Fn n) t 1)) p -
              mulP (rotMat (Frame.e F t 0) (Frame.e F t 1)) p‖
          ≤ Bδ1 * (ε' / (2 * Bδ1 * R2) * R2) :=
            mul_le_mul hδle (hdiff_O.trans (mul_le_mul_of_nonneg_right hesum hR2p.le)) (norm_nonneg _) hBδ1.le
        _ = ε' / 2 := by field_simp [hBδ1.ne', hR2p.ne']
    linarith [norm_add_le
      ((lv.delta (Fn n) t - lv.delta F t) • mulP (rotMat (Frame.e (Fn n) t 0) (Frame.e (Fn n) t 1)) p)
      (lv.delta F t • (mulP (rotMat (Frame.e (Fn n) t 0) (Frame.e (Fn n) t 1)) p -
        mulP (rotMat (Frame.e F t 0) (Frame.e F t 1)) p))]
  -- Helper: pointwise chart bound from `1/8 ≤ Bstar` and `R₂ ≤ 1/2`
  have hchart_of : ∀ (G : ℝ → Mat2) (t : ℝ), 0 < G t 0 0 ^ 2 + G t 1 0 ^ 2 →
      0 < lv.delta G t → 1 / 8 ≤ lv.Bstar G t → lv.delta G t * Ds ≤ 1 / 2 →
      ∀ p ∈ sqr ρ, ‖lv.chart G t p‖ ≤
        min (min (lv.delta G t * Ds * lv.Bstar G t) (lv.delta G t * Ds) / 4) (1 / 2) := by
    intro G t hposG hδG hBG hR2G p hp
    have hp_norm : ‖p‖ ≤ ρ := max_le hp.1 hp.2
    have hnorm : ‖lv.chart G t p‖ ≤ 2 * ρ * lv.delta G t := by
      calc ‖lv.chart G t p‖ = |lv.delta G t| * ‖mulP (rotMat (Frame.e G t 0) (Frame.e G t 1)) p‖ := norm_smul _ _
        _ ≤ lv.delta G t * (2 * ‖p‖) := by
            rw [abs_of_pos hδG]
            exact mul_le_mul_of_nonneg_left
              (((mulPCLM _).le_opNorm p).trans (mul_le_mul_of_nonneg_right
                (norm_mulPCLM_rotMat_le (frame_e_sq_sum hposG)) (norm_nonneg p))) hδG.le
        _ ≤ 2 * ρ * lv.delta G t := by nlinarith
    have h2ρ_le : 2 * ρ * lv.delta G t ≤ (lv.delta G t * Ds) / 64 := by
      calc 2 * ρ * lv.delta G t ≤ (Ds / 64) * lv.delta G t := mul_le_mul_of_nonneg_right hρ_Ds hδG.le
        _ = (lv.delta G t * Ds) / 64 := by ring
    have hR1_ge : lv.delta G t * Ds / 8 ≤ lv.delta G t * Ds * lv.Bstar G t := by
      have := mul_le_mul_of_nonneg_left hBG (mul_nonneg hδG.le hDs_pos.le)
      linarith
    have hmin_ge : lv.delta G t * Ds / 8 ≤ min (lv.delta G t * Ds * lv.Bstar G t) (lv.delta G t * Ds) :=
      le_min hR1_ge (by linarith [mul_pos hδG hDs_pos])
    have hδDs_pos : 0 < lv.delta G t * Ds := mul_pos hδG hDs_pos
    exact hnorm.trans (le_min (by linarith) (by linarith))
  -- Step A: uniform convergence of `W_n(t, p) := oldFar (Fn n) (Pn n) (chart (Fn n) p) - mulP (Mn n) (chart (Fn n) p)`
  have hW_conv : ∀ ε' > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, ∀ p ∈ sqr ρ,
      ‖(lv.oldFar (Fn n) t (Pn n t) (lv.chart (Fn n) t p) - mulP (Mn n t) (lv.chart (Fn n) t p)) -
        (lv.oldFar F t (P t) (lv.chart F t p) - mulP (M t) (lv.chart F t p))‖ ≤ ε' := by
    intro ε' hε'
    set V_cell : ℝ := volume.real cell + 1
    have hV_pos : 0 < V_cell := by have : 0 ≤ volume.real cell := ENNReal.toReal_nonneg; linarith
    -- Geometric separation thresholds
    obtain ⟨N_g1, hN_g1⟩ := hR1_t (1 / 4) (by norm_num)
    obtain ⟨N_g2, hN_g2⟩ := hR2_t (1 / 4) (by norm_num)
    obtain ⟨N_g3, hN_g3⟩ := hδ_t (δ_min / 2) (half_pos hδ_min)
    obtain ⟨N_gB, hN_gB⟩ := hB_t (1 / 8) (by norm_num)
    obtain ⟨N_P1, hN_P1⟩ := hPn_conv (min 1 (ε' / (6 * V_cell * MK1))) (lt_min one_pos (by positivity))
    obtain ⟨ηK, hηK, hucK⟩ := Metric.uniformContinuousOn_iff.1 hK_uc (ε' / (6 * V_cell * MP1)) (by positivity)
    set η_rect : ℝ := ε' / (96 * (MP1 * MK1))
    have hη_rect : 0 < η_rect := by positivity
    obtain ⟨N_e0, hN_e0⟩ := frame_e_tendsto hT hF hMtr hcF 0 (η_rect / 4) (by positivity)
    obtain ⟨N_e1, hN_e1⟩ := frame_e_tendsto hT hF hMtr hcF 1 (η_rect / 4) (by positivity)
    obtain ⟨N_r1, hN_r1⟩ := hR1_t (η_rect / 4) (by positivity)
    obtain ⟨N_r2, hN_r2⟩ := hR2_t (η_rect / 4) (by positivity)
    obtain ⟨N_ch, hN_ch⟩ := hchart_conv (min (ηK / 2) (ε' / (4 * BM1))) (lt_min (half_pos hηK) (by positivity))
    obtain ⟨N_M, hN_M⟩ := hcM (ε' / 4) (by positivity)
    set N_all := max (max (max (max N_g1 N_g2) (max N_g3 N_gB)) N_P1)
      (max (max (max N_e0 N_e1) (max N_r1 N_r2)) (max N_ch N_M))
    refine ⟨N_all, fun n hn t ht p hp => ?_⟩
    have hng1 : N_g1 ≤ n := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _)) hn
    have hng2 : N_g2 ≤ n := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _)) hn
    have hng3 : N_g3 ≤ n := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_left _ _)) hn
    have hngB : N_gB ≤ n := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_left _ _)) hn
    have hnP1 : N_P1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hne0 : N_e0 ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) (le_trans (le_max_right _ _) hn)
    have hne1 : N_e1 ≤ n := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) (le_trans (le_max_right _ _) hn)
    have hnr1 : N_r1 ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) (le_trans (le_max_right _ _) hn)
    have hnr2 : N_r2 ≤ n := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) (le_trans (le_max_right _ _) hn)
    have hnch : N_ch ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hn)
    have hnM : N_M ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hn)
    have hposF : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2 := Real.sqrt_pos.1 (hF.g_pos hMtr ht)
    have hposFn : 0 < Fn n t 0 0 ^ 2 + Fn n t 1 0 ^ 2 := Real.sqrt_pos.1 ((hFn n).g_pos (hMntr n) ht)
    have hδF : 0 < lv.delta F t := hδ_pos t ht
    have hδFn : 0 < lv.delta (Fn n) t := div_pos hw ((hFn n).g_pos (hMntr n) ht)
    have hδFn_ge : δ_min / 2 ≤ lv.delta (Fn n) t := by
      have := hN_g3 n hng3 t ht
      linarith [(abs_le.1 this).1, hδ_lo t ht]
    have hBFn_ge : 1 / 8 ≤ lv.Bstar (Fn n) t := by
      have := hN_gB n hngB t ht
      linarith [(abs_le.1 this).1, hB_lo t ht]
    have hR1n_hi : lv.delta (Fn n) t * Ds * lv.Bstar (Fn n) t ≤ 1 / 2 := by
      have := hN_g1 n hng1 t ht
      linarith [(abs_le.1 this).2, (hR_hi t ht).1]
    have hR2n_hi : lv.delta (Fn n) t * Ds ≤ 1 / 2 := by
      have := hN_g2 n hng2 t ht
      linarith [(abs_le.1 this).2, (hR_hi t ht).2]
    have hR1n_lo : r_sep ≤ lv.delta (Fn n) t * Ds * lv.Bstar (Fn n) t := by
      have h1 : (δ_min / 2) * Ds ≤ lv.delta (Fn n) t * Ds := mul_le_mul_of_nonneg_right hδFn_ge hDs_pos.le
      calc r_sep = ((δ_min / 2) * Ds) * (1 / 8) := by dsimp only [r_sep]; ring
        _ ≤ (lv.delta (Fn n) t * Ds) * lv.Bstar (Fn n) t :=
            mul_le_mul h1 hBFn_ge (by norm_num) (mul_nonneg hδFn.le hDs_pos.le)
    have hR2n_lo : r_sep ≤ lv.delta (Fn n) t * Ds := by
      have h1 : (δ_min / 2) * Ds ≤ lv.delta (Fn n) t * Ds := mul_le_mul_of_nonneg_right hδFn_ge hDs_pos.le
      dsimp only [r_sep]; linarith [mul_pos hδ_min hDs_pos]
    have hR1F_lo : r_sep ≤ lv.delta F t * Ds * lv.Bstar F t := by
      have h1 : δ_min * Ds ≤ lv.delta F t * Ds := mul_le_mul_of_nonneg_right (hδ_lo t ht) hDs_pos.le
      calc r_sep ≤ (δ_min * Ds) * (1 / 4) := by dsimp only [r_sep]; linarith [mul_pos hδ_min hDs_pos]
        _ ≤ (lv.delta F t * Ds) * lv.Bstar F t :=
            mul_le_mul h1 (hB_lo t ht) (by norm_num) (mul_nonneg hδF.le hDs_pos.le)
    have hR2F_lo : r_sep ≤ lv.delta F t * Ds := by
      have h1 : δ_min * Ds ≤ lv.delta F t * Ds := mul_le_mul_of_nonneg_right (hδ_lo t ht) hDs_pos.le
      dsimp only [r_sep]; linarith [mul_pos hδ_min hDs_pos]
    have hchartF := hchart_of F t hposF hδF (by linarith [hB_lo t ht]) ((hR_hi t ht).2.trans (by norm_num)) p hp
    have hchartFn := hchart_of (Fn n) t hposFn hδFn hBFn_ge hR2n_hi p hp
    -- Part 1: `oldFar` difference ≤ `ε' / 2`
    have hold_diff : ‖lv.oldFar (Fn n) t (Pn n t) (lv.chart (Fn n) t p) -
        lv.oldFar F t (P t) (lv.chart F t p)‖ ≤ ε' / 2 := by
      unfold Level.oldFar
      rw [← hDs_def, omegaPhys_eq_rotRect lv (Fn n) t Ds hδFn, omegaPhys_eq_rotRect lv F t Ds hδF]
      have hclose : |Frame.e (Fn n) t 0 - Frame.e F t 0| + |Frame.e (Fn n) t 1 - Frame.e F t 1| +
          |lv.delta (Fn n) t * Ds * lv.Bstar (Fn n) t - lv.delta F t * Ds * lv.Bstar F t| +
          |lv.delta (Fn n) t * Ds - lv.delta F t * Ds| ≤ η_rect := by
        linarith [hN_e0 n hne0 t ht, hN_e1 n hne1 t ht, hN_r1 n hnr1 t ht, hN_r2 n hnr2 t ht]
      have hPn_bd : ∀ y ∈ cell, |Pn n t y| ≤ MP1 := fun y hy => by
        have hd := (hN_P1 n hnP1 t ht y hy).trans (min_le_left _ _)
        have hPy : |P t y| ≤ max MP 0 + 1 :=
          (Real.norm_eq_abs _ ▸ hMP (t, y) ⟨ht, hy⟩).trans (by linarith [le_max_left MP 0])
        have htri := abs_sub_abs_le_abs_sub (Pn n t y) (P t y)
        dsimp only [MP1]; linarith
      have hle := norm_oldFar_sub_le (r_sep := r_sep) (R_max := 1 / 2) (η := η_rect)
        (M_P := MP1) (M_K := MK1)
        (δ_P := ε' / (6 * V_cell * MK1)) (δ_K := ε' / (6 * V_cell * MP1))
        (frame_e_sq_sum hposFn) (frame_e_sq_sum hposF) hr (by norm_num) hη_rect.le
        hMP1.le hMK1.le (by positivity) (by positivity)
        ⟨hR1n_lo, hR1n_hi⟩ ⟨hR2n_lo, hR2n_hi⟩
        ⟨hR1F_lo, (hR_hi t ht).1.trans (by norm_num)⟩ ⟨hR2F_lo, (hR_hi t ht).2.trans (by norm_num)⟩
        hclose hchartFn hchartF (hPn_sm n t ht) (hP_sm t ht) hPn_bd (hP_bd t ht)
        (fun y hy => (hN_P1 n hnP1 t ht y hy).trans (min_le_right _ _))
        (fun w hw1 hw2 hw3 => (hMK w ⟨hw1, hw2, hw3⟩).trans (by linarith [le_max_left MK 0]))
        (fun y hy h1' h2' => by
          have hzy1 : |(lv.chart (Fn n) t p - y).1| ≤ π + 1 / 2 ∧ |(lv.chart (Fn n) t p - y).2| ≤ π + 1 / 2 := by
            have hz := hchartFn.trans (min_le_right _ _)
            have hz1 : |(lv.chart (Fn n) t p).1| ≤ 1 / 2 := (Real.norm_eq_abs _ ▸ norm_fst_le _).trans hz
            have hz2 : |(lv.chart (Fn n) t p).2| ≤ 1 / 2 := (Real.norm_eq_abs _ ▸ norm_snd_le _).trans hz
            exact ⟨by change |(_ : ℝ) - _| ≤ _; rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [abs_le.2 hy.1]),
                   by change |(_ : ℝ) - _| ≤ _; rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [abs_le.2 hy.2])⟩
          have hzy2 : |(lv.chart F t p - y).1| ≤ π + 1 / 2 ∧ |(lv.chart F t p - y).2| ≤ π + 1 / 2 := by
            have hz := hchartF.trans (min_le_right _ _)
            have hz1 : |(lv.chart F t p).1| ≤ 1 / 2 := (Real.norm_eq_abs _ ▸ norm_fst_le _).trans hz
            have hz2 : |(lv.chart F t p).2| ≤ 1 / 2 := (Real.norm_eq_abs _ ▸ norm_snd_le _).trans hz
            exact ⟨by change |(_ : ℝ) - _| ≤ _; rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [abs_le.2 hy.1]),
                   by change |(_ : ℝ) - _| ≤ _; rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [abs_le.2 hy.2])⟩
          have hdz : dist (lv.chart (Fn n) t p - y) (lv.chart F t p - y) < ηK := by
            rw [dist_eq_norm, sub_sub_sub_cancel_right]
            exact ((hN_ch n hnch t ht p hp).trans (min_le_left _ _)).trans_lt (half_lt_self hηK)
          have h := hucK _ ⟨h1', hzy1.1, hzy1.2⟩ _ ⟨h2', hzy2.1, hzy2.2⟩ hdz
          rw [dist_eq_norm] at h
          exact h.le)
      refine hle.trans ?_
      have ht1 : volume.real cell * (ε' / (6 * V_cell * MK1) * MK1 + MP1 * (ε' / (6 * V_cell * MP1))) ≤ ε' / 3 := by
        have hsum : ε' / (6 * V_cell * MK1) * MK1 + MP1 * (ε' / (6 * V_cell * MP1)) = ε' / (3 * V_cell) := by
          field_simp [hV_pos.ne', hMK1.ne', hMP1.ne']; ring
        rw [hsum]
        calc volume.real cell * (ε' / (3 * V_cell)) ≤ V_cell * (ε' / (3 * V_cell)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = ε' / 3 := by field_simp [hV_pos.ne']
      have ht2 : 16 * (1 / 2 : ℝ) * (2 * (1 / 2 : ℝ) + 1) * η_rect * (MP1 * MK1) = ε' / 6 := by
        unfold η_rect; field_simp [hMP1.ne', hMK1.ne']; ring
      linarith
    -- Part 2: `mulP (Mn n t) (chart (Fn n) t p) - mulP (M t) (chart F t p)` ≤ `ε' / 2`
    have hM_diff : ‖mulP (Mn n t) (lv.chart (Fn n) t p) - mulP (M t) (lv.chart F t p)‖ ≤ ε' / 2 := by
      have hsplit : mulP (Mn n t) (lv.chart (Fn n) t p) - mulP (M t) (lv.chart F t p) =
          mulP (Mn n t - M t) (lv.chart (Fn n) t p) + mulP (M t) (lv.chart (Fn n) t p - lv.chart F t p) := by
        ext <;> simp [mulP] <;> ring
      rw [hsplit]
      have ht1 : ‖mulP (Mn n t - M t) (lv.chart (Fn n) t p)‖ ≤ ε' / 4 := by
        have hfrob : frob (Mn n t - M t) ≤ ε' / 4 := hN_M n hnM t ht
        have hch_half : ‖lv.chart (Fn n) t p‖ ≤ 1 / 2 := hchartFn.trans (min_le_right _ _)
        have hentry : ∀ i j : Fin 2, |(Mn n t - M t) i j| ≤ ε' / 4 := fun i j => by
          have hsq : ((Mn n t - M t) i j) ^ 2 ≤ frob (Mn n t - M t) ^ 2 := by
            unfold frob
            rw [Real.sq_sqrt (by positivity)]
            have h00 := sq_nonneg ((Mn n t - M t) 0 0)
            have h01 := sq_nonneg ((Mn n t - M t) 0 1)
            have h10 := sq_nonneg ((Mn n t - M t) 1 0)
            have h11 := sq_nonneg ((Mn n t - M t) 1 1)
            fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
          rw [← Real.sqrt_sq_eq_abs]
          exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by unfold frob; positivity)]; exact hfrob)
        rw [Prod.norm_def, max_le_iff]
        have hz1 : |(lv.chart (Fn n) t p).1| ≤ 1 / 2 := (Real.norm_eq_abs _ ▸ norm_fst_le _).trans hch_half
        have hz2 : |(lv.chart (Fn n) t p).2| ≤ 1 / 2 := (Real.norm_eq_abs _ ▸ norm_snd_le _).trans hch_half
        constructor
        · show |(Mn n t - M t) 0 0 * (lv.chart (Fn n) t p).1 + (Mn n t - M t) 0 1 * (lv.chart (Fn n) t p).2| ≤ ε' / 4
          calc _ ≤ |(Mn n t - M t) 0 0| * |(lv.chart (Fn n) t p).1| +
                |(Mn n t - M t) 0 1| * |(lv.chart (Fn n) t p).2| := by
                refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
            _ ≤ (ε' / 4) * (1 / 2) + (ε' / 4) * (1 / 2) :=
                add_le_add (mul_le_mul (hentry 0 0) hz1 (abs_nonneg _) (by positivity))
                  (mul_le_mul (hentry 0 1) hz2 (abs_nonneg _) (by positivity))
            _ = ε' / 4 := by ring
        · show |(Mn n t - M t) 1 0 * (lv.chart (Fn n) t p).1 + (Mn n t - M t) 1 1 * (lv.chart (Fn n) t p).2| ≤ ε' / 4
          calc _ ≤ |(Mn n t - M t) 1 0| * |(lv.chart (Fn n) t p).1| +
                |(Mn n t - M t) 1 1| * |(lv.chart (Fn n) t p).2| := by
                refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
            _ ≤ (ε' / 4) * (1 / 2) + (ε' / 4) * (1 / 2) :=
                add_le_add (mul_le_mul (hentry 1 0) hz1 (abs_nonneg _) (by positivity))
                  (mul_le_mul (hentry 1 1) hz2 (abs_nonneg _) (by positivity))
            _ = ε' / 4 := by ring
      have ht2 : ‖mulP (M t) (lv.chart (Fn n) t p - lv.chart F t p)‖ ≤ ε' / 4 := by
        calc ‖mulP (M t) (lv.chart (Fn n) t p - lv.chart F t p)‖
            ≤ ‖mulPCLM (M t)‖ * ‖lv.chart (Fn n) t p - lv.chart F t p‖ := (mulPCLM (M t)).le_opNorm _
          _ ≤ BM1 * (ε' / (4 * BM1)) :=
              mul_le_mul (hM_op t ht) ((hN_ch n hnch t ht p hp).trans (min_le_right _ _)) (norm_nonneg _) hBM1.le
          _ = ε' / 4 := by field_simp [hBM1.ne']
      linarith [norm_add_le (mulP (Mn n t - M t) (lv.chart (Fn n) t p))
        (mulP (M t) (lv.chart (Fn n) t p - lv.chart F t p))]
    have hrew : (lv.oldFar (Fn n) t (Pn n t) (lv.chart (Fn n) t p) - mulP (Mn n t) (lv.chart (Fn n) t p)) -
        (lv.oldFar F t (P t) (lv.chart F t p) - mulP (M t) (lv.chart F t p)) =
        (lv.oldFar (Fn n) t (Pn n t) (lv.chart (Fn n) t p) - lv.oldFar F t (P t) (lv.chart F t p)) -
        (mulP (Mn n t) (lv.chart (Fn n) t p) - mulP (M t) (lv.chart F t p)) := by abel
    rw [hrew]
    linarith [norm_sub_le (lv.oldFar (Fn n) t (Pn n t) (lv.chart (Fn n) t p) - lv.oldFar F t (P t) (lv.chart F t p))
      (mulP (Mn n t) (lv.chart (Fn n) t p) - mulP (M t) (lv.chart F t p))]
  -- Step B: uniform bound on `‖W(t, p)‖` for `(t, p) ∈ Icc 0 T × sqr ρ`
  set BW : ℝ := volume.real cell * (MP1 * MK1) + BM1 + 1
  have hBW_pos : 0 < BW := by
    have : 0 ≤ volume.real cell := ENNReal.toReal_nonneg; positivity
  have hW_bd : ∀ t ∈ Icc 0 lv.T, ∀ p ∈ sqr ρ,
      ‖lv.oldFar F t (P t) (lv.chart F t p) - mulP (M t) (lv.chart F t p)‖ ≤ BW := fun t ht p hp => by
    have hposF : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2 := Real.sqrt_pos.1 (hF.g_pos hMtr ht)
    have hδF : 0 < lv.delta F t := hδ_pos t ht
    have hchartF := hchart_of F t hposF hδF (by linarith [hB_lo t ht]) ((hR_hi t ht).2.trans (by norm_num)) p hp
    have hR1F_lo : r_sep ≤ lv.delta F t * Ds * lv.Bstar F t := by
      have h1 : δ_min * Ds ≤ lv.delta F t * Ds := mul_le_mul_of_nonneg_right (hδ_lo t ht) hDs_pos.le
      calc r_sep ≤ (δ_min * Ds) * (1 / 4) := by dsimp only [r_sep]; linarith [mul_pos hδ_min hDs_pos]
        _ ≤ (lv.delta F t * Ds) * lv.Bstar F t :=
            mul_le_mul h1 (hB_lo t ht) (by norm_num) (mul_nonneg hδF.le hDs_pos.le)
    have hR2F_lo : r_sep ≤ lv.delta F t * Ds := by
      have h1 : δ_min * Ds ≤ lv.delta F t * Ds := mul_le_mul_of_nonneg_right (hδ_lo t ht) hDs_pos.le
      dsimp only [r_sep]; linarith [mul_pos hδ_min hDs_pos]
    have hold_bd : ‖lv.oldFar F t (P t) (lv.chart F t p)‖ ≤ volume.real cell * (MP1 * MK1) := by
      unfold Level.oldFar
      rw [← hDs_def, omegaPhys_eq_rotRect lv F t Ds hδF]
      have h0 := norm_oldFar_sub_le (r_sep := r_sep) (R_max := 1 / 2) (η := 0)
        (M_P := MP1) (M_K := MK1) (δ_P := MP1) (δ_K := 0) (P' := (0 : ℝ × ℝ → ℝ))
        (frame_e_sq_sum hposF) (frame_e_sq_sum hposF) hr (by norm_num) le_rfl
        hMP1.le hMK1.le hMP1.le le_rfl
        ⟨hR1F_lo, (hR_hi t ht).1.trans (by norm_num)⟩
        ⟨hR2F_lo, (hR_hi t ht).2.trans (by norm_num)⟩
        ⟨hR1F_lo, (hR_hi t ht).1.trans (by norm_num)⟩
        ⟨hR2F_lo, (hR_hi t ht).2.trans (by norm_num)⟩
        (by simp) hchartF hchartF
        (hP_sm t ht) continuous_zero (hP_bd t ht)
        (fun _ _ => by simp only [Pi.zero_apply, abs_zero]; exact hMP1.le)
        (fun y hy => by simpa only [Pi.zero_apply, sub_zero] using hP_bd t ht y hy)
        (fun w hw1 hw2 hw3 => (hMK w ⟨hw1, hw2, hw3⟩).trans (by linarith [le_max_left MK 0]))
        (fun _ _ _ _ => by simp)
      simp only [indicator_zero', Pi.zero_apply, zero_smul, integral_zero, sub_zero, mul_zero,
        zero_mul, add_zero] at h0
      exact h0
    have hM_bd : ‖mulP (M t) (lv.chart F t p)‖ ≤ BM1 := by
      calc ‖mulP (M t) (lv.chart F t p)‖ ≤ ‖mulPCLM (M t)‖ * ‖lv.chart F t p‖ := (mulPCLM (M t)).le_opNorm _
        _ ≤ BM1 * (1 / 2) := mul_le_mul (hM_op t ht) (hchartF.trans (min_le_right _ _)) (norm_nonneg _) hBM1.le
        _ ≤ BM1 := by linarith
    have := (norm_sub_le _ _).trans (add_le_add hold_bd hM_bd)
    dsimp only [BW]; linarith
  -- Step C: combine `(δ_n)⁻¹ • O_nᵗ • W_n → δ⁻¹ • Oᵗ • W`!
  have hinv_t := real_tendsto_unif_inv hδ_min hδ_lo hδ_t
  set Dinv : ℝ := 2 / δ_min
  have hDinv_pos : 0 < Dinv := by positivity
  obtain ⟨N_dlo, hN_dlo⟩ := hδ_t (δ_min / 2) (half_pos hδ_min)
  obtain ⟨N_inv, hN_inv⟩ := hinv_t (ε / (6 * BW)) (by positivity)
  obtain ⟨N_e0', hN_e0'⟩ := frame_e_tendsto hT hF hMtr hcF 0 (ε / (6 * Dinv * BW)) (by positivity)
  obtain ⟨N_e1', hN_e1'⟩ := frame_e_tendsto hT hF hMtr hcF 1 (ε / (6 * Dinv * BW)) (by positivity)
  obtain ⟨N_W, hN_W⟩ := hW_conv (ε / (6 * Dinv)) (by positivity)
  refine ⟨max (max N_dlo N_inv) (max (max N_e0' N_e1') N_W), fun n hn t ht p hp => ?_⟩
  have hndlo := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hninv := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hne0' := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hn)
  have hne1' := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hn)
  have hnW := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hposF : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2 := Real.sqrt_pos.1 (hF.g_pos hMtr ht)
  have hposFn : 0 < Fn n t 0 0 ^ 2 + Fn n t 1 0 ^ 2 := Real.sqrt_pos.1 ((hFn n).g_pos (hMntr n) ht)
  have hδn_ge : δ_min / 2 ≤ lv.delta (Fn n) t := by
    have := hN_dlo n hndlo t ht
    linarith [(abs_le.1 this).1, hδ_lo t ht]
  have hδn_inv_le : |(lv.delta (Fn n) t)⁻¹| ≤ Dinv := by
    rw [abs_of_pos (inv_pos.2 (by linarith))]
    have := inv_anti₀ (half_pos hδ_min) hδn_ge
    rwa [inv_div] at this
  set Wn := lv.oldFar (Fn n) t (Pn n t) (lv.chart (Fn n) t p) - mulP (Mn n t) (lv.chart (Fn n) t p)
  set W := lv.oldFar F t (P t) (lv.chart F t p) - mulP (M t) (lv.chart F t p)
  have hsplit : V (Mn n) (Fn n) (Pn n) t p - V M F P t p =
      (lv.delta (Fn n) t)⁻¹ • mulP (rotMat (Frame.e (Fn n) t 0) (Frame.e (Fn n) t 1)).transpose (Wn - W) +
      (lv.delta (Fn n) t)⁻¹ • (mulP (rotMat (Frame.e (Fn n) t 0) (Frame.e (Fn n) t 1)).transpose W -
        mulP (rotMat (Frame.e F t 0) (Frame.e F t 1)).transpose W) +
      ((lv.delta (Fn n) t)⁻¹ - (lv.delta F t)⁻¹) • mulP (rotMat (Frame.e F t 0) (Frame.e F t 1)).transpose W := by
    change (lv.delta (Fn n) t)⁻¹ • mulP (rotMat (Frame.e (Fn n) t 0) (Frame.e (Fn n) t 1)).transpose Wn -
      (lv.delta F t)⁻¹ • mulP (rotMat (Frame.e F t 0) (Frame.e F t 1)).transpose W = _
    have hmap : mulP (rotMat (Frame.e (Fn n) t 0) (Frame.e (Fn n) t 1)).transpose (Wn - W) =
        mulP (rotMat (Frame.e (Fn n) t 0) (Frame.e (Fn n) t 1)).transpose Wn -
        mulP (rotMat (Frame.e (Fn n) t 0) (Frame.e (Fn n) t 1)).transpose W :=
      (mulPCLM _).map_sub Wn W
    rw [hmap, smul_sub, smul_sub, sub_smul]; abel
  rw [hsplit]
  have ht1 : ‖(lv.delta (Fn n) t)⁻¹ • mulP (rotMat (Frame.e (Fn n) t 0) (Frame.e (Fn n) t 1)).transpose (Wn - W)‖ ≤ ε / 3 := by
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : ‖mulP (rotMat (Frame.e (Fn n) t 0) (Frame.e (Fn n) t 1)).transpose (Wn - W)‖ ≤ 2 * (ε / (6 * Dinv)) :=
      ((mulPCLM _).le_opNorm _).trans (mul_le_mul (norm_mulPCLM_rotMat_transpose_le (frame_e_sq_sum hposFn))
        (hN_W n hnW t ht p hp) (norm_nonneg _) (by norm_num))
    calc |(lv.delta (Fn n) t)⁻¹| * ‖mulP (rotMat (Frame.e (Fn n) t 0) (Frame.e (Fn n) t 1)).transpose (Wn - W)‖
        ≤ Dinv * (2 * (ε / (6 * Dinv))) := mul_le_mul hδn_inv_le h1 (norm_nonneg _) hDinv_pos.le
      _ = ε / 3 := by field_simp [hDinv_pos.ne']; ring
  have ht2 : ‖(lv.delta (Fn n) t)⁻¹ • (mulP (rotMat (Frame.e (Fn n) t 0) (Frame.e (Fn n) t 1)).transpose W -
      mulP (rotMat (Frame.e F t 0) (Frame.e F t 1)).transpose W)‖ ≤ ε / 3 := by
    rw [norm_smul, Real.norm_eq_abs]
    have hWle : ‖W‖ ≤ BW := hW_bd t ht p hp
    have hW1 : |W.1| ≤ BW := (Real.norm_eq_abs W.1 ▸ norm_fst_le W).trans hWle
    have hW2 : |W.2| ≤ BW := (Real.norm_eq_abs W.2 ▸ norm_snd_le W).trans hWle
    have hOdiff : ‖mulP (rotMat (Frame.e (Fn n) t 0) (Frame.e (Fn n) t 1)).transpose W -
        mulP (rotMat (Frame.e F t 0) (Frame.e F t 1)).transpose W‖ ≤
        (|Frame.e (Fn n) t 0 - Frame.e F t 0| + |Frame.e (Fn n) t 1 - Frame.e F t 1|) * BW := by
      rw [Prod.norm_def, max_le_iff]
      constructor
      · show |(Frame.e (Fn n) t 0 * W.1 + Frame.e (Fn n) t 1 * W.2) -
            (Frame.e F t 0 * W.1 + Frame.e F t 1 * W.2)| ≤ _
        have heq : (Frame.e (Fn n) t 0 * W.1 + Frame.e (Fn n) t 1 * W.2) -
            (Frame.e F t 0 * W.1 + Frame.e F t 1 * W.2) =
            (Frame.e (Fn n) t 0 - Frame.e F t 0) * W.1 + (Frame.e (Fn n) t 1 - Frame.e F t 1) * W.2 := by ring
        rw [heq]
        calc _ ≤ |Frame.e (Fn n) t 0 - Frame.e F t 0| * |W.1| + |Frame.e (Fn n) t 1 - Frame.e F t 1| * |W.2| := by
              refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
          _ ≤ |Frame.e (Fn n) t 0 - Frame.e F t 0| * BW + |Frame.e (Fn n) t 1 - Frame.e F t 1| * BW :=
              add_le_add (mul_le_mul_of_nonneg_left hW1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left hW2 (abs_nonneg _))
          _ = _ := by ring
      · show |(-Frame.e (Fn n) t 1 * W.1 + Frame.e (Fn n) t 0 * W.2) -
            (-Frame.e F t 1 * W.1 + Frame.e F t 0 * W.2)| ≤ _
        have heq : (-Frame.e (Fn n) t 1 * W.1 + Frame.e (Fn n) t 0 * W.2) -
            (-Frame.e F t 1 * W.1 + Frame.e F t 0 * W.2) =
            -(Frame.e (Fn n) t 1 - Frame.e F t 1) * W.1 + (Frame.e (Fn n) t 0 - Frame.e F t 0) * W.2 := by ring
        rw [heq]
        calc _ ≤ |Frame.e (Fn n) t 1 - Frame.e F t 1| * |W.1| + |Frame.e (Fn n) t 0 - Frame.e F t 0| * |W.2| := by
              refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_neg]
          _ ≤ |Frame.e (Fn n) t 1 - Frame.e F t 1| * BW + |Frame.e (Fn n) t 0 - Frame.e F t 0| * BW :=
              add_le_add (mul_le_mul_of_nonneg_left hW1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left hW2 (abs_nonneg _))
          _ = _ := by ring
    have hesum : |Frame.e (Fn n) t 0 - Frame.e F t 0| + |Frame.e (Fn n) t 1 - Frame.e F t 1| ≤
        ε / (3 * Dinv * BW) := by
      have := add_le_add (hN_e0' n hne0' t ht) (hN_e1' n hne1' t ht)
      linarith [show ε / (6 * Dinv * BW) + ε / (6 * Dinv * BW) = ε / (3 * Dinv * BW) by ring]
    calc |(lv.delta (Fn n) t)⁻¹| * ‖mulP (rotMat (Frame.e (Fn n) t 0) (Frame.e (Fn n) t 1)).transpose W -
            mulP (rotMat (Frame.e F t 0) (Frame.e F t 1)).transpose W‖
        ≤ Dinv * (ε / (3 * Dinv * BW) * BW) :=
          mul_le_mul hδn_inv_le (hOdiff.trans (mul_le_mul_of_nonneg_right hesum hBW_pos.le))
            (norm_nonneg _) hDinv_pos.le
      _ = ε / 3 := by field_simp [hDinv_pos.ne', hBW_pos.ne']
  have ht3 : ‖((lv.delta (Fn n) t)⁻¹ - (lv.delta F t)⁻¹) •
      mulP (rotMat (Frame.e F t 0) (Frame.e F t 1)).transpose W‖ ≤ ε / 3 := by
    rw [norm_smul, Real.norm_eq_abs]
    have hOW : ‖mulP (rotMat (Frame.e F t 0) (Frame.e F t 1)).transpose W‖ ≤ 2 * BW :=
      ((mulPCLM _).le_opNorm W).trans (mul_le_mul (norm_mulPCLM_rotMat_transpose_le (frame_e_sq_sum hposF))
        (hW_bd t ht p hp) (norm_nonneg W) (by norm_num))
    calc |(lv.delta (Fn n) t)⁻¹ - (lv.delta F t)⁻¹| * ‖mulP (rotMat (Frame.e F t 0) (Frame.e F t 1)).transpose W‖
        ≤ (ε / (6 * BW)) * (2 * BW) := mul_le_mul (hN_inv n hninv t ht) hOW (norm_nonneg _) (by positivity)
      _ = ε / 3 := by field_simp [hBW_pos.ne']; ring
  have h12 := (norm_add_le _ _).trans (add_le_add ht1 ht2)
  have h123 := (norm_add_le _ _).trans (add_le_add h12 ht3)
  linarith

end ChoiceAux

end SQG
