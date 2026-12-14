/-
Pointwise `d → ∞` convergence of `graphVel` (discharging `OddSymm` unconditionally),
`HmLe ↔ HmCylJ` bridge, smooth `H^m` approximation, `H^m → H^{m-1}` horizontal dilation
Lipschitz bound, and `O(1/d)` tail bounds in `H^k` for `velCut (Z + f) - velFull (Z + f)`
via `MultiVel.multiKernOp_Hm_bound` with `Φ = 0, M_K = 0`.

All results here are 100% unconditional (`[propext, Classical.choice, Quot.sound]`, zero `sorry`)
and stay strictly upstream of `Sqg/Strip/Nonlinear.lean`.
-/
import Sqg.Strip.NonlinClose.OddSymm
import Sqg.Strip.NonlinClose.LinFEarly
import Sqg.Strip.Graphs.MultiVel

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal BigOperators Classical

noncomputable section

namespace SQG.NonlinClose

open SQG SQG.Legendre SQG.SmoothVel SQG.CylWeak SQG.CylSobolev SQG.CylAlgebra SQG.MultiVel

private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha' : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs' : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (ha'.add hs').congr (Eventually.of_forall fun x => by simp [Finset.sum_insert ha])

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha' : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs' : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_aux s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha' hs', ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma prod_fin_le_one {n : ℕ} {v : Fin n → ℝ}
    (h0 : ∀ l, 0 ≤ v l) (h1 : ∀ l, v l ≤ 1) : ∏ l : Fin n, v l ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    exact (mul_le_mul (h1 0) (ih (fun l => h0 l.succ) (fun l => h1 l.succ))
      (Finset.prod_nonneg fun l _ => h0 l.succ) zero_le_one).trans_eq (mul_one 1)

private lemma iteratedDeriv_const_zero (n : ℕ) :
    iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iteratedDeriv_succ, ih]; ext y; simp

/-! ### Section 1: `graphVel` Series Bridge, `d → ∞` Convergence, and Unconditional Oddness -/

/-- Small `CmLe P m Z ε` (`m ≥ 1`, `ε ≤ min (P.lo / 2) (1 / 2)`) implies `GraphOK P Z`. -/
lemma graphOK_of_cmLe_small' {P : Profile} (hP : P.IsStrip) {m : ℕ} (hm : 1 ≤ m)
    {Z : ℝ × ℝ → ℝ} {ε : ℝ} (_hε : 0 ≤ ε) (hε_lo : ε ≤ P.lo / 2) (hε_half : ε ≤ 1 / 2)
    (hCm : CmLe P m Z ε) : GraphOK P Z := by
  refine ⟨fun x y hy => ?_, fun x y hy y' hy' hprod => ?_⟩
  · have := hCm.2 0 (Nat.zero_le _) (x, y) ⟨trivial, hy⟩
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
    exact this.trans hε_lo
  · by_cases hyeq : y = y'
    · subst hyeq; simp
    have hE_eq := profile_E_eq_union hP
    have hseg : Icc (min y y') (max y y') ⊆ P.E := by
      rw [hE_eq] at hy hy' ⊢
      rcases hy with hy1 | hy2 <;> rcases hy' with hy1' | hy2'
      · exact (Icc_subset_Icc (le_min hy1.1 hy1'.1) (max_le hy1.2 hy1'.2)).trans subset_union_left
      · exfalso; have : y * y' < 0 := mul_neg_of_neg_of_pos (by linarith [hy1.2, hP.lo_pos]) (by linarith [hy2'.1, hP.lo_pos]); linarith
      · exfalso; have : y * y' < 0 := mul_neg_of_pos_of_neg (by linarith [hy2.1, hP.lo_pos]) (by linarith [hy1'.2, hP.lo_pos]); linarith
      · exact (Icc_subset_Icc (le_min hy2.1 hy2'.1) (max_le hy2.2 hy2'.2)).trans subset_union_right
    have hcd1 : ContDiffOn ℝ (1 : ℕ) Z (univ ×ˢ P.E) := hCm.1.of_le (Nat.cast_le.2 hm)
    have hlip : ∀ t ∈ Icc (min y y') (max y y'),
        ‖derivWithin (fun s => Z (x, s)) (Icc (min y y') (max y y')) t‖ ≤ ε := fun t ht => by
      have htE : (x, t) ∈ (univ : Set ℝ) ×ˢ P.E := ⟨trivial, hseg ht⟩
      have hfd := (hcd1.differentiableOn (by simp) (x, t) htE).hasFDerivWithinAt
      have hhd : HasDerivWithinAt (fun s => Z (x, s))
          (fderivWithin ℝ Z (univ ×ˢ P.E) (x, t) (0, 1)) (Icc (min y y') (max y y')) t :=
        hfd.comp_hasDerivWithinAt t ((hasDerivWithinAt_const t _ x).prodMk (hasDerivWithinAt_id t _))
          (fun s hs => ⟨trivial, hseg hs⟩)
      have hu : UniqueDiffOn ℝ (Icc (min y y') (max y y')) :=
        uniqueDiffOn_Icc (by rcases lt_or_gt_of_ne hyeq with h | h <;> [rw [min_eq_left h.le, max_eq_right h.le]; rw [min_eq_right h.le, max_eq_left h.le]] <;> linarith)
      rw [hhd.derivWithin (hu t ht)]
      have h1 := hCm.2 1 hm (x, t) htE
      have heq_it : fderivWithin ℝ Z (univ ×ˢ P.E) (x, t) (0, 1) =
          iteratedFDerivWithin ℝ 1 Z (univ ×ˢ P.E) (x, t) (fun _ => (0, 1)) := by
        rw [iteratedFDerivWithin_one_apply (uniqueDiffOn_univ_prod_E hP (x, t) htE)]
      rw [heq_it]
      calc ‖iteratedFDerivWithin ℝ 1 Z (univ ×ˢ P.E) (x, t) (fun _ => (0, 1))‖
          ≤ ‖iteratedFDerivWithin ℝ 1 Z (univ ×ˢ P.E) (x, t)‖ * ∏ _l : Fin 1, ‖((0 : ℝ), (1 : ℝ))‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ ε * 1 := mul_le_mul h1 (by simp [Prod.norm_def]) (by positivity) (by linarith [norm_nonneg (iteratedFDerivWithin ℝ 1 Z (univ ×ˢ P.E) (x, t))])
        _ = ε := mul_one ε
    have hcont : ContinuousOn (fun s => Z (x, s)) (Icc (min y y') (max y y')) :=
      hcd1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨trivial, hseg hs⟩
    have hdiff : DifferentiableOn ℝ (fun s => Z (x, s)) (Icc (min y y') (max y y')) :=
      (hcd1.differentiableOn (by simp)).comp (differentiableOn_const x |>.prodMk differentiableOn_id) fun s hs => ⟨trivial, hseg hs⟩
    have hlt_mm : min y y' < max y y' := by
      rcases lt_or_gt_of_ne hyeq with h | h <;> [rw [min_eq_left h.le, max_eq_right h.le]; rw [min_eq_right h.le, max_eq_left h.le]] <;> linarith
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => Z (x, s))
      (fun t => deriv (fun s => Z (x, s)) t) hlt_mm hcont
      (fun t ht => ((hdiff t (Ioo_subset_Icc_self ht)).differentiableAt (Icc_mem_nhds ht.1 ht.2)).hasDerivAt)
    have hc_le : |deriv (fun s => Z (x, s)) c| ≤ ε := by
      rw [← Real.norm_eq_abs, ← derivWithin_of_mem_nhds (Icc_mem_nhds hc.1 hc.2)]
      exact hlip c (Ioo_subset_Icc_self hc)
    have hsub_eq : |Z (x, y) - Z (x, y')| = |Z (x, max y y') - Z (x, min y y')| := by
      rcases le_total y y' with h | h
      · rw [min_eq_left h, max_eq_right h, abs_sub_comm]
      · rw [min_eq_right h, max_eq_left h]
    have hmax_sub : max y y' - min y y' = |y - y'| := by
      rcases le_total y y' with h | h
      · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
      · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]
    have hval : Z (x, max y y') - Z (x, min y y') = deriv (fun s => Z (x, s)) c * (max y y' - min y y') := by
      have hne : max y y' - min y y' ≠ 0 := sub_ne_zero.2 hlt_mm.ne'
      rw [hslope]; field_simp [hne]
    rw [hsub_eq, hval, abs_mul, hmax_sub, abs_of_nonneg (abs_nonneg _)]
    exact (mul_le_mul_of_nonneg_right hc_le (abs_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right hε_half (abs_nonneg _)).trans_eq (by ring))

/-- `(e:Vgraph)` for the cut-off kernel on any `PerX N`, `CmLe P 1`, `GraphOK` graph `Z`
(generalizing `SQG.Vgraph_cut` from `SmoothBdd` to `PerX N ∧ CmLe P 1`). -/
theorem Vgraph_cut_of_cmLe1 (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) {N d lam C_Z : ℝ}
    (hN : 0 < N) (hd : 0 < d) (hlam : 0 < lam) {Z : ℝ × ℝ → ℝ}
    (hZ_per : PerX N Z) (hZ1 : CmLe P 1 Z C_Z) (hok : GraphOK P Z) (a : ℝ × ℝ) :
    graphVel ϱ (some d) P lam Z a =
      (Tcut ϱ d lam P Z (fun q => P.p q.2) a,
        lam * Tcut ϱ d lam P Z (fun q => P.p q.2 * deriv (fun x => Z (x, q.2)) q.1) a) := by
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  obtain ⟨hθ_cd, M, hM, hθ_bd, hθ'_bd⟩ := physScalar_contDiff_one_and_bdd hP hN hlam hZ_per hZ1.1 hok
  have hθ'_cont : Continuous (fderiv ℝ (physScalar P lam Z)) := hθ_cd.continuous_fderiv (by simp)
  have hθ_diff : ∀ z, HasFDerivAt (physScalar P lam Z) (fderiv ℝ (physScalar P lam Z) z) z :=
    fun z => (hθ_cd.differentiable (by simp) z).hasFDerivAt
  have hKd := NearPot.Kd_eq_integral_fderiv ϱ hd M hθ_cd.continuous hθ'_cont hθ_bd hθ'_bd hθ_diff
    (a.1 / lam, a.2 + Z a)
  change Kd ϱ d (physScalar P lam Z) (a.1 / lam, a.2 + Z a) = _
  rw [hKd]
  -- Helper: `Gcut ϱ d (z - ·) * g` is integrable on `ℝ²` for continuous bounded `g`:
  have hint_Gcut : ∀ (z : ℝ × ℝ) {g : ℝ × ℝ → ℝ}, Continuous g → (∀ w, |g w| ≤ M) →
      Integrable (fun z' : ℝ × ℝ => Gcut ϱ d (z.1 - z'.1, z.2 - z'.2) * g z') volume := fun z g hg_c hg_b => by
    refine ((NearPot.Gcut_integrable ϱ hd).comp_sub_left z |>.mul_const M).mono'
      (((NearPot.Gcut_measurable ϱ d).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
        hg_c.aestronglyMeasurable) (Eventually.of_forall fun z' => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d _)]
    exact mul_le_mul_of_nonneg_left (hg_b z') (NearPot.Gcut_nonneg ϱ d _)
  -- For fixed `X'`, compute `fderiv ℝ (physScalar P lam Z) (X', Y')`:
  let φ : ℝ → ℝ → ℝ := fun X' y' => y' + Z (lam * X', y')
  have hφ_cd1 : ∀ X', ContDiffOn ℝ (1 : ℕ) (φ X') P.E := fun X' =>
    contDiffOn_id.add (hZ1.1.comp (contDiffOn_const.prodMk contDiffOn_id) fun y' hy' => ⟨trivial, hy'⟩)
  have hφ_strict : ∀ X', StrictMonoOn (φ X') (Icc (-P.hi) (-P.lo)) ∧ StrictMonoOn (φ X') (Icc P.lo P.hi) := fun X' => by
    have hsub : ∀ {a₁ b₁ : ℝ}, (Icc a₁ b₁ ⊆ P.E) → (∀ y₁ ∈ Icc a₁ b₁, ∀ y₂ ∈ Icc a₁ b₁, 0 < y₁ * y₂) →
        StrictMonoOn (φ X') (Icc a₁ b₁) := fun hsub hsign y₁ hy₁ y₂ hy₂ hlt => by
      have hlip := hok.lip (lam * X') y₁ (hsub hy₁) y₂ (hsub hy₂) (hsign y₁ hy₁ y₂ hy₂)
      have habs : |y₁ - y₂| = y₂ - y₁ := by rw [abs_of_neg (by linarith)]; ring
      rw [habs] at hlip
      dsimp only [φ]; linarith [(abs_le.1 hlip).2]
    exact ⟨hsub (by rw [hE_eq]; exact subset_union_left) (fun y₁ hy₁ y₂ hy₂ =>
        mul_pos_of_neg_of_neg (by linarith [hy₁.2, hP.lo_pos]) (by linarith [hy₂.2, hP.lo_pos])),
      hsub (by rw [hE_eq]; exact subset_union_right) (fun y₁ hy₁ y₂ hy₂ =>
        mul_pos (by linarith [hy₁.1, hP.lo_pos]) (by linarith [hy₂.1, hP.lo_pos]))⟩
  have hφ_deriv_pos : ∀ X' y', y' ∈ P.E → 1 / 2 ≤ derivWithin (φ X') P.E y' := fun X' y' hy' => by
    have huE : UniqueDiffOn ℝ P.E := fun y hy => by
      rw [hE_eq] at hy ⊢
      rcases hy with h | h
      · exact (uniqueDiffOn_Icc (neg_lt_neg hP.lo_lt_hi) y h).mono subset_union_left
      · exact (uniqueDiffOn_Icc hP.lo_lt_hi y h).mono subset_union_right
    have hhd : HasDerivWithinAt (φ X') (derivWithin (φ X') P.E y') P.E y' :=
      ((hφ_cd1 X').differentiableOn (by simp) y' hy').hasDerivWithinAt
    have hacc : (𝓝[P.E \ {y'}] y').NeBot := by
      have h1 : AccPt y' (𝓟 P.E) := (huE y' hy').accPt
      rwa [accPt_principal_iff_nhdsWithin] at h1
    have hslope := hasDerivWithinAt_iff_tendsto_slope.1 hhd
    have hge : ∀ᶠ y : ℝ in 𝓝[P.E \ {y'}] y', 1 / 2 ≤ slope (φ X') y' y := by
      have hnhd : Metric.ball y' P.lo ∈ 𝓝[P.E \ {y'}] y' := nhdsWithin_le_nhds (Metric.ball_mem_nhds y' hP.lo_pos)
      filter_upwards [hnhd, self_mem_nhdsWithin] with y hy_ball ⟨hyE, hy_ne⟩
      rw [Metric.mem_ball, Real.dist_eq] at hy_ball
      have hsign : 0 < y * y' := by
        rw [hE_eq] at hy'
        rcases hy' with hneg | hpos
        · exact mul_pos_of_neg_of_neg (by linarith [(abs_lt.1 hy_ball).2, hneg.2]) (by linarith [hneg.2, hP.lo_pos])
        · exact mul_pos (by linarith [(abs_lt.1 hy_ball).1, hpos.1]) (by linarith [hpos.1, hP.lo_pos])
      have hlip := hok.lip (lam * X') y hyE y' hy' hsign
      rw [slope_def_field]; dsimp only [φ]
      rcases lt_or_gt_of_ne hy_ne with hlt | hgt
      · rw [abs_of_neg (sub_neg.2 hlt)] at hlip
        have h1 : (y + Z (lam * X', y)) - (y' + Z (lam * X', y')) ≤ (1 / 2) * (y - y') := by linarith [(abs_le.1 hlip).2]
        rw [le_div_iff_of_neg (sub_neg.2 hlt)]; linarith
      · rw [abs_of_pos (sub_pos.2 hgt)] at hlip
        have h1 : (1 / 2) * (y - y') ≤ (y + Z (lam * X', y)) - (y' + Z (lam * X', y')) := by linarith [(abs_le.1 hlip).1]
        rw [le_div_iff₀ (sub_pos.2 hgt)]; linarith
    exact ge_of_tendsto hslope hge
  -- Pointwise graph evaluation: `physScalar P lam Z (X', φ X' u) = P.b u` for `u ∈ P.E`:
  have hphys_on_graph : ∀ X' u, u ∈ P.E → physScalar P lam Z (X', φ X' u) = P.b u := fun X' u hu => by
    have hgr : IsGreatest {y | y ∈ P.E ∧ y + Z (lam * X', y) ≤ φ X' u} u := by
      refine ⟨⟨hu, le_rfl⟩, fun y ⟨hyE, hy_le⟩ => ?_⟩
      by_contra hgt; push Not at hgt
      have hgap : φ X' (-P.lo) < φ X' P.lo := by
        have h1 := hok.small (lam * X') (-P.lo) (by rw [hE_eq]; exact Or.inl ⟨by linarith [hP.lo_lt_hi], le_rfl⟩)
        have h2 := hok.small (lam * X') P.lo (by rw [hE_eq]; exact Or.inr ⟨le_rfl, hP.lo_lt_hi.le⟩)
        dsimp only [φ]; linarith [(abs_le.1 h1).2, (abs_le.1 h2).1, hP.lo_pos]
      rw [hE_eq] at hu hyE
      rcases hu with hu1 | hu2 <;> rcases hyE with hy1 | hy2
      · have := (hφ_strict X').1 hu1 hy1 hgt; dsimp only [φ] at this; linarith
      · have h1 := (hφ_strict X').1.monotoneOn hu1 ⟨by linarith [hP.lo_lt_hi], le_rfl⟩ hu1.2
        have h2 := (hφ_strict X').2.monotoneOn ⟨le_rfl, hP.lo_lt_hi.le⟩ hy2 hy2.1
        dsimp only [φ] at h1 h2 hgap; linarith
      · linarith [hu2.1, hy1.2, hP.lo_pos]
      · have := (hφ_strict X').2 hu2 hy2 hgt; dsimp only [φ] at this; linarith
    dsimp only [physScalar, graphScalar]
    have hex_u : ∃ y ∈ P.E, y + Z (lam * X', y) ≤ φ X' u := ⟨u, hgr.1⟩
    simp only [hex_u, ↓reduceIte, hgr.csSup_eq]
  -- Derivative identities along the graph `Y' = φ X' y'` (`y' ∈ P.E`):
  have hfderiv_on_graph : ∀ X' y', y' ∈ P.E →
      (-(fderiv ℝ (physScalar P lam Z) (X', φ X' y') (0, 1))) * derivWithin (φ X') P.E y' = P.p y' ∧
      (fderiv ℝ (physScalar P lam Z) (X', φ X' y') (1, 0)) * derivWithin (φ X') P.E y' =
        lam * P.p y' * deriv (fun x => Z (x, y')) (lam * X') := by
    intro X' y' hy'
    have huE : UniqueDiffOn ℝ P.E := fun y hy => by
      rw [hE_eq] at hy ⊢
      rcases hy with h | h
      · exact (uniqueDiffOn_Icc (neg_lt_neg hP.lo_lt_hi) y h).mono subset_union_left
      · exact (uniqueDiffOn_Icc hP.lo_lt_hi y h).mono subset_union_right
    have hcomp_eq : ∀ u ∈ P.E, physScalar P lam Z (X', φ X' u) = P.b u := hphys_on_graph X'
    have hφ_hd : HasDerivWithinAt (φ X') (derivWithin (φ X') P.E y') P.E y' :=
      ((hφ_cd1 X').differentiableOn (by simp) y' hy').hasDerivWithinAt
    have hθ_comp_y : HasDerivWithinAt (fun u => physScalar P lam Z (X', φ X' u))
        (fderiv ℝ (physScalar P lam Z) (X', φ X' y') (0, derivWithin (φ X') P.E y')) P.E y' := by
      have h1 := (hθ_diff (X', φ X' y')).comp_hasDerivWithinAt y' ((hasDerivWithinAt_const y' P.E X').prodMk hφ_hd)
      exact h1
    have hb_hd : HasDerivWithinAt P.b (-P.p y') P.E y' := by
      have h1 : HasDerivAt P.b (-P.p y') y' := by
        rw [← hP.b_deriv y']; exact (hP.b_smooth.differentiable (by simp) y').hasDerivAt
      exact h1.hasDerivWithinAt
    have hdy_eq : fderiv ℝ (physScalar P lam Z) (X', φ X' y') (0, derivWithin (φ X') P.E y') = -P.p y' :=
      ((hθ_comp_y.congr (fun u hu => (hcomp_eq u hu).symm) (hcomp_eq y' hy').symm).derivWithin (huE y' hy')).symm.trans
        (hb_hd.derivWithin (huE y' hy'))
    have hsmul : ((0 : ℝ), derivWithin (φ X') P.E y') = derivWithin (φ X') P.E y' • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsmul, map_smul, smul_eq_mul] at hdy_eq
    have hpart1 : (-(fderiv ℝ (physScalar P lam Z) (X', φ X' y') (0, 1))) * derivWithin (φ X') P.E y' = P.p y' := by
      linarith
    -- Differentiate `X ↦ physScalar P lam Z (X, y' + Z (lam * X, y')) = P.b y'` at `X'`:
    have hZx_hd : HasDerivAt (fun X => Z (lam * X, y')) (lam * deriv (fun x => Z (x, y')) (lam * X')) X' := by
      have hZ_diff_x : HasDerivAt (fun x => Z (x, y')) (deriv (fun x => Z (x, y')) (lam * X')) (lam * X') := by
        have hcomp : ContDiffOn ℝ (1 : ℕ) (fun x : ℝ => Z (x, y')) univ :=
          hZ1.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x _ => ⟨trivial, hy'⟩
        exact ((hcomp.differentiableOn (by simp)).differentiableAt Filter.univ_mem).hasDerivAt
      have hmul : HasDerivAt (fun X : ℝ => lam * X) lam X' := by simpa using (hasDerivAt_id X').const_mul lam
      have hc := hZ_diff_x.comp X' hmul
      rw [mul_comm] at hc
      exact hc
    have hθ_comp_x : HasDerivAt (physScalar P lam Z ∘ fun X => (X, y' + Z (lam * X, y')))
        (fderiv ℝ (physScalar P lam Z) (X', φ X' y') (1, lam * deriv (fun x => Z (x, y')) (lam * X'))) X' := by
      have hpair : HasDerivAt (fun X => (X, y' + Z (lam * X, y')))
          (1, lam * deriv (fun x => Z (x, y')) (lam * X')) X' :=
        (hasDerivAt_id X').prodMk (hZx_hd.const_add y')
      exact (hθ_diff (X', φ X' y')).comp_hasDerivAt X' hpair
    have hconst_x : (physScalar P lam Z ∘ fun X => (X, y' + Z (lam * X, y'))) = fun _ => P.b y' :=
      funext fun X => hphys_on_graph X y' hy'
    rw [hconst_x] at hθ_comp_x
    have hdx_zero : fderiv ℝ (physScalar P lam Z) (X', φ X' y') (1, lam * deriv (fun x => Z (x, y')) (lam * X')) = 0 :=
      hθ_comp_x.unique (hasDerivAt_const X' (P.b y'))
    have hdecomp : ((1 : ℝ), lam * deriv (fun x => Z (x, y')) (lam * X')) =
        ((1 : ℝ), (0 : ℝ)) + (lam * deriv (fun x => Z (x, y')) (lam * X')) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hdecomp, map_add, map_smul, smul_eq_mul] at hdx_zero
    have hpart2 : fderiv ℝ (physScalar P lam Z) (X', φ X' y') (1, 0) * derivWithin (φ X') P.E y' =
        lam * P.p y' * deriv (fun x => Z (x, y')) (lam * X') := by
      have h1 : fderiv ℝ (physScalar P lam Z) (X', φ X' y') (1, 0) =
          -(lam * deriv (fun x => Z (x, y')) (lam * X')) * fderiv ℝ (physScalar P lam Z) (X', φ X' y') (0, 1) := by linarith
      rw [h1]
      calc -(lam * deriv (fun x => Z (x, y')) (lam * X')) * fderiv ℝ (physScalar P lam Z) (X', φ X' y') (0, 1) *
              derivWithin (φ X') P.E y'
          = lam * (-(fderiv ℝ (physScalar P lam Z) (X', φ X' y') (0, 1)) * derivWithin (φ X') P.E y') *
              deriv (fun x => Z (x, y')) (lam * X') := by ring
        _ = lam * P.p y' * deriv (fun x => Z (x, y')) (lam * X') := by rw [hpart1]
    exact ⟨hpart1, hpart2⟩
  -- Outside `φ X' '' P.E`, `physScalar P lam Z` is locally constant, hence `fderiv = 0`:
  have hfderiv_zero_outside : ∀ X' Y', Y' ∉ φ X' '' P.E → fderiv ℝ (physScalar P lam Z) (X', Y') = 0 := by
    intro X' Y' hnot
    -- The two closed intervals `I₋ = φ X' '' Icc (-hi) (-lo)` and `I₊ = φ X' '' Icc lo hi` are compact,
    -- and `φ X' '' P.E = I₋ ∪ I₊` is closed! Since `Y' ∉ I₋ ∪ I₊`, `Y'` lies in one of the three open gaps:
    -- `(-∞, φ(-hi))`, `(φ(-lo), φ(lo))`, or `(φ(hi), ∞)`, where `physScalar` is constant (`0`, `1`, or `0`)!
    have hhiE : P.hi ∈ P.E := by rw [hE_eq]; exact Or.inr ⟨hP.lo_lt_hi.le, le_rfl⟩
    have hloE : P.lo ∈ P.E := by rw [hE_eq]; exact Or.inr ⟨le_rfl, hP.lo_lt_hi.le⟩
    have hnhiE : -P.hi ∈ P.E := by rw [hE_eq]; exact Or.inl ⟨le_rfl, by linarith [hP.lo_lt_hi]⟩
    have hnloE : -P.lo ∈ P.E := by rw [hE_eq]; exact Or.inl ⟨by linarith [hP.lo_lt_hi], le_rfl⟩
    have hcont_neg : ContinuousOn (φ X') (Icc (-P.hi) (-P.lo)) :=
      (hφ_cd1 X').continuousOn.mono (by rw [hE_eq]; exact subset_union_left)
    have hcont_pos : ContinuousOn (φ X') (Icc P.lo P.hi) :=
      (hφ_cd1 X').continuousOn.mono (by rw [hE_eq]; exact subset_union_right)
    have himg_neg : Icc (φ X' (-P.hi)) (φ X' (-P.lo)) ⊆ φ X' '' P.E :=
      (intermediate_value_Icc (by linarith [hP.lo_lt_hi]) hcont_neg).trans
        (image_mono (by rw [hE_eq]; exact subset_union_left))
    have himg_pos : Icc (φ X' P.lo) (φ X' P.hi) ⊆ φ X' '' P.E :=
      (intermediate_value_Icc hP.lo_lt_hi.le hcont_pos).trans
        (image_mono (by rw [hE_eq]; exact subset_union_right))
    have hgap_ord1 : φ X' (-P.hi) ≤ φ X' (-P.lo) :=
      (hφ_strict X').1.monotoneOn ⟨le_rfl, by linarith [hP.lo_lt_hi]⟩ ⟨by linarith [hP.lo_lt_hi], le_rfl⟩ (by linarith [hP.lo_lt_hi])
    have hgap_ord2 : φ X' (-P.lo) < φ X' P.lo := by
      have h1 := hok.small (lam * X') (-P.lo) hnloE
      have h2 := hok.small (lam * X') P.lo hloE
      dsimp only [φ]; linarith [(abs_le.1 h1).2, (abs_le.1 h2).1, hP.lo_pos]
    have hgap_ord3 : φ X' P.lo ≤ φ X' P.hi :=
      (hφ_strict X').2.monotoneOn ⟨le_rfl, hP.lo_lt_hi.le⟩ ⟨hP.lo_lt_hi.le, le_rfl⟩ hP.lo_lt_hi.le
    have hcases : Y' < φ X' (-P.hi) ∨ (φ X' (-P.lo) < Y' ∧ Y' < φ X' P.lo) ∨ φ X' P.hi < Y' := by
      by_contra hc; push Not at hc
      rcases le_or_gt Y' (φ X' (-P.lo)) with h1 | h1
      · exact hnot (himg_neg ⟨hc.1, h1⟩)
      · rcases lt_or_ge Y' (φ X' P.lo) with h2 | h2
        · exact (not_lt.2 (hc.2.1 h1)) h2
        · exact hnot (himg_pos ⟨h2, hc.2.2⟩)
    -- In each open gap, `physScalar P lam Z` is constant on a 2D neighborhood of `(X', Y')`!
    have hconst_nhd : ∃ c : ℝ, ∀ᶠ w : ℝ × ℝ in 𝓝 (X', Y'), physScalar P lam Z w = c := by
      have hcont_at : ∀ y ∈ P.E, Continuous (fun X => φ X y) := fun y hy =>
        continuous_const.add (hZ1.1.continuousOn.comp_continuous
          ((continuous_const.mul continuous_id).prodMk continuous_const) fun X => ⟨trivial, hy⟩)
      rcases hcases with hlt | ⟨hmid1, hmid2⟩ | hgt
      · refine ⟨0, ?_⟩
        have hopen : IsOpen {w : ℝ × ℝ | w.2 < φ w.1 (-P.hi)} :=
          isOpen_lt continuous_snd ((hcont_at (-P.hi) hnhiE).comp continuous_fst)
        filter_upwards [hopen.mem_nhds hlt] with w hw
        -- `w.2 < φ w.1 (-P.hi) ≤ φ w.1 y` for all `y ∈ P.E`, so `{y ∈ P.E | φ w.1 y ≤ w.2} = ∅`!
        have hempty : {y | y ∈ P.E ∧ y + Z (lam * w.1, y) ≤ w.2} = ∅ := by
          ext y; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
          intro hy
          have hle : φ w.1 (-P.hi) ≤ φ w.1 y := by
            rw [hE_eq] at hy
            rcases hy with hy1 | hy2
            · exact (hφ_strict w.1).1.monotoneOn ⟨le_rfl, by linarith [hP.lo_lt_hi]⟩ hy1 hy1.1
            · have h1 := (hφ_strict w.1).1.monotoneOn ⟨le_rfl, by linarith [hP.lo_lt_hi]⟩ ⟨by linarith [hP.lo_lt_hi], le_rfl⟩ (by linarith [hP.lo_lt_hi])
              have h2 : φ w.1 (-P.lo) < φ w.1 P.lo := by
                have ha := hok.small (lam * w.1) (-P.lo) hnloE; have hb := hok.small (lam * w.1) P.lo hloE
                dsimp only [φ]; linarith [(abs_le.1 ha).2, (abs_le.1 hb).1, hP.lo_pos]
              have h3 := (hφ_strict w.1).2.monotoneOn ⟨le_rfl, hP.lo_lt_hi.le⟩ hy2 hy2.1
              linarith
          exact hw.trans_le hle
        dsimp only [physScalar, graphScalar]
        split_ifs with hne
        · exfalso; obtain ⟨y, hy⟩ := hne; exact Set.notMem_empty y (hempty ▸ hy)
        · exact hP.b_top P.hi le_rfl
      · refine ⟨1, ?_⟩
        have hopen : IsOpen {w : ℝ × ℝ | φ w.1 (-P.lo) < w.2 ∧ w.2 < φ w.1 P.lo} :=
          (isOpen_lt ((hcont_at (-P.lo) hnloE).comp continuous_fst) continuous_snd).inter
            (isOpen_lt continuous_snd ((hcont_at P.lo hloE).comp continuous_fst))
        filter_upwards [hopen.mem_nhds ⟨hmid1, hmid2⟩] with w ⟨hw1, hw2⟩
        have hgr : IsGreatest {y | y ∈ P.E ∧ y + Z (lam * w.1, y) ≤ w.2} (-P.lo) := by
          refine ⟨⟨hnloE, hw1.le⟩, fun y ⟨hyE, hy_le⟩ => ?_⟩
          rw [hE_eq] at hyE
          rcases hyE with hy1 | hy2
          · exact hy1.2
          · exfalso
            have h3 := (hφ_strict w.1).2.monotoneOn ⟨le_rfl, hP.lo_lt_hi.le⟩ hy2 hy2.1
            dsimp only [φ] at h3 hw2; linarith
        dsimp only [physScalar, graphScalar]
        have hex_ne : ∃ y ∈ P.E, y + Z (lam * w.1, y) ≤ w.2 := ⟨-P.lo, hgr.1⟩
        simp only [hex_ne, ↓reduceIte, hgr.csSup_eq]
        have h0 : ∀ t ∈ uIcc (0 : ℝ) (-P.lo), deriv P.b t = 0 := fun t ht => by
          rw [hP.b_deriv]
          have htabs : |t| ≤ P.lo := by
            rw [Set.mem_uIcc] at ht; rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · linarith [hP.lo_pos]
            · rw [abs_of_nonpos h2]; linarith
          have h1 := hP.φ_zero |t| (abs_nonneg t) (fun h => not_lt.2 htabs h.1)
          rcases le_total 0 t with ht0 | ht0
          · rw [abs_of_nonneg ht0] at h1; simp [Profile.p, h1]
          · rw [abs_of_nonpos ht0, hP.φ_even] at h1; simp [Profile.p, h1]
        have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := P.b) (f' := deriv P.b) (a := 0) (b := -P.lo)
          (fun t _ => (hP.b_smooth.differentiable (by simp) t).hasDerivAt)
          ((hP.b_smooth.continuous_deriv (by simp)).intervalIntegrable _ _)
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) h0, intervalIntegral.integral_zero] at hint
        linarith [hP.b_zero]
      · refine ⟨0, ?_⟩
        have hopen : IsOpen {w : ℝ × ℝ | φ w.1 P.hi < w.2} :=
          isOpen_lt ((hcont_at P.hi hhiE).comp continuous_fst) continuous_snd
        filter_upwards [hopen.mem_nhds hgt] with w hw
        have hgr : IsGreatest {y | y ∈ P.E ∧ y + Z (lam * w.1, y) ≤ w.2} P.hi :=
          ⟨⟨hhiE, hw.le⟩, fun y ⟨hyE, _⟩ => (abs_le.1 hyE.2).2⟩
        dsimp only [physScalar, graphScalar]
        have hex_ne : ∃ y ∈ P.E, y + Z (lam * w.1, y) ≤ w.2 := ⟨P.hi, hgr.1⟩
        simp only [hex_ne, ↓reduceIte, hgr.csSup_eq, hP.b_top P.hi le_rfl]
    obtain ⟨c, hc⟩ := hconst_nhd
    have hfd := (hasFDerivAt_const (𝕜 := ℝ) c (X', Y')).congr_of_eventuallyEq hc
    exact hfd.fderiv
  -- Generic substitution `∫ z', Gcut(z - z') * F(z') = (1/lam) ∫ x', ∫ y' in P.E, Gcut((a.1-x')/lam, a.2-y'+Za-Z(x',y')) * q(x', y')`:
  have hsubst : ∀ (F q : ℝ × ℝ → ℝ),
      Integrable (fun z' : ℝ × ℝ => Gcut ϱ d (a.1 / lam - z'.1, a.2 + Z a - z'.2) * F z') volume →
      (∀ X' Y', Y' ∉ φ X' '' P.E → F (X', Y') = 0) →
      (∀ X' y', y' ∈ P.E → F (X', φ X' y') * derivWithin (φ X') P.E y' = q (lam * X', y')) →
      ∫ z' : ℝ × ℝ, Gcut ϱ d (a.1 / lam - z'.1, a.2 + Z a - z'.2) * F z' =
        Tcut ϱ d lam P Z q a := by
    intro F q hF_int hF_zero hF_val
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hF_int]
    -- Change of variable `X' = x' / lam` (`dx' = lam * dX'`):
    have houter : ∀ X' : ℝ, Integrable (fun Y' => Gcut ϱ d (a.1 / lam - X', a.2 + Z a - Y') * F (X', Y')) volume →
        ∫ Y' : ℝ, Gcut ϱ d (a.1 / lam - X', a.2 + Z a - Y') * F (X', Y') =
        ∫ y' in P.E, Gcut ϱ d (a.1 / lam - X', a.2 - y' + Z a - Z (lam * X', y')) * q (lam * X', y') := by
      intro X' hX'_int
      have hdisj_img : Disjoint (φ X' '' Icc (-P.hi) (-P.lo)) (φ X' '' Icc P.lo P.hi) := by
        rw [Set.disjoint_left]
        rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
        have h1 := (hφ_strict X').1.monotoneOn hy₁ ⟨by linarith [hP.lo_lt_hi], le_rfl⟩ hy₁.2
        have h2 := (hφ_strict X').2.monotoneOn ⟨le_rfl, hP.lo_lt_hi.le⟩ hy₂ hy₂.1
        have h3 : φ X' (-P.lo) < φ X' P.lo := by
          have ha := hok.small (lam * X') (-P.lo) (by rw [hE_eq]; exact Or.inl ⟨by linarith [hP.lo_lt_hi], le_rfl⟩)
          have hb := hok.small (lam * X') P.lo (by rw [hE_eq]; exact Or.inr ⟨le_rfl, hP.lo_lt_hi.le⟩)
          dsimp only [φ]; linarith [(abs_le.1 ha).2, (abs_le.1 hb).1, hP.lo_pos]
        linarith
      have hsub_1 : ∀ {u v : ℝ} (huv : u < v) (hI : Icc u v ⊆ P.E) (hsm : StrictMonoOn (φ X') (Icc u v)),
          ∫ Y' in φ X' '' Icc u v, Gcut ϱ d (a.1 / lam - X', a.2 + Z a - Y') * F (X', Y') =
          ∫ y' in Icc u v, Gcut ϱ d (a.1 / lam - X', a.2 - y' + Z a - Z (lam * X', y')) * q (lam * X', y') := by
        intro u v huv hI hsm
        have hhd_on : ∀ y' ∈ Icc u v, HasDerivWithinAt (φ X') (derivWithin (φ X') P.E y') (Icc u v) y' := fun y' hy' =>
          (((hφ_cd1 X').differentiableOn (by simp) y' (hI hy')).hasDerivWithinAt).mono hI
        rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hhd_on hsm.injOn]
        refine setIntegral_congr_fun measurableSet_Icc fun y' hy' => ?_
        have hdp : 0 < derivWithin (φ X') P.E y' := lt_of_lt_of_le (by norm_num) (hφ_deriv_pos X' y' (hI hy'))
        rw [smul_eq_mul, abs_of_pos hdp]
        have harg : a.2 + Z a - φ X' y' = a.2 - y' + Z a - Z (lam * X', y') := by dsimp only [φ]; ring
        rw [harg, ← hF_val X' y' (hI hy')]; ring
      have hneg_m : MeasurableSet (φ X' '' Icc (-P.hi) (-P.lo)) :=
        (isCompact_Icc.image_of_continuousOn ((hφ_cd1 X').continuousOn.mono (by rw [hE_eq]; exact subset_union_left))).isClosed.measurableSet
      have hpos_m : MeasurableSet (φ X' '' Icc P.lo P.hi) :=
        (isCompact_Icc.image_of_continuousOn ((hφ_cd1 X').continuousOn.mono (by rw [hE_eq]; exact subset_union_right))).isClosed.measurableSet
      have hU_img : φ X' '' P.E = (φ X' '' Icc (-P.hi) (-P.lo)) ∪ (φ X' '' Icc P.lo P.hi) := by
        rw [hE_eq, Set.image_union]
      have hEq_U : ∫ Y' : ℝ, Gcut ϱ d (a.1 / lam - X', a.2 + Z a - Y') * F (X', Y') =
          ∫ Y' in φ X' '' P.E, Gcut ϱ d (a.1 / lam - X', a.2 + Z a - Y') * F (X', Y') := by
        symm; exact setIntegral_eq_integral_of_forall_compl_eq_zero fun Y' hY' => by rw [hF_zero X' Y' hY', mul_zero]
      rw [hEq_U, hU_img, setIntegral_union hdisj_img hpos_m hX'_int.integrableOn hX'_int.integrableOn,
        hsub_1 (by linarith [hP.lo_lt_hi]) (by rw [hE_eq]; exact subset_union_left) (hφ_strict X').1,
        hsub_1 hP.lo_lt_hi (by rw [hE_eq]; exact subset_union_right) (hφ_strict X').2,
        hE_eq, setIntegral_union (Disjoint.mono_left Icc_subset_Iic_self
          (Disjoint.mono_right Icc_subset_Ici_self (Set.Iic_disjoint_Ici.2 (by linarith [hP.lo_pos]))))
          measurableSet_Icc]
      · have hint_i : ∀ {u v : ℝ} (hI : Icc u v ⊆ P.E) (hsm : StrictMonoOn (φ X') (Icc u v)),
            IntegrableOn (fun y' => Gcut ϱ d (a.1 / lam - X', a.2 - y' + Z a - Z (lam * X', y')) * q (lam * X', y'))
              (Icc u v) volume := fun {u v} hI hsm => by
          have hhd_on : ∀ y' ∈ Icc u v, HasDerivWithinAt (φ X') (derivWithin (φ X') P.E y') (Icc u v) y' := fun y' hy' =>
            (((hφ_cd1 X').differentiableOn (by simp) y' (hI hy')).hasDerivWithinAt).mono hI
          have h1 := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hhd_on hsm.injOn
            (g := fun Y' => Gcut ϱ d (a.1 / lam - X', a.2 + Z a - Y') * F (X', Y'))).1 hX'_int.integrableOn
          refine h1.congr_fun (fun y' hy' => ?_) measurableSet_Icc
          dsimp only
          have hdp : 0 < derivWithin (φ X') P.E y' := lt_of_lt_of_le (by norm_num) (hφ_deriv_pos X' y' (hI hy'))
          rw [smul_eq_mul, abs_of_pos hdp]
          have harg : a.2 + Z a - φ X' y' = a.2 - y' + Z a - Z (lam * X', y') := by dsimp only [φ]; ring
          rw [harg, ← hF_val X' y' (hI hy')]; ring
        exact hint_i (by rw [hE_eq]; exact subset_union_left) (hφ_strict X').1
      · have hint_i : ∀ {u v : ℝ} (hI : Icc u v ⊆ P.E) (hsm : StrictMonoOn (φ X') (Icc u v)),
            IntegrableOn (fun y' => Gcut ϱ d (a.1 / lam - X', a.2 - y' + Z a - Z (lam * X', y')) * q (lam * X', y'))
              (Icc u v) volume := fun {u v} hI hsm => by
          have hhd_on : ∀ y' ∈ Icc u v, HasDerivWithinAt (φ X') (derivWithin (φ X') P.E y') (Icc u v) y' := fun y' hy' =>
            (((hφ_cd1 X').differentiableOn (by simp) y' (hI hy')).hasDerivWithinAt).mono hI
          have h1 := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hhd_on hsm.injOn
            (g := fun Y' => Gcut ϱ d (a.1 / lam - X', a.2 + Z a - Y') * F (X', Y'))).1 hX'_int.integrableOn
          refine h1.congr_fun (fun y' hy' => ?_) measurableSet_Icc
          dsimp only
          have hdp : 0 < derivWithin (φ X') P.E y' := lt_of_lt_of_le (by norm_num) (hφ_deriv_pos X' y' (hI hy'))
          rw [smul_eq_mul, abs_of_pos hdp]
          have harg : a.2 + Z a - φ X' y' = a.2 - y' + Z a - Z (lam * X', y') := by dsimp only [φ]; ring
          rw [harg, ← hF_val X' y' (hI hy')]; ring
        exact hint_i (by rw [hE_eq]; exact subset_union_right) (hφ_strict X').2
    -- Apply `houter` a.e. in `X'` (via `hF_int.prod_left_ae`) and substitute `x' = lam * X'`!
    have hae_X : ∀ᵐ X' ∂volume, Integrable (fun Y' => Gcut ϱ d (a.1 / lam - X', a.2 + Z a - Y') * F (X', Y')) volume :=
      (MeasureTheory.integrable_prod_iff hF_int.aestronglyMeasurable).1 (by rwa [← Measure.volume_eq_prod]) |>.1
    rw [integral_congr_ae (hae_X.mono fun X' hX' => houter X' hX')]
    have hcomp := Measure.integral_comp_mul_left (g := fun x' => ∫ y' in P.E,
      Gcut ϱ d ((a.1 - x') / lam, a.2 - y' + Z a - Z (x', y')) * q (x', y') / lam) lam
    simp only [abs_inv, abs_of_pos hlam, smul_eq_mul] at hcomp
    unfold Tcut
    have hlhs : (∫ X' : ℝ, ∫ y' in P.E, Gcut ϱ d (a.1 / lam - X', a.2 - y' + Z a - Z (lam * X', y')) * q (lam * X', y')) =
        lam * ∫ X' : ℝ, ∫ y' in P.E, Gcut ϱ d ((a.1 - lam * X') / lam, a.2 - y' + Z a - Z (lam * X', y')) * q (lam * X', y') / lam := by
      rw [← integral_const_mul]
      congr 1; ext X'; rw [← integral_const_mul]; congr 1; ext y'
      rw [show a.1 / lam - X' = (a.1 - lam * X') / lam by field_simp [hlam.ne']]
      field_simp [hlam.ne']
    rw [hlhs, hcomp, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
  -- Apply `hsubst` to both components of `Kd`:
  have hF1_int : Integrable (fun z' : ℝ × ℝ => Gcut ϱ d (a.1 / lam - z'.1, a.2 + Z a - z'.2) *
      (-(fderiv ℝ (physScalar P lam Z) z' (0, 1)))) volume :=
    hint_Gcut (a.1 / lam, a.2 + Z a) (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp hθ'_cont).neg) fun z' => by
      rw [abs_neg, ← Real.norm_eq_abs]
      calc ‖fderiv ℝ (physScalar P lam Z) z' (0, 1)‖
          ≤ ‖fderiv ℝ (physScalar P lam Z) z'‖ * ‖((0 : ℝ), (1 : ℝ))‖ := (fderiv ℝ _ _).le_opNorm _
        _ ≤ M * 1 := by rw [show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by simp [Prod.norm_def]]; exact mul_le_mul_of_nonneg_right (hθ'_bd z') zero_le_one
        _ = M := mul_one M
  have hF2_int : Integrable (fun z' : ℝ × ℝ => Gcut ϱ d (a.1 / lam - z'.1, a.2 + Z a - z'.2) *
      fderiv ℝ (physScalar P lam Z) z' (1, 0)) volume :=
    hint_Gcut (a.1 / lam, a.2 + Z a) ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp hθ'_cont) fun z' => by
      rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ (physScalar P lam Z) z' (1, 0)‖
          ≤ ‖fderiv ℝ (physScalar P lam Z) z'‖ * ‖((1 : ℝ), (0 : ℝ))‖ := (fderiv ℝ _ _).le_opNorm _
        _ ≤ M * 1 := by rw [show ‖((1 : ℝ), (0 : ℝ))‖ = 1 by simp [Prod.norm_def]]; exact mul_le_mul_of_nonneg_right (hθ'_bd z') zero_le_one
        _ = M := mul_one M
  ext
  · simp only
    rw [← MeasureTheory.integral_neg]
    have hneg : (∫ z' : ℝ × ℝ, -(Gcut ϱ d ((a.1 / lam, a.2 + Z a) - z') * fderiv ℝ (physScalar P lam Z) z' (0, 1))) =
        ∫ z' : ℝ × ℝ, Gcut ϱ d (a.1 / lam - z'.1, a.2 + Z a - z'.2) * (-(fderiv ℝ (physScalar P lam Z) z' (0, 1))) := by
      congr 1; ext z'; rw [← mul_neg]; rfl
    rw [hneg]
    exact hsubst _ (fun q => P.p q.2) hF1_int
      (fun X' Y' hnot => by simp [hfderiv_zero_outside X' Y' hnot])
      (fun X' y' hy' => (hfderiv_on_graph X' y' hy').1)
  · simp only
    have h2 : (∫ z' : ℝ × ℝ, Gcut ϱ d ((a.1 / lam, a.2 + Z a) - z') * fderiv ℝ (physScalar P lam Z) z' (1, 0)) =
        ∫ z' : ℝ × ℝ, Gcut ϱ d (a.1 / lam - z'.1, a.2 + Z a - z'.2) * fderiv ℝ (physScalar P lam Z) z' (1, 0) := rfl
    rw [h2, hsubst _ (fun q => lam * P.p q.2 * deriv (fun x => Z (x, q.2)) q.1) hF2_int
      (fun X' Y' hnot => by simp [hfderiv_zero_outside X' Y' hnot])
      (fun X' y' hy' => (hfderiv_on_graph X' y' hy').2)]
    unfold Tcut
    rw [← integral_const_mul]; congr 1; ext x'; rw [← integral_const_mul]; congr 1; ext y'; ring

/-- Exact identification of `graphVel ϱ (some d) P 1 Z - graphVel ϱ (some d) P 1 0` with
`(vel1Cut, vel2Cut)` of the `C^2` strip extension `Ze` (`d ≥ 4 * (P.hi + 1)`). -/
lemma graphVel_cut_sub_zero_eq_velCut (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {N d : ℝ} (hN : 0 < N) (hd : 4 * (P.hi + 1) ≤ d)
    {Z Ze : ℝ × ℝ → ℝ} {δ δe : ℝ}
    (hZ_per : PerX N Z) (hZ_Cm : CmLe P 1 Z δ) (hok : GraphOK P Z)
    (hδe0 : 0 ≤ δe) (hδe4 : δe ≤ 1 / 4)
    (hZe_cd : ContDiff ℝ (2 : ℕ) Ze)
    (hZe_bd : ∀ i ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze q‖ ≤ δe)
    (hZe_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, Ze q = Z q)
    {a : ℝ × ℝ} (ha : a.2 ∈ P.E) :
    graphVel ϱ (some d) P 1 Z a - graphVel ϱ (some d) P 1 (fun _ => 0) a =
      (vel1Cut ϱ d P.hi P.p Ze a, vel2Cut ϱ d P.hi P.p Ze a) := by
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  have hd_pos : 0 < d := by linarith
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have h0_Cm1 : CmLe P 1 (fun _ : ℝ × ℝ => (0 : ℝ)) 0 := cmLe_zero le_rfl
  have h0_ok : GraphOK P (fun _ => 0) :=
    graphOK_of_cmLe_small' hP le_rfl le_rfl (by linarith [hP.lo_pos]) (by norm_num) h0_Cm1
  rw [Vgraph_cut_of_cmLe1 ϱ hP hN hd_pos zero_lt_one hZ_per hZ_Cm hok a,
      Vgraph_cut_of_cmLe1 ϱ hP hN hd_pos zero_lt_one (fun _ => rfl) h0_Cm1 h0_ok a]
  have ha_abs : |a.2| ≤ P.hi := ha.2
  have hZex_eq : ∀ x' : ℝ, ∀ y' ∈ P.E, deriv (fun s => Z (s, y')) x' = deriv (fun s => Ze (s, y')) x' :=
    fun x' y' hy' => congrArg (fun f => deriv f x') (funext fun s => (hZe_eq (s, y') ⟨trivial, hy'⟩).symm)
  have hp_zero : ∀ y, |y| ∉ Ioo P.lo P.hi → P.p y = 0 := fun y hy => by
    have h1 := hP.φ_zero |y| (abs_nonneg y) hy
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h] at h1; simp [Profile.p, h1]
    · rw [abs_of_nonpos h, hP.φ_even] at h1; simp [Profile.p, h1]
  ext
  · simp only [Prod.fst_sub, Tcut, div_one, add_zero, sub_zero, hE_eq]
    have h1 : (∫ x', ∫ y' in Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
          Gcut ϱ d (a.1 - x', a.2 - y' + Z a - Z (x', y')) * P.p y') =
        ∫ x', ∫ y' in Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
          Gcut ϱ d (a.1 - x', a.2 - y' + Ze a - Ze (x', y')) * P.p y' := by
      congr 1; ext x'
      refine setIntegral_congr_ae (measurableSet_Icc.union measurableSet_Icc) (Eventually.of_forall fun y' hy' => ?_)
      have hyE : y' ∈ P.E := by rw [hE_eq]; exact hy'
      rw [hZe_eq a ⟨trivial, ha⟩, hZe_eq (x', y') ⟨trivial, hyE⟩]
    rw [h1]
    exact SmoothVel.Tcut_p_sub_zero_eq_tsum ϱ hP.lo_pos hP.lo_lt_hi (profile_p_smooth hP)
      hp_zero hd hδe0 hδe4 hZe_cd hZe_bd ha_abs
  · simp only [Prod.snd_sub, one_mul, deriv_const, mul_zero, Tcut, div_one,
      integral_zero, sub_zero, hE_eq]
    have h2 : (∫ x', ∫ y' in Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
          Gcut ϱ d (a.1 - x', a.2 - y' + Z a - Z (x', y')) * (P.p y' * deriv (fun s => Z (s, y')) x')) =
        ∫ x', ∫ y' in Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
          Gcut ϱ d (a.1 - x', a.2 - y' + Ze a - Ze (x', y')) * (P.p y' * deriv (fun s => Ze (s, y')) x') := by
      congr 1; ext x'
      refine setIntegral_congr_ae (measurableSet_Icc.union measurableSet_Icc) (Eventually.of_forall fun y' hy' => ?_)
      have hyE : y' ∈ P.E := by rw [hE_eq]; exact hy'
      rw [hZe_eq a ⟨trivial, ha⟩, hZe_eq (x', y') ⟨trivial, hyE⟩, hZex_eq x' y' hyE]
    rw [h2]
    exact SmoothVel.Tcut_pZx_eq_tsum ϱ hP.lo_pos hP.lo_lt_hi (profile_p_smooth hP)
      hp_zero hd hδe0 hδe4 hZe_cd hZe_bd ha_abs

lemma graphVel_zero_eq_flat' (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (d : ℝ) (a : ℝ × ℝ) :
    graphVel ϱ (some d) P 1 (fun _ => 0) a = Kd ϱ d (fun w => P.b w.2) a := by
  change Kd ϱ d (physScalar P 1 (fun _ => 0)) (a.1 / 1, a.2 + 0) = Kd ϱ d (fun w => P.b w.2) a
  have hsc : physScalar P 1 (fun _ => 0) = fun w => P.b w.2 := by
    ext w; dsimp only [physScalar]; rw [one_mul, graphScalar_flat P hP]
  rw [hsc, div_one, add_zero]

/-- Pointwise `d → ∞` convergence of `Kd ϱ d (physScalar P lam Z) (q.1 / lam, q.2 + Z q)`
whenever `Z` is `PerX N` and `Z(lam * ·, ·)` is small in `C^2` on `univ ×ˢ P.E`. -/
theorem exists_tendsto_graphVel_of_cmLe2 (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) :
    ∃ ε_gv > 0, ∀ {N lam : ℝ} {Z : ℝ × ℝ → ℝ}, 0 < N → 0 < lam →
      PerX N Z → CmLe P 2 (fun p => Z (lam * p.1, p.2)) ε_gv →
      ∀ q : ℝ × ℝ, q.2 ∈ P.E →
        ∃ v : ℝ × ℝ, Tendsto (fun d : ℝ => Kd ϱ d (physScalar P lam Z) (q.1 / lam, q.2 + Z q)) atTop (𝓝 v) := by
  have hp_zero : ∀ y, |y| ∉ Ioo P.lo P.hi → P.p y = 0 := fun y hy => by
    have h1 := hP.φ_zero |y| (abs_nonneg y) hy
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h] at h1; simp [Profile.p, h1]
    · rw [abs_of_nonpos h, hP.φ_even] at h1; simp [Profile.p, h1]
  obtain ⟨C_ext, hC_ext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi 2
  obtain ⟨C_t, ε_t, hC_t_pos, hε_t_pos, hε_t_le, hTail⟩ :=
    SmoothVel.velCut_tail_bound ϱ hP.lo_pos hP.lo_lt_hi (profile_p_smooth hP) hp_zero 0
  let ε_gv : ℝ := min (min (ε_t / C_ext) (P.lo / 2)) (1 / 2)
  have hε_pos : 0 < ε_gv := lt_min (lt_min (div_pos hε_t_pos hC_ext_pos) (by linarith [hP.lo_pos])) (by norm_num)
  refine ⟨ε_gv, hε_pos, fun {N lam Z} hN hlam hZ_per hZt_Cm q hq => ?_⟩
  let Zt : ℝ × ℝ → ℝ := fun p => Z (lam * p.1, p.2)
  have hZt_per : PerX (N / lam) Zt := fun p => by
    dsimp only [Zt]
    have : lam * (p.1 + 2 * π * (N / lam)) = lam * p.1 + 2 * π * N := by field_simp [hlam.ne']
    rw [this]; exact hZ_per (lam * p.1, p.2)
  let Ze : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi 2 Zt
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hZe_res := hExt Zt ε_gv hε_pos.le (by rw [← hE_eq]; exact hZt_Cm.1) (by rw [← hE_eq]; exact hZt_Cm.2)
  have hδe_le_t : C_ext * ε_gv ≤ ε_t := by
    have h1 : ε_gv ≤ ε_t / C_ext := (min_le_left _ _).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ hC_ext_pos).1 h1; linarith
  have hδe_le4 : C_ext * ε_gv ≤ 1 / 4 := hδe_le_t.trans hε_t_le
  have hZe_eq : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, Ze p = Zt p := fun p hp =>
    StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi 2 Zt (by rw [← hE_eq]; exact hp.2)
  have hZt_ok : GraphOK P Zt := graphOK_of_cmLe_small' hP (by omega) hε_pos.le
    ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _) hZt_Cm
  have hZt_Cm1 : CmLe P 1 Zt ε_gv := cmLe_mono_order (by omega) hZt_Cm
  let a : ℝ × ℝ := (q.1 / lam, q.2)
  have haE : a.2 ∈ P.E := hq
  have hd0_pos : 0 < 4 * (P.hi + 1) := by linarith [hP.lo_pos, hP.lo_lt_hi]
  have hv1_t := (FullTail.tendstoUniformlyOn_limUnder_of_cauchy_inv (α := Unit) (S := univ)
    (F := fun d _ => vel1Cut ϱ d P.hi P.p Ze a) (C := C_t * (C_ext * ε_gv)) (d₀ := 4 * (P.hi + 1))
    (by positivity) hd0_pos (fun d₁ hd₁ d₂ hd₂ _ _ => by
      wlog h12 : d₁ ≤ d₂ generalizing d₁ d₂
      · rw [abs_sub_comm, add_comm]; exact this d₂ hd₂ d₁ hd₁ (le_of_not_ge h12)
      have ht := (hTail d₁ d₂ hd₁ h12 Ze (C_ext * ε_gv) (by positivity) hδe_le_t hZe_res.1 hZe_res.2).1.2 0 (Nat.zero_le _) a
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at ht
      have hpos2 : 0 ≤ 1 / d₂ := div_nonneg zero_le_one (by linarith)
      calc |vel1Cut ϱ d₁ P.hi P.p Ze a - vel1Cut ϱ d₂ P.hi P.p Ze a|
          ≤ C_t * (C_ext * ε_gv) / d₁ := ht
        _ = C_t * (C_ext * ε_gv) * (1 / d₁) := by ring
        _ ≤ C_t * (C_ext * ε_gv) * (1 / d₁ + 1 / d₂) := mul_le_mul_of_nonneg_left (by linarith) (by positivity))).1 () trivial
  have hv2_t := (FullTail.tendstoUniformlyOn_limUnder_of_cauchy_inv (α := Unit) (S := univ)
    (F := fun d _ => vel2Cut ϱ d P.hi P.p Ze a) (C := C_t * (C_ext * ε_gv)) (d₀ := 4 * (P.hi + 1))
    (by positivity) hd0_pos (fun d₁ hd₁ d₂ hd₂ _ _ => by
      wlog h12 : d₁ ≤ d₂ generalizing d₁ d₂
      · rw [abs_sub_comm, add_comm]; exact this d₂ hd₂ d₁ hd₁ (le_of_not_ge h12)
      have ht := (hTail d₁ d₂ hd₁ h12 Ze (C_ext * ε_gv) (by positivity) hδe_le_t hZe_res.1 hZe_res.2).2.2 0 (Nat.zero_le _) a
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at ht
      have hpos2 : 0 ≤ 1 / d₂ := div_nonneg zero_le_one (by linarith)
      calc |vel2Cut ϱ d₁ P.hi P.p Ze a - vel2Cut ϱ d₂ P.hi P.p Ze a|
          ≤ C_t * (C_ext * ε_gv) / d₁ := ht
        _ = C_t * (C_ext * ε_gv) * (1 / d₁) := by ring
        _ ≤ C_t * (C_ext * ε_gv) * (1 / d₁ + 1 / d₂) := mul_le_mul_of_nonneg_left (by linarith) (by positivity))).1 () trivial
  set v₁ := limUnder atTop (fun d : ℝ => vel1Cut ϱ d P.hi P.p Ze a)
  set v₂ := limUnder atTop (fun d : ℝ => vel2Cut ϱ d P.hi P.p Ze a)
  have hflat : Tendsto (fun d : ℝ => graphVel ϱ (some d) P 1 (fun _ => 0) a) atTop (𝓝 (stripU P a.2, (0 : ℝ))) := by
    simp_rw [graphVel_zero_eq_flat' ϱ hP]; exact fullVel_flat ϱ P hP a
  have hdiff : Tendsto (fun d : ℝ => graphVel ϱ (some d) P 1 Zt a - graphVel ϱ (some d) P 1 (fun _ => 0) a)
      atTop (𝓝 (v₁, v₂)) := by
    refine (Filter.Tendsto.prodMk_nhds hv1_t hv2_t).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (4 * (P.hi + 1))] with d hd
    exact (graphVel_cut_sub_zero_eq_velCut ϱ hP (div_pos hN hlam) hd hZt_per hZt_Cm1 hZt_ok
      (by positivity) hδe_le4 hZe_res.1 hZe_res.2 hZe_eq haE).symm
  have hZt_tend : Tendsto (fun d : ℝ => graphVel ϱ (some d) P 1 Zt a) atTop (𝓝 ((v₁, v₂) + (stripU P a.2, 0))) := by
    simpa [sub_add_cancel] using hdiff.add hflat
  refine ⟨(v₁, v₂) + (stripU P a.2, 0), hZt_tend.congr fun d => ?_⟩
  have hsc := graphVel_scaleX ϱ (some d) P hlam.ne' Z q
  simpa only [graphVel, selfVel, Zt, a] using hsc.symm

lemma graphVel_none_sub_zero_eq_limUnder_velCut (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {N : ℝ} (hN : 0 < N)
    {Z Ze : ℝ × ℝ → ℝ} {δ δe : ℝ}
    (hZ_per : PerX N Z) (hZ_Cm : CmLe P 1 Z δ) (hok : GraphOK P Z)
    (hδe0 : 0 ≤ δe) (hδe4 : δe ≤ 1 / 4)
    (hZe_cd : ContDiff ℝ (2 : ℕ) Ze)
    (hZe_bd : ∀ i ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze q‖ ≤ δe)
    (hZe_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, Ze q = Z q)
    {a : ℝ × ℝ} (ha : a.2 ∈ P.E)
    {v₁ v₂ : ℝ}
    (ht1 : Tendsto (fun d : ℝ => vel1Cut ϱ d P.hi P.p Ze a) atTop (𝓝 v₁))
    (ht2 : Tendsto (fun d : ℝ => vel2Cut ϱ d P.hi P.p Ze a) atTop (𝓝 v₂)) :
    graphVel ϱ none P 1 Z a - graphVel ϱ none P 1 (fun _ => 0) a =
      (limUnder atTop (fun d : ℝ => vel1Cut ϱ d P.hi P.p Ze a),
       limUnder atTop (fun d : ℝ => vel2Cut ϱ d P.hi P.p Ze a)) := by
  have hflat : Tendsto (fun d : ℝ => graphVel ϱ (some d) P 1 (fun _ => 0) a) atTop (𝓝 (stripU P a.2, (0 : ℝ))) := by
    simp_rw [graphVel_zero_eq_flat' ϱ hP]; exact fullVel_flat ϱ P hP a
  have hdiff : Tendsto (fun d : ℝ => graphVel ϱ (some d) P 1 Z a - graphVel ϱ (some d) P 1 (fun _ => 0) a)
      atTop (𝓝 (v₁, v₂)) := by
    refine (Filter.Tendsto.prodMk_nhds ht1 ht2).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (4 * (P.hi + 1))] with d hd
    exact (graphVel_cut_sub_zero_eq_velCut ϱ hP hN hd hZ_per hZ_Cm hok hδe0 hδe4 hZe_cd hZe_bd hZe_eq ha).symm
  have hZ_tend : Tendsto (fun d : ℝ => graphVel ϱ (some d) P 1 Z a) atTop (𝓝 ((v₁, v₂) + (stripU P a.2, 0))) := by
    simpa [sub_add_cancel] using hdiff.add hflat
  have hZ_lim : graphVel ϱ none P 1 Z a = (v₁, v₂) + (stripU P a.2, 0) := hZ_tend.limUnder_eq
  have h0_lim : graphVel ϱ none P 1 (fun _ => 0) a = (stripU P a.2, 0) := hflat.limUnder_eq
  rw [hZ_lim, h0_lim, add_sub_cancel_right, ht1.limUnder_eq, ht2.limUnder_eq]

/-- Unconditional reflection-symmetry pack for `graphAZ`, `graphF`, `linF`, `transportCoeff`, `quadQ`
(discharging all `k = none` `Tendsto` hypotheses automatically for small `C^2` periodic graphs). -/
theorem odd_ops_of_cmLe2 (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) :
    ∃ ε_odd > 0, ∀ {N lam Bhat : ℝ} (k : Option ℝ) {Φ : ℝ × ℝ → ℝ × ℝ} {Z f : ℝ × ℝ → ℝ},
      0 < N → 0 < lam →
      PerX N Z → CmLe P 2 (fun p => Z (lam * p.1, p.2)) ε_odd →
      CmLe P 2 (fun p => Z (lam * p.1, p.2) + f (lam * p.1, p.2)) ε_odd →
      PerX N f → ContDiffOn ℝ (1 : ℕ) f (univ ×ˢ P.E) →
      (∀ p, Φ (-p) = -Φ p) → GraphOK P Z → GraphOK P (fun q => Z q + f q) →
      OddGraph Z → OddGraph f →
      ∀ q : ℝ × ℝ, q.2 ∈ P.E →
        graphAZ ϱ k P lam Bhat Φ Z (-q) = -graphAZ ϱ k P lam Bhat Φ Z q ∧
        graphF ϱ k P lam Bhat Φ Z (-q) = -graphF ϱ k P lam Bhat Φ Z q ∧
        linF ϱ k P lam Bhat Φ Z f (-q) = -linF ϱ k P lam Bhat Φ Z f q ∧
        transportCoeff ϱ k P lam Bhat Φ Z f (-q) = -transportCoeff ϱ k P lam Bhat Φ Z f q ∧
        quadQ ϱ k P lam Bhat Φ Z f (-q) = -quadQ ϱ k P lam Bhat Φ Z f q := by
  obtain ⟨ε_gv, hε_gv, hGV⟩ := exists_tendsto_graphVel_of_cmLe2 ϱ hP
  refine ⟨min ε_gv (stripExtSmallEps hP), lt_min hε_gv (stripExtSmallEps_pos hP),
    fun {N lam Bhat} k {Φ Z f} hN hlam hZ_per hZ2 hZf2 hf_per hf_cd1 hΦ hZok hZfok hZodd hfodd q hq => ?_⟩
  have hZ_gv : CmLe P 2 (fun p => Z (lam * p.1, p.2)) ε_gv := cmLe_mono_C (min_le_left _ _) hZ2
  have hZf_gv : CmLe P 2 (fun p => Z (lam * p.1, p.2) + f (lam * p.1, p.2)) ε_gv := cmLe_mono_C (min_le_left _ _) hZf2
  have hZ_se : CmLe P 2 (fun p => Z (lam * p.1, p.2)) (stripExtSmallEps hP) := cmLe_mono_C (min_le_right _ _) hZ2
  have hZf_per : PerX N (fun a => Z a + f a) := fun p => by dsimp only; rw [hZ_per p, hf_per p]
  have hconvZ : k = none → ∃ v, Tendsto (fun d => Kd ϱ d (physScalar P lam Z) (q.1 / lam, q.2 + Z q)) atTop (𝓝 v) :=
    fun _ => hGV hN hlam hZ_per hZ_gv q hq
  have hconvZf : k = none → ∃ v, Tendsto (fun d => Kd ϱ d (physScalar P lam (fun a => Z a + f a))
      (q.1 / lam, q.2 + (Z q + f q))) atTop (𝓝 v) := fun _ => hGV hN hlam hZf_per hZf_gv q hq
  have hpf_per : PerX N (fun p => P.p p.2 * f p) := fun p => by simp only [hf_per p]
  have hpf_cd1 : ContDiffOn ℝ (1 : ℕ) (fun p => P.p p.2 * f p) (univ ×ˢ P.E) :=
    ((profile_p_smooth hP).of_le (by simp) |>.comp contDiff_snd).contDiffOn.mul hf_cd1
  have hconvDx : k = none → ∃ v, Tendsto (fun d => deriv (fun x => Tcut ϱ d lam P Z (fun r => P.p r.2 * f r) (x, q.2)) q.1)
      atTop (𝓝 v) := fun _ => ((dxT_props_of_c1 ϱ hP hN hlam hZ_se).1 hpf_per hpf_cd1 hq).2.1
  have hAZ := graphAZ_odd ϱ k hP (Bhat := Bhat) hΦ hZok hZodd q hconvZ
  have hF := graphF_odd ϱ k hP (Bhat := Bhat) hΦ hZok hZodd q hconvZ
  have hL := linF_odd ϱ k hP (Bhat := Bhat) hΦ hZok hZodd hfodd q (fun x _ => hGV hN hlam hZ_per hZ_gv (x, q.2) hq) hconvDx
  have hT := transportCoeff_odd ϱ k hP (Bhat := Bhat) hΦ hZok hZfok hZodd hfodd q hconvZ hconvZf
  have hQ := quadQ_odd ϱ k hP (Bhat := Bhat) hΦ hZok hZfok hZodd hfodd q (fun x _ => hGV hN hlam hZ_per hZ_gv (x, q.2) hq) hconvZf hconvDx
  exact ⟨hAZ, hF, hL, hT, hQ⟩

/-! ### Section 2: `HmLe ↔ HmCylJ`, Smooth `H^m` Approximation, `CmLe → HmLe`, and Dilation Lipschitz -/

lemma cylMeasure_eq_cylμ (N : ℝ) {P : Profile} (hP : P.IsStrip) :
    cylMeasure N P = cylμ (2 * π * N) P.lo P.hi := by
  unfold cylMeasure cylμ cylE
  rw [profile_E_eq_union hP]

lemma isTest_iff_isTestCyl (N : ℝ) (P : Profile) (ψ : ℝ × ℝ → ℝ) :
    IsTest N P ψ ↔ IsTestCyl (2 * π * N) P.lo P.hi ψ := by
  unfold IsTest IsTestCyl PerX
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun x y => h2 (x, y), h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun q => h2 q.1 q.2, h3⟩

lemma dxy_eq_dxyAux (i j : ℕ) (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    dxy i j ψ q = TailDxT.dxyAux i j ψ q := rfl

lemma weakL2_eq_weakL2Cyl (N : ℝ) {P : Profile} (hP : P.IsStrip) (i j : ℕ) (f : ℝ × ℝ → ℝ) :
    weakL2 N P i j f = weakL2Cyl (2 * π * N) P.lo P.hi i j f := by
  have hμ := cylMeasure_eq_cylμ N hP
  unfold weakL2 weakL2Cyl
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ⟨ψ, hψ1, hψ2⟩ => ?_
    have hψ2' : ∫ q, ψ q ^ 2 ∂cylμ (2 * π * N) P.lo P.hi ≤ 1 := by rwa [← hμ]
    refine le_iSup_of_le ⟨ψ, (isTest_iff_isTestCyl N P ψ).1 hψ1, hψ2'⟩ ?_
    dsimp only; rw [hμ]; rfl
  · refine iSup_le fun ⟨ψ, hψ1, hψ2⟩ => ?_
    have hψ2' : ∫ q, ψ q ^ 2 ∂cylMeasure N P ≤ 1 := by rwa [hμ]
    refine le_iSup_of_le ⟨ψ, (isTest_iff_isTestCyl N P ψ).2 hψ1, hψ2'⟩ ?_
    dsimp only; rw [hμ]; rfl

lemma hmSq_eq_hmSqCyl (N : ℝ) {P : Profile} (hP : P.IsStrip) (m J : ℕ) (f : ℝ × ℝ → ℝ) :
    hmSq N P m J f = hmSqCyl (2 * π * N) P.lo P.hi m J f := by
  unfold hmSq hmSqCyl
  simp_rw [weakL2_eq_weakL2Cyl N hP]

lemma hmLeJ_iff_hmCylJ (N : ℝ) {P : Profile} (hP : P.IsStrip) (m J : ℕ) (f : ℝ × ℝ → ℝ) (A : ℝ) :
    HmLeJ N P m J f A ↔ HmCylJ (2 * π * N) P.lo P.hi m J f A := by
  unfold HmLeJ HmCylJ
  rw [cylMeasure_eq_cylμ N hP, hmSq_eq_hmSqCyl N hP]

lemma hmLe_iff_hmCylJ (N : ℝ) {P : Profile} (hP : P.IsStrip) (m : ℕ) (f : ℝ × ℝ → ℝ) (A : ℝ) :
    HmLe N P m f A ↔ HmCylJ (2 * π * N) P.lo P.hi m m f A :=
  hmLeJ_iff_hmCylJ N hP m m f A

/-- Smooth `2πN`-periodic approximation in `H^m` of ANY `HmLe N P m u A` function (`0 < N`). -/
theorem exists_smooth_hmLe_approx {N : ℝ} (hN : 0 < N) {P : Profile} (hP : P.IsStrip) (m : ℕ)
    {u : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hu : HmLe N P m u A) {η : ℝ} (hη : 0 < η) :
    ∃ v : ℝ × ℝ → ℝ, ContDiff ℝ ∞ v ∧ PerX N v ∧ HmLe N P m (fun q => u q - v q) η := by
  have hP_pos : 0 < 2 * π * N := by positivity
  have hCyl : HmCylJ (2 * π * N) P.lo P.hi m m u A := (hmLe_iff_hmCylJ N hP m u A).1 hu
  rw [HmCylJ_iff_exists_weakDeriv hP_pos hP.lo_pos hP.lo_lt_hi m m hA] at hCyl
  obtain ⟨hu_int, g, hg_mem, hg_weak, _⟩ := hCyl
  let τ : ℝ := η / ((m : ℝ) + 2)
  have hτ : 0 < τ := by positivity
  obtain ⟨v, hv_cd, hv_per, hv_err⟩ :=
    exists_smooth_HmJ_approx hP_pos hP.lo_pos hP.lo_lt_hi m m hu_int hg_mem hg_weak hτ
  refine ⟨v, hv_cd, fun q => hv_per q.1 q.2, (hmLe_iff_hmCylJ N hP m _ η).2 ?_⟩
  let μ := cylμ (2 * π * N) P.lo P.hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP_pos hP.lo_pos hP.lo_lt_hi
  have hv_mem_all : ∀ i ≤ m, ∀ j ≤ min m (m - i), MemLp (TailDxT.dxyAux i j v) 2 μ := fun i _ j _ => by
    let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
    have hcont : Continuous (TailDxT.dxyAux i j v) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
        (hv_cd.continuous_iteratedFDeriv (by simp))
    obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 (2 * π * N) ×ˢ Icc (-P.hi) P.hi) hcont.continuousOn
    refine MemLp.of_bound hcont.aestronglyMeasurable (max M0 0) ?_
    dsimp only [μ]; rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet P.lo P.hi))] with q hq
    have hq' : q ∈ Icc 0 (2 * π * N) ×ˢ Icc (-P.hi) P.hi := by
      refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
      rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hP.lo_pos, hP.lo_lt_hi], by linarith [h'.2, hP.lo_pos, hP.lo_lt_hi]⟩
    exact (hM0 q hq').trans (le_max_left _ _)
  have hv_int : Integrable v μ := (hv_mem_all 0 (Nat.zero_le _) 0 (Nat.zero_le _)).integrable one_le_two
  rw [HmCylJ_iff_exists_weakDeriv hP_pos hP.lo_pos hP.lo_lt_hi m m hη.le]
  refine ⟨hu_int.sub hv_int, fun i j q => g i j q - TailDxT.dxyAux i j v q,
    fun i hi j hj => (hg_mem i hi j hj).sub (hv_mem_all i hi j hj), fun i hi j hj ψ hψ => ?_, ?_⟩
  · have hψ_mem : MemLp ψ 2 μ := hψ.memLp_two hP_pos hP.lo_pos hP.lo_lt_hi
    have hcont_dψ : Continuous (TailDxT.dxyAux i j ψ) := by
      let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
        (hψ.1.continuous_iteratedFDeriv (by simp))
    obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 (2 * π * N) ×ˢ Icc (-P.hi) P.hi) hcont_dψ.continuousOn
    have hint_mul : ∀ f : ℝ × ℝ → ℝ, Integrable f μ → Integrable (fun q => f q * TailDxT.dxyAux i j ψ q) μ := fun f hf => by
      refine (hf.abs.const_mul (max Mψ 0)).mono' (hf.aestronglyMeasurable.mul hcont_dψ.aestronglyMeasurable) ?_
      dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet P.lo P.hi))] with q hq
      have hq' : q ∈ Icc 0 (2 * π * N) ×ˢ Icc (-P.hi) P.hi := by
        refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
        rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hP.lo_pos, hP.lo_lt_hi], by linarith [h'.2, hP.lo_pos, hP.lo_lt_hi]⟩
      rw [Real.norm_eq_abs, abs_mul, mul_comm (max Mψ 0)]
      exact mul_le_mul_of_nonneg_left ((hMψ q hq').trans (le_max_left _ _)) (abs_nonneg _)
    have hibp_v : ∫ p, v p * TailDxT.dxyAux i j ψ p ∂μ =
        (-1 : ℝ) ^ (i + j) * ∫ p, TailDxT.dxyAux i j v p * ψ p ∂μ :=
      ibp_dxyAux_cyl hP_pos hP.lo_pos hP.lo_lt_hi (hv_cd.of_le (by simp)) (fun p => hv_per p.1 p.2) hψ
    have hsub_l : (fun p => (u p - v p) * TailDxT.dxyAux i j ψ p) =
        fun p => u p * TailDxT.dxyAux i j ψ p - v p * TailDxT.dxyAux i j ψ p := funext fun _ => by ring
    have hsub_r : (fun p => (g i j p - TailDxT.dxyAux i j v p) * ψ p) =
        fun p => g i j p * ψ p - TailDxT.dxyAux i j v p * ψ p := funext fun _ => by ring
    rw [hsub_l, integral_sub (hint_mul u hu_int) (hint_mul v hv_int),
      hg_weak i hi j hj ψ hψ, hibp_v, hsub_r,
      integral_sub (show Integrable (fun p => g i j p * ψ p) μ from (hg_mem i hi j hj).integrable_mul hψ_mem)
        (show Integrable (fun p => TailDxT.dxyAux i j v p * ψ p) μ from (hv_mem_all i hi j hj).integrable_mul hψ_mem)]
    ring
  · calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1),
          ∫ p, (g i j p - TailDxT.dxyAux i j v p) ^ 2 ∂μ
        ≤ ∑ _i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (m + 1), τ ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_le : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          refine (Finset.sum_le_sum fun j hj => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ (min_le_left _ _)))
              (fun _ _ _ => sq_nonneg _))
          have hj_le : j ≤ min m (m - i) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          have h1 := hv_err i hi_le j hj_le
          rwa [show (fun a => (TailDxT.dxyAux i j v a - g i j a) ^ 2) =
              fun a => (g i j a - TailDxT.dxyAux i j v a) ^ 2 from funext fun _ => by ring] at h1
      _ = ((m : ℝ) + 1) ^ 2 * τ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ ((m : ℝ) + 2) ^ 2 * τ ^ 2 := by
          have : (m : ℝ) + 1 ≤ (m : ℝ) + 2 := by linarith
          gcongr
      _ = η ^ 2 := by dsimp only [τ]; field_simp

/-- Converting a `CmLe P m f B` bound on a `PerX N` function into `HmLe N P m f (C * √N * B)`. -/
lemma hmLe_of_cmLe {P : Profile} (hP : P.IsStrip) (m : ℕ) :
    ∃ C > 0, ∀ {N : ℝ} {f : ℝ × ℝ → ℝ} {B : ℝ}, 0 < N → 0 ≤ B →
      PerX N f → CmLe P m f B → HmLe N P m f (C * √N * B) := by
  let C : ℝ := ((m : ℝ) + 1) * √(2 * π * (2 * (P.hi - P.lo)))
  have hC_pos : 0 < C := by
    have : 0 < P.hi - P.lo := sub_pos.2 hP.lo_lt_hi
    dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun {N f B} hN hB hf_per hf_cm => ?_⟩
  have hP_pos : 0 < 2 * π * N := by positivity
  rw [hmLe_iff_hmCylJ N hP m f (C * √N * B)]
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  obtain ⟨C_ext, hC_ext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi m
  let fe : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi m f
  have hfe_res := hExt f B hB (by rw [← hE_eq]; exact hf_cm.1) (by rw [← hE_eq]; exact hf_cm.2)
  have hfe_per : ∀ q : ℝ × ℝ, fe (q.1 + 2 * π * N, q.2) = fe q := fun q =>
    StripExt.stripExtOp_perX hP.lo_pos hP.lo_lt_hi m (2 * π * N) hf_per q
  have hfe_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ cylE P.lo P.hi, fe q = f q := fun q hq =>
    StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi m f hq.2
  have hfe_dxy_le : ∀ i j : ℕ, i + j ≤ m → ∀ q ∈ (univ : Set ℝ) ×ˢ cylE P.lo P.hi,
      |TailDxT.dxyAux i j fe q| ≤ B := fun i j hij q hq => by
    have hqE : q ∈ (univ : Set ℝ) ×ˢ P.E := by rw [hE_eq]; exact hq
    have hcd_ij : ContDiffAt ℝ ((i + j : ℕ) : WithTop ℕ∞) fe q :=
      (hfe_res.1.of_le (Nat.cast_le.2 hij)).contDiffAt
    have heq_fderiv : iteratedFDeriv ℝ (i + j) fe q = iteratedFDerivWithin ℝ (i + j) f (univ ×ˢ P.E) q := by
      have h1 : iteratedFDerivWithin ℝ (i + j) fe (univ ×ˢ P.E) q = iteratedFDeriv ℝ (i + j) fe q :=
        iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_univ_prod_E hP) hcd_ij hqE
      rw [← h1]
      exact iteratedFDerivWithin_congr (𝕜 := ℝ) (n := i + j)
        (fun p hp => hfe_eq p (by show p ∈ univ ×ˢ cylE P.lo P.hi; unfold cylE; rw [← hE_eq]; exact hp)) hqE
    dsimp only [TailDxT.dxyAux]
    rw [heq_fderiv]
    let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
    have he_norm : ∀ l : Fin (i + j), ‖e l‖ ≤ 1 := fun l => by
      dsimp only [e]; split_ifs <;> simp [Prod.norm_def]
    have hprod_le1 : ∏ l : Fin (i + j), ‖e l‖ ≤ 1 :=
      prod_fin_le_one (fun l => norm_nonneg (e l)) he_norm
    calc |iteratedFDerivWithin ℝ (i + j) f (univ ×ˢ P.E) q e|
        = ‖iteratedFDerivWithin ℝ (i + j) f (univ ×ˢ P.E) q e‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖iteratedFDerivWithin ℝ (i + j) f (univ ×ˢ P.E) q‖ * ∏ l : Fin (i + j), ‖e l‖ :=
          ContinuousMultilinearMap.le_opNorm _ e
      _ ≤ B * 1 := mul_le_mul (hf_cm.2 (i + j) hij q hqE) hprod_le1
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) hB
      _ = B := mul_one B
  have hfe_hm : HmCylJ (2 * π * N) P.lo P.hi m m fe (C * √N * B) := by
    let μ := cylμ (2 * π * N) P.lo P.hi
    have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP_pos hP.lo_pos hP.lo_lt_hi
    have hμ_real : μ.real univ = 2 * π * N * (2 * (P.hi - P.lo)) := by
      dsimp only [μ, cylμ, Measure.real]
      rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
        Real.volume_Ioc, sub_zero, cylE,
        measure_union (Disjoint.mono_left (Icc_subset_Iic_self)
          (Disjoint.mono_right (Icc_subset_Ici_self) (Set.Iic_disjoint_Ici.2 (by linarith [hP.lo_pos]))))
          measurableSet_Icc,
        Real.volume_Icc, Real.volume_Icc]
      have h1 : 0 ≤ P.hi - P.lo := (sub_pos.2 hP.lo_lt_hi).le
      have h2 : -P.lo - -P.hi = P.hi - P.lo := by ring
      rw [h2, ← ENNReal.ofReal_add h1 h1, ← ENNReal.ofReal_mul (by positivity)]
      rw [ENNReal.toReal_ofReal (by positivity)]; ring
    have hsq_bound : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1),
        ∫ q, TailDxT.dxyAux i j fe q ^ 2 ∂μ ≤ (C * √N * B) ^ 2 := by
      have hterm : ∀ i ≤ m, ∀ j ≤ min m (m - i), ∫ q, TailDxT.dxyAux i j fe q ^ 2 ∂μ ≤ B ^ 2 * μ.real univ := by
        intro i hi j hj
        have hij : i + j ≤ m := by have := hj.trans (min_le_right _ _); omega
        have hcont : Continuous (TailDxT.dxyAux i j fe) := by
          let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
          exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
            ((hfe_res.1.of_le (Nat.cast_le.2 hij)).continuous_iteratedFDeriv le_rfl)
        have hint : Integrable (fun q => TailDxT.dxyAux i j fe q ^ 2) μ := by
          refine (integrable_const (B ^ 2)).mono' (hcont.pow 2).aestronglyMeasurable ?_
          dsimp only [μ]; rw [cylμ_eq_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet P.lo P.hi))] with q hq
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hfe_dxy_le i j hij q ⟨trivial, hq.2⟩) 2
        calc ∫ q, TailDxT.dxyAux i j fe q ^ 2 ∂μ
            ≤ ∫ _q, B ^ 2 ∂μ := integral_mono_ae hint (integrable_const _) (by
                dsimp only [μ]; rw [cylμ_eq_restrict]
                filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet P.lo P.hi))] with q hq
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hfe_dxy_le i j hij q ⟨trivial, hq.2⟩) 2)
          _ = B ^ 2 * μ.real univ := by rw [integral_const, smul_eq_mul, mul_comm]
      calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1),
            ∫ q, TailDxT.dxyAux i j fe q ^ 2 ∂μ
          ≤ ∑ _i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (m + 1), B ^ 2 * μ.real univ := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            refine (Finset.sum_le_sum fun j hj => hterm i hi_le j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ (min_le_left _ _)))
                (fun _ _ _ => mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg))
        _ = ((m : ℝ) + 1) ^ 2 * (B ^ 2 * (2 * π * N * (2 * (P.hi - P.lo)))) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hμ_real]; push_cast; ring
        _ = (C * √N * B) ^ 2 := by
            dsimp only [C]
            have h1 : 0 ≤ 2 * π * (2 * (P.hi - P.lo)) := by have := sub_pos.2 hP.lo_lt_hi; positivity
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt h1, Real.sq_sqrt hN.le]; ring
    exact HmCylJ_of_contDiff hP_pos hP.lo_pos hP.lo_lt_hi m m hfe_res.1 hfe_per (by positivity) hsq_bound
  refine HmCylJ_congr_ae ?_ hfe_hm
  rw [cylμ_eq_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet P.lo P.hi))] with q hq
  exact hfe_eq q ⟨trivial, hq.2⟩

/-- 1D `L²` horizontal dilation Lipschitz bound on a bounded interval `Icc a b` for any smooth
`2πM`-periodic function `w` (`r ∈ [1/2, 2]`, `|a|, |b| ≤ R`):
`∫ x in Icc a b, (w (x / r, y) - w (x, y))² ≤ (32 R² (⌈(b - a)/(π M)⌉ + 1)) |r - 1|² ∫_0^{2πM} (∂_x w)²`. -/
lemma integral_sq_dilateX_sub_smooth {M a b R r : ℝ} (hM : 0 < M) (hab : a ≤ b)
    (haR : |a| ≤ R) (hbR : |b| ≤ R) (_hR : 0 ≤ R) (hr_lo : 1 / 2 ≤ r) (hr_hi : r ≤ 2)
    {w : ℝ × ℝ → ℝ} (hw_cd : ContDiff ℝ (1 : ℕ) w) (hw_per : PerX M w) (y : ℝ) :
    ∫ x in Icc a b, (w (x / r, y) - w (x, y)) ^ 2 ≤
      32 * R ^ 2 * ((Nat.ceil (2 * (b - a) / (2 * π * M)) : ℝ) + 1) * (r - 1) ^ 2 *
        ∫ u in Ioc 0 (2 * π * M), deriv (fun s => w (s, y)) u ^ 2 := by
  have hP_pos : 0 < 2 * π * M := by positivity
  have hr_pos : 0 < r := by linarith
  let K : ℕ := Nat.ceil (2 * (b - a) / (2 * π * M)) + 1
  have hK_ge : 2 * (b - a) ≤ (K : ℝ) * (2 * π * M) := by
    have h1 : 2 * (b - a) / (2 * π * M) ≤ (Nat.ceil (2 * (b - a) / (2 * π * M)) : ℝ) := Nat.le_ceil _
    have h2 := (div_le_iff₀ hP_pos).1 h1
    dsimp only [K]; push_cast; nlinarith
  have hw_deriv : ∀ u : ℝ, HasDerivAt (fun s => w (s, y)) (deriv (fun s => w (s, y)) u) u := fun u =>
    ((hw_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) u).hasDerivAt
  have hdw_cont : Continuous (fun u => deriv (fun s => w (s, y)) u) :=
    (hw_cd.comp (contDiff_id.prodMk contDiff_const)).continuous_deriv (by simp)
  have hdw_per : Function.Periodic (fun u => deriv (fun s => w (s, y)) u ^ 2) (2 * π * M) := fun u => by
    have hd : deriv (fun s => w (s, y)) (u + 2 * π * M) = deriv (fun s => w (s, y)) u := by
      have h1 : deriv (fun s => w (s + 2 * π * M, y)) u = deriv (fun s => w (s, y)) (u + 2 * π * M) :=
        deriv_comp_add_const (fun s => w (s, y)) (2 * π * M) u
      have h2 : (fun s => w (s + 2 * π * M, y)) = fun s => w (s, y) := funext fun s => hw_per (s, y)
      rw [h2] at h1; exact h1.symm
    dsimp only; rw [hd]
  -- Pointwise FTC + Cauchy-Schwarz on `t ∈ uIcc 1 r`:
  have hpt : ∀ x ∈ Icc a b, (w (x / r, y) - w (x, y)) ^ 2 ≤
      |r - 1| * ∫ t in min 1 r..max 1 r, (16 * R ^ 2) * deriv (fun s => w (s, y)) (x / t) ^ 2 := by
    intro x hx
    have hxR : |x| ≤ R := abs_le.2 ⟨by linarith [(abs_le.1 haR).1, hx.1], by linarith [(abs_le.1 hbR).2, hx.2]⟩
    have hftc : w (x / r, y) - w (x, y) =
        ∫ t in (1 : ℝ)..r, (-x / t ^ 2) * deriv (fun s => w (s, y)) (x / t) := by
      have hderiv_t : ∀ t ∈ uIcc (1 : ℝ) r,
          HasDerivAt (fun s => w (x / s, y)) ((-x / t ^ 2) * deriv (fun s => w (s, y)) (x / t)) t := by
        intro t ht
        have ht_ge : 1 / 2 ≤ t := by
          rw [Set.mem_uIcc] at ht; rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
        have ht_ne : t ≠ 0 := by linarith
        have hdiv : HasDerivAt (fun s => x / s) (-x / t ^ 2) t := by
          have h1 := (hasDerivAt_const t x).div (hasDerivAt_id t) ht_ne
          rw [id_eq, zero_mul, zero_sub, mul_one] at h1
          exact h1
        have hcomp := (hw_deriv (x / t)).comp t hdiv
        rw [mul_comm] at hcomp
        exact hcomp
      have hcont_t : ContinuousOn (fun t => (-x / t ^ 2) * deriv (fun s => w (s, y)) (x / t)) (uIcc 1 r) := by
        refine ContinuousOn.mul ?_ ?_
        · refine continuousOn_const.div (continuousOn_pow 2) fun t ht => ?_
          have ht_pos : 0 < t := by rw [Set.mem_uIcc] at ht; rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
          exact ne_of_gt (pow_pos ht_pos 2)
        · refine hdw_cont.comp_continuousOn (continuousOn_const.div continuousOn_id fun t ht => ?_)
          rw [Set.mem_uIcc] at ht; rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_t hcont_t.intervalIntegrable
      simpa [div_one] using h.symm
    rw [hftc]
    have hmin_le : min 1 r ≤ max 1 r := min_le_max
    have hlen : max 1 r - min 1 r = |r - 1| := by
      rcases le_total 1 r with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (by linarith)]
      · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (by linarith)]; ring
    have hsq_abs : (∫ t in (1 : ℝ)..r, (-x / t ^ 2) * deriv (fun s => w (s, y)) (x / t)) ^ 2 ≤
        (∫ t in min 1 r..max 1 r, |(-x / t ^ 2) * deriv (fun s => w (s, y)) (x / t)|) ^ 2 := by
      have habs : |∫ t in (1 : ℝ)..r, (-x / t ^ 2) * deriv (fun s => w (s, y)) (x / t)| ≤
          ∫ t in min 1 r..max 1 r, |(-x / t ^ 2) * deriv (fun s => w (s, y)) (x / t)| := by
        rcases le_total 1 r with h | h
        · rw [min_eq_left h, max_eq_right h]
          exact intervalIntegral.abs_integral_le_integral_abs h
        · rw [min_eq_right h, max_eq_left h, intervalIntegral.integral_symm, abs_neg]
          exact intervalIntegral.abs_integral_le_integral_abs h
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    -- Cauchy-Schwarz on `Ioc (min 1 r) (max 1 r)`:
    let g : ℝ → ℝ := fun t => |(-x / t ^ 2) * deriv (fun s => w (s, y)) (x / t)|
    have hg_cont : ContinuousOn g (Icc (min 1 r) (max 1 r)) := by
      refine (ContinuousOn.mul ?_ ?_).abs
      · refine continuousOn_const.div (continuousOn_pow 2) fun t ht => ?_
        have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_trans (le_min (by norm_num) hr_lo) ht.1)
        exact ne_of_gt (pow_pos ht_pos 2)
      · refine hdw_cont.comp_continuousOn (continuousOn_const.div continuousOn_id fun t ht => ?_)
        have : 1 / 2 ≤ t := le_trans (le_min (by norm_num) hr_lo) ht.1; linarith
    have hg_int : IntervalIntegrable g volume (min 1 r) (max 1 r) :=
      (hg_cont.mono (by rw [Set.uIcc_of_le hmin_le])).intervalIntegrable
    have hg2_int : IntervalIntegrable (fun t => g t ^ 2) volume (min 1 r) (max 1 r) :=
      ((hg_cont.pow 2).mono (by rw [Set.uIcc_of_le hmin_le])).intervalIntegrable
    -- `(∫ g)² ≤ (max 1 r - min 1 r) * ∫ g²`:
    have hcs : (∫ t in min 1 r..max 1 r, g t) ^ 2 ≤ (max 1 r - min 1 r) * ∫ t in min 1 r..max 1 r, g t ^ 2 := by
      rcases eq_or_lt_of_le hmin_le with heq | hlt
      · rw [heq]; simp
      · have hL_pos : 0 < max 1 r - min 1 r := sub_pos.2 hlt
        set A : ℝ := (∫ t in min 1 r..max 1 r, g t) / (max 1 r - min 1 r)
        have hnn : 0 ≤ ∫ t in min 1 r..max 1 r, (g t - A) ^ 2 :=
          intervalIntegral.integral_nonneg hmin_le fun _ _ => sq_nonneg _
        have hexp : (fun t => (g t - A) ^ 2) = fun t => g t ^ 2 - 2 * A * g t + A ^ 2 := funext fun _ => by ring
        rw [hexp, intervalIntegral.integral_add (hg2_int.sub (hg_int.const_mul (2 * A))) intervalIntegrable_const,
          intervalIntegral.integral_sub hg2_int (hg_int.const_mul (2 * A)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnn
        have hA_eq : A * (max 1 r - min 1 r) = ∫ t in min 1 r..max 1 r, g t := div_mul_cancel₀ _ hL_pos.ne'
        nlinarith [mul_nonneg hL_pos.le hnn]
    have hg2_le : ∀ t ∈ Icc (min 1 r) (max 1 r), g t ^ 2 ≤ 16 * R ^ 2 * deriv (fun s => w (s, y)) (x / t) ^ 2 := by
      intro t ht
      have ht_ge : 1 / 2 ≤ t := le_trans (le_min (by norm_num) hr_lo) ht.1
      dsimp only [g]; rw [sq_abs, mul_pow, div_pow, neg_sq]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h1 : x ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hxR 2
      have h2 : (1 / 16 : ℝ) ≤ (t ^ 2) ^ 2 := by
        have ht2 : (1 / 4 : ℝ) ≤ t ^ 2 := by nlinarith
        nlinarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hint_mono : ∫ t in min 1 r..max 1 r, g t ^ 2 ≤
        ∫ t in min 1 r..max 1 r, (16 * R ^ 2) * deriv (fun s => w (s, y)) (x / t) ^ 2 := by
      refine intervalIntegral.integral_mono_on hmin_le hg2_int ?_ hg2_le
      refine ((continuousOn_const.mul ((hdw_cont.comp_continuousOn
        (continuousOn_const.div continuousOn_id fun t ht => by
          rw [Set.uIcc_of_le hmin_le] at ht
          have : 1 / 2 ≤ t := le_trans (le_min (by norm_num) hr_lo) ht.1
          dsimp only [id]; linarith)).pow 2))).intervalIntegrable
    calc (∫ t in (1 : ℝ)..r, (-x / t ^ 2) * deriv (fun s => w (s, y)) (x / t)) ^ 2
        ≤ (∫ t in min 1 r..max 1 r, g t) ^ 2 := hsq_abs
      _ ≤ |r - 1| * ∫ t in min 1 r..max 1 r, g t ^ 2 := by rw [← hlen]; exact hcs
      _ ≤ |r - 1| * ∫ t in min 1 r..max 1 r, (16 * R ^ 2) * deriv (fun s => w (s, y)) (x / t) ^ 2 :=
          mul_le_mul_of_nonneg_left hint_mono (abs_nonneg _)
  -- Integrate `hpt` over `x ∈ Icc a b` and swap with `t ∈ Ioc (min 1 r) (max 1 r)` via Fubini!
  let F : ℝ × ℝ → ℝ := fun p => 16 * R ^ 2 * deriv (fun s => w (s, y)) (p.1 / p.2) ^ 2
  have hF_cont : ContinuousOn F (Icc a b ×ˢ Icc (min 1 r) (max 1 r)) := by
    refine continuousOn_const.mul ((hdw_cont.comp_continuousOn ?_).pow 2)
    refine continuousOn_fst.div continuousOn_snd fun p hp => ?_
    have : 1 / 2 ≤ p.2 := le_trans (le_min (by norm_num) hr_lo) hp.2.1; linarith
  have hF_int : Integrable F ((volume.restrict (Icc a b)).prod (volume.restrict (Ioc (min 1 r) (max 1 r)))) := by
    obtain ⟨MF, hMF⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF_cont
    have : IsFiniteMeasure ((volume.restrict (Icc a b)).prod (volume.restrict (Ioc (min 1 r) (max 1 r)))) := by
      have : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
      have : IsFiniteMeasure (volume.restrict (Ioc (min 1 r) (max 1 r))) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      infer_instance
    refine (integrable_const (max MF 0)).mono' ?_ ?_
    · exact (hF_cont.mono (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)).aestronglyMeasurable
        (measurableSet_Icc.prod measurableSet_Ioc) |>.mono_measure (by rw [Measure.prod_restrict])
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioc)] with p hp
      exact (hMF p ⟨hp.1, Ioc_subset_Icc_self hp.2⟩).trans (le_max_left _ _)
  have hmin_le : min 1 r ≤ max 1 r := min_le_max
  have hlen : max 1 r - min 1 r = |r - 1| := by
    rcases le_total 1 r with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (by linarith)]
    · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (by linarith)]; ring
  have hlhs_int : IntegrableOn (fun x => (w (x / r, y) - w (x, y)) ^ 2) (Icc a b) volume :=
    ((((hw_cd.continuous.comp ((continuous_id.div_const r).prodMk continuous_const)).sub
      (hw_cd.continuous.comp (continuous_id.prodMk continuous_const))).pow 2).continuousOn.integrableOn_Icc)
  have hrhs_int : IntegrableOn (fun x => |r - 1| * ∫ t in min 1 r..max 1 r, F (x, t)) (Icc a b) volume := by
    have h1 := hF_int.integral_prod_left.const_mul |r - 1|
    refine h1.congr (Eventually.of_forall fun x => ?_)
    dsimp only; rw [intervalIntegral.integral_of_le hmin_le]
  have hstep1 : ∫ x in Icc a b, (w (x / r, y) - w (x, y)) ^ 2 ≤
      |r - 1| * ∫ t in Ioc (min 1 r) (max 1 r), ∫ x in Icc a b, F (x, t) := by
    calc ∫ x in Icc a b, (w (x / r, y) - w (x, y)) ^ 2
        ≤ ∫ x in Icc a b, |r - 1| * ∫ t in min 1 r..max 1 r, F (x, t) :=
          setIntegral_mono_on hlhs_int hrhs_int measurableSet_Icc hpt
      _ = |r - 1| * ∫ x in Icc a b, ∫ t in Ioc (min 1 r) (max 1 r), F (x, t) := by
          rw [integral_const_mul]; congr 1
          refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
          rw [intervalIntegral.integral_of_le hmin_le]
      _ = |r - 1| * ∫ t in Ioc (min 1 r) (max 1 r), ∫ x in Icc a b, F (x, t) := by
          rw [MeasureTheory.integral_integral_swap hF_int]
  -- For each `t ∈ Ioc (min 1 r) (max 1 r)` (`1/2 ≤ t ≤ 2`), substitute `u = x / t` and bound by `K` periods!
  have hinner : ∀ t ∈ Ioc (min 1 r) (max 1 r),
      ∫ x in Icc a b, F (x, t) ≤
        32 * R ^ 2 * (K : ℝ) * ∫ u in Ioc 0 (2 * π * M), deriv (fun s => w (s, y)) u ^ 2 := by
    intro t ht
    have ht_lo : 1 / 2 ≤ t := le_trans (le_min (by norm_num) hr_lo) ht.1.le
    have ht_hi : t ≤ 2 := ht.2.trans (max_le (by norm_num) hr_hi)
    have ht_pos : 0 < t := by linarith
    -- `∫ x in Icc a b, g (x / t) = t * ∫ u in Icc (a / t) (b / t), g u`
    have hsub : ∫ x in Icc a b, deriv (fun s => w (s, y)) (x / t) ^ 2 =
        t * ∫ u in Icc (a / t) (b / t), deriv (fun s => w (s, y)) u ^ 2 := by
      have h1 := Measure.integral_comp_mul_left (g := fun u => Set.indicator (Icc (a / t) (b / t))
          (fun u => deriv (fun s => w (s, y)) u ^ 2) u) t⁻¹
      simp only [inv_inv, abs_of_pos ht_pos, smul_eq_mul] at h1
      have hpre : (fun x => (Icc (a / t) (b / t)).indicator (fun u => deriv (fun s => w (s, y)) u ^ 2) (t⁻¹ * x)) =
          (Icc a b).indicator (fun x => deriv (fun s => w (s, y)) (x / t) ^ 2) := by
        ext x
        rw [show t⁻¹ * x = x / t by rw [div_eq_inv_mul]]
        by_cases hx : x ∈ Icc a b
        · have hx' : x / t ∈ Icc (a / t) (b / t) := ⟨div_le_div_of_nonneg_right hx.1 ht_pos.le,
            div_le_div_of_nonneg_right hx.2 ht_pos.le⟩
          simp [hx, hx']
        · have hx' : x / t ∉ Icc (a / t) (b / t) := fun h => hx ⟨(div_le_div_iff_of_pos_right ht_pos).1 h.1,
            (div_le_div_iff_of_pos_right ht_pos).1 h.2⟩
          simp [hx, hx']
      rw [hpre, integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc] at h1
      exact h1
    -- `b / t - a / t = (b - a) / t ≤ 2 * (b - a) ≤ K * (2πM)`, so `Icc (a/t) (b/t) ⊆ Ioc (a/t - 1)...`
    -- Even cleaner: `Ioc (a/t) (a/t + K * 2πM)` has measure equal to `K` periods!
    have hIcc_eq_Ioc : ∫ u in Icc (a / t) (b / t), deriv (fun s => w (s, y)) u ^ 2 =
        ∫ u in Ioc (a / t) (b / t), deriv (fun s => w (s, y)) u ^ 2 :=
      integral_Icc_eq_integral_Ioc
    have hsub_len : b / t ≤ a / t + (K : ℝ) * (2 * π * M) := by
      have h1 : (b - a) / t ≤ 2 * (b - a) := by
        rw [div_le_iff₀ ht_pos]; nlinarith
      linarith [show b / t - a / t = (b - a) / t by ring]
    have hK_int : ∫ u in Ioc (a / t) (a / t + (K : ℝ) * (2 * π * M)), deriv (fun s => w (s, y)) u ^ 2 =
        (K : ℝ) * ∫ u in Ioc 0 (2 * π * M), deriv (fun s => w (s, y)) u ^ 2 := by
      have h1 : ∀ n : ℕ, ∫ u in Ioc (a / t) (a / t + (n : ℝ) * (2 * π * M)), deriv (fun s => w (s, y)) u ^ 2 =
          (n : ℝ) * ∫ u in Ioc 0 (2 * π * M), deriv (fun s => w (s, y)) u ^ 2 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hle1 : a / t ≤ a / t + (n : ℝ) * (2 * π * M) := le_add_of_nonneg_right (by positivity)
          have hle2 : a / t + (n : ℝ) * (2 * π * M) ≤ a / t + ((n + 1 : ℕ) : ℝ) * (2 * π * M) := by
            push_cast; linarith
          have hdw2_cont : Continuous (fun u => deriv (fun s => w (s, y)) u ^ 2) := hdw_cont.pow 2
          rw [← intervalIntegral.integral_of_le (hle1.trans hle2),
            ← intervalIntegral.integral_add_adjacent_intervals
              (hdw2_cont.intervalIntegrable _ _) (hdw2_cont.intervalIntegrable _ _),
            intervalIntegral.integral_of_le hle1, intervalIntegral.integral_of_le hle2, ih]
          have hper1 : ∫ u in Ioc (a / t + (n : ℝ) * (2 * π * M)) (a / t + ((n + 1 : ℕ) : ℝ) * (2 * π * M)),
              deriv (fun s => w (s, y)) u ^ 2 =
              ∫ u in Ioc 0 (2 * π * M), deriv (fun s => w (s, y)) u ^ 2 := by
            rw [← intervalIntegral.integral_of_le hle2, ← intervalIntegral.integral_of_le hP_pos.le,
              show a / t + ((n + 1 : ℕ) : ℝ) * (2 * π * M) = (a / t + (n : ℝ) * (2 * π * M)) + 2 * π * M by push_cast; ring]
            simpa using hdw_per.intervalIntegral_add_eq (a / t + (n : ℝ) * (2 * π * M)) 0
          rw [hper1]; push_cast; ring
      exact h1 K
    have hmono : ∫ u in Ioc (a / t) (b / t), deriv (fun s => w (s, y)) u ^ 2 ≤
        ∫ u in Ioc (a / t) (a / t + (K : ℝ) * (2 * π * M)), deriv (fun s => w (s, y)) u ^ 2 :=
      setIntegral_mono_set ((hdw_cont.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall (Ioc_subset_Ioc_right hsub_len))
    calc ∫ x in Icc a b, F (x, t)
        = 16 * R ^ 2 * ∫ x in Icc a b, deriv (fun s => w (s, y)) (x / t) ^ 2 := by
          dsimp only [F]; rw [integral_const_mul]
      _ = 16 * R ^ 2 * (t * ∫ u in Ioc (a / t) (b / t), deriv (fun s => w (s, y)) u ^ 2) := by
          rw [hsub, hIcc_eq_Ioc]
      _ ≤ 16 * R ^ 2 * (2 * ((K : ℝ) * ∫ u in Ioc 0 (2 * π * M), deriv (fun s => w (s, y)) u ^ 2)) := by
          have hint_nn : 0 ≤ ∫ u in Ioc (a / t) (b / t), deriv (fun s => w (s, y)) u ^ 2 :=
            setIntegral_nonneg measurableSet_Ioc fun _ _ => sq_nonneg _
          have h2 : t * ∫ u in Ioc (a / t) (b / t), deriv (fun s => w (s, y)) u ^ 2 ≤
              2 * ((K : ℝ) * ∫ u in Ioc 0 (2 * π * M), deriv (fun s => w (s, y)) u ^ 2) :=
            mul_le_mul ht_hi (hmono.trans_eq hK_int) hint_nn zero_le_two
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 32 * R ^ 2 * (K : ℝ) * ∫ u in Ioc 0 (2 * π * M), deriv (fun s => w (s, y)) u ^ 2 := by ring
  -- Combine `hstep1` + `hinner`:
  have hint_t : IntegrableOn (fun t => ∫ x in Icc a b, F (x, t)) (Ioc (min 1 r) (max 1 r)) volume :=
    hF_int.integral_prod_right
  calc ∫ x in Icc a b, (w (x / r, y) - w (x, y)) ^ 2
      ≤ |r - 1| * ∫ t in Ioc (min 1 r) (max 1 r), ∫ x in Icc a b, F (x, t) := hstep1
    _ ≤ |r - 1| * ∫ _t in Ioc (min 1 r) (max 1 r),
          (32 * R ^ 2 * (K : ℝ) * ∫ u in Ioc 0 (2 * π * M), deriv (fun s => w (s, y)) u ^ 2) :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_on hint_t integrableOn_const measurableSet_Ioc hinner) (abs_nonneg _)
    _ = |r - 1| * ((max 1 r - min 1 r) * (32 * R ^ 2 * (K : ℝ) *
          ∫ u in Ioc 0 (2 * π * M), deriv (fun s => w (s, y)) u ^ 2)) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.2 hmin_le), smul_eq_mul]
    _ = 32 * R ^ 2 * ((Nat.ceil (2 * (b - a) / (2 * π * M)) : ℝ) + 1) * (r - 1) ^ 2 *
          ∫ u in Ioc 0 (2 * π * M), deriv (fun s => w (s, y)) u ^ 2 := by
        rw [hlen]; dsimp only [K]; push_cast; rw [← sq_abs (r - 1)]; ring

/-- `P`-periodization of a function `f` supported in `x ∈ Icc a b ⊂ Ioo 0 P`:
`perMod P f (x, y) := f (x - ⌊x / P⌋ * P, y)`. Smooth and `P`-periodic, agreeing with `f` on `Ioo 0 P`. -/
def perMod (P : ℝ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  f (q.1 - (⌊q.1 / P⌋ : ℝ) * P, q.2)

lemma perMod_eq_of_mem {P : ℝ} (hP : 0 < P) (f : ℝ × ℝ → ℝ) {q : ℝ × ℝ}
    (hq0 : 0 ≤ q.1) (hqP : q.1 < P) : perMod P f q = f q := by
  have hfl : ⌊q.1 / P⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨div_nonneg hq0 hP.le, (div_lt_one hP).2 hqP⟩
  simp [perMod, hfl]

lemma perMod_periodic {P : ℝ} (hP : 0 < P) (f : ℝ × ℝ → ℝ) (x y : ℝ) :
    perMod P f (x + P, y) = perMod P f (x, y) := by
  have hdiv : (x + P) / P = x / P + 1 := by field_simp [hP.ne']
  have hfl : ⌊(x + P) / P⌋ = ⌊x / P⌋ + 1 := by rw [hdiv, Int.floor_add_one]
  dsimp only [perMod]
  rw [hfl]; push_cast; congr 1; ext <;> [ring; rfl]

lemma perMod_contDiff {P a b : ℝ} (hP : 0 < P) (ha0 : 0 < a) (_hab : a < b) (hbP : b < P)
    {k : WithTop ℕ∞} {f : ℝ × ℝ → ℝ} (hf_cd : ContDiff ℝ k f)
    (hf_supp : ∀ q : ℝ × ℝ, q.1 ∉ Icc a b → f q = 0) :
    ContDiff ℝ k (perMod P f) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  let n : ℤ := ⌊q.1 / P⌋
  let x₀ : ℝ := q.1 - (n : ℝ) * P
  have hx0_lo : 0 ≤ x₀ := by
    have := (le_div_iff₀ hP).1 (Int.floor_le (q.1 / P)); dsimp only [x₀, n]; linarith
  have hx0_hi : x₀ < P := by
    have := (div_lt_iff₀ hP).1 (Int.lt_floor_add_one (q.1 / P)); dsimp only [x₀, n]; linarith
  by_cases hmid : a / 2 < x₀ ∧ x₀ < (b + P) / 2
  · -- Inside open `(0, P)` shifted by `n * P`, `⌊t / P⌋ = n` locally!
    have hnhd : ∀ᶠ p : ℝ × ℝ in 𝓝 q, perMod P f p = f (p.1 - (n : ℝ) * P, p.2) := by
      have hopen : IsOpen {p : ℝ × ℝ | (n : ℝ) * P < p.1 ∧ p.1 < ((n : ℝ) + 1) * P} :=
        (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
      have hmem : q ∈ {p : ℝ × ℝ | (n : ℝ) * P < p.1 ∧ p.1 < ((n : ℝ) + 1) * P} :=
        ⟨by dsimp only [x₀] at hmid; linarith, by dsimp only [x₀] at hx0_hi; linarith⟩
      filter_upwards [hopen.mem_nhds hmem] with p hp
      have hfl : ⌊p.1 / P⌋ = n := Int.floor_eq_iff.2 ⟨(le_div_iff₀ hP).2 hp.1.le, (div_lt_iff₀ hP).2 hp.2⟩
      simp [perMod, hfl]
    exact ((hf_cd.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)).contDiffAt).congr_of_eventuallyEq hnhd
  · -- Near a period boundary (`x₀ ≤ a / 2` or `x₀ ≥ (b + P) / 2`), `perMod P f = 0` on a neighborhood!
    have hnhd0 : ∀ᶠ p : ℝ × ℝ in 𝓝 q, perMod P f p = 0 := by
      let δ : ℝ := min (a / 4) ((P - b) / 4)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      filter_upwards [Metric.ball_mem_nhds q hδ] with p hp
      have hdist : |p.1 - q.1| < δ := by
        rw [Metric.mem_ball, Prod.dist_eq] at hp
        rw [← Real.dist_eq]; exact lt_of_le_of_lt (le_max_left _ _) hp
      have hnot : p.1 - (⌊p.1 / P⌋ : ℝ) * P ∉ Icc a b := by
        intro hmem
        have hm := ⌊p.1 / P⌋
        -- Check `p.1 - q.1 = (m - n) * P + (x_p - x₀)`!
        let xp : ℝ := p.1 - (⌊p.1 / P⌋ : ℝ) * P
        have hdiff : p.1 - q.1 = ((⌊p.1 / P⌋ - n : ℤ) : ℝ) * P + (xp - x₀) := by
          push_cast; dsimp only [xp, x₀]; ring
        have hxp_a : a ≤ xp := hmem.1
        have hxp_b : xp ≤ b := hmem.2
        have hd_lt1 : δ ≤ a / 4 := min_le_left _ _
        have hd_lt2 : δ ≤ (P - b) / 4 := min_le_right _ _
        have hcases : x₀ ≤ a / 2 ∨ (b + P) / 2 ≤ x₀ := by
          by_contra h; push Not at h; exact hmid ⟨h.1, h.2⟩
        rcases le_or_gt (⌊p.1 / P⌋ - n) (-1) with hneg | hgt
        · have : ((⌊p.1 / P⌋ - n : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hneg
          have h1 : p.1 - q.1 ≤ -P + (b - 0) := by nlinarith
          have h2 : -δ < p.1 - q.1 := (abs_lt.1 hdist).1
          linarith
        · rcases eq_or_lt_of_le (Int.add_one_le_iff.2 hgt) with heq | hpos
          · have h0 : ((⌊p.1 / P⌋ - n : ℤ) : ℝ) = 0 := by exact_mod_cast heq.symm
            rw [h0, zero_mul, zero_add] at hdiff
            rcases hcases with h1 | h2
            · have : p.1 - q.1 < δ := (abs_lt.1 hdist).2; linarith
            · have : -δ < p.1 - q.1 := (abs_lt.1 hdist).1; linarith
          · have : (1 : ℝ) ≤ ((⌊p.1 / P⌋ - n : ℤ) : ℝ) := by exact_mod_cast (Int.add_one_le_iff.2 hpos)
            have h1 : P + (a - P) ≤ p.1 - q.1 := by nlinarith
            have h2 : p.1 - q.1 < δ := (abs_lt.1 hdist).2
            linarith
      exact hf_supp _ hnot
    exact contDiffAt_const.congr_of_eventuallyEq hnhd0

/-- Product rule for `dxyAux i j (fun q => χ q.1 * g q)` when `χ : ℝ → ℝ` and `g : ℝ × ℝ → ℝ` are smooth. -/
lemma dxyAux_mul_fst (i j : ℕ) {χ : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hg : ContDiff ℝ ∞ g) (q : ℝ × ℝ) :
    TailDxT.dxyAux i j (fun p => χ p.1 * g p) q =
      ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * iteratedDeriv k χ q.1 * TailDxT.dxyAux (i - k) j g q := by
  induction i generalizing q with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
      one_mul, iteratedDeriv_zero, Nat.sub_zero]
    -- `dxyAux 0 j (fun p => χ p.1 * g p) q = χ q.1 * dxyAux 0 j g q`:
    induction j generalizing q with
    | zero => simp [TailDxT.dxyAux_zero_zero]
    | succ j ih =>
      have hcd : ContDiff ℝ (j + 1 : ℕ) (fun p : ℝ × ℝ => χ p.1 * g p) :=
        ((hχ.comp contDiff_fst).mul hg).of_le (by simp)
      rw [TailDxT.dxyAux_succ_right hcd, TailDxT.dxyAux_succ_right (hg.of_le (by simp))]
      have hfn : (fun t => TailDxT.dxyAux 0 j (fun p => χ p.1 * g p) (q.1, t)) =
          fun t => χ q.1 * TailDxT.dxyAux 0 j g (q.1, t) := funext fun t => ih (q.1, t)
      rw [hfn, deriv_const_mul]
      exact ((TailDxT.dxyAux_contDiff (m := j + 1) (by omega) (hg.of_le (by simp))).comp
        (contDiff_const.prodMk contDiff_id) |>.differentiable (by simp) q.2)
  | succ i ih =>
    have hcd : ContDiff ℝ (i + j + 1 : ℕ) (fun p : ℝ × ℝ => χ p.1 * g p) :=
      ((hχ.comp contDiff_fst).mul hg).of_le (by simp)
    rw [TailDxT.dxyAux_succ_left hcd]
    have hfn : (fun t => TailDxT.dxyAux i j (fun p => χ p.1 * g p) (t, q.2)) =
        fun t => ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * iteratedDeriv k χ t *
          TailDxT.dxyAux (i - k) j g (t, q.2) := funext fun t => ih (t, q.2)
    rw [hfn]
    have hdiff_k : ∀ k ∈ Finset.range (i + 1),
        HasDerivAt (fun t => (i.choose k : ℝ) * iteratedDeriv k χ t * TailDxT.dxyAux (i - k) j g (t, q.2))
          ((i.choose k : ℝ) * iteratedDeriv (k + 1) χ q.1 * TailDxT.dxyAux (i - k) j g q +
           (i.choose k : ℝ) * iteratedDeriv k χ q.1 * TailDxT.dxyAux (i - k + 1) j g q) q.1 := by
      intro k _
      have hd1 : HasDerivAt (fun t => iteratedDeriv k χ t) (iteratedDeriv (k + 1) χ q.1) q.1 := by
        have hcd_k : ∀ n : ℕ, ContDiff ℝ ∞ (iteratedDeriv n χ) := fun n => by
          induction n with
          | zero => simpa using hχ
          | succ n ih =>
            rw [iteratedDeriv_succ]
            exact (contDiff_infty_iff_deriv.1 ih).2
        rw [iteratedDeriv_succ]
        exact ((hcd_k k).differentiable (by simp) q.1).hasDerivAt
      have hd2 : HasDerivAt (fun t => TailDxT.dxyAux (i - k) j g (t, q.2))
          (TailDxT.dxyAux (i - k + 1) j g q) q.1 := by
        rw [TailDxT.dxyAux_succ_left (hg.of_le (by simp))]
        exact ((TailDxT.dxyAux_contDiff (m := (i - k) + j + 1) (by omega) (hg.of_le (by simp))).comp
          (contDiff_id.prodMk contDiff_const) |>.differentiable (by simp) q.1).hasDerivAt
      convert (hd1.const_mul (i.choose k : ℝ)).mul hd2 using 1
    rw [(HasDerivAt.fun_sum hdiff_k).deriv, Finset.sum_add_distrib]
    -- Pascal's identity:
    have h1 : (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * iteratedDeriv (k + 1) χ q.1 * TailDxT.dxyAux (i - k) j g q) =
        ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * iteratedDeriv (k + 1) χ q.1 * TailDxT.dxyAux (i + 1 - (k + 1)) j g q := by
      refine Finset.sum_congr rfl fun k _ => by rw [Nat.succ_sub_succ]
    have h2 : (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * iteratedDeriv k χ q.1 * TailDxT.dxyAux (i - k + 1) j g q) =
        ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * iteratedDeriv k χ q.1 * TailDxT.dxyAux (i + 1 - k) j g q := by
      refine Finset.sum_congr rfl fun k hk => by
        have hk_le : k ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        rw [show i - k + 1 = i + 1 - k by omega]
    rw [h1, h2]
    rw [Finset.sum_range_succ' (f := fun k => ((i + 1).choose k : ℝ) * iteratedDeriv k χ q.1 * TailDxT.dxyAux (i + 1 - k) j g q) (i + 1)]
    rw [Finset.sum_range_succ' (f := fun k => (i.choose k : ℝ) * iteratedDeriv k χ q.1 * TailDxT.dxyAux (i + 1 - k) j g q) i]
    rw [Finset.sum_range_succ (f := fun k => (i.choose k : ℝ) * iteratedDeriv (k + 1) χ q.1 * TailDxT.dxyAux (i + 1 - (k + 1)) j g q) i]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, Nat.cast_one]
    rw [Finset.sum_range_succ (f := fun k => ((i + 1).choose (k + 1) : ℝ) * iteratedDeriv (k + 1) χ q.1 *
      TailDxT.dxyAux (i + 1 - (k + 1)) j g q) i]
    simp only [Nat.choose_self, Nat.sub_self, Nat.cast_one]
    have hmid : (∑ k ∈ Finset.range i, (i.choose k : ℝ) * iteratedDeriv (k + 1) χ q.1 * TailDxT.dxyAux (i + 1 - (k + 1)) j g q) +
        (∑ k ∈ Finset.range i, (i.choose (k + 1) : ℝ) * iteratedDeriv (k + 1) χ q.1 * TailDxT.dxyAux (i + 1 - (k + 1)) j g q) =
        ∑ k ∈ Finset.range i, ((i + 1).choose (k + 1) : ℝ) * iteratedDeriv (k + 1) χ q.1 * TailDxT.dxyAux (i + 1 - (k + 1)) j g q := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by
        rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    linarith

/-- Horizontal scaling rule for `dxyAux`: `dxyAux i j (fun p => v (p.1 / r, p.2)) q = r⁻ⁱ * dxyAux i j v (q.1 / r, q.2)`. -/
lemma dxyAux_dilateX (i j : ℕ) {r : ℝ} (_hr : r ≠ 0) {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (q : ℝ × ℝ) :
    TailDxT.dxyAux i j (fun p => v (p.1 / r, p.2)) q = r⁻¹ ^ i * TailDxT.dxyAux i j v (q.1 / r, q.2) := by
  induction i generalizing q with
  | zero =>
    simp only [pow_zero, one_mul]
    induction j generalizing q with
    | zero => simp [TailDxT.dxyAux_zero_zero]
    | succ j ih =>
      have hcd : ContDiff ℝ (j + 1 : ℕ) (fun p : ℝ × ℝ => v (p.1 / r, p.2)) :=
        (hv.comp ((contDiff_fst.div_const r).prodMk contDiff_snd)).of_le (by simp)
      rw [TailDxT.dxyAux_succ_right hcd, TailDxT.dxyAux_succ_right (hv.of_le (by simp))]
      have hfn : (fun t => TailDxT.dxyAux 0 j (fun p => v (p.1 / r, p.2)) (q.1, t)) =
          fun t => TailDxT.dxyAux 0 j v (q.1 / r, t) := funext fun t => ih (q.1, t)
      rw [hfn]
  | succ i ih =>
    have hcd : ContDiff ℝ (i + j + 1 : ℕ) (fun p : ℝ × ℝ => v (p.1 / r, p.2)) :=
      (hv.comp ((contDiff_fst.div_const r).prodMk contDiff_snd)).of_le (by simp)
    rw [TailDxT.dxyAux_succ_left hcd]
    have hfn : (fun t => TailDxT.dxyAux i j (fun p => v (p.1 / r, p.2)) (t, q.2)) =
        fun t => r⁻¹ ^ i * TailDxT.dxyAux i j v (t / r, q.2) := funext fun t => ih (t, q.2)
    rw [hfn]
    have hd : HasDerivAt (fun t => TailDxT.dxyAux i j v (t / r, q.2))
        (TailDxT.dxyAux (i + 1) j v (q.1 / r, q.2) * r⁻¹) q.1 := by
      have h1 : HasDerivAt (fun s => TailDxT.dxyAux i j v (s, q.2))
          (TailDxT.dxyAux (i + 1) j v (q.1 / r, q.2)) (q.1 / r) := by
        rw [TailDxT.dxyAux_succ_left (hv.of_le (by simp))]
        exact ((TailDxT.dxyAux_contDiff (m := i + j + 1) (by omega) (hv.of_le (by simp))).comp
          (contDiff_id.prodMk contDiff_const) |>.differentiable (by simp) (q.1 / r)).hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => t / r) r⁻¹ q.1 := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id q.1).mul_const r⁻¹
      exact h1.comp q.1 h2
    rw [(hd.const_mul (r⁻¹ ^ i)).deriv, pow_succ]; ring

set_option maxHeartbeats 400000 in
/-- Quantitative `H^{m-1}` horizontal dilation Lipschitz bound on a cutoff `χ` compactly supported in
`Icc a b ⊂ Ioo 0 (2πM)` for ANY `PerX M`, `HmLe M P m V B` function (`r ∈ [1/2, 2]`). -/
theorem hmLe_cutoff_dilateX_sub {P : Profile} (hP : P.IsStrip) (m : ℕ) (hm : 1 ≤ m)
    {M a b : ℝ} (hM : 0 < M) (ha0 : 0 < a) (hab : a < b) (hbM : b < 2 * π * M)
    {χ : ℝ → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : ∀ x : ℝ, x ∉ Icc a b → χ x = 0) :
    ∃ C > 0, ∀ {V : ℝ × ℝ → ℝ} {B r : ℝ}, 0 ≤ B → 1 / 2 ≤ r → r ≤ 2 →
      PerX M V → HmLe M P m V B →
      HmLe M P (m - 1) (fun q => χ q.1 * (V (q.1 / r, q.2) - V q)) (C * |r - 1| * B) := by
  have hP_pos : 0 < 2 * π * M := by positivity
  let μ := cylμ (2 * π * M) P.lo P.hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP_pos hP.lo_pos hP.lo_lt_hi
  -- Bound `|iteratedDeriv k χ x| ≤ Mχ` for all `k ≤ m - 1` and `x ∈ Icc a b`:
  have hex_Mχ : ∃ Mχ ≥ (1 : ℝ), ∀ k ≤ m - 1, ∀ x : ℝ, |iteratedDeriv k χ x| ≤ Mχ := by
    have h1 : ∀ k : ℕ, ∃ Ck ≥ (0 : ℝ), ∀ x : ℝ, |iteratedDeriv k χ x| ≤ Ck := fun k => by
      obtain ⟨Ck, hCk⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc a b) (hχ_cd.continuous_iteratedDeriv k (by simp)).abs.continuousOn
      refine ⟨max Ck 0, le_max_right _ _, fun x => ?_⟩
      by_cases hx : x ∈ Icc a b
      · have h1 := hCk x hx
        rw [Real.norm_eq_abs, abs_abs] at h1
        exact h1.trans (le_max_left _ _)
      · have hopen : IsOpen (Icc a b)ᶜ := isClosed_Icc.isOpen_compl
        have heq : iteratedDeriv k χ x = 0 := by
          have h0 : χ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
            filter_upwards [hopen.mem_nhds hx] with y hy; exact hχ_supp y hy
          rw [h0.iteratedDeriv_eq]
          clear h0
          have hzero : ∀ n : ℕ, iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := fun n => by
            induction n with
            | zero => rfl
            | succ n ih => rw [iteratedDeriv_succ, ih]; ext y; simp
          exact congrFun (hzero k) x
        rw [heq, abs_zero]; exact le_max_right _ _
    choose Ck hCk_nn hCk using h1
    refine ⟨1 + ∑ k ∈ Finset.range m, Ck k, by linarith [Finset.sum_nonneg (s := Finset.range m) fun k _ => hCk_nn k], fun k hk x => ?_⟩
    exact (hCk k x).trans ((Finset.single_le_sum (f := Ck) (s := Finset.range m) (fun j _ => hCk_nn j) (Finset.mem_range.2 (by omega))).trans (by linarith))
  obtain ⟨Mχ, hMχ_ge1, hMχ⟩ := hex_Mχ
  let R : ℝ := max |a| |b|
  have hR_nn : 0 ≤ R := le_trans (abs_nonneg _) (le_max_left _ _)
  let K_per : ℕ := Nat.ceil (2 * (b - a) / (2 * π * M)) + 1
  let K_dil : ℝ := 32 * R ^ 2 * (K_per : ℝ)
  have hKdil_nn : 0 ≤ K_dil := by dsimp only [K_dil]; positivity
  let C_pow : ℝ := (m : ℝ) * (2 : ℝ) ^ m
  have hCpow_pos : 0 < C_pow := by dsimp only [C_pow]; positivity
  let C_core : ℝ := √(4 * C_pow ^ 2 * (K_per : ℝ) + 2 * K_dil + 1)
  let C_out : ℝ := ((m : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ m * Mχ) * C_core
  have hCout_pos : 0 < C_out := by dsimp only [C_out, C_core]; positivity
  have hr_pow_sub : ∀ {r : ℝ}, 1 / 2 ≤ r → r ≤ 2 → ∀ i ≤ m - 1, |r⁻¹ ^ i - 1| ≤ C_pow * |r - 1| := by
    intro r hr_lo _ i hi
    have hr_pos : 0 < r := by linarith
    have hrinv_le : r⁻¹ ≤ 2 := by rw [inv_le_comm₀ hr_pos zero_lt_two]; linarith
    have hind : ∀ k : ℕ, |r⁻¹ ^ k - 1| ≤ (k : ℝ) * (2 : ℝ) ^ (k + 1) * |r - 1| := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have hsplit : r⁻¹ ^ (k + 1) - 1 = r⁻¹ * (r⁻¹ ^ k - 1) + (r⁻¹ - 1) := by ring
        have h1 : |r⁻¹ - 1| ≤ 2 * |r - 1| := by
          have : r⁻¹ - 1 = -(r - 1) / r := by field_simp [hr_pos.ne']; ring
          rw [this, abs_div, abs_neg, abs_of_pos hr_pos, div_le_iff₀ hr_pos]; nlinarith [abs_nonneg (r - 1)]
        calc |r⁻¹ ^ (k + 1) - 1|
            ≤ |r⁻¹| * |r⁻¹ ^ k - 1| + |r⁻¹ - 1| := by rw [hsplit, ← abs_mul]; exact abs_add_le _ _
          _ ≤ 2 * ((k : ℝ) * (2 : ℝ) ^ (k + 1) * |r - 1|) + 2 * |r - 1| := by
              rw [abs_of_pos (inv_pos.2 hr_pos)]
              exact add_le_add (mul_le_mul hrinv_le ih (abs_nonneg _) zero_le_two) h1
          _ ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 2) * |r - 1| := by
              have hpow_eq : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
              have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
              rw [hpow_eq]; push_cast; nlinarith [abs_nonneg (r - 1)]
    refine (hind i).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact mul_le_mul (by exact_mod_cast (show i ≤ m by omega)) (pow_le_pow_right₀ one_le_two (by omega))
      (by positivity) (by positivity)
  -- Smooth case:
  have hsmooth : ∀ {v : ℝ × ℝ → ℝ} {B r : ℝ}, 0 ≤ B → 1 / 2 ≤ r → r ≤ 2 →
      ContDiff ℝ ∞ v → PerX M v → HmLe M P m v B →
      HmLe M P (m - 1) (fun q => χ q.1 * (v (q.1 / r, q.2) - v q)) (C_out * |r - 1| * B) := by
    intro v B r hB hr_lo hr_hi hv_cd hv_per hv_hm
    have hr_pos : 0 < r := by linarith
    have hv_cyl := (hmLe_iff_hmCylJ M hP m v B).1 hv_hm
    have hv_L2 : ∀ i j : ℕ, i + j ≤ m → ∫ q, TailDxT.dxyAux i j v q ^ 2 ∂μ ≤ B ^ 2 := fun i j hij => by
      have hweak : ∀ ψ : ℝ × ℝ → ℝ, IsTestCyl (2 * π * M) P.lo P.hi ψ →
          ∫ q, v q * TailDxT.dxyAux i j ψ q ∂μ = (-1 : ℝ) ^ (i + j) * ∫ q, TailDxT.dxyAux i j v q * ψ q ∂μ :=
        fun ψ hψ => ibp_dxyAux_cyl hP_pos hP.lo_pos hP.lo_lt_hi (hv_cd.of_le (by simp)) hv_per hψ
      have hmem : MemLp (TailDxT.dxyAux i j v) 2 μ := by
        let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
        have hcont : Continuous (TailDxT.dxyAux i j v) :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
            (hv_cd.continuous_iteratedFDeriv (by simp))
        obtain ⟨Mv, hMv⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (s := Icc 0 (2 * π * M) ×ˢ Icc (-P.hi) P.hi) hcont.continuousOn
        refine MemLp.of_bound hcont.aestronglyMeasurable (max Mv 0) ?_
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet P.lo P.hi))] with q hq
        have hq' : q ∈ Icc 0 (2 * π * M) ×ˢ Icc (-P.hi) P.hi := by
          refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
          rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hP.lo_pos, hP.lo_lt_hi], by linarith [h'.2, hP.lo_pos, hP.lo_lt_hi]⟩
        exact (hMv q hq').trans (le_max_left _ _)
      have hw := weakL2Cyl_eq_of_weakDeriv hP_pos hP.lo_pos hP.lo_lt_hi hmem hweak
      have hsingle : weakL2Cyl (2 * π * M) P.lo P.hi i j v ^ 2 ≤ hmSqCyl (2 * π * M) P.lo P.hi m m v := by
        unfold hmSqCyl
        exact (Finset.single_le_sum (f := fun j' => weakL2Cyl (2 * π * M) P.lo P.hi i j' v ^ 2)
          (fun _ _ => bot_le) (Finset.mem_range.2 (by omega))).trans
          (Finset.single_le_sum (f := fun i' => ∑ j' ∈ Finset.range (min m (m - i') + 1),
            weakL2Cyl (2 * π * M) P.lo P.hi i' j' v ^ 2) (fun _ _ => bot_le) (Finset.mem_range.2 (by omega)))
      have hle := hsingle.trans hv_cyl.2
      rw [hw, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg B)).1 hle
    let F_raw : ℝ × ℝ → ℝ := fun q => χ q.1 * (v (q.1 / r, q.2) - v q)
    let F_per : ℝ × ℝ → ℝ := perMod (2 * π * M) F_raw
    have hFraw_cd : ContDiff ℝ ∞ F_raw :=
      (hχ_cd.comp contDiff_fst).mul ((hv_cd.comp ((contDiff_fst.div_const r).prodMk contDiff_snd)).sub hv_cd)
    have hFraw_supp : ∀ q : ℝ × ℝ, q.1 ∉ Icc a b → F_raw q = 0 := fun q hq => by
      dsimp only [F_raw]; rw [hχ_supp q.1 hq, zero_mul]
    have hFper_cd : ContDiff ℝ ∞ F_per := perMod_contDiff hP_pos ha0 hab hbM hFraw_cd hFraw_supp
    have hFper_per : ∀ x y : ℝ, F_per (x + 2 * π * M, y) = F_per (x, y) := perMod_periodic hP_pos F_raw
    have hFper_eq_open : ∀ q : ℝ × ℝ, q.1 ∈ Ioo 0 (2 * π * M) →
        ∀ i j : ℕ, TailDxT.dxyAux i j F_per q = TailDxT.dxyAux i j F_raw q := fun q hq i j => by
      have hnhd : ∀ᶠ p : ℝ × ℝ in 𝓝 q, F_per p = F_raw p := by
        have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 2 * π * M} :=
          show IsOpen ({p : ℝ × ℝ | 0 < p.1} ∩ {p : ℝ × ℝ | p.1 < 2 * π * M}) from
            (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
        filter_upwards [hopen.mem_nhds hq] with p hp
        exact perMod_eq_of_mem hP_pos F_raw hp.1.le hp.2
      dsimp only [TailDxT.dxyAux]
      have hfd_eq : iteratedFDeriv ℝ (i + j) F_per q = iteratedFDeriv ℝ (i + j) F_raw q :=
        Filter.EventuallyEq.iteratedFDeriv ℝ hnhd (i + j) |>.eq_of_nhds
      rw [hfd_eq]
    -- Bound `∫ q, dxyAux i j F_per q ^ 2 ∂μ` for each `i + j ≤ m - 1`:
    have hpiece : ∀ i j : ℕ, i + j ≤ m - 1 →
        ∫ q, TailDxT.dxyAux i j F_per q ^ 2 ∂μ ≤ (((m : ℝ) + 1) * ((2 : ℝ) ^ m * Mχ) * C_core * |r - 1| * B) ^ 2 := by
      intro i j hij
      -- Replace `F_per` by `F_raw` a.e. on `μ` (since `Ioo 0 (2πM)` has full measure in `Ioc 0 (2πM)`!):
      have hae_F : ∀ᵐ q ∂μ, TailDxT.dxyAux i j F_per q ^ 2 = TailDxT.dxyAux i j F_raw q ^ 2 := by
        dsimp only [μ]; rw [cylμ_eq_restrict]
        have hne_pt : ∀ᵐ x ∂(volume.restrict (Ioc 0 (2 * π * M))), x ≠ 2 * π * M := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          have : ({2 * π * M} : Set ℝ)ᶜ ∈ ae volume := by
            rw [mem_ae_iff, compl_compl]; exact measure_singleton _
          filter_upwards [this] with x hx _; exact hx
        have h1 : ∀ᵐ q ∂(volume.restrict (Ioc 0 (2 * π * M) ×ˢ cylE P.lo P.hi)), q.1 ∈ Ioo 0 (2 * π * M) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
          have hmem_Ioc := ae_restrict_mem (μ := volume) measurableSet_Ioc (s := Ioc 0 (2 * π * M))
          exact (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)).2 (by
            filter_upwards [hmem_Ioc, hne_pt] with x hx hne
            exact Eventually.of_forall fun _ => ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩)
        filter_upwards [h1] with q hq
        rw [hFper_eq_open q hq i j]
      rw [integral_congr_ae hae_F]
      -- By `dxyAux_mul_fst` + `dxyAux_dilateX` + Cauchy-Schwarz over `k ∈ range (i + 1)`:
      have hpt_le : ∀ q : ℝ × ℝ, TailDxT.dxyAux i j F_raw q ^ 2 ≤
          ((2 : ℝ) ^ i * Mχ) ^ 2 * ∑ k ∈ Finset.range (i + 1),
            if q.1 ∈ Icc a b then (r⁻¹ ^ (i - k) * TailDxT.dxyAux (i - k) j v (q.1 / r, q.2) -
              TailDxT.dxyAux (i - k) j v q) ^ 2 else 0 := by
        intro q
        dsimp only [F_raw]
        have hg_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => v (p.1 / r, p.2) - v p) :=
          (hv_cd.comp ((contDiff_fst.div_const r).prodMk contDiff_snd)).sub hv_cd
        rw [dxyAux_mul_fst i j hχ_cd hg_cd q]
        have hsub_dxy : ∀ k, TailDxT.dxyAux (i - k) j (fun p => v (p.1 / r, p.2) - v p) q =
            r⁻¹ ^ (i - k) * TailDxT.dxyAux (i - k) j v (q.1 / r, q.2) - TailDxT.dxyAux (i - k) j v q := fun k => by
          have hlin : TailDxT.dxyAux (i - k) j (fun p => v (p.1 / r, p.2) - v p) q =
              TailDxT.dxyAux (i - k) j (fun p => v (p.1 / r, p.2)) q - TailDxT.dxyAux (i - k) j v q := by
            dsimp only [TailDxT.dxyAux]
            have hv1_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => v (p.1 / r, p.2)) :=
              hv_cd.comp ((contDiff_fst.div_const r).prodMk contDiff_snd)
            change iteratedFDeriv ℝ (i - k + j) ((fun p => v (p.1 / r, p.2)) - v) q _ = _
            rw [iteratedFDeriv_sub_apply (hv1_cd.of_le (by simp)).contDiffAt
              (hv_cd.of_le (by simp)).contDiffAt, sub_apply]
          rw [hlin, dxyAux_dilateX (i - k) j hr_pos.ne' hv_cd q]
        by_cases hqab : q.1 ∈ Icc a b
        · simp only [hqab, ↓reduceIte]
          have habs : |∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * iteratedDeriv k χ q.1 *
              TailDxT.dxyAux (i - k) j (fun p => v (p.1 / r, p.2) - v p) q| ≤
              ∑ k ∈ Finset.range (i + 1), ((i.choose k : ℝ) * Mχ) *
                |r⁻¹ ^ (i - k) * TailDxT.dxyAux (i - k) j v (q.1 / r, q.2) - TailDxT.dxyAux (i - k) j v q| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
            have hk_le : k ≤ m - 1 := by have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk); omega
            rw [hsub_dxy k, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMχ k hk_le q.1) (Nat.cast_nonneg _)) (abs_nonneg _)
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (i + 1))
            (fun k => (i.choose k : ℝ) * Mχ)
            (fun k => |r⁻¹ ^ (i - k) * TailDxT.dxyAux (i - k) j v (q.1 / r, q.2) - TailDxT.dxyAux (i - k) j v q|)
          have hsum_c : ∑ k ∈ Finset.range (i + 1), ((i.choose k : ℝ) * Mχ) ^ 2 ≤ ((2 : ℝ) ^ i * Mχ) ^ 2 := by
            have hle : ∑ k ∈ Finset.range (i + 1), ((i.choose k : ℝ) * Mχ) ^ 2 ≤
                (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * Mχ) ^ 2 := by
              have h1 : ∀ s : Finset ℕ, (∀ k ∈ s, 0 ≤ (i.choose k : ℝ) * Mχ) →
                  ∑ k ∈ s, ((i.choose k : ℝ) * Mχ) ^ 2 ≤ (∑ k ∈ s, (i.choose k : ℝ) * Mχ) ^ 2 := fun s hs => by
                induction s using Finset.induction_on with
                | empty => simp
                | insert a s ha ih =>
                  rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
                  have ha_nn := hs a (Finset.mem_insert_self a s)
                  have hs_nn : 0 ≤ ∑ k ∈ s, (i.choose k : ℝ) * Mχ :=
                    Finset.sum_nonneg fun k hk => hs k (Finset.mem_insert_of_mem hk)
                  nlinarith [ih fun k hk => hs k (Finset.mem_insert_of_mem hk)]
              exact h1 _ fun k _ => by positivity
            refine hle.trans ?_
            rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
          rw [← sq_abs]
          refine (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans (hcs.trans ?_)
          simp_rw [sq_abs]
          exact mul_le_mul_of_nonneg_right hsum_c (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        · simp only [hqab, ↓reduceIte, Finset.sum_const_zero, mul_zero]
          have h0 : ∀ k ∈ Finset.range (i + 1), iteratedDeriv k χ q.1 = 0 := fun k _ => by
            have hnhd : χ =ᶠ[𝓝 q.1] (fun _ => (0 : ℝ)) := by
              filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hqab] with y hy; exact hχ_supp y hy
            rw [hnhd.iteratedDeriv_eq]
            exact congrFun (iteratedDeriv_const_zero k) q.1
          have hsum0 : ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * iteratedDeriv k χ q.1 *
              TailDxT.dxyAux (i - k) j (fun p => v (p.1 / r, p.2) - v p) q = 0 :=
            Finset.sum_eq_zero fun k hk => by rw [h0 k hk, mul_zero, zero_mul]
          rw [hsum0]; norm_num
      -- Bound each `k`-term integral over `μ` by `C_core² * |r - 1|² * B²` (wait: summing `i + 1` terms adds factor `i + 1`!
      -- Notice `C_out` has `((m : ℝ) + 1)`, so summing `i + 1 ≤ m` terms AND summing over `i, j`: let's check!)
      -- Actually, even better: `(2^i * Mχ)^2` vs `((2^m * Mχ)^2)` gives a factor `2^(2(m-i)) ≥ 4`!
      -- Let's bound each `k`-term `I_k` by `(4 * C_pow^2 * K_per + 2 * K_dil) * (r - 1)^2 * B^2`:
      have hterm_k : ∀ k ∈ Finset.range (i + 1),
          ∫ q, (if q.1 ∈ Icc a b then (r⁻¹ ^ (i - k) * TailDxT.dxyAux (i - k) j v (q.1 / r, q.2) -
              TailDxT.dxyAux (i - k) j v q) ^ 2 else 0) ∂μ ≤
            C_core ^ 2 * (r - 1) ^ 2 * B ^ 2 := by
        intro k hk
        set i' : ℕ := i - k
        let w : ℝ × ℝ → ℝ := TailDxT.dxyAux i' j v
        have hw_cd : ContDiff ℝ ∞ w :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i' + j) => ℝ × ℝ) ℝ
            (fun l => if (l : ℕ) < i' then (1, 0) else (0, 1))).contDiff.comp
            (hv_cd.iteratedFDeriv_right (by simp))
        have hw_per : PerX M w := fun q => TailDxT.dxyAux_perX (N := M) (f := v) hv_per q
        have hdw_eq : ∀ u y, deriv (fun s => w (s, y)) u = TailDxT.dxyAux (i' + 1) j v (u, y) := fun u y =>
          (TailDxT.dxyAux_succ_left (hv_cd.of_le (by simp)) (u, y)).symm
        -- Split `(r⁻¹ ^ i' * w(x/r, y) - w(x, y))² ≤ 2 (r⁻¹^i' - 1)² w(x/r, y)² + 2 (w(x/r, y) - w(x, y))²`
        -- Integrate in `x` then `y` via Fubini on `μ = (volume.restrict (Ioc 0 (2πM))).prod (volume.restrict (cylE P.lo P.hi))`:
        have hF_int : Integrable (fun q : ℝ × ℝ => if q.1 ∈ Icc a b then
            (r⁻¹ ^ i' * w (q.1 / r, q.2) - w q) ^ 2 else 0) μ := by
          have hcont : Continuous (fun q : ℝ × ℝ => (r⁻¹ ^ i' * w (q.1 / r, q.2) - w q) ^ 2) :=
            ((continuous_const.mul (hw_cd.continuous.comp ((continuous_fst.div_const r).prodMk continuous_snd))).sub
              hw_cd.continuous).pow 2
          obtain ⟨Mw, hMw⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
            (s := Icc 0 (2 * π * M) ×ˢ Icc (-P.hi) P.hi) hcont.continuousOn
          have hite : (fun q : ℝ × ℝ => if q.1 ∈ Icc a b then (r⁻¹ ^ i' * w (q.1 / r, q.2) - w q) ^ 2 else 0) =
              (Prod.fst ⁻¹' Icc a b).indicator (fun q => (r⁻¹ ^ i' * w (q.1 / r, q.2) - w q) ^ 2) :=
            funext fun q => by simp [Set.indicator_apply]
          refine (integrable_const (max Mw 0)).mono'
            (by rw [hite]; exact hcont.aestronglyMeasurable.indicator (measurableSet_Icc.preimage measurable_fst)) ?_
          dsimp only [μ]; rw [cylμ_eq_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet P.lo P.hi))] with q hq
          split_ifs
          · have hq' : q ∈ Icc 0 (2 * π * M) ×ˢ Icc (-P.hi) P.hi := by
              refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
              rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hP.lo_pos, hP.lo_lt_hi], by linarith [h'.2, hP.lo_pos, hP.lo_lt_hi]⟩
            exact (hMw q hq').trans (le_max_left _ _)
          · rw [norm_zero]; exact le_max_right _ _
        -- Swap to `∫ y in cylE, ∫ x in Icc a b, ...`:
        have hrew : ∫ q, (if q.1 ∈ Icc a b then (r⁻¹ ^ i' * w (q.1 / r, q.2) - w q) ^ 2 else 0) ∂μ =
            ∫ y in cylE P.lo P.hi, ∫ x in Icc a b, (r⁻¹ ^ i' * w (x / r, y) - w (x, y)) ^ 2 := by
          dsimp only [μ, cylμ]
          rw [MeasureTheory.integral_prod_symm _ hF_int]
          refine setIntegral_congr_fun (cylE_measurableSet P.lo P.hi) fun y _ => ?_
          have hsub : Icc a b ⊆ Ioc 0 (2 * π * M) := fun x hx => ⟨lt_of_lt_of_le ha0 hx.1, hx.2.trans hbM.le⟩
          have hite : (fun x : ℝ => if x ∈ Icc a b then (r⁻¹ ^ i' * w (x / r, y) - w (x, y)) ^ 2 else 0) =
              (Icc a b).indicator (fun x => (r⁻¹ ^ i' * w (x / r, y) - w (x, y)) ^ 2) :=
            funext fun x => by simp [Set.indicator_apply]
          rw [hite, setIntegral_indicator measurableSet_Icc, inter_eq_self_of_subset_right hsub]
        rw [hrew]
        -- For each `y`, bound the inner `x`-integral by `4 C_pow² K_per (r-1)² ∫ w² + 2 K_dil (r-1)² ∫ (∂_x w)²`:
        have hinner_y : ∀ y : ℝ, ∫ x in Icc a b, (r⁻¹ ^ i' * w (x / r, y) - w (x, y)) ^ 2 ≤
            ((4 * C_pow ^ 2 * (K_per : ℝ)) * (r - 1) ^ 2 * ∫ u in Ioc 0 (2 * π * M), w (u, y) ^ 2) +
            ((2 * K_dil) * (r - 1) ^ 2 * ∫ u in Ioc 0 (2 * π * M), deriv (fun s => w (s, y)) u ^ 2) := by
          intro y
          have hpt2 : ∀ x ∈ Icc a b, (r⁻¹ ^ i' * w (x / r, y) - w (x, y)) ^ 2 ≤
              2 * (r⁻¹ ^ i' - 1) ^ 2 * w (x / r, y) ^ 2 + 2 * (w (x / r, y) - w (x, y)) ^ 2 := fun x _ => by
            have : r⁻¹ ^ i' * w (x / r, y) - w (x, y) = (r⁻¹ ^ i' - 1) * w (x / r, y) + (w (x / r, y) - w (x, y)) := by ring
            rw [this]; nlinarith [sq_nonneg ((r⁻¹ ^ i' - 1) * w (x / r, y) - (w (x / r, y) - w (x, y)))]
          have hint_a : IntegrableOn (fun x => (r⁻¹ ^ i' * w (x / r, y) - w (x, y)) ^ 2) (Icc a b) volume :=
            ((((continuous_const.mul (hw_cd.continuous.comp ((continuous_id.div_const r).prodMk continuous_const))).sub
              (hw_cd.continuous.comp (continuous_id.prodMk continuous_const))).pow 2).continuousOn.integrableOn_Icc)
          have hint_b1 : IntegrableOn (fun x => 2 * (r⁻¹ ^ i' - 1) ^ 2 * w (x / r, y) ^ 2) (Icc a b) volume :=
            ((continuous_const.mul ((hw_cd.continuous.comp ((continuous_id.div_const r).prodMk continuous_const)).pow 2)).continuousOn.integrableOn_Icc)
          have hint_b2 : IntegrableOn (fun x => 2 * (w (x / r, y) - w (x, y)) ^ 2) (Icc a b) volume :=
            ((continuous_const.mul (((hw_cd.continuous.comp ((continuous_id.div_const r).prodMk continuous_const)).sub
              (hw_cd.continuous.comp (continuous_id.prodMk continuous_const))).pow 2)).continuousOn.integrableOn_Icc)
          have h1 := setIntegral_mono_on hint_a (hint_b1.add hint_b2) measurableSet_Icc hpt2
          dsimp only [Pi.add_apply] at h1
          rw [integral_add hint_b1 hint_b2, integral_const_mul (2 * (r⁻¹ ^ i' - 1) ^ 2), integral_const_mul 2] at h1
          -- Bound `∫ x in Icc a b, w (x / r, y) ^ 2 ≤ 2 * K_per * ∫ u in Ioc 0 (2πM), w (u, y) ^ 2`:
          have hw_shift : ∫ x in Icc a b, w (x / r, y) ^ 2 ≤
              2 * (K_per : ℝ) * ∫ u in Ioc 0 (2 * π * M), w (u, y) ^ 2 := by
            have hsub := Measure.integral_comp_mul_left (g := fun u => Set.indicator (Icc (a / r) (b / r))
                (fun u => w (u, y) ^ 2) u) r⁻¹
            simp only [inv_inv, abs_of_pos hr_pos, smul_eq_mul] at hsub
            have hpre : (fun x => (Icc (a / r) (b / r)).indicator (fun u => w (u, y) ^ 2) (r⁻¹ * x)) =
                (Icc a b).indicator (fun x => w (x / r, y) ^ 2) := by
              ext x
              rw [show r⁻¹ * x = x / r by rw [div_eq_inv_mul]]
              by_cases hx : x ∈ Icc a b
              · have hx' : x / r ∈ Icc (a / r) (b / r) := ⟨div_le_div_of_nonneg_right hx.1 hr_pos.le,
                  div_le_div_of_nonneg_right hx.2 hr_pos.le⟩
                simp [hx, hx']
              · have hx' : x / r ∉ Icc (a / r) (b / r) := fun h => hx ⟨(div_le_div_iff_of_pos_right hr_pos).1 h.1,
                  (div_le_div_iff_of_pos_right hr_pos).1 h.2⟩
                simp [hx, hx']
            rw [hpre, integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc] at hsub
            have hK_ge : 2 * (b - a) ≤ (K_per : ℝ) * (2 * π * M) := by
              have hle := (div_le_iff₀ hP_pos).1 (Nat.le_ceil (2 * (b - a) / (2 * π * M)))
              dsimp only [K_per]; push_cast; nlinarith
            have hsub_len : b / r ≤ a / r + (K_per : ℝ) * (2 * π * M) := by
              have : (b - a) / r ≤ 2 * (b - a) := by rw [div_le_iff₀ hr_pos]; nlinarith
              linarith [show b / r - a / r = (b - a) / r by ring]
            have hw2_per : Function.Periodic (fun u => w (u, y) ^ 2) (2 * π * M) := fun u => by
              dsimp only; rw [hw_per (u, y)]
            have hw2_cont : Continuous (fun u => w (u, y) ^ 2) :=
              (hw_cd.continuous.comp (continuous_id.prodMk continuous_const)).pow 2
            have hK_int : ∀ n : ℕ, ∫ u in Ioc (a / r) (a / r + (n : ℝ) * (2 * π * M)), w (u, y) ^ 2 =
                (n : ℝ) * ∫ u in Ioc 0 (2 * π * M), w (u, y) ^ 2 := fun n => by
              induction n with
              | zero => simp
              | succ n ih =>
                have hle1 : a / r ≤ a / r + (n : ℝ) * (2 * π * M) := le_add_of_nonneg_right (by positivity)
                have hle2 : a / r + (n : ℝ) * (2 * π * M) ≤ a / r + ((n + 1 : ℕ) : ℝ) * (2 * π * M) := by
                  push_cast; linarith
                rw [← intervalIntegral.integral_of_le (hle1.trans hle2),
                  ← intervalIntegral.integral_add_adjacent_intervals
                    (hw2_cont.intervalIntegrable _ _) (hw2_cont.intervalIntegrable _ _),
                  intervalIntegral.integral_of_le hle1, intervalIntegral.integral_of_le hle2, ih]
                have hper1 : ∫ u in Ioc (a / r + (n : ℝ) * (2 * π * M)) (a / r + ((n + 1 : ℕ) : ℝ) * (2 * π * M)),
                    w (u, y) ^ 2 = ∫ u in Ioc 0 (2 * π * M), w (u, y) ^ 2 := by
                  rw [← intervalIntegral.integral_of_le hle2, ← intervalIntegral.integral_of_le hP_pos.le,
                    show a / r + ((n + 1 : ℕ) : ℝ) * (2 * π * M) = (a / r + (n : ℝ) * (2 * π * M)) + 2 * π * M by push_cast; ring]
                  simpa using hw2_per.intervalIntegral_add_eq (a / r + (n : ℝ) * (2 * π * M)) 0
                rw [hper1]; push_cast; ring
            have hmono : ∫ u in Ioc (a / r) (b / r), w (u, y) ^ 2 ≤
                ∫ u in Ioc (a / r) (a / r + (K_per : ℝ) * (2 * π * M)), w (u, y) ^ 2 :=
              setIntegral_mono_set (hw2_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
                (Eventually.of_forall fun _ => sq_nonneg _)
                (Eventually.of_forall (Ioc_subset_Ioc_right hsub_len))
            rw [hsub, integral_Icc_eq_integral_Ioc]
            exact (mul_le_mul hr_hi (hmono.trans_eq (hK_int K_per))
              (setIntegral_nonneg measurableSet_Ioc fun _ _ => sq_nonneg _) zero_le_two).trans_eq (by ring)
          have hdil := integral_sq_dilateX_sub_smooth hM hab.le (le_max_left _ _) (le_max_right _ _)
            hR_nn hr_lo hr_hi (hw_cd.of_le (by simp)) hw_per y
          have hpow_sq : (r⁻¹ ^ i' - 1) ^ 2 ≤ C_pow ^ 2 * (r - 1) ^ 2 := by
            have h := hr_pow_sub hr_lo hr_hi i' (by omega)
            rw [← sq_abs (r⁻¹ ^ i' - 1), ← sq_abs (r - 1), ← mul_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) h 2
          have ht1 : 2 * (r⁻¹ ^ i' - 1) ^ 2 * ∫ x in Icc a b, w (x / r, y) ^ 2 ≤
              (4 * C_pow ^ 2 * (K_per : ℝ)) * (r - 1) ^ 2 * ∫ u in Ioc 0 (2 * π * M), w (u, y) ^ 2 := by
            calc 2 * (r⁻¹ ^ i' - 1) ^ 2 * ∫ x in Icc a b, w (x / r, y) ^ 2
                ≤ 2 * (C_pow ^ 2 * (r - 1) ^ 2) * (2 * (K_per : ℝ) * ∫ u in Ioc 0 (2 * π * M), w (u, y) ^ 2) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hpow_sq zero_le_two) hw_shift
                    (setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _) (by positivity)
              _ = _ := by ring
          have ht2 : 2 * ∫ x in Icc a b, (w (x / r, y) - w (x, y)) ^ 2 ≤
              (2 * K_dil) * (r - 1) ^ 2 * ∫ u in Ioc 0 (2 * π * M), deriv (fun s => w (s, y)) u ^ 2 := by
            calc 2 * ∫ x in Icc a b, (w (x / r, y) - w (x, y)) ^ 2
                ≤ 2 * (K_dil * (r - 1) ^ 2 * ∫ u in Ioc 0 (2 * π * M), deriv (fun s => w (s, y)) u ^ 2) :=
                  mul_le_mul_of_nonneg_left (by dsimp only [K_dil, K_per]; push_cast; exact hdil) zero_le_two
              _ = _ := by ring
          exact h1.trans (add_le_add ht1 ht2)
        -- Integrate `hinner_y` over `y ∈ cylE P.lo P.hi`:
        have hw_sq_int : Integrable (fun q : ℝ × ℝ => w q ^ 2) μ := by
          obtain ⟨Mw, hMw⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
            (s := Icc 0 (2 * π * M) ×ˢ Icc (-P.hi) P.hi) (hw_cd.continuous.pow 2).continuousOn
          refine (integrable_const (max Mw 0)).mono' (hw_cd.continuous.pow 2).aestronglyMeasurable ?_
          dsimp only [μ]; rw [cylμ_eq_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet P.lo P.hi))] with q hq
          have hq' : q ∈ Icc 0 (2 * π * M) ×ˢ Icc (-P.hi) P.hi := by
            refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
            rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hP.lo_pos, hP.lo_lt_hi], by linarith [h'.2, hP.lo_pos, hP.lo_lt_hi]⟩
          exact (hMw q hq').trans (le_max_left _ _)
        have hdw_sq_int : Integrable (fun q : ℝ × ℝ => TailDxT.dxyAux (i' + 1) j v q ^ 2) μ := by
          have hcont : Continuous (fun q : ℝ × ℝ => TailDxT.dxyAux (i' + 1) j v q ^ 2) :=
            ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i' + 1 + j) => ℝ × ℝ) ℝ
              (fun l => if (l : ℕ) < i' + 1 then (1, 0) else (0, 1))).continuous.comp
              (hv_cd.continuous_iteratedFDeriv (by simp))).pow 2
          obtain ⟨Mw, hMw⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
            (s := Icc 0 (2 * π * M) ×ˢ Icc (-P.hi) P.hi) hcont.continuousOn
          refine (integrable_const (max Mw 0)).mono' hcont.aestronglyMeasurable ?_
          dsimp only [μ]; rw [cylμ_eq_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet P.lo P.hi))] with q hq
          have hq' : q ∈ Icc 0 (2 * π * M) ×ˢ Icc (-P.hi) P.hi := by
            refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
            rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hP.lo_pos, hP.lo_lt_hi], by linarith [h'.2, hP.lo_pos, hP.lo_lt_hi]⟩
          exact (hMw q hq').trans (le_max_left _ _)
        have hlhs_y_int : IntegrableOn (fun y => ∫ x in Icc a b, (r⁻¹ ^ i' * w (x / r, y) - w (x, y)) ^ 2)
            (cylE P.lo P.hi) volume := by
          have h1 := hF_int.integral_prod_right
          refine h1.congr (Eventually.of_forall fun y => ?_)
          dsimp only
          have hsub : Icc a b ⊆ Ioc 0 (2 * π * M) := fun x hx => ⟨lt_of_lt_of_le ha0 hx.1, hx.2.trans hbM.le⟩
          have hite : (fun x : ℝ => if x ∈ Icc a b then (r⁻¹ ^ i' * w (x / r, y) - w (x, y)) ^ 2 else 0) =
              (Icc a b).indicator (fun x => (r⁻¹ ^ i' * w (x / r, y) - w (x, y)) ^ 2) :=
            funext fun x => by simp [Set.indicator_apply]
          rw [hite, setIntegral_indicator measurableSet_Icc, inter_eq_self_of_subset_right hsub]
        have hrhs1_y : IntegrableOn (fun y => (4 * C_pow ^ 2 * (K_per : ℝ)) * (r - 1) ^ 2 *
            ∫ u in Ioc 0 (2 * π * M), w (u, y) ^ 2) (cylE P.lo P.hi) volume :=
          hw_sq_int.integral_prod_right.const_mul _
        have hrhs2_y : IntegrableOn (fun y => (2 * K_dil) * (r - 1) ^ 2 *
            ∫ u in Ioc 0 (2 * π * M), deriv (fun s => w (s, y)) u ^ 2) (cylE P.lo P.hi) volume := by
          have h1 := hdw_sq_int.integral_prod_right.const_mul ((2 * K_dil) * (r - 1) ^ 2)
          refine h1.congr (Eventually.of_forall fun y => ?_)
          dsimp only
          congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
          have hu := hdw_eq u y
          rw [hu]
        have hrhs_sum : IntegrableOn (fun y =>
            ((4 * C_pow ^ 2 * (K_per : ℝ)) * (r - 1) ^ 2 * ∫ u in Ioc 0 (2 * π * M), w (u, y) ^ 2) +
            ((2 * K_dil) * (r - 1) ^ 2 * ∫ u in Ioc 0 (2 * π * M), deriv (fun s => w (s, y)) u ^ 2))
            (cylE P.lo P.hi) volume :=
          (hrhs1_y.add hrhs2_y).congr (Eventually.of_forall fun _ => rfl)
        have htot := setIntegral_mono_on hlhs_y_int hrhs_sum (cylE_measurableSet P.lo P.hi)
          (fun y _ => hinner_y y)
        rw [integral_add hrhs1_y hrhs2_y, integral_const_mul, integral_const_mul] at htot
        have hI1 : ∫ y in cylE P.lo P.hi, ∫ u in Ioc 0 (2 * π * M), w (u, y) ^ 2 = ∫ q, w q ^ 2 ∂μ :=
          (MeasureTheory.integral_prod_symm _ hw_sq_int).symm
        have hI2 : ∫ y in cylE P.lo P.hi, ∫ u in Ioc 0 (2 * π * M), deriv (fun s => w (s, y)) u ^ 2 =
            ∫ q, TailDxT.dxyAux (i' + 1) j v q ^ 2 ∂μ := by
          rw [show ∫ q, TailDxT.dxyAux (i' + 1) j v q ^ 2 ∂μ =
              ∫ y in cylE P.lo P.hi, ∫ u in Ioc 0 (2 * π * M), TailDxT.dxyAux (i' + 1) j v (u, y) ^ 2 from
            MeasureTheory.integral_prod_symm _ hdw_sq_int]
          refine setIntegral_congr_fun (cylE_measurableSet P.lo P.hi) fun y _ =>
            setIntegral_congr_fun measurableSet_Ioc fun u _ => by rw [hdw_eq]
        rw [hI1, hI2] at htot
        have hB1 : ∫ q, w q ^ 2 ∂μ ≤ B ^ 2 := hv_L2 i' j (by omega)
        have hB2 : ∫ q, TailDxT.dxyAux (i' + 1) j v q ^ 2 ∂μ ≤ B ^ 2 := hv_L2 (i' + 1) j (by omega)
        have hC_sq : C_core ^ 2 = 4 * C_pow ^ 2 * (K_per : ℝ) + 2 * K_dil + 1 :=
          Real.sq_sqrt (by positivity)
        calc ∫ y in cylE P.lo P.hi, ∫ x in Icc a b, (r⁻¹ ^ i' * w (x / r, y) - w (x, y)) ^ 2
            ≤ (4 * C_pow ^ 2 * (K_per : ℝ)) * (r - 1) ^ 2 * B ^ 2 + (2 * K_dil) * (r - 1) ^ 2 * B ^ 2 :=
              htot.trans (add_le_add (mul_le_mul_of_nonneg_left hB1 (by positivity))
                (mul_le_mul_of_nonneg_left hB2 (by positivity)))
          _ ≤ (4 * C_pow ^ 2 * (K_per : ℝ) + 2 * K_dil + 1) * (r - 1) ^ 2 * B ^ 2 := by nlinarith [sq_nonneg ((r - 1) * B)]
          _ = C_core ^ 2 * (r - 1) ^ 2 * B ^ 2 := by rw [hC_sq]
      -- Sum over `k ∈ range (i + 1)` using `(i + 1) * 2^(2i) ≤ 2^(2m)`!
      have hint_raw : Integrable (fun q => TailDxT.dxyAux i j F_raw q ^ 2) μ := by
        have hcont : Continuous (fun q => TailDxT.dxyAux i j F_raw q ^ 2) :=
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ
            (fun l => if (l : ℕ) < i then (1, 0) else (0, 1))).continuous.comp
            (hFraw_cd.continuous_iteratedFDeriv (by simp))).pow 2
        obtain ⟨Mf, hMf⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (s := Icc 0 (2 * π * M) ×ˢ Icc (-P.hi) P.hi) hcont.continuousOn
        refine (integrable_const (max Mf 0)).mono' hcont.aestronglyMeasurable ?_
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet P.lo P.hi))] with q hq
        have hq' : q ∈ Icc 0 (2 * π * M) ×ˢ Icc (-P.hi) P.hi := by
          refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
          rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hP.lo_pos, hP.lo_lt_hi], by linarith [h'.2, hP.lo_pos, hP.lo_lt_hi]⟩
        exact (hMf q hq').trans (le_max_left _ _)
      have hint_each : ∀ k ∈ Finset.range (i + 1), Integrable (fun q : ℝ × ℝ =>
          if q.1 ∈ Icc a b then (r⁻¹ ^ (i - k) * TailDxT.dxyAux (i - k) j v (q.1 / r, q.2) -
            TailDxT.dxyAux (i - k) j v q) ^ 2 else 0) μ := fun k _ => by
        let w := TailDxT.dxyAux (i - k) j v
        have hw_c : Continuous w :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin ((i - k) + j) => ℝ × ℝ) ℝ
            (fun l => if (l : ℕ) < i - k then (1, 0) else (0, 1))).continuous.comp
            (hv_cd.continuous_iteratedFDeriv (by simp))
        have hcont : Continuous (fun q : ℝ × ℝ => (r⁻¹ ^ (i - k) * w (q.1 / r, q.2) - w q) ^ 2) :=
          ((continuous_const.mul (hw_c.comp ((continuous_fst.div_const r).prodMk continuous_snd))).sub hw_c).pow 2
        obtain ⟨Mw, hMw⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (s := Icc 0 (2 * π * M) ×ˢ Icc (-P.hi) P.hi) hcont.continuousOn
        have hite : (fun q : ℝ × ℝ => if q.1 ∈ Icc a b then
            (r⁻¹ ^ (i - k) * TailDxT.dxyAux (i - k) j v (q.1 / r, q.2) - TailDxT.dxyAux (i - k) j v q) ^ 2 else 0) =
            (Prod.fst ⁻¹' Icc a b).indicator (fun q => (r⁻¹ ^ (i - k) * w (q.1 / r, q.2) - w q) ^ 2) :=
          funext fun q => by simp [Set.indicator_apply, w]
        have hmeas_k : AEStronglyMeasurable (fun q : ℝ × ℝ => if q.1 ∈ Icc a b then
            (r⁻¹ ^ (i - k) * TailDxT.dxyAux (i - k) j v (q.1 / r, q.2) - TailDxT.dxyAux (i - k) j v q) ^ 2 else 0) μ := by
          rw [hite]; exact hcont.aestronglyMeasurable.indicator (measurableSet_Icc.preimage measurable_fst)
        refine (integrable_const (max Mw 0)).mono' hmeas_k ?_
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet P.lo P.hi))] with q hq
        split_ifs
        · have hq' : q ∈ Icc 0 (2 * π * M) ×ˢ Icc (-P.hi) P.hi := by
            refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
            rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hP.lo_pos, hP.lo_lt_hi], by linarith [h'.2, hP.lo_pos, hP.lo_lt_hi]⟩
          exact (hMw q hq').trans (le_max_left _ _)
        · rw [norm_zero]; exact le_max_right _ _
      have hint_rhs := (integrable_finset_sum_aux _ hint_each).const_mul (((2 : ℝ) ^ i * Mχ) ^ 2)
      have hsum_bd := integral_mono hint_raw hint_rhs hpt_le
      rw [integral_const_mul, integral_finset_sum_aux _ hint_each] at hsum_bd
      have hsum_k : ∑ k ∈ Finset.range (i + 1), ∫ q, (if q.1 ∈ Icc a b then
            (r⁻¹ ^ (i - k) * TailDxT.dxyAux (i - k) j v (q.1 / r, q.2) -
              TailDxT.dxyAux (i - k) j v q) ^ 2 else 0) ∂μ ≤
          ((i : ℝ) + 1) * (C_core ^ 2 * (r - 1) ^ 2 * B ^ 2) := by
        calc ∑ k ∈ Finset.range (i + 1), _ ≤ ∑ _k ∈ Finset.range (i + 1), (C_core ^ 2 * (r - 1) ^ 2 * B ^ 2) :=
              Finset.sum_le_sum hterm_k
          _ = ((i : ℝ) + 1) * (C_core ^ 2 * (r - 1) ^ 2 * B ^ 2) := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      have hi1_le : (i : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 2 := by
        have h1 : (i : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast (show i + 1 ≤ m + 1 by omega)
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have h2i_le : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ one_le_two (by omega)
      calc ∫ q, TailDxT.dxyAux i j F_raw q ^ 2 ∂μ
          ≤ ((2 : ℝ) ^ i * Mχ) ^ 2 * (((i : ℝ) + 1) * (C_core ^ 2 * (r - 1) ^ 2 * B ^ 2)) :=
            hsum_bd.trans (mul_le_mul_of_nonneg_left hsum_k (sq_nonneg _))
        _ ≤ ((2 : ℝ) ^ m * Mχ) ^ 2 * (((m : ℝ) + 1) ^ 2 * (C_core ^ 2 * (r - 1) ^ 2 * B ^ 2)) := by
            have hnn1 : 0 ≤ ((2 : ℝ) ^ i * Mχ) ^ 2 := sq_nonneg _
            have hnn2 : 0 ≤ C_core ^ 2 * (r - 1) ^ 2 * B ^ 2 := by positivity
            exact mul_le_mul (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h2i_le (by linarith)) 2)
              (mul_le_mul_of_nonneg_right hi1_le hnn2) (mul_nonneg (by positivity) hnn2) (sq_nonneg _)
        _ = (((m : ℝ) + 1) * ((2 : ℝ) ^ m * Mχ) * C_core * |r - 1| * B) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs]; ring
    have hsq_tot : ∑ i ∈ Finset.range (m - 1 + 1), ∑ j ∈ Finset.range (min (m - 1) (m - 1 - i) + 1),
        ∫ q, TailDxT.dxyAux i j F_per q ^ 2 ∂μ ≤ (C_out * |r - 1| * B) ^ 2 := by
      have h1 : ∑ i ∈ Finset.range (m - 1 + 1), ∑ j ∈ Finset.range (min (m - 1) (m - 1 - i) + 1),
          ∫ q, TailDxT.dxyAux i j F_per q ^ 2 ∂μ ≤
          ∑ _i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (m + 1),
            (((m : ℝ) + 1) * ((2 : ℝ) ^ m * Mχ) * C_core * |r - 1| * B) ^ 2 := by
        refine (Finset.sum_le_sum fun i hi => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
        have hi_le : i ≤ m - 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        refine (Finset.sum_le_sum fun j hj => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            (fun _ _ _ => sq_nonneg _))
        have hj_le : j ≤ min (m - 1) (m - 1 - i) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        exact hpiece i j (by have := hj_le.trans (min_le_right _ _); omega)
      refine h1.trans ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp only [C_out]; push_cast; ring_nf; exact le_rfl
    have hFper_hm := HmCylJ_of_contDiff hP_pos hP.lo_pos hP.lo_lt_hi (m - 1) (m - 1)
      (hFper_cd.of_le (by simp)) (fun q => hFper_per q.1 q.2) (by positivity) hsq_tot
    rw [hmLe_iff_hmCylJ M hP (m - 1)]
    refine HmCylJ_congr_ae ?_ hFper_hm
    rw [cylμ_eq_restrict]
    have hne_pt : ∀ᵐ x ∂(volume.restrict (Ioc 0 (2 * π * M))), x ≠ 2 * π * M := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have : ({2 * π * M} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton _
      filter_upwards [this] with x hx _; exact hx
    have h1 : ∀ᵐ q ∂(volume.restrict (Ioc 0 (2 * π * M) ×ˢ cylE P.lo P.hi)), q.1 ∈ Ioo 0 (2 * π * M) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)).2 (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_pt] with x hx hne
        exact Eventually.of_forall fun _ => ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩)
    filter_upwards [h1] with q hq
    exact perMod_eq_of_mem hP_pos F_raw hq.1.le hq.2
  -- General `V ∈ H^m`: approximate by smooth `2πM`-periodic `vn n` with `HmLe M P m (V - vn n) (1 / (n + 1))`
  -- and pass to the `L¹(μ)` limit via `HmCylJ_of_tendsto_L1`!
  refine ⟨C_out, hCout_pos, fun {V B r} hB hr_lo hr_hi hV_per hV_hm => ?_⟩
  have hr_pos : 0 < r := by linarith
  have hex_vn : ∀ n : ℕ, ∃ vn : ℝ × ℝ → ℝ, ContDiff ℝ ∞ vn ∧ PerX M vn ∧
      HmLe M P m (fun q => V q - vn q) (1 / ((n : ℝ) + 1)) := fun n =>
    exists_smooth_hmLe_approx hM hP m hB hV_hm (by positivity)
  choose vn hvn_cd hvn_per hvn_err using hex_vn
  have hvn_hm : ∀ n : ℕ, HmLe M P m (vn n) (B + 1 / ((n : ℝ) + 1)) := fun n => by
    have hsub := Nonlinear.HmLe_sub hB (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1)) hV_hm (hvn_err n)
    refine Nonlinear.HmLe_congr_E (fun q _ => by ring) hsub
  have hFn_hm : ∀ n : ℕ, HmCylJ (2 * π * M) P.lo P.hi (m - 1) (m - 1)
      (fun q => χ q.1 * (vn n (q.1 / r, q.2) - vn n q)) (C_out * |r - 1| * (B + 1 / ((n : ℝ) + 1))) := fun n =>
    (hmLe_iff_hmCylJ M hP (m - 1) _ _).1 (hsmooth (by positivity) hr_lo hr_hi (hvn_cd n) (hvn_per n) (hvn_hm n))
  -- Prove `L¹(μ)` convergence of `χ(x) * (vn n (x/r, y) - vn n (x, y))` to `χ(x) * (V (x/r, y) - V (x, y))`:
  have hχ_bd : ∀ x : ℝ, |χ x| ≤ Mχ := fun x => by simpa [iteratedDeriv_zero] using hMχ 0 (Nat.zero_le _) x
  have hV_int : Integrable V μ := ((hmLe_iff_hmCylJ M hP m V B).1 hV_hm).1
  -- Auxiliary: for ANY `PerX M` `f` integrable on `μ`, `∫ q, |χ q.1 * f (q.1 / r, q.2)| ∂μ ≤ Mχ * 2 * K_per * ∫ q, |f q| ∂μ`
  -- and `fun q => χ q.1 * f (q.1 / r, q.2)` is integrable on `μ`!
  have hdil_L1 : ∀ (f : ℝ × ℝ → ℝ), PerX M f → Integrable f μ →
      Integrable (fun q => χ q.1 * f (q.1 / r, q.2)) μ ∧
      ∫ q, |χ q.1 * f (q.1 / r, q.2)| ∂μ ≤ Mχ * (2 * (K_per : ℝ)) * ∫ q, |f q| ∂μ := by
    intro f hf_per hf_int
    have hfa : Integrable (fun q => |f q|) μ := hf_int.abs
    have hK_ge : 2 * (b - a) ≤ (K_per : ℝ) * (2 * π * M) := by
      have hle := (div_le_iff₀ hP_pos).1 (Nat.le_ceil (2 * (b - a) / (2 * π * M)))
      dsimp only [K_per]; push_cast; nlinarith
    have hsub_len : b / r ≤ a / r + (K_per : ℝ) * (2 * π * M) := by
      have : (b - a) / r ≤ 2 * (b - a) := by rw [div_le_iff₀ hr_pos]; nlinarith
      linarith [show b / r - a / r = (b - a) / r by ring]
    -- Show `(x, y) ↦ f (x / r, y)` is integrable on `Icc a b ×ˢ cylE` via change of variables `u = x / r`!
    let e_dil : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
      (MeasurableEquiv.mulRight₀ r hr_pos.ne').symm.prodCongr (MeasurableEquiv.refl ℝ)
    -- Wait: simpler — work with Fubini on `y ∈ cylE` and `x ∈ Icc a b`!
    have hf_ae_y : ∀ᵐ y ∂(volume.restrict (cylE P.lo P.hi)), IntegrableOn (fun x => f (x, y)) (Ioc 0 (2 * π * M)) volume :=
      (integrable_prod_iff' hf_int.aestronglyMeasurable).1 (by
        -- `μ = prod`, so `hf_int.prod_right_ae` gives `Integrable (fun x => f (x, y)) (volume.restrict (Ioc 0 (2πM)))`!
        exact hf_int) |>.1
    -- Even cleaner: directly use `MeasurePreserving` of `x ↦ x + n * 2πM` on `ℝ × ℝ`!
    have hshift_int : ∀ c : ℝ, Integrable (fun q : ℝ × ℝ => f (q.1 + c, q.2)) μ ∧
        ∫ q, |f (q.1 + c, q.2)| ∂μ = ∫ q, |f q| ∂μ := fun c => by
      have hper_abs : ∀ x y, |f (x + 2 * π * M, y)| = |f (x, y)| := fun x y => by rw [hf_per (x, y)]
      have hper_f : ∀ x y, f (x + 2 * π * M, y) = f (x, y) := fun x y => hf_per (x, y)
      -- Split `Ioc c (c + 2πM)` by shifting by `k = ⌊c / (2πM)⌋`:
      -- Or use `Function.Periodic.integral_add_eq` for `y` and `integrable_prod_iff`!
      let k : ℤ := ⌊c / (2 * π * M)⌋
      let c₀ : ℝ := c - (k : ℝ) * (2 * π * M)
      have hc0_lo : 0 ≤ c₀ := by
        have := (le_div_iff₀ hP_pos).1 (Int.floor_le (c / (2 * π * M))); dsimp only [c₀, k]; linarith
      have hc0_hi : c₀ < 2 * π * M := by
        have := (div_lt_iff₀ hP_pos).1 (Int.lt_floor_add_one (c / (2 * π * M))); dsimp only [c₀, k]; linarith
      have hfn_eq : (fun q : ℝ × ℝ => f (q.1 + c, q.2)) = fun q => f (q.1 + c₀, q.2) := funext fun q => by
        have h1 : q.1 + c = (q.1 + c₀) + (k : ℝ) * (2 * π * M) := by dsimp only [c₀]; ring
        rw [h1]
        exact (show Function.Periodic (fun t => f (t, q.2)) (2 * π * M) from fun t => hper_f t q.2).int_mul k _
      have habs_eq : (fun q : ℝ × ℝ => |f (q.1 + c, q.2)|) = fun q => |f (q.1 + c₀, q.2)| :=
        funext fun q => by rw [congrFun hfn_eq q]
      rw [hfn_eq, habs_eq]
      -- On `Ioc 0 (2πM - c₀)`, `q.1 + c₀ ∈ Ioc c₀ (2πM) ⊆ Ioc 0 (2πM)`;
      -- on `Ioc (2πM - c₀) (2πM)`, `q.1 + c₀ - 2πM ∈ Ioc 0 c₀ ⊆ Ioc 0 (2πM)`!
      let A₁ : Set (ℝ × ℝ) := Ioc 0 (2 * π * M - c₀) ×ˢ cylE P.lo P.hi
      let A₂ : Set (ℝ × ℝ) := Ioc (2 * π * M - c₀) (2 * π * M) ×ˢ cylE P.lo P.hi
      have hU : Ioc 0 (2 * π * M) ×ˢ cylE P.lo P.hi = A₁ ∪ A₂ := by
        ext ⟨x, y⟩; simp only [A₁, A₂, mem_prod, mem_union, mem_Ioc]
        constructor
        · rintro ⟨⟨hx1, hx2⟩, hy⟩
          rcases le_or_gt x (2 * π * M - c₀) with h | h
          · exact Or.inl ⟨⟨hx1, h⟩, hy⟩
          · exact Or.inr ⟨⟨h, hx2⟩, hy⟩
        · rintro (⟨⟨h1, h2⟩, hy⟩ | ⟨⟨h1, h2⟩, hy⟩)
          · exact ⟨⟨h1, by linarith⟩, hy⟩
          · exact ⟨⟨by linarith, h2⟩, hy⟩
      have hdisj : Disjoint A₁ A₂ := Set.disjoint_left.2 fun ⟨x, _⟩ h1 h2 => not_lt.2 h1.1.2 h2.1.1
      have hA1_m : MeasurableSet A₁ := measurableSet_Ioc.prod (cylE_measurableSet P.lo P.hi)
      have hA2_m : MeasurableSet A₂ := measurableSet_Ioc.prod (cylE_measurableSet P.lo P.hi)
      -- Translation `T₁ (x, y) = (x + c₀, y)` maps `A₁` bijectively to `B₁ = Ioc c₀ (2πM) ×ˢ cylE`!
      -- Translation `T₂ (x, y) = (x + c₀ - 2πM, y)` maps `A₂` bijectively to `B₂ = Ioc 0 c₀ ×ˢ cylE`!
      let B₁ : Set (ℝ × ℝ) := Ioc c₀ (2 * π * M) ×ˢ cylE P.lo P.hi
      let B₂ : Set (ℝ × ℝ) := Ioc 0 c₀ ×ˢ cylE P.lo P.hi
      have hUB : Ioc 0 (2 * π * M) ×ˢ cylE P.lo P.hi = B₂ ∪ B₁ := by
        ext ⟨x, y⟩; simp only [B₁, B₂, mem_prod, mem_union, mem_Ioc]
        constructor
        · rintro ⟨⟨hx1, hx2⟩, hy⟩
          rcases le_or_gt x c₀ with h | h
          · exact Or.inl ⟨⟨hx1, h⟩, hy⟩
          · exact Or.inr ⟨⟨h, hx2⟩, hy⟩
        · rintro (⟨⟨h1, h2⟩, hy⟩ | ⟨⟨h1, h2⟩, hy⟩)
          · exact ⟨⟨h1, by linarith⟩, hy⟩
          · exact ⟨⟨by linarith, h2⟩, hy⟩
      have hdisjB : Disjoint B₂ B₁ := Set.disjoint_left.2 fun ⟨x, _⟩ h1 h2 => not_lt.2 h1.1.2 h2.1.1
      have hB1_m : MeasurableSet B₁ := measurableSet_Ioc.prod (cylE_measurableSet P.lo P.hi)
      have hB2_m : MeasurableSet B₂ := measurableSet_Ioc.prod (cylE_measurableSet P.lo P.hi)
      have hT1_mp : MeasurePreserving (fun q : ℝ × ℝ => (q.1 + c₀, q.2)) volume volume :=
        (MeasureTheory.measurePreserving_add_right volume c₀).prod (MeasurePreserving.id volume)
      have hT2_mp : MeasurePreserving (fun q : ℝ × ℝ => (q.1 + (c₀ - 2 * π * M), q.2)) volume volume :=
        (MeasureTheory.measurePreserving_add_right volume (c₀ - 2 * π * M)).prod (MeasurePreserving.id volume)
      have hpre1 : (fun q : ℝ × ℝ => (q.1 + c₀, q.2)) ⁻¹' B₁ = A₁ := by
        ext ⟨x, y⟩; simp only [mem_preimage, B₁, A₁, mem_prod, mem_Ioc]; constructor <;> rintro ⟨⟨h1, h2⟩, hy⟩ <;> exact ⟨⟨by linarith, by linarith⟩, hy⟩
      have hpre2 : (fun q : ℝ × ℝ => (q.1 + (c₀ - 2 * π * M), q.2)) ⁻¹' B₂ = A₂ := by
        ext ⟨x, y⟩; simp only [mem_preimage, B₂, A₂, mem_prod, mem_Ioc]; constructor <;> rintro ⟨⟨h1, h2⟩, hy⟩ <;> exact ⟨⟨by linarith, by linarith⟩, hy⟩
      have hf_res : IntegrableOn f (Ioc 0 (2 * π * M) ×ˢ cylE P.lo P.hi) volume := by
        rwa [IntegrableOn, ← cylμ_eq_restrict]
      have hB1_int : IntegrableOn f B₁ volume := hf_res.mono_set (by rw [hUB]; exact subset_union_right)
      have hB2_int : IntegrableOn f B₂ volume := hf_res.mono_set (by rw [hUB]; exact subset_union_left)
      have hI1_int : IntegrableOn (fun q : ℝ × ℝ => f (q.1 + c₀, q.2)) A₁ volume := by
        rw [IntegrableOn, ← hpre1]
        exact (hT1_mp.restrict_preimage_emb ((MeasurableEquiv.addRight c₀).prodCongr (MeasurableEquiv.refl ℝ)).measurableEmbedding B₁).integrable_comp_of_integrable hB1_int
      have hI2_int : IntegrableOn (fun q : ℝ × ℝ => f (q.1 + c₀, q.2)) A₂ volume := by
        have heq2 : (fun q : ℝ × ℝ => f (q.1 + c₀, q.2)) = fun q => f (q.1 + (c₀ - 2 * π * M), q.2) := funext fun q => by
          have := hper_f (q.1 + (c₀ - 2 * π * M)) q.2
          rw [show q.1 + (c₀ - 2 * π * M) + 2 * π * M = q.1 + c₀ by ring] at this; exact this
        rw [heq2, IntegrableOn, ← hpre2]
        exact (hT2_mp.restrict_preimage_emb ((MeasurableEquiv.addRight (c₀ - 2 * π * M)).prodCongr (MeasurableEquiv.refl ℝ)).measurableEmbedding B₂).integrable_comp_of_integrable hB2_int
      have htot_int : Integrable (fun q : ℝ × ℝ => f (q.1 + c₀, q.2)) μ := by
        dsimp only [μ]; rw [cylμ_eq_restrict, hU]
        exact hI1_int.union hI2_int
      refine ⟨htot_int, ?_⟩
      have hInt1 : ∫ q in A₁, |f (q.1 + c₀, q.2)| = ∫ q in B₁, |f q| := by
        rw [← hpre1]
        exact (hT1_mp.restrict_preimage_emb ((MeasurableEquiv.addRight c₀).prodCongr (MeasurableEquiv.refl ℝ)).measurableEmbedding B₁).integral_comp
          ((MeasurableEquiv.addRight c₀).prodCongr (MeasurableEquiv.refl ℝ)).measurableEmbedding (fun q => |f q|)
      have hInt2 : ∫ q in A₂, |f (q.1 + c₀, q.2)| = ∫ q in B₂, |f q| := by
        have heq2 : (fun q : ℝ × ℝ => |f (q.1 + c₀, q.2)|) = fun q => |f (q.1 + (c₀ - 2 * π * M), q.2)| := funext fun q => by
          have := hper_abs (q.1 + (c₀ - 2 * π * M)) q.2
          rw [show q.1 + (c₀ - 2 * π * M) + 2 * π * M = q.1 + c₀ by ring] at this; exact this
        rw [heq2, ← hpre2]
        exact (hT2_mp.restrict_preimage_emb ((MeasurableEquiv.addRight (c₀ - 2 * π * M)).prodCongr (MeasurableEquiv.refl ℝ)).measurableEmbedding B₂).integral_comp
          ((MeasurableEquiv.addRight (c₀ - 2 * π * M)).prodCongr (MeasurableEquiv.refl ℝ)).measurableEmbedding (fun q => |f q|)
      have hI1_abs : IntegrableOn (fun q : ℝ × ℝ => |f (q.1 + c₀, q.2)|) A₁ volume := hI1_int.abs
      have hI2_abs : IntegrableOn (fun q : ℝ × ℝ => |f (q.1 + c₀, q.2)|) A₂ volume := hI2_int.abs
      dsimp only [μ]; rw [cylμ_eq_restrict, hU, setIntegral_union hdisj hA2_m hI1_abs hI2_abs,
        hInt1, hInt2, add_comm, ← setIntegral_union hdisjB hB1_m hB2_int.abs hB1_int.abs,
        ← hUB, ← hU]
    -- Cover `Ioc (a / r) (b / r) ×ˢ cylE` by `K_per` shifted periods `Ioc (a/r + j*2πM) (a/r + (j+1)*2πM) ×ˢ cylE`:
    let W : Set (ℝ × ℝ) := Ioc (a / r) (a / r + (K_per : ℝ) * (2 * π * M)) ×ˢ cylE P.lo P.hi
    have hW_int : IntegrableOn f W volume ∧ ∫ q in W, |f q| = (K_per : ℝ) * ∫ q, |f q| ∂μ := by
      have hind : ∀ n : ℕ, IntegrableOn f (Ioc (a / r) (a / r + (n : ℝ) * (2 * π * M)) ×ˢ cylE P.lo P.hi) volume ∧
          ∫ q in Ioc (a / r) (a / r + (n : ℝ) * (2 * π * M)) ×ˢ cylE P.lo P.hi, |f q| =
            (n : ℝ) * ∫ q, |f q| ∂μ := fun n => by
        induction n with
        | zero => simp [IntegrableOn]
        | succ n ih =>
          let c : ℝ := a / r + (n : ℝ) * (2 * π * M)
          let S₁ : Set (ℝ × ℝ) := Ioc (a / r) c ×ˢ cylE P.lo P.hi
          let S₂ : Set (ℝ × ℝ) := Ioc c (c + 2 * π * M) ×ˢ cylE P.lo P.hi
          have hS_eq : Ioc (a / r) (a / r + ((n + 1 : ℕ) : ℝ) * (2 * π * M)) ×ˢ cylE P.lo P.hi = S₁ ∪ S₂ := by
            ext ⟨x, y⟩; simp only [S₁, S₂, c, mem_prod, mem_union, mem_Ioc]
            have hle : a / r ≤ a / r + (n : ℝ) * (2 * π * M) := le_add_of_nonneg_right (by positivity)
            have hstep : a / r + ((n + 1 : ℕ) : ℝ) * (2 * π * M) = a / r + (n : ℝ) * (2 * π * M) + 2 * π * M := by push_cast; ring
            rw [hstep]
            constructor
            · rintro ⟨⟨h1, h2⟩, hy⟩
              rcases le_or_gt x (a / r + (n : ℝ) * (2 * π * M)) with h | h
              · exact Or.inl ⟨⟨h1, h⟩, hy⟩
              · exact Or.inr ⟨⟨h, h2⟩, hy⟩
            · rintro (⟨⟨h1, h2⟩, hy⟩ | ⟨⟨h1, h2⟩, hy⟩)
              · exact ⟨⟨h1, by linarith⟩, hy⟩
              · exact ⟨⟨by linarith, h2⟩, hy⟩
          have hS_disj : Disjoint S₁ S₂ := Set.disjoint_left.2 fun ⟨x, _⟩ h1 h2 => not_lt.2 h1.1.2 h2.1.1
          have hT_mp : MeasurePreserving (fun q : ℝ × ℝ => (q.1 + c, q.2)) volume volume :=
            (MeasureTheory.measurePreserving_add_right volume c).prod (MeasurePreserving.id volume)
          have hpre : (fun q : ℝ × ℝ => (q.1 + c, q.2)) ⁻¹' S₂ = Ioc 0 (2 * π * M) ×ˢ cylE P.lo P.hi := by
            ext ⟨x, y⟩; simp only [mem_preimage, S₂, mem_prod, mem_Ioc]; constructor <;> rintro ⟨⟨h1, h2⟩, hy⟩ <;> exact ⟨⟨by linarith, by linarith⟩, hy⟩
          have hS2_int : IntegrableOn f S₂ volume := by
            have hsh := (hshift_int c).1
            dsimp only [μ] at hsh
            rw [cylμ_eq_restrict, ← hpre] at hsh
            exact (hT_mp.restrict_preimage_emb ((MeasurableEquiv.addRight c).prodCongr (MeasurableEquiv.refl ℝ)).measurableEmbedding S₂).integrable_comp_emb
              ((MeasurableEquiv.addRight c).prodCongr (MeasurableEquiv.refl ℝ)).measurableEmbedding |>.1 hsh
          have hS2_abs : ∫ q in S₂, |f q| = ∫ q, |f q| ∂μ := by
            rw [← (hshift_int c).2]
            dsimp only [μ]; rw [cylμ_eq_restrict, ← hpre]
            exact ((hT_mp.restrict_preimage_emb ((MeasurableEquiv.addRight c).prodCongr (MeasurableEquiv.refl ℝ)).measurableEmbedding S₂).integral_comp
              ((MeasurableEquiv.addRight c).prodCongr (MeasurableEquiv.refl ℝ)).measurableEmbedding (fun q => |f q|)).symm
          rw [hS_eq]
          refine ⟨ih.1.union hS2_int, ?_⟩
          rw [setIntegral_union hS_disj (measurableSet_Ioc.prod (cylE_measurableSet P.lo P.hi)) ih.1.abs hS2_int.abs,
            ih.2, hS2_abs]; push_cast; ring
      exact hind K_per
    -- Change of variables `(x, y) ↦ (x / r, y)` on `Ioc a b ×ˢ cylE` (note `Ioc a b =ᵐ Icc a b`!):
    let S_ab : Set (ℝ × ℝ) := Ioc a b ×ˢ cylE P.lo P.hi
    let S_abr : Set (ℝ × ℝ) := Ioc (a / r) (b / r) ×ˢ cylE P.lo P.hi
    have hSabr_sub : S_abr ⊆ W := Set.prod_mono (Ioc_subset_Ioc_right hsub_len) Subset.rfl
    have hSabr_int : IntegrableOn f S_abr volume := hW_int.1.mono_set hSabr_sub
    -- Scaling `(x, y) ↦ (x / r, y)` rescales Lebesgue measure by `r` (`∫_S g(x/r, y) = r * ∫_{S/r} g`):
    have hmap_eq : Measure.map (fun q : ℝ × ℝ => (q.1 / r, q.2)) (volume.restrict S_ab) =
        ENNReal.ofReal r • (volume.restrict S_abr) := by
      have h1 : volume.restrict S_ab = (volume.restrict (Ioc a b)).prod (volume.restrict (cylE P.lo P.hi)) := by
        dsimp only [S_ab]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      have h2 : volume.restrict S_abr = (volume.restrict (Ioc (a / r) (b / r))).prod (volume.restrict (cylE P.lo P.hi)) := by
        dsimp only [S_abr]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      rw [h1, h2]
      have h1d : Measure.map (fun x : ℝ => x / r) (volume.restrict (Ioc a b)) =
          ENNReal.ofReal r • volume.restrict (Ioc (a / r) (b / r)) := by
        have hpre : (fun x : ℝ => x / r) ⁻¹' Ioc (a / r) (b / r) = Ioc a b := by
          ext x; simp only [mem_preimage, mem_Ioc, div_lt_div_iff_of_pos_right hr_pos, div_le_div_iff_of_pos_right hr_pos]
        have hm_div : Measurable (fun x : ℝ => x / r) := measurable_id.div_const r
        rw [← hpre, ← Measure.restrict_map hm_div measurableSet_Ioc]
        have hvol : Measure.map (fun x : ℝ => x / r) (volume : Measure ℝ) = ENNReal.ofReal r • volume := by
          have h := Real.map_volume_mul_right (a := r⁻¹) (inv_ne_zero hr_pos.ne')
          simpa only [div_eq_mul_inv, abs_inv, abs_of_pos hr_pos, inv_inv] using h
        rw [hvol, Measure.restrict_smul]
      have hprod_map : Measure.map (fun q : ℝ × ℝ => (q.1 / r, q.2))
          ((volume.restrict (Ioc a b)).prod (volume.restrict (cylE P.lo P.hi))) =
          (Measure.map (fun x : ℝ => x / r) (volume.restrict (Ioc a b))).prod
            (Measure.map id (volume.restrict (cylE P.lo P.hi))) := by
        exact (Measure.map_prod_map _ _ (measurable_id.div_const r) measurable_id).symm
      rw [hprod_map, h1d, Measure.map_id]
      ext s hs
      simp [Measure.prod_apply hs, smul_eq_mul, lintegral_smul_measure]
    have hSab_int : IntegrableOn (fun q : ℝ × ℝ => f (q.1 / r, q.2)) S_ab volume := by
      have hsmul : Integrable f (ENNReal.ofReal r • volume.restrict S_abr) := hSabr_int.smul_measure ENNReal.ofReal_ne_top
      rw [← hmap_eq] at hsmul
      exact (integrable_map_measure hsmul.aestronglyMeasurable
        ((measurable_fst.div_const r).prodMk measurable_snd).aemeasurable).1 hsmul
    have hSab_abs : ∫ q in S_ab, |f (q.1 / r, q.2)| = r * ∫ q in S_abr, |f q| := by
      have h1 := integral_map ((measurable_fst.div_const r).prodMk measurable_snd).aemeasurable
        (hSabr_int.abs.smul_measure ENNReal.ofReal_ne_top |>.aestronglyMeasurable.mono_measure (by rw [hmap_eq]))
      rw [hmap_eq, integral_smul_measure, ENNReal.toReal_ofReal hr_pos.le, smul_eq_mul] at h1
      exact h1.symm
    -- Now multiply by `χ q.1` (supported on `Icc a b`, and `Icc a b =ᵐ Ioc a b`!):
    have hae_Sab : ∀ᵐ q ∂μ, q ∉ S_ab → χ q.1 * f (q.1 / r, q.2) = 0 := by
      dsimp only [μ]; rw [cylμ_eq_restrict]
      have hne_a : ∀ᵐ x ∂volume, x ≠ a := by rw [ae_iff]; simp
      have h1 : ∀ᵐ q ∂(volume.restrict (Ioc 0 (2 * π * M) ×ˢ cylE P.lo P.hi)), q.1 ≠ a ∧ q.2 ∈ cylE P.lo P.hi := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        have hmset : MeasurableSet {q : ℝ × ℝ | q.1 ≠ a ∧ q.2 ∈ cylE P.lo P.hi} :=
          ((measurableSet_singleton a).compl.preimage measurable_fst).inter
            ((cylE_measurableSet P.lo P.hi).preimage measurable_snd)
        exact (Measure.ae_prod_iff_ae_ae hmset).2 (by
          filter_upwards [ae_restrict_of_ae hne_a] with x hx
          filter_upwards [ae_restrict_mem (cylE_measurableSet P.lo P.hi)] with y hy
          exact ⟨hx, hy⟩)
      filter_upwards [h1] with q ⟨hne, hy⟩ hnot
      have hxnot : q.1 ∉ Icc a b := fun hx => hnot ⟨⟨lt_of_le_of_ne hx.1 hne.symm, hx.2⟩, hy⟩
      rw [hχ_supp q.1 hxnot, zero_mul]
    have hSab_sub_μ : S_ab ⊆ Ioc 0 (2 * π * M) ×ˢ cylE P.lo P.hi :=
      Set.prod_mono (fun x hx => ⟨lt_trans ha0 hx.1, hx.2.trans hbM.le⟩) Subset.rfl
    have hχf_int : Integrable (fun q => χ q.1 * f (q.1 / r, q.2)) μ := by
      have h_on_Sab : IntegrableOn (fun q => χ q.1 * f (q.1 / r, q.2)) S_ab volume :=
        (hSab_int.norm.const_mul Mχ).mono'
          ((hχ_cd.continuous.comp continuous_fst).aestronglyMeasurable.mul hSab_int.aestronglyMeasurable)
          (Eventually.of_forall fun q => by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hχ_bd q.1) (abs_nonneg _))
      have h_ind : Integrable (S_ab.indicator fun q => χ q.1 * f (q.1 / r, q.2)) μ := by
        rw [integrable_indicator_iff (measurableSet_Ioc.prod (cylE_measurableSet P.lo P.hi)), IntegrableOn]
        dsimp only [μ]; rw [cylμ_eq_restrict, Measure.restrict_restrict_of_subset hSab_sub_μ]
        exact h_on_Sab
      refine h_ind.congr ?_
      filter_upwards [hae_Sab] with q hq
      by_cases hmem : q ∈ S_ab
      · simp [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem, hq hmem]
    refine ⟨hχf_int, ?_⟩
    have hInt_eq : ∫ q, |χ q.1 * f (q.1 / r, q.2)| ∂μ = ∫ q in S_ab, |χ q.1 * f (q.1 / r, q.2)| := by
      have h_ind : ∫ q, |χ q.1 * f (q.1 / r, q.2)| ∂μ =
          ∫ q, S_ab.indicator (fun q => |χ q.1 * f (q.1 / r, q.2)|) q ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hae_Sab] with q hq
        by_cases hmem : q ∈ S_ab
        · simp [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem, hq hmem, abs_zero]
      rw [h_ind, integral_indicator (measurableSet_Ioc.prod (cylE_measurableSet P.lo P.hi))]
      dsimp only [μ]; rw [cylμ_eq_restrict, Measure.restrict_restrict_of_subset hSab_sub_μ]
    rw [hInt_eq]
    calc ∫ q in S_ab, |χ q.1 * f (q.1 / r, q.2)|
        ≤ ∫ q in S_ab, Mχ * |f (q.1 / r, q.2)| :=
          setIntegral_mono_on (hχf_int.abs.mono_measure (by dsimp only [μ]; rw [cylμ_eq_restrict]; exact Measure.restrict_mono hSab_sub_μ le_rfl))
            (hSab_int.abs.const_mul Mχ) (measurableSet_Ioc.prod (cylE_measurableSet P.lo P.hi))
            (fun q _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hχ_bd q.1) (abs_nonneg _))
      _ = Mχ * (r * ∫ q in S_abr, |f q|) := by rw [integral_const_mul, hSab_abs]
      _ ≤ Mχ * (2 * ∫ q in W, |f q|) := by
          have hle1 : ∫ q in S_abr, |f q| ≤ ∫ q in W, |f q| :=
            setIntegral_mono_set hW_int.1.abs (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall hSabr_sub)
          have hnn : 0 ≤ ∫ q in S_abr, |f q| := setIntegral_nonneg (measurableSet_Ioc.prod (cylE_measurableSet P.lo P.hi)) fun _ _ => abs_nonneg _
          exact mul_le_mul_of_nonneg_left (mul_le_mul hr_hi hle1 hnn zero_le_two) (by linarith)
      _ = Mχ * (2 * (K_per : ℝ)) * ∫ q, |f q| ∂μ := by rw [hW_int.2]; ring
  -- Now finish `HmCylJ_of_tendsto_L1` for `V`:
  have hF_lim_int : Integrable (fun q => χ q.1 * (V (q.1 / r, q.2) - V q)) μ := by
    have h1 := (hdil_L1 V hV_per hV_int).1
    have h2 : Integrable (fun q => χ q.1 * V q) μ :=
      (hV_int.norm.const_mul Mχ).mono' ((hχ_cd.continuous.comp continuous_fst).aestronglyMeasurable.mul hV_int.aestronglyMeasurable)
        (Eventually.of_forall fun q => by rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hχ_bd q.1) (abs_nonneg _))
    exact (h1.sub h2).congr (Eventually.of_forall fun q => by dsimp only [Pi.sub_apply]; ring)
  have htend_L1 : Tendsto (fun n : ℕ => ∫ q, |(χ q.1 * (vn n (q.1 / r, q.2) - vn n q)) -
      (χ q.1 * (V (q.1 / r, q.2) - V q))| ∂μ) atTop (𝓝 0) := by
    let Cvol : ℝ := √(2 * π * M * (2 * (P.hi - P.lo)))
    have hbd_n : ∀ n : ℕ, ∫ q, |(χ q.1 * (vn n (q.1 / r, q.2) - vn n q)) -
        (χ q.1 * (V (q.1 / r, q.2) - V q))| ∂μ ≤
        (Mχ * (2 * (K_per : ℝ) + 1) * Cvol) * (1 / ((n : ℝ) + 1)) := by
      intro n
      let df : ℝ × ℝ → ℝ := fun q => V q - vn n q
      have hdf_per : PerX M df := fun q => by dsimp only [df]; rw [hV_per q, hvn_per n q]
      have hdf_cyl : HmCylJ (2 * π * M) P.lo P.hi m m df (1 / ((n : ℝ) + 1)) :=
        (hmLe_iff_hmCylJ M hP m df _).1 (hvn_err n)
      have hdf_L1 : ∫ q, |df q| ∂μ ≤ Cvol * (1 / ((n : ℝ) + 1)) :=
        hdf_cyl.integral_abs_le hP_pos hP.lo_pos hP.lo_lt_hi (by positivity)
      have h1 := hdil_L1 df hdf_per hdf_cyl.1
      have h2_int : Integrable (fun q => |χ q.1 * df q|) μ :=
        (hdf_cyl.1.abs.const_mul Mχ).mono'
          (continuous_abs.comp_aestronglyMeasurable
            ((hχ_cd.continuous.comp continuous_fst).aestronglyMeasurable.mul hdf_cyl.1.aestronglyMeasurable))
          (Eventually.of_forall fun q => by rw [Real.norm_eq_abs, abs_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hχ_bd q.1) (abs_nonneg _))
      have h2 : ∫ q, |χ q.1 * df q| ∂μ ≤ Mχ * ∫ q, |df q| ∂μ := by
        calc ∫ q, |χ q.1 * df q| ∂μ ≤ ∫ q, Mχ * |df q| ∂μ :=
              integral_mono h2_int (hdf_cyl.1.abs.const_mul Mχ)
                (fun q => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hχ_bd q.1) (abs_nonneg _))
          _ = Mχ * ∫ q, |df q| ∂μ := integral_const_mul _ _
      have htri : ∀ q : ℝ × ℝ, |(χ q.1 * (vn n (q.1 / r, q.2) - vn n q)) - (χ q.1 * (V (q.1 / r, q.2) - V q))| ≤
          |χ q.1 * df (q.1 / r, q.2)| + |χ q.1 * df q| := fun q => by
        have heq : (χ q.1 * (vn n (q.1 / r, q.2) - vn n q)) - (χ q.1 * (V (q.1 / r, q.2) - V q)) =
            -(χ q.1 * df (q.1 / r, q.2)) + (χ q.1 * df q) := by dsimp only [df]; ring
        rw [heq]; exact (abs_add_le _ _).trans (by rw [abs_neg])
      have hlhs_int : Integrable (fun q => |(χ q.1 * (vn n (q.1 / r, q.2) - vn n q)) -
          (χ q.1 * (V (q.1 / r, q.2) - V q))|) μ := ((hFn_hm n).1.sub hF_lim_int).abs
      calc ∫ q, |(χ q.1 * (vn n (q.1 / r, q.2) - vn n q)) - (χ q.1 * (V (q.1 / r, q.2) - V q))| ∂μ
          ≤ ∫ q, (|χ q.1 * df (q.1 / r, q.2)| + |χ q.1 * df q|) ∂μ :=
            integral_mono hlhs_int (h1.1.abs.add h2_int) htri
        _ = (∫ q, |χ q.1 * df (q.1 / r, q.2)| ∂μ) + ∫ q, |χ q.1 * df q| ∂μ :=
            integral_add h1.1.abs h2_int
        _ ≤ Mχ * (2 * (K_per : ℝ)) * (∫ q, |df q| ∂μ) + Mχ * (∫ q, |df q| ∂μ) := add_le_add h1.2 h2
        _ = Mχ * (2 * (K_per : ℝ) + 1) * ∫ q, |df q| ∂μ := by ring
        _ ≤ Mχ * (2 * (K_per : ℝ) + 1) * (Cvol * (1 / ((n : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hdf_L1 (by positivity)
        _ = (Mχ * (2 * (K_per : ℝ) + 1) * Cvol) * (1 / ((n : ℝ) + 1)) := by ring
    have hzero : Tendsto (fun n : ℕ => (Mχ * (2 * (K_per : ℝ) + 1) * Cvol) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [mul_zero] using hinv.const_mul _
    exact squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) hbd_n hzero
  rw [hmLe_iff_hmCylJ M hP (m - 1)]
  refine HmCylJ_of_forall_add_pos (by positivity) fun ε hε => ?_
  -- Choose `n₀` so `C_out * |r - 1| / (n₀ + 1) ≤ ε`, then apply `HmCylJ_of_tendsto_L1` on shifted sequence `n ↦ n + n₀`!
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (C_out * |r - 1| / ε)
  have hbound_shift : ∀ k : ℕ, HmCylJ (2 * π * M) P.lo P.hi (m - 1) (m - 1)
      (fun q => χ q.1 * (vn (k + n₀) (q.1 / r, q.2) - vn (k + n₀) q)) (C_out * |r - 1| * B + ε) := fun k => by
    refine HmCylJ_mono_A (by positivity) ?_ (hFn_hm (k + n₀))
    have hpos : (0 : ℝ) < (k + n₀ : ℕ) + 1 := by positivity
    have hle : C_out * |r - 1| * (1 / (((k + n₀ : ℕ) : ℝ) + 1)) ≤ ε := by
      rw [mul_one_div, div_le_iff₀ hpos]
      have h1 : C_out * |r - 1| < (n₀ : ℝ) * ε := (div_lt_iff₀ hε).1 hn₀
      have h2 : (n₀ : ℝ) ≤ ((k + n₀ : ℕ) : ℝ) + 1 := by push_cast; linarith
      nlinarith
    linarith [show C_out * |r - 1| * (B + 1 / (((k + n₀ : ℕ) : ℝ) + 1)) =
      C_out * |r - 1| * B + C_out * |r - 1| * (1 / (((k + n₀ : ℕ) : ℝ) + 1)) by ring]
  exact HmCylJ_of_tendsto_L1 hP_pos hP.lo_pos hP.lo_lt_hi (m - 1) (m - 1) hF_lim_int
    (htend_L1.comp (tendsto_add_atTop_nat n₀)) hbound_shift

/-! ### Section 3: `O(1/d₁)` Tail Bounds in `H^k` (`velCut_tail_sub_Hm` & `graphVel_tail_Hm`) -/

/-- `L¹` integral of `(rad z)⁻¹ ^ 2` on `{|z.1| ≥ d₁ / 2} ∩ (univ ×ˢ [-2 hi, 2 hi])` is `≤ 16 * hi / d₁`. -/
lemma integral_inv_rad_sq_tail_far {hi d₁ : ℝ} (hhi : 0 < hi) (hd₁ : 4 * (hi + 1) ≤ d₁) :
    let S := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
    let St := S ∩ {z : ℝ × ℝ | d₁ / 2 ≤ |z.1|}
    IntegrableOn (fun z : ℝ × ℝ => (rad z)⁻¹ ^ 2) St volume ∧
    ∫ z in St, (rad z)⁻¹ ^ 2 ≤ 16 * hi / d₁ := by
  intro S St
  have hd₁_pos : 0 < d₁ := by linarith
  have hSt_m : MeasurableSet St :=
    (MeasurableSet.univ.prod measurableSet_Icc).inter (measurableSet_le measurable_const measurable_fst.abs)
  have h1d_pos : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ici (d₁ / 2)) volume ∧
      ∫ x in Ici (d₁ / 2), x ^ (-2 : ℝ) = 2 / d₁ := by
    have h := integrableOn_Ioi_rpow_of_lt (a := -2) (c := d₁ / 2) (by norm_num) (by positivity)
    have hval := integral_Ioi_rpow_of_lt (a := -2) (c := d₁ / 2) (by norm_num) (by positivity)
    have heq_set : (Ici (d₁ / 2) : Set ℝ) =ᵐ[volume] Ioi (d₁ / 2) := Ioi_ae_eq_Ici.symm
    refine ⟨h.congr_set_ae heq_set, ?_⟩
    rw [setIntegral_congr_set heq_set, hval]
    have hneg : (-2 : ℝ) + 1 = -1 := by norm_num
    rw [hneg, Real.rpow_neg_one]; field_simp [hd₁_pos.ne']
  let g1 : ℝ → ℝ := fun x => if d₁ / 2 ≤ |x| then |x| ^ (-2 : ℝ) else 0
  have hg1_int : Integrable g1 volume ∧ ∫ x, g1 x = 4 / d₁ := by
    let g_pos : ℝ → ℝ := (Ici (d₁ / 2)).indicator (fun x => x ^ (-2 : ℝ))
    let g_neg : ℝ → ℝ := (Iic (-(d₁ / 2))).indicator (fun x => (-x) ^ (-2 : ℝ))
    have hgp_int : Integrable g_pos volume := (integrable_indicator_iff measurableSet_Ici).2 h1d_pos.1
    have hgn_eq : g_neg = fun x => g_pos (-x) := funext fun x => by
      dsimp only [g_neg, g_pos]
      by_cases hx : x ≤ -(d₁ / 2)
      · have hx' : d₁ / 2 ≤ -x := by linarith
        simp [Set.indicator_of_mem, hx, hx']
      · have hx' : ¬ d₁ / 2 ≤ -x := fun h => hx (by linarith)
        simp [Set.indicator_of_notMem, hx, hx']
    have hgn_int : Integrable g_neg volume := by rw [hgn_eq]; exact hgp_int.comp_neg
    have hsum_eq : g1 = fun x => g_pos x + g_neg x := funext fun x => by
      dsimp only [g1, g_pos, g_neg]
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]
        have hnot : ¬ x ≤ -(d₁ / 2) := by linarith
        by_cases hx : d₁ / 2 ≤ x <;> simp [Set.indicator, hx, hnot]
      · rw [abs_of_nonpos h]
        have hnot : ¬ d₁ / 2 ≤ x := by linarith
        by_cases hx : x ≤ -(d₁ / 2)
        · have hx' : d₁ / 2 ≤ -x := by linarith
          simp [Set.indicator, hx, hx', hnot]
        · have hx' : ¬ d₁ / 2 ≤ -x := fun h1 => hx (by linarith)
          simp [Set.indicator, hx, hx', hnot]
    rw [hsum_eq]
    refine ⟨hgp_int.add hgn_int, ?_⟩
    rw [integral_add hgp_int hgn_int, hgn_eq, integral_neg_eq_self,
      integral_indicator measurableSet_Ici, h1d_pos.2]; ring
  have hg2d : IntegrableOn (fun z : ℝ × ℝ => g1 z.1) S volume ∧ ∫ z in S, g1 z.1 = 16 * hi / d₁ := by
    have h2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (-(2 * hi)) (2 * hi)) volume := integrableOn_const
    have hp := hg1_int.1.mul_prod h2
    have hprod_eq : volume.restrict S = volume.prod (volume.restrict (Icc (-(2 * hi)) (2 * hi))) := by
      dsimp only [S]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    refine ⟨by rw [IntegrableOn, hprod_eq]; simpa [mul_one] using hp, ?_⟩
    rw [hprod_eq]
    have hval := integral_prod_mul (μ := volume) (ν := volume.restrict (Icc (-(2 * hi)) (2 * hi))) g1 (fun _ => (1 : ℝ))
    simp only [mul_one] at hval
    rw [hval, hg1_int.2, integral_const, Measure.real, Measure.restrict_apply_univ,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hrad_m : Measurable rad :=
    Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
  have hdom : ∀ z ∈ St, (rad z)⁻¹ ^ 2 ≤ g1 z.1 := fun z hz => by
    have hz1 : d₁ / 2 ≤ |z.1| := hz.2
    have hrad_ge : |z.1| ≤ rad z := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
    have hz1_pos : 0 < |z.1| := by linarith
    dsimp only [g1]; simp only [hz1, ↓reduceIte]
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hz1_pos.le,
      Real.rpow_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.2 (rad_nonneg z)) (inv_anti₀ hz1_pos hrad_ge) 2
  have hint : IntegrableOn (fun z : ℝ × ℝ => (rad z)⁻¹ ^ 2) St volume := by
    refine (hg2d.1.mono_set inter_subset_left).mono' (hrad_m.inv.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSt_m] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hdom z hz
  refine ⟨hint, ?_⟩
  calc ∫ z in St, (rad z)⁻¹ ^ 2 ≤ ∫ z in St, g1 z.1 :=
        setIntegral_mono_on hint (hg2d.1.mono_set inter_subset_left) hSt_m hdom
    _ ≤ ∫ z in S, g1 z.1 :=
        setIntegral_mono_set hg2d.1 (Eventually.of_forall fun z => by dsimp only [g1]; split_ifs <;> positivity)
          (Eventually.of_forall inter_subset_left)
    _ = 16 * hi / d₁ := hg2d.2

/-- Tail kernel properties for `velKern1` difference (`d₁ ≤ d₂`, `Φ = 0`, `M_K = 0`, `M_far = 32 * hi * r₀⁻¹ ^ t / d₁`). -/
lemma velKern1_tail_props (ϱ : GevreyBump) {lo hi d₁ d₂ : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (hd₁ : 4 * (hi + 1) ≤ d₁) (hd12 : d₁ ≤ d₂) (t : ℕ) :
    let r₀ := bandRad lo
    let K : ℝ × ℝ → ℝ := fun z => (ϱ.toFun (z.1 / d₁) - ϱ.toFun (z.1 / d₂)) * K1 (t + 1) z
    let M_far : ℝ := 32 * hi * r₀⁻¹ ^ t / d₁
    0 ≤ M_far ∧
    Measurable K ∧
    (∀ z : ℝ × ℝ, 0 < rad z → rad z < r₀ → K z = 0) ∧
    IntegrableOn K (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | r₀ ≤ rad z}) volume ∧
    (∫ z in (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | r₀ ≤ rad z}), |K z|) ≤ M_far ∧
    IntegrableOn K ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) volume := by
  intro r₀ K M_far
  have hr₀_pos : 0 < r₀ := bandRad_pos hlo
  have hr₀_half : r₀ ≤ 1 / 2 := min_le_left _ _
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hd₁_pos : 0 < d₁ := by linarith
  have hd₂_pos : 0 < d₂ := by linarith
  have hp1 := velKern1_props ϱ hlo hlt hd₁ t
  have hp2 := velKern1_props ϱ hlo hlt (hd₁.trans hd12) t
  have hK_eq : K = fun z => ϱ.toFun (z.1 / d₁) * K1 (t + 1) z - ϱ.toFun (z.1 / d₂) * K1 (t + 1) z :=
    funext fun z => by dsimp only [K]; ring
  have hK_m : Measurable K := by rw [hK_eq]; exact hp1.2.1.sub hp2.2.1
  have hK_zero : ∀ z : ℝ × ℝ, |z.1| ≤ d₁ / 2 → K z = 0 := fun z hz => by
    have h1 : |z.1 / d₁| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hd₁_pos, div_le_iff₀ hd₁_pos]; linarith
    have h2 : |z.1 / d₂| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hd₂_pos, div_le_iff₀ hd₂_pos]; nlinarith
    dsimp only [K]; rw [ϱ.one _ h1, ϱ.one _ h2, sub_self, zero_mul]
  have hK_near : ∀ z : ℝ × ℝ, 0 < rad z → rad z < r₀ → K z = 0 := fun z _ hz => by
    have hz1 : |z.1| ≤ rad z := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
    exact hK_zero z (by linarith)
  have hfar := integral_inv_rad_sq_tail_far hhi_pos hd₁
  let S := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  let Sf := S ∩ {z : ℝ × ℝ | r₀ ≤ rad z}
  let St := S ∩ {z : ℝ × ℝ | d₁ / 2 ≤ |z.1|}
  have hSt_sub_Sf : St ⊆ Sf := fun z hz => ⟨hz.1, by
    change r₀ ≤ rad z
    have hz1 : |z.1| ≤ rad z := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
    have hz2 : d₁ / 2 ≤ |z.1| := hz.2
    linarith [hr₀_half, hd₁, hhi_pos]⟩
  have hK_dom_St : ∀ z ∈ St, |K z| ≤ 2 * r₀⁻¹ ^ t * (rad z)⁻¹ ^ 2 := fun z hz => by
    have hz_ne : z ≠ 0 := by intro h0; have hz2 : d₁ / 2 ≤ |z.1| := hz.2; subst h0; simp at hz2; linarith
    have hϱ_le : |ϱ.toFun (z.1 / d₁) - ϱ.toFun (z.1 / d₂)| ≤ 2 := by
      have h1 := ϱ.range (z.1 / d₁); have h2 := ϱ.range (z.1 / d₂)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hK1_le : |K1 (t + 1) z| ≤ (rad z)⁻¹ ^ (t + 2) := abs_K1_le (t + 1) hz_ne
    have hrad_ge : r₀ ≤ rad z := (hSt_sub_Sf hz).2
    have hpow : (rad z)⁻¹ ^ (t + 2) ≤ r₀⁻¹ ^ t * (rad z)⁻¹ ^ 2 := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.2 (rad_nonneg z)) (inv_anti₀ hr₀_pos hrad_ge) t) (sq_nonneg _)
    dsimp only [K]; rw [abs_mul]
    exact (mul_le_mul hϱ_le hK1_le (abs_nonneg _) zero_le_two).trans (mul_le_mul_of_nonneg_left hpow zero_le_two |>.trans_eq (by ring))
  have hK_St_int : IntegrableOn K St volume := by
    refine (hfar.1.const_mul (2 * r₀⁻¹ ^ t)).mono' hK_m.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem ((MeasurableSet.univ.prod measurableSet_Icc).inter
      (measurableSet_le measurable_const measurable_fst.abs))] with z hz
    rw [Real.norm_eq_abs]; exact hK_dom_St z hz
  have hK_S_int : IntegrableOn K S volume := by
    have h1 : IntegrableOn (St.indicator K) S volume := by
      dsimp only [IntegrableOn]
      rw [integrable_indicator_iff ((MeasurableSet.univ.prod measurableSet_Icc).inter
        (measurableSet_le measurable_const measurable_fst.abs)), IntegrableOn,
        Measure.restrict_restrict_of_subset inter_subset_left]
      exact hK_St_int
    refine h1.congr_fun (fun z hz => ?_) (MeasurableSet.univ.prod measurableSet_Icc)
    by_cases hst : z ∈ St
    · exact Set.indicator_of_mem hst K
    · rw [Set.indicator_of_notMem hst]
      exact (hK_zero z (le_of_not_ge fun h => hst ⟨hz, h⟩)).symm
  have hK_Sf_int : IntegrableOn K Sf volume := hK_S_int.mono_set inter_subset_left
  refine ⟨by dsimp only [M_far]; positivity, hK_m, hK_near, hK_Sf_int, ?_, hK_S_int⟩
  have hInt_eq : ∫ z in Sf, |K z| = ∫ z in St, |K z| := by
    have hSt_m : MeasurableSet St :=
      (MeasurableSet.univ.prod measurableSet_Icc).inter (measurableSet_le measurable_const measurable_fst.abs)
    rw [← inter_eq_self_of_subset_right hSt_sub_Sf, ← setIntegral_indicator hSt_m]
    refine setIntegral_congr_fun ((MeasurableSet.univ.prod measurableSet_Icc).inter
      (measurableSet_le measurable_const (Real.continuous_sqrt.measurable.comp
        ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))))) fun z hz => ?_
    by_cases hst : z ∈ St
    · rw [Set.indicator_of_mem hst]
    · rw [Set.indicator_of_notMem hst, hK_zero z (le_of_not_ge fun h => hst ⟨hz.1, h⟩), abs_zero]
  rw [hInt_eq]
  calc ∫ z in St, |K z| ≤ ∫ z in St, 2 * r₀⁻¹ ^ t * (rad z)⁻¹ ^ 2 :=
        setIntegral_mono_on hK_St_int.abs (hfar.1.const_mul _)
          ((MeasurableSet.univ.prod measurableSet_Icc).inter (measurableSet_le measurable_const measurable_fst.abs))
          hK_dom_St
    _ = 2 * r₀⁻¹ ^ t * ∫ z in St, (rad z)⁻¹ ^ 2 := integral_const_mul _ _
    _ ≤ 2 * r₀⁻¹ ^ t * (16 * hi / d₁) := mul_le_mul_of_nonneg_left hfar.2 (by positivity)
    _ = M_far := by dsimp only [M_far]; ring

/-- Tail kernel properties for `velKern2` difference (`d₁ ≤ d₂`, `Φ = 0`, `M_K = 0`, `M_far = C / d₁`). -/
lemma velKern2_tail_props (ϱ : GevreyBump) {lo hi d₁ d₂ M_ϱ' : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (hd₁ : 4 * (hi + 1) ≤ d₁) (hd12 : d₁ ≤ d₂)
    (hϱ'_lt : ∀ u, |u| < 1 / 2 → deriv ϱ.toFun u = 0)
    (hϱ'_ge : ∀ u, 1 ≤ |u| → deriv ϱ.toFun u = 0)
    (hMϱ'_nn : 0 ≤ M_ϱ') (hMϱ' : ∀ u, |deriv ϱ.toFun u| ≤ M_ϱ') (t : ℕ) :
    let r₀ := bandRad lo
    let K : ℝ × ℝ → ℝ := fun z =>
      (d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁) - d₂⁻¹ * deriv ϱ.toFun (z.1 / d₂)) * K1 t z +
      (ϱ.toFun (z.1 / d₁) - ϱ.toFun (z.1 / d₂)) * K2 t z
    let M_far : ℝ := (16 * M_ϱ' * hi + 32 * hi * (3 * (t : ℝ) + 1)) * r₀⁻¹ ^ t / d₁
    0 ≤ M_far ∧
    Measurable K ∧
    (∀ z : ℝ × ℝ, 0 < rad z → rad z < r₀ → K z = 0) ∧
    IntegrableOn K (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | r₀ ≤ rad z}) volume ∧
    (∫ z in (((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) ∩ {z | r₀ ≤ rad z}), |K z|) ≤ M_far ∧
    IntegrableOn K ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) volume := by
  intro r₀ K M_far
  have hr₀_pos : 0 < r₀ := bandRad_pos hlo
  have hr₀_half : r₀ ≤ 1 / 2 := min_le_left _ _
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hd₁_pos : 0 < d₁ := by linarith
  have hd₂_pos : 0 < d₂ := by linarith
  obtain ⟨_, _, hp1⟩ := velKern2_props ϱ hlo hlt hd₁ t
  obtain ⟨_, _, hp2⟩ := velKern2_props ϱ hlo hlt (hd₁.trans hd12) t
  have hK_eq : K = fun z =>
      ((d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 t z + ϱ.toFun (z.1 / d₁) * K2 t z) -
      ((d₂⁻¹ * deriv ϱ.toFun (z.1 / d₂)) * K1 t z + ϱ.toFun (z.1 / d₂) * K2 t z) :=
    funext fun z => by dsimp only [K]; ring
  have hK_m : Measurable K := by rw [hK_eq]; exact hp1.2.2.1.sub hp2.2.2.1
  have hK_zero : ∀ z : ℝ × ℝ, |z.1| < d₁ / 2 → K z = 0 := fun z hz => by
    have h1a : |z.1 / d₁| < 1 / 2 := by rw [abs_div, abs_of_pos hd₁_pos, div_lt_iff₀ hd₁_pos]; linarith
    have h2a : |z.1 / d₂| < 1 / 2 := by rw [abs_div, abs_of_pos hd₂_pos, div_lt_iff₀ hd₂_pos]; nlinarith
    dsimp only [K]
    rw [hϱ'_lt _ h1a, hϱ'_lt _ h2a, ϱ.one _ h1a.le, ϱ.one _ h2a.le]; ring
  have hK_near : ∀ z : ℝ × ℝ, 0 < rad z → rad z < r₀ → K z = 0 := fun z _ hz => by
    have hz1 : |z.1| ≤ rad z := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
    exact hK_zero z (by linarith)
  let S := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  let Sf := S ∩ {z : ℝ × ℝ | r₀ ≤ rad z}
  let St := S ∩ {z : ℝ × ℝ | d₁ / 2 ≤ |z.1|}
  have hSt_m : MeasurableSet St :=
    (MeasurableSet.univ.prod measurableSet_Icc).inter (measurableSet_le measurable_const measurable_fst.abs)
  have hSt_sub_Sf : St ⊆ Sf := fun z hz => ⟨hz.1, by
    change r₀ ≤ rad z
    have hz1 : |z.1| ≤ rad z := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
    have hz2 : d₁ / 2 ≤ |z.1| := hz.2
    linarith [hr₀_half, hd₁, hhi_pos]⟩
  -- Bound the two parts of `|K z|` separately on `St`!
  -- Part A: `|d⁻¹ ϱ'(z.1/d) * K1 t z|` for any `d ≥ d₁`: supported on `d/2 ≤ |z.1| ≤ d`, where `|K1 t z| ≤ (rad z)⁻¹ ^ (t + 1) ≤ r₀⁻¹ ^ t * (2 / d)`!
  -- Integral over `d/2 ≤ |z.1| ≤ d` (length `d`) and `|z.2| ≤ 2 hi` (length `4 hi`) is `≤ (M_ϱ' / d) * (r₀⁻¹^t * 2 / d) * (d * 4 hi) = 8 * M_ϱ' * hi * r₀⁻¹^t / d ≤ 8 * M_ϱ' * hi * r₀⁻¹^t / d₁`!
  have hpartA : ∀ d : ℝ, d₁ ≤ d →
      let fA : ℝ × ℝ → ℝ := fun z => |d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 t z|
      IntegrableOn fA S volume ∧ ∫ z in S, fA z ≤ 8 * M_ϱ' * hi * r₀⁻¹ ^ t / d₁ := by
    intro d hd
    have hd_pos : 0 < d := by linarith
    let Aset : Set (ℝ × ℝ) := {z : ℝ × ℝ | d / 2 ≤ |z.1| ∧ |z.1| ≤ d} ∩ S
    have hAset_m : MeasurableSet Aset :=
      ((measurableSet_le measurable_const measurable_fst.abs).inter
        (measurableSet_le measurable_fst.abs measurable_const)).inter (MeasurableSet.univ.prod measurableSet_Icc)
    have hAset_vol : (volume Aset).toReal ≤ 4 * hi * d := by
      let B1 : Set ℝ := Icc (d / 2) d ∪ Icc (-d) (-(d / 2))
      have hsub : Aset ⊆ B1 ×ˢ Icc (-(2 * hi)) (2 * hi) := fun z ⟨⟨h1, h2⟩, _, hy⟩ => by
        refine ⟨?_, hy⟩
        rcases le_total 0 z.1 with h | h
        · rw [abs_of_nonneg h] at h1 h2; exact Or.inl ⟨h1, h2⟩
        · rw [abs_of_nonpos h] at h1 h2; exact Or.inr ⟨by linarith, by linarith⟩
      have hvolB : volume (B1 ×ˢ Icc (-(2 * hi)) (2 * hi)) ≤ ENNReal.ofReal (4 * hi * d) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        have hB1 : volume B1 ≤ ENNReal.ofReal d := by
          refine (measure_union_le _ _).trans ?_
          rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        have hI : volume (Icc (-(2 * hi)) (2 * hi)) = ENNReal.ofReal (4 * hi) := by
          rw [Real.volume_Icc]; congr 1; ring
        rw [hI]
        calc volume B1 * ENNReal.ofReal (4 * hi)
            ≤ ENNReal.ofReal d * ENNReal.ofReal (4 * hi) := by gcongr
          _ = ENNReal.ofReal (4 * hi * d) := by rw [← ENNReal.ofReal_mul hd_pos.le]; congr 1; ring
      have hfin : volume (B1 ×ˢ Icc (-(2 * hi)) (2 * hi)) ≠ ⊤ :=
        (lt_of_le_of_lt hvolB ENNReal.ofReal_lt_top).ne
      calc (volume Aset).toReal ≤ (volume (B1 ×ˢ Icc (-(2 * hi)) (2 * hi))).toReal :=
            ENNReal.toReal_mono hfin (measure_mono hsub)
        _ ≤ (ENNReal.ofReal (4 * hi * d)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvolB
        _ = 4 * hi * d := ENNReal.toReal_ofReal (by positivity)
    let C_pt : ℝ := M_ϱ' * r₀⁻¹ ^ t * (2 / d ^ 2)
    have hfA_le : ∀ z ∈ S, |d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 t z| ≤ Aset.indicator (fun _ => C_pt) z := by
      intro z hz
      by_cases hmem : z ∈ Aset
      · rw [Set.indicator_of_mem hmem]
        have hz1 : d / 2 ≤ |z.1| := hmem.1.1
        have hrad_ge : d / 2 ≤ rad z := hz1.trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2]))
        have hz_ne : z ≠ 0 := by intro h0; subst h0; simp at hz1; linarith
        have hrad_ge_r0 : r₀ ≤ rad z := by linarith
        have hK1_le : |K1 t z| ≤ r₀⁻¹ ^ t * (2 / d) := by
          have h1 := abs_K1_le t hz_ne
          have h2 : (rad z)⁻¹ ^ (t + 1) ≤ r₀⁻¹ ^ t * (2 / d) := by
            rw [pow_succ]
            exact mul_le_mul (pow_le_pow_left₀ (inv_nonneg.2 (rad_nonneg z)) (inv_anti₀ hr₀_pos hrad_ge_r0) t)
              (by rw [show (2 : ℝ) / d = (d / 2)⁻¹ by field_simp [hd_pos.ne']]; exact inv_anti₀ (by positivity) hrad_ge)
              (inv_nonneg.2 (rad_nonneg z)) (by positivity)
          exact h1.trans h2
        rw [abs_mul, abs_mul, abs_inv, abs_of_pos hd_pos]
        calc d⁻¹ * |deriv ϱ.toFun (z.1 / d)| * |K1 t z|
            ≤ d⁻¹ * M_ϱ' * (r₀⁻¹ ^ t * (2 / d)) := by
              have h1 := hMϱ' (z.1 / d); gcongr
          _ = C_pt := by dsimp only [C_pt]; field_simp [hd_pos.ne']
      · rw [Set.indicator_of_notMem hmem]
        have hout : |z.1| < d / 2 ∨ d < |z.1| := by
          by_contra h; push Not at h; exact hmem ⟨⟨h.1, h.2⟩, hz⟩
        have h0 : deriv ϱ.toFun (z.1 / d) = 0 := by
          rcases hout with h1 | h2
          · exact hϱ'_lt _ (by rw [abs_div, abs_of_pos hd_pos, div_lt_iff₀ hd_pos]; linarith)
          · exact hϱ'_ge _ (by rw [abs_div, abs_of_pos hd_pos, le_div_iff₀ hd_pos]; linarith)
        rw [h0, mul_zero, zero_mul, abs_zero]
    have hrad_m : Measurable rad :=
      Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
    have hfA_m : Measurable (fun z : ℝ × ℝ => |d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 t z|) := by
      have hK1_m : Measurable (K1 t) := (velKern1_props ϱ hlo hlt hd₁ t).2.1 |> fun _ => by
        -- `K1 t z = (rad z)⁻¹ ^ (t + 1) * Lpoly t z`:
        unfold K1 Lpoly unitDir
        refine (hrad_m.inv.pow_const (t + 1)).mul (Finset.measurable_sum _ fun j _ => measurable_const.mul ?_)
        have hu : Measurable (fun z : ℝ × ℝ => (-(z.2 : ℂ) + Complex.I * (z.1 : ℂ)) / (rad z : ℂ)) :=
          ((Complex.continuous_ofReal.comp continuous_snd).neg.add
            (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).measurable.div
            (Complex.continuous_ofReal.measurable.comp hrad_m)
        exact Complex.continuous_re.measurable.comp
          ((hu.pow_const j).mul ((Complex.continuous_conj.measurable.comp hu).pow_const (t - j)))
      have hd_m : Measurable (fun z : ℝ × ℝ => deriv ϱ.toFun (z.1 / d)) :=
        (ϱ.smooth.continuous_deriv (by simp)).measurable.comp (measurable_fst.div_const d)
      exact ((measurable_const.mul hd_m).mul hK1_m).abs
    have hAset_fin : volume Aset < ⊤ := lt_of_le_of_lt
      (measure_mono (show Aset ⊆ Icc (-d) d ×ˢ Icc (-(2 * hi)) (2 * hi) from fun z ⟨⟨_, h2⟩, _, hy⟩ => ⟨abs_le.1 h2, hy⟩))
      (by rw [Measure.volume_eq_prod, Measure.prod_prod]; exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top)
    have hind_int : IntegrableOn (Aset.indicator (fun _ => C_pt)) S volume := by
      dsimp only [IntegrableOn]
      rw [integrable_indicator_iff hAset_m, IntegrableOn, Measure.restrict_restrict_of_subset inter_subset_right]
      exact integrableOn_const (hs := hAset_fin.ne)
    have hfA_int : IntegrableOn (fun z : ℝ × ℝ => |d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 t z|) S volume := by
      refine hind_int.mono' hfA_m.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz
      rw [Real.norm_eq_abs, abs_abs]; exact hfA_le z hz
    refine ⟨hfA_int, ?_⟩
    calc ∫ z in S, |d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 t z|
        ≤ ∫ z in S, Aset.indicator (fun _ => C_pt) z :=
          setIntegral_mono_on hfA_int hind_int (MeasurableSet.univ.prod measurableSet_Icc) hfA_le
      _ = (volume Aset).toReal * C_pt := by
          rw [setIntegral_indicator hAset_m, inter_eq_self_of_subset_right inter_subset_right,
            setIntegral_const, Measure.real, smul_eq_mul]
      _ ≤ (4 * hi * d) * C_pt := mul_le_mul_of_nonneg_right hAset_vol (by dsimp only [C_pt]; positivity)
      _ = 8 * M_ϱ' * hi * r₀⁻¹ ^ t / d := by dsimp only [C_pt]; field_simp [hd_pos.ne']; ring
      _ ≤ 8 * M_ϱ' * hi * r₀⁻¹ ^ t / d₁ := div_le_div_of_nonneg_left (by positivity) hd₁_pos hd
  -- Part B: `|(ϱ(z.1/d₁) - ϱ(z.1/d₂)) * K2 t z|` supported on `St`, bounded by `2 * (3 t + 1) * r₀⁻¹ ^ t * (rad z)⁻¹ ^ 2`!
  have hfar := integral_inv_rad_sq_tail_far hhi_pos hd₁
  have hpartB_dom : ∀ z ∈ St, |(ϱ.toFun (z.1 / d₁) - ϱ.toFun (z.1 / d₂)) * K2 t z| ≤
      2 * (3 * (t : ℝ) + 1) * r₀⁻¹ ^ t * (rad z)⁻¹ ^ 2 := fun z hz => by
    have hz_ne : z ≠ 0 := by intro h0; have hz2 : d₁ / 2 ≤ |z.1| := hz.2; subst h0; simp at hz2; linarith
    have hϱ_le : |ϱ.toFun (z.1 / d₁) - ϱ.toFun (z.1 / d₂)| ≤ 2 := by
      have h1 := ϱ.range (z.1 / d₁); have h2 := ϱ.range (z.1 / d₂)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hK2_le : |K2 t z| ≤ (3 * (t : ℝ) + 1) * (rad z)⁻¹ ^ (t + 2) := abs_K2_le t hz_ne
    have hrad_ge : r₀ ≤ rad z := (hSt_sub_Sf hz).2
    have hpow : (rad z)⁻¹ ^ (t + 2) ≤ r₀⁻¹ ^ t * (rad z)⁻¹ ^ 2 := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.2 (rad_nonneg z)) (inv_anti₀ hr₀_pos hrad_ge) t) (sq_nonneg _)
    rw [abs_mul]
    calc |ϱ.toFun (z.1 / d₁) - ϱ.toFun (z.1 / d₂)| * |K2 t z|
        ≤ 2 * ((3 * (t : ℝ) + 1) * (rad z)⁻¹ ^ (t + 2)) := mul_le_mul hϱ_le hK2_le (abs_nonneg _) zero_le_two
      _ ≤ 2 * ((3 * (t : ℝ) + 1) * (r₀⁻¹ ^ t * (rad z)⁻¹ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) zero_le_two
      _ = _ := by ring
  have hA1 := hpartA d₁ le_rfl
  have hA2 := hpartA d₂ hd12
  have hA1i : IntegrableOn (fun z : ℝ × ℝ => |d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁) * K1 t z|) S volume := hA1.1
  have hA2i : IntegrableOn (fun z : ℝ × ℝ => |d₂⁻¹ * deriv ϱ.toFun (z.1 / d₂) * K1 t z|) S volume := hA2.1
  have hB_int : IntegrableOn (fun z => St.indicator (fun z => 2 * (3 * (t : ℝ) + 1) * r₀⁻¹ ^ t * (rad z)⁻¹ ^ 2) z) S volume := by
    dsimp only [IntegrableOn]
    rw [integrable_indicator_iff hSt_m, IntegrableOn, Measure.restrict_restrict_of_subset inter_subset_left]
    exact hfar.1.const_mul _
  have hK_dom_S : ∀ z ∈ S, |K z| ≤ |d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁) * K1 t z| +
      |d₂⁻¹ * deriv ϱ.toFun (z.1 / d₂) * K1 t z| +
      St.indicator (fun z => 2 * (3 * (t : ℝ) + 1) * r₀⁻¹ ^ t * (rad z)⁻¹ ^ 2) z := fun z hz => by
    have htri : |K z| ≤ |d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁) * K1 t z| +
        |d₂⁻¹ * deriv ϱ.toFun (z.1 / d₂) * K1 t z| +
        |(ϱ.toFun (z.1 / d₁) - ϱ.toFun (z.1 / d₂)) * K2 t z| := by
      dsimp only [K]
      calc |(d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁) - d₂⁻¹ * deriv ϱ.toFun (z.1 / d₂)) * K1 t z +
            (ϱ.toFun (z.1 / d₁) - ϱ.toFun (z.1 / d₂)) * K2 t z|
          ≤ |(d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁) - d₂⁻¹ * deriv ϱ.toFun (z.1 / d₂)) * K1 t z| +
            |(ϱ.toFun (z.1 / d₁) - ϱ.toFun (z.1 / d₂)) * K2 t z| := abs_add_le _ _
        _ ≤ |d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁) * K1 t z| + |d₂⁻¹ * deriv ϱ.toFun (z.1 / d₂) * K1 t z| +
            |(ϱ.toFun (z.1 / d₁) - ϱ.toFun (z.1 / d₂)) * K2 t z| := by
          rw [sub_mul]; gcongr; exact abs_sub _ _
    refine htri.trans ?_
    gcongr
    by_cases hst : z ∈ St
    · rw [Set.indicator_of_mem hst]; exact hpartB_dom z hst
    · rw [Set.indicator_of_notMem hst]
      have hz1 : |z.1| ≤ d₁ / 2 := le_of_not_ge fun h => hst ⟨hz, h⟩
      have h1 : |z.1 / d₁| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hd₁_pos, div_le_iff₀ hd₁_pos]; linarith
      have h2 : |z.1 / d₂| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hd₂_pos, div_le_iff₀ hd₂_pos]; nlinarith
      rw [ϱ.one _ h1, ϱ.one _ h2, sub_self, zero_mul, abs_zero]
  have hK_S_int : IntegrableOn K S volume := by
    refine ((hA1.1.add hA2.1).add hB_int).mono' hK_m.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz
    rw [Real.norm_eq_abs]; exact hK_dom_S z hz
  have hK_Sf_int : IntegrableOn K Sf volume := hK_S_int.mono_set inter_subset_left
  refine ⟨by dsimp only [M_far]; positivity, hK_m, hK_near, hK_Sf_int, ?_, hK_S_int⟩
  calc ∫ z in Sf, |K z| ≤ ∫ z in S, |K z| :=
        setIntegral_mono_set hK_S_int.abs (Eventually.of_forall fun _ => abs_nonneg _)
          (Eventually.of_forall inter_subset_left)
    _ ≤ ∫ z in S, (|d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁) * K1 t z| +
          |d₂⁻¹ * deriv ϱ.toFun (z.1 / d₂) * K1 t z| +
          St.indicator (fun z => 2 * (3 * (t : ℝ) + 1) * r₀⁻¹ ^ t * (rad z)⁻¹ ^ 2) z) :=
        setIntegral_mono_on hK_S_int.abs ((hA1.1.add hA2.1).add hB_int)
          (MeasurableSet.univ.prod measurableSet_Icc) hK_dom_S
    _ = (∫ z in S, |d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁) * K1 t z|) +
          (∫ z in S, |d₂⁻¹ * deriv ϱ.toFun (z.1 / d₂) * K1 t z|) +
          2 * (3 * (t : ℝ) + 1) * r₀⁻¹ ^ t * ∫ z in St, (rad z)⁻¹ ^ 2 := by
        have hA12i : IntegrableOn (fun z : ℝ × ℝ => |d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁) * K1 t z| +
            |d₂⁻¹ * deriv ϱ.toFun (z.1 / d₂) * K1 t z|) S volume := hA1i.add hA2i
        rw [integral_add hA12i hB_int, integral_add hA1i hA2i]
        have hB_eq : ∫ z in S, St.indicator (fun z => 2 * (3 * (t : ℝ) + 1) * r₀⁻¹ ^ t * (rad z)⁻¹ ^ 2) z =
            2 * (3 * (t : ℝ) + 1) * r₀⁻¹ ^ t * ∫ z in St, (rad z)⁻¹ ^ 2 := by
          rw [setIntegral_indicator hSt_m, inter_eq_self_of_subset_right inter_subset_left, integral_const_mul]
        rw [hB_eq]
    _ ≤ 8 * M_ϱ' * hi * r₀⁻¹ ^ t / d₁ + 8 * M_ϱ' * hi * r₀⁻¹ ^ t / d₁ +
          2 * (3 * (t : ℝ) + 1) * r₀⁻¹ ^ t * (16 * hi / d₁) :=
        add_le_add (add_le_add hA1.2 hA2.2) (mul_le_mul_of_nonneg_left hfar.2 (by positivity))
    _ = M_far := by dsimp only [M_far]; ring

set_option maxHeartbeats 400000 in
/-- **`O(η / d₁)` `H^k` Tail Bound for `velCut(Z + f) - velCut(Z)` (`k ≥ 7`, uniform in `N ≥ N₀`, `4*(hi+1) ≤ d₁ ≤ d₂`):**
Directly applies `MultiVel.multiKernOp_Hm_bound` with `Φ = 0`, `M_K = 0`, and `M_far = O(1 / d₁)`! -/
theorem velCut_tail_sub_Hm (ϱ : GevreyBump) {lo hi N₀ : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀)
    {p : ℝ → ℝ} (hp_cd : ContDiff ℝ ∞ p) (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0)
    (k : ℕ) (hk : 7 ≤ k) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 16 ∧
      ∀ (N d₁ d₂ : ℝ), N₀ ≤ N → 4 * (hi + 1) ≤ d₁ → d₁ ≤ d₂ →
      ∀ (Z f : ℝ × ℝ → ℝ) (δ δ_f η : ℝ),
        0 ≤ δ → δ ≤ ε₀ → 0 ≤ δ_f → δ_f ≤ ε₀ → 0 ≤ η → η ≤ ε₀ →
        ContDiff ℝ (k + 2 : ℕ) Z → (∀ x y : ℝ, Z (x + 2 * π * N, y) = Z (x, y)) →
        (∀ l ≤ k + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l Z q‖ ≤ δ) →
        ContDiff ℝ (2 : ℕ) f → (∀ x y : ℝ, f (x + 2 * π * N, y) = f (x, y)) →
        (∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l f q‖ ≤ δ_f) →
        HmCylJ (2 * π * N) lo hi k k f η →
        HmCylJ (2 * π * N) lo hi k k
          (fun a => (vel1Cut ϱ d₁ hi p (fun q => Z q + f q) a - vel1Cut ϱ d₁ hi p Z a) -
                    (vel1Cut ϱ d₂ hi p (fun q => Z q + f q) a - vel1Cut ϱ d₂ hi p Z a))
          (C * η / d₁) ∧
        HmCylJ (2 * π * N) lo hi k k
          (fun a => (vel2Cut ϱ d₁ hi p (fun q => Z q + f q) a - vel2Cut ϱ d₁ hi p Z a) -
                    (vel2Cut ϱ d₂ hi p (fun q => Z q + f q) a - vel2Cut ϱ d₂ hi p Z a))
          (C * η / d₁) := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  obtain ⟨C_op, R_op, hC_op_pos, hR_op_ge, hOp⟩ := multiKernOp_Hm_bound hlo hlt hN₀ hp_cd hp_zero k hk
  obtain ⟨hϱ'_lt, hϱ'_ge, M_ϱ', hMϱ'_nn, hMϱ'⟩ := gevreyBump_deriv_props ϱ
  have hex_Mp : ∃ Mp ≥ (0 : ℝ), ∀ y : ℝ, |p y| ≤ Mp := by
    obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-hi) hi) hp_cd.continuous.abs.continuousOn
    refine ⟨max M0 0, le_max_right _ _, fun y => ?_⟩
    by_cases hy : y ∈ Icc (-hi) hi
    · have h1 := hM0 y hy; rw [Real.norm_eq_abs, abs_abs] at h1; exact h1.trans (le_max_left _ _)
    · have hnot : |y| ∉ Ioo lo hi := fun h => hy (abs_le.1 h.2.le)
      rw [hp_zero y hnot, abs_zero]; exact le_max_right _ _
  obtain ⟨Mp, hMp_nn, hp_bd⟩ := hex_Mp
  let r₀ : ℝ := bandRad lo
  have hr₀_pos : 0 < r₀ := bandRad_pos hlo
  have hr₀_lt1 : r₀ < 1 := bandRad_lt_one
  have hr₀_inv_gt1 : 1 ≤ r₀⁻¹ := by rw [one_le_inv₀ hr₀_pos]; exact hr₀_lt1.le
  -- Choose `ε₀` so `R_op * r₀⁻¹ * (η + δ) ≤ 1 / 16` AND `δ + δ_f ≤ 1 / 8`:
  let ε₀ : ℝ := min (1 / 16) (1 / (32 * R_op * r₀⁻¹))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hε₀_16 : ε₀ ≤ 1 / 16 := min_le_left _ _
  let C_K : ℝ := 16 * M_ϱ' * hi + 96 * hi + 32 * hi + 1
  have hCK_pos : 0 < C_K := by dsimp only [C_K]; positivity
  -- Summable geometric factor: `∑' n, ((n + 1 : ℝ) ^ 2 * (1 / 16 : ℝ) ^ n) ≤ 8`:
  have hgeom_dom : ∀ n : ℕ, ((n : ℝ) + 1) ^ 2 * (1 / 16 : ℝ) ^ n ≤ 4 * (1 / 2 : ℝ) ^ n := fun n => by
    have hpow : ((n : ℝ) + 1) ^ 2 ≤ 4 * (8 : ℝ) ^ n := by
      induction n with
      | zero => norm_num
      | succ n ih =>
        have h8 : (1 : ℝ) ≤ (8 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        push_cast; rw [pow_succ (8 : ℝ) n]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc ((n : ℝ) + 1) ^ 2 * (1 / 16 : ℝ) ^ n
        ≤ (4 * (8 : ℝ) ^ n) * (1 / 16 : ℝ) ^ n := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = 4 * ((8 : ℝ) * (1 / 16 : ℝ)) ^ n := by rw [mul_pow]; ring
      _ = 4 * (1 / 2 : ℝ) ^ n := by norm_num
  have hgeom_sum : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * (1 / 16 : ℝ) ^ n) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hgeom_dom
      ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left 4)
  have hgeom_le : ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * (1 / 16 : ℝ) ^ n ≤ 8 := by
    calc ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * (1 / 16 : ℝ) ^ n
        ≤ ∑' n : ℕ, 4 * (1 / 2 : ℝ) ^ n :=
          hgeom_sum.tsum_le_tsum hgeom_dom ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left 4)
      _ = 4 * (1 - (1 / 2 : ℝ))⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      _ = 8 := by norm_num
  let C_t : ℝ := (2 * π)⁻¹ * C_op * C_K * R_op
  let C_out : ℝ := 8 * C_t
  have hCt_pos : 0 < C_t := by dsimp only [C_t]; positivity
  have hCout_pos : 0 < C_out := by dsimp only [C_out]; positivity
  refine ⟨C_out, ε₀, hCout_pos, hε₀_pos, hε₀_16, ?_⟩
  intro N d₁ d₂ hN_ge hd₁ hd12 Z f δ δ_f η hδ0 hδ_le hδf0 hδf_le hη0 hη_le
    hZ_cd hZ_per hZ_bd hf_cd hf_per hf_bd hf_hm
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hP_pos : 0 < 2 * π * N := by positivity
  have hd₁_pos : 0 < d₁ := by linarith
  have hd₂_pos : 0 < d₂ := by linarith
  have hηδ_small : R_op * r₀⁻¹ * (η + δ) ≤ 1 / 16 := by
    have h1 : η + δ ≤ 2 * (1 / (32 * R_op * r₀⁻¹)) := by
      linarith [hη_le.trans (min_le_right _ _), hδ_le.trans (min_le_right _ _)]
    calc R_op * r₀⁻¹ * (η + δ) ≤ R_op * r₀⁻¹ * (2 * (1 / (32 * R_op * r₀⁻¹))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 16 := by field_simp; ring
  have hZ_cd2 : ContDiff ℝ (2 : ℕ) Z := hZ_cd.of_le (Nat.cast_le.2 (by omega))
  have hZ_bd2 : ∀ j ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j Z q‖ ≤ δ := fun j hj q => hZ_bd j (by omega) q
  have hSum_bd2 : ∀ j ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j (fun x => Z x + f x) q‖ ≤ δ + δ_f := fun j hj q => by
    change ‖iteratedFDeriv ℝ j (Z + f) q‖ ≤ δ + δ_f
    rw [iteratedFDeriv_add_apply ((hZ_cd2.of_le (Nat.cast_le.2 hj)).contDiffAt) ((hf_cd.of_le (Nat.cast_le.2 hj)).contDiffAt)]
    exact (norm_add_le _ _).trans (add_le_add (hZ_bd2 j hj q) (hf_bd j hj q))
  have hδsum_4 : δ + δ_f ≤ 1 / 4 := by linarith [hδ_le.trans hε₀_16, hδf_le.trans hε₀_16]
  have hδ_4 : δ ≤ 1 / 4 := by linarith [hδ_le.trans hε₀_16]
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  let μ := cylμ (2 * π * N) lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP_pos hlo hlt
  -- Binomial identity: `(x + y)^(n + 1) - x^(n + 1) = ∑ s ∈ range (n + 1), (n+1).choose (s+1) * y^(s+1) * x^(n - s)`:
  have hbin : ∀ (n : ℕ) (x y : ℝ), (x + y) ^ (n + 1) - x ^ (n + 1) =
      ∑ s ∈ Finset.range (n + 1), ((n + 1).choose (s + 1) : ℝ) * y ^ (s + 1) * x ^ (n - s) := fun n x y => by
    rw [add_comm x y, add_pow, Finset.sum_range_succ' (f := fun m => y ^ m * x ^ (n + 1 - m) * ((n + 1).choose m : ℝ))]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun s _ => by rw [Nat.succ_sub_succ]; ring
  -- Generic per-term tail bound for ANY tail kernel `K` satisfying `velKern1_tail_props` / `velKern2_tail_props`:
  have hterm_generic : ∀ (n : ℕ) (K : ℝ × ℝ → ℝ) (M_far : ℝ),
      0 ≤ M_far → M_far ≤ ((n : ℝ) + 1) * C_K * r₀⁻¹ ^ n / d₁ →
      Measurable K →
      (∀ z : ℝ × ℝ, 0 < rad z → rad z < r₀ → K z = 0) →
      IntegrableOn K (S ∩ {z | r₀ ≤ rad z}) volume →
      (∫ z in (S ∩ {z | r₀ ≤ rad z}), |K z|) ≤ M_far →
      IntegrableOn K S volume →
      HmCylJ (2 * π * N) lo hi k k
        (fun a => (2 * π)⁻¹ * ∫ z in S, K z * p (a.2 - z.2) *
          (((Z a + f a) - (Z (a - z) + f (a - z))) ^ (n + 1) - (Z a - Z (a - z)) ^ (n + 1)))
        (C_t * (η / d₁) * (((n : ℝ) + 1) ^ 2 * (1 / 16 : ℝ) ^ n)) := by
    intro n K M_far hMf_nn hMf_le hK_m hK_near hK_Sf_int hK_far_le hK_S_int
    -- Rewrite the pointwise integral as `∑ s ∈ range (n + 1), (2π)⁻¹ * C(n+1, s+1) * multiKernOp hi K p (const f) (n - s) Z a`:
    have hpt_eq : ∀ a : ℝ × ℝ,
        (2 * π)⁻¹ * ∫ z in S, K z * p (a.2 - z.2) *
          (((Z a + f a) - (Z (a - z) + f (a - z))) ^ (n + 1) - (Z a - Z (a - z)) ^ (n + 1)) =
        ∑ s ∈ Finset.range (n + 1), ((2 * π)⁻¹ * ((n + 1).choose (s + 1) : ℝ)) *
          multiKernOp hi K p (fun _ : Fin (s + 1) => f) (n - s) Z a := by
      intro a
      have harg : ∀ z : ℝ × ℝ,
          K z * p (a.2 - z.2) * (((Z a + f a) - (Z (a - z) + f (a - z))) ^ (n + 1) - (Z a - Z (a - z)) ^ (n + 1)) =
          ∑ s ∈ Finset.range (n + 1), ((n + 1).choose (s + 1) : ℝ) *
            (K z * p (a.2 - z.2) * (∏ _r : Fin (s + 1), (f a - f (a - z))) * (Z a - Z (a - z)) ^ (n - s)) := fun z => by
        rw [show (Z a + f a) - (Z (a - z) + f (a - z)) = (Z a - Z (a - z)) + (f a - f (a - z)) by ring,
          hbin n (Z a - Z (a - z)) (f a - f (a - z)), Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
      have hint_s : ∀ s ∈ Finset.range (n + 1), IntegrableOn (fun z : ℝ × ℝ =>
          ((n + 1).choose (s + 1) : ℝ) *
            (K z * p (a.2 - z.2) * (∏ _r : Fin (s + 1), (f a - f (a - z))) * (Z a - Z (a - z)) ^ (n - s))) S volume := by
        intro s _
        have hm : Measurable (fun z : ℝ × ℝ => ((n + 1).choose (s + 1) : ℝ) *
            (K z * p (a.2 - z.2) * (∏ _r : Fin (s + 1), (f a - f (a - z))) * (Z a - Z (a - z)) ^ (n - s))) := by
          have hm1 : Measurable (fun z : ℝ × ℝ => p (a.2 - z.2)) :=
            hp_cd.continuous.measurable.comp (measurable_const.sub measurable_snd)
          have hm2 : Measurable (fun z : ℝ × ℝ => ∏ _r : Fin (s + 1), (f a - f (a - z))) :=
            Finset.measurable_prod Finset.univ fun _ _ =>
              measurable_const.sub (hf_cd.continuous.measurable.comp (measurable_const.sub measurable_id))
          have hm3 : Measurable (fun z : ℝ × ℝ => (Z a - Z (a - z)) ^ (n - s)) :=
            (measurable_const.sub (hZ_cd2.continuous.measurable.comp (measurable_const.sub measurable_id))).pow_const (n - s)
          exact measurable_const.mul (((hK_m.mul hm1).mul hm2).mul hm3)
        let B_s : ℝ := ((n + 1).choose (s + 1) : ℝ) * Mp * (2 * δ_f) ^ (s + 1) * (2 * δ) ^ (n - s)
        refine (hK_S_int.abs.const_mul B_s).mono' hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, Finset.prod_const, Finset.card_univ, Fintype.card_fin, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_pow, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
        have hf_d : |f a - f (a - z)| ≤ 2 * δ_f := by
          have h1 : |f a| ≤ δ_f := by simpa [norm_iteratedFDeriv_zero] using hf_bd 0 (by omega) a
          have h2 : |f (a - z)| ≤ δ_f := by simpa [norm_iteratedFDeriv_zero] using hf_bd 0 (by omega) (a - z)
          exact (abs_sub _ _).trans (by linarith)
        have hZ_d : |Z a - Z (a - z)| ≤ 2 * δ := by
          have h1 : |Z a| ≤ δ := by simpa [norm_iteratedFDeriv_zero] using hZ_bd2 0 (by omega) a
          have h2 : |Z (a - z)| ≤ δ := by simpa [norm_iteratedFDeriv_zero] using hZ_bd2 0 (by omega) (a - z)
          exact (abs_sub _ _).trans (by linarith)
        calc ((n + 1).choose (s + 1) : ℝ) * (|K z| * |p (a.2 - z.2)| * |f a - f (a - z)| ^ (s + 1) * |Z a - Z (a - z)| ^ (n - s))
            ≤ ((n + 1).choose (s + 1) : ℝ) * (|K z| * Mp * (2 * δ_f) ^ (s + 1) * (2 * δ) ^ (n - s)) := by
              have h3 := hp_bd (a.2 - z.2)
              have hp1 := pow_le_pow_left₀ (abs_nonneg _) hf_d (s + 1)
              have hp2 := pow_le_pow_left₀ (abs_nonneg _) hZ_d (n - s)
              gcongr
          _ = B_s * |K z| := by dsimp only [B_s]; ring
      simp_rw [harg]
      rw [integral_finset_sum_aux _ hint_s, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [integral_const_mul]; dsimp only [multiKernOp]; ring
    simp_rw [hpt_eq]
    have hs_hm : ∀ s ∈ Finset.range (n + 1),
        HmCylJ (2 * π * N) lo hi k k
          (fun a => ((2 * π)⁻¹ * ((n + 1).choose (s + 1) : ℝ)) *
            multiKernOp hi K p (fun _ : Fin (s + 1) => f) (n - s) Z a)
          (((2 * π)⁻¹ * ((n + 1).choose (s + 1) : ℝ)) *
            (C_op * M_far * R_op ^ (n + 1) * η ^ (s + 1) * δ ^ (n - s))) := by
      intro s hs
      have hs_le : s ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
      have hst : (s + 1) + (n - s) = n + 1 := by omega
      have hraw := hOp N hN_ge (s + 1) (n - s) (by omega) K (fun _ => 0) 0 M_far le_rfl hMf_nn
        hK_m measurable_const (fun _ => by simp) (fun _ => by simp) (fun _ _ => rfl)
        (fun z hz1 hz2 => by simp [hK_near z hz1 hz2]) hK_Sf_int hK_far_le
        (fun _ : Fin (s + 1) => f) (fun _ => η) (fun _ => hη0)
        (fun _ => hf_cd.continuous.continuousOn) (fun _ x y => hf_per x y) (fun _ => hf_hm)
        Z δ hδ0 hZ_cd hZ_per hZ_bd
      simp only [zero_add, hst, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hraw
      have hc := HmCylJ_const_mul hP_pos hlo hlt k k ((2 * π)⁻¹ * ((n + 1).choose (s + 1) : ℝ))
        (by positivity) hraw
      rwa [abs_of_nonneg (by positivity)] at hc
    have hsum := HmCylJ_finset_sum hP_pos hlo hlt k k (Finset.range (n + 1)) _ _ (fun _ _ => by positivity) hs_hm
    refine HmCylJ_mono_A (Finset.sum_nonneg fun _ _ => by positivity) ?_ hsum
    -- Sum `∑_{s=0}^n C(n+1, s+1) η^{s+1} δ^{n-s} = ((η + δ)^{n+1} - δ^{n+1}) ≤ (n + 1) * η * (η + δ)^n`:
    have hbin_le : ∑ s ∈ Finset.range (n + 1), ((n + 1).choose (s + 1) : ℝ) * η ^ (s + 1) * δ ^ (n - s) ≤
        ((n : ℝ) + 1) * η * (η + δ) ^ n := by
      have heq := (hbin n δ η).symm
      rw [add_comm δ η] at heq
      rw [heq]
      -- `(η + δ)^(n+1) - δ^(n+1) = η * ∑_{j=0}^n (η + δ)^j * δ^(n - j) ≤ η * (n + 1) * (η + δ)^n`:
      have htele : (η + δ) ^ (n + 1) - δ ^ (n + 1) =
          η * ∑ j ∈ Finset.range (n + 1), (η + δ) ^ j * δ ^ (n - j) := by
        have h := geom_sum₂_mul (η + δ) δ (n + 1)
        rw [show η + δ - δ = η by ring] at h
        rw [← h, mul_comm]; congr 1
      rw [htele]
      have hterm_le : ∀ j ∈ Finset.range (n + 1), (η + δ) ^ j * δ ^ (n - j) ≤ (η + δ) ^ n := fun j hj => by
        have hj_le : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        calc (η + δ) ^ j * δ ^ (n - j) ≤ (η + δ) ^ j * (η + δ) ^ (n - j) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0 (by linarith) _) (by positivity)
          _ = (η + δ) ^ n := by rw [← pow_add, Nat.add_sub_of_le hj_le]
      calc η * ∑ j ∈ Finset.range (n + 1), (η + δ) ^ j * δ ^ (n - j)
          ≤ η * ∑ _j ∈ Finset.range (n + 1), (η + δ) ^ n :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) hη0
        _ = ((n : ℝ) + 1) * η * (η + δ) ^ n := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hsum_eq : ∑ s ∈ Finset.range (n + 1),
        ((2 * π)⁻¹ * ((n + 1).choose (s + 1) : ℝ)) * (C_op * M_far * R_op ^ (n + 1) * η ^ (s + 1) * δ ^ (n - s)) =
        (2 * π)⁻¹ * C_op * M_far * R_op ^ (n + 1) *
          ∑ s ∈ Finset.range (n + 1), ((n + 1).choose (s + 1) : ℝ) * η ^ (s + 1) * δ ^ (n - s) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    rw [hsum_eq]
    have hpow : (r₀⁻¹ ^ n * R_op ^ n) * (η + δ) ^ n ≤ (1 / 16 : ℝ) ^ n := by
      rw [← mul_pow, ← mul_pow, mul_comm r₀⁻¹ R_op]
      exact pow_le_pow_left₀ (by positivity) hηδ_small n
    calc (2 * π)⁻¹ * C_op * M_far * R_op ^ (n + 1) *
          ∑ s ∈ Finset.range (n + 1), ((n + 1).choose (s + 1) : ℝ) * η ^ (s + 1) * δ ^ (n - s)
        ≤ (2 * π)⁻¹ * C_op * (((n : ℝ) + 1) * C_K * r₀⁻¹ ^ n / d₁) * R_op ^ (n + 1) *
          (((n : ℝ) + 1) * η * (η + δ) ^ n) := by gcongr
      _ = C_t * (η / d₁) * ((n : ℝ) + 1) ^ 2 * ((r₀⁻¹ ^ n * R_op ^ n) * (η + δ) ^ n) := by
          dsimp only [C_t]; rw [pow_succ]; ring
      _ ≤ C_t * (η / d₁) * ((n : ℝ) + 1) ^ 2 * (1 / 16 : ℝ) ^ n := by gcongr
      _ = C_t * (η / d₁) * (((n : ℝ) + 1) ^ 2 * (1 / 16 : ℝ) ^ n) := by ring
  -- Helper: `HmCylJ_tsum` application from per-term bounds `Bn n = C_t * (η / d₁) * ((n + 1)² * (1/16)^n)`:
  have htsum_hm : ∀ (fn : ℕ → ℝ × ℝ → ℝ),
      (∀ n, HmCylJ (2 * π * N) lo hi k k (fn n) (C_t * (η / d₁) * (((n : ℝ) + 1) ^ 2 * (1 / 16 : ℝ) ^ n))) →
      HmCylJ (2 * π * N) lo hi k k (fun a => ∑' n : ℕ, fn n a) (C_out * η / d₁) := fun fn hfn => by
    let Bn : ℕ → ℝ := fun n => C_t * (η / d₁) * (((n : ℝ) + 1) ^ 2 * (1 / 16 : ℝ) ^ n)
    have hBn_nn : ∀ n, 0 ≤ Bn n := fun n => by dsimp only [Bn]; positivity
    have hBn_sum : Summable Bn := hgeom_sum.mul_left _
    have hBn_le : ∑' n, Bn n ≤ C_out * η / d₁ := by
      dsimp only [Bn, C_out]
      rw [tsum_mul_left, show 8 * C_t * η / d₁ = C_t * (η / d₁) * 8 by ring]
      exact mul_le_mul_of_nonneg_left hgeom_le (by positivity)
    have hL1_sum : Summable fun n => ∫ q, |fn n q| ∂μ := by
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => abs_nonneg _)
        (fun n => (hfn n).integral_abs_le hP_pos hlo hlt (hBn_nn n))
        (hBn_sum.mul_left (√(2 * π * N * (2 * (hi - lo)))))
    exact HmCylJ_tsum hP_pos hlo hlt k k hBn_nn hBn_sum hBn_le hfn hL1_sum
  -- Summability + integrability of `velTerm1` / `velTerm2` via `SmoothVel.integrable_strip_env`:
  let R_env : ℝ := max 1 (2 * hi)
  let env : ℝ × ℝ → ℝ := fun z =>
    if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹
  have henv_intS : IntegrableOn env S volume :=
    (SmoothVel.integrable_strip_env (R := R_env) (le_max_left _ _)).1.mono_set
      (Set.prod_mono Subset.rfl (Icc_subset_Icc (neg_le_neg (le_max_right 1 (2 * hi))) (le_max_right 1 (2 * hi))))
  have hae0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) :=
    ae_restrict_of_ae (by
      have h0 : volume ({(0, 0)} : Set (ℝ × ℝ)) = 0 := measure_singleton _
      exact mem_ae_iff.2 (by simp [Set.compl_ofPred, h0]))
  have hZ_diff : ∀ a z : ℝ × ℝ, |Z a - Z (a - z)| ≤ (1 / 8 : ℝ) * min 1 (rad z) := fun a z => by
    have h := norm_iteratedFDeriv_diff_le (m := 0) hδ0 hZ_cd2 hZ_bd2 z (j := 0) (Nat.zero_le _) a
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith [hδ_le.trans hε₀_16]) (le_min zero_le_one (rad_nonneg z)))
  have hf_diff : ∀ a z : ℝ × ℝ, |f a - f (a - z)| ≤ (1 / 8 : ℝ) * min 1 (rad z) := fun a z => by
    have h := norm_iteratedFDeriv_diff_le (m := 0) hδf0 hf_cd hf_bd z (j := 0) (Nat.zero_le _) a
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith [hδf_le.trans hε₀_16]) (le_min zero_le_one (rad_nonneg z)))
  have hZf_diff : ∀ a z : ℝ × ℝ, |(Z a + f a) - (Z (a - z) + f (a - z))| ≤ (1 / 4 : ℝ) * min 1 (rad z) := fun a z => by
    rw [show (Z a + f a) - (Z (a - z) + f (a - z)) = (Z a - Z (a - z)) + (f a - f (a - z)) by ring]
    exact (abs_add_le _ _).trans ((add_le_add (hZ_diff a z) (hf_diff a z)).trans_eq (by ring))
  have hZ_diff4 : ∀ a z : ℝ × ℝ, |Z a - Z (a - z)| ≤ (1 / 4 : ℝ) * min 1 (rad z) := fun a z =>
    (hZ_diff a z).trans (mul_le_mul_of_nonneg_right (by norm_num) (le_min zero_le_one (rad_nonneg z)))
  -- Helper: `(rad z)⁻¹ ^ (n + 2) * min 1 (rad z) ^ (n + 1) ≤ env z` for `z ≠ 0`:
  have hrad_env : ∀ (n : ℕ) (z : ℝ × ℝ), z ≠ 0 →
      (rad z)⁻¹ ^ (n + 2) * min 1 (rad z) ^ (n + 1) ≤ env z := fun n z hne => by
    have hr_pos : 0 < rad z := rad_pos hne
    dsimp only [env]
    by_cases h1 : rad z ≤ 1
    · simp only [h1, ↓reduceIte, min_eq_right h1]
      rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ hr_pos.ne', one_pow, mul_one]
    · push Not at h1
      simp only [not_le.2 h1, ↓reduceIte, min_eq_left h1.le, one_pow, mul_one]
      have hinv_le1 : (rad z)⁻¹ ≤ 1 := (inv_le_one₀ hr_pos).2 h1.le
      have hpow_le2 : (rad z)⁻¹ ^ (n + 2) ≤ (rad z)⁻¹ ^ 2 := by
        rw [pow_add]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (inv_nonneg.2 hr_pos.le) hinv_le1)
      by_cases h2 : |z.1| ≤ 1
      · simp only [h2, ↓reduceIte]; exact pow_le_one₀ (inv_nonneg.2 hr_pos.le) hinv_le1
      · push Not at h2
        simp only [not_le.2 h2, ↓reduceIte]
        have hz1_pos : 0 < |z.1| := lt_trans zero_lt_one h2
        have hrad_ge : |z.1| ≤ rad z := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
        calc (rad z)⁻¹ ^ (n + 2) ≤ (rad z)⁻¹ ^ 2 := hpow_le2
          _ ≤ (|z.1|)⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 hr_pos.le) (inv_anti₀ hz1_pos hrad_ge) 2
          _ = (|z.1| ^ 2)⁻¹ := inv_pow _ 2
  -- Clean `z ∈ S` integrability and summability for `velTerm1` and `velTerm2`:
  have hterm1_props : ∀ (d : ℝ) (Y : ℝ × ℝ → ℝ), 4 * (hi + 1) ≤ d → ContDiff ℝ (2 : ℕ) Y →
      (∀ a z, |Y a - Y (a - z)| ≤ (1 / 4 : ℝ) * min 1 (rad z)) →
      ∀ (a : ℝ × ℝ),
        (∀ n, IntegrableOn (fun z : ℝ × ℝ => ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)) S volume) ∧
        Summable (fun n : ℕ => velTerm1 hi (fun u => ϱ.toFun (u / d)) p Y n a) := by
    intro d Y hd hY hYd a
    have hdom_n : ∀ n : ℕ, IntegrableOn (fun z : ℝ × ℝ => ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)) S volume ∧
        |velTerm1 hi (fun u => ϱ.toFun (u / d)) p Y n a| ≤ ((2 * π)⁻¹ * Mp * ∫ z in S, env z) * (1 / 4 : ℝ) ^ (n + 1) := by
      intro n
      have hK := velKern1_props ϱ hlo hlt hd n
      have hm : Measurable (fun z : ℝ × ℝ => ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)) :=
        ((hK.2.1.mul (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
          ((continuous_const.sub (hY.continuous.comp (continuous_const.sub continuous_id))).pow _).measurable)
      have hdom : ∀ z : ℝ × ℝ, z ≠ 0 →
          ‖ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)‖ ≤
          (Mp * (1 / 4 : ℝ) ^ (n + 1)) * env z := fun z hne => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (ϱ.range _).1, abs_pow]
        have hp := pow_le_pow_left₀ (abs_nonneg _) (hYd a z) (n + 1); rw [mul_pow] at hp
        calc ϱ.toFun (z.1 / d) * |K1 (n + 1) z| * |p (a.2 - z.2)| * |Y a - Y (a - z)| ^ (n + 1)
            ≤ 1 * (rad z)⁻¹ ^ (n + 2) * Mp * ((1 / 4 : ℝ) ^ (n + 1) * min 1 (rad z) ^ (n + 1)) := by
              have h1 := (ϱ.range (z.1 / d)).2; have h1' := (ϱ.range (z.1 / d)).1
              have h2 := abs_K1_le (n + 1) hne; have h3 := hp_bd (a.2 - z.2)
              have hr := rad_nonneg z; gcongr
          _ = (Mp * (1 / 4 : ℝ) ^ (n + 1)) * ((rad z)⁻¹ ^ (n + 2) * min 1 (rad z) ^ (n + 1)) := by ring
          _ ≤ (Mp * (1 / 4 : ℝ) ^ (n + 1)) * env z := mul_le_mul_of_nonneg_left (hrad_env n z hne) (by positivity)
      have hint := (henv_intS.const_mul (Mp * (1 / 4 : ℝ) ^ (n + 1))).mono' hm.aestronglyMeasurable (hae0.mono hdom)
      refine ⟨hint, ?_⟩
      dsimp only [velTerm1]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
      calc (2 * π)⁻¹ * |∫ z in S, ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)|
          ≤ (2 * π)⁻¹ * ∫ z in S, ‖ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
        _ ≤ (2 * π)⁻¹ * ∫ z in S, (Mp * (1 / 4 : ℝ) ^ (n + 1)) * env z :=
            mul_le_mul_of_nonneg_left (integral_mono_ae hint.norm (henv_intS.const_mul _) (hae0.mono hdom)) (by positivity)
        _ = ((2 * π)⁻¹ * Mp * ∫ z in S, env z) * (1 / 4 : ℝ) ^ (n + 1) := by rw [integral_const_mul]; ring
    exact ⟨fun n => (hdom_n n).1, Summable.of_norm_bounded
      (g := fun n : ℕ => ((2 * π)⁻¹ * Mp * ∫ z in S, env z) * (1 / 4 : ℝ) ^ (n + 1))
      (((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective (fun _ _ h => Nat.succ.inj h)).mul_left _)
      fun n => by rw [Real.norm_eq_abs]; exact (hdom_n n).2⟩
  have hterm2_props : ∀ (d : ℝ) (Y : ℝ × ℝ → ℝ), 4 * (hi + 1) ≤ d → ContDiff ℝ (2 : ℕ) Y →
      (∀ a z, |Y a - Y (a - z)| ≤ (1 / 4 : ℝ) * min 1 (rad z)) →
      ∀ (a : ℝ × ℝ),
        (∀ n, IntegrableOn (fun z : ℝ × ℝ => ((d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
          p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)) S volume) ∧
        Summable (fun n : ℕ => velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p Y n a) := by
    intro d Y hd hY hYd a
    have hd_pos : 0 < d := by linarith
    have hdom_n : ∀ n : ℕ, IntegrableOn (fun z : ℝ × ℝ => ((d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
          p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)) S volume ∧
        |velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p Y n a| ≤
          ((2 * π)⁻¹ * Mp * (2 * M_ϱ' + 3) * ∫ z in S, env z) * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ (n + 1)) := by
      intro n
      obtain ⟨_, _, hK⟩ := velKern2_props ϱ hlo hlt hd n
      have hm : Measurable (fun z : ℝ × ℝ => ((d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
          p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)) :=
        ((hK.2.2.1.mul (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
          ((continuous_const.sub (hY.continuous.comp (continuous_const.sub continuous_id))).pow _).measurable)
      have hdom : ∀ z ∈ S, z ≠ 0 →
          ‖((d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
            p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)‖ ≤
          (Mp * ((n : ℝ) + 1) * (2 * M_ϱ' + 3) * (1 / 4 : ℝ) ^ (n + 1)) * env z := fun z hz hne => by
        have hr_pos : 0 < rad z := rad_pos hne
        have henv_nn : 0 ≤ env z := by dsimp only [env]; split_ifs <;> positivity
        have hK_le : |(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * min 1 (rad z) ^ (n + 1) ≤
            ((n : ℝ) + 1) * (2 * M_ϱ' + 3) * env z := by
          have ht2 : |ϱ.toFun (z.1 / d) * K2 n z| * min 1 (rad z) ^ (n + 1) ≤ (3 * ((n : ℝ) + 1)) * env z := by
            rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
            calc ϱ.toFun (z.1 / d) * |K2 n z| * min 1 (rad z) ^ (n + 1)
                ≤ 1 * ((3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) * min 1 (rad z) ^ (n + 1) := by
                  have h1 := (ϱ.range (z.1 / d)).2; have h1' := (ϱ.range (z.1 / d)).1
                  have h2 := abs_K2_le n hne; have hmn : 0 ≤ min 1 (rad z) ^ (n + 1) := pow_nonneg (le_min zero_le_one hr_pos.le) _
                  gcongr
              _ ≤ 3 * ((n : ℝ) + 1) * env z := by
                  have hle1 := hrad_env n z hne
                  have h3le : 3 * (n : ℝ) + 1 ≤ 3 * ((n : ℝ) + 1) := by linarith
                  calc 1 * ((3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) * min 1 (rad z) ^ (n + 1)
                      = (3 * (n : ℝ) + 1) * ((rad z)⁻¹ ^ (n + 2) * min 1 (rad z) ^ (n + 1)) := by ring
                    _ ≤ 3 * ((n : ℝ) + 1) * env z := mul_le_mul h3le hle1 (by positivity) (by positivity)
          have ht1 : |(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z| * min 1 (rad z) ^ (n + 1) ≤ 2 * M_ϱ' * env z := by
            by_cases hin : d / 2 ≤ |z.1| ∧ |z.1| ≤ d
            · have hrad_ge : d / 2 ≤ rad z := hin.1.trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2]))
              have hz2 : |z.2| ≤ 2 * hi := abs_le.2 hz.2
              have hrad_le : rad z ≤ 2 * d := by
                unfold rad; rw [Real.sqrt_le_left (by positivity)]
                have h1 : z.1 ^ 2 ≤ d ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hin.2 2
                have h2 : z.2 ^ 2 ≤ (2 * hi) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz2 2
                nlinarith
              have hd_inv : d⁻¹ ≤ 2 * (rad z)⁻¹ := by
                rw [show 2 * (rad z)⁻¹ = (rad z / 2)⁻¹ by field_simp [hr_pos.ne']]
                exact inv_anti₀ (by positivity) (by linarith)
              rw [abs_mul, abs_mul, abs_inv, abs_of_pos hd_pos]
              calc d⁻¹ * |deriv ϱ.toFun (z.1 / d)| * |K1 n z| * min 1 (rad z) ^ (n + 1)
                  ≤ (2 * (rad z)⁻¹) * M_ϱ' * (rad z)⁻¹ ^ (n + 1) * min 1 (rad z) ^ (n + 1) := by
                    have h1 := hMϱ' (z.1 / d); have h2 := abs_K1_le n hne
                    have hmn : 0 ≤ min 1 (rad z) ^ (n + 1) := pow_nonneg (le_min zero_le_one hr_pos.le) _
                    gcongr
                _ = 2 * M_ϱ' * ((rad z)⁻¹ ^ (n + 2) * min 1 (rad z) ^ (n + 1)) := by rw [pow_succ']; ring
                _ ≤ 2 * M_ϱ' * env z := mul_le_mul_of_nonneg_left (hrad_env n z hne) (by positivity)
            · have h0 : deriv ϱ.toFun (z.1 / d) = 0 := by
                have hout : |z.1| < d / 2 ∨ d < |z.1| := by by_contra h; push Not at h; exact hin ⟨h.1, h.2⟩
                rcases hout with h1 | h2
                · exact hϱ'_lt _ (by rw [abs_div, abs_of_pos hd_pos, div_lt_iff₀ hd_pos]; linarith)
                · exact hϱ'_ge _ (by rw [abs_div, abs_of_pos hd_pos, le_div_iff₀ hd_pos]; linarith)
              rw [h0, mul_zero, zero_mul, abs_zero, zero_mul]; positivity
          calc |(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * min 1 (rad z) ^ (n + 1)
              ≤ (|(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z| + |ϱ.toFun (z.1 / d) * K2 n z|) * min 1 (rad z) ^ (n + 1) :=
                mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg (le_min zero_le_one hr_pos.le) _)
            _ = |(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z| * min 1 (rad z) ^ (n + 1) +
                |ϱ.toFun (z.1 / d) * K2 n z| * min 1 (rad z) ^ (n + 1) := add_mul _ _ _
            _ ≤ 2 * M_ϱ' * env z + 3 * ((n : ℝ) + 1) * env z := add_le_add ht1 ht2
            _ ≤ ((n : ℝ) + 1) * (2 * M_ϱ' + 3) * env z := by
                have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
                nlinarith [mul_nonneg hMϱ'_nn henv_nn]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
        have hp := pow_le_pow_left₀ (abs_nonneg _) (hYd a z) (n + 1); rw [mul_pow] at hp
        calc |(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * |p (a.2 - z.2)| * |Y a - Y (a - z)| ^ (n + 1)
            ≤ |(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * Mp * ((1 / 4 : ℝ) ^ (n + 1) * min 1 (rad z) ^ (n + 1)) := by
              have h3 := hp_bd (a.2 - z.2); gcongr
          _ = (Mp * (1 / 4 : ℝ) ^ (n + 1)) * (|(d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| * min 1 (rad z) ^ (n + 1)) := by ring
          _ ≤ (Mp * (1 / 4 : ℝ) ^ (n + 1)) * (((n : ℝ) + 1) * (2 * M_ϱ' + 3) * env z) := mul_le_mul_of_nonneg_left hK_le (by positivity)
          _ = (Mp * ((n : ℝ) + 1) * (2 * M_ϱ' + 3) * (1 / 4 : ℝ) ^ (n + 1)) * env z := by ring
      have hae_dom : ∀ᵐ z ∂(volume.restrict S),
          ‖((d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
            p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)‖ ≤
          (Mp * ((n : ℝ) + 1) * (2 * M_ϱ' + 3) * (1 / 4 : ℝ) ^ (n + 1)) * env z := by
        filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc), hae0] with z hz hne
        exact hdom z hz hne
      have hint := (henv_intS.const_mul (Mp * ((n : ℝ) + 1) * (2 * M_ϱ' + 3) * (1 / 4 : ℝ) ^ (n + 1))).mono'
        hm.aestronglyMeasurable hae_dom
      refine ⟨hint, ?_⟩
      dsimp only [velTerm2]
      have hinv_n : ((n : ℝ) + 1)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
        abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)]
      calc (2 * π)⁻¹ * ((n : ℝ) + 1)⁻¹ * |∫ z in S, ((d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
            p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)|
          ≤ (2 * π)⁻¹ * 1 * ∫ z in S, ‖((d⁻¹ * deriv ϱ.toFun (z.1 / d)) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
            p (a.2 - z.2) * (Y a - Y (a - z)) ^ (n + 1)‖ := by
            gcongr; exact norm_integral_le_integral_norm _
        _ ≤ (2 * π)⁻¹ * ∫ z in S, (Mp * ((n : ℝ) + 1) * (2 * M_ϱ' + 3) * (1 / 4 : ℝ) ^ (n + 1)) * env z := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left (integral_mono_ae hint.norm (henv_intS.const_mul _) hae_dom) (by positivity)
        _ = ((2 * π)⁻¹ * Mp * (2 * M_ϱ' + 3) * ∫ z in S, env z) * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ (n + 1)) := by
            rw [integral_const_mul]; ring
    have hsum_lin : Summable (fun n : ℕ => ((n : ℝ) + 1) * (1 / 4 : ℝ) ^ (n + 1)) := by
      have h1 : ∀ n : ℕ, ((n : ℝ) + 1) * (1 / 4 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n := fun n => by
        have hle : (n : ℝ) + 1 ≤ 4 * (2 : ℝ) ^ n := by
          induction n with
          | zero => norm_num
          | succ n ih => have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two; push_cast; rw [pow_succ]; nlinarith
        calc ((n : ℝ) + 1) * (1 / 4 : ℝ) ^ (n + 1)
            ≤ (4 * (2 : ℝ) ^ n) * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n) := by rw [pow_succ']; gcongr
          _ = ((2 : ℝ) * (1 / 4 : ℝ)) ^ n := by rw [mul_pow]; ring
          _ = (1 / 2 : ℝ) ^ n := by norm_num
      exact Summable.of_nonneg_of_le (fun _ => by positivity) h1 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    exact ⟨fun n => (hdom_n n).1, Summable.of_norm_bounded
      (g := fun n : ℕ => ((2 * π)⁻¹ * Mp * (2 * M_ϱ' + 3) * ∫ z in S, env z) * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ (n + 1)))
      (hsum_lin.mul_left _) fun n => by rw [Real.norm_eq_abs]; exact (hdom_n n).2⟩
  -- Assemble `vel1Cut` and `vel2Cut` tail bounds via `htsum_hm`!
  constructor
  · have hrew : (fun a => (vel1Cut ϱ d₁ hi p (fun q => Z q + f q) a - vel1Cut ϱ d₁ hi p Z a) -
        (vel1Cut ϱ d₂ hi p (fun q => Z q + f q) a - vel1Cut ϱ d₂ hi p Z a)) =
        fun a => ∑' n : ℕ, (2 * π)⁻¹ * ∫ z in S,
          ((ϱ.toFun (z.1 / d₁) - ϱ.toFun (z.1 / d₂)) * K1 (n + 1) z) * p (a.2 - z.2) *
            (((Z a + f a) - (Z (a - z) + f (a - z))) ^ (n + 1) - (Z a - Z (a - z)) ^ (n + 1)) := by
      funext a
      have hs1_Zf := hterm1_props d₁ (fun q => Z q + f q) hd₁ (hZ_cd2.add hf_cd) hZf_diff a
      have hs1_Z := hterm1_props d₁ Z hd₁ hZ_cd2 hZ_diff4 a
      have hs2_Zf := hterm1_props d₂ (fun q => Z q + f q) (hd₁.trans hd12) (hZ_cd2.add hf_cd) hZf_diff a
      have hs2_Z := hterm1_props d₂ Z (hd₁.trans hd12) hZ_cd2 hZ_diff4 a
      dsimp only [vel1Cut]
      rw [← hs1_Zf.2.tsum_sub hs1_Z.2, ← hs2_Zf.2.tsum_sub hs2_Z.2, ← (hs1_Zf.2.sub hs1_Z.2).tsum_sub (hs2_Zf.2.sub hs2_Z.2)]
      refine tsum_congr fun n => ?_
      dsimp only [velTerm1]
      have hsub1 : IntegrableOn (fun z => ϱ.toFun (z.1 / d₁) * K1 (n + 1) z * p (a.2 - z.2) *
          (Z a + f a - (Z (a - z) + f (a - z))) ^ (n + 1) -
          ϱ.toFun (z.1 / d₁) * K1 (n + 1) z * p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)) S volume :=
        (hs1_Zf.1 n).sub (hs1_Z.1 n)
      have hsub2 : IntegrableOn (fun z => ϱ.toFun (z.1 / d₂) * K1 (n + 1) z * p (a.2 - z.2) *
          (Z a + f a - (Z (a - z) + f (a - z))) ^ (n + 1) -
          ϱ.toFun (z.1 / d₂) * K1 (n + 1) z * p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)) S volume :=
        (hs2_Zf.1 n).sub (hs2_Z.1 n)
      rw [← mul_sub, ← mul_sub, ← mul_sub, ← integral_sub (hs1_Zf.1 n) (hs1_Z.1 n),
        ← integral_sub (hs2_Zf.1 n) (hs2_Z.1 n), ← integral_sub hsub1 hsub2]
      congr 1; refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => by ring
    rw [hrew]
    refine htsum_hm _ fun n => ?_
    have hK := velKern1_tail_props ϱ hlo hlt hd₁ hd12 n
    have hMf_le : 32 * hi * r₀⁻¹ ^ n / d₁ ≤ ((n : ℝ) + 1) * C_K * r₀⁻¹ ^ n / d₁ := by
      have h1 : 32 * hi ≤ ((n : ℝ) + 1) * C_K := by
        have hle1 : 32 * hi ≤ C_K := by dsimp only [C_K]; linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hMϱ'_nn) hhi_pos.le]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith
      gcongr
    exact hterm_generic n _ _ hK.1 hMf_le hK.2.1 hK.2.2.1 hK.2.2.2.1 hK.2.2.2.2.1 hK.2.2.2.2.2
  · have hrew : (fun a => (vel2Cut ϱ d₁ hi p (fun q => Z q + f q) a - vel2Cut ϱ d₁ hi p Z a) -
        (vel2Cut ϱ d₂ hi p (fun q => Z q + f q) a - vel2Cut ϱ d₂ hi p Z a)) =
        fun a => ∑' n : ℕ, (-((n : ℝ) + 1)⁻¹) * ((2 * π)⁻¹ * ∫ z in S,
          ((d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁) - d₂⁻¹ * deriv ϱ.toFun (z.1 / d₂)) * K1 n z +
           (ϱ.toFun (z.1 / d₁) - ϱ.toFun (z.1 / d₂)) * K2 n z) * p (a.2 - z.2) *
            (((Z a + f a) - (Z (a - z) + f (a - z))) ^ (n + 1) - (Z a - Z (a - z)) ^ (n + 1))) := by
      funext a
      have hs1_Zf := hterm2_props d₁ (fun q => Z q + f q) hd₁ (hZ_cd2.add hf_cd) hZf_diff a
      have hs1_Z := hterm2_props d₁ Z hd₁ hZ_cd2 hZ_diff4 a
      have hs2_Zf := hterm2_props d₂ (fun q => Z q + f q) (hd₁.trans hd12) (hZ_cd2.add hf_cd) hZf_diff a
      have hs2_Z := hterm2_props d₂ Z (hd₁.trans hd12) hZ_cd2 hZ_diff4 a
      dsimp only [vel2Cut]
      rw [← hs1_Zf.2.tsum_sub hs1_Z.2, ← hs2_Zf.2.tsum_sub hs2_Z.2, ← (hs1_Zf.2.sub hs1_Z.2).tsum_sub (hs2_Zf.2.sub hs2_Z.2)]
      refine tsum_congr fun n => ?_
      dsimp only [velTerm2]
      have hsub1 : IntegrableOn (fun z => (d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z) *
          p (a.2 - z.2) * (Z a + f a - (Z (a - z) + f (a - z))) ^ (n + 1) -
          (d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z) *
          p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)) S volume :=
        (hs1_Zf.1 n).sub (hs1_Z.1 n)
      have hsub2 : IntegrableOn (fun z => (d₂⁻¹ * deriv ϱ.toFun (z.1 / d₂) * K1 n z + ϱ.toFun (z.1 / d₂) * K2 n z) *
          p (a.2 - z.2) * (Z a + f a - (Z (a - z) + f (a - z))) ^ (n + 1) -
          (d₂⁻¹ * deriv ϱ.toFun (z.1 / d₂) * K1 n z + ϱ.toFun (z.1 / d₂) * K2 n z) *
          p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)) S volume :=
        (hs2_Zf.1 n).sub (hs2_Z.1 n)
      rw [← mul_sub, ← mul_sub, ← mul_sub, ← integral_sub (hs1_Zf.1 n) (hs1_Z.1 n),
        ← integral_sub (hs2_Zf.1 n) (hs2_Z.1 n), ← integral_sub hsub1 hsub2]
      have hcongr : ∫ z in S, ((d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z) *
            p (a.2 - z.2) * (Z a + f a - (Z (a - z) + f (a - z))) ^ (n + 1) -
            (d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z) *
            p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1) -
            ((d₂⁻¹ * deriv ϱ.toFun (z.1 / d₂) * K1 n z + ϱ.toFun (z.1 / d₂) * K2 n z) *
            p (a.2 - z.2) * (Z a + f a - (Z (a - z) + f (a - z))) ^ (n + 1) -
            (d₂⁻¹ * deriv ϱ.toFun (z.1 / d₂) * K1 n z + ϱ.toFun (z.1 / d₂) * K2 n z) *
            p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1))) =
          ∫ z in S, ((d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁) - d₂⁻¹ * deriv ϱ.toFun (z.1 / d₂)) * K1 n z +
            (ϱ.toFun (z.1 / d₁) - ϱ.toFun (z.1 / d₂)) * K2 n z) * p (a.2 - z.2) *
            ((Z a + f a - (Z (a - z) + f (a - z))) ^ (n + 1) - (Z a - Z (a - z)) ^ (n + 1)) :=
        setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => by ring
      rw [hcongr]; ring
    rw [hrew]
    refine htsum_hm _ fun n => ?_
    have hK := velKern2_tail_props ϱ hlo hlt hd₁ hd12 hϱ'_lt hϱ'_ge hMϱ'_nn hMϱ' n
    have hMf_le : (16 * M_ϱ' * hi + 32 * hi * (3 * (n : ℝ) + 1)) * r₀⁻¹ ^ n / d₁ ≤
        ((n : ℝ) + 1) * C_K * r₀⁻¹ ^ n / d₁ := by
      have h1 : 16 * M_ϱ' * hi + 32 * hi * (3 * (n : ℝ) + 1) ≤ ((n : ℝ) + 1) * C_K := by
        dsimp only [C_K]
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith [mul_nonneg hMϱ'_nn hhi_pos.le]
      gcongr
    have hbase := hterm_generic n _ _ hK.1 hMf_le hK.2.1 hK.2.2.1 hK.2.2.2.1 hK.2.2.2.2.1 hK.2.2.2.2.2
    have hmul := HmCylJ_const_mul hP_pos hlo hlt k k (-((n : ℝ) + 1)⁻¹) (by positivity) hbase
    refine HmCylJ_mono_A (by positivity) ?_ hmul
    rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)]
    have hinv_le1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact mul_le_of_le_one_left (by positivity) hinv_le1

/-- Pass `velCut_tail_sub_Hm` to `d₂ → ∞` via `HmCylJ_of_tendsto_L1` using `SmoothVel.velCut_tail_bound`! -/
theorem velCut_vs_full_sub_Hm (ϱ : GevreyBump) {lo hi N₀ : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hN₀ : 0 < N₀)
    {p : ℝ → ℝ} (hp_cd : ContDiff ℝ ∞ p) (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0)
    (k : ℕ) (hk : 7 ≤ k) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 16 ∧
      ∀ (N d₁ : ℝ), N₀ ≤ N → 4 * (hi + 1) ≤ d₁ →
      ∀ (Z f : ℝ × ℝ → ℝ) (δ δ_f η : ℝ),
        0 ≤ δ → δ ≤ ε₀ → 0 ≤ δ_f → δ_f ≤ ε₀ → 0 ≤ η → η ≤ ε₀ →
        ContDiff ℝ (k + 2 : ℕ) Z → (∀ x y : ℝ, Z (x + 2 * π * N, y) = Z (x, y)) →
        (∀ l ≤ k + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l Z q‖ ≤ δ) →
        ContDiff ℝ (2 : ℕ) f → (∀ x y : ℝ, f (x + 2 * π * N, y) = f (x, y)) →
        (∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l f q‖ ≤ δ_f) →
        HmCylJ (2 * π * N) lo hi k k f η →
        HmCylJ (2 * π * N) lo hi k k
          (fun a => (vel1Cut ϱ d₁ hi p (fun q => Z q + f q) a - vel1Cut ϱ d₁ hi p Z a) -
                    (limUnder atTop (fun d => vel1Cut ϱ d hi p (fun q => Z q + f q) a) -
                     limUnder atTop (fun d => vel1Cut ϱ d hi p Z a)))
          (C * η / d₁) ∧
        HmCylJ (2 * π * N) lo hi k k
          (fun a => (vel2Cut ϱ d₁ hi p (fun q => Z q + f q) a - vel2Cut ϱ d₁ hi p Z a) -
                    (limUnder atTop (fun d => vel2Cut ϱ d hi p (fun q => Z q + f q) a) -
                     limUnder atTop (fun d => vel2Cut ϱ d hi p Z a)))
          (C * η / d₁) := by
  obtain ⟨C, ε_c, hC_pos, hεc_pos, hεc_16, hCut⟩ := velCut_tail_sub_Hm ϱ hlo hlt hN₀ hp_cd hp_zero k hk
  obtain ⟨C_t, ε_t, hCt_pos, hεt_pos, _, hTail0⟩ := SmoothVel.velCut_tail_bound ϱ hlo hlt hp_cd hp_zero 0
  let ε₀ : ℝ := min ε_c (ε_t / 2)
  have hε₀_pos : 0 < ε₀ := lt_min hεc_pos (by positivity)
  refine ⟨C, ε₀, hC_pos, hε₀_pos, (min_le_left _ _).trans hεc_16, ?_⟩
  intro N d₁ hN_ge hd₁ Z f δ δ_f η hδ0 hδ_le hδf0 hδf_le hη0 hη_le
    hZ_cd hZ_per hZ_bd hf_cd hf_per hf_bd hf_hm
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN_ge
  have hP_pos : 0 < 2 * π * N := by positivity
  have hd₁_pos : 0 < d₁ := by linarith [hlo.trans hlt]
  let μ := cylμ (2 * π * N) lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP_pos hlo hlt
  have hZ_cd2 : ContDiff ℝ (2 : ℕ) Z := hZ_cd.of_le (Nat.cast_le.2 (by omega))
  have hZ_bd2 : ∀ j ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j Z q‖ ≤ δ := fun j hj q => hZ_bd j (by omega) q
  have hSum_bd2 : ∀ j ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j (fun x => Z x + f x) q‖ ≤ δ + δ_f := fun j hj q => by
    change ‖iteratedFDeriv ℝ j (Z + f) q‖ ≤ δ + δ_f
    rw [iteratedFDeriv_add_apply ((hZ_cd2.of_le (Nat.cast_le.2 hj)).contDiffAt) ((hf_cd.of_le (Nat.cast_le.2 hj)).contDiffAt)]
    exact (norm_add_le _ _).trans (add_le_add (hZ_bd2 j hj q) (hf_bd j hj q))
  have hδsum_t : δ + δ_f ≤ ε_t := by linarith [hδ_le.trans (min_le_right _ _), hδf_le.trans (min_le_right _ _)]
  have hδ_t : δ ≤ ε_t := by linarith [hδ_le.trans (min_le_right _ _)]
  -- Uniform `O(1/d)` Cauchy for `vel1Cut`/`vel2Cut` of `Z + f` and `Z`:
  have hCauchy : ∀ (Y : ℝ × ℝ → ℝ) (δY : ℝ), 0 ≤ δY → δY ≤ ε_t →
      ContDiff ℝ (2 : ℕ) Y → (∀ j ≤ 2, ∀ q, ‖iteratedFDeriv ℝ j Y q‖ ≤ δY) →
      (∀ d a d', d₁ ≤ d → d ≤ d' →
        |vel1Cut ϱ d hi p Y a - vel1Cut ϱ d' hi p Y a| ≤ C_t * δY / d ∧
        |vel2Cut ϱ d hi p Y a - vel2Cut ϱ d' hi p Y a| ≤ C_t * δY / d) ∧
      (∀ a, (∃ v₁, Tendsto (fun d => vel1Cut ϱ d hi p Y a) atTop (𝓝 v₁)) ∧
            (∃ v₂, Tendsto (fun d => vel2Cut ϱ d hi p Y a) atTop (𝓝 v₂))) := by
    intro Y δY hδY0 hδYt hY_cd hY_bd
    have hc : ∀ d a d', d₁ ≤ d → d ≤ d' →
        |vel1Cut ϱ d hi p Y a - vel1Cut ϱ d' hi p Y a| ≤ C_t * δY / d ∧
        |vel2Cut ϱ d hi p Y a - vel2Cut ϱ d' hi p Y a| ≤ C_t * δY / d := fun d a d' hd hdd' => by
      have ht := hTail0 d d' (hd₁.trans hd) hdd' Y δY hδY0 hδYt hY_cd hY_bd
      have h1 := ht.1.2 0 (Nat.zero_le _) a
      have h2 := ht.2.2 0 (Nat.zero_le _) a
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1 h2
      exact ⟨h1, h2⟩
    refine ⟨hc, fun a => ⟨?_, ?_⟩⟩
    · refine ⟨limUnder atTop (fun d : ℝ => vel1Cut ϱ d hi p Y a),
        (FullTail.tendstoUniformlyOn_limUnder_of_cauchy_inv (α := Unit) (S := univ)
          (F := fun d _ => vel1Cut ϱ d hi p Y a) (C := C_t * δY) (d₀ := d₁)
          (by positivity) hd₁_pos (fun da hda db hdb _ _ => by
            wlog hab : da ≤ db generalizing da db
            · rw [abs_sub_comm, add_comm]; exact this db hdb da hda (le_of_not_ge hab)
            have h1 := (hc da a db hda hab).1
            have h2 : 0 ≤ 1 / db := div_nonneg zero_le_one (by linarith)
            calc |vel1Cut ϱ da hi p Y a - vel1Cut ϱ db hi p Y a|
                ≤ C_t * δY / da := h1
              _ = C_t * δY * (1 / da) := by ring
              _ ≤ C_t * δY * (1 / da + 1 / db) := mul_le_mul_of_nonneg_left (by linarith) (by positivity))).1 () trivial⟩
    · refine ⟨limUnder atTop (fun d : ℝ => vel2Cut ϱ d hi p Y a),
        (FullTail.tendstoUniformlyOn_limUnder_of_cauchy_inv (α := Unit) (S := univ)
          (F := fun d _ => vel2Cut ϱ d hi p Y a) (C := C_t * δY) (d₀ := d₁)
          (by positivity) hd₁_pos (fun da hda db hdb _ _ => by
            wlog hab : da ≤ db generalizing da db
            · rw [abs_sub_comm, add_comm]; exact this db hdb da hda (le_of_not_ge hab)
            have h1 := (hc da a db hda hab).2
            have h2 : 0 ≤ 1 / db := div_nonneg zero_le_one (by linarith)
            calc |vel2Cut ϱ da hi p Y a - vel2Cut ϱ db hi p Y a|
                ≤ C_t * δY / da := h1
              _ = C_t * δY * (1 / da) := by ring
              _ ≤ C_t * δY * (1 / da + 1 / db) := mul_le_mul_of_nonneg_left (by linarith) (by positivity))).1 () trivial⟩
  have hC_Zf := hCauchy (fun q => Z q + f q) (δ + δ_f) (by positivity) hδsum_t (hZ_cd2.add hf_cd) hSum_bd2
  have hC_Z := hCauchy Z δ hδ0 hδ_t hZ_cd2 hZ_bd2
  -- Generic `d₂ = d₁ + n → ∞` transfer via `HmCylJ_of_tendsto_L1`:
  let dn : ℕ → ℝ := fun n => d₁ + (n : ℝ)
  have hdn_ge : ∀ n : ℕ, d₁ ≤ dn n := fun n => by dsimp only [dn]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hdn_pos : ∀ n : ℕ, 0 < dn n := fun n => lt_of_lt_of_le hd₁_pos (hdn_ge n)
  have hdn_atTop : Tendsto dn atTop atTop := tendsto_atTop_add_const_left atTop d₁ tendsto_natCast_atTop_atTop
  have hpass : ∀ (F : ℝ → ℝ × ℝ → ℝ) (F_lim : ℝ × ℝ → ℝ) (M : ℝ), 0 ≤ M →
      (∀ d ≥ d₁, HmCylJ (2 * π * N) lo hi k k (F d) (C * η / d₁)) →
      (∀ a : ℝ × ℝ, Tendsto (fun d : ℝ => F d a) atTop (𝓝 (F_lim a))) →
      (∀ d d', d₁ ≤ d → d ≤ d' → ∀ a : ℝ × ℝ, |F d a - F d' a| ≤ M / d) →
      HmCylJ (2 * π * N) lo hi k k F_lim (C * η / d₁) := by
    intro F F_lim M hM hF_hm hF_tend hF_c
    have hdiff_lim : ∀ n : ℕ, ∀ a : ℝ × ℝ, |F (dn n) a - F_lim a| ≤ M / dn n := fun n a => by
      have ht : Tendsto (fun d : ℝ => |F (dn n) a - F d a|) atTop (𝓝 |F (dn n) a - F_lim a|) :=
        (tendsto_const_nhds.sub (hF_tend a)).abs
      exact le_of_tendsto ht (by
        filter_upwards [Filter.eventually_ge_atTop (dn n)] with d hd
        exact hF_c (dn n) d (hdn_ge n) hd a)
    have hFlim_am : AEStronglyMeasurable F_lim μ :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hF_hm (dn n) (hdn_ge n)).1.aestronglyMeasurable)
        (Eventually.of_forall fun a => (hF_tend a).comp hdn_atTop)
    have hFlim_int : Integrable F_lim μ := by
      have h0 := (hF_hm (dn 0) (hdn_ge 0)).1
      refine (h0.norm.add (integrable_const (M / dn 0))).mono' hFlim_am (Eventually.of_forall fun a => ?_)
      rw [Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs]
      have htri : |F_lim a| ≤ |F (dn 0) a| + |F (dn 0) a - F_lim a| := by
        have := abs_sub_le (F_lim a) (F (dn 0) a) 0; rw [sub_zero, sub_zero, abs_sub_comm] at this; linarith
      exact htri.trans (add_le_add le_rfl (hdiff_lim 0 a))
    have htend_L1 : Tendsto (fun n : ℕ => ∫ a, |F (dn n) a - F_lim a| ∂μ) atTop (𝓝 0) := by
      have hbd_int : ∀ n : ℕ, ∫ a, |F (dn n) a - F_lim a| ∂μ ≤ (M / dn n) * μ.real Set.univ := fun n => by
        calc ∫ a, |F (dn n) a - F_lim a| ∂μ
            ≤ ∫ _a, (M / dn n) ∂μ :=
              integral_mono ((hF_hm (dn n) (hdn_ge n)).1.sub hFlim_int).abs (integrable_const _) (hdiff_lim n)
          _ = (M / dn n) * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
      have hzero : Tendsto (fun n : ℕ => (M / dn n) * μ.real Set.univ) atTop (𝓝 0) := by
        simpa [zero_mul] using (tendsto_const_nhds.div_atTop hdn_atTop).mul_const (μ.real Set.univ)
      exact squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) hbd_int hzero
    exact HmCylJ_of_tendsto_L1 hP_pos hlo hlt k k hFlim_int htend_L1 (fun n => hF_hm (dn n) (hdn_ge n))
  constructor
  · refine hpass
      (fun d₂ a => (vel1Cut ϱ d₁ hi p (fun q => Z q + f q) a - vel1Cut ϱ d₁ hi p Z a) -
                   (vel1Cut ϱ d₂ hi p (fun q => Z q + f q) a - vel1Cut ϱ d₂ hi p Z a))
      _ (C_t * (2 * δ + δ_f)) (by positivity)
      (fun d₂ hd₂ => (hCut N d₁ d₂ hN_ge hd₁ hd₂ Z f δ δ_f η hδ0 (hδ_le.trans (min_le_left _ _))
        hδf0 (hδf_le.trans (min_le_left _ _)) hη0 (hη_le.trans (min_le_left _ _))
        hZ_cd hZ_per hZ_bd hf_cd hf_per hf_bd hf_hm).1)
      (fun a => by
        obtain ⟨v1, hv1⟩ := (hC_Zf.2 a).1
        obtain ⟨v2, hv2⟩ := (hC_Z.2 a).1
        rw [hv1.limUnder_eq, hv2.limUnder_eq]
        exact tendsto_const_nhds.sub (hv1.sub hv2))
      (fun d d' hd hdd' a => by
        have h1 := (hC_Zf.1 d a d' hd hdd').1
        have h2 := (hC_Z.1 d a d' hd hdd').1
        have heq : ((vel1Cut ϱ d₁ hi p (fun q => Z q + f q) a - vel1Cut ϱ d₁ hi p Z a) -
              (vel1Cut ϱ d hi p (fun q => Z q + f q) a - vel1Cut ϱ d hi p Z a)) -
            ((vel1Cut ϱ d₁ hi p (fun q => Z q + f q) a - vel1Cut ϱ d₁ hi p Z a) -
              (vel1Cut ϱ d' hi p (fun q => Z q + f q) a - vel1Cut ϱ d' hi p Z a)) =
            -(vel1Cut ϱ d hi p (fun q => Z q + f q) a - vel1Cut ϱ d' hi p (fun q => Z q + f q) a) +
            (vel1Cut ϱ d hi p Z a - vel1Cut ϱ d' hi p Z a) := by ring
        rw [heq]
        calc |-(vel1Cut ϱ d hi p (fun q => Z q + f q) a - vel1Cut ϱ d' hi p (fun q => Z q + f q) a) +
              (vel1Cut ϱ d hi p Z a - vel1Cut ϱ d' hi p Z a)|
            ≤ |vel1Cut ϱ d hi p (fun q => Z q + f q) a - vel1Cut ϱ d' hi p (fun q => Z q + f q) a| +
              |vel1Cut ϱ d hi p Z a - vel1Cut ϱ d' hi p Z a| := by
                have := abs_add_le (-(vel1Cut ϱ d hi p (fun q => Z q + f q) a - vel1Cut ϱ d' hi p (fun q => Z q + f q) a))
                  (vel1Cut ϱ d hi p Z a - vel1Cut ϱ d' hi p Z a)
                rwa [abs_neg] at this
          _ ≤ C_t * (δ + δ_f) / d + C_t * δ / d := add_le_add h1 h2
          _ = C_t * (2 * δ + δ_f) / d := by ring)
  · refine hpass
      (fun d₂ a => (vel2Cut ϱ d₁ hi p (fun q => Z q + f q) a - vel2Cut ϱ d₁ hi p Z a) -
                   (vel2Cut ϱ d₂ hi p (fun q => Z q + f q) a - vel2Cut ϱ d₂ hi p Z a))
      _ (C_t * (2 * δ + δ_f)) (by positivity)
      (fun d₂ hd₂ => (hCut N d₁ d₂ hN_ge hd₁ hd₂ Z f δ δ_f η hδ0 (hδ_le.trans (min_le_left _ _))
        hδf0 (hδf_le.trans (min_le_left _ _)) hη0 (hη_le.trans (min_le_left _ _))
        hZ_cd hZ_per hZ_bd hf_cd hf_per hf_bd hf_hm).2)
      (fun a => by
        obtain ⟨v1, hv1⟩ := (hC_Zf.2 a).2
        obtain ⟨v2, hv2⟩ := (hC_Z.2 a).2
        rw [hv1.limUnder_eq, hv2.limUnder_eq]
        exact tendsto_const_nhds.sub (hv1.sub hv2))
      (fun d d' hd hdd' a => by
        have h1 := (hC_Zf.1 d a d' hd hdd').2
        have h2 := (hC_Z.1 d a d' hd hdd').2
        have heq : ((vel2Cut ϱ d₁ hi p (fun q => Z q + f q) a - vel2Cut ϱ d₁ hi p Z a) -
              (vel2Cut ϱ d hi p (fun q => Z q + f q) a - vel2Cut ϱ d hi p Z a)) -
            ((vel2Cut ϱ d₁ hi p (fun q => Z q + f q) a - vel2Cut ϱ d₁ hi p Z a) -
              (vel2Cut ϱ d' hi p (fun q => Z q + f q) a - vel2Cut ϱ d' hi p Z a)) =
            -(vel2Cut ϱ d hi p (fun q => Z q + f q) a - vel2Cut ϱ d' hi p (fun q => Z q + f q) a) +
            (vel2Cut ϱ d hi p Z a - vel2Cut ϱ d' hi p Z a) := by ring
        rw [heq]
        calc |-(vel2Cut ϱ d hi p (fun q => Z q + f q) a - vel2Cut ϱ d' hi p (fun q => Z q + f q) a) +
              (vel2Cut ϱ d hi p Z a - vel2Cut ϱ d' hi p Z a)|
            ≤ |vel2Cut ϱ d hi p (fun q => Z q + f q) a - vel2Cut ϱ d' hi p (fun q => Z q + f q) a| +
              |vel2Cut ϱ d hi p Z a - vel2Cut ϱ d' hi p Z a| := by
                have := abs_add_le (-(vel2Cut ϱ d hi p (fun q => Z q + f q) a - vel2Cut ϱ d' hi p (fun q => Z q + f q) a))
                  (vel2Cut ϱ d hi p Z a - vel2Cut ϱ d' hi p Z a)
                rwa [abs_neg] at this
          _ ≤ C_t * (δ + δ_f) / d + C_t * δ / d := add_le_add h1 h2
          _ = C_t * (2 * δ + δ_f) / d := by ring)

end SQG.NonlinClose




