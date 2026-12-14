/-
`sqg.tex`, Section 9 (`s:passage`, §§9.1–9.6, lines 1620–1880):
Unified mid-frequency (`Q^{-3010} ≤ k ≤ 3/2`) exact-projection `H1D j` graph solver
`mid_freq_graph_solver` with linearity, `H1D.inclCLM` consistency across `0 ≤ i ≤ j ≤ m`,
exact mild ODE, exact frozen projection `frozenGrowCoord`, weighted `H^j` bound, and
sharp supercritical `H^j` alignment at `D.s_e`.
-/
import Sqg.Strip.Passage.PerModeBounds

open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace SQG.PassageAux

/-- Helper 1 for `mid_freq_graph_solver`: extend `pair_passage_solver`'s continuous solver
`(c_anc_c · 0, vSol_c · 0)` to `L¹(I, L2Eplus × L2Eplus)` with weighted bounds and exact mild ODE. -/
theorem mid_freq_L1_extend {S : Shear} {c C cr Cr α₀ C_fr : ℝ} (hS : GoodShear S c C)
    (D : SmoothCoeffsData S cr Cr α₀ C_fr) {k : ℝ} (hk : 0 < k)
    (C_pass : ℝ) (s_anc : ℝ) (hsanc_all : s_anc ∈ Icc D.s₀ D.s_e)
    (v_anc : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi)
    (vSol_c : (ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) → ℝ → ℝ →
      L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi)
    (c_anc_c : (ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) → ℝ → ℝ)
    (hlin_c : ∀ (g₁ g₂ : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) (a₁ a₂ t : ℝ),
      ContinuousOn g₁ (Icc D.s₀ D.s_e) → ContinuousOn g₂ (Icc D.s₀ D.s_e) →
      c_anc_c (fun τ => g₁ τ + t • g₂ τ) (a₁ + t * a₂) = c_anc_c g₁ a₁ + t * c_anc_c g₂ a₂ ∧
      ∀ s ∈ Icc D.s₀ D.s_e,
        vSol_c (fun τ => g₁ τ + t • g₂ τ) (a₁ + t * a₂) s = vSol_c g₁ a₁ s + t • vSol_c g₂ a₂ s)
    (hode_c : let M_mode := D.toSmoothMode hk le_rfl (D.s0_lt_se hS) le_rfl
      ∀ (g : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) (a : ℝ),
      ContinuousOn g (Icc D.s₀ D.s_e) →
      (∀ t ∈ Icc D.s₀ D.s_e, HasDerivWithinAt (vSol_c g a)
        (pairOp (M_mode.κ t) (opDExt hS M_mode t) (opKExt hS M_mode t) (vSol_c g a t) + g t)
        (Icc D.s₀ D.s_e) t) ∧
      vSol_c g a s_anc = c_anc_c g a • v_anc ∧
      |c_anc_c g a| / D.wt s_anc ≤ D.Q ^ C_pass * (|a| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) ∧
      ∀ s ∈ Icc D.s₀ D.s_e,
        ‖vSol_c g a s‖ / D.wt s ≤ D.Q ^ C_pass * (|a| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ)) :
    let I := Icc D.s₀ D.s_e
    let HPair := L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi
    let M_mode := D.toSmoothMode hk le_rfl (D.s0_lt_se hS) le_rfl
    let pairAop : ℝ → (HPair →L[ℝ] HPair) := fun τ => pairOp (M_mode.κ τ) (opDExt hS M_mode τ) (opKExt hS M_mode τ)
    ∃ (c_anc_L1 : Lp HPair 1 (volume.restrict I) →L[ℝ] ℝ)
      (vSol_L1 : Lp HPair 1 (volume.restrict I) →L[ℝ] C(I, HPair)),
      (∀ (x : Lp HPair 1 (volume.restrict I)),
        |c_anc_L1 x| / D.wt s_anc ≤ D.Q ^ C_pass * ∫ τ in D.s₀..D.s_e, ‖(x : ℝ → HPair) τ‖ / D.wt τ) ∧
      (∀ (x : Lp HPair 1 (volume.restrict I)) (s : I),
        ‖vSol_L1 x s‖ / D.wt s ≤ D.Q ^ C_pass * ∫ τ in D.s₀..D.s_e, ‖(x : ℝ → HPair) τ‖ / D.wt τ) ∧
      (∀ (g : ℝ → HPair) (M_g : ℝ) (hgm : AEStronglyMeasurable g (volume.restrict I))
          (hgb : ∀ τ ∈ I, ‖g τ‖ ≤ M_g),
        let x := (memLp_one_Icc_of_bdd hgm hgb).toLp g
        vSol_L1 x ⟨s_anc, hsanc_all⟩ = c_anc_L1 x • v_anc ∧
        ∀ t : I, vSol_L1 x t = c_anc_L1 x • v_anc +
          ∫ τ in s_anc..(t : ℝ), (pairAop τ (vSol_L1 x (Set.projIcc D.s₀ D.s_e (D.s0_lt_se hS).le τ)) + g τ)) := by
  classical
  have hQpos : 0 < D.Q := D.Q_pos
  have hs0e : D.s₀ < D.s_e := D.s0_lt_se hS
  let I := Icc D.s₀ D.s_e
  let proj := Set.projIcc D.s₀ D.s_e hs0e.le
  let M_mode := D.toSmoothMode hk le_rfl hs0e le_rfl
  let HPair := L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi
  have hwt_min : 0 < D.wt D.s₀ := D.wt_pos D.s₀
  have hwt_le1 : ∀ τ ∈ I, D.wt τ ≤ 1 := fun τ hτ => by
    rw [← D.wt_se]; exact D.wt_mono hS hτ.2
  have hwt_ge0 : ∀ τ ∈ I, D.wt D.s₀ ≤ D.wt τ := fun τ hτ => D.wt_mono hS hτ.1
  have hdiv_wt_le : ∀ g : ℝ → HPair, ContinuousOn g I →
      (∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) ≤ (D.wt D.s₀)⁻¹ * ∫ τ in D.s₀..D.s_e, ‖g τ‖ := fun g hg => by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hs0e.le
      ((hg.norm.div D.wt_continuous.continuousOn fun τ _ => (D.wt_pos τ).ne').intervalIntegrable_of_Icc hs0e.le)
      ((hg.norm.const_mul _).intervalIntegrable_of_Icc hs0e.le) fun τ hτ => by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hwt_min (hwt_ge0 τ hτ)) (norm_nonneg _)
  -- Extend `c_anc_c · 0`
  have hc_ext_ex := L1_extend_from_continuousOn (E := HPair) (F := ℝ) hs0e.le
    (K := D.Q ^ C_pass * (D.wt D.s₀)⁻¹) (by positivity) (fun g => c_anc_c g 0)
    (fun g₁ g₂ t hg₁ hg₂ => by
      have h := (hlin_c g₁ g₂ 0 0 t hg₁ hg₂).1
      simpa using h)
    (fun g hg => by
      have h := (hode_c g 0 hg).2.2.1
      rw [abs_zero, zero_add, div_le_iff₀ (D.wt_pos s_anc)] at h
      have hg_int_nn : 0 ≤ ∫ τ in D.s₀..D.s_e, ‖g τ‖ :=
        intervalIntegral.integral_nonneg hs0e.le fun _ _ => norm_nonneg _
      calc ‖c_anc_c g 0‖ = |c_anc_c g 0| := Real.norm_eq_abs _
        _ ≤ D.Q ^ C_pass * (∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) * D.wt s_anc := h
        _ ≤ D.Q ^ C_pass * ((D.wt D.s₀)⁻¹ * ∫ τ in D.s₀..D.s_e, ‖g τ‖) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hdiv_wt_le g hg) (by positivity))
              (hwt_le1 s_anc hsanc_all) (D.wt_pos s_anc).le (by positivity)
        _ = D.Q ^ C_pass * (D.wt D.s₀)⁻¹ * ∫ τ in D.s₀..D.s_e, ‖g τ‖ := by ring)
  obtain ⟨c_anc_L1, _, hcL1_eq, hcL1_wt⟩ := hc_ext_ex
  -- Extend `vSol_c · 0` into `C(I, HPair)`
  let vSolC : (ℝ → HPair) → C(I, HPair) := fun g =>
    if h : ContinuousOn g I then
      ⟨fun t => vSol_c g 0 t,
        ContinuousOn.comp_continuous (fun t ht => ((hode_c g 0 h).1 t ht).continuousWithinAt)
          continuous_subtypeVal fun t => t.2⟩
    else 0
  have hvSolC_apply : ∀ g (hg : ContinuousOn g I) (t : I), vSolC g t = vSol_c g 0 t := fun g hg t => by
    dsimp only [vSolC]; rw [dite_eq_left hg]; rfl
  have hv_ext_ex := L1_extend_from_continuousOn (E := HPair) (F := C(I, HPair)) hs0e.le
    (K := D.Q ^ C_pass * (D.wt D.s₀)⁻¹) (by positivity) vSolC
    (fun g₁ g₂ t hg₁ hg₂ => by
      refine ContinuousMap.ext fun u => ?_
      change vSolC (fun τ => g₁ τ + t • g₂ τ) u = vSolC g₁ u + t • vSolC g₂ u
      rw [hvSolC_apply (fun τ => g₁ τ + t • g₂ τ) (hg₁.add (hg₂.const_smul t)) u,
        hvSolC_apply g₁ hg₁ u, hvSolC_apply g₂ hg₂ u]
      have h := (hlin_c g₁ g₂ 0 0 t hg₁ hg₂).2 u u.2
      simpa using h)
    (fun g hg => by
      have hg_int_nn : 0 ≤ ∫ τ in D.s₀..D.s_e, ‖g τ‖ :=
        intervalIntegral.integral_nonneg hs0e.le fun _ _ => norm_nonneg _
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun u => ?_
      rw [hvSolC_apply g hg u]
      have h := (hode_c g 0 hg).2.2.2 u u.2
      rw [abs_zero, zero_add, div_le_iff₀ (D.wt_pos u)] at h
      calc ‖vSol_c g 0 u‖ ≤ D.Q ^ C_pass * (∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) * D.wt u := h
        _ ≤ D.Q ^ C_pass * ((D.wt D.s₀)⁻¹ * ∫ τ in D.s₀..D.s_e, ‖g τ‖) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hdiv_wt_le g hg) (by positivity))
              (hwt_le1 u u.2) (D.wt_pos u).le (by positivity)
        _ = D.Q ^ C_pass * (D.wt D.s₀)⁻¹ * ∫ τ in D.s₀..D.s_e, ‖g τ‖ := by ring)
  obtain ⟨vSol_L1, _, hvL1_eq, hvL1_wt⟩ := hv_ext_ex
  -- Weighted bounds for `c_anc_L1` and `vSol_L1`!
  have hcL1_bd : ∀ (x : Lp HPair 1 (volume.restrict I)),
      |c_anc_L1 x| / D.wt s_anc ≤ D.Q ^ C_pass * ∫ τ in D.s₀..D.s_e, ‖(x : ℝ → HPair) τ‖ / D.wt τ := fun x =>
    hcL1_wt D.wt (fun r => |r| / D.wt s_anc) (D.Q ^ C_pass) D.wt_continuous.continuousOn (fun _ _ => D.wt_pos _)
      (continuous_abs.div_const _) (by positivity) (fun g hg => by
        have h := (hode_c g 0 hg).2.2.1; simpa using h) x
  have hvL1_bd : ∀ (x : Lp HPair 1 (volume.restrict I)) (s : I),
      ‖vSol_L1 x s‖ / D.wt s ≤ D.Q ^ C_pass * ∫ τ in D.s₀..D.s_e, ‖(x : ℝ → HPair) τ‖ / D.wt τ := fun x s =>
    hvL1_wt D.wt (fun f : C(I, HPair) => ‖f s‖ / D.wt s) (D.Q ^ C_pass) D.wt_continuous.continuousOn
      (fun _ _ => D.wt_pos _) (((continuous_eval.comp (continuous_id.prodMk continuous_const)).norm).div_const _) (by positivity)
      (fun g hg => by rw [hvSolC_apply g hg s]; have h := (hode_c g 0 hg).2.2.2 s s.2; simpa using h) x
  -- Also verify `vSol_L1` solves the mild pair ODE with anchor `vSol_L1 x ⟨s_anc, hsanc_all⟩ = c_anc_L1 x • v_anc`!
  let pairAop : ℝ → (HPair →L[ℝ] HPair) := fun τ => pairOp (M_mode.κ τ) (opDExt hS M_mode τ) (opKExt hS M_mode τ)
  have hpairA_cont : ContinuousOn pairAop I := continuousOn_pairOpExt hS M_mode
  obtain ⟨M_pA0, hMpA0⟩ := isCompact_Icc.exists_bound_of_continuousOn hpairA_cont
  set M_pA : ℝ := max M_pA0 0
  have hpairA_bd : ∀ τ ∈ I, ‖pairAop τ‖ ≤ M_pA := fun τ hτ => (hMpA0 τ hτ).trans (le_max_left _ _)
  have hvL1_mild : ∀ (g : ℝ → HPair) (M_g : ℝ) (hgm : AEStronglyMeasurable g (volume.restrict I))
      (hgb : ∀ τ ∈ I, ‖g τ‖ ≤ M_g),
      let x := (memLp_one_Icc_of_bdd hgm hgb).toLp g
      vSol_L1 x ⟨s_anc, hsanc_all⟩ = c_anc_L1 x • v_anc ∧
      ∀ t : I, vSol_L1 x t = c_anc_L1 x • v_anc +
        ∫ τ in s_anc..(t : ℝ), (pairAop τ (vSol_L1 x (proj τ)) + g τ) := by
    intro g M_g hgm hgb x
    have hmem := memLp_one_Icc_of_bdd hgm hgb
    -- Approximate `g` by globally continuous `G` in `L¹` and use `linear_banach_ode_L1_stability` + continuity of `c_anc_L1, vSol_L1`!
    obtain ⟨y, hy_mild, hy_uniq⟩ := linear_banach_ode_exists_unique hs0e.le hsanc_all (le_max_right M_pA0 0)
      (le_max_right M_g 0) pairAop g (continuousOn_aestronglyMeasurable_Icc hpairA_cont) hgm
      hpairA_bd (fun τ hτ => (hgb τ hτ).trans (le_max_left _ _)) (c_anc_L1 x • v_anc)
    have hv_eq_y : vSol_L1 x = y := by
      refine ContinuousMap.ext fun t => eq_of_forall_dist_le fun ε hε => ?_
      rw [dist_eq_norm]
      set C_stab : ℝ := 2 * exp ((2 * M_pA + 1) * (D.s_e - D.s₀))
      set K_lip : ℝ := ‖vSol_L1‖ + C_stab * (‖c_anc_L1‖ * ‖v_anc‖ + 1) + 1
      have hKlip_pos : 0 < K_lip := by positivity
      obtain ⟨G, hG_cont, hG_L1⟩ := exists_continuous_L1_approx_Icc hs0e.le (div_pos hε hKlip_pos) hmem
      obtain ⟨M_G0, hMG0⟩ := isCompact_Icc.exists_bound_of_continuousOn hG_cont.continuousOn
      set M_both : ℝ := max (max M_g M_G0) 0
      have hG_mem : MemLp G 1 (volume.restrict I) := memLp_one_Icc_of_bdd hG_cont.aestronglyMeasurable hMG0
      let xG := hG_mem.toLp G
      have hx_diff : ‖x - xG‖ ≤ ε / K_lip := by
        rw [L1_Icc_norm_eq_intervalIntegral hs0e.le]
        have hcongr : (∫ τ in D.s₀..D.s_e, ‖((x - xG : Lp HPair 1 (volume.restrict I)) : ℝ → HPair) τ‖) =
            ∫ τ in D.s₀..D.s_e, ‖g τ - G τ‖ := by
          rw [intervalIntegral.integral_of_le hs0e.le, intervalIntegral.integral_of_le hs0e.le,
            MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub x xG, hmem.coeFn_toLp, hG_mem.coeFn_toLp] with τ h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3]
        rw [hcongr]; exact hG_L1
      -- `vSol_L1 xG = vSolC G` satisfies the mild ODE with initial datum `c_anc_L1 xG • v_anc`!
      have hvG_eq : vSol_L1 xG = vSolC G := hvL1_eq G hG_cont.continuousOn hG_mem
      have hcG_eq : c_anc_L1 xG = c_anc_c G 0 := hcL1_eq G hG_cont.continuousOn hG_mem
      have hvG_mild : ∀ u : I, vSol_L1 xG u = c_anc_L1 xG • v_anc +
          ∫ τ in s_anc..(u : ℝ), (pairAop τ (vSol_L1 xG (proj τ)) + G τ) := fun u => by
        rw [hvG_eq, hcG_eq]
        have hd := (hode_c G 0 hG_cont.continuousOn).1
        have hanc := (hode_c G 0 hG_cont.continuousOn).2.1
        have hrhs_c : ContinuousOn (fun τ => pairAop τ (vSol_c G 0 τ) + G τ) I :=
          (hpairA_cont.clm_apply fun τ hτ => (hd τ hτ).continuousWithinAt).add hG_cont.continuousOn
        have hftc : (∫ τ in s_anc..(u : ℝ), (pairAop τ (vSol_c G 0 τ) + G τ)) =
            vSol_c G 0 u - vSol_c G 0 s_anc := by
          rcases le_total s_anc u with hle | hle
          · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
              (fun τ hτ => (hd τ ⟨hsanc_all.1.trans hτ.1, hτ.2.trans u.2.2⟩).continuousWithinAt.mono
                (Icc_subset_Icc hsanc_all.1 u.2.2))
              (fun τ hτ => (hd τ ⟨hsanc_all.1.trans hτ.1.le, hτ.2.le.trans u.2.2⟩).hasDerivAt
                (Icc_mem_nhds (lt_of_le_of_lt hsanc_all.1 hτ.1) (lt_of_lt_of_le hτ.2 u.2.2)))
              ((hrhs_c.mono (Icc_subset_Icc hsanc_all.1 u.2.2)).intervalIntegrable_of_Icc hle)
          · rw [intervalIntegral.integral_symm,
              intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
                (fun τ hτ => (hd τ ⟨u.2.1.trans hτ.1, hτ.2.trans hsanc_all.2⟩).continuousWithinAt.mono
                  (Icc_subset_Icc u.2.1 hsanc_all.2))
                (fun τ hτ => (hd τ ⟨u.2.1.trans hτ.1.le, hτ.2.le.trans hsanc_all.2⟩).hasDerivAt
                  (Icc_mem_nhds (lt_of_le_of_lt u.2.1 hτ.1) (lt_of_lt_of_le hτ.2 hsanc_all.2)))
                ((hrhs_c.mono (Icc_subset_Icc u.2.1 hsanc_all.2)).intervalIntegrable_of_Icc hle)]
            abel
        have hcongr : (∫ τ in s_anc..(u : ℝ), (pairAop τ (vSolC G (proj τ)) + G τ)) =
            ∫ τ in s_anc..(u : ℝ), (pairAop τ (vSol_c G 0 τ) + G τ) := by
          refine intervalIntegral.integral_congr fun τ hτ => ?_
          have hτI : τ ∈ I := (uIcc_subset_Icc hsanc_all u.2) hτ
          rw [hvSolC_apply G hG_cont.continuousOn]; dsimp only [proj]; rw [Set.projIcc_of_mem hs0e.le hτI]
        rw [hvSolC_apply G hG_cont.continuousOn u, hcongr, hftc, hanc]; abel
      have hst := linear_banach_ode_L1_stability hs0e.le hsanc_all (le_max_right M_pA0 0) (le_max_right _ _)
        pairAop G g (continuousOn_aestronglyMeasurable_Icc hpairA_cont) hG_cont.aestronglyMeasurable hgm
        hpairA_bd (fun τ hτ => (hMG0 τ hτ).trans ((le_max_right _ _).trans (le_max_left _ _)))
        (fun τ hτ => (hgb τ hτ).trans ((le_max_left _ _).trans (le_max_left _ _)))
        (c_anc_L1 xG • v_anc) (c_anc_L1 x • v_anc) (vSol_L1 xG) y hvG_mild hy_mild t
      have h1 : ‖vSol_L1 x t - vSol_L1 xG t‖ ≤ ‖vSol_L1‖ * (ε / K_lip) := by
        calc ‖vSol_L1 x t - vSol_L1 xG t‖ = ‖(vSol_L1 (x - xG)) t‖ := by rw [map_sub]; rfl
          _ ≤ ‖vSol_L1 (x - xG)‖ := ContinuousMap.norm_coe_le_norm _ _
          _ ≤ ‖vSol_L1‖ * ‖x - xG‖ := vSol_L1.le_opNorm _
          _ ≤ ‖vSol_L1‖ * (ε / K_lip) := mul_le_mul_of_nonneg_left hx_diff (norm_nonneg _)
      have h2 : ‖c_anc_L1 xG • v_anc - c_anc_L1 x • v_anc‖ ≤ ‖c_anc_L1‖ * ‖v_anc‖ * (ε / K_lip) := by
        rw [← sub_smul, norm_smul, norm_sub_rev, ← map_sub]
        calc ‖c_anc_L1 (x - xG)‖ * ‖v_anc‖ ≤ (‖c_anc_L1‖ * ‖x - xG‖) * ‖v_anc‖ :=
              mul_le_mul_of_nonneg_right (c_anc_L1.le_opNorm _) (norm_nonneg _)
          _ ≤ (‖c_anc_L1‖ * (ε / K_lip)) * ‖v_anc‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_diff (norm_nonneg _)) (norm_nonneg _)
          _ = ‖c_anc_L1‖ * ‖v_anc‖ * (ε / K_lip) := by ring
      have h3 : (∫ τ in D.s₀..D.s_e, ‖G τ - g τ‖) ≤ ε / K_lip := by
        have : (fun τ => ‖G τ - g τ‖) = fun τ => ‖g τ - G τ‖ := by ext τ; exact norm_sub_rev _ _
        rw [this]; exact hG_L1
      calc ‖vSol_L1 x t - y t‖
          ≤ ‖vSol_L1 x t - vSol_L1 xG t‖ + ‖vSol_L1 xG t - y t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ‖vSol_L1‖ * (ε / K_lip) + C_stab * (‖c_anc_L1‖ * ‖v_anc‖ * (ε / K_lip) + ε / K_lip) :=
            add_le_add h1 (hst.trans (mul_le_mul_of_nonneg_left (add_le_add h2 h3) (by positivity)))
        _ = (‖vSol_L1‖ + C_stab * (‖c_anc_L1‖ * ‖v_anc‖ + 1)) * (ε / K_lip) := by ring
        _ ≤ K_lip * (ε / K_lip) := mul_le_mul_of_nonneg_right (by dsimp [K_lip]; linarith) (div_nonneg hε.le hKlip_pos.le)
        _ = ε := mul_div_cancel₀ _ hKlip_pos.ne'
    rw [hv_eq_y]
    exact ⟨by simpa using hy_mild ⟨s_anc, hsanc_all⟩, hy_mild⟩
  exact ⟨c_anc_L1, vSol_L1, hcL1_bd, hvL1_bd, hvL1_mild⟩

/-- Helper 2 for `mid_freq_graph_solver`: build the `H1D.inclCLM`-consistent anchor eigenlift
`Z_anc1 j hj : H1D j × H1D j` with `‖Z_anc1 j‖ ≤ D.Q ^ E_anc * ‖v_anc‖`. -/
theorem mid_freq_anchor_lift {S : Shear} {c C cr Cr α₀ C_fr : ℝ} (hS : GoodShear S c C)
    (hCr : 0 ≤ Cr) (m : ℕ) (D : SmoothCoeffsData S cr Cr α₀ C_fr)
    {k : ℝ} (hk_lo : D.Q ^ (-3010 : ℝ) ≤ k)
    (s_anc : ℝ) (hsanc_all : s_anc ∈ Icc D.s₀ D.s_e)
    (v_anc : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi)
    (hvanc_cases : v_anc = 0 ∨ (S.Delta (k * D.lam s_anc) (D.B s_anc) < 0 ∧
      v_anc = (qOfL2 hS (k * D.lam s_anc) (D.B s_anc), pOfL2 hS (k * D.lam s_anc) (D.B s_anc))))
    (C_lift C_qp : ℝ) (hClift_pos : 0 < C_lift) (hCqp_pos : 0 < C_qp)
    (hlift_fam : ∀ {κ B : ℝ} (hκ : 0 < κ), 0 ≤ B → S.Delta κ B < 0 →
      ∃ (W_re W_im : ∀ (j : ℕ), j ≤ m → H1D S.P.lo S.P.hi j),
        (∀ {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m),
          H1D.inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi hij (W_re j hj) = W_re i (hij.trans hj) ∧
          H1D.inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi hij (W_im j hj) = W_im i (hij.trans hj)) ∧
        (∀ (j : ℕ) (hj : j ≤ m),
          0 < S.zOf κ B ∧
          graphOpSingle hS j hκ B (W_re j hj) = (-S.zOf κ B) • W_im j hj ∧
          graphOpSingle hS j hκ B (W_im j hj) = S.zOf κ B • W_re j hj ∧
          evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 (W_re j hj)) = qOfL2 hS κ B ∧
          oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 (W_re j hj)) = 0 ∧
          evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 (W_im j hj)) = 0 ∧
          oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 (W_im j hj)) = pOfL2 hS κ B ∧
          ‖W_re j hj‖ + ‖W_im j hj‖ ≤
            C_lift * (1 + B + S.zOf κ B) ^ ((2 * m + 1) * m) * (1 + κ⁻¹) ^ (m + 1) *
              (‖qOfL2 hS κ B‖ + ‖pOfL2 hS κ B‖)))
    (hCqp : ∀ {κ B : ℝ}, 0 < κ → 0 ≤ B → S.Delta κ B < 0 →
      ‖qOfL2 hS κ B‖ + ‖pOfL2 hS κ B‖ ≤ C_qp * (1 + (S.zOf κ B)⁻¹) * (1 + B) * (1 + κ⁻¹) * ellRaw κ ∧
      S.zOf κ B ≤ C_qp * (1 + B) * ellRaw κ)
    (hell_anc : ellRaw (k * D.lam s_anc) ≤ 3012 * log D.Q)
    (hK1 : (1 + Cr) + 3012 * C_qp * (1 + Cr) ≤ D.Q)
    (hK2 : 1 + 2 * S.lamC⁻¹ ≤ D.Q ^ (5 : ℝ))
    (h2Clift : 2 * C_lift ≤ D.Q) :
    let E_anc : ℝ := 1501 * ((2 * m + 1) * m : ℝ) + 3015 * ((m + 1 : ℕ) : ℝ) + 2000
    ∃ Z_anc1 : ∀ (j : ℕ), j ≤ m → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j,
      (∀ {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m), inclPairCLM hS hij (Z_anc1 j hj) = Z_anc1 i (hij.trans hj)) ∧
      (∀ (j : ℕ) (hj : j ≤ m),
        toPair2CLM hS j (Z_anc1 j hj) = v_anc ∧
        toPair1CLM hS j (Z_anc1 j hj) = 0 ∧
        ‖Z_anc1 j hj‖ ≤ D.Q ^ E_anc * ‖v_anc‖) := by
  have hQpos : 0 < D.Q := D.Q_pos
  have hQ1 : 1 ≤ D.Q := D.Q_ge_one
  have hk : 0 < k := lt_of_lt_of_le (rpow_pos_of_pos hQpos _) hk_lo
  have hs0e : D.s₀ < D.s_e := D.s0_lt_se hS
  have hκ_pos : ∀ τ ∈ Icc D.s₀ D.s_e, 0 < k * D.lam τ := fun τ hτ => mul_pos hk (D.hlam_pos τ hτ)
  have hB_nn : ∀ τ ∈ Icc D.s₀ D.s_e, 0 ≤ D.B τ := fun τ hτ => (D.hB_pos τ hτ).le
  have hlamC_pos : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hlogQ_le_Q : log D.Q ≤ D.Q := (Real.log_le_sub_one_of_pos hQpos).trans (by linarith)
  set E_anc : ℝ := 1501 * ((2 * m + 1) * m : ℝ) + 3015 * ((m + 1 : ℕ) : ℝ) + 2000
  rcases hvanc_cases with hv0 | ⟨hΔ_anc, hv_eq⟩
  · refine ⟨fun _ _ => 0, fun _ _ => map_zero _, fun j _ => ⟨by rw [map_zero, hv0], map_zero _, ?_⟩⟩
    rw [norm_zero]; positivity
  · have hκ_anc : 0 < k * D.lam s_anc := hκ_pos s_anc hsanc_all
    have hB_anc : 0 ≤ D.B s_anc := hB_nn s_anc hsanc_all
    obtain ⟨Wre, Wim, hW_inc, hW_props⟩ := hlift_fam hκ_anc hB_anc hΔ_anc
    let Z1 : ∀ (j : ℕ), j ≤ m → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j :=
      fun j hj => (Wre j hj, -Wim j hj)
    refine ⟨Z1, fun {i j} hij hj => ?_, fun j hj => ?_⟩
    · apply Prod.ext
      · exact (hW_inc hij hj).1
      · simp only [Z1, inclPairCLM_apply, map_neg, (hW_inc hij hj).2]
    · have hWp := hW_props j hj
      have hep := eigenLiftPair_props hS j hκ_anc (qOfL2 hS (k * D.lam s_anc) (D.B s_anc))
        (pOfL2 hS (k * D.lam s_anc) (D.B s_anc)) hWp.2.1 hWp.2.2.1 hWp.2.2.2.1 hWp.2.2.2.2.1
        hWp.2.2.2.2.2.1 hWp.2.2.2.2.2.2.1 1 0
      have hZ1_eq : Z1 j hj = ((1 : ℝ) • Wre j hj - (0 : ℝ) • Wim j hj, -((0 : ℝ) • Wre j hj + (1 : ℝ) • Wim j hj)) := by
        apply Prod.ext <;> simp [Z1]
      dsimp only at hep
      rw [← hZ1_eq, one_smul, neg_zero, zero_smul] at hep
      refine ⟨by rw [hv_eq]; exact hep.2.1, hep.2.2, ?_⟩
      have h1B_le : 1 + D.B s_anc ≤ (1 + Cr) * D.Q ^ (1499 : ℝ) := by
        have h1Q : 1 ≤ D.Q ^ (1499 : ℝ) := one_le_rpow hQ1 (by norm_num)
        have hlam_a : D.lam s_anc ≤ D.Q ^ (3000 : ℝ) := by
          calc D.lam s_anc ≤ D.lam D.s₀ := D.lam_antitone (left_mem_Icc.2 hs0e.le) hsanc_all hsanc_all.1
            _ = D.Q ^ 3000 := D.hlam_s0
            _ = D.Q ^ (3000 : ℝ) := by rw [show (3000 : ℝ) = (3000 : ℕ) by norm_num, rpow_natCast]
        have hsq : √(D.lam s_anc) ≤ D.Q ^ (1500 : ℝ) := by
          rw [sqrt_eq_rpow]
          calc D.lam s_anc ^ (1 / 2 : ℝ) ≤ (D.Q ^ (3000 : ℝ)) ^ (1 / 2 : ℝ) :=
                rpow_le_rpow (D.hlam_pos s_anc hsanc_all).le hlam_a (by norm_num)
            _ = D.Q ^ (1500 : ℝ) := by rw [← rpow_mul hQpos.le]; norm_num
        have hB1 : D.B s_anc ≤ Cr * D.Q ^ (1499 : ℝ) := by
          calc D.B s_anc ≤ Cr * √(D.lam s_anc) / D.Q := (D.hB_bd s_anc hsanc_all).2
            _ ≤ Cr * D.Q ^ (1500 : ℝ) / D.Q := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hCr) hQpos.le
            _ = Cr * D.Q ^ (1499 : ℝ) := by rw [mul_div_assoc, ← rpow_sub_one hQpos.ne']; norm_num
        nlinarith only [h1Q, hB1]
      have hz_le : S.zOf (k * D.lam s_anc) (D.B s_anc) ≤ C_qp * ((1 + Cr) * D.Q ^ (1499 : ℝ)) * (3012 * D.Q) := by
        have h1 := (hCqp hκ_anc hB_anc hΔ_anc).2
        have hell : ellRaw (k * D.lam s_anc) ≤ 3012 * D.Q :=
          hell_anc.trans (mul_le_mul_of_nonneg_left hlogQ_le_Q (by norm_num))
        exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h1B_le hCqp_pos.le) hell (ellRaw_pos _).le (by positivity))
      have h1Bz : 1 + D.B s_anc + S.zOf (k * D.lam s_anc) (D.B s_anc) ≤ D.Q ^ (1501 : ℝ) := by
        have hQ1499 : D.Q ^ (1499 : ℝ) ≤ D.Q ^ (1500 : ℝ) := rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
        calc 1 + D.B s_anc + S.zOf (k * D.lam s_anc) (D.B s_anc)
            ≤ (1 + Cr) * D.Q ^ (1499 : ℝ) + C_qp * ((1 + Cr) * D.Q ^ (1499 : ℝ)) * (3012 * D.Q) := add_le_add h1B_le hz_le
          _ ≤ (1 + Cr) * D.Q ^ (1500 : ℝ) + (3012 * C_qp * (1 + Cr)) * D.Q ^ (1500 : ℝ) := by
              have hprod : D.Q ^ (1499 : ℝ) * D.Q = D.Q ^ (1500 : ℝ) := by
                rw [← rpow_add_one hQpos.ne']; norm_num
              have h2 : C_qp * ((1 + Cr) * D.Q ^ (1499 : ℝ)) * (3012 * D.Q) =
                  (3012 * C_qp * (1 + Cr)) * (D.Q ^ (1499 : ℝ) * D.Q) := by ring
              rw [h2, hprod]
              exact add_le_add (mul_le_mul_of_nonneg_left hQ1499 (by positivity)) le_rfl
          _ = ((1 + Cr) + 3012 * C_qp * (1 + Cr)) * D.Q ^ (1500 : ℝ) := by ring
          _ ≤ D.Q * D.Q ^ (1500 : ℝ) := mul_le_mul_of_nonneg_right hK1 (by positivity)
          _ = D.Q ^ (1501 : ℝ) := by rw [mul_comm, ← rpow_add_one hQpos.ne']; norm_num
      have h1κ : 1 + (k * D.lam s_anc)⁻¹ ≤ D.Q ^ (3015 : ℝ) := by
        have hκ_lo : (S.lamC / 2) * D.Q ^ (-3010 : ℝ) ≤ k * D.lam s_anc := by
          calc (S.lamC / 2) * D.Q ^ (-3010 : ℝ)
              = D.Q ^ (-3010 : ℝ) * (S.lamC / 2) := mul_comm _ _
            _ ≤ k * D.lam s_anc := mul_le_mul hk_lo (D.hlamf_lo.trans (D.hlam_ge s_anc hsanc_all)) (by positivity) hk.le
        have hinv : (k * D.lam s_anc)⁻¹ ≤ (2 * S.lamC⁻¹) * D.Q ^ (3010 : ℝ) := by
          calc (k * D.lam s_anc)⁻¹ ≤ ((S.lamC / 2) * D.Q ^ (-3010 : ℝ))⁻¹ :=
                inv_anti₀ (by positivity) hκ_lo
            _ = (2 * S.lamC⁻¹) * (D.Q ^ (-3010 : ℝ))⁻¹ := by rw [mul_inv]; field_simp [hlamC_pos.ne']
            _ = (2 * S.lamC⁻¹) * D.Q ^ (3010 : ℝ) := by rw [← rpow_neg hQpos.le, neg_neg]
        calc 1 + (k * D.lam s_anc)⁻¹ ≤ 1 * D.Q ^ (3010 : ℝ) + (2 * S.lamC⁻¹) * D.Q ^ (3010 : ℝ) :=
              add_le_add (by rw [one_mul]; exact one_le_rpow hQ1 (by norm_num)) hinv
          _ = (1 + 2 * S.lamC⁻¹) * D.Q ^ (3010 : ℝ) := by ring
          _ ≤ D.Q ^ (5 : ℝ) * D.Q ^ (3010 : ℝ) := mul_le_mul_of_nonneg_right hK2 (by positivity)
          _ = D.Q ^ (3015 : ℝ) := by rw [← rpow_add hQpos]; norm_num
      have hqp_le : ‖qOfL2 hS (k * D.lam s_anc) (D.B s_anc)‖ + ‖pOfL2 hS (k * D.lam s_anc) (D.B s_anc)‖ ≤ 2 * ‖v_anc‖ := by
        rw [hv_eq]
        linarith [norm_fst_le (qOfL2 hS (k * D.lam s_anc) (D.B s_anc), pOfL2 hS (k * D.lam s_anc) (D.B s_anc)),
          norm_snd_le (qOfL2 hS (k * D.lam s_anc) (D.B s_anc), pOfL2 hS (k * D.lam s_anc) (D.B s_anc))]
      have hZ1_norm : ‖Z1 j hj‖ ≤ ‖Wre j hj‖ + ‖Wim j hj‖ := by
        change ‖(Wre j hj, -Wim j hj)‖ ≤ _; rw [Prod.norm_def, norm_neg]
        exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
      have hpow1 : (1 + D.B s_anc + S.zOf (k * D.lam s_anc) (D.B s_anc)) ^ ((2 * m + 1) * m) ≤
          D.Q ^ (1501 * ((2 * m + 1) * m : ℝ)) := by
        calc _ ≤ (D.Q ^ (1501 : ℝ)) ^ ((2 * m + 1) * m) :=
              pow_le_pow_left₀ (by have := (crit_triple_props hS hκ_anc hB_anc hΔ_anc).1; linarith) h1Bz _
          _ = D.Q ^ (1501 * ((2 * m + 1) * m : ℝ)) := by
              rw [← rpow_natCast (D.Q ^ (1501 : ℝ)), ← rpow_mul hQpos.le]; push_cast; rfl
      have hpow2 : (1 + (k * D.lam s_anc)⁻¹) ^ (m + 1) ≤ D.Q ^ (3015 * ((m + 1 : ℕ) : ℝ)) := by
        calc _ ≤ (D.Q ^ (3015 : ℝ)) ^ (m + 1) := pow_le_pow_left₀ (by positivity) h1κ _
          _ = D.Q ^ (3015 * ((m + 1 : ℕ) : ℝ)) := by
              rw [← rpow_natCast (D.Q ^ (3015 : ℝ)), ← rpow_mul hQpos.le]
      calc ‖Z1 j hj‖ ≤ ‖Wre j hj‖ + ‖Wim j hj‖ := hZ1_norm
        _ ≤ C_lift * (1 + D.B s_anc + S.zOf (k * D.lam s_anc) (D.B s_anc)) ^ ((2 * m + 1) * m) *
              (1 + (k * D.lam s_anc)⁻¹) ^ (m + 1) *
              (‖qOfL2 hS (k * D.lam s_anc) (D.B s_anc)‖ + ‖pOfL2 hS (k * D.lam s_anc) (D.B s_anc)‖) := hWp.2.2.2.2.2.2.2
        _ ≤ C_lift * D.Q ^ (1501 * ((2 * m + 1) * m : ℝ)) * D.Q ^ (3015 * ((m + 1 : ℕ) : ℝ)) * (2 * ‖v_anc‖) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpow1 hClift_pos.le) hpow2 (by positivity) (by positivity))
              hqp_le (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = (2 * C_lift) * (D.Q ^ (1501 * ((2 * m + 1) * m : ℝ)) * D.Q ^ (3015 * ((m + 1 : ℕ) : ℝ))) * ‖v_anc‖ := by ring
        _ ≤ D.Q * D.Q ^ (1501 * ((2 * m + 1) * m : ℝ) + 3015 * ((m + 1 : ℕ) : ℝ)) * ‖v_anc‖ := by
            rw [← rpow_add hQpos]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2Clift (by positivity)) (norm_nonneg _)
        _ = D.Q ^ (1 + (1501 * ((2 * m + 1) * m : ℝ) + 3015 * ((m + 1 : ℕ) : ℝ))) * ‖v_anc‖ := by
            rw [mul_comm D.Q, ← rpow_add_one hQpos.ne', add_comm]
        _ ≤ D.Q ^ E_anc * ‖v_anc‖ :=
            mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hQ1 (by dsimp [E_anc]; linarith)) (norm_nonneg _)

/-- Helper 3 for `mid_freq_graph_solver`: supercritical frozen parameter lower bounds
(`zOf ≥ L⁻¹³`, `κ_f ≥ L⁻²⁵`, `ellRaw κ_f ≤ 26 L`, `‖frozenGrowCoord‖ ≤ L²⁸`), calibration
`|γ - 1| ≤ L^{C_pass + 30} / Q` (`γ ≥ 1/2`), and frozen eigenlift uniqueness & norm bound
`‖(W_re_f, -W_im_f)‖ ≤ L^{E_lift_f}`. -/
theorem mid_freq_frozen_params {S : Shear} {c C cr Cr α₀ C_fr : ℝ} (hS : GoodShear S c C)
    (m : ℕ) (D : SmoothCoeffsData S cr Cr α₀ C_fr)
    {k : ℝ} (hk_lo : D.Q ^ (-3010 : ℝ) ≤ k) (hk_hi : k ≤ 3 / 2)
    (hsup : D.h ≤ S.sigma (k * D.lamf) 0)
    (C_pass C_lift C_fg C_qp : ℝ) (hClift_pos : 0 < C_lift) (hCfg_pos : 0 < C_fg) (hCqp_pos : 0 < C_qp)
    (hlift_fam : ∀ {κ B : ℝ} (hκ : 0 < κ), 0 ≤ B → S.Delta κ B < 0 →
      ∃ (W_re W_im : ∀ (j : ℕ), j ≤ m → H1D S.P.lo S.P.hi j),
        (∀ {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m),
          H1D.inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi hij (W_re j hj) = W_re i (hij.trans hj) ∧
          H1D.inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi hij (W_im j hj) = W_im i (hij.trans hj)) ∧
        (∀ (j : ℕ) (hj : j ≤ m),
          0 < S.zOf κ B ∧
          graphOpSingle hS j hκ B (W_re j hj) = (-S.zOf κ B) • W_im j hj ∧
          graphOpSingle hS j hκ B (W_im j hj) = S.zOf κ B • W_re j hj ∧
          evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 (W_re j hj)) = qOfL2 hS κ B ∧
          oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 (W_re j hj)) = 0 ∧
          evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 (W_im j hj)) = 0 ∧
          oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 (W_im j hj)) = pOfL2 hS κ B ∧
          ‖W_re j hj‖ + ‖W_im j hj‖ ≤
            C_lift * (1 + B + S.zOf κ B) ^ ((2 * m + 1) * m) * (1 + κ⁻¹) ^ (m + 1) *
              (‖qOfL2 hS κ B‖ + ‖pOfL2 hS κ B‖)))
    (hCfg : ∀ {κ : ℝ}, 0 < κ → S.Delta κ 0 < 0 → ‖frozenGrowCoord hS κ‖ ≤ C_fg * (1 + κ⁻¹) * ellRaw κ)
    (hCqp : ∀ {κ B : ℝ}, 0 < κ → 0 ≤ B → S.Delta κ B < 0 →
      ‖qOfL2 hS κ B‖ + ‖pOfL2 hS κ B‖ ≤ C_qp * (1 + (S.zOf κ B)⁻¹) * (1 + B) * (1 + κ⁻¹) * ellRaw κ ∧
      S.zOf κ B ≤ C_qp * (1 + B) * ellRaw κ)
    (vSol_c : (ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) → ℝ → ℝ →
      L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi)
    (halign_c : D.h ≤ S.sigma (k * D.lamf) 0 → ∀ a : ℝ,
      ∃ u : ℝ → ℝ, u D.s_e = a ∧
        (∀ t ∈ Icc ((D.s_b + D.s_e) / 2) D.s_e, |u t| ≤ |a| * exp (-(D.h * (D.s_e - t) / 2))) ∧
        ∀ t ∈ Icc ((D.s_b + D.s_e) / 2) D.s_e,
          ‖vSol_c (fun _ => 0) a t - u t • (qOfL2 hS (k * D.lamf) 0, pOfL2 hS (k * D.lamf) 0)‖ ≤
            (D.L ^ C_pass / D.Q) * |a|)
    (hL_ge_100 : 100 ≤ D.L) (hK_18 : 18 * C_qp * S.lamC⁻¹ ≤ D.L)
    (hCfg_52 : C_fg * 52 ≤ D.L) (hK1 : 1 + 26 * C_qp ≤ D.L)
    (hK_lift : C_lift * (2 : ℝ) ^ (m + 1) * (104 * C_qp) ≤ D.L)
    (hsmall_γ : D.L ^ (C_pass + 30) / D.Q ≤ 1 / 2) :
    let κ_f := k * D.lamf
    let hk : 0 < k := lt_of_lt_of_le (rpow_pos_of_pos D.Q_pos _) hk_lo
    let hκf_pos : 0 < κ_f := mul_pos hk (D.lamf_pos hS)
    let γ : ℝ := frozenGrowCoord hS κ_f (vSol_c (fun _ => 0) 1 D.s_e)
    let E_lift_f : ℝ := 25 * ((m + 1 : ℕ) : ℝ) + 45 + 15 * ((2 * m + 1) * m : ℝ)
    S.Delta κ_f 0 < 0 ∧
    D.L ^ (-13 : ℝ) ≤ S.zOf κ_f 0 ∧
    D.L ^ (-25 : ℝ) ≤ κ_f ∧
    ellRaw κ_f ≤ 26 * D.L ∧
    ‖frozenGrowCoord hS κ_f‖ ≤ D.L ^ (28 : ℝ) ∧
    (∃ u_hom : ℝ → ℝ, u_hom D.s_e = 1 ∧
      (∀ t ∈ Icc ((D.s_b + D.s_e) / 2) D.s_e, |u_hom t| ≤ |1| * exp (-(D.h * (D.s_e - t) / 2))) ∧
      ∀ t ∈ Icc ((D.s_b + D.s_e) / 2) D.s_e,
        ‖vSol_c (fun _ => 0) 1 t - u_hom t • (qOfL2 hS κ_f 0, pOfL2 hS κ_f 0)‖ ≤ (D.L ^ C_pass / D.Q) * |1|) ∧
    1 / 2 ≤ γ ∧ |γ - 1| ≤ D.L ^ (C_pass + 30) / D.Q ∧
    ∀ (j : ℕ), j ≤ m → ∀ (W_re_f W_im_f : H1D S.P.lo S.P.hi j),
      graphOpSingle hS j hκf_pos 0 W_re_f = (-S.zOf κ_f 0) • W_im_f →
      graphOpSingle hS j hκf_pos 0 W_im_f = S.zOf κ_f 0 • W_re_f →
      evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_re_f) = qOfL2 hS κ_f 0 →
      oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_re_f) = 0 →
      evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_im_f) = 0 →
      oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_im_f) = pOfL2 hS κ_f 0 →
      ‖(W_re_f, -W_im_f)‖ ≤ D.L ^ E_lift_f := by
  classical
  have hQpos : 0 < D.Q := D.Q_pos
  have hLpos : 0 < D.L := D.L_pos
  have hL1 : 1 ≤ D.L := D.hL_ge
  have hk : 0 < k := lt_of_lt_of_le (rpow_pos_of_pos hQpos _) hk_lo
  set κ_f : ℝ := k * D.lamf
  have hκf_pos : 0 < κ_f := mul_pos hk (D.lamf_pos hS)
  have hlamC_pos : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  let I := Icc D.s₀ D.s_e
  set γ : ℝ := frozenGrowCoord hS κ_f (vSol_c (fun _ => 0) 1 D.s_e)
  set E_lift_f : ℝ := 25 * ((m + 1 : ℕ) : ℝ) + 45 + 15 * ((2 * m + 1) * m : ℝ)
  have hh_pos : 0 < D.h := D.h_pos hS
  have hσ_pos : 0 < S.sigma κ_f 0 := lt_of_lt_of_le hh_pos hsup
  have hz_pos : 0 < S.zOf κ_f 0 := by
    unfold Shear.sigma at hσ_pos
    exact pos_of_mul_pos_right hσ_pos hκf_pos.le
  have hΔf : S.Delta κ_f 0 < 0 := by
    have hex : ∃ z q Pv, S.IsCritical κ_f 0 z q Pv := by
      by_contra hno; unfold Shear.zOf at hz_pos; rw [dite_eq_right_iff.2 fun h => absurd h hno] at hz_pos; linarith
    exact (critical_iff hS κ_f 0 hκf_pos le_rfl).1 hex
  -- Lower bounds on `κ_f` and `S.zOf κ_f 0` in powers of `D.L`!
  have hκf_hi : κ_f ≤ (3 / 2 : ℝ) * S.lamC :=
    mul_le_mul hk_hi D.hlamf_lt.le (D.lamf_pos hS).le (by norm_num)
  have hzf_lo : D.L ^ (-13 : ℝ) ≤ S.zOf κ_f 0 := by
    have h1 : (S.lamC / 2) / D.L ^ 12 ≤ κ_f * S.zOf κ_f 0 := by
      calc (S.lamC / 2) / D.L ^ 12 ≤ D.lamf / D.L ^ 12 := div_le_div_of_nonneg_right D.hlamf_lo (by positivity)
        _ = D.h := D.hh_eq.symm
        _ ≤ S.sigma κ_f 0 := hsup
        _ = κ_f * S.zOf κ_f 0 := rfl
    have h2 : (S.lamC / 2) / D.L ^ 12 ≤ ((3 / 2 : ℝ) * S.lamC) * S.zOf κ_f 0 :=
      h1.trans (mul_le_mul_of_nonneg_right hκf_hi hz_pos.le)
    have h3 : (1 / 3 : ℝ) / D.L ^ 12 ≤ S.zOf κ_f 0 := by
      have hpos : 0 < (3 / 2 : ℝ) * S.lamC := by positivity
      rw [← div_le_iff₀' hpos] at h2
      calc (1 / 3 : ℝ) / D.L ^ 12 = (S.lamC / 2) / D.L ^ 12 / ((3 / 2 : ℝ) * S.lamC) := by
            field_simp [hlamC_pos.ne', (pow_pos hLpos 12).ne']
        _ ≤ S.zOf κ_f 0 := h2
    have h4 : D.L ^ (-13 : ℝ) ≤ (1 / 3 : ℝ) / D.L ^ 12 := by
      rw [rpow_neg hLpos.le, show (13 : ℝ) = (13 : ℕ) by norm_num, rpow_natCast, inv_eq_one_div,
        div_le_div_iff₀ (pow_pos hLpos 13) (pow_pos hLpos 12)]
      have : D.L ^ 13 = D.L * D.L ^ 12 := by ring
      rw [this]; nlinarith only [hL_ge_100, pow_pos hLpos 12]
    exact h4.trans h3
  -- `κ_f ≥ D.L ^ (-25)` using `κ_f * ellRaw κ_f ≤ 9 * κ_f ^ (7/8)` for `κ_f ≤ 1`!
  have hκf_lo : D.L ^ (-25 : ℝ) ≤ κ_f := by
    rcases le_or_gt 1 κ_f with hge1 | hlt1
    · calc D.L ^ (-25 : ℝ) ≤ 1 := by rw [rpow_neg hLpos.le]; exact inv_le_one_of_one_le₀ (one_le_rpow hL1 (by norm_num))
        _ ≤ κ_f := hge1
    · have h1 : (S.lamC / 2) / D.L ^ 12 ≤ κ_f * (C_qp * ellRaw κ_f) := by
        have hz_hi := (hCqp hκf_pos le_rfl hΔf).2
        rw [add_zero, mul_one] at hz_hi
        calc (S.lamC / 2) / D.L ^ 12 ≤ D.h := by rw [D.hh_eq]; exact div_le_div_of_nonneg_right D.hlamf_lo (by positivity)
          _ ≤ κ_f * S.zOf κ_f 0 := hsup
          _ ≤ κ_f * (C_qp * ellRaw κ_f) := mul_le_mul_of_nonneg_left hz_hi hκf_pos.le
      have hell_8 : ellRaw κ_f ≤ 9 * κ_f ^ (-(1 / 8 : ℝ)) := by
        have hlog : log (1 / κ_f) ≤ (1 / κ_f) ^ (1 / 8 : ℝ) / (1 / 8) :=
          log_le_rpow_div (one_div_pos.2 hκf_pos) (by norm_num)
        have hpow : (1 / κ_f) ^ (1 / 8 : ℝ) = κ_f ^ (-(1 / 8 : ℝ)) := by
          rw [one_div, inv_rpow hκf_pos.le, rpow_neg hκf_pos.le]
        rw [hpow] at hlog
        have hge1' : 1 ≤ κ_f ^ (-(1 / 8 : ℝ)) := by
          rw [rpow_neg hκf_pos.le]
          exact one_le_inv₀ (rpow_pos_of_pos hκf_pos _) |>.2
            ((rpow_le_rpow hκf_pos.le hlt1.le (by norm_num)).trans_eq (one_rpow _))
        unfold ellRaw
        have hmax : max (log (1 / κ_f)) 0 ≤ 8 * κ_f ^ (-(1 / 8 : ℝ)) := max_le (by linarith) (by positivity)
        linarith
      have hκ78 : κ_f * ellRaw κ_f ≤ 9 * κ_f ^ (7 / 8 : ℝ) := by
        calc κ_f * ellRaw κ_f ≤ κ_f * (9 * κ_f ^ (-(1 / 8 : ℝ))) := mul_le_mul_of_nonneg_left hell_8 hκf_pos.le
          _ = 9 * (κ_f ^ (1 : ℝ) * κ_f ^ (-(1 / 8 : ℝ))) := by rw [rpow_one]; ring
          _ = 9 * κ_f ^ (7 / 8 : ℝ) := by rw [← rpow_add hκf_pos]; congr 2; norm_num
      have h78_lo : D.L ^ (-13 : ℝ) ≤ κ_f ^ (7 / 8 : ℝ) := by
        have h2 : (S.lamC / 2) / D.L ^ 12 ≤ (9 * C_qp) * κ_f ^ (7 / 8 : ℝ) := by
          calc (S.lamC / 2) / D.L ^ 12 ≤ C_qp * (κ_f * ellRaw κ_f) := by linarith
            _ ≤ C_qp * (9 * κ_f ^ (7 / 8 : ℝ)) := mul_le_mul_of_nonneg_left hκ78 hCqp_pos.le
            _ = (9 * C_qp) * κ_f ^ (7 / 8 : ℝ) := by ring
        have h3 : (1 / (18 * C_qp * S.lamC⁻¹)) / D.L ^ 12 ≤ κ_f ^ (7 / 8 : ℝ) := by
          rw [← div_le_iff₀' (by positivity : (0 : ℝ) < 9 * C_qp)] at h2
          calc (1 / (18 * C_qp * S.lamC⁻¹)) / D.L ^ 12
              = (S.lamC / 2) / D.L ^ 12 / (9 * C_qp) := by field_simp [hCqp_pos.ne', hlamC_pos.ne', (pow_pos hLpos 12).ne']; ring
            _ ≤ κ_f ^ (7 / 8 : ℝ) := h2
        have h4 : D.L ^ (-13 : ℝ) ≤ (1 / (18 * C_qp * S.lamC⁻¹)) / D.L ^ 12 := by
          rw [rpow_neg hLpos.le, show (13 : ℝ) = (13 : ℕ) by norm_num, rpow_natCast, inv_eq_one_div,
            div_div, one_div_le_one_div (pow_pos hLpos 13) (by positivity)]
          have : D.L ^ 13 = D.L * D.L ^ 12 := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right hK_18 (pow_pos hLpos 12).le
        exact h4.trans h3
      have hrp := rpow_le_rpow (rpow_nonneg hLpos.le _) h78_lo (by norm_num : (0 : ℝ) ≤ 8 / 7)
      rw [← rpow_mul hLpos.le, ← rpow_mul hκf_pos.le] at hrp
      have h781 : (7 / 8 : ℝ) * (8 / 7 : ℝ) = 1 := by norm_num
      rw [h781, rpow_one] at hrp
      exact (rpow_le_rpow_of_exponent_le hL1 (by norm_num : (-25 : ℝ) ≤ -13 * (8 / 7))).trans hrp
  have hell_f : ellRaw κ_f ≤ 26 * D.L := by
    have h1 : 1 / κ_f ≤ D.L ^ (25 : ℝ) := by
      rw [one_div, ← rpow_neg_one, ← neg_neg (25 : ℝ), rpow_neg hLpos.le]
      rw [rpow_neg_one]
      exact inv_anti₀ (rpow_pos_of_pos hLpos _) hκf_lo
    have hlog : log (1 / κ_f) ≤ 25 * log D.L := by
      calc log (1 / κ_f) ≤ log (D.L ^ (25 : ℝ)) := log_le_log (one_div_pos.2 hκf_pos) h1
        _ = 25 * log D.L := log_rpow hLpos _
    have hlog_le : log D.L ≤ D.L := (Real.log_le_sub_one_of_pos hLpos).trans (by linarith)
    unfold ellRaw
    have hmax : max (log (1 / κ_f)) 0 ≤ 25 * D.L := max_le (by linarith) (by positivity)
    linarith
  have hfg_bd : ‖frozenGrowCoord hS κ_f‖ ≤ D.L ^ (28 : ℝ) := by
    have h1 := hCfg hκf_pos hΔf
    have h1κf : 1 + κ_f⁻¹ ≤ 2 * D.L ^ (25 : ℝ) := by
      have hinv : κ_f⁻¹ ≤ D.L ^ (25 : ℝ) := by
        rw [← neg_neg (25 : ℝ), rpow_neg hLpos.le]; exact inv_anti₀ (rpow_pos_of_pos hLpos _) hκf_lo
      have h1L : 1 ≤ D.L ^ (25 : ℝ) := one_le_rpow hL1 (by norm_num)
      linarith
    calc ‖frozenGrowCoord hS κ_f‖ ≤ C_fg * (1 + κ_f⁻¹) * ellRaw κ_f := h1
      _ ≤ C_fg * (2 * D.L ^ (25 : ℝ)) * (26 * D.L) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1κf hCfg_pos.le) hell_f (ellRaw_pos _).le (by positivity)
      _ = (C_fg * 52) * (D.L ^ (25 : ℝ) * D.L) := by ring
      _ ≤ D.L * (D.L ^ (25 : ℝ) * D.L) := mul_le_mul_of_nonneg_right hCfg_52 (by positivity)
      _ = D.L ^ (27 : ℝ) := by
          rw [← rpow_add_one hLpos.ne', mul_comm, ← rpow_add_one hLpos.ne']; norm_num
      _ ≤ D.L ^ (28 : ℝ) := rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  -- Extract supercritical alignment `u_hom` on `[s_mid, D.s_e]` from `halign_c hsup 1`!
  set s_mid : ℝ := (D.s_b + D.s_e) / 2
  have hsb_lt_se : D.s_b < D.s_e := D.sb_lt_se hS
  have hsb_lt_smid : D.s_b < s_mid := by dsimp [s_mid]; linarith
  have hsmid_lt_se : s_mid < D.s_e := by dsimp [s_mid]; linarith
  have hsmid_I : s_mid ∈ I := ⟨D.hs0_lt_sb.le.trans hsb_lt_smid.le, hsmid_lt_se.le⟩
  obtain ⟨u_hom, hu_se, hu_bd, hu_al⟩ := halign_c hsup 1
  -- Bound `|γ - 1| ≤ D.L ^ (C_pass + 30) / D.Q ≤ 1 / 2`!
  have hγ_err : |γ - 1| ≤ D.L ^ (C_pass + 30) / D.Q := by
    have h1 := hu_al D.s_e (right_mem_Icc.2 hsmid_lt_se.le)
    rw [hu_se, one_smul, abs_one, mul_one] at h1
    have heq : γ - 1 = frozenGrowCoord hS κ_f (vSol_c (fun _ => 0) 1 D.s_e - (qOfL2 hS κ_f 0, pOfL2 hS κ_f 0)) := by
      dsimp only [γ]; rw [map_sub, (frozenGrowCoord_props hS hκf_pos hΔf).1]
    rw [heq]
    calc |frozenGrowCoord hS κ_f (vSol_c (fun _ => 0) 1 D.s_e - (qOfL2 hS κ_f 0, pOfL2 hS κ_f 0))|
        ≤ ‖frozenGrowCoord hS κ_f‖ * ‖vSol_c (fun _ => 0) 1 D.s_e - (qOfL2 hS κ_f 0, pOfL2 hS κ_f 0)‖ :=
          (frozenGrowCoord hS κ_f).le_opNorm _
      _ ≤ D.L ^ (28 : ℝ) * (D.L ^ C_pass / D.Q) := mul_le_mul hfg_bd h1 (norm_nonneg _) (by positivity)
      _ = (D.L ^ (28 : ℝ) * D.L ^ C_pass) / D.Q := by ring
      _ = D.L ^ (C_pass + 28) / D.Q := by rw [← rpow_add hLpos]; congr 2; ring
      _ ≤ D.L ^ (C_pass + 30) / D.Q := div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le hL1 (by linarith)) hQpos.le
  have hγ_ge_half : 1 / 2 ≤ γ := by
    linarith [(abs_le.1 (hγ_err.trans hsmall_γ)).1]
  refine ⟨hΔf, hzf_lo, hκf_lo, hell_f, hfg_bd, ⟨u_hom, hu_se, hu_bd, hu_al⟩, hγ_ge_half, hγ_err, ?_⟩
  intro j hj W_re_f W_im_f hMre hMim hev_re hodd_re hev_im hodd_im
  obtain ⟨Wre_can, Wim_can, _, hWcan_props⟩ := hlift_fam hκf_pos le_rfl hΔf
  have hWcan := hWcan_props j hj
  -- First show `(W_re_f, W_im_f) = (Wre_can j hj, Wim_can j hj)` via kernel uniqueness!
  have huniq_W : W_re_f = Wre_can j hj ∧ W_im_f = Wim_can j hj := by
    let dre := W_re_f - Wre_can j hj
    let dim := W_im_f - Wim_can j hj
    have hlo := hS.strip.lo_pos; have hlt := hS.strip.lo_lt_hi
    have hMdre : graphOpSingle hS j hκf_pos 0 dre = (-S.zOf κ_f 0) • dim := by
      dsimp [dre, dim]; rw [map_sub, hMre, hWcan.2.1, smul_sub]
    have hMdim : graphOpSingle hS j hκf_pos 0 dim = S.zOf κ_f 0 • dre := by
      dsimp [dre, dim]; rw [map_sub, hMim, hWcan.2.2.1, smul_sub]
    have hp1 : toPair1CLM hS j (dre, dim) = 0 := by
      apply Prod.ext <;> simp [toPair1CLM_apply, dre, dim, hev_im, hodd_re, hWcan.2.2.2.2.1, hWcan.2.2.2.2.2.1]
    have hp2 : toPair2CLM hS j (dre, dim) = 0 := by
      apply Prod.ext <;> simp [toPair2CLM_apply, dre, dim, κ_f, hev_re, hodd_im, hWcan.2.2.2.1, hWcan.2.2.2.2.2.2.1]
    have hsq := toPair_norm_sq_sum hS j (dre, dim)
    rw [hp1, hp2] at hsq; simp only [Prod.fst_zero, Prod.snd_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero] at hsq
    have hnn1 : 0 ≤ ∫ y in symE S.P.lo S.P.hi,
        (S.P.φ y * ((H1D.derivL2CLM hlo hlt j 0 dre : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2 :=
      setIntegral_nonneg (measurableSet_symE hlo) fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ ∫ y in symE S.P.lo S.P.hi,
        (S.P.φ y * ((H1D.derivL2CLM hlo hlt j 0 dim : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2 :=
      setIntegral_nonneg (measurableSet_symE hlo) fun _ _ => sq_nonneg _
    have hint_zero : ∀ u : H1D S.P.lo S.P.hi j,
        (∫ y in symE S.P.lo S.P.hi,
          (S.P.φ y * ((H1D.derivL2CLM hlo hlt j 0 u : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2) = 0 →
        ∀ᵐ y ∂(volume.restrict (symE S.P.lo S.P.hi)),
          S.P.p y * H1D.derivRep S.P.lo S.P.hi j u 0 y = 0 := fun u hu0 => by
      have : IsFiniteMeasure (volume.restrict (symE S.P.lo S.P.hi)) := isFiniteMeasure_symE hlo
      obtain ⟨Mφ, hMφ⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn hS.strip.φ_smooth.continuous.continuousOn
      have hint : IntegrableOn (fun y => (S.P.φ y * ((H1D.derivL2CLM hlo hlt j 0 u : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2)
          (symE S.P.lo S.P.hi) volume := by
        refine ((Lp.memLp (H1D.derivL2CLM hlo hlt j 0 u)).integrable_sq.const_mul (max Mφ 0 ^ 2)).mono'
          ((hS.strip.φ_smooth.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)).pow 2) ?_
        filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
        have h1 : |S.P.φ y| ≤ max Mφ 0 := (show |S.P.φ y| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ y hy).trans (le_max_left _ _)
        exact mul_le_mul_of_nonneg_right (by nlinarith [abs_le.1 h1, le_max_right Mφ 0]) (sq_nonneg _)
      have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint).1 hu0
      filter_upwards [hae0, H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) u] with y hy1 hy2
      have hsq0 : S.P.φ y * ((H1D.derivL2CLM hlo hlt j 0 u : L2E S.P.lo S.P.hi) : ℝ → ℝ) y = 0 :=
        sq_eq_zero_iff.1 hy1
      unfold Profile.p; rw [← hy2]; linear_combination Real.sign y * S.P.φ y * hsq0
    have hpdre := hint_zero dre (by linarith)
    have hpdim := hint_zero dim (by linarith)
    have hconv_dre : ∀ y, (∫ t in symE S.P.lo S.P.hi, gkerRaw κ_f (y - t) * (S.P.p t * H1D.derivRep S.P.lo S.P.hi j dre 0 t)) = 0 := fun y =>
      integral_eq_zero_of_ae (by filter_upwards [hpdre] with t ht; rw [ht, mul_zero]; rfl)
    have hconv_dim : ∀ y, (∫ t in symE S.P.lo S.P.hi, gkerRaw κ_f (y - t) * (S.P.p t * H1D.derivRep S.P.lo S.P.hi j dim 0 t)) = 0 := fun y =>
      integral_eq_zero_of_ae (by filter_upwards [hpdim] with t ht; rw [ht, mul_zero]; rfl)
    have hzero_ae : ∀ᵐ y ∂(volume.restrict (symE S.P.lo S.P.hi)),
        H1D.derivRep S.P.lo S.P.hi j dre 0 y = 0 ∧ H1D.derivRep S.P.lo S.P.hi j dim 0 y = 0 := by
      have h1 := graphOpSingle_derivRep_zero hS j hκf_pos 0 dre
      have h2 := graphOpSingle_derivRep_zero hS j hκf_pos 0 dim
      rw [hMdre, map_smul] at h1; rw [hMdim, map_smul] at h2
      filter_upwards [h1, h2, Lp.coeFn_smul (-S.zOf κ_f 0) (H1D.derivL2CLM hlo hlt j 0 dim),
        Lp.coeFn_smul (S.zOf κ_f 0) (H1D.derivL2CLM hlo hlt j 0 dre),
        H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) dre,
        H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) dim] with y ha hb hc hd he hf
      rw [hc, Pi.smul_apply, smul_eq_mul, hf, hconv_dre y, sub_zero] at ha
      rw [hd, Pi.smul_apply, smul_eq_mul, he, hconv_dim y, sub_zero] at hb
      have hden : 0 < S.UB 0 y ^ 2 + S.zOf κ_f 0 ^ 2 := by positivity
      have hre0 : (S.UB 0 y ^ 2 + S.zOf κ_f 0 ^ 2) * H1D.derivRep S.P.lo S.P.hi j dre 0 y = 0 := by
        linear_combination S.UB 0 y * ha.symm + S.zOf κ_f 0 * hb
      have him0 : (S.UB 0 y ^ 2 + S.zOf κ_f 0 ^ 2) * H1D.derivRep S.P.lo S.P.hi j dim 0 y = 0 := by
        linear_combination S.UB 0 y * hb.symm - S.zOf κ_f 0 * ha
      exact ⟨(mul_eq_zero.1 hre0).resolve_left hden.ne', (mul_eq_zero.1 him0).resolve_left hden.ne'⟩
    have hdre0 : dre = 0 := H1D.ext_of_derivL2_zero hlo hlt j (by
      rw [map_zero]; ext1
      filter_upwards [H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) dre,
        Lp.coeFn_zero ℝ 2 (volume.restrict (symE S.P.lo S.P.hi)), hzero_ae] with y h1 h2 h3
      rw [h1, h2, h3.1]; rfl)
    have hdim0 : dim = 0 := H1D.ext_of_derivL2_zero hlo hlt j (by
      rw [map_zero]; ext1
      filter_upwards [H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) dim,
        Lp.coeFn_zero ℝ 2 (volume.restrict (symE S.P.lo S.P.hi)), hzero_ae] with y h1 h2 h3
      rw [h1, h2, h3.2]; rfl)
    exact ⟨sub_eq_zero.1 hdre0, sub_eq_zero.1 hdim0⟩
  -- Bound `‖(W_re_f, -W_im_f)‖ ≤ D.L ^ E_lift_f`!
  set Z_f1 : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j := (W_re_f, -W_im_f)
  have hZf1_norm : ‖Z_f1‖ ≤ D.L ^ E_lift_f := by
    have hz_hi : S.zOf κ_f 0 ≤ C_qp * (26 * D.L) := by
      have h1 := (hCqp hκf_pos le_rfl hΔf).2
      rw [add_zero, mul_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hell_f hCqp_pos.le)
    have h1Bz : 1 + 0 + S.zOf κ_f 0 ≤ D.L ^ (2 : ℝ) := by
      calc 1 + 0 + S.zOf κ_f 0 ≤ 1 * D.L + (26 * C_qp) * D.L := by linarith
        _ = (1 + 26 * C_qp) * D.L := by ring
        _ ≤ D.L * D.L := mul_le_mul_of_nonneg_right hK1 hLpos.le
        _ = D.L ^ (2 : ℝ) := by norm_cast; ring
    have h1κf : 1 + κ_f⁻¹ ≤ 2 * D.L ^ (25 : ℝ) := by
      have hinv : κ_f⁻¹ ≤ D.L ^ (25 : ℝ) := by
        rw [← neg_neg (25 : ℝ), rpow_neg hLpos.le]; exact inv_anti₀ (rpow_pos_of_pos hLpos _) hκf_lo
      have h1L : 1 ≤ D.L ^ (25 : ℝ) := one_le_rpow hL1 (by norm_num)
      linarith
    have hqp_f : ‖qOfL2 hS κ_f 0‖ + ‖pOfL2 hS κ_f 0‖ ≤ (104 * C_qp) * D.L ^ (39 : ℝ) := by
      have h1 := (hCqp hκf_pos le_rfl hΔf).1
      rw [add_zero, mul_one] at h1
      have hzinv : (S.zOf κ_f 0)⁻¹ ≤ D.L ^ (13 : ℝ) := by
        rw [← neg_neg (13 : ℝ), rpow_neg hLpos.le]; exact inv_anti₀ (rpow_pos_of_pos hLpos _) hzf_lo
      have h1z : 1 + (S.zOf κ_f 0)⁻¹ ≤ 2 * D.L ^ (13 : ℝ) := by
        have : 1 ≤ D.L ^ (13 : ℝ) := one_le_rpow hL1 (by norm_num); linarith
      calc _ ≤ C_qp * (2 * D.L ^ (13 : ℝ)) * (2 * D.L ^ (25 : ℝ)) * (26 * D.L) :=
            h1.trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1z hCqp_pos.le) h1κf (by positivity) (by positivity))
              hell_f (ellRaw_pos _).le (by positivity))
        _ = (104 * C_qp) * ((D.L ^ (13 : ℝ) * D.L ^ (25 : ℝ)) * D.L) := by ring
        _ = (104 * C_qp) * D.L ^ (39 : ℝ) := by rw [← rpow_add hLpos, ← rpow_add_one hLpos.ne']; norm_num
    have hZ_le : ‖Z_f1‖ ≤ ‖Wre_can j hj‖ + ‖Wim_can j hj‖ := by
      change ‖(W_re_f, -W_im_f)‖ ≤ _; rw [huniq_W.1, huniq_W.2, Prod.norm_def, norm_neg]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    have hpow1 : (1 + 0 + S.zOf κ_f 0) ^ ((2 * m + 1) * m) ≤ D.L ^ (2 * ((2 * m + 1) * m : ℝ)) := by
      calc _ ≤ (D.L ^ (2 : ℝ)) ^ ((2 * m + 1) * m) := pow_le_pow_left₀ (by linarith) h1Bz _
        _ = D.L ^ (2 * ((2 * m + 1) * m : ℝ)) := by rw [← rpow_natCast (D.L ^ (2 : ℝ)), ← rpow_mul hLpos.le]; push_cast; rfl
    have hpow2 : (1 + κ_f⁻¹) ^ (m + 1) ≤ (2 : ℝ) ^ (m + 1) * D.L ^ (25 * ((m + 1 : ℕ) : ℝ)) := by
      calc _ ≤ (2 * D.L ^ (25 : ℝ)) ^ (m + 1) := pow_le_pow_left₀ (by positivity) h1κf _
        _ = (2 : ℝ) ^ (m + 1) * D.L ^ (25 * ((m + 1 : ℕ) : ℝ)) := by
            rw [mul_pow, ← rpow_natCast (D.L ^ (25 : ℝ)), ← rpow_mul hLpos.le]
    calc ‖Z_f1‖ ≤ ‖Wre_can j hj‖ + ‖Wim_can j hj‖ := hZ_le
      _ ≤ C_lift * (1 + 0 + S.zOf κ_f 0) ^ ((2 * m + 1) * m) * (1 + κ_f⁻¹) ^ (m + 1) *
            (‖qOfL2 hS κ_f 0‖ + ‖pOfL2 hS κ_f 0‖) := hWcan.2.2.2.2.2.2.2
      _ ≤ C_lift * D.L ^ (2 * ((2 * m + 1) * m : ℝ)) * ((2 : ℝ) ^ (m + 1) * D.L ^ (25 * ((m + 1 : ℕ) : ℝ))) *
            ((104 * C_qp) * D.L ^ (39 : ℝ)) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpow1 hClift_pos.le) hpow2 (by positivity) (by positivity))
            hqp_f (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = (C_lift * (2 : ℝ) ^ (m + 1) * (104 * C_qp)) *
            ((D.L ^ (2 * ((2 * m + 1) * m : ℝ)) * D.L ^ (25 * ((m + 1 : ℕ) : ℝ))) * D.L ^ (39 : ℝ)) := by ring
      _ ≤ D.L * D.L ^ (2 * ((2 * m + 1) * m : ℝ) + 25 * ((m + 1 : ℕ) : ℝ) + 39) := by
          rw [← rpow_add hLpos, ← rpow_add hLpos]
          exact mul_le_mul_of_nonneg_right hK_lift (by positivity)
      _ = D.L ^ (1 + (2 * ((2 * m + 1) * m : ℝ) + 25 * ((m + 1 : ℕ) : ℝ) + 39)) := by
          rw [mul_comm D.L, ← rpow_add_one hLpos.ne', add_comm]
      _ ≤ D.L ^ E_lift_f := rpow_le_rpow_of_exponent_le hL1 (by
          have h0m : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          dsimp [E_lift_f]; nlinarith only [h0m])
  exact hZf1_norm

set_option maxHeartbeats 800000 in
/-- Helper 4 for `mid_freq_graph_solver`: sharp `[s_mid, D.s_e]` `H1D j` alignment of `Z_hom1 j hj`
against the frozen eigenlift `(W_re_f, -W_im_f)`. -/
theorem mid_freq_terminal_align {S : Shear} {c C cr Cr α₀ C_fr : ℝ} (hS : GoodShear S c C)
    (hα₀ : 0 < α₀) (hCfr : 0 ≤ C_fr) (m : ℕ) (D : SmoothCoeffsData S cr Cr α₀ C_fr)
    {k : ℝ} (hk_lo : D.Q ^ (-3010 : ℝ) ≤ k) (hk_hi : k ≤ 3 / 2)
    (_hsup : D.h ≤ S.sigma (k * D.lamf) 0)
    (C_pass C_qp C_p C_op_dk C_op_k : ℝ)
    (hCpass_pos : 0 < C_pass) (hCqp_pos : 0 < C_qp) (hCp_pos : 0 < C_p)
    (hCopdk_nn : 0 ≤ C_op_dk) (hCopk_nn : 0 ≤ C_op_k)
    (hCqp : ∀ {κ B : ℝ}, 0 < κ → 0 ≤ B → S.Delta κ B < 0 →
      ‖qOfL2 hS κ B‖ + ‖pOfL2 hS κ B‖ ≤ C_qp * (1 + (S.zOf κ B)⁻¹) * (1 + B) * (1 + κ⁻¹) * ellRaw κ ∧
      S.zOf κ B ≤ C_qp * (1 + B) * ellRaw κ)
    (hCp : ∀ {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B),
      ‖opDCLM hS hκ hB‖ ≤ C_p * (1 + B) * ellRaw κ ∧ ‖opKCLM hS hκ hB‖ ≤ C_p * (1 + B) * ellRaw κ)
    (hCopdk : ∀ {κ' κ B' B : ℝ} (hκ' : 0 < κ') (hκ : 0 < κ) (hB' : 0 ≤ B') (hB : 0 ≤ B),
      ‖opDCLM hS hκ hB - opDCLM hS hκ' hB'‖ ≤ C_op_dk * (|B - B'| + |κ - κ'| / min κ' κ))
    (hCopk : ∀ {κ' κ B' B : ℝ} (hκ' : 0 < κ') (hκ : 0 < κ) (hB' : 0 ≤ B') (hB : 0 ≤ B),
      ‖opKCLM hS hκ hB - opKCLM hS hκ' hB'‖ ≤ C_op_k * (|B - B'| + |κ - κ'| / min κ' κ))
    (K_rec : Fin (m + 1) → ℝ) (hKrec_pos : ∀ r, 0 < K_rec r)
    (hKrec : ∀ j : Fin (m + 1),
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
          ‖ab s‖ / wt s ≤ K_rec j * (1 + ∫ t in s_a..s_b, κ t * (1 + B t)) ^ j.1 *
            (‖ab ⟨s_star, hss⟩‖ / wt s_star +
              ∫ t in s_a..s_b,
                (‖toPair1CLM hS j.1 (ab (Set.projIcc s_a s_b hsab t))‖ +
                 ‖toPair2CLM hS j.1 (ab (Set.projIcc s_a s_b hsab t))‖ + ‖F t‖) / wt t))
    (C_lip : Fin (m + 1) → ℝ) (hClip_nn : ∀ r, 0 ≤ C_lip r)
    (hClip : ∀ j : Fin (m + 1),
      ∀ {κ' κ : ℝ} (hκ' : 0 < κ') (hκ : 0 < κ) (B' B : ℝ),
        ‖graphOpPair hS j.1 hκ B - graphOpPair hS j.1 hκ' B'‖ ≤
          C_lip j * (|κ - κ'| * (1 + |B| + (min κ' κ)⁻¹) + κ' * |B - B'| +
            max κ' κ * log (max κ' κ / min κ' κ)))
    (K_big C_raw : ℝ) (hKbig_ge101 : 101 ≤ K_big) (hCraw_pos : 0 < C_raw)
    (hL_exp2 : exp 2 ≤ D.L)
    (hL_expα : max (exp (4 / α₀ + 1)) ((32 * (C_raw + (25 * ((m + 1 : ℕ) : ℝ) + 45 + 15 * ((2 * m + 1) * m : ℝ)) + 10) / α₀ + 1) ^ 2) ≤ D.L)
    (hL_le_Q : D.L ≤ D.Q)
    (hL_C_le_Q : D.L ^ ((C_pass + C_fr + (25 * ((m + 1 : ℕ) : ℝ) + 45 + 15 * ((2 * m + 1) * m : ℝ)) + 14 * (m : ℝ) + 220) +
      (25 * ((m + 1 : ℕ) : ℝ) + 45 + 15 * ((2 * m + 1) * m : ℝ)) + 40) ≤ (1 / (16 * K_big)) * D.Q)
    (hK_lip : ((∑ j : Fin (m + 1), C_lip j) + 1) * (12 + 3 / 2 * S.lamC) ≤ D.L ^ (2 : ℝ))
    (hK_dk : 81 * C_p + (C_op_dk + C_op_k) * (3 / 2 * S.lamC + 3) ≤ D.L)
    (hK_104 : 104 * C_qp ≤ D.L)
    (h16α : 1 + 6 * α₀ ≤ D.L)
    (hK_const : ((∑ j : Fin (m + 1), K_rec j) + 1) * (3 + 4 * S.lamC⁻¹) ≤ D.L ^ (2 : ℝ))
    (s_anc : ℝ) (hsanc_all : s_anc ∈ Icc D.s₀ D.s_e)
    (vSol_c : (ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) → ℝ → ℝ →
      L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi)
    (hode_c_01 : let hk : 0 < k := lt_of_lt_of_le (rpow_pos_of_pos D.Q_pos _) hk_lo
      let M_mode := D.toSmoothMode hk le_rfl (D.s0_lt_se hS) le_rfl
      ∀ t ∈ Icc D.s₀ D.s_e, HasDerivWithinAt (vSol_c (fun _ => 0) 1)
        (pairOp (M_mode.κ t) (opDExt hS M_mode t) (opKExt hS M_mode t) (vSol_c (fun _ => 0) 1 t) + 0)
        (Icc D.s₀ D.s_e) t)
    (u_hom : ℝ → ℝ)
    (hu_bd : ∀ t ∈ Icc ((D.s_b + D.s_e) / 2) D.s_e, |u_hom t| ≤ |1| * exp (-(D.h * (D.s_e - t) / 2)))
    (hu_al : ∀ t ∈ Icc ((D.s_b + D.s_e) / 2) D.s_e,
      ‖vSol_c (fun _ => 0) 1 t - u_hom t • (qOfL2 hS (k * D.lamf) 0, pOfL2 hS (k * D.lamf) 0)‖ ≤
        (D.L ^ C_pass / D.Q) * |1|)
    (hΔf : S.Delta (k * D.lamf) 0 < 0)
    (hzf_lo : D.L ^ (-13 : ℝ) ≤ S.zOf (k * D.lamf) 0)
    (hκf_lo : D.L ^ (-25 : ℝ) ≤ k * D.lamf)
    (hell_f : ellRaw (k * D.lamf) ≤ 26 * D.L)
    (hfg_bd : ‖frozenGrowCoord hS (k * D.lamf)‖ ≤ D.L ^ (28 : ℝ))
    (hγ_err : |frozenGrowCoord hS (k * D.lamf) (vSol_c (fun _ => 0) 1 D.s_e) - 1| ≤ D.L ^ (C_pass + 30) / D.Q)
    (j : ℕ) (hj : j ≤ m)
    (Z_hom1_j : C(Icc D.s₀ D.s_e, H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j))
    (hZhom1_mild : ∀ t : Icc D.s₀ D.s_e, Z_hom1_j t = Z_hom1_j ⟨s_anc, hsanc_all⟩ +
      ∫ τ in s_anc..(t : ℝ),
        ((if h : 0 < k * D.lam τ then graphOpPair hS j h (D.B τ) else 0)
          (Z_hom1_j (Set.projIcc D.s₀ D.s_e (D.s0_lt_se hS).le τ)) + 0))
    (hZhom1_pairs : ∀ s : Icc D.s₀ D.s_e,
      toPair2CLM hS j (Z_hom1_j s) = vSol_c (fun _ => 0) 1 s ∧ toPair1CLM hS j (Z_hom1_j s) = 0)
    (hZhom1_bd : ∀ s : Icc D.s₀ D.s_e, ‖Z_hom1_j s‖ / D.wt s ≤ D.Q ^ C_raw)
    (W_re_f W_im_f : H1D S.P.lo S.P.hi j)
    (hMre : graphOpSingle hS j (mul_pos (lt_of_lt_of_le (rpow_pos_of_pos D.Q_pos _) hk_lo) (D.lamf_pos hS)) 0 W_re_f =
      (-S.zOf (k * D.lamf) 0) • W_im_f)
    (hMim : graphOpSingle hS j (mul_pos (lt_of_lt_of_le (rpow_pos_of_pos D.Q_pos _) hk_lo) (D.lamf_pos hS)) 0 W_im_f =
      S.zOf (k * D.lamf) 0 • W_re_f)
    (hev_re : evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_re_f) = qOfL2 hS (k * D.lamf) 0)
    (hodd_re : oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_re_f) = 0)
    (hev_im : evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_im_f) = 0)
    (hodd_im : oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_im_f) = pOfL2 hS (k * D.lamf) 0)
    (hZf1_norm : ‖(W_re_f, -W_im_f)‖ ≤ D.L ^ (25 * ((m + 1 : ℕ) : ℝ) + 45 + 15 * ((2 * m + 1) * m : ℝ))) :
    let E_lift_f : ℝ := 25 * ((m + 1 : ℕ) : ℝ) + 45 + 15 * ((2 * m + 1) * m : ℝ)
    let C_al_base : ℝ := C_pass + C_fr + E_lift_f + 14 * (m : ℝ) + 220
    ‖Z_hom1_j ⟨D.s_e, right_mem_Icc.2 (D.s0_lt_se hS).le⟩ - (W_re_f, -W_im_f)‖ ≤
      D.L ^ (C_al_base + E_lift_f + 10) / D.Q := by
  have hQpos : 0 < D.Q := D.Q_pos
  have hQ1 : 1 ≤ D.Q := D.Q_ge_one
  have hLpos : 0 < D.L := D.L_pos
  have hL1 : 1 ≤ D.L := D.hL_ge
  have hk : 0 < k := lt_of_lt_of_le (rpow_pos_of_pos hQpos _) hk_lo
  set κ_f : ℝ := k * D.lamf
  have hκf_pos : 0 < κ_f := mul_pos hk (D.lamf_pos hS)
  have hlamC_pos : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hκf_hi : κ_f ≤ (3 / 2 : ℝ) * S.lamC :=
    mul_le_mul hk_hi D.hlamf_lt.le (D.lamf_pos hS).le (by norm_num)
  have hs0e : D.s₀ < D.s_e := D.s0_lt_se hS
  let I := Icc D.s₀ D.s_e
  let proj := Set.projIcc D.s₀ D.s_e hs0e.le
  let M_mode := D.toSmoothMode hk le_rfl hs0e le_rfl
  let HPair := L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi
  let pairAop : ℝ → (HPair →L[ℝ] HPair) := fun τ => pairOp (M_mode.κ τ) (opDExt hS M_mode τ) (opKExt hS M_mode τ)
  have hpairA_cont : ContinuousOn pairAop I := continuousOn_pairOpExt hS M_mode
  obtain ⟨M_pA0, hMpA0⟩ := isCompact_Icc.exists_bound_of_continuousOn hpairA_cont
  have hpairA_bd : ∀ τ ∈ I, ‖pairAop τ‖ ≤ max M_pA0 0 := fun τ hτ => (hMpA0 τ hτ).trans (le_max_left _ _)
  have hwt_min : 0 < D.wt D.s₀ := D.wt_pos D.s₀
  have hwt_ge0 : ∀ τ ∈ I, D.wt D.s₀ ≤ D.wt τ := fun τ hτ => D.wt_mono hS hτ.1
  have hκ_cont : ContinuousOn (fun τ => k * D.lam τ) I :=
    continuousOn_const.mul (fun t ht => (D.hlam_deriv t ht).continuousWithinAt)
  have hB_cont : ContinuousOn D.B I := fun t ht => (D.hB_deriv t ht).continuousWithinAt
  have hκ_pos : ∀ τ ∈ I, 0 < k * D.lam τ := fun τ hτ => mul_pos hk (D.hlam_pos τ hτ)
  have hB_nn : ∀ τ ∈ I, 0 ≤ D.B τ := fun τ hτ => (D.hB_pos τ hτ).le
  let Aop : ∀ r : ℕ, ℝ → ((H1D S.P.lo S.P.hi r × H1D S.P.lo S.P.hi r) →L[ℝ]
      (H1D S.P.lo S.P.hi r × H1D S.P.lo S.P.hi r)) :=
    fun r τ => if h : 0 < k * D.lam τ then graphOpPair hS r h (D.B τ) else 0
  have hA_cont : ∀ r : ℕ, ContinuousOn (Aop r) I := fun r =>
    continuousOn_graphOpPair_path hS r hκ_cont hB_cont hκ_pos
  have hint_A : ∀ (r : ℕ) (z : C(I, H1D S.P.lo S.P.hi r × H1D S.P.lo S.P.hi r))
      (F : ℝ → H1D S.P.lo S.P.hi r × H1D S.P.lo S.P.hi r) (M : ℝ),
      AEStronglyMeasurable F (volume.restrict I) → (∀ τ ∈ I, ‖F τ‖ ≤ M) →
      ∀ s₁ s₂ : ℝ, s₁ ∈ I → s₂ ∈ I →
        IntervalIntegrable (fun τ => Aop r τ (z (proj τ)) + F τ) volume s₁ s₂ := by
    intro r z F M hFm hFb s₁ s₂ hs₁ hs₂
    have hAz_c : ContinuousOn (fun τ => Aop r τ (z (proj τ))) I :=
      (hA_cont r).clm_apply (z.continuous.comp continuous_projIcc).continuousOn
    have hAz_ii : IntervalIntegrable (fun τ => Aop r τ (z (proj τ))) volume s₁ s₂ :=
      (hAz_c.mono (uIcc_subset_Icc hs₁ hs₂)).intervalIntegrable
    have hF_ii : IntervalIntegrable F volume s₁ s₂ := by
      rw [intervalIntegrable_iff]
      exact IntegrableOn.mono_set (memLp_one_iff_integrable.1 (memLp_one_Icc_of_bdd hFm hFb))
        (Ioc_subset_Icc_self.trans (uIcc_subset_Icc hs₁ hs₂))
    exact hAz_ii.add hF_ii
  set K_max : ℝ := (∑ r : Fin (m + 1), K_rec r) + 1
  set Lip_max : ℝ := (∑ r : Fin (m + 1), C_lip r) + 1
  have hKm_pos : 0 < K_max := by
    dsimp [K_max]; linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (m + 1)))) fun r _ => (hKrec_pos r).le]
  have hLm_pos : 0 < Lip_max := by
    dsimp [Lip_max]; linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (m + 1)))) fun r _ => hClip_nn r]
  have hh_pos : 0 < D.h := D.h_pos hS
  set E_lift_f : ℝ := 25 * ((m + 1 : ℕ) : ℝ) + 45 + 15 * ((2 * m + 1) * m : ℝ)
  set C_al_base : ℝ := C_pass + C_fr + E_lift_f + 14 * (m : ℝ) + 220
  set γ : ℝ := frozenGrowCoord hS κ_f (vSol_c (fun _ => 0) 1 D.s_e)
  set s_mid : ℝ := (D.s_b + D.s_e) / 2
  have hsb_lt_se : D.s_b < D.s_e := D.sb_lt_se hS
  have hsb_lt_smid : D.s_b < s_mid := by dsimp [s_mid]; linarith
  have hsmid_lt_se : s_mid < D.s_e := by dsimp [s_mid]; linarith
  have hsmid_I : s_mid ∈ I := ⟨D.hs0_lt_sb.le.trans hsb_lt_smid.le, hsmid_lt_se.le⟩
  set Z_f1 : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j := (W_re_f, -W_im_f)
  have hKbig_pos : 0 < K_big := by linarith only [hKbig_ge101]
  have hd_v := hode_c_01
  let I_mid := Icc s_mid D.s_e
  have hsub_mid : I_mid ⊆ I := Icc_subset_Icc hsmid_I.1 le_rfl
  have hsub_be : I_mid ⊆ Icc D.s_b D.s_e := Icc_subset_Icc hsb_lt_smid.le le_rfl
  let u_tilde : ℝ → ℝ := fun t => frozenGrowCoord hS κ_f (vSol_c (fun _ => 0) 1 t)
  let u_tilde' : ℝ → ℝ := fun t => frozenGrowCoord hS κ_f (pairAop t (vSol_c (fun _ => 0) 1 t))
  have hdu_tilde : ∀ t ∈ I_mid, HasDerivWithinAt u_tilde (u_tilde' t) I_mid t := fun t ht => by
    have h1 := ((frozenGrowCoord hS κ_f).hasFDerivAt.comp_hasDerivWithinAt t ((hd_v t (hsub_mid ht)).mono hsub_mid))
    rw [add_zero] at h1; exact h1
  have hu_tilde_cont : ContinuousOn u_tilde I_mid := fun t ht => (hdu_tilde t ht).continuousWithinAt
  have hu_tilde'_cont : ContinuousOn u_tilde' I_mid :=
    (frozenGrowCoord hS κ_f).continuous.comp_continuousOn
      ((hpairA_cont.mono hsub_mid).clm_apply (fun t ht => ((hd_v t (hsub_mid ht)).continuousWithinAt).mono hsub_mid))
  -- Eigenproperties of `Z_f1 = (W_re_f, -W_im_f)`!
  have hZf1_eig : graphOpPair hS j hκf_pos 0 Z_f1 = S.sigma κ_f 0 • Z_f1 ∧
      toPair2CLM hS j Z_f1 = (qOfL2 hS κ_f 0, pOfL2 hS κ_f 0) ∧ toPair1CLM hS j Z_f1 = 0 := by
    have hep := eigenLiftPair_props hS j hκf_pos (qOfL2 hS κ_f 0) (pOfL2 hS κ_f 0)
      hMre hMim hev_re hodd_re hev_im hodd_im 1 0
    have hZ_eq : Z_f1 = ((1 : ℝ) • W_re_f - (0 : ℝ) • W_im_f, -((0 : ℝ) • W_re_f + (1 : ℝ) • W_im_f)) := by
      apply Prod.ext <;> simp [Z_f1]
    dsimp only at hep
    rw [← hZ_eq, one_smul, neg_zero, zero_smul] at hep
    exact hep
  -- Define `W_tilde ∈ C(I_mid, H1D j × H1D j)` and its continuous forcing `R_W`!
  let W_tilde : C(I_mid, H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) :=
    ⟨fun t => Z_hom1_j ⟨t.1, hsub_mid t.2⟩ - u_tilde t.1 • Z_f1,
      ((Z_hom1_j).continuous.comp (continuous_inclusion hsub_mid)).sub
        ((hu_tilde_cont.comp_continuous continuous_subtypeVal fun t => t.2).smul continuous_const)⟩
  let R_W : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j := fun t =>
    u_tilde t • (Aop j t Z_f1 - graphOpPair hS j hκf_pos 0 Z_f1) +
      (S.sigma κ_f 0 * u_tilde t - u_tilde' t) • Z_f1
  have hRW_cont : ContinuousOn R_W I_mid :=
    (hu_tilde_cont.smul (((hA_cont j).mono hsub_mid).clm_apply continuousOn_const |>.sub continuousOn_const)).add
      (((continuousOn_const.mul hu_tilde_cont).sub hu_tilde'_cont).smul continuousOn_const)
  -- Verify mild ODE `W_tilde t = W_tilde ⟨s_mid, _⟩ + ∫_{s_mid}^t (Aop j τ (W_tilde τ) + R_W τ)`!
  have hW_mild : ∀ t : I_mid,
      W_tilde t = W_tilde ⟨s_mid, left_mem_Icc.2 hsmid_lt_se.le⟩ +
        ∫ τ in s_mid..(t : ℝ),
          (Aop j τ (W_tilde (Set.projIcc s_mid D.s_e hsmid_lt_se.le τ)) + R_W τ) := by
    intro t
    have hZ_sp := hZhom1_mild
    have hZ_diff : Z_hom1_j ⟨t.1, hsub_mid t.2⟩ - Z_hom1_j ⟨s_mid, hsmid_I⟩ =
        ∫ τ in s_mid..(t : ℝ), Aop j τ (Z_hom1_j (proj τ)) := by
      have h1 := hZ_sp ⟨t.1, hsub_mid t.2⟩
      have h2 := hZ_sp ⟨s_mid, hsmid_I⟩
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint_A j (Z_hom1_j) (fun _ => 0) 0 aestronglyMeasurable_const (fun _ _ => by simp) s_anc s_mid hsanc_all hsmid_I)
        (hint_A j (Z_hom1_j) (fun _ => 0) 0 aestronglyMeasurable_const (fun _ _ => by simp) s_mid t.1 hsmid_I (hsub_mid t.2))
      simp only [add_zero] at h1 h2 hadd
      have h3 : Z_hom1_j ⟨t.1, hsub_mid t.2⟩ - Z_hom1_j ⟨s_mid, hsmid_I⟩ =
          (∫ τ in s_anc..(t : ℝ), Aop j τ (Z_hom1_j (proj τ))) -
          (∫ τ in s_anc..s_mid, Aop j τ (Z_hom1_j (proj τ))) := by rw [h1, h2]; abel
      rw [h3, ← hadd, add_sub_cancel_left]
    have hu_ftc : (∫ τ in s_mid..(t : ℝ), u_tilde' τ) = u_tilde t - u_tilde s_mid :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.2.1
        (hu_tilde_cont.mono (Icc_subset_Icc le_rfl t.2.2))
        (fun τ hτ => (hdu_tilde τ ⟨hτ.1.le, hτ.2.le.trans t.2.2⟩).hasDerivAt
          (Icc_mem_nhds hτ.1 (lt_of_lt_of_le hτ.2 t.2.2)))
        ((hu_tilde'_cont.mono (Icc_subset_Icc le_rfl t.2.2)).intervalIntegrable_of_Icc t.2.1)
    have hu_vec : (∫ τ in s_mid..(t : ℝ), u_tilde' τ • Z_f1) = (u_tilde t - u_tilde s_mid) • Z_f1 := by
      rw [intervalIntegral.integral_smul_const, hu_ftc]
    have hcongr_int : (∫ τ in s_mid..(t : ℝ),
          (Aop j τ (W_tilde (Set.projIcc s_mid D.s_e hsmid_lt_se.le τ)) + R_W τ)) =
        (∫ τ in s_mid..(t : ℝ), (Aop j τ (Z_hom1_j (proj τ)) - u_tilde' τ • Z_f1)) := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le t.2.1] at hτ
      have hτm : τ ∈ I_mid := ⟨hτ.1, hτ.2.trans t.2.2⟩
      have hτI : τ ∈ I := hsub_mid hτm
      dsimp only [W_tilde, R_W, ContinuousMap.coe_mk]
      rw [Set.projIcc_of_mem hsmid_lt_se.le hτm, show proj τ = ⟨τ, hτI⟩ from Set.projIcc_of_mem hs0e.le hτI,
        map_sub, map_smul, hZf1_eig.1, smul_sub, sub_smul, smul_smul, mul_comm (u_tilde τ) (S.sigma κ_f 0)]
      abel
    have hA_ii : IntervalIntegrable (fun τ => Aop j τ (Z_hom1_j (proj τ))) volume s_mid t :=
      (((hA_cont j).clm_apply ((Z_hom1_j).continuous.comp continuous_projIcc).continuousOn).mono
        (Icc_subset_Icc hsmid_I.1 (hsub_mid t.2).2)).intervalIntegrable_of_Icc t.2.1
    have hu_ii : IntervalIntegrable (fun τ => u_tilde' τ • Z_f1) volume s_mid t :=
      ((hu_tilde'_cont.smul continuousOn_const).mono (Icc_subset_Icc le_rfl t.2.2)).intervalIntegrable_of_Icc t.2.1
    rw [hcongr_int, intervalIntegral.integral_sub hA_ii hu_ii, ← hZ_diff, hu_vec]
    dsimp only [W_tilde, ContinuousMap.coe_mk]; rw [sub_smul]; abel
  -- Apply `graph_vertical_recovery_bound_measurable` (via `hKrec`) on `I_mid` with `wt ≡ 1` and `s_star = s_mid`!
  have hrec_mid := hKrec ⟨j, Nat.lt_succ_of_le hj⟩ hsmid_lt_se.le (left_mem_Icc.2 hsmid_lt_se.le)
    (hκ_cont.mono hsub_mid) (hB_cont.mono hsub_mid) (fun τ hτ => hκ_pos τ (hsub_mid hτ))
    (fun τ hτ => hB_nn τ (hsub_mid hτ)) continuousOn_const (fun _ _ => zero_lt_one)
    monotoneOn_const (fun _ _ => rfl) (continuousOn_aestronglyMeasurable_Icc hRW_cont)
    (isCompact_Icc.exists_bound_of_continuousOn hRW_cont).choose_spec W_tilde hW_mild ⟨D.s_e, right_mem_Icc.2 hsmid_lt_se.le⟩
  simp only [div_one] at hrec_mid
  -- Bound the 4 pieces on `I_mid`:
  -- (1) Freeze perturbation on `I_mid ⊆ Icc D.s_b D.s_e`: `|κ(t) - κ_f| + B(t) ≤ (3/2) * L^{C_fr} / Q`, `κ_f / 2 ≤ κ(t) ≤ 2 * κ_f`!
  have hfr_mid : ∀ t ∈ I_mid,
      |k * D.lam t - κ_f| ≤ (3 / 2 : ℝ) * (D.L ^ C_fr / D.Q) ∧
      D.B t ≤ D.L ^ C_fr / D.Q ∧
      κ_f / 2 ≤ k * D.lam t ∧ k * D.lam t ≤ 2 * κ_f := fun t ht => by
    have hfr := D.hfreeze t (hsub_be ht)
    have hlam_diff : |D.lam t - D.lamf| ≤ D.L ^ C_fr / D.Q := by
      linarith [mul_pos (D.eta_pos (hsub_mid ht)) (D.hlam_pos t (hsub_mid ht)), D.hB_pos t (hsub_mid ht)]
    have hB_le : D.B t ≤ D.L ^ C_fr / D.Q := by
      linarith [abs_nonneg (D.lam t - D.lamf), mul_pos (D.eta_pos (hsub_mid ht)) (D.hlam_pos t (hsub_mid ht))]
    have hκ_diff : |k * D.lam t - κ_f| ≤ (3 / 2 : ℝ) * (D.L ^ C_fr / D.Q) := by
      dsimp only [κ_f]; rw [← mul_sub, abs_mul, abs_of_pos hk]
      exact mul_le_mul hk_hi hlam_diff (abs_nonneg _) (by norm_num)
    have hsmall_κ : (3 / 2 : ℝ) * (D.L ^ C_fr / D.Q) ≤ κ_f / 2 := by
      have h1 : D.L ^ (C_fr + 25) ≤ (1 / (16 * K_big)) * D.Q :=
        (rpow_le_rpow_of_exponent_le hL1 (by have h0m : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; dsimp [C_al_base, E_lift_f]; nlinarith only [hCpass_pos, hCfr, h0m])).trans hL_C_le_Q
      have h2 : (3 / 2 : ℝ) * (D.L ^ C_fr / D.Q) ≤ (1 / 2 : ℝ) * D.L ^ (-25 : ℝ) := by
        rw [rpow_neg hLpos.le, mul_div_assoc', div_le_iff₀ hQpos]
        have hK3 : (3 : ℝ) ≤ 16 * K_big := by linarith only [hKbig_ge101]
        have h3 : (3 / 2 : ℝ) * D.L ^ C_fr * D.L ^ (25 : ℝ) ≤ (1 / 2 : ℝ) * D.Q := by
          have hmul : (3 / 2 : ℝ) * D.L ^ C_fr * D.L ^ (25 : ℝ) = (3 / 2 : ℝ) * D.L ^ (C_fr + 25) := by
            rw [mul_assoc, ← rpow_add hLpos]
          rw [hmul]
          calc (3 / 2 : ℝ) * D.L ^ (C_fr + 25) ≤ (3 / 2 : ℝ) * ((1 / (16 * K_big)) * D.Q) :=
                mul_le_mul_of_nonneg_left h1 (by norm_num)
            _ ≤ (1 / 2 : ℝ) * D.Q := by
                have : (3 / 2 : ℝ) * (1 / (16 * K_big)) ≤ 1 / 2 := by
                  rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]; linarith
                rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right this hQpos.le
        have h4 := mul_le_mul_of_nonneg_right h3 (inv_pos.2 (rpow_pos_of_pos hLpos (25 : ℝ))).le
        have hcan : (3 / 2 : ℝ) * D.L ^ C_fr * D.L ^ (25 : ℝ) * (D.L ^ (25 : ℝ))⁻¹ = (3 / 2 : ℝ) * D.L ^ C_fr := by
          field_simp [(rpow_pos_of_pos hLpos (25 : ℝ)).ne']
        linarith [show (1 / 2 : ℝ) * D.Q * (D.L ^ (25 : ℝ))⁻¹ = (1 / 2 : ℝ) * (D.L ^ (25 : ℝ))⁻¹ * D.Q by ring]
      linarith
    exact ⟨hκ_diff, hB_le, by linarith [(abs_le.1 hκ_diff).1], by linarith [(abs_le.1 hκ_diff).2]⟩
  -- (2) Operator perturbation bounds on `I_mid` for both `Aop j t - graphOpPair κ_f 0` and `pairAop t - pairOp κ_f 0`!
  have hA_diff : ∀ t ∈ I_mid, ‖Aop j t - graphOpPair hS j hκf_pos 0‖ ≤ D.L ^ (C_fr + 28) / D.Q := fun t ht => by
    have hfr := hfr_mid t ht
    have hκt := hκ_pos t (hsub_mid ht)
    dsimp only [Aop]; rw [dite_eq_left hκt]
    have hcl := hClip ⟨j, Nat.lt_succ_of_le hj⟩ hκf_pos hκt 0 (D.B t)
    have hmin_ge : κ_f / 2 ≤ min κ_f (k * D.lam t) := le_min (by linarith) hfr.2.2.1
    have hmax_le : max κ_f (k * D.lam t) ≤ 2 * κ_f := max_le (by linarith) hfr.2.2.2
    have hlog_le : log (max κ_f (k * D.lam t) / min κ_f (k * D.lam t)) ≤ |k * D.lam t - κ_f| / (κ_f / 2) := by
      have hmp : 0 < min κ_f (k * D.lam t) := lt_min hκf_pos hκt
      have h1 := Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hκf_pos (le_max_left κ_f (k * D.lam t))) hmp)
      have hdiff : max κ_f (k * D.lam t) - min κ_f (k * D.lam t) = |k * D.lam t - κ_f| := by
        rcases le_total κ_f (k * D.lam t) with h | h
        · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]
        · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (sub_nonpos.2 h), neg_sub]
      rw [div_sub_one hmp.ne', hdiff] at h1
      exact h1.trans (div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hκf_pos) hmin_ge)
    have hB_le1 : |D.B t| ≤ 1 := by
      rw [abs_of_nonneg (hB_nn t (hsub_mid ht))]
      refine hfr.2.1.trans ?_
      rw [div_le_one hQpos]
      exact ((rpow_le_rpow_of_exponent_le hL1 (by have h0m : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; dsimp [C_al_base, E_lift_f]; nlinarith only [hCpass_pos, hCfr, h0m])).trans hL_C_le_Q).trans
        (mul_le_of_le_one_left hQpos.le (div_le_one_of_le₀ (by linarith only [hKbig_ge101]) (by linarith only [hKbig_ge101])))
    have hinv_le : (min κ_f (k * D.lam t))⁻¹ ≤ 2 * D.L ^ (25 : ℝ) := by
      have h1 : (κ_f / 2)⁻¹ = 2 * κ_f⁻¹ := by field_simp [hκf_pos.ne']
      have h2 : κ_f⁻¹ ≤ D.L ^ (25 : ℝ) := by
        rw [← neg_neg (25 : ℝ), rpow_neg hLpos.le]; exact inv_anti₀ (rpow_pos_of_pos hLpos _) hκf_lo
      exact (inv_anti₀ (half_pos hκf_pos) hmin_ge).trans (by rw [h1]; linarith)
    have hterm1 : |k * D.lam t - κ_f| * (1 + |D.B t| + (min κ_f (k * D.lam t))⁻¹) ≤
        (6 * D.L ^ (25 : ℝ)) * (D.L ^ C_fr / D.Q) := by
      have h1 : 1 + |D.B t| + (min κ_f (k * D.lam t))⁻¹ ≤ 4 * D.L ^ (25 : ℝ) := by
        have : 1 ≤ D.L ^ (25 : ℝ) := one_le_rpow hL1 (by norm_num); linarith
      calc _ ≤ ((3 / 2 : ℝ) * (D.L ^ C_fr / D.Q)) * (4 * D.L ^ (25 : ℝ)) :=
            mul_le_mul hfr.1 h1 (by positivity) (by positivity)
        _ = (6 * D.L ^ (25 : ℝ)) * (D.L ^ C_fr / D.Q) := by ring
    have hterm2 : κ_f * |D.B t - 0| ≤ ((3 / 2 : ℝ) * S.lamC) * (D.L ^ C_fr / D.Q) := by
      rw [sub_zero, abs_of_nonneg (hB_nn t (hsub_mid ht))]
      exact mul_le_mul hκf_hi hfr.2.1 (hB_nn t (hsub_mid ht)) (by positivity)
    have hterm3 : max κ_f (k * D.lam t) * log (max κ_f (k * D.lam t) / min κ_f (k * D.lam t)) ≤
        6 * (D.L ^ C_fr / D.Q) := by
      have hlog_nn : 0 ≤ log (max κ_f (k * D.lam t) / min κ_f (k * D.lam t)) :=
        log_nonneg ((one_le_div (lt_min hκf_pos hκt)).2 (le_trans (min_le_left _ _) (le_max_left _ _)))
      calc _ ≤ (2 * κ_f) * (|k * D.lam t - κ_f| / (κ_f / 2)) :=
            mul_le_mul hmax_le hlog_le hlog_nn (by positivity)
        _ = 4 * |k * D.lam t - κ_f| := by field_simp [hκf_pos.ne']; ring
        _ ≤ 4 * ((3 / 2 : ℝ) * (D.L ^ C_fr / D.Q)) := mul_le_mul_of_nonneg_left hfr.1 (by norm_num)
        _ = 6 * (D.L ^ C_fr / D.Q) := by ring
    have hLip_j : C_lip ⟨j, Nat.lt_succ_of_le hj⟩ ≤ Lip_max := by
      have h1 := Finset.single_le_sum (f := fun r : Fin (m + 1) => C_lip r)
        (fun r _ => hClip_nn r) (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m + 1)))
      dsimp only [Lip_max]; linarith
    have h1L25 : 1 ≤ D.L ^ (25 : ℝ) := one_le_rpow hL1 (by norm_num)
    have hlog_nn : 0 ≤ log (max κ_f (k * D.lam t) / min κ_f (k * D.lam t)) :=
      log_nonneg ((one_le_div (lt_min hκf_pos hκt)).2 (le_trans (min_le_left _ _) (le_max_left _ _)))
    calc ‖graphOpPair hS j hκt (D.B t) - graphOpPair hS j hκf_pos 0‖
        ≤ Lip_max * ((6 * D.L ^ (25 : ℝ)) * (D.L ^ C_fr / D.Q) +
            ((3 / 2 : ℝ) * S.lamC) * (D.L ^ C_fr / D.Q) + 6 * (D.L ^ C_fr / D.Q)) :=
          hcl.trans (mul_le_mul hLip_j (by linarith)
            (add_nonneg (add_nonneg (by positivity) (by positivity)) (mul_nonneg (by positivity) hlog_nn)) hLm_pos.le)
      _ ≤ Lip_max * ((12 + 3 / 2 * S.lamC) * D.L ^ (25 : ℝ)) * (D.L ^ C_fr / D.Q) := by
          have hsum : (6 * D.L ^ (25 : ℝ)) * (D.L ^ C_fr / D.Q) +
              ((3 / 2 : ℝ) * S.lamC) * (D.L ^ C_fr / D.Q) + 6 * (D.L ^ C_fr / D.Q) ≤
              ((12 + 3 / 2 * S.lamC) * D.L ^ (25 : ℝ)) * (D.L ^ C_fr / D.Q) := by
            have : 6 * D.L ^ (25 : ℝ) + 3 / 2 * S.lamC + 6 ≤ (12 + 3 / 2 * S.lamC) * D.L ^ (25 : ℝ) := by
              nlinarith only [hlamC_pos, h1L25]
            have hnn : 0 ≤ D.L ^ C_fr / D.Q := by positivity
            nlinarith only [this, hnn]
          calc _ ≤ Lip_max * (((12 + 3 / 2 * S.lamC) * D.L ^ (25 : ℝ)) * (D.L ^ C_fr / D.Q)) :=
                mul_le_mul_of_nonneg_left hsum hLm_pos.le
            _ = _ := by ring
      _ = (Lip_max * (12 + 3 / 2 * S.lamC)) * D.L ^ (25 : ℝ) * (D.L ^ C_fr / D.Q) := by ring
      _ ≤ D.L ^ (2 : ℝ) * D.L ^ (25 : ℝ) * (D.L ^ C_fr / D.Q) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_lip (by positivity)) (by positivity)
      _ = D.L ^ (C_fr + 27) / D.Q := by
          rw [mul_div_assoc', ← rpow_add hLpos, ← rpow_add hLpos]; congr 2; ring
      _ ≤ D.L ^ (C_fr + 28) / D.Q := div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le hL1 (by linarith)) hQpos.le
  have hpairA_diff : ∀ t ∈ I_mid,
      ‖pairAop t - pairOp κ_f (opDCLM hS hκf_pos le_rfl) (opKCLM hS hκf_pos le_rfl)‖ ≤
        D.L ^ (C_fr + 29) / D.Q := fun t ht => by
    have hfr := hfr_mid t ht
    have hκt := hκ_pos t (hsub_mid ht)
    have hBt := hB_nn t (hsub_mid ht)
    have hDeq : opDExt hS M_mode t = opDCLM hS hκt hBt := opDExt_eq hS M_mode (hsub_mid ht)
    have hKeq : opKExt hS M_mode t = opKCLM hS hκt hBt := opKExt_eq hS M_mode (hsub_mid ht)
    have hB_le1 : D.B t ≤ 1 := hfr.2.1.trans (by
      rw [div_le_one hQpos]
      exact ((rpow_le_rpow_of_exponent_le hL1 (by have h0m : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; dsimp [C_al_base, E_lift_f]; nlinarith only [hCpass_pos, hCfr, h0m])).trans hL_C_le_Q).trans
        (mul_le_of_le_one_left hQpos.le (div_le_one_of_le₀ (by linarith only [hKbig_ge101]) (by linarith only [hKbig_ge101]))))
    have hell_t : ellRaw (k * D.lam t) ≤ 27 * D.L := by
      have h1 : ellRaw (k * D.lam t) ≤ ellRaw (κ_f / 2) := ellRaw_antitone (half_pos hκf_pos) hfr.2.2.1
      have h2 : ellRaw (κ_f / 2) ≤ ellRaw κ_f + log 2 := by
        have := ellRaw_le_add_log_ratio (u := κ_f / 2) (U₀ := κ_f) (half_pos hκf_pos) (by linarith)
        have hdiv : κ_f / (κ_f / 2) = 2 := by field_simp [hκf_pos.ne']
        rwa [hdiv] at this
      have hlog2 : log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
      linarith
    have hmin_ge : κ_f / 2 ≤ min κ_f (k * D.lam t) := le_min (by linarith) hfr.2.2.1
    have hrat_le : |k * D.lam t - κ_f| / min κ_f (k * D.lam t) ≤ |k * D.lam t - κ_f| / (κ_f / 2) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hκf_pos) hmin_ge
    have hDK_t := hCp hκt hBt
    have hD_sub := hCopdk hκf_pos hκt le_rfl hBt
    have hK_sub := hCopk hκf_pos hκt le_rfl hBt
    have hcomp_diff : ∀ (T_t T_f : L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi),
        ‖T_t‖ ≤ C_p * (1 + D.B t) * ellRaw (k * D.lam t) →
        ‖T_t - T_f‖ ≤ (C_op_dk + C_op_k) * (|D.B t - 0| + |k * D.lam t - κ_f| / (κ_f / 2)) →
        ‖(k * D.lam t) • T_t - κ_f • T_f‖ ≤ D.L ^ (C_fr + 29) / D.Q := by
      intro T_t T_f hTt hTsub
      have hsplit : (k * D.lam t) • T_t - κ_f • T_f = (k * D.lam t - κ_f) • T_t + κ_f • (T_t - T_f) := by module
      rw [hsplit]
      have h1 : ‖(k * D.lam t - κ_f) • T_t‖ ≤ (81 * C_p * D.L) * (D.L ^ C_fr / D.Q) := by
        rw [norm_smul, Real.norm_eq_abs]
        have hT_le : ‖T_t‖ ≤ 54 * C_p * D.L := by
          calc ‖T_t‖ ≤ C_p * 2 * (27 * D.L) := hTt.trans (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hCp_pos.le) hell_t (ellRaw_pos _).le (by positivity))
            _ = 54 * C_p * D.L := by ring
        calc |k * D.lam t - κ_f| * ‖T_t‖ ≤ ((3 / 2 : ℝ) * (D.L ^ C_fr / D.Q)) * (54 * C_p * D.L) :=
              mul_le_mul hfr.1 hT_le (norm_nonneg _) (by positivity)
          _ = (81 * C_p * D.L) * (D.L ^ C_fr / D.Q) := by ring
      have h2 : ‖κ_f • (T_t - T_f)‖ ≤ ((C_op_dk + C_op_k) * (3 / 2 * S.lamC + 3)) * (D.L ^ C_fr / D.Q) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκf_pos]
        have hlog_κ : κ_f * (|k * D.lam t - κ_f| / (κ_f / 2)) ≤ 3 * (D.L ^ C_fr / D.Q) := by
          calc κ_f * (|k * D.lam t - κ_f| / (κ_f / 2))
              = 2 * |k * D.lam t - κ_f| := by field_simp [hκf_pos.ne']
            _ ≤ 2 * ((3 / 2 : ℝ) * (D.L ^ C_fr / D.Q)) := mul_le_mul_of_nonneg_left hfr.1 two_pos.le
            _ = 3 * (D.L ^ C_fr / D.Q) := by ring
        have hB_κ : κ_f * |D.B t - 0| ≤ ((3 / 2 : ℝ) * S.lamC) * (D.L ^ C_fr / D.Q) := by
          rw [sub_zero, abs_of_nonneg hBt]; exact mul_le_mul hκf_hi hfr.2.1 hBt (by positivity)
        calc κ_f * ‖T_t - T_f‖
            ≤ κ_f * ((C_op_dk + C_op_k) * (|D.B t - 0| + |k * D.lam t - κ_f| / (κ_f / 2))) :=
              mul_le_mul_of_nonneg_left hTsub hκf_pos.le
          _ = (C_op_dk + C_op_k) * (κ_f * |D.B t - 0| + κ_f * (|k * D.lam t - κ_f| / (κ_f / 2))) := by ring
          _ ≤ (C_op_dk + C_op_k) * (((3 / 2 : ℝ) * S.lamC) * (D.L ^ C_fr / D.Q) + 3 * (D.L ^ C_fr / D.Q)) :=
              mul_le_mul_of_nonneg_left (add_le_add hB_κ hlog_κ) (by positivity)
          _ = ((C_op_dk + C_op_k) * (3 / 2 * S.lamC + 3)) * (D.L ^ C_fr / D.Q) := by ring
      calc ‖(k * D.lam t - κ_f) • T_t + κ_f • (T_t - T_f)‖
          ≤ (81 * C_p * D.L) * (D.L ^ C_fr / D.Q) + ((C_op_dk + C_op_k) * (3 / 2 * S.lamC + 3)) * (D.L ^ C_fr / D.Q) :=
            (norm_add_le _ _).trans (add_le_add h1 h2)
        _ ≤ (81 * C_p + (C_op_dk + C_op_k) * (3 / 2 * S.lamC + 3)) * D.L * (D.L ^ C_fr / D.Q) := by
            have hnn : 0 ≤ (C_op_dk + C_op_k) * (3 / 2 * S.lamC + 3) := by positivity
            have hnn2 : 0 ≤ D.L ^ C_fr / D.Q := by positivity
            have hLmul : (C_op_dk + C_op_k) * (3 / 2 * S.lamC + 3) ≤
                (C_op_dk + C_op_k) * (3 / 2 * S.lamC + 3) * D.L := le_mul_of_one_le_right hnn hL1
            have hadd : 81 * C_p * D.L + (C_op_dk + C_op_k) * (3 / 2 * S.lamC + 3) ≤
                (81 * C_p + (C_op_dk + C_op_k) * (3 / 2 * S.lamC + 3)) * D.L := by linarith
            calc (81 * C_p * D.L) * (D.L ^ C_fr / D.Q) + ((C_op_dk + C_op_k) * (3 / 2 * S.lamC + 3)) * (D.L ^ C_fr / D.Q)
                = (81 * C_p * D.L + (C_op_dk + C_op_k) * (3 / 2 * S.lamC + 3)) * (D.L ^ C_fr / D.Q) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right hadd hnn2
        _ ≤ D.L * D.L * (D.L ^ C_fr / D.Q) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_dk hLpos.le) (by positivity)
        _ = D.L ^ (C_fr + 2) / D.Q := by
            rw [mul_div_assoc', show D.L * D.L = D.L ^ (2 : ℝ) by norm_cast; ring, ← rpow_add hLpos]; congr 2; ring
        _ ≤ D.L ^ (C_fr + 29) / D.Q := div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le hL1 (by linarith)) hQpos.le
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    change ‖pairAop t v - pairOp κ_f (opDCLM hS hκf_pos le_rfl) (opKCLM hS hκf_pos le_rfl) v‖ ≤ _
    dsimp only [pairAop]; rw [hDeq, hKeq, pairOp_apply, pairOp_apply, Prod.mk_sub_mk, Prod.norm_def]
    refine max_le ?_ ?_
    · change ‖((k * D.lam t) • opKCLM hS hκt hBt - κ_f • opKCLM hS hκf_pos le_rfl) v.2‖ ≤ _
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ?_ (norm_snd_le v) (norm_nonneg _) (by positivity))
      exact hcomp_diff _ _ hDK_t.2 (hK_sub.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hrat_le) hCopk_nn).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))))
    · have heq : -(M_mode.κ t) • opDCLM hS hκt hBt v.1 - (-κ_f) • opDCLM hS hκf_pos le_rfl v.1 =
          -(((k * D.lam t) • opDCLM hS hκt hBt - κ_f • opDCLM hS hκf_pos le_rfl) v.1) := by
        have hκM : M_mode.κ t = k * D.lam t := rfl
        rw [hκM]
        change -(k * D.lam t) • opDCLM hS hκt hBt v.1 - (-κ_f) • opDCLM hS hκf_pos le_rfl v.1 =
          -((k * D.lam t) • opDCLM hS hκt hBt v.1 - κ_f • opDCLM hS hκf_pos le_rfl v.1)
        simp only [neg_smul]; abel
      rw [heq, norm_neg]
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ?_ (norm_fst_le v) (norm_nonneg _) (by positivity))
      exact hcomp_diff _ _ hDK_t.1 (hD_sub.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hrat_le) hCopdk_nn).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))))
  -- (3) Pointwise bounds on `I_mid` in terms of `|u_hom t|`!
  have hqP_f_norm : ‖(qOfL2 hS κ_f 0, pOfL2 hS κ_f 0)‖ ≤ D.L ^ (40 : ℝ) := by
    have h1 := (hCqp hκf_pos le_rfl hΔf).1
    rw [add_zero, mul_one] at h1
    have hzinv : (S.zOf κ_f 0)⁻¹ ≤ D.L ^ (13 : ℝ) := by
      rw [← neg_neg (13 : ℝ), rpow_neg hLpos.le]; exact inv_anti₀ (rpow_pos_of_pos hLpos _) hzf_lo
    have h1z : 1 + (S.zOf κ_f 0)⁻¹ ≤ 2 * D.L ^ (13 : ℝ) := by
      have : 1 ≤ D.L ^ (13 : ℝ) := one_le_rpow hL1 (by norm_num); linarith
    have h1κf : 1 + κ_f⁻¹ ≤ 2 * D.L ^ (25 : ℝ) := by
      have hinv : κ_f⁻¹ ≤ D.L ^ (25 : ℝ) := by
        rw [← neg_neg (25 : ℝ), rpow_neg hLpos.le]; exact inv_anti₀ (rpow_pos_of_pos hLpos _) hκf_lo
      have h1L : 1 ≤ D.L ^ (25 : ℝ) := one_le_rpow hL1 (by norm_num)
      linarith
    have hprod_le : ‖(qOfL2 hS κ_f 0, pOfL2 hS κ_f 0)‖ ≤ ‖qOfL2 hS κ_f 0‖ + ‖pOfL2 hS κ_f 0‖ := by
      rw [Prod.norm_def]; exact max_le (by linarith [norm_nonneg (pOfL2 hS κ_f 0)]) (by linarith [norm_nonneg (qOfL2 hS κ_f 0)])
    calc ‖(qOfL2 hS κ_f 0, pOfL2 hS κ_f 0)‖
        ≤ C_qp * (2 * D.L ^ (13 : ℝ)) * (2 * D.L ^ (25 : ℝ)) * (26 * D.L) :=
          hprod_le.trans (h1.trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1z hCqp_pos.le) h1κf (by positivity) (by positivity))
            hell_f (ellRaw_pos _).le (by positivity)))
      _ = (104 * C_qp) * ((D.L ^ (13 : ℝ) * D.L ^ (25 : ℝ)) * D.L) := by ring
      _ ≤ D.L * D.L ^ (39 : ℝ) := by
          rw [← rpow_add hLpos, ← rpow_add_one hLpos.ne']; norm_num
          exact mul_le_mul_of_nonneg_right hK_104 (by positivity)
      _ = D.L ^ (40 : ℝ) := by rw [mul_comm, ← rpow_add_one hLpos.ne']; norm_num
  have hpt_mid : ∀ (t : ℝ) (ht : t ∈ I_mid),
      |u_tilde t - u_hom t| ≤ D.L ^ (C_pass + 28) / D.Q ∧
      |u_tilde t| ≤ 2 ∧
      ‖toPair1CLM hS j (W_tilde ⟨t, ht⟩)‖ + ‖toPair2CLM hS j (W_tilde ⟨t, ht⟩)‖ + ‖R_W t‖ ≤
        D.L ^ (C_pass + C_fr + E_lift_f + 105) / D.Q := fun t ht => by
    have hal : ‖vSol_c (fun _ => 0) 1 t - u_hom t • (qOfL2 hS κ_f 0, pOfL2 hS κ_f 0)‖ ≤ D.L ^ C_pass / D.Q := by
      simpa [abs_one, mul_one] using hu_al t ht
    have huhom_le1 : |u_hom t| ≤ 1 := by
      have h1 := hu_bd t ht; rw [abs_one, one_mul] at h1
      have harg : 0 ≤ D.h * (D.s_e - t) / 2 := by
        have ht2 : 0 ≤ D.s_e - t := sub_nonneg.2 ht.2
        positivity
      exact h1.trans (exp_le_one_iff.2 (by linarith))
    have hdiff_u : |u_tilde t - u_hom t| ≤ D.L ^ (C_pass + 28) / D.Q := by
      have heq : u_tilde t - u_hom t =
          frozenGrowCoord hS κ_f (vSol_c (fun _ => 0) 1 t - u_hom t • (qOfL2 hS κ_f 0, pOfL2 hS κ_f 0)) := by
        dsimp only [u_tilde]; rw [map_sub, map_smul, (frozenGrowCoord_props hS hκf_pos hΔf).1, smul_eq_mul, mul_one]
      rw [heq]
      calc _ ≤ ‖frozenGrowCoord hS κ_f‖ * ‖vSol_c (fun _ => 0) 1 t - u_hom t • (qOfL2 hS κ_f 0, pOfL2 hS κ_f 0)‖ :=
            (frozenGrowCoord hS κ_f).le_opNorm _
        _ ≤ D.L ^ (28 : ℝ) * (D.L ^ C_pass / D.Q) := mul_le_mul hfg_bd hal (norm_nonneg _) (by positivity)
        _ = (D.L ^ (28 : ℝ) * D.L ^ C_pass) / D.Q := by ring
        _ = D.L ^ (C_pass + 28) / D.Q := by rw [← rpow_add hLpos]; congr 2; ring
    have hsmall1 : D.L ^ (C_pass + 28) / D.Q ≤ 1 := by
      rw [div_le_one hQpos]
      exact ((rpow_le_rpow_of_exponent_le hL1 (by have h0m : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; dsimp [C_al_base, E_lift_f]; nlinarith only [hCpass_pos, hCfr, h0m])).trans hL_C_le_Q).trans
        (mul_le_of_le_one_left hQpos.le (div_le_one_of_le₀ (by linarith only [hKbig_ge101]) (by linarith only [hKbig_ge101])))
    have hu_le2 : |u_tilde t| ≤ 2 := by
      have htri := abs_sub_abs_le_abs_sub (u_tilde t) (u_hom t)
      linarith
    have hv_norm : ‖vSol_c (fun _ => 0) 1 t‖ ≤ 2 * D.L ^ (40 : ℝ) := by
      have htri : ‖vSol_c (fun _ => 0) 1 t‖ ≤ ‖vSol_c (fun _ => 0) 1 t - u_hom t • (qOfL2 hS κ_f 0, pOfL2 hS κ_f 0)‖ +
          ‖u_hom t • (qOfL2 hS κ_f 0, pOfL2 hS κ_f 0)‖ := by
        have := norm_add_le (vSol_c (fun _ => 0) 1 t - u_hom t • (qOfL2 hS κ_f 0, pOfL2 hS κ_f 0))
          (u_hom t • (qOfL2 hS κ_f 0, pOfL2 hS κ_f 0))
        rwa [sub_add_cancel] at this
      have h1 : D.L ^ C_pass / D.Q ≤ D.L ^ (40 : ℝ) := by
        have : D.L ^ C_pass / D.Q ≤ 1 := (div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le hL1 (by linarith)) hQpos.le).trans hsmall1
        exact this.trans (one_le_rpow hL1 (by norm_num))
      rw [norm_smul, Real.norm_eq_abs] at htri
      calc ‖vSol_c (fun _ => 0) 1 t‖
          ≤ D.L ^ C_pass / D.Q + |u_hom t| * D.L ^ (40 : ℝ) :=
            htri.trans (add_le_add hal (mul_le_mul_of_nonneg_left hqP_f_norm (abs_nonneg _)))
        _ ≤ D.L ^ (40 : ℝ) + 1 * D.L ^ (40 : ℝ) :=
            add_le_add h1 (mul_le_mul_of_nonneg_right huhom_le1 (by positivity))
        _ = 2 * D.L ^ (40 : ℝ) := by ring
    have hp1_W : toPair1CLM hS j (W_tilde ⟨t, ht⟩) = 0 := by
      dsimp only [W_tilde, ContinuousMap.coe_mk]; rw [map_sub, map_smul, (hZhom1_pairs ⟨t, hsub_mid ht⟩).2, hZf1_eig.2.2, smul_zero, sub_zero]
    have hp2_W : ‖toPair2CLM hS j (W_tilde ⟨t, ht⟩)‖ ≤ 2 * D.L ^ (C_pass + 68) / D.Q := by
      dsimp only [W_tilde, ContinuousMap.coe_mk]; rw [map_sub, map_smul, (hZhom1_pairs ⟨t, hsub_mid ht⟩).1, hZf1_eig.2.1]
      have hsp : vSol_c (fun _ => 0) 1 t - u_tilde t • (qOfL2 hS κ_f 0, pOfL2 hS κ_f 0) =
          (vSol_c (fun _ => 0) 1 t - u_hom t • (qOfL2 hS κ_f 0, pOfL2 hS κ_f 0)) -
          (u_tilde t - u_hom t) • (qOfL2 hS κ_f 0, pOfL2 hS κ_f 0) := by rw [sub_smul]; abel
      rw [hsp]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : D.L ^ C_pass ≤ D.L ^ (C_pass + 68) := rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have h2 : |u_tilde t - u_hom t| * ‖(qOfL2 hS κ_f 0, pOfL2 hS κ_f 0)‖ ≤ D.L ^ (C_pass + 68) / D.Q := by
        calc _ ≤ (D.L ^ (C_pass + 28) / D.Q) * D.L ^ (40 : ℝ) :=
              mul_le_mul hdiff_u hqP_f_norm (norm_nonneg _) (by positivity)
          _ = (D.L ^ (C_pass + 28) * D.L ^ (40 : ℝ)) / D.Q := by ring
          _ = D.L ^ (C_pass + 68) / D.Q := by rw [← rpow_add hLpos]; congr 2; ring
      have h3 : D.L ^ C_pass / D.Q ≤ D.L ^ (C_pass + 68) / D.Q :=
        div_le_div_of_nonneg_right h1 hQpos.le
      have h2eq : 2 * D.L ^ (C_pass + 68) / D.Q = D.L ^ (C_pass + 68) / D.Q + D.L ^ (C_pass + 68) / D.Q := by ring
      linarith
    have hdu_res : |S.sigma κ_f 0 * u_tilde t - u_tilde' t| ≤ 2 * D.L ^ (C_fr + 97) / D.Q := by
      have heq : S.sigma κ_f 0 * u_tilde t - u_tilde' t =
          -frozenGrowCoord hS κ_f ((pairAop t - pairOp κ_f (opDCLM hS hκf_pos le_rfl) (opKCLM hS hκf_pos le_rfl))
            (vSol_c (fun _ => 0) 1 t)) := by
        dsimp only [u_tilde, u_tilde']
        rw [← (frozenGrowCoord_props hS hκf_pos hΔf).2 (vSol_c (fun _ => 0) 1 t)]
        change frozenGrowCoord hS κ_f (pairOp κ_f (opDCLM hS hκf_pos le_rfl) (opKCLM hS hκf_pos le_rfl) (vSol_c (fun _ => 0) 1 t)) -
            frozenGrowCoord hS κ_f (pairAop t (vSol_c (fun _ => 0) 1 t)) =
          -frozenGrowCoord hS κ_f (pairAop t (vSol_c (fun _ => 0) 1 t) -
            pairOp κ_f (opDCLM hS hκf_pos le_rfl) (opKCLM hS hκf_pos le_rfl) (vSol_c (fun _ => 0) 1 t))
        rw [map_sub]; ring
      rw [heq, abs_neg]
      calc _ ≤ ‖frozenGrowCoord hS κ_f‖ * ‖(pairAop t - pairOp κ_f (opDCLM hS hκf_pos le_rfl) (opKCLM hS hκf_pos le_rfl))
              (vSol_c (fun _ => 0) 1 t)‖ := (frozenGrowCoord hS κ_f).le_opNorm _
        _ ≤ ‖frozenGrowCoord hS κ_f‖ * (‖pairAop t - pairOp κ_f (opDCLM hS hκf_pos le_rfl) (opKCLM hS hκf_pos le_rfl)‖ *
              ‖vSol_c (fun _ => 0) 1 t‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ D.L ^ (28 : ℝ) * ((D.L ^ (C_fr + 29) / D.Q) * (2 * D.L ^ (40 : ℝ))) :=
            mul_le_mul hfg_bd (mul_le_mul (hpairA_diff t ht) hv_norm (norm_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = 2 * ((D.L ^ (28 : ℝ) * D.L ^ (C_fr + 29)) * D.L ^ (40 : ℝ)) / D.Q := by ring
        _ = 2 * D.L ^ (C_fr + 97) / D.Q := by rw [← rpow_add hLpos, ← rpow_add hLpos]; congr 3; ring
    have hRW_bd : ‖R_W t‖ ≤ 4 * D.L ^ (C_fr + E_lift_f + 97) / D.Q := by
      dsimp only [R_W]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |u_tilde t| * ‖Aop j t Z_f1 - graphOpPair hS j hκf_pos 0 Z_f1‖ ≤
          2 * D.L ^ (C_fr + E_lift_f + 28) / D.Q := by
        have hop : ‖Aop j t Z_f1 - graphOpPair hS j hκf_pos 0 Z_f1‖ ≤ (D.L ^ (C_fr + 28) / D.Q) * D.L ^ E_lift_f :=
          ((Aop j t - graphOpPair hS j hκf_pos 0).le_opNorm Z_f1).trans
            (mul_le_mul (hA_diff t ht) hZf1_norm (norm_nonneg _) (by positivity))
        calc _ ≤ 2 * ((D.L ^ (C_fr + 28) / D.Q) * D.L ^ E_lift_f) :=
              mul_le_mul hu_le2 hop (norm_nonneg _) (by positivity)
          _ = 2 * (D.L ^ (C_fr + 28) * D.L ^ E_lift_f) / D.Q := by ring
          _ = 2 * D.L ^ (C_fr + E_lift_f + 28) / D.Q := by rw [← rpow_add hLpos]; congr 3; ring
      have h2 : |S.sigma κ_f 0 * u_tilde t - u_tilde' t| * ‖Z_f1‖ ≤ 2 * D.L ^ (C_fr + E_lift_f + 97) / D.Q := by
        calc _ ≤ (2 * D.L ^ (C_fr + 97) / D.Q) * D.L ^ E_lift_f :=
              mul_le_mul hdu_res hZf1_norm (norm_nonneg _) (by positivity)
          _ = 2 * (D.L ^ (C_fr + 97) * D.L ^ E_lift_f) / D.Q := by ring
          _ = 2 * D.L ^ (C_fr + E_lift_f + 97) / D.Q := by rw [← rpow_add hLpos]; congr 3; ring
      have h1' : D.L ^ (C_fr + E_lift_f + 28) ≤ D.L ^ (C_fr + E_lift_f + 97) :=
        rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have h1'' : 2 * D.L ^ (C_fr + E_lift_f + 28) / D.Q ≤ 2 * D.L ^ (C_fr + E_lift_f + 97) / D.Q :=
        div_le_div_of_nonneg_right (by linarith) hQpos.le
      have h4eq : 4 * D.L ^ (C_fr + E_lift_f + 97) / D.Q =
          2 * D.L ^ (C_fr + E_lift_f + 97) / D.Q + 2 * D.L ^ (C_fr + E_lift_f + 97) / D.Q := by ring
      linarith
    refine ⟨hdiff_u, hu_le2, ?_⟩
    rw [hp1_W, norm_zero, zero_add]
    have hL68 : D.L ^ (C_pass + 68) ≤ D.L ^ (C_pass + C_fr + E_lift_f + 97) :=
      rpow_le_rpow_of_exponent_le hL1 (by have h0m : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; dsimp [E_lift_f]; nlinarith only [hCfr, h0m])
    have hL97 : D.L ^ (C_fr + E_lift_f + 97) ≤ D.L ^ (C_pass + C_fr + E_lift_f + 97) :=
      rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h6L : 6 * D.L ^ (C_pass + C_fr + E_lift_f + 97) ≤ D.L ^ (C_pass + C_fr + E_lift_f + 105) := by
      have hL4 : (4 : ℝ) ≤ D.L := by
        have h2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h4e : (4 : ℝ) ≤ exp 2 := by rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]; nlinarith only [h2]
        exact h4e.trans hL_exp2
      have h6 : (6 : ℝ) ≤ D.L ^ (8 : ℝ) := by
        have h42 : (4 : ℝ) ^ (2 : ℕ) ≤ D.L ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) hL4 2
        have h28 : D.L ^ (2 : ℝ) ≤ D.L ^ (8 : ℝ) := rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        rw [rpow_two] at h28; norm_num at h42; linarith
      calc 6 * D.L ^ (C_pass + C_fr + E_lift_f + 97)
          ≤ D.L ^ (8 : ℝ) * D.L ^ (C_pass + C_fr + E_lift_f + 97) := mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = D.L ^ (C_pass + C_fr + E_lift_f + 105) := by rw [← rpow_add hLpos]; congr 1; ring
    calc ‖toPair2CLM hS j (W_tilde ⟨t, ht⟩)‖ + ‖R_W t‖
        ≤ 2 * D.L ^ (C_pass + 68) / D.Q + 4 * D.L ^ (C_fr + E_lift_f + 97) / D.Q :=
          add_le_add hp2_W hRW_bd
      _ ≤ 6 * D.L ^ (C_pass + C_fr + E_lift_f + 97) / D.Q := by
          have ha := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL68 (by norm_num : (0 : ℝ) ≤ 2)) hQpos.le
          have hb := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL97 (by norm_num : (0 : ℝ) ≤ 4)) hQpos.le
          have h6eq : 6 * D.L ^ (C_pass + C_fr + E_lift_f + 97) / D.Q =
              2 * D.L ^ (C_pass + C_fr + E_lift_f + 97) / D.Q + 4 * D.L ^ (C_pass + C_fr + E_lift_f + 97) / D.Q := by ring
          linarith
      _ ≤ D.L ^ (C_pass + C_fr + E_lift_f + 105) / D.Q :=
          div_le_div_of_nonneg_right h6L hQpos.le
  -- (4) Exponentially small initial value `‖W_tilde s_mid‖ ≤ 2 / D.Q` and `∫ |u_hom| ≤ 2 / D.h`!
  have hexp_beat : D.Q ^ (C_raw + E_lift_f + 5) * exp (-(α₀ * D.L / 4)) ≤ 1 / D.Q := by
    have hlogL : log D.L ≤ 2 * D.L ^ (1 / 4 : ℝ) := by
      -- `log u ≤ u / exp 1 ≤ u / 2` for `u > 0`, applied to `u = D.L ^ (1/4)`!
      have hu_pos : 0 < D.L ^ (1 / 4 : ℝ) := rpow_pos_of_pos hLpos _
      have h1 : log (D.L ^ (1 / 4 : ℝ) / exp 1) ≤ D.L ^ (1 / 4 : ℝ) / exp 1 - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hu_pos (exp_pos 1))
      rw [log_div hu_pos.ne' (exp_pos 1).ne', log_exp, log_rpow hLpos] at h1
      have he2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : D.L ^ (1 / 4 : ℝ) / exp 1 ≤ D.L ^ (1 / 4 : ℝ) / 2 :=
        div_le_div_of_nonneg_left hu_pos.le two_pos he2
      linarith
    have hlog2 : log D.L ^ 2 ≤ 4 * √D.L := by
      have hsq := pow_le_pow_left₀ (log_nonneg hL1) hlogL 2
      rw [mul_pow, ← rpow_natCast (D.L ^ (1 / 4 : ℝ)) 2, ← rpow_mul hLpos.le,
        show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← sqrt_eq_rpow] at hsq
      linarith
    have hL_sq : (32 * (C_raw + E_lift_f + 10) / α₀ + 1) ^ 2 ≤ D.L := (le_max_right _ _).trans hL_expα
    have hsqL : 32 * (C_raw + E_lift_f + 10) / α₀ ≤ √D.L := by
      have h1 : 32 * (C_raw + E_lift_f + 10) / α₀ + 1 ≤ √D.L := by
        rw [← sqrt_sq (by dsimp [E_lift_f]; positivity : 0 ≤ 32 * (C_raw + E_lift_f + 10) / α₀ + 1)]
        exact sqrt_le_sqrt hL_sq
      linarith
    have hexp_arg : (C_raw + E_lift_f + 6) * log D.L ^ 2 ≤ α₀ * D.L / 4 := by
      have h1 : 32 * (C_raw + E_lift_f + 10) ≤ α₀ * √D.L := by rw [div_le_iff₀ hα₀] at hsqL; linarith
      have h2 : 16 * (C_raw + E_lift_f + 6) ≤ α₀ * √D.L := by
        have hEf : 0 ≤ E_lift_f := by dsimp [E_lift_f]; positivity
        linarith
      have h3 : 4 * (C_raw + E_lift_f + 6) * √D.L ≤ α₀ * (√D.L * √D.L) / 4 := by
        have := mul_le_mul_of_nonneg_right h2 (sqrt_nonneg D.L); linarith
      rw [mul_self_sqrt hLpos.le] at h3
      have h4 : (C_raw + E_lift_f + 6) * log D.L ^ 2 ≤ 4 * (C_raw + E_lift_f + 6) * √D.L := by
        have := mul_le_mul_of_nonneg_left hlog2 (by dsimp [E_lift_f]; positivity : 0 ≤ C_raw + E_lift_f + 6)
        linarith
      exact h4.trans h3
    rw [le_div_iff₀ hQpos, mul_assoc, mul_comm (exp _) D.Q, ← mul_assoc,
      show D.Q ^ (C_raw + E_lift_f + 5) * D.Q = D.Q ^ (C_raw + E_lift_f + 6) by
        rw [← rpow_add_one hQpos.ne']; congr 1; ring,
      D.hQ_eq, ← exp_mul, ← exp_add]
    exact exp_le_one_iff.2 (by linarith)
  have hW_mid_init : ‖W_tilde ⟨s_mid, left_mem_Icc.2 hsmid_lt_se.le⟩‖ ≤ 3 * D.L ^ (C_pass + E_lift_f + 28) / D.Q := by
    have hwt_smid : D.wt s_mid = exp (-(α₀ * D.L / 2)) := by
      unfold SmoothCoeffsData.wt
      have hlen : D.s_e - s_mid = α₀ * D.L / (2 * D.h) := by
        dsimp [s_mid]; have hsb := D.se_sub_sb; rw [eq_div_iff hh_pos.ne'] at hsb; field_simp [hh_pos.ne']; linarith
      rw [hlen, show D.h * (α₀ * D.L / (2 * D.h)) = α₀ * D.L / 2 by field_simp [hh_pos.ne'],
        min_eq_right (by linarith [mul_pos hα₀ hLpos])]
    have hEf_nn : 0 ≤ E_lift_f := by dsimp [E_lift_f]; positivity
    have hZ_mid : ‖Z_hom1_j ⟨s_mid, hsmid_I⟩‖ ≤ 1 / D.Q := by
      have h1 := hZhom1_bd ⟨s_mid, hsmid_I⟩
      rw [div_le_iff₀ (D.wt_pos s_mid), hwt_smid] at h1
      have hexp_le : exp (-(α₀ * D.L / 2)) ≤ exp (-(α₀ * D.L / 4)) :=
        exp_le_exp.2 (by linarith [mul_pos hα₀ hLpos])
      have hQ_le : D.Q ^ C_raw ≤ D.Q ^ (C_raw + E_lift_f + 5) :=
        rpow_le_rpow_of_exponent_le hQ1 (by linarith)
      exact h1.trans ((mul_le_mul hQ_le hexp_le (exp_pos _).le (by positivity)).trans hexp_beat)
    have hu_mid : |u_tilde s_mid| * ‖Z_f1‖ ≤ 2 * D.L ^ (C_pass + E_lift_f + 28) / D.Q := by
      have h1 := (hpt_mid s_mid (left_mem_Icc.2 hsmid_lt_se.le)).1
      have h2 := hu_bd s_mid (left_mem_Icc.2 hsmid_lt_se.le)
      rw [abs_one, one_mul] at h2
      have hlen : D.h * (D.s_e - s_mid) / 2 = α₀ * D.L / 4 := by
        dsimp [s_mid]; have hsb := D.se_sub_sb; rw [eq_div_iff hh_pos.ne'] at hsb; field_simp [hh_pos.ne']; linarith
      rw [hlen] at h2
      have hut_le : |u_tilde s_mid| ≤ exp (-(α₀ * D.L / 4)) + D.L ^ (C_pass + 28) / D.Q := by
        have htri := abs_sub_abs_le_abs_sub (u_tilde s_mid) (u_hom s_mid)
        linarith
      have hZf_Q : D.L ^ E_lift_f ≤ D.Q ^ (C_raw + E_lift_f + 5) :=
        (rpow_le_rpow hLpos.le hL_le_Q hEf_nn).trans
          (rpow_le_rpow_of_exponent_le hQ1 (by linarith))
      have ha1 : exp (-(α₀ * D.L / 4)) * D.L ^ E_lift_f ≤ 1 / D.Q := by
        calc exp (-(α₀ * D.L / 4)) * D.L ^ E_lift_f = D.L ^ E_lift_f * exp (-(α₀ * D.L / 4)) := mul_comm _ _
          _ ≤ D.Q ^ (C_raw + E_lift_f + 5) * exp (-(α₀ * D.L / 4)) := mul_le_mul_of_nonneg_right hZf_Q (exp_pos _).le
          _ ≤ 1 / D.Q := hexp_beat
      have ha2 : (D.L ^ (C_pass + 28) / D.Q) * D.L ^ E_lift_f = D.L ^ (C_pass + E_lift_f + 28) / D.Q := by
        rw [div_mul_eq_mul_div, ← rpow_add hLpos]; congr 2; ring
      have h1L : 1 ≤ D.L ^ (C_pass + E_lift_f + 28) :=
        one_le_rpow hL1 (by linarith)
      have ha1' : 1 / D.Q ≤ D.L ^ (C_pass + E_lift_f + 28) / D.Q := div_le_div_of_nonneg_right h1L hQpos.le
      calc |u_tilde s_mid| * ‖Z_f1‖ ≤ (exp (-(α₀ * D.L / 4)) + D.L ^ (C_pass + 28) / D.Q) * D.L ^ E_lift_f :=
            mul_le_mul hut_le hZf1_norm (norm_nonneg _) (by positivity)
        _ = exp (-(α₀ * D.L / 4)) * D.L ^ E_lift_f + (D.L ^ (C_pass + 28) / D.Q) * D.L ^ E_lift_f := add_mul _ _ _
        _ ≤ D.L ^ (C_pass + E_lift_f + 28) / D.Q + D.L ^ (C_pass + E_lift_f + 28) / D.Q :=
            add_le_add (ha1.trans ha1') ha2.le
        _ = 2 * D.L ^ (C_pass + E_lift_f + 28) / D.Q := by ring
    have h1L : 1 / D.Q ≤ D.L ^ (C_pass + E_lift_f + 28) / D.Q :=
      div_le_div_of_nonneg_right (one_le_rpow hL1 (by linarith)) hQpos.le
    dsimp only [W_tilde, ContinuousMap.coe_mk]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have hZ_mid' : ‖Z_hom1_j ⟨s_mid, hsub_mid (left_mem_Icc.2 hsmid_lt_se.le)⟩‖ ≤ 1 / D.Q := hZ_mid
    have h3eq : 3 * D.L ^ (C_pass + E_lift_f + 28) / D.Q =
        D.L ^ (C_pass + E_lift_f + 28) / D.Q + 2 * D.L ^ (C_pass + E_lift_f + 28) / D.Q := by ring
    linarith
  -- Bound `(1 + ∫_{s_mid}^{D.s_e} κ(t) (1 + B(t))) ^ j ≤ (1 + 6 * α₀ * D.L ^ 13) ^ m`!
  have hlen_mid : D.s_e - s_mid ≤ α₀ * S.lamC⁻¹ * D.L ^ (13 : ℝ) := by
    have h1 : D.s_e - s_mid = α₀ * D.L / (2 * D.h) := by
      dsimp [s_mid]; have hsb := D.se_sub_sb; rw [eq_div_iff hh_pos.ne'] at hsb; field_simp [hh_pos.ne']; linarith
    rw [h1, D.hh_eq]
    have hlamf_inv : D.lamf⁻¹ ≤ 2 * S.lamC⁻¹ := by
      calc D.lamf⁻¹ ≤ (S.lamC / 2)⁻¹ := inv_anti₀ (by positivity) D.hlamf_lo
        _ = 2 * S.lamC⁻¹ := by field_simp [hlamC_pos.ne']
    calc α₀ * D.L / (2 * (D.lamf / D.L ^ 12))
        = (α₀ / 2) * D.lamf⁻¹ * (D.L * D.L ^ 12) := by field_simp [(D.lamf_pos hS).ne', (pow_pos hLpos 12).ne']
      _ ≤ (α₀ / 2) * (2 * S.lamC⁻¹) * (D.L * D.L ^ 12) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlamf_inv (by positivity)) (by positivity)
      _ = α₀ * S.lamC⁻¹ * D.L ^ (13 : ℝ) := by
          have : D.L * D.L ^ 12 = D.L ^ (13 : ℝ) := by rw [show (13 : ℝ) = (13 : ℕ) by norm_num, rpow_natCast]; ring
          rw [this]; ring
  have hJ_mid : (1 + ∫ t in s_mid..D.s_e, (k * D.lam t) * (1 + D.B t)) ^ j ≤
      (1 + 6 * α₀ * D.L ^ (13 : ℝ)) ^ m := by
    have hint_mid : (∫ t in s_mid..D.s_e, (k * D.lam t) * (1 + D.B t)) ≤ 6 * α₀ * D.L ^ (13 : ℝ) := by
      have hmono := intervalIntegral.integral_mono_on hsmid_lt_se.le
        (((hκ_cont.mono hsub_mid).mul (continuousOn_const.add (hB_cont.mono hsub_mid))).intervalIntegrable_of_Icc hsmid_lt_se.le)
        (intervalIntegrable_const (μ := volume)) fun t ht => by
          have hfr := hfr_mid t ht
          have hB1 : D.B t ≤ 1 := hfr.2.1.trans (by
            rw [div_le_one hQpos]
            exact ((rpow_le_rpow_of_exponent_le hL1 (by have h0m : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; dsimp [C_al_base, E_lift_f]; nlinarith only [hCpass_pos, hCfr, h0m])).trans hL_C_le_Q).trans
              (mul_le_of_le_one_left hQpos.le (div_le_one_of_le₀ (by linarith only [hKbig_ge101]) (by linarith only [hKbig_ge101]))))
          calc (k * D.lam t) * (1 + D.B t) ≤ (2 * κ_f) * 2 :=
                mul_le_mul hfr.2.2.2 (by linarith) (by linarith [hB_nn t (hsub_mid ht)]) (by positivity)
            _ ≤ (2 * ((3 / 2 : ℝ) * S.lamC)) * 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκf_hi two_pos.le) two_pos.le
            _ = 6 * S.lamC := by ring
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      calc ∫ t in s_mid..D.s_e, (k * D.lam t) * (1 + D.B t)
          ≤ (D.s_e - s_mid) * (6 * S.lamC) := hmono
        _ ≤ (α₀ * S.lamC⁻¹ * D.L ^ (13 : ℝ)) * (6 * S.lamC) := mul_le_mul_of_nonneg_right hlen_mid (by positivity)
        _ = 6 * α₀ * D.L ^ (13 : ℝ) := by field_simp [hlamC_pos.ne']
    have h1_le : 1 ≤ 1 + 6 * α₀ * D.L ^ (13 : ℝ) := by linarith [show 0 ≤ 6 * α₀ * D.L ^ (13 : ℝ) by positivity]
    calc _ ≤ (1 + 6 * α₀ * D.L ^ (13 : ℝ)) ^ j :=
          pow_le_pow_left₀ (by
            have : 0 ≤ ∫ t in s_mid..D.s_e, (k * D.lam t) * (1 + D.B t) :=
              intervalIntegral.integral_nonneg hsmid_lt_se.le fun t ht =>
                mul_nonneg (hκ_pos t (hsub_mid ht)).le (by linarith [hB_nn t (hsub_mid ht)])
            linarith) (by linarith) j
      _ ≤ (1 + 6 * α₀ * D.L ^ (13 : ℝ)) ^ m := pow_le_pow_right₀ h1_le hj
  -- Bound the integral `∫_{s_mid}^{D.s_e} (‖toPair1(W_tilde)‖ + ‖toPair2(W_tilde)‖ + ‖R_W‖)` by `(D.s_e - s_mid) * sup`!
  have hint_mid_W : (∫ t in s_mid..D.s_e,
        (‖toPair1CLM hS j (W_tilde (Set.projIcc s_mid D.s_e hsmid_lt_se.le t))‖ +
         ‖toPair2CLM hS j (W_tilde (Set.projIcc s_mid D.s_e hsmid_lt_se.le t))‖ + ‖R_W t‖)) ≤
      (4 * S.lamC⁻¹ * D.L ^ (C_pass + C_fr + E_lift_f + 119)) / D.Q := by
    have hcont_lhs : ContinuousOn (fun t =>
        ‖toPair1CLM hS j (W_tilde (Set.projIcc s_mid D.s_e hsmid_lt_se.le t))‖ +
        ‖toPair2CLM hS j (W_tilde (Set.projIcc s_mid D.s_e hsmid_lt_se.le t))‖ + ‖R_W t‖) I_mid :=
      (((toPair1CLM hS j).continuous.comp (W_tilde.continuous.comp continuous_projIcc)).norm.continuousOn.add
        ((toPair2CLM hS j).continuous.comp (W_tilde.continuous.comp continuous_projIcc)).norm.continuousOn).add
        hRW_cont.norm
    have hmono := intervalIntegral.integral_mono_on hsmid_lt_se.le
      (hcont_lhs.intervalIntegrable_of_Icc hsmid_lt_se.le) (intervalIntegrable_const (μ := volume)) fun t ht => by
        rw [Set.projIcc_of_mem hsmid_lt_se.le ht]
        exact (hpt_mid t ht).2.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hlen_L : D.s_e - s_mid ≤ 4 * S.lamC⁻¹ * D.L ^ (14 : ℝ) := by
      have hα_L : α₀ ≤ 4 * D.L := by linarith
      calc D.s_e - s_mid ≤ α₀ * S.lamC⁻¹ * D.L ^ (13 : ℝ) := hlen_mid
        _ ≤ (4 * D.L) * S.lamC⁻¹ * D.L ^ (13 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα_L (inv_pos.2 hlamC_pos).le) (by positivity)
        _ = 4 * S.lamC⁻¹ * (D.L ^ (13 : ℝ) * D.L) := by ring
        _ = 4 * S.lamC⁻¹ * D.L ^ (14 : ℝ) := by rw [← rpow_add_one hLpos.ne']; norm_num
    calc _ ≤ (D.s_e - s_mid) * (D.L ^ (C_pass + C_fr + E_lift_f + 105) / D.Q) := hmono
      _ ≤ (4 * S.lamC⁻¹ * D.L ^ (14 : ℝ)) * (D.L ^ (C_pass + C_fr + E_lift_f + 105) / D.Q) :=
          mul_le_mul_of_nonneg_right hlen_L (by positivity)
      _ = (4 * S.lamC⁻¹ * (D.L ^ (14 : ℝ) * D.L ^ (C_pass + C_fr + E_lift_f + 105))) / D.Q := by ring
      _ = (4 * S.lamC⁻¹ * D.L ^ (C_pass + C_fr + E_lift_f + 119)) / D.Q := by rw [← rpow_add hLpos]; congr 3; ring
  -- Combine `hrec_mid`, `hW_mid_init`, `hJ_mid`, `hint_mid_W` to bound `‖W_tilde D.s_e‖ ≤ D.L ^ C_al_base / D.Q`!
  have hW_se : ‖W_tilde ⟨D.s_e, right_mem_Icc.2 hsmid_lt_se.le⟩‖ ≤ D.L ^ C_al_base / D.Q := by
    have hK_le : K_rec ⟨j, Nat.lt_succ_of_le hj⟩ ≤ K_max := by
      have h1 := Finset.single_le_sum (f := fun r : Fin (m + 1) => K_rec r)
        (fun r _ => (hKrec_pos r).le) (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m + 1)))
      dsimp only [K_max]; linarith
    have hJ_L : (1 + 6 * α₀ * D.L ^ (13 : ℝ)) ^ m ≤ D.L ^ (14 * (m : ℝ)) := by
      have hbase : 1 + 6 * α₀ * D.L ^ (13 : ℝ) ≤ D.L ^ (14 : ℝ) := by
        have h1L : 1 ≤ D.L ^ (13 : ℝ) := one_le_rpow hL1 (by norm_num)
        calc 1 + 6 * α₀ * D.L ^ (13 : ℝ) ≤ (1 + 6 * α₀) * D.L ^ (13 : ℝ) := by nlinarith only [h1L]
          _ ≤ D.L * D.L ^ (13 : ℝ) := mul_le_mul_of_nonneg_right h16α (by positivity)
          _ = D.L ^ (14 : ℝ) := by rw [mul_comm, ← rpow_add_one hLpos.ne']; norm_num
      calc _ ≤ (D.L ^ (14 : ℝ)) ^ m := pow_le_pow_left₀ (by positivity) hbase m
        _ = D.L ^ (14 * (m : ℝ)) := by rw [← rpow_natCast (D.L ^ (14 : ℝ)) m, ← rpow_mul hLpos.le]
    have hsum_mid : ‖W_tilde ⟨s_mid, left_mem_Icc.2 hsmid_lt_se.le⟩‖ +
        (∫ t in s_mid..D.s_e,
          (‖toPair1CLM hS j (W_tilde (Set.projIcc s_mid D.s_e hsmid_lt_se.le t))‖ +
           ‖toPair2CLM hS j (W_tilde (Set.projIcc s_mid D.s_e hsmid_lt_se.le t))‖ + ‖R_W t‖)) ≤
        ((3 + 4 * S.lamC⁻¹) * D.L ^ (C_pass + C_fr + E_lift_f + 119)) / D.Q := by
      have h1 : D.L ^ (C_pass + E_lift_f + 28) ≤ D.L ^ (C_pass + C_fr + E_lift_f + 119) :=
        rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have hW' : ‖W_tilde ⟨s_mid, left_mem_Icc.2 hsmid_lt_se.le⟩‖ ≤ 3 * D.L ^ (C_pass + C_fr + E_lift_f + 119) / D.Q :=
        hW_mid_init.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hQpos.le)
      have heq_sum : ((3 + 4 * S.lamC⁻¹) * D.L ^ (C_pass + C_fr + E_lift_f + 119)) / D.Q =
          3 * D.L ^ (C_pass + C_fr + E_lift_f + 119) / D.Q +
          (4 * S.lamC⁻¹ * D.L ^ (C_pass + C_fr + E_lift_f + 119)) / D.Q := by ring
      linarith
    have hJ_nn : 0 ≤ (1 + ∫ t in s_mid..D.s_e, (k * D.lam t) * (1 + D.B t)) ^ j := by
      have : 0 ≤ ∫ t in s_mid..D.s_e, (k * D.lam t) * (1 + D.B t) :=
        intervalIntegral.integral_nonneg hsmid_lt_se.le fun t ht =>
          mul_nonneg (hκ_pos t (hsub_mid ht)).le (by linarith [hB_nn t (hsub_mid ht)])
      positivity
    calc ‖W_tilde ⟨D.s_e, right_mem_Icc.2 hsmid_lt_se.le⟩‖
        ≤ K_rec ⟨j, Nat.lt_succ_of_le hj⟩ * (1 + ∫ t in s_mid..D.s_e, (k * D.lam t) * (1 + D.B t)) ^ j *
            (‖W_tilde ⟨s_mid, left_mem_Icc.2 hsmid_lt_se.le⟩‖ +
              ∫ t in s_mid..D.s_e,
                (‖toPair1CLM hS j (W_tilde (Set.projIcc s_mid D.s_e hsmid_lt_se.le t))‖ +
                 ‖toPair2CLM hS j (W_tilde (Set.projIcc s_mid D.s_e hsmid_lt_se.le t))‖ + ‖R_W t‖)) := hrec_mid
      _ ≤ (K_max * D.L ^ (14 * (m : ℝ))) * (((3 + 4 * S.lamC⁻¹) * D.L ^ (C_pass + C_fr + E_lift_f + 119)) / D.Q) :=
          mul_le_mul (mul_le_mul hK_le (hJ_mid.trans hJ_L) hJ_nn hKm_pos.le) hsum_mid
            (add_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg hsmid_lt_se.le fun _ _ => by positivity))
            (by positivity)
      _ = ((K_max * (3 + 4 * S.lamC⁻¹)) * (D.L ^ (14 * (m : ℝ)) * D.L ^ (C_pass + C_fr + E_lift_f + 119))) / D.Q := by ring
      _ ≤ (D.L ^ (2 : ℝ) * D.L ^ (14 * (m : ℝ) + (C_pass + C_fr + E_lift_f + 119))) / D.Q := by
          rw [← rpow_add hLpos]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK_const (by positivity)) hQpos.le
      _ = D.L ^ (2 + (14 * (m : ℝ) + (C_pass + C_fr + E_lift_f + 119))) / D.Q := by rw [← rpow_add hLpos]
      _ ≤ D.L ^ C_al_base / D.Q :=
          div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le hL1 (by dsimp [C_al_base]; linarith)) hQpos.le
  -- Conclude `‖Z_hom1_j D.s_e - Z_f1‖ ≤ ‖W_tilde D.s_e‖ + |γ - 1| * ‖Z_f1‖ ≤ D.L ^ (C_al_base + E_lift_f + 10) / D.Q`!
  have hsplit_se : Z_hom1_j ⟨D.s_e, right_mem_Icc.2 hs0e.le⟩ - Z_f1 =
      W_tilde ⟨D.s_e, right_mem_Icc.2 hsmid_lt_se.le⟩ + (γ - 1) • Z_f1 := by
    dsimp only [W_tilde, ContinuousMap.coe_mk, u_tilde, γ]; rw [sub_smul, one_smul]; abel
  rw [hsplit_se]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have hterm2 : |γ - 1| * ‖Z_f1‖ ≤ D.L ^ (C_pass + E_lift_f + 30) / D.Q := by
    calc |γ - 1| * ‖Z_f1‖ ≤ (D.L ^ (C_pass + 30) / D.Q) * D.L ^ E_lift_f :=
          mul_le_mul hγ_err hZf1_norm (norm_nonneg _) (by positivity)
      _ = (D.L ^ (C_pass + 30) * D.L ^ E_lift_f) / D.Q := by ring
      _ = D.L ^ (C_pass + E_lift_f + 30) / D.Q := by rw [← rpow_add hLpos]; congr 2; ring
  have hEf_nn2 : 0 ≤ E_lift_f := by dsimp [E_lift_f]; positivity
  have h1 : D.L ^ C_al_base ≤ D.L ^ (C_al_base + E_lift_f + 8) :=
    rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have h2 : D.L ^ (C_pass + E_lift_f + 30) ≤ D.L ^ (C_al_base + E_lift_f + 8) :=
    rpow_le_rpow_of_exponent_le hL1 (by
      have h0m : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      dsimp [C_al_base]; nlinarith only [hCfr, hEf_nn2, h0m])
  have h2L : 2 * D.L ^ (C_al_base + E_lift_f + 8) ≤ D.L ^ (C_al_base + E_lift_f + 10) := by
    have h2le : (2 : ℝ) ≤ D.L ^ (2 : ℝ) := by
      have hL2 : (2 : ℝ) ≤ D.L := (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ exp 1).trans
        ((exp_le_exp.2 (by norm_num : (1 : ℝ) ≤ 2)).trans hL_exp2)
      calc (2 : ℝ) ≤ D.L := hL2
        _ = D.L ^ (1 : ℝ) := (rpow_one D.L).symm
        _ ≤ D.L ^ (2 : ℝ) := rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    calc 2 * D.L ^ (C_al_base + E_lift_f + 8)
        ≤ D.L ^ (2 : ℝ) * D.L ^ (C_al_base + E_lift_f + 8) := mul_le_mul_of_nonneg_right h2le (by positivity)
      _ = D.L ^ (C_al_base + E_lift_f + 10) := by rw [← rpow_add hLpos]; congr 1; ring
  calc ‖W_tilde ⟨D.s_e, right_mem_Icc.2 hsmid_lt_se.le⟩‖ + |γ - 1| * ‖Z_f1‖
      ≤ D.L ^ C_al_base / D.Q + D.L ^ (C_pass + E_lift_f + 30) / D.Q := add_le_add hW_se hterm2
    _ ≤ D.L ^ (C_al_base + E_lift_f + 8) / D.Q + D.L ^ (C_al_base + E_lift_f + 8) / D.Q :=
        add_le_add (div_le_div_of_nonneg_right h1 hQpos.le) (div_le_div_of_nonneg_right h2 hQpos.le)
    _ = (2 * D.L ^ (C_al_base + E_lift_f + 8)) / D.Q := by ring
    _ ≤ D.L ^ (C_al_base + E_lift_f + 10) / D.Q := div_le_div_of_nonneg_right h2L hQpos.le


end SQG.PassageAux
