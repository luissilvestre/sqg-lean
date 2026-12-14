/-
Copyright (c) 2026. All rights reserved.

# Complete Proof of Lemma 13.1 (`SQG.backscalar`, `sqg.tex` §13.2, lines 2449–2495)

Connects the abstract unmollified nonlinear solver (`SQG.BackScalar.backscalar_abstract_solve`,
`GlobalSolve.lean`) with the slow-problem / graph regularity infrastructure (`Passive.lean`,
`GraphCm.lean`, `AffineFlow.lean`) and the asymptotic scale lemmas (`BackScalarCore.integrated_rate_small`,
`BackScalarCore.backscalar_bootstrap_close`) to prove **`SQG.BackScalar.backscalar_proof`**,
definitionally identical (`rfl`) to `SQG.backscalar` in `Sqg/Strip/Finish.lean`.

Zero `sorry`, strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
NOTE: Do NOT run `lake build` on this file (imports `Slow.lean`, #66); check / build `.olean` via
`lake env lean -DmaxSynthPendingDepth=3 -DrelaxedAutoImplicit=false`.
-/
import Sqg.Strip.BackScalar.GlobalSolve
import Sqg.Strip.BackScalar.Passive

open Real Set MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace SQG.BackScalar

/-! ### Part 1: Compactly Supported Source `F_src` Bounds (`C^m` and `H^m`) -/

/-- If `f` vanishes on the open complement of `sqr ρ`, then `iteratedFDeriv ℝ r f p = 0` for all
`p ∉ sqr ρ` and `r : ℕ`. -/
private lemma iteratedFDeriv_eq_zero_outside_sqr {ρ : ℝ} {f : ℝ × ℝ → ℝ}
    (hzero : ∀ p, p ∉ sqr ρ → f p = 0) :
    ∀ (r : ℕ) (p : ℝ × ℝ), p ∉ sqr ρ → iteratedFDeriv ℝ r f p = 0 := by
  have hopen : IsOpen (sqr ρ)ᶜ := by
    have heq : (sqr ρ)ᶜ = {p : ℝ × ℝ | ρ < |p.1| ∨ ρ < |p.2|} := by
      ext p; simp only [mem_compl_iff, sqr, mem_ofPred_eq, not_and_or, not_le]
    rw [heq]
    exact (isOpen_lt continuous_const continuous_fst.abs).union
      (isOpen_lt continuous_const continuous_snd.abs)
  intro r
  induction r with
  | zero =>
    intro p hp; ext v; simp [hzero p hp]
  | succ r ih =>
    intro p hp
    have hev : iteratedFDeriv ℝ r f =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hp] with q hq; exact ih q hq
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hev.fderiv_eq, fderiv_const_apply]
    ext v; simp

/-- `C^m` and `H^m` bounds for `F_src z := -(fderiv ℝ W_e z (V_cut z))`, where `V_cut` vanishes
outside `sqr ρ` (`1 ≤ ρ`)! -/
private lemma Fsrc_Cm_Hk_bounds {m : ℕ} {ρ C_We B_V : ℝ}
    (hρ : 1 ≤ ρ) (hCWe : 0 ≤ C_We) (hBV : 0 ≤ B_V)
    {W_e : ℝ × ℝ → ℝ} {V_cut : ℝ × ℝ → ℝ × ℝ}
    (hWe_sm : ContDiff ℝ (m + 2 : ℕ) W_e)
    (hWe_bd : ∀ r ≤ m + 2, ∀ z, ‖iteratedFDeriv ℝ r W_e z‖ ≤ C_We)
    (hV_sm : ContDiff ℝ ∞ V_cut)
    (hV_bd : ∀ r ≤ m, ∀ z, ‖iteratedFDeriv ℝ r V_cut z‖ ≤ B_V)
    (hV_zero : ∀ p, p ∉ sqr ρ → V_cut p = 0) :
    let F_src : ℝ × ℝ → ℝ := fun z => -(fderiv ℝ W_e z (V_cut z))
    let B_F : ℝ := (2 : ℝ) ^ (m + 1) * C_We * B_V
    ContDiff ℝ m F_src ∧
    (∀ r ≤ m, ∀ z, ‖iteratedFDeriv ℝ r F_src z‖ ≤ B_F) ∧
    HkPlaneLe m F_src (2 * ρ * B_F) := by
  intro F_src B_F
  have hpx_sm : ContDiff ℝ m (partialX W_e) := contDiff_partialX (n := m) (hWe_sm.of_le (by exact_mod_cast (by omega : m + 1 ≤ m + 2)))
  have hpy_sm : ContDiff ℝ m (partialY W_e) := contDiff_partialY (n := m) (hWe_sm.of_le (by exact_mod_cast (by omega : m + 1 ≤ m + 2)))
  have hpx_bd : ∀ r ≤ m, ∀ z, ‖iteratedFDeriv ℝ r (partialX W_e) z‖ ≤ C_We := fun r hr z =>
    (norm_iteratedFDeriv_Dxy_le 1 0 r (hWe_sm.of_le (by exact_mod_cast (by omega : r + 1 + 0 ≤ m + 2))) z).trans
      (hWe_bd (r + 1 + 0) (by omega) z)
  have hpy_bd : ∀ r ≤ m, ∀ z, ‖iteratedFDeriv ℝ r (partialY W_e) z‖ ≤ C_We := fun r hr z =>
    (norm_iteratedFDeriv_Dxy_le 0 1 r (hWe_sm.of_le (by exact_mod_cast (by omega : r + 0 + 1 ≤ m + 2))) z).trans
      (hWe_bd (r + 0 + 1) (by omega) z)
  have hV1_sm : ContDiff ℝ m (fun z => (V_cut z).1) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp (hV_sm.of_le (by simp))
  have hV2_sm : ContDiff ℝ m (fun z => (V_cut z).2) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp (hV_sm.of_le (by simp))
  have hV1_bd : ∀ r ≤ m, ∀ z, ‖iteratedFDeriv ℝ r (fun q => (V_cut q).1) z‖ ≤ B_V := fun r hr z =>
    (norm_iteratedFDeriv_fst_snd_le ((hV_sm.of_le (by simp)) : ContDiff ℝ r V_cut) z).1.trans (hV_bd r hr z)
  have hV2_bd : ∀ r ≤ m, ∀ z, ‖iteratedFDeriv ℝ r (fun q => (V_cut q).2) z‖ ≤ B_V := fun r hr z =>
    (norm_iteratedFDeriv_fst_snd_le ((hV_sm.of_le (by simp)) : ContDiff ℝ r V_cut) z).2.trans (hV_bd r hr z)
  have hF_eq : F_src = fun z => -(partialX W_e z * (V_cut z).1 + partialY W_e z * (V_cut z).2) := funext fun z => by
    dsimp only [F_src]
    have hv : V_cut z = (V_cut z).1 • ((1 : ℝ), (0 : ℝ)) + (V_cut z).2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [partialX, partialY]; ring
  have hF_sm : ContDiff ℝ m F_src := by rw [hF_eq]; exact ((hpx_sm.mul hV1_sm).add (hpy_sm.mul hV2_sm)).neg
  have hmul_bd : ∀ {f g : ℝ × ℝ → ℝ}, ContDiff ℝ m f → ContDiff ℝ m g →
      (∀ r ≤ m, ∀ z, ‖iteratedFDeriv ℝ r f z‖ ≤ C_We) →
      (∀ r ≤ m, ∀ z, ‖iteratedFDeriv ℝ r g z‖ ≤ B_V) →
      ∀ r ≤ m, ∀ z, ‖iteratedFDeriv ℝ r (fun q => f q * g q) z‖ ≤ (2 : ℝ) ^ m * C_We * B_V := by
    intro f g hf hg hfb hgb r hr z
    have hle := norm_iteratedFDeriv_mul_le hf hg z (by exact_mod_cast hr)
    have hsum_ch : ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) = (2 : ℝ) ^ r := by
      exact_mod_cast Nat.sum_range_choose r
    calc ‖iteratedFDeriv ℝ r (fun q => f q * g q) z‖
        ≤ ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * ‖iteratedFDeriv ℝ k f z‖ * ‖iteratedFDeriv ℝ (r - k) g z‖ := hle
      _ ≤ ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * C_We * B_V := Finset.sum_le_sum fun k hk => by
          have hk' : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hfb k (by omega) z) (Nat.cast_nonneg _))
            (hgb (r - k) (by omega) z) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hCWe)
      _ = (∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ)) * (C_We * B_V) := by
          simp_rw [mul_assoc, ← Finset.sum_mul]
      _ = (2 : ℝ) ^ r * C_We * B_V := by rw [hsum_ch]; ring
      _ ≤ (2 : ℝ) ^ m * C_We * B_V :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hr) hCWe) hBV
  have hF_bd : ∀ r ≤ m, ∀ z, ‖iteratedFDeriv ℝ r F_src z‖ ≤ B_F := fun r hr z => by
    rw [hF_eq]
    have h1 : ContDiffAt ℝ r (fun q => partialX W_e q * (V_cut q).1) z :=
      (hpx_sm.mul hV1_sm).contDiffAt.of_le (by exact_mod_cast hr)
    have h2 : ContDiffAt ℝ r (fun q => partialY W_e q * (V_cut q).2) z :=
      (hpy_sm.mul hV2_sm).contDiffAt.of_le (by exact_mod_cast hr)
    change ‖iteratedFDeriv ℝ r (-((fun q => partialX W_e q * (V_cut q).1) + (fun q => partialY W_e q * (V_cut q).2))) z‖ ≤ B_F
    rw [iteratedFDeriv_neg_apply, norm_neg, iteratedFDeriv_add_apply h1 h2]
    have hb1 := hmul_bd hpx_sm hV1_sm hpx_bd hV1_bd r hr z
    have hb2 := hmul_bd hpy_sm hV2_sm hpy_bd hV2_bd r hr z
    refine (norm_add_le _ _).trans ((add_le_add hb1 hb2).trans (le_of_eq ?_))
    dsimp [B_F]; rw [pow_succ]; ring
  have hF_zero : ∀ p, p ∉ sqr ρ → F_src p = 0 := fun p hp => by
    dsimp [F_src]; rw [hV_zero p hp, map_zero, neg_zero]
  refine ⟨hF_sm, hF_bd, hF_sm, fun r hr => ?_⟩
  let S : Set (ℝ × ℝ) := Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ
  have hS_eq : S = sqr ρ := by
    ext p; simp only [S, sqr, mem_prod, mem_Icc, mem_ofPred_eq, abs_le]
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hS_vol : volume.real S = (2 * ρ) ^ 2 := by
    rw [Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ ρ - -ρ)]
    ring
  have hind_le : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r F_src p‖ ^ 2 ≤ S.indicator (fun _ => B_F ^ 2) p := fun p => by
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp]; exact pow_le_pow_left₀ (norm_nonneg _) (hF_bd r hr p) 2
    · have hp' : p ∉ sqr ρ := hS_eq ▸ hp
      rw [iteratedFDeriv_eq_zero_outside_sqr hF_zero r p hp', norm_zero, zero_pow two_ne_zero]
      exact indicator_nonneg (fun _ _ => sq_nonneg _) p
  have hind_int : Integrable (S.indicator (fun _ : ℝ × ℝ => B_F ^ 2)) volume :=
    (integrableOn_const (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)).integrable_indicator hS_meas
  have hcont_f : Continuous (fun p : ℝ × ℝ => ‖iteratedFDeriv ℝ r F_src p‖ ^ 2) :=
    ((hF_sm.continuous_iteratedFDeriv (by exact_mod_cast hr)).norm).pow 2
  have hint : Integrable (fun p : ℝ × ℝ => ‖iteratedFDeriv ℝ r F_src p‖ ^ 2) volume :=
    hind_int.mono' hcont_f.aestronglyMeasurable (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hind_le p)
  refine ⟨hint, ?_⟩
  calc ∫ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r F_src p‖ ^ 2
      ≤ ∫ p : ℝ × ℝ, S.indicator (fun _ => B_F ^ 2) p := integral_mono hint hind_int hind_le
    _ = volume.real S * B_F ^ 2 := by rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul]
    _ = (2 * ρ * B_F) ^ 2 := by rw [hS_vol]; ring

/-! ### Part 2: Asymptotic Scale Thresholds for Lemma 13.1 -/

/-- Pure parameter thresholds for `lv = level L1 j`: for `L_thr ≤ lv.L`, bounds `lv.d ≥ 2`,
`lv.Rb ≥ 1`, `lv.L ^ 2 ≤ lv.Q ^ 610`, `lv.Q ^ A / lv.D ^ (9/10) ≤ ε_We`, and absorbs all
sub-exponential factors into `exp (Cm * lv.l)` so `backscalar_bootstrap_close` applies verbatim! -/
private lemma backscalar_scale_thresholds (K : OldConsts) (m : ℕ)
    {Cr' Ck A ε_We C_β C_ε C_F : ℝ}
    (hCr' : 0 < Cr') (hε_We : 0 < ε_We) (hCβ : 0 < C_β) (_hCε : 0 < C_ε) (_hCF : 0 < C_F) :
    let Cm : ℝ := max (Ck + 1) (4 * (m : ℝ) * |K.C| + |K.C| + 4)
    ∃ L_thr : ℝ, ∀ (L1 : ℝ) (j : ℕ), 1 ≤ L1 → 2 ≤ j → L_thr ≤ Params.L L1 j →
      let lv := level L1 j
      let W_inv : ℝ := (lv.Q ^ (610 : ℝ) * lv.L ^ 4 * exp (2 * |K.C| * lv.l)) ^ m
      2 ≤ lv.d ∧ 1 ≤ lv.Rb ∧ 1 ≤ lv.L ∧ 1 ≤ lv.Q ∧ 0 ≤ lv.l ∧
      lv.L ^ 2 ≤ lv.Q ^ (610 : ℝ) ∧
      lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) ≤ ε_We ∧
      ((m : ℝ) + 1) * lv.L ≤ exp lv.l ∧
      C_β * (Cr' * lv.Q ^ 3 / lv.Q ^ (1500 : ℝ)) * (lv.L * exp (|K.C| * lv.l)) * W_inv ^ 2 ≤ Cr' * exp (Cm * lv.l) ∧
      C_ε * lv.L * (C_F * lv.Rb) ≤ exp (Cm * lv.l) ∧
      (2 : ℝ) ^ m * ((m : ℝ) + 1) * (lv.L * exp (|K.C| * lv.l)) * W_inv ≤ exp (Cm * lv.l) := by
  intro Cm
  have hCm_ge : 4 * (m : ℝ) * |K.C| + |K.C| + 4 ≤ Cm := le_max_right _ _
  obtain ⟨x_d, _, hxd⟩ := Params.log_pow_le_sqrt (10000 * (25 / 16)) (log (1 / 200)) 0.001 (by positivity) 2
  obtain ⟨x_We, _, hxWe⟩ := Params.log_pow_le_sqrt ((|A| + 1) * (25 / 16)) (log ε_We) (0.001 * (9 / 10)) (by positivity) 2
  let M_Q : ℝ := max (1220 * (m : ℝ) + 1) 1001
  have hMQ_pos : 0 < M_Q := by dsimp [M_Q]; positivity
  obtain ⟨x_log2, hxlog2⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) (s := 1) (by norm_num)).bound
      (c := 1 / (M_Q * (25 / 16))) (by positivity))
  let M_L : ℝ := 8 * (m : ℝ) + 4
  have hML_pos : 0 < M_L := by dsimp [M_L]; positivity
  obtain ⟨x_log1, hxlog1⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (1 : ℝ) (s := 1) (by norm_num)).bound
      (c := 1 / (M_L * (5 / 4))) (by positivity))
  let C_big : ℝ := max (max ((m : ℝ) + 1) C_β) (max (C_ε * C_F) ((2 : ℝ) ^ m * ((m : ℝ) + 1))) + 1
  have hCbig_ge1 : 1 ≤ C_big := by
    dsimp [C_big]
    have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    linarith [le_max_left ((m : ℝ) + 1) C_β,
      le_max_left (max ((m : ℝ) + 1) C_β) (max (C_ε * C_F) ((2 : ℝ) ^ m * ((m : ℝ) + 1)))]
  let x_l : ℝ := max (max (max x_d x_We) (max x_log2 x_log1)) (max (2 * log C_big + 2) 100)
  have hxl_ge100 : 100 ≤ x_l := (le_max_right _ _).trans (le_max_right _ _)
  let L_thr : ℝ := max (x_l ^ (5 / 4 : ℝ)) (exp 10)
  refine ⟨L_thr, fun L1 j h1 hj hL => ?_⟩
  intro lv W_inv
  have hL_pos : 0 < lv.L := Params.L_pos L1 j h1
  have hL1 : 1 ≤ lv.L := Params.one_le_L L1 j h1
  have hl_pos : 0 < lv.l := Params.L_pos L1 (j - 1) h1
  have hl1 : 1 ≤ lv.l := Params.one_le_L L1 (j - 1) h1
  have hQpos : 0 < lv.Q := Params.Q_pos L1 j
  have hQ1 : 1 ≤ lv.Q := Params.one_le_Q L1 j
  have hl_ge : x_l ≤ lv.l := by
    have h1' : x_l ^ (5 / 4 : ℝ) ≤ Params.L L1 (j - 1) ^ (5 / 4 : ℝ) := by
      rw [← Params.L_pred L1 j h1 hj]; exact (le_max_left _ _).trans hL
    exact (Real.rpow_le_rpow_iff (by linarith) hl_pos.le (by norm_num : (0 : ℝ) < 5 / 4)).mp h1'
  have hlogL_10 : 10 ≤ log lv.L := by
    have h := Real.log_le_log (exp_pos 10) ((le_max_right _ _).trans hL)
    rwa [log_exp] at h
  have hlogL_eq : log lv.L = 5 / 4 * log lv.l := Params.log_L_pred L1 j h1 hj
  -- 1. `2 ≤ lv.d`
  have hd_ge2 : 2 ≤ lv.d := by
    have hl_xd : x_d ≤ lv.l := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hl_ge
    have hk := hxd lv.l hl_xd
    have hcalM_eq : lv.calM = exp (10000 * log lv.L ^ 2) := by
      show exp (log lv.L ^ 2) ^ 10000 = _; rw [← Real.exp_natCast_mul]; norm_cast
    have hcalM_le : lv.calM ≤ lv.D / 200 := by
      rw [hcalM_eq, hlogL_eq]
      calc exp (10000 * (5 / 4 * log lv.l) ^ 2)
          ≤ exp (log (1 / 200) + 0.001 * √lv.l) := by
            apply Real.exp_le_exp.mpr
            have hmul : 10000 * (5 / 4 * log lv.l) ^ 2 = (10000 * (25 / 16)) * log lv.l ^ 2 := by ring
            linarith only [hk, hmul]
        _ = lv.D / 200 := by
            rw [Real.exp_add, Real.exp_log (by norm_num)]; show (1 / 200 : ℝ) * lv.D = _; ring
    show 2 ≤ lv.D / (100 * lv.calM)
    rw [hcalM_eq] at hcalM_le ⊢
    rw [le_div_iff₀ (mul_pos (by norm_num) (exp_pos _))]
    calc 2 * (100 * exp (10000 * log lv.L ^ 2)) = 200 * exp (10000 * log lv.L ^ 2) := by ring
      _ ≤ 200 * (lv.D / 200) := mul_le_mul_of_nonneg_left hcalM_le (by norm_num)
      _ = lv.D := by ring
  -- 2. `1 ≤ lv.Rb`
  have hRb_ge1 : 1 ≤ lv.Rb := by
    show 1 ≤ lv.D * lv.Q ^ 1000
    have hQ1000 : lv.Q ^ 1000 = exp (1000 * log lv.L ^ 2) := by
      show exp (log lv.L ^ 2) ^ 1000 = _; rw [← Real.exp_natCast_mul]; norm_cast
    rw [hQ1000]
    exact one_le_mul_of_one_le_of_one_le (one_le_exp (by positivity)) (one_le_exp (by positivity))
  -- 3. `lv.L ^ 2 ≤ lv.Q ^ 610`
  have hL2_Q610 : lv.L ^ 2 ≤ lv.Q ^ (610 : ℝ) := by
    have h1' : lv.L ^ 2 ≤ lv.Q := by
      have h := Real.exp_le_exp.mpr (show 2 * log lv.L ≤ log lv.L ^ 2 by nlinarith only [hlogL_10])
      rwa [show exp (2 * log lv.L) = lv.L ^ 2 by
        rw [show (2 : ℝ) * log lv.L = ((2 : ℕ) : ℝ) * log lv.L by norm_num, Real.exp_natCast_mul, Real.exp_log hL_pos]] at h
    exact h1'.trans ((Real.rpow_one lv.Q).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)))
  -- 4. `lv.Q ^ A / lv.D ^ (9/10) ≤ ε_We`
  have hQA_le : lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) ≤ ε_We := by
    have hl_xWe : x_We ≤ lv.l := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hl_ge
    have hk := hxWe lv.l hl_xWe
    have hD_pos : 0 < lv.D ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos (exp_pos _) _
    rw [div_le_iff₀ hD_pos]
    have hQ_le : lv.Q ^ A ≤ lv.Q ^ (|A| + 1) := Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith [le_abs_self A])
    refine hQ_le.trans ?_
    show exp (log lv.L ^ 2) ^ (|A| + 1) ≤ ε_We * exp (0.001 * √lv.l) ^ (9 / 10 : ℝ)
    rw [← Real.exp_mul, ← Real.exp_mul, hlogL_eq]
    calc exp ((5 / 4 * log lv.l) ^ 2 * (|A| + 1))
        ≤ exp (log ε_We + 0.001 * (9 / 10) * √lv.l) := by
          apply Real.exp_le_exp.mpr
          have hmul : (5 / 4 * log lv.l) ^ 2 * (|A| + 1) = ((|A| + 1) * (25 / 16)) * log lv.l ^ 2 := by ring
          linarith only [hk, hmul]
      _ = ε_We * exp (0.001 * √lv.l * (9 / 10)) := by
          rw [Real.exp_add, Real.exp_log hε_We]; congr 2; ring
  -- Key log bounds in terms of `lv.l`:
  have hlog2_l : M_Q * log lv.L ^ 2 ≤ lv.l := by
    have hl_x2 : x_log2 ≤ lv.l := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hl_ge
    have hx := hxlog2 lv.l hl_x2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_two, Real.rpow_one,
      abs_of_nonneg (sq_nonneg _), abs_of_pos hl_pos] at hx
    rw [hlogL_eq]
    have hmul := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ M_Q * (25 / 16))
    have heq1 : M_Q * (25 / 16) * (1 / (M_Q * (25 / 16)) * lv.l) = lv.l := by field_simp [hMQ_pos.ne']
    have heq2 : M_Q * (5 / 4 * log lv.l) ^ 2 = M_Q * (25 / 16) * log lv.l ^ 2 := by ring
    linarith only [hmul, heq1, heq2]
  have hlog1_l : M_L * log lv.L ≤ lv.l := by
    have hl_x1 : x_log1 ≤ lv.l := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hl_ge
    have hx := hxlog1 lv.l hl_x1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_one, Real.rpow_one,
      abs_of_nonneg (Real.log_nonneg hl1), abs_of_pos hl_pos] at hx
    rw [hlogL_eq]
    have hmul := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ M_L * (5 / 4))
    have heq1 : M_L * (5 / 4) * (1 / (M_L * (5 / 4)) * lv.l) = lv.l := by field_simp [hML_pos.ne']
    have heq2 : M_L * (5 / 4 * log lv.l) = M_L * (5 / 4) * log lv.l := by ring
    linarith only [hmul, heq1, heq2]
  have hlogC_half : log C_big ≤ lv.l / 2 := by
    have h2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hl_ge
    linarith
  have hCbig_le : C_big ≤ exp lv.l := by
    calc C_big = exp (log C_big) := (Real.exp_log (by linarith)).symm
      _ ≤ exp lv.l := Real.exp_le_exp.mpr (by linarith [Real.log_nonneg hCbig_ge1])
  have hD_le_l : lv.D ≤ exp lv.l := by
    show exp (0.001 * √lv.l) ≤ exp lv.l
    have hs : √lv.l ≤ lv.l := Real.sqrt_le_iff.mpr ⟨hl_pos.le, by nlinarith only [hl1]⟩
    exact Real.exp_le_exp.mpr (by linarith only [hs, hl_pos])
  have hQ_1000_l : lv.Q ^ 1000 ≤ exp lv.l := by
    show exp (log lv.L ^ 2) ^ 1000 ≤ exp lv.l
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have h1' : (1000 : ℝ) ≤ M_Q := by dsimp [M_Q]; linarith [le_max_right (1220 * (m : ℝ) + 1) 1001]
    have h2' : (1000 : ℝ) * log lv.L ^ 2 ≤ M_Q * log lv.L ^ 2 := mul_le_mul_of_nonneg_right h1' (sq_nonneg _)
    push_cast; linarith only [h2', hlog2_l]
  have hQ_1220m_l : (lv.Q ^ (610 : ℝ)) ^ (2 * m) ≤ exp lv.l := by
    show (exp (log lv.L ^ 2) ^ (610 : ℝ)) ^ (2 * m) ≤ exp lv.l
    rw [← Real.exp_mul, ← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have h1' : 1220 * (m : ℝ) ≤ M_Q := by dsimp [M_Q]; linarith [le_max_left (1220 * (m : ℝ) + 1) 1001]
    have h2' : (1220 * (m : ℝ)) * log lv.L ^ 2 ≤ M_Q * log lv.L ^ 2 := mul_le_mul_of_nonneg_right h1' (sq_nonneg _)
    have hrew : ((2 * m : ℕ) : ℝ) * (log lv.L ^ 2 * 610) = (1220 * (m : ℝ)) * log lv.L ^ 2 := by push_cast; ring
    linarith only [hrew, h2', hlog2_l]
  have hL_8m1_l : lv.L ^ (8 * m + 1) ≤ exp lv.l := by
    have h1' : lv.L ^ (8 * m + 1) = exp (((8 * m + 1 : ℕ) : ℝ) * log lv.L) := by
      rw [Real.exp_natCast_mul, Real.exp_log hL_pos]
    rw [h1']; apply Real.exp_le_exp.mpr
    have h2' : ((8 * m + 1 : ℕ) : ℝ) ≤ M_L := by dsimp [M_L]; push_cast; linarith
    exact (mul_le_mul_of_nonneg_right h2' (Real.log_nonneg hL1)).trans hlog1_l
  -- 5. `((m : ℝ) + 1) * lv.L ≤ exp lv.l`
  have hm1_L : ((m : ℝ) + 1) * lv.L ≤ exp lv.l := by
    have hle : ((m : ℝ) + 1) ≤ C_big := by
      dsimp [C_big]
      linarith [le_max_left ((m : ℝ) + 1) C_β,
        le_max_left (max ((m : ℝ) + 1) C_β) (max (C_ε * C_F) ((2 : ℝ) ^ m * ((m : ℝ) + 1)))]
    have hlog1 : log ((m : ℝ) + 1) ≤ lv.l / 2 := (Real.log_le_log (by positivity) hle).trans hlogC_half
    have hlog2 : log lv.L ≤ lv.l / 2 := by
      have : 2 * log lv.L ≤ M_L * log lv.L := mul_le_mul_of_nonneg_right (by dsimp [M_L]; linarith) (Real.log_nonneg hL1)
      linarith only [this, hlog1_l]
    calc ((m : ℝ) + 1) * lv.L = exp (log ((m : ℝ) + 1) + log lv.L) := by
          rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log hL_pos]
      _ ≤ exp lv.l := Real.exp_le_exp.mpr (by linarith only [hlog1, hlog2])
  -- 6. `C_β * (Cr' * lv.Q^3 / lv.Q^1500) * (lv.L * exp(|K.C| * l)) * W_inv^2 ≤ Cr' * exp (Cm * l)`
  have hβ_le : C_β * (Cr' * lv.Q ^ 3 / lv.Q ^ (1500 : ℝ)) * (lv.L * exp (|K.C| * lv.l)) * W_inv ^ 2 ≤
      Cr' * exp (Cm * lv.l) := by
    have hQ_rat : lv.Q ^ 3 / lv.Q ^ (1500 : ℝ) ≤ 1 := by
      have hQ1500_pos : 0 < lv.Q ^ (1500 : ℝ) := Real.rpow_pos_of_pos hQpos _
      rw [div_le_one hQ1500_pos, ← Real.rpow_natCast lv.Q 3]
      exact Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
    have hnu_le : Cr' * lv.Q ^ 3 / lv.Q ^ (1500 : ℝ) ≤ Cr' := by
      rw [mul_div_assoc]; exact mul_le_of_le_one_right hCr'.le hQ_rat
    have hCβ_le : C_β ≤ exp lv.l :=
      (by dsimp [C_big]; linarith [le_max_right ((m : ℝ) + 1) C_β,
        le_max_left (max ((m : ℝ) + 1) C_β) (max (C_ε * C_F) ((2 : ℝ) ^ m * ((m : ℝ) + 1)))]: C_β ≤ C_big).trans hCbig_le
    have hW2_eq : lv.L * W_inv ^ 2 = (lv.Q ^ (610 : ℝ)) ^ (2 * m) * lv.L ^ (8 * m + 1) * exp (4 * (m : ℝ) * |K.C| * lv.l) := by
      have hW_sq : W_inv ^ 2 = (lv.Q ^ (610 : ℝ)) ^ (2 * m) * lv.L ^ (8 * m) * exp (4 * (m : ℝ) * |K.C| * lv.l) := by
        dsimp only [W_inv]
        rw [← pow_mul, mul_comm m 2, mul_pow, mul_pow, ← pow_mul, ← Real.exp_natCast_mul]
        have h1' : 4 * (2 * m) = 8 * m := by ring
        rw [h1']; congr 2; push_cast; ring
      rw [hW_sq]
      calc lv.L * ((lv.Q ^ (610 : ℝ)) ^ (2 * m) * lv.L ^ (8 * m) * exp (4 * (m : ℝ) * |K.C| * lv.l))
          = (lv.Q ^ (610 : ℝ)) ^ (2 * m) * (lv.L ^ (8 * m) * lv.L) * exp (4 * (m : ℝ) * |K.C| * lv.l) := by ring
        _ = (lv.Q ^ (610 : ℝ)) ^ (2 * m) * lv.L ^ (8 * m + 1) * exp (4 * (m : ℝ) * |K.C| * lv.l) := by rw [pow_succ]
    have hW2_le : lv.L * W_inv ^ 2 ≤ exp ((4 * (m : ℝ) * |K.C| + 2) * lv.l) := by
      rw [hW2_eq]
      calc (lv.Q ^ (610 : ℝ)) ^ (2 * m) * lv.L ^ (8 * m + 1) * exp (4 * (m : ℝ) * |K.C| * lv.l)
          ≤ exp lv.l * exp lv.l * exp (4 * (m : ℝ) * |K.C| * lv.l) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hQ_1220m_l hL_8m1_l (by positivity) (exp_pos _).le) (exp_pos _).le
        _ = exp ((4 * (m : ℝ) * |K.C| + 2) * lv.l) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hW2_nn : 0 ≤ W_inv ^ 2 := sq_nonneg _
    have hQ1500_nn : 0 ≤ lv.Q ^ (1500 : ℝ) := (Real.rpow_pos_of_pos hQpos _).le
    calc C_β * (Cr' * lv.Q ^ 3 / lv.Q ^ (1500 : ℝ)) * (lv.L * exp (|K.C| * lv.l)) * W_inv ^ 2
        = (Cr' * lv.Q ^ 3 / lv.Q ^ (1500 : ℝ)) * (C_β * ((lv.L * W_inv ^ 2) * exp (|K.C| * lv.l))) := by ring
      _ ≤ Cr' * (exp lv.l * (exp ((4 * (m : ℝ) * |K.C| + 2) * lv.l) * exp (|K.C| * lv.l))) :=
          mul_le_mul hnu_le
            (mul_le_mul hCβ_le (mul_le_mul_of_nonneg_right hW2_le (exp_pos _).le) (by positivity) (exp_pos _).le)
            (by positivity) hCr'.le
      _ = Cr' * exp ((4 * (m : ℝ) * |K.C| + |K.C| + 3) * lv.l) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ Cr' * exp (Cm * lv.l) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hl_pos.le)) hCr'.le
  -- 7. `C_ε * lv.L * (C_F * lv.Rb) ≤ exp (Cm * lv.l)`
  have hε_le : C_ε * lv.L * (C_F * lv.Rb) ≤ exp (Cm * lv.l) := by
    have hC_le : C_ε * C_F ≤ exp lv.l :=
      (by dsimp [C_big]; linarith [le_max_left (C_ε * C_F) ((2 : ℝ) ^ m * ((m : ℝ) + 1)),
        le_max_right (max ((m : ℝ) + 1) C_β) (max (C_ε * C_F) ((2 : ℝ) ^ m * ((m : ℝ) + 1)))]: C_ε * C_F ≤ C_big).trans hCbig_le
    have hL_le : lv.L ≤ exp lv.l :=
      ((pow_le_pow_right₀ hL1 (by omega : 1 ≤ 8 * m + 1)).trans hL_8m1_l).trans_eq' (by rw [pow_one])
    have hRb_le : lv.Rb ≤ exp (2 * lv.l) := by
      show lv.D * lv.Q ^ 1000 ≤ exp (2 * lv.l)
      calc lv.D * lv.Q ^ 1000 ≤ exp lv.l * exp lv.l := mul_le_mul hD_le_l hQ_1000_l (by positivity) (exp_pos _).le
        _ = exp (2 * lv.l) := by rw [← Real.exp_add]; congr 1; ring
    calc C_ε * lv.L * (C_F * lv.Rb) = (C_ε * C_F) * lv.L * lv.Rb := by ring
      _ ≤ exp lv.l * exp lv.l * exp (2 * lv.l) :=
          mul_le_mul (mul_le_mul hC_le hL_le hL_pos.le (exp_pos _).le) hRb_le (zero_le_one.trans hRb_ge1) (by positivity)
      _ = exp (4 * lv.l) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ exp (Cm * lv.l) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by
          have : 0 ≤ 4 * (m : ℝ) * |K.C| + |K.C| := by positivity
          linarith) hl_pos.le)
  -- 8. `(2 : ℝ) ^ m * ((m : ℝ) + 1) * (lv.L * exp (|K.C| * lv.l)) * W_inv ≤ exp (Cm * lv.l)`
  have hW_conv_le : (2 : ℝ) ^ m * ((m : ℝ) + 1) * (lv.L * exp (|K.C| * lv.l)) * W_inv ≤ exp (Cm * lv.l) := by
    have hC_le : (2 : ℝ) ^ m * ((m : ℝ) + 1) ≤ exp lv.l :=
      (by dsimp [C_big]; linarith [le_max_right (C_ε * C_F) ((2 : ℝ) ^ m * ((m : ℝ) + 1)),
        le_max_right (max ((m : ℝ) + 1) C_β) (max (C_ε * C_F) ((2 : ℝ) ^ m * ((m : ℝ) + 1)))]: (2 : ℝ) ^ m * ((m : ℝ) + 1) ≤ C_big).trans hCbig_le
    have hW_ge1 : 1 ≤ W_inv := by
      dsimp [W_inv]
      exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hQ1 (by norm_num)) (one_le_pow₀ hL1))
        (one_le_exp (by positivity)))
    have hW_le_W2 : W_inv ≤ W_inv ^ 2 :=
      (le_mul_of_one_le_right (zero_le_one.trans hW_ge1) hW_ge1).trans_eq (sq W_inv).symm
    have hW_le : lv.L * W_inv ≤ exp ((4 * (m : ℝ) * |K.C| + 2) * lv.l) := by
      have hW2_eq : lv.L * W_inv ^ 2 = (lv.Q ^ (610 : ℝ)) ^ (2 * m) * lv.L ^ (8 * m + 1) * exp (4 * (m : ℝ) * |K.C| * lv.l) := by
        have hW_sq : W_inv ^ 2 = (lv.Q ^ (610 : ℝ)) ^ (2 * m) * lv.L ^ (8 * m) * exp (4 * (m : ℝ) * |K.C| * lv.l) := by
          dsimp only [W_inv]
          rw [← pow_mul, mul_comm m 2, mul_pow, mul_pow, ← pow_mul, ← Real.exp_natCast_mul]
          have h1' : 4 * (2 * m) = 8 * m := by ring
          rw [h1']; congr 2; push_cast; ring
        rw [hW_sq]
        calc lv.L * ((lv.Q ^ (610 : ℝ)) ^ (2 * m) * lv.L ^ (8 * m) * exp (4 * (m : ℝ) * |K.C| * lv.l))
            = (lv.Q ^ (610 : ℝ)) ^ (2 * m) * (lv.L ^ (8 * m) * lv.L) * exp (4 * (m : ℝ) * |K.C| * lv.l) := by ring
          _ = (lv.Q ^ (610 : ℝ)) ^ (2 * m) * lv.L ^ (8 * m + 1) * exp (4 * (m : ℝ) * |K.C| * lv.l) := by rw [pow_succ]
      calc lv.L * W_inv ≤ lv.L * W_inv ^ 2 := mul_le_mul_of_nonneg_left hW_le_W2 hL_pos.le
        _ = (lv.Q ^ (610 : ℝ)) ^ (2 * m) * lv.L ^ (8 * m + 1) * exp (4 * (m : ℝ) * |K.C| * lv.l) := hW2_eq
        _ ≤ exp lv.l * exp lv.l * exp (4 * (m : ℝ) * |K.C| * lv.l) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hQ_1220m_l hL_8m1_l (by positivity) (exp_pos _).le) (exp_pos _).le
        _ = exp ((4 * (m : ℝ) * |K.C| + 2) * lv.l) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc (2 : ℝ) ^ m * ((m : ℝ) + 1) * (lv.L * exp (|K.C| * lv.l)) * W_inv
        = ((2 : ℝ) ^ m * ((m : ℝ) + 1)) * ((lv.L * W_inv) * exp (|K.C| * lv.l)) := by ring
      _ ≤ exp lv.l * (exp ((4 * (m : ℝ) * |K.C| + 2) * lv.l) * exp (|K.C| * lv.l)) :=
          mul_le_mul hC_le (mul_le_mul_of_nonneg_right hW_le (exp_pos _).le) (by positivity) (exp_pos _).le
      _ = exp ((4 * (m : ℝ) * |K.C| + |K.C| + 3) * lv.l) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ exp (Cm * lv.l) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hl_pos.le)
  exact ⟨hd_ge2, hRb_ge1, hL1, hQ1, hl_pos.le, hL2_Q610, hQA_le, hm1_L, hβ_le, hε_le, hW_conv_le⟩

/-! ### Part 3: PDE Equivalence & Complete Proof of `SQG.backscalar` -/

/-- Exact PDE equivalence on `Ioo 0 t0`: converts the `HasDerivWithinAt` backward nonlinear PDE for
`u` into `stripResidual ... (o.We + u) = o.resE ...` using `Kd_add`! -/
private lemma backscalar_pde_equiv (ϱ : GevreyBump) {lv : Level} {P : Profile} {h : StripInput}
    {o : SlowOut} {t0 d B_We B_u : ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hd_eq : lv.d = d) (hd : 0 < d) (hBWe : 0 ≤ B_We) (hBu : 0 ≤ B_u)
    (hWe_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => o.We P a.1 a.2) (Icc 0 t0 ×ˢ univ))
    (hWe_sm : ∀ t ∈ Icc 0 t0, ContDiff ℝ 1 (o.We P t))
    (hWe_bd : ∀ t ∈ Icc 0 t0, ∀ z, |o.We P t z| ≤ B_We ∧ ‖fderiv ℝ (o.We P t) z‖ ≤ B_We)
    (hu_sm : ∀ t ∈ Icc 0 t0, ContDiff ℝ 1 (u t))
    (hu_bd : ∀ t ∈ Icc 0 t0, ∀ z, |u t z| ≤ B_u ∧ ‖fderiv ℝ (u t) z‖ ≤ B_u)
    (hu_pde : ∀ s ∈ Icc 0 t0, ∀ z : ℝ × ℝ,
      let V_bg := fun q => o.Ve s q + cutField ϱ lv.Rb (h.V1 s) q + lv.nu h.F s • Kd ϱ d (o.We P s) q
      let V_nl := fun q => lv.nu h.F s • Kd ϱ d (u s) q
      HasDerivWithinAt (fun σ => u σ z)
        (-(fderiv ℝ (u s) z (affFieldCLM h.M h.F s z + V_bg z + V_nl z)) -
          fderiv ℝ (o.We P s) z (V_nl z) + -(fderiv ℝ (o.We P s) z (cutField ϱ lv.Rb (h.V1 s) z)))
        (Icc 0 t0) s) :
    ∀ t ∈ Ioo 0 t0, ∀ p : ℝ × ℝ,
      stripResidual ϱ lv ⟨h.M, h.F, h.b0, o.Ve, fun t => cutField ϱ lv.Rb (h.V1 t)⟩
          ⟨fun t z => o.We P t z + u t z, fun _ => 0⟩ t p =
        o.resE ϱ lv P h t p := by
  intro t ht p
  have ht_Icc : t ∈ Icc 0 t0 := Ioo_subset_Icc_self ht
  have hnhds : Icc 0 t0 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hWe_t_diff : DifferentiableAt ℝ (fun σ => o.We P σ p) t := by
    have hmap : ContDiffAt ℝ 1 (fun σ : ℝ => (σ, p)) t := (contDiffAt_id.prodMk contDiffAt_const)
    have hcomp := (hWe_c1.contDiffAt (prod_mem_nhds hnhds univ_mem)).comp t hmap
    exact hcomp.differentiableAt one_ne_zero
  have hu_t_hd : HasDerivAt (fun σ => u σ p)
      (-(fderiv ℝ (u t) p (affFieldCLM h.M h.F t p +
          (o.Ve t p + cutField ϱ lv.Rb (h.V1 t) p + lv.nu h.F t • Kd ϱ d (o.We P t) p) +
          lv.nu h.F t • Kd ϱ d (u t) p)) -
        fderiv ℝ (o.We P t) p (lv.nu h.F t • Kd ϱ d (u t) p) +
        -(fderiv ℝ (o.We P t) p (cutField ϱ lv.Rb (h.V1 t) p))) t :=
    (hu_pde t ht_Icc p).hasDerivAt hnhds
  have hdt_add : deriv (fun σ => o.We P σ p + u σ p) t =
      deriv (fun σ => o.We P σ p) t + deriv (fun σ => u σ p) t :=
    deriv_fun_add hWe_t_diff hu_t_hd.differentiableAt
  have hfd_add : fderiv ℝ (fun z => o.We P t z + u t z) p = fderiv ℝ (o.We P t) p + fderiv ℝ (u t) p :=
    ((hWe_sm t ht_Icc).differentiable one_ne_zero p |>.hasFDerivAt.add
      ((hu_sm t ht_Icc).differentiable one_ne_zero p |>.hasFDerivAt)).fderiv
  have hKd_lin : Kd ϱ d (fun z => o.We P t z + u t z) p =
      Kd ϱ d (o.We P t) p + Kd ϱ d (u t) p :=
    SQG.BackScalar.Kd_add ϱ hd hBWe hBu (hWe_sm t ht_Icc) (hu_sm t ht_Icc) (hWe_bd t ht_Icc) (hu_bd t ht_Icc) p
  have haff_u : fderiv ℝ (u t) p (affFieldCLM h.M h.F t p) =
      (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2) * fderiv ℝ (u t) p (1, 0) := by
    have hvec : affFieldCLM h.M h.F t p =
        (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2) • ((1 : ℝ), (0 : ℝ)) := by
      ext <;> simp [affFieldCLM_apply]
    rw [hvec, map_smul, smul_eq_mul]
  dsimp only [SlowOut.resE, stripResidual, stripVelocity]
  rw [hd_eq, hdt_add, hu_t_hd.deriv, hfd_add, hKd_lin, smul_add]
  change deriv (fun σ => o.We P σ p) t +
      (-(fderiv ℝ (u t) p (affFieldCLM h.M h.F t p +
          (o.Ve t p + cutField ϱ lv.Rb (h.V1 t) p + lv.nu h.F t • Kd ϱ d (o.We P t) p) +
          lv.nu h.F t • Kd ϱ d (u t) p)) -
        fderiv ℝ (o.We P t) p (lv.nu h.F t • Kd ϱ d (u t) p) +
        -(fderiv ℝ (o.We P t) p (cutField ϱ lv.Rb (h.V1 t) p))) +
      (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2) *
        (fderiv ℝ (o.We P t) p (1, 0) + fderiv ℝ (u t) p (1, 0)) +
      (fderiv ℝ (o.We P t) p (lv.nu h.F t • Kd ϱ d (o.We P t) p + lv.nu h.F t • Kd ϱ d (u t) p +
          o.Ve t p + cutField ϱ lv.Rb (h.V1 t) p) +
        fderiv ℝ (u t) p (lv.nu h.F t • Kd ϱ d (o.We P t) p + lv.nu h.F t • Kd ϱ d (u t) p +
          o.Ve t p + cutField ϱ lv.Rb (h.V1 t) p)) =
    deriv (fun σ => o.We P σ p) t +
      (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2) * fderiv ℝ (o.We P t) p (1, 0) +
      fderiv ℝ (o.We P t) p (lv.nu h.F t • Kd ϱ d (o.We P t) p + o.Ve t p + 0)
  simp only [map_add, add_zero]
  rw [haff_u]
  ring

/-- **Complete proof of `SQG.backscalar`** (`sqg.tex` Lemma 13.1, lines 2449–2495).
Signature is definitionally identical (`rfl`) to `SQG.backscalar` in `Sqg/Strip/Finish.lean`. -/
theorem backscalar_proof (ϱ : GevreyBump) (P : Profile) (hP : P.IsStrip) (K : OldConsts)
    (τ c₁ CV cr Cr lamlo lamhi α₀ : ℝ) (_hτ : 0 < τ) (_hτ1 : τ ≤ 1) (hc₁ : 0 < c₁) (hCV : 0 < CV)
    (_hcr : 0 < cr) (_hlam : 0 < lamlo) (hα₀ : 0 < α₀) (hαc : α₀ < c₁ / 4) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ k : ℕ, ∃ m' : ℕ, ∀ Ck A : ℝ, ∃ Lk : ℝ,
      ∀ (L1 : ℝ) (j : ℕ) (lv : Level) (lamf : ℝ) (h : StripInput) (t0 : ℝ) (cf : Coeffs)
        (o : SlowOut) (uT : ℝ × ℝ → ℝ) (M : ℕ),
      lv = level L1 j → 1 ≤ L1 → 2 ≤ j → Lk ≤ lv.L → lamlo ≤ lamf → lamf ≤ lamhi →
      h.Admissible K τ c₁ CV lv → Joint lv lamf τ cr Cr h t0 cf →
      m' ≤ M → o.Good ϱ P lv h t0 cf M A →
      HkPlaneLe m' uT (exp (-α₀ * lv.L / 2 + Ck * lv.l)) →
      ∃ u : ℝ → ℝ × ℝ → ℝ,
        u t0 = uT ∧
        ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => u a.1 a.2) (Icc 0 t0 ×ˢ univ) ∧
        (∀ t ∈ Icc 0 t0, HkPlaneLe k (u t) (exp (-c₃ * lv.L))) ∧
        ∀ t ∈ Ioo 0 t0, ∀ p : ℝ × ℝ,
          stripResidual ϱ lv ⟨h.M, h.F, h.b0, o.Ve, fun t => cutField ϱ lv.Rb (h.V1 t)⟩
              ⟨fun t z => o.We P t z + u t z, fun _ => 0⟩ t p =
            o.resE ϱ lv P h t p := by
  refine ⟨α₀ / 8, by linarith, fun k => ?_⟩
  let m : ℕ := max k 6 + 3
  have hm6 : 6 ≤ m := by omega
  have hkm : k ≤ m - 3 := by omega
  refine ⟨m + 3, fun Ck A => ?_⟩
  -- Gather all order-dependent constants (independent of `lv`, `h`, `o`, `uT`)!
  obtain ⟨C_a, C_β, C_ε, hCa, hCβ, hCε, hSolve⟩ := backscalar_abstract_solve ϱ m hm6
  obtain ⟨ε₀, hε₀_pos, C_We_raw, hCWe_nn, hWe_core⟩ :=
    SQG.FinishAux.graphScalar_contDiff_and_bounds hP (m + 3) (by omega)
  let C_We : ℝ := C_We_raw + 1
  have hCWe_pos : 0 < C_We := by dsimp [C_We]; linarith
  obtain ⟨C_Kd_raw, hKd_core⟩ := SQG.FinishAux.Kd_Cm_bound_core ϱ (m + 2)
  let C_Kd : ℝ := max 0 C_Kd_raw
  obtain ⟨C_cut, hCcut_pos, hCut⟩ := cutField_gevrey_package ϱ CV hCV (m + 1)
  obtain ⟨C_sob, hCsob_pos, hSob⟩ := SQG.FinishAux.sobolev2D_Cm_le ϱ
  let Cr' : ℝ := max 1 Cr
  have hCr'_pos : 0 < Cr' := lt_of_lt_of_le one_pos (le_max_left _ _)
  let ε_We : ℝ := min ε₀ (min (P.lo / 2) (1 / 2))
  have hε_We_pos : 0 < ε_We := lt_min hε₀_pos (lt_min (by linarith [hP.lo_pos]) (by norm_num))
  let C_scale : ℝ := max 1 (max (C_Kd * C_We + C_We) (C_cut / CV))
  have hCscale_pos : 0 < C_scale := lt_of_lt_of_le one_pos (le_max_left _ _)
  let C_F : ℝ := 2 * (2 : ℝ) ^ (m + 1) * C_We * C_cut
  have hCF_pos : 0 < C_F := by dsimp [C_F]; positivity
  let Cm : ℝ := max (Ck + 1) (4 * (m : ℝ) * |K.C| + |K.C| + 4)
  -- Three asymptotic thresholds: `L_rate` (`∫ a_m ≤ 1/4`), `L_boot` (Riccati close), `L_scale`!
  obtain ⟨L_rate, hRate⟩ := SQG.FinishAux.integrated_rate_small K Cr' CV c₁ (C_a * C_scale) A
    hCr'_pos hCV hc₁ (mul_pos hCa hCscale_pos)
  obtain ⟨L_boot, hBoot⟩ := SQG.FinishAux.backscalar_bootstrap_close (Cm := Cm) hα₀ hαc hCr'_pos
  obtain ⟨L_scale, hScale⟩ := backscalar_scale_thresholds K m (Ck := Ck) (A := A) hCr'_pos hε_We_pos hCβ hCε hCF_pos
  refine ⟨max L_rate (max L_boot L_scale), fun L1 j lv lamf h t0 cf o uT M hlv hL1 hj hL _ _ hadm hJ hM hGood huT_H => ?_⟩
  have hL_eq : lv.L = Params.L L1 j := by rw [hlv]; rfl
  have hL_rate : L_rate ≤ Params.L L1 j := hL_eq ▸ (le_max_left _ _).trans hL
  have hL_boot : L_boot ≤ Params.L L1 j := hL_eq ▸ ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL_scale : L_scale ≤ Params.L L1 j := hL_eq ▸ ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hSc := hScale L1 j hL1 hj hL_scale
  rw [← hlv] at hSc
  obtain ⟨hd_ge2, hRb_ge1, hL_ge1, hQ_ge1, hl_nn, hL2_Q610, hQA_le, hm1_L, hβ_le, hε_le, hW_conv_le⟩ := hSc
  have hRate_bd := hRate L1 j hL1 hj hL_rate
  rw [← hlv] at hRate_bd
  have hBoot_pair := hBoot L1 j hL1 hj hL_boot
  rw [← hlv] at hBoot_pair
  obtain ⟨hBoot_lt, hBoot_final⟩ := hBoot_pair
  obtain ⟨d_op, hd_op⟩ : ∃ d_op : ℝ, d_op = lv.d := ⟨lv.d, rfl⟩
  obtain ⟨Rb_op, hRb_op⟩ : ∃ Rb_op : ℝ, Rb_op = lv.Rb := ⟨lv.Rb, rfl⟩
  dsimp only at hRate_bd
  rw [← hd_op] at hd_ge2 hRate_bd
  rw [← hRb_op] at hRb_ge1 hε_le
  have hCut_V1 : GevreyField lv.T (2 * Rb_op) (exp (-c₁ * lv.L)) CV 1 h.V1 := hRb_op ▸ hadm.V1
  have ht0_pos : 0 < t0 := hJ.t0_pos
  have ht0_le : t0 ≤ lv.T := hJ.t0_lt.le
  have hsub : Icc 0 t0 ⊆ Icc 0 lv.T := Icc_subset_Icc_right ht0_le
  have hQpos : 0 < lv.Q := lt_of_lt_of_le one_pos hQ_ge1
  have hQ1500_pos : 0 < lv.Q ^ (1500 : ℝ) := Real.rpow_pos_of_pos hQpos _
  -- Step 1: `o.We P` regularity & `C^{m+3}` bounds!
  have hZe_ok : ∀ t ∈ Icc 0 t0, GraphOK P (o.Ze t) := fun t ht => by
    have hcm := (hGood.Ze_bd t ht).2
    have hcm1 : CmLe P 1 (o.Ze t) (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) :=
      ⟨hcm.1.of_le (by exact_mod_cast (show 1 ≤ M by omega)), fun r hr q hq => hcm.2 r (by omega) q hq⟩
    exact graphOK_of_cmLe hP hcm1
      (hQA_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hQA_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hWe_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => o.We P a.1 a.2) (Icc 0 t0 ×ˢ univ) :=
    graphScalar_contDiffOn_one hP ht0_pos hGood.Ze_c1 hZe_ok
  have hWe_sm_bd : ∀ t ∈ Icc 0 t0,
      ContDiff ℝ (m + 3 : ℕ) (o.We P t) ∧ ∀ r ≤ m + 3, ∀ z, ‖iteratedFDeriv ℝ r (o.We P t) z‖ ≤ C_We := fun t ht => by
    have hcm := (hGood.Ze_bd t ht).2
    have hcmM : CmLe P (m + 3) (o.Ze t) ε₀ :=
      ⟨hcm.1.of_le (by exact_mod_cast (show m + 3 ≤ M by omega)),
        fun r hr q hq => (hcm.2 r (by omega) q hq).trans (hQA_le.trans (min_le_left _ _))⟩
    obtain ⟨hsm, hbd⟩ := hWe_core (o.Ze t) (hZe_ok t ht) hcmM
    exact ⟨hsm, fun r hr z => (hbd r hr z).trans (by dsimp [C_We]; linarith)⟩
  have hWe_fd_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (o.We P a.1) a.2) (Icc 0 t0 ×ˢ univ) := by
    have hjc1 := continuousOn_iteratedFDeriv_Icc (t₁ := 0) (t₂ := t0) (f := o.We P) 1 hCWe_pos.le
      hWe_c1.continuousOn (fun s hs => (hWe_sm_bd s hs).1.of_le (by exact_mod_cast (by omega : 2 ≤ m + 3)))
      (fun s hs r hr z => (hWe_sm_bd s hs).2 r (by omega) z)
    exact ((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).continuous.comp_continuousOn hjc1).congr fun a _ => by
      apply ContinuousLinearMap.ext; intro q; simp
  -- Step 2: `ν`, `V_bg`, `F_src` continuity, smoothness, and quantitative bounds!
  let M_nu : ℝ := Cr' * lv.Q ^ 3 / lv.Q ^ (1500 : ℝ)
  have hMnu_nn : 0 ≤ M_nu := div_nonneg (mul_nonneg hCr'_pos.le (pow_nonneg hQpos.le 3)) hQ1500_pos.le
  have hnu_pos_bd : ∀ t ∈ Icc 0 t0, 0 ≤ lv.nu h.F t ∧ lv.nu h.F t ≤ M_nu := fun t ht => by
    have hpos : 0 < lv.nu h.F t := by
      unfold Level.nu Level.R
      have hH : 0 < lv.H := by rw [hlv]; change 0 < Params.H L1 j; exact Finset.prod_pos fun k _ => Params.Q_pos L1 k
      have hgt : 0 < Frame.g h.F t := hadm.old.flow.g_pos hadm.old.trace (hsub ht)
      have hgT : 0 < Frame.g h.F lv.T := hadm.old.flow.g_pos hadm.old.trace ⟨ht0_pos.le.trans ht0_le, le_rfl⟩
      exact div_pos (mul_pos hH hgt) hgT
    have hQ1500_eq : lv.Q ^ (1500 : ℝ) = lv.Q ^ 1500 := by
      rw [show (1500 : ℝ) = ((1500 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h1 := hJ.tiny t ht
    rw [← hQ1500_eq] at h1
    refine ⟨hpos.le, h1.trans ?_⟩
    dsimp [M_nu]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 Cr) (pow_nonneg hQpos.le 3))
      hQ1500_pos.le
  have hnu_c : ContinuousOn (lv.nu h.F) (Icc 0 t0) := by
    have hg_c := (SQG.FinishAux.continuousOn_frame_g hadm.old).mono hsub
    have heq : lv.nu h.F = fun t => (lv.H / Frame.g h.F lv.T) * Frame.g h.F t := funext fun t => by
      unfold Level.nu Level.R; ring
    rw [heq]; exact continuousOn_const.mul hg_c
  have hnu_abs : ∀ s ∈ Icc 0 t0, |lv.nu h.F s| ≤ M_nu := fun s hs => by
    rw [abs_of_nonneg (hnu_pos_bd s hs).1]; exact (hnu_pos_bd s hs).2
  have hKd_We := Kd_boundedVel ϱ hadm.old ht0_pos ht0_le hd_ge2 hCWe_pos.le hMnu_nn hnu_pos_bd m
    hWe_c1.continuousOn (fun s hs => (hWe_sm_bd s hs).1) (fun s hs => (hWe_sm_bd s hs).2) C_Kd_raw hKd_core
  obtain ⟨hCut_sm, hCut_bd, hCut_cont, _⟩ := hCut lv.T Rb_op (exp (-c₁ * lv.L)) h.V1 hRb_ge1 (exp_pos _).le hCut_V1
  let V_bg : ℝ → ℝ × ℝ → ℝ × ℝ := fun s q =>
    o.Ve s q + cutField ϱ Rb_op (h.V1 s) q + lv.nu h.F s • Kd ϱ d_op (o.We P s) q
  let M_Vbg : ℝ := lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) + C_cut * exp (-c₁ * lv.L) + M_nu * (C_Kd * (1 + log d_op) * C_We)
  have hlogd_nn : 0 ≤ 1 + log d_op := add_nonneg zero_le_one (Real.log_nonneg (one_le_two.trans hd_ge2))
  have hMVbg_nn : 0 ≤ M_Vbg := by
    have hD_pos : 0 < lv.D ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos (exp_pos _) _
    have hQA_nn : 0 ≤ lv.Q ^ A := (Real.rpow_pos_of_pos hQpos _).le
    dsimp [M_Vbg]; positivity
  have hVe_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => o.Ve a.1 a.2) (Icc 0 t0 ×ˢ univ) :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) (ℝ × ℝ) Fin.elim0).continuous.comp_continuousOn
      (hGood.Ve_cont 0 (Nat.zero_le _))).congr fun a _ => by simp [iteratedFDeriv_zero_apply]
  have hCut_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => cutField ϱ Rb_op (h.V1 a.1) a.2) (Icc 0 t0 ×ˢ univ) :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) (ℝ × ℝ) Fin.elim0).continuous.comp_continuousOn
      ((hCut_cont 0 (Nat.zero_le _)).mono (Set.prod_mono hsub Subset.rfl))).congr fun a _ => by
        simp [iteratedFDeriv_zero_apply]
  have hVbg_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => V_bg a.1 a.2) (Icc 0 t0 ×ˢ univ) :=
    (hVe_c0.add hCut_c0).add hKd_We.continuousOn
  have hVbg_sm : ∀ s ∈ Icc 0 t0, ContDiff ℝ (m + 1 : ℕ) (V_bg s) := fun s hs =>
    (((hGood.Ve_smooth s hs).1.of_le (by simp)).add ((hCut_sm s (hsub hs)).of_le (by simp))).add (hKd_We.smooth s hs)
  have hVbg_bd : ∀ s ∈ Icc 0 t0, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (V_bg s) z‖ ≤ M_Vbg := fun s hs r hr z => by
    have h1 : ContDiffAt ℝ r (o.Ve s) z := ((hGood.Ve_smooth s hs).1.contDiffAt).of_le (by simp)
    have h2 : ContDiffAt ℝ r (cutField ϱ Rb_op (h.V1 s)) z := ((hCut_sm s (hsub hs)).contDiffAt).of_le (by simp)
    have h3 : ContDiffAt ℝ r (fun q => lv.nu h.F s • Kd ϱ d_op (o.We P s) q) z :=
      ((hKd_We.smooth s hs).contDiffAt).of_le (by exact_mod_cast hr)
    change ‖iteratedFDeriv ℝ r ((fun x => o.Ve s x + cutField ϱ Rb_op (h.V1 s) x) + (fun q => lv.nu h.F s • Kd ϱ d_op (o.We P s) q)) z‖ ≤ M_Vbg
    have hadd1 := iteratedFDeriv_add_apply (h1.add h2) h3
    have hadd2 := iteratedFDeriv_add_apply h1 h2
    rw [hadd1]
    change ‖iteratedFDeriv ℝ r (o.Ve s + cutField ϱ Rb_op (h.V1 s)) z + _‖ ≤ M_Vbg
    rw [hadd2]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((hGood.Ve_bd s hs).2 r (by omega) z) (hCut_bd s (hsub hs) r hr z))) (hKd_We.bound s hs r hr z))
  -- `F_src` bounds via `Fsrc_Cm_Hk_bounds`!
  let F_src : ℝ → ℝ × ℝ → ℝ := fun s z => -(fderiv ℝ (o.We P s) z (cutField ϱ Rb_op (h.V1 s) z))
  let M_Fsrc : ℝ := C_F * Rb_op * exp (-c₁ * lv.L)
  have hMFsrc_nn : 0 ≤ M_Fsrc := mul_nonneg (mul_nonneg hCF_pos.le (zero_le_one.trans hRb_ge1)) (exp_pos _).le
  have hF_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => F_src a.1 a.2) (Icc 0 t0 ×ˢ univ) :=
    (hWe_fd_c.clm_apply hCut_c0).neg
  have hF_all : ∀ s ∈ Icc 0 t0, ContDiff ℝ m (F_src s) ∧
      (∀ r ≤ m, ∀ z, ‖iteratedFDeriv ℝ r (F_src s) z‖ ≤ M_Fsrc) ∧ HkPlaneLe m (F_src s) M_Fsrc := fun s hs => by
    obtain ⟨hsm, hbd, hHk⟩ := Fsrc_Cm_Hk_bounds hRb_ge1 hCWe_pos.le (mul_nonneg hCcut_pos.le (exp_pos _).le)
      ((hWe_sm_bd s hs).1.of_le (by exact_mod_cast (by omega : m + 2 ≤ m + 3)))
      (fun r hr z => (hWe_sm_bd s hs).2 r (by omega) z)
      (hCut_sm s (hsub hs)) (fun r hr z => hCut_bd s (hsub hs) r (by omega) z)
      (fun p hp => by dsimp [cutField]; simp [hp])
    have hMeq : 2 * Rb_op * ((2 : ℝ) ^ (m + 1) * C_We * (C_cut * exp (-c₁ * lv.L))) = M_Fsrc := by
      dsimp [M_Fsrc, C_F]; ring
    have hB_le : (2 : ℝ) ^ (m + 1) * C_We * (C_cut * exp (-c₁ * lv.L)) ≤ M_Fsrc := by
      rw [← hMeq]
      have h2r : (1 : ℝ) ≤ 2 * Rb_op := hRb_ge1.trans (le_mul_of_one_le_left (zero_le_one.trans hRb_ge1) one_le_two)
      have hnn : 0 ≤ (2 : ℝ) ^ (m + 1) * C_We * (C_cut * exp (-c₁ * lv.L)) := by positivity
      exact le_mul_of_one_le_left hnn h2r
    rw [hMeq] at hHk
    exact ⟨hsm, fun r hr z => (hbd r hr z).trans hB_le, hHk⟩
  -- Step 3: Verify Riccati bootstrap condition and invoke `backscalar_abstract_solve`!
  let M_bS : ℝ := 2 * K.C * lv.Hp
  have hbS_bd : ∀ s ∈ Icc 0 t0, |Frame.bStar h.M h.F s| ≤ M_bS := fun s hs =>
    abs_frame_bStar_le hadm.old (hsub hs)
  have hMbS_nn : 0 ≤ M_bS := le_trans (abs_nonneg _) (hbS_bd 0 ⟨le_rfl, ht0_pos.le⟩)
  let R : ℝ := exp (-α₀ * lv.L / 4)
  let W_inv : ℝ := (lv.Q ^ (610 : ℝ) * lv.L ^ 4 * exp (2 * |K.C| * lv.l)) ^ m
  let a_m : ℝ := C_a * (M_bS * ((lv.Q ^ (610 : ℝ))⁻¹ * lv.L ^ 2) + lv.Q ^ (610 : ℝ) * (M_Vbg + M_nu * C_We))
  let β_m : ℝ := C_β * M_nu * (lv.L * exp (|K.C| * lv.l)) * W_inv ^ 2
  let ε_m : ℝ := C_ε * lv.L * M_Fsrc
  let δT : ℝ := ((m : ℝ) + 1) * lv.L * exp (-α₀ * lv.L / 2 + Ck * lv.l)
  have hta_le : t0 * a_m ≤ 1 / 4 := by
    have hQ610_nn : 0 ≤ lv.Q ^ (610 : ℝ) := (Real.rpow_pos_of_pos hQpos _).le
    have h1_le_log : 1 ≤ 1 + log d_op := le_add_of_nonneg_right (Real.log_nonneg (one_le_two.trans hd_ge2))
    have hV_le : M_Vbg + M_nu * C_We ≤ C_scale * (M_nu * (1 + log d_op) + lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) + CV * exp (-c₁ * lv.L)) := by
      have hc1 : C_Kd * C_We + C_We ≤ C_scale := (le_max_left _ _).trans (le_max_right _ _)
      have hc2 : 1 ≤ C_scale := le_max_left _ _
      have hc3 : C_cut ≤ C_scale * CV := by
        have h := ((le_max_right _ _).trans (le_max_right _ _) : C_cut / CV ≤ C_scale)
        exact (div_le_iff₀ hCV).mp h
      have hterm1 : M_nu * (C_Kd * (1 + log d_op) * C_We) + M_nu * C_We ≤ C_scale * (M_nu * (1 + log d_op)) := by
        have h1' : M_nu * C_We ≤ M_nu * (1 + log d_op) * C_We :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hMnu_nn h1_le_log) hCWe_pos.le
        calc M_nu * (C_Kd * (1 + log d_op) * C_We) + M_nu * C_We
            ≤ M_nu * (C_Kd * (1 + log d_op) * C_We) + M_nu * (1 + log d_op) * C_We := add_le_add le_rfl h1'
          _ = (C_Kd * C_We + C_We) * (M_nu * (1 + log d_op)) := by ring
          _ ≤ C_scale * (M_nu * (1 + log d_op)) := mul_le_mul_of_nonneg_right hc1 (mul_nonneg hMnu_nn hlogd_nn)
      have hterm2 : lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) ≤ C_scale * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) := by
        have hnn : 0 ≤ lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) :=
          div_nonneg (Real.rpow_pos_of_pos hQpos _).le (Real.rpow_pos_of_pos (exp_pos _) _).le
        exact le_mul_of_one_le_left hnn hc2
      have hterm3 : C_cut * exp (-c₁ * lv.L) ≤ C_scale * (CV * exp (-c₁ * lv.L)) := by
        calc C_cut * exp (-c₁ * lv.L) ≤ (C_scale * CV) * exp (-c₁ * lv.L) :=
              mul_le_mul_of_nonneg_right hc3 (exp_pos _).le
          _ = C_scale * (CV * exp (-c₁ * lv.L)) := by ring
      calc M_Vbg + M_nu * C_We
          = (M_nu * (C_Kd * (1 + log d_op) * C_We) + M_nu * C_We) + lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) + C_cut * exp (-c₁ * lv.L) := by
            dsimp only [M_Vbg]; ring
        _ ≤ C_scale * (M_nu * (1 + log d_op)) + C_scale * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) + C_scale * (CV * exp (-c₁ * lv.L)) :=
            add_le_add (add_le_add hterm1 hterm2) hterm3
        _ = C_scale * (M_nu * (1 + log d_op) + lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) + CV * exp (-c₁ * lv.L)) := by ring
    have ha_le : a_m ≤ (C_a * C_scale) * (M_bS * ((lv.Q ^ (610 : ℝ))⁻¹ * lv.L ^ 2) +
        lv.Q ^ (610 : ℝ) * (M_nu * (1 + log d_op) + lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) + CV * exp (-c₁ * lv.L))) := by
      have hb_le : M_bS * ((lv.Q ^ (610 : ℝ))⁻¹ * lv.L ^ 2) ≤ C_scale * (M_bS * ((lv.Q ^ (610 : ℝ))⁻¹ * lv.L ^ 2)) :=
        le_mul_of_one_le_left (mul_nonneg hMbS_nn (mul_nonneg (inv_nonneg.mpr hQ610_nn) (sq_nonneg _))) (le_max_left _ _)
      have hq_le := mul_le_mul_of_nonneg_left hV_le hQ610_nn
      dsimp only [a_m]
      calc C_a * (M_bS * ((lv.Q ^ (610 : ℝ))⁻¹ * lv.L ^ 2) + lv.Q ^ (610 : ℝ) * (M_Vbg + M_nu * C_We))
          ≤ C_a * (C_scale * (M_bS * ((lv.Q ^ (610 : ℝ))⁻¹ * lv.L ^ 2)) +
              lv.Q ^ (610 : ℝ) * (C_scale * (M_nu * (1 + log d_op) + lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) + CV * exp (-c₁ * lv.L)))) :=
            mul_le_mul_of_nonneg_left (add_le_add hb_le hq_le) hCa.le
        _ = (C_a * C_scale) * (M_bS * ((lv.Q ^ (610 : ℝ))⁻¹ * lv.L ^ 2) +
              lv.Q ^ (610 : ℝ) * (M_nu * (1 + log d_op) + lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) + CV * exp (-c₁ * lv.L))) := by ring
    have ha_nn : 0 ≤ a_m := by
      dsimp only [a_m]
      exact mul_nonneg hCa.le (add_nonneg (mul_nonneg hMbS_nn (mul_nonneg (inv_nonneg.mpr hQ610_nn) (sq_nonneg _)))
        (mul_nonneg hQ610_nn (add_nonneg hMVbg_nn (mul_nonneg hMnu_nn hCWe_pos.le))))
    calc t0 * a_m ≤ lv.T * a_m := mul_le_mul_of_nonneg_right ht0_le ha_nn
      _ ≤ lv.T * ((C_a * C_scale) * (M_bS * ((lv.Q ^ (610 : ℝ))⁻¹ * lv.L ^ 2) +
            lv.Q ^ (610 : ℝ) * (M_nu * (1 + log d_op) + lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) + CV * exp (-c₁ * lv.L)))) :=
          mul_le_mul_of_nonneg_left ha_le (ht0_pos.le.trans ht0_le)
      _ ≤ 1 / 4 := hRate_bd
  have hδT_le : δT ≤ exp (-α₀ * lv.L / 2 + Cm * lv.l) := by
    calc δT ≤ exp lv.l * exp (-α₀ * lv.L / 2 + Ck * lv.l) := mul_le_mul_of_nonneg_right hm1_L (exp_pos _).le
      _ = exp (-α₀ * lv.L / 2 + (Ck + 1) * lv.l) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ exp (-α₀ * lv.L / 2 + Cm * lv.l) :=
          Real.exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) hl_nn))
  have hεm_le : ε_m ≤ exp (-c₁ * lv.L + Cm * lv.l) := by
    calc ε_m = (C_ε * lv.L * (C_F * Rb_op)) * exp (-c₁ * lv.L) := by dsimp [ε_m, M_Fsrc]; ring
      _ ≤ exp (Cm * lv.l) * exp (-c₁ * lv.L) := mul_le_mul_of_nonneg_right hε_le (exp_pos _).le
      _ = exp (-c₁ * lv.L + Cm * lv.l) := by rw [← Real.exp_add]; congr 1; ring
  have hboot : (δT + t0 * (β_m * R ^ 2 + ε_m)) * exp (t0 * a_m) < R := by
    have hβ_nn : 0 ≤ β_m := by
      have hW_nn : 0 ≤ W_inv := by
        have hQ610_nn : 0 ≤ lv.Q ^ (610 : ℝ) := (Real.rpow_pos_of_pos hQpos _).le
        dsimp [W_inv]; exact pow_nonneg (mul_nonneg (mul_nonneg hQ610_nn (pow_nonneg (zero_le_one.trans hL_ge1) 4)) (exp_pos _).le) m
      dsimp [β_m]
      exact mul_nonneg (mul_nonneg (mul_nonneg hCβ.le hMnu_nn) (mul_nonneg (zero_le_one.trans hL_ge1) (exp_pos _).le)) (sq_nonneg _)
    have hε_nn : 0 ≤ ε_m := mul_nonneg (mul_nonneg hCε.le (zero_le_one.trans hL_ge1)) hMFsrc_nn
    have hinner : δT + t0 * (β_m * R ^ 2 + ε_m) ≤
        exp (-α₀ * lv.L / 2 + Cm * lv.l) + lv.T * (Cr' * exp (Cm * lv.l) * R ^ 2 + exp (-c₁ * lv.L + Cm * lv.l)) := by
      refine add_le_add hδT_le ?_
      exact mul_le_mul ht0_le (add_le_add (mul_le_mul_of_nonneg_right hβ_le (sq_nonneg _)) hεm_le)
        (add_nonneg (mul_nonneg hβ_nn (sq_nonneg _)) hε_nn) (ht0_pos.le.trans ht0_le)
    have hboot_rhs_nn : 0 ≤ exp (-α₀ * lv.L / 2 + Cm * lv.l) +
        lv.T * (Cr' * exp (Cm * lv.l) * R ^ 2 + exp (-c₁ * lv.L + Cm * lv.l)) :=
      add_nonneg (exp_pos _).le (mul_nonneg (ht0_pos.le.trans ht0_le)
        (add_nonneg (mul_nonneg (mul_nonneg hCr'_pos.le (exp_pos _).le) (sq_nonneg _)) (exp_pos _).le))
    calc (δT + t0 * (β_m * R ^ 2 + ε_m)) * exp (t0 * a_m)
        ≤ (exp (-α₀ * lv.L / 2 + Cm * lv.l) + lv.T * (Cr' * exp (Cm * lv.l) * R ^ 2 + exp (-c₁ * lv.L + Cm * lv.l))) *
            exp (1 / 4 : ℝ) :=
          mul_le_mul hinner (Real.exp_le_exp.mpr hta_le) (exp_pos _).le hboot_rhs_nn
      _ < R := hBoot_lt
  obtain ⟨u, hu_t0, hu_cd1, hu_Hk, hu_pde⟩ := hSolve hadm.old hQ_ge1 hL_ge1 hl_nn hL2_Q610
    (d := d_op) (M_bS := M_bS) (M_Vbg := M_Vbg) (M_nu := M_nu) (M_We := C_We) (M_Fsrc := M_Fsrc)
    (M_uT := exp (-α₀ * lv.L / 2 + Ck * lv.l)) (R := R)
    ht0_pos ht0_le hd_ge2 hMbS_nn hMVbg_nn hMnu_nn hCWe_pos.le hMFsrc_nn (exp_pos _).le (exp_pos _) hbS_bd
    hnu_c hnu_abs hVbg_c hVbg_sm hVbg_bd hWe_c1.continuousOn hWe_fd_c
    (fun s hs => (hWe_sm_bd s hs).1.of_le (by exact_mod_cast (by omega : m + 1 ≤ m + 3)))
    (fun s hs r hr z => (hWe_sm_bd s hs).2 r (by omega) z)
    hF_c (fun s hs => (hF_all s hs).1) (fun s hs => (hF_all s hs).2.1) (fun s hs => (hF_all s hs).2.2)
    ⟨huT_H.1.of_le (by exact_mod_cast (by omega : m + 2 ≤ m + 3)), fun i hi => huT_H.2 i (by omega)⟩
    hboot
  -- Step 4: Convert `HkPlaneLe (m - 3)` bound to `HkPlaneLe k (u t) (exp (-(α₀ / 8) * lv.L))` and rewrite PDE!
  have hM_nn : 0 ≤ (2 : ℝ) ^ m * ((m : ℝ) + 1) * (lv.L * exp (|K.C| * lv.l)) * W_inv * R := by
    have hQ610_nn : 0 ≤ lv.Q ^ (610 : ℝ) := (Real.rpow_pos_of_pos hQpos _).le
    have hW_nn : 0 ≤ W_inv := pow_nonneg (mul_nonneg (mul_nonneg hQ610_nn (pow_nonneg (zero_le_one.trans hL_ge1) 4)) (exp_pos _).le) m
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (zero_le_one.trans hL_ge1) (exp_pos _).le)) hW_nn) (exp_pos _).le
  have hbd_le : (2 : ℝ) ^ m * ((m : ℝ) + 1) * (lv.L * exp (|K.C| * lv.l)) * W_inv * R ≤ exp (-(α₀ / 8) * lv.L) :=
    (mul_le_mul_of_nonneg_right hW_conv_le (exp_pos _).le).trans hBoot_final
  have hu_Hk_k : ∀ t ∈ Icc 0 t0, HkPlaneLe k (u t) (exp (-(α₀ / 8) * lv.L)) := fun t ht => by
    have h1 := hu_Hk t ht
    exact ⟨h1.1.of_le (by exact_mod_cast hkm), fun i hi =>
      ⟨(h1.2 i (hi.trans hkm)).1, (h1.2 i (hi.trans hkm)).2.trans (pow_le_pow_left₀ hM_nn hbd_le 2)⟩⟩
  have hu_C1_bd : ∀ t ∈ Icc 0 t0, ∀ z, |u t z| ≤ C_sob * exp (-(α₀ / 8) * lv.L) ∧
      ‖fderiv ℝ (u t) z‖ ≤ C_sob * exp (-(α₀ / 8) * lv.L) := fun t ht z => by
    have h1 := hu_Hk t ht
    have hH3 : HkPlaneLe 3 (u t) (exp (-(α₀ / 8) * lv.L)) :=
      ⟨h1.1.of_le (by exact_mod_cast (by omega : 3 ≤ m - 3)), fun i hi =>
        ⟨(h1.2 i (by omega)).1, (h1.2 i (by omega)).2.trans (pow_le_pow_left₀ hM_nn hbd_le 2)⟩⟩
    have hsob := hSob 1 (exp (-(α₀ / 8) * lv.L)) (u t) (exp_pos _).le hH3.1 (fun i hi => hH3.2 i hi)
    exact ⟨by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hsob 0 (Nat.zero_le 1) z,
      by simpa [norm_iteratedFDeriv_one] using hsob 1 le_rfl z⟩
  have hu_pde' : ∀ s ∈ Icc 0 t0, ∀ z : ℝ × ℝ,
      let V_nl := fun q => lv.nu h.F s • Kd ϱ d_op (u s) q
      HasDerivWithinAt (fun σ => u σ z)
        (-fderiv ℝ (u s) z (affFieldCLM h.M h.F s z +
            (o.Ve s z + cutField ϱ lv.Rb (h.V1 s) z + lv.nu h.F s • Kd ϱ d_op (o.We P s) z) + V_nl z)
         - fderiv ℝ (o.We P s) z (V_nl z)
         + -(fderiv ℝ (o.We P s) z) (cutField ϱ lv.Rb (h.V1 s) z)) (Icc 0 t0) s := by
    intro s hs z
    have h1 := hu_pde s hs z
    dsimp only [V_bg, F_src] at h1
    rwa [hRb_op] at h1
  have hpde_final := backscalar_pde_equiv ϱ hd_op.symm (lt_of_lt_of_le two_pos hd_ge2) hCWe_pos.le (mul_nonneg hCsob_pos.le (exp_pos _).le)
    hWe_c1 (fun t ht => (hWe_sm_bd t ht).1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 3)))
    (fun t ht z => ⟨by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hWe_sm_bd t ht).2 0 (Nat.zero_le _) z,
      by simpa [norm_iteratedFDeriv_one] using (hWe_sm_bd t ht).2 1 (by omega) z⟩)
    (fun t ht => (hu_Hk t ht).1.of_le (by exact_mod_cast (by omega : 1 ≤ m - 3)))
    hu_C1_bd hu_pde'
  exact ⟨u, hu_t0, hu_cd1, hu_Hk_k, hpde_final⟩

end SQG.BackScalar
