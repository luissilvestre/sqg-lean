/-
`sqg.tex`, Section 11.4 (lines 2193–2213): Pure-wave algebraic helpers, the `N = 1, 𝒜₊ = ∅`
terminal family wrapper, and Step 1 (the early nonlinear iteration on `𝓘 = [s₀, s_e]` with
`N = 1, 𝒜₊ = {1}`).

Strictly upstream of `Sqg/Strip/Nonlinear.lean`. Zero local `sorry`s, zero `maxHeartbeats`
overrides.
-/
import Sqg.Strip.NonlinClose.IterJoined

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace Classical

noncomputable section

namespace SQG.NonlinClose

open SQG SQG.Cyl SQG.Nonlinear SQG.PassageAux

/-! ### Section 1: Pure-Wave Algebraic & Spectral Building Blocks -/

/-- When `N = 1`, `Ap = ∅` satisfies `ApStrict S lv lamf 1 ∅` for all `lv.L ≥ 1` and tuned `lamf`. -/
lemma apStrict_one_empty {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (hL : 1 ≤ lv.L) (hT : Tuned S lv.L lamf q Pv) :
    ApStrict S lv lamf 1 ∅ := by
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hlamf_pos : 0 < lamf := by linarith [hT.near]
  have hLpos : 0 < lv.L := by linarith
  have hh_pos : 0 < lv.h lamf := div_pos hlamf_pos (pow_pos hLpos 12)
  intro n
  simp only [Finset.notMem_empty, false_iff, not_and, not_lt]
  intro hn1
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · have harg : lamf * (1 : ℕ) / (1 : ℕ) = lamf := by simp
    rw [harg]
    have hz : S.zOf lamf 0 = (lv.L ^ 12)⁻¹ := zOf_eq hS lamf 0 hlamf_pos le_rfl hT.crit
    have hsig : S.sigma lamf 0 = lv.h lamf := by
      rw [Shear.sigma, hz, Level.h, div_eq_mul_inv]
    exact hsig.le
  · have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hκ_eq : lamf * (n : ℕ) / (1 : ℕ) = lamf * (n : ℝ) := by simp
    rw [hκ_eq]
    set κ : ℝ := lamf * (n : ℝ)
    have hκ_ge : S.lamC ≤ κ := by
      have : 2 * lamf ≤ κ := by dsimp [κ]; nlinarith [hlamf_pos]
      linarith [hT.near]
    have hκ_pos : 0 < κ := lt_of_lt_of_le hlc hκ_ge
    have hDelta_nonneg : ¬ S.Delta κ 0 < 0 := by
      rcases eq_or_lt_of_le hκ_ge with hEq | hLt
      · rw [← hEq]
        change ¬ S.Delta (S.kappaC 0) 0 < 0
        rw [(blocks_crossing hS 0 le_rfl).2.1]
        exact lt_irrefl 0
      · exact not_lt.2 ((blocks_crossing hS 0 le_rfl).2.2.2.2.2 κ hLt).le
    have hnot_crit : ¬ ∃ z q' Pv', S.IsCritical κ 0 z q' Pv' := by
      rwa [critical_iff hS κ 0 hκ_pos le_rfl]
    have hz0 : S.zOf κ 0 = 0 := by
      unfold Shear.zOf
      exact dite_eq_right (fun h => absurd h hnot_crit)
    rw [Shear.sigma, hz0, mul_zero]
    exact hh_pos.le

/-- Exact lift normalization `liftZ S lamf 1 {1} α₁ 0 = re * Z1` and uniform-in-`L` `L²` bound
`HmLe 1 S.P 0 (ranP S lamf 1 {1} α₁ 0) (C_ran * re)` (`sqg.tex` §11.4, line 2202). -/
lemma pure_wave_liftZ_and_ranP {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ C_ran : ℝ, 0 < C_ran ∧
      ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (re : ℝ),
        1 ≤ lv.L → Tuned S lv.L lamf q Pv → 0 ≤ re →
        let μ : ℝ := (lv.L ^ 12)⁻¹
        let α₁ : ℕ → ℝ := fun n => if n = 1 then -(μ * re) else 0
        let β₁ : ℕ → ℝ := fun _ => 0
        (∀ p : ℝ × ℝ, liftZ S lamf 1 {1} α₁ β₁ p = re * Z1 S lamf μ q Pv p) ∧
        HmLe 1 S.P 0 (ranP S lamf 1 {1} α₁ β₁) (C_ran * re) := by
  have hP := hS.strip
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hab : S.P.lo ≤ S.P.hi := hP.lo_lt_hi.le
  have hnormSq_nn : 0 ≤ S.P.normSqφ := by
    unfold Profile.normSqφ
    have h1 : 0 ≤ ∫ y in S.P.lo..S.P.hi, S.P.φ y ^ 2 :=
      intervalIntegral.integral_nonneg hab fun y _ => sq_nonneg _
    linarith
  let M_m : ℝ := S.P.normSqφ / π * max (log (2 / S.lamC)) 0
  obtain ⟨c', C', hc'_pos, hnc⟩ := SQG.nearcrit hS M_m
  let C_p : ℝ := max C' 1
  have hCp_pos : 0 < C_p := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C_ran : ℝ := √(π * (C_p ^ 3 + C_p)) + 1
  have hCran_pos : 0 < C_ran := by positivity
  refine ⟨C_ran, hCran_pos, fun lv lamf q Pv re hL1 hT hre_nn => ?_⟩
  dsimp only
  set μ : ℝ := (lv.L ^ 12)⁻¹
  let α₁ : ℕ → ℝ := fun n => if n = 1 then -(μ * re) else 0
  let β₁ : ℕ → ℝ := fun _ => 0
  have hLpos : 0 < lv.L := by linarith
  have hlamf_pos : 0 < lamf := by linarith [hT.near]
  have hμ_pos : 0 < μ := by positivity
  have hμ_le1 : μ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  have hz : S.zOf lamf 0 = μ := zOf_eq hS lamf 0 hlamf_pos le_rfl hT.crit
  have hcritOf : S.IsCritical lamf 0 (S.zOf lamf 0) (S.qOf lamf 0) (S.pOf lamf 0) :=
    S.isCritical_choice lamf 0 ⟨μ, q, Pv, hT.crit⟩
  obtain ⟨_, hq_ae, hP_ae⟩ := critical_unique hS lamf 0 hlamf_pos le_rfl hcritOf hT.crit
  have hae_uIoc : ∀ {f g : ℝ → ℝ}, (∀ᵐ y ∂(volume.restrict S.P.Eplus), f y = g y) →
      ∀ᵐ y ∂volume, y ∈ uIoc S.P.lo S.P.hi → f y = g y := fun hfg => by
    have hsub : uIoc S.P.lo S.P.hi ⊆ S.P.Eplus := by
      rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
    exact (ae_restrict_iff' measurableSet_uIoc).mp (ae_restrict_of_ae_restrict_of_subset hsub hfg)
  have hGev_eq : ∀ y : ℝ, S.Gev lamf (fun t => S.P.φ t * S.qOf lamf 0 t) y =
      S.Gev lamf (fun t => S.P.φ t * q t) y := fun y => by
    unfold Shear.Gev
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_uIoc hq_ae] with t ht hmem
    rw [ht hmem]
  have hGod_eq : ∀ y : ℝ, S.God lamf (fun t => S.P.φ t * S.pOf lamf 0 t) y =
      S.God lamf (fun t => S.P.φ t * Pv t) y := fun y => by
    unfold Shear.God
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_uIoc hP_ae] with t ht hmem
    rw [ht hmem]
  have hFre_eq : ∀ y : ℝ, waveFre S lamf (S.zOf lamf 0) (S.qOf lamf 0) (S.pOf lamf 0) y =
      waveFre S lamf μ q Pv y := fun y => by
    unfold waveFre; rw [hz, hGev_eq, hGod_eq]
  have hFim_eq : ∀ y : ℝ, waveFim S lamf (S.zOf lamf 0) (S.qOf lamf 0) (S.pOf lamf 0) y =
      waveFim S lamf μ q Pv y := fun y => by
    unfold waveFim; rw [hz, hGev_eq, hGod_eq]
  constructor
  · intro p
    unfold liftZ Z1
    simp only [Finset.sum_singleton, Nat.cast_one, mul_one, div_one, ↓reduceIte,
      zero_mul, sub_zero, zero_add]
    rw [hFre_eq, hFim_eq, hz]
    field_simp [hμ_pos.ne']
    ring
  · -- Uniform `L²` bound on `ranP` via `HmLe_ranP_of_ranPNorm` + `SQG.nearcrit`
    have hAp : ApOK S lv lamf 1 {1} := ApOK_singleton_one hS lv lamf q Pv hlamf_pos hT
    let a : ↥({1} : Finset ℕ) → ℝ × ℝ := fun _ => (-(μ * re), 0)
    have hα_eq : extCoeff ({1} : Finset ℕ) (fun n => (a n).1) = α₁ := by
      ext n; by_cases hn : n = 1 <;> simp [extCoeff, a, α₁, hn]
    have hβ_eq : extCoeff ({1} : Finset ℕ) (fun n => (a n).2) = β₁ := by
      ext n; by_cases hn : n = 1 <;> simp [extCoeff, a, β₁, hn]
    have hhm_rn := HmLe_ranP_of_ranPNorm hS hLpos hT le_rfl hAp a
    rw [hα_eq, hβ_eq] at hhm_rn
    have hmstar_le : S.mstar lamf 0 ≤ M_m := by
      unfold Shear.mstar
      rw [add_zero, mul_one]
      have hlog_le : log (1 / lamf) ≤ log (2 / S.lamC) := by
        refine log_le_log (by positivity) ?_
        rw [div_le_div_iff₀ hlamf_pos hlc]; linarith [hT.near]
      exact mul_le_mul_of_nonneg_left (max_le_max_right 0 hlog_le) (div_nonneg hnormSq_nn pi_pos.le)
    obtain ⟨⟨_, hz_hi⟩, ⟨_, hqq_hi⟩, ⟨_, hPP_hi⟩⟩ :=
      hnc lamf 0 μ q Pv hlamf_pos le_rfl hT.crit hmstar_le
    simp only [add_zero, mul_one, one_mul, div_one] at hz_hi hqq_hi hPP_hi
    have hΔ_pos : 0 < |S.Delta lamf 0| := by
      by_contra hle
      push Not at hle
      have h0 : |S.Delta lamf 0| = 0 := le_antisymm hle (abs_nonneg _)
      rw [h0, Real.sqrt_zero, mul_zero] at hz_hi
      linarith
    have hC'_le : C' ≤ C_p := le_max_left _ _
    have hμ_sq_le : μ ^ 2 ≤ C_p ^ 2 * |S.Delta lamf 0| := by
      have h1 : μ ≤ C_p * √|S.Delta lamf 0| :=
        hz_hi.trans (mul_le_mul_of_nonneg_right hC'_le (Real.sqrt_nonneg _))
      have h2 := pow_le_pow_left₀ hμ_pos.le h1 2
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)] at h2
      exact h2
    have hμ2_qq : μ ^ 2 * S.ip q q ≤ C_p ^ 3 := by
      have h1 : S.ip q q ≤ C_p / |S.Delta lamf 0| :=
        hqq_hi.trans (div_le_div_of_nonneg_right hC'_le (abs_nonneg _))
      calc μ ^ 2 * S.ip q q
          ≤ (C_p ^ 2 * |S.Delta lamf 0|) * (C_p / |S.Delta lamf 0|) :=
            mul_le_mul hμ_sq_le h1 (by
              unfold Shear.ip
              have := intervalIntegral.integral_nonneg (μ := volume) hab fun y _ => mul_self_nonneg (q y)
              linarith) (by positivity)
        _ = C_p ^ 3 := by field_simp [hΔ_pos.ne']
    have hμ2_PP : μ ^ 2 * S.ip Pv Pv ≤ C_p := by
      have hPP_nn : 0 ≤ S.ip Pv Pv := by
        unfold Shear.ip
        have := intervalIntegral.integral_nonneg (μ := volume) hab fun y _ => mul_self_nonneg (Pv y)
        linarith
      have hμ2_le1 : μ ^ 2 ≤ 1 := by nlinarith
      calc μ ^ 2 * S.ip Pv Pv ≤ 1 * C_p := mul_le_mul hμ2_le1 (hPP_hi.trans hC'_le) hPP_nn zero_le_one
        _ = C_p := one_mul _
    have hip_eq : ∀ {f g : ℝ → ℝ}, (∀ᵐ y ∂(volume.restrict S.P.Eplus), f y = g y) →
        S.ip f f = S.ip g g := fun hfg => by
      unfold Shear.ip; congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_uIoc hfg] with t ht hmem
      rw [ht hmem]
    have hrn_le : ranPNorm S lamf 1 {1} a ≤ C_ran * re := by
      have hsum : ∑ n : ↥({1} : Finset ℕ), modeWeight S lamf 1 n.1 * ((a n).1 ^ 2 + (a n).2 ^ 2) =
          re ^ 2 * (π * (μ ^ 2 * S.ip q q + μ ^ 2 * S.ip Pv Pv)) := by
        rw [Finset.univ_unique]
        have hdef : (default : ↥({1} : Finset ℕ)).1 = 1 := rfl
        simp only [Finset.sum_singleton, hdef, a, modeWeight, Nat.cast_one, mul_one, div_one,
          hip_eq hq_ae, hip_eq hP_ae]
        ring
      unfold ranPNorm
      rw [hsum, Real.sqrt_mul (sq_nonneg re), Real.sqrt_sq hre_nn]
      have hsqrt_le : √(π * (μ ^ 2 * S.ip q q + μ ^ 2 * S.ip Pv Pv)) ≤ √(π * (C_p ^ 3 + C_p)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add hμ2_qq hμ2_PP) pi_pos.le)
      have hle2 : √(π * (C_p ^ 3 + C_p)) ≤ C_ran := by dsimp only [C_ran]; linarith
      calc re * √(π * (μ ^ 2 * S.ip q q + μ ^ 2 * S.ip Pv Pv))
          ≤ re * C_ran := mul_le_mul_of_nonneg_left (hsqrt_le.trans hle2) hre_nn
        _ = C_ran * re := mul_comm _ _
    exact hmLe_mono_C' hP (ranPNorm_nonneg S lamf 1 {1} a) hrn_le hhm_rn

/-- At the flat zero graph `Z = 0` with `Φ = 0`, `graphF ϱ none P lam Bhat 0 0 = 0` identically. -/
lemma graphF_zero_eq_zero (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (lam Bhat : ℝ)
    (q : ℝ × ℝ) :
    graphF ϱ none P lam Bhat (fun _ => 0) (fun _ => 0) q = 0 := by
  have hth : physScalar P lam (fun _ => 0) = fun v => P.b v.2 := by
    ext v; exact graphScalar_flat P hP (lam * v.1, v.2)
  have hvel : graphVel ϱ none P lam (fun _ => 0) q = (stripU P q.2, 0) := by
    change limUnder atTop (fun d => Kd ϱ d (physScalar P lam (fun _ => 0)) (q.1 / lam, q.2 + 0)) = _
    rw [hth, add_zero]
    exact (fullVel_flat ϱ P hP _).limUnder_eq
  change (graphVel ϱ none P lam (fun _ => 0) q).2 + (0 : ℝ × ℝ).2 -
      lam * ((graphVel ϱ none P lam (fun _ => 0) q).1 + Bhat * (q.2 + 0) + (0 : ℝ × ℝ).1) *
        deriv (fun _ : ℝ => (0 : ℝ)) q.1 = 0
  rw [hvel, deriv_const]
  simp

/-- For any exponent `P`, `exp(-(lv.l^{1/10}) / 2) ≤ lv.Q ^ (-P)` for sufficiently large `lv.L`. -/
lemma exp_neg_l_le_Q_neg (P : ℝ) :
    ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ lv : Level, L₀ ≤ lv.L → LevelOK lv →
      exp (-(lv.l ^ (1 / 10 : ℝ)) / 2) ≤ lv.Q ^ (-P) := by
  set M : ℝ := max P 0
  set K : ℝ := 4 * (M + 1) / (1 / 50 : ℝ) ^ 2
  set L₀ : ℝ := max 3 (max (exp 1) (K ^ (25 : ℝ)))
  refine ⟨L₀, le_max_left _ _, fun lv hL hlv => ?_⟩
  have hL3 : 3 ≤ lv.L := (le_max_left _ _).trans hL
  have hLe : exp 1 ≤ lv.L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hLK : K ^ (25 : ℝ) ≤ lv.L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hLpos : 0 < lv.L := by linarith
  have hQpos : 0 < lv.Q := by rw [hlv.Q_eq]; positivity
  have hlog_nn : 0 ≤ log lv.L := log_nonneg (by linarith)
  have hlog_le : log lv.L ≤ lv.L ^ (1 / 50 : ℝ) / (1 / 50 : ℝ) := by
    have h1 : log (lv.L ^ (1 / 50 : ℝ)) ≤ lv.L ^ (1 / 50 : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hLpos (1 / 50 : ℝ))]
    rw [Real.log_rpow hLpos] at h1
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 50)]; linarith
  have hlog2 : log lv.L ^ 2 ≤ lv.L ^ (1 / 25 : ℝ) / (1 / 50 : ℝ) ^ 2 := by
    calc log lv.L ^ 2 ≤ (lv.L ^ (1 / 50 : ℝ) / (1 / 50 : ℝ)) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_le 2
      _ = (lv.L ^ (1 / 50 : ℝ)) ^ 2 / (1 / 50 : ℝ) ^ 2 := div_pow _ _ _
      _ = lv.L ^ (1 / 25 : ℝ) / (1 / 50 : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 2; norm_num
  have hK_le : K ≤ lv.L ^ (1 / 25 : ℝ) := by
    have hK_nn : 0 ≤ K := by dsimp only [K, M]; positivity
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hK_nn _) hLK (show (0 : ℝ) ≤ 1 / 25 by norm_num)
    rwa [← Real.rpow_mul hK_nn, show (25 : ℝ) * (1 / 25 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
  have hl10 : lv.l ^ (1 / 10 : ℝ) = lv.L ^ (2 / 25 : ℝ) := by
    rw [hlv.l_eq, ← Real.rpow_mul hLpos.le]; congr 1; norm_num
  have hprod : lv.L ^ (1 / 25 : ℝ) * lv.L ^ (1 / 25 : ℝ) = lv.L ^ (2 / 25 : ℝ) := by
    rw [← Real.rpow_add hLpos]; congr 1; norm_num
  have hM_bound : M * log lv.L ^ 2 ≤ lv.L ^ (2 / 25 : ℝ) / 2 := by
    calc M * log lv.L ^ 2
        ≤ (M + 1) * (lv.L ^ (1 / 25 : ℝ) / (1 / 50 : ℝ) ^ 2) :=
          mul_le_mul (by linarith) hlog2 (sq_nonneg _) (by dsimp only [M]; positivity)
      _ = (K / 4) * lv.L ^ (1 / 25 : ℝ) := by dsimp only [K]; ring
      _ ≤ (lv.L ^ (1 / 25 : ℝ) / 4) * lv.L ^ (1 / 25 : ℝ) := by
          gcongr
      _ = lv.L ^ (2 / 25 : ℝ) / 4 := by rw [div_mul_eq_mul_div, hprod]
      _ ≤ lv.L ^ (2 / 25 : ℝ) / 2 := by
          have : 0 ≤ lv.L ^ (2 / 25 : ℝ) := (Real.rpow_pos_of_pos hLpos _).le; linarith
  rw [hl10, Real.rpow_def_of_pos hQpos, hlv.Q_eq, Real.log_exp]
  refine exp_le_exp.mpr ?_
  have hP_le : P * log lv.L ^ 2 ≤ M * log lv.L ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left P 0) (sq_nonneg _)
  linarith

/-! ### Section 2: Terminal Family at `N = 1, 𝒜₊ = ∅` -/

/-- Convenience wrapper for `SQG.terminal` at `N = 1, Ap = ∅`: provides a single solution operator
`Sol rf fI F` with standard bounds at both `i = m - 1, m`, difference identity, oddness
preservation under `LateRefReflSymm`, and uniform `H^{m-1}` sequential continuity on `𝒥`. -/
lemma terminal_empty_Ap_family (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (m : ℕ) (hm : 8 ≤ m) (C₀ : ℝ) :
    ∃ Pm_t Cm_t L₀_t : ℝ, 3 ≤ L₀_t ∧
      ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ),
        L₀_t ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv →
        ∃ Sol : LateRef → (ℝ × ℝ → ℝ) → (ℝ → ℝ × ℝ → ℝ) → ℝ → ℝ × ℝ → ℝ,
          -- (1) Standard `IsTerminalSol` + `WHmLe` bounds at both `i = m - 1` and `i = m`
          (∀ (rf : LateRef), rf.OK 1 S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_t)) →
            ∀ (i : ℕ) (fI : ℝ × ℝ → ℝ) (F : ℝ → ℝ × ℝ → ℝ) (AI : ℝ), (i = m - 1 ∨ i = m) →
              HmGraph 1 S.P i fI AI → Src 1 S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F →
              IsTerminalSol ϱ S lv lamf 1 ∅ rf i fI F (Sol rf fI F) (fun _ => 0) (fun _ => 0) ∧
              ∀ A₁ A₂ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ → HmLe 1 S.P i fI A₁ →
                WHmLe 1 S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F A₂ →
                WHmLe 1 S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) (Sol rf fI F)
                  (lv.L ^ Cm_t * (A₁ + A₂))) ∧
          -- (2) Difference identity across `(rf₁, fI₁, F₁)` and `(rf₂, fI₂, F₂)`
          (∀ (rf₁ rf₂ : LateRef) (fI₁ fI₂ : ℝ × ℝ → ℝ) (F₁ F₂ ΔF : ℝ → ℝ × ℝ → ℝ) (AI₁ AI₂ : ℝ),
            rf₁.OK 1 S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_t)) →
            rf₂.OK 1 S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_t)) →
            HmGraph 1 S.P (m - 1) fI₁ AI₁ → HmGraph 1 S.P (m - 1) fI₂ AI₂ →
            Src 1 S.P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F₁ →
            Src 1 S.P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F₂ →
            Src 1 S.P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) ΔF →
            (∀ s ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
              ΔF s p = (F₁ s p - F₂ s p) +
                (lateRHS ϱ S.P rf₁ (fun _ _ => 0) s (Sol rf₂ fI₂ F₂ s) p -
                 lateRHS ϱ S.P rf₂ (fun _ _ => 0) s (Sol rf₂ fI₂ F₂ s) p)) →
            ∀ s ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
              Sol rf₁ fI₁ F₁ s p - Sol rf₂ fI₂ F₂ s p =
                Sol rf₁ (fun p => fI₁ p - fI₂ p) ΔF s p) ∧
          -- (3) Oddness preservation under `LateRefReflSymm`
          (∀ (rf : LateRef) (fI : ℝ × ℝ → ℝ) (F : ℝ → ℝ × ℝ → ℝ) (AI : ℝ),
            rf.OK 1 S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_t)) →
            LateRefReflSymm ϱ 1 S.P m (Icc (lv.se lamf) 0) rf →
            HmGraph 1 S.P (m - 1) fI AI →
            Src 1 S.P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F →
            (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → fI (-p) = -fI p) →
            (∀ s ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → F s (-p) = -F s p) →
            ∀ s ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
              Sol rf fI F s (-p) = -Sol rf fI F s p) ∧
          -- (4) Sequential continuity on `Icc (lv.se lamf) 0` in `HmLe 1 S.P (m - 1)`
          (∀ (rfn : ℕ → LateRef) (rf : LateRef) (fIn : ℕ → ℝ × ℝ → ℝ) (fI : ℝ × ℝ → ℝ)
            (Fn : ℕ → ℝ → ℝ × ℝ → ℝ) (F : ℝ → ℝ × ℝ → ℝ) (AI : ℝ),
            (∀ n, (rfn n).OK 1 S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_t))) →
            rf.OK 1 S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_t)) →
            LateRefTendsto ϱ 1 S.P m (lv.se lamf) (lv.Omega lamf (lv.se lamf)) rfn rf →
            (∀ n, HmGraph 1 S.P (m - 1) (fIn n) AI) → HmGraph 1 S.P m fI AI →
            (∀ n, Src 1 S.P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) (Fn n)) →
            Src 1 S.P m (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F →
            (∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, HmLe 1 S.P (m - 1) (fun p => fIn n p - fI p) ε) →
            (∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ s ∈ Icc (lv.se lamf) 0,
              HmLe 1 S.P (m - 1) (fun p => Fn n s p - F s p) ε) →
            ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ s ∈ Icc (lv.se lamf) 0,
              HmLe 1 S.P (m - 1) (fun p => Sol (rfn n) (fIn n) (Fn n) s p - Sol rf fI F s p) ε) := by
  have hP := hS.strip
  obtain ⟨Pm_t, Cm_t, C'_t, L₀_term, hterm⟩ := SQG.terminal ϱ hS m hm C₀
  have hB4 : JoinB4 ϱ S m := Cyl.joinB4_proved ϱ hS m hm
  obtain ⟨L₀_lin, hlin_b4⟩ := hB4.lateRHS_lin C₀
  let L₀_t : ℝ := max 3 (max L₀_term L₀_lin)
  refine ⟨Pm_t, Cm_t, L₀_t, le_max_left _ _, fun lv lamf q Pv hL hlv hT => ?_⟩
  have hL3 : 3 ≤ lv.L := (le_max_left _ _).trans hL
  have hL_term : L₀_term ≤ lv.L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL_lin : L₀_lin ≤ lv.L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hLpos : 0 < lv.L := by linarith
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hlamf_pos : 0 < lamf := by linarith [hT.near]
  have hh_pos : 0 < lv.h lamf := div_pos hlamf_pos (pow_pos hLpos 12)
  have hApS : ApStrict S lv lamf 1 ∅ := apStrict_one_empty hS lv lamf q Pv (by linarith) hT
  have hProj_empty : ∀ f : ℝ × ℝ → ℝ, ProjEq S lamf 1 ∅ f (fun _ => 0) (fun _ => 0) :=
    fun _ n hn => absurd hn (Finset.notMem_empty n)
  have hlift_empty : ∀ α β p, liftZ S lamf 1 ∅ α β p = 0 := fun _ _ _ => by simp [liftZ]
  have hOm_pos : ∀ s, 0 < lv.Omega lamf (lv.se lamf) s := fun _ => exp_pos _
  have hOm_ge1 : ∀ s ∈ Icc (lv.se lamf) 0, 1 ≤ lv.Omega lamf (lv.se lamf) s := fun s hs => by
    unfold Level.Omega; exact Real.one_le_exp (mul_nonneg hh_pos.le (sub_nonneg.2 hs.1))
  have hOm_le0 : ∀ s ∈ Icc (lv.se lamf) 0, lv.Omega lamf (lv.se lamf) s ≤ lv.Omega lamf (lv.se lamf) 0 :=
    fun s hs => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hh_pos.le)
  -- Helper: upgrade any `IsTerminalSol` at `m - 1` or `m` to `maskE`-normalized canonical choice.
  let Adm (rf : LateRef) (fI : ℝ × ℝ → ℝ) (F : ℝ → ℝ × ℝ → ℝ) : Prop :=
    rf.OK 1 S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_t)) ∧
    (∃ AI, HmGraph 1 S.P (m - 1) fI AI) ∧
    Src 1 S.P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F
  have hex_m1 : ∀ rf fI F, Adm rf fI F →
      ∃ f : ℝ → ℝ × ℝ → ℝ,
        IsTerminalSol ϱ S lv lamf 1 ∅ rf (m - 1) fI F f (fun _ => 0) (fun _ => 0) ∧
        (∀ f' α' β', IsTerminalSol ϱ S lv lamf 1 ∅ rf (m - 1) fI F f' α' β' →
          ∀ s ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → f' s p = f s p) ∧
        (∀ A₁ A₂ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ → HmLe 1 S.P (m - 1) fI A₁ →
          WHmLe 1 S.P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F A₂ →
          WHmLe 1 S.P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) f
            (lv.L ^ Cm_t * (A₁ + A₂))) := by
    intro rf fI F ⟨hrf, ⟨AI, hfI⟩, hF⟩
    obtain ⟨f, α, β, hts, huniq, _, hhigh⟩ :=
      hterm lv lamf q Pv 1 ∅ rf hL_term hlv hT le_rfl hApS hrf (m - 1) fI F AI (Or.inl rfl)
        hfI (hProj_empty fI) hF
    have hts0 : IsTerminalSol ϱ S lv lamf 1 ∅ rf (m - 1) fI F f (fun _ => 0) (fun _ => 0) :=
      ⟨hts.src, hts.cont, hts.eqn,
        fun p hp => by rw [hts.init p hp, hlift_empty, hlift_empty], hProj_empty _⟩
    exact ⟨f, hts0, fun f' α' β' h' => (huniq f' α' β' h').1, hhigh⟩
  let Sol : LateRef → (ℝ × ℝ → ℝ) → (ℝ → ℝ × ℝ → ℝ) → ℝ → ℝ × ℝ → ℝ := fun rf fI F =>
    if h : Adm rf fI F then (hex_m1 rf fI F h).choose else fun _ _ => 0
  have hSol_m1 : ∀ rf fI F (h : Adm rf fI F),
      IsTerminalSol ϱ S lv lamf 1 ∅ rf (m - 1) fI F (Sol rf fI F) (fun _ => 0) (fun _ => 0) ∧
      (∀ f' α' β', IsTerminalSol ϱ S lv lamf 1 ∅ rf (m - 1) fI F f' α' β' →
        ∀ s ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → f' s p = Sol rf fI F s p) ∧
      (∀ A₁ A₂ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ → HmLe 1 S.P (m - 1) fI A₁ →
        WHmLe 1 S.P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F A₂ →
        WHmLe 1 S.P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) (Sol rf fI F)
          (lv.L ^ Cm_t * (A₁ + A₂))) := fun rf fI F h => by
    simp only [Sol, h, ↓reduceDIte]; exact (hex_m1 rf fI F h).choose_spec
  have hSol_std : ∀ (rf : LateRef), rf.OK 1 S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_t)) →
      ∀ (i : ℕ) (fI : ℝ × ℝ → ℝ) (F : ℝ → ℝ × ℝ → ℝ) (AI : ℝ), (i = m - 1 ∨ i = m) →
        HmGraph 1 S.P i fI AI → Src 1 S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F →
        IsTerminalSol ϱ S lv lamf 1 ∅ rf i fI F (Sol rf fI F) (fun _ => 0) (fun _ => 0) ∧
        ∀ A₁ A₂ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ → HmLe 1 S.P i fI A₁ →
          WHmLe 1 S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F A₂ →
          WHmLe 1 S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) (Sol rf fI F)
            (lv.L ^ Cm_t * (A₁ + A₂)) := by
    intro rf hrf i fI F AI hi hfI hF
    rcases hi with hi_eq | hi_eq
    · rw [hi_eq] at hfI hF ⊢
      have hAdm : Adm rf fI F := ⟨hrf, ⟨AI, hfI⟩, hF⟩
      obtain ⟨hts, _, hhigh⟩ := hSol_m1 rf fI F hAdm
      exact ⟨hts, fun A₁ A₂ hA1 hA2 h1 h2 => hhigh A₁ A₂ hA1 hA2 h1 h2⟩
    · rw [hi_eq] at hfI hF ⊢
      have hfI1 : HmGraph 1 S.P (m - 1) fI AI :=
        ⟨hfI.per, hfI.c1, HmLe_mono_m (Nat.sub_le m 1) hfI.bound⟩
      have hF1 : Src 1 S.P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F :=
        Src_mono_m (Nat.sub_le m 1) hF
      have hAdm : Adm rf fI F := ⟨hrf, ⟨AI, hfI1⟩, hF1⟩
      obtain ⟨hts1, huniq1, _⟩ := hSol_m1 rf fI F hAdm
      obtain ⟨fm, αm, βm, htsm, _, _, hhighm⟩ :=
        hterm lv lamf q Pv 1 ∅ rf hL_term hlv hT le_rfl hApS hrf m fI F AI (Or.inr rfl)
          hfI (hProj_empty fI) hF
      have htsm_as_m1 : IsTerminalSol ϱ S lv lamf 1 ∅ rf (m - 1) fI F fm αm βm :=
        ⟨Src_mono_m (Nat.sub_le m 1) htsm.src,
         fun s₁ hs₁ ε hε => by
           obtain ⟨δ, hδ, h⟩ := htsm.cont s₁ hs₁ ε hε
           exact ⟨δ, hδ, fun s hs hlt => HmLe_mono_m (by omega) (h s hs hlt)⟩,
         htsm.eqn, htsm.init, htsm.final⟩
      have heq_m : ∀ s ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
          fm s p = Sol rf fI F s p := huniq1 fm αm βm htsm_as_m1
      have hts_m_Sol : IsTerminalSol ϱ S lv lamf 1 ∅ rf m fI F (Sol rf fI F) (fun _ => 0) (fun _ => 0) := by
        obtain ⟨Am, hAm⟩ := htsm.src.bdd
        refine ⟨⟨hts1.src.per, hts1.src.cont, hts1.src.meas,
            ⟨Am, fun s hs => HmLe_congr_E (fun p hp => heq_m s hs p hp) (hAm s hs)⟩⟩,
          fun s₁ hs₁ ε hε => by
            obtain ⟨δ, hδ, h⟩ := htsm.cont s₁ hs₁ ε hε
            refine ⟨δ, hδ, fun s hs hlt => ?_⟩
            exact HmLe_congr_E (fun p hp => by rw [heq_m s hs p hp, heq_m s₁ hs₁ p hp]) (h s hs hlt),
          hts1.eqn, hts1.init, hts1.final⟩
      refine ⟨hts_m_Sol, fun A₁ A₂ hA1 hA2 h1 h2 => ?_⟩
      have hb := hhighm A₁ A₂ hA1 hA2 h1 h2
      exact fun s hs => HmLe_congr_E (fun p hp => heq_m s hs p hp) (hb s hs)
  have hSol_diff : ∀ (rf₁ rf₂ : LateRef) (fI₁ fI₂ : ℝ × ℝ → ℝ) (F₁ F₂ ΔF : ℝ → ℝ × ℝ → ℝ) (AI₁ AI₂ : ℝ),
      rf₁.OK 1 S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_t)) →
      rf₂.OK 1 S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_t)) →
      HmGraph 1 S.P (m - 1) fI₁ AI₁ → HmGraph 1 S.P (m - 1) fI₂ AI₂ →
      Src 1 S.P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F₁ →
      Src 1 S.P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F₂ →
      Src 1 S.P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) ΔF →
      (∀ s ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        ΔF s p = (F₁ s p - F₂ s p) +
          (lateRHS ϱ S.P rf₁ (fun _ _ => 0) s (Sol rf₂ fI₂ F₂ s) p -
           lateRHS ϱ S.P rf₂ (fun _ _ => 0) s (Sol rf₂ fI₂ F₂ s) p)) →
      ∀ s ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        Sol rf₁ fI₁ F₁ s p - Sol rf₂ fI₂ F₂ s p =
          Sol rf₁ (fun p => fI₁ p - fI₂ p) ΔF s p := by
    intro rf₁ rf₂ fI₁ fI₂ F₁ F₂ ΔF AI₁ AI₂ hrf₁ hrf₂ hfI₁ hfI₂ hF₁ hF₂ hΔF hΔF_eq
    have hAdm₁ : Adm rf₁ fI₁ F₁ := ⟨hrf₁, ⟨AI₁, hfI₁⟩, hF₁⟩
    have hAdm₂ : Adm rf₂ fI₂ F₂ := ⟨hrf₂, ⟨AI₂, hfI₂⟩, hF₂⟩
    have hfI_sub : HmGraph 1 S.P (m - 1) (fun p => fI₁ p - fI₂ p) (|AI₁| + |AI₂|) :=
      ⟨fun p => by
        have h1 := hfI₁.per p; have h2 := hfI₂.per p
        change fI₁ (p.1 + 2 * π * 1, p.2) - fI₂ (p.1 + 2 * π * 1, p.2) = fI₁ p - fI₂ p
        rw [h1, h2], hfI₁.c1.sub hfI₂.c1,
        HmLe_sub (abs_nonneg _) (abs_nonneg _) (hmLe_abs hfI₁.bound) (hmLe_abs hfI₂.bound)⟩
    have hAdmΔ : Adm rf₁ (fun p => fI₁ p - fI₂ p) ΔF := ⟨hrf₁, ⟨|AI₁| + |AI₂|, hfI_sub⟩, hΔF⟩
    obtain ⟨hts₁, _, _⟩ := hSol_m1 rf₁ fI₁ F₁ hAdm₁
    obtain ⟨hts₂, _, _⟩ := hSol_m1 rf₂ fI₂ F₂ hAdm₂
    obtain ⟨_, huniqΔ, _⟩ := hSol_m1 rf₁ (fun p => fI₁ p - fI₂ p) ΔF hAdmΔ
    let dv : ℝ → ℝ × ℝ → ℝ := fun s p => Sol rf₁ fI₁ F₁ s p - Sol rf₂ fI₂ F₂ s p
    have hts_dv : IsTerminalSol ϱ S lv lamf 1 ∅ rf₁ (m - 1) (fun p => fI₁ p - fI₂ p) ΔF
        dv (fun _ => 0) (fun _ => 0) := by
      obtain ⟨B₁, hB₁⟩ := hts₁.src.bdd
      obtain ⟨B₂, hB₂⟩ := hts₂.src.bdd
      refine ⟨⟨fun s hs p => by
          change Sol rf₁ fI₁ F₁ s (p.1 + 2 * π * (1 : ℕ), p.2) - Sol rf₂ fI₂ F₂ s (p.1 + 2 * π * (1 : ℕ), p.2) =
            Sol rf₁ fI₁ F₁ s p - Sol rf₂ fI₂ F₂ s p
          rw [hts₁.src.per s hs p, hts₂.src.per s hs p],
        fun s hs => (hts₁.src.cont s hs).sub (hts₂.src.cont s hs),
        fun p hp => (hts₁.src.meas p hp).sub (hts₂.src.meas p hp),
        ⟨|B₁| + |B₂|, fun s hs => by
          have h1 := hmLe_abs (hB₁ s hs); rw [abs_mul, abs_of_pos (hOm_pos s)] at h1
          have h2 := hmLe_abs (hB₂ s hs); rw [abs_mul, abs_of_pos (hOm_pos s)] at h2
          have hs' := HmLe_sub (mul_nonneg (abs_nonneg _) (hOm_pos s).le)
            (mul_nonneg (abs_nonneg _) (hOm_pos s).le) h1 h2
          rwa [← add_mul] at hs'⟩⟩,
        fun s₁ hs₁ ε hε => by
          obtain ⟨δ₁, hδ₁, h1⟩ := hts₁.cont s₁ hs₁ (ε / 2) (by positivity)
          obtain ⟨δ₂, hδ₂, h2⟩ := hts₂.cont s₁ hs₁ (ε / 2) (by positivity)
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hlt => ?_⟩
          have hsub := HmLe_sub (by positivity) (by positivity)
            (h1 s hs (lt_of_lt_of_le hlt (min_le_left _ _)))
            (h2 s hs (lt_of_lt_of_le hlt (min_le_right _ _)))
          rw [add_halves] at hsub
          exact HmLe_congr_E (fun p _ => by dsimp only [dv]; ring) hsub,
        fun s₁ hs₁ s₂ hs₂ p hp => by
          obtain ⟨hi1, heq1⟩ := hts₁.eqn s₁ hs₁ s₂ hs₂ p hp
          obtain ⟨hi2, heq2⟩ := hts₂.eqn s₁ hs₁ s₂ hs₂ p hp
          have hsub : uIcc s₁ s₂ ⊆ Icc (lv.se lamf) 0 := uIcc_subset_Icc hs₁ hs₂
          have hae : EqOn (fun σ => lateRHS ϱ S.P rf₁ ΔF σ (dv σ) p)
              (fun σ => lateRHS ϱ S.P rf₁ F₁ σ (Sol rf₁ fI₁ F₁ σ) p -
                lateRHS ϱ S.P rf₂ F₂ σ (Sol rf₂ fI₂ F₂ σ) p) (uIcc s₁ s₂) := fun σ hσ => by
            have hσJ := hsub hσ
            have hc1_1 := hB4.hm_c1 1 (m - 1) _ _ le_rfl (by omega)
              (hts₁.src.per σ hσJ) (hts₁.src.cont σ hσJ) (hB₁ σ hσJ)
            have hc1_2 := hB4.hm_c1 1 (m - 1) _ _ le_rfl (by omega)
              (hts₂.src.per σ hσJ) (hts₂.src.cont σ hσJ) (hB₂ σ hσJ)
            have hlin := hlin_b4 lv lamf (lv.L ^ (-Pm_t)) q Pv 1 rf₁ hL_lin hlv hT le_rfl
              hrf₁ σ hσJ (fun _ _ => 0) (fun _ _ => 0) _ _ (-1 : ℝ)
              (hts₁.src.per σ hσJ) (hts₂.src.per σ hσJ) hc1_1 hc1_2
              ⟨_, hB₁ σ hσJ⟩ ⟨_, hB₂ σ hσJ⟩ p hp
            have hdv_eq : (fun q => Sol rf₁ fI₁ F₁ σ q + (-1 : ℝ) * Sol rf₂ fI₂ F₂ σ q) = dv σ := by
              ext q; dsimp [dv]; ring
            have h0_eq : (fun (_ : ℝ) (_ : ℝ × ℝ) => (0 : ℝ) + (-1 : ℝ) * (0 : ℝ)) = fun _ _ => 0 := by
              ext _ _; ring
            rw [hdv_eq, h0_eq] at hlin
            have hsp : ∀ (rf' : LateRef) (G : ℝ → ℝ × ℝ → ℝ) (g : ℝ × ℝ → ℝ),
                lateRHS ϱ S.P rf' G σ g p = lateRHS ϱ S.P rf' (fun _ _ => 0) σ g p + G σ p := fun _ _ _ => by
              unfold lateRHS; ring
            dsimp only
            rw [hsp rf₁ ΔF (dv σ), hlin, hsp rf₁ F₁ _, hsp rf₂ F₂ _, hΔF_eq σ hσJ p hp]; ring
          refine ⟨?_, ?_⟩
          · have hsub_i := hi1.sub hi2
            rw [intervalIntegrable_iff] at hsub_i ⊢
            exact hsub_i.congr_fun_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun σ hσ =>
              (hae (uIoc_subset_uIcc hσ)).symm)
          · rw [intervalIntegral.integral_congr hae, intervalIntegral.integral_sub hi1 hi2, ← heq1, ← heq2]
            dsimp only [dv]; ring,
        fun p hp => by
          dsimp only [dv]; rw [hts₁.init p hp, hts₂.init p hp, hlift_empty]; ring,
        hProj_empty _⟩
    exact huniqΔ dv (fun _ => 0) (fun _ => 0) hts_dv
  refine ⟨Sol, hSol_std, hSol_diff, ?_, ?_⟩
  · -- (3) Oddness preservation under `LateRefReflSymm`
    intro rf fI F AI hrf hrefl hfI hF hfI_odd hF_odd
    have hAdm : Adm rf fI F := ⟨hrf, ⟨AI, hfI⟩, hF⟩
    obtain ⟨hts, huniq, _⟩ := hSol_m1 rf fI F hAdm
    let v : ℝ → ℝ × ℝ → ℝ := Sol rf fI F
    let rv : ℝ → ℝ × ℝ → ℝ := fun s => reflFn (v s)
    have hts_rv : IsTerminalSol ϱ S lv lamf 1 ∅ rf (m - 1) fI F rv (fun _ => 0) (fun _ => 0) := by
      obtain ⟨Bv, hBv⟩ := hts.src.bdd
      refine ⟨⟨fun s hs p => by
          dsimp only [rv, reflFn]
          have hper1 : ∀ q : ℝ × ℝ, v s (q.1 + 2 * π * 1, q.2) = v s q := fun q => by
            simpa using hts.src.per s hs q
          have h1 := hper1 (-p.1 - 2 * π * 1, -p.2)
          have h2 : (-(p.1 + 2 * π * (1 : ℕ)), -p.2) = (-p.1 - 2 * π * 1, -p.2) := by
            ext <;> simp; ring
          have h3 : (-p.1 - 2 * π * 1 + 2 * π * 1, -p.2) = -p := by
            ext <;> simp
          change -v s (-(p.1 + 2 * π * (1 : ℕ)), -p.2) = -v s (-p)
          rw [h2, ← h1, h3],
        fun s hs => ((hts.src.cont s hs).comp continuous_neg.continuousOn
            (fun q (hq : q ∈ (univ : Set ℝ) ×ˢ S.P.E) => show (-q) ∈ (univ : Set ℝ) ×ˢ S.P.E from ⟨trivial, mem_E_neg_iff.2 hq.2⟩)).neg,
        fun p hp => (hts.src.meas (-p) (mem_E_neg_iff.2 hp)).neg,
        ⟨|Bv|, fun s hs => by
          have h1 := hmLe_abs (hBv s hs); rw [abs_mul, abs_of_pos (hOm_pos s)] at h1
          exact hmLe_reflFn (by norm_num : (0 : ℝ) < (1 : ℕ)) (hts.src.per s hs) h1⟩⟩,
        fun s₁ hs₁ ε hε => by
          obtain ⟨δ, hδ, h⟩ := hts.cont s₁ hs₁ ε hε
          refine ⟨δ, hδ, fun s hs hlt => ?_⟩
          have hper_sub : PerX (1 : ℕ) (fun p => v s p - v s₁ p) := fun p => by
            change Sol rf fI F s (p.1 + 2 * π * (1 : ℕ), p.2) - Sol rf fI F s₁ (p.1 + 2 * π * (1 : ℕ), p.2) =
              Sol rf fI F s p - Sol rf fI F s₁ p
            rw [hts.src.per s hs p, hts.src.per s₁ hs₁ p]
          have h1 := hmLe_reflFn (by norm_num : (0 : ℝ) < (1 : ℕ)) hper_sub (h s hs hlt)
          exact HmLe_congr_E (fun p _ => by dsimp only [rv, reflFn]; ring) h1,
        fun s₁ hs₁ s₂ hs₂ p hp => by
          have hp_neg : (-p).2 ∈ S.P.E := mem_E_neg_iff.2 hp
          obtain ⟨hi, heq⟩ := hts.eqn s₁ hs₁ s₂ hs₂ (-p) hp_neg
          have hsub : uIcc s₁ s₂ ⊆ Icc (lv.se lamf) 0 := uIcc_subset_Icc hs₁ hs₂
          have hae : EqOn (fun σ => lateRHS ϱ S.P rf F σ (rv σ) p)
              (fun σ => -(lateRHS ϱ S.P rf F σ (Sol rf fI F σ) (-p))) (uIcc s₁ s₂) := fun σ hσ => by
            have hσJ := hsub hσ
            have hc1 := hB4.hm_c1 1 (m - 1) _ _ le_rfl (by omega)
              (hts.src.per σ hσJ) (hts.src.cont σ hσJ) (hBv σ hσJ)
            have hgr : HmGraph 1 S.P (m - 1) (v σ) (Bv * lv.Omega lamf (lv.se lamf) σ) :=
              ⟨hts.src.per σ hσJ, hc1, hBv σ hσJ⟩
            have hsym := hrefl σ hσJ (v σ) _ hgr p hp
            have hsp : ∀ (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ),
                lateRHS ϱ S.P rf F σ g q = lateRHS ϱ S.P rf (fun _ _ => 0) σ g q + F σ q := fun _ _ => by
              unfold lateRHS; ring
            change lateRHS ϱ S.P rf F σ (reflFn (v σ)) p = -(lateRHS ϱ S.P rf F σ (v σ) (-p))
            rw [hsp (reflFn (v σ)) p, hsp (v σ) (-p), hsym, hF_odd σ hσJ p hp]
            dsimp only [reflFn]; ring
          refine ⟨?_, ?_⟩
          · have hneg := hi.neg
            rw [intervalIntegrable_iff] at hneg ⊢
            exact hneg.congr_fun_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun σ hσ =>
              (hae (uIoc_subset_uIcc hσ)).symm)
          · rw [intervalIntegral.integral_congr hae, intervalIntegral.integral_neg, ← heq]
            dsimp only [rv, reflFn, v]; ring,
        fun p hp => by
          have hp_neg : (-p).2 ∈ S.P.E := mem_E_neg_iff.2 hp
          change -Sol rf fI F (lv.se lamf) (-p) = fI p + liftZ S lamf 1 ∅ (fun _ => 0) (fun _ => 0) p
          rw [hts.init (-p) hp_neg, hlift_empty, add_zero, hlift_empty, add_zero, hfI_odd p hp, neg_neg],
        hProj_empty _⟩
    have heq := huniq rv (fun _ => 0) (fun _ => 0) hts_rv
    intro s hs p hp
    have h1 := heq s hs p hp
    dsimp only [rv, reflFn, v] at h1
    linarith
  · -- (4) Sequential continuity on `Icc (lv.se lamf) 0` in `HmLe 1 S.P (m - 1)`
    intro rfn rf fIn fI Fn F AI hrfn hrf hrf_tend hfIn hfI hFn hF hfI_tend hF_tend ε hε
    obtain ⟨hts_m, _⟩ := hSol_std rf hrf m fI F AI (Or.inr rfl) hfI hF
    obtain ⟨hsrc_lr, hlim_lr⟩ := hrf_tend (Sol rf fI F) hts_m.src hts_m.cont
    have hfI_m1 : HmGraph 1 S.P (m - 1) fI AI :=
      ⟨hfI.per, hfI.c1, HmLe_mono_m (Nat.sub_le m 1) hfI.bound⟩
    have hF_m1 : Src 1 S.P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F :=
      Src_mono_m (Nat.sub_le m 1) hF
    have hOm0_pos : 0 < lv.Omega lamf (lv.se lamf) 0 := exp_pos _
    let C2 : ℝ := lv.L ^ Cm_t * lv.Omega lamf (lv.se lamf) 0
    have hC2_pos : 0 < C2 := mul_pos (Real.rpow_pos_of_pos hLpos _) hOm0_pos
    let η : ℝ := ε / (2 * C2)
    have hη_pos : 0 < η := by positivity
    obtain ⟨n₁, hn₁⟩ := hfI_tend η hη_pos
    obtain ⟨n₂, hn₂⟩ := hF_tend (η / 2) (by positivity)
    obtain ⟨n₃, hn₃⟩ := hlim_lr (η / 2) (by positivity)
    refine ⟨max n₁ (max n₂ n₃), fun n hn s hs => ?_⟩
    have hle1 : n₁ ≤ n := (le_max_left _ _).trans hn
    have hle2 : n₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hle3 : n₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    let ΔF : ℝ → ℝ × ℝ → ℝ := fun σ p =>
      (Fn n σ p - F σ p) +
        (lateRHS ϱ S.P (rfn n) (fun _ _ => 0) σ (Sol rf fI F σ) p -
         lateRHS ϱ S.P rf (fun _ _ => 0) σ (Sol rf fI F σ) p)
    have hΔF_src : Src 1 S.P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) ΔF := by
      have hsr := hsrc_lr n
      obtain ⟨A1, hA1⟩ := (hFn n).bdd
      obtain ⟨A2, hA2⟩ := hF_m1.bdd
      obtain ⟨A3, hA3⟩ := hsr.bdd
      refine ⟨fun σ hσ p => by
          have h1 := (hFn n).per σ hσ p
          have h2 := hF_m1.per σ hσ p
          have h3 := hsr.per σ hσ p
          change (Fn n σ (p.1 + 2 * π * (1 : ℕ), p.2) - F σ (p.1 + 2 * π * (1 : ℕ), p.2)) +
              (lateRHS ϱ S.P (rfn n) (fun _ _ => 0) σ (Sol rf fI F σ) (p.1 + 2 * π * (1 : ℕ), p.2) -
               lateRHS ϱ S.P rf (fun _ _ => 0) σ (Sol rf fI F σ) (p.1 + 2 * π * (1 : ℕ), p.2)) =
            (Fn n σ p - F σ p) +
              (lateRHS ϱ S.P (rfn n) (fun _ _ => 0) σ (Sol rf fI F σ) p -
               lateRHS ϱ S.P rf (fun _ _ => 0) σ (Sol rf fI F σ) p)
          rw [h1, h2]; exact congrArg (_ + ·) h3,
        fun σ hσ => (((hFn n).cont σ hσ).sub (hF_m1.cont σ hσ)).add (hsr.cont σ hσ),
        fun p hp => (((hFn n).meas p hp).sub (hF_m1.meas p hp)).add (hsr.meas p hp),
        ⟨|A1| + |A2| + |A3|, fun σ hσ => by
          have h1 := hmLe_abs (hA1 σ hσ); rw [abs_mul, abs_of_pos (hOm_pos σ)] at h1
          have h2 := hmLe_abs (hA2 σ hσ); rw [abs_mul, abs_of_pos (hOm_pos σ)] at h2
          have h3 := hmLe_abs (hA3 σ hσ); rw [abs_mul, abs_of_pos (hOm_pos σ)] at h3
          have h12 := HmLe_sub (mul_nonneg (abs_nonneg _) (hOm_pos σ).le)
            (mul_nonneg (abs_nonneg _) (hOm_pos σ).le) h1 h2
          have h123 := HmLe_add (add_nonneg (mul_nonneg (abs_nonneg _) (hOm_pos σ).le)
            (mul_nonneg (abs_nonneg _) (hOm_pos σ).le))
            (mul_nonneg (abs_nonneg _) (hOm_pos σ).le) h12 h3
          have heq : |A1| * lv.Omega lamf (lv.se lamf) σ + |A2| * lv.Omega lamf (lv.se lamf) σ +
              |A3| * lv.Omega lamf (lv.se lamf) σ = (|A1| + |A2| + |A3|) * lv.Omega lamf (lv.se lamf) σ := by ring
          rwa [heq] at h123⟩⟩
    have hΔF_whm : WHmLe 1 S.P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) ΔF η := fun σ hσ => by
      have hadd := HmLe_add (by positivity) (by positivity) (hn₂ n hle2 σ hσ) (hn₃ n hle3 σ hσ)
      rw [add_halves] at hadd
      exact hmLe_mono_C' hP hη_pos.le (by nlinarith [hOm_ge1 σ hσ]) hadd
    have hdiff := hSol_diff (rfn n) rf (fIn n) fI (Fn n) F ΔF AI AI
      (hrfn n) hrf (hfIn n) hfI_m1 (hFn n) hF_m1 hΔF_src (fun _ _ _ _ => rfl)
    have hfI_sub : HmGraph 1 S.P (m - 1) (fun p => fIn n p - fI p) (|AI| + |AI|) :=
      ⟨fun p => by
        have h1 := (hfIn n).per p; have h2 := hfI_m1.per p
        change fIn n (p.1 + 2 * π * 1, p.2) - fI (p.1 + 2 * π * 1, p.2) = fIn n p - fI p
        rw [h1, h2], (hfIn n).c1.sub hfI_m1.c1,
        HmLe_sub (abs_nonneg _) (abs_nonneg _) (hmLe_abs (hfIn n).bound) (hmLe_abs hfI_m1.bound)⟩
    have hbd := (hSol_std (rfn n) (hrfn n) (m - 1) (fun p => fIn n p - fI p) ΔF (|AI| + |AI|)
      (Or.inl rfl) hfI_sub hΔF_src).2 η η hη_pos.le hη_pos.le (hn₁ n hle1) hΔF_whm s hs
    have hcongr := HmLe_congr_E (fun p hp => (hdiff s hs p hp).symm) hbd
    have hle : lv.L ^ Cm_t * (η + η) * lv.Omega lamf (lv.se lamf) s ≤ ε := by
      have h1 : lv.L ^ Cm_t * (η + η) * lv.Omega lamf (lv.se lamf) s ≤
          lv.L ^ Cm_t * (η + η) * lv.Omega lamf (lv.se lamf) 0 :=
        mul_le_mul_of_nonneg_left (hOm_le0 s hs) (by positivity)
      have h2 : lv.L ^ Cm_t * (η + η) * lv.Omega lamf (lv.se lamf) 0 = ε := by
        dsimp only [η, C2]; field_simp [hOm0_pos.ne', (Real.rpow_pos_of_pos hLpos _).ne']; ring
      linarith
    exact hmLe_mono_C' hP (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hLpos _).le (by positivity)) (hOm_pos s).le) hle hcongr

/-! ### Section 3: Step 1 — Early Iteration on `𝓘 = [s₀, s_e]` (`N = 1, 𝒜₊ = {1}`) -/

/-- Decode a continuous `ω`-scaled curve `w : C(Icc 0 1, CylHmSub N P k)` to `ℝ → ℝ × ℝ → ℝ` on `𝓘`. -/
def decodeEarly {N : ℕ} {P : Profile} {k : ℕ} (lv : Level) (lamf α₀ s0 : ℝ)
    (w : C(Icc (0 : ℝ) 1, CylHmSub N P k)) (s : ℝ) (p : ℝ × ℝ) : ℝ :=
  lv.omega lamf α₀ s * cylHmRep (w ⟨clamp01 ((s - s0) / (lv.se lamf - s0)), clamp01_mem _⟩) p

lemma decodeEarly_timeI {N : ℕ} {P : Profile} {k : ℕ} (lv : Level) (lamf α₀ s0 : ℝ)
    (hs0 : s0 < lv.se lamf) (w : C(Icc (0 : ℝ) 1, CylHmSub N P k)) (τ : Icc (0 : ℝ) 1) (p : ℝ × ℝ) :
    decodeEarly lv lamf α₀ s0 w (timeI s0 (lv.se lamf) τ.1) p =
      lv.omega lamf α₀ (timeI s0 (lv.se lamf) τ.1) * cylHmRep (w τ) p := by
  have hdiv : (timeI s0 (lv.se lamf) τ.1 - s0) / (lv.se lamf - s0) = τ.1 := by
    unfold timeI
    have hne : lv.se lamf - s0 ≠ 0 := by linarith
    field_simp [hne]; ring
  dsimp only [decodeEarly]
  have hsub : (⟨clamp01 ((timeI s0 (lv.se lamf) τ.1 - s0) / (lv.se lamf - s0)), clamp01_mem _⟩ : Icc (0 : ℝ) 1) = τ :=
    Subtype.ext (by simp only [hdiv, clamp01_eq_self τ.2])
  rw [hsub]

lemma decodeEarly_hmContOn {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip)
    {k : ℕ} (hk : 2 ≤ k) (lv : Level) (lamf α₀ s0 : ℝ)
    (w : C(Icc (0 : ℝ) 1, CylHmSub N P k)) :
    HmContOn (N : ℝ) P k (Icc s0 (lv.se lamf)) (decodeEarly lv lamf α₀ s0 w) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hφ_cont : Continuous (fun s : ℝ =>
      (⟨clamp01 ((s - s0) / (lv.se lamf - s0)), clamp01_mem _⟩ : Icc (0 : ℝ) 1)) :=
    Continuous.subtype_mk
      (continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const _))) _
  have hw_hc : HmContOn (N : ℝ) P k (Icc s0 (lv.se lamf))
      (fun s => cylHmRep (w ⟨clamp01 ((s - s0) / (lv.se lamf - s0)), clamp01_mem _⟩)) := by
    intro s₁ _ ε hε
    have hcont_comp : Continuous (fun s : ℝ => w ⟨clamp01 ((s - s0) / (lv.se lamf - s0)), clamp01_mem _⟩) :=
      w.continuous.comp hφ_cont
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.1 hcont_comp s₁ ε hε
    refine ⟨δ, hδ_pos, fun s _ hlt => ?_⟩
    have hdist : ‖w ⟨clamp01 ((s - s0) / (lv.se lamf - s0)), clamp01_mem _⟩ -
        w ⟨clamp01 ((s₁ - s0) / (lv.se lamf - s0)), clamp01_mem _⟩‖ < ε := by
      simpa only [dist_eq_norm, Real.dist_eq] using hδ s hlt
    exact hmLe_mono_C' hP (norm_nonneg _) hdist.le
      (cylHmRep_hmLe_sub hN hP hk _ _)
  have hw_bd : ∀ s ∈ Icc s0 (lv.se lamf),
      HmLe (N : ℝ) P k (cylHmRep (w ⟨clamp01 ((s - s0) / (lv.se lamf - s0)), clamp01_mem _⟩)) ‖w‖ := fun s _ =>
    hmLe_mono_C' hP (norm_nonneg _) (ContinuousMap.norm_coe_le_norm w _)
      (cylHmRep_spec hN hP hk _).2.2.2.2
  exact hmContOn_smul_continuousOn hN_pos hP (norm_nonneg w)
    (omega_continuous lv lamf α₀).continuousOn hw_bd hw_hc

private lemma pure_wave_early_params (Cm_e Cq C_mul C_ran P_req : ℝ)
    (hCmul : 0 < C_mul) (hCran : 0 < C_ran) :
    ∃ Cm_I Cm_tr L₀ : ℝ, 0 < Cm_I ∧ 0 < Cm_tr ∧ 3 ≤ L₀ ∧
      ∀ (lv : Level) (lamf : ℝ), L₀ ≤ lv.L → LevelOK lv → 0 < lamf →
        let re := lv.r lamf (lv.se lamf)
        let b_I := lv.Q ^ Cm_I * re
        b_I ≤ lv.Q ^ (-P_req) ∧
        lv.Q ^ Cq * b_I ≤ lv.Q ^ (-P_req) / 2 ∧
        lv.Q ^ Cm_e * (lv.Q ^ Cq * b_I ^ 2 + C_ran * re) ≤ b_I ∧
        lv.Q ^ Cm_e * (1 + C_mul) * lv.Q ^ Cq * b_I ≤ 1 / 2 ∧
        lv.Q ^ Cm_e * (lv.Q ^ Cq * b_I ^ 2) + (lv.L ^ Cm_e / lv.Q) * (C_ran * re) ≤
          (lv.L ^ Cm_tr / lv.Q) * re + lv.Q ^ Cm_tr * re ^ 2 := by
  let Cm_I : ℝ := max Cm_e 0 + 2
  let Cm_tr : ℝ := max Cm_e 0 + max Cq 0 + 2 * Cm_I + 2
  have hCmI_pos : 0 < Cm_I := by dsimp only [Cm_I]; linarith [le_max_right Cm_e 0]
  have hCmTr_pos : 0 < Cm_tr := by dsimp only [Cm_tr]; linarith [le_max_right Cm_e 0, le_max_right Cq 0]
  let P_big : ℝ := max (Cm_I + max P_req 0 + 1)
    (max (max Cq 0 + Cm_I + max P_req 0 + 2)
      (max (max Cm_e 0 + max Cq 0 + Cm_I + 2) (max Cm_e 0 + max Cq 0 + Cm_I + |C_mul| + 4)))
  obtain ⟨L_dec, hLdec3, hdec⟩ := re_superpoly_decay P_big
  let L₀ : ℝ := max L_dec (max (2 * C_ran + 2) (max (2 * (1 + C_mul) + 2) (exp 2)))
  refine ⟨Cm_I, Cm_tr, L₀, hCmI_pos, hCmTr_pos, hLdec3.trans (le_max_left _ _), fun lv lamf hL hlv hlamf => ?_⟩
  dsimp only
  have hLLdec : L_dec ≤ lv.L := (le_max_left _ _).trans hL
  have hL3 : 3 ≤ lv.L := hLdec3.trans hLLdec
  have hLCran : 2 * C_ran + 2 ≤ lv.L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hLCmul : 2 * (1 + C_mul) + 2 ≤ lv.L :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL
  have hLe2 : exp 2 ≤ lv.L :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL
  have hLpos : 0 < lv.L := by linarith
  have hL1 : 1 ≤ lv.L := by linarith
  have hQpos : 0 < lv.Q := by rw [hlv.Q_eq]; positivity
  have hQ1 : 1 ≤ lv.Q := by rw [hlv.Q_eq]; exact Real.one_le_exp (sq_nonneg _)
  have hlog2 : 2 ≤ log lv.L := by
    calc (2 : ℝ) = log (exp 2) := (log_exp 2).symm
      _ ≤ log lv.L := log_le_log (exp_pos 2) hLe2
  have hL_le_Q : lv.L ≤ lv.Q := by
    rw [hlv.Q_eq]
    calc lv.L = exp (log lv.L) := (exp_log hLpos).symm
      _ ≤ exp (log lv.L ^ 2) := exp_le_exp.mpr (by nlinarith)
  have hQ2 : 2 ≤ lv.Q := by linarith
  set re := lv.r lamf (lv.se lamf)
  set b_I := lv.Q ^ Cm_I * re
  have hre_pos : 0 < re := by dsimp only [re]; rw [r_se_formula lv lamf hLpos hlamf]; positivity
  have hbI_pos : 0 < b_I := mul_pos (Real.rpow_pos_of_pos hQpos _) hre_pos
  have hdec1 : lv.Q ^ P_big * re ≤ 1 := (hdec lv lamf hLLdec hlv hlamf).1
  have hQ_rpow_le : ∀ {p₁ p₂ : ℝ}, p₁ ≤ p₂ → lv.Q ^ p₁ ≤ lv.Q ^ p₂ :=
    fun h => Real.rpow_le_rpow_of_exponent_le hQ1 h
  have h1 : b_I ≤ lv.Q ^ (-P_req) := by
    rw [Real.rpow_neg hQpos.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hQpos _)]
    have hexp : Cm_I + P_req ≤ P_big := by
      have : Cm_I + P_req ≤ Cm_I + max P_req 0 + 1 := by linarith [le_max_left P_req 0]
      exact this.trans (le_max_left _ _)
    have heq : b_I * lv.Q ^ P_req = lv.Q ^ (Cm_I + P_req) * re := by
      have hadd := Real.rpow_add hQpos Cm_I P_req
      calc b_I * lv.Q ^ P_req = (lv.Q ^ Cm_I * lv.Q ^ P_req) * re := by dsimp only [b_I]; ring
        _ = lv.Q ^ (Cm_I + P_req) * re := by rw [← hadd]
    rw [heq]
    exact (mul_le_mul_of_nonneg_right (hQ_rpow_le hexp) hre_pos.le).trans hdec1
  have h2 : lv.Q ^ Cq * b_I ≤ lv.Q ^ (-P_req) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), Real.rpow_neg hQpos.le, ← one_div,
      le_div_iff₀ (Real.rpow_pos_of_pos hQpos _)]
    have hexp : 1 + Cq + Cm_I + P_req ≤ P_big := by
      have h0 : 1 + Cq + Cm_I + P_req ≤ max Cq 0 + Cm_I + max P_req 0 + 2 := by
        linarith [le_max_left Cq 0, le_max_left P_req 0]
      exact h0.trans ((le_max_left _ _).trans (le_max_right _ _))
    have hstep1 : lv.Q ^ Cq * b_I * 2 * lv.Q ^ P_req ≤ lv.Q ^ Cq * b_I * lv.Q * lv.Q ^ P_req := by
      have hnn : 0 ≤ lv.Q ^ Cq * b_I * lv.Q ^ P_req := by positivity
      calc lv.Q ^ Cq * b_I * 2 * lv.Q ^ P_req = 2 * (lv.Q ^ Cq * b_I * lv.Q ^ P_req) := by ring
        _ ≤ lv.Q * (lv.Q ^ Cq * b_I * lv.Q ^ P_req) := mul_le_mul_of_nonneg_right hQ2 hnn
        _ = lv.Q ^ Cq * b_I * lv.Q * lv.Q ^ P_req := by ring
    have heq : lv.Q ^ Cq * b_I * lv.Q * lv.Q ^ P_req = lv.Q ^ (1 + Cq + Cm_I + P_req) * re := by
      have ha1 := Real.rpow_add hQpos (1 : ℝ) Cq
      have ha2 := Real.rpow_add hQpos (1 + Cq) Cm_I
      have ha3 := Real.rpow_add hQpos (1 + Cq + Cm_I) P_req
      rw [Real.rpow_one] at ha1
      calc lv.Q ^ Cq * b_I * lv.Q * lv.Q ^ P_req
          = (((lv.Q * lv.Q ^ Cq) * lv.Q ^ Cm_I) * lv.Q ^ P_req) * re := by dsimp only [b_I]; ring
        _ = lv.Q ^ (1 + Cq + Cm_I + P_req) * re := by rw [← ha1, ← ha2, ← ha3]
    exact hstep1.trans (heq.symm ▸ (mul_le_mul_of_nonneg_right (hQ_rpow_le hexp) hre_pos.le).trans hdec1)
  have h3a : lv.Q ^ Cm_e * (C_ran * re) ≤ b_I / 2 := by
    have h2C : 2 * C_ran ≤ lv.Q ^ (2 : ℝ) := by
      have : 2 * C_ran ≤ lv.Q := by linarith
      calc 2 * C_ran ≤ lv.Q := this
        _ = lv.Q ^ (1 : ℝ) := (Real.rpow_one lv.Q).symm
        _ ≤ lv.Q ^ (2 : ℝ) := hQ_rpow_le (by norm_num)
    have hQce : lv.Q ^ Cm_e * (2 * C_ran) ≤ lv.Q ^ Cm_I := by
      calc lv.Q ^ Cm_e * (2 * C_ran)
          ≤ lv.Q ^ (max Cm_e 0) * lv.Q ^ (2 : ℝ) :=
            mul_le_mul (hQ_rpow_le (le_max_left _ _)) h2C (by positivity) (by positivity)
        _ = lv.Q ^ Cm_I := by dsimp only [Cm_I]; rw [← Real.rpow_add hQpos]
    have hmul := mul_le_mul_of_nonneg_right hQce hre_pos.le
    dsimp only [b_I]; linarith
  have hprod_le1 : lv.Q * (lv.Q ^ Cm_e * lv.Q ^ Cq * b_I) ≤ 1 := by
    have hexp : 1 + Cm_e + Cq + Cm_I ≤ P_big := by
      have h0 : 1 + Cm_e + Cq + Cm_I ≤ max Cm_e 0 + max Cq 0 + Cm_I + 2 := by
        linarith [le_max_left Cm_e 0, le_max_left Cq 0]
      exact h0.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have heq : lv.Q * (lv.Q ^ Cm_e * lv.Q ^ Cq * b_I) = lv.Q ^ (1 + Cm_e + Cq + Cm_I) * re := by
      have ha1 := Real.rpow_add hQpos (1 : ℝ) Cm_e
      have ha2 := Real.rpow_add hQpos (1 + Cm_e) Cq
      have ha3 := Real.rpow_add hQpos (1 + Cm_e + Cq) Cm_I
      rw [Real.rpow_one] at ha1
      calc lv.Q * (lv.Q ^ Cm_e * lv.Q ^ Cq * b_I)
          = (((lv.Q * lv.Q ^ Cm_e) * lv.Q ^ Cq) * lv.Q ^ Cm_I) * re := by dsimp only [b_I]; ring
        _ = lv.Q ^ (1 + Cm_e + Cq + Cm_I) * re := by rw [← ha1, ← ha2, ← ha3]
    rw [heq]
    exact (mul_le_mul_of_nonneg_right (hQ_rpow_le hexp) hre_pos.le).trans hdec1
  have h3b : lv.Q ^ Cm_e * (lv.Q ^ Cq * b_I ^ 2) ≤ b_I / 2 := by
    have hfac : 2 * (lv.Q ^ Cm_e * lv.Q ^ Cq * b_I) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hQ2 (by positivity)).trans hprod_le1
    have hmul := mul_le_mul_of_nonneg_right hfac hbI_pos.le
    linarith [show 2 * (lv.Q ^ Cm_e * (lv.Q ^ Cq * b_I ^ 2)) =
      2 * (lv.Q ^ Cm_e * lv.Q ^ Cq * b_I) * b_I by ring]
  have h4 : lv.Q ^ Cm_e * (1 + C_mul) * lv.Q ^ Cq * b_I ≤ 1 / 2 := by
    have h2mul : 2 * (1 + C_mul) ≤ lv.Q := by linarith
    have hmul : 2 * (lv.Q ^ Cm_e * (1 + C_mul) * lv.Q ^ Cq * b_I) ≤ 1 := by
      calc 2 * (lv.Q ^ Cm_e * (1 + C_mul) * lv.Q ^ Cq * b_I)
          = (2 * (1 + C_mul)) * (lv.Q ^ Cm_e * lv.Q ^ Cq * b_I) := by ring
        _ ≤ lv.Q * (lv.Q ^ Cm_e * lv.Q ^ Cq * b_I) :=
            mul_le_mul_of_nonneg_right h2mul (by positivity)
        _ ≤ 1 := hprod_le1
    linarith
  have h5 : lv.Q ^ Cm_e * (lv.Q ^ Cq * b_I ^ 2) + (lv.L ^ Cm_e / lv.Q) * (C_ran * re) ≤
      (lv.L ^ Cm_tr / lv.Q) * re + lv.Q ^ Cm_tr * re ^ 2 := by
    have h5a : lv.Q ^ Cm_e * (lv.Q ^ Cq * b_I ^ 2) ≤ lv.Q ^ Cm_tr * re ^ 2 := by
      have ha1 := Real.rpow_add hQpos Cm_e Cq
      have ha2 := Real.rpow_add hQpos (Cm_e + Cq) (2 * Cm_I)
      have hsq : (lv.Q ^ Cm_I) ^ 2 = lv.Q ^ (2 * Cm_I) := by
        rw [← Real.rpow_natCast (lv.Q ^ Cm_I) 2, ← Real.rpow_mul hQpos.le]; push_cast; ring_nf
      have heq : lv.Q ^ Cm_e * (lv.Q ^ Cq * b_I ^ 2) = lv.Q ^ (Cm_e + Cq + 2 * Cm_I) * re ^ 2 := by
        calc lv.Q ^ Cm_e * (lv.Q ^ Cq * b_I ^ 2)
            = ((lv.Q ^ Cm_e * lv.Q ^ Cq) * (lv.Q ^ Cm_I) ^ 2) * re ^ 2 := by dsimp only [b_I]; ring
          _ = lv.Q ^ (Cm_e + Cq + 2 * Cm_I) * re ^ 2 := by rw [hsq, ← ha1, ← ha2]
      rw [heq]
      refine mul_le_mul_of_nonneg_right (hQ_rpow_le ?_) (sq_nonneg _)
      dsimp only [Cm_tr]; linarith [le_max_left Cm_e 0, le_max_left Cq 0]
    have h5b : (lv.L ^ Cm_e / lv.Q) * (C_ran * re) ≤ (lv.L ^ Cm_tr / lv.Q) * re := by
      have hLC : lv.L ^ Cm_e * C_ran ≤ lv.L ^ Cm_tr := by
        calc lv.L ^ Cm_e * C_ran
            ≤ lv.L ^ (max Cm_e 0) * lv.L ^ (1 : ℝ) := by
              rw [Real.rpow_one]
              exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _))
                (by linarith) hCran.le (by positivity)
          _ = lv.L ^ (max Cm_e 0 + 1) := (Real.rpow_add hLpos _ _).symm
          _ ≤ lv.L ^ Cm_tr := Real.rpow_le_rpow_of_exponent_le hL1 (by
              dsimp only [Cm_tr]; linarith [le_max_right Cq 0])
      calc (lv.L ^ Cm_e / lv.Q) * (C_ran * re)
          = (lv.L ^ Cm_e * C_ran) * (re / lv.Q) := by ring
        _ ≤ lv.L ^ Cm_tr * (re / lv.Q) := mul_le_mul_of_nonneg_right hLC (by positivity)
        _ = (lv.L ^ Cm_tr / lv.Q) * re := by ring
    linarith
  exact ⟨h1, h2, by linarith, h4, h5⟩

/-- Slice bounds for `decodeEarly lv lamf α₀ s0 w s` when `w` lies in the `H^m` ball of radius `b_I`. -/
private lemma decodeEarly_slice_bounds {P : Profile} (hP : P.IsStrip) {m : ℕ} (hm : 8 ≤ m)
    {C_sob3 C_sob1 : ℝ}
    (hSob3 : ∀ (N : ℕ) (f : ℝ × ℝ → ℝ) (A : ℝ), 1 ≤ N → 0 ≤ A → HmLe (N : ℝ) P (3 + 2) f A →
      CmLe P 3 (sobolevRep N P f) (C_sob3 * A))
    (hSob1 : ∀ (N : ℕ) (f : ℝ × ℝ → ℝ) (A : ℝ), 1 ≤ N → 0 ≤ A → HmLe (N : ℝ) P (1 + 2) f A →
      CmLe P 1 (sobolevRep N P f) (C_sob1 * A))
    {lv : Level} {lamf α₀ s0 b_I : ℝ}
    (hα₀ : 0 ≤ α₀) (hLpos : 0 < lv.L) (hh_pos : 0 < lv.h lamf) (hbI_pos : 0 < b_I)
    {w : C(Icc (0 : ℝ) 1, CylHmSub 1 P (m - 1))}
    (hw : ∀ τ : Icc (0 : ℝ) 1, HmLe (1 : ℝ) P m (cylHmRep (w τ)) b_I)
    {s : ℝ} (hs : s ∈ Icc s0 (lv.se lamf)) :
    HmGraph 1 P m (decodeEarly lv lamf α₀ s0 w s) (lv.omega lamf α₀ s * b_I) ∧
    HmGraph 1 P m (decodeEarly lv lamf α₀ s0 w s) b_I ∧
    CmLe P 3 (decodeEarly lv lamf α₀ s0 w s) (C_sob3 * b_I) := by
  let τ : Icc (0 : ℝ) 1 := ⟨clamp01 ((s - s0) / (lv.se lamf - s0)), clamp01_mem _⟩
  have hω_pos : 0 < lv.omega lamf α₀ s := exp_pos _
  have hω_le1 : lv.omega lamf α₀ s ≤ 1 :=
    (lv.omega_bounds lamf α₀ s hα₀ hLpos.le hh_pos.le hs.2).2
  have hspec := cylHmRep_spec le_rfl hP (by omega : 2 ≤ m - 1) (w τ)
  have hrep_hm : HmLe (1 : ℝ) P m (cylHmRep (w τ)) b_I := hw τ
  have hrep_c1 : ContDiffOn ℝ 1 (cylHmRep (w τ)) (univ ×ˢ P.E) := by
    have hs1 := hSob1 1 (cylHmRep (w τ)) b_I le_rfl hbI_pos.le (HmLe_mono_m (by omega : 3 ≤ m) hrep_hm)
    have heq := sobolevRep_eq_of_continuousOn le_rfl hP hbI_pos.le hspec.1 hspec.2.1
      (HmLe_mono_m (by omega : 2 ≤ m) hrep_hm)
    exact hs1.1.congr heq.symm
  have hper_g : PerX (1 : ℝ) (decodeEarly lv lamf α₀ s0 w s) := fun p => by
    have h1 := hspec.1 p; simp only [Nat.cast_one] at h1
    dsimp only [decodeEarly]; rw [h1]
  have hc1_g : ContDiffOn ℝ 1 (decodeEarly lv lamf α₀ s0 w s) (univ ×ˢ P.E) :=
    contDiffOn_const.mul hrep_c1
  have hhm_ω : HmLe (1 : ℝ) P m (decodeEarly lv lamf α₀ s0 w s) (lv.omega lamf α₀ s * b_I) := by
    have h1 := HmLe_smul (lv.omega lamf α₀ s) hrep_hm
    rwa [abs_of_pos hω_pos] at h1
  have hhm_b : HmLe (1 : ℝ) P m (decodeEarly lv lamf α₀ s0 w s) b_I :=
    hmLe_mono_C' hP (mul_nonneg hω_pos.le hbI_pos.le) (by nlinarith) hhm_ω
  have hcm3_g : CmLe P 3 (decodeEarly lv lamf α₀ s0 w s) (C_sob3 * b_I) := by
    have hs3 := hSob3 1 (decodeEarly lv lamf α₀ s0 w s) b_I le_rfl hbI_pos.le (HmLe_mono_m (by omega : 5 ≤ m) hhm_b)
    have heq := sobolevRep_eq_of_continuousOn le_rfl hP hbI_pos.le hper_g hc1_g.continuousOn
      (HmLe_mono_m (by omega : 2 ≤ m) hhm_b)
    exact cmLe_congr hP (fun q hq => heq hq) hs3
  exact ⟨⟨hper_g, hc1_g, hhm_ω⟩, ⟨hper_g, hc1_g, hhm_b⟩, hcm3_g⟩

/-- Uniform convergence of `lv.omega lamf α₀ (timeI (cn n).s0 se τ) → lv.omega lamf α₀ (timeI cf.s0 se τ)`. -/
private lemma omega_timeI_unif_tendsto (lv : Level) (lamf α₀ : ℝ) {s0n : ℕ → ℝ} {s0 : ℝ}
    (hs0_lt : s0 < lv.se lamf) (hs0n_lt : ∀ n, s0n n < lv.se lamf)
    (htend : Tendsto s0n atTop (𝓝 s0)) :
    ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1,
      |lv.omega lamf α₀ (timeI (s0n n) (lv.se lamf) τ) - lv.omega lamf α₀ (timeI s0 (lv.se lamf) τ)| ≤ ε := by
  intro ε hε
  have huc : UniformContinuousOn (lv.omega lamf α₀) (Icc (s0 - 1) (lv.se lamf)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (omega_continuous lv lamf α₀).continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 htend (min δ 1) (lt_min hδ_pos zero_lt_one)
  refine ⟨n₀, fun n hn τ hτ => ?_⟩
  have hs0_d : |s0n n - s0| < min δ 1 := by simpa [Real.dist_eq] using hn₀ n hn
  have hdiff : |timeI (s0n n) (lv.se lamf) τ - timeI s0 (lv.se lamf) τ| < δ := by
    have heq : timeI (s0n n) (lv.se lamf) τ - timeI s0 (lv.se lamf) τ = (1 - τ) * (s0n n - s0) := by
      unfold timeI; ring
    rw [heq, abs_mul, abs_of_nonneg (by linarith [hτ.2])]
    have h1 : (1 - τ) * |s0n n - s0| ≤ 1 * |s0n n - s0| :=
      mul_le_mul_of_nonneg_right (by linarith [hτ.1]) (abs_nonneg _)
    linarith [lt_of_lt_of_le hs0_d (min_le_left δ 1)]
  have hmem1 : timeI (s0n n) (lv.se lamf) τ ∈ Icc (s0 - 1) (lv.se lamf) := by
    have hlt := hs0n_lt n
    have hs0_1 : |s0n n - s0| < 1 := lt_of_lt_of_le hs0_d (min_le_right δ 1)
    have h1 := (abs_lt.1 hs0_1).1
    unfold timeI; exact ⟨by nlinarith [hτ.1, hτ.2], by nlinarith [hτ.2]⟩
  have hmem2 : timeI s0 (lv.se lamf) τ ∈ Icc (s0 - 1) (lv.se lamf) := by
    unfold timeI; exact ⟨by nlinarith [hτ.1, hs0_lt], by nlinarith [hτ.2, hs0_lt]⟩
  exact (hδ _ hmem1 _ hmem2 (by simpa [Real.dist_eq] using hdiff)).le

/-- `UnifHmTendsto` of `decodeEarly` when `s0n → s0` and `wn → w` in `C(Icc 0 1, CylHmSub 1 P (m - 1))`. -/
private lemma decodeEarly_unif_tendsto {P : Profile} (hP : P.IsStrip) {m : ℕ} (hm : 8 ≤ m)
    {lv : Level} {lamf α₀ b_I : ℝ} (hα₀ : 0 ≤ α₀) (hLpos : 0 < lv.L) (hh_pos : 0 < lv.h lamf)
    (hbI_pos : 0 < b_I) {s0n : ℕ → ℝ} {s0 : ℝ}
    (hs0_lt : s0 < lv.se lamf) (hs0n_lt : ∀ n, s0n n < lv.se lamf) (htend : Tendsto s0n atTop (𝓝 s0))
    {wn : ℕ → C(Icc (0 : ℝ) 1, CylHmSub 1 P (m - 1))} {w : C(Icc (0 : ℝ) 1, CylHmSub 1 P (m - 1))}
    (hw : ∀ τ : Icc (0 : ℝ) 1, HmLe (1 : ℝ) P m (cylHmRep (w τ)) b_I)
    (hw_tend : Tendsto wn atTop (𝓝 w)) :
    UnifHmTendsto 1 P (m - 1)
      (fun n τ => decodeEarly lv lamf α₀ (s0n n) (wn n) (timeI (s0n n) (lv.se lamf) τ))
      (fun τ => decodeEarly lv lamf α₀ s0 w (timeI s0 (lv.se lamf) τ)) := by
  intro ε hε
  obtain ⟨n₁, hn₁⟩ := (contCyl_tendsto_iff.1 hw_tend) (ε / 2) (by positivity)
  obtain ⟨n₂, hn₂⟩ := omega_timeI_unif_tendsto lv lamf α₀ hs0_lt hs0n_lt htend (ε / (2 * b_I)) (by positivity)
  refine ⟨max n₁ n₂, fun n hn τ hτ => ?_⟩
  let τs : Icc (0 : ℝ) 1 := ⟨τ, hτ⟩
  have hgn_eq := decodeEarly_timeI lv lamf α₀ (s0n n) (hs0n_lt n) (wn n) τs
  have hg_eq := decodeEarly_timeI lv lamf α₀ s0 hs0_lt w τs
  have hω_pos : 0 < lv.omega lamf α₀ (timeI (s0n n) (lv.se lamf) τ) := exp_pos _
  have hω_le1 : lv.omega lamf α₀ (timeI (s0n n) (lv.se lamf) τ) ≤ 1 :=
    (lv.omega_bounds lamf α₀ _ hα₀ hLpos.le hh_pos.le (by unfold timeI; nlinarith [hs0n_lt n, hτ.2])).2
  have h1 : HmLe 1 P (m - 1) (fun p => lv.omega lamf α₀ (timeI (s0n n) (lv.se lamf) τ) *
      (cylHmRep (wn n τs) p - cylHmRep (w τs) p)) (ε / 2) := by
    have hsub := hmLe_mono_C' hP (norm_nonneg _) (hn₁ n ((le_max_left _ _).trans hn) τs)
      (cylHmRep_hmLe_sub le_rfl hP (by omega) (wn n τs) (w τs))
    have hsc := HmLe_smul (lv.omega lamf α₀ (timeI (s0n n) (lv.se lamf) τ)) hsub
    rw [abs_of_pos hω_pos] at hsc
    exact hmLe_mono_C' hP (by positivity) (by nlinarith) hsc
  have h2 : HmLe 1 P (m - 1) (fun p => (lv.omega lamf α₀ (timeI (s0n n) (lv.se lamf) τ) -
      lv.omega lamf α₀ (timeI s0 (lv.se lamf) τ)) * cylHmRep (w τs) p) (ε / 2) := by
    have hsc := HmLe_smul (lv.omega lamf α₀ (timeI (s0n n) (lv.se lamf) τ) -
        lv.omega lamf α₀ (timeI s0 (lv.se lamf) τ))
      (HmLe_mono_m (Nat.sub_le m 1) (hw τs))
    have hle : |lv.omega lamf α₀ (timeI (s0n n) (lv.se lamf) τ) -
        lv.omega lamf α₀ (timeI s0 (lv.se lamf) τ)| * b_I ≤ ε / 2 := by
      have h := hn₂ n ((le_max_right _ _).trans hn) τ hτ
      calc |lv.omega lamf α₀ (timeI (s0n n) (lv.se lamf) τ) -
              lv.omega lamf α₀ (timeI s0 (lv.se lamf) τ)| * b_I
          ≤ (ε / (2 * b_I)) * b_I := mul_le_mul_of_nonneg_right h hbI_pos.le
        _ = ε / 2 := by field_simp [hbI_pos.ne']
    exact hmLe_mono_C' hP (by positivity) hle hsc
  have hadd := HmLe_add (by positivity) (by positivity) h1 h2
  rw [add_halves] at hadd
  exact HmLe_congr_E (fun p _ => by
    have hgn := hgn_eq p; have hg := hg_eq p
    change _ = decodeEarly lv lamf α₀ (s0n n) (wn n) (timeI (s0n n) (lv.se lamf) τs.1) p -
      decodeEarly lv lamf α₀ s0 w (timeI s0 (lv.se lamf) τs.1) p
    rw [hgn, hg]; ring) hadd

/-- Extract `cf.OK` bounds on `𝓘 = [cf.s0, lv.se lamf]` + base `EarlyPert` at `Z = 0, Φ = 0`. -/
private lemma pure_wave_early_cf_and_pt0 (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {cr Cr : ℝ} (hcr : 0 < cr) {m : ℕ} (hm : 8 ≤ m) (Pm_e : ℝ) :
    ∃ L₀ : ℝ, 3 ≤ L₀ ∧
      ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (cf : Coeffs),
        L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → cf.OK cr Cr lv lamf →
        cf.s0 < lv.se lamf ∧ lv.se lamf < 0 ∧
        ContinuousOn cf.lam (Icc cf.s0 (lv.se lamf)) ∧
        ContinuousOn cf.Bhat (Icc cf.s0 (lv.se lamf)) ∧
        ContinuousOn cf.B (Icc cf.s0 (lv.se lamf)) ∧
        (∀ s ∈ Icc cf.s0 (lv.se lamf),
          S.lamC / 2 ≤ cf.lam s ∧ cf.lam s ≤ lv.Q ^ (3000 : ℝ) ∧
          |cf.Bhat s| ≤ lv.Q ^ (2000 : ℝ) ∧ |cf.B s| ≤ lv.Q ^ (2000 : ℝ)) ∧
        ∃ pt0 : EarlyPert,
          (∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
            pt0.csm s p = cf.lam s * (graphAZ ϱ none S.P (cf.lam s) (cf.Bhat s) (fun _ => 0) (fun _ => 0) p -
              (stripU S.P p.2 + cf.B s * p.2))) ∧
          (∀ s p, pt0.cr s p = 0) ∧
          pt0.OK 1 S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm_e) / 2) ∧
          ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), HmGraph 1 S.P (m - 1) f A →
            ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
              linF ϱ none S.P (cf.lam s) (cf.Bhat s) (fun _ => 0) (fun _ => 0) f p =
                flatL ϱ S.P (cf.lam s) (cf.B s) f p - pt0.csm s p * dx f p + pt0.R s f p := by
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hlam0_pos : 0 < S.lamC / 2 := by linarith
  obtain ⟨P_lfe, L₀_lfe, hLfe⟩ := linF_early_explicit ϱ hS cr Cr hcr m hm (max Pm_e 1 + 1)
  obtain ⟨L₀_B, hL₀B3, hBclose⟩ := exp_neg_l_le_Q_neg (max P_lfe 1)
  obtain ⟨C_fr, L₀_fr, hFreeze⟩ := Coeffs.freeze cr Cr (S.lamC / 2) S.lamC hcr hlam0_pos 13
  obtain ⟨L₀_S, _, hSbd⟩ := Terminal.level_S_bound hS 1 zero_lt_one
  let L₀ : ℝ := max (max L₀_B L₀_lfe) (max (max L₀_fr L₀_S) (max (exp 2) (|Cr| + 2)))
  refine ⟨L₀, hL₀B3.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun lv lamf q Pv cf hL hlv hT hok => ?_⟩
  have hL_B : L₀_B ≤ lv.L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL_lfe : L₀_lfe ≤ lv.L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL_fr : L₀_fr ≤ lv.L := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hL
  have hL_S : L₀_S ≤ lv.L := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hL
  have hL_e2 : exp 2 ≤ lv.L := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL
  have hL_Cr : |Cr| + 2 ≤ lv.L := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL
  have hL3 : 3 ≤ lv.L := hL₀B3.trans hL_B
  have hLpos : 0 < lv.L := by linarith
  have hQpos : 0 < lv.Q := by rw [hlv.Q_eq]; positivity
  have hQ1 : 1 ≤ lv.Q := by rw [hlv.Q_eq]; exact Real.one_le_exp (sq_nonneg _)
  have hL_le_Q : lv.L ≤ lv.Q := by
    have hlog2 : 2 ≤ log lv.L := by
      calc (2 : ℝ) = log (exp 2) := (log_exp 2).symm
        _ ≤ log lv.L := log_le_log (exp_pos 2) hL_e2
    rw [hlv.Q_eq]
    calc lv.L = exp (log lv.L) := (exp_log hLpos).symm
      _ ≤ exp (log lv.L ^ 2) := exp_le_exp.mpr (by nlinarith)
  have hQ2 : 2 ≤ lv.Q := by linarith
  have hlamf_pos : 0 < lamf := by linarith [hT.near]
  obtain ⟨_, hlam_cont, hlam_bd⟩ := coeffs_lam_bounds hcr hlamf_pos hLpos hlv hok
  have hfr := hFreeze lv lamf cf hL_fr hlv hT.near hT.lt.le hok
  have hSpos : 0 < lv.S lamf := (hSbd lv lamf q Pv hL_S hlv.Q_eq hT).2.1
  have hse_neg : lv.se lamf < 0 := by unfold Level.se; linarith
  have hs0_lt_se : cf.s0 < lv.se lamf := by
    have h2 : 0 < lv.L ^ (13 : ℝ) := Real.rpow_pos_of_pos hLpos 13
    linarith [hfr.2.2.2]
  have hsub : Icc cf.s0 (lv.se lamf) ⊆ Icc cf.s0 0 := Icc_subset_Icc le_rfl hse_neg.le
  have hbd : ∀ s ∈ Icc cf.s0 (lv.se lamf),
      S.lamC / 2 ≤ cf.lam s ∧ cf.lam s ≤ lv.Q ^ (3000 : ℝ) ∧
      |cf.Bhat s| ≤ lv.Q ^ (2000 : ℝ) ∧ |cf.B s| ≤ lv.Q ^ (2000 : ℝ) ∧
      |cf.Bhat s - cf.B s| ≤ lv.Q ^ (-P_lfe) := by
    intro s hs
    have hs0 := hsub hs
    obtain ⟨hlam_lo, hlam_hi⟩ := hlam_bd s hs0
    have hlam_hi' : cf.lam s ≤ lv.Q ^ (3000 : ℝ) := by
      rw [show (3000 : ℝ) = ((3000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact hlam_hi
    have hB_nn : 0 ≤ cf.B s := le_trans (by positivity) (hok.B_bd s hs0).1
    have hB_hi : |cf.B s| ≤ lv.Q ^ (2000 : ℝ) - 1 := by
      rw [abs_of_nonneg hB_nn]
      have hsq : √(cf.lam s) ≤ lv.Q ^ (1500 : ℝ) := by
        have h1 : √(cf.lam s) ≤ √(lv.Q ^ (3000 : ℝ)) := Real.sqrt_le_sqrt hlam_hi'
        have h2 : √(lv.Q ^ (3000 : ℝ)) = lv.Q ^ (1500 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hQpos.le]; norm_num
        linarith
      have hCrQ : Cr / lv.Q ≤ 1 := by rw [div_le_one hQpos]; linarith [le_abs_self Cr]
      have hQ15 : lv.Q ^ (1500 : ℝ) + 1 ≤ lv.Q ^ (2000 : ℝ) := by
        have h1 : lv.Q ^ (1500 : ℝ) ≤ lv.Q ^ (1999 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
        have h2 : 2 * lv.Q ^ (1999 : ℝ) ≤ lv.Q ^ (2000 : ℝ) := by
          have ha := mul_le_mul_of_nonneg_right hQ2 (by positivity : 0 ≤ lv.Q ^ (1999 : ℝ))
          have heq : lv.Q * lv.Q ^ (1999 : ℝ) = lv.Q ^ (2000 : ℝ) := by
            have := Real.rpow_add hQpos (1 : ℝ) (1999 : ℝ)
            rw [Real.rpow_one] at this; rw [← this]; norm_num
          exact heq ▸ ha
        have h3 : (1 : ℝ) ≤ lv.Q ^ (1999 : ℝ) := Real.one_le_rpow hQ1 (by norm_num)
        linarith
      have hB1 := (hok.B_bd s hs0).2
      have hB2 : Cr * √(cf.lam s) / lv.Q ≤ lv.Q ^ (1500 : ℝ) := by
        rw [show Cr * √(cf.lam s) / lv.Q = (Cr / lv.Q) * √(cf.lam s) by ring]
        calc (Cr / lv.Q) * √(cf.lam s) ≤ 1 * √(cf.lam s) := mul_le_mul_of_nonneg_right hCrQ (Real.sqrt_nonneg _)
          _ = √(cf.lam s) := one_mul _
          _ ≤ lv.Q ^ (1500 : ℝ) := hsq
      linarith
    have hBdiff : |cf.Bhat s - cf.B s| ≤ lv.Q ^ (-P_lfe) :=
      (hok.Bhat_close s hs0).trans ((hBclose lv hL_B hlv).trans
        (Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith [le_max_left P_lfe 1])))
    have hBdiff1 : |cf.Bhat s - cf.B s| ≤ 1 := by
      have h1 : lv.Q ^ (-max P_lfe 1) ≤ lv.Q ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith [le_max_right P_lfe 1])
      have h2 : lv.Q ^ (-(1 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg hQpos.le, Real.rpow_one]; exact inv_le_one_of_one_le₀ hQ1
      exact (hok.Bhat_close s hs0).trans ((hBclose lv hL_B hlv).trans (h1.trans h2))
    have hBhat_hi : |cf.Bhat s| ≤ lv.Q ^ (2000 : ℝ) := by
      have := abs_sub_abs_le_abs_sub (cf.Bhat s) (cf.B s); linarith
    exact ⟨hT.near.trans hlam_lo, hlam_hi', hBhat_hi, by linarith, hBdiff⟩
  obtain ⟨pt0, hcsm, hcr0, hok0, hlin0⟩ :=
    hLfe lv lamf 1 cf none (fun _ _ => 0) (fun _ _ => 0) hL_lfe hlv hT.near hT.lt le_rfl hok
      (fun _ _ => ⟨fun _ => rfl, cmLe_zero (Real.rpow_pos_of_pos hQpos _).le⟩)
      (fun _ _ => ⟨fun _ => rfl, by
        refine ⟨contDiff_const, fun i _ _ => ?_⟩
        cases i with
        | zero => simp [(Real.rpow_pos_of_pos hQpos _).le]
        | succ k => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]; positivity⟩)
      (fun s hs => (hbd s hs).2.2.2.2) trivial
      (fun _ => ⟨aestronglyMeasurable_const, aestronglyMeasurable_const⟩)
  have hhalf : lv.Q ^ (-(max Pm_e 1 + 1)) ≤ lv.Q ^ (-Pm_e) / 2 := by
    have h1 : lv.Q ^ (-(max Pm_e 1 + 1)) ≤ lv.Q ^ (-Pm_e - 1) :=
      Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith [le_max_left Pm_e 1])
    have h2 : lv.Q ^ (-Pm_e - 1) = lv.Q ^ (-Pm_e) / lv.Q := by
      rw [sub_eq_add_neg, Real.rpow_add hQpos, Real.rpow_neg_one, div_eq_mul_inv]
    calc lv.Q ^ (-(max Pm_e 1 + 1)) ≤ lv.Q ^ (-Pm_e) / lv.Q := h2 ▸ h1
      _ ≤ lv.Q ^ (-Pm_e) / 2 := div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hQpos _).le (by norm_num) hQ2
  have hok_half : pt0.OK 1 S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm_e) / 2) :=
    ⟨fun s hs => ⟨(hok0.csm_bd s hs).1, cmLe_mono_C hhalf (hok0.csm_bd s hs).2⟩,
     fun s hs => ⟨(hok0.cr_bd s hs).per, (hok0.cr_bd s hs).c1,
       hmLe_mono_C' hS.strip (Real.rpow_pos_of_pos hQpos _).le hhalf (hok0.cr_bd s hs).bound⟩,
     hok0.R_lin,
     fun s hs i hi f A hf hc hA => by
       obtain ⟨hp, hco, hhm⟩ := hok0.R_bd s hs i hi f A hf hc hA
       refine ⟨hp, hco, HmLe_mono_sq ?_ hhm⟩
       rw [mul_pow, mul_pow]
       exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.rpow_pos_of_pos hQpos _).le hhalf 2) (sq_nonneg A),
     hok0.meas⟩
  exact ⟨hs0_lt_se, hse_neg, hlam_cont.mono hsub, hok.Bhat_cont.mono hsub, hok.B_cont.mono hsub,
    fun s hs => ⟨(hbd s hs).1, (hbd s hs).2.1, (hbd s hs).2.2.1, (hbd s hs).2.2.2.1⟩,
    pt0, fun s _ p _ => hcsm s p, hcr0, hok_half, hlin0⟩

/-- Perturbation `cr` for Step 1 (`𝓘`, `Z = 0, Φ = 0, k = none`). -/
private def earlyCr (ϱ : GevreyBump) {P : Profile} {m : ℕ} (lv : Level) (lamf α₀ : ℝ)
    (cf : Coeffs) (w : C(Icc (0 : ℝ) 1, CylHmSub 1 P (m - 1))) : ℝ → ℝ × ℝ → ℝ :=
  fun s => maskE P (transportCoeff ϱ none P (cf.lam s) (cf.Bhat s) (fun _ => 0) (fun _ => 0)
    (decodeEarly lv lamf α₀ cf.s0 w s))

/-- Full perturbation `pt` for Step 1 (`𝓘`, restricted to `P.E`). -/
private def earlyPt (ϱ : GevreyBump) {P : Profile} {m : ℕ} (lv : Level) (lamf α₀ : ℝ)
    (cf : Coeffs) (pt0 : EarlyPert) (w : C(Icc (0 : ℝ) 1, CylHmSub 1 P (m - 1))) : EarlyPert :=
  restrictEarlyPertE P ⟨pt0.csm, earlyCr ϱ lv lamf α₀ cf w, pt0.R⟩

/-- Quadratic source `F` for Step 1 (`𝓘`, masked to `Icc cf.s0 se × P.E`). -/
private def earlyF (ϱ : GevreyBump) {P : Profile} {m : ℕ} (lv : Level) (lamf α₀ : ℝ)
    (cf : Coeffs) (w : C(Icc (0 : ℝ) 1, CylHmSub 1 P (m - 1))) : ℝ → ℝ × ℝ → ℝ :=
  fun s => if s ∈ Icc cf.s0 (lv.se lamf) then
    maskE P (quadQ ϱ none P (cf.lam s) (cf.Bhat s) (fun _ => 0) (fun _ => 0)
      (decodeEarly lv lamf α₀ cf.s0 w s))
  else fun _ => 0

private lemma timeI_mem_Icc' {s0 se τ : ℝ} (hle : s0 ≤ se) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    timeI s0 se τ ∈ Icc s0 se := by
  unfold timeI; exact ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩

private lemma fieldCmLe_zero_rpow {m : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    FieldCmLe (m + 2) (fun _ : ℝ × ℝ => (0 : ℝ × ℝ)) B := by
  refine ⟨contDiff_const, fun i _ _ => ?_⟩
  cases i with
  | zero => simp [hB]
  | succ k => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]; exact hB

/-- Helper 1 for Step 1: admissibility of `earlyPt` and `earlyF` for any `w` in the `H^m` ball. -/
private lemma early_ptF_ok (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) {m : ℕ} (hm : 8 ≤ m)
    {lv : Level} {lamf α₀ lam₀ Pm_e Pq Cq b_I C_sob3 C_sob1 ε_sm : ℝ}
    (hα₀ : 0 ≤ α₀) (hLpos : 0 < lv.L) (hh_pos : 0 < lv.h lamf) (hQ2 : 2 ≤ lv.Q)
    (hlam0_pos : 0 < lam₀) (hbI_pos : 0 < b_I)
    (hbI_Pq : b_I ≤ lv.Q ^ (-Pq)) (hQbI_Pm : lv.Q ^ Cq * b_I ≤ lv.Q ^ (-Pm_e))
    (hCsob3_bI : C_sob3 * b_I ≤ ε_sm / (2 * (lv.Q ^ (3000 : ℝ)) ^ 3))
    (hSob3 : ∀ (N : ℕ) (f : ℝ × ℝ → ℝ) (A : ℝ), 1 ≤ N → 0 ≤ A → HmLe (N : ℝ) P (3 + 2) f A →
      CmLe P 3 (sobolevRep N P f) (C_sob3 * A))
    (hSob1 : ∀ (N : ℕ) (f : ℝ × ℝ → ℝ) (A : ℝ), 1 ≤ N → 0 ≤ A → HmLe (N : ℝ) P (1 + 2) f A →
      CmLe P 1 (sobolevRep N P f) (C_sob1 * A))
    {dq : ℝ}
    (hQL : ∀ (Q : ℝ) (N : ℕ) (lam Bhat : ℝ) (k : Option ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → ℝ),
      2 ≤ Q → 1 ≤ N → lam₀ ≤ lam → lam ≤ Q ^ (3000 : ℝ) → |Bhat| ≤ Q ^ (2000 : ℝ) →
      KindOK dq k → PerX N Φ → FieldCmLe (m + 2) Φ (Q ^ (-Pq)) →
      PerX N Z → CmLe P (m + 2) Z (Q ^ (-Pq)) →
      (∀ (f : ℝ × ℝ → ℝ) (η : ℝ), 0 ≤ η → η ≤ Q ^ (-Pq) → HmGraph N P m f η →
        HmLe N P m (transportCoeff ϱ k P lam Bhat Φ Z f) (Q ^ Cq * η) ∧
        HmLe N P m (quadQ ϱ k P lam Bhat Φ Z f) (Q ^ Cq * η ^ 2)) ∧
      (∀ (f g : ℝ × ℝ → ℝ) (η ζ : ℝ), 0 ≤ η → η ≤ Q ^ (-Pq) → 0 ≤ ζ →
        HmGraph N P m f η → HmGraph N P m g η → HmLe N P (m - 1) (fun q => f q - g q) ζ →
        HmLe N P (m - 1) (fun q => transportCoeff ϱ k P lam Bhat Φ Z f q -
          transportCoeff ϱ k P lam Bhat Φ Z g q) (Q ^ Cq * ζ) ∧
        HmLe N P (m - 1) (fun q => quadQ ϱ k P lam Bhat Φ Z f q -
          quadQ ϱ k P lam Bhat Φ Z g q) (Q ^ Cq * η * ζ)))
    {ε_sp d_sp ε_tc d_tc ε_qq d_qq M_U1 : ℝ}
    (hεsm_sp : ε_sm ≤ ε_sp) (hεsm_tc : ε_sm ≤ ε_tc) (hεsm_qq : ε_sm ≤ ε_qq)
    (hU1_cm : CmLe P 1 (fun q => stripU P q.2) M_U1)
    (hSp : ∀ {N : ℕ} {k : Option ℝ} {lam lam_hi Bhat : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {Z u : ℝ × ℝ → ℝ},
      1 ≤ N → KindOK d_sp k → 0 < lam → 1 ≤ lam_hi → lam ≤ lam_hi →
      ContDiff ℝ 2 Φ → PerX (N : ℝ) Z → PerX (N : ℝ) u →
      CmLe P 3 Z (ε_sp / (2 * lam_hi ^ 3)) → ContDiffOn ℝ 1 u (univ ×ˢ P.E) →
      CmLe P 3 u (ε_sp / (2 * lam_hi ^ 3)) → ContDiffOn ℝ 1 (graphAZ ϱ k P lam Bhat Φ Z) (univ ×ˢ P.E) →
      ContinuousOn (transportCoeff ϱ k P lam Bhat Φ Z u) (univ ×ˢ P.E) ∧
      ContinuousOn (quadQ ϱ k P lam Bhat Φ Z u) (univ ×ˢ P.E))
    (hMeasTc : ∀ {N : ℕ} {k : Option ℝ} {a b lam_lo lam_hi M_u : ℝ}
      {lam Bhat : ℝ → ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Z u : ℝ → ℝ × ℝ → ℝ},
      1 ≤ N → KindOK d_tc k → 0 < lam_lo → 1 ≤ lam_hi → 0 ≤ M_u →
      ContinuousOn lam (Icc a b) → ContinuousOn Bhat (Icc a b) →
      (∀ s ∈ Icc a b, lam_lo ≤ lam s ∧ lam s ≤ lam_hi) →
      ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Φ x.1 x.2) (Icc a b ×ˢ univ) →
      ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Z x.1 x.2) (Icc a b ×ˢ (univ ×ˢ P.E)) →
      (∀ s ∈ Icc a b, CmLe P 3 (Z s) (ε_tc / (2 * lam_hi ^ 3))) →
      (∀ s ∈ Icc a b, HmGraph N P m (u s) M_u ∧ CmLe P 3 (u s) (ε_tc / (2 * lam_hi ^ 3))) →
      HmContOn N P (m - 1) (Icc a b) u →
      ∀ p : ℝ × ℝ, p.2 ∈ P.E →
        AEStronglyMeasurable (fun s => transportCoeff ϱ k P (lam s) (Bhat s) (Φ s) (Z s) (u s) p)
          (volume.restrict (Icc a b)))
    (hMeasQQ : ∀ {N : ℕ} {k : Option ℝ} {a b lam_lo lam_hi ε_pt : ℝ}
      {lam Bhat B : ℝ → ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Z u : ℝ → ℝ × ℝ → ℝ} {pt0 : EarlyPert} {M_u : ℝ},
      1 ≤ N → KindOK d_qq k → a ≤ b → 0 < lam_lo → 1 ≤ lam_hi → 0 ≤ ε_pt → 0 ≤ M_u →
      ContinuousOn lam (Icc a b) → ContinuousOn Bhat (Icc a b) → ContinuousOn B (Icc a b) →
      (∀ s ∈ Icc a b, lam_lo ≤ lam s ∧ lam s ≤ lam_hi) →
      ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Φ x.1 x.2) (Icc a b ×ˢ univ) →
      ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Z x.1 x.2) (Icc a b ×ˢ (univ ×ˢ P.E)) →
      ContinuousOn (fun x : ℝ × (ℝ × ℝ) => dx (Z x.1) x.2) (Icc a b ×ˢ (univ ×ˢ P.E)) →
      (∀ s ∈ Icc a b, CmLe P 3 (Z s) (ε_qq / (2 * lam_hi ^ 3))) →
      (∀ s ∈ Icc a b, HmGraph N P m (u s) M_u ∧ CmLe P 3 (u s) (ε_qq / (2 * lam_hi ^ 3))) →
      HmContOn N P (m - 1) (Icc a b) u → pt0.OK N P m (Icc a b) ε_pt →
      (∀ s ∈ Icc a b, ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), HmGraph N P (m - 1) f A → ∀ p : ℝ × ℝ, p.2 ∈ P.E →
        linF ϱ k P (lam s) (Bhat s) (Φ s) (Z s) f p =
          flatL ϱ P (lam s) (B s) f p - pt0.csm s p * dx f p + pt0.R s f p) →
      ∀ p : ℝ × ℝ, p.2 ∈ P.E →
        AEStronglyMeasurable (fun s => quadQ ϱ k P (lam s) (Bhat s) (Φ s) (Z s) (u s) p)
          (volume.restrict (Icc a b)))
    {cf : Coeffs} {pt0 : EarlyPert} {w : C(Icc (0 : ℝ) 1, CylHmSub 1 P (m - 1))}
    (hs0_lt_se : cf.s0 < lv.se lamf)
    (hlam_c : ContinuousOn cf.lam (Icc cf.s0 (lv.se lamf)))
    (hBhat_c : ContinuousOn cf.Bhat (Icc cf.s0 (lv.se lamf)))
    (hB_c : ContinuousOn cf.B (Icc cf.s0 (lv.se lamf)))
    (hcf_bd : ∀ s ∈ Icc cf.s0 (lv.se lamf),
      lam₀ ≤ cf.lam s ∧ cf.lam s ≤ lv.Q ^ (3000 : ℝ) ∧ |cf.Bhat s| ≤ lv.Q ^ (2000 : ℝ))
    (hpt0_ok : pt0.OK 1 P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm_e) / 2))
    (hlin0 : ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), HmGraph 1 P (m - 1) f A →
      ∀ p : ℝ × ℝ, p.2 ∈ P.E →
        linF ϱ none P (cf.lam s) (cf.Bhat s) (fun _ => 0) (fun _ => 0) f p =
          flatL ϱ P (cf.lam s) (cf.B s) f p - pt0.csm s p * dx f p + pt0.R s f p)
    (hw : ∀ τ : Icc (0 : ℝ) 1, HmLe (1 : ℝ) P m (cylHmRep (w τ)) b_I) :
    (earlyPt ϱ lv lamf α₀ cf pt0 w).OK 1 P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm_e)) ∧
    Src 1 P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (earlyF ϱ lv lamf α₀ cf w) ∧
    WHmLe 1 P m (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (earlyF ϱ lv lamf α₀ cf w)
      (lv.Q ^ Cq * b_I ^ 2) := by
  have hQpos : 0 < lv.Q := by linarith
  have hQ1 : 1 ≤ lv.Q := by linarith
  have hQ3000_ge1 : (1 : ℝ) ≤ lv.Q ^ (3000 : ℝ) := Real.one_le_rpow hQ1 (by norm_num)
  have hω_pos : ∀ s : ℝ, 0 < lv.omega lamf α₀ s := fun _ => exp_pos _
  have hω_le1 : ∀ s ≤ lv.se lamf, lv.omega lamf α₀ s ≤ 1 :=
    fun s hs => (lv.omega_bounds lamf α₀ s hα₀ hLpos.le hh_pos.le hs).2
  have hgw_hc : HmContOn 1 P (m - 1) (Icc cf.s0 (lv.se lamf)) (decodeEarly lv lamf α₀ cf.s0 w) :=
    decodeEarly_hmContOn le_rfl hP (by omega) lv lamf α₀ cf.s0 w
  have hcr_bd : ∀ s ∈ Icc cf.s0 (lv.se lamf),
      HmGraph 1 P m (earlyCr ϱ lv lamf α₀ cf w s) (lv.Q ^ (-Pm_e)) ∧
      HmLe 1 P m (earlyF ϱ lv lamf α₀ cf w s) (lv.Q ^ Cq * b_I ^ 2 * lv.omega lamf α₀ s) ∧
      PerX 1 (earlyF ϱ lv lamf α₀ cf w s) ∧ ContinuousOn (earlyF ϱ lv lamf α₀ cf w s) (univ ×ˢ P.E) := by
    intro s hs
    obtain ⟨hlo, hhi, hBhat⟩ := hcf_bd s hs
    obtain ⟨hg_ω, hg_b, hg_cm3⟩ := decodeEarly_slice_bounds hP hm hSob3 hSob1 hα₀ hLpos hh_pos hbI_pos hw hs
    have hωb_le : lv.omega lamf α₀ s * b_I ≤ b_I := mul_le_of_le_one_left hbI_pos.le (hω_le1 s hs.2)
    have hωb_nn : 0 ≤ lv.omega lamf α₀ s * b_I := mul_nonneg (hω_pos s).le hbI_pos.le
    have hqb := (hQL lv.Q 1 (cf.lam s) (cf.Bhat s) none (fun _ => 0) (fun _ => 0)
      hQ2 le_rfl hlo hhi hBhat trivial
      (fun _ => rfl) (fieldCmLe_zero_rpow (Real.rpow_pos_of_pos hQpos _).le)
      (fun _ => rfl) (cmLe_zero (Real.rpow_pos_of_pos hQpos _).le)).1
      (decodeEarly lv lamf α₀ cf.s0 w s) (lv.omega lamf α₀ s * b_I) hωb_nn (hωb_le.trans hbI_Pq) hg_ω
    have htc_hm : HmLe 1 P m (transportCoeff ϱ none P (cf.lam s) (cf.Bhat s) (fun _ => 0) (fun _ => 0)
        (decodeEarly lv lamf α₀ cf.s0 w s)) (lv.Q ^ (-Pm_e)) :=
      hmLe_mono_C' hP (mul_nonneg (Real.rpow_pos_of_pos hQpos Cq).le hωb_nn)
        ((mul_le_mul_of_nonneg_left hωb_le (Real.rpow_pos_of_pos hQpos Cq).le).trans hQbI_Pm) hqb.1
    have hqq_hm : HmLe 1 P m (quadQ ϱ none P (cf.lam s) (cf.Bhat s) (fun _ => 0) (fun _ => 0)
        (decodeEarly lv lamf α₀ cf.s0 w s)) (lv.Q ^ Cq * b_I ^ 2 * lv.omega lamf α₀ s) := by
      have hω2 : lv.omega lamf α₀ s ^ 2 ≤ lv.omega lamf α₀ s := by
        rw [sq]; exact mul_le_of_le_one_left (hω_pos s).le (hω_le1 s hs.2)
      have h1 : lv.Q ^ Cq * (lv.omega lamf α₀ s * b_I) ^ 2 ≤ lv.Q ^ Cq * b_I ^ 2 * lv.omega lamf α₀ s := by
        calc lv.Q ^ Cq * (lv.omega lamf α₀ s * b_I) ^ 2 = lv.Q ^ Cq * b_I ^ 2 * lv.omega lamf α₀ s ^ 2 := by ring
          _ ≤ lv.Q ^ Cq * b_I ^ 2 * lv.omega lamf α₀ s :=
            mul_le_mul_of_nonneg_left hω2 (mul_nonneg (Real.rpow_pos_of_pos hQpos Cq).le (sq_nonneg b_I))
      exact hmLe_mono_C' hP (mul_nonneg (Real.rpow_pos_of_pos hQpos Cq).le (sq_nonneg _)) h1 hqb.2
    have htc_per := transportCoeff_perX_spatial ϱ none P (lam := cf.lam s) (Bhat := cf.Bhat s)
      (Φ := fun _ => 0) (Z := fun _ => 0) (fun _ => rfl) (fun _ => rfl) hg_b.per
    have hqq_per := quadQ_perX_spatial ϱ none P (lam := cf.lam s) (Bhat := cf.Bhat s)
      (Φ := fun _ => 0) (Z := fun _ => 0) (fun _ => rfl) (fun _ => rfl) hg_b.per
    have hAZ0_eq : ∀ q : ℝ × ℝ, graphAZ ϱ none P (cf.lam s) (cf.Bhat s) (fun _ => 0) (fun _ => 0) q =
        stripU P q.2 + cf.Bhat s * q.2 := fun q => by
      have hth : physScalar P (cf.lam s) (fun _ => 0) = fun v => P.b v.2 := by
        ext v; exact graphScalar_flat P hP (cf.lam s * v.1, v.2)
      dsimp only [graphAZ, graphA, selfVel, fullVel]
      rw [hth, add_zero, (fullVel_flat ϱ P hP _).limUnder_eq]; simp
    have hAZ0_c1 : ContDiffOn ℝ 1 (graphAZ ϱ none P (cf.lam s) (cf.Bhat s) (fun _ => 0) (fun _ => 0)) (univ ×ˢ P.E) :=
      (hU1_cm.1.add (contDiffOn_const.mul contDiffOn_snd)).congr fun q _ => hAZ0_eq q
    have hεsp_nn : 0 ≤ ε_sp / (2 * (lv.Q ^ (3000 : ℝ)) ^ 3) := by
      have h1 : 0 ≤ C_sob3 * b_I := cmLe_nonneg hP hg_cm3
      exact h1.trans (hCsob3_bI.trans (div_le_div_of_nonneg_right hεsm_sp (by positivity)))
    have hsp_pair := hSp (N := 1) (k := none) (lam := cf.lam s) (lam_hi := lv.Q ^ (3000 : ℝ))
      (Bhat := cf.Bhat s) (Φ := fun _ => 0) (Z := fun _ => 0) (u := decodeEarly lv lamf α₀ cf.s0 w s)
      le_rfl trivial (lt_of_lt_of_le hlam0_pos hlo) hQ3000_ge1 hhi contDiff_const (fun _ => rfl) hg_b.per
      (cmLe_zero hεsp_nn) hg_b.c1
      (cmLe_mono_C (hCsob3_bI.trans (div_le_div_of_nonneg_right hεsm_sp (by positivity))) hg_cm3) hAZ0_c1
    refine ⟨maskE_hmGraph_of_continuousOn le_rfl hP (by omega) (Real.rpow_pos_of_pos hQpos _).le htc_per hsp_pair.1 htc_hm,
      by dsimp only [earlyF]; simp only [hs, ↓reduceIte]; exact maskE_hmLe hqq_hm,
      by dsimp only [earlyF]; simp only [hs, ↓reduceIte]; exact maskE_perX hqq_per,
      by dsimp only [earlyF]; simp only [hs, ↓reduceIte]; exact hsp_pair.2.congr fun q hq => maskE_eq_of_mem hq.2⟩
  have hcr_meas : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      AEStronglyMeasurable (fun s => earlyCr ϱ lv lamf α₀ cf w s p) (volume.restrict (Icc cf.s0 (lv.se lamf))) := fun p hp => by
    have hεtc_nn : 0 ≤ ε_tc / (2 * (lv.Q ^ (3000 : ℝ)) ^ 3) := by
      have hs0 : cf.s0 ∈ Icc cf.s0 (lv.se lamf) := ⟨le_rfl, hs0_lt_se.le⟩
      have h1 := cmLe_nonneg hP (decodeEarly_slice_bounds hP hm hSob3 hSob1 hα₀ hLpos hh_pos hbI_pos hw hs0).2.2
      exact h1.trans (hCsob3_bI.trans (div_le_div_of_nonneg_right hεsm_tc (by positivity)))
    have hm_tc := hMeasTc (N := 1) (k := none) (a := cf.s0) (b := lv.se lamf)
      (lam_lo := lam₀) (lam_hi := lv.Q ^ (3000 : ℝ)) (M_u := b_I)
      (lam := cf.lam) (Bhat := cf.Bhat) (Φ := fun _ _ => 0) (Z := fun _ _ => 0) (u := decodeEarly lv lamf α₀ cf.s0 w)
      le_rfl trivial hlam0_pos hQ3000_ge1 hbI_pos.le hlam_c hBhat_c
      (fun s hs => ⟨(hcf_bd s hs).1, (hcf_bd s hs).2.1⟩) continuousOn_const continuousOn_const
      (fun _ _ => cmLe_zero hεtc_nn)
      (fun s hs => ⟨(decodeEarly_slice_bounds hP hm hSob3 hSob1 hα₀ hLpos hh_pos hbI_pos hw hs).2.1,
        cmLe_mono_C (hCsob3_bI.trans (div_le_div_of_nonneg_right hεsm_tc (by positivity)))
          (decodeEarly_slice_bounds hP hm hSob3 hSob1 hα₀ hLpos hh_pos hbI_pos hw hs).2.2⟩)
      hgw_hc p hp
    exact hm_tc.congr (Eventually.of_forall fun s => (maskE_eq_of_mem hp).symm)
  have hF_meas : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      AEStronglyMeasurable (fun s => earlyF ϱ lv lamf α₀ cf w s p) (volume.restrict (Icc cf.s0 (lv.se lamf))) := fun p hp => by
    have hεqq_nn : 0 ≤ ε_qq / (2 * (lv.Q ^ (3000 : ℝ)) ^ 3) := by
      have hs0 : cf.s0 ∈ Icc cf.s0 (lv.se lamf) := ⟨le_rfl, hs0_lt_se.le⟩
      have h1 := cmLe_nonneg hP (decodeEarly_slice_bounds hP hm hSob3 hSob1 hα₀ hLpos hh_pos hbI_pos hw hs0).2.2
      exact h1.trans (hCsob3_bI.trans (div_le_div_of_nonneg_right hεsm_qq (by positivity)))
    have hdx0 : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => dx (fun _ => (0 : ℝ)) x.2)
        (Icc cf.s0 (lv.se lamf) ×ˢ (univ ×ˢ P.E)) := by
      have : (fun x : ℝ × (ℝ × ℝ) => dx (fun _ => (0 : ℝ)) x.2) = fun _ => 0 := by ext x; simp [dx]
      rw [this]; exact continuousOn_const
    have hm_qq := hMeasQQ (N := 1) (k := none) (a := cf.s0) (b := lv.se lamf)
      (lam_lo := lam₀) (lam_hi := lv.Q ^ (3000 : ℝ)) (ε_pt := lv.Q ^ (-Pm_e) / 2)
      (lam := cf.lam) (Bhat := cf.Bhat) (B := cf.B) (Φ := fun _ _ => 0) (Z := fun _ _ => 0)
      (u := decodeEarly lv lamf α₀ cf.s0 w) (pt0 := pt0) (M_u := b_I)
      le_rfl trivial hs0_lt_se.le hlam0_pos hQ3000_ge1
      (div_nonneg (Real.rpow_pos_of_pos hQpos _).le (by norm_num)) hbI_pos.le
      hlam_c hBhat_c hB_c (fun s hs => ⟨(hcf_bd s hs).1, (hcf_bd s hs).2.1⟩)
      continuousOn_const continuousOn_const hdx0 (fun _ _ => cmLe_zero hεqq_nn)
      (fun s hs => ⟨(decodeEarly_slice_bounds hP hm hSob3 hSob1 hα₀ hLpos hh_pos hbI_pos hw hs).2.1,
        cmLe_mono_C (hCsob3_bI.trans (div_le_div_of_nonneg_right hεsm_qq (by positivity)))
          (decodeEarly_slice_bounds hP hm hSob3 hSob1 hα₀ hLpos hh_pos hbI_pos hw hs).2.2⟩)
      hgw_hc hpt0_ok hlin0 p hp
    exact hm_qq.congr (ae_restrict_of_forall_mem measurableSet_Icc fun s hs => by
      dsimp only [earlyF]; simp only [hs, ↓reduceIte]; exact (maskE_eq_of_mem hp).symm)
  have hpt_raw_ok : (⟨pt0.csm, earlyCr ϱ lv lamf α₀ cf w, pt0.R⟩ : EarlyPert).OK 1 P m
      (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm_e)) := by
    have hhalf_le : lv.Q ^ (-Pm_e) / 2 ≤ lv.Q ^ (-Pm_e) := half_le_self (Real.rpow_pos_of_pos hQpos (-Pm_e)).le
    refine ⟨fun s hs => ⟨(hpt0_ok.csm_bd s hs).1, cmLe_mono_C hhalf_le (hpt0_ok.csm_bd s hs).2⟩,
      fun s hs => (hcr_bd s hs).1, hpt0_ok.R_lin,
      fun s hs i hi f A hf hc hA => by
        obtain ⟨hp, hco, hhm⟩ := hpt0_ok.R_bd s hs i hi f A hf hc hA
        refine ⟨hp, hco, HmLe_mono_sq ?_ hhm⟩
        rw [mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hhalf_le 2) (sq_nonneg A),
      fun p hp => ⟨(hpt0_ok.meas p hp).1, hcr_meas p hp, (hpt0_ok.meas p hp).2.2⟩⟩
  exact ⟨restrictEarlyPertE_ok le_rfl hP hpt_raw_ok,
    ⟨fun s hs => (hcr_bd s hs).2.2.1, fun s hs => (hcr_bd s hs).2.2.2, hF_meas,
      ⟨lv.Q ^ Cq * b_I ^ 2, WHmLe_mono_m (Nat.sub_le m 1) (fun s hs => (hcr_bd s hs).2.1)⟩⟩,
    fun s hs => (hcr_bd s hs).2.1⟩

/-- Helper 2 for Step 1: `ΔF` admissibility and weighted `H^{m-1}` bound for the `1/2`-contraction. -/
private lemma early_contr_ΔF (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) {m : ℕ} (hm : 8 ≤ m)
    {lv : Level} {lamf α₀ lam₀ Pm_e Pq Cq b_I C_mul C_sob1 : ℝ}
    (hα₀ : 0 ≤ α₀) (hLpos : 0 < lv.L) (hh_pos : 0 < lv.h lamf) (hQ2 : 2 ≤ lv.Q)
    (hbI_pos : 0 < b_I) (hCmul_pos : 0 < C_mul) (hbI_Pq : b_I ≤ lv.Q ^ (-Pq))
    (hMulHm : ∀ {f g : ℝ × ℝ → ℝ} {A B : ℝ}, 0 ≤ A → 0 ≤ B →
      HmLe 1 P (m - 1) f A → HmLe 1 P (m - 1) g B → HmLe 1 P (m - 1) (fun q => f q * g q) (C_mul * A * B))
    (hSob1 : ∀ (N : ℕ) (f : ℝ × ℝ → ℝ) (A : ℝ), 1 ≤ N → 0 ≤ A → HmLe (N : ℝ) P (1 + 2) f A →
      CmLe P 1 (sobolevRep N P f) (C_sob1 * A))
    {dq : ℝ}
    (hQL_diff : ∀ (Q : ℝ) (N : ℕ) (lam Bhat : ℝ) (k : Option ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → ℝ),
      2 ≤ Q → 1 ≤ N → lam₀ ≤ lam → lam ≤ Q ^ (3000 : ℝ) → |Bhat| ≤ Q ^ (2000 : ℝ) →
      KindOK dq k → PerX N Φ → FieldCmLe (m + 2) Φ (Q ^ (-Pq)) →
      PerX N Z → CmLe P (m + 2) Z (Q ^ (-Pq)) →
      ∀ (f g : ℝ × ℝ → ℝ) (η ζ : ℝ), 0 ≤ η → η ≤ Q ^ (-Pq) → 0 ≤ ζ →
        HmGraph N P m f η → HmGraph N P m g η → HmLe N P (m - 1) (fun q => f q - g q) ζ →
        HmLe N P (m - 1) (fun q => transportCoeff ϱ k P lam Bhat Φ Z f q -
          transportCoeff ϱ k P lam Bhat Φ Z g q) (Q ^ Cq * ζ) ∧
        HmLe N P (m - 1) (fun q => quadQ ϱ k P lam Bhat Φ Z f q -
          quadQ ϱ k P lam Bhat Φ Z g q) (Q ^ Cq * η * ζ))
    {cf : Coeffs} {pt0 : EarlyPert} {u v : C(Icc (0 : ℝ) 1, CylHmSub 1 P (m - 1))}
    {vv : ℝ → ℝ × ℝ → ℝ}
    (hcf_bd : ∀ s ∈ Icc cf.s0 (lv.se lamf),
      lam₀ ≤ cf.lam s ∧ cf.lam s ≤ lv.Q ^ (3000 : ℝ) ∧ |cf.Bhat s| ≤ lv.Q ^ (2000 : ℝ))
    (hgu_b : ∀ s ∈ Icc cf.s0 (lv.se lamf), HmGraph 1 P m (decodeEarly lv lamf α₀ cf.s0 u s) b_I)
    (hgv_b : ∀ s ∈ Icc cf.s0 (lv.se lamf), HmGraph 1 P m (decodeEarly lv lamf α₀ cf.s0 v s) b_I)
    (hpt_u : (earlyPt ϱ lv lamf α₀ cf pt0 u).OK 1 P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm_e)))
    (hpt_v : (earlyPt ϱ lv lamf α₀ cf pt0 v).OK 1 P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm_e)))
    (hFu_src : Src 1 P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (earlyF ϱ lv lamf α₀ cf u))
    (hFv_src : Src 1 P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (earlyF ϱ lv lamf α₀ cf v))
    (hv_src : Src 1 P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) vv)
    (hv_hc : HmContOn 1 P (m - 1) (Icc cf.s0 (lv.se lamf)) vv)
    (hv_whm : WHmLe 1 P m (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) vv b_I) :
    let ΔF : ℝ → ℝ × ℝ → ℝ := fun s p =>
      (earlyF ϱ lv lamf α₀ cf u s p - earlyF ϱ lv lamf α₀ cf v s p) -
        ((earlyPt ϱ lv lamf α₀ cf pt0 u).cr s p - (earlyPt ϱ lv lamf α₀ cf pt0 v).cr s p) * dx (vv s) p
    Src 1 P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) ΔF ∧
    WHmLe 1 P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) ΔF
      ((1 + C_mul) * lv.Q ^ Cq * b_I * ‖u - v‖) := by
  have hQpos : 0 < lv.Q := by linarith
  have hω_pos : ∀ s : ℝ, 0 < lv.omega lamf α₀ s := fun _ => exp_pos _
  have hω_le1 : ∀ s ≤ lv.se lamf, lv.omega lamf α₀ s ≤ 1 :=
    fun s hs => (lv.omega_bounds lamf α₀ s hα₀ hLpos.le hh_pos.le hs).2
  set ζ : ℝ := ‖u - v‖
  have hζ_nn : 0 ≤ ζ := norm_nonneg _
  dsimp only
  let ΔF : ℝ → ℝ × ℝ → ℝ := fun s p =>
    (earlyF ϱ lv lamf α₀ cf u s p - earlyF ϱ lv lamf α₀ cf v s p) -
      ((earlyPt ϱ lv lamf α₀ cf pt0 u).cr s p - (earlyPt ϱ lv lamf α₀ cf pt0 v).cr s p) * dx (vv s) p
  have hv_c1 : ∀ s ∈ Icc cf.s0 (lv.se lamf), ContDiffOn ℝ 1 (vv s) (univ ×ˢ P.E) ∧ HmLe 1 P m (vv s) b_I := fun s hs => by
    have hv_b : HmLe 1 P m (vv s) b_I :=
      hmLe_mono_C' hP (mul_nonneg hbI_pos.le (hω_pos s).le)
        (mul_le_of_le_one_right hbI_pos.le (hω_le1 s hs.2)) (hv_whm s hs)
    have hs1 := hSob1 1 (vv s) b_I le_rfl hbI_pos.le (HmLe_mono_m (by omega : 3 ≤ m) hv_b)
    have heq := sobolevRep_eq_of_continuousOn le_rfl hP hbI_pos.le (hv_src.per s hs) (hv_src.cont s hs)
      (HmLe_mono_m (by omega : 2 ≤ m) hv_b)
    exact ⟨hs1.1.congr heq.symm, hv_b⟩
  have hΔF_whm : WHmLe 1 P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) ΔF
      ((1 + C_mul) * lv.Q ^ Cq * b_I * ζ) := by
    intro s hs
    obtain ⟨hlo, hhi, hBhat⟩ := hcf_bd s hs
    let τ : Icc (0 : ℝ) 1 := ⟨clamp01 ((s - cf.s0) / (lv.se lamf - cf.s0)), clamp01_mem _⟩
    have hguv_hm : HmLe 1 P (m - 1) (fun p => decodeEarly lv lamf α₀ cf.s0 u s p -
        decodeEarly lv lamf α₀ cf.s0 v s p) (lv.omega lamf α₀ s * ζ) := by
      have h1 : HmLe 1 P (m - 1) (fun p => cylHmRep (u τ) p - cylHmRep (v τ) p) ζ :=
        hmLe_mono_C' hP (norm_nonneg _) (ContinuousMap.norm_coe_le_norm (u - v) τ)
          (cylHmRep_hmLe_sub le_rfl hP (by omega) (u τ) (v τ))
      have h2 := HmLe_smul (lv.omega lamf α₀ s) h1
      rw [abs_of_pos (hω_pos s)] at h2
      exact HmLe_congr_E (fun p _ => by dsimp only [decodeEarly]; ring) h2
    have hωζ_nn : 0 ≤ lv.omega lamf α₀ s * ζ := mul_nonneg (hω_pos s).le hζ_nn
    have hqd := hQL_diff lv.Q 1 (cf.lam s) (cf.Bhat s) none (fun _ => 0) (fun _ => 0)
      hQ2 le_rfl hlo hhi hBhat trivial
      (fun _ => rfl) (fieldCmLe_zero_rpow (Real.rpow_pos_of_pos hQpos _).le)
      (fun _ => rfl) (cmLe_zero (Real.rpow_pos_of_pos hQpos _).le)
      (decodeEarly lv lamf α₀ cf.s0 u s) (decodeEarly lv lamf α₀ cf.s0 v s)
      b_I (lv.omega lamf α₀ s * ζ) hbI_pos.le hbI_Pq hωζ_nn (hgu_b s hs) (hgv_b s hs) hguv_hm
    have hdxv_hm : HmLe 1 P (m - 1) (dx (vv s)) b_I :=
      hmLe_dx hP zero_lt_one (by omega) (hv_src.per s hs) (hv_c1 s hs).1 (hv_c1 s hs).2
    have hcr_sub : HmLe 1 P (m - 1) (fun p => (earlyPt ϱ lv lamf α₀ cf pt0 u).cr s p -
        (earlyPt ϱ lv lamf α₀ cf pt0 v).cr s p) (lv.Q ^ Cq * (lv.omega lamf α₀ s * ζ)) := by
      simp only [Nat.cast_one] at hqd
      exact HmLe_congr_E (fun p hp => by
        dsimp only [earlyPt, restrictEarlyPertE, earlyCr]
        simp only [hp, ↓reduceIte, maskE_eq_of_mem hp]) hqd.1
    have hQωζ_nn : 0 ≤ lv.Q ^ Cq * (lv.omega lamf α₀ s * ζ) := mul_nonneg (Real.rpow_pos_of_pos hQpos Cq).le hωζ_nn
    have hterm2 := hMulHm hQωζ_nn hbI_pos.le hcr_sub hdxv_hm
    have hterm1 : HmLe 1 P (m - 1) (fun p => earlyF ϱ lv lamf α₀ cf u s p - earlyF ϱ lv lamf α₀ cf v s p)
        (lv.Q ^ Cq * b_I * (lv.omega lamf α₀ s * ζ)) := by
      simp only [Nat.cast_one] at hqd
      exact HmLe_congr_E (fun p hp => by
        dsimp only [earlyF]; simp only [hs, ↓reduceIte, maskE_eq_of_mem hp]) hqd.2
    have hsub := HmLe_sub (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hQpos Cq).le hbI_pos.le) hωζ_nn)
      (mul_nonneg (mul_nonneg hCmul_pos.le hQωζ_nn) hbI_pos.le) hterm1 hterm2
    have hring : lv.Q ^ Cq * b_I * (lv.omega lamf α₀ s * ζ) +
        C_mul * (lv.Q ^ Cq * (lv.omega lamf α₀ s * ζ)) * b_I =
        (1 + C_mul) * lv.Q ^ Cq * b_I * ζ * lv.omega lamf α₀ s := by ring
    rwa [hring] at hsub
  have hv_dx_props : ∀ s ∈ Icc cf.s0 (lv.se lamf), PerX 1 (dx (vv s)) ∧
      ContinuousOn (dx (vv s)) (univ ×ˢ P.E) := fun s hs =>
    ⟨fun q => by
        dsimp only [dx]
        have hcomp : (fun x : ℝ => vv s (x + 2 * π * 1, q.2)) = fun x => vv s (x, q.2) :=
          funext fun x => hv_src.per s hs (x, q.2)
        have hder := deriv_comp_add_const (f := fun x => vv s (x, q.2)) (2 * π * 1) q.1
        rw [hcomp] at hder; exact hder.symm,
      (((contDiffOn_succ_iff_fderivWithin (n := 0) (uniqueDiffOn_univ_prod_E hP)).1 (hv_c1 s hs).1).2.2.continuousOn.clm_apply
        (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr fun q hq => by
        dsimp only [dx]
        have hfd := ((hv_c1 s hs).1.differentiableOn (by simp) q hq).hasFDerivWithinAt
        have hline : HasDerivWithinAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) univ q.1 :=
          ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)).hasDerivWithinAt
        have hc := hfd.comp_hasDerivWithinAt q.1 hline (fun x _ => Set.mem_prod.mpr ⟨trivial, hq.2⟩)
        rw [hasDerivWithinAt_univ] at hc; exact hc.deriv⟩
  have hv_dx_meas : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      AEStronglyMeasurable (fun s => dx (vv s) p) (volume.restrict (Icc cf.s0 (lv.se lamf))) := fun p hp => by
    have hjc := hmContOn_to_joint_cont_and_dx le_rfl hP (fun s hs => hv_src.per s hs)
      (fun s hs => hv_src.cont s hs)
      (fun s hs => ⟨b_I, hbI_pos.le, HmLe_mono_m (by omega : 3 ≤ m) (hv_c1 s hs).2⟩)
      (HmContOn_mono_m (by omega : 3 ≤ m - 1) hv_hc)
    exact (hjc.2.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs => ⟨hs, ⟨trivial, hp⟩⟩).aestronglyMeasurable measurableSet_Icc
  refine ⟨⟨fun s hs p => by
      have hdxp := (hv_dx_props s hs).1 p; simp only [Nat.cast_one] at hdxp ⊢
      have h1 := hFu_src.per s hs p; have h2 := hFv_src.per s hs p
      have h3 := (hpt_u.cr_bd s hs).per p; have h4 := (hpt_v.cr_bd s hs).per p
      simp only [Nat.cast_one] at h1 h2 h3 h4
      change earlyF ϱ lv lamf α₀ cf u s (p.1 + 2 * π * 1, p.2) - earlyF ϱ lv lamf α₀ cf v s (p.1 + 2 * π * 1, p.2) -
          ((earlyPt ϱ lv lamf α₀ cf pt0 u).cr s (p.1 + 2 * π * 1, p.2) -
            (earlyPt ϱ lv lamf α₀ cf pt0 v).cr s (p.1 + 2 * π * 1, p.2)) * dx (vv s) (p.1 + 2 * π * 1, p.2) =
        earlyF ϱ lv lamf α₀ cf u s p - earlyF ϱ lv lamf α₀ cf v s p -
          ((earlyPt ϱ lv lamf α₀ cf pt0 u).cr s p - (earlyPt ϱ lv lamf α₀ cf pt0 v).cr s p) * dx (vv s) p
      rw [h1, h2, h3, h4, hdxp],
    fun s hs => ((hFu_src.cont s hs).sub (hFv_src.cont s hs)).sub
      (((hpt_u.cr_bd s hs).c1.continuousOn.sub (hpt_v.cr_bd s hs).c1.continuousOn).mul (hv_dx_props s hs).2),
    fun p hp => ((hFu_src.meas p hp).sub (hFv_src.meas p hp)).sub
      (((hpt_u.meas p hp).2.1.sub (hpt_v.meas p hp).2.1).mul (hv_dx_meas p hp)),
    ⟨_, hΔF_whm⟩⟩, hΔF_whm⟩

/-- Helper 3 for Step 1: dividing a converging `UnifHmTendsto` sequence on `Icc 0 1` by `lv.omega`
yields convergence in `C(Icc 0 1, CylHmSub 1 P (m - 1))`. -/
private lemma early_contCyl_div_omega_tendsto {P : Profile} (hP : P.IsStrip) {m : ℕ}
    {lv : Level} {lamf α₀ b_I : ℝ} (hα₀ : 0 ≤ α₀) (hLpos : 0 < lv.L) (hh_pos : 0 < lv.h lamf)
    (hbI_pos : 0 < b_I) {s0n : ℕ → ℝ} {s0 : ℝ}
    (hs0_lt : s0 < lv.se lamf) (hs0n_lt : ∀ n, s0n n < lv.se lamf) (hs0_tend : Tendsto s0n atTop (𝓝 s0))
    {vn : ℕ → ℝ → ℝ × ℝ → ℝ} {v : ℝ → ℝ × ℝ → ℝ}
    (hvn_whm : ∀ n, WHmLe 1 P m (Icc (s0n n) (lv.se lamf)) (lv.omega lamf α₀) (vn n) b_I)
    (hv_whm : WHmLe 1 P m (Icc s0 (lv.se lamf)) (lv.omega lamf α₀) v b_I)
    (hv_tend : UnifHmTendsto 1 P (m - 1)
      (fun n τ => vn n (timeI (s0n n) (lv.se lamf) τ)) (fun τ => v (timeI s0 (lv.se lamf) τ)))
    {Tn : ℕ → C(Icc (0 : ℝ) 1, CylHmSub 1 P (m - 1))} {T : C(Icc (0 : ℝ) 1, CylHmSub 1 P (m - 1))}
    (hTn_eq : ∀ n (τ : Icc (0 : ℝ) 1), Tn n τ = cylHmOfFn 1 P (m - 1)
      (fun p => (lv.omega lamf α₀ (timeI (s0n n) (lv.se lamf) τ.1))⁻¹ * vn n (timeI (s0n n) (lv.se lamf) τ.1) p))
    (hT_eq : ∀ (τ : Icc (0 : ℝ) 1), T τ = cylHmOfFn 1 P (m - 1)
      (fun p => (lv.omega lamf α₀ (timeI s0 (lv.se lamf) τ.1))⁻¹ * v (timeI s0 (lv.se lamf) τ.1) p)) :
    Tendsto Tn atTop (𝓝 T) := by
  have hω_pos : ∀ s : ℝ, 0 < lv.omega lamf α₀ s := fun _ => exp_pos _
  have hω_le1 : ∀ s ≤ lv.se lamf, lv.omega lamf α₀ s ≤ 1 :=
    fun s hs => (lv.omega_bounds lamf α₀ s hα₀ hLpos.le hh_pos.le hs).2
  have hω_ge_exp : ∀ s ≤ lv.se lamf, exp (-(α₀ * lv.L)) ≤ lv.omega lamf α₀ s :=
    fun s hs => (lv.omega_bounds lamf α₀ s hα₀ hLpos.le hh_pos.le hs).1
  rw [contCyl_tendsto_iff]
  intro ε hε
  let Mω : ℝ := exp (α₀ * lv.L)
  have hMω_pos : 0 < Mω := exp_pos _
  have hinv_le : ∀ s ≤ lv.se lamf, (lv.omega lamf α₀ s)⁻¹ ≤ Mω := fun s hs => by
    have h1 := hω_ge_exp s hs; rw [Real.exp_neg] at h1
    have h2 := inv_anti₀ (inv_pos.2 hMω_pos) h1; rwa [inv_inv] at h2
  obtain ⟨n₁, hn₁⟩ := hv_tend (ε / (2 * Mω)) (by positivity)
  obtain ⟨n₂, hn₂⟩ := omega_timeI_unif_tendsto lv lamf α₀ hs0_lt hs0n_lt hs0_tend (ε / (2 * Mω ^ 2 * b_I)) (by positivity)
  refine ⟨max n₁ n₂, fun n hn τ => ?_⟩
  rw [hTn_eq n τ, hT_eq τ]
  have hle1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hle2 : n₂ ≤ n := (le_max_right _ _).trans hn
  have htn := timeI_mem_Icc' (hs0n_lt n).le τ.2
  have ht0 := timeI_mem_Icc' hs0_lt.le τ.2
  have h1 : HmLe 1 P (m - 1) (fun p => (lv.omega lamf α₀ (timeI (s0n n) (lv.se lamf) τ.1))⁻¹ *
      (vn n (timeI (s0n n) (lv.se lamf) τ.1) p - v (timeI s0 (lv.se lamf) τ.1) p)) (ε / 2) := by
    have hsc := HmLe_smul (lv.omega lamf α₀ (timeI (s0n n) (lv.se lamf) τ.1))⁻¹ (hn₁ n hle1 τ.1 τ.2)
    rw [abs_of_pos (inv_pos.2 (hω_pos _))] at hsc
    refine hmLe_mono_C' hP (mul_nonneg (inv_nonneg.2 (hω_pos _).le) (by positivity)) ?_ hsc
    calc (lv.omega lamf α₀ (timeI (s0n n) (lv.se lamf) τ.1))⁻¹ * (ε / (2 * Mω))
        ≤ Mω * (ε / (2 * Mω)) := mul_le_mul_of_nonneg_right (hinv_le _ htn.2) (by positivity)
      _ = ε / 2 := by field_simp [hMω_pos.ne']
  have h2 : HmLe 1 P (m - 1) (fun p => ((lv.omega lamf α₀ (timeI (s0n n) (lv.se lamf) τ.1))⁻¹ -
      (lv.omega lamf α₀ (timeI s0 (lv.se lamf) τ.1))⁻¹) * v (timeI s0 (lv.se lamf) τ.1) p) (ε / 2) := by
    have hv_b : HmLe 1 P (m - 1) (v (timeI s0 (lv.se lamf) τ.1)) b_I :=
      hmLe_mono_C' hP (mul_nonneg hbI_pos.le (hω_pos _).le)
        (mul_le_of_le_one_right hbI_pos.le (hω_le1 _ ht0.2))
        (HmLe_mono_m (Nat.sub_le m 1) (hv_whm _ ht0))
    have hsc := HmLe_smul ((lv.omega lamf α₀ (timeI (s0n n) (lv.se lamf) τ.1))⁻¹ -
        (lv.omega lamf α₀ (timeI s0 (lv.se lamf) τ.1))⁻¹) hv_b
    have hdiff_inv : |(lv.omega lamf α₀ (timeI (s0n n) (lv.se lamf) τ.1))⁻¹ -
        (lv.omega lamf α₀ (timeI s0 (lv.se lamf) τ.1))⁻¹| ≤ Mω ^ 2 *
        |lv.omega lamf α₀ (timeI (s0n n) (lv.se lamf) τ.1) - lv.omega lamf α₀ (timeI s0 (lv.se lamf) τ.1)| := by
      have hne1 : lv.omega lamf α₀ (timeI (s0n n) (lv.se lamf) τ.1) ≠ 0 := (hω_pos _).ne'
      have hne2 : lv.omega lamf α₀ (timeI s0 (lv.se lamf) τ.1) ≠ 0 := (hω_pos _).ne'
      have heq : (lv.omega lamf α₀ (timeI (s0n n) (lv.se lamf) τ.1))⁻¹ -
          (lv.omega lamf α₀ (timeI s0 (lv.se lamf) τ.1))⁻¹ =
          -(lv.omega lamf α₀ (timeI (s0n n) (lv.se lamf) τ.1) - lv.omega lamf α₀ (timeI s0 (lv.se lamf) τ.1)) *
            ((lv.omega lamf α₀ (timeI (s0n n) (lv.se lamf) τ.1))⁻¹ *
              (lv.omega lamf α₀ (timeI s0 (lv.se lamf) τ.1))⁻¹) := by field_simp; ring
      rw [heq, abs_mul, abs_neg, abs_mul, abs_of_pos (inv_pos.2 (hω_pos _)), abs_of_pos (inv_pos.2 (hω_pos _))]
      have hprod : (lv.omega lamf α₀ (timeI (s0n n) (lv.se lamf) τ.1))⁻¹ *
          (lv.omega lamf α₀ (timeI s0 (lv.se lamf) τ.1))⁻¹ ≤ Mω ^ 2 := by
        rw [sq]; exact mul_le_mul (hinv_le _ htn.2) (hinv_le _ ht0.2) (inv_nonneg.2 (hω_pos _).le) hMω_pos.le
      exact (mul_le_mul_of_nonneg_left hprod (abs_nonneg _)).trans_eq (mul_comm _ _)
    refine hmLe_mono_C' hP (by positivity) ?_ hsc
    calc |(lv.omega lamf α₀ (timeI (s0n n) (lv.se lamf) τ.1))⁻¹ -
            (lv.omega lamf α₀ (timeI s0 (lv.se lamf) τ.1))⁻¹| * b_I
        ≤ (Mω ^ 2 * |lv.omega lamf α₀ (timeI (s0n n) (lv.se lamf) τ.1) -
            lv.omega lamf α₀ (timeI s0 (lv.se lamf) τ.1)|) * b_I := mul_le_mul_of_nonneg_right hdiff_inv hbI_pos.le
      _ ≤ (Mω ^ 2 * (ε / (2 * Mω ^ 2 * b_I))) * b_I :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hn₂ n hle2 τ.1 τ.2) (sq_nonneg _)) hbI_pos.le
      _ = ε / 2 := by field_simp [hMω_pos.ne', hbI_pos.ne']
  have hadd := HmLe_add (by positivity) (by positivity) h1 h2
  rw [add_halves] at hadd
  have hsub_hm : HmLe 1 P (m - 1) (fun p =>
      (lv.omega lamf α₀ (timeI (s0n n) (lv.se lamf) τ.1))⁻¹ * vn n (timeI (s0n n) (lv.se lamf) τ.1) p -
      (lv.omega lamf α₀ (timeI s0 (lv.se lamf) τ.1))⁻¹ * v (timeI s0 (lv.se lamf) τ.1) p) ε :=
    HmLe_congr_E (fun p _ => by ring) hadd
  have hbn : HmLe 1 P (m - 1) (fun p => (lv.omega lamf α₀ (timeI (s0n n) (lv.se lamf) τ.1))⁻¹ *
      vn n (timeI (s0n n) (lv.se lamf) τ.1) p) b_I := by
    have h := HmLe_smul (lv.omega lamf α₀ (timeI (s0n n) (lv.se lamf) τ.1))⁻¹
      (HmLe_mono_m (Nat.sub_le m 1) (hvn_whm n _ htn))
    rwa [abs_of_pos (inv_pos.2 (hω_pos _)), mul_left_comm, inv_mul_cancel₀ (hω_pos _).ne', mul_one] at h
  have hb0 : HmLe 1 P (m - 1) (fun p => (lv.omega lamf α₀ (timeI s0 (lv.se lamf) τ.1))⁻¹ *
      v (timeI s0 (lv.se lamf) τ.1) p) b_I := by
    have h := HmLe_smul (lv.omega lamf α₀ (timeI s0 (lv.se lamf) τ.1))⁻¹
      (HmLe_mono_m (Nat.sub_le m 1) (hv_whm _ ht0))
    rwa [abs_of_pos (inv_pos.2 (hω_pos _)), mul_left_comm, inv_mul_cancel₀ (hω_pos _).ne', mul_one] at h
  exact cylHmOfFn_norm_sub_le le_rfl hP hbI_pos.le hbI_pos.le hε.le hbn hb0 hsub_hm

/-- **Step 1 of `SQG.pure_wave` (`sqg.tex` §11.4, lines 2198–2205):**
On `𝓘 = [cf.s0, lv.se lamf]` with `N = 1, 𝒜₊ = {1}`, produces the odd, `2π`-periodic mild
solution `ZpI cf` of the full graph equation with `‖ZpI cf‖_{ω, H^m; 𝓘} ≤ Q^{Cm_I} r_e`,
trace matching `‖ZpI cf s_e - r_e Z₁‖_{H^m} ≤ (L^{Cm_tr}/Q) r_e + Q^{Cm_tr} r_e²`, and
uniform `H^{m-1}` continuous dependence on `cf ∈ 𝒦`. -/
theorem pure_wave_early_part (hEA : EarlyAllFamilyType) (ϱ : GevreyBump)
    {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (cr Cr α₀ : ℝ) (hcr : 0 < cr) (hα₀ : 0 < α₀) (m : ℕ) (hm : 8 ≤ m) :
    ∃ Cm_I Cm_tr L₀ : ℝ, 0 < Cm_I ∧ 0 < Cm_tr ∧ 3 ≤ L₀ ∧
      ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (𝒦 : Set Coeffs),
        L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv →
        (∀ cf ∈ 𝒦, cf.OK cr Cr lv lamf) → Coeffs.Compact (lv.se lamf) 𝒦 →
        ∃ ZpI : Coeffs → ℝ → ℝ × ℝ → ℝ,
          (∀ cf ∈ 𝒦,
            (∀ s ∈ Icc cf.s0 (lv.se lamf),
              PerX 1 (ZpI cf s) ∧ OddGraph (ZpI cf s) ∧ ContinuousOn (ZpI cf s) (univ ×ˢ S.P.E)) ∧
            WHmLe 1 S.P m (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (ZpI cf)
              (lv.Q ^ Cm_I * lv.r lamf (lv.se lamf)) ∧
            HmContOn 1 S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (ZpI cf) ∧
            MildSol S.P (Icc cf.s0 (lv.se lamf))
              (fun s _ p => graphF ϱ none S.P (cf.lam s) (cf.Bhat s) (fun _ => 0) (ZpI cf s) p) (ZpI cf) ∧
            HmLe 1 S.P m (fun p => ZpI cf (lv.se lamf) p -
                lv.r lamf (lv.se lamf) * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
              ((lv.L ^ Cm_tr / lv.Q) * lv.r lamf (lv.se lamf) +
                lv.Q ^ Cm_tr * lv.r lamf (lv.se lamf) ^ 2)) ∧
          ∀ (cn : ℕ → Coeffs) (cf : Coeffs), (∀ n, cn n ∈ 𝒦) → cf ∈ 𝒦 →
            Coeffs.Tendsto (lv.se lamf) cn cf →
            UnifHmTendsto 1 S.P (m - 1)
              (fun n τ => ZpI (cn n) (timeI (cn n).s0 (lv.se lamf) τ))
              (fun τ => ZpI cf (timeI cf.s0 (lv.se lamf) τ)) := by
  have hP := hS.strip
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hlam0_pos : 0 < S.lamC / 2 := by linarith
  obtain ⟨Pm_e, Cm_e, L₀_ea, hEA_fam⟩ := hEA ϱ hS cr Cr α₀ hcr hα₀ m hm
  obtain ⟨C_ran, hCran_pos, hLiftRan⟩ := pure_wave_liftZ_and_ranP hS
  obtain ⟨L₀_cf, _, hCfPt0⟩ := pure_wave_early_cf_and_pt0 ϱ hS hcr hm Pm_e
  obtain ⟨Pq, Cq, dq, _, hQL⟩ := quadratic_large_lam ϱ hP m hm (S.lamC / 2) hlam0_pos
  obtain ⟨P_pt, _, _, _, hPtTend⟩ := earlyPert_tendsto_large_lam ϱ hP hm hlam0_pos
  obtain ⟨P_tq, _, _, _, hTqTend⟩ := transportCoeff_and_quadQ_unif_tendsto_large_lam ϱ hP hm hlam0_pos
  obtain ⟨P_refl, _, hReflE⟩ := earlyPert_reflSymm_large_lam ϱ hP hm hlam0_pos
  obtain ⟨C_mul, hCmul_pos, hMulHm⟩ := hmLe_mul_hmLe hP (m := m - 1) (by omega)
  obtain ⟨C_sob3, hCsob3_pos, hSob3⟩ := sobolevRep_cmLe hP 3
  obtain ⟨C_sob1, _, hSob1⟩ := sobolevRep_cmLe hP 1
  obtain ⟨ε_tc, _, hεtc_pos, _, hMeasTc⟩ := aestronglyMeasurable_transportCoeff_Icc ϱ hP hm
  obtain ⟨ε_qq, _, hεqq_pos, _, hMeasQQ⟩ := aestronglyMeasurable_quadQ_early ϱ hP hm
  obtain ⟨ε_sp, _, hεsp_pos, _, hSp⟩ := transportCoeff_and_quadQ_continuousOn_spatial ϱ hP
  obtain ⟨M_U1, _, hU1_cm⟩ := stripU_cmLe hP 1
  obtain ⟨ε_odd, hεodd_pos, hOddOps⟩ := odd_ops_of_cmLe2 ϱ hP
  let ε_sm : ℝ := min (min ε_sp (min ε_tc ε_qq)) (min ε_odd (min (S.P.lo / 4) (1 / 4)))
  have hεsm_pos : 0 < ε_sm :=
    lt_min (lt_min hεsp_pos (lt_min hεtc_pos hεqq_pos))
      (lt_min hεodd_pos (lt_min (div_pos hP.lo_pos (by norm_num)) (by norm_num)))
  obtain ⟨K_sm, hKsm⟩ := exists_nat_gt (2 * C_sob3 / ε_sm + 1)
  let P_req : ℝ := max (max Pm_e 1) (max Pq (max P_pt (max P_tq (max P_refl (9000 + (K_sm : ℝ) + 2)))))
  obtain ⟨Cm_I, Cm_tr, L₀_par, hCmI_pos, hCmTr_pos, hL₀par3, hPar⟩ :=
    pure_wave_early_params Cm_e Cq C_mul C_ran P_req hCmul_pos hCran_pos
  let L₀ : ℝ := max (max L₀_par L₀_ea) (max L₀_cf (exp 2))
  refine ⟨Cm_I, Cm_tr, L₀, hCmI_pos, hCmTr_pos, hL₀par3.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun lv lamf q Pv 𝒦 hL hlv hT h𝒦_ok h𝒦_comp => ?_⟩
  have hL_par : L₀_par ≤ lv.L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL_ea : L₀_ea ≤ lv.L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL_cf : L₀_cf ≤ lv.L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL_e2 : exp 2 ≤ lv.L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL3 : 3 ≤ lv.L := hL₀par3.trans hL_par
  have hLpos : 0 < lv.L := by linarith
  have hL1 : 1 ≤ lv.L := by linarith
  have hQpos : 0 < lv.Q := by rw [hlv.Q_eq]; positivity
  have hQ1 : 1 ≤ lv.Q := by rw [hlv.Q_eq]; exact Real.one_le_exp (sq_nonneg _)
  have hL_le_Q : lv.L ≤ lv.Q := by
    have hlog2 : 2 ≤ log lv.L := by
      calc (2 : ℝ) = log (exp 2) := (log_exp 2).symm
        _ ≤ log lv.L := log_le_log (exp_pos 2) hL_e2
    rw [hlv.Q_eq]
    calc lv.L = exp (log lv.L) := (exp_log hLpos).symm
      _ ≤ exp (log lv.L ^ 2) := exp_le_exp.mpr (by nlinarith)
  have hQ2 : 2 ≤ lv.Q := by linarith
  have hQ3000_ge1 : (1 : ℝ) ≤ lv.Q ^ (3000 : ℝ) := Real.one_le_rpow hQ1 (by norm_num)
  have hlamf_pos : 0 < lamf := by linarith [hT.near]
  have hh_pos : 0 < lv.h lamf := div_pos hlamf_pos (pow_pos hLpos 12)
  have hAp : ApOK S lv lamf 1 {1} := ApOK_singleton_one hS lv lamf q Pv hlamf_pos hT
  obtain ⟨Sol_e, hSol_std, hSol_diff, hSol_refl, hSol_cont⟩ :=
    hEA_fam lv lamf q Pv 1 {1} 𝒦 hL_ea hlv hT le_rfl hAp h𝒦_ok h𝒦_comp
  set μ : ℝ := (lv.L ^ 12)⁻¹
  set re : ℝ := lv.r lamf (lv.se lamf)
  set b_I : ℝ := lv.Q ^ Cm_I * re
  let α₁ : ℕ → ℝ := fun n => if n = 1 then -(μ * re) else 0
  let β₁ : ℕ → ℝ := fun _ => 0
  have hre_pos : 0 < re := by dsimp only [re]; rw [r_se_formula lv lamf hLpos hlamf_pos]; positivity
  have hbI_pos : 0 < b_I := mul_pos (Real.rpow_pos_of_pos hQpos _) hre_pos
  obtain ⟨hlift_eq, hran_bd⟩ := hLiftRan lv lamf q Pv re hL1 hT hre_pos.le
  obtain ⟨hbI_req, hQbI_req, hself_num, hcontr_num, htr_num⟩ := hPar lv lamf hL_par hlv hlamf_pos
  have hQ_neg_le : ∀ {p₁ p₂ : ℝ}, p₁ ≤ p₂ → lv.Q ^ (-p₂) ≤ lv.Q ^ (-p₁) :=
    fun h => Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
  have hPm_le_req : Pm_e ≤ P_req := (le_max_left _ _).trans (le_max_left _ _)
  have hPq_le_req : Pq ≤ P_req := (le_max_left _ _).trans (le_max_right _ _)
  have hTq_le_req : P_tq ≤ P_req :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hSm_le_req : 9000 + (K_sm : ℝ) + 2 ≤ P_req :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hbI_Pq : b_I ≤ lv.Q ^ (-Pq) := hbI_req.trans (hQ_neg_le hPq_le_req)
  have hQbI_Pm : lv.Q ^ Cq * b_I ≤ lv.Q ^ (-Pm_e) :=
    hQbI_req.trans ((half_le_self (Real.rpow_pos_of_pos hQpos (-P_req)).le).trans (hQ_neg_le hPm_le_req))
  have hCsob3_bI : C_sob3 * b_I ≤ ε_sm / (2 * (lv.Q ^ (3000 : ℝ)) ^ 3) := by
    have hK_le : 2 * C_sob3 / ε_sm ≤ lv.Q ^ (K_sm : ℝ) := by
      have h1 : 2 * C_sob3 / ε_sm ≤ (K_sm : ℝ) := by linarith
      have h2 : (K_sm : ℝ) ≤ (2 : ℝ) ^ K_sm := by exact_mod_cast (Nat.lt_two_pow_self (n := K_sm)).le
      rw [Real.rpow_natCast]; exact h1.trans (h2.trans (pow_le_pow_left₀ (by norm_num) hQ2 K_sm))
    have hQ9 : (lv.Q ^ (3000 : ℝ)) ^ 3 = lv.Q ^ (9000 : ℝ) := by
      rw [← Real.rpow_natCast (lv.Q ^ (3000 : ℝ)) 3, ← Real.rpow_mul hQpos.le]; norm_num
    rw [hQ9, le_div_iff₀ (by positivity)]
    have hmul : C_sob3 * b_I * (2 * lv.Q ^ (9000 : ℝ)) =
        ε_sm * ((2 * C_sob3 / ε_sm) * lv.Q ^ (9000 : ℝ) * b_I) := by field_simp [hεsm_pos.ne']
    rw [hmul]
    have hle1 : (2 * C_sob3 / ε_sm) * lv.Q ^ (9000 : ℝ) * b_I ≤ 1 := by
      calc (2 * C_sob3 / ε_sm) * lv.Q ^ (9000 : ℝ) * b_I
          ≤ lv.Q ^ (K_sm : ℝ) * lv.Q ^ (9000 : ℝ) * lv.Q ^ (-P_req) := by
            have h1 := mul_le_mul_of_nonneg_right hK_le (by positivity : 0 ≤ lv.Q ^ (9000 : ℝ))
            exact mul_le_mul h1 hbI_req hbI_pos.le (by positivity)
        _ = lv.Q ^ ((K_sm : ℝ) + 9000 - P_req) := by
            rw [← Real.rpow_add hQpos, ← Real.rpow_add hQpos, sub_eq_add_neg]
        _ ≤ lv.Q ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
        _ = 1 := Real.rpow_zero _
    exact (mul_le_mul_of_nonneg_left hle1 hεsm_pos.le).trans_eq (mul_one _)
  have hcf_all := fun cf (hcf : cf ∈ 𝒦) => hCfPt0 lv lamf q Pv cf hL_cf hlv hT (h𝒦_ok cf hcf)
  let pt0Of : Coeffs → EarlyPert := fun cf =>
    if h : cf ∈ 𝒦 then (hcf_all cf h).2.2.2.2.2.2.choose
    else ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0⟩
  have hpt0Of : ∀ cf ∈ 𝒦,
      (∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        (pt0Of cf).csm s p = cf.lam s * (graphAZ ϱ none S.P (cf.lam s) (cf.Bhat s) (fun _ => 0) (fun _ => 0) p -
          (stripU S.P p.2 + cf.B s * p.2))) ∧
      (∀ s p, (pt0Of cf).cr s p = 0) ∧
      (pt0Of cf).OK 1 S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm_e) / 2) ∧
      ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), HmGraph 1 S.P (m - 1) f A →
        ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
          linF ϱ none S.P (cf.lam s) (cf.Bhat s) (fun _ => 0) (fun _ => 0) f p =
            flatL ϱ S.P (cf.lam s) (cf.B s) f p - (pt0Of cf).csm s p * dx f p + (pt0Of cf).R s f p := fun cf hcf => by
    simp only [pt0Of, hcf, ↓reduceDIte]; exact (hcf_all cf hcf).2.2.2.2.2.2.choose_spec
  let X_I := C(Icc (0 : ℝ) 1, CylHmSub 1 S.P (m - 1))
  let B_I : Set X_I := {w | ∀ τ : Icc (0 : ℝ) 1, HmLe (1 : ℝ) S.P m (cylHmRep (w τ)) b_I}
  let S_I : Set X_I := {w | ∀ τ : Icc (0 : ℝ) 1, OddGraph (cylHmRep (w τ))}
  have hBI_closed : IsClosed B_I := isClosed_contCyl_hmLe le_rfl hP (by omega)
  have hSI_closed : IsClosed S_I := isClosed_contCyl_oddGraph le_rfl hP (by omega)
  have h0BI : (0 : X_I) ∈ B_I := fun τ => by
    have h0 : cylHmRep ((0 : X_I) τ) = fun _ => 0 := cylHmRep_zero le_rfl hP (by omega)
    rw [h0]; exact HmLe_zero_fun _ _ _ _
  have h0SI : (0 : X_I) ∈ S_I := fun τ p => by
    have h0 : cylHmRep ((0 : X_I) τ) = fun _ => 0 := cylHmRep_zero le_rfl hP (by omega)
    rw [h0]; simp
  have hω_pos : ∀ s : ℝ, 0 < lv.omega lamf α₀ s := fun _ => exp_pos _
  have hω_le1 : ∀ s ≤ lv.se lamf, lv.omega lamf α₀ s ≤ 1 :=
    fun s hs => (lv.omega_bounds lamf α₀ s hα₀.le hLpos.le hh_pos.le hs).2
  let vOf (cf : Coeffs) (w : X_I) : ℝ → ℝ × ℝ → ℝ :=
    Sol_e cf (earlyPt ϱ lv lamf α₀ cf (pt0Of cf) w) (earlyF ϱ lv lamf α₀ cf w) α₁ β₁
  have hptF_ok : ∀ cf ∈ 𝒦, ∀ w ∈ B_I,
      (earlyPt ϱ lv lamf α₀ cf (pt0Of cf) w).OK 1 S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm_e)) ∧
      Src 1 S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (earlyF ϱ lv lamf α₀ cf w) ∧
      WHmLe 1 S.P m (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (earlyF ϱ lv lamf α₀ cf w) (lv.Q ^ Cq * b_I ^ 2) :=
    fun cf hcf w hw =>
      early_ptF_ok ϱ hP hm hα₀.le hLpos hh_pos hQ2 hlam0_pos hbI_pos hbI_Pq hQbI_Pm hCsob3_bI
        hSob3 hSob1 hQL ((min_le_left _ _).trans (min_le_left _ _))
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        hU1_cm hSp hMeasTc hMeasQQ (hcf_all cf hcf).1 (hcf_all cf hcf).2.2.1
        (hcf_all cf hcf).2.2.2.1 (hcf_all cf hcf).2.2.2.2.1
        (fun s hs => ⟨((hcf_all cf hcf).2.2.2.2.2.1 s hs).1, ((hcf_all cf hcf).2.2.2.2.2.1 s hs).2.1,
          ((hcf_all cf hcf).2.2.2.2.2.1 s hs).2.2.1⟩)
        (hpt0Of cf hcf).2.2.1 (hpt0Of cf hcf).2.2.2 hw
  have hv_props : ∀ cf ∈ 𝒦, ∀ w ∈ B_I,
      Src 1 S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (vOf cf w) ∧
      HmContOn 1 S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (vOf cf w) ∧
      MildSol S.P (Icc cf.s0 (lv.se lamf))
        (earlyRHS ϱ S.P cf (earlyPt ϱ lv lamf α₀ cf (pt0Of cf) w) (earlyF ϱ lv lamf α₀ cf w)) (vOf cf w) ∧
      WHmLe 1 S.P m (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (vOf cf w) b_I ∧
      HmLe 1 S.P m (fun p => vOf cf w (lv.se lamf) p - re * Z1 S lamf μ q Pv p)
        ((lv.L ^ Cm_tr / lv.Q) * re + lv.Q ^ Cm_tr * re ^ 2) := by
    intro cf hcf w hw
    obtain ⟨hpt_ok, hF_src, hF_whm⟩ := hptF_ok cf hcf w hw
    obtain ⟨_, hsrc, hcont, hmild, _, _, hbd⟩ := hSol_std cf hcf _ hpt_ok _ _ α₁ β₁ α₁ β₁ hF_src hF_src
    obtain ⟨hwhm, htr⟩ := hbd m (lv.Q ^ Cq * b_I ^ 2) (C_ran * re) (Or.inr rfl)
      (by positivity) (by positivity) hF_whm hran_bd
    refine ⟨hsrc, hcont, hmild,
      fun s hs => hmLe_mono_C' hP
        (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hQpos _).le
          (add_nonneg (mul_nonneg (Real.rpow_pos_of_pos hQpos _).le (sq_nonneg b_I))
            (mul_nonneg hCran_pos.le hre_pos.le))) (hω_pos s).le)
        (mul_le_mul_of_nonneg_right hself_num (hω_pos s).le) (hwhm s hs),
      hmLe_mono_C' hP (by positivity) htr_num (HmLe_congr_E (fun p _ => by rw [hlift_eq p]) htr)⟩
  have hT_build : ∀ cf ∈ 𝒦, ∀ w ∈ B_I,
      (∀ τ ∈ Icc (0 : ℝ) 1, ∃ B ≥ 0, HmLe 1 S.P (m - 1)
        (fun p => (lv.omega lamf α₀ (timeI cf.s0 (lv.se lamf) τ))⁻¹ * vOf cf w (timeI cf.s0 (lv.se lamf) τ) p) B) ∧
      HmContOn 1 S.P (m - 1) (Icc (0 : ℝ) 1)
        (fun τ p => (lv.omega lamf α₀ (timeI cf.s0 (lv.se lamf) τ))⁻¹ * vOf cf w (timeI cf.s0 (lv.se lamf) τ) p) := by
    intro cf hcf w hw
    have hs0_lt_se := (hcf_all cf hcf).1
    obtain ⟨_, hv_cont, _, hv_whm, _⟩ := hv_props cf hcf w hw
    have htime_mem : ∀ τ ∈ Icc (0 : ℝ) 1, timeI cf.s0 (lv.se lamf) τ ∈ Icc cf.s0 (lv.se lamf) :=
      fun τ hτ => timeI_mem_Icc' hs0_lt_se.le hτ
    have htime_cont : Continuous (fun τ : ℝ => timeI cf.s0 (lv.se lamf) τ) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hbd_tau : ∀ τ ∈ Icc (0 : ℝ) 1, HmLe 1 S.P m
        (fun p => (lv.omega lamf α₀ (timeI cf.s0 (lv.se lamf) τ))⁻¹ * vOf cf w (timeI cf.s0 (lv.se lamf) τ) p) b_I :=
      fun τ hτ => by
        have h1 := HmLe_smul (lv.omega lamf α₀ (timeI cf.s0 (lv.se lamf) τ))⁻¹ (hv_whm _ (htime_mem τ hτ))
        rwa [abs_of_pos (inv_pos.2 (hω_pos _)), mul_left_comm, inv_mul_cancel₀ (hω_pos _).ne', mul_one] at h1
    have hbd_v : ∀ τ ∈ Icc (0 : ℝ) 1, HmLe 1 S.P (m - 1) (vOf cf w (timeI cf.s0 (lv.se lamf) τ)) b_I :=
      fun τ hτ => hmLe_mono_C' hP (mul_nonneg hbI_pos.le (hω_pos _).le)
        (mul_le_of_le_one_right hbI_pos.le (hω_le1 _ (htime_mem τ hτ).2))
        (HmLe_mono_m (Nat.sub_le m 1) (hv_whm _ (htime_mem τ hτ)))
    exact ⟨fun τ hτ => ⟨b_I, hbI_pos.le, HmLe_mono_m (Nat.sub_le m 1) (hbd_tau τ hτ)⟩,
      hmContOn_smul_continuousOn zero_lt_one hP hbI_pos.le
        (((omega_continuous lv lamf α₀).comp htime_cont).continuousOn.inv₀ fun _ _ => (hω_pos _).ne')
        hbd_v (hmContOn_comp_continuousOn htime_cont.continuousOn htime_mem hv_cont)⟩
  let T_I : Coeffs → X_I → X_I := fun cf w =>
    if h : cf ∈ 𝒦 ∧ w ∈ B_I then
      contCylMk le_rfl hP
        (fun τ p => (lv.omega lamf α₀ (timeI cf.s0 (lv.se lamf) τ))⁻¹ * vOf cf w (timeI cf.s0 (lv.se lamf) τ) p)
        (hT_build cf h.1 w h.2).1 (hT_build cf h.1 w h.2).2
    else 0
  have hTI_apply : ∀ cf ∈ 𝒦, ∀ w ∈ B_I, ∀ τ : Icc (0 : ℝ) 1,
      T_I cf w τ = cylHmOfFn 1 S.P (m - 1)
        (fun p => (lv.omega lamf α₀ (timeI cf.s0 (lv.se lamf) τ.1))⁻¹ *
          vOf cf w (timeI cf.s0 (lv.se lamf) τ.1) p) := fun cf hcf w hw τ => by
    have h : cf ∈ 𝒦 ∧ w ∈ B_I := ⟨hcf, hw⟩
    dsimp only [T_I]; rw [dite_eq_left_of_eq_true (eq_true h)]; rfl
  have hself : ∀ cf ∈ 𝒦, ∀ w ∈ B_I, T_I cf w ∈ B_I := by
    intro cf hcf w hw τ
    rw [hTI_apply cf hcf w hw τ]
    have ht := timeI_mem_Icc' (hcf_all cf hcf).1.le τ.2
    obtain ⟨hv_src, _, _, hv_whm, _⟩ := hv_props cf hcf w hw
    have hhm := HmLe_smul (lv.omega lamf α₀ (timeI cf.s0 (lv.se lamf) τ.1))⁻¹ (hv_whm _ ht)
    rw [abs_of_pos (inv_pos.2 (hω_pos _)), mul_left_comm, inv_mul_cancel₀ (hω_pos _).ne', mul_one] at hhm
    have hper : PerX 1 (fun p => (lv.omega lamf α₀ (timeI cf.s0 (lv.se lamf) τ.1))⁻¹ *
        vOf cf w (timeI cf.s0 (lv.se lamf) τ.1) p) := fun q => by
      have hp1 := hv_src.per _ ht q; simp only [Nat.cast_one] at hp1; dsimp only; rw [hp1]
    exact HmLe_congr_E (fun p hp =>
      (cylHmRep_ofFn_eq_of_continuousOn le_rfl hP (by omega) hbI_pos.le hper
        (continuousOn_const.mul (hv_src.cont _ ht))
        (HmLe_mono_m (Nat.sub_le m 1) hhm) ⟨trivial, hp⟩).symm) hhm
  have hcontr : ∀ cf ∈ 𝒦, ∀ u ∈ B_I, ∀ v ∈ B_I, ‖T_I cf u - T_I cf v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := by
    intro cf hcf u hu v hv
    obtain ⟨hpt_u, hFu_src, _⟩ := hptF_ok cf hcf u hu
    obtain ⟨hpt_v, hFv_src, hFv_whm⟩ := hptF_ok cf hcf v hv
    obtain ⟨hv_src, hv_hc, _, hv_whm, _⟩ := hv_props cf hcf v hv
    obtain ⟨hΔF_src, hΔF_whm⟩ := early_contr_ΔF ϱ hP hm hα₀.le hLpos hh_pos hQ2 hbI_pos hCmul_pos hbI_Pq
      (fun hA hB hf hg => by
        have h := hMulHm (N := 1) le_rfl hA hB (by simpa using hf) (by simpa using hg)
        simpa using h)
      hSob1 (fun Q N lam Bhat k Φ Z hQ hN hlo hhi hBh hk hΦ hΦc hZ hZc =>
        (hQL Q N lam Bhat k Φ Z hQ hN hlo hhi hBh hk hΦ hΦc hZ hZc).2)
      (fun s hs => ⟨((hcf_all cf hcf).2.2.2.2.2.1 s hs).1, ((hcf_all cf hcf).2.2.2.2.2.1 s hs).2.1,
        ((hcf_all cf hcf).2.2.2.2.2.1 s hs).2.2.1⟩)
      (fun s hs => (decodeEarly_slice_bounds hP hm hSob3 hSob1 hα₀.le hLpos hh_pos hbI_pos hu hs).2.1)
      (fun s hs => (decodeEarly_slice_bounds hP hm hSob3 hSob1 hα₀.le hLpos hh_pos hbI_pos hv hs).2.1)
      hpt_u hpt_v hFu_src hFv_src hv_src hv_hc hv_whm
    let ΔF : ℝ → ℝ × ℝ → ℝ := fun s p =>
      (earlyF ϱ lv lamf α₀ cf u s p - earlyF ϱ lv lamf α₀ cf v s p) -
        ((earlyPt ϱ lv lamf α₀ cf (pt0Of cf) u).cr s p -
          (earlyPt ϱ lv lamf α₀ cf (pt0Of cf) v).cr s p) * dx (vOf cf v s) p
    have hdiff := hSol_diff cf hcf _ _ _ _ ΔF α₁ β₁ α₁ β₁ hpt_u hpt_v hFu_src
      ⟨hFv_src.per, hFv_src.cont, hFv_src.meas, ⟨_, hFv_whm⟩⟩ hΔF_src
      (fun s _ p hp => by dsimp only [ΔF, vOf, earlyPt, restrictEarlyPertE]; simp only [hp, ↓reduceIte]; ring)
    have hstd_d := (hSol_std cf hcf _ hpt_u ΔF ΔF (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      hΔF_src hΔF_src).2.2.2.2.2.2 (m - 1) ((1 + C_mul) * lv.Q ^ Cq * b_I * ‖u - v‖) 0 (Or.inl rfl)
      (by positivity) le_rfl hΔF_whm (by
        have h0 : ranP S lamf 1 {1} (fun _ => 0) (fun _ => 0) = fun _ => 0 := by ext p; simp [ranP]
        rw [h0]; exact HmLe_zero_fun _ _ _ _)
    have hα_sub : (fun n => α₁ n - α₁ n) = fun _ => 0 := by ext n; ring
    have hβ_sub : (fun n => β₁ n - β₁ n) = fun _ => 0 := by ext n; ring
    rw [hα_sub, hβ_sub] at hdiff
    rw [contCyl_norm_le_iff (by positivity)]
    intro τ
    have ht := timeI_mem_Icc' (hcf_all cf hcf).1.le τ.2
    have hbd_s := hstd_d.1 (timeI cf.s0 (lv.se lamf) τ.1) ht
    rw [add_zero] at hbd_s
    have hbd_sc := HmLe_smul (lv.omega lamf α₀ (timeI cf.s0 (lv.se lamf) τ.1))⁻¹
      (HmLe_congr_E (fun p hp => (hdiff _ ht p hp).symm) hbd_s)
    rw [abs_of_pos (inv_pos.2 (hω_pos _)), mul_left_comm, inv_mul_cancel₀ (hω_pos _).ne', mul_one] at hbd_sc
    have hbd_half : HmLe 1 S.P (m - 1) (fun p =>
        (lv.omega lamf α₀ (timeI cf.s0 (lv.se lamf) τ.1))⁻¹ * vOf cf u (timeI cf.s0 (lv.se lamf) τ.1) p -
        (lv.omega lamf α₀ (timeI cf.s0 (lv.se lamf) τ.1))⁻¹ * vOf cf v (timeI cf.s0 (lv.se lamf) τ.1) p)
        ((1 / 2 : ℝ) * ‖u - v‖) := by
      refine hmLe_mono_C' hP (by positivity) ?_ (HmLe_congr_E (fun p _ => by ring) hbd_sc)
      calc lv.Q ^ Cm_e * ((1 + C_mul) * lv.Q ^ Cq * b_I * ‖u - v‖)
          = (lv.Q ^ Cm_e * (1 + C_mul) * lv.Q ^ Cq * b_I) * ‖u - v‖ := by ring
        _ ≤ (1 / 2 : ℝ) * ‖u - v‖ := mul_le_mul_of_nonneg_right hcontr_num (norm_nonneg _)
    change ‖T_I cf u τ - T_I cf v τ‖ ≤ (1 / 2 : ℝ) * ‖u - v‖
    rw [hTI_apply cf hcf u hu τ, hTI_apply cf hcf v hv τ]
    have hu_t : HmLe 1 S.P (m - 1) (fun p => (lv.omega lamf α₀ (timeI cf.s0 (lv.se lamf) τ.1))⁻¹ *
        vOf cf u (timeI cf.s0 (lv.se lamf) τ.1) p) b_I := by
      have h1 := HmLe_smul (lv.omega lamf α₀ (timeI cf.s0 (lv.se lamf) τ.1))⁻¹
        (HmLe_mono_m (Nat.sub_le m 1) ((hv_props cf hcf u hu).2.2.2.1 _ ht))
      rwa [abs_of_pos (inv_pos.2 (hω_pos _)), mul_left_comm, inv_mul_cancel₀ (hω_pos _).ne', mul_one] at h1
    have hv_t : HmLe 1 S.P (m - 1) (fun p => (lv.omega lamf α₀ (timeI cf.s0 (lv.se lamf) τ.1))⁻¹ *
        vOf cf v (timeI cf.s0 (lv.se lamf) τ.1) p) b_I := by
      have h1 := HmLe_smul (lv.omega lamf α₀ (timeI cf.s0 (lv.se lamf) τ.1))⁻¹
        (HmLe_mono_m (Nat.sub_le m 1) (hv_whm _ ht))
      rwa [abs_of_pos (inv_pos.2 (hω_pos _)), mul_left_comm, inv_mul_cancel₀ (hω_pos _).ne', mul_one] at h1
    exact cylHmOfFn_norm_sub_le le_rfl hP hbI_pos.le hbI_pos.le (by positivity) hu_t hv_t hbd_half
  have hfirst : ∀ cf ∈ 𝒦, ‖T_I cf 0‖ ≤ b_I := fun cf hcf => by
    rw [contCyl_norm_le_iff hbI_pos.le]
    intro τ
    rw [hTI_apply cf hcf 0 h0BI τ]
    have ht := timeI_mem_Icc' (hcf_all cf hcf).1.le τ.2
    have h1 := HmLe_smul (lv.omega lamf α₀ (timeI cf.s0 (lv.se lamf) τ.1))⁻¹
      (HmLe_mono_m (Nat.sub_le m 1) ((hv_props cf hcf 0 h0BI).2.2.2.1 _ ht))
    rw [abs_of_pos (inv_pos.2 (hω_pos _)), mul_left_comm, inv_mul_cancel₀ (hω_pos _).ne', mul_one] at h1
    exact (cylHmOfFn_spec le_rfl hP hbI_pos.le h1).2
  have hodd_inv : ∀ cf ∈ 𝒦, ∀ w ∈ B_I ∩ S_I, T_I cf w ∈ S_I := by
    intro cf hcf w ⟨hwB, hwS⟩
    obtain ⟨hs0_lt_se, _, _, _, _, hcf_bd, _⟩ := hcf_all cf hcf
    obtain ⟨hcsm0, _, _, hlin0⟩ := hpt0Of cf hcf
    obtain ⟨hpt_ok, hF_src, _⟩ := hptF_ok cf hcf w hwB
    obtain ⟨hv_src, _, _, hv_whm, _⟩ := hv_props cf hcf w hwB
    have hεsm_odd : ε_sm ≤ min ε_odd (min (S.P.lo / 4) (1 / 4)) := min_le_right _ _
    have hg_odd : ∀ s ∈ Icc cf.s0 (lv.se lamf), OddGraph (decodeEarly lv lamf α₀ cf.s0 w s) := fun s _ p => by
      dsimp only [decodeEarly]
      rw [hwS ⟨clamp01 ((s - cf.s0) / (lv.se lamf - cf.s0)), clamp01_mem _⟩ p]; ring
    have hodd_ops : ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
        transportCoeff ϱ none S.P (cf.lam s) (cf.Bhat s) (fun _ => 0) (fun _ => 0) (decodeEarly lv lamf α₀ cf.s0 w s) (-q) =
          -transportCoeff ϱ none S.P (cf.lam s) (cf.Bhat s) (fun _ => 0) (fun _ => 0) (decodeEarly lv lamf α₀ cf.s0 w s) q ∧
        quadQ ϱ none S.P (cf.lam s) (cf.Bhat s) (fun _ => 0) (fun _ => 0) (decodeEarly lv lamf α₀ cf.s0 w s) (-q) =
          -quadQ ϱ none S.P (cf.lam s) (cf.Bhat s) (fun _ => 0) (fun _ => 0) (decodeEarly lv lamf α₀ cf.s0 w s) q := by
      intro s hs q hq
      obtain ⟨hlo, hhi, _, _⟩ := hcf_bd s hs
      obtain ⟨_, hg_b, hg_cm3⟩ := decodeEarly_slice_bounds hP hm hSob3 hSob1 hα₀.le hLpos hh_pos hbI_pos hwB hs
      have hεodd_nn : 0 ≤ min ε_odd (min (S.P.lo / 4) (1 / 4)) / (2 * (lv.Q ^ (3000 : ℝ)) ^ 3) :=
        div_nonneg (le_min hεodd_pos.le (le_min (div_nonneg hP.lo_pos.le (by norm_num)) (by norm_num))) (by positivity)
      have hres := odd_ops_from_cm3 ϱ hP hεodd_pos hOddOps none (Bhat := cf.Bhat s) (Φ := fun _ => 0) (Z := fun _ => 0)
        zero_lt_one (lt_of_lt_of_le hlam0_pos hlo)
        hQ3000_ge1 hhi (fun _ => rfl) hg_b.per hg_b.c1 (cmLe_zero hεodd_nn)
        (cmLe_mono_C (hCsob3_bI.trans (div_le_div_of_nonneg_right hεsm_odd (by positivity))) hg_cm3)
        (fun _ => neg_zero.symm) (fun _ => neg_zero.symm) (hg_odd s hs) q hq
      exact ⟨hres.2.1, hres.2.2⟩
    have hpt_refl : EarlyPertReflSymm 1 S.P m (Icc cf.s0 (lv.se lamf)) (earlyPt ϱ lv lamf α₀ cf (pt0Of cf) w) :=
      hReflE hQ2 le_rfl (fun s hs => ⟨(hcf_bd s hs).1, (hcf_bd s hs).2.1, fun _ => rfl,
        cmLe_zero (Real.rpow_pos_of_pos hQpos _).le, fun _ => neg_zero.symm, fun _ => neg_zero.symm,
        fun p hp => by
          dsimp only [earlyCr]
          rw [maskE_eq_of_mem (mem_E_neg_iff.2 hp), maskE_eq_of_mem hp]
          exact (hodd_ops s hs p hp).1⟩) hcsm0 hlin0
    have hF_refl : (fun σ => reflFn (earlyF ϱ lv lamf α₀ cf w σ)) = earlyF ϱ lv lamf α₀ cf w := by
      ext σ p
      by_cases hσ : σ ∈ Icc cf.s0 (lv.se lamf)
      · by_cases hp : p.2 ∈ S.P.E
        · dsimp only [reflFn, earlyF]; simp only [hσ, ↓reduceIte]
          rw [maskE_eq_of_mem (mem_E_neg_iff.2 hp), maskE_eq_of_mem hp, (hodd_ops σ hσ p hp).2, neg_neg]
        · dsimp only [reflFn, earlyF]; simp only [hσ, ↓reduceIte]
          rw [maskE_eq_zero_of_not_mem (mt mem_E_neg_iff.1 hp), maskE_eq_zero_of_not_mem hp, neg_zero]
      · dsimp only [reflFn, earlyF]; simp only [hσ, ↓reduceIte, neg_zero]
    have hβ_neg : (fun n => -β₁ n) = β₁ := by ext n; simp [β₁]
    have hv_odd_E : ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        vOf cf w s (-p) = -vOf cf w s p := fun s hs p hp => by
      have h1 := hSol_refl cf hcf _ _ α₁ β₁ hpt_ok hpt_refl hF_src s hs p hp
      rw [hF_refl, hβ_neg] at h1
      dsimp only [reflFn, vOf] at h1 ⊢; linarith
    intro τ p
    rw [hTI_apply cf hcf w hwB τ]
    by_cases hp : p.2 ∈ S.P.E
    · have hp_neg : (-p).2 ∈ S.P.E := mem_E_neg_iff.2 hp
      have ht := timeI_mem_Icc' hs0_lt_se.le τ.2
      have hhm := HmLe_smul (lv.omega lamf α₀ (timeI cf.s0 (lv.se lamf) τ.1))⁻¹
        (HmLe_mono_m (Nat.sub_le m 1) (hv_whm _ ht))
      rw [abs_of_pos (inv_pos.2 (hω_pos _)), mul_left_comm, inv_mul_cancel₀ (hω_pos _).ne', mul_one] at hhm
      have hper : PerX 1 (fun q => (lv.omega lamf α₀ (timeI cf.s0 (lv.se lamf) τ.1))⁻¹ *
          vOf cf w (timeI cf.s0 (lv.se lamf) τ.1) q) := fun q => by
        have hp1 := hv_src.per _ ht q; simp only [Nat.cast_one] at hp1; dsimp only; rw [hp1]
      have hcont : ContinuousOn (fun q => (lv.omega lamf α₀ (timeI cf.s0 (lv.se lamf) τ.1))⁻¹ *
          vOf cf w (timeI cf.s0 (lv.se lamf) τ.1) q) (univ ×ˢ S.P.E) :=
        continuousOn_const.mul (hv_src.cont _ ht)
      have heq1 := cylHmRep_ofFn_eq_of_continuousOn le_rfl hP (by omega) hbI_pos.le hper hcont hhm ⟨trivial, hp⟩
      have heq2 := cylHmRep_ofFn_eq_of_continuousOn le_rfl hP (by omega) hbI_pos.le hper hcont hhm ⟨trivial, hp_neg⟩
      rw [heq2, heq1]; dsimp only; rw [hv_odd_E _ ht p hp]; ring
    · have hp_neg : (-p).2 ∉ S.P.E := mt mem_E_neg_iff.1 hp
      rw [(cylHmRep_spec le_rfl hP (by omega) _).2.2.1 (-p) hp_neg,
        (cylHmRep_spec le_rfl hP (by omega) _).2.2.1 p hp, neg_zero]
  have hcont : ∀ (cn : ℕ → Coeffs) (cf : Coeffs) (un : ℕ → X_I) (u : X_I),
      (∀ n, cn n ∈ 𝒦) → cf ∈ 𝒦 → Coeffs.Tendsto (lv.se lamf) cn cf →
      (∀ n, un n ∈ B_I) → u ∈ B_I → Tendsto un atTop (𝓝 u) →
      Tendsto (fun n => T_I (cn n) (un n)) atTop (𝓝 (T_I cf u)) := by
    intro cn cf un u hcn hcf hcn_tend hun hu hun_tend
    obtain ⟨hs0_lt_se, _, hlam_c, _, _, hcf_bd, _⟩ := hcf_all cf hcf
    obtain ⟨hcsm_0, _, _, hlin_0⟩ := hpt0Of cf hcf
    obtain ⟨hpt_0, hF_0_src, hF_0_whm⟩ := hptF_ok cf hcf u hu
    obtain ⟨_, _, _, hv_0_whm, _⟩ := hv_props cf hcf u hu
    have htime_mem : ∀ τ ∈ Icc (0 : ℝ) 1, timeI cf.s0 (lv.se lamf) τ ∈ Icc cf.s0 (lv.se lamf) :=
      fun τ hτ => timeI_mem_Icc' hs0_lt_se.le hτ
    have htimen_mem : ∀ n, ∀ τ ∈ Icc (0 : ℝ) 1, timeI (cn n).s0 (lv.se lamf) τ ∈ Icc (cn n).s0 (lv.se lamf) :=
      fun n τ hτ => timeI_mem_Icc' (hcf_all (cn n) (hcn n)).1.le hτ
    have hg_unif := decodeEarly_unif_tendsto hP hm hα₀.le hLpos hh_pos hbI_pos hs0_lt_se
      (fun n => (hcf_all (cn n) (hcn n)).1) hcn_tend.1 hu hun_tend
    have htq_fixed := by
      have htime_cont : Continuous (fun τ : ℝ => timeI cf.s0 (lv.se lamf) τ) :=
        continuous_const.add (continuous_id.mul continuous_const)
      exact hTqTend (Q := lv.Q) (N := 1) (k := none) hQ2 le_rfl trivial (hlam_c.comp htime_cont.continuousOn htime_mem)
        (fun τ hτ => by
          have hb := (decodeEarly_slice_bounds hP hm hSob3 hSob1 hα₀.le hLpos hh_pos hbI_pos hu (htime_mem τ hτ)).2.1
          exact ⟨hb.per, hb.c1, hmLe_mono_C' hP hbI_pos.le (hbI_req.trans (hQ_neg_le hTq_le_req)) hb.bound⟩)
        (hmContOn_comp_continuousOn htime_cont.continuousOn htime_mem
          (decodeEarly_hmContOn le_rfl hP (by omega) lv lamf α₀ cf.s0 u))
        (fun τ hτ => ⟨(hcf_bd _ (htime_mem τ hτ)).1, (hcf_bd _ (htime_mem τ hτ)).2.1, (hcf_bd _ (htime_mem τ hτ)).2.2.1,
          fun _ => rfl, fieldCmLe_zero_rpow (Real.rpow_pos_of_pos hQpos _).le,
          fun _ => rfl, cmLe_zero (Real.rpow_pos_of_pos hQpos _).le⟩)
        (fun n τ hτ => ⟨((hcf_all (cn n) (hcn n)).2.2.2.2.2.1 _ (htimen_mem n τ hτ)).1,
          ((hcf_all (cn n) (hcn n)).2.2.2.2.2.1 _ (htimen_mem n τ hτ)).2.1,
          ((hcf_all (cn n) (hcn n)).2.2.2.2.2.1 _ (htimen_mem n τ hτ)).2.2.1,
          fun _ => rfl, fieldCmLe_zero_rpow (Real.rpow_pos_of_pos hQpos _).le,
          fun _ => rfl, cmLe_zero (Real.rpow_pos_of_pos hQpos _).le⟩)
        (fun ε hε => by
          obtain ⟨n₀, hn₀⟩ := hcn_tend.2 ε hε
          exact ⟨n₀, fun n hn τ hτ => ⟨((hn₀ n hn).1 τ hτ).1, ((hn₀ n hn).1 τ hτ).2.2,
            by refine ⟨contDiff_const, fun i _ _ => ?_⟩
               cases i with
               | zero => simp [hε.le]
               | succ k => rw [show (fun _ : ℝ × ℝ => (0 : ℝ × ℝ) - (0 : ℝ × ℝ)) = fun _ => 0 by ext _ <;> simp,
                   iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]; exact hε.le,
            cmLe_congr hP (fun _ _ => by ring) (cmLe_zero hε.le)⟩⟩)
    have hcrF_unif : (∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1,
        HmLe 1 S.P (m - 1) (fun p => (earlyPt ϱ lv lamf α₀ (cn n) (pt0Of (cn n)) (un n)).cr (timeI (cn n).s0 (lv.se lamf) τ) p -
          (earlyPt ϱ lv lamf α₀ cf (pt0Of cf) u).cr (timeI cf.s0 (lv.se lamf) τ) p) ε) ∧
      UnifHmTendsto 1 S.P (m - 1)
        (fun n τ => earlyF ϱ lv lamf α₀ (cn n) (un n) (timeI (cn n).s0 (lv.se lamf) τ))
        (fun τ => earlyF ϱ lv lamf α₀ cf u (timeI cf.s0 (lv.se lamf) τ)) := by
      have hboth : ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1,
          HmLe 1 S.P (m - 1) (fun p => (earlyPt ϱ lv lamf α₀ (cn n) (pt0Of (cn n)) (un n)).cr (timeI (cn n).s0 (lv.se lamf) τ) p -
            (earlyPt ϱ lv lamf α₀ cf (pt0Of cf) u).cr (timeI cf.s0 (lv.se lamf) τ) p) ε ∧
          HmLe 1 S.P (m - 1) (fun p => earlyF ϱ lv lamf α₀ (cn n) (un n) (timeI (cn n).s0 (lv.se lamf) τ) p -
            earlyF ϱ lv lamf α₀ cf u (timeI cf.s0 (lv.se lamf) τ) p) ε := by
        intro ε hε
        let Mq : ℝ := max (lv.Q ^ Cq) (lv.Q ^ Cq * b_I) + 1
        have hMq_pos : 0 < Mq := by dsimp only [Mq]; positivity
        obtain ⟨n₁, hn₁⟩ := hg_unif (ε / (2 * Mq)) (by positivity)
        obtain ⟨n₂, hn₂⟩ := htq_fixed.1 (ε / 2) (by positivity)
        obtain ⟨n₃, hn₃⟩ := htq_fixed.2 (ε / 2) (by positivity)
        refine ⟨max n₁ (max n₂ n₃), fun n hn τ hτ => ?_⟩
        have hle1 : n₁ ≤ n := (le_max_left _ _).trans hn
        have hle2 : n₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
        have hle3 : n₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
        have hbdn := (hcf_all (cn n) (hcn n)).2.2.2.2.2.1 _ (htimen_mem n τ hτ)
        have hqd := (hQL lv.Q 1 ((cn n).lam (timeI (cn n).s0 (lv.se lamf) τ))
          ((cn n).Bhat (timeI (cn n).s0 (lv.se lamf) τ)) none (fun _ => 0) (fun _ => 0)
          hQ2 le_rfl hbdn.1 hbdn.2.1 hbdn.2.2.1 trivial
          (fun _ => rfl) (fieldCmLe_zero_rpow (Real.rpow_pos_of_pos hQpos _).le)
          (fun _ => rfl) (cmLe_zero (Real.rpow_pos_of_pos hQpos _).le)).2
          (decodeEarly lv lamf α₀ (cn n).s0 (un n) (timeI (cn n).s0 (lv.se lamf) τ))
          (decodeEarly lv lamf α₀ cf.s0 u (timeI cf.s0 (lv.se lamf) τ))
          b_I (ε / (2 * Mq)) hbI_pos.le hbI_Pq (by positivity)
          (decodeEarly_slice_bounds hP hm hSob3 hSob1 hα₀.le hLpos hh_pos hbI_pos (hun n) (htimen_mem n τ hτ)).2.1
          (decodeEarly_slice_bounds hP hm hSob3 hSob1 hα₀.le hLpos hh_pos hbI_pos hu (htime_mem τ hτ)).2.1
          (hn₁ n hle1 τ hτ)
        have h1 : lv.Q ^ Cq * (ε / (2 * Mq)) ≤ ε / 2 := by
          have hle : lv.Q ^ Cq ≤ Mq := by dsimp only [Mq]; linarith [le_max_left (lv.Q ^ Cq) (lv.Q ^ Cq * b_I)]
          calc lv.Q ^ Cq * (ε / (2 * Mq)) ≤ Mq * (ε / (2 * Mq)) := mul_le_mul_of_nonneg_right hle (by positivity)
            _ = ε / 2 := by field_simp [hMq_pos.ne']
        have h2 : lv.Q ^ Cq * b_I * (ε / (2 * Mq)) ≤ ε / 2 := by
          have hle : lv.Q ^ Cq * b_I ≤ Mq := by dsimp only [Mq]; linarith [le_max_right (lv.Q ^ Cq) (lv.Q ^ Cq * b_I)]
          calc lv.Q ^ Cq * b_I * (ε / (2 * Mq)) ≤ Mq * (ε / (2 * Mq)) := mul_le_mul_of_nonneg_right hle (by positivity)
            _ = ε / 2 := by field_simp [hMq_pos.ne']
        constructor
        · simp only [Nat.cast_one] at hqd
          have ha := HmLe_add (by positivity) (by positivity)
            (hmLe_mono_C' hP (by positivity) h1 hqd.1) (hn₂ n hle2 τ hτ)
          rw [add_halves] at ha
          exact HmLe_congr_E (fun p hp => by
            dsimp only [earlyPt, restrictEarlyPertE, earlyCr, Function.comp_apply]
            simp only [hp, ↓reduceIte, maskE_eq_of_mem hp]; ring) ha
        · simp only [Nat.cast_one] at hqd
          have ha := HmLe_add (by positivity) (by positivity)
            (hmLe_mono_C' hP (by positivity) h2 hqd.2) (hn₃ n hle3 τ hτ)
          rw [add_halves] at ha
          exact HmLe_congr_E (fun p hp => by
            dsimp only [earlyF, Function.comp_apply]
            simp only [htimen_mem n τ hτ, htime_mem τ hτ, ↓reduceIte, maskE_eq_of_mem hp]; ring) ha
      exact ⟨fun ε hε => let ⟨n₀, hn₀⟩ := hboth ε hε; ⟨n₀, fun n hn τ hτ => (hn₀ n hn τ hτ).1⟩,
        fun ε hε => let ⟨n₀, hn₀⟩ := hboth ε hε; ⟨n₀, fun n hn τ hτ => (hn₀ n hn τ hτ).2⟩⟩
    have hpt_tend : EarlyPertTendsto 1 S.P m (lv.se lamf) (fun n => (cn n).s0) cf.s0
        (fun n => earlyPt ϱ lv lamf α₀ (cn n) (pt0Of (cn n)) (un n))
        (earlyPt ϱ lv lamf α₀ cf (pt0Of cf) u) :=
      hPtTend (Q := lv.Q) (N := 1) (k := none) hQ2 le_rfl trivial hs0_lt_se.le
        (fun n => (hcf_all (cn n) (hcn n)).1.le) hlam_c
        (Real.rpow_pos_of_pos hQpos _).le hpt_0 (fun n => (hptF_ok (cn n) (hcn n) (un n) (hun n)).1)
        (fun s hs => ⟨(hcf_bd s hs).1, (hcf_bd s hs).2.1, (hcf_bd s hs).2.2.1, (hcf_bd s hs).2.2.2,
          fun _ => rfl, fieldCmLe_zero_rpow (Real.rpow_pos_of_pos hQpos _).le,
          fun _ => rfl, cmLe_zero (Real.rpow_pos_of_pos hQpos _).le⟩)
        (fun n s hs => ⟨((hcf_all (cn n) (hcn n)).2.2.2.2.2.1 s hs).1,
          ((hcf_all (cn n) (hcn n)).2.2.2.2.2.1 s hs).2.1,
          ((hcf_all (cn n) (hcn n)).2.2.2.2.2.1 s hs).2.2.1,
          ((hcf_all (cn n) (hcn n)).2.2.2.2.2.1 s hs).2.2.2,
          fun _ => rfl, fieldCmLe_zero_rpow (Real.rpow_pos_of_pos hQpos _).le,
          fun _ => rfl, cmLe_zero (Real.rpow_pos_of_pos hQpos _).le⟩)
        (fun s hs p hp => by dsimp only [earlyPt, restrictEarlyPertE]; simp only [hp, ↓reduceIte]; exact hcsm_0 s hs p hp)
        (fun n s hs p hp => by
          dsimp only [earlyPt, restrictEarlyPertE]; simp only [hp, ↓reduceIte]
          exact (hpt0Of (cn n) (hcn n)).1 s hs p hp)
        (fun s hs f A hf p hp => by
          dsimp only [earlyPt, restrictEarlyPertE]; simp only [hp, ↓reduceIte]; exact hlin_0 s hs f A hf p hp)
        (fun n s hs f A hf p hp => by
          dsimp only [earlyPt, restrictEarlyPertE]; simp only [hp, ↓reduceIte]
          exact (hpt0Of (cn n) (hcn n)).2.2.2 s hs f A hf p hp)
        (fun ε hε => by
          obtain ⟨n₁, hn₁⟩ := hcn_tend.2 ε hε
          obtain ⟨n₂, hn₂⟩ := hcrF_unif.1 ε hε
          refine ⟨max n₁ n₂, fun n hn τ hτ => ?_⟩
          have h1 := (hn₁ n ((le_max_left _ _).trans hn)).1 τ hτ
          exact ⟨h1.1, h1.2.2, h1.2.1,
            by refine ⟨contDiff_const, fun i _ _ => ?_⟩
               cases i with
               | zero => simp [hε.le]
               | succ k => rw [show (fun _ : ℝ × ℝ => (0 : ℝ × ℝ) - (0 : ℝ × ℝ)) = fun _ => 0 by ext _ <;> simp,
                   iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]; exact hε.le,
            cmLe_congr hP (fun _ _ => by ring) (cmLe_zero hε.le),
            hn₂ n ((le_max_right _ _).trans hn) τ hτ⟩)
    have hv_tend : UnifHmTendsto 1 S.P (m - 1)
        (fun n τ => vOf (cn n) (un n) (timeI (cn n).s0 (lv.se lamf) τ))
        (fun τ => vOf cf u (timeI cf.s0 (lv.se lamf) τ)) :=
      hSol_cont cn cf _ _ _ _ (fun _ => α₁) (fun _ => β₁) α₁ β₁ (lv.Q ^ Cq * b_I ^ 2) hcn hcf hcn_tend
        (fun n => (hptF_ok (cn n) (hcn n) (un n) (hun n)).1) hpt_0 hpt_tend
        (fun n => ⟨(hptF_ok (cn n) (hcn n) (un n) (hun n)).2.1, (hptF_ok (cn n) (hcn n) (un n) (hun n)).2.2⟩)
        hF_0_src hF_0_whm hcrF_unif.2 (fun _ _ => ⟨tendsto_const_nhds, tendsto_const_nhds⟩)
    exact early_contCyl_div_omega_tendsto hP hα₀.le hLpos hh_pos hbI_pos hs0_lt_se
      (fun n => (hcf_all (cn n) (hcn n)).1) hcn_tend.1
      (fun n => (hv_props (cn n) (hcn n) (un n) (hun n)).2.2.2.1) hv_0_whm hv_tend
      (fun n => hTI_apply (cn n) (hcn n) (un n) (hun n)) (hTI_apply cf hcf u hu)
  obtain ⟨wStar, hwStar, hwStar_cont⟩ := two_norm_quasilinear_iteration (Conv := Coeffs.Tendsto (lv.se lamf))
    hBI_closed h0BI (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hbI_pos.le
    hself hcontr hfirst hcont
  let ZpI : Coeffs → ℝ → ℝ × ℝ → ℝ := fun cf => decodeEarly lv lamf α₀ cf.s0 (wStar cf)
  refine ⟨ZpI, ?_, ?_⟩
  · intro cf hcf
    obtain ⟨hwB, hwFix, _, _, hwSym⟩ := hwStar cf hcf
    have hwS : wStar cf ∈ S_I := hwSym S_I hSI_closed h0SI (hodd_inv cf hcf)
    have hs0_lt_se := (hcf_all cf hcf).1
    obtain ⟨_, _, _, hlin0⟩ := hpt0Of cf hcf
    obtain ⟨hv_src, _, hv_mild, hv_whm, hv_tr⟩ := hv_props cf hcf (wStar cf) hwB
    have hZp_eq_v : ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        ZpI cf s p = vOf cf (wStar cf) s p := fun s hs p hp => by
      let τ : Icc (0 : ℝ) 1 := ⟨clamp01 ((s - cf.s0) / (lv.se lamf - cf.s0)), clamp01_mem _⟩
      have hdiv : (s - cf.s0) / (lv.se lamf - cf.s0) ∈ Icc (0 : ℝ) 1 := by
        have hpos : 0 < lv.se lamf - cf.s0 := by linarith
        exact ⟨div_nonneg (by linarith [hs.1]) hpos.le, (div_le_one hpos).2 (by linarith [hs.2])⟩
      have ht_eq : timeI cf.s0 (lv.se lamf) τ.1 = s := by
        dsimp only [τ, timeI]; rw [clamp01_eq_self hdiv]
        have hne : lv.se lamf - cf.s0 ≠ 0 := by linarith
        field_simp [hne]; ring
      have hfix_τ : wStar cf τ = T_I cf (wStar cf) τ := by rw [hwFix]
      have hhm := HmLe_smul (lv.omega lamf α₀ s)⁻¹ (HmLe_mono_m (Nat.sub_le m 1) (hv_whm s hs))
      rw [abs_of_pos (inv_pos.2 (hω_pos s)), mul_left_comm, inv_mul_cancel₀ (hω_pos s).ne', mul_one] at hhm
      have hper : PerX 1 (fun q => (lv.omega lamf α₀ s)⁻¹ * vOf cf (wStar cf) s q) := fun q => by
        have hp1 := hv_src.per s hs q; simp only [Nat.cast_one] at hp1; dsimp only; rw [hp1]
      have hco : ContinuousOn (fun q => (lv.omega lamf α₀ s)⁻¹ * vOf cf (wStar cf) s q) (univ ×ˢ S.P.E) :=
        continuousOn_const.mul (hv_src.cont s hs)
      dsimp only [ZpI, decodeEarly]
      change lv.omega lamf α₀ s * cylHmRep (wStar cf τ) p = vOf cf (wStar cf) s p
      rw [hfix_τ, hTI_apply cf hcf (wStar cf) hwB τ, ht_eq,
        cylHmRep_ofFn_eq_of_continuousOn le_rfl hP (by omega) hbI_pos.le hper hco hhm ⟨trivial, hp⟩]
      field_simp [(hω_pos s).ne']
    refine ⟨fun s hs => ?_, fun s hs => ?_, ?_, ?_, ?_⟩
    · have hg_s := (decodeEarly_slice_bounds hP hm hSob3 hSob1 hα₀.le hLpos hh_pos hbI_pos hwB hs).2.1
      refine ⟨hg_s.per, fun p => ?_, hg_s.c1.continuousOn⟩
      dsimp only [ZpI, decodeEarly]
      rw [hwS ⟨clamp01 ((s - cf.s0) / (lv.se lamf - cf.s0)), clamp01_mem _⟩ p]; ring
    · exact HmLe_congr_E (fun p hp => (hZp_eq_v s hs p hp).symm) (hv_whm s hs)
    · exact decodeEarly_hmContOn le_rfl hP (by omega) lv lamf α₀ cf.s0 (wStar cf)
    · intro s₁ hs₁ s₂ hs₂ p hp
      obtain ⟨hi, heq⟩ := hv_mild s₁ hs₁ s₂ hs₂ p hp
      have hsub : uIcc s₁ s₂ ⊆ Icc cf.s0 (lv.se lamf) := uIcc_subset_Icc hs₁ hs₂
      have hae : EqOn (fun σ => graphF ϱ none S.P (cf.lam σ) (cf.Bhat σ) (fun _ => 0) (ZpI cf σ) p)
          (fun σ => earlyRHS ϱ S.P cf (earlyPt ϱ lv lamf α₀ cf (pt0Of cf) (wStar cf))
            (earlyF ϱ lv lamf α₀ cf (wStar cf)) σ (vOf cf (wStar cf) σ) p) (uIcc s₁ s₂) := fun σ hσ => by
        have hσI := hsub hσ
        have hg_b := (decodeEarly_slice_bounds hP hm hSob3 hSob1 hα₀.le hLpos hh_pos hbI_pos hwB hσI).2.1
        have hlin_s := hlin0 σ hσI (ZpI cf σ) b_I
          ⟨hg_b.per, hg_b.c1, HmLe_mono_m (Nat.sub_le m 1) hg_b.bound⟩ p hp
        have hv_eq_dx : dx (vOf cf (wStar cf) σ) p = dx (ZpI cf σ) p := by
          dsimp only [dx]; congr 1; ext x; exact (hZp_eq_v σ hσI (x, p.2) hp).symm
        have hflat_eq : flatL ϱ S.P (cf.lam σ) (cf.B σ) (vOf cf (wStar cf) σ) p =
            flatL ϱ S.P (cf.lam σ) (cf.B σ) (ZpI cf σ) p := by
          dsimp only [flatL, linF]
          have h1 : (fun x => graphAZ ϱ none S.P (cf.lam σ) (cf.B σ) (fun _ => 0) (fun _ => 0) (x, p.2) *
              vOf cf (wStar cf) σ (x, p.2)) =
            fun x => graphAZ ϱ none S.P (cf.lam σ) (cf.B σ) (fun _ => 0) (fun _ => 0) (x, p.2) *
              ZpI cf σ (x, p.2) := funext fun x => by rw [hZp_eq_v σ hσI (x, p.2) hp]
          have h2 := dxT_congr_E ϱ none (cf.lam σ) hP (fun _ => 0)
            (q₁ := fun q => S.P.p q.2 * vOf cf (wStar cf) σ q)
            (q₂ := fun q => S.P.p q.2 * ZpI cf σ q)
            (fun q hq => by rw [hZp_eq_v σ hσI q hq])
          rw [h1, h2, hZp_eq_v σ hσI p hp]
        have hR_eq : (pt0Of cf).R σ (vOf cf (wStar cf) σ) p = (pt0Of cf).R σ (ZpI cf σ) p := by
          have hsub_R := (hpt0Of cf hcf).2.2.1.R_lin σ hσI (vOf cf (wStar cf) σ) (ZpI cf σ) (-1 : ℝ) p hp
          have h0_hm : HmLe 1 S.P (m - 1) (fun q => vOf cf (wStar cf) σ q + (-1 : ℝ) * ZpI cf σ q) 0 :=
            HmLe_congr_E (fun q hq => by rw [hZp_eq_v σ hσI q hq]; ring) (HmLe_zero_fun _ _ _ _)
          have hper_d : PerX 1 (fun q => vOf cf (wStar cf) σ q + (-1 : ℝ) * ZpI cf σ q) := fun q => by
            have hp1 := hv_src.per σ hσI q; have hp2 := hg_b.per q; simp only [Nat.cast_one] at hp1 hp2
            dsimp only [ZpI] at hp2 ⊢
            change vOf cf (wStar cf) σ (q.1 + 2 * π * 1, q.2) + (-1 : ℝ) * decodeEarly lv lamf α₀ cf.s0 (wStar cf) σ (q.1 + 2 * π * 1, q.2) =
              vOf cf (wStar cf) σ q + (-1 : ℝ) * decodeEarly lv lamf α₀ cf.s0 (wStar cf) σ q
            rw [hp1, hp2]
          have hco_d : ContinuousOn (fun q => vOf cf (wStar cf) σ q + (-1 : ℝ) * ZpI cf σ q) (univ ×ˢ S.P.E) :=
            (hv_src.cont σ hσI).add (continuousOn_const.mul hg_b.c1.continuousOn)
          obtain ⟨hRp, hRc, hRh⟩ := (hpt0Of cf hcf).2.2.1.R_bd σ hσI (m - 1) (Or.inl rfl) _ 0 hper_d hco_d h0_hm
          rw [mul_zero] at hRh
          obtain ⟨C0, _, hSob0⟩ := sobolevRep_cmLe hP 0
          have hrep0 := sobolevRep_eq_of_continuousOn le_rfl hP le_rfl hRp hRc (HmLe_mono_m (by omega : 2 ≤ m - 1) hRh) ⟨trivial, hp⟩
          have hcm0 := (hSob0 1 _ 0 le_rfl le_rfl (HmLe_mono_m (by omega : 2 ≤ m - 1) hRh)).2 0 le_rfl p ⟨trivial, hp⟩
          rw [norm_iteratedFDerivWithin_zero, hrep0, Real.norm_eq_abs, mul_zero] at hcm0
          have hzero : (pt0Of cf).R σ (fun q => vOf cf (wStar cf) σ q + (-1 : ℝ) * ZpI cf σ q) p = 0 :=
            abs_nonpos_iff.1 hcm0
          linarith
        dsimp only [earlyRHS, earlyPt, restrictEarlyPertE, earlyCr, earlyF]
        simp only [hσI, hp, ↓reduceIte, maskE_eq_of_mem hp]
        rw [hflat_eq, hv_eq_dx, hR_eq]
        dsimp only [ZpI] at hlin_s ⊢
        have hquad_def : quadQ ϱ none S.P (cf.lam σ) (cf.Bhat σ) (fun _ => 0) (fun _ => 0)
              (decodeEarly lv lamf α₀ cf.s0 (wStar cf) σ) p =
            graphF ϱ none S.P (cf.lam σ) (cf.Bhat σ) (fun _ => 0)
              (fun q => (0 : ℝ) + decodeEarly lv lamf α₀ cf.s0 (wStar cf) σ q) p -
            graphF ϱ none S.P (cf.lam σ) (cf.Bhat σ) (fun _ => 0) (fun _ => 0) p -
            linF ϱ none S.P (cf.lam σ) (cf.Bhat σ) (fun _ => 0) (fun _ => 0)
              (decodeEarly lv lamf α₀ cf.s0 (wStar cf) σ) p +
            transportCoeff ϱ none S.P (cf.lam σ) (cf.Bhat σ) (fun _ => 0) (fun _ => 0)
              (decodeEarly lv lamf α₀ cf.s0 (wStar cf) σ) p *
              dx (decodeEarly lv lamf α₀ cf.s0 (wStar cf) σ) p := rfl
        have h0_plus : (fun q => (0 : ℝ) + decodeEarly lv lamf α₀ cf.s0 (wStar cf) σ q) =
            decodeEarly lv lamf α₀ cf.s0 (wStar cf) σ := by ext q; ring
        rw [hquad_def, h0_plus, graphF_zero_eq_zero ϱ hP, hlin_s]; ring
      constructor
      · rw [intervalIntegrable_iff] at hi ⊢
        exact hi.congr_fun_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun σ hσ =>
          (hae (uIoc_subset_uIcc hσ)).symm)
      · rw [intervalIntegral.integral_congr hae, ← heq,
          hZp_eq_v s₂ hs₂ p hp, hZp_eq_v s₁ hs₁ p hp]
    · have hse_mem : lv.se lamf ∈ Icc cf.s0 (lv.se lamf) := ⟨hs0_lt_se.le, le_rfl⟩
      exact HmLe_congr_E (fun p hp => by rw [hZp_eq_v _ hse_mem p hp]) hv_tr
  · intro cn cf hcn hcf hcn_tend
    exact decodeEarly_unif_tendsto hP hm hα₀.le hLpos hh_pos hbI_pos
      (hcf_all cf hcf).1 (fun n => (hcf_all (cn n) (hcn n)).1) hcn_tend.1
      (hwStar cf hcf).1 (hwStar_cont cn cf hcn hcf hcn_tend)

end SQG.NonlinClose
