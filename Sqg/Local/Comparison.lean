/-
Proof of Lemma 4.3 (`l:comparison`, `sqg.tex` lines 705–800):
  `∫_{Ω_D(t)} |q - W|² dz ≤ exp (-𝓜 / 8)` for all `t ∈ [0, T]`.

Structure:
1. Localized `Kd` `L²` and `L^p` bounds (`Kd_q_sub_W_L2_bound`, `Kd_tail_hi_L2_bound`,
   `Kd_tail_Lp_bound`) using `Kd_sub_local`, `Kd_eq_of_eq_on`, `Kd_L2_bound`, `CZ_Kd_Lp_bound`.
2. One-step energy inequality (`one_step_E_tilde`) via `integral_material_deriv` across the three
   pieces `[0, t0]`, `[t0, te]`, `[te, T]` of `StripOutput.Good.pieces`.
3. One-step mass inequality (`one_step_m_tilde`) via `transport_test_integral` with `α_i * β_i`.
4. Factorial Grönwall iteration (`factorial_gronwall`) + parameter scale lemma + `comparison_proof`.
-/
import Sqg.Local.CompMass

open Real Set MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace SQG

namespace Local

/-! ### 4. Factorial Grönwall iteration and `comparison_proof` -/

/-- Factorial Grönwall iteration: if `A 0 t ≤ C0` and `A (i + 1) t ≤ K0 * ∫_0^t A i s ds + B0`
for continuous nonnegative `A i` on `[0, T]`, then
`A i t ≤ C0 * (K0 * t)^i / i! + B0 * exp (K0 * t)` for all `i : ℕ` and `t ∈ [0, T]`. -/
lemma factorial_gronwall {T C0 K0 B0 : ℝ} (_hT : 0 ≤ T) (_hC0 : 0 ≤ C0) (hK0 : 0 ≤ K0) (_hB0 : 0 ≤ B0)
    {A : ℕ → ℝ → ℝ}
    (hcont : ∀ i, ContinuousOn (A i) (Icc 0 T))
    (h0 : ∀ t ∈ Icc 0 T, A 0 t ≤ C0)
    (hstep : ∀ i, ∀ t ∈ Icc 0 T, A (i + 1) t ≤ K0 * (∫ s in (0 : ℝ)..t, A i s) + B0) :
    ∀ i : ℕ, ∀ t ∈ Icc 0 T,
      A i t ≤ C0 * (K0 * t) ^ i / (i.factorial : ℝ) +
        B0 * ∑ k ∈ Finset.range i, (K0 * t) ^ k / (k.factorial : ℝ) := by
  have hint_pow : ∀ (k : ℕ) (t : ℝ), 0 ≤ t →
      K0 * ∫ s in (0 : ℝ)..t, (K0 * s) ^ k / (k.factorial : ℝ) =
        (K0 * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    intro k t _
    have hrew : (fun s => (K0 * s) ^ k / (k.factorial : ℝ)) =
        fun s => (K0 ^ k / (k.factorial : ℝ)) * s ^ k := funext fun s => by rw [mul_pow]; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
    rw [mul_pow, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hfac, hk1]; ring
  intro i
  induction i with
  | zero =>
    intro t ht
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
      Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    exact h0 t ht
  | succ i ih =>
    intro t ht
    have hsum_cont : ∀ m : ℕ, Continuous (fun s => ∑ k ∈ Finset.range m, (K0 * s) ^ k / (k.factorial : ℝ)) :=
      fun m => continuous_finsetSum _ fun k _ => ((continuous_const.mul continuous_id).pow k).div_const _
    have hsum_int : ∀ m : ℕ, ∫ s in (0 : ℝ)..t, (∑ k ∈ Finset.range m, (K0 * s) ^ k / (k.factorial : ℝ)) =
        ∑ k ∈ Finset.range m, ∫ s in (0 : ℝ)..t, (K0 * s) ^ k / (k.factorial : ℝ) := fun m =>
      intervalIntegral.integral_finsetSum fun k _ =>
        (((continuous_const.mul continuous_id).pow k).div_const _).intervalIntegrable 0 t
    have hmono : ∫ s in (0 : ℝ)..t, A i s ≤
        ∫ s in (0 : ℝ)..t, (C0 * (K0 * s) ^ i / (i.factorial : ℝ) +
          B0 * ∑ k ∈ Finset.range i, (K0 * s) ^ k / (k.factorial : ℝ)) := by
      have hL : IntervalIntegrable (A i) volume 0 t :=
        ContinuousOn.intervalIntegrable_of_Icc ht.1 ((hcont i).mono (Icc_subset_Icc_right ht.2))
      have hR : IntervalIntegrable (fun s => C0 * (K0 * s) ^ i / (i.factorial : ℝ) +
          B0 * ∑ k ∈ Finset.range i, (K0 * s) ^ k / (k.factorial : ℝ)) volume 0 t :=
        ((((continuous_const.mul ((continuous_const.mul continuous_id).pow i)).div_const _).add
          (continuous_const.mul (hsum_cont i))).intervalIntegrable 0 t)
      exact intervalIntegral.integral_mono_on ht.1 hL hR fun s hs => ih s ⟨hs.1, hs.2.trans ht.2⟩
    have hR1_iv : IntervalIntegrable (fun s => C0 * (K0 * s) ^ i / (i.factorial : ℝ)) volume 0 t :=
      ((continuous_const.mul ((continuous_const.mul continuous_id).pow i)).div_const _).intervalIntegrable 0 t
    have hR2_iv : IntervalIntegrable (fun s => B0 * ∑ k ∈ Finset.range i, (K0 * s) ^ k / (k.factorial : ℝ))
        volume 0 t :=
      (continuous_const.mul (hsum_cont i)).intervalIntegrable 0 t
    rw [intervalIntegral.integral_add hR1_iv hR2_iv] at hmono
    have hT1 : K0 * ∫ s in (0 : ℝ)..t, C0 * (K0 * s) ^ i / (i.factorial : ℝ) =
        C0 * (K0 * t) ^ (i + 1) / ((i + 1).factorial : ℝ) := by
      have heq : (fun s => C0 * (K0 * s) ^ i / (i.factorial : ℝ)) =
          fun s => C0 * ((K0 * s) ^ i / (i.factorial : ℝ)) := funext fun s => by ring
      rw [heq, intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm K0 C0, mul_assoc,
        hint_pow i t ht.1]; ring
    have hT2 : K0 * (∫ s in (0 : ℝ)..t, B0 * ∑ k ∈ Finset.range i, (K0 * s) ^ k / (k.factorial : ℝ)) + B0 =
        B0 * ∑ k ∈ Finset.range (i + 1), (K0 * t) ^ k / (k.factorial : ℝ) := by
      rw [intervalIntegral.integral_const_mul, hsum_int i,
        ← mul_assoc, mul_comm K0 B0, mul_assoc, Finset.mul_sum]
      have hsum_eq : ∑ k ∈ Finset.range i, K0 * ∫ s in (0 : ℝ)..t, (K0 * s) ^ k / (k.factorial : ℝ) =
          ∑ k ∈ Finset.range i, (K0 * t) ^ (k + 1) / ((k + 1).factorial : ℝ) :=
        Finset.sum_congr rfl fun k _ => hint_pow k t ht.1
      rw [hsum_eq, Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      ring
    have hst := hstep i t ht
    have hmul := mul_le_mul_of_nonneg_left hmono hK0
    rw [mul_add] at hmul
    linarith only [hst, hmul, hT1, hT2]

/-- Helper: `log x ^ 2 ≤ 16 * √x` for all `x ≥ 1`. -/
private lemma log_sq_le_sixteen_sqrt {x : ℝ} (hx : 1 ≤ x) : log x ^ 2 ≤ 16 * √x := by
  have hx0 : 0 < x := by linarith
  have hq_pos : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hlog_nn : 0 ≤ log x := log_nonneg hx
  have hlog4 : log x = 4 * log (x ^ (1 / 4 : ℝ)) := by
    rw [Real.log_rpow hx0]; ring
  have hle : log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hq_pos
    linarith only [hlog4, h1]
  have hsq : log x ^ 2 ≤ (4 * x ^ (1 / 4 : ℝ)) ^ 2 :=
    sq_le_sq' (by linarith only [hlog_nn, hq_pos]) hle
  have hpow : (4 * x ^ (1 / 4 : ℝ)) ^ 2 = 16 * √x := by
    rw [mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hx0.le]
    norm_num
  linarith only [hsq, hpow]

/-- Helper: `exp (-a) ≤ 1 / (a ^ 2 / 2)` is not even needed; `x ^ k ≤ k! * exp x` suffices,
and for `rpow` with possibly negative `C` from an external bound: `(C * p)^p ≤ (max |C| 1 * p)^p`. -/
private lemma rpow_abs_le_max {C p : ℝ} (hp : 2 ≤ p) :
    (C * p) ^ p ≤ (max |C| 1 * p) ^ p := by
  have hp_pos : 0 < p := by linarith
  have hle : |C| * p ≤ max |C| 1 * p := mul_le_mul_of_nonneg_right (le_max_left _ _) hp_pos.le
  by_cases hC : 0 ≤ C
  · have hCeq : C * p = |C| * p := by rw [abs_of_nonneg hC]
    rw [hCeq]
    exact Real.rpow_le_rpow (mul_nonneg (abs_nonneg C) hp_pos.le) hle hp_pos.le
  · push Not at hC
    have hneg : C * p < 0 := mul_neg_of_neg_of_pos hC hp_pos
    have hpos : 0 < |C| * p := mul_pos (abs_pos.mpr hC.ne) hp_pos
    have habs : (C * p) ^ p ≤ (|C| * p) ^ p := by
      rw [Real.rpow_def_of_neg hneg, Real.rpow_def_of_pos hpos]
      have hlog : log (C * p) = log (|C| * p) := by
        rw [← Real.log_abs, abs_mul, abs_of_pos hp_pos]
      rw [hlog]
      nlinarith only [Real.cos_le_one (p * π), exp_pos (log (|C| * p) * p)]
    exact habs.trans (Real.rpow_le_rpow hpos.le hle hp_pos.le)

private lemma Q_pow_eq_exp {lv : Level} (hQ : lv.Q = exp (log lv.L ^ 2)) (k : ℕ) :
    lv.Q ^ k = exp ((k : ℝ) * log lv.L ^ 2) := by
  rw [hQ, ← Real.exp_natCast_mul]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2000 in
set_option linter.constructorNameAsVariable false in
/-- **Lemma 4.3** (`l:comparison`, `sqg.tex` lines 705–800):
for all large `L1`, `ComparisonAt ϱ W K τ cε Cp L1`. -/
theorem comparison_proof (ϱ : GevreyBump) (W : WaveConsts) (K : OldConsts) (τ cε Cp : ℝ)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hcε : 0 < cε) :
    ∀ᶠ L1 in atTop, ComparisonAt ϱ W K τ cε Cp L1 := by
  -- Extract all external constants ONCE (independent of `L1, j, D, o`):
  obtain ⟨C1, _, hC1_pos, _, hgrad_rect⟩ := rectCutoff_grad_bounds
  obtain ⟨Ck, hCk1, hvk⟩ := velKernel_norm_le_cell
  obtain ⟨CCZ_raw, hCZ_raw⟩ := velocity_Lp_bound
  set CCZ : ℝ := max |CCZ_raw| 1
  have hCCZ1 : 1 ≤ CCZ := le_max_right _ _
  have hCZ : ∀ p : ℝ, 3 ≤ p → ∀ (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ × ℝ), ContDiff ℝ ∞ f →
      Periodic2 f → IsSQGVelocity f u →
      ∫ z in cell, ‖u z‖ ^ p ≤ (CCZ * p) ^ p * ∫ z in cell, |f z| ^ p := by
    intro p hp f u hf hper hu
    exact (hCZ_raw p hp f u hf hper hu).trans (mul_le_mul_of_nonneg_right
      (rpow_abs_le_max (by linarith)) (setIntegral_nonneg Repr.measurableSet_cell fun _ _ => by positivity))
  obtain ⟨CL2_raw, hKdL2_raw⟩ := Kd_L2_bound ϱ
  set C_L2 : ℝ := max CL2_raw 1
  have hCL2_ge1 : 1 ≤ C_L2 := le_max_right _ _
  have hKdL2 : ∀ d : ℝ, 0 < d → ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      Integrable (fun z => ‖Kd ϱ d f z‖ ^ 2) ∧ ∫ z, ‖Kd ϱ d f z‖ ^ 2 ≤ C_L2 * ∫ z, f z ^ 2 := by
    intro d hd f hf hsupp
    obtain ⟨hi, hle⟩ := hKdL2_raw d hd f hf hsupp
    exact ⟨hi, hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (integral_nonneg fun _ => sq_nonneg _))⟩
  obtain ⟨CKdLp_raw, hKdLp_raw⟩ := CZ_Kd_Lp_bound ϱ
  set C_KdLp : ℝ := max |CKdLp_raw| 1
  have hCKdLp1 : 1 ≤ C_KdLp := le_max_right _ _
  have hKdLp : ∀ d : ℝ, 0 < d → ∀ p : ℝ, 2 ≤ p → ∀ f : ℝ × ℝ → ℝ,
      ContDiff ℝ 1 f → HasCompactSupport f →
      Integrable (fun z => ‖Kd ϱ d f z‖ ^ p) ∧
      ∫ z, ‖Kd ϱ d f z‖ ^ p ≤ (C_KdLp * p) ^ p * ∫ z, |f z| ^ p := by
    intro d hd p hp f hf hsupp
    obtain ⟨hi, hle⟩ := hKdLp_raw d hd p hp f hf hsupp
    exact ⟨hi, hle.trans (mul_le_mul_of_nonneg_right (rpow_abs_le_max hp)
      (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _))⟩
  -- Derivative bound on `monoStep`:
  have hdm_ex : ∃ K1_mono : ℝ, 1 ≤ K1_mono ∧ ∀ s : ℝ, |deriv monoStep s| ≤ K1_mono := by
    have hcont : Continuous (deriv monoStep) :=
      (contDiff_infty_iff_deriv.mp contDiff_monoStep).2.continuous
    obtain ⟨B, hB⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max B 1, le_max_right _ _, fun s => ?_⟩
    by_cases hs0 : s ∈ Icc (0 : ℝ) 1
    · have := hB s hs0; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
    · have hdm0 : deriv monoStep s = 0 := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hs0
        rcases hs0 with hlt | hgt
        · have hev : monoStep =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
            filter_upwards [Iio_mem_nhds hlt] with x hx; exact monoStep_of_nonpos hx.le
          rw [hev.deriv_eq, deriv_const]
        · have hev : monoStep =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
            filter_upwards [Ioi_mem_nhds hgt] with x hx; exact monoStep_of_one_le hx.le
          rw [hev.deriv_eq, deriv_const]
      rw [hdm0, abs_zero]; positivity
  obtain ⟨K1_mono, hK1m1, hdm_bd⟩ := hdm_ex
  -- Collect `BasicScales` and `OldMassAt` thresholds:
  obtain ⟨L_bs, hL_bs_ge2, hL_bs⟩ := exists_basicScales K
  obtain ⟨L_om, hL_om⟩ := Filter.eventually_atTop.mp (old_mass_proof ϱ K τ W.gamma cε Cp hτ hτ1 W.gamma_pos hcε)
  -- Define a single master constant `C_big ≥ 10`:
  set C_big : ℝ :=
    max (max (max C1 Ck) (max CCZ (max C_L2 C_KdLp)))
        (max (max K1_mono (max Cp 0)) (max W.gamma⁻¹ (max cε⁻¹ 1))) + 10
  have hCbig10 : 10 ≤ C_big := by
    have : 1 ≤ max (max (max C1 Ck) (max CCZ (max C_L2 C_KdLp)))
        (max (max K1_mono (max Cp 0)) (max W.gamma⁻¹ (max cε⁻¹ 1))) :=
      by simp only [le_max_iff, le_refl, or_true]
    dsimp only [C_big]; linarith only [this]
  have hC1_le : C1 ≤ C_big := by
    dsimp only [C_big]
    refine le_add_of_le_of_nonneg ?_ (by norm_num)
    simp only [le_max_iff, le_refl, true_or]
  have hCk_le : Ck ≤ C_big := by
    dsimp only [C_big]
    refine le_add_of_le_of_nonneg ?_ (by norm_num)
    simp only [le_max_iff, le_refl, true_or, or_true]
  have hCCZ_le : CCZ ≤ C_big := by
    dsimp only [C_big]
    refine le_add_of_le_of_nonneg ?_ (by norm_num)
    simp only [le_max_iff, le_refl, true_or, or_true]
  have hCL2_le : C_L2 ≤ C_big := by
    dsimp only [C_big]
    refine le_add_of_le_of_nonneg ?_ (by norm_num)
    simp only [le_max_iff, le_refl, true_or, or_true]
  have hCKdLp_le : C_KdLp ≤ C_big := by
    dsimp only [C_big]
    refine le_add_of_le_of_nonneg ?_ (by norm_num)
    simp only [le_max_iff, le_refl, true_or, or_true]
  have hK1m_le : K1_mono ≤ C_big := by
    dsimp only [C_big]
    refine le_add_of_le_of_nonneg ?_ (by norm_num)
    simp only [le_max_iff, le_refl, true_or, or_true]
  have hCp_le : max Cp 0 ≤ C_big := by
    dsimp only [C_big]
    refine le_add_of_le_of_nonneg ?_ (by norm_num)
    simp only [le_max_iff, le_refl, true_or, or_true]
  have hγinv_le : W.gamma⁻¹ ≤ C_big := by
    dsimp only [C_big]
    refine le_add_of_le_of_nonneg ?_ (by norm_num)
    simp only [le_max_iff, le_refl, true_or, or_true]
  have hcεinv_le : cε⁻¹ ≤ C_big := by
    dsimp only [C_big]
    refine le_add_of_le_of_nonneg ?_ (by norm_num)
    simp only [le_max_iff, le_refl, true_or, or_true]
  -- Choose threshold `L0` large enough for all asymptotic inequalities:
  let L_const : ℝ := (1000000 * C_big ^ 4 + 1000000) ^ 2 + exp (√(|log (10000 * C_big ^ 5 + 100)| + 100))
  let L0 : ℝ := max (max L_bs L_om) (max L_const 10000)
  rw [Filter.eventually_atTop]
  refine ⟨L0, fun L1 hL1 j hj D h m_ord Ci Bi lamf hi o hM_hi hF_hi ho hV0 hV1 hq0 => ?_⟩
  set lv := level L1 j
  have hL1_bs : L_bs ≤ L1 := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL1)
  have hL1_om : L_om ≤ L1 := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL1)
  have hL1_const : L_const ≤ L1 := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL1)
  have hL1_10000 : 10000 ≤ L1 := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL1)
  have hs : BasicScales K lv := hL_bs L1 hL1_bs j hj
  have hOM : OldMassBound lv D := hL_om L1 hL1_om j hj D h
  have hQ1 : 1 ≤ lv.Q := by linarith [hs.Q_ge_two]
  -- Abstract `M = lv.calM`, `Ds = lv.Dstar`, `dd = lv.d`, `Rb = lv.Rb` as opaque variables to keep `whnf` instantaneous!
  obtain ⟨M, hM_eq⟩ : ∃ M : ℝ, M = lv.calM := ⟨lv.calM, rfl⟩
  obtain ⟨Ds, hDs_eq⟩ : ∃ Ds : ℝ, Ds = lv.Dstar := ⟨lv.Dstar, rfl⟩
  obtain ⟨dd, hdd_eq⟩ : ∃ dd : ℝ, dd = lv.d := ⟨lv.d, rfl⟩
  obtain ⟨Rb, hRb_eq⟩ : ∃ Rb : ℝ, Rb = lv.Rb := ⟨lv.Rb, rfl⟩
  have hM_ge2 : 2 ≤ M := by rw [hM_eq]; exact hs.calM_ge_two
  have hM_pos : 0 < M := by linarith only [hM_ge2]
  have hL_ge : L1 ≤ lv.L := Params.L1_le_L L1 j (by linarith) (by omega)
  have hl_ge : L1 ≤ lv.l := Params.L1_le_L L1 (j - 1) (by linarith) (by omega)
  have hL_ge_const : L_const ≤ lv.L := hL1_const.trans hL_ge
  have hl_ge_10000 : 10000 ≤ lv.l := hL1_10000.trans hl_ge
  -- Key lower bound `10000 * C_big ^ 5 + 100 ≤ lv.Q`:
  have hQ_big : 10000 * C_big ^ 5 + 100 ≤ lv.Q := by
    have hlog_ge : √(|log (10000 * C_big ^ 5 + 100)| + 100) ≤ log lv.L := by
      have h1 : exp (√(|log (10000 * C_big ^ 5 + 100)| + 100)) ≤ L_const := by
        dsimp only [L_const]; linarith [sq_nonneg (1000000 * C_big ^ 4 + 1000000)]
      calc √(|log (10000 * C_big ^ 5 + 100)| + 100)
          = log (exp (√(|log (10000 * C_big ^ 5 + 100)| + 100))) := (log_exp _).symm
        _ ≤ log lv.L := log_le_log (exp_pos _) (h1.trans hL_ge_const)
    have hsq : |log (10000 * C_big ^ 5 + 100)| + 100 ≤ log lv.L ^ 2 := by
      have hnn : 0 ≤ |log (10000 * C_big ^ 5 + 100)| + 100 := by positivity
      calc |log (10000 * C_big ^ 5 + 100)| + 100
          = √(|log (10000 * C_big ^ 5 + 100)| + 100) ^ 2 := (sq_sqrt hnn).symm
        _ ≤ log lv.L ^ 2 := sq_le_sq' (by linarith [sqrt_nonneg (|log (10000 * C_big ^ 5 + 100)| + 100)]) hlog_ge
    have hpos_val : 0 < 10000 * C_big ^ 5 + 100 := by positivity
    calc 10000 * C_big ^ 5 + 100 = exp (log (10000 * C_big ^ 5 + 100)) := (exp_log hpos_val).symm
      _ ≤ exp (log lv.L ^ 2) := exp_le_exp.mpr (by linarith [le_abs_self (log (10000 * C_big ^ 5 + 100))])
      _ = lv.Q := rfl
  -- Exponential representation of all large powers of `lv.Q` (ZERO `npowRec` unfolding!):
  have hQ_def : lv.Q = exp (log lv.L ^ 2) := rfl
  have hQ_exp1 : lv.Q = exp (1 * log lv.L ^ 2) := by rw [hQ_def, one_mul]
  have hexp_mono : ∀ (a b : ℝ), a ≤ b → exp (a * log lv.L ^ 2) ≤ exp (b * log lv.L ^ 2) :=
    fun a b hab => exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (sq_nonneg _))
  have hQ_pow_le_exp : ∀ (k : ℕ) (b : ℝ), (k : ℝ) ≤ b → lv.Q ^ k ≤ exp (b * log lv.L ^ 2) :=
    fun k b hkb => by rw [Q_pow_eq_exp hQ_def k]; exact hexp_mono k b hkb
  have hpow_le : ∀ (a b : ℕ), a ≤ b → lv.Q ^ a ≤ lv.Q ^ b := fun a b hab => pow_le_pow_right₀ hQ1 hab
  have hQ_le_pow : ∀ (k : ℕ), 1 ≤ k → lv.Q ≤ lv.Q ^ k := fun k hk =>
    (pow_one lv.Q).symm.le.trans (hpow_le 1 k hk)
  have hpow_add : ∀ (x : ℝ) (a b c : ℕ), a + b = c → x ^ a * x ^ b = x ^ c := fun x a b c h => by
    rw [← pow_add, h]
  have hM_exp : M = exp (10000 * log lv.L ^ 2) := by
    rw [hM_eq]; unfold Level.calM
    have h1 := Q_pow_eq_exp hQ_def 10000; norm_num at h1; exact h1
  have hQ50000_D : exp (50000 * log lv.L ^ 2) ≤ lv.D := by
    have h1 := hs.Q_pow_le_D
    rw [Q_pow_eq_exp hQ_def 50000] at h1
    norm_num at h1; exact h1
  have hRb_exp : Rb = lv.D * exp (1000 * log lv.L ^ 2) := by
    rw [hRb_eq]; unfold Level.Rb
    have h1 := Q_pow_eq_exp hQ_def 1000; norm_num at h1; rw [h1]
  have hQ_le_D : lv.Q ≤ lv.D := by
    rw [hQ_exp1]; exact (hexp_mono 1 50000 (by norm_num)).trans hQ50000_D
  have hM_pow5_D : M ^ 5 ≤ lv.D := by
    rw [hM_exp, ← Real.exp_natCast_mul]
    have h1 : (5 : ℕ) * (10000 * log lv.L ^ 2) = 50000 * log lv.L ^ 2 := by push_cast; ring
    rw [h1]; exact hQ50000_D
  have hQ500_le_M : lv.Q ^ 500 ≤ M := by
    rw [hM_exp]; exact hQ_pow_le_exp 500 10000 (by norm_num)
  have hQ110_le_D : lv.Q ^ 110 ≤ lv.D :=
    (hQ_pow_le_exp 110 50000 (by norm_num)).trans hQ50000_D
  have hM_le_D : M ≤ lv.D := by
    rw [hM_exp]; exact (hexp_mono 10000 50000 (by norm_num)).trans hQ50000_D
  have hD_pos : 0 < lv.D := by linarith [hs.D_ge_two]
  have hD1 : 1 ≤ lv.D := by linarith [hs.D_ge_two]
  have hDs_ge_D2 : lv.D ^ 2 ≤ Ds := by
    rw [hDs_eq]; unfold Level.Dstar; exact pow_le_pow_right₀ hD1 (by decide)
  have hDs_pos : 0 < Ds := by linarith [sq_pos_of_pos hD_pos]
  have hsqrtM_exp : √M = exp (5000 * log lv.L ^ 2) := by
    rw [hM_exp, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
  -- Crucial bound `lv.delta D.F t * Ds * lv.Bstar D.F t ≤ 1 / 100`:
  have hδDsB : ∀ t ∈ Icc 0 lv.T, lv.delta D.F t * Ds * lv.Bstar D.F t ≤ 1 / 100 := by
    intro t ht
    have hdb := delta_bounds_of_scales h.old hs ht
    have hL_le_D : lv.L ≤ lv.D := hs.L_le_Q.trans hQ_le_D
    have hD_eq : lv.D = exp (0.001 * √lv.l) := rfl
    have hDs_exp : Ds = exp (0.1 * √lv.l) := by
      rw [hDs_eq]; unfold Level.Dstar; rw [hD_eq, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have hB_le_D : lv.Bstar D.F t ≤ lv.D := hdb.2.2.2.2.1.trans hQ110_le_D
    have hδ_le : lv.delta D.F t ≤ exp (-√lv.l) * exp (0.001 * √lv.l) := by
      have hw_eq : lv.w = exp (-√lv.l) := rfl
      calc lv.delta D.F t ≤ lv.w * lv.L := hdb.2.1
        _ ≤ lv.w * lv.D := mul_le_mul_of_nonneg_left hL_le_D hs.w_pos.le
        _ = exp (-√lv.l) * exp (0.001 * √lv.l) := by rw [hw_eq, hD_eq]
    have hsqrt_l : 100 ≤ √lv.l := by
      have : (100 : ℝ) ^ 2 ≤ lv.l := by linarith only [hl_ge_10000]
      exact Real.le_sqrt_of_sq_le this
    have hexp_small : exp (-0.898 * √lv.l) ≤ 1 / 100 := by
      have h1 : exp (-0.898 * √lv.l) ≤ exp (-10) := exp_le_exp.mpr (by linarith only [hsqrt_l])
      have h2 : exp (-10 : ℝ) ≤ 1 / 100 := by
        rw [exp_neg, one_div]; refine inv_anti₀ (by norm_num) ?_
        have h10 := Real.add_one_le_exp (10 : ℝ)
        have hsq : (10 : ℝ) ^ 2 ≤ (exp 10) := by
          have h5 := Real.add_one_le_exp (5 : ℝ)
          have hsq5 : (6 : ℝ) ^ 2 ≤ exp 5 ^ 2 := sq_le_sq' (by linarith [exp_pos (5 : ℝ)]) (by linarith)
          have he10 : exp 5 ^ 2 = exp 10 := by rw [← Real.exp_natCast_mul]; norm_num
          -- Use `exp 5 ≥ 1 + 5 + 25/2 = 18.5`, so `exp 10 ≥ 342 ≥ 100`:
          have h3 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 by norm_num) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h3
          have hsq' : (18 : ℝ) ^ 2 ≤ exp 5 ^ 2 := sq_le_sq' (by linarith [exp_pos (5 : ℝ)]) (by linarith)
          linarith only [hsq', he10]
        linarith only [hsq]
      exact h1.trans h2
    calc lv.delta D.F t * Ds * lv.Bstar D.F t
        ≤ (exp (-√lv.l) * exp (0.001 * √lv.l)) * exp (0.1 * √lv.l) * exp (0.001 * √lv.l) := by
          rw [hDs_exp, ← hD_eq]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hδ_le (exp_pos _).le) hB_le_D
            (by linarith [hdb.2.2.2.1]) (by positivity)
      _ = exp (-0.898 * √lv.l) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ 1 / 100 := hexp_small
  -- Geometric inclusions from `hδDsB`:
  have hrin_le : ∀ t ∈ Icc 0 lv.T, lv.delta D.F t * Ds / 2 ≤ 1 / 2 := fun t ht => by
    have hB1 := (delta_bounds_of_scales h.old hs ht).2.2.2.1
    have h1 : lv.delta D.F t * Ds ≤ lv.delta D.F t * Ds * lv.Bstar D.F t := by
      have hnn : 0 ≤ lv.delta D.F t * Ds := mul_nonneg (lv_delta_pos h.old hs.w_pos ht).le hDs_pos.le
      nlinarith only [hB1, hnn]
    linarith only [h1, hδDsB t ht]
  have hOmegaDs_cell : ∀ t ∈ Icc 0 lv.T, lv.OmegaPhys D.F t Ds ⊆ cell := fun t ht z hz => by
    have hpos := lv_pos h.old ht
    have hδ := lv_delta_pos h.old hs.w_pos ht
    have hB1 := (delta_bounds_of_scales h.old hs ht).2.2.2.1
    have h1 : elen z ≤ 2 * (lv.delta D.F t * Ds * lv.Bstar D.F t) := by
      have he := elen_chartInv lv hpos hδ z
      have hp_le : elen (lv.chartInv D.F t z) ≤ |(lv.chartInv D.F t z).1| + |(lv.chartInv D.F t z).2| := by
        rw [elen]
        exact Real.sqrt_le_iff.mpr ⟨add_nonneg (abs_nonneg _) (abs_nonneg _), by
          nlinarith only [sq_abs (lv.chartInv D.F t z).1, sq_abs (lv.chartInv D.F t z).2,
            abs_nonneg (lv.chartInv D.F t z).1, abs_nonneg (lv.chartInv D.F t z).2]⟩
      have hsum : |(lv.chartInv D.F t z).1| + |(lv.chartInv D.F t z).2| ≤ 2 * (Ds * lv.Bstar D.F t) := by
        have : Ds ≤ Ds * lv.Bstar D.F t := by nlinarith only [hB1, hDs_pos]
        linarith only [hz.1, hz.2, this]
      have hmul := mul_le_mul_of_nonneg_left (hp_le.trans hsum) hδ.le
      rw [he, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] at hmul
      linarith only [hmul]
    have hel1 : elen z ≤ 1 := by linarith only [h1, hδDsB t ht]
    have ha1 : |z.1| ≤ 1 := (by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_abs z.1, sq_nonneg z.2]) : |z.1| ≤ elen z).trans hel1
    have ha2 : |z.2| ≤ 1 := (by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_abs z.2, sq_nonneg z.1]) : |z.2| ≤ elen z).trans hel1
    exact ⟨⟨by linarith only [(abs_le.mp ha1).1, pi_gt_three], by linarith only [(abs_le.mp ha1).2, pi_gt_three]⟩,
           ⟨by linarith only [(abs_le.mp ha2).1, pi_gt_three], by linarith only [(abs_le.mp ha2).2, pi_gt_three]⟩⟩
  have h2D_in : ∀ t ∈ Icc 0 lv.T, ∀ z ∈ lv.OmegaPhys D.F t (2 * lv.D),
      elen z ≤ lv.delta D.F t * Ds / 8 := fun t ht z hz => by
    have hpos := lv_pos h.old ht
    have hδ := lv_delta_pos h.old hs.w_pos ht
    have hdb := delta_bounds_of_scales h.old hs ht
    have hp_le : elen (lv.chartInv D.F t z) ≤ |(lv.chartInv D.F t z).1| + |(lv.chartInv D.F t z).2| := by
      rw [elen]
      exact Real.sqrt_le_iff.mpr ⟨add_nonneg (abs_nonneg _) (abs_nonneg _), by
        nlinarith only [sq_abs (lv.chartInv D.F t z).1, sq_abs (lv.chartInv D.F t z).2,
          abs_nonneg (lv.chartInv D.F t z).1, abs_nonneg (lv.chartInv D.F t z).2]⟩
    have hD3_le : 4 * lv.D * lv.Bstar D.F t ≤ Ds / 8 := by
      have hDs_D4 : lv.D ^ 4 ≤ Ds := by rw [hDs_eq]; unfold Level.Dstar; exact pow_le_pow_right₀ hD1 (by decide)
      have h32 : 32 ≤ lv.D := by
        have : 32 ≤ lv.Q := by linarith only [hQ_big, (pow_nonneg (by linarith only [hCbig10]) 5 : 0 ≤ C_big ^ 5)]
        exact this.trans hQ_le_D
      have h1 : 4 * lv.D * lv.Bstar D.F t ≤ 4 * lv.D * lv.D :=
        mul_le_mul_of_nonneg_left (hdb.2.2.2.2.1.trans hQ110_le_D) (mul_nonneg (by norm_num) hD_pos.le)
      have h2 : 32 * lv.D ^ 2 ≤ lv.D ^ 4 := by
        have : lv.D ^ 3 ≤ lv.D ^ 4 := pow_le_pow_right₀ hD1 (by decide)
        nlinarith only [h32, this, sq_nonneg lv.D, hs.D_ge_two]
      linarith only [h1, h2, hDs_D4]
    have hsum : |(lv.chartInv D.F t z).1| + |(lv.chartInv D.F t z).2| ≤ 4 * lv.D * lv.Bstar D.F t := by
      have : 2 * lv.D ≤ 2 * lv.D * lv.Bstar D.F t := by nlinarith only [hdb.2.2.2.1, hD_pos]
      linarith only [hz.1, hz.2, this]
    have hmul := mul_le_mul_of_nonneg_left ((hp_le.trans hsum).trans hD3_le) hδ.le
    rw [elen_chartInv lv hpos hδ, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] at hmul
    linarith only [hmul]
  have h2D_taylor : ∀ t ∈ Icc 0 lv.T, ∀ z ∈ lv.OmegaPhys D.F t (2 * lv.D),
      elen z ≤ lv.D ^ 150 * lv.delta D.F t := fun t ht z hz => by
    have hδ := lv_delta_pos h.old hs.w_pos ht
    have hle : Ds ≤ lv.D ^ 150 := by rw [hDs_eq]; unfold Level.Dstar; exact pow_le_pow_right₀ hD1 (by decide)
    have h1 := h2D_in t ht z hz
    nlinarith only [h1, hle, hδ, hDs_pos]
  have h2D_osqr : ∀ t ∈ Icc 0 lv.T,
      {p : ℝ × ℝ | |p.1| ≤ 2 * lv.D * lv.Bstar D.F t ∧ |p.2| ≤ 2 * lv.D} ⊆ osqr (lv.Rb / 10) := by
    intro t ht p hp
    rw [← hRb_eq]
    have hB_le := (delta_bounds_of_scales h.old hs ht).2.2.2.2.1
    have hQ110_lt : 20 * lv.Q ^ 110 < exp (1000 * log lv.L ^ 2) := by
      have h1 : lv.Q ^ 111 ≤ exp (1000 * log lv.L ^ 2) := hQ_pow_le_exp 111 1000 (by norm_num)
      have h2 : 20 < lv.Q := by linarith only [hQ_big, (pow_nonneg (by linarith only [hCbig10]) 5 : 0 ≤ C_big ^ 5)]
      have h3 : lv.Q * lv.Q ^ 110 = lv.Q ^ 111 := by rw [← pow_succ']
      have hnn : 0 < lv.Q ^ 110 := pow_pos (by linarith only [hQ1]) 110
      exact (mul_lt_mul_of_pos_right h2 hnn).trans_le (h3.le.trans h1)
    have hRb_big : 2 * lv.D * lv.Bstar D.F t < Rb / 10 := by
      rw [hRb_exp]
      have h1 : 2 * lv.D * lv.Bstar D.F t ≤ 2 * lv.D * lv.Q ^ 110 :=
        mul_le_mul_of_nonneg_left hB_le (mul_nonneg (by norm_num) hD_pos.le)
      have h2 : 2 * lv.D * lv.Q ^ 110 < lv.D * exp (1000 * log lv.L ^ 2) / 10 := by
        rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 10)]
        have heq : 2 * lv.D * lv.Q ^ 110 * 10 = lv.D * (20 * lv.Q ^ 110) := by ring
        rw [heq]; exact mul_lt_mul_of_pos_left hQ110_lt hD_pos
      exact h1.trans_lt h2
    have h2D_lt : 2 * lv.D < Rb / 10 := by
      have hB1 := (delta_bounds_of_scales h.old hs ht).2.2.2.1
      have hle : 2 * lv.D ≤ 2 * lv.D * lv.Bstar D.F t := by nlinarith only [hB1, hD_pos]
      exact hle.trans_lt hRb_big
    exact ⟨hp.1.trans_lt hRb_big, hp.2.trans_lt h2D_lt⟩
  have hRb_lt_2Rb : Rb / 10 ≤ 2 * Rb := by
    have : 0 ≤ Rb := by rw [hRb_exp]; positivity
    linarith only [this]
  have h2D_zero_pi : ∀ p ∈ lv.OmegaXY D.F (2 * lv.D) 0, |lv.w * p.1| < π ∧ |lv.w * p.2| < π := by
    intro p hp
    have h0T : (0 : ℝ) ∈ Icc 0 lv.T := ⟨le_rfl, hs.T_pos.le⟩
    have hδ0 : lv.delta D.F 0 = lv.w := by
      unfold Level.delta; rw [h.old.flow.g_zero, div_one]
    have hz_in : lv.w • p ∈ lv.OmegaPhys D.F 0 (2 * lv.D) := by
      change lv.chartInv D.F 0 (lv.w • p) ∈ lv.OmegaXY D.F (2 * lv.D) 0
      rw [chartInv_zero_eq lv h.old.flow, smul_smul, inv_mul_cancel₀ hs.w_pos.ne', one_smul]
      exact hp
    have hel : elen (lv.w • p) ≤ 1 := by
      have h1 := h2D_in 0 h0T (lv.w • p) hz_in
      linarith only [h1, hrin_le 0 h0T]
    have ha1 : |lv.w * p.1| ≤ 1 := by
      have : |(lv.w • p).1| ≤ elen (lv.w • p) := by
        rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_abs (lv.w • p).1, sq_nonneg (lv.w • p).2])
      simpa using this.trans hel
    have ha2 : |lv.w * p.2| ≤ 1 := by
      have : |(lv.w • p).2| ≤ elen (lv.w • p) := by
        rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_abs (lv.w • p).2, sq_nonneg (lv.w • p).1])
      simpa using this.trans hel
    exact ⟨by linarith only [ha1, pi_gt_three], by linarith only [ha2, pi_gt_three]⟩
  have h2D_bdy_zero : ∀ t ∈ Icc 0 lv.T, ∀ z, (|z.1| = π ∨ |z.2| = π) → z ∉ lv.OmegaPhys D.F t (2 * lv.D) := by
    intro t ht z hz hmem
    have hel := (h2D_in t ht z hmem).trans (by linarith only [hrin_le t ht] : lv.delta D.F t * Ds / 8 ≤ 1)
    have ha : π ≤ elen z := by
      rcases hz with h1 | h2
      · rw [← h1, elen]; exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_abs z.1, sq_nonneg z.2])
      · rw [← h2, elen]; exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_abs z.2, sq_nonneg z.1])
    linarith only [hel, ha, pi_gt_three]
  -- Extract drift function `f` from `ho.drift` and construct ONE continuous nonnegative `fc`:
  obtain ⟨f, hf_int, hf_drift, hf_sum⟩ := ho.drift
  have hf_nn : ∀ t ∈ Icc 0 lv.T, 0 ≤ f t := fun t ht => by
    have h0_in : ((0 : ℝ), (0 : ℝ)) ∈ lv.OmegaXY hi.F (3 * lv.D) t := by
      rw [hF_hi]
      have hB1 := (delta_bounds_of_scales h.old hs ht).2.2.2.1
      exact ⟨by simp; nlinarith only [hD_pos, hB1], by simp; positivity⟩
    exact (abs_nonneg _).trans (hf_drift t ht (0, 0) h0_in (by simp; linarith [W.gamma_pos]))
  -- Choose `n = max 1 ⌈M⌉₊`, `b = D / (3 n)`, `by_ = γ / (4 n)`:
  set n : ℕ := max 1 ⌈M⌉₊
  have hn_pos_nat : 1 ≤ n := le_max_left _ _
  have hn_ge_M : M ≤ (n : ℝ) := (Nat.le_ceil M).trans (by exact_mod_cast le_max_right 1 ⌈M⌉₊)
  have hn_le_2M : (n : ℝ) ≤ 2 * M := by
    have h1 : (⌈M⌉₊ : ℝ) < M + 1 := Nat.ceil_lt_add_one hM_pos.le
    by_cases h1c : 1 ≤ ⌈M⌉₊
    · have : n = ⌈M⌉₊ := max_eq_right h1c
      rw [this]; linarith only [h1, hM_ge2]
    · have : n = 1 := max_eq_left (by omega)
      rw [this]; push_cast; linarith only [hM_ge2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set b : ℝ := lv.D / (3 * (n : ℝ))
  have hb_pos : 0 < b := by positivity
  set by_ : ℝ := W.gamma / (4 * (n : ℝ))
  have hby_pos : 0 < by_ := div_pos W.gamma_pos (by positivity)
  set η : ℝ := min (W.gamma / 8) (by_ / (40 * K1_mono + 1) * exp (-M))
  have hη_pos : 0 < η := lt_min (by linarith [W.gamma_pos]) (by positivity)
  obtain ⟨fc, hfc_cont, hfc_nn, hη_L1, hfc_sum⟩ := exists_cont_drift_approx hs.T_pos.le hη_pos hf_int hf_nn
  have hfc_le_38 : (∫ s in (0 : ℝ)..lv.T, fc s) ≤ 3 * W.gamma / 8 := by
    have : η ≤ W.gamma / 8 := min_le_left _ _
    linarith only [hfc_sum, hf_sum, this]
  -- Define nested rectangles `ξ i = 2 D - i * D / n` and moving heights `y i t`:
  let ξ : ℕ → ℝ := fun i => 2 * lv.D - (i : ℝ) * (lv.D / (n : ℝ))
  let y : ℕ → ℝ → ℝ := fun i t => W.gamma + (i : ℝ) * W.gamma / (2 * (n : ℝ)) + ∫ s in (0 : ℝ)..t, fc s
  -- Basic `ξ` and `y` properties for `1 ≤ i ≤ n`:
  have hξ_step : ∀ i : ℕ, ξ i - (ξ (i + 1) + b) = 2 * b := fun i => by
    dsimp only [ξ, b]; push_cast; field_simp [hn_pos.ne']; ring
  have hy_cont : ∀ i, ContinuousOn (y i) (Icc 0 lv.T) := fun i =>
    continuousOn_const.add (intervalIntegral.continuous_primitive (fun a b => hfc_cont.intervalIntegrable a b) 0).continuousOn
  have hy_deriv : ∀ i, ∀ t ∈ Ioo 0 lv.T, HasDerivAt (y i) (fc t) t := fun i t _ => by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hfc_cont.intervalIntegrable 0 t)
      (hfc_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hfc_cont.continuousAt
    have h2 := (hasDerivAt_const t (W.gamma + (i : ℝ) * W.gamma / (2 * (n : ℝ)))).add h1
    rw [zero_add] at h2
    exact h2
  have hy_range : ∀ i ≤ n, ∀ t ∈ Icc 0 lv.T,
      W.gamma ≤ y i t ∧ y i t ≤ 15 * W.gamma / 8 := by
    intro i hi t ht
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, fc s := intervalIntegral.integral_nonneg ht.1 fun s _ => hfc_nn s
    have hint_le : ∫ s in (0 : ℝ)..t, fc s ≤ 3 * W.gamma / 8 := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hfc_cont.intervalIntegrable (μ := volume) 0 t) (hfc_cont.intervalIntegrable (μ := volume) t lv.T)
      have hrem : 0 ≤ ∫ s in t..lv.T, fc s := intervalIntegral.integral_nonneg ht.2 fun s _ => hfc_nn s
      linarith only [hadd, hrem, hfc_le_38]
    have hi_le : (i : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hi)
    have hterm_le : (i : ℝ) * W.gamma / (2 * (n : ℝ)) ≤ W.gamma / 2 := by
      have : (i : ℝ) * W.gamma / (2 * (n : ℝ)) = ((i : ℝ) / (n : ℝ)) * (W.gamma / 2) := by ring
      rw [this]; nlinarith only [hi_le, W.gamma_pos]
    have hterm_nn : 0 ≤ (i : ℝ) * W.gamma / (2 * (n : ℝ)) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg i) W.gamma_pos.le) (mul_nonneg (by norm_num) hn_pos.le)
    exact ⟨by dsimp only [y]; linarith only [hterm_nn, hint_nn],
           by dsimp only [y]; linarith only [hterm_le, hint_le]⟩
  -- Define `E_tilde i t` and `m_tilde i t` (`i = 0` is constant `40`; `1 ≤ i ≤ n` is the cutoff integral):
  set eps := exp (-cε * lv.L)
  have heps_pos : 0 < eps := exp_pos _
  have hH_pos : 0 < lv.H := by
    change 0 < Params.H L1 j
    unfold Params.H; exact Finset.prod_pos fun _ _ => Params.Q_pos _ _
  have hamp_pos : 0 < lv.amp D.F := div_pos (mul_pos hH_pos hs.w_pos) (lv_R_pos h.old)
  let E_tilde : ℕ → ℝ → ℝ := fun i t =>
    if i = 0 then 40 else ∫ z in cell, rectCutoff lv D.F (ξ i + b) b t z * (D.q t z - o.W t (lv.chartInv D.F t z)) ^ 2
  let m_tilde : ℕ → ℝ → ℝ := fun i t =>
    if i = 0 then 40 else
      ∫ z in cell, rectCutoff lv D.F (ξ i + b) b t z * vertCutoff lv D.F (y i) by_ t z *
        (D.tail t z / (lv.amp D.F * eps))
  -- Continuity of `E_tilde i` and `m_tilde i` on `Icc 0 lv.T` for `i ≤ n`:
  have hF00 : ContinuousOn (fun s => D.F s 0 0) (Icc 0 lv.T) :=
    fun s hs' => (h.old.flow.entry hs' 0 0).continuousWithinAt
  have hF10 : ContinuousOn (fun s => D.F s 1 0) (Icc 0 lv.T) :=
    fun s hs' => (h.old.flow.entry hs' 1 0).continuousWithinAt
  have hB_cont : ContinuousOn (lv.Bstar D.F) (Icc 0 lv.T) :=
    fun s hs' => (lv_Bstar_hasDerivWithinAt h.old hs').continuousWithinAt
  have hci_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => lv.chartInv D.F p.1 p.2) (Icc 0 lv.T ×ˢ univ) := by
    have hfst : MapsTo (Prod.fst : ℝ × (ℝ × ℝ) → ℝ) (Icc 0 lv.T ×ˢ (univ : Set (ℝ × ℝ))) (Icc 0 lv.T) := fun p hp => hp.1
    refine ContinuousOn.congr (f := fun p : ℝ × (ℝ × ℝ) =>
        ((D.F p.1 0 0 * p.2.1 + D.F p.1 1 0 * p.2.2) / lv.w,
         (-D.F p.1 1 0 * p.2.1 + D.F p.1 0 0 * p.2.2) / lv.w)) ?_ ?_
    · have f0 := hF00.comp continuousOn_fst hfst
      have f1 := hF10.comp continuousOn_fst hfst
      have z1 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => p.2.1) (Icc 0 lv.T ×ˢ univ) :=
        (continuous_fst.comp continuous_snd).continuousOn
      have z2 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => p.2.2) (Icc 0 lv.T ×ˢ univ) :=
        (continuous_snd.comp continuous_snd).continuousOn
      exact (((f0.mul z1).add (f1.mul z2)).div_const lv.w).prodMk
        (((f1.neg.mul z1).add (f0.mul z2)).div_const lv.w)
    · intro p hp; exact chartInv_eq lv (lv_pos h.old hp.1) p.2
  have hE_cont : ∀ i ≤ n, ContinuousOn (E_tilde i) (Icc 0 lv.T) := by
    intro i hi
    by_cases hi0 : i = 0
    · simp only [E_tilde, hi0, ↓reduceIte]; exact continuousOn_const
    · have hξi_le : ξ i + b ≤ 2 * lv.D := by
        have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi0
        dsimp only [ξ, b]
        have h1 : lv.D / (n : ℝ) ≤ (i : ℝ) * (lv.D / (n : ℝ)) := by nlinarith only [hi1, div_pos hD_pos hn_pos]
        have h2 : lv.D / (3 * (n : ℝ)) ≤ lv.D / (n : ℝ) := by
          rw [div_le_div_iff₀ (mul_pos (by norm_num) hn_pos) hn_pos]; nlinarith only [hD_pos, hn_pos]
        linarith only [h1, h2]
      have h2b_le : 2 * b ≤ ξ i + b := by
        have hi_le_n : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi
        have hξ_ge : lv.D ≤ ξ i := by
          dsimp only [ξ]
          have h1 : (i : ℝ) * (lv.D / (n : ℝ)) ≤ lv.D := by
            rw [mul_div_assoc', div_le_iff₀ hn_pos]; nlinarith only [hi_le_n, hD_pos]
          linarith only [h1]
        have hb_le : b ≤ lv.D := by
          dsimp only [b]; rw [div_le_iff₀ (mul_pos (by norm_num) hn_pos)]
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
          nlinarith only [hD_pos, hn1]
        linarith only [hξ_ge, hb_le]
      obtain ⟨hα_c, _⟩ := rectCutoff_time_and_material h.old hs.w_pos hQ1 hs.Hp_lt_Q10 hb_pos h2b_le
      have hF_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) =>
          rectCutoff lv D.F (ξ i + b) b p.1 p.2 * (D.q p.1 p.2 - o.W p.1 (lv.chartInv D.F p.1 p.2)) ^ 2)
          (Icc 0 lv.T ×ˢ cell) := by
        intro p hp
        by_cases hcl : |(lv.chartInv D.F p.1 p.2).1| ≤ (ξ i + b) * lv.Bstar D.F p.1 ∧
            |(lv.chartInv D.F p.1 p.2).2| ≤ ξ i + b
        · have hBpos := zero_lt_one.trans_le (delta_bounds_of_scales h.old hs hp.1).2.2.2.1
          have hW_in : lv.chartInv D.F p.1 p.2 ∈ osqr (lv.Rb / 10) :=
            h2D_osqr p.1 hp.1 ⟨hcl.1.trans (mul_le_mul_of_nonneg_right hξi_le hBpos.le), hcl.2.trans hξi_le⟩
          have hmap : Tendsto (fun q : ℝ × (ℝ × ℝ) => (q.1, lv.chartInv D.F q.1 q.2))
              (𝓝[Icc 0 lv.T ×ˢ cell] p) (𝓝[Icc 0 lv.T ×ˢ osqr (lv.Rb / 10)] (p.1, lv.chartInv D.F p.1 p.2)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨continuousWithinAt_fst.prodMk ((hci_cont p ⟨hp.1, mem_univ _⟩).mono (prod_mono Subset.rfl (subset_univ _))), ?_⟩
            have h1 := ((hci_cont p ⟨hp.1, mem_univ _⟩).mono (prod_mono Subset.rfl (subset_univ cell))).eventually
              ((isOpen_osqr _).mem_nhds hW_in)
            filter_upwards [self_mem_nhdsWithin, h1] with q hq1 hq2; exact ⟨hq1.1, hq2⟩
          have hW_c : ContinuousWithinAt (fun q : ℝ × (ℝ × ℝ) => o.W q.1 (lv.chartInv D.F q.1 q.2))
              (Icc 0 lv.T ×ˢ cell) p :=
            Filter.Tendsto.comp (ho.cont (p.1, lv.chartInv D.F p.1 p.2) ⟨hp.1, hW_in⟩) hmap
          have hq_c := (h.tq.smooth.continuousOn p ⟨hp.1, mem_univ _⟩).mono (prod_mono Subset.rfl (subset_univ cell))
          have hα_c' := (hα_c p ⟨hp.1, mem_univ _⟩).mono (prod_mono Subset.rfl (subset_univ cell))
          exact hα_c'.mul ((hq_c.sub hW_c).pow 2)
        · have hgt : (ξ i + b) * lv.Bstar D.F p.1 < |(lv.chartInv D.F p.1 p.2).1| ∨
              ξ i + b < |(lv.chartInv D.F p.1 p.2).2| := by
            by_contra hle; push Not at hle; exact hcl hle
          have hcX : ContinuousWithinAt (fun q : ℝ × (ℝ × ℝ) =>
              |(lv.chartInv D.F q.1 q.2).1| - (ξ i + b) * lv.Bstar D.F q.1) (Icc 0 lv.T ×ˢ cell) p :=
            (((continuous_abs.comp continuous_fst).comp_continuousOn hci_cont).sub
              (continuousOn_const.mul (hB_cont.comp continuousOn_fst fun q hq => hq.1))) p ⟨hp.1, mem_univ _⟩ |>.mono
              (prod_mono Subset.rfl (subset_univ _))
          have hcY : ContinuousWithinAt (fun q : ℝ × (ℝ × ℝ) => |(lv.chartInv D.F q.1 q.2).2|)
              (Icc 0 lv.T ×ˢ cell) p :=
            ((continuous_abs.comp continuous_snd).comp_continuousOn hci_cont) p ⟨hp.1, mem_univ _⟩ |>.mono
              (prod_mono Subset.rfl (subset_univ _))
          have hev_out : ∀ᶠ q in 𝓝[Icc 0 lv.T ×ˢ cell] p,
              (ξ i + b) * lv.Bstar D.F q.1 < |(lv.chartInv D.F q.1 q.2).1| ∨
              ξ i + b < |(lv.chartInv D.F q.1 q.2).2| := by
            rcases hgt with h1 | h2
            · filter_upwards [hcX.eventually (Ioi_mem_nhds (show 0 < _ by linarith only [h1]))] with q hq; exact Or.inl (by linarith only [hq])
            · filter_upwards [hcY.eventually (Ioi_mem_nhds h2)] with q hq; exact Or.inr hq
          refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
          · filter_upwards [hev_out, self_mem_nhdsWithin] with q hq hq_mem
            have hBpos := zero_lt_one.trans_le (delta_bounds_of_scales h.old hs hq_mem.1).2.2.2.1
            have h0 := rectCutoff_eq_zero lv hb_pos hBpos (fun hmem => by
              rcases hq with h1 | h2
              · exact absurd hmem.1 (not_lt.mpr h1.le)
              · exact absurd hmem.2 (not_lt.mpr h2.le))
            simp [h0]
          · have hBpos := zero_lt_one.trans_le (delta_bounds_of_scales h.old hs hp.1).2.2.2.1
            have h0 := rectCutoff_eq_zero lv hb_pos hBpos (fun hmem => by
              rcases hgt with h1 | h2
              · exact absurd hmem.1 (not_lt.mpr h1.le)
              · exact absurd hmem.2 (not_lt.mpr h2.le))
            simp [h0]
      simp only [E_tilde, hi0, ↓reduceIte]
      have hK : IsCompact (Icc 0 lv.T ×ˢ cell) := isCompact_Icc.prod Repr.isCompact_cell
      obtain ⟨Mb, hMb⟩ := hK.exists_bound_of_continuousOn hF_cont
      rw [continuousOn_iff_continuous_domRestrict]
      refine MeasureTheory.continuous_of_dominated
        (F := fun (s : Icc 0 lv.T) (z : ℝ × ℝ) =>
          rectCutoff lv D.F (ξ i + b) b s.1 z * (D.q s.1 z - o.W s.1 (lv.chartInv D.F s.1 z)) ^ 2)
        (μ := volume.restrict cell) (bound := fun _ => max Mb 1) ?_ ?_ ?_ ?_
      · intro s
        exact (hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun z hz => ⟨s.2, hz⟩).aestronglyMeasurable Repr.measurableSet_cell
      · intro s
        filter_upwards [ae_restrict_mem Repr.measurableSet_cell] with z hz
        exact (hMb (s.1, z) ⟨s.2, hz⟩).trans (le_max_left _ _)
      · exact integrableOn_const (hC := eNorm_ne_top) (hs := Repr.isCompact_cell.measure_lt_top.ne)
      · filter_upwards [ae_restrict_mem Repr.measurableSet_cell] with z hz
        exact continuousOn_iff_continuous_domRestrict.mp
          (hF_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs' => ⟨hs', hz⟩)
  have hm_cont : ∀ i ≤ n, ContinuousOn (m_tilde i) (Icc 0 lv.T) := by
    intro i hi
    by_cases hi0 : i = 0
    · simp only [m_tilde, hi0, ↓reduceIte]; exact continuousOn_const
    · have h2b_le : 2 * b ≤ ξ i + b := by
        have hi_le_n : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi
        have hξ_ge : lv.D ≤ ξ i := by
          dsimp only [ξ]
          have h1 : (i : ℝ) * (lv.D / (n : ℝ)) ≤ lv.D := by
            rw [mul_div_assoc', div_le_iff₀ hn_pos]; nlinarith only [hi_le_n, hD_pos]
          linarith only [h1]
        have hb_le : b ≤ lv.D := by
          dsimp only [b]; rw [div_le_iff₀ (mul_pos (by norm_num) hn_pos)]
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
          nlinarith only [hD_pos, hn1]
        linarith only [hξ_ge, hb_le]
      obtain ⟨hα_c, _⟩ := rectCutoff_time_and_material h.old hs.w_pos hQ1 hs.Hp_lt_Q10 hb_pos h2b_le
      have hy_lo_i : ∀ t ∈ Icc 0 lv.T, 2 * by_ ≤ y i t := fun t ht => by
        have h1 := (hy_range i hi t ht).1
        have h2 : 2 * by_ ≤ W.gamma := by
          dsimp only [by_]; rw [mul_div_assoc', div_le_iff₀ (mul_pos (by norm_num) hn_pos)]
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
          nlinarith only [W.gamma_pos, hn1]
        linarith only [h1, h2]
      obtain ⟨hβ_c, _⟩ := vertCutoff_calculus h.old hs.w_pos hby_pos hy_lo_i hfc_cont.continuousOn
        (hy_cont i) (hy_deriv i)
      have hF_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) =>
          rectCutoff lv D.F (ξ i + b) b p.1 p.2 * vertCutoff lv D.F (y i) by_ p.1 p.2 *
            (D.tail p.1 p.2 / (lv.amp D.F * eps))) (Icc 0 lv.T ×ˢ cell) :=
        (((hα_c.mul hβ_c).mul (h.ttail.smooth.continuousOn.div_const _)).mono
          (prod_mono Subset.rfl (subset_univ _)))
      simp only [m_tilde, hi0, ↓reduceIte]
      have hK : IsCompact (Icc 0 lv.T ×ˢ cell) := isCompact_Icc.prod Repr.isCompact_cell
      obtain ⟨Mb, hMb⟩ := hK.exists_bound_of_continuousOn hF_cont
      rw [continuousOn_iff_continuous_domRestrict]
      refine MeasureTheory.continuous_of_dominated
        (F := fun (s : Icc 0 lv.T) (z : ℝ × ℝ) =>
          rectCutoff lv D.F (ξ i + b) b s.1 z * vertCutoff lv D.F (y i) by_ s.1 z *
            (D.tail s.1 z / (lv.amp D.F * eps)))
        (μ := volume.restrict cell) (bound := fun _ => max Mb 1) ?_ ?_ ?_ ?_
      · intro s
        exact (hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun z hz => ⟨s.2, hz⟩).aestronglyMeasurable Repr.measurableSet_cell
      · intro s
        filter_upwards [ae_restrict_mem Repr.measurableSet_cell] with z hz
        exact (hMb (s.1, z) ⟨s.2, hz⟩).trans (le_max_left _ _)
      · exact integrableOn_const (hC := eNorm_ne_top) (hs := Repr.isCompact_cell.measure_lt_top.ne)
      · filter_upwards [ae_restrict_mem Repr.measurableSet_cell] with z hz
        exact continuousOn_iff_continuous_domRestrict.mp
          (hF_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs' => ⟨hs', hz⟩)
  -- Verify all shared numerical smallness inequalities ONCE:
  have hQ_sq_big : 10000 * C_big ^ 5 ≤ lv.Q := by linarith only [hQ_big]
  have hM2_le_D : M ^ 2 ≤ lv.D := by
    have : M ^ 2 ≤ M ^ 5 := pow_le_pow_right₀ (by linarith only [hM_ge2]) (by decide)
    exact this.trans hM_pow5_D
  have hM3_le_D : M ^ 3 ≤ lv.D := by
    have : M ^ 3 ≤ M ^ 5 := pow_le_pow_right₀ (by linarith only [hM_ge2]) (by decide)
    exact this.trans hM_pow5_D
  have hinv_δ_le : ∀ t ∈ Icc 0 lv.T, (lv.delta D.F t)⁻¹ ≤ exp (√M / 10) := fun t ht => by
    have hlo := (delta_bounds_of_scales h.old hs ht).1
    have hl_bd : (K.C + 2) * lv.l ≤ √M / 10 := by
      have h1 := hs.l_le_sqrtM
      rw [← hM_eq] at h1
      have hKC : 0 < K.C := K.c_pos.trans_le K.c_le_C
      have hl0 : 0 < lv.l := zero_lt_one.trans hs.l_gt_one
      nlinarith only [h1, hKC, hl0]
    rw [inv_le_comm₀ (lv_delta_pos h.old hs.w_pos ht) (exp_pos _), ← exp_neg]
    exact (exp_le_exp.mpr (by linarith only [hl_bd])).trans hlo
  -- `hc1`: `C1 / (b * Ds ^ 2) ≤ 1`:
  have hc1 : C1 / (b * Ds ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hb_ge : lv.D / (6 * M) ≤ b := by
      dsimp only [b]; exact div_le_div_of_nonneg_left hD_pos.le (by positivity) (by linarith only [hn_le_2M])
    have h1 : C1 ≤ lv.D := by
      have hCb5 : C_big ≤ C_big ^ 5 := le_self_pow₀ (by linarith only [hCbig10]) (by decide)
      exact hC1_le.trans ((by linarith only [hQ_big, hCb5, hCbig10] : C_big ≤ lv.Q).trans hQ_le_D)
    have h2 : 6 * M ≤ lv.D := by
      have h6 : 6 ≤ M := by
        have : 6 ≤ lv.Q ^ 500 := by
          have h1' : 6 ≤ lv.Q := by linarith only [hQ_big, (pow_nonneg (by linarith only [hCbig10]) 5 : 0 ≤ C_big ^ 5)]
          exact h1'.trans (hQ_le_pow 500 (by decide))
        exact this.trans hQ500_le_M
      nlinarith only [h6, hM2_le_D]
    have h3 : lv.D ^ 2 ≤ Ds ^ 2 :=
      sq_le_sq' (by linarith only [hDs_pos, hD_pos]) (by nlinarith only [hs.D_ge_two, hDs_ge_D2])
    have h4 : 1 ≤ lv.D / (6 * M) := (one_le_div (by positivity)).mpr h2
    have h5 : C1 ≤ lv.D ^ 2 := h1.trans (by nlinarith only [hs.D_ge_two])
    nlinarith only [h4, h5, h3, hb_ge]
  -- `hc2`, `hc3`, `hc_Pin_E`, `hc_Pin_m` all use `exp (-√M / 2)` crushing `C_big^3 * Q^{100} * n * (1/δ)^3`:
  have hQ_exp_crush : ∀ (A : ℝ), A ≤ exp (√M / 2) → A * exp (-√M) ≤ exp (-√M / 2) := fun A hA => by
    calc A * exp (-√M) ≤ exp (√M / 2) * exp (-√M) := mul_le_mul_of_nonneg_right hA (exp_pos _).le
      _ = exp (-√M / 2) := by rw [← Real.exp_add]; congr 1; ring
  have hpoly_le_exp_sqrtM : 10000 * C_big ^ 5 * lv.Q ^ 200 * M ^ 2 ≤ exp (√M / 10) := by
    have h1 : 10000 * C_big ^ 5 ≤ lv.Q := hQ_sq_big
    have h2 : M ^ 2 = exp (20000 * log lv.L ^ 2) := by
      rw [hM_exp, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have hQ100 : 100 ≤ lv.Q := by linarith only [hQ_big, (show 0 ≤ C_big ^ 5 by positivity)]
    have hlogQ : log lv.Q ≤ lv.Q := by linarith only [Real.log_le_sub_one_of_pos (show 0 < lv.Q by linarith only [hQ100])]
    have hprod : 10000 * C_big ^ 5 * lv.Q ^ 200 * M ^ 2 ≤ exp (20201 * log lv.L ^ 2) := by
      have ha : 10000 * C_big ^ 5 * lv.Q ^ 200 * M ^ 2 ≤ lv.Q * lv.Q ^ 200 * exp (20000 * log lv.L ^ 2) := by
        rw [h2]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (exp_pos _).le
      have hb : lv.Q * lv.Q ^ 200 * exp (20000 * log lv.L ^ 2) = exp (20201 * log lv.L ^ 2) := by
        rw [← pow_succ' lv.Q 200, Q_pow_eq_exp hQ_def 201, ← Real.exp_add]; congr 1; push_cast; ring
      linarith only [ha, hb]
    have hQ20201 : exp (20201 * log lv.L ^ 2) ≤ exp (√M / 10) := by
      refine exp_le_exp.mpr ?_
      rw [hsqrtM_exp]
      have hQ3 : lv.Q ^ 3 ≤ exp (5000 * log lv.L ^ 2) := hQ_pow_le_exp 3 5000 (by norm_num)
      have h20201 : (202010 : ℝ) * lv.Q ≤ lv.Q ^ 3 := by
        have hQ500 : 1000000 ≤ lv.Q := by
          have : 10000 ≤ C_big ^ 4 := by
            have : (10 : ℝ) ^ 4 ≤ C_big ^ 4 := pow_le_pow_left₀ (by norm_num) hCbig10 4
            norm_num at this; exact this
          nlinarith only [hQ_big, hCbig10, this]
        have : (202010 : ℝ) ≤ lv.Q ^ 2 := by nlinarith only [hQ500]
        nlinarith only [this, hQ100]
      have hlogL2 : log lv.L ^ 2 ≤ lv.Q := by
        have h1' : log lv.L ^ 2 = log lv.Q := by rw [hQ_def, log_exp]
        rw [h1']; exact hlogQ
      linarith only [hlogL2, h20201, hQ3]
    exact hprod.trans hQ20201
  have hQ5000_exp : exp (-√M / 2) ≤ 1 := exp_le_one_iff.mpr (by linarith only [sqrt_nonneg M])
  -- Verify `hc2`:
  have hc2 : ∀ t ∈ Icc 0 lv.T, C1 / (lv.delta D.F t * b) * √40 * √(max Cp 0 * exp (-M ^ 2)) ≤ exp (-M) := by
    intro t ht
    have hδ := lv_delta_pos h.old hs.w_pos ht
    have h1 : C1 / (lv.delta D.F t * b) = (lv.delta D.F t)⁻¹ * (3 * (n : ℝ) * C1 / lv.D) := by
      dsimp only [b]; field_simp [hδ.ne', hD_pos.ne', hn_pos.ne']
    have h2 : 3 * (n : ℝ) * C1 / lv.D ≤ 6 * M * C_big := by
      have ha : 3 * (n : ℝ) * C1 / lv.D ≤ 3 * (n : ℝ) * C1 := div_le_self (by positivity) hD1
      have hb' : 3 * (n : ℝ) * C1 ≤ 6 * M * C_big := by
        refine mul_le_mul (by linarith only [hn_le_2M]) hC1_le hC1_pos.le (by positivity)
      linarith only [ha, hb']
    have h3 : √40 ≤ 7 := by rw [Real.sqrt_le_iff]; norm_num
    have h4 : √(max Cp 0 * exp (-M ^ 2)) ≤ C_big * exp (-M ^ 2 / 2) := by
      rw [Real.sqrt_mul (le_max_right _ _)]
      have ha : √(max Cp 0) ≤ C_big := by
        rw [Real.sqrt_le_iff]; exact ⟨by linarith only [hCbig10], by nlinarith only [hCp_le, hCbig10]⟩
      have hb' : √(exp (-M ^ 2)) = exp (-M ^ 2 / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
      rw [hb']; exact mul_le_mul_of_nonneg_right ha (exp_pos _).le
    have hpref : (lv.delta D.F t)⁻¹ * (3 * (n : ℝ) * C1 / lv.D) * √40 * C_big ≤ exp (√M / 5) := by
      have h5 : (3 * (n : ℝ) * C1 / lv.D) * √40 * C_big ≤ 42 * M * C_big ^ 2 := by
        have hnn : 0 ≤ 3 * (n : ℝ) * C1 / lv.D := by positivity
        calc (3 * (n : ℝ) * C1 / lv.D) * √40 * C_big
            ≤ (6 * M * C_big) * 7 * C_big :=
              mul_le_mul_of_nonneg_right (mul_le_mul h2 h3 (sqrt_nonneg _) (by positivity)) (by linarith only [hCbig10])
          _ = 42 * M * C_big ^ 2 := by ring
      have h6 : 42 * M * C_big ^ 2 ≤ exp (√M / 10) := by
        refine le_trans ?_ hpoly_le_exp_sqrtM
        have hQ200 : 1 ≤ lv.Q ^ 200 := one_le_pow₀ hQ1
        have hCb : C_big ^ 2 ≤ C_big ^ 5 := pow_le_pow_right₀ (by linarith only [hCbig10]) (by decide)
        have hMsq : M ≤ M ^ 2 := by nlinarith only [hM_ge2]
        have hbase : 42 * M * C_big ^ 2 ≤ 10000 * C_big ^ 5 * M ^ 2 := by
          nlinarith only [hMsq, hCb, hCbig10, hM_ge2]
        have hmul := mul_le_mul_of_nonneg_left hQ200 (show 0 ≤ 10000 * C_big ^ 5 * M ^ 2 by positivity)
        have heq : 10000 * C_big ^ 5 * M ^ 2 * lv.Q ^ 200 = 10000 * C_big ^ 5 * lv.Q ^ 200 * M ^ 2 := by ring
        rw [mul_one, heq] at hmul
        exact hbase.trans hmul
      calc (lv.delta D.F t)⁻¹ * (3 * (n : ℝ) * C1 / lv.D) * √40 * C_big
          = (lv.delta D.F t)⁻¹ * ((3 * (n : ℝ) * C1 / lv.D) * √40 * C_big) := by ring
        _ ≤ exp (√M / 10) * exp (√M / 10) :=
            mul_le_mul (hinv_δ_le t ht) (h5.trans h6) (by positivity) (exp_pos _).le
        _ = exp (√M / 5) := by rw [← Real.exp_add]; congr 1; ring
    have hexp_fin : √M / 5 - M ^ 2 / 2 ≤ -M := by
      have hsq : √M ≤ M := by rw [Real.sqrt_le_iff]; exact ⟨hM_pos.le, by nlinarith only [hM_ge2]⟩
      have hM10 : 10 ≤ M := by
        have : 10 ≤ lv.Q ^ 500 := by
          have : 10 ≤ lv.Q := by linarith only [hQ_big, (pow_nonneg (by linarith only [hCbig10]) 5 : 0 ≤ C_big ^ 5)]
          exact this.trans (hQ_le_pow 500 (by decide))
        exact this.trans hQ500_le_M
      nlinarith only [hsq, hM10]
    rw [h1]
    calc (lv.delta D.F t)⁻¹ * (3 * (n : ℝ) * C1 / lv.D) * √40 * √(max Cp 0 * exp (-M ^ 2))
        ≤ (lv.delta D.F t)⁻¹ * (3 * (n : ℝ) * C1 / lv.D) * √40 * (C_big * exp (-M ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = ((lv.delta D.F t)⁻¹ * (3 * (n : ℝ) * C1 / lv.D) * √40 * C_big) * exp (-M ^ 2 / 2) := by ring
      _ ≤ exp (√M / 5) * exp (-M ^ 2 / 2) := mul_le_mul_of_nonneg_right hpref (exp_pos _).le
      _ = exp (√M / 5 - M ^ 2 / 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ exp (-M) := exp_le_exp.mpr hexp_fin
  -- Verify `hc3`:
  have hc3 : ∀ t ∈ Icc 0 lv.T, C1 / (lv.delta D.F t * b) * (Ck * (16 / (lv.delta D.F t * Ds)) ^ 2 * exp (-√M)) ≤ 1 := by
    intro t ht
    have hδ := lv_delta_pos h.old hs.w_pos ht
    have hrearr : C1 / (lv.delta D.F t * b) * (Ck * (16 / (lv.delta D.F t * Ds)) ^ 2 * exp (-√M)) =
        (lv.delta D.F t)⁻¹ ^ 3 * (768 * (n : ℝ) * C1 * Ck / (lv.D * Ds ^ 2)) * exp (-√M) := by
      dsimp only [b]; field_simp [hδ.ne', hD_pos.ne', hn_pos.ne', hDs_pos.ne']; ring
    rw [hrearr]
    have h1 : (lv.delta D.F t)⁻¹ ^ 3 ≤ exp (3 * √M / 10) := by
      calc (lv.delta D.F t)⁻¹ ^ 3 ≤ exp (√M / 10) ^ 3 := pow_le_pow_left₀ (by positivity) (hinv_δ_le t ht) 3
        _ = exp (3 * √M / 10) := by rw [← Real.exp_natCast_mul]; congr 1; ring
    have h2 : 768 * (n : ℝ) * C1 * Ck / (lv.D * Ds ^ 2) ≤ exp (√M / 10) := by
      have ha : 768 * (n : ℝ) * C1 * Ck / (lv.D * Ds ^ 2) ≤ 1536 * M * C_big ^ 2 := by
        have hden : 1 ≤ lv.D * Ds ^ 2 := by
          have hDs1 : 1 ≤ Ds := hD1.trans (by nlinarith only [hs.D_ge_two, hDs_ge_D2])
          have : 1 ≤ Ds ^ 2 := by nlinarith only [hDs1]
          nlinarith only [hD1, this]
        calc 768 * (n : ℝ) * C1 * Ck / (lv.D * Ds ^ 2)
            ≤ 768 * (n : ℝ) * C1 * Ck := div_le_self (by positivity) hden
          _ ≤ 768 * (2 * M) * C_big * C_big := by
              refine mul_le_mul (mul_le_mul (by linarith only [hn_le_2M]) hC1_le hC1_pos.le (by positivity))
                hCk_le (by linarith only [hCk1]) (by positivity)
          _ = 1536 * M * C_big ^ 2 := by ring
      refine ha.trans (le_trans ?_ hpoly_le_exp_sqrtM)
      have hQ200 : 1 ≤ lv.Q ^ 200 := one_le_pow₀ hQ1
      have hCb : C_big ^ 2 ≤ C_big ^ 5 := pow_le_pow_right₀ (by linarith only [hCbig10]) (by decide)
      have hMsq : M ≤ M ^ 2 := by nlinarith only [hM_ge2]
      have hmain : 1536 * M * C_big ^ 2 ≤ 10000 * C_big ^ 5 * M ^ 2 := by
        nlinarith only [hMsq, hCb, hCbig10, hM_ge2]
      have hmul := mul_le_mul_of_nonneg_left hQ200 (show 0 ≤ 10000 * C_big ^ 5 * M ^ 2 by positivity)
      have heq : 10000 * C_big ^ 5 * M ^ 2 * lv.Q ^ 200 = 10000 * C_big ^ 5 * lv.Q ^ 200 * M ^ 2 := by ring
      rw [mul_one, heq] at hmul
      exact hmain.trans hmul
    calc (lv.delta D.F t)⁻¹ ^ 3 * (768 * (n : ℝ) * C1 * Ck / (lv.D * Ds ^ 2)) * exp (-√M)
        ≤ exp (3 * √M / 10) * exp (√M / 10) * exp (-√M) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (exp_pos _).le) (exp_pos _).le
      _ = exp (-6 * √M / 10) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ 1 := exp_le_one_iff.mpr (by linarith only [sqrt_nonneg M])
  -- Verify `hc4`: `C1 / (δ b) * (40 CCZ M^2 (2 a)) ≤ 1`:
  have hc4 : ∀ t ∈ Icc 0 lv.T, C1 / (lv.delta D.F t * b) * (40 * CCZ * M ^ 2 * (2 * lv.amp D.F)) ≤ 1 := by
    intro t ht
    have hδ := lv_delta_pos h.old hs.w_pos ht
    have hnu_le := (delta_bounds_of_scales h.old hs ht).2.2.2.2.2
    have hrearr : C1 / (lv.delta D.F t * b) * (40 * CCZ * M ^ 2 * (2 * lv.amp D.F)) =
        240 * C1 * CCZ * (n : ℝ) * M ^ 2 * (lv.amp D.F / lv.delta D.F t) / lv.D := by
      dsimp only [b]; field_simp [hδ.ne', hD_pos.ne', hn_pos.ne']; ring
    rw [hrearr, amp_div_delta_eq_nu lv hs.w_pos.ne' (lv_g_pos h.old ht).ne', div_le_one hD_pos]
    have h1 : 240 * C1 * CCZ * (n : ℝ) * M ^ 2 * lv.nu D.F t ≤ 480 * C_big ^ 2 * M ^ 3 * lv.Q ^ 5 := by
      have ha : 240 * C1 * CCZ ≤ 240 * C_big ^ 2 := by
        have := mul_le_mul hC1_le hCCZ_le (by linarith only [hCCZ1]) (by linarith only [hCbig10])
        linarith only [this]
      have hb' : (n : ℝ) * M ^ 2 ≤ 2 * M ^ 3 := by nlinarith only [hn_le_2M, sq_nonneg M]
      have hc' : 240 * C1 * CCZ * ((n : ℝ) * M ^ 2) * lv.nu D.F t ≤ (240 * C_big ^ 2) * (2 * M ^ 3) * lv.Q ^ 5 :=
        mul_le_mul (mul_le_mul ha hb' (by positivity) (by positivity)) hnu_le
          (by rw [← amp_div_delta_eq_nu lv hs.w_pos.ne' (lv_g_pos h.old ht).ne']; exact div_nonneg hamp_pos.le hδ.le)
          (by positivity)
      linarith only [hc']
    have h2 : 480 * C_big ^ 2 * lv.Q ^ 5 ≤ M ^ 2 := by
      have ha : 480 * C_big ^ 2 ≤ lv.Q := by
        have h25 : C_big ^ 2 ≤ C_big ^ 5 := pow_le_pow_right₀ (by linarith only [hCbig10]) (by decide)
        nlinarith only [hQ_big, h25, hCbig10]
      have hb' : lv.Q * lv.Q ^ 5 ≤ lv.Q ^ 500 := by
        rw [← pow_succ' lv.Q 5]; exact hpow_le 6 500 (by decide)
      have hc' : lv.Q ^ 500 ≤ M ^ 2 := hQ500_le_M.trans (by nlinarith only [hM_ge2])
      exact (mul_le_mul_of_nonneg_right ha (by positivity)).trans (hb'.trans hc')
    calc 240 * C1 * CCZ * (n : ℝ) * M ^ 2 * lv.nu D.F t
        ≤ 480 * C_big ^ 2 * M ^ 3 * lv.Q ^ 5 := h1
      _ = (480 * C_big ^ 2 * lv.Q ^ 5) * M ^ 3 := by ring
      _ ≤ M ^ 2 * M ^ 3 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = M ^ 5 := by ring
      _ ≤ lv.D := hM_pow5_D
  -- Verify `hc_Pin_E` and `hc_Pin_m`:
  have hPin_core : ∀ t ∈ Icc 0 lv.T,
      100 * C_big ^ 2 * lv.Q ^ 100 * M * (2 / lv.delta D.F t) * √40 *
        (√(max Cp 0 * exp (-M ^ 2)) + √40 * (Ck * (16 / (lv.delta D.F t * Ds)) ^ 2 * exp (-M ^ 2))) ≤ exp (-M) := by
    intro t ht
    have hδ := lv_delta_pos h.old hs.w_pos ht
    have h3 : √40 ≤ 7 := by rw [Real.sqrt_le_iff]; norm_num
    have h4 : √(max Cp 0 * exp (-M ^ 2)) ≤ C_big * exp (-M ^ 2 / 2) := by
      rw [Real.sqrt_mul (le_max_right _ _)]
      have ha : √(max Cp 0) ≤ C_big := by
        rw [Real.sqrt_le_iff]; exact ⟨by linarith only [hCbig10], by nlinarith only [hCp_le, hCbig10]⟩
      have hb' : √(exp (-M ^ 2)) = exp (-M ^ 2 / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
      rw [hb']; exact mul_le_mul_of_nonneg_right ha (exp_pos _).le
    have h5 : √40 * (Ck * (16 / (lv.delta D.F t * Ds)) ^ 2 * exp (-M ^ 2)) ≤
        1792 * C_big * exp (2 * √M / 10) * exp (-M ^ 2 / 2) := by
      have ha : (16 / (lv.delta D.F t * Ds)) ^ 2 ≤ 256 * (lv.delta D.F t)⁻¹ ^ 2 := by
        have hDs1 : 1 ≤ Ds := by nlinarith only [hD1, hDs_ge_D2]
        have : 16 / (lv.delta D.F t * Ds) ≤ 16 * (lv.delta D.F t)⁻¹ := by
          rw [div_eq_mul_inv, mul_inv, ← mul_assoc]
          exact mul_le_of_le_one_right
            (mul_nonneg (by norm_num) (inv_nonneg.mpr (lv_delta_pos h.old hs.w_pos ht).le))
            (inv_le_one_of_one_le₀ hDs1)
        have hsq := pow_le_pow_left₀ (div_nonneg (by norm_num)
          (mul_nonneg (lv_delta_pos h.old hs.w_pos ht).le (by linarith only [hDs1]))) this 2
        linarith only [hsq]
      have hb' : (lv.delta D.F t)⁻¹ ^ 2 ≤ exp (2 * √M / 10) := by
        calc (lv.delta D.F t)⁻¹ ^ 2 ≤ exp (√M / 10) ^ 2 := pow_le_pow_left₀ (by positivity) (hinv_δ_le t ht) 2
          _ = exp (2 * √M / 10) := by rw [← Real.exp_natCast_mul]; congr 1; ring
      have hc' : exp (-M ^ 2) ≤ exp (-M ^ 2 / 2) := exp_le_exp.mpr (by nlinarith only [sq_nonneg M])
      calc √40 * (Ck * (16 / (lv.delta D.F t * Ds)) ^ 2 * exp (-M ^ 2))
          ≤ 7 * (C_big * (256 * exp (2 * √M / 10)) * exp (-M ^ 2 / 2)) :=
            mul_le_mul h3 (mul_le_mul (mul_le_mul hCk_le (ha.trans (mul_le_mul_of_nonneg_left hb' (by norm_num)))
              (by positivity) (by linarith only [hCbig10])) hc' (exp_pos _).le (by positivity))
              (by positivity) (by norm_num)
        _ = 1792 * C_big * exp (2 * √M / 10) * exp (-M ^ 2 / 2) := by ring
    have hsum : √(max Cp 0 * exp (-M ^ 2)) + √40 * (Ck * (16 / (lv.delta D.F t * Ds)) ^ 2 * exp (-M ^ 2)) ≤
        1800 * C_big * exp (2 * √M / 10) * exp (-M ^ 2 / 2) := by
      have h1e : 1 ≤ exp (2 * √M / 10) := Real.one_le_exp (by positivity)
      have hcb_pos : 0 ≤ C_big * exp (-M ^ 2 / 2) := by positivity
      have : C_big * exp (-M ^ 2 / 2) ≤ C_big * exp (2 * √M / 10) * exp (-M ^ 2 / 2) := by
        nlinarith only [h1e, hcb_pos]
      have hpos_t : 0 ≤ C_big * exp (2 * √M / 10) * exp (-M ^ 2 / 2) := by positivity
      linarith only [h4, h5, this, hpos_t]
    have hbig_pref : 100 * C_big ^ 2 * lv.Q ^ 100 * M * (2 / lv.delta D.F t) * √40 *
        (1800 * C_big * exp (2 * √M / 10)) ≤ exp (4 * √M / 10) := by
      have ha : 100 * C_big ^ 2 * lv.Q ^ 100 * M * 2 * 7 * (1800 * C_big) ≤ exp (√M / 10) := by
        refine le_trans ?_ hpoly_le_exp_sqrtM
        have h1 : 100 * 2 * 7 * 1800 * C_big ^ 3 ≤ 10000 * C_big ^ 5 * lv.Q ^ 100 := by
          have hCb : C_big ^ 3 ≤ C_big ^ 5 := pow_le_pow_right₀ (by linarith only [hCbig10]) (by decide)
          have hQ100 : 1000 ≤ lv.Q ^ 100 := by
            have h1' : 1000 ≤ lv.Q := by
              have : 100 ≤ C_big ^ 2 := by nlinarith only [hCbig10]
              have : C_big ^ 2 ≤ C_big ^ 5 := pow_le_pow_right₀ (by linarith only [hCbig10]) (by decide)
              linarith only [hQ_big, this, ‹100 ≤ C_big ^ 2›]
            exact h1'.trans (hQ_le_pow 100 (by decide))
          have hnn : 0 ≤ C_big ^ 5 := by positivity
          have hm1 : 100 * 2 * 7 * 1800 * C_big ^ 3 ≤ 10000 * C_big ^ 5 * 1000 := by
            linarith only [hCb, hnn]
          exact hm1.trans (mul_le_mul_of_nonneg_left hQ100 (by positivity))
        have h2 : lv.Q ^ 100 * lv.Q ^ 100 = lv.Q ^ 200 := hpow_add lv.Q 100 100 200 (by decide)
        have h3 : M ≤ M ^ 2 := by nlinarith only [hM_ge2]
        calc 100 * C_big ^ 2 * lv.Q ^ 100 * M * 2 * 7 * (1800 * C_big)
            = (100 * 2 * 7 * 1800 * C_big ^ 3) * lv.Q ^ 100 * M := by ring
          _ ≤ (10000 * C_big ^ 5 * lv.Q ^ 100) * lv.Q ^ 100 * M ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h3 hM_pos.le (by positivity)
          _ = 10000 * C_big ^ 5 * (lv.Q ^ 100 * lv.Q ^ 100) * M ^ 2 := by ring
          _ = 10000 * C_big ^ 5 * lv.Q ^ 200 * M ^ 2 := by rw [h2]
      calc 100 * C_big ^ 2 * lv.Q ^ 100 * M * (2 / lv.delta D.F t) * √40 * (1800 * C_big * exp (2 * √M / 10))
          ≤ (100 * C_big ^ 2 * lv.Q ^ 100 * M * 2 * 7 * (1800 * C_big)) * (lv.delta D.F t)⁻¹ * exp (2 * √M / 10) := by
            have heq : 100 * C_big ^ 2 * lv.Q ^ 100 * M * (2 / lv.delta D.F t) * √40 * (1800 * C_big * exp (2 * √M / 10)) =
                (100 * C_big ^ 2 * lv.Q ^ 100 * M * 2 * (1800 * C_big) * (lv.delta D.F t)⁻¹ * exp (2 * √M / 10)) * √40 := by ring
            have heq2 : (100 * C_big ^ 2 * lv.Q ^ 100 * M * 2 * 7 * (1800 * C_big)) * (lv.delta D.F t)⁻¹ * exp (2 * √M / 10) =
                (100 * C_big ^ 2 * lv.Q ^ 100 * M * 2 * (1800 * C_big) * (lv.delta D.F t)⁻¹ * exp (2 * √M / 10)) * 7 := by ring
            rw [heq, heq2]
            exact mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ exp (√M / 10) * exp (√M / 10) * exp (2 * √M / 10) :=
            mul_le_mul_of_nonneg_right (mul_le_mul ha (hinv_δ_le t ht) (by positivity) (exp_pos _).le) (exp_pos _).le
        _ = exp (4 * √M / 10) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hexp_fin : 4 * √M / 10 - M ^ 2 / 2 ≤ -M := by
      have hsq : √M ≤ M := by rw [Real.sqrt_le_iff]; exact ⟨hM_pos.le, by nlinarith only [hM_ge2]⟩
      have hM10 : 10 ≤ M := by
        have : 10 ≤ lv.Q := by linarith only [hQ_big, (show 0 ≤ C_big ^ 5 by positivity)]
        exact (this.trans (hQ_le_pow 500 (by decide))).trans hQ500_le_M
      nlinarith only [hsq, hM10]
    calc 100 * C_big ^ 2 * lv.Q ^ 100 * M * (2 / lv.delta D.F t) * √40 *
          (√(max Cp 0 * exp (-M ^ 2)) + √40 * (Ck * (16 / (lv.delta D.F t * Ds)) ^ 2 * exp (-M ^ 2)))
        ≤ (100 * C_big ^ 2 * lv.Q ^ 100 * M * (2 / lv.delta D.F t) * √40 * (1800 * C_big * exp (2 * √M / 10))) *
            exp (-M ^ 2 / 2) := by
          have := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 100 * C_big ^ 2 * lv.Q ^ 100 * M * (2 / lv.delta D.F t) * √40 by positivity)
          linarith only [this]
      _ ≤ exp (4 * √M / 10) * exp (-M ^ 2 / 2) := mul_le_mul_of_nonneg_right hbig_pref (exp_pos _).le
      _ = exp (4 * √M / 10 - M ^ 2 / 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ exp (-M) := exp_le_exp.mpr hexp_fin
  have hc_Pin_E : ∀ t ∈ Icc 0 lv.T,
      2 * lv.Q ^ 100 * (2 / lv.delta D.F t) * √40 *
        (√(max Cp 0 * exp (-M ^ 2)) + √40 * (Ck * (16 / (lv.delta D.F t * Ds)) ^ 2 * exp (-M ^ 2))) ≤ exp (-M) := by
    intro t ht
    refine le_trans ?_ (hPin_core t ht)
    have h1 : 2 ≤ 100 * C_big ^ 2 * M := by nlinarith only [hCbig10, hM_ge2]
    have hQ100 : 0 ≤ lv.Q ^ 100 := pow_nonneg (zero_le_one.trans hQ1) 100
    have h2 : 2 * lv.Q ^ 100 ≤ 100 * C_big ^ 2 * lv.Q ^ 100 * M := by
      have hm := mul_le_mul_of_nonneg_right h1 hQ100
      have heq : 100 * C_big ^ 2 * M * lv.Q ^ 100 = 100 * C_big ^ 2 * lv.Q ^ 100 * M := by ring
      rwa [heq] at hm
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2
      (div_nonneg zero_le_two (lv_delta_pos h.old hs.w_pos ht).le)) (sqrt_nonneg _)) (by positivity)
  have hc_Pin_m : ∀ t ∈ Icc 0 lv.T,
      (K1_mono / by_) * (2 / lv.delta D.F t) * √40 *
        (√(max Cp 0 * exp (-M ^ 2)) + √40 * (Ck * (16 / (lv.delta D.F t * Ds)) ^ 2 * exp (-M ^ 2))) ≤ exp (-M) := by
    intro t ht
    refine le_trans ?_ (hPin_core t ht)
    have h1 : K1_mono / by_ ≤ 8 * C_big ^ 2 * M := by
      have heq : K1_mono / by_ = 4 * (n : ℝ) * K1_mono * W.gamma⁻¹ := by
        dsimp only [by_]; field_simp [W.gamma_pos.ne', hn_pos.ne']
      rw [heq]
      have ha : K1_mono * W.gamma⁻¹ ≤ C_big ^ 2 := by
        have := mul_le_mul hK1m_le hγinv_le (inv_nonneg.mpr W.gamma_pos.le) (by linarith only [hCbig10])
        linarith only [this]
      calc 4 * (n : ℝ) * K1_mono * W.gamma⁻¹
          = 4 * (n : ℝ) * (K1_mono * W.gamma⁻¹) := by ring
        _ ≤ 4 * (2 * M) * C_big ^ 2 := mul_le_mul (by linarith only [hn_le_2M]) ha
            (mul_nonneg (by linarith only [hK1m1]) (inv_nonneg.mpr W.gamma_pos.le)) (by linarith only [hM_pos])
        _ = 8 * C_big ^ 2 * M := by ring
    have hQ100 : 1 ≤ lv.Q ^ 100 := one_le_pow₀ hQ1
    have h2 : K1_mono / by_ ≤ 100 * C_big ^ 2 * lv.Q ^ 100 * M := by
      have h100 : K1_mono / by_ ≤ 100 * C_big ^ 2 * M := by
        have : 0 ≤ C_big ^ 2 * M := by positivity
        linarith only [h1, this]
      have hm := mul_le_mul_of_nonneg_left hQ100 (show 0 ≤ 100 * C_big ^ 2 * M by positivity)
      have heq : 100 * C_big ^ 2 * M * lv.Q ^ 100 = 100 * C_big ^ 2 * lv.Q ^ 100 * M := by ring
      rw [mul_one, heq] at hm
      exact h100.trans hm
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2
      (div_nonneg zero_le_two (lv_delta_pos h.old hs.w_pos ht).le)) (sqrt_nonneg _)) (by positivity)
  -- Verify `hc_KdLp_m` and `n * eps' ≤ 1` using `log_sq_le_sixteen_sqrt`:
  have hQ30100_eps : exp (30100 * log lv.L ^ 2) * eps ≤ 1 := by
    dsimp only [eps]
    rw [← Real.exp_add]
    refine exp_le_one_iff.mpr ?_
    have hlog2 := log_sq_le_sixteen_sqrt (show 1 ≤ lv.L by linarith only [hs.L_gt_one])
    have hsqrt_L : 1000000 * C_big ≤ √lv.L := by
      have h1 : (1000000 * C_big) ^ 2 ≤ L_const := by
        dsimp only [L_const]
        have : 1000000 * C_big ≤ 1000000 * C_big ^ 4 + 1000000 := by
          have : C_big ≤ C_big ^ 4 := le_self_pow₀ (by linarith only [hCbig10]) (by decide)
          linarith only [this]
        have hC4nn : 0 ≤ C_big ^ 4 := pow_nonneg (by linarith only [hCbig10]) 4
        have hsq := sq_le_sq' (by linarith only [hC4nn, hCbig10]) this
        linarith only [hsq, exp_pos (√(|log (10000 * C_big ^ 5 + 100)| + 100))]
      exact Real.le_sqrt_of_sq_le (h1.trans hL_ge_const)
    have h1 : 30100 * log lv.L ^ 2 ≤ 481600 * √lv.L := by linarith only [hlog2]
    have h2 : 481600 * √lv.L ≤ cε * lv.L := by
      have hL_sq : √lv.L * √lv.L = lv.L := Real.mul_self_sqrt (by linarith only [hs.L_gt_one])
      have hc1' : 481600 ≤ cε * √lv.L := by
        have hmul := mul_le_mul_of_nonneg_left hsqrt_L hcε.le
        have hcc : 1 ≤ cε * C_big := by
          have := mul_le_mul_of_nonneg_left hcεinv_le hcε.le
          rwa [mul_inv_cancel₀ hcε.ne'] at this
        nlinarith only [hmul, hcc]
      have hmul := mul_le_mul_of_nonneg_right hc1' (sqrt_nonneg lv.L)
      rw [mul_assoc, hL_sq] at hmul
      exact hmul
    linarith only [h1, h2]
  have hc_KdLp_m : (K1_mono / by_) * (40 * C_KdLp * M ^ 2 * lv.Q ^ 5 * eps) ≤ 1 := by
    have h1 : (K1_mono / by_) * (40 * C_KdLp * M ^ 2 * lv.Q ^ 5) ≤ exp (30100 * log lv.L ^ 2) := by
      have heq : K1_mono / by_ = 4 * (n : ℝ) * K1_mono * W.gamma⁻¹ := by
        dsimp only [by_]; field_simp [W.gamma_pos.ne', hn_pos.ne']
      rw [heq]
      have ha : 320 * K1_mono * W.gamma⁻¹ * C_KdLp ≤ lv.Q := by
        have h3 : K1_mono * W.gamma⁻¹ * C_KdLp ≤ C_big ^ 3 := by
          have a1 := mul_le_mul hK1m_le hγinv_le (inv_nonneg.mpr W.gamma_pos.le) (by linarith only [hCbig10])
          have a2 := mul_le_mul a1 hCKdLp_le (by linarith only [hCKdLp1]) (by positivity)
          linarith only [a2]
        have h35 : C_big ^ 3 ≤ C_big ^ 5 := pow_le_pow_right₀ (by linarith only [hCbig10]) (by decide)
        linarith only [hQ_big, h3, h35, (show 0 ≤ C_big ^ 5 by positivity)]
      have hM3 : M ^ 3 = exp (30000 * log lv.L ^ 2) := by
        rw [hM_exp, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
      calc 4 * (n : ℝ) * K1_mono * W.gamma⁻¹ * (40 * C_KdLp * M ^ 2 * lv.Q ^ 5)
          ≤ 4 * (2 * M) * K1_mono * W.gamma⁻¹ * (40 * C_KdLp * M ^ 2 * lv.Q ^ 5) := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn_le_2M (by norm_num : (0 : ℝ) ≤ 4))
              (mul_nonneg (mul_nonneg (by linarith only [hK1m1]) (inv_nonneg.mpr W.gamma_pos.le))
                (show 0 ≤ 40 * C_KdLp * M ^ 2 * lv.Q ^ 5 by positivity))
            linarith only [this]
        _ = (320 * K1_mono * W.gamma⁻¹ * C_KdLp) * lv.Q ^ 5 * M ^ 3 := by ring
        _ ≤ lv.Q * lv.Q ^ 5 * exp (30000 * log lv.L ^ 2) := by
            rw [hM3]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) (exp_pos _).le
        _ = exp (30006 * log lv.L ^ 2) := by
            rw [← pow_succ' lv.Q 5, Q_pow_eq_exp hQ_def 6, ← Real.exp_add]; congr 1; push_cast; ring
        _ ≤ exp (30100 * log lv.L ^ 2) := hexp_mono 30006 30100 (by norm_num)
    rw [show (K1_mono / by_) * (40 * C_KdLp * M ^ 2 * lv.Q ^ 5 * eps) =
        ((K1_mono / by_) * (40 * C_KdLp * M ^ 2 * lv.Q ^ 5)) * eps by ring]
    exact (mul_le_mul_of_nonneg_right h1 heps_pos.le).trans hQ30100_eps
  -- Remaining small inequalities:
  have hM100 : 100 ≤ M := by
    have : 100 ≤ lv.Q := by linarith only [hQ_big, (pow_nonneg (by linarith only [hCbig10]) 5 : 0 ≤ C_big ^ 5)]
    exact (this.trans (hQ_le_pow 500 (by decide))).trans hQ500_le_M
  have hc_res_E : 80 * exp (-2 * M) ≤ exp (-M) := by
    have h1 : 80 ≤ exp M := by
      have := Real.add_one_le_exp M; linarith only [this, hM100]
    have := mul_le_mul_of_nonneg_right h1 (exp_pos (-2 * M)).le
    rw [← Real.exp_add] at this
    convert this using 2; ring
  have hc_init_E : 40 * exp (-4 * M) ≤ exp (-M) := by
    have h1 : 40 ≤ exp (3 * M) := by
      have := Real.add_one_le_exp (3 * M); linarith only [this, hM100]
    have := mul_le_mul_of_nonneg_right h1 (exp_pos (-4 * M)).le
    rw [← Real.exp_add] at this
    convert this using 2; ring
  have hc_coeff_E : 4 + 3 * lv.Q ^ 100 * lv.Q ^ 5 * √C_L2 ≤ lv.Q ^ 200 := by
    have hsq : √C_L2 ≤ C_big := by
      rw [Real.sqrt_le_iff]; exact ⟨by linarith only [hCbig10], by nlinarith only [hCL2_le, hCbig10]⟩
    have h1 : 3 * √C_L2 ≤ lv.Q := by
      have hCb5 : C_big ≤ C_big ^ 5 := le_self_pow₀ (by linarith only [hCbig10]) (by decide)
      linarith only [hsq, hQ_big, hCb5, hCbig10]
    have h2 : 3 * lv.Q ^ 100 * lv.Q ^ 5 * √C_L2 ≤ lv.Q ^ 106 := by
      have ha : (3 * √C_L2) * (lv.Q ^ 100 * lv.Q ^ 5) ≤ lv.Q * lv.Q ^ 105 := by
        rw [hpow_add lv.Q 100 5 105 (by decide)]
        exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (zero_le_one.trans hQ1) 105)
      rw [← pow_succ' lv.Q 105] at ha
      have heq : 3 * lv.Q ^ 100 * lv.Q ^ 5 * √C_L2 = (3 * √C_L2) * (lv.Q ^ 100 * lv.Q ^ 5) := by ring
      rw [heq]; exact ha
    have h3 : lv.Q ^ 106 ≤ lv.Q ^ 199 := hpow_le 106 199 (by decide)
    have h4 : 4 + lv.Q ^ 199 ≤ lv.Q ^ 200 := by
      have hQ10 : 10 ≤ lv.Q := by linarith only [hQ_big, (show 0 ≤ C_big ^ 5 by positivity)]
      have h1' : 1 ≤ lv.Q ^ 199 := one_le_pow₀ hQ1
      have hm := mul_le_mul_of_nonneg_right hQ10 (zero_le_one.trans h1')
      have h200 : lv.Q ^ 200 = lv.Q * lv.Q ^ 199 := pow_succ' lv.Q 199
      rw [h200]
      linarith only [hm, h1']
    linarith only [h2, h3, h4]
  have hc_coeff_m1 : 6 ≤ lv.Q ^ 200 := by
    have : 6 ≤ lv.Q := by linarith only [hQ_big, (pow_nonneg (by linarith only [hCbig10]) 5 : 0 ≤ C_big ^ 5)]
    exact this.trans (hQ_le_pow 200 (by decide))
  have hc_coeff_m2 : (K1_mono / by_) * lv.Q ^ 5 * √C_L2 ≤ lv.Q ^ 200 * (n : ℝ) := by
    have heq : K1_mono / by_ = 4 * (n : ℝ) * K1_mono * W.gamma⁻¹ := by
      dsimp only [by_]; field_simp [W.gamma_pos.ne', hn_pos.ne']
    rw [heq]
    have hsq : √C_L2 ≤ C_big := by
      rw [Real.sqrt_le_iff]; exact ⟨by linarith only [hCbig10], by nlinarith only [hCL2_le, hCbig10]⟩
    have ha : 4 * K1_mono * W.gamma⁻¹ * √C_L2 ≤ lv.Q := by
      have h3 : K1_mono * W.gamma⁻¹ * √C_L2 ≤ C_big ^ 3 := by
        have a1 := mul_le_mul hK1m_le hγinv_le (inv_nonneg.mpr W.gamma_pos.le) (by linarith only [hCbig10])
        have a2 := mul_le_mul a1 hsq (sqrt_nonneg _) (by positivity)
        linarith only [a2]
      have h35 : C_big ^ 3 ≤ C_big ^ 5 := pow_le_pow_right₀ (by linarith only [hCbig10]) (by decide)
      linarith only [hQ_big, h3, h35, (show 0 ≤ C_big ^ 5 by positivity)]
    have hb' : lv.Q * lv.Q ^ 5 ≤ lv.Q ^ 200 := by
      rw [← pow_succ' lv.Q 5]; exact hpow_le 6 200 (by decide)
    calc 4 * (n : ℝ) * K1_mono * W.gamma⁻¹ * lv.Q ^ 5 * √C_L2
        = ((4 * K1_mono * W.gamma⁻¹ * √C_L2) * lv.Q ^ 5) * (n : ℝ) := by ring
      _ ≤ (lv.Q * lv.Q ^ 5) * (n : ℝ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) hn_pos.le
      _ ≤ lv.Q ^ 200 * (n : ℝ) := mul_le_mul_of_nonneg_right hb' hn_pos.le
  have hc_add : (6 * lv.T + 1) * exp (-M) ≤ exp (-M / 2) := by
    have h1 : 6 * lv.T + 1 ≤ exp (M / 2) := by
      have hT : 6 * lv.T + 1 ≤ 7 * lv.Q := by linarith only [hs.T_le_Q, hQ1]
      have hQ_M : 7 * lv.Q ≤ M / 2 := by
        have hQ2 : 14 * lv.Q ≤ lv.Q ^ 2 := by
          have : 14 ≤ lv.Q := by linarith only [hQ_big, (show 0 ≤ C_big ^ 5 by positivity)]
          nlinarith only [this, hQ1]
        have : lv.Q ^ 2 ≤ M := (hpow_le 2 500 (by decide)).trans hQ500_le_M
        linarith only [hQ2, this]
      have hexp := Real.add_one_le_exp (M / 2)
      linarith only [hT, hQ_M, hexp]
    have := mul_le_mul_of_nonneg_right h1 (exp_pos (-M)).le
    rw [← Real.exp_add] at this
    convert this using 2; ring
  have hc_drift : 40 * (K1_mono / by_) * η ≤ exp (-M) := by
    have hη2 : η ≤ by_ / (40 * K1_mono + 1) * exp (-M) := min_le_right _ _
    have h1 : 40 * (K1_mono / by_) * (by_ / (40 * K1_mono + 1)) = 40 * K1_mono / (40 * K1_mono + 1) := by
      field_simp [hby_pos.ne', (show 40 * K1_mono + 1 ≠ 0 by positivity)]
    have h2 : 40 * K1_mono / (40 * K1_mono + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith only []
    calc 40 * (K1_mono / by_) * η
        ≤ 40 * (K1_mono / by_) * (by_ / (40 * K1_mono + 1) * exp (-M)) :=
          mul_le_mul_of_nonneg_left hη2 (by positivity)
      _ = (40 * (K1_mono / by_) * (by_ / (40 * K1_mono + 1))) * exp (-M) := by ring
      _ ≤ 1 * exp (-M) := mul_le_mul_of_nonneg_right (h1.le.trans h2) (exp_pos _).le
      _ = exp (-M) := one_mul _
  -- Combine `E_tilde` and `m_tilde` into `A i t := E_tilde i t + (eps')^2 * m_tilde i t`!
  set eps' : ℝ := max eps (exp (-M / 20))
  have heps'_pos : 0 < eps' := lt_of_lt_of_le (exp_pos _) (le_max_right _ _)
  have heps_le_eps' : eps ≤ eps' := le_max_left _ _
  have heps'_le1 : eps' ≤ 1 := max_le
    (exp_le_one_iff.mpr (by have : 0 < lv.L := zero_lt_one.trans hs.L_gt_one; nlinarith only [this, hcε]))
    (exp_le_one_iff.mpr (by linarith only [hM_pos]))
  have hn_eps'_le1 : (n : ℝ) * eps' ≤ 1 := by
    have h1 : (n : ℝ) * eps ≤ 1 := by
      have ha : (n : ℝ) ≤ exp (30100 * log lv.L ^ 2) :=
        hn_le_2M.trans (by
          rw [hM_exp]
          have h2 : 2 * exp (10000 * log lv.L ^ 2) ≤ lv.Q * exp (10000 * log lv.L ^ 2) :=
            mul_le_mul_of_nonneg_right hs.Q_ge_two (exp_pos _).le
          have h3 : lv.Q * exp (10000 * log lv.L ^ 2) = exp (10001 * log lv.L ^ 2) := by
            rw [hQ_exp1, ← Real.exp_add]; congr 1; ring
          exact h2.trans (h3.le.trans (hexp_mono 10001 30100 (by norm_num))))
      exact (mul_le_mul_of_nonneg_right ha heps_pos.le).trans hQ30100_eps
    have h2 : (n : ℝ) * exp (-M / 20) ≤ 1 := by
      have ha : (n : ℝ) ≤ exp (M / 20) := by
        have h2M : 2 * M ≤ (M / 20) ^ 2 / 2 := by
          have hM2000 : 2000 ≤ M := by
            have hQ2000 : 2000 ≤ lv.Q := by
              have hC5 : 1 ≤ C_big ^ 5 := one_le_pow₀ (by linarith only [hCbig10])
              linarith only [hQ_big, hC5]
            exact (hQ2000.trans (hQ_le_pow 500 (by decide))).trans hQ500_le_M
          nlinarith only [hM2000]
        have hexp := Real.sum_le_exp_of_nonneg (show 0 ≤ M / 20 by positivity) 3
        simp [Finset.sum_range_succ, Nat.factorial] at hexp
        linarith only [hn_le_2M, h2M, hexp]
      calc (n : ℝ) * exp (-M / 20) ≤ exp (M / 20) * exp (-M / 20) := mul_le_mul_of_nonneg_right ha (exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, show M / 20 + -M / 20 = 0 by ring, Real.exp_zero]
    by_cases hcmp : eps ≤ exp (-M / 20)
    · rwa [show eps' = exp (-M / 20) from max_eq_right hcmp]
    · rwa [show eps' = eps from max_eq_left (le_of_not_ge hcmp)]
  let A : ℕ → ℝ → ℝ := fun i t => E_tilde i t + eps' ^ 2 * m_tilde i t
  -- Apply `factorial_gronwall` to `A` for `i ≤ n` (extend `A i = 0` for `i > n`? Better: define `A'` truncated at `n`!):
  let A' : ℕ → ℝ → ℝ := fun i t => if i ≤ n then A i t else 0
  have hA'_cont : ∀ i, ContinuousOn (A' i) (Icc 0 lv.T) := fun i => by
    by_cases hi : i ≤ n
    · simp only [A', hi, ↓reduceIte]
      exact (hE_cont i hi).add (continuousOn_const.mul (hm_cont i hi))
    · simp only [A', hi, ↓reduceIte]; exact continuousOn_const
  have hA'_0 : ∀ t ∈ Icc 0 lv.T, A' 0 t ≤ 80 := fun t _ => by
    simp only [A', Nat.zero_le, ↓reduceIte, A, E_tilde, m_tilde]
    nlinarith only [heps'_pos, heps'_le1]
  have hA'_step : ∀ i, ∀ t ∈ Icc 0 lv.T, A' (i + 1) t ≤ lv.Q ^ 300 * (∫ s in (0 : ℝ)..t, A' i s) + 2 * exp (-M / 2) := by
    intro i t ht
    by_cases hi1 : i + 1 ≤ n
    · have hi : i ≤ n := Nat.le_of_succ_le hi1
      simp only [A', hi1, hi, ↓reduceIte]
      have hξ_c_le : ξ (i + 1) + b ≤ 2 * lv.D := by
        have h1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
        dsimp only [ξ, b]
        have ha : lv.D / (n : ℝ) ≤ ((i + 1 : ℕ) : ℝ) * (lv.D / (n : ℝ)) := by nlinarith only [h1, div_pos hD_pos hn_pos]
        have hb' : lv.D / (3 * (n : ℝ)) ≤ lv.D / (n : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith only [hD_pos, hn_pos]
        linarith only [ha, hb']
      have hξ_p_le : ξ i ≤ 2 * lv.D :=
        sub_le_self _ (mul_nonneg (Nat.cast_nonneg i) (div_nonneg hD_pos.le hn_pos.le))
      have h2b_le : 2 * b ≤ ξ (i + 1) + b := by
        have hi_le_n : ((i + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi1
        have hξ_ge : lv.D ≤ ξ (i + 1) := by
          dsimp only [ξ]
          have ha : ((i + 1 : ℕ) : ℝ) * (lv.D / (n : ℝ)) ≤ lv.D := by
            rw [mul_div_assoc', div_le_iff₀ hn_pos]; nlinarith only [hi_le_n, hD_pos]
          linarith only [ha]
        have hb_le : b ≤ lv.D := by
          dsimp only [b]; rw [div_le_iff₀ (by positivity)]
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
          nlinarith only [hD_pos, hn1]
        linarith only [hξ_ge, hb_le]
      have hsep_d : ξ (i + 1) + b + dd < ξ i := by
        have hd_lt : dd < 2 * b := by
          rw [hdd_eq]; unfold Level.d; dsimp only [b]
          rw [← hM_eq, show 2 * (lv.D / (3 * (n : ℝ))) = 2 * lv.D / (3 * (n : ℝ)) by ring,
            div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hn_le_2M, hM_ge2, hD_pos]
        linarith only [hξ_step i, hd_lt]
      have hsep_γ : ξ (i + 1) + b + W.gamma / 4 < ξ i := by
        have hγ_lt : W.gamma / 4 < 2 * b := by
          have h1 : W.gamma / 4 ≤ 1 / 32 := by linarith only [W.gamma_le]
          have h2 : 1 ≤ b := by
            dsimp only [b]; rw [one_le_div (by positivity)]
            have : 6 * M ≤ lv.D := by
              have : 6 ≤ M := by linarith only [hM100]
              nlinarith only [this, hM2_le_D]
            linarith only [hn_le_2M, this]
          linarith only [h1, h2]
        linarith only [hξ_step i, hγ_lt]
      -- Verify `E_tilde i` and `m_tilde i` upper-bound the integrals on `Ω_{ξ i}`!
      have hE_prev_ge : ∀ s ∈ Icc 0 lv.T,
          ∫ z in lv.OmegaPhys D.F s (ξ i), (D.q s z - o.W s (lv.chartInv D.F s z)) ^ 2 ≤ E_tilde i s := by
        intro s hs'
        have hBps := zero_lt_one.trans_le (delta_bounds_of_scales h.old hs hs').2.2.2.1
        have hOm_cell : lv.OmegaPhys D.F s (ξ i) ⊆ cell := fun z hz =>
          hOmegaDs_cell s hs' (by
            have h2D_Ds : 2 * lv.D ≤ Ds := by nlinarith only [hs.D_ge_two, hDs_ge_D2]
            exact ⟨hz.1.trans_le (mul_le_mul_of_nonneg_right (hξ_p_le.trans h2D_Ds) hBps.le),
                   hz.2.trans_le (hξ_p_le.trans h2D_Ds)⟩)
        have hvol_cell : volume.real cell ≤ 40 := by
          rw [Measure.real_def, cell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
            ← ENNReal.ofReal_mul (by linarith only [pi_pos]),
            ENNReal.toReal_ofReal (by nlinarith only [pi_pos])]
          have := pi_lt_d2; nlinarith only [this, pi_pos]
        have hsq_le1 : ∀ z, (D.q s z - o.W s (lv.chartInv D.F s z)) ^ 2 ≤ 1 := fun z => by
          have a := h.rangeq s hs' z; have b' := ho.range_all s hs' (lv.chartInv D.F s z)
          have hd : |D.q s z - o.W s (lv.chartInv D.F s z)| ≤ 1 :=
            abs_le.mpr ⟨by linarith only [a.1, b'.2], by linarith only [a.2, b'.1]⟩
          rw [← sq_abs]; nlinarith only [hd, abs_nonneg (D.q s z - o.W s (lv.chartInv D.F s z))]
        have hsq_int : IntegrableOn (fun z => (D.q s z - o.W s (lv.chartInv D.F s z)) ^ 2) cell := by
          refine (integrableOn_const (C := (1 : ℝ)) (hC := eNorm_ne_top) (hs := Repr.isCompact_cell.measure_lt_top.ne)).mono'
            (((h.tq.contDiff_slice hs').continuous.measurable.sub
              ((ho.meas s hs').comp (chartInvCLM lv D.F s).continuous.measurable)).pow_const 2).aestronglyMeasurable ?_
          filter_upwards with z; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsq_le1 z
        by_cases hi0 : i = 0
        · simp only [E_tilde, hi0, ↓reduceIte]
          calc ∫ z in lv.OmegaPhys D.F s (ξ 0), (D.q s z - o.W s (lv.chartInv D.F s z)) ^ 2
              ≤ ∫ _ in lv.OmegaPhys D.F s (ξ 0), (1 : ℝ) :=
                setIntegral_mono_on (hsq_int.mono_set (by simpa [hi0] using hOm_cell))
                  (integrableOn_const (hC := eNorm_ne_top) (hs := (lt_of_le_of_lt (measure_mono (by simpa [hi0] using hOm_cell))
                    Repr.isCompact_cell.measure_lt_top).ne))
                  (measurableSet_OmegaPhys lv D.F s (ξ 0)) fun z _ => hsq_le1 z
            _ = volume.real (lv.OmegaPhys D.F s (ξ 0)) := by simp
            _ ≤ 40 := (measureReal_mono (by simpa [hi0] using hOm_cell) Repr.isCompact_cell.measure_lt_top.ne).trans hvol_cell
        · simp only [E_tilde, hi0, ↓reduceIte]
          have h1 : ∫ z in lv.OmegaPhys D.F s (ξ i), (D.q s z - o.W s (lv.chartInv D.F s z)) ^ 2 =
              ∫ z in lv.OmegaPhys D.F s (ξ i),
                rectCutoff lv D.F (ξ i + b) b s z * (D.q s z - o.W s (lv.chartInv D.F s z)) ^ 2 := by
            refine setIntegral_congr_fun (measurableSet_OmegaPhys lv D.F s (ξ i)) fun z hz => ?_
            have hone : rectCutoff lv D.F (ξ i + b) b s z = 1 :=
              rectCutoff_eq_one lv hb_pos hBps (by rw [add_sub_cancel_right]; exact hz)
            rw [hone, one_mul]
          rw [h1]
          have hI_prod : IntegrableOn (fun z => rectCutoff lv D.F (ξ i + b) b s z *
              (D.q s z - o.W s (lv.chartInv D.F s z)) ^ 2) cell := by
            refine hsq_int.mono' ?_ ?_
            · exact ((rectCutoff_contDiff_space (ξ := ξ i + b) lv hb_pos (by
                have hi_le_n : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi
                have hξ_ge : lv.D ≤ ξ i := by
                  dsimp only [ξ]
                  have ha : (i : ℝ) * (lv.D / (n : ℝ)) ≤ lv.D := by
                    rw [mul_div_assoc', div_le_iff₀ hn_pos]; nlinarith only [hi_le_n, hD_pos]
                  linarith only [ha]
                have hb_le : b ≤ lv.D := by
                  dsimp only [b]; rw [div_le_iff₀ (by positivity)]
                  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
                  nlinarith only [hD_pos, hn1]
                linarith only [hξ_ge, hb_le, hb_pos]) hBps.le).continuous.aestronglyMeasurable).mul hsq_int.aestronglyMeasurable
            · filter_upwards with z
              have hrc := rectCutoff_range lv D.F (ξ i + b) b s z
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrc.1 (sq_nonneg _))]
              nlinarith only [hrc.1, hrc.2, sq_nonneg (D.q s z - o.W s (lv.chartInv D.F s z))]
          exact setIntegral_mono_set hI_prod
            (ae_of_all _ fun z => mul_nonneg (rectCutoff_range lv D.F (ξ i + b) b s z).1 (sq_nonneg _))
            (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hOm_cell]; simp))
      have hm_prev_ge : ∀ s ∈ Icc 0 lv.T,
          ∫ z in lv.OmegaPhys D.F s (ξ i) ∩ {z | y i s ≤ |(lv.chartInv D.F s z).2|},
            D.tail s z / (lv.amp D.F * eps) ≤ m_tilde i s := by
        intro s hs'
        have hBps := zero_lt_one.trans_le (delta_bounds_of_scales h.old hs hs').2.2.2.1
        have hOm_cell : lv.OmegaPhys D.F s (ξ i) ⊆ cell := fun z hz =>
          hOmegaDs_cell s hs' (by
            have h2D_Ds : 2 * lv.D ≤ Ds := by nlinarith only [hs.D_ge_two, hDs_ge_D2]
            exact ⟨hz.1.trans_le (mul_le_mul_of_nonneg_right (hξ_p_le.trans h2D_Ds) hBps.le),
                   hz.2.trans_le (hξ_p_le.trans h2D_Ds)⟩)
        have hS_cell : lv.OmegaPhys D.F s (ξ i) ∩ {z | y i s ≤ |(lv.chartInv D.F s z).2|} ⊆ cell :=
          Set.inter_subset_left.trans hOm_cell
        have hS_meas : MeasurableSet (lv.OmegaPhys D.F s (ξ i) ∩ {z | y i s ≤ |(lv.chartInv D.F s z).2|}) :=
          (measurableSet_OmegaPhys lv D.F s (ξ i)).inter
            (measurableSet_le measurable_const
              (continuous_abs.measurable.comp (continuous_snd.measurable.comp (chartInvCLM lv D.F s).continuous.measurable)))
        have hvol_cell : volume.real cell ≤ 40 := by
          rw [Measure.real_def, cell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
            ← ENNReal.ofReal_mul (by linarith only [pi_pos]),
            ENNReal.toReal_ofReal (by nlinarith only [pi_pos])]
          have := pi_lt_d2; nlinarith only [this, pi_pos]
        have hv_rng : ∀ z, 0 ≤ D.tail s z / (lv.amp D.F * eps) ∧ D.tail s z / (lv.amp D.F * eps) ≤ 1 := fun z =>
          ⟨div_nonneg (h.rangetail s hs' z).1 (mul_pos hamp_pos heps_pos).le,
           (div_le_one (mul_pos hamp_pos heps_pos)).mpr (h.rangetail s hs' z).2⟩
        have hv_int : IntegrableOn (fun z => D.tail s z / (lv.amp D.F * eps)) cell :=
          (((h.ttail.contDiff_slice hs').continuous.div_const _).continuousOn).integrableOn_compact Repr.isCompact_cell
        by_cases hi0 : i = 0
        · simp only [m_tilde, hi0, ↓reduceIte]
          calc ∫ z in lv.OmegaPhys D.F s (ξ 0) ∩ {z | y 0 s ≤ |(lv.chartInv D.F s z).2|},
                  D.tail s z / (lv.amp D.F * eps)
              ≤ ∫ _ in lv.OmegaPhys D.F s (ξ 0) ∩ {z | y 0 s ≤ |(lv.chartInv D.F s z).2|}, (1 : ℝ) :=
                setIntegral_mono_on (hv_int.mono_set (by simpa [hi0] using hS_cell))
                  (integrableOn_const (hC := eNorm_ne_top) (hs := (lt_of_le_of_lt (measure_mono (by simpa [hi0] using hS_cell))
                    Repr.isCompact_cell.measure_lt_top).ne))
                  (by simpa [hi0] using hS_meas) fun z _ => (hv_rng z).2
            _ = volume.real (lv.OmegaPhys D.F s (ξ 0) ∩ {z | y 0 s ≤ |(lv.chartInv D.F s z).2|}) := by simp
            _ ≤ 40 := (measureReal_mono (by simpa [hi0] using hS_cell) Repr.isCompact_cell.measure_lt_top.ne).trans hvol_cell
        · simp only [m_tilde, hi0, ↓reduceIte]
          have h1 : ∫ z in lv.OmegaPhys D.F s (ξ i) ∩ {z | y i s ≤ |(lv.chartInv D.F s z).2|},
                D.tail s z / (lv.amp D.F * eps) =
              ∫ z in lv.OmegaPhys D.F s (ξ i) ∩ {z | y i s ≤ |(lv.chartInv D.F s z).2|},
                rectCutoff lv D.F (ξ i + b) b s z * vertCutoff lv D.F (y i) by_ s z *
                  (D.tail s z / (lv.amp D.F * eps)) := by
            refine setIntegral_congr_fun hS_meas fun z hz => ?_
            have hone1 : rectCutoff lv D.F (ξ i + b) b s z = 1 :=
              rectCutoff_eq_one lv hb_pos hBps (by rw [add_sub_cancel_right]; exact hz.1)
            have hone2 : vertCutoff lv D.F (y i) by_ s z = 1 :=
              vertCutoff_eq_one_of_ge lv D.F (y i) hby_pos hz.2
            rw [hone1, hone2, one_mul, one_mul]
          rw [h1]
          have hI_prod : IntegrableOn (fun z => rectCutoff lv D.F (ξ i + b) b s z *
              vertCutoff lv D.F (y i) by_ s z * (D.tail s z / (lv.amp D.F * eps))) cell := by
            have hα_sm := rectCutoff_contDiff_space (ξ := ξ i + b) lv hb_pos (by
              have hi_le_n : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi
              have hξ_ge : lv.D ≤ ξ i := by
                dsimp only [ξ]
                have ha : (i : ℝ) * (lv.D / (n : ℝ)) ≤ lv.D := by
                  rw [mul_div_assoc', div_le_iff₀ hn_pos]; nlinarith only [hi_le_n, hD_pos]
                linarith only [ha]
              have hb_le : b ≤ lv.D := by
                dsimp only [b]; rw [div_le_iff₀ (by positivity)]
                have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
                nlinarith only [hD_pos, hn1]
              linarith only [hξ_ge, hb_le, hb_pos]) hBps.le
            have hβ_sm := vertCutoff_contDiff_space lv D.F (y i) (t := s) hby_pos (by
              have h1' := (hy_range i hi s hs').1
              have h2 : by_ < W.gamma := by
                dsimp only [by_]; rw [div_lt_iff₀ (by positivity)]
                have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
                nlinarith only [W.gamma_pos, hn1]
              linarith only [h1', h2])
            exact (((hα_sm.continuous.mul hβ_sm.continuous).mul ((h.ttail.contDiff_slice hs').continuous.div_const _)).continuousOn).integrableOn_compact
              Repr.isCompact_cell
          exact setIntegral_mono_set hI_prod
            (ae_of_all _ fun z => mul_nonneg (mul_nonneg (rectCutoff_range lv D.F (ξ i + b) b s z).1
              (vertCutoff_range lv D.F (y i) by_ s z).1) (hv_rng z).1)
            (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hS_cell]; simp))
      -- Call `one_step_E_tilde` and `one_step_m_tilde`!
      have hE_step := one_step_E_tilde hcε h hs hOM hM_hi hF_hi ho hV0 hV1 hq0
        hC1_pos hCk1 hCCZ1 (by linarith only [hCL2_ge1])
        (fun hb' hξ' hpos' hδ' hB1' => (hgrad_rect lv hb' hξ' hpos' hδ' hB1').1)
        hvk hCZ hKdL2 hM_eq hDs_eq hdd_eq hRb_eq hM_ge2 h2D_in hrin_le hOmegaDs_cell h2D_taylor h2D_osqr
        hRb_lt_2Rb h2D_zero_pi h2D_bdy_zero hb_pos h2b_le hξ_c_le hξ_p_le hsep_d hsep_γ
        (fun s hs' => (hy_range i hi s hs').2.trans (by linarith only [W.gamma_pos]))
        (hE_cont i hi) (hm_cont i hi) hE_prev_ge hm_prev_ge hamp_pos
        hc1 hc2 hc3 hc4 hc_Pin_E hc_res_E hc_init_E hc_coeff_E hc_add ht
      have hy_lo_i1 : ∀ s ∈ Icc 0 lv.T, 2 * by_ ≤ y (i + 1) s := fun s hs' => by
        have h1 := (hy_range (i + 1) hi1 s hs').1
        have h2 : 2 * by_ ≤ W.gamma := by
          dsimp only [by_]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
          nlinarith only [W.gamma_pos, hn1]
        linarith only [h1, h2]
      have hy_step_i : ∀ s ∈ Icc 0 lv.T, y i s ≤ y (i + 1) s - by_ := fun s _ => by
        dsimp only [y, by_]; push_cast
        have : ((i : ℝ) + 1) * W.gamma / (2 * (n : ℝ)) - W.gamma / (4 * (n : ℝ)) =
            (i : ℝ) * W.gamma / (2 * (n : ℝ)) + W.gamma / (4 * (n : ℝ)) := by ring
        linarith only [this, div_pos W.gamma_pos (show (0 : ℝ) < 4 * (n : ℝ) by positivity)]
      have hy_init_i : W.gamma < y (i + 1) 0 - by_ := by
        dsimp only [y, by_]
        rw [intervalIntegral.integral_same, add_zero]
        push_cast
        have h1 : ((i : ℝ) + 1) * W.gamma / (2 * (n : ℝ)) - W.gamma / (4 * (n : ℝ)) =
            (2 * (i : ℝ) + 1) * W.gamma / (4 * (n : ℝ)) := by ring
        have h2 : 0 < (2 * (i : ℝ) + 1) * W.gamma / (4 * (n : ℝ)) :=
          div_pos (mul_pos (by positivity) W.gamma_pos) (by positivity)
        linarith only [h1, h2]
      have hm_step := one_step_m_tilde hcε h hs hOM hF_hi ho hV0 hV1 hf_int hf_drift
        hfc_cont hfc_nn hη_L1 hC1_pos hCk1 hCCZ1 (by linarith only [hCL2_ge1]) (by linarith only [hCKdLp1])
        (by linarith only [hK1m1]) hdm_bd
        (fun hb' hξ' hpos' hδ' hB1' => (hgrad_rect lv hb' hξ' hpos' hδ' hB1').1)
        hvk hCZ hKdL2 hKdLp hM_eq hDs_eq hdd_eq hRb_eq hM_ge2 h2D_in hrin_le hOmegaDs_cell h2D_taylor h2D_osqr
        hRb_lt_2Rb h2D_bdy_zero hb_pos h2b_le hξ_c_le hξ_p_le hsep_d hsep_γ hby_pos
        hy_lo_i1 (fun s hs' => (hy_range (i + 1) hi1 s hs').2.trans (by linarith only [W.gamma_pos]))
        hy_step_i hy_init_i (hy_cont (i + 1)) (hy_deriv (i + 1))
        (hE_cont i hi) (hm_cont i hi) hE_prev_ge hm_prev_ge hamp_pos hn_pos
        hc1 hc2 hc3 hc4 hc_drift hc_Pin_m hc_KdLp_m hc_coeff_m1 hc_coeff_m2 hc_add ht
      -- Combine `E_step + (eps')^2 * m_step`:
      have hE_eq : E_tilde (i + 1) t = ∫ z in cell, rectCutoff lv D.F (ξ (i + 1) + b) b t z *
          (D.q t z - o.W t (lv.chartInv D.F t z)) ^ 2 := by simp [E_tilde]
      have hm_eq : m_tilde (i + 1) t = ∫ z in cell, rectCutoff lv D.F (ξ (i + 1) + b) b t z *
          vertCutoff lv D.F (y (i + 1)) by_ t z * (D.tail t z / (lv.amp D.F * eps)) := by simp [m_tilde]
      have hE_nn : ∀ s ∈ Icc 0 lv.T, 0 ≤ E_tilde i s := fun s hs' =>
        (setIntegral_nonneg (measurableSet_OmegaPhys lv D.F s (ξ i)) fun _ _ => sq_nonneg _).trans (hE_prev_ge s hs')
      have hm_nn : ∀ s ∈ Icc 0 lv.T, 0 ≤ m_tilde i s := fun s hs' =>
        (setIntegral_nonneg ((measurableSet_OmegaPhys lv D.F s (ξ i)).inter
          (measurableSet_le measurable_const
            (continuous_abs.measurable.comp (continuous_snd.measurable.comp (chartInvCLM lv D.F s).continuous.measurable))))
          fun z _ => div_nonneg (h.rangetail s hs' z).1 (mul_pos hamp_pos heps_pos).le).trans (hm_prev_ge s hs')
      have hpt_comb : ∀ s ∈ Icc 0 t,
          (E_tilde i s + eps ^ 2 * m_tilde i s) + eps' ^ 2 * (m_tilde i s + (n : ℝ) * √(E_tilde i s * m_tilde i s)) ≤
          3 * A i s := fun s hs' => by
        have hsT : s ∈ Icc 0 lv.T := ⟨hs'.1, hs'.2.trans ht.2⟩
        have hEn := hE_nn s hsT; have hmn := hm_nn s hsT
        have heps2 : eps ^ 2 ≤ eps' ^ 2 := sq_le_sq' (by linarith only [heps_pos, heps'_pos]) heps_le_eps'
        have hamgm : 2 * (eps' * √(E_tilde i s * m_tilde i s)) ≤ E_tilde i s + eps' ^ 2 * m_tilde i s := by
          have hsq : 0 ≤ (√(E_tilde i s) - eps' * √(m_tilde i s)) ^ 2 := sq_nonneg _
          have hexp : (√(E_tilde i s) - eps' * √(m_tilde i s)) ^ 2 =
              E_tilde i s - 2 * (eps' * (√(E_tilde i s) * √(m_tilde i s))) + eps' ^ 2 * m_tilde i s := by
            rw [sub_sq, Real.sq_sqrt hEn, mul_pow, Real.sq_sqrt hmn]; ring
          rw [← Real.sqrt_mul hEn] at hexp
          linarith only [hsq, hexp]
        have hmix : eps' ^ 2 * ((n : ℝ) * √(E_tilde i s * m_tilde i s)) ≤ A i s := by
          have heq' : eps' ^ 2 * ((n : ℝ) * √(E_tilde i s * m_tilde i s)) =
              ((n : ℝ) * eps') * (eps' * √(E_tilde i s * m_tilde i s)) := by ring
          rw [heq']
          have h2 : 0 ≤ eps' * √(E_tilde i s * m_tilde i s) := mul_nonneg heps'_pos.le (sqrt_nonneg _)
          have h1 : eps' * √(E_tilde i s * m_tilde i s) ≤ A i s := by dsimp only [A]; linarith only [hamgm, h2]
          nlinarith only [hn_eps'_le1, h1, h2]
        have h1 : E_tilde i s + eps ^ 2 * m_tilde i s ≤ A i s := by
          dsimp only [A]; nlinarith only [heps2, hmn]
        have h2 : eps' ^ 2 * m_tilde i s ≤ A i s := by
          dsimp only [A]; linarith only [hEn]
        linarith only [h1, h2, hmix]
      have hI1 : IntervalIntegrable (fun s => E_tilde i s + eps ^ 2 * m_tilde i s) volume 0 t :=
        (((hE_cont i hi).mono (Icc_subset_Icc_right ht.2)).add
          (continuousOn_const.mul ((hm_cont i hi).mono (Icc_subset_Icc_right ht.2)))).intervalIntegrable_of_Icc ht.1
      have hI2 : IntervalIntegrable (fun s => eps' ^ 2 * (m_tilde i s + (n : ℝ) * √(E_tilde i s * m_tilde i s))) volume 0 t :=
        (continuousOn_const.mul (((hm_cont i hi).mono (Icc_subset_Icc_right ht.2)).add
          (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
            (((hE_cont i hi).mono (Icc_subset_Icc_right ht.2)).mul ((hm_cont i hi).mono (Icc_subset_Icc_right ht.2))))))).intervalIntegrable_of_Icc ht.1
      have hI3 : IntervalIntegrable (fun s => 3 * A i s) volume 0 t :=
        (continuousOn_const.mul (((hE_cont i hi).mono (Icc_subset_Icc_right ht.2)).add
          (continuousOn_const.mul ((hm_cont i hi).mono (Icc_subset_Icc_right ht.2))))).intervalIntegrable_of_Icc ht.1
      have hmono := intervalIntegral.integral_mono_on ht.1 (hI1.add hI2) hI3 hpt_comb
      rw [intervalIntegral.integral_add hI1 hI2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hmono
      have h3Q : 3 * lv.Q ^ 200 ≤ lv.Q ^ 300 := by
        have h1 : 3 * lv.Q ^ 200 ≤ lv.Q ^ 201 := by
          have h201 : lv.Q ^ 201 = lv.Q * lv.Q ^ 200 := pow_succ' lv.Q 200
          rw [h201]
          have h3 : 3 ≤ lv.Q := by linarith only [hQ_big, (show 0 ≤ C_big ^ 5 by positivity)]
          exact mul_le_mul_of_nonneg_right h3 (pow_nonneg (zero_le_one.trans hQ1) 200)
        exact h1.trans (hpow_le 201 300 (by decide))
      have hIA_nn : 0 ≤ ∫ s in (0 : ℝ)..t, A i s :=
        intervalIntegral.integral_nonneg ht.1 fun s hs' =>
          add_nonneg (hE_nn s ⟨hs'.1, hs'.2.trans ht.2⟩) (mul_nonneg (sq_nonneg _) (hm_nn s ⟨hs'.1, hs'.2.trans ht.2⟩))
      have heps'2_le1 : eps' ^ 2 ≤ 1 := by nlinarith only [heps'_pos, heps'_le1]
      dsimp only [A]
      rw [hE_eq, hm_eq]
      have hcomb1 : E_tilde (i + 1) t + eps' ^ 2 * m_tilde (i + 1) t ≤
          lv.Q ^ 200 * ((∫ s in (0 : ℝ)..t, (E_tilde i s + eps ^ 2 * m_tilde i s)) +
            eps' ^ 2 * ∫ s in (0 : ℝ)..t, (m_tilde i s + (n : ℝ) * √(E_tilde i s * m_tilde i s))) +
          (1 + eps' ^ 2) * exp (-M / 2) := by
        rw [hE_eq, hm_eq]
        have hm_mul := mul_le_mul_of_nonneg_left hm_step (sq_nonneg eps')
        linarith only [hE_step, hm_mul]
      rw [hE_eq, hm_eq] at hcomb1
      have hQ200_nn : 0 ≤ lv.Q ^ 200 := pow_nonneg (zero_le_one.trans hQ1) 200
      have hcomb2 : lv.Q ^ 200 * ((∫ s in (0 : ℝ)..t, (E_tilde i s + eps ^ 2 * m_tilde i s)) +
          eps' ^ 2 * ∫ s in (0 : ℝ)..t, (m_tilde i s + (n : ℝ) * √(E_tilde i s * m_tilde i s))) ≤
          lv.Q ^ 300 * ∫ s in (0 : ℝ)..t, A i s := by
        calc _ ≤ lv.Q ^ 200 * (3 * ∫ s in (0 : ℝ)..t, A i s) := mul_le_mul_of_nonneg_left hmono hQ200_nn
          _ = (3 * lv.Q ^ 200) * ∫ s in (0 : ℝ)..t, A i s := by rw [mul_left_comm, mul_assoc]
          _ ≤ lv.Q ^ 300 * ∫ s in (0 : ℝ)..t, A i s := mul_le_mul_of_nonneg_right h3Q hIA_nn
      have hadd2 : (1 + eps' ^ 2) * exp (-M / 2) ≤ 2 * exp (-M / 2) := by nlinarith only [heps'2_le1, exp_pos (-M / 2)]
      linarith only [hcomb1, hcomb2, hadd2]
    · simp only [A', hi1, ↓reduceIte]
      have hIA'_nn : 0 ≤ ∫ s in (0 : ℝ)..t, A' i s := intervalIntegral.integral_nonneg ht.1 fun s hs' => by
        by_cases hi : i ≤ n
        · simp only [A', hi, ↓reduceIte, A]
          have hsT : s ∈ Icc 0 lv.T := ⟨hs'.1, hs'.2.trans ht.2⟩
          by_cases hi0 : i = 0
          · simp only [E_tilde, m_tilde, hi0, ↓reduceIte]; positivity
          · simp only [E_tilde, m_tilde, hi0, ↓reduceIte]
            exact add_nonneg
              (setIntegral_nonneg Repr.measurableSet_cell fun z _ =>
                mul_nonneg (rectCutoff_range lv D.F (ξ i + b) b s z).1 (sq_nonneg _))
              (mul_nonneg (sq_nonneg _) (setIntegral_nonneg Repr.measurableSet_cell fun z _ =>
                mul_nonneg (mul_nonneg (rectCutoff_range lv D.F (ξ i + b) b s z).1
                  (vertCutoff_range lv D.F (y i) by_ s z).1)
                  (div_nonneg (h.rangetail s hsT z).1 (mul_pos hamp_pos heps_pos).le)))
        · simp only [A', hi, ↓reduceIte]; exact le_rfl
      have h1 : 0 ≤ lv.Q ^ 300 * ∫ s in (0 : ℝ)..t, A' i s := mul_nonneg (pow_nonneg (zero_le_one.trans hQ1) 300) hIA'_nn
      linarith only [h1, exp_pos (-M / 2)]
  -- Apply `factorial_gronwall` at `i = n`!
  have hgron := factorial_gronwall hs.T_pos.le (by norm_num : (0 : ℝ) ≤ 80)
    (pow_nonneg (zero_le_one.trans hQ1) 300) (by positivity) hA'_cont hA'_0 hA'_step n
  -- Conclude `CompareBound lv D o`!
  intro t ht
  have hpos := lv_pos h.old ht
  have hδ := lv_delta_pos h.old hs.w_pos ht
  have hBps := zero_lt_one.trans_le (delta_bounds_of_scales h.old hs ht).2.2.2.1
  have hAn := hgron t ht
  simp only [A', le_rfl, ↓reduceIte, A] at hAn
  -- Bound `80 * (Q^300 * t)^n / n! + 2 * exp (-M / 2) * exp (Q^300 * t) ≤ exp (-M / 8)`:
  have hKt_le : lv.Q ^ 300 * t ≤ lv.Q ^ 301 := by
    calc lv.Q ^ 300 * t ≤ lv.Q ^ 300 * lv.Q :=
          mul_le_mul_of_nonneg_left (ht.2.trans hs.T_le_Q) (pow_nonneg (zero_le_one.trans hQ1) 300)
      _ = lv.Q ^ 301 := by rw [← pow_succ]
  have h3Q301 : 3 * lv.Q ^ 301 ≤ M / 10 := by
    have h1 : 30 * lv.Q ^ 301 ≤ lv.Q ^ 302 := by
      have h302 : lv.Q ^ 302 = lv.Q * lv.Q ^ 301 := pow_succ' lv.Q 301
      rw [h302]
      have h30 : 30 ≤ lv.Q := by linarith only [hQ_big, (show 0 ≤ C_big ^ 5 by positivity)]
      exact mul_le_mul_of_nonneg_right h30 (pow_nonneg (zero_le_one.trans hQ1) 301)
    have h2 : lv.Q ^ 302 ≤ M := (hpow_le 302 500 (by decide)).trans hQ500_le_M
    linarith only [h1, h2]
  have hfac_bd : (lv.Q ^ 300 * t) ^ n / (n.factorial : ℝ) ≤ exp (-M / 2) := by
    have hx_nn : 0 ≤ lv.Q ^ 300 * t := mul_nonneg (pow_nonneg (zero_le_one.trans hQ1) 300) ht.1
    have h1 : (lv.Q ^ 300 * t) ^ n / (n.factorial : ℝ) =
        exp (-(n : ℝ)) * ((exp 1 * (lv.Q ^ 300 * t)) ^ n / (n.factorial : ℝ)) := by
      have he : exp 1 ^ n = exp (n : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
      rw [mul_pow (exp 1), he, mul_div_assoc, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, one_mul]
    have h2 : (exp 1 * (lv.Q ^ 300 * t)) ^ n / (n.factorial : ℝ) ≤ exp (exp 1 * (lv.Q ^ 300 * t)) :=
      Real.pow_div_factorial_le_exp _ (mul_nonneg (exp_pos 1).le hx_nn) n
    have h3 : exp 1 * (lv.Q ^ 300 * t) ≤ 3 * lv.Q ^ 301 := by
      have he3 : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
      exact mul_le_mul he3 hKt_le hx_nn (by norm_num)
    calc (lv.Q ^ 300 * t) ^ n / (n.factorial : ℝ)
        ≤ exp (-(n : ℝ)) * exp (exp 1 * (lv.Q ^ 300 * t)) := by rw [h1]; exact mul_le_mul_of_nonneg_left h2 (exp_pos _).le
      _ = exp (exp 1 * (lv.Q ^ 300 * t) - (n : ℝ)) := by rw [← Real.exp_add, neg_add_eq_sub]
      _ ≤ exp (-M / 2) := exp_le_exp.mpr (by linarith only [h3, h3Q301, hn_ge_M])
  have hsum_bd : ∑ k ∈ Finset.range n, (lv.Q ^ 300 * t) ^ k / (k.factorial : ℝ) ≤ exp (lv.Q ^ 301) :=
    (Real.sum_le_exp_of_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hQ1) 300) ht.1) n).trans (exp_le_exp.mpr hKt_le)
  have hAn_le : A n t ≤ exp (-M / 8) := by
    have h1 : 80 * ((lv.Q ^ 300 * t) ^ n / (n.factorial : ℝ)) ≤ 80 * exp (-M / 2) :=
      mul_le_mul_of_nonneg_left hfac_bd (by norm_num)
    have h2 : 2 * exp (-M / 2) * ∑ k ∈ Finset.range n, (lv.Q ^ 300 * t) ^ k / (k.factorial : ℝ) ≤
        2 * exp (-M / 3) := by
      calc _ ≤ 2 * exp (-M / 2) * exp (lv.Q ^ 301) := mul_le_mul_of_nonneg_left hsum_bd (by positivity)
        _ = 2 * exp (-M / 2 + lv.Q ^ 301) := by rw [mul_assoc, ← Real.exp_add]
        _ ≤ 2 * exp (-M / 3) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [h3Q301, hM_pos])) (by norm_num)
    have h3 : 80 * exp (-M / 2) + 2 * exp (-M / 3) ≤ exp (-M / 8) := by
      have ha : 82 * exp (-M / 3) ≤ exp (-M / 8) := by
        have h82 : 82 ≤ exp (5 * M / 24) := by
          have := Real.add_one_le_exp (5 * M / 24)
          have hM1000 : 1000 ≤ M := by
            have hQ1000 : 1000 ≤ lv.Q := by
              have hC5 : 1 ≤ C_big ^ 5 := one_le_pow₀ (by linarith only [hCbig10])
              linarith only [hQ_big, hC5]
            exact (hQ1000.trans (hQ_le_pow 500 (by decide))).trans hQ500_le_M
          linarith only [this, hM1000]
        have := mul_le_mul_of_nonneg_right h82 (exp_pos (-M / 3)).le
        rw [← Real.exp_add] at this
        convert this using 2; ring
      have hb' : exp (-M / 2) ≤ exp (-M / 3) := exp_le_exp.mpr (by linarith only [hM_pos])
      linarith only [ha, hb']
    dsimp only [A] at hAn ⊢
    rw [mul_div_assoc] at hAn
    linarith only [hAn, h1, h2, h3]
  -- Finally relate `lv.delta D.F t ^ 2 * ∫ p in Ω_D, (q - W)^2` to `E_tilde n t ≤ A n t ≤ exp (-M / 8)`!
  have hmn_nn : 0 ≤ m_tilde n t := by
    have hn0 : n ≠ 0 := by omega
    simp only [m_tilde, hn0, ↓reduceIte]
    exact setIntegral_nonneg Repr.measurableSet_cell fun z _ =>
      mul_nonneg (mul_nonneg (rectCutoff_range lv D.F (ξ n + b) b t z).1
        (vertCutoff_range lv D.F (y n) by_ t z).1)
        (div_nonneg (h.rangetail t ht z).1 (mul_pos hamp_pos heps_pos).le)
  have hEn_le : E_tilde n t ≤ exp (-M / 8) := by
    have : 0 ≤ eps' ^ 2 * m_tilde n t := mul_nonneg (sq_nonneg _) hmn_nn
    dsimp only [A] at hAn_le; linarith only [hAn_le, this]
  have hξn_eq : ξ n = lv.D := by dsimp only [ξ]; field_simp [hn_pos.ne']; ring
  have hOmD_cell : lv.OmegaPhys D.F t lv.D ⊆ cell := fun z hz =>
    hOmegaDs_cell t ht (by
      have hD_Ds : lv.D ≤ Ds := by nlinarith only [hs.D_ge_two, hDs_ge_D2]
      exact ⟨hz.1.trans_le (mul_le_mul_of_nonneg_right hD_Ds hBps.le), hz.2.trans_le hD_Ds⟩)
  have hEn_ge : ∫ z in lv.OmegaPhys D.F t lv.D, (D.q t z - o.W t (lv.chartInv D.F t z)) ^ 2 ≤ E_tilde n t := by
    have hn0 : n ≠ 0 := by omega
    simp only [E_tilde, hn0, ↓reduceIte, hξn_eq]
    have h1 : ∫ z in lv.OmegaPhys D.F t lv.D, (D.q t z - o.W t (lv.chartInv D.F t z)) ^ 2 =
        ∫ z in lv.OmegaPhys D.F t lv.D,
          rectCutoff lv D.F (lv.D + b) b t z * (D.q t z - o.W t (lv.chartInv D.F t z)) ^ 2 :=
      setIntegral_congr_fun (measurableSet_OmegaPhys lv D.F t lv.D) fun z hz => by
        rw [rectCutoff_eq_one lv hb_pos hBps (by rw [add_sub_cancel_right]; exact hz), one_mul]
    rw [h1]
    have hsq_int : IntegrableOn (fun z => (D.q t z - o.W t (lv.chartInv D.F t z)) ^ 2) cell := by
      refine (integrableOn_const (C := (1 : ℝ)) (hC := eNorm_ne_top) (hs := Repr.isCompact_cell.measure_lt_top.ne)).mono'
        (((h.tq.contDiff_slice ht).continuous.measurable.sub
          ((ho.meas t ht).comp (chartInvCLM lv D.F t).continuous.measurable)).pow_const 2).aestronglyMeasurable ?_
      filter_upwards with z
      have a := h.rangeq t ht z; have b' := ho.range_all t ht (lv.chartInv D.F t z)
      have hd : |D.q t z - o.W t (lv.chartInv D.F t z)| ≤ 1 :=
        abs_le.mpr ⟨by linarith only [a.1, b'.2], by linarith only [a.2, b'.1]⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      nlinarith only [hd, abs_nonneg (D.q t z - o.W t (lv.chartInv D.F t z))]
    have hI_prod : IntegrableOn (fun z => rectCutoff lv D.F (lv.D + b) b t z *
        (D.q t z - o.W t (lv.chartInv D.F t z)) ^ 2) cell := by
      refine hsq_int.mono' ?_ ?_
      · exact ((rectCutoff_contDiff_space (ξ := lv.D + b) lv hb_pos (by linarith only [hb_pos, hD_pos]) hBps.le).continuous.aestronglyMeasurable).mul
          hsq_int.aestronglyMeasurable
      · filter_upwards with z
        have hrc := rectCutoff_range lv D.F (lv.D + b) b t z
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrc.1 (sq_nonneg _))]
        nlinarith only [hrc.1, hrc.2, sq_nonneg (D.q t z - o.W t (lv.chartInv D.F t z))]
    exact setIntegral_mono_set hI_prod
      (ae_of_all _ fun z => mul_nonneg (rectCutoff_range lv D.F (lv.D + b) b t z).1 (sq_nonneg _))
      (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hOmD_cell]; simp))
  have hcov := integral_OmegaPhys_eq lv hpos hδ lv.D (fun z => (D.q t z - o.W t (lv.chartInv D.F t z)) ^ 2)
  have hcongr : ∫ p in lv.OmegaXY D.F lv.D t, (D.q t (lv.chart D.F t p) - o.W t (lv.chartInv D.F t (lv.chart D.F t p))) ^ 2 =
      ∫ p in lv.OmegaXY D.F lv.D t, (D.q t (lv.chart D.F t p) - o.W t p) ^ 2 :=
    setIntegral_congr_fun (measurableSet_OmegaXY lv D.F lv.D t) fun p _ => by
      rw [chartInv_chart lv hpos hδ.ne']
  rw [← hcongr, ← hcov, ← hM_eq]
  exact hEn_ge.trans hEn_le


end Local

end SQG
