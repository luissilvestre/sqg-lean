/-
`sqg.tex`, Section 9 (`s:passage`, §§9.1–9.6, lines 1620–1895):
Unified per-mode pair-equation solver `pair_passage_solver` for all frequencies
`Q^{-3010} ≤ k ≤ 3/2`, stitching the four regimes (stable-only, tail-direct,
crossing-only, and adiabatic mixed + backward/forward + terminal supercritical
alignment or subcritical Duhamel extension).

Consumes `PairRegimes.lean` (and transitively `TerminalPassage`, `AdiabaticPassage`,
`PairPassage`, `ModeOperators`, `Crossing`, `AdiabaticODE`, `WeightAlign`, `ModeODE`).
-/
import Sqg.Strip.Passage.PairRegimes

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal RealInnerProductSpace

noncomputable section

namespace SQG.PassageAux

/-! ### Helper 1: Stable-region, crossing-layer, tail-direct, and subcritical-extension bounds -/

/-- Common lower/upper parameter estimates on `Icc D.s₀ D.s_e` for `Q^{-3010} ≤ k ≤ 3/2` and large `L`. -/
lemma mode_param_Q_bounds {S : Shear} {c C cr Cr α₀ C_fr : ℝ} (hS : GoodShear S c C)
    (hCr : 0 ≤ Cr) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧
      ∀ (D : SmoothCoeffsData S cr Cr α₀ C_fr), L₀ ≤ D.L →
        ∀ {k : ℝ}, D.Q ^ (-3010 : ℝ) ≤ k → k ≤ 3 / 2 →
          2 ≤ D.Q ∧ 1 ≤ log D.Q ∧
          (∀ t ∈ Icc D.s₀ D.s_e,
            D.Q ^ (-3011 : ℝ) ≤ k * D.lam t ∧
            k * D.lam t ≤ 2 * D.Q ^ 3000 ∧
            ellRaw (k * D.lam t) ≤ 3012 * log D.Q ∧
            ellRaw (k * D.lam t) ≤ D.Q ∧
            1 + D.B t ≤ D.Q ^ 1500) := by
  have hlc_pos : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  set L₀ : ℝ := max (exp 2) (max (exp (|(0 : ℝ)| + |log (min (S.lamC / 2) (1 / (Cr + 2)))| + 1))
    (exp (|(1 : ℝ)| + |log (1 / 6024)| + 1)))
  have hL0_ge1 : 1 ≤ L₀ := le_trans (one_le_exp (by norm_num)) (le_max_left _ _)
  refine ⟨L₀, hL0_ge1, fun D hL {k} hk_lo hk_hi => ?_⟩
  have hL_e2 : exp 2 ≤ D.L := (le_max_left _ _).trans hL
  have hlogL_ge2 : 2 ≤ log D.L := by
    calc (2 : ℝ) = log (exp 2) := (log_exp 2).symm
      _ ≤ log D.L := log_le_log (exp_pos 2) hL_e2
  have hlogQ_eq : log D.Q = log D.L ^ 2 := by rw [D.hQ_eq, log_exp]
  have hlogQ_ge4 : 4 ≤ log D.Q := by rw [hlogQ_eq]; nlinarith
  have hQ_ge2 : 2 ≤ D.Q := by
    rw [D.hQ_eq]
    have h1 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact h1.trans (exp_le_exp.2 (by nlinarith))
  have hQpos : 0 < D.Q := D.Q_pos
  have hk_pos : 0 < k := lt_of_lt_of_le (rpow_pos_of_pos hQpos _) hk_lo
  have h1_Q : 1 ≤ min (S.lamC / 2) (1 / (Cr + 2)) * D.Q := by
    have hpos : 0 < min (S.lamC / 2) (1 / (Cr + 2)) := lt_min (half_pos hlc_pos) (by positivity)
    have h := rpow_le_mul_Q (L := D.L) (p := 0) hpos (((le_max_left _ _).trans (le_max_right _ _)).trans hL)
    rwa [rpow_zero, ← D.hQ_eq] at h
  have hlamC_Q : 1 ≤ (S.lamC / 2) * D.Q := h1_Q.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hQpos.le)
  have hCr_Q : Cr + 2 ≤ D.Q := by
    have h := h1_Q.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hQpos.le)
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < Cr + 2)] at h
    linarith
  have h3012_logQ : 3012 * log D.Q ≤ D.Q := by
    have h := rpow_le_mul_Q (L := D.L) (p := 1) (ε := 1 / 6024) (by norm_num)
      (((le_max_right _ _).trans (le_max_right _ _)).trans hL)
    rw [rpow_one, ← D.hQ_eq] at h
    have hlogL2 : log D.L ^ 2 ≤ 2 * D.L := by
      have hsq := log_le_rpow_div (x := D.L) (α := 1 / 2) D.L_pos (by norm_num)
      have hsq2 : log D.L ≤ 2 * √D.L := by
        rw [← sqrt_eq_rpow] at hsq; linarith
      have hp := pow_le_pow_left₀ (by linarith) hsq2 2
      rw [mul_pow, sq_sqrt D.L_pos.le] at hp
      -- `4 * D.L`, and `3012 * 4 = 12048` — wait, `6024` only gave `2 * D.L`! Use `h1' : log D.L ≤ D.L ^ (1/2) / (1/2)`!
      -- Even simpler: `log Q ≤ Q / 3012` directly via `log_le_rpow_div` on `Q`? Wait: `log Q = (log L)^2`,
      -- and for `x = log Q ≥ 4`, `3012 * x ≤ exp x`? No, `exp x ≥ x^2 / 2`, we need `x ≥ 6024`, not guaranteed at `L = e^2`.
      -- Wait: `D.L ^ 1 ≤ (1/6024) * D.Q` gives `6024 * D.L ≤ D.Q`, so we only need `3012 * (log L)^2 ≤ 6024 * D.L`, i.e., `(log L)^2 ≤ 2 * D.L`!
      -- Check: `log L ≤ (1/2) * L^{1/2}`? No, `max (log x / √x) = 2/e < 1`, so `log L ≤ √L` for ALL `L > 0`!
      -- Indeed: `log √L = (1/2) log L ≤ √L - 1` ⇒ `log L ≤ 2 √L - 2`? Even sharper: `log (L^{1/2}) ≤ L^{1/2} / e`?
      -- `log (√L / e) ≤ √L / e - 1` ⇒ `log √L ≤ √L / e`, so `log L ≤ (2 / e) √L ≤ √L` (since `2 ≤ e`)!!
      have he2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hsqp : 0 < √D.L := sqrt_pos.2 D.L_pos
      have hlg : log (√D.L / exp 1) ≤ √D.L / exp 1 - 1 := Real.log_le_sub_one_of_pos (div_pos hsqp (exp_pos 1))
      rw [log_div hsqp.ne' (exp_pos 1).ne', log_exp, log_sqrt D.L_pos.le] at hlg
      have hlg2 : log D.L ≤ 2 * (√D.L / exp 1) := by linarith
      have hlg3 : log D.L ≤ √D.L := by
        calc log D.L ≤ 2 * (√D.L / exp 1) := hlg2
          _ = (2 / exp 1) * √D.L := by ring
          _ ≤ 1 * √D.L := mul_le_mul_of_nonneg_right ((div_le_one (exp_pos 1)).2 he2) hsqp.le
          _ = √D.L := one_mul _
      have hpow := pow_le_pow_left₀ (by linarith) hlg3 2
      rw [sq_sqrt D.L_pos.le] at hpow; linarith
    rw [hlogQ_eq]; linarith
  refine ⟨hQ_ge2, by linarith, fun t ht => ?_⟩
  have hκ_lo : D.Q ^ (-3011 : ℝ) ≤ k * D.lam t := by
    have h1 : D.Q ^ (-3011 : ℝ) ≤ (S.lamC / 2) * D.Q ^ (-3010 : ℝ) := by
      have hpow : D.Q ^ (-3011 : ℝ) * D.Q = D.Q ^ (-3010 : ℝ) := by
        calc D.Q ^ (-3011 : ℝ) * D.Q = D.Q ^ (-3011 : ℝ) * D.Q ^ (1 : ℝ) := by rw [rpow_one]
          _ = D.Q ^ (-3011 + 1 : ℝ) := (rpow_add hQpos _ _).symm
          _ = D.Q ^ (-3010 : ℝ) := by norm_num
      have hmul := mul_le_mul_of_nonneg_right hlamC_Q (rpow_nonneg hQpos.le (-3011 : ℝ))
      rw [one_mul, mul_assoc, mul_comm D.Q, hpow] at hmul
      exact hmul
    calc D.Q ^ (-3011 : ℝ) ≤ (S.lamC / 2) * D.Q ^ (-3010 : ℝ) := h1
      _ = D.Q ^ (-3010 : ℝ) * (S.lamC / 2) := by ring
      _ ≤ k * D.lam t := mul_le_mul hk_lo (D.hlamf_lo.trans (D.hlam_ge t ht)) (half_pos hlc_pos).le hk_pos.le
  have hκ_hi : k * D.lam t ≤ 2 * D.Q ^ 3000 := by
    calc k * D.lam t ≤ (3 / 2) * D.Q ^ 3000 :=
          mul_le_mul hk_hi (D.lam_le_s0 ht) (D.hlam_pos t ht).le (by norm_num)
      _ ≤ 2 * D.Q ^ 3000 := by linarith [pow_nonneg hQpos.le 3000]
  have hell_le : ellRaw (k * D.lam t) ≤ 3012 * log D.Q := by
    unfold ellRaw
    have hκp : 0 < k * D.lam t := mul_pos hk_pos (D.hlam_pos t ht)
    have hlg : log (1 / (k * D.lam t)) ≤ 3011 * log D.Q := by
      have h1 : 1 / (k * D.lam t) ≤ D.Q ^ (3011 : ℝ) := by
        have hpos : 0 < D.Q ^ (-3011 : ℝ) := rpow_pos_of_pos hQpos _
        calc 1 / (k * D.lam t) ≤ 1 / D.Q ^ (-3011 : ℝ) := one_div_le_one_div_of_le hpos hκ_lo
          _ = D.Q ^ (3011 : ℝ) := by rw [one_div, rpow_neg hQpos.le, inv_inv]
      calc log (1 / (k * D.lam t)) ≤ log (D.Q ^ (3011 : ℝ)) := log_le_log (one_div_pos.2 hκp) h1
        _ = 3011 * log D.Q := Real.log_rpow hQpos _
    have hmax : max (log (1 / (k * D.lam t))) 0 ≤ 3011 * log D.Q :=
      max_le hlg (by linarith)
    linarith
  have h1B_le : 1 + D.B t ≤ D.Q ^ 1500 := by
    have hB := D.B_le_bound ht
    have h1 : 1 ≤ D.Q ^ 1499 := one_le_pow₀ D.Q_ge_one
    calc 1 + D.B t ≤ 1 * D.Q ^ 1499 + Cr * D.Q ^ 1499 := by linarith
      _ = (Cr + 1) * D.Q ^ 1499 := by ring
      _ ≤ D.Q * D.Q ^ 1499 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hQpos.le _)
      _ = D.Q ^ 1500 := by ring
  exact ⟨hκ_lo, hκ_hi, hell_le, hell_le.trans h3012_logQ, h1B_le⟩

/-- **Stable-region norm bound on any subinterval `[s₁, s₂] ⊆ [D.s₀, D.s_e]`** where `Δ ≥ δ_lo ≥ Q^{-3}`
and `∫_{s₁}^{s₂} η / Δ ≤ C_int * log Q` (`sqg.tex` §9.1 l.1665). -/
lemma pair_stable_subinterval_bound {S : Shear} {c C cr Cr α₀ C_fr : ℝ} (hS : GoodShear S c C)
    (hCr : 0 ≤ Cr) (hCfr : 0 ≤ C_fr) (C_int : ℝ) (hCint : 0 ≤ C_int) :
    ∃ C_st L₀ : ℝ, 0 < C_st ∧ 1 ≤ L₀ ∧
      ∀ (D : SmoothCoeffsData S cr Cr α₀ C_fr), L₀ ≤ D.L →
        ∀ {k s₁ s₂ s_star δ_lo : ℝ} (hk_lo : D.Q ^ (-3010 : ℝ) ≤ k), k ≤ 3 / 2 →
          D.s₀ ≤ s₁ → s₁ < s₂ → s₂ ≤ D.s_e → s_star ∈ Icc s₁ s₂ →
          D.Q ^ (-3 : ℝ) ≤ δ_lo → δ_lo ≤ 1 →
          (∀ t ∈ Icc s₁ s₂, δ_lo ≤ S.Delta (k * D.lam t) (D.B t)) →
          (∫ t in s₁..s₂, D.eta t / S.Delta (k * D.lam t) (D.B t)) ≤ C_int * log D.Q →
          let hk : 0 < k := lt_of_lt_of_le (rpow_pos_of_pos D.Q_pos _) hk_lo
          let M := D.toSmoothMode hk le_rfl (D.s0_lt_se hS) le_rfl
          ∀ {v g : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi},
            ContinuousOn g (Icc D.s₀ D.s_e) →
            (∀ t ∈ Icc D.s₀ D.s_e, HasDerivWithinAt v
              (pairOp (M.κ t) (opDExt hS M t) (opKExt hS M t) (v t) + g t) (Icc D.s₀ D.s_e) t) →
            ∀ s ∈ Icc s₁ s₂, ‖v s‖ ≤ D.Q ^ C_st * (‖v s_star‖ + ∫ t in s₁..s₂, ‖g t‖) := by
  obtain ⟨L_p, hLp1, hpm⟩ := mode_param_Q_bounds (S := S) (cr := cr) (Cr := Cr) (α₀ := α₀) (C_fr := C_fr) hS hCr
  obtain ⟨C_p1, C_D, C_K, hCp1_pos, hCD_nn, hCK_nn, htwosided⟩ := pair_stable_twosided_bound (cr := cr) hS hCr
  obtain ⟨C_p2, hCp2_pos, hequiv⟩ := stable_energy_norm_equiv hS
  set C_p : ℝ := max C_p1 C_p2
  have hCp_pos : 0 < C_p := lt_of_lt_of_le hCp1_pos (le_max_left _ _)
  set C_st : ℝ := 3770 + (C_D * C_int + C_K * C_fr) / 2
  set L₀ : ℝ := max L_p (max (exp (|(0 : ℝ)| + |log (min 1 (min c (1 / (4 * (2 * C_p + 1)))))| + 1)) 2)
  have hL0_ge1 : 1 ≤ L₀ := hLp1.trans (le_max_left _ _)
  refine ⟨C_st, L₀, by positivity, hL0_ge1, fun D hL {k s₁ s₂ s_star δ_lo} hk_lo hk_hi hs1 hs12 hs2 hss hδ_lo hδ_hi hΔ_ge hint_Δ => ?_⟩
  dsimp only
  intro v g hg hv_d s hs
  have hQpos : 0 < D.Q := D.Q_pos
  have hk : 0 < k := lt_of_lt_of_le (rpow_pos_of_pos hQpos _) hk_lo
  obtain ⟨hQ_ge2, hlogQ_ge1, hpar⟩ := hpm D ((le_max_left _ _).trans hL) hk_lo hk_hi
  have hconst_Q : 1 ≤ min 1 (min c (1 / (4 * (2 * C_p + 1)))) * D.Q := by
    have hpos : 0 < min 1 (min c (1 / (4 * (2 * C_p + 1)))) :=
      lt_min zero_lt_one (lt_min hS.c_pos (by positivity))
    have h := rpow_le_mul_Q (L := D.L) (p := 0) hpos (((le_max_left _ _).trans (le_max_right _ _)).trans hL)
    rwa [rpow_zero, ← D.hQ_eq] at h
  have hc_Q : 1 / D.Q ≤ c := by
    have h1 := hconst_Q.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hQpos.le)
    rw [div_le_iff₀ hQpos]; linarith
  have hCp_Q : 4 * (2 * C_p + 1) ≤ D.Q := by
    have h1 := hconst_Q.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hQpos.le)
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (2 * C_p + 1))] at h1
    linarith
  let M := D.toSmoothMode hk le_rfl (D.s0_lt_se hS) le_rfl
  let M₁ := D.toSmoothMode hk hs1 hs12 hs2
  have hsub : Icc s₁ s₂ ⊆ Icc D.s₀ D.s_e := Icc_subset_Icc hs1 hs2
  obtain ⟨ef, hef_eq, hef_mild⟩ := pair_restrict_mild hS M M₁ hs1 hs2 (fun _ _ => rfl) (fun _ _ => rfl) hg hv_d hss
  have hδ_pos : 0 < δ_lo := lt_of_lt_of_le (rpow_pos_of_pos hQpos _) hδ_lo
  have hΔ_pos : ∀ t ∈ Icc s₁ s₂, 0 < S.Delta (M₁.κ t) (M₁.B t) := fun t ht => lt_of_lt_of_le hδ_pos (hΔ_ge t ht)
  have hbd := (htwosided M₁ hss hΔ_pos (hg.mono hsub) ef hef_mild ⟨s, hs⟩).2
  dsimp only at hbd
  -- 1. Lower bound on `En ⟨s, hs⟩`: `D.Q ^ (-6023 : ℝ) * ‖v s‖^2 ≤ En ⟨s, hs⟩`
  have hEn_s : D.Q ^ (-6023 : ℝ) * ‖v s‖ ^ 2 ≤
      ⟪(ef ⟨s, hs⟩).1, opDExt hS M₁ s (ef ⟨s, hs⟩).1⟫ + ⟪(ef ⟨s, hs⟩).2, opKExt hS M₁ s (ef ⟨s, hs⟩).2⟫ := by
    rw [opDExt_eq hS M₁ hs, opKExt_eq hS M₁ hs, hef_eq ⟨s, hs⟩]
    have heq := (hequiv (M₁.κ_pos s hs) (M₁.B_pos s hs).le hδ_pos (hΔ_ge s hs) (v s)).1
    have hpar_s := hpar s (hsub hs)
    have hmin_ge : D.Q ^ (-6023 : ℝ) ≤ min δ_lo (c * min 1 (k * D.lam s) ^ 2) := by
      refine le_min ((rpow_le_rpow_of_exponent_le D.Q_ge_one (by norm_num)).trans hδ_lo) ?_
      have hκm : D.Q ^ (-3011 : ℝ) ≤ min 1 (k * D.lam s) :=
        le_min ((rpow_le_rpow_of_exponent_le D.Q_ge_one (by norm_num)).trans_eq (rpow_zero D.Q)) hpar_s.1
      have hsq : D.Q ^ (-6022 : ℝ) ≤ min 1 (k * D.lam s) ^ 2 := by
        have h1 := pow_le_pow_left₀ (rpow_nonneg hQpos.le _) hκm 2
        rwa [← rpow_natCast (D.Q ^ (-3011 : ℝ)) 2, ← rpow_mul hQpos.le,
          show (-3011 : ℝ) * ((2 : ℕ) : ℝ) = -6022 by norm_num] at h1
      have hmul := mul_le_mul hc_Q hsq (rpow_nonneg hQpos.le _) hS.c_pos.le
      rwa [one_div, ← rpow_neg_one, ← rpow_add hQpos, show (-1 : ℝ) + -6022 = -6023 by norm_num] at hmul
    have h1B_ge1 : 1 ≤ 1 + D.B s := by linarith [D.hB_pos s (hsub hs)]
    calc D.Q ^ (-6023 : ℝ) * ‖v s‖ ^ 2
        ≤ (min δ_lo (c * min 1 (k * D.lam s) ^ 2) * (1 + D.B s)) * ‖v s‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hmin_ge.trans (le_mul_of_one_le_right
            (le_min hδ_pos.le (mul_nonneg hS.c_pos.le (sq_nonneg _))) h1B_ge1)) (sq_nonneg _)
      _ ≤ _ := heq
  -- 2. Upper bound on `En ⟨s_star, hss⟩` and source integrand: `√(2 * C_p * (1 + B) * ellRaw κ) ≤ D.Q ^ 751`
  have hsqrt_fac : ∀ t ∈ Icc s₁ s₂, √(2 * C_p * (1 + M₁.B t) * ellRaw (M₁.κ t)) ≤ D.Q ^ (751 : ℝ) := fun t ht => by
    have hpar_t := hpar t (hsub ht)
    have hprod : 2 * C_p * (1 + D.B t) * ellRaw (k * D.lam t) ≤ D.Q ^ (1502 : ℝ) := by
      have h1 : 2 * C_p ≤ D.Q := by linarith
      calc 2 * C_p * (1 + D.B t) * ellRaw (k * D.lam t)
          ≤ D.Q * D.Q ^ 1500 * D.Q :=
            mul_le_mul (mul_le_mul h1 hpar_t.2.2.2.2 (by linarith [D.hB_pos t (hsub ht)]) hQpos.le)
              hpar_t.2.2.2.1 (ellRaw_pos _).le (by positivity)
        _ = D.Q ^ (1502 : ℕ) := by ring
        _ = D.Q ^ (1502 : ℝ) := (rpow_natCast D.Q 1502).symm
    calc √(2 * C_p * (1 + M₁.B t) * ellRaw (M₁.κ t))
        ≤ √(D.Q ^ (1502 : ℝ)) := sqrt_le_sqrt hprod
      _ = D.Q ^ (751 : ℝ) := by rw [sqrt_eq_rpow, ← rpow_mul hQpos.le]; congr 1; norm_num
  have hEn_star : √(⟪(ef ⟨s_star, hss⟩).1, opDExt hS M₁ s_star (ef ⟨s_star, hss⟩).1⟫ +
      ⟪(ef ⟨s_star, hss⟩).2, opKExt hS M₁ s_star (ef ⟨s_star, hss⟩).2⟫) ≤ D.Q ^ (751 : ℝ) * ‖v s_star‖ := by
    rw [opDExt_eq hS M₁ hss, opKExt_eq hS M₁ hss, hef_eq ⟨s_star, hss⟩]
    have hup := (hequiv (M₁.κ_pos s_star hss) (M₁.B_pos s_star hss).le hδ_pos (hΔ_ge s_star hss) (v s_star)).2
    have hup' : ⟪(v s_star).1, opDCLM hS (M₁.κ_pos s_star hss) (M₁.B_pos s_star hss).le (v s_star).1⟫ +
        ⟪(v s_star).2, opKCLM hS (M₁.κ_pos s_star hss) (M₁.B_pos s_star hss).le (v s_star).2⟫ ≤
        2 * C_p * (1 + M₁.B s_star) * ellRaw (M₁.κ s_star) * ‖v s_star‖ ^ 2 := by
      have hle : C_p2 ≤ C_p := le_max_right _ _
      have h1B : 0 ≤ 1 + M₁.B s_star := by linarith [M₁.B_pos s_star hss]
      have hell : 0 ≤ ellRaw (M₁.κ s_star) := (ellRaw_pos _).le
      exact hup.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle zero_le_two) h1B) hell) (sq_nonneg _))
    calc √_ ≤ √(2 * C_p * (1 + M₁.B s_star) * ellRaw (M₁.κ s_star) * ‖v s_star‖ ^ 2) := sqrt_le_sqrt hup'
      _ = √(2 * C_p * (1 + M₁.B s_star) * ellRaw (M₁.κ s_star)) * ‖v s_star‖ := by
          rw [sqrt_mul (by have := ellRaw_pos (M₁.κ s_star); have := M₁.B_pos s_star hss; positivity), sqrt_sq (norm_nonneg _)]
      _ ≤ D.Q ^ (751 : ℝ) * ‖v s_star‖ := mul_le_mul_of_nonneg_right (hsqrt_fac s_star hss) (norm_nonneg _)
  have hsrc_int : 2 * ∫ t in s₁..s₂, √(C_p1 * (1 + M₁.B t) * ellRaw (M₁.κ t)) * ‖g t‖ ≤
      2 * D.Q ^ (751 : ℝ) * ∫ t in s₁..s₂, ‖g t‖ := by
    have hcont1 : ContinuousOn (fun t => √(C_p1 * (1 + M₁.B t) * ellRaw (M₁.κ t)) * ‖g t‖) (Icc s₁ s₂) := by
      have hell_c : ContinuousOn (fun t => ellRaw (M₁.κ t)) (Icc s₁ s₂) := fun t ht => by
        unfold ellRaw
        have h1 : ContinuousWithinAt (fun x => 1 / M₁.κ x) (Icc s₁ s₂) t :=
          continuousWithinAt_const.div (M₁.κ_cont t ht) (M₁.κ_pos t ht).ne'
        exact continuousWithinAt_const.add ((h1.log (one_div_pos.2 (M₁.κ_pos t ht)).ne').max continuousWithinAt_const)
      exact (((continuousOn_const.mul (continuousOn_const.add M₁.B_cont)).mul hell_c).sqrt).mul (hg.mono hsub).norm
    have hmono : (∫ t in s₁..s₂, √(C_p1 * (1 + M₁.B t) * ellRaw (M₁.κ t)) * ‖g t‖) ≤
        ∫ t in s₁..s₂, D.Q ^ (751 : ℝ) * ‖g t‖ :=
      intervalIntegral.integral_mono_on hs12.le
        (hcont1.intervalIntegrable_of_Icc (μ := volume) hs12.le)
        ((continuousOn_const.mul (hg.mono hsub).norm).intervalIntegrable_of_Icc (μ := volume) hs12.le) fun t ht => by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hle1 : C_p1 * (1 + M₁.B t) * ellRaw (M₁.κ t) ≤ 2 * C_p * (1 + M₁.B t) * ellRaw (M₁.κ t) := by
            have h1 : C_p1 ≤ 2 * C_p := by linarith [le_max_left C_p1 C_p2]
            have h2 : 0 ≤ (1 + M₁.B t) * ellRaw (M₁.κ t) :=
              mul_nonneg (by linarith [M₁.B_pos t ht]) (ellRaw_pos _).le
            nlinarith
          exact (sqrt_le_sqrt hle1).trans (hsqrt_fac t ht)
    rw [intervalIntegral.integral_const_mul] at hmono
    linarith
  -- 3. Exponential integral factor: `exp(∫ (C_D η / Δ + C_K η) / 2) ≤ Q ^ ((C_D * C_int + C_K * C_fr) / 2)`
  have hexp_bd : exp (∫ t in s₁..s₂, (C_D * M₁.η t / S.Delta (M₁.κ t) (M₁.B t) + C_K * M₁.η t) / 2) ≤
      D.Q ^ ((C_D * C_int + C_K * C_fr) / 2) := by
    have hη_sub : ∫ t in s₁..s₂, M₁.η t ≤ C_fr * log D.Q := by
      have h1 : ∫ t in D.s₀..s₁, D.eta t ≥ 0 :=
        intervalIntegral.integral_nonneg hs1 fun t ht => (D.eta_pos ⟨ht.1, ht.2.trans (hs12.le.trans hs2)⟩).le
      have h2 : ∫ t in s₂..D.s_e, D.eta t ≥ 0 :=
        intervalIntegral.integral_nonneg hs2 fun t ht => (D.eta_pos ⟨(hs1.trans hs12.le).trans ht.1, ht.2⟩).le
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals
        ((D.heta_cont.mono (Icc_subset_Icc le_rfl (hs12.le.trans hs2))).intervalIntegrable_of_Icc (μ := volume) hs1)
        ((D.heta_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) hs12.le)
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals
        ((D.heta_cont.mono (Icc_subset_Icc le_rfl hs2)).intervalIntegrable_of_Icc (μ := volume) (hs1.trans hs12.le))
        ((D.heta_cont.mono (Icc_subset_Icc (hs1.trans hs12.le) le_rfl)).intervalIntegrable_of_Icc (μ := volume) hs2)
      change ∫ t in s₁..s₂, D.eta t ≤ C_fr * log D.Q
      linarith [D.hint_eta]
    have hΔ_cont : ContinuousOn (fun t => S.Delta (M₁.κ t) (M₁.B t)) (Icc s₁ s₂) :=
      fun t ht => (continuousAt_deltaExt hS M₁ ht).continuousWithinAt.congr
        (fun x hx => by rw [M₁.κExt_eq hx, M₁.BExt_eq hx]) (by rw [M₁.κExt_eq ht, M₁.BExt_eq ht])
    have hi1 : IntervalIntegrable (fun t => C_D * M₁.η t / S.Delta (M₁.κ t) (M₁.B t)) volume s₁ s₂ :=
      ((continuousOn_const.mul M₁.η_cont).div hΔ_cont fun t ht => (hΔ_pos t ht).ne').intervalIntegrable_of_Icc hs12.le
    have hi2 : IntervalIntegrable (fun t => C_K * M₁.η t) volume s₁ s₂ :=
      (continuousOn_const.mul M₁.η_cont).intervalIntegrable_of_Icc hs12.le
    have hint_le : (∫ t in s₁..s₂, (C_D * M₁.η t / S.Delta (M₁.κ t) (M₁.B t) + C_K * M₁.η t) / 2) ≤
        ((C_D * C_int + C_K * C_fr) / 2) * log D.Q := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add hi1 hi2]
      have ha : ∫ t in s₁..s₂, C_D * M₁.η t / S.Delta (M₁.κ t) (M₁.B t) =
          C_D * ∫ t in s₁..s₂, D.eta t / S.Delta (k * D.lam t) (D.B t) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => by
          change C_D * D.eta t / S.Delta (k * D.lam t) (D.B t) = C_D * (D.eta t / S.Delta (k * D.lam t) (D.B t))
          ring
      have hb : ∫ t in s₁..s₂, C_K * M₁.η t = C_K * ∫ t in s₁..s₂, M₁.η t :=
        intervalIntegral.integral_const_mul C_K _
      rw [ha, hb]
      have h1 := mul_le_mul_of_nonneg_left hint_Δ hCD_nn
      have h2 := mul_le_mul_of_nonneg_left hη_sub hCK_nn
      linarith
    calc exp (∫ t in s₁..s₂, (C_D * M₁.η t / S.Delta (M₁.κ t) (M₁.B t) + C_K * M₁.η t) / 2)
        ≤ exp (((C_D * C_int + C_K * C_fr) / 2) * log D.Q) := exp_le_exp.2 hint_le
      _ = D.Q ^ ((C_D * C_int + C_K * C_fr) / 2) := by rw [rpow_def_of_pos hQpos, mul_comm]
  -- 4. Combine lower bound, upper bound, and exponential factor!
  have hv_le : D.Q ^ (-3011.5 : ℝ) * ‖v s‖ ≤
      √(⟪(ef ⟨s, hs⟩).1, opDExt hS M₁ s (ef ⟨s, hs⟩).1⟫ + ⟪(ef ⟨s, hs⟩).2, opKExt hS M₁ s (ef ⟨s, hs⟩).2⟫) := by
    have hsq := sqrt_le_sqrt hEn_s
    rw [sqrt_mul (rpow_nonneg hQpos.le _), sqrt_sq (norm_nonneg _), sqrt_eq_rpow, ← rpow_mul hQpos.le,
      show (-6023 : ℝ) * (1 / 2 : ℝ) = -3011.5 by norm_num] at hsq
    exact hsq
  have hcomb : D.Q ^ (-3011.5 : ℝ) * ‖v s‖ ≤
      D.Q ^ ((C_D * C_int + C_K * C_fr) / 2) * (2 * D.Q ^ (751 : ℝ) * (‖v s_star‖ + ∫ t in s₁..s₂, ‖g t‖)) := by
    have hinner : √(⟪(ef ⟨s_star, hss⟩).1, opDExt hS M₁ s_star (ef ⟨s_star, hss⟩).1⟫ +
          ⟪(ef ⟨s_star, hss⟩).2, opKExt hS M₁ s_star (ef ⟨s_star, hss⟩).2⟫) +
          2 * ∫ t in s₁..s₂, √(C_p1 * (1 + M₁.B t) * ellRaw (M₁.κ t)) * ‖g t‖ ≤
        2 * D.Q ^ (751 : ℝ) * (‖v s_star‖ + ∫ t in s₁..s₂, ‖g t‖) := by
      have h1 : D.Q ^ (751 : ℝ) * ‖v s_star‖ ≤ 2 * D.Q ^ (751 : ℝ) * ‖v s_star‖ := by
        have := mul_nonneg (rpow_nonneg hQpos.le (751 : ℝ)) (norm_nonneg (v s_star)); linarith
      linarith
    have hnn_sum : 0 ≤ √(⟪(ef ⟨s_star, hss⟩).1, opDExt hS M₁ s_star (ef ⟨s_star, hss⟩).1⟫ +
          ⟪(ef ⟨s_star, hss⟩).2, opKExt hS M₁ s_star (ef ⟨s_star, hss⟩).2⟫) +
          2 * ∫ t in s₁..s₂, √(C_p1 * (1 + M₁.B t) * ellRaw (M₁.κ t)) * ‖g t‖ := by
      have hnn_g : 0 ≤ ∫ t in s₁..s₂, √(C_p1 * (1 + M₁.B t) * ellRaw (M₁.κ t)) * ‖g t‖ :=
        intervalIntegral.integral_nonneg hs12.le fun t _ => mul_nonneg (sqrt_nonneg _) (norm_nonneg _)
      linarith [sqrt_nonneg (⟪(ef ⟨s_star, hss⟩).1, opDExt hS M₁ s_star (ef ⟨s_star, hss⟩).1⟫ +
          ⟪(ef ⟨s_star, hss⟩).2, opKExt hS M₁ s_star (ef ⟨s_star, hss⟩).2⟫)]
    exact hv_le.trans (hbd.trans (mul_le_mul hexp_bd hinner hnn_sum (rpow_nonneg hQpos.le _)))
  have hmul := mul_le_mul_of_nonneg_left hcomb (rpow_nonneg hQpos.le (3011.5 : ℝ))
  rw [← mul_assoc, ← rpow_add hQpos, show (3011.5 : ℝ) + -3011.5 = 0 by norm_num, rpow_zero, one_mul] at hmul
  have hfac_le : D.Q ^ (3011.5 : ℝ) * (D.Q ^ ((C_D * C_int + C_K * C_fr) / 2) * (2 * D.Q ^ (751 : ℝ))) ≤ D.Q ^ C_st := by
    calc D.Q ^ (3011.5 : ℝ) * (D.Q ^ ((C_D * C_int + C_K * C_fr) / 2) * (2 * D.Q ^ (751 : ℝ)))
        ≤ D.Q ^ (3011.5 : ℝ) * (D.Q ^ ((C_D * C_int + C_K * C_fr) / 2) * (D.Q * D.Q ^ (751 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hQ_ge2 (rpow_nonneg hQpos.le _)) (rpow_nonneg hQpos.le _)) (rpow_nonneg hQpos.le _)
      _ = D.Q ^ (3763.5 + (C_D * C_int + C_K * C_fr) / 2) := by
          rw [show (3763.5 : ℝ) + (C_D * C_int + C_K * C_fr) / 2 =
            3011.5 + ((C_D * C_int + C_K * C_fr) / 2 + (1 + 751)) by ring,
            rpow_add hQpos, rpow_add hQpos, rpow_add hQpos, rpow_one]
      _ ≤ D.Q ^ C_st := rpow_le_rpow_of_exponent_le D.Q_ge_one (by dsimp [C_st]; linarith)
  have hnn_rhs : 0 ≤ ‖v s_star‖ + ∫ t in s₁..s₂, ‖g t‖ :=
    add_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg hs12.le fun _ _ => norm_nonneg _)
  calc ‖v s‖ ≤ D.Q ^ (3011.5 : ℝ) * (D.Q ^ ((C_D * C_int + C_K * C_fr) / 2) *
          (2 * D.Q ^ (751 : ℝ) * (‖v s_star‖ + ∫ t in s₁..s₂, ‖g t‖))) := hmul
    _ = (D.Q ^ (3011.5 : ℝ) * (D.Q ^ ((C_D * C_int + C_K * C_fr) / 2) * (2 * D.Q ^ (751 : ℝ)))) *
          (‖v s_star‖ + ∫ t in s₁..s₂, ‖g t‖) := by ring
    _ ≤ D.Q ^ C_st * (‖v s_star‖ + ∫ t in s₁..s₂, ‖g t‖) := mul_le_mul_of_nonneg_right hfac_le hnn_rhs

/-- **Crossing-layer two-sided norm bound** (`sqg.tex` §9.2 l.1695–1703):
on `[s₁, s₂]` where `|Δ| ≤ ε = C_0 * T_c^{-2/3}` (`Q^{-3} ≤ ε ≤ δ₀`) and `κ (1 + B) ≤ C_Tc * T_c * η`,
`‖v s‖ ≤ Q ^ C_cr * (‖v s_star‖ + ∫_{s₁}^{s₂} ‖g‖)` in either direction! -/
lemma pair_crossing_subinterval_bound {S : Shear} {c C cr Cr α₀ C_fr : ℝ} (hS : GoodShear S c C)
    (hcr : 0 < cr) (hCr : 0 ≤ Cr) (C_0 C_Tc : ℝ) (hC0 : 1 ≤ C_0) (hCTc : 0 < C_Tc) :
    ∃ C_cr L₀ : ℝ, 0 < C_cr ∧ 1 ≤ L₀ ∧
      ∀ (D : SmoothCoeffsData S cr Cr α₀ C_fr), L₀ ≤ D.L →
        ∀ {k s₁ s₂ s_star T_c : ℝ} (hk_lo : D.Q ^ (-3010 : ℝ) ≤ k), k ≤ 3 / 2 →
          D.s₀ ≤ s₁ → s₁ < s₂ → s₂ ≤ D.s_e → s_star ∈ Icc s₁ s₂ →
          0 < T_c →
          let ε := C_0 * T_c ^ (-2 / 3 : ℝ)
          D.Q ^ (-3 : ℝ) ≤ ε → ε ≤ deltaThresh S c →
          (∀ t ∈ Icc s₁ s₂, |S.Delta (k * D.lam t) (D.B t)| ≤ ε) →
          (∀ t ∈ Icc s₁ s₂, k * D.lam t * (1 + D.B t) ≤ C_Tc * T_c * D.eta t) →
          let hk : 0 < k := lt_of_lt_of_le (rpow_pos_of_pos D.Q_pos _) hk_lo
          let M := D.toSmoothMode hk le_rfl (D.s0_lt_se hS) le_rfl
          ∀ {v g : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi},
            ContinuousOn g (Icc D.s₀ D.s_e) →
            (∀ t ∈ Icc D.s₀ D.s_e, HasDerivWithinAt v
              (pairOp (M.κ t) (opDExt hS M t) (opKExt hS M t) (v t) + g t) (Icc D.s₀ D.s_e) t) →
            ∀ s ∈ Icc s₁ s₂, ‖v s‖ ≤ D.Q ^ C_cr * (‖v s_star‖ + ∫ t in s₁..s₂, ‖g t‖) := by
  obtain ⟨L_p, hLp1, hpm⟩ := mode_param_Q_bounds (S := S) (cr := cr) (Cr := Cr) (α₀ := α₀) (C_fr := C_fr) hS hCr
  obtain ⟨C_r, C_m, hCr_pos, hCm_pos, hcross_bd⟩ := pair_crossing_bound hS hcr hCr
  obtain ⟨c_tr, hctr_pos, hstrip_all⟩ := delta_strip_integrals hS hcr hCr
  set E_const : ℝ := C_r * (2 / c_tr + 2 * deltaThresh S c / c_tr + (2 * C_Tc / c_tr) * C_0 ^ (3 / 2 : ℝ))
  have hE_nn : 0 ≤ E_const := by have := deltaThresh_pos hS; positivity
  set K_fac : ℝ := C_m * exp E_const + 1
  have hK_pos : 0 < K_fac := by positivity
  set C_cr : ℝ := 760
  set L₀ : ℝ := max L_p (exp (|(0 : ℝ)| + |log (1 / K_fac)| + 1))
  have hL0_ge1 : 1 ≤ L₀ := hLp1.trans (le_max_left _ _)
  refine ⟨C_cr, L₀, by positivity, hL0_ge1, fun D hL {k s₁ s₂ s_star T_c} hk_lo hk_hi hs1 hs12 hs2 hss hTc => ?_⟩
  dsimp only
  intro hε_lo hε_hi hΔ_abs hTc_bd v g hg hv_d s hs
  have hQpos : 0 < D.Q := D.Q_pos
  have hk : 0 < k := lt_of_lt_of_le (rpow_pos_of_pos hQpos _) hk_lo
  obtain ⟨_, _, hpar⟩ := hpm D ((le_max_left _ _).trans hL) hk_lo hk_hi
  have hK_le_Q : K_fac ≤ D.Q := by
    have h := rpow_le_mul_Q (L := D.L) (p := 0) (ε := 1 / K_fac) (by positivity) ((le_max_right _ _).trans hL)
    rw [rpow_zero, ← D.hQ_eq, one_div_mul_eq_div, le_div_iff₀ hK_pos] at h
    linarith
  set ε := C_0 * T_c ^ (-2 / 3 : ℝ)
  have hε_pos : 0 < ε := lt_of_lt_of_le (rpow_pos_of_pos hQpos _) hε_lo
  let M := D.toSmoothMode hk le_rfl (D.s0_lt_se hS) le_rfl
  let M₁ := D.toSmoothMode hk hs1 hs12 hs2
  have hsub : Icc s₁ s₂ ⊆ Icc D.s₀ D.s_e := Icc_subset_Icc hs1 hs2
  obtain ⟨ef, hef_eq, hef_mild⟩ := pair_restrict_mild hS M M₁ hs1 hs2 (fun _ _ => rfl) (fun _ _ => rfl) hg hv_d hss
  have hbd := hcross_bd M₁ hss hε_pos hε_hi hΔ_abs (hg.mono hsub) ef hef_mild ⟨s, hs⟩
  rw [hef_eq ⟨s, hs⟩, hef_eq ⟨s_star, hss⟩] at hbd
  -- Bound `∫_{s₁}^{s₂} η ≤ (2 / c_tr) * ε` via `delta_strip_integrals`!
  have hη_int : ∫ t in s₁..s₂, M₁.η t ≤ (2 / c_tr) * ε := by
    have hstrip := (hstrip_all M₁ (fun t ht => (hΔ_abs t ht).trans hε_hi)).1
    have h1 := abs_le.1 (hΔ_abs s₁ (left_mem_Icc.2 hs12.le))
    have h2 := abs_le.1 (hΔ_abs s₂ (right_mem_Icc.2 hs12.le))
    have hdiff : S.Delta (M₁.κ s₁) (M₁.B s₁) - S.Delta (M₁.κ s₂) (M₁.B s₂) ≤ 2 * ε := by
      change S.Delta (k * D.lam s₁) (D.B s₁) - S.Delta (k * D.lam s₂) (D.B s₂) ≤ 2 * ε
      linarith
    have hmul := hstrip.trans hdiff
    rw [show (2 / c_tr) * ε = (2 * ε) / c_tr by ring, le_div_iff₀ hctr_pos]; linarith
  -- Check `T_c * ε^(3/2) = C_0^(3/2)`
  have hTc_eps : T_c * ε ^ (3 / 2 : ℝ) = C_0 ^ (3 / 2 : ℝ) := by
    dsimp only [ε]
    rw [mul_rpow (by linarith) (rpow_nonneg hTc.le _), ← rpow_mul hTc.le,
      show (-2 / 3 : ℝ) * (3 / 2 : ℝ) = -1 by norm_num, rpow_neg_one]
    field_simp [hTc.ne']
  have hTc_sqrt : T_c * √ε * ((2 / c_tr) * ε) = (2 / c_tr) * C_0 ^ (3 / 2 : ℝ) := by
    have h32 : √ε * ε = ε ^ (3 / 2 : ℝ) := by
      calc √ε * ε = ε ^ (1 / 2 : ℝ) * ε ^ (1 : ℝ) := by rw [sqrt_eq_rpow, rpow_one]
        _ = ε ^ (1 / 2 + 1 : ℝ) := (rpow_add hε_pos _ _).symm
        _ = ε ^ (3 / 2 : ℝ) := by norm_num
    calc T_c * √ε * ((2 / c_tr) * ε) = (2 / c_tr) * (T_c * (√ε * ε)) := by ring
      _ = (2 / c_tr) * (T_c * ε ^ (3 / 2 : ℝ)) := by rw [h32]
      _ = (2 / c_tr) * C_0 ^ (3 / 2 : ℝ) := by rw [hTc_eps]
  -- Bound the exponent integral by `E_const`
  have hint_exp : C_r * ∫ t in s₁..s₂, (M₁.η t / ε + M₁.η t + M₁.κ t * (1 + M₁.B t) * √ε) ≤ E_const := by
    have hc1 : ContinuousOn (fun t => M₁.η t / ε + M₁.η t + M₁.κ t * (1 + M₁.B t) * √ε) (Icc s₁ s₂) :=
      ((M₁.η_cont.div_const ε).add M₁.η_cont).add (((M₁.κ_cont.mul (continuousOn_const.add M₁.B_cont)).mul continuousOn_const))
    have hc2 : ContinuousOn (fun t => (1 / ε + 1 + C_Tc * T_c * √ε) * M₁.η t) (Icc s₁ s₂) :=
      continuousOn_const.mul M₁.η_cont
    have hmono := intervalIntegral.integral_mono_on
      (f := fun t => M₁.η t / ε + M₁.η t + M₁.κ t * (1 + M₁.B t) * √ε)
      (g := fun t => (1 / ε + 1 + C_Tc * T_c * √ε) * M₁.η t) hs12.le
      (hc1.intervalIntegrable_of_Icc (μ := volume) hs12.le)
      (hc2.intervalIntegrable_of_Icc (μ := volume) hs12.le) fun t ht => by
        have h1 : M₁.κ t * (1 + M₁.B t) * √ε ≤ C_Tc * T_c * M₁.η t * √ε :=
          mul_le_mul_of_nonneg_right (hTc_bd t ht) (sqrt_nonneg ε)
        have heq : (1 / ε + 1 + C_Tc * T_c * √ε) * M₁.η t = M₁.η t / ε + M₁.η t + C_Tc * T_c * M₁.η t * √ε := by ring
        linarith
    rw [intervalIntegral.integral_const_mul] at hmono
    have hbound : (1 / ε + 1 + C_Tc * T_c * √ε) * ∫ t in s₁..s₂, M₁.η t ≤
        2 / c_tr + 2 * deltaThresh S c / c_tr + (2 * C_Tc / c_tr) * C_0 ^ (3 / 2 : ℝ) := by
      have hpos_f : 0 ≤ 1 / ε + 1 + C_Tc * T_c * √ε := by positivity
      calc (1 / ε + 1 + C_Tc * T_c * √ε) * ∫ t in s₁..s₂, M₁.η t
          ≤ (1 / ε + 1 + C_Tc * T_c * √ε) * ((2 / c_tr) * ε) := mul_le_mul_of_nonneg_left hη_int hpos_f
        _ = 2 / c_tr + (2 / c_tr) * ε + C_Tc * (T_c * √ε * ((2 / c_tr) * ε)) := by field_simp [hε_pos.ne']
        _ = 2 / c_tr + (2 / c_tr) * ε + (2 * C_Tc / c_tr) * C_0 ^ (3 / 2 : ℝ) := by rw [hTc_sqrt]; ring
        _ ≤ 2 / c_tr + 2 * deltaThresh S c / c_tr + (2 * C_Tc / c_tr) * C_0 ^ (3 / 2 : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_left hε_hi (by positivity : 0 ≤ 2 / c_tr)
            have h2 : (2 / c_tr) * deltaThresh S c = 2 * deltaThresh S c / c_tr := by ring
            linarith
    exact mul_le_mul_of_nonneg_left (hmono.trans hbound) hCr_pos.le
  -- Strip `√(1 + M₁.B s) ≥ 1`, bound `√(1 + M₁.B t) ≤ Q ^ 750`, and `1 / √ε ≤ Q ^ 1.5`!
  have h1Bs_ge1 : 1 ≤ √(1 + M₁.B s) := (sqrt_one.symm.le).trans (sqrt_le_sqrt (by linarith [M₁.B_pos s hs]))
  have hsqrt_B_le : ∀ t ∈ Icc s₁ s₂, √(1 + M₁.B t) ≤ D.Q ^ (750 : ℝ) := fun t ht => by
    have h1 := (hpar t (hsub ht)).2.2.2.2
    calc √(1 + M₁.B t) ≤ √(D.Q ^ 1500) := sqrt_le_sqrt h1
      _ = √((D.Q ^ 750) ^ 2) := by rw [show (D.Q ^ 1500 : ℝ) = (D.Q ^ 750) ^ 2 by ring]
      _ = D.Q ^ (750 : ℕ) := sqrt_sq (pow_nonneg hQpos.le _)
      _ = D.Q ^ (750 : ℝ) := (rpow_natCast D.Q 750).symm
  have hinv_sqε : 1 / √ε ≤ D.Q ^ (1.5 : ℝ) := by
    have h1 : D.Q ^ (-1.5 : ℝ) ≤ √ε := by
      have hsq := sqrt_le_sqrt hε_lo
      rwa [sqrt_eq_rpow, ← rpow_mul hQpos.le, show (-3 : ℝ) * (1 / 2 : ℝ) = -1.5 by norm_num] at hsq
    calc 1 / √ε ≤ 1 / D.Q ^ (-1.5 : ℝ) := one_div_le_one_div_of_le (rpow_pos_of_pos hQpos _) h1
      _ = D.Q ^ (1.5 : ℝ) := by rw [one_div, rpow_neg hQpos.le, inv_inv]
  have hsrc_le : √(1 + M₁.B s_star) * ‖v s_star‖ + ∫ t in s₁..s₂, √(1 + M₁.B t) * ‖g t‖ ≤
      D.Q ^ (750 : ℝ) * (‖v s_star‖ + ∫ t in s₁..s₂, ‖g t‖) := by
    have h1 : √(1 + M₁.B s_star) * ‖v s_star‖ ≤ D.Q ^ (750 : ℝ) * ‖v s_star‖ :=
      mul_le_mul_of_nonneg_right (hsqrt_B_le s_star hss) (norm_nonneg _)
    have h2 : ∫ t in s₁..s₂, √(1 + M₁.B t) * ‖g t‖ ≤ D.Q ^ (750 : ℝ) * ∫ t in s₁..s₂, ‖g t‖ := by
      have hmono := intervalIntegral.integral_mono_on
        (f := fun t => √(1 + M₁.B t) * ‖g t‖) (g := fun t => D.Q ^ (750 : ℝ) * ‖g t‖) hs12.le
        ((((continuousOn_const.add M₁.B_cont).sqrt).mul (hg.mono hsub).norm).intervalIntegrable_of_Icc (μ := volume) hs12.le)
        ((continuousOn_const.mul (hg.mono hsub).norm).intervalIntegrable_of_Icc (μ := volume) hs12.le)
        fun t ht => mul_le_mul_of_nonneg_right (hsqrt_B_le t ht) (norm_nonneg _)
      rwa [intervalIntegral.integral_const_mul] at hmono
    linarith
  have hnn_src : 0 ≤ √(1 + M₁.B s_star) * ‖v s_star‖ + ∫ t in s₁..s₂, √(1 + M₁.B t) * ‖g t‖ :=
    add_nonneg (mul_nonneg (sqrt_nonneg _) (norm_nonneg _))
      (intervalIntegral.integral_nonneg hs12.le fun _ _ => mul_nonneg (sqrt_nonneg _) (norm_nonneg _))
  have hfac_le : (C_m / √ε) * exp (C_r * ∫ t in s₁..s₂, (M₁.η t / ε + M₁.η t + M₁.κ t * (1 + M₁.B t) * √ε)) ≤
      D.Q ^ (2.5 : ℝ) := by
    calc (C_m / √ε) * exp (C_r * ∫ t in s₁..s₂, (M₁.η t / ε + M₁.η t + M₁.κ t * (1 + M₁.B t) * √ε))
        ≤ (C_m * exp E_const) * (1 / √ε) := by
          rw [div_eq_mul_inv, mul_assoc, mul_comm (√ε)⁻¹, ← mul_assoc, ← one_div]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.2 hint_exp) hCm_pos.le) (by positivity)
      _ ≤ D.Q * D.Q ^ (1.5 : ℝ) := mul_le_mul (by linarith) hinv_sqε (by positivity) hQpos.le
      _ = D.Q ^ (2.5 : ℝ) := by rw [show (2.5 : ℝ) = 1 + 1.5 by norm_num, rpow_add hQpos, rpow_one]
  calc ‖v s‖ ≤ √(1 + M₁.B s) * ‖v s‖ := le_mul_of_one_le_left (norm_nonneg _) h1Bs_ge1
    _ ≤ (C_m / √ε) * exp (C_r * ∫ t in s₁..s₂, (M₁.η t / ε + M₁.η t + M₁.κ t * (1 + M₁.B t) * √ε)) *
          (√(1 + M₁.B s_star) * ‖v s_star‖ + ∫ t in s₁..s₂, √(1 + M₁.B t) * ‖g t‖) := hbd
    _ ≤ D.Q ^ (2.5 : ℝ) * (D.Q ^ (750 : ℝ) * (‖v s_star‖ + ∫ t in s₁..s₂, ‖g t‖)) :=
        mul_le_mul hfac_le hsrc_le hnn_src (rpow_nonneg hQpos.le _)
    _ = (D.Q ^ (2.5 : ℝ) * D.Q ^ (750 : ℝ)) * (‖v s_star‖ + ∫ t in s₁..s₂, ‖g t‖) := by ring
    _ ≤ D.Q ^ C_cr * (‖v s_star‖ + ∫ t in s₁..s₂, ‖g t‖) := by
        rw [← rpow_add hQpos]
        exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le D.Q_ge_one (by dsimp [C_cr]; norm_num))
          (add_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg hs12.le fun _ _ => norm_nonneg _))

/-- **Tail-direct forward bound when `T_c ≤ C_cut`** (`sqg.tex` §9.2 `(e:taildirect)`):
on `[s₁, s₂]` where `Δ ≤ δ₀` everywhere, `|Δ(s_*)| ≤ δ₀`, `κ(s₁) ≤ C_rat * κ(s_*)`,
and `T_c := Q l^{11} √(k κ(s_*)) (1 + B(s_*)) ≤ C_cut`,
`‖v s‖ ≤ Q ^ C_td * (‖v s₁‖ + ∫_{s₁}^{s₂} ‖g‖)`! -/
lemma pair_taildirect_subinterval_bound {S : Shear} {c C cr Cr α₀ C_fr : ℝ} (hS : GoodShear S c C)
    (hcr : 0 < cr) (hCr : 0 ≤ Cr) (C_rat C_cut : ℝ) (hCrat : 1 ≤ C_rat) (hCcut : 0 < C_cut) :
    ∃ C_td L₀ : ℝ, 0 < C_td ∧ 1 ≤ L₀ ∧
      ∀ (D : SmoothCoeffsData S cr Cr α₀ C_fr), L₀ ≤ D.L →
        ∀ {k s₁ s₂ s_star : ℝ} (hk_lo : D.Q ^ (-3010 : ℝ) ≤ k), k ≤ 3 / 2 →
          D.s₀ ≤ s₁ → s₁ < s₂ → s₂ ≤ D.s_e → s_star ∈ Icc s₁ s₂ →
          (∀ t ∈ Icc s₁ s₂, S.Delta (k * D.lam t) (D.B t) ≤ deltaThresh S c) →
          |S.Delta (k * D.lam s_star) (D.B s_star)| ≤ deltaThresh S c →
          k * D.lam s₁ ≤ C_rat * (k * D.lam s_star) →
          D.Q * D.l ^ 11 * √(k * (k * D.lam s_star)) * (1 + D.B s_star) ≤ C_cut →
          let hk : 0 < k := lt_of_lt_of_le (rpow_pos_of_pos D.Q_pos _) hk_lo
          let M := D.toSmoothMode hk le_rfl (D.s0_lt_se hS) le_rfl
          ∀ {v g : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi},
            ContinuousOn g (Icc D.s₀ D.s_e) →
            (∀ t ∈ Icc D.s₀ D.s_e, HasDerivWithinAt v
              (pairOp (M.κ t) (opDExt hS M t) (opKExt hS M t) (v t) + g t) (Icc D.s₀ D.s_e) t) →
            ∀ s ∈ Icc s₁ s₂, ‖v s‖ ≤ D.Q ^ C_td * (‖v s₁‖ + ∫ t in s₁..s₂, ‖g t‖) := by
  obtain ⟨L_p, hLp1, hpm⟩ := mode_param_Q_bounds (S := S) (cr := cr) (Cr := Cr) (α₀ := α₀) (C_fr := C_fr) hS hCr
  obtain ⟨C_p, hCp_pos, hdir⟩ := pair_direct_bound (cr := cr) (Cr := Cr) hS
  obtain ⟨_, C₁_all, _, hC1all_pos, hparam_all⟩ := delta_le_thresh_param_bounds hS
  obtain ⟨_, c₁, _, _, _, _, hc₁_pos, _, _, _, htr_p⟩ := transverse_param_bounds hS
  set C_td : ℝ := 2 * C_p * (3012 * C₁_all) * ((6 / cr) * √C_rat / c₁ * C_cut) + 2
  refine ⟨C_td, L_p, by positivity, hLp1, fun D hL {k s₁ s₂ s_star} hk_lo hk_hi hs1 hs12 hs2 hss hΔ_le hΔ_st hκ_rat hTc_le => ?_⟩
  dsimp only
  intro v g hg hv_d s hs
  have hQpos : 0 < D.Q := D.Q_pos
  have hk : 0 < k := lt_of_lt_of_le (rpow_pos_of_pos hQpos _) hk_lo
  obtain ⟨hQ_ge2, _, hpar⟩ := hpm D hL hk_lo hk_hi
  let M := D.toSmoothMode hk le_rfl (D.s0_lt_se hS) le_rfl
  let M₁ := D.toSmoothMode hk hs1 hs12 hs2
  have hsub : Icc s₁ s₂ ⊆ Icc D.s₀ D.s_e := Icc_subset_Icc hs1 hs2
  obtain ⟨ef, hef_eq, hef_mild⟩ := pair_restrict_mild hS M M₁ hs1 hs2 (fun _ _ => rfl) (fun _ _ => rfl) hg hv_d (left_mem_Icc.2 hs12.le)
  have hbd := hdir M₁ (left_mem_Icc.2 hs12.le) (hg.mono hsub) ef hef_mild ⟨s, hs⟩
  rw [hef_eq ⟨s, hs⟩, hef_eq ⟨s₁, left_mem_Icc.2 hs12.le⟩] at hbd
  -- Bound `∫_{s₁}^{s₂} κ (1 + B) ellRaw κ ≤ (3012 * C₁_all * log Q) * ∫_{s₁}^{s₂} κ ellRaw κ`
  have hκ_pos_s1 : 0 < k * D.lam s₁ := mul_pos hk (D.hlam_pos s₁ (hsub (left_mem_Icc.2 hs12.le)))
  have hκ_pos_st : 0 < k * D.lam s_star := mul_pos hk (D.hlam_pos s_star (hsub hss))
  have htail := taildirect_integral (κ := M₁.κ) (η := M₁.η) (s₁ := s₁) (s₂ := s₂)
    (U₀ := k * D.lam s₁) (c_r := cr) (k := k) (Q := D.Q) (l := D.l)
    hs12.le hκ_pos_s1 hcr hk hQpos D.l_pos
    (fun t ht => M₁.κ_pos t ht)
    (fun t ht => mul_le_mul_of_nonneg_left (D.lam_antitone (hsub (left_mem_Icc.2 hs12.le)) (hsub ht) ht.1) hk.le)
    M₁.κ_deriv M₁.η_cont
    (fun t ht => by
      have h1 := (D.heta_bd t (hsub ht)).1
      have heq : M₁.κ t / k = D.lam t := mul_div_cancel_left₀ (D.lam t) hk.ne'
      rwa [heq])
  -- Bound `ellRaw (k * lam s₁) ≤ ellRaw (k * lam s_star) ≤ (1 / c₁) * (1 + B s_star)` and `√(k * κ₁) ≤ √C_rat * √(k * κ_*)`
  have hell_s1_le : ellRaw (k * D.lam s₁) ≤ (1 / c₁) * (1 + D.B s_star) := by
    have hκ_ge : k * D.lam s_star ≤ k * D.lam s₁ :=
      mul_le_mul_of_nonneg_left (D.lam_antitone (hsub (left_mem_Icc.2 hs12.le)) (hsub hss) hss.1) hk.le
    have h1 : ellRaw (k * D.lam s₁) ≤ ellRaw (k * D.lam s_star) := by
      unfold ellRaw
      have hlg := log_le_log (one_div_pos.2 hκ_pos_s1) (one_div_le_one_div_of_le hκ_pos_st hκ_ge)
      linarith [max_le_max_right (0 : ℝ) hlg]
    have h2 : c₁ * ellRaw (k * D.lam s_star) ≤ 1 + D.B s_star :=
      (htr_p hκ_pos_st (D.hB_pos s_star (hsub hss)).le hΔ_st).2.1.1
    calc ellRaw (k * D.lam s₁) ≤ ellRaw (k * D.lam s_star) := h1
      _ ≤ (1 + D.B s_star) / c₁ := (le_div_iff₀' hc₁_pos).2 h2
      _ = (1 / c₁) * (1 + D.B s_star) := by ring
  have hsq_rat : √(k * (k * D.lam s₁)) ≤ √C_rat * √(k * (k * D.lam s_star)) := by
    calc √(k * (k * D.lam s₁)) ≤ √(C_rat * (k * (k * D.lam s_star))) :=
          sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_left hκ_rat hk.le; linarith)
      _ = √C_rat * √(k * (k * D.lam s_star)) := sqrt_mul (by linarith) _
  have htail_le : ∫ t in s₁..s₂, M₁.κ t * ellRaw (M₁.κ t) ≤ (6 / cr) * √C_rat / c₁ * C_cut := by
    calc ∫ t in s₁..s₂, M₁.κ t * ellRaw (M₁.κ t)
        ≤ (6 / cr) * D.Q * D.l ^ 11 * √(k * (k * D.lam s₁)) * ellRaw (k * D.lam s₁) := htail
      _ ≤ (6 / cr) * D.Q * D.l ^ 11 * (√C_rat * √(k * (k * D.lam s_star))) * ((1 / c₁) * (1 + D.B s_star)) := by
          have hpos1 : 0 ≤ (6 / cr) * D.Q * D.l ^ 11 := by have := D.l_pos; positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsq_rat hpos1) hell_s1_le (ellRaw_pos _).le (by positivity)
      _ = ((6 / cr) * √C_rat / c₁) * (D.Q * D.l ^ 11 * √(k * (k * D.lam s_star)) * (1 + D.B s_star)) := by ring
      _ ≤ ((6 / cr) * √C_rat / c₁) * C_cut := mul_le_mul_of_nonneg_left hTc_le (by positivity)
      _ = (6 / cr) * √C_rat / c₁ * C_cut := by ring
  have hfull_int : ∫ t in s₁..s₂, M₁.κ t * (1 + M₁.B t) * ellRaw (M₁.κ t) ≤
      (3012 * C₁_all * log D.Q) * ((6 / cr) * √C_rat / c₁ * C_cut) := by
    have hell_c : ContinuousOn (fun t => ellRaw (M₁.κ t)) (Icc s₁ s₂) := fun t ht => by
      unfold ellRaw
      have h1 : ContinuousWithinAt (fun x => 1 / M₁.κ x) (Icc s₁ s₂) t :=
        continuousWithinAt_const.div (M₁.κ_cont t ht) (M₁.κ_pos t ht).ne'
      exact continuousWithinAt_const.add ((h1.log (one_div_pos.2 (M₁.κ_pos t ht)).ne').max continuousWithinAt_const)
    have hmono := intervalIntegral.integral_mono_on
      (f := fun t => M₁.κ t * (1 + M₁.B t) * ellRaw (M₁.κ t))
      (g := fun t => (3012 * C₁_all * log D.Q) * (M₁.κ t * ellRaw (M₁.κ t))) hs12.le
      (((M₁.κ_cont.mul (continuousOn_const.add M₁.B_cont)).mul hell_c).intervalIntegrable_of_Icc (μ := volume) hs12.le)
      ((continuousOn_const.mul (M₁.κ_cont.mul hell_c)).intervalIntegrable_of_Icc (μ := volume) hs12.le)
      fun t ht => by
        have h1B : 1 + M₁.B t ≤ C₁_all * ellRaw (M₁.κ t) :=
          (hparam_all (M₁.κ_pos t ht) (M₁.B_pos t ht).le (hΔ_le t ht)).2
        have h1B' : 1 + M₁.B t ≤ 3012 * C₁_all * log D.Q := by
          have h2 : ellRaw (M₁.κ t) ≤ 3012 * log D.Q := (hpar t (hsub ht)).2.2.1
          have h3 := mul_le_mul_of_nonneg_left h2 hC1all_pos.le
          linarith
        have hnn : 0 ≤ M₁.κ t * ellRaw (M₁.κ t) := mul_nonneg (M₁.κ_pos t ht).le (ellRaw_pos _).le
        calc M₁.κ t * (1 + M₁.B t) * ellRaw (M₁.κ t)
            = (1 + M₁.B t) * (M₁.κ t * ellRaw (M₁.κ t)) := by ring
          _ ≤ (3012 * C₁_all * log D.Q) * (M₁.κ t * ellRaw (M₁.κ t)) := mul_le_mul_of_nonneg_right h1B' hnn
    rw [intervalIntegral.integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left htail_le (by have := log_nonneg D.Q_ge_one; positivity))
  have hexp_le : 2 * exp (2 * C_p * ∫ t in s₁..s₂, M₁.κ t * (1 + M₁.B t) * ellRaw (M₁.κ t)) ≤ D.Q ^ C_td := by
    have h1 : exp (2 * C_p * ∫ t in s₁..s₂, M₁.κ t * (1 + M₁.B t) * ellRaw (M₁.κ t)) ≤
        D.Q ^ (2 * C_p * (3012 * C₁_all) * ((6 / cr) * √C_rat / c₁ * C_cut)) := by
      rw [rpow_def_of_pos hQpos]
      exact exp_le_exp.2 (by
        have h := mul_le_mul_of_nonneg_left hfull_int (by positivity : 0 ≤ 2 * C_p)
        linarith)
    calc 2 * exp (2 * C_p * ∫ t in s₁..s₂, M₁.κ t * (1 + M₁.B t) * ellRaw (M₁.κ t))
        ≤ D.Q * D.Q ^ (2 * C_p * (3012 * C₁_all) * ((6 / cr) * √C_rat / c₁ * C_cut)) :=
          mul_le_mul hQ_ge2 h1 (exp_pos _).le hQpos.le
      _ = D.Q ^ (1 + 2 * C_p * (3012 * C₁_all) * ((6 / cr) * √C_rat / c₁ * C_cut)) := by
          rw [rpow_add hQpos, rpow_one]
      _ ≤ D.Q ^ C_td := rpow_le_rpow_of_exponent_le D.Q_ge_one (by dsimp [C_td]; linarith)
  exact hbd.trans (mul_le_mul_of_nonneg_right hexp_le
    (add_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg hs12.le fun _ _ => norm_nonneg _)))

/-- **Subcritical terminal extension (`sqg.tex` §9.6 l.1892):**
whenever `S.sigma (k * D.lamf) 0 < D.h` (`Q^{-3010} ≤ k ≤ 3/2`) and `v` satisfies an unweighted
bound on `[D.s₀, D.s_b]` (where `D.wt` is constant), `pair_terminal_subcritical_bound` extends
the weighted bound to ALL of `[D.s₀, D.s_e]` with factor `≤ D.Q`! -/
lemma pair_subcritical_extend {S : Shear} {c C cr Cr α₀ C_fr : ℝ} (hS : GoodShear S c C)
    (hα₀ : 0 < α₀) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧
      ∀ (D : SmoothCoeffsData S cr Cr α₀ C_fr), L₀ ≤ D.L →
        ∀ {k : ℝ} (hk_lo : D.Q ^ (-3010 : ℝ) ≤ k), k ≤ 3 / 2 →
          S.sigma (k * D.lamf) 0 < D.h →
          let hk : 0 < k := lt_of_lt_of_le (rpow_pos_of_pos D.Q_pos _) hk_lo
          let M := D.toSmoothMode hk le_rfl (D.s0_lt_se hS) le_rfl
          ∀ {v g : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi} {M₀ R : ℝ},
            0 ≤ M₀ →
            ContinuousOn g (Icc D.s₀ D.s_e) →
            (∀ t ∈ Icc D.s₀ D.s_e, HasDerivWithinAt v
              (pairOp (M.κ t) (opDExt hS M t) (opKExt hS M t) (v t) + g t) (Icc D.s₀ D.s_e) t) →
            (∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) ≤ R →
            (∀ s ∈ Icc D.s₀ D.s_b, ‖v s‖ / D.wt s ≤ M₀ * R) →
            ∀ s ∈ Icc D.s₀ D.s_e,
              ‖v s‖ / D.wt s ≤ D.Q * (M₀ + 1) * R := by
  have hlc_pos : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨C_diff, hCdiff_pos, hdiff⟩ := pairOp_sub_frozen_opNorm_le hS (K_max := (3 / 2) * S.lamC) (by positivity)
  obtain ⟨C_f, hCf_pos, hterm⟩ := pair_terminal_subcritical_bound hS
  set K_len : ℝ := 2 * α₀ / S.lamC + 1
  have hKlen_pos : 0 < K_len := by positivity
  set K_ε : ℝ := C_diff * (2 / S.lamC + 1)
  have hKε_pos : 0 < K_ε := by positivity
  set L₀ : ℝ := max (max 2 (exp (|(C_fr + 26 : ℝ)| + |log (1 / (4 * C_f * K_len ^ 2 * K_ε + 1))| + 1)))
    (max (exp (|(C_fr : ℝ)| + |log (S.lamC / 4)| + 1))
      (exp (|(13 : ℝ)| + |log (1 / (2 * C_f * K_len + 1))| + 1)))
  have hL0_ge1 : 1 ≤ L₀ := le_trans (by norm_num) ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨L₀, hL0_ge1, fun D hL {k} hk_lo hk_hi hσ_lt => ?_⟩
  dsimp only
  intro v g M₀ R hM₀ hg hv_d hR_ge hwt_sb_bd s hs
  have hQpos : 0 < D.Q := D.Q_pos
  have hLpos : 0 < D.L := D.L_pos
  have hk : 0 < k := lt_of_lt_of_le (rpow_pos_of_pos hQpos _) hk_lo
  have hκf_pos : 0 < k * D.lamf := mul_pos hk (D.lamf_pos hS)
  let M := D.toSmoothMode hk le_rfl (D.s0_lt_se hS) le_rfl
  -- Continuity of `‖g‖ / D.wt` on `Icc D.s₀ D.s_e`
  have hgw_cont : ContinuousOn (fun τ => ‖g τ‖ / D.wt τ) (Icc D.s₀ D.s_e) :=
    hg.norm.div D.wt_continuous.continuousOn fun τ _ => (D.wt_pos τ).ne'
  have hsb_le_se : D.s_b ≤ D.s_e := (D.sb_lt_se hS).le
  have hs0_le_sb : D.s₀ ≤ D.s_b := D.hs0_lt_sb.le
  have hgw_be_le : ∫ τ in D.s_b..D.s_e, ‖g τ‖ / D.wt τ ≤ ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ := by
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      ((hgw_cont.mono (Icc_subset_Icc le_rfl hsb_le_se)).intervalIntegrable_of_Icc (μ := volume) hs0_le_sb)
      ((hgw_cont.mono (Icc_subset_Icc hs0_le_sb le_rfl)).intervalIntegrable_of_Icc (μ := volume) hsb_le_se)
    have hnn : 0 ≤ ∫ τ in D.s₀..D.s_b, ‖g τ‖ / D.wt τ :=
      intervalIntegral.integral_nonneg hs0_le_sb fun τ _ => div_nonneg (norm_nonneg _) (D.wt_pos τ).le
    linarith
  have hR_nn : 0 ≤ R :=
    (intervalIntegral.integral_nonneg (D.s0_lt_se hS).le fun τ _ => div_nonneg (norm_nonneg _) (D.wt_pos τ).le).trans hR_ge
  -- Length and perturbation bounds on `[D.s_b, D.s_e]`
  have hlen_le : 1 + (D.s_e - D.s_b) ≤ K_len * D.L ^ (13 : ℝ) := by
    have h1 : D.s_e - D.s_b ≤ (2 * α₀ / S.lamC) * D.L ^ (13 : ℝ) := by
      rw [D.se_sub_sb, D.hh_eq]
      have hdiv : α₀ * D.L / (D.lamf / D.L ^ 12) = α₀ * D.L ^ (13 : ℝ) / D.lamf := by
        rw [show D.L ^ (13 : ℝ) = D.L ^ (13 : ℕ) from rpow_natCast D.L 13]
        field_simp [(D.lamf_pos hS).ne', hLpos.ne']
      rw [hdiv]
      calc α₀ * D.L ^ (13 : ℝ) / D.lamf ≤ α₀ * D.L ^ (13 : ℝ) / (S.lamC / 2) :=
            div_le_div_of_nonneg_left (by positivity) (half_pos hlc_pos) D.hlamf_lo
        _ = (2 * α₀ / S.lamC) * D.L ^ (13 : ℝ) := by ring
    have h1L : 1 ≤ 1 * D.L ^ (13 : ℝ) := by rw [one_mul]; exact one_le_rpow D.hL_ge (by norm_num)
    dsimp [K_len]; linarith
  have h2Cf_Q : 2 * C_f * (1 + (D.s_e - D.s_b)) ≤ D.Q := by
    have h1 : D.L ^ (13 : ℝ) ≤ (1 / (2 * C_f * K_len + 1)) * D.Q := by
      rw [D.hQ_eq]
      exact rpow_le_mul_Q (by positivity) (((le_max_right _ _).trans (le_max_right _ _)).trans hL)
    calc 2 * C_f * (1 + (D.s_e - D.s_b))
        ≤ 2 * C_f * (K_len * D.L ^ (13 : ℝ)) := mul_le_mul_of_nonneg_left hlen_le (by positivity)
      _ ≤ (2 * C_f * K_len + 1) * D.L ^ (13 : ℝ) := by nlinarith [rpow_pos_of_pos hLpos (13 : ℝ)]
      _ ≤ (2 * C_f * K_len + 1) * ((1 / (2 * C_f * K_len + 1)) * D.Q) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = D.Q := by field_simp [(by positivity : (0 : ℝ) < 2 * C_f * K_len + 1).ne']
  rcases le_or_gt s D.s_b with hs_le | hs_gt
  · have h1 := hwt_sb_bd s ⟨hs.1, hs_le⟩
    have hQ1 : 1 ≤ D.Q := D.Q_ge_one
    exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) hR_nn)
  · -- Apply `pair_terminal_subcritical_bound` on `[D.s_b, D.s_e]`!
    set ε_A := K_ε * (D.L ^ C_fr / D.Q)
    have hfr_half : D.L ^ C_fr / D.Q ≤ S.lamC / 4 := by
      have h1 : D.L ^ C_fr ≤ (S.lamC / 4) * D.Q := by
        rw [D.hQ_eq]
        exact rpow_le_mul_Q (by positivity) (((le_max_left _ _).trans (le_max_right _ _)).trans hL)
      exact (div_le_iff₀ hQpos).2 h1
    have hA_diff : ∀ t ∈ Icc D.s_b D.s_e,
        ‖pairOp (M.κ t) (opDExt hS M t) (opKExt hS M t) -
          pairOp (k * D.lamf) (opDCLM hS hκf_pos le_rfl) (opKCLM hS hκf_pos le_rfl)‖ ≤ ε_A := by
      intro t ht
      have ht_all : t ∈ Icc D.s₀ D.s_e := ⟨hs0_le_sb.trans ht.1, ht.2⟩
      rw [opDExt_eq hS M ht_all, opKExt_eq hS M ht_all]
      have hfr := D.hfreeze t ht
      have hlam_diff : |D.lam t - D.lamf| ≤ D.L ^ C_fr / D.Q := by
        have h1 : 0 ≤ D.eta t * D.lam t := mul_nonneg (D.eta_pos ht_all).le (D.hlam_pos t ht_all).le
        linarith [D.hB_pos t ht_all]
      have hB_le : D.B t ≤ D.L ^ C_fr / D.Q := by
        have h1 : 0 ≤ D.eta t * D.lam t := mul_nonneg (D.eta_pos ht_all).le (D.hlam_pos t ht_all).le
        linarith [abs_nonneg (D.lam t - D.lamf)]
      have hrel : |M.κ t - k * D.lamf| / (k * D.lamf) ≤ (2 / S.lamC) * (D.L ^ C_fr / D.Q) := by
        have heq : |M.κ t - k * D.lamf| / (k * D.lamf) = |D.lam t - D.lamf| / D.lamf := by
          change |k * D.lam t - k * D.lamf| / (k * D.lamf) = _
          rw [← mul_sub, abs_mul, abs_of_pos hk, mul_div_mul_left _ _ hk.ne']
        rw [heq]
        calc |D.lam t - D.lamf| / D.lamf ≤ (D.L ^ C_fr / D.Q) / (S.lamC / 2) :=
              div_le_div₀ (by positivity) hlam_diff (half_pos hlc_pos) D.hlamf_lo
          _ = (2 / S.lamC) * (D.L ^ C_fr / D.Q) := by ring
      have hκ_ge : (k * D.lamf) / 2 ≤ M.κ t := by
        have : k * D.lamf ≤ M.κ t := mul_le_mul_of_nonneg_left (D.hlam_ge t ht_all) hk.le
        linarith
      have hκ_le : M.κ t ≤ 2 * (k * D.lamf) := by
        have h1 : D.lam t ≤ 2 * D.lamf := by
          have := (abs_le.1 (hlam_diff.trans hfr_half)).2
          linarith [D.hlamf_lo]
        exact (mul_le_mul_of_nonneg_left h1 hk.le).trans_eq (by ring)
      have hκf_le : k * D.lamf ≤ (3 / 2) * S.lamC :=
        mul_le_mul hk_hi D.hlamf_lt.le (D.lamf_pos hS).le (by norm_num)
      have hsub_op := hdiff (M.κ_pos t ht_all) hκf_pos (D.hB_pos t ht_all).le hκf_le hκ_ge hκ_le
      calc _ ≤ C_diff * (|M.κ t - k * D.lamf| / (k * D.lamf) + D.B t) := hsub_op
        _ ≤ C_diff * ((2 / S.lamC) * (D.L ^ C_fr / D.Q) + D.L ^ C_fr / D.Q) :=
            mul_le_mul_of_nonneg_left (add_le_add hrel hB_le) hCdiff_pos.le
        _ = ε_A := by dsimp [ε_A, K_ε]; ring
    have hsmall : C_f * (1 + (D.s_e - D.s_b)) * ε_A * (D.s_e - D.s_b) ≤ 1 / 2 := by
      have h1 : D.L ^ (C_fr + 26) ≤ (1 / (4 * C_f * K_len ^ 2 * K_ε + 1)) * D.Q := by
        rw [D.hQ_eq]
        exact rpow_le_mul_Q (by positivity) (((le_max_right _ _).trans (le_max_left _ _)).trans hL)
      have hlen2 : (1 + (D.s_e - D.s_b)) * (D.s_e - D.s_b) ≤ (K_len * D.L ^ (13 : ℝ)) ^ 2 := by
        rw [sq]
        exact mul_le_mul hlen_le (by linarith) (by linarith) (by positivity)
      have hpow26 : D.L ^ C_fr * (D.L ^ (13 : ℝ)) ^ 2 = D.L ^ (C_fr + 26) := by
        rw [sq, ← rpow_add hLpos, ← rpow_add hLpos]; congr 1; ring
      calc C_f * (1 + (D.s_e - D.s_b)) * ε_A * (D.s_e - D.s_b)
          = C_f * ((1 + (D.s_e - D.s_b)) * (D.s_e - D.s_b)) * (K_ε * (D.L ^ C_fr / D.Q)) := by dsimp [ε_A]; ring
        _ ≤ C_f * (K_len * D.L ^ (13 : ℝ)) ^ 2 * (K_ε * (D.L ^ C_fr / D.Q)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen2 hCf_pos.le) (by positivity)
        _ = (C_f * K_len ^ 2 * K_ε) * (D.L ^ C_fr * (D.L ^ (13 : ℝ)) ^ 2) / D.Q := by ring
        _ = (C_f * K_len ^ 2 * K_ε) * D.L ^ (C_fr + 26) / D.Q := by rw [hpow26]
        _ ≤ (C_f * K_len ^ 2 * K_ε) * ((1 / (4 * C_f * K_len ^ 2 * K_ε + 1)) * D.Q) / D.Q :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hQpos.le
        _ = (C_f * K_len ^ 2 * K_ε) / (4 * C_f * K_len ^ 2 * K_ε + 1) := by field_simp [hQpos.ne']
        _ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) two_pos]
            have : 0 ≤ C_f * K_len ^ 2 * K_ε := by positivity
            linarith
    have hsub_be : Icc D.s_b D.s_e ⊆ Icc D.s₀ D.s_e := Icc_subset_Icc hs0_le_sb le_rfl
    have hterm_s := hterm hsb_le_se hκf_pos hσ_lt.le (by positivity) hsmall
      (D.wt_pos D.s_b) (fun t ht => D.wt_exp_on_Icc_be hS ht.1)
      ((continuousOn_pairOpExt hS M).mono hsub_be) (hg.mono hsub_be) hA_diff
      (fun t ht => (hv_d t (hsub_be ht)).mono hsub_be) s ⟨hs_gt.le, hs.2⟩
    have hvb := hwt_sb_bd D.s_b ⟨hs0_le_sb, le_rfl⟩
    have hsum : ‖v D.s_b‖ / D.wt D.s_b + ∫ τ in D.s_b..D.s_e, ‖g τ‖ / D.wt τ ≤
        (M₀ + 1) * R := by linarith
    have hnn_sum : 0 ≤ ‖v D.s_b‖ / D.wt D.s_b + ∫ τ in D.s_b..D.s_e, ‖g τ‖ / D.wt τ :=
      add_nonneg (div_nonneg (norm_nonneg _) (D.wt_pos _).le)
        (intervalIntegral.integral_nonneg hsb_le_se fun τ _ => div_nonneg (norm_nonneg _) (D.wt_pos τ).le)
    calc ‖v s‖ / D.wt s
        ≤ 2 * C_f * (1 + (D.s_e - D.s_b)) *
            (‖v D.s_b‖ / D.wt D.s_b + ∫ τ in D.s_b..D.s_e, ‖g τ‖ / D.wt τ) := hterm_s
      _ ≤ D.Q * ((M₀ + 1) * R) :=
          mul_le_mul h2Cf_Q hsum hnn_sum hQpos.le
      _ = D.Q * (M₀ + 1) * R := by ring

/-! ### Helper 2: Case 4 adiabatic-mixed solver (backward + mixed + post-stop + alignment) -/

set_option maxHeartbeats 4000000 in
/-- **Case 4 adiabatic-mixed solver (`sqg.tex` §§9.3–9.6):**
given `s₀ < s_ε < s_- < s_+ ≤ s'` (`s' = s_b` if `σ_f < h`, `s' = s_e` if `h ≤ σ_f`),
with `s_- ≤ s_b` (strictly `< s_b` and `s_+ = s_e` when `h ≤ σ_f`), `Δ ≥ ε` on `[s₀, s_ε]`,
`|Δ| ≤ ε` on `[s_ε, s_-]`, `Δ ≤ -ε` on `[s_-, s']`, `100 * ℰ ≤ critSigma` on `[s_-, s_+]`,
and `∫_{s_+}^{s'} critSigma ≤ C_post` (when `s_+ < s'`), constructs the unique linear solver
`(vSol, c_anc)` on ALL of `[s₀, s_e]` anchored at `s_-` with weighted `L²` bound, anchor bound,
and sharp `[s_mid, s_e]` homogeneous alignment when `h ≤ σ_f`! -/
lemma pair_case4_adiabatic_solver {S : Shear} {c C cr Cr α₀ C_fr : ℝ} (hS : GoodShear S c C)
    (hcr : 0 < cr) (hCr : 0 ≤ Cr) (hα₀ : 0 < α₀) (hCfr : 0 ≤ C_fr) :
    ∃ C_E_out : ℝ, 0 < C_E_out ∧
      ∀ (C_0 C_Tc C_int C_post : ℝ), 1 ≤ C_0 → 0 < C_Tc → 0 ≤ C_int →
        ∃ C_4 L₀ : ℝ, 0 < C_4 ∧ 1 ≤ L₀ ∧
          ∀ (D : SmoothCoeffsData S cr Cr α₀ C_fr), L₀ ≤ D.L →
            ∀ {k s_ε s_m s_p T_c : ℝ} (hk_lo : D.Q ^ (-3010 : ℝ) ≤ k), k ≤ 3 / 2 →
              let κ_f := k * D.lamf
              let s' := if S.sigma κ_f 0 < D.h then D.s_b else D.s_e
              let ε := C_0 * T_c ^ (-2 / 3 : ℝ)
              let hk : 0 < k := lt_of_lt_of_le (rpow_pos_of_pos D.Q_pos _) hk_lo
              let M := D.toSmoothMode hk le_rfl (D.s0_lt_se hS) le_rfl
              D.s₀ < s_ε → s_ε < s_m → s_m < s_p → s_p ≤ s' → s_m ≤ D.s_b →
              0 < T_c → D.Q ^ (-3 : ℝ) ≤ ε → ε ≤ deltaThresh S c →
              (∀ t ∈ Icc D.s₀ s_ε, ε ≤ S.Delta (k * D.lam t) (D.B t)) →
              (∫ t in D.s₀..s_ε, D.eta t / S.Delta (k * D.lam t) (D.B t)) ≤ C_int * log D.Q →
              (∀ t ∈ Icc s_ε s_m, |S.Delta (k * D.lam t) (D.B t)| ≤ ε) →
              (∀ t ∈ Icc s_ε s_m, k * D.lam t * (1 + D.B t) ≤ C_Tc * T_c * D.eta t) →
              (∀ t ∈ Icc s_m s', S.Delta (k * D.lam t) (D.B t) ≤ -ε) →
              (∀ t ∈ Icc s_m s_p,
                100 * (C_E_out * (D.eta t + critBe hS M t + critBo hS M t)) ≤
                  k * D.lam t * S.zOf (k * D.lam t) (D.B t)) →
              (s_p < s' →
                (∀ t ∈ Icc s_p s', S.Delta (k * D.lam t) (D.B t) ≤ -(min (deltaThresh S c) 1)) ∧
                (∫ t in s_p..s', k * D.lam t * S.zOf (k * D.lam t) (D.B t)) ≤ C_post) →
              (D.h ≤ S.sigma κ_f 0 → s_m < D.s_b ∧ s_p = D.s_e) →
              ∃ (vSol : (ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) → ℝ →
                    ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi)
                (c_anc : (ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) → ℝ → ℝ),
                -- 1. Linearity in `(g, b)`
                (∀ (g₁ g₂ : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) (b₁ b₂ t : ℝ),
                  ContinuousOn g₁ (Icc D.s₀ D.s_e) → ContinuousOn g₂ (Icc D.s₀ D.s_e) →
                  c_anc (fun τ => g₁ τ + t • g₂ τ) (b₁ + t * b₂) = c_anc g₁ b₁ + t * c_anc g₂ b₂ ∧
                  ∀ s ∈ Icc D.s₀ D.s_e,
                    vSol (fun τ => g₁ τ + t • g₂ τ) (b₁ + t * b₂) s = vSol g₁ b₁ s + t • vSol g₂ b₂ s) ∧
                -- 2. ODE, anchor value, and weighted `L²` + anchor bounds
                (∀ (g : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) (b : ℝ),
                  ContinuousOn g (Icc D.s₀ D.s_e) →
                  (∀ s ∈ Icc D.s₀ D.s_e, HasDerivWithinAt (vSol g b)
                    (pairOp (M.κ s) (opDExt hS M s) (opKExt hS M s) (vSol g b s) + g s) (Icc D.s₀ D.s_e) s) ∧
                  vSol g b s_m = c_anc g b • (qOfL2 hS (k * D.lam s_m) (D.B s_m), pOfL2 hS (k * D.lam s_m) (D.B s_m)) ∧
                  |c_anc g b| / D.wt s_m ≤ D.Q ^ C_4 * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) ∧
                  ∀ s ∈ Icc D.s₀ D.s_e,
                    ‖vSol g b s‖ / D.wt s ≤ D.Q ^ C_4 * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ)) ∧
                -- 3. Supercritical homogeneous `[s_mid, s_e]` sharp alignment
                (D.h ≤ S.sigma κ_f 0 → ∀ b : ℝ,
                  let s_mid := (D.s_b + D.s_e) / 2
                  ∃ u_hom : ℝ → ℝ,
                    u_hom D.s_e = b ∧
                    (∀ s ∈ Icc s_mid D.s_e, |u_hom s| ≤ exp (-(D.h * (D.s_e - s) / 2)) * |b|) ∧
                    (∀ s ∈ Icc s_mid D.s_e, ∃ u' : ℝ,
                      HasDerivWithinAt u_hom u' (Icc s_mid D.s_e) s ∧
                      |u' - S.sigma κ_f 0 * u_hom s| ≤ (D.L ^ C_4 / D.Q) * |u_hom s|) ∧
                    (∀ s ∈ Icc s_mid D.s_e,
                      ‖vSol (fun _ => 0) b s - u_hom s • (qOfL2 hS κ_f 0, pOfL2 hS κ_f 0)‖ ≤
                        (D.L ^ C_4 / D.Q) * |u_hom s|)) := by
  have hlc_pos : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨L_p, hLp1, hpm⟩ := mode_param_Q_bounds (S := S) (cr := cr) (Cr := Cr) (α₀ := α₀) (C_fr := C_fr) hS hCr
  obtain ⟨L_sub, hLsub1, hsub_ext⟩ :=
    pair_subcritical_extend (S := S) (cr := cr) (Cr := Cr) (α₀ := α₀) (C_fr := C_fr) hS hα₀
  obtain ⟨C_last, L_last, hClast_pos, hLlast1, hlast⟩ :=
    terminal_supercritical_bounds (S := S) (cr := cr) (Cr := Cr) (α₀ := α₀) (C_fr := C_fr) hS hCfr
  obtain ⟨C_E, C_src, C_norm, C_be, C_K, hCE_pos, hCsrc_pos, hCnorm_pos, hCbe_pos, hCK_nn, hmixed⟩ :=
    pair_adiabatic_mixed (cr := cr) hS hCr
  obtain ⟨C_E_f, C_src_f, hCEf_pos, hCsrcf_pos, hfwd_ad⟩ :=
    pair_adiabatic_forward_bound (cr := cr) hS hCr
  obtain ⟨C_E_d, hCEd_pos, hderiv_ad⟩ := pair_adiabatic_energy_derivs (cr := cr) hS hCr
  obtain ⟨c_z, C_z, hcz_pos, hCz_pos, hz_bds⟩ := crit_z_norm_bounds hS
  -- Unify `C_E_max := max C_E (max C_E_f C_E_d)` so `100 * ℰ ≤ σ` holds for all three!
  set C_E_max : ℝ := max C_E (max C_E_f C_E_d)
  have hCEmax_pos : 0 < C_E_max := lt_of_lt_of_le hCE_pos (le_max_left _ _)
  refine ⟨C_E_max, hCEmax_pos, fun C_0 C_Tc C_int C_post hC0 hCTc hCint => ?_⟩
  obtain ⟨C_st, L_st, hCst_pos, hLst1, hstab⟩ :=
    pair_stable_subinterval_bound (S := S) (cr := cr) (Cr := Cr) (α₀ := α₀) (C_fr := C_fr) hS hCr hCfr C_int hCint
  obtain ⟨C_cr, L_cr, hCcr_pos, hLcr1, hcross⟩ :=
    pair_crossing_subinterval_bound (S := S) (cr := cr) (Cr := Cr) (α₀ := α₀) (C_fr := C_fr) hS hcr hCr C_0 C_Tc hC0 hCTc
  -- Exponents for `∫ ℰ ≤ E_exp * log Q`, `exp (4 * ∫ ℰ) ≤ Q ^ (4 * E_exp)`, etc.
  set A_z : ℝ := 5000
  set E_exp : ℝ := C_E_max * ((1 + 2 * C_K) * C_fr + 4 * A_z)
  have hEexp_nn : 0 ≤ E_exp := by positivity
  set δ_use : ℝ := min (deltaThresh S c) 1
  have hδuse_pos : 0 < δ_use := lt_min (deltaThresh_pos hS) zero_lt_one
  set C_mix : ℝ := 4 * E_exp + 3800
  set C_post_Q : ℝ := C_mix + 2 * E_exp + 3800
  set C_4 : ℝ := max (C_last + 200) (C_st + C_cr + C_post_Q + 100)
  have hC4_pos : 0 < C_4 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  -- Large-`L` thresholds
  set K_big : ℝ := max (100 * (C_src + C_src_f + 1) * (C_norm + 1) * (1 / √δ_use + 1) *
      (exp C_post + 1) * (1 / c_z + C_z + 1))
    (max (4 * (2 * α₀ / S.lamC + 1)) (100 * C_E_max * (1 + C_K + C_be) * (2 / S.lamC + 1) + 1))
  have hKbig_pos : 0 < K_big := by
    have : 0 < 4 * (2 * α₀ / S.lamC + 1) := by positivity
    exact lt_of_lt_of_le this ((le_max_left _ _).trans (le_max_right _ _))
  set L_exp_α : ℝ := max (exp (4 / α₀ + 1)) ((64 / α₀) ^ 2)
  set L₀ : ℝ := max (max (max L_p L_st) (max L_cr (max L_sub L_last)))
    (max (max (K_big + 2) L_exp_α)
      (max (exp (|(C_last + 13 : ℝ)| + |log (log 2 / (2 * α₀ / S.lamC + 1))| + 1))
        (exp (|(C_last + 12 : ℝ)| + |log (S.lamC / (16 * (100 * C_E_max * (1 + C_K + C_be) + 1)))| + 1))))
  have hL0_ge1 : 1 ≤ L₀ :=
    hLp1.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨C_4, L₀, hC4_pos, hL0_ge1, fun D hL {k s_ε s_m s_p T_c} hk_lo hk_hi => ?_⟩
  dsimp only
  intro hs0ε hsεm hsmp hsps' hsmb hTc hε_lo hε_hi hΔ_st hint_st hΔ_cr hTc_cr hΔ_neg hdom hpost hsup_sp
  have hQpos : 0 < D.Q := D.Q_pos
  have hLpos : 0 < D.L := D.L_pos
  have hQ_ge1 : 1 ≤ D.Q := D.Q_ge_one
  have hk : 0 < k := lt_of_lt_of_le (rpow_pos_of_pos hQpos _) hk_lo
  have hL_p : L_p ≤ D.L := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL
  have hL_st : L_st ≤ D.L := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL
  have hL_cr : L_cr ≤ D.L := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hL
  have hL_sub : L_sub ≤ D.L := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hL
  have hL_last : L_last ≤ D.L := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hL
  have hL_Kbig : K_big + 2 ≤ D.L := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL
  have hL_α : L_exp_α ≤ D.L := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL
  obtain ⟨hQ_ge2, hlogQ_ge1, hpar⟩ := hpm D hL_p hk_lo hk_hi
  set κ_f := k * D.lamf
  set s' := if S.sigma κ_f 0 < D.h then D.s_b else D.s_e
  set ε := C_0 * T_c ^ (-2 / 3 : ℝ)
  have hε_pos : 0 < ε := lt_of_lt_of_le (rpow_pos_of_pos hQpos _) hε_lo
  have hs'_le_se : s' ≤ D.s_e := by dsimp [s']; split_ifs; exact (D.sb_lt_se hS).le; exact le_rfl
  have hs0_lt_sm : D.s₀ < s_m := hs0ε.trans hsεm
  have hsp_le_se : s_p ≤ D.s_e := hsps'.trans hs'_le_se
  have hKbig_le_Q : K_big ≤ D.Q := by
    -- `K_big + 2 ≤ D.L ≤ exp ((log D.L)^2) = D.Q` since `2 ≤ log D.L` (from `log Q ≥ 1` & `L ≥ K_big + 2 ≥ 2`)!
    have hL2 : 2 ≤ D.L := by linarith [hKbig_pos]
    have hL_le_Q : D.L ≤ D.Q := by
      rw [D.hQ_eq]
      have hlogL : 1 ≤ log D.L := by
        have h1 : exp 1 ≤ D.L := by
          have : 1 ≤ 4 / α₀ + 1 := by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hα₀]
          exact (exp_le_exp.2 this).trans ((le_max_left _ _).trans hL_α)
        calc (1 : ℝ) = log (exp 1) := (log_exp 1).symm
          _ ≤ log D.L := log_le_log (exp_pos 1) h1
      calc D.L = exp (log D.L) := (exp_log hLpos).symm
        _ ≤ exp (log D.L ^ 2) := exp_le_exp.2 (by nlinarith)
    linarith
  -- Extract all `K_big` component bounds once cleanly (no heavy `nlinarith`!)
  have hKbig_comp : 1 / c_z ≤ D.Q ∧ C_z ≤ D.Q ∧ C_norm ≤ D.Q ∧ max C_src C_src_f ≤ D.Q ∧
      exp C_post ≤ D.Q ∧ 2 * C_norm ≤ D.L ∧ 10 ≤ D.Q := by
    have ha1 : (1 : ℝ) ≤ 100 := by norm_num
    have ha2 : (1 : ℝ) ≤ C_src + C_src_f + 1 := by linarith
    have ha3 : (1 : ℝ) ≤ C_norm + 1 := by linarith
    have ha4 : (1 : ℝ) ≤ 1 / √δ_use + 1 := by linarith [one_div_pos.2 (sqrt_pos.2 hδuse_pos)]
    have ha5 : (1 : ℝ) ≤ exp C_post + 1 := by linarith [exp_pos C_post]
    have ha6 : (1 : ℝ) ≤ 1 / c_z + C_z + 1 := by linarith [one_div_pos.2 hcz_pos]
    have hK1 : 100 * (C_src + C_src_f + 1) * (C_norm + 1) * (1 / √δ_use + 1) *
        (exp C_post + 1) * (1 / c_z + C_z + 1) ≤ K_big := le_max_left _ _
    have hmul : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → 1 ≤ a * b := fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb
    have h12 : 1 ≤ 100 * (C_src + C_src_f + 1) := hmul _ _ ha1 ha2
    have h123 : 1 ≤ 100 * (C_src + C_src_f + 1) * (C_norm + 1) := hmul _ _ h12 ha3
    have h1234 : 1 ≤ 100 * (C_src + C_src_f + 1) * (C_norm + 1) * (1 / √δ_use + 1) := hmul _ _ h123 ha4
    have h12345 : 1 ≤ 100 * (C_src + C_src_f + 1) * (C_norm + 1) * (1 / √δ_use + 1) * (exp C_post + 1) := hmul _ _ h1234 ha5
    have hA6_le : 1 / c_z + C_z + 1 ≤ K_big :=
      (le_mul_of_one_le_left (by positivity) h12345).trans hK1
    have hA5_le : exp C_post + 1 ≤ K_big := by
      have h1 : exp C_post + 1 ≤ (100 * (C_src + C_src_f + 1) * (C_norm + 1) * (1 / √δ_use + 1)) * (exp C_post + 1) :=
        le_mul_of_one_le_left (by positivity) h1234
      exact (h1.trans (le_mul_of_one_le_right (by positivity) ha6)).trans hK1
    have hA3_le : 100 * (C_norm + 1) ≤ K_big := by
      have h1 : 100 * (C_norm + 1) ≤ 100 * (C_src + C_src_f + 1) * (C_norm + 1) := by
        have := le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 100) ha2
        exact mul_le_mul_of_nonneg_right this (by positivity)
      have h2 := h1.trans (le_mul_of_one_le_right (by positivity) ha4)
      have h3 := h2.trans (le_mul_of_one_le_right (by positivity) ha5)
      exact (h3.trans (le_mul_of_one_le_right (by positivity) ha6)).trans hK1
    have hA2_le : C_src + C_src_f + 1 ≤ K_big := by
      have h1 : C_src + C_src_f + 1 ≤ 100 * (C_src + C_src_f + 1) := le_mul_of_one_le_left (by positivity) ha1
      have h2 := h1.trans (le_mul_of_one_le_right (by positivity) ha3)
      have h3 := h2.trans (le_mul_of_one_le_right (by positivity) ha4)
      have h4 := h3.trans (le_mul_of_one_le_right (by positivity) ha5)
      exact (h4.trans (le_mul_of_one_le_right (by positivity) ha6)).trans hK1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((by linarith : 1 / c_z ≤ 1 / c_z + C_z + 1).trans hA6_le).trans hKbig_le_Q
    · exact ((by linarith [one_div_pos.2 hcz_pos] : C_z ≤ 1 / c_z + C_z + 1).trans hA6_le).trans hKbig_le_Q
    · exact ((by linarith : C_norm ≤ 100 * (C_norm + 1)).trans hA3_le).trans hKbig_le_Q
    · exact ((max_le (by linarith) (by linarith) : max C_src C_src_f ≤ C_src + C_src_f + 1).trans hA2_le).trans hKbig_le_Q
    · exact ((by linarith : exp C_post ≤ exp C_post + 1).trans hA5_le).trans hKbig_le_Q
    · have : 2 * C_norm ≤ K_big := (by linarith : 2 * C_norm ≤ 100 * (C_norm + 1)).trans hA3_le
      linarith [hL_Kbig]
    · exact ((by linarith : 10 ≤ 100 * (C_norm + 1)).trans hA3_le).trans hKbig_le_Q
  have hQ_add1 : ∀ a : ℝ, 0 ≤ a → D.Q ^ a + 1 ≤ D.Q ^ (a + 1) := fun a ha => by
    have h1 : 1 ≤ D.Q ^ a := one_le_rpow hQ_ge1 ha
    calc D.Q ^ a + 1 ≤ D.Q ^ a + D.Q ^ a := by linarith
      _ = D.Q ^ a * 2 := by ring
      _ ≤ D.Q ^ a * D.Q := mul_le_mul_of_nonneg_left hQ_ge2 (rpow_nonneg hQpos.le _)
      _ = D.Q ^ (a + 1) := by rw [rpow_add hQpos, rpow_one]
  have hQ_mul2 : ∀ a : ℝ, 2 * D.Q ^ a ≤ D.Q ^ (a + 1) := fun a => by
    calc 2 * D.Q ^ a ≤ D.Q * D.Q ^ a := mul_le_mul_of_nonneg_right hQ_ge2 (rpow_nonneg hQpos.le _)
      _ = D.Q ^ a * D.Q := mul_comm _ _
      _ = D.Q ^ (a + 1) := by rw [rpow_add hQpos, rpow_one]
  have hL_ge2 : 2 ≤ D.L := by linarith [hKbig_pos, hL_Kbig]
  have hL_add1 : ∀ a : ℝ, 0 ≤ a → 1 + D.L ^ a ≤ D.L ^ (a + 1) := fun a ha => by
    have h1 : 1 ≤ D.L ^ a := one_le_rpow D.hL_ge ha
    calc 1 + D.L ^ a ≤ D.L ^ a + D.L ^ a := by linarith
      _ = D.L ^ a * 2 := by ring
      _ ≤ D.L ^ a * D.L := mul_le_mul_of_nonneg_left hL_ge2 (rpow_nonneg hLpos.le _)
      _ = D.L ^ (a + 1) := by rw [rpow_add hLpos, rpow_one]
  -- Construct `M` on `[D.s₀, D.s_e]` and `M_mp` on `[s_m, s_p]`
  let M := D.toSmoothMode hk le_rfl (D.s0_lt_se hS) le_rfl
  let M_mp := D.toSmoothMode hk hs0_lt_sm.le hsmp hsp_le_se
  have hsub_mp : Icc s_m s_p ⊆ Icc D.s₀ D.s_e := Icc_subset_Icc hs0_lt_sm.le hsp_le_se
  have hΔ_mp : ∀ t ∈ Icc s_m s_p, S.Delta (M_mp.κ t) (M_mp.B t) < 0 := fun t ht =>
    lt_of_le_of_lt (hΔ_neg t ⟨ht.1, ht.2.trans hsps'⟩) (neg_lt_zero.2 hε_pos)
  obtain ⟨hcost_mp, hint_ℰ_mp, hnorm_mp, hmix_mp⟩ := hmixed hsmp.le M_mp hΔ_mp
  -- Check `100 * ℰ ≤ critSigma` on `[s_m, s_p]`
  have hdom_mp : ∀ t ∈ Icc s_m s_p,
      100 * (C_E * (M_mp.η t + critBe hS M_mp t + critBo hS M_mp t)) ≤ critSigma S M_mp t := fun t ht => by
    have h1 := hdom t ht
    have hbe_eq : critBe hS M_mp t = critBe hS M t := by
      simp only [critBe, opBe, critQExt, M_mp.κExt_eq ht, M.κExt_eq (hsub_mp ht),
        M_mp.BExt_eq ht, M.BExt_eq (hsub_mp ht)]; rfl
    have hbo_eq : critBo hS M_mp t = critBo hS M t := by
      simp only [critBo, opBo, critPExt, M_mp.κExt_eq ht, M.κExt_eq (hsub_mp ht),
        M_mp.BExt_eq ht, M.BExt_eq (hsub_mp ht)]; rfl
    have hbe_nn := (hcost_mp t ht).1
    have hbo_nn := (hcost_mp t ht).2.2.1
    have hsum_nn : 0 ≤ M_mp.η t + critBe hS M_mp t + critBo hS M_mp t :=
      add_nonneg (add_nonneg (M_mp.η_pos t ht).le hbe_nn) hbo_nn
    have hCE_le : C_E ≤ C_E_max := le_max_left _ _
    have hsig_eq : critSigma S M_mp t = k * D.lam t * S.zOf (k * D.lam t) (D.B t) := rfl
    rw [hsig_eq]
    have h2 : 100 * (C_E * (M_mp.η t + critBe hS M_mp t + critBo hS M_mp t)) ≤
        100 * (C_E_max * (D.eta t + critBe hS M t + critBo hS M t)) := by
      rw [← hbe_eq, ← hbo_eq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCE_le hsum_nn) (by norm_num)
    exact h2.trans h1
  -- Check `z` bounds at `s_m` and `s_p` (`Q^{-5000} ≤ z(s_m)`, `z(s_p) ≤ Q^{5000}`) for `∫ ℰ ≤ E_exp * log Q`!
  have hz_sm_lo : D.Q ^ (-A_z) ≤ critZExt S M_mp s_m := by
    have hsm_mp : s_m ∈ Icc s_m s_p := left_mem_Icc.2 hsmp.le
    unfold critZExt; rw [M_mp.κExt_eq hsm_mp, M_mp.BExt_eq hsm_mp]
    have hzb := (hz_bds (M_mp.κ_pos s_m hsm_mp) (M_mp.B_pos s_m hsm_mp).le (hΔ_mp s_m hsm_mp)).2.2.1
    have hκ_ge : D.Q ^ (-3011 : ℝ) ≤ min 1 (M_mp.κ s_m) :=
      le_min ((rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)).trans_eq (rpow_zero _))
        (hpar s_m (hsub_mp hsm_mp)).1
    have hΔ_ge : D.Q ^ (-3 : ℝ) ≤ min 1 |S.Delta (M_mp.κ s_m) (M_mp.B s_m)| := by
      refine le_min ((rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)).trans_eq (rpow_zero _)) ?_
      rw [abs_of_neg (hΔ_mp s_m hsm_mp)]
      have hΔm : S.Delta (M_mp.κ s_m) (M_mp.B s_m) ≤ -ε := hΔ_neg s_m ⟨le_rfl, hsmp.le.trans hsps'⟩
      linarith [hΔm, hε_lo]
    have hsq_Δ : D.Q ^ (-1.5 : ℝ) ≤ √(min 1 |S.Delta (M_mp.κ s_m) (M_mp.B s_m)|) := by
      have hsq := sqrt_le_sqrt hΔ_ge
      rwa [sqrt_eq_rpow, ← rpow_mul hQpos.le, show (-3 : ℝ) * (1 / 2 : ℝ) = -1.5 by norm_num] at hsq
    have hcz_ge : D.Q ^ (-1 : ℝ) ≤ c_z := by
      rw [rpow_neg_one, inv_le_comm₀ hQpos hcz_pos]; simpa [one_div] using hKbig_comp.1
    calc D.Q ^ (-A_z) ≤ D.Q ^ (-3013.5 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by dsimp [A_z]; norm_num)
      _ = D.Q ^ (-1 : ℝ) * D.Q ^ (-3011 : ℝ) * D.Q ^ (-1.5 : ℝ) := by
          rw [← rpow_add hQpos, ← rpow_add hQpos]; congr 1; norm_num
      _ ≤ c_z * min 1 (M_mp.κ s_m) * √(min 1 |S.Delta (M_mp.κ s_m) (M_mp.B s_m)|) :=
          mul_le_mul (mul_le_mul hcz_ge hκ_ge (rpow_nonneg hQpos.le _) hcz_pos.le)
            hsq_Δ (rpow_nonneg hQpos.le _) (mul_nonneg hcz_pos.le (le_min zero_le_one (M_mp.κ_pos s_m hsm_mp).le))
      _ ≤ S.zOf (M_mp.κ s_m) (M_mp.B s_m) := hzb
  have hz_sp_hi : critZExt S M_mp s_p ≤ D.Q ^ A_z := by
    have hsp_mp : s_p ∈ Icc s_m s_p := right_mem_Icc.2 hsmp.le
    unfold critZExt; rw [M_mp.κExt_eq hsp_mp, M_mp.BExt_eq hsp_mp]
    have hzb := (hz_bds (M_mp.κ_pos s_p hsp_mp) (M_mp.B_pos s_p hsp_mp).le (hΔ_mp s_p hsp_mp)).2.2.2.1
    have hpar_p := hpar s_p (hsub_mp hsp_mp)
    calc S.zOf (M_mp.κ s_p) (M_mp.B s_p) ≤ C_z * (1 + M_mp.B s_p) * ellRaw (M_mp.κ s_p) := hzb
      _ ≤ D.Q * D.Q ^ 1500 * D.Q :=
          mul_le_mul (mul_le_mul hKbig_comp.2.1 hpar_p.2.2.2.2 (by linarith [M_mp.B_pos s_p hsp_mp]) hQpos.le)
            hpar_p.2.2.2.1 (ellRaw_pos _).le (by positivity)
      _ = D.Q ^ (1502 : ℝ) := by rw [show D.Q * D.Q ^ 1500 * D.Q = D.Q ^ (1502 : ℕ) by ring, ← rpow_natCast]; norm_num
      _ ≤ D.Q ^ A_z := rpow_le_rpow_of_exponent_le hQ_ge1 (by dsimp [A_z]; norm_num)
  have hη_mp_le : ∫ t in s_m..s_p, M_mp.η t ≤ C_fr * log D.Q := by
    have h1 : 0 ≤ ∫ t in D.s₀..s_m, D.eta t :=
      intervalIntegral.integral_nonneg hs0_lt_sm.le fun t ht => (D.eta_pos ⟨ht.1, ht.2.trans (hsmp.le.trans hsp_le_se)⟩).le
    have h2 : 0 ≤ ∫ t in s_p..D.s_e, D.eta t :=
      intervalIntegral.integral_nonneg hsp_le_se fun t ht => (D.eta_pos ⟨(hs0_lt_sm.le.trans hsmp.le).trans ht.1, ht.2⟩).le
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals
      ((D.heta_cont.mono (Icc_subset_Icc le_rfl (hsmp.le.trans hsp_le_se))).intervalIntegrable_of_Icc (μ := volume) hs0_lt_sm.le)
      ((D.heta_cont.mono hsub_mp).intervalIntegrable_of_Icc (μ := volume) hsmp.le)
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals
      ((D.heta_cont.mono (Icc_subset_Icc le_rfl hsp_le_se)).intervalIntegrable_of_Icc (μ := volume) (hs0_lt_sm.le.trans hsmp.le))
      ((D.heta_cont.mono (Icc_subset_Icc (hs0_lt_sm.le.trans hsmp.le) le_rfl)).intervalIntegrable_of_Icc (μ := volume) hsp_le_se)
    change ∫ t in s_m..s_p, D.eta t ≤ C_fr * log D.Q
    linarith [D.hint_eta]
  have hint_ℰ_bd : ∫ t in s_m..s_p, C_E * (M_mp.η t + critBe hS M_mp t + critBo hS M_mp t) ≤ E_exp * log D.Q := by
    have hAz_nn : (0 : ℝ) ≤ A_z := by dsimp [A_z]; norm_num
    have h1 := hint_ℰ_mp hQ_ge1 hAz_nn hz_sm_lo hz_sp_hi
    have h2 : C_E * ((1 + 2 * C_K) * (∫ t in s_m..s_p, M_mp.η t) + 4 * A_z * log D.Q) ≤
        C_E_max * ((1 + 2 * C_K) * (C_fr * log D.Q) + 4 * A_z * log D.Q) := by
      have ha : (1 + 2 * C_K) * (∫ t in s_m..s_p, M_mp.η t) ≤ (1 + 2 * C_K) * (C_fr * log D.Q) :=
        mul_le_mul_of_nonneg_left hη_mp_le (by positivity)
      have hnn : 0 ≤ (1 + 2 * C_K) * (∫ t in s_m..s_p, M_mp.η t) + 4 * A_z * log D.Q := by
        have hη_nn : 0 ≤ ∫ t in s_m..s_p, M_mp.η t :=
          intervalIntegral.integral_nonneg hsmp.le fun t ht => (M_mp.η_pos t ht).le
        have h1K : 0 ≤ 1 + 2 * C_K := by positivity
        exact add_nonneg (mul_nonneg h1K hη_nn)
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hAz_nn) (log_nonneg hQ_ge1))
      have hCE_le' : C_E ≤ C_E_max := le_max_left _ _
      exact mul_le_mul hCE_le' (add_le_add ha le_rfl) hnn hCEmax_pos.le
    calc _ ≤ C_E_max * ((1 + 2 * C_K) * (C_fr * log D.Q) + 4 * A_z * log D.Q) := h1.trans h2
      _ = E_exp * log D.Q := by dsimp [E_exp]; ring
  -- Define `vSol g b` and `c_anc g b` for ANY `g, b` via `Classical.choose` on `hmix_mp` + `pair_ode_solve_global`!
  -- Effective `b`: `0` when subcritical (`σ_f < h`), `b` when supercritical (`h ≤ σ_f`).
  let bEff : ℝ → ℝ := fun b => if S.sigma κ_f 0 < D.h then 0 else b
  have hbEff_lin : ∀ b₁ b₂ t : ℝ, bEff (b₁ + t * b₂) = bEff b₁ + t * bEff b₂ := fun b₁ b₂ t => by
    dsimp [bEff]; split_ifs <;> ring
  have hbuild : ∀ (g : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) (b : ℝ),
      ContinuousOn g (Icc D.s₀ D.s_e) →
      ∃ (v : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) (c_m : ℝ),
        (∀ s ∈ Icc D.s₀ D.s_e, HasDerivWithinAt v
          (pairOp (M.κ s) (opDExt hS M s) (opKExt hS M s) (v s) + g s) (Icc D.s₀ D.s_e) s) ∧
        v s_m = c_m • (qOfL2 hS (k * D.lam s_m) (D.B s_m), pOfL2 hS (k * D.lam s_m) (D.B s_m)) ∧
        adiabUp hS M_mp s_p (v s_p) = bEff b ∧
        -- Uniqueness on ALL of `[D.s₀, D.s_e]`!
        (∀ (w : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) (c_w : ℝ),
          w s_m = c_w • (qOfL2 hS (k * D.lam s_m) (D.B s_m), pOfL2 hS (k * D.lam s_m) (D.B s_m)) →
          adiabUp hS M_mp s_p (w s_p) = bEff b →
          (∀ s ∈ Icc D.s₀ D.s_e, HasDerivWithinAt w
            (pairOp (M.κ s) (opDExt hS M s) (opKExt hS M s) (w s) + g s) (Icc D.s₀ D.s_e) s) →
          c_w = c_m ∧ ∀ s ∈ Icc D.s₀ D.s_e, w s = v s) ∧
        -- Bounds from `hmix_mp` on `[s_m, s_p]`
        (∀ s ∈ Icc s_m s_p,
          |adiabUp hS M_mp s (v s)| + √(adiabEY hS M_mp s (v s)) ≤
            10 * exp (4 * ∫ w in s_m..s_p, C_E * (M_mp.η w + critBe hS M_mp w + critBo hS M_mp w)) *
              (|bEff b| + ∫ w in s_m..s_p, C_src * √((1 + M_mp.B w) * ellRaw (M_mp.κ w)) * ‖g w‖)) ∧
        (∀ {wt : ℝ → ℝ} {s_b' h' δ' : ℝ},
          s_m ≤ s_b' → s_b' ≤ s_p → 0 ≤ h' → 0 ≤ δ' → (s_p - s_b') * δ' ≤ log 2 →
          0 < wt s_b' → (∀ t ∈ Icc s_m s_b', wt t = wt s_b') →
          (∀ t ∈ Icc s_b' s_p, wt t = wt s_b' * exp (h' * (t - s_b'))) →
          (∀ t ∈ Icc s_b' s_p, h' - δ' ≤ critSigma S M_mp t) →
          ∀ s ∈ Icc s_m s_p,
            (|adiabUp hS M_mp s (v s)| + √(adiabEY hS M_mp s (v s))) / wt s ≤
              10 * exp (4 * ∫ w in s_m..s_p, C_E * (M_mp.η w + critBe hS M_mp w + critBo hS M_mp w)) *
                (|bEff b| / wt s_p + ∫ w in s_m..s_p, C_src * √((1 + M_mp.B w) * ellRaw (M_mp.κ w)) * ‖g w‖ / wt w)) ∧
        ((∀ t ∈ Icc s_m s_p, g t = 0) →
          ∀ {s_b' h' ε₀ : ℝ}, s_b' ∈ Icc s_m s_p → 0 < h' → 0 ≤ ε₀ →
            (∀ t ∈ Icc s_b' s_p, h' / 2 ≤ critSigma S M_mp t ∧
              C_E * (M_mp.η t + critBe hS M_mp t + critBo hS M_mp t) ≤ ε₀) →
            ∀ s ∈ Icc s_b' s_p,
              √(adiabEY hS M_mp s (v s)) ≤
                |adiabUp hS M_mp s (v s)| * ((1 / 10) * exp (-(h' / 2) * (s - s_b')) + 4 * ε₀ / h') ∧
              ∃ r_s : ℝ, 0 < r_s ∧ adiabUp hS M_mp s (v s) = bEff b * r_s ∧
                |(-log r_s) - ∫ w in s..s_p, critSigma S M_mp w| ≤
                  ∫ w in s..s_p, C_E * (M_mp.η w + critBe hS M_mp w + critBo hS M_mp w)) := by
    intro g b hg
    obtain ⟨v_mp, _, ⟨c_m, hcm_eq⟩, hup_sp, hvmp_d, hvmp_uniq, hvmp_unw, hvmp_wt, hvmp_hom⟩ :=
      hmix_mp hdom_mp g (bEff b) (hg.mono hsub_mp)
    have hsm_mp : s_m ∈ Icc s_m s_p := left_mem_Icc.2 hsmp.le
    have hqP_sm : (critQExt hS M_mp s_m, critPExt hS M_mp s_m) =
        (qOfL2 hS (k * D.lam s_m) (D.B s_m), pOfL2 hS (k * D.lam s_m) (D.B s_m)) := by
      unfold critQExt critPExt; rw [M_mp.κExt_eq hsm_mp, M_mp.BExt_eq hsm_mp]; rfl
    rw [hqP_sm] at hcm_eq
    have hsm_I : s_m ∈ Icc D.s₀ D.s_e := ⟨hs0_lt_sm.le, hsmp.le.trans hsp_le_se⟩
    obtain ⟨v, _, hv_sm, hv_d, hv_uniq⟩ := pair_ode_solve_global hS M hsm_I hg (v_mp s_m)
    -- `v` agrees with `v_mp` on `Icc s_m s_p`!
    have hv_eq_mp : ∀ t ∈ Icc s_m s_p, v t = v_mp t := by
      have hA_eq : ∀ t ∈ Icc s_m s_p,
          pairOp (M_mp.κ t) (opDExt hS M_mp t) (opKExt hS M_mp t) =
          pairOp (M.κ t) (opDExt hS M t) (opKExt hS M t) := fun t ht => by
        rw [opDExt_eq hS M_mp ht, opKExt_eq hS M_mp ht, opDExt_eq hS M (hsub_mp ht), opKExt_eq hS M (hsub_mp ht)]
        rfl
      have hv_d_mp : ∀ t ∈ Icc s_m s_p, HasDerivWithinAt v
          (pairOp (M_mp.κ t) (opDExt hS M_mp t) (opKExt hS M_mp t) (v t) + g t) (Icc s_m s_p) t := fun t ht => by
        rw [hA_eq t ht]; exact (hv_d t (hsub_mp ht)).mono hsub_mp
      obtain ⟨_, _, _, _, hvmp_uniq_ivp⟩ := pair_ode_solve_global hS M_mp hsm_mp (hg.mono hsub_mp) (v_mp s_m)
      have h1 := hvmp_uniq_ivp v hv_sm hv_d_mp
      have h2 := hvmp_uniq_ivp v_mp rfl hvmp_d
      intro t ht; rw [h1 t ht, h2 t ht]
    have hv_sm_eq : v s_m = c_m • (qOfL2 hS (k * D.lam s_m) (D.B s_m), pOfL2 hS (k * D.lam s_m) (D.B s_m)) := by
      rw [hv_sm, hcm_eq]
    have hv_sp_eq : adiabUp hS M_mp s_p (v s_p) = bEff b := by
      rw [hv_eq_mp s_p (right_mem_Icc.2 hsmp.le), hup_sp]
    refine ⟨v, c_m, hv_d, hv_sm_eq, hv_sp_eq, ?_, ?_, ?_, ?_⟩
    · -- Uniqueness on `[D.s₀, D.s_e]`
      intro w c_w hw_sm hw_sp hw_d
      have hA_eq : ∀ t ∈ Icc s_m s_p,
          pairOp (M_mp.κ t) (opDExt hS M_mp t) (opKExt hS M_mp t) =
          pairOp (M.κ t) (opDExt hS M t) (opKExt hS M t) := fun t ht => by
        rw [opDExt_eq hS M_mp ht, opKExt_eq hS M_mp ht, opDExt_eq hS M (hsub_mp ht), opKExt_eq hS M (hsub_mp ht)]
        rfl
      have hw_mp : ∀ t ∈ Icc s_m s_p, w t = v_mp t :=
        hvmp_uniq w ⟨c_w, by rw [hqP_sm]; exact hw_sm⟩ hw_sp
          (fun t ht => by rw [hA_eq t ht]; exact (hw_d t (hsub_mp ht)).mono hsub_mp)
      have hsm_eq : w s_m = v_mp s_m := hw_mp s_m hsm_mp
      have hcw_eq : c_w = c_m := by
        have h1 : c_w • (qOfL2 hS (k * D.lam s_m) (D.B s_m), pOfL2 hS (k * D.lam s_m) (D.B s_m)) =
            c_m • (qOfL2 hS (k * D.lam s_m) (D.B s_m), pOfL2 hS (k * D.lam s_m) (D.B s_m)) := by
          rw [← hw_sm, hsm_eq, hcm_eq]
        have hq_ne : qOfL2 hS (k * D.lam s_m) (D.B s_m) ≠ 0 := by
          intro hq0
          have htr := crit_triple_props hS (M_mp.κ_pos s_m hsm_mp) (M_mp.B_pos s_m hsm_mp).le (hΔ_mp s_m hsm_mp)
          have h0 := htr.2.2.2.2.1; change ⟪qOfL2 hS (k * D.lam s_m) (D.B s_m), _⟫ = -1 at h0
          rw [hq0, inner_zero_left] at h0; norm_num at h0
        have h2 := congrArg Prod.fst h1
        change c_w • qOfL2 hS (k * D.lam s_m) (D.B s_m) = c_m • qOfL2 hS (k * D.lam s_m) (D.B s_m) at h2
        exact smul_left_injective ℝ hq_ne h2
      exact ⟨hcw_eq, hv_uniq w hsm_eq hw_d⟩
    · intro s hs; rw [hv_eq_mp s hs]; exact hvmp_unw s hs
    · intro wt s_b' h' δ' h1 h2 h3 h4 h5 h6 h7 h8 h9 s hs
      rw [hv_eq_mp s hs]; exact hvmp_wt h1 h2 h3 h4 h5 h6 h7 h8 h9 s hs
    · intro hg0 s_b' h' ε₀ h1 h2 h3 h4 s hs
      rw [hv_eq_mp s ⟨h1.1.trans hs.1, hs.2⟩]; exact hvmp_hom hg0 h1 h2 h3 h4 s hs
  -- Package `(vSol, c_anc)` using `Classical.choose`
  open Classical in
  let vSol : (ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) → ℝ →
      ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi := fun g b =>
    if hg : ContinuousOn g (Icc D.s₀ D.s_e) then (hbuild g b hg).choose else fun _ => 0
  open Classical in
  let c_anc : (ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) → ℝ → ℝ := fun g b =>
    if hg : ContinuousOn g (Icc D.s₀ D.s_e) then (hbuild g b hg).choose_spec.choose else 0
  have hspec : ∀ g b (hg : ContinuousOn g (Icc D.s₀ D.s_e)),
      vSol g b = (hbuild g b hg).choose ∧ c_anc g b = (hbuild g b hg).choose_spec.choose := fun g b hg => by
    dsimp only [vSol, c_anc]
    rw [dite_eq_left_of_eq_true (eq_true hg), dite_eq_left_of_eq_true (eq_true hg)]
    exact ⟨rfl, rfl⟩
  -- Helper: `C_norm / (min 1 (M_mp.κ t) * √((1 + M_mp.B t) * min 1 |Δ|)) ≤ Q ^ 3014` on `Icc s_m s'`
  have hnorm_fac_Q : ∀ t ∈ Icc s_m s',
      C_norm / (min 1 (k * D.lam t) * √((1 + D.B t) * min 1 |S.Delta (k * D.lam t) (D.B t)|)) ≤ D.Q ^ (3014 : ℝ) := by
    intro t ht
    have ht_all : t ∈ Icc D.s₀ D.s_e := ⟨hs0_lt_sm.le.trans ht.1, ht.2.trans hs'_le_se⟩
    have hκ_ge : D.Q ^ (-3011 : ℝ) ≤ min 1 (k * D.lam t) :=
      le_min ((rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)).trans_eq (rpow_zero _)) (hpar t ht_all).1
    have hΔ_t : S.Delta (k * D.lam t) (D.B t) < 0 := lt_of_le_of_lt (hΔ_neg t ht) (neg_lt_zero.2 hε_pos)
    have hΔ_ge : D.Q ^ (-3 : ℝ) ≤ min 1 |S.Delta (k * D.lam t) (D.B t)| :=
      le_min ((rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)).trans_eq (rpow_zero _))
        (by rw [abs_of_neg hΔ_t]; linarith [hΔ_neg t ht])
    have hsq_ge : D.Q ^ (-1.5 : ℝ) ≤ √((1 + D.B t) * min 1 |S.Delta (k * D.lam t) (D.B t)|) := by
      have h1 : D.Q ^ (-3 : ℝ) ≤ (1 + D.B t) * min 1 |S.Delta (k * D.lam t) (D.B t)| :=
        hΔ_ge.trans (le_mul_of_one_le_left (le_min zero_le_one (abs_nonneg _)) (by linarith [D.hB_pos t ht_all]))
      have hsq := sqrt_le_sqrt h1
      rwa [sqrt_eq_rpow, ← rpow_mul hQpos.le, show (-3 : ℝ) * (1 / 2 : ℝ) = -1.5 by norm_num] at hsq
    have hCnorm_le : C_norm ≤ D.Q := hKbig_comp.2.2.1
    have hden_ge : D.Q ^ (-3012.5 : ℝ) ≤
        min 1 (k * D.lam t) * √((1 + D.B t) * min 1 |S.Delta (k * D.lam t) (D.B t)|) := by
      calc D.Q ^ (-3012.5 : ℝ) = D.Q ^ (-3011 : ℝ) * D.Q ^ (-1.5 : ℝ) := by
            rw [← rpow_add hQpos]; congr 1; norm_num
        _ ≤ _ := mul_le_mul hκ_ge hsq_ge (rpow_nonneg hQpos.le _) (le_min zero_le_one (mul_pos hk (D.hlam_pos t ht_all)).le)
    calc C_norm / (min 1 (k * D.lam t) * √((1 + D.B t) * min 1 |S.Delta (k * D.lam t) (D.B t)|))
        ≤ D.Q / D.Q ^ (-3012.5 : ℝ) := div_le_div₀ hQpos.le hCnorm_le (rpow_pos_of_pos hQpos _) hden_ge
      _ = D.Q ^ (3013.5 : ℝ) := by
          rw [div_eq_mul_inv, ← rpow_neg hQpos.le, neg_neg, show D.Q * D.Q ^ (3012.5 : ℝ) =
            D.Q ^ (1 : ℝ) * D.Q ^ (3012.5 : ℝ) by rw [rpow_one], ← rpow_add hQpos]; congr 1; norm_num
      _ ≤ D.Q ^ (3014 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
  -- Helper: `C_src * √((1 + B t) * ellRaw (k * lam t)) ≤ Q ^ 752` and same for `C_src_f`
  have hsrc_fac_Q : ∀ t ∈ Icc D.s₀ D.s_e,
      max C_src C_src_f * √((1 + D.B t) * ellRaw (k * D.lam t)) ≤ D.Q ^ (752 : ℝ) := by
    intro t ht
    have hpar_t := hpar t ht
    have hCs_le : max C_src C_src_f ≤ D.Q := hKbig_comp.2.2.2.1
    have hsq : √((1 + D.B t) * ellRaw (k * D.lam t)) ≤ D.Q ^ (750.5 : ℝ) := by
      have hprod : (1 + D.B t) * ellRaw (k * D.lam t) ≤ D.Q ^ (1501 : ℝ) := by
        calc (1 + D.B t) * ellRaw (k * D.lam t) ≤ D.Q ^ 1500 * D.Q :=
              mul_le_mul hpar_t.2.2.2.2 hpar_t.2.2.2.1 (ellRaw_pos _).le (pow_nonneg hQpos.le _)
          _ = D.Q ^ (1501 : ℕ) := by ring
          _ = D.Q ^ (1501 : ℝ) := (rpow_natCast D.Q 1501).symm
      calc √((1 + D.B t) * ellRaw (k * D.lam t)) ≤ √(D.Q ^ (1501 : ℝ)) := sqrt_le_sqrt hprod
        _ = D.Q ^ (750.5 : ℝ) := by rw [sqrt_eq_rpow, ← rpow_mul hQpos.le]; congr 1; norm_num
    calc max C_src C_src_f * √((1 + D.B t) * ellRaw (k * D.lam t))
        ≤ D.Q * D.Q ^ (750.5 : ℝ) := mul_le_mul hCs_le hsq (sqrt_nonneg _) hQpos.le
      _ = D.Q ^ (751.5 : ℝ) := by
          rw [show D.Q * D.Q ^ (750.5 : ℝ) = D.Q ^ (1 : ℝ) * D.Q ^ (750.5 : ℝ) by rw [rpow_one],
            ← rpow_add hQpos]; congr 1; norm_num
      _ ≤ D.Q ^ (752 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
  refine ⟨vSol, c_anc, ?_, ?_, ?_⟩
  · -- Part 1: Linearity in `(g, b)` via uniqueness in `hbuild`!
    intro g₁ g₂ b₁ b₂ t hg₁ hg₂
    have hg12 : ContinuousOn (fun τ => g₁ τ + t • g₂ τ) (Icc D.s₀ D.s_e) := hg₁.add (hg₂.const_smul t)
    obtain ⟨hv1, hc1⟩ := hspec g₁ b₁ hg₁
    obtain ⟨hv2, hc2⟩ := hspec g₂ b₂ hg₂
    obtain ⟨hv12, hc12⟩ := hspec (fun τ => g₁ τ + t • g₂ τ) (b₁ + t * b₂) hg12
    have hsp1 := (hbuild g₁ b₁ hg₁).choose_spec.choose_spec
    have hsp2 := (hbuild g₂ b₂ hg₂).choose_spec.choose_spec
    have hsp12 := (hbuild (fun τ => g₁ τ + t • g₂ τ) (b₁ + t * b₂) hg12).choose_spec.choose_spec
    rw [← hc1, ← hv1] at hsp1
    rw [← hc2, ← hv2] at hsp2
    rw [← hc12, ← hv12] at hsp12
    have hw_sm : (fun τ => vSol g₁ b₁ τ + t • vSol g₂ b₂ τ) s_m =
        (c_anc g₁ b₁ + t * c_anc g₂ b₂) • (qOfL2 hS (k * D.lam s_m) (D.B s_m), pOfL2 hS (k * D.lam s_m) (D.B s_m)) := by
      dsimp only; rw [hsp1.2.1, hsp2.2.1, add_smul, mul_smul]
    have hw_sp : adiabUp hS M_mp s_p ((fun τ => vSol g₁ b₁ τ + t • vSol g₂ b₂ τ) s_p) = bEff (b₁ + t * b₂) := by
      dsimp only
      rw [adiabUp_add, adiabUp_smul, hsp1.2.2.1, hsp2.2.2.1, hbEff_lin]
    have hw_d : ∀ s ∈ Icc D.s₀ D.s_e, HasDerivWithinAt (fun τ => vSol g₁ b₁ τ + t • vSol g₂ b₂ τ)
        (pairOp (M.κ s) (opDExt hS M s) (opKExt hS M s) (vSol g₁ b₁ s + t • vSol g₂ b₂ s) + (g₁ s + t • g₂ s))
        (Icc D.s₀ D.s_e) s := fun s hs => by
      have hd := (hsp1.1 s hs).add ((hsp2.1 s hs).const_smul t)
      refine hd.congr_deriv ?_
      rw [map_add, map_smul, smul_add]; abel
    obtain ⟨hc_eq, hv_eq⟩ := hsp12.2.2.2.1 (fun τ => vSol g₁ b₁ τ + t • vSol g₂ b₂ τ)
      (c_anc g₁ b₁ + t * c_anc g₂ b₂) hw_sm hw_sp hw_d
    exact ⟨hc_eq.symm, fun s hs => (hv_eq s hs).symm⟩
  · -- Part 2: ODE, anchor value, anchor bound, and weighted `L²` bound on ALL of `[D.s₀, D.s_e]`!
    intro g b hg
    obtain ⟨hv_eq, hc_eq⟩ := hspec g b hg
    have hsp := (hbuild g b hg).choose_spec.choose_spec
    rw [← hc_eq, ← hv_eq] at hsp
    set v := vSol g b
    set c_m := c_anc g b
    have hsm_mp : s_m ∈ Icc s_m s_p := left_mem_Icc.2 hsmp.le
    have hsp_mp : s_p ∈ Icc s_m s_p := right_mem_Icc.2 hsmp.le
    have hgw_cont : ContinuousOn (fun τ => ‖g τ‖ / D.wt τ) (Icc D.s₀ D.s_e) :=
      hg.norm.div D.wt_continuous.continuousOn fun τ _ => (D.wt_pos τ).ne'
    have hgw_nn : 0 ≤ ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ :=
      intervalIntegral.integral_nonneg (D.s0_lt_se hS).le fun τ _ => div_nonneg (norm_nonneg _) (D.wt_pos τ).le
    have hgw_sub : ∀ {a₁ a₂ : ℝ}, D.s₀ ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ D.s_e →
        ∫ τ in a₁..a₂, ‖g τ‖ / D.wt τ ≤ ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ := fun {a₁ a₂} ha1 ha12 ha2 => by
      have h1 : 0 ≤ ∫ τ in D.s₀..a₁, ‖g τ‖ / D.wt τ :=
        intervalIntegral.integral_nonneg ha1 fun τ _ => div_nonneg (norm_nonneg _) (D.wt_pos τ).le
      have h2 : 0 ≤ ∫ τ in a₂..D.s_e, ‖g τ‖ / D.wt τ :=
        intervalIntegral.integral_nonneg ha2 fun τ _ => div_nonneg (norm_nonneg _) (D.wt_pos τ).le
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals
        ((hgw_cont.mono (Icc_subset_Icc le_rfl (ha12.trans ha2))).intervalIntegrable_of_Icc (μ := volume) ha1)
        ((hgw_cont.mono (Icc_subset_Icc ha1 ha2)).intervalIntegrable_of_Icc (μ := volume) ha12)
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals
        ((hgw_cont.mono (Icc_subset_Icc le_rfl ha2)).intervalIntegrable_of_Icc (μ := volume) (ha1.trans ha12))
        ((hgw_cont.mono (Icc_subset_Icc (ha1.trans ha12) le_rfl)).intervalIntegrable_of_Icc (μ := volume) ha2)
      linarith
    have h10exp_Q : 10 * exp (4 * ∫ w in s_m..s_p, C_E * (M_mp.η w + critBe hS M_mp w + critBo hS M_mp w)) ≤
        D.Q ^ (4 * E_exp + 1) := by
      have h10_Q : (10 : ℝ) ≤ D.Q := hKbig_comp.2.2.2.2.2.2
      have hex : exp (4 * ∫ w in s_m..s_p, C_E * (M_mp.η w + critBe hS M_mp w + critBo hS M_mp w)) ≤
          D.Q ^ (4 * E_exp) := by
        rw [rpow_def_of_pos hQpos]
        exact exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left hint_ℰ_bd (by norm_num : (0 : ℝ) ≤ 4)])
      calc 10 * exp _ ≤ D.Q * D.Q ^ (4 * E_exp) := mul_le_mul h10_Q hex (exp_pos _).le hQpos.le
        _ = D.Q ^ (4 * E_exp + 1) := by
            rw [show D.Q * D.Q ^ (4 * E_exp) = D.Q ^ (1 : ℝ) * D.Q ^ (4 * E_exp) by rw [rpow_one],
              ← rpow_add hQpos]; congr 1; ring
    -- Anchor scalar `c_m = adiabUp hS M_mp s_m (v s_m)`!
    have hcm_eq_up : c_m = adiabUp hS M_mp s_m (v s_m) := by
      have hqP_sm : (critQExt hS M_mp s_m, critPExt hS M_mp s_m) =
          (qOfL2 hS (k * D.lam s_m) (D.B s_m), pOfL2 hS (k * D.lam s_m) (D.B s_m)) := by
        unfold critQExt critPExt; rw [M_mp.κExt_eq hsm_mp, M_mp.BExt_eq hsm_mp]; rfl
      have hv_sm' : v s_m = c_m • (critQExt hS M_mp s_m, critPExt hS M_mp s_m) := by rw [hqP_sm]; exact hsp.2.1
      rw [hv_sm', adiabUp_smul]
      have h1 : adiabUp hS M_mp s_m (critQExt hS M_mp s_m, critPExt hS M_mp s_m) = 1 := by
        unfold adiabUp adiabX1 adiabX2
        have htr := crit_triple_props hS (M_mp.κ_pos s_m hsm_mp) (M_mp.B_pos s_m hsm_mp).le (hΔ_mp s_m hsm_mp)
        have hqP' : ⟪critQExt hS M_mp s_m, critPExt hS M_mp s_m⟫ = (critZExt S M_mp s_m)⁻¹ := by
          unfold critQExt critPExt critZExt; rw [M_mp.κExt_eq hsm_mp, M_mp.BExt_eq hsm_mp]
          exact htr.2.2.2.2.2.2.1
        have hz_ne : critZExt S M_mp s_m ≠ 0 := by
          unfold critZExt; rw [M_mp.κExt_eq hsm_mp, M_mp.BExt_eq hsm_mp]; exact htr.1.ne'
        rw [real_inner_comm (critQExt hS M_mp s_m) (critPExt hS M_mp s_m), hqP']
        field_simp [hz_ne]; ring
      rw [h1, mul_one]
    -- Step A: Weighted coordinate bound on `[s_m, s_p]` (uniformly in BOTH subcritical & supercritical!)
    have hcoord_mp : ∀ s ∈ Icc s_m s_p,
        (|adiabUp hS M_mp s (v s)| + √(adiabEY hS M_mp s (v s))) / D.wt s ≤
          D.Q ^ (4 * E_exp + 754) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) := by
      -- Bound `∫_{s_m}^{s_p} C_src * √((1+B) ellRaw κ) * ‖g‖ / wt ≤ Q ^ 752 * ∫_{s₀}^{s_e} ‖g‖ / wt`
      have hsrc_w_int : ∫ w in s_m..s_p, C_src * √((1 + M_mp.B w) * ellRaw (M_mp.κ w)) * ‖g w‖ / D.wt w ≤
          D.Q ^ (752 : ℝ) * ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ := by
        have hell_c : ContinuousOn (fun w => ellRaw (M_mp.κ w)) (Icc s_m s_p) := fun w hw => by
          unfold ellRaw
          have h1 : ContinuousWithinAt (fun x => 1 / M_mp.κ x) (Icc s_m s_p) w :=
            continuousWithinAt_const.div (M_mp.κ_cont w hw) (M_mp.κ_pos w hw).ne'
          exact continuousWithinAt_const.add ((h1.log (one_div_pos.2 (M_mp.κ_pos w hw)).ne').max continuousWithinAt_const)
        have hc1 : ContinuousOn (fun w => C_src * √((1 + M_mp.B w) * ellRaw (M_mp.κ w)) * ‖g w‖ / D.wt w) (Icc s_m s_p) :=
          (((continuousOn_const.mul (((continuousOn_const.add M_mp.B_cont).mul hell_c).sqrt)).mul
            (hg.mono hsub_mp).norm).div D.wt_continuous.continuousOn fun w _ => (D.wt_pos w).ne')
        have hmono := intervalIntegral.integral_mono_on
          (f := fun w => C_src * √((1 + M_mp.B w) * ellRaw (M_mp.κ w)) * ‖g w‖ / D.wt w)
          (g := fun w => D.Q ^ (752 : ℝ) * (‖g w‖ / D.wt w)) hsmp.le
          (hc1.intervalIntegrable_of_Icc (μ := volume) hsmp.le)
          ((continuousOn_const.mul (hgw_cont.mono hsub_mp)).intervalIntegrable_of_Icc (μ := volume) hsmp.le)
          fun w hw => by
            have h1 : C_src * √((1 + M_mp.B w) * ellRaw (M_mp.κ w)) ≤ D.Q ^ (752 : ℝ) :=
              (mul_le_mul_of_nonneg_right (le_max_left C_src C_src_f) (sqrt_nonneg _)).trans (hsrc_fac_Q w (hsub_mp hw))
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_right h1 (div_nonneg (norm_nonneg _) (D.wt_pos w).le)
        rw [intervalIntegral.integral_const_mul] at hmono
        exact hmono.trans (mul_le_mul_of_nonneg_left (hgw_sub hs0_lt_sm.le hsmp.le hsp_le_se) (rpow_nonneg hQpos.le _))
      by_cases hsub_case : S.sigma κ_f 0 < D.h
      · -- Subcritical: `s_p ≤ s' = D.s_b`, `bEff b = 0`, `D.wt` is CONSTANT on `[s_m, s_p]`!
        have hsp_le_sb : s_p ≤ D.s_b := by simpa [s', hsub_case] using hsps'
        have hb0 : bEff b = 0 := by simp [bEff, hsub_case]
        intro s hs
        have h1 := hsp.2.2.2.2.1 s hs
        rw [hb0, abs_zero, zero_add] at h1
        have hwt_s : D.wt s = D.wt D.s_b := D.wt_const_on_Icc_sb hS (hs.2.trans hsp_le_sb)
        rw [hwt_s]
        have h2 := div_le_div_of_nonneg_right h1 (D.wt_pos D.s_b).le
        rw [mul_div_assoc, ← intervalIntegral.integral_div] at h2
        have hcongr : ∫ w in s_m..s_p, C_src * √((1 + M_mp.B w) * ellRaw (M_mp.κ w)) * ‖g w‖ / D.wt D.s_b =
            ∫ w in s_m..s_p, C_src * √((1 + M_mp.B w) * ellRaw (M_mp.κ w)) * ‖g w‖ / D.wt w :=
          intervalIntegral.integral_congr fun w hw => by
            rw [uIcc_of_le hsmp.le] at hw; rw [D.wt_const_on_Icc_sb hS (hw.2.trans hsp_le_sb)]
        rw [hcongr] at h2
        have hnn_rhs : 0 ≤ ∫ w in s_m..s_p, C_src * √((1 + M_mp.B w) * ellRaw (M_mp.κ w)) * ‖g w‖ / D.wt w :=
          intervalIntegral.integral_nonneg hsmp.le fun w _ =>
            div_nonneg (mul_nonneg (mul_nonneg hCsrc_pos.le (sqrt_nonneg _)) (norm_nonneg _)) (D.wt_pos w).le
        calc _ ≤ D.Q ^ (4 * E_exp + 1) * (D.Q ^ (752 : ℝ) * ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) :=
              h2.trans (mul_le_mul h10exp_Q hsrc_w_int hnn_rhs (rpow_nonneg hQpos.le _))
          _ = D.Q ^ (4 * E_exp + 753) * ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ := by
              rw [← mul_assoc, ← rpow_add hQpos]; congr 1; congr 1; ring
          _ ≤ D.Q ^ (4 * E_exp + 754) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) :=
              mul_le_mul (rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith)) (by linarith [abs_nonneg b]) hgw_nn (rpow_nonneg hQpos.le _)
      · -- Supercritical: `D.h ≤ S.sigma κ_f 0`, `s_m < D.s_b`, `s_p = D.s_e`, `D.wt s_p = 1`, use `hsp.2.2.2.2.2.1`!
        push Not at hsub_case
        obtain ⟨hsm_lt_sb, hsp_eq_se⟩ := hsup_sp hsub_case
        obtain ⟨_, _, _, hlast_s⟩ := hlast D hL_last hk hk_hi hsub_case
        set δ_last : ℝ := D.L ^ C_last / D.Q
        have hδ_small : (s_p - D.s_b) * δ_last ≤ log 2 := by
          rw [hsp_eq_se]
          have hlen : D.s_e - D.s_b ≤ (2 * α₀ / S.lamC + 1) * D.L ^ (13 : ℝ) := by
            rw [D.se_sub_sb, D.hh_eq]
            have hdiv : α₀ * D.L / (D.lamf / D.L ^ 12) = α₀ * D.L ^ (13 : ℝ) / D.lamf := by
              rw [show D.L ^ (13 : ℝ) = D.L ^ (13 : ℕ) from rpow_natCast D.L 13]
              field_simp [(D.lamf_pos hS).ne', hLpos.ne']
            rw [hdiv]
            calc α₀ * D.L ^ (13 : ℝ) / D.lamf ≤ α₀ * D.L ^ (13 : ℝ) / (S.lamC / 2) :=
                  div_le_div_of_nonneg_left (by positivity) (half_pos hlc_pos) D.hlamf_lo
              _ = (2 * α₀ / S.lamC) * D.L ^ (13 : ℝ) := by ring
              _ ≤ (2 * α₀ / S.lamC + 1) * D.L ^ (13 : ℝ) := by nlinarith [rpow_pos_of_pos hLpos (13 : ℝ)]
          have hL13 : D.L ^ (C_last + 13) ≤ (log 2 / (2 * α₀ / S.lamC + 1)) * D.Q := by
            rw [D.hQ_eq]
            exact rpow_le_mul_Q (div_pos (log_pos one_lt_two) (by positivity))
              (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _) |>.trans hL)
          calc (D.s_e - D.s_b) * δ_last
              ≤ ((2 * α₀ / S.lamC + 1) * D.L ^ (13 : ℝ)) * (D.L ^ C_last / D.Q) :=
                mul_le_mul_of_nonneg_right hlen (by positivity)
            _ = (2 * α₀ / S.lamC + 1) * (D.L ^ C_last * D.L ^ (13 : ℝ)) / D.Q := by ring
            _ = (2 * α₀ / S.lamC + 1) * D.L ^ (C_last + 13) / D.Q := by rw [← rpow_add hLpos]
            _ ≤ (2 * α₀ / S.lamC + 1) * ((log 2 / (2 * α₀ / S.lamC + 1)) * D.Q) / D.Q :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL13 (by positivity)) hQpos.le
            _ = log 2 := by field_simp [hQpos.ne', (by positivity : (0 : ℝ) < 2 * α₀ / S.lamC + 1).ne']
        have hσ_lo : ∀ t ∈ Icc D.s_b s_p, D.h - δ_last ≤ critSigma S M_mp t := fun t ht => by
          have ht_be : t ∈ Icc D.s_b D.s_e := ⟨ht.1, hsp_eq_se ▸ ht.2⟩
          have ht_mp : t ∈ Icc s_m s_p := ⟨hsm_lt_sb.le.trans ht.1, ht.2⟩
          have hsig_eq : critSigma S M_mp t = k * D.lam t * S.zOf (k * D.lam t) (D.B t) := rfl
          rw [hsig_eq]
          have hdiff := (abs_le.1 (hlast_s t ht_be).2.2.1).1
          linarith
        intro s hs
        have h1 := hsp.2.2.2.2.2.1 (wt := D.wt) (s_b' := D.s_b) (h' := D.h) (δ' := δ_last)
          hsm_lt_sb.le (hsp_eq_se ▸ (D.sb_lt_se hS).le) (D.h_pos hS).le (by positivity) hδ_small
          (D.wt_pos D.s_b) (fun t ht => D.wt_const_on_Icc_sb hS ht.2)
          (fun t ht => D.wt_exp_on_Icc_be hS ht.1) hσ_lo s hs
        have hb_eq : bEff b = b := by simp [bEff, not_lt.2 hsub_case]
        have hwt_sp : D.wt s_p = 1 := by rw [hsp_eq_se, D.wt_se]
        rw [hb_eq, hwt_sp, div_one] at h1
        have hsum_le : |b| + ∫ w in s_m..s_p, C_src * √((1 + M_mp.B w) * ellRaw (M_mp.κ w)) * ‖g w‖ / D.wt w ≤
            D.Q ^ (752 : ℝ) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) := by
          have h1' : |b| ≤ D.Q ^ (752 : ℝ) * |b| := le_mul_of_one_le_left (abs_nonneg _) (one_le_rpow hQ_ge1 (by norm_num))
          linarith
        have hnn_sum : 0 ≤ |b| + ∫ w in s_m..s_p, C_src * √((1 + M_mp.B w) * ellRaw (M_mp.κ w)) * ‖g w‖ / D.wt w :=
          add_nonneg (abs_nonneg _) (intervalIntegral.integral_nonneg hsmp.le fun w _ =>
            div_nonneg (mul_nonneg (mul_nonneg hCsrc_pos.le (sqrt_nonneg _)) (norm_nonneg _)) (D.wt_pos w).le)
        calc _ ≤ D.Q ^ (4 * E_exp + 1) * (D.Q ^ (752 : ℝ) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ)) :=
              h1.trans (mul_le_mul h10exp_Q hsum_le hnn_sum (rpow_nonneg hQpos.le _))
          _ = D.Q ^ (4 * E_exp + 753) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) := by
              rw [← mul_assoc, ← rpow_add hQpos]; congr 1; congr 1; ring
          _ ≤ D.Q ^ (4 * E_exp + 754) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) :=
              mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith))
                (add_nonneg (abs_nonneg _) hgw_nn)
    -- Anchor bound `|c_m| / D.wt s_m` immediately from `hcoord_mp s_m`!
    have hcm_bd : |c_m| / D.wt s_m ≤ D.Q ^ C_4 * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) := by
      have h1 := hcoord_mp s_m hsm_mp
      have h2 : |c_m| / D.wt s_m ≤ (|adiabUp hS M_mp s_m (v s_m)| + √(adiabEY hS M_mp s_m (v s_m))) / D.wt s_m := by
        rw [hcm_eq_up]; exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sqrt_nonneg _)) (D.wt_pos _).le
      have h3 : 4 * E_exp + 754 ≤ C_4 := by
        have : 4 * E_exp + 754 ≤ C_st + C_cr + C_post_Q + 100 := by dsimp [C_post_Q, C_mix]; linarith
        exact this.trans (le_max_right _ _)
      exact (h2.trans h1).trans (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hQ_ge1 h3)
        (add_nonneg (abs_nonneg _) hgw_nn))
    -- Step B: Weighted `‖v s‖ / D.wt s` on `[s_m, s_p]` via `hnorm_mp` + `hnorm_fac_Q` + `hcoord_mp`!
    have hv_mp_bd : ∀ s ∈ Icc s_m s_p,
        ‖v s‖ / D.wt s ≤ D.Q ^ C_mix * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) := fun s hs => by
      have hrec := (hnorm_mp s hs (v s)).2
      have hfac := hnorm_fac_Q s ⟨hs.1, hs.2.trans hsps'⟩
      have h1 : ‖v s‖ / D.wt s ≤ D.Q ^ (3014 : ℝ) * ((|adiabUp hS M_mp s (v s)| + √(adiabEY hS M_mp s (v s))) / D.wt s) := by
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (D.wt_pos s).le
        exact hrec.trans (mul_le_mul_of_nonneg_right hfac (add_nonneg (abs_nonneg _) (sqrt_nonneg _)))
      calc ‖v s‖ / D.wt s
          ≤ D.Q ^ (3014 : ℝ) * (D.Q ^ (4 * E_exp + 754) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ)) :=
            h1.trans (mul_le_mul_of_nonneg_left (hcoord_mp s hs) (rpow_nonneg hQpos.le _))
        _ = D.Q ^ (4 * E_exp + 3768) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) := by
            rw [← mul_assoc, ← rpow_add hQpos]; congr 1; congr 1; ring
        _ ≤ D.Q ^ C_mix * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) :=
            mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hQ_ge1 (by dsimp [C_mix]; linarith))
              (add_nonneg (abs_nonneg _) hgw_nn)
    -- Step C: Backward bound on `[s_ε, s_m]` and `[D.s₀, s_ε]` (where `D.wt` is CONSTANT since `s_m ≤ D.s_b`!)
    have hv_cr_bd : ∀ s ∈ Icc s_ε s_m,
        ‖v s‖ / D.wt s ≤ D.Q ^ (C_cr + C_mix + 1) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) := by
      intro s hs
      have hcr_s := hcross D hL_cr hk_lo hk_hi hs0ε.le hsεm (hsmp.le.trans hsp_le_se)
        (right_mem_Icc.2 hsεm.le) hTc hε_lo hε_hi hΔ_cr hTc_cr hg hsp.1 s hs
      rw [D.wt_const_on_Icc_sb hS (hs.2.trans hsmb)]
      have hdiv := div_le_div_of_nonneg_right hcr_s (D.wt_pos D.s_b).le
      rw [mul_div_assoc, add_div, ← intervalIntegral.integral_div] at hdiv
      have hcongr : ∫ τ in s_ε..s_m, ‖g τ‖ / D.wt D.s_b = ∫ τ in s_ε..s_m, ‖g τ‖ / D.wt τ :=
        intervalIntegral.integral_congr fun τ hτ => by
          rw [uIcc_of_le hsεm.le] at hτ; rw [D.wt_const_on_Icc_sb hS (hτ.2.trans hsmb)]
      rw [hcongr] at hdiv
      have hvm : ‖v s_m‖ / D.wt D.s_b ≤ D.Q ^ C_mix * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) := by
        rw [← D.wt_const_on_Icc_sb hS hsmb]; exact hv_mp_bd s_m hsm_mp
      have hgi := hgw_sub hs0ε.le hsεm.le (hsmp.le.trans hsp_le_se)
      have hsum : ‖v s_m‖ / D.wt D.s_b + ∫ τ in s_ε..s_m, ‖g τ‖ / D.wt τ ≤
          D.Q ^ (C_mix + 1) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) := by
        have h2 : D.Q ^ C_mix + 1 ≤ D.Q ^ (C_mix + 1) := hQ_add1 C_mix (by dsimp [C_mix]; linarith)
        have h3 : ‖v s_m‖ / D.wt D.s_b + ∫ τ in s_ε..s_m, ‖g τ‖ / D.wt τ ≤
            (D.Q ^ C_mix + 1) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) := by
          have : ∫ τ in s_ε..s_m, ‖g τ‖ / D.wt τ ≤ |b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ := by
            linarith [abs_nonneg b]
          linarith
        exact h3.trans (mul_le_mul_of_nonneg_right h2 (add_nonneg (abs_nonneg _) hgw_nn))
      calc ‖v s‖ / D.wt D.s_b
          ≤ D.Q ^ C_cr * (‖v s_m‖ / D.wt D.s_b + ∫ τ in s_ε..s_m, ‖g τ‖ / D.wt τ) := hdiv
        _ ≤ D.Q ^ C_cr * (D.Q ^ (C_mix + 1) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ)) :=
            mul_le_mul_of_nonneg_left hsum (rpow_nonneg hQpos.le _)
        _ = D.Q ^ (C_cr + C_mix + 1) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) := by
            rw [← mul_assoc, ← rpow_add hQpos]; congr 1; congr 1; ring
    have hv_st_bd : ∀ s ∈ Icc D.s₀ s_ε,
        ‖v s‖ / D.wt s ≤ D.Q ^ (C_st + C_cr + C_mix + 2) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) := by
      intro s hs
      set δ_lo : ℝ := min ε 1
      have hδlo_lo : D.Q ^ (-3 : ℝ) ≤ δ_lo :=
        le_min hε_lo ((rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)).trans_eq (rpow_zero _))
      have hΔ_st_lo : ∀ t ∈ Icc D.s₀ s_ε, δ_lo ≤ S.Delta (k * D.lam t) (D.B t) := fun t ht =>
        (min_le_left _ _).trans (hΔ_st t ht)
      have hsε_le_sb : s_ε ≤ D.s_b := hsεm.le.trans hsmb
      have hst_s := hstab D hL_st hk_lo hk_hi le_rfl hs0ε (hsε_le_sb.trans (D.sb_lt_se hS).le)
        (right_mem_Icc.2 hs0ε.le) hδlo_lo (min_le_right _ _) hΔ_st_lo hint_st hg hsp.1 s hs
      rw [D.wt_const_on_Icc_sb hS (hs.2.trans hsε_le_sb)]
      have hdiv := div_le_div_of_nonneg_right hst_s (D.wt_pos D.s_b).le
      rw [mul_div_assoc, add_div, ← intervalIntegral.integral_div] at hdiv
      have hcongr : ∫ τ in D.s₀..s_ε, ‖g τ‖ / D.wt D.s_b = ∫ τ in D.s₀..s_ε, ‖g τ‖ / D.wt τ :=
        intervalIntegral.integral_congr fun τ hτ => by
          rw [uIcc_of_le hs0ε.le] at hτ; rw [D.wt_const_on_Icc_sb hS (hτ.2.trans hsε_le_sb)]
      rw [hcongr] at hdiv
      have hvε : ‖v s_ε‖ / D.wt D.s_b ≤ D.Q ^ (C_cr + C_mix + 1) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) := by
        rw [← D.wt_const_on_Icc_sb hS hsε_le_sb]; exact hv_cr_bd s_ε (left_mem_Icc.2 hsεm.le)
      have hgi := hgw_sub le_rfl hs0ε.le (hsε_le_sb.trans (D.sb_lt_se hS).le)
      have hsum : ‖v s_ε‖ / D.wt D.s_b + ∫ τ in D.s₀..s_ε, ‖g τ‖ / D.wt τ ≤
          D.Q ^ (C_cr + C_mix + 2) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) := by
        have h2 : D.Q ^ (C_cr + C_mix + 1) + 1 ≤ D.Q ^ (C_cr + C_mix + 2) := by
          rw [show C_cr + C_mix + 2 = (C_cr + C_mix + 1) + 1 by ring]
          exact hQ_add1 (C_cr + C_mix + 1) (by dsimp [C_mix]; linarith)
        have h3 : ‖v s_ε‖ / D.wt D.s_b + ∫ τ in D.s₀..s_ε, ‖g τ‖ / D.wt τ ≤
            (D.Q ^ (C_cr + C_mix + 1) + 1) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) := by
          have : ∫ τ in D.s₀..s_ε, ‖g τ‖ / D.wt τ ≤ |b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ := by
            linarith [abs_nonneg b]
          linarith
        exact h3.trans (mul_le_mul_of_nonneg_right h2 (add_nonneg (abs_nonneg _) hgw_nn))
      calc ‖v s‖ / D.wt D.s_b
          ≤ D.Q ^ C_st * (‖v s_ε‖ / D.wt D.s_b + ∫ τ in D.s₀..s_ε, ‖g τ‖ / D.wt τ) := hdiv
        _ ≤ D.Q ^ C_st * (D.Q ^ (C_cr + C_mix + 2) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ)) :=
            mul_le_mul_of_nonneg_left hsum (rpow_nonneg hQpos.le _)
        _ = D.Q ^ (C_st + C_cr + C_mix + 2) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) := by
            rw [← mul_assoc, ← rpow_add hQpos]; congr 1; congr 1; ring
    -- Step D: Post-stop `[s_p, s']` (if `s_p < s'`) and terminal subcritical `[D.s_b, D.s_e]` (if `σ_f < h`)!
    have hv_s'_bd : ∀ s ∈ Icc D.s₀ s',
        ‖v s‖ / D.wt s ≤ D.Q ^ (C_st + C_cr + C_post_Q + 10) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) := by
      have hpost_bd : ∀ s ∈ Icc s_p s',
          ‖v s‖ / D.wt s ≤ D.Q ^ C_post_Q * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) := by
        intro s hs
        rcases eq_or_lt_of_le hsps' with hsp_eq | hsp_lt
        · have hs_eq : s = s_p := le_antisymm (hsp_eq ▸ hs.2) hs.1
          rw [hs_eq]
          exact (hv_mp_bd s_p hsp_mp).trans (mul_le_mul_of_nonneg_right
            (rpow_le_rpow_of_exponent_le hQ_ge1 (by dsimp [C_post_Q, C_mix]; linarith))
            (add_nonneg (abs_nonneg _) hgw_nn))
        · -- `s_p < s'`, which forces `S.sigma κ_f 0 < D.h` and `s' = D.s_b`!
          have hsub_case : S.sigma κ_f 0 < D.h := by
            by_contra hge; push Not at hge
            have hse := (hsup_sp hge).2
            have hs'_eq : s' = D.s_e := by simp [s', not_lt.2 hge]
            linarith
          have hs'_eq_sb : s' = D.s_b := by simp [s', hsub_case]
          obtain ⟨hΔ_post, hint_σ_post⟩ := hpost hsp_lt
          let M_post := D.toSmoothMode hk (hs0_lt_sm.le.trans hsmp.le) hsp_lt hs'_le_se
          have hsub_post : Icc s_p s' ⊆ Icc D.s₀ D.s_e := Icc_subset_Icc (hs0_lt_sm.le.trans hsmp.le) hs'_le_se
          have hΔ_post_neg : ∀ t ∈ Icc s_p s', S.Delta (M_post.κ t) (M_post.B t) < 0 := fun t ht =>
            lt_of_le_of_lt (hΔ_post t ht) (neg_lt_zero.2 hδuse_pos)
          -- Restrict `v` ODE to `Icc s_p s'` for `M_post`
          have hv_d_post : ∀ t ∈ Icc s_p s', HasDerivWithinAt v
              (pairOp (M_post.κ t) (opDExt hS M_post t) (opKExt hS M_post t) (v t) + g t) (Icc s_p s') t := fun t ht => by
            have h1 := (hsp.1 t (hsub_post ht)).mono hsub_post
            have hD : opDExt hS M_post t = opDExt hS M t := by
              rw [opDExt_eq hS M_post ht, opDExt_eq hS M (hsub_post ht)]; rfl
            have hK : opKExt hS M_post t = opKExt hS M t := by
              rw [opKExt_eq hS M_post ht, opKExt_eq hS M (hsub_post ht)]; rfl
            rw [hD, hK]; exact h1
          have hfwd_s := hfwd_ad hsp_lt.le M_post hΔ_post_neg (hg.mono hsub_post) hv_d_post s hs
          -- Match `(adiabUp, adiabEY)` at `s_p` between `M_post` and `M_mp`!
          have hsp_post : s_p ∈ Icc s_p s' := left_mem_Icc.2 hsp_lt.le
          have hκ_eq_sp : M_post.κExt s_p = M_mp.κExt s_p := by
            rw [M_post.κExt_eq hsp_post, M_mp.κExt_eq hsp_mp]; rfl
          have hB_eq_sp : M_post.BExt s_p = M_mp.BExt s_p := by
            rw [M_post.BExt_eq hsp_post, M_mp.BExt_eq hsp_mp]; rfl
          have hup_eq_sp : adiabUp hS M_post s_p (v s_p) = adiabUp hS M_mp s_p (v s_p) := by
            simp only [adiabUp, adiabX1, adiabX2, critZExt, critQExt, critPExt, hκ_eq_sp, hB_eq_sp]
          have hEY_eq_sp : adiabEY hS M_post s_p (v s_p) = adiabEY hS M_mp s_p (v s_p) := by
            have hD_sp : opDExt hS M_post s_p = opDExt hS M_mp s_p := by
              rw [opDExt_eq hS M_post hsp_post, opDExt_eq hS M_mp hsp_mp]; rfl
            have hK_sp : opKExt hS M_post s_p = opKExt hS M_mp s_p := by
              rw [opKExt_eq hS M_post hsp_post, opKExt_eq hS M_mp hsp_mp]; rfl
            simp only [adiabEY, adiabUm, adiabEc, adiabEcVec, adiabFcVec, adiabX1, adiabX2,
              critZExt, critQExt, critPExt, hκ_eq_sp, hB_eq_sp, hD_sp, hK_sp]
          have hEY_nn_sp : 0 ≤ adiabEY hS M_mp s_p (v s_p) :=
            ((adiab_coord_props hS M_mp hsp_mp (hΔ_mp s_p hsp_mp)).2.2.1 (v s_p)).2
          have hEY_nn_s : 0 ≤ adiabEY hS M_post s (v s) :=
            ((adiab_coord_props hS M_post hs (hΔ_post_neg s hs)).2.2.1 (v s)).2
          have hsqrt_sp : √(adiabUp hS M_post s_p (v s_p) ^ 2 + adiabEY hS M_post s_p (v s_p)) ≤
              |adiabUp hS M_mp s_p (v s_p)| + √(adiabEY hS M_mp s_p (v s_p)) := by
            rw [hup_eq_sp, hEY_eq_sp]
            have hsq : adiabUp hS M_mp s_p (v s_p) ^ 2 + adiabEY hS M_mp s_p (v s_p) ≤
                (|adiabUp hS M_mp s_p (v s_p)| + √(adiabEY hS M_mp s_p (v s_p))) ^ 2 := by
              have h1 : √(adiabEY hS M_mp s_p (v s_p)) ^ 2 = adiabEY hS M_mp s_p (v s_p) := sq_sqrt hEY_nn_sp
              have h2 : 0 ≤ |adiabUp hS M_mp s_p (v s_p)| * √(adiabEY hS M_mp s_p (v s_p)) := by positivity
              nlinarith [sq_abs (adiabUp hS M_mp s_p (v s_p))]
            exact (sqrt_le_sqrt hsq).trans_eq (sqrt_sq (add_nonneg (abs_nonneg _) (sqrt_nonneg _)))
          -- Bound `∫_{s_p}^s (critSigma + 2 * ℰ_f) ≤ C_post + 2 * E_exp * log D.Q`
          obtain ⟨hcost_post, hint_ℰ_post, hnorm_post, _⟩ := hmixed hsp_lt.le M_post hΔ_post_neg
          have hℰf_int : ∫ w in s_p..s', C_E_f * (M_post.η w + critBe hS M_post w + critBo hS M_post w) ≤
              E_exp * log D.Q := by
            have hz_sp_lo : D.Q ^ (-A_z) ≤ critZExt S M_post s_p := by
              unfold critZExt; rw [M_post.κExt_eq hsp_post, M_post.BExt_eq hsp_post]
              have hzb := (hz_bds (M_post.κ_pos s_p hsp_post) (M_post.B_pos s_p hsp_post).le (hΔ_post_neg s_p hsp_post)).2.2.1
              have hκ_ge : D.Q ^ (-3011 : ℝ) ≤ min 1 (M_post.κ s_p) :=
                le_min ((rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)).trans_eq (rpow_zero _))
                  (hpar s_p (hsub_post hsp_post)).1
              have hΔ_ge : D.Q ^ (-3 : ℝ) ≤ min 1 |S.Delta (M_post.κ s_p) (M_post.B s_p)| :=
                le_min ((rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)).trans_eq (rpow_zero _))
                  (by
                    rw [abs_of_neg (hΔ_post_neg s_p hsp_post)]
                    have hΔp : S.Delta (M_post.κ s_p) (M_post.B s_p) ≤ -ε := hΔ_neg s_p ⟨hsmp.le, hsps'⟩
                    linarith [hΔp, hε_lo])
              have hcz_ge : D.Q ^ (-1 : ℝ) ≤ c_z := by
                rw [rpow_neg_one, inv_le_comm₀ hQpos hcz_pos]; simpa [one_div] using hKbig_comp.1
              have hsq_Δ : D.Q ^ (-1.5 : ℝ) ≤ √(min 1 |S.Delta (M_post.κ s_p) (M_post.B s_p)|) := by
                have hsq := sqrt_le_sqrt hΔ_ge
                rwa [sqrt_eq_rpow, ← rpow_mul hQpos.le, show (-3 : ℝ) * (1 / 2 : ℝ) = -1.5 by norm_num] at hsq
              calc D.Q ^ (-A_z) ≤ D.Q ^ (-3013.5 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by dsimp [A_z]; norm_num)
                _ = D.Q ^ (-1 : ℝ) * D.Q ^ (-3011 : ℝ) * D.Q ^ (-1.5 : ℝ) := by
                    rw [← rpow_add hQpos, ← rpow_add hQpos]; congr 1; norm_num
                _ ≤ c_z * min 1 (M_post.κ s_p) * √(min 1 |S.Delta (M_post.κ s_p) (M_post.B s_p)|) :=
                    mul_le_mul (mul_le_mul hcz_ge hκ_ge (rpow_nonneg hQpos.le _) hcz_pos.le) hsq_Δ
                      (rpow_nonneg hQpos.le _) (mul_nonneg hcz_pos.le (le_min zero_le_one (M_post.κ_pos s_p hsp_post).le))
                _ ≤ _ := hzb
            have hz_s'_hi : critZExt S M_post s' ≤ D.Q ^ A_z := by
              have hs'_post : s' ∈ Icc s_p s' := right_mem_Icc.2 hsp_lt.le
              unfold critZExt; rw [M_post.κExt_eq hs'_post, M_post.BExt_eq hs'_post]
              have hzb := (hz_bds (M_post.κ_pos s' hs'_post) (M_post.B_pos s' hs'_post).le (hΔ_post_neg s' hs'_post)).2.2.2.1
              have hpar_s' := hpar s' (hsub_post hs'_post)
              calc S.zOf (M_post.κ s') (M_post.B s') ≤ C_z * (1 + M_post.B s') * ellRaw (M_post.κ s') := hzb
                _ ≤ D.Q * D.Q ^ 1500 * D.Q :=
                    mul_le_mul (mul_le_mul hKbig_comp.2.1 hpar_s'.2.2.2.2 (by linarith [M_post.B_pos s' hs'_post]) hQpos.le)
                      hpar_s'.2.2.2.1 (ellRaw_pos _).le (by positivity)
                _ = D.Q ^ (1502 : ℝ) := by rw [show D.Q * D.Q ^ 1500 * D.Q = D.Q ^ (1502 : ℕ) by ring, ← rpow_natCast]; norm_num
                _ ≤ D.Q ^ A_z := rpow_le_rpow_of_exponent_le hQ_ge1 (by dsimp [A_z]; norm_num)
            have h1 := hint_ℰ_post hQ_ge1 (by dsimp [A_z]; norm_num) hz_sp_lo hz_s'_hi
            rw [intervalIntegral.integral_const_mul] at h1 ⊢
            have h2 := le_of_mul_le_mul_left h1 hCE_pos
            have hη_post : ∫ t in s_p..s', M_post.η t ≤ C_fr * log D.Q := by
              have hη_c : ContinuousOn D.eta (Icc D.s₀ D.s_e) := D.heta_cont
              have hnn : ∀ a b, D.s₀ ≤ a → a ≤ b → b ≤ D.s_e → 0 ≤ ∫ t in a..b, D.eta t := fun a b ha hab hb =>
                intervalIntegral.integral_nonneg hab fun t ht => (D.eta_pos ⟨ha.trans ht.1, ht.2.trans hb⟩).le
              have h1' := intervalIntegral.integral_add_adjacent_intervals
                ((hη_c.mono (Icc_subset_Icc le_rfl hsp_le_se)).intervalIntegrable_of_Icc (μ := volume) (hs0_lt_sm.le.trans hsmp.le))
                ((hη_c.mono (Icc_subset_Icc (hs0_lt_sm.le.trans hsmp.le) hs'_le_se)).intervalIntegrable_of_Icc (μ := volume) hsp_lt.le)
              have h2' := intervalIntegral.integral_add_adjacent_intervals
                ((hη_c.mono (Icc_subset_Icc le_rfl hs'_le_se)).intervalIntegrable_of_Icc (μ := volume) ((hs0_lt_sm.le.trans hsmp.le).trans hsp_lt.le))
                ((hη_c.mono (Icc_subset_Icc ((hs0_lt_sm.le.trans hsmp.le).trans hsp_lt.le) le_rfl)).intervalIntegrable_of_Icc (μ := volume) hs'_le_se)
              have hη_le : ∫ t in s_p..s', D.eta t ≤ ∫ t in D.s₀..D.s_e, D.eta t := by
                have := hnn D.s₀ s_p le_rfl (hs0_lt_sm.le.trans hsmp.le) hsp_le_se
                have := hnn s' D.s_e ((hs0_lt_sm.le.trans hsmp.le).trans hsp_lt.le) hs'_le_se le_rfl
                linarith
              exact hη_le.trans D.hint_eta
            have h3 : ∫ t in s_p..s', (M_post.η t + critBe hS M_post t + critBo hS M_post t) ≤
                ((1 + 2 * C_K) * C_fr + 4 * A_z) * log D.Q := by
              have h4 : (1 + 2 * C_K) * ∫ t in s_p..s', M_post.η t ≤ (1 + 2 * C_K) * (C_fr * log D.Q) :=
                mul_le_mul_of_nonneg_left hη_post (by positivity)
              linarith
            have hCEf_le : C_E_f ≤ C_E_max := (le_max_left _ _).trans (le_max_right _ _)
            have hnn_int : 0 ≤ ∫ t in s_p..s', (M_post.η t + critBe hS M_post t + critBo hS M_post t) :=
              intervalIntegral.integral_nonneg hsp_lt.le fun t ht =>
                add_nonneg (add_nonneg (M_post.η_pos t ht).le (hcost_post t ht).1) (hcost_post t ht).2.2.1
            calc C_E_f * ∫ t in s_p..s', (M_post.η t + critBe hS M_post t + critBo hS M_post t)
                ≤ C_E_max * (((1 + 2 * C_K) * C_fr + 4 * A_z) * log D.Q) :=
                  mul_le_mul hCEf_le h3 hnn_int hCEmax_pos.le
              _ = E_exp * log D.Q := by dsimp [E_exp]; ring
          have hcont_post := continuousOn_crit_aux hS M_post hΔ_post_neg
          have hℰf_cont : ContinuousOn (fun w => C_E_f * (M_post.η w + critBe hS M_post w + critBo hS M_post w)) (Icc s_p s') :=
            continuousOn_const.mul ((M_post.η_cont.add hcont_post.2.2.2.2.1).add hcont_post.2.2.2.2.2)
          have hsig_cont : ContinuousOn (critSigma S M_post) (Icc s_p s') :=
            (M_post.κ_cont.mul hcont_post.1).congr fun w hw => by
              change M_post.κ w * S.zOf (M_post.κ w) (M_post.B w) = M_post.κ w * critZExt S M_post w
              unfold critZExt; rw [M_post.κExt_eq hw, M_post.BExt_eq hw]
          have hexp_post : exp (∫ w in s_p..s, (critSigma S M_post w + 2 * (C_E_f * (M_post.η w + critBe hS M_post w + critBo hS M_post w)))) ≤
              D.Q ^ (2 * E_exp + 1) := by
            have hsub_int : ∫ w in s_p..s, (critSigma S M_post w + 2 * (C_E_f * (M_post.η w + critBe hS M_post w + critBo hS M_post w))) ≤
                ∫ w in s_p..s', (critSigma S M_post w + 2 * (C_E_f * (M_post.η w + critBe hS M_post w + critBo hS M_post w))) := by
              have hc := hsig_cont.add (hℰf_cont.const_mul 2)
              have hsp_add := intervalIntegral.integral_add_adjacent_intervals
                ((hc.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc (μ := volume) hs.1)
                ((hc.mono (Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) hs.2)
              change (∫ w in s_p..s, (critSigma S M_post w + 2 * (C_E_f * (M_post.η w + critBe hS M_post w + critBo hS M_post w)))) +
                (∫ w in s..s', (critSigma S M_post w + 2 * (C_E_f * (M_post.η w + critBe hS M_post w + critBo hS M_post w)))) =
                ∫ w in s_p..s', (critSigma S M_post w + 2 * (C_E_f * (M_post.η w + critBe hS M_post w + critBo hS M_post w))) at hsp_add
              have hnn : 0 ≤ ∫ w in s..s', (critSigma S M_post w + 2 * (C_E_f * (M_post.η w + critBe hS M_post w + critBo hS M_post w))) :=
                intervalIntegral.integral_nonneg hs.2 fun w hw => by
                  have hw' : w ∈ Icc s_p s' := ⟨hs.1.trans hw.1, hw.2⟩
                  have hs_nn : 0 ≤ critSigma S M_post w :=
                    mul_nonneg (M_post.κ_pos w hw').le (crit_triple_props hS (M_post.κ_pos w hw') (M_post.B_pos w hw').le (hΔ_post_neg w hw')).1.le
                  have he_nn : 0 ≤ M_post.η w + critBe hS M_post w + critBo hS M_post w :=
                    add_nonneg (add_nonneg (M_post.η_pos w hw').le (hcost_post w hw').1) (hcost_post w hw').2.2.1
                  positivity
              linarith
            have hsplit : ∫ w in s_p..s', (critSigma S M_post w + 2 * (C_E_f * (M_post.η w + critBe hS M_post w + critBo hS M_post w))) =
                (∫ w in s_p..s', critSigma S M_post w) + 2 * ∫ w in s_p..s', C_E_f * (M_post.η w + critBe hS M_post w + critBo hS M_post w) := by
              rw [intervalIntegral.integral_add
                (hsig_cont.intervalIntegrable_of_Icc (μ := volume) hsp_lt.le)
                ((hℰf_cont.const_mul 2).intervalIntegrable_of_Icc (μ := volume) hsp_lt.le),
                intervalIntegral.integral_const_mul]
            have hsig_eq_int : ∫ w in s_p..s', critSigma S M_post w = ∫ w in s_p..s', k * D.lam w * S.zOf (k * D.lam w) (D.B w) := rfl
            have hexp_Cpost : exp C_post ≤ D.Q := hKbig_comp.2.2.2.2.1
            calc exp (∫ w in s_p..s, _)
                ≤ exp (C_post + 2 * (E_exp * log D.Q)) := exp_le_exp.2 (by rw [hsplit, hsig_eq_int] at hsub_int; linarith)
              _ = exp C_post * D.Q ^ (2 * E_exp) := by
                  rw [exp_add, show 2 * (E_exp * log D.Q) = log D.Q * (2 * E_exp) by ring, ← rpow_def_of_pos hQpos]
              _ ≤ D.Q * D.Q ^ (2 * E_exp) := mul_le_mul_of_nonneg_right hexp_Cpost (rpow_nonneg hQpos.le _)
              _ = D.Q ^ (2 * E_exp + 1) := by
                  rw [show D.Q * D.Q ^ (2 * E_exp) = D.Q ^ (1 : ℝ) * D.Q ^ (2 * E_exp) by rw [rpow_one],
                    ← rpow_add hQpos]; congr 1; ring
          -- Bound the weighted source integral on `[s_p, s]` (where `D.wt` is constant `= D.wt D.s_b`!)
          have hwt_s : D.wt s = D.wt D.s_b := D.wt_const_on_Icc_sb hS (hs'_eq_sb ▸ hs.2)
          have hwt_sp : D.wt s_p = D.wt D.s_b := D.wt_const_on_Icc_sb hS (hs'_eq_sb ▸ hsps')
          have hFsrc_div : (∫ w in s_p..s, C_src_f * √((1 + M_post.B w) * ellRaw (M_post.κ w)) * ‖g w‖) / D.wt D.s_b ≤
              D.Q ^ (752 : ℝ) * ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ := by
            rw [← intervalIntegral.integral_div]
            have hcongr : ∫ w in s_p..s, C_src_f * √((1 + M_post.B w) * ellRaw (M_post.κ w)) * ‖g w‖ / D.wt D.s_b =
                ∫ w in s_p..s, C_src_f * √((1 + M_post.B w) * ellRaw (M_post.κ w)) * (‖g w‖ / D.wt w) :=
              intervalIntegral.integral_congr fun w hw => by
                rw [uIcc_of_le hs.1] at hw
                rw [mul_div_assoc, D.wt_const_on_Icc_sb hS (hw.2.trans (hs.2.trans hs'_eq_sb.le))]
            rw [hcongr]
            have hsub_sps : Icc s_p s ⊆ Icc D.s₀ D.s_e := Icc_subset_Icc (hs0_lt_sm.le.trans hsmp.le) (hs.2.trans hs'_le_se)
            have hc1 : ContinuousOn (fun w => C_src_f * √((1 + M_post.B w) * ellRaw (M_post.κ w)) * (‖g w‖ / D.wt w)) (Icc s_p s) := by
              have hκ_c : ContinuousOn M_post.κ (Icc s_p s) := M_post.κ_cont.mono (Icc_subset_Icc le_rfl hs.2)
              have hB_c : ContinuousOn M_post.B (Icc s_p s) := M_post.B_cont.mono (Icc_subset_Icc le_rfl hs.2)
              have hell_c : ContinuousOn (fun w => ellRaw (M_post.κ w)) (Icc s_p s) := fun w hw => by
                unfold ellRaw
                have h1 : ContinuousWithinAt (fun x => 1 / M_post.κ x) (Icc s_p s) w :=
                  continuousWithinAt_const.div (hκ_c w hw) (M_post.κ_pos w ⟨hw.1, hw.2.trans hs.2⟩).ne'
                have h2 : ContinuousWithinAt (fun x => log (1 / M_post.κ x)) (Icc s_p s) w :=
                  h1.log (div_pos one_pos (M_post.κ_pos w ⟨hw.1, hw.2.trans hs.2⟩)).ne'
                exact continuousWithinAt_const.add (h2.max continuousWithinAt_const)
              exact (continuousOn_const.mul (((continuousOn_const.add hB_c).mul hell_c).sqrt)).mul (hgw_cont.mono hsub_sps)
            have hmono := intervalIntegral.integral_mono_on
              (f := fun w => C_src_f * √((1 + M_post.B w) * ellRaw (M_post.κ w)) * (‖g w‖ / D.wt w))
              (g := fun w => D.Q ^ (752 : ℝ) * (‖g w‖ / D.wt w)) hs.1
              (hc1.intervalIntegrable_of_Icc (μ := volume) hs.1)
              ((continuousOn_const.mul (hgw_cont.mono hsub_sps)).intervalIntegrable_of_Icc (μ := volume) hs.1)
              fun w hw => mul_le_mul_of_nonneg_right
                ((mul_le_mul_of_nonneg_right (le_max_right C_src C_src_f) (sqrt_nonneg _)).trans (hsrc_fac_Q w (hsub_sps hw)))
                (div_nonneg (norm_nonneg _) (D.wt_pos w).le)
            rw [intervalIntegral.integral_const_mul] at hmono
            exact hmono.trans (mul_le_mul_of_nonneg_left (hgw_sub (hs0_lt_sm.le.trans hsmp.le) hs.1 (hs.2.trans hs'_le_se)) (rpow_nonneg hQpos.le _))
          -- Combine `hfwd_s` with `hnorm_post` + `hnorm_fac_Q`!
          have hcoord_post : (|adiabUp hS M_post s (v s)| + √(adiabEY hS M_post s (v s))) / D.wt s ≤
              D.Q ^ (C_mix + 2 * E_exp + 10) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) := by
            have h2sq : |adiabUp hS M_post s (v s)| + √(adiabEY hS M_post s (v s)) ≤
                2 * √(adiabUp hS M_post s (v s) ^ 2 + adiabEY hS M_post s (v s)) := by
              have h1 : |adiabUp hS M_post s (v s)| ≤ √(adiabUp hS M_post s (v s) ^ 2 + adiabEY hS M_post s (v s)) := by
                rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (by linarith)
              have h2 : √(adiabEY hS M_post s (v s)) ≤ √(adiabUp hS M_post s (v s) ^ 2 + adiabEY hS M_post s (v s)) :=
                sqrt_le_sqrt (by linarith [sq_nonneg (adiabUp hS M_post s (v s))])
              linarith
            have hdiv_fwd := div_le_div_of_nonneg_right hfwd_s (D.wt_pos D.s_b).le
            rw [mul_div_assoc, add_div] at hdiv_fwd
            have hsp_term : √(adiabUp hS M_post s_p (v s_p) ^ 2 + adiabEY hS M_post s_p (v s_p)) / D.wt D.s_b ≤
                D.Q ^ (4 * E_exp + 754) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) := by
              calc _ ≤ (|adiabUp hS M_mp s_p (v s_p)| + √(adiabEY hS M_mp s_p (v s_p))) / D.wt s_p := by
                    rw [hwt_sp]; exact div_le_div_of_nonneg_right hsqrt_sp (D.wt_pos D.s_b).le
                _ ≤ _ := hcoord_mp s_p hsp_mp
            have hsum_post : √(adiabUp hS M_post s_p (v s_p) ^ 2 + adiabEY hS M_post s_p (v s_p)) / D.wt D.s_b +
                (∫ w in s_p..s, C_src_f * √((1 + M_post.B w) * ellRaw (M_post.κ w)) * ‖g w‖) / D.wt D.s_b ≤
                D.Q ^ (4 * E_exp + 755) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) := by
              have h1 : D.Q ^ (752 : ℝ) ≤ D.Q ^ (4 * E_exp + 754) := rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith)
              have h2 : ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ ≤ |b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ := by
                linarith [abs_nonneg b]
              have h3 : D.Q ^ (752 : ℝ) * ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ ≤
                  D.Q ^ (4 * E_exp + 754) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) :=
                mul_le_mul h1 h2 hgw_nn (rpow_nonneg hQpos.le _)
              have h4 : 2 * D.Q ^ (4 * E_exp + 754) ≤ D.Q ^ (4 * E_exp + 755) := by
                rw [show 4 * E_exp + 755 = (4 * E_exp + 754) + 1 by ring]
                exact hQ_mul2 (4 * E_exp + 754)
              have h5 : √(adiabUp hS M_post s_p (v s_p) ^ 2 + adiabEY hS M_post s_p (v s_p)) / D.wt D.s_b +
                  (∫ w in s_p..s, C_src_f * √((1 + M_post.B w) * ellRaw (M_post.κ w)) * ‖g w‖) / D.wt D.s_b ≤
                  2 * D.Q ^ (4 * E_exp + 754) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) := by linarith
              exact h5.trans (mul_le_mul_of_nonneg_right h4 (add_nonneg (abs_nonneg _) hgw_nn))
            have hnn_sum_post : 0 ≤ √(adiabUp hS M_post s_p (v s_p) ^ 2 + adiabEY hS M_post s_p (v s_p)) / D.wt D.s_b +
                (∫ w in s_p..s, C_src_f * √((1 + M_post.B w) * ellRaw (M_post.κ w)) * ‖g w‖) / D.wt D.s_b :=
              add_nonneg (div_nonneg (sqrt_nonneg _) (D.wt_pos _).le)
                (div_nonneg (intervalIntegral.integral_nonneg hs.1 fun w _ =>
                  mul_nonneg (mul_nonneg hCsrcf_pos.le (sqrt_nonneg _)) (norm_nonneg _)) (D.wt_pos _).le)
            rw [hwt_s]
            calc (|adiabUp hS M_post s (v s)| + √(adiabEY hS M_post s (v s))) / D.wt D.s_b
                ≤ 2 * (√(adiabUp hS M_post s (v s) ^ 2 + adiabEY hS M_post s (v s)) / D.wt D.s_b) := by
                  rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h2sq (D.wt_pos _).le
              _ ≤ 2 * (D.Q ^ (2 * E_exp + 1) * (D.Q ^ (4 * E_exp + 755) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ))) :=
                  mul_le_mul_of_nonneg_left (hdiv_fwd.trans (mul_le_mul hexp_post hsum_post hnn_sum_post (rpow_nonneg hQpos.le _))) two_pos.le
              _ ≤ D.Q * (D.Q ^ (2 * E_exp + 1) * (D.Q ^ (4 * E_exp + 755) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ))) :=
                  mul_le_mul_of_nonneg_right hQ_ge2 (mul_nonneg (rpow_nonneg hQpos.le _)
                    (mul_nonneg (rpow_nonneg hQpos.le _) (add_nonneg (abs_nonneg _) hgw_nn)))
              _ = D.Q ^ (6 * E_exp + 757) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) := by
                  rw [← mul_assoc, ← mul_assoc, show D.Q * D.Q ^ (2 * E_exp + 1) = D.Q ^ (1 : ℝ) * D.Q ^ (2 * E_exp + 1) by rw [rpow_one],
                    ← rpow_add hQpos, ← rpow_add hQpos]; congr 1; congr 1; ring
              _ ≤ D.Q ^ (C_mix + 2 * E_exp + 10) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) :=
                  mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hQ_ge1 (by dsimp [C_mix]; linarith))
                    (add_nonneg (abs_nonneg _) hgw_nn)
          have hrec := (hnorm_post s hs (v s)).2
          have hfac := hnorm_fac_Q s ⟨hsmp.le.trans hs.1, hs.2⟩
          have h1 : ‖v s‖ / D.wt s ≤ D.Q ^ (3014 : ℝ) * ((|adiabUp hS M_post s (v s)| + √(adiabEY hS M_post s (v s))) / D.wt s) := by
            rw [← mul_div_assoc]
            refine div_le_div_of_nonneg_right ?_ (D.wt_pos s).le
            exact hrec.trans (mul_le_mul_of_nonneg_right hfac (add_nonneg (abs_nonneg _) (sqrt_nonneg _)))
          calc ‖v s‖ / D.wt s
              ≤ D.Q ^ (3014 : ℝ) * (D.Q ^ (C_mix + 2 * E_exp + 10) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ)) :=
                h1.trans (mul_le_mul_of_nonneg_left hcoord_post (rpow_nonneg hQpos.le _))
            _ = D.Q ^ (C_mix + 2 * E_exp + 3024) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) := by
                rw [← mul_assoc, ← rpow_add hQpos]; congr 1; congr 1; ring
            _ ≤ D.Q ^ C_post_Q * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) :=
                mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hQ_ge1 (by dsimp [C_post_Q]; linarith))
                  (add_nonneg (abs_nonneg _) hgw_nn)
      intro s hs
      have hR_nn : 0 ≤ |b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ := add_nonneg (abs_nonneg _) hgw_nn
      rcases le_or_gt s s_ε with h1 | h1
      · exact (hv_st_bd s ⟨hs.1, h1⟩).trans (mul_le_mul_of_nonneg_right
          (rpow_le_rpow_of_exponent_le hQ_ge1 (by dsimp [C_post_Q, C_mix]; linarith)) hR_nn)
      · rcases le_or_gt s s_m with h2 | h2
        · exact (hv_cr_bd s ⟨h1.le, h2⟩).trans (mul_le_mul_of_nonneg_right
            (rpow_le_rpow_of_exponent_le hQ_ge1 (by dsimp [C_post_Q, C_mix]; linarith)) hR_nn)
        · rcases le_or_gt s s_p with h3 | h3
          · exact (hv_mp_bd s ⟨h2.le, h3⟩).trans (mul_le_mul_of_nonneg_right
              (rpow_le_rpow_of_exponent_le hQ_ge1 (by dsimp [C_post_Q, C_mix]; linarith)) hR_nn)
          · exact (hpost_bd s ⟨h3.le, hs.2⟩).trans (mul_le_mul_of_nonneg_right
              (rpow_le_rpow_of_exponent_le hQ_ge1 (by dsimp [C_post_Q, C_mix]; linarith)) hR_nn)
    -- Final assembly of Part 2 on ALL of `[D.s₀, D.s_e]`!
    refine ⟨hsp.1, hsp.2.1, hcm_bd, fun s hs => ?_⟩
    have hR_nn : 0 ≤ |b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ := add_nonneg (abs_nonneg _) hgw_nn
    by_cases hsub_case : S.sigma κ_f 0 < D.h
    · have hs'_eq_sb : s' = D.s_b := by simp [s', hsub_case]
      have hsb_bd : ∀ t ∈ Icc D.s₀ D.s_b,
          ‖v t‖ / D.wt t ≤ D.Q ^ (C_st + C_cr + C_post_Q + 10) * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) :=
        fun t ht => hv_s'_bd t (hs'_eq_sb.symm ▸ ht)
      have hext := hsub_ext D hL_sub hk_lo hk_hi hsub_case (rpow_nonneg hQpos.le _) hg hsp.1
        (by linarith [abs_nonneg b]) hsb_bd s hs
      have hfac : D.Q * (D.Q ^ (C_st + C_cr + C_post_Q + 10) + 1) ≤ D.Q ^ C_4 := by
        have h2 : D.Q * (D.Q ^ (C_st + C_cr + C_post_Q + 10) + 1) ≤ D.Q ^ (C_st + C_cr + C_post_Q + 12) := by
          calc D.Q * (D.Q ^ (C_st + C_cr + C_post_Q + 10) + 1)
              ≤ D.Q * D.Q ^ ((C_st + C_cr + C_post_Q + 10) + 1) :=
                mul_le_mul_of_nonneg_left (hQ_add1 _ (by dsimp [C_post_Q, C_mix]; linarith)) hQpos.le
            _ = D.Q ^ (C_st + C_cr + C_post_Q + 12) := by
                rw [show D.Q * D.Q ^ ((C_st + C_cr + C_post_Q + 10) + 1) =
                  D.Q ^ (1 : ℝ) * D.Q ^ ((C_st + C_cr + C_post_Q + 10) + 1) by rw [rpow_one],
                  ← rpow_add hQpos]; congr 1; ring
        have h3 : C_st + C_cr + C_post_Q + 12 ≤ C_4 := (by linarith : C_st + C_cr + C_post_Q + 12 ≤ C_st + C_cr + C_post_Q + 100).trans (le_max_right _ _)
        exact h2.trans (rpow_le_rpow_of_exponent_le hQ_ge1 h3)
      exact hext.trans (mul_le_mul_of_nonneg_right hfac hR_nn)
    · have hs'_eq_se : s' = D.s_e := by simp [s', hsub_case]
      have h1 := hv_s'_bd s (hs'_eq_se.symm ▸ hs)
      have h2 : C_st + C_cr + C_post_Q + 10 ≤ C_4 :=
        (by linarith : C_st + C_cr + C_post_Q + 10 ≤ C_st + C_cr + C_post_Q + 100).trans (le_max_right _ _)
      exact h1.trans (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hQ_ge1 h2) hR_nn)
  · -- Part 3: Supercritical homogeneous `[s_mid, D.s_e]` sharp alignment!
    intro hsup b
    obtain ⟨hsm_lt_sb, hsp_eq_se⟩ := hsup_sp hsup
    obtain ⟨hκf_lo, _, _, hlast_s⟩ := hlast D hL_last hk hk_hi hsup
    have hg0 : ContinuousOn (fun _ : ℝ => (0 : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi)) (Icc D.s₀ D.s_e) :=
      continuousOn_const
    obtain ⟨hv_eq, hc_eq⟩ := hspec (fun _ => 0) b hg0
    have hsp := (hbuild (fun _ => 0) b hg0).choose_spec.choose_spec
    rw [← hc_eq, ← hv_eq] at hsp
    set v := vSol (fun _ => 0) b
    set s_mid := (D.s_b + D.s_e) / 2
    set u_hom : ℝ → ℝ := fun s => adiabUp hS M_mp s (v s)
    have hsb_lt_se : D.s_b < D.s_e := D.sb_lt_se hS
    have hsb_le_mid : D.s_b ≤ s_mid := by dsimp [s_mid]; linarith
    have hmid_le_se : s_mid ≤ D.s_e := by dsimp [s_mid]; linarith
    have hsub_mid_be : Icc s_mid D.s_e ⊆ Icc D.s_b D.s_e := Icc_subset_Icc hsb_le_mid le_rfl
    have hsub_be_mp : Icc D.s_b D.s_e ⊆ Icc s_m s_p := Icc_subset_Icc hsm_lt_sb.le hsp_eq_se.symm.le
    have hsub_mid_mp : Icc s_mid D.s_e ⊆ Icc s_m s_p := hsub_mid_be.trans hsub_be_mp
    -- Sharp `ℰ` and `critSigma` bounds on `[D.s_b, D.s_e]`
    set δ_last : ℝ := D.L ^ C_last / D.Q
    set ε₀ : ℝ := C_E_max * (1 + C_be + C_K) * δ_last
    have hL12 : D.L ^ (C_last + 12) ≤ (S.lamC / (16 * (100 * C_E_max * (1 + C_K + C_be) + 1))) * D.Q := by
      rw [D.hQ_eq]
      exact rpow_le_mul_Q (by positivity) (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _) |>.trans hL)
    have hh_lo : (S.lamC / 2) * D.L ^ (-12 : ℝ) ≤ D.h := by
      have hL12_eq : (D.L ^ (12 : ℕ) : ℝ) = D.L ^ (12 : ℝ) := by rw [← rpow_natCast]; norm_num
      rw [D.hh_eq, hL12_eq, rpow_neg hLpos.le, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right D.hlamf_lo (rpow_nonneg hLpos.le _)
    have hδ_le_scaled : δ_last * (100 * C_E_max * (1 + C_K + C_be) + 1) ≤ D.h / 8 := by
      have hden_pos : 0 < 100 * C_E_max * (1 + C_K + C_be) + 1 := by positivity
      have h1 : δ_last * (100 * C_E_max * (1 + C_K + C_be) + 1) * D.L ^ (12 : ℝ) ≤ S.lamC / 16 := by
        dsimp [δ_last]
        have hpow : D.L ^ C_last * D.L ^ (12 : ℝ) = D.L ^ (C_last + 12) := (rpow_add hLpos C_last 12).symm
        calc (D.L ^ C_last / D.Q) * (100 * C_E_max * (1 + C_K + C_be) + 1) * D.L ^ (12 : ℝ)
            = (100 * C_E_max * (1 + C_K + C_be) + 1) * D.L ^ (C_last + 12) / D.Q := by rw [← hpow]; ring
          _ ≤ (100 * C_E_max * (1 + C_K + C_be) + 1) *
                ((S.lamC / (16 * (100 * C_E_max * (1 + C_K + C_be) + 1))) * D.Q) / D.Q :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL12 hden_pos.le) hQpos.le
          _ = S.lamC / 16 := by field_simp [hQpos.ne', hden_pos.ne']
      have h2 := mul_le_mul_of_nonneg_right h1 (rpow_nonneg hLpos.le (-12 : ℝ))
      have h3 : δ_last * (100 * C_E_max * (1 + C_K + C_be) + 1) * D.L ^ (12 : ℝ) * D.L ^ (-12 : ℝ) =
          δ_last * (100 * C_E_max * (1 + C_K + C_be) + 1) := by
        rw [mul_assoc, ← rpow_add hLpos]; norm_num
      rw [h3] at h2
      linarith
    have hδ_le_h4 : δ_last ≤ D.h / 4 := by
      have h1 : 1 ≤ 100 * C_E_max * (1 + C_K + C_be) + 1 := by
        have : 0 ≤ 100 * C_E_max * (1 + C_K + C_be) := by positivity
        linarith
      have h2 : δ_last ≤ δ_last * (100 * C_E_max * (1 + C_K + C_be) + 1) :=
        le_mul_of_one_le_right (by positivity) h1
      linarith [D.h_pos hS]
    have hε0_le_h8 : ε₀ ≤ D.h / 8 := by
      have h1 : C_E_max * (1 + C_be + C_K) ≤ 100 * C_E_max * (1 + C_K + C_be) + 1 := by
        have : 0 ≤ C_E_max * (1 + C_K + C_be) := by positivity
        linarith
      have h2 : ε₀ ≤ δ_last * (100 * C_E_max * (1 + C_K + C_be) + 1) := by
        dsimp [ε₀]; rw [mul_comm]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      exact h2.trans hδ_le_scaled
    have hε0_le_h4 : ε₀ ≤ D.h / 4 := by linarith [D.h_pos hS]
    have hbe_hyp : ∀ t ∈ Icc D.s_b s_p, D.h / 2 ≤ critSigma S M_mp t ∧
        C_E * (M_mp.η t + critBe hS M_mp t + critBo hS M_mp t) ≤ ε₀ := fun t ht => by
      have ht_be : t ∈ Icc D.s_b D.s_e := ⟨ht.1, hsp_eq_se ▸ ht.2⟩
      have ht_mp : t ∈ Icc s_m s_p := hsub_be_mp ht_be
      have hls := hlast_s t ht_be
      have hsig_eq : critSigma S M_mp t = k * D.lam t * S.zOf (k * D.lam t) (D.B t) := rfl
      have hsig_ge : D.h / 2 ≤ critSigma S M_mp t := by
        rw [hsig_eq]
        have hls1 : |k * D.lam t * S.zOf (k * D.lam t) (D.B t) - S.sigma (k * D.lamf) 0| ≤ δ_last := hls.2.2.1
        have hsup' : D.h ≤ S.sigma (k * D.lamf) 0 := hsup
        linarith [(abs_le.1 hls1).1, hsup', hδ_le_h4, D.h_pos hS]
      have hη_le : M_mp.η t ≤ δ_last := by
        have hmin_le1 : min 1 |S.Delta (k * D.lam t) (D.B t)| ≤ 1 := min_le_left _ _
        have hmin_pos : 0 < min 1 |S.Delta (k * D.lam t) (D.B t)| :=
          lt_min zero_lt_one (abs_pos.2 (hΔ_mp t ht_mp).ne)
        calc M_mp.η t = D.eta t := rfl
          _ ≤ D.eta t / min 1 |S.Delta (k * D.lam t) (D.B t)| :=
              le_div_iff₀ hmin_pos |>.2 (mul_le_of_le_one_right (D.eta_pos (hsub_mp ht_mp)).le hmin_le1)
          _ ≤ δ_last := hls.2.2.2
      have hbe_le : critBe hS M_mp t ≤ C_be * δ_last := by
        have h1 := (hcost_mp t ht_mp).2.1
        calc critBe hS M_mp t ≤ (C_be / min 1 |S.Delta (M_mp.κ t) (M_mp.B t)|) * M_mp.η t := h1
          _ = C_be * (D.eta t / min 1 |S.Delta (k * D.lam t) (D.B t)|) := by
              change (C_be / min 1 |S.Delta (k * D.lam t) (D.B t)|) * D.eta t = _; ring
          _ ≤ C_be * δ_last := mul_le_mul_of_nonneg_left hls.2.2.2 hCbe_pos.le
      have hbo_le : critBo hS M_mp t ≤ C_K * δ_last :=
        (hcost_mp t ht_mp).2.2.2.trans (mul_le_mul_of_nonneg_left hη_le hCK_nn)
      have hℰ_le : C_E * (M_mp.η t + critBe hS M_mp t + critBo hS M_mp t) ≤ ε₀ := by
        have hsum_nn : 0 ≤ M_mp.η t + critBe hS M_mp t + critBo hS M_mp t :=
          add_nonneg (add_nonneg (M_mp.η_pos t ht_mp).le (hcost_mp t ht_mp).1) (hcost_mp t ht_mp).2.2.1
        calc C_E * (M_mp.η t + critBe hS M_mp t + critBo hS M_mp t)
            ≤ C_E_max * ((1 + C_be + C_K) * δ_last) :=
              mul_le_mul (le_max_left _ _) (by linarith) hsum_nn hCEmax_pos.le
          _ = ε₀ := by dsimp [ε₀]; ring
      exact ⟨hsig_ge, hℰ_le⟩
    have halign := hsp.2.2.2.2.2.2 (fun _ _ => rfl) (s_b' := D.s_b) (h' := D.h) (ε₀ := ε₀)
      ⟨hsm_lt_sb.le, hsp_eq_se ▸ hsb_lt_se.le⟩ (D.h_pos hS) (by positivity) hbe_hyp
    -- Exponential decay `exp (-(D.h / 2) * (s - D.s_b)) ≤ 1 / D.Q` on `[s_mid, D.s_e]`!
    have hexp_mid_Q : ∀ s ∈ Icc s_mid D.s_e, exp (-(D.h / 2) * (s - D.s_b)) ≤ 1 / D.Q := fun s hs => by
      have hs_dist : (D.s_e - D.s_b) / 2 ≤ s - D.s_b := by dsimp [s_mid] at hs; linarith [hs.1]
      have hprod : α₀ * D.L / 4 ≤ (D.h / 2) * (s - D.s_b) := by
        have h1 : (D.h / 2) * ((D.s_e - D.s_b) / 2) = α₀ * D.L / 4 := by
          rw [D.se_sub_sb]; field_simp [(D.h_pos hS).ne']; ring
        have h2 := mul_le_mul_of_nonneg_left hs_dist (half_pos (D.h_pos hS)).le
        linarith
      have hlogL2 : log D.L ^ 2 ≤ α₀ * D.L / 4 := by
        have hlog_bd : log D.L ≤ 4 * D.L ^ (1 / 4 : ℝ) := by
          have := log_le_rpow_div hLpos (by norm_num : (0 : ℝ) < 1 / 4)
          linarith
        have hlog_nn : 0 ≤ log D.L := log_nonneg D.hL_ge
        have hsq : log D.L ^ 2 ≤ 16 * √D.L := by
          calc log D.L ^ 2 ≤ (4 * D.L ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_bd 2
            _ = 16 * (D.L ^ (1 / 4 : ℝ) * D.L ^ (1 / 4 : ℝ)) := by ring
            _ = 16 * D.L ^ (1 / 2 : ℝ) := by rw [← rpow_add hLpos]; norm_num
            _ = 16 * √D.L := by rw [← sqrt_eq_rpow]
        have hsqrt_L : 64 / α₀ ≤ √D.L := by
          have h1 : (64 / α₀) ^ 2 ≤ D.L := (le_max_right _ _).trans hL_α
          exact (sqrt_sq (by positivity : (0 : ℝ) ≤ 64 / α₀)).symm.trans_le (sqrt_le_sqrt h1)
        have h2 : 16 * √D.L ≤ (α₀ / 4) * (√D.L * √D.L) := by
          have h3 : 16 ≤ (α₀ / 4) * √D.L := by
            have := mul_le_mul_of_nonneg_left hsqrt_L (div_pos hα₀ (by norm_num : (0 : ℝ) < 4)).le
            have h4 : (α₀ / 4) * (64 / α₀) = 16 := by field_simp [hα₀.ne']; ring
            linarith
          nlinarith [sqrt_nonneg D.L]
        rw [mul_self_sqrt hLpos.le] at h2
        linarith
      rw [D.hQ_eq, one_div, ← exp_neg]
      exact exp_le_exp.2 (by linarith)
    -- Sharp `√(adiabEY) ≤ (D.L ^ (C_last + 14) / D.Q) * |u_hom s|` on `[s_mid, D.s_e]`!
    have hEY_sharp : ∀ s ∈ Icc s_mid D.s_e,
        √(adiabEY hS M_mp s (v s)) ≤ (D.L ^ (C_last + 14) / D.Q) * |u_hom s| := fun s hs => by
      have hs_be : s ∈ Icc D.s_b s_p := ⟨hsb_le_mid.trans hs.1, hsp_eq_se ▸ hs.2⟩
      have h1 := (halign s hs_be).1
      have h4εh : 4 * ε₀ / D.h ≤ D.L ^ (C_last + 13) / D.Q := by
        have hK : 8 * C_E_max * (1 + C_be + C_K) / S.lamC ≤ D.L := by
          have h1' : 8 * C_E_max * (1 + C_be + C_K) / S.lamC ≤
              100 * C_E_max * (1 + C_K + C_be) * (2 / S.lamC + 1) + 1 := by
            have h2' : 0 ≤ C_E_max * (1 + C_K + C_be) := by positivity
            have h3' : 8 * C_E_max * (1 + C_be + C_K) / S.lamC =
                4 * C_E_max * (1 + C_K + C_be) * (2 / S.lamC) := by ring
            have h4' : 4 * C_E_max * (1 + C_K + C_be) * (2 / S.lamC) ≤
                100 * C_E_max * (1 + C_K + C_be) * (2 / S.lamC + 1) := by
              have : 0 ≤ C_E_max * (1 + C_K + C_be) * (2 / S.lamC) := by positivity
              nlinarith
            linarith
          have h2' : 8 * C_E_max * (1 + C_be + C_K) / S.lamC ≤ K_big :=
            h1'.trans ((le_max_right _ _).trans (le_max_right _ _))
          linarith [hL_Kbig]
        calc 4 * ε₀ / D.h
            ≤ 4 * ε₀ / ((S.lamC / 2) * D.L ^ (-12 : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (mul_pos (half_pos hlc_pos) (rpow_pos_of_pos hLpos _)) hh_lo
          _ = (8 * C_E_max * (1 + C_be + C_K) / S.lamC) * (D.L ^ C_last * D.L ^ (12 : ℝ)) / D.Q := by
              dsimp [ε₀, δ_last]; rw [rpow_neg hLpos.le]; field_simp [hlc_pos.ne', hQpos.ne', (rpow_pos_of_pos hLpos 12).ne']; ring
          _ ≤ D.L * D.L ^ (C_last + 12) / D.Q := by
              rw [← rpow_add hLpos]
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK (rpow_nonneg hLpos.le _)) hQpos.le
          _ = D.L ^ (C_last + 13) / D.Q := by
              rw [show D.L * D.L ^ (C_last + 12) = D.L ^ (1 : ℝ) * D.L ^ (C_last + 12) by rw [rpow_one],
                ← rpow_add hLpos]; congr 2; ring
      have hcomb : (1 / 10) * exp (-(D.h / 2) * (s - D.s_b)) + 4 * ε₀ / D.h ≤ D.L ^ (C_last + 14) / D.Q := by
        have h1' : (1 / 10) * exp (-(D.h / 2) * (s - D.s_b)) ≤ 1 / D.Q := by
          have := hexp_mid_Q s hs; linarith [one_div_pos.2 hQpos]
        have h3' : 1 + D.L ^ (C_last + 13) ≤ D.L ^ (C_last + 14) := by
          rw [show C_last + 14 = (C_last + 13) + 1 by ring]
          exact hL_add1 (C_last + 13) (by linarith)
        calc (1 / 10) * exp (-(D.h / 2) * (s - D.s_b)) + 4 * ε₀ / D.h
            ≤ 1 / D.Q + D.L ^ (C_last + 13) / D.Q := add_le_add h1' h4εh
          _ = (1 + D.L ^ (C_last + 13)) / D.Q := (add_div _ _ _).symm
          _ ≤ D.L ^ (C_last + 14) / D.Q := div_le_div_of_nonneg_right h3' hQpos.le
      calc √(adiabEY hS M_mp s (v s))
          ≤ |u_hom s| * ((1 / 10) * exp (-(D.h / 2) * (s - D.s_b)) + 4 * ε₀ / D.h) := h1
        _ ≤ |u_hom s| * (D.L ^ (C_last + 14) / D.Q) := mul_le_mul_of_nonneg_left hcomb (abs_nonneg _)
        _ = (D.L ^ (C_last + 14) / D.Q) * |u_hom s| := mul_comm _ _
    refine ⟨u_hom, ?_, ?_, ?_, ?_⟩
    · -- 1. `u_hom D.s_e = b`
      have hb_eq : bEff b = b := by simp [bEff, not_lt.2 hsup]
      dsimp [u_hom]; rw [← hsp_eq_se, hsp.2.2.1, hb_eq]
    · -- 2. `|u_hom s| ≤ exp (-(D.h * (D.s_e - s) / 2)) * |b|` on `[s_mid, D.s_e]`
      intro s hs
      have hs_be : s ∈ Icc D.s_b s_p := ⟨hsb_le_mid.trans hs.1, hsp_eq_se ▸ hs.2⟩
      obtain ⟨r_s, hrs_pos, hu_eq, hlog_bd⟩ := (halign s hs_be).2
      have hlog_ge : D.h * (D.s_e - s) / 2 ≤ -log r_s := by
        have h1 := (abs_le.1 hlog_bd).1
        have hcont_c := continuousOn_crit_aux hS M_mp hΔ_mp
        have hsig_c : ContinuousOn (critSigma S M_mp) (Icc s D.s_e) :=
          ((M_mp.κ_cont.mul hcont_c.1).congr fun w hw => by
            change M_mp.κ w * S.zOf (M_mp.κ w) (M_mp.B w) = M_mp.κ w * critZExt S M_mp w
            unfold critZExt; rw [M_mp.κExt_eq hw, M_mp.BExt_eq hw]).mono
            (Icc_subset_Icc (hsm_lt_sb.le.trans (hsb_le_mid.trans hs.1)) hsp_eq_se.symm.le)
        have hℰ_c : ContinuousOn (fun w => C_E * (M_mp.η w + critBe hS M_mp w + critBo hS M_mp w)) (Icc s D.s_e) :=
          (continuousOn_const.mul ((M_mp.η_cont.add hcont_c.2.2.2.2.1).add hcont_c.2.2.2.2.2)).mono
            (Icc_subset_Icc (hsm_lt_sb.le.trans (hsb_le_mid.trans hs.1)) hsp_eq_se.symm.le)
        have hmono := intervalIntegral.integral_mono_on (f := fun _ => D.h / 2)
          (g := fun w => critSigma S M_mp w - C_E * (M_mp.η w + critBe hS M_mp w + critBo hS M_mp w)) hs.2
          (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) hs.2)
          ((hsig_c.sub hℰ_c).intervalIntegrable_of_Icc (μ := volume) hs.2)
          fun w hw => by
            have hw_be : w ∈ Icc D.s_b D.s_e := ⟨hsb_le_mid.trans (hs.1.trans hw.1), hw.2⟩
            have hw_mp : w ∈ Icc s_m s_p := hsub_be_mp hw_be
            have hsig_eq : critSigma S M_mp w = k * D.lam w * S.zOf (k * D.lam w) (D.B w) := rfl
            have hsig_lo : D.h - δ_last ≤ critSigma S M_mp w := by
              rw [hsig_eq]
              have hls1 : |k * D.lam w * S.zOf (k * D.lam w) (D.B w) - S.sigma (k * D.lamf) 0| ≤ δ_last := (hlast_s w hw_be).2.2.1
              have hsup' : D.h ≤ S.sigma (k * D.lamf) 0 := hsup
              linarith [(abs_le.1 hls1).1, hsup']
            have hℰ_hi := (hbe_hyp w ⟨hw_be.1, hsp_eq_se ▸ hw_be.2⟩).2
            linarith
        rw [intervalIntegral.integral_const, smul_eq_mul,
          intervalIntegral.integral_sub (hsig_c.intervalIntegrable_of_Icc (μ := volume) hs.2)
            (hℰ_c.intervalIntegrable_of_Icc (μ := volume) hs.2)] at hmono
        have hs1 : ∫ w in s..s_p, critSigma S M_mp w = ∫ w in s..D.s_e, critSigma S M_mp w :=
          congrArg (fun b => ∫ w in s..b, critSigma S M_mp w) hsp_eq_se
        have hs2 : ∫ w in s..s_p, C_E * (M_mp.η w + critBe hS M_mp w + critBo hS M_mp w) =
            ∫ w in s..D.s_e, C_E * (M_mp.η w + critBe hS M_mp w + critBo hS M_mp w) :=
          congrArg (fun b => ∫ w in s..b, C_E * (M_mp.η w + critBe hS M_mp w + critBo hS M_mp w)) hsp_eq_se
        linarith [h1, hs1, hs2]
      have hrs_le : r_s ≤ exp (-(D.h * (D.s_e - s) / 2)) := by
        calc r_s = exp (log r_s) := (exp_log hrs_pos).symm
          _ ≤ exp (-(D.h * (D.s_e - s) / 2)) := exp_le_exp.2 (by linarith)
      have hb_eq : bEff b = b := by simp [bEff, not_lt.2 hsup]
      dsimp [u_hom]
      rw [hu_eq, hb_eq, abs_mul, abs_of_pos hrs_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right hrs_le (abs_nonneg _)
    · -- 3. Sharp derivative `|u' - S.sigma κ_f 0 * u_hom s| ≤ (D.L ^ C_4 / D.Q) * |u_hom s|` on `[s_mid, D.s_e]`
      intro s hs
      have hs_be : s ∈ Icc D.s_b D.s_e := hsub_mid_be hs
      have hs_mp : s ∈ Icc s_m s_p := hsub_mid_mp hs
      obtain ⟨q', P', hd_gen⟩ := hderiv_ad M_mp hΔ_mp s hs_mp
      have hv_d_mp : HasDerivWithinAt v
          (pairOp (M_mp.κ s) (opDExt hS M_mp s) (opKExt hS M_mp s) (v s) + 0) (Icc s_m s_p) s := by
        have h1 := (hsp.1 s (hsub_mp hs_mp)).mono hsub_mp
        have hD : opDExt hS M_mp s = opDExt hS M s := by
          rw [opDExt_eq hS M_mp hs_mp, opDExt_eq hS M (hsub_mp hs_mp)]; rfl
        have hK : opKExt hS M_mp s = opKExt hS M s := by
          rw [opKExt_eq hS M_mp hs_mp, opKExt_eq hS M (hsub_mp hs_mp)]; rfl
        rw [hD, hK]; exact h1
      obtain ⟨hdu, hbd1, hbd2, _⟩ := hd_gen v (fun _ => 0) hv_d_mp
      have hup0 : adiabUp hS M_mp s 0 = 0 := by
        simp [adiabUp, adiabX1, adiabX2]
      rw [hup0, add_zero] at hdu
      set u' : ℝ := critSigma S M_mp s * u_hom s +
        ((critBe hS M_mp s - critBo hS M_mp s) / 4) * u_hom s + adiabBetaY hS M_mp s q' P' (v s)
      refine ⟨u', hdu.mono hsub_mid_mp, ?_⟩
      have hls := hlast_s s hs_be
      have hsig_eq : critSigma S M_mp s = k * D.lam s * S.zOf (k * D.lam s) (D.B s) := rfl
      have hℰd_le : C_E_d * (M_mp.η s + critBe hS M_mp s + critBo hS M_mp s) ≤ ε₀ := by
        have hsum_nn : 0 ≤ M_mp.η s + critBe hS M_mp s + critBo hS M_mp s :=
          add_nonneg (add_nonneg (M_mp.η_pos s hs_mp).le (hcost_mp s hs_mp).1) (hcost_mp s hs_mp).2.2.1
        have hη_le : M_mp.η s ≤ δ_last := by
          have hmin_le1 : min 1 |S.Delta (k * D.lam s) (D.B s)| ≤ 1 := min_le_left _ _
          have hmin_pos : 0 < min 1 |S.Delta (k * D.lam s) (D.B s)| :=
            lt_min zero_lt_one (abs_pos.2 (hΔ_mp s hs_mp).ne)
          calc M_mp.η s = D.eta s := rfl
            _ ≤ D.eta s / min 1 |S.Delta (k * D.lam s) (D.B s)| :=
                le_div_iff₀ hmin_pos |>.2 (mul_le_of_le_one_right (D.eta_pos (hsub_mp hs_mp)).le hmin_le1)
            _ ≤ δ_last := hls.2.2.2
        have hbe_le : critBe hS M_mp s ≤ C_be * δ_last := by
          calc critBe hS M_mp s ≤ (C_be / min 1 |S.Delta (M_mp.κ s) (M_mp.B s)|) * M_mp.η s := (hcost_mp s hs_mp).2.1
            _ = C_be * (D.eta s / min 1 |S.Delta (k * D.lam s) (D.B s)|) := by
                change (C_be / min 1 |S.Delta (k * D.lam s) (D.B s)|) * D.eta s = _; ring
            _ ≤ C_be * δ_last := mul_le_mul_of_nonneg_left hls.2.2.2 hCbe_pos.le
        have hbo_le : critBo hS M_mp s ≤ C_K * δ_last :=
          (hcost_mp s hs_mp).2.2.2.trans (mul_le_mul_of_nonneg_left hη_le hCK_nn)
        calc C_E_d * (M_mp.η s + critBe hS M_mp s + critBo hS M_mp s)
            ≤ C_E_max * ((1 + C_be + C_K) * δ_last) :=
              mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) (by linarith) hsum_nn hCEmax_pos.le
          _ = ε₀ := by dsimp [ε₀]; ring
      have hEY_le_u : √(adiabEY hS M_mp s (v s)) ≤ |u_hom s| := by
        have h1 := (halign s ⟨hs_be.1, hsp_eq_se ▸ hs_be.2⟩).1
        have h2 : (1 / 10) * exp (-(D.h / 2) * (s - D.s_b)) + 4 * ε₀ / D.h ≤ 1 := by
          have hexp_le1 : exp (-(D.h / 2) * (s - D.s_b)) ≤ 1 := exp_le_one_iff.2 (by
            have : 0 ≤ (D.h / 2) * (s - D.s_b) := mul_nonneg (half_pos (D.h_pos hS)).le (by linarith [hs_be.1])
            linarith)
          have h4ε : 4 * ε₀ / D.h ≤ 1 / 2 := by
            rw [div_le_iff₀ (D.h_pos hS)]; linarith [hε0_le_h8]
          linarith
        exact h1.trans (mul_le_of_le_one_right (abs_nonneg _) h2)
      have hdiff_eq : u' - S.sigma κ_f 0 * u_hom s =
          (critSigma S M_mp s - S.sigma κ_f 0) * u_hom s +
            ((critBe hS M_mp s - critBo hS M_mp s) / 4) * u_hom s + adiabBetaY hS M_mp s q' P' (v s) := by
        dsimp [u']; ring
      rw [hdiff_eq]
      have htri : |(critSigma S M_mp s - S.sigma κ_f 0) * u_hom s +
          ((critBe hS M_mp s - critBo hS M_mp s) / 4) * u_hom s + adiabBetaY hS M_mp s q' P' (v s)| ≤
          |critSigma S M_mp s - S.sigma κ_f 0| * |u_hom s| +
            |(critBe hS M_mp s - critBo hS M_mp s) / 4| * |u_hom s| + |adiabBetaY hS M_mp s q' P' (v s)| := by
        calc _ ≤ |(critSigma S M_mp s - S.sigma κ_f 0) * u_hom s +
              ((critBe hS M_mp s - critBo hS M_mp s) / 4) * u_hom s| + |adiabBetaY hS M_mp s q' P' (v s)| := abs_add_le _ _
          _ ≤ |(critSigma S M_mp s - S.sigma κ_f 0) * u_hom s| +
              |((critBe hS M_mp s - critBo hS M_mp s) / 4) * u_hom s| + |adiabBetaY hS M_mp s q' P' (v s)| := by
              linarith [abs_add_le ((critSigma S M_mp s - S.sigma κ_f 0) * u_hom s)
                (((critBe hS M_mp s - critBo hS M_mp s) / 4) * u_hom s)]
          _ = _ := by rw [abs_mul, abs_mul]
      have hcoef : δ_last + (ε₀ / 2) + ε₀ ≤ D.L ^ C_4 / D.Q := by
        have hK : 1 + 2 * C_E_max * (1 + C_be + C_K) ≤ D.L := by
          have h1' : 1 + 2 * C_E_max * (1 + C_be + C_K) ≤
              100 * C_E_max * (1 + C_K + C_be) * (2 / S.lamC + 1) + 1 := by
            have : 0 ≤ C_E_max * (1 + C_K + C_be) := by positivity
            have : 0 ≤ C_E_max * (1 + C_K + C_be) * (2 / S.lamC) := by positivity
            linarith
          have h2' : 1 + 2 * C_E_max * (1 + C_be + C_K) ≤ K_big :=
            h1'.trans ((le_max_right _ _).trans (le_max_right _ _))
          linarith [hL_Kbig]
        calc δ_last + ε₀ / 2 + ε₀
            ≤ (1 + 2 * C_E_max * (1 + C_be + C_K)) * δ_last := by
              have hnn : 0 ≤ C_E_max * (1 + C_be + C_K) * δ_last := by positivity
              dsimp [ε₀]; linarith
          _ ≤ D.L * (D.L ^ C_last / D.Q) := mul_le_mul_of_nonneg_right hK (by positivity)
          _ = D.L ^ (C_last + 1) / D.Q := by
              rw [← mul_div_assoc, show D.L * D.L ^ C_last = D.L ^ (1 : ℝ) * D.L ^ C_last by rw [rpow_one],
                ← rpow_add hLpos]; congr 2; ring
          _ ≤ D.L ^ C_4 / D.Q :=
              div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le D.hL_ge ((by linarith : C_last + 1 ≤ C_last + 200).trans (le_max_left _ _))) hQpos.le
      calc _ ≤ δ_last * |u_hom s| + (ε₀ / 2) * |u_hom s| + ε₀ * |u_hom s| := by
              have h1' : |critSigma S M_mp s - S.sigma κ_f 0| * |u_hom s| ≤ δ_last * |u_hom s| :=
                mul_le_mul_of_nonneg_right (by rw [hsig_eq]; exact hls.2.2.1) (abs_nonneg _)
              have h2' : |(critBe hS M_mp s - critBo hS M_mp s) / 4| * |u_hom s| ≤ (ε₀ / 2) * |u_hom s| :=
                mul_le_mul_of_nonneg_right (hbd1.trans (div_le_div_of_nonneg_right hℰd_le two_pos.le)) (abs_nonneg _)
              have h3' : |adiabBetaY hS M_mp s q' P' (v s)| ≤ ε₀ * |u_hom s| :=
                hbd2.trans (mul_le_mul hℰd_le hEY_le_u (sqrt_nonneg _) (by positivity))
              linarith
        _ = (δ_last + ε₀ / 2 + ε₀) * |u_hom s| := by ring
        _ ≤ (D.L ^ C_4 / D.Q) * |u_hom s| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
    · -- 4. Sharp state alignment `‖v s - u_hom s • (q_f, P_f)‖ ≤ (D.L ^ C_4 / D.Q) * |u_hom s|` on `[s_mid, D.s_e]`!
      intro s hs
      have hs_be : s ∈ Icc D.s_b D.s_e := hsub_mid_be hs
      have hs_mp : s ∈ Icc s_m s_p := hsub_mid_mp hs
      have hls := hlast_s s hs_be
      have hrec := (hnorm_mp s hs_mp (v s)).1
      have hq_eq : critQExt hS M_mp s = qOfL2 hS (k * D.lam s) (D.B s) := by
        unfold critQExt; rw [M_mp.κExt_eq hs_mp, M_mp.BExt_eq hs_mp]; rfl
      have hP_eq : critPExt hS M_mp s = pOfL2 hS (k * D.lam s) (D.B s) := by
        unfold critPExt; rw [M_mp.κExt_eq hs_mp, M_mp.BExt_eq hs_mp]; rfl
      have hfac_L : C_norm / (min 1 (M_mp.κ s) * √((1 + M_mp.B s) * min 1 |S.Delta (M_mp.κ s) (M_mp.B s)|)) ≤
          D.L ^ (51 : ℝ) := by
        have hκ_ge : D.L ^ (-25 : ℝ) ≤ min 1 (M_mp.κ s) := by
          refine le_min ((rpow_le_rpow_of_exponent_le D.hL_ge (by norm_num)).trans_eq (rpow_zero _)) ?_
          calc D.L ^ (-25 : ℝ) ≤ k * D.lamf := hκf_lo
            _ ≤ k * D.lam s := mul_le_mul_of_nonneg_left (D.hlam_ge s (hsub_mp hs_mp)) hk.le
        have hΔ_ge : D.L ^ (-25 : ℝ) / 2 ≤ min 1 |S.Delta (M_mp.κ s) (M_mp.B s)| := by
          refine le_min ?_ (by
            rw [abs_of_neg (hΔ_mp s hs_mp)]
            have hΔs : S.Delta (M_mp.κ s) (M_mp.B s) ≤ -(D.L ^ (-25 : ℝ)) / 2 := hls.1
            linarith [hΔs])
          have h1 : D.L ^ (-25 : ℝ) ≤ 1 := (rpow_le_rpow_of_exponent_le D.hL_ge (by norm_num)).trans_eq (rpow_zero _)
          linarith
        have hsq_ge : D.L ^ (-25 : ℝ) / 2 ≤ √((1 + M_mp.B s) * min 1 |S.Delta (M_mp.κ s) (M_mp.B s)|) := by
          have hm1 : D.L ^ (-25 : ℝ) / 2 ≤ 1 := by
            have : D.L ^ (-25 : ℝ) ≤ 1 := (rpow_le_rpow_of_exponent_le D.hL_ge (by norm_num)).trans_eq (rpow_zero _)
            linarith
          have hsq : (D.L ^ (-25 : ℝ) / 2) ^ 2 ≤ (1 + M_mp.B s) * min 1 |S.Delta (M_mp.κ s) (M_mp.B s)| := by
            have h1 : (D.L ^ (-25 : ℝ) / 2) ^ 2 ≤ D.L ^ (-25 : ℝ) / 2 := by
              rw [sq]; exact mul_le_of_le_one_left (by positivity) hm1
            have h2 : D.L ^ (-25 : ℝ) / 2 ≤ (1 + M_mp.B s) * min 1 |S.Delta (M_mp.κ s) (M_mp.B s)| :=
              hΔ_ge.trans (le_mul_of_one_le_left (le_min zero_le_one (abs_nonneg _)) (by linarith [M_mp.B_pos s hs_mp]))
            exact h1.trans h2
          exact (sqrt_sq (by positivity : 0 ≤ D.L ^ (-25 : ℝ) / 2)).symm.trans_le (sqrt_le_sqrt hsq)
        have hden_ge : D.L ^ (-50 : ℝ) / 2 ≤
            min 1 (M_mp.κ s) * √((1 + M_mp.B s) * min 1 |S.Delta (M_mp.κ s) (M_mp.B s)|) := by
          calc D.L ^ (-50 : ℝ) / 2 = D.L ^ (-25 : ℝ) * (D.L ^ (-25 : ℝ) / 2) := by
                rw [← mul_div_assoc, ← rpow_add hLpos]; norm_num
            _ ≤ _ := mul_le_mul hκ_ge hsq_ge (by positivity) (le_min zero_le_one (M_mp.κ_pos s hs_mp).le)
        have h2Cnorm : 2 * C_norm ≤ D.L := hKbig_comp.2.2.2.2.2.1
        calc C_norm / (min 1 (M_mp.κ s) * √((1 + M_mp.B s) * min 1 |S.Delta (M_mp.κ s) (M_mp.B s)|))
            ≤ C_norm / (D.L ^ (-50 : ℝ) / 2) :=
              div_le_div_of_nonneg_left hCnorm_pos.le (by positivity) hden_ge
          _ = (2 * C_norm) * D.L ^ (50 : ℝ) := by
              rw [rpow_neg hLpos.le]; field_simp [(rpow_pos_of_pos hLpos 50).ne']
          _ ≤ D.L * D.L ^ (50 : ℝ) := mul_le_mul_of_nonneg_right h2Cnorm (rpow_nonneg hLpos.le _)
          _ = D.L ^ (51 : ℝ) := by
              rw [show D.L * D.L ^ (50 : ℝ) = D.L ^ (1 : ℝ) * D.L ^ (50 : ℝ) by rw [rpow_one],
                ← rpow_add hLpos]; congr 1; norm_num
      have hvec_diff : ‖(critQExt hS M_mp s, critPExt hS M_mp s) - (qOfL2 hS κ_f 0, pOfL2 hS κ_f 0)‖ ≤
          D.L ^ C_last / D.Q := by
        rw [hq_eq, hP_eq, Prod.norm_def]
        have hls2 : |S.zOf (k * D.lam s) (D.B s) - S.zOf κ_f 0| +
            ‖qOfL2 hS (k * D.lam s) (D.B s) - qOfL2 hS κ_f 0‖ +
            ‖pOfL2 hS (k * D.lam s) (D.B s) - pOfL2 hS κ_f 0‖ ≤ D.L ^ C_last / D.Q := hls.2.1
        have hq_d : ‖qOfL2 hS (k * D.lam s) (D.B s) - qOfL2 hS κ_f 0‖ ≤ D.L ^ C_last / D.Q := by
          linarith [hls2, abs_nonneg (S.zOf (k * D.lam s) (D.B s) - S.zOf κ_f 0),
            norm_nonneg (pOfL2 hS (k * D.lam s) (D.B s) - pOfL2 hS κ_f 0)]
        have hP_d : ‖pOfL2 hS (k * D.lam s) (D.B s) - pOfL2 hS κ_f 0‖ ≤ D.L ^ C_last / D.Q := by
          linarith [hls2, abs_nonneg (S.zOf (k * D.lam s) (D.B s) - S.zOf κ_f 0),
            norm_nonneg (qOfL2 hS (k * D.lam s) (D.B s) - qOfL2 hS κ_f 0)]
        exact max_le hq_d hP_d
      have hdecomp : v s - u_hom s • (qOfL2 hS κ_f 0, pOfL2 hS κ_f 0) =
          (v s - u_hom s • (critQExt hS M_mp s, critPExt hS M_mp s)) +
            u_hom s • ((critQExt hS M_mp s, critPExt hS M_mp s) - (qOfL2 hS κ_f 0, pOfL2 hS κ_f 0)) := by
        rw [smul_sub]; abel
      rw [hdecomp]
      have h1 : ‖v s - u_hom s • (critQExt hS M_mp s, critPExt hS M_mp s)‖ ≤
          (D.L ^ (C_last + 65) / D.Q) * |u_hom s| := by
        calc _ ≤ D.L ^ (51 : ℝ) * √(adiabEY hS M_mp s (v s)) :=
              hrec.trans (mul_le_mul_of_nonneg_right hfac_L (sqrt_nonneg _))
          _ ≤ D.L ^ (51 : ℝ) * ((D.L ^ (C_last + 14) / D.Q) * |u_hom s|) :=
              mul_le_mul_of_nonneg_left (hEY_sharp s hs) (rpow_nonneg hLpos.le _)
          _ = (D.L ^ (C_last + 65) / D.Q) * |u_hom s| := by
              rw [← mul_assoc, ← mul_div_assoc, ← rpow_add hLpos]; congr 3; ring
      have h2 : ‖u_hom s • ((critQExt hS M_mp s, critPExt hS M_mp s) - (qOfL2 hS κ_f 0, pOfL2 hS κ_f 0))‖ ≤
          (D.L ^ C_last / D.Q) * |u_hom s| := by
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right hvec_diff (abs_nonneg _)
      have hcoef : D.L ^ (C_last + 65) / D.Q + D.L ^ C_last / D.Q ≤ D.L ^ C_4 / D.Q := by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ hQpos.le
        have h3 : D.L ^ C_last ≤ D.L ^ (C_last + 65) := rpow_le_rpow_of_exponent_le D.hL_ge (by linarith)
        have h4 : D.L ^ (C_last + 65) + D.L ^ C_last ≤ D.L ^ (C_last + 66) := by
          calc D.L ^ (C_last + 65) + D.L ^ C_last
              ≤ D.L ^ (C_last + 65) + D.L ^ (C_last + 65) := by linarith
            _ = D.L ^ (C_last + 65) * 2 := by ring
            _ ≤ D.L ^ (C_last + 65) * D.L := mul_le_mul_of_nonneg_left hL_ge2 (rpow_nonneg hLpos.le _)
            _ = D.L ^ (C_last + 66) := by
                rw [show C_last + 66 = (C_last + 65) + 1 by ring, rpow_add hLpos (C_last + 65) 1, rpow_one]
        exact h4.trans (rpow_le_rpow_of_exponent_le D.hL_ge ((by linarith : C_last + 66 ≤ C_last + 200).trans (le_max_left _ _)))
      calc _ ≤ ‖v s - u_hom s • (critQExt hS M_mp s, critPExt hS M_mp s)‖ +
            ‖u_hom s • ((critQExt hS M_mp s, critPExt hS M_mp s) - (qOfL2 hS κ_f 0, pOfL2 hS κ_f 0))‖ := norm_add_le _ _
        _ ≤ (D.L ^ (C_last + 65) / D.Q + D.L ^ C_last / D.Q) * |u_hom s| := by linarith
        _ ≤ (D.L ^ C_4 / D.Q) * |u_hom s| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)

end SQG.PassageAux

