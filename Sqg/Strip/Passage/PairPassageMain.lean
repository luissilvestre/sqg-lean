/-
`sqg.tex`, Section 9 (`s:passage`, lines 1620–1895):
Unified per-mode pair passage solver `pair_passage_solver` dispatching Cases 1–4
(`Δ ≥ δ_use`, `T_c ≤ C_cut`, `-ε ≤ Δ < δ_use`, and adiabatic-mixed `Δ < -ε` with
stopping time `s_p`) for all `Q^{-3010} ≤ k ≤ 3/2`.
-/
import Sqg.Strip.Passage.PairSolver

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal RealInnerProductSpace

noncomputable section

namespace SQG.PassageAux

/-! ### Helper 1: Initial positivity `δ₀ < Δ(s₀)` and strip parameter ratios -/

/-- At `s₀`, `deltaThresh S c < S.Delta (k * D.lam D.s₀) (D.B D.s₀)` for all `Q^{-3010} ≤ k ≤ 3/2`
and `L` sufficiently large (contrapositive of `delta_le_thresh_param_bounds`). -/
lemma pair_initial_delta_gt {S : Shear} {c C cr Cr α₀ C_fr : ℝ} (hS : GoodShear S c C)
    (hcr : 0 < cr) (hCr : 0 ≤ Cr) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧
      ∀ (D : SmoothCoeffsData S cr Cr α₀ C_fr), L₀ ≤ D.L →
        ∀ {k : ℝ}, D.Q ^ (-3010 : ℝ) ≤ k → k ≤ 3 / 2 →
          deltaThresh S c < S.Delta (k * D.lam D.s₀) (D.B D.s₀) := by
  obtain ⟨L_p, hLp1, hpm⟩ := mode_param_Q_bounds (S := S) (cr := cr) (Cr := Cr) (α₀ := α₀) (C_fr := C_fr) hS hCr
  obtain ⟨_, C₁_all, _, hC1_pos, hparam⟩ := delta_le_thresh_param_bounds hS
  set K_init : ℝ := 3012 * C₁_all / cr + 2
  set L₀ : ℝ := max L_p (exp (|(0 : ℝ)| + |log (1 / K_init)| + 1))
  have hL0_ge1 : 1 ≤ L₀ := hLp1.trans (le_max_left _ _)
  refine ⟨L₀, hL0_ge1, fun D hL {k} hk_lo hk_hi => ?_⟩
  obtain ⟨hQ_ge2, _, hpar⟩ := hpm D ((le_max_left _ _).trans hL) hk_lo hk_hi
  have hQpos : 0 < D.Q := D.Q_pos
  have hk : 0 < k := lt_of_lt_of_le (rpow_pos_of_pos hQpos _) hk_lo
  have hs0_I : D.s₀ ∈ Icc D.s₀ D.s_e := left_mem_Icc.2 (D.s0_lt_se hS).le
  by_contra hle; push Not at hle
  have h1B := (hparam (mul_pos hk (D.hlam_pos D.s₀ hs0_I)) (D.hB_pos D.s₀ hs0_I).le hle).2
  have hell := (hpar D.s₀ hs0_I).2.2.1
  have hB0_sq : cr * D.Q ^ 2 ≤ D.B D.s₀ :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ D.Q_ge_one (by decide : 2 ≤ 1499)) hcr.le).trans (D.B_s0_ge hS)
  have hK_le_Q : K_init ≤ D.Q := by
    have h1 := rpow_le_mul_Q (L := D.L) (p := 0) (ε := 1 / K_init) (by positivity) ((le_max_right _ _).trans hL)
    rw [rpow_zero, ← D.hQ_eq, one_div_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < K_init)] at h1
    linarith
  have hlog_le : log D.Q ≤ D.Q := (Real.log_le_sub_one_of_pos hQpos).trans (by linarith)
  have hupper : C₁_all * ellRaw (k * D.lam D.s₀) < cr * D.Q ^ 2 := by
    have h1 : C₁_all * ellRaw (k * D.lam D.s₀) ≤ (3012 * C₁_all) * D.Q := by
      calc C₁_all * ellRaw (k * D.lam D.s₀) ≤ C₁_all * (3012 * log D.Q) :=
            mul_le_mul_of_nonneg_left hell hC1_pos.le
        _ ≤ C₁_all * (3012 * D.Q) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le (by norm_num)) hC1_pos.le
        _ = (3012 * C₁_all) * D.Q := by ring
    have h2 : 3012 * C₁_all < cr * D.Q := by
      have h0 : 3012 * C₁_all / cr < D.Q := by dsimp [K_init] at hK_le_Q; linarith
      have h0' := (div_lt_iff₀ hcr).1 h0
      rw [mul_comm D.Q cr] at h0'; exact h0'
    have h3 : (3012 * C₁_all) * D.Q < (cr * D.Q) * D.Q := mul_lt_mul_of_pos_right h2 hQpos
    have h4 : (cr * D.Q) * D.Q = cr * D.Q ^ 2 := by ring
    linarith
  linarith

/-- On any subinterval `[s₁, s₂] ⊆ [D.s₀, D.s_e]` where `|Δ| ≤ deltaThresh S c`, `λ` and `1 + B`
vary by at most fixed constants `R_κ, R_B`, so `k * λ * (1 + B) / η` is comparable to
`T_c(s_*) = Q l^{11} √(k κ(s_*)) (1 + B(s_*))` up to fixed constants `[c_Tc, C_Tc]`. -/
lemma delta_strip_param_ratios {S : Shear} {c C cr Cr α₀ C_fr : ℝ} (hS : GoodShear S c C)
    (hcr : 0 < cr) (hCr : 0 ≤ Cr) :
    ∃ c_tr R_κ R_B c_Tc C_Tc : ℝ, 0 < c_tr ∧ 1 ≤ R_κ ∧ 1 ≤ R_B ∧ 0 < c_Tc ∧ 0 < C_Tc ∧
      ∀ (D : SmoothCoeffsData S cr Cr α₀ C_fr) {k s₁ s₂ : ℝ},
        0 < k → D.s₀ ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ D.s_e →
        (∀ t ∈ Icc s₁ s₂, |S.Delta (k * D.lam t) (D.B t)| ≤ deltaThresh S c) →
        (∀ t₁ ∈ Icc s₁ s₂, ∀ t₂ ∈ Icc s₁ s₂,
          D.lam t₁ ≤ R_κ * D.lam t₂ ∧ 1 + D.B t₁ ≤ R_B * (1 + D.B t₂)) ∧
        ∀ s_star ∈ Icc s₁ s₂,
          let T_c := D.Q * D.l ^ 11 * √(k * (k * D.lam s_star)) * (1 + D.B s_star)
          ∀ t ∈ Icc s₁ s₂,
            c_Tc * T_c * D.eta t ≤ k * D.lam t * (1 + D.B t) ∧
            k * D.lam t * (1 + D.B t) ≤ C_Tc * T_c * D.eta t := by
  obtain ⟨c_tr, hctr_pos, hstrip⟩ := delta_strip_integrals (cr := cr) (Cr := Cr) hS hcr hCr
  obtain ⟨_, c₁, C₁, _, _, _, hc₁_pos, hC₁_pos, _, _, htr_p⟩ := transverse_param_bounds hS
  have hδ₀_pos : 0 < deltaThresh S c := deltaThresh_pos hS
  set R_κ : ℝ := exp (2 * deltaThresh S c / c_tr)
  have hRκ_ge1 : 1 ≤ R_κ := one_le_exp (by positivity)
  set R_ell : ℝ := 1 + 2 * deltaThresh S c / c_tr
  have hRell_ge1 : 1 ≤ R_ell := by dsimp [R_ell]; linarith [div_pos (mul_pos two_pos hδ₀_pos) hctr_pos]
  set R_B : ℝ := max 1 ((C₁ / c₁) * R_ell)
  have hRB_ge1 : 1 ≤ R_B := le_max_left _ _
  have hCr_pos : 0 < Cr + 1 := by linarith
  set c_Tc : ℝ := 1 / ((Cr + 1) * √R_κ * R_B)
  set C_Tc : ℝ := √R_κ * R_B / cr
  refine ⟨c_tr, R_κ, R_B, c_Tc, C_Tc, hctr_pos, hRκ_ge1, hRB_ge1, by positivity, by positivity,
    fun D {k s₁ s₂} hk hs1 hs12 hs2 hΔ_abs => ?_⟩
  have hsub : Icc s₁ s₂ ⊆ Icc D.s₀ D.s_e := Icc_subset_Icc hs1 hs2
  have hCr_pos' : 0 < Cr := lt_of_lt_of_le hcr D.hcr_le_Cr
  -- Step 1: `∫_{s₁}^{s₂} D.eta ≤ 2 * δ₀ / c_tr`, hence `D.lam s₁ ≤ R_κ * D.lam s₂`.
  have hlam_s12 : D.lam s₁ ≤ R_κ * D.lam s₂ := by
    rcases eq_or_lt_of_le hs12 with rfl | hlt
    · exact le_mul_of_one_le_left (D.hlam_pos s₁ (hsub (left_mem_Icc.2 le_rfl))).le hRκ_ge1
    · let M₁ := D.toSmoothMode hk hs1 hlt hs2
      have hint := (hstrip M₁ hΔ_abs).1
      have hΔ1 : S.Delta (k * D.lam s₁) (D.B s₁) ≤ deltaThresh S c := (abs_le.1 (hΔ_abs s₁ (left_mem_Icc.2 hs12))).2
      have hΔ2 : -(deltaThresh S c) ≤ S.Delta (k * D.lam s₂) (D.B s₂) := (abs_le.1 (hΔ_abs s₂ (right_mem_Icc.2 hs12))).1
      have hη_le : ∫ t in s₁..s₂, D.eta t ≤ 2 * deltaThresh S c / c_tr := by
        rw [le_div_iff₀ hctr_pos]
        have h1 : c_tr * ∫ t in s₁..s₂, D.eta t ≤ S.Delta (k * D.lam s₁) (D.B s₁) - S.Delta (k * D.lam s₂) (D.B s₂) := hint
        linarith
      -- FTC on `t ↦ log (D.lam t)` on `[s₁, s₂]`!
      have hd_log : ∀ t ∈ Icc s₁ s₂, HasDerivWithinAt (fun τ => log (D.lam τ)) (-D.eta t) (Icc s₁ s₂) t := fun t ht => by
        have hlt_pos : 0 < D.lam t := D.hlam_pos t (hsub ht)
        have h1 := ((D.hlam_deriv t (hsub ht)).mono hsub).log hlt_pos.ne'
        refine h1.congr_deriv ?_; field_simp [hlt_pos.ne']
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs12
        (fun t ht => (hd_log t ht).continuousWithinAt)
        (fun t ht => (hd_log t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
        ((D.heta_cont.mono hsub).neg.intervalIntegrable_of_Icc (μ := volume) hs12)
      rw [intervalIntegral.integral_neg] at hftc
      have hlog_diff : log (D.lam s₁) - log (D.lam s₂) ≤ 2 * deltaThresh S c / c_tr := by linarith
      have hdiv_le : D.lam s₁ / D.lam s₂ ≤ R_κ := by
        have h1 := D.hlam_pos s₁ (hsub (left_mem_Icc.2 hs12))
        have h2 := D.hlam_pos s₂ (hsub (right_mem_Icc.2 hs12))
        calc D.lam s₁ / D.lam s₂ = exp (log (D.lam s₁ / D.lam s₂)) := (exp_log (div_pos h1 h2)).symm
          _ = exp (log (D.lam s₁) - log (D.lam s₂)) := by rw [log_div h1.ne' h2.ne']
          _ ≤ R_κ := exp_le_exp.2 hlog_diff
      exact (div_le_iff₀ (D.hlam_pos s₂ (hsub (right_mem_Icc.2 hs12)))).1 hdiv_le
  have hratios : ∀ t₁ ∈ Icc s₁ s₂, ∀ t₂ ∈ Icc s₁ s₂,
      D.lam t₁ ≤ R_κ * D.lam t₂ ∧ 1 + D.B t₁ ≤ R_B * (1 + D.B t₂) := by
    intro t₁ ht₁ t₂ ht₂
    have hlam_anti := D.lam_antitone
    have hlam_ratio : D.lam t₁ ≤ R_κ * D.lam t₂ := by
      have h1 : D.lam t₁ ≤ D.lam s₁ := hlam_anti (hsub (left_mem_Icc.2 hs12)) (hsub ht₁) ht₁.1
      have h2 : D.lam s₂ ≤ D.lam t₂ := hlam_anti (hsub ht₂) (hsub (right_mem_Icc.2 hs12)) ht₂.2
      exact h1.trans (hlam_s12.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
    have hκ1_pos : 0 < k * D.lam t₁ := mul_pos hk (D.hlam_pos t₁ (hsub ht₁))
    have hκ2_pos : 0 < k * D.lam t₂ := mul_pos hk (D.hlam_pos t₂ (hsub ht₂))
    have hκ_ratio_21 : k * D.lam t₂ ≤ R_κ * (k * D.lam t₁) := by
      have h1 : D.lam t₂ ≤ D.lam s₁ := hlam_anti (hsub (left_mem_Icc.2 hs12)) (hsub ht₂) ht₂.1
      have h2 : D.lam s₂ ≤ D.lam t₁ := hlam_anti (hsub ht₁) (hsub (right_mem_Icc.2 hs12)) ht₁.2
      have h3 : D.lam t₂ ≤ R_κ * D.lam t₁ := h1.trans (hlam_s12.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
      nlinarith
    have hell_ratio : ellRaw (k * D.lam t₁) ≤ R_ell * ellRaw (k * D.lam t₂) := by
      have hlog_sub : log (1 / (k * D.lam t₁)) ≤ log (1 / (k * D.lam t₂)) + 2 * deltaThresh S c / c_tr := by
        have h1 : (1 / (k * D.lam t₁)) / (1 / (k * D.lam t₂)) = (k * D.lam t₂) / (k * D.lam t₁) := by
          field_simp [hκ1_pos.ne', hκ2_pos.ne']
        have h2 : (k * D.lam t₂) / (k * D.lam t₁) ≤ R_κ := (div_le_iff₀ hκ1_pos).2 hκ_ratio_21
        have h3 : log (1 / (k * D.lam t₁)) - log (1 / (k * D.lam t₂)) ≤ 2 * deltaThresh S c / c_tr := by
          rw [← log_div (one_div_pos.2 hκ1_pos).ne' (one_div_pos.2 hκ2_pos).ne', h1]
          calc log ((k * D.lam t₂) / (k * D.lam t₁)) ≤ log R_κ := log_le_log (div_pos hκ2_pos hκ1_pos) h2
            _ = 2 * deltaThresh S c / c_tr := log_exp _
        linarith
      have hmax : max (log (1 / (k * D.lam t₁))) 0 ≤ max (log (1 / (k * D.lam t₂))) 0 + 2 * deltaThresh S c / c_tr :=
        max_le (by linarith [le_max_left (log (1 / (k * D.lam t₂))) 0])
          (by linarith [le_max_right (log (1 / (k * D.lam t₂))) 0, div_pos (mul_pos two_pos hδ₀_pos) hctr_pos])
      have hell2_ge1 : 1 ≤ ellRaw (k * D.lam t₂) := by unfold ellRaw; linarith [le_max_right (log (1 / (k * D.lam t₂))) 0]
      unfold ellRaw at hell2_ge1 ⊢
      dsimp [R_ell]
      nlinarith [div_pos (mul_pos two_pos hδ₀_pos) hctr_pos]
    have h1B_1 := (htr_p hκ1_pos (D.hB_pos t₁ (hsub ht₁)).le (hΔ_abs t₁ ht₁)).2.1.2
    have h1B_2 := (htr_p hκ2_pos (D.hB_pos t₂ (hsub ht₂)).le (hΔ_abs t₂ ht₂)).2.1.1
    have hB_ratio : 1 + D.B t₁ ≤ R_B * (1 + D.B t₂) := by
      have h1 : 1 + D.B t₁ ≤ (C₁ / c₁) * R_ell * (1 + D.B t₂) := by
        calc 1 + D.B t₁ ≤ C₁ * ellRaw (k * D.lam t₁) := h1B_1
          _ ≤ C₁ * (R_ell * ellRaw (k * D.lam t₂)) := mul_le_mul_of_nonneg_left hell_ratio hC₁_pos.le
          _ = (C₁ / c₁) * R_ell * (c₁ * ellRaw (k * D.lam t₂)) := by field_simp [hc₁_pos.ne']
          _ ≤ (C₁ / c₁) * R_ell * (1 + D.B t₂) := mul_le_mul_of_nonneg_left h1B_2 (by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [D.hB_pos t₂ (hsub ht₂)]))
    exact ⟨hlam_ratio, hB_ratio⟩
  refine ⟨hratios, fun s_star hss => ?_⟩
  dsimp only
  intro t ht
  have hQpos : 0 < D.Q := D.Q_pos
  have hlpos : 0 < D.l := by rw [D.hl_eq]; exact rpow_pos_of_pos D.L_pos _
  have hQl : 0 < D.Q * D.l ^ 11 := mul_pos hQpos (pow_pos hlpos 11)
  have hlam_t : 0 < D.lam t := D.hlam_pos t (hsub ht)
  have hlam_s : 0 < D.lam s_star := D.hlam_pos s_star (hsub hss)
  have h1Bs_pos : 0 < 1 + D.B s_star := by linarith [D.hB_pos s_star (hsub hss)]
  have hη_bd := D.heta_bd t (hsub ht)
  have hrt_ts := hratios t ht s_star hss
  have hrt_st := hratios s_star hss t ht
  have hsq_id : ∀ x : ℝ, 0 < x → √(k * (k * x)) = k * √x := fun x hx => by
    rw [show k * (k * x) = k ^ 2 * x by ring, sqrt_mul (sq_nonneg k), sqrt_sq hk.le]
  have hsq_ts : √(D.lam t) ≤ √R_κ * √(D.lam s_star) := by
    rw [← sqrt_mul (by positivity : 0 ≤ R_κ)]; exact sqrt_le_sqrt hrt_ts.1
  have hsq_st : √(D.lam s_star) ≤ √R_κ * √(D.lam t) := by
    rw [← sqrt_mul (by positivity : 0 ≤ R_κ)]; exact sqrt_le_sqrt hrt_st.1
  have hklam_eq : k * D.lam t = k * √(D.lam t) * √(D.lam t) := by
    rw [mul_assoc, mul_self_sqrt hlam_t.le]
  constructor
  · -- Lower bound: `c_Tc * T_c * D.eta t ≤ k * D.lam t * (1 + D.B t)`
    have hη_le : D.eta t ≤ (Cr + 1) * √(D.lam t) / (D.Q * D.l ^ 11) := by
      have : Cr * √(D.lam t) ≤ (Cr + 1) * √(D.lam t) := by nlinarith [sqrt_nonneg (D.lam t)]
      exact hη_bd.2.trans (div_le_div_of_nonneg_right this hQl.le)
    have h1 : D.Q * D.l ^ 11 * √(k * (k * D.lam s_star)) * (1 + D.B s_star) * D.eta t ≤
        (Cr + 1) * √R_κ * R_B * (k * D.lam t * (1 + D.B t)) := by
      rw [hsq_id (D.lam s_star) hlam_s]
      calc D.Q * D.l ^ 11 * (k * √(D.lam s_star)) * (1 + D.B s_star) * D.eta t
          ≤ D.Q * D.l ^ 11 * (k * √(D.lam s_star)) * (1 + D.B s_star) *
              ((Cr + 1) * √(D.lam t) / (D.Q * D.l ^ 11)) :=
            mul_le_mul_of_nonneg_left hη_le (by positivity)
        _ = (Cr + 1) * k * √(D.lam s_star) * √(D.lam t) * (1 + D.B s_star) := by
            field_simp [hQl.ne']
        _ ≤ (Cr + 1) * k * (√R_κ * √(D.lam t)) * √(D.lam t) * (R_B * (1 + D.B t)) := by
            have ha : (Cr + 1) * k * √(D.lam s_star) * √(D.lam t) ≤
                (Cr + 1) * k * (√R_κ * √(D.lam t)) * √(D.lam t) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_st (by positivity)) (sqrt_nonneg _)
            exact mul_le_mul ha hrt_st.2 (by linarith [D.hB_pos s_star (hsub hss)]) (by positivity)
        _ = (Cr + 1) * √R_κ * R_B * (k * (√(D.lam t) * √(D.lam t)) * (1 + D.B t)) := by ring
        _ = (Cr + 1) * √R_κ * R_B * (k * D.lam t * (1 + D.B t)) := by rw [mul_self_sqrt hlam_t.le]
    dsimp [c_Tc]
    rw [one_div_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (Cr + 1) * √R_κ * R_B)]
    linarith
  · -- Upper bound: `k * D.lam t * (1 + D.B t) ≤ C_Tc * T_c * D.eta t`
    rw [hsq_id (D.lam s_star) hlam_s]
    calc k * D.lam t * (1 + D.B t)
        = k * √(D.lam t) * (1 + D.B t) * √(D.lam t) := by rw [hklam_eq]; ring
      _ ≤ k * (√R_κ * √(D.lam s_star)) * (R_B * (1 + D.B s_star)) * √(D.lam t) := by
          have ha : k * √(D.lam t) ≤ k * (√R_κ * √(D.lam s_star)) := mul_le_mul_of_nonneg_left hsq_ts hk.le
          have hb : k * √(D.lam t) * (1 + D.B t) ≤ k * (√R_κ * √(D.lam s_star)) * (R_B * (1 + D.B s_star)) :=
            mul_le_mul ha hrt_ts.2 (by linarith [D.hB_pos t (hsub ht)]) (by positivity)
          exact mul_le_mul_of_nonneg_right hb (sqrt_nonneg _)
      _ = (√R_κ * R_B / cr) * (D.Q * D.l ^ 11 * (k * √(D.lam s_star)) * (1 + D.B s_star)) *
            (cr * √(D.lam t) / (D.Q * D.l ^ 11)) := by field_simp [hcr.ne', hQl.ne']
      _ ≤ C_Tc * (D.Q * D.l ^ 11 * (k * √(D.lam s_star)) * (1 + D.B s_star)) * D.eta t :=
          mul_le_mul_of_nonneg_left hη_bd.1 (by positivity)

/-! ### Helper 2: Stable integral `∫_{s₀}^{s₁} η / Δ ≤ C_int * log Q` -/

/-- Whenever `δ_lo ≤ Δ` on `[D.s₀, s₁]` with `Q^{-3} ≤ δ_lo ≤ min (deltaThresh S c) 1` and
`deltaThresh S c < Δ(D.s₀)`, we have `∫_{D.s₀}^{s₁} η / Δ ≤ (C_fr / δ_use + 3 / c_tr) * log Q`. -/
lemma stable_eta_div_delta_int {S : Shear} {c C cr Cr α₀ C_fr : ℝ} (hS : GoodShear S c C)
    (hcr : 0 < cr) (hCr : 0 ≤ Cr) :
    ∃ C_int : ℝ, 0 ≤ C_int ∧
      ∀ (D : SmoothCoeffsData S cr Cr α₀ C_fr) {k s₁ δ_lo : ℝ},
        0 < k → D.s₀ < s₁ → s₁ ≤ D.s_e →
        D.Q ^ (-3 : ℝ) ≤ δ_lo → δ_lo ≤ min (deltaThresh S c) 1 →
        deltaThresh S c < S.Delta (k * D.lam D.s₀) (D.B D.s₀) →
        (∀ t ∈ Icc D.s₀ s₁, δ_lo ≤ S.Delta (k * D.lam t) (D.B t)) →
        (∫ t in D.s₀..s₁, D.eta t / S.Delta (k * D.lam t) (D.B t)) ≤ C_int * log D.Q := by
  obtain ⟨c_tr, hctr_pos, hstrip⟩ := delta_strip_integrals (cr := cr) (Cr := Cr) hS hcr hCr
  set δ_use : ℝ := min (deltaThresh S c) 1
  have hδuse_pos : 0 < δ_use := lt_min (deltaThresh_pos hS) zero_lt_one
  set C_int : ℝ := max 0 (C_fr / δ_use + 3 / c_tr)
  refine ⟨C_int, le_max_left _ _, fun D {k s₁ δ_lo} hk hs01 hs1e hδlo hδhi hΔ0 hΔ_ge => ?_⟩
  have hQpos : 0 < D.Q := D.Q_pos
  have hδlo_pos : 0 < δ_lo := lt_of_lt_of_le (rpow_pos_of_pos hQpos _) hδlo
  let M := D.toSmoothMode hk le_rfl (D.s0_lt_se hS) le_rfl
  let M₁ := D.toSmoothMode hk le_rfl hs01 hs1e
  have hsub1 : Icc D.s₀ s₁ ⊆ Icc D.s₀ D.s_e := Icc_subset_Icc le_rfl hs1e
  have hΔ_cont : ContinuousOn (fun t => S.Delta (k * D.lam t) (D.B t)) (Icc D.s₀ s₁) :=
    (show ContinuousOn (fun t => S.Delta (M₁.κExt t) (M₁.BExt t)) (Icc D.s₀ s₁) from
      fun t ht => (continuousAt_deltaExt hS M₁ ht).continuousWithinAt).congr fun t ht => by
      change S.Delta (k * D.lam t) (D.B t) = S.Delta (M₁.κExt t) (M₁.BExt t)
      rw [M₁.κExt_eq ht, M₁.BExt_eq ht]; rfl
  have hηΔ_cont : ContinuousOn (fun t => D.eta t / S.Delta (k * D.lam t) (D.B t)) (Icc D.s₀ s₁) :=
    (D.heta_cont.mono hsub1).div hΔ_cont fun t ht => (lt_of_lt_of_le hδlo_pos (hΔ_ge t ht)).ne'
  -- Helper: on any `[D.s₀, u] ⊆ [D.s₀, s₁]` where `Δ ≥ δ_use`, `∫_{D.s₀}^u η / Δ ≤ (C_fr / δ_use) * log D.Q`.
  have hhigh_int : ∀ u ∈ Icc D.s₀ s₁, (∀ t ∈ Icc D.s₀ u, δ_use ≤ S.Delta (k * D.lam t) (D.B t)) →
      ∫ t in D.s₀..u, D.eta t / S.Delta (k * D.lam t) (D.B t) ≤ (C_fr / δ_use) * log D.Q := by
    intro u hu hge_u
    have hsub_u : Icc D.s₀ u ⊆ Icc D.s₀ s₁ := Icc_subset_Icc le_rfl hu.2
    have hmono := intervalIntegral.integral_mono_on
      (f := fun t => D.eta t / S.Delta (k * D.lam t) (D.B t))
      (g := fun t => (1 / δ_use) * D.eta t) hu.1
      ((hηΔ_cont.mono hsub_u).intervalIntegrable_of_Icc (μ := volume) hu.1)
      (((D.heta_cont.mono (hsub_u.trans hsub1)).const_mul (1 / δ_use)).intervalIntegrable_of_Icc (μ := volume) hu.1)
      fun t ht => by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (D.eta_pos (hsub1 (hsub_u ht))).le hδuse_pos (hge_u t ht)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hη_u : ∫ t in D.s₀..u, D.eta t ≤ C_fr * log D.Q := by
      have hu_le : u ≤ D.s_e := hu.2.trans hs1e
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        ((D.heta_cont.mono (Icc_subset_Icc le_rfl hu_le)).intervalIntegrable_of_Icc (μ := volume) hu.1)
        ((D.heta_cont.mono (Icc_subset_Icc hu.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) hu_le)
      have hnn : 0 ≤ ∫ t in u..D.s_e, D.eta t :=
        intervalIntegral.integral_nonneg hu_le fun t ht => (D.eta_pos ⟨hu.1.trans ht.1, ht.2⟩).le
      linarith [D.hint_eta]
    calc _ ≤ (1 / δ_use) * (C_fr * log D.Q) := hmono.trans (mul_le_mul_of_nonneg_left hη_u (by positivity))
      _ = (C_fr / δ_use) * log D.Q := by ring
  have hlogQ_nn : 0 ≤ log D.Q := log_nonneg D.Q_ge_one
  rcases le_or_gt δ_use (S.Delta (k * D.lam s₁) (D.B s₁)) with hge | hlt
  · -- `Δ(s₁) ≥ δ_use`, so `Δ ≥ δ_use` on ALL of `[D.s₀, s₁]`!
    have hall : ∀ t ∈ Icc D.s₀ s₁, δ_use ≤ S.Delta (k * D.lam t) (D.B t) := fun t ht => by
      by_contra hlt_t; push Not at hlt_t
      have hbad := delta_le_after_hit hS hcr hCr M₁
        (by rw [abs_of_pos hδuse_pos]; exact min_le_left _ _) ht (right_mem_Icc.2 hs01.le) ht.2 hlt_t.le
      -- Wait: `hlt_t.le` gives `Δ(s₁) ≤ δ_use` (not `<`)! Instead use `delta_crossing_unique` or check:
      -- actually `delta_le_after_hit` with `a := S.Delta (k * D.lam t) (D.B t)`?
      -- Wait: if `|Δ(t)| ≤ δ₀`, `a = Δ(t) < δ_use`, so `Δ(s₁) ≤ Δ(t) < δ_use`!
      have hta_abs : |S.Delta (M₁.κ t) (M₁.B t)| ≤ deltaThresh S c := by
        have hpos_t : 0 < S.Delta (M₁.κ t) (M₁.B t) := lt_of_lt_of_le hδlo_pos (hΔ_ge t ht)
        rw [abs_of_pos hpos_t]; exact hlt_t.le.trans (min_le_left _ _)
      have hbad2 : S.Delta (k * D.lam s₁) (D.B s₁) ≤ S.Delta (k * D.lam t) (D.B t) :=
        delta_le_after_hit hS hcr hCr M₁ hta_abs ht (right_mem_Icc.2 hs01.le) ht.2 le_rfl
      linarith
    have h1 := hhigh_int s₁ (right_mem_Icc.2 hs01.le) hall
    have h2 : C_fr / δ_use ≤ C_int :=
      (by linarith [div_pos (by norm_num : (0 : ℝ) < 3) hctr_pos] : C_fr / δ_use ≤ C_fr / δ_use + 3 / c_tr).trans (le_max_right _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hlogQ_nn)
  · -- `Δ(s₁) < δ_use < Δ(D.s₀)`: split at unique `s_d ∈ (D.s₀, s₁)` with `Δ(s_d) = δ_use`!
    have hδuse_abs : |δ_use| ≤ deltaThresh S c := by rw [abs_of_pos hδuse_pos]; exact min_le_left _ _
    have hΔ0_ge : δ_use ≤ S.Delta (M₁.κ D.s₀) (M₁.B D.s₀) := (min_le_left _ _).trans hΔ0.le
    obtain ⟨s_d, hsd_I, hsd_eq, hsd_lt, hsd_gt⟩ := delta_crossing_unique hS hcr hCr M₁ hδuse_abs hΔ0_ge hlt.le
    have hsd_lt_s1 : s_d < s₁ := lt_of_le_of_ne hsd_I.2 fun heq => by
      have h1 : S.Delta (k * D.lam s_d) (D.B s_d) = δ_use := hsd_eq
      rw [heq] at h1; linarith
    have hhi_sd : ∀ t ∈ Icc D.s₀ s_d, δ_use ≤ S.Delta (k * D.lam t) (D.B t) := fun t ht => by
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · exact hsd_eq.ge
      · exact (hsd_lt t ⟨ht.1, ht.2.trans hsd_I.2⟩ ht_lt).le
    have hpart1 := hhigh_int s_d hsd_I hhi_sd
    let M₂ := D.toSmoothMode hk hsd_I.1 hsd_lt_s1 hs1e
    have hstrip_abs : ∀ t ∈ Icc s_d s₁, |S.Delta (M₂.κ t) (M₂.B t)| ≤ deltaThresh S c := fun t ht => by
      have ht1 : t ∈ Icc D.s₀ s₁ := ⟨hsd_I.1.trans ht.1, ht.2⟩
      have hpos : 0 < S.Delta (M₂.κ t) (M₂.B t) := lt_of_lt_of_le hδlo_pos (hΔ_ge t ht1)
      rw [abs_of_pos hpos]
      rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
      · exact hsd_eq.le.trans (min_le_left _ _)
      · exact (hsd_gt t ht1 ht_gt).le.trans (min_le_left _ _)
    have hstrip_pos : ∀ t ∈ Icc s_d s₁, 0 < S.Delta (M₂.κ t) (M₂.B t) := fun t ht =>
      lt_of_lt_of_le hδlo_pos (hΔ_ge t ⟨hsd_I.1.trans ht.1, ht.2⟩)
    have hpart2_raw := (hstrip M₂ hstrip_abs).2 hstrip_pos
    have hpart2 : ∫ t in s_d..s₁, D.eta t / S.Delta (k * D.lam t) (D.B t) ≤ (3 / c_tr) * log D.Q := by
      have hratio : S.Delta (M₂.κ s_d) (M₂.B s_d) / S.Delta (M₂.κ s₁) (M₂.B s₁) ≤ D.Q ^ (3 : ℝ) := by
        have hnum : S.Delta (M₂.κ s_d) (M₂.B s_d) ≤ 1 := hsd_eq.le.trans (min_le_right _ _)
        have hden : D.Q ^ (-3 : ℝ) ≤ S.Delta (M₂.κ s₁) (M₂.B s₁) := hδlo.trans (hΔ_ge s₁ (right_mem_Icc.2 hs01.le))
        calc S.Delta (M₂.κ s_d) (M₂.B s_d) / S.Delta (M₂.κ s₁) (M₂.B s₁)
            ≤ 1 / D.Q ^ (-3 : ℝ) := div_le_div₀ zero_le_one hnum (rpow_pos_of_pos hQpos _) hden
          _ = D.Q ^ (3 : ℝ) := by rw [one_div, ← rpow_neg hQpos.le, neg_neg]
      have hlog : log (S.Delta (M₂.κ s_d) (M₂.B s_d) / S.Delta (M₂.κ s₁) (M₂.B s₁)) ≤ 3 * log D.Q := by
        calc _ ≤ log (D.Q ^ (3 : ℝ)) := log_le_log (div_pos (hstrip_pos s_d (left_mem_Icc.2 hsd_lt_s1.le))
              (hstrip_pos s₁ (right_mem_Icc.2 hsd_lt_s1.le))) hratio
          _ = 3 * log D.Q := by rw [log_rpow hQpos]
      calc ∫ t in s_d..s₁, D.eta t / S.Delta (k * D.lam t) (D.B t)
          ≤ (1 / c_tr) * log (S.Delta (M₂.κ s_d) (M₂.B s_d) / S.Delta (M₂.κ s₁) (M₂.B s₁)) := hpart2_raw
        _ ≤ (1 / c_tr) * (3 * log D.Q) := mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = (3 / c_tr) * log D.Q := by ring
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      ((hηΔ_cont.mono (Icc_subset_Icc le_rfl hsd_I.2)).intervalIntegrable_of_Icc (μ := volume) hsd_I.1)
      ((hηΔ_cont.mono (Icc_subset_Icc hsd_I.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) hsd_I.2)
    have hsum : ∫ t in D.s₀..s₁, D.eta t / S.Delta (k * D.lam t) (D.B t) ≤ (C_fr / δ_use + 3 / c_tr) * log D.Q := by
      linarith
    exact hsum.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hlogQ_nn)

/-! ### Helper 3: Unified Cases 1–4 pair passage solver -/

set_option maxHeartbeats 1600000 in
/-- **Unified per-mode pair passage solver (`sqg.tex` §§9.1–9.6):**
for all `L ≥ L₀` and `Q^{-3010} ≤ k ≤ 3/2`, produces an anchor `(s_anc, v_anc)` (either `(s₀, 0)`
in Cases 1–3 or `(s_-, (q(s_-), P(s_-)))` in Case 4) and a linear ODE solver `(vSol, c_anc)` on
ALL of `[D.s₀, D.s_e]` with weighted `L²` + anchor bounds `≤ Q^{C_pass} (|b| + ∫ ‖g‖ / wt)` and,
when supercritical (`D.h ≤ S.sigma (k * D.lamf) 0`), sharp `[s_mid, D.s_e]` homogeneous alignment. -/
theorem pair_passage_solver {S : Shear} {c C cr Cr α₀ C_fr : ℝ} (hS : GoodShear S c C)
    (hcr : 0 < cr) (hCr : 0 ≤ Cr) (hα₀ : 0 < α₀) (hCfr : 0 ≤ C_fr) :
    ∃ C_pass L₀ : ℝ, 0 < C_pass ∧ 1 ≤ L₀ ∧
      ∀ (D : SmoothCoeffsData S cr Cr α₀ C_fr), L₀ ≤ D.L →
        ∀ {k : ℝ} (hk_lo : D.Q ^ (-3010 : ℝ) ≤ k), k ≤ 3 / 2 →
          let κ_f := k * D.lamf
          let hk : 0 < k := lt_of_lt_of_le (rpow_pos_of_pos D.Q_pos _) hk_lo
          let M := D.toSmoothMode hk le_rfl (D.s0_lt_se hS) le_rfl
          ∃ (s_anc : ℝ)
            (v_anc : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi)
            (vSol : (ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) → ℝ →
                  ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi)
            (c_anc : (ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) → ℝ → ℝ),
            s_anc ∈ Icc D.s₀ D.s_b ∧
            (v_anc = 0 ∨ (S.Delta (k * D.lam s_anc) (D.B s_anc) < 0 ∧
              v_anc = (qOfL2 hS (k * D.lam s_anc) (D.B s_anc), pOfL2 hS (k * D.lam s_anc) (D.B s_anc)))) ∧
            -- 1. Linearity in `(g, b)`
            (∀ (g₁ g₂ : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) (b₁ b₂ t : ℝ),
              ContinuousOn g₁ (Icc D.s₀ D.s_e) → ContinuousOn g₂ (Icc D.s₀ D.s_e) →
              c_anc (fun τ => g₁ τ + t • g₂ τ) (b₁ + t * b₂) = c_anc g₁ b₁ + t * c_anc g₂ b₂ ∧
              ∀ s ∈ Icc D.s₀ D.s_e,
                vSol (fun τ => g₁ τ + t • g₂ τ) (b₁ + t * b₂) s = vSol g₁ b₁ s + t • vSol g₂ b₂ s) ∧
            -- 2. ODE, anchor value, anchor bound, and weighted `L²` bound on ALL of `[D.s₀, D.s_e]`
            (∀ (g : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) (b : ℝ),
              ContinuousOn g (Icc D.s₀ D.s_e) →
              (∀ s ∈ Icc D.s₀ D.s_e, HasDerivWithinAt (vSol g b)
                (pairOp (M.κ s) (opDExt hS M s) (opKExt hS M s) (vSol g b s) + g s) (Icc D.s₀ D.s_e) s) ∧
              vSol g b s_anc = c_anc g b • v_anc ∧
              |c_anc g b| / D.wt s_anc ≤ D.Q ^ C_pass * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) ∧
              ∀ s ∈ Icc D.s₀ D.s_e,
                ‖vSol g b s‖ / D.wt s ≤ D.Q ^ C_pass * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ)) ∧
            -- 3. Supercritical homogeneous `[s_mid, D.s_e]` sharp alignment
            (D.h ≤ S.sigma κ_f 0 → ∀ b : ℝ,
              let s_mid := (D.s_b + D.s_e) / 2
              ∃ u_hom : ℝ → ℝ,
                u_hom D.s_e = b ∧
                (∀ s ∈ Icc s_mid D.s_e, |u_hom s| ≤ exp (-(D.h * (D.s_e - s) / 2)) * |b|) ∧
                (∀ s ∈ Icc s_mid D.s_e, ∃ u' : ℝ,
                  HasDerivWithinAt u_hom u' (Icc s_mid D.s_e) s ∧
                  |u' - S.sigma κ_f 0 * u_hom s| ≤ (D.L ^ C_pass / D.Q) * |u_hom s|) ∧
                (∀ s ∈ Icc s_mid D.s_e,
                  ‖vSol (fun _ => 0) b s - u_hom s • (qOfL2 hS κ_f 0, pOfL2 hS κ_f 0)‖ ≤
                    (D.L ^ C_pass / D.Q) * |u_hom s|)) := by
  -- Gather all fixed constants independent of `L, D, k`
  obtain ⟨L_p, hLp1, hpm⟩ := mode_param_Q_bounds (S := S) (cr := cr) (Cr := Cr) (α₀ := α₀) (C_fr := C_fr) hS hCr
  obtain ⟨L_init, hLinit1, hinit⟩ := pair_initial_delta_gt (S := S) (cr := cr) (Cr := Cr) (α₀ := α₀) (C_fr := C_fr) hS hcr hCr
  obtain ⟨c_tr, R_κ, R_B, c_Tc, C_Tc, hctr_pos, hRκ_ge1, hRB_ge1, hcTc_pos, hCTc_pos, hratios⟩ :=
    delta_strip_param_ratios (S := S) (cr := cr) (Cr := Cr) (α₀ := α₀) (C_fr := C_fr) hS hcr hCr
  obtain ⟨C_int, hCint_nn, hint_st⟩ :=
    stable_eta_div_delta_int (S := S) (cr := cr) (Cr := Cr) (α₀ := α₀) (C_fr := C_fr) hS hcr hCr
  obtain ⟨K₀, C₁_all, hK0_pos, hC1all_pos, hparam_all⟩ := delta_le_thresh_param_bounds hS
  obtain ⟨c_n, C_n, c_dp, C_dp, hcn_pos, _, hcdp_pos, hCdp_pos, hz_near, hz_deep⟩ := crit_z_sharp_bounds hS
  obtain ⟨C_be, C_K, hCbe_pos, hCK_nn, hcost⟩ := crit_cost_bounds (cr := cr) hS hCr
  obtain ⟨C_E_out, hCEout_pos, hcase4_gen⟩ :=
    pair_case4_adiabatic_solver (S := S) (cr := cr) (Cr := Cr) (α₀ := α₀) (C_fr := C_fr) hS hcr hCr hα₀ hCfr
  obtain ⟨C_last, L_last, hClast_pos, hLlast1, hlast⟩ :=
    terminal_supercritical_bounds (S := S) (cr := cr) (Cr := Cr) (α₀ := α₀) (C_fr := C_fr) hS hCfr
  obtain ⟨L_sub, hLsub1, hsub_ext⟩ :=
    pair_subcritical_extend (S := S) (cr := cr) (Cr := Cr) (α₀ := α₀) (C_fr := C_fr) hS hα₀
  -- Define regime thresholds `(C_0, C_stop, C_post, C_cut)` explicitly in terms of `C_E_out`!
  set δ₀ : ℝ := deltaThresh S c
  have hδ₀_pos : 0 < δ₀ := deltaThresh_pos hS
  set δ_use : ℝ := min δ₀ 1
  have hδuse_pos : 0 < δ_use := lt_min hδ₀_pos zero_lt_one
  set M_δ : ℝ := max 1 δ₀
  have hMδ_ge1 : 1 ≤ M_δ := le_max_left _ _
  set C_0 : ℝ := max 1 (100 * C_E_out * M_δ * (1 + C_be + C_K) / (c_n * c_Tc))
  have hC0_ge1 : 1 ≤ C_0 := le_max_left _ _
  set C_stop : ℝ := max 1 (100 * C_E_out * (1 + C_be / δ_use + C_K) * (Cr + 1) / c_dp)
  have hCstop_ge1 : 1 ≤ C_stop := le_max_left _ _
  set C_post : ℝ := (16 * C_dp / cr) * C_stop
  have hCpost_pos : 0 < C_post := by positivity
  set C_cut : ℝ := max ((4 * C_0 / δ_use) ^ (3 / 2 : ℝ) + 1)
    ((2 * C_dp * √R_κ * R_B / (c_n * √δ₀)) * C_stop + 1)
  have hCcut_pos : 0 < C_cut := by
    have : 0 < (4 * C_0 / δ_use) ^ (3 / 2 : ℝ) + 1 := by positivity
    exact lt_of_lt_of_le this (le_max_left _ _)
  -- Obtain subinterval & Case 4 solvers for these exact constants!
  obtain ⟨C_st, L_st, hCst_pos, hLst1, hstab⟩ :=
    pair_stable_subinterval_bound (S := S) (cr := cr) (Cr := Cr) (α₀ := α₀) (C_fr := C_fr) hS hCr hCfr C_int hCint_nn
  obtain ⟨C_cr, L_cr, hCcr_pos, hLcr1, hcross⟩ :=
    pair_crossing_subinterval_bound (S := S) (cr := cr) (Cr := Cr) (α₀ := α₀) (C_fr := C_fr) hS hcr hCr C_0 C_Tc hC0_ge1 hCTc_pos
  obtain ⟨C_td, L_td, hCtd_pos, hLtd1, htail⟩ :=
    pair_taildirect_subinterval_bound (S := S) (cr := cr) (Cr := Cr) (α₀ := α₀) (C_fr := C_fr) hS hcr hCr R_κ C_cut hRκ_ge1 hCcut_pos
  obtain ⟨C_4, L_4, hC4_pos, hL4_ge1, hcase4⟩ :=
    hcase4_gen C_0 C_Tc C_int C_post hC0_ge1 hCTc_pos hCint_nn
  -- Final exponent `C_pass` and threshold `L₀`
  set C_pass : ℝ := max C_4 (C_st + C_cr + C_td + 10)
  have hCpass_pos : 0 < C_pass := lt_of_lt_of_le hC4_pos (le_max_left _ _)
  set K_Tc : ℝ := √((3 / 2) * K₀) * C₁_all * 3012 + 1
  have hKTc_pos : 0 < K_Tc := by positivity
  set L_Tc : ℝ := exp (|(11 : ℝ)| + |log (1 / K_Tc)| + 1)
  set L_sup1 : ℝ := exp (|(50 : ℝ)| + |log (1 / (C_cut + C_stop + 1))| + 1)
  set L_sup2 : ℝ := exp (|(125 / 3 : ℝ) / (2 / 3 : ℝ)| + |log ((1 / (4 * C_0)) ^ (2 / 3 : ℝ)⁻¹)| + 1)
  set L₀ : ℝ := max (max (max L_p L_init) (max L_last L_sub))
    (max (max (max L_st L_cr) (max L_td L_4))
      (max L_Tc (max L_sup1 L_sup2)))
  have hL0_ge1 : 1 ≤ L₀ :=
    hLp1.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨C_pass, L₀, hCpass_pos, hL0_ge1, fun D hL {k} hk_lo hk_hi => ?_⟩
  dsimp only
  have hQpos : 0 < D.Q := D.Q_pos
  have hLpos : 0 < D.L := D.L_pos
  have hQ_ge1 : 1 ≤ D.Q := D.Q_ge_one
  have hk : 0 < k := lt_of_lt_of_le (rpow_pos_of_pos hQpos _) hk_lo
  -- Extract sub-thresholds
  have hL_p : L_p ≤ D.L := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL
  have hL_init : L_init ≤ D.L := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL
  have hL_last : L_last ≤ D.L := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hL
  have hL_sub : L_sub ≤ D.L := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hL
  have hL_st : L_st ≤ D.L := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL
  have hL_cr : L_cr ≤ D.L := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL
  have hL_td : L_td ≤ D.L := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL
  have hL_4 : L_4 ≤ D.L := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL
  have hL_Tc : L_Tc ≤ D.L := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL
  have hL_sup1 : L_sup1 ≤ D.L := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL
  have hL_sup2 : L_sup2 ≤ D.L := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL
  obtain ⟨hQ_ge2, _, hpar⟩ := hpm D hL_p hk_lo hk_hi
  have hΔ0_gt : δ₀ < S.Delta (k * D.lam D.s₀) (D.B D.s₀) := hinit D hL_init hk_lo hk_hi
  set κ_f := k * D.lamf
  let M := D.toSmoothMode hk le_rfl (D.s0_lt_se hS) le_rfl
  set s' := if S.sigma κ_f 0 < D.h then D.s_b else D.s_e
  have hs0_lt_s' : D.s₀ < s' := by dsimp [s']; split_ifs; exact D.hs0_lt_sb; exact D.s0_lt_se hS
  have hs'_le_se : s' ≤ D.s_e := by dsimp [s']; split_ifs; exact (D.sb_lt_se hS).le; exact le_rfl
  let M' := D.toSmoothMode hk le_rfl hs0_lt_s' hs'_le_se
  -- Clean wrappers around `delta_crossing_unique` and `delta_le_after_hit` using plain `k * D.lam t` & `D.B t`!
  have hcross_Δ : ∀ {a : ℝ}, |a| ≤ δ₀ → a ≤ S.Delta (k * D.lam D.s₀) (D.B D.s₀) →
      S.Delta (k * D.lam s') (D.B s') ≤ a →
      ∃ t_a ∈ Icc D.s₀ s',
        S.Delta (k * D.lam t_a) (D.B t_a) = a ∧
        (∀ t ∈ Icc D.s₀ s', t < t_a → a < S.Delta (k * D.lam t) (D.B t)) ∧
        (∀ t ∈ Icc D.s₀ s', t_a < t → S.Delta (k * D.lam t) (D.B t) < a) :=
    fun ha hlo hhi => delta_crossing_unique hS hcr hCr M' ha hlo hhi
  have hafter_Δ : ∀ {a t₁ t₂ : ℝ}, |a| ≤ δ₀ →
      t₁ ∈ Icc D.s₀ s' → t₂ ∈ Icc D.s₀ s' → t₁ ≤ t₂ →
      S.Delta (k * D.lam t₁) (D.B t₁) ≤ a → S.Delta (k * D.lam t₂) (D.B t₂) ≤ a :=
    fun ha ht₁ ht₂ hle hΔ₁ => delta_le_after_hit hS hcr hCr M' ha ht₁ ht₂ hle hΔ₁
  have hΔ_s0_gt : δ_use < S.Delta (k * D.lam D.s₀) (D.B D.s₀) := lt_of_le_of_lt (min_le_left _ _) hΔ0_gt
  have hQ_add1 : ∀ a : ℝ, 0 ≤ a → D.Q ^ a + 1 ≤ D.Q ^ (a + 1) := fun a ha => by
    have h1 : 1 ≤ D.Q ^ a := one_le_rpow hQ_ge1 ha
    calc D.Q ^ a + 1 ≤ D.Q ^ a + D.Q ^ a := by linarith
      _ = D.Q ^ a * 2 := by ring
      _ ≤ D.Q ^ a * D.Q := mul_le_mul_of_nonneg_left hQ_ge2 (rpow_nonneg hQpos.le _)
      _ = D.Q ^ (a + 1) := by rw [rpow_add hQpos, rpow_one]
  -- Helper: package a subcritical (`σ_f < h`) `[D.s₀, D.s_b]` unweighted solver anchored at `(D.s₀, 0)`!
  have hsub_pack : S.sigma κ_f 0 < D.h →
      ∀ {C_sb : ℝ}, 0 ≤ C_sb → C_sb + 2 ≤ C_pass →
      (∀ (v g : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi),
        ContinuousOn g (Icc D.s₀ D.s_e) → v D.s₀ = 0 →
        (∀ t ∈ Icc D.s₀ D.s_e, HasDerivWithinAt v
          (pairOp (M.κ t) (opDExt hS M t) (opKExt hS M t) (v t) + g t) (Icc D.s₀ D.s_e) t) →
        ∀ s ∈ Icc D.s₀ D.s_b, ‖v s‖ ≤ D.Q ^ C_sb * ∫ τ in D.s₀..D.s_b, ‖g τ‖) →
      ∃ (s_anc : ℝ) (v_anc : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi)
        (vSol : (ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) → ℝ →
              ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi)
        (c_anc : (ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) → ℝ → ℝ),
        s_anc ∈ Icc D.s₀ D.s_b ∧
        (v_anc = 0 ∨ (S.Delta (k * D.lam s_anc) (D.B s_anc) < 0 ∧
          v_anc = (qOfL2 hS (k * D.lam s_anc) (D.B s_anc), pOfL2 hS (k * D.lam s_anc) (D.B s_anc)))) ∧
        (∀ g₁ g₂ b₁ b₂ t, ContinuousOn g₁ (Icc D.s₀ D.s_e) → ContinuousOn g₂ (Icc D.s₀ D.s_e) →
          c_anc (fun τ => g₁ τ + t • g₂ τ) (b₁ + t * b₂) = c_anc g₁ b₁ + t * c_anc g₂ b₂ ∧
          ∀ s ∈ Icc D.s₀ D.s_e,
            vSol (fun τ => g₁ τ + t • g₂ τ) (b₁ + t * b₂) s = vSol g₁ b₁ s + t • vSol g₂ b₂ s) ∧
        (∀ g b, ContinuousOn g (Icc D.s₀ D.s_e) →
          (∀ s ∈ Icc D.s₀ D.s_e, HasDerivWithinAt (vSol g b)
            (pairOp (M.κ s) (opDExt hS M s) (opKExt hS M s) (vSol g b s) + g s) (Icc D.s₀ D.s_e) s) ∧
          vSol g b s_anc = c_anc g b • v_anc ∧
          |c_anc g b| / D.wt s_anc ≤ D.Q ^ C_pass * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) ∧
          ∀ s ∈ Icc D.s₀ D.s_e,
            ‖vSol g b s‖ / D.wt s ≤ D.Q ^ C_pass * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ)) ∧
        (D.h ≤ S.sigma κ_f 0 → ∀ b : ℝ,
          let s_mid := (D.s_b + D.s_e) / 2
          ∃ u_hom : ℝ → ℝ, u_hom D.s_e = b ∧
            (∀ s ∈ Icc s_mid D.s_e, |u_hom s| ≤ exp (-(D.h * (D.s_e - s) / 2)) * |b|) ∧
            (∀ s ∈ Icc s_mid D.s_e, ∃ u' : ℝ,
              HasDerivWithinAt u_hom u' (Icc s_mid D.s_e) s ∧
              |u' - S.sigma κ_f 0 * u_hom s| ≤ (D.L ^ C_pass / D.Q) * |u_hom s|) ∧
            (∀ s ∈ Icc s_mid D.s_e,
              ‖vSol (fun _ => 0) b s - u_hom s • (qOfL2 hS κ_f 0, pOfL2 hS κ_f 0)‖ ≤
                (D.L ^ C_pass / D.Q) * |u_hom s|)) := by
    intro hsub_lt C_sb hCsb_nn hCsb_le hbd_sb
    have hs0_I : D.s₀ ∈ Icc D.s₀ D.s_e := left_mem_Icc.2 (D.s0_lt_se hS).le
    open Classical in
    let vSol : (ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) → ℝ →
        ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi := fun g _ =>
      if hg : ContinuousOn g (Icc D.s₀ D.s_e) then (pair_ode_solve_global hS M hs0_I hg 0).choose else fun _ => 0
    have hv_spec : ∀ g b (hg : ContinuousOn g (Icc D.s₀ D.s_e)),
        vSol g b D.s₀ = 0 ∧
        (∀ s ∈ Icc D.s₀ D.s_e, HasDerivWithinAt (vSol g b)
          (pairOp (M.κ s) (opDExt hS M s) (opKExt hS M s) (vSol g b s) + g s) (Icc D.s₀ D.s_e) s) ∧
        (∀ w, w D.s₀ = 0 →
          (∀ s ∈ Icc D.s₀ D.s_e, HasDerivWithinAt w
            (pairOp (M.κ s) (opDExt hS M s) (opKExt hS M s) (w s) + g s) (Icc D.s₀ D.s_e) s) →
          ∀ s ∈ Icc D.s₀ D.s_e, w s = vSol g b s) := fun g b hg => by
      have hsp := (pair_ode_solve_global hS M hs0_I hg 0).choose_spec
      have heq : vSol g b = (pair_ode_solve_global hS M hs0_I hg 0).choose := by
        dsimp only [vSol]; rw [dite_eq_left_of_eq_true (eq_true hg)]
      rw [heq]; exact ⟨hsp.2.1, hsp.2.2.1, hsp.2.2.2⟩
    refine ⟨D.s₀, 0, vSol, fun _ _ => 0, left_mem_Icc.2 D.hs0_lt_sb.le, Or.inl rfl, ?_, ?_,
      fun hge => absurd hge (not_le.2 hsub_lt)⟩
    · intro g₁ g₂ b₁ b₂ t hg₁ hg₂
      have hg12 : ContinuousOn (fun τ => g₁ τ + t • g₂ τ) (Icc D.s₀ D.s_e) := hg₁.add (hg₂.const_smul t)
      have h1 := hv_spec g₁ b₁ hg₁
      have h2 := hv_spec g₂ b₂ hg₂
      have h12 := hv_spec (fun τ => g₁ τ + t • g₂ τ) (b₁ + t * b₂) hg12
      refine ⟨by ring, fun s hs => (h12.2.2 (fun τ => vSol g₁ b₁ τ + t • vSol g₂ b₂ τ)
        (by rw [h1.1, h2.1, smul_zero, add_zero])
        (fun τ hτ => ((h1.2.1 τ hτ).add ((h2.2.1 τ hτ).const_smul t)).congr_deriv
          (by rw [map_add, map_smul, smul_add]; abel)) s hs).symm⟩
    · intro g b hg
      have hsp := hv_spec g b hg
      have hgw_cont : ContinuousOn (fun τ => ‖g τ‖ / D.wt τ) (Icc D.s₀ D.s_e) :=
        hg.norm.div D.wt_continuous.continuousOn fun τ _ => (D.wt_pos τ).ne'
      have hgw_nn : 0 ≤ ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ :=
        intervalIntegral.integral_nonneg (D.s0_lt_se hS).le fun τ _ => div_nonneg (norm_nonneg _) (D.wt_pos τ).le
      have hgw_sb : ∫ τ in D.s₀..D.s_b, ‖g τ‖ / D.wt τ ≤ ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          ((hgw_cont.mono (Icc_subset_Icc le_rfl (D.sb_lt_se hS).le)).intervalIntegrable_of_Icc (μ := volume) D.hs0_lt_sb.le)
          ((hgw_cont.mono (Icc_subset_Icc D.hs0_lt_sb.le le_rfl)).intervalIntegrable_of_Icc (μ := volume) (D.sb_lt_se hS).le)
        have hnn : 0 ≤ ∫ τ in D.s_b..D.s_e, ‖g τ‖ / D.wt τ :=
          intervalIntegral.integral_nonneg (D.sb_lt_se hS).le fun τ _ => div_nonneg (norm_nonneg _) (D.wt_pos τ).le
        linarith
      have hwt_sb : ∀ s ∈ Icc D.s₀ D.s_b,
          ‖vSol g b s‖ / D.wt s ≤ D.Q ^ C_sb * (|b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ) := fun s hs => by
        rw [D.wt_const_on_Icc_sb hS hs.2]
        have h1 := div_le_div_of_nonneg_right (hbd_sb (vSol g b) g hg hsp.1 hsp.2.1 s hs) (D.wt_pos D.s_b).le
        rw [mul_div_assoc, ← intervalIntegral.integral_div] at h1
        have hcongr : ∫ τ in D.s₀..D.s_b, ‖g τ‖ / D.wt D.s_b = ∫ τ in D.s₀..D.s_b, ‖g τ‖ / D.wt τ :=
          intervalIntegral.integral_congr fun τ hτ => by
            rw [uIcc_of_le D.hs0_lt_sb.le] at hτ; rw [D.wt_const_on_Icc_sb hS hτ.2]
        rw [hcongr] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg b]) (rpow_nonneg hQpos.le _))
      refine ⟨hsp.2.1, by simp [hsp.1], by simp [mul_nonneg (rpow_nonneg hQpos.le _) (add_nonneg (abs_nonneg _) hgw_nn)],
        fun s hs => ?_⟩
      have hext := hsub_ext D hL_sub hk_lo hk_hi hsub_lt (rpow_nonneg hQpos.le _) hg hsp.2.1
        (by linarith [abs_nonneg b]) hwt_sb s hs
      have hfac : D.Q * (D.Q ^ C_sb + 1) ≤ D.Q ^ C_pass := by
        calc D.Q * (D.Q ^ C_sb + 1) ≤ D.Q * D.Q ^ (C_sb + 1) :=
              mul_le_mul_of_nonneg_left (hQ_add1 C_sb hCsb_nn) hQpos.le
          _ = D.Q ^ (C_sb + 2) := by
              rw [show D.Q * D.Q ^ (C_sb + 1) = D.Q ^ (1 : ℝ) * D.Q ^ (C_sb + 1) by rw [rpow_one],
                ← rpow_add hQpos]; congr 1; ring
          _ ≤ D.Q ^ C_pass := rpow_le_rpow_of_exponent_le hQ_ge1 hCsb_le
      exact hext.trans (mul_le_mul_of_nonneg_right hfac (add_nonneg (abs_nonneg _) hgw_nn))
  -- Split Case 1 vs Cases 2–4 depending on `δ_use ≤ Δ(s')`!
  by_cases hcase1 : δ_use ≤ S.Delta (k * D.lam s') (D.B s')
  · -- **CASE 1 (`δ_use ≤ Δ(s')`):** forces `σ_f < h` (`s' = D.s_b`) and `Δ ≥ δ_use` on `[D.s₀, D.s_b]`!
    have hsub_lt : S.sigma κ_f 0 < D.h := by
      by_contra hge; push Not at hge
      have hse : s' = D.s_e := by simp [s', not_lt.2 hge]
      obtain ⟨_, _, _, hls⟩ := hlast D hL_last hk hk_hi hge
      have hbad := (hls D.s_e (right_mem_Icc.2 (D.sb_lt_se hS).le)).1
      rw [hse] at hcase1; linarith [rpow_pos_of_pos hLpos (-25 : ℝ)]
    have hs'_eq_sb : s' = D.s_b := by simp [s', hsub_lt]
    rw [hs'_eq_sb] at hcase1
    have hΔ_ge : ∀ t ∈ Icc D.s₀ D.s_b, δ_use ≤ S.Delta (k * D.lam t) (D.B t) := fun t ht => by
      by_contra hlt; push Not at hlt
      rcases lt_or_ge (0 : ℝ) (S.Delta (k * D.lam t) (D.B t)) with hpt | hnt
      · have habs : |S.Delta (k * D.lam t) (D.B t)| ≤ δ₀ := by rw [abs_of_pos hpt]; exact hlt.le.trans (min_le_left _ _)
        have hbad := hafter_Δ habs (hs'_eq_sb.symm ▸ ht) (right_mem_Icc.2 hs0_lt_s'.le) (hs'_eq_sb.symm ▸ ht.2) le_rfl
        rw [hs'_eq_sb] at hbad; linarith
      · have hbad := hafter_Δ (by rw [abs_zero]; exact hδ₀_pos.le) (hs'_eq_sb.symm ▸ ht) (right_mem_Icc.2 hs0_lt_s'.le) (hs'_eq_sb.symm ▸ ht.2) hnt
        rw [hs'_eq_sb] at hbad; linarith
    have hδ_Q3 : D.Q ^ (-3 : ℝ) ≤ δ_use := by
      have h1 : 1 / δ_use ≤ D.Q := by
        -- `C_cut ≥ (4 * C_0 / δ_use)^{3/2} ≥ 4 / δ_use ≥ 1 / δ_use`, and `L_sup1` gives `C_cut + C_stop + 1 ≤ D.Q`!
        have hL50 : D.L ^ (50 : ℝ) ≤ (1 / (C_cut + C_stop + 1)) * D.Q := by
          rw [D.hQ_eq]; exact rpow_le_mul_Q (by positivity) hL_sup1
        have h1L : 1 ≤ D.L ^ (50 : ℝ) := one_le_rpow D.hL_ge (by norm_num)
        have hC_le_Q : C_cut + C_stop + 1 ≤ D.Q := by
          have h2 : 1 ≤ (1 / (C_cut + C_stop + 1)) * D.Q := h1L.trans hL50
          rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : 0 < C_cut + C_stop + 1)] at h2; linarith
        have h4 : 1 / δ_use ≤ (4 * C_0 / δ_use) ^ (3 / 2 : ℝ) := by
          have hge1 : 1 ≤ 4 * C_0 / δ_use := by
            rw [one_le_div hδuse_pos]; linarith [min_le_right δ₀ 1]
          have h1' : 1 / δ_use ≤ 4 * C_0 / δ_use := div_le_div_of_nonneg_right (by linarith) hδuse_pos.le
          exact h1'.trans ((rpow_one _).symm.trans_le (rpow_le_rpow_of_exponent_le hge1 (by norm_num)))
        have h5 : 1 / δ_use ≤ C_cut := h4.trans ((by linarith : _ ≤ (4 * C_0 / δ_use) ^ (3 / 2 : ℝ) + 1).trans (le_max_left _ _))
        linarith
      calc D.Q ^ (-3 : ℝ) ≤ D.Q ^ (-1 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
        _ = 1 / D.Q := by rw [rpow_neg_one, one_div]
        _ ≤ δ_use := (div_le_iff₀ hQpos).2 (by have := (div_le_iff₀ hδuse_pos).1 h1; linarith)
    have hint1 := hint_st D hk D.hs0_lt_sb (D.sb_lt_se hS).le hδ_Q3 le_rfl hΔ0_gt hΔ_ge
    refine hsub_pack hsub_lt hCst_pos.le ((by linarith : C_st + 2 ≤ C_st + C_cr + C_td + 10).trans (le_max_right _ _))
      fun v g hg hv0 hv_d s hs => ?_
    have hst_s := hstab D hL_st hk_lo hk_hi le_rfl D.hs0_lt_sb (D.sb_lt_se hS).le
      (left_mem_Icc.2 D.hs0_lt_sb.le) hδ_Q3 (min_le_right _ _) hΔ_ge hint1 hg hv_d s hs
    simpa [hv0] using hst_s
  · -- `Δ(s') < δ_use`: obtain unique `s_δ ∈ (D.s₀, s')` (`Δ = δ_use`), define `s_*` and `T_c`!
    push Not at hcase1
    have hδ_abs : |δ_use| ≤ δ₀ := by rw [abs_of_pos hδuse_pos]; exact min_le_left _ _
    obtain ⟨s_δ, hsδ_I, hsδ_eq, hsδ_lt, hsδ_gt⟩ := hcross_Δ hδ_abs hΔ_s0_gt.le hcase1.le
    have hs0_lt_sδ : D.s₀ < s_δ := lt_of_le_of_ne hsδ_I.1 fun heq => by rw [← heq] at hsδ_eq; linarith
    have hsδ_lt_s' : s_δ < s' := lt_of_le_of_ne hsδ_I.2 fun heq => by rw [heq] at hsδ_eq; linarith
    -- Define `s_* ∈ [s_δ, s']`: root `Δ = 0` if `Δ(s') ≤ 0`, else `s'` (always `0 ≤ Δ(s_*)`)!
    have hs_star_ex : ∃ s_star ∈ Icc s_δ s', |S.Delta (k * D.lam s_star) (D.B s_star)| ≤ δ_use ∧
        0 ≤ S.Delta (k * D.lam s_star) (D.B s_star) ∧
        ∀ t ∈ Icc s_δ s_star, |S.Delta (k * D.lam t) (D.B t)| ≤ δ_use := by
      rcases le_or_gt (S.Delta (k * D.lam s') (D.B s')) 0 with hle0 | hgt0
      · obtain ⟨s_star, hss_I0, hss_eq, hss_lt, hss_gt⟩ :=
          hcross_Δ (by rw [abs_zero]; exact hδ₀_pos.le) (by linarith [hΔ_s0_gt, hδuse_pos]) hle0
        have hsδ_le_ss : s_δ ≤ s_star := by
          by_contra hlt; push Not at hlt
          have := hss_gt s_δ hsδ_I hlt; linarith
        refine ⟨s_star, ⟨hsδ_le_ss, hss_I0.2⟩, by rw [hss_eq, abs_zero]; exact hδuse_pos.le,
          hss_eq.ge, fun t ht => ?_⟩
        have ht_ge0 : 0 ≤ S.Delta (k * D.lam t) (D.B t) := by
          rcases eq_or_lt_of_le ht.2 with rfl | hlt; exact hss_eq.ge; exact (hss_lt t ⟨hsδ_I.1.trans ht.1, ht.2.trans hss_I0.2⟩ hlt).le
        have ht_le : S.Delta (k * D.lam t) (D.B t) ≤ δ_use := by
          rcases eq_or_lt_of_le ht.1 with rfl | hgt; exact hsδ_eq.le; exact (hsδ_gt t ⟨hsδ_I.1.trans ht.1, ht.2.trans hss_I0.2⟩ hgt).le
        rw [abs_of_nonneg ht_ge0]; exact ht_le
      · refine ⟨s', right_mem_Icc.2 hsδ_lt_s'.le, by rw [abs_of_pos hgt0]; exact hcase1.le, hgt0.le, fun t ht => ?_⟩
        have ht_le : S.Delta (k * D.lam t) (D.B t) ≤ δ_use := by
          rcases eq_or_lt_of_le ht.1 with rfl | hgt; exact hsδ_eq.le; exact (hsδ_gt t ⟨hsδ_I.1.trans ht.1, ht.2⟩ hgt).le
        have ht_ge0 : 0 ≤ S.Delta (k * D.lam t) (D.B t) := by
          by_contra hnt; push Not at hnt
          have hbad := hafter_Δ (by rw [abs_zero]; exact hδ₀_pos.le)
            ⟨hsδ_I.1.trans ht.1, ht.2⟩ (right_mem_Icc.2 hs0_lt_s'.le) ht.2 hnt.le
          linarith
        rw [abs_of_nonneg ht_ge0]; exact ht_le
    obtain ⟨s_star, hss_I, hss_Δ, hss_ge0, hΔ_δs⟩ := hs_star_ex
    set T_c : ℝ := D.Q * D.l ^ 11 * √(k * (k * D.lam s_star)) * (1 + D.B s_star)
    have hss_all : s_star ∈ Icc D.s₀ D.s_e := ⟨hsδ_I.1.trans hss_I.1, hss_I.2.trans hs'_le_se⟩
    have hl_pos : 0 < D.l := by rw [D.hl_eq]; exact rpow_pos_of_pos hLpos _
    have hTc_pos : 0 < T_c := by
      have := D.hlam_pos s_star hss_all; have := D.hB_pos s_star hss_all; positivity
    -- Upper bound `T_c ≤ D.Q ^ 3` (so `ε = C_0 * T_c ^ (-2/3) ≥ Q^{-2} ≥ Q^{-3}`!)
    have hTc_le_Q3 : T_c ≤ D.Q ^ (3 : ℝ) := by
      have hss_Δ0 : S.Delta (k * D.lam s_star) (D.B s_star) ≤ δ₀ := (abs_le.1 hss_Δ).2.trans (min_le_left _ _)
      have hκs_pos : 0 < k * D.lam s_star := mul_pos hk (D.hlam_pos s_star hss_all)
      obtain ⟨hκs_le, h1Bs_le⟩ := hparam_all hκs_pos (D.hB_pos s_star hss_all).le hss_Δ0
      have hell_le : ellRaw (k * D.lam s_star) ≤ 3012 * log D.Q := (hpar s_star hss_all).2.2.1
      have hlog_le : log D.Q ≤ D.Q := (Real.log_le_sub_one_of_pos hQpos).trans (by linarith)
      have hl11_le : D.l ^ 11 ≤ D.L ^ (11 : ℝ) := by
        have hl_le : D.l ≤ D.L := by
          rw [D.hl_eq]; exact (rpow_le_rpow_of_exponent_le D.hL_ge (by norm_num : (4 / 5 : ℝ) ≤ 1)).trans_eq (rpow_one D.L)
        calc D.l ^ 11 ≤ D.L ^ 11 := pow_le_pow_left₀ hl_pos.le hl_le 11
          _ = D.L ^ (11 : ℝ) := by rw [← rpow_natCast]; norm_num
      have hL11_Q : D.L ^ (11 : ℝ) ≤ (1 / K_Tc) * D.Q := by
        rw [D.hQ_eq]; exact rpow_le_mul_Q (by positivity) hL_Tc
      have hsq_le : √(k * (k * D.lam s_star)) ≤ √((3 / 2) * K₀) :=
        sqrt_le_sqrt (mul_le_mul hk_hi hκs_le hκs_pos.le (by norm_num))
      have h1B_Q : 1 + D.B s_star ≤ C₁_all * 3012 * D.Q := by
        calc 1 + D.B s_star ≤ C₁_all * (3012 * log D.Q) := h1Bs_le.trans (mul_le_mul_of_nonneg_left hell_le hC1all_pos.le)
          _ ≤ C₁_all * (3012 * D.Q) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le (by norm_num)) hC1all_pos.le
          _ = C₁_all * 3012 * D.Q := by ring
      have hK_le : √((3 / 2) * K₀) * (C₁_all * 3012) ≤ K_Tc := by dsimp [K_Tc]; linarith
      calc T_c ≤ D.Q * D.L ^ (11 : ℝ) * √((3 / 2) * K₀) * (C₁_all * 3012 * D.Q) := by
            have ha := mul_le_mul_of_nonneg_left hl11_le hQpos.le
            have hb := mul_le_mul ha hsq_le (sqrt_nonneg _) (by positivity)
            exact mul_le_mul hb h1B_Q (by linarith [D.hB_pos s_star hss_all]) (by positivity)
        _ = (√((3 / 2) * K₀) * (C₁_all * 3012)) * D.L ^ (11 : ℝ) * (D.Q * D.Q) := by ring
        _ ≤ K_Tc * ((1 / K_Tc) * D.Q) * (D.Q * D.Q) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hK_le hL11_Q (rpow_nonneg hLpos.le _) hKTc_pos.le) (by positivity)
        _ = D.Q ^ (3 : ℕ) := by field_simp [hKTc_pos.ne']
        _ = D.Q ^ (3 : ℝ) := by rw [← rpow_natCast]; norm_num
    set ε : ℝ := C_0 * T_c ^ (-2 / 3 : ℝ)
    have hε_pos : 0 < ε := by positivity
    have hε_lo : D.Q ^ (-3 : ℝ) ≤ ε := by
      have hQ3_pow : (D.Q ^ (3 : ℝ)) ^ (-2 / 3 : ℝ) = D.Q ^ (-2 : ℝ) := by
        rw [← rpow_mul hQpos.le]; congr 1; norm_num
      have h1 : D.Q ^ (-2 : ℝ) ≤ T_c ^ (-2 / 3 : ℝ) := by
        rw [← hQ3_pow]
        exact rpow_le_rpow_of_nonpos hTc_pos hTc_le_Q3 (by norm_num)
      calc D.Q ^ (-3 : ℝ) ≤ D.Q ^ (-2 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
        _ ≤ 1 * T_c ^ (-2 / 3 : ℝ) := by linarith
        _ ≤ C_0 * T_c ^ (-2 / 3 : ℝ) := mul_le_mul_of_nonneg_right hC0_ge1 (rpow_nonneg hTc_pos.le _)
    have hδ_Q3 : D.Q ^ (-3 : ℝ) ≤ δ_use := by
      have hL50 : D.L ^ (50 : ℝ) ≤ (1 / (C_cut + C_stop + 1)) * D.Q := by
        rw [D.hQ_eq]; exact rpow_le_mul_Q (by positivity) hL_sup1
      have hC_le_Q : C_cut + C_stop + 1 ≤ D.Q := by
        have h2 : 1 ≤ (1 / (C_cut + C_stop + 1)) * D.Q := (one_le_rpow D.hL_ge (by norm_num)).trans hL50
        rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : 0 < C_cut + C_stop + 1)] at h2; linarith
      have h4 : 1 / δ_use ≤ C_cut := by
        have hge1 : 1 ≤ 4 * C_0 / δ_use := by rw [one_le_div hδuse_pos]; linarith [min_le_right δ₀ 1]
        have h1' : 1 / δ_use ≤ 4 * C_0 / δ_use := div_le_div_of_nonneg_right (by linarith) hδuse_pos.le
        exact (h1'.trans ((rpow_one _).symm.trans_le (rpow_le_rpow_of_exponent_le hge1 (by norm_num : (1 : ℝ) ≤ 3 / 2)))).trans
          ((by linarith : _ ≤ (4 * C_0 / δ_use) ^ (3 / 2 : ℝ) + 1).trans (le_max_left _ _))
      calc D.Q ^ (-3 : ℝ) ≤ D.Q ^ (-1 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
        _ = 1 / D.Q := by rw [rpow_neg_one, one_div]
        _ ≤ δ_use := (div_le_iff₀ hQpos).2 (by have := (div_le_iff₀ hδuse_pos).1 (by linarith : 1 / δ_use ≤ D.Q); linarith)
    -- Supercritical properties (`D.h ≤ S.sigma κ_f 0 → C_cut < T_c ∧ (∀ t ∈ [s_b, s_e], Δ(t) < -ε) ∧ C_stop < calT(s_e)`)!
    have hsup_props : D.h ≤ S.sigma κ_f 0 →
        C_cut < T_c ∧ (∀ t ∈ Icc D.s_b D.s_e, S.Delta (k * D.lam t) (D.B t) < -ε) ∧
        C_stop < calT D.Q D.l k (fun t => k * D.lam t) D.B D.s_e := by
      intro hsup
      obtain ⟨hκf_lo, hk_L25, _, hls⟩ := hlast D hL_last hk hk_hi hsup
      have hl_ge1 : 1 ≤ D.l := by rw [D.hl_eq]; exact one_le_rpow D.hL_ge (by norm_num)
      have hL50_Q : C_cut + C_stop + 1 ≤ D.Q * D.L ^ (-50 : ℝ) := by
        have h1 : D.L ^ (50 : ℝ) ≤ (1 / (C_cut + C_stop + 1)) * D.Q := by
          rw [D.hQ_eq]; exact rpow_le_mul_Q (by positivity) hL_sup1
        have h2 := mul_le_mul_of_nonneg_right h1 (rpow_nonneg hLpos.le (-50 : ℝ))
        have h3 : D.L ^ (50 : ℝ) * D.L ^ (-50 : ℝ) = 1 := by rw [← rpow_add hLpos]; norm_num
        rw [h3, mul_assoc, one_div_mul_eq_div, le_div_iff₀ (by positivity : 0 < C_cut + C_stop + 1)] at h2
        linarith
      have hTc_lo : D.Q * D.L ^ (-25 : ℝ) ≤ T_c := by
        have hκs_ge : D.L ^ (-25 : ℝ) ≤ k * D.lam s_star :=
          hκf_lo.trans (mul_le_mul_of_nonneg_left (D.hlam_ge s_star hss_all) hk.le)
        have hsq_ge : D.L ^ (-25 : ℝ) ≤ √(k * (k * D.lam s_star)) := by
          have h1 : (D.L ^ (-25 : ℝ)) ^ 2 ≤ k * (k * D.lam s_star) := by
            rw [sq]; exact mul_le_mul hk_L25 hκs_ge (rpow_nonneg hLpos.le _) hk.le
          exact (sqrt_sq (rpow_nonneg hLpos.le _)).symm.trans_le (sqrt_le_sqrt h1)
        have h1B_ge : 1 ≤ 1 + D.B s_star := by linarith [D.hB_pos s_star hss_all]
        have hl11_ge : 1 ≤ D.l ^ 11 := one_le_pow₀ hl_ge1
        calc D.Q * D.L ^ (-25 : ℝ) = D.Q * 1 * D.L ^ (-25 : ℝ) * 1 := by ring
          _ ≤ D.Q * D.l ^ 11 * √(k * (k * D.lam s_star)) * (1 + D.B s_star) :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hl11_ge hQpos.le) hsq_ge (rpow_nonneg hLpos.le _) (by positivity))
                h1B_ge zero_le_one (by positivity)
      have hTc_gt : C_cut < T_c := by
        have h1 : D.Q * D.L ^ (-50 : ℝ) ≤ D.Q * D.L ^ (-25 : ℝ) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le D.hL_ge (by norm_num)) hQpos.le
        linarith
      have hε_small : ε < D.L ^ (-25 : ℝ) / 2 := by
        have h1 : T_c ^ (-2 / 3 : ℝ) ≤ (D.Q * D.L ^ (-25 : ℝ)) ^ (-2 / 3 : ℝ) :=
          rpow_le_rpow_of_nonpos (by positivity) hTc_lo (by norm_num)
        have h2 : (D.Q * D.L ^ (-25 : ℝ)) ^ (-2 / 3 : ℝ) = D.Q ^ (-2 / 3 : ℝ) * D.L ^ (50 / 3 : ℝ) := by
          rw [mul_rpow hQpos.le (rpow_nonneg hLpos.le _), ← rpow_mul hLpos.le]; congr 2; norm_num
        have h3 : D.L ^ (125 / 3 : ℝ) ≤ (1 / (4 * C_0)) * D.Q ^ (2 / 3 : ℝ) := by
          rw [D.hQ_eq]
          exact rpow_le_mul_Q_rpow (by positivity) (by norm_num) hL_sup2
        have h4 : C_0 * (D.Q ^ (-2 / 3 : ℝ) * D.L ^ (50 / 3 : ℝ)) ≤ D.L ^ (-25 : ℝ) / 4 := by
          have h5 := mul_le_mul_of_nonneg_right h3 (rpow_nonneg hQpos.le (-2 / 3 : ℝ))
          have hQ_cancel : D.Q ^ (2 / 3 : ℝ) * D.Q ^ (-2 / 3 : ℝ) = 1 := by rw [← rpow_add hQpos]; norm_num
          rw [mul_assoc, hQ_cancel, mul_one] at h5
          have h6 := mul_le_mul_of_nonneg_right h5 (rpow_nonneg hLpos.le (-25 : ℝ))
          have hL_comb : D.L ^ (125 / 3 : ℝ) * D.L ^ (-25 : ℝ) = D.L ^ (50 / 3 : ℝ) := by
            rw [← rpow_add hLpos]; congr 1; norm_num
          -- Wait: we want `L^(50/3) * Q^(-2/3) ≤ (1/(4 C_0)) * L^(-25)`! Multiply `h3` by `Q^(-2/3) * L^(-25)` directly!
          have h7 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h3 (rpow_nonneg hQpos.le (-2 / 3 : ℝ))) (rpow_nonneg hLpos.le (-25 : ℝ))
          have h8 : D.L ^ (125 / 3 : ℝ) * D.Q ^ (-2 / 3 : ℝ) * D.L ^ (-25 : ℝ) =
              D.Q ^ (-2 / 3 : ℝ) * D.L ^ (50 / 3 : ℝ) := by
            calc _ = D.Q ^ (-2 / 3 : ℝ) * (D.L ^ (125 / 3 : ℝ) * D.L ^ (-25 : ℝ)) := by ring
              _ = D.Q ^ (-2 / 3 : ℝ) * D.L ^ (50 / 3 : ℝ) := by rw [hL_comb]
          have h9 : (1 / (4 * C_0)) * D.Q ^ (2 / 3 : ℝ) * D.Q ^ (-2 / 3 : ℝ) * D.L ^ (-25 : ℝ) =
              (1 / (4 * C_0)) * D.L ^ (-25 : ℝ) := by
            rw [mul_assoc (1 / (4 * C_0)), hQ_cancel, mul_one]
          rw [h8, h9] at h7
          calc C_0 * (D.Q ^ (-2 / 3 : ℝ) * D.L ^ (50 / 3 : ℝ))
              ≤ C_0 * ((1 / (4 * C_0)) * D.L ^ (-25 : ℝ)) := mul_le_mul_of_nonneg_left h7 (by positivity)
            _ = D.L ^ (-25 : ℝ) / 4 := by field_simp [(by positivity : (0 : ℝ) < C_0).ne']
        have hε_le : ε ≤ D.L ^ (-25 : ℝ) / 4 := by
          calc ε ≤ C_0 * (D.Q ^ (-2 / 3 : ℝ) * D.L ^ (50 / 3 : ℝ)) := by
                rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
            _ ≤ D.L ^ (-25 : ℝ) / 4 := h4
        linarith [rpow_pos_of_pos hLpos (-25 : ℝ)]
      have hΔ_be : ∀ t ∈ Icc D.s_b D.s_e, S.Delta (k * D.lam t) (D.B t) < -ε := fun t ht => by
        have h1 : S.Delta (k * D.lam t) (D.B t) ≤ -(D.L ^ (-25 : ℝ)) / 2 := (hls t ht).1
        linarith
      have hcalT_se : C_stop < calT D.Q D.l k (fun t => k * D.lam t) D.B D.s_e := by
        unfold calT
        have hse_I : D.s_e ∈ Icc D.s₀ D.s_e := right_mem_Icc.2 (D.s0_lt_se hS).le
        have hκse : D.L ^ (-25 : ℝ) ≤ k * D.lam D.s_e :=
          hκf_lo.trans (mul_le_mul_of_nonneg_left (D.hlam_ge D.s_e hse_I) hk.le)
        have hvt_ge : D.L ^ (-50 : ℝ) ≤ vartheta (k * D.lam D.s_e) (D.B D.s_e) := by
          unfold vartheta
          refine le_min ((rpow_le_rpow_of_exponent_le D.hL_ge (by norm_num)).trans_eq (rpow_zero _)) ?_
          have hell_ge1 : 1 ≤ ell (k * D.lam D.s_e) := by unfold ell; linarith [le_max_right (log (1 / (k * D.lam D.s_e))) 0]
          have hsq : D.L ^ (-50 : ℝ) ≤ (k * D.lam D.s_e) ^ 2 := by
            have h1 := pow_le_pow_left₀ (rpow_nonneg hLpos.le _) hκse 2
            rwa [← rpow_natCast (D.L ^ (-25 : ℝ)) 2, ← rpow_mul hLpos.le, show (-25 : ℝ) * ((2 : ℕ) : ℝ) = -50 by norm_num] at h1
          have h1 : D.L ^ (-50 : ℝ) ≤ (k * D.lam D.s_e) ^ 2 * ell (k * D.lam D.s_e) :=
            hsq.trans (le_mul_of_one_le_right (sq_nonneg _) hell_ge1)
          linarith [D.hB_pos D.s_e hse_I]
        have hell_ge1 : 1 ≤ ellRaw (k * D.lam D.s_e) := by unfold ellRaw; linarith [le_max_right (log (1 / (k * D.lam D.s_e))) 0]
        have h1B_ge1 : 1 ≤ 1 + D.B D.s_e := by linarith [D.hB_pos D.s_e hse_I]
        have hprod : (D.L ^ (-50 : ℝ)) ^ 2 ≤ k * (k * D.lam D.s_e) * (1 + D.B D.s_e) *
            ellRaw (k * D.lam D.s_e) * vartheta (k * D.lam D.s_e) (D.B D.s_e) := by
          have h1 : D.L ^ (-50 : ℝ) ≤ k * (k * D.lam D.s_e) := by
            calc D.L ^ (-50 : ℝ) = D.L ^ (-25 : ℝ) * D.L ^ (-25 : ℝ) := by rw [← rpow_add hLpos]; norm_num
              _ ≤ k * (k * D.lam D.s_e) := mul_le_mul hk_L25 hκse (rpow_nonneg hLpos.le _) hk.le
          have h1_nn : 0 ≤ k * (k * D.lam D.s_e) := by have := D.hlam_pos D.s_e hse_I; positivity
          have h2 : D.L ^ (-50 : ℝ) ≤ k * (k * D.lam D.s_e) * (1 + D.B D.s_e) * ellRaw (k * D.lam D.s_e) :=
            (h1.trans (le_mul_of_one_le_right h1_nn h1B_ge1)).trans
              (le_mul_of_one_le_right (mul_nonneg h1_nn (by linarith)) hell_ge1)
          rw [sq]
          exact mul_le_mul h2 hvt_ge (rpow_nonneg hLpos.le _) (mul_nonneg (mul_nonneg h1_nn (by linarith)) (by linarith))
        have hsq : D.L ^ (-50 : ℝ) ≤ √(k * (k * D.lam D.s_e) * (1 + D.B D.s_e) *
            ellRaw (k * D.lam D.s_e) * vartheta (k * D.lam D.s_e) (D.B D.s_e)) :=
          (sqrt_sq (rpow_nonneg hLpos.le _)).symm.trans_le (sqrt_le_sqrt hprod)
        have hl11_ge : 1 ≤ D.l ^ 11 := one_le_pow₀ hl_ge1
        have hge : D.Q * D.L ^ (-50 : ℝ) ≤ D.Q * D.l ^ 11 * √(k * (k * D.lam D.s_e) * (1 + D.B D.s_e) *
            ellRaw (k * D.lam D.s_e) * vartheta (k * D.lam D.s_e) (D.B D.s_e)) := by
          calc D.Q * D.L ^ (-50 : ℝ) = D.Q * 1 * D.L ^ (-50 : ℝ) := by ring
            _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hl11_ge hQpos.le) hsq (rpow_nonneg hLpos.le _) (by positivity)
        linarith
      exact ⟨hTc_gt, hΔ_be, hcalT_se⟩
    -- Dispatch Cases 2, 3, 4!
    by_cases hcase2 : T_c ≤ C_cut
    · -- **CASE 2 (`T_c ≤ C_cut`):** forces `σ_f < h` (`s' = D.s_b`), stable on `[s₀, s_δ]` + tail-direct on `[s_δ, s_b]`!
      have hsub_lt : S.sigma κ_f 0 < D.h := by
        by_contra hge; push Not at hge; linarith [(hsup_props hge).1]
      have hs'_eq_sb : s' = D.s_b := by simp [s', hsub_lt]
      have hsδ_lt_sb : s_δ < D.s_b := hs'_eq_sb ▸ hsδ_lt_s'
      have hΔ_s0δ : ∀ t ∈ Icc D.s₀ s_δ, δ_use ≤ S.Delta (k * D.lam t) (D.B t) := fun t ht => by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact hsδ_eq.ge
        · exact (hsδ_lt t ⟨ht.1, ht.2.trans hsδ_I.2⟩ hlt).le
      have hint_s0δ := hint_st D hk hs0_lt_sδ (hsδ_lt_sb.le.trans (D.sb_lt_se hS).le) hδ_Q3 le_rfl hΔ0_gt hΔ_s0δ
      have hΔ_δsb : ∀ t ∈ Icc s_δ D.s_b, S.Delta (k * D.lam t) (D.B t) ≤ δ₀ := fun t ht => by
        rcases eq_or_lt_of_le ht.1 with rfl | hgt
        · exact hsδ_eq.le.trans (min_le_left _ _)
        · exact (hsδ_gt t ⟨hsδ_I.1.trans ht.1, hs'_eq_sb.symm ▸ ht.2⟩ hgt).le.trans (min_le_left _ _)
      have hκ_ratio_δs : k * D.lam s_δ ≤ R_κ * (k * D.lam s_star) := by
        have hstrip_δs := (hratios D hk hsδ_I.1 hss_I.1 (hss_I.2.trans hs'_le_se)
          (fun t ht => (hΔ_δs t ht).trans (min_le_left _ _))).1 s_δ (left_mem_Icc.2 hss_I.1) s_star (right_mem_Icc.2 hss_I.1)
        nlinarith [hstrip_δs.1]
      have hC2_nn : 0 ≤ C_st + C_td + 1 := by positivity
      have hC2_le : (C_st + C_td + 1) + 2 ≤ C_pass :=
        (by linarith : (C_st + C_td + 1) + 2 ≤ C_st + C_cr + C_td + 10).trans (le_max_right _ _)
      refine hsub_pack hsub_lt hC2_nn hC2_le fun v g hg hv0 hv_d s hs => ?_
      have hg_nn : ∀ a b, D.s₀ ≤ a → a ≤ b → b ≤ D.s_b → ∫ τ in a..b, ‖g τ‖ ≤ ∫ τ in D.s₀..D.s_b, ‖g τ‖ := by
        intro a b ha hab hb
        have hgc : ContinuousOn (fun τ => ‖g τ‖) (Icc D.s₀ D.s_b) := hg.norm.mono (Icc_subset_Icc le_rfl (D.sb_lt_se hS).le)
        have hsp1 := intervalIntegral.integral_add_adjacent_intervals
          ((hgc.mono (Icc_subset_Icc le_rfl (hab.trans hb))).intervalIntegrable_of_Icc (μ := volume) ha)
          ((hgc.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc (μ := volume) hab)
        have hsp2 := intervalIntegral.integral_add_adjacent_intervals
          ((hgc.mono (Icc_subset_Icc le_rfl hb)).intervalIntegrable_of_Icc (μ := volume) (ha.trans hab))
          ((hgc.mono (Icc_subset_Icc (ha.trans hab) le_rfl)).intervalIntegrable_of_Icc (μ := volume) hb)
        have hnn1 : 0 ≤ ∫ τ in D.s₀..a, ‖g τ‖ := intervalIntegral.integral_nonneg ha fun _ _ => norm_nonneg _
        have hnn2 : 0 ≤ ∫ τ in b..D.s_b, ‖g τ‖ := intervalIntegral.integral_nonneg hb fun _ _ => norm_nonneg _
        linarith
      have hvs0δ : ∀ t ∈ Icc D.s₀ s_δ, ‖v t‖ ≤ D.Q ^ C_st * ∫ τ in D.s₀..D.s_b, ‖g τ‖ := fun t ht => by
        have h1 := hstab D hL_st hk_lo hk_hi le_rfl hs0_lt_sδ (hsδ_lt_sb.le.trans (D.sb_lt_se hS).le)
          (left_mem_Icc.2 hs0_lt_sδ.le) hδ_Q3 (min_le_right _ _) hΔ_s0δ hint_s0δ hg hv_d t ht
        rw [hv0, norm_zero, zero_add] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (hg_nn D.s₀ s_δ le_rfl hs0_lt_sδ.le hsδ_lt_sb.le) (rpow_nonneg hQpos.le _))
      rcases le_or_gt s s_δ with hle | hgt
      · exact (hvs0δ s ⟨hs.1, hle⟩).trans (mul_le_mul_of_nonneg_right
          (rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith)) (intervalIntegral.integral_nonneg D.hs0_lt_sb.le fun _ _ => norm_nonneg _))
      · have htd := htail D hL_td hk_lo hk_hi hsδ_I.1 hsδ_lt_sb (D.sb_lt_se hS).le
          ⟨hss_I.1, hs'_eq_sb ▸ hss_I.2⟩ hΔ_δsb (hss_Δ.trans (min_le_left _ _)) hκ_ratio_δs hcase2 hg hv_d s ⟨hgt.le, hs.2⟩
        have hvsδ := hvs0δ s_δ (right_mem_Icc.2 hs0_lt_sδ.le)
        have hg2 := hg_nn s_δ D.s_b hsδ_I.1 hsδ_lt_sb.le le_rfl
        have hg_nn_sb : 0 ≤ ∫ τ in D.s₀..D.s_b, ‖g τ‖ :=
          intervalIntegral.integral_nonneg D.hs0_lt_sb.le fun _ _ => norm_nonneg _
        have hsum : ‖v s_δ‖ + ∫ τ in s_δ..D.s_b, ‖g τ‖ ≤ D.Q ^ (C_st + 1) * ∫ τ in D.s₀..D.s_b, ‖g τ‖ :=
          (by linarith : ‖v s_δ‖ + ∫ τ in s_δ..D.s_b, ‖g τ‖ ≤ (D.Q ^ C_st + 1) * ∫ τ in D.s₀..D.s_b, ‖g τ‖).trans
            (mul_le_mul_of_nonneg_right (hQ_add1 C_st hCst_pos.le) hg_nn_sb)
        calc ‖v s‖ ≤ D.Q ^ C_td * (‖v s_δ‖ + ∫ τ in s_δ..D.s_b, ‖g τ‖) := htd
          _ ≤ D.Q ^ C_td * (D.Q ^ (C_st + 1) * ∫ τ in D.s₀..D.s_b, ‖g τ‖) :=
              mul_le_mul_of_nonneg_left hsum (rpow_nonneg hQpos.le _)
          _ = D.Q ^ (C_st + C_td + 1) * ∫ τ in D.s₀..D.s_b, ‖g τ‖ := by
              rw [← mul_assoc, ← rpow_add hQpos]; congr 1; congr 1; ring
    · -- `C_cut < T_c`, so `ε ≤ δ_use / 4 < δ_use ≤ δ₀`!
      push Not at hcase2
      have hε_le_quarter : ε ≤ δ_use / 4 := by
        have h1 : (4 * C_0 / δ_use) ^ (3 / 2 : ℝ) ≤ T_c :=
          ((by linarith : (4 * C_0 / δ_use) ^ (3 / 2 : ℝ) ≤ (4 * C_0 / δ_use) ^ (3 / 2 : ℝ) + 1).trans (le_max_left _ _)).trans hcase2.le
        have h2 : T_c ^ (-2 / 3 : ℝ) ≤ ((4 * C_0 / δ_use) ^ (3 / 2 : ℝ)) ^ (-2 / 3 : ℝ) :=
          rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
        have h3 : ((4 * C_0 / δ_use) ^ (3 / 2 : ℝ)) ^ (-2 / 3 : ℝ) = δ_use / (4 * C_0) := by
          rw [← rpow_mul (by positivity : 0 ≤ 4 * C_0 / δ_use), show (3 / 2 : ℝ) * (-2 / 3 : ℝ) = -1 by norm_num,
            rpow_neg_one, inv_div]
        calc ε ≤ C_0 * (δ_use / (4 * C_0)) := mul_le_mul_of_nonneg_left (h2.trans_eq h3) (by positivity)
          _ = δ_use / 4 := by field_simp [(by positivity : (0 : ℝ) < C_0).ne']
      have hε_lt_δuse : ε < δ_use := by linarith
      have hε_le_δ0 : ε ≤ δ₀ := hε_lt_δuse.le.trans (min_le_left _ _)
      by_cases hcase3 : -ε ≤ S.Delta (k * D.lam s') (D.B s')
      · -- **CASE 3 (`-ε ≤ Δ(s') < δ_use`):** forces `σ_f < h` (`s' = D.s_b`)!
        have hsub_lt : S.sigma κ_f 0 < D.h := by
          by_contra hge; push Not at hge
          have hse : s' = D.s_e := by simp [s', not_lt.2 hge]
          have hbad := (hsup_props hge).2.1 D.s_e (right_mem_Icc.2 (D.sb_lt_se hS).le)
          rw [hse] at hcase3; linarith
        have hs'_eq_sb : s' = D.s_b := by simp [s', hsub_lt]
        rw [hs'_eq_sb] at hcase3
        rcases le_or_gt ε (S.Delta (k * D.lam D.s_b) (D.B D.s_b)) with hge_ε | hlt_ε
        · -- Subcase 3a (`ε ≤ Δ(D.s_b)`): stable on ALL of `[D.s₀, D.s_b]` with `δ_lo = ε`!
          have hΔ_ge : ∀ t ∈ Icc D.s₀ D.s_b, ε ≤ S.Delta (k * D.lam t) (D.B t) := fun t ht => by
            by_contra hlt; push Not at hlt
            rcases lt_or_ge (0 : ℝ) (S.Delta (k * D.lam t) (D.B t)) with hpt | hnt
            · have habs : |S.Delta (k * D.lam t) (D.B t)| ≤ δ₀ := by rw [abs_of_pos hpt]; exact hlt.le.trans hε_le_δ0
              have hbad := hafter_Δ habs (hs'_eq_sb.symm ▸ ht) (right_mem_Icc.2 hs0_lt_s'.le) (hs'_eq_sb.symm ▸ ht.2) le_rfl
              rw [hs'_eq_sb] at hbad; linarith
            · have hbad := hafter_Δ (by rw [abs_zero]; exact hδ₀_pos.le) (hs'_eq_sb.symm ▸ ht) (right_mem_Icc.2 hs0_lt_s'.le) (hs'_eq_sb.symm ▸ ht.2) hnt
              rw [hs'_eq_sb] at hbad; linarith
          have hint3a := hint_st D hk D.hs0_lt_sb (D.sb_lt_se hS).le hε_lo hε_lt_δuse.le hΔ0_gt hΔ_ge
          refine hsub_pack hsub_lt hCst_pos.le ((by linarith : C_st + 2 ≤ C_st + C_cr + C_td + 10).trans (le_max_right _ _))
            fun v g hg hv0 hv_d s hs => ?_
          have h1 := hstab D hL_st hk_lo hk_hi le_rfl D.hs0_lt_sb (D.sb_lt_se hS).le
            (left_mem_Icc.2 D.hs0_lt_sb.le) hε_lo (hε_lt_δuse.le.trans (min_le_right _ _)) hΔ_ge hint3a hg hv_d s hs
          simpa [hv0] using h1
        · -- Subcase 3b (`-ε ≤ Δ(D.s_b) < ε`): split at unique `s_ε ∈ (s_δ, D.s_b)` with `Δ(s_ε) = ε`!
          have hε_abs : |ε| ≤ δ₀ := by rw [abs_of_pos hε_pos]; exact hε_le_δ0
          obtain ⟨s_ε, hsε_I, hsε_eq, hsε_lt, hsε_gt⟩ :=
            hcross_Δ hε_abs (hε_lt_δuse.le.trans hΔ_s0_gt.le) (by rw [hs'_eq_sb]; exact hlt_ε.le)
          have hs0_lt_sε : D.s₀ < s_ε := lt_of_le_of_ne hsε_I.1 fun heq => by rw [← heq] at hsε_eq; linarith
          have hsε_lt_sb : s_ε < D.s_b := lt_of_le_of_ne (hs'_eq_sb ▸ hsε_I.2) fun heq => by rw [heq] at hsε_eq; linarith
          have hsδ_lt_sε : s_δ < s_ε := by
            by_contra hle; push Not at hle
            rcases eq_or_lt_of_le hle with rfl | hlt
            · linarith
            · have := hsδ_lt s_ε hsε_I hlt; linarith
          have hΔ_s0ε : ∀ t ∈ Icc D.s₀ s_ε, ε ≤ S.Delta (k * D.lam t) (D.B t) := fun t ht => by
            rcases eq_or_lt_of_le ht.2 with rfl | hlt; exact hsε_eq.ge; exact (hsε_lt t ⟨ht.1, ht.2.trans hsε_I.2⟩ hlt).le
          have hint3b := hint_st D hk hs0_lt_sε (hsε_lt_sb.le.trans (D.sb_lt_se hS).le) hε_lo hε_lt_δuse.le hΔ0_gt hΔ_s0ε
          have hΔ_εsb : ∀ t ∈ Icc s_ε D.s_b, |S.Delta (k * D.lam t) (D.B t)| ≤ ε := fun t ht => by
            have ht_hi : S.Delta (k * D.lam t) (D.B t) ≤ ε := by
              rcases eq_or_lt_of_le ht.1 with rfl | hgt; exact hsε_eq.le
              exact (hsε_gt t ⟨hsε_I.1.trans ht.1, hs'_eq_sb.symm ▸ ht.2⟩ hgt).le
            have ht_lo : -ε ≤ S.Delta (k * D.lam t) (D.B t) := by
              by_contra hlt; push Not at hlt
              rcases le_or_gt (-δ₀) (S.Delta (k * D.lam t) (D.B t)) with hge_d | hlt_d
              · have habs_t : |S.Delta (k * D.lam t) (D.B t)| ≤ δ₀ := abs_le.2 ⟨hge_d, ht_hi.trans hε_le_δ0⟩
                have hbad2 := hafter_Δ habs_t
                  ⟨hsε_I.1.trans ht.1, hs'_eq_sb.symm ▸ ht.2⟩ (right_mem_Icc.2 hs0_lt_s'.le) (hs'_eq_sb.symm ▸ ht.2) le_rfl
                rw [hs'_eq_sb] at hbad2; linarith
              · have hbad2 := hafter_Δ (by rw [abs_neg, abs_of_pos hδ₀_pos])
                  ⟨hsε_I.1.trans ht.1, hs'_eq_sb.symm ▸ ht.2⟩ (right_mem_Icc.2 hs0_lt_s'.le) (hs'_eq_sb.symm ▸ ht.2) hlt_d.le
                rw [hs'_eq_sb] at hbad2; linarith [hε_lt_δuse, min_le_left δ₀ 1]
            exact abs_le.2 ⟨ht_lo, ht_hi⟩
          have hΔ_δsb_abs : ∀ t ∈ Icc s_δ D.s_b, |S.Delta (k * D.lam t) (D.B t)| ≤ δ₀ := fun t ht => by
            rcases le_or_gt t s_ε with hle | hgt
            · have ht_hi : S.Delta (k * D.lam t) (D.B t) ≤ δ_use := by
                rcases eq_or_lt_of_le ht.1 with rfl | hgt'; exact hsδ_eq.le
                exact (hsδ_gt t ⟨hsδ_I.1.trans ht.1, hs'_eq_sb.symm ▸ ht.2⟩ hgt').le
              have ht_lo : 0 ≤ S.Delta (k * D.lam t) (D.B t) :=
                hε_pos.le.trans (hΔ_s0ε t ⟨hsδ_I.1.trans ht.1, hle⟩)
              rw [abs_of_nonneg ht_lo]; exact ht_hi.trans (min_le_left _ _)
            · exact (hΔ_εsb t ⟨hgt.le, ht.2⟩).trans hε_le_δ0
          have hTc_εsb : ∀ t ∈ Icc s_ε D.s_b, k * D.lam t * (1 + D.B t) ≤ C_Tc * T_c * D.eta t := fun t ht =>
            ((hratios D hk hsδ_I.1 (hs'_eq_sb ▸ hsδ_lt_s').le (D.sb_lt_se hS).le hΔ_δsb_abs).2 s_star
              ⟨hss_I.1, hs'_eq_sb ▸ hss_I.2⟩ t ⟨hsδ_lt_sε.le.trans ht.1, ht.2⟩).2
          have hC3_nn : 0 ≤ C_st + C_cr + 1 := by positivity
          have hC3_le : (C_st + C_cr + 1) + 2 ≤ C_pass :=
            (by linarith : (C_st + C_cr + 1) + 2 ≤ C_st + C_cr + C_td + 10).trans (le_max_right _ _)
          refine hsub_pack hsub_lt hC3_nn hC3_le fun v g hg hv0 hv_d s hs => ?_
          have hg_nn : ∀ a b, D.s₀ ≤ a → a ≤ b → b ≤ D.s_b → ∫ τ in a..b, ‖g τ‖ ≤ ∫ τ in D.s₀..D.s_b, ‖g τ‖ := by
            intro a b ha hab hb
            have hgc : ContinuousOn (fun τ => ‖g τ‖) (Icc D.s₀ D.s_b) := hg.norm.mono (Icc_subset_Icc le_rfl (D.sb_lt_se hS).le)
            have hsp1 := intervalIntegral.integral_add_adjacent_intervals
              ((hgc.mono (Icc_subset_Icc le_rfl (hab.trans hb))).intervalIntegrable_of_Icc (μ := volume) ha)
              ((hgc.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc (μ := volume) hab)
            have hsp2 := intervalIntegral.integral_add_adjacent_intervals
              ((hgc.mono (Icc_subset_Icc le_rfl hb)).intervalIntegrable_of_Icc (μ := volume) (ha.trans hab))
              ((hgc.mono (Icc_subset_Icc (ha.trans hab) le_rfl)).intervalIntegrable_of_Icc (μ := volume) hb)
            have hnn1 : 0 ≤ ∫ τ in D.s₀..a, ‖g τ‖ := intervalIntegral.integral_nonneg ha fun _ _ => norm_nonneg _
            have hnn2 : 0 ≤ ∫ τ in b..D.s_b, ‖g τ‖ := intervalIntegral.integral_nonneg hb fun _ _ => norm_nonneg _
            linarith
          have hvs0ε : ∀ t ∈ Icc D.s₀ s_ε, ‖v t‖ ≤ D.Q ^ C_st * ∫ τ in D.s₀..D.s_b, ‖g τ‖ := fun t ht => by
            have h1 := hstab D hL_st hk_lo hk_hi le_rfl hs0_lt_sε (hsε_lt_sb.le.trans (D.sb_lt_se hS).le)
              (left_mem_Icc.2 hs0_lt_sε.le) hε_lo (hε_lt_δuse.le.trans (min_le_right _ _)) hΔ_s0ε hint3b hg hv_d t ht
            rw [hv0, norm_zero, zero_add] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left (hg_nn D.s₀ s_ε le_rfl hs0_lt_sε.le hsε_lt_sb.le) (rpow_nonneg hQpos.le _))
          rcases le_or_gt s s_ε with hle | hgt
          · exact (hvs0ε s ⟨hs.1, hle⟩).trans (mul_le_mul_of_nonneg_right
              (rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith)) (intervalIntegral.integral_nonneg D.hs0_lt_sb.le fun _ _ => norm_nonneg _))
          · have hcr_s := hcross D hL_cr hk_lo hk_hi hsε_I.1 hsε_lt_sb (D.sb_lt_se hS).le
              (left_mem_Icc.2 hsε_lt_sb.le) hTc_pos hε_lo hε_le_δ0 hΔ_εsb hTc_εsb hg hv_d s ⟨hgt.le, hs.2⟩
            have hvsε := hvs0ε s_ε (right_mem_Icc.2 hs0_lt_sε.le)
            have hg2 := hg_nn s_ε D.s_b hsε_I.1 hsε_lt_sb.le le_rfl
            have hg_nn_sb : 0 ≤ ∫ τ in D.s₀..D.s_b, ‖g τ‖ :=
              intervalIntegral.integral_nonneg D.hs0_lt_sb.le fun _ _ => norm_nonneg _
            have hsum : ‖v s_ε‖ + ∫ τ in s_ε..D.s_b, ‖g τ‖ ≤ D.Q ^ (C_st + 1) * ∫ τ in D.s₀..D.s_b, ‖g τ‖ :=
              (by linarith : ‖v s_ε‖ + ∫ τ in s_ε..D.s_b, ‖g τ‖ ≤ (D.Q ^ C_st + 1) * ∫ τ in D.s₀..D.s_b, ‖g τ‖).trans
                (mul_le_mul_of_nonneg_right (hQ_add1 C_st hCst_pos.le) hg_nn_sb)
            calc ‖v s‖ ≤ D.Q ^ C_cr * (‖v s_ε‖ + ∫ τ in s_ε..D.s_b, ‖g τ‖) := hcr_s
              _ ≤ D.Q ^ C_cr * (D.Q ^ (C_st + 1) * ∫ τ in D.s₀..D.s_b, ‖g τ‖) :=
                  mul_le_mul_of_nonneg_left hsum (rpow_nonneg hQpos.le _)
              _ = D.Q ^ (C_st + C_cr + 1) * ∫ τ in D.s₀..D.s_b, ‖g τ‖ := by
                  rw [← mul_assoc, ← rpow_add hQpos]; congr 1; congr 1; ring
      · -- **CASE 4 (`Δ(s') < -ε`, `C_cut < T_c`):** adiabatic-mixed passage + stopping time `s_p`!
        push Not at hcase3
        have hε_abs : |ε| ≤ δ₀ := by rw [abs_of_pos hε_pos]; exact hε_le_δ0
        obtain ⟨s_ε, hsε_I, hsε_eq, hsε_lt, hsε_gt⟩ :=
          hcross_Δ hε_abs (hε_lt_δuse.le.trans hΔ_s0_gt.le) (by linarith)
        obtain ⟨s_m, hsm_I, hsm_eq, hsm_lt, hsm_gt⟩ :=
          hcross_Δ (by rw [abs_neg]; exact hε_abs) (by linarith [hΔ_s0_gt, hε_lt_δuse]) hcase3.le
        have hs0_lt_sε : D.s₀ < s_ε := lt_of_le_of_ne hsε_I.1 fun heq => by rw [← heq] at hsε_eq; linarith
        have hsδ_lt_sε : s_δ < s_ε := by
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with rfl | hlt; linarith; have := hsδ_lt s_ε hsε_I hlt; linarith
        have hsε_lt_sm : s_ε < s_m := by
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with rfl | hlt; linarith; have := hsε_lt s_m hsm_I hlt; linarith
        have hsm_lt_s' : s_m < s' := lt_of_le_of_ne hsm_I.2 fun heq => by rw [heq] at hsm_eq; linarith
        have hsm_lt_sb_sup : D.h ≤ S.sigma κ_f 0 → s_m < D.s_b := by
          intro hsup
          have hse : s' = D.s_e := by simp [s', not_lt.2 hsup]
          have hΔ_sb := (hsup_props hsup).2.1 D.s_b (left_mem_Icc.2 (D.sb_lt_se hS).le)
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with heq | hlt
          · rw [heq] at hΔ_sb; linarith
          · have := hsm_lt D.s_b ⟨D.hs0_lt_sb.le, hse.symm ▸ (D.sb_lt_se hS).le⟩ hlt; linarith
        have hsm_le_sb : s_m ≤ D.s_b := by
          by_cases hsub : S.sigma κ_f 0 < D.h
          · have hsb : s' = D.s_b := by simp [s', hsub]
            exact hsm_lt_s'.le.trans hsb.le
          · push Not at hsub; exact (hsm_lt_sb_sup hsub).le
        -- Check `[D.s₀, s_ε]`, `[s_ε, s_m]`, `[s_m, s']` region properties!
        have hΔ_s0ε : ∀ t ∈ Icc D.s₀ s_ε, ε ≤ S.Delta (k * D.lam t) (D.B t) := fun t ht => by
          rcases eq_or_lt_of_le ht.2 with rfl | hlt; exact hsε_eq.ge; exact (hsε_lt t ⟨ht.1, ht.2.trans hsε_I.2⟩ hlt).le
        have hint_s0ε := hint_st D hk hs0_lt_sε (hsε_I.2.trans hs'_le_se) hε_lo hε_lt_δuse.le hΔ0_gt hΔ_s0ε
        have hΔ_εm : ∀ t ∈ Icc s_ε s_m, |S.Delta (k * D.lam t) (D.B t)| ≤ ε := fun t ht => by
          have hhi : S.Delta (k * D.lam t) (D.B t) ≤ ε := by
            rcases eq_or_lt_of_le ht.1 with rfl | hgt; exact hsε_eq.le
            exact (hsε_gt t ⟨hsε_I.1.trans ht.1, ht.2.trans hsm_I.2⟩ hgt).le
          have hlo : -ε ≤ S.Delta (k * D.lam t) (D.B t) := by
            rcases eq_or_lt_of_le ht.2 with rfl | hlt; exact hsm_eq.ge
            exact (hsm_lt t ⟨hsε_I.1.trans ht.1, ht.2.trans hsm_I.2⟩ hlt).le
          exact abs_le.2 ⟨hlo, hhi⟩
        have hΔ_ms' : ∀ t ∈ Icc s_m s', S.Delta (k * D.lam t) (D.B t) ≤ -ε := fun t ht => by
          rcases eq_or_lt_of_le ht.1 with rfl | hgt; exact hsm_eq.le
          exact (hsm_gt t ⟨hsm_I.1.trans ht.1, ht.2⟩ hgt).le
        have hss_le_sm : s_star ≤ s_m := by
          by_contra hgt; push Not at hgt
          have h1 := hsm_gt s_star ⟨hsδ_I.1.trans hss_I.1, hss_I.2⟩ hgt
          linarith [hss_ge0, hε_pos]
        have hΔ_δm_abs : ∀ t ∈ Icc s_δ s_m, |S.Delta (k * D.lam t) (D.B t)| ≤ δ₀ := fun t ht => by
          rcases le_or_gt t s_ε with hle | hgt
          · have hhi : S.Delta (k * D.lam t) (D.B t) ≤ δ_use := by
              rcases eq_or_lt_of_le ht.1 with rfl | hgt'; exact hsδ_eq.le
              exact (hsδ_gt t ⟨hsδ_I.1.trans ht.1, ht.2.trans hsm_I.2⟩ hgt').le
            have hlo : 0 ≤ S.Delta (k * D.lam t) (D.B t) := hε_pos.le.trans (hΔ_s0ε t ⟨hsδ_I.1.trans ht.1, hle⟩)
            rw [abs_of_nonneg hlo]; exact hhi.trans (min_le_left _ _)
          · exact (hΔ_εm t ⟨hgt.le, ht.2⟩).trans hε_le_δ0
        have hTc_εm : ∀ t ∈ Icc s_ε s_m, k * D.lam t * (1 + D.B t) ≤ C_Tc * T_c * D.eta t := fun t ht =>
          ((hratios D hk hsδ_I.1 (hsδ_lt_sε.le.trans hsε_lt_sm.le) (hsm_I.2.trans hs'_le_se) hΔ_δm_abs).2 s_star
            ⟨hss_I.1, hss_le_sm⟩ t ⟨hsδ_lt_sε.le.trans ht.1, ht.2⟩).2
        -- Construct `M_ms'` on `[s_m, s']` (where `Δ < 0` everywhere!) for `hcost`!
        let M_ms' := D.toSmoothMode hk hsm_I.1 hsm_lt_s' hs'_le_se
        have hsub_ms' : Icc s_m s' ⊆ Icc D.s₀ D.s_e := Icc_subset_Icc hsm_I.1 hs'_le_se
        have hΔ_ms'_neg : ∀ t ∈ Icc s_m s', S.Delta (M_ms'.κ t) (M_ms'.B t) < 0 := fun t ht =>
          lt_of_le_of_lt (hΔ_ms' t ht) (neg_lt_zero.2 hε_pos)
        have hcost_ms' := (hcost M_ms' hΔ_ms'_neg).1
        have hbe_eq_ms' : ∀ t ∈ Icc s_m s', critBe hS M t = critBe hS M_ms' t := fun t ht => by
          simp only [critBe, opBe, critQExt, M.κExt_eq (hsub_ms' ht), M_ms'.κExt_eq ht,
            M.BExt_eq (hsub_ms' ht), M_ms'.BExt_eq ht]; rfl
        have hbo_eq_ms' : ∀ t ∈ Icc s_m s', critBo hS M t = critBo hS M_ms' t := fun t ht => by
          simp only [critBo, opBo, critPExt, M.κExt_eq (hsub_ms' ht), M_ms'.κExt_eq ht,
            M.BExt_eq (hsub_ms' ht), M_ms'.BExt_eq ht]; rfl
        -- Helper: nearcrit domination on any `[s_m, u] ⊆ [s_m, s']` with `-δ₀ ≤ Δ ≤ -ε` on `[s_m, u]`!
        have hdom_near : ∀ u ∈ Icc s_m s', (∀ t ∈ Icc s_m u, -δ₀ ≤ S.Delta (k * D.lam t) (D.B t)) →
            ∀ t ∈ Icc s_m u,
              100 * (C_E_out * (D.eta t + critBe hS M t + critBo hS M t)) ≤
                k * D.lam t * S.zOf (k * D.lam t) (D.B t) := by
          intro u hu hΔ_lo_u t ht
          have ht_ms' : t ∈ Icc s_m s' := ⟨ht.1, ht.2.trans hu.2⟩
          have ht_all : t ∈ Icc D.s₀ D.s_e := ⟨hsm_I.1.trans ht.1, ht_ms'.2.trans hs'_le_se⟩
          have hΔ_neg : S.Delta (k * D.lam t) (D.B t) < 0 := lt_of_le_of_lt (hΔ_ms' t ht_ms') (neg_lt_zero.2 hε_pos)
          have hΔ_δu_abs : ∀ τ ∈ Icc s_δ u, |S.Delta (k * D.lam τ) (D.B τ)| ≤ δ₀ := fun τ hτ => by
            rcases le_or_gt τ s_m with hle | hgt
            · exact hΔ_δm_abs τ ⟨hτ.1, hle⟩
            · exact abs_le.2 ⟨hΔ_lo_u τ ⟨hgt.le, hτ.2⟩, (hΔ_ms' τ ⟨hgt.le, hτ.2.trans hu.2⟩).trans (by linarith)⟩
          have hTc_lo_t : c_Tc * T_c * D.eta t ≤ k * D.lam t * (1 + D.B t) :=
            ((hratios D hk hsδ_I.1 ((hsδ_lt_sε.le.trans hsε_lt_sm.le).trans hu.1) (hu.2.trans hs'_le_se) hΔ_δu_abs).2
              s_star ⟨hss_I.1, hss_le_sm.trans hu.1⟩ t ⟨(hsδ_lt_sε.le.trans hsε_lt_sm.le).trans ht.1, ht.2⟩).1
          have hcost_t := hcost_ms' t ht_ms'
          rw [hbe_eq_ms' t ht_ms', hbo_eq_ms' t ht_ms']
          have hΔ_abs_pos : 0 < |S.Delta (k * D.lam t) (D.B t)| := abs_pos.2 hΔ_neg.ne
          have hΔ_abs_ge : ε ≤ |S.Delta (k * D.lam t) (D.B t)| := by
            rw [abs_of_neg hΔ_neg]; linarith [hΔ_ms' t ht_ms']
          have hΔ_abs_le : |S.Delta (k * D.lam t) (D.B t)| ≤ δ₀ := by
            rw [abs_of_neg hΔ_neg]; linarith [hΔ_lo_u t ht]
          -- `1 / min 1 |Δ| ≤ M_δ / |Δ|` and `1 ≤ M_δ / |Δ|`!
          have hinv_min : 1 / min 1 |S.Delta (k * D.lam t) (D.B t)| ≤ M_δ / |S.Delta (k * D.lam t) (D.B t)| := by
            rcases le_or_gt 1 |S.Delta (k * D.lam t) (D.B t)| with h1 | h1
            · rw [min_eq_left h1, div_one, le_div_iff₀ hΔ_abs_pos, one_mul]
              exact hΔ_abs_le.trans (le_max_right _ _)
            · rw [min_eq_right h1.le]
              exact div_le_div_of_nonneg_right hMδ_ge1 hΔ_abs_pos.le
          have h1_le_inv : 1 ≤ M_δ / |S.Delta (k * D.lam t) (D.B t)| := by
            rw [one_le_div hΔ_abs_pos]; exact hΔ_abs_le.trans (le_max_right _ _)
          have hbe_le : critBe hS M_ms' t ≤ (C_be * M_δ / |S.Delta (k * D.lam t) (D.B t)|) * D.eta t := by
            have h1 := hcost_t.2.1
            have h2 : C_be / min 1 |S.Delta (k * D.lam t) (D.B t)| ≤ C_be * M_δ / |S.Delta (k * D.lam t) (D.B t)| := by
              rw [show C_be / min 1 |S.Delta (k * D.lam t) (D.B t)| = C_be * (1 / min 1 |S.Delta (k * D.lam t) (D.B t)|) by ring,
                mul_div_assoc]
              exact mul_le_mul_of_nonneg_left hinv_min hCbe_pos.le
            exact h1.trans (mul_le_mul_of_nonneg_right h2 (D.eta_pos ht_all).le)
          have hℰ_le : 100 * (C_E_out * (D.eta t + critBe hS M_ms' t + critBo hS M_ms' t)) ≤
              (100 * C_E_out * M_δ * (1 + C_be + C_K) / |S.Delta (k * D.lam t) (D.B t)|) * D.eta t := by
            have hbo : critBo hS M_ms' t ≤ C_K * D.eta t := hcost_t.2.2.2
            have hη_nn := (D.eta_pos ht_all).le
            have hsum : D.eta t + critBe hS M_ms' t + critBo hS M_ms' t ≤
                (M_δ * (1 + C_be + C_K) / |S.Delta (k * D.lam t) (D.B t)|) * D.eta t := by
              have h1' : (1 + C_K) ≤ (1 + C_K) * (M_δ / |S.Delta (k * D.lam t) (D.B t)|) :=
                le_mul_of_one_le_right (by positivity) h1_le_inv
              have h2' : (1 + C_K) * D.eta t ≤ ((1 + C_K) * M_δ / |S.Delta (k * D.lam t) (D.B t)|) * D.eta t := by
                rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right h1' hη_nn
              have h3' : ((1 + C_K) * M_δ / |S.Delta (k * D.lam t) (D.B t)|) * D.eta t +
                  (C_be * M_δ / |S.Delta (k * D.lam t) (D.B t)|) * D.eta t =
                  (M_δ * (1 + C_be + C_K) / |S.Delta (k * D.lam t) (D.B t)|) * D.eta t := by ring
              linarith
            calc 100 * (C_E_out * (D.eta t + critBe hS M_ms' t + critBo hS M_ms' t))
                ≤ 100 * (C_E_out * ((M_δ * (1 + C_be + C_K) / |S.Delta (k * D.lam t) (D.B t)|) * D.eta t)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hCEout_pos.le) (by norm_num)
              _ = _ := by ring
          have hσ_lo : c_n * c_Tc * T_c * √|S.Delta (k * D.lam t) (D.B t)| * D.eta t ≤
              k * D.lam t * S.zOf (k * D.lam t) (D.B t) := by
            have hκ_t := mul_pos hk (D.hlam_pos t ht_all)
            have hz_lo := (hz_near hκ_t (D.hB_pos t ht_all).le (hΔ_lo_u t ht) hΔ_neg).1
            calc c_n * c_Tc * T_c * √|S.Delta (k * D.lam t) (D.B t)| * D.eta t
                = (c_n * √|S.Delta (k * D.lam t) (D.B t)|) * (c_Tc * T_c * D.eta t) := by ring
              _ ≤ (c_n * √|S.Delta (k * D.lam t) (D.B t)|) * (k * D.lam t * (1 + D.B t)) :=
                  mul_le_mul_of_nonneg_left hTc_lo_t (by positivity)
              _ = k * D.lam t * (c_n * (1 + D.B t) * √|S.Delta (k * D.lam t) (D.B t)|) := by ring
              _ ≤ k * D.lam t * S.zOf (k * D.lam t) (D.B t) := mul_le_mul_of_nonneg_left hz_lo hκ_t.le
          have hC0_bd : 100 * C_E_out * M_δ * (1 + C_be + C_K) ≤ c_n * c_Tc * C_0 := by
            have h1 : 100 * C_E_out * M_δ * (1 + C_be + C_K) / (c_n * c_Tc) ≤ C_0 := le_max_right _ _
            rwa [div_le_iff₀ (mul_pos hcn_pos hcTc_pos), mul_comm C_0] at h1
          have hT_Δ32 : C_0 ≤ T_c * (|S.Delta (k * D.lam t) (D.B t)| * √|S.Delta (k * D.lam t) (D.B t)|) := by
            have hpow_eq : |S.Delta (k * D.lam t) (D.B t)| * √|S.Delta (k * D.lam t) (D.B t)| =
                |S.Delta (k * D.lam t) (D.B t)| ^ (3 / 2 : ℝ) := by
              rw [sqrt_eq_rpow, show |S.Delta (k * D.lam t) (D.B t)| * |S.Delta (k * D.lam t) (D.B t)| ^ (1 / 2 : ℝ) =
                |S.Delta (k * D.lam t) (D.B t)| ^ (1 : ℝ) * |S.Delta (k * D.lam t) (D.B t)| ^ (1 / 2 : ℝ) by rw [rpow_one],
                ← rpow_add hΔ_abs_pos]; congr 1; norm_num
            rw [hpow_eq]
            have hε32 : ε ^ (3 / 2 : ℝ) = C_0 ^ (3 / 2 : ℝ) * T_c⁻¹ := by
              dsimp [ε]
              rw [mul_rpow (by positivity) (rpow_nonneg hTc_pos.le _), ← rpow_mul hTc_pos.le,
                show (-2 / 3 : ℝ) * (3 / 2 : ℝ) = -1 by norm_num, rpow_neg_one]
            calc C_0 ≤ C_0 ^ (3 / 2 : ℝ) := (rpow_one _).symm.trans_le (rpow_le_rpow_of_exponent_le hC0_ge1 (by norm_num))
              _ = T_c * (C_0 ^ (3 / 2 : ℝ) * T_c⁻¹) := by field_simp [hTc_pos.ne']
              _ = T_c * ε ^ (3 / 2 : ℝ) := by rw [hε32]
              _ ≤ T_c * |S.Delta (k * D.lam t) (D.B t)| ^ (3 / 2 : ℝ) :=
                  mul_le_mul_of_nonneg_left (rpow_le_rpow hε_pos.le hΔ_abs_ge (by norm_num)) hTc_pos.le
          have hcoef_le : 100 * C_E_out * M_δ * (1 + C_be + C_K) / |S.Delta (k * D.lam t) (D.B t)| ≤
              c_n * c_Tc * T_c * √|S.Delta (k * D.lam t) (D.B t)| := by
            rw [div_le_iff₀ hΔ_abs_pos]
            calc 100 * C_E_out * M_δ * (1 + C_be + C_K)
                ≤ c_n * c_Tc * C_0 := hC0_bd
              _ ≤ c_n * c_Tc * (T_c * (|S.Delta (k * D.lam t) (D.B t)| * √|S.Delta (k * D.lam t) (D.B t)|)) :=
                  mul_le_mul_of_nonneg_left hT_Δ32 (by positivity)
              _ = c_n * c_Tc * T_c * √|S.Delta (k * D.lam t) (D.B t)| * |S.Delta (k * D.lam t) (D.B t)| := by ring
          exact hℰ_le.trans ((mul_le_mul_of_nonneg_right hcoef_le (D.eta_pos ht_all).le).trans hσ_lo)
        -- Helper: deep domination when `Δ ≤ -δ₀` and `C_stop ≤ calT(t)`!
        have hdom_deep : ∀ t ∈ Icc s_m s', S.Delta (k * D.lam t) (D.B t) ≤ -δ₀ →
            C_stop ≤ calT D.Q D.l k (fun τ => k * D.lam τ) D.B t →
            100 * (C_E_out * (D.eta t + critBe hS M t + critBo hS M t)) ≤
              k * D.lam t * S.zOf (k * D.lam t) (D.B t) := by
          intro t ht hΔ_dp hT_ge
          have ht_all : t ∈ Icc D.s₀ D.s_e := ⟨hsm_I.1.trans ht.1, ht.2.trans hs'_le_se⟩
          have hΔ_neg : S.Delta (k * D.lam t) (D.B t) < 0 := lt_of_le_of_lt hΔ_dp (neg_lt_zero.2 hδ₀_pos)
          have hcost_t := hcost_ms' t ht
          rw [hbe_eq_ms' t ht, hbo_eq_ms' t ht]
          have hmin_ge : δ_use ≤ min 1 |S.Delta (k * D.lam t) (D.B t)| :=
            le_min (min_le_right _ _) (by rw [abs_of_neg hΔ_neg]; linarith [min_le_left δ₀ 1])
          have hbe_le : critBe hS M_ms' t ≤ (C_be / δ_use) * D.eta t :=
            hcost_t.2.1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hCbe_pos.le hδuse_pos hmin_ge) (D.eta_pos ht_all).le)
          have hℰ_le : 100 * (C_E_out * (D.eta t + critBe hS M_ms' t + critBo hS M_ms' t)) ≤
              100 * C_E_out * (1 + C_be / δ_use + C_K) * D.eta t := by
            have hbo : critBo hS M_ms' t ≤ C_K * D.eta t := hcost_t.2.2.2
            have hsum : D.eta t + critBe hS M_ms' t + critBo hS M_ms' t ≤ (1 + C_be / δ_use + C_K) * D.eta t := by linarith
            calc 100 * (C_E_out * (D.eta t + critBe hS M_ms' t + critBo hS M_ms' t))
                ≤ 100 * (C_E_out * ((1 + C_be / δ_use + C_K) * D.eta t)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hCEout_pos.le) (by norm_num)
              _ = _ := by ring
          have hσ_lo : (c_dp / (Cr + 1)) * calT D.Q D.l k (fun τ => k * D.lam τ) D.B t * D.eta t ≤
              k * D.lam t * S.zOf (k * D.lam t) (D.B t) := by
            have hlam_t := D.hlam_pos t ht_all
            have hκ_t : 0 < k * D.lam t := mul_pos hk hlam_t
            have hz_lo := (hz_deep hκ_t (D.hB_pos t ht_all).le hΔ_dp).1
            have hQl : 0 < D.Q * D.l ^ 11 := mul_pos hQpos (pow_pos hl_pos 11)
            have hη_le : D.eta t ≤ (Cr + 1) * √(D.lam t) / (D.Q * D.l ^ 11) := by
              have : Cr * √(D.lam t) ≤ (Cr + 1) * √(D.lam t) := by nlinarith [sqrt_nonneg (D.lam t)]
              exact (D.heta_bd t ht_all).2.trans (div_le_div_of_nonneg_right this hQl.le)
            have hsq_split : √(k * (k * D.lam t) * (1 + D.B t) * ellRaw (k * D.lam t) * vartheta (k * D.lam t) (D.B t)) =
                k * √(D.lam t) * √((1 + D.B t) * ellRaw (k * D.lam t) * vartheta (k * D.lam t) (D.B t)) := by
              rw [show k * (k * D.lam t) * (1 + D.B t) * ellRaw (k * D.lam t) * vartheta (k * D.lam t) (D.B t) =
                (k ^ 2 * D.lam t) * ((1 + D.B t) * ellRaw (k * D.lam t) * vartheta (k * D.lam t) (D.B t)) by ring,
                sqrt_mul (by positivity), sqrt_mul (sq_nonneg k), sqrt_sq hk.le]
            unfold calT
            rw [hsq_split]
            calc (c_dp / (Cr + 1)) * (D.Q * D.l ^ 11 * (k * √(D.lam t) *
                    √((1 + D.B t) * ellRaw (k * D.lam t) * vartheta (k * D.lam t) (D.B t)))) * D.eta t
                ≤ (c_dp / (Cr + 1)) * (D.Q * D.l ^ 11 * (k * √(D.lam t) *
                    √((1 + D.B t) * ellRaw (k * D.lam t) * vartheta (k * D.lam t) (D.B t)))) *
                    ((Cr + 1) * √(D.lam t) / (D.Q * D.l ^ 11)) :=
                  mul_le_mul_of_nonneg_left hη_le (by positivity)
              _ = k * (√(D.lam t) * √(D.lam t)) * (c_dp * √((1 + D.B t) * ellRaw (k * D.lam t) * vartheta (k * D.lam t) (D.B t))) := by
                  field_simp [hQl.ne', (by linarith : (0 : ℝ) < Cr + 1).ne']
              _ = k * D.lam t * (c_dp * √((1 + D.B t) * ellRaw (k * D.lam t) * vartheta (k * D.lam t) (D.B t))) := by
                  rw [mul_self_sqrt hlam_t.le]
              _ ≤ k * D.lam t * S.zOf (k * D.lam t) (D.B t) := mul_le_mul_of_nonneg_left hz_lo hκ_t.le
          have hCstop_bd : 100 * C_E_out * (1 + C_be / δ_use + C_K) ≤ (c_dp / (Cr + 1)) * C_stop := by
            have h1 : 100 * C_E_out * (1 + C_be / δ_use + C_K) * (Cr + 1) / c_dp ≤ C_stop := le_max_right _ _
            rw [div_le_iff₀ hcdp_pos] at h1
            rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0 : ℝ) < Cr + 1)]
            linarith
          have h2 : 100 * C_E_out * (1 + C_be / δ_use + C_K) * D.eta t ≤
              (c_dp / (Cr + 1)) * calT D.Q D.l k (fun τ => k * D.lam τ) D.B t * D.eta t := by
            have h3 : (c_dp / (Cr + 1)) * C_stop ≤ (c_dp / (Cr + 1)) * calT D.Q D.l k (fun τ => k * D.lam τ) D.B t :=
              mul_le_mul_of_nonneg_left hT_ge (by positivity)
            exact mul_le_mul_of_nonneg_right (hCstop_bd.trans h3) (D.eta_pos ht_all).le
          exact hℰ_le.trans (h2.trans hσ_lo)
        -- Construct stopping time `s_p ∈ (s_m, s']` with `hdom` on `[s_m, s_p]`, `hpost` on `[s_p, s']`, and `hsup → s_p = D.s_e`!
        have hsp_exists : ∃ s_p : ℝ, s_m < s_p ∧ s_p ≤ s' ∧
            (∀ t ∈ Icc s_m s_p,
              100 * (C_E_out * (D.eta t + critBe hS M t + critBo hS M t)) ≤
                k * D.lam t * S.zOf (k * D.lam t) (D.B t)) ∧
            (s_p < s' →
              (∀ t ∈ Icc s_p s', S.Delta (k * D.lam t) (D.B t) ≤ -δ_use) ∧
              (∫ t in s_p..s', k * D.lam t * S.zOf (k * D.lam t) (D.B t)) ≤ C_post) ∧
            (D.h ≤ S.sigma κ_f 0 → s_m < D.s_b ∧ s_p = D.s_e) := by
          rcases le_or_gt (-δ₀) (S.Delta (k * D.lam s') (D.B s')) with hge_δ0 | hlt_δ0
          · -- Subcase 4a (`-δ₀ ≤ Δ(s')`): `s_p := s'`!
            have hΔ_lo_s' : ∀ t ∈ Icc s_m s', -δ₀ ≤ S.Delta (k * D.lam t) (D.B t) := fun t ht => by
              by_contra hlt; push Not at hlt
              have hbad := hafter_Δ (by rw [abs_neg, abs_of_pos hδ₀_pos])
                ⟨hsm_I.1.trans ht.1, ht.2⟩ (right_mem_Icc.2 hs0_lt_s'.le) ht.2 hlt.le
              have hΔ0_ge : -δ₀ ≤ S.Delta (k * D.lam D.s₀) (D.B D.s₀) := by linarith [hΔ0_gt]
              rcases eq_or_lt_of_le hge_δ0 with heq_s' | hgt_s'
              · obtain ⟨t_a, hta_I, _, hta_lt, hta_gt⟩ :=
                  hcross_Δ (by rw [abs_neg, abs_of_pos hδ₀_pos]) hΔ0_ge heq_s'.symm.le
                have hta_eq : t_a = s' := le_antisymm hta_I.2 (by
                  by_contra hlt'; push Not at hlt'
                  have := hta_gt s' (right_mem_Icc.2 hs0_lt_s'.le) hlt'; linarith)
                rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
                · linarith
                · have := hta_lt t ⟨hsm_I.1.trans ht.1, ht.2⟩ (hta_eq.symm ▸ ht_lt); linarith
              · linarith
            exact ⟨s', hsm_lt_s', le_rfl, hdom_near s' (right_mem_Icc.2 hsm_lt_s'.le) hΔ_lo_s',
              fun hlt => absurd hlt (lt_irrefl _), fun hsup => ⟨hsm_lt_sb_sup hsup, by simp [s', not_lt.2 hsup]⟩⟩
          · -- Subcase 4b (`Δ(s') < -δ₀`): obtain unique `s_d ∈ (s_m, s')` with `Δ(s_d) = -δ₀`!
            obtain ⟨s_d, hsd_I, hsd_eq, hsd_lt, hsd_gt⟩ :=
              hcross_Δ (by rw [abs_neg, abs_of_pos hδ₀_pos]) (by linarith [hΔ0_gt]) hlt_δ0.le
            have hsm_lt_sd : s_m < s_d := by
              by_contra hle; push Not at hle
              rcases eq_or_lt_of_le hle with rfl | hlt; linarith [hε_lt_δuse, min_le_left δ₀ 1]
              have := hsd_gt s_m hsm_I hlt; linarith [hε_lt_δuse, min_le_left δ₀ 1]
            have hsd_lt_s' : s_d < s' := lt_of_le_of_ne hsd_I.2 fun heq => by rw [heq] at hsd_eq; linarith
            have hΔ_lo_sd : ∀ t ∈ Icc s_m s_d, -δ₀ ≤ S.Delta (k * D.lam t) (D.B t) := fun t ht => by
              rcases eq_or_lt_of_le ht.2 with rfl | hlt; exact hsd_eq.ge
              exact (hsd_lt t ⟨hsm_I.1.trans ht.1, ht.2.trans hsd_I.2⟩ hlt).le
            have hΔ_hi_sd : ∀ t ∈ Icc s_d s', S.Delta (k * D.lam t) (D.B t) ≤ -δ₀ := fun t ht => by
              rcases eq_or_lt_of_le ht.1 with rfl | hgt; exact hsd_eq.le
              exact (hsd_gt t ⟨hsd_I.1.trans ht.1, ht.2⟩ hgt).le
            have hκ_pos_all : ∀ t ∈ Icc s_d s', 0 < k * D.lam t := fun t ht =>
              mul_pos hk (D.hlam_pos t ⟨hsd_I.1.trans ht.1, ht.2.trans hs'_le_se⟩)
            have hB_nn_all : ∀ t ∈ Icc s_d s', 0 ≤ D.B t := fun t ht =>
              (D.hB_pos t ⟨hsd_I.1.trans ht.1, ht.2.trans hs'_le_se⟩).le
            have hκ_anti_sd : AntitoneOn (fun t => k * D.lam t) (Icc s_d s') := fun a ha b hb hab =>
              mul_le_mul_of_nonneg_left (D.lam_antitone ⟨hsd_I.1.trans ha.1, ha.2.trans hs'_le_se⟩
                ⟨hsd_I.1.trans hb.1, hb.2.trans hs'_le_se⟩ hab) hk.le
            have hB_anti_sd : AntitoneOn D.B (Icc s_d s') :=
              D.B_antitone.mono (Icc_subset_Icc hsd_I.1 hs'_le_se)
            have hcalT_anti := calT_antitoneOn hQpos.le hl_pos.le hk.le hκ_pos_all hB_nn_all hκ_anti_sd hB_anti_sd
            rcases le_or_gt C_stop (calT D.Q D.l k (fun τ => k * D.lam τ) D.B s') with hT_ge | hT_lt
            · -- Subcase 4b(i) (`C_stop ≤ calT(s')`): `s_p := s'`!
              refine ⟨s', hsm_lt_s', le_rfl, fun t ht => ?_, fun hlt => absurd hlt (lt_irrefl _),
                fun hsup => ⟨hsm_lt_sb_sup hsup, by simp [s', not_lt.2 hsup]⟩⟩
              rcases le_or_gt t s_d with hle | hgt
              · exact hdom_near s_d ⟨hsm_lt_sd.le, hsd_I.2⟩ hΔ_lo_sd t ⟨ht.1, hle⟩
              · exact hdom_deep t ht (hΔ_hi_sd t ⟨hgt.le, ht.2⟩)
                  (hT_ge.trans (hcalT_anti ⟨hgt.le, ht.2⟩ (right_mem_Icc.2 hsd_lt_s'.le) ht.2))
            · -- Subcase 4b(ii) (`calT(s') < C_stop < calT(s_d)`): IVT gives `s_p ∈ (s_d, s')` with `calT(s_p) = C_stop`!
              have hnot_sup : ¬(D.h ≤ S.sigma κ_f 0) := fun hsup => by
                have hse : s' = D.s_e := by simp [s', not_lt.2 hsup]
                have := (hsup_props hsup).2.2; rw [hse] at hT_lt; linarith
              -- Show `C_stop < calT(s_d)` from `hz_near` + `hz_deep` at `s_d` and `C_cut < T_c`!
              have hcalT_sd_gt : C_stop < calT D.Q D.l k (fun τ => k * D.lam τ) D.B s_d := by
                have hsd_all : s_d ∈ Icc D.s₀ D.s_e := ⟨hsd_I.1, hsd_I.2.trans hs'_le_se⟩
                have hκd_pos : 0 < k * D.lam s_d := mul_pos hk (D.hlam_pos s_d hsd_all)
                have hBd_nn : 0 ≤ D.B s_d := (D.hB_pos s_d hsd_all).le
                have hz_lo := (hz_near hκd_pos hBd_nn hsd_eq.ge (by linarith)).1
                have hz_hi := (hz_deep hκd_pos hBd_nn hsd_eq.le).2
                have hrad_ge : (c_n * √δ₀ / C_dp) * (1 + D.B s_d) ≤
                    √((1 + D.B s_d) * ellRaw (k * D.lam s_d) * vartheta (k * D.lam s_d) (D.B s_d)) := by
                  have h1 : c_n * (1 + D.B s_d) * √δ₀ ≤ C_dp * √((1 + D.B s_d) * ellRaw (k * D.lam s_d) * vartheta (k * D.lam s_d) (D.B s_d)) := by
                    have h2 := hz_lo.trans hz_hi
                    rwa [show |S.Delta (k * D.lam s_d) (D.B s_d)| = δ₀ by rw [hsd_eq, abs_neg, abs_of_pos hδ₀_pos]] at h2
                  rw [div_mul_eq_mul_div, div_le_iff₀ hCdp_pos]; linarith
                have hΔ_δd_abs : ∀ τ ∈ Icc s_δ s_d, |S.Delta (k * D.lam τ) (D.B τ)| ≤ δ₀ := fun τ hτ => by
                  rcases le_or_gt τ s_m with hle | hgt
                  · exact hΔ_δm_abs τ ⟨hτ.1, hle⟩
                  · exact abs_le.2 ⟨hΔ_lo_sd τ ⟨hgt.le, hτ.2⟩, (hΔ_ms' τ ⟨hgt.le, hτ.2.trans hsd_I.2⟩).trans (by linarith)⟩
                have hrt_sd := (hratios D hk hsδ_I.1 ((hsδ_lt_sε.le.trans hsε_lt_sm.le).trans hsm_lt_sd.le)
                  (hsd_I.2.trans hs'_le_se) hΔ_δd_abs).1 s_star ⟨hss_I.1, hss_le_sm.trans hsm_lt_sd.le⟩
                  s_d (right_mem_Icc.2 ((hsδ_lt_sε.le.trans hsε_lt_sm.le).trans hsm_lt_sd.le))
                have hsq_lam : √(k * (k * D.lam s_star)) ≤ √R_κ * √(k * (k * D.lam s_d)) := by
                  rw [← sqrt_mul (by positivity : 0 ≤ R_κ)]
                  refine sqrt_le_sqrt ?_
                  calc k * (k * D.lam s_star) ≤ k * (k * (R_κ * D.lam s_d)) :=
                        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrt_sd.1 hk.le) hk.le
                    _ = R_κ * (k * (k * D.lam s_d)) := by ring
                have hsq_split : √(k * (k * D.lam s_d) * (1 + D.B s_d) * ellRaw (k * D.lam s_d) * vartheta (k * D.lam s_d) (D.B s_d)) =
                    √(k * (k * D.lam s_d)) * √((1 + D.B s_d) * ellRaw (k * D.lam s_d) * vartheta (k * D.lam s_d) (D.B s_d)) := by
                  rw [show k * (k * D.lam s_d) * (1 + D.B s_d) * ellRaw (k * D.lam s_d) * vartheta (k * D.lam s_d) (D.B s_d) =
                    (k * (k * D.lam s_d)) * ((1 + D.B s_d) * ellRaw (k * D.lam s_d) * vartheta (k * D.lam s_d) (D.B s_d)) by ring,
                    sqrt_mul (by positivity)]
                have hTc_le_calT : T_c ≤ (C_dp * √R_κ * R_B / (c_n * √δ₀)) * calT D.Q D.l k (fun τ => k * D.lam τ) D.B s_d := by
                  unfold calT
                  rw [hsq_split]
                  have h1 : √(k * (k * D.lam s_star)) * (1 + D.B s_star) ≤
                      (√R_κ * R_B * (C_dp / (c_n * √δ₀))) *
                        (√(k * (k * D.lam s_d)) * √((1 + D.B s_d) * ellRaw (k * D.lam s_d) * vartheta (k * D.lam s_d) (D.B s_d))) := by
                    have ha : 1 + D.B s_d ≤ (C_dp / (c_n * √δ₀)) *
                        √((1 + D.B s_d) * ellRaw (k * D.lam s_d) * vartheta (k * D.lam s_d) (D.B s_d)) := by
                      have := mul_le_mul_of_nonneg_left hrad_ge (show 0 ≤ C_dp / (c_n * √δ₀) by positivity)
                      have hcan : (C_dp / (c_n * √δ₀)) * (c_n * √δ₀ / C_dp) = 1 := by
                        field_simp [hCdp_pos.ne', hcn_pos.ne', (sqrt_pos.2 hδ₀_pos).ne']
                      linarith [show (C_dp / (c_n * √δ₀)) * ((c_n * √δ₀ / C_dp) * (1 + D.B s_d)) = 1 + D.B s_d by rw [← mul_assoc, hcan, one_mul]]
                    have hb : 1 + D.B s_star ≤ R_B * (C_dp / (c_n * √δ₀)) *
                        √((1 + D.B s_d) * ellRaw (k * D.lam s_d) * vartheta (k * D.lam s_d) (D.B s_d)) :=
                      hrt_sd.2.trans ((mul_le_mul_of_nonneg_left ha (by positivity)).trans_eq (by ring))
                    calc √(k * (k * D.lam s_star)) * (1 + D.B s_star)
                        ≤ (√R_κ * √(k * (k * D.lam s_d))) * (R_B * (C_dp / (c_n * √δ₀)) *
                            √((1 + D.B s_d) * ellRaw (k * D.lam s_d) * vartheta (k * D.lam s_d) (D.B s_d))) :=
                          mul_le_mul hsq_lam hb (by linarith [D.hB_pos s_star hss_all]) (by positivity)
                      _ = _ := by ring
                  calc T_c = D.Q * D.l ^ 11 * (√(k * (k * D.lam s_star)) * (1 + D.B s_star)) := by dsimp [T_c]; ring
                    _ ≤ D.Q * D.l ^ 11 * ((√R_κ * R_B * (C_dp / (c_n * √δ₀))) *
                          (√(k * (k * D.lam s_d)) * √((1 + D.B s_d) * ellRaw (k * D.lam s_d) * vartheta (k * D.lam s_d) (D.B s_d)))) :=
                        mul_le_mul_of_nonneg_left h1 (by positivity)
                    _ = _ := by ring
                have hCcut_ge : (2 * C_dp * √R_κ * R_B / (c_n * √δ₀)) * C_stop < T_c := by
                  have h1 : (2 * C_dp * √R_κ * R_B / (c_n * √δ₀)) * C_stop + 1 ≤ C_cut := le_max_right _ _
                  linarith
                have hpos_coef : 0 < C_dp * √R_κ * R_B / (c_n * √δ₀) := by positivity
                have h2 : (C_dp * √R_κ * R_B / (c_n * √δ₀)) * C_stop <
                    (C_dp * √R_κ * R_B / (c_n * √δ₀)) * calT D.Q D.l k (fun τ => k * D.lam τ) D.B s_d := by
                  have : (2 * C_dp * √R_κ * R_B / (c_n * √δ₀)) * C_stop = 2 * ((C_dp * √R_κ * R_B / (c_n * √δ₀)) * C_stop) := by ring
                  have hnn : 0 ≤ (C_dp * √R_κ * R_B / (c_n * √δ₀)) * C_stop := by positivity
                  linarith
                exact lt_of_mul_lt_mul_left h2 hpos_coef.le
              have hcalT_cont := calT_continuousOn (Q := D.Q) (l := D.l) (k := k) hκ_pos_all
                (continuousOn_const.mul (fun t ht => ((D.hlam_deriv t ⟨hsd_I.1.trans ht.1, ht.2.trans hs'_le_se⟩).continuousWithinAt).mono (Icc_subset_Icc hsd_I.1 hs'_le_se)))
                (fun t ht => ((D.hB_deriv t ⟨hsd_I.1.trans ht.1, ht.2.trans hs'_le_se⟩).continuousWithinAt).mono (Icc_subset_Icc hsd_I.1 hs'_le_se))
              obtain ⟨s_p, hsp_I, hsp_eq⟩ := intermediate_value_Icc' hsd_lt_s'.le hcalT_cont ⟨hT_lt.le, hcalT_sd_gt.le⟩
              have hsd_lt_sp : s_d < s_p := lt_of_le_of_ne hsp_I.1 fun heq => by rw [← heq] at hsp_eq; linarith
              have hsp_lt_s' : s_p < s' := lt_of_le_of_ne hsp_I.2 fun heq => by rw [heq] at hsp_eq; linarith
              refine ⟨s_p, hsm_lt_sd.trans hsd_lt_sp, hsp_I.2, fun t ht => ?_, fun _ => ⟨?_, ?_⟩,
                fun hsup => absurd hsup hnot_sup⟩
              · rcases le_or_gt t s_d with hle | hgt
                · exact hdom_near s_d ⟨hsm_lt_sd.le, hsd_I.2⟩ hΔ_lo_sd t ⟨ht.1, hle⟩
                · exact hdom_deep t ⟨ht.1, ht.2.trans hsp_I.2⟩ (hΔ_hi_sd t ⟨hgt.le, ht.2.trans hsp_I.2⟩)
                    (hsp_eq.symm.le.trans (hcalT_anti ⟨hgt.le, ht.2.trans hsp_I.2⟩ hsp_I ht.2))
              · intro t ht; exact (hΔ_hi_sd t ⟨hsp_I.1.trans ht.1, ht.2⟩).trans (by linarith [min_le_left δ₀ 1])
              · -- `∫_{s_p}^{s'} critSigma ≤ C_post` via `integral_sigma_after_stop` + `calT_decay`!
                have hsub_ps' : Icc s_p s' ⊆ Icc D.s₀ D.s_e := Icc_subset_Icc (hsd_I.1.trans hsp_I.1) hs'_le_se
                let M_post := D.toSmoothMode hk (hsd_I.1.trans hsp_I.1) hsp_lt_s' hs'_le_se
                have hΔ_post_neg : ∀ t ∈ Icc s_p s', S.Delta (M_post.κ t) (M_post.B t) < 0 := fun t ht =>
                  lt_of_le_of_lt (hΔ_hi_sd t ⟨hsp_I.1.trans ht.1, ht.2⟩) (neg_lt_zero.2 hδ₀_pos)
                have hσ_cont : ContinuousOn (fun t => k * D.lam t * S.zOf (k * D.lam t) (D.B t)) (Icc s_p s') :=
                  (continuousOn_crit_aux hS M_post hΔ_post_neg).2.2.2.1
                have hσ_le : ∀ t ∈ Icc s_p s', k * D.lam t * S.zOf (k * D.lam t) (D.B t) ≤
                    ((4 * C_dp / cr) * C_stop) * ((k * D.lam t) / (k * D.lam s_p)) ^ (1 / 4 : ℝ) * D.eta t := fun t ht => by
                  have ht_all := hsub_ps' ht
                  have hsp_all := hsub_ps' (left_mem_Icc.2 hsp_I.2)
                  have hκt := mul_pos hk (D.hlam_pos t ht_all)
                  have hκp := mul_pos hk (D.hlam_pos s_p hsp_all)
                  have hz_hi := (hz_deep hκt (D.hB_pos t ht_all).le (hΔ_hi_sd t ⟨hsp_I.1.trans ht.1, ht.2⟩)).2
                  have hdec := calT_decay (κ := fun τ => k * D.lam τ) (B := D.B)
                    hQpos.le hl_pos.le hk.le hκp hκt
                    (mul_le_mul_of_nonneg_left (D.lam_antitone hsp_all ht_all ht.1) hk.le)
                    (D.hB_pos s_p hsp_all).le (D.hB_pos t ht_all).le (D.B_antitone hsp_all ht_all ht.1)
                  rw [hsp_eq] at hdec
                  have hQl : 0 < D.Q * D.l ^ 11 := mul_pos hQpos (pow_pos hl_pos 11)
                  have hsq_split : √(k * (k * D.lam t) * (1 + D.B t) * ellRaw (k * D.lam t) * vartheta (k * D.lam t) (D.B t)) =
                      k * √(D.lam t) * √((1 + D.B t) * ellRaw (k * D.lam t) * vartheta (k * D.lam t) (D.B t)) := by
                    rw [show k * (k * D.lam t) * (1 + D.B t) * ellRaw (k * D.lam t) * vartheta (k * D.lam t) (D.B t) =
                      (k ^ 2 * D.lam t) * ((1 + D.B t) * ellRaw (k * D.lam t) * vartheta (k * D.lam t) (D.B t)) by ring,
                      sqrt_mul (mul_nonneg (sq_nonneg k) (D.hlam_pos t ht_all).le), sqrt_mul (sq_nonneg k), sqrt_sq hk.le]
                  have hklam : k * D.lam t = k * √(D.lam t) * √(D.lam t) := by rw [mul_assoc, mul_self_sqrt (D.hlam_pos t ht_all).le]
                  calc k * D.lam t * S.zOf (k * D.lam t) (D.B t)
                      ≤ k * D.lam t * (C_dp * √((1 + D.B t) * ellRaw (k * D.lam t) * vartheta (k * D.lam t) (D.B t))) :=
                        mul_le_mul_of_nonneg_left hz_hi hκt.le
                    _ = (C_dp / cr) * (D.Q * D.l ^ 11 * (k * √(D.lam t) *
                          √((1 + D.B t) * ellRaw (k * D.lam t) * vartheta (k * D.lam t) (D.B t)))) *
                          (cr * √(D.lam t) / (D.Q * D.l ^ 11)) := by
                        rw [hklam]; field_simp [hcr.ne', hQl.ne']
                    _ = (C_dp / cr) * calT D.Q D.l k (fun τ => k * D.lam τ) D.B t * (cr * √(D.lam t) / (D.Q * D.l ^ 11)) := by
                        unfold calT; rw [hsq_split]
                    _ ≤ (C_dp / cr) * (4 * ((k * D.lam t) / (k * D.lam s_p)) ^ (1 / 4 : ℝ) * C_stop) * D.eta t :=
                        mul_le_mul (mul_le_mul_of_nonneg_left hdec (by positivity)) (D.heta_bd t ht_all).1 (by positivity) (by positivity)
                    _ = ((4 * C_dp / cr) * C_stop) * ((k * D.lam t) / (k * D.lam s_p)) ^ (1 / 4 : ℝ) * D.eta t := by ring
                have hint_post := integral_sigma_after_stop (κ := fun t => k * D.lam t) (η := D.eta)
                  (σ := fun t => k * D.lam t * S.zOf (k * D.lam t) (D.B t)) (M := (4 * C_dp / cr) * C_stop)
                  hsp_I.2 (by positivity) (fun t ht => mul_pos hk (D.hlam_pos t (hsub_ps' ht)))
                  (fun t ht => ((D.hlam_deriv t (hsub_ps' ht)).mono hsub_ps' |>.const_mul k).congr_deriv (by ring))
                  (D.heta_cont.mono hsub_ps') hσ_cont hσ_le
                exact hint_post.trans_eq (by dsimp [C_post]; ring)
        obtain ⟨s_p, hsm_lt_sp, hsp_le_s', hdom_mp, hpost_mp, hsup_mp⟩ := hsp_exists
        obtain ⟨vSol, c_anc, hlin, hode, halign⟩ := hcase4 D hL_4 hk_lo hk_hi
          hs0_lt_sε hsε_lt_sm hsm_lt_sp hsp_le_s' hsm_le_sb hTc_pos hε_lo hε_le_δ0
          hΔ_s0ε hint_s0ε hΔ_εm hTc_εm hΔ_ms' hdom_mp hpost_mp hsup_mp
        have hC4_le : C_4 ≤ C_pass := le_max_left _ _
        refine ⟨s_m, (qOfL2 hS (k * D.lam s_m) (D.B s_m), pOfL2 hS (k * D.lam s_m) (D.B s_m)), vSol, c_anc,
          ⟨hsm_I.1, hsm_le_sb⟩, Or.inr ⟨lt_of_le_of_lt (hΔ_ms' s_m (left_mem_Icc.2 hsm_lt_s'.le)) (neg_lt_zero.2 hε_pos), rfl⟩,
          hlin, fun g b hg => ?_, fun hsup b => ?_⟩
        · obtain ⟨hd, hanc, hc_bd, hv_bd⟩ := hode g b hg
          have hR_nn : 0 ≤ |b| + ∫ τ in D.s₀..D.s_e, ‖g τ‖ / D.wt τ :=
            add_nonneg (abs_nonneg _) (intervalIntegral.integral_nonneg (D.s0_lt_se hS).le fun τ _ => div_nonneg (norm_nonneg _) (D.wt_pos τ).le)
          exact ⟨hd, hanc, hc_bd.trans (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hQ_ge1 hC4_le) hR_nn),
            fun s hs => (hv_bd s hs).trans (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hQ_ge1 hC4_le) hR_nn)⟩
        · obtain ⟨u_hom, hue, hubd, hud, hual⟩ := halign hsup b
          refine ⟨u_hom, hue, hubd, fun s hs => ?_, fun s hs => ?_⟩
          · obtain ⟨u', hdu', hdu_bd⟩ := hud s hs
            exact ⟨u', hdu', hdu_bd.trans (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le D.hL_ge hC4_le) hQpos.le) (abs_nonneg _))⟩
          · exact (hual s hs).trans (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le D.hL_ge hC4_le) hQpos.le) (abs_nonneg _))

end SQG.PassageAux
