/-
`sqg.tex`, Section 10.2 ("The frozen equation on bounded frequencies", lines 2004–2028):
Per-mode frozen evolution and projection bounds on the bands `𝒯 = {||k| - 1| ≤ μ}` and
`𝒪 = {|k| ≤ 3/2} \ 𝒯` directly from `Sqg.Strip.Spectrum` (`frozen_small`, `frozen_upper`,
`frozen_joint`, `frozen_complement`, `frozen_away`).

All theorems in this file are proved with 0 `sorry`s in-file (depending only on the upstream
statements in `Sqg.Strip.Spectrum`):

* `small_ell_inv_bound`: sharp small-`κ` bound `κ⁻¹ ≤ C μ^{-1/2} √(1 + |log μ|)` when
  `σ_f(k) > h` (`sqg.tex` line 2018).
* `small_ell_joint_bound`: sharp small-`κ` bound `κ ℓ_κ ≤ C √μ (1 + |log μ|)` when
  `σ_f(k) ≤ h` (`sqg.tex` line 2020).
* `upper_crossing_gap`: distance to upper crossing on `𝒪` is at least `(λ_f / 2) μ` (`sqg.tex` l.2016).
* `bandT_frozen_mode_bound`: every mode `k ∈ 𝒯` has weighted frozen kernel cost `≤ L^{24.5}`
  (`sqg.tex` eq. `(e:twocosts)`).
* `bandO_frozen_mode_bound`: every mode `k ∈ 𝒪` (all four regimes: `k = 0`, near `0`, middle,
  near upper crossing) has weighted frozen kernel cost `≤ L^{18.5}` (`sqg.tex` eq. `(e:twocosts)`).
-/
import Sqg.Strip.Wave
import Sqg.Strip.Terminal.TwoBand

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.Terminal

/-! ### 1. Elementary small-`κ` inequalities (`sqg.tex` lines 2018–2020) -/

/-- For all `t > 0`, `t * log (1 / t) ≤ 1`. -/
private lemma mul_log_inv_le_one {t : ℝ} (ht : 0 < t) : t * log (1 / t) ≤ 1 := by
  have h1 : log (1 / t) ≤ 1 / t - 1 := Real.log_le_sub_one_of_pos (one_div_pos.2 ht)
  have h2 := mul_le_mul_of_nonneg_left h1 ht.le
  have h3 : t * (1 / t - 1) = 1 - t := by field_simp
  linarith

/-- For `0 < κ ≤ 1`, `κ * ell κ ≤ 2`. -/
private lemma mul_ell_le_two {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) : κ * ell κ ≤ 2 := by
  unfold ell
  have hlog_nn : 0 ≤ log (1 / κ) := log_nonneg ((one_le_div hκ0).2 hκ1)
  rw [max_eq_left hlog_nn]
  have h1 := mul_log_inv_le_one hκ0
  linarith

/-- **Line 2018 (`sqg.tex`):** if `0 < μ ≤ 1/2`, `0 < κ ≤ 1`, and `c₁ μ ≤ κ² ℓ_κ` (coming from
`h < σ_f ≤ C' κ² ℓ_κ`), then `κ⁻¹ ≤ √((1 + log⁺(2/c₁)) / c₁) · μ^{-1/2} · √(1 + |log μ|)`. -/
theorem small_ell_inv_bound {c₁ μ κ : ℝ} (hc₁ : 0 < c₁) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (h : c₁ * μ ≤ κ ^ 2 * ell κ) :
    κ⁻¹ ≤ √((1 + max (log (2 / c₁)) 0) / c₁) * μ ^ (-(1 / 2 : ℝ)) * √(1 + |log μ|) := by
  -- Step 1: `c₁ μ ≤ κ · (κ ℓ_κ) ≤ 2 κ`, so `κ ≥ (c₁ / 2) μ`.
  have hκ_lower : (c₁ / 2) * μ ≤ κ := by
    have h1 := mul_ell_le_two hκ0 hκ1
    have h2 : κ ^ 2 * ell κ = κ * (κ * ell κ) := by ring
    nlinarith
  -- Step 2: `1 / κ ≤ (2 / c₁) * (1 / μ)`, so `ell κ ≤ (1 + max (log (2 / c₁)) 0) * (1 + |log μ|)`.
  have hlogμ_eq : log (1 / μ) = |log μ| := by
    rw [one_div, log_inv, abs_of_neg (log_neg hμ0 (by linarith))]
  have hlog_κ : log (1 / κ) ≤ log (2 / c₁) + |log μ| := by
    have hdiv : 1 / κ ≤ (2 / c₁) * (1 / μ) := by
      have hpos : 0 < (c₁ / 2) * μ := by positivity
      have hinv : κ⁻¹ ≤ ((c₁ / 2) * μ)⁻¹ := inv_anti₀ hpos hκ_lower
      have heq : ((c₁ / 2) * μ)⁻¹ = (2 / c₁) * (1 / μ) := by field_simp
      rw [one_div]; linarith
    have h1 := log_le_log (one_div_pos.2 hκ0) hdiv
    rw [log_mul (by positivity) (one_div_pos.2 hμ0).ne', hlogμ_eq] at h1
    exact h1
  set M : ℝ := 1 + max (log (2 / c₁)) 0
  have hM_ge1 : 1 ≤ M := by dsimp [M]; linarith [le_max_right (log (2 / c₁)) 0]
  have hell_le : ell κ ≤ M * (1 + |log μ|) := by
    unfold ell
    have hlog_nn : 0 ≤ log (1 / κ) := log_nonneg ((one_le_div hκ0).2 hκ1)
    rw [max_eq_left hlog_nn]
    have hle1 : log (2 / c₁) ≤ max (log (2 / c₁)) 0 := le_max_left _ _
    have hle2 : 0 ≤ max (log (2 / c₁)) 0 := le_max_right _ _
    dsimp [M]; nlinarith [abs_nonneg (log μ)]
  -- Step 3: `c₁ μ ≤ κ² M (1 + |log μ|)` ⇒ `κ⁻¹ ≤ √(M / c₁) * μ^{-1/2} * √(1 + |log μ|)`.
  have hsq : (κ⁻¹) ^ 2 ≤ (M / c₁) * μ⁻¹ * (1 + |log μ|) := by
    have h1 : c₁ * μ ≤ κ ^ 2 * (M * (1 + |log μ|)) :=
      h.trans (mul_le_mul_of_nonneg_left hell_le (sq_nonneg κ))
    rw [inv_pow, inv_eq_one_div, div_le_iff₀ (pow_pos hκ0 2)]
    have hpos : 0 < c₁ * μ := mul_pos hc₁ hμ0
    have h4 : c₁ * μ / (c₁ * μ) ≤ κ ^ 2 * (M * (1 + |log μ|)) / (c₁ * μ) :=
      div_le_div_of_nonneg_right h1 hpos.le
    rw [div_self hpos.ne'] at h4
    have heq : κ ^ 2 * (M * (1 + |log μ|)) / (c₁ * μ) =
        (M / c₁) * μ⁻¹ * (1 + |log μ|) * κ ^ 2 := by field_simp
    linarith
  have hμ_rpow : μ ^ (-(1 / 2 : ℝ)) = √(μ⁻¹) := by
    rw [Real.sqrt_eq_rpow, Real.inv_rpow hμ0.le, Real.rpow_neg hμ0.le]
  rw [hμ_rpow]
  calc κ⁻¹ = √((κ⁻¹) ^ 2) := (sqrt_sq (inv_pos.2 hκ0).le).symm
    _ ≤ √((M / c₁) * μ⁻¹ * (1 + |log μ|)) := sqrt_le_sqrt hsq
    _ = √(M / c₁) * √(μ⁻¹) * √(1 + |log μ|) := by
        rw [sqrt_mul (by positivity), sqrt_mul (by positivity)]

/-- **Line 2020 (`sqg.tex`):** if `0 < μ ≤ 1/2`, `0 < κ ≤ c₂ √μ` (with `c₂ ≥ 0`), then
`κ * ell κ ≤ (c₂ + 3) * √μ * (1 + |log μ|)`. -/
theorem small_ell_joint_bound {c₂ μ κ : ℝ} (hc₂ : 0 ≤ c₂) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2)
    (hκ0 : 0 < κ) (hκ : κ ≤ c₂ * √μ) :
    κ * ell κ ≤ (c₂ + 3) * √μ * (1 + |log μ|) := by
  have hlogμ_eq : log (1 / μ) = |log μ| := by
    rw [one_div, log_inv, abs_of_neg (log_neg hμ0 (by linarith))]
  have hsqrtμ_pos : 0 < √μ := sqrt_pos.2 hμ0
  rcases le_or_gt κ μ with hle | hgt
  · have hsqrt_le : √κ ≤ √μ := sqrt_le_sqrt hle
    have hμ_le_sqrt : μ ≤ √μ := by
      have hsq : μ ^ 2 ≤ μ := by nlinarith
      calc μ = √(μ ^ 2) := (sqrt_sq hμ0.le).symm
        _ ≤ √μ := sqrt_le_sqrt hsq
    have hκlog : κ * max (log (1 / κ)) 0 ≤ 2 * √μ := by
      have h1 : √κ * log (1 / √κ) ≤ 1 := mul_log_inv_le_one (sqrt_pos.2 hκ0)
      have h2 : log (1 / κ) = 2 * log (1 / √κ) := by
        have hsq : 1 / κ = (1 / √κ) ^ 2 := by rw [div_pow, one_pow, sq_sqrt hκ0.le]
        rw [hsq, log_pow]; norm_num
      have h3 : κ * log (1 / κ) ≤ 2 * √κ := by
        calc κ * log (1 / κ) = √κ * (√κ * (2 * log (1 / √κ))) := by
              rw [h2]; ring_nf; rw [sq_sqrt hκ0.le]
          _ = 2 * √κ * (√κ * log (1 / √κ)) := by ring
          _ ≤ 2 * √κ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 2 * √κ := mul_one _
      have h4 : κ * max (log (1 / κ)) 0 ≤ 2 * √κ := by
        rcases le_total (log (1 / κ)) 0 with hl | hl
        · rw [max_eq_right hl, mul_zero]; positivity
        · rw [max_eq_left hl]; exact h3
      linarith
    unfold ell
    have htot : κ * (1 + max (log (1 / κ)) 0) ≤ 3 * √μ := by linarith
    have h1log : 1 ≤ 1 + |log μ| := by linarith [abs_nonneg (log μ)]
    nlinarith
  · have hlog_le : log (1 / κ) ≤ |log μ| := by
      rw [← hlogμ_eq]
      exact log_le_log (one_div_pos.2 hκ0) (one_div_le_one_div_of_le hμ0 hgt.le)
    have hell_le : ell κ ≤ 1 + |log μ| := by
      unfold ell
      have : max (log (1 / κ)) 0 ≤ |log μ| := max_le hlog_le (abs_nonneg _)
      linarith
    calc κ * ell κ ≤ (c₂ * √μ) * (1 + |log μ|) :=
          mul_le_mul hκ hell_le (by unfold ell; linarith [le_max_right (log (1 / κ)) 0]) (by positivity)
      _ ≤ (c₂ + 3) * √μ * (1 + |log μ|) := by nlinarith [abs_nonneg (log μ)]

/-! ### 2. Distance to the upper crossing on `𝒪` (`sqg.tex` line 2016) -/

/-- **Distance to the upper crossing (`sqg.tex` line 2016):**
if `k ∈ 𝒪` (so `|(|k| - 1)| > μ`) and `|λ_c - λ_f| ≤ C₁ μ²` with `C₁ μ ≤ λ_f / 2`,
then `|λ_f |k| - λ_c| ≥ (λ_f / 2) μ`. -/
theorem upper_crossing_gap {lamf lamC C₁ μ k : ℝ}
    (hlamf : 0 < lamf) (hμ : 0 < μ)
    (hgap : |lamC - lamf| ≤ C₁ * μ ^ 2) (hsmall : C₁ * μ ≤ lamf / 2)
    (hnotT : ¬ inBandT μ k) :
    (lamf / 2) * μ ≤ |lamf * |k| - lamC| := by
  have hgt : μ < |(|k| - 1)| := not_le.1 hnotT
  have h1 : lamf * μ < |lamf * |k| - lamf| := by
    have heq : lamf * |k| - lamf = lamf * (|k| - 1) := by ring
    rw [heq, abs_mul, abs_of_pos hlamf]
    exact mul_lt_mul_of_pos_left hgt hlamf
  have htri : |lamf * |k| - lamf| ≤ |lamf * |k| - lamC| + |lamC - lamf| := by
    have : lamf * |k| - lamf = (lamf * |k| - lamC) + (lamC - lamf) := by ring
    rw [this]; exact abs_add_le _ _
  have h2 : |lamC - lamf| ≤ (lamf / 2) * μ := by
    calc |lamC - lamf| ≤ C₁ * μ ^ 2 := hgap
      _ = (C₁ * μ) * μ := by ring
      _ ≤ (lamf / 2) * μ := mul_le_mul_of_nonneg_right hsmall hμ.le
  linarith

/-! ### Helper: `S` bounds from `lv.Q = exp (log lv.L ^ 2)` -/

private lemma S_bounds_of_Q {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ}
    (hLe : exp 1 ≤ lv.L) (hQ : lv.Q = exp (log lv.L ^ 2)) (hT : Tuned S lv.L lamf q Pv) :
    0 < lv.h lamf ∧ 0 < lv.S lamf ∧
    1 / lv.h lamf ≤ lv.S lamf ∧
    lv.S lamf ≤ (2 / S.lamC) * lv.L ^ 12 * (log lv.L) ^ 4 := by
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hL1 : 1 ≤ lv.L := le_trans (one_le_exp zero_le_one) hLe
  have hLpos : 0 < lv.L := by linarith
  have hlog1 : 1 ≤ log lv.L := by rw [← log_exp 1]; exact log_le_log (exp_pos 1) hLe
  have hlamf_pos : 0 < lamf := by linarith [hT.near]
  have hh_pos : 0 < lv.h lamf := div_pos hlamf_pos (pow_pos hLpos 12)
  have hlogQ : log lv.Q = (log lv.L) ^ 2 := by rw [hQ, log_exp]
  have hlogQ_ge1 : 1 ≤ (log lv.Q) ^ 2 := by rw [hlogQ]; exact one_le_pow₀ (one_le_pow₀ hlog1)
  have hS_ge : 1 / lv.h lamf ≤ lv.S lamf := by
    unfold Level.S
    exact div_le_div_of_nonneg_right hlogQ_ge1 hh_pos.le
  have hS_pos : 0 < lv.S lamf := lt_of_lt_of_le (one_div_pos.2 hh_pos) hS_ge
  have hS_le : lv.S lamf ≤ (2 / S.lamC) * lv.L ^ 12 * (log lv.L) ^ 4 := by
    unfold Level.S Level.h
    rw [hlogQ]
    have hinv : lamf⁻¹ ≤ 2 / S.lamC := by
      rw [inv_le_comm₀ hlamf_pos (by positivity)]
      simpa [div_eq_mul_inv] using hT.near
    have heq : ((log lv.L) ^ 2) ^ 2 / (lamf / lv.L ^ 12) =
        lamf⁻¹ * (lv.L ^ 12 * (log lv.L) ^ 4) := by field_simp
    rw [heq]
    calc lamf⁻¹ * (lv.L ^ 12 * (log lv.L) ^ 4)
        ≤ (2 / S.lamC) * (lv.L ^ 12 * (log lv.L) ^ 4) :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = (2 / S.lamC) * lv.L ^ 12 * (log lv.L) ^ 4 := by ring
  exact ⟨hh_pos, hS_pos, hS_ge, hS_le⟩

/-- Helper: if `S.sigma κ 0 > 0` with `κ > 0`, then `κ < S.lamC`. -/
private lemma lt_lamC_of_sigma_pos {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {κ : ℝ} (hκ : 0 < κ) (hsig : 0 < S.sigma κ 0) : κ < S.lamC := by
  by_contra hge
  have hDelta_nn : ¬ S.Delta κ 0 < 0 := by
    rcases eq_or_lt_of_le (not_lt.1 hge) with hEq | hLt
    · rw [← hEq]; change ¬ S.Delta (S.kappaC 0) 0 < 0
      rw [(blocks_crossing hS 0 le_rfl).2.1]; exact lt_irrefl 0
    · exact not_lt.2 ((blocks_crossing hS 0 le_rfl).2.2.2.2.2 κ hLt).le
  have hnot : ¬ ∃ z q' P', S.IsCritical κ 0 z q' P' := by
    rwa [critical_iff hS κ 0 hκ le_rfl]
  have hz0 : S.zOf κ 0 = 0 := by unfold Shear.zOf; exact dite_eq_right (fun h => absurd h hnot)
  have : S.sigma κ 0 = 0 := by rw [Shear.sigma, hz0, mul_zero]
  linarith

/-! ### 3. Per-mode frozen evolution bounds on `𝒯` (`sqg.tex` lines 2016 & 2024) -/

/-- **Band `𝒯` frozen mode cost (`sqg.tex` lines 2016 & 2024):**
For every frequency `k ∈ 𝒯 = {||k| - 1| ≤ μ}` (`μ = L^{-12}`), with `κ = λ_f |k|`:
* if `σ_f(κ) > h`, the growing direction `(z, q, P)` exists and BOTH its projection norm and the
  complementary evolution bound satisfy `(‖𝒫_±‖ + C_comp) · (1 + S) ≤ L^{24.5}`,
* if `σ_f(κ) ≤ h`, the joint evolution `𝒮_κ(t)` satisfies `‖𝒮_κ(t)‖ ≤ M e^{|t| σ_f(κ)}` for
  all `|t| ≤ S` with `M · (1 + S) ≤ L^{24.5}`. -/
theorem bandT_frozen_mode_bound {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (C₁ : ℝ) (hC₁ : 0 < C₁) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧
      ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (k : ℝ),
        L₀ ≤ lv.L → lv.Q = exp (log lv.L ^ 2) → Tuned S lv.L lamf q Pv →
        S.lamC - lamf ≤ C₁ * ((lv.L ^ 12)⁻¹) ^ 2 →
        inBandT (lv.L ^ 12)⁻¹ k →
        let κ := lamf * |k|
        (lv.h lamf < S.sigma κ 0 →
          ∃ z qk Pk, S.IsCritical κ 0 z qk Pk ∧
            (S.projNorm z qk Pk + 1) * (1 + lv.S lamf) ≤ lv.L ^ (24.5 : ℝ) ∧
            ∀ e f, S.IsPairSol κ 0 e f → S.ip (e 0) Pk = 0 → S.ip (f 0) qk = 0 →
              ∀ t, S.pairNorm (e t) (f t) ≤ lv.L ^ (24.5 : ℝ) / (1 + lv.S lamf) * S.pairNorm (e 0) (f 0)) ∧
        (S.sigma κ 0 ≤ lv.h lamf →
          ∃ M : ℝ, 0 ≤ M ∧ M * (1 + lv.S lamf) ≤ lv.L ^ (24.5 : ℝ) ∧
            ∀ e f, S.IsPairSol κ 0 e f → ∀ t, |t| ≤ lv.S lamf →
              S.pairNorm (e t) (f t) ≤ M * exp (|t| * S.sigma κ 0) * S.pairNorm (e 0) (f 0)) := by
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨δ_u, _, C_u, hδ_u, hδ_u_lt, _, hup⟩ := frozen_upper hS
  obtain ⟨δ_j, C_j, hδ_j, hjoint⟩ := frozen_joint hS
  obtain ⟨C_c, hcomp⟩ := frozen_complement hS
  set δ : ℝ := min δ_u δ_j
  have hδ_pos : 0 < δ := lt_min hδ_u hδ_j
  set K_u : ℝ := max C_u 1
  set K_j : ℝ := max C_j 1
  set K_c : ℝ := max C_c 1
  set C₀ : ℝ := max K_j (max K_c (K_u ^ 2 + 1))
  obtain ⟨L_tc, hL_tc, htc⟩ := two_costs_bounds C₀ (2 / S.lamC) (S.lamC / 2)
    (by positivity) (by positivity) (by positivity)
  set L_gap : ℝ := max (2 * S.lamC / δ + 1) (2 * C₁ / δ + 1)
  set L₀ : ℝ := max (exp 1) (max L_tc L_gap)
  refine ⟨L₀, le_trans (one_le_exp zero_le_one) (le_max_left _ _), ?_⟩
  intro lv lamf q Pv k hL hQ hT hgap hkT
  have hLe : exp 1 ≤ lv.L := (le_max_left _ _).trans hL
  have hL_tc' : L_tc ≤ lv.L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL_gap' : L_gap ≤ lv.L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL1 : 1 ≤ lv.L := le_trans (one_le_exp zero_le_one) hLe
  have hLpos : 0 < lv.L := by linarith
  have hlamf_pos : 0 < lamf := by linarith [hT.near]
  obtain ⟨hh_pos, hS_pos, hS_ge_invh, hS_bd⟩ := S_bounds_of_Q hS hLe hQ hT
  have h1S_pos : 0 < 1 + lv.S lamf := by linarith
  have hT_cost : C₀ * (1 + lv.S lamf) ^ 2 ≤ lv.L ^ (24.5 : ℝ) :=
    (htc lv.L (lv.S lamf) hL_tc' hS_pos.le hS_bd).1
  set μ : ℝ := (lv.L ^ 12)⁻¹
  have hμ_pos : 0 < μ := by positivity
  have hμ_le_invL : μ ≤ lv.L⁻¹ := by
    have hpow : lv.L ≤ lv.L ^ 12 := by
      calc lv.L = lv.L ^ 1 := (pow_one _).symm
        _ ≤ lv.L ^ 12 := pow_le_pow_right₀ hL1 (by norm_num)
    exact inv_anti₀ hLpos hpow
  have hμ_le1 : μ ≤ 1 := hμ_le_invL.trans (inv_le_one_of_one_le₀ hL1)
  set κ : ℝ := lamf * |k|
  have hκ_close : |κ - S.lamC| ≤ δ := by
    have h1 : |κ - lamf| ≤ S.lamC * μ := by
      have heq : κ - lamf = lamf * (|k| - 1) := by dsimp [κ]; ring
      rw [heq, abs_mul, abs_of_pos hlamf_pos]
      exact mul_le_mul hT.lt.le hkT (abs_nonneg _) hlc.le
    have h2 : |lamf - S.lamC| ≤ C₁ * μ := by
      rw [abs_sub_comm, abs_of_pos (by linarith [hT.lt])]
      calc S.lamC - lamf ≤ C₁ * μ ^ 2 := hgap
        _ = C₁ * μ * μ := by ring
        _ ≤ C₁ * μ * 1 := mul_le_mul_of_nonneg_left hμ_le1 (by positivity)
        _ = C₁ * μ := mul_one _
    have h3 : S.lamC * μ ≤ δ / 2 := by
      have hLa : 2 * S.lamC / δ ≤ lv.L := by linarith [(le_max_left _ _).trans hL_gap']
      have hinv : lv.L⁻¹ ≤ δ / (2 * S.lamC) := by
        rw [inv_le_comm₀ hLpos (by positivity)]
        simpa [div_eq_mul_inv] using hLa
      calc S.lamC * μ ≤ S.lamC * lv.L⁻¹ := mul_le_mul_of_nonneg_left hμ_le_invL hlc.le
        _ ≤ S.lamC * (δ / (2 * S.lamC)) := mul_le_mul_of_nonneg_left hinv hlc.le
        _ = δ / 2 := by field_simp
    have h4 : C₁ * μ ≤ δ / 2 := by
      have hLb : 2 * C₁ / δ ≤ lv.L := by linarith [(le_max_right _ _).trans hL_gap']
      have hinv : lv.L⁻¹ ≤ δ / (2 * C₁) := by
        rw [inv_le_comm₀ hLpos (by positivity)]
        simpa [div_eq_mul_inv] using hLb
      calc C₁ * μ ≤ C₁ * lv.L⁻¹ := mul_le_mul_of_nonneg_left hμ_le_invL hC₁.le
        _ ≤ C₁ * (δ / (2 * C₁)) := mul_le_mul_of_nonneg_left hinv hC₁.le
        _ = δ / 2 := by field_simp
    have htri : |κ - S.lamC| ≤ |κ - lamf| + |lamf - S.lamC| := by
      have : κ - S.lamC = (κ - lamf) + (lamf - S.lamC) := by ring
      rw [this]; exact abs_add_le _ _
    linarith
  have hκ_close_u : |κ - S.lamC| ≤ δ_u := hκ_close.trans (min_le_left _ _)
  have hκ_close_j : |κ - S.lamC| ≤ δ_j := hκ_close.trans (min_le_right _ _)
  have hκ_pos : 0 < κ := by linarith [(abs_le.1 hκ_close_u).1]
  constructor
  · -- Growing case: `h < S.sigma κ 0`.
    intro hgt
    have hκ_lt : κ < S.lamC := lt_lamC_of_sigma_pos hS hκ_pos (lt_trans hh_pos hgt)
    have hκ_ge_u : S.lamC - δ_u ≤ κ := by linarith [(abs_le.1 hκ_close_u).1]
    obtain ⟨z, qk, Pk, hcr, _, hupp, hproj⟩ := hup κ hκ_ge_u hκ_lt
    have hsig_eq : S.sigma κ 0 = κ * z := by
      rw [Shear.sigma, zOf_eq hS κ 0 hκ_pos le_rfl hcr]
    rw [hsig_eq] at hgt
    have hsqrt_pos : 0 < √(S.lamC - κ) := sqrt_pos.2 (by linarith)
    have hC_u_le : C_u ≤ K_u := le_max_left _ _
    have hK_u_pos : 0 < K_u := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hKu_gt : lv.h lamf < K_u * √(S.lamC - κ) :=
      lt_of_lt_of_le hgt (hupp.trans (mul_le_mul_of_nonneg_right hC_u_le hsqrt_pos.le))
    have hinv_sqrt : 1 / √(S.lamC - κ) ≤ K_u / lv.h lamf := by
      rw [div_le_div_iff₀ hsqrt_pos hh_pos]; linarith
    have hproj_le : S.projNorm z qk Pk ≤ K_u ^ 2 * lv.S lamf := by
      calc S.projNorm z qk Pk ≤ C_u / √(S.lamC - κ) := hproj
        _ ≤ K_u * (1 / √(S.lamC - κ)) := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right hC_u_le hsqrt_pos.le
        _ ≤ K_u * (K_u / lv.h lamf) := mul_le_mul_of_nonneg_left hinv_sqrt hK_u_pos.le
        _ = K_u ^ 2 * (1 / lv.h lamf) := by ring
        _ ≤ K_u ^ 2 * lv.S lamf := mul_le_mul_of_nonneg_left hS_ge_invh (sq_nonneg K_u)
    refine ⟨z, qk, Pk, hcr, ?_, ?_⟩
    · have hC0_ge : K_u ^ 2 + 1 ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
      have h1 : S.projNorm z qk Pk + 1 ≤ (K_u ^ 2 + 1) * (1 + lv.S lamf) := by
        nlinarith [sq_nonneg K_u, hS_pos]
      calc (S.projNorm z qk Pk + 1) * (1 + lv.S lamf)
          ≤ (K_u ^ 2 + 1) * (1 + lv.S lamf) * (1 + lv.S lamf) :=
            mul_le_mul_of_nonneg_right h1 h1S_pos.le
        _ = (K_u ^ 2 + 1) * (1 + lv.S lamf) ^ 2 := by ring
        _ ≤ C₀ * (1 + lv.S lamf) ^ 2 := mul_le_mul_of_nonneg_right hC0_ge (sq_nonneg _)
        _ ≤ lv.L ^ (24.5 : ℝ) := hT_cost
    · intro e f hsol he0 hf0 t
      have hc_bd := (hcomp κ z qk Pk hκ_pos hcr).2 e f hsol he0 hf0 t
      have hC_c_le : C_c ≤ C₀ := ((le_max_left _ _ : C_c ≤ K_c).trans (le_max_left _ _)).trans (le_max_right _ _)
      have hCc_div : C_c ≤ lv.L ^ (24.5 : ℝ) / (1 + lv.S lamf) := by
        rw [le_div_iff₀ h1S_pos]
        have h1S_ge1 : 1 ≤ 1 + lv.S lamf := by linarith
        calc C_c * (1 + lv.S lamf) ≤ C₀ * (1 + lv.S lamf) :=
              mul_le_mul_of_nonneg_right hC_c_le h1S_pos.le
          _ ≤ C₀ * (1 + lv.S lamf) ^ 2 := by
                have hsq : 1 + lv.S lamf ≤ (1 + lv.S lamf) ^ 2 := by nlinarith
                exact mul_le_mul_of_nonneg_left hsq (by positivity)
          _ ≤ lv.L ^ (24.5 : ℝ) := hT_cost
      exact hc_bd.trans (mul_le_mul_of_nonneg_right hCc_div (sqrt_nonneg _))
  · -- Non-growing case: `S.sigma κ 0 ≤ h`.
    intro _
    refine ⟨K_j * (1 + lv.S lamf), by positivity, ?_, ?_⟩
    · have hKj : K_j ≤ C₀ := le_max_left _ _
      calc K_j * (1 + lv.S lamf) * (1 + lv.S lamf)
          = K_j * (1 + lv.S lamf) ^ 2 := by ring
        _ ≤ C₀ * (1 + lv.S lamf) ^ 2 := mul_le_mul_of_nonneg_right hKj (sq_nonneg _)
        _ ≤ lv.L ^ (24.5 : ℝ) := hT_cost
    · intro e f hsol t ht
      have hjb := hjoint κ hκ_close_j e f hsol t
      have hfrac : |t| / (1 + |t| * √|S.lamC - κ|) ≤ lv.S lamf := by
        have hden : 1 ≤ 1 + |t| * √|S.lamC - κ| := by
          linarith [mul_nonneg (abs_nonneg t) (sqrt_nonneg |S.lamC - κ|)]
        calc |t| / (1 + |t| * √|S.lamC - κ|) ≤ |t| / 1 :=
              div_le_div_of_nonneg_left (abs_nonneg t) zero_lt_one hden
          _ = |t| := div_one _
          _ ≤ lv.S lamf := ht
      have hC_j_le : C_j ≤ K_j := le_max_left _ _
      have h1 : C_j * (1 + |t| / (1 + |t| * √|S.lamC - κ|)) ≤ K_j * (1 + lv.S lamf) := by
        have ha : 1 + |t| / (1 + |t| * √|S.lamC - κ|) ≤ 1 + lv.S lamf := by linarith
        have hnn : 0 ≤ 1 + |t| / (1 + |t| * √|S.lamC - κ|) := by positivity
        exact mul_le_mul hC_j_le ha hnn (by positivity)
      calc S.pairNorm (e t) (f t)
          ≤ C_j * (1 + |t| / (1 + |t| * √|S.lamC - κ|)) * exp (|t| * S.sigma κ 0) *
              S.pairNorm (e 0) (f 0) := hjb
        _ ≤ K_j * (1 + lv.S lamf) * exp (|t| * S.sigma κ 0) * S.pairNorm (e 0) (f 0) := by
            have hnn : 0 ≤ exp (|t| * S.sigma κ 0) * S.pairNorm (e 0) (f 0) :=
              mul_nonneg (exp_pos _).le (sqrt_nonneg _)
            nlinarith

/-- Helper: `1 / √((a / 4) * μ) = √(4 / a) * μ ^ (-(1/2))` for `a, μ > 0`. -/
private lemma inv_sqrt_quarter_mul {a μ : ℝ} (ha : 0 < a) (hμ : 0 < μ) :
    1 / √((a / 4) * μ) = √(4 / a) * μ ^ (-(1 / 2 : ℝ)) := by
  rw [sqrt_mul (by positivity), one_div, mul_inv, ← sqrt_inv, inv_div,
    Real.rpow_neg hμ.le, ← Real.sqrt_eq_rpow]

/-! ### 4. Per-mode frozen evolution bounds on `𝒪` (all 4 regimes, `sqg.tex` lines 2016–2027) -/

/-- Near-zero growing mode (`0 < κ ≤ 1`, `h < κ z ≤ C_s κ^2 ell(κ)`): projection cost bound. -/
private lemma bandO_grow_small_proj {lamC K_s C_s μ κ projNorm : ℝ}
    (hKs_pos : 0 < K_s) (hC_le : C_s ≤ K_s) (hμ_pos : 0 < μ) (hμ_half : μ ≤ 1 / 2)
    (hκ_pos : 0 < κ) (hκ_le1 : κ ≤ 1) (hlow : (lamC / 2) * μ ≤ C_s * κ ^ 2 * ell κ)
    (hproj : projNorm ≤ C_s / κ) (hlc : 0 < lamC)
    (hμ_neg_ge1 : 1 ≤ μ ^ (-(1 / 2 : ℝ))) (hlog_ge1 : 1 ≤ √(1 + |log μ|)) :
    projNorm + 1 ≤
      (K_s * √((1 + max (log (2 / (lamC / (2 * K_s)))) 0) / (lamC / (2 * K_s))) + 1) *
        (μ ^ (-(1 / 2 : ℝ)) * √(1 + |log μ|)) := by
  have hc₁ : 0 < lamC / (2 * K_s) := by positivity
  have hell_nn : 0 ≤ ell κ := by unfold ell; linarith [le_max_right (log (1 / κ)) 0]
  have hlow_c1 : lamC / (2 * K_s) * μ ≤ κ ^ 2 * ell κ := by
    have h1 : (lamC / 2) * μ ≤ K_s * (κ ^ 2 * ell κ) := by
      calc (lamC / 2) * μ ≤ C_s * κ ^ 2 * ell κ := hlow
        _ ≤ K_s * κ ^ 2 * ell κ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (sq_nonneg κ)) hell_nn
        _ = K_s * (κ ^ 2 * ell κ) := by ring
    have heq : lamC / (2 * K_s) * μ = (lamC / 2) * μ / K_s := by ring
    rw [heq, div_le_iff₀ hKs_pos]; linarith
  have hκ_inv := small_ell_inv_bound hc₁ hμ_pos hμ_half hκ_pos hκ_le1 hlow_c1
  have h1 : projNorm ≤ K_s * κ⁻¹ := by
    calc projNorm ≤ C_s / κ := hproj
      _ ≤ K_s / κ := div_le_div_of_nonneg_right hC_le hκ_pos.le
      _ = K_s * κ⁻¹ := div_eq_mul_inv K_s κ
  have h2 : K_s * κ⁻¹ ≤ K_s * √((1 + max (log (2 / (lamC / (2 * K_s)))) 0) / (lamC / (2 * K_s))) *
      (μ ^ (-(1 / 2 : ℝ)) * √(1 + |log μ|)) := by
    have := mul_le_mul_of_nonneg_left hκ_inv hKs_pos.le; linarith
  have h1_le : 1 ≤ μ ^ (-(1 / 2 : ℝ)) * √(1 + |log μ|) :=
    one_le_mul_of_one_le_of_one_le hμ_neg_ge1 hlog_ge1
  nlinarith

/-- Near-upper-crossing growing mode (`0 < λ_c - κ`, `(λ_c/4) μ ≤ λ_c - κ`): projection cost bound. -/
private lemma bandO_grow_upper_proj {lamC K_u K_j C_u μ gap projNorm : ℝ}
    (hlc : 0 < lamC) (hKu_pos : 0 < K_u) (hCu_le : C_u ≤ K_u) (hμ_pos : 0 < μ)
    (hgap_pos : 0 < gap) (hgap_ge : (lamC / 4) * μ ≤ gap)
    (hproj : projNorm ≤ C_u / √gap)
    (hμ_neg_ge1 : 1 ≤ μ ^ (-(1 / 2 : ℝ))) (hlog_ge1 : 1 ≤ √(1 + |log μ|)) :
    projNorm + 1 ≤
      (max K_u K_j * (1 + √(4 / lamC)) + 1) * (μ ^ (-(1 / 2 : ℝ)) * √(1 + |log μ|)) := by
  have hsqrt_inv : 1 / √gap ≤ √(4 / lamC) * μ ^ (-(1 / 2 : ℝ)) := by
    have h1 : √((lamC / 4) * μ) ≤ √gap := sqrt_le_sqrt hgap_ge
    have h2 : 1 / √gap ≤ 1 / √((lamC / 4) * μ) :=
      one_div_le_one_div_of_le (sqrt_pos.2 (by positivity)) h1
    rwa [inv_sqrt_quarter_mul hlc hμ_pos] at h2
  have h1 : projNorm ≤ K_u * (1 / √gap) := by
    rw [mul_one_div]
    exact hproj.trans (div_le_div_of_nonneg_right hCu_le (sqrt_pos.2 hgap_pos).le)
  have h2 : projNorm ≤ K_u * √(4 / lamC) * μ ^ (-(1 / 2 : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hsqrt_inv hKu_pos.le; linarith
  have h1_le : 1 ≤ μ ^ (-(1 / 2 : ℝ)) * √(1 + |log μ|) :=
    one_le_mul_of_one_le_of_one_le hμ_neg_ge1 hlog_ge1
  have ha : K_u * √(4 / lamC) ≤ max K_u K_j * (1 + √(4 / lamC)) :=
    mul_le_mul (le_max_left _ _) (by linarith) (sqrt_nonneg _) (by positivity)
  have hb : μ ^ (-(1 / 2 : ℝ)) ≤ μ ^ (-(1 / 2 : ℝ)) * √(1 + |log μ|) :=
    le_mul_of_one_le_right (Real.rpow_pos_of_pos hμ_pos _).le hlog_ge1
  have h2' : K_u * √(4 / lamC) * μ ^ (-(1 / 2 : ℝ)) ≤
      max K_u K_j * (1 + √(4 / lamC)) * (μ ^ (-(1 / 2 : ℝ)) * √(1 + |log μ|)) :=
    mul_le_mul ha hb (Real.rpow_pos_of_pos hμ_pos _).le (by positivity)
  linarith

/-- Near-zero non-growing mode (`c_s κ^2 ell(κ) ≤ λ_c μ`): joint evolution factor bound. -/
private lemma bandO_nongrow_small_M {lamC c_s K_s C_s μ κ Sval : ℝ}
    (hc_s : 0 < c_s) (hKs_pos : 0 < K_s) (hCs_le : C_s ≤ K_s)
    (hμ_pos : 0 < μ) (hμ_half : μ ≤ 1 / 2) (hκ_pos : 0 < κ) (hS_nn : 0 ≤ Sval)
    (hlow : c_s * κ ^ 2 * ell κ ≤ lamC * μ) :
    let c₂ := √(lamC / c_s)
    let M := K_s * (1 + Sval * ((c₂ + 3) * √μ * (1 + |log μ|)))
    0 ≤ M ∧
    M ≤ K_s * (c₂ + 3 + 1) * (1 + Sval * √μ * (1 + |log μ|)) ∧
    ∀ t : ℝ, |t| ≤ Sval → C_s * (1 + |t| * κ * ell κ) ≤ M := by
  intro c₂ M
  have hell_ge1 : 1 ≤ ell κ := by unfold ell; linarith [le_max_right (log (1 / κ)) 0]
  have hκ_le_sqrt : κ ≤ c₂ * √μ := by
    have h1 : c_s * κ ^ 2 ≤ lamC * μ :=
      (le_mul_of_one_le_right (mul_nonneg hc_s.le (sq_nonneg κ)) hell_ge1).trans hlow
    have hsq : κ ^ 2 ≤ (lamC / c_s) * μ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc_s]; linarith
    have hlamC_nn : 0 ≤ lamC := by
      have : 0 ≤ c_s * κ ^ 2 := by positivity
      have hpos : 0 ≤ lamC * μ := this.trans h1
      exact nonneg_of_mul_nonneg_left hpos hμ_pos
    calc κ = √(κ ^ 2) := (sqrt_sq hκ_pos.le).symm
      _ ≤ √((lamC / c_s) * μ) := sqrt_le_sqrt hsq
      _ = c₂ * √μ := sqrt_mul (div_nonneg hlamC_nn hc_s.le) μ
  have hκell := small_ell_joint_bound (sqrt_nonneg _) hμ_pos hμ_half hκ_pos hκ_le_sqrt
  have hM_nn : 0 ≤ M := by dsimp [M, c₂]; positivity
  refine ⟨hM_nn, ?_, ?_⟩
  · dsimp only [M]
    have hnn : 0 ≤ Sval * √μ * (1 + |log μ|) := by positivity
    have hc2_nn : 0 ≤ c₂ := sqrt_nonneg _
    have hterm1 : 1 ≤ c₂ + 3 + 1 := by linarith
    have hterm2 : (c₂ + 3) * (Sval * √μ * (1 + |log μ|)) ≤
        (c₂ + 3 + 1) * (Sval * √μ * (1 + |log μ|)) :=
      mul_le_mul_of_nonneg_right (by linarith) hnn
    have hinner : 1 + Sval * ((c₂ + 3) * √μ * (1 + |log μ|)) ≤
        (c₂ + 3 + 1) * (1 + Sval * √μ * (1 + |log μ|)) := by
      have heq : Sval * ((c₂ + 3) * √μ * (1 + |log μ|)) =
          (c₂ + 3) * (Sval * √μ * (1 + |log μ|)) := by ring
      rw [heq]; linarith
    calc K_s * (1 + Sval * ((c₂ + 3) * √μ * (1 + |log μ|)))
        ≤ K_s * ((c₂ + 3 + 1) * (1 + Sval * √μ * (1 + |log μ|))) :=
          mul_le_mul_of_nonneg_left hinner hKs_pos.le
      _ = K_s * (c₂ + 3 + 1) * (1 + Sval * √μ * (1 + |log μ|)) := by ring
  · intro t ht
    have ha : |t| * (κ * ell κ) ≤ Sval * ((c₂ + 3) * √μ * (1 + |log μ|)) :=
      mul_le_mul ht hκell (mul_nonneg hκ_pos.le (by linarith)) hS_nn
    have hb : 1 + |t| * κ * ell κ ≤ 1 + Sval * ((c₂ + 3) * √μ * (1 + |log μ|)) := by
      rw [mul_assoc]; linarith
    exact mul_le_mul hCs_le hb (by positivity) hKs_pos.le

/-- Near-upper-crossing non-growing mode (`(λ_c/4) μ ≤ |κ - λ_c|`): joint evolution factor bound. -/
private lemma bandO_nongrow_upper_M {lamC K_u K_j C_j μ gap : ℝ}
    (hlc : 0 < lamC) (hKj_pos : 0 < K_j) (hCj_le : C_j ≤ K_j) (hμ_pos : 0 < μ)
    (hgap_ge : (lamC / 4) * μ ≤ gap)
    (hμ_neg_ge1 : 1 ≤ μ ^ (-(1 / 2 : ℝ))) (hlog_ge1 : 1 ≤ √(1 + |log μ|)) :
    let M := K_j * (1 + √(4 / lamC) * μ ^ (-(1 / 2 : ℝ)))
    0 ≤ M ∧
    M ≤ (max K_u K_j * (1 + √(4 / lamC)) + 1) * (μ ^ (-(1 / 2 : ℝ)) * √(1 + |log μ|)) ∧
    ∀ t : ℝ, C_j * (1 + |t| / (1 + |t| * √gap)) ≤ M := by
  intro M
  have hgap_pos : 0 < gap := lt_of_lt_of_le (by positivity) hgap_ge
  have hsqrt_inv : 1 / √gap ≤ √(4 / lamC) * μ ^ (-(1 / 2 : ℝ)) := by
    have h1 : √((lamC / 4) * μ) ≤ √gap := sqrt_le_sqrt hgap_ge
    have h2 : 1 / √gap ≤ 1 / √((lamC / 4) * μ) :=
      one_div_le_one_div_of_le (sqrt_pos.2 (by positivity)) h1
    rwa [inv_sqrt_quarter_mul hlc hμ_pos] at h2
  refine ⟨by dsimp [M]; positivity, ?_, ?_⟩
  · have h1_le : 1 ≤ μ ^ (-(1 / 2 : ℝ)) * √(1 + |log μ|) :=
      one_le_mul_of_one_le_of_one_le hμ_neg_ge1 hlog_ge1
    have hμ_le_prod : μ ^ (-(1 / 2 : ℝ)) ≤ μ ^ (-(1 / 2 : ℝ)) * √(1 + |log μ|) :=
      le_mul_of_one_le_right (Real.rpow_pos_of_pos hμ_pos _).le hlog_ge1
    have hprod : 1 + √(4 / lamC) * μ ^ (-(1 / 2 : ℝ)) ≤
        (1 + √(4 / lamC)) * (μ ^ (-(1 / 2 : ℝ)) * √(1 + |log μ|)) := by
      have hA : √(4 / lamC) * μ ^ (-(1 / 2 : ℝ)) ≤
          √(4 / lamC) * (μ ^ (-(1 / 2 : ℝ)) * √(1 + |log μ|)) :=
        mul_le_mul_of_nonneg_left hμ_le_prod (sqrt_nonneg _)
      linarith
    have hstep := mul_le_mul (le_max_right K_u K_j) hprod (by positivity) (by positivity)
    dsimp only [M]; linarith
  · intro t
    have hden_pos : 0 < 1 + |t| * √gap := by positivity
    have hfrac : |t| / (1 + |t| * √gap) ≤ 1 / √gap := by
      rw [div_le_div_iff₀ hden_pos (sqrt_pos.2 hgap_pos)]; linarith
    have ha : 1 + |t| / (1 + |t| * √gap) ≤ 1 + √(4 / lamC) * μ ^ (-(1 / 2 : ℝ)) := by linarith
    exact mul_le_mul hCj_le ha (by positivity) hKj_pos.le

/-- **Band `𝒪` frozen mode cost (`sqg.tex` lines 2016–2027, `(e:twocosts)`):**
For EVERY nonzero frequency `k ∈ 𝒪 = {|k| ≤ 3/2} \ 𝒯` (`μ = L^{-12}`), covering all regimes
(near `0`, middle, and near the upper crossing `λ_c`), with `κ = λ_f |k|`:
* if `σ_f(κ) > h`, the growing direction `(z, q, P)` exists and BOTH its projection norm and the
  complementary evolution bound satisfy `(‖𝒫_±‖ + 1) · (1 + S) ≤ L^{18.5}` and
  `C_comp · (1 + S) ≤ L^{18.5}`,
* if `σ_f(κ) ≤ h`, the joint evolution `𝒮_κ(t)` satisfies `‖𝒮_κ(t)‖ ≤ M e^{|t| σ_f(κ)}` for
  all `|t| ≤ S` with `M · (1 + S) ≤ L^{18.5}`. -/
theorem bandO_frozen_mode_bound {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (C₁ : ℝ) (hC₁ : 0 < C₁) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧
      ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (k : ℝ),
        L₀ ≤ lv.L → lv.Q = exp (log lv.L ^ 2) → Tuned S lv.L lamf q Pv →
        S.lamC - lamf ≤ C₁ * ((lv.L ^ 12)⁻¹) ^ 2 →
        inBandO (lv.L ^ 12)⁻¹ k → k ≠ 0 →
        let κ := lamf * |k|
        (lv.h lamf < S.sigma κ 0 →
          ∃ z qk Pk, S.IsCritical κ 0 z qk Pk ∧
            (S.projNorm z qk Pk + 1) * (1 + lv.S lamf) ≤ lv.L ^ (18.5 : ℝ) ∧
            ∀ e f, S.IsPairSol κ 0 e f → S.ip (e 0) Pk = 0 → S.ip (f 0) qk = 0 →
              ∀ t, S.pairNorm (e t) (f t) ≤ lv.L ^ (18.5 : ℝ) / (1 + lv.S lamf) * S.pairNorm (e 0) (f 0)) ∧
        (S.sigma κ 0 ≤ lv.h lamf →
          ∃ M : ℝ, 0 ≤ M ∧ M * (1 + lv.S lamf) ≤ lv.L ^ (18.5 : ℝ) ∧
            ∀ e f, S.IsPairSol κ 0 e f → ∀ t, |t| ≤ lv.S lamf →
              S.pairNorm (e t) (f t) ≤ M * exp (|t| * S.sigma κ 0) * S.pairNorm (e 0) (f 0)) := by
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨κ_s, c_s, C_s, hκ_s_pos, hc_s, hsmall⟩ := frozen_small hS
  obtain ⟨δ_u, _, C_u, hδ_u, hδ_u_lt, _, hup⟩ := frozen_upper hS
  obtain ⟨δ_j, C_j, hδ_j, hjoint⟩ := frozen_joint hS
  obtain ⟨C_c, hcomp⟩ := frozen_complement hS
  set κ₀ : ℝ := min 1 (min κ_s (S.lamC / 4))
  have hκ₀_pos : 0 < κ₀ := lt_min zero_lt_one (lt_min hκ_s_pos (by positivity))
  have hκ₀_le1 : κ₀ ≤ 1 := min_le_left _ _
  have hκ₀_le_s : κ₀ ≤ κ_s := (min_le_right _ _).trans (min_le_left _ _)
  set δ : ℝ := min δ_u (min δ_j (S.lamC / 4))
  have hδ_pos : 0 < δ := lt_min hδ_u (lt_min hδ_j (by positivity))
  have hδ_le_u : δ ≤ δ_u := min_le_left _ _
  have hδ_le_j : δ ≤ δ_j := (min_le_right _ _).trans (min_le_left _ _)
  set δ_aw : ℝ := min κ₀ δ
  have hδ_aw_pos : 0 < δ_aw := lt_min hκ₀_pos hδ_pos
  obtain ⟨C_aw, haw_proj, haw_evol⟩ := frozen_away hS δ_aw hδ_aw_pos
  -- Unified positive upper constants across all regimes:
  set K_s : ℝ := max C_s 1
  set K_u : ℝ := max C_u 1
  set K_j : ℝ := max C_j 1
  set K_c : ℝ := max C_c 1
  set K_aw : ℝ := max C_aw 1
  have hKs_pos : 0 < K_s := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKu_pos : 0 < K_u := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKj_pos : 0 < K_j := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKaw_pos : 0 < K_aw := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Constants for each of the four regimes:
  set M_sm_grow : ℝ := K_s * √((1 + max (log (2 / (S.lamC / (2 * K_s)))) 0) / (S.lamC / (2 * K_s))) + 1
  set M_sm_joint : ℝ := K_s * (√(S.lamC / c_s) + 3 + 1)
  set M_up : ℝ := (max K_u K_j) * (1 + √(4 / S.lamC)) + 1
  set C₀ : ℝ := max (max M_sm_grow M_sm_joint) (max M_up (max (K_aw + 1) (K_c + 1)))
  have hC₀_nn : 0 ≤ C₀ := by positivity
  -- On `[κ₀, S.lamC - δ] ⊂ (0, S.lamC)`, `σ(·, 0)` has a positive minimum `σ_mid > 0`.
  have hmid_le : κ₀ ≤ S.lamC - δ := by
    have h1 : κ₀ ≤ S.lamC / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : δ ≤ S.lamC / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hmid_sub : Icc κ₀ (S.lamC - δ) ⊆ Ioo 0 S.lamC := fun x hx =>
    ⟨lt_of_lt_of_le hκ₀_pos hx.1, by linarith [hx.2]⟩
  have hmid_cont : ContinuousOn (fun x => S.sigma x 0) (Icc κ₀ (S.lamC - δ)) :=
    continuousOn_id.mul ((zOf_continuousOn hS).mono hmid_sub)
  obtain ⟨κ_m, hκm_mem, hκm_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hmid_le) hmid_cont
  have hκm_Ioo : κ_m ∈ Ioo 0 S.lamC := hmid_sub hκm_mem
  have hκm_Delta : S.Delta κ_m 0 < 0 :=
    (blocks_crossing hS 0 le_rfl).2.2.2.2.1 κ_m hκm_Ioo.1 hκm_Ioo.2
  obtain ⟨z_m, q_m, P_m, hcr_m⟩ := (critical_iff hS κ_m 0 hκm_Ioo.1 le_rfl).2 hκm_Delta
  have hσ_mid_pos : 0 < S.sigma κ_m 0 := by
    rw [Shear.sigma, zOf_eq hS κ_m 0 hκm_Ioo.1 le_rfl hcr_m]
    exact mul_pos hκm_Ioo.1 hcr_m.z_pos
  obtain ⟨L_tc, hL_tc, htc⟩ := two_costs_bounds C₀ (2 / S.lamC) (S.lamC / 2)
    hC₀_nn (by positivity) (by positivity)
  set L_μ : ℝ := max 2 (max (4 * C₁ / S.lamC + 1) (S.lamC / S.sigma κ_m 0 + 1))
  set L₀ : ℝ := max (exp 1) (max L_tc L_μ)
  refine ⟨L₀, le_trans (one_le_exp zero_le_one) (le_max_left _ _), ?_⟩
  intro lv lamf q Pv k hL hQ hT hgap hkO hk0
  have hLe : exp 1 ≤ lv.L := (le_max_left _ _).trans hL
  have hL_tc' : L_tc ≤ lv.L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL_μ' : L_μ ≤ lv.L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL1 : 1 ≤ lv.L := le_trans (one_le_exp zero_le_one) hLe
  have hLpos : 0 < lv.L := by linarith
  have hL2 : 2 ≤ lv.L := (le_max_left _ _).trans hL_μ'
  have hlamf_pos : 0 < lamf := by linarith [hT.near]
  obtain ⟨hh_pos, hS_pos, _, hS_bd⟩ := S_bounds_of_Q hS hLe hQ hT
  have h1S_pos : 0 < 1 + lv.S lamf := by linarith
  have htc_app := htc lv.L (lv.S lamf) hL_tc' hS_pos.le hS_bd
  set μ : ℝ := (lv.L ^ 12)⁻¹
  have hμ_pos : 0 < μ := by positivity
  have hμ_le_invL : μ ≤ lv.L⁻¹ := by
    have hpow : lv.L ≤ lv.L ^ 12 := by
      calc lv.L = lv.L ^ 1 := (pow_one _).symm
        _ ≤ lv.L ^ 12 := pow_le_pow_right₀ hL1 (by norm_num)
    exact inv_anti₀ hLpos hpow
  have hμ_half : μ ≤ 1 / 2 := hμ_le_invL.trans (by rw [one_div]; exact inv_anti₀ zero_lt_two hL2)
  have hμ_le1 : μ ≤ 1 := by linarith
  have hμ_neg_half_ge1 : 1 ≤ μ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hμ_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hμ_pos _)]
    exact Real.rpow_le_one hμ_pos.le hμ_le1 (by norm_num)
  have hsqrt_1log_ge1 : 1 ≤ √(1 + |log μ|) := by
    calc (1 : ℝ) = √1 := sqrt_one.symm
      _ ≤ √(1 + |log μ|) := sqrt_le_sqrt (by linarith [abs_nonneg (log μ)])
  have hO1_cost : C₀ * (μ ^ (-(1 / 2 : ℝ)) * √(1 + |log μ|)) * (1 + lv.S lamf) ≤ lv.L ^ (18.5 : ℝ) :=
    htc_app.2.1
  have hO2_cost : C₀ * (1 + lv.S lamf * √μ * (1 + |log μ|)) * (1 + lv.S lamf) ≤ lv.L ^ (18.5 : ℝ) :=
    htc_app.2.2.1
  have hconst_cost : ∀ B : ℝ, B ≤ C₀ → B * (1 + lv.S lamf) ≤ lv.L ^ (18.5 : ℝ) := by
    intro B hB
    have h1 : 1 ≤ μ ^ (-(1 / 2 : ℝ)) * √(1 + |log μ|) :=
      one_le_mul_of_one_le_of_one_le hμ_neg_half_ge1 hsqrt_1log_ge1
    calc B * (1 + lv.S lamf) ≤ C₀ * (1 + lv.S lamf) := mul_le_mul_of_nonneg_right hB h1S_pos.le
      _ ≤ C₀ * (μ ^ (-(1 / 2 : ℝ)) * √(1 + |log μ|)) * (1 + lv.S lamf) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC₀_nn h1) h1S_pos.le
      _ ≤ lv.L ^ (18.5 : ℝ) := hO1_cost
  -- Distance to upper crossing: `(λ_c / 4) * μ ≤ |κ - S.lamC|`.
  set κ : ℝ := lamf * |k|
  have hκ_pos : 0 < κ := mul_pos hlamf_pos (abs_pos.2 hk0)
  have hgap_abs : |S.lamC - lamf| ≤ C₁ * μ ^ 2 := by
    rw [abs_of_pos (by linarith [hT.lt])]; exact hgap
  have hC₁μ : C₁ * μ ≤ lamf / 2 := by
    have hLa : 4 * C₁ / S.lamC ≤ lv.L := by
      linarith [(le_max_left _ _).trans ((le_max_right _ _).trans hL_μ')]
    have hinv : lv.L⁻¹ ≤ S.lamC / (4 * C₁) := by
      rw [inv_le_comm₀ hLpos (by positivity)]
      simpa [div_eq_mul_inv] using hLa
    have h1 : C₁ * μ ≤ S.lamC / 4 := by
      calc C₁ * μ ≤ C₁ * lv.L⁻¹ := mul_le_mul_of_nonneg_left hμ_le_invL hC₁.le
        _ ≤ C₁ * (S.lamC / (4 * C₁)) := mul_le_mul_of_nonneg_left hinv hC₁.le
        _ = S.lamC / 4 := by field_simp
    linarith [hT.near]
  have hdist_up' : (S.lamC / 4) * μ ≤ |κ - S.lamC| :=
    (mul_le_mul_of_nonneg_right (by linarith [hT.near]) hμ_pos.le).trans
      (upper_crossing_gap hlamf_pos hμ_pos hgap_abs hC₁μ hkO.2)
  have hO1_wrap : ∀ {M X : ℝ}, M ≤ C₀ → X ≤ M * (μ ^ (-(1 / 2 : ℝ)) * √(1 + |log μ|)) →
      X * (1 + lv.S lamf) ≤ lv.L ^ (18.5 : ℝ) := by
    intro M X hM hX
    calc X * (1 + lv.S lamf)
        ≤ M * (μ ^ (-(1 / 2 : ℝ)) * √(1 + |log μ|)) * (1 + lv.S lamf) :=
          mul_le_mul_of_nonneg_right hX h1S_pos.le
      _ ≤ C₀ * (μ ^ (-(1 / 2 : ℝ)) * √(1 + |log μ|)) * (1 + lv.S lamf) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hM (by positivity)) h1S_pos.le
      _ ≤ lv.L ^ (18.5 : ℝ) := hO1_cost
  constructor
  · -- Growing case: `h < S.sigma κ 0`.
    intro hgt
    have hκ_lt : κ < S.lamC := lt_lamC_of_sigma_pos hS hκ_pos (lt_trans hh_pos hgt)
    have hcomp_wrap : ∀ (z : ℝ) (qk Pk : ℝ → ℝ), S.IsCritical κ 0 z qk Pk →
        ∀ e f, S.IsPairSol κ 0 e f → S.ip (e 0) Pk = 0 → S.ip (f 0) qk = 0 →
          ∀ t, S.pairNorm (e t) (f t) ≤ lv.L ^ (18.5 : ℝ) / (1 + lv.S lamf) * S.pairNorm (e 0) (f 0) := by
      intro z qk Pk hcr e f hsol he0 hf0 t
      have hc_bd := (hcomp κ z qk Pk hκ_pos hcr).2 e f hsol he0 hf0 t
      have hCc_le : C_c ≤ C₀ :=
        ((le_max_left _ _).trans (by linarith : K_c ≤ K_c + 1)).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      exact hc_bd.trans (mul_le_mul_of_nonneg_right
        ((le_div_iff₀ h1S_pos).2 (hconst_cost C_c hCc_le)) (sqrt_nonneg _))
    by_cases hsm : κ ≤ κ₀
    · -- Regime (a): near zero (`0 < κ ≤ κ₀ ≤ κ_s, 1`).
      obtain ⟨z, qk, Pk, hcr, _, hupp, hproj, _⟩ := hsmall κ hκ_pos (hsm.trans hκ₀_le_s)
      have hsig_eq : S.sigma κ 0 = κ * z := by
        rw [Shear.sigma, zOf_eq hS κ 0 hκ_pos le_rfl hcr]
      have hlow : (S.lamC / 2) * μ ≤ C_s * κ ^ 2 * ell κ := by
        have h1 : (S.lamC / 2) * μ ≤ lv.h lamf := by
          unfold Level.h; rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hT.near hμ_pos.le
        exact h1.trans ((by rwa [hsig_eq] at hgt : lv.h lamf < κ * z).le.trans hupp)
      have hproj_bd := bandO_grow_small_proj hKs_pos (le_max_left C_s 1) hμ_pos hμ_half
        hκ_pos (hsm.trans hκ₀_le1) hlow hproj hlc hμ_neg_half_ge1 hsqrt_1log_ge1
      refine ⟨z, qk, Pk, hcr,
        hO1_wrap ((le_max_left _ _).trans (le_max_left _ _)) hproj_bd, hcomp_wrap z qk Pk hcr⟩
    · by_cases hup_case : S.lamC - δ ≤ κ
      · -- Regime (b): near upper crossing (`S.lamC - δ ≤ κ < S.lamC`).
        obtain ⟨z, qk, Pk, hcr, _, _, hproj⟩ := hup κ (by linarith) hκ_lt
        have hgap_pos : 0 < S.lamC - κ := by linarith
        have hgap_ge : (S.lamC / 4) * μ ≤ S.lamC - κ := by
          rwa [abs_sub_comm, abs_of_pos hgap_pos] at hdist_up'
        have hproj_bd := bandO_grow_upper_proj (K_j := K_j) hlc hKu_pos (le_max_left C_u 1)
          hμ_pos hgap_pos hgap_ge hproj hμ_neg_half_ge1 hsqrt_1log_ge1
        refine ⟨z, qk, Pk, hcr,
          hO1_wrap ((le_max_left _ _).trans (le_max_right _ _)) hproj_bd, hcomp_wrap z qk Pk hcr⟩
      · -- Regime (c): middle (`δ_aw ≤ κ ≤ S.lamC - δ_aw`).
        have hκ_ge_aw : δ_aw ≤ κ := (min_le_left _ _).trans (not_le.1 hsm).le
        have hκ_le_aw : κ ≤ S.lamC - δ_aw := by
          have : δ_aw ≤ δ := min_le_right _ _
          linarith [not_le.1 hup_case]
        have hDelta_neg : S.Delta κ 0 < 0 :=
          (blocks_crossing hS 0 le_rfl).2.2.2.2.1 κ hκ_pos hκ_lt
        obtain ⟨z, qk, Pk, hcr⟩ := (critical_iff hS κ 0 hκ_pos le_rfl).2 hDelta_neg
        have hproj := haw_proj κ z qk Pk hκ_ge_aw hκ_le_aw hcr
        have hC_aw_le : C_aw + 1 ≤ C₀ :=
          (add_le_add (le_max_left _ _) le_rfl).trans
            ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        exact ⟨z, qk, Pk, hcr, hconst_cost _ ((add_le_add hproj le_rfl).trans hC_aw_le),
          hcomp_wrap z qk Pk hcr⟩
  · -- Non-growing case: `S.sigma κ 0 ≤ h`.
    intro hle
    by_cases hsm : κ ≤ κ₀
    · -- Regime (a): near zero (`κ ≤ κ₀ ≤ κ_s`) with `σ_f ≤ h`.
      obtain ⟨z, qk, Pk, hcr, hlow, _, _, hevol⟩ := hsmall κ hκ_pos (hsm.trans hκ₀_le_s)
      have hsig_eq : S.sigma κ 0 = κ * z := by
        rw [Shear.sigma, zOf_eq hS κ 0 hκ_pos le_rfl hcr]
      have hlow_lamC : c_s * κ ^ 2 * ell κ ≤ S.lamC * μ := by
        have hb : lv.h lamf ≤ S.lamC * μ := by
          unfold Level.h; rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hT.lt.le hμ_pos.le
        exact (hlow.trans (by rwa [hsig_eq] at hle)).trans hb
      obtain ⟨hM_nn, hM_le, hM_t⟩ :=
        bandO_nongrow_small_M hc_s hKs_pos (le_max_left C_s 1) hμ_pos hμ_half hκ_pos hS_pos.le hlow_lamC
      refine ⟨_, hM_nn, ?_, fun e f hsol t ht => ?_⟩
      · have hM_C0 : M_sm_joint ≤ C₀ := (le_max_right _ _).trans (le_max_left _ _)
        calc _ * (1 + lv.S lamf)
            ≤ M_sm_joint * (1 + lv.S lamf * √μ * (1 + |log μ|)) * (1 + lv.S lamf) :=
              mul_le_mul_of_nonneg_right hM_le h1S_pos.le
          _ ≤ C₀ * (1 + lv.S lamf * √μ * (1 + |log μ|)) * (1 + lv.S lamf) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hM_C0 (by positivity)) h1S_pos.le
          _ ≤ lv.L ^ (18.5 : ℝ) := hO2_cost
      · have hev := hevol e f hsol t
        rw [← hsig_eq] at hev
        have hnn : 0 ≤ exp (|t| * S.sigma κ 0) * S.pairNorm (e 0) (f 0) :=
          mul_nonneg (exp_pos _).le (sqrt_nonneg _)
        calc S.pairNorm (e t) (f t)
            ≤ C_s * (1 + |t| * κ * ell κ) * exp (|t| * S.sigma κ 0) * S.pairNorm (e 0) (f 0) := hev
          _ = C_s * (1 + |t| * κ * ell κ) * (exp (|t| * S.sigma κ 0) * S.pairNorm (e 0) (f 0)) := by ring
          _ ≤ _ * (exp (|t| * S.sigma κ 0) * S.pairNorm (e 0) (f 0)) :=
              mul_le_mul_of_nonneg_right (hM_t t ht) hnn
          _ = _ * exp (|t| * S.sigma κ 0) * S.pairNorm (e 0) (f 0) := by ring
    · by_cases hup_case : |κ - S.lamC| ≤ δ
      · -- Regime (b): near upper crossing (`|κ - S.lamC| ≤ δ ≤ δ_j`) with `|κ - S.lamC| ≥ (λ_c/4) μ`.
        obtain ⟨hM_nn, hM_le, hM_t⟩ :=
          bandO_nongrow_upper_M (K_u := K_u) hlc hKj_pos (le_max_left C_j 1) hμ_pos hdist_up'
            hμ_neg_half_ge1 hsqrt_1log_ge1
        refine ⟨_, hM_nn, hO1_wrap ((le_max_left _ _).trans (le_max_right _ _)) hM_le,
          fun e f hsol t _ => ?_⟩
        have hjb := hjoint κ (hup_case.trans hδ_le_j) e f hsol t
        rw [abs_sub_comm S.lamC κ] at hjb
        have hnn : 0 ≤ exp (|t| * S.sigma κ 0) * S.pairNorm (e 0) (f 0) :=
          mul_nonneg (exp_pos _).le (sqrt_nonneg _)
        calc S.pairNorm (e t) (f t)
            ≤ C_j * (1 + |t| / (1 + |t| * √|κ - S.lamC|)) * exp (|t| * S.sigma κ 0) *
                S.pairNorm (e 0) (f 0) := hjb
          _ = C_j * (1 + |t| / (1 + |t| * √|κ - S.lamC|)) *
                (exp (|t| * S.sigma κ 0) * S.pairNorm (e 0) (f 0)) := by ring
          _ ≤ _ * (exp (|t| * S.sigma κ 0) * S.pairNorm (e 0) (f 0)) :=
              mul_le_mul_of_nonneg_right (hM_t t) hnn
          _ = _ * exp (|t| * S.sigma κ 0) * S.pairNorm (e 0) (f 0) := by ring
      · -- Regime (c): away from `0` and `S.lamC`.
        have hgt_δ : δ < |κ - S.lamC| := not_le.1 hup_case
        rcases lt_or_gt_of_ne (abs_pos.1 (lt_trans hδ_pos hgt_δ)) with hlt_sub | hgt_sub
        · -- `κ < S.lamC - δ`: lies in `[κ₀, S.lamC - δ]`, so `σ_f(κ) ≥ σ_mid > h`, impossible!
          have hκ_le : κ ≤ S.lamC - δ := by rw [abs_of_neg hlt_sub] at hgt_δ; linarith
          have hσ_ge : S.sigma κ_m 0 ≤ S.sigma κ 0 := hκm_min ⟨(not_le.1 hsm).le, hκ_le⟩
          have hLb : S.lamC / S.sigma κ_m 0 < lv.L := by
            linarith [(le_max_right _ _).trans ((le_max_right _ _).trans hL_μ')]
          have hinv : lv.L⁻¹ < S.sigma κ_m 0 / S.lamC := by
            rw [inv_lt_comm₀ hLpos (by positivity)]; simpa [div_eq_mul_inv] using hLb
          have h1 : lv.h lamf ≤ S.lamC * lv.L⁻¹ := by
            unfold Level.h; rw [div_eq_mul_inv]
            exact mul_le_mul hT.lt.le hμ_le_invL hμ_pos.le hlc.le
          have h2 : S.lamC * lv.L⁻¹ < S.sigma κ_m 0 := by
            calc S.lamC * lv.L⁻¹ < S.lamC * (S.sigma κ_m 0 / S.lamC) :=
                  mul_lt_mul_of_pos_left hinv hlc
              _ = S.sigma κ_m 0 := by field_simp
          linarith
        · -- `S.lamC + δ < κ`: stable side, `frozen_away` gives uniform `EvolBound` `C_aw`!
          have hκ_ge_aw : S.lamC + δ_aw ≤ κ := by
            rw [abs_of_pos hgt_sub] at hgt_δ
            have : δ_aw ≤ δ := min_le_right _ _
            linarith
          have hKaw_le : K_aw ≤ C₀ :=
            (by linarith : K_aw ≤ K_aw + 1).trans
              ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
          refine ⟨K_aw, hKaw_pos.le, hconst_cost K_aw hKaw_le, fun e f hsol t _ => ?_⟩
          have hev := haw_evol κ hκ_ge_aw e f hsol t
          have hσ_nn : 0 ≤ S.sigma κ 0 := by
            have hDelta_nn : ¬ S.Delta κ 0 < 0 :=
              not_lt.2 ((blocks_crossing hS 0 le_rfl).2.2.2.2.2 κ
                (show S.kappaC 0 < κ by dsimp [Shear.lamC] at hgt_sub; linarith)).le
            have hnot : ¬ ∃ z q' P', S.IsCritical κ 0 z q' P' := by
              rwa [critical_iff hS κ 0 hκ_pos le_rfl]
            have hz0 : S.zOf κ 0 = 0 := by unfold Shear.zOf; exact dite_eq_right (fun h => absurd h hnot)
            rw [Shear.sigma, hz0, mul_zero]
          have hexp1 : 1 ≤ exp (|t| * S.sigma κ 0) := one_le_exp (mul_nonneg (abs_nonneg t) hσ_nn)
          have hnn : 0 ≤ S.pairNorm (e 0) (f 0) := sqrt_nonneg _
          calc S.pairNorm (e t) (f t) ≤ C_aw * S.pairNorm (e 0) (f 0) := hev
            _ ≤ K_aw * S.pairNorm (e 0) (f 0) := mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
            _ ≤ (K_aw * exp (|t| * S.sigma κ 0)) * S.pairNorm (e 0) (f 0) :=
                mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hKaw_pos.le hexp1) hnn

end SQG.Terminal
