/-
`sqg.tex`, Section 9 (`s:passage`, lines 1620–1895):
Parameter regimes, sharp critical-eigenvalue asymptotics, `𝒯` monotonicity/decay,
terminal supercritical stability `(e:lastI)`, and global/subinterval pair ODE helpers.

Provides the clean interface `SmoothCoeffsData` (independent of `Passage.lean` to keep
imports strictly acyclic) and all regime estimates consumed by `PairSolver.lean`.
-/
import Sqg.Strip.Passage.TerminalPassage

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal RealInnerProductSpace

noncomputable section

namespace SQG.PassageAux

/-! ### Part 1: Asymptotic helpers & `SmoothCoeffsData` -/

/-- `log x ≤ x ^ α / α` for `0 < x`, `0 < α`. -/
lemma log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) : log x ≤ x ^ α / α := by
  have h1 : log (x ^ α) ≤ x ^ α := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)]
  rw [Real.log_rpow hx] at h1
  rwa [le_div_iff₀ hα, mul_comm]

/-- For `L ≥ exp (|p| + |log ε| + 1)` and `ε > 0`, `L ^ p ≤ ε * exp (log L ^ 2)`. -/
lemma rpow_le_mul_Q {L p ε : ℝ} (hε : 0 < ε) (hL : exp (|p| + |log ε| + 1) ≤ L) :
    L ^ p ≤ ε * exp (log L ^ 2) := by
  have h1 : 1 ≤ L := (one_le_exp (by positivity)).trans hL
  have hLpos : 0 < L := by linarith
  have ht : |p| + |log ε| + 1 ≤ log L := by
    calc |p| + |log ε| + 1 = log (exp (|p| + |log ε| + 1)) := (log_exp _).symm
      _ ≤ log L := log_le_log (exp_pos _) hL
  set t := log L
  have ht0 : 0 ≤ t := by linarith [abs_nonneg p, abs_nonneg (log ε)]
  have hkey : t * p ≤ log ε + t ^ 2 := by
    have hp := le_abs_self p
    have hεle := neg_abs_le (log ε)
    have h1' : 0 ≤ t * (t - (|p| + |log ε| + 1)) := mul_nonneg ht0 (by linarith)
    have h2' : 0 ≤ t * (|p| - p) := mul_nonneg ht0 (by linarith)
    have h3' : 0 ≤ (t - 1) * |log ε| := mul_nonneg (by linarith [abs_nonneg p, abs_nonneg (log ε)]) (abs_nonneg _)
    nlinarith
  calc L ^ p = exp (t * p) := rpow_def_of_pos hLpos p
    _ ≤ exp (log ε + t ^ 2) := exp_le_exp.mpr hkey
    _ = ε * exp (t ^ 2) := by rw [exp_add, exp_log hε]

/-- For `L ≥ exp (|p| / δ + |log ε| / δ + 1)` with `δ > 0, ε > 0`, `L ^ p ≤ ε * (exp (log L ^ 2)) ^ δ`. -/
lemma rpow_le_mul_Q_rpow {L p ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hL : exp (|p / δ| + |log (ε ^ δ⁻¹)| + 1) ≤ L) :
    L ^ p ≤ ε * (exp (log L ^ 2)) ^ δ := by
  have h1 : 1 ≤ L := (one_le_exp (by positivity)).trans hL
  have hLpos : 0 < L := by linarith
  have hbase := rpow_le_mul_Q (L := L) (p := p / δ) (ε := ε ^ δ⁻¹) (rpow_pos_of_pos hε _) hL
  have hpow := rpow_le_rpow (rpow_nonneg hLpos.le _) hbase hδ.le
  rw [← rpow_mul hLpos.le, div_mul_cancel₀ _ hδ.ne',
    mul_rpow (rpow_nonneg hε.le _) (exp_pos _).le, ← rpow_mul hε.le, inv_mul_cancel₀ hδ.ne', rpow_one] at hpow
  exact hpow

/-- For `0 < κ ≤ 1`, `κ * ellRaw κ ≤ 3 * √κ`, and for all `0 < κ`, `κ * ellRaw κ ≤ κ + 2`. -/
lemma mul_ellRaw_bounds {κ : ℝ} (hκ : 0 < κ) :
    κ * ellRaw κ ≤ κ + 2 ∧ (κ ≤ 1 → κ * ellRaw κ ≤ 3 * √κ) := by
  have h1 : max (log (1 / κ)) 0 ≤ 2 / √κ := by
    refine max_le ?_ (by positivity)
    have hlog := log_le_rpow_div (x := 1 / κ) (α := 1 / 2) (one_div_pos.2 hκ) (by norm_num)
    have hrpow : (1 / κ) ^ (1 / 2 : ℝ) = 1 / √κ := by
      rw [one_div, inv_rpow hκ.le, ← one_div, sqrt_eq_rpow]
    rw [hrpow] at hlog
    calc log (1 / κ) ≤ (1 / √κ) / (1 / 2) := hlog
      _ = 2 / √κ := by ring
  have hlog2 : max (log (1 / κ)) 0 ≤ 1 / κ :=
    max_le ((Real.log_le_sub_one_of_pos (one_div_pos.2 hκ)).trans (by linarith)) (by positivity)
  constructor
  · unfold ellRaw
    calc κ * (1 + max (log (1 / κ)) 0) ≤ κ * (1 + 1 / κ) := mul_le_mul_of_nonneg_left (by linarith) hκ.le
      _ = κ + 1 := by field_simp [hκ.ne']
      _ ≤ κ + 2 := by linarith
  · intro hκ1
    unfold ellRaw
    have hκ_le_sq : κ ≤ √κ := by
      calc κ = √(κ ^ 2) := (sqrt_sq hκ.le).symm
        _ ≤ √κ := sqrt_le_sqrt (by nlinarith)
    have hmul : κ * (2 / √κ) = 2 * √κ := by
      have hsq : √κ ≠ 0 := (sqrt_pos.2 hκ).ne'
      have hks : κ = √κ * √κ := (mul_self_sqrt hκ.le).symm
      calc κ * (2 / √κ) = (√κ * √κ) * (2 / √κ) := by rw [← hks]
        _ = 2 * √κ := by field_simp [hsq]
    calc κ * (1 + max (log (1 / κ)) 0) ≤ κ * (1 + 2 / √κ) := mul_le_mul_of_nonneg_left (by linarith) hκ.le
      _ = κ + κ * (2 / √κ) := by ring
      _ = κ + 2 * √κ := by rw [hmul]
      _ ≤ 3 * √κ := by linarith

/-- Monotonicity of `κ ↦ κ * ellRaw κ` and `κ ↦ κ ^ 2 * ell κ` on `(0, ∞)`. -/
lemma mul_ellRaw_mono {κ₁ κ₂ : ℝ} (h₁ : 0 < κ₁) (hle : κ₁ ≤ κ₂) :
    κ₁ * ellRaw κ₁ ≤ κ₂ * ellRaw κ₂ := by
  have h₂ : 0 < κ₂ := lt_of_lt_of_le h₁ hle
  -- `f(κ) = κ * (1 - log κ)` is strictly increasing on `(0, 1]` since `f'(κ) = -log κ ≥ 0`,
  -- and `g(κ) = κ` is increasing on `[1, ∞)`, agreeing at `κ = 1`!
  have hmono01 : ∀ {a b : ℝ}, 0 < a → a ≤ b → b ≤ 1 → a * (1 + log (1 / a)) ≤ b * (1 + log (1 / b)) := by
    intro a b ha hab hb1
    have hb : 0 < b := lt_of_lt_of_le ha hab
    have hmon : MonotoneOn (fun x : ℝ => x * (1 - log x)) (Icc a b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
      · refine continuousOn_id.mul (continuousOn_const.sub (continuousOn_log.mono ?_))
        intro x hx; exact (lt_of_lt_of_le ha hx.1).ne'
      · intro x hx; rw [interior_Icc] at hx
        have hxp : 0 < x := lt_of_lt_of_le ha hx.1.le
        exact ((hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_log hxp.ne'))).differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Icc] at hx
        have hxp : 0 < x := lt_of_lt_of_le ha hx.1.le
        have hx1 : x ≤ 1 := hx.2.le.trans hb1
        have hd : HasDerivAt (fun t : ℝ => t * (1 - log t)) (-log x) x := by
          have h := (hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_log hxp.ne'))
          refine h.congr_deriv ?_; dsimp only [Pi.sub_apply, id_eq]; field_simp [hxp.ne']; ring
        rw [hd.deriv]
        exact neg_nonneg.2 (log_nonpos hxp.le hx1)
    have h := hmon (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    have ha_eq : log (1 / a) = -log a := by rw [one_div, log_inv]
    have hb_eq : log (1 / b) = -log b := by rw [one_div, log_inv]
    rw [ha_eq, hb_eq]; linarith
  have hell_le1 : ∀ {x : ℝ}, 0 < x → x ≤ 1 → ellRaw x = 1 + log (1 / x) := fun hx hx1 => by
    unfold ellRaw; rw [max_eq_left (log_nonneg (one_le_one_div hx hx1))]
  have hell_ge1 : ∀ {x : ℝ}, 1 ≤ x → ellRaw x = 1 := fun hx1 => by
    unfold ellRaw
    rw [max_eq_right (log_nonpos (one_div_pos.2 (by linarith)).le (div_le_one_of_le₀ hx1 (by linarith))), add_zero]
  rcases le_or_gt κ₂ 1 with h2_le | h2_gt
  · rw [hell_le1 h₁ (hle.trans h2_le), hell_le1 h₂ h2_le]
    exact hmono01 h₁ hle h2_le
  · rcases le_or_gt κ₁ 1 with h1_le | h1_gt
    · rw [hell_le1 h₁ h1_le, hell_ge1 h2_gt.le, mul_one]
      have hstep := hmono01 h₁ h1_le le_rfl
      simp only [div_one, log_one, add_zero, one_mul] at hstep
      linarith
    · rw [hell_ge1 h1_gt.le, hell_ge1 h2_gt.le, mul_one, mul_one]; exact hle

lemma sq_mul_ell_mono {κ₁ κ₂ : ℝ} (h₁ : 0 < κ₁) (hle : κ₁ ≤ κ₂) :
    κ₁ ^ 2 * ell κ₁ ≤ κ₂ ^ 2 * ell κ₂ := by
  have heq : ∀ x : ℝ, ell x = ellRaw x := fun x => by unfold ell ellRaw; ring
  rw [heq κ₁, heq κ₂, sq, sq, mul_assoc, mul_assoc]
  exact mul_le_mul hle (mul_ellRaw_mono h₁ hle) (mul_nonneg h₁.le (ellRaw_pos _).le) (lt_of_lt_of_le h₁ hle).le

/-- Clean raw-parameter package for a smoothed coefficient history `(lam, eta, B, dB)` on `[s₀, s_e]`,
carrying `LevelOK`, `Tuned`, `Coeffs.OK`, `Coeffs.freeze` (on `[s_b, s_e]`), and `SmoothB`.
Instantiated in `Passage.lean` from `Coeffs.OK` + `ModeOperators.exists_smooth_B_approx`. -/
structure SmoothCoeffsData (S : Shear) (cr Cr α₀ C_fr : ℝ) where
  L : ℝ
  l : ℝ
  Q : ℝ
  lamf : ℝ
  h : ℝ
  s₀ : ℝ
  s_b : ℝ
  s_e : ℝ
  lam : ℝ → ℝ
  eta : ℝ → ℝ
  B : ℝ → ℝ
  dB : ℝ → ℝ
  hL_ge : 1 ≤ L
  hl_eq : l = L ^ (4 / 5 : ℝ)
  hQ_eq : Q = exp (log L ^ 2)
  hlamf_lo : S.lamC / 2 ≤ lamf
  hlamf_lt : lamf < S.lamC
  hz_tuned : S.zOf lamf 0 = (L ^ 12)⁻¹
  hh_eq : h = lamf / L ^ 12
  hs_e_eq : s_e = -(log Q ^ 2 / h)
  hs_b_eq : s_b = s_e - α₀ * L / h
  hs0_lt_sb : s₀ < s_b
  hs0_lower : cr * Q * l ^ 11 ≤ -s₀
  hs0_upper : -s₀ ≤ Cr * Q * l ^ 11
  hcr_pos : 0 < cr
  hcr_le_Cr : cr ≤ Cr
  hα₀_pos : 0 < α₀
  hCfr_nn : 0 ≤ C_fr
  hlam_s0 : lam s₀ = Q ^ 3000
  hlam_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s
  hlam_ge : ∀ s ∈ Icc s₀ s_e, lamf ≤ lam s
  hlam_deriv : ∀ s ∈ Icc s₀ s_e, HasDerivWithinAt lam (-(eta s * lam s)) (Icc s₀ s_e) s
  heta_cont : ContinuousOn eta (Icc s₀ s_e)
  heta_bd : ∀ s ∈ Icc s₀ s_e, cr * √(lam s) / (Q * l ^ 11) ≤ eta s ∧ eta s ≤ Cr * √(lam s) / (Q * l ^ 11)
  hB_pos : ∀ s ∈ Icc s₀ s_e, 0 < B s
  hB_bd : ∀ s ∈ Icc s₀ s_e, cr * √(lam s) / Q ≤ B s ∧ B s ≤ Cr * √(lam s) / Q
  hB_deriv : ∀ s ∈ Icc s₀ s_e, HasDerivWithinAt B (dB s) (Icc s₀ s_e) s
  hdB_cont : ContinuousOn dB (Icc s₀ s_e)
  hdB_bd : ∀ s ∈ Icc s₀ s_e, cr * eta s * B s ≤ -dB s ∧ -dB s ≤ Cr * eta s * B s
  hfreeze : ∀ s ∈ Icc s_b s_e, |lam s - lamf| + eta s * lam s + B s ≤ L ^ C_fr / Q
  hint_eta : (∫ s in s₀..s_e, eta s) ≤ C_fr * log Q
  hs0_Q2 : -s₀ ≤ Q ^ 2

namespace SmoothCoeffsData

variable {S : Shear} {c C cr Cr α₀ C_fr : ℝ} (D : SmoothCoeffsData S cr Cr α₀ C_fr)

/-- The early time weight `ω(s) = exp (-min (α₀ L) (h (s_e - s)))` of `(e:earlyweight)`. -/
def wt (s : ℝ) : ℝ := exp (-(min (α₀ * D.L) (D.h * (D.s_e - s))))

lemma L_pos : 0 < D.L := by linarith [D.hL_ge]
lemma Q_pos : 0 < D.Q := by rw [D.hQ_eq]; exact exp_pos _
lemma Q_ge_one : 1 ≤ D.Q := by rw [D.hQ_eq]; exact one_le_exp (sq_nonneg _)
lemma l_pos : 0 < D.l := by rw [D.hl_eq]; exact rpow_pos_of_pos D.L_pos _
lemma l_ge_one : 1 ≤ D.l := by rw [D.hl_eq]; exact one_le_rpow D.hL_ge (by norm_num)
lemma lamf_pos (hS : GoodShear S c C) : 0 < D.lamf := by
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1; linarith [D.hlamf_lo]
lemma h_pos (hS : GoodShear S c C) : 0 < D.h := by
  rw [D.hh_eq]; exact div_pos (D.lamf_pos hS) (pow_pos D.L_pos 12)
lemma sb_lt_se (hS : GoodShear S c C) : D.s_b < D.s_e := by
  have h1 : 0 < α₀ * D.L / D.h := div_pos (mul_pos D.hα₀_pos D.L_pos) (D.h_pos hS)
  linarith [D.hs_b_eq]
lemma s0_lt_se (hS : GoodShear S c C) : D.s₀ < D.s_e := D.hs0_lt_sb.trans (D.sb_lt_se hS)
lemma se_nonpos (hS : GoodShear S c C) : D.s_e ≤ 0 := by
  rw [D.hs_e_eq]; exact neg_nonpos.2 (div_nonneg (sq_nonneg _) (D.h_pos hS).le)
lemma se_sub_sb : D.s_e - D.s_b = α₀ * D.L / D.h := by linarith [D.hs_b_eq]
lemma se_sub_s0_le (hS : GoodShear S c C) : D.s_e - D.s₀ ≤ D.Q ^ 2 := by
  linarith [D.se_nonpos hS, D.hs0_Q2]

lemma wt_pos (s : ℝ) : 0 < D.wt s := exp_pos _
lemma wt_se : D.wt D.s_e = 1 := by
  unfold wt
  rw [sub_self, mul_zero, min_eq_right (mul_nonneg D.hα₀_pos.le D.L_pos.le), neg_zero, exp_zero]
lemma wt_sb (hS : GoodShear S c C) : D.wt D.s_b = exp (-(α₀ * D.L)) := by
  unfold wt
  rw [D.se_sub_sb, mul_div_cancel₀ _ (D.h_pos hS).ne', min_self]
lemma wt_const_on_Icc_sb (hS : GoodShear S c C) {s : ℝ} (hs : s ≤ D.s_b) :
    D.wt s = D.wt D.s_b := by
  rw [D.wt_sb hS]; unfold wt
  have hge : α₀ * D.L ≤ D.h * (D.s_e - s) := by
    have h1 : D.s_e - D.s_b ≤ D.s_e - s := by linarith
    calc α₀ * D.L = D.h * (D.s_e - D.s_b) := by rw [D.se_sub_sb, mul_div_cancel₀ _ (D.h_pos hS).ne']
      _ ≤ D.h * (D.s_e - s) := mul_le_mul_of_nonneg_left h1 (D.h_pos hS).le
  rw [min_eq_left hge]
lemma wt_exp_on_Icc_be (hS : GoodShear S c C) {s : ℝ} (hs : D.s_b ≤ s) :
    D.wt s = D.wt D.s_b * exp (D.h * (s - D.s_b)) := by
  rw [D.wt_sb hS]; unfold wt
  have hle : D.h * (D.s_e - s) ≤ α₀ * D.L := by
    have h1 : D.s_e - s ≤ D.s_e - D.s_b := by linarith
    calc D.h * (D.s_e - s) ≤ D.h * (D.s_e - D.s_b) := mul_le_mul_of_nonneg_left h1 (D.h_pos hS).le
      _ = α₀ * D.L := by rw [D.se_sub_sb, mul_div_cancel₀ _ (D.h_pos hS).ne']
  rw [min_eq_right hle, ← exp_add]
  congr 1
  have h2 : α₀ * D.L = D.h * (D.s_e - D.s_b) := by rw [D.se_sub_sb, mul_div_cancel₀ _ (D.h_pos hS).ne']
  linarith
lemma wt_mono (hS : GoodShear S c C) : Monotone D.wt := fun s₁ s₂ hle => by
  unfold wt; exact exp_le_exp.2 (neg_le_neg (min_le_min le_rfl (mul_le_mul_of_nonneg_left (by linarith) (D.h_pos hS).le)))
lemma wt_continuous : Continuous D.wt := by unfold wt; fun_prop

lemma eta_pos {s : ℝ} (hs : s ∈ Icc D.s₀ D.s_e) : 0 < D.eta s := by
  have h1 := (D.heta_bd s hs).1
  have h2 : 0 < cr * √(D.lam s) / (D.Q * D.l ^ 11) :=
    div_pos (mul_pos D.hcr_pos (sqrt_pos.2 (D.hlam_pos s hs))) (mul_pos D.Q_pos (pow_pos D.l_pos 11))
  linarith

lemma lam_antitone : AntitoneOn D.lam (Icc D.s₀ D.s_e) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc D.s₀ D.s_e)
    (fun s hs => (D.hlam_deriv s hs).continuousWithinAt)
    (fun s hs => ((D.hlam_deriv s (interior_subset hs)).differentiableWithinAt.mono interior_subset))
    (fun s hs => ?_)
  have hsc : s ∈ Icc D.s₀ D.s_e := interior_subset hs
  have hd : HasDerivAt D.lam (-(D.eta s * D.lam s)) s :=
    (D.hlam_deriv s hsc).hasDerivAt (Icc_mem_nhds (by rw [interior_Icc] at hs; exact hs.1) (by rw [interior_Icc] at hs; exact hs.2))
  rw [hd.deriv]; exact neg_nonpos.2 (mul_nonneg (D.eta_pos hsc).le (D.hlam_pos s hsc).le)

lemma B_antitone : AntitoneOn D.B (Icc D.s₀ D.s_e) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc D.s₀ D.s_e)
    (fun s hs => (D.hB_deriv s hs).continuousWithinAt)
    (fun s hs => ((D.hB_deriv s (interior_subset hs)).differentiableWithinAt.mono interior_subset))
    (fun s hs => ?_)
  have hsc : s ∈ Icc D.s₀ D.s_e := interior_subset hs
  have hd : HasDerivAt D.B (D.dB s) s :=
    (D.hB_deriv s hsc).hasDerivAt (Icc_mem_nhds (by rw [interior_Icc] at hs; exact hs.1) (by rw [interior_Icc] at hs; exact hs.2))
  rw [hd.deriv]
  have h1 := (D.hdB_bd s hsc).1
  have h2 : 0 ≤ cr * D.eta s * D.B s := mul_nonneg (mul_nonneg D.hcr_pos.le (D.eta_pos hsc).le) (D.hB_pos s hsc).le
  linarith

lemma lam_le_s0 {s : ℝ} (hs : s ∈ Icc D.s₀ D.s_e) : D.lam s ≤ D.Q ^ 3000 := by
  rw [← D.hlam_s0]; exact D.lam_antitone (left_mem_Icc.2 (hs.1.trans hs.2)) hs hs.1

lemma B_le_bound {s : ℝ} (hs : s ∈ Icc D.s₀ D.s_e) : D.B s ≤ Cr * D.Q ^ 1499 := by
  have h1 := (D.hB_bd s hs).2
  have hlam := D.lam_le_s0 hs
  have hsq : √(D.lam s) ≤ D.Q ^ 1500 := by
    calc √(D.lam s) ≤ √(D.Q ^ 3000) := sqrt_le_sqrt hlam
      _ = √((D.Q ^ 1500) ^ 2) := by rw [show (D.Q ^ 3000 : ℝ) = (D.Q ^ 1500) ^ 2 by ring]
      _ = D.Q ^ 1500 := sqrt_sq (pow_nonneg D.Q_pos.le _)
  have hCr_pos : 0 < Cr := lt_of_lt_of_le D.hcr_pos D.hcr_le_Cr
  calc D.B s ≤ Cr * √(D.lam s) / D.Q := h1
    _ ≤ Cr * D.Q ^ 1500 / D.Q := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hCr_pos.le) D.Q_pos.le
    _ = Cr * D.Q ^ 1499 := by field_simp [D.Q_pos.ne']

lemma B_s0_ge (hS : GoodShear S c C) : cr * D.Q ^ 1499 ≤ D.B D.s₀ := by
  have h1 := (D.hB_bd D.s₀ (left_mem_Icc.2 (D.s0_lt_se hS).le)).1
  rw [D.hlam_s0] at h1
  have hsq : √(D.Q ^ 3000) = D.Q ^ 1500 := by
    rw [show (D.Q ^ 3000 : ℝ) = (D.Q ^ 1500) ^ 2 by ring, sqrt_sq (pow_nonneg D.Q_pos.le _)]
  rw [hsq] at h1
  calc cr * D.Q ^ 1499 = cr * D.Q ^ 1500 / D.Q := by field_simp [D.Q_pos.ne']
    _ ≤ D.B D.s₀ := h1

/-- Restriction of `D` at frequency `k > 0` to any nondegenerate subinterval `[s_a, s_b'] ⊆ [D.s₀, D.s_e]`. -/
def toSmoothMode {k s_a s_b' : ℝ} (hk : 0 < k) (hsa : D.s₀ ≤ s_a) (hab : s_a < s_b') (hsb' : s_b' ≤ D.s_e) :
    SmoothMode s_a s_b' cr Cr where
  hab := hab
  hcr := D.hcr_pos
  hcrCr := D.hcr_le_Cr
  κ := fun s => k * D.lam s
  B := D.B
  η := D.eta
  dB := fun s => -D.dB s
  κ_pos := fun s hs => mul_pos hk (D.hlam_pos s ⟨hsa.trans hs.1, hs.2.trans hsb'⟩)
  B_pos := fun s hs => D.hB_pos s ⟨hsa.trans hs.1, hs.2.trans hsb'⟩
  η_pos := fun s hs => D.eta_pos ⟨hsa.trans hs.1, hs.2.trans hsb'⟩
  η_cont := D.heta_cont.mono (Icc_subset_Icc hsa hsb')
  dB_cont := D.hdB_cont.neg.mono (Icc_subset_Icc hsa hsb')
  κ_deriv := fun s hs => by
    have hsub : Icc s_a s_b' ⊆ Icc D.s₀ D.s_e := Icc_subset_Icc hsa hsb'
    have h1 := ((D.hlam_deriv s (hsub hs)).mono hsub).const_mul k
    refine h1.congr_deriv ?_; ring
  B_deriv := fun s hs => by
    simpa only [neg_neg] using (D.hB_deriv s ⟨hsa.trans hs.1, hs.2.trans hsb'⟩).mono (Icc_subset_Icc hsa hsb')
  dB_lo := fun s hs => (D.hdB_bd s ⟨hsa.trans hs.1, hs.2.trans hsb'⟩).1
  dB_hi := fun s hs => (D.hdB_bd s ⟨hsa.trans hs.1, hs.2.trans hsb'⟩).2

end SmoothCoeffsData

/-! ### Part 2: One-sided `Δ ≤ δ₀` parameter bounds, `Δ` monotonicity after hitting `δ₀`, and sharp `z` bounds -/

/-- One-sided extension of `transverse_param_bounds`: whenever `S.Delta κ B ≤ deltaThresh S c`
(including the deep unstable region `S.Delta κ B < -deltaThresh S c`), we have
`κ ≤ K₀` and `1 + B ≤ C₁ * ellRaw κ`! Contrapositively, `C₁ * ellRaw κ < 1 + B → deltaThresh S c < S.Delta κ B`. -/
lemma delta_le_thresh_param_bounds {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ K₀ C₁ : ℝ, 0 < K₀ ∧ 0 < C₁ ∧
      ∀ {κ B : ℝ}, 0 < κ → 0 ≤ B → S.Delta κ B ≤ deltaThresh S c →
        κ ≤ K₀ ∧ 1 + B ≤ C₁ * ellRaw κ := by
  set δ₀ := deltaThresh S c
  set c_min := min c S.P.lo
  have hc_min : 0 < c_min := lt_min hS.c_pos hS.strip.lo_pos
  have hδ₀_le : δ₀ ≤ c_min / 4 := by
    dsimp [δ₀, deltaThresh, c_min]; rcases le_total c S.P.lo with h | h
    · rw [min_eq_left h]; exact min_le_left _ _
    · rw [min_eq_right h]; exact min_le_right _ _
  obtain ⟨C_G, hCG_nn, hCG⟩ := opGev_quad_upper hS
  set K₀ : ℝ := max 1 (2 * C_G / c_min)
  set C₁ : ℝ := max 1 (2 * C_G / c_min)
  refine ⟨K₀, C₁, by positivity, by positivity, fun {κ B} hκ hB hDel => ?_⟩
  have h1B : 0 < 1 + B := by linarith
  have hblk := hS.blocks κ B hκ hB
  let Rset : Set ℝ := {a | ∃ e, S.L2 e ∧ S.ip e e = 1 ∧ a = S.ip e (S.opD κ B e) / (1 + B)}
  have hR_ne : Rset.Nonempty := ⟨S.ip S.u (S.opD κ B S.u) / (1 + B), S.u, shear_u_L2 hS, shear_u_ip hS, rfl⟩
  have h_min_ineq : (c_min / 2) * (1 + B) ≤ C_G * min κ⁻¹ (ellRaw κ) := by
    have hlt_inf : S.Delta κ B < c_min / 2 := by linarith
    obtain ⟨a, ⟨e, heL2, he1, rfl⟩, ha_lt⟩ := exists_lt_of_csInf_lt hR_ne hlt_inf
    set ev := L2Eplus.ofL2 heL2
    have hev_ae : ((ev : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict (Icc S.P.lo S.P.hi)] e :=
      L2Eplus.coeFn_ofL2 heL2
    have hev_n : ‖ev‖ = 1 := by
      have hsq : ‖ev‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, L2Eplus_inner_eq_ip hS]
        have hle := hS.strip.lo_lt_hi.le
        have hc : S.ip (ev : ℝ → ℝ) (ev : ℝ → ℝ) = S.ip e e := by
          unfold Shear.ip; congr 1
          rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
            MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
          refine integral_congr_ae ?_; filter_upwards [hev_ae] with y hy; rw [hy]
        rw [hc, he1]
      nlinarith [norm_nonneg ev]
    have hD_lt : ⟪ev, opDCLM hS hκ hB ev⟫ < (c_min / 2) * (1 + B) := by
      have heq_ev : ⟪ev, opDCLM hS hκ hB ev⟫ = S.ip e (S.opD κ B e) := by
        rw [opDCLM_inner]
        have hle := hS.strip.lo_lt_hi.le
        unfold Shear.ip; congr 1
        rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [hev_ae] with y hy
        have hG : S.Gev κ (fun y' => S.P.φ y' * (ev : ℝ → ℝ) y') y = S.Gev κ (fun y' => S.P.φ y' * e y') y := by
          unfold Shear.Gev
          rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
            MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
          refine integral_congr_ae ?_; filter_upwards [hev_ae] with y' hy'; rw [hy']
        unfold Shear.opD; rw [hy, hG]
      rw [heq_ev]; exact (div_lt_iff₀ h1B).1 ha_lt
    have hle := hS.strip.lo_lt_hi.le
    have hU_cont : ContinuousOn (fun y => |S.UB B y|) (Icc S.P.lo S.P.hi) := by
      have hU_c : ContinuousOn S.U (Icc S.P.lo S.P.hi) := by
        rw [hS.hU]; exact (stripU_contDiff hS.strip).continuous.continuousOn
      exact (hU_c.add (continuousOn_const.mul continuousOn_id)).abs
    have hU_int : IntegrableOn (fun y => |S.UB B y| * (ev : ℝ → ℝ) y ^ 2) (Icc S.P.lo S.P.hi) volume := by
      obtain ⟨MU, hMU⟩ := isCompact_Icc.exists_bound_of_continuousOn hU_cont
      refine ((L2Eplus_is_L2 ev).integrable_sq.const_mul (max MU 0)).mono'
        ((hU_cont.aestronglyMeasurable measurableSet_Icc).mul (L2Eplus_is_L2 ev).integrable_sq.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ((ev : ℝ → ℝ) y))]
      exact mul_le_mul_of_nonneg_right
        ((show |(|S.UB B y|)| ≤ MU by simpa [Real.norm_eq_abs] using hMU y hy).trans (le_max_left _ _)) (sq_nonneg _)
    have hD_int : IntegrableOn (fun y => (ev : ℝ → ℝ) y * S.opD κ B (ev : ℝ → ℝ) y) (Icc S.P.lo S.P.hi) volume :=
      (L2Eplus_is_L2 ev).integrable_mul (hblk.D_L2 _ (L2Eplus_is_L2 ev))
    have hG_int : IntegrableOn (fun y => (ev : ℝ → ℝ) y * (S.P.φ y * S.Gev κ (fun y' => S.P.φ y' * (ev : ℝ → ℝ) y') y))
        (Icc S.P.lo S.P.hi) volume := by
      have heq : (fun y => (ev : ℝ → ℝ) y * (S.P.φ y * S.Gev κ (fun y' => S.P.φ y' * (ev : ℝ → ℝ) y') y)) =
          fun y => |S.UB B y| * (ev : ℝ → ℝ) y ^ 2 - (ev : ℝ → ℝ) y * S.opD κ B (ev : ℝ → ℝ) y := by
        ext y; unfold Shear.opD; ring
      rw [heq]; exact hU_int.sub hD_int
    have hsplit : ⟪ev, opDCLM hS hκ hB ev⟫ =
        (2 * ∫ y in Icc S.P.lo S.P.hi, |S.UB B y| * (ev : ℝ → ℝ) y ^ 2) -
        (2 * ∫ y in S.P.lo..S.P.hi, (ev : ℝ → ℝ) y * (S.P.φ y * S.Gev κ (fun y' => S.P.φ y' * (ev : ℝ → ℝ) y') y)) := by
      rw [opDCLM_inner]; unfold Shear.ip
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo,
        ← mul_sub, ← integral_sub hU_int hG_int]
      congr 1; refine setIntegral_congr_fun measurableSet_Icc fun y _ => by unfold Shear.opD; ring
    have hmul_lo : c_min * (1 + B) ≤ 2 * ∫ y in Icc S.P.lo S.P.hi, |S.UB B y| * (ev : ℝ → ℝ) y ^ 2 := by
      have hn1 : 2 * ∫ y in Icc S.P.lo S.P.hi, (ev : ℝ → ℝ) y ^ 2 = 1 := by
        have h := L2Eplus_norm_sq_eq hle ev
        rw [hev_n, one_pow, intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_Icc_eq_integral_Ioo] at h; exact h.symm
      calc c_min * (1 + B) = 2 * ∫ y in Icc S.P.lo S.P.hi, (c_min * (1 + B)) * (ev : ℝ → ℝ) y ^ 2 := by
            rw [integral_const_mul, ← mul_assoc, mul_comm (2 : ℝ), mul_assoc, hn1, mul_one]
        _ ≤ 2 * ∫ y in Icc S.P.lo S.P.hi, |S.UB B y| * (ev : ℝ → ℝ) y ^ 2 :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_on ((L2Eplus_is_L2 ev).integrable_sq.const_mul _) hU_int
              measurableSet_Icc fun y hy => by
                refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                have hUB_ge : c_min * (1 + B) ≤ S.UB B y := by
                  unfold Shear.UB
                  have hU := hS.U_lower y hy
                  have h1 : c_min ≤ S.U y := (min_le_left _ _).trans hU
                  have h2 : c_min ≤ y := (min_le_right _ _).trans hy.1
                  nlinarith
                exact hUB_ge.trans (le_abs_self _)) (by norm_num : (0 : ℝ) ≤ 2)
    have hG_up := hCG hκ ev
    rw [hev_n, one_pow, mul_one] at hG_up
    linarith
  constructor
  · have h1 : c_min / 2 ≤ C_G * κ⁻¹ := by
      calc c_min / 2 ≤ (c_min / 2) * (1 + B) := le_mul_of_one_le_right (by positivity) (by linarith)
        _ ≤ C_G * min κ⁻¹ (ellRaw κ) := h_min_ineq
        _ ≤ C_G * κ⁻¹ := mul_le_mul_of_nonneg_left (min_le_left _ _) hCG_nn
    have h2 : κ * (c_min / 2) ≤ C_G := by
      have := mul_le_mul_of_nonneg_left h1 hκ.le
      rwa [← mul_assoc, mul_comm κ C_G, mul_assoc, mul_inv_cancel₀ hκ.ne', mul_one] at this
    calc κ ≤ C_G / (c_min / 2) := (le_div_iff₀ (half_pos hc_min)).2 h2
      _ = 2 * C_G / c_min := by ring
      _ ≤ K₀ := le_max_right _ _
  · have h1 : (c_min / 2) * (1 + B) ≤ C_G * ellRaw κ :=
      h_min_ineq.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hCG_nn)
    calc 1 + B ≤ (C_G * ellRaw κ) / (c_min / 2) := (le_div_iff₀ (half_pos hc_min)).2 (by linarith)
      _ = (2 * C_G / c_min) * ellRaw κ := by ring
      _ ≤ C₁ * ellRaw κ := mul_le_mul_of_nonneg_right (le_max_right _ _) (ellRaw_pos _).le

/-- Once `S.Delta (M.κ t) (M.B t) ≤ a` (for any `|a| ≤ deltaThresh S c`), it stays `≤ a` for all
later times in `Icc s_a s_b` (since `Δ'(t) < 0` whenever `Δ(t) = a`). -/
lemma delta_le_after_hit {S : Shear} {c C s_a s_b cr Cr : ℝ} (hS : GoodShear S c C)
    (hcr : 0 < cr) (hCr : 0 ≤ Cr) (M : SmoothMode s_a s_b cr Cr)
    {a t₁ t₂ : ℝ} (ha : |a| ≤ deltaThresh S c)
    (ht₁ : t₁ ∈ Icc s_a s_b) (ht₂ : t₂ ∈ Icc s_a s_b) (hle : t₁ ≤ t₂)
    (hΔ₁ : S.Delta (M.κ t₁) (M.B t₁) ≤ a) :
    S.Delta (M.κ t₂) (M.B t₂) ≤ a := by
  by_contra hgt; push Not at hgt
  obtain ⟨c_tr, _, _, hctr_pos, _, _, hcross⟩ := crossing_proj_and_delta_deriv hS hcr hCr
  let Δ_fn : ℝ → ℝ := fun t => S.Delta (M.κExt t) (M.BExt t)
  have hΔ_eq : ∀ t ∈ Icc s_a s_b, Δ_fn t = S.Delta (M.κ t) (M.B t) := fun t ht => by
    dsimp only [Δ_fn]; rw [M.κExt_eq ht, M.BExt_eq ht]
  have hΔ_cont : ContinuousOn Δ_fn (Icc t₁ t₂) :=
    fun t ht => (continuousAt_deltaExt hS M ⟨ht₁.1.trans ht.1, ht.2.trans ht₂.2⟩).continuousWithinAt
  let Aset := {t ∈ Icc t₁ t₂ | Δ_fn t ≤ a}
  have hA_ne : Aset.Nonempty := ⟨t₁, left_mem_Icc.2 hle, by rwa [hΔ_eq t₁ ht₁]⟩
  have hA_bdd : BddAbove Aset := ⟨t₂, fun t ht => ht.1.2⟩
  have hA_cl : IsClosed Aset := hΔ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set t_last := sSup Aset
  have htl_mem : t_last ∈ Aset := hA_cl.csSup_mem hA_ne hA_bdd
  have htl_lt : t_last < t₂ := lt_of_le_of_ne htl_mem.1.2 fun heq => by
    have := htl_mem.2; rw [heq, hΔ_eq t₂ ht₂] at this; linarith
  have htl_I : t_last ∈ Icc s_a s_b := ⟨ht₁.1.trans htl_mem.1.1, htl_mem.1.2.trans ht₂.2⟩
  have htl_eq : Δ_fn t_last = a := by
    apply le_antisymm htl_mem.2
    by_contra hlt; push Not at hlt
    have hc : ContinuousWithinAt Δ_fn (Icc t_last t₂) t_last :=
      (hΔ_cont t_last htl_mem.1).mono (Icc_subset_Icc htl_mem.1.1 le_rfl)
    have hnh : Δ_fn ⁻¹' Iio a ∈ 𝓝[Icc t_last t₂] t_last := hc (Iio_mem_nhds hlt)
    rw [Metric.mem_nhdsWithin_iff] at hnh
    obtain ⟨r, hr_pos, hr⟩ := hnh
    set t' := min t₂ (t_last + r / 2)
    have ht'_gt : t_last < t' := lt_min htl_lt (by linarith)
    have ht'_mem : t' ∈ Icc t_last t₂ := ⟨ht'_gt.le, min_le_left _ _⟩
    have ht'_d : dist t' t_last < r := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht'_gt)]; linarith [min_le_right t₂ (t_last + r / 2)]
    have hbad : Δ_fn t' < a := hr ⟨ht'_d, ht'_mem⟩
    exact not_lt_of_ge (le_csSup hA_bdd ⟨⟨htl_mem.1.1.trans ht'_gt.le, ht'_mem.2⟩, hbad.le⟩) ht'_gt
  have hbd : |S.Delta (M.κ t_last) (M.B t_last)| ≤ deltaThresh S c := by
    rw [← hΔ_eq t_last htl_I, htl_eq]; exact ha
  obtain ⟨⟨Δ', hd, hneg, _⟩, _⟩ := hcross M htl_I hbd
  have hΔ'_neg : Δ' < 0 := by linarith [mul_pos hctr_pos (M.η_pos t_last htl_I)]
  have hev : {τ | slope Δ_fn t_last τ < 0} ∈ 𝓝[≠] t_last := (hasDerivAt_iff_tendsto_slope.1 hd) (Iio_mem_nhds hΔ'_neg)
  rw [Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := hev
  set t' := min t₂ (t_last + r / 2)
  have ht'_gt : t_last < t' := lt_min htl_lt (by linarith)
  have ht'_d : dist t' t_last < r := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht'_gt)]; linarith [min_le_right t₂ (t_last + r / 2)]
  have hsl : (t' - t_last)⁻¹ * (Δ_fn t' - Δ_fn t_last) < 0 := by
    have h0 : slope Δ_fn t_last t' < 0 := hr ⟨ht'_d, ht'_gt.ne'⟩
    rwa [slope_def_field, div_eq_inv_mul] at h0
  have hlt_a : Δ_fn t' < a := by
    have hpos : 0 < t' - t_last := sub_pos.2 ht'_gt
    rw [htl_eq] at hsl; nlinarith [mul_inv_cancel₀ hpos.ne', inv_pos.2 hpos]
  exact not_lt_of_ge (le_csSup hA_bdd ⟨⟨htl_mem.1.1.trans ht'_gt.le, min_le_left _ _⟩, hlt_a.le⟩) ht'_gt

/-- **Sharp critical-eigenvalue asymptotics** (`sqg.tex` l.1757–1761, combining `nearcrit` & `deep`):
1. Near-crossing (`-δ₀ ≤ Δ < 0`): `c_n * (1 + B) * √|Δ| ≤ z ≤ C_n * (1 + B) * √|Δ|`.
2. Deep unstable (`Δ ≤ -δ₀`): `c_dp * √((1 + B) * ellRaw κ * vartheta κ B) ≤ z ≤ C_dp * √((1 + B) * ellRaw κ * vartheta κ B)`. -/
lemma crit_z_sharp_bounds {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ c_n C_n c_dp C_dp : ℝ, 0 < c_n ∧ 0 < C_n ∧ 0 < c_dp ∧ 0 < C_dp ∧
      (∀ {κ B : ℝ}, 0 < κ → 0 ≤ B → -(deltaThresh S c) ≤ S.Delta κ B → S.Delta κ B < 0 →
        c_n * (1 + B) * √|S.Delta κ B| ≤ S.zOf κ B ∧ S.zOf κ B ≤ C_n * (1 + B) * √|S.Delta κ B|) ∧
      (∀ {κ B : ℝ}, 0 < κ → 0 ≤ B → S.Delta κ B ≤ -(deltaThresh S c) →
        c_dp * √((1 + B) * ellRaw κ * vartheta κ B) ≤ S.zOf κ B ∧
        S.zOf κ B ≤ C_dp * √((1 + B) * ellRaw κ * vartheta κ B)) := by
  have hδ₀_pos : 0 < deltaThresh S c := deltaThresh_pos hS
  have hns_pos : 0 < S.P.normSqφ := shear_normSqφ_pos hS
  obtain ⟨_, c₁, C₁, _, _, _, hc₁_pos, hC₁_pos, _, _, htr_p⟩ := transverse_param_bounds hS
  obtain ⟨_, C₁_all, _, hC1all_pos, hparam_all⟩ := delta_le_thresh_param_bounds hS
  obtain ⟨M₀, cd, Cd, hcd_pos, hdeep⟩ := deep hS
  set M_tr : ℝ := max (max M₀ 1) (S.P.normSqφ / (π * c₁))
  have hMtr_pos : 0 < M_tr := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (le_max_left _ _)
  obtain ⟨cn, Cn, hcn_pos, hnear⟩ := nearcrit hS M_tr
  set Cn' : ℝ := max Cn 1
  set Cd' : ℝ := max Cd 1
  have hCn'_pos : 0 < Cn' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCd'_pos : 0 < Cd' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Elementary lower bound on `vartheta κ B` when `S.mstar κ B ≤ M_tr`:
  set L_vt : ℝ := (3 * π / (2 * S.P.normSqφ)) * M_tr
  set θ₀ : ℝ := min (1 / 2) (exp (-(2 * L_vt)))
  have hθ₀_pos : 0 < θ₀ := lt_min (by norm_num) (exp_pos _)
  have hθ₀_lo : ∀ κ B : ℝ, 0 < κ → 0 ≤ B → S.mstar κ B ≤ M_tr → θ₀ ≤ vartheta κ B := by
    intro κ B hκ hB hm
    unfold vartheta
    refine le_min ((min_le_left _ _).trans (by norm_num)) ?_
    rcases le_or_gt (1 / 2 : ℝ) B with hB_ge | hB_lt
    · have hnn : 0 ≤ κ ^ 2 * ell κ := mul_nonneg (sq_nonneg _) (by unfold ell; linarith [le_max_right (log (1 / κ)) 0])
      exact (min_le_left _ _).trans (by linarith)
    · have hlog_le : log (1 / κ) ≤ L_vt := by
        have h1 : max (log (1 / κ)) 0 ≤ (π * (1 + B) / S.P.normSqφ) * M_tr := by
          unfold Shear.mstar at hm
          have h1B : 0 < 1 + B := by linarith
          have hmul := mul_le_mul_of_nonneg_left hm (show 0 ≤ π * (1 + B) / S.P.normSqφ by positivity)
          rwa [← mul_assoc, show (π * (1 + B) / S.P.normSqφ) * (S.P.normSqφ / (π * (1 + B))) = 1 by
            field_simp [hns_pos.ne', pi_ne_zero, h1B.ne'], one_mul] at hmul
        have h2 : π * (1 + B) / S.P.normSqφ * M_tr ≤ L_vt := by
          dsimp [L_vt]
          have : 1 + B ≤ 3 / 2 := by linarith
          calc π * (1 + B) / S.P.normSqφ * M_tr ≤ π * (3 / 2) / S.P.normSqφ * M_tr :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this pi_pos.le) hns_pos.le) hMtr_pos.le
            _ = 3 * π / (2 * S.P.normSqφ) * M_tr := by ring
        exact (le_max_left _ _).trans (h1.trans h2)
      have hκ_ge : exp (-L_vt) ≤ κ := by
        have h1 : 1 / κ ≤ exp L_vt := by
          calc 1 / κ = exp (log (1 / κ)) := (exp_log (one_div_pos.2 hκ)).symm
            _ ≤ exp L_vt := exp_le_exp.2 hlog_le
        rw [exp_neg, inv_le_comm₀ (exp_pos _) hκ]
        simpa [one_div] using h1
      have hsq : exp (-(2 * L_vt)) ≤ κ ^ 2 := by
        have h1 := pow_le_pow_left₀ (exp_pos _).le hκ_ge 2
        rwa [← exp_natCast_mul, show ((2 : ℕ) : ℝ) * -L_vt = -(2 * L_vt) by push_cast; ring] at h1
      have hell1 : 1 ≤ ell κ := by unfold ell; linarith [le_max_right (log (1 / κ)) 0]
      have hprod : exp (-(2 * L_vt)) ≤ κ ^ 2 * ell κ := hsq.trans (le_mul_of_one_le_right (sq_nonneg _) hell1)
      exact (min_le_right _ _).trans (by linarith)
  -- Constants for deep unstable regime `Δ ≤ -δ₀`:
  -- Case A (`M_tr ≤ mstar`): `mstar * (1 + B) = (normSqφ / π) * max (log (1/κ)) 0 ≍ ellRaw κ`
  set α_φ : ℝ := S.P.normSqφ / π
  have hαφ_pos : 0 < α_φ := by positivity
  -- When `M_tr ≤ mstar`: `max (log (1/κ)) 0 ≥ (M_tr / α_φ) * (1 + B) ≥ M_tr / α_φ`, so `ellRaw κ ≤ (1 + α_φ / M_tr) * max (log (1/κ)) 0`
  set c_dp_A : ℝ := cd * √(α_φ / (1 + α_φ / M_tr))
  set C_dp_A : ℝ := Cd' * √α_φ
  -- Case B (`mstar ≤ M_tr` and `Δ ≤ -δ₀`): `δ₀ ≤ |Δ| ≤ max C 0 + M_tr`, `θ₀ ≤ vartheta ≤ 1`,
  -- `(1 + M_tr / α_φ)⁻¹ * ellRaw κ ≤ 1 + B ≤ C₁_all * ellRaw κ`.
  set K_B : ℝ := 1 + M_tr / α_φ
  have hKB_pos : 0 < K_B := by positivity
  set c_dp_B : ℝ := cn * √(deltaThresh S c / K_B)
  set C_dp_B : ℝ := Cn' * √((max C 0 + M_tr + 1) * C₁_all / θ₀)
  set c_dp : ℝ := min c_dp_A c_dp_B
  set C_dp : ℝ := max C_dp_A C_dp_B
  refine ⟨cn, Cn', c_dp, C_dp, hcn_pos, hCn'_pos, lt_min (by positivity) (by positivity),
    lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_, ?_⟩
  · -- 1. Near-crossing: `-δ₀ ≤ Δ < 0`
    intro κ B hκ hB hΔ_lo hΔ_neg
    have hΔ_abs : |S.Delta κ B| ≤ deltaThresh S c := abs_le.2 ⟨hΔ_lo, hΔ_neg.le.trans hδ₀_pos.le⟩
    have h1B_lo : c₁ * ellRaw κ ≤ 1 + B := (htr_p hκ hB hΔ_abs).2.1.1
    have h1B : 0 < 1 + B := by linarith
    have hm_le : S.mstar κ B ≤ M_tr := by
      unfold Shear.mstar
      have hlog_le : max (log (1 / κ)) 0 ≤ ellRaw κ := by unfold ellRaw; linarith
      have hell_pos : 0 < ellRaw κ := ellRaw_pos κ
      calc S.P.normSqφ / (π * (1 + B)) * max (log (1 / κ)) 0
          ≤ S.P.normSqφ / (π * (1 + B)) * ellRaw κ := mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ ≤ S.P.normSqφ / (π * (c₁ * ellRaw κ)) * ellRaw κ :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hns_pos.le (by positivity)
              (mul_le_mul_of_nonneg_left h1B_lo pi_pos.le)) hell_pos.le
        _ = S.P.normSqφ / (π * c₁) := by field_simp [pi_ne_zero, hc₁_pos.ne', hell_pos.ne']
        _ ≤ M_tr := le_max_right _ _
    have htr := crit_triple_props hS hκ hB hΔ_neg
    have hnr := (hnear κ B (S.zOf κ B) (qOfL2 hS κ B : ℝ → ℝ) (pOfL2 hS κ B : ℝ → ℝ) hκ hB htr.2.1 hm_le).1
    exact ⟨hnr.1, hnr.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Cn 1) h1B.le) (sqrt_nonneg _))⟩
  · -- 2. Deep unstable: `Δ ≤ -δ₀`
    intro κ B hκ hB hΔ_le
    have hΔ_neg : S.Delta κ B < 0 := lt_of_le_of_lt hΔ_le (neg_lt_zero.2 hδ₀_pos)
    have h1B : 0 < 1 + B := by linarith
    have htr := crit_triple_props hS hκ hB hΔ_neg
    have hvt_pos : 0 < vartheta κ B := by
      unfold vartheta
      have h1 : 0 < κ ^ 2 * ell κ := mul_pos (sq_pos_of_pos hκ) (by unfold ell; linarith [le_max_right (log (1 / κ)) 0])
      exact lt_min zero_lt_one (add_pos_of_nonneg_of_pos hB h1)
    have hvt_le1 : vartheta κ B ≤ 1 := min_le_left _ _
    have hm_eq : (1 + B) * S.mstar κ B = α_φ * max (log (1 / κ)) 0 := by
      unfold Shear.mstar; dsimp only [α_φ]; field_simp [pi_ne_zero, h1B.ne']
    rcases le_or_gt M_tr (S.mstar κ B) with hm_ge | hm_lt
    · -- Case A: `M_tr ≤ S.mstar κ B` (hence `M₀ ≤ S.mstar κ B`, use `deep`)
      have hm0 : M₀ ≤ S.mstar κ B := ((le_max_left M₀ 1).trans (le_max_left _ _)).trans hm_ge
      have hdp := (hdeep κ B (S.zOf κ B) (qOfL2 hS κ B : ℝ → ℝ) (pOfL2 hS κ B : ℝ → ℝ) hκ hB htr.2.1 hm0).1
      have h1B_sq_eq : (1 + B) * √(S.mstar κ B * vartheta κ B) = √((1 + B) * ((1 + B) * S.mstar κ B) * vartheta κ B) := by
        calc (1 + B) * √(S.mstar κ B * vartheta κ B)
            = √((1 + B) ^ 2) * √(S.mstar κ B * vartheta κ B) := by rw [sqrt_sq h1B.le]
          _ = √((1 + B) ^ 2 * (S.mstar κ B * vartheta κ B)) := (sqrt_mul (sq_nonneg _) _).symm
          _ = √((1 + B) * ((1 + B) * S.mstar κ B) * vartheta κ B) := by congr 1; ring
      rw [mul_assoc cd (1 + B), mul_assoc Cd (1 + B), h1B_sq_eq, hm_eq] at hdp
      have hlog_ge : M_tr / α_φ ≤ max (log (1 / κ)) 0 := by
        have h1 : M_tr ≤ (1 + B) * S.mstar κ B :=
          hm_ge.trans (le_mul_of_one_le_left (by linarith) (by linarith))
        rw [hm_eq] at h1
        exact (div_le_iff₀ hαφ_pos).2 (by linarith)
      have hell_le : ellRaw κ ≤ (1 + α_φ / M_tr) * max (log (1 / κ)) 0 := by
        unfold ellRaw
        have h1 : 1 ≤ (α_φ / M_tr) * max (log (1 / κ)) 0 := by
          have := mul_le_mul_of_nonneg_left hlog_ge (by positivity : 0 ≤ α_φ / M_tr)
          rwa [show (α_φ / M_tr) * (M_tr / α_φ) = 1 by field_simp [hαφ_pos.ne', hMtr_pos.ne']] at this
        linarith
      have hlog_le_ell : max (log (1 / κ)) 0 ≤ ellRaw κ := by unfold ellRaw; linarith
      constructor
      · have hsq_lo : √(α_φ / (1 + α_φ / M_tr)) * √((1 + B) * ellRaw κ * vartheta κ B) ≤
            √((1 + B) * (α_φ * max (log (1 / κ)) 0) * vartheta κ B) := by
          rw [← sqrt_mul (by positivity)]
          refine sqrt_le_sqrt ?_
          have h1 : (α_φ / (1 + α_φ / M_tr)) * ellRaw κ ≤ α_φ * max (log (1 / κ)) 0 := by
            have hpos : 0 < 1 + α_φ / M_tr := by positivity
            rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
            calc α_φ * ellRaw κ ≤ α_φ * ((1 + α_φ / M_tr) * max (log (1 / κ)) 0) :=
                  mul_le_mul_of_nonneg_left hell_le hαφ_pos.le
              _ = α_φ * max (log (1 / κ)) 0 * (1 + α_φ / M_tr) := by ring
          calc α_φ / (1 + α_φ / M_tr) * ((1 + B) * ellRaw κ * vartheta κ B)
              = (1 + B) * ((α_φ / (1 + α_φ / M_tr)) * ellRaw κ) * vartheta κ B := by ring
            _ ≤ (1 + B) * (α_φ * max (log (1 / κ)) 0) * vartheta κ B :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h1B.le) hvt_pos.le
        calc c_dp * √((1 + B) * ellRaw κ * vartheta κ B)
            ≤ c_dp_A * √((1 + B) * ellRaw κ * vartheta κ B) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (sqrt_nonneg _)
          _ = cd * (√(α_φ / (1 + α_φ / M_tr)) * √((1 + B) * ellRaw κ * vartheta κ B)) := by dsimp [c_dp_A]; ring
          _ ≤ cd * √((1 + B) * (α_φ * max (log (1 / κ)) 0) * vartheta κ B) :=
              mul_le_mul_of_nonneg_left hsq_lo hcd_pos.le
          _ ≤ S.zOf κ B := hdp.1
      · have hsq_hi : √((1 + B) * (α_φ * max (log (1 / κ)) 0) * vartheta κ B) ≤
            √α_φ * √((1 + B) * ellRaw κ * vartheta κ B) := by
          rw [← sqrt_mul hαφ_pos.le]
          refine sqrt_le_sqrt ?_
          calc (1 + B) * (α_φ * max (log (1 / κ)) 0) * vartheta κ B
              ≤ (1 + B) * (α_φ * ellRaw κ) * vartheta κ B :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le_ell hαφ_pos.le) h1B.le) hvt_pos.le
            _ = α_φ * ((1 + B) * ellRaw κ * vartheta κ B) := by ring
        calc S.zOf κ B ≤ Cd * √((1 + B) * (α_φ * max (log (1 / κ)) 0) * vartheta κ B) := hdp.2
          _ ≤ Cd' * √((1 + B) * (α_φ * max (log (1 / κ)) 0) * vartheta κ B) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _)
          _ ≤ Cd' * (√α_φ * √((1 + B) * ellRaw κ * vartheta κ B)) :=
              mul_le_mul_of_nonneg_left hsq_hi hCd'_pos.le
          _ = C_dp_A * √((1 + B) * ellRaw κ * vartheta κ B) := by dsimp [C_dp_A]; ring
          _ ≤ C_dp * √((1 + B) * ellRaw κ * vartheta κ B) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _)
    · -- Case B: `S.mstar κ B < M_tr` (use `nearcrit`)
      have hnr := (hnear κ B (S.zOf κ B) (qOfL2 hS κ B : ℝ → ℝ) (pOfL2 hS κ B : ℝ → ℝ) hκ hB htr.2.1 hm_lt.le).1
      have hvt_lo : θ₀ ≤ vartheta κ B := hθ₀_lo κ B hκ hB hm_lt.le
      have h1B_hi : 1 + B ≤ C₁_all * ellRaw κ := (hparam_all hκ hB (hΔ_le.trans (by linarith))).2
      have hell_le_1B : ellRaw κ ≤ K_B * (1 + B) := by
        unfold ellRaw
        have hlog_le : max (log (1 / κ)) 0 ≤ (M_tr / α_φ) * (1 + B) := by
          have h1 : α_φ * max (log (1 / κ)) 0 ≤ M_tr * (1 + B) := by
            rw [← hm_eq]; exact mul_le_mul_of_nonneg_left hm_lt.le h1B.le |> fun h => by linarith
          calc max (log (1 / κ)) 0 ≤ M_tr * (1 + B) / α_φ := (le_div_iff₀' hαφ_pos).2 h1
            _ = (M_tr / α_φ) * (1 + B) := by ring
        dsimp [K_B]; nlinarith
      have hΔ_abs_ge : deltaThresh S c ≤ |S.Delta κ B| := by rw [abs_of_neg hΔ_neg]; linarith
      have hΔ_abs_le : |S.Delta κ B| ≤ max C 0 + M_tr + 1 := by
        rw [abs_of_neg hΔ_neg]
        -- `S.Delta κ B ≥ -(max C 0 + S.mstar κ B)` from `hS.blocks`
        have hblk := hS.blocks κ B hκ hB
        have hlow : -(max C 0 + S.mstar κ B) ≤ S.Delta κ B := by
          refine le_csInf ⟨S.ip S.u (S.opD κ B S.u) / (1 + B), S.u, shear_u_L2 hS, shear_u_ip hS, rfl⟩ ?_
          rintro _ ⟨e, heL2, he1, rfl⟩
          have hAb := hblk.A_bound e e heL2 heL2
          rw [he1, sqrt_one, mul_one, mul_one, abs_le] at hAb
          have hsu_comm : S.ip e S.u = S.ip S.u e := by
            unfold Shear.ip; congr 1; exact intervalIntegral.integral_congr fun y _ => mul_comm _ _
          have hcs : S.ip e S.u ^ 2 ≤ 1 := by
            set hev := L2Eplus.ofL2 heL2
            have hev_ae : ((hev : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict (Icc S.P.lo S.P.hi)] e :=
              L2Eplus.coeFn_ofL2 heL2
            have hev_n : ‖hev‖ = 1 := by
              have hsq : ‖hev‖ ^ 2 = 1 := by
                rw [← real_inner_self_eq_norm_sq, L2Eplus_inner_eq_ip hS]
                have hle := hS.strip.lo_lt_hi.le
                have hc : S.ip (hev : ℝ → ℝ) (hev : ℝ → ℝ) = S.ip e e := by
                  unfold Shear.ip; congr 1
                  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
                    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
                    ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
                  refine integral_congr_ae ?_; filter_upwards [hev_ae] with y hy; rw [hy]
                rw [hc, he1]
              nlinarith [norm_nonneg hev]
            have h1 : S.ip e S.u = ⟪uVec hS, hev⟫ := by
              rw [uVec_inner_eq]; unfold Shear.ip; congr 1
              have hle := hS.strip.lo_lt_hi.le
              rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
                MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
                ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
              refine integral_congr_ae ?_; filter_upwards [hev_ae] with y hy; rw [hy]; ring
            have hab : |S.ip e S.u| ≤ 1 := by
              rw [h1]; calc |⟪uVec hS, hev⟫| ≤ ‖uVec hS‖ * ‖hev‖ := abs_real_inner_le_norm _ _
                _ = 1 := by rw [uVec_norm hS, hev_n, mul_one]
            nlinarith [abs_le.1 hab]
          have hm_nn : 0 ≤ S.mstar κ B := by
            unfold Shear.mstar; have : 0 ≤ max (log (1 / κ)) 0 := le_max_right _ _; positivity
          have hprod : S.mstar κ B * S.ip e S.u * S.ip S.u e ≤ S.mstar κ B := by
            rw [← hsu_comm, mul_assoc, ← sq]; nlinarith
          linarith [hAb.1, le_max_left C 0]
        linarith
      constructor
      · have hsq_lo : √(deltaThresh S c / K_B) * √((1 + B) * ellRaw κ * vartheta κ B) ≤
            (1 + B) * √|S.Delta κ B| := by
          have hR : (1 + B) * √|S.Delta κ B| = √((1 + B) ^ 2 * |S.Delta κ B|) := by
            calc (1 + B) * √|S.Delta κ B| = √((1 + B) ^ 2) * √|S.Delta κ B| := by rw [sqrt_sq h1B.le]
              _ = √((1 + B) ^ 2 * |S.Delta κ B|) := (sqrt_mul (sq_nonneg _) _).symm
          rw [← sqrt_mul (by positivity), hR]
          refine sqrt_le_sqrt ?_
          have h1 : ellRaw κ * vartheta κ B ≤ K_B * (1 + B) := by
            calc ellRaw κ * vartheta κ B ≤ ellRaw κ * 1 := mul_le_mul_of_nonneg_left hvt_le1 (ellRaw_pos _).le
              _ = ellRaw κ := mul_one _
              _ ≤ K_B * (1 + B) := hell_le_1B
          calc deltaThresh S c / K_B * ((1 + B) * ellRaw κ * vartheta κ B)
              = (deltaThresh S c / K_B) * (1 + B) * (ellRaw κ * vartheta κ B) := by ring
            _ ≤ (deltaThresh S c / K_B) * (1 + B) * (K_B * (1 + B)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (1 + B) ^ 2 * deltaThresh S c := by field_simp [hKB_pos.ne']
            _ ≤ (1 + B) ^ 2 * |S.Delta κ B| := mul_le_mul_of_nonneg_left hΔ_abs_ge (sq_nonneg _)
        calc c_dp * √((1 + B) * ellRaw κ * vartheta κ B)
            ≤ c_dp_B * √((1 + B) * ellRaw κ * vartheta κ B) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (sqrt_nonneg _)
          _ = cn * (√(deltaThresh S c / K_B) * √((1 + B) * ellRaw κ * vartheta κ B)) := by dsimp [c_dp_B]; ring
          _ ≤ cn * ((1 + B) * √|S.Delta κ B|) := mul_le_mul_of_nonneg_left hsq_lo hcn_pos.le
          _ = cn * (1 + B) * √|S.Delta κ B| := by ring
          _ ≤ S.zOf κ B := hnr.1
      · have hell_pos : 0 < ellRaw κ := ellRaw_pos κ
        have hsq_hi : (1 + B) * √|S.Delta κ B| ≤
            √((max C 0 + M_tr + 1) * C₁_all / θ₀) * √((1 + B) * ellRaw κ * vartheta κ B) := by
          have hL : (1 + B) * √|S.Delta κ B| = √((1 + B) ^ 2 * |S.Delta κ B|) := by
            calc (1 + B) * √|S.Delta κ B| = √((1 + B) ^ 2) * √|S.Delta κ B| := by rw [sqrt_sq h1B.le]
              _ = √((1 + B) ^ 2 * |S.Delta κ B|) := (sqrt_mul (sq_nonneg _) _).symm
          rw [hL, ← sqrt_mul (by positivity)]
          refine sqrt_le_sqrt ?_
          have h1 : (1 + B) ^ 2 * |S.Delta κ B| ≤ (max C 0 + M_tr + 1) * C₁_all * ((1 + B) * ellRaw κ) := by
            calc (1 + B) ^ 2 * |S.Delta κ B| = (1 + B) * (1 + B) * |S.Delta κ B| := by ring
              _ ≤ (1 + B) * (C₁_all * ellRaw κ) * (max C 0 + M_tr + 1) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left h1B_hi h1B.le) hΔ_abs_le (abs_nonneg _) (by positivity)
              _ = (max C 0 + M_tr + 1) * C₁_all * ((1 + B) * ellRaw κ) := by ring
          have h2 : 1 ≤ vartheta κ B / θ₀ := (one_le_div hθ₀_pos).2 hvt_lo
          calc (1 + B) ^ 2 * |S.Delta κ B|
              ≤ (max C 0 + M_tr + 1) * C₁_all * ((1 + B) * ellRaw κ) * 1 := by linarith
            _ ≤ (max C 0 + M_tr + 1) * C₁_all * ((1 + B) * ellRaw κ) * (vartheta κ B / θ₀) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = (max C 0 + M_tr + 1) * C₁_all / θ₀ * ((1 + B) * ellRaw κ * vartheta κ B) := by ring
        calc S.zOf κ B ≤ Cn * (1 + B) * √|S.Delta κ B| := hnr.2
          _ ≤ Cn' * ((1 + B) * √|S.Delta κ B|) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ ≤ Cn' * (√((max C 0 + M_tr + 1) * C₁_all / θ₀) * √((1 + B) * ellRaw κ * vartheta κ B)) :=
              mul_le_mul_of_nonneg_left hsq_hi hCn'_pos.le
          _ = C_dp_B * √((1 + B) * ellRaw κ * vartheta κ B) := by dsimp [C_dp_B]; ring
          _ ≤ C_dp * √((1 + B) * ellRaw κ * vartheta κ B) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _)

/-- The adiabatic ratio quantity `𝒯(s) = Q l^{11} √(k κ(s) (1 + B(s)) ellRaw (κ s) vartheta (κ s) (B s))`
(`sqg.tex` l.1760). -/
def calT (Q l k : ℝ) (κ B : ℝ → ℝ) (s : ℝ) : ℝ :=
  Q * l ^ 11 * √(k * κ s * (1 + B s) * ellRaw (κ s) * vartheta (κ s) (B s))

lemma calT_continuousOn {Q l k s_a s_b : ℝ} {κ B : ℝ → ℝ}
    (hκ_pos : ∀ s ∈ Icc s_a s_b, 0 < κ s) (hκ_cont : ContinuousOn κ (Icc s_a s_b))
    (hB_cont : ContinuousOn B (Icc s_a s_b)) :
    ContinuousOn (calT Q l k κ B) (Icc s_a s_b) := by
  have hell_c : ContinuousOn (fun s => ellRaw (κ s)) (Icc s_a s_b) := fun s hs => by
    unfold ellRaw
    have h1 : ContinuousWithinAt (fun t => 1 / κ t) (Icc s_a s_b) s :=
      continuousWithinAt_const.div (hκ_cont s hs) (hκ_pos s hs).ne'
    exact continuousWithinAt_const.add ((h1.log (one_div_pos.2 (hκ_pos s hs)).ne').max continuousWithinAt_const)
  have hvt_c : ContinuousOn (fun s => vartheta (κ s) (B s)) (Icc s_a s_b) := by
    have heq : (fun s => vartheta (κ s) (B s)) = fun s => min 1 (B s + κ s ^ 2 * ellRaw (κ s)) := by
      ext s; unfold vartheta ell ellRaw; ring
    rw [heq]
    exact fun s hs => continuousWithinAt_const.min ((hB_cont s hs).add (((hκ_cont s hs).pow 2).mul (hell_c s hs)))
  unfold calT
  exact continuousOn_const.mul
    (((((continuousOn_const.mul hκ_cont).mul (continuousOn_const.add hB_cont)).mul hell_c).mul hvt_c).sqrt)

lemma calT_antitoneOn {Q l k s_a s_b : ℝ} (hQ : 0 ≤ Q) (hl : 0 ≤ l) (hk : 0 ≤ k)
    {κ B : ℝ → ℝ} (hκ_pos : ∀ s ∈ Icc s_a s_b, 0 < κ s) (hB_nn : ∀ s ∈ Icc s_a s_b, 0 ≤ B s)
    (hκ_anti : AntitoneOn κ (Icc s_a s_b)) (hB_anti : AntitoneOn B (Icc s_a s_b)) :
    AntitoneOn (calT Q l k κ B) (Icc s_a s_b) := by
  intro s₁ hs₁ s₂ hs₂ hle
  unfold calT
  refine mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) (by positivity)
  have hκ_le : κ s₂ ≤ κ s₁ := hκ_anti hs₁ hs₂ hle
  have hB_le : B s₂ ≤ B s₁ := hB_anti hs₁ hs₂ hle
  have h1 : κ s₂ * ellRaw (κ s₂) ≤ κ s₁ * ellRaw (κ s₁) := mul_ellRaw_mono (hκ_pos s₂ hs₂) hκ_le
  have h2 : vartheta (κ s₂) (B s₂) ≤ vartheta (κ s₁) (B s₁) := by
    unfold vartheta
    exact min_le_min le_rfl (add_le_add hB_le (sq_mul_ell_mono (hκ_pos s₂ hs₂) hκ_le))
  have hvt2_nn : 0 ≤ vartheta (κ s₂) (B s₂) := by
    unfold vartheta
    exact le_min zero_le_one (add_nonneg (hB_nn s₂ hs₂) (mul_nonneg (sq_nonneg _) (by unfold ell; linarith [le_max_right (log (1 / κ s₂)) 0])))
  calc k * κ s₂ * (1 + B s₂) * ellRaw (κ s₂) * vartheta (κ s₂) (B s₂)
      = k * ((κ s₂ * ellRaw (κ s₂)) * (1 + B s₂)) * vartheta (κ s₂) (B s₂) := by ring
    _ ≤ k * ((κ s₁ * ellRaw (κ s₁)) * (1 + B s₁)) * vartheta (κ s₁) (B s₁) :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul h1 (by linarith) (by linarith [hB_nn s₂ hs₂]) (mul_nonneg (hκ_pos s₁ hs₁).le (ellRaw_pos _).le)) hk)
          h2 hvt2_nn (mul_nonneg hk (mul_nonneg (mul_nonneg (hκ_pos s₁ hs₁).le (ellRaw_pos _).le) (by linarith [hB_nn s₁ hs₁])))
    _ = k * κ s₁ * (1 + B s₁) * ellRaw (κ s₁) * vartheta (κ s₁) (B s₁) := by ring

/-- Decay inequality `calT(s₂) ≤ 4 * (κ s₂ / κ s₁) ^ (1 / 4) * calT(s₁)` for `s₁ ≤ s₂`
(`sqg.tex` l.1764–1768, using `AdiabaticODE.sqrt_kappa_ell_decay`). -/
lemma calT_decay {Q l k : ℝ} (hQ : 0 ≤ Q) (hl : 0 ≤ l) (hk : 0 ≤ k)
    {κ B : ℝ → ℝ} {s₁ s₂ : ℝ} (hκ₁ : 0 < κ s₁) (hκ₂ : 0 < κ s₂) (hκ_le : κ s₂ ≤ κ s₁)
    (hB₁ : 0 ≤ B s₁) (hB₂ : 0 ≤ B s₂) (hB_le : B s₂ ≤ B s₁) :
    calT Q l k κ B s₂ ≤ 4 * (κ s₂ / κ s₁) ^ (1 / 4 : ℝ) * calT Q l k κ B s₁ := by
  unfold calT
  have hdec0 := sqrt_kappa_ell_decay hκ₂ hκ_le
  have hell₁ : 0 < ellRaw (κ s₁) := ellRaw_pos _
  have hell_ratio_ge1 : 1 ≤ ellRaw (κ s₂) / ellRaw (κ s₁) := by
    rw [one_le_div hell₁]
    unfold ellRaw
    have hlg : log (1 / κ s₁) ≤ log (1 / κ s₂) :=
      log_le_log (one_div_pos.2 hκ₁) (one_div_le_one_div_of_le hκ₂ hκ_le)
    linarith [max_le_max_right (0 : ℝ) hlg]
  have hdec : √((κ s₂ / κ s₁) * (ellRaw (κ s₂) / ellRaw (κ s₁))) ≤ 4 * (κ s₂ / κ s₁) ^ (1 / 4 : ℝ) := by
    rw [sqrt_mul (div_nonneg hκ₂.le hκ₁.le)]
    have hsq_le : √(ellRaw (κ s₂) / ellRaw (κ s₁)) ≤ ellRaw (κ s₂) / ellRaw (κ s₁) := by
      calc √(ellRaw (κ s₂) / ellRaw (κ s₁))
          ≤ √((ellRaw (κ s₂) / ellRaw (κ s₁)) ^ 2) := sqrt_le_sqrt (by rw [sq]; exact le_mul_of_one_le_right (by linarith) hell_ratio_ge1)
        _ = ellRaw (κ s₂) / ellRaw (κ s₁) := sqrt_sq (by linarith)
    exact (mul_le_mul_of_nonneg_left hsq_le (sqrt_nonneg _)).trans hdec0
  have hvt2_le : vartheta (κ s₂) (B s₂) ≤ vartheta (κ s₁) (B s₁) := by
    unfold vartheta
    exact min_le_min le_rfl (add_le_add hB_le (sq_mul_ell_mono hκ₂ hκ_le))
  have hvt2_nn : 0 ≤ vartheta (κ s₂) (B s₂) := by
    unfold vartheta
    exact le_min zero_le_one (add_nonneg hB₂ (mul_nonneg (sq_nonneg _) (by unfold ell; linarith [le_max_right (log (1 / κ s₂)) 0])))
  have hprod : k * κ s₂ * (1 + B s₂) * ellRaw (κ s₂) * vartheta (κ s₂) (B s₂) ≤
      ((κ s₂ / κ s₁) * (ellRaw (κ s₂) / ellRaw (κ s₁))) *
        (k * κ s₁ * (1 + B s₁) * ellRaw (κ s₁) * vartheta (κ s₁) (B s₁)) := by
    have heq : ((κ s₂ / κ s₁) * (ellRaw (κ s₂) / ellRaw (κ s₁))) *
        (k * κ s₁ * (1 + B s₁) * ellRaw (κ s₁) * vartheta (κ s₁) (B s₁)) =
        k * κ s₂ * ellRaw (κ s₂) * ((1 + B s₁) * vartheta (κ s₁) (B s₁)) := by
      field_simp [hκ₁.ne', hell₁.ne']
    rw [heq]
    calc k * κ s₂ * (1 + B s₂) * ellRaw (κ s₂) * vartheta (κ s₂) (B s₂)
        = k * κ s₂ * ellRaw (κ s₂) * ((1 + B s₂) * vartheta (κ s₂) (B s₂)) := by ring
      _ ≤ k * κ s₂ * ellRaw (κ s₂) * ((1 + B s₁) * vartheta (κ s₁) (B s₁)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (by linarith) hvt2_le hvt2_nn (by linarith)) (mul_nonneg (mul_nonneg hk hκ₂.le) (ellRaw_pos _).le)
  have hsq : √(k * κ s₂ * (1 + B s₂) * ellRaw (κ s₂) * vartheta (κ s₂) (B s₂)) ≤
      4 * (κ s₂ / κ s₁) ^ (1 / 4 : ℝ) * √(k * κ s₁ * (1 + B s₁) * ellRaw (κ s₁) * vartheta (κ s₁) (B s₁)) := by
    calc √(k * κ s₂ * (1 + B s₂) * ellRaw (κ s₂) * vartheta (κ s₂) (B s₂))
        ≤ √(((κ s₂ / κ s₁) * (ellRaw (κ s₂) / ellRaw (κ s₁))) *
              (k * κ s₁ * (1 + B s₁) * ellRaw (κ s₁) * vartheta (κ s₁) (B s₁))) := sqrt_le_sqrt hprod
      _ = √((κ s₂ / κ s₁) * (ellRaw (κ s₂) / ellRaw (κ s₁))) *
            √(k * κ s₁ * (1 + B s₁) * ellRaw (κ s₁) * vartheta (κ s₁) (B s₁)) :=
            sqrt_mul (mul_nonneg (div_nonneg hκ₂.le hκ₁.le) (div_nonneg (ellRaw_pos _).le hell₁.le)) _
      _ ≤ (4 * (κ s₂ / κ s₁) ^ (1 / 4 : ℝ)) *
            √(k * κ s₁ * (1 + B s₁) * ellRaw (κ s₁) * vartheta (κ s₁) (B s₁)) :=
            mul_le_mul_of_nonneg_right hdec (sqrt_nonneg _)
  calc Q * l ^ 11 * √(k * κ s₂ * (1 + B s₂) * ellRaw (κ s₂) * vartheta (κ s₂) (B s₂))
      ≤ Q * l ^ 11 * (4 * (κ s₂ / κ s₁) ^ (1 / 4 : ℝ) *
          √(k * κ s₁ * (1 + B s₁) * ellRaw (κ s₁) * vartheta (κ s₁) (B s₁))) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 4 * (κ s₂ / κ s₁) ^ (1 / 4 : ℝ) *
          (Q * l ^ 11 * √(k * κ s₁ * (1 + B s₁) * ellRaw (κ s₁) * vartheta (κ s₁) (B s₁))) := by ring

/-! ### Part 3: Terminal supercritical stability `(e:lastI)` (`sqg.tex` §9.6) -/

/-- Universal upper bound `z(κ, 0)^2 ≤ ‖opKCLM κ 0‖ * (-S.Delta κ 0)` for EVERY `κ > 0` with `S.Delta κ 0 < 0`. -/
lemma crit_z_sq_le_opK_mul_neg_delta {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {κ : ℝ} (hκ : 0 < κ) (hΔ : S.Delta κ 0 < 0) :
    S.zOf κ 0 ^ 2 ≤ ‖opKCLM hS hκ le_rfl‖ * (-S.Delta κ 0) := by
  have htr := crit_triple_props hS hκ le_rfl hΔ
  set z := S.zOf κ 0
  set q := qOfL2 hS κ 0
  set P := pOfL2 hS κ 0
  set D := opDCLM hS hκ le_rfl
  set K := opKCLM hS hκ le_rfl
  -- 1. `1 = -⟪q, D q⟫ ≤ (-Δ) * ‖q‖^2`
  have h1 : 1 ≤ (-S.Delta κ 0) * ‖q‖ ^ 2 := by
    have hd := delta_mul_le_inner_opDCLM hS hκ le_rfl q
    rw [add_zero, mul_one, htr.2.2.2.2.1] at hd
    linarith
  have hq_pos : 0 < ‖q‖ ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : ‖q‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    rw [h0, mul_zero] at h1; linarith
  -- 2. Cauchy–Schwarz for `K ≥ 0`: `⟪q, K P⟫^2 ≤ ⟪q, K q⟫ * ⟪P, K P⟫ = ⟪q, K q⟫ ≤ ‖K‖ * ‖q‖^2`
  have hK_nn : ∀ x : L2Eplus S.P.lo S.P.hi, 0 ≤ ⟪x, K x⟫ := fun x => by
    have hlo := (opKCLM_blocks_hilbert hS hκ le_rfl x).1
    rw [add_zero, div_one] at hlo
    have hvt_nn : 0 ≤ vartheta κ 0 := by
      unfold vartheta
      have hell_nn : 0 ≤ ell κ := by unfold ell; linarith [le_max_right (log (1 / κ)) 0]
      exact le_min zero_le_one (by linarith [mul_nonneg (sq_nonneg κ) hell_nn])
    have hcs : ⟪uVec hS, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
      have ha : |⟪uVec hS, x⟫| ≤ ‖x‖ := by
        calc |⟪uVec hS, x⟫| ≤ ‖uVec hS‖ * ‖x‖ := abs_real_inner_le_norm _ _
          _ = ‖x‖ := by rw [uVec_norm hS, one_mul]
      have := pow_le_pow_left₀ (abs_nonneg _) ha 2; rwa [sq_abs] at this
    have h0 : 0 ≤ c * (vartheta κ 0 * ⟪uVec hS, x⟫ ^ 2 + (‖x‖ ^ 2 - ⟪uVec hS, x⟫ ^ 2)) :=
      mul_nonneg hS.c_pos.le (add_nonneg (mul_nonneg hvt_nn (sq_nonneg _)) (by linarith))
    linarith
  have hcsK : ⟪q, K P⟫ ^ 2 ≤ ⟪q, K q⟫ := by
    have h0 := hK_nn (q - ⟪q, K P⟫ • P)
    have hsym : ⟪P, K q⟫ = ⟪q, K P⟫ :=
      (real_inner_comm _ _).trans (opKCLM_isSymmetric hS hκ le_rfl q P)
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      htr.2.2.2.2.2.1, hsym] at h0
    nlinarith
  have hqKP : ⟪q, K P⟫ = z * ‖q‖ ^ 2 := by
    rw [htr.2.2.2.1, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hqKq : ⟪q, K q⟫ ≤ ‖K‖ * ‖q‖ ^ 2 := by
    calc ⟪q, K q⟫ ≤ |⟪q, K q⟫| := le_abs_self _
      _ ≤ ‖q‖ * ‖K q‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖q‖ * (‖K‖ * ‖q‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖K‖ * ‖q‖ ^ 2 := by ring
  have hz2q2 : z ^ 2 * ‖q‖ ^ 2 ≤ ‖K‖ := by
    rw [hqKP, mul_pow] at hcsK
    have hle : (z ^ 2 * ‖q‖ ^ 2) * ‖q‖ ^ 2 ≤ ‖K‖ * ‖q‖ ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right hle hq_pos
  calc z ^ 2 = z ^ 2 * 1 := (mul_one _).symm
    _ ≤ z ^ 2 * ((-S.Delta κ 0) * ‖q‖ ^ 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = (z ^ 2 * ‖q‖ ^ 2) * (-S.Delta κ 0) := by ring
    _ ≤ ‖K‖ * (-S.Delta κ 0) := mul_le_mul_of_nonneg_right hz2q2 (by linarith)

set_option maxHeartbeats 400000 in
/-- **Terminal supercritical bounds `(e:lastI)` (`sqg.tex` §9.6 l.1858–1864):**
whenever `D.h ≤ S.sigma (k * D.lamf) 0` and `0 < k ≤ 3 / 2` (for `L ≥ L₀`),
1. `κ_f = k * lamf ≥ L^{-25}`, `S.Delta κ_f 0 ≤ -L^{-25}`, `k ≥ L^{-25}`,
2. For all `s ∈ Icc D.s_b D.s_e`:
   - `S.Delta (k * D.lam s) (D.B s) ≤ -(1/2) * L^{-25} < 0`,
   - `|S.zOf (k * D.lam s) (D.B s) - S.zOf κ_f 0| + ‖q(s) - q_f‖ + ‖P(s) - P_f‖ ≤ L^{C_last} / Q`,
   - `|k * D.lam s * S.zOf (k * D.lam s) (D.B s) - S.sigma κ_f 0| ≤ L^{C_last} / Q`,
   - `D.eta s / min 1 |S.Delta (k * D.lam s) (D.B s)| ≤ L^{C_last} / Q`. -/
theorem terminal_supercritical_bounds {S : Shear} {c C cr Cr α₀ C_fr : ℝ} (hS : GoodShear S c C)
    (hCfr : 0 ≤ C_fr) :
    ∃ C_last L₀ : ℝ, 0 < C_last ∧ 1 ≤ L₀ ∧
      ∀ (D : SmoothCoeffsData S cr Cr α₀ C_fr), L₀ ≤ D.L →
        ∀ {k : ℝ}, 0 < k → k ≤ 3 / 2 →
          let κ_f := k * D.lamf
          D.h ≤ S.sigma κ_f 0 →
          D.L ^ (-25 : ℝ) ≤ κ_f ∧ D.L ^ (-25 : ℝ) ≤ k ∧
          S.Delta κ_f 0 ≤ -(D.L ^ (-25 : ℝ)) ∧
          ∀ s ∈ Icc D.s_b D.s_e,
            let κs := k * D.lam s
            let Bs := D.B s
            S.Delta κs Bs ≤ -(D.L ^ (-25 : ℝ)) / 2 ∧
            |S.zOf κs Bs - S.zOf κ_f 0| +
              ‖qOfL2 hS κs Bs - qOfL2 hS κ_f 0‖ +
              ‖pOfL2 hS κs Bs - pOfL2 hS κ_f 0‖ ≤ D.L ^ C_last / D.Q ∧
            |κs * S.zOf κs Bs - S.sigma κ_f 0| ≤ D.L ^ C_last / D.Q ∧
            D.eta s / min 1 |S.Delta κs Bs| ≤ D.L ^ C_last / D.Q := by
  have hlc_pos : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨_, C_z, _, hCz_pos, hz_bds⟩ := crit_z_norm_bounds hS
  obtain ⟨C_p, hCp_pos, hDK_bd⟩ := opDK_opNorm_le_blocks hS
  obtain ⟨C_op, hCop_nn, hDsub⟩ := opDCLM_sub_opNorm_le hS
  obtain ⟨C_lip, hClip_pos, hlip⟩ := crit_triple_lipschitz hS
  -- Constant `c_κ` for `κ_f ≥ c_κ * L^{-24}` and `c_Δ` for `-Δ(κ_f, 0) ≥ c_Δ * L^{-24}`
  set c_κ : ℝ := min 1 ((S.lamC / (6 * C_z)) ^ 2)
  have hcκ_pos : 0 < c_κ := lt_min zero_lt_one (by positivity)
  set c_Δ : ℝ := min 1 ((S.lamC / 2) ^ 2 / (C_p * S.lamC * (S.lamC + 2)))
  have hcΔ_pos : 0 < c_Δ := lt_min zero_lt_one (by positivity)
  -- Constants for Lipschitz perturbation on `[s_b, s_e]`
  set K_Δ : ℝ := ‖opMultY hS‖ + C_op * (2 / S.lamC) + 26 * C_p + 1
  have hKΔ_pos : 0 < K_Δ := by positivity
  set C_last : ℝ := C_fr + 200
  have hClast_pos : 0 < C_last := by linarith
  -- Choose `L₀` large enough for all polynomial-vs-`L` and `L^p ≤ Q` comparisons
  set A_const : ℝ := max (max (1 / c_κ) (max (S.lamC / c_κ) (1 / c_Δ)))
    (max (4 * K_Δ) (max (2000 * max C_lip 1 * (2 / S.lamC + 1) * (S.lamC + 10) * (C_z + 1))
      (max (8 / S.lamC + 2) (S.lamC + 52 * C_z + 10))))
  have hA_pos : 0 < A_const := by
    have : 0 < 1 / c_κ := by positivity
    exact lt_of_lt_of_le this ((le_max_left _ _).trans (le_max_left _ _))
  set L₀ : ℝ := max (max 2 (max (A_const + 1) (exp (|(C_fr + 50 : ℝ)| + |log (1 / (4 * K_Δ))| + 1))))
    (max (exp (|(C_fr + 1 : ℝ)| + |log (1 : ℝ)| + 1))
      (exp (|(C_fr + 26 : ℝ)| + |log (1 / (4 * (1 / S.lamC + 1)))| + 1)))
  have hL0_ge1 : 1 ≤ L₀ := le_trans (by norm_num) ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C_last, L₀, hClast_pos, hL0_ge1, fun D hL {k} hk hk_le hσ_ge => ?_⟩
  dsimp only
  set κ_f := k * D.lamf
  have hL2 : 2 ≤ D.L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hLpos : 0 < D.L := D.L_pos
  have hLA : A_const + 1 ≤ D.L := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hL
  have hlamf_pos : 0 < D.lamf := D.lamf_pos hS
  have hκf_pos : 0 < κ_f := mul_pos hk hlamf_pos
  have hh_pos : 0 < D.h := D.h_pos hS
  have hh_lo : (S.lamC / 2) / D.L ^ 12 ≤ D.h := by
    rw [D.hh_eq]; exact div_le_div_of_nonneg_right D.hlamf_lo (pow_nonneg hLpos.le 12)
  -- `S.zOf κ_f 0 > 0` ⇒ `S.Delta κ_f 0 < 0` and `κ_f < S.lamC`
  have hz_pos : 0 < S.zOf κ_f 0 := by
    by_contra hle; push Not at hle
    have hσ0 : S.sigma κ_f 0 ≤ 0 := by unfold Shear.sigma; nlinarith
    linarith
  have hΔf_neg : S.Delta κ_f 0 < 0 := by
    by_contra hnn; push Not at hnn
    have hno : ¬ ∃ z q Pv, S.IsCritical κ_f 0 z q Pv := by
      rintro ⟨z, q, Pv, hcr'⟩
      have h1 : S.Delta κ_f 0 * S.ip q q ≤ S.ip q (S.opD κ_f 0 q) := by
        have hblk := hS.blocks κ_f 0 hκf_pos le_rfl
        set hq := L2Eplus.ofL2 hcr'.q_L2
        have hq_ae : ((hq : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict (Icc S.P.lo S.P.hi)] q :=
          L2Eplus.coeFn_ofL2 hcr'.q_L2
        have hdn := delta_mul_le_inner_opDCLM hS hκf_pos le_rfl hq
        rw [add_zero, mul_one] at hdn
        have hip_q : ‖hq‖ ^ 2 = S.ip q q := by
          rw [← real_inner_self_eq_norm_sq, L2Eplus_inner_eq_ip hS]
          have hle := hS.strip.lo_lt_hi.le
          unfold Shear.ip; congr 1
          rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
            MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
          refine integral_congr_ae ?_; filter_upwards [hq_ae] with y hy; rw [hy]
        have hip_D : ⟪hq, opDCLM hS hκf_pos le_rfl hq⟫ = S.ip q (S.opD κ_f 0 q) := by
          rw [opDCLM_inner]
          have hle := hS.strip.lo_lt_hi.le
          unfold Shear.ip; congr 1
          rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
            MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
          refine integral_congr_ae ?_
          filter_upwards [hq_ae] with y hy
          have hG : S.Gev κ_f (fun y' => S.P.φ y' * (hq : ℝ → ℝ) y') y = S.Gev κ_f (fun y' => S.P.φ y' * q y') y := by
            unfold Shear.Gev
            rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
              MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
              ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
            refine integral_congr_ae ?_; filter_upwards [hq_ae] with y' hy'; rw [hy']
          unfold Shear.opD; rw [hy, hG]
        rwa [hip_q, hip_D] at hdn
      have hq_nn : 0 ≤ S.ip q q := by
        unfold Shear.ip
        exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hS.strip.lo_lt_hi.le fun y _ => mul_self_nonneg _)
      rw [hcr'.norm] at h1
      nlinarith
    have hz0 : S.zOf κ_f 0 = 0 := by unfold Shear.zOf; rw [dite_eq_right_of_eq_false (eq_false hno)]
    linarith
  have hκf_lt_lamC : κ_f < S.lamC := by
    have hcr := blocks_crossing hS 0 le_rfl
    have hlamC : S.lamC = S.kappaC 0 := rfl
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [← heq, hlamC, hcr.2.1] at hΔf_neg; exact lt_irrefl 0 hΔf_neg
    · have := hcr.2.2.2.2.2 κ_f (by linarith); linarith
  -- 1. Lower bound `κ_f ≥ c_κ * L^{-24} ≥ L^{-25}` and `k ≥ L^{-25}`
  have hκf_ge_c : c_κ / D.L ^ 24 ≤ κ_f := by
    rcases le_or_gt 1 κ_f with h1 | h1
    · calc c_κ / D.L ^ 24 ≤ 1 / 1 := div_le_div₀ zero_le_one (min_le_left _ _) zero_lt_one (one_le_pow₀ D.hL_ge)
        _ = 1 := div_one _
        _ ≤ κ_f := h1
    · have hzb := (hz_bds hκf_pos le_rfl hΔf_neg).2.2.2.1
      rw [add_zero, mul_one] at hzb
      have hsq : D.h ≤ 3 * C_z * √κ_f := by
        calc D.h ≤ κ_f * S.zOf κ_f 0 := hσ_ge
          _ ≤ κ_f * (C_z * ellRaw κ_f) := mul_le_mul_of_nonneg_left hzb hκf_pos.le
          _ = C_z * (κ_f * ellRaw κ_f) := by ring
          _ ≤ C_z * (3 * √κ_f) := mul_le_mul_of_nonneg_left ((mul_ellRaw_bounds hκf_pos).2 h1.le) hCz_pos.le
          _ = 3 * C_z * √κ_f := by ring
      have hsq2 : (S.lamC / (6 * C_z)) / D.L ^ 12 ≤ √κ_f := by
        have h1' : (S.lamC / 2) / D.L ^ 12 ≤ 3 * C_z * √κ_f := hh_lo.trans hsq
        calc (S.lamC / (6 * C_z)) / D.L ^ 12 = ((S.lamC / 2) / D.L ^ 12) / (3 * C_z) := by ring
          _ ≤ (3 * C_z * √κ_f) / (3 * C_z) := div_le_div_of_nonneg_right h1' (by positivity)
          _ = √κ_f := by field_simp [hCz_pos.ne']
      have hpow := pow_le_pow_left₀ (by positivity) hsq2 2
      rw [sq_sqrt hκf_pos.le, div_pow, ← pow_mul] at hpow
      calc c_κ / D.L ^ 24 ≤ (S.lamC / (6 * C_z)) ^ 2 / D.L ^ 24 :=
            div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
        _ ≤ κ_f := hpow
  have hL_pow25 : D.L ^ (-25 : ℝ) = (D.L ^ 25)⁻¹ := by
    rw [show (-25 : ℝ) = -((25 : ℕ) : ℝ) by norm_num, rpow_neg hLpos.le, rpow_natCast]
  have hκf_ge_25 : D.L ^ (-25 : ℝ) ≤ κ_f := by
    rw [hL_pow25]
    have h1 : 1 / c_κ ≤ D.L := by
      have : 1 / c_κ ≤ A_const := (le_max_left _ _).trans (le_max_left _ _)
      linarith
    have h2 : (D.L ^ 25)⁻¹ ≤ c_κ / D.L ^ 24 := by
      rw [inv_eq_one_div, div_le_div_iff₀ (pow_pos hLpos 25) (pow_pos hLpos 24)]
      have hcL : 1 ≤ c_κ * D.L := by rwa [div_le_iff₀ hcκ_pos, mul_comm] at h1
      calc 1 * D.L ^ 24 ≤ (c_κ * D.L) * D.L ^ 24 := mul_le_mul_of_nonneg_right hcL (by positivity)
        _ = c_κ * D.L ^ 25 := by ring
    exact h2.trans hκf_ge_c
  have hk_ge_25 : D.L ^ (-25 : ℝ) ≤ k := by
    rw [hL_pow25]
    have h1 : S.lamC / c_κ ≤ D.L := by
      have : S.lamC / c_κ ≤ A_const := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
      linarith
    have h2 : (D.L ^ 25)⁻¹ * D.lamf ≤ c_κ / D.L ^ 24 := by
      have hcL : D.lamf ≤ c_κ * D.L := by
        have h' : S.lamC ≤ c_κ * D.L := by rwa [div_le_iff₀ hcκ_pos, mul_comm] at h1
        linarith [D.hlamf_lt]
      calc (D.L ^ 25)⁻¹ * D.lamf ≤ (D.L ^ 25)⁻¹ * (c_κ * D.L) :=
            mul_le_mul_of_nonneg_left hcL (by positivity)
        _ = c_κ / D.L ^ 24 := by field_simp [hLpos.ne']
    have h3 : (D.L ^ 25)⁻¹ * D.lamf ≤ k * D.lamf := h2.trans hκf_ge_c
    exact le_of_mul_le_mul_right h3 hlamf_pos
  -- 2. Lower bound `-S.Delta κ_f 0 ≥ c_Δ / L^24 ≥ L^{-25}` via `crit_z_sq_le_opK_mul_neg_delta`!
  have hΔf_lo_c : c_Δ / D.L ^ 24 ≤ -S.Delta κ_f 0 := by
    have hz2 := crit_z_sq_le_opK_mul_neg_delta hS hκf_pos hΔf_neg
    have hK_bd : ‖opKCLM hS hκf_pos le_rfl‖ ≤ C_p * ellRaw κ_f := by
      simpa [add_zero, mul_one] using (hDK_bd hκf_pos le_rfl).2
    have hk2_ell : κ_f ^ 2 * ellRaw κ_f ≤ S.lamC * (S.lamC + 2) := by
      have h1 := (mul_ellRaw_bounds hκf_pos).1
      calc κ_f ^ 2 * ellRaw κ_f = κ_f * (κ_f * ellRaw κ_f) := by ring
        _ ≤ S.lamC * (κ_f + 2) := mul_le_mul hκf_lt_lamC.le h1 (mul_nonneg hκf_pos.le (ellRaw_pos _).le) hlc_pos.le
        _ ≤ S.lamC * (S.lamC + 2) := mul_le_mul_of_nonneg_left (by linarith) hlc_pos.le
    have hh2 : ((S.lamC / 2) / D.L ^ 12) ^ 2 ≤ (C_p * S.lamC * (S.lamC + 2)) * (-S.Delta κ_f 0) := by
      calc ((S.lamC / 2) / D.L ^ 12) ^ 2 ≤ D.h ^ 2 := pow_le_pow_left₀ (by positivity) hh_lo 2
        _ ≤ (κ_f * S.zOf κ_f 0) ^ 2 := pow_le_pow_left₀ hh_pos.le hσ_ge 2
        _ = κ_f ^ 2 * S.zOf κ_f 0 ^ 2 := by ring
        _ ≤ κ_f ^ 2 * (‖opKCLM hS hκf_pos le_rfl‖ * (-S.Delta κ_f 0)) := mul_le_mul_of_nonneg_left hz2 (sq_nonneg _)
        _ ≤ κ_f ^ 2 * ((C_p * ellRaw κ_f) * (-S.Delta κ_f 0)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK_bd (by linarith)) (sq_nonneg _)
        _ = C_p * (κ_f ^ 2 * ellRaw κ_f) * (-S.Delta κ_f 0) := by ring
        _ ≤ C_p * (S.lamC * (S.lamC + 2)) * (-S.Delta κ_f 0) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk2_ell hCp_pos.le) (by linarith)
        _ = (C_p * S.lamC * (S.lamC + 2)) * (-S.Delta κ_f 0) := by ring
    rw [div_pow, ← pow_mul] at hh2
    have hden_pos : 0 < C_p * S.lamC * (S.lamC + 2) := by positivity
    calc c_Δ / D.L ^ 24 ≤ ((S.lamC / 2) ^ 2 / (C_p * S.lamC * (S.lamC + 2))) / D.L ^ 24 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ((S.lamC / 2) ^ 2 / D.L ^ 24) / (C_p * S.lamC * (S.lamC + 2)) := by ring
      _ ≤ -S.Delta κ_f 0 := (div_le_iff₀' hden_pos).2 hh2
  have hΔf_le_25 : S.Delta κ_f 0 ≤ -(D.L ^ (-25 : ℝ)) := by
    have h1 : 1 / c_Δ ≤ D.L := by
      have : 1 / c_Δ ≤ A_const := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
      linarith
    have h2 : D.L ^ (-25 : ℝ) ≤ c_Δ / D.L ^ 24 := by
      rw [hL_pow25, inv_eq_one_div, div_le_div_iff₀ (pow_pos hLpos 25) (pow_pos hLpos 24)]
      have hcL : 1 ≤ c_Δ * D.L := by rwa [div_le_iff₀ hcΔ_pos, mul_comm] at h1
      calc 1 * D.L ^ 24 ≤ (c_Δ * D.L) * D.L ^ 24 := mul_le_mul_of_nonneg_right hcL (by positivity)
        _ = c_Δ * D.L ^ 25 := by ring
    linarith
  refine ⟨hκf_ge_25, hk_ge_25, hΔf_le_25, fun s hs => ?_⟩
  set κs := k * D.lam s
  set Bs := D.B s
  have hs_all : s ∈ Icc D.s₀ D.s_e := ⟨D.hs0_lt_sb.le.trans hs.1, hs.2⟩
  have hfr := D.hfreeze s hs
  have hBs_pos : 0 < Bs := D.hB_pos s hs_all
  have hκs_ge : κ_f ≤ κs := mul_le_mul_of_nonneg_left (D.hlam_ge s hs_all) hk.le
  have hκs_pos : 0 < κs := lt_of_lt_of_le hκf_pos hκs_ge
  -- `L^{C_fr} / Q ≤ 1` and `K_Δ * L^{C_fr} / Q ≤ L^{-25} / 2`
  have hQ_eq := D.hQ_eq
  have hQpos : 0 < D.Q := D.Q_pos
  have hfr_le1 : D.L ^ C_fr / D.Q ≤ 1 := by
    have h1 : D.L ^ (C_fr + 1) ≤ 1 * D.Q := by
      rw [hQ_eq]
      exact rpow_le_mul_Q zero_lt_one (((le_max_left _ _).trans (le_max_right _ _)).trans hL)
    have h2 : D.L ^ C_fr ≤ D.L ^ (C_fr + 1) := rpow_le_rpow_of_exponent_le D.hL_ge (by linarith)
    exact (div_le_one hQpos).2 (by linarith)
  have hKΔ_small : K_Δ * D.L * (D.L ^ C_fr / D.Q) ≤ D.L ^ (-25 : ℝ) / 2 := by
    have h1 : D.L ^ (C_fr + 50) ≤ (1 / (4 * K_Δ)) * D.Q := by
      rw [hQ_eq]
      exact rpow_le_mul_Q (by positivity) (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _) |>.trans hL)
    have h2 : K_Δ * D.L ^ (C_fr + 26) ≤ D.Q / 2 := by
      have hpow : D.L ^ (C_fr + 26) ≤ D.L ^ (C_fr + 50) := rpow_le_rpow_of_exponent_le D.hL_ge (by linarith)
      have h3 : K_Δ * D.L ^ (C_fr + 26) ≤ K_Δ * ((1 / (4 * K_Δ)) * D.Q) :=
        mul_le_mul_of_nonneg_left (hpow.trans h1) hKΔ_pos.le
      have h4 : K_Δ * ((1 / (4 * K_Δ)) * D.Q) = D.Q / 4 := by field_simp [hKΔ_pos.ne']
      linarith
    have hadd : D.L ^ (C_fr + 26) = D.L ^ C_fr * D.L * D.L ^ 25 := by
      rw [show C_fr + 26 = (C_fr + 1) + (25 : ℕ) by norm_num; ring,
        rpow_add hLpos, rpow_add hLpos, rpow_one, rpow_natCast]
    rw [hL_pow25, ← mul_div_assoc, div_le_div_iff₀ hQpos two_pos]
    have hinv : (D.L ^ 25)⁻¹ * D.Q = D.Q / D.L ^ 25 := by rw [inv_eq_one_div, one_div_mul_eq_div]
    rw [hinv, le_div_iff₀ (pow_pos hLpos 25)]
    calc K_Δ * D.L * D.L ^ C_fr * 2 * D.L ^ 25 = 2 * (K_Δ * (D.L ^ C_fr * D.L * D.L ^ 25)) := by ring
      _ = 2 * (K_Δ * D.L ^ (C_fr + 26)) := by rw [hadd]
      _ ≤ 2 * (D.Q / 2) := mul_le_mul_of_nonneg_left h2 zero_le_two
      _ = D.Q := by ring
  -- Bound `ellRaw (D.L ^ (-25 : ℝ)) ≤ 26 * D.L` and hence `ellRaw κ_f ≤ 26 * D.L`
  have hell_L25 : ellRaw (D.L ^ (-25 : ℝ)) ≤ 26 * D.L := by
    unfold ellRaw
    have h1 : 1 / D.L ^ (-25 : ℝ) = D.L ^ (25 : ℝ) := by
      rw [one_div, rpow_neg hLpos.le, inv_inv]
    rw [h1, Real.log_rpow hLpos, max_eq_left (mul_nonneg (by norm_num) (log_nonneg D.hL_ge))]
    have hlogL : log D.L ≤ D.L := (Real.log_le_sub_one_of_pos hLpos).trans (by linarith)
    linarith [D.hL_ge]
  have hell_κf : ellRaw κ_f ≤ 26 * D.L := by
    have h1 : ellRaw κ_f ≤ ellRaw (D.L ^ (-25 : ℝ)) := by
      unfold ellRaw
      have hpos : 0 < D.L ^ (-25 : ℝ) := rpow_pos_of_pos hLpos _
      have hlg : log (1 / κ_f) ≤ log (1 / D.L ^ (-25 : ℝ)) :=
        log_le_log (one_div_pos.2 hκf_pos) (one_div_le_one_div_of_le hpos hκf_ge_25)
      linarith [max_le_max_right (0 : ℝ) hlg]
    exact h1.trans hell_L25
  -- Segment bounds on `θ ∈ [0, 1]` from `(κs, Bs)` to `(κ_f, 0)`
  have hrel_κ : |κs - κ_f| / κ_f ≤ (2 / S.lamC) * (D.L ^ C_fr / D.Q) := by
    have heq : |κs - κ_f| / κ_f = |D.lam s - D.lamf| / D.lamf := by
      dsimp only [κs, κ_f]; rw [← mul_sub, abs_mul, abs_of_pos hk, mul_div_mul_left _ _ hk.ne']
    rw [heq]
    have hlam_diff : |D.lam s - D.lamf| ≤ D.L ^ C_fr / D.Q := by
      have h1 : 0 ≤ D.eta s * D.lam s := mul_nonneg (D.eta_pos hs_all).le (D.hlam_pos s hs_all).le
      linarith
    calc |D.lam s - D.lamf| / D.lamf ≤ (D.L ^ C_fr / D.Q) / (S.lamC / 2) :=
          div_le_div₀ (by positivity) hlam_diff (half_pos hlc_pos) D.hlamf_lo
      _ = (2 / S.lamC) * (D.L ^ C_fr / D.Q) := by ring
  have hBs_le : Bs ≤ D.L ^ C_fr / D.Q := by
    have h1 : 0 ≤ D.eta s * D.lam s := mul_nonneg (D.eta_pos hs_all).le (D.hlam_pos s hs_all).le
    have h2 : 0 ≤ |D.lam s - D.lamf| := abs_nonneg _
    linarith
  have hseg : ∀ θ ∈ Icc (0 : ℝ) 1,
      let κθ := (1 - θ) * κs + θ * κ_f
      let Bθ := (1 - θ) * Bs + θ * 0
      D.L ^ (-25 : ℝ) ≤ κθ ∧ 0 ≤ Bθ ∧ Bθ ≤ 1 ∧ S.Delta κθ Bθ ≤ -(D.L ^ (-25 : ℝ) / 2) := by
    intro θ hθ; dsimp only
    set κθ := (1 - θ) * κs + θ * κ_f
    set Bθ := (1 - θ) * Bs + θ * 0
    have hκθ_ge : κ_f ≤ κθ := by nlinarith [hθ.1, hθ.2]
    have hκθ_pos : 0 < κθ := lt_of_lt_of_le hκf_pos hκθ_ge
    have hBθ_nn : 0 ≤ Bθ := by nlinarith [hθ.1, hθ.2, hBs_pos.le]
    have hBθ_le_Bs : Bθ ≤ Bs := by nlinarith [hθ.1, hθ.2, hBs_pos.le]
    have hBθ_le1 : Bθ ≤ 1 := hBθ_le_Bs.trans (hBs_le.trans hfr_le1)
    have hΔ_diff : |S.Delta κθ Bθ - S.Delta κ_f 0| ≤ K_Δ * D.L * (D.L ^ C_fr / D.Q) := by
      have h1 := delta_sub_le_of_opDCLM hS hκθ_pos hBθ_nn hκf_pos le_rfl
      rw [add_zero, inv_one, one_smul] at h1
      have hsplit : (1 + Bθ)⁻¹ • opDCLM hS hκθ_pos hBθ_nn - opDCLM hS hκf_pos le_rfl =
          (1 + Bθ)⁻¹ • (opDCLM hS hκθ_pos hBθ_nn - opDCLM hS hκf_pos le_rfl) +
            ((1 + Bθ)⁻¹ - 1) • opDCLM hS hκf_pos le_rfl := by
        rw [smul_sub, sub_smul, one_smul]; abel
      have h1B_ge1 : 1 ≤ 1 + Bθ := by linarith
      have ha : ‖(1 + Bθ)⁻¹ • (opDCLM hS hκθ_pos hBθ_nn - opDCLM hS hκf_pos le_rfl)‖ ≤
          (‖opMultY hS‖ + C_op * (2 / S.lamC)) * (D.L ^ C_fr / D.Q) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith))]
        have hsub := hDsub hκf_pos hκθ_pos le_rfl hBθ_nn
        rw [sub_zero, abs_of_nonneg hBθ_nn, min_eq_left hκθ_ge] at hsub
        have hκθ_diff : |κθ - κ_f| / κ_f ≤ |κs - κ_f| / κ_f := by
          have heq : κθ - κ_f = (1 - θ) * (κs - κ_f) := by dsimp [κθ]; ring
          rw [heq, abs_mul, abs_of_nonneg (by linarith [hθ.2])]
          exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hθ.1])) hκf_pos.le
        have hinv : (1 + Bθ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1B_ge1
        calc (1 + Bθ)⁻¹ * ‖opDCLM hS hκθ_pos hBθ_nn - opDCLM hS hκf_pos le_rfl‖
            ≤ 1 * (Bθ * ‖opMultY hS‖ + C_op * |κθ - κ_f| / κ_f) :=
              mul_le_mul hinv hsub (norm_nonneg _) zero_le_one
          _ = Bθ * ‖opMultY hS‖ + C_op * (|κθ - κ_f| / κ_f) := by ring
          _ ≤ (D.L ^ C_fr / D.Q) * ‖opMultY hS‖ + C_op * ((2 / S.lamC) * (D.L ^ C_fr / D.Q)) :=
              add_le_add (mul_le_mul_of_nonneg_right (hBθ_le_Bs.trans hBs_le) (norm_nonneg _))
                (mul_le_mul_of_nonneg_left (hκθ_diff.trans hrel_κ) hCop_nn)
          _ = (‖opMultY hS‖ + C_op * (2 / S.lamC)) * (D.L ^ C_fr / D.Q) := by ring
      have hb : ‖((1 + Bθ)⁻¹ - 1) • opDCLM hS hκf_pos le_rfl‖ ≤
          (26 * C_p * D.L) * (D.L ^ C_fr / D.Q) := by
        rw [norm_smul, Real.norm_eq_abs]
        have hinv_sub : |(1 + Bθ)⁻¹ - 1| ≤ Bθ := by
          have heq : (1 + Bθ)⁻¹ - 1 = -(Bθ / (1 + Bθ)) := by field_simp [(by linarith : (0 : ℝ) < 1 + Bθ).ne']; ring
          rw [heq, abs_neg, abs_of_nonneg (by positivity)]
          exact div_le_self hBθ_nn h1B_ge1
        have hDn : ‖opDCLM hS hκf_pos le_rfl‖ ≤ 26 * C_p * D.L := by
          have h1' : ‖opDCLM hS hκf_pos le_rfl‖ ≤ C_p * ellRaw κ_f := by
            simpa [add_zero, mul_one] using (hDK_bd hκf_pos le_rfl).1
          calc ‖opDCLM hS hκf_pos le_rfl‖ ≤ C_p * ellRaw κ_f := h1'
            _ ≤ C_p * (26 * D.L) := mul_le_mul_of_nonneg_left hell_κf hCp_pos.le
            _ = 26 * C_p * D.L := by ring
        calc |(1 + Bθ)⁻¹ - 1| * ‖opDCLM hS hκf_pos le_rfl‖
            ≤ Bθ * (26 * C_p * D.L) := mul_le_mul hinv_sub hDn (norm_nonneg _) hBθ_nn
          _ ≤ (D.L ^ C_fr / D.Q) * (26 * C_p * D.L) :=
              mul_le_mul_of_nonneg_right (hBθ_le_Bs.trans hBs_le) (by positivity)
          _ = (26 * C_p * D.L) * (D.L ^ C_fr / D.Q) := by ring
      have ha' : (‖opMultY hS‖ + C_op * (2 / S.lamC)) * (D.L ^ C_fr / D.Q) ≤
          (‖opMultY hS‖ + C_op * (2 / S.lamC)) * D.L * (D.L ^ C_fr / D.Q) := by
        rw [mul_assoc (‖opMultY hS‖ + C_op * (2 / S.lamC)) D.L]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) D.hL_ge) (by positivity)
      calc |S.Delta κθ Bθ - S.Delta κ_f 0|
          ≤ ‖(1 + Bθ)⁻¹ • (opDCLM hS hκθ_pos hBθ_nn - opDCLM hS hκf_pos le_rfl) +
              ((1 + Bθ)⁻¹ - 1) • opDCLM hS hκf_pos le_rfl‖ := by rw [← hsplit]; exact h1
        _ ≤ (‖opMultY hS‖ + C_op * (2 / S.lamC)) * D.L * (D.L ^ C_fr / D.Q) +
              (26 * C_p * D.L) * (D.L ^ C_fr / D.Q) := (norm_add_le _ _).trans (add_le_add (ha.trans ha') hb)
        _ ≤ K_Δ * D.L * (D.L ^ C_fr / D.Q) := by
            have hK : ‖opMultY hS‖ + C_op * (2 / S.lamC) + 26 * C_p ≤ K_Δ := by dsimp [K_Δ]; linarith
            calc (‖opMultY hS‖ + C_op * (2 / S.lamC)) * D.L * (D.L ^ C_fr / D.Q) +
                  (26 * C_p * D.L) * (D.L ^ C_fr / D.Q)
                = (‖opMultY hS‖ + C_op * (2 / S.lamC) + 26 * C_p) * (D.L * (D.L ^ C_fr / D.Q)) := by ring
              _ ≤ K_Δ * (D.L * (D.L ^ C_fr / D.Q)) := mul_le_mul_of_nonneg_right hK (by positivity)
              _ = K_Δ * D.L * (D.L ^ C_fr / D.Q) := by ring
    exact ⟨hκf_ge_25.trans hκθ_ge, hBθ_nn, hBθ_le1, by linarith [(abs_le.1 hΔ_diff).2]⟩
  have hΔs_le : S.Delta κs Bs ≤ -(D.L ^ (-25 : ℝ)) / 2 := by
    have h0 := (hseg 0 (left_mem_Icc.2 zero_le_one)).2.2.2
    simp only [sub_zero, one_mul, zero_mul, add_zero] at h0; linarith
  -- Apply `crit_triple_lipschitz` with `κ_lo = L^{-25}`, `B_hi = 1`, `Δ_lo = L^{-25} / 2`!
  have hL25_pos : 0 < D.L ^ (-25 : ℝ) := rpow_pos_of_pos hLpos _
  have hL25_le1 : D.L ^ (-25 : ℝ) ≤ 1 := by
    rw [hL_pow25]; exact inv_le_one_of_one_le₀ (one_le_pow₀ D.hL_ge)
  have hlip_s := hlip (κ₁ := κs) (κ₂ := κ_f) (B₁ := Bs) (B₂ := 0)
    (κ_lo := D.L ^ (-25 : ℝ)) (B_hi := 1) (Δ_lo := D.L ^ (-25 : ℝ) / 2)
    hL25_pos hL25_le1 zero_le_one (half_pos hL25_pos) (by linarith) hseg
  rw [sub_zero, abs_of_pos hBs_pos] at hlip_s
  have hκs_sub_L25 : |κs - κ_f| / D.L ^ (-25 : ℝ) ≤ (2 / S.lamC) * S.lamC * D.L ^ (25 : ℝ) * (D.L ^ C_fr / D.Q) := by
    have h1 : |κs - κ_f| ≤ κ_f * ((2 / S.lamC) * (D.L ^ C_fr / D.Q)) := (div_le_iff₀ hκf_pos).1 hrel_κ |> fun h => by linarith
    have h2 : |κs - κ_f| ≤ S.lamC * ((2 / S.lamC) * (D.L ^ C_fr / D.Q)) :=
      h1.trans (mul_le_mul_of_nonneg_right hκf_lt_lamC.le (by positivity))
    have hdiv : |κs - κ_f| / D.L ^ (-25 : ℝ) = |κs - κ_f| * D.L ^ (25 : ℝ) := by
      rw [hL_pow25, div_inv_eq_mul, show D.L ^ (25 : ℝ) = D.L ^ (25 : ℕ) from rpow_natCast D.L 25]
    rw [hdiv]
    calc |κs - κ_f| * D.L ^ (25 : ℝ) ≤ S.lamC * ((2 / S.lamC) * (D.L ^ C_fr / D.Q)) * D.L ^ (25 : ℝ) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (2 / S.lamC) * S.lamC * D.L ^ (25 : ℝ) * (D.L ^ C_fr / D.Q) := by ring
  have hL_ge_A : 2000 * max C_lip 1 * (2 / S.lamC + 1) * (S.lamC + 10) * (C_z + 1) ≤ D.L := by
    have h1 : 2000 * max C_lip 1 * (2 / S.lamC + 1) * (S.lamC + 10) * (C_z + 1) ≤ A_const :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    linarith
  have hlip_bd : |S.zOf κs Bs - S.zOf κ_f 0| +
      ‖qOfL2 hS κs Bs - qOfL2 hS κ_f 0‖ +
      ‖pOfL2 hS κs Bs - pOfL2 hS κ_f 0‖ ≤ D.L ^ (C_fr + 160) / D.Q := by
    have hden_eq : (1 + 1 : ℝ) ^ 2 * ellRaw (D.L ^ (-25 : ℝ)) /
        ((D.L ^ (-25 : ℝ)) ^ 3 * (D.L ^ (-25 : ℝ) / 2) ^ 2) =
        16 * ellRaw (D.L ^ (-25 : ℝ)) * D.L ^ (125 : ℝ) := by
      rw [hL_pow25, show D.L ^ (125 : ℝ) = D.L ^ (125 : ℕ) from rpow_natCast D.L 125]
      have hpow : ((D.L ^ 25)⁻¹) ^ 3 * ((D.L ^ 25)⁻¹ / 2) ^ 2 = (4 * D.L ^ 125)⁻¹ := by
        field_simp [hLpos.ne']; ring
      rw [hpow, div_inv_eq_mul]; ring
    have hfac1 : C_lip * ((1 + 1 : ℝ) ^ 2 * ellRaw (D.L ^ (-25 : ℝ)) /
        ((D.L ^ (-25 : ℝ)) ^ 3 * (D.L ^ (-25 : ℝ) / 2) ^ 2)) ≤
        416 * C_lip * D.L ^ (126 : ℝ) := by
      rw [hden_eq]
      have hadd : D.L ^ (126 : ℝ) = D.L * D.L ^ (125 : ℝ) := by
        rw [show (126 : ℝ) = 1 + 125 by norm_num, rpow_add hLpos, rpow_one]
      rw [hadd]
      calc C_lip * (16 * ellRaw (D.L ^ (-25 : ℝ)) * D.L ^ (125 : ℝ))
          ≤ C_lip * (16 * (26 * D.L) * D.L ^ (125 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hell_L25 (by norm_num)) (by positivity)) hClip_pos.le
        _ = 416 * C_lip * (D.L * D.L ^ (125 : ℝ)) := by ring
    have hfac2 : |κs - κ_f| / D.L ^ (-25 : ℝ) + Bs ≤ 3 * D.L ^ (25 : ℝ) * (D.L ^ C_fr / D.Q) := by
      have h2s : (2 / S.lamC) * S.lamC = 2 := by field_simp [hlc_pos.ne']
      rw [h2s] at hκs_sub_L25
      have h1 : Bs ≤ 1 * D.L ^ (25 : ℝ) * (D.L ^ C_fr / D.Q) := by
        rw [one_mul]; exact hBs_le.trans (le_mul_of_one_le_left (by positivity) (one_le_rpow D.hL_ge (by norm_num)))
      linarith
    have hcoef : 416 * C_lip * 3 ≤ D.L := by
      have h1 : 416 * C_lip * 3 ≤ 2000 * max C_lip 1 * (2 / S.lamC + 1) * (S.lamC + 10) * (C_z + 1) := by
        have ha : (1 : ℝ) ≤ 2 / S.lamC + 1 := by linarith [div_pos two_pos hlc_pos]
        have hb : (1 : ℝ) ≤ S.lamC + 10 := by linarith
        have hc : (1 : ℝ) ≤ C_z + 1 := by linarith
        have habc : 1 ≤ (2 / S.lamC + 1) * (S.lamC + 10) * (C_z + 1) :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) hc
        have h1' : 2000 * C_lip ≤ 2000 * max C_lip 1 := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
        have h2' : 2000 * max C_lip 1 ≤ 2000 * max C_lip 1 * ((2 / S.lamC + 1) * (S.lamC + 10) * (C_z + 1)) :=
          le_mul_of_one_le_right (by positivity) habc
        linarith
      exact h1.trans hL_ge_A
    calc |S.zOf κs Bs - S.zOf κ_f 0| +
          ‖qOfL2 hS κs Bs - qOfL2 hS κ_f 0‖ +
          ‖pOfL2 hS κs Bs - pOfL2 hS κ_f 0‖
        ≤ (416 * C_lip * D.L ^ (126 : ℝ)) * (3 * D.L ^ (25 : ℝ) * (D.L ^ C_fr / D.Q)) :=
          hlip_s.trans (mul_le_mul hfac1 hfac2 (add_nonneg (div_nonneg (abs_nonneg _) hL25_pos.le) hBs_pos.le) (by positivity))
      _ = (416 * C_lip * 3) * (D.L ^ (126 : ℝ) * D.L ^ (25 : ℝ) * D.L ^ C_fr) / D.Q := by ring
      _ ≤ D.L * (D.L ^ (126 : ℝ) * D.L ^ (25 : ℝ) * D.L ^ C_fr) / D.Q :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) D.Q_pos.le
      _ = D.L ^ (C_fr + 152) / D.Q := by
          congr 1
          rw [show C_fr + 152 = 1 + 126 + 25 + C_fr by ring,
            rpow_add hLpos, rpow_add hLpos, rpow_add hLpos, rpow_one]; ring
      _ ≤ D.L ^ (C_fr + 160) / D.Q :=
          div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le D.hL_ge (by linarith)) D.Q_pos.le
  have hlip_final : |S.zOf κs Bs - S.zOf κ_f 0| +
      ‖qOfL2 hS κs Bs - qOfL2 hS κ_f 0‖ +
      ‖pOfL2 hS κs Bs - pOfL2 hS κ_f 0‖ ≤ D.L ^ C_last / D.Q :=
    hlip_bd.trans (div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le D.hL_ge (by dsimp [C_last]; linarith)) D.Q_pos.le)
  -- Sigma difference `|κs * z(κs, Bs) - κ_f * z(κ_f, 0)| ≤ L^{C_last} / Q`
  have hσ_diff : |κs * S.zOf κs Bs - S.sigma κ_f 0| ≤ D.L ^ C_last / D.Q := by
    unfold Shear.sigma
    have hsplit : κs * S.zOf κs Bs - κ_f * S.zOf κ_f 0 =
        κs * (S.zOf κs Bs - S.zOf κ_f 0) + (κs - κ_f) * S.zOf κ_f 0 := by ring
    rw [hsplit]
    have hκs_le : κs ≤ S.lamC + 2 := by
      have h1 : |κs - κ_f| ≤ κ_f * ((2 / S.lamC) * (D.L ^ C_fr / D.Q)) := (div_le_iff₀ hκf_pos).1 hrel_κ |> fun h => by linarith
      have h2 : κ_f * ((2 / S.lamC) * (D.L ^ C_fr / D.Q)) ≤ 2 := by
        calc κ_f * ((2 / S.lamC) * (D.L ^ C_fr / D.Q)) ≤ S.lamC * ((2 / S.lamC) * 1) :=
              mul_le_mul hκf_lt_lamC.le (mul_le_mul_of_nonneg_left hfr_le1 (by positivity)) (by positivity) hlc_pos.le
          _ = 2 := by field_simp [hlc_pos.ne']
      linarith [(abs_le.1 (h1.trans h2)).2]
    have hzf_le : S.zOf κ_f 0 ≤ 26 * C_z * D.L := by
      have h1 := (hz_bds hκf_pos le_rfl hΔf_neg).2.2.2.1
      rw [add_zero, mul_one] at h1
      calc S.zOf κ_f 0 ≤ C_z * ellRaw κ_f := h1
        _ ≤ C_z * (26 * D.L) := mul_le_mul_of_nonneg_left hell_κf hCz_pos.le
        _ = 26 * C_z * D.L := by ring
    have hzf_nn : 0 ≤ S.zOf κ_f 0 := hz_pos.le
    have hz_diff : |S.zOf κs Bs - S.zOf κ_f 0| ≤ D.L ^ (C_fr + 160) / D.Q := by
      linarith [norm_nonneg (qOfL2 hS κs Bs - qOfL2 hS κ_f 0), norm_nonneg (pOfL2 hS κs Bs - pOfL2 hS κ_f 0)]
    have hκ_diff : |κs - κ_f| ≤ 2 * (D.L ^ C_fr / D.Q) := by
      have h1 : |κs - κ_f| ≤ κ_f * ((2 / S.lamC) * (D.L ^ C_fr / D.Q)) := (div_le_iff₀ hκf_pos).1 hrel_κ |> fun h => by linarith
      calc |κs - κ_f| ≤ S.lamC * ((2 / S.lamC) * (D.L ^ C_fr / D.Q)) :=
            h1.trans (mul_le_mul_of_nonneg_right hκf_lt_lamC.le (by positivity))
        _ = 2 * (D.L ^ C_fr / D.Q) := by field_simp [hlc_pos.ne']
    have ha : |κs * (S.zOf κs Bs - S.zOf κ_f 0)| ≤ (S.lamC + 2) * D.L ^ (C_fr + 160) / D.Q := by
      rw [abs_mul, abs_of_pos hκs_pos, mul_div_assoc]
      exact mul_le_mul hκs_le hz_diff (abs_nonneg _) (by positivity)
    have hb : |(κs - κ_f) * S.zOf κ_f 0| ≤ (52 * C_z * D.L) * (D.L ^ C_fr / D.Q) := by
      rw [abs_mul, abs_of_nonneg hzf_nn]
      calc |κs - κ_f| * S.zOf κ_f 0 ≤ (2 * (D.L ^ C_fr / D.Q)) * (26 * C_z * D.L) :=
            mul_le_mul hκ_diff hzf_le hzf_nn (by positivity)
        _ = (52 * C_z * D.L) * (D.L ^ C_fr / D.Q) := by ring
    have hcoef_sum : (S.lamC + 2) + 52 * C_z ≤ D.L := by
      have h1 : S.lamC + 52 * C_z + 10 ≤ A_const :=
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
      linarith
    have hL160_ge : D.L * D.L ^ C_fr ≤ D.L ^ (C_fr + 160) := by
      rw [show D.L * D.L ^ C_fr = D.L ^ (C_fr + 1) by rw [rpow_add hLpos, rpow_one, mul_comm]]
      exact rpow_le_rpow_of_exponent_le D.hL_ge (by linarith)
    have hb' : |(κs - κ_f) * S.zOf κ_f 0| ≤ (52 * C_z) * D.L ^ (C_fr + 160) / D.Q := by
      calc |(κs - κ_f) * S.zOf κ_f 0| ≤ (52 * C_z * D.L) * (D.L ^ C_fr / D.Q) := hb
        _ = (52 * C_z) * (D.L * D.L ^ C_fr) / D.Q := by ring
        _ ≤ (52 * C_z) * D.L ^ (C_fr + 160) / D.Q :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL160_ge (by positivity)) D.Q_pos.le
    calc |κs * (S.zOf κs Bs - S.zOf κ_f 0) + (κs - κ_f) * S.zOf κ_f 0|
        ≤ |κs * (S.zOf κs Bs - S.zOf κ_f 0)| + |(κs - κ_f) * S.zOf κ_f 0| := abs_add_le _ _
      _ ≤ (S.lamC + 2) * D.L ^ (C_fr + 160) / D.Q + (52 * C_z) * D.L ^ (C_fr + 160) / D.Q := add_le_add ha hb'
      _ = ((S.lamC + 2) + 52 * C_z) * D.L ^ (C_fr + 160) / D.Q := by ring
      _ ≤ D.L * D.L ^ (C_fr + 160) / D.Q :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef_sum (by positivity)) D.Q_pos.le
      _ = D.L ^ (C_fr + 161) / D.Q := by
          congr 1
          calc D.L * D.L ^ (C_fr + 160) = D.L ^ (1 : ℝ) * D.L ^ (C_fr + 160) := by rw [rpow_one]
            _ = D.L ^ (1 + (C_fr + 160)) := (rpow_add hLpos _ _).symm
            _ = D.L ^ (C_fr + 161) := by congr 1; ring
      _ ≤ D.L ^ C_last / D.Q :=
          div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le D.hL_ge (by dsimp [C_last]; linarith)) D.Q_pos.le
  -- Eta / min 1 |Δ| bound: `D.eta s / min 1 |Δ(κs, Bs)| ≤ L^{C_last} / Q`
  have heta_bd_s : D.eta s / min 1 |S.Delta κs Bs| ≤ D.L ^ C_last / D.Q := by
    have heta_le : D.eta s ≤ (2 / S.lamC) * (D.L ^ C_fr / D.Q) := by
      have h1 : D.eta s * D.lam s ≤ D.L ^ C_fr / D.Q := by
        have ha : 0 ≤ |D.lam s - D.lamf| := abs_nonneg _
        linarith
      have h2 : D.eta s * (S.lamC / 2) ≤ D.eta s * D.lam s :=
        mul_le_mul_of_nonneg_left (D.hlamf_lo.trans (D.hlam_ge s hs_all)) (D.eta_pos hs_all).le
      calc D.eta s = (D.eta s * (S.lamC / 2)) / (S.lamC / 2) := by field_simp [hlc_pos.ne']
        _ ≤ (D.L ^ C_fr / D.Q) / (S.lamC / 2) := div_le_div_of_nonneg_right (h2.trans h1) (half_pos hlc_pos).le
        _ = (2 / S.lamC) * (D.L ^ C_fr / D.Q) := by ring
    have hΔ_min : D.L ^ (-25 : ℝ) / 2 ≤ min 1 |S.Delta κs Bs| := by
      refine le_min (by linarith) ?_
      rw [abs_of_neg (lt_of_le_of_lt hΔs_le (by linarith))]
      linarith
    have hcoef_eta : 4 / S.lamC ≤ D.L := by
      have h1 : 8 / S.lamC + 2 ≤ A_const :=
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
      have h48 : 4 / S.lamC ≤ 8 / S.lamC := div_le_div_of_nonneg_right (by norm_num) hlc_pos.le
      linarith
    calc D.eta s / min 1 |S.Delta κs Bs|
        ≤ ((2 / S.lamC) * (D.L ^ C_fr / D.Q)) / (D.L ^ (-25 : ℝ) / 2) :=
          div_le_div₀ (by positivity) heta_le (half_pos hL25_pos) hΔ_min
      _ = (4 / S.lamC) * (D.L ^ C_fr * D.L ^ (25 : ℝ)) / D.Q := by
          rw [hL_pow25, show D.L ^ (25 : ℝ) = D.L ^ (25 : ℕ) from rpow_natCast D.L 25]
          field_simp [hLpos.ne', hQpos.ne']; ring
      _ ≤ D.L * (D.L ^ C_fr * D.L ^ (25 : ℝ)) / D.Q :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef_eta (by positivity)) D.Q_pos.le
      _ = D.L ^ (C_fr + 26) / D.Q := by
          congr 1; rw [show C_fr + 26 = 1 + C_fr + 25 by ring, rpow_add hLpos, rpow_add hLpos, rpow_one]; ring
      _ ≤ D.L ^ C_last / D.Q :=
          div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le D.hL_ge (by dsimp [C_last]; linarith)) D.Q_pos.le
  exact ⟨hΔs_le, hlip_final, hσ_diff, heta_bd_s⟩

/-! ### Part 4: Global/subinterval pair ODE helpers & stable-region norm recovery -/

/-- Solve the pair ODE `v' = A_M v + g` globally on `Icc s_a s_b` anchored at `t₀ ∈ Icc s_a s_b`
with value `v₀`, returning a function `ℝ → L2Eplus × L2Eplus` satisfying `HasDerivWithinAt` on `Icc s_a s_b`,
the mild equation on ANY subinterval `[s₁, s₂] ⊆ [s_a, s_b]` anchored at ANY `s_star ∈ Icc s₁ s₂`,
and uniqueness! -/
lemma pair_ode_solve_global {S : Shear} {c C s_a s_b cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_a s_b cr Cr) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc s_a s_b)
    {g : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi} (hg : ContinuousOn g (Icc s_a s_b))
    (v₀ : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) :
    ∃ v : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi,
      ContinuousOn v (Icc s_a s_b) ∧
      v t₀ = v₀ ∧
      (∀ t ∈ Icc s_a s_b, HasDerivWithinAt v
        (pairOp (M.κ t) (opDExt hS M t) (opKExt hS M t) (v t) + g t) (Icc s_a s_b) t) ∧
      (∀ w : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi,
        w t₀ = v₀ →
        (∀ t ∈ Icc s_a s_b, HasDerivWithinAt w
          (pairOp (M.κ t) (opDExt hS M t) (opKExt hS M t) (w t) + g t) (Icc s_a s_b) t) →
        ∀ t ∈ Icc s_a s_b, w t = v t) := by
  let I := Icc s_a s_b
  let Aop := fun τ => pairOp (M.κ τ) (opDExt hS M τ) (opKExt hS M τ)
  have hA_cont : ContinuousOn Aop I := continuousOn_pairOpExt hS M
  obtain ⟨M_A, hMA⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont
  obtain ⟨M_g, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  obtain ⟨y, hy_eq, hy_uniq⟩ := linear_banach_ode_exists_unique M.hab.le ht₀
    (le_max_right M_A 0) (le_max_right M_g 0) Aop g
    (hA_cont.aestronglyMeasurable measurableSet_Icc) (hg.aestronglyMeasurable measurableSet_Icc)
    (fun τ hτ => (hMA τ hτ).trans (le_max_left _ _))
    (fun τ hτ => (hMg τ hτ).trans (le_max_left _ _)) v₀
  let v : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi := fun t => y (Set.projIcc s_a s_b M.hab.le t)
  have hv0 : v t₀ = v₀ := by
    dsimp only [v]; rw [Set.projIcc_of_mem M.hab.le ht₀]
    have h := hy_eq ⟨t₀, ht₀⟩
    simpa [intervalIntegral.integral_same] using h
  have hy_eq' : ∀ t : Icc s_a s_b, y t = y ⟨t₀, ht₀⟩ +
      ∫ τ in t₀..(t : ℝ), (Aop τ (y (Set.projIcc s_a s_b M.hab.le τ)) + g τ) := fun t => by
    have h0 : y ⟨t₀, ht₀⟩ = v₀ := by simpa [v, Set.projIcc_of_mem M.hab.le ht₀] using hv0
    rw [h0]; exact hy_eq t
  have hv_d := linear_banach_ode_hasDerivWithinAt M.hab.le ht₀ Aop g hA_cont hg y hy_eq'
  have hv_cont : ContinuousOn v I := fun t ht => (hv_d t ht).continuousWithinAt
  refine ⟨v, hv_cont, hv0, fun t ht => ?_, fun w hw0 hw_d t ht => ?_⟩
  · simpa only [v, Set.projIcc_of_mem M.hab.le ht] using hv_d t ht
  · -- Uniqueness via `linear_banach_ode_exists_unique` (`hy_uniq`)
    have hw_cont : ContinuousOn w I := fun τ hτ => (hw_d τ hτ).continuousWithinAt
    let wC : C(Icc s_a s_b, L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) :=
      ⟨fun τ => w τ.1, hw_cont.comp_continuous continuous_subtypeVal fun τ => τ.2⟩
    have hw_mild : ∀ τ : Icc s_a s_b, wC τ = v₀ +
        ∫ σ in t₀..(τ : ℝ), (Aop σ (wC (Set.projIcc s_a s_b M.hab.le σ)) + g σ) := by
      intro τ
      have hsub_int : ∀ a' b' : ℝ, a' ∈ I → b' ∈ I → a' ≤ b' →
          w b' - w a' = ∫ σ in a'..b', (Aop σ (w σ) + g σ) := fun a' b' ha' hb' hle => by
        have hsub : Icc a' b' ⊆ I := Icc_subset_Icc ha'.1 hb'.2
        have hrhs_c : ContinuousOn (fun σ => Aop σ (w σ) + g σ) (Icc a' b') :=
          ((hA_cont.mono hsub).clm_apply (hw_cont.mono hsub)).add (hg.mono hsub)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
          (hw_cont.mono hsub)
          (fun σ hσ => ((hw_d σ (hsub (Ioo_subset_Icc_self hσ))).mono hsub).hasDerivAt (Icc_mem_nhds hσ.1 hσ.2))
          (hrhs_c.intervalIntegrable_of_Icc (μ := volume) hle)
        exact hftc.symm
      have hcongr : ∫ σ in t₀..(τ : ℝ), (Aop σ (wC (Set.projIcc s_a s_b M.hab.le σ)) + g σ) =
          ∫ σ in t₀..(τ : ℝ), (Aop σ (w σ) + g σ) :=
        intervalIntegral.integral_congr fun σ hσ => by
          have hσI : σ ∈ I := by
            rw [uIcc] at hσ; exact ⟨le_trans (le_min ht₀.1 τ.2.1) hσ.1, le_trans hσ.2 (max_le ht₀.2 τ.2.2)⟩
          rw [Set.projIcc_of_mem M.hab.le hσI]; rfl
      rw [hcongr]
      rcases le_total t₀ τ.1 with hle | hle
      · have h := hsub_int t₀ τ.1 ht₀ τ.2 hle; rw [hw0] at h
        change w τ.1 = v₀ + ∫ σ in t₀..(τ : ℝ), (Aop σ (w σ) + g σ); rw [← h]; abel
      · have h := hsub_int τ.1 t₀ τ.2 ht₀ hle; rw [hw0] at h
        rw [intervalIntegral.integral_symm]; change w τ.1 = v₀ + -∫ σ in (τ : ℝ)..t₀, (Aop σ (w σ) + g σ)
        rw [← h]; abel
    have hweq : wC = y := hy_uniq wC hw_mild
    have h1 : w t = y ⟨t, ht⟩ := congrArg (fun f : C(Icc s_a s_b, _) => f ⟨t, ht⟩) hweq
    simpa only [v, Set.projIcc_of_mem M.hab.le ht] using h1

/-- Restriction of a `HasDerivWithinAt` solution on `[s_a, s_b]` to any subinterval `[s₁, s₂] ⊆ [s_a, s_b]`
with matching `SmoothMode` coefficients, producing the exact mild-solution form expected by
`pair_direct_bound`, `pair_stable_forward_bound`, `pair_stable_twosided_bound`, and `pair_crossing_bound`. -/
lemma pair_restrict_mild {S : Shear} {c C s_a s_b s₁ s₂ cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_a s_b cr Cr) (M₁ : SmoothMode s₁ s₂ cr Cr)
    (hs1 : s_a ≤ s₁) (hs2 : s₂ ≤ s_b)
    (hκ_eq : ∀ t ∈ Icc s₁ s₂, M₁.κ t = M.κ t) (hB_eq : ∀ t ∈ Icc s₁ s₂, M₁.B t = M.B t)
    {v g : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi}
    (hg : ContinuousOn g (Icc s_a s_b))
    (hv_d : ∀ t ∈ Icc s_a s_b, HasDerivWithinAt v
      (pairOp (M.κ t) (opDExt hS M t) (opKExt hS M t) (v t) + g t) (Icc s_a s_b) t)
    {s_star : ℝ} (hss : s_star ∈ Icc s₁ s₂) :
    ∃ ef : C(Icc s₁ s₂, L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi),
      (∀ t : Icc s₁ s₂, ef t = v t.1) ∧
      ∀ t : Icc s₁ s₂,
        ef t = ef ⟨s_star, hss⟩ + ∫ τ in s_star..(t : ℝ),
          (pairOp (M₁.κ τ) (opDExt hS M₁ τ) (opKExt hS M₁ τ) (ef (Set.projIcc s₁ s₂ M₁.hab.le τ)) + g τ) := by
  have hsub : Icc s₁ s₂ ⊆ Icc s_a s_b := Icc_subset_Icc hs1 hs2
  have hv_cont : ContinuousOn v (Icc s₁ s₂) := fun t ht => (hv_d t (hsub ht)).continuousWithinAt.mono hsub
  let ef : C(Icc s₁ s₂, L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) :=
    ⟨fun t => v t.1, hv_cont.comp_continuous continuous_subtypeVal fun t => t.2⟩
  refine ⟨ef, fun _ => rfl, fun t => ?_⟩
  have hA_eq : ∀ τ ∈ Icc s₁ s₂,
      pairOp (M₁.κ τ) (opDExt hS M₁ τ) (opKExt hS M₁ τ) =
      pairOp (M.κ τ) (opDExt hS M τ) (opKExt hS M τ) := fun τ hτ => by
    have hD1 : opDExt hS M₁ τ = opDCLM hS (M₁.κ_pos τ hτ) (M₁.B_pos τ hτ).le := opDExt_eq hS M₁ hτ
    have hK1 : opKExt hS M₁ τ = opKCLM hS (M₁.κ_pos τ hτ) (M₁.B_pos τ hτ).le := opKExt_eq hS M₁ hτ
    have hD0 : opDExt hS M τ = opDCLM hS (M.κ_pos τ (hsub hτ)) (M.B_pos τ (hsub hτ)).le := opDExt_eq hS M (hsub hτ)
    have hK0 : opKExt hS M τ = opKCLM hS (M.κ_pos τ (hsub hτ)) (M.B_pos τ (hsub hτ)).le := opKExt_eq hS M (hsub hτ)
    rw [hD1, hK1, hD0, hK0]
    simp only [hκ_eq τ hτ, hB_eq τ hτ]
  have hA0_cont : ContinuousOn (fun τ => pairOp (M.κ τ) (opDExt hS M τ) (opKExt hS M τ)) (Icc s₁ s₂) :=
    (continuousOn_pairOpExt hS M).mono hsub
  have hftc : ∀ a' b' : ℝ, a' ∈ Icc s₁ s₂ → b' ∈ Icc s₁ s₂ → a' ≤ b' →
      v b' - v a' = ∫ τ in a'..b', (pairOp (M.κ τ) (opDExt hS M τ) (opKExt hS M τ) (v τ) + g τ) :=
    fun a' b' ha' hb' hle => by
      have hsub' : Icc a' b' ⊆ Icc s₁ s₂ := Icc_subset_Icc ha'.1 hb'.2
      have hrhs_c : ContinuousOn (fun τ => pairOp (M.κ τ) (opDExt hS M τ) (opKExt hS M τ) (v τ) + g τ) (Icc a' b') :=
        ((hA0_cont.mono hsub').clm_apply (hv_cont.mono hsub')).add (hg.mono (hsub'.trans hsub))
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle (hv_cont.mono hsub')
        (fun τ hτ => ((hv_d τ (hsub (hsub' (Ioo_subset_Icc_self hτ)))).mono (hsub'.trans hsub)).hasDerivAt
          (Icc_mem_nhds hτ.1 hτ.2))
        (hrhs_c.intervalIntegrable_of_Icc (μ := volume) hle)).symm
  have hcongr : ∫ τ in s_star..(t : ℝ),
      (pairOp (M₁.κ τ) (opDExt hS M₁ τ) (opKExt hS M₁ τ) (ef (Set.projIcc s₁ s₂ M₁.hab.le τ)) + g τ) =
      ∫ τ in s_star..(t : ℝ), (pairOp (M.κ τ) (opDExt hS M τ) (opKExt hS M τ) (v τ) + g τ) :=
    intervalIntegral.integral_congr fun τ hτ => by
      rw [uIcc] at hτ
      have hτI : τ ∈ Icc s₁ s₂ := ⟨(le_min hss.1 t.2.1).trans hτ.1, hτ.2.trans (max_le hss.2 t.2.2)⟩
      rw [Set.projIcc_of_mem M₁.hab.le hτI, hA_eq τ hτI]; rfl
  rw [hcongr]
  rcases le_total s_star t.1 with hle | hle
  · have h := hftc s_star t.1 hss t.2 hle; change v t.1 = v s_star + _; rw [← h]; abel
  · have h := hftc t.1 s_star t.2 hss hle
    rw [intervalIntegral.integral_symm]; change v t.1 = v s_star + -_; rw [← h]; abel

/-- Convert the stable energy `En(s) = ⟪e, D e⟫ + ⟪f, K f⟫` to and from `‖(e, f)‖` when `S.Delta κ B ≥ δ_lo > 0`. -/
lemma stable_energy_norm_equiv {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ C_p : ℝ, 0 < C_p ∧
      ∀ {κ B δ_lo : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B), 0 < δ_lo → δ_lo ≤ S.Delta κ B →
        ∀ v : L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi,
          let En := ⟪v.1, opDCLM hS hκ hB v.1⟫ + ⟪v.2, opKCLM hS hκ hB v.2⟫
          min δ_lo (c * min 1 κ ^ 2) * (1 + B) * ‖v‖ ^ 2 ≤ En ∧
          En ≤ 2 * C_p * (1 + B) * ellRaw κ * ‖v‖ ^ 2 := by
  obtain ⟨C_p, hCp_pos, hDK⟩ := opDK_opNorm_le_blocks hS
  refine ⟨C_p, hCp_pos, fun {κ B δ_lo} hκ hB hδ hΔ v => ?_⟩
  dsimp only
  have h1B : 0 < 1 + B := by linarith
  have hD_lo : δ_lo * (1 + B) * ‖v.1‖ ^ 2 ≤ ⟪v.1, opDCLM hS hκ hB v.1⟫ := by
    have h1 := delta_mul_le_inner_opDCLM hS hκ hB v.1
    have h2 : δ_lo * (1 + B) * ‖v.1‖ ^ 2 ≤ (1 + B) * S.Delta κ B * ‖v.1‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ h1B.le) (sq_nonneg ‖v.1‖)
      linarith
    linarith
  have hK_lo : c * min 1 κ ^ 2 * (1 + B) * ‖v.2‖ ^ 2 ≤ ⟪v.2, opKCLM hS hκ hB v.2⟫ := by
    have h1 := (opKCLM_blocks_hilbert hS hκ hB v.2).1
    rw [le_div_iff₀ h1B] at h1
    have hvt_ge : min 1 κ ^ 2 ≤ vartheta κ B := by
      unfold vartheta
      refine le_min (pow_le_one₀ (le_min zero_le_one hκ.le) (min_le_left _ _)) ?_
      have hell1 : 1 ≤ ell κ := by unfold ell; linarith [le_max_right (log (1 / κ)) 0]
      have hmin_sq : min 1 κ ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (le_min zero_le_one hκ.le) (min_le_right _ _) 2
      have hmul : κ ^ 2 ≤ κ ^ 2 * ell κ := le_mul_of_one_le_right (sq_nonneg _) hell1
      linarith
    have hvt_le1 : vartheta κ B ≤ 1 := min_le_left _ _
    have hcs : ⟪uVec hS, v.2⟫ ^ 2 ≤ ‖v.2‖ ^ 2 := by
      have ha : |⟪uVec hS, v.2⟫| ≤ ‖v.2‖ := by
        calc |⟪uVec hS, v.2⟫| ≤ ‖uVec hS‖ * ‖v.2‖ := abs_real_inner_le_norm _ _
          _ = ‖v.2‖ := by rw [uVec_norm hS, one_mul]
      have := pow_le_pow_left₀ (abs_nonneg _) ha 2; rwa [sq_abs] at this
    have h2 : min 1 κ ^ 2 * ‖v.2‖ ^ 2 ≤ vartheta κ B * ⟪uVec hS, v.2⟫ ^ 2 + (‖v.2‖ ^ 2 - ⟪uVec hS, v.2⟫ ^ 2) := by
      have ha : vartheta κ B * ‖v.2‖ ^ 2 ≤ vartheta κ B * ⟪uVec hS, v.2⟫ ^ 2 + (‖v.2‖ ^ 2 - ⟪uVec hS, v.2⟫ ^ 2) := by
        have := mul_nonneg (show 0 ≤ 1 - vartheta κ B by linarith) (show 0 ≤ ‖v.2‖ ^ 2 - ⟪uVec hS, v.2⟫ ^ 2 by linarith)
        nlinarith
      exact (mul_le_mul_of_nonneg_right hvt_ge (sq_nonneg _)).trans ha
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hS.c_pos.le) h1B.le
    linarith
  have hmin_nn : 0 ≤ min δ_lo (c * min 1 κ ^ 2) :=
    le_min hδ.le (mul_nonneg hS.c_pos.le (sq_nonneg _))
  have hnorm_sq : ‖v‖ ^ 2 ≤ ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 := by
    change (max ‖v.1‖ ‖v.2‖) ^ 2 ≤ _
    rcases le_total ‖v.1‖ ‖v.2‖ with h | h
    · rw [max_eq_right h]; linarith [sq_nonneg ‖v.1‖]
    · rw [max_eq_left h]; linarith [sq_nonneg ‖v.2‖]
  constructor
  · have ha : min δ_lo (c * min 1 κ ^ 2) * (1 + B) * ‖v.1‖ ^ 2 ≤ ⟪v.1, opDCLM hS hκ hB v.1⟫ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) h1B.le) (sq_nonneg _)).trans hD_lo
    have hb : min δ_lo (c * min 1 κ ^ 2) * (1 + B) * ‖v.2‖ ^ 2 ≤ ⟪v.2, opKCLM hS hκ hB v.2⟫ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) h1B.le) (sq_nonneg _)).trans hK_lo
    calc min δ_lo (c * min 1 κ ^ 2) * (1 + B) * ‖v‖ ^ 2
        ≤ min δ_lo (c * min 1 κ ^ 2) * (1 + B) * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_sq (mul_nonneg hmin_nn h1B.le)
      _ = min δ_lo (c * min 1 κ ^ 2) * (1 + B) * ‖v.1‖ ^ 2 + min δ_lo (c * min 1 κ ^ 2) * (1 + B) * ‖v.2‖ ^ 2 := by ring
      _ ≤ ⟪v.1, opDCLM hS hκ hB v.1⟫ + ⟪v.2, opKCLM hS hκ hB v.2⟫ := add_le_add ha hb
  · have hD_up : ⟪v.1, opDCLM hS hκ hB v.1⟫ ≤ C_p * (1 + B) * ellRaw κ * ‖v‖ ^ 2 := by
      calc ⟪v.1, opDCLM hS hκ hB v.1⟫ ≤ |⟪v.1, opDCLM hS hκ hB v.1⟫| := le_abs_self _
        _ ≤ ‖v.1‖ * ‖opDCLM hS hκ hB v.1‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖v.1‖ * (‖opDCLM hS hκ hB‖ * ‖v.1‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖v‖ * ((C_p * (1 + B) * ellRaw κ) * ‖v‖) :=
            mul_le_mul (norm_fst_le v)
              (mul_le_mul (hDK hκ hB).1 (norm_fst_le v) (norm_nonneg _) (mul_nonneg (mul_nonneg hCp_pos.le h1B.le) (ellRaw_pos _).le))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
        _ = C_p * (1 + B) * ellRaw κ * ‖v‖ ^ 2 := by ring
    have hK_up : ⟪v.2, opKCLM hS hκ hB v.2⟫ ≤ C_p * (1 + B) * ellRaw κ * ‖v‖ ^ 2 := by
      calc ⟪v.2, opKCLM hS hκ hB v.2⟫ ≤ |⟪v.2, opKCLM hS hκ hB v.2⟫| := le_abs_self _
        _ ≤ ‖v.2‖ * ‖opKCLM hS hκ hB v.2‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖v.2‖ * (‖opKCLM hS hκ hB‖ * ‖v.2‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖v‖ * ((C_p * (1 + B) * ellRaw κ) * ‖v‖) :=
            mul_le_mul (norm_snd_le v)
              (mul_le_mul (hDK hκ hB).2 (norm_snd_le v) (norm_nonneg _) (mul_nonneg (mul_nonneg hCp_pos.le h1B.le) (ellRaw_pos _).le))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
        _ = C_p * (1 + B) * ellRaw κ * ‖v‖ ^ 2 := by ring
    linarith

end SQG.PassageAux

