/-
`sqg.tex`, Section 13.1 (`(e:smallfield)` and `PsiOK` in `Finish.lean`):
Construction of the periodicized rescaled field `Ψ(s, x, Y)` from `h.V1(t, X, Y)`, proving:
1. Global `PerX N`, oddness `Ψ s (-p) = -Ψ s p`, and `ContDiff ℝ ∞ (Ψ s)` for all `s : ℝ`.
2. Quantitative `FieldCmLe m (Ψ s) (lv.Q ^ 1501 * exp (-c₁ * lv.L))` bound (`(e:smallfield)`).
3. Global joint continuity `Continuous (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ i (Ψ a.1) a.2)`
   for all `i ≤ m` (satisfies both `PsiOK.cont` and `RefData.OK.Φ_cont`).
4. Exact agreement `lv.nu h.F t • Ψ (lv.s h.F t) (cf.lam (lv.s h.F t) * p.1, p.2) = h.V1 t p`
   on `t ∈ Icc t0 lv.T`, `p ∈ sqr (lv.Rb / 2)`.
5. Uniform `FieldCmLe m` continuous dependence on the history `h` (`StripInput.Tendsto`).

All results here are **100% unconditional** (`[propext, Classical.choice, Quot.sound]`, zero `sorry`).
-/
import Sqg.Strip.RefClose.RefResidual

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.RefClose

/-! ### 1. Clamping, period-wrapping, and level scale helpers -/

/-- Clamp time `s : ℝ` to the interval `[s0, 0]`. -/
def clampS (s0 s : ℝ) : ℝ := max s0 (min 0 s)

lemma clampS_continuous (s0 : ℝ) : Continuous (clampS s0) :=
  continuous_const.max (continuous_const.min continuous_id)

lemma clampS_mem {s0 : ℝ} (hs0 : s0 ≤ 0) (s : ℝ) : clampS s0 s ∈ Icc s0 0 := by
  refine ⟨le_max_left _ _, max_le hs0 (min_le_left _ _)⟩

lemma clampS_eq_self {s0 s : ℝ} (hs : s ∈ Icc s0 0) : clampS s0 s = s := by
  dsimp only [clampS]; rw [min_eq_right hs.2, max_eq_right hs.1]

/-- Wrap `x : ℝ` modulo `P > 0` into `[-P / 2, P / 2)`. -/
def wrapPer (P x : ℝ) : ℝ := x - (⌊x / P + 1 / 2⌋ : ℤ) * P

lemma wrapPer_mem {P : ℝ} (hP : 0 < P) (x : ℝ) :
    -(P / 2) ≤ wrapPer P x ∧ wrapPer P x < P / 2 := by
  have h1 : (⌊x / P + 1 / 2⌋ : ℝ) ≤ x / P + 1 / 2 := Int.floor_le _
  have h2 : x / P + 1 / 2 < (⌊x / P + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hm1 : (⌊x / P + 1 / 2⌋ : ℝ) * P ≤ (x / P + 1 / 2) * P := mul_le_mul_of_nonneg_right h1 hP.le
  have hm2 : (x / P + 1 / 2) * P < ((⌊x / P + 1 / 2⌋ : ℝ) + 1) * P := mul_lt_mul_of_pos_right h2 hP
  have hmul : (x / P + 1 / 2) * P = x + P / 2 := by field_simp [hP.ne']
  rw [hmul] at hm1 hm2
  dsimp only [wrapPer]
  constructor <;> linarith

lemma wrapPer_add_period {P : ℝ} (hP : 0 < P) (x : ℝ) : wrapPer P (x + P) = wrapPer P x := by
  dsimp only [wrapPer]
  have h1 : (x + P) / P + 1 / 2 = (x / P + 1 / 2) + 1 := by field_simp [hP.ne']; ring
  rw [h1, Int.floor_add_one, Int.cast_add, Int.cast_one]
  ring

lemma wrapPer_eq_self {P x : ℝ} (hP : 0 < P) (hlo : -(P / 2) ≤ x) (hhi : x < P / 2) :
    wrapPer P x = x := by
  dsimp only [wrapPer]
  have h0 : 0 ≤ x / P + 1 / 2 := by
    have : -(1 / 2 : ℝ) ≤ x / P := by rw [le_div_iff₀ hP]; linarith
    linarith
  have h1 : x / P + 1 / 2 < 1 := by
    have : x / P < 1 / 2 := by rw [div_lt_iff₀ hP]; linarith
    linarith
  have hf : ⌊x / P + 1 / 2⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h0, h1⟩
  rw [hf]; simp

lemma wrapPer_neg_of_abs_lt {P x : ℝ} (hP : 0 < P) (habs : |wrapPer P x| < P / 2) :
    wrapPer P (-x) = -wrapPer P x := by
  set k : ℤ := ⌊x / P + 1 / 2⌋
  have hu_eq : wrapPer P x = x - (k : ℝ) * P := rfl
  have hlo : -(P / 2) < wrapPer P x := (abs_lt.mp habs).1
  have hhi : wrapPer P x < P / 2 := (abs_lt.mp habs).2
  have hneg_lo : -(P / 2) < -wrapPer P x := by linarith
  have hneg_hi : -wrapPer P x < P / 2 := by linarith
  have hdiv : (-x) / P + 1 / 2 = (-wrapPer P x) / P + 1 / 2 + ((-k : ℤ) : ℝ) := by
    rw [hu_eq, Int.cast_neg]; field_simp [hP.ne']; ring
  have h0 : 0 ≤ (-wrapPer P x) / P + 1 / 2 := by
    have : -(1 / 2 : ℝ) ≤ (-wrapPer P x) / P := by rw [le_div_iff₀ hP]; linarith
    linarith
  have h1 : (-wrapPer P x) / P + 1 / 2 < 1 := by
    have : (-wrapPer P x) / P < 1 / 2 := by rw [div_lt_iff₀ hP]; linarith
    linarith
  have hf : ⌊(-x) / P + 1 / 2⌋ = -k := by
    rw [hdiv, Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr ⟨h0, h1⟩, zero_add]
  dsimp only [wrapPer]
  rw [hf, Int.cast_neg]
  change -x - -↑k * P = -(x - ↑k * P)
  ring

lemma wrapPer_neg_abs_ge {P x : ℝ} (hP : 0 < P) (hge : P / 2 ≤ |wrapPer P x|) :
    P / 2 ≤ |wrapPer P (-x)| := by
  obtain ⟨hlo, hhi⟩ := wrapPer_mem hP x
  have heq : wrapPer P x = -(P / 2) := by
    rcases le_or_gt 0 (wrapPer P x) with h | h
    · rw [abs_of_nonneg h] at hge; linarith
    · rw [abs_of_neg h] at hge; linarith
  set k : ℤ := ⌊x / P + 1 / 2⌋
  have hx : x = (k : ℝ) * P - P / 2 := by dsimp only [wrapPer] at heq; linarith
  have hdiv : (-x) / P + 1 / 2 = (((1 - k : ℤ) : ℝ)) := by
    rw [hx, Int.cast_sub, Int.cast_one]; field_simp [hP.ne']; ring
  have hf : ⌊(-x) / P + 1 / 2⌋ = 1 - k := by rw [hdiv, Int.floor_intCast]
  have hval : wrapPer P (-x) = -(P / 2) := by
    dsimp only [wrapPer]; rw [hf, hx, Int.cast_sub, Int.cast_one]; ring
  rw [hval, abs_neg, abs_of_pos (by linarith)]

lemma level_Rb_bounds {L1 : ℝ} {j : ℕ} {lv : Level} (hlv : lv = level L1 j)
    (hL1 : 1 ≤ L1) (hj : 2 ≤ j) (_hL : 10 ≤ lv.L) :
    1 ≤ lv.Rb ∧ lv.Rb = lv.D * lv.Q ^ (1000 : ℝ) := by
  have hok : LevelOK lv := hlv ▸ levelOK_level L1 j hL1 hj
  have hQ1 : 1 ≤ lv.Q := hok.Q_eq ▸ Real.one_le_exp (sq_nonneg _)
  have hD1 : 1 ≤ lv.D := by
    rw [hlv]; change 1 ≤ Params.D L1 j; unfold Params.D
    exact Real.one_le_exp (by positivity)
  have hRb_eq : lv.Rb = lv.D * lv.Q ^ (1000 : ℝ) := by
    unfold Level.Rb
    rw [← Real.rpow_natCast lv.Q 1000]
    norm_num
  have hpow1 : 1 ≤ lv.Q ^ (1000 : ℝ) := Real.one_le_rpow hQ1 (by norm_num)
  exact ⟨by rw [hRb_eq]; exact one_le_mul_of_one_le_of_one_le hD1 hpow1, hRb_eq⟩

lemma level_one_le_H {L1 : ℝ} {j : ℕ} {lv : Level} (hlv : lv = level L1 j)
    (_hL1 : 1 ≤ L1) : 1 ≤ lv.H := by
  rw [hlv]
  change 1 ≤ Params.H L1 j
  unfold Params.H
  have haux : ∀ s : Finset ℕ, 1 ≤ ∏ k ∈ s, Params.Q L1 k := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (sq_nonneg _)) ih
  exact haux _

/-- Lower bound `√lamf / Q^{1500} ≤ lv.nu h.F t` on `[t0, lv.T]`, directly from `Joint` + `LevelOK`
(converted to `Real.rpow` to avoid `npowRec` depth issues). -/
lemma nu_lower_of_joint {L1 : ℝ} {j : ℕ} {lv : Level} (hlv : lv = level L1 j)
    (hL1 : 1 ≤ L1) (hj : 2 ≤ j) (hL : 10 ≤ lv.L)
    {lamf τ cr Cr : ℝ} (hlam_pos : 0 < lamf) (hcr : 0 < cr)
    {h : StripInput} {t0 : ℝ} {cf : Coeffs} (hJ : Joint lv lamf τ cr Cr h t0 cf)
    {t : ℝ} (ht : t ∈ Icc t0 lv.T) :
    √lamf / lv.Q ^ (1500 : ℝ) ≤ lv.nu h.F t := by
  have hok : LevelOK lv := hlv ▸ levelOK_level L1 j hL1 hj
  have hH1 : 1 ≤ lv.H := level_one_le_H hlv hL1
  have hQ_pos : 0 < lv.Q := lt_of_lt_of_le zero_lt_one (hok.Q_eq ▸ Real.one_le_exp (sq_nonneg _))
  have hs_mem : lv.s h.F t ∈ Icc cf.s0 0 := by
    refine ⟨?_, ?_⟩
    · rw [hJ.s0_eq]
      exact hJ.s_mono.monotoneOn ⟨hJ.t0_pos.le, hJ.t0_lt.le⟩ ⟨hJ.t0_pos.le.trans ht.1, ht.2⟩ ht.1
    · have hsT : lv.s h.F lv.T = 0 := by simp [Level.s]
      rw [← hsT]
      exact hJ.s_mono.monotoneOn ⟨hJ.t0_pos.le.trans ht.1, ht.2⟩ ⟨(hJ.t0_pos.trans hJ.t0_lt).le, le_rfl⟩ ht.2
  have hlam_eq : cf.lam (lv.s h.F t) = lamf * lv.R h.F ^ 2 / Frame.g h.F t ^ 2 :=
    (hJ.coeffs t ht).1
  have hlam_bd := (coeffs_lam_Bhat_bounds hcr hlam_pos (by linarith) hok hJ.rates).2.1 (lv.s h.F t) hs_mem
  have hlam_le : cf.lam (lv.s h.F t) ≤ lv.Q ^ (3000 : ℝ) := hlam_bd.2
  have hlam_gt0 : 0 < cf.lam (lv.s h.F t) := lt_of_lt_of_le hlam_pos hlam_bd.1
  have hg_ne : Frame.g h.F t ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero, div_zero] at hlam_eq; linarith
  have hR_ne : lv.R h.F ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero, mul_zero, zero_div] at hlam_eq; linarith
  have hg_nn : 0 ≤ Frame.g h.F t := by unfold Frame.g; exact Real.sqrt_nonneg _
  have hR_nn : 0 ≤ lv.R h.F := by unfold Level.R Frame.g; exact Real.sqrt_nonneg _
  have hg_pos : 0 < Frame.g h.F t := lt_of_le_of_ne hg_nn (Ne.symm hg_ne)
  have hR_pos : 0 < lv.R h.F := lt_of_le_of_ne hR_nn (Ne.symm hR_ne)
  have hratio_sq : lamf / lv.Q ^ (3000 : ℝ) ≤ (Frame.g h.F t / lv.R h.F) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (Real.rpow_pos_of_pos hQ_pos _) (sq_pos_of_pos hR_pos)]
    have h1 : lamf * lv.R h.F ^ 2 ≤ lv.Q ^ (3000 : ℝ) * Frame.g h.F t ^ 2 := by
      have := (div_le_iff₀ (sq_pos_of_pos hg_pos)).mp (hlam_eq ▸ hlam_le)
      linarith
    linarith
  have hratio : √lamf / lv.Q ^ (1500 : ℝ) ≤ Frame.g h.F t / lv.R h.F := by
    have hsqrt_le : √(lamf / lv.Q ^ (3000 : ℝ)) ≤ √((Frame.g h.F t / lv.R h.F) ^ 2) :=
      Real.sqrt_le_sqrt hratio_sq
    rw [Real.sqrt_sq (div_nonneg hg_pos.le hR_pos.le), Real.sqrt_div hlam_pos.le] at hsqrt_le
    have hsqQ : √(lv.Q ^ (3000 : ℝ)) = lv.Q ^ (1500 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hQ_pos.le]; norm_num
    rwa [hsqQ] at hsqrt_le
  unfold Level.nu
  rw [mul_div_assoc]
  exact hratio.trans (le_mul_of_one_le_left (div_nonneg hg_pos.le hR_pos.le) hH1)

/-! ### 2. Inverse time map `tOf` and uniform convergence -/

/-- The unique time `t ∈ [t0, lv.T]` with `lv.s h.F t = clampS cf.s0 s`. -/
def tOf (lv : Level) (h : StripInput) (t0 : ℝ) (cf : Coeffs) (s : ℝ) : ℝ := by
  classical
  exact if hex : ∃ t ∈ Icc t0 lv.T, lv.s h.F t = clampS cf.s0 s then Classical.choose hex else t0

private lemma continuousOn_s_of_old {K : OldConsts} {τ : ℝ} {lv : Level} {h : StripInput}
    (hold : OldHyp K τ lv h.M h.F h.b0) (hT : 0 ≤ lv.T) :
    ContinuousOn (lv.s h.F) (Icc 0 lv.T) := by
  have hF_cont : ContinuousOn h.F (Icc 0 lv.T) :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
      fun _ ht => (hold.flow.entry ht i j).continuousWithinAt
  have hg_cont : ContinuousOn (Frame.g h.F) (Icc 0 lv.T) := by
    unfold Frame.g
    exact ((((continuousOn_entry hF_cont 0 0).pow 2).add ((continuousOn_entry hF_cont 1 0).pow 2)).sqrt)
  have hnu_cont : ContinuousOn (lv.nu h.F) (Icc 0 lv.T) := by
    unfold Level.nu
    exact (continuousOn_const.mul hg_cont).div_const _
  obtain ⟨tM, _, htM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT) hnu_cont.abs
  let M : ℝ := max 1 |lv.nu h.F tM|
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_bd : ∀ t ∈ Icc 0 lv.T, |lv.nu h.F t| ≤ M := fun t ht => (htM ht).trans (le_max_right _ _)
  rw [Metric.continuousOn_iff]
  intro t₁ ht₁ ε hε
  refine ⟨ε / M, by positivity, fun t₂ ht₂ hdist => ?_⟩
  have hint : ∀ a ∈ Icc 0 lv.T, ∀ b ∈ Icc 0 lv.T, IntervalIntegrable (lv.nu h.F) volume a b := fun a ha b hb =>
    (hnu_cont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hsub : lv.s h.F t₂ - lv.s h.F t₁ = ∫ u in t₁..t₂, lv.nu h.F u := by
    unfold Level.s
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint t₁ ht₁ t₂ ht₂) (hint t₂ ht₂ lv.T ⟨hT, le_rfl⟩)
    linarith
  rw [Real.dist_eq, hsub, ← Real.norm_eq_abs]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (a := t₁) (b := t₂) fun u hu => by
    rw [Real.norm_eq_abs]; exact hM_bd u (uIcc_subset_Icc ht₁ ht₂ (Ioc_subset_Icc_self hu))
  have hdist' : |t₂ - t₁| < ε / M := by simpa [Real.dist_eq] using hdist
  calc ‖∫ u in t₁..t₂, lv.nu h.F u‖ ≤ M * |t₂ - t₁| := hbd
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hdist' hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

lemma tOf_props {K : OldConsts} {τ lamf cr Cr : ℝ} {lv : Level} {h : StripInput}
    {t0 : ℝ} {cf : Coeffs} (hold : OldHyp K τ lv h.M h.F h.b0)
    (hJ : Joint lv lamf τ cr Cr h t0 cf) :
    (∀ s : ℝ, tOf lv h t0 cf s ∈ Icc t0 lv.T ∧ lv.s h.F (tOf lv h t0 cf s) = clampS cf.s0 s) ∧
    (∀ t ∈ Icc t0 lv.T, tOf lv h t0 cf (lv.s h.F t) = t) ∧
    Continuous (tOf lv h t0 cf) := by
  have hT_nn : 0 ≤ lv.T := (hJ.t0_pos.trans hJ.t0_lt).le
  have hs_cont : ContinuousOn (lv.s h.F) (Icc 0 lv.T) := continuousOn_s_of_old hold hT_nn
  have hs_cont' : ContinuousOn (lv.s h.F) (Icc t0 lv.T) :=
    hs_cont.mono (Icc_subset_Icc_left hJ.t0_pos.le)
  have hs_T : lv.s h.F lv.T = 0 := by simp [Level.s]
  have hs0_le : cf.s0 ≤ 0 := by
    rw [hJ.s0_eq, ← hs_T]
    exact hJ.s_mono.monotoneOn ⟨hJ.t0_pos.le, hJ.t0_lt.le⟩ ⟨hT_nn, le_rfl⟩ hJ.t0_lt.le
  have hex_all : ∀ s : ℝ, ∃ t ∈ Icc t0 lv.T, lv.s h.F t = clampS cf.s0 s := by
    intro s
    have hmem : clampS cf.s0 s ∈ Icc (lv.s h.F t0) (lv.s h.F lv.T) := by
      rw [← hJ.s0_eq, hs_T]; exact clampS_mem hs0_le s
    exact intermediate_value_Icc hJ.t0_lt.le hs_cont' hmem
  have hbasic : ∀ s : ℝ, tOf lv h t0 cf s ∈ Icc t0 lv.T ∧ lv.s h.F (tOf lv h t0 cf s) = clampS cf.s0 s := by
    intro s
    have hhex := hex_all s
    dsimp only [tOf]
    rw [dite_eq_left_of_eq_true (eq_true hhex)]
    exact Classical.choose_spec hhex
  have hs_inj : InjOn (lv.s h.F) (Icc t0 lv.T) :=
    (hJ.s_mono.mono (Icc_subset_Icc_left hJ.t0_pos.le)).injOn
  have hinv : ∀ t ∈ Icc t0 lv.T, tOf lv h t0 cf (lv.s h.F t) = t := by
    intro t ht
    obtain ⟨hmem, heq⟩ := hbasic (lv.s h.F t)
    have hs_mem : lv.s h.F t ∈ Icc cf.s0 0 := by
      rw [hJ.s0_eq, ← hs_T]
      exact ⟨hJ.s_mono.monotoneOn ⟨hJ.t0_pos.le, hJ.t0_lt.le⟩ ⟨hJ.t0_pos.le.trans ht.1, ht.2⟩ ht.1,
        hJ.s_mono.monotoneOn ⟨hJ.t0_pos.le.trans ht.1, ht.2⟩ ⟨hT_nn, le_rfl⟩ ht.2⟩
    rw [clampS_eq_self hs_mem] at heq
    exact hs_inj hmem ht heq
  have hcont : Continuous (tOf lv h t0 cf) := by
    rw [Metric.continuous_iff]
    intro s₀ ε hε
    set t_star : ℝ := tOf lv h t0 cf s₀
    have ht_mem : t_star ∈ Icc t0 lv.T := (hbasic s₀).1
    have ht_eq : lv.s h.F t_star = clampS cf.s0 s₀ := (hbasic s₀).2
    -- By strict monotonicity of `lv.s h.F` on `[t0, T]`, values outside `(t_star - ε, t_star + ε)`
    -- have `lv.s h.F t` bounded away from `lv.s h.F t_star`!
    let tL : ℝ := max t0 (t_star - ε / 2)
    let tR : ℝ := min lv.T (t_star + ε / 2)
    have hL_le : tL ≤ t_star := max_le ht_mem.1 (by linarith)
    have hR_ge : t_star ≤ tR := le_min ht_mem.2 (by linarith)
    have hL_mem : tL ∈ Icc t0 lv.T := ⟨le_max_left _ _, hL_le.trans ht_mem.2⟩
    have hR_mem : tR ∈ Icc t0 lv.T := ⟨ht_mem.1.trans hR_ge, min_le_left _ _⟩
    have hδL : ∃ δL > 0, ∀ t ∈ Icc t0 lv.T, lv.s h.F t_star - δL < lv.s h.F t → t_star - ε < t := by
      by_cases hlt : t0 < t_star
      · have htL_lt : tL < t_star := max_lt hlt (by linarith)
        have hs_lt : lv.s h.F tL < lv.s h.F t_star :=
          hJ.s_mono ⟨hJ.t0_pos.le.trans hL_mem.1, hL_mem.2⟩ ⟨hJ.t0_pos.le.trans ht_mem.1, ht_mem.2⟩ htL_lt
        refine ⟨lv.s h.F t_star - lv.s h.F tL, by linarith, fun t ht hst => ?_⟩
        have htL_lt_t : tL < t := by
          by_contra hle; push Not at hle
          have := hJ.s_mono.monotoneOn ⟨hJ.t0_pos.le.trans ht.1, ht.2⟩ ⟨hJ.t0_pos.le.trans hL_mem.1, hL_mem.2⟩ hle
          linarith
        have : t_star - ε / 2 ≤ tL := le_max_right _ _
        linarith
      · refine ⟨1, zero_lt_one, fun t ht _ => by linarith [ht.1]⟩
    have hδR : ∃ δR > 0, ∀ t ∈ Icc t0 lv.T, lv.s h.F t < lv.s h.F t_star + δR → t < t_star + ε := by
      by_cases hlt : t_star < lv.T
      · have htR_gt : t_star < tR := lt_min hlt (by linarith)
        have hs_lt : lv.s h.F t_star < lv.s h.F tR :=
          hJ.s_mono ⟨hJ.t0_pos.le.trans ht_mem.1, ht_mem.2⟩ ⟨hJ.t0_pos.le.trans hR_mem.1, hR_mem.2⟩ htR_gt
        refine ⟨lv.s h.F tR - lv.s h.F t_star, by linarith, fun t ht hst => ?_⟩
        have ht_lt_tR : t < tR := by
          by_contra hge; push Not at hge
          have := hJ.s_mono.monotoneOn ⟨hJ.t0_pos.le.trans hR_mem.1, hR_mem.2⟩ ⟨hJ.t0_pos.le.trans ht.1, ht.2⟩ hge
          linarith
        have : tR ≤ t_star + ε / 2 := min_le_right _ _
        linarith
      · refine ⟨1, zero_lt_one, fun t ht _ => by linarith [ht.2]⟩
    obtain ⟨δL, hδL_pos, hL⟩ := hδL
    obtain ⟨δR, hδR_pos, hR⟩ := hδR
    have hclamp_cont := Metric.continuous_iff.mp (clampS_continuous cf.s0) s₀ (min δL δR) (lt_min hδL_pos hδR_pos)
    obtain ⟨δ, hδ_pos, hδ⟩ := hclamp_cont
    refine ⟨δ, hδ_pos, fun s hs => ?_⟩
    have hcl : |clampS cf.s0 s - clampS cf.s0 s₀| < min δL δR := by
      simpa [Real.dist_eq] using hδ s hs
    have hmem_s := (hbasic s).1
    have heq_s := (hbasic s).2
    have h1 : lv.s h.F t_star - δL < lv.s h.F (tOf lv h t0 cf s) := by
      rw [heq_s, ht_eq]
      have := (abs_lt.mp hcl).1
      linarith [min_le_left δL δR]
    have h2 : lv.s h.F (tOf lv h t0 cf s) < lv.s h.F t_star + δR := by
      rw [heq_s, ht_eq]
      have := (abs_lt.mp hcl).2
      linarith [min_le_right δL δR]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hL _ hmem_s h1], by linarith [hR _ hmem_s h2]⟩
  exact ⟨hbasic, hinv, hcont⟩

/-- Uniform convergence of `Fn → F`, `lv.nu (hn n).F → lv.nu h.F`, and `lv.s (hn n).F → lv.s h.F`
on `[0, lv.T]` under `StripInput.Tendsto`. -/
private lemma flow_nu_s_unif_tendsto {K : OldConsts} {τ : ℝ} {lv : Level} (hT : 0 ≤ lv.T)
    {hn : ℕ → StripInput} {h : StripInput}
    (hold : ∀ n, OldHyp K τ lv (hn n).M (hn n).F (hn n).b0)
    (hold' : OldHyp K τ lv h.M h.F h.b0)
    (hconv : StripInput.Tendsto lv τ hn h) :
    (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |lv.nu (hn n).F t - lv.nu h.F t| ≤ ε) ∧
    (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |lv.s (hn n).F t - lv.s h.F t| ≤ ε) := by
  -- Grönwall for `Fn - F` on `[0, T]` (matching `Slow.lean:linearFlow_unif_tendsto`)
  have hF_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, frob ((hn n).F t - h.F t) ≤ ε := by
    have hF_cont : ContinuousOn h.F (Icc 0 lv.T) :=
      continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
        fun _ ht => (hold'.flow.entry ht i j).continuousWithinAt
    have hfrob_cont : ∀ A : ℝ → Mat2, ContinuousOn A (Icc 0 lv.T) → ContinuousOn (fun t => frob (A t)) (Icc 0 lv.T) :=
      fun A hA => by
        unfold frob
        exact (((((continuousOn_entry hA 0 0).pow 2).add ((continuousOn_entry hA 0 1).pow 2)).add
          ((continuousOn_entry hA 1 0).pow 2)).add ((continuousOn_entry hA 1 1).pow 2)).sqrt
    obtain ⟨tM, _, htM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT) (hfrob_cont h.M hold'.cont)
    obtain ⟨tF, _, htF⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT) (hfrob_cont h.F hF_cont)
    let BM : ℝ := max 0 (frob (h.M tM))
    let BF : ℝ := max 0 (frob (h.F tF))
    have hMbd : ∀ t ∈ Icc 0 lv.T, frob (h.M t) ≤ BM := fun t ht => (htM ht).trans (le_max_right _ _)
    have hFbd : ∀ t ∈ Icc 0 lv.T, frob (h.F t) ≤ BF := fun t ht => (htF ht).trans (le_max_right _ _)
    let Kc : ℝ := 2 * (BM + 1) + 1
    have hKc_pos : 0 < Kc := by dsimp only [Kc, BM]; positivity
    let Cc : ℝ := (BF + 1) * √((lv.T + 1) * exp (Kc * lv.T))
    have hCc_pos : 0 < Cc := by dsimp only [Cc, BF]; positivity
    have hfrob_mul : ∀ A B : Mat2, frob (A * B) ≤ frob A * frob B := fun A B => by
      have h1 : 0 ≤ frob A * frob B := mul_nonneg (frob_nonneg A) (frob_nonneg B)
      rw [← Real.sqrt_sq h1, frob]; apply Real.sqrt_le_sqrt; rw [mul_pow, frob_sq, frob_sq]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      nlinarith [sq_nonneg (A 0 0 * B 1 0 - A 0 1 * B 0 0), sq_nonneg (A 0 0 * B 1 1 - A 0 1 * B 0 1),
        sq_nonneg (A 1 0 * B 1 0 - A 1 1 * B 0 0), sq_nonneg (A 1 0 * B 1 1 - A 1 1 * B 0 1)]
    have hfrob_ip : ∀ A B : Mat2,
        A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 1 0 * B 1 0 + A 1 1 * B 1 1 ≤ frob A * frob B := fun A B => by
      have hsq : (A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 1 0 * B 1 0 + A 1 1 * B 1 1) ^ 2 ≤ (frob A * frob B) ^ 2 := by
        rw [mul_pow, frob_sq, frob_sq]
        nlinarith [sq_nonneg (A 0 0 * B 0 1 - A 0 1 * B 0 0), sq_nonneg (A 0 0 * B 1 0 - A 1 0 * B 0 0),
          sq_nonneg (A 0 0 * B 1 1 - A 1 1 * B 0 0), sq_nonneg (A 0 1 * B 1 0 - A 1 0 * B 0 1),
          sq_nonneg (A 0 1 * B 1 1 - A 1 1 * B 0 1), sq_nonneg (A 1 0 * B 1 1 - A 1 1 * B 1 0)]
      exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (mul_nonneg (frob_nonneg A) (frob_nonneg B)))
    intro ε hε
    let δ : ℝ := ε / Cc
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    obtain ⟨N0, hN0⟩ := hconv.1 1 one_pos
    obtain ⟨N1, hN1⟩ := hconv.1 δ hδ_pos
    refine ⟨max N0 N1, fun n hn' t ht => ?_⟩
    have hMnb : ∀ s ∈ Icc 0 lv.T, frob ((hn n).M s) ≤ BM + 1 := fun s hs => by
      have e : (hn n).M s = ((hn n).M s - h.M s) + h.M s := by abel
      rw [e]; exact (frob_add_le _ _).trans (by linarith [hN0 n ((le_max_left _ _).trans hn') s hs, hMbd s hs])
    let D : ℝ → Mat2 := fun s => (hn n).F s - h.F s
    let ψ : ℝ → ℝ := fun s => frob (D s) ^ 2
    let φ : ℝ → ℝ := fun s => exp (-Kc * s) * ψ s - (δ * BF) ^ 2 * s
    have hD_e : ∀ s ∈ Icc 0 lv.T, ∀ i j : Fin 2,
        HasDerivWithinAt (fun u => D u i j) (((hn n).M s * D s + ((hn n).M s - h.M s) * h.F s) i j) (Icc 0 lv.T) s := by
      intro s hs i j
      have h1 := ((hold n).flow.entry hs i j).sub (hold'.flow.entry hs i j)
      have heq : ((hn n).M s i 0 * (hn n).F s 0 j + (hn n).M s i 1 * (hn n).F s 1 j) -
          (h.M s i 0 * h.F s 0 j + h.M s i 1 * h.F s 1 j) =
          (((hn n).M s * D s + ((hn n).M s - h.M s) * h.F s) i j) := by
        simp only [D, Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two]; ring
      rwa [heq] at h1
    have hψ_d : ∀ s ∈ Icc 0 lv.T,
        HasDerivWithinAt ψ
          (2 * (D s 0 0 * ((hn n).M s * D s + ((hn n).M s - h.M s) * h.F s) 0 0 +
                D s 0 1 * ((hn n).M s * D s + ((hn n).M s - h.M s) * h.F s) 0 1 +
                D s 1 0 * ((hn n).M s * D s + ((hn n).M s - h.M s) * h.F s) 1 0 +
                D s 1 1 * ((hn n).M s * D s + ((hn n).M s - h.M s) * h.F s) 1 1)) (Icc 0 lv.T) s := by
      intro s hs
      have hsq : ∀ i j : Fin 2, HasDerivWithinAt (fun u => D u i j ^ 2)
          (2 * D s i j * ((hn n).M s * D s + ((hn n).M s - h.M s) * h.F s) i j) (Icc 0 lv.T) s := fun i j => by
        convert (hD_e s hs i j).mul (hD_e s hs i j) using 1
        · ext u; simp [sq]
        · ring
      convert (((hsq 0 0).add (hsq 0 1)).add (hsq 1 0)).add (hsq 1 1) using 1
      · ext u; exact frob_sq (D u)
      · ring
    have hφ_anti : AntitoneOn φ (Icc 0 lv.T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 lv.T) ?_ ?_ ?_
      · intro s hs
        have h1 : HasDerivWithinAt (fun u => exp (-Kc * u)) (-Kc * exp (-Kc * s)) (Icc 0 lv.T) s := by
          simpa [mul_comm] using (((hasDerivAt_id s).const_mul (-Kc)).exp).hasDerivWithinAt
        have h2 : HasDerivWithinAt (fun u => (δ * BF) ^ 2 * u) ((δ * BF) ^ 2) (Icc 0 lv.T) s := by
          simpa using ((hasDerivAt_id s).const_mul ((δ * BF) ^ 2)).hasDerivWithinAt
        exact ((h1.mul (hψ_d s hs)).sub h2).continuousWithinAt
      · intro s hs
        have hs' : s ∈ Icc 0 lv.T := interior_subset hs
        have h1 : HasDerivWithinAt (fun u => exp (-Kc * u)) (-Kc * exp (-Kc * s)) (Icc 0 lv.T) s := by
          simpa [mul_comm] using (((hasDerivAt_id s).const_mul (-Kc)).exp).hasDerivWithinAt
        have h2 : HasDerivWithinAt (fun u => (δ * BF) ^ 2 * u) ((δ * BF) ^ 2) (Icc 0 lv.T) s := by
          simpa using ((hasDerivAt_id s).const_mul ((δ * BF) ^ 2)).hasDerivWithinAt
        exact (((h1.mul (hψ_d s hs')).sub h2).mono interior_subset).differentiableWithinAt
      · intro s hs
        have hs' : s ∈ Icc 0 lv.T := interior_subset hs
        have h1 : HasDerivWithinAt (fun u => exp (-Kc * u)) (-Kc * exp (-Kc * s)) (Icc 0 lv.T) s := by
          simpa [mul_comm] using (((hasDerivAt_id s).const_mul (-Kc)).exp).hasDerivWithinAt
        have h2 : HasDerivWithinAt (fun u => (δ * BF) ^ 2 * u) ((δ * BF) ^ 2) (Icc 0 lv.T) s := by
          simpa using ((hasDerivAt_id s).const_mul ((δ * BF) ^ 2)).hasDerivWithinAt
        have hhd := ((h1.mul (hψ_d s hs')).sub h2).hasDerivAt (isOpen_interior.mem_nhds hs |> Filter.mem_of_superset <| interior_subset)
        have hφ_eq : φ = (fun u => exp (-Kc * u)) * ψ - fun u => (δ * BF) ^ 2 * u := rfl
        rw [hφ_eq, hhd.deriv]
        set rhs := (hn n).M s * D s + ((hn n).M s - h.M s) * h.F s
        have hip : D s 0 0 * rhs 0 0 + D s 0 1 * rhs 0 1 + D s 1 0 * rhs 1 0 + D s 1 1 * rhs 1 1 ≤
            frob (D s) * ((BM + 1) * frob (D s) + δ * BF) := by
          have hr : frob rhs ≤ (BM + 1) * frob (D s) + δ * BF := by
            calc frob rhs ≤ frob ((hn n).M s * D s) + frob (((hn n).M s - h.M s) * h.F s) := frob_add_le _ _
              _ ≤ frob ((hn n).M s) * frob (D s) + frob ((hn n).M s - h.M s) * frob (h.F s) :=
                  add_le_add (hfrob_mul _ _) (hfrob_mul _ _)
              _ ≤ (BM + 1) * frob (D s) + δ * BF :=
                  add_le_add (mul_le_mul_of_nonneg_right (hMnb s hs') (frob_nonneg _))
                    (mul_le_mul (hN1 n ((le_max_right _ _).trans hn') s hs') (hFbd s hs') (frob_nonneg _) hδ_pos.le)
          exact (hfrob_ip _ _).trans (mul_le_mul_of_nonneg_left hr (frob_nonneg _))
        have hexp_le1 : exp (-Kc * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs'.1])
        have hexp_pos : 0 < exp (-Kc * s) := Real.exp_pos _
        have h2ab : 2 * frob (D s) * (δ * BF) ≤ frob (D s) ^ 2 + (δ * BF) ^ 2 := by
          nlinarith [sq_nonneg (frob (D s) - δ * BF)]
        have hbr : -Kc * ψ s + 2 * (D s 0 0 * rhs 0 0 + D s 0 1 * rhs 0 1 + D s 1 0 * rhs 1 0 + D s 1 1 * rhs 1 1) ≤ (δ * BF) ^ 2 := by
          dsimp only [ψ, Kc]; nlinarith
        have hmul : exp (-Kc * s) * (-Kc * ψ s + 2 * (D s 0 0 * rhs 0 0 + D s 0 1 * rhs 0 1 + D s 1 0 * rhs 1 0 + D s 1 1 * rhs 1 1)) ≤
            exp (-Kc * s) * (δ * BF) ^ 2 := mul_le_mul_of_nonneg_left hbr hexp_pos.le
        have hmul2 : exp (-Kc * s) * (δ * BF) ^ 2 ≤ (δ * BF) ^ 2 := by nlinarith [sq_nonneg (δ * BF)]
        linarith
    have hφ0 : φ 0 = 0 := by
      have hD0 : D 0 = 0 := by dsimp only [D]; rw [(hold n).flow.init, hold'.flow.init, sub_self]
      have hψ0 : ψ 0 = 0 := by dsimp only [ψ]; rw [hD0]; unfold frob; simp
      dsimp only [φ]; rw [hψ0]; ring
    have hφt : φ t ≤ 0 := (hφ_anti ⟨le_rfl, hT⟩ ht ht.1).trans hφ0.le
    have hψt : ψ t ≤ (δ * BF) ^ 2 * lv.T * exp (Kc * lv.T) := by
      have h1 : exp (-Kc * t) * ψ t ≤ (δ * BF) ^ 2 * t := by dsimp only [φ] at hφt; linarith
      have h2 : (δ * BF) ^ 2 * t ≤ (δ * BF) ^ 2 * lv.T := mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)
      have h3 : ψ t ≤ exp (Kc * t) * ((δ * BF) ^ 2 * lv.T) := by
        have hm := mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos (Kc * t)).le
        rwa [← mul_assoc, ← Real.exp_add, show Kc * t + -Kc * t = 0 by ring, Real.exp_zero, one_mul] at hm
      have hexp_le : exp (Kc * t) ≤ exp (Kc * lv.T) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hKc_pos.le)
      calc ψ t ≤ exp (Kc * t) * ((δ * BF) ^ 2 * lv.T) := h3
        _ ≤ exp (Kc * lv.T) * ((δ * BF) ^ 2 * lv.T) := mul_le_mul_of_nonneg_right hexp_le (by positivity)
        _ = (δ * BF) ^ 2 * lv.T * exp (Kc * lv.T) := by ring
    have hsq : frob (D t) ^ 2 ≤ ε ^ 2 := by
      have hBF_nn : 0 ≤ BF := le_max_left _ _
      have hCc_sq : Cc ^ 2 = (BF + 1) ^ 2 * ((lv.T + 1) * exp (Kc * lv.T)) := by
        dsimp only [Cc]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hε_sq : ε ^ 2 = δ ^ 2 * Cc ^ 2 := by dsimp only [δ]; field_simp [hCc_pos.ne']
      rw [hε_sq, hCc_sq]
      have h1 : (δ * BF) ^ 2 * lv.T * exp (Kc * lv.T) ≤ δ ^ 2 * (BF + 1) ^ 2 * ((lv.T + 1) * exp (Kc * lv.T)) := by
        rw [mul_pow]
        have hBF1 : BF ^ 2 ≤ (BF + 1) ^ 2 := by nlinarith
        have hT1 : lv.T ≤ lv.T + 1 := by linarith
        have hexp_nn : 0 ≤ exp (Kc * lv.T) := (Real.exp_pos _).le
        have h2 : δ ^ 2 * BF ^ 2 * lv.T ≤ δ ^ 2 * (BF + 1) ^ 2 * (lv.T + 1) := by gcongr
        nlinarith
      exact hψt.trans (by linarith)
    exact (abs_of_nonneg (frob_nonneg _)) ▸ abs_le_of_sq_le_sq hsq hε.le
  -- Now `g_n → g` uniformly, `R_n → R`, `ν_n → ν` uniformly, and `s_n → s` uniformly!
  have hg_diff : ∀ A B : Mat2, |Frame.g (fun _ => A) 0 - Frame.g (fun _ => B) 0| ≤ frob (A - B) := fun A B => by
    unfold Frame.g
    have h1 : |√(A 0 0 ^ 2 + A 1 0 ^ 2) - √(B 0 0 ^ 2 + B 1 0 ^ 2)| ≤
        √((A 0 0 - B 0 0) ^ 2 + (A 1 0 - B 1 0) ^ 2) := by
      have hsq : (√(A 0 0 ^ 2 + A 1 0 ^ 2) - √(B 0 0 ^ 2 + B 1 0 ^ 2)) ^ 2 ≤
          (A 0 0 - B 0 0) ^ 2 + (A 1 0 - B 1 0) ^ 2 := by
        rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have hcs : A 0 0 * B 0 0 + A 1 0 * B 1 0 ≤ √(A 0 0 ^ 2 + A 1 0 ^ 2) * √(B 0 0 ^ 2 + B 1 0 ^ 2) := by
          have h2 : (A 0 0 * B 0 0 + A 1 0 * B 1 0) ^ 2 ≤ (√(A 0 0 ^ 2 + A 1 0 ^ 2) * √(B 0 0 ^ 2 + B 1 0 ^ 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            nlinarith [sq_nonneg (A 0 0 * B 1 0 - A 1 0 * B 0 0)]
          exact (le_abs_self _).trans (abs_le_of_sq_le_sq h2 (by positivity))
        linarith
      exact abs_le_of_sq_le_sq (hsq.trans_eq (Real.sq_sqrt (by positivity)).symm) (Real.sqrt_nonneg _)
    refine h1.trans (Real.sqrt_le_sqrt ?_)
    simp only [Matrix.sub_apply]; linarith [sq_nonneg (A 0 1 - B 0 1), sq_nonneg (A 1 1 - B 1 1)]
  have hg_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |Frame.g (hn n).F t - Frame.g h.F t| ≤ ε := fun ε hε => by
    obtain ⟨N, hN⟩ := hF_unif ε hε
    exact ⟨N, fun n hn' t ht => (hg_diff ((hn n).F t) (h.F t)).trans (hN n hn' t ht)⟩
  have hR_pos : 0 < lv.R h.F := lt_of_lt_of_le (Real.exp_pos _) hold'.R_lower
  have hF_cont : ContinuousOn h.F (Icc 0 lv.T) :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
      fun _ ht => (hold'.flow.entry ht i j).continuousWithinAt
  have hg_cont : ContinuousOn (Frame.g h.F) (Icc 0 lv.T) := by
    unfold Frame.g
    exact ((((continuousOn_entry hF_cont 0 0).pow 2).add ((continuousOn_entry hF_cont 1 0).pow 2)).sqrt)
  obtain ⟨tg, _, htg⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT) hg_cont
  let Bg : ℝ := max 1 (Frame.g h.F tg)
  have hBg_bd : ∀ t ∈ Icc 0 lv.T, Frame.g h.F t ≤ Bg := fun t ht => (htg ht).trans (le_max_right _ _)
  have hnu_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |lv.nu (hn n).F t - lv.nu h.F t| ≤ ε := by
    intro ε hε
    let Hc : ℝ := |lv.H| + 1
    have hHc_pos : 0 < Hc := by dsimp only [Hc]; positivity
    let η : ℝ := min (lv.R h.F / 2) (ε * lv.R h.F ^ 2 / (2 * Hc * (lv.R h.F + Bg)))
    have hη_pos : 0 < η := by dsimp only [η, Bg]; positivity
    obtain ⟨N, hN⟩ := hg_unif η hη_pos
    refine ⟨N, fun n hn' t ht => ?_⟩
    have hRn : lv.R h.F / 2 ≤ lv.R (hn n).F := by
      have hT_mem : lv.T ∈ Icc 0 lv.T := ⟨hT, le_rfl⟩
      have := (abs_le.mp (hN n hn' lv.T hT_mem)).1
      have hη1 : η ≤ lv.R h.F / 2 := min_le_left _ _
      unfold Level.R at hη1 ⊢; linarith
    have hRn_pos : 0 < lv.R (hn n).F := by linarith
    unfold Level.nu
    have hdiff : lv.H * Frame.g (hn n).F t / lv.R (hn n).F - lv.H * Frame.g h.F t / lv.R h.F =
        lv.H * ((Frame.g (hn n).F t - Frame.g h.F t) * lv.R h.F +
          Frame.g h.F t * (lv.R h.F - lv.R (hn n).F)) / (lv.R (hn n).F * lv.R h.F) := by
      field_simp [hRn_pos.ne', hR_pos.ne']; ring
    rw [hdiff, abs_div, abs_mul, abs_of_pos (mul_pos hRn_pos hR_pos)]
    have hnum : |lv.H| * |(Frame.g (hn n).F t - Frame.g h.F t) * lv.R h.F +
        Frame.g h.F t * (lv.R h.F - lv.R (hn n).F)| ≤ Hc * (η * (lv.R h.F + Bg)) := by
      have h1 : |(Frame.g (hn n).F t - Frame.g h.F t) * lv.R h.F + Frame.g h.F t * (lv.R h.F - lv.R (hn n).F)| ≤
          η * lv.R h.F + Bg * η := by
        calc _ ≤ |(Frame.g (hn n).F t - Frame.g h.F t) * lv.R h.F| + |Frame.g h.F t * (lv.R h.F - lv.R (hn n).F)| := abs_add_le _ _
          _ = |Frame.g (hn n).F t - Frame.g h.F t| * lv.R h.F + Frame.g h.F t * |lv.R (hn n).F - lv.R h.F| := by
              rw [abs_mul, abs_mul, abs_of_pos hR_pos, abs_of_nonneg (show 0 ≤ Frame.g h.F t by unfold Frame.g; exact Real.sqrt_nonneg _), abs_sub_comm (lv.R h.F)]
          _ ≤ η * lv.R h.F + Bg * η := add_le_add
              (mul_le_mul_of_nonneg_right (hN n hn' t ht) hR_pos.le)
              (mul_le_mul (hBg_bd t ht) (hN n hn' lv.T ⟨hT, le_rfl⟩) (abs_nonneg _) (by dsimp only [Bg]; positivity))
      have hH_le : |lv.H| ≤ Hc := by dsimp only [Hc]; linarith
      calc _ ≤ Hc * (η * lv.R h.F + Bg * η) := mul_le_mul hH_le h1 (abs_nonneg _) hHc_pos.le
        _ = Hc * (η * (lv.R h.F + Bg)) := by ring
    have hden : lv.R h.F ^ 2 / 2 ≤ lv.R (hn n).F * lv.R h.F := by nlinarith
    have hη2 : η ≤ ε * lv.R h.F ^ 2 / (2 * Hc * (lv.R h.F + Bg)) := min_le_right _ _
    have hRB_pos : 0 < lv.R h.F + Bg := by dsimp only [Bg]; positivity
    calc _ ≤ Hc * (η * (lv.R h.F + Bg)) / (lv.R h.F ^ 2 / 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 2 * Hc * (lv.R h.F + Bg) * η / lv.R h.F ^ 2 := by ring
      _ ≤ 2 * Hc * (lv.R h.F + Bg) * (ε * lv.R h.F ^ 2 / (2 * Hc * (lv.R h.F + Bg))) / lv.R h.F ^ 2 := by gcongr
      _ = ε := by field_simp [hHc_pos.ne', hRB_pos.ne', hR_pos.ne']
  have hs_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |lv.s (hn n).F t - lv.s h.F t| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hnu_unif (ε / (lv.T + 1)) (by positivity)
    refine ⟨N, fun n hn' t ht => ?_⟩
    unfold Level.s
    have hFn_cont : ContinuousOn (hn n).F (Icc 0 lv.T) :=
      continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
        fun _ hu => ((hold n).flow.entry hu i j).continuousWithinAt
    have hnu_c : ContinuousOn (lv.nu h.F) (Icc 0 lv.T) :=
      (continuousOn_const.mul hg_cont).div_const _
    have hnun_c : ContinuousOn (lv.nu (hn n).F) (Icc 0 lv.T) := by
      unfold Level.nu Frame.g
      exact (continuousOn_const.mul ((((continuousOn_entry hFn_cont 0 0).pow 2).add ((continuousOn_entry hFn_cont 1 0).pow 2)).sqrt)).div_const _
    have hsub : -(∫ u in t..lv.T, lv.nu (hn n).F u) - -(∫ u in t..lv.T, lv.nu h.F u) =
        ∫ u in t..lv.T, (lv.nu h.F u - lv.nu (hn n).F u) := by
      rw [neg_sub_neg, ← intervalIntegral.integral_sub
        (hnu_c.mono (uIcc_subset_Icc ht ⟨hT, le_rfl⟩)).intervalIntegrable
        (hnun_c.mono (uIcc_subset_Icc ht ⟨hT, le_rfl⟩)).intervalIntegrable]
    rw [hsub, ← Real.norm_eq_abs]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (lv.T + 1)) (a := t) (b := lv.T)
      fun u hu => by
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact hN n hn' u (uIcc_subset_Icc ht ⟨hT, le_rfl⟩ (uIoc_subset_uIcc hu))
    have hlen : |lv.T - t| ≤ lv.T + 1 := by rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
    calc _ ≤ ε / (lv.T + 1) * |lv.T - t| := hbd
      _ ≤ ε / (lv.T + 1) * (lv.T + 1) := mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = ε := div_mul_cancel₀ ε (by linarith)
  exact ⟨hnu_unif, hs_unif⟩

/-- Uniform convergence of `tOf` on both `𝓘` (via `timeI`) and `𝒥` under `StripInput.Tendsto`. -/
lemma tOf_unif_tendsto {K : OldConsts} {τ lamf cr Cr : ℝ} {lv : Level}
    (hH : 0 < lv.H) (hlam : 0 < lamf) (hτ : 0 < τ)
    {hn : ℕ → StripInput} {h : StripInput} {t0n : ℕ → ℝ} {t0 : ℝ} {cfn : ℕ → Coeffs} {cf : Coeffs}
    (hold : ∀ n, OldHyp K τ lv (hn n).M (hn n).F (hn n).b0) (hold' : OldHyp K τ lv h.M h.F h.b0)
    (hJ : ∀ n, Joint lv lamf τ cr Cr (hn n) (t0n n) (cfn n)) (hJ' : Joint lv lamf τ cr Cr h t0 cf)
    (hconv : StripInput.Tendsto lv τ hn h) :
    (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ τ' ∈ Icc (0 : ℝ) 1,
      |tOf lv (hn n) (t0n n) (cfn n) (timeI (cfn n).s0 (lv.se lamf) τ') -
        tOf lv h t0 cf (timeI cf.s0 (lv.se lamf) τ')| ≤ ε) ∧
    (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ s ∈ Icc (lv.se lamf) 0,
      |tOf lv (hn n) (t0n n) (cfn n) s - tOf lv h t0 cf s| ≤ ε) := by
  have hT_nn : 0 ≤ lv.T := (hJ'.t0_pos.trans hJ'.t0_lt).le
  obtain ⟨ht0_lim, hcf_lim⟩ := joint_continuous lv hH lamf τ cr Cr hlam hτ K hn h t0n t0 cfn cf hold hold' hJ hJ' hconv
  obtain ⟨_, hs_unif⟩ := flow_nu_s_unif_tendsto hT_nn hold hold' hconv
  -- Uniform continuity of the limit inverse `tOf lv h t0 cf` on `[cf.s0 - 1, 1]`
  have htOf_cont : Continuous (tOf lv h t0 cf) := (tOf_props hold' hJ').2.2
  have huc : UniformContinuousOn (tOf lv h t0 cf) (Icc (cf.s0 - 1) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous htOf_cont.continuousOn
  have hs_T : lv.s h.F lv.T = 0 := by simp [Level.s]
  have hs0_le : cf.s0 ≤ 0 := by
    rw [hJ'.s0_eq, ← hs_T]
    exact hJ'.s_mono.monotoneOn ⟨hJ'.t0_pos.le, hJ'.t0_lt.le⟩ ⟨hT_nn, le_rfl⟩ hJ'.t0_lt.le
  -- General helper: if `σn n u ∈ Icc (cfn n).s0 0`, `σ u ∈ Icc cf.s0 0`, and `σn n u → σ u` uniformly,
  -- then `tOf_n (σn n u) → tOf (σ u)` uniformly!
  have hgen : ∀ (U : Set ℝ) (σn : ℕ → ℝ → ℝ) (σ : ℝ → ℝ),
      (∀ n, ∀ u ∈ U, σn n u ∈ Icc (cfn n).s0 0) →
      (∀ u ∈ U, σ u ∈ Icc cf.s0 0) →
      (∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ u ∈ U, |σn n u - σ u| ≤ δ) →
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ u ∈ U, |tOf lv (hn n) (t0n n) (cfn n) (σn n u) - tOf lv h t0 cf (σ u)| ≤ ε := by
    intro U σn σ hσn hσ hσ_unif ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by positivity)
    let η : ℝ := min (1 / 2) (δ / 2)
    have hη_pos : 0 < η := by dsimp only [η]; positivity
    obtain ⟨N1, hN1⟩ := hs_unif (η / 2) (by positivity)
    obtain ⟨N2, hN2⟩ := hσ_unif (η / 2) (by positivity)
    obtain ⟨N3, hN3⟩ := Metric.tendsto_atTop.mp ht0_lim (ε / 2) (by positivity)
    refine ⟨max N1 (max N2 N3), fun n hn' u hu => ?_⟩
    set tn : ℝ := tOf lv (hn n) (t0n n) (cfn n) (σn n u)
    set t : ℝ := tOf lv h t0 cf (σ u)
    have htn_p := (tOf_props (hold n) (hJ n)).1 (σn n u)
    have htn_mem : tn ∈ Icc 0 lv.T := ⟨(hJ n).t0_pos.le.trans htn_p.1.1, htn_p.1.2⟩
    have hsn_eq : lv.s (hn n).F tn = σn n u := by rw [htn_p.2, clampS_eq_self (hσn n u hu)]
    have hs_close : |lv.s h.F tn - σ u| < δ := by
      have h1 : |lv.s h.F tn - lv.s (hn n).F tn| ≤ η / 2 := by
        rw [abs_sub_comm]; exact hN1 n ((le_max_left _ _).trans hn') tn htn_mem
      have h2 : |σn n u - σ u| ≤ η / 2 := hN2 n (((le_max_left _ _).trans (le_max_right _ _)).trans hn') u hu
      have h3 : |lv.s h.F tn - σ u| ≤ η := by
        calc |lv.s h.F tn - σ u| = |(lv.s h.F tn - lv.s (hn n).F tn) + (σn n u - σ u)| := by rw [hsn_eq]; ring_nf
          _ ≤ |lv.s h.F tn - lv.s (hn n).F tn| + |σn n u - σ u| := abs_add_le _ _
          _ ≤ η / 2 + η / 2 := add_le_add h1 h2
          _ = η := by ring
      exact lt_of_le_of_lt h3 (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    have hs_mem : lv.s h.F tn ∈ Icc (cf.s0 - 1) 1 := by
      have h1 : |lv.s h.F tn - σ u| ≤ 1 / 2 := by
        have h1a : |lv.s h.F tn - lv.s (hn n).F tn| ≤ η / 2 := by
          rw [abs_sub_comm]; exact hN1 n ((le_max_left _ _).trans hn') tn htn_mem
        have h2a : |σn n u - σ u| ≤ η / 2 := hN2 n (((le_max_left _ _).trans (le_max_right _ _)).trans hn') u hu
        have h3a : |lv.s h.F tn - σ u| ≤ η := by
          calc |lv.s h.F tn - σ u| = |(lv.s h.F tn - lv.s (hn n).F tn) + (σn n u - σ u)| := by rw [hsn_eq]; ring_nf
            _ ≤ |lv.s h.F tn - lv.s (hn n).F tn| + |σn n u - σ u| := abs_add_le _ _
            _ ≤ η / 2 + η / 2 := add_le_add h1a h2a
            _ = η := by ring
        exact h3a.trans (min_le_left _ _)
      have hσ_m := hσ u hu
      exact ⟨by linarith [(abs_le.mp h1).1, hσ_m.1], by linarith [(abs_le.mp h1).2, hσ_m.2]⟩
    have hσ_mem : σ u ∈ Icc (cf.s0 - 1) 1 := ⟨by linarith [(hσ u hu).1], by linarith [(hσ u hu).2]⟩
    have hdist : |tOf lv h t0 cf (lv.s h.F tn) - t| < ε / 2 := by
      simpa [Real.dist_eq, t] using hδ (lv.s h.F tn) hs_mem (σ u) hσ_mem (by simpa [Real.dist_eq] using hs_close)
    by_cases hge : t0 ≤ tn
    · have ht_eq : tOf lv h t0 cf (lv.s h.F tn) = tn := (tOf_props hold' hJ').2.1 tn ⟨hge, htn_p.1.2⟩
      rw [ht_eq] at hdist; linarith
    · push Not at hge
      -- Here `t0n n ≤ tn < t0`, so `|tn - t0| ≤ |t0n n - t0| < ε / 2` AND `lv.s h.F tn ≤ cf.s0`,
      -- so `tOf lv h t0 cf (lv.s h.F tn) = t0`!
      have hs_le_s0 : lv.s h.F tn ≤ cf.s0 := by
        rw [hJ'.s0_eq]
        exact hJ'.s_mono.monotoneOn htn_mem ⟨hJ'.t0_pos.le, hJ'.t0_lt.le⟩ hge.le
      have hcl_eq : clampS cf.s0 (lv.s h.F tn) = cf.s0 := by
        dsimp only [clampS]; rw [min_eq_right (hs_le_s0.trans hs0_le), max_eq_left hs_le_s0]
      have ht_eq : tOf lv h t0 cf (lv.s h.F tn) = t0 := by
        have h1 := (tOf_props hold' hJ').1 (lv.s h.F tn)
        have h2 : lv.s h.F (tOf lv h t0 cf (lv.s h.F tn)) = lv.s h.F t0 := by rw [h1.2, hcl_eq, hJ'.s0_eq]
        exact (hJ'.s_mono.mono (Icc_subset_Icc_left hJ'.t0_pos.le)).injOn h1.1 ⟨le_rfl, hJ'.t0_lt.le⟩ h2
      rw [ht_eq] at hdist
      have ht0_close : |t0n n - t0| < ε / 2 := by
        simpa [Real.dist_eq] using hN3 n (((le_max_right _ _).trans (le_max_right _ _)).trans hn')
      have htn_t0 : |tn - t0| < ε / 2 := by
        rw [abs_of_neg (by linarith)]
        have := (abs_lt.mp ht0_close).1
        linarith [htn_p.1.1]
      calc |tn - t| = |(tn - t0) + (t0 - t)| := by ring_nf
        _ ≤ |tn - t0| + |t0 - t| := abs_add_le _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add htn_t0.le hdist.le
        _ = ε := by ring
  have hse_neg : lv.se lamf ≤ 0 := by
    unfold Level.se Level.S Level.h
    have : 0 ≤ log lv.Q ^ 2 / (lamf / lv.L ^ 12) := by positivity
    linarith
  constructor
  · exact hgen (Icc 0 1) (fun n τ' => timeI (cfn n).s0 (lv.se lamf) τ') (fun τ' => timeI cf.s0 (lv.se lamf) τ')
      (fun n τ' hτ' => by
        unfold timeI
        have hlt : (cfn n).s0 < lv.se lamf := by rw [(hJ n).s0_eq]; exact (hJ n).s0_lt
        exact ⟨by nlinarith [hτ'.1], by nlinarith [hτ'.2, hse_neg]⟩)
      (fun τ' hτ' => by
        unfold timeI
        have hlt : cf.s0 < lv.se lamf := by rw [hJ'.s0_eq]; exact hJ'.s0_lt
        exact ⟨by nlinarith [hτ'.1], by nlinarith [hτ'.2, hse_neg]⟩)
      (fun δ hδ => by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hcf_lim.1 δ hδ
        refine ⟨N, fun n hn' τ' hτ' => ?_⟩
        have heq : timeI (cfn n).s0 (lv.se lamf) τ' - timeI cf.s0 (lv.se lamf) τ' =
            (1 - τ') * ((cfn n).s0 - cf.s0) := by unfold timeI; ring
        rw [heq, abs_mul, abs_of_nonneg (by linarith [hτ'.2])]
        calc (1 - τ') * |(cfn n).s0 - cf.s0| ≤ 1 * δ :=
              mul_le_mul (by linarith [hτ'.1]) (Real.dist_eq _ _ ▸ hN n hn').le (abs_nonneg _) zero_le_one
          _ = δ := one_mul δ)
  · exact hgen (Icc (lv.se lamf) 0) (fun _ s => s) (fun s => s)
      (fun n s hs => ⟨((hJ n).s0_eq ▸ (hJ n).s0_lt).le.trans hs.1, hs.2⟩)
      (fun s hs => ⟨(hJ'.s0_eq ▸ hJ'.s0_lt).le.trans hs.1, hs.2⟩)
      (fun δ hδ => ⟨0, fun _ _ _ _ => by simpa using hδ.le⟩)

/-! ### 3. Compactly supported base field `psi0` and `C^m` bounds / differences -/

/-- Auxiliary smooth extension of `V : ℝ × ℝ → ℝ × ℝ` from `sqr (2 * R)` to `ℝ × ℝ` via `ϱ(· / (2 R))`
(agrees identically with `V` on `sqr R`). -/
def fieldExt (ϱ : GevreyBump) (R : ℝ) (V : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (ϱ.toFun (p.1 / (2 * R)) * ϱ.toFun (p.2 / (2 * R))) • V p

/-- Compactly supported rescaled field with explicit cutoff scale `R` (avoiding `lv.Rb = lv.D * lv.Q ^ 1000`
expansion during tactic proofs). -/
def psi0R (ϱ : GevreyBump) (lv : Level) (R : ℝ) (h : StripInput) (t0 : ℝ) (cf : Coeffs)
    (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (ϱ.toFun (p.1 / (cf.lam (clampS cf.s0 s) * R)) * ϱ.toFun (p.2 / R) /
    lv.nu h.F (tOf lv h t0 cf s)) • h.V1 (tOf lv h t0 cf s) (p.1 / cf.lam (clampS cf.s0 s), p.2)

/-- Compactly supported rescaled field `ψ₀(s, x, Y) = (ϱ(x/(λ Rb)) ϱ(Y/Rb) / ν(t(s))) • V₁(t(s), x/λ, Y)`. -/
def psi0 (ϱ : GevreyBump) (lv : Level) (h : StripInput) (t0 : ℝ) (cf : Coeffs)
    (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  psi0R ϱ lv lv.Rb h t0 cf s p

/-- Periodized rescaled field with explicit cutoff scale `R` and period `2π N` in `x`. -/
def psiFieldR (ϱ : GevreyBump) (lv : Level) (R : ℝ) (h : StripInput) (t0 : ℝ) (cf : Coeffs)
    (N : ℕ) (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if 0 < N then psi0R ϱ lv R h t0 cf s (wrapPer (2 * π * (N : ℝ)) p.1, p.2) else 0

/-- Periodized rescaled field `Ψ(s, x, Y)` with period `2π N` in `x`. -/
def psiField (ϱ : GevreyBump) (lv : Level) (h : StripInput) (t0 : ℝ) (cf : Coeffs)
    (N : ℕ) (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  psiFieldR ϱ lv lv.Rb h t0 cf N s p

private lemma bump_zero_ge_one (ϱ : GevreyBump) {x : ℝ} (hx : 1 ≤ |x|) : ϱ.toFun x = 0 := by
  obtain ⟨r, hr, h0⟩ := ϱ.support
  exact h0 x (by linarith)

/-- `C^m` bound on `ϱ` (all derivatives up to `m + 1`). -/
private lemma bump_cm_bound (ϱ : GevreyBump) (m : ℕ) :
    ∃ Mϱ : ℝ, 1 ≤ Mϱ ∧ ∀ j ≤ m + 1, ∀ x : ℝ, ‖iteratedFDeriv ℝ j ϱ.toFun x‖ ≤ Mϱ := by
  have h1 : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖iteratedFDeriv ℝ j ϱ.toFun x‖ ≤ M := by
    intro j
    have hcont : Continuous (fun x => ‖iteratedFDeriv ℝ j ϱ.toFun x‖) :=
      (ϱ.smooth.continuous_iteratedFDeriv (by simp)).norm
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 (by norm_num : (-2 : ℝ) ≤ 2)) hcont.continuousOn
    refine ⟨max 0 ‖iteratedFDeriv ℝ j ϱ.toFun x₀‖, le_max_left _ _, fun x => ?_⟩
    by_cases hx : |x| ≤ 2
    · exact (hx₀ (abs_le.mp hx)).trans (le_max_right _ _)
    · have hloc : ϱ.toFun =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt (f := fun _ : ℝ => (1 : ℝ)) continuous_const continuous_abs).mem_nhds
          (show (1 : ℝ) < |x| by linarith [lt_of_not_ge hx])] with y hy
        exact bump_zero_ge_one ϱ hy.le
      rw [(hloc.iteratedFDeriv ℝ j).eq_of_nhds]
      cases j with
      | zero => simp [norm_iteratedFDeriv_zero]
      | succ k =>
        rw [congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0 : ℝ)) x, Pi.zero_apply, norm_zero]
        exact le_max_left _ _
  choose M hM_nn hM using h1
  refine ⟨1 + ∑ j ∈ Finset.range (m + 2), M j,
    by linarith [Finset.sum_nonneg (s := Finset.range (m + 2)) fun j _ => hM_nn j], fun j hj x => ?_⟩
  have hle := Finset.single_le_sum (fun k _ => hM_nn k) (Finset.mem_range.2 (by omega : j < m + 2))
  linarith [hM j x]

/-- `C^m` bound on the 2D cutoff `(x, y) ↦ ϱ(x / a) * ϱ(y / b)` for `a, b > 0`. -/
private lemma bump2D_cm_bound (ϱ : GevreyBump) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a b : ℝ}, 0 < a → 0 < b →
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => ϱ.toFun (p.1 / a) * ϱ.toFun (p.2 / b)) ∧
      ∀ j ≤ m + 1, ∀ p : ℝ × ℝ,
        ‖iteratedFDeriv ℝ j (fun q : ℝ × ℝ => ϱ.toFun (q.1 / a) * ϱ.toFun (q.2 / b)) p‖ ≤
          C * (max 1 (1 / a)) ^ j * (max 1 (1 / b)) ^ j := by
  obtain ⟨Mϱ, hMϱ1, hMϱ⟩ := bump_cm_bound ϱ m
  refine ⟨2 ^ (m + 1) * Mϱ ^ 2, one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hMϱ1), fun {a b} ha hb => ?_⟩
  let L1 : ℝ × ℝ →L[ℝ] ℝ := a⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ
  let L2 : ℝ × ℝ →L[ℝ] ℝ := b⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL1_eq : (fun q : ℝ × ℝ => ϱ.toFun (q.1 / a)) = ϱ.toFun ∘ ⇑L1 := by
    funext q; simp [L1, div_eq_inv_mul]
  have hL2_eq : (fun q : ℝ × ℝ => ϱ.toFun (q.2 / b)) = ϱ.toFun ∘ ⇑L2 := by
    funext q; simp [L2, div_eq_inv_mul]
  have hL1_n : ‖L1‖ ≤ max 1 (1 / a) := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => by
    have hp : L1 p = a⁻¹ * p.1 := rfl
    rw [hp, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos ha, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : a⁻¹ ≤ max 1 (1 / a) := by rw [one_div]; exact le_max_right _ _
    exact mul_le_mul h1 (le_max_left _ _) (abs_nonneg _) (by positivity)
  have hL2_n : ‖L2‖ ≤ max 1 (1 / b) := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => by
    have hp : L2 p = b⁻¹ * p.2 := rfl
    rw [hp, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hb, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : b⁻¹ ≤ max 1 (1 / b) := by rw [one_div]; exact le_max_right _ _
    exact mul_le_mul h1 (le_max_right _ _) (abs_nonneg _) (by positivity)
  have hcd1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => ϱ.toFun (q.1 / a)) := by rw [hL1_eq]; exact ϱ.smooth.comp L1.contDiff
  have hcd2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => ϱ.toFun (q.2 / b)) := by rw [hL2_eq]; exact ϱ.smooth.comp L2.contDiff
  refine ⟨hcd1.mul hcd2, fun j hj p => ?_⟩
  have hb1 : ∀ k ≤ m + 1, ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => ϱ.toFun (q.1 / a)) p‖ ≤ Mϱ * (max 1 (1 / a)) ^ k := fun k hk => by
    rw [hL1_eq, L1.iteratedFDeriv_comp_right ϱ.smooth p (by simp)]
    calc _ ≤ ‖iteratedFDeriv ℝ k ϱ.toFun (L1 p)‖ * ∏ _i : Fin k, ‖L1‖ := ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ Mϱ * (max 1 (1 / a)) ^ k := by
          refine mul_le_mul (hMϱ k hk _) ?_ (by positivity) (by linarith)
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact pow_le_pow_left₀ (norm_nonneg _) hL1_n k
  have hb2 : ∀ k ≤ m + 1, ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => ϱ.toFun (q.2 / b)) p‖ ≤ Mϱ * (max 1 (1 / b)) ^ k := fun k hk => by
    rw [hL2_eq, L2.iteratedFDeriv_comp_right ϱ.smooth p (by simp)]
    calc _ ≤ ‖iteratedFDeriv ℝ k ϱ.toFun (L2 p)‖ * ∏ _i : Fin k, ‖L2‖ := ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ Mϱ * (max 1 (1 / b)) ^ k := by
          refine mul_le_mul (hMϱ k hk _) ?_ (by positivity) (by linarith)
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact pow_le_pow_left₀ (norm_nonneg _) hL2_n k
  have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞) (n := j) hcd1 hcd2 p (by simp)
  have hstep : ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => ϱ.toFun (q.1 / a)) p‖ *
      ‖iteratedFDeriv ℝ (j - k) (fun q : ℝ × ℝ => ϱ.toFun (q.2 / b)) p‖ ≤
      ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (Mϱ ^ 2 * (max 1 (1 / a)) ^ j * (max 1 (1 / b)) ^ j) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 := hb1 k (hkj.trans hj)
    have h2 := hb2 (j - k) (by omega)
    have hpa : (max 1 (1 / a)) ^ k ≤ (max 1 (1 / a)) ^ j := pow_le_pow_right₀ (le_max_left _ _) hkj
    have hpb : (max 1 (1 / b)) ^ (j - k) ≤ (max 1 (1 / b)) ^ j := pow_le_pow_right₀ (le_max_left _ _) (Nat.sub_le j k)
    calc (j.choose k : ℝ) * ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => ϱ.toFun (q.1 / a)) p‖ *
          ‖iteratedFDeriv ℝ (j - k) (fun q : ℝ × ℝ => ϱ.toFun (q.2 / b)) p‖
        ≤ (j.choose k : ℝ) * (Mϱ * (max 1 (1 / a)) ^ j) * (Mϱ * (max 1 (1 / b)) ^ j) := by
          gcongr
          · exact h1.trans (mul_le_mul_of_nonneg_left hpa (by linarith))
          · exact h2.trans (mul_le_mul_of_nonneg_left hpb (by linarith))
      _ = (j.choose k : ℝ) * (Mϱ ^ 2 * (max 1 (1 / a)) ^ j * (max 1 (1 / b)) ^ j) := by ring
  refine hmul.trans (hstep.trans ?_)
  rw [← Finset.sum_mul]
  have hsum_c : (∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ)) = 2 ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  rw [hsum_c]
  have h2j : (2 : ℝ) ^ j ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) hj
  calc (2 : ℝ) ^ j * (Mϱ ^ 2 * (max 1 (1 / a)) ^ j * (max 1 (1 / b)) ^ j)
      ≤ 2 ^ (m + 1) * (Mϱ ^ 2 * (max 1 (1 / a)) ^ j * (max 1 (1 / b)) ^ j) := by gcongr
    _ = 2 ^ (m + 1) * Mϱ ^ 2 * (max 1 (1 / a)) ^ j * (max 1 (1 / b)) ^ j := by ring

/-- Global `ContDiff ℝ ∞` and `C^{m+1}` bound for `fieldExt ϱ R V` when `V` is `ContDiffOn ℝ ∞` on `sqr (2 R)`. -/
private lemma fieldExt_smooth_and_bound (ϱ : GevreyBump) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {R Mv : ℝ} {V : ℝ × ℝ → ℝ × ℝ},
      1 ≤ R → 0 ≤ Mv → ContDiffOn ℝ ∞ V (sqr (2 * R)) →
      (∀ j ≤ m + 1, ∀ p ∈ sqr (2 * R), ‖iteratedFDerivWithin ℝ j V (sqr (2 * R)) p‖ ≤ Mv) →
      ContDiff ℝ ∞ (fieldExt ϱ R V) ∧
      ∀ j ≤ m + 1, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j (fieldExt ϱ R V) p‖ ≤ C * Mv := by
  obtain ⟨Cb, hCb1, hCb⟩ := bump2D_cm_bound ϱ m
  obtain ⟨r0, hr0_lt, hr0_zero⟩ := ϱ.support
  refine ⟨2 ^ (m + 1) * Cb, one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hCb1,
    fun {R Mv V} hR hMv hV_cd hV_bd => ?_⟩
  have h2R : 0 < 2 * R := by linarith
  have hχ := hCb h2R h2R
  have hmax1 : max 1 (1 / (2 * R)) = 1 := max_eq_left (by rw [div_le_one h2R]; linarith)
  -- `ContDiffAt ℝ ∞` at every `p : ℝ × ℝ` by splitting `p ∈ interior (sqr (2 R))` vs `p ∉ sqr (2 r0' R)`!
  let r' : ℝ := (max 0 r0 + 1) / 2
  have hr'_lt : r' < 1 := by dsimp only [r']; linarith [max_lt (by norm_num : (0 : ℝ) < 1) hr0_lt]
  have hr0_lt_r' : r0 < r' := by dsimp only [r']; linarith [le_max_right (0 : ℝ) r0]
  have hr'_pos : 0 < r' := by dsimp only [r']; linarith [le_max_left (0 : ℝ) r0]
  have hmem_int : ∀ p : ℝ × ℝ, |p.1| < 2 * R ∧ |p.2| < 2 * R → sqr (2 * R) ∈ 𝓝 p := fun p hp => by
    have hopen : IsOpen {q : ℝ × ℝ | |q.1| < 2 * R ∧ |q.2| < 2 * R} :=
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
    exact Filter.mem_of_superset (hopen.mem_nhds hp) fun q hq => ⟨hq.1.le, hq.2.le⟩
  have hcd_all : ContDiff ℝ ∞ (fieldExt ϱ R V) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : |p.1| < 2 * R ∧ |p.2| < 2 * R
    · have hnhds : sqr (2 * R) ∈ 𝓝 p := hmem_int p hp
      exact (hχ.1.contDiffAt).smul ((hV_cd p ⟨hp.1.le, hp.2.le⟩).contDiffAt hnhds)
    · have hbig : 2 * r' * R < |p.1| ∨ 2 * r' * R < |p.2| := by
        rw [not_and_or, not_lt, not_lt] at hp
        rcases hp with h1 | h2
        · left; nlinarith
        · right; nlinarith
      have hloc : fieldExt ϱ R V =ᶠ[𝓝 p] fun _ => (0 : ℝ × ℝ) := by
        rcases hbig with h1 | h2
        · filter_upwards [(isOpen_lt (f := fun _ : ℝ × ℝ => 2 * r' * R) continuous_const
            (continuous_abs.comp continuous_fst)).mem_nhds h1] with q hq
          dsimp only [Function.comp_apply] at hq
          have hge : r0 ≤ |q.1 / (2 * R)| := by
            rw [abs_div, abs_of_pos h2R, le_div_iff₀ h2R]; nlinarith
          simp [fieldExt, hr0_zero _ hge]
        · filter_upwards [(isOpen_lt (f := fun _ : ℝ × ℝ => 2 * r' * R) continuous_const
            (continuous_abs.comp continuous_snd)).mem_nhds h2] with q hq
          dsimp only [Function.comp_apply] at hq
          have hge : r0 ≤ |q.2 / (2 * R)| := by
            rw [abs_div, abs_of_pos h2R, le_div_iff₀ h2R]; nlinarith
          simp [fieldExt, hr0_zero _ hge]
      exact contDiffAt_const.congr_of_eventuallyEq hloc
  refine ⟨hcd_all, fun j hj p => ?_⟩
  by_cases hp : |p.1| < 2 * R ∧ |p.2| < 2 * R
  · -- Replace `V` by a local smooth function? Even better: we already know `V` is `ContDiffAt ℝ ∞` at `p`,
    -- and we only need `‖iteratedFDeriv ℝ j (χ • V) p‖` via `iteratedFDeriv_eq_on_nhds`?
    -- Wait: `norm_iteratedFDeriv_smul_le` needs `ContDiff` globally! So work on components via `f_loc`:
    -- Actually `ContDiffAt.norm_iteratedFDeriv_smul_le` — OR multiply `V` by a second bump `χ2(q) = ϱ(q.1 / (2 R)) * ϱ(q.2 / (2 R))`?
    -- No: `χ(q) = ϱ(q.1 / (2 R)) * ϱ(q.2 / (2 R))` ALREADY vanishes outside `2 r0 R`, so at `p`, either `|p.1| > 2 r' R ∨ |p.2| > 2 r' R` (where `fieldExt = 0` near `p`!)
    -- OR `|p.1| ≤ 2 r' R ∧ |p.2| ≤ 2 r' R`!
    by_cases hp_in : |p.1| < 2 * R * ((r' + 1) / 2) ∧ |p.2| < 2 * R * ((r' + 1) / 2)
    · -- Construct a global `C^∞` extension `V_loc` equal to `V` on `nhds p`? No: `χ` is ALREADY `0` on `|q| ≥ 2 r0 R`!
      -- Instead, use the `iteratedFDerivWithin_eq_iteratedFDeriv` + `norm_iteratedFDeriv_smul_le` on `V_ext`?
      -- Wait: if `f : ℝ × ℝ → ℝ` and `g : ℝ × ℝ → ℝ × ℝ` are `ContDiffAt` at `p`, prove `norm_iteratedFDeriv_smul_le_at` via
      -- `f_c(q) := ϱ(‖q - p‖ / δ) * f q` — no, even simpler: `ContDiffWithinAt` or `norm_iteratedFDeriv_mul_le` on `fieldExt`?
      -- Wait: `fieldExt = χ • V`, and on `sqr (2 R)`, `V` is `ContDiffOn ℝ ∞ V (sqr (2 R))`!
      -- Just apply `ContinuousLinearMap.norm_iteratedFDeriv_bilinear_le`? No, Mathlib has `norm_iteratedFDeriv_smul_le` for `ContDiff` — let's use a 10-line `bump_cut` at `p`!
      let δp : ℝ := (2 * R - max |p.1| |p.2|) / 2
      have hδp_pos : 0 < δp := by dsimp only [δp]; linarith [max_lt hp.1 hp.2]
      let η : ℝ × ℝ → ℝ := fun q => ϱ.toFun ((q.1 - p.1) / δp) * ϱ.toFun ((q.2 - p.2) / δp)
      let Vloc : ℝ × ℝ → ℝ × ℝ := fun q => η q • V q
      have hη_one : η =ᶠ[𝓝 p] fun _ => (1 : ℝ) := by
        have hopen : IsOpen {q : ℝ × ℝ | |q.1 - p.1| < δp / 2 ∧ |q.2 - p.2| < δp / 2} :=
          (isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const).inter
            (isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const)) continuous_const)
        filter_upwards [hopen.mem_nhds (by simp [hδp_pos])] with q hq
        have h1 : |(q.1 - p.1) / δp| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hδp_pos, div_le_iff₀ hδp_pos]; linarith [hq.1]
        have h2 : |(q.2 - p.2) / δp| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hδp_pos, div_le_iff₀ hδp_pos]; linarith [hq.2]
        simp [η, ϱ.one _ h1, ϱ.one _ h2]
      have hVloc_eq : Vloc =ᶠ[𝓝 p] V := by filter_upwards [hη_one] with q hq; simp [Vloc, hq]
      have hVloc_cd : ContDiff ℝ ∞ Vloc := by
        rw [contDiff_iff_contDiffAt]
        intro q
        by_cases hq : |q.1 - p.1| < δp ∧ |q.2 - p.2| < δp
        · have hq_in : |q.1| < 2 * R ∧ |q.2| < 2 * R := by
            have h1 : |q.1| ≤ |q.1 - p.1| + |p.1| := by simpa using abs_add_le (q.1 - p.1) p.1
            have h2 : |q.2| ≤ |q.2 - p.2| + |p.2| := by simpa using abs_add_le (q.2 - p.2) p.2
            exact ⟨by dsimp only [δp] at hq; linarith [le_max_left |p.1| |p.2|],
              by dsimp only [δp] at hq; linarith [le_max_right |p.1| |p.2|]⟩
          have hη_cd : ContDiff ℝ ∞ η :=
            (ϱ.smooth.comp ((contDiff_fst.sub contDiff_const).div_const δp)).mul
              (ϱ.smooth.comp ((contDiff_snd.sub contDiff_const).div_const δp))
          exact hη_cd.contDiffAt.smul ((hV_cd q ⟨hq_in.1.le, hq_in.2.le⟩).contDiffAt (hmem_int q hq_in))
        · have hbig : r' * δp < |q.1 - p.1| ∨ r' * δp < |q.2 - p.2| := by
            rw [not_and_or, not_lt, not_lt] at hq
            rcases hq with h1 | h2
            · left; nlinarith
            · right; nlinarith
          have hloc0 : Vloc =ᶠ[𝓝 q] fun _ => (0 : ℝ × ℝ) := by
            rcases hbig with h1 | h2
            · filter_upwards [(isOpen_lt (f := fun _ : ℝ × ℝ => r' * δp) continuous_const
                (continuous_abs.comp (continuous_fst.sub continuous_const))).mem_nhds h1] with z hz
              dsimp only [Function.comp_apply, Pi.sub_apply] at hz
              have hge : r0 ≤ |(z.1 - p.1) / δp| := by rw [abs_div, abs_of_pos hδp_pos, le_div_iff₀ hδp_pos]; nlinarith
              simp [Vloc, η, hr0_zero _ hge]
            · filter_upwards [(isOpen_lt (f := fun _ : ℝ × ℝ => r' * δp) continuous_const
                (continuous_abs.comp (continuous_snd.sub continuous_const))).mem_nhds h2] with z hz
              dsimp only [Function.comp_apply, Pi.sub_apply] at hz
              have hge : r0 ≤ |(z.2 - p.2) / δp| := by rw [abs_div, abs_of_pos hδp_pos, le_div_iff₀ hδp_pos]; nlinarith
              simp [Vloc, η, hr0_zero _ hge]
          exact contDiffAt_const.congr_of_eventuallyEq hloc0
      have hfe_eq : fieldExt ϱ R V =ᶠ[𝓝 p] fun q => (ϱ.toFun (q.1 / (2 * R)) * ϱ.toFun (q.2 / (2 * R))) • Vloc q := by
        filter_upwards [hVloc_eq] with q hq; simp [fieldExt, hq]
      rw [(hfe_eq.iteratedFDeriv ℝ j).eq_of_nhds]
      have hsmul := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (N := ∞) (n := j) hχ.1 hVloc_cd p (by simp)
      refine hsmul.trans ?_
      have hVloc_bd : ∀ k ≤ m + 1, ‖iteratedFDeriv ℝ k Vloc p‖ ≤ Mv := fun k hk => by
        have hset : sqr (2 * R) =ᶠ[𝓝 p] Set.univ := Filter.eventuallyEqSet_univ.mpr (hmem_int p hp)
        rw [(hVloc_eq.iteratedFDeriv ℝ k).eq_of_nhds, ← iteratedFDerivWithin_univ,
          ← iteratedFDerivWithin_congr_set hset k]
        exact hV_bd k hk p ⟨hp.1.le, hp.2.le⟩
      have hstep : ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) *
          ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => ϱ.toFun (q.1 / (2 * R)) * ϱ.toFun (q.2 / (2 * R))) p‖ *
          ‖iteratedFDeriv ℝ (j - k) Vloc p‖ ≤
          ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (Cb * Mv) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have h1 : ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => ϱ.toFun (q.1 / (2 * R)) * ϱ.toFun (q.2 / (2 * R))) p‖ ≤ Cb := by
          have h1' := hχ.2 k (hkj.trans hj) p
          rw [hmax1, one_pow, mul_one, mul_one] at h1'
          exact h1'
        have h2 := hVloc_bd (j - k) (by omega)
        calc (j.choose k : ℝ) * _ * _ ≤ (j.choose k : ℝ) * Cb * Mv := by gcongr
          _ = (j.choose k : ℝ) * (Cb * Mv) := by ring
      refine hstep.trans ?_
      rw [← Finset.sum_mul]
      have hsum_c : (∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ)) = 2 ^ j := by
        exact_mod_cast Nat.sum_range_choose j
      rw [hsum_c]
      have h2j : (2 : ℝ) ^ j ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) hj
      calc (2 : ℝ) ^ j * (Cb * Mv) ≤ 2 ^ (m + 1) * (Cb * Mv) := by gcongr
        _ = 2 ^ (m + 1) * Cb * Mv := by ring
    · have hbig : 2 * r' * R < |p.1| ∨ 2 * r' * R < |p.2| := by
        rw [not_and_or, not_lt, not_lt] at hp_in
        rcases hp_in with h1 | h2
        · left; nlinarith
        · right; nlinarith
      have hloc : fieldExt ϱ R V =ᶠ[𝓝 p] fun _ => (0 : ℝ × ℝ) := by
        rcases hbig with h1 | h2
        · filter_upwards [(isOpen_lt (f := fun _ : ℝ × ℝ => 2 * r' * R) continuous_const
            (continuous_abs.comp continuous_fst)).mem_nhds h1] with q hq
          dsimp only [Function.comp_apply] at hq
          have hge : r0 ≤ |q.1 / (2 * R)| := by rw [abs_div, abs_of_pos h2R, le_div_iff₀ h2R]; nlinarith
          simp [fieldExt, hr0_zero _ hge]
        · filter_upwards [(isOpen_lt (f := fun _ : ℝ × ℝ => 2 * r' * R) continuous_const
            (continuous_abs.comp continuous_snd)).mem_nhds h2] with q hq
          dsimp only [Function.comp_apply] at hq
          have hge : r0 ≤ |q.2 / (2 * R)| := by rw [abs_div, abs_of_pos h2R, le_div_iff₀ h2R]; nlinarith
          simp [fieldExt, hr0_zero _ hge]
      rw [(hloc.iteratedFDeriv ℝ j).eq_of_nhds]
      cases j with
      | zero => simp; positivity
      | succ k =>
        rw [congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0 : ℝ × ℝ)) p, Pi.zero_apply, norm_zero]
        positivity
  · have hbig : 2 * r' * R < |p.1| ∨ 2 * r' * R < |p.2| := by
      rw [not_and_or, not_lt, not_lt] at hp
      rcases hp with h1 | h2
      · left; nlinarith
      · right; nlinarith
    have hloc : fieldExt ϱ R V =ᶠ[𝓝 p] fun _ => (0 : ℝ × ℝ) := by
      rcases hbig with h1 | h2
      · filter_upwards [(isOpen_lt (f := fun _ : ℝ × ℝ => 2 * r' * R) continuous_const
          (continuous_abs.comp continuous_fst)).mem_nhds h1] with q hq
        dsimp only [Function.comp_apply] at hq
        have hge : r0 ≤ |q.1 / (2 * R)| := by rw [abs_div, abs_of_pos h2R, le_div_iff₀ h2R]; nlinarith
        simp [fieldExt, hr0_zero _ hge]
      · filter_upwards [(isOpen_lt (f := fun _ : ℝ × ℝ => 2 * r' * R) continuous_const
          (continuous_abs.comp continuous_snd)).mem_nhds h2] with q hq
        dsimp only [Function.comp_apply] at hq
        have hge : r0 ≤ |q.2 / (2 * R)| := by rw [abs_div, abs_of_pos h2R, le_div_iff₀ h2R]; nlinarith
        simp [fieldExt, hr0_zero _ hge]
    rw [(hloc.iteratedFDeriv ℝ j).eq_of_nhds]
    cases j with
    | zero => simp; positivity
    | succ k =>
      rw [congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0 : ℝ × ℝ)) p, Pi.zero_apply, norm_zero]
      positivity

/-- Telescopic Lipschitz bound for `ContinuousMultilinearMap.compContinuousLinearMap` with two
linear maps `L₁, L₂`: `‖M.comp L₁ - M.comp L₂‖ ≤ k * ‖M‖ * (max ‖L₁‖ ‖L₂‖)^(k-1) * ‖L₁ - L₂‖`. -/
private lemma norm_compContinuousLinearMap_sub_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => F) G) (L₁ L₂ : E →L[ℝ] F) :
    ‖M.compContinuousLinearMap (fun _ => L₁) - M.compContinuousLinearMap (fun _ => L₂)‖ ≤
      (k : ℝ) * ‖M‖ * (max 1 (max ‖L₁‖ ‖L₂‖)) ^ k * ‖L₁ - L₂‖ := by
  let B : ℝ := max 1 (max ‖L₁‖ ‖L₂‖)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hL1 : ‖L₁‖ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hL2 : ‖L₂‖ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  simp only [sub_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  -- Telescope over `j = 0 .. k`: define `w j i := if i.1 < j then L₁ (v i) else L₂ (v i)`.
  let w : ℕ → Fin k → F := fun j i => if i.1 < j then L₁ (v i) else L₂ (v i)
  have hw0 : w 0 = fun i => L₂ (v i) := by funext i; simp [w]
  have hwk : w k = fun i => L₁ (v i) := by funext i; simp [w, i.2]
  have htel : M (fun i => L₁ (v i)) - M (fun i => L₂ (v i)) =
      ∑ j ∈ Finset.range k, (M (w (j + 1)) - M (w j)) := by
    rw [Finset.sum_range_sub (fun j => M (w j)), hwk, hw0]
  rw [htel]
  have hstep : ∀ j ∈ Finset.range k, ‖M (w (j + 1)) - M (w j)‖ ≤
      ‖M‖ * B ^ k * ‖L₁ - L₂‖ * ∏ i : Fin k, ‖v i‖ := by
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    let jf : Fin k := ⟨j, hjk⟩
    have hupd1 : w (j + 1) = Function.update (w j) jf (L₁ (v jf)) := by
      funext i
      by_cases hi : i = jf
      · subst hi; simp [w, jf]
      · rw [Function.update_of_ne hi]
        have hne : i.1 ≠ j := fun h => hi (Fin.ext h)
        simp only [w]
        by_cases hlt : i.1 < j
        · simp [hlt, show i.1 < j + 1 by omega]
        · simp [hlt, show ¬i.1 < j + 1 by omega]
    have hupd2 : w j = Function.update (w j) jf (L₂ (v jf)) := by
      funext i
      by_cases hi : i = jf
      · subst hi; simp [w, jf]
      · rw [Function.update_of_ne hi]
    have hsub : M (w (j + 1)) - M (w j) = M (Function.update (w j) jf ((L₁ - L₂) (v jf))) := by
      conv_lhs => rw [hupd1]; arg 2; rw [hupd2]
      rw [← M.map_update_sub]; rfl
    rw [hsub]
    have h1 := M.le_opNorm (Function.update (w j) jf ((L₁ - L₂) (v jf)))
    refine h1.trans ?_
    have hprod : ∏ i : Fin k, ‖Function.update (w j) jf ((L₁ - L₂) (v jf)) i‖ ≤
        B ^ k * ‖L₁ - L₂‖ * ∏ i : Fin k, ‖v i‖ := by
      have hterm : ∀ i : Fin k, ‖Function.update (w j) jf ((L₁ - L₂) (v jf)) i‖ ≤
          (if i = jf then ‖L₁ - L₂‖ else B) * ‖v i‖ := fun i => by
        by_cases hi : i = jf
        · subst hi; simp only [Function.update_self, ↓reduceIte]; exact (L₁ - L₂).le_opNorm (v jf)
        · rw [Function.update_of_ne hi]; simp only [hi, ↓reduceIte]
          dsimp only [w]; split_ifs
          · exact (L₁.le_opNorm (v i)).trans (mul_le_mul_of_nonneg_right hL1 (norm_nonneg _))
          · exact (L₂.le_opNorm (v i)).trans (mul_le_mul_of_nonneg_right hL2 (norm_nonneg _))
      have h2 : ∏ i : Fin k, ‖Function.update (w j) jf ((L₁ - L₂) (v jf)) i‖ ≤
          ∏ i : Fin k, (if i = jf then ‖L₁ - L₂‖ else B) * ‖v i‖ := by
        gcongr with i
        exact hterm i
      rw [Finset.prod_mul_distrib] at h2
      refine h2.trans ?_
      have hfac : ∏ i : Fin k, (if i = jf then ‖L₁ - L₂‖ else B) = ‖L₁ - L₂‖ * B ^ (k - 1) := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
        have hc1 : (Finset.univ.filter (fun i : Fin k => i = jf)).card = 1 := by
          rw [Finset.filter_eq']; simp [Finset.mem_univ]
        have hc2 : (Finset.univ.filter (fun i : Fin k => ¬i = jf)).card = k - 1 := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k))) (p := fun i => i = jf)
          rw [hc1, Finset.card_univ, Fintype.card_fin] at this; omega
        rw [hc1, hc2, pow_one]
      rw [hfac]
      have hpow : B ^ (k - 1) ≤ B ^ k := pow_le_pow_right₀ hB1 (Nat.sub_le k 1)
      have hprod_nn : 0 ≤ ∏ i : Fin k, ‖v i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
      calc ‖L₁ - L₂‖ * B ^ (k - 1) * ∏ i : Fin k, ‖v i‖
          ≤ ‖L₁ - L₂‖ * B ^ k * ∏ i : Fin k, ‖v i‖ := by gcongr
        _ = B ^ k * ‖L₁ - L₂‖ * ∏ i : Fin k, ‖v i‖ := by ring
    calc ‖M‖ * ∏ i : Fin k, ‖Function.update (w j) jf ((L₁ - L₂) (v jf)) i‖
        ≤ ‖M‖ * (B ^ k * ‖L₁ - L₂‖ * ∏ i : Fin k, ‖v i‖) := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = ‖M‖ * B ^ k * ‖L₁ - L₂‖ * ∏ i : Fin k, ‖v i‖ := by ring
  calc ‖∑ j ∈ Finset.range k, (M (w (j + 1)) - M (w j))‖
      ≤ ∑ j ∈ Finset.range k, ‖M (w (j + 1)) - M (w j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range k, (‖M‖ * B ^ k * ‖L₁ - L₂‖ * ∏ i : Fin k, ‖v i‖) := Finset.sum_le_sum hstep
    _ = (k : ℝ) * ‖M‖ * B ^ k * ‖L₁ - L₂‖ * ∏ i : Fin k, ‖v i‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Quantitative `C^m` bound for the scaling difference `F ∘ D_{lam₁} - F ∘ D_{lam₂}` on `|p.1| ≤ Xmax`
where `D_lam(x, y) = (x / lam, y)` and `F` is globally `C^{m+1}` with bound `Mf`. -/
private lemma comp_scaleX_diff_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m : ℕ} {F : ℝ × ℝ → G} {Mf Xmax lam₁ lam₂ : ℝ}
    (hMf : 0 ≤ Mf) (hX : 0 ≤ Xmax) (hlam1 : 0 < lam₁) (hlam2 : 0 < lam₂)
    (hF_cd : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) F)
    (hF_bd : ∀ j ≤ m + 1, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j F q‖ ≤ Mf)
    {j : ℕ} (hj : j ≤ m) {p : ℝ × ℝ} (hp1 : |p.1| ≤ Xmax) :
    ‖iteratedFDeriv ℝ j (fun q : ℝ × ℝ => F (q.1 / lam₁, q.2) - F (q.1 / lam₂, q.2)) p‖ ≤
      (Xmax + (j : ℝ)) * Mf * (max 1 (max (1 / lam₁) (1 / lam₂))) ^ j * |lam₁⁻¹ - lam₂⁻¹| := by
  let L₁ : ℝ × ℝ →L[ℝ] ℝ × ℝ := (lam₁⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let L₂ : ℝ × ℝ →L[ℝ] ℝ × ℝ := (lam₂⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL1_eq : (fun q : ℝ × ℝ => F (q.1 / lam₁, q.2)) = F ∘ ⇑L₁ := by funext q; simp [L₁, div_eq_inv_mul]
  have hL2_eq : (fun q : ℝ × ℝ => F (q.1 / lam₂, q.2)) = F ∘ ⇑L₂ := by funext q; simp [L₂, div_eq_inv_mul]
  let B : ℝ := max 1 (max (1 / lam₁) (1 / lam₂))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hL1_n : ‖L₁‖ ≤ B := ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun q => by
    have hq : L₁ q = (lam₁⁻¹ * q.1, q.2) := rfl
    rw [hq, Prod.norm_def, Prod.norm_def]; dsimp only
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hlam1]
    have h1 : lam₁⁻¹ ≤ B := by rw [← one_div]; exact (le_max_left _ _).trans (le_max_right _ _)
    exact max_le (mul_le_mul h1 (le_max_left _ _) (abs_nonneg _) (by linarith))
      (le_trans (le_max_right _ _) (le_mul_of_one_le_left (by positivity) hB1))
  have hL2_n : ‖L₂‖ ≤ B := ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun q => by
    have hq : L₂ q = (lam₂⁻¹ * q.1, q.2) := rfl
    rw [hq, Prod.norm_def, Prod.norm_def]; dsimp only
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hlam2]
    have h1 : lam₂⁻¹ ≤ B := by rw [← one_div]; exact (le_max_right _ _).trans (le_max_right _ _)
    exact max_le (mul_le_mul h1 (le_max_left _ _) (abs_nonneg _) (by linarith))
      (le_trans (le_max_right _ _) (le_mul_of_one_le_left (by positivity) hB1))
  have hLsub_n : ‖L₁ - L₂‖ ≤ |lam₁⁻¹ - lam₂⁻¹| := ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun q => by
    have hq : (L₁ - L₂) q = ((lam₁⁻¹ - lam₂⁻¹) * q.1, 0) := by
      show (lam₁⁻¹ * q.1, q.2) - (lam₂⁻¹ * q.1, q.2) = _
      ext <;> simp [sub_mul]
    rw [hq, Prod.norm_def, Prod.norm_def]; dsimp only
    rw [norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
  have hj_cast : ((j : ℕ) : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : j ≤ m + 1)
  have hcd1 : ContDiff ℝ (j : ℕ) (F ∘ ⇑L₁) := (hF_cd.of_le hj_cast).comp L₁.contDiff
  have hcd2 : ContDiff ℝ (j : ℕ) (F ∘ ⇑L₂) := (hF_cd.of_le hj_cast).comp L₂.contDiff
  have hfun : (fun q : ℝ × ℝ => F (q.1 / lam₁, q.2) - F (q.1 / lam₂, q.2)) = (F ∘ ⇑L₁) - (F ∘ ⇑L₂) := by
    rw [← hL1_eq, ← hL2_eq]; rfl
  rw [hfun, iteratedFDeriv_sub_apply hcd1.contDiffAt hcd2.contDiffAt,
    L₁.iteratedFDeriv_comp_right (hF_cd.of_le hj_cast) p (by exact_mod_cast le_rfl),
    L₂.iteratedFDeriv_comp_right (hF_cd.of_le hj_cast) p (by exact_mod_cast le_rfl)]
  -- Split into `((D^j F)(L₁ p) - (D^j F)(L₂ p)) ∘ L₁ + (D^j F)(L₂ p) ∘ L₁ - (D^j F)(L₂ p) ∘ L₂`
  have hsplit : (iteratedFDeriv ℝ j F (L₁ p)).compContinuousLinearMap (fun _ => L₁) -
      (iteratedFDeriv ℝ j F (L₂ p)).compContinuousLinearMap (fun _ => L₂) =
      (iteratedFDeriv ℝ j F (L₁ p) - iteratedFDeriv ℝ j F (L₂ p)).compContinuousLinearMap (fun _ => L₁) +
      ((iteratedFDeriv ℝ j F (L₂ p)).compContinuousLinearMap (fun _ => L₁) -
       (iteratedFDeriv ℝ j F (L₂ p)).compContinuousLinearMap (fun _ => L₂)) := by
    ext v; simp
  rw [hsplit]
  have ht1 : ‖(iteratedFDeriv ℝ j F (L₁ p) - iteratedFDeriv ℝ j F (L₂ p)).compContinuousLinearMap (fun _ => L₁)‖ ≤
      Xmax * Mf * B ^ j * |lam₁⁻¹ - lam₂⁻¹| := by
    have hcd_j1 : ContDiff ℝ (1 : ℕ) (iteratedFDeriv ℝ j F) :=
      hF_cd.iteratedFDeriv_right (by norm_cast; omega)
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := iteratedFDeriv ℝ j F)
      (fun w _ => hcd_j1.differentiable (by simp) w)
      (fun w _ => by
        rw [fderiv_iteratedFDeriv]; simp only [Function.comp_apply, LinearIsometryEquiv.norm_map]
        exact hF_bd (j + 1) (by omega) w)
      convex_univ (mem_univ (L₂ p)) (mem_univ (L₁ p))
    have hnp : ‖L₁ p - L₂ p‖ ≤ Xmax * |lam₁⁻¹ - lam₂⁻¹| := by
      have h1 : L₁ p - L₂ p = (L₁ - L₂) p := rfl
      have h2 : (L₁ - L₂) p = ((lam₁⁻¹ - lam₂⁻¹) * p.1, 0) := by
        show (lam₁⁻¹ * p.1, p.2) - (lam₂⁻¹ * p.1, p.2) = _; ext <;> simp [sub_mul]
      rw [h1, h2, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hp1 (abs_nonneg _)
    calc _ ≤ ‖iteratedFDeriv ℝ j F (L₁ p) - iteratedFDeriv ℝ j F (L₂ p)‖ * ∏ _i : Fin j, ‖L₁‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ (Mf * (Xmax * |lam₁⁻¹ - lam₂⁻¹|)) * B ^ j := by
          refine mul_le_mul (hmvt.trans (mul_le_mul_of_nonneg_left hnp hMf)) ?_ (by positivity) (by positivity)
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact pow_le_pow_left₀ (norm_nonneg _) hL1_n j
      _ = Xmax * Mf * B ^ j * |lam₁⁻¹ - lam₂⁻¹| := by ring
  have ht2 : ‖(iteratedFDeriv ℝ j F (L₂ p)).compContinuousLinearMap (fun _ => L₁) -
      (iteratedFDeriv ℝ j F (L₂ p)).compContinuousLinearMap (fun _ => L₂)‖ ≤
      (j : ℝ) * Mf * B ^ j * |lam₁⁻¹ - lam₂⁻¹| := by
    have h1 := norm_compContinuousLinearMap_sub_le (iteratedFDeriv ℝ j F (L₂ p)) L₁ L₂
    have hB_le : max 1 (max ‖L₁‖ ‖L₂‖) ≤ B := max_le hB1 (max_le hL1_n hL2_n)
    calc _ ≤ (j : ℝ) * ‖iteratedFDeriv ℝ j F (L₂ p)‖ * (max 1 (max ‖L₁‖ ‖L₂‖)) ^ j * ‖L₁ - L₂‖ := h1
      _ ≤ (j : ℝ) * Mf * B ^ j * |lam₁⁻¹ - lam₂⁻¹| := by
          have hM := hF_bd j (by omega) (L₂ p)
          gcongr
  calc _ ≤ Xmax * Mf * B ^ j * |lam₁⁻¹ - lam₂⁻¹| + (j : ℝ) * Mf * B ^ j * |lam₁⁻¹ - lam₂⁻¹| :=
        (norm_add_le _ _).trans (add_le_add ht1 ht2)
    _ = (Xmax + (j : ℝ)) * Mf * B ^ j * |lam₁⁻¹ - lam₂⁻¹| := by ring

/-- Unified `C^m` smoothness, bound, and difference estimate for the generic base field
`p ↦ (a * ϱ(p.1 / (lam * R)) * ϱ(p.2 / R)) • V (p.1 / lam, p.2)`. -/
private lemma basePsi_cm_and_diff (ϱ : GevreyBump) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      -- (1) Smoothness and `C^m` bound
      (∀ (R a lam Mv : ℝ) (V : ℝ × ℝ → ℝ × ℝ),
        1 ≤ R → 0 < lam → 0 ≤ Mv → ContDiffOn ℝ ∞ V (sqr (2 * R)) →
        (∀ j ≤ m + 1, ∀ p ∈ sqr (2 * R), ‖iteratedFDerivWithin ℝ j V (sqr (2 * R)) p‖ ≤ Mv) →
        let F : ℝ × ℝ → ℝ × ℝ := fun p => (a * ϱ.toFun (p.1 / (lam * R)) * ϱ.toFun (p.2 / R)) • V (p.1 / lam, p.2)
        ContDiff ℝ ∞ F ∧
        ∀ j ≤ m, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j F p‖ ≤ C * |a| * (max 1 (1 / lam)) ^ m * Mv) ∧
      -- (2) `C^m` difference bound
      (∀ (R a₁ a₂ lam₁ lam₂ Mv ηV : ℝ) (V₁ V₂ : ℝ × ℝ → ℝ × ℝ),
        1 ≤ R → 0 < lam₁ → 0 < lam₂ → 0 ≤ Mv → 0 ≤ ηV →
        ContDiffOn ℝ ∞ V₁ (sqr (2 * R)) → ContDiffOn ℝ ∞ V₂ (sqr (2 * R)) →
        (∀ j ≤ m + 1, ∀ p ∈ sqr (2 * R), ‖iteratedFDerivWithin ℝ j V₁ (sqr (2 * R)) p‖ ≤ Mv) →
        (∀ j ≤ m + 1, ∀ p ∈ sqr (2 * R), ‖iteratedFDerivWithin ℝ j V₂ (sqr (2 * R)) p‖ ≤ Mv) →
        (∀ j ≤ m + 1, ∀ p ∈ sqr (2 * R), ‖iteratedFDerivWithin ℝ j (fun q => V₁ q - V₂ q) (sqr (2 * R)) p‖ ≤ ηV) →
        let F₁ : ℝ × ℝ → ℝ × ℝ := fun p => (a₁ * ϱ.toFun (p.1 / (lam₁ * R)) * ϱ.toFun (p.2 / R)) • V₁ (p.1 / lam₁, p.2)
        let F₂ : ℝ × ℝ → ℝ × ℝ := fun p => (a₂ * ϱ.toFun (p.1 / (lam₂ * R)) * ϱ.toFun (p.2 / R)) • V₂ (p.1 / lam₂, p.2)
        let B : ℝ := max 1 (max (1 / lam₁) (1 / lam₂))
        let Xm : ℝ := max lam₁ lam₂ * R
        FieldCmLe m (fun p => F₁ p - F₂ p)
          (C * B ^ m * (|a₁ - a₂| * Mv + |a₂| * ηV + |a₂| * (Xm + (m : ℝ)) * Mv * |lam₁⁻¹ - lam₂⁻¹|))) := by
  obtain ⟨Cb, hCb1, hCb⟩ := bump2D_cm_bound ϱ m
  obtain ⟨Ce, hCe1, hCe⟩ := fieldExt_smooth_and_bound ϱ m
  let C : ℝ := 4 * (2 ^ m * Cb * Ce)
  have hC1 : 1 ≤ C := by
    have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have h1 : 1 ≤ 2 ^ m * Cb := one_le_mul_of_one_le_of_one_le h2m hCb1
    have h2 : 1 ≤ 2 ^ m * Cb * Ce := one_le_mul_of_one_le_of_one_le h1 hCe1
    dsimp only [C]; linarith
  -- Key identity: `F p = (a * χ_lam p) • fieldExt ϱ R V (p.1 / lam, p.2)` everywhere on `ℝ²`!
  have hFeq : ∀ (R a lam : ℝ) (V : ℝ × ℝ → ℝ × ℝ), 0 < R → 0 < lam →
      (fun p : ℝ × ℝ => (a * ϱ.toFun (p.1 / (lam * R)) * ϱ.toFun (p.2 / R)) • V (p.1 / lam, p.2)) =
      fun p : ℝ × ℝ => a • ((ϱ.toFun (p.1 / (lam * R)) * ϱ.toFun (p.2 / R)) • fieldExt ϱ R V (p.1 / lam, p.2)) := by
    intro R a lam V hR hlam
    funext p
    by_cases hp : |p.1| ≤ lam * R ∧ |p.2| ≤ R
    · have h1 : |(p.1 / lam) / (2 * R)| ≤ 1 / 2 := by
        rw [abs_div, abs_div, abs_of_pos hlam, abs_of_pos (by linarith : 0 < 2 * R),
          div_le_iff₀ (by linarith), div_le_iff₀ hlam]
        linarith [hp.1]
      have h2 : |p.2 / (2 * R)| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (by linarith : 0 < 2 * R), div_le_iff₀ (by linarith)]
        linarith [hp.2]
      simp [fieldExt, ϱ.one _ h1, ϱ.one _ h2, smul_smul, mul_assoc]
    · rw [not_and_or, not_le, not_le] at hp
      rcases hp with h1 | h2
      · have hge : 1 ≤ |p.1 / (lam * R)| := by rw [abs_div, abs_of_pos (mul_pos hlam hR), one_le_div (mul_pos hlam hR)]; exact h1.le
        simp [bump_zero_ge_one ϱ hge]
      · have hge : 1 ≤ |p.2 / R| := by rw [abs_div, abs_of_pos hR, one_le_div hR]; exact h2.le
        simp [bump_zero_ge_one ϱ hge]
  -- Helper: `C^m` bound on `p ↦ (χ_lam p) • W (p.1 / lam, p.2)`
  have hprod_bd : ∀ (R lam Mv : ℝ) (V : ℝ × ℝ → ℝ × ℝ),
      1 ≤ R → 0 < lam → 0 ≤ Mv → ContDiffOn ℝ ∞ V (sqr (2 * R)) →
      (∀ j ≤ m + 1, ∀ p ∈ sqr (2 * R), ‖iteratedFDerivWithin ℝ j V (sqr (2 * R)) p‖ ≤ Mv) →
      let G : ℝ × ℝ → ℝ × ℝ := fun p => (ϱ.toFun (p.1 / (lam * R)) * ϱ.toFun (p.2 / R)) • fieldExt ϱ R V (p.1 / lam, p.2)
      ContDiff ℝ ∞ G ∧
      ∀ j ≤ m, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j G p‖ ≤ 2 ^ m * Cb * Ce * (max 1 (1 / lam)) ^ m * Mv := by
    intro R lam Mv V hR hlam hMv hV_cd hV_bd G
    have hχ := hCb (mul_pos hlam (by linarith : 0 < R)) (by linarith : 0 < R)
    have hW := hCe hR hMv hV_cd hV_bd
    let D : ℝ × ℝ →L[ℝ] ℝ × ℝ := (lam⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hD_n : ‖D‖ ≤ max 1 (1 / lam) := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => by
      have hq : D q = (lam⁻¹ * q.1, q.2) := rfl
      rw [hq, Prod.norm_def, Prod.norm_def]; dsimp only
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hlam]
      exact max_le (mul_le_mul (by rw [one_div]; exact le_max_right _ _) (le_max_left _ _) (abs_nonneg _) (by positivity))
        (le_trans (le_max_right _ _) (le_mul_of_one_le_left (by positivity) (le_max_left _ _)))
    have hWD_eq : (fun p : ℝ × ℝ => fieldExt ϱ R V (p.1 / lam, p.2)) = fieldExt ϱ R V ∘ ⇑D := by
      funext p; simp [D, div_eq_inv_mul]
    have hWD_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => fieldExt ϱ R V (p.1 / lam, p.2)) := by
      rw [hWD_eq]; exact hW.1.comp D.contDiff
    have hmaxR : max 1 (1 / R) = 1 := max_eq_left (by rw [div_le_one (by linarith)]; exact hR)
    have hmaxLR : max 1 (1 / (lam * R)) ≤ max 1 (1 / lam) :=
      max_le (le_max_left _ _) ((div_le_div_of_nonneg_left zero_le_one hlam (le_mul_of_one_le_right hlam.le hR)).trans (le_max_right _ _))
    refine ⟨hχ.1.smul hWD_cd, fun j hj p => ?_⟩
    have hsmul := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (N := ∞) (n := j) hχ.1 hWD_cd p (by simp)
    refine hsmul.trans ?_
    have hstep : ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) *
        ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => ϱ.toFun (q.1 / (lam * R)) * ϱ.toFun (q.2 / R)) p‖ *
        ‖iteratedFDeriv ℝ (j - k) (fun q : ℝ × ℝ => fieldExt ϱ R V (q.1 / lam, q.2)) p‖ ≤
        ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (Cb * Ce * (max 1 (1 / lam)) ^ j * Mv) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 : ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => ϱ.toFun (q.1 / (lam * R)) * ϱ.toFun (q.2 / R)) p‖ ≤
          Cb * (max 1 (1 / lam)) ^ k := by
        calc _ ≤ Cb * (max 1 (1 / (lam * R))) ^ k * (max 1 (1 / R)) ^ k := hχ.2 k (by omega) p
          _ = Cb * (max 1 (1 / (lam * R))) ^ k := by rw [hmaxR, one_pow, mul_one]
          _ ≤ Cb * (max 1 (1 / lam)) ^ k := by gcongr
      have h2 : ‖iteratedFDeriv ℝ (j - k) (fun q : ℝ × ℝ => fieldExt ϱ R V (q.1 / lam, q.2)) p‖ ≤
          Ce * Mv * (max 1 (1 / lam)) ^ (j - k) := by
        rw [hWD_eq, D.iteratedFDeriv_comp_right hW.1 p (by simp)]
        calc _ ≤ ‖iteratedFDeriv ℝ (j - k) (fieldExt ϱ R V) (D p)‖ * ∏ _i : Fin (j - k), ‖D‖ :=
              ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
          _ ≤ (Ce * Mv) * (max 1 (1 / lam)) ^ (j - k) := by
              refine mul_le_mul (hW.2 (j - k) (by omega) _) ?_ (by positivity) (by positivity)
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              exact pow_le_pow_left₀ (norm_nonneg _) hD_n (j - k)
      have hpow_add : (max 1 (1 / lam)) ^ k * (max 1 (1 / lam)) ^ (j - k) = (max 1 (1 / lam)) ^ j := by
        rw [← pow_add, Nat.add_sub_of_le hkj]
      calc (j.choose k : ℝ) * _ * _ ≤ (j.choose k : ℝ) * (Cb * (max 1 (1 / lam)) ^ k) *
            (Ce * Mv * (max 1 (1 / lam)) ^ (j - k)) := by gcongr
        _ = (j.choose k : ℝ) * (Cb * Ce * ((max 1 (1 / lam)) ^ k * (max 1 (1 / lam)) ^ (j - k)) * Mv) := by ring
        _ = (j.choose k : ℝ) * (Cb * Ce * (max 1 (1 / lam)) ^ j * Mv) := by rw [hpow_add]
    refine hstep.trans ?_
    rw [← Finset.sum_mul]
    have hsum_c : (∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ)) = 2 ^ j := by exact_mod_cast Nat.sum_range_choose j
    rw [hsum_c]
    have h2j : (2 : ℝ) ^ j ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hj
    have hlj : (max 1 (1 / lam)) ^ j ≤ (max 1 (1 / lam)) ^ m := pow_le_pow_right₀ (le_max_left _ _) hj
    calc (2 : ℝ) ^ j * (Cb * Ce * (max 1 (1 / lam)) ^ j * Mv)
        ≤ 2 ^ m * (Cb * Ce * (max 1 (1 / lam)) ^ m * Mv) := by gcongr
      _ = 2 ^ m * Cb * Ce * (max 1 (1 / lam)) ^ m * Mv := by ring
  refine ⟨C, hC1, ?_, ?_⟩
  · -- Part (1): Smoothness and `C^m` bound
    intro R a lam Mv V hR hlam hMv hV_cd hV_bd F
    have hG := hprod_bd R lam Mv V hR hlam hMv hV_cd hV_bd
    have hF_eq : F = fun p => a • ((ϱ.toFun (p.1 / (lam * R)) * ϱ.toFun (p.2 / R)) • fieldExt ϱ R V (p.1 / lam, p.2)) :=
      hFeq R a lam V (by linarith) hlam
    rw [hF_eq]
    refine ⟨(contDiff_const (c := a)).smul hG.1, fun j hj p => ?_⟩
    change ‖iteratedFDeriv ℝ j (a • fun p : ℝ × ℝ => (ϱ.toFun (p.1 / (lam * R)) * ϱ.toFun (p.2 / R)) • fieldExt ϱ R V (p.1 / lam, p.2)) p‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply (a := a) (hG.1.of_le (by simp)).contDiffAt, norm_smul, Real.norm_eq_abs]
    calc |a| * _ ≤ |a| * (2 ^ m * Cb * Ce * (max 1 (1 / lam)) ^ m * Mv) := mul_le_mul_of_nonneg_left (hG.2 j hj p) (abs_nonneg _)
      _ ≤ C * |a| * (max 1 (1 / lam)) ^ m * Mv := by
          dsimp only [C]
          have hnn : 0 ≤ |a| * (2 ^ m * Cb * Ce * (max 1 (1 / lam)) ^ m * Mv) := by positivity
          linarith
  · -- Part (2): `C^m` difference bound
    intro R a₁ a₂ lam₁ lam₂ Mv ηV V₁ V₂ hR hlam1 hlam2 hMv hηV hV1_cd hV2_cd hV1_bd hV2_bd hVdiff_bd F₁ F₂ B Xm
    have hB1 : 1 ≤ B := le_max_left _ _
    have hB_l1 : max 1 (1 / lam₁) ≤ B := max_le hB1 ((le_max_left _ _).trans (le_max_right _ _))
    have hB_l2 : max 1 (1 / lam₂) ≤ B := max_le hB1 ((le_max_right _ _).trans (le_max_right _ _))
    have hG1 := hprod_bd R lam₁ Mv V₁ hR hlam1 hMv hV1_cd hV1_bd
    have hG2 := hprod_bd R lam₂ Mv V₂ hR hlam2 hMv hV2_cd hV2_bd
    have hF1_eq := hFeq R a₁ lam₁ V₁ (by linarith) hlam1
    have hF2_eq := hFeq R a₂ lam₂ V₂ (by linarith) hlam2
    have hF1_cd : ContDiff ℝ ∞ F₁ := by dsimp only [F₁]; rw [hF1_eq]; exact (contDiff_const (c := a₁)).smul hG1.1
    have hF2_cd : ContDiff ℝ ∞ F₂ := by dsimp only [F₂]; rw [hF2_eq]; exact (contDiff_const (c := a₂)).smul hG2.1
    refine ⟨(hF1_cd.sub hF2_cd).of_le (by simp), fun j hj p => ?_⟩
    -- Outside `|p.1| ≤ Xm`, BOTH `F₁` and `F₂` vanish on a neighborhood of `p`!
    by_cases hp1 : |p.1| ≤ Xm
    · -- Split `F₁ - F₂ = (a₁ - a₂) • G₁ + a₂ • ((χ₁ - χ₂) • W₁) + a₂ • (χ₂ • (W₁ - W₂))`
      let χ₁ : ℝ × ℝ → ℝ := fun q => ϱ.toFun (q.1 / (lam₁ * R)) * ϱ.toFun (q.2 / R)
      let χ₂ : ℝ × ℝ → ℝ := fun q => ϱ.toFun (q.1 / (lam₂ * R)) * ϱ.toFun (q.2 / R)
      let χ0 : ℝ × ℝ → ℝ := fun q => ϱ.toFun (q.1 / R) * ϱ.toFun (q.2 / R)
      let W₁ : ℝ × ℝ → ℝ × ℝ := fun q => fieldExt ϱ R V₁ (q.1 / lam₁, q.2)
      let W₂ : ℝ × ℝ → ℝ × ℝ := fun q => fieldExt ϱ R V₂ (q.1 / lam₂, q.2)
      let W12 : ℝ × ℝ → ℝ × ℝ := fun q => fieldExt ϱ R V₂ (q.1 / lam₁, q.2)
      have hχ0 := hCb (by linarith : 0 < R) (by linarith : 0 < R)
      have hmaxR : max 1 (1 / R) = 1 := max_eq_left (by rw [div_le_one (by linarith)]; exact hR)
      have hχ0_bd : ∀ k ≤ m + 1, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ k χ0 q‖ ≤ Cb := fun k hk q => by
        have h1 := hχ0.2 k hk q
        rw [hmaxR, one_pow, mul_one, mul_one] at h1
        exact h1
      have hW1 := hCe hR hMv hV1_cd hV1_bd
      have hW2 := hCe hR hMv hV2_cd hV2_bd
      have hWdiff := hCe hR hηV (hV1_cd.sub hV2_cd) hVdiff_bd
      have hfe_sub : fieldExt ϱ R (fun q => V₁ q - V₂ q) = fun q => fieldExt ϱ R V₁ q - fieldExt ϱ R V₂ q := by
        funext q; simp [fieldExt, smul_sub]
      let T1 : ℝ × ℝ → ℝ × ℝ := fun q => (a₁ - a₂) • (χ₁ q • W₁ q)
      let T2 : ℝ × ℝ → ℝ × ℝ := fun q => a₂ • ((χ₁ q - χ₂ q) • W₁ q)
      let T3 : ℝ × ℝ → ℝ × ℝ := fun q => a₂ • (χ₂ q • (W₁ q - W12 q))
      let T4 : ℝ × ℝ → ℝ × ℝ := fun q => a₂ • (χ₂ q • (W12 q - W₂ q))
      have hsplit : (fun q => F₁ q - F₂ q) = fun q => T1 q + T2 q + T3 q + T4 q := by
        funext q
        have h1 : F₁ q = a₁ • (χ₁ q • W₁ q) := congrFun hF1_eq q
        have h2 : F₂ q = a₂ • (χ₂ q • W₂ q) := congrFun hF2_eq q
        rw [h1, h2]; dsimp only [T1, T2, T3, T4]
        simp only [sub_smul, smul_sub]; abel
      have hχ1_cd : ContDiff ℝ ∞ χ₁ := (hCb (mul_pos hlam1 (by linarith)) (by linarith)).1
      have hχ2_cd : ContDiff ℝ ∞ χ₂ := (hCb (mul_pos hlam2 (by linarith)) (by linarith)).1
      have hW1_cd : ContDiff ℝ ∞ W₁ := hW1.1.comp ((contDiff_fst.div_const lam₁).prodMk contDiff_snd)
      have hW2_cd : ContDiff ℝ ∞ W₂ := hW2.1.comp ((contDiff_fst.div_const lam₂).prodMk contDiff_snd)
      have hW12_cd : ContDiff ℝ ∞ W12 := hW2.1.comp ((contDiff_fst.div_const lam₁).prodMk contDiff_snd)
      have hT1_cd : ContDiff ℝ ∞ T1 := (contDiff_const (c := a₁ - a₂)).smul (hχ1_cd.smul hW1_cd)
      have hT2_cd : ContDiff ℝ ∞ T2 := (contDiff_const (c := a₂)).smul ((hχ1_cd.sub hχ2_cd).smul hW1_cd)
      have hT3_cd : ContDiff ℝ ∞ T3 := (contDiff_const (c := a₂)).smul (hχ2_cd.smul (hW1_cd.sub hW12_cd))
      have hT4_cd : ContDiff ℝ ∞ T4 := (contDiff_const (c := a₂)).smul (hχ2_cd.smul (hW12_cd.sub hW2_cd))
      have htri : ‖iteratedFDeriv ℝ j (fun q => F₁ q - F₂ q) p‖ ≤
          ‖iteratedFDeriv ℝ j T1 p‖ + ‖iteratedFDeriv ℝ j T2 p‖ + ‖iteratedFDeriv ℝ j T3 p‖ + ‖iteratedFDeriv ℝ j T4 p‖ := by
        rw [hsplit]
        have h1 : (fun q => T1 q + T2 q + T3 q + T4 q) = (fun q => T1 q + T2 q + T3 q) + T4 := rfl
        have h2 : (fun q => T1 q + T2 q + T3 q) = (fun q => T1 q + T2 q) + T3 := rfl
        have h3 : (fun q => T1 q + T2 q) = T1 + T2 := rfl
        rw [h1, iteratedFDeriv_add_apply ((((hT1_cd.add hT2_cd).add hT3_cd).of_le (by simp)).contDiffAt)
          ((hT4_cd.of_le (by simp)).contDiffAt)]
        rw [h2, iteratedFDeriv_add_apply (((hT1_cd.add hT2_cd).of_le (by simp)).contDiffAt)
          ((hT3_cd.of_le (by simp)).contDiffAt)]
        rw [h3, iteratedFDeriv_add_apply ((hT1_cd.of_le (by simp)).contDiffAt) ((hT2_cd.of_le (by simp)).contDiffAt)]
        calc _ ≤ ‖iteratedFDeriv ℝ j T1 p + iteratedFDeriv ℝ j T2 p + iteratedFDeriv ℝ j T3 p‖ + ‖iteratedFDeriv ℝ j T4 p‖ := norm_add_le _ _
          _ ≤ ‖iteratedFDeriv ℝ j T1 p + iteratedFDeriv ℝ j T2 p‖ + ‖iteratedFDeriv ℝ j T3 p‖ + ‖iteratedFDeriv ℝ j T4 p‖ := by
              linarith [norm_add_le (iteratedFDeriv ℝ j T1 p + iteratedFDeriv ℝ j T2 p) (iteratedFDeriv ℝ j T3 p)]
          _ ≤ ‖iteratedFDeriv ℝ j T1 p‖ + ‖iteratedFDeriv ℝ j T2 p‖ + ‖iteratedFDeriv ℝ j T3 p‖ + ‖iteratedFDeriv ℝ j T4 p‖ := by
              linarith [norm_add_le (iteratedFDeriv ℝ j T1 p) (iteratedFDeriv ℝ j T2 p)]
      -- Bound T1:
      have hB1_t : ‖iteratedFDeriv ℝ j T1 p‖ ≤ 2 ^ m * Cb * Ce * B ^ m * (|a₁ - a₂| * Mv) := by
        have heq : T1 = (a₁ - a₂) • (χ₁ • W₁) := rfl
        rw [heq, iteratedFDeriv_const_smul_apply (((hχ1_cd.smul hW1_cd).of_le (by simp)).contDiffAt), norm_smul, Real.norm_eq_abs]
        have h1 := hG1.2 j hj p
        have hpow : (max 1 (1 / lam₁)) ^ m ≤ B ^ m := pow_le_pow_left₀ (by positivity) hB_l1 m
        calc |a₁ - a₂| * _ ≤ |a₁ - a₂| * (2 ^ m * Cb * Ce * B ^ m * Mv) :=
              mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) (abs_nonneg _)
          _ = 2 ^ m * Cb * Ce * B ^ m * (|a₁ - a₂| * Mv) := by ring
      -- Bound T2: `χ₁(q) = χ0(q.1 / lam₁, q.2)` and `χ₂(q) = χ0(q.1 / lam₂, q.2)`!
      have hB2_t : ‖iteratedFDeriv ℝ j T2 p‖ ≤ 2 ^ m * Cb * Ce * B ^ m * (|a₂| * (Xm + (m : ℝ)) * Mv * |lam₁⁻¹ - lam₂⁻¹|) := by
        have heq : T2 = a₂ • ((fun q => χ₁ q - χ₂ q) • W₁) := rfl
        rw [heq, iteratedFDeriv_const_smul_apply ((((hχ1_cd.sub hχ2_cd).smul hW1_cd).of_le (by simp)).contDiffAt),
          norm_smul, Real.norm_eq_abs]
        have hsmul := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (N := ∞) (n := j) (hχ1_cd.sub hχ2_cd) hW1_cd p (by simp)
        have hχdiff : ∀ k ≤ j, ‖iteratedFDeriv ℝ k (fun q => χ₁ q - χ₂ q) p‖ ≤
            (Xm + (m : ℝ)) * Cb * B ^ k * |lam₁⁻¹ - lam₂⁻¹| := fun k hk => by
          have hceq : (fun q : ℝ × ℝ => χ₁ q - χ₂ q) = fun q => χ0 (q.1 / lam₁, q.2) - χ0 (q.1 / lam₂, q.2) := by
            funext q; simp [χ₁, χ₂, χ0, div_div, mul_comm]
          rw [hceq]
          have h1 := comp_scaleX_diff_le (m := m) (F := χ0) (Mf := Cb) (Xmax := Xm) (by linarith) (by dsimp only [Xm]; positivity)
            hlam1 hlam2 (hχ0.1.of_le (by simp)) hχ0_bd (hk.trans hj) hp1
          have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (hk.trans hj)
          exact h1.trans (by dsimp only [B]; gcongr)
        have hW1_k : ∀ k ≤ j, ‖iteratedFDeriv ℝ k W₁ p‖ ≤ Ce * Mv * B ^ k := fun k hk => by
          let D₁ : ℝ × ℝ →L[ℝ] ℝ × ℝ := (lam₁⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
          have hD1_eq : W₁ = fieldExt ϱ R V₁ ∘ ⇑D₁ := by funext q; simp [W₁, D₁, div_eq_inv_mul]
          have hD1_n : ‖D₁‖ ≤ B := ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun q => by
            have hq : D₁ q = (lam₁⁻¹ * q.1, q.2) := rfl
            rw [hq, Prod.norm_def, Prod.norm_def]; dsimp only
            rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hlam1]
            exact max_le (mul_le_mul ((by rw [← one_div]; exact (le_max_left _ _).trans (le_max_right _ _) : lam₁⁻¹ ≤ B))
              (le_max_left _ _) (abs_nonneg _) (by linarith))
              (le_trans (le_max_right _ _) (le_mul_of_one_le_left (by positivity) hB1))
          rw [hD1_eq, D₁.iteratedFDeriv_comp_right hW1.1 p (by simp)]
          calc _ ≤ ‖iteratedFDeriv ℝ k (fieldExt ϱ R V₁) (D₁ p)‖ * ∏ _i : Fin k, ‖D₁‖ :=
                ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
            _ ≤ (Ce * Mv) * B ^ k := by
                refine mul_le_mul (hW1.2 k (by omega) _) ?_ (by positivity) (by positivity)
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                exact pow_le_pow_left₀ (norm_nonneg _) hD1_n k
        have hstep : ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * ‖iteratedFDeriv ℝ k (fun q => χ₁ q - χ₂ q) p‖ *
            ‖iteratedFDeriv ℝ (j - k) W₁ p‖ ≤
            ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (Cb * Ce * B ^ j * ((Xm + (m : ℝ)) * Mv * |lam₁⁻¹ - lam₂⁻¹|)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have h1 := hχdiff k hkj
          have h2 := hW1_k (j - k) (Nat.sub_le j k)
          have hpow : B ^ k * B ^ (j - k) = B ^ j := by rw [← pow_add, Nat.add_sub_of_le hkj]
          calc (j.choose k : ℝ) * _ * _ ≤ (j.choose k : ℝ) * ((Xm + (m : ℝ)) * Cb * B ^ k * |lam₁⁻¹ - lam₂⁻¹|) * (Ce * Mv * B ^ (j - k)) := by gcongr
            _ = (j.choose k : ℝ) * (Cb * Ce * (B ^ k * B ^ (j - k)) * ((Xm + (m : ℝ)) * Mv * |lam₁⁻¹ - lam₂⁻¹|)) := by ring
            _ = (j.choose k : ℝ) * (Cb * Ce * B ^ j * ((Xm + (m : ℝ)) * Mv * |lam₁⁻¹ - lam₂⁻¹|)) := by rw [hpow]
        have hsum_c : (∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ)) = 2 ^ j := by exact_mod_cast Nat.sum_range_choose j
        have h2j : (2 : ℝ) ^ j ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hj
        have hBj : B ^ j ≤ B ^ m := pow_le_pow_right₀ hB1 hj
        have hcomb : ‖iteratedFDeriv ℝ j (fun q => (χ₁ q - χ₂ q) • W₁ q) p‖ ≤
            2 ^ m * Cb * Ce * B ^ m * ((Xm + (m : ℝ)) * Mv * |lam₁⁻¹ - lam₂⁻¹|) := by
          refine hsmul.trans (hstep.trans ?_)
          rw [← Finset.sum_mul, hsum_c]
          calc (2 : ℝ) ^ j * (Cb * Ce * B ^ j * ((Xm + (m : ℝ)) * Mv * |lam₁⁻¹ - lam₂⁻¹|))
              ≤ 2 ^ m * (Cb * Ce * B ^ m * ((Xm + (m : ℝ)) * Mv * |lam₁⁻¹ - lam₂⁻¹|)) := by gcongr
            _ = _ := by ring
        calc |a₂| * _ ≤ |a₂| * (2 ^ m * Cb * Ce * B ^ m * ((Xm + (m : ℝ)) * Mv * |lam₁⁻¹ - lam₂⁻¹|)) :=
              mul_le_mul_of_nonneg_left hcomb (abs_nonneg _)
          _ = 2 ^ m * Cb * Ce * B ^ m * (|a₂| * (Xm + (m : ℝ)) * Mv * |lam₁⁻¹ - lam₂⁻¹|) := by ring
      -- Bound T3: `W₁ - W12 = fieldExt(V₁ - V₂) ∘ D₁`!
      have hB3_t : ‖iteratedFDeriv ℝ j T3 p‖ ≤ 2 ^ m * Cb * Ce * B ^ m * (|a₂| * ηV) := by
        have hWsub_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => fieldExt ϱ R (fun z => V₁ z - V₂ z) (q.1 / lam₁, q.2)) :=
          hWdiff.1.comp ((contDiff_fst.div_const lam₁).prodMk contDiff_snd)
        have heq : T3 = a₂ • (χ₂ • (fun q : ℝ × ℝ => fieldExt ϱ R (fun z => V₁ z - V₂ z) (q.1 / lam₁, q.2))) := by
          funext q
          change a₂ • χ₂ q • (fieldExt ϱ R V₁ (q.1 / lam₁, q.2) - fieldExt ϱ R V₂ (q.1 / lam₁, q.2)) =
            a₂ • χ₂ q • fieldExt ϱ R (fun z => V₁ z - V₂ z) (q.1 / lam₁, q.2)
          rw [hfe_sub]
        rw [heq, iteratedFDeriv_const_smul_apply (((hχ2_cd.smul hWsub_cd).of_le (by simp)).contDiffAt),
          norm_smul, Real.norm_eq_abs]
        have hsmul := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (N := ∞) (n := j) hχ2_cd hWsub_cd p (by simp)
        have hχ2_k : ∀ k ≤ j, ‖iteratedFDeriv ℝ k χ₂ p‖ ≤ Cb * B ^ k := fun k hk => by
          have h1 := (hCb (a := lam₂ * R) (b := R) (mul_pos hlam2 (by linarith)) (by linarith)).2 k (by omega) p
          have hmaxLR : max 1 (1 / (lam₂ * R)) ≤ B :=
            max_le hB1 ((div_le_div_of_nonneg_left zero_le_one hlam2 (le_mul_of_one_le_right hlam2.le hR)).trans ((le_max_right _ _).trans (le_max_right _ _)))
          calc _ ≤ Cb * (max 1 (1 / (lam₂ * R))) ^ k * (max 1 (1 / R)) ^ k := h1
            _ = Cb * (max 1 (1 / (lam₂ * R))) ^ k := by rw [hmaxR, one_pow, mul_one]
            _ ≤ Cb * B ^ k := by gcongr
        have hWsub_k : ∀ k ≤ j, ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => fieldExt ϱ R (fun z => V₁ z - V₂ z) (q.1 / lam₁, q.2)) p‖ ≤
            Ce * ηV * B ^ k := fun k hk => by
          let D₁ : ℝ × ℝ →L[ℝ] ℝ × ℝ := (lam₁⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
          have hD1_eq : (fun q : ℝ × ℝ => fieldExt ϱ R (fun z => V₁ z - V₂ z) (q.1 / lam₁, q.2)) =
              fieldExt ϱ R (fun z => V₁ z - V₂ z) ∘ ⇑D₁ := by funext q; simp [D₁, div_eq_inv_mul]
          have hD1_n : ‖D₁‖ ≤ B := ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun q => by
            have hq : D₁ q = (lam₁⁻¹ * q.1, q.2) := rfl
            rw [hq, Prod.norm_def, Prod.norm_def]; dsimp only
            rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hlam1]
            exact max_le (mul_le_mul ((by rw [← one_div]; exact (le_max_left _ _).trans (le_max_right _ _) : lam₁⁻¹ ≤ B))
              (le_max_left _ _) (abs_nonneg _) (by linarith))
              (le_trans (le_max_right _ _) (le_mul_of_one_le_left (by positivity) hB1))
          rw [hD1_eq, D₁.iteratedFDeriv_comp_right hWdiff.1 p (by simp)]
          calc _ ≤ ‖iteratedFDeriv ℝ k (fieldExt ϱ R (fun z => V₁ z - V₂ z)) (D₁ p)‖ * ∏ _i : Fin k, ‖D₁‖ :=
                ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
            _ ≤ (Ce * ηV) * B ^ k := by
                refine mul_le_mul (hWdiff.2 k (by omega) _) ?_ (by positivity) (by positivity)
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                exact pow_le_pow_left₀ (norm_nonneg _) hD1_n k
        have hstep : ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * ‖iteratedFDeriv ℝ k χ₂ p‖ *
            ‖iteratedFDeriv ℝ (j - k) (fun q : ℝ × ℝ => fieldExt ϱ R (fun z => V₁ z - V₂ z) (q.1 / lam₁, q.2)) p‖ ≤
            ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (Cb * Ce * B ^ j * ηV) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hpow : B ^ k * B ^ (j - k) = B ^ j := by rw [← pow_add, Nat.add_sub_of_le hkj]
          calc (j.choose k : ℝ) * _ * _ ≤ (j.choose k : ℝ) * (Cb * B ^ k) * (Ce * ηV * B ^ (j - k)) :=
                by gcongr; exact hχ2_k k hkj; exact hWsub_k (j - k) (Nat.sub_le j k)
            _ = (j.choose k : ℝ) * (Cb * Ce * (B ^ k * B ^ (j - k)) * ηV) := by ring
            _ = (j.choose k : ℝ) * (Cb * Ce * B ^ j * ηV) := by rw [hpow]
        have hsum_c : (∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ)) = 2 ^ j := by exact_mod_cast Nat.sum_range_choose j
        have h2j : (2 : ℝ) ^ j ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hj
        have hBj : B ^ j ≤ B ^ m := pow_le_pow_right₀ hB1 hj
        have hcomb : ‖iteratedFDeriv ℝ j (fun q => χ₂ q • fieldExt ϱ R (fun z => V₁ z - V₂ z) (q.1 / lam₁, q.2)) p‖ ≤
            2 ^ m * Cb * Ce * B ^ m * ηV := by
          refine hsmul.trans (hstep.trans ?_)
          rw [← Finset.sum_mul, hsum_c]
          calc (2 : ℝ) ^ j * (Cb * Ce * B ^ j * ηV) ≤ 2 ^ m * (Cb * Ce * B ^ m * ηV) := by gcongr
            _ = _ := by ring
        calc |a₂| * _ ≤ |a₂| * (2 ^ m * Cb * Ce * B ^ m * ηV) := mul_le_mul_of_nonneg_left hcomb (abs_nonneg _)
          _ = 2 ^ m * Cb * Ce * B ^ m * (|a₂| * ηV) := by ring
      -- Bound T4: `W12 - W₂` via `comp_scaleX_diff_le`!
      have hB4_t : ‖iteratedFDeriv ℝ j T4 p‖ ≤ 2 ^ m * Cb * Ce * B ^ m * (|a₂| * (Xm + (m : ℝ)) * Mv * |lam₁⁻¹ - lam₂⁻¹|) := by
        have heq : T4 = a₂ • (χ₂ • (fun q => W12 q - W₂ q)) := rfl
        rw [heq, iteratedFDeriv_const_smul_apply (((hχ2_cd.smul (hW12_cd.sub hW2_cd)).of_le (by simp)).contDiffAt),
          norm_smul, Real.norm_eq_abs]
        have hsmul := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (N := ∞) (n := j) hχ2_cd (hW12_cd.sub hW2_cd) p (by simp)
        have hχ2_k : ∀ k ≤ j, ‖iteratedFDeriv ℝ k χ₂ p‖ ≤ Cb * B ^ k := fun k hk => by
          have h1 := (hCb (a := lam₂ * R) (b := R) (mul_pos hlam2 (by linarith)) (by linarith)).2 k (by omega) p
          have hmaxLR : max 1 (1 / (lam₂ * R)) ≤ B :=
            max_le hB1 ((div_le_div_of_nonneg_left zero_le_one hlam2 (le_mul_of_one_le_right hlam2.le hR)).trans ((le_max_right _ _).trans (le_max_right _ _)))
          calc _ ≤ Cb * (max 1 (1 / (lam₂ * R))) ^ k * (max 1 (1 / R)) ^ k := h1
            _ = Cb * (max 1 (1 / (lam₂ * R))) ^ k := by rw [hmaxR, one_pow, mul_one]
            _ ≤ Cb * B ^ k := by gcongr
        have hWdiff_k : ∀ k ≤ j, ‖iteratedFDeriv ℝ k (fun q => W12 q - W₂ q) p‖ ≤
            (Xm + (m : ℝ)) * (Ce * Mv) * B ^ k * |lam₁⁻¹ - lam₂⁻¹| := fun k hk => by
          have h1 := comp_scaleX_diff_le (m := m) (F := fieldExt ϱ R V₂) (Mf := Ce * Mv) (Xmax := Xm)
            (by positivity) (by dsimp only [Xm]; positivity) hlam1 hlam2 (hW2.1.of_le (by simp)) hW2.2 (hk.trans hj) hp1
          have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (hk.trans hj)
          exact h1.trans (by dsimp only [B]; gcongr)
        have hstep : ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * ‖iteratedFDeriv ℝ k χ₂ p‖ *
            ‖iteratedFDeriv ℝ (j - k) (fun q => W12 q - W₂ q) p‖ ≤
            ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (Cb * Ce * B ^ j * ((Xm + (m : ℝ)) * Mv * |lam₁⁻¹ - lam₂⁻¹|)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hpow : B ^ k * B ^ (j - k) = B ^ j := by rw [← pow_add, Nat.add_sub_of_le hkj]
          calc (j.choose k : ℝ) * _ * _ ≤ (j.choose k : ℝ) * (Cb * B ^ k) * ((Xm + (m : ℝ)) * (Ce * Mv) * B ^ (j - k) * |lam₁⁻¹ - lam₂⁻¹|) :=
                by gcongr; exact hχ2_k k hkj; exact hWdiff_k (j - k) (Nat.sub_le j k)
            _ = (j.choose k : ℝ) * (Cb * Ce * (B ^ k * B ^ (j - k)) * ((Xm + (m : ℝ)) * Mv * |lam₁⁻¹ - lam₂⁻¹|)) := by ring
            _ = (j.choose k : ℝ) * (Cb * Ce * B ^ j * ((Xm + (m : ℝ)) * Mv * |lam₁⁻¹ - lam₂⁻¹|)) := by rw [hpow]
        have hsum_c : (∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ)) = 2 ^ j := by exact_mod_cast Nat.sum_range_choose j
        have h2j : (2 : ℝ) ^ j ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hj
        have hBj : B ^ j ≤ B ^ m := pow_le_pow_right₀ hB1 hj
        have hcomb : ‖iteratedFDeriv ℝ j (fun q => χ₂ q • (W12 q - W₂ q)) p‖ ≤
            2 ^ m * Cb * Ce * B ^ m * ((Xm + (m : ℝ)) * Mv * |lam₁⁻¹ - lam₂⁻¹|) := by
          refine hsmul.trans (hstep.trans ?_)
          rw [← Finset.sum_mul, hsum_c]
          calc (2 : ℝ) ^ j * (Cb * Ce * B ^ j * ((Xm + (m : ℝ)) * Mv * |lam₁⁻¹ - lam₂⁻¹|))
              ≤ 2 ^ m * (Cb * Ce * B ^ m * ((Xm + (m : ℝ)) * Mv * |lam₁⁻¹ - lam₂⁻¹|)) := by gcongr
            _ = _ := by ring
        calc |a₂| * _ ≤ |a₂| * (2 ^ m * Cb * Ce * B ^ m * ((Xm + (m : ℝ)) * Mv * |lam₁⁻¹ - lam₂⁻¹|)) :=
              mul_le_mul_of_nonneg_left hcomb (abs_nonneg _)
          _ = 2 ^ m * Cb * Ce * B ^ m * (|a₂| * (Xm + (m : ℝ)) * Mv * |lam₁⁻¹ - lam₂⁻¹|) := by ring
      have htot := htri.trans (add_le_add (add_le_add (add_le_add hB1_t hB2_t) hB3_t) hB4_t)
      refine htot.trans ?_
      have hnn1 : 0 ≤ 2 ^ m * Cb * Ce * B ^ m * (|a₁ - a₂| * Mv) := by positivity
      have hnn2 : 0 ≤ 2 ^ m * Cb * Ce * B ^ m * (|a₂| * ηV) := by positivity
      have hnn3 : 0 ≤ 2 ^ m * Cb * Ce * B ^ m * (|a₂| * (Xm + (m : ℝ)) * Mv * |lam₁⁻¹ - lam₂⁻¹|) := by
        dsimp only [Xm]; positivity
      dsimp only [C]; linarith
    · -- Outside `|p.1| ≤ Xm`, `|p.1| > max lam₁ lam₂ * R`, so `F₁ - F₂ = 0` on a neighborhood of `p`!
      push Not at hp1
      have hloc : (fun q => F₁ q - F₂ q) =ᶠ[𝓝 p] fun _ => (0 : ℝ × ℝ) := by
        filter_upwards [(isOpen_lt (f := fun _ : ℝ × ℝ => Xm) continuous_const
          (continuous_abs.comp continuous_fst)).mem_nhds hp1] with q hq
        have h1 : 1 ≤ |q.1 / (lam₁ * R)| := by
          rw [abs_div, abs_of_pos (mul_pos hlam1 (by linarith)), one_le_div (mul_pos hlam1 (by linarith))]
          exact (mul_le_mul_of_nonneg_right (le_max_left lam₁ lam₂) (by linarith)).trans hq.le
        have h2 : 1 ≤ |q.1 / (lam₂ * R)| := by
          rw [abs_div, abs_of_pos (mul_pos hlam2 (by linarith)), one_le_div (mul_pos hlam2 (by linarith))]
          exact (mul_le_mul_of_nonneg_right (le_max_right lam₁ lam₂) (by linarith)).trans hq.le
        simp [F₁, F₂, bump_zero_ge_one ϱ h1, bump_zero_ge_one ϱ h2]
      rw [(hloc.iteratedFDeriv ℝ j).eq_of_nhds]
      cases j with
      | zero => simp; dsimp only [Xm]; positivity
      | succ k =>
        rw [congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0 : ℝ × ℝ)) p, Pi.zero_apply, norm_zero]
        dsimp only [Xm]; positivity

/-! ### 4. Main `psiField` properties (`PsiOK` + global continuity + `Tendsto`) -/

/-- Generic local-shift lemma for any `f : ℝ × ℝ → ℝ × ℝ` vanishing whenever `M ≤ |q.1|`,
with `0 < M < P / 4`: periodization `q ↦ f (wrapPer P q.1, q.2)` agrees locally with a single
translate of `f` (or `0`) and has `iteratedFDeriv ℝ j` equal to `iteratedFDeriv ℝ j f (wrapPer P p.1, p.2)`. -/
private lemma wrapPer_shift_generic {f : ℝ × ℝ → ℝ × ℝ} {P M : ℝ}
    (hP_pos : 0 < P) (hM_pos : 0 < M) (hM_lt : M < P / 4)
    (hsupp : ∀ q : ℝ × ℝ, M ≤ |q.1| → f q = 0) (p : ℝ × ℝ) :
    let fp : ℝ × ℝ → ℝ × ℝ := fun q => f (wrapPer P q.1, q.2)
    (∃ k : ℤ, fp =ᶠ[𝓝 p] fun q => f (q.1 - (k : ℝ) * P, q.2)) ∧
    ∀ j : ℕ, iteratedFDeriv ℝ j fp p = iteratedFDeriv ℝ j f (wrapPer P p.1, p.2) := by
  intro fp
  set u : ℝ := wrapPer P p.1
  obtain ⟨hu_lo, hu_hi⟩ := wrapPer_mem hP_pos p.1
  by_cases hmid : |u| < P / 2
  · set k : ℤ := ⌊p.1 / P + 1 / 2⌋
    have hu_eq : u = p.1 - (k : ℝ) * P := rfl
    have hlo : -(P / 2) < u := (abs_lt.mp hmid).1
    have hhi : u < P / 2 := (abs_lt.mp hmid).2
    have hopen : IsOpen {q : ℝ × ℝ | -(P / 2) < q.1 - (k : ℝ) * P ∧ q.1 - (k : ℝ) * P < P / 2} :=
      (isOpen_lt continuous_const (continuous_fst.sub continuous_const)).inter
        (isOpen_lt (continuous_fst.sub continuous_const) continuous_const)
    have hloc : fp =ᶠ[𝓝 p] fun q => f (q.1 - (k : ℝ) * P, q.2) := by
      filter_upwards [hopen.mem_nhds ⟨hlo, hhi⟩] with q hq
      have hdiv : q.1 / P + 1 / 2 = (q.1 - (k : ℝ) * P) / P + 1 / 2 + (k : ℝ) := by field_simp [hP_pos.ne']; ring
      have hf : ⌊q.1 / P + 1 / 2⌋ = k := by
        rw [hdiv, Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr ⟨by
          have : -(1 / 2 : ℝ) < (q.1 - (k : ℝ) * P) / P := by rw [lt_div_iff₀ hP_pos]; linarith [hq.1]
          linarith, by
          have : (q.1 - (k : ℝ) * P) / P < 1 / 2 := by rw [div_lt_iff₀ hP_pos]; linarith [hq.2]
          linarith⟩, zero_add]
      have hw : wrapPer P q.1 = q.1 - (k : ℝ) * P := by dsimp only [wrapPer]; rw [hf]
      dsimp only [fp]; rw [hw]
    refine ⟨⟨k, hloc⟩, fun j => ?_⟩
    rw [(hloc.iteratedFDeriv ℝ j).eq_of_nhds]
    have hsh : (fun q : ℝ × ℝ => f (q.1 - (k : ℝ) * P, q.2)) =
        fun q => f (q + (-((k : ℝ) * P), 0)) := by
      funext q; congr 1; ext <;> simp [sub_eq_add_neg]
    rw [hsh, iteratedFDeriv_comp_add_right (𝕜 := ℝ) j (-((k : ℝ) * P), 0) p]
    have hpt : p + (-((k : ℝ) * P), 0) = (u, p.2) := by ext <;> simp [hu_eq, sub_eq_add_neg]
    rw [hpt]
  · have hu_eq : u = -(P / 2) := by
      rw [not_lt] at hmid
      rcases le_or_gt 0 u with h | h
      · rw [abs_of_nonneg h] at hmid; linarith
      · rw [abs_of_neg h] at hmid; linarith
    have hopen : IsOpen {q : ℝ × ℝ | |q.1 - p.1| < P / 4} :=
      isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
    have hloc0 : fp =ᶠ[𝓝 p] fun _ => (0 : ℝ × ℝ) := by
      filter_upwards [hopen.mem_nhds (by simp [hP_pos])] with q hq
      have hwu : P / 4 < |wrapPer P q.1| := by
        set kq : ℤ := ⌊q.1 / P + 1 / 2⌋
        set kp : ℤ := ⌊p.1 / P + 1 / 2⌋
        have hp_eq : p.1 = (kp : ℝ) * P - P / 2 := by dsimp only [u, wrapPer] at hu_eq; linarith
        have hdiff : wrapPer P q.1 - (-(P / 2)) = (q.1 - p.1) + ((kp - kq : ℤ) : ℝ) * P := by
          dsimp only [wrapPer]; rw [hp_eq, Int.cast_sub]; ring
        have hcase : kp - kq = 0 ∨ kp - kq = 1 ∨ 2 ≤ kp - kq ∨ kp - kq ≤ -1 := by omega
        rcases hcase with h0 | h1 | h2 | hneg
        · rw [h0, Int.cast_zero, zero_mul, add_zero] at hdiff
          have : wrapPer P q.1 < -(P / 4) := by linarith [(abs_lt.mp hq).2]
          rw [abs_of_neg (by linarith)]; linarith
        · rw [h1, Int.cast_one, one_mul] at hdiff
          have : P / 4 < wrapPer P q.1 := by linarith [(abs_lt.mp hq).1]
          rw [abs_of_pos (by linarith)]; linarith
        · exfalso
          have hmem := wrapPer_mem hP_pos q.1
          have hge2 : (2 : ℝ) ≤ ((kp - kq : ℤ) : ℝ) := by exact_mod_cast h2
          have : 2 * P ≤ ((kp - kq : ℤ) : ℝ) * P := by nlinarith
          linarith [(abs_lt.mp hq).1]
        · exfalso
          have hmem := wrapPer_mem hP_pos q.1
          have hle1 : ((kp - kq : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hneg
          have : ((kp - kq : ℤ) : ℝ) * P ≤ -P := by nlinarith
          linarith [(abs_lt.mp hq).2]
      exact hsupp (wrapPer P q.1, q.2) (by dsimp only; linarith)
    have hloc_f : f =ᶠ[𝓝 (u, p.2)] fun _ => (0 : ℝ × ℝ) := by
      filter_upwards [(isOpen_lt (f := fun _ : ℝ × ℝ => M) continuous_const
        (continuous_abs.comp continuous_fst)).mem_nhds
        (show M < |u| by rw [hu_eq, abs_neg, abs_of_pos (by linarith)]; linarith)] with q hq
      dsimp only [Function.comp_apply] at hq
      exact hsupp q hq.le
    have hloc_sh0 : (fun q : ℝ × ℝ => f (q.1 - (⌊p.1 / P + 1 / 2⌋ : ℤ) * P, q.2)) =ᶠ[𝓝 p] fun _ => (0 : ℝ × ℝ) := by
      filter_upwards [(isOpen_lt (f := fun _ : ℝ × ℝ => M) continuous_const
        (continuous_abs.comp (continuous_fst.sub continuous_const))).mem_nhds
        (show M < |p.1 - (⌊p.1 / P + 1 / 2⌋ : ℤ) * P| by
          change M < |u|; rw [hu_eq, abs_neg, abs_of_pos (by linarith)]; linarith)] with q hq
      dsimp only [Function.comp_apply, Pi.sub_apply] at hq
      exact hsupp (q.1 - (⌊p.1 / P + 1 / 2⌋ : ℤ) * P, q.2) (by dsimp only; exact hq.le)
    refine ⟨⟨⌊p.1 / P + 1 / 2⌋, hloc0.trans hloc_sh0.symm⟩, fun j => ?_⟩
    rw [(hloc0.iteratedFDeriv ℝ j).eq_of_nhds, (hloc_f.iteratedFDeriv ℝ j).eq_of_nhds]
    cases j with
    | zero => ext <;> simp
    | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]

/-- Helper: local equality of `psiFieldR` with a translate of `psi0R` (or `0`) when `lam * R < π * N / 2`. -/
private lemma psiFieldR_eventuallyEq_shift (ϱ : GevreyBump) {lv : Level} {R : ℝ} {h : StripInput} {t0 : ℝ} {cf : Coeffs}
    {N : ℕ} (hN : 0 < N) {s : ℝ} (hlam_pos : 0 < cf.lam (clampS cf.s0 s)) (hR1 : 1 ≤ R)
    (hdisj : cf.lam (clampS cf.s0 s) * R < π * (N : ℝ) / 2) (p : ℝ × ℝ) :
    let P : ℝ := 2 * π * (N : ℝ)
    (∃ k : ℤ, psiFieldR ϱ lv R h t0 cf N s =ᶠ[𝓝 p] fun q => psi0R ϱ lv R h t0 cf s (q.1 - (k : ℝ) * P, q.2)) ∧
    ∀ j : ℕ, iteratedFDeriv ℝ j (psiFieldR ϱ lv R h t0 cf N s) p =
      iteratedFDeriv ℝ j (psi0R ϱ lv R h t0 cf s) (wrapPer P p.1, p.2) := by
  intro P
  have hP_pos : 0 < P := by dsimp only [P]; positivity
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hM_pos : 0 < cf.lam (clampS cf.s0 s) * R := mul_pos hlam_pos hR_pos
  have hM_lt : cf.lam (clampS cf.s0 s) * R < P / 4 := by
    have hP4 : P / 4 = π * (N : ℝ) / 2 := by dsimp only [P]; ring
    rw [hP4]; exact hdisj
  have hsupp : ∀ q : ℝ × ℝ, cf.lam (clampS cf.s0 s) * R ≤ |q.1| → psi0R ϱ lv R h t0 cf s q = 0 := fun q hq => by
    have hge : 1 ≤ |q.1 / (cf.lam (clampS cf.s0 s) * R)| := by
      rw [abs_div, abs_of_pos hM_pos, one_le_div hM_pos]; exact hq
    simp [psi0R, bump_zero_ge_one ϱ hge]
  have hfp : psiFieldR ϱ lv R h t0 cf N s = fun q => psi0R ϱ lv R h t0 cf s (wrapPer P q.1, q.2) := by
    funext q; simp [psiFieldR, hN, P]
  rw [hfp]
  exact wrapPer_shift_generic hP_pos hM_pos hM_lt hsupp p

/-- Main construction theorem for `Ψ` (`sqg.tex` §13.1, `(e:smallfield)` & `PsiOK`):
for `lv = level L1 j` with `Lm ≤ lv.L`, `psiField` satisfies all 4 fields of `PsiOK` at order `m`
with bound `lv.Q ^ 1501 * exp (-c₁ * lv.L)` AND global joint continuity on `ℝ × (ℝ × ℝ)`! -/
theorem psiField_props (ϱ : GevreyBump) (K : OldConsts) (τ c₁ CV cr Cr lamlo : ℝ)
    (hCV : 0 < CV) (hcr : 0 < cr) (hlamlo : 0 < lamlo) (m : ℕ) :
    ∃ Lm : ℝ, ∀ (L1 : ℝ) (j : ℕ) (lv : Level) (lamf : ℝ) (h : StripInput) (t0 : ℝ) (cf : Coeffs) (N : ℕ),
      lv = level L1 j → 1 ≤ L1 → 2 ≤ j → Lm ≤ lv.L → lamlo ≤ lamf →
      N = ⌈lv.D ^ (6 / 5 : ℝ)⌉₊ →
      h.Admissible K τ c₁ CV lv → Joint lv lamf τ cr Cr h t0 cf →
      let Ψ := psiField ϱ lv h t0 cf N
      (∀ s : ℝ, PerX N (Ψ s) ∧ ∀ p, Ψ s (-p) = -Ψ s p) ∧
      (∀ s : ℝ, FieldCmLe m (Ψ s) (lv.Q ^ (1501 : ℝ) * exp (-c₁ * lv.L))) ∧
      (∀ i ≤ m, Continuous (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ i (Ψ a.1) a.2)) ∧
      (∀ t ∈ Icc t0 lv.T, ∀ p ∈ sqr (lv.Rb / 2),
        lv.nu h.F t • Ψ (lv.s h.F t) (cf.lam (lv.s h.F t) * p.1, p.2) = h.V1 t p) := by
  obtain ⟨Cbp, hCbp1, hBase1, hBase2⟩ := basePsi_cm_and_diff ϱ m
  let Mfact : ℝ := (max 1 CV) ^ (m + 2) * (((m + 1).factorial : ℝ) ^ 2)
  let C_const : ℝ := Cbp * (1 / √lamlo) * (max 1 (1 / lamlo)) ^ m * Mfact
  have hC_const_pos : 0 < C_const := by dsimp only [C_const, Mfact]; positivity
  -- Threshold `Lm` so that: (a) `10 ≤ lv.L`, (b) `C_const ≤ lv.Q`, (c) `lv.Q ^ 4000 < lv.D ^ (1/5)`
  obtain ⟨L_QD, _, hL_QD⟩ := levelOK_Q_le_D 4000 (1 / 5) (1 / 2) (by norm_num) (by norm_num)
  let L_Q : ℝ := max 10 (exp (√(max 0 (log C_const)) + 1))
  refine ⟨max L_QD L_Q, fun L1 j lv lamf h t0 cf N hlv hL1 hj hL hlam_lo hN hadm hJ => ?_⟩
  have hok : LevelOK lv := hlv ▸ levelOK_level L1 j hL1 hj
  have hL10 : 10 ≤ lv.L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL_QD' : L_QD ≤ lv.L := (le_max_left _ _).trans hL
  have hQ_pos : 0 < lv.Q := lt_of_lt_of_le zero_lt_one (hok.Q_eq ▸ Real.one_le_exp (sq_nonneg _))
  have hD_pos : 0 < lv.D := lt_of_lt_of_le zero_lt_one (by rw [hlv]; change 1 ≤ Params.D L1 j; unfold Params.D; exact Real.one_le_exp (by positivity))
  have hlam_pos : 0 < lamf := lt_of_lt_of_le hlamlo hlam_lo
  have hcore : ∀ (R : ℝ), 1 ≤ R → R = lv.D * lv.Q ^ (1000 : ℝ) →
      GevreyField lv.T (2 * R) (exp (-c₁ * lv.L)) CV 1 h.V1 →
      let Ψ := psiFieldR ϱ lv R h t0 cf N
      (∀ s : ℝ, PerX N (Ψ s) ∧ ∀ p, Ψ s (-p) = -Ψ s p) ∧
      (∀ s : ℝ, FieldCmLe m (Ψ s) (lv.Q ^ (1501 : ℝ) * exp (-c₁ * lv.L))) ∧
      (∀ i ≤ m, Continuous (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ i (Ψ a.1) a.2)) ∧
      (∀ t ∈ Icc t0 lv.T, ∀ p ∈ sqr (R / 2),
        lv.nu h.F t • Ψ (lv.s h.F t) (cf.lam (lv.s h.F t) * p.1, p.2) = h.V1 t p) := by
    intro R hR1 hR_eq hV1_gev Ψ
    have hN_ge : lv.D ^ (6 / 5 : ℝ) ≤ (N : ℝ) := by rw [hN]; exact Nat.le_ceil _
    have hN_pos : 0 < N := by
      have : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hD_pos _) hN_ge
      exact_mod_cast this
    have hC_le_Q : C_const ≤ lv.Q := by
      have hL_gt : exp (√(max 0 (log C_const)) + 1) ≤ lv.L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
      have hlog_ge : √(max 0 (log C_const)) + 1 ≤ log lv.L := by
        have h1 := Real.log_le_log (Real.exp_pos _) hL_gt
        rwa [Real.log_exp] at h1
      have hsq : log C_const ≤ log lv.L ^ 2 := by
        have hnn : 0 ≤ √(max 0 (log C_const)) := Real.sqrt_nonneg _
        have h1 : (√(max 0 (log C_const))) ^ 2 ≤ log lv.L ^ 2 :=
          pow_le_pow_left₀ hnn (by linarith) 2
        rw [Real.sq_sqrt (le_max_left _ _)] at h1
        exact (le_max_right _ _).trans h1
      rw [hok.Q_eq]
      calc C_const = exp (log C_const) := (Real.exp_log hC_const_pos).symm
        _ ≤ exp (log lv.L ^ 2) := Real.exp_le_exp.mpr hsq
    have hs_T : lv.s h.F lv.T = 0 := by simp [Level.s]
    have hs0_le : cf.s0 ≤ 0 := by
      rw [hJ.s0_eq, ← hs_T]
      exact hJ.s_mono.monotoneOn ⟨hJ.t0_pos.le, hJ.t0_lt.le⟩ ⟨(hJ.t0_pos.trans hJ.t0_lt).le, le_rfl⟩ hJ.t0_lt.le
    have hQ4000_lt : lv.Q ^ (4000 : ℝ) < lv.D ^ (1 / 5 : ℝ) := by
      have hQD := hL_QD lv hL_QD' hok
      have hDp : 0 < lv.D ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hD_pos _
      linarith
    have hlam_all : ∀ s : ℝ, lamf ≤ cf.lam (clampS cf.s0 s) ∧ cf.lam (clampS cf.s0 s) ≤ lv.Q ^ (3000 : ℝ) := fun s =>
      (coeffs_lam_Bhat_bounds hcr hlam_pos (by linarith) hok hJ.rates).2.1 (clampS cf.s0 s) (clampS_mem hs0_le s)
    have hdisj : ∀ s : ℝ, cf.lam (clampS cf.s0 s) * R < π * (N : ℝ) / 2 := fun s => by
      have hlam_le := (hlam_all s).2
      have hD65 : lv.D * lv.D ^ (1 / 5 : ℝ) = lv.D ^ (6 / 5 : ℝ) := by
        calc lv.D * lv.D ^ (1 / 5 : ℝ) = lv.D ^ (1 : ℝ) * lv.D ^ (1 / 5 : ℝ) := by rw [Real.rpow_one]
          _ = lv.D ^ ((1 : ℝ) + 1 / 5) := (Real.rpow_add hD_pos _ _).symm
          _ = lv.D ^ (6 / 5 : ℝ) := by norm_num
      have hQ_add : lv.Q ^ (3000 : ℝ) * lv.Q ^ (1000 : ℝ) = lv.Q ^ (4000 : ℝ) := by
        rw [← Real.rpow_add hQ_pos]; norm_num
      calc cf.lam (clampS cf.s0 s) * R
          ≤ lv.Q ^ (3000 : ℝ) * (lv.D * lv.Q ^ (1000 : ℝ)) := by rw [hR_eq]; gcongr
        _ = lv.D * lv.Q ^ (4000 : ℝ) := by rw [← hQ_add]; ring
        _ < lv.D * lv.D ^ (1 / 5 : ℝ) := mul_lt_mul_of_pos_left hQ4000_lt hD_pos
        _ = lv.D ^ (6 / 5 : ℝ) := hD65
        _ ≤ (N : ℝ) := hN_ge
        _ < π * (N : ℝ) / 2 := by
          have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
          linarith [mul_lt_mul_of_pos_right Real.pi_gt_three hN_r]
    have htOf_p := tOf_props hadm.old hJ
    have hnu_lo : ∀ s : ℝ, √lamf / lv.Q ^ (1500 : ℝ) ≤ lv.nu h.F (tOf lv h t0 cf s) := fun s =>
      nu_lower_of_joint hlv hL1 hj hL10 hlam_pos hcr hJ (htOf_p.1 s).1
    have hnu_pos : ∀ s : ℝ, 0 < lv.nu h.F (tOf lv h t0 cf s) := fun s =>
      lt_of_lt_of_le (by positivity) (hnu_lo s)
    have hV1_bd : ∀ s : ℝ, ∀ k ≤ m + 1, ∀ p ∈ sqr (2 * R),
        ‖iteratedFDerivWithin ℝ k (h.V1 (tOf lv h t0 cf s)) (sqr (2 * R)) p‖ ≤ exp (-c₁ * lv.L) * Mfact := by
      intro s k hk p hp
      have ht0T : tOf lv h t0 cf s ∈ Icc 0 lv.T := ⟨hJ.t0_pos.le.trans (htOf_p.1 s).1.1, (htOf_p.1 s).1.2⟩
      have h1 := hV1_gev.bound (tOf lv h t0 cf s) ht0T k p hp
      simp only [one_pow, div_one] at h1
      refine h1.trans ?_
      have hCV_le : CV ^ (k + 1) ≤ (max 1 CV) ^ (m + 2) :=
        (pow_le_pow_left₀ hCV.le (le_max_right 1 CV) (k + 1)).trans (pow_le_pow_right₀ (le_max_left 1 CV) (by omega))
      have hfac : (k.factorial : ℝ) ^ 2 ≤ ((m + 1).factorial : ℝ) ^ 2 := by
        have hle : (k.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_le hk
        exact pow_le_pow_left₀ (by positivity) hle 2
      have hprod : CV ^ (k + 1) * (k.factorial : ℝ) ^ 2 ≤ Mfact :=
        mul_le_mul hCV_le hfac (by positivity) (by positivity)
      calc exp (-c₁ * lv.L) * CV ^ (k + 1) * (k.factorial : ℝ) ^ 2
          = exp (-c₁ * lv.L) * (CV ^ (k + 1) * (k.factorial : ℝ) ^ 2) := by ring
        _ ≤ exp (-c₁ * lv.L) * Mfact := mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    have hpsi0_eq : ∀ s : ℝ, psi0R ϱ lv R h t0 cf s =
        fun p => ((lv.nu h.F (tOf lv h t0 cf s))⁻¹ * ϱ.toFun (p.1 / (cf.lam (clampS cf.s0 s) * R)) *
          ϱ.toFun (p.2 / R)) • h.V1 (tOf lv h t0 cf s) (p.1 / cf.lam (clampS cf.s0 s), p.2) := by
      intro s; funext p; dsimp only [psi0R]; congr 1; rw [div_eq_inv_mul, mul_assoc]
    have hpsi0_cd : ∀ s : ℝ, ContDiff ℝ ∞ (psi0R ϱ lv R h t0 cf s) := fun s => by
      rw [hpsi0_eq s]
      have ht0T : tOf lv h t0 cf s ∈ Icc 0 lv.T := ⟨hJ.t0_pos.le.trans (htOf_p.1 s).1.1, (htOf_p.1 s).1.2⟩
      exact (hBase1 R (lv.nu h.F (tOf lv h t0 cf s))⁻¹ (cf.lam (clampS cf.s0 s)) (exp (-c₁ * lv.L) * Mfact)
        (h.V1 (tOf lv h t0 cf s)) hR1 (lt_of_lt_of_le hlam_pos (hlam_all s).1) (by positivity)
        (hV1_gev.smooth _ ht0T) (hV1_bd s)).1
    have hΨ_cd : ∀ s : ℝ, ContDiff ℝ ∞ (Ψ s) := fun s => by
      rw [contDiff_iff_contDiffAt]
      intro p
      obtain ⟨⟨k, hloc⟩, _⟩ := psiFieldR_eventuallyEq_shift ϱ hN_pos
        (lt_of_lt_of_le hlam_pos (hlam_all s).1) hR1 (hdisj s) p
      exact ((hpsi0_cd s).comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)).contDiffAt.congr_of_eventuallyEq hloc
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s
      have hP_pos : 0 < 2 * π * (N : ℝ) := by positivity
      constructor
      · intro p; dsimp only [Ψ, psiFieldR]; simp only [hN_pos, ↓reduceIte]
        rw [wrapPer_add_period hP_pos p.1]
      · intro p; dsimp only [Ψ, psiFieldR]; simp only [hN_pos, ↓reduceIte]
        by_cases hmid : |wrapPer (2 * π * (N : ℝ)) p.1| < 2 * π * (N : ℝ) / 2
        · rw [Prod.fst_neg, Prod.snd_neg, wrapPer_neg_of_abs_lt hP_pos hmid]
          dsimp only [psi0R]
          rw [neg_div, ϱ.even, neg_div, ϱ.even, neg_div]
          by_cases hsupp : |wrapPer (2 * π * (N : ℝ)) p.1| ≤ cf.lam (clampS cf.s0 s) * R ∧ |p.2| ≤ R
          · have hlam_p : 0 < cf.lam (clampS cf.s0 s) := lt_of_lt_of_le hlam_pos (hlam_all s).1
            have hmem : (wrapPer (2 * π * (N : ℝ)) p.1 / cf.lam (clampS cf.s0 s), p.2) ∈ sqr (2 * R) := by
              constructor
              · rw [abs_div, abs_of_pos hlam_p, div_le_iff₀ hlam_p]
                calc |wrapPer (2 * π * (N : ℝ)) p.1| ≤ cf.lam (clampS cf.s0 s) * R := hsupp.1
                  _ ≤ 2 * R * cf.lam (clampS cf.s0 s) := by
                    rw [mul_comm (2 * R)]
                    exact mul_le_mul_of_nonneg_left (by linarith) hlam_p.le
              · linarith [hsupp.2]
            have ht0T : tOf lv h t0 cf s ∈ Icc 0 lv.T := ⟨hJ.t0_pos.le.trans (htOf_p.1 s).1.1, (htOf_p.1 s).1.2⟩
            have hodd := hV1_gev.odd (tOf lv h t0 cf s) ht0T _ hmem
            have hneg : -(wrapPer (2 * π * (N : ℝ)) p.1 / cf.lam (clampS cf.s0 s), p.2) =
                (-(wrapPer (2 * π * (N : ℝ)) p.1 / cf.lam (clampS cf.s0 s)), -p.2) := rfl
            rw [← hneg, hodd, smul_neg]
          · rw [not_and_or, not_le, not_le] at hsupp
            rcases hsupp with h1 | h2
            · have hlam_p : 0 < cf.lam (clampS cf.s0 s) := lt_of_lt_of_le hlam_pos (hlam_all s).1
              have hge : 1 ≤ |wrapPer (2 * π * (N : ℝ)) p.1 / (cf.lam (clampS cf.s0 s) * R)| := by
                rw [abs_div, abs_of_pos (mul_pos hlam_p (by linarith)), one_le_div (mul_pos hlam_p (by linarith))]; exact h1.le
              simp [bump_zero_ge_one ϱ hge]
            · have hge : 1 ≤ |p.2 / R| := by
                rw [abs_div, abs_of_pos (by linarith : 0 < R), one_le_div (by linarith : 0 < R)]; exact h2.le
              simp [bump_zero_ge_one ϱ hge]
        · push Not at hmid
          have hlam_p : 0 < cf.lam (clampS cf.s0 s) := lt_of_lt_of_le hlam_pos (hlam_all s).1
          have hneg_ge : 2 * π * (N : ℝ) / 2 ≤ |wrapPer (2 * π * (N : ℝ)) (-p.1)| :=
            wrapPer_neg_abs_ge hP_pos hmid
          have h1 : 1 ≤ |wrapPer (2 * π * (N : ℝ)) p.1 / (cf.lam (clampS cf.s0 s) * R)| := by
            rw [abs_div, abs_of_pos (mul_pos hlam_p (by linarith)), one_le_div (mul_pos hlam_p (by linarith))]
            linarith [hdisj s]
          have h2 : 1 ≤ |wrapPer (2 * π * (N : ℝ)) (-p.1) / (cf.lam (clampS cf.s0 s) * R)| := by
            rw [abs_div, abs_of_pos (mul_pos hlam_p (by linarith)), one_le_div (mul_pos hlam_p (by linarith))]
            linarith [hdisj s]
          simp [psi0R, bump_zero_ge_one ϱ h1, bump_zero_ge_one ϱ h2]
    · intro s
      refine ⟨(hΨ_cd s).of_le (by simp), fun k hk p => ?_⟩
      have hlam_p : 0 < cf.lam (clampS cf.s0 s) := lt_of_lt_of_le hlam_pos (hlam_all s).1
      have hshift := (psiFieldR_eventuallyEq_shift ϱ (lv := lv) (h := h) (t0 := t0) hN_pos hlam_p hR1 (hdisj s) p).2 k
      rw [hshift, hpsi0_eq s]
      have ht0T : tOf lv h t0 cf s ∈ Icc 0 lv.T := ⟨hJ.t0_pos.le.trans (htOf_p.1 s).1.1, (htOf_p.1 s).1.2⟩
      have hbd := (hBase1 R (lv.nu h.F (tOf lv h t0 cf s))⁻¹ (cf.lam (clampS cf.s0 s)) (exp (-c₁ * lv.L) * Mfact)
        (h.V1 (tOf lv h t0 cf s)) hR1 hlam_p (by positivity) (hV1_gev.smooth _ ht0T) (hV1_bd s)).2 k hk
        (wrapPer (2 * π * (N : ℝ)) p.1, p.2)
      refine hbd.trans ?_
      have hinv_nu : |(lv.nu h.F (tOf lv h t0 cf s))⁻¹| ≤ (1 / √lamlo) * lv.Q ^ (1500 : ℝ) := by
        rw [abs_inv, abs_of_pos (hnu_pos s)]
        have h1 : √lamlo / lv.Q ^ (1500 : ℝ) ≤ lv.nu h.F (tOf lv h t0 cf s) := by
          have hsq : √lamlo ≤ √lamf := Real.sqrt_le_sqrt hlam_lo
          exact (div_le_div_of_nonneg_right hsq (by positivity)).trans (hnu_lo s)
        have h2 := inv_anti₀ (by positivity : 0 < √lamlo / lv.Q ^ (1500 : ℝ)) h1
        rw [inv_div] at h2
        calc (lv.nu h.F (tOf lv h t0 cf s))⁻¹ ≤ lv.Q ^ (1500 : ℝ) / √lamlo := h2
          _ = (1 / √lamlo) * lv.Q ^ (1500 : ℝ) := by ring
      have hmax_lam : max 1 (1 / cf.lam (clampS cf.s0 s)) ≤ max 1 (1 / lamlo) :=
        max_le (le_max_left _ _) ((div_le_div_of_nonneg_left zero_le_one hlamlo (hlam_lo.trans (hlam_all s).1)).trans (le_max_right _ _))
      have hQ_add : lv.Q * lv.Q ^ (1500 : ℝ) = lv.Q ^ (1501 : ℝ) := by
        calc lv.Q * lv.Q ^ (1500 : ℝ) = lv.Q ^ (1 : ℝ) * lv.Q ^ (1500 : ℝ) := by rw [Real.rpow_one]
          _ = lv.Q ^ ((1 : ℝ) + 1500) := (Real.rpow_add hQ_pos _ _).symm
          _ = lv.Q ^ (1501 : ℝ) := by norm_num
      calc Cbp * |(lv.nu h.F (tOf lv h t0 cf s))⁻¹| * (max 1 (1 / cf.lam (clampS cf.s0 s))) ^ m * (exp (-c₁ * lv.L) * Mfact)
          ≤ Cbp * ((1 / √lamlo) * lv.Q ^ (1500 : ℝ)) * (max 1 (1 / lamlo)) ^ m * (exp (-c₁ * lv.L) * Mfact) := by gcongr
        _ = C_const * lv.Q ^ (1500 : ℝ) * exp (-c₁ * lv.L) := by dsimp only [C_const]; ring
        _ ≤ lv.Q * lv.Q ^ (1500 : ℝ) * exp (-c₁ * lv.L) := by gcongr
        _ = lv.Q ^ (1501 : ℝ) * exp (-c₁ * lv.L) := by rw [hQ_add]
    · intro i hi
      rw [Metric.continuous_iff]
      intro ⟨s₀, p₀⟩ ε hε
      have hp_cont := Metric.continuous_iff.mp
        ((hΨ_cd s₀).continuous_iteratedFDeriv (show (i : WithTop ℕ∞) ≤ ∞ by simp)) p₀ (ε / 2) (by positivity)
      obtain ⟨δp, hδp_pos, hδp⟩ := hp_cont
      have hlam_cont : Continuous (fun s => cf.lam (clampS cf.s0 s)) := by
        have h1 : ContinuousOn cf.lam (Icc cf.s0 0) := fun s hs => (hJ.rates.lam_deriv s hs).continuousWithinAt
        exact h1.comp_continuous (clampS_continuous cf.s0) (clampS_mem hs0_le)
      have hnu_cont : Continuous (fun s => lv.nu h.F (tOf lv h t0 cf s)) := by
        have hF_cont : ContinuousOn h.F (Icc 0 lv.T) :=
          continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => fun _ ht => (hadm.old.flow.entry ht a b).continuousWithinAt
        have hnu_c : ContinuousOn (lv.nu h.F) (Icc 0 lv.T) := by
          unfold Level.nu Frame.g
          exact (continuousOn_const.mul ((((continuousOn_entry hF_cont 0 0).pow 2).add ((continuousOn_entry hF_cont 1 0).pow 2)).sqrt)).div_const _
        exact hnu_c.comp_continuous htOf_p.2.2 fun s => ⟨hJ.t0_pos.le.trans (htOf_p.1 s).1.1, (htOf_p.1 s).1.2⟩
      have hinv_nu_cont : Continuous (fun s => (lv.nu h.F (tOf lv h t0 cf s))⁻¹) :=
        hnu_cont.inv₀ fun s => (hnu_pos s).ne'
      have hinv_lam_cont : Continuous (fun s => (cf.lam (clampS cf.s0 s))⁻¹) :=
        hlam_cont.inv₀ fun s => (lt_of_lt_of_le hlam_pos (hlam_all s).1).ne'
      let Bmax : ℝ := max 1 (1 / lamlo)
      let Xmax : ℝ := lv.Q ^ (3000 : ℝ) * R
      let Mv : ℝ := exp (-c₁ * lv.L) * Mfact
      let a0 : ℝ := |(lv.nu h.F (tOf lv h t0 cf s₀))⁻¹|
      let K_s : ℝ := Cbp * Bmax ^ m * (Mv + a0 + a0 * (Xmax + (m : ℝ)) * Mv + 1)
      have hKs_pos : 0 < K_s := by dsimp only [K_s, Bmax, Xmax, Mv, a0]; positivity
      let η : ℝ := ε / (2 * K_s)
      have hη_pos : 0 < η := by dsimp only [η]; positivity
      obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.continuous_iff.mp hinv_nu_cont s₀ η hη_pos
      obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.continuous_iff.mp hinv_lam_cont s₀ η hη_pos
      have hV1_c : ∀ k ≤ m + 1, ∃ δt > 0, ∀ t ∈ Icc 0 lv.T, |t - tOf lv h t0 cf s₀| < δt →
          ∀ x ∈ sqr (2 * R), ‖iteratedFDerivWithin ℝ k (fun q => h.V1 t q - h.V1 (tOf lv h t0 cf s₀) q) (sqr (2 * R)) x‖ ≤ η := by
        intro k _
        have ht0T : tOf lv h t0 cf s₀ ∈ Icc 0 lv.T := ⟨hJ.t0_pos.le.trans (htOf_p.1 s₀).1.1, (htOf_p.1 s₀).1.2⟩
        obtain ⟨δt, hδt_pos, hδt⟩ := hV1_gev.cont k (tOf lv h t0 cf s₀) ht0T η hη_pos
        refine ⟨δt, hδt_pos, fun t ht hclose x hx => ?_⟩
        have huniq : UniqueDiffOn ℝ (sqr (2 * R)) := by
          have hsq : sqr (2 * R) = Icc (-(2 * R)) (2 * R) ×ˢ Icc (-(2 * R)) (2 * R) := by
            ext ⟨q1, q2⟩; simp [sqr, abs_le, Prod.le_def]; tauto
          rw [hsq]
          exact (uniqueDiffOn_Icc (by linarith)).prod (uniqueDiffOn_Icc (by linarith))
        have hsub_eq : iteratedFDerivWithin ℝ k (fun q => h.V1 t q - h.V1 (tOf lv h t0 cf s₀) q) (sqr (2 * R)) x =
            iteratedFDerivWithin ℝ k (h.V1 t) (sqr (2 * R)) x -
            iteratedFDerivWithin ℝ k (h.V1 (tOf lv h t0 cf s₀)) (sqr (2 * R)) x :=
          iteratedFDerivWithin_sub_apply ((hV1_gev.smooth t ht x hx).of_le (by simp))
            ((hV1_gev.smooth _ ht0T x hx).of_le (by simp)) huniq hx
        rw [hsub_eq]
        exact hδt t ht hclose x hx
      have hV1_all : ∃ δt > 0, ∀ t ∈ Icc 0 lv.T, |t - tOf lv h t0 cf s₀| < δt →
          ∀ k ≤ m + 1, ∀ x ∈ sqr (2 * R),
            ‖iteratedFDerivWithin ℝ k (fun q => h.V1 t q - h.V1 (tOf lv h t0 cf s₀) q) (sqr (2 * R)) x‖ ≤ η := by
        have hfin : ∀ N : ℕ, (∀ k < N, ∃ δt > 0, ∀ t ∈ Icc 0 lv.T, |t - tOf lv h t0 cf s₀| < δt →
            ∀ x ∈ sqr (2 * R), ‖iteratedFDerivWithin ℝ k (fun q => h.V1 t q - h.V1 (tOf lv h t0 cf s₀) q) (sqr (2 * R)) x‖ ≤ η) →
            ∃ δt > 0, ∀ t ∈ Icc 0 lv.T, |t - tOf lv h t0 cf s₀| < δt →
              ∀ k < N, ∀ x ∈ sqr (2 * R), ‖iteratedFDerivWithin ℝ k (fun q => h.V1 t q - h.V1 (tOf lv h t0 cf s₀) q) (sqr (2 * R)) x‖ ≤ η := by
          intro N
          induction N with
          | zero => intro _; exact ⟨1, zero_lt_one, fun _ _ _ k hk => absurd hk (Nat.not_lt_zero k)⟩
          | succ N ih =>
            intro hall
            obtain ⟨δa, hδa_pos, hδa⟩ := ih fun k hk => hall k (Nat.lt_succ_of_lt hk)
            obtain ⟨δb, hδb_pos, hδb⟩ := hall N (Nat.lt_succ_self N)
            refine ⟨min δa δb, lt_min hδa_pos hδb_pos, fun t ht hcl k hk x hx => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
            · exact hδa t ht (lt_of_lt_of_le hcl (min_le_left _ _)) k hlt x hx
            · exact hδb t ht (lt_of_lt_of_le hcl (min_le_right _ _)) x hx
        obtain ⟨δt, hδt_pos, hδt⟩ := hfin (m + 2) fun k hk => hV1_c k (Nat.lt_succ_iff.mp hk)
        exact ⟨δt, hδt_pos, fun t ht hcl k hk x hx => hδt t ht hcl k (Nat.lt_succ_of_le hk) x hx⟩
      obtain ⟨δt, hδt_pos, hδt⟩ := hV1_all
      obtain ⟨δ3, hδ3_pos, hδ3⟩ := Metric.continuous_iff.mp htOf_p.2.2 s₀ δt hδt_pos
      let δ : ℝ := min δp (min δ1 (min δ2 δ3))
      refine ⟨δ, by dsimp only [δ]; positivity, fun ⟨s, p⟩ hsp => ?_⟩
      have hs_dist : |s - s₀| < δ := by
        have h1 : dist s s₀ ≤ dist (s, p) (s₀, p₀) := by simp [Prod.dist_eq]
        rw [← Real.dist_eq]; exact lt_of_le_of_lt h1 hsp
      have hp_dist : dist p p₀ < δp := by
        have h1 : dist p p₀ ≤ dist (s, p) (s₀, p₀) := by simp [Prod.dist_eq]
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le hsp (min_le_left _ _))
      have hlam_s : 0 < cf.lam (clampS cf.s0 s) := lt_of_lt_of_le hlam_pos (hlam_all s).1
      have hlam_s0 : 0 < cf.lam (clampS cf.s0 s₀) := lt_of_lt_of_le hlam_pos (hlam_all s₀).1
      have hsh_s := (psiFieldR_eventuallyEq_shift ϱ (lv := lv) (h := h) (t0 := t0) hN_pos hlam_s hR1 (hdisj s) p).2 i
      have hsh_s0 := (psiFieldR_eventuallyEq_shift ϱ (lv := lv) (h := h) (t0 := t0) hN_pos hlam_s0 hR1 (hdisj s₀) p).2 i
      have ht_s : tOf lv h t0 cf s ∈ Icc 0 lv.T := ⟨hJ.t0_pos.le.trans (htOf_p.1 s).1.1, (htOf_p.1 s).1.2⟩
      have ht_s0 : tOf lv h t0 cf s₀ ∈ Icc 0 lv.T := ⟨hJ.t0_pos.le.trans (htOf_p.1 s₀).1.1, (htOf_p.1 s₀).1.2⟩
      have hdiff_cm := hBase2 R (lv.nu h.F (tOf lv h t0 cf s))⁻¹ (lv.nu h.F (tOf lv h t0 cf s₀))⁻¹
        (cf.lam (clampS cf.s0 s)) (cf.lam (clampS cf.s0 s₀)) Mv η
        (h.V1 (tOf lv h t0 cf s)) (h.V1 (tOf lv h t0 cf s₀)) hR1 hlam_s hlam_s0 (by dsimp only [Mv]; positivity) hη_pos.le
        (hV1_gev.smooth _ ht_s) (hV1_gev.smooth _ ht_s0) (hV1_bd s) (hV1_bd s₀)
        (hδt _ ht_s (by
          have hs3 : dist s s₀ < δ3 := by
            rw [Real.dist_eq]
            exact lt_of_lt_of_le hs_dist ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          exact Real.dist_eq _ _ ▸ hδ3 s hs3))
      have hpart1 : dist (iteratedFDeriv ℝ i (Ψ s) p) (iteratedFDeriv ℝ i (Ψ s₀) p) ≤ ε / 2 := by
        rw [dist_eq_norm, hsh_s, hsh_s0, ← iteratedFDeriv_sub_apply ((hpsi0_cd s).of_le (by simp)).contDiffAt ((hpsi0_cd s₀).of_le (by simp)).contDiffAt]
        have hfeq : psi0R ϱ lv R h t0 cf s - psi0R ϱ lv R h t0 cf s₀ =
            fun q => ((lv.nu h.F (tOf lv h t0 cf s))⁻¹ * ϱ.toFun (q.1 / (cf.lam (clampS cf.s0 s) * R)) * ϱ.toFun (q.2 / R)) •
                h.V1 (tOf lv h t0 cf s) (q.1 / cf.lam (clampS cf.s0 s), q.2) -
              ((lv.nu h.F (tOf lv h t0 cf s₀))⁻¹ * ϱ.toFun (q.1 / (cf.lam (clampS cf.s0 s₀) * R)) * ϱ.toFun (q.2 / R)) •
                h.V1 (tOf lv h t0 cf s₀) (q.1 / cf.lam (clampS cf.s0 s₀), q.2) := by
          funext q; simp only [Pi.sub_apply]; rw [hpsi0_eq s, hpsi0_eq s₀]
        rw [hfeq]
        refine (hdiff_cm.2 i hi _).trans ?_
        have hB_le : max 1 (max (1 / cf.lam (clampS cf.s0 s)) (1 / cf.lam (clampS cf.s0 s₀))) ≤ Bmax :=
          max_le (le_max_left _ _) (max_le ((div_le_div_of_nonneg_left zero_le_one hlamlo (hlam_lo.trans (hlam_all s).1)).trans (le_max_right _ _))
            ((div_le_div_of_nonneg_left zero_le_one hlamlo (hlam_lo.trans (hlam_all s₀).1)).trans (le_max_right _ _)))
        have hX_le : max (cf.lam (clampS cf.s0 s)) (cf.lam (clampS cf.s0 s₀)) * R ≤ Xmax :=
          mul_le_mul_of_nonneg_right (max_le (hlam_all s).2 (hlam_all s₀).2) (by linarith)
        have ha_cl : |(lv.nu h.F (tOf lv h t0 cf s))⁻¹ - (lv.nu h.F (tOf lv h t0 cf s₀))⁻¹| ≤ η := by
          have hs1 : dist s s₀ < δ1 := by
            rw [Real.dist_eq]
            exact lt_of_lt_of_le hs_dist ((min_le_right _ _).trans (min_le_left _ _))
          exact (Real.dist_eq _ _ ▸ hδ1 s hs1).le
        have hl_cl : |(cf.lam (clampS cf.s0 s))⁻¹ - (cf.lam (clampS cf.s0 s₀))⁻¹| ≤ η := by
          have hs2 : dist s s₀ < δ2 := by
            rw [Real.dist_eq]
            exact lt_of_lt_of_le hs_dist ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          exact (Real.dist_eq _ _ ▸ hδ2 s hs2).le
        have hinner : |(lv.nu h.F (tOf lv h t0 cf s))⁻¹ - (lv.nu h.F (tOf lv h t0 cf s₀))⁻¹| * Mv +
            a0 * η + a0 * (max (cf.lam (clampS cf.s0 s)) (cf.lam (clampS cf.s0 s₀)) * R + (m : ℝ)) * Mv *
              |(cf.lam (clampS cf.s0 s))⁻¹ - (cf.lam (clampS cf.s0 s₀))⁻¹| ≤
            (Mv + a0 + a0 * (Xmax + (m : ℝ)) * Mv + 1) * η := by
          have h1 : |(lv.nu h.F (tOf lv h t0 cf s))⁻¹ - (lv.nu h.F (tOf lv h t0 cf s₀))⁻¹| * Mv ≤ Mv * η := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left ha_cl (by dsimp only [Mv]; positivity)
          have h3 : a0 * (max (cf.lam (clampS cf.s0 s)) (cf.lam (clampS cf.s0 s₀)) * R + (m : ℝ)) * Mv *
              |(cf.lam (clampS cf.s0 s))⁻¹ - (cf.lam (clampS cf.s0 s₀))⁻¹| ≤ a0 * (Xmax + (m : ℝ)) * Mv * η := by
            have ha0_nn : 0 ≤ a0 := abs_nonneg _
            have hMv_nn : 0 ≤ Mv := by dsimp only [Mv]; positivity
            gcongr
          linarith
        calc Cbp * (max 1 (max (1 / cf.lam (clampS cf.s0 s)) (1 / cf.lam (clampS cf.s0 s₀)))) ^ m * _
            ≤ Cbp * Bmax ^ m * ((Mv + a0 + a0 * (Xmax + (m : ℝ)) * Mv + 1) * η) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hB_le m) (by linarith)) hinner ?_ (by dsimp only [Bmax]; positivity)
              dsimp only [Mv, a0]; positivity
          _ = K_s * η := by dsimp only [K_s]; ring
          _ = ε / 2 := by dsimp only [η]; field_simp [hKs_pos.ne']
      have hpart2 : dist (iteratedFDeriv ℝ i (Ψ s₀) p) (iteratedFDeriv ℝ i (Ψ s₀) p₀) < ε / 2 := hδp p hp_dist
      exact lt_of_le_of_lt (dist_triangle _ _ _) (by linarith)
    · intro t ht p hp
      have hs_mem : lv.s h.F t ∈ Icc cf.s0 0 := by
        refine ⟨?_, ?_⟩
        · rw [hJ.s0_eq]; exact hJ.s_mono.monotoneOn ⟨hJ.t0_pos.le, hJ.t0_lt.le⟩ ⟨hJ.t0_pos.le.trans ht.1, ht.2⟩ ht.1
        · rw [← hs_T]; exact hJ.s_mono.monotoneOn ⟨hJ.t0_pos.le.trans ht.1, ht.2⟩ ⟨(hJ.t0_pos.trans hJ.t0_lt).le, le_rfl⟩ ht.2
      have hcl : clampS cf.s0 (lv.s h.F t) = lv.s h.F t := clampS_eq_self hs_mem
      have htinv : tOf lv h t0 cf (lv.s h.F t) = t := htOf_p.2.1 t ht
      have hlam_p : 0 < cf.lam (lv.s h.F t) := by rw [← hcl]; exact lt_of_lt_of_le hlam_pos (hlam_all (lv.s h.F t)).1
      have hP_pos : 0 < 2 * π * (N : ℝ) := by positivity
      have hwrap : wrapPer (2 * π * (N : ℝ)) (cf.lam (lv.s h.F t) * p.1) = cf.lam (lv.s h.F t) * p.1 := by
        have habs : |cf.lam (lv.s h.F t) * p.1| < 2 * π * (N : ℝ) / 2 := by
          rw [abs_mul, abs_of_pos hlam_p]
          have h1 : cf.lam (lv.s h.F t) * |p.1| ≤ cf.lam (lv.s h.F t) * (R / 2) :=
            mul_le_mul_of_nonneg_left hp.1 hlam_p.le
          have h2 := hdisj (lv.s h.F t); rw [hcl] at h2
          linarith
        exact wrapPer_eq_self hP_pos (abs_lt.mp habs).1.le (abs_lt.mp habs).2
      have hϱ1 : ϱ.toFun ((cf.lam (lv.s h.F t) * p.1) / (cf.lam (lv.s h.F t) * R)) = 1 := by
        refine ϱ.one _ ?_
        rw [mul_div_mul_left _ _ hlam_p.ne', abs_div, abs_of_pos (by linarith : 0 < R), div_le_iff₀ (by linarith)]
        linarith [hp.1]
      have hϱ2 : ϱ.toFun (p.2 / R) = 1 := by
        refine ϱ.one _ ?_
        rw [abs_div, abs_of_pos (by linarith : 0 < R), div_le_iff₀ (by linarith)]
        linarith [hp.2]
      have hnu_ne : lv.nu h.F t ≠ 0 := by rw [← htinv]; exact (hnu_pos (lv.s h.F t)).ne'
      dsimp only [Ψ, psiFieldR]; simp only [hN_pos, ↓reduceIte, hwrap]
      dsimp only [psi0R]; rw [hcl, htinv, hϱ1, hϱ2, mul_one, mul_div_cancel_left₀ _ hlam_p.ne', smul_smul,
        mul_one_div_cancel hnu_ne, one_smul]
  obtain ⟨hRb1, hRb_eq⟩ := level_Rb_bounds hlv hL1 hj hL10
  exact hcore lv.Rb hRb1 hRb_eq hadm.V1

/-- Uniform `FieldCmLe m` convergence of `psiField` on both `𝓘` (via `timeI`) and `𝒥` under `StripInput.Tendsto`. -/
theorem psiField_tendsto (ϱ : GevreyBump) (K : OldConsts) (τ c₁ CV cr Cr lamlo : ℝ)
    (hτ : 0 < τ) (hCV : 0 < CV) (hcr : 0 < cr) (hlamlo : 0 < lamlo) (m : ℕ) :
    ∃ Lm : ℝ, ∀ (L1 : ℝ) (j : ℕ) (lv : Level) (lamf : ℝ) (N : ℕ)
      (hn : ℕ → StripInput) (h : StripInput) (t0n : ℕ → ℝ) (t0 : ℝ) (cfn : ℕ → Coeffs) (cf : Coeffs),
      lv = level L1 j → 1 ≤ L1 → 2 ≤ j → Lm ≤ lv.L → lamlo ≤ lamf →
      N = ⌈lv.D ^ (6 / 5 : ℝ)⌉₊ →
      (∀ n, (hn n).Admissible K τ c₁ CV lv ∧ Joint lv lamf τ cr Cr (hn n) (t0n n) (cfn n)) →
      h.Admissible K τ c₁ CV lv → Joint lv lamf τ cr Cr h t0 cf →
      StripInput.Tendsto lv τ hn h →
      ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀,
        (∀ τ' ∈ Icc (0 : ℝ) 1,
          FieldCmLe m (fun p => psiField ϱ lv (hn n) (t0n n) (cfn n) N (timeI (cfn n).s0 (lv.se lamf) τ') p -
            psiField ϱ lv h t0 cf N (timeI cf.s0 (lv.se lamf) τ') p) ε) ∧
        ∀ s ∈ Icc (lv.se lamf) 0,
          FieldCmLe m (fun p => psiField ϱ lv (hn n) (t0n n) (cfn n) N s p -
            psiField ϱ lv h t0 cf N s p) ε := by
  obtain ⟨Cbp, hCbp1, hBase1, hBase2⟩ := basePsi_cm_and_diff ϱ m
  obtain ⟨L_psi, hL_psi⟩ := psiField_props ϱ K τ c₁ CV cr Cr lamlo hCV hcr hlamlo m
  obtain ⟨L_QD, _, hL_QD⟩ := levelOK_Q_le_D 4000 (1 / 5) (1 / 2) (by norm_num) (by norm_num)
  refine ⟨max L_psi (max L_QD 10), fun L1 j lv lamf N hn h t0n t0 cfn cf hlv hL1 hj hL hlam_lo hN hadmn hadm hJ hconv => ?_⟩
  have hok : LevelOK lv := hlv ▸ levelOK_level L1 j hL1 hj
  have hL10 : 10 ≤ lv.L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hL_QD' : L_QD ≤ lv.L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL_psi' : L_psi ≤ lv.L := (le_max_left _ _).trans hL
  have hH_pos : 0 < lv.H := lt_of_lt_of_le zero_lt_one (level_one_le_H hlv hL1)
  have hQ_pos : 0 < lv.Q := lt_of_lt_of_le zero_lt_one (hok.Q_eq ▸ Real.one_le_exp (sq_nonneg _))
  have hD_pos : 0 < lv.D := lt_of_lt_of_le zero_lt_one (by rw [hlv]; change 1 ≤ Params.D L1 j; unfold Params.D; exact Real.one_le_exp (by positivity))
  have hlam_pos : 0 < lamf := lt_of_lt_of_le hlamlo hlam_lo
  have hcore : ∀ (R : ℝ), 1 ≤ R → R = lv.D * lv.Q ^ (1000 : ℝ) →
      (∀ n, GevreyField lv.T (2 * R) (exp (-c₁ * lv.L)) CV 1 (hn n).V1) →
      GevreyField lv.T (2 * R) (exp (-c₁ * lv.L)) CV 1 h.V1 →
      (∀ i : ℕ, ∀ ε > 0, ∃ N0, ∀ n ≥ N0, ∀ t ∈ Icc 0 lv.T, ∀ x ∈ sqr (2 * R),
        ‖iteratedFDerivWithin ℝ i ((hn n).V1 t) (sqr (2 * R)) x -
          iteratedFDerivWithin ℝ i (h.V1 t) (sqr (2 * R)) x‖ ≤ ε) →
      (∀ n, ∀ s : ℝ, ContDiff ℝ (m : ℕ) (psiFieldR ϱ lv R (hn n) (t0n n) (cfn n) N s)) →
      (∀ s : ℝ, ContDiff ℝ (m : ℕ) (psiFieldR ϱ lv R h t0 cf N s)) →
      ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀,
        (∀ τ' ∈ Icc (0 : ℝ) 1,
          FieldCmLe m (fun p => psiFieldR ϱ lv R (hn n) (t0n n) (cfn n) N (timeI (cfn n).s0 (lv.se lamf) τ') p -
            psiFieldR ϱ lv R h t0 cf N (timeI cf.s0 (lv.se lamf) τ') p) ε) ∧
        ∀ s ∈ Icc (lv.se lamf) 0,
          FieldCmLe m (fun p => psiFieldR ϱ lv R (hn n) (t0n n) (cfn n) N s p -
            psiFieldR ϱ lv R h t0 cf N s p) ε := by
    intro R hR1 hR_eq hV1n_gev hV1_gev hV1_conv hΨn_cd hΨ0_cd
    have hN_ge : lv.D ^ (6 / 5 : ℝ) ≤ (N : ℝ) := by rw [hN]; exact Nat.le_ceil _
    have hN_pos : 0 < N := by
      have : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hD_pos _) hN_ge
      exact_mod_cast this
    have hT_nn : 0 ≤ lv.T := (hJ.t0_pos.trans hJ.t0_lt).le
    have hs_T_all : ∀ g : StripInput, lv.s g.F lv.T = 0 := fun _ => by simp [Level.s]
    have hs0_le : cf.s0 ≤ 0 := by
      rw [hJ.s0_eq, ← hs_T_all h]
      exact hJ.s_mono.monotoneOn ⟨hJ.t0_pos.le, hJ.t0_lt.le⟩ ⟨hT_nn, le_rfl⟩ hJ.t0_lt.le
    have hs0n_le : ∀ n, (cfn n).s0 ≤ 0 := fun n => by
      rw [(hadmn n).2.s0_eq, ← hs_T_all (hn n)]
      exact (hadmn n).2.s_mono.monotoneOn ⟨(hadmn n).2.t0_pos.le, (hadmn n).2.t0_lt.le⟩ ⟨hT_nn, le_rfl⟩ (hadmn n).2.t0_lt.le
    have hQ4000_lt : lv.Q ^ (4000 : ℝ) < lv.D ^ (1 / 5 : ℝ) := by
      have hQD := hL_QD lv hL_QD' hok
      have hDp : 0 < lv.D ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hD_pos _
      linarith
    have hdisj_gen : ∀ (cf' : Coeffs) (hs0' : cf'.s0 ≤ 0), cf'.OK cr Cr lv lamf → ∀ s : ℝ,
        lamf ≤ cf'.lam (clampS cf'.s0 s) ∧ cf'.lam (clampS cf'.s0 s) ≤ lv.Q ^ (3000 : ℝ) ∧
        cf'.lam (clampS cf'.s0 s) * R < π * (N : ℝ) / 2 := fun cf' hs0' hok' s => by
      have hb := (coeffs_lam_Bhat_bounds hcr hlam_pos (by linarith) hok hok').2.1 (clampS cf'.s0 s) (clampS_mem hs0' s)
      refine ⟨hb.1, hb.2, ?_⟩
      have hD65 : lv.D * lv.D ^ (1 / 5 : ℝ) = lv.D ^ (6 / 5 : ℝ) := by
        calc lv.D * lv.D ^ (1 / 5 : ℝ) = lv.D ^ (1 : ℝ) * lv.D ^ (1 / 5 : ℝ) := by rw [Real.rpow_one]
          _ = lv.D ^ ((1 : ℝ) + 1 / 5) := (Real.rpow_add hD_pos _ _).symm
          _ = lv.D ^ (6 / 5 : ℝ) := by norm_num
      have hQ_add : lv.Q ^ (3000 : ℝ) * lv.Q ^ (1000 : ℝ) = lv.Q ^ (4000 : ℝ) := by
        rw [← Real.rpow_add hQ_pos]; norm_num
      calc cf'.lam (clampS cf'.s0 s) * R
          ≤ lv.Q ^ (3000 : ℝ) * (lv.D * lv.Q ^ (1000 : ℝ)) := by rw [hR_eq]; gcongr; exact hb.2
        _ = lv.D * lv.Q ^ (4000 : ℝ) := by rw [← hQ_add]; ring
        _ < lv.D * lv.D ^ (1 / 5 : ℝ) := mul_lt_mul_of_pos_left hQ4000_lt hD_pos
        _ = lv.D ^ (6 / 5 : ℝ) := hD65
        _ ≤ (N : ℝ) := hN_ge
        _ < π * (N : ℝ) / 2 := by
          have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
          linarith [mul_lt_mul_of_pos_right Real.pi_gt_three hN_r]
    let Mfact : ℝ := (max 1 CV) ^ (m + 2) * (((m + 1).factorial : ℝ) ^ 2)
    let Mv : ℝ := exp (-c₁ * lv.L) * Mfact
    have hMv_nn : 0 ≤ Mv := by dsimp only [Mv, Mfact]; positivity
    have hV1_bd_gen : ∀ (V : ℝ → ℝ × ℝ → ℝ × ℝ), GevreyField lv.T (2 * R) (exp (-c₁ * lv.L)) CV 1 V →
        ∀ t ∈ Icc 0 lv.T, ∀ k ≤ m + 1, ∀ p ∈ sqr (2 * R),
          ‖iteratedFDerivWithin ℝ k (V t) (sqr (2 * R)) p‖ ≤ Mv := fun V hV t ht k hk p hp => by
      have h1 := hV.bound t ht k p hp
      simp only [one_pow, div_one] at h1
      refine h1.trans ?_
      have hCV_le : CV ^ (k + 1) ≤ (max 1 CV) ^ (m + 2) :=
        (pow_le_pow_left₀ hCV.le (le_max_right 1 CV) (k + 1)).trans (pow_le_pow_right₀ (le_max_left 1 CV) (by omega))
      have hfac : (k.factorial : ℝ) ^ 2 ≤ ((m + 1).factorial : ℝ) ^ 2 := by
        have hle : (k.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_le hk
        exact pow_le_pow_left₀ (by positivity) hle 2
      have hprod : CV ^ (k + 1) * (k.factorial : ℝ) ^ 2 ≤ Mfact :=
        mul_le_mul hCV_le hfac (by positivity) (by positivity)
      dsimp only [Mv]
      calc exp (-c₁ * lv.L) * CV ^ (k + 1) * (k.factorial : ℝ) ^ 2
          = exp (-c₁ * lv.L) * (CV ^ (k + 1) * (k.factorial : ℝ) ^ 2) := by ring
        _ ≤ exp (-c₁ * lv.L) * Mfact := mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    have hpsi0_cd_gen : ∀ (g : StripInput) (t0' : ℝ) (cf' : Coeffs),
        OldHyp K τ lv g.M g.F g.b0 → GevreyField lv.T (2 * R) (exp (-c₁ * lv.L)) CV 1 g.V1 →
        Joint lv lamf τ cr Cr g t0' cf' →
        ∀ s : ℝ, ContDiff ℝ ∞ (psi0R ϱ lv R g t0' cf' s) :=
      fun g t0' cf' hold' hVg hJ' s => by
        have htOf' := (tOf_props hold' hJ').1 s
        have ht0T : tOf lv g t0' cf' s ∈ Icc 0 lv.T := ⟨hJ'.t0_pos.le.trans htOf'.1.1, htOf'.1.2⟩
        have hs0' : cf'.s0 ≤ 0 := by
          rw [hJ'.s0_eq, ← hs_T_all g]
          exact hJ'.s_mono.monotoneOn ⟨hJ'.t0_pos.le, hJ'.t0_lt.le⟩ ⟨hT_nn, le_rfl⟩ hJ'.t0_lt.le
        have hlam_p : 0 < cf'.lam (clampS cf'.s0 s) :=
          lt_of_lt_of_le hlam_pos (hdisj_gen cf' hs0' hJ'.rates s).1
        have hpsi0_eq : psi0R ϱ lv R g t0' cf' s =
            fun p => ((lv.nu g.F (tOf lv g t0' cf' s))⁻¹ * ϱ.toFun (p.1 / (cf'.lam (clampS cf'.s0 s) * R)) *
              ϱ.toFun (p.2 / R)) • g.V1 (tOf lv g t0' cf' s) (p.1 / cf'.lam (clampS cf'.s0 s), p.2) := by
          funext p; dsimp only [psi0R]; congr 1; rw [div_eq_inv_mul, mul_assoc]
        rw [hpsi0_eq]
        exact (hBase1 R (lv.nu g.F (tOf lv g t0' cf' s))⁻¹ (cf'.lam (clampS cf'.s0 s)) Mv
          (g.V1 (tOf lv g t0' cf' s)) hR1 hlam_p hMv_nn (hVg.smooth _ ht0T) (hV1_bd_gen g.V1 hVg _ ht0T)).1
    obtain ⟨_, hcf_lim⟩ := joint_continuous lv hH_pos lamf τ cr Cr hlam_pos hτ K hn h t0n t0 cfn cf
      (fun n => (hadmn n).1.old) hadm.old (fun n => (hadmn n).2) hJ hconv
    obtain ⟨htOf_I, htOf_J⟩ := tOf_unif_tendsto hH_pos hlam_pos hτ
      (fun n => (hadmn n).1.old) hadm.old (fun n => (hadmn n).2) hJ hconv
    obtain ⟨hnu_unif, _⟩ := flow_nu_s_unif_tendsto hT_nn (fun n => (hadmn n).1.old) hadm.old hconv
    have hnu_uc : UniformContinuousOn (lv.nu h.F) (Icc 0 lv.T) := by
      have hF_c : ContinuousOn h.F (Icc 0 lv.T) :=
        continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => fun _ ht => (hadm.old.flow.entry ht a b).continuousWithinAt
      have hnu_c : ContinuousOn (lv.nu h.F) (Icc 0 lv.T) := by
        unfold Level.nu Frame.g
        exact (continuousOn_const.mul ((((continuousOn_entry hF_c 0 0).pow 2).add ((continuousOn_entry hF_c 1 0).pow 2)).sqrt)).div_const _
      exact isCompact_Icc.uniformContinuousOn_of_continuous hnu_c
    have hV1_uc : ∀ η > 0, ∃ δ > 0, ∀ t₁ ∈ Icc 0 lv.T, ∀ t₂ ∈ Icc 0 lv.T, |t₁ - t₂| < δ →
        ∀ k ≤ m + 1, ∀ x ∈ sqr (2 * R),
          ‖iteratedFDerivWithin ℝ k (h.V1 t₁) (sqr (2 * R)) x -
            iteratedFDerivWithin ℝ k (h.V1 t₂) (sqr (2 * R)) x‖ ≤ η := by
      intro η hη
      have hfor_k : ∀ k : ℕ, ∃ δ > 0, ∀ t₁ ∈ Icc 0 lv.T, ∀ t₂ ∈ Icc 0 lv.T, |t₁ - t₂| < δ →
          ∀ x ∈ sqr (2 * R),
            ‖iteratedFDerivWithin ℝ k (h.V1 t₁) (sqr (2 * R)) x -
              iteratedFDerivWithin ℝ k (h.V1 t₂) (sqr (2 * R)) x‖ ≤ η := by
        intro k
        have hcov : ∀ t : ℝ, ∃ r > 0, t ∈ Icc 0 lv.T → ∀ u ∈ Icc 0 lv.T, |u - t| < r →
            ∀ x ∈ sqr (2 * R),
              ‖iteratedFDerivWithin ℝ k (h.V1 u) (sqr (2 * R)) x -
                iteratedFDerivWithin ℝ k (h.V1 t) (sqr (2 * R)) x‖ ≤ η / 2 := fun t => by
          by_cases ht : t ∈ Icc 0 lv.T
          · obtain ⟨r, hr_p, hr⟩ := hV1_gev.cont k t ht (η / 2) (by positivity)
            exact ⟨r, hr_p, fun _ => hr⟩
          · exact ⟨1, zero_lt_one, fun h' => absurd h' ht⟩
        choose r hr_pos hr using hcov
        have hsub : Icc 0 lv.T ⊆ ⋃ t ∈ Icc 0 lv.T, Metric.ball t (r t / 2) := fun t ht =>
          mem_iUnion₂.mpr ⟨t, ht, Metric.mem_ball_self (by have := hr_pos t; positivity)⟩
        obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := isCompact_Icc.elim_finite_subcover_image
          (fun t _ => Metric.isOpen_ball) hsub
        let Fs : Finset ℝ := hF_fin.toFinset
        have hF_ne : Fs.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have h0 : (0 : ℝ) ∈ Icc 0 lv.T := ⟨le_rfl, hT_nn⟩
          obtain ⟨t₀, ht₀F, _⟩ := mem_iUnion₂.mp (hF_cov h0)
          have : t₀ ∈ Fs := hF_fin.mem_toFinset.mpr ht₀F
          simp [hemp] at this
        let δ : ℝ := Fs.inf' hF_ne fun t => r t / 2
        have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hF_ne).mpr fun t _ => by
          have := hr_pos t; positivity
        refine ⟨δ, hδ_pos, fun t₁ ht₁ t₂ ht₂ hclose x hx => ?_⟩
        obtain ⟨t₀, ht₀F, ht₁_ball⟩ := mem_iUnion₂.mp (hF_cov ht₁)
        have ht₀ : t₀ ∈ Icc 0 lv.T := hF_sub ht₀F
        have hδ_le : δ ≤ r t₀ / 2 := Finset.inf'_le (f := fun t => r t / 2) (hF_fin.mem_toFinset.mpr ht₀F)
        have h1 : |t₁ - t₀| < r t₀ := by
          have : |t₁ - t₀| < r t₀ / 2 := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht₁_ball
          linarith [hr_pos t₀]
        have h2 : |t₂ - t₀| < r t₀ := by
          have h1' : |t₁ - t₀| < r t₀ / 2 := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht₁_ball
          calc |t₂ - t₀| = |(t₂ - t₁) + (t₁ - t₀)| := by ring_nf
            _ ≤ |t₂ - t₁| + |t₁ - t₀| := abs_add_le _ _
            _ = |t₁ - t₂| + |t₁ - t₀| := by rw [abs_sub_comm]
            _ < δ + r t₀ / 2 := add_lt_add hclose h1'
            _ ≤ r t₀ / 2 + r t₀ / 2 := by linarith
            _ = r t₀ := by ring
        calc ‖iteratedFDerivWithin ℝ k (h.V1 t₁) (sqr (2 * R)) x - iteratedFDerivWithin ℝ k (h.V1 t₂) (sqr (2 * R)) x‖
            ≤ ‖iteratedFDerivWithin ℝ k (h.V1 t₁) (sqr (2 * R)) x - iteratedFDerivWithin ℝ k (h.V1 t₀) (sqr (2 * R)) x‖ +
              ‖iteratedFDerivWithin ℝ k (h.V1 t₀) (sqr (2 * R)) x - iteratedFDerivWithin ℝ k (h.V1 t₂) (sqr (2 * R)) x‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ η / 2 + η / 2 := add_le_add (hr t₀ ht₀ t₁ ht₁ h1 x hx) (by rw [norm_sub_rev]; exact hr t₀ ht₀ t₂ ht₂ h2 x hx)
          _ = η := by ring
      choose δk hδk_pos hδk using hfor_k
      let δ : ℝ := (Finset.range (m + 2)).inf' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ _)⟩ δk
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun k _ => hδk_pos k
      refine ⟨δ, hδ_pos, fun t₁ ht₁ t₂ ht₂ hcl k hk x hx =>
        hδk k t₁ ht₁ t₂ ht₂ (lt_of_lt_of_le hcl (Finset.inf'_le (f := δk) (Finset.mem_range.2 (by omega)))) x hx⟩
    let Bmax : ℝ := max 1 (1 / lamlo)
    let Xmax : ℝ := lv.Q ^ (3000 : ℝ) * R
    let nu_lo : ℝ := √lamlo / lv.Q ^ (1500 : ℝ)
    have hnu_lo_pos : 0 < nu_lo := by dsimp only [nu_lo]; positivity
    let a_hi : ℝ := nu_lo⁻¹
    let K_tot : ℝ := Cbp * Bmax ^ m * (Mv + a_hi + a_hi * (Xmax + (m : ℝ)) * Mv + 1)
    have hKt_pos : 0 < K_tot := by dsimp only [K_tot, Bmax, Xmax, Mv, a_hi]; positivity
    have hstep_set : ∀ (U : Set ℝ) (σn : ℕ → ℝ → ℝ) (σ : ℝ → ℝ),
        (∀ n, ∀ u ∈ U, σn n u ∈ Icc (cfn n).s0 0) →
        (∀ u ∈ U, σ u ∈ Icc cf.s0 0) →
        (∀ δ > 0, ∃ N0, ∀ n ≥ N0, ∀ u ∈ U, |tOf lv (hn n) (t0n n) (cfn n) (σn n u) - tOf lv h t0 cf (σ u)| ≤ δ) →
        (∀ δ > 0, ∃ N0, ∀ n ≥ N0, ∀ u ∈ U, |(cfn n).lam (σn n u) - cf.lam (σ u)| ≤ δ) →
        ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ u ∈ U,
          FieldCmLe m (fun p => psiFieldR ϱ lv R (hn n) (t0n n) (cfn n) N (σn n u) p -
            psiFieldR ϱ lv R h t0 cf N (σ u) p) ε := by
      intro U σn σ hσn hσ ht_unif hlam_unif ε hε
      let η : ℝ := ε / K_tot
      have hη_pos : 0 < η := by dsimp only [η]; positivity
      obtain ⟨δν, hδν_pos, hδν⟩ := Metric.uniformContinuousOn_iff.mp hnu_uc (nu_lo ^ 2 * η / 2) (by positivity)
      obtain ⟨N_nu, hN_nu⟩ := hnu_unif (nu_lo ^ 2 * η / 2) (by positivity)
      obtain ⟨N_lam, hN_lam⟩ := hlam_unif (lamlo ^ 2 * η) (by positivity)
      obtain ⟨δV, hδV_pos, hδV⟩ := hV1_uc (η / 2) (by positivity)
      have hV1_unif : ∃ N_V, ∀ n ≥ N_V, ∀ k ≤ m + 1, ∀ t ∈ Icc 0 lv.T, ∀ x ∈ sqr (2 * R),
          ‖iteratedFDerivWithin ℝ k ((hn n).V1 t) (sqr (2 * R)) x -
            iteratedFDerivWithin ℝ k (h.V1 t) (sqr (2 * R)) x‖ ≤ η / 2 := by
        have hfor : ∀ k : ℕ, ∃ Nk, ∀ n ≥ Nk, ∀ t ∈ Icc 0 lv.T, ∀ x ∈ sqr (2 * R),
            ‖iteratedFDerivWithin ℝ k ((hn n).V1 t) (sqr (2 * R)) x -
              iteratedFDerivWithin ℝ k (h.V1 t) (sqr (2 * R)) x‖ ≤ η / 2 :=
          fun k => hV1_conv k (η / 2) (by positivity)
        choose Nk hNk using hfor
        refine ⟨(Finset.range (m + 2)).sup Nk, fun n hn' k hk t ht x hx =>
          hNk k n ((Finset.le_sup (f := Nk) (Finset.mem_range.2 (by omega))).trans hn') t ht x hx⟩
      obtain ⟨N_V, hN_V⟩ := hV1_unif
      obtain ⟨N_t, hN_t⟩ := ht_unif (min (δν / 2) (δV / 2)) (by positivity)
      refine ⟨max N_nu (max N_lam (max N_V N_t)), fun n hn' u hu => ?_⟩
      set sn : ℝ := σn n u
      set s : ℝ := σ u
      have hcd_n1 := hΨn_cd n sn
      have hcd_01 := hΨ0_cd s
      have hcd_n2 := hpsi0_cd_gen (hn n) (t0n n) (cfn n) (hadmn n).1.old (hV1n_gev n) (hadmn n).2 sn
      have hcd_02 := hpsi0_cd_gen h t0 cf hadm.old hV1_gev hJ s
      refine ⟨hcd_n1.sub hcd_01, fun k hk p => ?_⟩
      have hcl_n : clampS (cfn n).s0 sn = sn := clampS_eq_self (hσn n u hu)
      have hcl_0 : clampS cf.s0 s = s := clampS_eq_self (hσ u hu)
      have hdn := hdisj_gen (cfn n) (hs0n_le n) (hadmn n).2.rates sn
      have hd0 := hdisj_gen cf hs0_le hJ.rates s
      have hlam_n_p : 0 < (cfn n).lam (clampS (cfn n).s0 sn) := lt_of_lt_of_le hlam_pos hdn.1
      have hlam_0_p : 0 < cf.lam (clampS cf.s0 s) := lt_of_lt_of_le hlam_pos hd0.1
      have hsh_n := (psiFieldR_eventuallyEq_shift ϱ (lv := lv) (h := hn n) (t0 := t0n n) hN_pos hlam_n_p hR1 hdn.2.2 p).2 k
      have hsh_0 := (psiFieldR_eventuallyEq_shift ϱ (lv := lv) (h := h) (t0 := t0) hN_pos hlam_0_p hR1 hd0.2.2 p).2 k
      change ‖iteratedFDeriv ℝ k (psiFieldR ϱ lv R (hn n) (t0n n) (cfn n) N sn - psiFieldR ϱ lv R h t0 cf N s) p‖ ≤ ε
      rw [iteratedFDeriv_sub_apply (hcd_n1.of_le (by exact_mod_cast hk)).contDiffAt (hcd_01.of_le (by exact_mod_cast hk)).contDiffAt,
        hsh_n, hsh_0, ← iteratedFDeriv_sub_apply (hcd_n2.of_le (by simp)).contDiffAt (hcd_02.of_le (by simp)).contDiffAt]
      set tn : ℝ := tOf lv (hn n) (t0n n) (cfn n) sn
      set t : ℝ := tOf lv h t0 cf s
      have htn_p := (tOf_props (hadmn n).1.old (hadmn n).2).1 sn
      have ht_p := (tOf_props hadm.old hJ).1 s
      have htn_mem : tn ∈ Icc 0 lv.T := ⟨(hadmn n).2.t0_pos.le.trans htn_p.1.1, htn_p.1.2⟩
      have ht_mem : t ∈ Icc 0 lv.T := ⟨hJ.t0_pos.le.trans ht_p.1.1, ht_p.1.2⟩
      have htn_cl : |tn - t| ≤ min (δν / 2) (δV / 2) :=
        hN_t n (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn') u hu
      have hnu_n_ge : nu_lo ≤ lv.nu (hn n).F tn := by
        have h1 := nu_lower_of_joint hlv hL1 hj hL10 hlam_pos hcr (hadmn n).2 htn_p.1
        have hsq : √lamlo ≤ √lamf := Real.sqrt_le_sqrt hlam_lo
        exact (div_le_div_of_nonneg_right hsq (by positivity)).trans h1
      have hnu_0_ge : nu_lo ≤ lv.nu h.F t := by
        have h1 := nu_lower_of_joint hlv hL1 hj hL10 hlam_pos hcr hJ ht_p.1
        have hsq : √lamlo ≤ √lamf := Real.sqrt_le_sqrt hlam_lo
        exact (div_le_div_of_nonneg_right hsq (by positivity)).trans h1
      have hnu_n_pos : 0 < lv.nu (hn n).F tn := lt_of_lt_of_le hnu_lo_pos hnu_n_ge
      have hnu_0_pos : 0 < lv.nu h.F t := lt_of_lt_of_le hnu_lo_pos hnu_0_ge
      have ha_diff : |(lv.nu (hn n).F tn)⁻¹ - (lv.nu h.F t)⁻¹| ≤ η := by
        have h1 : |lv.nu (hn n).F tn - lv.nu h.F tn| ≤ nu_lo ^ 2 * η / 2 :=
          hN_nu n ((le_max_left _ _).trans hn') tn htn_mem
        have h2 : |lv.nu h.F tn - lv.nu h.F t| < nu_lo ^ 2 * η / 2 := by
          have hlt : dist tn t < δν := by
            rw [Real.dist_eq]; exact lt_of_le_of_lt (htn_cl.trans (min_le_left _ _)) (by linarith)
          simpa [Real.dist_eq] using hδν tn htn_mem t ht_mem hlt
        have hnu_d : |lv.nu (hn n).F tn - lv.nu h.F t| ≤ nu_lo ^ 2 * η := by
          calc _ = |(lv.nu (hn n).F tn - lv.nu h.F tn) + (lv.nu h.F tn - lv.nu h.F t)| := by ring_nf
            _ ≤ |lv.nu (hn n).F tn - lv.nu h.F tn| + |lv.nu h.F tn - lv.nu h.F t| := abs_add_le _ _
            _ ≤ nu_lo ^ 2 * η / 2 + nu_lo ^ 2 * η / 2 := add_le_add h1 h2.le
            _ = nu_lo ^ 2 * η := by ring
        have hinv : (lv.nu (hn n).F tn)⁻¹ - (lv.nu h.F t)⁻¹ = (lv.nu h.F t - lv.nu (hn n).F tn) / (lv.nu (hn n).F tn * lv.nu h.F t) := by
          field_simp [hnu_n_pos.ne', hnu_0_pos.ne']
        rw [hinv, abs_div, abs_sub_comm, abs_of_pos (mul_pos hnu_n_pos hnu_0_pos)]
        have hden : nu_lo ^ 2 ≤ lv.nu (hn n).F tn * lv.nu h.F t := by rw [sq]; exact mul_le_mul hnu_n_ge hnu_0_ge hnu_lo_pos.le hnu_n_pos.le
        calc _ ≤ (nu_lo ^ 2 * η) / nu_lo ^ 2 := div_le_div₀ (by positivity) hnu_d (sq_pos_of_pos hnu_lo_pos) hden
          _ = η := mul_div_cancel_left₀ η (sq_pos_of_pos hnu_lo_pos).ne'
      have hl_diff : |((cfn n).lam (clampS (cfn n).s0 sn))⁻¹ - (cf.lam (clampS cf.s0 s))⁻¹| ≤ η := by
        rw [hcl_n, hcl_0]
        have h1 : |(cfn n).lam sn - cf.lam s| ≤ lamlo ^ 2 * η :=
          hN_lam n (((le_max_left _ _).trans (le_max_right _ _)).trans hn') u hu
        have hln_ge : lamlo ≤ (cfn n).lam sn := by rw [← hcl_n]; exact hlam_lo.trans hdn.1
        have hl0_ge : lamlo ≤ cf.lam s := by rw [← hcl_0]; exact hlam_lo.trans hd0.1
        have hln_p : 0 < (cfn n).lam sn := lt_of_lt_of_le hlamlo hln_ge
        have hl0_p : 0 < cf.lam s := lt_of_lt_of_le hlamlo hl0_ge
        have hinv : ((cfn n).lam sn)⁻¹ - (cf.lam s)⁻¹ = (cf.lam s - (cfn n).lam sn) / ((cfn n).lam sn * cf.lam s) := by
          field_simp [hln_p.ne', hl0_p.ne']
        rw [hinv, abs_div, abs_sub_comm, abs_of_pos (mul_pos hln_p hl0_p)]
        have hden : lamlo ^ 2 ≤ (cfn n).lam sn * cf.lam s := by rw [sq]; exact mul_le_mul hln_ge hl0_ge hlamlo.le hln_p.le
        calc _ ≤ (lamlo ^ 2 * η) / lamlo ^ 2 := div_le_div₀ (by positivity) h1 (sq_pos_of_pos hlamlo) hden
          _ = η := mul_div_cancel_left₀ η (sq_pos_of_pos hlamlo).ne'
      have hV_diff : ∀ j ≤ m + 1, ∀ x ∈ sqr (2 * R),
          ‖iteratedFDerivWithin ℝ j (fun q => (hn n).V1 tn q - h.V1 t q) (sqr (2 * R)) x‖ ≤ η := by
        intro j hj x hx
        have huniq : UniqueDiffOn ℝ (sqr (2 * R)) := by
          have hsq : sqr (2 * R) = Icc (-(2 * R)) (2 * R) ×ˢ Icc (-(2 * R)) (2 * R) := by
            ext ⟨q1, q2⟩; simp [sqr, abs_le, Prod.le_def]; tauto
          rw [hsq]; exact (uniqueDiffOn_Icc (by linarith)).prod (uniqueDiffOn_Icc (by linarith))
        change ‖iteratedFDerivWithin ℝ j ((hn n).V1 tn - h.V1 t) (sqr (2 * R)) x‖ ≤ η
        rw [iteratedFDerivWithin_sub_apply (((hV1n_gev n).smooth tn htn_mem x hx).of_le (by simp))
          ((hV1_gev.smooth t ht_mem x hx).of_le (by simp)) huniq hx]
        have h1 : ‖iteratedFDerivWithin ℝ j ((hn n).V1 tn) (sqr (2 * R)) x -
            iteratedFDerivWithin ℝ j (h.V1 tn) (sqr (2 * R)) x‖ ≤ η / 2 :=
          hN_V n (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn') j hj tn htn_mem x hx
        have h2 : ‖iteratedFDerivWithin ℝ j (h.V1 tn) (sqr (2 * R)) x -
            iteratedFDerivWithin ℝ j (h.V1 t) (sqr (2 * R)) x‖ ≤ η / 2 :=
          hδV tn htn_mem t ht_mem (lt_of_le_of_lt (htn_cl.trans (min_le_right _ _)) (by linarith)) j hj x hx
        calc _ ≤ ‖iteratedFDerivWithin ℝ j ((hn n).V1 tn) (sqr (2 * R)) x -
                  iteratedFDerivWithin ℝ j (h.V1 tn) (sqr (2 * R)) x‖ +
                ‖iteratedFDerivWithin ℝ j (h.V1 tn) (sqr (2 * R)) x -
                  iteratedFDerivWithin ℝ j (h.V1 t) (sqr (2 * R)) x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ η / 2 + η / 2 := add_le_add h1 h2
          _ = η := by ring
      have hdiff_cm := hBase2 R (lv.nu (hn n).F tn)⁻¹ (lv.nu h.F t)⁻¹
        ((cfn n).lam (clampS (cfn n).s0 sn)) (cf.lam (clampS cf.s0 s)) Mv η
        ((hn n).V1 tn) (h.V1 t) hR1 hlam_n_p hlam_0_p hMv_nn hη_pos.le
        ((hV1n_gev n).smooth tn htn_mem) (hV1_gev.smooth t ht_mem)
        (hV1_bd_gen (hn n).V1 (hV1n_gev n) tn htn_mem) (hV1_bd_gen h.V1 hV1_gev t ht_mem) hV_diff
      have hfeq : psi0R ϱ lv R (hn n) (t0n n) (cfn n) sn - psi0R ϱ lv R h t0 cf s =
          fun q => ((lv.nu (hn n).F tn)⁻¹ * ϱ.toFun (q.1 / ((cfn n).lam (clampS (cfn n).s0 sn) * R)) * ϱ.toFun (q.2 / R)) •
              (hn n).V1 tn (q.1 / (cfn n).lam (clampS (cfn n).s0 sn), q.2) -
            ((lv.nu h.F t)⁻¹ * ϱ.toFun (q.1 / (cf.lam (clampS cf.s0 s) * R)) * ϱ.toFun (q.2 / R)) •
              h.V1 t (q.1 / cf.lam (clampS cf.s0 s), q.2) := by
        funext q; simp only [Pi.sub_apply, psi0R, tn, t]; congr 1 <;> (congr 1; ring)
      rw [hfeq]
      refine (hdiff_cm.2 k hk _).trans ?_
      have hB_le : max 1 (max (1 / (cfn n).lam (clampS (cfn n).s0 sn)) (1 / cf.lam (clampS cf.s0 s))) ≤ Bmax :=
        max_le (le_max_left _ _) (max_le ((div_le_div_of_nonneg_left zero_le_one hlamlo (hlam_lo.trans hdn.1)).trans (le_max_right _ _))
          ((div_le_div_of_nonneg_left zero_le_one hlamlo (hlam_lo.trans hd0.1)).trans (le_max_right _ _)))
      have hX_le : max ((cfn n).lam (clampS (cfn n).s0 sn)) (cf.lam (clampS cf.s0 s)) * R ≤ Xmax :=
        mul_le_mul_of_nonneg_right (max_le hdn.2.1 hd0.2.1) (by linarith)
      have ha0_le : |(lv.nu h.F t)⁻¹| ≤ a_hi := by
        rw [abs_inv, abs_of_pos hnu_0_pos]; exact inv_anti₀ hnu_lo_pos hnu_0_ge
      have hinner : |(lv.nu (hn n).F tn)⁻¹ - (lv.nu h.F t)⁻¹| * Mv +
          |(lv.nu h.F t)⁻¹| * η + |(lv.nu h.F t)⁻¹| * (max ((cfn n).lam (clampS (cfn n).s0 sn)) (cf.lam (clampS cf.s0 s)) * R + (m : ℝ)) * Mv *
            |((cfn n).lam (clampS (cfn n).s0 sn))⁻¹ - (cf.lam (clampS cf.s0 s))⁻¹| ≤
          (Mv + a_hi + a_hi * (Xmax + (m : ℝ)) * Mv + 1) * η := by
        have h1 : |(lv.nu (hn n).F tn)⁻¹ - (lv.nu h.F t)⁻¹| * Mv ≤ Mv * η := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left ha_diff hMv_nn
        have h2 : |(lv.nu h.F t)⁻¹| * η ≤ a_hi * η := mul_le_mul_of_nonneg_right ha0_le hη_pos.le
        have h3 : |(lv.nu h.F t)⁻¹| * (max ((cfn n).lam (clampS (cfn n).s0 sn)) (cf.lam (clampS cf.s0 s)) * R + (m : ℝ)) * Mv *
            |((cfn n).lam (clampS (cfn n).s0 sn))⁻¹ - (cf.lam (clampS cf.s0 s))⁻¹| ≤ a_hi * (Xmax + (m : ℝ)) * Mv * η := by
          gcongr
        linarith
      calc Cbp * (max 1 (max (1 / (cfn n).lam (clampS (cfn n).s0 sn)) (1 / cf.lam (clampS cf.s0 s)))) ^ m * _
          ≤ Cbp * Bmax ^ m * ((Mv + a_hi + a_hi * (Xmax + (m : ℝ)) * Mv + 1) * η) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hB_le m) (by linarith)) hinner ?_ (by dsimp only [Bmax]; positivity)
            dsimp only [Mv]; positivity
        _ = K_tot * η := by dsimp only [K_tot]; ring
        _ = ε := by dsimp only [η]; field_simp [hKt_pos.ne']
    have hse_neg : lv.se lamf ≤ 0 := by
      unfold Level.se Level.S Level.h
      have : 0 ≤ log lv.Q ^ 2 / (lamf / lv.L ^ 12) := by positivity
      linarith
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hstep_set (Icc 0 1) (fun n τ' => timeI (cfn n).s0 (lv.se lamf) τ')
      (fun τ' => timeI cf.s0 (lv.se lamf) τ')
      (fun n τ' hτ' => by
        unfold timeI; have hlt : (cfn n).s0 < lv.se lamf := by rw [(hadmn n).2.s0_eq]; exact (hadmn n).2.s0_lt
        have h1 : 0 ≤ τ' * (lv.se lamf - (cfn n).s0) := mul_nonneg hτ'.1 (by linarith)
        have h2 : (1 - τ') * (cfn n).s0 ≤ (1 - τ') * lv.se lamf := mul_le_mul_of_nonneg_left hlt.le (by linarith [hτ'.2])
        exact ⟨by linarith, by linarith⟩)
      (fun τ' hτ' => by
        unfold timeI; have hlt : cf.s0 < lv.se lamf := by rw [hJ.s0_eq]; exact hJ.s0_lt
        have h1 : 0 ≤ τ' * (lv.se lamf - cf.s0) := mul_nonneg hτ'.1 (by linarith)
        have h2 : (1 - τ') * cf.s0 ≤ (1 - τ') * lv.se lamf := mul_le_mul_of_nonneg_left hlt.le (by linarith [hτ'.2])
        exact ⟨by linarith, by linarith⟩)
      htOf_I (fun δ hδ => by
        obtain ⟨N0, hN0⟩ := hcf_lim.2 δ hδ
        exact ⟨N0, fun n hn' τ' hτ' => ((hN0 n hn').1 τ' hτ').1⟩) ε hε
    obtain ⟨N₂, hN₂⟩ := hstep_set (Icc (lv.se lamf) 0) (fun _ s => s) (fun s => s)
      (fun n s hs => ⟨((hadmn n).2.s0_eq ▸ (hadmn n).2.s0_lt).le.trans hs.1, hs.2⟩)
      (fun s hs => ⟨(hJ.s0_eq ▸ hJ.s0_lt).le.trans hs.1, hs.2⟩)
      htOf_J (fun δ hδ => by
        obtain ⟨N0, hN0⟩ := hcf_lim.2 δ hδ
        exact ⟨N0, fun n hn' s hs => ((hN0 n hn').2 s hs).1⟩) ε hε
    exact ⟨max N₁ N₂, fun n hn' =>
      ⟨hN₁ n ((le_max_left _ _).trans hn'), hN₂ n ((le_max_right _ _).trans hn')⟩⟩
  obtain ⟨hRb1, hRb_eq⟩ := level_Rb_bounds hlv hL1 hj hL10
  exact hcore lv.Rb hRb1 hRb_eq (fun n => (hadmn n).1.V1) hadm.V1 hconv.2.2.2
    (fun n s => ((hL_psi L1 j lv lamf (hn n) (t0n n) (cfn n) N hlv hL1 hj hL_psi' hlam_lo hN (hadmn n).1 (hadmn n).2).2.1 s).1)
    (fun s => ((hL_psi L1 j lv lamf h t0 cf N hlv hL1 hj hL_psi' hlam_lo hN hadm hJ).2.1 s).1)

end SQG.RefClose
