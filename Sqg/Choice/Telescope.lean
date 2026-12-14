/-
Scale separation `(e:radii)`, dyadic kernel integration, telescoping derivative estimates
`(e:telescope)`, Taylor remainder, `oldFar` difference, chart rescaling, and oddness helpers
for `sqg.tex` §5.4.

Used to prove `three_hyp`, `v0_gevrey`, and `matrix_step` in `Sqg/Choice/Main.lean`.
-/
import Sqg.Choice.KernelIntegral
import Sqg.Choice.ChartInt

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace SQG

namespace ChoiceAux

/-! ### 1. Scale separation and parameter bounds -/

lemma Q_prev_rpow (L1 : ℝ) (h1 : 1 ≤ L1) (i : ℕ) :
    (level L1 (i + 1)).Q = exp (16 / 25 * log (level L1 (i + 2)).L ^ 2) := by
  have hL : (level L1 (i + 2)).L = (level L1 (i + 1)).L ^ (5 / 4 : ℝ) := by
    show Params.L L1 (i + 2) = Params.L L1 (i + 1) ^ (5 / 4 : ℝ)
    exact Params.L_succ L1 (i + 1) (by linarith)
  have hLpos : 0 < (level L1 (i + 1)).L := Params.L_pos L1 (i + 1) h1
  have hlog : log (level L1 (i + 2)).L = 5 / 4 * log (level L1 (i + 1)).L := by
    rw [hL, Real.log_rpow hLpos]
  show exp (log (level L1 (i + 1)).L ^ 2) = exp (16 / 25 * log (level L1 (i + 2)).L ^ 2)
  congr 1
  rw [hlog]; ring

/-- `𝓜_{j-1} = Q_j^{6400}` (`sqg.tex` line 942), stated in exponential form to avoid
unfolding large powers in `linarith`. -/
lemma calM_prev_eq_exp (L1 : ℝ) (h1 : 1 ≤ L1) (i : ℕ) :
    (level L1 (i + 1)).calM = exp (6400 * log (level L1 (i + 2)).L ^ 2) := by
  have hQ := Q_prev_rpow L1 h1 i
  unfold Level.calM
  rw [hQ, ← Real.exp_natCast_mul]
  congr 1; push_cast; ring

lemma calM_eq_exp (L1 : ℝ) (j : ℕ) : (level L1 j).calM = exp (10000 * log (level L1 j).L ^ 2) := by
  unfold Level.calM
  have hQ : (level L1 j).Q = exp (log (level L1 j).L ^ 2) := rfl
  rw [hQ, ← Real.exp_natCast_mul]
  congr 1

lemma sqrt_calM_eq_exp (L1 : ℝ) (j : ℕ) : √((level L1 j).calM) = exp (5000 * log (level L1 j).L ^ 2) := by
  rw [calM_eq_exp, ← Real.exp_half]
  congr 1; ring

lemma calM_prev_div30_ge_sqrt (L1 : ℝ) (he : exp 1 ≤ L1) (i : ℕ) :
    √((level L1 (i + 2)).calM) ≤ (level L1 (i + 1)).calM / 30 := by
  have h1 : 1 ≤ L1 := le_trans (by linarith [add_one_le_exp (1 : ℝ)]) he
  have hLge : exp 1 ≤ (level L1 (i + 2)).L :=
    le_trans he (Params.L1_le_L L1 (i + 2) h1 (by omega))
  have hlog1 : 1 ≤ log (level L1 (i + 2)).L := by
    have := Real.log_le_log (exp_pos 1) hLge
    rwa [Real.log_exp] at this
  have hsq1 : 1 ≤ log (level L1 (i + 2)).L ^ 2 := by nlinarith
  rw [sqrt_calM_eq_exp, calM_prev_eq_exp L1 h1 i, le_div_iff₀ (by norm_num : (0 : ℝ) < 30)]
  have h30 : (30 : ℝ) ≤ exp (1400 * log (level L1 (i + 2)).L ^ 2) := by
    have h1400 : (30 : ℝ) ≤ 1400 * log (level L1 (i + 2)).L ^ 2 := by linarith
    exact h1400.trans (by linarith [add_one_le_exp (1400 * log (level L1 (i + 2)).L ^ 2)])
  calc exp (5000 * log (level L1 (i + 2)).L ^ 2) * 30
      ≤ exp (5000 * log (level L1 (i + 2)).L ^ 2) * exp (1400 * log (level L1 (i + 2)).L ^ 2) :=
        mul_le_mul_of_nonneg_left h30 (exp_pos _).le
    _ = exp (6400 * log (level L1 (i + 2)).L ^ 2) := by rw [← exp_add]; congr 1; ring

lemma exp_neg_calM_prev_le_sqrt (L1 : ℝ) (he : exp 1 ≤ L1) (i : ℕ) :
    exp (-(level L1 (i + 1)).calM / 30) ≤ exp (-√((level L1 (i + 2)).calM)) := by
  apply exp_le_exp.2
  have := calM_prev_div30_ge_sqrt L1 he i
  linarith

/-- Master scale comparison: for any `A > 0` and `c > 0`, `Q_j ^ A ≤ exp (c * √L_{j-1})`
uniformly for all `j ≥ 2` and `L1` sufficiently large. -/
lemma Q_rpow_le_exp_sqrt {A c : ℝ} (hA : 0 < A) (hc : 0 < c) :
    ∃ L₀ : ℝ, ∀ L1 : ℝ, L₀ ≤ L1 → ∀ j : ℕ, 2 ≤ j →
      (level L1 j).Q ^ A ≤ exp (c * √(level L1 j).l) := by
  refine ⟨max 1 ((100 * A / c) ^ 4), fun L1 hL1 j hj => ?_⟩
  have h1 : 1 ≤ L1 := le_trans (le_max_left _ _) hL1
  have hpow : (100 * A / c) ^ 4 ≤ L1 := le_trans (le_max_right _ _) hL1
  set l := (level L1 j).l with hl_def
  have hl_ge : L1 ≤ l := by
    have : l = Params.L L1 (j - 1) := rfl
    rw [this]; exact Params.L1_le_L L1 (j - 1) h1 (by omega)
  have hl1 : 1 ≤ l := le_trans h1 hl_ge
  have hlpos : 0 < l := lt_of_lt_of_le one_pos hl1
  have hL : (level L1 j).L = l ^ (5 / 4 : ℝ) := by
    have hjm : j = (j - 1) + 1 := by omega
    show Params.L L1 j = Params.L L1 (j - 1) ^ (5 / 4 : ℝ)
    conv_lhs => rw [hjm]
    exact Params.L_succ L1 (j - 1) (by linarith)
  have hlogL : log (level L1 j).L = 5 / 4 * log l := by
    rw [hL, Real.log_rpow hlpos]
  have hlog_le : log l ≤ 8 * l ^ (1 / 8 : ℝ) := by
    have h0 := Real.log_le_sub_one_of_pos (rpow_pos_of_pos hlpos (1 / 8 : ℝ))
    rw [Real.log_rpow hlpos] at h0
    linarith
  have hlog_nn : 0 ≤ log l := Real.log_nonneg hl1
  have hlog_sq : log l ^ 2 ≤ 64 * l ^ (1 / 4 : ℝ) := by
    have hsq : log l ^ 2 ≤ (8 * l ^ (1 / 8 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hlog_le 2
    have hpow2 : (l ^ (1 / 8 : ℝ)) ^ 2 = l ^ (1 / 4 : ℝ) := by
      rw [← rpow_natCast, ← rpow_mul hlpos.le]; norm_num
    calc log l ^ 2 ≤ 64 * (l ^ (1 / 8 : ℝ)) ^ 2 := by linarith
      _ = 64 * l ^ (1 / 4 : ℝ) := by rw [hpow2]
  have h14_ge : 100 * A / c ≤ l ^ (1 / 4 : ℝ) := by
    have hbase : (100 * A / c) ^ 4 ≤ l := le_trans hpow hl_ge
    have h := rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← rpow_natCast (100 * A / c) 4, ← rpow_mul (by positivity)] at h
    norm_num at h
    exact h
  have hsqrt_eq : l ^ (1 / 4 : ℝ) * l ^ (1 / 4 : ℝ) = √l := by
    rw [← rpow_add hlpos, Real.sqrt_eq_rpow]; norm_num
  have hexp_le : A * log (level L1 j).L ^ 2 ≤ c * √l := by
    have h1' : A * log (level L1 j).L ^ 2 = (25 / 16) * A * log l ^ 2 := by rw [hlogL]; ring
    have h2' : (25 / 16) * A * log l ^ 2 ≤ 100 * A * l ^ (1 / 4 : ℝ) := by
      nlinarith [hlog_sq]
    have h3' : 100 * A ≤ c * l ^ (1 / 4 : ℝ) := by
      have := (div_le_iff₀ hc).1 h14_ge; linarith
    have h4' : 100 * A * l ^ (1 / 4 : ℝ) ≤ c * (l ^ (1 / 4 : ℝ) * l ^ (1 / 4 : ℝ)) := by
      have := mul_le_mul_of_nonneg_right h3' (rpow_nonneg hlpos.le (1 / 4 : ℝ))
      linarith
    rw [hsqrt_eq] at h4'
    linarith
  have hQeq : (level L1 j).Q ^ A = exp (A * log (level L1 j).L ^ 2) := by
    show exp (log (level L1 j).L ^ 2) ^ A = _
    rw [← Real.exp_mul]; congr 1; ring
  rw [hQeq]
  exact exp_le_exp.2 hexp_le

section LinearL
attribute [local irreducible] Level.calM

/-- `A * L_j ≤ calM_j / 60` uniformly for all `j ≥ 1` and `L1` large. -/
lemma linear_L_le_calM_div60 {A : ℝ} (_hA : 0 < A) :
    ∃ L₀ : ℝ, ∀ L1 : ℝ, L₀ ≤ L1 → ∀ j : ℕ, 1 ≤ j →
      A * Params.L L1 j ≤ (level L1 j).calM / 60 := by
  refine ⟨max (exp 1) (60 * A + 1), fun L1 hL1 j hj => ?_⟩
  have he : exp 1 ≤ L1 := le_trans (le_max_left _ _) hL1
  have h60 : 60 * A + 1 ≤ L1 := le_trans (le_max_right _ _) hL1
  have h1 : 1 ≤ L1 := le_trans (by linarith [add_one_le_exp (1 : ℝ)]) he
  have hLge : L1 ≤ Params.L L1 j := Params.L1_le_L L1 j h1 hj
  have hLe : exp 1 ≤ Params.L L1 j := le_trans he hLge
  have hlog1 : 1 ≤ log (Params.L L1 j) := by
    have := Real.log_le_log (exp_pos 1) hLe
    rwa [Real.log_exp] at this
  have hLpos : 0 < Params.L L1 j := Params.L_pos L1 j h1
  have hL_le_Q : Params.L L1 j ≤ (level L1 j).Q := by
    show Params.L L1 j ≤ exp (log (Params.L L1 j) ^ 2)
    calc Params.L L1 j = exp (log (Params.L L1 j)) := (exp_log hLpos).symm
      _ ≤ exp (log (Params.L L1 j) ^ 2) := exp_le_exp.2 (by nlinarith)
  have hsq : Params.L L1 j ^ 2 ≤ (level L1 j).calM := by
    have h1' : Params.L L1 j ^ 2 ≤ (level L1 j).Q ^ 2 :=
      pow_le_pow_left₀ hLpos.le hL_le_Q 2
    have h2' : (level L1 j).Q ^ 2 ≤ (level L1 j).calM := by
      have hL2 : 2 * log (level L1 j).L ^ 2 ≤ 10000 * log (level L1 j).L ^ 2 := by
        nlinarith [sq_nonneg (log (level L1 j).L)]
      rw [calM_eq_exp]
      have hQ2 : (level L1 j).Q ^ 2 = exp (2 * log (level L1 j).L ^ 2) := by
        have hQ : (level L1 j).Q = exp (log (level L1 j).L ^ 2) := rfl
        rw [hQ, ← Real.exp_natCast_mul]; congr 1
      rw [hQ2]
      exact exp_le_exp.2 hL2
    exact h1'.trans h2'
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 60)]
  have hmul : A * Params.L L1 j * 60 ≤ Params.L L1 j ^ 2 := by nlinarith
  exact hmul.trans hsq

end LinearL

/-- `(e:radii)` base step (`i = 0`, paper `j = 2`): `w_2 / g_0 ≤ exp (-0.9 * √L_1)` when
`1 / g_0 ≤ K.C`. -/
lemma radii_step_zero (K : OldConsts) :
    ∃ L₀ : ℝ, ∀ L1 : ℝ, L₀ ≤ L1 → ∀ g0 : ℝ, 0 < g0 → 1 / g0 ≤ K.C →
      Params.w L1 2 / g0 ≤ exp (-0.9 * √(Params.L L1 1)) := by
  set M := max (log (max K.C 1)) 0 + 1
  refine ⟨max 1 ((10 * M) ^ 2), fun L1 hL1 g0 _ hinv => ?_⟩
  have hsq : (10 * M) ^ 2 ≤ L1 := le_trans (le_max_right _ _) hL1
  have hsqrt : 10 * M ≤ √L1 := by
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at this
  have hKC : K.C ≤ exp (0.1 * √L1) := by
    have hKCpos : 0 < max K.C 1 := by positivity
    calc K.C ≤ max K.C 1 := le_max_left _ _
      _ = exp (log (max K.C 1)) := (exp_log hKCpos).symm
      _ ≤ exp M := exp_le_exp.2 (by linarith [le_max_left (log (max K.C 1)) 0])
      _ ≤ exp (0.1 * √L1) := exp_le_exp.2 (by linarith)
  have hw2 : Params.w L1 2 = exp (-√(Params.L L1 1)) := by simp [Params.w]
  rw [hw2, Params.L_one]
  calc exp (-√L1) / g0
      = exp (-√L1) * (1 / g0) := by ring
    _ ≤ exp (-√L1) * K.C := mul_le_mul_of_nonneg_left hinv (exp_pos _).le
    _ ≤ exp (-√L1) * exp (0.1 * √L1) := mul_le_mul_of_nonneg_left hKC (exp_pos _).le
    _ = exp (-0.9 * √L1) := by rw [← exp_add]; congr 1; ring

/-- `(e:radii)` inductive step (`i ≥ 1`, paper `j = i + 2 ≥ 3`):
`(w_{i+3}/g_cur) / (w_{i+2}/g_prev) ≤ exp (-0.9 * √L_{i+2})` when `g_prev/g_cur ≤ K.C`. -/
lemma radii_step_succ (K : OldConsts) :
    ∃ L₀ : ℝ, ∀ L1 : ℝ, L₀ ≤ L1 → ∀ i : ℕ, ∀ gPrev gCur : ℝ,
      0 < gPrev → 0 < gCur → gPrev / gCur ≤ K.C →
      (Params.w L1 (i + 3) / gCur) / (Params.w L1 (i + 2) / gPrev) ≤
        exp (-0.9 * √(Params.L L1 (i + 2))) := by
  set M := max (log (max K.C 1)) 0 + 1
  refine ⟨max (max 1 (20 ^ 8 : ℝ)) ((20 * M) ^ 2), fun L1 hL1 i gPrev gCur hgp hgc hrat => ?_⟩
  have h1 : 1 ≤ L1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL1
  have h20 : (20 ^ 8 : ℝ) ≤ L1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL1
  have hM : (20 * M) ^ 2 ≤ L1 := le_trans (le_max_right _ _) hL1
  set lprev := Params.L L1 (i + 1)
  set lcur := Params.L L1 (i + 2)
  have hlp_ge : L1 ≤ lprev := Params.L1_le_L L1 (i + 1) h1 (by omega)
  have hlc_ge : L1 ≤ lcur := Params.L1_le_L L1 (i + 2) h1 (by omega)
  have hlp_pos : 0 < lprev := Params.L_pos L1 (i + 1) h1
  have hlc_eq : lcur = lprev ^ (5 / 4 : ℝ) := Params.L_succ L1 (i + 1) (by linarith)
  have hsqrt_ratio : 20 * √lprev ≤ √lcur := by
    have h18 : (20 : ℝ) ≤ lprev ^ (1 / 8 : ℝ) := by
      have h := rpow_le_rpow (by positivity) (le_trans h20 hlp_ge) (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [← rpow_natCast (20 : ℝ) 8, ← rpow_mul (by positivity)] at h
      norm_num at h
      exact h
    have hprod : lprev ^ (1 / 8 : ℝ) * √lprev = √lcur := by
      rw [hlc_eq, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← rpow_mul hlp_pos.le, ← rpow_add hlp_pos]
      norm_num
    rw [← hprod]
    exact mul_le_mul_of_nonneg_right h18 (Real.sqrt_nonneg _)
  have hsqrt_M : 20 * M ≤ √lcur := by
    have := Real.sqrt_le_sqrt (le_trans hM hlc_ge)
    rwa [Real.sqrt_sq (by positivity)] at this
  have hKC : K.C ≤ exp (0.05 * √lcur) := by
    have hKCpos : 0 < max K.C 1 := by positivity
    calc K.C ≤ max K.C 1 := le_max_left _ _
      _ = exp (log (max K.C 1)) := (exp_log hKCpos).symm
      _ ≤ exp M := exp_le_exp.2 (by linarith [le_max_left (log (max K.C 1)) 0])
      _ ≤ exp (0.05 * √lcur) := exp_le_exp.2 (by linarith)
  have hw3 : Params.w L1 (i + 3) = exp (-√lcur) := by simp [Params.w, lcur]
  have hw2 : Params.w L1 (i + 2) = exp (-√lprev) := by simp [Params.w, lprev]
  have hrew : (Params.w L1 (i + 3) / gCur) / (Params.w L1 (i + 2) / gPrev) =
      (Params.w L1 (i + 3) / Params.w L1 (i + 2)) * (gPrev / gCur) := by
    field_simp
  rw [hrew, hw3, hw2, ← exp_sub]
  calc exp (-√lcur - -√lprev) * (gPrev / gCur)
      ≤ exp (-√lcur - -√lprev) * K.C := mul_le_mul_of_nonneg_left hrat (exp_pos _).le
    _ ≤ exp (-√lcur - -√lprev) * exp (0.05 * √lcur) :=
        mul_le_mul_of_nonneg_left hKC (exp_pos _).le
    _ = exp (-√lcur + √lprev + 0.05 * √lcur) := by rw [← exp_add]; congr 1; ring
    _ ≤ exp (-0.9 * √lcur) := exp_le_exp.2 (by linarith)

/-- Upper bound `B_*(t) ≤ Q^{120}` from `OldHyp`, for `exp 1 ≤ L1` and `j ≥ 2`. -/
lemma Bstar_upper {K : OldConsts} {τ L1 : ℝ} (he : exp 1 ≤ L1) {j : ℕ} (hj : 2 ≤ j)
    {M F : ℝ → Mat2} {b0 : ℝ → ℝ} (ho : OldHyp K τ (level L1 j) M F b0)
    {t : ℝ} (ht : t ∈ Icc 0 (level L1 j).T) :
    (level L1 j).Bstar F t ≤ (level L1 j).Q ^ 120 := by
  set lv := level L1 j
  have h1 : 1 ≤ L1 := le_trans (by linarith [add_one_le_exp (1 : ℝ)]) he
  have hLge : exp 1 ≤ lv.L := le_trans he (Params.L1_le_L L1 j h1 (by omega))
  have hLpos : 0 < lv.L := lt_of_lt_of_le (exp_pos 1) hLge
  have hlog1 : 1 ≤ log lv.L := by
    have := Real.log_le_log (exp_pos 1) hLge
    rwa [Real.log_exp] at this
  have hL_le_Q : lv.L ≤ lv.Q := by
    show lv.L ≤ exp (log lv.L ^ 2)
    calc lv.L = exp (log lv.L) := (exp_log hLpos).symm
      _ ≤ exp (log lv.L ^ 2) := exp_le_exp.2 (by nlinarith)
  have hQ_ge_e : exp 1 ≤ lv.Q := le_trans hLge hL_le_Q
  have hQ1 : 1 ≤ lv.Q := le_trans (by linarith [add_one_le_exp (1 : ℝ)]) hQ_ge_e
  have hQ2 : (2 : ℝ) ≤ lv.Q := le_trans (by linarith [add_one_le_exp (1 : ℝ)]) hQ_ge_e
  have hT_le : lv.T ≤ lv.Q ^ 12 := by
    have hT : lv.T = L1 ^ 12 := rfl
    have hL1_le_Q : L1 ≤ lv.Q := le_trans (Params.L1_le_L L1 j h1 (by omega)) hL_le_Q
    rw [hT]; exact pow_le_pow_left₀ (by linarith) hL1_le_Q 12
  have hrat_R : Frame.g F t / lv.R F ≤ lv.L := ho.ratio t lv.T ht.1 ht.2 le_rfl
  have hfirst : Frame.g F t ^ 2 / lv.R F ^ 2 ≤ lv.Q ^ 2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ (div_nonneg (ho.flow.g_pos ho.trace ht).le
      (ho.flow.g_pos ho.trace (right_mem_Icc.2 (ht.1.trans ht.2))).le)
      (hrat_R.trans hL_le_Q) 2
  have hg_cont : ContinuousOn (Frame.g F) (Icc 0 lv.T) :=
    frame_g_continuousOn ho.flow
  have hint_cont : ContinuousOn
      (fun u => Frame.g F t ^ 2 / Frame.g F u ^ 2 * (2 + 2 * lv.Q ^ 100)) (Icc t lv.T) := by
    have hsub : Icc t lv.T ⊆ Icc 0 lv.T := Icc_subset_Icc_left ht.1
    refine ((continuousOn_const.div ((hg_cont.mono hsub).pow 2) fun u hu =>
      pow_ne_zero 2 (ho.flow.g_pos ho.trace (hsub hu)).ne').mul continuousOn_const)
  have hpt : ∀ u ∈ Icc t lv.T,
      Frame.g F t ^ 2 / Frame.g F u ^ 2 * (2 + 2 * lv.Q ^ 100) ≤ lv.Q ^ 2 * (4 * lv.Q ^ 100) := by
    intro u hu
    have hrat : Frame.g F t / Frame.g F u ≤ lv.Q :=
      (ho.ratio t u ht.1 hu.1 hu.2).trans hL_le_Q
    have hsq : Frame.g F t ^ 2 / Frame.g F u ^ 2 ≤ lv.Q ^ 2 := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (div_nonneg (ho.flow.g_pos ho.trace ht).le
        (ho.flow.g_pos ho.trace ⟨ht.1.trans hu.1, hu.2⟩).le) hrat 2
    have hQ100_ge1 : (1 : ℝ) ≤ lv.Q ^ 100 := one_le_pow₀ hQ1
    have h2 : 2 + 2 * lv.Q ^ 100 ≤ 4 * lv.Q ^ 100 := by linarith
    exact mul_le_mul hsq h2 (by positivity) (by positivity)
  have hint_le : ∫ u in t..lv.T, Frame.g F t ^ 2 / Frame.g F u ^ 2 * (2 + 2 * lv.Q ^ 100) ≤
      lv.T * (lv.Q ^ 2 * (4 * lv.Q ^ 100)) := by
    have hmono := intervalIntegral.integral_mono_on ht.2
      (hint_cont.intervalIntegrable_of_Icc ht.2) (intervalIntegrable_const (μ := volume)) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hlen : lv.T - t ≤ lv.T := by linarith [ht.1]
    exact hmono.trans (mul_le_mul_of_nonneg_right hlen (by positivity))
  have hsec : lv.T * (lv.Q ^ 2 * (4 * lv.Q ^ 100)) ≤ 4 * lv.Q ^ 114 := by
    have hmul : lv.T * (lv.Q ^ 2 * (4 * lv.Q ^ 100)) ≤ lv.Q ^ 12 * (lv.Q ^ 2 * (4 * lv.Q ^ 100)) :=
      mul_le_mul_of_nonneg_right hT_le (by positivity)
    have heq : lv.Q ^ 12 * (lv.Q ^ 2 * (4 * lv.Q ^ 100)) = 4 * lv.Q ^ 114 := by
      have h1' : lv.Q ^ 12 * (lv.Q ^ 2 * lv.Q ^ 100) = lv.Q ^ (12 + (2 + 100)) := by
        rw [pow_add, pow_add]
      linarith
    exact hmul.trans_eq heq
  have hQ114 : lv.Q ^ 2 ≤ lv.Q ^ 114 := pow_le_pow_right₀ hQ1 (by norm_num)
  have h5 : 5 * lv.Q ^ 114 ≤ lv.Q ^ 120 := by
    have hQ6 : (5 : ℝ) ≤ lv.Q ^ 6 := by
      have h26 : (2 : ℝ) ^ 6 ≤ lv.Q ^ 6 := pow_le_pow_left₀ (by norm_num) hQ2 6
      norm_num at h26; linarith
    have hsplit : lv.Q ^ 120 = lv.Q ^ 6 * lv.Q ^ 114 := by rw [← pow_add]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hQ6 (by positivity)
  unfold Level.Bstar
  linarith

/-! ### 2. Periodic kernel derivative bound and dyadic `elen y ^ (-(n+2))` integral -/

lemma cutoffAt_zero_on_ball_half (ϱ : GevreyBump) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {z : ℝ × ℝ} (hz : z ∈ ball (0 : ℝ × ℝ) (r / 2)) : cutoffAt ϱ r z = 0 := by
  rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hz
  have h1 : |z.1| < r / 2 := (le_max_left _ _).trans_lt hz
  have h2 : |z.2| < r / 2 := (le_max_right _ _).trans_lt hz
  have hz1 : |z.1| < π := by linarith [pi_gt_three]
  have hz2 : |z.2| < π := by linarith [pi_gt_three]
  have htd : tdist2 z = z.1 ^ 2 + z.2 ^ 2 := by
    simp [tdist2, SQG.wrap_eq_self hz1, SQG.wrap_eq_self hz2]
  have hle : |tdist2 z / r ^ 2| ≤ 1 / 2 := by
    rw [htd, abs_of_nonneg (by positivity), div_le_iff₀ (sq_pos_of_pos hr)]
    have s1 : z.1 ^ 2 ≤ (r / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1.le 2
    have s2 : z.2 ^ 2 ≤ (r / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2.le 2
    nlinarith
  simp [cutoffAt, ϱ.one _ hle]

lemma cutoffAt_eq_one_outside_disk (ϱ : GevreyBump) {r : ℝ} (hr : 0 < r)
    {y : ℝ × ℝ} (hy : y ∈ cell) (hge : r ≤ elen y) : cutoffAt ϱ r y = 1 := by
  have htd : tdist2 y = y.1 ^ 2 + y.2 ^ 2 := by
    unfold tdist2
    have h1 := PeriodizeAux.abs_wrap_eq_of_abs_le_pi (abs_le.2 hy.1)
    have h2 := PeriodizeAux.abs_wrap_eq_of_abs_le_pi (abs_le.2 hy.2)
    rw [← sq_abs (wrap y.1), h1, sq_abs, ← sq_abs (wrap y.2), h2, sq_abs]
  have hge1 : 1 ≤ |tdist2 y / r ^ 2| := by
    rw [htd, abs_of_nonneg (by positivity), one_le_div (sq_pos_of_pos hr)]
    have hesq : elen y ^ 2 = y.1 ^ 2 + y.2 ^ 2 := Real.sq_sqrt (by positivity)
    rw [← hesq]
    exact pow_le_pow_left₀ hr.le hge 2
  obtain ⟨r0, hr0lt, hr0⟩ := ϱ.support
  simp [cutoffAt, hr0 _ (le_trans hr0lt.le hge1)]

lemma iteratedFDeriv_velKernel_shift_int (n : ℕ) (m k : ℤ) (z : ℝ × ℝ) :
    iteratedFDeriv ℝ n velKernel (z.1 + m * (2 * π), z.2 + k * (2 * π)) =
      iteratedFDeriv ℝ n velKernel z := by
  have hfun : velKernel = fun p => velKernel (p + (m * (2 * π), k * (2 * π))) := by
    funext p
    have hx : Function.Periodic (fun s => velKernel (s, p.2 + k * (2 * π))) (2 * π) :=
      fun s => (velKernel_periodic s _).1
    have hy : Function.Periodic (fun s => velKernel (p.1, s)) (2 * π) :=
      fun s => (velKernel_periodic _ s).2
    exact ((hx.int_mul m p.1).trans (hy.int_mul k p.2)).symm
  have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := velKernel) (n := n)
    (a := (m * (2 * π), k * (2 * π))) (x := z)
  have h2 : (fun p => velKernel (p + (m * (2 * π), k * (2 * π)))) = velKernel := hfun.symm
  rw [h2] at h1
  exact h1.symm

lemma abs_wrap_of_sub_bound {a b : ℝ} (_ha : |a| ≤ 1 / 4) (_hb : |b| ≤ π) :
    |a - b| ≤ π → |wrap (a - b)| = |a - b| :=
  fun h => PeriodizeAux.abs_wrap_eq_of_abs_le_pi h

lemma abs_wrap_ge_two_of_gt_pi {a b : ℝ} (ha : |a| ≤ 1 / 4) (hb : |b| ≤ π) (hgt : π < |a - b|) :
    2 ≤ |wrap (a - b)| := by
  have hle : |a - b| ≤ π + 1 / 4 := by
    calc |a - b| ≤ |a| + |b| := abs_sub a b
      _ ≤ π + 1 / 4 := by linarith
  by_cases hpos : 0 ≤ a - b
  · have h1 : π < a - b := by rwa [abs_of_nonneg hpos] at hgt
    have h2 : a - b ≤ π + 1 / 4 := by rwa [abs_of_nonneg hpos] at hle
    have hnear : |(a - b) - 2 * π * (1 : ℤ)| < π := by
      push_cast; rw [abs_lt]; constructor <;> linarith [pi_gt_three]
    rw [SQG.wrap_eq_sub_of_abs_sub_lt_pi hnear]
    push_cast
    rw [abs_of_neg (by linarith [pi_gt_three])]
    linarith [pi_gt_three]
  · push Not at hpos
    have h1 : π < -(a - b) := by rwa [abs_of_neg hpos] at hgt
    have h2 : -(a - b) ≤ π + 1 / 4 := by rwa [abs_of_neg hpos] at hle
    have hnear : |(a - b) - 2 * π * (-1 : ℤ)| < π := by
      push_cast; rw [abs_lt]; constructor <;> linarith [pi_gt_three]
    rw [SQG.wrap_eq_sub_of_abs_sub_lt_pi hnear]
    push_cast
    rw [abs_of_pos (by linarith [pi_gt_three])]
    linarith [pi_gt_three]

/-- Uniform derivative bound for `velKernel (x - y)` on `x ∈ ball 0 (r / 4)`,
`y ∈ cell \ ball 0 r`, using periodicity to reduce `x - y` back into `cell`. -/
lemma iteratedFDeriv_velKernel_sub_bound :
    ∃ Ck : ℝ, 1 ≤ Ck ∧ ∀ (n : ℕ) {r : ℝ} {x y : ℝ × ℝ},
      0 < r → r ≤ 1 → x ∈ ball (0 : ℝ × ℝ) (r / 4) → y ∈ cell \ ball (0 : ℝ × ℝ) r →
      ‖iteratedFDeriv ℝ n velKernel (x - y)‖ ≤
        Ck ^ (n + 2) * (n.factorial : ℝ) / elen y ^ (n + 2) := by
  obtain ⟨C₀, hC₀⟩ := velKernel_bound
  set Ck : ℝ := max (4 * max C₀ 1) 1
  refine ⟨Ck, le_max_right _ _, fun n r x y hr hr1 hx hy => ?_⟩
  have hCk_ge : 4 * max C₀ 1 ≤ Ck := le_max_left _ _
  have hCk1 : 1 ≤ Ck := le_max_right _ _
  have hC0_le : C₀ ≤ max C₀ 1 := le_max_left _ _
  have hC01 : 1 ≤ max C₀ 1 := le_max_right _ _
  -- Wrap `x - y` into `cell`
  set d := x - y
  set w : ℝ × ℝ := (wrap d.1, wrap d.2)
  have hw_cell : w ∈ cell :=
    ⟨abs_le.1 (PeriodizeAux.abs_wrap_le_pi d.1), abs_le.1 (PeriodizeAux.abs_wrap_le_pi d.2)⟩
  have hder_eq : iteratedFDeriv ℝ n velKernel d = iteratedFDeriv ℝ n velKernel w := by
    have hshift := iteratedFDeriv_velKernel_shift_int n
      (-round (d.1 / (2 * π))) (-round (d.2 / (2 * π))) d
    have hdw : (d.1 + (-round (d.1 / (2 * π)) : ℤ) * (2 * π),
        d.2 + (-round (d.2 / (2 * π)) : ℤ) * (2 * π)) = w := by
      ext <;> simp [w, wrap] <;> ring
    rw [hdw] at hshift
    exact hshift.symm
  -- Show `elen y / 4 ≤ elen w`
  have hx1 : |x.1| < r / 4 := by
    rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hx
    exact (le_max_left _ _).trans_lt hx
  have hx2 : |x.2| < r / 4 := by
    rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hx
    exact (le_max_right _ _).trans_lt hx
  have hy1 : |y.1| ≤ π := abs_le.2 hy.1.1
  have hy2 : |y.2| ≤ π := abs_le.2 hy.1.2
  have hy_norm : r ≤ ‖y‖ := by simpa [mem_ball_zero_iff] using hy.2
  have hy_elen : r ≤ elen y := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hy_norm
    exact hy_norm.trans (max_le (Real.abs_le_sqrt (by nlinarith [sq_nonneg y.2]))
      (Real.abs_le_sqrt (by nlinarith [sq_nonneg y.1])))
  have hy_elen_pos : 0 < elen y := lt_of_lt_of_le hr hy_elen
  have hy_elen_ub : elen y ≤ 5 := by
    have hsq : y.1 ^ 2 + y.2 ^ 2 ≤ 25 := by
      have s1 : y.1 ^ 2 ≤ π ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy1 2
      have s2 : y.2 ^ 2 ≤ π ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy2 2
      have hpi : π < 3.15 := pi_lt_d2
      nlinarith [pi_pos]
    exact (Real.sqrt_le_sqrt hsq).trans (by norm_num)
  have helen_w_ge : elen y / 4 ≤ elen w := by
    by_cases h1 : |x.1 - y.1| ≤ π ∧ |x.2 - y.2| ≤ π
    · have hw1 : |w.1| = |x.1 - y.1| := PeriodizeAux.abs_wrap_eq_of_abs_le_pi h1.1
      have hw2 : |w.2| = |x.2 - y.2| := PeriodizeAux.abs_wrap_eq_of_abs_le_pi h1.2
      have helen_eq : elen w = elen (x - y) := by
        unfold elen
        rw [← sq_abs w.1, ← sq_abs w.2, hw1, hw2, sq_abs, sq_abs]; rfl
      rw [helen_eq]
      have hx_elen : elen x ≤ r / 2 := by
        have hsq : x.1 ^ 2 + x.2 ^ 2 ≤ (r / 2) ^ 2 := by
          have s1 : x.1 ^ 2 ≤ (r / 4) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx1.le 2
          have s2 : x.2 ^ 2 ≤ (r / 4) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx2.le 2
          nlinarith
        exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by positivity)])
      have htri : elen y ≤ elen (x - y) + elen x := by
        have hsq : y.1 ^ 2 + y.2 ^ 2 ≤ (elen (x - y) + elen x) ^ 2 := by
          have h1' : elen (x - y) ^ 2 = (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 :=
            Real.sq_sqrt (by positivity)
          have h2' : elen x ^ 2 = x.1 ^ 2 + x.2 ^ 2 := Real.sq_sqrt (by positivity)
          have hcs : (y.1 - x.1) * x.1 + (y.2 - x.2) * x.2 ≤ elen (x - y) * elen x := by
            have hsq_cs : ((y.1 - x.1) * x.1 + (y.2 - x.2) * x.2) ^ 2 ≤
                (elen (x - y) * elen x) ^ 2 := by
              rw [mul_pow, h1', h2']
              nlinarith [sq_nonneg ((y.1 - x.1) * x.2 - (y.2 - x.2) * x.1)]
            exact le_of_sq_le_sq hsq_cs (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          nlinarith [h1', h2', hcs]
        exact (Real.sqrt_le_sqrt hsq).trans (by
          rw [Real.sqrt_sq (show 0 ≤ elen (x - y) + elen x from
            add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))])
      linarith
    · push Not at h1
      by_cases h1a : π < |x.1 - y.1|
      · have h2 : 2 ≤ |w.1| := abs_wrap_ge_two_of_gt_pi (by linarith) hy1 h1a
        have hw_ge : 2 ≤ elen w := h2.trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg w.2]))
        linarith
      · push Not at h1a
        have h1b : π < |x.2 - y.2| := h1 h1a
        have h2 : 2 ≤ |w.2| := abs_wrap_ge_two_of_gt_pi (by linarith) hy2 h1b
        have hw_ge : 2 ≤ elen w := h2.trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg w.1]))
        linarith
  have hw_pos : 0 < elen w := lt_of_lt_of_le (by positivity) helen_w_ge
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0] at hw_pos; simp [elen] at hw_pos
  rw [hder_eq]
  have hb := hC₀ n w hw_cell hw_ne
  refine hb.trans ?_
  have hpow_w : (elen y / 4) ^ (n + 2) ≤ elen w ^ (n + 2) :=
    pow_le_pow_left₀ (by positivity) helen_w_ge (n + 2)
  have hdiv : C₀ ^ (n + 1) * (n.factorial : ℝ) / elen w ^ (n + 2) ≤
      (max C₀ 1) ^ (n + 2) * (n.factorial : ℝ) / (elen y / 4) ^ (n + 2) := by
    have hCpow : C₀ ^ (n + 1) ≤ (max C₀ 1) ^ (n + 2) := by
      have h1' : C₀ ^ (n + 1) ≤ (max C₀ 1) ^ (n + 1) := by
        by_cases hC0nn : 0 ≤ C₀
        · exact pow_le_pow_left₀ hC0nn hC0_le (n + 1)
        · push Not at hC0nn
          have : False := by
            have := hC₀ 0 (1, 0) ⟨⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩,
              ⟨by linarith [pi_pos], by linarith [pi_pos]⟩⟩ (by simp)
            have hnn : 0 ≤ ‖iteratedFDeriv ℝ 0 velKernel (1, 0)‖ := norm_nonneg _
            have h1e : elen (1, 0) = 1 := by simp [elen]
            rw [pow_one, Nat.factorial_zero, Nat.cast_one, mul_one, h1e, one_pow, div_one] at this
            linarith
          exact False.elim this
      exact h1'.trans (pow_le_pow_right₀ hC01 (Nat.le_succ _))
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hCpow (by positivity))
      (by positivity) hpow_w
  refine hdiv.trans ?_
  rw [div_pow, div_div_eq_mul_div, mul_comm ((max C₀ 1) ^ (n + 2) * (n.factorial : ℝ)) (4 ^ (n + 2)),
    ← mul_assoc, ← mul_pow]
  gcongr

/-- Elementary dyadic square bound: for `n ≥ 1` and `0 < r ≤ 1`,
`∫_{y ∈ cell \ ball 0 r} (elen y ^ (n + 2))⁻¹ ≤ 32 / r ^ n`. -/
lemma integral_inv_elen_pow_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    ∫ y in cell \ ball (0 : ℝ × ℝ) r, (elen y ^ (n + 2))⁻¹ ≤ 32 / r ^ n := by
  -- Choose `M` with `π < 2 ^ M * r`
  obtain ⟨M, hM⟩ := exists_nat_gt (π / r)
  have h2M : π < (2 : ℝ) ^ M * r := by
    have h1 : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self (n := M)
    have h2 : π / r < (2 : ℝ) ^ M := hM.trans h1
    exact (div_lt_iff₀ hr).1 h2
  set K := cell \ ball (0 : ℝ × ℝ) r
  have hK_comp : IsCompact K := isCompact_cell.diff isOpen_ball
  have hK_meas : MeasurableSet K := measurableSet_cell.diff isOpen_ball.measurableSet
  -- Continuous integrand on `K`
  have hf_cont : ContinuousOn (fun y : ℝ × ℝ => (elen y ^ (n + 2))⁻¹) K := by
    have hel : Continuous elen := Real.continuous_sqrt.comp
      ((continuous_fst.pow 2).add (continuous_snd.pow 2))
    refine (hel.pow (n + 2)).continuousOn.inv₀ fun y hy => pow_ne_zero (n + 2) ?_
    have hy_norm : r ≤ ‖y‖ := by simpa [K, mem_ball_zero_iff] using hy.2
    have hy_el : r ≤ elen y := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hy_norm
      exact hy_norm.trans (max_le (Real.abs_le_sqrt (by nlinarith [sq_nonneg y.2]))
        (Real.abs_le_sqrt (by nlinarith [sq_nonneg y.1])))
    linarith
  have hf_int : IntegrableOn (fun y : ℝ × ℝ => (elen y ^ (n + 2))⁻¹) K :=
    hf_cont.integrableOn_compact hK_comp
  -- Dyadic shells `S m = K ∩ (ball 0 (2^(m+1)*r) \ ball 0 (2^m*r))`
  let S : ℕ → Set (ℝ × ℝ) := fun m =>
    K ∩ (ball (0 : ℝ × ℝ) ((2 : ℝ) ^ (m + 1) * r) \ ball (0 : ℝ × ℝ) ((2 : ℝ) ^ m * r))
  have hS_meas : ∀ m, MeasurableSet (S m) := fun m =>
    hK_meas.inter (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)
  have hS_sub : ∀ m, S m ⊆ K := fun _ => inter_subset_left
  have hS_disj : PairwiseDisjoint (↑(Finset.range M) : Set ℕ) S := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro y hya hyb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have ha1 : ‖y‖ < (2 : ℝ) ^ (a + 1) * r := by simpa [mem_ball_zero_iff] using hya.2.1
      have hb1 : (2 : ℝ) ^ b * r ≤ ‖y‖ := by simpa [mem_ball_zero_iff] using hyb.2.2
      have hpow : (2 : ℝ) ^ (a + 1) ≤ (2 : ℝ) ^ b := pow_le_pow_right₀ (by norm_num) hlt
      nlinarith
    · have hb1 : ‖y‖ < (2 : ℝ) ^ (b + 1) * r := by simpa [mem_ball_zero_iff] using hyb.2.1
      have ha1 : (2 : ℝ) ^ a * r ≤ ‖y‖ := by simpa [mem_ball_zero_iff] using hya.2.2
      have hpow : (2 : ℝ) ^ (b + 1) ≤ (2 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) hgt
      nlinarith
  have hK_eq : K = ⋃ m ∈ Finset.range M, S m := by
    ext y
    simp only [mem_iUnion, Finset.mem_range]
    constructor
    · intro hy
      have hy_lo : r ≤ ‖y‖ := by simpa [K, mem_ball_zero_iff] using hy.2
      have hy_hi : ‖y‖ < (2 : ℝ) ^ M * r := (norm_le_pi_of_mem_cell hy.1).trans_lt h2M
      have hex : ∃ m : ℕ, ‖y‖ < (2 : ℝ) ^ (m + 1) * r := ⟨M, by
        have : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (M + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ M)
        nlinarith⟩
      classical
      set m0 := Nat.find hex
      have hm0_lt : ‖y‖ < (2 : ℝ) ^ (m0 + 1) * r := Nat.find_spec hex
      have hm0_M : m0 < M := by
        by_contra hge
        push Not at hge
        rcases Nat.eq_zero_or_pos M with hM0 | hMpos
        · rw [hM0] at hy_hi; simp at hy_hi; linarith
        · have hmin := Nat.find_min hex (show M - 1 < m0 by omega)
          push Not at hmin
          have hM1 : M - 1 + 1 = M := by omega
          rw [hM1] at hmin; linarith
      have hm0_ge : (2 : ℝ) ^ m0 * r ≤ ‖y‖ := by
        cases h : m0 with
        | zero => simpa using hy_lo
        | succ k =>
          have hmin := Nat.find_min hex (show k < m0 by omega)
          push Not at hmin; exact hmin
      exact ⟨m0, hm0_M, hy, by simpa [mem_ball_zero_iff] using hm0_lt,
        by simpa [mem_ball_zero_iff] using hm0_ge⟩
    · rintro ⟨m, _, hm⟩; exact hm.1
  -- Bound integral on each shell `S m`
  have hshell : ∀ m : ℕ, ∫ y in S m, (elen y ^ (n + 2))⁻¹ ≤ 16 / r ^ n * (1 / 2 : ℝ) ^ m := by
    intro m
    set R := (2 : ℝ) ^ m * r
    have hRpos : 0 < R := by positivity
    have hsub_sq : S m ⊆ Icc (-(2 * R)) (2 * R) ×ˢ Icc (-(2 * R)) (2 * R) := by
      intro y hy
      have h1 : ‖y‖ < 2 * R := by
        have := hy.2.1
        rw [mem_ball_zero_iff] at this
        simpa [R, pow_succ, mul_assoc, mul_comm, mul_left_comm] using this
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h1
      exact ⟨abs_le.1 ((le_max_left _ _).trans h1.le),
        abs_le.1 ((le_max_right _ _).trans h1.le)⟩
    have hvol_sq : volume.real (Icc (-(2 * R)) (2 * R) ×ˢ Icc (-(2 * R)) (2 * R)) = 16 * R ^ 2 := by
      rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
        Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring
    have hfin_sq : volume (Icc (-(2 * R)) (2 * R) ×ˢ Icc (-(2 * R)) (2 * R)) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hvol_S : volume.real (S m) ≤ 16 * R ^ 2 := by
      rw [← hvol_sq]; exact measureReal_mono hsub_sq hfin_sq
    have hpt : ∀ y ∈ S m, (elen y ^ (n + 2))⁻¹ ≤ (R ^ (n + 2))⁻¹ := by
      intro y hy
      have hy_ge : R ≤ ‖y‖ := by simpa [R, mem_ball_zero_iff] using hy.2.2
      have hy_el : R ≤ elen y := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hy_ge
        exact hy_ge.trans (max_le (Real.abs_le_sqrt (by nlinarith [sq_nonneg y.2]))
          (Real.abs_le_sqrt (by nlinarith [sq_nonneg y.1])))
      exact inv_anti₀ (pow_pos hRpos _) (pow_le_pow_left₀ hRpos.le hy_el _)
    have hfin_S : volume (S m) < ⊤ := (measure_mono hsub_sq).trans_lt hfin_sq.lt_top
    have hle2 : ∫ y in S m, (elen y ^ (n + 2))⁻¹ ≤ (R ^ (n + 2))⁻¹ * volume.real (S m) := by
      have hint_c : IntegrableOn (fun _ : ℝ × ℝ => (R ^ (n + 2))⁻¹) (S m) :=
        integrableOn_const hfin_S.ne
      have hmono := setIntegral_mono_on (hf_int.mono_set (hS_sub m)) hint_c (hS_meas m) hpt
      simpa [setIntegral_const, smul_eq_mul, mul_comm] using hmono
    refine hle2.trans ?_
    calc (R ^ (n + 2))⁻¹ * volume.real (S m)
        ≤ (R ^ (n + 2))⁻¹ * (16 * R ^ 2) := mul_le_mul_of_nonneg_left hvol_S (by positivity)
      _ = 16 / R ^ n := by
          rw [pow_add]; field_simp
      _ = 16 / r ^ n * ((1 / 2 : ℝ) ^ n) ^ m := by
          simp only [R, mul_pow, one_div, inv_pow, ← pow_mul]
          rw [mul_comm m n]; field_simp
      _ ≤ 16 / r ^ n * (1 / 2 : ℝ) ^ m := by
          gcongr
          calc (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
            _ = 1 / 2 := pow_one _
  rw [hK_eq, integral_biUnion_finset (Finset.range M) (fun m _ => hS_meas m) hS_disj
    (fun m _ => hf_int.mono_set (hS_sub m))]
  have hsum : ∑ m ∈ Finset.range M, ∫ y in S m, (elen y ^ (n + 2))⁻¹ ≤
      ∑ m ∈ Finset.range M, (16 / r ^ n * (1 / 2 : ℝ) ^ m) :=
    Finset.sum_le_sum fun m _ => hshell m
  refine hsum.trans ?_
  rw [← Finset.mul_sum]
  have hgeom : ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M := by positivity
    have heq : ((1 / 2 : ℝ) ^ M - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ M) := by ring
    rw [heq]; linarith
  calc 16 / r ^ n * ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m
      ≤ 16 / r ^ n * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 32 / r ^ n := by ring

/-- Derivative bound for `velOf f` from an `L^∞` bound on `f` (vanishing on `ball 0 r`). -/
lemma iteratedFDeriv_vel_bound_Linf :
    ∃ Ck : ℝ, 1 ≤ Ck ∧ ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → Periodic2 f →
      ∀ {r B : ℝ}, 0 < r → r ≤ 1 → 0 ≤ B →
      (∀ z ∈ cell, z ∈ ball (0 : ℝ × ℝ) r → f z = 0) →
      (∀ y ∈ cell, |f y| ≤ B) →
      ∀ (n : ℕ), 1 ≤ n → ∀ x ∈ ball (0 : ℝ × ℝ) (r / 4),
        ‖iteratedFDeriv ℝ n (velOf f) x‖ ≤ Ck ^ (n + 2) * (n.factorial : ℝ) * B / r ^ n := by
  obtain ⟨Ck0, hCk0, hkb⟩ := iteratedFDeriv_velKernel_sub_bound
  refine ⟨32 * Ck0, by linarith, fun {f} hf hfp {r B} hr hr1 hB hvan hbd n hn x hx => ?_⟩
  have hv := velOf_spec hf hfp
  have hball_sub : x ∈ ball (0 : ℝ × ℝ) (r / 2) := by
    rw [mem_ball_zero_iff] at hx ⊢; linarith
  have hder := (iteratedFDeriv_vel_of_zero_near hf.continuous hfp hv hr hr1 hvan).2 n x hball_sub
  rw [hder]
  set K := cell \ ball (0 : ℝ × ℝ) r
  have hK_comp : IsCompact K := isCompact_cell.diff isOpen_ball
  have hK_meas : MeasurableSet K := measurableSet_cell.diff isOpen_ball.measurableSet
  have h1 := norm_integral_le_integral_norm
    (f := fun y => f y • iteratedFDeriv ℝ n velKernel (x - y)) (μ := volume.restrict K)
  have hpt : ∀ y ∈ K, ‖f y • iteratedFDeriv ℝ n velKernel (x - y)‖ ≤
      (Ck0 ^ (n + 2) * (n.factorial : ℝ) * B) * (elen y ^ (n + 2))⁻¹ := by
    intro y hy
    rw [norm_smul, Real.norm_eq_abs]
    have hkb' := hkb n hr hr1 hx hy
    calc |f y| * ‖iteratedFDeriv ℝ n velKernel (x - y)‖
        ≤ B * (Ck0 ^ (n + 2) * (n.factorial : ℝ) / elen y ^ (n + 2)) :=
          mul_le_mul (hbd y hy.1) hkb' (norm_nonneg _) hB
      _ = (Ck0 ^ (n + 2) * (n.factorial : ℝ) * B) * (elen y ^ (n + 2))⁻¹ := by ring
  have hopen := isOpen_annulus (r / 4)
  have hk_sm : ContDiffOn ℝ ∞ velKernel (annulus (r / 4)) :=
    velKernel_contDiffOn.mono (annulus_subset_offLattice (r := r / 4) (by positivity))
  have hkm : ContinuousOn (iteratedFDeriv ℝ n velKernel) (annulus (r / 4)) :=
    (hk_sm.continuousOn_iteratedFDerivWithin (mod_cast le_top) hopen.uniqueDiffOn).congr fun z hz =>
      (iteratedFDerivWithin_of_isOpen n hopen hz).symm
  have hmaps : MapsTo (fun y => x - y) K (annulus (r / 4)) := by
    intro y hy
    have hx' : ‖x‖ < r / 4 := by simpa [mem_ball_zero_iff] using hx
    have hy1 : ‖y‖ ≤ π := norm_le_pi_of_mem_cell hy.1
    have hy2 : r ≤ ‖y‖ := by simpa [K, mem_ball_zero_iff] using hy.2
    rw [annulus, mem_ofPred_eq]
    have hlo : r / 4 < ‖x - y‖ := by
      have htri := norm_sub_norm_le y x
      rw [norm_sub_rev] at htri; linarith
    have hhi : ‖x - y‖ < 2 * π := (norm_sub_le x y).trans_lt (by linarith [pi_gt_three])
    exact ⟨hlo, hhi⟩
  have hint_lhs : IntegrableOn (fun y => ‖f y • iteratedFDeriv ℝ n velKernel (x - y)‖) K :=
    ((hf.continuous.continuousOn.smul (hkm.comp (continuous_const.sub continuous_id).continuousOn
      hmaps)).norm).integrableOn_compact hK_comp
  have hel_cont : ContinuousOn (fun y : ℝ × ℝ => (elen y ^ (n + 2))⁻¹) K := by
    have hel : Continuous elen := Real.continuous_sqrt.comp
      ((continuous_fst.pow 2).add (continuous_snd.pow 2))
    refine (hel.pow (n + 2)).continuousOn.inv₀ fun y hy => pow_ne_zero (n + 2) ?_
    have hy_norm : r ≤ ‖y‖ := by simpa [K, mem_ball_zero_iff] using hy.2
    have hy_el : r ≤ elen y := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hy_norm
      exact hy_norm.trans (max_le (Real.abs_le_sqrt (by nlinarith [sq_nonneg y.2]))
        (Real.abs_le_sqrt (by nlinarith [sq_nonneg y.1])))
    linarith
  have hint_rhs : IntegrableOn
      (fun y => (Ck0 ^ (n + 2) * (n.factorial : ℝ) * B) * (elen y ^ (n + 2))⁻¹) K :=
    (continuousOn_const.mul hel_cont).integrableOn_compact hK_comp
  refine h1.trans ?_
  have hmono := setIntegral_mono_on hint_lhs hint_rhs hK_meas hpt
  rw [integral_const_mul] at hmono
  refine hmono.trans ?_
  have hint_dyad := integral_inv_elen_pow_le hn hr
  calc (Ck0 ^ (n + 2) * (n.factorial : ℝ) * B) * ∫ y in K, (elen y ^ (n + 2))⁻¹
      ≤ (Ck0 ^ (n + 2) * (n.factorial : ℝ) * B) * (32 / r ^ n) :=
        mul_le_mul_of_nonneg_left hint_dyad (by positivity)
    _ = 32 * Ck0 ^ (n + 2) * (n.factorial : ℝ) * B / r ^ n := by ring
    _ ≤ (32 * Ck0) ^ (n + 2) * (n.factorial : ℝ) * B / r ^ n := by
        rw [mul_pow]
        have h32 : (32 : ℝ) ≤ 32 ^ (n + 2) := by
          calc (32 : ℝ) = 32 ^ 1 := (pow_one 32).symm
            _ ≤ 32 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        gcongr

/-- Derivative bound for `velOf f` from an `L¹` bound on `f` (vanishing on `ball 0 r`). -/
lemma iteratedFDeriv_vel_bound_L1 :
    ∃ Ck : ℝ, 1 ≤ Ck ∧ ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → Periodic2 f →
      ∀ {r : ℝ}, 0 < r → r ≤ 1 →
      (∀ z ∈ cell, z ∈ ball (0 : ℝ × ℝ) r → f z = 0) →
      ∀ (n : ℕ), ∀ x ∈ ball (0 : ℝ × ℝ) (r / 4),
        ‖iteratedFDeriv ℝ n (velOf f) x‖ ≤
          Ck ^ (n + 2) * (n.factorial : ℝ) / r ^ (n + 2) * ∫ y in cell \ ball (0 : ℝ × ℝ) r, |f y| := by
  obtain ⟨Ck, hCk, hkb⟩ := iteratedFDeriv_velKernel_sub_bound
  refine ⟨Ck, hCk, fun {f} hf hfp {r} hr hr1 hvan n x hx => ?_⟩
  have hv := velOf_spec hf hfp
  have hball_sub : x ∈ ball (0 : ℝ × ℝ) (r / 2) := by
    rw [mem_ball_zero_iff] at hx ⊢; linarith
  have hder := (iteratedFDeriv_vel_of_zero_near hf.continuous hfp hv hr hr1 hvan).2 n x hball_sub
  rw [hder]
  set K := cell \ ball (0 : ℝ × ℝ) r
  have hK_comp : IsCompact K := isCompact_cell.diff isOpen_ball
  have hK_meas : MeasurableSet K := measurableSet_cell.diff isOpen_ball.measurableSet
  have h1 := norm_integral_le_integral_norm
    (f := fun y => f y • iteratedFDeriv ℝ n velKernel (x - y)) (μ := volume.restrict K)
  have hpt : ∀ y ∈ K, ‖f y • iteratedFDeriv ℝ n velKernel (x - y)‖ ≤
      (Ck ^ (n + 2) * (n.factorial : ℝ) / r ^ (n + 2)) * |f y| := by
    intro y hy
    rw [norm_smul, Real.norm_eq_abs]
    have hkb' := hkb n hr hr1 hx hy
    have hy_norm : r ≤ ‖y‖ := by simpa [K, mem_ball_zero_iff] using hy.2
    have hy_el : r ≤ elen y := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hy_norm
      exact hy_norm.trans (max_le (Real.abs_le_sqrt (by nlinarith [sq_nonneg y.2]))
        (Real.abs_le_sqrt (by nlinarith [sq_nonneg y.1])))
    have hdiv : Ck ^ (n + 2) * (n.factorial : ℝ) / elen y ^ (n + 2) ≤
        Ck ^ (n + 2) * (n.factorial : ℝ) / r ^ (n + 2) :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hr _) (pow_le_pow_left₀ hr.le hy_el _)
    calc |f y| * ‖iteratedFDeriv ℝ n velKernel (x - y)‖
        ≤ |f y| * (Ck ^ (n + 2) * (n.factorial : ℝ) / r ^ (n + 2)) :=
          mul_le_mul_of_nonneg_left (hkb'.trans hdiv) (abs_nonneg _)
      _ = (Ck ^ (n + 2) * (n.factorial : ℝ) / r ^ (n + 2)) * |f y| := mul_comm _ _
  have hopen := isOpen_annulus (r / 4)
  have hk_sm : ContDiffOn ℝ ∞ velKernel (annulus (r / 4)) :=
    velKernel_contDiffOn.mono (annulus_subset_offLattice (r := r / 4) (by positivity))
  have hkm : ContinuousOn (iteratedFDeriv ℝ n velKernel) (annulus (r / 4)) :=
    (hk_sm.continuousOn_iteratedFDerivWithin (mod_cast le_top) hopen.uniqueDiffOn).congr fun z hz =>
      (iteratedFDerivWithin_of_isOpen n hopen hz).symm
  have hmaps : MapsTo (fun y => x - y) K (annulus (r / 4)) := by
    intro y hy
    have hx' : ‖x‖ < r / 4 := by simpa [mem_ball_zero_iff] using hx
    have hy1 : ‖y‖ ≤ π := norm_le_pi_of_mem_cell hy.1
    have hy2 : r ≤ ‖y‖ := by simpa [K, mem_ball_zero_iff] using hy.2
    rw [annulus, mem_ofPred_eq]
    have hlo : r / 4 < ‖x - y‖ := by
      have htri := norm_sub_norm_le y x
      rw [norm_sub_rev] at htri; linarith
    have hhi : ‖x - y‖ < 2 * π := (norm_sub_le x y).trans_lt (by linarith [pi_gt_three])
    exact ⟨hlo, hhi⟩
  have hint_lhs : IntegrableOn (fun y => ‖f y • iteratedFDeriv ℝ n velKernel (x - y)‖) K :=
    ((hf.continuous.continuousOn.smul (hkm.comp (continuous_const.sub continuous_id).continuousOn
      hmaps)).norm).integrableOn_compact hK_comp
  have hint_rhs : IntegrableOn
      (fun y => (Ck ^ (n + 2) * (n.factorial : ℝ) / r ^ (n + 2)) * |f y|) K :=
    (continuousOn_const.mul hf.continuous.abs.continuousOn).integrableOn_compact hK_comp
  refine h1.trans ?_
  have hmono := setIntegral_mono_on hint_lhs hint_rhs hK_meas hpt
  rwa [integral_const_mul] at hmono

/-! ### 3. Telescoping identity and `(e:telescope)` -/

lemma partialSum_cutoff_telescope (ϱ : GevreyBump) (a : ℕ → ℝ) (q : ℕ → ℝ × ℝ → ℝ)
    (r : ℕ → ℝ) (i : ℕ) (z : ℝ × ℝ) :
    cutoffAt ϱ (r i) z * (∑ k ∈ Finset.range (i + 1), a k * (q k z - 1)) =
      ∑ k ∈ Finset.range (i + 1), a k * (cutoffAt ϱ (r k) z * (q k z - 1)) +
      ∑ k ∈ Finset.range i,
        (cutoffAt ϱ (r (k + 1)) z - cutoffAt ϱ (r k) z) *
          (∑ m ∈ Finset.range (k + 1), a m * (q m z - 1)) := by
  induction i with
  | zero => simp; ring
  | succ i ih =>
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs =>
      arg 1
      rw [Finset.sum_range_succ]
    conv_rhs =>
      arg 2
      rw [Finset.sum_range_succ]
    have hmul : cutoffAt ϱ (r (i + 1)) z *
        ((∑ k ∈ Finset.range (i + 1), a k * (q k z - 1)) + a (i + 1) * (q (i + 1) z - 1)) =
        cutoffAt ϱ (r i) z * (∑ k ∈ Finset.range (i + 1), a k * (q k z - 1)) +
        a (i + 1) * (cutoffAt ϱ (r (i + 1)) z * (q (i + 1) z - 1)) +
        (cutoffAt ϱ (r (i + 1)) z - cutoffAt ϱ (r i) z) *
          (∑ k ∈ Finset.range (i + 1), a k * (q k z - 1)) := by ring
    rw [hmul, ih]; ring

lemma isSQGVelocity_add {f g : ℝ × ℝ → ℝ} {u v : ℝ × ℝ → ℝ × ℝ}
    (hf : Continuous f) (hg : Continuous g) (hu : IsSQGVelocity f u) (hv : IsSQGVelocity g v) :
    IsSQGVelocity (fun z => f z + g z) (fun z => u z + v z) := by
  have hneg : IsSQGVelocity (fun z => (-1 : ℝ) * g z) (fun z => (-1 : ℝ) • v z) :=
    isSQGVelocity_smul (-1) hv
  have hsub := isSQGVelocity_sub hf (continuous_const.mul hg) hu hneg
  have heq1 : (fun z => f z - (-1 : ℝ) * g z) = fun z => f z + g z := by funext z; ring
  have heq2 : (fun z => u z - (-1 : ℝ) • v z) = fun z => u z + v z := by
    funext z; simp only [neg_one_smul, sub_neg_eq_add]
  exact heq1 ▸ heq2 ▸ hsub

lemma isSQGVelocity_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ → ℝ)
    (u : ι → ℝ × ℝ → ℝ × ℝ) (hf : ∀ k ∈ s, Continuous (f k))
    (hu : ∀ k ∈ s, IsSQGVelocity (f k) (u k)) :
    IsSQGVelocity (fun z => ∑ k ∈ s, f k z) (fun z => ∑ k ∈ s, u k z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change IsSQGVelocity (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ × ℝ))
    exact isSQGVelocity_const 0
  | @insert a s ha ih =>
    have hf_s : Continuous (fun z => ∑ k ∈ s, f k z) := by
      have hfin : ∀ t : Finset ι, (∀ k ∈ t, Continuous (f k)) → Continuous (fun z => ∑ k ∈ t, f k z) := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; simpa using continuous_const
        | @insert b t hb iht =>
          intro hft
          have e : (fun z => ∑ k ∈ insert b t, f k z) = fun z => f b z + ∑ k ∈ t, f k z := by
            funext z; rw [Finset.sum_insert hb]
          rw [e]
          exact (hft b (Finset.mem_insert_self b t)).add
            (iht fun k hk => hft k (Finset.mem_insert_of_mem hk))
      exact hfin s fun k hk => hf k (Finset.mem_insert_of_mem hk)
    have hu_s := ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
      (fun k hk => hu k (Finset.mem_insert_of_mem hk))
    have hadd := isSQGVelocity_add (hf a (Finset.mem_insert_self a s)) hf_s
      (hu a (Finset.mem_insert_self a s)) hu_s
    have e1 : (fun z => f a z + ∑ k ∈ s, f k z) = fun z => ∑ k ∈ insert a s, f k z := by
      funext z; rw [Finset.sum_insert ha]
    have e2 : (fun z => u a z + ∑ k ∈ s, u k z) = fun z => ∑ k ∈ insert a s, u k z := by
      funext z; rw [Finset.sum_insert ha]
    rwa [e1, e2] at hadd

lemma velOf_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ → ℝ)
    (hf : ∀ k ∈ s, ContDiff ℝ ∞ (f k)) (hfp : ∀ k ∈ s, Periodic2 (f k)) :
    velOf (fun z => ∑ k ∈ s, f k z) = fun z => ∑ k ∈ s, velOf (f k) z :=
  velOf_eq (isSQGVelocity_sum s f (fun k => velOf (f k))
    (fun k hk => (hf k hk).continuous) (fun k hk => velOf_spec (hf k hk) (hfp k hk)))

lemma velOf_add {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfp : Periodic2 f)
    (hg : ContDiff ℝ ∞ g) (hgp : Periodic2 g) :
    velOf (fun z => f z + g z) = fun z => velOf f z + velOf g z :=
  velOf_eq (isSQGVelocity_add hf.continuous hg.continuous (velOf_spec hf hfp) (velOf_spec hg hgp))

lemma velOf_smul {f : ℝ × ℝ → ℝ} (c : ℝ) (hf : ContDiff ℝ ∞ f) (hfp : Periodic2 f) :
    velOf (fun z => c * f z) = fun z => c • velOf f z :=
  velOf_eq (isSQGVelocity_smul c (velOf_spec hf hfp))

lemma iteratedFDeriv_sum_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (s : Finset ι)
    (f : ι → E → F) (n : ℕ) (x : E) (hf : ∀ k ∈ s, ContDiffAt ℝ n (f k) x) :
    iteratedFDeriv ℝ n (fun z => ∑ k ∈ s, f k z) x = ∑ k ∈ s, iteratedFDeriv ℝ n (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    cases n with
    | zero => ext; simp
    | succ m =>
      exact congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := E) (Nat.succ_ne_zero m) (0 : F)) x
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiffAt ℝ n (fun z => ∑ k ∈ s, f k z) x :=
      ContDiffAt.sum fun k hk => hf k (Finset.mem_insert_of_mem hk)
    have e : (fun z => ∑ k ∈ insert a s, f k z) = (f a) + (fun z => ∑ k ∈ s, f k z) := by
      funext z; simp [Finset.sum_insert ha]
    rw [e, iteratedFDeriv_add_apply hfa hfs, Finset.sum_insert ha,
      ih fun k hk => hf k (Finset.mem_insert_of_mem hk)]

/-- Telescoping derivative bound `(e:telescope)` (`sqg.tex` lines 944–958):
for `i : ℕ`, `P_i = ∑_{k ≤ i} a_k (q_k - 1)`, and `V = 𝒰(P_i ψ_{r_i})`,
on `x ∈ ball 0 (r_i / 8)` and for all `n ≥ 2`:
`‖D^n V(x)‖ ≤ C_tel ^ (n + 1) * n! * (Amax + 1) / r_i ^ (n - 1)`. -/
lemma telescope_deriv_bound :
    ∃ C_tel : ℝ, 1 ≤ C_tel ∧ ∀ (ϱ : GevreyBump) (a : ℕ → ℝ) (q : ℕ → ℝ × ℝ → ℝ)
      (r : ℕ → ℝ) (i : ℕ) (Amax : ℝ),
      0 ≤ Amax →
      (∀ k ≤ i, 0 ≤ a k) →
      (∀ k ≤ i, ContDiff ℝ ∞ (q k) ∧ Periodic2 (q k) ∧ ∀ z, 0 ≤ q k z ∧ q k z ≤ 1) →
      (∀ k ≤ i, 0 < r k ∧ r k ≤ 1) →
      (∀ k < i, r (k + 1) ≤ r k / 2) →
      (∀ k ≤ i, a k / r k ≤ Amax) →
      (∀ k < i, (∫ y in disk (r k), |∑ m ∈ Finset.range (k + 1), a m * (q m y - 1)|) /
        r (k + 1) ^ 3 ≤ 1) →
      ∀ (n : ℕ), 2 ≤ n → ∀ x ∈ ball (0 : ℝ × ℝ) (r i / 8),
        ‖iteratedFDeriv ℝ n
          (velOf (fun y => cutoffAt ϱ (r i) y *
            (∑ k ∈ Finset.range (i + 1), a k * (q k y - 1)))) x‖ ≤
          C_tel ^ (n + 1) * (n.factorial : ℝ) * (Amax + 1) / r i ^ (n - 1) := by
  obtain ⟨C1, hC1, hLinf⟩ := iteratedFDeriv_vel_bound_Linf
  obtain ⟨C2, hC2, hL1⟩ := iteratedFDeriv_vel_bound_L1
  set Cbase : ℝ := max C1 C2
  have hCb1 : 1 ≤ Cbase := le_trans hC1 (le_max_left _ _)
  -- Each term gets `(2 * Cbase)^(n+2)`, plus factor `2` from geometric sum:
  -- `2 * (2 * Cbase)^(n+2) ≤ (8 * Cbase^2)^(n+1)` for all `n ≥ 2`.
  set C_tel : ℝ := 16 * Cbase ^ 2
  refine ⟨C_tel, by nlinarith, fun ϱ a q r i Amax hAmax ha hq hr hsep ha_r hmass n hn x hx => ?_⟩
  -- Monotonicity: `r i ≤ r k / 2 ^ (i - k)` for all `k ≤ i`
  have hdec : ∀ d k, k + d ≤ i → r (k + d) ≤ r k / 2 ^ d := by
    intro d
    induction d with
    | zero => intro k _; simp
    | succ d ih =>
      intro k hk
      have h1 := ih k (by omega)
      have h2 := hsep (k + d) (by omega)
      have hpow : (2 : ℝ) ^ (d + 1) = 2 ^ d * 2 := pow_succ 2 d
      rw [show k + (d + 1) = (k + d) + 1 by omega, hpow, ← div_div]
      exact h2.trans (div_le_div_of_nonneg_right h1 (by norm_num))
  have hr_le : ∀ k ≤ i, r i ≤ r k / 2 ^ (i - k) := fun k hk => by
    have := hdec (i - k) k (by omega)
    rwa [show k + (i - k) = i by omega] at this
  -- Rewrite using `partialSum_cutoff_telescope`
  let fA : ℕ → ℝ × ℝ → ℝ := fun k y => a k * (cutoffAt ϱ (r k) y * (q k y - 1))
  let fB : ℕ → ℝ × ℝ → ℝ := fun k y =>
    (cutoffAt ϱ (r (k + 1)) y - cutoffAt ϱ (r k) y) *
      (∑ m ∈ Finset.range (k + 1), a m * (q m y - 1))
  have htele : (fun y => cutoffAt ϱ (r i) y * (∑ k ∈ Finset.range (i + 1), a k * (q k y - 1))) =
      fun y => (∑ k ∈ Finset.range (i + 1), fA k y) + (∑ k ∈ Finset.range i, fB k y) := by
    funext y; exact partialSum_cutoff_telescope ϱ a q r i y
  have hfA_sm : ∀ k ∈ Finset.range (i + 1), ContDiff ℝ ∞ (fA k) := fun k hk => by
    have hk' : k ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    exact contDiff_const.mul ((cutoffAt_isCutoff ϱ (hr k hk').1 (hr k hk').2).smooth.mul
      ((hq k hk').1.sub contDiff_const))
  have hfA_per : ∀ k ∈ Finset.range (i + 1), Periodic2 (fA k) := fun k hk a0 b0 => by
    have hk' : k ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have h1 := (cutoffAt_isCutoff ϱ (hr k hk').1 (hr k hk').2).periodic a0 b0
    have h2 := (hq k hk').2.1 a0 b0
    exact ⟨by simp only [fA, h1.1, h2.1], by simp only [fA, h1.2, h2.2]⟩
  have hfB_sm : ∀ k ∈ Finset.range i, ContDiff ℝ ∞ (fB k) := fun k hk => by
    have hk' : k < i := Finset.mem_range.1 hk
    have hψ1 := (cutoffAt_isCutoff ϱ (hr (k + 1) hk').1 (hr (k + 1) hk').2).smooth
    have hψ0 := (cutoffAt_isCutoff ϱ (hr k hk'.le).1 (hr k hk'.le).2).smooth
    refine (hψ1.sub hψ0).mul (ContDiff.sum fun m hm => ?_)
    have hm' : m ≤ i := le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)) hk'.le
    exact contDiff_const.mul ((hq m hm').1.sub contDiff_const)
  have hfB_per : ∀ k ∈ Finset.range i, Periodic2 (fB k) := fun k hk a0 b0 => by
    have hk' : k < i := Finset.mem_range.1 hk
    have h1 := (cutoffAt_isCutoff ϱ (hr (k + 1) hk').1 (hr (k + 1) hk').2).periodic a0 b0
    have h0 := (cutoffAt_isCutoff ϱ (hr k hk'.le).1 (hr k hk'.le).2).periodic a0 b0
    have hs1 : ∑ m ∈ Finset.range (k + 1), a m * (q m (a0 + 2 * π, b0) - 1) =
        ∑ m ∈ Finset.range (k + 1), a m * (q m (a0, b0) - 1) :=
      Finset.sum_congr rfl fun m hm => by
        have hm' : m ≤ i := le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)) hk'.le
        rw [((hq m hm').2.1 a0 b0).1]
    have hs2 : ∑ m ∈ Finset.range (k + 1), a m * (q m (a0, b0 + 2 * π) - 1) =
        ∑ m ∈ Finset.range (k + 1), a m * (q m (a0, b0) - 1) :=
      Finset.sum_congr rfl fun m hm => by
        have hm' : m ≤ i := le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)) hk'.le
        rw [((hq m hm').2.1 a0 b0).2]
    exact ⟨by simp only [fB, h1.1, h0.1, hs1], by simp only [fB, h1.2, h0.2, hs2]⟩
  have hsumA_sm : ContDiff ℝ ∞ (fun y => ∑ k ∈ Finset.range (i + 1), fA k y) :=
    ContDiff.sum fun k hk => hfA_sm k hk
  have hsumA_per : Periodic2 (fun y => ∑ k ∈ Finset.range (i + 1), fA k y) := fun a0 b0 =>
    ⟨Finset.sum_congr rfl fun k hk => (hfA_per k hk a0 b0).1,
     Finset.sum_congr rfl fun k hk => (hfA_per k hk a0 b0).2⟩
  have hsumB_sm : ContDiff ℝ ∞ (fun y => ∑ k ∈ Finset.range i, fB k y) :=
    ContDiff.sum fun k hk => hfB_sm k hk
  have hsumB_per : Periodic2 (fun y => ∑ k ∈ Finset.range i, fB k y) := fun a0 b0 =>
    ⟨Finset.sum_congr rfl fun k hk => (hfB_per k hk a0 b0).1,
     Finset.sum_congr rfl fun k hk => (hfB_per k hk a0 b0).2⟩
  have hvel_eq : velOf (fun y => cutoffAt ϱ (r i) y *
      (∑ k ∈ Finset.range (i + 1), a k * (q k y - 1))) =
      (fun z => ∑ k ∈ Finset.range (i + 1), velOf (fA k) z) +
        (fun z => ∑ k ∈ Finset.range i, velOf (fB k) z) := by
    rw [htele, velOf_add hsumA_sm hsumA_per hsumB_sm hsumB_per,
      velOf_sum _ fA hfA_sm hfA_per, velOf_sum _ fB hfB_sm hfB_per]
    rfl
  have hvA_sm : ∀ k ∈ Finset.range (i + 1), ContDiff ℝ ∞ (velOf (fA k)) := fun k hk => by
    obtain ⟨u, husm, huvel⟩ := exists_velocity (hfA_sm k hk) (hfA_per k hk)
    rwa [velOf_eq huvel]
  have hvB_sm : ∀ k ∈ Finset.range i, ContDiff ℝ ∞ (velOf (fB k)) := fun k hk => by
    obtain ⟨u, husm, huvel⟩ := exists_velocity (hfB_sm k hk) (hfB_per k hk)
    rwa [velOf_eq huvel]
  rw [hvel_eq, iteratedFDeriv_add_apply
    ((ContDiff.sum fun k hk => hvA_sm k hk).contDiffAt.of_le (mod_cast le_top))
    ((ContDiff.sum fun k hk => hvB_sm k hk).contDiffAt.of_le (mod_cast le_top)),
    iteratedFDeriv_sum_apply _ _ n x (fun k hk => (hvA_sm k hk).contDiffAt.of_le (mod_cast le_top)),
    iteratedFDeriv_sum_apply _ _ n x (fun k hk => (hvB_sm k hk).contDiffAt.of_le (mod_cast le_top))]
  -- Bound each `fA k` term (`k ≤ i`)
  have hA_term : ∀ k ∈ Finset.range (i + 1),
      ‖iteratedFDeriv ℝ n (velOf (fA k)) x‖ ≤
        (2 * Cbase) ^ (n + 2) * (n.factorial : ℝ) * Amax / r i ^ (n - 1) * (1 / 2 : ℝ) ^ (i - k) := by
    intro k hk
    have hk' : k ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hrk_pos : 0 < r k := (hr k hk').1
    have hrk_le1 : r k ≤ 1 := (hr k hk').2
    have hri_le_rk : r i ≤ r k / 2 ^ (i - k) := hr_le k hk'
    have hri_le_rk' : r i ≤ r k := hri_le_rk.trans (div_le_self hrk_pos.le (one_le_pow₀ (by norm_num)))
    have hx_k : x ∈ ball (0 : ℝ × ℝ) ((r k / 2) / 4) := by
      rw [mem_ball_zero_iff] at hx ⊢; linarith
    have hvan : ∀ z ∈ cell, z ∈ ball (0 : ℝ × ℝ) (r k / 2) → fA k z = 0 := fun z _ hz => by
      simp [fA, cutoffAt_zero_on_ball_half ϱ hrk_pos hrk_le1 hz]
    have hbd : ∀ y ∈ cell, |fA k y| ≤ a k := fun y _ => by
      have hψ := (cutoffAt_isCutoff ϱ hrk_pos hrk_le1).range y
      have hqy := (hq k hk').2.2 y
      rw [show fA k y = a k * (cutoffAt ϱ (r k) y * (q k y - 1)) from rfl,
        abs_mul, abs_mul, abs_of_nonneg (ha k hk'), abs_of_nonneg hψ.1]
      have hq1 : |q k y - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have hprod : cutoffAt ϱ (r k) y * |q k y - 1| ≤ 1 :=
        (mul_le_mul hψ.2 hq1 (abs_nonneg _) zero_le_one).trans (by norm_num)
      exact (mul_le_mul_of_nonneg_left hprod (ha k hk')).trans (by linarith)
    have h1 := hLinf (hfA_sm k hk) (hfA_per k hk) (r := r k / 2) (B := a k)
      (by positivity) (by linarith) (ha k hk') hvan hbd n (by omega) x hx_k
    refine h1.trans ?_
    have hpow_rk : (r k / 2) ^ n = r k ^ n / 2 ^ n := div_pow (r k) 2 n
    rw [hpow_rk, div_div_eq_mul_div]
    have hsplit_r : a k / r k ^ n = (a k / r k) * (1 / r k) ^ (n - 1) := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn1, pow_succ]
      rw [one_div, inv_pow]; field_simp
    have hratio : (1 / r k) ^ (n - 1) ≤ (1 / r i) ^ (n - 1) * (1 / 2 : ℝ) ^ (i - k) := by
      have hbase : 1 / r k ≤ (1 / r i) * (1 / 2 : ℝ) ^ (i - k) := by
        rw [one_div, one_div, one_div, inv_pow]
        have hri_pos : 0 < r i := (hr i le_rfl).1
        rw [← mul_inv, inv_le_inv₀ hrk_pos (by positivity)]
        exact (le_div_iff₀ (by positivity)).1 hri_le_rk
      have hpow := pow_le_pow_left₀ (by positivity) hbase (n - 1)
      rw [mul_pow] at hpow
      have hri_pos : 0 < r i := (hr i le_rfl).1
      refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.le_mul_of_pos_right (i - k) (by omega))
    have h2C : C1 ^ (n + 2) * 2 ^ n ≤ (2 * Cbase) ^ (n + 2) := by
      rw [mul_pow]
      have h2n : (2 : ℝ) ^ n ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hC : C1 ^ (n + 2) ≤ Cbase ^ (n + 2) :=
        pow_le_pow_left₀ (by linarith) (le_max_left _ _) _
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) n, pow_nonneg (show (0 : ℝ) ≤ Cbase by linarith) (n + 2)]
    calc C1 ^ (n + 2) * (n.factorial : ℝ) * a k * 2 ^ n / r k ^ n
        = (C1 ^ (n + 2) * 2 ^ n) * (n.factorial : ℝ) * (a k / r k ^ n) := by ring
      _ ≤ (2 * Cbase) ^ (n + 2) * (n.factorial : ℝ) * (Amax * ((1 / r i) ^ (n - 1) * (1 / 2 : ℝ) ^ (i - k))) := by
          rw [hsplit_r]
          have hmul : a k / r k * (1 / r k) ^ (n - 1) ≤ Amax * ((1 / r i) ^ (n - 1) * (1 / 2 : ℝ) ^ (i - k)) :=
            mul_le_mul (ha_r k hk') hratio (by positivity) hAmax
          have hleft : C1 ^ (n + 2) * 2 ^ n * (n.factorial : ℝ) ≤ (2 * Cbase) ^ (n + 2) * (n.factorial : ℝ) :=
            mul_le_mul_of_nonneg_right h2C (by positivity)
          exact mul_le_mul hleft hmul (mul_nonneg (div_nonneg (ha k hk') hrk_pos.le) (by positivity))
            (by positivity)
      _ = (2 * Cbase) ^ (n + 2) * (n.factorial : ℝ) * Amax / r i ^ (n - 1) * (1 / 2 : ℝ) ^ (i - k) := by
          rw [one_div, inv_pow]; ring
  -- Bound each `fB k` term (`k < i`)
  have hB_term : ∀ k ∈ Finset.range i,
      ‖iteratedFDeriv ℝ n (velOf (fB k)) x‖ ≤
        (2 * Cbase) ^ (n + 2) * (n.factorial : ℝ) / r i ^ (n - 1) * (1 / 2 : ℝ) ^ (i - (k + 1)) := by
    intro k hk
    have hk' : k < i := Finset.mem_range.1 hk
    have hrk1_pos : 0 < r (k + 1) := (hr (k + 1) hk').1
    have hrk1_le1 : r (k + 1) ≤ 1 := (hr (k + 1) hk').2
    have hrk_pos : 0 < r k := (hr k hk'.le).1
    have hrk_le1 : r k ≤ 1 := (hr k hk'.le).2
    have hri_le_rk1 : r i ≤ r (k + 1) / 2 ^ (i - (k + 1)) := hr_le (k + 1) hk'
    have hri_le_rk1' : r i ≤ r (k + 1) :=
      hri_le_rk1.trans (div_le_self hrk1_pos.le (one_le_pow₀ (by norm_num)))
    have hrk1_le_rk : r (k + 1) ≤ r k :=
      (hsep k hk').trans (by linarith)
    have hx_k : x ∈ ball (0 : ℝ × ℝ) ((r (k + 1) / 2) / 4) := by
      rw [mem_ball_zero_iff] at hx ⊢; linarith
    have hvan : ∀ z ∈ cell, z ∈ ball (0 : ℝ × ℝ) (r (k + 1) / 2) → fB k z = 0 := fun z _ hz => by
      have hz0 : z ∈ ball (0 : ℝ × ℝ) (r k / 2) := by
        rw [mem_ball_zero_iff] at hz ⊢; linarith
      simp [fB, cutoffAt_zero_on_ball_half ϱ hrk1_pos hrk1_le1 hz,
        cutoffAt_zero_on_ball_half ϱ hrk_pos hrk_le1 hz0]
    have h1 := hL1 (hfB_sm k hk) (hfB_per k hk) (r := r (k + 1) / 2)
      (by positivity) (by linarith) hvan n x hx_k
    -- Bound `∫_{cell \ ball 0 (r (k+1)/2)} |fB k| ≤ ∫_{disk (r k)} |P_k|`
    have hL1_int : ∫ y in cell \ ball (0 : ℝ × ℝ) (r (k + 1) / 2), |fB k y| ≤
        ∫ y in disk (r k), |∑ m ∈ Finset.range (k + 1), a m * (q m y - 1)| := by
      have hsub_disk : disk (r k) ⊆ cell := fun y hy => by
        have h1' : elen y < r k := hy
        have hx1 : |y.1| ≤ π :=
          ((Real.abs_le_sqrt (by nlinarith [sq_nonneg y.2])).trans h1'.le).trans
            (hrk_le1.trans (by linarith [pi_gt_three]))
        have hx2 : |y.2| ≤ π :=
          ((Real.abs_le_sqrt (by nlinarith [sq_nonneg y.1])).trans h1'.le).trans
            (hrk_le1.trans (by linarith [pi_gt_three]))
        exact ⟨abs_le.1 hx1, abs_le.1 hx2⟩
      have hzero_out : ∀ y ∈ cell, y ∉ disk (r k) → fB k y = 0 := fun y hy hout => by
        have hge : r k ≤ elen y := not_lt.1 hout
        have hge1 : r (k + 1) ≤ elen y := hrk1_le_rk.trans hge
        simp [fB, cutoffAt_eq_one_outside_disk ϱ hrk_pos hy hge,
          cutoffAt_eq_one_outside_disk ϱ hrk1_pos hy hge1]
      have hdiff_le1 : ∀ y, |cutoffAt ϱ (r (k + 1)) y - cutoffAt ϱ (r k) y| ≤ 1 := fun y => by
        have h1' := (cutoffAt_isCutoff ϱ hrk1_pos hrk1_le1).range y
        have h0' := (cutoffAt_isCutoff ϱ hrk_pos hrk_le1).range y
        rw [abs_le]; constructor <;> linarith
      have hcell_int : IntegrableOn (fun y => |fB k y|) cell :=
        (hfB_sm k hk).continuous.abs.continuousOn.integrableOn_compact isCompact_cell
      have hstep1 : ∫ y in cell \ ball (0 : ℝ × ℝ) (r (k + 1) / 2), |fB k y| ≤
          ∫ y in cell, |fB k y| :=
        setIntegral_mono_set hcell_int (ae_of_all _ fun _ => abs_nonneg _)
          (Eventually.of_forall sdiff_subset)
      have hstep2 : ∫ y in cell, |fB k y| = ∫ y in disk (r k), |fB k y| := by
        rw [← integral_indicator measurableSet_cell, ← integral_indicator (measurableSet_disk _)]
        congr 1; funext y
        by_cases hd : y ∈ disk (r k)
        · simp [indicator_of_mem hd, indicator_of_mem (hsub_disk hd)]
        · by_cases hc : y ∈ cell
          · simp [indicator_of_notMem hd, indicator_of_mem hc, hzero_out y hc hd]
          · simp [indicator_of_notMem hd, indicator_of_notMem hc]
      have hPcont : Continuous (fun y => ∑ m ∈ Finset.range (k + 1), a m * (q m y - 1)) := by
        have hsm : ContDiff ℝ ∞ (fun y => ∑ m ∈ Finset.range (k + 1), a m * (q m y - 1)) :=
          ContDiff.sum fun m hm => by
            have hm' : m ≤ i := le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)) hk'.le
            exact contDiff_const.mul ((hq m hm').1.sub contDiff_const)
        exact hsm.continuous
      have hstep3 : ∫ y in disk (r k), |fB k y| ≤
          ∫ y in disk (r k), |∑ m ∈ Finset.range (k + 1), a m * (q m y - 1)| := by
        refine setIntegral_mono_on (hcell_int.mono_set hsub_disk)
          ((hPcont.abs.continuousOn.integrableOn_compact isCompact_cell).mono_set hsub_disk)
          (measurableSet_disk _) fun y _ => ?_
        simp only [fB, abs_mul]
        exact (mul_le_mul_of_nonneg_right (hdiff_le1 y) (abs_nonneg _)).trans (by linarith)
      linarith
    refine h1.trans ?_
    have hpow_rk1 : (r (k + 1) / 2) ^ (n + 2) = r (k + 1) ^ (n + 2) / 2 ^ (n + 2) :=
      div_pow _ _ _
    have hri_pos : 0 < r i := (hr i le_rfl).1
    have hratio : (1 / r (k + 1)) ^ (n - 1) ≤ (1 / r i) ^ (n - 1) * (1 / 2 : ℝ) ^ (i - (k + 1)) := by
      have hbase : 1 / r (k + 1) ≤ (1 / r i) * (1 / 2 : ℝ) ^ (i - (k + 1)) := by
        rw [one_div, one_div, one_div, inv_pow]
        rw [← mul_inv, inv_le_inv₀ hrk1_pos (by positivity)]
        exact (le_div_iff₀ (by positivity)).1 hri_le_rk1
      have hpow := pow_le_pow_left₀ (by positivity) hbase (n - 1)
      rw [mul_pow] at hpow
      refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.le_mul_of_pos_right (i - (k + 1)) (by omega))
    have hsplit_r : (∫ y in disk (r k), |∑ m ∈ Finset.range (k + 1), a m * (q m y - 1)|) /
        r (k + 1) ^ (n + 2) =
        ((∫ y in disk (r k), |∑ m ∈ Finset.range (k + 1), a m * (q m y - 1)|) / r (k + 1) ^ 3) *
        (1 / r (k + 1)) ^ (n - 1) := by
      have hn3 : n + 2 = 3 + (n - 1) := by omega
      rw [hn3, pow_add, one_div, inv_pow]; field_simp
    have hC2_le : (2 * C2) ^ (n + 2) ≤ (2 * Cbase) ^ (n + 2) :=
      pow_le_pow_left₀ (by positivity) (by linarith [le_max_right C1 C2]) _
    have hrew_lhs : C2 ^ (n + 2) * (n.factorial : ℝ) / (r (k + 1) / 2) ^ (n + 2) *
        ∫ y in cell \ ball (0 : ℝ × ℝ) (r (k + 1) / 2), |fB k y| =
        (n.factorial : ℝ) * ((2 * C2) ^ (n + 2) *
          ((∫ y in cell \ ball (0 : ℝ × ℝ) (r (k + 1) / 2), |fB k y|) /
            r (k + 1) ^ (n + 2))) := by
      rw [hpow_rk1, mul_pow]; field_simp
    rw [hrew_lhs]
    have hmul := mul_le_mul hC2_le (div_le_div_of_nonneg_right hL1_int (pow_nonneg hrk1_pos.le (n + 2)))
      (div_nonneg (integral_nonneg fun _ => abs_nonneg _) (pow_nonneg hrk1_pos.le (n + 2))) (by positivity)
    calc (n.factorial : ℝ) * ((2 * C2) ^ (n + 2) *
          ((∫ y in cell \ ball (0 : ℝ × ℝ) (r (k + 1) / 2), |fB k y|) /
            r (k + 1) ^ (n + 2)))
        ≤ (n.factorial : ℝ) * ((2 * Cbase) ^ (n + 2) *
          ((∫ y in disk (r k), |∑ m ∈ Finset.range (k + 1), a m * (q m y - 1)|) /
            r (k + 1) ^ (n + 2))) := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (2 * Cbase) ^ (n + 2) * (n.factorial : ℝ) *
          ((∫ y in disk (r k), |∑ m ∈ Finset.range (k + 1), a m * (q m y - 1)|) /
            r (k + 1) ^ (n + 2)) := by ring
      _ ≤ (2 * Cbase) ^ (n + 2) * (n.factorial : ℝ) *
          (1 * ((1 / r i) ^ (n - 1) * (1 / 2 : ℝ) ^ (i - (k + 1)))) := by
          rw [hsplit_r]
          have hprod : ((∫ y in disk (r k), |∑ m ∈ Finset.range (k + 1), a m * (q m y - 1)|) /
              r (k + 1) ^ 3) * (1 / r (k + 1)) ^ (n - 1) ≤
              1 * ((1 / r i) ^ (n - 1) * (1 / 2 : ℝ) ^ (i - (k + 1))) :=
            mul_le_mul (hmass k hk') hratio (by positivity) zero_le_one
          gcongr
      _ = (2 * Cbase) ^ (n + 2) * (n.factorial : ℝ) / r i ^ (n - 1) * (1 / 2 : ℝ) ^ (i - (k + 1)) := by
          rw [one_mul, one_div, inv_pow]; ring
  -- Sum the two geometric series (each `≤ 2`)
  have hgeom_sum : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (N - 1 - k) ≤ 2 := by
    intro N
    have hbij : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (N - 1 - k) =
        ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m := by
      refine Finset.sum_bij (fun k _ => N - 1 - k) (fun k hk => by
        rw [Finset.mem_range] at hk ⊢; omega) (fun k1 hk1 k2 hk2 h => by
        rw [Finset.mem_range] at hk1 hk2; omega) (fun m hm => by
        rw [Finset.mem_range] at hm
        exact ⟨N - 1 - m, Finset.mem_range.2 (by omega), by omega⟩) (fun _ _ => rfl)
    rw [hbij, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
    have heq : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ N) := by ring
    rw [heq]; linarith
  have hsumA : ‖∑ k ∈ Finset.range (i + 1), iteratedFDeriv ℝ n (velOf (fA k)) x‖ ≤
      2 * ((2 * Cbase) ^ (n + 2) * (n.factorial : ℝ) * Amax / r i ^ (n - 1)) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hA_term).trans ?_
    rw [← Finset.mul_sum]
    have h1 := hgeom_sum (i + 1)
    simp only [Nat.add_sub_cancel] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2 * Cbase) ^ (n + 2) * (n.factorial : ℝ) *
      Amax / r i ^ (n - 1) by have := (hr i le_rfl).1; positivity)
    linarith
  have hsumB : ‖∑ k ∈ Finset.range i, iteratedFDeriv ℝ n (velOf (fB k)) x‖ ≤
      2 * ((2 * Cbase) ^ (n + 2) * (n.factorial : ℝ) / r i ^ (n - 1)) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hB_term).trans ?_
    rw [← Finset.mul_sum]
    have h1 : ∑ k ∈ Finset.range i, (1 / 2 : ℝ) ^ (i - (k + 1)) ≤ 2 := by
      have heq : ∀ k ∈ Finset.range i, i - (k + 1) = i - 1 - k := fun k _ => by omega
      rw [Finset.sum_congr rfl fun k hk => by rw [heq k hk]]
      exact hgeom_sum i
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2 * Cbase) ^ (n + 2) * (n.factorial : ℝ) /
      r i ^ (n - 1) by have := (hr i le_rfl).1; positivity)
    linarith
  refine (norm_add_le _ _).trans ?_
  have hcomb : 2 * ((2 * Cbase) ^ (n + 2) * (n.factorial : ℝ) * Amax / r i ^ (n - 1)) +
      2 * ((2 * Cbase) ^ (n + 2) * (n.factorial : ℝ) / r i ^ (n - 1)) =
      2 * (2 * Cbase) ^ (n + 2) * (n.factorial : ℝ) * (Amax + 1) / r i ^ (n - 1) := by ring
  have hCtel : 2 * (2 * Cbase) ^ (n + 2) ≤ C_tel ^ (n + 1) := by
    have h1 : 2 * (2 * Cbase) ^ (n + 2) = 2 * (2 * Cbase) * (2 * Cbase) ^ (n + 1) := by
      rw [pow_succ]; ring
    have h2 : 2 * (2 * Cbase) ≤ (8 * Cbase) ^ (n + 1) := by
      calc 2 * (2 * Cbase) ≤ 8 * Cbase := by linarith
        _ = (8 * Cbase) ^ 1 := (pow_one _).symm
        _ ≤ (8 * Cbase) ^ (n + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    rw [h1]
    calc 2 * (2 * Cbase) * (2 * Cbase) ^ (n + 1)
        ≤ (8 * Cbase) ^ (n + 1) * (2 * Cbase) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (16 * Cbase ^ 2) ^ (n + 1) := by rw [← mul_pow]; congr 1; ring
  have hri_pos : 0 < r i := (hr i le_rfl).1
  calc ‖∑ k ∈ Finset.range (i + 1), iteratedFDeriv ℝ n (velOf (fA k)) x‖ +
        ‖∑ k ∈ Finset.range i, iteratedFDeriv ℝ n (velOf (fB k)) x‖
      ≤ 2 * (2 * Cbase) ^ (n + 2) * (n.factorial : ℝ) * (Amax + 1) / r i ^ (n - 1) := by linarith
    _ ≤ C_tel ^ (n + 1) * (n.factorial : ℝ) * (Amax + 1) / r i ^ (n - 1) := by gcongr

/-! ### 4. Taylor remainder, `oldFar` difference, chart rescaling, and oddness -/

lemma mulP_fderiv_eq (M : Mat2) (z : ℝ × ℝ) :
    fderiv ℝ (mulP M) z = (mulP_linear M).choose := by
  have hfun : mulP M = ⇑(mulP_linear M).choose := funext fun p => ((mulP_linear M).choose_spec p).symm
  exact (congrArg (fun f => fderiv ℝ f z) hfun).trans (mulP_linear M).choose.fderiv

lemma mulP_iteratedFDeriv_ge_two (M : Mat2) {n : ℕ} (hn : 2 ≤ n) (z : ℝ × ℝ) :
    iteratedFDeriv ℝ n (mulP M) z = 0 := by
  have hfun : mulP M = ⇑(mulP_linear M).choose := funext fun p => ((mulP_linear M).choose_spec p).symm
  rw [hfun]
  set L := (mulP_linear M).choose
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hstep : ∀ k : ℕ, ∀ w : ℝ × ℝ, iteratedFDeriv ℝ (k + 2) (⇑L) w = 0 := by
    intro k
    induction k with
    | zero =>
      intro w
      rw [show (0 + 2 : ℕ) = 1 + 1 from rfl, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      have hconst : iteratedFDeriv ℝ 1 (⇑L) =
          fun _ => (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm L := by
        funext u
        apply ContinuousMultilinearMap.ext; intro v
        rw [iteratedFDeriv_one_apply, L.fderiv]; rfl
      rw [hconst, fderiv_const_apply, LinearIsometryEquiv.map_zero]
    | succ k ih =>
      intro w
      rw [show k + 1 + 2 = (k + 2) + 1 from by omega, iteratedFDeriv_succ_eq_comp_left,
        Function.comp_apply]
      have hconst : iteratedFDeriv ℝ (k + 2) (⇑L) = fun _ => 0 := funext ih
      rw [hconst, fderiv_const_apply, LinearIsometryEquiv.map_zero]
  exact hstep m z

lemma fderiv_eq_mulP_jac {V : ℝ × ℝ → ℝ × ℝ} (_hV : DifferentiableAt ℝ V 0) :
    fderiv ℝ V 0 = (mulP_linear (jac V 0)).choose := by
  apply ContinuousLinearMap.ext
  rintro ⟨x, y⟩
  have hspec := (mulP_linear (jac V 0)).choose_spec (x, y)
  rw [hspec, show (x, y) = x • (1, 0) + y • (0, 1) from by ext <;> simp]
  simp only [map_add, map_smul]
  ext <;> simp [mulP, jac] <;> ring

/-- Taylor remainder bounds for `g(z) = V(z) - M z` on `ball 0 R` when `V(0) = 0`, `M = jac V 0`,
and `‖D²V‖ ≤ B2` on `ball 0 R`. -/
lemma taylor_remainder_of_vel {V : ℝ × ℝ → ℝ × ℝ} {R B2 : ℝ} (hR : 0 < R) (hB2 : 0 ≤ B2)
    (hV : ContDiffOn ℝ ∞ V (ball (0 : ℝ × ℝ) R)) (hV0 : V 0 = 0)
    (hD2 : ∀ z ∈ ball (0 : ℝ × ℝ) R, ‖iteratedFDeriv ℝ 2 V z‖ ≤ B2) :
    let g : ℝ × ℝ → ℝ × ℝ := fun z => V z - mulP (jac V 0) z
    (∀ z ∈ ball (0 : ℝ × ℝ) R, ‖fderiv ℝ g z‖ ≤ B2 * ‖z‖) ∧
    (∀ z ∈ ball (0 : ℝ × ℝ) R, ‖g z‖ ≤ B2 * ‖z‖ ^ 2) ∧
    (∀ n, 2 ≤ n → ∀ z ∈ ball (0 : ℝ × ℝ) R, iteratedFDeriv ℝ n g z = iteratedFDeriv ℝ n V z) := by
  intro g
  have h0mem : (0 : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) R := by simp [hR]
  have hV_diff : ∀ z ∈ ball (0 : ℝ × ℝ) R, DifferentiableAt ℝ V z := fun z hz =>
    (hV.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  have hL_cd : ContDiff ℝ ∞ (mulP (jac V 0)) := by
    have hfun : mulP (jac V 0) = (mulP_linear (jac V 0)).choose :=
      funext fun p => ((mulP_linear (jac V 0)).choose_spec p).symm
    rw [hfun]; exact (mulP_linear (jac V 0)).choose.contDiff
  have hg_cd : ContDiffOn ℝ ∞ g (ball (0 : ℝ × ℝ) R) := hV.sub hL_cd.contDiffOn
  have hg_diff : ∀ z ∈ ball (0 : ℝ × ℝ) R, DifferentiableAt ℝ g z := fun z hz =>
    (hg_cd.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  have hfd_g0 : fderiv ℝ g 0 = 0 := by
    have h1 := fderiv_sub (hV_diff 0 h0mem) (hL_cd.contDiffAt.differentiableAt (by simp))
    change fderiv ℝ (V - mulP (jac V 0)) 0 = 0
    rw [h1, mulP_fderiv_eq, fderiv_eq_mulP_jac (hV_diff 0 h0mem), sub_self]
  have hge2 : ∀ n, 2 ≤ n → ∀ z ∈ ball (0 : ℝ × ℝ) R,
      iteratedFDeriv ℝ n g z = iteratedFDeriv ℝ n V z := by
    intro n hn z hz
    have hV_at : ContDiffAt ℝ n V z :=
      (hV.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (mod_cast le_top)
    have hL_at : ContDiffAt ℝ n (mulP (jac V 0)) z :=
      hL_cd.contDiffAt.of_le (mod_cast le_top)
    have h1 := iteratedFDeriv_sub_apply hV_at hL_at
    change iteratedFDeriv ℝ n (V - mulP (jac V 0)) z = _
    rw [h1, mulP_iteratedFDeriv_ge_two _ hn z, sub_zero]
  have hfd_bound : ∀ z ∈ ball (0 : ℝ × ℝ) R, ‖fderiv ℝ g z‖ ≤ B2 * ‖z‖ := by
    intro z hz
    have hconv : Convex ℝ (ball (0 : ℝ × ℝ) R) := convex_ball 0 R
    have hfd_diff : ∀ w ∈ ball (0 : ℝ × ℝ) R, DifferentiableWithinAt ℝ (fderiv ℝ g) (ball 0 R) w := by
      intro w hw
      have hcd2 : ContDiffAt ℝ 2 g w :=
        (hg_cd.contDiffAt (isOpen_ball.mem_nhds hw)).of_le (by norm_num)
      exact (hcd2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
        (by simp) |>.differentiableWithinAt
    have hfd_norm : ∀ w ∈ ball (0 : ℝ × ℝ) R, ‖fderivWithin ℝ (fderiv ℝ g) (ball 0 R) w‖ ≤ B2 := by
      intro w hw
      rw [fderivWithin_of_isOpen isOpen_ball hw]
      have hle2 : ‖fderiv ℝ (fderiv ℝ g) w‖ ≤ ‖iteratedFDeriv ℝ 2 g w‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => ?_
        have happly : fderiv ℝ (fderiv ℝ g) w u v = iteratedFDeriv ℝ 2 g w ![u, v] := by
          rw [iteratedFDeriv_two_apply]; simp
        rw [happly]
        have hbound := (iteratedFDeriv ℝ 2 g w).le_opNorm ![u, v]
        simpa [Fin.prod_univ_two, mul_assoc] using hbound
      exact hle2.trans (by rw [hge2 2 le_rfl w hw]; exact hD2 w hw)
    have hmvt := hconv.norm_image_sub_le_of_norm_fderivWithin_le hfd_diff hfd_norm h0mem hz
    rw [hfd_g0, sub_zero, sub_zero] at hmvt
    exact hmvt
  refine ⟨hfd_bound, ?_, hge2⟩
  intro z hz
  -- 1D MVT along `φ(s) = g (s • z)` for `s ∈ [0, 1]`
  set φ : ℝ → ℝ × ℝ := fun s => g (s • z)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, s • z ∈ ball (0 : ℝ × ℝ) R := by
    intro s hs
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_smul, Real.norm_of_nonneg hs.1]
    calc s * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      _ = ‖z‖ := one_mul _
      _ < R := hz
  have hφ_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (fderiv ℝ g (s • z) z) s := by
    intro s hs
    have h1 := (hg_diff (s • z) (hmem s hs)).hasFDerivAt
    have h2 : HasDerivAt (fun u : ℝ => u • z) z s := by
      simpa using (hasDerivAt_id s).smul_const z
    exact h1.comp_hasDerivAt s h2
  have hφ_bd : ∀ s ∈ Icc (0 : ℝ) 1, ‖deriv φ s‖ ≤ B2 * ‖z‖ ^ 2 := by
    intro s hs
    rw [(hφ_deriv s hs).deriv]
    refine ((fderiv ℝ g (s • z)).le_opNorm z).trans ?_
    have h1 := hfd_bound (s • z) (hmem s hs)
    rw [norm_smul, Real.norm_of_nonneg hs.1] at h1
    have hs1 : s * ‖z‖ ≤ ‖z‖ := by nlinarith [hs.2, norm_nonneg z]
    calc ‖fderiv ℝ g (s • z)‖ * ‖z‖
        ≤ (B2 * (s * ‖z‖)) * ‖z‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ (B2 * ‖z‖) * ‖z‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1 hB2) (norm_nonneg _)
      _ = B2 * ‖z‖ ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (hφ_deriv s hs).differentiableAt) hφ_bd (convex_Icc (0 : ℝ) 1)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have hφ0 : φ 0 = 0 := by simp [φ, g, hV0, mulP]
  have hφ1 : φ 1 = g z := by simp [φ]
  rw [hφ1, hφ0, sub_zero, sub_zero, Real.norm_of_nonneg zero_le_one, mul_one] at hmvt
  exact hmvt

section OldFarSub
attribute [local irreducible] Level.Dstar

/-- Difference between `oldFar P` and `velOf (ψ_{r_old} * P)` when `Ω_{D_*} ⊆ ball 0 (r_old / 2)`
and `disk R_in ⊆ Ω_{D_*}`. Smooth on `ball 0 (R_in / 8)` with all derivatives bounded by
`C^(n+2) n! / R_in^(n+2) * ∫_{disk r_old} |P|`. -/
lemma oldFar_sub_vel_bound :
    ∃ C_diff : ℝ, 1 ≤ C_diff ∧ ∀ (ϱ : GevreyBump) (lv : Level) (F : ℝ → Mat2) (t : ℝ)
      {P : ℝ × ℝ → ℝ} (_hP_sm : ContDiff ℝ ∞ P) (_hP_per : Periodic2 P)
      {r_old R_in : ℝ}, 0 < R_in → R_in ≤ r_old / 2 → r_old ≤ 1 →
      lv.OmegaPhys F t lv.Dstar ⊆ ball (0 : ℝ × ℝ) (r_old / 2) →
      disk R_in ⊆ lv.OmegaPhys F t lv.Dstar →
      let Vdiff : ℝ × ℝ → ℝ × ℝ := fun z =>
        lv.oldFar F t P z - velOf (fun y => cutoffAt ϱ r_old y * P y) z
      ContDiffOn ℝ ∞ Vdiff (ball (0 : ℝ × ℝ) (R_in / 8)) ∧
      ∀ n : ℕ, ∀ z ∈ ball (0 : ℝ × ℝ) (R_in / 8),
        ‖iteratedFDeriv ℝ n Vdiff z‖ ≤
          C_diff ^ (n + 2) * (n.factorial : ℝ) / R_in ^ (n + 2) * ∫ y in disk r_old, |P y| := by
  obtain ⟨Ck, hCk, hkb⟩ := iteratedFDeriv_velKernel_sub_bound
  refine ⟨2 * Ck, by linarith, fun ϱ lv F t P hP_sm hP_per r_old R_in hRin hRin_le hrold1 hOm_sub hdisk_sub => ?_⟩
  intro Vdiff
  have hrold_pos : 0 < r_old := by linarith
  have hRin1 : R_in ≤ 1 := by linarith
  have hψ := cutoffAt_isCutoff ϱ hrold_pos hrold1
  have hψP_sm : ContDiff ℝ ∞ (fun y => cutoffAt ϱ r_old y * P y) := hψ.smooth.mul hP_sm
  have hψP_per : Periodic2 (fun y => cutoffAt ϱ r_old y * P y) := fun a b =>
    ⟨by simp only [(hψ.periodic a b).1, (hP_per a b).1],
     by simp only [(hψ.periodic a b).2, (hP_per a b).2]⟩
  have hψP_vel := velOf_spec hψP_sm hψP_per
  -- Note `ball 0 (R_in / 2) ⊆ disk R_in` since `elen y ≤ √2 ‖y‖ < √2 * (R_in / 2) < R_in`
  have hball_disk : ball (0 : ℝ × ℝ) (R_in / 2) ⊆ disk R_in := by
    intro y hy
    rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hy
    have h1 : |y.1| < R_in / 2 := (le_max_left _ _).trans_lt hy
    have h2 : |y.2| < R_in / 2 := (le_max_right _ _).trans_lt hy
    show √(y.1 ^ 2 + y.2 ^ 2) < R_in
    rw [Real.sqrt_lt' hRin]
    have s1 : y.1 ^ 2 < (R_in / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ h1 (abs_nonneg _) (by norm_num)
    have s2 : y.2 ^ 2 < (R_in / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ h2 (abs_nonneg _) (by norm_num)
    nlinarith
  have hball_Om : ball (0 : ℝ × ℝ) (R_in / 2) ⊆ lv.OmegaPhys F t lv.Dstar :=
    hball_disk.trans hdisk_sub
  -- Express `Vdiff z` as a single integral over `K = cell \ ball 0 (R_in / 2)`
  set K : Set (ℝ × ℝ) := cell \ ball (0 : ℝ × ℝ) (R_in / 2)
  have hK_comp : IsCompact K := isCompact_cell.diff isOpen_ball
  have hK_meas : MeasurableSet K := measurableSet_cell.diff isOpen_ball.measurableSet
  set g : ℝ × ℝ → ℝ := fun y =>
    (lv.OmegaPhys F t lv.Dstar)ᶜ.indicator P y - cutoffAt ϱ r_old y * P y
  have hg_zero_ball : ∀ y ∈ ball (0 : ℝ × ℝ) (R_in / 2), g y = 0 := by
    intro y hy
    have hOm : y ∈ lv.OmegaPhys F t lv.Dstar := hball_Om hy
    have hnot : y ∉ (lv.OmegaPhys F t lv.Dstar)ᶜ := not_not.2 hOm
    have hψ0 : cutoffAt ϱ r_old y = 0 := cutoffAt_zero_on_ball_half ϱ hrold_pos hrold1 (hOm_sub hOm)
    simp [g, indicator_of_notMem hnot, hψ0]
  have hg_zero_out : ∀ y ∈ cell, y ∉ disk r_old → g y = 0 := by
    intro y hy hout
    have hge : r_old ≤ elen y := not_lt.1 hout
    have hψ1 : cutoffAt ϱ r_old y = 1 := cutoffAt_eq_one_outside_disk ϱ hrold_pos hy hge
    have hnotOm : y ∉ lv.OmegaPhys F t lv.Dstar := by
      intro hOm
      have hb := hOm_sub hOm
      rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hb
      have h1 : |y.1| < r_old / 2 := (le_max_left _ _).trans_lt hb
      have h2 : |y.2| < r_old / 2 := (le_max_right _ _).trans_lt hb
      have hel : elen y < r_old := by
        show √(y.1 ^ 2 + y.2 ^ 2) < r_old
        rw [Real.sqrt_lt' hrold_pos]
        have s1 : y.1 ^ 2 < (r_old / 2) ^ 2 := by
          rw [← sq_abs]; exact pow_lt_pow_left₀ h1 (abs_nonneg _) (by norm_num)
        have s2 : y.2 ^ 2 < (r_old / 2) ^ 2 := by
          rw [← sq_abs]; exact pow_lt_pow_left₀ h2 (abs_nonneg _) (by norm_num)
        nlinarith
      linarith
    have hmem : y ∈ (lv.OmegaPhys F t lv.Dstar)ᶜ := hnotOm
    simp [g, indicator_of_mem hmem, hψ1]
  have hg_abs_le : ∀ y, |g y| ≤ |P y| := by
    intro y
    by_cases hOm : y ∈ lv.OmegaPhys F t lv.Dstar
    · have hnot : y ∉ (lv.OmegaPhys F t lv.Dstar)ᶜ := not_not.2 hOm
      have hψ0 : cutoffAt ϱ r_old y = 0 := cutoffAt_zero_on_ball_half ϱ hrold_pos hrold1 (hOm_sub hOm)
      simp [g, indicator_of_notMem hnot, hψ0]
    · have hmem : y ∈ (lv.OmegaPhys F t lv.Dstar)ᶜ := hOm
      rw [show g y = (1 - cutoffAt ϱ r_old y) * P y by
        simp [g, indicator_of_mem hmem]; ring, abs_mul]
      have h1 : |1 - cutoffAt ϱ r_old y| ≤ 1 := by
        have hrng := hψ.range y; rw [abs_le]; constructor <;> linarith
      exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (by linarith)
  -- Measurability of `OmegaPhys = chartInv ⁻¹' OmegaXY` (preimage of an open rectangle under a continuous linear map!)
  have hOm_meas : MeasurableSet (lv.OmegaPhys F t lv.Dstar) := by
    have hci_cont : Continuous (lv.chartInv F t) := by
      have hlin := (mulP_linear (Frame.O F t).transpose).choose.continuous
      have heq : lv.chartInv F t = fun z => (lv.delta F t)⁻¹ • (mulP_linear (Frame.O F t).transpose).choose z := by
        funext z
        simp only [Level.chartInv, (mulP_linear (Frame.O F t).transpose).choose_spec]
      rw [heq]; exact Continuous.const_smul hlin (lv.delta F t)⁻¹
    exact measurableSet_OmegaXY lv F lv.Dstar t |>.preimage hci_cont.measurable
  have hg_meas : Measurable g :=
    (hP_sm.continuous.measurable.indicator hOm_meas.compl).sub
      (hψ.smooth.continuous.measurable.mul hP_sm.continuous.measurable)
  -- For `z ∈ ball 0 (R_in / 4)`, `Vdiff z = ∫ y in K, g y • velKernel (z - y)`
  have hcongr : ∀ z ∈ ball (0 : ℝ × ℝ) (R_in / 4),
      Vdiff z = ∫ y in K, g y • velKernel (z - y) := by
    intro z hz
    have hz_half : z ∈ ball (0 : ℝ × ℝ) (r_old / 2 / 2) := by
      rw [mem_ball_zero_iff] at hz ⊢; linarith
    have hvel := vel_eq_kernel_integral_of_zero_near hψP_sm.continuous hψP_per hψP_vel
      (r := r_old / 2) (by positivity) (by linarith)
      (fun y _ hy => by simp [cutoffAt_zero_on_ball_half ϱ hrold_pos hrold1 hy]) hz_half
    -- Both `oldFar` and `velOf (ψP)` vanish on `ball 0 (R_in / 2)`
    have hker_cont_K : ContinuousOn (fun y => velKernel (z - y)) K := by
      have hopen := isOpen_annulus (R_in / 8)
      have hk : ContDiffOn ℝ ∞ velKernel (annulus (R_in / 8)) :=
        velKernel_contDiffOn.mono (annulus_subset_offLattice (r := R_in / 8) (by positivity))
      refine hk.continuousOn.comp (continuous_const.sub continuous_id).continuousOn fun y hy => ?_
      have hz' : ‖z‖ < R_in / 4 := by simpa [mem_ball_zero_iff] using hz
      have hy1 : ‖y‖ ≤ π := norm_le_pi_of_mem_cell hy.1
      have hy2 : R_in / 2 ≤ ‖y‖ := by simpa [K, mem_ball_zero_iff] using hy.2
      rw [annulus, mem_ofPred_eq]
      have hlo : R_in / 8 < ‖z - y‖ := by
        have htri := norm_sub_norm_le y z; rw [norm_sub_rev] at htri; linarith
      have hhi : ‖z - y‖ < 2 * π := (norm_sub_le z y).trans_lt (by linarith [pi_gt_three])
      exact ⟨hlo, hhi⟩
    have hvel_K : velOf (fun y => cutoffAt ϱ r_old y * P y) z =
        ∫ y in K, (cutoffAt ϱ r_old y * P y) • velKernel (z - y) := by
      rw [hvel]
      have hsubK : cell \ ball (0 : ℝ × ℝ) (r_old / 2) ⊆ K :=
        sdiff_subset_sdiff_right (ball_subset_ball (by linarith))
      rw [← integral_indicator (measurableSet_cell.diff isOpen_ball.measurableSet),
        ← integral_indicator hK_meas]
      congr 1; funext y
      by_cases hy1 : y ∈ cell \ ball (0 : ℝ × ℝ) (r_old / 2)
      · simp [indicator_of_mem hy1, indicator_of_mem (hsubK hy1)]
      · by_cases hy2 : y ∈ K
        · have hyb : y ∈ ball (0 : ℝ × ℝ) (r_old / 2) := by
            by_contra hnb; exact hy1 ⟨hy2.1, hnb⟩
          simp [indicator_of_notMem hy1, indicator_of_mem hy2,
            cutoffAt_zero_on_ball_half ϱ hrold_pos hrold1 hyb]
        · simp [indicator_of_notMem hy1, indicator_of_notMem hy2]
    have hold_K : lv.oldFar F t P z =
        ∫ y in K, (lv.OmegaPhys F t lv.Dstar)ᶜ.indicator P y • velKernel (z - y) := by
      unfold Level.oldFar
      rw [← integral_indicator measurableSet_cell, ← integral_indicator hK_meas]
      congr 1; funext y
      by_cases hyK : y ∈ K
      · simp [indicator_of_mem hyK, indicator_of_mem hyK.1]
      · by_cases hyc : y ∈ cell
        · have hyb : y ∈ ball (0 : ℝ × ℝ) (R_in / 2) := by
            by_contra hnb; exact hyK ⟨hyc, hnb⟩
          have hnot : y ∉ (lv.OmegaPhys F t lv.Dstar)ᶜ := not_not.2 (hball_Om hyb)
          simp [indicator_of_notMem hyK, indicator_of_mem hyc, indicator_of_notMem hnot]
        · simp [indicator_of_notMem hyK, indicator_of_notMem hyc]
    have hint1 : IntegrableOn (fun y => (lv.OmegaPhys F t lv.Dstar)ᶜ.indicator P y • velKernel (z - y)) K := by
      obtain ⟨Bk, hBk⟩ := hK_comp.exists_bound_of_continuousOn hker_cont_K
      obtain ⟨Bp, hBp⟩ := hK_comp.exists_bound_of_continuousOn hP_sm.continuous.continuousOn
      refine Integrable.mono' ((continuousOn_const (c := max Bp 0 * max Bk 0)).integrableOn_compact hK_comp) ?_ ?_
      · exact ((hP_sm.continuous.measurable.indicator hOm_meas.compl).aestronglyMeasurable.smul
          (hker_cont_K.aestronglyMeasurable hK_meas))
      · refine (ae_restrict_mem hK_meas).mono fun y hy => ?_
        rw [norm_smul, Real.norm_eq_abs]
        have h1 : |(lv.OmegaPhys F t lv.Dstar)ᶜ.indicator P y| ≤ max Bp 0 := by
          by_cases hm : y ∈ (lv.OmegaPhys F t lv.Dstar)ᶜ
          · rw [indicator_of_mem hm]
            exact (by simpa [Real.norm_eq_abs] using hBp y hy : |P y| ≤ Bp).trans (le_max_left _ _)
          · rw [indicator_of_notMem hm, abs_zero]; exact le_max_right _ _
        have h2 : ‖velKernel (z - y)‖ ≤ max Bk 0 := (hBk y hy).trans (le_max_left _ _)
        exact mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _)
    have hint2 : IntegrableOn (fun y => (cutoffAt ϱ r_old y * P y) • velKernel (z - y)) K :=
      (hψP_sm.continuous.continuousOn.smul hker_cont_K).integrableOn_compact hK_comp
    show lv.oldFar F t P z - velOf (fun y => cutoffAt ϱ r_old y * P y) z = _
    rw [hold_K, hvel_K, ← integral_sub hint1 hint2]
    exact setIntegral_congr_fun hK_meas fun y _ => (sub_smul _ _ _).symm
  -- Differentiate `z ↦ ∫_{y ∈ K} g y • velKernel (z - y)` under the integral sign using
  -- `hasFDerivAt` / `contDiffOn_setIntegral`? Note `g` is bounded measurable (not necessarily continuous),
  -- so we use dominated convergence (`hasFDerivAt_integral_of_dominated_of_fderiv_le`) by induction on `n`,
  -- OR even simpler: write a direct `ContDiffOn` induction on `n` via `iteratedFDeriv`?
  -- Wait: `g` IS bounded and measurable! Let's check if `Torus/ParamIntegral.lean` needs continuity of `g`:
  -- Yes, `contDiffOn_setIntegral` assumes `ContinuousOn` in `(x, y)`.
  -- Instead, we can differentiate `z ↦ ∫_{y ∈ K} g y • velKernel (z - y)` cleanly using Mathlib's
  -- `hasFDerivAt_integral_of_dominated_of_fderiv_le` for ALL orders `n`!
  -- Let `I_n z := ∫ y in K, g y • iteratedFDeriv ℝ n velKernel (z - y)`.
  -- Wait: for `n = 0`, `I_0 z` is `Vdiff z` (up to `continuousMultilinearCurryFin0`)!
  -- Even simpler: prove directly by induction on `n` that `I_n` has `fderiv` equal to `I_{n+1}`!
  set s := ball (0 : ℝ × ℝ) (R_in / 4)
  have hs_open : IsOpen s := isOpen_ball
  have hopen := isOpen_annulus (R_in / 8)
  have hk_sm : ContDiffOn ℝ ∞ velKernel (annulus (R_in / 8)) :=
    velKernel_contDiffOn.mono (annulus_subset_offLattice (r := R_in / 8) (by positivity))
  have hmaps : ∀ z ∈ s, ∀ y ∈ K, z - y ∈ annulus (R_in / 8) := by
    intro z hz y hy
    have hz' : ‖z‖ < R_in / 4 := by simpa [s, mem_ball_zero_iff] using hz
    have hy1 : ‖y‖ ≤ π := norm_le_pi_of_mem_cell hy.1
    have hy2 : R_in / 2 ≤ ‖y‖ := by simpa [K, mem_ball_zero_iff] using hy.2
    rw [annulus, mem_ofPred_eq]
    have hlo : R_in / 8 < ‖z - y‖ := by
      have htri := norm_sub_norm_le y z; rw [norm_sub_rev] at htri; linarith
    have hhi : ‖z - y‖ < 2 * π := (norm_sub_le z y).trans_lt (by linarith [pi_gt_three])
    exact ⟨hlo, hhi⟩
  -- Bound on `|g y|` on `K`
  obtain ⟨Bp, hBp⟩ := hK_comp.exists_bound_of_continuousOn hP_sm.continuous.continuousOn
  have hg_bd : ∀ y ∈ K, |g y| ≤ max Bp 0 := fun y hy =>
    (hg_abs_le y).trans ((by simpa [Real.norm_eq_abs] using hBp y hy : |P y| ≤ Bp).trans
      (le_max_left _ _))
  -- Prove by induction on `n` that `Vdiff` is `ContDiffOn ℝ n` on `s` AND its `n`-th derivative
  -- equals `∫ y in K, g y • iteratedFDeriv ℝ n velKernel (z - y)`.
  have hrec : ∀ n : ℕ, ContDiffOn ℝ n Vdiff s ∧ ∀ z ∈ s,
      iteratedFDeriv ℝ n Vdiff z = ∫ y in K, g y • iteratedFDeriv ℝ n velKernel (z - y) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, fun z hz => ?_⟩
      · rw [Nat.cast_zero, contDiffOn_zero]
        refine ContinuousOn.congr (f := fun z => ∫ y in K, g y • velKernel (z - y)) ?_ hcongr
        intro z hz
        have hk_cont : ContinuousOn velKernel (annulus (R_in / 8)) := hk_sm.continuousOn
        have hδ : ∃ δ > 0, closedBall z δ ⊆ s := by
          obtain ⟨δ, hδpos, hsub⟩ := Metric.isOpen_iff.1 hs_open z hz
          exact ⟨δ / 2, by positivity, closedBall_subset_ball (by linarith) |>.trans hsub⟩
        obtain ⟨δ, hδpos, hδsub⟩ := hδ
        have hcomp_prod : IsCompact (closedBall z δ ×ˢ K) := (isCompact_closedBall z δ).prod hK_comp
        have hker_prod : ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) => velKernel (q.1 - q.2))
            (closedBall z δ ×ˢ K) :=
          hk_cont.comp (continuous_fst.sub continuous_snd).continuousOn
            fun q hq => hmaps q.1 (hδsub hq.1) q.2 hq.2
        obtain ⟨Bk, hBk⟩ := hcomp_prod.exists_bound_of_continuousOn hker_prod
        have hcontAt : ContinuousAt (fun w => ∫ y in K, g y • velKernel (w - y)) z := by
          refine MeasureTheory.continuousAt_of_dominated
            (F := fun w y => g y • velKernel (w - y))
            (bound := fun _ => max Bp 0 * max Bk 0) ?_ ?_
            ((continuousOn_const (c := max Bp 0 * max Bk 0)).integrableOn_compact hK_comp) ?_
          · filter_upwards [hs_open.mem_nhds hz] with w hw
            exact hg_meas.aestronglyMeasurable.smul
              ((hk_cont.comp (continuous_const.sub continuous_id).continuousOn
                fun y hy => hmaps w hw y hy).aestronglyMeasurable hK_meas)
          · filter_upwards [closedBall_mem_nhds z hδpos] with w hw
            refine (ae_restrict_mem hK_meas).mono fun y hy => ?_
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (hg_bd y hy)
              ((hBk (w, y) ⟨hw, hy⟩).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
          · refine (ae_restrict_mem hK_meas).mono fun y hy => ?_
            have h1 : ContinuousAt (velKernel ∘ fun w => w - y) z :=
              ContinuousAt.comp (f := fun w => w - y)
                (hk_cont.continuousAt (hopen.mem_nhds (hmaps z hz y hy)))
                (continuous_sub_right y).continuousAt
            exact ContinuousAt.const_smul h1 (g y)
        exact hcontAt.continuousWithinAt
      · apply ContinuousMultilinearMap.ext
        intro m
        have heq := hcongr z hz
        rw [iteratedFDeriv_zero_apply, heq]
        have hint0 : Integrable (fun y => g y • iteratedFDeriv ℝ 0 velKernel (z - y)) (volume.restrict K) := by
          have hk0 : ContinuousOn (iteratedFDeriv ℝ 0 velKernel) (annulus (R_in / 8)) :=
            (hk_sm.continuousOn_iteratedFDerivWithin (mod_cast le_top) hopen.uniqueDiffOn).congr
              fun w hw => (iteratedFDerivWithin_of_isOpen 0 hopen hw).symm
          obtain ⟨Bk, hBk⟩ := hK_comp.exists_bound_of_continuousOn
            (hk0.comp (continuous_const.sub continuous_id).continuousOn fun y hy => hmaps z hz y hy)
          exact Integrable.mono'
            ((continuousOn_const (c := max Bp 0 * max Bk 0)).integrableOn_compact hK_comp)
            (hg_meas.aestronglyMeasurable.smul
              ((hk0.comp (continuous_const.sub continuous_id).continuousOn
                fun y hy => hmaps z hz y hy).aestronglyMeasurable hK_meas))
            ((ae_restrict_mem hK_meas).mono fun y hy => by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul (hg_bd y hy) ((hBk y hy).trans (le_max_left _ _))
                (norm_nonneg _) (le_max_right _ _))
        have heval := ContinuousLinearMap.integral_comp_comm
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) (ℝ × ℝ) m) hint0
        simpa [ContinuousMultilinearMap.apply_apply, iteratedFDeriv_zero_apply] using heval
    | succ m ih =>
      have hkm : ContinuousOn (iteratedFDeriv ℝ m velKernel) (annulus (R_in / 8)) :=
        (hk_sm.continuousOn_iteratedFDerivWithin (mod_cast le_top) hopen.uniqueDiffOn).congr
          fun w hw => (iteratedFDerivWithin_of_isOpen m hopen hw).symm
      have hkm1 : ContinuousOn (iteratedFDeriv ℝ (m + 1) velKernel) (annulus (R_in / 8)) :=
        (hk_sm.continuousOn_iteratedFDerivWithin (mod_cast le_top) hopen.uniqueDiffOn).congr
          fun w hw => (iteratedFDerivWithin_of_isOpen (m + 1) hopen hw).symm
      have hcd_iter_m : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ m velKernel) (annulus (R_in / 8)) :=
        fun w hw => ((hk_sm.contDiffAt (hopen.mem_nhds hw)).iteratedFDeriv_right (i := m) (m := ∞)
          (by simp)).contDiffWithinAt
      have hfd_eq_curry : ∀ w, fderiv ℝ (iteratedFDeriv ℝ m velKernel) w =
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℝ × ℝ) (ℝ × ℝ))
            (iteratedFDeriv ℝ (m + 1) velKernel w) := fun w => by
        rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
      have hfd_norm_eq : ∀ w, ‖fderiv ℝ (iteratedFDeriv ℝ m velKernel) w‖ =
          ‖iteratedFDeriv ℝ (m + 1) velKernel w‖ := fun w => by
        rw [hfd_eq_curry, LinearIsometryEquiv.norm_map]
      have hfd_cont : ContinuousOn (fderiv ℝ (iteratedFDeriv ℝ m velKernel)) (annulus (R_in / 8)) := by
        have hc : ContinuousOn
            ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℝ × ℝ) (ℝ × ℝ)) ∘
              iteratedFDeriv ℝ (m + 1) velKernel) (annulus (R_in / 8)) :=
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℝ × ℝ) (ℝ × ℝ)).continuous.comp_continuousOn
            hkm1
        exact hc.congr fun w _ => hfd_eq_curry w
      let F' : (ℝ × ℝ) → (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ × ℝ) (ℝ × ℝ)) :=
        fun w y => g y • fderiv ℝ (iteratedFDeriv ℝ m velKernel) (w - y)
      have hF'_eq : ∀ w ∈ s, ∀ y ∈ K,
          HasFDerivAt (fun u => g y • iteratedFDeriv ℝ m velKernel (u - y)) (F' w y) w := by
        intro w hw y hy
        have hfd : HasFDerivAt (iteratedFDeriv ℝ m velKernel)
            (fderiv ℝ (iteratedFDeriv ℝ m velKernel) (w - y)) (w - y) :=
          ((hcd_iter_m.contDiffAt (hopen.mem_nhds (hmaps w hw y hy))).differentiableAt (by simp)).hasFDerivAt
        have hcomp := hfd.comp w ((hasFDerivAt_id w).sub_const y)
        have hsm := hcomp.const_smul (g y)
        have heq_f : (fun u => g y • iteratedFDeriv ℝ m velKernel (u - y)) =
            fun u => g y • ((iteratedFDeriv ℝ m velKernel) ∘ fun v => v - y) u := rfl
        rw [heq_f]
        have hcomp_id : (fderiv ℝ (iteratedFDeriv ℝ m velKernel) (w - y)).comp (ContinuousLinearMap.id ℝ (ℝ × ℝ)) =
            fderiv ℝ (iteratedFDeriv ℝ m velKernel) (w - y) := ContinuousLinearMap.comp_id _
        rwa [hcomp_id] at hsm
      have hfd_int : ∀ z ∈ s, HasFDerivAt (iteratedFDeriv ℝ m Vdiff)
          (∫ y in K, F' z y) z := by
        intro z hz
        obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.1 hs_open z hz
        have hεpos : 0 < δ / 2 := by positivity
        have hcb_sub : closedBall z (δ / 2) ⊆ s := (closedBall_subset_ball (by linarith)).trans hδsub
        have hcomp_prod : IsCompact (closedBall z (δ / 2) ×ˢ K) :=
          (isCompact_closedBall z (δ / 2)).prod hK_comp
        obtain ⟨Bk1, hBk1⟩ := hcomp_prod.exists_bound_of_continuousOn
          (hkm1.comp
            ((continuous_fst.sub continuous_snd).continuousOn (s := closedBall z (δ / 2) ×ˢ K))
            fun q hq => hmaps q.1 (hcb_sub hq.1) q.2 hq.2)
        have hhas := hasFDerivAt_integral_of_dominated_of_fderiv_le
          (μ := volume.restrict K)
          (F := fun w y => g y • iteratedFDeriv ℝ m velKernel (w - y))
          (F' := F') (x₀ := z) (s := ball z (δ / 2)) (bound := fun _ => max Bp 0 * max Bk1 0)
          (ball_mem_nhds z hεpos) ?_ ?_ ?_ ?_
          ((continuousOn_const (c := max Bp 0 * max Bk1 0)).integrableOn_compact hK_comp) ?_
        · have hev : iteratedFDeriv ℝ m Vdiff =ᶠ[𝓝 z]
              fun w => ∫ y in K, g y • iteratedFDeriv ℝ m velKernel (w - y) := by
            filter_upwards [hs_open.mem_nhds hz] with w hw using ih.2 w hw
          exact hhas.congr_of_eventuallyEq hev
        · filter_upwards [hs_open.mem_nhds hz] with w hw
          exact hg_meas.aestronglyMeasurable.smul
            ((hkm.comp (continuous_const.sub continuous_id).continuousOn
              fun y hy => hmaps w hw y hy).aestronglyMeasurable hK_meas)
        · obtain ⟨Bk0, hBk0⟩ := hK_comp.exists_bound_of_continuousOn
            (hkm.comp (continuous_const.sub continuous_id).continuousOn fun y hy => hmaps z hz y hy)
          refine Integrable.mono'
            ((continuousOn_const (c := max Bp 0 * max Bk0 0)).integrableOn_compact hK_comp)
            (hg_meas.aestronglyMeasurable.smul
              ((hkm.comp (continuous_const.sub continuous_id).continuousOn
                fun y hy => hmaps z hz y hy).aestronglyMeasurable hK_meas))
            ((ae_restrict_mem hK_meas).mono fun y hy => by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul (hg_bd y hy) ((hBk0 y hy).trans (le_max_left _ _))
                (norm_nonneg _) (le_max_right _ _))
        · have h_aesm : AEStronglyMeasurable
              (fun y => g y • iteratedFDeriv ℝ (m + 1) velKernel (z - y)) (volume.restrict K) :=
            hg_meas.aestronglyMeasurable.smul
              ((hkm1.comp ((continuous_const.sub continuous_id).continuousOn (s := K))
                fun y hy => hmaps z hz y hy).aestronglyMeasurable hK_meas)
          have hcomp := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℝ × ℝ)
            (ℝ × ℝ)).continuous.comp_aestronglyMeasurable h_aesm
          exact hcomp.congr (ae_of_all _ fun y => by
            simp only [LinearIsometryEquiv.map_smul, F', hfd_eq_curry])
        · refine (ae_restrict_mem hK_meas).mono fun y hy w hw => ?_
          rw [norm_smul, Real.norm_eq_abs, hfd_norm_eq]
          exact mul_le_mul (hg_bd y hy)
            ((hBk1 (w, y) ⟨ball_subset_closedBall hw, hy⟩).trans (le_max_left _ _))
            (norm_nonneg _) (le_max_right _ _)
        · refine (ae_restrict_mem hK_meas).mono fun y hy w hw =>
            hF'_eq w (hcb_sub (ball_subset_closedBall hw)) y hy
      have heq_m1 : ∀ z ∈ s, iteratedFDeriv ℝ (m + 1) Vdiff z =
          ∫ y in K, g y • iteratedFDeriv ℝ (m + 1) velKernel (z - y) := by
        intro z hz
        rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, (hfd_int z hz).fderiv]
        have hkm1_K : ContinuousOn (fun y => iteratedFDeriv ℝ (m + 1) velKernel (z - y)) K :=
          hkm1.comp ((continuous_const.sub continuous_id).continuousOn (s := K))
            fun y hy => hmaps z hz y hy
        obtain ⟨Bk1, hBk1⟩ := hK_comp.exists_bound_of_continuousOn hkm1_K
        have hint_m1 : IntegrableOn (fun y => g y • iteratedFDeriv ℝ (m + 1) velKernel (z - y)) K :=
          Integrable.mono'
            ((continuousOn_const (c := max Bp 0 * max Bk1 0)).integrableOn_compact hK_comp)
            (hg_meas.aestronglyMeasurable.smul (hkm1_K.aestronglyMeasurable hK_meas))
            ((ae_restrict_mem hK_meas).mono fun y hy => by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul (hg_bd y hy) ((hBk1 y hy).trans (le_max_left _ _))
                (norm_nonneg _) (le_max_right _ _))
        have hF'_aesm : AEStronglyMeasurable (F' z) (volume.restrict K) := by
          have hcomp := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℝ × ℝ)
            (ℝ × ℝ)).continuous.comp_aestronglyMeasurable hint_m1.aestronglyMeasurable
          exact hcomp.congr (ae_of_all _ fun y => by
            simp only [LinearIsometryEquiv.map_smul, F', hfd_eq_curry])
        have hF'_int : Integrable (F' z) (volume.restrict K) := by
          refine ⟨hF'_aesm, ?_⟩
          show ∫⁻ y in K, ‖F' z y‖ₑ < ⊤
          have heq_enorm : (fun y => ‖F' z y‖ₑ) =
              fun y => ‖g y • iteratedFDeriv ℝ (m + 1) velKernel (z - y)‖ₑ := by
            funext y
            rw [← ofReal_norm, ← ofReal_norm]
            simp only [F', norm_smul, hfd_norm_eq]
          rw [heq_enorm]
          exact hint_m1.2
        apply ContinuousMultilinearMap.ext
        intro v
        have h1 : ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℝ × ℝ)
            (ℝ × ℝ)).symm (∫ y in K, F' z y)) v = ((∫ y in K, F' z y) (v 0)) (Fin.tail v) := rfl
        rw [h1, ContinuousLinearMap.integral_apply hF'_int,
          ContinuousMultilinearMap.integral_apply (hF'_int.apply_continuousLinearMap _),
          ContinuousMultilinearMap.integral_apply hint_m1]
        refine setIntegral_congr_fun hK_meas fun y _ => ?_
        simp only [F', hfd_eq_curry, smul_apply]
        rfl
      have hcont_m1 : ContinuousOn (iteratedFDeriv ℝ (m + 1) Vdiff) s := by
        intro z hz
        obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.1 hs_open z hz
        have hεpos : 0 < δ / 2 := by positivity
        have hcb_sub : closedBall z (δ / 2) ⊆ s := (closedBall_subset_ball (by linarith)).trans hδsub
        have hcomp_prod : IsCompact (closedBall z (δ / 2) ×ˢ K) :=
          (isCompact_closedBall z (δ / 2)).prod hK_comp
        obtain ⟨Bk2, hBk2⟩ := hcomp_prod.exists_bound_of_continuousOn
          (hkm1.comp (continuous_fst.sub continuous_snd).continuousOn
            fun q hq => hmaps q.1 (hcb_sub hq.1) q.2 hq.2)
        have hcontAt : ContinuousAt
            (fun w => ∫ y in K, g y • iteratedFDeriv ℝ (m + 1) velKernel (w - y)) z := by
          refine MeasureTheory.continuousAt_of_dominated
            (F := fun w y => g y • iteratedFDeriv ℝ (m + 1) velKernel (w - y))
            (bound := fun _ => max Bp 0 * max Bk2 0) ?_ ?_
            ((continuousOn_const (c := max Bp 0 * max Bk2 0)).integrableOn_compact hK_comp) ?_
          · filter_upwards [hs_open.mem_nhds hz] with w hw
            exact hg_meas.aestronglyMeasurable.smul
              ((hkm1.comp (continuous_const.sub continuous_id).continuousOn
                fun y hy => hmaps w hw y hy).aestronglyMeasurable hK_meas)
          · filter_upwards [closedBall_mem_nhds z hεpos] with w hw
            refine (ae_restrict_mem hK_meas).mono fun y hy => ?_
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (hg_bd y hy)
              ((hBk2 (w, y) ⟨hw, hy⟩).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
          · refine (ae_restrict_mem hK_meas).mono fun y hy => ?_
            have h1 : ContinuousAt (iteratedFDeriv ℝ (m + 1) velKernel ∘ fun w => w - y) z :=
              ContinuousAt.comp (f := fun w => w - y)
                (hkm1.continuousAt (hopen.mem_nhds (hmaps z hz y hy)))
                (continuous_sub_right y).continuousAt
            exact ContinuousAt.const_smul h1 (g y)
        have hev : iteratedFDeriv ℝ (m + 1) Vdiff =ᶠ[𝓝 z]
            fun w => ∫ y in K, g y • iteratedFDeriv ℝ (m + 1) velKernel (w - y) := by
          filter_upwards [hs_open.mem_nhds hz] with w hw using heq_m1 w hw
        exact (hcontAt.congr hev.symm).continuousWithinAt
      have hcd_m1 : ContDiffOn ℝ (m + 1) Vdiff s := by
        have hsu : UniqueDiffOn ℝ s := hs_open.uniqueDiffOn
        have ih_ch := (contDiffOn_iff_continuousOn_differentiableOn hsu).1 ih.1
        refine contDiffOn_of_continuousOn_differentiableOn (n := (m + 1 : ℕ∞))
          (fun k hk => ?_) (fun k hk => ?_)
        · have hk' : k ≤ m + 1 := by exact_mod_cast hk
          rcases lt_or_eq_of_le hk' with hlt | hk_eq
          · exact ih_ch.1 k (by exact_mod_cast Nat.lt_succ_iff.1 hlt)
          · rw [hk_eq]
            exact hcont_m1.congr fun w hw => iteratedFDerivWithin_of_isOpen (m + 1) hs_open hw
        · have hk' : k < m + 1 := by exact_mod_cast hk
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hk') with hlt | hk_eq
          · exact ih_ch.2 k (by exact_mod_cast hlt)
          · rw [hk_eq]
            intro z hz
            have hdiff := (hfd_int z hz).differentiableAt.differentiableWithinAt (s := s)
            exact hdiff.congr (fun w hw => iteratedFDerivWithin_of_isOpen m hs_open hw)
              (iteratedFDerivWithin_of_isOpen m hs_open hz)
      exact ⟨hcd_m1, heq_m1⟩
  refine ⟨(contDiffOn_infty.2 fun n => (hrec n).1).mono (ball_subset_ball (by linarith)), fun n z hz => ?_⟩
  have hz4 : z ∈ s := ball_subset_ball (by linarith) hz
  rw [(hrec n).2 z hz4]
  have h1 := norm_integral_le_integral_norm
    (f := fun y => g y • iteratedFDeriv ℝ n velKernel (z - y)) (μ := volume.restrict K)
  have hkm : ContinuousOn (iteratedFDeriv ℝ n velKernel) (annulus (R_in / 8)) :=
    (hk_sm.continuousOn_iteratedFDerivWithin (mod_cast le_top) hopen.uniqueDiffOn).congr
      fun w hw => (iteratedFDerivWithin_of_isOpen n hopen hw).symm
  obtain ⟨Bk, hBk⟩ := hK_comp.exists_bound_of_continuousOn
    (hkm.comp (continuous_const.sub continuous_id).continuousOn fun y hy => hmaps z hz4 y hy)
  have hint_lhs : IntegrableOn (fun y => ‖g y • iteratedFDeriv ℝ n velKernel (z - y)‖) K :=
    Integrable.mono'
      ((continuousOn_const (c := max Bp 0 * max Bk 0)).integrableOn_compact hK_comp)
      (hg_meas.aestronglyMeasurable.smul
        ((hkm.comp (continuous_const.sub continuous_id).continuousOn
          fun y hy => hmaps z hz4 y hy).aestronglyMeasurable hK_meas)).norm
      ((ae_restrict_mem hK_meas).mono fun y hy => by
        rw [norm_norm, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hg_bd y hy) ((hBk y hy).trans (le_max_left _ _))
          (norm_nonneg _) (le_max_right _ _))
  have hint_g : IntegrableOn (fun y => |g y|) K :=
    Integrable.mono'
      ((continuousOn_const (c := max Bp 0)).integrableOn_compact hK_comp)
      hg_meas.abs.aestronglyMeasurable
      ((ae_restrict_mem hK_meas).mono fun y hy => by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hg_bd y hy)
  have hpt : ∀ y ∈ K, ‖g y • iteratedFDeriv ℝ n velKernel (z - y)‖ ≤
      ((2 * Ck) ^ (n + 2) * (n.factorial : ℝ) / R_in ^ (n + 2)) * |g y| := by
    intro y hy
    rw [norm_smul, Real.norm_eq_abs]
    have hkb' := hkb n (r := R_in / 2) (x := z) (by positivity) (by linarith)
      (by rw [mem_ball_zero_iff] at hz ⊢; linarith) hy
    have hy_norm : R_in / 2 ≤ ‖y‖ := by simpa [K, mem_ball_zero_iff] using hy.2
    have hy_el : R_in / 2 ≤ elen y := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hy_norm
      exact hy_norm.trans (max_le (Real.abs_le_sqrt (by nlinarith [sq_nonneg y.2]))
        (Real.abs_le_sqrt (by nlinarith [sq_nonneg y.1])))
    have hdiv : Ck ^ (n + 2) * (n.factorial : ℝ) / elen y ^ (n + 2) ≤
        (2 * Ck) ^ (n + 2) * (n.factorial : ℝ) / R_in ^ (n + 2) := by
      have h1' : Ck ^ (n + 2) * (n.factorial : ℝ) / elen y ^ (n + 2) ≤
          Ck ^ (n + 2) * (n.factorial : ℝ) / (R_in / 2) ^ (n + 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hy_el _)
      refine h1'.trans_eq ?_
      rw [div_pow, div_div_eq_mul_div, mul_pow]; ring
    calc |g y| * ‖iteratedFDeriv ℝ n velKernel (z - y)‖
        ≤ |g y| * ((2 * Ck) ^ (n + 2) * (n.factorial : ℝ) / R_in ^ (n + 2)) :=
          mul_le_mul_of_nonneg_left (hkb'.trans hdiv) (abs_nonneg _)
      _ = ((2 * Ck) ^ (n + 2) * (n.factorial : ℝ) / R_in ^ (n + 2)) * |g y| := mul_comm _ _
  refine h1.trans ?_
  have hmono := setIntegral_mono_on hint_lhs (hint_g.const_mul _) hK_meas hpt
  rw [integral_const_mul] at hmono
  refine hmono.trans ?_
  -- `∫_{y ∈ K} |g y| ≤ ∫_{y ∈ disk r_old} |P y|` since `g = 0` outside `disk r_old`
  have hsub_disk : disk r_old ⊆ cell := fun y hy => by
    have h1' : elen y < r_old := hy
    have hx1 : |y.1| ≤ π :=
      ((Real.abs_le_sqrt (by nlinarith [sq_nonneg y.2])).trans h1'.le).trans
        (hrold1.trans (by linarith [pi_gt_three]))
    have hx2 : |y.2| ≤ π :=
      ((Real.abs_le_sqrt (by nlinarith [sq_nonneg y.1])).trans h1'.le).trans
        (hrold1.trans (by linarith [pi_gt_three]))
    exact ⟨abs_le.1 hx1, abs_le.1 hx2⟩
  have hP_int_cell : IntegrableOn (fun y => |P y|) cell :=
    hP_sm.continuous.abs.continuousOn.integrableOn_compact isCompact_cell
  have hg_int_cell : IntegrableOn (fun y => |g y|) cell :=
    Integrable.mono' hP_int_cell hg_meas.abs.aestronglyMeasurable
      (ae_of_all _ fun y => by
        simp only [Real.norm_of_nonneg (abs_nonneg _)]
        exact hg_abs_le y)
  have hint_g_le : ∫ y in K, |g y| ≤ ∫ y in disk r_old, |P y| := by
    have hstep1 : ∫ y in K, |g y| ≤ ∫ y in cell, |g y| :=
      setIntegral_mono_set hg_int_cell (ae_of_all _ fun _ => abs_nonneg _)
        (Eventually.of_forall sdiff_subset)
    have hstep2 : ∫ y in cell, |g y| = ∫ y in disk r_old, |g y| := by
      rw [← integral_indicator measurableSet_cell, ← integral_indicator (measurableSet_disk _)]
      congr 1; funext y
      by_cases hd : y ∈ disk r_old
      · simp [indicator_of_mem hd, indicator_of_mem (hsub_disk hd)]
      · by_cases hc : y ∈ cell
        · simp [indicator_of_notMem hd, indicator_of_mem hc, hg_zero_out y hc hd]
        · simp [indicator_of_notMem hd, indicator_of_notMem hc]
    have hstep3 : ∫ y in disk r_old, |g y| ≤ ∫ y in disk r_old, |P y| :=
      setIntegral_mono_on (hg_int_cell.mono_set hsub_disk) (hP_int_cell.mono_set hsub_disk)
        (measurableSet_disk _) fun y _ => hg_abs_le y
    linarith
  exact mul_le_mul_of_nonneg_left hint_g_le (by positivity)

end OldFarSub

/-! ### 5. Chart rescaling and oddness helpers -/

/-- Norm of `mulP (Frame.O F t)` and `mulP (Frame.O F t).transpose` is `≤ 2` (in sup-norm). -/
lemma norm_mulP_O_le {F : ℝ → Mat2} {t : ℝ} (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) (v : ℝ × ℝ) :
    ‖mulP (Frame.O F t) v‖ ≤ 2 * ‖v‖ := by
  have he := elen_mulP_O hpos v
  have h1 : ‖mulP (Frame.O F t) v‖ ≤ elen (mulP (Frame.O F t) v) := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (Real.abs_le_sqrt (by nlinarith [sq_nonneg (mulP (Frame.O F t) v).2]))
      (Real.abs_le_sqrt (by nlinarith [sq_nonneg (mulP (Frame.O F t) v).1]))
  have h2 : elen v ≤ 2 * ‖v‖ := by
    have h1' : |v.1| ≤ ‖v‖ := by rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_left _ _
    have h2' : |v.2| ≤ ‖v‖ := by rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_right _ _
    show √(v.1 ^ 2 + v.2 ^ 2) ≤ 2 * ‖v‖
    rw [Real.sqrt_le_left (by positivity)]
    have s1 : v.1 ^ 2 ≤ ‖v‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1' 2
    have s2 : v.2 ^ 2 ≤ ‖v‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2' 2
    nlinarith
  linarith

lemma norm_mulP_Ot_le {F : ℝ → Mat2} {t : ℝ} (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) (v : ℝ × ℝ) :
    ‖mulP (Frame.O F t).transpose v‖ ≤ 2 * ‖v‖ := by
  have he : elen (mulP (Frame.O F t).transpose v) = elen v := by
    have hmul := elen_mulP_O hpos (mulP (Frame.O F t).transpose v)
    have hid : mulP (Frame.O F t) (mulP (Frame.O F t).transpose v) = v := by
      have hOOt : Frame.O F t * (Frame.O F t).transpose = 1 := by
        have hesq := Frame.e_sq hpos
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Frame.O, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
      have hlin : ∀ A B : Mat2, mulP A (mulP B v) = mulP (A * B) v := fun A B => by
        ext <;> simp [mulP, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      rw [hlin, hOOt]; ext <;> simp [mulP]
    rw [hid] at hmul
    exact hmul.symm
  have h1 : ‖mulP (Frame.O F t).transpose v‖ ≤ elen (mulP (Frame.O F t).transpose v) := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (Real.abs_le_sqrt (by nlinarith [sq_nonneg (mulP (Frame.O F t).transpose v).2]))
      (Real.abs_le_sqrt (by nlinarith [sq_nonneg (mulP (Frame.O F t).transpose v).1]))
  have h2 : elen v ≤ 2 * ‖v‖ := by
    have h1' : |v.1| ≤ ‖v‖ := by rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_left _ _
    have h2' : |v.2| ≤ ‖v‖ := by rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_right _ _
    show √(v.1 ^ 2 + v.2 ^ 2) ≤ 2 * ‖v‖
    rw [Real.sqrt_le_left (by positivity)]
    have s1 : v.1 ^ 2 ≤ ‖v‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1' 2
    have s2 : v.2 ^ 2 ≤ ‖v‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2' 2
    nlinarith
  linarith

/-- Derivative bound for `p ↦ δ⁻¹ • lv.frameV F t g p = δ⁻¹ • Oᵗ (g (δ O p))` on `sqr ρ`,
when `g` is smooth on an open ball containing `chart '' sqr ρ`. -/
lemma iteratedFDerivWithin_frameV_comp_chart (lv : Level) (F : ℝ → Mat2) (t : ℝ)
    (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2)
    {ρ R : ℝ} (hρ : 0 < ρ) (hδ : 0 < lv.delta F t)
    {g : ℝ × ℝ → ℝ × ℝ} (hg : ContDiffOn ℝ ∞ g (ball (0 : ℝ × ℝ) R))
    (hmaps : MapsTo (lv.chart F t) (sqr ρ) (ball (0 : ℝ × ℝ) R)) :
    let h : ℝ × ℝ → ℝ × ℝ := fun p => (lv.delta F t)⁻¹ • lv.frameV F t g p
    ContDiffOn ℝ ∞ h (sqr ρ) ∧
    ∀ (n : ℕ) (p : ℝ × ℝ), p ∈ sqr ρ →
      ‖iteratedFDerivWithin ℝ n h (sqr ρ) p‖ ≤
        2 ^ (n + 1) * lv.delta F t ^ n / lv.delta F t *
          ‖iteratedFDeriv ℝ n g (lv.chart F t p)‖ := by
  intro h
  set Lout : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (lv.delta F t)⁻¹ • (mulP_linear (Frame.O F t).transpose).choose
  set Lin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := chartCLM lv F t
  have hfun : h = fun p => Lout (g (Lin p)) := by
    funext p
    have hsp := (mulP_linear (Frame.O F t).transpose).choose_spec (g (lv.chart F t p))
    simp only [h, Lout, Lin, Level.frameV, smul_apply, chartCLM_apply]
    rw [hsp]
  have hU_open : IsOpen (Lin ⁻¹' ball (0 : ℝ × ℝ) R) := isOpen_ball.preimage Lin.continuous
  have hsqr_sub : sqr ρ ⊆ Lin ⁻¹' ball (0 : ℝ × ℝ) R := fun p hp => by
    change Lin p ∈ ball (0 : ℝ × ℝ) R
    rw [chartCLM_apply]; exact hmaps hp
  have hgLin : ContDiffOn ℝ ∞ (g ∘ Lin) (Lin ⁻¹' ball (0 : ℝ × ℝ) R) :=
    hg.comp_continuousLinearMap Lin
  have hh_open : ContDiffOn ℝ ∞ h (Lin ⁻¹' ball (0 : ℝ × ℝ) R) := by
    rw [hfun]; exact Lout.contDiff.comp_contDiffOn hgLin
  have huniq_sqr : UniqueDiffOn ℝ (sqr ρ) := by
    have hsqr_eq : sqr ρ = Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ := by
      ext ⟨x, y⟩; simp [sqr, abs_le]; tauto
    rw [hsqr_eq]
    exact (uniqueDiffOn_Icc (show -ρ < ρ by linarith)).prod (uniqueDiffOn_Icc (show -ρ < ρ by linarith))
  refine ⟨hh_open.mono hsqr_sub, fun n p hp => ?_⟩
  have hpU : p ∈ Lin ⁻¹' ball (0 : ℝ × ℝ) R := hsqr_sub hp
  have hwithin_eq : ∀ (k : ℕ) (q : ℝ × ℝ), q ∈ sqr ρ →
      iteratedFDerivWithin ℝ k h (sqr ρ) q = iteratedFDeriv ℝ k h q := by
    intro k
    induction k with
    | zero =>
      intro q _
      apply ContinuousMultilinearMap.ext; intro m; simp
    | succ k ih =>
      intro q hq
      rw [iteratedFDerivWithin_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left,
        Function.comp_apply, Function.comp_apply]
      congr 1
      have hcd_k : DifferentiableAt ℝ (iteratedFDeriv ℝ k h) q := by
        have hlt : (k : WithTop ℕ∞) < ∞ := by
          exact_mod_cast ENat.natCast_lt_top k
        have hdiff_w := (hh_open.differentiableOn_iteratedFDerivWithin (m := k) hlt
          hU_open.uniqueDiffOn q (hsqr_sub hq)).differentiableAt (hU_open.mem_nhds (hsqr_sub hq))
        have hev : iteratedFDerivWithin ℝ k h (Lin ⁻¹' ball (0 : ℝ × ℝ) R) =ᶠ[𝓝 q]
            iteratedFDeriv ℝ k h := by
          filter_upwards [hU_open.mem_nhds (hsqr_sub hq)] with w hw using
            iteratedFDerivWithin_of_isOpen k hU_open hw
        exact hdiff_w.congr_of_eventuallyEq hev.symm
      have hcongr' : fderivWithin ℝ (iteratedFDerivWithin ℝ k h (sqr ρ)) (sqr ρ) q =
          fderivWithin ℝ (iteratedFDeriv ℝ k h) (sqr ρ) q :=
        fderivWithin_congr (fun w hw => ih w hw) (ih q hq)
      rw [hcongr', hcd_k.hasFDerivAt.hasFDerivWithinAt.fderivWithin (huniq_sqr q hq)]
  rw [hwithin_eq n p hp]
  have hLin_mem : Lin p ∈ ball (0 : ℝ × ℝ) R := by rw [chartCLM_apply]; exact hmaps hp
  have hcomp_Lout : iteratedFDeriv ℝ n (Lout ∘ (g ∘ Lin)) p =
      Lout.compContinuousMultilinearMap (iteratedFDeriv ℝ n (g ∘ Lin) p) :=
    Lout.iteratedFDeriv_comp_left
      ((hgLin.contDiffAt (hU_open.mem_nhds hpU)).of_le (mod_cast le_top)) le_rfl
  have hcomp_Lin : iteratedFDeriv ℝ n (g ∘ Lin) p =
      (iteratedFDeriv ℝ n g (Lin p)).compContinuousLinearMap fun _ => Lin := by
    have h1 := Lin.iteratedFDerivWithin_comp_right hg isOpen_ball.uniqueDiffOn
      hU_open.uniqueDiffOn (x := p) hLin_mem (i := n) (mod_cast le_top)
    rwa [iteratedFDerivWithin_of_isOpen n hU_open hpU,
      iteratedFDerivWithin_of_isOpen n isOpen_ball hLin_mem] at h1
  have hLout_norm : ‖Lout‖ ≤ 2 / lv.delta F t := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hsp := (mulP_linear (Frame.O F t).transpose).choose_spec v
    simp only [Lout, smul_apply, hsp, norm_smul, norm_inv, Real.norm_of_nonneg hδ.le]
    have := norm_mulP_Ot_le hpos v
    calc (lv.delta F t)⁻¹ * ‖mulP (Frame.O F t).transpose v‖
        ≤ (lv.delta F t)⁻¹ * (2 * ‖v‖) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 2 / lv.delta F t * ‖v‖ := by ring
  have hLin_norm : ‖Lin‖ ≤ 2 * lv.delta F t := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [show Lin v = lv.delta F t • mulP (Frame.O F t) v by
      simp [Lin, chartCLM_apply, Level.chart]]
    rw [norm_smul, Real.norm_of_nonneg hδ.le]
    have := norm_mulP_O_le hpos v
    calc lv.delta F t * ‖mulP (Frame.O F t) v‖
        ≤ lv.delta F t * (2 * ‖v‖) := mul_le_mul_of_nonneg_left this hδ.le
      _ = 2 * lv.delta F t * ‖v‖ := by ring
  rw [hfun, show (fun p => Lout (g (Lin p))) = Lout ∘ (g ∘ Lin) from rfl, hcomp_Lout, hcomp_Lin]
  refine (Lout.norm_compContinuousMultilinearMap_le _).trans ?_
  refine (mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
    (norm_nonneg _)).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, chartCLM_apply]
  have h1 : ‖Lout‖ * (‖iteratedFDeriv ℝ n g (lv.chart F t p)‖ * ‖Lin‖ ^ n) ≤
      (2 / lv.delta F t) * (‖iteratedFDeriv ℝ n g (lv.chart F t p)‖ * (2 * lv.delta F t) ^ n) := by
    gcongr
  refine h1.trans_eq ?_
  rw [mul_pow, pow_succ]; ring

lemma velOf_odd_of_even {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic2 f)
    (heven : ∀ z, f (-z) = f z) (z : ℝ × ℝ) : velOf f (-z) = -velOf f z :=
  (velOf_spec hf hper).odd hf.continuous hper heven z

lemma velOf_zero_of_even {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic2 f)
    (heven : ∀ z, f (-z) = f z) : velOf f 0 = 0 := by
  have h := velOf_odd_of_even hf hper heven 0
  rw [neg_zero] at h
  have h1 : (velOf f 0).1 = -(velOf f 0).1 := congrArg Prod.fst h
  have h2 : (velOf f 0).2 = -(velOf f 0).2 := congrArg Prod.snd h
  ext
  · change (velOf f 0).1 = 0; linarith
  · change (velOf f 0).2 = 0; linarith

section OldFarOdd
attribute [local irreducible] Level.Dstar

lemma oldFar_odd_of_even (lv : Level) (F : ℝ → Mat2) (t : ℝ) {P : ℝ × ℝ → ℝ}
    (heven : ∀ z, P (-z) = P z) (z : ℝ × ℝ) :
    lv.oldFar F t P (-z) = -lv.oldFar F t P z := by
  unfold Level.oldFar
  have hcell_neg : Neg.neg ⁻¹' cell = cell := by
    ext ⟨x, y⟩
    simp only [mem_preimage, cell, mem_prod, mem_Icc, Prod.fst_neg, Prod.snd_neg]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hOm_neg : ∀ y, -y ∈ lv.OmegaPhys F t lv.Dstar ↔ y ∈ lv.OmegaPhys F t lv.Dstar := by
    intro y
    have hci : lv.chartInv F t (-y) = -lv.chartInv F t y := by
      ext <;> simp [Level.chartInv, mulP] <;> ring
    change lv.chartInv F t (-y) ∈ lv.OmegaXY F lv.Dstar t ↔
      lv.chartInv F t y ∈ lv.OmegaXY F lv.Dstar t
    rw [hci]
    simp only [Level.OmegaXY, mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg, abs_neg]
  have hmp := Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))
  have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
    (fun y => (lv.OmegaPhys F t lv.Dstar)ᶜ.indicator P y • velKernel (-z - y)) cell
  rw [hcell_neg] at h1
  rw [← h1, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_cell fun y _ => ?_
  have hind : (lv.OmegaPhys F t lv.Dstar)ᶜ.indicator P (-y) =
      (lv.OmegaPhys F t lv.Dstar)ᶜ.indicator P y := by
    by_cases hy : y ∈ lv.OmegaPhys F t lv.Dstar
    · have hny : -y ∈ lv.OmegaPhys F t lv.Dstar := (hOm_neg y).2 hy
      rw [indicator_of_notMem (show -y ∉ (lv.OmegaPhys F t lv.Dstar)ᶜ from not_not.2 hny),
        indicator_of_notMem (show y ∉ (lv.OmegaPhys F t lv.Dstar)ᶜ from not_not.2 hy)]
    · have hny : -y ∉ lv.OmegaPhys F t lv.Dstar := fun h => hy ((hOm_neg y).1 h)
      rw [indicator_of_mem (show -y ∈ (lv.OmegaPhys F t lv.Dstar)ᶜ from hny),
        indicator_of_mem (show y ∈ (lv.OmegaPhys F t lv.Dstar)ᶜ from hy), heven y]
  have hker : velKernel (-z - -y) = -velKernel (z - y) := by
    rw [show -z - -y = -(z - y) by abel, velKernel_odd]
  rw [hind, hker, smul_neg]

end OldFarOdd

lemma Kd_odd_of_even (ϱ : GevreyBump) {d : ℝ} {f : ℝ × ℝ → ℝ}
    (heven : ∀ p, f (-p) = f p) (p : ℝ × ℝ) :
    Kd ϱ d f (-p) = -Kd ϱ d f p := by
  have hGcut_even : ∀ w : ℝ × ℝ, Gcut ϱ d (-w) = Gcut ϱ d w := fun w => by
    simp only [Gcut, Prod.fst_neg, Prod.snd_neg, neg_div, ϱ.even, neg_sq]
  have hpot_even : ∀ q : ℝ × ℝ, nearPotential ϱ d f (-q) = nearPotential ϱ d f q := by
    intro q
    unfold nearPotential
    have hmp := Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))
    have h1 := hmp.integral_comp (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
      (fun z' => Gcut ϱ d (-q - z') * f z')
    rw [← h1]
    congr 1; funext z'
    rw [show -q - -z' = -(q - z') by abel, hGcut_even, heven]
  have hcomp_neg : nearPotential ϱ d f = fun q => nearPotential ϱ d f (-q) :=
    funext fun q => (hpot_even q).symm
  have hfd_neg : fderiv ℝ (nearPotential ϱ d f) (-p) =
      -(fderiv ℝ (nearPotential ϱ d f) p) := by
    by_cases hd : DifferentiableAt ℝ (nearPotential ϱ d f) (-p)
    · have h1 := (hd.hasFDerivAt.comp p (hasFDerivAt_id p).neg).fderiv
      have h2 : (nearPotential ϱ d f ∘ fun x => -x) = nearPotential ϱ d f := hcomp_neg.symm
      rw [h2, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id] at h1
      exact neg_eq_iff_eq_neg.1 h1.symm
    · have hnd : ¬ DifferentiableAt ℝ (nearPotential ϱ d f) p := by
        intro hdp
        have hdp' : DifferentiableAt ℝ (nearPotential ϱ d f) (-(-p)) := by simpa using hdp
        have hcomp := hdp'.comp (-p) (differentiableAt_id.neg)
        have heq : (nearPotential ϱ d f ∘ fun x => -x) = nearPotential ϱ d f := hcomp_neg.symm
        rw [heq] at hcomp
        exact hd hcomp
      rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd, neg_zero]
  simp only [Kd, hfd_neg, neg_apply, Prod.neg_mk, neg_neg]

end ChoiceAux

end SQG

