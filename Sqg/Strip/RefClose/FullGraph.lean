/-
`sqg.tex`, Section 13.1 (`s:finish`, lines 2376–2423): the exact solution `Z₊ = Z_b + Z_p + f`
on the long cylinder (`(e:fullgraph)`, `(e:fullbounds)`), and its continuous dependence on
the history (`full_graph_core`).

Assembles:
* `SQG.slow` (Lemma `l:slow`, Section 12),
* `SQG.pure_wave` (Section 11.4),
* `SQG.RefClose.psiField_props` and `psiField_tendsto` (`(e:smallfield)`, `Psi.lean`),
* `SQG.RefClose.ref_residual_full` (`(e:refresidual)`, `RefResidual.lean`),
* `SQG.RefClose.VelCont` (`graphVel_cut_sub_both_cm`, `graphVel_none_sub_both_cm`,
  `graphVel_cut_continuousOn_time`),
* `SQG.RefClose.exists_ApStrict` and `CmLe_of_HmLe` / `HmLe_of_CmLe_N` (`CmHm.lean`),
* `SQG.iteration_joined` (Sections 11.2–11.3).

Unpacked interface agreed for `Sqg/Strip/Finish.lean` (`full_graph`).
-/
import Sqg.Strip.Nonlinear
import Sqg.Strip.RefClose.VelCont
import Sqg.Strip.RefClose.Psi

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.RefClose

/-! ### 1. Restriction to `P.E`, `SlowOut.Good` monotonicity, and scale asymptotics -/

/-- Zero-extension outside `P.E`: agrees identically with `Z` on `univ ×ˢ P.E` while being
identically `0` (hence trivially measurable in time) for `q.2 ∉ P.E`. -/
def restrictE (P : Profile) (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  open Classical in
  if q.2 ∈ P.E then Z q else 0

lemma restrictE_eq_of_mem {P : Profile} {Z : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    restrictE P Z q = Z q := by
  classical simp [restrictE, hq]

lemma PerX_restrictE {P : Profile} {N : ℝ} {Z : ℝ × ℝ → ℝ} (hZ : PerX N Z) :
    PerX N (restrictE P Z) := by
  classical
  intro q
  dsimp only [restrictE]
  split_ifs
  · exact hZ q
  · rfl

lemma OddGraph_restrictE {P : Profile} {Z : ℝ × ℝ → ℝ} (hZ : OddGraph Z) :
    OddGraph (restrictE P Z) := by
  classical
  intro q
  have hmem : -q.2 ∈ P.E ↔ q.2 ∈ P.E := by
    simp [Profile.E]
  dsimp only [restrictE]
  rw [Prod.snd_neg]
  by_cases hq : q.2 ∈ P.E
  · have hnq : -q.2 ∈ P.E := hmem.mpr hq
    simp [hq, hnq, hZ q]
  · have hnq : -q.2 ∉ P.E := fun h => hq (hmem.mp h)
    simp [hq, hnq]

lemma graphScalar_restrictE (P : Profile) (Z : ℝ × ℝ → ℝ) :
    graphScalar P (restrictE P Z) = graphScalar P Z := by
  classical
  funext q
  unfold graphScalar
  have hset : {y | y ∈ P.E ∧ y + restrictE P Z (q.1, y) ≤ q.2} =
      {y | y ∈ P.E ∧ y + Z (q.1, y) ≤ q.2} := by
    ext y
    simp only [mem_ofPred_eq, and_congr_right_iff]
    intro hy
    rw [restrictE_eq_of_mem hy]
  have hex : (∃ y ∈ P.E, y + restrictE P Z (q.1, y) ≤ q.2) ↔
      (∃ y ∈ P.E, y + Z (q.1, y) ≤ q.2) := by
    constructor <;> rintro ⟨y, hy, hle⟩
    · exact ⟨y, hy, by rwa [restrictE_eq_of_mem hy] at hle⟩
    · exact ⟨y, hy, by rwa [restrictE_eq_of_mem hy]⟩
  by_cases h : ∃ y ∈ P.E, y + Z (q.1, y) ≤ q.2
  · simp [h, hex.mpr h, hset]
  · have h' : ¬ ∃ y ∈ P.E, y + restrictE P Z (q.1, y) ≤ q.2 := fun h1 => h (hex.mp h1)
    simp [h, h']

lemma physScalar_restrictE (P : Profile) (lam : ℝ) (Z : ℝ × ℝ → ℝ) :
    physScalar P lam (restrictE P Z) = physScalar P lam Z := by
  funext z; unfold physScalar; rw [graphScalar_restrictE]

lemma graphVel_restrictE (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (lam : ℝ)
    (Z : ℝ × ℝ → ℝ) {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    graphVel ϱ k P lam (restrictE P Z) q = graphVel ϱ k P lam Z q := by
  unfold graphVel
  rw [physScalar_restrictE, restrictE_eq_of_mem hq]

lemma graphF_restrictE (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (lam Bhat : ℝ)
    (Φ : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → ℝ) {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    graphF ϱ k P lam Bhat Φ (restrictE P Z) q = graphF ϱ k P lam Bhat Φ Z q := by
  unfold graphF graphRHS graphA graphC
  rw [physScalar_restrictE, restrictE_eq_of_mem hq]
  have hdx : (fun x => restrictE P Z (x, q.2)) = fun x => Z (x, q.2) := by
    funext x; exact restrictE_eq_of_mem hq
  rw [hdx]

/-- Monotonicity of `SlowOut.Good` in derivative order (`i ≤ m`) and power (`C₁ ≤ C₂`). -/
lemma slowOut_good_mono {ϱ : GevreyBump} {P : Profile} {lv : Level} {h : StripInput}
    {t0 : ℝ} {cf : Coeffs} {o : SlowOut} {i m : ℕ} {C₁ C₂ : ℝ}
    (hQ : 1 ≤ lv.Q) (hi : i ≤ m) (hC : C₁ ≤ C₂)
    (ho : o.Good ϱ P lv h t0 cf m C₁) :
    o.Good ϱ P lv h t0 cf i C₂ := by
  have hQD : lv.Q ^ C₁ / lv.D ^ (9 / 10 : ℝ) ≤ lv.Q ^ C₂ / lv.D ^ (9 / 10 : ℝ) :=
    div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hQ hC)
      (Real.rpow_nonneg (exp_pos _).le _)
  exact
    { N_eq := ho.N_eq
      Ve_smooth := ho.Ve_smooth
      Ve_cont := fun k hk => ho.Ve_cont k (hk.trans hi)
      Φ_smooth := ho.Φ_smooth
      Φ_cont := fun k hk => ho.Φ_cont k (hk.trans hi)
      earlyfield := fun t ht k hk p hp => ho.earlyfield t ht k (hk.trans hi) p hp
      latefield := fun t ht k hk p hp => ho.latefield t ht k (hk.trans hi) p hp
      Ve_bd := fun t ht => FieldCmLe_mono_C hQD (FieldCmLe_mono_m hi (ho.Ve_bd t ht))
      Φ_bd := fun s hs => FieldCmLe_mono_C hQD (FieldCmLe_mono_m hi (ho.Φ_bd s hs))
      Ze_init := ho.Ze_init
      Ze_c1 := ho.Ze_c1
      Ze_bd := fun t ht => ⟨(ho.Ze_bd t ht).1, CmLe_mono_C hQD (CmLe_mono_m hi (ho.Ze_bd t ht).2)⟩
      slowearly := fun t ht k hk p => ho.slowearly t ht k (hk.trans hi) p
      Zb_c1 := ho.Zb_c1
      Zb_bd := fun s hs => ⟨(ho.Zb_bd s hs).1, (ho.Zb_bd s hs).2.1,
        CmLe_mono_C hQD (CmLe_mono_m hi (ho.Zb_bd s hs).2.2)⟩
      slowlate := fun s hs => CmLe_mono_m hi (ho.slowlate s hs)
      slowmatch := fun k hk p hp => ho.slowmatch k (hk.trans hi) p hp }

/-- `W_*(s) ≤ exp((log Q)²)` for all `s ≤ 0`. -/
lemma Wstar_le_exp_logQ_sq_local (lv : Level) (lamf α₀ s : ℝ)
    (hα₀ : 0 ≤ α₀) (hL : 0 < lv.L) (hlamf : 0 < lamf) (hs : s ≤ 0) :
    lv.Wstar lamf α₀ s ≤ exp (log lv.Q ^ 2) := by
  have hh : 0 < lv.h lamf := div_pos hlamf (pow_pos hL 12)
  unfold Level.Wstar
  split_ifs with hse
  · exact (lv.omega_bounds lamf α₀ s hα₀ hL.le hh.le hse).2.trans (one_le_exp (sq_nonneg _))
  · unfold Level.Omega Level.se Level.S
    apply exp_le_exp.mpr
    have h1 : s - -(log lv.Q ^ 2 / lv.h lamf) ≤ log lv.Q ^ 2 / lv.h lamf := by linarith
    calc lv.h lamf * (s - -(log lv.Q ^ 2 / lv.h lamf))
        ≤ lv.h lamf * (log lv.Q ^ 2 / lv.h lamf) := mul_le_mul_of_nonneg_left h1 hh.le
      _ = log lv.Q ^ 2 := mul_div_cancel₀ _ hh.ne'

/-- Superpolynomial decay of `r(s_e)`: `lv.Q ^ P * lv.r lamf (lv.se lamf) ≤ ε` for `L` large. -/
lemma re_superpoly_decay_local (P ε : ℝ) (hε : 0 < ε) :
    ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ (lv : Level) (lamf : ℝ),
      L₀ ≤ lv.L → LevelOK lv → 0 < lamf →
      lv.Q ^ P * lv.r lamf (lv.se lamf) ≤ ε := by
  let M : ℝ := max 2 (|P| + |log ε| + 2)
  refine ⟨max 3 (exp M), le_max_left _ _, fun lv lamf hL hOK hlamf => ?_⟩
  have hL3 : 3 ≤ lv.L := (le_max_left _ _).trans hL
  have hL0 : 0 < lv.L := by linarith
  have hL1 : 1 ≤ lv.L := by linarith
  have hlogL : M ≤ log lv.L := by
    calc M = log (exp M) := (log_exp M).symm
      _ ≤ log lv.L := log_le_log (exp_pos _) ((le_max_right _ _).trans hL)
  have hlogL2 : 2 ≤ log lv.L := (le_max_left _ _).trans hlogL
  have hlogLP : |P| + |log ε| + 2 ≤ log lv.L := (le_max_right _ _).trans hlogL
  have hlogQ : log lv.Q = log lv.L ^ 2 := by rw [hOK.Q_eq, log_exp]
  set u := log lv.Q
  have hu_ge : |P| + |log ε| + 2 ≤ u := by
    have ht : log lv.L ≤ log lv.L ^ 2 := by nlinarith
    linarith [hlogQ]
  have hu_pos : 0 < u := by linarith [abs_nonneg P, abs_nonneg (log ε)]
  have hh : 0 < lv.h lamf := div_pos hlamf (pow_pos hL0 12)
  have hre : lv.r lamf (lv.se lamf) = exp (-(u ^ 2)) / lv.L ^ 22 := by
    unfold Level.r Level.se Level.S
    congr 2; rw [mul_neg, mul_div_cancel₀ _ hh.ne']
  have hQ_eq : lv.Q ^ P = exp (P * u) := by
    rw [rpow_def_of_pos (by rw [hOK.Q_eq]; exact exp_pos _), mul_comm]
  have hexp_le : P * u - u ^ 2 ≤ log ε := by
    have hP : P * u ≤ |P| * u := mul_le_mul_of_nonneg_right (le_abs_self P) hu_pos.le
    have h1 : (|P| + |log ε| + 2) * u ≤ u ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hu_ge hu_pos.le
    have h2 : |log ε| ≤ |log ε| * u := le_mul_of_one_le_right (abs_nonneg _) (by linarith [abs_nonneg P, abs_nonneg (log ε)])
    linarith [neg_abs_le (log ε)]
  have hL22 : (1 : ℝ) ≤ lv.L ^ 22 := one_le_pow₀ hL1
  rw [hre, hQ_eq]
  calc exp (P * u) * (exp (-(u ^ 2)) / lv.L ^ 22)
      = exp (P * u - u ^ 2) / lv.L ^ 22 := by rw [mul_div_assoc', ← exp_add, sub_eq_add_neg]
    _ ≤ exp (P * u - u ^ 2) / 1 := div_le_div_of_nonneg_left (exp_pos _).le zero_lt_one hL22
    _ = exp (P * u - u ^ 2) := div_one _
    _ ≤ exp (log ε) := exp_le_exp.mpr hexp_le
    _ = ε := exp_log hε

/-- Scale separation: `lv.Q ^ P * exp((log lv.Q)²) ≤ ε * lv.D ^ η` for `L ≥ L₀`. -/
lemma levelOK_Q_exp_logQ_sq_le_D (P η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ lv : Level, L₀ ≤ lv.L → LevelOK lv →
      lv.Q ^ P * exp (log lv.Q ^ 2) ≤ ε * lv.D ^ η := by
  let A : ℝ := |P| * (25 / 16) + 625 / 256
  obtain ⟨x₀, hx₀, hx⟩ := Params.log_pow_le_sqrt A (log ε) (0.001 * η) (by positivity) 4
  let x₁ : ℝ := max x₀ (exp 1)
  have hx1_pos : 0 < x₁ := lt_of_lt_of_le (exp_pos 1) (le_max_right _ _)
  refine ⟨max 1 (x₁ ^ (5 / 4 : ℝ)), le_max_left _ _, fun lv hL hOK => ?_⟩
  have hL1 : 1 ≤ lv.L := (le_max_left _ _).trans hL
  have hLpos : 0 < lv.L := by linarith
  have hl_ge : x₁ ≤ lv.l := by
    rw [hOK.l_eq]
    calc x₁ = (x₁ ^ (5 / 4 : ℝ)) ^ (4 / 5 : ℝ) := by rw [← rpow_mul hx1_pos.le]; norm_num
      _ ≤ lv.L ^ (4 / 5 : ℝ) := rpow_le_rpow (by positivity) ((le_max_right _ _).trans hL) (by positivity)
  have hl_x0 : x₀ ≤ lv.l := (le_max_left _ _).trans hl_ge
  have hl_e : exp 1 ≤ lv.l := (le_max_right _ _).trans hl_ge
  have hlogl1 : 1 ≤ log lv.l := by
    calc (1 : ℝ) = log (exp 1) := (log_exp 1).symm
      _ ≤ log lv.l := log_le_log (exp_pos 1) hl_e
  have hlog_eq : log lv.L = 5 / 4 * log lv.l := by rw [hOK.l_eq, log_rpow hLpos]; ring
  have hlogQ : log lv.Q = (25 / 16) * log lv.l ^ 2 := by
    rw [hOK.Q_eq, log_exp, hlog_eq]; ring
  have hQ_pos : 0 < lv.Q := by rw [hOK.Q_eq]; exact exp_pos _
  have hkey := hx lv.l hl_x0
  have hsq_le_four : log lv.l ^ 2 ≤ log lv.l ^ 4 := by
    have h1 : (1 : ℝ) ≤ log lv.l ^ 2 := by nlinarith
    nlinarith
  have hP_le : P * ((25 / 16) * log lv.l ^ 2) + ((25 / 16) * log lv.l ^ 2) ^ 2 ≤ A * log lv.l ^ 4 := by
    have h1 : P * ((25 / 16) * log lv.l ^ 2) ≤ |P| * (25 / 16) * log lv.l ^ 4 := by
      have ha : P ≤ |P| := le_abs_self P
      have hnn : 0 ≤ (25 / 16 : ℝ) * log lv.l ^ 2 := by positivity
      calc P * ((25 / 16) * log lv.l ^ 2)
          ≤ |P| * ((25 / 16) * log lv.l ^ 2) := mul_le_mul_of_nonneg_right ha hnn
        _ = |P| * (25 / 16) * log lv.l ^ 2 := by ring
        _ ≤ |P| * (25 / 16) * log lv.l ^ 4 := mul_le_mul_of_nonneg_left hsq_le_four (by positivity)
    dsimp only [A]
    linarith [show ((25 / 16 : ℝ) * log lv.l ^ 2) ^ 2 = (625 / 256) * log lv.l ^ 4 by ring]
  rw [rpow_def_of_pos hQ_pos, ← exp_add, hlogQ, Level.D, ← exp_mul]
  calc exp (25 / 16 * log lv.l ^ 2 * P + (25 / 16 * log lv.l ^ 2) ^ 2)
      ≤ exp (A * log lv.l ^ 4) := exp_le_exp.mpr (by linarith)
    _ ≤ exp (log ε + 0.001 * √lv.l * η) := exp_le_exp.mpr (by linarith)
    _ = ε * exp (0.001 * √lv.l * η) := by rw [exp_add, exp_log hε]

/-- Scale separation: `lv.L ^ P ≤ ε * lv.Q` for `L ≥ L₀`. -/
lemma levelOK_L_pow_le_Q (P ε : ℝ) (hε : 0 < ε) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ lv : Level, L₀ ≤ lv.L → LevelOK lv → lv.L ^ P ≤ ε * lv.Q := by
  let M : ℝ := |P| + |log ε| + 2
  refine ⟨max 1 (exp M), le_max_left _ _, fun lv hL hOK => ?_⟩
  have hL1 : 1 ≤ lv.L := (le_max_left _ _).trans hL
  have hLpos : 0 < lv.L := by linarith
  have ht : M ≤ log lv.L := by
    calc M = log (exp M) := (log_exp M).symm
      _ ≤ log lv.L := log_le_log (exp_pos _) ((le_max_right _ _).trans hL)
  set t := log lv.L
  have ht1 : 1 ≤ t := by dsimp only [M] at ht; linarith [abs_nonneg P, abs_nonneg (log ε)]
  have hkey : t * P ≤ log ε + t ^ 2 := by
    have hP : t * P ≤ t * |P| := mul_le_mul_of_nonneg_left (le_abs_self P) (by linarith)
    have h1 : (|P| + |log ε| + 2) * t ≤ t ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right ht (by linarith)
    have h2 : |log ε| ≤ |log ε| * t := le_mul_of_one_le_right (abs_nonneg _) ht1
    linarith [neg_abs_le (log ε)]
  rw [rpow_def_of_pos hLpos, hOK.Q_eq]
  calc exp (t * P) ≤ exp (log ε + t ^ 2) := exp_le_exp.mpr hkey
    _ = ε * exp (t ^ 2) := by rw [exp_add, exp_log hε]

/-- Scale separation: `exp (-lv.l ^ (1/10) / 2) ≤ lv.Q ^ (-P)` for `L ≥ L₀`. -/
lemma levelOK_exp_l10_le_Q_neg (P : ℝ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ lv : Level, L₀ ≤ lv.L → LevelOK lv →
      exp (-(lv.l ^ (1 / 10 : ℝ)) / 2) ≤ lv.Q ^ (-P) := by
  -- Want `P * (log L)^2 ≤ lv.l ^ (1/10) / 2 = lv.L ^ (2/25) / 2`.
  -- Use `log L ≤ (L ^ (1/50)) / (1/50) = 50 * L ^ (1/50)`, so `(log L)^2 ≤ 2500 * L ^ (1/25)`.
  let K : ℝ := 5000 * (|P| + 1)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨max 1 (K ^ (25 : ℝ)), le_max_left _ _, fun lv hL hOK => ?_⟩
  have hL1 : 1 ≤ lv.L := (le_max_left _ _).trans hL
  have hLpos : 0 < lv.L := by linarith
  have hQ_pos : 0 < lv.Q := by rw [hOK.Q_eq]; exact exp_pos _
  have hl10 : lv.l ^ (1 / 10 : ℝ) = lv.L ^ (2 / 25 : ℝ) := by
    rw [hOK.l_eq, ← rpow_mul hLpos.le]; norm_num
  have hlog : log lv.L ≤ 50 * lv.L ^ (1 / 50 : ℝ) := by
    have h1 : log (lv.L ^ (1 / 50 : ℝ)) ≤ lv.L ^ (1 / 50 : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (rpow_pos_of_pos hLpos (1 / 50 : ℝ))]
    rw [log_rpow hLpos] at h1
    linarith
  have hlog_nn : 0 ≤ log lv.L := log_nonneg hL1
  have hsq : log lv.L ^ 2 ≤ 2500 * lv.L ^ (1 / 25 : ℝ) := by
    calc log lv.L ^ 2 ≤ (50 * lv.L ^ (1 / 50 : ℝ)) ^ 2 := pow_le_pow_left₀ hlog_nn hlog 2
      _ = 2500 * (lv.L ^ (1 / 50 : ℝ) * lv.L ^ (1 / 50 : ℝ)) := by ring
      _ = 2500 * lv.L ^ (1 / 25 : ℝ) := by rw [← rpow_add hLpos]; norm_num
  have hK_le : K ≤ lv.L ^ (1 / 25 : ℝ) := by
    calc K = (K ^ (25 : ℝ)) ^ (1 / 25 : ℝ) := by rw [← rpow_mul hK.le]; norm_num
      _ ≤ lv.L ^ (1 / 25 : ℝ) := rpow_le_rpow (by positivity) ((le_max_right _ _).trans hL) (by positivity)
  have hprod : lv.L ^ (1 / 25 : ℝ) * lv.L ^ (1 / 25 : ℝ) = lv.L ^ (2 / 25 : ℝ) := by
    rw [← rpow_add hLpos]; norm_num
  have hkey : log lv.L ^ 2 * P ≤ lv.L ^ (2 / 25 : ℝ) / 2 := by
    calc log lv.L ^ 2 * P
        ≤ log lv.L ^ 2 * (|P| + 1) := mul_le_mul_of_nonneg_left (by linarith [le_abs_self P]) (sq_nonneg _)
      _ ≤ (2500 * lv.L ^ (1 / 25 : ℝ)) * (|P| + 1) := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = (K / 2) * lv.L ^ (1 / 25 : ℝ) := by dsimp only [K]; ring
      _ ≤ (lv.L ^ (1 / 25 : ℝ) / 2) * lv.L ^ (1 / 25 : ℝ) := by gcongr
      _ = lv.L ^ (2 / 25 : ℝ) / 2 := by rw [← hprod]; ring
  rw [rpow_def_of_pos hQ_pos, hOK.Q_eq, log_exp, hl10]
  exact exp_le_exp.mpr (by linarith)

/-- Terminal interval length bound: `-(lv.L ^ (15 : ℝ)) ≤ lv.se lamf` for `L ≥ L₀` and `lamlo ≤ lamf`. -/
lemma levelOK_se_ge_neg_L15 (lamlo : ℝ) (hlamlo : 0 < lamlo) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (lv : Level) (lamf : ℝ), L₀ ≤ lv.L → LevelOK lv → lamlo ≤ lamf →
      -(lv.L ^ (15 : ℝ)) ≤ lv.se lamf := by
  -- `se = - (log L)^4 * L^12 / lamf`, so need `(log L)^4 ≤ lamlo * L^3`.
  -- `log L ≤ 2 * L^(1/2)` → `(log L)^4 ≤ 16 * L^2`, so `16 / lamlo ≤ L` suffices!
  refine ⟨max 1 (16 / lamlo + 1), le_max_left _ _, fun lv lamf hL hOK hlam => ?_⟩
  have hL1 : 1 ≤ lv.L := (le_max_left _ _).trans hL
  have hLpos : 0 < lv.L := by linarith
  have hlam_pos : 0 < lamf := lt_of_lt_of_le hlamlo hlam
  have hlog : log lv.L ≤ 2 * lv.L ^ (1 / 2 : ℝ) := by
    have h1 : log (lv.L ^ (1 / 2 : ℝ)) ≤ lv.L ^ (1 / 2 : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (rpow_pos_of_pos hLpos (1 / 2 : ℝ))]
    rw [log_rpow hLpos] at h1; linarith
  have hlog_nn : 0 ≤ log lv.L := log_nonneg hL1
  have h4 : log lv.L ^ 4 ≤ 16 * lv.L ^ 2 := by
    have hsq2 : (lv.L ^ (1 / 2 : ℝ)) ^ 4 = lv.L ^ 2 := by
      rw [← rpow_natCast, ← rpow_mul hLpos.le]; norm_num
    calc log lv.L ^ 4 ≤ (2 * lv.L ^ (1 / 2 : ℝ)) ^ 4 := pow_le_pow_left₀ hlog_nn hlog 4
      _ = 16 * (lv.L ^ (1 / 2 : ℝ)) ^ 4 := by ring
      _ = 16 * lv.L ^ 2 := by rw [hsq2]
  have h16 : 16 ≤ lamf * lv.L := by
    have h1 : 16 / lamlo ≤ lv.L := by linarith [(le_max_right _ _).trans hL]
    have h2 : 16 ≤ lamlo * lv.L := by rwa [div_le_iff₀ hlamlo, mul_comm] at h1
    exact h2.trans (mul_le_mul_of_nonneg_right hlam hLpos.le)
  have hS : lv.S lamf ≤ lv.L ^ (15 : ℝ) := by
    unfold Level.S Level.h
    rw [hOK.Q_eq, log_exp, show (log lv.L ^ 2) ^ 2 = log lv.L ^ 4 by ring, div_div_eq_mul_div,
      div_le_iff₀ hlam_pos]
    have hL15 : lv.L ^ (15 : ℝ) = lv.L ^ 2 * lv.L * lv.L ^ 12 := by
      rw [show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, rpow_natCast]; ring
    rw [hL15]
    calc log lv.L ^ 4 * lv.L ^ 12
        ≤ (16 * lv.L ^ 2) * lv.L ^ 12 := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = lv.L ^ 2 * 16 * lv.L ^ 12 := by ring
      _ ≤ lv.L ^ 2 * (lamf * lv.L) * lv.L ^ 12 := by gcongr
      _ = lv.L ^ 2 * lv.L * lv.L ^ 12 * lamf := by ring
  unfold Level.se; linarith

/-- Safe lower bound `lv.D ^ (1/2) ≤ lv.d` (converting `lv.calM = lv.Q ^ 10000` immediately to `rpow`
to prevent `npowRec` recursion blowup). -/
lemma level_d_ge_sqrt_D :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ lv : Level, L₀ ≤ lv.L → LevelOK lv → lv.D ^ (1 / 2 : ℝ) ≤ lv.d := by
  obtain ⟨L_d, hLd1, hLd⟩ := levelOK_Q_le_D 10000 (1 / 2) (1 / 100) (by norm_num) (by norm_num)
  refine ⟨L_d, hLd1, fun lv hL hOK => ?_⟩
  have hD_pos : 0 < lv.D := exp_pos _
  have hQ_pos : 0 < lv.Q := by rw [hOK.Q_eq]; exact exp_pos _
  have hd_eq : lv.d = lv.D / (100 * lv.Q ^ (10000 : ℝ)) := by
    unfold Level.d Level.calM
    rw [← Real.rpow_natCast lv.Q 10000]; norm_num
  have h100 : 100 * lv.Q ^ (10000 : ℝ) ≤ lv.D ^ (1 / 2 : ℝ) := by
    have := hLd lv hL hOK; linarith
  have hden_pos : 0 < 100 * lv.Q ^ (10000 : ℝ) := by positivity
  have hD_split : lv.D ^ (1 / 2 : ℝ) * lv.D ^ (1 / 2 : ℝ) = lv.D := by
    rw [← rpow_add hD_pos]; norm_num
  rw [hd_eq, le_div_iff₀ hden_pos]
  calc lv.D ^ (1 / 2 : ℝ) * (100 * lv.Q ^ (10000 : ℝ))
      ≤ lv.D ^ (1 / 2 : ℝ) * lv.D ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left h100 (by positivity)
    _ = lv.D := hD_split

/-- From `ContDiffOn ℝ 1` on `Icc a b ×ˢ (univ ×ˢ P.E)` (with `a < b`), for fixed `q ∈ univ ×ˢ P.E`,
both the time derivative `derivWithin (fun σ => Z σ q) (Icc a b)` and the horizontal derivative
`deriv (fun x => Z s (x, q.2)) q.1` are continuous on `Icc a b`. -/
lemma contDiffOn_one_derivs_continuousOn {P : Profile} (hP : P.IsStrip) {a b : ℝ} (hab : a < b)
    {Z : ℝ → ℝ × ℝ → ℝ}
    (hZ : ContDiffOn ℝ 1 (fun w : ℝ × (ℝ × ℝ) => Z w.1 w.2) (Icc a b ×ˢ (univ ×ˢ P.E)))
    {q : ℝ × ℝ} (hq : q ∈ (univ : Set ℝ) ×ˢ P.E) :
    ContinuousOn (fun s => derivWithin (fun σ => Z σ q) (Icc a b) s) (Icc a b) ∧
    ContinuousOn (fun s => deriv (fun x => Z s (x, q.2)) q.1) (Icc a b) := by
  let U : Set (ℝ × (ℝ × ℝ)) := Icc a b ×ˢ (univ ×ˢ P.E)
  have hUD : UniqueDiffOn ℝ U := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_univ_prod_E hP)
  have hfderiv_cont : ContinuousOn (fderivWithin ℝ (fun w : ℝ × (ℝ × ℝ) => Z w.1 w.2) U) U :=
    hZ.continuousOn_fderivWithin hUD le_rfl
  have hcomp : ContinuousOn (fun s : ℝ => fderivWithin ℝ (fun w : ℝ × (ℝ × ℝ) => Z w.1 w.2) U (s, q)) (Icc a b) :=
    hfderiv_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, hq⟩
  constructor
  · have heval : ContinuousOn (fun s : ℝ => fderivWithin ℝ (fun w : ℝ × (ℝ × ℝ) => Z w.1 w.2) U (s, q) (1, (0, 0))) (Icc a b) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), ((0 : ℝ), (0 : ℝ)))).continuous.comp_continuousOn hcomp
    refine heval.congr fun s hs => ?_
    have hdiff := (hZ.differentiableOn one_ne_zero (s, q) ⟨hs, hq⟩).hasFDerivWithinAt
    let γ : ℝ → ℝ × (ℝ × ℝ) := fun σ => (σ, q)
    have hγ : HasDerivWithinAt γ ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) (Icc a b) s :=
      (hasDerivWithinAt_id s (Icc a b)).prodMk (hasDerivWithinAt_const s (Icc a b) q)
    have hmaps : MapsTo γ (Icc a b) U := fun σ hσ => ⟨hσ, hq⟩
    have hchain : HasDerivWithinAt (fun σ => Z σ q)
        (fderivWithin ℝ (fun w : ℝ × (ℝ × ℝ) => Z w.1 w.2) U (s, q) (1, (0, 0))) (Icc a b) s := by
      simpa [γ, Function.comp_def] using hdiff.comp_hasDerivWithinAt s hγ hmaps
    exact hchain.derivWithin (uniqueDiffOn_Icc hab s hs)
  · have heval : ContinuousOn (fun s : ℝ => fderivWithin ℝ (fun w : ℝ × (ℝ × ℝ) => Z w.1 w.2) U (s, q) (0, (1, 0))) (Icc a b) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), ((1 : ℝ), (0 : ℝ)))).continuous.comp_continuousOn hcomp
    refine heval.congr fun s hs => ?_
    have hdiff := (hZ.differentiableOn one_ne_zero (s, q) ⟨hs, hq⟩).hasFDerivWithinAt
    let γ : ℝ → ℝ × (ℝ × ℝ) := fun x => (s, (x, q.2))
    have hγ : HasDerivAt γ ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) q.1 :=
      (hasDerivAt_const q.1 s).prodMk ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
    have hmaps : ∀ᶠ x in 𝓝 q.1, γ x ∈ U := Filter.Eventually.of_forall fun x => ⟨hs, ⟨mem_univ _, hq.2⟩⟩
    have hchain : HasDerivAt (fun x => Z s (x, q.2))
        (fderivWithin ℝ (fun w : ℝ × (ℝ × ℝ) => Z w.1 w.2) U (s, q) (0, (1, 0))) q.1 := by
      simpa [γ, Function.comp_def] using hdiff.comp_hasDerivAt q.1 hγ hmaps
    exact hchain.deriv

/-- `Z1` is `2π`-periodic in `x`. -/
lemma PerX_one_Z1 (S : Shear) (κ μ : ℝ) (q Pv : ℝ → ℝ) : PerX 1 (Z1 S κ μ q Pv) := by
  intro p; unfold Z1; simp [mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-! ### 2. `RefData.OK` verification (with opaque `d : ℝ`) -/

private lemma continuousOn_comp_graph {I : Set ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Z : ℝ → ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hΦ : Continuous (fun a : ℝ × (ℝ × ℝ) => Φ a.1 a.2))
    (hZ : ContinuousOn (fun s => Z s p) I) :
    ContinuousOn (fun s => Φ s (p.1, p.2 + Z s p)) I :=
  hΦ.comp_continuousOn (continuousOn_id.prodMk (continuousOn_const.prodMk (continuousOn_const.add hZ)))

set_option maxHeartbeats 600000 in
/-- Auxiliary `RefData.OK` verification with opaque `d : ℝ` (avoiding `lv.d` expansion in tactics). -/
lemma refData_OK_core (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {lv : Level} {lamf cr Cr α₀ c₁ C₀ Pm d : ℝ} {N m m_s m_p : ℕ}
    {q Pv : ℝ → ℝ} {h : StripInput} {t0 : ℝ} {cf : Coeffs}
    {o : SlowOut} {Ψ : ℝ → ℝ × ℝ → ℝ × ℝ} {Zp : ℝ → ℝ × ℝ → ℝ}
    {C_s C_p C_z1 C_sob_m2 C_fr ε_vt : ℝ}
    (hcr : 0 < cr) (hL1 : 1 ≤ lv.L) (hOK : LevelOK lv) (hT : Tuned S lv.L lamf q Pv)
    (hJ : Joint lv lamf τ cr Cr h t0 cf)
    (hN_eq : o.N = N) (hN1 : 1 ≤ N)
    (hm1 : 1 ≤ m) (hms : m + 2 ≤ m_s) (hmp : m + 4 ≤ m_p)
    (hCsob_pos : 0 < C_sob_m2) (hC0_z1 : C_z1 ≤ C₀)
    (ho : o.Good ϱ S.P lv h t0 cf m_s C_s)
    (hΨ_per : ∀ s : ℝ, PerX N (Ψ s) ∧ ∀ p, Ψ s (-p) = -Ψ s p)
    (hΨ_bd : ∀ s : ℝ, FieldCmLe m_s (Ψ s) (lv.Q ^ (1501 : ℝ) * exp (-c₁ * lv.L)))
    (hΨ_cont : ∀ k ≤ m_s, Continuous (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ k (Ψ a.1) a.2))
    (hZp_per : ∀ s ∈ Icc cf.s0 0, PerX 1 (Zp s) ∧ OddGraph (Zp s))
    (hZp_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Zp a.1 a.2) (Icc cf.s0 0 ×ˢ (univ ×ˢ S.P.E)))
    (hZp_early : WHmLe 1 S.P m_p (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) Zp
      (lv.Q ^ C_p * lv.r lamf (lv.se lamf)))
    (hZp_late : ∀ s ∈ Icc (lv.se lamf) 0,
      HmLe 1 S.P m_p (fun p => Zp s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
        (lv.r lamf s / lv.L ^ 10))
    (hZ1_cm : CmLe S.P (m + 2) (Z1 S lamf (lv.L ^ 12)⁻¹ q Pv) C_z1)
    (hSob_m2 : ∀ (M : ℕ) (f : ℝ × ℝ → ℝ) (A : ℝ), 1 ≤ M → 0 ≤ A → PerX (M : ℝ) f →
      ContinuousOn f (univ ×ˢ S.P.E) → HmLe (M : ℝ) S.P (m + 4) f A → CmLe S.P (m + 2) f (C_sob_m2 * A))
    (hFreeze : ∀ s ∈ Icc cf.s0 0, -(lv.L ^ (15 : ℝ)) ≤ s →
      |cf.lam s - lamf| + cf.eta s * cf.lam s + |cf.Bhat s| + |cf.B s| ≤ lv.L ^ C_fr / lv.Q)
    (hVelCont : ∀ (I : Set ℝ) (d' lam_hi δ : ℝ) (lam : ℝ → ℝ) (Z : ℝ → ℝ × ℝ → ℝ),
      4 * (S.P.hi + 1) ≤ d' → 1 ≤ lam_hi → 0 ≤ δ → lam_hi ^ 3 * δ ≤ ε_vt →
      ContinuousOn lam I → (∀ s ∈ I, 0 < lam s ∧ lam s ≤ lam_hi) →
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => Z a.1 a.2) (I ×ˢ (univ ×ˢ S.P.E)) →
      (∀ s ∈ I, CmLe S.P 3 (Z s) δ) →
      ∀ p ∈ (univ : Set ℝ) ×ˢ S.P.E,
        ContinuousOn (fun s => graphVel ϱ (some d') S.P (lam s) (Z s) p) I)
    (hRes_per_cm : ∀ s ∈ Icc cf.s0 0,
      ∃ B, CmLe S.P m (RefData.res ϱ (some d) S.P
        ⟨cf, fun s p => o.Φ s p + Ψ s p, fun s p => o.Zb s p + Zp s p⟩ s) B)
    (hRes_whm : WHmLe N S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀)
      (RefData.res ϱ (some d) S.P
        ⟨cf, fun s p => o.Φ s p + Ψ s p, fun s p => o.Zb s p + Zp s p⟩)
      (1 / lv.D ^ (1 / 5 : ℝ)))
    -- Explicit numerical inequalities (checked once in `full_graph_core` for `L ≥ Lm`):
    (hα₀ : 0 < α₀)
    (hd_Pm : lv.Q ^ Pm ≤ d)
    (hd_L28 : lv.L ^ 28 ≤ d)
    (hd_hi : 4 * (S.P.hi + 1) ≤ d)
    (hse_15 : -(lv.L ^ (15 : ℝ)) ≤ lv.se lamf)
    (hslow_Pm : lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) ≤ lv.Q ^ (-Pm) / 2)
    (hslow_L28 : lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) ≤ 1 / (4 * lv.L ^ 28))
    (hpsi_Pm : lv.Q ^ (1501 : ℝ) * exp (-c₁ * lv.L) ≤ lv.Q ^ (-Pm) / 2)
    (hpsi_L28 : lv.Q ^ (1501 : ℝ) * exp (-c₁ * lv.L) ≤ 1 / (4 * lv.L ^ 28))
    (hre_Pm : C_sob_m2 * (lv.Q ^ C_p * lv.r lamf (lv.se lamf)) ≤ lv.Q ^ (-Pm) / 2)
    (hB_Pm : exp (-(lv.l ^ (1 / 10 : ℝ)) / 2) ≤ lv.Q ^ (-Pm))
    (hZ2_L28 : C_sob_m2 / lv.L ^ 32 ≤ 1 / (2 * lv.L ^ 28))
    (hfr_L28 : lv.L ^ C_fr / lv.Q ≤ 1 / (2 * lv.L ^ 28))
    (hZ_vt_I : (lv.Q ^ (3000 : ℝ)) ^ 3 * (lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) +
      C_sob_m2 * (lv.Q ^ C_p * lv.r lamf (lv.se lamf))) ≤ ε_vt)
    (hZ_vt_J : (max 1 (S.lamC + 1)) ^ 3 * (lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) +
      C₀ / lv.L ^ 22 + C_sob_m2 / lv.L ^ 32) ≤ ε_vt) :
    let Φ_ext : ℝ → ℝ × ℝ → ℝ × ℝ := fun s p => o.Φ (clampS cf.s0 s) p + Ψ s p
    let Z_ref : ℝ → ℝ × ℝ → ℝ := fun s p => restrictE S.P (fun q => o.Zb s q + Zp s q) p
    let x : RefData := ⟨cf, Φ_ext, Z_ref⟩
    x.OK ϱ S lv lamf cr Cr α₀ N m (some d) C₀ Pm (1 / lv.D ^ (1 / 5 : ℝ)) ∧
    (∀ s ∈ Icc cf.s0 0, OddGraph (Z_ref s) ∧ ∀ p, Φ_ext s (-p) = -Φ_ext s p) := by
  intro Φ_ext Z_ref x
  have hP := hS.strip
  have hLpos : 0 < lv.L := by linarith
  have hlamC_pos : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hlam_pos : 0 < lamf := lt_of_lt_of_le (by positivity) hT.near
  have hQ_ge1 : 1 ≤ lv.Q := hOK.Q_eq ▸ Real.one_le_exp (sq_nonneg _)
  have hQ_pos : 0 < lv.Q := by linarith
  have hcb := coeffs_lam_Bhat_bounds hcr hlam_pos hL1 hOK hJ.rates
  have hs0_neg : cf.s0 < 0 := hcb.1
  have hse_le : lv.se lamf ≤ 0 := by
    unfold Level.se Level.S Level.h; rw [neg_nonpos]; positivity
  have hs0_lt_se : cf.s0 < lv.se lamf := by rw [hJ.s0_eq]; exact hJ.s0_lt
  have hI_sub : Icc cf.s0 (lv.se lamf) ⊆ Icc cf.s0 0 := fun s hs => ⟨hs.1, hs.2.trans hse_le⟩
  have hJ_sub : Icc (lv.se lamf) 0 ⊆ Icc cf.s0 0 := fun s hs => ⟨hs0_lt_se.le.trans hs.1, hs.2⟩
  have hhh : 0 < lv.h lamf := div_pos hlam_pos (pow_pos hLpos 12)
  have hr_le : ∀ s ∈ Icc (lv.se lamf) 0, 0 ≤ lv.r lamf s ∧ lv.r lamf s ≤ 1 / lv.L ^ 22 := fun s hs => by
    unfold Level.r
    refine ⟨by positivity, div_le_div_of_nonneg_right ?_ (by positivity)⟩
    rw [← exp_zero]; exact exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos hhh.le hs.2)
  have hZp_cm_early : ∀ s ∈ Icc cf.s0 (lv.se lamf),
      CmLe S.P (m + 2) (Zp s) (C_sob_m2 * (lv.Q ^ C_p * lv.r lamf (lv.se lamf))) := fun s hs => by
    have hω_le : lv.omega lamf α₀ s ≤ 1 := (lv.omega_bounds lamf α₀ s hα₀.le hLpos.le hhh.le hs.2).2
    have hω_nn : 0 ≤ lv.omega lamf α₀ s := by unfold Level.omega; positivity
    have hhm0 : HmLe 1 S.P m_p (Zp s) ((lv.Q ^ C_p * lv.r lamf (lv.se lamf)) * lv.omega lamf α₀ s) :=
      hZp_early s hs
    have hre_nn : 0 ≤ lv.Q ^ C_p * lv.r lamf (lv.se lamf) := by unfold Level.r; positivity
    have hhm : HmLe 1 S.P (m + 4) (Zp s) (lv.Q ^ C_p * lv.r lamf (lv.se lamf)) :=
      Nonlinear.HmLe_mono_m hmp (Nonlinear.HmLe_mono_C (mul_nonneg hre_nn hω_nn)
        (mul_le_of_le_one_right hre_nn hω_le) hhm0)
    have hcont : ContinuousOn (Zp s) (univ ×ˢ S.P.E) :=
      hZp_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun p hp => ⟨hI_sub hs, hp⟩
    exact hSob_m2 1 (Zp s) _ le_rfl hre_nn (hZp_per s (hI_sub hs)).1 hcont hhm
  have hZp_diff_late : ∀ s ∈ Icc (lv.se lamf) 0,
      CmLe S.P (m + 2) (fun p => Zp s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
        (C_sob_m2 / lv.L ^ 32) := fun s hs => by
    have hhm0 := hZp_late s hs
    have hr := hr_le s hs
    have hbd_le : lv.r lamf s / lv.L ^ 10 ≤ 1 / lv.L ^ 32 := by
      calc lv.r lamf s / lv.L ^ 10 ≤ (1 / lv.L ^ 22) / lv.L ^ 10 := div_le_div_of_nonneg_right hr.2 (by positivity)
        _ = 1 / lv.L ^ 32 := by rw [div_div]; congr 1; ring
    have hhm : HmLe 1 S.P (m + 4) (fun p => Zp s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
        (1 / lv.L ^ 32) :=
      Nonlinear.HmLe_mono_m hmp (Nonlinear.HmLe_mono_C (div_nonneg hr.1 (by positivity)) hbd_le hhm0)
    have hper : PerX 1 (fun p => Zp s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p) :=
      PerX_sub (hZp_per s (hJ_sub hs)).1 (PerX_smul _ (PerX_one_Z1 S lamf (lv.L ^ 12)⁻¹ q Pv))
    have hcont : ContinuousOn (fun p => Zp s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p) (univ ×ˢ S.P.E) :=
      (hZp_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun p hp => ⟨hJ_sub hs, hp⟩).sub
        (continuousOn_const.mul hZ1_cm.1.continuousOn)
    have hres := hSob_m2 1 _ (1 / lv.L ^ 32) le_rfl (by positivity) hper hcont hhm
    rwa [mul_one_div] at hres
  have hZ1_s_cm : ∀ s ∈ Icc (lv.se lamf) 0,
      CmLe S.P (m + 2) (fun p => lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p) (C₀ / lv.L ^ 22) := fun s hs => by
    have hr := hr_le s hs
    have h1 := CmLe_smul hP (c := lv.r lamf s) hZ1_cm
    have hC_z1_nn : 0 ≤ C_z1 := CmLe_nonneg hP hZ1_cm
    refine CmLe_mono_C ?_ h1
    rw [abs_of_nonneg hr.1]
    calc lv.r lamf s * C_z1 ≤ (1 / lv.L ^ 22) * C₀ :=
          mul_le_mul hr.2 hC0_z1 hC_z1_nn (by positivity)
      _ = C₀ / lv.L ^ 22 := by ring
  -- 1. `early`
  have hearly : EarlyRef N S.P m (Icc cf.s0 (lv.se lamf)) cf (some d) Φ_ext Z_ref (lv.Q ^ (-Pm)) := by
    refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, ?_⟩
    · have hs0 : s ∈ Icc cf.s0 0 := hI_sub hs
      have hper : PerX (N : ℝ) (Z_ref s) :=
        PerX_restrictE (PerX_add (hN_eq ▸ (ho.Zb_bd s hs0).1) (PerX_one_to_nat (hZp_per s hs0).1 N))
      have hZb := CmLe_mono_C hslow_Pm (CmLe_mono_m hms (ho.Zb_bd s hs0).2.2)
      have hZp := CmLe_mono_C hre_Pm (hZp_cm_early s hs)
      have hadd := CmLe_add hP hZb hZp
      rw [add_halves] at hadd
      exact ⟨hper, CmLe_congr (fun p hp => (restrictE_eq_of_mem hp.2).symm) hadd⟩
    · have hs0 : s ∈ Icc cf.s0 0 := hI_sub hs
      have hcl : clampS cf.s0 s = s := clampS_eq_self hs0
      have hper : PerX (N : ℝ) (Φ_ext s) := by
        have h1 : PerX (N : ℝ) (o.Φ (clampS cf.s0 s)) := by rw [hcl, ← hN_eq]; exact (ho.Φ_smooth s hs0).2.1
        exact PerX_add_vec h1 (hΨ_per s).1
      have hΦ1 : FieldCmLe (m + 2) (o.Φ (clampS cf.s0 s)) (lv.Q ^ (-Pm) / 2) := by
        rw [hcl]; exact FieldCmLe_mono_C hslow_Pm (FieldCmLe_mono_m hms (ho.Φ_bd s hs0))
      have hΨ1 : FieldCmLe (m + 2) (Ψ s) (lv.Q ^ (-Pm) / 2) :=
        FieldCmLe_mono_C hpsi_Pm (FieldCmLe_mono_m hms (hΨ_bd s))
      have hadd := FieldCmLe_add hΦ1 hΨ1
      rw [add_halves] at hadd
      exact ⟨hper, hadd⟩
    · exact (hJ.rates.Bhat_close s (hI_sub hs)).trans hB_Pm
    · show 1 / lv.Q ^ (-Pm) ≤ d
      rw [one_div, ← Real.rpow_neg hQ_pos.le, neg_neg]
      exact hd_Pm
  -- 2. `Φ_cont` (global continuity on `ℝ × (ℝ × ℝ)`)
  have hΦ_cont : ∀ k ≤ m + 2, Continuous (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ k (Φ_ext a.1) a.2) := by
    intro k hk
    have h1 : Continuous (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ k (o.Φ (clampS cf.s0 a.1)) a.2) :=
      (ho.Φ_cont k (hk.trans hms)).comp_continuous
        ((clampS_continuous cf.s0).comp continuous_fst |>.prodMk continuous_snd)
        fun a => ⟨clampS_mem hs0_neg.le a.1, mem_univ _⟩
    have h2 : Continuous (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ k (Ψ a.1) a.2) :=
      hΨ_cont k (hk.trans hms)
    refine (h1.add h2).congr fun a => ?_
    have hcd1 : ContDiff ℝ (m + 2 : ℕ) (o.Φ (clampS cf.s0 a.1)) :=
      (FieldCmLe_mono_m hms (ho.Φ_bd _ (clampS_mem hs0_neg.le a.1))).1
    have hcd2 : ContDiff ℝ (m + 2 : ℕ) (Ψ a.1) := (FieldCmLe_mono_m hms (hΨ_bd a.1)).1
    exact (iteratedFDeriv_add_apply ((hcd1.of_le (by exact_mod_cast hk)).contDiffAt)
      ((hcd2.of_le (by exact_mod_cast hk)).contDiffAt)).symm
  -- 3. `Z_c1`
  have hZ_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Z_ref a.1 a.2) (Icc cf.s0 0 ×ˢ (univ ×ˢ S.P.E)) :=
    (ho.Zb_c1.add hZp_c1).congr fun a ha => restrictE_eq_of_mem ha.2.2
  -- 4. `late`
  have hlate : LateRef.OK ⟨some d, cf.lam, cf.Bhat, Φ_ext, Z_ref, fun _ _ => 0⟩ N S.P m
      (Icc (lv.se lamf) 0) lv lamf C₀ 0 := by
    refine ⟨hd_L28, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun s p => lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p,
        fun s p => o.Zb s p + (Zp s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p),
        fun s hs => ?_⟩
      have hs0 : s ∈ Icc cf.s0 0 := hJ_sub hs
      refine ⟨fun p hp => by dsimp only [Z_ref]; rw [restrictE_eq_of_mem hp]; ring, ?_, hZ1_s_cm s hs, ?_, ?_⟩
      · refine ⟨fun y => -(lv.r lamf s * waveFre S lamf (lv.L ^ 12)⁻¹ q Pv y),
          fun y => lv.r lamf s * waveFim S lamf (lv.L ^ 12)⁻¹ q Pv y, fun p => ?_⟩
        unfold Z1; ring
      · exact PerX_add (hN_eq ▸ (ho.Zb_bd s hs0).1)
          (PerX_sub (PerX_one_to_nat (hZp_per s hs0).1 N)
            (PerX_smul _ (PerX_one_to_nat (PerX_one_Z1 S lamf (lv.L ^ 12)⁻¹ q Pv) N)))
      · have hZb := CmLe_mono_C (hslow_L28.trans
            (div_le_div_of_nonneg_left zero_le_one (show (0 : ℝ) < 2 * lv.L ^ 28 by positivity)
              (by nlinarith [pow_pos hLpos 28])))
          (CmLe_mono_m hms (ho.Zb_bd s hs0).2.2)
        have hZd := CmLe_mono_C hZ2_L28 (hZp_diff_late s hs)
        have hadd := CmLe_add hP hZb hZd
        have hhalf : 1 / (2 * lv.L ^ 28) + 1 / (2 * lv.L ^ 28) = 1 / lv.L ^ 28 := by ring
        rwa [hhalf] at hadd
    · intro s hs
      have hs0 : s ∈ Icc cf.s0 0 := hJ_sub hs
      have hcl : clampS cf.s0 s = s := clampS_eq_self hs0
      have hper : PerX (N : ℝ) (Φ_ext s) := by
        have h1 : PerX (N : ℝ) (o.Φ (clampS cf.s0 s)) := by rw [hcl, ← hN_eq]; exact (ho.Φ_smooth s hs0).2.1
        exact PerX_add_vec h1 (hΨ_per s).1
      refine ⟨hper, 1 / (2 * lv.L ^ 28), ?_, ?_⟩
      · have h1 : FieldCmLe (m + 2) (o.Φ (clampS cf.s0 s)) (1 / (4 * lv.L ^ 28)) := by
          rw [hcl]; exact FieldCmLe_mono_C hslow_L28 (FieldCmLe_mono_m hms (ho.Φ_bd s hs0))
        have h2 : FieldCmLe (m + 2) (Ψ s) (1 / (4 * lv.L ^ 28)) :=
          FieldCmLe_mono_C hpsi_L28 (FieldCmLe_mono_m hms (hΨ_bd s))
        have hadd := FieldCmLe_add h1 h2
        have hq : 1 / (4 * lv.L ^ 28) + 1 / (4 * lv.L ^ 28) = 1 / (2 * lv.L ^ 28) := by ring
        rwa [hq] at hadd
      · have hfr := hFreeze s hs0 (hse_15.trans hs.1)
        have hl_pos : 0 < lv.l := hOK.l_eq ▸ Real.rpow_pos_of_pos hLpos _
        have hnn1 : 0 ≤ cf.eta s * cf.lam s := mul_nonneg (by
          have h1 := (hJ.rates.eta_bd s hs0).1
          have h2 : 0 ≤ cr * √(cf.lam s) / (lv.Q * lv.l ^ 11) := by positivity
          linarith) (hlam_pos.le.trans (hcb.2.1 s hs0).1)
        have hnn2 : 0 ≤ |cf.B s| := abs_nonneg _
        have hhalf : 1 / (2 * lv.L ^ 28) + 1 / (2 * lv.L ^ 28) = 1 / lv.L ^ 28 := by ring
        linarith
    · intro s _
      exact ⟨fun _ => rfl, contDiffOn_const, Nonlinear.HmLe_zero_fun (N : ℝ) S.P m 0⟩
    · refine ⟨?_, ?_, fun p => ⟨?_, aestronglyMeasurable_const, ?_⟩⟩
      · have hc : ContinuousOn cf.lam (Icc (lv.se lamf) 0) :=
          (show ContinuousOn cf.lam (Icc cf.s0 0) from
            fun s hs => (hJ.rates.lam_deriv s hs).continuousWithinAt).mono hJ_sub
        exact hc.aestronglyMeasurable measurableSet_Icc
      · exact (hJ.rates.Bhat_cont.mono hJ_sub).aestronglyMeasurable measurableSet_Icc
      · by_cases hp : p.2 ∈ S.P.E
        · have hc : ContinuousOn (fun s => Z_ref s p) (Icc (lv.se lamf) 0) :=
            ((ho.Zb_c1.continuousOn.add hZp_c1.continuousOn).comp
              (continuousOn_id.prodMk continuousOn_const)
              fun s hs => ⟨hJ_sub hs, ⟨mem_univ _, hp⟩⟩).congr
              fun s _ => restrictE_eq_of_mem hp
          exact hc.aestronglyMeasurable measurableSet_Icc
        · have hzero : (fun s => Z_ref s p) = fun _ => (0 : ℝ) := by
            funext s; classical simp [Z_ref, restrictE, hp]
          rw [hzero]; exact aestronglyMeasurable_const
      · have hc : Continuous (fun s => Φ_ext s p) := by
          have h0 := hΦ_cont 0 (Nat.zero_le _)
          have hev : Continuous (fun a : ℝ × (ℝ × ℝ) => Φ_ext a.1 a.2) := by
            have hcomp := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) (ℝ × ℝ) Fin.elim0).continuous.comp h0
            refine hcomp.congr fun a => ?_
            simp [iteratedFDeriv_zero_apply]
          exact hev.comp (continuous_id.prodMk continuous_const)
        exact hc.aestronglyMeasurable
  -- 5. Equality of `x.res` with raw residual on `univ ×ˢ S.P.E`
  have hres_eq : ∀ s ∈ Icc cf.s0 0, ∀ p ∈ (univ : Set ℝ) ×ˢ S.P.E,
      x.res ϱ (some d) S.P s p =
        RefData.res ϱ (some d) S.P
          ⟨cf, fun s p => o.Φ s p + Ψ s p, fun s p => o.Zb s p + Zp s p⟩ s p := fun s hs p hp => by
    unfold RefData.res
    have hcl : clampS cf.s0 s = s := clampS_eq_self hs
    have hΦ_eq : x.Φ s = fun q => o.Φ s q + Ψ s q := by funext q; dsimp only [x, Φ_ext]; rw [hcl]
    have hF_eq : graphF ϱ (some d) S.P (cf.lam s) (cf.Bhat s) (x.Φ s) (x.Z s) p =
        graphF ϱ (some d) S.P (cf.lam s) (cf.Bhat s) (fun q => o.Φ s q + Ψ s q) (fun q => o.Zb s q + Zp s q) p := by
      rw [hΦ_eq]; exact graphF_restrictE ϱ (some d) S.P _ _ _ _ hp.2
    have hZ_eq : (fun σ => x.Z σ p) = fun σ => o.Zb σ p + Zp σ p := by
      funext σ; dsimp only [x, Z_ref]; exact restrictE_eq_of_mem hp.2
    dsimp only [x] at hF_eq hZ_eq ⊢
    rw [hF_eq, hZ_eq]
  -- 6. `res_bd`
  have hres_bd : WHmLe N S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀) (x.res ϱ (some d) S.P)
      (1 / lv.D ^ (1 / 5 : ℝ)) := fun s hs =>
    Nonlinear.HmLe_congr_E (fun p hp => (hres_eq s hs p ⟨mem_univ _, hp⟩).symm) (hRes_whm s hs)
  -- 7. `res_src`
  have hZ_per_all : ∀ s ∈ Icc cf.s0 0, PerX (N : ℝ) (Z_ref s) := fun s hs =>
    PerX_restrictE (PerX_add (hN_eq ▸ (ho.Zb_bd s hs).1) (PerX_one_to_nat (hZp_per s hs).1 N))
  have hΦ_per_all : ∀ s ∈ Icc cf.s0 0, PerX (N : ℝ) (Φ_ext s) := fun s hs => by
    have hcl : clampS cf.s0 s = s := clampS_eq_self hs
    have h1 : PerX (N : ℝ) (o.Φ (clampS cf.s0 s)) := by rw [hcl, ← hN_eq]; exact (ho.Φ_smooth s hs).2.1
    exact PerX_add_vec h1 (hΨ_per s).1
  have hres_src : Src N S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀) (x.res ϱ (some d) S.P) := by
    refine ⟨?_, ?_, ?_, ⟨1 / lv.D ^ (1 / 5 : ℝ), hres_bd⟩⟩
    · intro s hs p
      unfold RefData.res graphF graphRHS graphA graphC
      have hlam_p : 0 < cf.lam s := lt_of_lt_of_le hlam_pos (hcb.2.1 s hs).1
      have hZp := hZ_per_all s hs
      have hΦp := hΦ_per_all s hs
      have hVp : selfVel ϱ (some d) (physScalar S.P (cf.lam s) (Z_ref s))
          ((p.1 + 2 * π * (N : ℝ)) / cf.lam s, p.2 + Z_ref s (p.1 + 2 * π * (N : ℝ), p.2)) =
          selfVel ϱ (some d) (physScalar S.P (cf.lam s) (Z_ref s))
          (p.1 / cf.lam s, p.2 + Z_ref s p) := by
        simpa [graphVel] using PerX_graphVel (ϱ := ϱ) (k := some d) (P := S.P) hlam_p hZp p
      have hdx_p : deriv (fun x => Z_ref s (x, p.2)) (p.1 + 2 * π * (N : ℝ)) =
          deriv (fun x => Z_ref s (x, p.2)) p.1 := PerX_dx hZp p
      have hdt_p : derivWithin (fun σ => Z_ref σ (p.1 + 2 * π * (N : ℝ), p.2)) (Icc cf.s0 0) s =
          derivWithin (fun σ => Z_ref σ p) (Icc cf.s0 0) s :=
        derivWithin_congr (fun σ hσ => hZ_per_all σ hσ p) (hZ_per_all s hs p)
      dsimp only [x]
      rw [hVp, hZp p, hΦp (p.1, p.2 + Z_ref s p), hdx_p, hdt_p]
    · intro s hs
      obtain ⟨B, hB⟩ := hRes_per_cm s hs
      exact (CmLe_congr (fun p hp => (hres_eq s hs p hp).symm) hB).1.continuousOn
    · intro p hp
      -- Prove `ContinuousOn` in `s` on `Icc cf.s0 0 = Icc cf.s0 (lv.se lamf) ∪ Icc (lv.se lamf) 0`!
      have hlam_c : ContinuousOn cf.lam (Icc cf.s0 0) :=
        fun s hs => (hJ.rates.lam_deriv s hs).continuousWithinAt
      have hD_pos : 0 < lv.D := exp_pos _
      have hV_I : ContinuousOn (fun s => graphVel ϱ (some d) S.P (cf.lam s) (Z_ref s) p) (Icc cf.s0 (lv.se lamf)) := by
        let δ_I : ℝ := lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) + C_sob_m2 * (lv.Q ^ C_p * lv.r lamf (lv.se lamf))
        have hδI_nn : 0 ≤ δ_I := by dsimp only [δ_I]; unfold Level.r; positivity
        have hZ_cm3 : ∀ s ∈ Icc cf.s0 (lv.se lamf), CmLe S.P 3 (Z_ref s) δ_I := fun s hs => by
          have hZb := CmLe_mono_m (by omega : 3 ≤ m_s) (ho.Zb_bd s (hI_sub hs)).2.2
          have hZp := CmLe_mono_m (by omega : 3 ≤ m + 2) (hZp_cm_early s hs)
          exact CmLe_congr (fun r hr => (restrictE_eq_of_mem hr.2).symm) (CmLe_add hP hZb hZp)
        have hlam_hi1 : 1 ≤ lv.Q ^ (3000 : ℝ) := Real.one_le_rpow hQ_ge1 (by norm_num)
        exact hVelCont (Icc cf.s0 (lv.se lamf)) d (lv.Q ^ (3000 : ℝ)) δ_I cf.lam Z_ref hd_hi hlam_hi1 hδI_nn hZ_vt_I
          (hlam_c.mono hI_sub) (fun s hs => ⟨lt_of_lt_of_le hlam_pos (hcb.2.1 s (hI_sub hs)).1, (hcb.2.1 s (hI_sub hs)).2⟩)
          (hZ_c1.continuousOn.mono (Set.prod_mono hI_sub subset_rfl)) hZ_cm3 p ⟨mem_univ _, hp⟩
      have hV_J : ContinuousOn (fun s => graphVel ϱ (some d) S.P (cf.lam s) (Z_ref s) p) (Icc (lv.se lamf) 0) := by
        let δ_J : ℝ := lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) + C₀ / lv.L ^ 22 + C_sob_m2 / lv.L ^ 32
        have hδJ_nn : 0 ≤ δ_J := by
          dsimp only [δ_J]; have hC0_nn : 0 ≤ C₀ := (CmLe_nonneg hP hZ1_cm).trans hC0_z1; positivity
        have hZ_cm3 : ∀ s ∈ Icc (lv.se lamf) 0, CmLe S.P 3 (Z_ref s) δ_J := fun s hs => by
          have hZb := CmLe_mono_m (by omega : 3 ≤ m_s) (ho.Zb_bd s (hJ_sub hs)).2.2
          have hZp_eq : ∀ r ∈ (univ : Set ℝ) ×ˢ S.P.E,
              Zp s r = lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv r +
                (Zp s r - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv r) := fun r _ => by ring
          have hZp := CmLe_mono_m (by omega : 3 ≤ m + 2)
            (CmLe_congr (fun r hr => (hZp_eq r hr).symm) (CmLe_add hP (hZ1_s_cm s hs) (hZp_diff_late s hs)))
          have hadd := CmLe_add hP hZb hZp
          rw [← add_assoc] at hadd
          exact CmLe_congr (fun r hr => (restrictE_eq_of_mem hr.2).symm) hadd
        have hlam_J_bd : ∀ s ∈ Icc (lv.se lamf) 0, 0 < cf.lam s ∧ cf.lam s ≤ max 1 (S.lamC + 1) := fun s hs => by
          refine ⟨lt_of_lt_of_le hlam_pos (hcb.2.1 s (hJ_sub hs)).1, ?_⟩
          have hfr := hFreeze s (hJ_sub hs) (hse_15.trans hs.1)
          have hl_pos : 0 < lv.l := hOK.l_eq ▸ Real.rpow_pos_of_pos hLpos _
          have hnn1 : 0 ≤ cf.eta s * cf.lam s := mul_nonneg (by
            have h1 := (hJ.rates.eta_bd s (hJ_sub hs)).1
            have h2 : 0 ≤ cr * √(cf.lam s) / (lv.Q * lv.l ^ 11) := by positivity
            linarith) (hlam_pos.le.trans (hcb.2.1 s (hJ_sub hs)).1)
          have hL28_le : 1 / (2 * lv.L ^ 28) ≤ 1 := by
            rw [div_le_one (by positivity)]; have : (1 : ℝ) ≤ lv.L ^ 28 := one_le_pow₀ hL1; linarith
          have habs : |cf.lam s - lamf| ≤ 1 := by linarith [abs_nonneg (cf.Bhat s), abs_nonneg (cf.B s)]
          have hle : cf.lam s ≤ S.lamC + 1 := by linarith [(abs_le.mp habs).2, hT.lt]
          exact hle.trans (le_max_right _ _)
        exact hVelCont (Icc (lv.se lamf) 0) d (max 1 (S.lamC + 1)) δ_J cf.lam Z_ref hd_hi (le_max_left _ _) hδJ_nn hZ_vt_J
          (hlam_c.mono hJ_sub) hlam_J_bd
          (hZ_c1.continuousOn.mono (Set.prod_mono hJ_sub subset_rfl)) hZ_cm3 p ⟨mem_univ _, hp⟩
      have hunion : Icc cf.s0 (lv.se lamf) ∪ Icc (lv.se lamf) 0 = Icc cf.s0 0 :=
        Icc_union_Icc_eq_Icc hs0_lt_se.le hse_le
      have hV_c : ContinuousOn (fun s => graphVel ϱ (some d) S.P (cf.lam s) (Z_ref s) p) (Icc cf.s0 0) := by
        rw [← hunion]; exact hV_I.union_of_isClosed hV_J isClosed_Icc isClosed_Icc
      have hZp_c : ContinuousOn (fun s => Z_ref s p) (Icc cf.s0 0) :=
        ((ho.Zb_c1.continuousOn.add hZp_c1.continuousOn).comp
          (continuousOn_id.prodMk continuousOn_const)
          fun s hs => ⟨hs, ⟨mem_univ _, hp⟩⟩).congr fun s _ => restrictE_eq_of_mem hp
      have hΦ_ev_c : Continuous (fun a : ℝ × (ℝ × ℝ) => Φ_ext a.1 a.2) := by
        have hcomp := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) (ℝ × ℝ) Fin.elim0).continuous.comp
          (hΦ_cont 0 (Nat.zero_le _))
        exact hcomp.congr fun a => by simp [iteratedFDeriv_zero_apply]
      have hΦp_c : ContinuousOn (fun s => Φ_ext s (p.1, p.2 + Z_ref s p)) (Icc cf.s0 0) :=
        continuousOn_comp_graph hΦ_ev_c hZp_c
      obtain ⟨hdt_c, hdx_c⟩ := contDiffOn_one_derivs_continuousOn hP hs0_neg hZ_c1 ⟨mem_univ _, hp⟩
      have hres_c : ContinuousOn (fun s => x.res ϱ (some d) S.P s p) (Icc cf.s0 0) := by
        have hC_c : ContinuousOn (fun s => (graphVel ϱ (some d) S.P (cf.lam s) (Z_ref s) p).2 +
            (Φ_ext s (p.1, p.2 + Z_ref s p)).2) (Icc cf.s0 0) :=
          (continuous_snd.comp_continuousOn hV_c).add (continuous_snd.comp_continuousOn hΦp_c)
        have hA_c : ContinuousOn (fun s => (graphVel ϱ (some d) S.P (cf.lam s) (Z_ref s) p).1 +
            cf.Bhat s * (p.2 + Z_ref s p) + (Φ_ext s (p.1, p.2 + Z_ref s p)).1) (Icc cf.s0 0) :=
          ((continuous_fst.comp_continuousOn hV_c).add
            (hJ.rates.Bhat_cont.mul (continuousOn_const.add hZp_c))).add
            (continuous_fst.comp_continuousOn hΦp_c)
        exact (hC_c.sub ((hlam_c.mul hA_c).mul hdx_c)).sub hdt_c
      exact hres_c.aestronglyMeasurable measurableSet_Icc
  -- 8. Oddness
  have hodd : ∀ s ∈ Icc cf.s0 0, OddGraph (Z_ref s) ∧ ∀ p, Φ_ext s (-p) = -Φ_ext s p := fun s hs => by
    constructor
    · refine OddGraph_restrictE fun p => ?_
      rw [(ho.Zb_bd s hs).2.1 p, (hZp_per s hs).2 p]; ring
    · intro p
      dsimp only [Φ_ext]
      rw [clampS_eq_self hs, (ho.Φ_smooth s hs).2.2 p, (hΨ_per s).2 p]
      abel
  exact ⟨⟨hJ.rates, hearly, hlate, hZ_c1, hΦ_cont, hres_src, hres_bd⟩, hodd⟩

/-! ### 3. `RefData.Tendsto` verification (via `VelCont` + `CmLe_comp_field_sub` + `HmLe_of_CmLe_N`) -/

private lemma graphF_diff_arith (m : ℕ) {M ε K_prod K0 M_lam M_Z ε_V ε_Φ ε_Z ε_lam : ℝ}
    (hM1 : 1 ≤ M) (hε0 : 0 ≤ ε) (hKp1 : 1 ≤ K_prod) (hK0_ge1 : 1 ≤ K0)
    (hMl : 0 ≤ M_lam) (hMZ : 0 ≤ M_Z) (hεΦ : 0 ≤ ε_Φ) (hεZ : 0 ≤ ε_Z) (hεl : 0 ≤ ε_lam)
    (hMl_M : M_lam ≤ M) (hMZ_M : M_Z ≤ M) (hεV_le : ε_V ≤ ε)
    (hεΦZ_le : ε_Φ + ε_Z ≤ ε) (hεl_le : ε_lam ≤ ε) (hεZ_le : ε_Z ≤ ε) :
    ε_V + K_prod ^ 2 * K0 * M ^ m * (ε_Φ + ε_Z) +
      (ε_lam * (K_prod * (4 * K0 * M ^ (m + 1)) * M_Z) +
        M_lam * (K_prod * (4 * K_prod ^ 2 * K0 * M ^ (m + 1) * ε) * M_Z) +
        M_lam * (K_prod * (4 * K0 * M ^ (m + 1)) * ε_Z)) ≤
      64 * K_prod ^ 3 * K0 ^ 2 * M ^ (m + 3) * ε := by
  have hKp2 : K_prod ≤ K_prod ^ 3 := le_self_pow₀ hKp1 (by norm_num)
  have hKp23 : K_prod ^ 2 ≤ K_prod ^ 3 := pow_le_pow_right₀ hKp1 (by norm_num)
  have hK02 : K0 ≤ K0 ^ 2 := le_self_pow₀ hK0_ge1 (by norm_num)
  have hMpow : M ^ (m + 1) * M * M = M ^ (m + 3) := by ring
  have hMm_le : M ^ m ≤ M ^ (m + 3) := pow_le_pow_right₀ hM1 (by omega)
  have hM2_le : M ^ (m + 2) ≤ M ^ (m + 3) := pow_le_pow_right₀ hM1 (by omega)
  have h1 : ε_V ≤ K_prod ^ 3 * K0 ^ 2 * M ^ (m + 3) * ε := by
    have hc : 1 ≤ K_prod ^ 3 * K0 ^ 2 * M ^ (m + 3) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hKp1) (one_le_pow₀ hK0_ge1)) (one_le_pow₀ hM1)
    exact hεV_le.trans (le_mul_of_one_le_left hε0 hc)
  have h2 : K_prod ^ 2 * K0 * M ^ m * (ε_Φ + ε_Z) ≤ K_prod ^ 3 * K0 ^ 2 * M ^ (m + 3) * ε := by gcongr
  have h3 : ε_lam * (K_prod * (4 * K0 * M ^ (m + 1)) * M_Z) ≤ 4 * K_prod ^ 3 * K0 ^ 2 * M ^ (m + 3) * ε := by
    have : M ^ (m + 1) * M = M ^ (m + 2) := by ring
    calc ε_lam * (K_prod * (4 * K0 * M ^ (m + 1)) * M_Z)
        = 4 * K_prod * K0 * (M ^ (m + 1) * M_Z) * ε_lam := by ring
      _ ≤ 4 * K_prod ^ 3 * K0 ^ 2 * (M ^ (m + 1) * M) * ε := by gcongr
      _ = 4 * K_prod ^ 3 * K0 ^ 2 * M ^ (m + 2) * ε := by rw [this]
      _ ≤ 4 * K_prod ^ 3 * K0 ^ 2 * M ^ (m + 3) * ε := by gcongr
  have h4 : M_lam * (K_prod * (4 * K_prod ^ 2 * K0 * M ^ (m + 1) * ε) * M_Z) ≤ 4 * K_prod ^ 3 * K0 ^ 2 * M ^ (m + 3) * ε := by
    calc M_lam * (K_prod * (4 * K_prod ^ 2 * K0 * M ^ (m + 1) * ε) * M_Z)
        = 4 * K_prod ^ 3 * K0 * (M ^ (m + 1) * M_lam * M_Z) * ε := by ring
      _ ≤ 4 * K_prod ^ 3 * K0 ^ 2 * (M ^ (m + 1) * M * M) * ε := by gcongr
      _ = 4 * K_prod ^ 3 * K0 ^ 2 * M ^ (m + 3) * ε := by rw [hMpow]
  have h5 : M_lam * (K_prod * (4 * K0 * M ^ (m + 1)) * ε_Z) ≤ 4 * K_prod ^ 3 * K0 ^ 2 * M ^ (m + 3) * ε := by
    have : M ^ (m + 1) * M = M ^ (m + 2) := by ring
    calc M_lam * (K_prod * (4 * K0 * M ^ (m + 1)) * ε_Z)
        = 4 * K_prod * K0 * (M ^ (m + 1) * M_lam) * ε_Z := by ring
      _ ≤ 4 * K_prod ^ 3 * K0 ^ 2 * (M ^ (m + 1) * M) * ε := by gcongr
      _ = 4 * K_prod ^ 3 * K0 ^ 2 * M ^ (m + 2) * ε := by rw [this]
      _ ≤ 4 * K_prod ^ 3 * K0 ^ 2 * M ^ (m + 3) * ε := by gcongr
  have hnn : 0 ≤ K_prod ^ 3 * K0 ^ 2 * M ^ (m + 3) * ε := by positivity
  linarith

set_option maxHeartbeats 400000 in
/-- Spatial `C^{m-1}` difference bound for `graphF ϱ (some d)` and `graphF ϱ none` in `(λ, B̂, Φ, Z)`. -/
private lemma graphF_diff_cm_of_vel {P : Profile} (hP : P.IsStrip) (m : ℕ) (hm : 8 ≤ m) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (lam₁ lam₂ Bhat₁ Bhat₂ : ℝ) (Φ₁ Φ₂ : ℝ × ℝ → ℝ × ℝ) (Z₁ Z₂ : ℝ × ℝ → ℝ)
        (V₁ V₂ : ℝ × ℝ → ℝ × ℝ) (M_lam M_B M_V M_Φ M_Z ε_lam ε_B ε_V ε_Φ ε_Z : ℝ),
        0 ≤ M_lam → 0 ≤ M_B → 0 ≤ M_V → 0 ≤ M_Φ → 0 ≤ M_Z →
        0 ≤ ε_lam → 0 ≤ ε_B → 0 ≤ ε_V → 0 ≤ ε_Φ → 0 ≤ ε_Z →
        |lam₁| ≤ M_lam → |lam₂| ≤ M_lam → |lam₁ - lam₂| ≤ ε_lam →
        |Bhat₁| ≤ M_B → |Bhat₂| ≤ M_B → |Bhat₁ - Bhat₂| ≤ ε_B →
        CmLe2 P (m - 1) V₁ M_V → CmLe2 P (m - 1) V₂ M_V →
        CmLe2 P (m - 1) (fun q => V₁ q - V₂ q) ε_V →
        FieldCmLe m Φ₁ M_Φ → FieldCmLe m Φ₂ M_Φ → FieldCmLe m (fun q => Φ₁ q - Φ₂ q) ε_Φ →
        CmLe P m Z₁ M_Z → CmLe P m Z₂ M_Z → CmLe P m (fun q => Z₁ q - Z₂ q) ε_Z →
        CmLe P (m - 1)
          (fun q =>
            ((V₁ q).2 + (Φ₁ (q.1, q.2 + Z₁ q)).2 -
              lam₁ * ((V₁ q).1 + Bhat₁ * (q.2 + Z₁ q) + (Φ₁ (q.1, q.2 + Z₁ q)).1) * deriv (fun x => Z₁ (x, q.2)) q.1) -
            ((V₂ q).2 + (Φ₂ (q.1, q.2 + Z₂ q)).2 -
              lam₂ * ((V₂ q).1 + Bhat₂ * (q.2 + Z₂ q) + (Φ₂ (q.1, q.2 + Z₂ q)).1) * deriv (fun x => Z₂ (x, q.2)) q.1))
          (K * (1 + M_lam + M_B + M_V + M_Φ + M_Z) ^ (m + 3) * (ε_lam + ε_B + ε_V + ε_Φ + ε_Z)) := by
  obtain ⟨C_cf, hC_cf, hComp⟩ := CmLe_comp_field hP (m - 1)
  obtain ⟨C_cs, hC_cs, hCompSub⟩ := CmLe_comp_field_sub hP (m - 1)
  have hhi_nn : 0 ≤ P.hi := (hP.lo_pos.trans hP.lo_lt_hi).le
  have hY_cm : CmLe P (m - 1) (fun q : ℝ × ℝ => q.2) (max 1 P.hi) := by
    refine ⟨contDiffOn_snd, fun i _ q hq => ?_⟩
    have hUD := uniqueDiffOn_univ_prod_E hP
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hUD contDiffAt_snd hq]
    rcases i with _ | _ | k
    · simp [norm_iteratedFDeriv_zero, hq.2.2.trans (le_max_right 1 P.hi)]
    · change ‖iteratedFDeriv ℝ 1 (⇑(ContinuousLinearMap.snd ℝ ℝ ℝ)) q‖ ≤ max 1 P.hi
      rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
      exact (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
        simp [Prod.norm_def]).trans (le_max_left 1 P.hi)
    · have h0 : iteratedFDeriv ℝ (k + 2) (fun q : ℝ × ℝ => q.2) q = 0 := by
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
        have hf : fderiv ℝ (fun p : ℝ × ℝ => p.2) = fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ := by
          funext p; exact (ContinuousLinearMap.snd ℝ ℝ ℝ).fderiv
        rw [hf]
        simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, map_zero]
      rw [h0, norm_zero]; exact le_trans zero_le_one (le_max_left 1 P.hi)
  let K_prod : ℝ := (2 : ℝ) ^ (m - 1)
  let K0 : ℝ := max 1 (max C_cf (max C_cs (max 1 P.hi)))
  let K : ℝ := 64 * K_prod ^ 3 * K0 ^ 2
  refine ⟨K, by dsimp only [K, K_prod, K0]; positivity, fun lam₁ lam₂ Bhat₁ Bhat₂ Φ₁ Φ₂ Z₁ Z₂ V₁ V₂
    M_lam M_B M_V M_Φ M_Z ε_lam ε_B ε_V ε_Φ ε_Z
    hMl hMB hMV hMΦ hMZ hεl hεB hεV hεΦ hεZ
    hl1 hl2 hdl hB1 hB2 hdB hV1 hV2 hdV hΦ1 hΦ2 hdΦ hZ1 hZ2 hdZ => ?_⟩
  let M : ℝ := 1 + M_lam + M_B + M_V + M_Φ + M_Z
  let ε : ℝ := ε_lam + ε_B + ε_V + ε_Φ + ε_Z
  have hM1 : 1 ≤ M := by dsimp only [M]; linarith
  have hε0 : 0 ≤ ε := by dsimp only [ε]; linarith
  have hZ1_m1 : CmLe P (m - 1) Z₁ M_Z := CmLe_mono_m (by omega) hZ1
  have hZ2_m1 : CmLe P (m - 1) Z₂ M_Z := CmLe_mono_m (by omega) hZ2
  have hdZ_m1 : CmLe P (m - 1) (fun q => Z₁ q - Z₂ q) ε_Z := CmLe_mono_m (by omega) hdZ
  -- Composition bounds for `Φ_i(q.1, q.2 + Z_i q)` and their difference
  have hΦ1_c := hComp Φ₁ Z₁ M_Φ M_Z hMΦ hMZ (FieldCmLe_mono_m (by omega) hΦ1) hZ1_m1
  have hΦ2_c := hComp Φ₂ Z₂ M_Φ M_Z hMΦ hMZ (FieldCmLe_mono_m (by omega) hΦ2) hZ2_m1
  have hΦd_c1 := hComp (fun q => Φ₁ q - Φ₂ q) Z₁ ε_Φ M_Z hεΦ hMZ (FieldCmLe_mono_m (by omega) hdΦ) hZ1_m1
  have hΦd_c2 : CmLe2 P (m - 1) (fun q => Φ₂ (q.1, q.2 + Z₁ q) - Φ₂ (q.1, q.2 + Z₂ q))
      (C_cs * M_Φ * (1 + M_Z + ε_Z) ^ (m - 1) * ε_Z) := by
    have h1 := hCompSub Φ₂ Z₂ (fun q => Z₁ q - Z₂ q) M_Φ M_Z ε_Z hMΦ hMZ hεZ
      (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)]) hZ2_m1 hdZ_m1
    exact ⟨CmLe_congr (fun q _ => by simp only [Prod.fst_sub]; ring_nf) h1.1,
      CmLe_congr (fun q _ => by simp only [Prod.snd_sub]; ring_nf) h1.2⟩
  -- Wait: bound `1 + M_Z + ε_Z` by `1 + M_Z + 2 * M_Z ≤ 3 * M` (since `CmLe P (m-1) (Z₁ - Z₂) (2 * M_Z)`!)
  -- Even simpler: replace `hCompSub` with `min ε_Z (2 * M_Z)` OR note we actually only need `ε_Z ≤ 2 * M_Z`?
  -- Actually `hΦd_c2` uses `Z₁ - Z₂`, whose `CmLe` is ALSO `≤ M_Z + M_Z = 2 * M_Z` by `CmLe_sub hP hZ1_m1 hZ2_m1`!
  -- Wait: in `hCompSub`, `B₂` appears BOTH in `(1 + B₁ + B₂)^(m-1)` AND outside as `* B₂`!
  -- So if `ε_Z > 2 * M_Z`, then `min ε_Z (2 * M_Z) = 2 * M_Z ≤ ε_Z`, AND `CmLe P (m-1) (Z₁ - Z₂) (min ε_Z (2 * M_Z))` STILL HOLDS!
  let ε_Z' : ℝ := min ε_Z (2 * M_Z)
  have hεZ'_nn : 0 ≤ ε_Z' := le_min hεZ (by linarith)
  have hdZ_m1' : CmLe P (m - 1) (fun q => Z₁ q - Z₂ q) ε_Z' := by
    dsimp only [ε_Z']
    by_cases hle : ε_Z ≤ 2 * M_Z
    · rwa [min_eq_left hle]
    · rw [min_eq_right (le_of_not_ge hle)]
      have := CmLe_sub hP hZ1_m1 hZ2_m1; rwa [two_mul]
  have hΦd_c2' : CmLe2 P (m - 1) (fun q => Φ₂ (q.1, q.2 + Z₁ q) - Φ₂ (q.1, q.2 + Z₂ q))
      (C_cs * M_Φ * (1 + M_Z + ε_Z') ^ (m - 1) * ε_Z') := by
    have h1 := hCompSub Φ₂ Z₂ (fun q => Z₁ q - Z₂ q) M_Φ M_Z ε_Z' hMΦ hMZ hεZ'_nn
      (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)]) hZ2_m1 hdZ_m1'
    exact ⟨CmLe_congr (fun q _ => by simp only [Prod.fst_sub]; ring_nf) h1.1,
      CmLe_congr (fun q _ => by simp only [Prod.snd_sub]; ring_nf) h1.2⟩
  have h1MZ : 1 + M_Z + ε_Z' ≤ 3 * M := by
    have : ε_Z' ≤ 2 * M_Z := min_le_right _ _
    dsimp only [M]; linarith
  have hΦd_bd1 : C_cf * ε_Φ * (1 + M_Z) ^ (m - 1) ≤ K0 * (3 * M) ^ (m - 1) * ε_Φ := by
    have h1 : C_cf ≤ K0 := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : 1 + M_Z ≤ 3 * M := by dsimp only [M]; linarith
    calc C_cf * ε_Φ * (1 + M_Z) ^ (m - 1)
        = C_cf * (1 + M_Z) ^ (m - 1) * ε_Φ := by ring
      _ ≤ K0 * (3 * M) ^ (m - 1) * ε_Φ := by gcongr
  have hΦd_bd2 : C_cs * M_Φ * (1 + M_Z + ε_Z') ^ (m - 1) * ε_Z' ≤ K0 * M * (3 * M) ^ (m - 1) * ε_Z := by
    have h1 : C_cs ≤ K0 := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h2 : M_Φ ≤ M := by dsimp only [M]; linarith
    have h3 : ε_Z' ≤ ε_Z := min_le_left _ _
    gcongr
  -- Wait: `(3 * M)^(m-1) = 3^(m-1) * M^(m-1)` — oops, `K` has `K_prod^3 = 8^(m-1) ≥ 3^(m-1)`!
  have h3pow : (3 : ℝ) ^ (m - 1) ≤ K_prod ^ 2 := by
    dsimp only [K_prod]; rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hΦd_tot : CmLe2 P (m - 1) (fun q => Φ₁ (q.1, q.2 + Z₁ q) - Φ₂ (q.1, q.2 + Z₂ q))
      (K_prod ^ 2 * K0 * M ^ m * (ε_Φ + ε_Z)) := by
    have h1 := CmLe_add hP (CmLe_mono_C hΦd_bd1 hΦd_c1.1) (CmLe_mono_C hΦd_bd2 hΦd_c2'.1)
    have h2 := CmLe_add hP (CmLe_mono_C hΦd_bd1 hΦd_c1.2) (CmLe_mono_C hΦd_bd2 hΦd_c2'.2)
    have hle : K0 * (3 * M) ^ (m - 1) * ε_Φ + K0 * M * (3 * M) ^ (m - 1) * ε_Z ≤
        K_prod ^ 2 * K0 * M ^ m * (ε_Φ + ε_Z) := by
      have hM_pow : M * M ^ (m - 1) = M ^ m := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
      have hM_le : M ^ (m - 1) ≤ M ^ m := pow_le_pow_right₀ hM1 (by omega)
      have h3m : (3 * M) ^ (m - 1) ≤ K_prod ^ 2 * M ^ (m - 1) := by rw [mul_pow]; gcongr
      calc K0 * (3 * M) ^ (m - 1) * ε_Φ + K0 * M * (3 * M) ^ (m - 1) * ε_Z
          ≤ K0 * (K_prod ^ 2 * M ^ (m - 1)) * ε_Φ + K0 * M * (K_prod ^ 2 * M ^ (m - 1)) * ε_Z := by
            have hK0_nn : 0 ≤ K0 := by dsimp only [K0]; positivity
            gcongr
        _ ≤ K0 * (K_prod ^ 2 * M ^ m) * ε_Φ + K0 * (K_prod ^ 2 * (M * M ^ (m - 1))) * ε_Z := by
            have hK0_nn : 0 ≤ K0 := by dsimp only [K0]; positivity
            have h1' : K0 * (K_prod ^ 2 * M ^ (m - 1)) * ε_Φ ≤ K0 * (K_prod ^ 2 * M ^ m) * ε_Φ := by gcongr
            linarith
        _ = K_prod ^ 2 * K0 * M ^ m * (ε_Φ + ε_Z) := by rw [hM_pow]; ring
    exact ⟨CmLe_congr (fun q _ => by simp only [Prod.fst_sub]; ring) (CmLe_mono_C hle h1),
      CmLe_congr (fun q _ => by simp only [Prod.snd_sub]; ring) (CmLe_mono_C hle h2)⟩
  -- Bounds on `A₁, A₂` and `A₁ - A₂`
  let A₁ : ℝ × ℝ → ℝ := fun q => (V₁ q).1 + Bhat₁ * (q.2 + Z₁ q) + (Φ₁ (q.1, q.2 + Z₁ q)).1
  let A₂ : ℝ × ℝ → ℝ := fun q => (V₂ q).1 + Bhat₂ * (q.2 + Z₂ q) + (Φ₂ (q.1, q.2 + Z₂ q)).1
  have hK0_ge1 : 1 ≤ K0 := le_max_left _ _
  have hY_K0 : CmLe P (m - 1) (fun q : ℝ × ℝ => q.2) K0 :=
    CmLe_mono_C ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hY_cm
  have hA_bd_gen : ∀ (Bhat : ℝ) (V Φ : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → ℝ),
      |Bhat| ≤ M_B → CmLe2 P (m - 1) V M_V →
      CmLe2 P (m - 1) (fun q => Φ (q.1, q.2 + Z q)) (C_cf * M_Φ * (1 + M_Z) ^ (m - 1)) →
      CmLe P (m - 1) Z M_Z →
      CmLe P (m - 1) (fun q => (V q).1 + Bhat * (q.2 + Z q) + (Φ (q.1, q.2 + Z q)).1)
        (4 * K0 * M ^ (m + 1)) := by
    intro Bhat V Φ Z hB hV hΦc hZ
    have hBZ : CmLe P (m - 1) (fun q => Bhat * (q.2 + Z q)) (M_B * (K0 + M_Z)) :=
      CmLe_mono_C (mul_le_mul_of_nonneg_right hB (by linarith)) (CmLe_smul hP (CmLe_add hP hY_K0 hZ))
    have hΦ' : CmLe P (m - 1) (fun q => (Φ (q.1, q.2 + Z q)).1) (K0 * M ^ m) := by
      refine CmLe_mono_C ?_ hΦc.1
      have h1 : C_cf ≤ K0 := (le_max_left _ _).trans (le_max_right _ _)
      have h2 : M_Φ ≤ M := by dsimp only [M]; linarith
      have h3 : 1 + M_Z ≤ M := by dsimp only [M]; linarith
      have h4 : M * M ^ (m - 1) = M ^ m := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
      calc C_cf * M_Φ * (1 + M_Z) ^ (m - 1) ≤ K0 * M * M ^ (m - 1) := by gcongr
        _ = K0 * M ^ m := by rw [mul_assoc, h4]
    refine CmLe_mono_C ?_ (CmLe_add hP (CmLe_add hP hV.1 hBZ) hΦ')
    have hMV_le : M_V ≤ K0 * M ^ (m + 1) := by
      have h1 : M_V ≤ M := by dsimp only [M]; linarith
      have h2 : M ≤ M ^ (m + 1) := le_self_pow₀ hM1 (by omega)
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ M) (m + 1)]
    have hBZ_le : M_B * (K0 + M_Z) ≤ 2 * K0 * M ^ (m + 1) := by
      have h1 : M_B ≤ M := by dsimp only [M]; linarith
      have h2 : K0 + M_Z ≤ 2 * K0 * M := by nlinarith [show M_Z ≤ M by dsimp only [M]; linarith]
      have h4 : M ^ 2 ≤ M ^ (m + 1) := pow_le_pow_right₀ hM1 (by omega)
      calc M_B * (K0 + M_Z) ≤ M * (2 * K0 * M) := mul_le_mul h1 h2 (by linarith) (by linarith)
        _ = 2 * K0 * M ^ 2 := by ring
        _ ≤ 2 * K0 * M ^ (m + 1) := by gcongr
    have hΦ_le : K0 * M ^ m ≤ K0 * M ^ (m + 1) := by
      have : M ^ m ≤ M ^ (m + 1) := pow_le_pow_right₀ hM1 (by omega)
      gcongr
    linarith
  have hA1_bd : CmLe P (m - 1) A₁ (4 * K0 * M ^ (m + 1)) := hA_bd_gen Bhat₁ V₁ Φ₁ Z₁ hB1 hV1 hΦ1_c hZ1_m1
  have hA2_bd : CmLe P (m - 1) A₂ (4 * K0 * M ^ (m + 1)) := hA_bd_gen Bhat₂ V₂ Φ₂ Z₂ hB2 hV2 hΦ2_c hZ2_m1
  have hAd_bd : CmLe P (m - 1) (fun q => A₁ q - A₂ q) (4 * K_prod ^ 2 * K0 * M ^ (m + 1) * ε) := by
    have hBZ_diff : CmLe P (m - 1) (fun q => Bhat₁ * (q.2 + Z₁ q) - Bhat₂ * (q.2 + Z₂ q))
        (ε_B * (K0 + M_Z) + M_B * ε_Z) := by
      have h1 : CmLe P (m - 1) (fun q => (Bhat₁ - Bhat₂) * (q.2 + Z₁ q)) (ε_B * (K0 + M_Z)) :=
        CmLe_mono_C (mul_le_mul_of_nonneg_right hdB (by linarith)) (CmLe_smul hP (CmLe_add hP hY_K0 hZ1_m1))
      have h2 : CmLe P (m - 1) (fun q => Bhat₂ * (Z₁ q - Z₂ q)) (M_B * ε_Z) :=
        CmLe_mono_C (mul_le_mul_of_nonneg_right hB2 hεZ) (CmLe_smul hP hdZ_m1)
      exact CmLe_congr (fun q _ => by ring) (CmLe_add hP h1 h2)
    have hcomb := CmLe_add hP (CmLe_add hP hdV.1 hBZ_diff) hΦd_tot.1
    refine CmLe_congr (fun q _ => by dsimp only [A₁, A₂, Prod.fst_sub]; ring) (CmLe_mono_C ?_ hcomb)
    have hKp1 : 1 ≤ K_prod ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have hMpow1 : 1 ≤ M ^ (m + 1) := one_le_pow₀ hM1
    have hMm : M ^ m ≤ M ^ (m + 1) := pow_le_pow_right₀ hM1 (by omega)
    have h1 : ε_V ≤ K_prod ^ 2 * K0 * M ^ (m + 1) * ε := by
      have hle : ε_V ≤ ε := by dsimp only [ε]; linarith
      have hc : 1 ≤ K_prod ^ 2 * K0 * M ^ (m + 1) := by nlinarith [one_le_mul_of_one_le_of_one_le hKp1 hK0_ge1]
      exact hle.trans (le_mul_of_one_le_left hε0 hc)
    have h2 : ε_B * (K0 + M_Z) + M_B * ε_Z ≤ 2 * K_prod ^ 2 * K0 * M ^ (m + 1) * ε := by
      have hKZ : K0 + M_Z ≤ 2 * K0 * M := by nlinarith [show M_Z ≤ M by dsimp only [M]; linarith]
      have hM_le : M ≤ M ^ (m + 1) := le_self_pow₀ hM1 (by omega)
      have hMB_le : M_B ≤ K0 * M ^ (m + 1) := by
        have : M_B ≤ M := by dsimp only [M]; linarith
        nlinarith
      have hεB_le : ε_B ≤ ε := by dsimp only [ε]; linarith
      have hεZ_le : ε_Z ≤ ε := by dsimp only [ε]; linarith
      have h2a : ε_B * (K0 + M_Z) ≤ 2 * K0 * M ^ (m + 1) * ε_B := by
        calc ε_B * (K0 + M_Z) ≤ ε_B * (2 * K0 * M) := mul_le_mul_of_nonneg_left hKZ hεB
          _ = 2 * K0 * M * ε_B := by ring
          _ ≤ 2 * K0 * M ^ (m + 1) * ε_B := by gcongr
      have h2b : M_B * ε_Z ≤ 2 * K0 * M ^ (m + 1) * ε_Z := by
        calc M_B * ε_Z ≤ K0 * M ^ (m + 1) * ε_Z := mul_le_mul_of_nonneg_right hMB_le hεZ
          _ ≤ 2 * K0 * M ^ (m + 1) * ε_Z := by nlinarith [show 0 ≤ K0 * M ^ (m + 1) * ε_Z by positivity]
      have hsum : 2 * K0 * M ^ (m + 1) * ε_B + 2 * K0 * M ^ (m + 1) * ε_Z ≤ 2 * K0 * M ^ (m + 1) * ε := by
        have : ε_B + ε_Z ≤ ε := by dsimp only [ε]; linarith
        calc _ = 2 * K0 * M ^ (m + 1) * (ε_B + ε_Z) := by ring
          _ ≤ 2 * K0 * M ^ (m + 1) * ε := by gcongr
      have hmul : 2 * K0 * M ^ (m + 1) * ε ≤ 2 * K_prod ^ 2 * K0 * M ^ (m + 1) * ε := by
        calc 2 * K0 * M ^ (m + 1) * ε = 1 * (2 * K0 * M ^ (m + 1) * ε) := (one_mul _).symm
          _ ≤ K_prod ^ 2 * (2 * K0 * M ^ (m + 1) * ε) := by gcongr
          _ = 2 * K_prod ^ 2 * K0 * M ^ (m + 1) * ε := by ring
      linarith
    have h3 : K_prod ^ 2 * K0 * M ^ m * (ε_Φ + ε_Z) ≤ K_prod ^ 2 * K0 * M ^ (m + 1) * ε := by
      have : ε_Φ + ε_Z ≤ ε := by dsimp only [ε]; linarith
      gcongr
    linarith
  -- Bounds on `dx Z₁`, `dx Z₂`, `dx (Z₁ - Z₂)`
  have hdx1 : CmLe P (m - 1) (fun q => deriv (fun x => Z₁ (x, q.2)) q.1) M_Z :=
    CmLe_dx hP (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)])
  have hdx2 : CmLe P (m - 1) (fun q => deriv (fun x => Z₂ (x, q.2)) q.1) M_Z :=
    CmLe_dx hP (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)])
  have hdxd : CmLe P (m - 1) (fun q => deriv (fun x => Z₁ (x, q.2)) q.1 - deriv (fun x => Z₂ (x, q.2)) q.1) ε_Z := by
    have h1 := CmLe_dx hP (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] : CmLe P ((m - 1) + 1) (fun q => Z₁ q - Z₂ q) ε_Z)
    refine CmLe_congr (fun q hq => ?_) h1
    have hd1 : DifferentiableAt ℝ (fun x => Z₁ (x, q.2)) q.1 := by
      have hcd := (hZ1.1.of_le (show (1 : WithTop ℕ∞) ≤ (m : ℕ) by exact_mod_cast (by omega : 1 ≤ m))).differentiableOn one_ne_zero (q.1, q.2) hq
      exact (hcd.hasFDerivWithinAt.comp_hasDerivAt q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
        (Filter.Eventually.of_forall fun x : ℝ => (⟨mem_univ x, hq.2⟩ : (x, q.2) ∈ univ ×ˢ P.E))).differentiableAt
    have hd2 : DifferentiableAt ℝ (fun x => Z₂ (x, q.2)) q.1 := by
      have hcd := (hZ2.1.of_le (show (1 : WithTop ℕ∞) ≤ (m : ℕ) by exact_mod_cast (by omega : 1 ≤ m))).differentiableOn one_ne_zero (q.1, q.2) hq
      exact (hcd.hasFDerivWithinAt.comp_hasDerivAt q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
        (Filter.Eventually.of_forall fun x : ℝ => (⟨mem_univ x, hq.2⟩ : (x, q.2) ∈ univ ×ˢ P.E))).differentiableAt
    exact deriv_sub hd1 hd2
  -- Combine `lam₁ A₁ Z₁_x - lam₂ A₂ Z₂_x = (lam₁ - lam₂) A₁ Z₁_x + lam₂ (A₁ - A₂) Z₁_x + lam₂ A₂ (Z₁_x - Z₂_x)`
  have hT1 : CmLe P (m - 1) (fun q => (lam₁ - lam₂) * (A₁ q * deriv (fun x => Z₁ (x, q.2)) q.1))
      (ε_lam * (K_prod * (4 * K0 * M ^ (m + 1)) * M_Z)) :=
    CmLe_mono_C (mul_le_mul_of_nonneg_right hdl (by positivity)) (CmLe_smul hP (CmLe_mul hP hA1_bd hdx1))
  have hT2 : CmLe P (m - 1) (fun q => lam₂ * ((A₁ q - A₂ q) * deriv (fun x => Z₁ (x, q.2)) q.1))
      (M_lam * (K_prod * (4 * K_prod ^ 2 * K0 * M ^ (m + 1) * ε) * M_Z)) :=
    CmLe_mono_C (mul_le_mul_of_nonneg_right hl2 (by positivity)) (CmLe_smul hP (CmLe_mul hP hAd_bd hdx1))
  have hT3 : CmLe P (m - 1) (fun q => lam₂ * (A₂ q * (deriv (fun x => Z₁ (x, q.2)) q.1 - deriv (fun x => Z₂ (x, q.2)) q.1)))
      (M_lam * (K_prod * (4 * K0 * M ^ (m + 1)) * ε_Z)) :=
    CmLe_mono_C (mul_le_mul_of_nonneg_right hl2 (by positivity)) (CmLe_smul hP (CmLe_mul hP hA2_bd hdxd))
  have hall := CmLe_sub hP (CmLe_add hP hdV.2 hΦd_tot.2) (CmLe_add hP (CmLe_add hP hT1 hT2) hT3)
  refine CmLe_congr (fun q _ => by dsimp only [A₁, A₂, Prod.snd_sub]; ring) (CmLe_mono_C ?_ hall)
  -- Elementary bound of all 5 summands by `K * M ^ (m + 3) * ε`
  exact graphF_diff_arith m hM1 hε0 (one_le_pow₀ (by norm_num)) hK0_ge1 hMl hMZ hεΦ hεZ hεl
    (show M_lam ≤ M by dsimp only [M]; linarith)
    (show M_Z ≤ M by dsimp only [M]; linarith)
    (show ε_V ≤ ε by dsimp only [ε]; linarith)
    (show ε_Φ + ε_Z ≤ ε by dsimp only [ε]; linarith)
    (show ε_lam ≤ ε by dsimp only [ε]; linarith)
    (show ε_Z ≤ ε by dsimp only [ε]; linarith)

/-- `CmLe2` bound on the flat full velocity `(stripU P q.2, 0)`. -/
private lemma flatVel_none_CmLe2 {P : Profile} (hP : P.IsStrip) (m : ℕ) :
    ∃ MU : ℝ, 1 ≤ MU ∧ CmLe2 P m (fun q : ℝ × ℝ => (stripU P q.2, (0 : ℝ))) MU := by
  obtain ⟨U_ext, _, MU, _, hMU1, _, _, hU_cd, hU_bd, hU_eq⟩ := WaveZ1.stripP_and_U_smooth hP m
  refine ⟨MU, hMU1, ?_, CmLe_zero P hP m (by linarith)⟩
  let sndL : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hsnd_le : ‖sndL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    simp [sndL, Prod.norm_def, Real.norm_eq_abs]
  have hcomp_cd : ContDiff ℝ (m : ℕ) (U_ext ∘ ⇑sndL) := hU_cd.comp sndL.contDiff
  have hcomp_cm : CmLe P m (U_ext ∘ ⇑sndL) MU := by
    refine CmLe_of_contDiff hP hcomp_cd fun i hi q _ => ?_
    rw [sndL.iteratedFDeriv_comp_right (hU_cd.of_le (show ((i : ℕ) : WithTop ℕ∞) ≤ (m : ℕ) by exact_mod_cast hi)) q (by exact_mod_cast le_rfl)]
    calc ‖(iteratedFDeriv ℝ i U_ext (sndL q)).compContinuousLinearMap fun _ => sndL‖
        ≤ ‖iteratedFDeriv ℝ i U_ext (sndL q)‖ * ∏ _l : Fin i, ‖sndL‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ MU * 1 := by
          refine mul_le_mul ?_ ?_ (by positivity) (by linarith)
          · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
            exact hU_bd i hi _
          · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact (pow_le_pow_left₀ (norm_nonneg _) hsnd_le i).trans (by rw [one_pow])
      _ = MU := mul_one _
  refine CmLe_congr (fun q hq => ?_) hcomp_cm
  exact hU_eq q.2 (abs_le.mp (by linarith [hq.2.2]))

set_option maxHeartbeats 800000 in
/-- `RefData.Tendsto` verification (with opaque `d : ℝ`) from `Coeffs.Tendsto`, `SlowOut.Tendsto`,
`psiField_tendsto`, and `pure_wave`'s `JoinedTendsto`, using separate `(lam_hi, δ_Z, δ_Zp)` bounds
on `𝓘` (large `λ ≤ Q^{3000}`, superpolynomially small `Z`) and `𝒥` (frozen `λ ≤ max 1 (λ_c + 1)`,
`O(L^{-22})` `Z`). -/
lemma refData_tendsto_core (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (m : ℕ) (hm : 8 ≤ m) :
    ∃ ε_vel d₀_vel : ℝ, 0 < ε_vel ∧ 0 < d₀_vel ∧
      ∀ {lv : Level} {lamf cr Cr d : ℝ} {N m_s m_p : ℕ}
        {cfn : ℕ → Coeffs} {cf : Coeffs}
        {on : ℕ → SlowOut} {o : SlowOut}
        {Ψn : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ} {Ψ : ℝ → ℝ × ℝ → ℝ × ℝ}
        {Zpn : ℕ → ℝ → ℝ × ℝ → ℝ} {Zp : ℝ → ℝ × ℝ → ℝ}
        {M_Φ lam_hi_J δ_Z_I δ_Zp_I δ_Z_J δ_Zp_J : ℝ},
        0 < cr → m + 2 ≤ m_s → m + 4 ≤ m_p - 1 →
        1 ≤ lv.L → LevelOK lv → 0 < lamf → 1 ≤ N →
        0 ≤ M_Φ → 1 ≤ lam_hi_J →
        0 ≤ δ_Z_I → 0 ≤ δ_Zp_I → 0 ≤ δ_Z_J → 0 ≤ δ_Zp_J →
        d₀_vel ≤ d →
        (lv.Q ^ (3000 : ℝ)) ^ (m + 1) * δ_Z_I ≤ ε_vel →
        (lv.Q ^ (3000 : ℝ)) ^ (m + 1) * δ_Zp_I ≤ ε_vel →
        lam_hi_J ^ (m + 1) * δ_Z_J ≤ ε_vel →
        lam_hi_J ^ (m + 1) * δ_Zp_J ≤ ε_vel →
        (∀ n, (cfn n).OK cr Cr lv lamf) → cf.OK cr Cr lv lamf →
        (∀ n, (cfn n).s0 < lv.se lamf) → cf.s0 < lv.se lamf →
        (∀ n, ∀ s ∈ Icc (lv.se lamf) 0, (cfn n).lam s ≤ lam_hi_J) →
        (∀ s ∈ Icc (lv.se lamf) 0, cf.lam s ≤ lam_hi_J) →
        (∀ n, ∀ s ∈ Icc (cfn n).s0 0, PerX (N : ℝ) ((on n).Zb s)) →
        (∀ s ∈ Icc cf.s0 0, PerX (N : ℝ) (o.Zb s)) →
        (∀ n, ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => (on n).Zb a.1 a.2) (Icc (cfn n).s0 0 ×ˢ (univ ×ˢ S.P.E))) →
        ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => o.Zb a.1 a.2) (Icc cf.s0 0 ×ˢ (univ ×ˢ S.P.E)) →
        (∀ n, ∀ s ∈ Icc (cfn n).s0 0, PerX 1 (Zpn n s)) →
        (∀ s ∈ Icc cf.s0 0, PerX 1 (Zp s)) →
        (∀ n, ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Zpn n a.1 a.2) (Icc (cfn n).s0 0 ×ˢ (univ ×ˢ S.P.E))) →
        ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Zp a.1 a.2) (Icc cf.s0 0 ×ˢ (univ ×ˢ S.P.E)) →
        (∀ n, IsGraphSol ϱ none S.P (Icc (cfn n).s0 0) (cfn n).lam (cfn n).Bhat (fun _ _ => 0) (Zpn n)) →
        IsGraphSol ϱ none S.P (Icc cf.s0 0) cf.lam cf.Bhat (fun _ _ => 0) Zp →
        (∀ n, ∀ s ∈ Icc (cfn n).s0 0, PerX (N : ℝ) ((on n).Φ s) ∧ PerX (N : ℝ) (Ψn n s) ∧
          FieldCmLe (m + 2) (fun p => (on n).Φ s p + Ψn n s p) M_Φ) →
        (∀ s ∈ Icc cf.s0 0, PerX (N : ℝ) (o.Φ s) ∧ PerX (N : ℝ) (Ψ s) ∧
          FieldCmLe (m + 2) (fun p => o.Φ s p + Ψ s p) M_Φ) →
        (∀ n, ∀ s ∈ Icc (cfn n).s0 (lv.se lamf), CmLe S.P (m + 2) (fun p => (on n).Zb s p + Zpn n s p) δ_Z_I) →
        (∀ s ∈ Icc cf.s0 (lv.se lamf), CmLe S.P (m + 2) (fun p => o.Zb s p + Zp s p) δ_Z_I) →
        (∀ n, ∀ s ∈ Icc (cfn n).s0 (lv.se lamf), CmLe S.P (m + 2) (Zpn n s) δ_Zp_I) →
        (∀ s ∈ Icc cf.s0 (lv.se lamf), CmLe S.P (m + 2) (Zp s) δ_Zp_I) →
        (∀ n, ∀ s ∈ Icc (lv.se lamf) 0, CmLe S.P (m + 2) (fun p => (on n).Zb s p + Zpn n s p) δ_Z_J) →
        (∀ s ∈ Icc (lv.se lamf) 0, CmLe S.P (m + 2) (fun p => o.Zb s p + Zp s p) δ_Z_J) →
        (∀ n, ∀ s ∈ Icc (lv.se lamf) 0, CmLe S.P (m + 2) (Zpn n s) δ_Zp_J) →
        (∀ s ∈ Icc (lv.se lamf) 0, CmLe S.P (m + 2) (Zp s) δ_Zp_J) →
        Coeffs.Tendsto (lv.se lamf) cfn cf →
        (∀ ε > 0, ∃ n₀, ∀ n ≥ n₀,
          (∀ τ ∈ Icc (0 : ℝ) 1,
            FieldCmLe m_s (fun p => (on n).Φ (timeI (cfn n).s0 (lv.se lamf) τ) p - o.Φ (timeI cf.s0 (lv.se lamf) τ) p) ε ∧
            CmLe S.P m_s (fun p => (on n).Zb (timeI (cfn n).s0 (lv.se lamf) τ) p - o.Zb (timeI cf.s0 (lv.se lamf) τ) p) ε ∧
            CmLe S.P m_s (fun p => derivWithin (fun σ => (on n).Zb σ p) (Icc (cfn n).s0 0) (timeI (cfn n).s0 (lv.se lamf) τ) -
              derivWithin (fun σ => o.Zb σ p) (Icc cf.s0 0) (timeI cf.s0 (lv.se lamf) τ)) ε) ∧
          ∀ s ∈ Icc (lv.se lamf) 0,
            FieldCmLe m_s (fun p => (on n).Φ s p - o.Φ s p) ε ∧
            CmLe S.P m_s (fun p => (on n).Zb s p - o.Zb s p) ε ∧
            CmLe S.P m_s (fun p => derivWithin (fun σ => (on n).Zb σ p) (Icc (cfn n).s0 0) s -
              derivWithin (fun σ => o.Zb σ p) (Icc cf.s0 0) s) ε) →
        (∀ ε > 0, ∃ n₀, ∀ n ≥ n₀,
          (∀ τ ∈ Icc (0 : ℝ) 1,
            FieldCmLe m_s (fun p => Ψn n (timeI (cfn n).s0 (lv.se lamf) τ) p - Ψ (timeI cf.s0 (lv.se lamf) τ) p) ε) ∧
          ∀ s ∈ Icc (lv.se lamf) 0, FieldCmLe m_s (fun p => Ψn n s p - Ψ s p) ε) →
        JoinedTendsto 1 S.P (m_p - 1) (lv.se lamf) (fun n => (cfn n).s0) cf.s0 Zpn Zp →
        let xn : ℕ → RefData := fun n =>
          ⟨cfn n, fun s p => (on n).Φ (clampS (cfn n).s0 s) p + Ψn n s p,
            fun s p => restrictE S.P (fun q => (on n).Zb s q + Zpn n s q) p⟩
        let x : RefData :=
          ⟨cf, fun s p => o.Φ (clampS cf.s0 s) p + Ψ s p,
            fun s p => restrictE S.P (fun q => o.Zb s q + Zp s q) p⟩
        RefData.Tendsto ϱ (some d) (N : ℝ) S.P m (lv.se lamf) xn x := by
  have hP := hS.strip
  obtain ⟨C_vc, ε_vc, d₀_vc, hC_vc, hε_vc, hd₀_vc, hVelCut⟩ := graphVel_cut_sub_both_cm ϱ hP (m - 1) (by omega)
  obtain ⟨C_vn, ε_vn, d₀_vn, hC_vn, hε_vn, hd₀_vn, hVelNone⟩ := graphVel_none_sub_both_cm ϱ hP (m - 1) (by omega)
  obtain ⟨C_sm, ε_sm, d₀_sm, hC_sm, hε_sm, hd₀_sm, hVelSm⟩ := graphVel_smoothV_lam ϱ hP (m - 1) (by omega)
  obtain ⟨C_fl, d₀_fl, hC_fl, hd₀_fl, hFlatDiff⟩ := flatVel_diff_CmLe2 ϱ hP (m - 1) (by omega)
  obtain ⟨MU, hMU1, hFlatNone⟩ := flatVel_none_CmLe2 hP (m - 1)
  obtain ⟨K_gf, hK_gf, hGFDiff⟩ := graphF_diff_cm_of_vel hP m hm
  obtain ⟨C_sob, hC_sob, hSob⟩ := CmLe_of_HmLe hP (m + 2)
  let C_hm : ℝ := (((m - 1 : ℕ) : ℝ) + 1) * √(4 * π * (S.P.hi - S.P.lo))
  have hC_hm : 0 < C_hm := by
    have hhi : 0 < S.P.hi - S.P.lo := sub_pos.mpr hP.lo_lt_hi
    dsimp only [C_hm]; positivity
  have hHm : ∀ (N' : ℝ), 0 < N' → ∀ (f : ℝ × ℝ → ℝ) (M : ℝ), 0 ≤ M → PerX N' f →
      CmLe S.P (m - 1) f M → HmLe N' S.P (m - 1) f (C_hm * √N' * M) := fun N' hN' f M hM hper hcm => by
    have h1 := HmLe_of_CmLe_N hP.lo_pos hP.lo_lt_hi hN' hM hper hcm
    have hhi : 0 ≤ S.P.hi - S.P.lo := sub_nonneg.mpr hP.lo_lt_hi.le
    have hsq : √(4 * π * N' * (S.P.hi - S.P.lo)) = √(4 * π * (S.P.hi - S.P.lo)) * √N' := by
      rw [show 4 * π * N' * (S.P.hi - S.P.lo) = (4 * π * (S.P.hi - S.P.lo)) * N' by ring,
        Real.sqrt_mul (by positivity)]
    rwa [hsq, show (((m - 1 : ℕ) : ℝ) + 1) * (√(4 * π * (S.P.hi - S.P.lo)) * √N') * M =
      C_hm * √N' * M by dsimp only [C_hm]; ring] at h1
  let ε_vel : ℝ := min ε_vc (min ε_vn ε_sm)
  let d₀_vel : ℝ := max 1 (max d₀_vc (max d₀_vn (max d₀_sm d₀_fl)))
  refine ⟨ε_vel, d₀_vel, by dsimp only [ε_vel]; positivity, by dsimp only [d₀_vel]; positivity, ?_⟩
  intro lv lamf cr Cr d N m_s m_p cfn cf on o Ψn Ψ Zpn Zp M_Φ lam_hi_J δ_Z_I δ_Zp_I δ_Z_J δ_Zp_J
    hcr hms hmp hL1 hOK hlam_pos hN1 hMΦ_nn hlamJ1 hδZI_nn hδZpI_nn hδZJ_nn hδZpJ_nn
    hd_ge hδZI_vel hδZpI_vel hδZJ_vel hδZpJ_vel
    hcfn_ok hcf_ok hcfn_s0_lt hcf_s0_lt hlamJn hlamJ0
    hZbn_per hZb_per hZbn_c1 hZb_c1 hZpn_per hZp_per hZpn_c1 hZp_c1
    hZpn_sol hZp_sol hΦn_bd hΦ_bd hZn_bd_I hZ_bd_I hZpn_bd_I hZp_bd_I hZn_bd_J hZ_bd_J hZpn_bd_J hZp_bd_J
    hcf_lim ho_lim hΨ_lim hZp_lim xn x
  have hQ_ge1 : 1 ≤ lv.Q := hOK.Q_eq ▸ Real.one_le_exp (sq_nonneg _)
  have hLpos : 0 < lv.L := by linarith
  have hse_le : lv.se lamf ≤ 0 := by
    unfold Level.se Level.S Level.h; rw [neg_nonpos]; positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hd_pos : 0 < d := lt_of_lt_of_le (by dsimp only [d₀_vel]; positivity) hd_ge
  have hlamI1 : 1 ≤ lv.Q ^ (3000 : ℝ) := Real.one_le_rpow hQ_ge1 (by norm_num)
  let lam_inv : ℝ := max 1 (1 / lamf)
  let M_B : ℝ := max Cr 0 * lv.Q ^ (1500 : ℝ) + 1
  have hMB_nn : 0 ≤ M_B := by dsimp only [M_B]; positivity
  -- Step 1: `CmLe S.P (m + 2)` convergence of `Zpn → Zp` on `𝓘` and `𝒥` via `CmLe_of_HmLe`
  have hZp_cm_lim : ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀,
      (∀ τ ∈ Icc (0 : ℝ) 1,
        CmLe S.P (m + 2) (fun p => Zpn n (timeI (cfn n).s0 (lv.se lamf) τ) p - Zp (timeI cf.s0 (lv.se lamf) τ) p) ε) ∧
      ∀ s ∈ Icc (lv.se lamf) 0, CmLe S.P (m + 2) (fun p => Zpn n s p - Zp s p) ε := by
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := hZp_lim (ε / C_sob) (by positivity)
    refine ⟨n₀, fun n hn => ⟨fun τ hτ => ?_, fun s hs => ?_⟩⟩
    · have hsn : timeI (cfn n).s0 (lv.se lamf) τ ∈ Icc (cfn n).s0 0 := by
        unfold timeI; have hlt := hcfn_s0_lt n
        have h1 : 0 ≤ τ * (lv.se lamf - (cfn n).s0) := mul_nonneg hτ.1 (by linarith)
        have h2 : (1 - τ) * (cfn n).s0 ≤ (1 - τ) * lv.se lamf := mul_le_mul_of_nonneg_left hlt.le (by linarith [hτ.2])
        exact ⟨by linarith, by linarith⟩
      have hs0 : timeI cf.s0 (lv.se lamf) τ ∈ Icc cf.s0 0 := by
        unfold timeI
        have h1 : 0 ≤ τ * (lv.se lamf - cf.s0) := mul_nonneg hτ.1 (by linarith)
        have h2 : (1 - τ) * cf.s0 ≤ (1 - τ) * lv.se lamf := mul_le_mul_of_nonneg_left hcf_s0_lt.le (by linarith [hτ.2])
        exact ⟨by linarith, by linarith⟩
      have hhm := Nonlinear.HmLe_mono_m hmp ((hn₀ n hn).1 τ hτ)
      have hper : PerX 1 (fun p => Zpn n (timeI (cfn n).s0 (lv.se lamf) τ) p - Zp (timeI cf.s0 (lv.se lamf) τ) p) :=
        PerX_sub (hZpn_per n _ hsn) (hZp_per _ hs0)
      have hcont : ContinuousOn (fun p => Zpn n (timeI (cfn n).s0 (lv.se lamf) τ) p - Zp (timeI cf.s0 (lv.se lamf) τ) p) (univ ×ˢ S.P.E) :=
        ((hZpn_c1 n).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun p hp => ⟨hsn, hp⟩).sub
          (hZp_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun p hp => ⟨hs0, hp⟩)
      have hres := hSob 1 _ (ε / C_sob) le_rfl (by positivity) hper hcont hhm
      rwa [mul_div_cancel₀ ε hC_sob.ne'] at hres
    · have hsn : s ∈ Icc (cfn n).s0 0 := ⟨(hcfn_s0_lt n).le.trans hs.1, hs.2⟩
      have hs0 : s ∈ Icc cf.s0 0 := ⟨hcf_s0_lt.le.trans hs.1, hs.2⟩
      have hhm := Nonlinear.HmLe_mono_m hmp ((hn₀ n hn).2 s hs)
      have hper : PerX 1 (fun p => Zpn n s p - Zp s p) := PerX_sub (hZpn_per n s hsn) (hZp_per s hs0)
      have hcont : ContinuousOn (fun p => Zpn n s p - Zp s p) (univ ×ˢ S.P.E) :=
        ((hZpn_c1 n).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun p hp => ⟨hsn, hp⟩).sub
          (hZp_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun p hp => ⟨hs0, hp⟩)
      have hres := hSob 1 _ (ε / C_sob) le_rfl (by positivity) hper hcont hhm
      rwa [mul_div_cancel₀ ε hC_sob.ne'] at hres
  -- Step 2: Uniform `CmLe S.P (m + 2)` / `FieldCmLe (m + 2)` convergence of `Z` and `Φ`
  have hZΦ_lim : ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀,
      (∀ τ ∈ Icc (0 : ℝ) 1,
        CmLe S.P (m + 2) (fun p => (xn n).Z (timeI (xn n).cf.s0 (lv.se lamf) τ) p - x.Z (timeI x.cf.s0 (lv.se lamf) τ) p) ε ∧
        FieldCmLe (m + 2) (fun p => (xn n).Φ (timeI (xn n).cf.s0 (lv.se lamf) τ) p - x.Φ (timeI x.cf.s0 (lv.se lamf) τ) p) ε) ∧
      ∀ s ∈ Icc (lv.se lamf) 0,
        CmLe S.P (m + 2) (fun p => (xn n).Z s p - x.Z s p) ε ∧
        FieldCmLe (m + 2) (fun p => (xn n).Φ s p - x.Φ s p) ε := by
    intro ε hε
    obtain ⟨n1, hn1⟩ := ho_lim (ε / 2) (by positivity)
    obtain ⟨n2, hn2⟩ := hΨ_lim (ε / 2) (by positivity)
    obtain ⟨n3, hn3⟩ := hZp_cm_lim (ε / 2) (by positivity)
    refine ⟨max n1 (max n2 n3), fun n hn => ?_⟩
    have hn1' := hn1 n ((le_max_left _ _).trans hn)
    have hn2' := hn2 n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
    have hn3' := hn3 n (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
    refine ⟨fun τ hτ => ?_, fun s hs => ?_⟩
    · have hsn : timeI (cfn n).s0 (lv.se lamf) τ ∈ Icc (cfn n).s0 0 := by
        unfold timeI; have hlt := hcfn_s0_lt n
        have h1 : 0 ≤ τ * (lv.se lamf - (cfn n).s0) := mul_nonneg hτ.1 (by linarith)
        have h2 : (1 - τ) * (cfn n).s0 ≤ (1 - τ) * lv.se lamf := mul_le_mul_of_nonneg_left hlt.le (by linarith [hτ.2])
        exact ⟨by linarith, by linarith⟩
      have hs0 : timeI cf.s0 (lv.se lamf) τ ∈ Icc cf.s0 0 := by
        unfold timeI
        have h1 : 0 ≤ τ * (lv.se lamf - cf.s0) := mul_nonneg hτ.1 (by linarith)
        have h2 : (1 - τ) * cf.s0 ≤ (1 - τ) * lv.se lamf := mul_le_mul_of_nonneg_left hcf_s0_lt.le (by linarith [hτ.2])
        exact ⟨by linarith, by linarith⟩
      constructor
      · have hadd := CmLe_add hP (CmLe_mono_m hms (hn1'.1 τ hτ).2.1) (hn3'.1 τ hτ)
        rw [add_halves] at hadd
        exact CmLe_congr (fun p hp => by
          dsimp only [xn, x]; rw [restrictE_eq_of_mem hp.2, restrictE_eq_of_mem hp.2]; ring) hadd
      · have hadd := FieldCmLe_add (FieldCmLe_mono_m hms (hn1'.1 τ hτ).1) (FieldCmLe_mono_m hms (hn2'.1 τ hτ))
        rw [add_halves] at hadd
        have heq : (fun p => (xn n).Φ (timeI (xn n).cf.s0 (lv.se lamf) τ) p - x.Φ (timeI x.cf.s0 (lv.se lamf) τ) p) =
            fun p => ((on n).Φ (timeI (cfn n).s0 (lv.se lamf) τ) p - o.Φ (timeI cf.s0 (lv.se lamf) τ) p) +
              (Ψn n (timeI (cfn n).s0 (lv.se lamf) τ) p - Ψ (timeI cf.s0 (lv.se lamf) τ) p) := by
          funext p; dsimp only [xn, x]; rw [clampS_eq_self hsn, clampS_eq_self hs0]; abel
        rwa [heq]
    · have hsn : s ∈ Icc (cfn n).s0 0 := ⟨(hcfn_s0_lt n).le.trans hs.1, hs.2⟩
      have hs0 : s ∈ Icc cf.s0 0 := ⟨hcf_s0_lt.le.trans hs.1, hs.2⟩
      constructor
      · have hadd := CmLe_add hP (CmLe_mono_m hms (hn1'.2 s hs).2.1) (hn3'.2 s hs)
        rw [add_halves] at hadd
        exact CmLe_congr (fun p hp => by
          dsimp only [xn, x]; rw [restrictE_eq_of_mem hp.2, restrictE_eq_of_mem hp.2]; ring) hadd
      · have hadd := FieldCmLe_add (FieldCmLe_mono_m hms (hn1'.2 s hs).1) (FieldCmLe_mono_m hms (hn2'.2 s hs))
        rw [add_halves] at hadd
        have heq : (fun p => (xn n).Φ s p - x.Φ s p) =
            fun p => ((on n).Φ s p - o.Φ s p) + (Ψn n s p - Ψ s p) := by
          funext p; dsimp only [xn, x]; rw [clampS_eq_self hsn, clampS_eq_self hs0]; abel
        rwa [heq]
  -- Step 3: Parameterized `JoinedTendsto N S.P (m - 1)` of `res` on any interval `(lam_hi, δ_Z, δ_Zp)`
  have hres_on_set : ∀ (U : Set ℝ) (σn : ℕ → ℝ → ℝ) (σ : ℝ → ℝ) (lam_hi δ_Z δ_Zp : ℝ),
      1 ≤ lam_hi → 0 ≤ δ_Z → 0 ≤ δ_Zp →
      lam_hi ^ (m + 1) * δ_Z ≤ ε_vel → lam_hi ^ (m + 1) * δ_Zp ≤ ε_vel →
      (∀ n, ∀ u ∈ U, σn n u ∈ Icc (cfn n).s0 0 ∧ (cfn n).lam (σn n u) ≤ lam_hi ∧
        CmLe S.P (m + 2) (fun p => (on n).Zb (σn n u) p + Zpn n (σn n u) p) δ_Z ∧
        CmLe S.P (m + 2) (Zpn n (σn n u)) δ_Zp) →
      (∀ u ∈ U, σ u ∈ Icc cf.s0 0 ∧ cf.lam (σ u) ≤ lam_hi ∧
        CmLe S.P (m + 2) (fun p => o.Zb (σ u) p + Zp (σ u) p) δ_Z ∧
        CmLe S.P (m + 2) (Zp (σ u)) δ_Zp) →
      (∀ η > 0, ∃ n₀, ∀ n ≥ n₀, ∀ u ∈ U,
        |(cfn n).lam (σn n u) - cf.lam (σ u)| ≤ η ∧ |(cfn n).Bhat (σn n u) - cf.Bhat (σ u)| ≤ η) →
      (∀ η > 0, ∃ n₀, ∀ n ≥ n₀, ∀ u ∈ U,
        FieldCmLe (m + 2) (fun p => (xn n).Φ (σn n u) p - x.Φ (σ u) p) η ∧
        CmLe S.P (m + 2) (fun p => ((on n).Zb (σn n u) p + Zpn n (σn n u) p) - (o.Zb (σ u) p + Zp (σ u) p)) η ∧
        CmLe S.P (m + 2) (fun p => Zpn n (σn n u) p - Zp (σ u) p) η ∧
        CmLe S.P (m - 1) (fun p => derivWithin (fun s' => (on n).Zb s' p) (Icc (cfn n).s0 0) (σn n u) -
          derivWithin (fun s' => o.Zb s' p) (Icc cf.s0 0) (σ u)) η) →
      ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ u ∈ U,
        HmLe (N : ℝ) S.P (m - 1) (fun p => (xn n).res ϱ (some d) S.P (σn n u) p - x.res ϱ (some d) S.P (σ u) p) ε := by
    intro U σn σ lam_hi δ_Z δ_Zp hlam_hi hδZ_nn hδZp_nn hδZ_vel hδZp_vel hσn hσ hcf_u hdata_u ε hε
    let M_V : ℝ := C_sm * lam_inv ^ m * lam_hi ^ (m + 1) * max δ_Z δ_Zp + C_fl / d + MU
    have hMV_nn : 0 ≤ M_V := by dsimp only [M_V, lam_inv]; positivity
    have hbound_cut : ∀ (cf' : Coeffs) (Z : ℝ × ℝ → ℝ), cf'.OK cr Cr lv lamf →
        ∀ s ∈ Icc cf'.s0 0, cf'.lam s ≤ lam_hi → PerX (N : ℝ) Z → CmLe S.P (m + 2) Z δ_Z →
        CmLe2 S.P (m - 1) (graphVel ϱ (some d) S.P (cf'.lam s) Z) M_V := fun cf' Z hok' s hs hl_hi hper hZ => by
      have hcb' := coeffs_lam_Bhat_bounds hcr hlam_pos hL1 hOK hok'
      have hl_lo : lamf ≤ cf'.lam s := (hcb'.2.1 s hs).1
      have hl_pos : 0 < cf'.lam s := lt_of_lt_of_le hlam_pos hl_lo
      have hmax_le : max 1 (cf'.lam s) ≤ lam_hi := max_le hlam_hi hl_hi
      have hsm_le : (max 1 (cf'.lam s)) ^ ((m - 1) + 2) * δ_Z ≤ ε_sm := by
        rw [show (m - 1) + 2 = m + 1 by omega]
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmax_le _) hδZ_nn).trans
          (hδZ_vel.trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hd_sm : d₀_sm ≤ d := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hd_ge
      have hd_fl : d₀_fl ≤ d := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hd_ge
      have hsm := hVelSm (N : ℝ) (some d) (cf'.lam s) hNpos hd_sm hl_pos Z δ_Z hper hδZ_nn hsm_le (CmLe_mono_m (by omega) hZ)
      have hfl := hFlatDiff d (cf'.lam s) hd_fl hl_pos
      have h0eq : graphVel ϱ none S.P (cf'.lam s) (fun _ => 0) = fun q => (stripU S.P q.2, (0 : ℝ)) := by
        funext q; exact graphVel_none_zero_eq ϱ hP (cf'.lam s) q
      have h1 : CmLe2 S.P (m - 1) (fun q => graphVel ϱ (some d) S.P (cf'.lam s) Z q - graphVel ϱ (some d) S.P (cf'.lam s) (fun _ => 0) q)
          (C_sm * lam_inv ^ m * lam_hi ^ (m + 1) * max δ_Z δ_Zp) := by
        have hle : C_sm * (max 1 (1 / cf'.lam s)) ^ ((m - 1) + 1) * (max 1 (cf'.lam s)) ^ ((m - 1) + 2) * δ_Z ≤
            C_sm * lam_inv ^ m * lam_hi ^ (m + 1) * max δ_Z δ_Zp := by
          rw [show (m - 1) + 1 = m by omega, show (m - 1) + 2 = m + 1 by omega]
          have hinv_le : max 1 (1 / cf'.lam s) ≤ lam_inv :=
            max_le (le_max_left _ _) ((div_le_div_of_nonneg_left zero_le_one hlam_pos hl_lo).trans (le_max_right _ _))
          have hdle : δ_Z ≤ max δ_Z δ_Zp := le_max_left _ _
          gcongr
        exact ⟨CmLe_mono_m (by omega) (CmLe_mono_C hle hsm.1), CmLe_mono_m (by omega) (CmLe_mono_C hle hsm.2)⟩
      have hadd1 := CmLe_add hP (CmLe_add hP h1.1 hfl.1) hFlatNone.1
      have hadd2 := CmLe_add hP (CmLe_add hP h1.2 hfl.2) hFlatNone.2
      exact ⟨CmLe_congr (fun q _ => by
          have := congrArg Prod.fst (congrFun h0eq q); simp only [Prod.fst_sub] at this ⊢; linarith) hadd1,
        CmLe_congr (fun q _ => by
          have := congrArg Prod.snd (congrFun h0eq q); simp only [Prod.snd_sub] at this ⊢; linarith) hadd2⟩
    have hbound_none : ∀ (cf' : Coeffs) (Z : ℝ × ℝ → ℝ), cf'.OK cr Cr lv lamf →
        ∀ s ∈ Icc cf'.s0 0, cf'.lam s ≤ lam_hi → PerX 1 Z → CmLe S.P (m + 2) Z δ_Zp →
        CmLe2 S.P (m - 1) (graphVel ϱ none S.P (cf'.lam s) Z) M_V := fun cf' Z hok' s hs hl_hi hper hZ => by
      have hcb' := coeffs_lam_Bhat_bounds hcr hlam_pos hL1 hOK hok'
      have hl_lo : lamf ≤ cf'.lam s := (hcb'.2.1 s hs).1
      have hl_pos : 0 < cf'.lam s := lt_of_lt_of_le hlam_pos hl_lo
      have hmax_le : max 1 (cf'.lam s) ≤ lam_hi := max_le hlam_hi hl_hi
      have hsm_le : (max 1 (cf'.lam s)) ^ ((m - 1) + 2) * δ_Zp ≤ ε_sm := by
        rw [show (m - 1) + 2 = m + 1 by omega]
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmax_le _) hδZp_nn).trans
          (hδZp_vel.trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hsm := hVelSm 1 none (cf'.lam s) zero_lt_one trivial hl_pos Z δ_Zp hper hδZp_nn hsm_le (CmLe_mono_m (by omega) hZ)
      have h0eq : graphVel ϱ none S.P (cf'.lam s) (fun _ => 0) = fun q => (stripU S.P q.2, (0 : ℝ)) := by
        funext q; exact graphVel_none_zero_eq ϱ hP (cf'.lam s) q
      have h1 : CmLe2 S.P (m - 1) (fun q => graphVel ϱ none S.P (cf'.lam s) Z q - graphVel ϱ none S.P (cf'.lam s) (fun _ => 0) q)
          (C_sm * lam_inv ^ m * lam_hi ^ (m + 1) * max δ_Z δ_Zp) := by
        have hle : C_sm * (max 1 (1 / cf'.lam s)) ^ ((m - 1) + 1) * (max 1 (cf'.lam s)) ^ ((m - 1) + 2) * δ_Zp ≤
            C_sm * lam_inv ^ m * lam_hi ^ (m + 1) * max δ_Z δ_Zp := by
          rw [show (m - 1) + 1 = m by omega, show (m - 1) + 2 = m + 1 by omega]
          have hinv_le : max 1 (1 / cf'.lam s) ≤ lam_inv :=
            max_le (le_max_left _ _) ((div_le_div_of_nonneg_left zero_le_one hlam_pos hl_lo).trans (le_max_right _ _))
          have hdle : δ_Zp ≤ max δ_Z δ_Zp := le_max_right _ _
          gcongr
        exact ⟨CmLe_mono_m (by omega) (CmLe_mono_C hle hsm.1), CmLe_mono_m (by omega) (CmLe_mono_C hle hsm.2)⟩
      have hadd1 := CmLe_mono_C (show C_sm * lam_inv ^ m * lam_hi ^ (m + 1) * max δ_Z δ_Zp + MU ≤ M_V by dsimp only [M_V]; linarith [show 0 ≤ C_fl / d by positivity]) (CmLe_add hP h1.1 hFlatNone.1)
      have hadd2 := CmLe_mono_C (show C_sm * lam_inv ^ m * lam_hi ^ (m + 1) * max δ_Z δ_Zp + MU ≤ M_V by dsimp only [M_V]; linarith [show 0 ≤ C_fl / d by positivity]) (CmLe_add hP h1.2 hFlatNone.2)
      exact ⟨CmLe_congr (fun q _ => by
          have := congrArg Prod.fst (congrFun h0eq q); simp only [Prod.fst_sub] at this ⊢; linarith) hadd1,
        CmLe_congr (fun q _ => by
          have := congrArg Prod.snd (congrFun h0eq q); simp only [Prod.snd_sub] at this ⊢; linarith) hadd2⟩
    let η_cm : ℝ := ε / (C_hm * √(N : ℝ))
    have hηcm_pos : 0 < η_cm := by dsimp only [η_cm]; positivity
    let M_tot : ℝ := K_gf * (1 + lam_hi + M_B + M_V + M_Φ + max δ_Z δ_Zp) ^ (m + 3)
    have hMtot_pos : 0 < M_tot := by dsimp only [M_tot, M_B]; positivity
    let η_gf : ℝ := η_cm / (3 * M_tot)
    have hηgf_pos : 0 < η_gf := by dsimp only [η_gf]; positivity
    let tail_num : ℝ := 2 * C_vn * lam_inv ^ m * lam_hi ^ (m + 1) * δ_Zp + 1
    let d' : ℝ := max d₀_vn (10 * tail_num / η_gf)
    have hd'_ge : d₀_vn ≤ d' := le_max_left _ _
    let L_vel : ℝ := max C_vc C_vn * (lam_inv ^ m * lam_hi ^ (m + 1) + max 1 (max d d') * max δ_Z δ_Zp + 1)
    have hLvel_pos : 0 < L_vel := by dsimp only [L_vel, lam_inv]; positivity
    let η_small : ℝ := min (η_cm / 3) (min (η_gf / (10 * (L_vel + 1))) (ε_vel / (2 * lam_hi ^ (m + 1))))
    have hηs_pos : 0 < η_small := by dsimp only [η_small]; positivity
    obtain ⟨n1, hn1⟩ := hcf_u η_small hηs_pos
    obtain ⟨n2, hn2⟩ := hdata_u η_small hηs_pos
    refine ⟨max n1 n2, fun n hn u hu => ?_⟩
    set sn := σn n u
    set s0 := σ u
    obtain ⟨hsn, hln_hi, hZn_u, hZpn_u⟩ := hσn n u hu
    obtain ⟨hs0, hl0_hi, hZ0_u, hZp0_u⟩ := hσ u hu
    have hcf_n := hn1 n ((le_max_left _ _).trans hn) u hu
    have hdat := hn2 n ((le_max_right _ _).trans hn) u hu
    have hcbn := coeffs_lam_Bhat_bounds hcr hlam_pos hL1 hOK (hcfn_ok n)
    have hcb0 := coeffs_lam_Bhat_bounds hcr hlam_pos hL1 hOK hcf_ok
    have hln_lo : lamf ≤ (cfn n).lam sn := (hcbn.2.1 sn hsn).1
    have hln_pos : 0 < (cfn n).lam sn := lt_of_lt_of_le hlam_pos hln_lo
    have hl0_lo : lamf ≤ cf.lam s0 := (hcb0.2.1 s0 hs0).1
    have hl0_pos : 0 < cf.lam s0 := lt_of_lt_of_le hlam_pos hl0_lo
    have hη_vel : lam_hi ^ ((m - 1) + 2) * η_small ≤ ε_vel := by
      rw [show (m - 1) + 2 = m + 1 by omega]
      have h1 : η_small ≤ ε_vel / (2 * lam_hi ^ (m + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 : lam_hi ^ (m + 1) * η_small ≤ ε_vel / 2 := by
        calc lam_hi ^ (m + 1) * η_small
            ≤ lam_hi ^ (m + 1) * (ε_vel / (2 * lam_hi ^ (m + 1))) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ε_vel / 2 := by field_simp [show lam_hi ^ (m + 1) ≠ 0 by positivity]
      have hεvel_pos : 0 < ε_vel := by dsimp only [ε_vel]; positivity
      linarith
    have hinv_n : max 1 (1 / (cfn n).lam sn) ≤ lam_inv :=
      max_le (le_max_left _ _) ((div_le_div_of_nonneg_left zero_le_one hlam_pos hln_lo).trans (le_max_right _ _))
    have hinv_0 : max 1 (1 / cf.lam s0) ≤ lam_inv :=
      max_le (le_max_left _ _) ((div_le_div_of_nonneg_left zero_le_one hlam_pos hl0_lo).trans (le_max_right _ _))
    have hVc_diff : CmLe2 S.P (m - 1)
        (fun q => graphVel ϱ (some d) S.P ((cfn n).lam sn) (fun p => (on n).Zb sn p + Zpn n sn p) q -
          graphVel ϱ (some d) S.P (cf.lam s0) (fun p => o.Zb s0 p + Zp s0 p) q) (η_gf / 5) := by
      have hd_vc : d₀_vc ≤ d := ((le_max_left _ _).trans (le_max_right _ _)).trans hd_ge
      have h1 := hVelCut (N : ℝ) d lam_hi ((cfn n).lam sn) (cf.lam s0) hNpos hd_vc hlam_hi
        hln_pos hln_hi hl0_pos hl0_hi
        (fun p => (on n).Zb sn p + Zpn n sn p) (fun p => o.Zb s0 p + Zp s0 p) δ_Z η_small
        (PerX_add (hZbn_per n sn hsn) (PerX_one_to_nat (hZpn_per n sn hsn) N))
        (PerX_add (hZb_per s0 hs0) (PerX_one_to_nat (hZp_per s0 hs0) N))
        hδZ_nn (by rw [show (m - 1) + 2 = m + 1 by omega]; exact hδZ_vel.trans (min_le_left _ _))
        hηs_pos.le (hη_vel.trans (min_le_left _ _))
        (CmLe_mono_m (by omega) hZ0_u) (CmLe_mono_m (by omega) hdat.2.1)
      have hbd : C_vc * ((max 1 (1 / (cfn n).lam sn)) ^ ((m - 1) + 1) * lam_hi ^ ((m - 1) + 2) * η_small +
          max 1 d * |(cfn n).lam sn - cf.lam s0| * δ_Z) ≤ η_gf / 5 := by
        rw [show (m - 1) + 1 = m by omega, show (m - 1) + 2 = m + 1 by omega]
        have hC_le : C_vc ≤ max C_vc C_vn := le_max_left _ _
        have hd_le : max 1 d ≤ max 1 (max d d') := max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
        have hδ_le : δ_Z ≤ max δ_Z δ_Zp := le_max_left _ _
        have hη_le : η_small ≤ η_gf / (10 * (L_vel + 1)) := (min_le_right _ _).trans (min_le_left _ _)
        calc C_vc * ((max 1 (1 / (cfn n).lam sn)) ^ m * lam_hi ^ (m + 1) * η_small +
              max 1 d * |(cfn n).lam sn - cf.lam s0| * δ_Z)
            ≤ max C_vc C_vn * (lam_inv ^ m * lam_hi ^ (m + 1) * η_small +
              max 1 (max d d') * η_small * max δ_Z δ_Zp) := by have := hcf_n.1; gcongr
          _ = max C_vc C_vn * (lam_inv ^ m * lam_hi ^ (m + 1) + max 1 (max d d') * max δ_Z δ_Zp) * η_small := by ring
          _ ≤ L_vel * η_small := by
              have : max C_vc C_vn * (lam_inv ^ m * lam_hi ^ (m + 1) + max 1 (max d d') * max δ_Z δ_Zp) ≤ L_vel := by
                dsimp only [L_vel]; nlinarith [show 0 < max C_vc C_vn by positivity]
              exact mul_le_mul_of_nonneg_right this hηs_pos.le
          _ ≤ (L_vel + 1) * (η_gf / (10 * (L_vel + 1))) := mul_le_mul (by linarith) hη_le hηs_pos.le (by positivity)
          _ = η_gf / 10 := by field_simp [show L_vel + 1 ≠ 0 by positivity]
          _ ≤ η_gf / 5 := by linarith
      exact ⟨CmLe_mono_C hbd h1.1, CmLe_mono_C hbd h1.2⟩
    have hVn_diff : CmLe2 S.P (m - 1)
        (fun q => graphVel ϱ none S.P ((cfn n).lam sn) (Zpn n sn) q -
          graphVel ϱ none S.P (cf.lam s0) (Zp s0) q) (η_gf / 5) := by
      have h1 := hVelNone 1 d' lam_hi ((cfn n).lam sn) (cf.lam s0) zero_lt_one hd'_ge hlam_hi
        hln_pos hln_hi hl0_pos hl0_hi (Zpn n sn) (Zp s0) δ_Zp δ_Zp η_small
        (hZpn_per n sn hsn) (hZp_per s0 hs0)
        hδZp_nn (by rw [show (m - 1) + 2 = m + 1 by omega]; exact hδZp_vel.trans ((min_le_right _ _).trans (min_le_left _ _)))
        hδZp_nn (by rw [show (m - 1) + 2 = m + 1 by omega]; exact hδZp_vel.trans ((min_le_right _ _).trans (min_le_left _ _)))
        hηs_pos.le (hη_vel.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (CmLe_mono_m (by omega) hZpn_u) (CmLe_mono_m (by omega) hZp0_u)
        (CmLe_mono_m (by omega) hdat.2.2.1)
      have hbd : C_vn * ((1 / d') * ((max 1 (1 / (cfn n).lam sn)) ^ ((m - 1) + 1) * lam_hi ^ ((m - 1) + 2) * δ_Zp +
          (max 1 (1 / cf.lam s0)) ^ ((m - 1) + 1) * lam_hi ^ ((m - 1) + 2) * δ_Zp) +
          (max 1 (1 / (cfn n).lam sn)) ^ ((m - 1) + 1) * lam_hi ^ ((m - 1) + 2) * η_small +
          max 1 d' * |(cfn n).lam sn - cf.lam s0| * δ_Zp) ≤ η_gf / 5 := by
        rw [show (m - 1) + 1 = m by omega, show (m - 1) + 2 = m + 1 by omega]
        have htail : C_vn * ((1 / d') * ((max 1 (1 / (cfn n).lam sn)) ^ m * lam_hi ^ (m + 1) * δ_Zp +
            (max 1 (1 / cf.lam s0)) ^ m * lam_hi ^ (m + 1) * δ_Zp)) ≤ η_gf / 10 := by
          have hnum : C_vn * ((max 1 (1 / (cfn n).lam sn)) ^ m * lam_hi ^ (m + 1) * δ_Zp +
              (max 1 (1 / cf.lam s0)) ^ m * lam_hi ^ (m + 1) * δ_Zp) ≤ tail_num := by
            have h1' : (max 1 (1 / (cfn n).lam sn)) ^ m * lam_hi ^ (m + 1) * δ_Zp ≤ lam_inv ^ m * lam_hi ^ (m + 1) * δ_Zp := by gcongr
            have h2' : (max 1 (1 / cf.lam s0)) ^ m * lam_hi ^ (m + 1) * δ_Zp ≤ lam_inv ^ m * lam_hi ^ (m + 1) * δ_Zp := by gcongr
            dsimp only [tail_num]; nlinarith [hC_vn]
          have hd'2 : 10 * tail_num / η_gf ≤ d' := le_max_right _ _
          have htn_pos : 0 < tail_num := by dsimp only [tail_num, lam_inv]; positivity
          calc C_vn * ((1 / d') * ((max 1 (1 / (cfn n).lam sn)) ^ m * lam_hi ^ (m + 1) * δ_Zp +
                (max 1 (1 / cf.lam s0)) ^ m * lam_hi ^ (m + 1) * δ_Zp))
              = (C_vn * ((max 1 (1 / (cfn n).lam sn)) ^ m * lam_hi ^ (m + 1) * δ_Zp +
                (max 1 (1 / cf.lam s0)) ^ m * lam_hi ^ (m + 1) * δ_Zp)) / d' := by ring
            _ ≤ tail_num / (10 * tail_num / η_gf) := div_le_div₀ htn_pos.le hnum (by positivity) hd'2
            _ = η_gf / 10 := by field_simp [htn_pos.ne', hηgf_pos.ne']
        have hmain : C_vn * ((max 1 (1 / (cfn n).lam sn)) ^ m * lam_hi ^ (m + 1) * η_small +
            max 1 d' * |(cfn n).lam sn - cf.lam s0| * δ_Zp) ≤ η_gf / 10 := by
          have hC_le : C_vn ≤ max C_vc C_vn := le_max_right _ _
          have hd_le : max 1 d' ≤ max 1 (max d d') := max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))
          have hδ_le : δ_Zp ≤ max δ_Z δ_Zp := le_max_right _ _
          have hη_le : η_small ≤ η_gf / (10 * (L_vel + 1)) := (min_le_right _ _).trans (min_le_left _ _)
          calc C_vn * ((max 1 (1 / (cfn n).lam sn)) ^ m * lam_hi ^ (m + 1) * η_small +
                max 1 d' * |(cfn n).lam sn - cf.lam s0| * δ_Zp)
              ≤ max C_vc C_vn * (lam_inv ^ m * lam_hi ^ (m + 1) * η_small +
                max 1 (max d d') * η_small * max δ_Z δ_Zp) := by have := hcf_n.1; gcongr
            _ = max C_vc C_vn * (lam_inv ^ m * lam_hi ^ (m + 1) + max 1 (max d d') * max δ_Z δ_Zp) * η_small := by ring
            _ ≤ L_vel * η_small := by
                have : max C_vc C_vn * (lam_inv ^ m * lam_hi ^ (m + 1) + max 1 (max d d') * max δ_Z δ_Zp) ≤ L_vel := by
                  dsimp only [L_vel]; nlinarith [show 0 < max C_vc C_vn by positivity]
                exact mul_le_mul_of_nonneg_right this hηs_pos.le
            _ ≤ (L_vel + 1) * (η_gf / (10 * (L_vel + 1))) := mul_le_mul (by linarith) hη_le hηs_pos.le (by positivity)
            _ = η_gf / 10 := by field_simp [show L_vel + 1 ≠ 0 by positivity]
        linarith
      exact ⟨CmLe_mono_C hbd h1.1, CmLe_mono_C hbd h1.2⟩
    have hη_small_le : η_small ≤ η_gf / 5 := by
      have h1 : η_small ≤ η_gf / (10 * (L_vel + 1)) := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : 5 ≤ 10 * (L_vel + 1) := by linarith
      exact h1.trans (div_le_div_of_nonneg_left hηgf_pos.le (by norm_num) h2)
    have hsum5 : η_small + η_small + η_gf / 5 + η_small + η_small ≤ η_gf := by linarith
    have hΦ_diff_eq : (fun p => ((on n).Φ sn p + Ψn n sn p) - (o.Φ s0 p + Ψ s0 p)) =
        fun p => (xn n).Φ sn p - x.Φ s0 p := by
      funext p; dsimp only [xn, x]; rw [clampS_eq_self hsn, clampS_eq_self hs0]
    have hGF1 : CmLe S.P (m - 1)
        (fun q => graphF ϱ (some d) S.P ((cfn n).lam sn) ((cfn n).Bhat sn) (fun p => (on n).Φ sn p + Ψn n sn p) (fun p => (on n).Zb sn p + Zpn n sn p) q -
          graphF ϱ (some d) S.P (cf.lam s0) (cf.Bhat s0) (fun p => o.Φ s0 p + Ψ s0 p) (fun p => o.Zb s0 p + Zp s0 p) q)
        (η_cm / 3) := by
      have h1 := hGFDiff ((cfn n).lam sn) (cf.lam s0) ((cfn n).Bhat sn) (cf.Bhat s0)
        (fun p => (on n).Φ sn p + Ψn n sn p) (fun p => o.Φ s0 p + Ψ s0 p)
        (fun p => (on n).Zb sn p + Zpn n sn p) (fun p => o.Zb s0 p + Zp s0 p)
        (graphVel ϱ (some d) S.P ((cfn n).lam sn) (fun p => (on n).Zb sn p + Zpn n sn p))
        (graphVel ϱ (some d) S.P (cf.lam s0) (fun p => o.Zb s0 p + Zp s0 p))
        lam_hi M_B M_V M_Φ (max δ_Z δ_Zp) η_small η_small (η_gf / 5) η_small η_small
        (by positivity) hMB_nn hMV_nn hMΦ_nn (by positivity)
        hηs_pos.le hηs_pos.le (by positivity) hηs_pos.le hηs_pos.le
        (by rw [abs_of_pos hln_pos]; exact hln_hi) (by rw [abs_of_pos hl0_pos]; exact hl0_hi) hcf_n.1
        (hcbn.2.2 sn hsn) (hcb0.2.2 s0 hs0) hcf_n.2
        (hbound_cut (cfn n) _ (hcfn_ok n) sn hsn hln_hi (PerX_add (hZbn_per n sn hsn) (PerX_one_to_nat (hZpn_per n sn hsn) N)) hZn_u)
        (hbound_cut cf _ hcf_ok s0 hs0 hl0_hi (PerX_add (hZb_per s0 hs0) (PerX_one_to_nat (hZp_per s0 hs0) N)) hZ0_u)
        hVc_diff
        (FieldCmLe_mono_m (by omega) (hΦn_bd n sn hsn).2.2) (FieldCmLe_mono_m (by omega) (hΦ_bd s0 hs0).2.2)
        (by rw [hΦ_diff_eq]; exact FieldCmLe_mono_m (by omega) hdat.1)
        (CmLe_mono_C (le_max_left _ _) (CmLe_mono_m (by omega) hZn_u))
        (CmLe_mono_C (le_max_left _ _) (CmLe_mono_m (by omega) hZ0_u))
        (CmLe_mono_m (by omega) hdat.2.1)
      refine CmLe_mono_C ?_ h1
      calc M_tot * (η_small + η_small + η_gf / 5 + η_small + η_small)
          ≤ M_tot * η_gf := mul_le_mul_of_nonneg_left hsum5 hMtot_pos.le
        _ = η_cm / 3 := by dsimp only [η_gf]; field_simp [hMtot_pos.ne']
    have hGF2 : CmLe S.P (m - 1)
        (fun q => graphF ϱ none S.P ((cfn n).lam sn) ((cfn n).Bhat sn) (fun _ => 0) (Zpn n sn) q -
          graphF ϱ none S.P (cf.lam s0) (cf.Bhat s0) (fun _ => 0) (Zp s0) q)
        (η_cm / 3) := by
      have h0Φ : FieldCmLe m (fun _ : ℝ × ℝ => (0 : ℝ × ℝ)) M_Φ := by
        refine ⟨contDiff_const, fun k _ p => ?_⟩
        rcases k with _ | k
        · simp [hMΦ_nn]
        · rw [congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0 : ℝ × ℝ)) p, Pi.zero_apply, norm_zero]
          exact hMΦ_nn
      have h0Φd : FieldCmLe m (fun _ : ℝ × ℝ => (0 : ℝ × ℝ) - (0 : ℝ × ℝ)) η_small := by
        refine ⟨contDiff_const, fun k _ p => ?_⟩
        rcases k with _ | k
        · simp [hηs_pos.le]
        · rw [congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) ((0 : ℝ × ℝ) - 0)) p, Pi.zero_apply, norm_zero]
          exact hηs_pos.le
      have h1 := hGFDiff ((cfn n).lam sn) (cf.lam s0) ((cfn n).Bhat sn) (cf.Bhat s0)
        (fun _ => 0) (fun _ => 0) (Zpn n sn) (Zp s0)
        (graphVel ϱ none S.P ((cfn n).lam sn) (Zpn n sn))
        (graphVel ϱ none S.P (cf.lam s0) (Zp s0))
        lam_hi M_B M_V M_Φ (max δ_Z δ_Zp) η_small η_small (η_gf / 5) η_small η_small
        (by positivity) hMB_nn hMV_nn hMΦ_nn (by positivity)
        hηs_pos.le hηs_pos.le (by positivity) hηs_pos.le hηs_pos.le
        (by rw [abs_of_pos hln_pos]; exact hln_hi) (by rw [abs_of_pos hl0_pos]; exact hl0_hi) hcf_n.1
        (hcbn.2.2 sn hsn) (hcb0.2.2 s0 hs0) hcf_n.2
        (hbound_none (cfn n) _ (hcfn_ok n) sn hsn hln_hi (hZpn_per n sn hsn) hZpn_u)
        (hbound_none cf _ hcf_ok s0 hs0 hl0_hi (hZp_per s0 hs0) hZp0_u)
        hVn_diff h0Φ h0Φ h0Φd
        (CmLe_mono_C (le_max_right _ _) (CmLe_mono_m (by omega) hZpn_u))
        (CmLe_mono_C (le_max_right _ _) (CmLe_mono_m (by omega) hZp0_u))
        (CmLe_mono_m (by omega) hdat.2.2.1)
      refine CmLe_mono_C ?_ h1
      calc M_tot * (η_small + η_small + η_gf / 5 + η_small + η_small)
          ≤ M_tot * η_gf := mul_le_mul_of_nonneg_left hsum5 hMtot_pos.le
        _ = η_cm / 3 := by dsimp only [η_gf]; field_simp [hMtot_pos.ne']
    have hdt_Zb : CmLe S.P (m - 1)
        (fun p => derivWithin (fun s' => (on n).Zb s' p) (Icc (cfn n).s0 0) sn -
          derivWithin (fun s' => o.Zb s' p) (Icc cf.s0 0) s0) (η_cm / 3) :=
      CmLe_mono_C (min_le_left _ _) hdat.2.2.2
    have hcomb := CmLe_sub hP (CmLe_sub hP hGF1 hdt_Zb) hGF2
    have h3 : η_cm / 3 + η_cm / 3 + η_cm / 3 = η_cm := by ring
    rw [h3] at hcomb
    have hres_decomp : ∀ (cf' : Coeffs) (o' : SlowOut) (Ψ' : ℝ → ℝ × ℝ → ℝ × ℝ) (Zp' : ℝ → ℝ × ℝ → ℝ)
        (s' : ℝ) (p : ℝ × ℝ), cf'.s0 < 0 → s' ∈ Icc cf'.s0 0 → p ∈ (univ : Set ℝ) ×ˢ S.P.E →
        ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => o'.Zb a.1 a.2) (Icc cf'.s0 0 ×ˢ (univ ×ˢ S.P.E)) →
        IsGraphSol ϱ none S.P (Icc cf'.s0 0) cf'.lam cf'.Bhat (fun _ _ => 0) Zp' →
        RefData.res ϱ (some d) S.P
          ⟨cf', fun σ q => o'.Φ (clampS cf'.s0 σ) q + Ψ' σ q,
            fun σ q => restrictE S.P (fun r => o'.Zb σ r + Zp' σ r) q⟩ s' p =
          graphF ϱ (some d) S.P (cf'.lam s') (cf'.Bhat s') (fun q => o'.Φ s' q + Ψ' s' q) (fun q => o'.Zb s' q + Zp' s' q) p -
          derivWithin (fun σ => o'.Zb σ p) (Icc cf'.s0 0) s' -
          graphF ϱ none S.P (cf'.lam s') (cf'.Bhat s') (fun _ => 0) (Zp' s') p := by
      intro cf' o' Ψ' Zp' s' p hs0' hs' hp ho_c1 hsol
      unfold RefData.res
      have hΦeq : (fun q => o'.Φ (clampS cf'.s0 s') q + Ψ' s' q) = fun q => o'.Φ s' q + Ψ' s' q := by
        funext q; rw [clampS_eq_self hs']
      have hGF := graphF_restrictE ϱ (some d) S.P (cf'.lam s') (cf'.Bhat s')
        (fun q => o'.Φ (clampS cf'.s0 s') q + Ψ' s' q) (fun q => o'.Zb s' q + Zp' s' q) hp.2
      have hdt_eq : derivWithin (fun σ => restrictE S.P (fun r => o'.Zb σ r + Zp' σ r) p) (Icc cf'.s0 0) s' =
          derivWithin (fun σ => o'.Zb σ p) (Icc cf'.s0 0) s' +
          derivWithin (fun σ => Zp' σ p) (Icc cf'.s0 0) s' := by
        have hfun : (fun σ => restrictE S.P (fun r => o'.Zb σ r + Zp' σ r) p) = fun σ => o'.Zb σ p + Zp' σ p := by
          funext σ; exact restrictE_eq_of_mem hp.2
        rw [hfun]
        have hd1_raw :=
          (ho_c1.differentiableOn one_ne_zero (s', p) ⟨hs', hp⟩).hasFDerivWithinAt.comp_hasDerivWithinAt s'
            ((hasDerivWithinAt_id s' _).prodMk (hasDerivWithinAt_const s' _ p))
            (fun σ hσ => (⟨hσ, hp⟩ : (σ, p) ∈ Icc cf'.s0 0 ×ˢ (univ ×ˢ S.P.E)))
        have hd1 : HasDerivWithinAt (fun σ => o'.Zb σ p)
            (fderivWithin ℝ (fun a : ℝ × (ℝ × ℝ) => o'.Zb a.1 a.2) (Icc cf'.s0 0 ×ˢ (univ ×ˢ S.P.E)) (s', p) (1, (0 : ℝ × ℝ)))
            (Icc cf'.s0 0) s' := hd1_raw
        have hd2 : HasDerivWithinAt (fun σ => Zp' σ p)
            (graphF ϱ none S.P (cf'.lam s') (cf'.Bhat s') (fun _ => 0) (Zp' s') p)
            (Icc cf'.s0 0) s' := hsol s' hs' p hp.2
        have hsum : HasDerivWithinAt (fun σ => o'.Zb σ p + Zp' σ p)
            ((fderivWithin ℝ (fun a : ℝ × (ℝ × ℝ) => o'.Zb a.1 a.2) (Icc cf'.s0 0 ×ˢ (univ ×ˢ S.P.E)) (s', p) (1, (0 : ℝ × ℝ))) +
              graphF ϱ none S.P (cf'.lam s') (cf'.Bhat s') (fun _ => 0) (Zp' s') p)
            (Icc cf'.s0 0) s' := hd1.add hd2
        rw [hsum.derivWithin (uniqueDiffOn_Icc hs0' s' hs'),
          hd1.derivWithin (uniqueDiffOn_Icc hs0' s' hs'),
          hd2.derivWithin (uniqueDiffOn_Icc hs0' s' hs')]
      have hdt_Zp : derivWithin (fun σ => Zp' σ p) (Icc cf'.s0 0) s' =
          graphF ϱ none S.P (cf'.lam s') (cf'.Bhat s') (fun _ => 0) (Zp' s') p :=
        (hsol s' hs' p hp.2).derivWithin (uniqueDiffOn_Icc hs0' s' hs')
      dsimp only at hGF ⊢
      rw [hGF, hΦeq, hdt_eq, hdt_Zp]; ring
    have hcm_res : CmLe S.P (m - 1) (fun p => (xn n).res ϱ (some d) S.P sn p - x.res ϱ (some d) S.P s0 p) η_cm :=
      CmLe_congr (fun p hp => by
        dsimp only [xn, x]
        rw [hres_decomp (cfn n) (on n) (Ψn n) (Zpn n) sn p hcbn.1 hsn hp (hZbn_c1 n) (hZpn_sol n),
          hres_decomp cf o Ψ Zp s0 p hcb0.1 hs0 hp hZb_c1 hZp_sol]; ring) hcomb
    have hper_res : PerX (N : ℝ) (fun p => (xn n).res ϱ (some d) S.P sn p - x.res ϱ (some d) S.P s0 p) := by
      have hper_one : ∀ (cf' : Coeffs) (o' : SlowOut) (Ψ' : ℝ → ℝ × ℝ → ℝ × ℝ) (Zp' : ℝ → ℝ × ℝ → ℝ) (s' : ℝ),
          cf'.OK cr Cr lv lamf → s' ∈ Icc cf'.s0 0 →
          (∀ σ ∈ Icc cf'.s0 0, PerX (N : ℝ) (o'.Zb σ)) → (∀ σ ∈ Icc cf'.s0 0, PerX 1 (Zp' σ)) →
          PerX (N : ℝ) (o'.Φ s') → PerX (N : ℝ) (Ψ' s') →
          PerX (N : ℝ) (RefData.res ϱ (some d) S.P
            ⟨cf', fun σ q => o'.Φ (clampS cf'.s0 σ) q + Ψ' σ q,
              fun σ q => restrictE S.P (fun r => o'.Zb σ r + Zp' σ r) q⟩ s') := by
        intro cf' o' Ψ' Zp' s' hok' hs' hZb' hZp' hΦ' hΨ' p
        unfold RefData.res graphF graphRHS graphA graphC
        have hcb' := coeffs_lam_Bhat_bounds hcr hlam_pos hL1 hOK hok'
        have hl_p : 0 < cf'.lam s' := lt_of_lt_of_le hlam_pos (hcb'.2.1 s' hs').1
        have hZ_p : ∀ σ ∈ Icc cf'.s0 0, PerX (N : ℝ) (fun q => restrictE S.P (fun r => o'.Zb σ r + Zp' σ r) q) :=
          fun σ hσ => PerX_restrictE (PerX_add (hZb' σ hσ) (PerX_one_to_nat (hZp' σ hσ) N))
        have hΦ_p : PerX (N : ℝ) (fun q => o'.Φ (clampS cf'.s0 s') q + Ψ' s' q) := by
          rw [clampS_eq_self hs']; exact PerX_add_vec hΦ' hΨ'
        have hVp : selfVel ϱ (some d) (physScalar S.P (cf'.lam s') (fun q => restrictE S.P (fun r => o'.Zb s' r + Zp' s' r) q))
            ((p.1 + 2 * π * (N : ℝ)) / cf'.lam s', p.2 + restrictE S.P (fun r => o'.Zb s' r + Zp' s' r) (p.1 + 2 * π * (N : ℝ), p.2)) =
            selfVel ϱ (some d) (physScalar S.P (cf'.lam s') (fun q => restrictE S.P (fun r => o'.Zb s' r + Zp' s' r) q))
            (p.1 / cf'.lam s', p.2 + restrictE S.P (fun r => o'.Zb s' r + Zp' s' r) p) := by
          simpa [graphVel] using PerX_graphVel (ϱ := ϱ) (k := some d) (P := S.P) hl_p (hZ_p s' hs') p
        have hdx_p : deriv (fun x => restrictE S.P (fun r => o'.Zb s' r + Zp' s' r) (x, p.2)) (p.1 + 2 * π * (N : ℝ)) =
            deriv (fun x => restrictE S.P (fun r => o'.Zb s' r + Zp' s' r) (x, p.2)) p.1 :=
          PerX_dx (hZ_p s' hs') p
        have hdt_p : derivWithin (fun σ => restrictE S.P (fun r => o'.Zb σ r + Zp' σ r) (p.1 + 2 * π * (N : ℝ), p.2)) (Icc cf'.s0 0) s' =
            derivWithin (fun σ => restrictE S.P (fun r => o'.Zb σ r + Zp' σ r) p) (Icc cf'.s0 0) s' :=
          derivWithin_congr (fun σ hσ => hZ_p σ hσ p) (hZ_p s' hs' p)
        have hZ_s' : restrictE S.P (fun r => o'.Zb s' r + Zp' s' r) (p.1 + 2 * π * (N : ℝ), p.2) =
            restrictE S.P (fun r => o'.Zb s' r + Zp' s' r) p := hZ_p s' hs' p
        have hΦ_s' := hΦ_p (p.1, p.2 + restrictE S.P (fun r => o'.Zb s' r + Zp' s' r) p)
        dsimp only at hΦ_s' ⊢
        rw [hVp, hZ_s', hΦ_s', hdx_p, hdt_p]
      exact PerX_sub (hper_one (cfn n) (on n) (Ψn n) (Zpn n) sn (hcfn_ok n) hsn (hZbn_per n) (hZpn_per n) (hΦn_bd n sn hsn).1 (hΦn_bd n sn hsn).2.1)
        (hper_one cf o Ψ Zp s0 hcf_ok hs0 hZb_per hZp_per (hΦ_bd s0 hs0).1 (hΦ_bd s0 hs0).2.1)
    have hhm_res := hHm (N : ℝ) hNpos _ η_cm hηcm_pos.le hper_res hcm_res
    rwa [show C_hm * √(N : ℝ) * η_cm = ε by dsimp only [η_cm]; field_simp [hC_hm.ne', (Real.sqrt_pos.mpr hNpos).ne']] at hhm_res
  -- Combine `𝓘` and `𝒥` for `JoinedTendsto` of `res`!
  have hres_lim : JoinedTendsto (N : ℝ) S.P (m - 1) (lv.se lamf) (fun n => (xn n).cf.s0) x.cf.s0
      (fun n => (xn n).res ϱ (some d) S.P) (x.res ϱ (some d) S.P) := by
    intro ε hε
    obtain ⟨N1, hN1⟩ := hres_on_set (Icc (0 : ℝ) 1) (fun n τ => timeI (cfn n).s0 (lv.se lamf) τ)
      (fun τ => timeI cf.s0 (lv.se lamf) τ) (lv.Q ^ (3000 : ℝ)) δ_Z_I δ_Zp_I
      hlamI1 hδZI_nn hδZpI_nn hδZI_vel hδZpI_vel
      (fun n τ hτ => by
        have hsI : timeI (cfn n).s0 (lv.se lamf) τ ∈ Icc (cfn n).s0 (lv.se lamf) := by
          unfold timeI; have hlt := hcfn_s0_lt n
          have h1 : 0 ≤ τ * (lv.se lamf - (cfn n).s0) := mul_nonneg hτ.1 (by linarith)
          have h2 : (1 - τ) * (cfn n).s0 ≤ (1 - τ) * lv.se lamf := mul_le_mul_of_nonneg_left hlt.le (by linarith [hτ.2])
          exact ⟨by linarith, by linarith⟩
        have hs0 : timeI (cfn n).s0 (lv.se lamf) τ ∈ Icc (cfn n).s0 0 := ⟨hsI.1, hsI.2.trans hse_le⟩
        exact ⟨hs0, ((coeffs_lam_Bhat_bounds hcr hlam_pos hL1 hOK (hcfn_ok n)).2.1 _ hs0).2,
          hZn_bd_I n _ hsI, hZpn_bd_I n _ hsI⟩)
      (fun τ hτ => by
        have hsI : timeI cf.s0 (lv.se lamf) τ ∈ Icc cf.s0 (lv.se lamf) := by
          unfold timeI
          have h1 : 0 ≤ τ * (lv.se lamf - cf.s0) := mul_nonneg hτ.1 (by linarith)
          have h2 : (1 - τ) * cf.s0 ≤ (1 - τ) * lv.se lamf := mul_le_mul_of_nonneg_left hcf_s0_lt.le (by linarith [hτ.2])
          exact ⟨by linarith, by linarith⟩
        have hs0 : timeI cf.s0 (lv.se lamf) τ ∈ Icc cf.s0 0 := ⟨hsI.1, hsI.2.trans hse_le⟩
        exact ⟨hs0, ((coeffs_lam_Bhat_bounds hcr hlam_pos hL1 hOK hcf_ok).2.1 _ hs0).2,
          hZ_bd_I _ hsI, hZp_bd_I _ hsI⟩)
      (fun η hη => by
        obtain ⟨n0, hn0⟩ := hcf_lim.2 η hη
        exact ⟨n0, fun n hn τ hτ => ⟨((hn0 n hn).1 τ hτ).1, ((hn0 n hn).1 τ hτ).2.2⟩⟩)
      (fun η hη => by
        obtain ⟨n1, hn1⟩ := hZΦ_lim η hη
        obtain ⟨n2, hn2⟩ := hZp_cm_lim η hη
        obtain ⟨n3, hn3⟩ := ho_lim η hη
        refine ⟨max n1 (max n2 n3), fun n hn τ hτ => ?_⟩
        have h1 := (hn1 n ((le_max_left _ _).trans hn)).1 τ hτ
        have h2 := (hn2 n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)).1 τ hτ
        have h3 := (hn3 n (((le_max_right _ _).trans (le_max_right _ _)).trans hn)).1 τ hτ
        exact ⟨h1.2, CmLe_congr (fun p hp => by dsimp only [xn, x]; rw [restrictE_eq_of_mem hp.2, restrictE_eq_of_mem hp.2]) h1.1,
          h2, CmLe_mono_m (by omega) h3.2.2⟩) ε hε
    obtain ⟨N2, hN2⟩ := hres_on_set (Icc (lv.se lamf) 0) (fun _ s => s) (fun s => s)
      lam_hi_J δ_Z_J δ_Zp_J hlamJ1 hδZJ_nn hδZpJ_nn hδZJ_vel hδZpJ_vel
      (fun n s hs => ⟨⟨(hcfn_s0_lt n).le.trans hs.1, hs.2⟩, hlamJn n s hs, hZn_bd_J n s hs, hZpn_bd_J n s hs⟩)
      (fun s hs => ⟨⟨hcf_s0_lt.le.trans hs.1, hs.2⟩, hlamJ0 s hs, hZ_bd_J s hs, hZp_bd_J s hs⟩)
      (fun η hη => by
        obtain ⟨n0, hn0⟩ := hcf_lim.2 η hη
        exact ⟨n0, fun n hn s hs => ⟨((hn0 n hn).2 s hs).1, ((hn0 n hn).2 s hs).2.2⟩⟩)
      (fun η hη => by
        obtain ⟨n1, hn1⟩ := hZΦ_lim η hη
        obtain ⟨n2, hn2⟩ := hZp_cm_lim η hη
        obtain ⟨n3, hn3⟩ := ho_lim η hη
        refine ⟨max n1 (max n2 n3), fun n hn s hs => ?_⟩
        have h1 := (hn1 n ((le_max_left _ _).trans hn)).2 s hs
        have h2 := (hn2 n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)).2 s hs
        have h3 := (hn3 n (((le_max_right _ _).trans (le_max_right _ _)).trans hn)).2 s hs
        exact ⟨h1.2, CmLe_congr (fun p hp => by dsimp only [xn, x]; rw [restrictE_eq_of_mem hp.2, restrictE_eq_of_mem hp.2]) h1.1,
          h2, CmLe_mono_m (by omega) h3.2.2⟩) ε hε
    exact ⟨max N1 N2, fun n hn => ⟨hN1 n ((le_max_left _ _).trans hn), hN2 n ((le_max_right _ _).trans hn)⟩⟩
  exact ⟨hcf_lim, hres_lim, hZΦ_lim⟩

/-! ### 4. Main theorem `SQG.RefClose.full_graph_core` (`sqg.tex` §13.1, `(e:fullgraph)`, `(e:fullbounds)`) -/

set_option maxHeartbeats 1200000 in
/-- **Section 13.1 exact solution on the long cylinder (`(e:fullgraph)`, `(e:fullbounds)`),
unpacked interface matching `Finish.lean` (`full_graph`).** -/
theorem full_graph_core (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ αs : ℝ, 0 < αs ∧ ∀ (K : OldConsts) (τ c₁ CV cr Cr α₀ : ℝ), 0 < τ → τ ≤ 1 → 0 < c₁ →
    0 < CV → 0 < cr → 0 < α₀ → α₀ ≤ αs → α₀ < c₁ / 4 → ∀ i : ℕ,
    ∃ Ci Lm : ℝ, ∀ (L1 : ℝ) (j : ℕ) (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ)
      (𝒦 : Set StripInput) (t0 : StripInput → ℝ) (cf : StripInput → Coeffs),
      lv = level L1 j → 1 ≤ L1 → 2 ≤ j → Lm ≤ lv.L → Tuned S lv.L lamf q Pv →
      (∀ h ∈ 𝒦, h.Admissible K τ c₁ CV lv ∧ Joint lv lamf τ cr Cr h (t0 h) (cf h)) →
      (∀ hn : ℕ → StripInput, (∀ n, hn n ∈ 𝒦) →
        ∃ h ∈ 𝒦, ∃ φ : ℕ → ℕ, StrictMono φ ∧ StripInput.Tendsto lv τ (hn ∘ φ) h) →
      ∃ (o_slow : StripInput → SlowOut)
        (Ψ : StripInput → ℝ → ℝ × ℝ → ℝ × ℝ)
        (Zplus : StripInput → ℝ → ℝ × ℝ → ℝ),
        (∀ h ∈ 𝒦,
          (o_slow h).Good ϱ S.P lv h (t0 h) (cf h) i Ci ∧
          ((∀ s ∈ Icc (cf h).s0 0, PerX (o_slow h).N (Ψ h s) ∧ ∀ p, Ψ h s (-p) = -Ψ h s p) ∧
           (∀ s ∈ Icc (cf h).s0 0, FieldCmLe i (Ψ h s) (lv.Q ^ Ci * exp (-c₁ * lv.L))) ∧
           (∀ k ≤ i, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ k (Ψ h a.1) a.2) (Icc (cf h).s0 0 ×ˢ univ)) ∧
           (∀ t ∈ Icc (t0 h) lv.T, ∀ p ∈ sqr (lv.Rb / 2),
             lv.nu h.F t • Ψ h (lv.s h.F t) ((cf h).lam (lv.s h.F t) * p.1, p.2) = h.V1 t p)) ∧
          (∀ s ∈ Icc (cf h).s0 0,
            PerX (o_slow h).N (Zplus h s) ∧ OddGraph (Zplus h s) ∧ GraphOK S.P (Zplus h s)) ∧
          ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Zplus h a.1 a.2)
            (Icc (cf h).s0 0 ×ˢ (univ ×ˢ S.P.E)) ∧
          IsGraphSol ϱ (some lv.d) S.P (Icc (cf h).s0 0) (cf h).lam (cf h).Bhat
            (fun s p => (o_slow h).Φ s p + Ψ h s p) (Zplus h) ∧
          (∀ s ∈ Icc (cf h).s0 (lv.se lamf),
            CmLe S.P i (fun p => Zplus h s p - (o_slow h).Zb s p)
              (lv.omega lamf α₀ s * (lv.Q ^ Ci * lv.r lamf (lv.se lamf) + Ci / lv.D ^ (1 / 10 : ℝ)))) ∧
          (∀ s ∈ Icc (lv.se lamf) 0,
            CmLe S.P i (fun p => Zplus h s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
              (Ci * lv.r lamf s / lv.L ^ 10 + 1 / lv.D ^ (1 / 12 : ℝ)))) ∧
        ∀ (hn : ℕ → StripInput) (h : StripInput), (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 →
          StripInput.Tendsto lv τ hn h →
          SlowOut.Tendsto S.P i (lv.se lamf) (fun n => t0 (hn n)) (t0 h)
            (fun n => (cf (hn n)).s0) (cf h).s0 (fun n => o_slow (hn n)) (o_slow h) ∧
          ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀,
            (∀ τ' ∈ Icc (0 : ℝ) 1,
              FieldCmLe i (fun p => Ψ (hn n) (timeI (cf (hn n)).s0 (lv.se lamf) τ') p -
                Ψ h (timeI (cf h).s0 (lv.se lamf) τ') p) ε ∧
              CmLe S.P i (fun p => Zplus (hn n) (timeI (cf (hn n)).s0 (lv.se lamf) τ') p -
                Zplus h (timeI (cf h).s0 (lv.se lamf) τ') p) ε) ∧
            ∀ s ∈ Icc (lv.se lamf) 0,
              FieldCmLe i (fun p => Ψ (hn n) s p - Ψ h s p) ε ∧
              CmLe S.P i (fun p => Zplus (hn n) s p - Zplus h s p) ε := by
  refine ⟨1, zero_lt_one, fun K τ c₁ CV cr Cr α₀ hτ hτ1 hc₁ hCV hcr hα₀ _ hαc i => ?_⟩
  have hP := hS.strip
  have hlamC_pos : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  let m : ℕ := max 8 (i + 3)
  have hm8 : 8 ≤ m := le_max_left _ _
  have him : i + 2 ≤ m - 1 := by omega
  have hi_le_m : i ≤ m := by omega
  -- Upstream nodes and helper constants
  obtain ⟨m_res, hRes_all⟩ := ref_residual_full ϱ hS τ cr Cr α₀ c₁ hcr hα₀ hαc m hm8
  let m_s : ℕ := max m_res (m + 2)
  let m_p : ℕ := max m_res (m + 5)
  have hms_res : m_res ≤ m_s := le_max_left _ _
  have hms_m2 : m + 2 ≤ m_s := le_max_right _ _
  have hmp_res : m_res ≤ m_p := le_max_left _ _
  have hmp_m4 : m + 4 ≤ m_p - 1 := by omega
  have hmp8 : 8 ≤ m_p := by omega
  obtain ⟨C_z1, L_z1, hZ1_all⟩ := Z1_bounds hS (m + 2)
  let C₀ : ℝ := max 1 C_z1
  have hC0_ge1 : 1 ≤ C₀ := le_max_left _ _
  have hC0_z1 : C_z1 ≤ C₀ := le_max_right _ _
  obtain ⟨Pm, C_it, L_it, hIt⟩ := iteration_joined ϱ hS cr Cr α₀ hcr hα₀ m hm8 C₀
  obtain ⟨C_s, L_s, hSlow⟩ := slow ϱ S.P hP K τ c₁ CV cr Cr (S.lamC / 2) S.lamC hτ hτ1 hc₁ hCV hcr (by positivity) m_s
  obtain ⟨C_p, L_p, hPure⟩ := pure_wave ϱ hS cr Cr α₀ hcr hα₀ m_p hmp8
  obtain ⟨L_psi, hPsi⟩ := psiField_props ϱ K τ c₁ CV cr Cr (S.lamC / 2) hCV hcr (by positivity) m_s
  obtain ⟨L_psi_t, hPsi_t⟩ := psiField_tendsto ϱ K τ c₁ CV cr Cr (S.lamC / 2) hτ hCV hcr (by positivity) m_s
  let A_res : ℝ := max (max C_s C_p) 1501
  obtain ⟨L_res, hRes⟩ := hRes_all A_res
  obtain ⟨C_sob_m2, hCsob_m2, hSob_m2⟩ := CmLe_of_HmLe hP (m + 2)
  let i1 : ℕ := max 1 i
  have hi1_1 : 1 ≤ i1 := le_max_left _ _
  have hi1_i : i ≤ i1 := le_max_right _ _
  have hi1m : i1 + 2 ≤ m - 1 := by omega
  obtain ⟨C_sob_i, hCsob_i, hSob_i1⟩ := CmLe_of_HmLe hP i1
  have hSob_i : ∀ (M : ℕ) (f : ℝ × ℝ → ℝ) (A : ℝ), 1 ≤ M → 0 ≤ A → PerX (M : ℝ) f →
      ContinuousOn f (univ ×ˢ S.P.E) → HmLe (M : ℝ) S.P (i1 + 2) f A → CmLe S.P i f (C_sob_i * A) :=
    fun M f A hM hA hper hcont hhm => CmLe_mono_m hi1_i (hSob_i1 M f A hM hA hper hcont hhm)
  obtain ⟨C_fr, L_fr, hFr⟩ := Coeffs.freeze cr Cr (S.lamC / 2) S.lamC hcr (by positivity) 15
  obtain ⟨ε_vt, hε_vt, hVelCont⟩ := graphVel_cut_continuousOn_time ϱ hP
  obtain ⟨ε_vel, d₀_vel, hε_vel, hd₀_vel, hRefTend⟩ := refData_tendsto_core ϱ hS m hm8
  let Ci : ℝ := max (max A_res (max C_sob_i (max C_sob_m2 2))) (C_p + 1)
  have hCi_A : A_res ≤ Ci := (le_max_left _ _).trans (le_max_left _ _)
  have hCi_Cs : C_s ≤ Ci := ((le_max_left _ _).trans (le_max_left _ _)).trans hCi_A
  have hCi_1501 : (1501 : ℝ) ≤ Ci := (le_max_right _ _).trans hCi_A
  have hCi_sobi : C_sob_i ≤ Ci := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hCi_Cp1 : C_p + 1 ≤ Ci := le_max_right _ _
  -- Asymptotic thresholds for `Lm`
  let ε_m : ℝ := min ε_vt ε_vel
  have hεm_pos : 0 < ε_m := lt_min hε_vt hε_vel
  let lam_J : ℝ := max 1 (S.lamC + 1)
  have hlamJ1 : 1 ≤ lam_J := le_max_left _ _
  let δ_ok : ℝ := min (S.P.lo / 2) (1 / 2)
  have hδok_pos : 0 < δ_ok := lt_min (by linarith [hP.lo_pos]) (by norm_num)
  let P_big : ℝ := max (max Pm 28) (max (C_s + max Pm 28 + 3000 * ((m + 1 : ℕ) : ℝ)) (C_p + max Pm 28 + 3000 * ((m + 1 : ℕ) : ℝ) + 2))
  obtain ⟨L_d, _, hLd⟩ := level_d_ge_sqrt_D
  obtain ⟨L_se, _, hLse⟩ := levelOK_se_ge_neg_L15 (S.lamC / 2) (by positivity)
  obtain ⟨L_dP, _, hLdP⟩ := levelOK_Q_le_D (max Pm 28) (1 / 2) 1 (by norm_num) zero_lt_one
  obtain ⟨L_dconst, _, hLdconst⟩ := levelOK_Q_le_D 0 (1 / 2) (1 / (max d₀_vel (4 * (S.P.hi + 1)) + 1)) (by norm_num) (by positivity)
  obtain ⟨L_slow, _, hLslow⟩ := levelOK_Q_le_D (C_s + max Pm 28 + 3000 * ((m + 1 : ℕ) : ℝ)) (9 / 10)
    (min (ε_m / 4) (min (1 / 4) (δ_ok / 8))) (by norm_num) (by positivity)
  obtain ⟨L_slow12, _, hLslow12⟩ := levelOK_Q_le_D C_s (49 / 60) (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨L_psi_d, _, hLpsi_d⟩ := levelOK_QD_le_expL (1501 + max Pm 28) 0 c₁ (1 / 4) hc₁ (by norm_num)
  obtain ⟨L_re, _, hLre⟩ := re_superpoly_decay_local (C_p + max Pm 28 + 3000 * ((m + 1 : ℕ) : ℝ) + 1)
    (min (ε_m / (4 * C_sob_m2)) (min (1 / (4 * C_sob_m2)) (δ_ok / (8 * C_sob_m2)))) (by positivity)
  obtain ⟨L_B, _, hLB⟩ := levelOK_exp_l10_le_Q_neg Pm
  obtain ⟨L_frQ, _, hLfrQ⟩ := levelOK_L_pow_le_Q (C_fr + 28) (1 / 2) (by norm_num)
  obtain ⟨L_LQ, _, hLLQ⟩ := levelOK_L_pow_le_Q 1 1 zero_lt_one
  obtain ⟨L_CsobQ, _, hLCsobQ⟩ := levelOK_L_pow_le_Q 0 (1 / (max C_sob_i 1)) (by positivity)
  obtain ⟨L_it1, _, hLit1⟩ := levelOK_Q_le_D C_it (1 / 10) 1 (by norm_num) zero_lt_one
  obtain ⟨L_it2, _, hLit2⟩ := levelOK_Q_exp_logQ_sq_le_D (max C_it 0) (1 / 10) 1 (by norm_num) zero_lt_one
  obtain ⟨L_f12, _, hLf12⟩ := levelOK_Q_exp_logQ_sq_le_D 0 (1 / 60) (min (1 / (2 * C_sob_i)) (δ_ok / (8 * C_sob_i))) (by norm_num) (by positivity)
  let L_alg : ℝ := max 10 (max (2 * C_sob_m2 + 1)
    (max (4 * lam_J ^ (m + 1) * (C₀ + C_sob_m2 + 1) / ε_m + 1)
      (8 * (C₀ + C_sob_m2 + 1) / δ_ok + 1)))
  let Lm : ℝ := max (max (max L_z1 L_it) (max L_s L_p))
    (max (max (max L_psi L_psi_t) (max L_res L_fr))
      (max (max (max L_d L_se) (max L_dP L_dconst))
        (max (max (max L_slow L_slow12) (max L_psi_d L_re))
          (max (max (max L_B L_frQ) (max L_LQ L_CsobQ))
            (max (max L_it1 L_it2) (max L_f12 L_alg))))))
  refine ⟨Ci, Lm, fun L1 j lv lamf q Pv 𝒦 t0 cf hlv hL1 hj hL hT hK hComp => ?_⟩
  -- Unpack `Lm ≤ lv.L` cleanly
  have hL_z1 : L_z1 ≤ lv.L := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hL
  have hL_it : L_it ≤ lv.L := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hL
  have hL_s : L_s ≤ lv.L := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hL
  have hL_p : L_p ≤ lv.L := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hL
  have hL_R1 : max (max L_psi L_psi_t) (max L_res L_fr) ≤ lv.L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_psi : L_psi ≤ lv.L := (le_max_left _ _).trans ((le_max_left _ _).trans hL_R1)
  have hL_psit : L_psi_t ≤ lv.L := (le_max_right _ _).trans ((le_max_left _ _).trans hL_R1)
  have hL_res : L_res ≤ lv.L := (le_max_left _ _).trans ((le_max_right _ _).trans hL_R1)
  have hL_fr : L_fr ≤ lv.L := (le_max_right _ _).trans ((le_max_right _ _).trans hL_R1)
  have hL_R2 : max (max (max L_d L_se) (max L_dP L_dconst))
      (max (max (max L_slow L_slow12) (max L_psi_d L_re))
        (max (max (max L_B L_frQ) (max L_LQ L_CsobQ))
          (max (max L_it1 L_it2) (max L_f12 L_alg)))) ≤ lv.L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL_R2a := (le_max_left _ _).trans hL_R2
  have hL_R2b := (le_max_right _ _).trans hL_R2
  have hL_d : L_d ≤ lv.L := (le_max_left _ _).trans ((le_max_left _ _).trans hL_R2a)
  have hL_se : L_se ≤ lv.L := (le_max_right _ _).trans ((le_max_left _ _).trans hL_R2a)
  have hL_dP : L_dP ≤ lv.L := (le_max_left _ _).trans ((le_max_right _ _).trans hL_R2a)
  have hL_dconst : L_dconst ≤ lv.L := (le_max_right _ _).trans ((le_max_right _ _).trans hL_R2a)
  have hL_R2b1 := (le_max_left _ _).trans hL_R2b
  have hL_R2b2 := (le_max_right _ _).trans hL_R2b
  have hL_slow : L_slow ≤ lv.L := (le_max_left _ _).trans ((le_max_left _ _).trans hL_R2b1)
  have hL_slow12 : L_slow12 ≤ lv.L := (le_max_right _ _).trans ((le_max_left _ _).trans hL_R2b1)
  have hL_psid : L_psi_d ≤ lv.L := (le_max_left _ _).trans ((le_max_right _ _).trans hL_R2b1)
  have hL_re : L_re ≤ lv.L := (le_max_right _ _).trans ((le_max_right _ _).trans hL_R2b1)
  have hL_R2b2a := (le_max_left _ _).trans hL_R2b2
  have hL_R2b2b := (le_max_right _ _).trans hL_R2b2
  have hL_B : L_B ≤ lv.L := (le_max_left _ _).trans ((le_max_left _ _).trans hL_R2b2a)
  have hL_frQ : L_frQ ≤ lv.L := (le_max_right _ _).trans ((le_max_left _ _).trans hL_R2b2a)
  have hL_LQ : L_LQ ≤ lv.L := (le_max_left _ _).trans ((le_max_right _ _).trans hL_R2b2a)
  have hL_CsobQ : L_CsobQ ≤ lv.L := (le_max_right _ _).trans ((le_max_right _ _).trans hL_R2b2a)
  have hL_it1 : L_it1 ≤ lv.L := (le_max_left _ _).trans ((le_max_left _ _).trans hL_R2b2b)
  have hL_it2 : L_it2 ≤ lv.L := (le_max_right _ _).trans ((le_max_left _ _).trans hL_R2b2b)
  have hL_f12 : L_f12 ≤ lv.L := (le_max_left _ _).trans ((le_max_right _ _).trans hL_R2b2b)
  have hL_alg : L_alg ≤ lv.L := (le_max_right _ _).trans ((le_max_right _ _).trans hL_R2b2b)
  -- Basic level facts
  have hOK : LevelOK lv := hlv ▸ levelOK_level L1 j hL1 hj
  have hL10 : 10 ≤ lv.L := (le_max_left _ _).trans hL_alg
  have hL1_lv : 1 ≤ lv.L := by linarith
  have hLpos : 0 < lv.L := by linarith
  have hQ_ge1 : 1 ≤ lv.Q := hOK.Q_eq ▸ Real.one_le_exp (sq_nonneg _)
  have hQ_pos : 0 < lv.Q := by linarith
  have hD_ge1 : 1 ≤ lv.D := Real.one_le_exp (by positivity)
  have hD_pos : 0 < lv.D := by linarith
  have hH_pos : 0 < lv.H := lt_of_lt_of_le zero_lt_one (level_one_le_H hlv hL1)
  have hlam_lo : S.lamC / 2 ≤ lamf := hT.near
  have hlam_hi : lamf ≤ S.lamC := hT.lt.le
  have hlam_pos : 0 < lamf := lt_of_lt_of_le (by positivity) hlam_lo
  have hL_le_Q : lv.L ≤ lv.Q := by simpa using hLLQ lv hL_LQ hOK
  have hCsobi_le_Q : C_sob_i ≤ lv.Q := by
    have h1 := hLCsobQ lv hL_CsobQ hOK
    rw [Real.rpow_zero] at h1
    have hpos : 0 < max C_sob_i 1 := by positivity
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos, one_mul] at h1
    exact (le_max_left _ _).trans h1
  -- Set `N := ⌈lv.D ^ (6/5)⌉₊` and obtain `Ap` via `exists_ApStrict`
  let N : ℕ := ⌈lv.D ^ (6 / 5 : ℝ)⌉₊
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ lv.D ^ (6 / 5 : ℝ) := Real.one_le_rpow hD_ge1 (by positivity)
    exact_mod_cast this.trans (Nat.le_ceil _)
  obtain ⟨Ap, hAp⟩ := exists_ApStrict hS lv lamf N hLpos hlam_pos hN1
  -- Step A: Apply `SQG.slow`
  have hL_params : L_s ≤ Params.L L1 j := by simpa [hlv, level] using hL_s
  obtain ⟨o_slow, ho_good, ho_tend⟩ := hSlow L1 j lamf 𝒦 t0 cf hL1 hj hL_params hlam_lo hlam_hi
    (by simpa [hlv] using hK) (by simpa [hlv] using hComp)
  have ho_good' : ∀ h ∈ 𝒦, (o_slow h).Good ϱ S.P lv h (t0 h) (cf h) m_s C_s := by simpa [hlv] using ho_good
  have ho_tend' : ∀ (hn : ℕ → StripInput) (h : StripInput), (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 →
      StripInput.Tendsto lv τ hn h →
      SlowOut.Tendsto S.P m_s (lv.se lamf) (fun n => t0 (hn n)) (t0 h)
        (fun n => (cf (hn n)).s0) (cf h).s0 (fun n => o_slow (hn n)) (o_slow h) := by simpa [hlv] using ho_tend
  -- Step B: Apply `SQG.pure_wave` on `𝒦_cf := cf '' 𝒦`
  let 𝒦_cf : Set Coeffs := cf '' 𝒦
  have hKcf_ok : ∀ c' ∈ 𝒦_cf, c'.OK cr Cr lv lamf := by
    rintro _ ⟨h, hh, rfl⟩; exact (hK h hh).2.rates
  have hKcf_comp : Coeffs.Compact (lv.se lamf) 𝒦_cf := by
    intro cn hcn
    choose hn hhn hceq using hcn
    obtain ⟨h, hh, φ, hφ, hlim⟩ := hComp hn hhn
    refine ⟨cf h, ⟨h, hh, rfl⟩, φ, hφ, ?_⟩
    have hfun : cn ∘ φ = fun n => cf (hn (φ n)) := by funext n; exact (hceq (φ n)).symm
    rw [hfun]
    exact (joint_continuous lv hH_pos lamf τ cr Cr hlam_pos hτ K (hn ∘ φ) h (fun n => t0 (hn (φ n))) (t0 h)
      (fun n => cf (hn (φ n))) (cf h) (fun n => (hK _ (hhn (φ n))).1.old) (hK h hh).1.old
      (fun n => (hK _ (hhn (φ n))).2) (hK h hh).2 hlim).2
  obtain ⟨Zp, hZp_good, hZp_tend⟩ := hPure lv lamf q Pv 𝒦_cf hL_p hOK hT hKcf_ok hKcf_comp
  -- Step C: Construct `Ψ h` via `psiField`
  let Ψ : StripInput → ℝ → ℝ × ℝ → ℝ × ℝ := fun h => psiField ϱ lv h (t0 h) (cf h) N
  have hΨ_props : ∀ h ∈ 𝒦,
      (∀ s : ℝ, PerX N (Ψ h s) ∧ ∀ p, Ψ h s (-p) = -Ψ h s p) ∧
      (∀ s : ℝ, FieldCmLe m_s (Ψ h s) (lv.Q ^ (1501 : ℝ) * exp (-c₁ * lv.L))) ∧
      (∀ k ≤ m_s, Continuous (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ k (Ψ h a.1) a.2)) ∧
      (∀ t ∈ Icc (t0 h) lv.T, ∀ p ∈ sqr (lv.Rb / 2),
        lv.nu h.F t • Ψ h (lv.s h.F t) ((cf h).lam (lv.s h.F t) * p.1, p.2) = h.V1 t p) := fun h hh =>
    hPsi L1 j lv lamf h (t0 h) (cf h) N hlv hL1 hj hL_psi hlam_lo rfl (hK h hh).1 (hK h hh).2
  have hΨ_lim_all : ∀ (hn : ℕ → StripInput) (h : StripInput), (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 →
      StripInput.Tendsto lv τ hn h →
      ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀,
        (∀ τ' ∈ Icc (0 : ℝ) 1,
          FieldCmLe m_s (fun p => Ψ (hn n) (timeI (cf (hn n)).s0 (lv.se lamf) τ') p -
            Ψ h (timeI (cf h).s0 (lv.se lamf) τ') p) ε) ∧
        ∀ s ∈ Icc (lv.se lamf) 0, FieldCmLe m_s (fun p => Ψ (hn n) s p - Ψ h s p) ε :=
    fun hn h hhn hh hlim =>
      hPsi_t L1 j lv lamf N hn h (fun n => t0 (hn n)) (t0 h) (fun n => cf (hn n)) (cf h)
        hlv hL1 hj hL_psit hlam_lo rfl (fun n => hK _ (hhn n)) (hK h hh).1 (hK h hh).2 hlim
  -- Step D: Verify ALL numeric scale inequalities (BEFORE introducing `lv.d`!)
  have hZ1_cm : CmLe S.P (m + 2) (Z1 S lamf (lv.L ^ 12)⁻¹ q Pv) C_z1 := hZ1_all lv.L lamf q Pv hL_z1 hT
  have hse_15 : -(lv.L ^ (15 : ℝ)) ≤ lv.se lamf := hLse lv lamf hL_se hOK hlam_lo
  have hD12_Pm : lv.Q ^ Pm ≤ lv.D ^ (1 / 2 : ℝ) := by
    have h1 := hLdP lv hL_dP hOK; rw [one_mul] at h1
    exact (Real.rpow_le_rpow_of_exponent_le hQ_ge1 (le_max_left _ _)).trans h1
  have hD12_L28 : lv.L ^ 28 ≤ lv.D ^ (1 / 2 : ℝ) := by
    have h1 := hLdP lv hL_dP hOK; rw [one_mul] at h1
    have h2 : lv.L ^ 28 ≤ lv.Q ^ (28 : ℝ) := by
      rw [show (28 : ℝ) = ((28 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ hLpos.le hL_le_Q 28
    exact h2.trans ((Real.rpow_le_rpow_of_exponent_le hQ_ge1 (le_max_right _ _)).trans h1)
  have hD12_const : max d₀_vel (4 * (S.P.hi + 1)) ≤ lv.D ^ (1 / 2 : ℝ) := by
    have h1 := hLdconst lv hL_dconst hOK
    rw [Real.rpow_zero] at h1
    have hpos : 0 < max d₀_vel (4 * (S.P.hi + 1)) + 1 := by positivity
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos, one_mul] at h1
    linarith
  have hslow_master : lv.Q ^ (C_s + max Pm 28 + 3000 * ((m + 1 : ℕ) : ℝ)) / lv.D ^ (9 / 10 : ℝ) ≤
      min (ε_m / 4) (min (1 / 4) (δ_ok / 8)) := by
    rw [div_le_iff₀ (by positivity)]
    exact hLslow lv hL_slow hOK
  have hQ_pow_split : ∀ (a b : ℝ), 0 ≤ b → lv.Q ^ a ≤ lv.Q ^ (a + b) := fun a b hb =>
    Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith)
  have hslow_Pm : lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) ≤ lv.Q ^ (-Pm) / 2 := by
    have h1 : lv.Q ^ C_s * lv.Q ^ Pm ≤ lv.Q ^ (C_s + max Pm 28 + 3000 * ((m + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add hQ_pos]; exact Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith [le_max_left Pm 28, show (0 : ℝ) ≤ 3000 * ((m + 1 : ℕ) : ℝ) by positivity])
    have h2 : lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) * lv.Q ^ Pm ≤ 1 / 2 := by
      calc lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) * lv.Q ^ Pm
          = (lv.Q ^ C_s * lv.Q ^ Pm) / lv.D ^ (9 / 10 : ℝ) := by ring
        _ ≤ lv.Q ^ (C_s + max Pm 28 + 3000 * ((m + 1 : ℕ) : ℝ)) / lv.D ^ (9 / 10 : ℝ) := div_le_div_of_nonneg_right h1 (by positivity)
        _ ≤ 1 / 4 := hslow_master.trans ((min_le_right _ _).trans (min_le_left _ _))
        _ ≤ 1 / 2 := by norm_num
    have : lv.Q ^ (-Pm) / 2 = (1 / 2) / lv.Q ^ Pm := by rw [Real.rpow_neg hQ_pos.le]; ring
    rw [this, le_div_iff₀ (Real.rpow_pos_of_pos hQ_pos _)]
    exact h2
  have hslow_L28 : lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) ≤ 1 / (4 * lv.L ^ 28) := by
    have hL28_Q : lv.L ^ 28 ≤ lv.Q ^ (28 : ℝ) := by
      rw [show (28 : ℝ) = ((28 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ hLpos.le hL_le_Q 28
    have h1 : lv.Q ^ C_s * lv.Q ^ (28 : ℝ) ≤ lv.Q ^ (C_s + max Pm 28 + 3000 * ((m + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add hQ_pos]; exact Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith [le_max_right Pm 28, show (0 : ℝ) ≤ 3000 * ((m + 1 : ℕ) : ℝ) by positivity])
    rw [le_div_iff₀ (by positivity)]
    calc lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) * (4 * lv.L ^ 28)
        ≤ lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) * (4 * lv.Q ^ (28 : ℝ)) := by gcongr
      _ = 4 * ((lv.Q ^ C_s * lv.Q ^ (28 : ℝ)) / lv.D ^ (9 / 10 : ℝ)) := by ring
      _ ≤ 4 * (lv.Q ^ (C_s + max Pm 28 + 3000 * ((m + 1 : ℕ) : ℝ)) / lv.D ^ (9 / 10 : ℝ)) := by gcongr
      _ ≤ 4 * (1 / 4) := mul_le_mul_of_nonneg_left (hslow_master.trans ((min_le_right _ _).trans (min_le_left _ _))) (by norm_num)
      _ = 1 := by norm_num
  have hslow_vel : (lv.Q ^ (3000 : ℝ)) ^ (m + 1) * (lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ)) ≤ ε_m / 4 := by
    have hQpow : (lv.Q ^ (3000 : ℝ)) ^ (m + 1) * lv.Q ^ C_s ≤ lv.Q ^ (C_s + max Pm 28 + 3000 * ((m + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast (lv.Q ^ (3000 : ℝ)) (m + 1), ← Real.rpow_mul hQ_pos.le, ← Real.rpow_add hQ_pos]
      exact Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith [le_max_right Pm 28])
    calc (lv.Q ^ (3000 : ℝ)) ^ (m + 1) * (lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ))
        = ((lv.Q ^ (3000 : ℝ)) ^ (m + 1) * lv.Q ^ C_s) / lv.D ^ (9 / 10 : ℝ) := by ring
      _ ≤ lv.Q ^ (C_s + max Pm 28 + 3000 * ((m + 1 : ℕ) : ℝ)) / lv.D ^ (9 / 10 : ℝ) := div_le_div_of_nonneg_right hQpow (by positivity)
      _ ≤ ε_m / 4 := hslow_master.trans (min_le_left _ _)
  have hslow_12 : lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) ≤ (1 / 2) / lv.D ^ (1 / 12 : ℝ) := by
    have h1 := hLslow12 lv hL_slow12 hOK
    have hD_split : lv.D ^ (49 / 60 : ℝ) * lv.D ^ (1 / 12 : ℝ) = lv.D ^ (9 / 10 : ℝ) := by
      rw [← Real.rpow_add hD_pos]; norm_num
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc lv.Q ^ C_s * lv.D ^ (1 / 12 : ℝ)
        ≤ (1 / 2 * lv.D ^ (49 / 60 : ℝ)) * lv.D ^ (1 / 12 : ℝ) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 / 2 * (lv.D ^ (49 / 60 : ℝ) * lv.D ^ (1 / 12 : ℝ)) := by ring
      _ = 1 / 2 * lv.D ^ (9 / 10 : ℝ) := by rw [hD_split]
  have hpsi_master : lv.Q ^ (1501 + max Pm 28) * exp (-c₁ * lv.L) ≤ 1 / 4 := by
    have h1 := hLpsi_d lv hL_psid hOK
    rw [Real.rpow_zero, mul_one] at h1
    calc lv.Q ^ (1501 + max Pm 28) * exp (-c₁ * lv.L)
        ≤ (1 / 4 * exp (c₁ * lv.L)) * exp (-c₁ * lv.L) := mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = 1 / 4 * (exp (c₁ * lv.L) * exp (-(c₁ * lv.L))) := by ring
      _ = 1 / 4 := by rw [← exp_add, add_neg_cancel, exp_zero, mul_one]
  have hpsi_Pm : lv.Q ^ (1501 : ℝ) * exp (-c₁ * lv.L) ≤ lv.Q ^ (-Pm) / 2 := by
    have h1 : lv.Q ^ (1501 : ℝ) * lv.Q ^ Pm ≤ lv.Q ^ (1501 + max Pm 28) := by
      rw [← Real.rpow_add hQ_pos]; exact Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith [le_max_left Pm 28])
    have : lv.Q ^ (-Pm) / 2 = (1 / 2) / lv.Q ^ Pm := by rw [Real.rpow_neg hQ_pos.le]; ring
    rw [this, le_div_iff₀ (Real.rpow_pos_of_pos hQ_pos _)]
    calc lv.Q ^ (1501 : ℝ) * exp (-c₁ * lv.L) * lv.Q ^ Pm
        = (lv.Q ^ (1501 : ℝ) * lv.Q ^ Pm) * exp (-c₁ * lv.L) := by ring
      _ ≤ lv.Q ^ (1501 + max Pm 28) * exp (-c₁ * lv.L) := mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ ≤ 1 / 4 := hpsi_master
      _ ≤ 1 / 2 := by norm_num
  have hpsi_L28 : lv.Q ^ (1501 : ℝ) * exp (-c₁ * lv.L) ≤ 1 / (4 * lv.L ^ 28) := by
    have hL28_Q : lv.L ^ 28 ≤ lv.Q ^ (28 : ℝ) := by
      rw [show (28 : ℝ) = ((28 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ hLpos.le hL_le_Q 28
    have h1 : lv.Q ^ (1501 : ℝ) * lv.Q ^ (28 : ℝ) ≤ lv.Q ^ (1501 + max Pm 28) := by
      rw [← Real.rpow_add hQ_pos]; exact Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith [le_max_right Pm 28])
    rw [le_div_iff₀ (by positivity)]
    calc lv.Q ^ (1501 : ℝ) * exp (-c₁ * lv.L) * (4 * lv.L ^ 28)
        ≤ lv.Q ^ (1501 : ℝ) * exp (-c₁ * lv.L) * (4 * lv.Q ^ (28 : ℝ)) := by gcongr
      _ = 4 * ((lv.Q ^ (1501 : ℝ) * lv.Q ^ (28 : ℝ)) * exp (-c₁ * lv.L)) := by ring
      _ ≤ 4 * (lv.Q ^ (1501 + max Pm 28) * exp (-c₁ * lv.L)) := by gcongr
      _ ≤ 4 * (1 / 4) := by gcongr
      _ = 1 := by norm_num
  have hre_master : C_sob_m2 * (lv.Q ^ (C_p + max Pm 28 + 3000 * ((m + 1 : ℕ) : ℝ) + 1) * lv.r lamf (lv.se lamf)) ≤
      min (ε_m / 4) (min (1 / 4) (δ_ok / 8)) := by
    have h1 := hLre lv lamf hL_re hOK hlam_pos
    calc C_sob_m2 * (lv.Q ^ (C_p + max Pm 28 + 3000 * ((m + 1 : ℕ) : ℝ) + 1) * lv.r lamf (lv.se lamf))
        ≤ C_sob_m2 * min (ε_m / (4 * C_sob_m2)) (min (1 / (4 * C_sob_m2)) (δ_ok / (8 * C_sob_m2))) :=
          mul_le_mul_of_nonneg_left h1 hCsob_m2.le
      _ ≤ min (ε_m / 4) (min (1 / 4) (δ_ok / 8)) := by
          refine le_min ?_ (le_min ?_ ?_)
          · calc _ ≤ C_sob_m2 * (ε_m / (4 * C_sob_m2)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hCsob_m2.le
              _ = ε_m / 4 := by field_simp [hCsob_m2.ne']
          · calc _ ≤ C_sob_m2 * (1 / (4 * C_sob_m2)) := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hCsob_m2.le
              _ = 1 / 4 := by field_simp [hCsob_m2.ne']
          · calc _ ≤ C_sob_m2 * (δ_ok / (8 * C_sob_m2)) := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hCsob_m2.le
              _ = δ_ok / 8 := by field_simp [hCsob_m2.ne']
  have hre_Pm : C_sob_m2 * (lv.Q ^ C_p * lv.r lamf (lv.se lamf)) ≤ lv.Q ^ (-Pm) / 2 := by
    have h1 : lv.Q ^ C_p * lv.Q ^ Pm ≤ lv.Q ^ (C_p + max Pm 28 + 3000 * ((m + 1 : ℕ) : ℝ) + 1) := by
      rw [← Real.rpow_add hQ_pos]; exact Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith [le_max_left Pm 28, show (0 : ℝ) ≤ 3000 * ((m + 1 : ℕ) : ℝ) by positivity])
    have : lv.Q ^ (-Pm) / 2 = (1 / 2) / lv.Q ^ Pm := by rw [Real.rpow_neg hQ_pos.le]; ring
    rw [this, le_div_iff₀ (Real.rpow_pos_of_pos hQ_pos _)]
    have hre_nn : 0 ≤ lv.r lamf (lv.se lamf) := by unfold Level.r; positivity
    calc C_sob_m2 * (lv.Q ^ C_p * lv.r lamf (lv.se lamf)) * lv.Q ^ Pm
        = C_sob_m2 * ((lv.Q ^ C_p * lv.Q ^ Pm) * lv.r lamf (lv.se lamf)) := by ring
      _ ≤ C_sob_m2 * (lv.Q ^ (C_p + max Pm 28 + 3000 * ((m + 1 : ℕ) : ℝ) + 1) * lv.r lamf (lv.se lamf)) := by gcongr
      _ ≤ 1 / 4 := hre_master.trans ((min_le_right _ _).trans (min_le_left _ _))
      _ ≤ 1 / 2 := by norm_num
  have hre_vel : (lv.Q ^ (3000 : ℝ)) ^ (m + 1) * (C_sob_m2 * (lv.Q ^ C_p * lv.r lamf (lv.se lamf))) ≤ ε_m / 4 := by
    have h1 : (lv.Q ^ (3000 : ℝ)) ^ (m + 1) * lv.Q ^ C_p ≤ lv.Q ^ (C_p + max Pm 28 + 3000 * ((m + 1 : ℕ) : ℝ) + 1) := by
      rw [← Real.rpow_natCast (lv.Q ^ (3000 : ℝ)) (m + 1), ← Real.rpow_mul hQ_pos.le, ← Real.rpow_add hQ_pos]
      exact Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith [le_max_right Pm 28])
    have hre_nn : 0 ≤ lv.r lamf (lv.se lamf) := by unfold Level.r; positivity
    calc (lv.Q ^ (3000 : ℝ)) ^ (m + 1) * (C_sob_m2 * (lv.Q ^ C_p * lv.r lamf (lv.se lamf)))
        = C_sob_m2 * (((lv.Q ^ (3000 : ℝ)) ^ (m + 1) * lv.Q ^ C_p) * lv.r lamf (lv.se lamf)) := by ring
      _ ≤ C_sob_m2 * (lv.Q ^ (C_p + max Pm 28 + 3000 * ((m + 1 : ℕ) : ℝ) + 1) * lv.r lamf (lv.se lamf)) := by gcongr
      _ ≤ ε_m / 4 := hre_master.trans (min_le_left _ _)
  have hB_Pm : exp (-(lv.l ^ (1 / 10 : ℝ)) / 2) ≤ lv.Q ^ (-Pm) := hLB lv hL_B hOK
  have hZ2_L28 : C_sob_m2 / lv.L ^ 32 ≤ 1 / (2 * lv.L ^ 28) := by
    have h1 : 2 * C_sob_m2 ≤ lv.L := by linarith [(le_max_left _ _).trans ((le_max_right _ _).trans hL_alg)]
    have hL4 : lv.L ≤ lv.L ^ 4 := le_self_pow₀ hL1_lv (by norm_num)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc C_sob_m2 * (2 * lv.L ^ 28) = (2 * C_sob_m2) * lv.L ^ 28 := by ring
      _ ≤ lv.L ^ 4 * lv.L ^ 28 := mul_le_mul_of_nonneg_right (h1.trans hL4) (by positivity)
      _ = 1 * lv.L ^ 32 := by ring
  have hfr_L28 : lv.L ^ C_fr / lv.Q ≤ 1 / (2 * lv.L ^ 28) := by
    have h1 := hLfrQ lv hL_frQ hOK
    have hL28_r : lv.L ^ (28 : ℝ) = lv.L ^ 28 := by rw [show (28 : ℝ) = ((28 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [div_le_div_iff₀ hQ_pos (by positivity)]
    calc lv.L ^ C_fr * (2 * lv.L ^ 28) = 2 * (lv.L ^ C_fr * lv.L ^ (28 : ℝ)) := by rw [hL28_r]; ring
      _ = 2 * lv.L ^ (C_fr + 28) := by rw [← Real.rpow_add hLpos]
      _ ≤ 2 * (1 / 2 * lv.Q) := by gcongr
      _ = 1 * lv.Q := by ring
  have hJ_vel : lam_J ^ (m + 1) * (lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) + C₀ / lv.L ^ 22 + C_sob_m2 / lv.L ^ 32) ≤ ε_m := by
    have hL_j : 4 * lam_J ^ (m + 1) * (C₀ + C_sob_m2 + 1) / ε_m ≤ lv.L := by
      linarith [(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL_alg))]
    have hL_j' : lam_J ^ (m + 1) * (C₀ + C_sob_m2 + 1) / lv.L ≤ ε_m / 4 := by
      rw [div_le_iff₀ hεm_pos] at hL_j
      rw [div_le_iff₀ hLpos]
      linarith
    have hL22 : lv.L ≤ lv.L ^ 22 := le_self_pow₀ hL1_lv (by norm_num)
    have hL32 : lv.L ≤ lv.L ^ 32 := le_self_pow₀ hL1_lv (by norm_num)
    have hC0_J : lam_J ^ (m + 1) * (C₀ / lv.L ^ 22 + C_sob_m2 / lv.L ^ 32) ≤ ε_m / 4 := by
      calc lam_J ^ (m + 1) * (C₀ / lv.L ^ 22 + C_sob_m2 / lv.L ^ 32)
          ≤ lam_J ^ (m + 1) * (C₀ / lv.L + C_sob_m2 / lv.L) := by gcongr
        _ = lam_J ^ (m + 1) * (C₀ + C_sob_m2) / lv.L := by ring
        _ ≤ lam_J ^ (m + 1) * (C₀ + C_sob_m2 + 1) / lv.L :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hLpos.le
        _ ≤ ε_m / 4 := hL_j'
    have hs_J : lam_J ^ (m + 1) * (lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ)) ≤ ε_m / 4 := by
      have h1 : lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) ≤ 1 / lv.L := by
        have hL28 : lv.L ≤ 4 * lv.L ^ 28 := by
          have := le_self_pow₀ hL1_lv (show 28 ≠ 0 by norm_num); linarith
        exact hslow_L28.trans (div_le_div_of_nonneg_left zero_le_one hLpos hL28)
      calc lam_J ^ (m + 1) * (lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ))
          ≤ lam_J ^ (m + 1) * (1 / lv.L) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = lam_J ^ (m + 1) * 1 / lv.L := by ring
        _ ≤ lam_J ^ (m + 1) * (C₀ + C_sob_m2 + 1) / lv.L :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hLpos.le
        _ ≤ ε_m / 4 := hL_j'
    linarith
  have hZ_vt_I : (lv.Q ^ (3000 : ℝ)) ^ 3 * (lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) +
      C_sob_m2 * (lv.Q ^ C_p * lv.r lamf (lv.se lamf))) ≤ ε_vt := by
    have hpow : (lv.Q ^ (3000 : ℝ)) ^ 3 ≤ (lv.Q ^ (3000 : ℝ)) ^ (m + 1) :=
      pow_le_pow_right₀ (Real.one_le_rpow hQ_ge1 (by norm_num)) (by omega)
    have hnn : 0 ≤ lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) + C_sob_m2 * (lv.Q ^ C_p * lv.r lamf (lv.se lamf)) := by
      unfold Level.r; positivity
    calc (lv.Q ^ (3000 : ℝ)) ^ 3 * (lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) + C_sob_m2 * (lv.Q ^ C_p * lv.r lamf (lv.se lamf)))
        ≤ (lv.Q ^ (3000 : ℝ)) ^ (m + 1) * (lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) + C_sob_m2 * (lv.Q ^ C_p * lv.r lamf (lv.se lamf))) :=
          mul_le_mul_of_nonneg_right hpow hnn
      _ = (lv.Q ^ (3000 : ℝ)) ^ (m + 1) * (lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ)) +
          (lv.Q ^ (3000 : ℝ)) ^ (m + 1) * (C_sob_m2 * (lv.Q ^ C_p * lv.r lamf (lv.se lamf))) := by ring
      _ ≤ ε_m / 4 + ε_m / 4 := add_le_add hslow_vel hre_vel
      _ ≤ ε_vt := by linarith [min_le_left ε_vt ε_vel]
  have hZ_vt_J : lam_J ^ 3 * (lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) + C₀ / lv.L ^ 22 + C_sob_m2 / lv.L ^ 32) ≤ ε_vt := by
    have hpow : lam_J ^ 3 ≤ lam_J ^ (m + 1) := pow_le_pow_right₀ hlamJ1 (by omega)
    calc lam_J ^ 3 * (lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) + C₀ / lv.L ^ 22 + C_sob_m2 / lv.L ^ 32)
        ≤ lam_J ^ (m + 1) * (lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) + C₀ / lv.L ^ 22 + C_sob_m2 / lv.L ^ 32) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ ≤ ε_m := hJ_vel
      _ ≤ ε_vt := min_le_left _ _
  have hIt_b1 : lv.Q ^ C_it * (1 / lv.D ^ (1 / 5 : ℝ)) ≤ 1 / lv.D ^ (1 / 10 : ℝ) := by
    have h1 := hLit1 lv hL_it1 hOK; rw [one_mul] at h1
    have hD_split : lv.D ^ (1 / 10 : ℝ) * lv.D ^ (1 / 10 : ℝ) = lv.D ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_add hD_pos]; norm_num
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc lv.Q ^ C_it * lv.D ^ (1 / 10 : ℝ) ≤ lv.D ^ (1 / 10 : ℝ) * lv.D ^ (1 / 10 : ℝ) := by gcongr
      _ = 1 * lv.D ^ (1 / 5 : ℝ) := by rw [one_mul, hD_split]
  have hIt_b2 : lv.Q ^ C_it * exp (log lv.Q ^ 2) * (1 / lv.D ^ (1 / 10 : ℝ)) ≤ 1 := by
    have h1 := hLit2 lv hL_it2 hOK; rw [one_mul] at h1
    have hQle : lv.Q ^ C_it ≤ lv.Q ^ max C_it 0 := Real.rpow_le_rpow_of_exponent_le hQ_ge1 (le_max_left _ _)
    rw [mul_one_div, div_le_one (by positivity)]
    exact (mul_le_mul_of_nonneg_right hQle (exp_pos _).le).trans h1
  have hf_12 : C_sob_i * exp (log lv.Q ^ 2) / lv.D ^ (1 / 10 : ℝ) ≤ (1 / 2) / lv.D ^ (1 / 12 : ℝ) := by
    have h1 := hLf12 lv hL_f12 hOK; rw [Real.rpow_zero, one_mul] at h1
    have hD_split : lv.D ^ (1 / 60 : ℝ) * lv.D ^ (1 / 12 : ℝ) = lv.D ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_add hD_pos]; norm_num
    have h2 : C_sob_i * exp (log lv.Q ^ 2) ≤ (1 / 2) * lv.D ^ (1 / 60 : ℝ) := by
      calc C_sob_i * exp (log lv.Q ^ 2)
          ≤ C_sob_i * ((1 / (2 * C_sob_i)) * lv.D ^ (1 / 60 : ℝ)) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))) hCsob_i.le
        _ = (1 / 2) * lv.D ^ (1 / 60 : ℝ) := by field_simp [hCsob_i.ne']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc C_sob_i * exp (log lv.Q ^ 2) * lv.D ^ (1 / 12 : ℝ)
        ≤ (1 / 2 * lv.D ^ (1 / 60 : ℝ)) * lv.D ^ (1 / 12 : ℝ) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 1 / 2 * (lv.D ^ (1 / 60 : ℝ) * lv.D ^ (1 / 12 : ℝ)) := by ring
      _ = 1 / 2 * lv.D ^ (1 / 10 : ℝ) := by rw [hD_split]
  have hf_ok : C_sob_i * exp (log lv.Q ^ 2) / lv.D ^ (1 / 10 : ℝ) ≤ δ_ok / 4 := by
    have h1 := hLf12 lv hL_f12 hOK; rw [Real.rpow_zero, one_mul] at h1
    have hD10 : lv.D ^ (1 / 60 : ℝ) ≤ lv.D ^ (1 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num)
    have h2 : C_sob_i * exp (log lv.Q ^ 2) ≤ (δ_ok / 8) * lv.D ^ (1 / 10 : ℝ) := by
      calc C_sob_i * exp (log lv.Q ^ 2)
          ≤ C_sob_i * ((δ_ok / (8 * C_sob_i)) * lv.D ^ (1 / 60 : ℝ)) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))) hCsob_i.le
        _ = (δ_ok / 8) * lv.D ^ (1 / 60 : ℝ) := by field_simp [hCsob_i.ne']
        _ ≤ (δ_ok / 8) * lv.D ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_left hD10 (by positivity)
    rw [div_le_iff₀ (by positivity)]
    linarith [show 0 ≤ (δ_ok / 8) * lv.D ^ (1 / 10 : ℝ) by positivity]
  have hZ_ok_I : lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) + C_sob_m2 * (lv.Q ^ C_p * lv.r lamf (lv.se lamf)) ≤ δ_ok / 2 := by
    have h1 : lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) ≤ lv.Q ^ (C_s + max Pm 28 + 3000 * ((m + 1 : ℕ) : ℝ)) / lv.D ^ (9 / 10 : ℝ) :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith [le_max_right Pm 28, show (0 : ℝ) ≤ 3000 * ((m + 1 : ℕ) : ℝ) by positivity])) (by positivity)
    have h2 : C_sob_m2 * (lv.Q ^ C_p * lv.r lamf (lv.se lamf)) ≤
        C_sob_m2 * (lv.Q ^ (C_p + max Pm 28 + 3000 * ((m + 1 : ℕ) : ℝ) + 1) * lv.r lamf (lv.se lamf)) := by
      have hre_nn : 0 ≤ lv.r lamf (lv.se lamf) := by unfold Level.r; positivity
      have hQle : lv.Q ^ C_p ≤ lv.Q ^ (C_p + max Pm 28 + 3000 * ((m + 1 : ℕ) : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith [le_max_right Pm 28, show (0 : ℝ) ≤ 3000 * ((m + 1 : ℕ) : ℝ) by positivity])
      gcongr
    have h1' := h1.trans (hslow_master.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2' := h2.trans (hre_master.trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  have hZ_ok_J : lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) + C₀ / lv.L ^ 22 + C_sob_m2 / lv.L ^ 32 ≤ δ_ok / 2 := by
    have hL_d8 : 8 * (C₀ + C_sob_m2 + 1) / δ_ok ≤ lv.L := by
      linarith [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL_alg))]
    have hL_d8' : (C₀ + C_sob_m2 + 1) / lv.L ≤ δ_ok / 8 := by
      rw [div_le_iff₀ hδok_pos] at hL_d8; rw [div_le_iff₀ hLpos]; linarith
    have hL22 : lv.L ≤ lv.L ^ 22 := le_self_pow₀ hL1_lv (by norm_num)
    have hL32 : lv.L ≤ lv.L ^ 32 := le_self_pow₀ hL1_lv (by norm_num)
    have h1 : C₀ / lv.L ^ 22 + C_sob_m2 / lv.L ^ 32 ≤ δ_ok / 8 := by
      calc C₀ / lv.L ^ 22 + C_sob_m2 / lv.L ^ 32 ≤ C₀ / lv.L + C_sob_m2 / lv.L := by gcongr
        _ = (C₀ + C_sob_m2) / lv.L := by ring
        _ ≤ (C₀ + C_sob_m2 + 1) / lv.L := div_le_div_of_nonneg_right (by linarith) hLpos.le
        _ ≤ δ_ok / 8 := hL_d8'
    have h2 : lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) ≤ δ_ok / 8 :=
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hQ_ge1
        (by linarith [le_max_right Pm 28, show (0 : ℝ) ≤ 3000 * ((m + 1 : ℕ) : ℝ) by positivity])) (by positivity)).trans
        (hslow_master.trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  -- Step E: Abstract `d` in `hmain` so `lv.d` NEVER enters any tactic context!
  have hmain : ∀ (d : ℝ), lv.D ^ (1 / 2 : ℝ) ≤ d →
      (∀ h ∈ 𝒦,
        (∀ s ∈ Icc (cf h).s0 0,
          ∃ B, CmLe S.P m (RefData.res ϱ (some d) S.P
            ⟨cf h, fun s p => (o_slow h).Φ s p + Ψ h s p, fun s p => (o_slow h).Zb s p + Zp (cf h) s p⟩ s) B) ∧
        WHmLe N S.P m (Icc (cf h).s0 0) (lv.Wstar lamf α₀)
          (RefData.res ϱ (some d) S.P
            ⟨cf h, fun s p => (o_slow h).Φ s p + Ψ h s p, fun s p => (o_slow h).Zb s p + Zp (cf h) s p⟩)
          (1 / lv.D ^ (1 / 5 : ℝ))) →
      ∃ Zplus : StripInput → ℝ → ℝ × ℝ → ℝ,
        (∀ h ∈ 𝒦,
          (o_slow h).Good ϱ S.P lv h (t0 h) (cf h) i Ci ∧
          ((∀ s ∈ Icc (cf h).s0 0, PerX (o_slow h).N (Ψ h s) ∧ ∀ p, Ψ h s (-p) = -Ψ h s p) ∧
           (∀ s ∈ Icc (cf h).s0 0, FieldCmLe i (Ψ h s) (lv.Q ^ Ci * exp (-c₁ * lv.L))) ∧
           (∀ k ≤ i, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ k (Ψ h a.1) a.2) (Icc (cf h).s0 0 ×ˢ univ)) ∧
           (∀ t ∈ Icc (t0 h) lv.T, ∀ p ∈ sqr (lv.Rb / 2),
             lv.nu h.F t • Ψ h (lv.s h.F t) ((cf h).lam (lv.s h.F t) * p.1, p.2) = h.V1 t p)) ∧
          (∀ s ∈ Icc (cf h).s0 0,
            PerX (o_slow h).N (Zplus h s) ∧ OddGraph (Zplus h s) ∧ GraphOK S.P (Zplus h s)) ∧
          ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Zplus h a.1 a.2)
            (Icc (cf h).s0 0 ×ˢ (univ ×ˢ S.P.E)) ∧
          IsGraphSol ϱ (some d) S.P (Icc (cf h).s0 0) (cf h).lam (cf h).Bhat
            (fun s p => (o_slow h).Φ s p + Ψ h s p) (Zplus h) ∧
          (∀ s ∈ Icc (cf h).s0 (lv.se lamf),
            CmLe S.P i (fun p => Zplus h s p - (o_slow h).Zb s p)
              (lv.omega lamf α₀ s * (lv.Q ^ Ci * lv.r lamf (lv.se lamf) + Ci / lv.D ^ (1 / 10 : ℝ)))) ∧
          (∀ s ∈ Icc (lv.se lamf) 0,
            CmLe S.P i (fun p => Zplus h s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
              (Ci * lv.r lamf s / lv.L ^ 10 + 1 / lv.D ^ (1 / 12 : ℝ)))) ∧
        ∀ (hn : ℕ → StripInput) (h : StripInput), (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 →
          StripInput.Tendsto lv τ hn h →
          SlowOut.Tendsto S.P i (lv.se lamf) (fun n => t0 (hn n)) (t0 h)
            (fun n => (cf (hn n)).s0) (cf h).s0 (fun n => o_slow (hn n)) (o_slow h) ∧
          ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀,
            (∀ τ' ∈ Icc (0 : ℝ) 1,
              FieldCmLe i (fun p => Ψ (hn n) (timeI (cf (hn n)).s0 (lv.se lamf) τ') p -
                Ψ h (timeI (cf h).s0 (lv.se lamf) τ') p) ε ∧
              CmLe S.P i (fun p => Zplus (hn n) (timeI (cf (hn n)).s0 (lv.se lamf) τ') p -
                Zplus h (timeI (cf h).s0 (lv.se lamf) τ') p) ε) ∧
            ∀ s ∈ Icc (lv.se lamf) 0,
              FieldCmLe i (fun p => Ψ (hn n) s p - Ψ h s p) ε ∧
              CmLe S.P i (fun p => Zplus (hn n) s p - Zplus h s p) ε := by
    intro d hd_ge hRes_d
    have hd_Pm : lv.Q ^ Pm ≤ d := hD12_Pm.trans hd_ge
    have hd_L28 : lv.L ^ 28 ≤ d := hD12_L28.trans hd_ge
    have hd_vel : d₀_vel ≤ d := (le_max_left _ _).trans (hD12_const.trans hd_ge)
    have hd_hi : 4 * (S.P.hi + 1) ≤ d := (le_max_right _ _).trans (hD12_const.trans hd_ge)
    let refD : StripInput → RefData := fun h =>
      ⟨cf h, fun s p => (o_slow h).Φ (clampS (cf h).s0 s) p + Ψ h s p,
        fun s p => restrictE S.P (fun q => (o_slow h).Zb s q + Zp (cf h) s q) p⟩
    have hRef_ok_and_odd : ∀ h ∈ 𝒦,
        (refD h).OK ϱ S lv lamf cr Cr α₀ N m (some d) C₀ Pm (1 / lv.D ^ (1 / 5 : ℝ)) ∧
        (∀ s ∈ Icc (cf h).s0 0, OddGraph ((refD h).Z s) ∧ ∀ p, (refD h).Φ s (-p) = -(refD h).Φ s p) := by
      intro h hh
      have hZp_h := hZp_good (cf h) ⟨h, hh, rfl⟩
      have hΨ_h := hΨ_props h hh
      have ho_h := ho_good' h hh
      exact refData_OK_core ϱ hS hcr hL1_lv hOK hT (hK h hh).2 ho_h.N_eq hN1 (by omega) hms_m2 (by omega)
        hCsob_m2 hC0_z1 ho_h hΨ_h.1 hΨ_h.2.1 hΨ_h.2.2.1
        (fun s hs => ⟨(hZp_h.1 s hs).1, (hZp_h.1 s hs).2.1⟩) hZp_h.2.1 hZp_h.2.2.2.1 hZp_h.2.2.2.2
        hZ1_cm hSob_m2 (hFr lv lamf (cf h) hL_fr hOK hlam_lo hlam_hi (hK h hh).2.rates).1
        hVelCont (hRes_d h hh).1 (hRes_d h hh).2 hα₀ hd_Pm hd_L28 hd_hi hse_15
        hslow_Pm hslow_L28 hpsi_Pm hpsi_L28 hre_Pm hB_Pm hZ2_L28 hfr_L28 hZ_vt_I hZ_vt_J
    -- Helper: `RefData.Tendsto` for any convergent sequence `hn → h` in `𝒦`
    have hRef_lim : ∀ (hn : ℕ → StripInput) (h : StripInput), (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 →
        StripInput.Tendsto lv τ hn h →
        RefData.Tendsto ϱ (some d) (N : ℝ) S.P m (lv.se lamf) (fun n => refD (hn n)) (refD h) := by
      intro hn h hhn hh hlim
      have hcf_lim : Coeffs.Tendsto (lv.se lamf) (fun n => cf (hn n)) (cf h) :=
        (joint_continuous lv hH_pos lamf τ cr Cr hlam_pos hτ K hn h (fun n => t0 (hn n)) (t0 h)
          (fun n => cf (hn n)) (cf h) (fun n => (hK _ (hhn n)).1.old) (hK h hh).1.old
          (fun n => (hK _ (hhn n)).2) (hK h hh).2 hlim).2
      have hZp_lim_h := hZp_tend (fun n => cf (hn n)) (cf h) (fun n => ⟨hn n, hhn n, rfl⟩) ⟨h, hh, rfl⟩ hcf_lim
      have ho_lim_h := ho_tend' hn h hhn hh hlim
      have hΨ_lim_h := hΨ_lim_all hn h hhn hh hlim
      let M_Φ : ℝ := lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) + lv.Q ^ (1501 : ℝ) * exp (-c₁ * lv.L)
      let δ_Zp_I : ℝ := C_sob_m2 * (lv.Q ^ C_p * lv.r lamf (lv.se lamf))
      let δ_Z_I : ℝ := lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) + δ_Zp_I
      let δ_Zp_J : ℝ := C₀ / lv.L ^ 22 + C_sob_m2 / lv.L ^ 32
      let δ_Z_J : ℝ := lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) + δ_Zp_J
      have hhh : 0 < lv.h lamf := div_pos hlam_pos (pow_pos hLpos 12)
      have hse_le : lv.se lamf ≤ 0 := by unfold Level.se Level.S Level.h; rw [neg_nonpos]; positivity
      have hZp_I_bd : ∀ g ∈ 𝒦, ∀ s ∈ Icc (cf g).s0 (lv.se lamf), CmLe S.P (m + 2) (Zp (cf g) s) δ_Zp_I := fun g hg s hs => by
        have hZp_g := hZp_good (cf g) ⟨g, hg, rfl⟩
        have hs0 : s ∈ Icc (cf g).s0 0 := ⟨hs.1, hs.2.trans hse_le⟩
        have hω_le : lv.omega lamf α₀ s ≤ 1 := (lv.omega_bounds lamf α₀ s hα₀.le hLpos.le hhh.le hs.2).2
        have hω_nn : 0 ≤ lv.omega lamf α₀ s := by unfold Level.omega; positivity
        have hre_nn : 0 ≤ lv.Q ^ C_p * lv.r lamf (lv.se lamf) := by unfold Level.r; positivity
        have hhm : HmLe 1 S.P (m + 4) (Zp (cf g) s) (lv.Q ^ C_p * lv.r lamf (lv.se lamf)) :=
          Nonlinear.HmLe_mono_m (by omega) (Nonlinear.HmLe_mono_C (mul_nonneg hre_nn hω_nn)
            (mul_le_of_le_one_right hre_nn hω_le) (hZp_g.2.2.2.1 s hs))
        have hcont : ContinuousOn (Zp (cf g) s) (univ ×ˢ S.P.E) :=
          hZp_g.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun p hp => ⟨hs0, hp⟩
        exact hSob_m2 1 _ _ le_rfl hre_nn (hZp_g.1 s hs0).1 hcont hhm
      have hZp_J_bd : ∀ g ∈ 𝒦, ∀ s ∈ Icc (lv.se lamf) 0, CmLe S.P (m + 2) (Zp (cf g) s) δ_Zp_J := fun g hg s hs => by
        have hZp_g := hZp_good (cf g) ⟨g, hg, rfl⟩
        have hs0_lt : (cf g).s0 < lv.se lamf := by rw [(hK g hg).2.s0_eq]; exact (hK g hg).2.s0_lt
        have hs0 : s ∈ Icc (cf g).s0 0 := ⟨hs0_lt.le.trans hs.1, hs.2⟩
        have hr_le : 0 ≤ lv.r lamf s ∧ lv.r lamf s ≤ 1 / lv.L ^ 22 := by
          unfold Level.r; refine ⟨by positivity, div_le_div_of_nonneg_right ?_ (by positivity)⟩
          rw [← exp_zero]; exact exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos hhh.le hs.2)
        have hZ1_s : CmLe S.P (m + 2) (fun p => lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p) (C₀ / lv.L ^ 22) := by
          have h1 := CmLe_smul hP (c := lv.r lamf s) hZ1_cm
          have hCz_nn : 0 ≤ C_z1 := CmLe_nonneg hP hZ1_cm
          refine CmLe_mono_C ?_ h1
          rw [abs_of_nonneg hr_le.1]
          calc lv.r lamf s * C_z1 ≤ (1 / lv.L ^ 22) * C₀ := mul_le_mul hr_le.2 hC0_z1 hCz_nn (by positivity)
            _ = C₀ / lv.L ^ 22 := by ring
        have hbd_le : lv.r lamf s / lv.L ^ 10 ≤ 1 / lv.L ^ 32 := by
          calc lv.r lamf s / lv.L ^ 10 ≤ (1 / lv.L ^ 22) / lv.L ^ 10 := div_le_div_of_nonneg_right hr_le.2 (by positivity)
            _ = 1 / lv.L ^ 32 := by rw [div_div]; congr 1; ring
        have hhm : HmLe 1 S.P (m + 4) (fun p => Zp (cf g) s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p) (1 / lv.L ^ 32) :=
          Nonlinear.HmLe_mono_m (by omega) (Nonlinear.HmLe_mono_C (div_nonneg hr_le.1 (by positivity)) hbd_le (hZp_g.2.2.2.2 s hs))
        have hper : PerX 1 (fun p => Zp (cf g) s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p) :=
          PerX_sub (hZp_g.1 s hs0).1 (PerX_smul _ (PerX_one_Z1 S lamf (lv.L ^ 12)⁻¹ q Pv))
        have hcont : ContinuousOn (fun p => Zp (cf g) s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p) (univ ×ˢ S.P.E) :=
          (hZp_g.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun p hp => ⟨hs0, hp⟩).sub
            (continuousOn_const.mul hZ1_cm.1.continuousOn)
        have hdiff := hSob_m2 1 _ (1 / lv.L ^ 32) le_rfl (by positivity) hper hcont hhm
        rw [mul_one_div] at hdiff
        exact CmLe_congr (fun p _ => by ring) (CmLe_add hP hZ1_s hdiff)
      have hlam_J_all : ∀ g ∈ 𝒦, ∀ s ∈ Icc (lv.se lamf) 0, (cf g).lam s ≤ lam_J := fun g hg s hs => by
        have hs0_lt : (cf g).s0 < lv.se lamf := by rw [(hK g hg).2.s0_eq]; exact (hK g hg).2.s0_lt
        have hs0 : s ∈ Icc (cf g).s0 0 := ⟨hs0_lt.le.trans hs.1, hs.2⟩
        have hfr := (hFr lv lamf (cf g) hL_fr hOK hlam_lo hlam_hi (hK g hg).2.rates).1 s hs0 (hse_15.trans hs.1)
        have hcb_g := coeffs_lam_Bhat_bounds hcr hlam_pos hL1_lv hOK (hK g hg).2.rates
        have hl_pos : 0 < lv.l := hOK.l_eq ▸ Real.rpow_pos_of_pos hLpos _
        have hnn1 : 0 ≤ (cf g).eta s * (cf g).lam s := mul_nonneg (by
          have h1 := ((hK g hg).2.rates.eta_bd s hs0).1
          have h2 : 0 ≤ cr * √((cf g).lam s) / (lv.Q * lv.l ^ 11) := by positivity
          linarith) (hlam_pos.le.trans (hcb_g.2.1 s hs0).1)
        have hL28_le : 1 / (2 * lv.L ^ 28) ≤ 1 := by
          rw [div_le_one (by positivity)]; have : (1 : ℝ) ≤ lv.L ^ 28 := one_le_pow₀ hL1_lv; linarith
        have habs : |(cf g).lam s - lamf| ≤ 1 := by linarith [abs_nonneg ((cf g).Bhat s), abs_nonneg ((cf g).B s)]
        exact (show (cf g).lam s ≤ S.lamC + 1 by linarith [(abs_le.mp habs).2, hT.lt]).trans (le_max_right _ _)
      have hδZI_vel : (lv.Q ^ (3000 : ℝ)) ^ (m + 1) * δ_Z_I ≤ ε_vel := by
        dsimp only [δ_Z_I, δ_Zp_I]
        rw [mul_add]; linarith [hslow_vel, hre_vel, min_le_right ε_vt ε_vel]
      have hδZpI_vel : (lv.Q ^ (3000 : ℝ)) ^ (m + 1) * δ_Zp_I ≤ ε_vel := by
        dsimp only [δ_Zp_I]; linarith [hre_vel, min_le_right ε_vt ε_vel, hεm_pos]
      have hδZJ_vel : lam_J ^ (m + 1) * δ_Z_J ≤ ε_vel := by
        have : δ_Z_J = lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) + C₀ / lv.L ^ 22 + C_sob_m2 / lv.L ^ 32 := by dsimp only [δ_Z_J, δ_Zp_J]; ring
        rw [this]; exact hJ_vel.trans (min_le_right _ _)
      have hδZpJ_vel : lam_J ^ (m + 1) * δ_Zp_J ≤ ε_vel := by
        have hle : δ_Zp_J ≤ δ_Z_J := by dsimp only [δ_Z_J]; linarith [show 0 ≤ lv.Q ^ C_s / lv.D ^ (9 / 10 : ℝ) by positivity]
        exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans hδZJ_vel
      exact hRefTend (M_Φ := M_Φ) (lam_hi_J := lam_J) (δ_Z_I := δ_Z_I) (δ_Zp_I := δ_Zp_I) (δ_Z_J := δ_Z_J) (δ_Zp_J := δ_Zp_J)
        hcr hms_m2 hmp_m4 hL1_lv hOK hlam_pos hN1 (by dsimp only [M_Φ]; positivity) hlamJ1
        (by dsimp only [δ_Z_I, δ_Zp_I]; unfold Level.r; positivity)
        (by dsimp only [δ_Zp_I]; unfold Level.r; positivity)
        (by dsimp only [δ_Z_J, δ_Zp_J]; positivity)
        (by dsimp only [δ_Zp_J]; positivity)
        hd_vel hδZI_vel hδZpI_vel hδZJ_vel hδZpJ_vel
        (fun n => (hK _ (hhn n)).2.rates) (hK h hh).2.rates
        (fun n => by rw [(hK _ (hhn n)).2.s0_eq]; exact (hK _ (hhn n)).2.s0_lt)
        (by rw [(hK h hh).2.s0_eq]; exact (hK h hh).2.s0_lt)
        (fun n => hlam_J_all _ (hhn n)) (hlam_J_all h hh)
        (fun n s hs => by have hNeq : (o_slow (hn n)).N = N := (ho_good' _ (hhn n)).N_eq; rw [← hNeq]; exact ((ho_good' _ (hhn n)).Zb_bd s hs).1)
        (fun s hs => by have hNeq : (o_slow h).N = N := (ho_good' h hh).N_eq; rw [← hNeq]; exact ((ho_good' h hh).Zb_bd s hs).1)
        (fun n => (ho_good' _ (hhn n)).Zb_c1) (ho_good' h hh).Zb_c1
        (fun n s hs => ((hZp_good _ ⟨_, hhn n, rfl⟩).1 s hs).1)
        (fun s hs => ((hZp_good _ ⟨h, hh, rfl⟩).1 s hs).1)
        (fun n => (hZp_good _ ⟨_, hhn n, rfl⟩).2.1) (hZp_good _ ⟨h, hh, rfl⟩).2.1
        (fun n => (hZp_good _ ⟨_, hhn n, rfl⟩).2.2.1) (hZp_good _ ⟨h, hh, rfl⟩).2.2.1
        (fun n s hs => ⟨by have hNeq : (o_slow (hn n)).N = N := (ho_good' _ (hhn n)).N_eq; rw [← hNeq]; exact ((ho_good' _ (hhn n)).Φ_smooth s hs).2.1,
          ((hΨ_props _ (hhn n)).1 s).1,
          FieldCmLe_add (FieldCmLe_mono_m hms_m2 ((ho_good' _ (hhn n)).Φ_bd s hs))
            (FieldCmLe_mono_m hms_m2 ((hΨ_props _ (hhn n)).2.1 s))⟩)
        (fun s hs => ⟨by have hNeq : (o_slow h).N = N := (ho_good' h hh).N_eq; rw [← hNeq]; exact ((ho_good' h hh).Φ_smooth s hs).2.1,
          ((hΨ_props h hh).1 s).1,
          FieldCmLe_add (FieldCmLe_mono_m hms_m2 ((ho_good' h hh).Φ_bd s hs))
            (FieldCmLe_mono_m hms_m2 ((hΨ_props h hh).2.1 s))⟩)
        (fun n s hs => CmLe_add hP (CmLe_mono_m hms_m2 ((ho_good' _ (hhn n)).Zb_bd s ⟨hs.1, hs.2.trans hse_le⟩).2.2) (hZp_I_bd _ (hhn n) s hs))
        (fun s hs => CmLe_add hP (CmLe_mono_m hms_m2 ((ho_good' h hh).Zb_bd s ⟨hs.1, hs.2.trans hse_le⟩).2.2) (hZp_I_bd h hh s hs))
        (fun n => hZp_I_bd _ (hhn n)) (hZp_I_bd h hh)
        (fun n s hs => CmLe_add hP (CmLe_mono_m hms_m2 ((ho_good' _ (hhn n)).Zb_bd s ⟨((hK _ (hhn n)).2.s0_eq ▸ (hK _ (hhn n)).2.s0_lt).le.trans hs.1, hs.2⟩).2.2) (hZp_J_bd _ (hhn n) s hs))
        (fun s hs => CmLe_add hP (CmLe_mono_m hms_m2 ((ho_good' h hh).Zb_bd s ⟨((hK h hh).2.s0_eq ▸ (hK h hh).2.s0_lt).le.trans hs.1, hs.2⟩).2.2) (hZp_J_bd h hh s hs))
        (fun n => hZp_J_bd _ (hhn n)) (hZp_J_bd h hh)
        hcf_lim
        (fun ε hε => by
          obtain ⟨n0, hn0⟩ := ho_lim_h ε hε
          exact ⟨n0, fun n hn => ⟨fun τ hτ => ⟨((hn0 n hn).1 τ hτ).2.2.1, ((hn0 n hn).1 τ hτ).2.2.2.1, ((hn0 n hn).1 τ hτ).2.2.2.2⟩,
            fun s hs => (hn0 n hn).2 s hs⟩⟩)
        hΨ_lim_h hZp_lim_h
    -- Step F: Apply `SQG.iteration_joined` on `𝒦_ref := refD '' 𝒦`
    let 𝒦_ref : Set RefData := refD '' 𝒦
    have hKref_ok : ∀ x ∈ 𝒦_ref, x.OK ϱ S lv lamf cr Cr α₀ N m (some d) C₀ Pm (1 / lv.D ^ (1 / 5 : ℝ)) := by
      rintro _ ⟨h, hh, rfl⟩; exact (hRef_ok_and_odd h hh).1
    have hKref_comp : ∀ xn : ℕ → RefData, (∀ n, xn n ∈ 𝒦_ref) →
        ∃ x ∈ 𝒦_ref, ∃ φ : ℕ → ℕ, StrictMono φ ∧ RefData.Tendsto ϱ (some d) (N : ℝ) S.P m (lv.se lamf) (xn ∘ φ) x := by
      intro xn hxn
      choose hn hhn hxeq using hxn
      obtain ⟨h, hh, φ, hφ, hlim⟩ := hComp hn hhn
      refine ⟨refD h, ⟨h, hh, rfl⟩, φ, hφ, ?_⟩
      have hfun : xn ∘ φ = fun n => refD (hn (φ n)) := by funext n; exact (hxeq (φ n)).symm
      rw [hfun]
      exact hRef_lim (hn ∘ φ) h (fun n => hhn (φ n)) hh hlim
    obtain ⟨f_sol, hf_good, hf_tend⟩ := hIt lv lamf q Pv N Ap (some d) (1 / lv.D ^ (1 / 5 : ℝ))
      (1 / lv.D ^ (1 / 10 : ℝ)) 𝒦_ref hL_it hOK hT hN1 hAp (by positivity) hIt_b1 hIt_b2 hKref_ok hKref_comp
    -- Define `Zplus h s p := (refD h).Z s p + f_sol (refD h) s p`!
    let Zplus : StripInput → ℝ → ℝ × ℝ → ℝ := fun h s p => (refD h).Z s p + f_sol (refD h) s p
    refine ⟨Zplus, fun h hh => ?_, fun hn h hhn hh hlim => ?_⟩
    · have ho_h := ho_good' h hh
      have hZp_h := hZp_good (cf h) ⟨h, hh, rfl⟩
      have hΨ_h := hΨ_props h hh
      have hRef_h := hRef_ok_and_odd h hh
      have hf_h := hf_good (refD h) ⟨h, hh, rfl⟩
      have hN_eq : (o_slow h).N = N := ho_h.N_eq
      have hse_le : lv.se lamf ≤ 0 := by unfold Level.se Level.S Level.h; rw [neg_nonpos]; positivity
      have hs0_lt : (cf h).s0 < lv.se lamf := by rw [(hK h hh).2.s0_eq]; exact (hK h hh).2.s0_lt
      have hhh : 0 < lv.h lamf := div_pos hlam_pos (pow_pos hLpos 12)
      -- Helper: `CmLe S.P i (f_sol (refD h) s)` from `WHmLe`
      have hf_cm_I : ∀ s ∈ Icc (cf h).s0 (lv.se lamf),
          CmLe S.P i (f_sol (refD h) s) (lv.omega lamf α₀ s * (C_sob_i / lv.D ^ (1 / 10 : ℝ))) := fun s hs => by
        have hs0 : s ∈ Icc (cf h).s0 0 := ⟨hs.1, hs.2.trans hse_le⟩
        have hW_eq : lv.Wstar lamf α₀ s = lv.omega lamf α₀ s := by
          unfold Level.Wstar; rw [ite_eq_left_iff]; intro hnot; exact absurd hs.2 hnot
        have hhm : HmLe (N : ℝ) S.P (i1 + 2) (f_sol (refD h) s) ((1 / lv.D ^ (1 / 10 : ℝ)) * lv.omega lamf α₀ s) := by
          have := hf_h.2.2.1 s hs0; rw [hW_eq] at this; exact Nonlinear.HmLe_mono_m (by omega) this
        have hcont : ContinuousOn (f_sol (refD h) s) (univ ×ˢ S.P.E) :=
          hf_h.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun p hp => ⟨hs0, hp⟩
        have h1 := hSob_i N _ _ hN1 (by unfold Level.omega; positivity) (hf_h.1 s hs0) hcont hhm
        rwa [show C_sob_i * ((1 / lv.D ^ (1 / 10 : ℝ)) * lv.omega lamf α₀ s) =
          lv.omega lamf α₀ s * (C_sob_i / lv.D ^ (1 / 10 : ℝ)) by ring] at h1
      have hf_cm_J : ∀ s ∈ Icc (lv.se lamf) 0,
          CmLe S.P i (f_sol (refD h) s) (C_sob_i * exp (log lv.Q ^ 2) / lv.D ^ (1 / 10 : ℝ)) := fun s hs => by
        have hs0 : s ∈ Icc (cf h).s0 0 := ⟨hs0_lt.le.trans hs.1, hs.2⟩
        have hW_le := Wstar_le_exp_logQ_sq_local lv lamf α₀ s hα₀.le hLpos hlam_pos hs.2
        have hW_nn : 0 ≤ lv.Wstar lamf α₀ s := by unfold Level.Wstar Level.omega Level.Omega; split_ifs <;> positivity
        have hhm : HmLe (N : ℝ) S.P (i1 + 2) (f_sol (refD h) s) ((1 / lv.D ^ (1 / 10 : ℝ)) * exp (log lv.Q ^ 2)) :=
          Nonlinear.HmLe_mono_m (by omega) (Nonlinear.HmLe_mono_C (by positivity)
            (mul_le_mul_of_nonneg_left hW_le (by positivity)) (hf_h.2.2.1 s hs0))
        have hcont : ContinuousOn (f_sol (refD h) s) (univ ×ˢ S.P.E) :=
          hf_h.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun p hp => ⟨hs0, hp⟩
        have h1 := hSob_i N _ _ hN1 (by positivity) (hf_h.1 s hs0) hcont hhm
        rwa [show C_sob_i * ((1 / lv.D ^ (1 / 10 : ℝ)) * exp (log lv.Q ^ 2)) =
          C_sob_i * exp (log lv.Q ^ 2) / lv.D ^ (1 / 10 : ℝ) by ring] at h1
      have hZp_cm_I : ∀ s ∈ Icc (cf h).s0 (lv.se lamf),
          CmLe S.P i (Zp (cf h) s) (lv.omega lamf α₀ s * (lv.Q ^ Ci * lv.r lamf (lv.se lamf))) := fun s hs => by
        have hs0 : s ∈ Icc (cf h).s0 0 := ⟨hs.1, hs.2.trans hse_le⟩
        have hhm : HmLe 1 S.P (i1 + 2) (Zp (cf h) s) ((lv.Q ^ C_p * lv.r lamf (lv.se lamf)) * lv.omega lamf α₀ s) :=
          Nonlinear.HmLe_mono_m (by omega) (hZp_h.2.2.2.1 s hs)
        have hcont : ContinuousOn (Zp (cf h) s) (univ ×ˢ S.P.E) :=
          hZp_h.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun p hp => ⟨hs0, hp⟩
        have h1 := hSob_i 1 _ _ le_rfl (by unfold Level.omega Level.r; positivity) (hZp_h.1 s hs0).1 hcont hhm
        refine CmLe_mono_C ?_ h1
        have hQ_le : C_sob_i * lv.Q ^ C_p ≤ lv.Q ^ Ci := by
          calc C_sob_i * lv.Q ^ C_p ≤ lv.Q * lv.Q ^ C_p := mul_le_mul_of_nonneg_right hCsobi_le_Q (by positivity)
            _ = lv.Q ^ (C_p + 1) := by rw [Real.rpow_add hQ_pos, Real.rpow_one, mul_comm]
            _ ≤ lv.Q ^ Ci := Real.rpow_le_rpow_of_exponent_le hQ_ge1 hCi_Cp1
        have hω_nn : 0 ≤ lv.omega lamf α₀ s := by unfold Level.omega; positivity
        have hre_nn : 0 ≤ lv.r lamf (lv.se lamf) := by unfold Level.r; positivity
        calc C_sob_i * ((lv.Q ^ C_p * lv.r lamf (lv.se lamf)) * lv.omega lamf α₀ s)
            = lv.omega lamf α₀ s * ((C_sob_i * lv.Q ^ C_p) * lv.r lamf (lv.se lamf)) := by ring
          _ ≤ lv.omega lamf α₀ s * (lv.Q ^ Ci * lv.r lamf (lv.se lamf)) := by gcongr
      -- Check all 7 fields of `LongOut.Good`!
      refine ⟨slowOut_good_mono hQ_ge1 (by omega) hCi_Cs ho_h, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- `PsiOK`
        refine ⟨fun s _ => hN_eq ▸ hΨ_h.1 s,
          fun s _ => FieldCmLe_mono_C (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hQ_ge1 hCi_1501) (exp_pos _).le)
            (FieldCmLe_mono_m (by omega) (hΨ_h.2.1 s)),
          fun k hk => (hΨ_h.2.2.1 k (by omega)).continuousOn,
          hΨ_h.2.2.2⟩
      · -- `PerX`, `OddGraph`, `GraphOK`
        intro s hs
        refine ⟨?_, ?_, ?_⟩
        · rw [hN_eq]
          exact PerX_add (PerX_restrictE (PerX_add (hN_eq ▸ (ho_h.Zb_bd s hs).1) (PerX_one_to_nat (hZp_h.1 s hs).1 N))) (hf_h.1 s hs)
        · intro p
          dsimp only [Zplus]
          rw [(hRef_h.2 s hs).1 p, hf_h.2.2.2.2.2 hRef_h.2 s hs p]; ring
        · -- `GraphOK S.P (Zplus h s)` via `graphOK_of_cmLe` (at order 1, using `CmLe S.P 1 ≤ δ_ok`)
          have hf_cm1 : CmLe S.P 1 (f_sol (refD h) s) (δ_ok / 4) := by
            have hW_le := Wstar_le_exp_logQ_sq_local lv lamf α₀ s hα₀.le hLpos hlam_pos hs.2
            have hW_nn : 0 ≤ lv.Wstar lamf α₀ s := by unfold Level.Wstar Level.omega Level.Omega; split_ifs <;> positivity
            have hhm : HmLe (N : ℝ) S.P (i1 + 2) (f_sol (refD h) s) ((1 / lv.D ^ (1 / 10 : ℝ)) * exp (log lv.Q ^ 2)) :=
              Nonlinear.HmLe_mono_m (by omega) (Nonlinear.HmLe_mono_C (by positivity)
                (mul_le_mul_of_nonneg_left hW_le (by positivity)) (hf_h.2.2.1 s hs))
            have hcont : ContinuousOn (f_sol (refD h) s) (univ ×ˢ S.P.E) :=
              hf_h.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun p hp => ⟨hs, hp⟩
            have hsob := CmLe_mono_m hi1_1 (hSob_i1 N _ _ hN1 (by positivity) (hf_h.1 s hs) hcont hhm)
            rw [show C_sob_i * ((1 / lv.D ^ (1 / 10 : ℝ)) * exp (log lv.Q ^ 2)) =
              C_sob_i * exp (log lv.Q ^ 2) / lv.D ^ (1 / 10 : ℝ) by ring] at hsob
            exact CmLe_mono_C hf_ok hsob
          have href_cm1 : CmLe S.P 1 ((refD h).Z s) (δ_ok / 2) := by
            by_cases hle : s ≤ lv.se lamf
            · have hsI : s ∈ Icc (cf h).s0 (lv.se lamf) := ⟨hs.1, hle⟩
              have hZb := CmLe_mono_m (by omega : 1 ≤ m_s) (ho_h.Zb_bd s hs).2.2
              have hω_le : lv.omega lamf α₀ s ≤ 1 := (lv.omega_bounds lamf α₀ s hα₀.le hLpos.le hhh.le hle).2
              have hω_nn : 0 ≤ lv.omega lamf α₀ s := by unfold Level.omega; positivity
              have hre_nn : 0 ≤ lv.Q ^ C_p * lv.r lamf (lv.se lamf) := by unfold Level.r; positivity
              have hhm : HmLe 1 S.P (m + 4) (Zp (cf h) s) (lv.Q ^ C_p * lv.r lamf (lv.se lamf)) :=
                Nonlinear.HmLe_mono_m (by omega) (Nonlinear.HmLe_mono_C (mul_nonneg hre_nn hω_nn)
                  (mul_le_of_le_one_right hre_nn hω_le) (hZp_h.2.2.2.1 s hsI))
              have hcont : ContinuousOn (Zp (cf h) s) (univ ×ˢ S.P.E) :=
                hZp_h.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun p hp => ⟨hs, hp⟩
              have hZp := CmLe_mono_m (by omega : 1 ≤ m + 2) (hSob_m2 1 _ _ le_rfl hre_nn (hZp_h.1 s hs).1 hcont hhm)
              exact CmLe_mono_C hZ_ok_I (CmLe_congr (fun p hp => (restrictE_eq_of_mem hp.2).symm) (CmLe_add hP hZb hZp))
            · have hsJ : s ∈ Icc (lv.se lamf) 0 := ⟨le_of_not_ge hle, hs.2⟩
              obtain ⟨Z₁, Z₂, hsp⟩ := hRef_h.1.late.split
              obtain ⟨heq, _, hZ1s, _, hZ2s⟩ := hsp s hsJ
              have hadd := CmLe_add hP (CmLe_mono_m (by omega : 1 ≤ m + 2) hZ1s) (CmLe_mono_m (by omega : 1 ≤ m + 2) hZ2s)
              have hbd : C₀ / lv.L ^ 22 + 1 / lv.L ^ 28 ≤ δ_ok / 2 := by
                have hL_d8 : 8 * (C₀ + C_sob_m2 + 1) / δ_ok ≤ lv.L := by
                  linarith [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL_alg))]
                have hL_d8' : (C₀ + C_sob_m2 + 1) / lv.L ≤ δ_ok / 8 := by
                  rw [div_le_iff₀ hδok_pos] at hL_d8; rw [div_le_iff₀ hLpos]; linarith
                have hL22 : lv.L ≤ lv.L ^ 22 := le_self_pow₀ hL1_lv (by norm_num)
                have hL28 : lv.L ≤ lv.L ^ 28 := le_self_pow₀ hL1_lv (by norm_num)
                calc C₀ / lv.L ^ 22 + 1 / lv.L ^ 28 ≤ C₀ / lv.L + 1 / lv.L := by gcongr
                  _ = (C₀ + 1) / lv.L := by ring
                  _ ≤ (C₀ + C_sob_m2 + 1) / lv.L := by gcongr; linarith
                  _ ≤ δ_ok / 8 := hL_d8'
                  _ ≤ δ_ok / 2 := by linarith
              exact CmLe_mono_C hbd (CmLe_congr (fun p hp => (heq p hp.2).symm) hadd)
          have htot : CmLe S.P 1 (Zplus h s) δ_ok :=
            CmLe_mono_C (by linarith) (CmLe_add hP href_cm1 hf_cm1)
          exact graphOK_of_cmLe hP (min_le_left _ _) (min_le_right _ _) htot
      · -- `ContDiffOn ℝ 1`
        exact hRef_h.1.Z_c1.add hf_h.2.1
      · -- `IsGraphSol`
        intro s hs p hp
        have hsol := hf_h.2.2.2.1 s hs p hp
        have hcl : clampS (cf h).s0 s = s := clampS_eq_self hs
        have hΦeq : (refD h).Φ s = fun q => (o_slow h).Φ s q + Ψ h s q := by
          funext q; dsimp only [refD]; rw [hcl]
        rwa [hΦeq] at hsol
      · -- `early`
        intro s hs
        have hZp_s := hZp_cm_I s hs
        have hf_s := CmLe_mono_C (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hCi_sobi (by positivity))
          (by unfold Level.omega; positivity)) (hf_cm_I s hs)
        have hadd := CmLe_add hP hZp_s hf_s
        rw [← mul_add] at hadd
        exact CmLe_congr (fun p hp => by dsimp only [Zplus, refD]; rw [restrictE_eq_of_mem hp.2]; ring) hadd
      · -- `late`
        intro s hs
        have hs0 : s ∈ Icc (cf h).s0 0 := ⟨hs0_lt.le.trans hs.1, hs.2⟩
        have hhm : HmLe 1 S.P (i1 + 2) (fun p => Zp (cf h) s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p) (lv.r lamf s / lv.L ^ 10) :=
          Nonlinear.HmLe_mono_m (by omega) (hZp_h.2.2.2.2 s hs)
        have hper : PerX 1 (fun p => Zp (cf h) s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p) :=
          PerX_sub (hZp_h.1 s hs0).1 (PerX_smul _ (PerX_one_Z1 S lamf (lv.L ^ 12)⁻¹ q Pv))
        have hcont : ContinuousOn (fun p => Zp (cf h) s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p) (univ ×ˢ S.P.E) :=
          (hZp_h.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun p hp => ⟨hs0, hp⟩).sub
            (continuousOn_const.mul hZ1_cm.1.continuousOn)
        have h1 : CmLe S.P i (fun p => Zp (cf h) s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p) (Ci * lv.r lamf s / lv.L ^ 10) := by
          have hsob := hSob_i 1 _ _ le_rfl (by unfold Level.r; positivity) hper hcont hhm
          refine CmLe_mono_C ?_ hsob
          have hr_nn : 0 ≤ lv.r lamf s := by unfold Level.r; positivity
          calc C_sob_i * (lv.r lamf s / lv.L ^ 10) = C_sob_i * lv.r lamf s / lv.L ^ 10 := by ring
            _ ≤ Ci * lv.r lamf s / lv.L ^ 10 := by gcongr
        have h2 : CmLe S.P i ((o_slow h).Zb s) ((1 / 2) / lv.D ^ (1 / 12 : ℝ)) :=
          CmLe_mono_C hslow_12 (CmLe_mono_m (by omega) (ho_h.Zb_bd s hs0).2.2)
        have h3 : CmLe S.P i (f_sol (refD h) s) ((1 / 2) / lv.D ^ (1 / 12 : ℝ)) :=
          CmLe_mono_C hf_12 (hf_cm_J s hs)
        have hadd := CmLe_add hP h1 (CmLe_add hP h2 h3)
        have hhalf : (1 / 2) / lv.D ^ (1 / 12 : ℝ) + (1 / 2) / lv.D ^ (1 / 12 : ℝ) = 1 / lv.D ^ (1 / 12 : ℝ) := by ring
        rw [hhalf] at hadd
        exact CmLe_congr (fun p hp => by dsimp only [Zplus, refD]; rw [restrictE_eq_of_mem hp.2]; ring) hadd
    · -- `LongOut.Tendsto`!
      have hRef_lim_h := hRef_lim hn h hhn hh hlim
      have hf_lim_h := hf_tend (fun n => refD (hn n)) (refD h) (fun n => ⟨hn n, hhn n, rfl⟩) ⟨h, hh, rfl⟩ hRef_lim_h
      have ho_lim_h := ho_tend' hn h hhn hh hlim
      have hΨ_lim_h := hΨ_lim_all hn h hhn hh hlim
      have hse_le : lv.se lamf ≤ 0 := by unfold Level.se Level.S Level.h; rw [neg_nonpos]; positivity
      constructor
      · intro ε hε
        obtain ⟨n0, hn0⟩ := ho_lim_h ε hε
        refine ⟨n0, fun n hn => ⟨fun τ' hτ' => ?_, fun s hs => ?_⟩⟩
        · have h1 := (hn0 n hn).1 τ' hτ'
          exact ⟨FieldCmLe_mono_m (by omega) h1.1, CmLe_mono_m (by omega) h1.2.1,
            FieldCmLe_mono_m (by omega) h1.2.2.1, CmLe_mono_m (by omega) h1.2.2.2.1,
            CmLe_mono_m (by omega) h1.2.2.2.2⟩
        · have h1 := (hn0 n hn).2 s hs
          exact ⟨FieldCmLe_mono_m (by omega) h1.1, CmLe_mono_m (by omega) h1.2.1, CmLe_mono_m (by omega) h1.2.2⟩
      · intro ε hε
        obtain ⟨n1, hn1⟩ := hΨ_lim_h ε hε
        obtain ⟨n2, hn2⟩ := hRef_lim_h.2.2 (ε / 2) (by positivity)
        obtain ⟨n3, hn3⟩ := hf_lim_h (ε / (2 * C_sob_i)) (by positivity)
        refine ⟨max n1 (max n2 n3), fun n hge => ?_⟩
        have h1 := hn1 n ((le_max_left _ _).trans hge)
        have h2 := hn2 n (((le_max_left _ _).trans (le_max_right _ _)).trans hge)
        have h3 := hn3 n (((le_max_right _ _).trans (le_max_right _ _)).trans hge)
        have hfn_g := hf_good (refD (hn n)) ⟨hn n, hhn n, rfl⟩
        have hf0_g := hf_good (refD h) ⟨h, hh, rfl⟩
        have hs0n_lt : (cf (hn n)).s0 < lv.se lamf := by rw [(hK _ (hhn n)).2.s0_eq]; exact (hK _ (hhn n)).2.s0_lt
        have hs0_lt : (cf h).s0 < lv.se lamf := by rw [(hK h hh).2.s0_eq]; exact (hK h hh).2.s0_lt
        refine ⟨fun τ' hτ' => ⟨FieldCmLe_mono_m (by omega) (h1.1 τ' hτ'), ?_⟩,
          fun s hs => ⟨FieldCmLe_mono_m (by omega) (h1.2 s hs), ?_⟩⟩
        · have hsn : timeI (cf (hn n)).s0 (lv.se lamf) τ' ∈ Icc (cf (hn n)).s0 0 := by
            unfold timeI
            have h1' : 0 ≤ τ' * (lv.se lamf - (cf (hn n)).s0) := mul_nonneg hτ'.1 (by linarith)
            have h2' : (1 - τ') * (cf (hn n)).s0 ≤ (1 - τ') * lv.se lamf := mul_le_mul_of_nonneg_left hs0n_lt.le (by linarith [hτ'.2])
            exact ⟨by linarith, by linarith⟩
          have hs0 : timeI (cf h).s0 (lv.se lamf) τ' ∈ Icc (cf h).s0 0 := by
            unfold timeI
            have h1' : 0 ≤ τ' * (lv.se lamf - (cf h).s0) := mul_nonneg hτ'.1 (by linarith)
            have h2' : (1 - τ') * (cf h).s0 ≤ (1 - τ') * lv.se lamf := mul_le_mul_of_nonneg_left hs0_lt.le (by linarith [hτ'.2])
            exact ⟨by linarith, by linarith⟩
          have hf_cm : CmLe S.P i (fun p => f_sol (refD (hn n)) (timeI (cf (hn n)).s0 (lv.se lamf) τ') p -
              f_sol (refD h) (timeI (cf h).s0 (lv.se lamf) τ') p) (ε / 2) := by
            have hhm := Nonlinear.HmLe_mono_m hi1m (h3.1 τ' hτ')
            have hper := PerX_sub (hfn_g.1 _ hsn) (hf0_g.1 _ hs0)
            have hcont : ContinuousOn (fun p => f_sol (refD (hn n)) (timeI (cf (hn n)).s0 (lv.se lamf) τ') p -
                f_sol (refD h) (timeI (cf h).s0 (lv.se lamf) τ') p) (univ ×ˢ S.P.E) :=
              (hfn_g.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun p hp => ⟨hsn, hp⟩).sub
                (hf0_g.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun p hp => ⟨hs0, hp⟩)
            have hsob := hSob_i N _ _ hN1 (by positivity) hper hcont hhm
            rwa [show C_sob_i * (ε / (2 * C_sob_i)) = ε / 2 by field_simp [hCsob_i.ne']] at hsob
          have hadd := CmLe_add hP (CmLe_mono_m (by omega) (h2.1 τ' hτ').1) hf_cm
          rw [add_halves] at hadd
          exact CmLe_congr (fun p _ => by dsimp only [Zplus]; ring) hadd
        · have hsn : s ∈ Icc (cf (hn n)).s0 0 := ⟨hs0n_lt.le.trans hs.1, hs.2⟩
          have hs0 : s ∈ Icc (cf h).s0 0 := ⟨hs0_lt.le.trans hs.1, hs.2⟩
          have hf_cm : CmLe S.P i (fun p => f_sol (refD (hn n)) s p - f_sol (refD h) s p) (ε / 2) := by
            have hhm := Nonlinear.HmLe_mono_m hi1m (h3.2 s hs)
            have hper := PerX_sub (hfn_g.1 s hsn) (hf0_g.1 s hs0)
            have hcont : ContinuousOn (fun p => f_sol (refD (hn n)) s p - f_sol (refD h) s p) (univ ×ˢ S.P.E) :=
              (hfn_g.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun p hp => ⟨hsn, hp⟩).sub
                (hf0_g.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun p hp => ⟨hs0, hp⟩)
            have hsob := hSob_i N _ _ hN1 (by positivity) hper hcont hhm
            rwa [show C_sob_i * (ε / (2 * C_sob_i)) = ε / 2 by field_simp [hCsob_i.ne']] at hsob
          have hadd := CmLe_add hP (CmLe_mono_m (by omega) (h2.2 s hs).1) hf_cm
          rw [add_halves] at hadd
          exact CmLe_congr (fun p _ => by dsimp only [Zplus]; ring) hadd
  -- Instantiate `hmain` at `d := lv.d` (ONLY HERE, after all numeric proofs are done!)
  obtain ⟨Zplus, hGood, hTend⟩ := hmain lv.d (hLd lv hL_d hOK) fun h hh => by
    have hZp_h := hZp_good (cf h) ⟨h, hh, rfl⟩
    have hΨ_h := hΨ_props h hh
    have ho_h := ho_good' h hh
    have hA_Cs : C_s ≤ A_res := (le_max_left _ _).trans (le_max_left _ _)
    have hA_Cp : C_p ≤ A_res := (le_max_right _ _).trans (le_max_left _ _)
    have hA_1501 : (1501 : ℝ) ≤ A_res := le_max_right _ _
    have hres := hRes L1 j lv lamf q Pv h (t0 h) (cf h) (o_slow h) (Ψ h) (Zp (cf h))
      hlv hL1 hj hL_res hT (hK h hh).2
      (slowOut_good_mono hQ_ge1 hms_res hA_Cs ho_h)
      (fun s _ => ho_h.N_eq ▸ hΨ_h.1 s)
      (fun s _ => FieldCmLe_mono_C (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hQ_ge1 hA_1501) (exp_pos _).le)
        (FieldCmLe_mono_m hms_res (hΨ_h.2.1 s)))
      (fun k hk => (hΨ_h.2.2.1 k (hk.trans hms_res)).continuousOn)
      hΨ_h.2.2.2
      (fun s hs => ⟨(hZp_h.1 s hs).1, (hZp_h.1 s hs).2.1⟩)
      hZp_h.2.1 hZp_h.2.2.1
      (fun s hs => Nonlinear.HmLe_mono_m hmp_res (Nonlinear.HmLe_mono_C (by unfold Level.omega Level.r; positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hQ_ge1 hA_Cp)
          (by unfold Level.r; positivity)) (by unfold Level.omega; positivity))
        (hZp_h.2.2.2.1 s hs)))
      (fun s hs => Nonlinear.HmLe_mono_m hmp_res (hZp_h.2.2.2.2 s hs))
    exact ⟨fun s hs => (hres.1 s hs).2, by have hNeq : (o_slow h).N = N := ho_h.N_eq; rw [← hNeq]; exact hres.2⟩
  exact ⟨o_slow, Ψ, Zplus, hGood, hTend⟩

end SQG.RefClose
