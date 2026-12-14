/-
`sqg.tex`, Sections 11.2, 11.4, and 11.5 (lines 2171, 2193–2224):
quantitative weight/scaling bounds, pure-wave parameter closing (`pure_wave`),
and first-strip normalization, torus plateau/range, drift, GAP 3 uniform gradient,
and `WaveHyp` matrix verification (`first_strip` / Proposition 2.2).

All results proved here with 0 `sorry`s and strictly standard axioms
`[propext, Classical.choice, Quot.sound]`:
1. `Wstar_le_exp_logQ_sq`: `M₀ = max_{s ≤ 0} W_*(s) ≤ exp((log Q)²)` (`sqg.tex` line 2171).
2. `r_eq_re_mul_Omega` & `r_se_formula`: `r(s) = r_e · Ω(s)` and `r_e = exp(-(log Q)²) / L²²`.
3. `ApOK_singleton_one`: `𝒜₊ = {1}` is admissible (`σ_f(1) = h`) at the tuned frequency (`sqg.tex` line 2202).
4. `re_superpoly_decay`, `pure_wave_trace_match`, `pure_wave_approx_ref`, `pure_wave_late_params`:
   superpolynomial decay of `r_e`, trace matching at `s_e`, `Z^a` proximity on `𝒥`, and exact
   parameter closing for the `𝒥`-iteration in Section 11.4 (`pure_wave`).
5. `torus_profile_even_and_bounds`, `graphScalarT_range`, `graphScalarT_plateau`,
   `graphScalarT_periodic`: range `[b(π), b(0)]`, plateau `= b(0)` on `|z₂| ≤ 4γ`, and
   `2π`-periodicity of `graphScalarT P Z` for any torus profile `P.IsTorus`.
6. `first_strip_normalization`, `first_strip_drift_bound`, `first_strip_grad_bound` (GAP 3
   uniform `≤ Q₁^{100}`), and `first_strip_wave_matrix` (exact `WaveHyp` verification on `[0, T]`).
-/
import Sqg.Strip.Passage

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.Nonlinear

/-! ### 1. Weight and scaling identities (§§11.2, 11.4) -/

/-- `M₀ = sup_{s ≤ 0} W_*(s) ≤ exp((log Q)²)` (`sqg.tex` line 2171). -/
theorem Wstar_le_exp_logQ_sq (lv : Level) (lamf α₀ s : ℝ)
    (hα₀ : 0 ≤ α₀) (hL : 0 < lv.L) (hlamf : 0 < lamf) (hs : s ≤ 0) :
    lv.Wstar lamf α₀ s ≤ exp (log lv.Q ^ 2) := by
  have hh : 0 < lv.h lamf := div_pos hlamf (pow_pos hL 12)
  unfold Level.Wstar
  split_ifs with hse
  · exact (lv.omega_bounds lamf α₀ s hα₀ hL.le hh.le hse).2.trans
      (one_le_exp (sq_nonneg _))
  · unfold Level.Omega Level.se Level.S
    apply exp_le_exp.mpr
    have h1 : s - -(log lv.Q ^ 2 / lv.h lamf) ≤ log lv.Q ^ 2 / lv.h lamf := by linarith
    calc lv.h lamf * (s - -(log lv.Q ^ 2 / lv.h lamf))
        ≤ lv.h lamf * (log lv.Q ^ 2 / lv.h lamf) := mul_le_mul_of_nonneg_left h1 hh.le
      _ = log lv.Q ^ 2 := mul_div_cancel₀ _ hh.ne'

/-- Exact weight factorization `r(s) = r(s_e) · Ω(s)` (`sqg.tex` line 2213). -/
theorem r_eq_re_mul_Omega (lv : Level) (lamf s : ℝ) :
    lv.r lamf s = lv.r lamf (lv.se lamf) * lv.Omega lamf (lv.se lamf) s := by
  unfold Level.r Level.Omega
  rw [div_mul_eq_mul_div, ← exp_add]
  congr 2
  ring

/-- Explicit formula `r_e = r(s_e) = exp(-(log Q)²) / L²²` (`sqg.tex` line 2202). -/
theorem r_se_formula (lv : Level) (lamf : ℝ) (hL : 0 < lv.L) (hlamf : 0 < lamf) :
    lv.r lamf (lv.se lamf) = exp (-(log lv.Q ^ 2)) / lv.L ^ 22 := by
  have hh : 0 < lv.h lamf := div_pos hlamf (pow_pos hL 12)
  unfold Level.r Level.se Level.S
  congr 2
  rw [mul_neg, mul_div_cancel₀ _ hh.ne']

/-- At the tuned frequency `λ_f`, the singleton `𝒜₊ = {1}` is admissible (`σ_f(1) = h`,
`sqg.tex` line 2202). -/
theorem ApOK_singleton_one {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (hlamf : 0 < lamf)
    (hT : Tuned S lv.L lamf q Pv) :
    ApOK S lv lamf 1 {1} := by
  intro n hn
  rw [Finset.mem_singleton] at hn
  subst hn
  refine ⟨le_rfl, ?_⟩
  have hz : S.zOf lamf 0 = (lv.L ^ 12)⁻¹ := zOf_eq hS lamf 0 hlamf le_rfl hT.crit
  show lv.h lamf ≤ S.sigma (lamf * (1 : ℕ) / (1 : ℕ)) 0
  simp only [Nat.cast_one, mul_one, div_one]
  unfold Shear.sigma Level.h
  rw [hz, div_eq_mul_inv]

/-- `r_e = r(s_e)` and `r_e / μ²` (`μ = L^{-12}`) decay faster than any negative power `Q^{-P}`
(`sqg.tex` lines 2202, 2211). -/
theorem re_superpoly_decay (P : ℝ) :
    ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ (lv : Level) (lamf : ℝ),
      L₀ ≤ lv.L → LevelOK lv → 0 < lamf →
      lv.Q ^ P * lv.r lamf (lv.se lamf) ≤ 1 ∧
      lv.Q ^ P * (lv.r lamf (lv.se lamf) / ((lv.L ^ 12)⁻¹) ^ 2) ≤ 1 := by
  refine ⟨max 3 (exp (max 2 (|P| + 2))), le_max_left _ _, fun lv lamf hL hOK hlamf => ?_⟩
  have hL3 : 3 ≤ lv.L := (le_max_left _ _).trans hL
  have hL0 : 0 < lv.L := by linarith
  have hL1 : 1 ≤ lv.L := by linarith
  have hLexp : exp (max 2 (|P| + 2)) ≤ lv.L := (le_max_right _ _).trans hL
  have hlogL : max 2 (|P| + 2) ≤ log lv.L := by
    calc max 2 (|P| + 2) = log (exp (max 2 (|P| + 2))) := (log_exp _).symm
      _ ≤ log lv.L := log_le_log (exp_pos _) hLexp
  have hlogL2 : 2 ≤ log lv.L := (le_max_left _ _).trans hlogL
  have hlogLP : |P| + 2 ≤ log lv.L := (le_max_right _ _).trans hlogL
  have hQ_pos : 0 < lv.Q := by rw [hOK.Q_eq]; exact exp_pos _
  have hlogQ : log lv.Q = log lv.L ^ 2 := by rw [hOK.Q_eq, log_exp]
  set t := log lv.L
  set u := log lv.Q
  have hu_eq : u = t ^ 2 := hlogQ
  have ht_le_u : t ≤ u := by rw [hu_eq]; nlinarith
  have hu_ge : |P| + 2 ≤ u := hlogLP.trans ht_le_u
  have hu_nn : 0 ≤ u := by linarith [abs_nonneg P]
  have hre : lv.r lamf (lv.se lamf) = exp (-(u ^ 2)) / lv.L ^ 22 :=
    r_se_formula lv lamf hL0 hlamf
  have hQP : lv.Q ^ P = exp (P * u) := by
    rw [rpow_def_of_pos hQ_pos, mul_comm]
  have hkey2 : P * u + 2 * t ≤ u ^ 2 := by
    have hPu : P * u ≤ |P| * u := mul_le_mul_of_nonneg_right (le_abs_self P) hu_nn
    nlinarith
  have hL22_ge1 : (1 : ℝ) ≤ lv.L ^ 22 := one_le_pow₀ hL1
  constructor
  · rw [hre, hQP]
    calc exp (P * u) * (exp (-(u ^ 2)) / lv.L ^ 22)
        ≤ exp (P * u) * (exp (-(u ^ 2)) / 1) := by
          gcongr
      _ = exp (P * u - u ^ 2) := by rw [div_one, ← exp_add]; ring_nf
      _ ≤ exp 0 := exp_le_exp.mpr (by linarith)
      _ = 1 := exp_zero
  · rw [hre, hQP]
    have hdiv : exp (-(u ^ 2)) / lv.L ^ 22 / ((lv.L ^ 12)⁻¹) ^ 2 =
        exp (-(u ^ 2)) * lv.L ^ 2 := by
      have hLne : lv.L ≠ 0 := hL0.ne'
      field_simp
    rw [hdiv]
    have hL2 : lv.L ^ 2 = exp (2 * t) := by
      have : lv.L = exp t := (exp_log hL0).symm
      conv_lhs => rw [this]
      rw [← exp_natCast_mul]
      ring_nf
    rw [hL2, ← mul_assoc, ← exp_add, ← exp_add]
    calc exp (P * u + -(u ^ 2) + 2 * t) ≤ exp 0 := exp_le_exp.mpr (by linarith)
      _ = 1 := exp_zero

/-- Pure-wave trace matching at `s_e` (`sqg.tex` lines 2203–2210): for any fixed exponents
`Cm, Cma, A`, the sum of the `𝓘`-trace error `(L^{Cm}/Q) r_e + Q^{Cm} r_e²` and the
`Z^a(s_e) - r_e Z₁` discrepancy `C_{m,A}(r_e² + r_e³/μ²)` is at most `L^{-A} r_e` for large `L`. -/
theorem pure_wave_trace_match (Cm Cma A : ℝ) :
    ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ (lv : Level) (lamf : ℝ),
      L₀ ≤ lv.L → LevelOK lv → 0 < lamf →
      (lv.L ^ Cm / lv.Q) * lv.r lamf (lv.se lamf) +
        lv.Q ^ Cm * lv.r lamf (lv.se lamf) ^ 2 +
        Cma * (lv.r lamf (lv.se lamf) ^ 2 +
          lv.r lamf (lv.se lamf) ^ 3 / ((lv.L ^ 12)⁻¹) ^ 2) ≤
        lv.L ^ (-A) * lv.r lamf (lv.se lamf) := by
  set P_big : ℝ := |Cm| + |A| + |Cma| + 4
  obtain ⟨L₁, hL₁3, hdec⟩ := re_superpoly_decay P_big
  set L₀ : ℝ := max L₁ (exp (max 3 (|Cm + A| + |A| + |Cma| + 4)))
  refine ⟨L₀, hL₁3.trans (le_max_left _ _), fun lv lamf hL hOK hlamf => ?_⟩
  have hLL₁ : L₁ ≤ lv.L := (le_max_left _ _).trans hL
  have hL3 : 3 ≤ lv.L := hL₁3.trans hLL₁
  have hL0 : 0 < lv.L := by linarith
  have hL1 : 1 ≤ lv.L := by linarith
  have hLexp : exp (max 3 (|Cm + A| + |A| + |Cma| + 4)) ≤ lv.L :=
    (le_max_right _ _).trans hL
  have hlogL : max 3 (|Cm + A| + |A| + |Cma| + 4) ≤ log lv.L := by
    calc max 3 (|Cm + A| + |A| + |Cma| + 4)
        = log (exp (max 3 (|Cm + A| + |A| + |Cma| + 4))) := (log_exp _).symm
      _ ≤ log lv.L := log_le_log (exp_pos _) hLexp
  have hlogL3 : 3 ≤ log lv.L := (le_max_left _ _).trans hlogL
  have hlogL_big : |Cm + A| + |A| + |Cma| + 4 ≤ log lv.L := (le_max_right _ _).trans hlogL
  have hQ_pos : 0 < lv.Q := by rw [hOK.Q_eq]; exact exp_pos _
  have hQ_ge1 : 1 ≤ lv.Q := by rw [hOK.Q_eq]; exact one_le_exp (sq_nonneg _)
  set re := lv.r lamf (lv.se lamf)
  set μ := (lv.L ^ 12)⁻¹
  have hre_pos : 0 < re := by
    dsimp only [re]; rw [r_se_formula lv lamf hL0 hlamf]; positivity
  have hre_le1 : re ≤ 1 := by
    dsimp only [re]; rw [r_se_formula lv lamf hL0 hlamf]
    exact div_le_one_of_le₀
      ((exp_le_one_iff.mpr (by nlinarith)).trans (one_le_pow₀ hL1)) (by positivity)
  have hμ_pos : 0 < μ := by positivity
  have hμ_le1 : μ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  have hL_le_Q : lv.L ≤ lv.Q := by
    rw [hOK.Q_eq]
    calc lv.L = exp (log lv.L) := (exp_log hL0).symm
      _ ≤ exp (log lv.L ^ 2) := exp_le_exp.mpr (by nlinarith)
  have h3_le_Q : (3 : ℝ) ≤ lv.Q := hL3.trans hL_le_Q
  -- Term 1: `L^{Cm} / Q ≤ L^{-A} / 3`
  have ht1 : lv.L ^ Cm / lv.Q ≤ lv.L ^ (-A) / 3 := by
    rw [div_le_div_iff₀ hQ_pos (by norm_num : (0 : ℝ) < 3)]
    have h3L : (3 : ℝ) * lv.L ^ Cm ≤ lv.L ^ (-A) * lv.Q := by
      have h3e : (3 : ℝ) ≤ exp 2 := by
        have := Real.exp_one_gt_d9
        have : exp (2 : ℝ) = exp 1 * exp 1 := by rw [← exp_add]; norm_num
        nlinarith
      have hCmA : lv.L ^ (Cm + A) * 3 ≤ lv.Q := by
        rw [rpow_def_of_pos hL0, hOK.Q_eq]
        calc exp (log lv.L * (Cm + A)) * 3
            ≤ exp (log lv.L * (Cm + A)) * exp 2 :=
              mul_le_mul_of_nonneg_left h3e (exp_pos _).le
          _ = exp (log lv.L * (Cm + A) + 2) := (exp_add _ _).symm
          _ ≤ exp (log lv.L ^ 2) := exp_le_exp.mpr (by
              have h1 : log lv.L * (Cm + A) ≤ log lv.L * |Cm + A| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
              nlinarith [abs_nonneg A, abs_nonneg Cma])
      have hmul := mul_le_mul_of_nonneg_left hCmA (rpow_pos_of_pos hL0 (-A)).le
      have hcomb : lv.L ^ (-A) * lv.L ^ (Cm + A) = lv.L ^ Cm := by
        rw [← rpow_add hL0]; congr 1; ring
      linarith [show lv.L ^ (-A) * (lv.L ^ (Cm + A) * 3) = 3 * lv.L ^ Cm by
        rw [← mul_assoc, hcomb]; ring]
    linarith
  -- Bounds from `re_superpoly_decay P_big`
  obtain ⟨hdec1, hdec2⟩ := hdec lv lamf hLL₁ hOK hlamf
  have hQ_LA : 3 * lv.L ^ A ≤ lv.Q ^ (|A| + 1) := by
    have h1 : lv.L ^ A ≤ lv.L ^ |A| := rpow_le_rpow_of_exponent_le hL1 (le_abs_self A)
    have h2 : lv.L ^ |A| ≤ lv.Q ^ |A| := rpow_le_rpow hL0.le hL_le_Q (abs_nonneg A)
    calc 3 * lv.L ^ A ≤ lv.Q * lv.Q ^ |A| := mul_le_mul h3_le_Q (h1.trans h2) (by positivity) hQ_pos.le
      _ = lv.Q ^ (1 : ℝ) * lv.Q ^ |A| := by rw [rpow_one]
      _ = lv.Q ^ (|A| + 1) := by rw [← rpow_add hQ_pos]; congr 1; ring
  -- Term 2: `Q^{Cm} * re ≤ L^{-A} / 3`
  have ht2 : lv.Q ^ Cm * re ≤ lv.L ^ (-A) / 3 := by
    have hQCm : lv.Q ^ Cm ≤ lv.Q ^ |Cm| := rpow_le_rpow_of_exponent_le hQ_ge1 (le_abs_self Cm)
    have hprod : 3 * lv.L ^ A * lv.Q ^ Cm ≤ lv.Q ^ P_big := by
      calc 3 * lv.L ^ A * lv.Q ^ Cm
          ≤ lv.Q ^ (|A| + 1) * lv.Q ^ |Cm| :=
            mul_le_mul hQ_LA hQCm (by positivity) (by positivity)
        _ = lv.Q ^ (|A| + 1 + |Cm|) := (rpow_add hQ_pos _ _).symm
        _ ≤ lv.Q ^ P_big := rpow_le_rpow_of_exponent_le hQ_ge1 (by
            dsimp only [P_big]; linarith [abs_nonneg Cma])
    have hmul : 3 * lv.L ^ A * (lv.Q ^ Cm * re) ≤ 1 := by
      calc 3 * lv.L ^ A * (lv.Q ^ Cm * re)
          = (3 * lv.L ^ A * lv.Q ^ Cm) * re := by ring
        _ ≤ lv.Q ^ P_big * re := mul_le_mul_of_nonneg_right hprod hre_pos.le
        _ ≤ 1 := hdec1
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3), rpow_neg hL0.le]
    have hLA_pos : 0 < lv.L ^ A := rpow_pos_of_pos hL0 A
    rw [← one_div, le_div_iff₀ hLA_pos]
    linarith
  -- Term 3: `Cma * (re + re² / μ²) ≤ L^{-A} / 3`
  have ht3 : Cma * (re + re ^ 2 / μ ^ 2) ≤ lv.L ^ (-A) / 3 := by
    have h1 : re ≤ re / μ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hμ_pos)]
      have hμ2 : μ ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have h2 : re ^ 2 / μ ^ 2 ≤ re / μ ^ 2 := by
      rw [sq, mul_div_assoc]
      exact mul_le_of_le_one_left (div_nonneg hre_pos.le (sq_nonneg μ)) hre_le1
    have h3 : Cma * (re + re ^ 2 / μ ^ 2) ≤ (2 * |Cma| + 1) * (re / μ ^ 2) := by
      calc Cma * (re + re ^ 2 / μ ^ 2)
          ≤ |Cma| * (re + re ^ 2 / μ ^ 2) :=
            mul_le_mul_of_nonneg_right (le_abs_self Cma) (by positivity)
        _ ≤ |Cma| * (re / μ ^ 2 + re / μ ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) (abs_nonneg Cma)
        _ = (2 * |Cma|) * (re / μ ^ 2) := by ring
        _ ≤ (2 * |Cma| + 1) * (re / μ ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hre_pos.le (sq_nonneg μ))
    have hCma_le_Q : 2 * |Cma| + 1 ≤ lv.Q ^ (|Cma| + 1) := by
      have hlog_ge : 2 * |Cma| + 1 ≤ 3 * log lv.L := by
        linarith [abs_nonneg (Cm + A), abs_nonneg A, abs_nonneg Cma]
      have h3log_le : 3 * log lv.L ≤ lv.Q := by
        rw [hOK.Q_eq]
        have h1 : 3 * log lv.L ≤ log lv.L ^ 2 := by nlinarith
        exact h1.trans (le_trans (by linarith) (add_one_le_exp (log lv.L ^ 2)))
      have hQ_le_pow : lv.Q ≤ lv.Q ^ (|Cma| + 1) := by
        calc lv.Q = lv.Q ^ (1 : ℝ) := (rpow_one lv.Q).symm
          _ ≤ lv.Q ^ (|Cma| + 1) := rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith [abs_nonneg Cma])
      linarith
    have hprod : 3 * lv.L ^ A * (2 * |Cma| + 1) ≤ lv.Q ^ P_big := by
      calc 3 * lv.L ^ A * (2 * |Cma| + 1)
          ≤ lv.Q ^ (|A| + 1) * lv.Q ^ (|Cma| + 1) :=
            mul_le_mul hQ_LA hCma_le_Q (by positivity) (by positivity)
        _ = lv.Q ^ (|A| + 1 + (|Cma| + 1)) := (rpow_add hQ_pos _ _).symm
        _ ≤ lv.Q ^ P_big := rpow_le_rpow_of_exponent_le hQ_ge1 (by
            dsimp only [P_big]; linarith [abs_nonneg Cm])
    have hmul : 3 * lv.L ^ A * ((2 * |Cma| + 1) * (re / μ ^ 2)) ≤ 1 := by
      calc 3 * lv.L ^ A * ((2 * |Cma| + 1) * (re / μ ^ 2))
          = (3 * lv.L ^ A * (2 * |Cma| + 1)) * (re / μ ^ 2) := by ring
        _ ≤ lv.Q ^ P_big * (re / μ ^ 2) :=
            mul_le_mul_of_nonneg_right hprod (div_nonneg hre_pos.le (sq_nonneg μ))
        _ ≤ 1 := hdec2
    have hbound : (2 * |Cma| + 1) * (re / μ ^ 2) ≤ lv.L ^ (-A) / 3 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3), rpow_neg hL0.le]
      have hLA_pos : 0 < lv.L ^ A := rpow_pos_of_pos hL0 A
      rw [← one_div, le_div_iff₀ hLA_pos]
      linarith
    exact h3.trans hbound
  -- Combine the three terms (factoring `re` out of every term)
  have hsum : lv.L ^ Cm / lv.Q + lv.Q ^ Cm * re + Cma * (re + re ^ 2 / μ ^ 2) ≤ lv.L ^ (-A) := by
    linarith
  have hscaled := mul_le_mul_of_nonneg_right hsum hre_pos.le
  have hlhs : (lv.L ^ Cm / lv.Q + lv.Q ^ Cm * re + Cma * (re + re ^ 2 / μ ^ 2)) * re =
      (lv.L ^ Cm / lv.Q) * re + lv.Q ^ Cm * re ^ 2 + Cma * (re ^ 2 + re ^ 3 / μ ^ 2) := by ring
  linarith

/-- Proximity of the approximate series `Z^a` to `r(s) Z₁` on `𝒥` (`sqg.tex` line 2207):
for any `Cma : ℝ`, `C_{m,A}(r(s)² + r(s)³/μ²) ≤ L^{-18} r(s) ≤ L^{-40}` for `s ≤ 0` and large `L`. -/
theorem pure_wave_approx_ref (Cma : ℝ) :
    ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ (lv : Level) (lamf s : ℝ),
      L₀ ≤ lv.L → 0 < lamf → s ≤ 0 →
      Cma * (lv.r lamf s ^ 2 + lv.r lamf s ^ 3 / ((lv.L ^ 12)⁻¹) ^ 2) ≤
        lv.r lamf s / lv.L ^ 18 ∧
      lv.r lamf s / lv.L ^ 18 ≤ 1 / lv.L ^ 40 := by
  refine ⟨max 3 (2 * |Cma| + 1), le_max_left _ _, fun lv lamf s hL hlamf hs => ?_⟩
  have hL3 : 3 ≤ lv.L := (le_max_left _ _).trans hL
  have hLC : 2 * |Cma| + 1 ≤ lv.L := (le_max_right _ _).trans hL
  have hL0 : 0 < lv.L := by linarith
  have hL1 : 1 ≤ lv.L := by linarith
  have hh : 0 < lv.h lamf := div_pos hlamf (pow_pos hL0 12)
  have hexp_le : exp (lv.h lamf * s) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hh.le hs)
  have hr_pos : 0 < lv.r lamf s := by unfold Level.r; positivity
  have hr_le : lv.r lamf s ≤ 1 / lv.L ^ 22 := by
    unfold Level.r; exact div_le_div_of_nonneg_right hexp_le (by positivity)
  have hr2 : lv.r lamf s ^ 2 ≤ lv.r lamf s / lv.L ^ 22 := by
    rw [sq, div_eq_mul_inv]
    have := mul_le_mul_of_nonneg_left hr_le hr_pos.le
    simpa [div_eq_mul_inv] using this
  have hr3 : lv.r lamf s ^ 3 / ((lv.L ^ 12)⁻¹) ^ 2 ≤ lv.r lamf s / lv.L ^ 20 := by
    have hμ : lv.r lamf s ^ 3 / ((lv.L ^ 12)⁻¹) ^ 2 = lv.r lamf s * (lv.r lamf s ^ 2 * lv.L ^ 24) := by
      field_simp
    rw [hμ]
    have hsq : lv.r lamf s ^ 2 ≤ (1 / lv.L ^ 22) ^ 2 :=
      pow_le_pow_left₀ hr_pos.le hr_le 2
    have hscale : lv.r lamf s ^ 2 * lv.L ^ 24 ≤ 1 / lv.L ^ 20 := by
      calc lv.r lamf s ^ 2 * lv.L ^ 24
          ≤ (1 / lv.L ^ 22) ^ 2 * lv.L ^ 24 := mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = 1 / lv.L ^ 20 := by field_simp
    calc lv.r lamf s * (lv.r lamf s ^ 2 * lv.L ^ 24)
        ≤ lv.r lamf s * (1 / lv.L ^ 20) := mul_le_mul_of_nonneg_left hscale hr_pos.le
      _ = lv.r lamf s / lv.L ^ 20 := by ring
  have h1 : lv.r lamf s / lv.L ^ 22 ≤ lv.r lamf s / lv.L ^ 20 := by
    apply div_le_div_of_nonneg_left hr_pos.le (by positivity)
    exact pow_le_pow_right₀ hL1 (by norm_num)
  constructor
  · calc Cma * (lv.r lamf s ^ 2 + lv.r lamf s ^ 3 / ((lv.L ^ 12)⁻¹) ^ 2)
        ≤ |Cma| * (lv.r lamf s ^ 2 + lv.r lamf s ^ 3 / ((lv.L ^ 12)⁻¹) ^ 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self Cma) (by positivity)
      _ ≤ |Cma| * (lv.r lamf s / lv.L ^ 20 + lv.r lamf s / lv.L ^ 20) :=
          mul_le_mul_of_nonneg_left (add_le_add (hr2.trans h1) hr3) (abs_nonneg Cma)
      _ = (2 * |Cma| / lv.L ^ 2) * (lv.r lamf s / lv.L ^ 18) := by
          field_simp; ring
      _ ≤ 1 * (lv.r lamf s / lv.L ^ 18) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_one (pow_pos hL0 2)]
          nlinarith [abs_nonneg Cma]
      _ = lv.r lamf s / lv.L ^ 18 := one_mul _
  · calc lv.r lamf s / lv.L ^ 18
        ≤ (1 / lv.L ^ 22) / lv.L ^ 18 := div_le_div_of_nonneg_right hr_le (by positivity)
      _ = 1 / lv.L ^ 40 := by field_simp

/-- Exact parameter closing for the `𝒥`-iteration of Section 11.4 (`pure_wave`, `sqg.tex` line 2213):
given `C_lin, C_nl, P_t` independent of the series order `A`, there exist `A', A` (with `A' ≥ 11`)
and `L₀ ≥ 3` such that with `b = L^{-A'} r_e`, `d₀ = L^{-A} r_e`, and `M_Ω = r₀ / r_e = Ω(0)`,
all four iteration inequalities hold AND `b · Ω(s) ≤ r(s) / L^{10}` on `𝒥`. -/
theorem pure_wave_late_params (C_lin C_nl P_t : ℝ) :
    ∃ A' A L₀ : ℝ, 11 ≤ A' ∧ 3 ≤ L₀ ∧
      ∀ (lv : Level) (lamf : ℝ), L₀ ≤ lv.L → 0 < lamf →
        let re := lv.r lamf (lv.se lamf)
        let MΩ := lv.Omega lamf (lv.se lamf) 0
        let b := lv.L ^ (-A') * re
        let d₀ := lv.L ^ (-A) * re
        lv.L ^ C_lin * d₀ ≤ b / 2 ∧
        lv.L ^ C_nl * (MΩ * b) ≤ lv.L ^ (-P_t) ∧
        lv.L ^ C_lin * lv.L ^ C_nl * MΩ * b ^ 2 ≤ b / 2 ∧
        2 * lv.L ^ C_lin * lv.L ^ C_nl * MΩ * b ≤ 1 / 2 ∧
        ∀ s ∈ Icc (lv.se lamf) 0,
          b * lv.Omega lamf (lv.se lamf) s ≤ lv.r lamf s / lv.L ^ 10 := by
  set A' : ℝ := max 11 (max C_lin 0 + max C_nl 0 + max P_t 0 + 1)
  set A : ℝ := A' + max C_lin 0 + 2
  refine ⟨A', A, 3, le_max_left _ _, le_rfl, fun lv lamf hL hlamf => ?_⟩
  have hL0 : 0 < lv.L := by linarith
  have hL1 : 1 ≤ lv.L := by linarith
  have hre_pos : 0 < lv.r lamf (lv.se lamf) := by
    rw [r_se_formula lv lamf hL0 hlamf]; positivity
  -- Exact identity `MΩ * re = r(0) = L^{-22}`
  have hMΩ_re : lv.Omega lamf (lv.se lamf) 0 * lv.r lamf (lv.se lamf) = lv.L ^ (-22 : ℝ) := by
    rw [mul_comm, ← r_eq_re_mul_Omega]
    unfold Level.r
    rw [mul_zero, exp_zero, one_div, ← rpow_natCast lv.L 22, ← rpow_neg hL0.le]
    norm_num
  have hMΩ_b : lv.Omega lamf (lv.se lamf) 0 * (lv.L ^ (-A') * lv.r lamf (lv.se lamf)) =
      lv.L ^ (-(A' + 22)) := by
    calc lv.Omega lamf (lv.se lamf) 0 * (lv.L ^ (-A') * lv.r lamf (lv.se lamf))
        = lv.L ^ (-A') * (lv.Omega lamf (lv.se lamf) 0 * lv.r lamf (lv.se lamf)) := by ring
      _ = lv.L ^ (-A') * lv.L ^ (-22 : ℝ) := by rw [hMΩ_re]
      _ = lv.L ^ (-(A' + 22)) := by rw [← rpow_add hL0]; congr 1; ring
  have hA'_ge : max C_lin 0 + max C_nl 0 + max P_t 0 + 1 ≤ A' := le_max_right _ _
  have hA'_11 : 11 ≤ A' := le_max_left _ _
  have h1 : lv.L ^ C_lin * (lv.L ^ (-A) * lv.r lamf (lv.se lamf)) ≤
      (lv.L ^ (-A') * lv.r lamf (lv.se lamf)) / 2 := by
    have hcoeff : lv.L ^ (C_lin - A) ≤ lv.L ^ (-A') / 2 := by
      have hpow : lv.L ^ (C_lin - A) ≤ lv.L ^ (-A' - 1) :=
        rpow_le_rpow_of_exponent_le hL1 (by dsimp only [A]; linarith [le_max_left C_lin 0])
      have hdiv : lv.L ^ (-A' - 1) = lv.L ^ (-A') / lv.L := by
        rw [sub_eq_add_neg, rpow_add hL0, rpow_neg_one, div_eq_mul_inv]
      calc lv.L ^ (C_lin - A) ≤ lv.L ^ (-A') / lv.L := hdiv ▸ hpow
        _ ≤ lv.L ^ (-A') / 2 := div_le_div_of_nonneg_left (rpow_pos_of_pos hL0 _).le
            (by norm_num) (by linarith)
    calc lv.L ^ C_lin * (lv.L ^ (-A) * lv.r lamf (lv.se lamf))
        = lv.L ^ (C_lin - A) * lv.r lamf (lv.se lamf) := by
          rw [← mul_assoc, ← rpow_add hL0, sub_eq_add_neg]
      _ ≤ (lv.L ^ (-A') / 2) * lv.r lamf (lv.se lamf) :=
          mul_le_mul_of_nonneg_right hcoeff hre_pos.le
      _ = (lv.L ^ (-A') * lv.r lamf (lv.se lamf)) / 2 := by ring
  have h2 : lv.L ^ C_nl * (lv.Omega lamf (lv.se lamf) 0 *
      (lv.L ^ (-A') * lv.r lamf (lv.se lamf))) ≤ lv.L ^ (-P_t) := by
    rw [hMΩ_b, ← rpow_add hL0]
    exact rpow_le_rpow_of_exponent_le hL1
      (by linarith [le_max_left C_nl 0, le_max_right C_lin 0, le_max_left P_t 0])
  have h4 : 2 * lv.L ^ C_lin * lv.L ^ C_nl * lv.Omega lamf (lv.se lamf) 0 *
      (lv.L ^ (-A') * lv.r lamf (lv.se lamf)) ≤ 1 / 2 := by
    have hrew : 2 * lv.L ^ C_lin * lv.L ^ C_nl * lv.Omega lamf (lv.se lamf) 0 *
        (lv.L ^ (-A') * lv.r lamf (lv.se lamf)) =
        2 * lv.L ^ (C_lin + C_nl - (A' + 22)) := by
      have : lv.Omega lamf (lv.se lamf) 0 * (lv.L ^ (-A') * lv.r lamf (lv.se lamf)) =
          lv.L ^ (-(A' + 22)) := hMΩ_b
      calc 2 * lv.L ^ C_lin * lv.L ^ C_nl * lv.Omega lamf (lv.se lamf) 0 *
            (lv.L ^ (-A') * lv.r lamf (lv.se lamf))
          = 2 * (lv.L ^ C_lin * lv.L ^ C_nl *
              (lv.Omega lamf (lv.se lamf) 0 * (lv.L ^ (-A') * lv.r lamf (lv.se lamf)))) := by ring
        _ = 2 * (lv.L ^ C_lin * lv.L ^ C_nl * lv.L ^ (-(A' + 22))) := by rw [this]
        _ = 2 * lv.L ^ (C_lin + C_nl - (A' + 22)) := by
            rw [← rpow_add hL0, ← rpow_add hL0, sub_eq_add_neg]
    rw [hrew]
    have hpow : lv.L ^ (C_lin + C_nl - (A' + 22)) ≤ lv.L ^ (-2 : ℝ) :=
      rpow_le_rpow_of_exponent_le hL1
        (by linarith [le_max_left C_lin 0, le_max_left C_nl 0, le_max_right P_t 0])
    have hL2 : lv.L ^ (-2 : ℝ) ≤ (1 / 4 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hL0.le, rpow_natCast]
      rw [inv_le_comm₀ (pow_pos hL0 2) (by norm_num)]
      nlinarith
    nlinarith
  have h3 : lv.L ^ C_lin * lv.L ^ C_nl * lv.Omega lamf (lv.se lamf) 0 *
      (lv.L ^ (-A') * lv.r lamf (lv.se lamf)) ^ 2 ≤
      (lv.L ^ (-A') * lv.r lamf (lv.se lamf)) / 2 := by
    have hb_pos : 0 ≤ lv.L ^ (-A') * lv.r lamf (lv.se lamf) := by positivity
    have hhalf : lv.L ^ C_lin * lv.L ^ C_nl * lv.Omega lamf (lv.se lamf) 0 *
        (lv.L ^ (-A') * lv.r lamf (lv.se lamf)) ≤ 1 / 2 := by linarith
    calc lv.L ^ C_lin * lv.L ^ C_nl * lv.Omega lamf (lv.se lamf) 0 *
          (lv.L ^ (-A') * lv.r lamf (lv.se lamf)) ^ 2
        = (lv.L ^ C_lin * lv.L ^ C_nl * lv.Omega lamf (lv.se lamf) 0 *
            (lv.L ^ (-A') * lv.r lamf (lv.se lamf))) *
          (lv.L ^ (-A') * lv.r lamf (lv.se lamf)) := by ring
      _ ≤ (1 / 2) * (lv.L ^ (-A') * lv.r lamf (lv.se lamf)) :=
          mul_le_mul_of_nonneg_right hhalf hb_pos
      _ = (lv.L ^ (-A') * lv.r lamf (lv.se lamf)) / 2 := by ring
  refine ⟨h1, h2, h3, h4, fun s _ => ?_⟩
  rw [mul_assoc, ← r_eq_re_mul_Omega]
  have hr_pos : 0 < lv.r lamf s := by unfold Level.r; positivity
  rw [div_eq_mul_inv, mul_comm (lv.r lamf s)]
  apply mul_le_mul_of_nonneg_right _ hr_pos.le
  rw [← rpow_natCast lv.L 10, ← rpow_neg hL0.le]
  exact rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)

/-! ### 2. Torus profile properties & `graphScalarT` range / plateau (§11.5) -/

/-- Elementary properties of a torus profile `P.IsTorus`: `b` is even, constant `= b(0)` on
`[-lo, lo]`, constant `= b(π)` on `[hi, π]`, and satisfies `b(π) ≤ b(y) ≤ b(0)` on `[-π, π]`. -/
theorem torus_profile_even_and_bounds {P : Profile} (hP : P.IsTorus) :
    (∀ y, P.b (-y) = P.b y) ∧
    (∀ y ∈ Icc (-P.lo) P.lo, P.b y = P.b 0) ∧
    (∀ y ∈ Icc P.hi π, P.b y = P.b π) ∧
    (∀ y ∈ Icc (-π) π, P.b π ≤ P.b y ∧ P.b y ≤ P.b 0) := by
  have hb_diff : Differentiable ℝ P.b := hP.b_smooth.differentiable (by simp)
  have hderiv_even : ∀ y, deriv (fun t => P.b (-t) - P.b t) y = 0 := by
    intro y
    have h1 : HasDerivAt (fun t => P.b (-t)) (deriv P.b (-y) * (-1)) y := by
      simpa [Function.comp_def] using (hb_diff (-y)).hasDerivAt.comp y (hasDerivAt_neg y)
    have h2 : HasDerivAt (fun t => P.b (-t) - P.b t) (deriv P.b (-y) * (-1) - deriv P.b y) y :=
      h1.sub (hb_diff y).hasDerivAt
    rw [h2.deriv, hP.b_deriv (-y), hP.b_deriv y, sin_neg, Real.sign_neg, hP.φ_even]
    ring
  have hb_even : ∀ y, P.b (-y) = P.b y := by
    have hconst := is_const_of_deriv_eq_zero
      ((hb_diff.comp differentiable_neg).sub hb_diff) hderiv_even
    intro y
    have h := hconst y 0
    simp only [Pi.sub_apply, Function.comp_apply, neg_zero, sub_self] at h
    linarith
  have hb_lo_pos : ∀ y ∈ Icc (0 : ℝ) P.lo, P.b y = P.b 0 := by
    have hzero : ∀ t ∈ interior (Icc (0 : ℝ) P.lo), deriv P.b t = 0 := by
      intro t ht
      rw [interior_Icc] at ht
      rw [hP.b_deriv t]
      have hφ0 : P.φ t = 0 := hP.φ_zero t
        ⟨ht.1.le, ht.2.le.trans (hP.lo_lt_hi.le.trans hP.hi_lt_pi.le)⟩
        (fun h => not_lt.2 ht.2.le h.1)
      rw [hφ0]; ring
    have hmono : MonotoneOn P.b (Icc 0 P.lo) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 P.lo) hb_diff.continuous.continuousOn
        hb_diff.differentiableOn (fun t ht => by rw [hzero t ht])
    have hanti : AntitoneOn P.b (Icc 0 P.lo) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 P.lo) hb_diff.continuous.continuousOn
        hb_diff.differentiableOn (fun t ht => by rw [hzero t ht])
    intro y hy
    exact le_antisymm (hanti ⟨le_rfl, hP.lo_pos.le⟩ hy hy.1) (hmono ⟨le_rfl, hP.lo_pos.le⟩ hy hy.1)
  have hb_lo : ∀ y ∈ Icc (-P.lo) P.lo, P.b y = P.b 0 := by
    intro y hy
    rcases le_total 0 y with h0 | h0
    · exact hb_lo_pos y ⟨h0, hy.2⟩
    · rw [← hb_even y]
      exact hb_lo_pos (-y) ⟨by linarith, by linarith [hy.1]⟩
  have hb_hi : ∀ y ∈ Icc P.hi π, P.b y = P.b π := by
    have hzero : ∀ t ∈ interior (Icc P.hi π), deriv P.b t = 0 := by
      intro t ht
      rw [interior_Icc] at ht
      rw [hP.b_deriv t]
      have hφ0 : P.φ t = 0 := hP.φ_zero t
        ⟨hP.lo_pos.le.trans (hP.lo_lt_hi.le.trans ht.1.le), ht.2.le⟩
        (fun h => not_lt.2 ht.1.le h.2)
      rw [hφ0]; ring
    have hmono : MonotoneOn P.b (Icc P.hi π) :=
      monotoneOn_of_deriv_nonneg (convex_Icc P.hi π) hb_diff.continuous.continuousOn
        hb_diff.differentiableOn (fun t ht => by rw [hzero t ht])
    have hanti : AntitoneOn P.b (Icc P.hi π) :=
      antitoneOn_of_deriv_nonpos (convex_Icc P.hi π) hb_diff.continuous.continuousOn
        hb_diff.differentiableOn (fun t ht => by rw [hzero t ht])
    intro y hy
    exact le_antisymm (hmono hy ⟨hP.hi_lt_pi.le, le_rfl⟩ hy.2) (hanti hy ⟨hP.hi_lt_pi.le, le_rfl⟩ hy.2)
  have hb_anti : AntitoneOn P.b (Icc 0 π) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 π) hb_diff.continuous.continuousOn
      hb_diff.differentiableOn
    intro t ht
    rw [interior_Icc] at ht
    rw [hP.b_deriv t]
    have hsin : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 ht.2
    rw [Real.sign_of_pos hsin, one_mul]
    nlinarith [sq_nonneg (P.φ t)]
  have hb_bds : ∀ y ∈ Icc (-π) π, P.b π ≤ P.b y ∧ P.b y ≤ P.b 0 := by
    intro y hy
    rcases le_total 0 y with h0 | h0
    · exact ⟨hb_anti ⟨h0, hy.2⟩ ⟨pi_pos.le, le_rfl⟩ hy.2,
             hb_anti ⟨le_rfl, pi_pos.le⟩ ⟨h0, hy.2⟩ h0⟩
    · rw [← hb_even y]
      have hny : -y ∈ Icc 0 π := ⟨by linarith, by linarith [hy.1]⟩
      exact ⟨hb_anti hny ⟨pi_pos.le, le_rfl⟩ hny.2,
             hb_anti ⟨le_rfl, pi_pos.le⟩ hny hny.1⟩
  exact ⟨hb_even, hb_lo, hb_hi, hb_bds⟩

/-- Range of `graphScalarT P Z`: for any torus profile `P.IsTorus` and any graph `Z`,
`P.b π ≤ graphScalarT P Z q ≤ P.b 0` everywhere on `ℝ²`. -/
theorem graphScalarT_range {P : Profile} (hP : P.IsTorus) (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    P.b π ≤ graphScalarT P Z q ∧ graphScalarT P Z q ≤ P.b 0 := by
  obtain ⟨_, _, hb_hi, hb_bds⟩ := torus_profile_even_and_bounds hP
  unfold graphScalarT graphScalar
  split_ifs with hex
  · set S_q : Set ℝ := {y | y ∈ P.E ∧ y + Z (q.1, y) ≤ toIocMod Real.two_pi_pos (-π) q.2}
    have hne : S_q.Nonempty := hex
    have hsub : S_q ⊆ Icc (-P.hi) P.hi := fun y hy => abs_le.1 hy.1.2
    have hbdd : BddAbove S_q := ⟨P.hi, fun y hy => (hsub hy).2⟩
    have hsup_le : sSup S_q ≤ P.hi := csSup_le hne (fun y hy => (hsub hy).2)
    obtain ⟨y₀, hy₀⟩ := hne
    have hlo_le : -P.hi ≤ sSup S_q := (hsub hy₀).1.trans (le_csSup hbdd hy₀)
    exact hb_bds (sSup S_q) ⟨by linarith [hP.hi_lt_pi], hsup_le.trans hP.hi_lt_pi.le⟩
  · rw [hb_hi P.hi ⟨le_rfl, hP.hi_lt_pi.le⟩]
    exact ⟨le_rfl, (hb_bds π ⟨by linarith [pi_pos], le_rfl⟩).2⟩

/-- Plateau of `graphScalarT P Z` (`sqg.tex` line 2223): if `|Z(x, y)| ≤ ε` on `P.E` and
`4γ + ε < P.lo` (with `0 ≤ γ`), then `graphScalarT P Z q = P.b 0` whenever `|q.2| ≤ 4γ`. -/
theorem graphScalarT_plateau {P : Profile} (hP : P.IsTorus) {Z : ℝ × ℝ → ℝ} {γ ε : ℝ}
    (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hroom : 4 * γ + ε < P.lo)
    (hZ : ∀ x, ∀ y ∈ P.E, |Z (x, y)| ≤ ε)
    (q : ℝ × ℝ) (hq : |q.2| ≤ 4 * γ) :
    graphScalarT P Z q = P.b 0 := by
  obtain ⟨_, hb_lo, _, _⟩ := torus_profile_even_and_bounds hP
  have hq_abs : |q.2| < π := by linarith [hP.lo_lt_hi, hP.hi_lt_pi]
  have hq_ioc : q.2 ∈ Ioc (-π) (-π + 2 * π) := by
    have := abs_lt.1 hq_abs
    exact ⟨this.1, by linarith⟩
  unfold graphScalarT graphScalar
  rw [(toIocMod_eq_self Real.two_pi_pos).2 hq_ioc]
  dsimp only
  set S_q : Set ℝ := {y | y ∈ P.E ∧ y + Z (q.1, y) ≤ q.2}
  have hneglo_E : -P.lo ∈ P.E := by
    change P.lo ≤ |-P.lo| ∧ |-P.lo| ≤ P.hi
    rw [abs_neg, abs_of_pos hP.lo_pos]
    exact ⟨le_rfl, hP.lo_lt_hi.le⟩
  have hneglo_mem : -P.lo ∈ S_q := by
    refine ⟨hneglo_E, ?_⟩
    have hZ0 := (abs_le.1 (hZ q.1 (-P.lo) hneglo_E)).2
    have hq0 := (abs_le.1 hq).1
    linarith
  have hex : ∃ y ∈ P.E, y + Z (q.1, y) ≤ q.2 := ⟨-P.lo, hneglo_mem⟩
  simp only [hex, ↓reduceIte]
  have hupper : ∀ y ∈ S_q, y ≤ -P.lo := by
    intro y hy
    have hZy := (abs_le.1 (hZ q.1 y hy.1)).1
    have hq0 := (abs_le.1 hq).2
    by_contra hgt
    push Not at hgt
    have hy_nonneg : P.lo ≤ y := by
      have habs : P.lo ≤ |y| := hy.1.1
      rcases le_total 0 y with h0 | h0
      · rwa [abs_of_nonneg h0] at habs
      · rw [abs_of_nonpos h0] at habs; linarith
    linarith [hy.2]
  have hsup : sSup S_q = -P.lo := le_antisymm
    (csSup_le ⟨-P.lo, hneglo_mem⟩ hupper)
    (le_csSup ⟨-P.lo, hupper⟩ hneglo_mem)
  rw [hsup]
  exact hb_lo (-P.lo) ⟨le_rfl, by linarith [hP.lo_pos]⟩

/-- `2π`-periodicity of `graphScalarT P Z` when `Z` is `2π`-periodic in `x`. -/
theorem graphScalarT_periodic (P : Profile) {Z : ℝ × ℝ → ℝ} (hper : PerX 1 Z) :
    Periodic2 (graphScalarT P Z) := by
  intro x y
  constructor
  · unfold graphScalarT graphScalar
    have hZ : ∀ t, Z (x + 2 * π, t) = Z (x, t) := fun t => by
      simpa [mul_one] using hper (x, t)
    have hcond : (∃ y_1 ∈ P.E, y_1 + Z (x + 2 * π, y_1) ≤ toIocMod Real.two_pi_pos (-π) y) ↔
        (∃ y_1 ∈ P.E, y_1 + Z (x, y_1) ≤ toIocMod Real.two_pi_pos (-π) y) := by
      simp_rw [hZ]
    have hset : {y_1 | y_1 ∈ P.E ∧ y_1 + Z (x + 2 * π, y_1) ≤ toIocMod Real.two_pi_pos (-π) y} =
        {y_1 | y_1 ∈ P.E ∧ y_1 + Z (x, y_1) ≤ toIocMod Real.two_pi_pos (-π) y} := by
      ext t; simp only [Set.mem_ofPred_eq, hZ]
    by_cases hc : ∃ y_1 ∈ P.E, y_1 + Z (x, y_1) ≤ toIocMod Real.two_pi_pos (-π) y
    · have hc' : ∃ y_1 ∈ P.E, y_1 + Z (x + 2 * π, y_1) ≤ toIocMod Real.two_pi_pos (-π) y :=
        hcond.mpr hc
      simp only [hc, hc', ↓reduceIte, hset]
    · have hc' : ¬ ∃ y_1 ∈ P.E, y_1 + Z (x + 2 * π, y_1) ≤ toIocMod Real.two_pi_pos (-π) y :=
        fun h => hc (hcond.mp h)
      simp only [hc, hc', ↓reduceIte]
  · unfold graphScalarT
    simp only [toIocMod_add_right]

/-! ### 3. First strip (`sqg.tex` §11.5 / Proposition 2.2) -/

/-- Normalization `W₁ = (θ - b(π)) / a₁` with `a₁ = b(0) - b(π)` (`sqg.tex` line 2222):
verifies `c ≤ a₁ ≤ C`, range `[0, 1]`, evenness, periodicity, and plateau `W₁ = 1`. -/
theorem first_strip_normalization {a c C μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a c C μ₀ fam) {L1 : ℝ} (hL1 : max 1 μ₀⁻¹ ≤ L1) :
    let μ := ((level L1 1).L ^ 12)⁻¹
    let P := fam μ
    let a₁ := P.b 0 - P.b π
    μ ∈ Ioc 0 μ₀ ∧ (c ≤ a₁ ∧ a₁ ≤ C) ∧ 0 < a₁ ∧
    ∀ (θ : ℝ × ℝ → ℝ),
      let W₁ := fun x => (θ x - P.b π) / a₁
      ((∀ x, P.b π ≤ θ x ∧ θ x ≤ P.b 0) → ∀ x, 0 ≤ W₁ x ∧ W₁ x ≤ 1) ∧
      ((∀ x, θ (-x) = θ x) → ∀ x, W₁ (-x) = W₁ x) ∧
      (Periodic2 θ → Periodic2 W₁) ∧
      (∀ x, θ x = P.b 0 → W₁ x = 1) := by
  have hL_ge1 : 1 ≤ L1 := (le_max_left _ _).trans hL1
  have hL_pos : 0 < L1 := by linarith
  have hL_eq : (level L1 1).L = L1 := Params.L_one L1
  have hμ_pos : 0 < ((level L1 1).L ^ 12)⁻¹ := by rw [hL_eq]; positivity
  have hμ_le : ((level L1 1).L ^ 12)⁻¹ ≤ μ₀ := by
    rw [hL_eq]
    have hpow : L1 ≤ L1 ^ 12 := by
      calc L1 = L1 ^ 1 := (pow_one L1).symm
        _ ≤ L1 ^ 12 := pow_le_pow_right₀ hL_ge1 (by norm_num)
    have h1 : (L1 ^ 12)⁻¹ ≤ L1⁻¹ := inv_anti₀ hL_pos hpow
    have h2 : L1⁻¹ ≤ μ₀ := by
      rw [inv_le_comm₀ hL_pos hF.μ₀_pos]
      exact (le_max_right _ _).trans hL1
    exact h1.trans h2
  have hμ_mem : ((level L1 1).L ^ 12)⁻¹ ∈ Ioc 0 μ₀ := ⟨hμ_pos, hμ_le⟩
  have ha_lo : c ≤ (fam ((level L1 1).L ^ 12)⁻¹).b 0 - (fam ((level L1 1).L ^ 12)⁻¹).b π :=
    hF.amp_lower _ hμ_mem
  have ha_hi : (fam ((level L1 1).L ^ 12)⁻¹).b 0 - (fam ((level L1 1).L ^ 12)⁻¹).b π ≤ C :=
    hF.amp_upper _ hμ_mem
  have ha_pos : 0 < (fam ((level L1 1).L ^ 12)⁻¹).b 0 - (fam ((level L1 1).L ^ 12)⁻¹).b π :=
    lt_of_lt_of_le hF.c_pos ha_lo
  refine ⟨hμ_mem, ⟨ha_lo, ha_hi⟩, ha_pos, fun θ => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro hr x
    refine ⟨div_nonneg (by linarith [(hr x).1]) ha_pos.le,
            (div_le_one ha_pos).2 (by linarith [(hr x).2])⟩
  · intro hev x; simp only [hev]
  · intro hper x y; constructor <;> simp only [(hper x y).1, (hper x y).2]
  · intro x hx; simp only [hx, div_self ha_pos.ne']

/-- Drift bound on the first strip (`sqg.tex` line 2224, `FirstStripSolution.drift`):
for any `c₁ > 0`, `γ > 0`, and `Cd ≥ 0`, for `L₁` sufficiently large, the continuous function
`f(t) = Cd * ((level L1 1).r 1 (t - T) + exp(-c₁ L₁))` is integrable on `[0, T]` with
`∫_0^T f(t) dt ≤ γ / 4`. -/
theorem first_strip_drift_bound {c₁ γ Cd : ℝ} (hc₁ : 0 < c₁) (hγ : 0 < γ) (hCd : 0 ≤ Cd) :
    ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ L1 : ℝ, L₀ ≤ L1 →
      let f := fun t => Cd * ((level L1 1).r 1 (t - Params.T L1) + exp (-c₁ * L1))
      IntervalIntegrable f volume 0 (Params.T L1) ∧
      ∫ t in (0 : ℝ)..(Params.T L1), f t ≤ γ / 4 := by
  -- Use `L1 ^ 12 * exp (-c₁ * L1) ≤ 1 / L1` once `c₁ * L1 ≥ 13 * log L1` (even simpler:
  -- `x^13 / 13! ≤ exp x` for `x = c₁ * L1 ≥ 0`, so `L1 ^ 12 * exp (-c₁ L1) ≤ 13! / (c₁^13 * L1)`!).
  set K : ℝ := (Nat.factorial 13 : ℝ) / c₁ ^ 13
  set L₀ : ℝ := max 3 (max (8 * (Cd + 1) / γ) (8 * (Cd + 1) * K / γ))
  refine ⟨L₀, le_max_left _ _, fun L1 hL1 => ?_⟩
  have hL3 : 3 ≤ L1 := (le_max_left _ _).trans hL1
  have hL0 : 0 < L1 := by linarith
  have hL1_ge1 : 1 ≤ L1 := by linarith
  have hT_nn : 0 ≤ Params.T L1 := by unfold Params.T; positivity
  set f : ℝ → ℝ := fun t => Cd * ((level L1 1).r 1 (t - Params.T L1) + exp (-c₁ * L1))
  have hf_cont : Continuous f := by
    unfold f Level.r
    fun_prop
  refine ⟨hf_cont.intervalIntegrable 0 (Params.T L1), ?_⟩
  have hL_eq : (level L1 1).L = L1 := Params.L_one L1
  have hh_pos : 0 < (level L1 1).h 1 := by
    unfold Level.h; rw [hL_eq]; positivity
  -- Pointwise bound on `[0, T]`: `f t ≤ Cd * (1 / L1 ^ 22 + exp (-c₁ * L1))`
  have hpt : ∀ t ∈ Icc (0 : ℝ) (Params.T L1),
      f t ≤ Cd * (1 / L1 ^ 22 + exp (-c₁ * L1)) := by
    intro t ht
    apply mul_le_mul_of_nonneg_left _ hCd
    apply add_le_add _ le_rfl
    unfold Level.r
    rw [hL_eq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hh_pos.le (by linarith [ht.2]))
  have hint_le : ∫ t in (0 : ℝ)..(Params.T L1), f t ≤
      Params.T L1 * (Cd * (1 / L1 ^ 22 + exp (-c₁ * L1))) := by
    have hconst : IntervalIntegrable (fun _ : ℝ => Cd * (1 / L1 ^ 22 + exp (-c₁ * L1)))
        volume 0 (Params.T L1) := intervalIntegrable_const
    calc ∫ t in (0 : ℝ)..(Params.T L1), f t
        ≤ ∫ _ in (0 : ℝ)..(Params.T L1), Cd * (1 / L1 ^ 22 + exp (-c₁ * L1)) := by
          apply intervalIntegral.integral_mono_on hT_nn
            (hf_cont.intervalIntegrable _ _) hconst hpt
      _ = Params.T L1 * (Cd * (1 / L1 ^ 22 + exp (-c₁ * L1))) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  -- Bound `L1 ^ 12 * exp (-c₁ * L1) ≤ K / L1` via `x ^ 13 / 13! ≤ exp x`
  have hexp_bd : L1 ^ 12 * exp (-c₁ * L1) ≤ K / L1 := by
    have hpow := Real.pow_div_factorial_le_exp (c₁ * L1) (by positivity) 13
    have h1 : (c₁ * L1) ^ 13 / (Nat.factorial 13 : ℝ) * exp (-c₁ * L1) ≤ 1 := by
      have hne : exp (c₁ * L1) * exp (-c₁ * L1) = 1 := by
        rw [← exp_add]; simp
      calc (c₁ * L1) ^ 13 / (Nat.factorial 13 : ℝ) * exp (-c₁ * L1)
          ≤ exp (c₁ * L1) * exp (-c₁ * L1) :=
            mul_le_mul_of_nonneg_right hpow (exp_pos _).le
        _ = 1 := hne
    have hKpos : 0 < K := by dsimp only [K]; positivity
    rw [le_div_iff₀ hL0]
    have hrew : L1 ^ 12 * exp (-c₁ * L1) * L1 =
        K * ((c₁ * L1) ^ 13 / (Nat.factorial 13 : ℝ) * exp (-c₁ * L1)) := by
      dsimp only [K]
      have hfac : (Nat.factorial 13 : ℝ) ≠ 0 := by positivity
      have hcne : c₁ ≠ 0 := hc₁.ne'
      field_simp
    rw [hrew]
    nlinarith
  have hterm1 : Cd * (1 / L1 ^ 10) ≤ γ / 8 := by
    have h1 : 8 * (Cd + 1) / γ ≤ L1 :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hL1
    have h2 : 1 / L1 ^ 10 ≤ 1 / L1 :=
      one_div_le_one_div_of_le hL0 (by
        calc L1 = L1 ^ 1 := (pow_one L1).symm
          _ ≤ L1 ^ 10 := pow_le_pow_right₀ hL1_ge1 (by norm_num))
    have h3 : (Cd + 1) / L1 ≤ γ / 8 := by
      rw [div_le_iff₀ hL0]
      rw [div_le_iff₀ hγ] at h1
      linarith
    calc Cd * (1 / L1 ^ 10) ≤ (Cd + 1) * (1 / L1) :=
          mul_le_mul (by linarith) h2 (by positivity) (by linarith)
      _ = (Cd + 1) / L1 := by ring
      _ ≤ γ / 8 := h3
  have hterm2 : Cd * (L1 ^ 12 * exp (-c₁ * L1)) ≤ γ / 8 := by
    have h1 : 8 * (Cd + 1) * K / γ ≤ L1 :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hL1
    have hKnn : 0 ≤ K := by dsimp only [K]; positivity
    have h3 : (Cd + 1) * K / L1 ≤ γ / 8 := by
      rw [div_le_iff₀ hL0]
      rw [div_le_iff₀ hγ] at h1
      linarith
    calc Cd * (L1 ^ 12 * exp (-c₁ * L1))
        ≤ (Cd + 1) * (K / L1) :=
          mul_le_mul (by linarith) hexp_bd (by positivity) (by linarith)
      _ = (Cd + 1) * K / L1 := by ring
      _ ≤ γ / 8 := h3
  have hT_expand : Params.T L1 * (Cd * (1 / L1 ^ 22 + exp (-c₁ * L1))) =
      Cd * (1 / L1 ^ 10) + Cd * (L1 ^ 12 * exp (-c₁ * L1)) := by
    unfold Params.T
    have hLne : L1 ≠ 0 := hL0.ne'
    field_simp
  linarith

/-- GAP 3 uniform gradient bound (`FirstStripSolution.grad`, `sqg.tex` line 499): any fixed
gradient bound `C_grad` is absorbed into `Params.Q L1 1 ^ 100` for `L₁` sufficiently large. -/
theorem first_strip_grad_bound (C_grad : ℝ) :
    ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ L1 : ℝ, L₀ ≤ L1 → C_grad ≤ Params.Q L1 1 ^ 100 := by
  refine ⟨max 3 (exp (max 1 (|C_grad| + 1))), le_max_left _ _, fun L1 hL1 => ?_⟩
  have hL0 : 0 < L1 := by linarith [(le_max_left _ _).trans hL1]
  have hlog : max 1 (|C_grad| + 1) ≤ log L1 := by
    calc max 1 (|C_grad| + 1) = log (exp (max 1 (|C_grad| + 1))) := (log_exp _).symm
      _ ≤ log L1 := log_le_log (exp_pos _) ((le_max_right _ _).trans hL1)
  have hlog1 : 1 ≤ log L1 := (le_max_left _ _).trans hlog
  have hlogC : |C_grad| + 1 ≤ log L1 := (le_max_right _ _).trans hlog
  have hQ_ge1 : 1 ≤ Params.Q L1 1 := Params.one_le_Q L1 1
  have hQ_ge : log L1 ^ 2 + 1 ≤ Params.Q L1 1 := by
    unfold Params.Q
    rw [Params.L_one]
    exact add_one_le_exp (log L1 ^ 2)
  have hpow : Params.Q L1 1 ≤ Params.Q L1 1 ^ 100 := by
    calc Params.Q L1 1 = Params.Q L1 1 ^ 1 := (pow_one _).symm
      _ ≤ Params.Q L1 1 ^ 100 := pow_le_pow_right₀ hQ_ge1 (by norm_num)
  nlinarith [le_abs_self C_grad, abs_nonneg C_grad]

/-- Exact `WaveHyp` verification on the first strip (`sqg.tex` lines 2220–2224,
`FirstStripSolution.wave`): from `c_0 ≤ U0', c_s ≤ C_0`, the `(e:saddlesign)` + quadratic
entry bounds `O(r / L₁^{10} + r²)`, and the Lipschitz bound `C_lip / L₁^{22}`, every clause of
`WaveHyp W 1 n₀ (level L1 1) 1 (fun t => t - Params.T L1) A` holds for all `n₀ : ℕ`. -/
theorem first_strip_wave_matrix (W : WaveConsts) {c₀ C₀ Ce Clip : ℝ}
    (hc₀ : 0 < c₀) (hCe : 0 ≤ Ce)
    (hWc : W.c ≤ c₀ / 2) (hWC : 2 * C₀ ≤ W.C) (hWlip : Clip ≤ W.C) :
    ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ L1 : ℝ, L₀ ≤ L1 →
      ∀ A : ℝ → Mat2,
        ContinuousOn A (Icc 0 (Params.T L1)) →
        (∀ t ∈ Icc 0 (Params.T L1), (A t).trace = 0) →
        (∃ U0' cs : ℝ, c₀ ≤ U0' ∧ U0' ≤ C₀ ∧ c₀ ≤ cs ∧ cs ≤ C₀ ∧
          ∀ t ∈ Icc 0 (Params.T L1),
            let r := (level L1 1).r 1 (t - Params.T L1)
            |A t 0 1 - U0'| ≤ Ce * r ∧
            |A t 0 0| ≤ Ce * (r / L1 ^ 10 + r ^ 2) ∧
            |A t 1 0 - cs * r| ≤ Ce * (r / L1 ^ 10 + r ^ 2)) →
        (∀ t₁ ∈ Icc 0 (Params.T L1), ∀ t₂ ∈ Icc 0 (Params.T L1),
          frob (A t₁ - A t₂) ≤ Clip / L1 ^ 22 * |t₁ - t₂|) →
        ∀ n₀ : ℕ, WaveHyp W 1 n₀ (level L1 1) 1 (fun t => t - Params.T L1) A := by
  set L₀ : ℝ := max 3 (4 * (Ce + 1) / c₀)
  refine ⟨L₀, le_max_left _ _, fun L1 hL1 A hcont htr hmat hlip n₀ => ?_⟩
  have hL3 : 3 ≤ L1 := (le_max_left _ _).trans hL1
  have hL0 : 0 < L1 := by linarith
  have hL1_ge1 : 1 ≤ L1 := by linarith
  have hL_eq : (level L1 1).L = L1 := Params.L_one L1
  have hT_eq : (level L1 1).T = Params.T L1 := rfl
  obtain ⟨U0', cs, hU_lo, hU_hi, hcs_lo, hcs_hi, hent⟩ := hmat
  have hC₀_ge : c₀ ≤ C₀ := hU_lo.trans hU_hi
  have hWC_pos : 0 < W.C := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rwa [hT_eq]
  · intro t ht; exact htr t (hT_eq ▸ ht)
  · -- `early` is vacuous on the first strip (`S > T` for `3 ≤ L1`)
    intro t ht hle
    exfalso
    have hlog : 1 < log L1 := by
      rw [Real.lt_log_iff_exp_lt hL0]
      linarith [Real.exp_one_lt_d9]
    have hS : (level L1 1).S 1 = (log L1 ^ 2) ^ 2 * L1 ^ 12 := by
      unfold Level.S Level.h level
      simp only [Params.log_Q, Params.L_one]
      rw [div_div_eq_mul_div, div_one]
    have h1 : 1 < log L1 ^ 2 := by nlinarith
    have h2 : 1 < (log L1 ^ 2) ^ 2 := by nlinarith
    have hT_pos : (0 : ℝ) < L1 ^ 12 := by positivity
    have hT_lt_S : Params.T L1 < (level L1 1).S 1 := by
      unfold Params.T; rw [hS]; nlinarith
    have ht0 : 0 ≤ t := ht.1
    linarith
  · -- `wave`: `(e:matrixwave)` on `𝒥`
    intro t ht _
    have ht' : t ∈ Icc 0 (Params.T L1) := hT_eq ▸ ht
    obtain ⟨h01, h00, h10⟩ := hent t ht'
    set r := (level L1 1).r 1 (t - Params.T L1)
    have hh_pos : 0 < (level L1 1).h 1 := by unfold Level.h; rw [hL_eq]; positivity
    have hr_pos : 0 < r := by unfold r Level.r; rw [hL_eq]; positivity
    have hr_le : r ≤ 1 / L1 ^ 22 := by
      unfold r Level.r; rw [hL_eq]
      exact div_le_div_of_nonneg_right
        (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hh_pos.le (by linarith [ht'.2])))
        (by positivity)
    -- `Ce * (1 / L1 ^ 10 + r) ≤ c₀ / 2`
    have hCe_small : Ce * (1 / L1 ^ 10 + r) ≤ c₀ / 2 := by
      have hL_c₀ : 4 * (Ce + 1) / c₀ ≤ L1 := (le_max_right _ _).trans hL1
      have h1 : 1 / L1 ^ 10 ≤ 1 / L1 := one_div_le_one_div_of_le hL0 (by
        calc L1 = L1 ^ 1 := (pow_one L1).symm
          _ ≤ L1 ^ 10 := pow_le_pow_right₀ hL1_ge1 (by norm_num))
      have h2 : r ≤ 1 / L1 := hr_le.trans (one_div_le_one_div_of_le hL0 (by
        calc L1 = L1 ^ 1 := (pow_one L1).symm
          _ ≤ L1 ^ 22 := pow_le_pow_right₀ hL1_ge1 (by norm_num)))
      have h3 : 2 * (Ce + 1) / L1 ≤ c₀ / 2 := by
        rw [div_le_iff₀ hL0]
        rw [div_le_iff₀ hc₀] at hL_c₀
        linarith
      calc Ce * (1 / L1 ^ 10 + r)
          ≤ (Ce + 1) * (1 / L1 + 1 / L1) :=
            mul_le_mul (by linarith) (add_le_add h1 h2) (by positivity) (by linarith)
        _ = 2 * (Ce + 1) / L1 := by ring
        _ ≤ c₀ / 2 := h3
    have hCe_r : Ce * r ≤ c₀ / 2 := by
      calc Ce * r ≤ Ce * (1 / L1 ^ 10 + r) :=
            mul_le_mul_of_nonneg_left (by linarith [show (0 : ℝ) ≤ 1 / L1 ^ 10 by positivity]) hCe
        _ ≤ c₀ / 2 := hCe_small
    have hCe_err : Ce * (r / L1 ^ 10 + r ^ 2) ≤ (c₀ / 2) * r := by
      have hfac : Ce * (r / L1 ^ 10 + r ^ 2) = Ce * (1 / L1 ^ 10 + r) * r := by ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_right hCe_small hr_pos.le
    have hinv_nn : (0 : ℝ) ≤ ((level L1 1).L ^ 100)⁻¹ := by rw [hL_eq]; positivity
    refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
    · linarith [(abs_le.1 h01).1]
    · linarith [(abs_le.1 h01).2]
    · have : (c₀ / 2) * r ≤ W.C * r := mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
      linarith
    · have : c₀ * r ≤ cs * r := mul_le_mul_of_nonneg_right hcs_lo hr_pos.le
      have : W.c * r ≤ (c₀ / 2) * r := mul_le_mul_of_nonneg_right hWc hr_pos.le
      linarith [(abs_le.1 h10).1]
    · have : cs * r ≤ C₀ * r := mul_le_mul_of_nonneg_right hcs_hi hr_pos.le
      have : (C₀ + c₀ / 2) * r ≤ W.C * r := mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
      linarith [(abs_le.1 h10).2]
  · -- `lip`: Lipschitz bound in `s = t - T`
    intro t₁ ht₁ t₂ ht₂ _ _
    have hdiff : |(t₁ - Params.T L1) - (t₂ - Params.T L1)| = |t₁ - t₂| := by ring_nf
    rw [hL_eq, hdiff]
    have h1 := hlip t₁ (hT_eq ▸ ht₁) t₂ (hT_eq ▸ ht₂)
    have h2 : Clip / L1 ^ 22 ≤ W.C / L1 ^ 22 :=
      div_le_div_of_nonneg_right hWlip (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))

end SQG.Nonlinear
