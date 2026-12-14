/-
`sqg.tex`, Section 12 (`s:slow`, lines 2231–2368): exact parameter definitions,
exact algebraic cancellations, dilation-adapted strip width `ρ(t)`, and asymptotic
separation inequalities for Lemma 12.1 (`slow`).

All results proved here with 0 `sorry`s and strictly standard axioms
`[propext, Classical.choice, Quot.sound]`:
1. `slow_L_pow_le_Q`, `slow_Q_pow_le_D_pow`, `slow_const_le_Q`: master separation lemmas under
   `1 ≤ L1`, `2 ≤ j`, `Lm ≤ Params.L L1 j`.
2. `slow_basic_scales`: `𝓜 ≤ 𝓜'`, `2π N / λ ≥ 10 R_b`, and `√N ≤ D^{7/10}` (`sqg.tex` l.2233–2235).
3. `gevrey_trunc_sqrt_eq` & `gevrey_trunc_exp`: exact identity `√(d Λ₀) = Q^{15000}/10` and
   `exp(-c √(d Λ₀)) ≤ exp(-10 𝓜')` (`sqg.tex` l.2276–2278).
4. `early_strip_width_props`: `ρ(t) g(u)²/g(t)² ≤ ρ(u)` for `u ≤ t` and
   `D Q^{-42000}/L² ≤ ρ(t) ≤ D Q^{-42000}` (`sqg.tex` l.2318–2323).
5. `early_contraction_params`: `ρ(t) Λ₀ ≤ 1`, `Λ₀ < 1`, `L² Λ₁ ≤ 1`, contraction factor `≤ 1/2`,
   and `exp(-ρ(t) Λ₁ / 2) ≤ exp(-Q^{18000}/(2L²)) ≤ exp(-10 𝓜')` (`sqg.tex` l.2331–2341).
6. `Rb_mul_Lambda2_eq` & `periodization_params`: `|λ k - ξ| ≥ λ |k| / 2`, exact identity
   `R_b Λ₂ = Q^{71000}`, exponential tail bound `≤ exp(-10 𝓜')`, and prefactor bound
   `≤ Q^{75000}` (`sqg.tex` l.2348–2357).
7. `late_contraction_params`: `ρ_late Λ₂ ≤ 1`, `Q^{3000} Λ₃ ≤ 1`, contraction factor `≤ 1/2`,
   and `exp(-ρ_late Λ₃ / 2) = exp(-Q^{18000}/2) ≤ exp(-10 𝓜')` (`sqg.tex` l.2361–2367).
-/
import Sqg.Skeleton.Params

open Real Set Filter
open scoped Topology

noncomputable section

namespace SQG.Slow

/-! ### 1. Exact Section 12 parameter definitions -/

/-- `𝓜' = Q^{10001}` (`sqg.tex` line 2233; matches `Level.calM'`). -/
def calM' (L1 : ℝ) (j : ℕ) : ℝ := Params.Q L1 j ^ (10001 : ℝ)

/-- `N = ⌈D^{6/5}⌉` (`sqg.tex` line 2233). -/
def slowN (L1 : ℝ) (j : ℕ) : ℕ := ⌈Params.D L1 j ^ (6 / 5 : ℝ)⌉₊

/-- `Λ₀ = Q^{40000} / D` (`sqg.tex` line 2276). -/
def Lambda0 (L1 : ℝ) (j : ℕ) : ℝ := Params.Q L1 j ^ (40000 : ℝ) / Params.D L1 j

/-- `Λ₁ = Q^{60000} / D` (`sqg.tex` line 2317). -/
def Lambda1 (L1 : ℝ) (j : ℕ) : ℝ := Params.Q L1 j ^ (60000 : ℝ) / Params.D L1 j

/-- `Λ₂ = Q^{70000} / D` (`sqg.tex` line 2348). -/
def Lambda2 (L1 : ℝ) (j : ℕ) : ℝ := Params.Q L1 j ^ (70000 : ℝ) / Params.D L1 j

/-- `Λ₃ = Q^{90000} / D` (`sqg.tex` line 2364). -/
def Lambda3 (L1 : ℝ) (j : ℕ) : ℝ := Params.Q L1 j ^ (90000 : ℝ) / Params.D L1 j

/-- The constant late strip width `ρ_late = D / Q^{72000}` (`sqg.tex` line 2366). -/
def rhoLate (L1 : ℝ) (j : ℕ) : ℝ := Params.D L1 j / Params.Q L1 j ^ (72000 : ℝ)

/-- The dilation-adapted early strip width `ρ(t) = (D / Q^{42000}) * g(t)² / max_{u ≤ t} g(u)²`
(`sqg.tex` line 2318). -/
def rhoEarly (L1 : ℝ) (j : ℕ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Params.D L1 j / Params.Q L1 j ^ (42000 : ℝ)) *
    (g t ^ 2 / sSup ((fun u => g u ^ 2) '' Icc 0 t))

/-- Equivalence between `calM'` (`rpow`) and `Params.Q L1 j ^ (10001 : ℕ)` (`Level.calM'`). -/
theorem calM'_eq_pow (L1 : ℝ) (j : ℕ) : calM' L1 j = Params.Q L1 j ^ (10001 : ℕ) := by
  unfold calM'
  rw [← rpow_natCast]
  norm_num

/-! ### 2. Master separation lemmas under `Lm ≤ Params.L L1 j` -/

/-- `L^C ≤ η Q` whenever `Params.L L1 j ≥ Lm`. -/
theorem slow_L_pow_le_Q (C η : ℝ) (hη : 0 < η) :
    ∃ Lm : ℝ, 3 ≤ Lm ∧ ∀ (L1 : ℝ) (j : ℕ), 1 ≤ L1 → 2 ≤ j → Lm ≤ Params.L L1 j →
      Params.L L1 j ^ C ≤ η * Params.Q L1 j := by
  refine ⟨max 3 (exp (|C| + |log η| + 1)), le_max_left _ _, fun L1 j _ _ hL => ?_⟩
  have hL3 : 3 ≤ Params.L L1 j := (le_max_left _ _).trans hL
  have hLpos : 0 < Params.L L1 j := by linarith
  have hlog : |C| + |log η| + 1 ≤ log (Params.L L1 j) := by
    calc |C| + |log η| + 1 = log (exp (|C| + |log η| + 1)) := (log_exp _).symm
      _ ≤ log (Params.L L1 j) := log_le_log (exp_pos _) ((le_max_right _ _).trans hL)
  set t := log (Params.L L1 j)
  have ht0 : 0 ≤ t := by linarith [abs_nonneg C, abs_nonneg (log η)]
  have hkey : t * C ≤ log η + t ^ 2 := by
    have hCle := le_abs_self C
    have hηle := neg_abs_le (log η)
    nlinarith [mul_nonneg ht0 (sub_nonneg.2 hlog), mul_nonneg ht0 (sub_nonneg.2 hCle),
      mul_nonneg (by linarith [abs_nonneg C, abs_nonneg (log η)] : (0 : ℝ) ≤ t - 1)
        (abs_nonneg (log η))]
  calc Params.L L1 j ^ C = exp (t * C) := rpow_def_of_pos hLpos C
    _ ≤ exp (log η + t ^ 2) := exp_le_exp.mpr hkey
    _ = η * Params.Q L1 j := by rw [exp_add, exp_log hη]; rfl

/-- `Q^C ≤ η D^ε` whenever `1 ≤ L1`, `2 ≤ j`, and `Params.L L1 j ≥ Lm`. -/
theorem slow_Q_pow_le_D_pow (C ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ Lm : ℝ, 3 ≤ Lm ∧ ∀ (L1 : ℝ) (j : ℕ), 1 ≤ L1 → 2 ≤ j → Lm ≤ Params.L L1 j →
      Params.Q L1 j ^ C ≤ η * Params.D L1 j ^ ε := by
  obtain ⟨x₀, hx₀, hx⟩ :=
    Params.log_pow_le_sqrt (C * (25 / 16)) (log η) (0.001 * ε) (by positivity) 2
  refine ⟨max 3 (x₀ ^ (5 / 4 : ℝ)), le_max_left _ _, fun L1 j hL1 hj hL => ?_⟩
  have hl_eq : Params.L L1 j = Params.L L1 (j - 1) ^ (5 / 4 : ℝ) := Params.L_pred L1 j hL1 hj
  have hl_pos : 0 < Params.L L1 (j - 1) := Params.L_pos L1 (j - 1) hL1
  have hl_ge : x₀ ≤ Params.L L1 (j - 1) := by
    have hpow : x₀ ^ (5 / 4 : ℝ) ≤ Params.L L1 (j - 1) ^ (5 / 4 : ℝ) := by
      rw [← hl_eq]; exact (le_max_right _ _).trans hL
    have := rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 4 / 5)
    rw [← rpow_mul (by linarith), ← rpow_mul hl_pos.le] at this
    simpa [show (5 / 4 : ℝ) * (4 / 5) = 1 by norm_num] using this
  have hkey := hx _ hl_ge
  unfold Params.Q Params.D
  rw [← exp_mul, ← exp_mul, Params.log_L_pred L1 j hL1 hj]
  calc exp ((5 / 4 * log (Params.L L1 (j - 1))) ^ 2 * C)
      ≤ exp (log η + 0.001 * √(Params.L L1 (j - 1)) * ε) := by
        apply exp_le_exp.mpr; linarith
    _ = η * exp (0.001 * √(Params.L L1 (j - 1)) * ε) := by rw [exp_add, exp_log hη]

/-- `Params.Q L1 j` grows arbitrarily large as `Params.L L1 j → ∞`. -/
theorem slow_const_le_Q (M : ℝ) :
    ∃ Lm : ℝ, 3 ≤ Lm ∧ ∀ (L1 : ℝ) (j : ℕ), 1 ≤ L1 → 2 ≤ j → Lm ≤ Params.L L1 j →
      M ≤ Params.Q L1 j := by
  refine ⟨max 3 (exp (max 1 |M|)), le_max_left _ _, fun L1 j _ _ hL => ?_⟩
  have hlog : max 1 |M| ≤ log (Params.L L1 j) := by
    calc max 1 |M| = log (exp (max 1 |M|)) := (log_exp _).symm
      _ ≤ log (Params.L L1 j) := log_le_log (exp_pos _) ((le_max_right _ _).trans hL)
  have h1 : 1 ≤ log (Params.L L1 j) := (le_max_left _ _).trans hlog
  have h2 : |M| ≤ log (Params.L L1 j) := (le_max_right _ _).trans hlog
  have hQ : log (Params.L L1 j) ^ 2 + 1 ≤ Params.Q L1 j := add_one_le_exp _
  nlinarith [le_abs_self M, abs_nonneg M]

/-! ### 3. Basic Section 12 scale relations (`sqg.tex` lines 2233–2235) -/

/-- `𝓜 ≤ 𝓜'`, `2π N / λ ≥ 10 R_b` for `λ ≤ Q^{3000}`, and `√N ≤ D^{7/10}` (`sqg.tex` l.2233–2235). -/
theorem slow_basic_scales :
    ∃ Lm : ℝ, 3 ≤ Lm ∧ ∀ (L1 : ℝ) (j : ℕ), 1 ≤ L1 → 2 ≤ j → Lm ≤ Params.L L1 j →
      Params.calM L1 j ≤ calM' L1 j ∧
      (∀ lam : ℝ, 0 < lam → lam ≤ Params.Q L1 j ^ (3000 : ℝ) →
        10 * Params.Rb L1 j ≤ 2 * π * (slowN L1 j : ℝ) / lam) ∧
      √(slowN L1 j : ℝ) ≤ Params.D L1 j ^ (7 / 10 : ℝ) := by
  obtain ⟨Lm1, hLm1, hQD1⟩ := slow_Q_pow_le_D_pow 4000 (1 / 5) (π / 5) (by norm_num) (by positivity)
  obtain ⟨Lm2, hLm2, hQD2⟩ := slow_Q_pow_le_D_pow 0 (1 / 5) (1 / 2) (by norm_num) (by norm_num)
  refine ⟨max Lm1 Lm2, hLm1.trans (le_max_left _ _), fun L1 j hL1 hj hL => ?_⟩
  have hL_1 : Lm1 ≤ Params.L L1 j := (le_max_left _ _).trans hL
  have hL_2 : Lm2 ≤ Params.L L1 j := (le_max_right _ _).trans hL
  have hQpos : 0 < Params.Q L1 j := Params.Q_pos L1 j
  have hQ1 : 1 ≤ Params.Q L1 j := Params.one_le_Q L1 j
  have hDpos : 0 < Params.D L1 j := exp_pos _
  have hD1 : 1 ≤ Params.D L1 j := one_le_exp (by positivity)
  have hN_ge : Params.D L1 j ^ (6 / 5 : ℝ) ≤ (slowN L1 j : ℝ) := Nat.le_ceil _
  refine ⟨?_, ?_, ?_⟩
  · unfold Params.calM calM'
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
  · intro lam hlam_pos hlam_le
    rw [le_div_iff₀ hlam_pos]
    have hQD := hQD1 L1 j hL1 hj hL_1
    have hDsplit : Params.D L1 j ^ (6 / 5 : ℝ) = Params.D L1 j * Params.D L1 j ^ (1 / 5 : ℝ) := by
      rw [show (6 / 5 : ℝ) = 1 + 1 / 5 by norm_num, rpow_add hDpos, rpow_one]
    have hQ1000 : Params.Q L1 j ^ (1000 : ℕ) = Params.Q L1 j ^ (1000 : ℝ) := by
      rw [← rpow_natCast]; norm_num
    have hRb : 10 * Params.Rb L1 j * lam ≤ 10 * Params.D L1 j * Params.Q L1 j ^ (4000 : ℝ) := by
      unfold Params.Rb
      rw [hQ1000]
      have h1 : Params.D L1 j * Params.Q L1 j ^ (1000 : ℝ) * lam ≤
          Params.D L1 j * Params.Q L1 j ^ (1000 : ℝ) * Params.Q L1 j ^ (3000 : ℝ) :=
        mul_le_mul_of_nonneg_left hlam_le (by positivity)
      have h2 : Params.Q L1 j ^ (1000 : ℝ) * Params.Q L1 j ^ (3000 : ℝ) =
          Params.Q L1 j ^ (4000 : ℝ) := by
        rw [← rpow_add hQpos]; norm_num
      calc 10 * (Params.D L1 j * Params.Q L1 j ^ (1000 : ℝ)) * lam
          = 10 * (Params.D L1 j * Params.Q L1 j ^ (1000 : ℝ) * lam) := by ring
        _ ≤ 10 * (Params.D L1 j * Params.Q L1 j ^ (1000 : ℝ) * Params.Q L1 j ^ (3000 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = 10 * Params.D L1 j * (Params.Q L1 j ^ (1000 : ℝ) * Params.Q L1 j ^ (3000 : ℝ)) := by ring
        _ = 10 * Params.D L1 j * Params.Q L1 j ^ (4000 : ℝ) := by rw [h2]
    calc 10 * Params.Rb L1 j * lam
        ≤ 10 * Params.D L1 j * Params.Q L1 j ^ (4000 : ℝ) := hRb
      _ ≤ 10 * Params.D L1 j * ((π / 5) * Params.D L1 j ^ (1 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_left hQD (by positivity)
      _ = 2 * π * (Params.D L1 j * Params.D L1 j ^ (1 / 5 : ℝ)) := by ring
      _ = 2 * π * Params.D L1 j ^ (6 / 5 : ℝ) := by rw [hDsplit]
      _ ≤ 2 * π * (slowN L1 j : ℝ) := mul_le_mul_of_nonneg_left hN_ge (by positivity)
  · have hD15 : (2 : ℝ) ≤ Params.D L1 j ^ (1 / 5 : ℝ) := by
      have := hQD2 L1 j hL1 hj hL_2
      rw [rpow_zero] at this
      linarith
    have hN_le : (slowN L1 j : ℝ) ≤ 2 * Params.D L1 j ^ (6 / 5 : ℝ) := by
      have hlt : (slowN L1 j : ℝ) < Params.D L1 j ^ (6 / 5 : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hge1 : (1 : ℝ) ≤ Params.D L1 j ^ (6 / 5 : ℝ) := one_le_rpow hD1 (by norm_num)
      linarith
    have hsq : (slowN L1 j : ℝ) ≤ (Params.D L1 j ^ (7 / 10 : ℝ)) ^ 2 := by
      rw [← rpow_natCast (Params.D L1 j ^ (7 / 10 : ℝ)) 2, ← rpow_mul hDpos.le,
        show (7 / 10 : ℝ) * (2 : ℕ) = 6 / 5 + 1 / 5 by norm_num, rpow_add hDpos]
      calc (slowN L1 j : ℝ) ≤ 2 * Params.D L1 j ^ (6 / 5 : ℝ) := hN_le
        _ ≤ Params.D L1 j ^ (1 / 5 : ℝ) * Params.D L1 j ^ (6 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_right hD15 (by positivity)
        _ = Params.D L1 j ^ (6 / 5 : ℝ) * Params.D L1 j ^ (1 / 5 : ℝ) := mul_comm _ _
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

/-! ### 4. Gevrey truncation (`sqg.tex` lines 2275–2278) -/

/-- Exact identity `√(d Λ₀) = Q^{15000} / 10` (`sqg.tex` line 2278). -/
theorem gevrey_trunc_sqrt_eq (L1 : ℝ) (j : ℕ) :
    √(Params.d L1 j * Lambda0 L1 j) = Params.Q L1 j ^ (15000 : ℝ) / 10 := by
  have hQpos : 0 < Params.Q L1 j := Params.Q_pos L1 j
  have hDne : Params.D L1 j ≠ 0 := (exp_pos _).ne'
  have hprod : Params.d L1 j * Lambda0 L1 j = (Params.Q L1 j ^ (15000 : ℝ) / 10) ^ 2 := by
    unfold Params.d Params.calM Lambda0
    have h10 : Params.Q L1 j ^ (10000 : ℕ) = Params.Q L1 j ^ (10000 : ℝ) := by
      rw [← rpow_natCast]; norm_num
    have h40 : Params.Q L1 j ^ (40000 : ℝ) =
        Params.Q L1 j ^ (10000 : ℝ) * (Params.Q L1 j ^ (15000 : ℝ)) ^ 2 := by
      rw [sq, ← rpow_add hQpos, ← rpow_add hQpos]; norm_num
    rw [h10, h40]
    have hQ10ne : Params.Q L1 j ^ (10000 : ℝ) ≠ 0 := (rpow_pos_of_pos hQpos _).ne'
    field_simp
    ring
  rw [hprod, Real.sqrt_sq (by positivity)]

/-- Discarded Gevrey tail bound: for any `c > 0`, `exp(-c √(d Λ₀)) ≤ exp(-10 𝓜')` for large `L`
(`sqg.tex` line 2278). -/
theorem gevrey_trunc_exp (c : ℝ) (hc : 0 < c) :
    ∃ Lm : ℝ, 3 ≤ Lm ∧ ∀ (L1 : ℝ) (j : ℕ), 1 ≤ L1 → 2 ≤ j → Lm ≤ Params.L L1 j →
      exp (-c * √(Params.d L1 j * Lambda0 L1 j)) ≤ exp (-10 * calM' L1 j) := by
  obtain ⟨Lm, hLm, hQ⟩ := slow_const_le_Q (100 / c)
  refine ⟨Lm, hLm, fun L1 j hL1 hj hL => ?_⟩
  rw [gevrey_trunc_sqrt_eq]
  apply exp_le_exp.mpr
  have hQpos : 0 < Params.Q L1 j := Params.Q_pos L1 j
  have hQ1 : 1 ≤ Params.Q L1 j := Params.one_le_Q L1 j
  have hQ_big : 100 / c ≤ Params.Q L1 j := hQ L1 j hL1 hj hL
  have hQ_pow : Params.Q L1 j ≤ Params.Q L1 j ^ (4999 : ℝ) := by
    calc Params.Q L1 j = Params.Q L1 j ^ (1 : ℝ) := (rpow_one _).symm
      _ ≤ Params.Q L1 j ^ (4999 : ℝ) := rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
  have h100 : 100 ≤ c * Params.Q L1 j ^ (4999 : ℝ) := by
    have : 100 ≤ c * Params.Q L1 j := (div_le_iff₀ hc).1 hQ_big |> fun h => by linarith
    exact this.trans (mul_le_mul_of_nonneg_left hQ_pow hc.le)
  unfold calM'
  have hsplit : Params.Q L1 j ^ (15000 : ℝ) =
      Params.Q L1 j ^ (10001 : ℝ) * Params.Q L1 j ^ (4999 : ℝ) := by
    rw [← rpow_add hQpos]; norm_num
  rw [hsplit]
  have hmul := mul_le_mul_of_nonneg_left h100 (rpow_pos_of_pos hQpos (10001 : ℝ)).le
  linarith

/-! ### 5. Early dilation-adapted strip width & contraction parameters (`sqg.tex` l.2317–2341) -/

/-- Monotonicity under dilation `ρ(t) g(u)²/g(t)² ≤ ρ(u)` and two-sided bounds
`D Q^{-42000}/L² ≤ ρ(t) ≤ D Q^{-42000}` (`sqg.tex` line 2323). -/
theorem early_strip_width_props (L1 : ℝ) (j : ℕ) {T : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 T))
    (hg_pos : ∀ t ∈ Icc 0 T, 0 < g t)
    (hg_ratio : ∀ u t, 0 ≤ u → u ≤ t → t ≤ T → g u / g t ≤ Params.L L1 j) :
    (∀ u t, 0 ≤ u → u ≤ t → t ≤ T →
      rhoEarly L1 j g t * (g u ^ 2 / g t ^ 2) ≤ rhoEarly L1 j g u) ∧
    (∀ t ∈ Icc 0 T,
      Params.D L1 j / Params.Q L1 j ^ (42000 : ℝ) / Params.L L1 j ^ 2 ≤ rhoEarly L1 j g t ∧
      rhoEarly L1 j g t ≤ Params.D L1 j / Params.Q L1 j ^ (42000 : ℝ)) := by
  have hM_props : ∀ t ∈ Icc 0 T,
      BddAbove ((fun u => g u ^ 2) '' Icc 0 t) ∧
      ((fun u => g u ^ 2) '' Icc 0 t).Nonempty ∧
      0 < sSup ((fun u => g u ^ 2) '' Icc 0 t) ∧
      g t ^ 2 ≤ sSup ((fun u => g u ^ 2) '' Icc 0 t) ∧
      sSup ((fun u => g u ^ 2) '' Icc 0 t) ≤ Params.L L1 j ^ 2 * g t ^ 2 := by
    intro t ht
    have hcomp : IsCompact ((fun u => g u ^ 2) '' Icc 0 t) :=
      isCompact_Icc.image_of_continuousOn ((hg_cont.mono (Icc_subset_Icc le_rfl ht.2)).pow 2)
    have hbdd : BddAbove ((fun u => g u ^ 2) '' Icc 0 t) := hcomp.bddAbove
    have hne : ((fun u => g u ^ 2) '' Icc 0 t).Nonempty :=
      ⟨g t ^ 2, t, right_mem_Icc.2 ht.1, rfl⟩
    have hgt_le : g t ^ 2 ≤ sSup ((fun u => g u ^ 2) '' Icc 0 t) :=
      le_csSup hbdd ⟨t, right_mem_Icc.2 ht.1, rfl⟩
    have hM_pos : 0 < sSup ((fun u => g u ^ 2) '' Icc 0 t) :=
      lt_of_lt_of_le (sq_pos_of_pos (hg_pos t ht)) hgt_le
    have hM_upper : sSup ((fun u => g u ^ 2) '' Icc 0 t) ≤ Params.L L1 j ^ 2 * g t ^ 2 := by
      apply csSup_le hne
      rintro _ ⟨u, hu, rfl⟩
      have hrat := hg_ratio u t hu.1 hu.2 ht.2
      have hgu_pos : 0 < g u := hg_pos u ⟨hu.1, hu.2.trans ht.2⟩
      have hgt_pos : 0 < g t := hg_pos t ht
      have hgu_le : g u ≤ Params.L L1 j * g t := (div_le_iff₀ hgt_pos).1 hrat
      calc g u ^ 2 ≤ (Params.L L1 j * g t) ^ 2 := pow_le_pow_left₀ hgu_pos.le hgu_le 2
        _ = Params.L L1 j ^ 2 * g t ^ 2 := mul_pow _ _ 2
    exact ⟨hbdd, hne, hM_pos, hgt_le, hM_upper⟩
  have hC_pos : 0 < Params.D L1 j / Params.Q L1 j ^ (42000 : ℝ) :=
    div_pos (exp_pos _) (rpow_pos_of_pos (Params.Q_pos L1 j) _)
  constructor
  · intro u t hu hut htT
    obtain ⟨hbdd_t, _, hMt_pos, _, _⟩ := hM_props t ⟨hu.trans hut, htT⟩
    obtain ⟨_, hne_u, hMu_pos, _, _⟩ := hM_props u ⟨hu, hut.trans htT⟩
    have hMu_le_Mt : sSup ((fun v => g v ^ 2) '' Icc 0 u) ≤
        sSup ((fun v => g v ^ 2) '' Icc 0 t) :=
      csSup_le_csSup hbdd_t hne_u (image_mono (Icc_subset_Icc le_rfl hut))
    have hgt0 : g t ≠ 0 := (hg_pos t ⟨hu.trans hut, htT⟩).ne'
    unfold rhoEarly
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC_pos.le
    have hcancel : g t ^ 2 / sSup ((fun v => g v ^ 2) '' Icc 0 t) * (g u ^ 2 / g t ^ 2) =
        g u ^ 2 / sSup ((fun v => g v ^ 2) '' Icc 0 t) := by
      field_simp
    rw [hcancel]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hMu_pos hMu_le_Mt
  · intro t ht
    obtain ⟨_, _, hMt_pos, hgt_le, hM_upper⟩ := hM_props t ht
    unfold rhoEarly
    constructor
    · rw [div_eq_mul_inv (Params.D L1 j / Params.Q L1 j ^ (42000 : ℝ))]
      apply mul_le_mul_of_nonneg_left _ hC_pos.le
      have hL_pos : 0 < Params.L L1 j := by
        have h1 := hg_ratio t t ht.1 le_rfl ht.2
        rw [div_self (hg_pos t ht).ne'] at h1
        linarith
      rw [inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos hL_pos) hMt_pos]
      linarith
    · exact mul_le_of_le_one_right hC_pos.le ((div_le_one hMt_pos).2 hgt_le)

/-- Early contraction & projection-error bounds (`sqg.tex` lines 2331–2341). -/
theorem early_contraction_params (Ci : ℝ) :
    ∃ Lm : ℝ, 3 ≤ Lm ∧ ∀ (L1 : ℝ) (j : ℕ), 1 ≤ L1 → 2 ≤ j → Lm ≤ Params.L L1 j →
      ∀ ρ : ℝ,
        Params.D L1 j / Params.Q L1 j ^ (42000 : ℝ) / Params.L L1 j ^ 2 ≤ ρ →
        ρ ≤ Params.D L1 j / Params.Q L1 j ^ (42000 : ℝ) →
        ρ * Lambda0 L1 j ≤ 1 ∧
        Lambda0 L1 j < 1 ∧
        Params.L L1 j ^ 2 * Lambda1 L1 j ≤ 1 ∧
        Params.Q L1 j ^ Ci * (Params.L L1 j ^ 2 * Lambda1 L1 j +
          Params.D L1 j ^ (-9 / 10 : ℝ)) ≤ 1 / 2 ∧
        exp (-(ρ * Lambda1 L1 j / 2)) ≤
          exp (-(Params.Q L1 j ^ (18000 : ℝ) / (2 * Params.L L1 j ^ 2))) ∧
        exp (-(Params.Q L1 j ^ (18000 : ℝ) / (2 * Params.L L1 j ^ 2))) ≤
          exp (-10 * calM' L1 j) := by
  obtain ⟨Lm1, hLm1, hQD1⟩ := slow_Q_pow_le_D_pow 40000 1 (1 / 2) one_pos (by norm_num)
  obtain ⟨Lm2, hLm2, hQD2⟩ :=
    slow_Q_pow_le_D_pow (max Ci 0 + 60002) (9 / 10) (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨Lm3, hLm3, hLQ3⟩ := slow_L_pow_le_Q 2 (1 / 20) (by norm_num)
  refine ⟨max Lm1 (max Lm2 Lm3), hLm1.trans (le_max_left _ _),
    fun L1 j hL1 hj hL ρ hρ_lo hρ_hi => ?_⟩
  have hL_1 : Lm1 ≤ Params.L L1 j := (le_max_left _ _).trans hL
  have hL_2 : Lm2 ≤ Params.L L1 j := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL_3 : Lm3 ≤ Params.L L1 j := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hLpos : 0 < Params.L L1 j := by linarith [hLm1.trans hL_1]
  have hQpos : 0 < Params.Q L1 j := Params.Q_pos L1 j
  have hQ1 : 1 ≤ Params.Q L1 j := Params.one_le_Q L1 j
  have hDpos : 0 < Params.D L1 j := exp_pos _
  have hD1 : 1 ≤ Params.D L1 j := one_le_exp (by positivity)
  have hDne : Params.D L1 j ≠ 0 := hDpos.ne'
  have hL2_le_Q : 20 * Params.L L1 j ^ 2 ≤ Params.Q L1 j := by
    have := hLQ3 L1 j hL1 hj hL_3
    rw [rpow_ofNat] at this
    linarith
  have hL2_le_Q1 : Params.L L1 j ^ 2 ≤ Params.Q L1 j := by linarith
  have hD_ge : Params.D L1 j ^ (9 / 10 : ℝ) ≤ Params.D L1 j := by
    calc Params.D L1 j ^ (9 / 10 : ℝ) ≤ Params.D L1 j ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      _ = Params.D L1 j := rpow_one _
  -- 1. `ρ * Λ₀ ≤ Q^{-2000} ≤ 1`
  have h1 : ρ * Lambda0 L1 j ≤ 1 := by
    have hmul : ρ * Lambda0 L1 j ≤ (Params.D L1 j / Params.Q L1 j ^ (42000 : ℝ)) * Lambda0 L1 j :=
      mul_le_mul_of_nonneg_right hρ_hi (by unfold Lambda0; positivity)
    have hsimp : (Params.D L1 j / Params.Q L1 j ^ (42000 : ℝ)) * Lambda0 L1 j =
        1 / Params.Q L1 j ^ (2000 : ℝ) := by
      unfold Lambda0
      have hp : Params.Q L1 j ^ (42000 : ℝ) =
          Params.Q L1 j ^ (40000 : ℝ) * Params.Q L1 j ^ (2000 : ℝ) := by
        rw [← rpow_add hQpos]; norm_num
      have h40ne : Params.Q L1 j ^ (40000 : ℝ) ≠ 0 := (rpow_pos_of_pos hQpos _).ne'
      have h20ne : Params.Q L1 j ^ (2000 : ℝ) ≠ 0 := (rpow_pos_of_pos hQpos _).ne'
      rw [hp]; field_simp
    rw [hsimp] at hmul
    exact hmul.trans (div_le_one_of_le₀ (one_le_rpow hQ1 (by norm_num)) (by positivity))
  -- 2. `Λ₀ < 1`
  have h2 : Lambda0 L1 j < 1 := by
    unfold Lambda0
    rw [div_lt_one hDpos]
    have hqd := hQD1 L1 j hL1 hj hL_1
    rw [rpow_one] at hqd
    linarith
  -- 3 & 4. `L² Λ₁ ≤ 1` and `Q^{Ci} * (L² Λ₁ + D^{-9/10}) ≤ 1/2`
  have hQD := hQD2 L1 j hL1 hj hL_2
  have hCi_le : Params.Q L1 j ^ Ci ≤ Params.Q L1 j ^ (max Ci 0) :=
    rpow_le_rpow_of_exponent_le hQ1 (le_max_left _ _)
  have hL2Q : Params.L L1 j ^ 2 * Params.Q L1 j ^ (60000 : ℝ) ≤ Params.Q L1 j ^ (60002 : ℝ) := by
    calc Params.L L1 j ^ 2 * Params.Q L1 j ^ (60000 : ℝ)
        ≤ Params.Q L1 j ^ (1 : ℝ) * Params.Q L1 j ^ (60000 : ℝ) := by
          rw [rpow_one]; exact mul_le_mul_of_nonneg_right hL2_le_Q1 (by positivity)
      _ = Params.Q L1 j ^ (60001 : ℝ) := by rw [← rpow_add hQpos]; norm_num
      _ ≤ Params.Q L1 j ^ (60002 : ℝ) := rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
  have h3 : Params.L L1 j ^ 2 * Lambda1 L1 j ≤ 1 := by
    unfold Lambda1
    rw [mul_div_assoc', div_le_one hDpos]
    have hnum : Params.L L1 j ^ 2 * Params.Q L1 j ^ (60000 : ℝ) ≤
        Params.Q L1 j ^ (max Ci 0 + 60002) :=
      hL2Q.trans (rpow_le_rpow_of_exponent_le hQ1 (by linarith [le_max_right Ci 0]))
    linarith [hnum.trans hQD]
  have h4 : Params.Q L1 j ^ Ci * (Params.L L1 j ^ 2 * Lambda1 L1 j +
      Params.D L1 j ^ (-9 / 10 : ℝ)) ≤ 1 / 2 := by
    have ht1 : Params.Q L1 j ^ Ci * (Params.L L1 j ^ 2 * Lambda1 L1 j) ≤ 1 / 4 := by
      unfold Lambda1
      rw [mul_div_assoc', mul_div_assoc', div_le_iff₀ hDpos]
      have hnum : Params.Q L1 j ^ Ci * (Params.L L1 j ^ 2 * Params.Q L1 j ^ (60000 : ℝ)) ≤
          Params.Q L1 j ^ (max Ci 0 + 60002) := by
        calc Params.Q L1 j ^ Ci * (Params.L L1 j ^ 2 * Params.Q L1 j ^ (60000 : ℝ))
            ≤ Params.Q L1 j ^ (max Ci 0) * Params.Q L1 j ^ (60002 : ℝ) :=
              mul_le_mul hCi_le hL2Q (by positivity) (by positivity)
          _ = Params.Q L1 j ^ (max Ci 0 + 60002) := (rpow_add hQpos _ _).symm
      calc Params.Q L1 j ^ Ci * (Params.L L1 j ^ 2 * Params.Q L1 j ^ (60000 : ℝ))
          ≤ Params.Q L1 j ^ (max Ci 0 + 60002) := hnum
        _ ≤ (1 / 4) * Params.D L1 j ^ (9 / 10 : ℝ) := hQD
        _ ≤ (1 / 4) * Params.D L1 j := mul_le_mul_of_nonneg_left hD_ge (by norm_num)
    have ht2 : Params.Q L1 j ^ Ci * Params.D L1 j ^ (-9 / 10 : ℝ) ≤ 1 / 4 := by
      have hQle : Params.Q L1 j ^ Ci ≤ Params.Q L1 j ^ (max Ci 0 + 60002) :=
        rpow_le_rpow_of_exponent_le hQ1 (by linarith [le_max_left Ci 0])
      have hrew : Params.D L1 j ^ (-9 / 10 : ℝ) = (Params.D L1 j ^ (9 / 10 : ℝ))⁻¹ := by
        rw [show (-9 / 10 : ℝ) = -(9 / 10 : ℝ) by norm_num, rpow_neg hDpos.le]
      rw [hrew, ← div_eq_mul_inv, div_le_iff₀ (rpow_pos_of_pos hDpos _)]
      exact hQle.trans hQD
    rw [mul_add]; linarith
  -- 5 & 6. Exponential projection error bounds
  have h5 : exp (-(ρ * Lambda1 L1 j / 2)) ≤
      exp (-(Params.Q L1 j ^ (18000 : ℝ) / (2 * Params.L L1 j ^ 2))) := by
    apply exp_le_exp.mpr
    have hmul : (Params.D L1 j / Params.Q L1 j ^ (42000 : ℝ) / Params.L L1 j ^ 2) * Lambda1 L1 j ≤
        ρ * Lambda1 L1 j :=
      mul_le_mul_of_nonneg_right hρ_lo (by unfold Lambda1; positivity)
    have hsimp : (Params.D L1 j / Params.Q L1 j ^ (42000 : ℝ) / Params.L L1 j ^ 2) *
        Lambda1 L1 j / 2 = Params.Q L1 j ^ (18000 : ℝ) / (2 * Params.L L1 j ^ 2) := by
      unfold Lambda1
      have hp : Params.Q L1 j ^ (60000 : ℝ) =
          Params.Q L1 j ^ (42000 : ℝ) * Params.Q L1 j ^ (18000 : ℝ) := by
        rw [← rpow_add hQpos]; norm_num
      have h42ne : Params.Q L1 j ^ (42000 : ℝ) ≠ 0 := (rpow_pos_of_pos hQpos _).ne'
      have hL2ne : Params.L L1 j ^ 2 ≠ 0 := pow_ne_zero _ hLpos.ne'
      rw [hp]; field_simp
    linarith
  have h6 : exp (-(Params.Q L1 j ^ (18000 : ℝ) / (2 * Params.L L1 j ^ 2))) ≤
      exp (-10 * calM' L1 j) := by
    apply exp_le_exp.mpr
    unfold calM'
    have hQ_ge : Params.Q L1 j ≤ Params.Q L1 j ^ (7999 : ℝ) := by
      calc Params.Q L1 j = Params.Q L1 j ^ (1 : ℝ) := (rpow_one _).symm
        _ ≤ Params.Q L1 j ^ (7999 : ℝ) := rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
    have hsplit : Params.Q L1 j ^ (18000 : ℝ) =
        Params.Q L1 j ^ (10001 : ℝ) * Params.Q L1 j ^ (7999 : ℝ) := by
      rw [← rpow_add hQpos]; norm_num
    have h20 : 10 * Params.Q L1 j ^ (10001 : ℝ) * (2 * Params.L L1 j ^ 2) ≤
        Params.Q L1 j ^ (18000 : ℝ) := by
      rw [hsplit]
      calc 10 * Params.Q L1 j ^ (10001 : ℝ) * (2 * Params.L L1 j ^ 2)
          = Params.Q L1 j ^ (10001 : ℝ) * (20 * Params.L L1 j ^ 2) := by ring
        _ ≤ Params.Q L1 j ^ (10001 : ℝ) * Params.Q L1 j :=
            mul_le_mul_of_nonneg_left hL2_le_Q (by positivity)
        _ ≤ Params.Q L1 j ^ (10001 : ℝ) * Params.Q L1 j ^ (7999 : ℝ) :=
            mul_le_mul_of_nonneg_left hQ_ge (by positivity)
    have hdiv : 10 * Params.Q L1 j ^ (10001 : ℝ) ≤
        Params.Q L1 j ^ (18000 : ℝ) / (2 * Params.L L1 j ^ 2) :=
      (le_div_iff₀ (by positivity)).2 h20
    linarith
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ### 6. Periodization tail & prefactor parameters (`sqg.tex` lines 2348–2357) -/

/-- Exact identity `R_b · Λ₂ = Q^{71000}` (`sqg.tex` line 2357). -/
theorem Rb_mul_Lambda2_eq (L1 : ℝ) (j : ℕ) :
    Params.Rb L1 j * Lambda2 L1 j = Params.Q L1 j ^ (71000 : ℝ) := by
  unfold Params.Rb Lambda2
  have hQpos : 0 < Params.Q L1 j := Params.Q_pos L1 j
  have hDne : Params.D L1 j ≠ 0 := (exp_pos _).ne'
  have h1000 : Params.Q L1 j ^ (1000 : ℕ) = Params.Q L1 j ^ (1000 : ℝ) := by
    rw [← rpow_natCast]; norm_num
  have h71 : Params.Q L1 j ^ (71000 : ℝ) =
      Params.Q L1 j ^ (1000 : ℝ) * Params.Q L1 j ^ (70000 : ℝ) := by
    rw [← rpow_add hQpos]; norm_num
  rw [h1000, h71]; field_simp

/-- Periodization tail separation `|λ k - ξ| ≥ λ |k| / 2`, exponential tail bound `≤ exp(-10 𝓜')`,
and prefactor bound `Q^{3000} R_b (Λ₂ + 1/N) ≤ Q^{75000}` (`sqg.tex` lines 2352–2357). -/
theorem periodization_params (lamlo c : ℝ) (hlamlo : 0 < lamlo) (hc : 0 < c) :
    ∃ Lm : ℝ, 3 ≤ Lm ∧ ∀ (L1 : ℝ) (j : ℕ), 1 ≤ L1 → 2 ≤ j → Lm ≤ Params.L L1 j →
      (∀ lam k ξ : ℝ, lamlo ≤ lam → |ξ| ≤ Params.L L1 j ^ 2 * Lambda1 L1 j →
        Lambda2 L1 j ≤ |k| → lam * |k| / 2 ≤ |lam * k - ξ|) ∧
      exp (-c * √(Params.Rb L1 j * (lamlo * Lambda2 L1 j / 2))) ≤ exp (-10 * calM' L1 j) ∧
      Params.Q L1 j ^ (3000 : ℝ) * Params.Rb L1 j * (Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) ≤
        Params.Q L1 j ^ (75000 : ℝ) := by
  obtain ⟨Lm1, hLm1, hLQ1⟩ := slow_L_pow_le_Q 2 (lamlo / 2) (by positivity)
  obtain ⟨Lm2, hLm2, hQ2⟩ := slow_const_le_Q (200 / (c ^ 2 * lamlo))
  obtain ⟨Lm3, hLm3, hQ3⟩ := slow_const_le_Q 2
  refine ⟨max Lm1 (max Lm2 Lm3), hLm1.trans (le_max_left _ _), fun L1 j hL1 hj hL => ?_⟩
  have hL_1 : Lm1 ≤ Params.L L1 j := (le_max_left _ _).trans hL
  have hL_2 : Lm2 ≤ Params.L L1 j := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL_3 : Lm3 ≤ Params.L L1 j := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hQpos : 0 < Params.Q L1 j := Params.Q_pos L1 j
  have hQ1 : 1 ≤ Params.Q L1 j := Params.one_le_Q L1 j
  have hQ2_ge : (2 : ℝ) ≤ Params.Q L1 j := hQ3 L1 j hL1 hj hL_3
  have hDpos : 0 < Params.D L1 j := exp_pos _
  have hD1 : 1 ≤ Params.D L1 j := one_le_exp (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · intro lam k ξ hlam hξ hk
    have hL2 : Params.L L1 j ^ 2 ≤ (lamlo / 2) * Params.Q L1 j := by
      have := hLQ1 L1 j hL1 hj hL_1; rwa [rpow_ofNat] at this
    have hL2_10000 : Params.L L1 j ^ 2 ≤ (lamlo / 2) * Params.Q L1 j ^ (10000 : ℝ) := by
      have hQp : Params.Q L1 j ≤ Params.Q L1 j ^ (10000 : ℝ) := by
        calc Params.Q L1 j = Params.Q L1 j ^ (1 : ℝ) := (rpow_one _).symm
          _ ≤ Params.Q L1 j ^ (10000 : ℝ) := rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
      exact hL2.trans (mul_le_mul_of_nonneg_left hQp (by positivity))
    have hξ_bd : |ξ| ≤ lam * |k| / 2 := by
      calc |ξ| ≤ Params.L L1 j ^ 2 * Lambda1 L1 j := hξ
        _ ≤ ((lamlo / 2) * Params.Q L1 j ^ (10000 : ℝ)) * Lambda1 L1 j :=
            mul_le_mul_of_nonneg_right hL2_10000 (by unfold Lambda1; positivity)
        _ = (lamlo / 2) * Lambda2 L1 j := by
            unfold Lambda1 Lambda2
            have hp : Params.Q L1 j ^ (70000 : ℝ) =
                Params.Q L1 j ^ (10000 : ℝ) * Params.Q L1 j ^ (60000 : ℝ) := by
              rw [← rpow_add hQpos]; norm_num
            rw [hp]; ring
        _ ≤ (lam / 2) * |k| :=
            mul_le_mul (by linarith) hk (by unfold Lambda2; positivity) (by linarith)
        _ = lam * |k| / 2 := by ring
    have hrev : |lam * k| - |ξ| ≤ |lam * k - ξ| := abs_sub_abs_le_abs_sub (lam * k) ξ
    rw [abs_mul, abs_of_pos (lt_of_lt_of_le hlamlo hlam)] at hrev
    linarith
  · apply exp_le_exp.mpr
    have hrew : Params.Rb L1 j * (lamlo * Lambda2 L1 j / 2) =
        (lamlo / 2) * Params.Q L1 j ^ (71000 : ℝ) := by
      rw [← Rb_mul_Lambda2_eq L1 j]; ring
    rw [hrew]
    unfold calM'
    have hsq : (10 * Params.Q L1 j ^ (10001 : ℝ)) ^ 2 ≤
        (c * √((lamlo / 2) * Params.Q L1 j ^ (71000 : ℝ))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hQ_big : 200 / (c ^ 2 * lamlo) ≤ Params.Q L1 j := hQ2 L1 j hL1 hj hL_2
      have h200 : 200 ≤ c ^ 2 * lamlo * Params.Q L1 j :=
        (div_le_iff₀ (by positivity)).1 hQ_big |> fun h => by linarith
      have hQp : Params.Q L1 j ≤ Params.Q L1 j ^ (50998 : ℝ) := by
        calc Params.Q L1 j = Params.Q L1 j ^ (1 : ℝ) := (rpow_one _).symm
          _ ≤ Params.Q L1 j ^ (50998 : ℝ) := rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
      have hsplit : Params.Q L1 j ^ (71000 : ℝ) =
          (Params.Q L1 j ^ (10001 : ℝ)) ^ 2 * Params.Q L1 j ^ (50998 : ℝ) := by
        rw [sq, ← rpow_add hQpos, ← rpow_add hQpos]; norm_num
      rw [hsplit]
      have h100 : 100 ≤ c ^ 2 * (lamlo / 2) * Params.Q L1 j ^ (50998 : ℝ) := by
        have : 200 ≤ c ^ 2 * lamlo * Params.Q L1 j ^ (50998 : ℝ) :=
          h200.trans (mul_le_mul_of_nonneg_left hQp (by positivity))
        linarith
      have hmul := mul_le_mul_of_nonneg_left h100
        (sq_nonneg (Params.Q L1 j ^ (10001 : ℝ)))
      linarith
    have hle := abs_le_of_sq_le_sq hsq (by positivity)
    rw [abs_of_nonneg (by positivity)] at hle
    linarith
  · have hRb_N : Params.Rb L1 j * (1 / (slowN L1 j : ℝ)) ≤ Params.Q L1 j ^ (1000 : ℝ) := by
      have hD_le_N : Params.D L1 j ≤ (slowN L1 j : ℝ) := by
        calc Params.D L1 j = Params.D L1 j ^ (1 : ℝ) := (rpow_one _).symm
          _ ≤ Params.D L1 j ^ (6 / 5 : ℝ) := rpow_le_rpow_of_exponent_le hD1 (by norm_num)
          _ ≤ (slowN L1 j : ℝ) := Nat.le_ceil _
      have hN_pos : (0 : ℝ) < slowN L1 j := lt_of_lt_of_le hDpos hD_le_N
      unfold Params.Rb
      have h1000 : Params.Q L1 j ^ (1000 : ℕ) = Params.Q L1 j ^ (1000 : ℝ) := by
        rw [← rpow_natCast]; norm_num
      rw [h1000, mul_one_div, div_le_iff₀ hN_pos]
      calc Params.D L1 j * Params.Q L1 j ^ (1000 : ℝ)
          ≤ (slowN L1 j : ℝ) * Params.Q L1 j ^ (1000 : ℝ) :=
            mul_le_mul_of_nonneg_right hD_le_N (by positivity)
        _ = Params.Q L1 j ^ (1000 : ℝ) * (slowN L1 j : ℝ) := mul_comm _ _
    have hsum : Params.Rb L1 j * (Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) ≤
        2 * Params.Q L1 j ^ (71000 : ℝ) := by
      rw [mul_add, Rb_mul_Lambda2_eq]
      have h1000 : Params.Q L1 j ^ (1000 : ℝ) ≤ Params.Q L1 j ^ (71000 : ℝ) :=
        rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
      linarith
    calc Params.Q L1 j ^ (3000 : ℝ) * Params.Rb L1 j * (Lambda2 L1 j + 1 / (slowN L1 j : ℝ))
        = Params.Q L1 j ^ (3000 : ℝ) * (Params.Rb L1 j * (Lambda2 L1 j + 1 / (slowN L1 j : ℝ))) := by
          ring
      _ ≤ Params.Q L1 j ^ (3000 : ℝ) * (2 * Params.Q L1 j ^ (71000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ Params.Q L1 j ^ (3000 : ℝ) * (Params.Q L1 j ^ (1 : ℝ) * Params.Q L1 j ^ (71000 : ℝ)) := by
          rw [rpow_one]; gcongr
      _ = Params.Q L1 j ^ (74001 : ℝ) := by
          rw [← rpow_add hQpos, ← rpow_add hQpos]; norm_num
      _ ≤ Params.Q L1 j ^ (75000 : ℝ) := rpow_le_rpow_of_exponent_le hQ1 (by norm_num)

/-! ### 7. Late contraction & projection-error parameters (`sqg.tex` lines 2361–2367) -/

/-- Exact late parameter inequalities: `ρ_late Λ₂ ≤ 1`, `Q^{3000} Λ₃ ≤ 1`, contraction factor `≤ 1/2`,
and `exp(-ρ_late Λ₃ / 2) = exp(-Q^{18000}/2) ≤ exp(-10 𝓜')` (`sqg.tex` lines 2361–2367). -/
theorem late_contraction_params (Ci : ℝ) :
    ∃ Lm : ℝ, 3 ≤ Lm ∧ ∀ (L1 : ℝ) (j : ℕ), 1 ≤ L1 → 2 ≤ j → Lm ≤ Params.L L1 j →
      rhoLate L1 j * Lambda2 L1 j ≤ 1 ∧
      Params.Q L1 j ^ (3000 : ℝ) * Lambda3 L1 j ≤ 1 ∧
      Params.Q L1 j ^ Ci * (Params.Q L1 j ^ (3000 : ℝ) * Lambda3 L1 j +
        Params.D L1 j ^ (-9 / 10 : ℝ)) ≤ 1 / 2 ∧
      exp (-(rhoLate L1 j * Lambda3 L1 j / 2)) = exp (-(Params.Q L1 j ^ (18000 : ℝ) / 2)) ∧
      exp (-(Params.Q L1 j ^ (18000 : ℝ) / 2)) ≤ exp (-10 * calM' L1 j) := by
  obtain ⟨Lm1, hLm1, hQD1⟩ :=
    slow_Q_pow_le_D_pow (max Ci 0 + 93000) (9 / 10) (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨Lm2, hLm2, hQ2⟩ := slow_const_le_Q 20
  refine ⟨max Lm1 Lm2, hLm1.trans (le_max_left _ _), fun L1 j hL1 hj hL => ?_⟩
  have hL_1 : Lm1 ≤ Params.L L1 j := (le_max_left _ _).trans hL
  have hL_2 : Lm2 ≤ Params.L L1 j := (le_max_right _ _).trans hL
  have hQpos : 0 < Params.Q L1 j := Params.Q_pos L1 j
  have hQ1 : 1 ≤ Params.Q L1 j := Params.one_le_Q L1 j
  have hQ20 : 20 ≤ Params.Q L1 j := hQ2 L1 j hL1 hj hL_2
  have hDpos : 0 < Params.D L1 j := exp_pos _
  have hD1 : 1 ≤ Params.D L1 j := one_le_exp (by positivity)
  have hDne : Params.D L1 j ≠ 0 := hDpos.ne'
  have hQD := hQD1 L1 j hL1 hj hL_1
  have hD_ge : Params.D L1 j ^ (9 / 10 : ℝ) ≤ Params.D L1 j := by
    calc Params.D L1 j ^ (9 / 10 : ℝ) ≤ Params.D L1 j ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      _ = Params.D L1 j := rpow_one _
  have h1 : rhoLate L1 j * Lambda2 L1 j ≤ 1 := by
    unfold rhoLate Lambda2
    have hp : Params.Q L1 j ^ (72000 : ℝ) =
        Params.Q L1 j ^ (70000 : ℝ) * Params.Q L1 j ^ (2000 : ℝ) := by
      rw [← rpow_add hQpos]; norm_num
    have h70ne : Params.Q L1 j ^ (70000 : ℝ) ≠ 0 := (rpow_pos_of_pos hQpos _).ne'
    have h20ne : Params.Q L1 j ^ (2000 : ℝ) ≠ 0 := (rpow_pos_of_pos hQpos _).ne'
    have hsimp : Params.D L1 j / Params.Q L1 j ^ (72000 : ℝ) *
        (Params.Q L1 j ^ (70000 : ℝ) / Params.D L1 j) = 1 / Params.Q L1 j ^ (2000 : ℝ) := by
      rw [hp]; field_simp
    rw [hsimp]
    exact div_le_one_of_le₀ (one_le_rpow hQ1 (by norm_num)) (by positivity)
  have h2 : Params.Q L1 j ^ (3000 : ℝ) * Lambda3 L1 j ≤ 1 := by
    unfold Lambda3
    rw [mul_div_assoc', ← rpow_add hQpos, div_le_one hDpos]
    have hpow : Params.Q L1 j ^ ((3000 : ℝ) + 90000) ≤ Params.Q L1 j ^ (max Ci 0 + 93000) :=
      rpow_le_rpow_of_exponent_le hQ1 (by linarith [le_max_right Ci 0])
    linarith [hpow.trans hQD]
  have h3 : Params.Q L1 j ^ Ci * (Params.Q L1 j ^ (3000 : ℝ) * Lambda3 L1 j +
      Params.D L1 j ^ (-9 / 10 : ℝ)) ≤ 1 / 2 := by
    have ht1 : Params.Q L1 j ^ Ci * (Params.Q L1 j ^ (3000 : ℝ) * Lambda3 L1 j) ≤ 1 / 4 := by
      unfold Lambda3
      rw [mul_div_assoc', ← rpow_add hQpos, mul_div_assoc', ← rpow_add hQpos, div_le_iff₀ hDpos]
      have hnum : Params.Q L1 j ^ (Ci + (3000 + 90000)) ≤ Params.Q L1 j ^ (max Ci 0 + 93000) :=
        rpow_le_rpow_of_exponent_le hQ1 (by linarith [le_max_left Ci 0])
      calc Params.Q L1 j ^ (Ci + (3000 + 90000))
          ≤ Params.Q L1 j ^ (max Ci 0 + 93000) := hnum
        _ ≤ (1 / 4) * Params.D L1 j ^ (9 / 10 : ℝ) := hQD
        _ ≤ (1 / 4) * Params.D L1 j := mul_le_mul_of_nonneg_left hD_ge (by norm_num)
    have ht2 : Params.Q L1 j ^ Ci * Params.D L1 j ^ (-9 / 10 : ℝ) ≤ 1 / 4 := by
      have hQle : Params.Q L1 j ^ Ci ≤ Params.Q L1 j ^ (max Ci 0 + 93000) :=
        rpow_le_rpow_of_exponent_le hQ1 (by linarith [le_max_left Ci 0])
      have hrew : Params.D L1 j ^ (-9 / 10 : ℝ) = (Params.D L1 j ^ (9 / 10 : ℝ))⁻¹ := by
        rw [show (-9 / 10 : ℝ) = -(9 / 10 : ℝ) by norm_num, rpow_neg hDpos.le]
      rw [hrew, ← div_eq_mul_inv, div_le_iff₀ (rpow_pos_of_pos hDpos _)]
      exact hQle.trans hQD
    rw [mul_add]; linarith
  have h4 : exp (-(rhoLate L1 j * Lambda3 L1 j / 2)) = exp (-(Params.Q L1 j ^ (18000 : ℝ) / 2)) := by
    congr 2
    unfold rhoLate Lambda3
    have hp : Params.Q L1 j ^ (90000 : ℝ) =
        Params.Q L1 j ^ (72000 : ℝ) * Params.Q L1 j ^ (18000 : ℝ) := by
      rw [← rpow_add hQpos]; norm_num
    have h72ne : Params.Q L1 j ^ (72000 : ℝ) ≠ 0 := (rpow_pos_of_pos hQpos _).ne'
    rw [hp]; field_simp
  have h5 : exp (-(Params.Q L1 j ^ (18000 : ℝ) / 2)) ≤ exp (-10 * calM' L1 j) := by
    apply exp_le_exp.mpr
    unfold calM'
    have hQp : 20 ≤ Params.Q L1 j ^ (7999 : ℝ) := hQ20.trans (by
      calc Params.Q L1 j = Params.Q L1 j ^ (1 : ℝ) := (rpow_one _).symm
        _ ≤ Params.Q L1 j ^ (7999 : ℝ) := rpow_le_rpow_of_exponent_le hQ1 (by norm_num))
    have hsplit : Params.Q L1 j ^ (18000 : ℝ) =
        Params.Q L1 j ^ (10001 : ℝ) * Params.Q L1 j ^ (7999 : ℝ) := by
      rw [← rpow_add hQpos]; norm_num
    rw [hsplit]
    have hmul := mul_le_mul_of_nonneg_left hQp (rpow_pos_of_pos hQpos (10001 : ℝ)).le
    linarith
  exact ⟨h1, h2, h3, h4, h5⟩

end SQG.Slow
