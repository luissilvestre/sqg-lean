/-
Elementary asymptotic facts for the numbers of Section 2.2 of `sqg.tex`, in terms of one
large number `L`:  `Q = exp((log L)²)` dominates every power of `L`, and
`ρ = exp(-L^{1/10})` is smaller than every negative power of `L` and of `Q`.
-/
import Mathlib

open Real Filter

namespace SQG.Stretch

private theorem pow_eq_exp {L : ℝ} (hL : 0 < L) (m : ℕ) : L ^ m = exp (m * log L) := by
  rw [exp_natCast_mul, exp_log hL]

private theorem Qpow_eq_exp (L : ℝ) (k : ℕ) : exp (log L ^ 2) ^ k = exp (k * log L ^ 2) := by
  rw [exp_natCast_mul]

private theorem le_exp_abs (C : ℝ) : C ≤ exp |C| :=
  (le_abs_self C).trans (by linarith [add_one_le_exp |C|])

/-- `C L^m ≤ Q` for large `L`. -/
theorem ev_poly_le_Q (C : ℝ) (m : ℕ) : ∀ᶠ L : ℝ in atTop, C * L ^ m ≤ exp (log L ^ 2) := by
  filter_upwards [eventually_ge_atTop (exp (m + |C| + 1))] with L hL
  have hLpos : 0 < L := lt_of_lt_of_le (exp_pos _) hL
  have hx : (m : ℝ) + |C| + 1 ≤ log L := (le_log_iff_exp_le hLpos).mpr hL
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hC0 := abs_nonneg C
  calc C * L ^ m ≤ exp |C| * L ^ m := mul_le_mul_of_nonneg_right (le_exp_abs C) (by positivity)
    _ = exp (|C| + m * log L) := by rw [pow_eq_exp hLpos, exp_add]
    _ ≤ exp (log L ^ 2) := exp_le_exp.mpr (by
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ log L - (m + |C| + 1))
          (by linarith : (0 : ℝ) ≤ log L),
          mul_nonneg (by linarith : (0 : ℝ) ≤ |C| + 1) (by linarith : (0 : ℝ) ≤ log L - 1)])

/-- `C L^m Q^k ρ ≤ 1` for large `L`. -/
theorem ev_poly_Q_rho (C : ℝ) (m k : ℕ) :
    ∀ᶠ L : ℝ in atTop, C * L ^ m * exp (log L ^ 2) ^ k * exp (-L ^ (1 / 10 : ℝ)) ≤ 1 := by
  filter_upwards [eventually_ge_atTop (exp (27000 * (|C| + m + k) + 1))] with L hL
  have hLpos : 0 < L := lt_of_lt_of_le (exp_pos _) hL
  have hx : 27000 * (|C| + m + k) + 1 ≤ log L := (le_log_iff_exp_le hLpos).mpr hL
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hC0 := abs_nonneg C
  have hx1 : 1 ≤ log L := by nlinarith
  have hrp : L ^ (1 / 10 : ℝ) = exp (log L / 10) := by
    rw [rpow_def_of_pos hLpos]; congr 1; ring
  have hcube : (log L / 30) ^ 3 ≤ exp (log L / 10) := by
    have e : exp (log L / 10) = exp (log L / 30) ^ 3 := by
      rw [← exp_natCast_mul]; congr 1; push_cast; ring
    rw [e]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (log L / 30)]) 3
  have hD : (0 : ℝ) ≤ |C| + m + k := by positivity
  have hmain : |C| + m * log L + k * log L ^ 2 ≤ exp (log L / 10) := by
    refine le_trans ?_ hcube
    have h1 : |C| + m * log L + k * log L ^ 2 ≤ (|C| + m + k) * log L ^ 2 := by
      have a1 : log L ≤ log L ^ 2 := by nlinarith
      have a2 : (1 : ℝ) ≤ log L ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left a1 hm0, mul_le_mul_of_nonneg_left a2 hC0]
    have h2 : (|C| + m + k) * log L ^ 2 ≤ (log L / 30) ^ 3 := by
      have a3 : (0 : ℝ) ≤ log L ^ 2 := by positivity
      have e : (log L / 30) ^ 3 = (log L / 27000) * log L ^ 2 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by linarith) a3
    exact h1.trans h2
  have hLm : (0 : ℝ) ≤ L ^ m := by positivity
  calc C * L ^ m * exp (log L ^ 2) ^ k * exp (-L ^ (1 / 10 : ℝ))
      ≤ exp |C| * L ^ m * exp (log L ^ 2) ^ k * exp (-L ^ (1 / 10 : ℝ)) := by
        gcongr; exact le_exp_abs C
    _ = exp (|C| + m * log L + k * log L ^ 2 - exp (log L / 10)) := by
        rw [pow_eq_exp hLpos, Qpow_eq_exp, hrp, ← exp_add, ← exp_add, ← exp_add]
        congr 1
    _ ≤ exp 0 := exp_le_exp.mpr (by linarith)
    _ = 1 := exp_zero

/-- `(log Q)² = (log L)⁴ ≤ L` for large `L`. -/
theorem ev_logQ_sq_le : ∀ᶠ L : ℝ in atTop, log (exp (log L ^ 2)) ^ 2 ≤ L := by
  filter_upwards [eventually_ge_atTop (exp 3125)] with L hL
  have hLpos : 0 < L := lt_of_lt_of_le (exp_pos _) hL
  have hx : 3125 ≤ log L := (le_log_iff_exp_le hLpos).mpr hL
  rw [log_exp]
  have e : L = exp (log L / 5) ^ 5 := by
    rw [← exp_natCast_mul]
    have : ((5 : ℕ) : ℝ) * (log L / 5) = log L := by push_cast; ring
    rw [this, exp_log hLpos]
  have h1 : (log L / 5) ^ 5 ≤ exp (log L / 5) ^ 5 :=
    pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (log L / 5)]) 5
  have h2 : (log L ^ 2) ^ 2 ≤ (log L / 5) ^ 5 := by
    have e2 : (log L / 5) ^ 5 = (log L / 3125) * (log L ^ 2) ^ 2 := by ring
    rw [e2]
    have : (0 : ℝ) ≤ (log L ^ 2) ^ 2 := by positivity
    nlinarith
  calc (log L ^ 2) ^ 2 ≤ (log L / 5) ^ 5 := h2
    _ ≤ exp (log L / 5) ^ 5 := h1
    _ = L := e.symm

/-- `1 ≤ log L` for large `L`. -/
theorem ev_log_ge (c : ℝ) : ∀ᶠ L : ℝ in atTop, 0 < L ∧ c ≤ log L := by
  filter_upwards [eventually_ge_atTop (exp c)] with L hL
  have hLpos : 0 < L := lt_of_lt_of_le (exp_pos _) hL
  exact ⟨hLpos, (le_log_iff_exp_le hLpos).mpr hL⟩

/-- `L e^{-c L^{4/5}} ≤ 1` for large `L`. -/
theorem ev_exp_small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, L * exp (-(c * L ^ (4 / 5 : ℝ))) ≤ 1 := by
  filter_upwards [eventually_ge_atTop (exp (25 / (4 * c) + 1))] with L hL
  have hLpos : 0 < L := lt_of_lt_of_le (exp_pos _) hL
  have hx : 25 / (4 * c) + 1 ≤ log L := (le_log_iff_exp_le hLpos).mpr hL
  have hx0 : 0 < log L := by
    have : 0 < 25 / (4 * c) := by positivity
    linarith
  have hrp : L ^ (4 / 5 : ℝ) = exp (2 * log L / 5) ^ 2 := by
    rw [rpow_def_of_pos hLpos, ← exp_natCast_mul]; congr 1; push_cast; ring
  have h1 : (2 * log L / 5) ^ 2 ≤ L ^ (4 / 5 : ℝ) := by
    rw [hrp]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (2 * log L / 5)]) 2
  have h2 : log L ≤ c * L ^ (4 / 5 : ℝ) := by
    have h3 : log L ≤ c * (2 * log L / 5) ^ 2 := by
      have h4 : 25 / (4 * c) ≤ log L := by linarith
      rw [div_le_iff₀ (by positivity)] at h4
      have e : c * (2 * log L / 5) ^ 2 = log L * (4 * c) * log L / 25 := by ring
      rw [e, le_div_iff₀ (by norm_num)]
      nlinarith
    exact h3.trans (mul_le_mul_of_nonneg_left h1 hc.le)
  calc L * exp (-(c * L ^ (4 / 5 : ℝ))) = exp (log L - c * L ^ (4 / 5 : ℝ)) := by
        rw [sub_eq_add_neg, exp_add, exp_log hLpos]
    _ ≤ exp 0 := exp_le_exp.mpr (by linarith)
    _ = 1 := exp_zero

end SQG.Stretch
