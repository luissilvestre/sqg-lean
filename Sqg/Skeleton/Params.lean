/-
The numerical parameters of `sqg.tex`, Section 2.2 (equations (e:scales), (e:boxes),
(e:separations)) and (e:intervals).

Strips are numbered `j = 1, 2, 3, ...` as in the paper. Everything depends on the single
large number `L₁`.
-/
import Mathlib

open Real

noncomputable section

namespace SQG

namespace Params

variable (L1 : ℝ) (j : ℕ)

/-- `L_j = L_{j-1}^{5/4}`, that is `L_j = L₁^{(5/4)^{j-1}}`. -/
def L : ℝ := L1 ^ ((5 / 4 : ℝ) ^ ((j : ℝ) - 1))

/-- `Q_j = exp((log L_j)²)`. -/
def Q : ℝ := exp (log (L L1 j) ^ 2)

/-- `H_1 = 1`, `H_j = Q_j H_{j-1}`. -/
def H : ℝ := ∏ i ∈ Finset.Icc 2 j, Q L1 i

/-- `w_j = exp(-√L_{j-1})` for `j ≥ 2`. -/
def w : ℝ := exp (-√(L L1 (j - 1)))

/-- The common time `T = L₁^{12}`. -/
def T : ℝ := L1 ^ 12

/-- `D = exp(.001 √l)` with `l = L_{j-1}`. -/
def D : ℝ := exp (0.001 * √(L L1 (j - 1)))

/-- `D_* = D^{100}`. -/
def Dstar : ℝ := D L1 j ^ 100

/-- The accuracy parameter `𝓜 = Q^{10000}`. -/
def calM : ℝ := Q L1 j ^ 10000

/-- The size `d = D / (100 𝓜)` of the near kernel, in units of the width of the strip. -/
def d : ℝ := D L1 j / (100 * calM L1 j)

/-- `R_b = D Q^{1000}`. -/
def Rb : ℝ := D L1 j * Q L1 j ^ 1000

/-- The allowed error `ρ_j = exp(-L_j^{1/10})` in the matrices, (e:matrixerr). -/
def rho : ℝ := exp (-(L L1 j) ^ (1 / 10 : ℝ))

/-- The growth rate `μ = L^{-12}`. -/
def mu : ℝ := (L L1 j ^ 12)⁻¹

/-- The amplitude `r₀ = L^{-22}` of the wave. -/
def r0 : ℝ := (L L1 j ^ 22)⁻¹

/-! ### Elementary facts -/

theorem L_one : L L1 1 = L1 := by simp [L]

theorem L_succ (h : 0 ≤ L1) : L L1 (j + 1) = L L1 j ^ (5 / 4 : ℝ) := by
  unfold L
  rw [← rpow_mul h]
  congr 1
  have h54 : (0 : ℝ) < 5 / 4 := by norm_num
  push_cast
  rw [show ((j : ℝ) + 1 - 1) = ((j : ℝ) - 1) + 1 by ring, rpow_add h54, rpow_one]

theorem H_one : H L1 1 = 1 := by simp [H]

theorem H_succ (hj : 1 ≤ j) : H L1 (j + 1) = Q L1 (j + 1) * H L1 j := by
  unfold H
  rw [Finset.prod_Icc_succ_top (by omega), mul_comm]

theorem one_le_L (h : 1 ≤ L1) : 1 ≤ L L1 j := by
  unfold L
  apply one_le_rpow h
  positivity

/-- `L_{j} ≥ L₁` for `j ≥ 1`. -/
theorem L1_le_L (h : 1 ≤ L1) (hj : 1 ≤ j) : L1 ≤ L L1 j := by
  unfold L
  have h1 : (1 : ℝ) ≤ (5 / 4 : ℝ) ^ ((j : ℝ) - 1) := by
    apply one_le_rpow (by norm_num)
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  calc L1 = L1 ^ (1 : ℝ) := (rpow_one L1).symm
    _ ≤ L1 ^ ((5 / 4 : ℝ) ^ ((j : ℝ) - 1)) := rpow_le_rpow_of_exponent_le h h1

/-! ### Auxiliary facts for the separations -/

theorem L_pos (h : 1 ≤ L1) : 0 < L L1 j := lt_of_lt_of_le one_pos (one_le_L L1 j h)

theorem Q_pos : 0 < Q L1 j := exp_pos _

theorem one_le_Q : 1 ≤ Q L1 j := one_le_exp (sq_nonneg _)

theorem log_Q : log (Q L1 j) = log (L L1 j) ^ 2 := log_exp _

theorem log_L_succ (h : 1 ≤ L1) : log (L L1 (j + 1)) = 5 / 4 * log (L L1 j) := by
  rw [L_succ L1 j (by linarith), log_rpow (L_pos L1 j h)]

/-- `L_j = L_{j-1}^{5/4}` for `j ≥ 2`. -/
theorem L_pred (h : 1 ≤ L1) (hj : 2 ≤ j) : L L1 j = L L1 (j - 1) ^ (5 / 4 : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simpa using L_succ L1 k (by linarith)

theorem log_L_pred (h : 1 ≤ L1) (hj : 2 ≤ j) :
    log (L L1 j) = 5 / 4 * log (L L1 (j - 1)) := by
  rw [L_pred L1 j h hj, log_rpow (L_pos L1 (j - 1) h)]

/-- Any multiple of a power of `log x` is eventually dominated by `B + δ √x`. -/
theorem log_pow_le_sqrt (A B δ : ℝ) (hδ : 0 < δ) (k : ℕ) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x ≥ x₀, A * log x ^ k ≤ B + δ * √x := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (s := 1 / 2) (by norm_num)).bound
    (c := δ / (2 * (|A| + 1))) (by positivity)
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1 h
  refine ⟨max (max x₁ 1) ((2 * |B| / δ) ^ 2),
    le_trans (le_max_right _ _) (le_max_left _ _), fun x hx => ?_⟩
  have hx1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx3 : (2 * |B| / δ) ^ 2 ≤ x := le_trans (le_max_right _ _) hx
  have h1 := hx₁ x hx1
  rw [rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs, ← sqrt_eq_rpow] at h1
  have hs : 0 ≤ √x := sqrt_nonneg x
  rw [abs_of_nonneg hs] at h1
  have h2 : 2 * |B| / δ ≤ √x := le_sqrt_of_sq_le hx3
  have h3 : |B| ≤ δ / 2 * √x := by
    rw [div_le_iff₀ hδ] at h2
    linarith
  have h4 : A * log x ^ k ≤ |A| * |log x ^ k| := by
    calc A * log x ^ k ≤ |A * log x ^ k| := le_abs_self _
      _ = |A| * |log x ^ k| := abs_mul _ _
  have h5 : |A| * |log x ^ k| ≤ |A| * (δ / (2 * (|A| + 1)) * √x) :=
    mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have h6 : |A| * (δ / (2 * (|A| + 1)) * √x) ≤ δ / 2 * √x := by
    have hA : |A| * (δ / (2 * (|A| + 1))) ≤ δ / 2 := by
      have hA0 := abs_nonneg A
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc |A| * (δ / (2 * (|A| + 1)) * √x) = |A| * (δ / (2 * (|A| + 1))) * √x := by ring
      _ ≤ δ / 2 * √x := mul_le_mul_of_nonneg_right hA hs
  have h7 := neg_abs_le B
  linarith

/-- `H_j ≤ Q_j³`, stated after (e:scales). -/
theorem H_le_Q_cube : ∃ L₀ : ℝ, ∀ L1 ≥ L₀, ∀ j ≥ 1, H L1 j ≤ Q L1 j ^ 3 := by
  refine ⟨1, fun L1 hL1 j hj => ?_⟩
  induction j, hj using Nat.le_induction with
  | base =>
    rw [H_one]
    exact one_le_pow₀ (one_le_Q L1 1)
  | succ j hj ih =>
    rw [H_succ L1 j hj]
    have hQ : Q L1 j ^ 3 ≤ Q L1 (j + 1) ^ 2 := by
      unfold Q
      rw [← exp_natCast_mul, ← exp_natCast_mul]
      apply exp_le_exp.mpr
      rw [log_L_succ L1 j hL1]
      push_cast
      nlinarith [sq_nonneg (log (L L1 j))]
    have hpos : 0 ≤ Q L1 (j + 1) := (Q_pos L1 (j + 1)).le
    calc Q L1 (j + 1) * H L1 j ≤ Q L1 (j + 1) * Q L1 j ^ 3 :=
          mul_le_mul_of_nonneg_left ih hpos
      _ ≤ Q L1 (j + 1) * Q L1 (j + 1) ^ 2 := mul_le_mul_of_nonneg_left hQ hpos
      _ = Q L1 (j + 1) ^ 3 := by ring

/-- (e:separations), first comparison: `L^C = o(Q)`, uniformly in the strip. -/
theorem sep_L_Q (C ε : ℝ) (hε : 0 < ε) :
    ∃ L₀ : ℝ, ∀ L1 ≥ L₀, ∀ j ≥ 1, L L1 j ^ C ≤ ε * Q L1 j := by
  refine ⟨exp (|C| + |log ε| + 1), fun L1 hL1 j hj => ?_⟩
  have hC := abs_nonneg C
  have hlε := abs_nonneg (log ε)
  have h1 : 1 ≤ L1 := le_trans (one_le_exp (by positivity)) hL1
  have hLpos := L_pos L1 j h1
  have ht : |C| + |log ε| + 1 ≤ log (L L1 j) := by
    calc |C| + |log ε| + 1 = log (exp (|C| + |log ε| + 1)) := (log_exp _).symm
      _ ≤ log L1 := log_le_log (exp_pos _) hL1
      _ ≤ log (L L1 j) := log_le_log (by linarith) (L1_le_L L1 j h1 hj)
  set t := log (L L1 j) with ht_def
  have hkey : t * C ≤ log ε + t ^ 2 := by
    have hCle := le_abs_self C
    have hεle := neg_abs_le (log ε)
    have ht0 : 0 ≤ t := by linarith
    nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht), mul_nonneg ht0 (sub_nonneg.2 hCle),
      mul_nonneg (by linarith : (0 : ℝ) ≤ t - 1) hlε]
  calc L L1 j ^ C = exp (t * C) := rpow_def_of_pos hLpos C
    _ ≤ exp (log ε + t ^ 2) := exp_le_exp.mpr hkey
    _ = ε * Q L1 j := by rw [exp_add, exp_log hε]; rfl

/-- (e:separations), second comparison: `Q^C = o(D^ε)`. -/
theorem sep_Q_D (C ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ L₀ : ℝ, ∀ L1 ≥ L₀, ∀ j ≥ 2, Q L1 j ^ C ≤ η * D L1 j ^ ε := by
  obtain ⟨x₀, hx₀, hx⟩ := log_pow_le_sqrt (C * (25 / 16)) (log η) (0.001 * ε) (by positivity) 2
  refine ⟨x₀, fun L1 hL1 j hj => ?_⟩
  have h1 : 1 ≤ L1 := le_trans hx₀ hL1
  have hl : x₀ ≤ L L1 (j - 1) := le_trans hL1 (L1_le_L L1 (j - 1) h1 (by omega))
  have hkey := hx _ hl
  unfold Q D
  rw [← exp_mul, ← exp_mul, log_L_pred L1 j h1 hj]
  calc exp ((5 / 4 * log (L L1 (j - 1))) ^ 2 * C)
      ≤ exp (log η + 0.001 * √(L L1 (j - 1)) * ε) := by
        apply exp_le_exp.mpr
        linarith
    _ = η * exp (0.001 * √(L L1 (j - 1)) * ε) := by rw [exp_add, exp_log hη]

/-- (e:separations), third comparison: `exp(C (log Q)²) = o(D^ε)`. -/
theorem sep_logQ_D (C ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ L₀ : ℝ, ∀ L1 ≥ L₀, ∀ j ≥ 2, exp (C * log (Q L1 j) ^ 2) ≤ η * D L1 j ^ ε := by
  obtain ⟨x₀, hx₀, hx⟩ :=
    log_pow_le_sqrt (C * (625 / 256)) (log η) (0.001 * ε) (by positivity) 4
  refine ⟨x₀, fun L1 hL1 j hj => ?_⟩
  have h1 : 1 ≤ L1 := le_trans hx₀ hL1
  have hl : x₀ ≤ L L1 (j - 1) := le_trans hL1 (L1_le_L L1 (j - 1) h1 (by omega))
  have hkey := hx _ hl
  rw [log_Q, log_L_pred L1 j h1 hj]
  unfold D
  rw [← exp_mul]
  calc exp (C * ((5 / 4 * log (L L1 (j - 1))) ^ 2) ^ 2)
      ≤ exp (log η + 0.001 * √(L L1 (j - 1)) * ε) := by
        apply exp_le_exp.mpr
        linarith
    _ = η * exp (0.001 * √(L L1 (j - 1)) * ε) := by rw [exp_add, exp_log hη]

/-- (e:separations), fourth comparison: `exp(C l) = o(exp(ε L))`. -/
theorem sep_l_L (C ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ L₀ : ℝ, ∀ L1 ≥ L₀, ∀ j ≥ 2, exp (C * L L1 (j - 1)) ≤ η * exp (ε * L L1 j) := by
  refine ⟨max 1 (((|C| + |log η|) / ε) ^ 4), fun L1 hL1 j hj => ?_⟩
  have hC := abs_nonneg C
  have hlη := abs_nonneg (log η)
  have h1 : 1 ≤ L1 := le_trans (le_max_left _ _) hL1
  have hlL1 : L1 ≤ L L1 (j - 1) := L1_le_L L1 (j - 1) h1 (by omega)
  set l := L L1 (j - 1) with hl_def
  have hl1 : 1 ≤ l := le_trans h1 hlL1
  have hl0 : 0 ≤ l := by linarith
  have hlpos : 0 < l := by linarith
  have hl4 : ((|C| + |log η|) / ε) ^ 4 ≤ l := le_trans (le_trans (le_max_right _ _) hL1) hlL1
  set m := l ^ (1 / 4 : ℝ) with hm_def
  have hm0 : 0 ≤ m := rpow_nonneg hl0 _
  have hm4 : m ^ 4 = l := by
    rw [hm_def, ← rpow_natCast, ← rpow_mul hl0]
    norm_num
  have hm : (|C| + |log η|) / ε ≤ m := by
    rw [← hm4] at hl4
    exact (pow_le_pow_iff_left₀ (by positivity) hm0 (by norm_num)).1 hl4
  have hm' : |C| + |log η| ≤ ε * m := by
    rw [div_le_iff₀ hε] at hm
    linarith
  have hL : L L1 j = l * m := by
    rw [L_pred L1 j h1 hj, hm_def, show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num,
      rpow_add hlpos, rpow_one]
  have hkey : C * l ≤ log η + ε * (l * m) := by
    have hCle := le_abs_self C
    have hηle := neg_abs_le (log η)
    nlinarith [mul_nonneg hl0 (sub_nonneg.2 hm'), mul_nonneg hl0 (sub_nonneg.2 hCle),
      mul_nonneg (sub_nonneg.2 hl1) hlη]
  rw [hL]
  calc exp (C * l) ≤ exp (log η + ε * (l * m)) := exp_le_exp.mpr hkey
    _ = η * exp (ε * (l * m)) := by rw [exp_add, exp_log hη]

end Params

end SQG
