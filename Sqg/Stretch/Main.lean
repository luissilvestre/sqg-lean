/-
The part of the proof of Lemma 3.1 (`sqg.tex`, Section 3) which is common to the first strip
and to the strips `j ≥ 2`: from the time `te` on, the relative vector `v = (v1, v2)` solves a
linear system whose coefficients satisfy (e:matrixwave); before `te` it stays close to `e₁`.

Notation. `v' = (a11, a12; a21, -(2χ + a11)) v`, where `χ` is the logarithmic rate of the old
frame. `ν = ds/dt` is comparable to `H`, `r = L^{-22} e^{hs}`, `h = lam / L^{12}`.
The barrier height is `θ = L^{-30}` and the error in the coefficients is `θ² = L^{-60}`.

The conclusions are stated for the expressions which give `χ`, `b_*` and the angular
velocity of the new frame in terms of the old one (see `LinearFlow.lean`).
-/
import Sqg.Stretch.Wave

open Set Real

noncomputable section

namespace SQG.Stretch

/-! ### Constants depending only on the wave -/

/-- The constant of the upper barrier. -/
def Cu (c1 C1 : ℝ) : ℝ := 3 * C1 / c1

/-- The slope reached is `cz / L^{11}`. -/
def cz (c1 C1 lam1 : ℝ) : ℝ := c1 * exp (-lam1 / 2) / (8 * C1)

/-- Lower constant for the growth, for `χ` and for `b_*`. -/
def cGrow (c1 C1 lam1 : ℝ) : ℝ := c1 * cz c1 C1 lam1 / 64

/-- Upper constant for the growth. -/
def CGrow (c1 C1 lam0 : ℝ) : ℝ := 2 * C1 * Cu c1 C1 / lam0 + 2

/-- Upper constant for the new `χ`. -/
def Cchi (c1 C1 : ℝ) : ℝ := 2 * Cu c1 C1 * (C1 + 1) + 2

/-- Upper constant for the new angular velocity. -/
def Com (c1 C1 : ℝ) : ℝ := 4 * Cu c1 C1 ^ 2 * (C1 + 1) + 8 * Cu c1 C1 + C1 + 3

/-- The largeness conditions on `L` used in `main`. -/
structure MainLarge (c1 C1 lam0 lam1 L : ℝ) : Prop where
  one_le : 1 ≤ L
  l24 : 24 ≤ L
  lCu : 12 * C1 / c1 ≤ L
  lCu2 : 256 * Cu c1 C1 / c1 ≤ L
  lCCu : 4 * (1 + C1 * Cu c1 C1) ≤ L
  lC1 : 4 * (2 + C1) ≤ L
  llam : 4 * C1 / lam0 ≤ L
  lcz : 1 / cz c1 C1 lam1 ≤ L
  lgrow : 64 / (c1 * cz c1 C1 lam1) ≤ L
  lchi : 32 * (C1 + 1) / (c1 * cz c1 C1 lam1) ≤ L
  lexp : 8 / (c1 * exp (-lam1 / 2)) ≤ L
  lc1 : 4 / c1 ≤ L

/-- The conditions `MainLarge` hold for all large `L`. (The hypotheses on the constants are
not needed for this; they are kept for the callers.) -/
theorem mainLarge_of_le {c1 C1 lam0 lam1 : ℝ} (_hc1 : 0 < c1) (_hc1C1 : c1 ≤ C1)
    (_hC1 : 1 ≤ C1) (_hlam0 : 0 < lam0) (_hlam : lam0 ≤ lam1) :
    ∃ Λ : ℝ, ∀ L : ℝ, Λ ≤ L → MainLarge c1 C1 lam0 lam1 L := by
  refine ⟨24 + |12 * C1 / c1| + |256 * Cu c1 C1 / c1| + |4 * (1 + C1 * Cu c1 C1)| +
    |4 * (2 + C1)| + |4 * C1 / lam0| + |1 / cz c1 C1 lam1| + |64 / (c1 * cz c1 C1 lam1)| +
    |32 * (C1 + 1) / (c1 * cz c1 C1 lam1)| + |8 / (c1 * exp (-lam1 / 2))| + |4 / c1|,
    fun L hL => ?_⟩
  have h1 := abs_nonneg (12 * C1 / c1)
  have h2 := abs_nonneg (256 * Cu c1 C1 / c1)
  have h3 := abs_nonneg (4 * (1 + C1 * Cu c1 C1))
  have h4 := abs_nonneg (4 * (2 + C1))
  have h5 := abs_nonneg (4 * C1 / lam0)
  have h6 := abs_nonneg (1 / cz c1 C1 lam1)
  have h7 := abs_nonneg (64 / (c1 * cz c1 C1 lam1))
  have h8 := abs_nonneg (32 * (C1 + 1) / (c1 * cz c1 C1 lam1))
  have h9 := abs_nonneg (8 / (c1 * exp (-lam1 / 2)))
  have h10 := abs_nonneg (4 / c1)
  have g1 := le_abs_self (12 * C1 / c1)
  have g2 := le_abs_self (256 * Cu c1 C1 / c1)
  have g3 := le_abs_self (4 * (1 + C1 * Cu c1 C1))
  have g4 := le_abs_self (4 * (2 + C1))
  have g5 := le_abs_self (4 * C1 / lam0)
  have g6 := le_abs_self (1 / cz c1 C1 lam1)
  have g7 := le_abs_self (64 / (c1 * cz c1 C1 lam1))
  have g8 := le_abs_self (32 * (C1 + 1) / (c1 * cz c1 C1 lam1))
  have g9 := le_abs_self (8 / (c1 * exp (-lam1 / 2)))
  have g10 := le_abs_self (4 / c1)
  constructor <;> linarith

/-! ### Elementary helpers -/

/-- `K / c ≤ L` and `1 ≤ L` give `K / L^n ≤ c` for `n ≥ 1`. -/
private theorem small_of_le {K c L : ℝ} (hc : 0 < c) (hL1 : 1 ≤ L) (hK : K / c ≤ L) {n : ℕ}
    (hn : 1 ≤ n) : K * (1 / L ^ n) ≤ c := by
  have Lp : 0 < L := by linarith
  have h1 : L ≤ L ^ n := le_self_pow₀ hL1 (by omega)
  have h2 : K ≤ L ^ n * c := (div_le_iff₀ hc).mp (hK.trans h1)
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  linarith

private theorem exp_neg_le_quarter {x : ℝ} (hx : 3 ≤ x) : exp (-x) ≤ 1 / 4 := by
  have h4 : (4 : ℝ) ≤ exp x := by have := add_one_le_exp x; linarith
  rw [exp_neg]
  have := inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4
  linarith

private theorem exp_le_two {x : ℝ} (hx : x ≤ 1 / 2) : exp x ≤ 2 := by
  have h1 : (1 : ℝ) / 2 ≤ exp (-(1 / 2)) := by have := add_one_le_exp (-(1 / 2) : ℝ); linarith
  have h2 : exp (1 / 2 : ℝ) = (exp (-(1 / 2)))⁻¹ := by rw [exp_neg, inv_inv]
  have h3 : (exp (-(1 / 2) : ℝ))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
  have h4 : exp x ≤ exp (1 / 2 : ℝ) := exp_le_exp.mpr hx
  rw [h2] at h4
  norm_num at h3
  linarith

private theorem sqrt_sq_add_le (a b : ℝ) : √(a ^ 2 + b ^ 2) ≤ |a| + |b| := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [abs_nonneg a, abs_nonneg b, sq_abs a, sq_abs b]

private theorem abs_le_sqrt_sq_add (a b : ℝ) : |a| ≤ √(a ^ 2 + b ^ 2) :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg b])

/-- The hypotheses of `main`. -/
structure MainHyp (c1 C1 lam0 lam1 lam L H T te : ℝ)
    (v1 v2 a11 a12 a21 χ ω ν s : ℝ → ℝ) : Prop where
  c1_pos : 0 < c1
  c1_le : c1 ≤ C1
  one_le_C1 : 1 ≤ C1
  lam0_pos : 0 < lam0
  lam_ge : lam0 ≤ lam
  lam_le : lam ≤ lam1
  H_pos : 0 < H
  te_nonneg : 0 ≤ te
  /-- the wave phase lasts between `L^{12}/2` and `L^{14}` units of the time `s` -/
  dur_ge : L ^ 12 / 2 ≤ H * (T - te)
  dur_le : H * (T - te) ≤ L ^ 14
  ν_ge : ∀ t ∈ Icc te T, H / 2 ≤ ν t
  ν_le : ∀ t ∈ Icc te T, ν t ≤ H
  ds : ∀ t ∈ Icc te T, HasDerivWithinAt s (ν t) (Icc te T) t
  sT : s T = 0
  d1 : ∀ t ∈ Icc 0 T, HasDerivWithinAt v1 (a11 t * v1 t + a12 t * v2 t) (Icc 0 T) t
  d2 : ∀ t ∈ Icc 0 T,
    HasDerivWithinAt v2 (a21 t * v1 t - (2 * χ t + a11 t) * v2 t) (Icc 0 T) t
  ne : ∀ t ∈ Icc 0 T, v1 t ≠ 0 ∨ v2 t ≠ 0
  /-- before `te` the relative vector is close to `e₁` -/
  early : ∀ t ∈ Icc 0 te, |v1 t - 1| ≤ 1 / 4 ∧ |v2 t| ≤ 1 / (8 * L ^ 30)
  a12_ge : ∀ t ∈ Icc te T, c1 * ν t ≤ a12 t
  a12_le : ∀ t ∈ Icc te T, a12 t ≤ C1 * ν t
  a11_abs : ∀ t ∈ Icc te T,
    |a11 t| ≤ ν t * (C1 * (exp (lam / L ^ 12 * s t) / L ^ 22) + 1 / L ^ 60)
  a22_abs : ∀ t ∈ Icc te T,
    |2 * χ t + a11 t| ≤ ν t * (C1 * (exp (lam / L ^ 12 * s t) / L ^ 22) + 1 / L ^ 60)
  a21_ge : ∀ t ∈ Icc te T,
    ν t * (c1 * (exp (lam / L ^ 12 * s t) / L ^ 22) - 1 / L ^ 60) ≤ a21 t
  a21_le : ∀ t ∈ Icc te T,
    a21 t ≤ ν t * (C1 * (exp (lam / L ^ 12 * s t) / L ^ 22) + 1 / L ^ 60)
  /-- the old frame on the last interval `[T - L^{12}/(4H), T]` -/
  χ_nonneg : ∀ t ∈ Icc (T - L ^ 12 / (4 * H)) T, 0 ≤ χ t
  χ_le : ∀ t ∈ Icc (T - L ^ 12 / (4 * H)) T, χ t ≤ H / L ^ 11
  ω_abs : ∀ t ∈ Icc (T - L ^ 12 / (4 * H)) T, |ω t| ≤ H / L ^ 22

/-- The conclusions of `main`. The three quotients are the new `χ`, the new `b_*` and the
new angular velocity. -/
structure MainConcl (c1 C1 lam0 lam1 L H T : ℝ) (v1 v2 a11 a12 a21 χ ω : ℝ → ℝ) : Prop where
  ratio : ∀ u t, 0 ≤ u → u ≤ t → t ≤ T →
    √(v1 u ^ 2 + v2 u ^ 2) ≤ 4 * √(v1 t ^ 2 + v2 t ^ 2)
  grow_ge : exp (cGrow c1 C1 lam1 * L) ≤ √(v1 T ^ 2 + v2 T ^ 2)
  grow_le : √(v1 T ^ 2 + v2 T ^ 2) ≤ exp (CGrow c1 C1 lam0 * L)
  chi_ge : ∀ t ∈ Icc (T - L ^ 12 / (4 * H)) T,
    cGrow c1 C1 lam1 * H / L ^ 11 ≤
      ((χ t + a11 t) * (v1 t ^ 2 - v2 t ^ 2) + v1 t * v2 t * (a12 t + a21 t)) /
        (v1 t ^ 2 + v2 t ^ 2)
  chi_le : ∀ t ∈ Icc (T - L ^ 12 / (4 * H)) T,
    ((χ t + a11 t) * (v1 t ^ 2 - v2 t ^ 2) + v1 t * v2 t * (a12 t + a21 t)) /
        (v1 t ^ 2 + v2 t ^ 2) ≤ Cchi c1 C1 * H / L ^ 11
  b_ge : ∀ t ∈ Icc (T - L ^ 12 / (4 * H)) T,
    cGrow c1 C1 lam1 * H ≤
      ((a12 t + a21 t) * (v1 t ^ 2 - v2 t ^ 2) - 4 * (v1 t * v2 t) * (χ t + a11 t)) /
        (v1 t ^ 2 + v2 t ^ 2)
  b_le : ∀ t ∈ Icc (T - L ^ 12 / (4 * H)) T,
    ((a12 t + a21 t) * (v1 t ^ 2 - v2 t ^ 2) - 4 * (v1 t * v2 t) * (χ t + a11 t)) /
        (v1 t ^ 2 + v2 t ^ 2) ≤ (C1 + 1) * H
  om_abs : ∀ t ∈ Icc (T - L ^ 12 / (4 * H)) T,
    |((ω t + a21 t) * v1 t ^ 2 - 2 * (v1 t * v2 t) * (χ t + a11 t) -
        v2 t ^ 2 * (a12 t - ω t)) / (v1 t ^ 2 + v2 t ^ 2)| ≤ Com c1 C1 * H / L ^ 22

/-- The algebra of the last interval. -/
private theorem last_alg {H ρ c1 C1 czv Cuv V1 V2 X Ω A11 A12 A21 : ℝ}
    (hH : 0 < H) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hc1 : 0 < c1) (hC1 : 1 ≤ C1)
    (hcz : 0 < czv) (hcz8 : czv ≤ 1 / 8) (hCu : 0 ≤ Cuv)
    (hV1 : 0 < V1) (hlo : czv * ρ / 2 * V1 ≤ V2) (hup : V2 ≤ 2 * Cuv * ρ * V1)
    (hzm : 4 * Cuv * ρ ≤ 1)
    (hX0 : 0 ≤ X) (hX : X ≤ H * ρ) (hΩ : |Ω| ≤ H * ρ ^ 2)
    (hA11 : |A11| ≤ H * (C1 + 1) * ρ ^ 2) (hA12l : c1 * H / 2 ≤ A12) (hA12u : A12 ≤ C1 * H)
    (hA21l : -(c1 * H / 4) ≤ A21) (hA21 : |A21| ≤ H * (C1 + 1) * ρ ^ 2)
    (s1 : (C1 + 1) * ρ ≤ c1 * czv / 32) (s2 : 3 * (C1 + 1) * ρ ≤ 1)
    (s3 : 256 * Cuv * ρ ≤ c1) :
    (c1 * czv / 64 * H * ρ ≤
      ((X + A11) * (V1 ^ 2 - V2 ^ 2) + V1 * V2 * (A12 + A21)) / (V1 ^ 2 + V2 ^ 2)) ∧
    (((X + A11) * (V1 ^ 2 - V2 ^ 2) + V1 * V2 * (A12 + A21)) / (V1 ^ 2 + V2 ^ 2) ≤
      (2 * Cuv * (C1 + 1) + 2) * H * ρ) ∧
    (c1 * czv / 64 * H ≤
      ((A12 + A21) * (V1 ^ 2 - V2 ^ 2) - 4 * (V1 * V2) * (X + A11)) / (V1 ^ 2 + V2 ^ 2)) ∧
    (((A12 + A21) * (V1 ^ 2 - V2 ^ 2) - 4 * (V1 * V2) * (X + A11)) / (V1 ^ 2 + V2 ^ 2) ≤
      (C1 + 1) * H) ∧
    (|((Ω + A21) * V1 ^ 2 - 2 * (V1 * V2) * (X + A11) - V2 ^ 2 * (A12 - Ω)) /
        (V1 ^ 2 + V2 ^ 2)| ≤ (4 * Cuv ^ 2 * (C1 + 1) + 8 * Cuv + C1 + 3) * H * ρ ^ 2) := by
  -- basic facts
  have hV2nn : 0 ≤ V2 := le_trans (by positivity) hlo
  have hV2le : V2 ≤ V1 / 2 := by
    have : 2 * Cuv * ρ * V1 ≤ 1 / 2 * V1 := mul_le_mul_of_nonneg_right (by linarith) hV1.le
    linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = V1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = V1 * V2 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = V2 ^ 2 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = H * (C1 + 1) * ρ ^ 2 := ⟨_, rfl⟩
  have hSpos : 0 < S := by rw [hS]; positivity
  have hWnn : 0 ≤ W := by rw [hW]; positivity
  have hWle : W ≤ S / 4 := by
    have := pow_le_pow_left₀ hV2nn hV2le 2
    rw [hW, hS]; linarith
  have hWle' : W ≤ 4 * Cuv ^ 2 * ρ ^ 2 * S := by
    rw [hW, hS]
    have := pow_le_pow_left₀ hV2nn hup 2
    linarith
  have hPlo : czv * ρ / 2 * S ≤ P := by
    rw [hP, hS]; linarith [mul_le_mul_of_nonneg_left hlo hV1.le]
  have hPhi : P ≤ 2 * Cuv * ρ * S := by
    rw [hP, hS]; linarith [mul_le_mul_of_nonneg_left hup hV1.le]
  have hPnn : 0 ≤ P := by rw [hP]; positivity
  have hN : 0 < S + W := by linarith
  have hηnn : 0 ≤ η := by rw [hη]; positivity
  have hηle : η ≤ H * ρ * (c1 * czv / 32) := by
    rw [hη]
    have := mul_le_mul_of_nonneg_left s1 (mul_pos hH hρ).le
    linarith
  have hηle1 : 3 * η ≤ H * ρ := by
    rw [hη]
    have := mul_le_mul_of_nonneg_left s2 (mul_pos hH hρ).le
    linarith
  have hHρ : H * ρ ≤ H := by
    have := mul_le_mul_of_nonneg_left hρ1 hH.le
    linarith
  rw [← hη] at hA11 hA21
  have hA11' := abs_le.mp hA11
  have hA21' := abs_le.mp hA21
  have hΩ' := abs_le.mp hΩ
  have hXAl : -η ≤ X + A11 := by linarith
  have hXAu : X + A11 ≤ H * ρ + η := by linarith
  have hAl : c1 * H / 4 ≤ A12 + A21 := by linarith
  have hAu : A12 + A21 ≤ C1 * H + η := by linarith
  have hAnn : 0 ≤ A12 + A21 := le_trans (by positivity) hAl
  have hSW : 0 ≤ S - W := by linarith
  rw [← hS, ← hP, ← hW]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hN]
    have t1 : 0 ≤ (X + A11 + η) * (S - W) := mul_nonneg (by linarith) hSW
    have t1' : 0 ≤ η * W := mul_nonneg hηnn hWnn
    have t2 : czv * ρ / 2 * S * (c1 * H / 4) ≤ P * (A12 + A21) :=
      mul_le_mul hPlo hAl (by positivity) hPnn
    have t3 : c1 * czv / 64 * H * ρ * (S + W) ≤ c1 * czv / 64 * H * ρ * (5 / 4 * S) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have t4 : η * S ≤ H * ρ * (c1 * czv / 32) * S := mul_le_mul_of_nonneg_right hηle hSpos.le
    have t5 : 0 ≤ c1 * czv * H * ρ * S := by positivity
    linarith
  · rw [div_le_iff₀ hN]
    have u1 : 0 ≤ (H * ρ + η - (X + A11)) * (S - W) := mul_nonneg (by linarith) hSW
    have u1' : 0 ≤ (H * ρ + η) * W := mul_nonneg (by positivity) hWnn
    have u2 : P * (A12 + A21) ≤ 2 * Cuv * ρ * S * (C1 * H + η) :=
      mul_le_mul hPhi hAu hAnn (by positivity)
    have u3 : η * S ≤ H * ρ * S := mul_le_mul_of_nonneg_right (by linarith) hSpos.le
    have u4 : 2 * Cuv * ρ * S * η ≤ 2 * Cuv * ρ * S * H :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have u5 : 0 ≤ (2 * Cuv * (C1 + 1) + 2) * H * ρ * W := by positivity
    linarith
  · rw [le_div_iff₀ hN]
    have b1 : c1 * H / 4 * (3 / 4 * S) ≤ (A12 + A21) * (S - W) :=
      mul_le_mul hAl (by linarith) (by positivity) hAnn
    have b2 : P * (X + A11) ≤ P * (H * ρ + η) := mul_le_mul_of_nonneg_left hXAu hPnn
    have b3 : P * (H * ρ + η) ≤ 2 * Cuv * ρ * S * (H * ρ + η) :=
      mul_le_mul_of_nonneg_right hPhi (by positivity)
    have b4 : 2 * Cuv * ρ * S * (H * ρ + η) ≤ 2 * Cuv * ρ * S * (2 * (H * ρ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have b5 : 256 * Cuv * ρ * (ρ * H * S) ≤ c1 * (ρ * H * S) :=
      mul_le_mul_of_nonneg_right s3 (by positivity)
    have b6 : c1 * (ρ * H * S) ≤ c1 * (1 * H * S) := by
      apply mul_le_mul_of_nonneg_left _ hc1.le
      apply mul_le_mul_of_nonneg_right _ hSpos.le
      exact mul_le_mul_of_nonneg_right hρ1 hH.le
    have b7 : c1 * czv / 64 * H * (S + W) ≤ c1 * (1 / 8) / 64 * H * (5 / 4 * S) := by
      apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_right _ hH.le
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul_of_nonneg_left hcz8 hc1.le
    have b8 : 0 ≤ c1 * H * S := by positivity
    linarith
  · rw [div_le_iff₀ hN]
    have d1 : 0 ≤ (C1 * H + η - (A12 + A21)) * (S - W) := mul_nonneg (by linarith) hSW
    have d1' : 0 ≤ (A12 + A21) * W := mul_nonneg hAnn hWnn
    have d2 : -(P * η) ≤ P * (X + A11) := by
      have := mul_le_mul_of_nonneg_left hXAl hPnn
      linarith
    have d3 : P * η ≤ 2 * Cuv * ρ * S * η := mul_le_mul_of_nonneg_right hPhi hηnn
    have d4 : 2 * Cuv * ρ * (S * η) ≤ 1 / 2 * (S * η) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have d5 : 3 * η * S ≤ H * S := mul_le_mul_of_nonneg_right (by linarith) hSpos.le
    have d6 : 0 ≤ (C1 + 1) * H * W := by positivity
    have d7 : 0 ≤ η * W := by positivity
    have d8 : 0 ≤ C1 * H * W := by positivity
    linarith
  · rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
    have o1 : |(Ω + A21) * S| ≤ (H * ρ ^ 2 + η) * S := by
      rw [abs_mul, abs_of_pos hSpos]
      exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) hSpos.le
    have a1 : |X + A11| ≤ 2 * (H * ρ) := abs_le.mpr ⟨by linarith, by linarith⟩
    have o2 : |2 * P * (X + A11)| ≤ 2 * (2 * Cuv * ρ * S) * (2 * (H * ρ)) := by
      have h2P : (0 : ℝ) ≤ 2 * P := by linarith
      have hb : 2 * P ≤ 2 * (2 * Cuv * ρ * S) := by linarith
      rw [abs_mul, abs_of_nonneg h2P]
      exact mul_le_mul hb a1 (abs_nonneg _) (by positivity)
    have a2 : |A12 - Ω| ≤ C1 * H + H := by
      have : H * ρ ^ 2 ≤ H := by
        have := mul_le_mul_of_nonneg_left (pow_le_one₀ hρ.le hρ1 (n := 2)) hH.le
        linarith
      have hc1H : 0 < c1 * H := mul_pos hc1 hH
      have hC1H : 0 ≤ C1 * H := by positivity
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have o3 : |W * (A12 - Ω)| ≤ 4 * Cuv ^ 2 * ρ ^ 2 * S * (C1 * H + H) := by
      rw [abs_mul, abs_of_nonneg hWnn]
      exact mul_le_mul hWle' a2 (abs_nonneg _) (by positivity)
    have o4 : |(Ω + A21) * S - 2 * P * (X + A11) - W * (A12 - Ω)| ≤
        |(Ω + A21) * S| + |2 * P * (X + A11)| + |W * (A12 - Ω)| := by
      have h1 := abs_sub ((Ω + A21) * S - 2 * P * (X + A11)) (W * (A12 - Ω))
      have h2 := abs_sub ((Ω + A21) * S) (2 * P * (X + A11))
      linarith
    have o5 : η * S = H * (C1 + 1) * ρ ^ 2 * S := by rw [hη]
    have o6 : 0 ≤ (4 * Cuv ^ 2 * (C1 + 1) + 8 * Cuv + C1 + 3) * H * ρ ^ 2 * W := by positivity
    have o7 : 0 ≤ H * ρ ^ 2 * S := by positivity
    have e : (Ω + A21) * S - 2 * P * (X + A11) - W * (A12 - Ω) =
        (Ω + A21) * S - 2 * P * (X + A11) - W * (A12 - Ω) := rfl
    refine o4.trans ?_
    linarith

set_option maxHeartbeats 1600000 in
/-- The consequences of the Riccati analysis of `Wave.lean` in the setting of `main`. -/
private theorem main_wave {c1 C1 lam0 lam1 lam L H T te : ℝ}
    {v1 v2 a11 a12 a21 χ ω ν s : ℝ → ℝ}
    (hL : MainLarge c1 C1 lam0 lam1 L)
    (h : MainHyp c1 C1 lam0 lam1 lam L H T te v1 v2 a11 a12 a21 χ ω ν s) :
    (∀ t ∈ Icc te T, 0 < v1 t ∧ -(1 / L ^ 30) * v1 t ≤ v2 t ∧
      v2 t ≤ 2 * Cu c1 C1 * (1 / L ^ 11) * v1 t) ∧
    (∀ t ∈ Icc (T - L ^ 12 / (4 * H)) T,
      cz c1 C1 lam1 * (1 / L ^ 11) / 2 * v1 t ≤ v2 t) ∧
    (∀ u ∈ Icc te T, ∀ t ∈ Icc te T, u ≤ t → v1 u ≤ 2 * v1 t) ∧
    v1 T ≤ exp (2 * C1 * Cu c1 C1 / lam0 * L + 1 / 2) * v1 te ∧
    exp (c1 * cz c1 C1 lam1 * L / 16 - 1 / 2) * v1 (T - L ^ 12 / (4 * H)) ≤ v1 T := by
  have hc1 := h.c1_pos
  have hC1 := h.one_le_C1
  have hH := h.H_pos
  have hL1 := hL.one_le
  have Lp : 0 < L := by linarith
  have hlam : 0 < lam := lt_of_lt_of_le h.lam0_pos h.lam_ge
  have hlam1 : 0 < lam1 := lt_of_lt_of_le hlam h.lam_le
  have hD0 : 0 < H * (T - te) := lt_of_lt_of_le (by positivity) h.dur_ge
  have hteT : te < T := by
    by_contra hc
    push Not at hc
    have : H * (T - te) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hH.le (by linarith)
    linarith
  have hsub : Icc te T ⊆ Icc 0 T := Icc_subset_Icc h.te_nonneg le_rfl
  have hTmem : T ∈ Icc te T := ⟨hteT.le, le_rfl⟩
  -- the small parameters
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / L ^ 30 := ⟨_, rfl⟩
  obtain ⟨ρ0, hρ0⟩ : ∃ ρ0 : ℝ, ρ0 = 1 / L ^ 11 := ⟨_, rfl⟩
  obtain ⟨hh, hhh⟩ : ∃ hh : ℝ, hh = lam / L ^ 12 := ⟨_, rfl⟩
  obtain ⟨Cuv, hCuv⟩ : ∃ Cuv : ℝ, Cuv = 3 * C1 / c1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = exp (-lam1 / 2) := ⟨_, rfl⟩
  obtain ⟨czv, hczv⟩ : ∃ czv : ℝ, czv = c1 * e / (8 * C1) := ⟨_, rfl⟩
  have hCu_eq : Cu c1 C1 = Cuv := by rw [hCuv]; rfl
  have hcz_eq : cz c1 C1 lam1 = czv := by rw [hczv, he]; rfl
  rw [hCu_eq, hcz_eq, ← hρ0, ← hθ]
  have hθpos : 0 < θ := by rw [hθ]; positivity
  have hρ0pos : 0 < ρ0 := by rw [hρ0]; positivity
  have hhpos : 0 < hh := by rw [hhh]; positivity
  have hepos : 0 < e := by rw [he]; exact exp_pos _
  have he1 : e ≤ 1 := by rw [he]; exact exp_le_one_iff.mpr (by linarith)
  have hczpos : 0 < czv := by rw [hczv]; positivity
  have hCzv : C1 * czv = c1 * e / 8 := by rw [hczv]; field_simp
  have hcz8 : czv ≤ 1 / 8 := by
    rw [hczv, div_le_iff₀ (by positivity)]
    have : c1 * e ≤ C1 * 1 := mul_le_mul h.c1_le he1 hepos.le (by linarith)
    linarith
  have hCu3 : 3 ≤ Cuv := by
    rw [hCuv, le_div_iff₀ hc1]; linarith [h.c1_le]
  have hθ2 : θ ^ 2 = 1 / L ^ 60 := by rw [hθ, div_pow, one_pow, ← pow_mul]
  have hρ2 : ρ0 ^ 2 = 1 / L ^ 22 := by rw [hρ0, div_pow, one_pow, ← pow_mul]
  have hr_eq : ∀ x : ℝ, ρ0 ^ 2 * exp (hh * x) = exp (lam / L ^ 12 * x) / L ^ 22 := by
    intro x; rw [hρ2, hhh]; ring
  have hθρ : θ ≤ ρ0 := by
    rw [hθ, hρ0]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hL1 (by norm_num))
  have hθ1' : θ ≤ 1 := by
    have := small_of_le one_pos hL1 (K := 1) (by rw [div_one]; exact hL1) (n := 30) (by norm_num)
    rw [hθ]; linarith
  have hθsq : θ ^ 2 ≤ θ := by
    have := mul_le_mul_of_nonneg_left hθ1' hθpos.le
    nlinarith
  have hθρsq : θ ^ 2 ≤ ρ0 ^ 2 := pow_le_pow_left₀ hθpos.le hθρ 2
  -- `s ≤ 0`
  have hs_le : ∀ t ∈ Icc te T, s t ≤ 0 := by
    intro t ht
    have := mono_of_deriv_nonneg h.ds (fun x hx => by have := h.ν_ge x hx; linarith)
      t ht T hTmem ht.2
    rw [h.sT] at this; exact this
  -- `s ≥ -H (T - t)`
  have hs_ge : ∀ t ∈ Icc te T, -(H * (T - t)) ≤ s t := by
    intro t ht
    have hd : ∀ x ∈ Icc te T, HasDerivWithinAt (fun x => s x + H * (T - x))
        (ν x + H * (-1)) (Icc te T) x := fun x hx => by
      have hid : HasDerivWithinAt (fun y : ℝ => T - y) (-1) (Icc te T) x :=
        (hasDerivWithinAt_id x _).const_sub T
      exact (h.ds x hx).add (hid.const_mul H)
    have := anti_of_deriv_nonpos hd (fun x hx => by have := h.ν_le x hx; linarith)
      t ht T hTmem ht.2
    simp only [h.sT, sub_self, mul_zero, add_zero] at this
    linarith
  -- the system of `Wave.lean`
  have W : WaveSys te T v1 v2 a11 a12 a21 (fun t => -(2 * χ t + a11 t)) ν s c1 C1 θ ρ0 hh H
      (H / 2) :=
    { c1_pos := hc1
      c1_le := h.c1_le
      one_le_C1 := hC1
      θ_pos := hθpos
      ρ0_pos := hρ0pos
      h_pos := hhpos
      νm_pos := by positivity
      lt := hteT
      d1 := fun t ht => (h.d1 t (hsub ht)).mono hsub
      d2 := fun t ht => by
        have := (h.d2 t (hsub ht)).mono hsub
        convert this using 1
        ring
      ne := fun t ht => h.ne t (hsub ht)
      ds := h.ds
      s_le := hs_le
      ν_ge := h.ν_ge
      ν_le := h.ν_le
      a12_ge := h.a12_ge
      a12_le := h.a12_le
      a11_abs := fun t ht => by rw [hr_eq, hθ2]; exact h.a11_abs t ht
      a22_abs := fun t ht => by
        rw [hr_eq, hθ2]
        show |-(2 * χ t + a11 t)| ≤ _
        rw [abs_neg]; exact h.a22_abs t ht
      a21_ge := fun t ht => by rw [hr_eq, hθ2]; exact h.a21_ge t ht
      a21_le := fun t ht => by rw [hr_eq, hθ2]; exact h.a21_le t ht }
  -- smallness
  have hS_a : 4 * Cuv * ρ0 ≤ 1 := by
    rw [hρ0]
    refine small_of_le one_pos hL1 ?_ (by norm_num)
    rw [div_one, hCuv]
    have := hL.lCu
    have e1 : 4 * (3 * C1 / c1) = 12 * C1 / c1 := by ring
    linarith
  have hCu : 3 * C1 / c1 * (ρ0 + θ) ≤ 1 := by
    rw [← hCuv]
    have : Cuv * (ρ0 + θ) ≤ Cuv * (2 * ρ0) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hθ1 : 2 * C1 * θ ≤ c1 := by
    rw [hθ]
    refine small_of_le hc1 hL1 ?_ (by norm_num)
    have := hL.lCu
    have e1 : 12 * C1 / c1 = 6 * (2 * C1 / c1) := by ring
    have e2 : 0 ≤ 2 * C1 / c1 := by positivity
    linarith
  have hθ2' : 2 * θ ≤ 1 := by
    rw [hθ]
    exact small_of_le one_pos hL1 (by rw [div_one]; linarith [hL.l24]) (by norm_num)
  have hDθ : H * (T - te) * θ ≤ 1 / L ^ 16 := by
    have h1 : H * (T - te) * θ ≤ L ^ 14 * θ := mul_le_mul_of_nonneg_right h.dur_le hθpos.le
    have h2 : L ^ 14 * θ = 1 / L ^ 16 := by rw [hθ]; field_simp
    linarith
  have hD : 2 * H * (T - te) * (2 + C1) * θ < 1 := by
    have h1 : 4 * (2 + C1) * (1 / L ^ 16) ≤ 1 :=
      small_of_le one_pos hL1 (by rw [div_one]; exact hL.lC1) (by norm_num)
    have h2 : (2 + C1) * (H * (T - te) * θ) ≤ (2 + C1) * (1 / L ^ 16) :=
      mul_le_mul_of_nonneg_left hDθ (by linarith)
    have h3 : 0 < (2 + C1) * (1 / L ^ 16) := by positivity
    nlinarith
  have hearly := h.early te ⟨h.te_nonneg, le_rfl⟩
  have hv1te := abs_le.mp hearly.1
  have h0 : 0 < v1 te := by linarith
  have h0' : |v2 te| ≤ θ / 2 * v1 te := by
    have e1 : 1 / (8 * L ^ 30) = θ / 8 := by rw [hθ]; field_simp
    have h1 : θ / 8 ≤ θ / 2 * v1 te := by nlinarith
    linarith [hearly.2]
  have hsec := W.sector hCu hθ1 hθ2' hD h0 h0'
  have hpos : ∀ t ∈ Icc te T, 0 < v1 t := fun t ht => (hsec t ht).1
  have hlow : ∀ t ∈ Icc te T, -θ * v1 t ≤ v2 t := fun t ht => (hsec t ht).2.1
  have hup : ∀ t ∈ Icc te T, v2 t ≤ Cuv * (ρ0 * exp (hh * s t / 2) + θ) * v1 t := by
    intro t ht; rw [hCuv]; exact (hsec t ht).2.2
  -- the common pieces of the exponents
  have hg1 : C1 * ρ0 ^ 2 / hh ≤ 1 / 4 := by
    have e1 : C1 * ρ0 ^ 2 / hh = C1 / lam * (1 / L ^ 10) := by
      rw [hρ2, hhh]; field_simp
    rw [e1]
    refine small_of_le (by norm_num) hL1 ?_ (by norm_num)
    have h1 : C1 / lam ≤ C1 / lam0 :=
      div_le_div_of_nonneg_left (by linarith) h.lam0_pos h.lam_ge
    have e2 : C1 / lam / (1 / 4) = 4 * (C1 / lam) := by ring
    have e3 : 4 * C1 / lam0 = 4 * (C1 / lam0) := by ring
    have := hL.llam
    linarith
  have hg2 : H * (T - te) * (θ ^ 2 + C1 * θ) ≤ 1 / 4 := by
    have h1 : 4 * (1 + C1) * (1 / L ^ 16) ≤ 1 :=
      small_of_le one_pos hL1 (by rw [div_one]; linarith [hL.lC1]) (by norm_num)
    have h2 : (1 + C1) * (H * (T - te) * θ) ≤ (1 + C1) * (1 / L ^ 16) :=
      mul_le_mul_of_nonneg_left hDθ (by linarith)
    have h3 : H * (T - te) * (θ ^ 2 + C1 * θ) ≤ H * (T - te) * ((1 + C1) * θ) :=
      mul_le_mul_of_nonneg_left (by linarith) hD0.le
    linarith
  have hg2' : H * (T - te) * θ ^ 2 ≤ 1 / 4 := by
    have h3 : H * (T - te) * θ ^ 2 ≤ H * (T - te) * (θ ^ 2 + C1 * θ) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hD0.le
    linarith
  -- the times
  have hx1 : L ^ 12 / (2 * H) ≤ T - te := by
    rw [div_le_iff₀ (by positivity)]; linarith [h.dur_ge]
  have hx2 : L ^ 12 / (4 * H) ≤ L ^ 12 / (2 * H) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hx3 : 0 < L ^ 12 / (4 * H) := by positivity
  have ht2mem : T - L ^ 12 / (4 * H) ∈ Icc te T := ⟨by linarith, by linarith⟩
  have hsub2 : Icc (T - L ^ 12 / (4 * H)) T ⊆ Icc te T := Icc_subset_Icc ht2mem.1 le_rfl
  -- the lower barrier on `[t1, T]`
  have hr1 : ∀ t ∈ Icc (T - L ^ 12 / (2 * H)) T, e / L ^ 22 ≤ ρ0 ^ 2 * exp (hh * s t) := by
    intro t ht
    have htI : t ∈ Icc te T := ⟨by linarith [ht.1], ht.2⟩
    have h1 := hs_ge t htI
    have h2 : H * (T - t) ≤ L ^ 12 / 2 := by
      have : H * (T - t) ≤ H * (L ^ 12 / (2 * H)) :=
        mul_le_mul_of_nonneg_left (by linarith [ht.1]) hH.le
      have e1 : H * (L ^ 12 / (2 * H)) = L ^ 12 / 2 := by field_simp
      linarith
    have h3 : -(lam1 / 2) ≤ hh * s t := by
      have : hh * (-(L ^ 12 / 2)) ≤ hh * s t := mul_le_mul_of_nonneg_left (by linarith) hhpos.le
      have e1 : hh * (-(L ^ 12 / 2)) = -(lam / 2) := by rw [hhh]; field_simp
      linarith [h.lam_le]
    have h4 : e ≤ exp (hh * s t) := by
      rw [he]; exact exp_le_exp.mpr (by linarith)
    rw [hρ2]
    have : 1 / L ^ 22 * e ≤ 1 / L ^ 22 * exp (hh * s t) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have e2 : e / L ^ 22 = 1 / L ^ 22 * e := by ring
    linarith
  have h19 : 1 / L ^ 19 ≤ czv := by
    have := small_of_le one_pos hL1 (K := 1 / czv) (by rw [div_one, ← hcz_eq]; exact hL.lcz)
      (n := 19) (by norm_num)
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hczpos] at this
    linarith
  have hzs : θ ≤ czv * ρ0 := by
    have e1 : θ = 1 / L ^ 19 * ρ0 := by
      rw [hθ, hρ0, one_div_mul_one_div, ← pow_add]
    rw [e1]
    exact mul_le_mul_of_nonneg_right h19 hρ0pos.le
  have hρ4 : 4 * ρ0 ≤ 1 := by
    rw [hρ0]
    exact small_of_le one_pos hL1 (by rw [div_one]; linarith [hL.l24]) (by norm_num)
  have hS5 : θ ^ 2 + 2 * (C1 * ρ0 ^ 2 + θ ^ 2) * (czv * ρ0) + C1 * (czv * ρ0) ^ 2 ≤
      c1 * (e / L ^ 22) / 2 := by
    have e0 : c1 * (e / L ^ 22) / 2 = ρ0 ^ 2 * (c1 * e / 2) := by rw [hρ2]; ring
    rw [e0]
    have hA : θ ^ 2 ≤ ρ0 ^ 2 * (c1 * e / 8) := by
      have h38 : 8 * (1 / L ^ 38) ≤ c1 * e :=
        small_of_le (by positivity) hL1 (by rw [he]; exact hL.lexp) (by norm_num)
      have e1 : θ ^ 2 = ρ0 ^ 2 * (1 / L ^ 38) := by
        rw [hθ2, hρ2, one_div_mul_one_div, ← pow_add]
      rw [e1]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hB : 2 * (C1 * ρ0 ^ 2 + θ ^ 2) * (czv * ρ0) ≤ ρ0 ^ 2 * (c1 * e / 8) := by
      have h1 : 2 * (C1 * ρ0 ^ 2 + θ ^ 2) * (czv * ρ0) ≤
          2 * (C1 * ρ0 ^ 2 + ρ0 ^ 2) * (czv * ρ0) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : czv ≤ C1 * czv := by nlinarith
      have h3 : 2 * (C1 * ρ0 ^ 2 + ρ0 ^ 2) * (czv * ρ0) ≤ ρ0 ^ 2 * (4 * (C1 * czv) * ρ0) := by
        have : ρ0 ^ 2 * ρ0 * (2 * (C1 * czv) + 2 * czv) ≤ ρ0 ^ 2 * ρ0 * (4 * (C1 * czv)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have h4 : ρ0 ^ 2 * (4 * (C1 * czv) * ρ0) ≤ ρ0 ^ 2 * (c1 * e / 8) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hCzv]
        have : c1 * e / 2 * ρ0 ≤ c1 * e / 2 * (1 / 4) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      linarith
    have hC : C1 * (czv * ρ0) ^ 2 ≤ ρ0 ^ 2 * (c1 * e / 8) := by
      have e1 : C1 * (czv * ρ0) ^ 2 = ρ0 ^ 2 * (C1 * czv * czv) := by ring
      rw [e1, hCzv]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : c1 * e / 8 * czv ≤ c1 * e / 8 * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have : 0 ≤ ρ0 ^ 2 * (c1 * e) := by positivity
    linarith
  have hlate := W.late (t1 := T - L ^ 12 / (2 * H)) (r1 := e / L ^ 22) (zs := czv * ρ0)
    (by linarith) (by have : 0 < L ^ 12 / (2 * H) := by positivity
                      linarith) hpos hlow (by positivity) hr1 hzs hS5
  have hlam8 : H / 2 * c1 * (e / L ^ 22) / (8 * (czv * ρ0)) = H * C1 / (2 * L ^ 11) := by
    rw [hczv, hρ0]; field_simp
  have hz2 : ∀ t ∈ Icc (T - L ^ 12 / (4 * H)) T, czv * ρ0 / 2 * v1 t ≤ v2 t := by
    intro t ht
    have htI : t ∈ Icc te T := hsub2 ht
    have ht1 : t ∈ Icc (T - L ^ 12 / (2 * H)) T := ⟨by linarith [ht.1], ht.2⟩
    have h1 := hlate t ht1
    rw [hlam8] at h1
    have h2 : 3 ≤ H * C1 / (2 * L ^ 11) * (t - (T - L ^ 12 / (2 * H))) := by
      have h3 : L ^ 12 / (4 * H) ≤ t - (T - L ^ 12 / (2 * H)) := by
        have e1 : L ^ 12 / (2 * H) = 2 * (L ^ 12 / (4 * H)) := by field_simp; ring
        linarith [ht.1]
      have h4 : H * C1 / (2 * L ^ 11) * (L ^ 12 / (4 * H)) ≤
          H * C1 / (2 * L ^ 11) * (t - (T - L ^ 12 / (2 * H))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have e2 : H * C1 / (2 * L ^ 11) * (L ^ 12 / (4 * H)) = C1 * L / 8 := by
        field_simp; ring
      have h5 : L ≤ C1 * L := by nlinarith
      linarith [hL.l24]
    have h6 : exp (-(H * C1 / (2 * L ^ 11)) * (t - (T - L ^ 12 / (2 * H)))) ≤ 1 / 4 := by
      rw [neg_mul]; exact exp_neg_le_quarter h2
    have h7 : czv * ρ0 / 2 ≤ czv * ρ0 *
        (1 - 2 * exp (-(H * C1 / (2 * L ^ 11)) * (t - (T - L ^ 12 / (2 * H))))) := by
      have : czv * ρ0 * (1 / 2) ≤ czv * ρ0 *
          (1 - 2 * exp (-(H * C1 / (2 * L ^ 11)) * (t - (T - L ^ 12 / (2 * H))))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have h8 := mul_le_mul_of_nonneg_right h7 (hpos t htI).le
    linarith
  refine ⟨?_, hz2, ?_, ?_, ?_⟩
  · intro t ht
    refine ⟨hpos t ht, hlow t ht, ?_⟩
    have h1 : exp (hh * s t / 2) ≤ 1 := by
      apply exp_le_one_iff.mpr
      have := mul_nonpos_of_nonneg_of_nonpos hhpos.le (hs_le t ht)
      linarith
    have h2 : ρ0 * exp (hh * s t / 2) ≤ ρ0 * 1 := mul_le_mul_of_nonneg_left h1 hρ0pos.le
    have h3 : Cuv * (ρ0 * exp (hh * s t / 2) + θ) ≤ Cuv * (2 * ρ0) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h4 := mul_le_mul_of_nonneg_right h3 (hpos t ht).le
    have := hup t ht
    linarith
  · intro u hu t ht hut
    have h1 := W.growth_lower hpos hlow u hu t ht hut
    have h2 : exp (C1 * ρ0 ^ 2 / hh + H * (T - te) * (θ ^ 2 + C1 * θ)) ≤ 2 :=
      exp_le_two (by linarith)
    have h3 := mul_le_mul_of_nonneg_right h2 (hpos t ht).le
    linarith
  · have h1 := W.growth_upper (Cu := Cuv) (by linarith) hpos hup
    have h2 : C1 * ρ0 ^ 2 / hh + 2 * C1 * Cuv * ρ0 / hh +
        H * (T - te) * (θ ^ 2 + C1 * Cuv * θ) ≤ 2 * C1 * Cuv / lam0 * L + 1 / 2 := by
      have e1 : 2 * C1 * Cuv * ρ0 / hh = 2 * C1 * Cuv * L / lam := by
        rw [hρ0, hhh]; field_simp
      have h3 : 2 * C1 * Cuv * L / lam ≤ 2 * C1 * Cuv * L / lam0 :=
        div_le_div_of_nonneg_left (by positivity) h.lam0_pos h.lam_ge
      have e2 : 2 * C1 * Cuv * L / lam0 = 2 * C1 * Cuv / lam0 * L := by ring
      have h4 : H * (T - te) * (θ ^ 2 + C1 * Cuv * θ) ≤ 1 / 4 := by
        have h5 : 4 * (1 + C1 * Cuv) * (1 / L ^ 16) ≤ 1 :=
          small_of_le one_pos hL1 (by rw [div_one, ← hCu_eq]; exact hL.lCCu) (by norm_num)
        have h6 : (1 + C1 * Cuv) * (H * (T - te) * θ) ≤ (1 + C1 * Cuv) * (1 / L ^ 16) :=
          mul_le_mul_of_nonneg_left hDθ (by positivity)
        have h7 : H * (T - te) * (θ ^ 2 + C1 * Cuv * θ) ≤
            H * (T - te) * ((1 + C1 * Cuv) * θ) :=
          mul_le_mul_of_nonneg_left (by linarith) hD0.le
        linarith
      linarith
    have h3 := mul_le_mul_of_nonneg_right (exp_le_exp.mpr h2) h0.le
    linarith
  · have hz : ∀ t ∈ Icc (T - L ^ 12 / (4 * H)) T, czv * ρ0 / 2 * v1 t ≤ v2 t := hz2
    have h1 := W.growth_final (t2 := T - L ^ 12 / (4 * H)) (zl := czv * ρ0 / 2) ht2mem.1
      ht2mem.2 (by positivity) hpos hz
    have e1 : c1 * (czv * ρ0 / 2) * (H / 2) * (T - (T - L ^ 12 / (4 * H))) =
        c1 * czv * L / 16 := by
      rw [hρ0]; field_simp; ring
    rw [e1] at h1
    have h2 : exp (c1 * czv * L / 16 - 1 / 2) ≤
        exp (c1 * czv * L / 16 - (C1 * ρ0 ^ 2 / hh + H * (T - te) * θ ^ 2)) :=
      exp_le_exp.mpr (by linarith)
    have h3 := mul_le_mul_of_nonneg_right h2 (hpos _ ht2mem).le
    linarith

private theorem exp_neg_le_inv {y : ℝ} (hy : 0 ≤ y) : exp (-y) ≤ 1 / (1 + y) := by
  rw [exp_neg, one_div]
  exact inv_anti₀ (by linarith) (by linarith [add_one_le_exp y])

set_option maxHeartbeats 3200000 in
/-- **The wave phase.** -/
theorem main {c1 C1 lam0 lam1 lam L H T te : ℝ} {v1 v2 a11 a12 a21 χ ω ν s : ℝ → ℝ}
    (hL : MainLarge c1 C1 lam0 lam1 L)
    (h : MainHyp c1 C1 lam0 lam1 lam L H T te v1 v2 a11 a12 a21 χ ω ν s) :
    MainConcl c1 C1 lam0 lam1 L H T v1 v2 a11 a12 a21 χ ω := by
  obtain ⟨hsec, hz2, hmono, hup, hfin⟩ := main_wave hL h
  have hc1 := h.c1_pos
  have hC1 := h.one_le_C1
  have hH := h.H_pos
  have hL1 := hL.one_le
  have Lp : 0 < L := by linarith
  have hlam : 0 < lam := lt_of_lt_of_le h.lam0_pos h.lam_ge
  have hlam1 : 0 < lam1 := lt_of_lt_of_le hlam h.lam_le
  have hD0 : 0 < H * (T - te) := lt_of_lt_of_le (by positivity) h.dur_ge
  have hteT : te < T := by
    by_contra hc
    push Not at hc
    have : H * (T - te) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hH.le (by linarith)
    linarith
  have hTmem : T ∈ Icc te T := ⟨hteT.le, le_rfl⟩
  have htemem : te ∈ Icc te T := ⟨le_rfl, hteT.le⟩
  have hx1 : L ^ 12 / (2 * H) ≤ T - te := by
    rw [div_le_iff₀ (by positivity)]; linarith [h.dur_ge]
  have hx2 : L ^ 12 / (4 * H) ≤ L ^ 12 / (2 * H) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hx3 : 0 < L ^ 12 / (4 * H) := by positivity
  have ht2mem : T - L ^ 12 / (4 * H) ∈ Icc te T := ⟨by linarith, by linarith⟩
  have hsub2 : Icc (T - L ^ 12 / (4 * H)) T ⊆ Icc te T := Icc_subset_Icc ht2mem.1 le_rfl
  -- constants
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 / L ^ 11 := ⟨_, rfl⟩
  obtain ⟨Cuv, hCuv⟩ : ∃ Cuv : ℝ, Cuv = Cu c1 C1 := ⟨_, rfl⟩
  obtain ⟨czv, hczv⟩ : ∃ czv : ℝ, czv = cz c1 C1 lam1 := ⟨_, rfl⟩
  rw [← hρ, ← hCuv] at hsec
  rw [← hρ, ← hczv] at hz2
  rw [← hCuv] at hup
  rw [← hczv] at hfin
  have hρpos : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 := by
    have := small_of_le one_pos hL1 (K := 1) (by rw [div_one]; exact hL1) (n := 11) (by norm_num)
    rw [hρ]; linarith
  have hCupos : 0 < Cuv := by rw [hCuv]; unfold Cu; positivity
  have hczpos : 0 < czv := by rw [hczv]; unfold cz; positivity
  have hcz8 : czv ≤ 1 / 8 := by
    rw [hczv]; unfold cz
    rw [div_le_iff₀ (by positivity)]
    have he1 : exp (-lam1 / 2) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have : c1 * exp (-lam1 / 2) ≤ C1 * 1 := mul_le_mul h.c1_le he1 (exp_pos _).le (by linarith)
    linarith
  have hzm : 4 * Cuv * ρ ≤ 1 := by
    rw [hρ]
    refine small_of_le one_pos hL1 ?_ (by norm_num)
    rw [div_one, hCuv]; unfold Cu
    have := hL.lCu
    have e1 : 4 * (3 * C1 / c1) = 12 * C1 / c1 := by ring
    linarith
  have hθρ : 1 / L ^ 30 ≤ ρ := by
    rw [hρ]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hL1 (by norm_num))
  -- the relative vector on the two parts of the time interval
  have hlate : ∀ t ∈ Icc te T, 0 < v1 t ∧ |v2 t| ≤ v1 t / 2 := by
    intro t ht
    obtain ⟨hp, hlo, hhi⟩ := hsec t ht
    refine ⟨hp, abs_le.mpr ⟨?_, ?_⟩⟩
    · have h30 : 2 * (1 / L ^ 30) ≤ 1 :=
        small_of_le one_pos hL1 (by rw [div_one]; linarith [hL.l24]) (by norm_num)
      have : 1 / L ^ 30 * v1 t ≤ 1 / 2 * v1 t :=
        mul_le_mul_of_nonneg_right (by linarith) hp.le
      linarith
    · have : 2 * Cuv * ρ * v1 t ≤ 1 / 2 * v1 t :=
        mul_le_mul_of_nonneg_right (by linarith) hp.le
      linarith
  have hnlate : ∀ t ∈ Icc te T, v1 t ≤ √(v1 t ^ 2 + v2 t ^ 2) ∧
      √(v1 t ^ 2 + v2 t ^ 2) ≤ 3 / 2 * v1 t := by
    intro t ht
    obtain ⟨hp, hv2⟩ := hlate t ht
    have h1 := abs_le_sqrt_sq_add (v1 t) (v2 t)
    have h2 := sqrt_sq_add_le (v1 t) (v2 t)
    rw [abs_of_pos hp] at h1 h2
    exact ⟨h1, by linarith⟩
  have h8 : 1 / (8 * L ^ 30) ≤ 1 / 8 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have : (1 : ℝ) ≤ L ^ 30 := one_le_pow₀ hL1
    linarith
  have hnearly : ∀ t ∈ Icc 0 te, 3 / 4 ≤ √(v1 t ^ 2 + v2 t ^ 2) ∧
      √(v1 t ^ 2 + v2 t ^ 2) ≤ 11 / 8 := by
    intro t ht
    obtain ⟨ha, hb⟩ := h.early t ht
    have ha' := abs_le.mp ha
    have h1 := abs_le_sqrt_sq_add (v1 t) (v2 t)
    have h2 := sqrt_sq_add_le (v1 t) (v2 t)
    have hp : 0 < v1 t := by linarith
    rw [abs_of_pos hp] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hv1te := abs_le.mp (h.early te ⟨h.te_nonneg, le_rfl⟩).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ratio
    intro u t hu hut htT
    rcases le_total t te with htte | htte
    · have h1 := hnearly u ⟨hu, hut.trans htte⟩
      have h2 := hnearly t ⟨hu.trans hut, htte⟩
      linarith
    · have htI : t ∈ Icc te T := ⟨htte, htT⟩
      rcases le_total u te with hute | hute
      · have h1 := hnearly u ⟨hu, hute⟩
        have h2 := hnlate t htI
        have h3 := hmono te htemem t htI htte
        linarith
      · have huI : u ∈ Icc te T := ⟨hute, hut.trans htT⟩
        have h1 := hnlate u huI
        have h2 := hnlate t htI
        have h3 := hmono u huI t htI hut
        linarith
  · -- growth from below
    have h1 := hnlate T hTmem
    have h2 := hmono te htemem _ ht2mem ht2mem.1
    have h3 : (3 / 8 : ℝ) ≤ v1 (T - L ^ 12 / (4 * H)) := by linarith
    have ha : 4 ≤ c1 * czv * L / 16 := by
      have := hL.lgrow
      rw [← hczv, div_le_iff₀ (by positivity)] at this
      linarith
    have h4 : exp (cGrow c1 C1 lam1 * L) ≤ 3 / 8 * exp (c1 * czv * L / 16 - 1 / 2) := by
      have e1 : cGrow c1 C1 lam1 * L = (c1 * czv * L / 16 - 1 / 2) +
          -(3 / 4 * (c1 * czv * L / 16) - 1 / 2) := by
        unfold cGrow; rw [← hczv]; ring
      rw [e1, exp_add]
      have h5 := exp_neg_le_inv (y := 3 / 4 * (c1 * czv * L / 16) - 1 / 2) (by linarith)
      have h6 : 1 / (1 + (3 / 4 * (c1 * czv * L / 16) - 1 / 2)) ≤ (3 / 8 : ℝ) := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have h7 := mul_le_mul_of_nonneg_left (h5.trans h6) (exp_pos (c1 * czv * L / 16 - 1 / 2)).le
      linarith
    have h5 := mul_le_mul_of_nonneg_left h3 (exp_pos (c1 * czv * L / 16 - 1 / 2)).le
    linarith
  · -- growth from above
    have h1 := hnlate T hTmem
    have hE : 0 < exp (2 * C1 * Cuv / lam0 * L + 1 / 2) := exp_pos _
    have h2 : exp (2 * C1 * Cuv / lam0 * L + 1 / 2) * v1 te ≤
        exp (2 * C1 * Cuv / lam0 * L + 1 / 2) * (5 / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) hE.le
    have h3 : 15 / 8 * exp (2 * C1 * Cuv / lam0 * L + 1 / 2) ≤ exp (CGrow c1 C1 lam0 * L) := by
      have e1 : CGrow c1 C1 lam0 * L = (2 * C1 * Cuv / lam0 * L + 1 / 2) + (2 * L - 1 / 2) := by
        unfold CGrow; rw [← hCuv]; ring
      rw [e1, exp_add (2 * C1 * Cuv / lam0 * L + 1 / 2) (2 * L - 1 / 2)]
      have h4 : (15 / 8 : ℝ) ≤ exp (2 * L - 1 / 2) := by
        have := add_one_le_exp (2 * L - 1 / 2); linarith
      have := mul_le_mul_of_nonneg_left h4 hE.le
      linarith
    linarith
  all_goals
    intro t ht
    have htI : t ∈ Icc te T := hsub2 ht
    obtain ⟨hp, -, hhi⟩ := hsec t htI
    have hlo := hz2 t ht
    have hs0 : s t ≤ 0 := by
      have := mono_of_deriv_nonneg h.ds (fun x hx => by have := h.ν_ge x hx; linarith)
        t htI T hTmem htI.2
      rw [h.sT] at this; exact this
    have hν1 := h.ν_ge t htI
    have hν2 := h.ν_le t htI
    have hνpos : 0 < ν t := by linarith
    have hexp : exp (lam / L ^ 12 * s t) ≤ 1 := by
      apply exp_le_one_iff.mpr
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hs0
    have hexp0 : 0 < exp (lam / L ^ 12 * s t) := exp_pos _
    have hρ2 : ρ ^ 2 = 1 / L ^ 22 := by rw [hρ, div_pow, one_pow, ← pow_mul]
    have hr1 : exp (lam / L ^ 12 * s t) / L ^ 22 ≤ ρ ^ 2 := by
      rw [hρ2]; exact div_le_div_of_nonneg_right hexp (by positivity)
    have hr0 : 0 ≤ exp (lam / L ^ 12 * s t) / L ^ 22 := by positivity
    have h60 : 1 / L ^ 60 ≤ ρ ^ 2 := by
      rw [hρ2]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hL1 (by norm_num))
    have h60pos : 0 < 1 / L ^ 60 := by positivity
    have hbig : ν t * (C1 * (exp (lam / L ^ 12 * s t) / L ^ 22) + 1 / L ^ 60) ≤
        H * (C1 + 1) * ρ ^ 2 := by
      have a1 : C1 * (exp (lam / L ^ 12 * s t) / L ^ 22) + 1 / L ^ 60 ≤ (C1 + 1) * ρ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hr1 (by linarith : (0 : ℝ) ≤ C1)
        linarith
      have a2 := mul_le_mul hν2 a1 (by positivity) hH.le
      linarith
    have hA11 : |a11 t| ≤ H * (C1 + 1) * ρ ^ 2 := (h.a11_abs t htI).trans hbig
    have hA12l : c1 * H / 2 ≤ a12 t := by
      have := h.a12_ge t htI
      have := mul_le_mul_of_nonneg_left hν1 hc1.le
      linarith
    have hA12u : a12 t ≤ C1 * H := by
      have := h.a12_le t htI
      have := mul_le_mul_of_nonneg_left hν2 (by linarith : (0 : ℝ) ≤ C1)
      linarith
    have h60c : 4 * (1 / L ^ 60) ≤ c1 :=
      small_of_le hc1 hL1 hL.lc1 (by norm_num)
    have hA21low : -(H * (1 / L ^ 60)) ≤ a21 t := by
      have a1 := h.a21_ge t htI
      have a2 : -(1 / L ^ 60) ≤ c1 * (exp (lam / L ^ 12 * s t) / L ^ 22) - 1 / L ^ 60 := by
        have := mul_nonneg hc1.le hr0; linarith
      have a3 := mul_le_mul_of_nonneg_left a2 hνpos.le
      have a4 : ν t * (1 / L ^ 60) ≤ H * (1 / L ^ 60) :=
        mul_le_mul_of_nonneg_right hν2 h60pos.le
      linarith
    have hA21l : -(c1 * H / 4) ≤ a21 t := by
      have := mul_le_mul_of_nonneg_left h60c hH.le
      linarith
    have hA21 : |a21 t| ≤ H * (C1 + 1) * ρ ^ 2 := by
      refine abs_le.mpr ⟨?_, (h.a21_le t htI).trans hbig⟩
      have a1 : H * (1 / L ^ 60) ≤ H * ((C1 + 1) * ρ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hH.le
        have : 1 * ρ ^ 2 ≤ (C1 + 1) * ρ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      linarith
    have hX0 := h.χ_nonneg t ht
    have hX : χ t ≤ H * ρ := by
      have := h.χ_le t ht; rw [hρ]; rw [mul_one_div]; exact this
    have hΩ : |ω t| ≤ H * ρ ^ 2 := by
      have := h.ω_abs t ht; rw [hρ2, mul_one_div]; exact this
    have s1 : (C1 + 1) * ρ ≤ c1 * czv / 32 := by
      rw [hρ]
      refine small_of_le (by positivity) hL1 ?_ (by norm_num)
      have := hL.lchi
      rw [← hczv] at this
      have e1 : (C1 + 1) / (c1 * czv / 32) = 32 * (C1 + 1) / (c1 * czv) := by
        field_simp
      rw [e1]; exact this
    have s2 : 3 * (C1 + 1) * ρ ≤ 1 := by
      rw [hρ]
      refine small_of_le one_pos hL1 ?_ (by norm_num)
      rw [div_one]; linarith [hL.lC1]
    have s3 : 256 * Cuv * ρ ≤ c1 := by
      rw [hρ]
      refine small_of_le hc1 hL1 ?_ (by norm_num)
      rw [hCuv]; exact hL.lCu2
    have hlo' : czv * ρ / 2 * v1 t ≤ v2 t := hlo
    obtain ⟨r1, r2, r3, r4, r5⟩ := last_alg (X := χ t) (Ω := ω t) (A11 := a11 t) (A12 := a12 t)
      (A21 := a21 t) hH hρpos hρ1 hc1 hC1 hczpos hcz8 hCupos.le hp hlo' hhi hzm hX0 hX hΩ hA11
      hA12l hA12u hA21l hA21 s1 s2 s3
    first
    | (refine le_trans (le_of_eq ?_) r1; unfold cGrow; rw [← hczv, hρ]; ring)
    | (refine le_trans r2 (le_of_eq ?_); unfold Cchi; rw [← hCuv, hρ]; ring)
    | (refine le_trans (le_of_eq ?_) r3; unfold cGrow; rw [← hczv])
    | exact r4
    | (refine le_trans r5 (le_of_eq ?_); unfold Com; rw [← hCuv, hρ]; ring)

end SQG.Stretch
