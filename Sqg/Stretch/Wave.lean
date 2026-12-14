/-
The Riccati analysis of the relative slope during the growth of the wave
(`sqg.tex`, proof of Lemma 3.1, equations (e:riccati), (e:barriers), (e:gain)).

We consider a planar linear system `v' = (a_ij) v` on `[t0, T]` together with a time variable
`s` (`s' = ν`, `s ≤ 0`) and the amplitude `r = ρ0² e^{hs}`. The coefficients satisfy the
bounds (e:matrixwave) in the form

  `c1 ν ≤ a12 ≤ C1 ν`,  `|a11|, |a22| ≤ ν (C1 r + θ²)`,  `ν (c1 r - θ²) ≤ a21 ≤ ν (C1 r + θ²)`.

The number `θ` is the small height of the barriers (`L^{-30}` in the paper).
-/
import Sqg.Stretch.Tools

open Set Real

namespace SQG.Stretch

/-- The standing assumptions for the wave phase on `[t0, T]`. -/
structure WaveSys (t0 T : ℝ) (v1 v2 a11 a12 a21 a22 ν s : ℝ → ℝ)
    (c1 C1 θ ρ0 h H νm : ℝ) : Prop where
  c1_pos : 0 < c1
  c1_le : c1 ≤ C1
  one_le_C1 : 1 ≤ C1
  θ_pos : 0 < θ
  ρ0_pos : 0 < ρ0
  h_pos : 0 < h
  νm_pos : 0 < νm
  lt : t0 < T
  d1 : ∀ t ∈ Icc t0 T, HasDerivWithinAt v1 (a11 t * v1 t + a12 t * v2 t) (Icc t0 T) t
  d2 : ∀ t ∈ Icc t0 T, HasDerivWithinAt v2 (a21 t * v1 t + a22 t * v2 t) (Icc t0 T) t
  ne : ∀ t ∈ Icc t0 T, v1 t ≠ 0 ∨ v2 t ≠ 0
  ds : ∀ t ∈ Icc t0 T, HasDerivWithinAt s (ν t) (Icc t0 T) t
  s_le : ∀ t ∈ Icc t0 T, s t ≤ 0
  ν_ge : ∀ t ∈ Icc t0 T, νm ≤ ν t
  ν_le : ∀ t ∈ Icc t0 T, ν t ≤ H
  a12_ge : ∀ t ∈ Icc t0 T, c1 * ν t ≤ a12 t
  a12_le : ∀ t ∈ Icc t0 T, a12 t ≤ C1 * ν t
  a11_abs : ∀ t ∈ Icc t0 T, |a11 t| ≤ ν t * (C1 * (ρ0 ^ 2 * exp (h * s t)) + θ ^ 2)
  a22_abs : ∀ t ∈ Icc t0 T, |a22 t| ≤ ν t * (C1 * (ρ0 ^ 2 * exp (h * s t)) + θ ^ 2)
  a21_ge : ∀ t ∈ Icc t0 T, ν t * (c1 * (ρ0 ^ 2 * exp (h * s t)) - θ ^ 2) ≤ a21 t
  a21_le : ∀ t ∈ Icc t0 T, a21 t ≤ ν t * (C1 * (ρ0 ^ 2 * exp (h * s t)) + θ ^ 2)

variable {t0 T : ℝ} {v1 v2 a11 a12 a21 a22 ν s : ℝ → ℝ} {c1 C1 θ ρ0 h H νm : ℝ}

/-! ### Pointwise inequalities for the barriers -/

private lemma upper_ineq {c1 C1 θ ν r B a11 a12 a21 a22 Bu' : ℝ}
    (hC1 : 1 ≤ C1) (hθ : 0 < θ) (hν : 0 < ν) (hr : 0 < r) (hB0 : 0 ≤ B) (hB1 : B ≤ 1)
    (hB2 : 9 * C1 * (r + θ ^ 2) ≤ c1 * B ^ 2) (h12 : c1 * ν ≤ a12)
    (h11 : |a11| ≤ ν * (C1 * r + θ ^ 2)) (h22 : |a22| ≤ ν * (C1 * r + θ ^ 2))
    (h21 : a21 ≤ ν * (C1 * r + θ ^ 2)) (hBu' : 0 ≤ Bu') :
    a21 + (a22 - a11) * B - a12 * B ^ 2 < Bu' := by
  have hC1' : 0 < C1 := by linarith
  have hX0 : 0 ≤ ν * (C1 * r + θ ^ 2) := by positivity
  have h1 := abs_le.1 h11
  have h2 := abs_le.1 h22
  have hd : a22 - a11 ≤ 2 * (ν * (C1 * r + θ ^ 2)) := by linarith
  have e1 : (a22 - a11) * B ≤ 2 * (ν * (C1 * r + θ ^ 2)) := by
    calc (a22 - a11) * B ≤ 2 * (ν * (C1 * r + θ ^ 2)) * B := mul_le_mul_of_nonneg_right hd hB0
      _ ≤ 2 * (ν * (C1 * r + θ ^ 2)) * 1 := mul_le_mul_of_nonneg_left hB1 (by positivity)
      _ = 2 * (ν * (C1 * r + θ ^ 2)) := by ring
  have e2 : c1 * ν * B ^ 2 ≤ a12 * B ^ 2 := mul_le_mul_of_nonneg_right h12 (sq_nonneg B)
  have e3 : ν * (9 * C1 * (r + θ ^ 2)) ≤ ν * (c1 * B ^ 2) := mul_le_mul_of_nonneg_left hB2 hν.le
  have e4 : 0 < ν * (6 * C1 * r + (9 * C1 - 3) * θ ^ 2) := by
    apply mul_pos hν
    have h6 : 0 < 6 * C1 * r := by positivity
    have h7 : 0 < (9 * C1 - 3) * θ ^ 2 := mul_pos (by linarith) (by positivity)
    linarith
  linarith

private lemma lower_ineq {c1 C1 θ ν H r Bl κ a11 a12 a21 a22 : ℝ} (hC1 : 1 ≤ C1) (hθ : 0 < θ)
    (hθ1 : 2 * C1 * θ ≤ c1) (hθ2 : 2 * θ ≤ 1) (hν : 0 < ν) (hνH : ν ≤ H) (hr : 0 < r)
    (hBl : -θ ≤ Bl) (hBl0 : Bl ≤ 0) (h12 : a12 ≤ C1 * ν)
    (h11 : |a11| ≤ ν * (C1 * r + θ ^ 2)) (h22 : |a22| ≤ ν * (C1 * r + θ ^ 2))
    (h21 : ν * (c1 * r - θ ^ 2) ≤ a21) (hκ : H * ((2 + C1) * θ ^ 2) < κ) :
    -κ < a21 + (a22 - a11) * Bl - a12 * Bl ^ 2 := by
  have hC1' : 0 < C1 := by linarith
  have hX0 : 0 ≤ ν * (C1 * r + θ ^ 2) := by positivity
  have h1 := abs_le.1 h11
  have h2 := abs_le.1 h22
  have e1 : -(2 * (ν * (C1 * r + θ ^ 2)) * θ) ≤ (a22 - a11) * Bl := by
    have hd1 : a22 - a11 ≤ 2 * (ν * (C1 * r + θ ^ 2)) := by linarith
    have hd2 : -(2 * (ν * (C1 * r + θ ^ 2))) ≤ a22 - a11 := by linarith
    have : |(a22 - a11) * Bl| ≤ 2 * (ν * (C1 * r + θ ^ 2)) * θ := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.2 ⟨hd2, hd1⟩) (abs_le.2 ⟨hBl, by linarith⟩) (abs_nonneg _)
        (by positivity)
    exact (abs_le.1 this).1
  have hBl2 : Bl ^ 2 ≤ θ ^ 2 := by nlinarith
  have e2 : a12 * Bl ^ 2 ≤ C1 * ν * θ ^ 2 := mul_le_mul h12 hBl2 (sq_nonneg _) (by positivity)
  have e3 : 0 ≤ ν * (r * (c1 - 2 * C1 * θ)) :=
    mul_nonneg hν.le (mul_nonneg hr.le (by linarith))
  have e4 : 0 ≤ ν * (θ ^ 2 * (1 - 2 * θ)) :=
    mul_nonneg hν.le (mul_nonneg (by positivity) (by linarith))
  have e5 : 0 ≤ (H - ν) * ((2 + C1) * θ ^ 2) := mul_nonneg (by linarith) (by positivity)
  linarith

private lemma late_ineq {c1 C1 θ ν νm r r1 ρ0 zs Bl Bl' a11 a12 a21 a22 : ℝ} (hc1 : 0 < c1)
    (hC1 : 1 ≤ C1) (hνm : 0 < νm) (hν : νm ≤ ν) (hr1 : 0 < r1) (hr : r1 ≤ r)
    (hrρ : r ≤ ρ0 ^ 2) (hBl : |Bl| ≤ zs)
    (hS5 : θ ^ 2 + 2 * (C1 * ρ0 ^ 2 + θ ^ 2) * zs + C1 * zs ^ 2 ≤ c1 * r1 / 2)
    (hBl' : Bl' ≤ νm * c1 * r1 / 4) (h12 : a12 ≤ C1 * ν)
    (h11 : |a11| ≤ ν * (C1 * r + θ ^ 2)) (h22 : |a22| ≤ ν * (C1 * r + θ ^ 2))
    (h21 : ν * (c1 * r - θ ^ 2) ≤ a21) :
    Bl' < a21 + (a22 - a11) * Bl - a12 * Bl ^ 2 := by
  have hC1' : 0 < C1 := by linarith
  have hν0 : 0 < ν := lt_of_lt_of_le hνm hν
  have hr0 : 0 < r := lt_of_lt_of_le hr1 hr
  have hX0 : 0 ≤ ν * (C1 * r + θ ^ 2) := by positivity
  have hXY : ν * (C1 * r + θ ^ 2) ≤ ν * (C1 * ρ0 ^ 2 + θ ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hν0.le
  have h1 := abs_le.1 h11
  have h2 := abs_le.1 h22
  have hB := abs_le.1 hBl
  have e1 : -(2 * (ν * (C1 * ρ0 ^ 2 + θ ^ 2)) * zs) ≤ (a22 - a11) * Bl := by
    have hd1 : a22 - a11 ≤ 2 * (ν * (C1 * ρ0 ^ 2 + θ ^ 2)) := by linarith
    have hd2 : -(2 * (ν * (C1 * ρ0 ^ 2 + θ ^ 2))) ≤ a22 - a11 := by linarith
    have : |(a22 - a11) * Bl| ≤ 2 * (ν * (C1 * ρ0 ^ 2 + θ ^ 2)) * zs := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.2 ⟨hd2, hd1⟩) hBl (abs_nonneg _) (by linarith)
    exact (abs_le.1 this).1
  have hBl2 : Bl ^ 2 ≤ zs ^ 2 := by nlinarith [hB.1, hB.2]
  have e2 : a12 * Bl ^ 2 ≤ C1 * ν * zs ^ 2 := mul_le_mul h12 hBl2 (sq_nonneg _) (by positivity)
  have e5 : ν * (θ ^ 2 + 2 * (C1 * ρ0 ^ 2 + θ ^ 2) * zs + C1 * zs ^ 2) ≤ ν * (c1 * r1 / 2) :=
    mul_le_mul_of_nonneg_left hS5 hν0.le
  have e6 : νm * (c1 * r1) ≤ ν * (c1 * r1) := mul_le_mul_of_nonneg_right hν (by positivity)
  have e7 : 0 < νm * (c1 * r1) := by positivity
  have e8 : ν * (c1 * r1) ≤ ν * (c1 * r) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hc1.le) hν0.le
  linarith

/-! ### Elementary consequences of the standing assumptions -/

namespace WaveSys

theorem ν_pos (W : WaveSys t0 T v1 v2 a11 a12 a21 a22 ν s c1 C1 θ ρ0 h H νm) {t : ℝ}
    (ht : t ∈ Icc t0 T) : 0 < ν t := lt_of_lt_of_le W.νm_pos (W.ν_ge t ht)

theorem H_pos (W : WaveSys t0 T v1 v2 a11 a12 a21 a22 ν s c1 C1 θ ρ0 h H νm) : 0 < H :=
  lt_of_lt_of_le (W.ν_pos (left_mem_Icc.2 W.lt.le)) (W.ν_le _ (left_mem_Icc.2 W.lt.le))

theorem C1_pos (W : WaveSys t0 T v1 v2 a11 a12 a21 a22 ν s c1 C1 θ ρ0 h H νm) : 0 < C1 :=
  lt_of_lt_of_le zero_lt_one W.one_le_C1

theorem a12_nonneg (W : WaveSys t0 T v1 v2 a11 a12 a21 a22 ν s c1 C1 θ ρ0 h H νm) {t : ℝ}
    (ht : t ∈ Icc t0 T) : 0 ≤ a12 t :=
  le_trans (mul_nonneg W.c1_pos.le (W.ν_pos ht).le) (W.a12_ge t ht)

theorem r_pos (W : WaveSys t0 T v1 v2 a11 a12 a21 a22 ν s c1 C1 θ ρ0 h H νm) (t : ℝ) :
    0 < ρ0 ^ 2 * exp (h * s t) := by
  have := W.ρ0_pos
  positivity

theorem exp_le_one (W : WaveSys t0 T v1 v2 a11 a12 a21 a22 ν s c1 C1 θ ρ0 h H νm) {t : ℝ}
    (ht : t ∈ Icc t0 T) : exp (h * s t) ≤ 1 :=
  Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos W.h_pos.le (W.s_le t ht))

theorem exp_half_le_one (W : WaveSys t0 T v1 v2 a11 a12 a21 a22 ν s c1 C1 θ ρ0 h H νm) {t : ℝ}
    (ht : t ∈ Icc t0 T) : exp (h * s t / 2) ≤ 1 := by
  apply Real.exp_le_one_iff.2
  have := mul_nonpos_of_nonneg_of_nonpos W.h_pos.le (W.s_le t ht)
  linarith

theorem r_le (W : WaveSys t0 T v1 v2 a11 a12 a21 a22 ν s c1 C1 θ ρ0 h H νm) {t : ℝ}
    (ht : t ∈ Icc t0 T) : ρ0 ^ 2 * exp (h * s t) ≤ ρ0 ^ 2 := by
  have := W.exp_le_one ht
  nlinarith [sq_nonneg ρ0]

theorem dr (W : WaveSys t0 T v1 v2 a11 a12 a21 a22 ν s c1 C1 θ ρ0 h H νm) {t : ℝ}
    (ht : t ∈ Icc t0 T) :
    HasDerivWithinAt (fun t => ρ0 ^ 2 * exp (h * s t))
      (ρ0 ^ 2 * (exp (h * s t) * (h * ν t))) (Icc t0 T) t :=
  (((W.ds t ht).const_mul h).exp).const_mul _

theorem dρ (W : WaveSys t0 T v1 v2 a11 a12 a21 a22 ν s c1 C1 θ ρ0 h H νm) {t : ℝ}
    (ht : t ∈ Icc t0 T) :
    HasDerivWithinAt (fun t => ρ0 * exp (h * s t / 2))
      (ρ0 * (exp (h * s t / 2) * (h * ν t / 2))) (Icc t0 T) t :=
  ((((W.ds t ht).const_mul h).div_const 2).exp).const_mul _

theorem dlog (W : WaveSys t0 T v1 v2 a11 a12 a21 a22 ν s c1 C1 θ ρ0 h H νm)
    (hpos : ∀ t ∈ Icc t0 T, 0 < v1 t) {t : ℝ} (ht : t ∈ Icc t0 T) :
    HasDerivWithinAt (fun t => log (v1 t)) ((a11 t * v1 t + a12 t * v2 t) / v1 t)
      (Icc t0 T) t :=
  (W.d1 t ht).log (hpos t ht).ne'

end WaveSys

private lemma hasDerivWithinAt_lin (c a : ℝ) (S : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun t => c * (t - a)) c S t := by
  have := ((hasDerivAt_id' t).sub_const a).const_mul c
  simpa using this.hasDerivWithinAt

/-- The barriers (e:barriers): `-θ ≤ v₂/v₁ ≤ C_u (√r + θ)` with `C_u = 3 C1 / c1`,
and `v₁ > 0`. -/
theorem WaveSys.sector (W : WaveSys t0 T v1 v2 a11 a12 a21 a22 ν s c1 C1 θ ρ0 h H νm)
    (hCu : 3 * C1 / c1 * (ρ0 + θ) ≤ 1) (hθ1 : 2 * C1 * θ ≤ c1) (hθ2 : 2 * θ ≤ 1)
    (hD : 2 * H * (T - t0) * (2 + C1) * θ < 1)
    (h0 : 0 < v1 t0) (h0' : |v2 t0| ≤ θ / 2 * v1 t0) :
    ∀ t ∈ Icc t0 T, 0 < v1 t ∧ -θ * v1 t ≤ v2 t ∧
      v2 t ≤ 3 * C1 / c1 * (ρ0 * exp (h * s t / 2) + θ) * v1 t := by
  have hc1 := W.c1_pos
  have hC1 := W.one_le_C1
  have hC1' : 0 < C1 := W.C1_pos
  have hθ := W.θ_pos
  have hρ0 := W.ρ0_pos
  have hD0 : 0 < T - t0 := sub_pos.2 W.lt
  have hCu3 : 3 ≤ 3 * C1 / c1 := by
    rw [le_div_iff₀ hc1]; nlinarith [W.c1_le]
  have hCu0 : 0 < 3 * C1 / c1 := by positivity
  have hcu : 9 * C1 ≤ c1 * (3 * C1 / c1) ^ 2 := by
    have : c1 * (3 * C1 / c1) ^ 2 = 9 * C1 ^ 2 / c1 := by field_simp; ring
    rw [this, le_div_iff₀ hc1]
    nlinarith [W.c1_le]
  have hκ0 : 0 < θ / (2 * (T - t0)) := by positivity
  have hκD : θ / (2 * (T - t0)) * (T - t0) = θ / 2 := by field_simp
  have hHκ : H * ((2 + C1) * θ ^ 2) < θ / (2 * (T - t0)) := by
    rw [lt_div_iff₀ (by positivity)]
    have := mul_lt_mul_of_pos_right hD hθ
    linarith
  -- the barriers
  have hBl : ∀ t ∈ Icc t0 T, HasDerivWithinAt
      (fun t => -θ / 2 - θ / (2 * (T - t0)) * (t - t0)) (-(θ / (2 * (T - t0)))) (Icc t0 T) t :=
    fun t _ => (hasDerivWithinAt_lin _ t0 _ t).const_sub _
  have hBu : ∀ t ∈ Icc t0 T, HasDerivWithinAt
      (fun t => 3 * C1 / c1 * (ρ0 * exp (h * s t / 2) + θ))
      (3 * C1 / c1 * (ρ0 * (exp (h * s t / 2) * (h * ν t / 2)))) (Icc t0 T) t :=
    fun t ht => ((W.dρ ht).add_const θ).const_mul _
  have hBlle : ∀ t ∈ Icc t0 T, -θ / 2 - θ / (2 * (T - t0)) * (t - t0) ≤ -θ / 2 := by
    intro t ht
    have : 0 ≤ θ / (2 * (T - t0)) * (t - t0) := mul_nonneg hκ0.le (by linarith [ht.1])
    linarith
  have hBlge : ∀ t ∈ Icc t0 T, -θ ≤ -θ / 2 - θ / (2 * (T - t0)) * (t - t0) := by
    intro t ht
    have : θ / (2 * (T - t0)) * (t - t0) ≤ θ / (2 * (T - t0)) * (T - t0) :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2]) hκ0.le
    linarith
  have hBupos : ∀ t, 0 < 3 * C1 / c1 * (ρ0 * exp (h * s t / 2) + θ) := fun t => by positivity
  have key := SQG.Stretch.sector W.d1 W.d2 W.ne hBl hBu
    (fun t ht => by linarith [hBlle t ht, hBupos t])
    (by
      intro t ht
      have htI := Ico_subset_Icc_self ht
      have hν := W.ν_pos htI
      have hE1 := W.exp_half_le_one htI
      have hE0 : 0 < exp (h * s t / 2) := Real.exp_pos _
      have hE2 : exp (h * s t / 2) ^ 2 = exp (h * s t) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hB1 : 3 * C1 / c1 * (ρ0 * exp (h * s t / 2) + θ) ≤ 1 := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ hCu0.le) hCu
        nlinarith
      have hsq : ρ0 ^ 2 * exp (h * s t) + θ ^ 2 ≤ (ρ0 * exp (h * s t / 2) + θ) ^ 2 := by
        rw [← hE2]
        nlinarith [mul_pos (mul_pos hρ0 hE0) hθ]
      have hB2 : 9 * C1 * (ρ0 ^ 2 * exp (h * s t) + θ ^ 2) ≤
          c1 * (3 * C1 / c1 * (ρ0 * exp (h * s t / 2) + θ)) ^ 2 := by
        have hrpos := W.r_pos t
        calc 9 * C1 * (ρ0 ^ 2 * exp (h * s t) + θ ^ 2)
            ≤ c1 * (3 * C1 / c1) ^ 2 * (ρ0 ^ 2 * exp (h * s t) + θ ^ 2) :=
              mul_le_mul_of_nonneg_right hcu (by positivity)
          _ ≤ c1 * (3 * C1 / c1) ^ 2 * (ρ0 * exp (h * s t / 2) + θ) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = c1 * (3 * C1 / c1 * (ρ0 * exp (h * s t / 2) + θ)) ^ 2 := by ring
      have hBu' : 0 ≤ 3 * C1 / c1 * (ρ0 * (exp (h * s t / 2) * (h * ν t / 2))) := by
        have hh := W.h_pos
        positivity
      exact upper_ineq hC1 hθ hν (W.r_pos t) (hBupos t).le hB1 hB2 (W.a12_ge t htI)
        (W.a11_abs t htI) (W.a22_abs t htI) (W.a21_le t htI) hBu')
    (by
      intro t ht
      have htI := Ico_subset_Icc_self ht
      exact lower_ineq hC1 hθ hθ1 hθ2 (W.ν_pos htI) (W.ν_le t htI) (W.r_pos t) (hBlge t htI)
        (by linarith [hBlle t htI]) (W.a12_le t htI) (W.a11_abs t htI)
        (W.a22_abs t htI) (W.a21_ge t htI) hHκ)
    h0
    (by
      have := (abs_le.1 h0').1
      simp only [sub_self, mul_zero, sub_zero]
      linarith)
    (by
      have h1 := (abs_le.1 h0').2
      have hE0 : 0 < exp (h * s t0 / 2) := Real.exp_pos _
      have : θ / 2 * v1 t0 ≤ 3 * C1 / c1 * (ρ0 * exp (h * s t0 / 2) + θ) * v1 t0 := by
        apply mul_le_mul_of_nonneg_right _ h0.le
        nlinarith [mul_pos hρ0 hE0]
      linarith)
  intro t ht
  obtain ⟨hp, hlo, hup⟩ := key t ht
  refine ⟨hp, ?_, hup⟩
  have := mul_le_mul_of_nonneg_right (hBlge t ht) hp.le
  linarith

/-- Once `r ≥ r1` (on `[t1, T]`), the slope rises to the height `zs` at the rate
`λ = νm c1 r1 / (8 zs)` and stays there. -/
theorem WaveSys.late (W : WaveSys t0 T v1 v2 a11 a12 a21 a22 ν s c1 C1 θ ρ0 h H νm)
    {t1 r1 zs : ℝ} (ht1 : t0 ≤ t1) (ht1T : t1 ≤ T)
    (hpos : ∀ t ∈ Icc t0 T, 0 < v1 t) (hlow : ∀ t ∈ Icc t0 T, -θ * v1 t ≤ v2 t)
    (hr1pos : 0 < r1) (hr1 : ∀ t ∈ Icc t1 T, r1 ≤ ρ0 ^ 2 * exp (h * s t))
    (hzs : θ ≤ zs)
    (hS5 : θ ^ 2 + 2 * (C1 * ρ0 ^ 2 + θ ^ 2) * zs + C1 * zs ^ 2 ≤ c1 * r1 / 2) :
    ∀ t ∈ Icc t1 T,
      zs * (1 - 2 * exp (-(νm * c1 * r1 / (8 * zs)) * (t - t1))) * v1 t ≤ v2 t := by
  have hc1 := W.c1_pos
  have hνm := W.νm_pos
  have hzs0 : 0 < zs := lt_of_lt_of_le W.θ_pos hzs
  have hsub : Icc t1 T ⊆ Icc t0 T := Icc_subset_Icc ht1 le_rfl
  have hlam : 0 < νm * c1 * r1 / (8 * zs) := by positivity
  have hBl : ∀ t ∈ Icc t1 T, HasDerivWithinAt
      (fun t => zs * (1 - 2 * exp (-(νm * c1 * r1 / (8 * zs)) * (t - t1))))
      (zs * (2 * (νm * c1 * r1 / (8 * zs)) * exp (-(νm * c1 * r1 / (8 * zs)) * (t - t1))))
      (Icc t1 T) t := by
    intro t _
    have h1 := (hasDerivWithinAt_lin (-(νm * c1 * r1 / (8 * zs))) t1 (Icc t1 T) t).exp
    have h2 := ((h1.const_mul 2).const_sub 1).const_mul zs
    convert h2 using 1
    ring
  have hE : ∀ t ∈ Icc t1 T, exp (-(νm * c1 * r1 / (8 * zs)) * (t - t1)) ≤ 1 := by
    intro t ht
    apply Real.exp_le_one_iff.2
    have : 0 ≤ νm * c1 * r1 / (8 * zs) * (t - t1) := mul_nonneg hlam.le (by linarith [ht.1])
    linarith
  refine lower_barrier (a11 := a11) (a12 := a12) (a21 := a21) (a22 := a22)
    (fun t ht => (W.d1 t (hsub ht)).mono hsub) (fun t ht => (W.d2 t (hsub ht)).mono hsub)
    (fun t ht => hpos t (hsub ht)) hBl ?_ ?_
  · intro t ht
    have htI := Ico_subset_Icc_self ht
    have htI0 := hsub htI
    have hE0 : 0 < exp (-(νm * c1 * r1 / (8 * zs)) * (t - t1)) := Real.exp_pos _
    have hE1 := hE t htI
    refine late_ineq hc1 W.one_le_C1 hνm (W.ν_ge t htI0) hr1pos (hr1 t htI) (W.r_le htI0)
      ?_ hS5 ?_ (W.a12_le t htI0) (W.a11_abs t htI0) (W.a22_abs t htI0)
      (W.a21_ge t htI0)
    · rw [abs_mul, abs_of_pos hzs0]
      have : |1 - 2 * exp (-(νm * c1 * r1 / (8 * zs)) * (t - t1))| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      nlinarith
    · have h4 : zs * (2 * (νm * c1 * r1 / (8 * zs))) = νm * c1 * r1 / 4 := by
        field_simp; ring
      have : zs * (2 * (νm * c1 * r1 / (8 * zs)) *
          exp (-(νm * c1 * r1 / (8 * zs)) * (t - t1))) ≤
          zs * (2 * (νm * c1 * r1 / (8 * zs))) * 1 := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hE1 (by positivity)
      linarith
  · have ht1I : t1 ∈ Icc t0 T := ⟨ht1, ht1T⟩
    have hv := hpos t1 ht1I
    have := hlow t1 ht1I
    simp only [sub_self, mul_zero, Real.exp_zero]
    nlinarith

/-- The length `v₁` cannot decrease by more than a factor close to one. -/
theorem WaveSys.growth_lower (W : WaveSys t0 T v1 v2 a11 a12 a21 a22 ν s c1 C1 θ ρ0 h H νm)
    (hpos : ∀ t ∈ Icc t0 T, 0 < v1 t) (hlow : ∀ t ∈ Icc t0 T, -θ * v1 t ≤ v2 t) :
    ∀ u ∈ Icc t0 T, ∀ t ∈ Icc t0 T, u ≤ t →
      v1 u ≤ exp (C1 * ρ0 ^ 2 / h + H * (T - t0) * (θ ^ 2 + C1 * θ)) * v1 t := by
  have hC1 := W.C1_pos
  have hθ := W.θ_pos
  have hh := W.h_pos
  have hH := W.H_pos
  have hc0 : 0 ≤ H * (θ ^ 2 + C1 * θ) := by positivity
  have hΦ : ∀ t ∈ Icc t0 T, HasDerivWithinAt
      (fun t => log (v1 t) + C1 / h * (ρ0 ^ 2 * exp (h * s t)) +
        H * (θ ^ 2 + C1 * θ) * (t - t0))
      ((a11 t * v1 t + a12 t * v2 t) / v1 t +
        C1 / h * (ρ0 ^ 2 * (exp (h * s t) * (h * ν t))) + H * (θ ^ 2 + C1 * θ))
      (Icc t0 T) t := fun t ht =>
    ((W.dlog hpos ht).add ((W.dr ht).const_mul (C1 / h))).add (hasDerivWithinAt_lin _ t0 _ t)
  have hnn : ∀ t ∈ Icc t0 T, 0 ≤ (a11 t * v1 t + a12 t * v2 t) / v1 t +
        C1 / h * (ρ0 ^ 2 * (exp (h * s t) * (h * ν t))) + H * (θ ^ 2 + C1 * θ) := by
    intro t ht
    have hv := hpos t ht
    have hν := W.ν_pos ht
    have hq : -(ν t * (C1 * (ρ0 ^ 2 * exp (h * s t)) + θ ^ 2)) - C1 * ν t * θ ≤
        (a11 t * v1 t + a12 t * v2 t) / v1 t := by
      rw [le_div_iff₀ hv]
      have h1 := (abs_le.1 (W.a11_abs t ht)).1
      have e1 := mul_le_mul_of_nonneg_right h1 hv.le
      have e2 := mul_le_mul_of_nonneg_left (hlow t ht) (W.a12_nonneg ht)
      have e3 : a12 t * (θ * v1 t) ≤ C1 * ν t * (θ * v1 t) :=
        mul_le_mul_of_nonneg_right (W.a12_le t ht) (by positivity)
      linarith
    have hr : C1 / h * (ρ0 ^ 2 * (exp (h * s t) * (h * ν t))) =
        C1 * (ρ0 ^ 2 * exp (h * s t)) * ν t := by field_simp
    have h5 : 0 ≤ (H - ν t) * (θ ^ 2 + C1 * θ) :=
      mul_nonneg (by linarith [W.ν_le t ht]) (by positivity)
    rw [hr]
    linarith
  intro u hu t ht hut
  have hm : log (v1 u) + C1 / h * (ρ0 ^ 2 * exp (h * s u)) + H * (θ ^ 2 + C1 * θ) * (u - t0) ≤
      log (v1 t) + C1 / h * (ρ0 ^ 2 * exp (h * s t)) + H * (θ ^ 2 + C1 * θ) * (t - t0) :=
    mono_of_deriv_nonneg hΦ hnn u hu t ht hut
  have hlog : log (v1 u) ≤
      log (v1 t) + (C1 * ρ0 ^ 2 / h + H * (T - t0) * (θ ^ 2 + C1 * θ)) := by
    have a1 : C1 / h * (ρ0 ^ 2 * exp (h * s t)) ≤ C1 / h * ρ0 ^ 2 :=
      mul_le_mul_of_nonneg_left (W.r_le ht) (by positivity)
    have a2 : 0 ≤ C1 / h * (ρ0 ^ 2 * exp (h * s u)) := by
      have := W.r_pos u; positivity
    have a3 : H * (θ ^ 2 + C1 * θ) * (t - t0) ≤ H * (θ ^ 2 + C1 * θ) * (T - t0) :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2]) hc0
    have a4 : 0 ≤ H * (θ ^ 2 + C1 * θ) * (u - t0) := mul_nonneg hc0 (by linarith [hu.1])
    have a5 : C1 / h * ρ0 ^ 2 = C1 * ρ0 ^ 2 / h := by ring
    linarith
  calc v1 u = exp (log (v1 u)) := (Real.exp_log (hpos u hu)).symm
    _ ≤ exp (log (v1 t) + (C1 * ρ0 ^ 2 / h + H * (T - t0) * (θ ^ 2 + C1 * θ))) :=
      Real.exp_le_exp.2 hlog
    _ = exp (C1 * ρ0 ^ 2 / h + H * (T - t0) * (θ ^ 2 + C1 * θ)) * v1 t := by
      rw [Real.exp_add, Real.exp_log (hpos t ht)]; ring

/-- Upper bound for the total growth, using `∫ √r ds ≤ 2 ρ0 / h`. -/
theorem WaveSys.growth_upper (W : WaveSys t0 T v1 v2 a11 a12 a21 a22 ν s c1 C1 θ ρ0 h H νm)
    {Cu : ℝ} (hCu : 0 ≤ Cu) (hpos : ∀ t ∈ Icc t0 T, 0 < v1 t)
    (hup : ∀ t ∈ Icc t0 T, v2 t ≤ Cu * (ρ0 * exp (h * s t / 2) + θ) * v1 t) :
    v1 T ≤ exp (C1 * ρ0 ^ 2 / h + 2 * C1 * Cu * ρ0 / h +
      H * (T - t0) * (θ ^ 2 + C1 * Cu * θ)) * v1 t0 := by
  have hC1 := W.C1_pos
  have hθ := W.θ_pos
  have hh := W.h_pos
  have hH := W.H_pos
  have hρ0 := W.ρ0_pos
  have hc0 : 0 ≤ H * (θ ^ 2 + C1 * Cu * θ) := by positivity
  have hΦ : ∀ t ∈ Icc t0 T, HasDerivWithinAt
      (fun t => log (v1 t) - C1 / h * (ρ0 ^ 2 * exp (h * s t)) -
        2 * C1 * Cu / h * (ρ0 * exp (h * s t / 2)) - H * (θ ^ 2 + C1 * Cu * θ) * (t - t0))
      ((a11 t * v1 t + a12 t * v2 t) / v1 t -
        C1 / h * (ρ0 ^ 2 * (exp (h * s t) * (h * ν t))) -
        2 * C1 * Cu / h * (ρ0 * (exp (h * s t / 2) * (h * ν t / 2))) -
        H * (θ ^ 2 + C1 * Cu * θ))
      (Icc t0 T) t := fun t ht =>
    (((W.dlog hpos ht).sub ((W.dr ht).const_mul (C1 / h))).sub
      ((W.dρ ht).const_mul (2 * C1 * Cu / h))).sub (hasDerivWithinAt_lin _ t0 _ t)
  have hnp : ∀ t ∈ Icc t0 T, (a11 t * v1 t + a12 t * v2 t) / v1 t -
        C1 / h * (ρ0 ^ 2 * (exp (h * s t) * (h * ν t))) -
        2 * C1 * Cu / h * (ρ0 * (exp (h * s t / 2) * (h * ν t / 2))) -
        H * (θ ^ 2 + C1 * Cu * θ) ≤ 0 := by
    intro t ht
    have hv := hpos t ht
    have hν := W.ν_pos ht
    have hE0 : 0 < exp (h * s t / 2) := Real.exp_pos _
    have hq : (a11 t * v1 t + a12 t * v2 t) / v1 t ≤
        ν t * (C1 * (ρ0 ^ 2 * exp (h * s t)) + θ ^ 2) +
          C1 * ν t * (Cu * (ρ0 * exp (h * s t / 2) + θ)) := by
      rw [div_le_iff₀ hv]
      have h1 := (abs_le.1 (W.a11_abs t ht)).2
      have e1 := mul_le_mul_of_nonneg_right h1 hv.le
      have e2 := mul_le_mul_of_nonneg_left (hup t ht) (W.a12_nonneg ht)
      have e3 : a12 t * (Cu * (ρ0 * exp (h * s t / 2) + θ) * v1 t) ≤
          C1 * ν t * (Cu * (ρ0 * exp (h * s t / 2) + θ) * v1 t) :=
        mul_le_mul_of_nonneg_right (W.a12_le t ht) (by positivity)
      linarith
    have hr : C1 / h * (ρ0 ^ 2 * (exp (h * s t) * (h * ν t))) =
        C1 * (ρ0 ^ 2 * exp (h * s t)) * ν t := by field_simp
    have hr2 : 2 * C1 * Cu / h * (ρ0 * (exp (h * s t / 2) * (h * ν t / 2))) =
        C1 * Cu * (ρ0 * exp (h * s t / 2)) * ν t := by field_simp
    have h5 : 0 ≤ (H - ν t) * (θ ^ 2 + C1 * Cu * θ) :=
      mul_nonneg (by linarith [W.ν_le t ht]) (by positivity)
    rw [hr, hr2]
    linarith
  have hT : T ∈ Icc t0 T := right_mem_Icc.2 W.lt.le
  have h0 : t0 ∈ Icc t0 T := left_mem_Icc.2 W.lt.le
  have hm : log (v1 T) - C1 / h * (ρ0 ^ 2 * exp (h * s T)) -
        2 * C1 * Cu / h * (ρ0 * exp (h * s T / 2)) - H * (θ ^ 2 + C1 * Cu * θ) * (T - t0) ≤
      log (v1 t0) - C1 / h * (ρ0 ^ 2 * exp (h * s t0)) -
        2 * C1 * Cu / h * (ρ0 * exp (h * s t0 / 2)) - H * (θ ^ 2 + C1 * Cu * θ) * (t0 - t0) :=
    anti_of_deriv_nonpos hΦ hnp t0 h0 T hT W.lt.le
  have hlog : log (v1 T) ≤ log (v1 t0) + (C1 * ρ0 ^ 2 / h + 2 * C1 * Cu * ρ0 / h +
      H * (T - t0) * (θ ^ 2 + C1 * Cu * θ)) := by
    have a1 : C1 / h * (ρ0 ^ 2 * exp (h * s T)) ≤ C1 / h * ρ0 ^ 2 :=
      mul_le_mul_of_nonneg_left (W.r_le hT) (by positivity)
    have a2 : 0 ≤ C1 / h * (ρ0 ^ 2 * exp (h * s t0)) := by
      have := W.r_pos t0; positivity
    have a3 : 2 * C1 * Cu / h * (ρ0 * exp (h * s T / 2)) ≤ 2 * C1 * Cu / h * ρ0 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have := W.exp_half_le_one hT
      nlinarith
    have a4 : 0 ≤ 2 * C1 * Cu / h * (ρ0 * exp (h * s t0 / 2)) := by positivity
    have a5 : C1 / h * ρ0 ^ 2 = C1 * ρ0 ^ 2 / h := by ring
    have a6 : 2 * C1 * Cu / h * ρ0 = 2 * C1 * Cu * ρ0 / h := by ring
    have a7 : H * (θ ^ 2 + C1 * Cu * θ) * (t0 - t0) = 0 := by ring
    linarith
  calc v1 T = exp (log (v1 T)) := (Real.exp_log (hpos T hT)).symm
    _ ≤ exp (log (v1 t0) + (C1 * ρ0 ^ 2 / h + 2 * C1 * Cu * ρ0 / h +
          H * (T - t0) * (θ ^ 2 + C1 * Cu * θ))) := Real.exp_le_exp.2 hlog
    _ = exp (C1 * ρ0 ^ 2 / h + 2 * C1 * Cu * ρ0 / h +
          H * (T - t0) * (θ ^ 2 + C1 * Cu * θ)) * v1 t0 := by
      rw [Real.exp_add, Real.exp_log (hpos t0 h0)]; ring

/-- Lower bound for the growth on a final interval where the slope is at least `zl`. -/
theorem WaveSys.growth_final (W : WaveSys t0 T v1 v2 a11 a12 a21 a22 ν s c1 C1 θ ρ0 h H νm)
    {t2 zl : ℝ} (ht2 : t0 ≤ t2) (ht2T : t2 ≤ T) (hzl : 0 ≤ zl)
    (hpos : ∀ t ∈ Icc t0 T, 0 < v1 t) (hz : ∀ t ∈ Icc t2 T, zl * v1 t ≤ v2 t) :
    exp (c1 * zl * νm * (T - t2) - (C1 * ρ0 ^ 2 / h + H * (T - t0) * θ ^ 2)) * v1 t2
      ≤ v1 T := by
  have hc1 := W.c1_pos
  have hC1 := W.C1_pos
  have hθ := W.θ_pos
  have hh := W.h_pos
  have hH := W.H_pos
  have hsub : Icc t2 T ⊆ Icc t0 T := Icc_subset_Icc ht2 le_rfl
  have hΦ : ∀ t ∈ Icc t2 T, HasDerivWithinAt
      (fun t => log (v1 t) + C1 / h * (ρ0 ^ 2 * exp (h * s t)) + H * θ ^ 2 * (t - t0) -
        c1 * zl * νm * (t - t2))
      ((a11 t * v1 t + a12 t * v2 t) / v1 t +
        C1 / h * (ρ0 ^ 2 * (exp (h * s t) * (h * ν t))) + H * θ ^ 2 - c1 * zl * νm)
      (Icc t2 T) t := fun t ht =>
    ((((W.dlog hpos (hsub ht)).mono hsub).add
      (((W.dr (hsub ht)).mono hsub).const_mul (C1 / h))).add
      (hasDerivWithinAt_lin _ t0 _ t)).sub (hasDerivWithinAt_lin _ t2 _ t)
  have hnn : ∀ t ∈ Icc t2 T, 0 ≤ (a11 t * v1 t + a12 t * v2 t) / v1 t +
        C1 / h * (ρ0 ^ 2 * (exp (h * s t) * (h * ν t))) + H * θ ^ 2 - c1 * zl * νm := by
    intro t ht
    have ht0 := hsub ht
    have hv := hpos t ht0
    have hν := W.ν_pos ht0
    have hq : -(ν t * (C1 * (ρ0 ^ 2 * exp (h * s t)) + θ ^ 2)) + c1 * ν t * zl ≤
        (a11 t * v1 t + a12 t * v2 t) / v1 t := by
      rw [le_div_iff₀ hv]
      have h1 := (abs_le.1 (W.a11_abs t ht0)).1
      have e1 := mul_le_mul_of_nonneg_right h1 hv.le
      have e2 := mul_le_mul_of_nonneg_left (hz t ht) (W.a12_nonneg ht0)
      have e3 : c1 * ν t * (zl * v1 t) ≤ a12 t * (zl * v1 t) :=
        mul_le_mul_of_nonneg_right (W.a12_ge t ht0) (by positivity)
      linarith
    have hr : C1 / h * (ρ0 ^ 2 * (exp (h * s t) * (h * ν t))) =
        C1 * (ρ0 ^ 2 * exp (h * s t)) * ν t := by field_simp
    have h5 : 0 ≤ (H - ν t) * θ ^ 2 :=
      mul_nonneg (by linarith [W.ν_le t ht0]) (by positivity)
    have h6 : 0 ≤ c1 * zl * (ν t - νm) :=
      mul_nonneg (by positivity) (by linarith [W.ν_ge t ht0])
    rw [hr]
    linarith
  have hT : T ∈ Icc t2 T := right_mem_Icc.2 ht2T
  have h2 : t2 ∈ Icc t2 T := left_mem_Icc.2 ht2T
  have hm : log (v1 t2) + C1 / h * (ρ0 ^ 2 * exp (h * s t2)) + H * θ ^ 2 * (t2 - t0) -
        c1 * zl * νm * (t2 - t2) ≤
      log (v1 T) + C1 / h * (ρ0 ^ 2 * exp (h * s T)) + H * θ ^ 2 * (T - t0) -
        c1 * zl * νm * (T - t2) :=
    mono_of_deriv_nonneg hΦ hnn t2 h2 T hT ht2T
  have hlog : log (v1 t2) +
      (c1 * zl * νm * (T - t2) - (C1 * ρ0 ^ 2 / h + H * (T - t0) * θ ^ 2)) ≤ log (v1 T) := by
    have a1 : C1 / h * (ρ0 ^ 2 * exp (h * s T)) ≤ C1 / h * ρ0 ^ 2 :=
      mul_le_mul_of_nonneg_left (W.r_le (hsub hT)) (by positivity)
    have a2 : 0 ≤ C1 / h * (ρ0 ^ 2 * exp (h * s t2)) := by
      have := W.r_pos t2; positivity
    have a4 : 0 ≤ H * θ ^ 2 * (t2 - t0) := mul_nonneg (by positivity) (by linarith)
    have a5 : C1 / h * ρ0 ^ 2 = C1 * ρ0 ^ 2 / h := by ring
    have a7 : c1 * zl * νm * (t2 - t2) = 0 := by ring
    linarith
  calc exp (c1 * zl * νm * (T - t2) - (C1 * ρ0 ^ 2 / h + H * (T - t0) * θ ^ 2)) * v1 t2
      = exp (log (v1 t2) +
          (c1 * zl * νm * (T - t2) - (C1 * ρ0 ^ 2 / h + H * (T - t0) * θ ^ 2))) := by
        rw [Real.exp_add, Real.exp_log (hpos t2 (hsub h2))]; ring
    _ ≤ exp (log (v1 T)) := Real.exp_le_exp.2 hlog
    _ = v1 T := Real.exp_log (hpos T (hsub hT))

end SQG.Stretch
