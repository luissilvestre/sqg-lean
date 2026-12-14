/-
Helper file for `Sqg/Strip/Spectrum.lean`: the block algebra of Lemma `l:complement`
(`sqg.tex`, lines 1274–1307) and uniqueness of critical triples for abstract bilinear forms.

`V` is a real vector space with a positive semidefinite symmetric form `ip`, a unit vector `u`
and two symmetric forms `d = ⟨·, 𝒟 ·⟩/𝔟`, `k = ⟨·, 𝒦 ·⟩/𝔟` which satisfy the bounds (e:blocksD),
(e:blocksK) (`Blocks`). A critical triple (`Crit`) is `(ζ, q, P)` with `𝒟 q = -ζ P`,
`𝒦 P = ζ q`, `⟨q, 𝒟 q⟩ = -1` in the weak sense (after the normalization `𝔟 = 1`).

No square roots or inverses of operators are used: the inverse of `𝒦` only appears through
`P = ζ 𝒦⁻¹ q`, and the Schur complements are obtained by testing the forms on suitable vectors.
-/
import Mathlib

open Real

noncomputable section

namespace SQG.BlockAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Cauchy–Schwarz for a positive semidefinite symmetric bilinear form. -/
theorem cs (B : LinearMap.BilinForm ℝ V) (hs : ∀ x y, B x y = B y x) (hp : ∀ x, 0 ≤ B x x)
    (x y : V) : B x y ^ 2 ≤ B x x * B y y := by
  have h : ∀ t : ℝ, 0 ≤ B y y * (t * t) + 2 * B x y * t + B x x := by
    intro t
    have := hp (x + t • y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this
    rw [hs y x] at this
    nlinarith
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

/-- The bounds (e:blocksD), (e:blocksK) for the forms `d = ⟨·, 𝒟 ·⟩/𝔟`, `k = ⟨·, 𝒦 ·⟩/𝔟`. -/
structure Blocks (ip d k : LinearMap.BilinForm ℝ V) (u : V) (m ϑ c C : ℝ) : Prop where
  ip_symm : ∀ x y, ip x y = ip y x
  ip_nonneg : ∀ x, 0 ≤ ip x x
  d_symm : ∀ x y, d x y = d y x
  k_symm : ∀ x y, k x y = k y x
  u_unit : ip u u = 1
  c_pos : 0 < c
  ϑ_pos : 0 < ϑ
  ϑ_le : ϑ ≤ 1
  m_nonneg : 0 ≤ m
  A_bound : ∀ e f, |d f e + m * ip f u * ip u e| ≤ C * √(ip e e) * √(ip f f)
  A_lower : ∀ e, ip u e = 0 → c * ip e e ≤ d e e
  K_lower : ∀ e, c * (ϑ * ip u e ^ 2 + (ip e e - ip u e ^ 2)) ≤ k e e
  K_upper : ∀ e, k e e ≤ C * (ϑ * ip u e ^ 2 + (ip e e - ip u e ^ 2))
  K_off : ∀ g, |k g u - k u u * ip g u| ≤ C * ϑ * √(ip g g)

/-- A normalized critical triple, (e:critical) with `𝔟 = 1`. -/
structure Crit (ip d k : LinearMap.BilinForm ℝ V) (u : V) (ζ : ℝ) (q P : V) : Prop where
  ζ_pos : 0 < ζ
  eqD : ∀ g, d g q = -ζ * ip g P
  eqK : ∀ g, k g P = ζ * ip g q
  norm : d q q = -1
  sign : 0 < ip u q

/-- The component orthogonal to `u`. -/
def perp (ip : LinearMap.BilinForm ℝ V) (u x : V) : V := x - ip u x • u

/-- Decomposition `x = ip u x • u + perp ip u x`. -/
theorem decomp_eq (ip : LinearMap.BilinForm ℝ V) (u x : V) :
    x = ip u x • u + perp ip u x := by
  simp [perp]

namespace Crit

theorem ip_q_P {ip d k : LinearMap.BilinForm ℝ V} {u : V} {ζ : ℝ} {q P : V}
    (hc : Crit ip d k u ζ q P) : ip q P = 1 / ζ := by
  have h1 := hc.eqD q
  rw [hc.norm] at h1
  have hζ := hc.ζ_pos.ne'
  field_simp [hζ]
  linarith

end Crit

/-- The constant `Kq` in `‖q₁‖ ≤ Kq q₀`. -/
def Kq (c C : ℝ) : ℝ := 2 * (C / c) + (C / c) ^ 2

/-- The constant `D1` in `‖p₁‖ ≤ (D1 / m) p₀`. -/
def D1 (c C : ℝ) : ℝ := 2 * C * (1 + Kq c C)

/-- The threshold for `m_*` in (e:deep). -/
def M0 (c C : ℝ) : ℝ :=
  max (max 1 (2 * C * (1 + Kq c C ^ 2))) (4 * (C * D1 c C + D1 c C ^ 2) / c)

namespace Blocks

variable {ip d k : LinearMap.BilinForm ℝ V} {u : V} {m ϑ c C : ℝ}

section basic

variable (h : Blocks ip d k u m ϑ c C)
include h

theorem ip_sq_le (x y : V) : ip x y ^ 2 ≤ ip x x * ip y y :=
  cs ip h.ip_symm h.ip_nonneg x y

theorem abs_ip_le (x y : V) : |ip x y| ≤ √(ip x x) * √(ip y y) := by
  rw [← Real.sqrt_mul (h.ip_nonneg x)]
  exact Real.abs_le_sqrt (h.ip_sq_le x y)

theorem ip_add_le (x y : V) : ip (x + y) (x + y) ≤ 2 * ip x x + 2 * ip y y := by
  have h0 := h.ip_nonneg (x - y)
  have h1 : ip (x + y) (x + y) + ip (x - y) (x - y) = 2 * ip x x + 2 * ip y y := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, h.ip_symm y x]
    ring
  linarith

theorem u_sq_le (x : V) : ip u x ^ 2 ≤ ip x x := by
  have := h.ip_sq_le u x
  rwa [h.u_unit, one_mul] at this

theorem ip_u_perp (x : V) : ip u (perp ip u x) = 0 := by
  simp [perp, h.u_unit]

theorem ip_perp_u (x : V) : ip (perp ip u x) u = 0 := by
  rw [h.ip_symm]; exact h.ip_u_perp x

theorem ip_perp_perp (x : V) : ip (perp ip u x) (perp ip u x) = ip x x - ip u x ^ 2 := by
  simp only [perp, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    h.u_unit, h.ip_symm x u]
  ring

theorem ip_decomp (x : V) : ip x x = ip u x ^ 2 + ip (perp ip u x) (perp ip u x) := by
  linarith [h.ip_perp_perp x]

theorem ip_decomp_pair (x y : V) :
    ip x y = ip u x * ip u y + ip (perp ip u x) (perp ip u y) := by
  simp only [perp, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    h.u_unit, h.ip_symm x u]
  ring

theorem k_nonneg (x : V) : 0 ≤ k x x :=
  le_trans (mul_nonneg h.c_pos.le (add_nonneg (mul_nonneg h.ϑ_pos.le (sq_nonneg _))
    (sub_nonneg.2 (h.u_sq_le x)))) (h.K_lower x)

theorem k_sq_le (x y : V) : k x y ^ 2 ≤ k x x * k y y := cs k h.k_symm h.k_nonneg x y

theorem k0_lower : c * ϑ ≤ k u u := by
  have := h.K_lower u
  simpa [h.u_unit] using this

theorem k0_upper : k u u ≤ C * ϑ := by
  have := h.K_upper u
  simpa [h.u_unit] using this

theorem c_le_C : c ≤ C :=
  le_of_mul_le_mul_right (h.k0_lower.trans h.k0_upper) h.ϑ_pos

theorem C_pos : 0 < C := h.c_pos.trans_le h.c_le_C

theorem k0_pos : 0 < k u u := (mul_pos h.c_pos h.ϑ_pos).trans_le h.k0_lower

/-- `𝒦/𝔟 ≤ C`. -/
theorem k_le (x : V) : k x x ≤ C * ip x x := by
  refine (h.K_upper x).trans (mul_le_mul_of_nonneg_left ?_ h.C_pos.le)
  nlinarith [sq_nonneg (ip u x), h.ϑ_le]

/-- `𝒦/𝔟 ≥ c ϑ`. -/
theorem k_ge (x : V) : c * ϑ * ip x x ≤ k x x := by
  refine le_trans ?_ (h.K_lower x)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h.c_pos.le
  nlinarith [h.u_sq_le x, h.ϑ_le]

theorem k_perp_lower {x : V} (hx : ip u x = 0) : c * ip x x ≤ k x x := by
  have := h.K_lower x
  simpa [hx] using this

theorem k_perp_u {x : V} (hx : ip u x = 0) : |k x u| ≤ C * ϑ * √(ip x x) := by
  have := h.K_off x
  rw [h.ip_symm x u, hx] at this
  simpa using this

theorem abs_k_perp_u_div_k0 {x : V} (hx : ip u x = 0) :
    |k x u / k u u| ≤ (C / c) * √(ip x x) := by
  have hk0 := h.k0_pos
  have hcϑ : 0 < c * ϑ := mul_pos h.c_pos h.ϑ_pos
  rw [abs_div, abs_of_pos hk0, div_le_iff₀ hk0]
  calc |k x u| ≤ C * ϑ * √(ip x x) := h.k_perp_u hx
    _ = (C / c) * √(ip x x) * (c * ϑ) := by field_simp [h.c_pos.ne']
    _ ≤ (C / c) * √(ip x x) * k u u :=
      mul_le_mul_of_nonneg_left h.k0_lower (by have := h.C_pos; have := h.c_pos; positivity)

/-- The Schur complement of `𝒦` on `u^⊥` is bounded below. -/
theorem schur {x : V} (hx : ip u x = 0) : c * ip x x * k u u ≤ k x x * k u u - k x u ^ 2 := by
  have hk0 := h.k0_pos
  set a : ℝ := -(k x u) / k u u with ha
  have h1 := h.K_lower (x + a • u)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    h.u_unit, hx, h.ip_symm x u, h.k_symm u x] at h1
  have h2 : a * k u u = -(k x u) := by rw [ha]; field_simp [hk0.ne']
  have hzero : a * (k x u + a * k u u) = 0 := by rw [h2]; ring
  have h3 : c * ip x x ≤ k x x + a * k x u := by
    have hnonneg : 0 ≤ c * (ϑ * a ^ 2) := by have := h.c_pos; have := h.ϑ_pos; positivity
    have h1' : c * (ϑ * a ^ 2) + c * ip x x ≤ k x x + a * k x u := by
      have : (0 + a * 1) ^ 2 = a ^ 2 := by ring
      have : ip x x + a * 0 + a * (0 + a * 1) - (0 + a * 1) ^ 2 = ip x x := by ring
      linarith
    linarith
  have h4 : (k x x + a * k x u) * k u u = k x x * k u u - k x u ^ 2 := by
    have : a * k x u * k u u = (a * k u u) * k x u := by ring
    rw [add_mul, this, h2]; ring
  rw [← h4]
  exact mul_le_mul_of_nonneg_right h3 hk0.le

/-- The Schur complement quadratic form `S(x, y) = k x y - (k x u * k y u) / k u u`. -/
def schurVal (_ : Blocks ip d k u m ϑ c C) (x y : V) : ℝ := k x y - k x u * k y u / k u u

theorem schurVal_lower {x : V} (hx : ip u x = 0) : c * ip x x ≤ h.schurVal x x := by
  unfold schurVal
  have hk0 := h.k0_pos
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
  have h1 := h.schur hx
  rw [div_le_iff₀ hk0]
  linarith

theorem schurVal_nonneg {x : V} (hx : ip u x = 0) : 0 ≤ h.schurVal x x :=
  le_trans (mul_nonneg h.c_pos.le (h.ip_nonneg x)) (h.schurVal_lower hx)

theorem schurVal_upper (x : V) : h.schurVal x x ≤ C * ip x x := by
  unfold schurVal
  have hsq : 0 ≤ k x u * k x u / k u u :=
    div_nonneg (mul_self_nonneg _) h.k0_pos.le
  linarith [h.k_le x]

theorem schurVal_sub_smul (x y : V) (t : ℝ) :
    h.schurVal (x - t • y) (x - t • y) =
      h.schurVal x x - 2 * t * h.schurVal y x + t ^ 2 * h.schurVal y y := by
  unfold schurVal
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    h.k_symm x y]
  ring

theorem d_perp_u {x : V} (hx : ip u x = 0) : |d x u| ≤ C * √(ip x x) := by
  have := h.A_bound u x
  rw [h.ip_symm x u, hx, h.u_unit] at this
  simpa using this

/-- `𝒟/𝔟 ≤ C`. -/
theorem d_le (x : V) : d x x ≤ C * ip x x := by
  have h1 := h.A_bound x x
  have hsq : C * √(ip x x) * √(ip x x) = C * ip x x := by
    rw [mul_assoc, Real.mul_self_sqrt (h.ip_nonneg x)]
  rw [hsq, h.ip_symm x u] at h1
  have h2 := (abs_le.1 h1).2
  nlinarith [h.m_nonneg, sq_nonneg (ip u x)]

/-- `𝒟/𝔟 ≥ -(C + m_*)`. -/
theorem d_ge (x : V) : -(C + m) * ip x x ≤ d x x := by
  have h1 := h.A_bound x x
  have hsq : C * √(ip x x) * √(ip x x) = C * ip x x := by
    rw [mul_assoc, Real.mul_self_sqrt (h.ip_nonneg x)]
  rw [hsq, h.ip_symm x u] at h1
  have h2 := (abs_le.1 h1).1
  nlinarith [h.m_nonneg, h.u_sq_le x]

theorem d_u_u : |d u u + m| ≤ C := by
  have := h.A_bound u u
  simpa [h.u_unit] using this

theorem one_le_ratio : 1 ≤ C / c := (one_le_div h.c_pos).2 h.c_le_C

theorem one_le_Kq : 1 ≤ Kq c C := by
  unfold Kq
  have hr := h.one_le_ratio
  nlinarith

theorem Kq_pos : 0 < Kq c C := lt_of_lt_of_le zero_lt_one h.one_le_Kq

end basic

/-! ### Consequences of a critical triple `Crit` -/

section crit

variable (h : Blocks ip d k u m ϑ c C) {ζ : ℝ} {q P : V} (hc : Crit ip d k u ζ q P)
include h hc

theorem ip_P_q : ip P q = 1 / ζ := by
  rw [h.ip_symm]; exact hc.ip_q_P

theorem k_P_P : k P P = 1 := by
  rw [hc.eqK P, h.ip_P_q hc]
  field_simp [hc.ζ_pos.ne']

theorem ip_q_q_pos : 0 < ip q q := by
  have h0 : 0 < ip u q ^ 2 := sq_pos_of_pos hc.sign
  exact lt_of_lt_of_le h0 (h.u_sq_le q)

theorem ip_P_P_pos : 0 < ip P P := by
  by_contra hle
  push Not at hle
  have h0 : ip P P = 0 := le_antisymm hle (h.ip_nonneg P)
  have hk := h.k_le P
  rw [h.k_P_P hc, h0, mul_zero] at hk
  linarith

/-- Key Schur complement identity on `u^⊥`:
`S(g, p₁) = ζ * (ip g q₁ - q₀ * (k g u / k u u))`. -/
theorem schurVal_p1 {g : V} (hg : ip u g = 0) :
    h.schurVal g (perp ip u P) =
      ζ * ip g (perp ip u q) - ζ * ip u q * (k g u / k u u) := by
  have hk0 := h.k0_pos.ne'
  have hku : k u P = ζ * ip u q := hc.eqK u
  have hkg : k g P = ζ * ip g q := hc.eqK g
  have hgu : ip g u = 0 := by rw [h.ip_symm]; exact hg
  have hgp : ip g q = ip g (perp ip u q) := by
    simp [perp, hgu]
  have hP : P = ip u P • u + perp ip u P := decomp_eq ip u P
  have hku' : ip u P * k u u + k (perp ip u P) u = ζ * ip u q := by
    have := hku
    conv_lhs at this => rw [hP]
    simp only [map_add, map_smul, smul_eq_mul, h.k_symm u (perp ip u P)] at this
    exact this
  have hkg' : k g (perp ip u P) = ζ * ip g (perp ip u q) - ip u P * k g u := by
    have := hkg
    rw [hgp] at this
    conv_lhs at this => rw [hP]
    simp only [map_add, map_smul, smul_eq_mul] at this
    linarith
  unfold schurVal
  rw [hkg']
  field_simp [hk0]
  linear_combination -k g u * hku'

/-- Universal bound `‖q₁‖ ≤ Kq * q₀` valid for all `m ≥ 0`, `ϑ ∈ (0, 1]`, `ζ > 0`. -/
theorem q1_bound : √(ip (perp ip u q) (perp ip u q)) ≤ Kq c C * ip u q := by
  set q0 := ip u q with hq0_def
  set q1 := perp ip u q with hq1_def
  set p1 := perp ip u P with hp1_def
  have hq0 : 0 < q0 := hc.sign
  have hq1_u : ip u q1 = 0 := h.ip_u_perp q
  have hp1_u : ip u p1 = 0 := h.ip_u_perp P
  have hζ : 0 < ζ := hc.ζ_pos
  have hcpos : 0 < c := h.c_pos
  have hCpos : 0 < C := h.C_pos
  -- Step 1: From `eqD q1`, `c * ip q1 q1 - C * q0 * √(ip q1 q1) ≤ -ζ * ip q1 p1`
  have hd_q1 : d q1 q1 + q0 * d q1 u = -ζ * ip q1 p1 := by
    have h1 := hc.eqD q1
    have hq_dec : q = q0 • u + q1 := decomp_eq ip u q
    have hP_dec : P = ip u P • u + p1 := decomp_eq ip u P
    have hq1u' : ip q1 u = 0 := h.ip_perp_u q
    conv_lhs at h1 => rw [hq_dec]
    conv_rhs at h1 => rw [hP_dec]
    simp only [map_add, map_smul, smul_eq_mul, hq1u', mul_zero, zero_add] at h1
    linarith
  have hd_low : c * ip q1 q1 - C * q0 * √(ip q1 q1) ≤ -ζ * ip q1 p1 := by
    have h1 : c * ip q1 q1 ≤ d q1 q1 := h.A_lower q1 hq1_u
    have h2 : -C * √(ip q1 q1) ≤ d q1 u := by
      have := (abs_le.1 (h.d_perp_u hq1_u)).1
      linarith
    nlinarith
  -- Step 2: From `schurVal_p1`, relate `ζ * ip q1 p1` to `S(p1, p1)` and `S(q1, p1)`
  have hSp1 : h.schurVal p1 p1 = ζ * ip q1 p1 - ζ * q0 * (k p1 u / k u u) := by
    have := h.schurVal_p1 hc hp1_u
    rwa [h.ip_symm p1 q1] at this
  have hSq1 : h.schurVal q1 p1 = ζ * ip q1 q1 - ζ * q0 * (k q1 u / k u u) :=
    h.schurVal_p1 hc hq1_u
  -- Step 3: `0 ≤ S(p1 - (ζ/C) • q1, p1 - (ζ/C) • q1)` gives half of `S(p1, p1)`
  have hhalf1 : (ζ ^ 2 / (2 * C)) * ip q1 q1 - (ζ ^ 2 / c) * q0 * √(ip q1 q1) ≤
      (1 / 2) * h.schurVal p1 p1 := by
    have hsub_u : ip u (p1 - (ζ / C) • q1) = 0 := by
      simp [hp1_u, hq1_u]
    have hnn := h.schurVal_nonneg hsub_u
    rw [h.schurVal_sub_smul p1 q1 (ζ / C)] at hnn
    have hSq1_le : h.schurVal q1 q1 ≤ C * ip q1 q1 := h.schurVal_upper q1
    have hkq1 : k q1 u / k u u ≤ (C / c) * √(ip q1 q1) :=
      (abs_le.1 (h.abs_k_perp_u_div_k0 hq1_u)).2
    have hsq_term : (ζ / C) ^ 2 * h.schurVal q1 q1 ≤ (ζ ^ 2 / C) * ip q1 q1 := by
      calc (ζ / C) ^ 2 * h.schurVal q1 q1
          ≤ (ζ / C) ^ 2 * (C * ip q1 q1) := by
            apply mul_le_mul_of_nonneg_left hSq1_le (sq_nonneg _)
        _ = (ζ ^ 2 / C) * ip q1 q1 := by field_simp [hCpos.ne']
    have hcross : (ζ / C) * h.schurVal q1 p1 ≥
        (ζ ^ 2 / C) * ip q1 q1 - (ζ ^ 2 / c) * q0 * √(ip q1 q1) := by
      rw [hSq1]
      have hmul : (ζ / C) * (ζ * q0 * (k q1 u / k u u)) ≤
          (ζ ^ 2 / c) * q0 * √(ip q1 q1) := by
        calc (ζ / C) * (ζ * q0 * (k q1 u / k u u))
            ≤ (ζ / C) * (ζ * q0 * ((C / c) * √(ip q1 q1))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply mul_le_mul_of_nonneg_left hkq1 (by positivity)
          _ = (ζ ^ 2 / c) * q0 * √(ip q1 q1) := by field_simp [hCpos.ne', hcpos.ne']
      have heq : (ζ / C) * (ζ * ip q1 q1) = (ζ ^ 2 / C) * ip q1 q1 := by ring
      linarith
    have h2c : 2 * (ζ / C) * h.schurVal q1 p1 = 2 * ((ζ / C) * h.schurVal q1 p1) := by ring
    have hhalf : ζ ^ 2 / (2 * C) * ip q1 q1 = (1 / 2) * (ζ ^ 2 / C * ip q1 q1) := by ring
    linarith
  -- Step 4: Other half of `S(p1, p1)` absorbs `ζ * q0 * (k p1 u / k u u)` by completing the square
  have hhalf2 : -(ζ ^ 2 * C ^ 2 / (2 * c ^ 3)) * q0 ^ 2 ≤
      (1 / 2) * h.schurVal p1 p1 + ζ * q0 * (k p1 u / k u u) := by
    have hS_low : c * ip p1 p1 ≤ h.schurVal p1 p1 := h.schurVal_lower hp1_u
    have hkp1 : -(C / c) * √(ip p1 p1) ≤ k p1 u / k u u := by
      have := (abs_le.1 (h.abs_k_perp_u_div_k0 hp1_u)).1
      linarith
    set sp1 := √(ip p1 p1)
    have hsq_p1 : sp1 ^ 2 = ip p1 p1 := sq_sqrt (h.ip_nonneg p1)
    have hcomp : 0 ≤ (c / 2) * (sp1 - ζ * q0 * C / c ^ 2) ^ 2 := by positivity
    have hident : (c / 2) * (sp1 - ζ * q0 * C / c ^ 2) ^ 2 =
        (c / 2) * sp1 ^ 2 - ζ * q0 * ((C / c) * sp1) +
          (ζ ^ 2 * C ^ 2 / (2 * c ^ 3)) * q0 ^ 2 := by
      field_simp [hcpos.ne']
      ring
    rw [hsq_p1] at hident
    have hkp1_mul : -(ζ * q0 * ((C / c) * sp1)) ≤ ζ * q0 * (k p1 u / k u u) := by
      nlinarith [mul_pos hζ hq0]
    linarith
  -- Step 5: Combine into quadratic inequality in `x := √(ip q1 q1)`
  have hquad : (c + ζ ^ 2 / (2 * C)) * ip q1 q1 ≤
      (C + ζ ^ 2 / c) * q0 * √(ip q1 q1) + (ζ ^ 2 * C ^ 2 / (2 * c ^ 3)) * q0 ^ 2 := by
    linarith
  set x := √(ip q1 q1)
  have hx_nn : 0 ≤ x := sqrt_nonneg _
  have hx_sq : x ^ 2 = ip q1 q1 := sq_sqrt (h.ip_nonneg q1)
  set r := C / c
  have hr : 1 ≤ r := h.one_le_ratio
  have hden : 0 < c + ζ ^ 2 / (2 * C) := by positivity
  -- Divide by `c + ζ ^ 2 / (2 * C)`
  have hquad2 : x ^ 2 ≤ 2 * r * q0 * x + r ^ 3 * q0 ^ 2 := by
    have h1 : C + ζ ^ 2 / c ≤ 2 * r * (c + ζ ^ 2 / (2 * C)) := by
      have : 2 * r * (c + ζ ^ 2 / (2 * C)) = 2 * C + ζ ^ 2 / c := by
        simp only [r]; field_simp [hcpos.ne', hCpos.ne']
      linarith
    have h2 : ζ ^ 2 * C ^ 2 / (2 * c ^ 3) ≤ r ^ 3 * (c + ζ ^ 2 / (2 * C)) := by
      have : r ^ 3 * (c + ζ ^ 2 / (2 * C)) = C ^ 3 / c ^ 2 + ζ ^ 2 * C ^ 2 / (2 * c ^ 3) := by
        simp only [r]; field_simp [hcpos.ne', hCpos.ne']
      have : 0 ≤ C ^ 3 / c ^ 2 := by positivity
      linarith
    have h3 : (c + ζ ^ 2 / (2 * C)) * x ^ 2 ≤
        (c + ζ ^ 2 / (2 * C)) * (2 * r * q0 * x + r ^ 3 * q0 ^ 2) := by
      rw [hx_sq]
      calc (c + ζ ^ 2 / (2 * C)) * ip q1 q1
          ≤ (C + ζ ^ 2 / c) * q0 * x + (ζ ^ 2 * C ^ 2 / (2 * c ^ 3)) * q0 ^ 2 := hquad
        _ ≤ (2 * r * (c + ζ ^ 2 / (2 * C))) * q0 * x +
              (r ^ 3 * (c + ζ ^ 2 / (2 * C))) * q0 ^ 2 := by
            gcongr
        _ = (c + ζ ^ 2 / (2 * C)) * (2 * r * q0 * x + r ^ 3 * q0 ^ 2) := by ring
    exact le_of_mul_le_mul_left h3 hden
  -- Conclude `x ≤ (2 * r + r ^ 2) * q0`
  show x ≤ (2 * r + r ^ 2) * q0
  by_contra hgt
  push Not at hgt
  have hK_ge_r : r ≤ 2 * r + r ^ 2 := by nlinarith
  have hx_pos : 0 < x := lt_of_le_of_lt (by positivity) hgt
  have : (2 * r + r ^ 2) * q0 * x < x ^ 2 := by nlinarith
  have : r ^ 3 * q0 ^ 2 ≤ r ^ 2 * q0 * x := by
    have h1 : r * q0 ≤ (2 * r + r ^ 2) * q0 := by nlinarith
    nlinarith
  nlinarith

theorem ip_q_le_q0_sq : ip q q ≤ (1 + Kq c C ^ 2) * ip u q ^ 2 := by
  have h1 := h.q1_bound hc
  have h2 : ip (perp ip u q) (perp ip u q) ≤ Kq c C ^ 2 * ip u q ^ 2 := by
    have hnn : 0 ≤ √(ip (perp ip u q) (perp ip u q)) := sqrt_nonneg _
    calc ip (perp ip u q) (perp ip u q)
        = √(ip (perp ip u q) (perp ip u q)) ^ 2 := (sq_sqrt (h.ip_nonneg _)).symm
      _ ≤ (Kq c C * ip u q) ^ 2 := pow_le_pow_left₀ hnn h1 2
      _ = Kq c C ^ 2 * ip u q ^ 2 := by ring
  linarith [h.ip_decomp q]

theorem sqrt_ip_q_le : √(ip q q) ≤ (1 + Kq c C) * ip u q := by
  have h1 := h.ip_q_le_q0_sq hc
  have h2 : 1 + Kq c C ^ 2 ≤ (1 + Kq c C) ^ 2 := by
    have := h.Kq_pos
    nlinarith
  have h3 : ip q q ≤ ((1 + Kq c C) * ip u q) ^ 2 := by
    calc ip q q ≤ (1 + Kq c C ^ 2) * ip u q ^ 2 := h1
      _ ≤ (1 + Kq c C) ^ 2 * ip u q ^ 2 := by gcongr
      _ = ((1 + Kq c C) * ip u q) ^ 2 := by ring
  calc √(ip q q) ≤ √(((1 + Kq c C) * ip u q) ^ 2) := sqrt_le_sqrt h3
    _ = (1 + Kq c C) * ip u q := sqrt_sq (by have := h.Kq_pos; have := hc.sign; positivity)

/-- Second half of (e:complement): `⟨f, 𝒦 f⟩ / 𝔟 ≍ ‖f‖²` for `f ⊥ q`, uniformly for all `m, ϑ`. -/
theorem complement_K {f : V} (hf : ip f q = 0) :
    (c / (Kq c C ^ 2 + 1)) * ip f f ≤ k f f ∧ k f f ≤ C * ip f f := by
  refine ⟨?_, h.k_le f⟩
  set f0 := ip u f
  set f1 := perp ip u f
  have hf_eq : f0 * ip u q + ip f1 (perp ip u q) = 0 := by
    have := h.ip_decomp_pair f q
    rw [hf] at this
    linarith
  have hf0_bound : |f0| ≤ Kq c C * √(ip f1 f1) := by
    have hq0 := hc.sign
    have h1 : |f0| * ip u q = |ip f1 (perp ip u q)| := by
      rw [← abs_of_pos hq0, ← abs_mul]
      have : f0 * ip u q = -ip f1 (perp ip u q) := by linarith
      rw [this, abs_neg]
    have h2 : |ip f1 (perp ip u q)| ≤ √(ip f1 f1) * √(ip (perp ip u q) (perp ip u q)) :=
      h.abs_ip_le f1 (perp ip u q)
    have h3 := h.q1_bound hc
    have h4 : |f0| * ip u q ≤ (Kq c C * √(ip f1 f1)) * ip u q := by
      calc |f0| * ip u q ≤ √(ip f1 f1) * (Kq c C * ip u q) :=
            h1.le.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (sqrt_nonneg _)))
        _ = (Kq c C * √(ip f1 f1)) * ip u q := by ring
    exact le_of_mul_le_mul_right h4 hq0
  have hf0_sq : f0 ^ 2 ≤ Kq c C ^ 2 * ip f1 f1 := by
    calc f0 ^ 2 = |f0| ^ 2 := (sq_abs f0).symm
      _ ≤ (Kq c C * √(ip f1 f1)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hf0_bound 2
      _ = Kq c C ^ 2 * √(ip f1 f1) ^ 2 := by ring
      _ = Kq c C ^ 2 * ip f1 f1 := by rw [sq_sqrt (h.ip_nonneg f1)]
  have hff : ip f f ≤ (Kq c C ^ 2 + 1) * ip f1 f1 := by
    linarith [h.ip_decomp f]
  have hk_low : c * ip f1 f1 ≤ k f f := by
    have h1 := h.K_lower f
    have h2 : ip f f - f0 ^ 2 = ip f1 f1 := (h.ip_perp_perp f).symm
    rw [h2] at h1
    have h3 : 0 ≤ ϑ * f0 ^ 2 := mul_nonneg h.ϑ_pos.le (sq_nonneg _)
    nlinarith [h.c_pos]
  have hden : 0 < Kq c C ^ 2 + 1 := by positivity
  calc (c / (Kq c C ^ 2 + 1)) * ip f f
      ≤ (c / (Kq c C ^ 2 + 1)) * ((Kq c C ^ 2 + 1) * ip f1 f1) := by
        apply mul_le_mul_of_nonneg_left hff (by have := h.c_pos; positivity)
    _ = c * ip f1 f1 := by field_simp [hden.ne']
    _ ≤ k f f := hk_low

/-- On `P^⊥`, the form `d` is always bounded below by `c * ip w w` where `w = e - (ip u e / ip u q) • q`. -/
theorem d_ge_c_perp_q {e : V} (he : ip e P = 0) :
    c * ip (e - (ip u e / ip u q) • q) (e - (ip u e / ip u q) • q) ≤ d e e := by
  set lam := ip u e / ip u q
  set w := e - lam • q
  have hwu : ip u w = 0 := by
    simp only [w, lam, map_sub, map_smul, smul_eq_mul]
    have hq0 := hc.sign.ne'
    field_simp [hq0]
    ring
  have hdw_low : c * ip w w ≤ d w w := h.A_lower w hwu
  have hdeq : d e q = 0 := by rw [hc.eqD e, he, mul_zero]
  have hdw_eq : d w w = d e e - lam ^ 2 := by
    simp only [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      h.d_symm q e, hdeq, hc.norm]
    ring
  nlinarith [sq_nonneg lam]

/-- In particular, `d` is nonnegative on `P^⊥`. -/
theorem complement_D_nonneg {e : V} (he : ip e P = 0) : 0 ≤ d e e :=
  le_trans (mul_nonneg h.c_pos.le (h.ip_nonneg _)) (h.d_ge_c_perp_q hc he)

/-- Universal upper bound `ζ² * ip q q ≤ C`. -/
theorem zeta_sq_ip_q_le : ζ ^ 2 * ip q q ≤ C := by
  have h1 : ζ * ip q q = k q P := (hc.eqK q).symm
  have h2 : (ζ * ip q q) ^ 2 ≤ k q q * k P P := by
    rw [h1]; exact h.k_sq_le q P
  rw [h.k_P_P hc, mul_one] at h2
  have h3 : ζ ^ 2 * ip q q ^ 2 ≤ C * ip q q := by
    have hk := h.k_le q
    nlinarith
  have hqq := h.ip_q_q_pos hc
  nlinarith

/-- Lower bound `c * ϑ ≤ ζ² * ip q q` (and `1 / C ≤ ip P P ≤ 1 / (c * ϑ)`). -/
theorem ip_P_P_bounds_of_theta : 1 / C ≤ ip P P ∧ ip P P ≤ 1 / (c * ϑ) := by
  have hC := h.C_pos
  have hcϑ : 0 < c * ϑ := mul_pos h.c_pos h.ϑ_pos
  have h1 := h.k_le P
  have h2 := h.k_ge P
  rw [h.k_P_P hc] at h1 h2
  constructor
  · rw [div_le_iff₀ hC]; linarith
  · rw [le_div_iff₀ hcϑ]; linarith

theorem zeta_sq_ip_q_ge_of_theta : c * ϑ ≤ ζ ^ 2 * ip q q := by
  have h1 : (1 / ζ) ^ 2 ≤ ip q q * ip P P := by
    rw [← hc.ip_q_P]
    exact h.ip_sq_le q P
  have hP := (h.ip_P_P_bounds_of_theta hc).2
  have hζ := hc.ζ_pos
  have hcϑ : 0 < c * ϑ := mul_pos h.c_pos h.ϑ_pos
  have h2 : 1 ≤ ζ ^ 2 * (ip q q * ip P P) := by
    have : 1 = ζ ^ 2 * (1 / ζ) ^ 2 := by field_simp [hζ.ne']
    rw [this]
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have h3 : ζ ^ 2 * (ip q q * ip P P) ≤ ζ ^ 2 * (ip q q * (1 / (c * ϑ))) := by
    have := h.ip_nonneg q
    gcongr
  have h4 : 1 ≤ ζ ^ 2 * ip q q / (c * ϑ) := by
    have : ζ ^ 2 * (ip q q * (1 / (c * ϑ))) = ζ ^ 2 * ip q q / (c * ϑ) := by ring
    linarith
  rwa [one_le_div hcϑ] at h4

/-- First half of (e:complement) for bounded `m` (i.e. `ϑ` bounded below). -/
theorem complement_D_of_theta {e : V} (he : ip e P = 0) :
    (c / (2 * (1 + C / (c * ϑ)))) * ip e e ≤ d e e ∧ d e e ≤ C * ip e e := by
  refine ⟨?_, h.d_le e⟩
  set lam := ip u e / ip u q
  set w := e - lam • q
  have hdw := h.d_ge_c_perp_q hc he
  have hwP : ip w P = -lam / ζ := by
    simp only [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      he, hc.ip_q_P]
    ring
  have hlam_sq : (lam / ζ) ^ 2 ≤ ip w w * ip P P := by
    have := h.ip_sq_le w P
    rw [hwP] at this
    simpa [neg_div, neg_sq] using this
  have hlam_q : lam ^ 2 * ip q q ≤ (C / (c * ϑ)) * ip w w := by
    have hζ := hc.ζ_pos
    have h1 : lam ^ 2 ≤ ζ ^ 2 * (ip w w * ip P P) := by
      have : lam ^ 2 = ζ ^ 2 * (lam / ζ) ^ 2 := by field_simp [hζ.ne']
      rw [this]
      exact mul_le_mul_of_nonneg_left hlam_sq (sq_nonneg _)
    have h2 : lam ^ 2 * ip q q ≤ (ζ ^ 2 * ip q q) * ip P P * ip w w := by
      calc lam ^ 2 * ip q q ≤ (ζ ^ 2 * (ip w w * ip P P)) * ip q q :=
            mul_le_mul_of_nonneg_right h1 (h.ip_nonneg q)
        _ = (ζ ^ 2 * ip q q) * ip P P * ip w w := by ring
    have h3 : (ζ ^ 2 * ip q q) * ip P P ≤ C / (c * ϑ) := by
      have hA := h.zeta_sq_ip_q_le hc
      have hB := (h.ip_P_P_bounds_of_theta hc).2
      calc (ζ ^ 2 * ip q q) * ip P P ≤ C * (1 / (c * ϑ)) := by
            apply mul_le_mul hA hB (h.ip_nonneg P) h.C_pos.le
        _ = C / (c * ϑ) := by ring
    exact h2.trans (mul_le_mul_of_nonneg_right h3 (h.ip_nonneg w))
  have hee : ip e e ≤ 2 * (1 + C / (c * ϑ)) * ip w w := by
    have hsplit : e = w + lam • q := by simp [w]
    have hadd := h.ip_add_le w (lam • q)
    rw [← hsplit] at hadd
    have hsm : ip (lam • q) (lam • q) = lam ^ 2 * ip q q := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    rw [hsm] at hadd
    linarith
  have hden' : 0 < 1 + C / (c * ϑ) := by
    have := h.c_pos; have := h.C_pos; have := h.ϑ_pos; positivity
  calc (c / (2 * (1 + C / (c * ϑ)))) * ip e e
      ≤ (c / (2 * (1 + C / (c * ϑ)))) * (2 * (1 + C / (c * ϑ)) * ip w w) := by
        apply mul_le_mul_of_nonneg_left hee (by have := h.c_pos; positivity)
    _ = c * ip w w := by field_simp [hden'.ne']
    _ ≤ d e e := hdw

/-- Lower bound on `d e e` for any `e`: `d e e ≥ -(ζ² * ip P P) * ip e e`. -/
theorem d_lower_of_crit (e : V) : -(ζ ^ 2 * ip P P) * ip e e ≤ d e e := by
  set α := ζ * ip e P
  set ec := e - α • q
  have hec : ip ec P = 0 := by
    simp only [ec, α, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hc.ip_q_P]
    field_simp [hc.ζ_pos.ne']
    ring
  have hdec_q : d ec q = 0 := by rw [hc.eqD ec, hec, mul_zero]
  have hsplit : e = α • q + ec := by simp [ec]
  have hde : d e e = -α ^ 2 + d ec ec := by
    conv_lhs => rw [hsplit]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h.d_symm q ec, hdec_q, hc.norm]
    ring
  have hnn : 0 ≤ d ec ec := h.complement_D_nonneg hc hec
  have hα : α ^ 2 ≤ ζ ^ 2 * ip P P * ip e e := by
    have := h.ip_sq_le e P
    dsimp only [α]
    nlinarith [sq_nonneg ζ]
  linarith

/-- Near-critical bounds (e:nearcrit) in terms of `Δ` (any number satisfying `Δ ≤ -1 / ip q q`
and `-(ζ² * ip P P) ≤ Δ`, which holds for the Rayleigh infimum `Δ`). -/
theorem nearcrit_bounds {Δ : ℝ}
    (hΔ_le : Δ ≤ -1 / ip q q)
    (hΔ_ge : -(ζ ^ 2 * ip P P) ≤ Δ) :
    (√(c * ϑ) * √|Δ| ≤ ζ ∧ ζ ≤ √C * √|Δ|) ∧
    (1 / |Δ| ≤ ip q q ∧ ip q q ≤ (C / (c * ϑ)) / |Δ|) ∧
    (1 / C ≤ ip P P ∧ ip P P ≤ 1 / (c * ϑ)) := by
  have hC := h.C_pos
  have hcϑ : 0 < c * ϑ := mul_pos h.c_pos h.ϑ_pos
  have hqq := h.ip_q_q_pos hc
  have hP := h.ip_P_P_bounds_of_theta hc
  have hζq_hi := h.zeta_sq_ip_q_le hc
  have hΔ_neg : Δ < 0 := lt_of_le_of_lt hΔ_le (by rw [neg_div]; exact neg_lt_zero.2 (by positivity))
  have habsΔ : |Δ| = -Δ := abs_of_neg hΔ_neg
  have habsΔ_pos : 0 < |Δ| := abs_pos.2 hΔ_neg.ne
  -- Bounds on `ip q q`
  have hq_lo : 1 / |Δ| ≤ ip q q := by
    rw [div_le_iff₀ habsΔ_pos]
    have h1 : 1 / ip q q ≤ |Δ| := by rw [habsΔ]; rw [neg_div] at hΔ_le; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hqq.le
    rw [div_mul_cancel₀ _ hqq.ne'] at h2
    linarith
  have hq_hi : ip q q ≤ (C / (c * ϑ)) / |Δ| := by
    rw [le_div_iff₀ habsΔ_pos]
    have h1 : |Δ| ≤ ζ ^ 2 * ip P P := by rw [habsΔ]; linarith
    calc ip q q * |Δ| ≤ ip q q * (ζ ^ 2 * ip P P) := mul_le_mul_of_nonneg_left h1 hqq.le
      _ = (ζ ^ 2 * ip q q) * ip P P := by ring
      _ ≤ C * (1 / (c * ϑ)) := mul_le_mul hζq_hi hP.2 (h.ip_nonneg P) hC.le
      _ = C / (c * ϑ) := by ring
  -- Bounds on `ζ`
  have hζ_lo : √(c * ϑ) * √|Δ| ≤ ζ := by
    have h1 : |Δ| ≤ ζ ^ 2 * ip P P := by rw [habsΔ]; linarith
    have h2 : c * ϑ * |Δ| ≤ ζ ^ 2 := by
      have h3 : ζ ^ 2 * ip P P ≤ ζ ^ 2 * (1 / (c * ϑ)) :=
        mul_le_mul_of_nonneg_left hP.2 (sq_nonneg _)
      have h4 : |Δ| ≤ ζ ^ 2 / (c * ϑ) := by
        have : ζ ^ 2 * (1 / (c * ϑ)) = ζ ^ 2 / (c * ϑ) := by ring
        linarith
      rwa [le_div_iff₀ hcϑ, mul_comm] at h4
    calc √(c * ϑ) * √|Δ| = √(c * ϑ * |Δ|) := (sqrt_mul hcϑ.le _).symm
      _ ≤ √(ζ ^ 2) := sqrt_le_sqrt h2
      _ = ζ := sqrt_sq hc.ζ_pos.le
  have hζ_hi : ζ ≤ √C * √|Δ| := by
    have h1 : ζ ^ 2 ≤ C * |Δ| := by
      have h2 : 1 ≤ ip q q * |Δ| := (div_le_iff₀ habsΔ_pos).1 hq_lo
      have h3 : ζ ^ 2 * ip q q ≤ C * (ip q q * |Δ|) := by nlinarith
      nlinarith
    calc ζ = √(ζ ^ 2) := (sqrt_sq hc.ζ_pos.le).symm
      _ ≤ √(C * |Δ|) := sqrt_le_sqrt h1
      _ = √C * √|Δ| := sqrt_mul hC.le _
  exact ⟨⟨hζ_lo, hζ_hi⟩, ⟨hq_lo, hq_hi⟩, hP⟩

/-- Joint projection product bound in terms of `ϑ`. -/
theorem prod_bound_of_theta : ζ * √(ip q q) * √(ip P P) ≤ √(C / (c * ϑ)) := by
  have hC := h.C_pos
  have hcϑ : 0 < c * ϑ := mul_pos h.c_pos h.ϑ_pos
  have h1 : (ζ * √(ip q q) * √(ip P P)) ^ 2 ≤ C / (c * ϑ) := by
    have hsq : (ζ * √(ip q q) * √(ip P P)) ^ 2 = (ζ ^ 2 * ip q q) * ip P P := by
      rw [mul_pow, mul_pow, sq_sqrt (h.ip_nonneg q), sq_sqrt (h.ip_nonneg P)]
    rw [hsq]
    have hA := h.zeta_sq_ip_q_le hc
    have hB := (h.ip_P_P_bounds_of_theta hc).2
    calc (ζ ^ 2 * ip q q) * ip P P ≤ C * (1 / (c * ϑ)) :=
          mul_le_mul hA hB (h.ip_nonneg P) hC.le
      _ = C / (c * ϑ) := by ring
  have hnn : 0 ≤ ζ * √(ip q q) * √(ip P P) := by
    have := hc.ζ_pos; positivity
  calc ζ * √(ip q q) * √(ip P P) = √((ζ * √(ip q q) * √(ip P P)) ^ 2) := (sqrt_sq hnn).symm
    _ ≤ √(C / (c * ϑ)) := sqrt_le_sqrt h1

/-! ### Deep regime (`m ≥ M0 c C`) -/

section deep

variable (hm : M0 c C ≤ m)
include hm

omit [AddCommGroup V] [Module ℝ V] h hc in
private theorem m_ge_one : 1 ≤ m :=
  (le_max_left _ _).trans ((le_max_left _ _).trans hm)

omit [AddCommGroup V] [Module ℝ V] h hc in
private theorem m_pos : 0 < m := lt_of_lt_of_le zero_lt_one (m_ge_one hm)

omit [AddCommGroup V] [Module ℝ V] h hc in
private theorem m_ge_q : 2 * C * (1 + Kq c C ^ 2) ≤ m :=
  (le_max_right _ _).trans ((le_max_left _ _).trans hm)

omit [AddCommGroup V] [Module ℝ V] h hc in
private theorem m_ge_D1_frac : 4 * (C * D1 c C + D1 c C ^ 2) / c ≤ m :=
  (le_max_right _ _).trans hm

omit hc hm in
private theorem D1_pos : 0 < D1 c C := by
  unfold D1
  have := h.C_pos; have := h.Kq_pos; positivity

omit hc in
private theorem C_one_add_Kq_le : C * (1 + Kq c C) ≤ m / 2 := by
  have hK : 1 ≤ Kq c C := h.one_le_Kq
  have h1 : 1 + Kq c C ≤ 1 + Kq c C ^ 2 := by nlinarith
  have h2 := m_ge_q hm
  have hC := h.C_pos
  nlinarith

omit hc in
private theorem C_le_m : C ≤ m := by
  have hK : 1 ≤ Kq c C := h.one_le_Kq
  have h2 := m_ge_q hm
  have hC := h.C_pos
  nlinarith

omit hc in
private theorem D1_le_m : D1 c C ≤ m := by
  have h1 := m_ge_D1_frac hm
  have hD := h.D1_pos
  have hcpos := h.c_pos
  have hCgec := h.c_le_C
  have h2 : D1 c C ≤ 4 * (C * D1 c C + D1 c C ^ 2) / c := by
    rw [le_div_iff₀ hcpos]
    nlinarith [sq_nonneg (D1 c C)]
  exact h2.trans h1

/-- Bounds on `q₀²` in the deep regime: `2 / (3 m) ≤ q₀² ≤ 2 / m`. -/
theorem deep_q0_sq : 2 / (3 * m) ≤ ip u q ^ 2 ∧ ip u q ^ 2 ≤ 2 / m := by
  have hm0 := m_pos hm
  have hA := h.A_bound q q
  have hsq : C * √(ip q q) * √(ip q q) = C * ip q q := by
    rw [mul_assoc, Real.mul_self_sqrt (h.ip_nonneg q)]
  rw [hsq, h.ip_symm q u, hc.norm] at hA
  have hqq := h.ip_q_le_q0_sq hc
  have hC := h.C_pos
  have hmq := m_ge_q hm
  have hCqq : C * ip q q ≤ (m / 2) * ip u q ^ 2 := by
    calc C * ip q q ≤ C * ((1 + Kq c C ^ 2) * ip u q ^ 2) :=
          mul_le_mul_of_nonneg_left hqq hC.le
      _ = (C * (1 + Kq c C ^ 2)) * ip u q ^ 2 := by ring
      _ ≤ (m / 2) * ip u q ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hlow : -(m / 2) * ip u q ^ 2 ≤ -1 + m * ip u q ^ 2 := by
    have := (abs_le.1 hA).1
    nlinarith
  have hupp : -1 + m * ip u q ^ 2 ≤ (m / 2) * ip u q ^ 2 := by
    have := (abs_le.1 hA).2
    nlinarith
  constructor
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [le_div_iff₀ hm0]
    nlinarith

/-- Bounds on `ζ * p₀` in the deep regime: `(m / 2) * q₀ ≤ ζ * p₀ ≤ (3 * m / 2) * q₀`. -/
theorem deep_zeta_p0 :
    (m / 2) * ip u q ≤ ζ * ip u P ∧ ζ * ip u P ≤ (3 * m / 2) * ip u q := by
  have h1 := hc.eqD u
  have hA := h.A_bound q u
  rw [h.u_unit, mul_one, sqrt_one, mul_one, h1] at hA
  -- `|-ζ * ip u P + m * ip u q| ≤ C * √(ip q q)`
  have hA' : |-ζ * ip u P + m * ip u q| ≤ (m / 2) * ip u q := by
    have h2 : C * √(ip q q) ≤ C * ((1 + Kq c C) * ip u q) :=
      mul_le_mul_of_nonneg_left (h.sqrt_ip_q_le hc) h.C_pos.le
    have h3 : C * ((1 + Kq c C) * ip u q) ≤ (m / 2) * ip u q := by
      have := h.C_one_add_Kq_le hm
      have hq0 := hc.sign
      nlinarith
    exact hA.trans (h2.trans h3)
  have ⟨hlo, hhi⟩ := abs_le.1 hA'
  constructor <;> linarith

theorem deep_p0_pos : 0 < ip u P := by
  have h1 := (h.deep_zeta_p0 hc hm).1
  have hm0 := m_pos hm
  have hq0 := hc.sign
  have hζ := hc.ζ_pos
  have hpos : 0 < ζ * ip u P := lt_of_lt_of_le (by positivity) h1
  exact pos_of_mul_pos_right hpos hζ.le

/-- Bounds on `‖p₁‖` relative to `p₀` (line 1305): `√(ip p₁ p₁) ≤ (D1 / m) * p₀`. -/
theorem deep_p1_bound :
    √(ip (perp ip u P) (perp ip u P)) ≤ (D1 c C / m) * ip u P := by
  set p1 := perp ip u P
  have hp1_u : ip u p1 = 0 := h.ip_u_perp P
  have hp1_u' : ip p1 u = 0 := h.ip_perp_u P
  -- From `eqD p1`: `ζ * ip p1 p1 ≤ C * √(ip q q) * √(ip p1 p1)`
  have h1 : ζ * ip p1 p1 ≤ C * √(ip q q) * √(ip p1 p1) := by
    have heq := hc.eqD p1
    have hp1P : ip p1 P = ip p1 p1 := by
      have hP := decomp_eq ip u P
      conv_lhs => rw [hP]
      simp [hp1_u', p1]
    rw [hp1P] at heq
    have hA := h.A_bound q p1
    rw [hp1_u', mul_zero, zero_mul, add_zero, heq, abs_mul, abs_neg,
      abs_of_pos hc.ζ_pos, abs_of_nonneg (h.ip_nonneg p1)] at hA
    exact hA
  have h2 : ζ * √(ip p1 p1) ≤ C * √(ip q q) := by
    set s := √(ip p1 p1)
    by_cases hp1z : s = 0
    · rw [hp1z, mul_zero]; have := h.C_pos; positivity
    · have hp1pos : 0 < s := lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm hp1z)
      have hsq : ip p1 p1 = s * s := (mul_self_sqrt (h.ip_nonneg p1)).symm
      have h1' : ζ * s * s ≤ C * √(ip q q) * s := by
        calc ζ * s * s = ζ * ip p1 p1 := by rw [hsq]; ring
          _ ≤ C * √(ip q q) * s := h1
      exact le_of_mul_le_mul_right h1' hp1pos
  have h3 : ζ * √(ip p1 p1) ≤ (D1 c C / 2) * ip u q := by
    have := h.sqrt_ip_q_le hc
    unfold D1
    have hC := h.C_pos
    nlinarith
  have h4 := (h.deep_zeta_p0 hc hm).1
  have hm0 := m_pos hm
  have hζ := hc.ζ_pos
  have h5 : m * (ζ * √(ip p1 p1)) ≤ D1 c C * (ζ * ip u P) := by
    have hD := h.D1_pos
    nlinarith
  have h6 : m * √(ip p1 p1) ≤ D1 c C * ip u P := by
    have : ζ * (m * √(ip p1 p1)) ≤ ζ * (D1 c C * ip u P) := by linarith
    exact le_of_mul_le_mul_left this hζ
  rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
  linarith

/-- Bounds on `ζ * q₀` in the deep regime: `(c / 2) * ϑ * p₀ ≤ ζ * q₀ ≤ (C + c / 2) * ϑ * p₀`. -/
theorem deep_zeta_q0 :
    (c / 2) * ϑ * ip u P ≤ ζ * ip u q ∧ ζ * ip u q ≤ (C + c / 2) * ϑ * ip u P := by
  set p1 := perp ip u P
  have hp1_u : ip u p1 = 0 := h.ip_u_perp P
  have hku : ip u P * k u u + k p1 u = ζ * ip u q := by
    have h1 := hc.eqK u
    have hP := decomp_eq ip u P
    conv_lhs at h1 => rw [hP]
    simp only [map_add, map_smul, smul_eq_mul] at h1
    rw [h.k_symm u (perp ip u P)] at h1
    exact h1
  have hkp1 : |k p1 u| ≤ (c / 2) * ϑ * ip u P := by
    have h1 : |k p1 u| ≤ C * ϑ * √(ip p1 p1) := h.k_perp_u hp1_u
    have h2 : √(ip p1 p1) ≤ (D1 c C / m) * ip u P := h.deep_p1_bound hc hm
    have h3 : C * (D1 c C / m) ≤ c / 2 := by
      have hm0 := m_pos hm
      have hcpos := h.c_pos
      have hfrac := m_ge_D1_frac hm
      have h4 : 2 * C * D1 c C / c ≤ m := by
        have hD := h.D1_pos
        have hC := h.C_pos
        have : 2 * C * D1 c C ≤ 4 * (C * D1 c C + D1 c C ^ 2) := by nlinarith
        have := div_le_div_of_nonneg_right this hcpos.le
        linarith
      rw [div_le_iff₀ hcpos] at h4
      rw [mul_div_assoc', div_le_iff₀ hm0]
      linarith
    have hϑ := h.ϑ_pos
    have hp0 := h.deep_p0_pos hc hm
    calc |k p1 u| ≤ C * ϑ * ((D1 c C / m) * ip u P) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by have := h.C_pos; positivity))
      _ = (C * (D1 c C / m)) * ϑ * ip u P := by ring
      _ ≤ (c / 2) * ϑ * ip u P := by gcongr
  have ⟨hlo, hhi⟩ := abs_le.1 hkp1
  have hk0_lo := h.k0_lower
  have hk0_hi := h.k0_upper
  have hp0 := h.deep_p0_pos hc hm
  constructor <;> nlinarith

/-- Deep-regime bounds (e:deep): `ζ ≍ √(m ϑ)`, `ip q q ≍ 1 / m`, `ip P P ≍ 1 / ϑ`. -/
theorem deep_bounds :
    (√(c / 4) * √(m * ϑ) ≤ ζ ∧ ζ ≤ √(3 * (C + c / 2) / 2) * √(m * ϑ)) ∧
    (2 / (3 * m) ≤ ip q q ∧ ip q q ≤ 2 * (1 + Kq c C ^ 2) / m) ∧
    (1 / (3 * (C + c / 2) * ϑ) ≤ ip P P ∧ ip P P ≤ 12 / (c * ϑ)) := by
  have hm0 := m_pos hm
  have hcpos := h.c_pos
  have hCpos := h.C_pos
  have hϑ := h.ϑ_pos
  have hq0 := hc.sign
  have hp0 := h.deep_p0_pos hc hm
  have hζ := hc.ζ_pos
  have ⟨hzp_lo, hzp_hi⟩ := h.deep_zeta_p0 hc hm
  have ⟨hzq_lo, hzq_hi⟩ := h.deep_zeta_q0 hc hm
  have ⟨hq0_lo, hq0_hi⟩ := h.deep_q0_sq hc hm
  -- Bounds on `ζ`
  have hζ_sq_lo : (c / 4) * (m * ϑ) ≤ ζ ^ 2 := by
    have h1 : ((m / 2) * ip u q) * ((c / 2) * ϑ * ip u P) ≤ (ζ * ip u P) * (ζ * ip u q) :=
      mul_le_mul hzp_lo hzq_lo (by positivity) (by positivity)
    have h2 : (c / 4) * (m * ϑ) * (ip u q * ip u P) ≤ ζ ^ 2 * (ip u q * ip u P) := by linarith
    exact le_of_mul_le_mul_right h2 (mul_pos hq0 hp0)
  have hζ_sq_hi : ζ ^ 2 ≤ (3 * (C + c / 2) / 2) * (m * ϑ) := by
    have h1 : (ζ * ip u P) * (ζ * ip u q) ≤ ((3 * m / 2) * ip u q) * ((C + c / 2) * ϑ * ip u P) :=
      mul_le_mul hzp_hi hzq_hi (by positivity) (by positivity)
    have h2 : ζ ^ 2 * (ip u q * ip u P) ≤ (3 * (C + c / 2) / 2) * (m * ϑ) * (ip u q * ip u P) := by
      linarith
    exact le_of_mul_le_mul_right h2 (mul_pos hq0 hp0)
  have hζ_lo : √(c / 4) * √(m * ϑ) ≤ ζ := by
    calc √(c / 4) * √(m * ϑ) = √((c / 4) * (m * ϑ)) := (sqrt_mul (by positivity) _).symm
      _ ≤ √(ζ ^ 2) := sqrt_le_sqrt hζ_sq_lo
      _ = ζ := sqrt_sq hζ.le
  have hζ_hi : ζ ≤ √(3 * (C + c / 2) / 2) * √(m * ϑ) := by
    calc ζ = √(ζ ^ 2) := (sqrt_sq hζ.le).symm
      _ ≤ √((3 * (C + c / 2) / 2) * (m * ϑ)) := sqrt_le_sqrt hζ_sq_hi
      _ = √(3 * (C + c / 2) / 2) * √(m * ϑ) := sqrt_mul (by positivity) _
  -- Bounds on `ip q q`
  have hq_lo : 2 / (3 * m) ≤ ip q q := hq0_lo.trans (h.u_sq_le q)
  have hq_hi : ip q q ≤ 2 * (1 + Kq c C ^ 2) / m := by
    have h1 := h.ip_q_le_q0_sq hc
    calc ip q q ≤ (1 + Kq c C ^ 2) * (2 / m) :=
          h1.trans (mul_le_mul_of_nonneg_left hq0_hi (by positivity))
      _ = 2 * (1 + Kq c C ^ 2) / m := by ring
  -- Bounds on `p₀²` and `ip P P`
  have hp0_sq_lo : 1 / (3 * (C + c / 2) * ϑ) ≤ ip u P ^ 2 := by
    have h1 : (m / 2) * ip u q * (ζ * ip u q) ≤ (ζ * ip u P) * ((C + c / 2) * ϑ * ip u P) :=
      mul_le_mul hzp_lo hzq_hi (by positivity) (by positivity)
    have h2 : (m / 2) * ip u q ^ 2 ≤ (C + c / 2) * ϑ * ip u P ^ 2 := by
      have : ζ * ((m / 2) * ip u q ^ 2) ≤ ζ * ((C + c / 2) * ϑ * ip u P ^ 2) := by linarith
      exact le_of_mul_le_mul_left this hζ
    have h3 : 1 / 3 ≤ (m / 2) * ip u q ^ 2 := by
      have : 2 / 3 ≤ m * ip u q ^ 2 := by
        have := (div_le_iff₀ (by positivity : 0 < 3 * m)).1 hq0_lo
        linarith
      linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hp0_sq_hi : ip u P ^ 2 ≤ 6 / (c * ϑ) := by
    have h1 : (ζ * ip u P) * ((c / 2) * ϑ * ip u P) ≤ ((3 * m / 2) * ip u q) * (ζ * ip u q) :=
      mul_le_mul hzp_hi hzq_lo (by positivity) (by positivity)
    have h2 : (c / 2) * ϑ * ip u P ^ 2 ≤ (3 * m / 2) * ip u q ^ 2 := by
      have : ζ * ((c / 2) * ϑ * ip u P ^ 2) ≤ ζ * ((3 * m / 2) * ip u q ^ 2) := by linarith
      exact le_of_mul_le_mul_left this hζ
    have h3 : (3 * m / 2) * ip u q ^ 2 ≤ 3 := by
      have : ip u q ^ 2 * m ≤ 2 := (le_div_iff₀ hm0).1 hq0_hi
      linarith
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hp1_le_p0 : ip (perp ip u P) (perp ip u P) ≤ ip u P ^ 2 := by
    have h1 := h.deep_p1_bound hc hm
    have hD_le : D1 c C / m ≤ 1 := (div_le_one hm0).2 (h.D1_le_m hm)
    have h2 : √(ip (perp ip u P) (perp ip u P)) ≤ ip u P := by
      calc √(ip (perp ip u P) (perp ip u P)) ≤ (D1 c C / m) * ip u P := h1
        _ ≤ 1 * ip u P := mul_le_mul_of_nonneg_right hD_le hp0.le
        _ = ip u P := one_mul _
    calc ip (perp ip u P) (perp ip u P)
        = √(ip (perp ip u P) (perp ip u P)) ^ 2 := (sq_sqrt (h.ip_nonneg _)).symm
      _ ≤ ip u P ^ 2 := pow_le_pow_left₀ (sqrt_nonneg _) h2 2
  have hP_lo : 1 / (3 * (C + c / 2) * ϑ) ≤ ip P P := hp0_sq_lo.trans (h.u_sq_le P)
  have hP_hi : ip P P ≤ 12 / (c * ϑ) := by
    calc ip P P = ip u P ^ 2 + ip (perp ip u P) (perp ip u P) := h.ip_decomp P
      _ ≤ 2 * (6 / (c * ϑ)) := by linarith
      _ = 12 / (c * ϑ) := by ring
  exact ⟨⟨hζ_lo, hζ_hi⟩, ⟨hq_lo, hq_hi⟩, ⟨hP_lo, hP_hi⟩⟩

/-- Joint projection product bound in the deep regime (independent of `m` and `ϑ`!). -/
theorem prod_bound_deep :
    ζ * √(ip q q) * √(ip P P) ≤ √(36 * (C + c / 2) * (1 + Kq c C ^ 2) / c) := by
  have ⟨⟨_, hζ_hi⟩, ⟨_, hq_hi⟩, ⟨_, hP_hi⟩⟩ := h.deep_bounds hc hm
  have hm0 := m_pos hm
  have hϑ := h.ϑ_pos
  have hcpos := h.c_pos
  have hCpos := h.C_pos
  have hnn : 0 ≤ ζ * √(ip q q) * √(ip P P) := by have := hc.ζ_pos; positivity
  have hsq : (ζ * √(ip q q) * √(ip P P)) ^ 2 ≤ 36 * (C + c / 2) * (1 + Kq c C ^ 2) / c := by
    have heq : (ζ * √(ip q q) * √(ip P P)) ^ 2 = ζ ^ 2 * ip q q * ip P P := by
      rw [mul_pow, mul_pow, sq_sqrt (h.ip_nonneg q), sq_sqrt (h.ip_nonneg P)]
    rw [heq]
    have hζ2 : ζ ^ 2 ≤ (3 * (C + c / 2) / 2) * (m * ϑ) := by
      calc ζ ^ 2 ≤ (√(3 * (C + c / 2) / 2) * √(m * ϑ)) ^ 2 :=
            pow_le_pow_left₀ hc.ζ_pos.le hζ_hi 2
        _ = (3 * (C + c / 2) / 2) * (m * ϑ) := by
            rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    have hqq_nn := h.ip_nonneg q
    have hPP_nn := h.ip_nonneg P
    calc ζ ^ 2 * ip q q * ip P P
        ≤ ((3 * (C + c / 2) / 2) * (m * ϑ)) * (2 * (1 + Kq c C ^ 2) / m) * (12 / (c * ϑ)) := by
          gcongr
      _ = 36 * (C + c / 2) * (1 + Kq c C ^ 2) / c := by
          field_simp [hm0.ne', hϑ.ne', hcpos.ne']
          ring
  calc ζ * √(ip q q) * √(ip P P) = √((ζ * √(ip q q) * √(ip P P)) ^ 2) := (sqrt_sq hnn).symm
    _ ≤ √(36 * (C + c / 2) * (1 + Kq c C ^ 2) / c) := sqrt_le_sqrt hsq

/-- First half of (e:complement) in the deep regime: `(c / 4) * ip e e ≤ d e e ≤ C * ip e e`
for `e ⊥ P`, completely independent of `m` and `ϑ`! -/
theorem complement_D_deep {e : V} (he : ip e P = 0) :
    (c / 4) * ip e e ≤ d e e ∧ d e e ≤ C * ip e e := by
  refine ⟨?_, h.d_le e⟩
  set e0 := ip u e
  set e1 := perp ip u e
  set p1 := perp ip u P
  have he1_u : ip u e1 = 0 := h.ip_u_perp e
  have hp0 := h.deep_p0_pos hc hm
  have hm0 := m_pos hm
  have hcpos := h.c_pos
  have hCpos := h.C_pos
  -- From `0 = ip e P = e0 * p0 + ip e1 p1`, deduce `|e0| ≤ (D1 / m) * √(ip e1 e1)`
  have he0_bound : |e0| ≤ (D1 c C / m) * √(ip e1 e1) := by
    have h1 : e0 * ip u P + ip e1 p1 = 0 := by
      have := h.ip_decomp_pair e P
      rw [he] at this
      linarith
    have h2 : |e0| * ip u P = |ip e1 p1| := by
      rw [← abs_of_pos hp0, ← abs_mul]
      have : e0 * ip u P = -ip e1 p1 := by linarith
      rw [this, abs_neg]
    have h3 : |ip e1 p1| ≤ √(ip e1 e1) * √(ip p1 p1) := h.abs_ip_le e1 p1
    have h4 := h.deep_p1_bound hc hm
    have h5 : |e0| * ip u P ≤ ((D1 c C / m) * √(ip e1 e1)) * ip u P := by
      calc |e0| * ip u P ≤ √(ip e1 e1) * ((D1 c C / m) * ip u P) :=
            h2.le.trans (h3.trans (mul_le_mul_of_nonneg_left h4 (sqrt_nonneg _)))
        _ = ((D1 c C / m) * √(ip e1 e1)) * ip u P := by ring
    exact le_of_mul_le_mul_right h5 hp0
  have hD_le : D1 c C / m ≤ 1 := (div_le_one hm0).2 (h.D1_le_m hm)
  have he0_sq : e0 ^ 2 ≤ (D1 c C / m) ^ 2 * ip e1 e1 := by
    calc e0 ^ 2 = |e0| ^ 2 := (sq_abs e0).symm
      _ ≤ ((D1 c C / m) * √(ip e1 e1)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) he0_bound 2
      _ = (D1 c C / m) ^ 2 * √(ip e1 e1) ^ 2 := by ring
      _ = (D1 c C / m) ^ 2 * ip e1 e1 := by rw [sq_sqrt (h.ip_nonneg e1)]
  have hee : ip e e ≤ 2 * ip e1 e1 := by
    have h1 : e0 ^ 2 ≤ ip e1 e1 := by
      have : (D1 c C / m) ^ 2 ≤ 1 := by
        have hD := h.D1_pos
        nlinarith [div_nonneg hD.le hm0.le]
      nlinarith [h.ip_nonneg e1]
    linarith [h.ip_decomp e]
  -- Expand `d e e = d e1 e1 + 2 * e0 * d e1 u + e0^2 * d u u`
  have hde_exp : d e e = d e1 e1 + 2 * e0 * d e1 u + e0 ^ 2 * d u u := by
    have he_dec := decomp_eq ip u e
    conv_lhs => rw [he_dec]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [h.d_symm u (perp ip u e)]
    dsimp only [e0, e1]
    ring
  have hd11 : c * ip e1 e1 ≤ d e1 e1 := h.A_lower e1 he1_u
  have hd1u : -(2 * C * (D1 c C / m) * ip e1 e1) ≤ 2 * e0 * d e1 u := by
    have hD := h.D1_pos
    have h1 : |2 * e0 * d e1 u| ≤ 2 * C * (D1 c C / m) * ip e1 e1 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
      calc 2 * |e0| * |d e1 u|
          ≤ 2 * ((D1 c C / m) * √(ip e1 e1)) * (C * √(ip e1 e1)) := by
            have := h.d_perp_u he1_u
            gcongr
        _ = 2 * C * (D1 c C / m) * (√(ip e1 e1) * √(ip e1 e1)) := by ring
        _ = 2 * C * (D1 c C / m) * ip e1 e1 := by rw [mul_self_sqrt (h.ip_nonneg e1)]
    exact (abs_le.1 h1).1
  have hduu : -((m + C) * (D1 c C / m) ^ 2 * ip e1 e1) ≤ e0 ^ 2 * d u u := by
    have h1 : -(m + C) ≤ d u u := by
      have := (abs_le.1 h.d_u_u).1
      linarith
    have h2 : -(m + C) * e0 ^ 2 ≤ e0 ^ 2 * d u u := by nlinarith [sq_nonneg e0]
    have h3 : (m + C) * e0 ^ 2 ≤ (m + C) * ((D1 c C / m) ^ 2 * ip e1 e1) :=
      mul_le_mul_of_nonneg_left he0_sq (by positivity)
    linarith
  have hsmall : 2 * C * (D1 c C / m) + (m + C) * (D1 c C / m) ^ 2 ≤ c / 2 := by
    have hC_le_m := h.C_le_m hm
    have hfrac := m_ge_D1_frac hm
    have hD := h.D1_pos
    have h1 : (m + C) * (D1 c C / m) ^ 2 ≤ 2 * D1 c C ^ 2 / m := by
      have h2 : m + C ≤ 2 * m := by linarith
      calc (m + C) * (D1 c C / m) ^ 2 ≤ (2 * m) * (D1 c C / m) ^ 2 := by gcongr
        _ = 2 * D1 c C ^ 2 / m := by field_simp [hm0.ne']
    have h2 : 2 * C * (D1 c C / m) + 2 * D1 c C ^ 2 / m =
        2 * (C * D1 c C + D1 c C ^ 2) / m := by ring
    have h3 : 2 * (C * D1 c C + D1 c C ^ 2) / m ≤ c / 2 := by
      rw [div_le_iff₀ hm0]
      have := (div_le_iff₀ hcpos).1 hfrac
      linarith
    linarith
  have hde_low : (c / 2) * ip e1 e1 ≤ d e e := by
    nlinarith [h.ip_nonneg e1]
  nlinarith

end deep

/-! ### Uniqueness of critical triples -/

/-- Uniqueness of a critical triple `(ζ, q, P)` up to null vectors of `ip`. -/
theorem crit_unique {ζ' : ℝ} {q' P' : V} (hc' : Crit ip d k u ζ' q' P') :
    ζ = ζ' ∧ ip (q' - q) (q' - q) = 0 ∧ ip (P' - P) (P' - P) = 0 := by
  -- Cross-symmetry identities:
  have h1 : ζ * ip P' q = ζ' * ip P q' := by
    have ha := hc.eqK P'
    have hb := hc'.eqK P
    rw [h.k_symm P' P] at ha
    linarith
  have h2 : ζ * ip q' P = ζ' * ip q P' := by
    have ha := hc.eqD q'
    have hb := hc'.eqD q
    rw [h.d_symm q' q] at ha
    linarith
  have h1' : ζ * ip q P' = ζ' * ip q' P := by
    rw [h.ip_symm q P', h.ip_symm q' P]; exact h1
  -- Deduce `ζ = ζ'`
  have hζ_eq : ζ = ζ' := by
    by_contra hne
    have hne2 : ζ ^ 2 - ζ' ^ 2 ≠ 0 := by
      have : ζ ^ 2 - ζ' ^ 2 = (ζ - ζ') * (ζ + ζ') := by ring
      rw [this]
      exact mul_ne_zero (sub_ne_zero.2 hne) (by linarith [hc.ζ_pos, hc'.ζ_pos])
    have hzero : (ζ ^ 2 - ζ' ^ 2) * ip q' P = 0 := by
      linear_combination ζ * h2 + ζ' * h1'
    have hq'P : ip q' P = 0 := (mul_eq_zero.1 hzero).resolve_left hne2
    have hnn := h.complement_D_nonneg hc hq'P
    rw [hc'.norm] at hnn
    linarith
  subst hζ_eq
  -- Now `ip q P' = ip q' P`
  have hsym : ip q P' = ip q' P := by
    have : ζ * (ip q P' - ip q' P) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left hc.ζ_pos.ne'
    linarith
  -- Decompose `q' = α • q + e`, `P' = α • P + f` with `α = ζ * ip q' P`
  set α := ζ * ip q' P
  set e := q' - α • q
  set f := P' - α • P
  have heP : ip e P = 0 := by
    simp only [e, α, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hc.ip_q_P]
    field_simp [hc.ζ_pos.ne']
    ring
  have hfq : ip f q = 0 := by
    simp only [f, α, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      h.ip_P_q hc]
    rw [h.ip_symm P' q, hsym]
    field_simp [hc.ζ_pos.ne']
    ring
  -- `d e e + k f f = 0`, while both are strictly coercive on `P^⊥` and `q^⊥`!
  have hdee : d e e = -ζ * ip e f := by
    have hd_e : d e q' = -ζ * ip e P' := hc'.eqD e
    have hd_q : d e q = -ζ * ip e P := hc.eqD e
    have : d e e = d e q' - α * d e q := by
      simp only [e, map_sub, map_smul, smul_eq_mul]
    rw [this, hd_e, hd_q]
    simp only [f, map_sub, map_smul, smul_eq_mul]
    ring
  have hkff : k f f = ζ * ip f e := by
    have hk_f : k f P' = ζ * ip f q' := hc'.eqK f
    have hk_P : k f P = ζ * ip f q := hc.eqK f
    have : k f f = k f P' - α * k f P := by
      simp only [f, map_sub, map_smul, smul_eq_mul]
    rw [this, hk_f, hk_P]
    simp only [e, map_sub, map_smul, smul_eq_mul]
    ring
  have hsum : d e e + k f f = 0 := by
    rw [hdee, hkff, h.ip_symm f e]; ring
  have hde_pos := (h.complement_D_of_theta hc heP).1
  have hkf_pos := (h.complement_K hc hfq).1
  have hc1 : 0 < c / (2 * (1 + C / (c * ϑ))) := by
    have := h.c_pos; have := h.C_pos; have := h.ϑ_pos; positivity
  have hc2 : 0 < c / (Kq c C ^ 2 + 1) := by
    have := h.c_pos; positivity
  have hee0 : ip e e = 0 := by
    have h0 : c / (2 * (1 + C / (c * ϑ))) * ip e e ≤ 0 := by
      have : 0 ≤ k f f := le_trans (mul_nonneg hc2.le (h.ip_nonneg f)) hkf_pos
      linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right h0 hc1) (h.ip_nonneg e)
  have hff0 : ip f f = 0 := by
    have h0 : c / (Kq c C ^ 2 + 1) * ip f f ≤ 0 := by
      have : 0 ≤ d e e := le_trans (mul_nonneg hc1.le (h.ip_nonneg e)) hde_pos
      linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right h0 hc2) (h.ip_nonneg f)
  -- Determine `α = 1` from `d q' q' = -1` and `ip u q' > 0`
  have hα_eq : α = 1 := by
    have heu : ip u e = 0 := by
      have := h.ip_sq_le u e
      rw [hee0, mul_zero] at this
      exact sq_eq_zero_iff.1 (le_antisymm this (sq_nonneg _))
    have hq'u : ip u q' = α * ip u q := by
      have : ip u e = ip u q' - α * ip u q := by simp [e]
      linarith
    have hα_pos : 0 < α := by
      have := hc'.sign
      rw [hq'u] at this
      exact pos_of_mul_pos_left this hc.sign.le
    -- Also `d e e = 0` since `0 ≤ d e e ≤ C * ip e e = 0`
    have hde0 : d e e = 0 := by
      have hhi := h.d_le e
      rw [hee0, mul_zero] at hhi
      exact le_antisymm hhi (h.complement_D_nonneg hc heP)
    have hdeq : d e q = 0 := by rw [hc.eqD e, heP, mul_zero]
    have hq'_dec : q' = e + α • q := by simp [e]
    have hα_sq : α ^ 2 = 1 := by
      have hnorm := hc'.norm
      conv_lhs at hnorm => rw [hq'_dec]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        h.d_symm q e, hdeq, hde0, hc.norm] at hnorm
      linarith
    nlinarith
  dsimp only [e, f] at hee0 hff0
  rw [hα_eq, one_smul] at hee0 hff0
  exact ⟨rfl, hee0, hff0⟩

end crit

end Blocks

end SQG.BlockAlgebra
