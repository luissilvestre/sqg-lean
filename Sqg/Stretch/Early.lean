/-
The first part of the step `j ≥ 2` in the proof of Lemma 3.1 (`sqg.tex`, Section 3):

* the old length `g` is at most `R = g(T)`, so that `ν = H g / R ≤ H`, and `ν ≥ H/2` near `T`;
* the time `te` at which `s = -S` (the beginning of the interval `𝒥`);
* up to `te` the relative vector stays close to `e₁` (variation of constants for the
  triangular system);
* from `te` on the coefficients of the relative system satisfy the hypotheses of
  `SQG.Stretch.main`.

All functions are scalar. `χ`, `ω`, `bst` are the frame components of the old matrix,
`α, β, ζ` the entries of the wave matrix `A`, and `Eχ, E12, Eω` the frame components of the
error matrix.
-/
import Sqg.Stretch.Main
import Sqg.Stretch.Asymp

open Set Real

namespace SQG.Stretch

/-- **Variation of constants before the wave.** The system is
`v' = (a11, a12; a21, -(2χ + a11)) v` with `a11, a21` tiny and `a12` merely bounded, and
`g' = χ g` with `g(u) ≤ Lr g(t)` for `u ≤ t`. Then `v` stays close to `e₁`. -/
theorem early_phase {te εP pbar Lr : ℝ} {g χ v1 v2 a11 a12 a21 : ℝ → ℝ}
    (hte : 0 ≤ te)
    (hg : ∀ t ∈ Icc 0 te, 0 < g t)
    (dg : ∀ t ∈ Icc 0 te, HasDerivWithinAt g (χ t * g t) (Icc 0 te) t)
    (ratio : ∀ u t, 0 ≤ u → u ≤ t → t ≤ te → g u ≤ Lr * g t)
    (d1 : ∀ t ∈ Icc 0 te, HasDerivWithinAt v1 (a11 t * v1 t + a12 t * v2 t) (Icc 0 te) t)
    (d2 : ∀ t ∈ Icc 0 te,
      HasDerivWithinAt v2 (a21 t * v1 t - (2 * χ t + a11 t) * v2 t) (Icc 0 te) t)
    (h10 : v1 0 = 1) (h20 : v2 0 = 0)
    (h11 : ∀ t ∈ Icc 0 te, |a11 t| ≤ εP) (h21 : ∀ t ∈ Icc 0 te, |a21 t| ≤ εP)
    (h12 : ∀ t ∈ Icc 0 te, |a12 t| ≤ pbar)
    (hεP : 0 ≤ εP) (hLr : 0 ≤ Lr) (hpbar : 0 ≤ pbar)
    (hδ2 : 2 * εP * te * Lr ^ 2 ≤ 1 / 4)
    (hδ1 : te * (2 * εP + pbar * (2 * εP * te * Lr ^ 2)) ≤ 1 / 4) :
    ∀ t ∈ Icc 0 te, |v2 t| ≤ 2 * εP * te * Lr ^ 2 ∧
      |v1 t - 1| ≤ te * (2 * εP + pbar * (2 * εP * te * Lr ^ 2)) := by
  have _ := hLr
  set δ2 := 2 * εP * te * Lr ^ 2 with hδ2def
  set δ1 := te * (2 * εP + pbar * δ2) with hδ1def
  have hδ2nn : 0 ≤ δ2 := by positivity
  -- the bound for `v2`, from `(g² v2)' = g² (a21 v1 - a11 v2)`
  have key2 : ∀ t ∈ Icc 0 te, (∀ σ ∈ Icc 0 t, |v1 σ - 1| ≤ 1 / 2 ∧ |v2 σ| ≤ 1 / 2) →
      |v2 t| ≤ δ2 := by
    intro t ht hb
    have hsub : Icc 0 t ⊆ Icc 0 te := Icc_subset_Icc le_rfl ht.2
    have hgt := hg t ht
    have hy : ∀ σ ∈ Icc 0 t, HasDerivWithinAt (fun σ => g σ ^ 2 * v2 σ)
        (g σ ^ 2 * (a21 σ * v1 σ - a11 σ * v2 σ)) (Icc 0 t) σ := by
      intro σ hσ
      have h1 := ((dg σ (hsub hσ)).mono hsub).pow 2
      have h2 := (d2 σ (hsub hσ)).mono hsub
      have h3 := h1.mul h2
      convert h3 using 1
      simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    have hbd : ∀ σ ∈ Icc 0 t,
        |g σ ^ 2 * (a21 σ * v1 σ - a11 σ * v2 σ)| ≤ 2 * εP * Lr ^ 2 * g t ^ 2 := by
      intro σ hσ
      obtain ⟨hb1, hb2⟩ := hb σ hσ
      have hv1 : |v1 σ| ≤ 3 / 2 := by
        have := abs_le.mp hb1
        rw [abs_le]; constructor <;> linarith
      have ha21 := h21 σ (hsub hσ)
      have ha11 := h11 σ (hsub hσ)
      have hgσ := hg σ (hsub hσ)
      have hgle : g σ ≤ Lr * g t := ratio σ t hσ.1 hσ.2 ht.2
      have hg2 : g σ ^ 2 ≤ Lr ^ 2 * g t ^ 2 := by
        have := pow_le_pow_left₀ hgσ.le hgle 2
        rwa [mul_pow] at this
      have hin : |a21 σ * v1 σ - a11 σ * v2 σ| ≤ 2 * εP := by
        calc |a21 σ * v1 σ - a11 σ * v2 σ| ≤ |a21 σ * v1 σ| + |a11 σ * v2 σ| := abs_sub _ _
          _ = |a21 σ| * |v1 σ| + |a11 σ| * |v2 σ| := by rw [abs_mul, abs_mul]
          _ ≤ εP * (3 / 2) + εP * (1 / 2) := by gcongr
          _ = 2 * εP := by ring
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ g σ ^ 2)]
      calc g σ ^ 2 * |a21 σ * v1 σ - a11 σ * v2 σ| ≤ (Lr ^ 2 * g t ^ 2) * (2 * εP) := by gcongr
        _ = 2 * εP * Lr ^ 2 * g t ^ 2 := by ring
    have hmv := abs_sub_le_of_deriv_bound hy hbd t ⟨ht.1, le_rfl⟩ 0 ⟨le_rfl, ht.1⟩
    simp only [h20, mul_zero, sub_zero] at hmv
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ g t ^ 2), abs_of_nonneg ht.1] at hmv
    have hg2pos : 0 < g t ^ 2 := by positivity
    have : g t ^ 2 * |v2 t| ≤ g t ^ 2 * δ2 := by
      calc g t ^ 2 * |v2 t| ≤ 2 * εP * Lr ^ 2 * g t ^ 2 * t := hmv
        _ ≤ 2 * εP * Lr ^ 2 * g t ^ 2 * te := by gcongr; exact ht.2
        _ = g t ^ 2 * δ2 := by rw [hδ2def]; ring
    exact le_of_mul_le_mul_left this hg2pos
  -- the bound for `v1`
  have key1 : ∀ t ∈ Icc 0 te, (∀ σ ∈ Icc 0 t, |v1 σ - 1| ≤ 1 / 2 ∧ |v2 σ| ≤ 1 / 2) →
      |v1 t - 1| ≤ δ1 := by
    intro t ht hb
    have hsub : Icc 0 t ⊆ Icc 0 te := Icc_subset_Icc le_rfl ht.2
    have hd : ∀ σ ∈ Icc 0 t,
        HasDerivWithinAt v1 (a11 σ * v1 σ + a12 σ * v2 σ) (Icc 0 t) σ :=
      fun σ hσ => (d1 σ (hsub hσ)).mono hsub
    have hbd : ∀ σ ∈ Icc 0 t, |a11 σ * v1 σ + a12 σ * v2 σ| ≤ 2 * εP + pbar * δ2 := by
      intro σ hσ
      have hv2 : |v2 σ| ≤ δ2 :=
        key2 σ (hsub hσ) (fun x hx => hb x ⟨hx.1, hx.2.trans hσ.2⟩)
      obtain ⟨hb1, _⟩ := hb σ hσ
      have hv1 : |v1 σ| ≤ 3 / 2 := by
        have := abs_le.mp hb1
        rw [abs_le]; constructor <;> linarith
      have ha11 := h11 σ (hsub hσ)
      have ha12 := h12 σ (hsub hσ)
      calc |a11 σ * v1 σ + a12 σ * v2 σ| ≤ |a11 σ * v1 σ| + |a12 σ * v2 σ| := abs_add_le _ _
        _ = |a11 σ| * |v1 σ| + |a12 σ| * |v2 σ| := by rw [abs_mul, abs_mul]
        _ ≤ εP * (3 / 2) + pbar * δ2 := by gcongr
        _ ≤ 2 * εP + pbar * δ2 := by linarith
    have hmv := abs_sub_le_of_deriv_bound hd hbd t ⟨ht.1, le_rfl⟩ 0 ⟨le_rfl, ht.1⟩
    rw [h10, sub_zero, abs_of_nonneg ht.1] at hmv
    have hcoef : 0 ≤ 2 * εP + pbar * δ2 := by positivity
    calc |v1 t - 1| ≤ (2 * εP + pbar * δ2) * t := hmv
      _ ≤ (2 * εP + pbar * δ2) * te := by gcongr; exact ht.2
      _ = δ1 := by rw [hδ1def]; ring
  -- bootstrap
  have hc1 : ContinuousOn v1 (Icc 0 te) := continuousOn_of_hasDerivWithinAt d1
  have hc2 : ContinuousOn v2 (Icc 0 te) := continuousOn_of_hasDerivWithinAt d2
  have hcf : ContinuousOn (fun σ => max |v1 σ - 1| |v2 σ|) (Icc 0 te) :=
    (continuous_fst.max continuous_snd).comp_continuousOn
      (ContinuousOn.prodMk (ContinuousOn.abs (hc1.sub continuousOn_const)) (ContinuousOn.abs hc2))
  have hboot : ∀ t ∈ Icc 0 te, max |v1 t - 1| |v2 t| < 1 / 2 := by
    refine bootstrap hcf ?_ ?_
    · simp [h10, h20]
    · intro t ht hσ
      have hb : ∀ σ ∈ Icc 0 t, |v1 σ - 1| ≤ 1 / 2 ∧ |v2 σ| ≤ 1 / 2 :=
        fun σ hσ' => max_le_iff.mp (hσ σ hσ')
      have h1 := key1 t ht hb
      have h2 := key2 t ht hb
      have : max |v1 t - 1| |v2 t| ≤ 1 / 4 := max_le (h1.trans hδ1) (h2.trans hδ2)
      linarith
  intro t ht
  have hb : ∀ σ ∈ Icc 0 t, |v1 σ - 1| ≤ 1 / 2 ∧ |v2 σ| ≤ 1 / 2 := fun σ hσ =>
    max_le_iff.mp (hboot σ ⟨hσ.1, hσ.2.trans ht.2⟩).le
  exact ⟨key2 t ht hb, key1 t ht hb⟩

/-- The largeness conditions used in `pre`, in terms of `L`, `l = L^{4/5}`,
`Q = exp((log L)²)` and `ρ = exp(-L^{1/10})`. -/
structure PreLarge (Wc WC β0 Kc KC τ : ℝ) (n₀ : ℕ) (L l Q ρ : ℝ) : Prop where
  one_le : 1 ≤ L
  two_le : 2 ≤ L
  one_le_l : 1 ≤ l
  L_ge : 2 / Wc ≤ L
  /-- `(log Q)² = (log L)⁴ ≤ L` -/
  logQ_le : log Q ^ 2 ≤ L
  logQ_ge : WC ≤ log Q ^ 2
  ρ_le : 4 * ρ ≤ Wc
  ρ_le_one : ρ ≤ 1
  /-- the old length before the last interval is negligible -/
  exp_small : L * exp (-(Kc * τ * l)) ≤ 1
  Q1 : 2 * L ^ 13 ≤ Wc * τ * Q
  Q2 : 4 * KC * L ^ 13 ≤ Wc * Q
  Q3 : 2 * (KC + 1) ≤ Q
  Q4 : 4 * (2 * KC + 1) * L ^ 60 ≤ Q
  Q5 : KC * L ^ 22 ≤ Q
  /-- the perturbation before the wave is negligible -/
  small : (Q ^ 3 / Q ^ n₀ + ρ) * (16 * (2 * KC + β0 + 3) * L ^ 44 * Q ^ 3) ≤ 1

/-- The conditions `PreLarge` hold for all large `L` (with `n₀ = 7`). -/
theorem preLarge_of_le {Wc WC β0 Kc KC τ : ℝ} (hWc : 0 < Wc) (hWC : Wc ≤ WC) (hβ0 : 0 < β0)
    (hKc : 0 < Kc) (hKC : Kc ≤ KC) (hτ : 0 < τ) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
      PreLarge Wc WC β0 Kc KC τ 7 L (L ^ (4 / 5 : ℝ)) (exp (log L ^ 2))
        (exp (-L ^ (1 / 10 : ℝ))) := by
  have _ := hWC
  have _ := hKC
  have _ := hβ0
  have hev : ∀ᶠ L : ℝ in Filter.atTop, PreLarge Wc WC β0 Kc KC τ 7 L (L ^ (4 / 5 : ℝ))
      (exp (log L ^ 2)) (exp (-L ^ (1 / 10 : ℝ))) := by
    filter_upwards [Filter.eventually_ge_atTop 2, Filter.eventually_ge_atTop (2 / Wc),
      ev_logQ_sq_le, ev_log_ge (max 1 WC), ev_poly_Q_rho (4 / Wc) 0 0,
      ev_exp_small (mul_pos hKc hτ), ev_poly_le_Q (2 / (Wc * τ)) 13,
      ev_poly_le_Q (4 * KC / Wc) 13, ev_poly_le_Q (2 * (KC + 1)) 0,
      ev_poly_le_Q (4 * (2 * KC + 1)) 60, ev_poly_le_Q KC 22,
      ev_poly_le_Q (2 * (16 * (2 * KC + β0 + 3))) 44,
      ev_poly_Q_rho (2 * (16 * (2 * KC + β0 + 3))) 44 3] with L h2 hWcL hlog hx hρ hexp hQ1 hQ2
      hQ3 hQ4 hQ5 hs1 hs2
    have hL1 : (1 : ℝ) ≤ L := by linarith
    have hLpos : 0 < L := by linarith
    have hQpos : 0 < exp (log L ^ 2) := exp_pos _
    have hρpos : 0 < exp (-L ^ (1 / 10 : ℝ)) := exp_pos _
    refine ⟨hL1, h2, Real.one_le_rpow hL1 (by norm_num), hWcL, hlog, ?_, ?_, ?_, hexp,
      ?_, ?_, ?_, hQ4, hQ5, ?_⟩
    · -- `WC ≤ (log Q)²`
      rw [log_exp]
      obtain ⟨-, hx⟩ := hx
      have hx1 : 1 ≤ log L := (le_max_left _ _).trans hx
      have hxW : WC ≤ log L := (le_max_right _ _).trans hx
      have a1 : log L ≤ log L ^ 2 := by nlinarith
      have a2 : log L ^ 2 ≤ (log L ^ 2) ^ 2 := by nlinarith
      linarith
    · -- `4ρ ≤ Wc`
      simp only [pow_zero, mul_one] at hρ
      rw [div_mul_eq_mul_div, div_le_iff₀ hWc] at hρ
      linarith
    · exact exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hLpos.le _))
    · rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hWc hτ)] at hQ1
      linarith
    · rw [div_mul_eq_mul_div, div_le_iff₀ hWc] at hQ2
      linarith
    · simpa using hQ3
    · generalize exp (log L ^ 2) = Q at hQpos hs1 hs2 ⊢
      generalize exp (-L ^ (1 / 10 : ℝ)) = ρ at hρpos hs2 ⊢
      have e : (Q ^ 3 / Q ^ 7 + ρ) * (16 * (2 * KC + β0 + 3) * L ^ 44 * Q ^ 3) =
          16 * (2 * KC + β0 + 3) * L ^ 44 / Q +
            16 * (2 * KC + β0 + 3) * L ^ 44 * Q ^ 3 * ρ := by
        field_simp
      rw [e]
      have : 16 * (2 * KC + β0 + 3) * L ^ 44 / Q ≤ 1 / 2 := by
        rw [div_le_iff₀ hQpos]; linarith
      linarith
  exact Filter.eventually_atTop.mp hev

/-- If `χ ≥ c` on `[a, T]` and `L e^{-c (T - a)} ≤ 1`, then `g ≤ g(T)` on `[0, T]`. -/
theorem g_le_of_growth {a T c L R : ℝ} {g χ : ℝ → ℝ} (ha : 0 ≤ a) (haT : a ≤ T)
    (g_pos : ∀ t ∈ Icc 0 T, 0 < g t)
    (dg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (χ t * g t) (Icc 0 T) t) (gT : g T = R)
    (ratio : ∀ u t, 0 ≤ u → u ≤ t → t ≤ T → g u / g t ≤ L)
    (hχ : ∀ t ∈ Icc a T, c ≤ χ t) (hc : 0 ≤ c)
    (hexp : L * exp (-(c * (T - a))) ≤ 1) : ∀ t ∈ Icc 0 T, g t ≤ R := by
  have hT : 0 ≤ T := ha.trans haT
  have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc ha le_rfl
  have hR : 0 < R := by rw [← gT]; exact g_pos T ⟨hT, le_rfl⟩
  have hψ : ∀ x ∈ Icc a T, HasDerivWithinAt (fun x => g x * exp (-c * x))
      ((χ x - c) * g x * exp (-c * x)) (Icc a T) x := by
    intro x hx
    have h1 := (dg x (hsub hx)).mono hsub
    have h2 : HasDerivWithinAt (fun x => exp (-c * x)) (exp (-c * x) * (-c * 1)) (Icc a T) x :=
      (((hasDerivAt_id x).const_mul (-c)).exp).hasDerivWithinAt
    have h3 := h1.mul h2
    convert h3 using 1
    ring
  have hmono := mono_of_deriv_nonneg hψ (fun x hx =>
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (hχ x hx)) (g_pos x (hsub hx)).le) (exp_pos _).le)
  have hkey : ∀ x ∈ Icc a T, g x ≤ R * exp (-(c * (T - x))) := by
    intro x hx
    have h : g x * exp (-c * x) ≤ g T * exp (-c * T) := hmono x hx T ⟨haT, le_rfl⟩ hx.2
    rw [gT] at h
    have h' : R * exp (-(c * (T - x))) = R * exp (-c * T) / exp (-c * x) := by
      rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring
    rw [h', le_div_iff₀ (exp_pos _)]
    exact h
  have hL1 : 1 ≤ L := by
    have := ratio T T hT le_rfl le_rfl
    rwa [div_self (g_pos T ⟨hT, le_rfl⟩).ne'] at this
  intro t ht
  by_cases hta : a ≤ t
  · have h1 := hkey t ⟨hta, ht.2⟩
    have hle : exp (-(c * (T - t))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ c * (T - t) := mul_nonneg hc (by linarith [ht.2])
      linarith
    calc g t ≤ R * exp (-(c * (T - t))) := h1
      _ ≤ R * 1 := mul_le_mul_of_nonneg_left hle hR.le
      _ = R := mul_one R
  · push Not at hta
    have h1 := ratio t a ht.1 hta.le haT
    have hga := g_pos a ⟨ha, haT⟩
    rw [div_le_iff₀ hga] at h1
    have h2 := hkey a ⟨le_rfl, haT⟩
    calc g t ≤ L * g a := h1
      _ ≤ L * (R * exp (-(c * (T - a)))) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = R * (L * exp (-(c * (T - a)))) := by ring
      _ ≤ R * 1 := mul_le_mul_of_nonneg_left hexp hR.le
      _ = R := mul_one R

/-- If `0 ≤ χ ≤ C` on `[b, T]`, `g ≤ g(T)` and `C (T - b) ≤ 1/2`, then `g ≥ g(T)/2` on `[b, T]`. -/
theorem g_ge_half {b T C R : ℝ} {g χ : ℝ → ℝ} (hb : 0 ≤ b) (hbT : b ≤ T)
    (g_pos : ∀ t ∈ Icc 0 T, 0 < g t)
    (dg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (χ t * g t) (Icc 0 T) t) (gT : g T = R)
    (hgR : ∀ t ∈ Icc 0 T, g t ≤ R)
    (hχ : ∀ t ∈ Icc b T, 0 ≤ χ t ∧ χ t ≤ C) (hC : C * (T - b) ≤ 1 / 2) :
    ∀ t ∈ Icc b T, R / 2 ≤ g t := by
  have hsub : Icc b T ⊆ Icc 0 T := Icc_subset_Icc hb le_rfl
  have hTm : T ∈ Icc b T := ⟨hbT, le_rfl⟩
  have hR : 0 < R := by rw [← gT]; exact g_pos T (hsub hTm)
  have hC0 : 0 ≤ C := (hχ T hTm).1.trans (hχ T hTm).2
  have hd : ∀ x ∈ Icc b T, HasDerivWithinAt g (χ x * g x) (Icc b T) x :=
    fun x hx => (dg x (hsub hx)).mono hsub
  have hbd : ∀ x ∈ Icc b T, |χ x * g x| ≤ C * R := by
    intro x hx
    obtain ⟨h1, h2⟩ := hχ x hx
    have hgx := g_pos x (hsub hx)
    rw [abs_of_nonneg (mul_nonneg h1 hgx.le)]
    exact mul_le_mul h2 (hgR x (hsub hx)) hgx.le hC0
  intro t ht
  have h := abs_sub_le_of_deriv_bound hd hbd T hTm t ht
  rw [gT, abs_of_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ T - t)] at h
  have h1 := (abs_le.mp h).2
  have h2 : C * (T - t) ≤ C * (T - b) := mul_le_mul_of_nonneg_left (by linarith [ht.1]) hC0
  have h3 : C * R * (T - t) ≤ R / 2 := by
    have : C * R * (T - t) = R * (C * (T - t)) := by ring
    rw [this]
    have : R * (C * (T - t)) ≤ R * (1 / 2) := mul_le_mul_of_nonneg_left (h2.trans hC) hR.le
    linarith
  linarith

/-- The scalar form of the hypotheses of Lemma 3.1 for a strip `j ≥ 2`. -/
structure PreHyp (Wc WC β0 Kc KC τ lam : ℝ) (n₀ : ℕ) (L l Q H Hp T R ρ : ℝ)
    (g χ ω bst ν s α β ζ Eχ E12 Eω v1 v2 : ℝ → ℝ) : Prop where
  -- constants
  Wc_pos : 0 < Wc
  Wc_le : Wc ≤ WC
  β0_pos : 0 < β0
  Kc_pos : 0 < Kc
  Kc_le : Kc ≤ KC
  τ_pos : 0 < τ
  τ_le : τ ≤ 1 / 4
  lam_ge : Wc ≤ lam
  lam_le : lam ≤ WC
  -- relations between the numbers of the strip
  H_eq : H = Q * Hp
  one_le_Hp : 1 ≤ Hp
  H_le : H ≤ Q ^ 3
  one_le_T : 1 ≤ T
  T_le : T ≤ L ^ 12
  /-- the last interval of the old strip lies in `[0, T]` -/
  last_le : τ * l ^ 12 / Hp ≤ T
  -- the old matrix, (e:old)–(e:lastold)
  g_pos : ∀ t ∈ Icc 0 T, 0 < g t
  dg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (χ t * g t) (Icc 0 T) t
  gT : g T = R
  ratio : ∀ u t, 0 ≤ u → u ≤ t → t ≤ T → g u / g t ≤ L
  ω_abs : ∀ t ∈ Icc 0 T, |ω t| ≤ KC * Hp
  bst_abs : ∀ t ∈ Icc 0 T, |bst t| ≤ 2 * (KC * Hp)
  χ_last : ∀ t ∈ Icc (T - τ * l ^ 12 / Hp) T,
    Kc * Hp / l ^ 11 ≤ χ t ∧ χ t ≤ KC * Hp / l ^ 11
  bst_last : ∀ t ∈ Icc (T - τ * l ^ 12 / Hp) T, Kc * Hp ≤ bst t ∧ bst t ≤ KC * Hp
  -- the time variable `s`, (e:coords)
  ν_def : ∀ t, ν t = H * g t / R
  ds : ∀ t ∈ Icc 0 T, HasDerivWithinAt s (ν t) (Icc 0 T) t
  sT : s T = 0
  -- the wave matrix, part (3) of Proposition 2.1
  early : ∀ t ∈ Icc 0 T, s t ≤ -(log Q ^ 2 / (lam / L ^ 12)) →
    |α t| ≤ (Q ^ n₀)⁻¹ ∧ |β t - β0| ≤ (Q ^ n₀)⁻¹ ∧ |ζ t| ≤ (Q ^ n₀)⁻¹
  wave : ∀ t ∈ Icc 0 T, -(log Q ^ 2 / (lam / L ^ 12)) ≤ s t →
    (Wc ≤ β t ∧ β t ≤ WC) ∧
    |α t| ≤ WC * (exp (lam / L ^ 12 * s t) / L ^ 22) + (L ^ 100)⁻¹ ∧
    (Wc * (exp (lam / L ^ 12 * s t) / L ^ 22) - (L ^ 100)⁻¹ ≤ ζ t ∧
      ζ t ≤ WC * (exp (lam / L ^ 12 * s t) / L ^ 22) + (L ^ 100)⁻¹)
  -- the error matrix, (e:matrixerr)
  err : ∀ t ∈ Icc 0 T, |Eχ t| ≤ ρ ∧ |E12 t| ≤ ρ ∧ |Eω t| ≤ ρ
  -- the relative vector, (e:relative)
  d1 : ∀ t ∈ Icc 0 T, HasDerivWithinAt v1
    ((ν t * α t + Eχ t) * v1 t + (bst t + ν t * β t + E12 t) * v2 t) (Icc 0 T) t
  d2 : ∀ t ∈ Icc 0 T, HasDerivWithinAt v2
    ((ν t * ζ t + Eω t) * v1 t - (2 * χ t + (ν t * α t + Eχ t)) * v2 t) (Icc 0 T) t
  v10 : v1 0 = 1
  v20 : v2 0 = 0
  ne : ∀ t ∈ Icc 0 T, v1 t ≠ 0 ∨ v2 t ≠ 0

set_option maxHeartbeats 1600000 in
/-- **Preparation of the wave phase for a strip `j ≥ 2`.** -/
theorem pre {Wc WC β0 Kc KC τ lam : ℝ} {n₀ : ℕ} {L l Q H Hp T R ρ : ℝ}
    {g χ ω bst ν s α β ζ Eχ E12 Eω v1 v2 : ℝ → ℝ}
    (hL : PreLarge Wc WC β0 Kc KC τ n₀ L l Q ρ)
    (h : PreHyp Wc WC β0 Kc KC τ lam n₀ L l Q H Hp T R ρ
      g χ ω bst ν s α β ζ Eχ E12 Eω v1 v2) :
    ∃ te : ℝ,
      MainHyp (Wc / 2) (WC + 1) (min Wc 1) (max WC 1) lam L H T te v1 v2
        (fun t => ν t * α t + Eχ t) (fun t => bst t + ν t * β t + E12 t)
        (fun t => ν t * ζ t + Eω t) χ ω ν s ∧
      (∀ t ∈ Icc 0 T, g t ≤ R) ∧
      (∀ t ∈ Icc 0 T, s t ≤ 0) ∧
      (∀ t ∈ Icc te T, -(log Q ^ 2 / (lam / L ^ 12)) ≤ s t) := by
  -- constants and basic positivity
  have hL1 := hL.one_le
  have hLpos : 0 < L := by linarith
  have hl1 := hL.one_le_l
  have hlpos : 0 < l := by linarith
  have hWc := h.Wc_pos
  have hlam : 0 < lam := lt_of_lt_of_le hWc h.lam_ge
  have hKc := h.Kc_pos
  have hKC : 0 < KC := lt_of_lt_of_le hKc h.Kc_le
  have hτ := h.τ_pos
  have hQ2 : 2 ≤ Q := by linarith [hL.Q3]
  have hQpos : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hHp := h.one_le_Hp
  have hHppos : 0 < Hp := by linarith
  have hHeq := h.H_eq
  have hH : 0 < H := by rw [hHeq]; positivity
  have hH1 : 1 ≤ H := by rw [hHeq]; nlinarith
  have hTnn : 0 ≤ T := by linarith [h.one_le_T]
  have hTmem : T ∈ Icc 0 T := ⟨hTnn, le_rfl⟩
  have hR : 0 < R := by rw [← h.gT]; exact h.g_pos T hTmem
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans (h.err T hTmem).1
  have hl11 : 1 ≤ l ^ 11 := one_le_pow₀ hl1
  have hl12 : 1 ≤ l ^ 12 := one_le_pow₀ hl1
  -- the number `S`
  set S := log Q ^ 2 / (lam / L ^ 12) with hSdef
  have hSlam : S * lam = log Q ^ 2 * L ^ 12 := by rw [hSdef]; field_simp
  have hS0 : 0 ≤ S := by rw [hSdef]; positivity
  have hS_ge : L ^ 12 / 2 ≤ S := by
    have h1 : lam ≤ log Q ^ 2 := h.lam_le.trans hL.logQ_ge
    have h2 : 0 < L ^ 12 := by positivity
    have h3 : lam * L ^ 12 ≤ S * lam := by
      rw [hSlam]; exact mul_le_mul_of_nonneg_right h1 h2.le
    have h4 : L ^ 12 ≤ S := by
      have : L ^ 12 * lam ≤ S * lam := by linarith
      exact le_of_mul_le_mul_right this hlam
    linarith
  have hSWc : S * Wc ≤ L ^ 13 := by
    have h1 : S * Wc ≤ S * lam := mul_le_mul_of_nonneg_left h.lam_ge hS0
    have h2 : log Q ^ 2 * L ^ 12 ≤ L * L ^ 12 :=
      mul_le_mul_of_nonneg_right hL.logQ_le (by positivity)
    calc S * Wc ≤ S * lam := h1
      _ = log Q ^ 2 * L ^ 12 := hSlam
      _ ≤ L * L ^ 12 := h2
      _ = L ^ 13 := by ring
  have hS_le : 2 * S ≤ L ^ 14 := by
    have h1 : 2 ≤ L * Wc := by have := hL.L_ge; rwa [div_le_iff₀ hWc] at this
    have h2 : 2 * S ≤ (L * Wc) * S := mul_le_mul_of_nonneg_right h1 hS0
    have h4 : L * (S * Wc) ≤ L * L ^ 13 := mul_le_mul_of_nonneg_left hSWc hLpos.le
    calc 2 * S ≤ (L * Wc) * S := h2
      _ = L * (S * Wc) := by ring
      _ ≤ L * L ^ 13 := h4
      _ = L ^ 14 := by ring
  have h2S : 2 * S ≤ τ * Q := by
    have h1 : Wc * (2 * S) ≤ Wc * (τ * Q) := by
      calc Wc * (2 * S) = 2 * (S * Wc) := by ring
        _ ≤ 2 * L ^ 13 := by linarith
        _ ≤ Wc * τ * Q := hL.Q1
        _ = Wc * (τ * Q) := by ring
    exact le_of_mul_le_mul_left h1 hWc
  have h4S : 4 * KC * S ≤ Q := by
    have h1 : Wc * (4 * KC * S) ≤ Wc * Q := by
      calc Wc * (4 * KC * S) = 4 * KC * (S * Wc) := by ring
        _ ≤ 4 * KC * L ^ 13 := mul_le_mul_of_nonneg_left hSWc (by positivity)
        _ ≤ Wc * Q := hL.Q2
    exact le_of_mul_le_mul_left h1 hWc
  -- `Δ` and the intervals
  set Δ := 2 * S / H with hΔdef
  have hΔ0 : 0 ≤ Δ := by rw [hΔdef]; positivity
  have hHΔ : H * Δ = 2 * S := by rw [hΔdef]; field_simp
  set tstar := T - τ * l ^ 12 / Hp with htstar
  have hstar0 : 0 ≤ tstar := by rw [htstar]; linarith [h.last_le]
  have hstarT : tstar ≤ T := by
    have : 0 ≤ τ * l ^ 12 / Hp := by positivity
    rw [htstar]; linarith
  have hΔle : Δ ≤ τ * l ^ 12 / Hp := by
    rw [hΔdef, div_le_div_iff₀ hH hHppos, hHeq]
    have h1 : 2 * S ≤ τ * l ^ 12 * Q := by
      calc 2 * S ≤ τ * Q := h2S
        _ = τ * 1 * Q := by ring
        _ ≤ τ * l ^ 12 * Q := by gcongr
    calc 2 * S * Hp ≤ τ * l ^ 12 * Q * Hp := mul_le_mul_of_nonneg_right h1 hHppos.le
      _ = τ * l ^ 12 * (Q * Hp) := by ring
  set b := T - Δ with hbdef
  have hb_star : tstar ≤ b := by rw [hbdef, htstar]; linarith
  have hb0 : 0 ≤ b := hstar0.trans hb_star
  have hbT : b ≤ T := by rw [hbdef]; linarith
  have hsubb : Icc b T ⊆ Icc tstar T := Icc_subset_Icc hb_star le_rfl
  have hsubb0 : Icc b T ⊆ Icc 0 T := Icc_subset_Icc hb0 le_rfl
  -- step 1: `g ≤ R`, hence `ν ≤ H`
  have hgR : ∀ t ∈ Icc 0 T, g t ≤ R := by
    refine g_le_of_growth (a := tstar) (c := Kc * Hp / l ^ 11) (L := L) hstar0 hstarT
      h.g_pos h.dg h.gT h.ratio (fun t ht => (h.χ_last t ht).1) (by positivity) ?_
    have : Kc * Hp / l ^ 11 * (T - tstar) = Kc * τ * l := by
      rw [htstar]; field_simp; ring
    rw [this]; exact hL.exp_small
  have hν_pos : ∀ t ∈ Icc 0 T, 0 < ν t := fun t ht => by
    have := h.g_pos t ht
    rw [h.ν_def]; positivity
  have hν_le : ∀ t ∈ Icc 0 T, ν t ≤ H := by
    intro t ht
    rw [h.ν_def, div_le_iff₀ hR]
    exact mul_le_mul_of_nonneg_left (hgR t ht) hH.le
  -- step 2: near the end `ν ≥ H / 2`
  have hχb : ∀ t ∈ Icc b T, 0 ≤ χ t ∧ χ t ≤ KC * Hp / l ^ 11 := by
    intro t ht
    obtain ⟨h1, h2⟩ := h.χ_last t (hsubb ht)
    exact ⟨le_trans (by positivity) h1, h2⟩
  have hgb : ∀ t ∈ Icc b T, R / 2 ≤ g t := by
    refine g_ge_half hb0 hbT h.g_pos h.dg h.gT hgR hχb ?_
    have : T - b = Δ := by rw [hbdef]; ring
    rw [this, hΔdef, hHeq, div_mul_div_comm, div_le_iff₀ (by positivity)]
    have h1 : KC * (2 * S) ≤ 1 / 2 * Q := by linarith
    have h2 : 1 / 2 * Q ≤ 1 / 2 * (l ^ 11 * Q) := by nlinarith
    calc KC * Hp * (2 * S) = KC * (2 * S) * Hp := by ring
      _ ≤ 1 / 2 * (l ^ 11 * Q) * Hp := mul_le_mul_of_nonneg_right (h1.trans h2) hHppos.le
      _ = 1 / 2 * (l ^ 11 * (Q * Hp)) := by ring
  have hν_ge : ∀ t ∈ Icc b T, H / 2 ≤ ν t := by
    intro t ht
    rw [h.ν_def, le_div_iff₀ hR]
    have := mul_le_mul_of_nonneg_left (hgb t ht) hH.le
    linarith
  -- the time variable `s`
  have hs_mono : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, x ≤ y → s x ≤ s y :=
    mono_of_deriv_nonneg h.ds (fun x hx => (hν_pos x hx).le)
  have hs_nonpos : ∀ t ∈ Icc 0 T, s t ≤ 0 := fun t ht => by
    have := hs_mono t ht T hTmem ht.2
    rwa [h.sT] at this
  have hs_low : ∀ t ∈ Icc 0 T, -(H * (T - t)) ≤ s t := by
    intro t ht
    have hbd : ∀ x ∈ Icc 0 T, |ν x| ≤ H := fun x hx => by
      rw [abs_of_pos (hν_pos x hx)]; exact hν_le x hx
    have h1 := abs_sub_le_of_deriv_bound h.ds hbd T hTmem t ht
    rw [h.sT, abs_of_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ T - t)] at h1
    have := (abs_le.mp h1).2
    linarith
  have hs_up : ∀ t ∈ Icc b T, s t ≤ -(H / 2 * (T - t)) := by
    intro t ht
    have hd : ∀ x ∈ Icc b T,
        HasDerivWithinAt (fun x => s x - H / 2 * x) (ν x - H / 2 * 1) (Icc b T) x :=
      fun x hx => ((h.ds x (hsubb0 hx)).mono hsubb0).sub
        ((hasDerivWithinAt_id x _).const_mul (H / 2))
    have h1 : s t - H / 2 * t ≤ s T - H / 2 * T :=
      mono_of_deriv_nonneg hd (fun x hx => by linarith [hν_ge x hx]) t ht T ⟨hbT, le_rfl⟩ ht.2
    rw [h.sT] at h1
    linarith
  -- step 3: the time `te` with `s te = -S`
  have hsb : s b ≤ -S := by
    have h1 := hs_up b ⟨le_rfl, hbT⟩
    have h2 : T - b = Δ := by rw [hbdef]; ring
    rw [h2] at h1
    linarith
  have hsc : ContinuousOn s (Icc b T) := (continuousOn_of_hasDerivWithinAt h.ds).mono hsubb0
  obtain ⟨te, hteI, hste⟩ := intermediate_value_Icc hbT hsc
    (show -S ∈ Icc (s b) (s T) from ⟨hsb, by rw [h.sT]; linarith⟩)
  have hte0 : 0 ≤ te := hb0.trans hteI.1
  have hteT : te ≤ T := hteI.2
  have hteI0 : te ∈ Icc 0 T := ⟨hte0, hteT⟩
  have hsubte : Icc te T ⊆ Icc b T := Icc_subset_Icc hteI.1 le_rfl
  have hsubte0 : Icc te T ⊆ Icc 0 T := Icc_subset_Icc hte0 le_rfl
  have hsub0te : Icc 0 te ⊆ Icc 0 T := Icc_subset_Icc le_rfl hteT
  have hs_ge : ∀ t ∈ Icc te T, -S ≤ s t := fun t ht => by
    have := hs_mono te hteI0 t (hsubte0 ht) ht.1
    linarith
  have hs_le : ∀ t ∈ Icc 0 te, s t ≤ -S := fun t ht => by
    have := hs_mono t (hsub0te ht) te hteI0 ht.2
    linarith
  have hdur_ge : L ^ 12 / 2 ≤ H * (T - te) := by
    have := hs_low te hteI0
    linarith
  have hdur_le : H * (T - te) ≤ L ^ 14 := by
    have h1 : T - te ≤ Δ := by linarith [hteI.1, hbdef]
    have h2 : H * (T - te) ≤ H * Δ := mul_le_mul_of_nonneg_left h1 hH.le
    linarith
  -- step 4: before `te` the relative vector stays close to `e₁`
  set q := (Q ^ n₀)⁻¹ with hq
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hQ1)
  set εQ := Q ^ 3 / Q ^ n₀ + ρ with hεQ
  have hεQ' : εQ = Q ^ 3 * q + ρ := by rw [hεQ, hq, div_eq_mul_inv]
  have hεQ0 : 0 ≤ εQ := by rw [hεQ']; positivity
  set cc := 2 * KC + β0 + 3 with hcc
  have hcc1 : 1 ≤ cc := by rw [hcc]; linarith [h.β0_pos]
  set pbar := 2 * (KC * Hp) + H * (β0 + 1) + 1 with hpbar
  have hpbar0 : 0 ≤ pbar := by
    have := h.β0_pos
    rw [hpbar]; positivity
  have hQ3 : 1 ≤ Q ^ 3 := one_le_pow₀ hQ1
  have hHpQ : Hp ≤ Q ^ 2 := by
    have : Q * Hp ≤ Q * Q ^ 2 := by
      rw [← hHeq]
      calc H ≤ Q ^ 3 := h.H_le
        _ = Q * Q ^ 2 := by ring
    exact le_of_mul_le_mul_left this hQpos
  have hpbarQ : pbar ≤ cc * Q ^ 3 := by
    have h1 : Q ^ 2 ≤ Q ^ 3 := pow_le_pow_right₀ hQ1 (by norm_num)
    have h2 : KC * Hp ≤ KC * Q ^ 3 := mul_le_mul_of_nonneg_left (hHpQ.trans h1) hKC.le
    have h3 : H * (β0 + 1) ≤ Q ^ 3 * (β0 + 1) :=
      mul_le_mul_of_nonneg_right h.H_le (by linarith [h.β0_pos])
    rw [hpbar, hcc]; nlinarith
  have hsmall : εQ * (16 * cc * L ^ 44 * Q ^ 3) ≤ 1 := hL.small
  have hX1 : εQ * (16 * L ^ 44) ≤ 1 := by
    have : εQ * (16 * L ^ 44) ≤ εQ * (16 * cc * L ^ 44 * Q ^ 3) := by
      apply mul_le_mul_of_nonneg_left _ hεQ0
      have : (16 : ℝ) * L ^ 44 = 16 * 1 * L ^ 44 * 1 := by ring
      rw [this]; gcongr
    linarith
  have hteL : te ≤ L ^ 12 := hteT.trans h.T_le
  have hv2bd : 2 * εQ * te * L ^ 2 ≤ 1 / (8 * L ^ 30) := by
    rw [le_div_iff₀ (by positivity)]
    calc 2 * εQ * te * L ^ 2 * (8 * L ^ 30)
        ≤ 2 * εQ * L ^ 12 * L ^ 2 * (8 * L ^ 30) := by gcongr
      _ = εQ * (16 * L ^ 44) := by ring
      _ ≤ 1 := hX1
  have hL30 : (1 : ℝ) / (8 * L ^ 30) ≤ 1 / 8 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith [one_le_pow₀ hL1 (n := 30)])
  have hδ2 : 2 * εQ * te * L ^ 2 ≤ 1 / 4 := by linarith
  have hδ1 : te * (2 * εQ + pbar * (2 * εQ * te * L ^ 2)) ≤ 1 / 4 := by
    have hA : εQ * L ^ 12 ≤ 1 / 16 := by
      have : εQ * L ^ 12 ≤ εQ * L ^ 44 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by norm_num)) hεQ0
      linarith
    have hB : εQ * (cc * L ^ 26 * Q ^ 3) ≤ 1 / 16 := by
      have : εQ * (cc * L ^ 26 * Q ^ 3) ≤ εQ * (cc * L ^ 44 * Q ^ 3) := by
        apply mul_le_mul_of_nonneg_left _ hεQ0
        have := pow_le_pow_right₀ hL1 (show 26 ≤ 44 by norm_num)
        gcongr
      linarith
    calc te * (2 * εQ + pbar * (2 * εQ * te * L ^ 2))
        ≤ L ^ 12 * (2 * εQ + cc * Q ^ 3 * (2 * εQ * L ^ 12 * L ^ 2)) := by gcongr
      _ = 2 * (εQ * L ^ 12) + 2 * (εQ * (cc * L ^ 26 * Q ^ 3)) := by ring
      _ ≤ 1 / 4 := by linarith
  have hE : ∀ t ∈ Icc 0 te, |α t| ≤ q ∧ |β t - β0| ≤ q ∧ |ζ t| ≤ q :=
    fun t ht => h.early t (hsub0te ht) (hs_le t ht)
  have hsmallcoef : ∀ t ∈ Icc 0 T, ∀ x y : ℝ, |x| ≤ q → |y| ≤ ρ → |ν t * x + y| ≤ εQ := by
    intro t ht x y hx hy
    have hν0 := (hν_pos t ht).le
    have h1 : ν t * |x| ≤ Q ^ 3 * q :=
      mul_le_mul ((hν_le t ht).trans h.H_le) hx (abs_nonneg _) (by positivity)
    calc |ν t * x + y| ≤ |ν t * x| + |y| := abs_add_le _ _
      _ = ν t * |x| + |y| := by rw [abs_mul, abs_of_nonneg hν0]
      _ ≤ Q ^ 3 * q + ρ := by linarith
      _ = εQ := hεQ'.symm
  have h11 : ∀ t ∈ Icc 0 te, |ν t * α t + Eχ t| ≤ εQ := fun t ht =>
    hsmallcoef t (hsub0te ht) _ _ (hE t ht).1 (h.err t (hsub0te ht)).1
  have h21 : ∀ t ∈ Icc 0 te, |ν t * ζ t + Eω t| ≤ εQ := fun t ht =>
    hsmallcoef t (hsub0te ht) _ _ (hE t ht).2.2 (h.err t (hsub0te ht)).2.2
  have h12 : ∀ t ∈ Icc 0 te, |bst t + ν t * β t + E12 t| ≤ pbar := by
    intro t ht
    have ht0 := hsub0te ht
    have hν0 := (hν_pos t ht0).le
    have hβ : |β t| ≤ β0 + 1 := by
      have h1 := (hE t ht).2.1
      have h2 : |β t| ≤ |β t - β0| + |β0| := by
        have := abs_add_le (β t - β0) β0
        simpa using this
      rw [abs_of_pos h.β0_pos] at h2
      linarith
    have h1 := h.bst_abs t ht0
    have h2 : ν t * |β t| ≤ H * (β0 + 1) := mul_le_mul (hν_le t ht0) hβ (abs_nonneg _) hH.le
    have h3 := (h.err t ht0).2.1
    calc |bst t + ν t * β t + E12 t| ≤ |bst t + ν t * β t| + |E12 t| := abs_add_le _ _
      _ ≤ |bst t| + |ν t * β t| + |E12 t| := by linarith [abs_add_le (bst t) (ν t * β t)]
      _ = |bst t| + ν t * |β t| + |E12 t| := by rw [abs_mul, abs_of_nonneg hν0]
      _ ≤ pbar := by rw [hpbar]; linarith [hL.ρ_le_one]
  have hep := early_phase (te := te) (εP := εQ) (pbar := pbar) (Lr := L) (g := g) (χ := χ)
    (v1 := v1) (v2 := v2) (a11 := fun t => ν t * α t + Eχ t)
    (a12 := fun t => bst t + ν t * β t + E12 t) (a21 := fun t => ν t * ζ t + Eω t)
    hte0 (fun t ht => h.g_pos t (hsub0te ht)) (fun t ht => (h.dg t (hsub0te ht)).mono hsub0te)
    (fun u t hu hut ht => by
      have := h.ratio u t hu hut (ht.trans hteT)
      rwa [div_le_iff₀ (h.g_pos t ⟨hu.trans hut, ht.trans hteT⟩)] at this)
    (fun t ht => (h.d1 t (hsub0te ht)).mono hsub0te)
    (fun t ht => (h.d2 t (hsub0te ht)).mono hsub0te)
    h.v10 h.v20 h11 h21 h12 hεQ0 hLpos.le hpbar0 hδ2 hδ1
  have hearly : ∀ t ∈ Icc 0 te, |v1 t - 1| ≤ 1 / 4 ∧ |v2 t| ≤ 1 / (8 * L ^ 30) := by
    intro t ht
    obtain ⟨h2, h1⟩ := hep t ht
    exact ⟨h1.trans hδ1, h2.trans hv2bd⟩
  -- step 5: the coefficients during the wave
  have hF0 : ρ + 2 * (KC * Hp) ≤ H / 4 * (1 / L ^ 60) := by
    have h1 : ρ + 2 * (KC * Hp) ≤ (2 * KC + 1) * Hp := by nlinarith [hL.ρ_le_one]
    have h2 : (2 * KC + 1) * Hp * (4 * L ^ 60) ≤ Q * Hp := by
      calc (2 * KC + 1) * Hp * (4 * L ^ 60) = (4 * (2 * KC + 1) * L ^ 60) * Hp := by ring
        _ ≤ Q * Hp := mul_le_mul_of_nonneg_right hL.Q4 hHppos.le
    have h3 : H / 4 * (1 / L ^ 60) = Q * Hp / (4 * L ^ 60) := by rw [hHeq]; field_simp
    rw [h3, le_div_iff₀ (by positivity)]
    calc (ρ + 2 * (KC * Hp)) * (4 * L ^ 60) ≤ (2 * KC + 1) * Hp * (4 * L ^ 60) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ Q * Hp := h2
  have he100 : 2 * (L ^ 100)⁻¹ ≤ 1 / L ^ 60 := by
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h40 : (2 : ℝ) ≤ L ^ 40 := hL.two_le.trans (le_self_pow₀ hL1 (by norm_num))
    calc 2 * L ^ 60 ≤ L ^ 40 * L ^ 60 := mul_le_mul_of_nonneg_right h40 (by positivity)
      _ = 1 * L ^ 100 := by ring
  have hwave : ∀ t ∈ Icc te T,
      (Wc / 2 * ν t ≤ bst t + ν t * β t + E12 t) ∧
      (bst t + ν t * β t + E12 t ≤ (WC + 1) * ν t) ∧
      (|ν t * α t + Eχ t| ≤
        ν t * ((WC + 1) * (exp (lam / L ^ 12 * s t) / L ^ 22) + 1 / L ^ 60)) ∧
      (|2 * χ t + (ν t * α t + Eχ t)| ≤
        ν t * ((WC + 1) * (exp (lam / L ^ 12 * s t) / L ^ 22) + 1 / L ^ 60)) ∧
      (ν t * (Wc / 2 * (exp (lam / L ^ 12 * s t) / L ^ 22) - 1 / L ^ 60) ≤
        ν t * ζ t + Eω t) ∧
      (ν t * ζ t + Eω t ≤
        ν t * ((WC + 1) * (exp (lam / L ^ 12 * s t) / L ^ 22) + 1 / L ^ 60)) := by
    intro t ht
    have ht0 := hsubte0 ht
    have htb := hsubte ht
    have htl := hsubb htb
    obtain ⟨⟨hβ1, hβ2⟩, hα, hζ1, hζ2⟩ := h.wave t ht0 (hs_ge t ht)
    obtain ⟨hE1, hE2, hE3⟩ := h.err t ht0
    obtain ⟨hχ1, hχ2⟩ := h.χ_last t htl
    obtain ⟨hb1, hb2⟩ := h.bst_last t htl
    have hν1 := hν_ge t htb
    have hν2 := hν_le t ht0
    have hν0 : 0 ≤ ν t := (hν_pos t ht0).le
    set r := exp (lam / L ^ 12 * s t) / L ^ 22 with hr
    have hr0 : 0 ≤ r := by rw [hr]; positivity
    set e100 := (L ^ 100)⁻¹ with he100def
    set e60 := 1 / L ^ 60 with he60def
    have he60 : 0 ≤ e60 := by rw [he60def]; positivity
    have hP : 0 ≤ ν t * r := mul_nonneg hν0 hr0
    have hF : ν t * e100 + ρ + 2 * (KC * Hp) ≤ ν t * e60 := by
      have h1 : ν t * (2 * e100) ≤ ν t * e60 := mul_le_mul_of_nonneg_left he100 hν0
      have h2 : H / 2 * e60 ≤ ν t * e60 := mul_le_mul_of_nonneg_right hν1 he60
      linarith [hF0]
    have hKCHp : 0 ≤ KC * Hp := by positivity
    have hχ0 : 0 ≤ χ t := le_trans (by positivity) hχ1
    have hχle : χ t ≤ KC * Hp := hχ2.trans (div_le_self hKCHp hl11)
    have hb0' : 0 ≤ bst t := le_trans (by positivity) hb1
    have hνα : |ν t * α t| ≤ ν t * (WC * r + e100) := by
      rw [abs_mul, abs_of_nonneg hν0]; exact mul_le_mul_of_nonneg_left hα hν0
    have hνβ1 : ν t * Wc ≤ ν t * β t := mul_le_mul_of_nonneg_left hβ1 hν0
    have hνβ2 : ν t * β t ≤ ν t * WC := mul_le_mul_of_nonneg_left hβ2 hν0
    have hνζ1 : ν t * (Wc * r - e100) ≤ ν t * ζ t := mul_le_mul_of_nonneg_left hζ1 hν0
    have hνζ2 : ν t * ζ t ≤ ν t * (WC * r + e100) := mul_le_mul_of_nonneg_left hζ2 hν0
    have hE1' := abs_le.mp hE1
    have hE2' := abs_le.mp hE2
    have hE3' := abs_le.mp hE3
    have hνα' := abs_le.mp hνα
    have hWcr : 0 ≤ Wc * (ν t * r) := mul_nonneg hWc.le hP
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : ρ ≤ Wc / 2 * ν t := by
        have h2 : Wc / 2 * (1 / 2) ≤ Wc / 2 * ν t :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        linarith [hL.ρ_le]
      linarith
    · have h1 : KC * Hp + ρ ≤ ν t := by
        have h2 : (KC + 1) * Hp ≤ H / 2 := by
          have := mul_le_mul_of_nonneg_right hL.Q3 hHppos.le
          rw [hHeq]; linarith
        nlinarith [hL.ρ_le_one]
      linarith
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · linarith
    · linarith
  -- step 6: the old frame on the last interval
  have hsubI : Icc (T - L ^ 12 / (4 * H)) T ⊆ Icc b T := by
    apply Icc_subset_Icc _ le_rfl
    have h1 : L ^ 12 / (4 * H) ≤ Δ := by
      rw [hΔdef, div_le_div_iff₀ (by positivity) hH]
      have := mul_le_mul_of_nonneg_right (show L ^ 12 ≤ 8 * S by linarith) hH.le
      linarith
    rw [hbdef]; linarith
  have hχI : ∀ t ∈ Icc (T - L ^ 12 / (4 * H)) T, 0 ≤ χ t ∧ χ t ≤ H / L ^ 11 := by
    intro t ht
    obtain ⟨h1, h2⟩ := hχb t (hsubI ht)
    refine ⟨h1, h2.trans ?_⟩
    rw [le_div_iff₀ (by positivity), hHeq]
    have h3 : KC * Hp / l ^ 11 ≤ KC * Hp := div_le_self (by positivity) hl11
    have h4 : KC * L ^ 11 ≤ Q :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by norm_num)) hKC.le).trans hL.Q5
    calc KC * Hp / l ^ 11 * L ^ 11 ≤ KC * Hp * L ^ 11 :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = KC * L ^ 11 * Hp := by ring
      _ ≤ Q * Hp := mul_le_mul_of_nonneg_right h4 hHppos.le
  have hωI : ∀ t ∈ Icc (T - L ^ 12 / (4 * H)) T, |ω t| ≤ H / L ^ 22 := by
    intro t ht
    refine (h.ω_abs t (hsubb0 (hsubI ht))).trans ?_
    rw [le_div_iff₀ (by positivity), hHeq]
    calc KC * Hp * L ^ 22 = KC * L ^ 22 * Hp := by ring
      _ ≤ Q * Hp := mul_le_mul_of_nonneg_right hL.Q5 hHppos.le
  refine ⟨te, ?_, hgR, hs_nonpos, hs_ge⟩
  exact
    { c1_pos := by linarith
      c1_le := by linarith [h.Wc_le]
      one_le_C1 := by linarith [h.Wc_le]
      lam0_pos := lt_min hWc one_pos
      lam_ge := (min_le_left _ _).trans h.lam_ge
      lam_le := h.lam_le.trans (le_max_left _ _)
      H_pos := hH
      te_nonneg := hte0
      dur_ge := hdur_ge
      dur_le := hdur_le
      ν_ge := fun t ht => hν_ge t (hsubte ht)
      ν_le := fun t ht => hν_le t (hsubte0 ht)
      ds := fun t ht => (h.ds t (hsubte0 ht)).mono hsubte0
      sT := h.sT
      d1 := h.d1
      d2 := h.d2
      ne := h.ne
      early := hearly
      a12_ge := fun t ht => (hwave t ht).1
      a12_le := fun t ht => (hwave t ht).2.1
      a11_abs := fun t ht => (hwave t ht).2.2.1
      a22_abs := fun t ht => (hwave t ht).2.2.2.1
      a21_ge := fun t ht => (hwave t ht).2.2.2.2.1
      a21_le := fun t ht => (hwave t ht).2.2.2.2.2
      χ_nonneg := fun t ht => (hχI t ht).1
      χ_le := fun t ht => (hχI t ht).2
      ω_abs := hωI }

end SQG.Stretch
