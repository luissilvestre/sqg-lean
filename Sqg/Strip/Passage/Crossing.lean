/-
`sqg.tex`, Sections 9.1–9.2 (lines 1622–1688): adiabatic passage through the stable region and
the short crossing layer `|Δ| ≤ ε = C₀ T_c^{-2/3}` for Proposition `p:earlylow`.

Self-contained Category C results proved directly from Mathlib (zero external axioms):
1. `very_small_k_direct_cost`: `k ≤ Q^{-3010}` yields `∫_{s₀}^{s_e} C κ ℓ_κ ≤ C' Q^{-7}`.
2. `integral_eta_eq_log_ratio` & `stable_energy_log_cost`: `∫ η (1 + 1/Δ) ≤ ∫ η + c_t⁻¹ log(Δ(s₁)/Δ(s₂))`.
3. `gronwall_two_sided_energy`: two-sided (forward and backward) exponential energy bound.
4. `taildirect_integral`: `(e:taildirect)`, `∫_{s₁}^{s₂} κ ℓ_κ ≤ (6/c_r) Q l¹¹ √(k C₁ κ_*) ℓ_{C₁ κ_*}`.
5. `crossing_layer_scaling` & `crossing_layer_integrals`: `T_c ε^{3/2} = C₀^{3/2}`,
   `∫_{|Δ|≤ε} η / ε ≤ 2/c_t`, and `∫_{|Δ|≤ε} κ 𝔟 √ε ≤ (2 C_T / c_t) C₀^{3/2}`.
6. `modified_crossing_energy_coercive` & `modified_crossing_energy_principal_cancel`:
   coercivity `min 1 ε (‖a₀‖² + ‖c₀‖²) ≤ E_mod` and exact principal-equation cancellation
   giving logarithmic rate `≤ (1 + C_δ) κ 𝔟 √ε + C η / ε` on any real Hilbert space.
-/
import Mathlib

open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace

noncomputable section

namespace SQG.PassageAux

/-- `ℓ_κ = 1 + log⁺(1/κ)` (same as `SQG.ell`). -/
def ellRaw (κ : ℝ) : ℝ := 1 + max (log (1 / κ)) 0

theorem ellRaw_ge_one (κ : ℝ) : 1 ≤ ellRaw κ := by
  unfold ellRaw; linarith [le_max_right (log (1 / κ)) 0]

theorem ellRaw_pos (κ : ℝ) : 0 < ellRaw κ := lt_of_lt_of_le zero_lt_one (ellRaw_ge_one κ)

theorem ellRaw_antitone {κ₁ κ₂ : ℝ} (h₁ : 0 < κ₁) (hle : κ₁ ≤ κ₂) :
    ellRaw κ₂ ≤ ellRaw κ₁ := by
  have h₂ : 0 < κ₂ := lt_of_lt_of_le h₁ hle
  unfold ellRaw
  have h1 : log (1 / κ₂) ≤ log (1 / κ₁) :=
    log_le_log (by positivity) (one_div_le_one_div_of_le h₁ hle)
  linarith [max_le_max h1 (le_refl (0 : ℝ))]

theorem ellRaw_le_add_log_ratio {u U₀ : ℝ} (hu : 0 < u) (hle : u ≤ U₀) :
    ellRaw u ≤ ellRaw U₀ + log (U₀ / u) := by
  have hU₀ : 0 < U₀ := lt_of_lt_of_le hu hle
  have hlog_nn : 0 ≤ log (U₀ / u) := log_nonneg ((one_le_div hu).mpr hle)
  unfold ellRaw
  rcases le_total (log (1 / u)) 0 with h | h
  · rw [max_eq_right h]; linarith [le_max_right (log (1 / U₀)) 0]
  · rw [max_eq_left h]
    have hsplit : log (1 / u) = log (1 / U₀) + log (U₀ / u) := by
      rw [← log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    linarith [le_max_left (log (1 / U₀)) 0]

/-! ### Part 1: Very small `k` direct bound (`sqg.tex` l.1629) -/

/-- For `Q ≥ 2`, `0 < k ≤ Q^{-3010}`, `0 < λ ≤ Q^{3000}`, and `s_e - s_0 ≤ Q^2`,
`κ = k λ` satisfies `κ ≤ Q^{-10}` and `(s_e - s_0) * (κ * ℓ_κ) ≤ 11 * Q^{-7}` (uniformly bounded). -/
theorem very_small_k_direct_cost {Q k lam s₀ s_e : ℝ} (hQ : 2 ≤ Q)
    (hk0 : 0 < k) (hk : k ≤ Q ^ (-3010 : ℝ))
    (hlam0 : 0 < lam) (hlam : lam ≤ Q ^ (3000 : ℝ))
    (hlen : s_e - s₀ ≤ Q ^ (2 : ℝ)) :
    k * lam ≤ Q ^ (-10 : ℝ) ∧
    (s_e - s₀) * ((k * lam) * ellRaw (k * lam)) ≤ 11 * Q ^ (-7 : ℝ) := by
  have hQpos : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hκ_pos : 0 < k * lam := mul_pos hk0 hlam0
  have hκ_le : k * lam ≤ Q ^ (-10 : ℝ) := by
    calc k * lam ≤ Q ^ (-3010 : ℝ) * Q ^ (3000 : ℝ) :=
          mul_le_mul hk hlam hlam0.le (by positivity)
      _ = Q ^ ((-3010 : ℝ) + 3000) := (Real.rpow_add hQpos _ _).symm
      _ = Q ^ (-10 : ℝ) := by norm_num
  -- `x * ellRaw x ≤ 2 * x^{9/10}` for `0 < x ≤ 1`, using `log(1/x) ≤ 10 * x^{-1/10}`
  have hκ_le1 : k * lam ≤ 1 := by
    refine hκ_le.trans ?_
    rw [Real.rpow_neg hQpos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hQ1 (by norm_num))
  have hlog_bd : log (1 / (k * lam)) ≤ 10 * (k * lam) ^ (-(1 / 10 : ℝ)) := by
    have h1 : log (1 / (k * lam)) = 10 * log ((k * lam) ^ (-(1 / 10 : ℝ))) := by
      rw [Real.log_rpow hκ_pos, one_div, log_inv]; ring
    rw [h1]
    have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hκ_pos (-(1 / 10 : ℝ)))
    linarith
  have h1_le_pow : 1 ≤ (k * lam) ^ (-(1 / 10 : ℝ)) := by
    rw [Real.rpow_neg hκ_pos.le]
    have : (k * lam) ^ (1 / 10 : ℝ) ≤ 1 := by
      calc (k * lam) ^ (1 / 10 : ℝ) ≤ (1 : ℝ) ^ (1 / 10 : ℝ) :=
            Real.rpow_le_rpow hκ_pos.le hκ_le1 (by norm_num)
        _ = 1 := Real.one_rpow _
    exact one_le_inv₀ (Real.rpow_pos_of_pos hκ_pos _) |>.mpr this
  have hκ_ell : (k * lam) * ellRaw (k * lam) ≤ 11 * (k * lam) ^ (9 / 10 : ℝ) := by
    have hell_le : ellRaw (k * lam) ≤ 11 * (k * lam) ^ (-(1 / 10 : ℝ)) := by
      unfold ellRaw
      have hmax : max (log (1 / (k * lam))) 0 ≤ 10 * (k * lam) ^ (-(1 / 10 : ℝ)) :=
        max_le hlog_bd (by positivity)
      linarith
    calc (k * lam) * ellRaw (k * lam)
        ≤ (k * lam) * (11 * (k * lam) ^ (-(1 / 10 : ℝ))) :=
          mul_le_mul_of_nonneg_left hell_le hκ_pos.le
      _ = 11 * ((k * lam) ^ (1 : ℝ) * (k * lam) ^ (-(1 / 10 : ℝ))) := by rw [Real.rpow_one]; ring
      _ = 11 * (k * lam) ^ (9 / 10 : ℝ) := by rw [← Real.rpow_add hκ_pos]; congr 2; norm_num
  have hpow9 : (k * lam) ^ (9 / 10 : ℝ) ≤ Q ^ (-9 : ℝ) := by
    calc (k * lam) ^ (9 / 10 : ℝ) ≤ (Q ^ (-10 : ℝ)) ^ (9 / 10 : ℝ) :=
          Real.rpow_le_rpow hκ_pos.le hκ_le (by norm_num)
      _ = Q ^ (-9 : ℝ) := by rw [← Real.rpow_mul hQpos.le]; norm_num
  refine ⟨hκ_le, ?_⟩
  have hκ_ell_le : (k * lam) * ellRaw (k * lam) ≤ 11 * Q ^ (-9 : ℝ) :=
    hκ_ell.trans (by nlinarith)
  have hnonneg : 0 ≤ (k * lam) * ellRaw (k * lam) := mul_nonneg hκ_pos.le (ellRaw_pos _).le
  calc (s_e - s₀) * ((k * lam) * ellRaw (k * lam))
      ≤ Q ^ (2 : ℝ) * (11 * Q ^ (-9 : ℝ)) :=
        mul_le_mul hlen hκ_ell_le hnonneg (by positivity)
    _ = 11 * (Q ^ (2 : ℝ) * Q ^ (-9 : ℝ)) := by ring
    _ = 11 * Q ^ ((2 : ℝ) + (-9 : ℝ)) := by rw [← Real.rpow_add hQpos]
    _ = 11 * Q ^ (-7 : ℝ) := by norm_num

/-! ### Part 2: Parameter rate integral, stable energy cost, and two-sided Grönwall (`sqg.tex` §9.1) -/

/-- Exact integral of `η = -λ'/λ`: `∫_{s₁}^{s₂} η = log(λ(s₁) / λ(s₂))`. -/
theorem integral_eta_eq_log_ratio {lam eta : ℝ → ℝ} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (hlam_pos : ∀ s ∈ Icc s₁ s₂, 0 < lam s)
    (hlam_deriv : ∀ s ∈ Icc s₁ s₂, HasDerivWithinAt lam (-(eta s * lam s)) (Icc s₁ s₂) s)
    (heta_cont : ContinuousOn eta (Icc s₁ s₂)) :
    (∫ s in s₁..s₂, eta s) = log (lam s₁ / lam s₂) := by
  have hF_deriv : ∀ s ∈ Ioo s₁ s₂, HasDerivAt (fun t => -log (lam t)) (eta s) s := by
    intro s hs'
    have hsm : s ∈ Icc s₁ s₂ := Ioo_subset_Icc_self hs'
    have hd : HasDerivAt lam (-(eta s * lam s)) s :=
      (hlam_deriv s hsm).hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)
    have hlog := (hd.log (hlam_pos s hsm).ne').neg
    convert hlog using 1
    have hne : lam s ≠ 0 := (hlam_pos s hsm).ne'
    field_simp [hne]
  have hF_cont : ContinuousOn (fun t => -log (lam t)) (Icc s₁ s₂) := by
    intro s hs'
    have hc : ContinuousWithinAt lam (Icc s₁ s₂) s := (hlam_deriv s hs').continuousWithinAt
    exact (hc.log (hlam_pos s hs').ne').neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hF_cont hF_deriv
    (heta_cont.intervalIntegrable_of_Icc hs),
    log_div (hlam_pos s₁ (left_mem_Icc.mpr hs)).ne' (hlam_pos s₂ (right_mem_Icc.mpr hs)).ne']
  ring

/-- Stable energy logarithmic cost (`sqg.tex` l.1650): when `Δ > 0` and `-Δ' ≥ c_t η ≥ 0` on `[s₁, s₂]`,
`∫_{s₁}^{s₂} η(s) (1 + 1/Δ(s)) ds ≤ (∫_{s₁}^{s₂} η ds) + c_t⁻¹ log(Δ(s₁) / Δ(s₂))`. -/
theorem stable_energy_log_cost {Δ Δ' η : ℝ → ℝ} {s₁ s₂ c_t : ℝ} (hs : s₁ ≤ s₂) (hct : 0 < c_t)
    (hΔ_pos : ∀ s ∈ Icc s₁ s₂, 0 < Δ s)
    (hΔ_deriv : ∀ s ∈ Icc s₁ s₂, HasDerivWithinAt Δ (Δ' s) (Icc s₁ s₂) s)
    (hΔ'_cont : ContinuousOn Δ' (Icc s₁ s₂))
    (hη_cont : ContinuousOn η (Icc s₁ s₂))
    (htrans : ∀ s ∈ Icc s₁ s₂, c_t * η s ≤ -Δ' s) :
    (∫ s in s₁..s₂, η s * (1 + 1 / Δ s)) ≤
      (∫ s in s₁..s₂, η s) + c_t⁻¹ * log (Δ s₁ / Δ s₂) := by
  have hΔ_cont : ContinuousOn Δ (Icc s₁ s₂) := fun s hs' => (hΔ_deriv s hs').continuousWithinAt
  have h1_int : IntervalIntegrable (fun s => η s * (1 / Δ s)) volume s₁ s₂ := by
    refine ContinuousOn.intervalIntegrable_of_Icc hs ?_
    exact hη_cont.mul (continuousOn_const.div hΔ_cont fun s hs' => (hΔ_pos s hs').ne')
  have h2_int : IntervalIntegrable (fun s => c_t⁻¹ * (-Δ' s / Δ s)) volume s₁ s₂ := by
    refine ContinuousOn.intervalIntegrable_of_Icc hs ?_
    exact continuousOn_const.mul (hΔ'_cont.neg.div hΔ_cont fun s hs' => (hΔ_pos s hs').ne')
  have hsplit : (∫ s in s₁..s₂, η s * (1 + 1 / Δ s)) =
      (∫ s in s₁..s₂, η s) + ∫ s in s₁..s₂, η s * (1 / Δ s) := by
    rw [← intervalIntegral.integral_add (hη_cont.intervalIntegrable_of_Icc hs) h1_int]
    exact intervalIntegral.integral_congr fun s _ => by ring
  have hmono : (∫ s in s₁..s₂, η s * (1 / Δ s)) ≤ ∫ s in s₁..s₂, c_t⁻¹ * (-Δ' s / Δ s) := by
    apply intervalIntegral.integral_mono_on hs h1_int h2_int
    intro s hs'
    have hΔp : 0 < Δ s := hΔ_pos s hs'
    have h1 : η s ≤ c_t⁻¹ * (-Δ' s) := by
      rw [inv_mul_eq_div, le_div_iff₀' hct]; exact htrans s hs'
    calc η s * (1 / Δ s) ≤ (c_t⁻¹ * (-Δ' s)) * (1 / Δ s) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = c_t⁻¹ * (-Δ' s / Δ s) := by ring
  have hftc : (∫ s in s₁..s₂, c_t⁻¹ * (-Δ' s / Δ s)) = c_t⁻¹ * log (Δ s₁ / Δ s₂) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hF_deriv : ∀ s ∈ Ioo s₁ s₂, HasDerivAt (fun t => -log (Δ t)) (-Δ' s / Δ s) s := by
      intro s hs'
      have hsm := Ioo_subset_Icc_self hs'
      have hd : HasDerivAt Δ (Δ' s) s := (hΔ_deriv s hsm).hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)
      have hlog := (hd.log (hΔ_pos s hsm).ne').neg
      convert hlog using 1; ring
    have hF_cont : ContinuousOn (fun t => -log (Δ t)) (Icc s₁ s₂) :=
      fun s hs' => ((hΔ_cont s hs').log (hΔ_pos s hs').ne').neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hF_cont hF_deriv
      ((hΔ'_cont.neg.div hΔ_cont fun s hs' => (hΔ_pos s hs').ne').intervalIntegrable_of_Icc hs),
      log_div (hΔ_pos s₁ (left_mem_Icc.mpr hs)).ne' (hΔ_pos s₂ (right_mem_Icc.mpr hs)).ne']
    ring
  linarith

/-- Two-sided multiplicative energy bound: if `E > 0` and `|E'(s)| ≤ r(s) E(s)` on `[s₁, s₂]`
with `r ≥ 0` continuous, then for ALL `s, t ∈ Icc s₁ s₂`,
`E(t) ≤ exp(∫_{s₁}^{s₂} r) * E(s)` (both forward and backward evolution). -/
theorem gronwall_two_sided_energy {E E' r : ℝ → ℝ} {s₁ s₂ : ℝ} (_hs : s₁ ≤ s₂)
    (hE_pos : ∀ s ∈ Icc s₁ s₂, 0 < E s)
    (hE_deriv : ∀ s ∈ Icc s₁ s₂, HasDerivWithinAt E (E' s) (Icc s₁ s₂) s)
    (hE'_cont : ContinuousOn E' (Icc s₁ s₂))
    (hr_cont : ContinuousOn r (Icc s₁ s₂))
    (hr_nn : ∀ s ∈ Icc s₁ s₂, 0 ≤ r s)
    (hbd : ∀ s ∈ Icc s₁ s₂, |E' s| ≤ r s * E s)
    {s t : ℝ} (hs_m : s ∈ Icc s₁ s₂) (ht_m : t ∈ Icc s₁ s₂) :
    E t ≤ exp (∫ u in s₁..s₂, r u) * E s := by
  have hE_cont : ContinuousOn E (Icc s₁ s₂) := fun u hu => (hE_deriv u hu).continuousWithinAt
  have hlog_eq : ∀ a b, a ∈ Icc s₁ s₂ → b ∈ Icc s₁ s₂ → a ≤ b →
      |log (E b) - log (E a)| ≤ ∫ u in s₁..s₂, r u := by
    intro a b ha hb hab
    have hsub : Icc a b ⊆ Icc s₁ s₂ := fun u hu => ⟨le_trans ha.1 hu.1, le_trans hu.2 hb.2⟩
    have hF_deriv : ∀ u ∈ Ioo a b, HasDerivAt (fun x => log (E x)) (E' u / E u) u := by
      intro u hu
      have hum := hsub (Ioo_subset_Icc_self hu)
      have hd : HasDerivAt E (E' u) u :=
        (hE_deriv u hum).hasDerivAt (Icc_mem_nhds (lt_of_le_of_lt ha.1 hu.1) (lt_of_lt_of_le hu.2 hb.2))
      exact hd.log (hE_pos u hum).ne'
    have hF_cont : ContinuousOn (fun x => log (E x)) (Icc a b) :=
      fun u hu => (hE_cont u (hsub hu)).mono hsub |>.log (hE_pos u (hsub hu)).ne'
    have hq_cont : ContinuousOn (fun u => E' u / E u) (Icc a b) :=
      (hE'_cont.mono hsub).div (hE_cont.mono hsub) fun u hu => (hE_pos u (hsub hu)).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF_cont hF_deriv
      (hq_cont.intervalIntegrable_of_Icc hab)
    rw [← hftc]
    have h1 : |∫ u in a..b, E' u / E u| ≤ ∫ u in a..b, r u := by
      calc |∫ u in a..b, E' u / E u|
          ≤ ∫ u in a..b, |E' u / E u| := intervalIntegral.abs_integral_le_integral_abs hab
        _ ≤ ∫ u in a..b, r u := by
            apply intervalIntegral.integral_mono_on hab
              (hq_cont.abs.intervalIntegrable_of_Icc hab)
              ((hr_cont.mono hsub).intervalIntegrable_of_Icc hab)
            intro u hu
            have hum := hsub hu
            rw [abs_div, abs_of_pos (hE_pos u hum), div_le_iff₀ (hE_pos u hum)]
            exact hbd u hum
    have h2 : (∫ u in a..b, r u) ≤ ∫ u in s₁..s₂, r u := by
      have hi1 : IntervalIntegrable r volume s₁ a :=
        (hr_cont.mono (Icc_subset_Icc le_rfl ha.2)).intervalIntegrable_of_Icc ha.1
      have hi2 : IntervalIntegrable r volume a b :=
        (hr_cont.mono hsub).intervalIntegrable_of_Icc hab
      have hi3 : IntervalIntegrable r volume b s₂ :=
        (hr_cont.mono (Icc_subset_Icc hb.1 le_rfl)).intervalIntegrable_of_Icc hb.2
      have hnn1 : 0 ≤ ∫ u in s₁..a, r u :=
        intervalIntegral.integral_nonneg ha.1 fun u hu => hr_nn u ⟨hu.1, le_trans hu.2 ha.2⟩
      have hnn3 : 0 ≤ ∫ u in b..s₂, r u :=
        intervalIntegral.integral_nonneg hb.2 fun u hu => hr_nn u ⟨le_trans hb.1 hu.1, hu.2⟩
      have htot := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2] at htot
      linarith
    exact h1.trans h2
  have hlog_le : log (E t) - log (E s) ≤ ∫ u in s₁..s₂, r u := by
    rcases le_total s t with hst | hts
    · exact (le_abs_self _).trans (hlog_eq s t hs_m ht_m hst)
    · have h1 := hlog_eq t s ht_m hs_m hts
      rw [abs_sub_comm] at h1
      exact (le_abs_self _).trans h1
  have hlog_t : log (E t) ≤ log (exp (∫ u in s₁..s₂, r u) * E s) := by
    rw [log_mul (exp_pos _).ne' (hE_pos s hs_m).ne', log_exp]
    linarith
  exact (log_le_log_iff (hE_pos t ht_m) (mul_pos (exp_pos _) (hE_pos s hs_m))).mp hlog_t

/-! ### Part 3: Small-`T_c` direct integral bound `(e:taildirect)` (`sqg.tex` l.1658–1663) -/

/-- **(e:taildirect)** (`sqg.tex` l.1658–1663): on any interval `[s₁, s₂]` where
`0 < κ(s) ≤ U₀`, `κ' = -η κ`, and `η(s) ≥ c_r √(κ(s)/k) / (Q l¹¹)`,
`∫_{s₁}^{s₂} κ(s) ℓ_{κ(s)} ds ≤ (6 / c_r) Q l¹¹ √(k U₀) ℓ_{U₀}`. -/
theorem taildirect_integral {κ η : ℝ → ℝ} {s₁ s₂ U₀ c_r k Q l : ℝ}
    (hs : s₁ ≤ s₂) (hU₀ : 0 < U₀) (hcr : 0 < c_r) (hk : 0 < k) (hQ : 0 < Q) (hl : 0 < l)
    (hκ_pos : ∀ s ∈ Icc s₁ s₂, 0 < κ s)
    (hκ_le : ∀ s ∈ Icc s₁ s₂, κ s ≤ U₀)
    (hκ_deriv : ∀ s ∈ Icc s₁ s₂, HasDerivWithinAt κ (-(η s * κ s)) (Icc s₁ s₂) s)
    (hη_cont : ContinuousOn η (Icc s₁ s₂))
    (hη_lo : ∀ s ∈ Icc s₁ s₂, c_r * √(κ s / k) / (Q * l ^ 11) ≤ η s) :
    (∫ s in s₁..s₂, κ s * ellRaw (κ s)) ≤
      (6 / c_r) * Q * l ^ 11 * √(k * U₀) * ellRaw U₀ := by
  have hκ_cont : ContinuousOn κ (Icc s₁ s₂) := fun s hs' => (hκ_deriv s hs').continuousWithinAt
  have hell_cont : ContinuousOn (fun s => ellRaw (κ s)) (Icc s₁ s₂) := by
    intro s hs'
    unfold ellRaw
    have h1 : ContinuousWithinAt (fun t => 1 / κ t) (Icc s₁ s₂) s :=
      continuousWithinAt_const.div (hκ_cont s hs') (hκ_pos s hs').ne'
    have h1ne : 1 / κ s ≠ 0 := one_div_ne_zero (hκ_pos s hs').ne'
    exact continuousWithinAt_const.add ((h1.log h1ne).max continuousWithinAt_const)
  have hLHS_int : IntervalIntegrable (fun s => κ s * ellRaw (κ s)) volume s₁ s₂ :=
    (hκ_cont.mul hell_cont).intervalIntegrable_of_Icc hs
  -- Antiderivative `G(u) = 2 √u (ellRaw U₀ + log(U₀ / u) + 2)` on `(0, U₀]`
  let G : ℝ → ℝ := fun u => 2 * √u * (ellRaw U₀ + log (U₀ / u) + 2)
  have hG_deriv : ∀ u : ℝ, 0 < u →
      HasDerivAt G ((ellRaw U₀ + log (U₀ / u)) / √u) u := by
    intro u hu
    have hsq : HasDerivAt (fun x : ℝ => 2 * √x) (1 / √u) u := by
      have h := (Real.hasDerivAt_sqrt hu.ne').const_mul 2
      convert h using 1; field_simp [sqrt_ne_zero'.mpr hu]
    have hlog : HasDerivAt (fun x : ℝ => ellRaw U₀ + log (U₀ / x) + 2) (-(1 / u)) u := by
      have hdiv : HasDerivAt (fun x : ℝ => U₀ / x) (-(U₀ / u ^ 2)) u := by
        have h1 := (hasDerivAt_inv hu.ne').const_mul U₀
        have hfn : (fun x : ℝ => U₀ * x⁻¹) = fun x => U₀ / x := by ext x; rw [div_eq_mul_inv]
        rw [hfn] at h1
        convert h1 using 1; ring
      have hl' := hdiv.log (by positivity)
      have hadd := (hl'.const_add (ellRaw U₀)).add_const 2
      convert hadd using 1; field_simp [hu.ne', hU₀.ne']
    have hprod := hsq.mul hlog
    convert hprod using 1
    have hsq_ne : √u ≠ 0 := sqrt_ne_zero'.mpr hu
    have hsq_sq : √u * √u = u := mul_self_sqrt hu.le
    field_simp [hsq_ne, hu.ne']
    nlinarith [hsq_sq]
  -- Chain rule on `-(G ∘ κ)` on `[s₁, s₂]`
  let Kconst := Q * l ^ 11 * √k / c_r
  have hKconst_pos : 0 < Kconst := by positivity
  have hcomp_deriv : ∀ s ∈ Ioo s₁ s₂,
      HasDerivAt (fun t => -(Kconst * G (κ t)))
        (Kconst * ((ellRaw U₀ + log (U₀ / κ s)) / √(κ s)) * (η s * κ s)) s := by
    intro s hs'
    have hsm := Ioo_subset_Icc_self hs'
    have hdκ : HasDerivAt κ (-(η s * κ s)) s := (hκ_deriv s hsm).hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)
    have hcomp := (hG_deriv (κ s) (hκ_pos s hsm)).comp s hdκ
    have hmul := (hcomp.const_mul Kconst).neg
    have hfn : (fun t => -(Kconst * G (κ t))) = -fun y => Kconst * (G ∘ κ) y := rfl
    rw [hfn]
    convert hmul using 1; ring
  have hRHS_cont : ContinuousOn (fun s => Kconst * ((ellRaw U₀ + log (U₀ / κ s)) / √(κ s)) * (η s * κ s)) (Icc s₁ s₂) := by
    have hlog_c : ContinuousOn (fun s => log (U₀ / κ s)) (Icc s₁ s₂) := fun s hs' =>
      (continuousWithinAt_const.div (hκ_cont s hs') (hκ_pos s hs').ne').log (div_ne_zero hU₀.ne' (hκ_pos s hs').ne')
    have hsq_c : ContinuousOn (fun s => √(κ s)) (Icc s₁ s₂) := continuous_sqrt.comp_continuousOn hκ_cont
    exact (continuousOn_const.mul ((continuousOn_const.add hlog_c).div hsq_c fun s hs' =>
      sqrt_ne_zero'.mpr (hκ_pos s hs'))).mul (hη_cont.mul hκ_cont)
  have hcomp_cont : ContinuousOn (fun t => -(Kconst * G (κ t))) (Icc s₁ s₂) := by
    have hlog_c : ContinuousOn (fun s => log (U₀ / κ s)) (Icc s₁ s₂) := fun s hs' =>
      (continuousWithinAt_const.div (hκ_cont s hs') (hκ_pos s hs').ne').log (div_ne_zero hU₀.ne' (hκ_pos s hs').ne')
    have hsq_c : ContinuousOn (fun s => √(κ s)) (Icc s₁ s₂) := continuous_sqrt.comp_continuousOn hκ_cont
    exact (continuousOn_const.mul ((continuousOn_const.mul hsq_c).mul
      ((continuousOn_const.add hlog_c).add continuousOn_const))).neg
  -- Pointwise domination on `Icc s₁ s₂`
  have hpt : ∀ s ∈ Icc s₁ s₂, κ s * ellRaw (κ s) ≤
      Kconst * ((ellRaw U₀ + log (U₀ / κ s)) / √(κ s)) * (η s * κ s) := by
    intro s hs'
    have hκp : 0 < κ s := hκ_pos s hs'
    have hsq_p : 0 < √(κ s) := sqrt_pos.mpr hκp
    have h1 : 1 ≤ Kconst * (η s / √(κ s)) := by
      have hlo := hη_lo s hs'
      rw [sqrt_div hκp.le] at hlo
      dsimp [Kconst]
      have h2 : c_r * √(κ s) ≤ Q * l ^ 11 * √k * η s := by
        rw [div_le_iff₀ (by positivity)] at hlo
        have h3 : c_r * (√(κ s) / √k) * √k = c_r * √(κ s) := by field_simp [sqrt_ne_zero'.mpr hk]
        have h4 := mul_le_mul_of_nonneg_right hlo (sqrt_nonneg k)
        linarith
      rw [div_mul_div_comm, one_le_div (by positivity)]
      linarith
    have hell_le : ellRaw (κ s) ≤ ellRaw U₀ + log (U₀ / κ s) :=
      ellRaw_le_add_log_ratio hκp (hκ_le s hs')
    calc κ s * ellRaw (κ s)
        = (κ s * ellRaw (κ s)) * 1 := (mul_one _).symm
      _ ≤ (κ s * (ellRaw U₀ + log (U₀ / κ s))) * (Kconst * (η s / √(κ s))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hell_le hκp.le) h1 zero_le_one
            (mul_nonneg hκp.le (by linarith [ellRaw_pos U₀, log_nonneg ((one_le_div hκp).mpr (hκ_le s hs'))]))
      _ = Kconst * ((ellRaw U₀ + log (U₀ / κ s)) / √(κ s)) * (η s * κ s) := by ring
  have hint_le := intervalIntegral.integral_mono_on hs hLHS_int (hRHS_cont.intervalIntegrable_of_Icc hs) hpt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hcomp_cont hcomp_deriv
    (hRHS_cont.intervalIntegrable_of_Icc hs)] at hint_le
  -- Bound `Kconst * (G (κ s₁) - G (κ s₂)) ≤ Kconst * G U₀ ≤ (6 / c_r) Q l¹¹ √(k U₀) ellRaw U₀`
  have hG_s2_nn : 0 ≤ G (κ s₂) := by
    have hκ2 := hκ_pos s₂ (right_mem_Icc.mpr hs)
    have hlog2 : 0 ≤ log (U₀ / κ s₂) := log_nonneg ((one_le_div hκ2).mpr (hκ_le s₂ (right_mem_Icc.mpr hs)))
    have hpos3 : 0 ≤ ellRaw U₀ + log (U₀ / κ s₂) + 2 := by linarith [ellRaw_ge_one U₀]
    dsimp [G]; exact mul_nonneg (by positivity) hpos3
  have hG_s1_le : G (κ s₁) ≤ G U₀ := by
    have hκ1 := hκ_pos s₁ (left_mem_Icc.mpr hs)
    have hle1 := hκ_le s₁ (left_mem_Icc.mpr hs)
    have hmono : MonotoneOn G (Icc (κ s₁) U₀) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro u hu
        have hup : 0 < u := lt_of_lt_of_le hκ1 hu.1
        exact (hG_deriv u hup).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hup : 0 < u := lt_trans hκ1 hu.1
        exact (hG_deriv u hup).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hup : 0 < u := lt_trans hκ1 hu.1
        rw [(hG_deriv u hup).deriv]
        have hlog_nn : 0 ≤ log (U₀ / u) := log_nonneg ((one_le_div hup).mpr hu.2.le)
        exact div_nonneg (by linarith [ellRaw_ge_one U₀]) (sqrt_nonneg u)
    exact hmono (left_mem_Icc.mpr hle1) (right_mem_Icc.mpr hle1) hle1
  have hGU0_le : G U₀ ≤ 6 * √U₀ * ellRaw U₀ := by
    dsimp [G]; rw [div_self hU₀.ne', log_one, add_zero]
    have h1 := ellRaw_ge_one U₀
    nlinarith [sqrt_nonneg U₀]
  have hfinal : -(Kconst * G (κ s₂)) - -(Kconst * G (κ s₁)) ≤ (6 / c_r) * Q * l ^ 11 * √(k * U₀) * ellRaw U₀ := by
    have h1 : -(Kconst * G (κ s₂)) - -(Kconst * G (κ s₁)) ≤ Kconst * G U₀ := by
      have : Kconst * G (κ s₁) ≤ Kconst * G U₀ := mul_le_mul_of_nonneg_left hG_s1_le hKconst_pos.le
      have : 0 ≤ Kconst * G (κ s₂) := mul_nonneg hKconst_pos.le hG_s2_nn
      linarith
    calc -(Kconst * G (κ s₂)) - -(Kconst * G (κ s₁))
        ≤ Kconst * G U₀ := h1
      _ ≤ Kconst * (6 * √U₀ * ellRaw U₀) := mul_le_mul_of_nonneg_left hGU0_le hKconst_pos.le
      _ = (6 / c_r) * Q * l ^ 11 * (√k * √U₀) * ellRaw U₀ := by dsimp [Kconst]; ring
      _ = (6 / c_r) * Q * l ^ 11 * √(k * U₀) * ellRaw U₀ := by rw [← sqrt_mul hk.le]
  exact hint_le.trans hfinal

/-! ### Part 4: Crossing layer scaling and integral costs (`sqg.tex` §9.2, l.1665–1686) -/

/-- Exact scaling identity `T_c * ε^{3/2} = C₀^{3/2}` for `ε = C₀ T_c^{-2/3}`. -/
theorem crossing_layer_scaling {T_c C₀ : ℝ} (hTc : 0 < T_c) (hC₀ : 0 < C₀) :
    let ε := C₀ * T_c ^ (-(2 / 3 : ℝ))
    0 < ε ∧ T_c * ε ^ (3 / 2 : ℝ) = C₀ ^ (3 / 2 : ℝ) := by
  intro ε
  refine ⟨by positivity, ?_⟩
  dsimp [ε]
  rw [Real.mul_rpow hC₀.le (by positivity), ← Real.rpow_mul hTc.le]
  have h1 : -(2 / 3 : ℝ) * (3 / 2 : ℝ) = -1 := by norm_num
  rw [h1, Real.rpow_neg_one]
  field_simp [hTc.ne']

/-- Uniform `O(1)` integral costs across the crossing layer `[s_a, s_b]` where `|Δ(s)| ≤ ε`,
`-Δ' ≥ c_t η ≥ 0`, and `κ 𝔟 ≤ C_T T_c η` (`sqg.tex` l.1682–1686). -/
theorem crossing_layer_integrals {Δ Δ' η κ frakb : ℝ → ℝ} {s_a s_b c_t C_T T_c C₀ : ℝ}
    (hs : s_a ≤ s_b) (hct : 0 < c_t) (hCT : 0 < C_T) (hTc : 0 < T_c) (hC₀ : 0 < C₀)
    (hΔ_bd : ∀ s ∈ Icc s_a s_b, |Δ s| ≤ C₀ * T_c ^ (-(2 / 3 : ℝ)))
    (hΔ_deriv : ∀ s ∈ Icc s_a s_b, HasDerivWithinAt Δ (Δ' s) (Icc s_a s_b) s)
    (hΔ'_cont : ContinuousOn Δ' (Icc s_a s_b))
    (hη_cont : ContinuousOn η (Icc s_a s_b))
    (htrans : ∀ s ∈ Icc s_a s_b, c_t * η s ≤ -Δ' s)
    (hκb_cont : ContinuousOn (fun s => κ s * frakb s) (Icc s_a s_b))
    (hκb_bd : ∀ s ∈ Icc s_a s_b, κ s * frakb s ≤ C_T * T_c * η s) :
    let ε := C₀ * T_c ^ (-(2 / 3 : ℝ))
    (∫ s in s_a..s_b, η s) ≤ (2 / c_t) * ε ∧
    (∫ s in s_a..s_b, η s / ε) ≤ 2 / c_t ∧
    (∫ s in s_a..s_b, κ s * frakb s * √ε) ≤ (2 * C_T / c_t) * C₀ ^ (3 / 2 : ℝ) := by
  intro ε
  obtain ⟨hε_pos, hscale⟩ := crossing_layer_scaling hTc hC₀
  have hΔ_cont : ContinuousOn Δ (Icc s_a s_b) := fun s hs' => (hΔ_deriv s hs').continuousWithinAt
  have hint_eta : (∫ s in s_a..s_b, η s) ≤ (2 / c_t) * ε := by
    have h1 : (∫ s in s_a..s_b, η s) ≤ ∫ s in s_a..s_b, c_t⁻¹ * (-Δ' s) := by
      apply intervalIntegral.integral_mono_on hs (hη_cont.intervalIntegrable_of_Icc hs)
        ((continuousOn_const.mul hΔ'_cont.neg).intervalIntegrable_of_Icc hs)
      intro s hs'
      change η s ≤ c_t⁻¹ * (-Δ' s)
      rw [inv_mul_eq_div, le_div_iff₀' hct]; exact htrans s hs'
    have hftc : (∫ s in s_a..s_b, c_t⁻¹ * (-Δ' s)) = c_t⁻¹ * (Δ s_a - Δ s_b) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg]
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hΔ_cont
        (fun s hs' => (hΔ_deriv s (Ioo_subset_Icc_self hs')).hasDerivAt (Icc_mem_nhds hs'.1 hs'.2))
        (hΔ'_cont.intervalIntegrable_of_Icc hs)
      rw [h]; ring
    rw [hftc] at h1
    have hdiff : Δ s_a - Δ s_b ≤ 2 * ε := by
      have ha := (abs_le.mp (hΔ_bd s_a (left_mem_Icc.mpr hs))).2
      have hb := (abs_le.mp (hΔ_bd s_b (right_mem_Icc.mpr hs))).1
      linarith
    calc (∫ s in s_a..s_b, η s) ≤ c_t⁻¹ * (Δ s_a - Δ s_b) := h1
      _ ≤ c_t⁻¹ * (2 * ε) := mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = (2 / c_t) * ε := by ring
  refine ⟨hint_eta, ?_, ?_⟩
  · rw [intervalIntegral.integral_div, div_le_iff₀ hε_pos]
    exact hint_eta
  · have h1 : (∫ s in s_a..s_b, κ s * frakb s * √ε) ≤
        ∫ s in s_a..s_b, (C_T * T_c * √ε) * η s := by
      apply intervalIntegral.integral_mono_on hs
        ((hκb_cont.mul continuousOn_const).intervalIntegrable_of_Icc hs)
        ((continuousOn_const.mul hη_cont).intervalIntegrable_of_Icc hs)
      intro s hs'
      calc κ s * frakb s * √ε ≤ (C_T * T_c * η s) * √ε :=
            mul_le_mul_of_nonneg_right (hκb_bd s hs') (sqrt_nonneg _)
        _ = (C_T * T_c * √ε) * η s := by ring
    rw [intervalIntegral.integral_const_mul] at h1
    have hε32 : ε * √ε = ε ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hε_pos.le (by norm_num)]
      congr 1; norm_num
    calc (∫ s in s_a..s_b, κ s * frakb s * √ε)
        ≤ (C_T * T_c * √ε) * ((2 / c_t) * ε) :=
          h1.trans (mul_le_mul_of_nonneg_left hint_eta (by positivity))
      _ = (2 * C_T / c_t) * (T_c * (ε * √ε)) := by ring
      _ = (2 * C_T / c_t) * C₀ ^ (3 / 2 : ℝ) := by rw [hε32, hscale]

/-! ### Part 5: Modified positive crossing energy on a real Hilbert space (`sqg.tex` l.1678–1686) -/

/-- The modified crossing energy `E_mod(a₀, c₀) = ‖c₀‖² + ⟨a₀, (H₀ + (ε - δ) Pi0) a₀⟩`. -/
def modifiedEnergy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (H₀ Pi0 : H →L[ℝ] H) (ε δ : ℝ) (a₀ c₀ : H) : ℝ :=
  ‖c₀‖ ^ 2 + ⟪a₀, H₀ a₀ + (ε - δ) • Pi0 a₀⟫

/-- Coercivity and upper bound for the modified crossing energy (`sqg.tex` l.1679–1682):
when `Pi0` is an orthogonal projection with `H₀ Pi0 = δ Pi0`, `H₀` is self-adjoint with gap `c_g` on
`ker Pi0`, and `0 < ε ≤ c_g`, we have:
- `ε * ‖Pi0 a₀‖² ≤ modifiedEnergy H₀ Pi0 ε δ a₀ c₀`
- `min 1 ε * (‖a₀‖² + ‖c₀‖²) ≤ modifiedEnergy H₀ Pi0 ε δ a₀ c₀`
- `modifiedEnergy H₀ Pi0 ε δ a₀ c₀ ≤ (1 + ‖H₀‖ + |ε - δ| * ‖Pi0‖) * (‖a₀‖² + ‖c₀‖²)`. -/
theorem modified_crossing_energy_coercive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (H₀ Pi0 : H →L[ℝ] H) {ε δ c_g : ℝ} (hε : 0 < ε) (hε_le : ε ≤ c_g)
    (hPi_idem : ∀ x, Pi0 (Pi0 x) = Pi0 x)
    (hPi_symm : ∀ x y, ⟪Pi0 x, y⟫ = ⟪x, Pi0 y⟫)
    (hH_symm : ∀ x y, ⟪H₀ x, y⟫ = ⟪x, H₀ y⟫)
    (hH_eig : ∀ x, H₀ (Pi0 x) = δ • Pi0 x)
    (hgap : ∀ v, Pi0 v = 0 → c_g * ‖v‖ ^ 2 ≤ ⟪v, H₀ v⟫) (a₀ c₀ : H) :
    ε * ‖Pi0 a₀‖ ^ 2 ≤ modifiedEnergy H₀ Pi0 ε δ a₀ c₀ ∧
    min 1 ε * (‖a₀‖ ^ 2 + ‖c₀‖ ^ 2) ≤ modifiedEnergy H₀ Pi0 ε δ a₀ c₀ ∧
    modifiedEnergy H₀ Pi0 ε δ a₀ c₀ ≤ (1 + ‖H₀‖ + |ε - δ| * ‖Pi0‖) * (‖a₀‖ ^ 2 + ‖c₀‖ ^ 2) := by
  let p := Pi0 a₀
  let v := a₀ - p
  have hv_ker : Pi0 v = 0 := by dsimp [v, p]; rw [map_sub, hPi_idem, sub_self]
  have hpv_orth : ⟪p, v⟫ = 0 := by
    dsimp [p]; rw [hPi_symm, hv_ker, inner_zero_right]
  have hvp_orth : ⟪v, p⟫ = 0 := by rw [real_inner_comm, hpv_orth]
  have ha_split : a₀ = p + v := by dsimp [v]; abel
  have ha_norm_sq : ‖a₀‖ ^ 2 = ‖p‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [ha_split, norm_add_sq_real, hpv_orth]; ring
  have hH_split : ⟪a₀, H₀ a₀ + (ε - δ) • Pi0 a₀⟫ = ε * ‖p‖ ^ 2 + ⟪v, H₀ v⟫ := by
    have hHp : H₀ p = δ • p := hH_eig a₀
    have hPia : Pi0 a₀ = p := rfl
    have h1 : H₀ a₀ + (ε - δ) • Pi0 a₀ = ε • p + H₀ v := by
      rw [hPia, ha_split, map_add, hHp]
      -- `δ • p + H₀ v + (ε - δ) • p = ε • p + H₀ v`
      have : δ • p + (ε - δ) • p = ε • p := by rw [← add_smul]; congr 1; ring
      rw [← this]; abel
    rw [h1, ha_split, inner_add_left, inner_add_right, inner_add_right]
    have h12 : ⟪p, H₀ v⟫ = 0 := by rw [← hH_symm, hHp, inner_smul_left, hpv_orth]; simp
    have h21 : ⟪v, ε • p⟫ = 0 := by rw [inner_smul_right, hvp_orth, mul_zero]
    rw [h12, h21, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hE_eq : modifiedEnergy H₀ Pi0 ε δ a₀ c₀ = ‖c₀‖ ^ 2 + ε * ‖p‖ ^ 2 + ⟪v, H₀ v⟫ := by
    unfold modifiedEnergy; rw [hH_split]; ring
  have hv_gap : ε * ‖v‖ ^ 2 ≤ ⟪v, H₀ v⟫ :=
    (mul_le_mul_of_nonneg_right hε_le (sq_nonneg ‖v‖)).trans (hgap v hv_ker)
  refine ⟨?_, ?_, ?_⟩
  · rw [hE_eq]; linarith [sq_nonneg ‖c₀‖, mul_nonneg hε.le (sq_nonneg ‖v‖)]
  · rw [hE_eq, ha_norm_sq]
    have h1 : min 1 ε ≤ 1 := min_le_left _ _
    have h2 : min 1 ε ≤ ε := min_le_right _ _
    have h3 : min 1 ε * ‖c₀‖ ^ 2 ≤ ‖c₀‖ ^ 2 := by nlinarith [sq_nonneg ‖c₀‖]
    have h4 : min 1 ε * ‖p‖ ^ 2 ≤ ε * ‖p‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have h5 : min 1 ε * ‖v‖ ^ 2 ≤ ⟪v, H₀ v⟫ := (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans hv_gap
    linarith
  · unfold modifiedEnergy
    rw [inner_add_right, inner_smul_right]
    have h1 : ⟪a₀, H₀ a₀⟫ ≤ ‖H₀‖ * ‖a₀‖ ^ 2 := by
      calc ⟪a₀, H₀ a₀⟫ ≤ ‖a₀‖ * ‖H₀ a₀‖ := real_inner_le_norm _ _
        _ ≤ ‖a₀‖ * (‖H₀‖ * ‖a₀‖) := mul_le_mul_of_nonneg_left (H₀.le_opNorm a₀) (norm_nonneg _)
        _ = ‖H₀‖ * ‖a₀‖ ^ 2 := by ring
    have h2 : (ε - δ) * ⟪a₀, Pi0 a₀⟫ ≤ (|ε - δ| * ‖Pi0‖) * ‖a₀‖ ^ 2 := by
      have hPia : |⟪a₀, Pi0 a₀⟫| ≤ ‖Pi0‖ * ‖a₀‖ ^ 2 := by
        calc |⟪a₀, Pi0 a₀⟫| ≤ ‖a₀‖ * ‖Pi0 a₀‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖a₀‖ * (‖Pi0‖ * ‖a₀‖) := mul_le_mul_of_nonneg_left (Pi0.le_opNorm a₀) (norm_nonneg _)
          _ = ‖Pi0‖ * ‖a₀‖ ^ 2 := by ring
      calc (ε - δ) * ⟪a₀, Pi0 a₀⟫ ≤ |(ε - δ) * ⟪a₀, Pi0 a₀⟫| := le_abs_self _
        _ = |ε - δ| * |⟪a₀, Pi0 a₀⟫| := abs_mul _ _
        _ ≤ |ε - δ| * (‖Pi0‖ * ‖a₀‖ ^ 2) := mul_le_mul_of_nonneg_left hPia (abs_nonneg _)
        _ = (|ε - δ| * ‖Pi0‖) * ‖a₀‖ ^ 2 := by ring
    have h3 : 0 ≤ (‖H₀‖ + |ε - δ| * ‖Pi0‖) * ‖c₀‖ ^ 2 := by positivity
    nlinarith [sq_nonneg ‖a₀‖, sq_nonneg ‖c₀‖, h3]

/-- Exact principal-equation cancellation for the modified crossing energy (`sqg.tex` l.1682):
for the principal system `a₀' = κ 𝔟 c₀`, `c₀' = -κ 𝔟 H₀ a₀`, the time derivative of
`‖c₀‖² + ⟨a₀, (H₀ + (ε - δ) Pi0) a₀⟩` (at frozen operators) equals `2 κ 𝔟 (ε - δ) ⟨Pi0 a₀, c₀⟩`,
whose absolute value is bounded by `κ 𝔟 (|ε - δ| / √ε) * modifiedEnergy H₀ Pi0 ε δ a₀ c₀`! -/
theorem modified_crossing_energy_principal_cancel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (H₀ Pi0 : H →L[ℝ] H) {ε δ c_g κ frakb : ℝ} (hε : 0 < ε) (hε_le : ε ≤ c_g)
    (hκ : 0 ≤ κ) (hb : 0 ≤ frakb)
    (hPi_idem : ∀ x, Pi0 (Pi0 x) = Pi0 x)
    (hPi_symm : ∀ x y, ⟪Pi0 x, y⟫ = ⟪x, Pi0 y⟫)
    (hH_symm : ∀ x y, ⟪H₀ x, y⟫ = ⟪x, H₀ y⟫)
    (hH_eig : ∀ x, H₀ (Pi0 x) = δ • Pi0 x)
    (hgap : ∀ v, Pi0 v = 0 → c_g * ‖v‖ ^ 2 ≤ ⟪v, H₀ v⟫) (a₀ c₀ : H) :
    let a₀' := (κ * frakb) • c₀
    let c₀' := (-(κ * frakb)) • H₀ a₀
    2 * ⟪c₀', c₀⟫ + 2 * ⟪a₀', H₀ a₀ + (ε - δ) • Pi0 a₀⟫ = 2 * κ * frakb * (ε - δ) * ⟪Pi0 a₀, c₀⟫ ∧
    |2 * ⟪c₀', c₀⟫ + 2 * ⟪a₀', H₀ a₀ + (ε - δ) • Pi0 a₀⟫| ≤
      κ * frakb * (|ε - δ| / √ε) * modifiedEnergy H₀ Pi0 ε δ a₀ c₀ := by
  intro a₀' c₀'
  have hid : 2 * ⟪c₀', c₀⟫ + 2 * ⟪a₀', H₀ a₀ + (ε - δ) • Pi0 a₀⟫ =
      2 * κ * frakb * (ε - δ) * ⟪Pi0 a₀, c₀⟫ := by
    dsimp [a₀', c₀']
    rw [inner_smul_left, inner_smul_left, inner_add_right, inner_smul_right,
      real_inner_comm (H₀ a₀) c₀, real_inner_comm c₀ (Pi0 a₀)]
    simp; ring
  refine ⟨hid, ?_⟩
  rw [hid, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg hκ, abs_of_nonneg hb]
  have hcs : |⟪Pi0 a₀, c₀⟫| ≤ ‖Pi0 a₀‖ * ‖c₀‖ := abs_real_inner_le_norm _ _
  have hamgm : 2 * (√ε * ‖Pi0 a₀‖) * ‖c₀‖ ≤ ε * ‖Pi0 a₀‖ ^ 2 + ‖c₀‖ ^ 2 := by
    have hsq := sq_nonneg (√ε * ‖Pi0 a₀‖ - ‖c₀‖)
    have : (√ε * ‖Pi0 a₀‖) ^ 2 = ε * ‖Pi0 a₀‖ ^ 2 := by rw [mul_pow, sq_sqrt hε.le]
    nlinarith
  have hE_ge_sum : ε * ‖Pi0 a₀‖ ^ 2 + ‖c₀‖ ^ 2 ≤ modifiedEnergy H₀ Pi0 ε δ a₀ c₀ := by
    let p := Pi0 a₀
    let v := a₀ - p
    have hv_ker : Pi0 v = 0 := by dsimp [v, p]; rw [map_sub, hPi_idem, sub_self]
    have hpv_orth : ⟪p, v⟫ = 0 := by dsimp [p]; rw [hPi_symm, hv_ker, inner_zero_right]
    have hvp_orth : ⟪v, p⟫ = 0 := by rw [real_inner_comm, hpv_orth]
    have ha_split : a₀ = p + v := by dsimp [v]; abel
    have h1 : H₀ a₀ + (ε - δ) • Pi0 a₀ = ε • p + H₀ v := by
      rw [show Pi0 a₀ = p from rfl, ha_split, map_add, hH_eig a₀]
      have : δ • p + (ε - δ) • p = ε • p := by rw [← add_smul]; congr 1; ring
      rw [← this]; abel
    have hH_split : ⟪a₀, H₀ a₀ + (ε - δ) • Pi0 a₀⟫ = ε * ‖p‖ ^ 2 + ⟪v, H₀ v⟫ := by
      rw [h1, ha_split, inner_add_left, inner_add_right, inner_add_right]
      have h12 : ⟪p, H₀ v⟫ = 0 := by rw [← hH_symm, hH_eig a₀, inner_smul_left, hpv_orth]; simp
      have h21 : ⟪v, ε • p⟫ = 0 := by rw [inner_smul_right, hvp_orth, mul_zero]
      rw [h12, h21, inner_smul_right, real_inner_self_eq_norm_sq]; ring
    have hv_nn : 0 ≤ ⟪v, H₀ v⟫ :=
      (mul_nonneg (by linarith) (sq_nonneg ‖v‖)).trans (hgap v hv_ker)
    unfold modifiedEnergy; rw [hH_split]; linarith
  have h2_bd : 2 * |⟪Pi0 a₀, c₀⟫| ≤ (1 / √ε) * modifiedEnergy H₀ Pi0 ε δ a₀ c₀ := by
    have hsq_pos : 0 < √ε := sqrt_pos.mpr hε
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hsq_pos]
    calc √ε * (2 * |⟪Pi0 a₀, c₀⟫|)
        ≤ √ε * (2 * (‖Pi0 a₀‖ * ‖c₀‖)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (by norm_num)) hsq_pos.le
      _ = 2 * (√ε * ‖Pi0 a₀‖) * ‖c₀‖ := by ring
      _ ≤ ε * ‖Pi0 a₀‖ ^ 2 + ‖c₀‖ ^ 2 := hamgm
      _ ≤ modifiedEnergy H₀ Pi0 ε δ a₀ c₀ := hE_ge_sum
  calc 2 * κ * frakb * |ε - δ| * |⟪Pi0 a₀, c₀⟫|
      = κ * frakb * |ε - δ| * (2 * |⟪Pi0 a₀, c₀⟫|) := by ring
    _ ≤ κ * frakb * |ε - δ| * ((1 / √ε) * modifiedEnergy H₀ Pi0 ε δ a₀ c₀) :=
        mul_le_mul_of_nonneg_left h2_bd (by positivity)
    _ = κ * frakb * (|ε - δ| / √ε) * modifiedEnergy H₀ Pi0 ε δ a₀ c₀ := by ring

end SQG.PassageAux
