/-
`sqg.tex`, Section 12 (`s:slow`, lines 2268–2367): the analytic-strip weighted Fourier `L¹`
algebra (`|·|_{ρ, i}` on the line and on the periodic lattice `ℤ / N`), dilation contraction
`S(t, u)`, Cauchy derivative / high-frequency tail decay, Gevrey-2 Fourier decay optimization
`(e:fieldfourier)`, exponential composition series `exp(i η Z)`, and multilinear potential
series `(e:slowpotbound)`.

Leaf module (imports ONLY `Mathlib`) — zero diamond risk.
All results proved here with 0 `sorry`s and strictly standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/
import Mathlib

open Real Set MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section

namespace SQG.Slow

/-! ### 1. Analytic-strip weighted Fourier `L¹` norms on `ℝ` and on `ℤ / N` -/

/-- Weighted Fourier `L¹` norm on the line (`sqg.tex` line 2284):
`|f|_ρ = ∫ exp(ρ |ξ|) f(ξ) dξ / (2π)` for a nonnegative frequency profile `f : ℝ → ℝ`. -/
def lineNorm (ρ : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ ξ : ℝ, exp (ρ * |ξ|) * f ξ / (2 * π)

/-- Weighted Fourier `ℓ¹` norm on the periodic lattice `k = n / N` (`sqg.tex` line 2287):
`|c|_{N, ρ} = ∑_{n : ℤ} exp(ρ |n / N|) c(n)` for a nonnegative profile `c : ℤ → ℝ`. -/
def perNorm (N ρ : ℝ) (c : ℤ → ℝ) : ℝ :=
  ∑' n : ℤ, exp (ρ * |(n : ℝ) / N|) * c n

/-- Submultiplicativity of the analytic-strip weight `exp(ρ |ξ|)` for `0 ≤ ρ`. -/
lemma exp_abs_add_le {ρ : ℝ} (hρ : 0 ≤ ρ) (a b : ℝ) :
    exp (ρ * |a + b|) ≤ exp (ρ * |a|) * exp (ρ * |b|) := by
  rw [← exp_add, ← mul_add]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_add_le a b) hρ)

/-- `lineNorm` is monotone in the strip width `ρ` for nonnegative integrable profiles. -/
theorem lineNorm_mono_rho {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) {f : ℝ → ℝ}
    (hf_nn : ∀ ξ, 0 ≤ f ξ)
    (hf₁ : Integrable (fun ξ => exp (ρ₁ * |ξ|) * f ξ))
    (hf₂ : Integrable (fun ξ => exp (ρ₂ * |ξ|) * f ξ)) :
    lineNorm ρ₁ f ≤ lineNorm ρ₂ f := by
  unfold lineNorm
  apply integral_mono (hf₁.div_const (2 * π)) (hf₂.div_const (2 * π))
  intro ξ
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hρ (abs_nonneg ξ))) (hf_nn ξ)

/-- **Banach algebra convolution bound on the line** (`sqg.tex` line 2287):
`|f * g|_ρ ≤ |f|_ρ |g|_ρ` (with `2π`-normalized Fourier convolution). -/
theorem lineNorm_conv_le {ρ : ℝ} (hρ : 0 ≤ ρ) {f g : ℝ → ℝ}
    (hf_m : Measurable f) (hg_m : Measurable g)
    (hf_nn : ∀ ξ, 0 ≤ f ξ) (hg_nn : ∀ ξ, 0 ≤ g ξ)
    (hf_int : Integrable (fun ξ => exp (ρ * |ξ|) * f ξ))
    (hg_int : Integrable (fun ξ => exp (ρ * |ξ|) * g ξ)) :
    lineNorm ρ (fun ξ => ∫ η : ℝ, f (ξ - η) * g η / (2 * π)) ≤
      lineNorm ρ f * lineNorm ρ g := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  -- Work in `ℝ≥0∞` via Tonelli's theorem so no separate integrability of `f * g` is needed
  let F : ℝ → ℝ≥0∞ := fun ξ => ENNReal.ofReal (exp (ρ * |ξ|) * f ξ / (2 * π))
  let G : ℝ → ℝ≥0∞ := fun ξ => ENNReal.ofReal (exp (ρ * |ξ|) * g ξ / (2 * π))
  have hF_m : Measurable F := by
    unfold F; fun_prop
  have hG_m : Measurable G := by
    unfold G; fun_prop
  have hF_fin : ∫⁻ ξ, F ξ < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ξ => by
      exact div_nonneg (mul_nonneg (exp_pos _).le (hf_nn ξ)) h2π.le)).mp
      (hf_int.div_const (2 * π)).hasFiniteIntegral
  have hG_fin : ∫⁻ ξ, G ξ < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ξ => by
      exact div_nonneg (mul_nonneg (exp_pos _).le (hg_nn ξ)) h2π.le)).mp
      (hg_int.div_const (2 * π)).hasFiniteIntegral
  have hF_toReal : (∫⁻ ξ, F ξ).toReal = lineNorm ρ f := by
    unfold lineNorm F
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ξ => div_nonneg (mul_nonneg (exp_pos _).le (hf_nn ξ)) h2π.le)
      (hf_int.div_const (2 * π)).aestronglyMeasurable]
  have hG_toReal : (∫⁻ ξ, G ξ).toReal = lineNorm ρ g := by
    unfold lineNorm G
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ξ => div_nonneg (mul_nonneg (exp_pos _).le (hg_nn ξ)) h2π.le)
      (hg_int.div_const (2 * π)).aestronglyMeasurable]
  -- Pointwise domination of the integrand in `ℝ≥0∞`
  have hpt : ∀ ξ : ℝ,
      ENNReal.ofReal (exp (ρ * |ξ|) * (∫ η : ℝ, f (ξ - η) * g η / (2 * π)) / (2 * π)) ≤
        ∫⁻ η : ℝ, F (ξ - η) * G η := by
    intro ξ
    have hpull : exp (ρ * |ξ|) * (∫ η : ℝ, f (ξ - η) * g η / (2 * π)) / (2 * π) =
        ∫ η : ℝ, exp (ρ * |ξ|) * (f (ξ - η) * g η / (2 * π)) / (2 * π) := by
      rw [← integral_const_mul, ← integral_div]
    rw [hpull]
    have hnn_in : ∀ η : ℝ, 0 ≤ exp (ρ * |ξ|) * (f (ξ - η) * g η / (2 * π)) / (2 * π) := fun η =>
      div_nonneg (mul_nonneg (exp_pos _).le
        (div_nonneg (mul_nonneg (hf_nn _) (hg_nn _)) h2π.le)) h2π.le
    have hofReal_le :
        ENNReal.ofReal (∫ η : ℝ, exp (ρ * |ξ|) * (f (ξ - η) * g η / (2 * π)) / (2 * π)) ≤
          ∫⁻ η : ℝ, ENNReal.ofReal (exp (ρ * |ξ|) * (f (ξ - η) * g η / (2 * π)) / (2 * π)) := by
      by_cases hi : Integrable (fun η : ℝ => exp (ρ * |ξ|) * (f (ξ - η) * g η / (2 * π)) / (2 * π))
      · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn_in) hi.aestronglyMeasurable,
          ENNReal.ofReal_toReal
            ((hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn_in)).mp hi.hasFiniteIntegral).ne]
      · rw [integral_undef hi, ENNReal.ofReal_zero]
        exact zero_le
    calc ENNReal.ofReal (∫ η : ℝ, exp (ρ * |ξ|) * (f (ξ - η) * g η / (2 * π)) / (2 * π))
        ≤ ∫⁻ η : ℝ, ENNReal.ofReal (exp (ρ * |ξ|) * (f (ξ - η) * g η / (2 * π)) / (2 * π)) :=
          hofReal_le
      _ ≤ ∫⁻ η : ℝ, F (ξ - η) * G η := by
          apply lintegral_mono
          intro η
          dsimp only [F, G]
          rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (exp_pos _).le (hf_nn _)) h2π.le)]
          apply ENNReal.ofReal_le_ofReal
          have hexp : exp (ρ * |ξ|) ≤ exp (ρ * |ξ - η|) * exp (ρ * |η|) := by
            have : ξ = (ξ - η) + η := by ring
            conv_lhs => rw [this]
            exact exp_abs_add_le hρ (ξ - η) η
          have hfac : (exp (ρ * |ξ - η|) * f (ξ - η) / (2 * π)) *
              (exp (ρ * |η|) * g η / (2 * π)) =
              (exp (ρ * |ξ - η|) * exp (ρ * |η|)) * (f (ξ - η) * g η / (2 * π)) / (2 * π) := by
            ring
          rw [hfac]
          apply div_le_div_of_nonneg_right _ h2π.le
          exact mul_le_mul_of_nonneg_right hexp
            (div_nonneg (mul_nonneg (hf_nn _) (hg_nn _)) h2π.le)
  -- Tonelli swap + translation invariance on `ℝ`
  have htonelli : (∫⁻ ξ : ℝ, ∫⁻ η : ℝ, F (ξ - η) * G η) = (∫⁻ ξ, F ξ) * (∫⁻ η, G η) := by
    have hmeas : Measurable (fun p : ℝ × ℝ => F (p.1 - p.2) * G p.2) :=
      (hF_m.comp (measurable_fst.sub measurable_snd)).mul (hG_m.comp measurable_snd)
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    calc ∫⁻ η : ℝ, ∫⁻ ξ : ℝ, F (ξ - η) * G η
        = ∫⁻ η : ℝ, (∫⁻ ξ : ℝ, F (ξ - η)) * G η := by
          congr 1; ext η; exact lintegral_mul_const _ (hF_m.comp (measurable_id.sub measurable_const))
      _ = ∫⁻ η : ℝ, (∫⁻ ξ : ℝ, F ξ) * G η := by
          congr 1; ext η; rw [lintegral_sub_right_eq_self F η]
      _ = (∫⁻ ξ : ℝ, F ξ) * (∫⁻ η : ℝ, G η) := lintegral_const_mul _ hG_m
  -- Convert back to Bochner integral
  have hconv_nn : ∀ ξ : ℝ,
      0 ≤ exp (ρ * |ξ|) * (∫ η : ℝ, f (ξ - η) * g η / (2 * π)) / (2 * π) := fun ξ =>
    div_nonneg (mul_nonneg (exp_pos _).le (integral_nonneg fun η =>
      div_nonneg (mul_nonneg (hf_nn _) (hg_nn _)) h2π.le)) h2π.le
  have hfin_lhs : ∫⁻ ξ : ℝ,
      ENNReal.ofReal (exp (ρ * |ξ|) * (∫ η : ℝ, f (ξ - η) * g η / (2 * π)) / (2 * π)) ≤
      (∫⁻ ξ, F ξ) * (∫⁻ η, G η) :=
    (lintegral_mono hpt).trans htonelli.le
  have htop : (∫⁻ ξ, F ξ) * (∫⁻ η, G η) ≠ ⊤ := ENNReal.mul_ne_top hF_fin.ne hG_fin.ne
  have htoReal := ENNReal.toReal_mono htop hfin_lhs
  rw [ENNReal.toReal_mul, hF_toReal, hG_toReal] at htoReal
  have hle_lhs : lineNorm ρ (fun ξ => ∫ η : ℝ, f (ξ - η) * g η / (2 * π)) ≤
      (∫⁻ ξ : ℝ, ENNReal.ofReal
        (exp (ρ * |ξ|) * (∫ η : ℝ, f (ξ - η) * g η / (2 * π)) / (2 * π))).toReal := by
    unfold lineNorm
    by_cases hint : Integrable (fun ξ => exp (ρ * |ξ|) *
        (∫ η : ℝ, f (ξ - η) * g η / (2 * π)) / (2 * π))
    · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hconv_nn) hint.aestronglyMeasurable]
    · rw [integral_undef hint]
      exact ENNReal.toReal_nonneg
  exact hle_lhs.trans htoReal

private lemma ennreal_tsum_conv (A B : ℤ → ℝ≥0∞) :
    (∑' n : ℤ, ∑' k : ℤ, A (n - k) * B k) = (∑' n : ℤ, A n) * (∑' k : ℤ, B k) := by
  rw [tsum_comm]
  calc ∑' k : ℤ, ∑' n : ℤ, A (n - k) * B k
      = ∑' k : ℤ, (∑' n : ℤ, A (n - k)) * B k := by
        congr 1; ext k; rw [ENNReal.tsum_mul_right]
    _ = ∑' k : ℤ, (∑' n : ℤ, A n) * B k := by
        congr 1; ext k; congr 1
        exact (Equiv.subRight k).tsum_eq A
    _ = (∑' n : ℤ, A n) * (∑' k : ℤ, B k) := by rw [ENNReal.tsum_mul_left]

/-- **Banach algebra convolution bound on the periodic lattice `ℤ / N`** (`sqg.tex` line 2287):
`|a * b|_{N, ρ} ≤ |a|_{N, ρ} |b|_{N, ρ}`. -/
theorem perNorm_conv_le {N ρ : ℝ} (hρ : 0 ≤ ρ) {a b : ℤ → ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (hb_nn : ∀ n, 0 ≤ b n)
    (ha_sum : Summable (fun n : ℤ => exp (ρ * |(n : ℝ) / N|) * a n))
    (hb_sum : Summable (fun n : ℤ => exp (ρ * |(n : ℝ) / N|) * b n)) :
    perNorm N ρ (fun n => ∑' k : ℤ, a (n - k) * b k) ≤ perNorm N ρ a * perNorm N ρ b := by
  let A : ℤ → ℝ≥0∞ := fun n => ENNReal.ofReal (exp (ρ * |(n : ℝ) / N|) * a n)
  let B : ℤ → ℝ≥0∞ := fun n => ENNReal.ofReal (exp (ρ * |(n : ℝ) / N|) * b n)
  have hA_fin : ∑' n : ℤ, A n ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (exp_pos _).le (ha_nn n)) ha_sum]
    exact ENNReal.ofReal_ne_top
  have hB_fin : ∑' n : ℤ, B n ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (exp_pos _).le (hb_nn n)) hb_sum]
    exact ENNReal.ofReal_ne_top
  have hA_toReal : (∑' n : ℤ, A n).toReal = perNorm N ρ a := by
    unfold perNorm A
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (exp_pos _).le (ha_nn n)) ha_sum,
      ENNReal.toReal_ofReal (tsum_nonneg fun n => mul_nonneg (exp_pos _).le (ha_nn n))]
  have hB_toReal : (∑' n : ℤ, B n).toReal = perNorm N ρ b := by
    unfold perNorm B
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (exp_pos _).le (hb_nn n)) hb_sum,
      ENNReal.toReal_ofReal (tsum_nonneg fun n => mul_nonneg (exp_pos _).le (hb_nn n))]
  have hpt : ∀ n : ℤ,
      ENNReal.ofReal (exp (ρ * |(n : ℝ) / N|) * ∑' k : ℤ, a (n - k) * b k) ≤
        ∑' k : ℤ, A (n - k) * B k := by
    intro n
    have hle_k : ∀ k : ℤ, ENNReal.ofReal (exp (ρ * |(n : ℝ) / N|) * (a (n - k) * b k)) ≤
        A (n - k) * B k := by
      intro k
      dsimp only [A, B]
      rw [← ENNReal.ofReal_mul (mul_nonneg (exp_pos _).le (ha_nn _))]
      apply ENNReal.ofReal_le_ofReal
      have hexp : exp (ρ * |(n : ℝ) / N|) ≤
          exp (ρ * |((n - k : ℤ) : ℝ) / N|) * exp (ρ * |(k : ℝ) / N|) := by
        have hsplit : (n : ℝ) / N = ((n - k : ℤ) : ℝ) / N + (k : ℝ) / N := by
          push_cast; rw [sub_div, sub_add_cancel]
        rw [hsplit]
        exact exp_abs_add_le hρ _ _
      have hfac : (exp (ρ * |((n - k : ℤ) : ℝ) / N|) * a (n - k)) *
          (exp (ρ * |(k : ℝ) / N|) * b k) =
          (exp (ρ * |((n - k : ℤ) : ℝ) / N|) * exp (ρ * |(k : ℝ) / N|)) * (a (n - k) * b k) := by
        ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_right hexp (mul_nonneg (ha_nn _) (hb_nn _))
    by_cases hs : Summable (fun k : ℤ => a (n - k) * b k)
    · rw [← tsum_mul_left,
        ENNReal.ofReal_tsum_of_nonneg
          (fun k => mul_nonneg (exp_pos _).le (mul_nonneg (ha_nn _) (hb_nn _)))
          (hs.mul_left _)]
      exact tsum_le_tsum hle_k
    · rw [tsum_eq_zero_of_not_summable hs, mul_zero, ENNReal.ofReal_zero]
      exact zero_le
  have htonelli : (∑' n : ℤ, ∑' k : ℤ, A (n - k) * B k) = (∑' n : ℤ, A n) * (∑' k : ℤ, B k) :=
    ennreal_tsum_conv A B
  have hfin_lhs : (∑' n : ℤ, ENNReal.ofReal (exp (ρ * |(n : ℝ) / N|) *
      ∑' k : ℤ, a (n - k) * b k)) ≤ (∑' n : ℤ, A n) * (∑' k : ℤ, B k) :=
    (tsum_le_tsum hpt).trans htonelli.le
  have htop : (∑' n : ℤ, A n) * (∑' k : ℤ, B k) ≠ ⊤ := ENNReal.mul_ne_top hA_fin hB_fin
  have htoReal := ENNReal.toReal_mono htop hfin_lhs
  rw [ENNReal.toReal_mul, hA_toReal, hB_toReal] at htoReal
  have hle_lhs : perNorm N ρ (fun n => ∑' k : ℤ, a (n - k) * b k) ≤
      (∑' n : ℤ, ENNReal.ofReal (exp (ρ * |(n : ℝ) / N|) * ∑' k : ℤ, a (n - k) * b k)).toReal := by
    unfold perNorm
    by_cases hs : Summable (fun n : ℤ => exp (ρ * |(n : ℝ) / N|) * ∑' k : ℤ, a (n - k) * b k)
    · rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n => mul_nonneg (exp_pos _).le (tsum_nonneg fun k => mul_nonneg (ha_nn _) (hb_nn _))) hs,
        ENNReal.toReal_ofReal (tsum_nonneg fun n =>
          mul_nonneg (exp_pos _).le (tsum_nonneg fun k => mul_nonneg (ha_nn _) (hb_nn _)))]
    · rw [tsum_eq_zero_of_not_summable hs]
      exact ENNReal.toReal_nonneg
  exact hle_lhs.trans htoReal

/-! ### 2. Dilation operator `S(t, u)` in Fourier variables (`sqg.tex` lines 2320–2323) -/

/-- The Fourier-side dilation pushforward `(S_γ f)(ξ) = γ⁻¹ f(ξ / γ)` corresponding to taking
frequency `ξ` to `γ ξ` (`γ = g(u)² / g(t)²`, `sqg.tex` line 2320). -/
def dilateFreq (γ : ℝ) (f : ℝ → ℝ) (ξ : ℝ) : ℝ := γ⁻¹ * f (ξ / γ)

/-- Exact identity `|S_γ f|_ρ = |f|_{ρ γ}` (`sqg.tex` line 2320). -/
theorem lineNorm_dilate_eq {γ ρ : ℝ} (hγ : 0 < γ) (f : ℝ → ℝ) :
    lineNorm ρ (dilateFreq γ f) = lineNorm (ρ * γ) f := by
  unfold lineNorm dilateFreq
  have hrew : (fun ξ : ℝ => exp (ρ * |ξ|) * (γ⁻¹ * f (ξ / γ)) / (2 * π)) =
      fun ξ : ℝ => γ⁻¹ * (exp (ρ * γ * |ξ / γ|) * f (ξ / γ) / (2 * π)) := by
    ext ξ
    have habs : |ξ| = γ * |ξ / γ| := by
      rw [abs_div, abs_of_pos hγ, mul_div_cancel₀ _ hγ.ne']
    rw [habs, ← mul_assoc]
    ring
  rw [hrew, integral_const_mul]
  have hsub : (∫ ξ : ℝ, exp (ρ * γ * |ξ / γ|) * f (ξ / γ) / (2 * π)) =
      γ * ∫ u : ℝ, exp (ρ * γ * |u|) * f u / (2 * π) := by
    have h1 := Measure.integral_comp_mul_left
      (fun u => exp (ρ * γ * |u|) * f u / (2 * π)) γ⁻¹
    simp only [abs_of_pos hγ, inv_inv, smul_eq_mul] at h1
    simpa only [div_eq_inv_mul] using h1
  rw [hsub, ← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul]

/-- Dilation contraction under `ρ₁ γ ≤ ρ₂` (`sqg.tex` line 2322: `|S(t, u) f|_{ρ(t)} ≤ |f|_{ρ(u)}`). -/
theorem lineNorm_dilate_le {γ ρ₁ ρ₂ : ℝ} (hγ : 0 < γ) (hρ : ρ₁ * γ ≤ ρ₂) {f : ℝ → ℝ}
    (hf_nn : ∀ ξ, 0 ≤ f ξ)
    (hf₁ : Integrable (fun ξ => exp (ρ₁ * γ * |ξ|) * f ξ))
    (hf₂ : Integrable (fun ξ => exp (ρ₂ * |ξ|) * f ξ)) :
    lineNorm ρ₁ (dilateFreq γ f) ≤ lineNorm ρ₂ f := by
  rw [lineNorm_dilate_eq hγ]
  exact lineNorm_mono_rho hρ hf_nn hf₁ hf₂

/-! ### 3. Cauchy derivative & exponential high-frequency tail decay (`sqg.tex` l.2337–2341, 2366) -/

/-- Elementary Cauchy inequality: `x^k exp(-α x) ≤ k! / α^k` for `0 < α`, `0 ≤ x`. -/
theorem pow_mul_exp_neg_le {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (k : ℕ) :
    x ^ k * exp (-α * x) ≤ (Nat.factorial k : ℝ) / α ^ k := by
  have h1 := Real.pow_div_factorial_le_exp (α * x) (mul_nonneg hα.le hx) k
  have hmul : (α * x) ^ k / (Nat.factorial k : ℝ) * exp (-(α * x)) ≤ 1 := by
    calc (α * x) ^ k / (Nat.factorial k : ℝ) * exp (-(α * x))
        ≤ exp (α * x) * exp (-(α * x)) := mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = 1 := by rw [← exp_add]; simp
  rw [neg_mul, le_div_iff₀ (pow_pos hα k)]
  have hfac : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hrew : x ^ k * exp (-(α * x)) * α ^ k =
      (Nat.factorial k : ℝ) * ((α * x) ^ k / (Nat.factorial k : ℝ) * exp (-(α * x))) := by
    rw [mul_pow]; field_simp
  rw [hrew]
  exact mul_le_of_le_one_right hfac.le hmul

/-- High-frequency derivative tail bound on the line (`sqg.tex` lines 2337–2341):
using half of the strip width `ρ/2` for `k` horizontal derivatives and the other half on
`|ξ| > Λ` yields `(k! / (ρ/2)^k) exp(-ρ Λ / 2) |f|_ρ`. -/
theorem line_tail_deriv_le {ρ Λ : ℝ} (hρ : 0 < ρ) (_hΛ : 0 ≤ Λ) (k : ℕ) {f : ℝ → ℝ}
    (hf_nn : ∀ ξ, 0 ≤ f ξ)
    (hf_int : Integrable (fun ξ => exp (ρ * |ξ|) * f ξ)) :
    ∫ ξ : ℝ, (if Λ < |ξ| then |ξ| ^ k * f ξ / (2 * π) else 0) ≤
      ((Nat.factorial k : ℝ) / (ρ / 2) ^ k) * exp (-(ρ * Λ / 2)) * lineNorm ρ f := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  set Ck : ℝ := ((Nat.factorial k : ℝ) / (ρ / 2) ^ k) * exp (-(ρ * Λ / 2))
  have hCk_nn : 0 ≤ Ck := by positivity
  have hpt : ∀ ξ : ℝ,
      (if Λ < |ξ| then |ξ| ^ k * f ξ / (2 * π) else 0) ≤
        Ck * (exp (ρ * |ξ|) * f ξ / (2 * π)) := by
    intro ξ
    split_ifs with hξ
    · have h1 : |ξ| ^ k * exp (-(ρ / 2) * |ξ|) ≤ (Nat.factorial k : ℝ) / (ρ / 2) ^ k :=
        pow_mul_exp_neg_le (by positivity) (abs_nonneg ξ) k
      have h2 : exp (-(ρ / 2) * |ξ|) ≤ exp (-(ρ * Λ / 2)) :=
        exp_le_exp.mpr (by nlinarith)
      have h3 : |ξ| ^ k ≤ Ck * exp (ρ * |ξ|) := by
        have hmul := mul_le_mul h1 h2 (exp_pos _).le (by positivity)
        have hcomb : (|ξ| ^ k * exp (-(ρ / 2) * |ξ|)) * exp (-(ρ / 2) * |ξ|) =
            |ξ| ^ k * exp (-(ρ * |ξ|)) := by
          rw [mul_assoc, ← exp_add]; congr 2; ring
        rw [hcomb] at hmul
        have hpos := mul_le_mul_of_nonneg_right hmul (exp_pos (ρ * |ξ|)).le
        have hcancel : |ξ| ^ k * exp (-(ρ * |ξ|)) * exp (ρ * |ξ|) = |ξ| ^ k := by
          rw [mul_assoc, ← exp_add]; simp
        rwa [hcancel] at hpos
      have h4 : |ξ| ^ k * f ξ ≤ Ck * (exp (ρ * |ξ|) * f ξ) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h3 (hf_nn ξ)
      calc |ξ| ^ k * f ξ / (2 * π)
          ≤ Ck * (exp (ρ * |ξ|) * f ξ) / (2 * π) := div_le_div_of_nonneg_right h4 h2π.le
        _ = Ck * (exp (ρ * |ξ|) * f ξ / (2 * π)) := by ring
    · exact mul_nonneg hCk_nn (div_nonneg (mul_nonneg (exp_pos _).le (hf_nn ξ)) h2π.le)
  have hrhs_int : Integrable (fun ξ => Ck * (exp (ρ * |ξ|) * f ξ / (2 * π))) :=
    (hf_int.div_const (2 * π)).const_mul Ck
  have hlhs_int : Integrable (fun ξ => if Λ < |ξ| then |ξ| ^ k * f ξ / (2 * π) else 0) := by
    refine hrhs_int.mono' ?_ (ae_of_all _ fun ξ => ?_)
    · have hf_m : AEStronglyMeasurable f volume := by
        have hdiv : AEStronglyMeasurable (fun ξ => exp (-(ρ * |ξ|)) * (exp (ρ * |ξ|) * f ξ)) volume :=
          (continuous_exp.comp (continuous_const.mul continuous_abs).neg).aestronglyMeasurable.mul
            hf_int.aestronglyMeasurable
        refine hdiv.congr (ae_of_all _ fun ξ => ?_)
        dsimp only; rw [← mul_assoc, ← exp_add]; simp
      have hset : MeasurableSet {ξ : ℝ | Λ < |ξ|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      have hpow_m : AEStronglyMeasurable (fun ξ : ℝ => |ξ| ^ k) volume :=
        (continuous_abs.pow k).aestronglyMeasurable
      have hbody : AEStronglyMeasurable (fun ξ => |ξ| ^ k * f ξ / (2 * π)) volume := by
        simpa only [div_eq_mul_inv, Pi.mul_apply] using (hpow_m.mul hf_m).mul_const (2 * π)⁻¹
      exact (hbody.indicator hset).congr (ae_of_all _ fun ξ => by
        simp [Set.indicator])
    · rw [Real.norm_eq_abs, abs_of_nonneg (by
        split_ifs
        · exact div_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (hf_nn ξ)) h2π.le
        · exact le_rfl)]
      exact hpt ξ
  calc ∫ ξ : ℝ, (if Λ < |ξ| then |ξ| ^ k * f ξ / (2 * π) else 0)
      ≤ ∫ ξ : ℝ, Ck * (exp (ρ * |ξ|) * f ξ / (2 * π)) := integral_mono hlhs_int hrhs_int hpt
    _ = Ck * lineNorm ρ f := integral_const_mul Ck _

/-- High-frequency derivative tail bound on the periodic lattice `ℤ / N` (`sqg.tex` line 2366). -/
theorem per_tail_deriv_le {N ρ Λ : ℝ} (hρ : 0 < ρ) (_hΛ : 0 ≤ Λ) (k : ℕ) {c : ℤ → ℝ}
    (hc_nn : ∀ n, 0 ≤ c n)
    (hc_sum : Summable (fun n : ℤ => exp (ρ * |(n : ℝ) / N|) * c n)) :
    ∑' n : ℤ, (if Λ < |(n : ℝ) / N| then |(n : ℝ) / N| ^ k * c n else 0) ≤
      ((Nat.factorial k : ℝ) / (ρ / 2) ^ k) * exp (-(ρ * Λ / 2)) * perNorm N ρ c := by
  set Ck : ℝ := ((Nat.factorial k : ℝ) / (ρ / 2) ^ k) * exp (-(ρ * Λ / 2))
  have hCk_nn : 0 ≤ Ck := by positivity
  have hpt : ∀ n : ℤ,
      (if Λ < |(n : ℝ) / N| then |(n : ℝ) / N| ^ k * c n else 0) ≤
        Ck * (exp (ρ * |(n : ℝ) / N|) * c n) := by
    intro n
    set x := |(n : ℝ) / N|
    split_ifs with hx
    · have h1 : x ^ k * exp (-(ρ / 2) * x) ≤ (Nat.factorial k : ℝ) / (ρ / 2) ^ k :=
        pow_mul_exp_neg_le (by positivity) (abs_nonneg _) k
      have h2 : exp (-(ρ / 2) * x) ≤ exp (-(ρ * Λ / 2)) := exp_le_exp.mpr (by nlinarith)
      have h3 : x ^ k ≤ Ck * exp (ρ * x) := by
        have hmul := mul_le_mul h1 h2 (exp_pos _).le (by positivity)
        have hcomb : (x ^ k * exp (-(ρ / 2) * x)) * exp (-(ρ / 2) * x) = x ^ k * exp (-(ρ * x)) := by
          rw [mul_assoc, ← exp_add]; congr 2; ring
        rw [hcomb] at hmul
        have hpos := mul_le_mul_of_nonneg_right hmul (exp_pos (ρ * x)).le
        have hcancel : x ^ k * exp (-(ρ * x)) * exp (ρ * x) = x ^ k := by
          rw [mul_assoc, ← exp_add]; simp
        rwa [hcancel] at hpos
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h3 (hc_nn n)
    · exact mul_nonneg hCk_nn (mul_nonneg (exp_pos _).le (hc_nn n))
  have hrhs_sum : Summable (fun n : ℤ => Ck * (exp (ρ * |(n : ℝ) / N|) * c n)) :=
    hc_sum.mul_left Ck
  have hlhs_sum : Summable (fun n : ℤ => if Λ < |(n : ℝ) / N| then |(n : ℝ) / N| ^ k * c n else 0) :=
    Summable.of_nonneg_of_le (fun n => by
      split_ifs
      · exact mul_nonneg (pow_nonneg (abs_nonneg _) _) (hc_nn n)
      · exact le_rfl) hpt hrhs_sum
  calc ∑' n : ℤ, (if Λ < |(n : ℝ) / N| then |(n : ℝ) / N| ^ k * c n else 0)
      ≤ ∑' n : ℤ, Ck * (exp (ρ * |(n : ℝ) / N|) * c n) := hlhs_sum.tsum_le_tsum hpt hrhs_sum
    _ = Ck * perNorm N ρ c := tsum_mul_left

/-! ### 4. Exponential composition & multilinear potential series (`sqg.tex` l.2299–2301, 2331) -/

/-- Quantitative bound and Lipschitz constant for the exponential composition series
`exp(i η Z) = ∑ (i η)^n / n! Z^n` (`sqg.tex` line 2331) with algebra constant `C_alg ≥ 1`:
on the ball `‖Z‖ ≤ R`, the series norm is at most `exp(|η| C_alg R)` and its Lipschitz constant
is at most `|η| C_alg exp(|η| C_alg R)`. -/
theorem exp_composition_series_bound (η C_alg R : ℝ) :
    (∑' n : ℕ, |η| ^ n / (Nat.factorial n : ℝ) * (C_alg * R) ^ n) = exp (|η| * C_alg * R) ∧
    (∑' n : ℕ, |η| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) *
      ((n + 1 : ℝ) * C_alg ^ (n + 1) * R ^ n)) = |η| * C_alg * exp (|η| * C_alg * R) := by
  have h1 : (fun n : ℕ => |η| ^ n / (Nat.factorial n : ℝ) * (C_alg * R) ^ n) =
      fun n : ℕ => (|η| * C_alg * R) ^ n / (Nat.factorial n : ℝ) := by
    ext n; rw [mul_pow, mul_pow]; ring
  have h2 : (fun n : ℕ => |η| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) *
      ((n + 1 : ℝ) * C_alg ^ (n + 1) * R ^ n)) =
      fun n : ℕ => (|η| * C_alg) * ((|η| * C_alg * R) ^ n / (Nat.factorial n : ℝ)) := by
    ext n
    have hfac : (Nat.factorial (n + 1) : ℝ) = (n + 1 : ℝ) * (Nat.factorial n : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    rw [hfac, pow_succ, pow_succ C_alg, mul_pow, mul_pow]
    field_simp
  constructor
  · rw [h1, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  · rw [h2, tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Quantitative bound and Lipschitz constant for the multilinear potential series `(e:slowpotbound)`
(`sqg.tex` lines 2299–2301, 2331): for `0 < Ci`, `0 ≤ M` (`M = 1 + log d`), and
`0 ≤ R ≤ 1 / (2 Ci)`, the series `∑_{n ≥ 1} Ci^{n+1} M R^n` is bounded by `2 Ci² M R` and its
Lipschitz series `∑_{n ≥ 1} n Ci^{n+1} M R^{n-1}` is bounded by `4 Ci² M`. -/
theorem potential_series_bound_and_lip {Ci M R : ℝ} (hCi : 0 < Ci) (hM : 0 ≤ M)
    (hR0 : 0 ≤ R) (hR : Ci * R ≤ 1 / 2) :
    (∑' n : ℕ, Ci ^ (n + 2) * M * R ^ (n + 1)) ≤ 2 * Ci ^ 2 * M * R ∧
    (∑' n : ℕ, ((n + 1 : ℝ) * Ci ^ (n + 2) * M * R ^ n)) ≤ 4 * Ci ^ 2 * M := by
  set x : ℝ := Ci * R
  have hx0 : 0 ≤ x := mul_nonneg hCi.le hR0
  have hx_lt1 : x < 1 := by linarith
  have hgeom : (∑' n : ℕ, x ^ n) = (1 - x)⁻¹ := tsum_geometric_of_lt_one hx0 hx_lt1
  have hgeom_sum : Summable (fun n : ℕ => x ^ n) := summable_geometric_of_lt_one hx0 hx_lt1
  constructor
  · have hrew : (fun n : ℕ => Ci ^ (n + 2) * M * R ^ (n + 1)) =
        fun n : ℕ => (Ci ^ 2 * M * R) * x ^ n := by
      ext n
      dsimp only [x]
      rw [mul_pow, pow_add, pow_succ]
      ring
    rw [hrew, tsum_mul_left, hgeom]
    have hinv : (1 - x)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]
      linarith
    have hpref : 0 ≤ Ci ^ 2 * M * R := by positivity
    calc (Ci ^ 2 * M * R) * (1 - x)⁻¹ ≤ (Ci ^ 2 * M * R) * 2 :=
          mul_le_mul_of_nonneg_left hinv hpref
      _ = 2 * Ci ^ 2 * M * R := by ring
  · -- `∑_{n=0}^∞ (n + 1) x^n = (1 - x)⁻² ≤ 4` via Cauchy product of `∑ x^n` with itself!
    have hrew : (fun n : ℕ => (n + 1 : ℝ) * Ci ^ (n + 2) * M * R ^ n) =
        fun n : ℕ => (Ci ^ 2 * M) * ((n + 1 : ℝ) * x ^ n) := by
      ext n
      dsimp only [x]
      rw [mul_pow, pow_add]
      ring
    rw [hrew, tsum_mul_left]
    have htsum_n1 : (∑' n : ℕ, (n + 1 : ℝ) * x ^ n) = (1 - x)⁻¹ * (1 - x)⁻¹ := by
      have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
        (f := fun n : ℕ => x ^ n) (g := fun n : ℕ => x ^ n)
        (by simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx0 _)] using hgeom_sum)
        (by simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx0 _)] using hgeom_sum)
      rw [hgeom] at hprod
      rw [hprod]
      congr 1; ext n
      have hanti : ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, x ^ kl.1 * x ^ kl.2 =
          (n + 1 : ℝ) * x ^ n := by
        have hconst : ∀ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
            x ^ kl.1 * x ^ kl.2 = x ^ n := by
          intro kl hkl
          rw [← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hkl]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.Nat.card_antidiagonal,
          nsmul_eq_mul]
        push_cast; rfl
      exact hanti.symm
    rw [htsum_n1]
    have hinv : (1 - x)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]
      linarith
    have hsq : (1 - x)⁻¹ * (1 - x)⁻¹ ≤ 4 := by
      have hpos : 0 ≤ (1 - x)⁻¹ := by positivity
      nlinarith
    have hpref : 0 ≤ Ci ^ 2 * M := by positivity
    calc (Ci ^ 2 * M) * ((1 - x)⁻¹ * (1 - x)⁻¹) ≤ (Ci ^ 2 * M) * 4 :=
          mul_le_mul_of_nonneg_left hsq hpref
      _ = 4 * Ci ^ 2 * M := by ring

/-! ### 5. Gevrey-2 Fourier decay optimization (`sqg.tex` lines 2270–2274, 2354) -/

/-- **Gevrey-2 Fourier decay optimization** (`sqg.tex` lines 2270–2274 & 2354–2356):
if `v ≤ A · C^n (n!)² / R^n` for every `n : ℕ` (from `n`-fold integration by parts of a Gevrey-2
function), optimizing at `n = ⌊√(R / C) / e⌋` gives `v ≤ A e² exp(-(2 / e) √(R / C))`. -/
theorem gevrey_fourier_decay {v A C R : ℝ} (hA : 0 ≤ A) (hC : 0 < C) (hR : 0 < R)
    (h : ∀ n : ℕ, v ≤ A * C ^ n * (Nat.factorial n : ℝ) ^ 2 / R ^ n) :
    v ≤ A * exp 2 * exp (-(2 / exp 1) * √(R / C)) := by
  set t : ℝ := √(R / C) / exp 1
  have ht_nn : 0 ≤ t := by positivity
  set n : ℕ := ⌊t⌋₊
  have hn_le : (n : ℝ) ≤ t := Nat.floor_le ht_nn
  have ht_lt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
  have hbase : C * (n : ℝ) ^ 2 / R ≤ exp (-2) := by
    have hsq : (n : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le 2
    have ht2 : t ^ 2 = (R / C) / exp 2 := by
      dsimp only [t]
      rw [div_pow, Real.sq_sqrt (div_nonneg hR.le hC.le), ← exp_natCast_mul]
      norm_num
    rw [ht2] at hsq
    rw [div_le_iff₀ hR]
    calc C * (n : ℝ) ^ 2 ≤ C * ((R / C) / exp 2) := mul_le_mul_of_nonneg_left hsq hC.le
      _ = R / exp 2 := by field_simp
      _ = exp (-2) * R := by rw [exp_neg, div_eq_inv_mul]
  have hfac : (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast Nat.factorial_le_pow n
  have hratio : C ^ n * (Nat.factorial n : ℝ) ^ 2 / R ^ n ≤ exp (-2 * (n : ℝ)) := by
    have h1 : (Nat.factorial n : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2) ^ n := by
      calc (Nat.factorial n : ℝ) ^ 2 ≤ ((n : ℝ) ^ n) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hfac 2
        _ = ((n : ℝ) ^ 2) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
    have h2 : C ^ n * (Nat.factorial n : ℝ) ^ 2 / R ^ n ≤ (C * (n : ℝ) ^ 2 / R) ^ n := by
      rw [div_pow, mul_pow]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (pow_nonneg hC.le n))
        (pow_nonneg hR.le n)
    have h3 : (C * (n : ℝ) ^ 2 / R) ^ n ≤ exp (-2) ^ n :=
      pow_le_pow_left₀ (by positivity) hbase n
    have h4 : exp (-2) ^ n = exp (-2 * (n : ℝ)) := by
      rw [← exp_natCast_mul]; congr 1; ring
    exact (h2.trans h3).trans_eq h4
  have hexp_le : exp (-2 * (n : ℝ)) ≤ exp 2 * exp (-(2 / exp 1) * √(R / C)) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    dsimp only [t] at ht_lt
    have : 2 * (√(R / C) / exp 1) = (2 / exp 1) * √(R / C) := by ring
    linarith
  calc v ≤ A * C ^ n * (Nat.factorial n : ℝ) ^ 2 / R ^ n := h n
    _ = A * (C ^ n * (Nat.factorial n : ℝ) ^ 2 / R ^ n) := by ring
    _ ≤ A * exp (-2 * (n : ℝ)) := mul_le_mul_of_nonneg_left hratio hA
    _ ≤ A * (exp 2 * exp (-(2 / exp 1) * √(R / C))) := mul_le_mul_of_nonneg_left hexp_le hA
    _ = A * exp 2 * exp (-(2 / exp 1) * √(R / C)) := by ring

end SQG.Slow
