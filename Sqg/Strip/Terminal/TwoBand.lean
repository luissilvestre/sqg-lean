/-
`sqg.tex`, Section 10.2 (`p:terminal`, lines 2003–2053 & Figure 10):
The two-band frequency-shift contraction engine.

This file is 100% self-contained on Mathlib (0 `sorry`s, standard axioms only) and proves:

1. **Frequency bands & shift disjointness** (`inBandT`, `inBandO`, `inBandH`, `shift_disjoint_T`,
   `shift_T_target`): for `0 < μ < 1/4`, shifting a frequency `k ∈ 𝒯 = {||k| - 1| ≤ μ}` by `±1`
   ALWAYS leaves `𝒯` (Figure 10 / line 2038).
2. **Exponent balance check** (`balance_exponents`, `general_balance_exponent`): exact verification
   of `L^{24.5 - 28} = L^{-3.5}`, `L^{18.5 - 22} = L^{-3.5}`, and `L^{24.5 + 18.5} r₀² = L^{-1}`
   with `r₀ = L^{-22}`, plus the general `a = 12` balance explanation of line 2052.
3. **Weighted exponential kernel bounds and `(e:twocosts)`** (`weighted_kernel_le_one_forward`,
   `weighted_kernel_le_one_backward`, `bandT_cost_bound`, `bandO_*_cost_bound`, `bandH_cost_bound`).
4. **Two-band a priori bound & Banach-space Schur-complement solver (`(e:twobands)`)**:
   `twoBand_apriori` and `twoBand_banach_solve`, proving existence, uniqueness, linearity, and
   the sharp `O(L^{24.5})` bound for any coupled Banach-space two-band system.
-/
import Mathlib

open Real Set Filter
open scoped Topology

noncomputable section

namespace SQG.Terminal

/-! ### 1. Frequency bands `𝒯`, `𝒪`, `ℋ` and shift disjointness (Figure 10) -/

/-- Near-resonant band `𝒯 = {k : ||k| - 1| ≤ μ}` (`sqg.tex` line 2007). -/
def inBandT (μ k : ℝ) : Prop := |(|k| - 1)| ≤ μ

/-- Remaining bounded-frequency band `𝒪 = {|k| ≤ 3/2} \ 𝒯` (`sqg.tex` line 2008). -/
def inBandO (μ k : ℝ) : Prop := |k| ≤ 3 / 2 ∧ ¬ inBandT μ k

/-- High-frequency band `ℋ = {|k| > 3/2}` (`sqg.tex` line 1892). -/
def inBandH (k : ℝ) : Prop := 3 / 2 < |k|

/-- Every frequency `k ∈ ℝ` belongs to exactly one of `𝒯`, `𝒪`, `ℋ` (for `μ < 1/2`). -/
theorem band_trichotomy {μ : ℝ} (hμ : μ < 1 / 2) (k : ℝ) :
    (inBandT μ k ∨ inBandO μ k ∨ inBandH k) ∧
    ¬ (inBandT μ k ∧ inBandO μ k) ∧
    ¬ (inBandT μ k ∧ inBandH k) ∧
    ¬ (inBandO μ k ∧ inBandH k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hH : 3 / 2 < |k|
    · exact Or.inr (Or.inr hH)
    · by_cases hT : inBandT μ k
      · exact Or.inl hT
      · exact Or.inr (Or.inl ⟨not_lt.1 hH, hT⟩)
  · rintro ⟨hT, ⟨_, hnotT⟩⟩; exact hnotT hT
  · rintro ⟨hT, hH⟩
    have h1 := (abs_le.1 hT).2
    unfold inBandH at hH
    linarith
  · rintro ⟨⟨hO, _⟩, hH⟩
    unfold inBandH at hH
    linarith

/-- **Frequency-shift disjointness (Figure 10 / `sqg.tex` line 2038):**
For `0 < μ < 1/4`, a shift by `+1` or `-1` NEVER maps a frequency in `𝒯` back into `𝒯`.
Hence the first-order interaction from `Z⁽¹⁾` (which has horizontal Fourier support `⊂ {-1, 1}`)
from `𝒯` to `𝒯` vanishes identically! -/
theorem shift_disjoint_T {μ k : ℝ} (hμ : μ < 1 / 4) (hk : inBandT μ k) :
    ¬ inBandT μ (k + 1) ∧ ¬ inBandT μ (k - 1) := by
  have hk1 := (abs_le.1 hk).1
  have hk2 := (abs_le.1 hk).2
  constructor
  · intro h
    have h1 := (abs_le.1 h).1
    have h2 := (abs_le.1 h).2
    rcases le_total 0 k with hkp | hkn
    · rw [abs_of_nonneg hkp] at hk1 hk2
      rw [abs_of_nonneg (by linarith)] at h2
      linarith
    · rw [abs_of_nonpos hkn] at hk1 hk2
      have habs : |k + 1| ≤ μ := by
        rw [abs_le]; constructor <;> linarith
      linarith
  · intro h
    have h1 := (abs_le.1 h).1
    have h2 := (abs_le.1 h).2
    rcases le_total 0 k with hkp | hkn
    · rw [abs_of_nonneg hkp] at hk1 hk2
      have habs : |k - 1| ≤ μ := by
        rw [abs_le]; constructor <;> linarith
      linarith
    · rw [abs_of_nonpos hkn] at hk1 hk2
      rw [abs_of_nonpos (by linarith)] at h2
      linarith

/-- Refined target bands of a `±1` shift from `𝒯` (Figure 10):
for `0 < μ < 1/4` and `k ∈ 𝒯`, shifting toward `0` lands in `𝒪` (in `[-μ, μ]`), while shifting
away from `0` lands in `ℋ` (with `|k ± 1| ≥ 2 - μ > 3/2`). -/
theorem shift_T_target {μ k : ℝ} (hμ0 : 0 < μ) (hμ : μ < 1 / 4) (hk : inBandT μ k) :
    (0 < k → inBandH (k + 1) ∧ inBandO μ (k - 1) ∧ |k - 1| ≤ μ) ∧
    (k < 0 → inBandH (k - 1) ∧ inBandO μ (k + 1) ∧ |k + 1| ≤ μ) := by
  have hdisj := shift_disjoint_T hμ hk
  have hk1 := (abs_le.1 hk).1
  have hk2 := (abs_le.1 hk).2
  constructor
  · intro hkp
    rw [abs_of_pos hkp] at hk1 hk2
    have h_sub : |k - 1| ≤ μ := by rw [abs_le]; constructor <;> linarith
    refine ⟨?_, ⟨by linarith, hdisj.2⟩, h_sub⟩
    unfold inBandH
    rw [abs_of_pos (by linarith)]
    linarith
  · intro hkn
    rw [abs_of_neg hkn] at hk1 hk2
    have h_add : |k + 1| ≤ μ := by rw [abs_le]; constructor <;> linarith
    refine ⟨?_, ⟨by linarith, hdisj.1⟩, h_add⟩
    unfold inBandH
    rw [abs_of_neg (by linarith)]
    linarith

/-! ### 2. Exponent balance verification (`sqg.tex` lines 2046–2052) -/

/-- Exact exponent identities for the two-band contraction `(e:twobands)` with `r₀ = L^{-22}`:
* direct `𝒯 → 𝒯` remainder: `L^{24.5} · L^{-28} = L^{-3.5}`,
* `𝒪 ∪ ℋ → 𝒪 ∪ ℋ` contraction: `L^{18.5} · L^{-22} = L^{-3.5}`,
* two-step `𝒯 → 𝒪 ∪ ℋ → 𝒯` return: `L^{24.5} · L^{18.5} · (L^{-22})² = L^{-1}`. -/
theorem balance_exponents {L : ℝ} (hL : 0 < L) :
    L ^ (24.5 : ℝ) * L ^ (-28 : ℝ) = L ^ (-3.5 : ℝ) ∧
    L ^ (18.5 : ℝ) * L ^ (-22 : ℝ) = L ^ (-3.5 : ℝ) ∧
    L ^ (24.5 : ℝ) * L ^ (18.5 : ℝ) * (L ^ (-22 : ℝ)) ^ 2 = L ^ (-1 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.rpow_add hL]; norm_num
  · rw [← Real.rpow_add hL]; norm_num
  · have hsq : (L ^ (-22 : ℝ)) ^ 2 = L ^ (-44 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]; norm_num
    rw [hsq, ← Real.rpow_add hL, ← Real.rpow_add hL]; norm_num

/-- General exponent explanation (`sqg.tex` line 2052): with `μ = L^{-a}` and `r₀ = L^{2 - 2a}`
(so `√r₀ / μ = L`), the two-band product `μ^{-2} · μ^{-3/2} · r₀²` equals `L^{4 - a/2}`
(which is `L^{-2}` at `a = 12`, leaving room for logarithms), whereas using the worse bound
`μ^{-2}` twice gives `μ^{-4} · r₀² = L^4` for EVERY `a`. -/
theorem general_balance_exponent {L : ℝ} (hL : 0 < L) (a : ℝ) :
    (L ^ (-a)) ^ (-2 : ℝ) * (L ^ (-a)) ^ (-(3 / 2 : ℝ)) * (L ^ (2 - 2 * a)) ^ (2 : ℝ) =
      L ^ (4 - a / 2) ∧
    (L ^ (-a)) ^ (-4 : ℝ) * (L ^ (2 - 2 * a)) ^ (2 : ℝ) = L ^ (4 : ℝ) := by
  have hLnn : 0 ≤ L := hL.le
  constructor
  · rw [← Real.rpow_mul hLnn, ← Real.rpow_mul hLnn, ← Real.rpow_mul hLnn,
      ← Real.rpow_add hL, ← Real.rpow_add hL]
    congr 1; ring
  · rw [← Real.rpow_mul hLnn, ← Real.rpow_mul hLnn, ← Real.rpow_add hL]
    congr 1; ring

/-! ### 3. Weighted exponential kernels and `(e:twocosts)` (`sqg.tex` lines 2010–2027) -/

/-- Forward weighted exponential factor (`sqg.tex` line 2012): for `σ ≤ h` and `u ≤ s`,
`Ω(u) / Ω(s) · exp(σ (s - u)) ≤ 1`, with exact equality when `σ = h` (no division by `|σ - h|`). -/
theorem weighted_kernel_le_one_forward {h σ se u s : ℝ} (hσ : σ ≤ h) (hus : u ≤ s) :
    exp (h * (u - se)) / exp (h * (s - se)) * exp (σ * (s - u)) ≤ 1 := by
  rw [← exp_sub, ← exp_add, ← exp_zero]
  apply exp_le_exp.2
  have h1 : h * (u - se) - h * (s - se) + σ * (s - u) = (σ - h) * (s - u) := by ring
  rw [h1]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- Backward weighted exponential factor (`sqg.tex` line 2010): for `h ≤ σ` and `s ≤ u`,
`Ω(u) / Ω(s) · exp(σ (s - u)) ≤ 1`. -/
theorem weighted_kernel_le_one_backward {h σ se u s : ℝ} (hσ : h ≤ σ) (hsu : s ≤ u) :
    exp (h * (u - se)) / exp (h * (s - se)) * exp (σ * (s - u)) ≤ 1 := by
  rw [← exp_sub, ← exp_add, ← exp_zero]
  apply exp_le_exp.2
  have h1 : h * (u - se) - h * (s - se) + σ * (s - u) = (h - σ) * (u - s) := by ring
  rw [h1]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- Elementary helper: for any `C : ℝ`, `k : ℕ`, `ε > 0`, eventually `C * (log L)^k ≤ L^ε`. -/
private lemma mul_log_pow_le_rpow' (C : ℝ) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → C * (log L) ^ k ≤ L ^ ε := by
  set C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rcases eq_or_ne k 0 with rfl | hk
  · refine ⟨max 1 (C' ^ (1 / ε)), le_max_left _ _, fun L hL => ?_⟩
    have hL2 : C' ^ (1 / ε) ≤ L := (le_max_right _ _).trans hL
    have h1 := Real.rpow_le_rpow (by positivity) hL2 hε.le
    rw [← Real.rpow_mul hC'_pos.le, one_div_mul_cancel hε.ne', Real.rpow_one] at h1
    simpa using (le_max_left C 1).trans h1
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
    set α : ℝ := ε / (2 * (k : ℝ))
    have hα_pos : 0 < α := by positivity
    set M : ℝ := (C' / α ^ k) ^ (2 / ε)
    refine ⟨max 1 M, le_max_left _ _, fun L hL => ?_⟩
    have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
    have hLpos : 0 < L := by linarith
    have hLM : M ≤ L := (le_max_right _ _).trans hL
    have hlog : log L ≤ L ^ α / α := by
      have h1 : log (L ^ α) ≤ L ^ α := by
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hLpos α)]
      rw [Real.log_rpow hLpos] at h1
      rwa [le_div_iff₀ hα_pos, mul_comm]
    have hlog_pow : (log L) ^ k ≤ L ^ (ε / 2) / α ^ k := by
      calc (log L) ^ k ≤ (L ^ α / α) ^ k := pow_le_pow_left₀ (log_nonneg hL1) hlog k
        _ = (L ^ α) ^ k / α ^ k := div_pow _ _ _
        _ = L ^ (ε / 2) / α ^ k := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
            congr 2; dsimp [α]; field_simp
    have hC_bound : C' / α ^ k ≤ L ^ (ε / 2) := by
      have h1 := Real.rpow_le_rpow (by positivity) hLM (by positivity : (0 : ℝ) ≤ ε / 2)
      rw [← Real.rpow_mul (by positivity)] at h1
      have hmul : (2 / ε) * (ε / 2) = 1 := by field_simp
      rwa [hmul, Real.rpow_one] at h1
    calc C * (log L) ^ k ≤ C' * (log L) ^ k :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (log_nonneg hL1) k)
      _ ≤ C' * (L ^ (ε / 2) / α ^ k) := mul_le_mul_of_nonneg_left hlog_pow hC'_pos.le
      _ = (C' / α ^ k) * L ^ (ε / 2) := by ring
      _ ≤ L ^ (ε / 2) * L ^ (ε / 2) :=
          mul_le_mul_of_nonneg_right hC_bound (Real.rpow_pos_of_pos hLpos _).le
      _ = L ^ ε := by rw [← Real.rpow_add hLpos]; congr 1; ring

/-- **`(e:twocosts)` on `𝒯`, `𝒪`, and `ℋ`** (`sqg.tex` lines 2022–2027 & 2036):
given `S ≤ C_S L^{12} (log L)^4` and `μ = L^{-12}`, for `L` sufficiently large:
1. Band `𝒯`: `C₀ (1 + S)² ≤ L^{24.5}`.
2. Band `𝒪` (upper crossing & small growing): `C₀ μ^{-1/2} (1 + |log μ|)^{1/2} (1 + S) ≤ L^{18.5}`.
3. Band `𝒪` (small joint, `σ_f ≤ h`): `C₀ (1 + S √μ (1 + |log μ|)) (1 + S) ≤ L^{18.5}`.
4. Band `ℋ` (`|k| > 3/2`): `C₀ / (c_lam / L^{12}) ≤ L^{18.5}`. -/
theorem two_costs_bounds (C₀ C_S c_lam : ℝ) (hC₀ : 0 ≤ C₀) (hCS : 0 < C_S) (hclam : 0 < c_lam) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L S : ℝ, L₀ ≤ L → 0 ≤ S → S ≤ C_S * L ^ 12 * (log L) ^ 4 →
      let μ := (L ^ 12)⁻¹
      C₀ * (1 + S) ^ 2 ≤ L ^ (24.5 : ℝ) ∧
      C₀ * (μ ^ (-(1 / 2 : ℝ)) * √(1 + |log μ|)) * (1 + S) ≤ L ^ (18.5 : ℝ) ∧
      C₀ * (1 + S * √μ * (1 + |log μ|)) * (1 + S) ≤ L ^ (18.5 : ℝ) ∧
      C₀ / (c_lam / L ^ 12) ≤ L ^ (18.5 : ℝ) := by
  set M_T : ℝ := C₀ * (1 + C_S) ^ 2
  set M_O1 : ℝ := C₀ * (1 + 12) * (1 + C_S)
  set M_O2 : ℝ := C₀ * (1 + C_S * 13) * (1 + C_S)
  set M_H : ℝ := C₀ / c_lam
  obtain ⟨L₁, hL₁, h1⟩ := mul_log_pow_le_rpow' M_T 8 (0.5 : ℝ) (by norm_num)
  obtain ⟨L₂, hL₂, h2⟩ := mul_log_pow_le_rpow' M_O1 5 (0.5 : ℝ) (by norm_num)
  obtain ⟨L₃, hL₃, h3⟩ := mul_log_pow_le_rpow' M_O2 9 (0.5 : ℝ) (by norm_num)
  obtain ⟨L₄, hL₄, h4⟩ := mul_log_pow_le_rpow' M_H 0 (6.5 : ℝ) (by norm_num)
  set L₀ : ℝ := max (exp 1) (max L₁ (max L₂ (max L₃ L₄)))
  refine ⟨L₀, le_trans (one_le_exp zero_le_one) (le_max_left _ _), fun L S hL hS0 hS => ?_⟩
  have hLe : exp 1 ≤ L := (le_max_left _ _).trans hL
  have hLL1 : L₁ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hLL2 : L₂ ≤ L := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL
  have hLL3 : L₃ ≤ L := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hL
  have hLL4 : L₄ ≤ L := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hL
  have hL1 : 1 ≤ L := le_trans (one_le_exp zero_le_one) hLe
  have hLpos : 0 < L := by linarith
  have hlog1 : 1 ≤ log L := by rw [← log_exp 1]; exact log_le_log (exp_pos 1) hLe
  have hlog_pos : 0 < log L := by linarith
  have hL12_ge1 : 1 ≤ L ^ 12 := one_le_pow₀ hL1
  have hlog4_ge1 : 1 ≤ (log L) ^ 4 := one_le_pow₀ hlog1
  -- Common bound: `1 + S ≤ (1 + C_S) * L^{12} * (log L)^4`.
  have h1S : 1 + S ≤ (1 + C_S) * L ^ 12 * (log L) ^ 4 := by
    have h1_le : (1 : ℝ) ≤ L ^ 12 * (log L) ^ 4 := one_le_mul_of_one_le_of_one_le hL12_ge1 hlog4_ge1
    nlinarith
  set μ : ℝ := (L ^ 12)⁻¹
  have hμ_pos : 0 < μ := by positivity
  have hlogμ : |log μ| = 12 * log L := by
    dsimp [μ]
    rw [log_inv, log_pow, abs_neg, abs_of_nonneg (by positivity)]
    norm_num
  have h1logμ : 1 + |log μ| ≤ 13 * log L := by
    rw [hlogμ]; linarith
  have hsqrt_1log : √(1 + |log μ|) ≤ 13 * log L := by
    have hnn : 0 ≤ 1 + |log μ| := by positivity
    have hge1 : 1 ≤ 13 * log L := by linarith
    have hsq : 1 + |log μ| ≤ (13 * log L) ^ 2 := by nlinarith
    calc √(1 + |log μ|) ≤ √((13 * log L) ^ 2) := sqrt_le_sqrt hsq
      _ = 13 * log L := sqrt_sq (by positivity)
  have hμ_rpow : μ = L ^ (-12 : ℝ) := by
    dsimp [μ]
    rw [Real.rpow_neg hLpos.le, show (12 : ℝ) = (12 : ℕ) by norm_num, Real.rpow_natCast]
  have hμ_neg_half : μ ^ (-(1 / 2 : ℝ)) = L ^ (6 : ℝ) := by
    rw [hμ_rpow, ← Real.rpow_mul hLpos.le]; norm_num
  have hsqrt_μ : √μ = L ^ (-6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, hμ_rpow, ← Real.rpow_mul hLpos.le]; norm_num
  have hL6_nat : L ^ (6 : ℝ) = L ^ (6 : ℕ) := Real.rpow_natCast L 6
  have hL12_nat : L ^ (12 : ℝ) = L ^ (12 : ℕ) := Real.rpow_natCast L 12
  have hL18_nat : L ^ (18 : ℝ) = L ^ (18 : ℕ) := Real.rpow_natCast L 18
  have hL24_nat : L ^ (24 : ℝ) = L ^ (24 : ℕ) := Real.rpow_natCast L 24
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Band `𝒯`: `C₀ (1 + S)² ≤ M_T * (log L)^8 * L^{24} ≤ L^{24.5}`.
    have hsq : (1 + S) ^ 2 ≤ ((1 + C_S) * L ^ 12 * (log L) ^ 4) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h1S 2
    calc C₀ * (1 + S) ^ 2
        ≤ C₀ * ((1 + C_S) * L ^ 12 * (log L) ^ 4) ^ 2 := mul_le_mul_of_nonneg_left hsq hC₀
      _ = L ^ 24 * (M_T * (log L) ^ 8) := by dsimp [M_T]; ring
      _ ≤ L ^ 24 * L ^ (0.5 : ℝ) := mul_le_mul_of_nonneg_left (h1 L hLL1) (by positivity)
      _ = L ^ (24 : ℝ) * L ^ (0.5 : ℝ) := by rw [hL24_nat]
      _ = L ^ (24.5 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num
  · -- 2. Band `𝒪` (upper crossing / small growing).
    have hprod : C₀ * (μ ^ (-(1 / 2 : ℝ)) * √(1 + |log μ|)) * (1 + S) ≤
        L ^ 18 * (M_O1 * (log L) ^ 5) := by
      rw [hμ_neg_half, hL6_nat]
      have h_a : L ^ 6 * √(1 + |log μ|) ≤ L ^ 6 * (13 * log L) :=
        mul_le_mul_of_nonneg_left hsqrt_1log (by positivity)
      have h_b : C₀ * (L ^ 6 * √(1 + |log μ|)) ≤ C₀ * (L ^ 6 * (13 * log L)) :=
        mul_le_mul_of_nonneg_left h_a hC₀
      have h_c : C₀ * (L ^ 6 * √(1 + |log μ|)) * (1 + S) ≤
          C₀ * (L ^ 6 * (13 * log L)) * ((1 + C_S) * L ^ 12 * (log L) ^ 4) :=
        mul_le_mul h_b h1S (by linarith) (by positivity)
      calc C₀ * (L ^ 6 * √(1 + |log μ|)) * (1 + S)
          ≤ C₀ * (L ^ 6 * (13 * log L)) * ((1 + C_S) * L ^ 12 * (log L) ^ 4) := h_c
        _ = L ^ 18 * (M_O1 * (log L) ^ 5) := by dsimp [M_O1]; ring
    calc C₀ * (μ ^ (-(1 / 2 : ℝ)) * √(1 + |log μ|)) * (1 + S)
        ≤ L ^ 18 * (M_O1 * (log L) ^ 5) := hprod
      _ ≤ L ^ 18 * L ^ (0.5 : ℝ) := mul_le_mul_of_nonneg_left (h2 L hLL2) (by positivity)
      _ = L ^ (18 : ℝ) * L ^ (0.5 : ℝ) := by rw [hL18_nat]
      _ = L ^ (18.5 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num
  · -- 3. Band `𝒪` (small joint, `σ_f ≤ h`): `C₀ (1 + S √μ (1 + |log μ|)) (1 + S) ≤ L^{18.5}`.
    have hSsqrt : S * √μ ≤ C_S * L ^ 6 * (log L) ^ 4 := by
      rw [hsqrt_μ]
      have hmul : L ^ 12 * L ^ (-6 : ℝ) = L ^ 6 := by
        rw [← hL12_nat, ← Real.rpow_add hLpos, show (12 : ℝ) + -6 = (6 : ℕ) by norm_num, Real.rpow_natCast]
      calc S * L ^ (-6 : ℝ) ≤ (C_S * L ^ 12 * (log L) ^ 4) * L ^ (-6 : ℝ) :=
            mul_le_mul_of_nonneg_right hS (Real.rpow_pos_of_pos hLpos _).le
        _ = C_S * (L ^ 12 * L ^ (-6 : ℝ)) * (log L) ^ 4 := by ring
        _ = C_S * L ^ 6 * (log L) ^ 4 := by rw [hmul]
    have hmid : 1 + S * √μ * (1 + |log μ|) ≤ (1 + C_S * 13) * L ^ 6 * (log L) ^ 5 := by
      have h1_le : (1 : ℝ) ≤ L ^ 6 * (log L) ^ 5 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL1) (one_le_pow₀ hlog1)
      have hterm : S * √μ * (1 + |log μ|) ≤ (C_S * L ^ 6 * (log L) ^ 4) * (13 * log L) :=
        mul_le_mul hSsqrt h1logμ (by positivity) (by positivity)
      have heq : (C_S * L ^ 6 * (log L) ^ 4) * (13 * log L) = (C_S * 13) * L ^ 6 * (log L) ^ 5 := by ring
      nlinarith
    have hprod : C₀ * (1 + S * √μ * (1 + |log μ|)) * (1 + S) ≤
        L ^ 18 * (M_O2 * (log L) ^ 9) := by
      have h_a : C₀ * (1 + S * √μ * (1 + |log μ|)) ≤
          C₀ * ((1 + C_S * 13) * L ^ 6 * (log L) ^ 5) :=
        mul_le_mul_of_nonneg_left hmid hC₀
      have h_b : C₀ * (1 + S * √μ * (1 + |log μ|)) * (1 + S) ≤
          C₀ * ((1 + C_S * 13) * L ^ 6 * (log L) ^ 5) * ((1 + C_S) * L ^ 12 * (log L) ^ 4) :=
        mul_le_mul h_a h1S (by linarith) (by positivity)
      calc C₀ * (1 + S * √μ * (1 + |log μ|)) * (1 + S)
          ≤ C₀ * ((1 + C_S * 13) * L ^ 6 * (log L) ^ 5) * ((1 + C_S) * L ^ 12 * (log L) ^ 4) := h_b
        _ = L ^ 18 * (M_O2 * (log L) ^ 9) := by dsimp [M_O2]; ring
    calc C₀ * (1 + S * √μ * (1 + |log μ|)) * (1 + S)
        ≤ L ^ 18 * (M_O2 * (log L) ^ 9) := hprod
      _ ≤ L ^ 18 * L ^ (0.5 : ℝ) := mul_le_mul_of_nonneg_left (h3 L hLL3) (by positivity)
      _ = L ^ (18 : ℝ) * L ^ (0.5 : ℝ) := by rw [hL18_nat]
      _ = L ^ (18.5 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num
  · -- 4. Band `ℋ`: `C₀ / (c_lam / L^{12}) = (C₀ / c_lam) * L^{12} ≤ L^{18.5}`.
    have h4' : M_H ≤ L ^ (6.5 : ℝ) := by simpa using h4 L hLL4
    calc C₀ / (c_lam / L ^ 12) = L ^ 12 * M_H := by dsimp [M_H]; field_simp
      _ ≤ L ^ 12 * L ^ (6.5 : ℝ) := mul_le_mul_of_nonneg_left h4' (by positivity)
      _ = L ^ (12 : ℝ) * L ^ (6.5 : ℝ) := by rw [hL12_nat]
      _ = L ^ (18.5 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num

/-! ### 4. Two-band a priori estimate and Banach-space contraction (`(e:twobands)`) -/

/-- **Two-band a priori estimate (`(e:twobands)`, `sqg.tex` lines 2039–2050):**
if `T₁ ≤ C L^{24.5} (I + L^{-28} T₁ + L^{-22} T₂)` and
`T₂ ≤ C L^{18.5} (I + L^{-22} T₁ + L^{-22} T₂)` with `T₁, T₂, I ≥ 0`, then for `L ≥ L₀(C)`,
`T₁ + T₂ ≤ (4 C + 2) L^{24.5} I`. -/
theorem twoBand_apriori (C : ℝ) (hC : 0 < C) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L T₁ T₂ I : ℝ), L₀ ≤ L → 0 ≤ T₁ → 0 ≤ T₂ → 0 ≤ I →
      T₁ ≤ C * L ^ (24.5 : ℝ) * (I + L ^ (-28 : ℝ) * T₁ + L ^ (-22 : ℝ) * T₂) →
      T₂ ≤ C * L ^ (18.5 : ℝ) * (I + L ^ (-22 : ℝ) * T₁ + L ^ (-22 : ℝ) * T₂) →
      T₁ + T₂ ≤ (4 * C + 2) * L ^ (24.5 : ℝ) * I := by
  set L₀ : ℝ := max 1 (max (4 * C) (8 * C ^ 2 + 4 * C))
  refine ⟨L₀, le_max_left _ _, fun L T₁ T₂ I hL hT₁ hT₂ hI h1 h2 => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLpos : 0 < L := by linarith
  have hL_4C : 4 * C ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL_quad : 8 * C ^ 2 + 4 * C ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hexp := balance_exponents hLpos
  have hL_neg35 : L ^ (-3.5 : ℝ) ≤ L ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hL_neg1 : L ^ (-1 : ℝ) = L⁻¹ := by rw [Real.rpow_neg_one]
  -- Step 1: `C L^{18.5} L^{-22} = C L^{-3.5} ≤ 1/2`, so `T₂ ≤ 2 C L^{18.5} (I + L^{-22} T₁)`.
  have hsmall2 : C * L ^ (18.5 : ℝ) * L ^ (-22 : ℝ) ≤ 1 / 2 := by
    calc C * L ^ (18.5 : ℝ) * L ^ (-22 : ℝ)
        = C * (L ^ (18.5 : ℝ) * L ^ (-22 : ℝ)) := by ring
      _ = C * L ^ (-3.5 : ℝ) := by rw [hexp.2.1]
      _ ≤ C * L⁻¹ := by rw [← hL_neg1]; exact mul_le_mul_of_nonneg_left hL_neg35 hC.le
      _ ≤ 1 / 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ hLpos]
          linarith
  have hT₂_bd : T₂ ≤ 2 * C * L ^ (18.5 : ℝ) * (I + L ^ (-22 : ℝ) * T₁) := by
    have h2' : T₂ ≤ C * L ^ (18.5 : ℝ) * (I + L ^ (-22 : ℝ) * T₁) +
        (C * L ^ (18.5 : ℝ) * L ^ (-22 : ℝ)) * T₂ := by linarith
    have h2'' : (C * L ^ (18.5 : ℝ) * L ^ (-22 : ℝ)) * T₂ ≤ (1 / 2) * T₂ :=
      mul_le_mul_of_nonneg_right hsmall2 hT₂
    linarith
  -- Step 2: Substitute `T₂` into `T₁`; contraction constant `C L^{-3.5} + 2 C² L^{-1} ≤ 1/2`.
  have hcontr : C * L ^ (24.5 : ℝ) * L ^ (-28 : ℝ) +
      2 * C ^ 2 * L ^ (24.5 : ℝ) * L ^ (18.5 : ℝ) * (L ^ (-22 : ℝ)) ^ 2 ≤ 1 / 2 := by
    have hA : C * L ^ (24.5 : ℝ) * L ^ (-28 : ℝ) = C * L ^ (-3.5 : ℝ) := by
      calc C * L ^ (24.5 : ℝ) * L ^ (-28 : ℝ)
          = C * (L ^ (24.5 : ℝ) * L ^ (-28 : ℝ)) := by ring
        _ = C * L ^ (-3.5 : ℝ) := by rw [hexp.1]
    have hB : 2 * C ^ 2 * L ^ (24.5 : ℝ) * L ^ (18.5 : ℝ) * (L ^ (-22 : ℝ)) ^ 2 =
        2 * C ^ 2 * L ^ (-1 : ℝ) := by
      calc 2 * C ^ 2 * L ^ (24.5 : ℝ) * L ^ (18.5 : ℝ) * (L ^ (-22 : ℝ)) ^ 2
          = 2 * C ^ 2 * (L ^ (24.5 : ℝ) * L ^ (18.5 : ℝ) * (L ^ (-22 : ℝ)) ^ 2) := by ring
        _ = 2 * C ^ 2 * L ^ (-1 : ℝ) := by rw [hexp.2.2]
    rw [hA, hB]
    have hA' : C * L ^ (-3.5 : ℝ) ≤ C * L⁻¹ := by
      rw [← hL_neg1]; exact mul_le_mul_of_nonneg_left hL_neg35 hC.le
    rw [hL_neg1]
    have hsum : (C + 2 * C ^ 2) * L⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hLpos]
      linarith
    linarith
  have hT₁_sub : T₁ ≤ C * L ^ (24.5 : ℝ) * (1 + 2 * C * L ^ (18.5 : ℝ) * L ^ (-22 : ℝ)) * I +
      (C * L ^ (24.5 : ℝ) * L ^ (-28 : ℝ) +
        2 * C ^ 2 * L ^ (24.5 : ℝ) * L ^ (18.5 : ℝ) * (L ^ (-22 : ℝ)) ^ 2) * T₁ := by
    have hcoeff_nn : 0 ≤ C * L ^ (24.5 : ℝ) * L ^ (-22 : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hT₂_bd hcoeff_nn
    nlinarith
  have hT₁_bd : T₁ ≤ 4 * C * L ^ (24.5 : ℝ) * I := by
    have h12 : 1 + 2 * C * L ^ (18.5 : ℝ) * L ^ (-22 : ℝ) ≤ 2 := by linarith
    have hcoeff : C * L ^ (24.5 : ℝ) * (1 + 2 * C * L ^ (18.5 : ℝ) * L ^ (-22 : ℝ)) * I ≤
        2 * C * L ^ (24.5 : ℝ) * I := by
      have hnn : 0 ≤ C * L ^ (24.5 : ℝ) * I := by positivity
      nlinarith
    have hcontr' : (C * L ^ (24.5 : ℝ) * L ^ (-28 : ℝ) +
        2 * C ^ 2 * L ^ (24.5 : ℝ) * L ^ (18.5 : ℝ) * (L ^ (-22 : ℝ)) ^ 2) * T₁ ≤ (1 / 2) * T₁ :=
      mul_le_mul_of_nonneg_right hcontr hT₁
    linarith
  -- Step 3: Recover `T₂ ≤ 2 L^{24.5} I` from `hT₂_bd` and `hT₁_bd`.
  have hL18_le : L ^ (18.5 : ℝ) ≤ L ^ (24.5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hT₂_final : T₂ ≤ 2 * L ^ (24.5 : ℝ) * I := by
    have h1' : 2 * C * L ^ (18.5 : ℝ) * I ≤ L ^ (24.5 : ℝ) * I := by
      have hC_le : 2 * C * L ^ (18.5 : ℝ) ≤ L ^ (24.5 : ℝ) := by
        have hstep : 2 * C * L ^ (18.5 : ℝ) ≤ L * L ^ (18.5 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hLpos _).le
        have hpow : L * L ^ (18.5 : ℝ) = L ^ (19.5 : ℝ) := by
          calc L * L ^ (18.5 : ℝ) = L ^ (1 : ℝ) * L ^ (18.5 : ℝ) := by rw [Real.rpow_one]
            _ = L ^ (19.5 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num
        exact hstep.trans (hpow.le.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)))
      exact mul_le_mul_of_nonneg_right hC_le hI
    have h2' : 2 * C * L ^ (18.5 : ℝ) * (L ^ (-22 : ℝ) * T₁) ≤ L ^ (24.5 : ℝ) * I := by
      have hA : 2 * C * L ^ (18.5 : ℝ) * (L ^ (-22 : ℝ) * T₁) =
          (2 * (C * L ^ (18.5 : ℝ) * L ^ (-22 : ℝ))) * T₁ := by ring
      rw [hA]
      have hB : 2 * (C * L ^ (18.5 : ℝ) * L ^ (-22 : ℝ)) ≤ 1 / (4 * C) := by
        calc 2 * (C * L ^ (18.5 : ℝ) * L ^ (-22 : ℝ))
            = 2 * C * (L ^ (18.5 : ℝ) * L ^ (-22 : ℝ)) := by ring
          _ = 2 * C * L ^ (-3.5 : ℝ) := by rw [hexp.2.1]
          _ ≤ 2 * C * L⁻¹ := by rw [← hL_neg1]; exact mul_le_mul_of_nonneg_left hL_neg35 (by positivity)
          _ ≤ 1 / (4 * C) := by
              rw [← div_eq_mul_inv, div_le_div_iff₀ hLpos (by positivity)]
              nlinarith
      calc 2 * (C * L ^ (18.5 : ℝ) * L ^ (-22 : ℝ)) * T₁
          ≤ (1 / (4 * C)) * (4 * C * L ^ (24.5 : ℝ) * I) :=
            mul_le_mul hB hT₁_bd hT₁ (by positivity)
        _ = L ^ (24.5 : ℝ) * I := by field_simp
    nlinarith
  linarith

/-! ### 5. Abstract Banach-space two-band Neumann / Schur-complement solver -/

/-- Neumann series inverse `(1 - T)⁻¹` on any real Banach space `X` when `‖T‖ ≤ 1/2`:
gives a continuous linear map `R : X →L[ℝ] X` with `R ∘ (1 - T) = 1`, `(1 - T) ∘ R = 1`,
and `‖R‖ ≤ 2`. -/
theorem clm_one_sub_inv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (T : X →L[ℝ] X) (hT : ‖T‖ ≤ 1 / 2) :
    ∃ R : X →L[ℝ] X,
      R.comp (ContinuousLinearMap.id ℝ X - T) = ContinuousLinearMap.id ℝ X ∧
      (ContinuousLinearMap.id ℝ X - T).comp R = ContinuousLinearMap.id ℝ X ∧
      ‖R‖ ≤ 2 := by
  have hlt : ‖T‖ < 1 := lt_of_le_of_lt hT (by norm_num)
  let u : (X →L[ℝ] X)ˣ := Units.oneSub T hlt
  let R : X →L[ℝ] X := u.inv
  refine ⟨R, ?_, ?_, ?_⟩
  · exact u.inv_mul
  · exact u.mul_inv
  · -- From `(1 - T) R = 1`, `R = 1 + T R`, so `‖R‖ ≤ ‖1‖ + ‖T‖ ‖R‖ ≤ 1 + (1/2) ‖R‖`.
    have hmul : (1 - T) * R = 1 := u.mul_inv
    have hreq : R = 1 + T * R := by
      rw [sub_mul, one_mul] at hmul
      exact eq_add_of_sub_eq hmul
    have h1 : ‖(1 : X →L[ℝ] X)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hnorm : ‖R‖ ≤ 1 + (1 / 2) * ‖R‖ := by
      calc ‖R‖
          = ‖(1 : X →L[ℝ] X) + T * R‖ := by rw [← hreq]
        _ ≤ ‖(1 : X →L[ℝ] X)‖ + ‖T * R‖ := norm_add_le _ _
        _ ≤ 1 + ‖T‖ * ‖R‖ := add_le_add h1 (norm_mul_le T R)
        _ ≤ 1 + (1 / 2) * ‖R‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hT (norm_nonneg R))
    linarith

/-- **Banach-space two-band contraction solver (`(e:twobands)`, `sqg.tex` lines 2039–2050):**
Given Banach spaces `X₁` (band `𝒯`) and `X₂` (bands `𝒪 ∪ ℋ`), linear solution operators
`S₁` (`‖S₁‖ ≤ L^{24.5}`) and `S₂` (`‖S₂‖ ≤ L^{18.5}`), and coupling operators `K_{ij}`
satisfying `‖K₁₁‖ ≤ C L^{-28}` and `‖K₁₂‖, ‖K₂₁‖, ‖K₂₂‖ ≤ C L^{-22}`:
for `L ≥ L₀(C)`, there is a unique continuous linear solution operator
`Sol : (X₁ × X₂) →L[ℝ] (X₁ × X₂)` solving
`x₁ = S₁ (b₁ + K₁₁ x₁ + K₁₂ x₂)`, `x₂ = S₂ (b₂ + K₂₁ x₁ + K₂₂ x₂)`,
with uniqueness for every input `(b₁, b₂)` and the sharp bound
`‖x₁‖ + ‖x₂‖ ≤ 6 L^{24.5} (‖b₁‖ + ‖b₂‖)`. -/
theorem twoBand_banach_solve (C : ℝ) (hC : 0 < C) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧
      ∀ {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
        [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
        (L : ℝ) (S₁ : X₁ →L[ℝ] X₁) (S₂ : X₂ →L[ℝ] X₂)
        (K₁₁ : X₁ →L[ℝ] X₁) (K₁₂ : X₂ →L[ℝ] X₁)
        (K₂₁ : X₁ →L[ℝ] X₂) (K₂₂ : X₂ →L[ℝ] X₂),
        L₀ ≤ L →
        ‖S₁‖ ≤ L ^ (24.5 : ℝ) → ‖S₂‖ ≤ L ^ (18.5 : ℝ) →
        ‖K₁₁‖ ≤ C * L ^ (-28 : ℝ) → ‖K₁₂‖ ≤ C * L ^ (-22 : ℝ) →
        ‖K₂₁‖ ≤ C * L ^ (-22 : ℝ) → ‖K₂₂‖ ≤ C * L ^ (-22 : ℝ) →
        ∃ Sol : (X₁ × X₂) →L[ℝ] (X₁ × X₂),
          (∀ b : X₁ × X₂,
            (Sol b).1 = S₁ (b.1 + K₁₁ (Sol b).1 + K₁₂ (Sol b).2) ∧
            (Sol b).2 = S₂ (b.2 + K₂₁ (Sol b).1 + K₂₂ (Sol b).2)) ∧
          (∀ (b x : X₁ × X₂),
            x.1 = S₁ (b.1 + K₁₁ x.1 + K₁₂ x.2) →
            x.2 = S₂ (b.2 + K₂₁ x.1 + K₂₂ x.2) → x = Sol b) ∧
          (∀ b : X₁ × X₂,
            ‖(Sol b).1‖ + ‖(Sol b).2‖ ≤ 6 * L ^ (24.5 : ℝ) * (‖b.1‖ + ‖b.2‖)) := by
  set L₀ : ℝ := max 1 (max (4 * C) (8 * C ^ 2 + 4 * C))
  refine ⟨L₀, le_max_left _ _, ?_⟩
  intro X₁ X₂ _ _ _ _ _ _ L S₁ S₂ K₁₁ K₁₂ K₂₁ K₂₂ hL hS₁ hS₂ hK₁₁ hK₁₂ hK₂₁ hK₂₂
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLpos : 0 < L := by linarith
  have hL_4C : 4 * C ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL_quad : 8 * C ^ 2 + 4 * C ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hexp := balance_exponents hLpos
  have hL_neg35 : L ^ (-3.5 : ℝ) ≤ L ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hL_neg1 : L ^ (-1 : ℝ) = L⁻¹ := Real.rpow_neg_one L
  -- Step 1: Invert `1 - S₂ K₂₂` on `X₂` (norm `‖S₂ K₂₂‖ ≤ C L^{-3.5} ≤ 1/2`).
  have hS₂K₂₂ : ‖S₂.comp K₂₂‖ ≤ 1 / 2 := by
    calc ‖S₂.comp K₂₂‖ ≤ ‖S₂‖ * ‖K₂₂‖ := ContinuousLinearMap.opNorm_comp_le S₂ K₂₂
      _ ≤ L ^ (18.5 : ℝ) * (C * L ^ (-22 : ℝ)) :=
          mul_le_mul hS₂ hK₂₂ (norm_nonneg _) (by positivity)
      _ = C * (L ^ (18.5 : ℝ) * L ^ (-22 : ℝ)) := by ring
      _ = C * L ^ (-3.5 : ℝ) := by rw [hexp.2.1]
      _ ≤ C * L⁻¹ := by rw [← hL_neg1]; exact mul_le_mul_of_nonneg_left hL_neg35 hC.le
      _ ≤ 1 / 2 := by rw [← div_eq_mul_inv, div_le_iff₀ hLpos]; linarith
  obtain ⟨R₂, hR₂_left, hR₂_right, hR₂_norm⟩ := clm_one_sub_inv (S₂.comp K₂₂) hS₂K₂₂
  -- Step 2: Schur complement operator `M₁ = S₁ K₁₁ + S₁ K₁₂ R₂ S₂ K₂₁` on `X₁` (`‖M₁‖ ≤ 1/2`).
  let M₁ : X₁ →L[ℝ] X₁ := S₁.comp K₁₁ + (S₁.comp K₁₂).comp (R₂.comp (S₂.comp K₂₁))
  have hM₁_norm : ‖M₁‖ ≤ 1 / 2 := by
    have h1 : ‖S₁.comp K₁₁‖ ≤ C * L ^ (-3.5 : ℝ) := by
      calc ‖S₁.comp K₁₁‖ ≤ ‖S₁‖ * ‖K₁₁‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ L ^ (24.5 : ℝ) * (C * L ^ (-28 : ℝ)) :=
            mul_le_mul hS₁ hK₁₁ (norm_nonneg _) (by positivity)
        _ = C * (L ^ (24.5 : ℝ) * L ^ (-28 : ℝ)) := by ring
        _ = C * L ^ (-3.5 : ℝ) := by rw [hexp.1]
    have h2 : ‖(S₁.comp K₁₂).comp (R₂.comp (S₂.comp K₂₁))‖ ≤ 2 * C ^ 2 * L ^ (-1 : ℝ) := by
      have ha : ‖S₁.comp K₁₂‖ ≤ L ^ (24.5 : ℝ) * (C * L ^ (-22 : ℝ)) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hS₁ hK₁₂ (norm_nonneg _) (by positivity))
      have hb : ‖S₂.comp K₂₁‖ ≤ L ^ (18.5 : ℝ) * (C * L ^ (-22 : ℝ)) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hS₂ hK₂₁ (norm_nonneg _) (by positivity))
      have hc : ‖R₂.comp (S₂.comp K₂₁)‖ ≤ 2 * (L ^ (18.5 : ℝ) * (C * L ^ (-22 : ℝ))) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hR₂_norm hb (norm_nonneg _) (by norm_num))
      calc ‖(S₁.comp K₁₂).comp (R₂.comp (S₂.comp K₂₁))‖
          ≤ ‖S₁.comp K₁₂‖ * ‖R₂.comp (S₂.comp K₂₁)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (L ^ (24.5 : ℝ) * (C * L ^ (-22 : ℝ))) *
              (2 * (L ^ (18.5 : ℝ) * (C * L ^ (-22 : ℝ)))) :=
            mul_le_mul ha hc (norm_nonneg _) (by positivity)
        _ = 2 * C ^ 2 * (L ^ (24.5 : ℝ) * L ^ (18.5 : ℝ) * (L ^ (-22 : ℝ)) ^ 2) := by ring
        _ = 2 * C ^ 2 * L ^ (-1 : ℝ) := by rw [hexp.2.2]
    calc ‖M₁‖ ≤ ‖S₁.comp K₁₁‖ + ‖(S₁.comp K₁₂).comp (R₂.comp (S₂.comp K₂₁))‖ := norm_add_le _ _
      _ ≤ C * L ^ (-3.5 : ℝ) + 2 * C ^ 2 * L ^ (-1 : ℝ) := add_le_add h1 h2
      _ ≤ C * L⁻¹ + 2 * C ^ 2 * L⁻¹ := by
          rw [← hL_neg1]
          exact add_le_add (mul_le_mul_of_nonneg_left hL_neg35 hC.le) le_rfl
      _ = (C + 2 * C ^ 2) * L⁻¹ := by ring
      _ ≤ 1 / 2 := by rw [← div_eq_mul_inv, div_le_iff₀ hLpos]; linarith
  obtain ⟨R₁, hR₁_left, hR₁_right, hR₁_norm⟩ := clm_one_sub_inv M₁ hM₁_norm
  -- Step 3: Build explicit linear solution operator `Sol = (Sol₁, Sol₂)`.
  let R₂S₂ : X₂ →L[ℝ] X₂ := R₂.comp S₂
  let A₁₂ : X₂ →L[ℝ] X₁ := (S₁.comp K₁₂).comp R₂S₂
  let A₂₁ : X₁ →L[ℝ] X₂ := R₂.comp (S₂.comp K₂₁)
  let p₁ : (X₁ × X₂) →L[ℝ] X₁ := ContinuousLinearMap.fst ℝ X₁ X₂
  let p₂ : (X₁ × X₂) →L[ℝ] X₂ := ContinuousLinearMap.snd ℝ X₁ X₂
  let Sol₁ : (X₁ × X₂) →L[ℝ] X₁ := R₁.comp (S₁.comp p₁ + A₁₂.comp p₂)
  let Sol₂ : (X₁ × X₂) →L[ℝ] X₂ := R₂S₂.comp p₂ + A₂₁.comp Sol₁
  let Sol : (X₁ × X₂) →L[ℝ] (X₁ × X₂) := Sol₁.prod Sol₂
  have hSol₁_app : ∀ b : X₁ × X₂, Sol₁ b = R₁ (S₁ b.1 + S₁ (K₁₂ (R₂ (S₂ b.2)))) := fun _ => rfl
  have hSol₂_app : ∀ b : X₁ × X₂, Sol₂ b = R₂ (S₂ b.2) + R₂ (S₂ (K₂₁ (Sol₁ b))) := fun _ => rfl
  -- Helper identity for `R₂`: `R₂ y = y + S₂ (K₂₂ (R₂ y))`
  have hR₂_eq : ∀ y : X₂, R₂ y = y + S₂ (K₂₂ (R₂ y)) := by
    intro y
    have h := congrArg (fun f => f y) hR₂_right
    simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply] at h
    exact eq_add_of_sub_eq h
  -- Helper identity for `R₁`: `R₁ z = z + M₁ (R₁ z)`
  have hR₁_eq : ∀ z : X₁, R₁ z = z + M₁ (R₁ z) := by
    intro z
    have h := congrArg (fun f => f z) hR₁_right
    simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply] at h
    exact eq_add_of_sub_eq h
  refine ⟨Sol, ?_, ?_, ?_⟩
  · -- Existence: `(Sol b)` solves both equations.
    intro b
    have h2_eq : Sol₂ b = S₂ (b.2 + K₂₁ (Sol₁ b) + K₂₂ (Sol₂ b)) := by
      have harg : Sol₂ b = R₂ (S₂ (b.2 + K₂₁ (Sol₁ b))) := by
        rw [hSol₂_app, map_add, map_add]
      conv_lhs => rw [harg, hR₂_eq]
      rw [← harg, ← map_add]
    have h1_eq : Sol₁ b = S₁ (b.1 + K₁₁ (Sol₁ b) + K₁₂ (Sol₂ b)) := by
      set rhs₁ : X₁ := S₁ b.1 + S₁ (K₁₂ (R₂ (S₂ b.2)))
      have harg : Sol₁ b = R₁ rhs₁ := hSol₁_app b
      have hM : M₁ (Sol₁ b) = S₁ (K₁₁ (Sol₁ b)) + S₁ (K₁₂ (R₂ (S₂ (K₂₁ (Sol₁ b))))) := rfl
      conv_lhs => rw [harg, hR₁_eq]
      rw [← harg, hM]
      rw [hSol₂_app, map_add, map_add, map_add, map_add]
      dsimp [rhs₁]
      abel
    exact ⟨h1_eq, h2_eq⟩
  · -- Uniqueness: any solution `(x₁, x₂)` must equal `(Sol₁ b, Sol₂ b)`.
    intro b x hx1 hx2
    have hx2_eq : x.2 = R₂ (S₂ b.2) + R₂ (S₂ (K₂₁ x.1)) := by
      have hsub : (ContinuousLinearMap.id ℝ X₂ - S₂.comp K₂₂) x.2 = S₂ b.2 + S₂ (K₂₁ x.1) := by
        simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
        have hx2' : x.2 = S₂ b.2 + S₂ (K₂₁ x.1) + S₂ (K₂₂ x.2) := by
          simpa [map_add] using hx2
        exact sub_eq_of_eq_add hx2'
      have hap := congrArg (fun f => f x.2) hR₂_left
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hap
      rw [← hap, hsub, map_add]
    have hx1_eq : x.1 = Sol₁ b := by
      have hsub : (ContinuousLinearMap.id ℝ X₁ - M₁) x.1 =
          S₁ b.1 + S₁ (K₁₂ (R₂ (S₂ b.2))) := by
        simp only [sub_apply, ContinuousLinearMap.id_apply, M₁,
          add_apply, ContinuousLinearMap.comp_apply]
        have hx1' : x.1 = (S₁ b.1 + S₁ (K₁₂ (R₂ (S₂ b.2)))) +
            (S₁ (K₁₁ x.1) + S₁ (K₁₂ (R₂ (S₂ (K₂₁ x.1))))) := by
          conv_lhs => rw [hx1, hx2_eq]
          simp only [map_add]
          abel
        exact sub_eq_of_eq_add hx1'
      have hap := congrArg (fun f => f x.1) hR₁_left
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hap
      rw [← hap, hsub, hSol₁_app]
    ext
    · exact hx1_eq
    · change x.2 = Sol₂ b
      rw [hSol₂_app, hx2_eq, hx1_eq]
  · -- Sharp norm bound `‖Sol₁ b‖ + ‖Sol₂ b‖ ≤ 6 L^{24.5} (‖b.1‖ + ‖b.2‖)`.
    intro b
    have hS₁b1 : ‖S₁ b.1‖ ≤ L ^ (24.5 : ℝ) * ‖b.1‖ :=
      (S₁.le_opNorm b.1).trans (mul_le_mul_of_nonneg_right hS₁ (norm_nonneg _))
    have hS₂b2 : ‖S₂ b.2‖ ≤ L ^ (18.5 : ℝ) * ‖b.2‖ :=
      (S₂.le_opNorm b.2).trans (mul_le_mul_of_nonneg_right hS₂ (norm_nonneg _))
    have hR₂S₂b2 : ‖R₂ (S₂ b.2)‖ ≤ 2 * L ^ (18.5 : ℝ) * ‖b.2‖ := by
      calc ‖R₂ (S₂ b.2)‖ ≤ ‖R₂‖ * ‖S₂ b.2‖ := R₂.le_opNorm _
        _ ≤ 2 * (L ^ (18.5 : ℝ) * ‖b.2‖) := mul_le_mul hR₂_norm hS₂b2 (norm_nonneg _) (by norm_num)
        _ = 2 * L ^ (18.5 : ℝ) * ‖b.2‖ := by ring
    have hsmall_cross : 2 * C * L ^ (18.5 : ℝ) * L ^ (-22 : ℝ) ≤ 1 := by
      calc 2 * C * L ^ (18.5 : ℝ) * L ^ (-22 : ℝ)
          = 2 * C * (L ^ (18.5 : ℝ) * L ^ (-22 : ℝ)) := by ring
        _ = 2 * C * L ^ (-3.5 : ℝ) := by rw [hexp.2.1]
        _ ≤ 2 * C * L⁻¹ := by rw [← hL_neg1]; exact mul_le_mul_of_nonneg_left hL_neg35 (by positivity)
        _ ≤ 1 := by rw [← div_eq_mul_inv, div_le_iff₀ hLpos]; linarith
    have hcross_b2 : ‖S₁ (K₁₂ (R₂ (S₂ b.2)))‖ ≤ L ^ (24.5 : ℝ) * ‖b.2‖ := by
      calc ‖S₁ (K₁₂ (R₂ (S₂ b.2)))‖
          ≤ ‖S₁‖ * (‖K₁₂‖ * ‖R₂ (S₂ b.2)‖) :=
            (S₁.le_opNorm _).trans (mul_le_mul_of_nonneg_left (K₁₂.le_opNorm _) (norm_nonneg _))
        _ ≤ L ^ (24.5 : ℝ) * ((C * L ^ (-22 : ℝ)) * (2 * L ^ (18.5 : ℝ) * ‖b.2‖)) :=
            mul_le_mul hS₁ (mul_le_mul hK₁₂ hR₂S₂b2 (norm_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = (2 * C * L ^ (18.5 : ℝ) * L ^ (-22 : ℝ)) * (L ^ (24.5 : ℝ) * ‖b.2‖) := by ring
        _ ≤ 1 * (L ^ (24.5 : ℝ) * ‖b.2‖) :=
            mul_le_mul_of_nonneg_right hsmall_cross (by positivity)
        _ = L ^ (24.5 : ℝ) * ‖b.2‖ := one_mul _
    have hSol₁_bd : ‖Sol₁ b‖ ≤ 2 * L ^ (24.5 : ℝ) * (‖b.1‖ + ‖b.2‖) := by
      rw [hSol₁_app]
      calc ‖R₁ (S₁ b.1 + S₁ (K₁₂ (R₂ (S₂ b.2))))‖
          ≤ ‖R₁‖ * ‖S₁ b.1 + S₁ (K₁₂ (R₂ (S₂ b.2)))‖ := R₁.le_opNorm _
        _ ≤ 2 * (‖S₁ b.1‖ + ‖S₁ (K₁₂ (R₂ (S₂ b.2)))‖) :=
            mul_le_mul hR₁_norm (norm_add_le _ _) (norm_nonneg _) (by norm_num)
        _ ≤ 2 * (L ^ (24.5 : ℝ) * ‖b.1‖ + L ^ (24.5 : ℝ) * ‖b.2‖) :=
            mul_le_mul_of_nonneg_left (add_le_add hS₁b1 hcross_b2) (by norm_num)
        _ = 2 * L ^ (24.5 : ℝ) * (‖b.1‖ + ‖b.2‖) := by ring
    have hSol₂_bd : ‖Sol₂ b‖ ≤ 4 * L ^ (24.5 : ℝ) * (‖b.1‖ + ‖b.2‖) := by
      rw [hSol₂_app]
      have hL18_le : L ^ (18.5 : ℝ) ≤ L ^ (24.5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      have ht1 : ‖R₂ (S₂ b.2)‖ ≤ 2 * L ^ (24.5 : ℝ) * (‖b.1‖ + ‖b.2‖) := by
        calc ‖R₂ (S₂ b.2)‖ ≤ 2 * L ^ (18.5 : ℝ) * ‖b.2‖ := hR₂S₂b2
          _ ≤ 2 * L ^ (24.5 : ℝ) * (‖b.1‖ + ‖b.2‖) := by
              nlinarith [norm_nonneg b.1, norm_nonneg b.2, Real.rpow_pos_of_pos hLpos (24.5 : ℝ)]
      have ht2 : ‖R₂ (S₂ (K₂₁ (Sol₁ b)))‖ ≤ 2 * L ^ (24.5 : ℝ) * (‖b.1‖ + ‖b.2‖) := by
        calc ‖R₂ (S₂ (K₂₁ (Sol₁ b)))‖
            ≤ ‖R₂‖ * (‖S₂‖ * (‖K₂₁‖ * ‖Sol₁ b‖)) :=
              (R₂.le_opNorm _).trans (mul_le_mul_of_nonneg_left
                ((S₂.le_opNorm _).trans (mul_le_mul_of_nonneg_left (K₂₁.le_opNorm _) (norm_nonneg _)))
                (norm_nonneg _))
          _ ≤ 2 * (L ^ (18.5 : ℝ) * ((C * L ^ (-22 : ℝ)) * (2 * L ^ (24.5 : ℝ) * (‖b.1‖ + ‖b.2‖)))) :=
              mul_le_mul hR₂_norm (mul_le_mul hS₂ (mul_le_mul hK₂₁ hSol₁_bd (norm_nonneg _) (by positivity))
                (by positivity) (by positivity)) (by positivity) (by norm_num)
          _ = (2 * C * L ^ (18.5 : ℝ) * L ^ (-22 : ℝ)) * (2 * L ^ (24.5 : ℝ) * (‖b.1‖ + ‖b.2‖)) := by ring
          _ ≤ 1 * (2 * L ^ (24.5 : ℝ) * (‖b.1‖ + ‖b.2‖)) :=
              mul_le_mul_of_nonneg_right hsmall_cross (by positivity)
          _ = 2 * L ^ (24.5 : ℝ) * (‖b.1‖ + ‖b.2‖) := one_mul _
      calc ‖R₂ (S₂ b.2) + R₂ (S₂ (K₂₁ (Sol₁ b)))‖
          ≤ ‖R₂ (S₂ b.2)‖ + ‖R₂ (S₂ (K₂₁ (Sol₁ b)))‖ := norm_add_le _ _
        _ ≤ 2 * L ^ (24.5 : ℝ) * (‖b.1‖ + ‖b.2‖) + 2 * L ^ (24.5 : ℝ) * (‖b.1‖ + ‖b.2‖) :=
            add_le_add ht1 ht2
        _ = 4 * L ^ (24.5 : ℝ) * (‖b.1‖ + ‖b.2‖) := by ring
    change ‖Sol₁ b‖ + ‖Sol₂ b‖ ≤ 6 * L ^ (24.5 : ℝ) * (‖b.1‖ + ‖b.2‖)
    linarith

end SQG.Terminal
