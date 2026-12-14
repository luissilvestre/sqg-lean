/-
Exact `L²(cylMeasure N S.P)` norm on `Ran 𝒫` and the finite-dimensional affine contraction
for Lemma `l:join` (`sqg.tex` §11.1, lines 2125–2141).

All results proved with 0 `sorry`s:
1. `exists_contDiff_support_Ioo_L2_approx`: density of `C_c^∞(Ioo lo hi)` in `L²(Icc lo hi)`.
2. `ranP_memLp_and_L2_sq`: `∫ (ranP ...)^2 ∂(cylMeasure N S.P) = (ranPNorm ...)^2`.
3. `HmLe_ranP_of_ranPNorm`: `HmLe N S.P 0 (ranP ...) (ranPNorm ...)`.
4. `ranPNorm_le_of_HmLe`: `HmLe N S.P 0 (ranP ...) A → 0 ≤ A → ranPNorm ... ≤ A`.
5. `join_affine_contraction`: finite-dimensional Banach fixed point / Neumann inverse
   `(I - T)⁻¹` on `(↥Ap → ℝ × ℝ)` with the weighted `ranPNorm` when `‖T‖ ≤ 1/2`.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Sqg.Strip.Nonlinear.HmCalc

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal

noncomputable section

namespace SQG.Nonlinear

/-! ### 1. Density of `C_c^∞(Ioo lo hi)` in `L²(Icc lo hi)` -/

/-- Helper: any continuous function on `Icc a b` is in `L²(volume.restrict (Icc a b))`. -/
private lemma memLp_two_of_continuousOn_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) : MemLp f 2 (volume.restrict (Icc a b)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  exact MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) M
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hM))

/-- Elementary `L²` triangle inequality on `Icc lo hi`. -/
private lemma integral_add_sq_le_Icc {lo hi : ℝ} {u v : ℝ → ℝ} {A B : ℝ}
    (hu : MemLp u 2 (volume.restrict (Icc lo hi))) (hv : MemLp v 2 (volume.restrict (Icc lo hi)))
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu2 : (∫ y in Icc lo hi, u y ^ 2) ≤ A ^ 2) (hv2 : (∫ y in Icc lo hi, v y ^ 2) ≤ B ^ 2) :
    (∫ y in Icc lo hi, (u y + v y) ^ 2) ≤ (A + B) ^ 2 := by
  have hu_sq : IntegrableOn (fun y => u y ^ 2) (Icc lo hi) volume :=
    (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).1 hu
  have hv_sq : IntegrableOn (fun y => v y ^ 2) (Icc lo hi) volume :=
    (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).1 hv
  have huv : IntegrableOn (fun y => u y * v y) (Icc lo hi) volume := hu.integrable_mul hv
  have hcs : ∫ y in Icc lo hi, u y * v y ≤ A * B := by
    by_cases hA0 : A = 0
    · subst hA0
      have hu0 : ∫ y in Icc lo hi, u y ^ 2 = 0 :=
        le_antisymm (by simpa using hu2) (integral_nonneg fun _ => sq_nonneg _)
      have huae : ∀ᵐ y ∂(volume.restrict (Icc lo hi)), u y = 0 := by
        have := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hu_sq).1 hu0
        filter_upwards [this] with y hy; exact sq_eq_zero_iff.1 hy
      have hzero : ∫ y in Icc lo hi, u y * v y = 0 := by
        apply integral_eq_zero_of_ae; filter_upwards [huae] with y hy; simp [hy]
      rw [hzero, zero_mul]
    · by_cases hB0 : B = 0
      · subst hB0
        have hv0 : ∫ y in Icc lo hi, v y ^ 2 = 0 :=
          le_antisymm (by simpa using hv2) (integral_nonneg fun _ => sq_nonneg _)
        have hvae : ∀ᵐ y ∂(volume.restrict (Icc lo hi)), v y = 0 := by
          have := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hv_sq).1 hv0
          filter_upwards [this] with y hy; exact sq_eq_zero_iff.1 hy
        have hzero : ∫ y in Icc lo hi, u y * v y = 0 := by
          apply integral_eq_zero_of_ae; filter_upwards [hvae] with y hy; simp [hy]
        rw [hzero, mul_zero]
      · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
        have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
        have hpt : ∀ y, u y * v y ≤ (B / (2 * A)) * u y ^ 2 + (A / (2 * B)) * v y ^ 2 := by
          intro y
          have hsq : 0 ≤ (√(B / A) * u y - √(A / B) * v y) ^ 2 := sq_nonneg _
          have hmul : √(B / A) * √(A / B) = 1 := by
            rw [← sqrt_mul (by positivity), show (B / A) * (A / B) = 1 by field_simp, sqrt_one]
          have h1 : (√(B / A) * u y - √(A / B) * v y) ^ 2 =
              (B / A) * u y ^ 2 - 2 * (u y * v y) + (A / B) * v y ^ 2 := by
            calc (√(B / A) * u y - √(A / B) * v y) ^ 2
                = (√(B / A)) ^ 2 * u y ^ 2 - 2 * (√(B / A) * √(A / B)) * (u y * v y) +
                    (√(A / B)) ^ 2 * v y ^ 2 := by ring
              _ = (B / A) * u y ^ 2 - 2 * (u y * v y) + (A / B) * v y ^ 2 := by
                  rw [sq_sqrt (by positivity), sq_sqrt (by positivity), hmul, mul_one]
          have hlin : (B / A) * u y ^ 2 + (A / B) * v y ^ 2 =
              2 * ((B / (2 * A)) * u y ^ 2 + (A / (2 * B)) * v y ^ 2) := by ring
          linarith
        have hint_rhs : IntegrableOn (fun y => (B / (2 * A)) * u y ^ 2 + (A / (2 * B)) * v y ^ 2)
            (Icc lo hi) volume :=
          (hu_sq.const_mul (B / (2 * A))).add (hv_sq.const_mul (A / (2 * B)))
        calc ∫ y in Icc lo hi, u y * v y
            ≤ ∫ y in Icc lo hi, ((B / (2 * A)) * u y ^ 2 + (A / (2 * B)) * v y ^ 2) :=
              setIntegral_mono_on huv hint_rhs measurableSet_Icc (fun y _ => hpt y)
          _ = (B / (2 * A)) * (∫ y in Icc lo hi, u y ^ 2) +
                (A / (2 * B)) * (∫ y in Icc lo hi, v y ^ 2) := by
              rw [integral_add (hu_sq.const_mul _) (hv_sq.const_mul _),
                integral_const_mul, integral_const_mul]
          _ ≤ (B / (2 * A)) * A ^ 2 + (A / (2 * B)) * B ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_left hu2 (by positivity))
                (mul_le_mul_of_nonneg_left hv2 (by positivity))
          _ = A * B := by field_simp; ring
  have hexp : (fun y => (u y + v y) ^ 2) = fun y => u y ^ 2 + 2 * (u y * v y) + v y ^ 2 := by
    ext y; ring
  have h12 : IntegrableOn (fun y => u y ^ 2 + 2 * (u y * v y)) (Icc lo hi) volume :=
    hu_sq.add (huv.const_mul 2)
  rw [hexp, integral_add h12 hv_sq, integral_add hu_sq (huv.const_mul 2), integral_const_mul]
  nlinarith

/-- For `lo < hi`, any `f ∈ L²([lo, hi])` can be approximated in `L²` arbitrarily closely by a
smooth function `g : ℝ → ℝ` supported inside `Ioo (lo + δ) (hi - δ)` for some `δ > 0`. -/
theorem exists_contDiff_support_Ioo_L2_approx {lo hi : ℝ} (hlo : lo < hi)
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Icc lo hi))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ lo + δ < hi - δ ∧ ContDiff ℝ ∞ g ∧
      (∀ y : ℝ, (y ≤ lo + δ ∨ hi - δ ≤ y) → g y = 0) ∧
      (∫ y in lo..hi, (f y - g y) ^ 2) ≤ ε ^ 2 := by
  have hlen_pos : 0 < hi - lo := sub_pos.2 hlo
  have hf_sq : IntegrableOn (fun y => f y ^ 2) (Icc lo hi) volume :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf
  -- Step 1: Truncate `f` to `[lo + 2δ, hi - 2δ]` via dominated convergence.
  have htrunc : ∃ δ : ℝ, 0 < δ ∧ lo + 4 * δ < hi - 4 * δ ∧
      (∫ y in Icc lo hi, (f y - (Icc (lo + 2 * δ) (hi - 2 * δ)).indicator f y) ^ 2) ≤ (ε / 3) ^ 2 := by
    let δn : ℕ → ℝ := fun n => (hi - lo) / (10 * ((n : ℝ) + 1))
    let fn : ℕ → ℝ → ℝ := fun n y =>
      (f y - (Icc (lo + 2 * δn n) (hi - 2 * δn n)).indicator f y) ^ 2
    have hδn_pos : ∀ n, 0 < δn n := fun n => by dsimp [δn]; positivity
    have hδn_lim : Tendsto δn atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have heq : δn = fun n : ℕ => ((hi - lo) / 10) * ((n : ℝ) + 1)⁻¹ := by
        ext n; dsimp [δn]; field_simp
      rw [heq]
      simpa using h1.const_mul ((hi - lo) / 10)
    have hmeas : ∀ n, AEStronglyMeasurable (fn n) (volume.restrict (Icc lo hi)) := by
      intro n
      have h1 : AEStronglyMeasurable f (volume.restrict (Icc lo hi)) := hf.aestronglyMeasurable
      exact (h1.sub (h1.indicator measurableSet_Icc)).pow 2
    have hbound : ∀ n, ∀ᵐ y ∂(volume.restrict (Icc lo hi)), ‖fn n y‖ ≤ f y ^ 2 := by
      intro n
      filter_upwards with y
      dsimp [fn]
      rw [abs_of_nonneg (sq_nonneg _)]
      by_cases hy : y ∈ Icc (lo + 2 * δn n) (hi - 2 * δn n)
      · rw [indicator_of_mem hy, sub_self, zero_pow (by norm_num)]; exact sq_nonneg _
      · rw [indicator_of_notMem hy, sub_zero]
    have hpt : ∀ᵐ y ∂(volume.restrict (Icc lo hi)), Tendsto (fun n => fn n y) atTop (𝓝 0) := by
      have hae_ioo : ∀ᵐ y ∂(volume.restrict (Icc lo hi)), y ∈ Ioo lo hi := by
        have heq : volume.restrict (Icc lo hi) = volume.restrict (Ioo lo hi) :=
          Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
        rw [heq]
        exact ae_restrict_mem measurableSet_Ioo
      filter_upwards [hae_ioo] with y hy
      have hdist : 0 < min (y - lo) (hi - y) / 2 := by
        have h1 : 0 < y - lo := sub_pos.2 hy.1
        have h2 : 0 < hi - y := sub_pos.2 hy.2
        positivity
      have hev : ∀ᶠ n in atTop, fn n y = 0 := by
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hδn_lim) _ hdist
        rw [Filter.eventually_atTop]
        refine ⟨N, fun n hn => ?_⟩
        have hlt : δn n < min (y - lo) (hi - y) / 2 := by
          have := hN n hn
          rwa [Real.dist_eq, sub_zero, abs_of_pos (hδn_pos n)] at this
        have hmem : y ∈ Icc (lo + 2 * δn n) (hi - 2 * δn n) := by
          have h1 : δn n < (y - lo) / 2 :=
            lt_of_lt_of_le hlt (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
          have h2 : δn n < (hi - y) / 2 :=
            lt_of_lt_of_le hlt (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
          exact ⟨by linarith, by linarith⟩
        dsimp [fn]; rw [indicator_of_mem hmem, sub_self, zero_pow (by norm_num)]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    have hlim : Tendsto (fun n => ∫ y in Icc lo hi, fn n y) atTop (𝓝 0) := by
      simpa using tendsto_integral_of_dominated_convergence (fun y => f y ^ 2) hmeas hf_sq hbound hpt
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hlim) ((ε / 3) ^ 2) (by positivity)
    refine ⟨δn N, hδn_pos N, ?_, ?_⟩
    · dsimp [δn]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
      have hdiv : 8 * ((hi - lo) / (10 * ((N : ℝ) + 1))) < hi - lo := by
        have h1 : 8 < 10 * ((N : ℝ) + 1) := by linarith
        have h2 : 8 * (hi - lo) < (hi - lo) * (10 * ((N : ℝ) + 1)) := by nlinarith
        have hden : 0 < 10 * ((N : ℝ) + 1) := by positivity
        calc 8 * ((hi - lo) / (10 * ((N : ℝ) + 1)))
            = (8 * (hi - lo)) / (10 * ((N : ℝ) + 1)) := by ring
          _ < ((hi - lo) * (10 * ((N : ℝ) + 1))) / (10 * ((N : ℝ) + 1)) :=
              div_lt_div_of_pos_right h2 hden
          _ = hi - lo := mul_div_cancel_right₀ _ hden.ne'
      linarith
    · have hlt := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hlt
      exact hlt.le
  obtain ⟨δ, hδ_pos, h4δ, htrunc_le⟩ := htrunc
  -- Step 2: Approximate `fδ := indicator [lo + 2δ, hi - 2δ] f` in `L²(ℝ)` by a continuous function `h`
  -- supported inside `[lo + 3δ/2, hi - 3δ/2]`.
  let fδ : ℝ → ℝ := (Icc (lo + 2 * δ) (hi - 2 * δ)).indicator f
  have hfδ_memLp : MemLp fδ 2 (volume : Measure ℝ) := by
    have hsub : Icc (lo + 2 * δ) (hi - 2 * δ) ⊆ Icc lo hi :=
      fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hf_sub : MemLp f 2 (volume.restrict (Icc (lo + 2 * δ) (hi - 2 * δ))) :=
      hf.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hmeas : AEStronglyMeasurable fδ volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_Icc).2 hf_sub.aestronglyMeasurable
    have hsq_int : Integrable (fun y => fδ y ^ 2) volume := by
      have heq : (fun y => fδ y ^ 2) = (Icc (lo + 2 * δ) (hi - 2 * δ)).indicator (fun y => f y ^ 2) := by
        ext y; dsimp [fδ]
        by_cases hy : y ∈ Icc (lo + 2 * δ) (hi - 2 * δ)
        · simp [hy]
        · simp [hy]
      rw [heq, integrable_indicator_iff measurableSet_Icc]
      exact (memLp_two_iff_integrable_sq hf_sub.aestronglyMeasurable).1 hf_sub
    exact (memLp_two_iff_integrable_sq hmeas).2 hsq_int
  have hε3_ne : ENNReal.ofReal (ε / 3) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  obtain ⟨h0, _, hh0_dist, hh0_cont, hh0_memLp⟩ :=
    hfδ_memLp.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε3_ne
  let χ : ℝ → ℝ := fun y =>
    max 0 (min 1 (min ((y - (lo + 3 * δ / 2)) / (δ / 2)) (((hi - 3 * δ / 2) - y) / (δ / 2))))
  have hχ_cont : Continuous χ := by dsimp [χ]; fun_prop
  have hχ_01 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1 := fun y =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ_one : ∀ y ∈ Icc (lo + 2 * δ) (hi - 2 * δ), χ y = 1 := by
    intro y hy
    have h1 : 1 ≤ (y - (lo + 3 * δ / 2)) / (δ / 2) := by
      rw [one_le_div (by positivity)]; linarith [hy.1]
    have h2 : 1 ≤ ((hi - 3 * δ / 2) - y) / (δ / 2) := by
      rw [one_le_div (by positivity)]; linarith [hy.2]
    dsimp [χ]; rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]
  have hχ_zero : ∀ y, (y ≤ lo + 3 * δ / 2 ∨ hi - 3 * δ / 2 ≤ y) → χ y = 0 := by
    intro y hy
    have hle : min ((y - (lo + 3 * δ / 2)) / (δ / 2)) (((hi - 3 * δ / 2) - y) / (δ / 2)) ≤ 0 := by
      rcases hy with h1 | h2
      · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    dsimp [χ]; rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]
  let h : ℝ → ℝ := fun y => χ y * h0 y
  have hh_cont : Continuous h := hχ_cont.mul hh0_cont
  have hh_supp : ∀ y, (y ≤ lo + 3 * δ / 2 ∨ hi - 3 * δ / 2 ≤ y) → h y = 0 := fun y hy => by
    dsimp [h]; rw [hχ_zero y hy, zero_mul]
  have hh_comp : HasCompactSupport h := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := lo) (b := hi)) ?_
    intro y hy
    by_contra hnot
    have hout : y ≤ lo + 3 * δ / 2 ∨ hi - 3 * δ / 2 ≤ y := by
      by_cases h1 : y < lo
      · left; linarith
      · right
        have h2 : hi < y := by by_contra hle; exact hnot ⟨not_lt.1 h1, not_lt.1 hle⟩
        linarith
    exact hy (hh_supp y hout)
  have hh_dist_sq : ∫ y in Icc lo hi, (fδ y - h y) ^ 2 ≤ (ε / 3) ^ 2 := by
    have hdiff_memLp : MemLp (fδ - h0) 2 volume := hfδ_memLp.sub hh0_memLp
    have hdiff_sq_int : Integrable (fun y => (fδ y - h0 y) ^ 2) volume :=
      (memLp_two_iff_integrable_sq hdiff_memLp.aestronglyMeasurable).1 hdiff_memLp
    have hsq_le_vol : ∫ y, (fδ y - h0 y) ^ 2 ≤ (ε / 3) ^ 2 := by
      have h1 : eLpNorm (fδ - h0) 2 volume ^ 2 ≤ ENNReal.ofReal (ε / 3) ^ 2 :=
        pow_le_pow_left' hh0_dist 2
      have h2 : eLpNorm (fδ - h0) 2 volume ^ 2 = ∫⁻ y, ENNReal.ofReal ((fδ y - h0 y) ^ 2) := by
        rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hdiff_memLp.aestronglyMeasurable]
        unfold eLpNorm'
        have hpow : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        rw [hpow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
        refine lintegral_congr fun y => ?_
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [h2, ← ENNReal.ofReal_pow (by positivity)] at h1
      have h3 : ∫⁻ y, ENNReal.ofReal ((fδ y - h0 y) ^ 2) = ENNReal.ofReal (∫ y, (fδ y - h0 y) ^ 2) :=
        (ofReal_integral_eq_lintegral_ofReal hdiff_sq_int
          (Eventually.of_forall fun _ => sq_nonneg _)).symm
      rw [h3] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 h1
    have hpt_le : ∀ y, (fδ y - h y) ^ 2 ≤ (fδ y - h0 y) ^ 2 := by
      intro y
      by_cases hy : y ∈ Icc (lo + 2 * δ) (hi - 2 * δ)
      · dsimp [h]; rw [hχ_one y hy, one_mul]
      · have hf0 : fδ y = 0 := indicator_of_notMem hy f
        rw [hf0, zero_sub, zero_sub, neg_sq, neg_sq]
        dsimp [h]; rw [mul_pow]
        have hχ2 : χ y ^ 2 ≤ 1 := by nlinarith [hχ_01 y]
        exact mul_le_of_le_one_left (sq_nonneg _) hχ2
    have hfh_int : IntegrableOn (fun y => (fδ y - h y) ^ 2) (Icc lo hi) volume := by
      refine hdiff_sq_int.integrableOn.mono' ?_ (Eventually.of_forall fun y => ?_)
      · exact ((hfδ_memLp.aestronglyMeasurable.sub hh_cont.aestronglyMeasurable).pow 2).restrict
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt_le y
    calc ∫ y in Icc lo hi, (fδ y - h y) ^ 2
        ≤ ∫ y in Icc lo hi, (fδ y - h0 y) ^ 2 :=
          setIntegral_mono_on hfh_int hdiff_sq_int.integrableOn measurableSet_Icc (fun y _ => hpt_le y)
      _ ≤ ∫ y, (fδ y - h0 y) ^ 2 :=
          setIntegral_le_integral hdiff_sq_int (Eventually.of_forall fun _ => sq_nonneg _)
      _ ≤ (ε / 3) ^ 2 := hsq_le_vol
  -- Step 3: Convolve `h` with a small normalized smooth bump `φ_r` (`0 < r < δ / 2`).
  have hh_uc : UniformContinuous h := hh_comp.uniformContinuous_of_continuous hh_cont
  set η : ℝ := ε / (3 * √(hi - lo))
  have hη_pos : 0 < η := by positivity
  obtain ⟨r0, hr0_pos, hr0⟩ := Metric.uniformContinuous_iff.1 hh_uc η hη_pos
  set r : ℝ := min (r0 / 2) (δ / 3)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_lt_r0 : r < r0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr_lt_halfδ : r < δ / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let b : ContDiffBump (0 : ℝ) := ⟨r / 2, r, by positivity, by linarith⟩
  let φ : ℝ → ℝ := b.normed volume
  let g : ℝ → ℝ := convolution φ h (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hg_smooth : ContDiff ℝ ∞ g :=
    b.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      b.contDiff_normed hh_cont.locallyIntegrable
  have hφ_int1 : ∫ t, φ t = 1 := b.integral_normed
  have hφ_nn : ∀ t, 0 ≤ φ t := fun t => b.nonneg_normed t
  have hφ_supp : ∀ t, r ≤ |t| → φ t = 0 := by
    intro t ht
    have hnot : t ∉ Metric.ball (0 : ℝ) b.rOut := by
      simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt]
      exact ht
    dsimp [φ, ContDiffBump.normed]
    have hb0 : b t = 0 := by
      by_contra hne
      exact hnot (b.support_eq.subset hne)
    simp [hb0]
  have hg_supp : ∀ y, (y ≤ lo + δ ∨ hi - δ ≤ y) → g y = 0 := by
    intro y hy
    change ∫ t, φ t * h (y - t) = 0
    apply integral_eq_zero_of_ae
    refine Eventually.of_forall fun t => ?_
    by_cases ht : |t| < r
    · have hyt : y - t ≤ lo + 3 * δ / 2 ∨ hi - 3 * δ / 2 ≤ y - t := by
        have habs := abs_lt.1 ht
        rcases hy with h1 | h2
        · left; linarith
        · right; linarith
      change φ t * h (y - t) = 0
      rw [hh_supp (y - t) hyt, mul_zero]
    · change φ t * h (y - t) = 0
      rw [hφ_supp t (not_lt.1 ht), zero_mul]
  have hg_unif : ∀ y, |g y - h y| ≤ η := by
    intro y
    have hint_φ : Integrable φ volume := b.integrable_normed
    have hint_prod : Integrable (fun t => φ t * h (y - t)) volume := by
      obtain ⟨Mh, hMh⟩ := hh_comp.exists_bound_of_continuous hh_cont
      refine (hint_φ.bdd_mul (hh_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun t => hMh (y - t))).congr
        (Eventually.of_forall fun t => by simp [mul_comm])
    have hdiff_eq : g y - h y = ∫ t, φ t * (h (y - t) - h y) := by
      have hg_eq : g y = ∫ t, φ t * h (y - t) := rfl
      rw [hg_eq]
      have hconst : h y = ∫ t, φ t * h y := by
        rw [integral_mul_const, hφ_int1, one_mul]
      conv_lhs => rw [hconst]
      rw [← integral_sub hint_prod (hint_φ.mul_const (h y))]
      congr 1; ext t; ring
    rw [hdiff_eq]
    calc |∫ t, φ t * (h (y - t) - h y)|
        ≤ ∫ t, |φ t * (h (y - t) - h y)| := abs_integral_le_integral_abs
      _ ≤ ∫ t, φ t * η := by
          have hint_sub : Integrable (fun t => φ t * (h (y - t) - h y)) volume := by
            have heq : (fun t => φ t * (h (y - t) - h y)) =
                fun t => φ t * h (y - t) - φ t * h y := by ext t; ring
            rw [heq]; exact hint_prod.sub (hint_φ.mul_const (h y))
          apply integral_mono hint_sub.abs (hint_φ.mul_const η)
          intro t
          change |φ t * (h (y - t) - h y)| ≤ φ t * η
          rw [abs_mul, abs_of_nonneg (hφ_nn t)]
          by_cases ht : |t| < r
          · apply mul_le_mul_of_nonneg_left _ (hφ_nn t)
            have hd : dist (y - t) y < r0 := by
              rw [Real.dist_eq, show y - t - y = -t by ring, abs_neg]
              exact lt_trans ht hr_lt_r0
            have hdist := hr0 hd
            rw [Real.dist_eq] at hdist
            exact hdist.le
          · rw [hφ_supp t (not_lt.1 ht), zero_mul, zero_mul]
      _ = η := by rw [integral_mul_const, hφ_int1, one_mul]
  have hg_dist_sq : ∫ y in Icc lo hi, (h y - g y) ^ 2 ≤ (ε / 3) ^ 2 := by
    have h1 : ∫ y in Icc lo hi, (h y - g y) ^ 2 ≤ ∫ _y in Icc lo hi, η ^ 2 := by
      have hint_const : IntegrableOn (fun _ : ℝ => η ^ 2) (Icc lo hi) volume :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      apply setIntegral_mono_on ((hh_cont.sub hg_smooth.continuous).pow 2).integrableOn_Icc
        hint_const measurableSet_Icc
      intro y _
      have hab : |h y - g y| ≤ η := by rw [abs_sub_comm]; exact hg_unif y
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
      rwa [sq_abs] at hsq
    calc ∫ y in Icc lo hi, (h y - g y) ^ 2
        ≤ ∫ _y in Icc lo hi, η ^ 2 := h1
      _ = (hi - lo) * η ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hlo.le]
      _ = (ε / 3) ^ 2 := by
          dsimp [η]; rw [div_pow, mul_pow, sq_sqrt hlen_pos.le]; field_simp
  -- Step 4: Combine the 3 `L²` errors.
  refine ⟨g, δ, hδ_pos, by linarith, hg_smooth, hg_supp, ?_⟩
  rw [intervalIntegral.integral_of_le hlo.le, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have ha_L2 : MemLp (fun y => f y - fδ y) 2 (volume.restrict (Icc lo hi)) :=
    hf.sub (hfδ_memLp.mono_measure Measure.restrict_le_self)
  have hb_L2 : MemLp (fun y => fδ y - h y) 2 (volume.restrict (Icc lo hi)) :=
    (hfδ_memLp.mono_measure Measure.restrict_le_self).sub
      (memLp_two_of_continuousOn_Icc hh_cont.continuousOn)
  have hc_L2 : MemLp (fun y => h y - g y) 2 (volume.restrict (Icc lo hi)) :=
    memLp_two_of_continuousOn_Icc (hh_cont.sub hg_smooth.continuous).continuousOn
  have hab : ∫ y in Icc lo hi, (f y - h y) ^ 2 ≤ (ε / 3 + ε / 3) ^ 2 := by
    have hfun : (fun y => (f y - h y) ^ 2) = fun y => ((f y - fδ y) + (fδ y - h y)) ^ 2 := by
      ext y; ring
    rw [hfun]
    exact integral_add_sq_le_Icc ha_L2 hb_L2 (by positivity) (by positivity) htrunc_le hh_dist_sq
  have hab_L2 : MemLp (fun y => f y - h y) 2 (volume.restrict (Icc lo hi)) := by
    have hfun : (fun y => f y - h y) = fun y => (f y - fδ y) + (fδ y - h y) := by ext y; ring
    rw [hfun]; exact ha_L2.add hb_L2
  have hfun2 : (fun y => (f y - g y) ^ 2) = fun y => ((f y - h y) + (h y - g y)) ^ 2 := by
    ext y; ring
  rw [hfun2]
  have hfinal := integral_add_sq_le_Icc hab_L2 hc_L2 (by positivity) (by positivity) hab hg_dist_sq
  have hsum : ε / 3 + ε / 3 + ε / 3 = ε := by ring
  rwa [hsum] at hfinal

/-! ### 2. Exact `L²` norm on `Ran 𝒫` (`ranP`) -/

/-- Extend a coefficient vector on `↥Ap` by `0` outside `Ap`. -/
def extCoeff (Ap : Finset ℕ) (a : ↥Ap → ℝ) (n : ℕ) : ℝ :=
  if hn : n ∈ Ap then a ⟨n, hn⟩ else 0

lemma extCoeff_mem (Ap : Finset ℕ) (a : ↥Ap → ℝ) {n : ℕ} (hn : n ∈ Ap) :
    extCoeff Ap a n = a ⟨n, hn⟩ := by
  simp [extCoeff, hn]

/-- Mode weight `w_n = π N (‖q_n‖² + ‖P_n‖²)` in the `L²(cylMeasure N S.P)` norm of `ranP`. -/
def modeWeight (S : Shear) (lamf : ℝ) (N : ℕ) (n : ℕ) : ℝ :=
  π * (N : ℝ) * (S.ip (S.qOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0) +
    S.ip (S.pOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0))

/-- Exact `L²(cylMeasure N S.P)` norm of `ranP S lamf N Ap α β` on `a : ↥Ap → ℝ × ℝ`. -/
def ranPNorm (S : Shear) (lamf : ℝ) (N : ℕ) (Ap : Finset ℕ) (a : ↥Ap → ℝ × ℝ) : ℝ :=
  √(∑ n : ↥Ap, modeWeight S lamf N n.1 * ((a n).1 ^ 2 + (a n).2 ^ 2))

private lemma ip_nonneg_of_le {S : Shear} (hlo : S.P.lo ≤ S.P.hi) (f : ℝ → ℝ) : 0 ≤ S.ip f f := by
  unfold Shear.ip
  exact mul_nonneg zero_le_two (intervalIntegral.integral_nonneg hlo fun _ _ => mul_self_nonneg _)

private lemma ip_cs_of_L2 {S : Shear} (hlo : S.P.lo ≤ S.P.hi) {f g : ℝ → ℝ}
    (hf : S.L2 f) (hg : S.L2 g) :
    |S.ip f g| ≤ √(S.ip f f) * √(S.ip g g) := by
  have hff : 0 ≤ S.ip f f := ip_nonneg_of_le hlo f
  have hgg : 0 ≤ S.ip g g := ip_nonneg_of_le hlo g
  have hff_iv : IntervalIntegrable (fun y => f y * f y) volume S.P.lo S.P.hi :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlo).2 (hf.integrable_mul hf)
  have hgg_iv : IntervalIntegrable (fun y => g y * g y) volume S.P.lo S.P.hi :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlo).2 (hg.integrable_mul hg)
  have hfg_iv : IntervalIntegrable (fun y => f y * g y) volume S.P.lo S.P.hi :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlo).2 (hf.integrable_mul hg)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * S.ip f f + 2 * t * S.ip f g + S.ip g g := by
    intro t
    have hnn : 0 ≤ S.ip (fun y => t * f y + g y) (fun y => t * f y + g y) := ip_nonneg_of_le hlo _
    have hexp : S.ip (fun y => t * f y + g y) (fun y => t * f y + g y) =
        t ^ 2 * S.ip f f + 2 * t * S.ip f g + S.ip g g := by
      unfold Shear.ip
      have hfun : (fun y => (t * f y + g y) * (t * f y + g y)) =
          fun y => t ^ 2 * (f y * f y) + (2 * t * (f y * g y) + g y * g y) := by ext y; ring
      rw [hfun, intervalIntegral.integral_add (hff_iv.const_mul _)
          ((hfg_iv.const_mul _).add hgg_iv),
        intervalIntegral.integral_add (hfg_iv.const_mul _) hgg_iv,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    linarith
  have hdisc : S.ip f g ^ 2 ≤ S.ip f f * S.ip g g := by
    by_cases hf0 : S.ip f f = 0
    · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * S.ip f g + S.ip g g := fun t => by
        have := hquad t; rw [hf0, mul_zero, zero_add] at this; exact this
      have hfg0 : S.ip f g = 0 := by
        by_contra hne
        have := hlin (-(S.ip g g + 1) / (2 * S.ip f g))
        have heq : 2 * (-(S.ip g g + 1) / (2 * S.ip f g)) * S.ip f g + S.ip g g = -1 := by
          field_simp; ring
        linarith
      rw [hfg0, zero_pow (by norm_num), hf0, zero_mul]
    · have hfpos : 0 < S.ip f f := lt_of_le_of_ne hff (Ne.symm hf0)
      have := hquad (-S.ip f g / S.ip f f)
      have h1 : (-S.ip f g / S.ip f f) ^ 2 * S.ip f f + 2 * (-S.ip f g / S.ip f f) * S.ip f g +
          S.ip g g = (S.ip f f * S.ip g g - S.ip f g ^ 2) / S.ip f f := by field_simp; ring
      rw [h1, div_nonneg_iff] at this
      rcases this with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith
  have hsq : |S.ip f g| ^ 2 ≤ (√(S.ip f f) * √(S.ip g g)) ^ 2 := by
    rw [sq_abs, mul_pow, sq_sqrt hff, sq_sqrt hgg]; exact hdisc
  exact le_of_sq_le_sq hsq (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))

lemma isCritical_of_mem_ApOK {S : Shear} {lv : Level} {lamf : ℝ}
    {q Pv : ℝ → ℝ} {N : ℕ} {Ap : Finset ℕ} (hL : 0 < lv.L) (hT : Tuned S lv.L lamf q Pv)
    (hN : 1 ≤ N) (hAp : ApOK S lv lamf N Ap) {n : ℕ} (hn : n ∈ Ap) :
    S.IsCritical (lamf * n / N) 0
      (S.zOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hlamf_pos : 0 < lamf := by linarith [hT.near, hT.lt]
  obtain ⟨hn1, hsig_ge⟩ := hAp n hn
  have hκ_pos : 0 < lamf * (n : ℝ) / (N : ℝ) := by
    have : (0 : ℝ) < n := Nat.cast_pos.2 (by omega); positivity
  have hh_pos : 0 < lv.h lamf := by unfold Level.h; positivity
  have hsig_pos : 0 < S.sigma (lamf * n / N) 0 := lt_of_lt_of_le hh_pos hsig_ge
  have hex : ∃ z qn Pn, S.IsCritical (lamf * n / N) 0 z qn Pn := by
    by_contra hno
    open Classical in
    have hz0 : S.zOf (lamf * n / N) 0 = 0 := by
      unfold Shear.zOf; exact dite_eq_right_iff.2 (fun h => absurd h hno)
    have hs0 : S.sigma (lamf * n / N) 0 = 0 := by unfold Shear.sigma; rw [hz0, mul_zero]
    linarith
  exact S.isCritical_choice (lamf * n / N) 0 hex

lemma modeWeight_pos {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {lv : Level} {lamf : ℝ}
    {q Pv : ℝ → ℝ} {N : ℕ} {Ap : Finset ℕ} (hL : 0 < lv.L) (hT : Tuned S lv.L lamf q Pv)
    (hN : 1 ≤ N) (hAp : ApOK S lv lamf N Ap) {n : ℕ} (hn : n ∈ Ap) :
    0 < modeWeight S lamf N n := by
  have hlo : S.P.lo ≤ S.P.hi := hS.strip.lo_lt_hi.le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hcr := isCritical_of_mem_ApOK hL hT hN hAp hn
  have huL2 : S.L2 S.u := by
    unfold Shear.L2 Shear.u
    exact memLp_two_of_continuousOn_Icc (hS.strip.φ_smooth.continuous.div_const _).continuousOn
  have hu1 : S.ip S.u S.u = 1 := by
    unfold Shear.ip Shear.u Profile.normSqφ
    have hnorm_pos : 0 < ∫ y in S.P.lo..S.P.hi, S.P.φ y ^ 2 := by
      have hpos_E := hS.strip.φ_pos
      have hcont : ContinuousOn (fun y => S.P.φ y ^ 2) (Icc S.P.lo S.P.hi) :=
        (hS.strip.φ_smooth.continuous.pow 2).continuousOn
      have hlt : S.P.lo < S.P.hi := hS.strip.lo_lt_hi
      have hmid_mem : (S.P.lo + S.P.hi) / 2 ∈ Ioo S.P.lo S.P.hi := ⟨by linarith, by linarith⟩
      have hmid_pos : 0 < S.P.φ ((S.P.lo + S.P.hi) / 2) ^ 2 :=
        sq_pos_of_pos (hpos_E _ hmid_mem)
      exact intervalIntegral.integral_pos hlt hcont (fun _ _ => sq_nonneg _)
        ⟨_, ⟨hmid_mem.1.le, hmid_mem.2.le⟩, hmid_pos⟩
    have h2pos : 0 < 2 * ∫ y in S.P.lo..S.P.hi, S.P.φ y ^ 2 := by positivity
    have hfun : (fun y => S.P.φ y / √(2 * ∫ t in S.P.lo..S.P.hi, S.P.φ t ^ 2) *
        (S.P.φ y / √(2 * ∫ t in S.P.lo..S.P.hi, S.P.φ t ^ 2))) =
        fun y => (2 * ∫ t in S.P.lo..S.P.hi, S.P.φ t ^ 2)⁻¹ * S.P.φ y ^ 2 := by
      ext y; rw [div_mul_div_comm, mul_self_sqrt h2pos.le, sq, div_eq_inv_mul]
    rw [hfun, intervalIntegral.integral_const_mul]
    field_simp
  have hqq_pos : 0 < S.ip (S.qOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0) := by
    have hcs := ip_cs_of_L2 hlo huL2 hcr.q_L2
    rw [hu1, sqrt_one, one_mul] at hcs
    have hpos_sqrt : 0 < √(S.ip (S.qOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0)) :=
      lt_of_lt_of_le (lt_of_lt_of_le hcr.sign (le_abs_self _)) hcs
    exact sqrt_pos.1 hpos_sqrt
  have hPP_nn : 0 ≤ S.ip (S.pOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0) :=
    ip_nonneg_of_le hlo _
  unfold modeWeight
  have hpi : 0 < π := pi_pos
  positivity

/-- Helper: `S.P.E = Icc (-hi) (-lo) ∪ Icc lo hi` (disjoint) when `0 < P.lo`. -/
private lemma profile_E_eq_union {P : Profile} (hlo_pos : 0 < P.lo) :
    P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := by
  ext y; simp only [Profile.E, mem_ofPred_eq, mem_union, mem_Icc]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]; exact ⟨Or.inr, fun h => h.elim (fun h1 => by linarith) id⟩
  · rw [abs_of_nonpos hy]
    exact ⟨fun h => Or.inl ⟨by linarith, by linarith⟩,
      fun h => h.elim (fun h1 => ⟨by linarith, by linarith⟩) (fun h2 => by linarith)⟩

/-- Helper: `setIntegral` over `P.E` splits into `y < 0` and `y > 0` parts. -/
private lemma setIntegral_E_eq_sum_pos {P : Profile} (hlo_pos : 0 < P.lo) (hlo_le : P.lo ≤ P.hi)
    {g : ℝ → ℝ} (hg_pos : IntegrableOn g (Icc P.lo P.hi))
    (hg_neg : IntegrableOn (fun y => g (-y)) (Icc P.lo P.hi)) :
    (∫ y in P.E, g y) = (∫ y in P.lo..P.hi, g (-y)) + (∫ y in P.lo..P.hi, g y) := by
  have hdisj : Disjoint (Icc (-P.hi) (-P.lo)) (Icc P.lo P.hi) :=
    Set.disjoint_left.2 fun _ h1 h2 => by linarith [h1.2, h2.1]
  have hmp : MeasurePreserving Neg.neg (volume.restrict (Icc (-P.hi) (-P.lo)))
      (volume.restrict (Icc P.lo P.hi)) := by
    have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (s := Icc P.lo P.hi) measurableSet_Icc
    have hpre : Neg.neg ⁻¹' Icc P.lo P.hi = Icc (-P.hi) (-P.lo) := by
      ext y; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rwa [hpre] at h1
  have hg_neg' : IntegrableOn g (Icc (-P.hi) (-P.lo)) := by
    have h2 : Integrable (fun y => g (- -y)) (volume.restrict (Icc (-P.hi) (-P.lo))) :=
      memLp_one_iff_integrable.1 ((memLp_one_iff_integrable.2 hg_neg).comp_measurePreserving hmp)
    exact h2.congr (Eventually.of_forall fun y => by simp)
  rw [profile_E_eq_union hlo_pos, setIntegral_union hdisj measurableSet_Icc hg_neg' hg_pos,
    ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by linarith : -P.hi ≤ -P.lo),
    ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le hlo_le,
    ← intervalIntegral.integral_comp_neg]

/-- Integral over `P.E` of `(A * q |y| + B * sign y * Pv |y|)²`. -/
private lemma setIntegral_E_even_odd_sq {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {q Pv : ℝ → ℝ} (hq : S.L2 q) (hPv : S.L2 Pv) (A B : ℝ) :
    (∫ y in S.P.E, (A * q |y| + B * (Real.sign y * Pv |y|)) ^ 2) =
      A ^ 2 * S.ip q q + B ^ 2 * S.ip Pv Pv := by
  have hlo_pos : 0 < S.P.lo := hS.strip.lo_pos
  have hlo_le : S.P.lo ≤ S.P.hi := hS.strip.lo_lt_hi.le
  have hq2 : IntegrableOn (fun y => q y ^ 2) (Icc S.P.lo S.P.hi) volume :=
    (memLp_two_iff_integrable_sq hq.aestronglyMeasurable).1 hq
  have hP2 : IntegrableOn (fun y => Pv y ^ 2) (Icc S.P.lo S.P.hi) volume :=
    (memLp_two_iff_integrable_sq hPv.aestronglyMeasurable).1 hPv
  have hqP : IntegrableOn (fun y => q y * Pv y) (Icc S.P.lo S.P.hi) volume :=
    hq.integrable_mul hPv
  have hpos_eq : ∀ y ∈ Icc S.P.lo S.P.hi,
      (A * q |y| + B * (Real.sign y * Pv |y|)) ^ 2 =
        A ^ 2 * q y ^ 2 + 2 * A * B * (q y * Pv y) + B ^ 2 * Pv y ^ 2 := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hlo_pos hy.1
    rw [abs_of_pos hy_pos, Real.sign_of_pos hy_pos, one_mul]; ring
  have hneg_eq : ∀ y ∈ Icc S.P.lo S.P.hi,
      (A * q |-y| + B * (Real.sign (-y) * Pv |-y|)) ^ 2 =
        A ^ 2 * q y ^ 2 - 2 * A * B * (q y * Pv y) + B ^ 2 * Pv y ^ 2 := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hlo_pos hy.1
    rw [abs_neg, abs_of_pos hy_pos, Real.sign_neg, Real.sign_of_pos hy_pos]; ring
  have hint_pos : IntegrableOn (fun y => (A * q |y| + B * (Real.sign y * Pv |y|)) ^ 2)
      (Icc S.P.lo S.P.hi) volume :=
    IntegrableOn.congr_fun
      (((hq2.const_mul (A ^ 2)).add (hqP.const_mul (2 * A * B))).add (hP2.const_mul (B ^ 2)))
      (fun y hy => (hpos_eq y hy).symm) measurableSet_Icc
  have hint_neg : IntegrableOn (fun y => (A * q |-y| + B * (Real.sign (-y) * Pv |-y|)) ^ 2)
      (Icc S.P.lo S.P.hi) volume :=
    IntegrableOn.congr_fun
      (((hq2.const_mul (A ^ 2)).sub (hqP.const_mul (2 * A * B))).add (hP2.const_mul (B ^ 2)))
      (fun y hy => (hneg_eq y hy).symm) measurableSet_Icc
  rw [setIntegral_E_eq_sum_pos hlo_pos hlo_le hint_pos hint_neg]
  have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hlo_le).2 hint_neg
  have h2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hlo_le).2 hint_pos
  rw [← intervalIntegral.integral_add h1 h2]
  have hcongr : ∫ y in S.P.lo..S.P.hi,
      ((A * q |-y| + B * (Real.sign (-y) * Pv |-y|)) ^ 2 +
        (A * q |y| + B * (Real.sign y * Pv |y|)) ^ 2) =
      ∫ y in S.P.lo..S.P.hi, (2 * A ^ 2 * (q y * q y) + 2 * B ^ 2 * (Pv y * Pv y)) := by
    apply intervalIntegral.integral_congr
    intro y hy; rw [uIcc_of_le hlo_le] at hy; dsimp only; rw [hneg_eq y hy, hpos_eq y hy]; ring
  rw [hcongr]
  have hqq_iv : IntervalIntegrable (fun y => q y * q y) volume S.P.lo S.P.hi :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlo_le).2 (hq.integrable_mul hq)
  have hPP_iv : IntervalIntegrable (fun y => Pv y * Pv y) volume S.P.lo S.P.hi :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlo_le).2 (hPv.integrable_mul hPv)
  rw [intervalIntegral.integral_add (hqq_iv.const_mul _) (hPP_iv.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  unfold Shear.ip; ring

/-- Helper: if `g ∈ L²([lo, hi])`, then `y ↦ g |y|` and `y ↦ sign y * g |y|` are in `L²(P.E)`. -/
private lemma memLp_abs_on_E {P : Profile} (hlo_pos : 0 < P.lo) (_hlo_le : P.lo ≤ P.hi)
    {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Icc P.lo P.hi))) :
    MemLp (fun y => g |y|) 2 (volume.restrict P.E) ∧
    MemLp (fun y => Real.sign y * g |y|) 2 (volume.restrict P.E) := by
  have hmp : MeasurePreserving Neg.neg (volume.restrict (Icc (-P.hi) (-P.lo)))
      (volume.restrict (Icc P.lo P.hi)) := by
    have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (s := Icc P.lo P.hi) measurableSet_Icc
    have hpre : Neg.neg ⁻¹' Icc P.lo P.hi = Icc (-P.hi) (-P.lo) := by
      ext y; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rwa [hpre] at h1
  have hpos_meas : AEStronglyMeasurable (fun y => g |y|) (volume.restrict (Icc P.lo P.hi)) :=
    hg.aestronglyMeasurable.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [abs_of_pos (lt_of_lt_of_le hlo_pos hy.1)])
  have hneg_meas : AEStronglyMeasurable (fun y => g |y|) (volume.restrict (Icc (-P.hi) (-P.lo))) :=
    (hg.comp_measurePreserving hmp).aestronglyMeasurable.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      simp only [Function.comp_apply]
      rw [abs_of_neg (by linarith [hy.2, hlo_pos])])
  have hmeas_abs : AEStronglyMeasurable (fun y => g |y|) (volume.restrict P.E) := by
    rw [profile_E_eq_union hlo_pos]
    exact aestronglyMeasurable_union_iff.2 ⟨hneg_meas, hpos_meas⟩
  have hg2 : IntegrableOn (fun y => g y ^ 2) (Icc P.lo P.hi) volume :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).1 hg
  have hsq_pos : IntegrableOn (fun y => g |y| ^ 2) (Icc P.lo P.hi) volume :=
    IntegrableOn.congr_fun hg2
      (fun y hy => by rw [abs_of_pos (lt_of_lt_of_le hlo_pos hy.1)]) measurableSet_Icc
  have hsq_neg : IntegrableOn (fun y => g |y| ^ 2) (Icc (-P.hi) (-P.lo)) volume :=
    IntegrableOn.congr_fun
      (memLp_one_iff_integrable.1 ((memLp_one_iff_integrable.2 hg2).comp_measurePreserving hmp))
      (fun y hy => by
        change g (-y) ^ 2 = g |y| ^ 2
        rw [abs_of_neg (by linarith [hy.2, hlo_pos])]) measurableSet_Icc
  have hsq_E : IntegrableOn (fun y => g |y| ^ 2) P.E volume := by
    rw [profile_E_eq_union hlo_pos]; exact hsq_neg.union hsq_pos
  have hmem_abs : MemLp (fun y => g |y|) 2 (volume.restrict P.E) :=
    (memLp_two_iff_integrable_sq hmeas_abs).2 hsq_E
  have hsign_meas : AEStronglyMeasurable (fun y => Real.sign y * g |y|) (volume.restrict P.E) := by
    rw [profile_E_eq_union hlo_pos]
    refine aestronglyMeasurable_union_iff.2 ⟨?_, ?_⟩
    · exact hneg_meas.neg.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        change -g |y| = Real.sign y * g |y|
        rw [Real.sign_of_neg (by linarith [hy.2, hlo_pos])]; ring)
    · exact hpos_meas.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        rw [Real.sign_of_pos (lt_of_lt_of_le hlo_pos hy.1), one_mul])
  have hsq_sign : IntegrableOn (fun y => (Real.sign y * g |y|) ^ 2) P.E volume := by
    refine IntegrableOn.congr_fun hsq_E (fun y hy => ?_) (measurableSet_E P)
    have hne : y ≠ 0 := by
      intro h0; subst h0
      have hlo0 : P.lo ≤ |(0 : ℝ)| := hy.1
      rw [abs_zero] at hlo0; linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Real.sign_of_neg hlt]; ring
    · rw [Real.sign_of_pos hgt]; ring
  exact ⟨hmem_abs, (memLp_two_iff_integrable_sq hsign_meas).2 hsq_sign⟩

/-- General `L²(cylMeasure)` norm squared of any finite `ranP`-type sum
`∑ n ∈ Ap, ((α_n g_n(|y|) - β_n sign y h_n(|y|)) cos(nx/N) - (β_n g_n(|y|) + α_n sign y h_n(|y|)) sin(nx/N))`. -/
private lemma trigSum_ranP_memLp_and_L2 {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N : ℕ} (hN : 1 ≤ N) {Ap : Finset ℕ} (hAp : ∀ n ∈ Ap, 1 ≤ n)
    (g h : ℕ → ℝ → ℝ) (hg : ∀ n ∈ Ap, S.L2 (g n)) (hh : ∀ n ∈ Ap, S.L2 (h n))
    (α β : ℕ → ℝ) :
    let F : ℝ × ℝ → ℝ := fun p =>
      ∑ n ∈ Ap,
        ((α n * g n |p.2| - β n * (Real.sign p.2 * h n |p.2|)) * cos (n * p.1 / N) -
          (β n * g n |p.2| + α n * (Real.sign p.2 * h n |p.2|)) * sin (n * p.1 / N))
    MemLp F 2 (cylMeasure N S.P) ∧
    (∫ p, F p ^ 2 ∂(cylMeasure N S.P)) =
      π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2) * (S.ip (g n) (g n) + S.ip (h n) (h n)) := by
  intro F
  have hlo_pos : 0 < S.P.lo := hS.strip.lo_pos
  have hlo_le : S.P.lo ≤ S.P.hi := hS.strip.lo_lt_hi.le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h2piN_nn : 0 ≤ 2 * π * (N : ℝ) := by positivity
  -- Show `F` is in `L²(cylMeasure N S.P)` term by term.
  have hterm_memLp : ∀ n ∈ Ap,
      MemLp (fun p : ℝ × ℝ =>
        (α n * g n |p.2| - β n * (Real.sign p.2 * h n |p.2|)) * cos (n * p.1 / N) -
          (β n * g n |p.2| + α n * (Real.sign p.2 * h n |p.2|)) * sin (n * p.1 / N))
        2 (cylMeasure N S.P) := by
    intro n hn
    have hgE := (memLp_abs_on_E hlo_pos hlo_le (hg n hn)).1
    have hhE := (memLp_abs_on_E hlo_pos hlo_le (hh n hn)).2
    have hcoeff1 : MemLp (fun y => α n * g n |y| - β n * (Real.sign y * h n |y|)) 2
        (volume.restrict S.P.E) := (hgE.const_mul _).sub (hhE.const_mul _)
    have hcoeff2 : MemLp (fun y => β n * g n |y| + α n * (Real.sign y * h n |y|)) 2
        (volume.restrict S.P.E) := (hgE.const_mul _).add (hhE.const_mul _)
    have hlift : ∀ (u v : ℝ → ℝ), Continuous u →
        MemLp v 2 (volume.restrict S.P.E) →
        MemLp (fun p : ℝ × ℝ => v p.2 * u p.1) 2 (cylMeasure N S.P) := by
      intro u v hu hv
      have hu_mem : MemLp u 2 (volume.restrict (Ioc 0 (2 * π * N))) :=
        (memLp_two_of_continuousOn_Icc hu.continuousOn).mono_measure
          (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => v p.2 * u p.1) (cylMeasure N S.P) :=
        (hv.aestronglyMeasurable.comp_snd).mul (hu_mem.aestronglyMeasurable.comp_fst)
      have hsq_u : Integrable (fun x => u x ^ 2) (volume.restrict (Ioc 0 (2 * π * N))) :=
        (memLp_two_iff_integrable_sq hu_mem.aestronglyMeasurable).1 hu_mem
      have hsq_v : Integrable (fun y => v y ^ 2) (volume.restrict S.P.E) :=
        (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).1 hv
      have hprod : Integrable (fun p : ℝ × ℝ => u p.1 ^ 2 * v p.2 ^ 2) (cylMeasure N S.P) :=
        hsq_u.mul_prod hsq_v
      have hsq_int : Integrable (fun p : ℝ × ℝ => (v p.2 * u p.1) ^ 2) (cylMeasure N S.P) :=
        hprod.congr (Eventually.of_forall fun p => by dsimp only; ring)
      exact (memLp_two_iff_integrable_sq hmeas).2 hsq_int
    exact (hlift (fun x => cos (n * x / N)) _ (by fun_prop) hcoeff1).sub
      (hlift (fun x => sin (n * x / N)) _ (by fun_prop) hcoeff2)
  have hF_memLp : MemLp F 2 (cylMeasure N S.P) := by
    have hsum_memLp : ∀ s : Finset ℕ, (∀ n ∈ s,
        MemLp (fun p : ℝ × ℝ =>
          (α n * g n |p.2| - β n * (Real.sign p.2 * h n |p.2|)) * cos (n * p.1 / N) -
            (β n * g n |p.2| + α n * (Real.sign p.2 * h n |p.2|)) * sin (n * p.1 / N))
          2 (cylMeasure N S.P)) →
        MemLp (fun p : ℝ × ℝ => ∑ n ∈ s,
          ((α n * g n |p.2| - β n * (Real.sign p.2 * h n |p.2|)) * cos (n * p.1 / N) -
            (β n * g n |p.2| + α n * (Real.sign p.2 * h n |p.2|)) * sin (n * p.1 / N)))
          2 (cylMeasure N S.P) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; exact (MemLp.zero : MemLp (fun _ : ℝ × ℝ => (0 : ℝ)) 2 (cylMeasure N S.P))
      | @insert a s ha ih =>
        intro hs
        have heq : (fun p : ℝ × ℝ => ∑ n ∈ insert a s,
            ((α n * g n |p.2| - β n * (Real.sign p.2 * h n |p.2|)) * cos (n * p.1 / N) -
              (β n * g n |p.2| + α n * (Real.sign p.2 * h n |p.2|)) * sin (n * p.1 / N))) =
            fun p =>
              ((α a * g a |p.2| - β a * (Real.sign p.2 * h a |p.2|)) * cos (a * p.1 / N) -
                (β a * g a |p.2| + α a * (Real.sign p.2 * h a |p.2|)) * sin (a * p.1 / N)) +
              ∑ n ∈ s,
                ((α n * g n |p.2| - β n * (Real.sign p.2 * h n |p.2|)) * cos (n * p.1 / N) -
                  (β n * g n |p.2| + α n * (Real.sign p.2 * h n |p.2|)) * sin (n * p.1 / N)) := by
          ext p; rw [Finset.sum_insert ha]
        rw [heq]
        exact (hs a (Finset.mem_insert_self a s)).add
          (ih fun n hn => hs n (Finset.mem_insert_of_mem hn))
    exact hsum_memLp Ap hterm_memLp
  have hF2_int : Integrable (fun p => F p ^ 2) (cylMeasure N S.P) :=
    (memLp_two_iff_integrable_sq hF_memLp.aestronglyMeasurable).1 hF_memLp
  refine ⟨hF_memLp, ?_⟩
  -- Apply Fubini (`integral_prod_symm`) and `PassageAux.integral_sq_trigSum` in `x`!
  unfold cylMeasure at hF2_int ⊢
  rw [integral_prod_symm _ hF2_int]
  have hinner : ∀ y : ℝ,
      (∫ x in Ioc (0 : ℝ) (2 * π * N), F (x, y) ^ 2) =
        π * (N : ℝ) * ∑ n ∈ Ap,
          ((α n * g n |y| - β n * (Real.sign y * h n |y|)) ^ 2 +
            (-(β n * g n |y| + α n * (Real.sign y * h n |y|))) ^ 2) := by
    intro y
    rw [← intervalIntegral.integral_of_le h2piN_nn]
    let a_y : ℕ → ℝ := fun n => α n * g n |y| - β n * (Real.sign y * h n |y|)
    let b_y : ℕ → ℝ := fun n => -(β n * g n |y| + α n * (Real.sign y * h n |y|))
    have hEq : (fun x => F (x, y) ^ 2) =
        fun x => (∑ n ∈ Ap, (a_y n * cos (n * x / N) + b_y n * sin (n * x / N))) ^ 2 := by
      ext x; dsimp [F, a_y, b_y]; congr 1
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hEq, PassageAux.integral_sq_trigSum N hN Ap hAp a_y b_y]
  simp_rw [hinner]
  rw [integral_const_mul]
  congr 1
  have hterm_int : ∀ n ∈ Ap,
      IntegrableOn (fun y => (α n * g n |y| - β n * (Real.sign y * h n |y|)) ^ 2 +
        (-(β n * g n |y| + α n * (Real.sign y * h n |y|))) ^ 2) S.P.E volume := by
    intro n hn
    have hgE := (memLp_abs_on_E hlo_pos hlo_le (hg n hn)).1
    have hhE := (memLp_abs_on_E hlo_pos hlo_le (hh n hn)).2
    have h1 := (hgE.const_mul (α n)).sub (hhE.const_mul (β n))
    have h2 := ((hgE.const_mul (β n)).add (hhE.const_mul (α n))).neg
    exact ((memLp_two_iff_integrable_sq h1.aestronglyMeasurable).1 h1).add
      ((memLp_two_iff_integrable_sq h2.aestronglyMeasurable).1 h2)
  have hint_sum_eq : ∀ s : Finset ℕ, (∀ n ∈ s,
      IntegrableOn (fun y => (α n * g n |y| - β n * (Real.sign y * h n |y|)) ^ 2 +
        (-(β n * g n |y| + α n * (Real.sign y * h n |y|))) ^ 2) S.P.E volume) →
      (∫ y in S.P.E, ∑ n ∈ s,
        ((α n * g n |y| - β n * (Real.sign y * h n |y|)) ^ 2 +
          (-(β n * g n |y| + α n * (Real.sign y * h n |y|))) ^ 2)) =
      ∑ n ∈ s, ∫ y in S.P.E,
        ((α n * g n |y| - β n * (Real.sign y * h n |y|)) ^ 2 +
          (-(β n * g n |y| + α n * (Real.sign y * h n |y|))) ^ 2) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs
      have hsum_int : IntegrableOn (fun y => ∑ n ∈ s,
          ((α n * g n |y| - β n * (Real.sign y * h n |y|)) ^ 2 +
            (-(β n * g n |y| + α n * (Real.sign y * h n |y|))) ^ 2)) S.P.E volume := by
        have haux : ∀ t : Finset ℕ, (∀ n ∈ t,
            IntegrableOn (fun y => (α n * g n |y| - β n * (Real.sign y * h n |y|)) ^ 2 +
              (-(β n * g n |y| + α n * (Real.sign y * h n |y|))) ^ 2) S.P.E volume) →
            IntegrableOn (fun y => ∑ n ∈ t,
              ((α n * g n |y| - β n * (Real.sign y * h n |y|)) ^ 2 +
                (-(β n * g n |y| + α n * (Real.sign y * h n |y|))) ^ 2)) S.P.E volume := by
          intro t
          induction t using Finset.induction_on with
          | empty => intro _; simp
          | @insert b t hb iht =>
            intro ht
            have heq : (fun y => ∑ n ∈ insert b t,
                ((α n * g n |y| - β n * (Real.sign y * h n |y|)) ^ 2 +
                  (-(β n * g n |y| + α n * (Real.sign y * h n |y|))) ^ 2)) =
                fun y =>
                  ((α b * g b |y| - β b * (Real.sign y * h b |y|)) ^ 2 +
                    (-(β b * g b |y| + α b * (Real.sign y * h b |y|))) ^ 2) +
                  ∑ n ∈ t,
                    ((α n * g n |y| - β n * (Real.sign y * h n |y|)) ^ 2 +
                      (-(β n * g n |y| + α n * (Real.sign y * h n |y|))) ^ 2) := by
              ext y; rw [Finset.sum_insert hb]
            rw [heq]
            exact (ht b (Finset.mem_insert_self b t)).add
              (iht fun n hn => ht n (Finset.mem_insert_of_mem hn))
        exact haux s fun n hn => hs n (Finset.mem_insert_of_mem hn)
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hs a (Finset.mem_insert_self a s)) hsum_int,
        ih fun n hn => hs n (Finset.mem_insert_of_mem hn)]
  rw [hint_sum_eq Ap hterm_int]
  refine Finset.sum_congr rfl fun n hn => ?_
  have h1 := setIntegral_E_even_odd_sq hS (hg n hn) (hh n hn) (α n) (-β n)
  have h2 := setIntegral_E_even_odd_sq hS (hg n hn) (hh n hn) (β n) (α n)
  have h1' : (∫ y in S.P.E, (α n * g n |y| - β n * (Real.sign y * h n |y|)) ^ 2) =
      α n ^ 2 * S.ip (g n) (g n) + β n ^ 2 * S.ip (h n) (h n) := by
    have heq : (fun y => (α n * g n |y| - β n * (Real.sign y * h n |y|)) ^ 2) =
        fun y => (α n * g n |y| + (-β n) * (Real.sign y * h n |y|)) ^ 2 := by ext y; ring
    rw [heq, h1]; ring
  have h2' : (∫ y in S.P.E, (-(β n * g n |y| + α n * (Real.sign y * h n |y|))) ^ 2) =
      β n ^ 2 * S.ip (g n) (g n) + α n ^ 2 * S.ip (h n) (h n) := by
    have heq : (fun y => (-(β n * g n |y| + α n * (Real.sign y * h n |y|))) ^ 2) =
        fun y => (β n * g n |y| + α n * (Real.sign y * h n |y|)) ^ 2 := by ext y; ring
    rw [heq, h2]
  have hgE := (memLp_abs_on_E hlo_pos hlo_le (hg n hn)).1
  have hhE := (memLp_abs_on_E hlo_pos hlo_le (hh n hn)).2
  have hi1 : Integrable (fun y => (α n * g n |y| - β n * (Real.sign y * h n |y|)) ^ 2)
      (volume.restrict S.P.E) :=
    (memLp_two_iff_integrable_sq ((hgE.const_mul (α n)).sub (hhE.const_mul (β n))).aestronglyMeasurable).1
      ((hgE.const_mul (α n)).sub (hhE.const_mul (β n)))
  have hi2 : Integrable (fun y => (-(β n * g n |y| + α n * (Real.sign y * h n |y|))) ^ 2)
      (volume.restrict S.P.E) :=
    (memLp_two_iff_integrable_sq (((hgE.const_mul (β n)).add (hhE.const_mul (α n))).neg).aestronglyMeasurable).1
      (((hgE.const_mul (β n)).add (hhE.const_mul (α n))).neg)
  rw [integral_add hi1 hi2, h1', h2']; ring

/-- `ranP` belongs to `L²(cylMeasure N S.P)` and its exact `L²` norm squared equals
`(ranPNorm S lamf N Ap a)²`. -/
theorem ranP_memLp_and_L2_sq {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {lv : Level} {lamf : ℝ}
    {q Pv : ℝ → ℝ} {N : ℕ} {Ap : Finset ℕ} (hL : 0 < lv.L) (hT : Tuned S lv.L lamf q Pv)
    (hN : 1 ≤ N) (hAp : ApOK S lv lamf N Ap) (a : ↥Ap → ℝ × ℝ) :
    let α := extCoeff Ap (fun n => (a n).1)
    let β := extCoeff Ap (fun n => (a n).2)
    MemLp (ranP S lamf N Ap α β) 2 (cylMeasure N S.P) ∧
    (∫ p, (ranP S lamf N Ap α β p) ^ 2 ∂(cylMeasure N S.P)) =
      (ranPNorm S lamf N Ap a) ^ 2 := by
  intro α β
  have h1 := trigSum_ranP_memLp_and_L2 hS hN (fun n hn => (hAp n hn).1)
    (fun n => S.qOf (lamf * n / N) 0) (fun n => S.pOf (lamf * n / N) 0)
    (fun n hn => (isCritical_of_mem_ApOK hL hT hN hAp hn).q_L2)
    (fun n hn => (isCritical_of_mem_ApOK hL hT hN hAp hn).P_L2) α β
  refine ⟨h1.1, ?_⟩
  have h2 : (∫ p, (ranP S lamf N Ap α β p) ^ 2 ∂(cylMeasure N S.P)) =
      π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2) *
        (S.ip (S.qOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0) +
          S.ip (S.pOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0)) := h1.2
  rw [h2]
  have hsum_nn : 0 ≤ ∑ n : ↥Ap, modeWeight S lamf N n.1 * ((a n).1 ^ 2 + (a n).2 ^ 2) :=
    Finset.sum_nonneg fun n _ => mul_nonneg (modeWeight_pos hS hL hT hN hAp n.2).le (by positivity)
  unfold ranPNorm
  rw [sq_sqrt hsum_nn, Finset.mul_sum, ← Finset.sum_attach Ap]
  refine Finset.sum_congr rfl fun n _ => ?_
  dsimp [α, β, modeWeight]
  rw [extCoeff_mem Ap _ n.2, extCoeff_mem Ap _ n.2]
  ring

/-- Upper bound: `ranP` satisfies `HmLe N S.P 0 (ranP ...) (ranPNorm ...)`. -/
theorem HmLe_ranP_of_ranPNorm {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {lv : Level} {lamf : ℝ}
    {q Pv : ℝ → ℝ} {N : ℕ} {Ap : Finset ℕ} (hL : 0 < lv.L) (hT : Tuned S lv.L lamf q Pv)
    (hN : 1 ≤ N) (hAp : ApOK S lv lamf N Ap) (a : ↥Ap → ℝ × ℝ) :
    HmLe N S.P 0
      (ranP S lamf N Ap (extCoeff Ap (fun n => (a n).1)) (extCoeff Ap (fun n => (a n).2)))
      (ranPNorm S lamf N Ap a) := by
  set α := extCoeff Ap (fun n => (a n).1)
  set β := extCoeff Ap (fun n => (a n).2)
  set F := ranP S lamf N Ap α β
  obtain ⟨hF_L2, hF_sq⟩ := ranP_memLp_and_L2_sq hS hL hT hN hAp a
  have := isFiniteMeasure_cylMeasure N S.P
  refine ⟨hF_L2.integrable one_le_two, ?_⟩
  unfold hmSq
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, min_self]
  have hw : weakL2 N S.P 0 0 F ≤ ENNReal.ofReal (ranPNorm S lamf N Ap a) := by
    unfold weakL2
    apply iSup_le; intro ψ
    apply ENNReal.ofReal_le_ofReal
    have h0 : dxy 0 0 ψ.1 = ψ.1 := funext (dxy_zero_zero ψ.1)
    rw [h0]
    -- Cauchy–Schwarz on `cylMeasure N S.P`:
    have hψ_L2 : MemLp ψ.1 2 (cylMeasure N S.P) := by
      obtain ⟨M, _, hM⟩ := dxy_bdd_on_cyl 0 0 ψ.2.1
      have hsq_int : Integrable (fun q => ψ.1 q ^ 2) (cylMeasure N S.P) := by
        refine Integrable.of_bound (ψ.2.1.1.continuous.pow 2).aestronglyMeasurable (M ^ 2) ?_
        filter_upwards [ae_mem_cylMeasure N S.P] with q hq
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 := hM q hq.1 hq.2; rw [dxy_zero_zero] at h1
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rwa [sq_abs] at h2
      exact (memLp_two_iff_integrable_sq ψ.2.1.1.continuous.aestronglyMeasurable).2 hsq_int
    have hF_int2 : Integrable (fun q => F q ^ 2) (cylMeasure N S.P) :=
      (memLp_two_iff_integrable_sq hF_L2.aestronglyMeasurable).1 hF_L2
    have hψ_int2 : Integrable (fun q => ψ.1 q ^ 2) (cylMeasure N S.P) :=
      (memLp_two_iff_integrable_sq hψ_L2.aestronglyMeasurable).1 hψ_L2
    have hprod_int : Integrable (fun q => F q * ψ.1 q) (cylMeasure N S.P) :=
      hF_L2.integrable_mul hψ_L2
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ q, F q ^ 2 ∂cylMeasure N S.P) +
        2 * t * (∫ q, F q * ψ.1 q ∂cylMeasure N S.P) + ∫ q, ψ.1 q ^ 2 ∂cylMeasure N S.P := by
      intro t
      have hnn : 0 ≤ ∫ q, (t * F q + ψ.1 q) ^ 2 ∂cylMeasure N S.P :=
        integral_nonneg fun _ => sq_nonneg _
      have hexp : (fun q => (t * F q + ψ.1 q) ^ 2) =
          fun q => t ^ 2 * F q ^ 2 + (2 * t * (F q * ψ.1 q) + ψ.1 q ^ 2) := by ext q; ring
      have h23 : Integrable (fun q => 2 * t * (F q * ψ.1 q) + ψ.1 q ^ 2) (cylMeasure N S.P) :=
        (hprod_int.const_mul (2 * t)).add hψ_int2
      rw [hexp, integral_add (hF_int2.const_mul _) h23,
        integral_add (hprod_int.const_mul _) hψ_int2, integral_const_mul, integral_const_mul] at hnn
      linarith
    have hdisc : (∫ q, F q * ψ.1 q ∂cylMeasure N S.P) ^ 2 ≤
        (∫ q, F q ^ 2 ∂cylMeasure N S.P) * (∫ q, ψ.1 q ^ 2 ∂cylMeasure N S.P) := by
      by_cases h0 : ∫ q, F q ^ 2 ∂cylMeasure N S.P = 0
      · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * (∫ q, F q * ψ.1 q ∂cylMeasure N S.P) +
            ∫ q, ψ.1 q ^ 2 ∂cylMeasure N S.P := fun t => by
          have := hquad t; rw [h0, mul_zero, zero_add] at this; exact this
        have hfg0 : ∫ q, F q * ψ.1 q ∂cylMeasure N S.P = 0 := by
          by_contra hne
          have := hlin (-((∫ q, ψ.1 q ^ 2 ∂cylMeasure N S.P) + 1) /
            (2 * ∫ q, F q * ψ.1 q ∂cylMeasure N S.P))
          have heq : 2 * (-((∫ q, ψ.1 q ^ 2 ∂cylMeasure N S.P) + 1) /
              (2 * ∫ q, F q * ψ.1 q ∂cylMeasure N S.P)) * (∫ q, F q * ψ.1 q ∂cylMeasure N S.P) +
              (∫ q, ψ.1 q ^ 2 ∂cylMeasure N S.P) = -1 := by field_simp; ring
          linarith
        rw [hfg0, zero_pow (by norm_num), h0, zero_mul]
      · have hpos : 0 < ∫ q, F q ^ 2 ∂cylMeasure N S.P :=
          lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) (Ne.symm h0)
        have := hquad (-(∫ q, F q * ψ.1 q ∂cylMeasure N S.P) / (∫ q, F q ^ 2 ∂cylMeasure N S.P))
        have h1 : (-(∫ q, F q * ψ.1 q ∂cylMeasure N S.P) / (∫ q, F q ^ 2 ∂cylMeasure N S.P)) ^ 2 *
            (∫ q, F q ^ 2 ∂cylMeasure N S.P) +
            2 * (-(∫ q, F q * ψ.1 q ∂cylMeasure N S.P) / (∫ q, F q ^ 2 ∂cylMeasure N S.P)) *
            (∫ q, F q * ψ.1 q ∂cylMeasure N S.P) + (∫ q, ψ.1 q ^ 2 ∂cylMeasure N S.P) =
            ((∫ q, F q ^ 2 ∂cylMeasure N S.P) * (∫ q, ψ.1 q ^ 2 ∂cylMeasure N S.P) -
              (∫ q, F q * ψ.1 q ∂cylMeasure N S.P) ^ 2) / (∫ q, F q ^ 2 ∂cylMeasure N S.P) := by
          field_simp; ring
        rw [h1, div_nonneg_iff] at this
        rcases this with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
    have hsq : |∫ q, F q * ψ.1 q ∂cylMeasure N S.P| ^ 2 ≤ ranPNorm S lamf N Ap a ^ 2 := by
      rw [sq_abs, ← hF_sq]
      exact hdisc.trans (mul_le_of_le_one_right (integral_nonneg fun _ => sq_nonneg _) ψ.2.2)
    exact le_of_sq_le_sq hsq (sqrt_nonneg _)
  calc weakL2 N S.P 0 0 F ^ 2 ≤ ENNReal.ofReal (ranPNorm S lamf N Ap a) ^ 2 :=
        pow_le_pow_left' hw 2
    _ = ENNReal.ofReal (ranPNorm S lamf N Ap a ^ 2) := (ENNReal.ofReal_pow (sqrt_nonneg _) 2).symm

/-- Lower bound: `HmLe N S.P 0 (ranP ...) A` implies `ranPNorm ... ≤ A` (for `0 ≤ A`).
Proved by approximating each `q_n, P_n ∈ L²([lo, hi])` with `C_c^∞(Ioo lo hi)` functions
(`exists_contDiff_support_Ioo_L2_approx`) to build an explicit `IsTest N S.P` test function. -/
theorem ranPNorm_le_of_HmLe {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {lv : Level} {lamf : ℝ}
    {q Pv : ℝ → ℝ} {N : ℕ} {Ap : Finset ℕ} (hL : 0 < lv.L) (hT : Tuned S lv.L lamf q Pv)
    (hN : 1 ≤ N) (hAp : ApOK S lv lamf N Ap) (a : ↥Ap → ℝ × ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hHm : HmLe N S.P 0
      (ranP S lamf N Ap (extCoeff Ap (fun n => (a n).1)) (extCoeff Ap (fun n => (a n).2))) A) :
    ranPNorm S lamf N Ap a ≤ A := by
  set α := extCoeff Ap (fun n => (a n).1)
  set β := extCoeff Ap (fun n => (a n).2)
  set F := ranP S lamf N Ap α β
  set R : ℝ := ranPNorm S lamf N Ap a
  have hR_nn : 0 ≤ R := sqrt_nonneg _
  rcases eq_or_lt_of_le hR_nn with hR0 | hR_pos
  · rw [← hR0]; exact hA
  -- Show `R ≤ A + ε` for every `ε > 0`.
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hAp_ne : Ap.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hR0 : R = 0 := by
      dsimp [R, ranPNorm]; subst hemp; simp
    linarith
  set η : ℝ := min (R / 2) (ε * R / (2 * (R + A + 1)))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_le_half : η ≤ R / 2 := min_le_left _ _
  have hη_le_eps : η ≤ ε * R / (2 * (R + A + 1)) := min_le_right _ _
  have hlo_pos : 0 < S.P.lo := hS.strip.lo_pos
  have hlo_lt : S.P.lo < S.P.hi := hS.strip.lo_lt_hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  set M_coeff : ℝ := 1 + ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2)
  have hM_pos : 0 < M_coeff := by
    have : 0 ≤ ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2) := Finset.sum_nonneg fun _ _ => by positivity
    linarith
  set τ : ℝ := η / √(4 * π * (N : ℝ) * M_coeff)
  have hτ_pos : 0 < τ := by positivity
  have happrox : ∀ n ∈ Ap, ∃ (gn hn : ℝ → ℝ) (δn : ℝ),
      0 < δn ∧ ContDiff ℝ ∞ gn ∧ ContDiff ℝ ∞ hn ∧
      (∀ y, (y ≤ S.P.lo + δn ∨ S.P.hi - δn ≤ y) → gn y = 0 ∧ hn y = 0) ∧
      (∫ y in S.P.lo..S.P.hi, (S.qOf (lamf * n / N) 0 y - gn y) ^ 2) ≤ τ ^ 2 ∧
      (∫ y in S.P.lo..S.P.hi, (S.pOf (lamf * n / N) 0 y - hn y) ^ 2) ≤ τ ^ 2 := by
    intro n hn
    have hcr := isCritical_of_mem_ApOK hL hT hN hAp hn
    obtain ⟨gn, δ₁, hδ₁, _, hgn_sm, hgn_sup, hgn_bd⟩ :=
      exists_contDiff_support_Ioo_L2_approx hlo_lt hcr.q_L2 hτ_pos
    obtain ⟨hnf, δ₂, hδ₂, _, hhn_sm, hhn_sup, hhn_bd⟩ :=
      exists_contDiff_support_Ioo_L2_approx hlo_lt hcr.P_L2 hτ_pos
    refine ⟨gn, hnf, min δ₁ δ₂, lt_min hδ₁ hδ₂, hgn_sm, hhn_sm, ?_, hgn_bd, hhn_bd⟩
    intro y hy
    constructor
    · apply hgn_sup; rcases hy with h1 | h2
      · left; linarith [min_le_left δ₁ δ₂]
      · right; linarith [min_le_left δ₁ δ₂]
    · apply hhn_sup; rcases hy with h1 | h2
      · left; linarith [min_le_right δ₁ δ₂]
      · right; linarith [min_le_right δ₁ δ₂]
  classical
  let gn : ℕ → ℝ → ℝ := fun n => if hn : n ∈ Ap then (happrox n hn).choose else 0
  let hnF : ℕ → ℝ → ℝ := fun n => if hn : n ∈ Ap then (happrox n hn).choose_spec.choose else 0
  let δn : ℕ → ℝ := fun n => if hn : n ∈ Ap then (happrox n hn).choose_spec.choose_spec.choose else 1
  have hspec : ∀ n (hn : n ∈ Ap), 0 < δn n ∧ ContDiff ℝ ∞ (gn n) ∧ ContDiff ℝ ∞ (hnF n) ∧
      (∀ y, (y ≤ S.P.lo + δn n ∨ S.P.hi - δn n ≤ y) → gn n y = 0 ∧ hnF n y = 0) ∧
      (∫ y in S.P.lo..S.P.hi, (S.qOf (lamf * n / N) 0 y - gn n y) ^ 2) ≤ τ ^ 2 ∧
      (∫ y in S.P.lo..S.P.hi, (S.pOf (lamf * n / N) 0 y - hnF n y) ^ 2) ≤ τ ^ 2 := by
    intro n hn
    have hsp := (happrox n hn).choose_spec.choose_spec.choose_spec
    have hgn : gn n = (happrox n hn).choose := by simp only [gn, hn, ↓reduceDIte]
    have hhn : hnF n = (happrox n hn).choose_spec.choose := by simp only [hnF, hn, ↓reduceDIte]
    have hδeq : δn n = (happrox n hn).choose_spec.choose_spec.choose := by
      simp only [δn, hn, ↓reduceDIte]
    rw [hgn, hhn, hδeq]
    exact hsp
  set δ : ℝ := Ap.inf' hAp_ne δn
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hAp_ne).2 fun n hn => (hspec n hn).1
  have hδ_le : ∀ n ∈ Ap, δ ≤ δn n := fun n hn => Finset.inf'_le δn hn
  -- Helper: smooth function vanishing on `y ≤ lo + δ` gives smooth even (`g |y|`) and odd (`sign y * g |y|`) functions.
  have hsmooth_even_odd : ∀ (f0 : ℝ → ℝ), ContDiff ℝ ∞ f0 →
      (∀ y, y ≤ S.P.lo + δ → f0 y = 0) →
      ContDiff ℝ ∞ (fun y : ℝ => f0 |y|) ∧ ContDiff ℝ ∞ (fun y : ℝ => Real.sign y * f0 |y|) := by
    intro f0 hf0 hvan
    have h1 : ContDiff ℝ ∞ (fun y : ℝ => f0 |y|) := by
      rw [contDiff_iff_contDiffAt]
      intro y
      rcases lt_trichotomy y 0 with hlt | rfl | hgt
      · have hneg : (fun t => f0 |t|) =ᶠ[𝓝 y] (fun t => f0 (-t)) := by
          filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
          rw [abs_of_neg ht]
        exact (hf0.contDiffAt.comp y contDiff_neg.contDiffAt).congr_of_eventuallyEq hneg
      · have hzero : (fun t => f0 |t|) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hlo_pos] with t ht
          have habs : |t| < S.P.lo := by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
          exact hvan |t| (by linarith)
        exact contDiffAt_const.congr_of_eventuallyEq hzero
      · have hpos : (fun t => f0 |t|) =ᶠ[𝓝 y] f0 := by
          filter_upwards [isOpen_Ioi.mem_nhds (show y ∈ Ioi (0 : ℝ) from hgt)] with t ht
          rw [abs_of_pos ht]
        exact hf0.contDiffAt.congr_of_eventuallyEq hpos
    have h2 : ContDiff ℝ ∞ (fun y : ℝ => Real.sign y * f0 |y|) := by
      rw [contDiff_iff_contDiffAt]
      intro y
      rcases lt_trichotomy y 0 with hlt | rfl | hgt
      · have hneg : (fun t => Real.sign t * f0 |t|) =ᶠ[𝓝 y] (fun t => -(f0 (-t))) := by
          filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
          rw [Real.sign_of_neg ht, abs_of_neg ht]; ring
        exact ((hf0.contDiffAt.comp y contDiff_neg.contDiffAt).neg).congr_of_eventuallyEq hneg
      · have hzero : (fun t => Real.sign t * f0 |t|) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hlo_pos] with t ht
          have habs : |t| < S.P.lo := by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
          rw [hvan |t| (by linarith), mul_zero]
        exact contDiffAt_const.congr_of_eventuallyEq hzero
      · have hpos : (fun t => Real.sign t * f0 |t|) =ᶠ[𝓝 y] f0 := by
          filter_upwards [isOpen_Ioi.mem_nhds (show y ∈ Ioi (0 : ℝ) from hgt)] with t ht
          rw [Real.sign_of_pos ht, abs_of_pos ht, one_mul]
        exact hf0.contDiffAt.congr_of_eventuallyEq hpos
    exact ⟨h1, h2⟩
  -- Build the smooth compactly-supported test function `G` approximating `F`.
  let G : ℝ × ℝ → ℝ := fun p =>
    ∑ n ∈ Ap,
      ((α n * gn n |p.2| - β n * (Real.sign p.2 * hnF n |p.2|)) * cos (n * p.1 / N) -
        (β n * gn n |p.2| + α n * (Real.sign p.2 * hnF n |p.2|)) * sin (n * p.1 / N))
  have hG_test : IsTest N S.P G := by
    refine ⟨?_, ?_, δ, hδ_pos, ?_⟩
    · refine ContDiff.sum fun n hn => ?_
      have hsp := hspec n hn
      have hvan_g : ∀ y, y ≤ S.P.lo + δ → gn n y = 0 := fun y hy =>
        (hsp.2.2.2.1 y (Or.inl (by linarith [hδ_le n hn]))).1
      have hvan_h : ∀ y, y ≤ S.P.lo + δ → hnF n y = 0 := fun y hy =>
        (hsp.2.2.2.1 y (Or.inl (by linarith [hδ_le n hn]))).2
      have hg_sm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => gn n |p.2|) :=
        (hsmooth_even_odd (gn n) hsp.2.1 hvan_g).1.comp contDiff_snd
      have hh_sm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.sign p.2 * hnF n |p.2|) :=
        (hsmooth_even_odd (hnF n) hsp.2.2.1 hvan_h).2.comp contDiff_snd
      have hcos_sm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => cos (n * p.1 / N)) :=
        Real.contDiff_cos.comp ((contDiff_const.mul contDiff_fst).div_const _)
      have hsin_sm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => sin (n * p.1 / N)) :=
        Real.contDiff_sin.comp ((contDiff_const.mul contDiff_fst).div_const _)
      exact (((contDiff_const.mul hg_sm).sub (contDiff_const.mul hh_sm)).mul hcos_sm).sub
        (((contDiff_const.mul hg_sm).add (contDiff_const.mul hh_sm)).mul hsin_sm)
    · intro p
      dsimp [G]
      refine Finset.sum_congr rfl fun n _ => ?_
      have harg : (n : ℝ) * (p.1 + 2 * π * (N : ℝ)) / (N : ℝ) = (n : ℝ) * p.1 / (N : ℝ) + n * (2 * π) := by
        field_simp
      rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
    · intro p hp
      dsimp [G]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hsp := hspec n hn
      have hcond : |p.2| ≤ S.P.lo + δn n ∨ S.P.hi - δn n ≤ |p.2| := by
        rcases hp with h1 | h2
        · left; linarith [hδ_le n hn]
        · right; linarith [hδ_le n hn]
      obtain ⟨hg0, hh0⟩ := hsp.2.2.2.1 |p.2| hcond
      rw [hg0, hh0]; ring
  -- Compute `‖F - G‖²_{L²(cylMeasure)}` using `trigSum_ranP_memLp_and_L2`!
  have hdiff_L2 := trigSum_ranP_memLp_and_L2 hS hN (fun n hn => (hAp n hn).1)
    (fun n y => S.qOf (lamf * n / N) 0 y - gn n y)
    (fun n y => S.pOf (lamf * n / N) 0 y - hnF n y)
    (fun n hn => (isCritical_of_mem_ApOK hL hT hN hAp hn).q_L2.sub
      (memLp_two_of_continuousOn_Icc (hspec n hn).2.1.continuous.continuousOn))
    (fun n hn => (isCritical_of_mem_ApOK hL hT hN hAp hn).P_L2.sub
      (memLp_two_of_continuousOn_Icc (hspec n hn).2.2.1.continuous.continuousOn)) α β
  have hFG_eq : (fun p => F p - G p) = fun p =>
      ∑ n ∈ Ap,
        ((α n * (S.qOf (lamf * n / N) 0 |p.2| - gn n |p.2|) -
            β n * (Real.sign p.2 * (S.pOf (lamf * n / N) 0 |p.2| - hnF n |p.2|))) * cos (n * p.1 / N) -
          (β n * (S.qOf (lamf * n / N) 0 |p.2| - gn n |p.2|) +
            α n * (Real.sign p.2 * (S.pOf (lamf * n / N) 0 |p.2| - hnF n |p.2|))) * sin (n * p.1 / N)) := by
    ext p; dsimp [F, G, ranP]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hdiff_sq_le : ∫ p, (F p - G p) ^ 2 ∂(cylMeasure N S.P) ≤ η ^ 2 := by
    have hsq_eq : (∫ p, (F p - G p) ^ 2 ∂(cylMeasure N S.P)) =
        π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2) *
          (S.ip (fun y => S.qOf (lamf * n / N) 0 y - gn n y) (fun y => S.qOf (lamf * n / N) 0 y - gn n y) +
            S.ip (fun y => S.pOf (lamf * n / N) 0 y - hnF n y) (fun y => S.pOf (lamf * n / N) 0 y - hnF n y)) := by
      have hpt : (fun p => (F p - G p) ^ 2) = fun p =>
          (∑ n ∈ Ap,
            ((α n * (S.qOf (lamf * n / N) 0 |p.2| - gn n |p.2|) -
                β n * (Real.sign p.2 * (S.pOf (lamf * n / N) 0 |p.2| - hnF n |p.2|))) * cos (n * p.1 / N) -
              (β n * (S.qOf (lamf * n / N) 0 |p.2| - gn n |p.2|) +
                α n * (Real.sign p.2 * (S.pOf (lamf * n / N) 0 |p.2| - hnF n |p.2|))) * sin (n * p.1 / N))) ^ 2 := by
        ext p; rw [congr_fun hFG_eq p]
      rw [hpt]
      exact hdiff_L2.2
    rw [hsq_eq]
    have hsum_le : ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2) *
        (S.ip (fun y => S.qOf (lamf * n / N) 0 y - gn n y) (fun y => S.qOf (lamf * n / N) 0 y - gn n y) +
          S.ip (fun y => S.pOf (lamf * n / N) 0 y - hnF n y) (fun y => S.pOf (lamf * n / N) 0 y - hnF n y)) ≤
        ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2) * (4 * τ ^ 2) := by
      refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ (by positivity)
      unfold Shear.ip
      have h1 : (∫ y in S.P.lo..S.P.hi, (S.qOf (lamf * n / N) 0 y - gn n y) *
          (S.qOf (lamf * n / N) 0 y - gn n y)) ≤ τ ^ 2 := by
        simpa [sq] using (hspec n hn).2.2.2.2.1
      have h2 : (∫ y in S.P.lo..S.P.hi, (S.pOf (lamf * n / N) 0 y - hnF n y) *
          (S.pOf (lamf * n / N) 0 y - hnF n y)) ≤ τ ^ 2 := by
        simpa [sq] using (hspec n hn).2.2.2.2.2
      linarith
    calc π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2) *
            (S.ip (fun y => S.qOf (lamf * n / N) 0 y - gn n y) (fun y => S.qOf (lamf * n / N) 0 y - gn n y) +
              S.ip (fun y => S.pOf (lamf * n / N) 0 y - hnF n y) (fun y => S.pOf (lamf * n / N) 0 y - hnF n y))
        ≤ π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2) * (4 * τ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (4 * π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2)) * τ ^ 2 := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (4 * π * (N : ℝ) * M_coeff) * τ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by dsimp [M_coeff]; linarith) (by positivity)) (sq_nonneg _)
      _ = η ^ 2 := by
          dsimp [τ]; rw [div_pow, sq_sqrt (by positivity)]; field_simp
  -- Now compare `∫ F * G` against `A * ‖G‖₂` via `hHm`!
  obtain ⟨hF_L2, hF_sq⟩ := ranP_memLp_and_L2_sq hS hL hT hN hAp a
  have hG_L2 : MemLp G 2 (cylMeasure N S.P) := by
    have hdiff_mem : MemLp (fun p => F p - G p) 2 (cylMeasure N S.P) := by
      rw [hFG_eq]; exact hdiff_L2.1
    have hEq : G = fun p => F p - (F p - G p) := by ext p; ring
    rw [hEq]; exact hF_L2.sub hdiff_mem
  have hdiff_mem : MemLp (fun p => F p - G p) 2 (cylMeasure N S.P) := hF_L2.sub hG_L2
  have hF_sq_int : Integrable (fun p => F p ^ 2) (cylMeasure N S.P) :=
    (memLp_two_iff_integrable_sq hF_L2.aestronglyMeasurable).1 hF_L2
  have hG_sq_int : Integrable (fun p => G p ^ 2) (cylMeasure N S.P) :=
    (memLp_two_iff_integrable_sq hG_L2.aestronglyMeasurable).1 hG_L2
  have hD_sq_int : Integrable (fun p => (F p - G p) ^ 2) (cylMeasure N S.P) :=
    (memLp_two_iff_integrable_sq hdiff_mem.aestronglyMeasurable).1 hdiff_mem
  have hFD_int : Integrable (fun p => F p * (F p - G p)) (cylMeasure N S.P) :=
    hF_L2.integrable_mul hdiff_mem
  have hFG_int : Integrable (fun p => F p * G p) (cylMeasure N S.P) := hF_L2.integrable_mul hG_L2
  -- Cauchy–Schwarz: `|∫ F * (F - G)| ≤ R * η`!
  have hcs_FD : |∫ p, F p * (F p - G p) ∂cylMeasure N S.P| ≤ R * η := by
    have hpt : ∀ p, |F p * (F p - G p)| ≤ (η / (2 * R)) * F p ^ 2 + (R / (2 * η)) * (F p - G p) ^ 2 := by
      intro p
      have h1 : 0 ≤ (√(η / R) * |F p| - √(R / η) * |F p - G p|) ^ 2 := sq_nonneg _
      have hmul : √(η / R) * √(R / η) = 1 := by
        rw [← sqrt_mul (by positivity), show (η / R) * (R / η) = 1 by field_simp, sqrt_one]
      have h2 : (√(η / R) * |F p| - √(R / η) * |F p - G p|) ^ 2 =
          (η / R) * F p ^ 2 - 2 * |F p * (F p - G p)| + (R / η) * (F p - G p) ^ 2 := by
        calc (√(η / R) * |F p| - √(R / η) * |F p - G p|) ^ 2
            = (√(η / R)) ^ 2 * |F p| ^ 2 - 2 * (√(η / R) * √(R / η)) * (|F p| * |F p - G p|) +
                (√(R / η)) ^ 2 * |F p - G p| ^ 2 := by ring
          _ = (η / R) * F p ^ 2 - 2 * |F p * (F p - G p)| + (R / η) * (F p - G p) ^ 2 := by
              rw [sq_sqrt (by positivity), sq_sqrt (by positivity), sq_abs, sq_abs, ← abs_mul, hmul, mul_one]
      have hlin : (η / R) * F p ^ 2 + (R / η) * (F p - G p) ^ 2 =
          2 * ((η / (2 * R)) * F p ^ 2 + (R / (2 * η)) * (F p - G p) ^ 2) := by ring
      linarith
    calc |∫ p, F p * (F p - G p) ∂cylMeasure N S.P|
        ≤ ∫ p, |F p * (F p - G p)| ∂cylMeasure N S.P := abs_integral_le_integral_abs
      _ ≤ ∫ p, ((η / (2 * R)) * F p ^ 2 + (R / (2 * η)) * (F p - G p) ^ 2) ∂cylMeasure N S.P :=
          integral_mono hFD_int.abs ((hF_sq_int.const_mul _).add (hD_sq_int.const_mul _)) hpt
      _ = (η / (2 * R)) * (∫ p, F p ^ 2 ∂cylMeasure N S.P) +
            (R / (2 * η)) * (∫ p, (F p - G p) ^ 2 ∂cylMeasure N S.P) := by
          rw [integral_add (hF_sq_int.const_mul _) (hD_sq_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (η / (2 * R)) * R ^ 2 + (R / (2 * η)) * η ^ 2 :=
          add_le_add (by rw [hF_sq]) (mul_le_mul_of_nonneg_left hdiff_sq_le (by positivity))
      _ = R * η := by field_simp; ring
  -- `‖G‖₂² ≤ (R + η)²` and `∫ F * G ≥ R² - R η > 0`!
  set NG : ℝ := √(∫ p, G p ^ 2 ∂cylMeasure N S.P)
  have hG2_nn : 0 ≤ ∫ p, G p ^ 2 ∂cylMeasure N S.P := integral_nonneg fun _ => sq_nonneg _
  have hNG_le : NG ≤ R + η := by
    have hsq_G : ∫ p, G p ^ 2 ∂cylMeasure N S.P ≤ (R + η) ^ 2 := by
      have hexp : (fun p => G p ^ 2) = fun p => F p ^ 2 - 2 * (F p * (F p - G p)) + (F p - G p) ^ 2 := by
        ext p; ring
      have h12 : Integrable (fun p => F p ^ 2 - 2 * (F p * (F p - G p))) (cylMeasure N S.P) :=
        hF_sq_int.sub (hFD_int.const_mul 2)
      rw [hexp, integral_add h12 hD_sq_int,
        integral_sub hF_sq_int (hFD_int.const_mul 2), integral_const_mul, hF_sq]
      linarith [(abs_le.1 hcs_FD).1]
    calc NG = √(∫ p, G p ^ 2 ∂cylMeasure N S.P) := rfl
      _ ≤ √((R + η) ^ 2) := sqrt_le_sqrt hsq_G
      _ = R + η := sqrt_sq (by positivity)
  have hFG_ge : R ^ 2 - R * η ≤ ∫ p, F p * G p ∂cylMeasure N S.P := by
    have hexp : (fun p => F p * G p) = fun p => F p ^ 2 - F p * (F p - G p) := by ext p; ring
    rw [hexp, integral_sub hF_sq_int hFD_int, hF_sq]
    linarith [(abs_le.1 hcs_FD).2]
  have hNG_pos : 0 < NG := by
    by_contra h0
    have hNG0 : NG = 0 := le_antisymm (not_lt.1 h0) (sqrt_nonneg _)
    have hG20 : ∫ p, G p ^ 2 ∂cylMeasure N S.P = 0 := by
      have := congr_arg (· ^ 2) hNG0; rwa [sq_sqrt hG2_nn, zero_pow (by norm_num)] at this
    have hGae : ∀ᵐ p ∂cylMeasure N S.P, G p = 0 := by
      have := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hG_sq_int).1 hG20
      filter_upwards [this] with p hp; exact sq_eq_zero_iff.1 hp
    have hFG0 : ∫ p, F p * G p ∂cylMeasure N S.P = 0 := by
      apply integral_eq_zero_of_ae; filter_upwards [hGae] with p hp; simp [hp]
    nlinarith
  -- Apply `hHm` to `ψ = NG⁻¹ • G`!
  let ψ : ℝ × ℝ → ℝ := fun p => NG⁻¹ * G p
  have hψ_test : IsTest N S.P ψ := by
    rcases hG_test with ⟨hsm, hper, δ', hδ', hvan⟩
    refine ⟨contDiff_const.mul hsm, fun p => ?_, δ', hδ', fun p hp => ?_⟩
    · dsimp [ψ]; rw [hper p]
    · dsimp [ψ]; rw [hvan p hp, mul_zero]
  have hψ_L2 : ∫ p, ψ p ^ 2 ∂cylMeasure N S.P ≤ 1 := by
    have hfun : (fun p => ψ p ^ 2) = fun p => (NG⁻¹) ^ 2 * G p ^ 2 := by ext p; dsimp [ψ]; ring
    rw [hfun, integral_const_mul, inv_pow, ← div_eq_inv_mul, div_le_one (sq_pos_of_pos hNG_pos)]
    dsimp [NG]; rw [sq_sqrt hG2_nn]
  have hw0 : weakL2 N S.P 0 0 F ^ 2 ≤ ENNReal.ofReal (A ^ 2) := by
    have hsq := hHm.2; unfold hmSq at hsq; simpa using hsq
  have hle_ψ : ENNReal.ofReal |∫ p, F p * ψ p ∂cylMeasure N S.P| ≤ weakL2 N S.P 0 0 F := by
    have h0 : dxy 0 0 ψ = ψ := funext (dxy_zero_zero ψ)
    have hmem := le_iSup
      (fun g : {g : ℝ × ℝ → ℝ // IsTest N S.P g ∧ ∫ q, g q ^ 2 ∂cylMeasure N S.P ≤ 1} =>
        ENNReal.ofReal |∫ q, F q * dxy 0 0 g.1 q ∂cylMeasure N S.P|)
      ⟨ψ, hψ_test, hψ_L2⟩
    simpa [weakL2, h0] using hmem
  have hψ_bd : |∫ p, F p * ψ p ∂cylMeasure N S.P| ≤ A := by
    have hsq_le : ENNReal.ofReal (|∫ p, F p * ψ p ∂cylMeasure N S.P| ^ 2) ≤ ENNReal.ofReal (A ^ 2) := by
      rw [ENNReal.ofReal_pow (abs_nonneg _)]
      exact (pow_le_pow_left' hle_ψ 2).trans hw0
    exact le_of_sq_le_sq ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg A)).1 hsq_le) hA
  have hFG_le : ∫ p, F p * G p ∂cylMeasure N S.P ≤ A * (R + η) := by
    have hscale : (fun p => F p * ψ p) = fun p => NG⁻¹ * (F p * G p) := by ext p; dsimp [ψ]; ring
    rw [hscale, integral_const_mul, abs_mul, abs_of_pos (inv_pos.2 hNG_pos)] at hψ_bd
    have h1 : |∫ p, F p * G p ∂cylMeasure N S.P| ≤ A * NG := by
      have := mul_le_mul_of_nonneg_left hψ_bd hNG_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hNG_pos.ne', one_mul, mul_comm] at this
    exact (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left hNG_le hA))
  -- Finally: `R² - R η ≤ A (R + η) ⟹ R * (R - A) ≤ (R + A) * η ≤ ε * R ⟹ R ≤ A + ε`!
  have hstep1 : R * (R - A) ≤ (R + A) * η := by nlinarith
  have hstep2 : (R + A) * η ≤ ε * R := by
    have h1 : (R + A) * η ≤ (R + A) * (ε * R / (2 * (R + A + 1))) :=
      mul_le_mul_of_nonneg_left hη_le_eps (by positivity)
    have h2 : (R + A) / (2 * (R + A + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h3 : (R + A) * (ε * R / (2 * (R + A + 1))) = ((R + A) / (2 * (R + A + 1))) * (ε * R) := by ring
    rw [h3] at h1
    exact h1.trans (mul_le_of_le_one_left (by positivity) h2)
  nlinarith

/-! ### 3. Finite-dimensional affine contraction `b(a) = b₀ + T(a)` (`sqg.tex` lines 2134–2141) -/

/-- **Finite-dimensional affine contraction on `(↥Ap → ℝ × ℝ)` with weighted norm `ranPNorm`:**
given positive weights `w : ↥Ap → ℝ` and a linear map `T : (↥Ap → ℝ × ℝ) →ₗ[ℝ] (↥Ap → ℝ × ℝ)`
whose weighted norm satisfies `‖T a‖_w ≤ (1/2) ‖a‖_w`, the operator `I - T` has a linear inverse
`inv` satisfying `b + T (inv b) = inv b` and `‖inv b‖_w ≤ 2 ‖b‖_w`. -/
theorem join_affine_contraction {Ap : Finset ℕ} (w : ↥Ap → ℝ) (hw : ∀ n, 0 < w n)
    (T : (↥Ap → ℝ × ℝ) →ₗ[ℝ] (↥Ap → ℝ × ℝ))
    (hT : ∀ a : ↥Ap → ℝ × ℝ,
      √(∑ n : ↥Ap, w n * ((T a n).1 ^ 2 + (T a n).2 ^ 2)) ≤
        (1 / 2 : ℝ) * √(∑ n : ↥Ap, w n * ((a n).1 ^ 2 + (a n).2 ^ 2))) :
    ∃ inv : (↥Ap → ℝ × ℝ) →ₗ[ℝ] (↥Ap → ℝ × ℝ),
      (∀ b, b + T (inv b) = inv b) ∧
      (∀ b, √(∑ n : ↥Ap, w n * ((inv b n).1 ^ 2 + (inv b n).2 ^ 2)) ≤
        2 * √(∑ n : ↥Ap, w n * ((b n).1 ^ 2 + (b n).2 ^ 2))) := by
  let E := EuclideanSpace ℝ (↥Ap × Bool)
  -- Diagonal linear isomorphism `Φ : (↥Ap → ℝ × ℝ) ≃ₗ[ℝ] E` isometric for the weighted norm.
  let toE : (↥Ap → ℝ × ℝ) →ₗ[ℝ] E :=
    { toFun := fun a => WithLp.toLp 2 fun idx : ↥Ap × Bool =>
        √(w idx.1) * if idx.2 then (a idx.1).2 else (a idx.1).1
      map_add' := fun a b => by
        ext ⟨n, flag⟩
        rw [PiLp.add_apply]
        cases flag <;> simp [mul_add]
      map_smul' := fun r a => by
        ext ⟨n, flag⟩
        rw [PiLp.smul_apply, smul_eq_mul]
        cases flag <;> simp [mul_left_comm] }
  let fromE : E →ₗ[ℝ] (↥Ap → ℝ × ℝ) :=
    { toFun := fun x n => ((√(w n))⁻¹ * x (n, false), (√(w n))⁻¹ * x (n, true))
      map_add' := fun x y => by
        ext n
        · show (√(w n))⁻¹ * (x (n, false) + y (n, false)) =
            (√(w n))⁻¹ * x (n, false) + (√(w n))⁻¹ * y (n, false)
          ring
        · show (√(w n))⁻¹ * (x (n, true) + y (n, true)) =
            (√(w n))⁻¹ * x (n, true) + (√(w n))⁻¹ * y (n, true)
          ring
      map_smul' := fun r x => by
        ext n
        · show (√(w n))⁻¹ * (r * x (n, false)) = r * ((√(w n))⁻¹ * x (n, false))
          ring
        · show (√(w n))⁻¹ * (r * x (n, true)) = r * ((√(w n))⁻¹ * x (n, true))
          ring }
  have hleft : ∀ a, fromE (toE a) = a := by
    intro a; ext n
    · dsimp [fromE, toE]; rw [← mul_assoc, inv_mul_cancel₀ (sqrt_pos.2 (hw n)).ne', one_mul]
    · dsimp [fromE, toE]; rw [← mul_assoc, inv_mul_cancel₀ (sqrt_pos.2 (hw n)).ne', one_mul]
  have hright : ∀ x, toE (fromE x) = x := by
    intro x; ext ⟨n, flag⟩
    cases flag <;> dsimp [toE, fromE] <;>
      rw [← mul_assoc, mul_inv_cancel₀ (sqrt_pos.2 (hw n)).ne', one_mul]
  have hnorm_toE : ∀ a : ↥Ap → ℝ × ℝ,
      ‖toE a‖ = √(∑ n : ↥Ap, w n * ((a n).1 ^ 2 + (a n).2 ^ 2)) := by
    intro a
    rw [EuclideanSpace.norm_eq]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Fintype.sum_bool, Real.norm_eq_abs, sq_abs, toE, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, ↓reduceIte, Bool.false_eq_true, mul_pow, sq_sqrt (hw n).le]
    ring
  -- Conjugate `T` to `E`:
  let TE_lin : E →ₗ[ℝ] E := toE.comp (T.comp fromE)
  have hTE_bd : ∀ x : E, ‖TE_lin x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by
    intro x
    change ‖toE (T (fromE x))‖ ≤ (1 / 2 : ℝ) * ‖x‖
    rw [hnorm_toE]
    have hx_norm : ‖x‖ = √(∑ n : ↥Ap, w n * ((fromE x n).1 ^ 2 + (fromE x n).2 ^ 2)) := by
      rw [← hnorm_toE (fromE x), hright x]
    rw [hx_norm]
    exact hT (fromE x)
  let TE : E →L[ℝ] E := TE_lin.mkContinuous (1 / 2 : ℝ) hTE_bd
  have hTE_le : ‖TE‖ ≤ 1 / 2 := LinearMap.mkContinuous_norm_le _ (by norm_num) hTE_bd
  obtain ⟨S_inv, _, hS_right, hS_norm⟩ := Terminal.clm_one_sub_inv TE hTE_le
  refine ⟨fromE.comp (S_inv.toLinearMap.comp toE), ?_, ?_⟩
  · intro b
    have hx := congr_arg (fun L : E →L[ℝ] E => L (toE b)) hS_right
    simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply] at hx
    have hfix : toE b + TE (S_inv (toE b)) = S_inv (toE b) := eq_sub_iff_add_eq.1 hx.symm
    have h1 := congr_arg fromE hfix
    rw [map_add, hleft b] at h1
    have hTE_eq : fromE (TE (S_inv (toE b))) = T (fromE (S_inv (toE b))) := by
      change fromE (toE (T (fromE (S_inv (toE b))))) = T (fromE (S_inv (toE b)))
      exact hleft _
    rwa [hTE_eq] at h1
  · intro b
    rw [← hnorm_toE, ← hnorm_toE b]
    change ‖toE (fromE (S_inv (toE b)))‖ ≤ 2 * ‖toE b‖
    rw [hright]
    have h1 : ‖S_inv (toE b)‖ ≤ ‖S_inv‖ * ‖toE b‖ := S_inv.le_opNorm (toE b)
    exact h1.trans (mul_le_mul_of_nonneg_right hS_norm (norm_nonneg _))

end SQG.Nonlinear
