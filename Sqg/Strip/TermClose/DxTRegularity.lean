/-
`sqg.tex`, Section 10.2 (`p:terminal`):
Pointwise spatial continuity (`ContinuousOn`), shifted-integral representation, and
time-measurability (`AEStronglyMeasurable`) for `dxT`, `graphAZ`, `cSmOp`, `mMultOp`, `R0Op`,
`RvOp`, and `linF` on `univ ×ˢ P.E` for arbitrary positive frequency scales `σ > 0`
(`lam ∈ [σ / 2, 2 * σ]`).

Strictly upstream of `Sqg/Strip/Terminal.lean`; zero local `sorry`s.
-/
import Sqg.Strip.TermClose.OpScaled

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal BigOperators Classical Pointwise

noncomputable section

namespace SQG.TermClose

open SQG SQG.Cyl SQG.PassageAux SQG.SmoothVel

/-! ### Part 1: Elementary Riemann-sum measurability & Carathéodory composition -/

/-- Uniform Riemann-sum convergence of a continuous function on `[a, b]` (`a ≤ b`). -/
lemma tendsto_riemannSum_Icc {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) :
    Tendsto (fun n : ℕ =>
      ((b - a) / (n + 1 : ℝ)) * ∑ k ∈ Finset.range (n + 1),
        g (a + (k : ℝ) * (b - a) / (n + 1 : ℝ)))
      atTop (𝓝 (∫ x in a..b, g x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨0, fun n _ => ?_⟩
    simp [hε]
  have hba : 0 < b - a := sub_pos.2 hlt
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hg
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / (2 * (b - a))) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨N, fun n hn => ?_⟩
  have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hstep_lt : (b - a) / (n + 1 : ℝ) < δ := by
    rw [div_lt_iff₀ hn1]
    have h1 : (b - a) / δ < (n + 1 : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast (Nat.le_succ_of_le hn))
    have h2 := (div_lt_iff₀ hδ).1 h1
    linarith
  let x : ℕ → ℝ := fun k => a + (k : ℝ) * (b - a) / (n + 1 : ℝ)
  have hx_mem : ∀ k ≤ n + 1, x k ∈ Icc a b := fun k hk => by
    dsimp only [x]
    have hk_le : (k : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast hk
    have hdiv_le : (k : ℝ) * (b - a) / (n + 1 : ℝ) ≤ b - a := by
      rw [div_le_iff₀ hn1]; nlinarith
    exact ⟨by linarith [show 0 ≤ (k : ℝ) * (b - a) / (n + 1 : ℝ) by positivity], by linarith⟩
  have hx_sub : ∀ k, x (k + 1) - x k = (b - a) / (n + 1 : ℝ) := fun k => by
    dsimp only [x]; push_cast; ring
  have hx_le : ∀ k, x k ≤ x (k + 1) := fun k => by
    have : 0 ≤ (b - a) / (n + 1 : ℝ) := by positivity
    linarith [hx_sub k]
  have hint_sub : ∀ k ∈ Finset.range (n + 1),
      IntervalIntegrable g volume (x k) (x (k + 1)) := fun k hk => by
    have hk' := Finset.mem_range.1 hk
    refine (hg.mono (Icc_subset_Icc (hx_mem k (by omega)).1 (hx_mem (k + 1) (by omega)).2)).intervalIntegrable_of_Icc (hx_le k)
  have hsplit : (∫ t in a..b, g t) = ∑ k ∈ Finset.range (n + 1), ∫ t in x k..x (k + 1), g t := by
    have h0 : x 0 = a := by simp [x]
    have hlast : x (n + 1) = b := by dsimp only [x]; push_cast; field_simp [hn1.ne']; ring
    rw [← h0, ← hlast]
    exact (intervalIntegral.sum_integral_adjacent_intervals (fun k hk =>
      hint_sub k (Finset.mem_range.2 hk))).symm
  have hsum_eq : ((b - a) / (n + 1 : ℝ)) * ∑ k ∈ Finset.range (n + 1), g (x k) =
      ∑ k ∈ Finset.range (n + 1), ∫ _t in x k..x (k + 1), g (x k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, hx_sub k, mul_comm]
  rw [Real.dist_eq, hsplit, hsum_eq, ← Finset.sum_sub_distrib]
  have hpiece : ∀ k ∈ Finset.range (n + 1),
      |(∫ _t in x k..x (k + 1), g (x k)) - ∫ t in x k..x (k + 1), g t| ≤
        (ε / (2 * (b - a))) * ((b - a) / (n + 1 : ℝ)) := fun k hk => by
    have hk' := Finset.mem_range.1 hk
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hint_sub k hk)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := x k) (b := x (k + 1))
      (C := ε / (2 * (b - a))) (f := fun t => g (x k) - g t) fun t ht => by
        rw [uIoc_of_le (hx_le k)] at ht
        have ht_mem : t ∈ Icc a b :=
          ⟨(hx_mem k (by omega)).1.trans ht.1.le, ht.2.trans (hx_mem (k + 1) (by omega)).2⟩
        have hdt : dist (x k) t < δ := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.1]), neg_sub]
          linarith [ht.2, hx_sub k]
        exact (hδ_uc (x k) (hx_mem k (by omega)) t ht_mem hdt).le
    simpa [Real.norm_eq_abs, hx_sub k, abs_of_pos (div_pos hba hn1)] using hbd
  calc |∑ k ∈ Finset.range (n + 1), ((∫ _t in x k..x (k + 1), g (x k)) - ∫ t in x k..x (k + 1), g t)|
      ≤ ∑ k ∈ Finset.range (n + 1), |(∫ _t in x k..x (k + 1), g (x k)) - ∫ t in x k..x (k + 1), g t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (n + 1), ((ε / (2 * (b - a))) * ((b - a) / (n + 1 : ℝ))) :=
        Finset.sum_le_sum hpiece
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; field_simp [hba.ne', hn1.ne']
    _ < ε := by linarith

/-- **1D Carathéodory interval integral measurability:** if `F(s, t)` is continuous in `t ∈ [a, b]`
for each `s ∈ I` and `AEStronglyMeasurable` in `s` on `I` for each `t ∈ [a, b]`, then
`s ↦ ∫ t in a..b, F s t` is `AEStronglyMeasurable` on `I`. -/
lemma aestronglyMeasurable_intervalIntegral_Icc {I : Set ℝ} (hI : MeasurableSet I) {a b : ℝ}
    (hab : a ≤ b) {F : ℝ → ℝ → ℝ}
    (hcont : ∀ s ∈ I, ContinuousOn (F s) (Icc a b))
    (hmeas : ∀ t ∈ Icc a b, AEStronglyMeasurable (fun s => F s t) (volume.restrict I)) :
    AEStronglyMeasurable (fun s => ∫ t in a..b, F s t) (volume.restrict I) := by
  have hterm : ∀ n : ℕ, AEStronglyMeasurable (fun s =>
      ((b - a) / (n + 1 : ℝ)) * ∑ k ∈ Finset.range (n + 1),
        F s (a + (k : ℝ) * (b - a) / (n + 1 : ℝ))) (volume.restrict I) := fun n => by
    refine AEStronglyMeasurable.const_mul ?_ _
    refine Finset.aestronglyMeasurable_fun_sum (Finset.range (n + 1)) fun k hk => ?_
    have hk' : k ≤ n + 1 := by have := Finset.mem_range.1 hk; omega
    have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hmem : a + (k : ℝ) * (b - a) / (n + 1 : ℝ) ∈ Icc a b := by
      have hk_le : (k : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast hk'
      have hdiv_le : (k : ℝ) * (b - a) / (n + 1 : ℝ) ≤ b - a := by
        rw [div_le_iff₀ hn1]; nlinarith [sub_nonneg.2 hab]
      exact ⟨by linarith [show 0 ≤ (k : ℝ) * (b - a) / (n + 1 : ℝ) by have := sub_nonneg.2 hab; positivity],
        by linarith⟩
    exact hmeas _ hmem
  refine aestronglyMeasurable_of_tendsto_ae atTop hterm ?_
  filter_upwards [ae_restrict_mem hI] with s hs
  exact tendsto_riemannSum_Icc hab (hcont s hs)

/-- **Carathéodory composition measurability on `ℝ`:** if `F(s, y)` is continuous in `y` for each
`s ∈ I` and `AEStronglyMeasurable` in `s` for each `y`, and `g : ℝ → ℝ` is `AEStronglyMeasurable`,
then `s ↦ F s (g s)` is `AEStronglyMeasurable` on `I`. -/
lemma aestronglyMeasurable_caratheodory_1D {I : Set ℝ} (hI : MeasurableSet I)
    {F : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hcont : ∀ s ∈ I, Continuous (F s))
    (hmeasF : ∀ y : ℝ, AEStronglyMeasurable (fun s => F s y) (volume.restrict I))
    (hmeasg : AEStronglyMeasurable g (volume.restrict I)) :
    AEStronglyMeasurable (fun s => F s (g s)) (volume.restrict I) := by
  -- Approximate `g s` by dyadic step functions `g_n s = ⌊2^n * g s⌋ / 2^n` (countable range `ℤ`!):
  let gn : ℕ → ℝ → ℝ := fun n s => ((⌊(2 : ℝ) ^ n * g s⌋ : ℤ) : ℝ) / (2 : ℝ) ^ n
  have hgn_tend : ∀ s : ℝ, Tendsto (fun n => gn n s) atTop (𝓝 (g s)) := fun s => by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hfl1 : ((⌊(2 : ℝ) ^ n * g s⌋ : ℤ) : ℝ) ≤ (2 : ℝ) ^ n * g s := Int.floor_le _
    have hfl2 : (2 : ℝ) ^ n * g s < ((⌊(2 : ℝ) ^ n * g s⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    have hdist : |gn n s - g s| ≤ 1 / (2 : ℝ) ^ n := by
      dsimp only [gn]
      rw [abs_of_nonpos (by rw [sub_nonpos, div_le_iff₀ h2pos]; linarith), neg_sub, sub_le_iff_le_add]
      rw [← add_div, le_div_iff₀ h2pos]; linarith
    have h2ge : (n : ℝ) < (2 : ℝ) ^ n := by
      have : n < 2 ^ n := Nat.lt_two_pow_self
      exact_mod_cast this
    have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hinv : 1 / (2 : ℝ) ^ n < ε := by
      rw [div_lt_iff₀ h2pos]
      have h1 : 1 / ε < (2 : ℝ) ^ n := lt_of_lt_of_le hN (hNle.trans h2ge.le)
      have h2 := (div_lt_iff₀ hε).1 h1
      linarith
    exact lt_of_le_of_lt hdist hinv
  have hFgn_meas : ∀ n : ℕ, AEStronglyMeasurable (fun s => F s (gn n s)) (volume.restrict I) := fun n => by
    -- Write `F s (gn n s) = ∑' k : ℤ, (set {s | ⌊2^n g s⌋ = k}).indicator (fun s => F s (k / 2^n)) s`!
    obtain ⟨g0, hg0_m, hg0_ae⟩ := hmeasg
    let S : ℤ → Set ℝ := fun k => {s : ℝ | ⌊(2 : ℝ) ^ n * g0 s⌋ = k}
    have hS_meas : ∀ k : ℤ, MeasurableSet (S k) := fun k =>
      (Int.measurable_floor.comp (measurable_const.mul hg0_m.measurable)) (measurableSet_singleton k)
    -- Use `aestronglyMeasurable_of_tendsto_ae` on finite truncations `k ∈ Finset.Icc (-M : ℤ) M`!
    let approx : ℕ → ℝ → ℝ := fun M s =>
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (S k).indicator (fun t => F t ((k : ℝ) / (2 : ℝ) ^ n)) s
    have happrox_m : ∀ M : ℕ, AEStronglyMeasurable (approx M) (volume.restrict I) := fun M =>
      Finset.aestronglyMeasurable_fun_sum (Finset.Icc (-(M : ℤ)) (M : ℤ))
        fun k _ => (hmeasF _).indicator (hS_meas k)
    refine aestronglyMeasurable_of_tendsto_ae atTop happrox_m ?_
    filter_upwards [hg0_ae] with s hs
    have hM0 : ∃ M : ℕ, ⌊(2 : ℝ) ^ n * g0 s⌋ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      refine ⟨(⌊(2 : ℝ) ^ n * g0 s⌋).natAbs, Finset.mem_Icc.2 ⟨?_, ?_⟩⟩
      · omega
      · omega
    obtain ⟨M₀, hM₀⟩ := hM0
    refine tendsto_atTop_of_eventually_const (i₀ := M₀) fun M hM => ?_
    have hmem : ⌊(2 : ℝ) ^ n * g0 s⌋ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      have h1 := Finset.mem_Icc.1 hM₀
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    dsimp only [approx]
    rw [Finset.sum_eq_single ⌊(2 : ℝ) ^ n * g0 s⌋]
    · rw [Set.indicator_of_mem (show s ∈ S ⌊(2 : ℝ) ^ n * g0 s⌋ from rfl)]
      dsimp only [gn]; rw [hs]
    · intro k _ hk
      rw [Set.indicator_of_notMem (show s ∉ S k from fun h => hk h.symm)]
    · intro hnot; exact absurd hmem hnot
  refine aestronglyMeasurable_of_tendsto_ae atTop hFgn_meas ?_
  filter_upwards [ae_restrict_mem hI] with s hs
  exact (hcont s hs).continuousAt.tendsto.comp (hgn_tend s)

/-- `deriv (fun x => F s x) x₀` is `AEStronglyMeasurable` in `s` when `F s` is differentiable at `x₀`
for `s ∈ I` and `s ↦ F s x` is `AEStronglyMeasurable` for all `x`. -/
lemma aestronglyMeasurable_deriv_of_pointwise {I : Set ℝ} (hI : MeasurableSet I) {x₀ : ℝ}
    {F : ℝ → ℝ → ℝ}
    (hdiff : ∀ s ∈ I, DifferentiableAt ℝ (F s) x₀)
    (hmeas : ∀ x : ℝ, AEStronglyMeasurable (fun s => F s x) (volume.restrict I)) :
    AEStronglyMeasurable (fun s => deriv (F s) x₀) (volume.restrict I) := by
  have hterm : ∀ n : ℕ, AEStronglyMeasurable (fun s =>
      ((n + 1 : ℝ)) * (F s (x₀ + 1 / ((n : ℝ) + 1)) - F s x₀)) (volume.restrict I) := fun n =>
    ((hmeas _).sub (hmeas _)).const_mul _
  refine aestronglyMeasurable_of_tendsto_ae atTop hterm ?_
  filter_upwards [ae_restrict_mem hI] with s hs
  have h1 := (hdiff s hs).hasDerivAt.tendsto_slope_zero_right
  have hseq : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun n => Set.mem_Ioi.2 (by positivity))
  have h2 := h1.comp hseq
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply, smul_eq_mul, one_div, inv_inv]

/-! ### Part 2: Shifted-integral representation and `ContinuousOn` of `dxT` -/

private def rad (w : ℝ × ℝ) : ℝ := √(w.1 ^ 2 + w.2 ^ 2)

private lemma rad_nonneg (w : ℝ × ℝ) : 0 ≤ rad w := Real.sqrt_nonneg _

/-- Auxiliary `rad` lower bound under a `(1/4)`-Lipschitz vertical perturbation `Ze`. -/
private lemma rad_perturb_ge_half {Ze : ℝ × ℝ → ℝ}
    (hZe_lip : ∀ p₁ p₂ : ℝ × ℝ, |Ze p₁ - Ze p₂| ≤ (1 / 4) * ‖p₁ - p₂‖)
    (q w : ℝ × ℝ) :
    rad w / 2 ≤ rad (w.1, w.2 + Ze q - Ze (q - w)) := by
  have hZd : |Ze q - Ze (q - w)| ≤ (1 / 2) * rad w := by
    have h1 := hZe_lip q (q - w)
    have hsub : q - (q - w) = w := sub_sub_cancel q w
    rw [hsub] at h1
    have h2 : ‖w‖ ≤ rad w := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      dsimp only [rad]
      refine max_le ?_ ?_
      · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.2])
      · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.1])
    have hr0 : 0 ≤ rad w := Real.sqrt_nonneg _
    linarith
  have hr0 : 0 ≤ rad w := Real.sqrt_nonneg _
  have hr2 : 0 ≤ rad (w.1, w.2 + Ze q - Ze (q - w)) := Real.sqrt_nonneg _
  have htri : rad w ≤ rad (w.1, w.2 + Ze q - Ze (q - w)) + |Ze q - Ze (q - w)| := by
    have hsq : rad w ^ 2 ≤ (rad (w.1, w.2 + Ze q - Ze (q - w)) + |Ze q - Ze (q - w)|) ^ 2 := by
      set u := w.1; set v := w.2; set h := Ze q - Ze (q - w)
      have h1 : |v| ≤ |v + h| + |h| := by simpa [add_sub_cancel_right] using abs_sub (v + h) h
      have h2 : |v + h| ≤ rad (u, v + h) := by
        dsimp only [rad]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
      have h3 : v ^ 2 ≤ (|v + h| + |h|) ^ 2 := by
        rw [← sq_abs v]; exact pow_le_pow_left₀ (abs_nonneg v) h1 2
      have h4 : (|v + h| + |h|) ^ 2 = (v + h) ^ 2 + 2 * |v + h| * |h| + h ^ 2 := by
        rw [add_sq, sq_abs, sq_abs]
      dsimp only [rad] at h2 ⊢
      have hvh : v + Ze q - Ze (q - w) = v + h := by dsimp only [h]; ring
      rw [hvh]
      have h5 : 2 * |v + h| * |h| ≤ 2 * √(u ^ 2 + (v + h) ^ 2) * |h| := by gcongr
      rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (by positivity), sq_abs]
      nlinarith [abs_nonneg h]
    exact (sq_le_sq₀ hr0 (by positivity)).1 hsq
  linarith

/-- Global integrability of the strip kernel envelope `1_{|w.1| ≤ d} * 1_{|w.2| ≤ 2 * hi} * (rad w)⁻¹` on `ℝ²`. -/
private lemma integrable_rad_inv_box {d hi : ℝ} (_hd : 0 < d) (_hhi : 0 < hi) :
    Integrable (fun w : ℝ × ℝ =>
      if |w.1| ≤ d ∧ |w.2| ≤ 2 * hi then (rad w)⁻¹ else 0) (volume : Measure (ℝ × ℝ)) := by
  let R : ℝ := max 1 (max d (2 * hi))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hdR : d ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hhiR : 2 * hi ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨henv_int, _⟩ := integrable_strip_env hR1
  let env : ℝ × ℝ → ℝ := fun z =>
    if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹
  have h1 : Integrable (((univ : Set ℝ) ×ˢ Icc (-R) R).indicator env) (volume : Measure (ℝ × ℝ)) :=
    (integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Icc)).2 henv_int
  have hmeas : Measurable (fun w : ℝ × ℝ => if |w.1| ≤ d ∧ |w.2| ≤ 2 * hi then (rad w)⁻¹ else 0) := by
    have hrad : Measurable rad := ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt.measurable
    have hs : MeasurableSet {w : ℝ × ℝ | |w.1| ≤ d ∧ |w.2| ≤ 2 * hi} :=
      (measurableSet_le (continuous_abs.comp continuous_fst).measurable measurable_const).inter
        (measurableSet_le (continuous_abs.comp continuous_snd).measurable measurable_const)
    exact Measurable.ite hs hrad.inv measurable_const
  refine (h1.const_mul (max 1 (d ^ 2))).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  have hnn : 0 ≤ (if |w.1| ≤ d ∧ |w.2| ≤ 2 * hi then (rad w)⁻¹ else 0) := by
    split_ifs; exact inv_nonneg.2 (Real.sqrt_nonneg _); exact le_rfl
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  by_cases hw : |w.1| ≤ d ∧ |w.2| ≤ 2 * hi
  · simp only [hw, and_self, ite_true]
    have hmem : w ∈ (univ : Set ℝ) ×ˢ Icc (-R) R := ⟨trivial, abs_le.1 (hw.2.trans hhiR)⟩
    rw [Set.indicator_of_mem hmem]
    dsimp only [env]
    by_cases hr : rad w ≤ 1
    · simp only [hr, ite_true]
      exact le_mul_of_one_le_left (inv_nonneg.2 (rad_nonneg w)) (le_max_left _ _)
    · simp only [hr, ite_false]
      have hinv1 : (rad w)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_not_ge hr)
      by_cases hx1 : |w.1| ≤ 1
      · simp only [hx1, ite_true]; linarith [le_max_left (1 : ℝ) (d ^ 2)]
      · simp only [hx1, ite_false]
        have hxpos : 0 < |w.1| := lt_of_lt_of_le zero_lt_one (le_of_not_ge hx1)
        have hsq : |w.1| ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hxpos.le hw.1 2
        calc (rad w)⁻¹ ≤ 1 := hinv1
          _ = |w.1| ^ 2 * (|w.1| ^ 2)⁻¹ := by field_simp [hxpos.ne']
          _ ≤ d ^ 2 * (|w.1| ^ 2)⁻¹ := by gcongr
          _ ≤ max 1 (d ^ 2) * (|w.1| ^ 2)⁻¹ := by gcongr; exact le_max_right _ _
  · simp only [hw, ite_false]
    refine mul_nonneg (by positivity) ?_
    by_cases hmem : w ∈ (univ : Set ℝ) ×ˢ Icc (-R) R
    · rw [Set.indicator_of_mem hmem]; dsimp only [env]
      split_ifs
      · exact inv_nonneg.2 (Real.sqrt_nonneg _)
      · exact zero_le_one
      · positivity
    · rw [Set.indicator_of_notMem hmem]

/-- **Shifted-integral formula and continuity of `dxT ϱ (some d) 1 P Z q`** (`d ≥ 4 * (P.hi + 1)`):
for `Z` with `CmLe P 2 Z δ` (`δ ≤ ε`) and `q` with `PerX N q` and `ContDiffOn ℝ 1 q (univ ×ˢ P.E)`,
`dxT ϱ (some d) 1 P Z q` is continuous on `univ ×ˢ P.E` (and `Tcut ϱ d 1 P Z q (·, y)` is
differentiable everywhere in `x` for every `y ∈ P.E`). -/
theorem dxT_some_continuousOn_and_diff (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {N d : ℝ}, 0 < N → 4 * (P.hi + 1) ≤ d →
        ∀ {Z q : ℝ × ℝ → ℝ} {δ : ℝ},
          0 ≤ δ → δ ≤ ε → CmLe P 2 Z δ →
          PerX N q → ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E) →
          ContinuousOn (dxT ϱ (some d) 1 P Z q) (univ ×ˢ P.E) ∧
          ∀ a : ℝ × ℝ, a.2 ∈ P.E →
            DifferentiableAt ℝ (fun x => Tcut ϱ d 1 P Z q (x, a.2)) a.1 := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hhi_pos : 0 < P.hi := hlo.trans hlt
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE]; exact measurableSet_Icc.union measurableSet_Icc
  obtain ⟨C_ext2, hC2_pos, hExt2⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt 2
  obtain ⟨C_ext1, hC1_pos, hExt1⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt 1
  refine ⟨(4 * C_ext2)⁻¹, by positivity, fun {N d} hN hd {Z q δ} hδ0 hδε hZ_cm hq_per hq_cd => ?_⟩
  have hd_pos : 0 < d := by linarith
  -- Extend `Z` (`C²`) and `q` (`C¹`) globally on `ℝ²` via `StripExt.stripExtOp`:
  let Ze : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hlo hlt 2 Z
  have hZe_eq : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, Ze p = Z p := fun p hp =>
    StripExt.stripExtOp_eq_of_mem hlo hlt 2 Z (by rw [← hE]; exact hp.2)
  have hZe_res := hExt2 Z δ hδ0 (by rw [← hE]; exact hZ_cm.1)
    (fun i hi p hp => by rw [← hE]; exact hZ_cm.2 i hi p (by rwa [← hE] at hp))
  have hZe_cd2 : ContDiff ℝ (2 : ℕ) Ze := hZe_res.1
  have hZe_bd : ∀ i ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze p‖ ≤ 1 / 4 := fun i hi p => by
    have h1 := hZe_res.2 i hi p
    have h2 : C_ext2 * δ ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_left hδε hC2_pos.le
      have hcancel : C_ext2 * (4 * C_ext2)⁻¹ = 1 / 4 := by field_simp [hC2_pos.ne']
      linarith
    exact h1.trans h2
  have hZe_lip : ∀ p₁ p₂ : ℝ × ℝ, |Ze p₁ - Ze p₂| ≤ (1 / 4) * ‖p₁ - p₂‖ := fun p₁ p₂ => by
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := Ze) (f' := fderiv ℝ Ze)
      (s := univ) (C := 1 / 4) (x := p₂) (y := p₁)
      (fun w _ => (hZe_cd2.differentiable (by simp) w).hasFDerivAt.hasFDerivWithinAt)
      (fun w _ => by rw [← norm_iteratedFDeriv_one]; exact hZe_bd 1 (by omega) w)
      convex_univ trivial trivial
    simpa [Real.norm_eq_abs] using h
  -- Boundedness of `q` and `fderivWithin q` on `univ ×ˢ P.E` (by periodicity + compactness!):
  have hq_bdd : ∃ Mq : ℝ, 0 ≤ Mq ∧
      ∀ i ≤ 1, ∀ p ∈ (univ : Set ℝ) ×ˢ P.E,
        ‖iteratedFDerivWithin ℝ i q ((univ : Set ℝ) ×ˢ P.E) p‖ ≤ Mq := by
    have hK : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) := isCompact_Icc.prod (isCompact_symE hlo)
    have hcont0 : ContinuousOn (fun p => ‖iteratedFDerivWithin ℝ 0 q (univ ×ˢ P.E) p‖) (Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) :=
      (hq_cd.continuousOn_iteratedFDerivWithin (by simp) (uniqueDiffOn_univ_prod_E hP)).norm.mono
        (Set.prod_mono (subset_univ _) subset_rfl)
    have hcont1 : ContinuousOn (fun p => ‖iteratedFDerivWithin ℝ 1 q (univ ×ˢ P.E) p‖) (Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) :=
      (hq_cd.continuousOn_iteratedFDerivWithin (by simp) (uniqueDiffOn_univ_prod_E hP)).norm.mono
        (Set.prod_mono (subset_univ _) subset_rfl)
    obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn hcont0
    obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn hcont1
    refine ⟨max (max M0 M1) 0, le_max_right _ _, fun i hi p hp => ?_⟩
    have hper_it : ∀ (k : ℤ), iteratedFDerivWithin ℝ i q (univ ×ˢ P.E) (p.1 + k * (2 * π * N), p.2) =
        iteratedFDerivWithin ℝ i q (univ ×ˢ P.E) p := fun k => by
      have hshift : ∀ r : ℝ × ℝ, q (r + (k * (2 * π * N), 0)) = q r := fun r => by
        have hper : Function.Periodic (fun t => q (t, r.2)) (2 * π * N) := fun t => hq_per (t, r.2)
        simpa [Prod.add_def, zsmul_eq_mul] using hper.int_mul k r.1
      have hvadd : ((k * (2 * π * N), (0 : ℝ)) +ᵥ ((univ : Set ℝ) ×ˢ P.E)) = (univ : Set ℝ) ×ˢ P.E := by
        ext ⟨x, y⟩
        simp only [Set.mem_vadd_set, Set.mem_prod, Set.mem_univ, true_and, vadd_eq_add]
        constructor
        · rintro ⟨⟨x', y'⟩, hy', h⟩
          have h2 : 0 + y' = y := congrArg Prod.snd h
          rw [zero_add] at h2; rwa [← h2]
        · intro hy
          exact ⟨(x - k * (2 * π * N), y), hy, Prod.ext (by simp) (by simp)⟩
      have hcomp := iteratedFDerivWithin_comp_add_right (𝕜 := ℝ) i (f := q) (s := (univ : Set ℝ) ×ˢ P.E)
        (k * (2 * π * N), (0 : ℝ)) p
      rw [hvadd] at hcomp
      have hfun : (fun r => q (r + (k * (2 * π * N), 0))) = q := funext hshift
      rw [hfun] at hcomp
      simpa [Prod.add_def] using hcomp.symm
    have h2piN : 0 < 2 * π * N := by positivity
    let k : ℤ := -⌊p.1 / (2 * π * N)⌋
    let p₀ : ℝ × ℝ := (p.1 + k * (2 * π * N), p.2)
    have hp₀_mem : p₀ ∈ Icc (0 : ℝ) (2 * π * N) ×ˢ P.E := by
      refine ⟨⟨?_, ?_⟩, hp.2⟩
      · dsimp only [p₀, k]; push_cast
        have hfl := Int.floor_le (p.1 / (2 * π * N))
        have := (le_div_iff₀ h2piN).1 hfl; linarith
      · dsimp only [p₀, k]; push_cast
        have hfl := Int.lt_floor_add_one (p.1 / (2 * π * N))
        have := (div_lt_iff₀ h2piN).1 hfl; linarith
    rw [← hper_it k]
    have hi01 : i = 0 ∨ i = 1 := by omega
    rcases hi01 with rfl | rfl
    · have h := hM0 p₀ hp₀_mem; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
      exact h.trans ((le_max_left _ _).trans (le_max_left _ _))
    · have h := hM1 p₀ hp₀_mem; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
      exact h.trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨Mq, hMq_nn, hMq⟩ := hq_bdd
  let qe : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hlo hlt 1 q
  have hqe_eq : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, qe p = q p := fun p hp =>
    StripExt.stripExtOp_eq_of_mem hlo hlt 1 q (by rw [← hE]; exact hp.2)
  have hqe_res := hExt1 q Mq hMq_nn (by rw [← hE]; exact hq_cd)
    (fun i hi p hp => by rw [← hE]; exact hMq i hi p (by rwa [← hE] at hp))
  have hqe_cd1 : ContDiff ℝ (1 : ℕ) qe := hqe_res.1
  have hqe_bd : ∀ i ≤ 1, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i qe p‖ ≤ C_ext1 * Mq := hqe_res.2
  -- Shifted integrand `F (x, y) w` and its `x`-derivative `F' (x, y) w` on `ℝ²`:
  let ΔY : ℝ × ℝ → ℝ × ℝ → ℝ := fun a w => w.2 + Ze a - Ze (a - w)
  let dxZe : ℝ × ℝ → ℝ := fun p => fderiv ℝ Ze p (1, 0)
  let dxqe : ℝ × ℝ → ℝ := fun p => fderiv ℝ qe p (1, 0)
  let F : ℝ × ℝ → ℝ × ℝ → ℝ := fun a w =>
    P.E.indicator (fun _ => (2 * π)⁻¹ * ϱ.toFun (w.1 / d) * (rad (w.1, ΔY a w))⁻¹ * qe (a - w)) (a.2 - w.2)
  let F' : ℝ × ℝ → ℝ × ℝ → ℝ := fun a w =>
    P.E.indicator (fun _ => (2 * π)⁻¹ * ϱ.toFun (w.1 / d) *
      ((rad (w.1, ΔY a w))⁻¹ * dxqe (a - w) -
       (ΔY a w) * (rad (w.1, ΔY a w))⁻¹ ^ 3 * (dxZe a - dxZe (a - w)) * qe (a - w))) (a.2 - w.2)
  have hdxZe_cd : ContDiff ℝ (1 : ℕ) dxZe := by
    have h1 : ContDiff ℝ (1 : ℕ) (fderiv ℝ Ze) := hZe_cd2.fderiv_right (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), 0)).contDiff.comp h1
  have hdxZe_lip : ∀ p₁ p₂ : ℝ × ℝ, |dxZe p₁ - dxZe p₂| ≤ (1 / 4) * ‖p₁ - p₂‖ := fun p₁ p₂ => by
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := dxZe) (f' := fderiv ℝ dxZe)
      (s := univ) (C := 1 / 4) (x := p₂) (y := p₁)
      (fun w _ => (hdxZe_cd.differentiable (by simp) w).hasFDerivAt.hasFDerivWithinAt)
      (fun w _ => by
        have hfZe : ContDiff ℝ (1 : ℕ) (fderiv ℝ Ze) := hZe_cd2.fderiv_right (by norm_num)
        have h1 : fderiv ℝ dxZe w = (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), 0)).comp (fderiv ℝ (fderiv ℝ Ze) w) := by
          have := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), 0)).hasFDerivAt).comp w
            (hfZe.differentiable (by simp) w).hasFDerivAt
          exact this.fderiv
        rw [h1]
        have hnorm10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
        have h2apply : (fderiv ℝ (fderiv ℝ Ze) w v) (1, 0) = iteratedFDeriv ℝ 2 Ze w ![v, (1, 0)] := by
          rw [iteratedFDeriv_two_apply]
          simp [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, h2apply]
        calc ‖iteratedFDeriv ℝ 2 Ze w ![v, (1, 0)]‖
            ≤ ‖iteratedFDeriv ℝ 2 Ze w‖ * ∏ i : Fin 2, ‖(![v, ((1 : ℝ), (0 : ℝ))] : Fin 2 → ℝ × ℝ) i‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ = ‖iteratedFDeriv ℝ 2 Ze w‖ * (‖v‖ * 1) := by
              rw [Fin.prod_univ_two]; simp [hnorm10]
          _ = ‖iteratedFDeriv ℝ 2 Ze w‖ * ‖v‖ := by rw [mul_one]
          _ ≤ (1 / 4) * ‖v‖ := mul_le_mul_of_nonneg_right (hZe_bd 2 le_rfl w) (norm_nonneg v))
      convex_univ trivial trivial
    simpa [Real.norm_eq_abs] using h
  have hdxqe_bd : ∀ p : ℝ × ℝ, |dxqe p| ≤ C_ext1 * Mq := fun p => by
    have h1 := hqe_bd 1 le_rfl p
    rw [norm_iteratedFDeriv_one] at h1
    have hnorm10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    calc |dxqe p| = ‖fderiv ℝ qe p (1, 0)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ qe p‖ * ‖((1 : ℝ), (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C_ext1 * Mq * 1 := by rw [hnorm10]; exact mul_le_mul_of_nonneg_right h1 zero_le_one
      _ = C_ext1 * Mq := mul_one _
  have hqe0_bd : ∀ p : ℝ × ℝ, |qe p| ≤ C_ext1 * Mq := fun p => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hqe_bd 0 (Nat.zero_le 1) p
  -- Fixed integrable dominating function for `F` and `F'`:
  let env : ℝ × ℝ → ℝ := fun w => if |w.1| ≤ d ∧ |w.2| ≤ 2 * P.hi then (rad w)⁻¹ else 0
  have henv_int : Integrable env (volume : Measure (ℝ × ℝ)) := integrable_rad_inv_box hd_pos hhi_pos
  have hboundF : ∀ a : ℝ × ℝ, a.2 ∈ P.E → ∀ w : ℝ × ℝ,
      ‖F a w‖ ≤ (2 * (2 * π)⁻¹ * (C_ext1 * Mq)) * env w := fun a ha w => by
    rw [Real.norm_eq_abs]
    dsimp only [F]
    by_cases hmem : a.2 - w.2 ∈ P.E
    · rw [Set.indicator_of_mem hmem]
      have hw2 : |w.2| ≤ 2 * P.hi := by
        have h1 : |a.2| ≤ P.hi := ha.2
        have h2 : |a.2 - w.2| ≤ P.hi := hmem.2
        have h3 : w.2 = a.2 - (a.2 - w.2) := by ring
        rw [h3]; exact (abs_sub _ _).trans (by linarith)
      by_cases hw1 : |w.1| ≤ d
      · have hϱ : |ϱ.toFun (w.1 / d)| ≤ 1 := by rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2
        have hinv : (rad (w.1, ΔY a w))⁻¹ ≤ 2 * (rad w)⁻¹ := by
          by_cases hr0 : rad w = 0
          · have hsum0 : w.1 ^ 2 + w.2 ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).1 (by simpa [rad] using hr0)
            have hw10 : w.1 = 0 := by nlinarith [sq_nonneg w.2]
            have hw20 : w.2 = 0 := by nlinarith [sq_nonneg w.1]
            have hw0 : w = (0, 0) := Prod.ext hw10 hw20
            have hsub0 : a - (0, 0) = a := Prod.ext (sub_zero _) (sub_zero _)
            rw [hw0]; simp [ΔY, rad, hsub0]
          · have hrpos : 0 < rad w := lt_of_le_of_ne (rad_nonneg w) (Ne.symm hr0)
            have hge := rad_perturb_ge_half hZe_lip a w
            have h1 := inv_anti₀ (by positivity : 0 < rad w / 2) hge
            simpa [div_eq_mul_inv, mul_comm] using h1
        have henv_eq : env w = (rad w)⁻¹ := by simp [env, hw1, hw2]
        have hinv_nn : 0 ≤ (rad (w.1, ΔY a w))⁻¹ := inv_nonneg.2 (rad_nonneg _)
        have hrw_nn : 0 ≤ (rad w)⁻¹ := inv_nonneg.2 (rad_nonneg w)
        rw [henv_eq, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (2 * π)⁻¹),
          abs_of_nonneg hinv_nn]
        calc (2 * π)⁻¹ * |ϱ.toFun (w.1 / d)| * (rad (w.1, ΔY a w))⁻¹ * |qe (a - w)|
            ≤ (2 * π)⁻¹ * 1 * (2 * (rad w)⁻¹) * (C_ext1 * Mq) := by
              have hq_le := hqe0_bd (a - w)
              gcongr
          _ = 2 * (2 * π)⁻¹ * (C_ext1 * Mq) * (rad w)⁻¹ := by ring
      · obtain ⟨r0, hr0, hsupp⟩ := ϱ.support
        have h0 : ϱ.toFun (w.1 / d) = 0 := hsupp _ (le_of_lt (by
          rw [abs_div, abs_of_pos hd_pos]; exact lt_of_lt_of_le hr0 ((one_le_div hd_pos).2 (le_of_not_ge hw1))))
        rw [h0]; simp only [mul_zero, zero_mul, abs_zero]
        refine mul_nonneg (by positivity) (by dsimp only [env]; split_ifs; exact inv_nonneg.2 (Real.sqrt_nonneg _); exact le_rfl)
    · rw [Set.indicator_of_notMem hmem, abs_zero]
      refine mul_nonneg (by positivity) (by dsimp only [env]; split_ifs; exact inv_nonneg.2 (Real.sqrt_nonneg _); exact le_rfl)
  have hboundF' : ∀ a : ℝ × ℝ, a.2 ∈ P.E → ∀ w : ℝ × ℝ,
      ‖F' a w‖ ≤ (4 * (2 * π)⁻¹ * (C_ext1 * Mq)) * env w := fun a ha w => by
    rw [Real.norm_eq_abs]
    dsimp only [F']
    by_cases hmem : a.2 - w.2 ∈ P.E
    · rw [Set.indicator_of_mem hmem]
      have hw2 : |w.2| ≤ 2 * P.hi := by
        have h3 : w.2 = a.2 - (a.2 - w.2) := by ring
        rw [h3]; exact (abs_sub _ _).trans (by linarith [ha.2, hmem.2])
      by_cases hw1 : |w.1| ≤ d
      · have hϱ : |ϱ.toFun (w.1 / d)| ≤ 1 := by rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2
        have henv_eq : env w = (rad w)⁻¹ := by simp [env, hw1, hw2]
        rw [henv_eq]
        by_cases hr0 : rad w = 0
        · have hsum0 : w.1 ^ 2 + w.2 ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).1 (by simpa [rad] using hr0)
          have hw10 : w.1 = 0 := by nlinarith [sq_nonneg w.2]
          have hw20 : w.2 = 0 := by nlinarith [sq_nonneg w.1]
          have hw0 : w = (0, 0) := Prod.ext hw10 hw20
          have hsub0 : a - (0, 0) = a := Prod.ext (sub_zero _) (sub_zero _)
          rw [hw0]; simp [ΔY, rad, hsub0]
        · have hrpos : 0 < rad w := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
          have hge := rad_perturb_ge_half hZe_lip a w
          have hRpos : 0 < rad (w.1, ΔY a w) := lt_of_lt_of_le (by positivity) hge
          have hinv : (rad (w.1, ΔY a w))⁻¹ ≤ 2 * (rad w)⁻¹ := by
            have h1 := inv_anti₀ (by positivity : 0 < rad w / 2) hge
            simpa [div_eq_mul_inv, mul_comm] using h1
          have hΔY_le : |ΔY a w| ≤ rad (w.1, ΔY a w) := by
            dsimp only [rad]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.1])
          have hnorm_w : ‖w‖ ≤ rad w := by
            rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
            dsimp only [rad]
            refine max_le ?_ ?_
            · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.2])
            · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.1])
          have hdxZ : |dxZe a - dxZe (a - w)| ≤ (1 / 4) * rad w := by
            have h1 := hdxZe_lip a (a - w); rw [sub_sub_cancel] at h1; linarith
          have ht1 : |(rad (w.1, ΔY a w))⁻¹ * dxqe (a - w)| ≤ 2 * (C_ext1 * Mq) * (rad w)⁻¹ := by
            rw [abs_mul, abs_of_pos (inv_pos.2 hRpos)]
            calc (rad (w.1, ΔY a w))⁻¹ * |dxqe (a - w)|
                ≤ (2 * (rad w)⁻¹) * (C_ext1 * Mq) := mul_le_mul hinv (hdxqe_bd _) (abs_nonneg _) (by positivity)
              _ = 2 * (C_ext1 * Mq) * (rad w)⁻¹ := by ring
          have ht2 : |(ΔY a w) * (rad (w.1, ΔY a w))⁻¹ ^ 3 * (dxZe a - dxZe (a - w)) * qe (a - w)| ≤
              (C_ext1 * Mq) * (rad w)⁻¹ := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos (inv_pos.2 hRpos) 3)]
            have hR1 : |ΔY a w| * (rad (w.1, ΔY a w))⁻¹ ^ 3 ≤ 4 * (rad w)⁻¹ ^ 2 := by
              calc |ΔY a w| * (rad (w.1, ΔY a w))⁻¹ ^ 3
                  ≤ rad (w.1, ΔY a w) * (rad (w.1, ΔY a w))⁻¹ ^ 3 :=
                    mul_le_mul_of_nonneg_right hΔY_le (by positivity)
                _ = (rad (w.1, ΔY a w))⁻¹ ^ 2 := by field_simp [hRpos.ne']
                _ ≤ (2 * (rad w)⁻¹) ^ 2 := pow_le_pow_left₀ (inv_pos.2 hRpos).le hinv 2
                _ = 4 * (rad w)⁻¹ ^ 2 := by ring
            calc |ΔY a w| * (rad (w.1, ΔY a w))⁻¹ ^ 3 * |dxZe a - dxZe (a - w)| * |qe (a - w)|
                ≤ (4 * (rad w)⁻¹ ^ 2) * ((1 / 4) * rad w) * (C_ext1 * Mq) := by
                  gcongr; exact hqe0_bd _
              _ = (C_ext1 * Mq) * (rad w)⁻¹ := by field_simp [hrpos.ne']
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (2 * π)⁻¹)]
          have hsub : |(rad (w.1, ΔY a w))⁻¹ * dxqe (a - w) -
              (ΔY a w) * (rad (w.1, ΔY a w))⁻¹ ^ 3 * (dxZe a - dxZe (a - w)) * qe (a - w)| ≤
              4 * (C_ext1 * Mq) * (rad w)⁻¹ := by
            have := abs_sub ((rad (w.1, ΔY a w))⁻¹ * dxqe (a - w))
              ((ΔY a w) * (rad (w.1, ΔY a w))⁻¹ ^ 3 * (dxZe a - dxZe (a - w)) * qe (a - w))
            have hnn : 0 ≤ C_ext1 * Mq * (rad w)⁻¹ := by positivity
            linarith
          calc (2 * π)⁻¹ * |ϱ.toFun (w.1 / d)| *
                |(rad (w.1, ΔY a w))⁻¹ * dxqe (a - w) -
                  (ΔY a w) * (rad (w.1, ΔY a w))⁻¹ ^ 3 * (dxZe a - dxZe (a - w)) * qe (a - w)|
              ≤ (2 * π)⁻¹ * 1 * (4 * (C_ext1 * Mq) * (rad w)⁻¹) := by gcongr
            _ = 4 * (2 * π)⁻¹ * (C_ext1 * Mq) * (rad w)⁻¹ := by ring
      · obtain ⟨r0, hr0, hsupp⟩ := ϱ.support
        have h0 : ϱ.toFun (w.1 / d) = 0 := hsupp _ (le_of_lt (by
          rw [abs_div, abs_of_pos hd_pos]; exact lt_of_lt_of_le hr0 ((one_le_div hd_pos).2 (le_of_not_ge hw1))))
        rw [h0]; simp only [mul_zero, zero_mul, abs_zero]
        refine mul_nonneg (by positivity) (by dsimp only [env]; split_ifs; exact inv_nonneg.2 (Real.sqrt_nonneg _); exact le_rfl)
    · rw [Set.indicator_of_notMem hmem, abs_zero]
      refine mul_nonneg (by positivity) (by dsimp only [env]; split_ifs; exact inv_nonneg.2 (Real.sqrt_nonneg _); exact le_rfl)
  -- Measurability of `F a` and `F' a`:
  have hF_meas : ∀ a : ℝ × ℝ, AEStronglyMeasurable (F a) (volume : Measure (ℝ × ℝ)) := fun a => by
    have hrad_m : Measurable (fun w : ℝ × ℝ => rad (w.1, ΔY a w)) :=
      ((continuous_fst.pow 2).add
        (((continuous_snd.add continuous_const).sub (hZe_cd2.continuous.comp (continuous_const.sub continuous_id))).pow 2)).sqrt.measurable
    have h1 : Measurable (fun w : ℝ × ℝ => (2 * π)⁻¹ * ϱ.toFun (w.1 / d) * (rad (w.1, ΔY a w))⁻¹ * qe (a - w)) :=
      ((measurable_const.mul (ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const d))).mul hrad_m.inv).mul
        (hqe_cd1.continuous.measurable.comp (measurable_const.sub measurable_id))
    have hset : MeasurableSet ((fun w : ℝ × ℝ => a.2 - w.2) ⁻¹' P.E) :=
      (continuous_const.sub continuous_snd).measurable hE_meas
    have hEq : F a = ((fun w : ℝ × ℝ => a.2 - w.2) ⁻¹' P.E).indicator
        (fun w => (2 * π)⁻¹ * ϱ.toFun (w.1 / d) * (rad (w.1, ΔY a w))⁻¹ * qe (a - w)) := by
      funext w; by_cases h : a.2 - w.2 ∈ P.E <;> simp [F, h]
    rw [hEq]; exact h1.aestronglyMeasurable.indicator hset
  have hF'_meas : ∀ a : ℝ × ℝ, AEStronglyMeasurable (F' a) (volume : Measure (ℝ × ℝ)) := fun a => by
    have hΔY_c : Continuous (fun w : ℝ × ℝ => ΔY a w) :=
      (continuous_snd.add continuous_const).sub (hZe_cd2.continuous.comp (continuous_const.sub continuous_id))
    have hrad_m : Measurable (fun w : ℝ × ℝ => rad (w.1, ΔY a w)) :=
      ((continuous_fst.pow 2).add (hΔY_c.pow 2)).sqrt.measurable
    have hdxqe_c : Continuous dxqe :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), 0)).continuous.comp
        (hqe_cd1.continuous_fderiv (by simp))
    have h1 : Measurable (fun w : ℝ × ℝ => (2 * π)⁻¹ * ϱ.toFun (w.1 / d) *
        ((rad (w.1, ΔY a w))⁻¹ * dxqe (a - w) -
         (ΔY a w) * (rad (w.1, ΔY a w))⁻¹ ^ 3 * (dxZe a - dxZe (a - w)) * qe (a - w))) :=
      (measurable_const.mul (ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const d))).mul
        ((hrad_m.inv.mul (hdxqe_c.measurable.comp (measurable_const.sub measurable_id))).sub
          (((hΔY_c.measurable.mul (hrad_m.inv.pow_const 3)).mul
            (measurable_const.sub (hdxZe_cd.continuous.measurable.comp (measurable_const.sub measurable_id)))).mul
            (hqe_cd1.continuous.measurable.comp (measurable_const.sub measurable_id))))
    have hset : MeasurableSet ((fun w : ℝ × ℝ => a.2 - w.2) ⁻¹' P.E) :=
      (continuous_const.sub continuous_snd).measurable hE_meas
    have hEq : F' a = ((fun w : ℝ × ℝ => a.2 - w.2) ⁻¹' P.E).indicator
        (fun w => (2 * π)⁻¹ * ϱ.toFun (w.1 / d) *
          ((rad (w.1, ΔY a w))⁻¹ * dxqe (a - w) -
           (ΔY a w) * (rad (w.1, ΔY a w))⁻¹ ^ 3 * (dxZe a - dxZe (a - w)) * qe (a - w))) := by
      funext w; by_cases h : a.2 - w.2 ∈ P.E <;> simp [F', h]
    rw [hEq]; exact h1.aestronglyMeasurable.indicator hset
  -- Identify `Tcut ϱ d 1 P Z q a = ∫ w, F a w` for `a.2 ∈ P.E`:
  have hTcut_eq : ∀ a : ℝ × ℝ, a.2 ∈ P.E → Tcut ϱ d 1 P Z q a = ∫ w : ℝ × ℝ, F a w := fun a ha => by
    have hF_int : Integrable (F a) (volume : Measure (ℝ × ℝ)) :=
      (henv_int.const_mul _).mono' (hF_meas a) (Eventually.of_forall (hboundF a ha))
    have hshift_eq : ∫ w : ℝ × ℝ, F a w = ∫ p : ℝ × ℝ, F a (a - p) :=
      (Measure.measurePreserving_sub_left (volume : Measure (ℝ × ℝ)) a).integral_comp
        (Homeomorph.subLeft a).measurableEmbedding (F a) |>.symm
    rw [hshift_eq]
    have hsub_int : Integrable (fun p : ℝ × ℝ => F a (a - p)) (volume : Measure (ℝ × ℝ)) :=
      ((Measure.measurePreserving_sub_left (volume : Measure (ℝ × ℝ)) a).integrable_comp_emb
        (Homeomorph.subLeft a).measurableEmbedding (g := F a)).2 hF_int
    rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
    unfold Tcut
    refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
    dsimp only
    rw [← integral_indicator hE_meas]
    refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
    have hy' : a.2 - (a - (x', y')).2 = y' := by simp
    dsimp only [F]
    rw [hy']
    by_cases hmem : y' ∈ P.E
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
      have hsub_p : a - (a - (x', y')) = (x', y') := sub_sub_cancel a (x', y')
      have hΔY_eq : ΔY a (a - (x', y')) = a.2 - y' + Z a - Z (x', y') := by
        dsimp only [ΔY]; rw [hsub_p, hZe_eq a ⟨trivial, ha⟩, hZe_eq (x', y') ⟨trivial, hmem⟩]; simp
      have hΔY_bd : |ΔY a (a - (x', y'))| ≤ 2 * P.hi + 1 / 2 := by
        dsimp only [ΔY]; rw [hsub_p]
        have hZa : |Ze a| ≤ 1 / 4 := by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hZe_bd 0 (Nat.zero_le 2) a
        have hZp : |Ze (x', y')| ≤ 1 / 4 := by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hZe_bd 0 (Nat.zero_le 2) (x', y')
        have h1 : |a.2 - y'| ≤ 2 * P.hi := (abs_sub _ _).trans (by linarith [ha.2, hmem.2])
        have h2 := abs_add_le (a.2 - y') (Ze a - Ze (x', y'))
        have h3 := abs_sub (Ze a) (Ze (x', y'))
        have : (a - (x', y')).2 + Ze a - Ze (x', y') = (a.2 - y') + (Ze a - Ze (x', y')) := by simp; ring
        rw [this]; linarith
      have hϱ2 : ϱ.toFun ((a.2 - y' + Z a - Z (x', y')) / d) = 1 :=
        ϱ.one _ (by rw [← hΔY_eq, abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]; linarith)
      unfold Gcut rad
      rw [div_one, div_one, hϱ2, hsub_p, hqe_eq (x', y') ⟨trivial, hmem⟩, hΔY_eq]
      simp only [Prod.fst_sub, mul_one, div_eq_mul_inv]
      ring
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
  -- Pointwise `HasDerivAt` of `x ↦ F (x, y) w` for `w ≠ (0, 0)`:
  have hderiv_pt : ∀ y : ℝ, y ∈ P.E → ∀ w : ℝ × ℝ, w ≠ (0, 0) → ∀ x : ℝ,
      HasDerivAt (fun t => F (t, y) w) (F' (x, y) w) x := fun y _ w hw x => by
    have hrad_pos : 0 < rad w := by
      dsimp only [rad]
      refine Real.sqrt_pos.2 ?_
      by_contra hle; push Not at hle
      have hw1 : w.1 = 0 := by nlinarith [sq_nonneg w.2]
      have hw2 : w.2 = 0 := by nlinarith [sq_nonneg w.1]
      exact hw (Prod.ext hw1 hw2)
    have hRpos : 0 < rad (w.1, ΔY (x, y) w) :=
      lt_of_lt_of_le (by positivity) (rad_perturb_ge_half hZe_lip (x, y) w)
    have hsq_pos : 0 < w.1 ^ 2 + (ΔY (x, y) w) ^ 2 := by
      have : 0 < rad (w.1, ΔY (x, y) w) ^ 2 := sq_pos_of_pos hRpos
      rwa [show rad (w.1, ΔY (x, y) w) ^ 2 = w.1 ^ 2 + (ΔY (x, y) w) ^ 2 from Real.sq_sqrt (by positivity)] at this
    dsimp only [F, F']
    by_cases hmem : y - w.2 ∈ P.E
    · simp only [Set.indicator_of_mem hmem]
      have hpair : ∀ (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ), ContDiff ℝ (1 : ℕ) g →
          HasDerivAt (fun t => g (t - p.1, p.2)) (fderiv ℝ g (x - p.1, p.2) (1, 0)) x := fun g p hg => by
        have h1 : HasDerivAt (fun t : ℝ => (t - p.1, p.2)) ((1 : ℝ), (0 : ℝ)) x :=
          (hasDerivAt_id x |>.sub_const p.1).prodMk (hasDerivAt_const x p.2)
        exact (hg.differentiable (by simp) (x - p.1, p.2)).hasFDerivAt.comp_hasDerivAt x h1
      have hZe1 : HasDerivAt (fun t => Ze (t, y)) (dxZe (x, y)) x := by
        simpa [dxZe] using hpair Ze (0, y) (hZe_cd2.of_le (by norm_num))
      have hZe2 : HasDerivAt (fun t => Ze ((t, y) - w)) (dxZe ((x, y) - w)) x := by
        simpa [dxZe, Prod.sub_def] using hpair Ze (w.1, y - w.2) (hZe_cd2.of_le (by norm_num))
      have hΔY_d : HasDerivAt (fun t => ΔY (t, y) w) (dxZe (x, y) - dxZe ((x, y) - w)) x := by
        have h1 := ((hasDerivAt_const x w.2).add hZe1).sub hZe2
        convert h1 using 1
        ring
      have hqe_d : HasDerivAt (fun t => qe ((t, y) - w)) (dxqe ((x, y) - w)) x := by
        simpa [dxqe, Prod.sub_def] using hpair qe (w.1, y - w.2) hqe_cd1
      have hsq_d : HasDerivAt (fun t => w.1 ^ 2 + (ΔY (t, y) w) ^ 2)
          (2 * ΔY (x, y) w * (dxZe (x, y) - dxZe ((x, y) - w))) x := by
        have h1 := hΔY_d.pow 2
        have h2 := (hasDerivAt_const x (w.1 ^ 2)).add h1
        convert h2 using 1; ring
      have hsqrt_d : HasDerivAt (fun t => rad (w.1, ΔY (t, y) w))
          (ΔY (x, y) w * (rad (w.1, ΔY (x, y) w))⁻¹ * (dxZe (x, y) - dxZe ((x, y) - w))) x := by
        have h1 := hsq_d.sqrt hsq_pos.ne'
        have hRne : √(w.1 ^ 2 + ΔY (x, y) w ^ 2) ≠ 0 := hRpos.ne'
        have hEq : (2 * ΔY (x, y) w * (dxZe (x, y) - dxZe ((x, y) - w))) / (2 * √(w.1 ^ 2 + ΔY (x, y) w ^ 2)) =
            ΔY (x, y) w * (rad (w.1, ΔY (x, y) w))⁻¹ * (dxZe (x, y) - dxZe ((x, y) - w)) := by
          dsimp only [rad]; field_simp [hRne]
        simpa [rad, hEq] using h1
      have hinv_d : HasDerivAt (fun t => (rad (w.1, ΔY (t, y) w))⁻¹)
          (-(ΔY (x, y) w) * (rad (w.1, ΔY (x, y) w))⁻¹ ^ 3 * (dxZe (x, y) - dxZe ((x, y) - w))) x := by
        have h1 := hsqrt_d.inv hRpos.ne'
        convert h1 using 1; field_simp [hRpos.ne']
      have hprod := (hinv_d.mul hqe_d).const_mul ((2 * π)⁻¹ * ϱ.toFun (w.1 / d))
      convert hprod using 1
      · funext t; dsimp only [Pi.mul_apply]; ring
      · ring
    · simp only [Set.indicator_of_notMem hmem]; exact hasDerivAt_const x 0
  -- Differentiating under the integral sign gives `dxT ϱ (some d) 1 P Z q a = ∫ w, F' a w`!
  have hdxT_eq : ∀ a : ℝ × ℝ, a.2 ∈ P.E →
      HasDerivAt (fun t => Tcut ϱ d 1 P Z q (t, a.2)) (∫ w : ℝ × ℝ, F' a w) a.1 := fun a ha => by
    have hcongr : (fun t => Tcut ϱ d 1 P Z q (t, a.2)) = fun t => ∫ w : ℝ × ℝ, F (t, a.2) w :=
      funext fun t => hTcut_eq (t, a.2) ha
    rw [hcongr]
    have hae_ne0 : ∀ᵐ w : ℝ × ℝ ∂volume, w ≠ (0, 0) := by
      rw [ae_iff]; simp
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) Filter.univ_mem
      (Eventually.of_forall fun t => hF_meas (t, a.2))
      ((henv_int.const_mul _).mono' (hF_meas a) (Eventually.of_forall (hboundF a ha)))
      (hF'_meas a)
      (Eventually.of_forall fun w x _ => hboundF' (x, a.2) ha w)
      (henv_int.const_mul _)
      (by filter_upwards [hae_ne0] with w hw x _ using hderiv_pt a.2 ha w hw x)
    exact hres.2
  have hdxT_val : ∀ a : ℝ × ℝ, a.2 ∈ P.E → dxT ϱ (some d) 1 P Z q a = ∫ w : ℝ × ℝ, F' a w := fun a ha =>
    (hdxT_eq a ha).deriv
  -- Continuity of `a ↦ ∫ w, F' a w` on `univ ×ˢ P.E` via `continuousWithinAt_of_dominated`!
  refine ⟨fun a₀ ha₀ => ?_, fun a ha => (hdxT_eq a ha).differentiableAt⟩
  have hcont_int : ContinuousWithinAt (fun a : ℝ × ℝ => ∫ w : ℝ × ℝ, F' a w) (univ ×ˢ P.E) a₀ := by
    have hdxqe_c : Continuous dxqe :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), 0)).continuous.comp
        (hqe_cd1.continuous_fderiv (by simp))
    refine continuousWithinAt_of_dominated
      (Eventually.of_forall fun a => hF'_meas a)
      (eventually_nhdsWithin_of_forall fun a ha => Eventually.of_forall (hboundF' a ha.2))
      (henv_int.const_mul _) ?_
    -- Null set of bad `w`: `w = (0, 0)` OR `a₀.2 - w.2 ∈ {-P.hi, -P.lo, P.lo, P.hi}`:
    have hae_good : ∀ᵐ w : ℝ × ℝ ∂volume, w ≠ (0, 0) ∧
        a₀.2 - w.2 ≠ -P.hi ∧ a₀.2 - w.2 ≠ -P.lo ∧ a₀.2 - w.2 ≠ P.lo ∧ a₀.2 - w.2 ≠ P.hi := by
      have h0 : ∀ᵐ w : ℝ × ℝ ∂volume, w ≠ (0, 0) := by rw [ae_iff]; simp
      have hline : ∀ c : ℝ, ∀ᵐ w : ℝ × ℝ ∂volume, a₀.2 - w.2 ≠ c := fun c => by
        have h1 : ∀ᵐ y : ℝ ∂volume, y ≠ a₀.2 - c := by rw [ae_iff]; simp
        have h2 := Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) |>.ae h1
        rw [← Measure.volume_eq_prod] at h2
        filter_upwards [h2] with w hw hc; exact hw (by linarith)
      filter_upwards [h0, hline (-P.hi), hline (-P.lo), hline P.lo, hline P.hi] with w h0 h1 h2 h3 h4
      exact ⟨h0, h1, h2, h3, h4⟩
    filter_upwards [hae_good] with w ⟨hw0, h1, h2, h3, h4⟩
    -- Near `a₀`, `a.2 - w.2 ∈ P.E` is locally constant (either open interior or open exterior)!
    have hRpos : 0 < rad (w.1, ΔY a₀ w) := by
      have hrpos : 0 < rad w := by
        dsimp only [rad]; refine Real.sqrt_pos.2 ?_
        by_contra hle; push Not at hle
        exact hw0 (Prod.ext (by nlinarith [sq_nonneg w.2]) (by nlinarith [sq_nonneg w.1]))
      exact lt_of_lt_of_le (by positivity) (rad_perturb_ge_half hZe_lip a₀ w)
    have hinner_cont : ContinuousAt (fun a : ℝ × ℝ => (2 * π)⁻¹ * ϱ.toFun (w.1 / d) *
        ((rad (w.1, ΔY a w))⁻¹ * dxqe (a - w) -
         (ΔY a w) * (rad (w.1, ΔY a w))⁻¹ ^ 3 * (dxZe a - dxZe (a - w)) * qe (a - w))) a₀ := by
      have hΔY_ca : Continuous (fun a : ℝ × ℝ => ΔY a w) :=
        (continuous_const.add hZe_cd2.continuous).sub (hZe_cd2.continuous.comp (continuous_id.sub continuous_const))
      have hrad_ca : Continuous (fun a : ℝ × ℝ => rad (w.1, ΔY a w)) :=
        (continuous_const.add (hΔY_ca.pow 2)).sqrt
      have hinv_ca : ContinuousAt (fun a : ℝ × ℝ => (rad (w.1, ΔY a w))⁻¹) a₀ :=
        hrad_ca.continuousAt.inv₀ hRpos.ne'
      refine (continuousAt_const.mul ?_)
      refine (hinv_ca.mul (hdxqe_c.continuousAt.comp (continuous_id.sub continuous_const).continuousAt)).sub ?_
      exact (((hΔY_ca.continuousAt.mul (hinv_ca.pow 3)).mul
        (hdxZe_cd.continuous.continuousAt.sub
          (hdxZe_cd.continuous.continuousAt.comp (continuous_id.sub continuous_const).continuousAt))).mul
        (hqe_cd1.continuous.continuousAt.comp (continuous_id.sub continuous_const).continuousAt))
    by_cases hmem : a₀.2 - w.2 ∈ P.E
    · have hint_open : a₀.2 - w.2 ∈ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi := by
        rw [hE] at hmem
        rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · left; exact ⟨lt_of_le_of_ne ha h1.symm, lt_of_le_of_ne hb h2⟩
        · right; exact ⟨lt_of_le_of_ne ha h3.symm, lt_of_le_of_ne hb h4⟩
      have hopen : IsOpen ((fun a : ℝ × ℝ => a.2 - w.2) ⁻¹' (Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi)) :=
        (isOpen_Ioo.union isOpen_Ioo).preimage (continuous_snd.sub continuous_const)
      have heq : (fun a => F' a w) =ᶠ[𝓝 a₀] fun a => (2 * π)⁻¹ * ϱ.toFun (w.1 / d) *
          ((rad (w.1, ΔY a w))⁻¹ * dxqe (a - w) -
           (ΔY a w) * (rad (w.1, ΔY a w))⁻¹ ^ 3 * (dxZe a - dxZe (a - w)) * qe (a - w)) := by
        filter_upwards [hopen.mem_nhds hint_open] with a ha
        have haE : a.2 - w.2 ∈ P.E := by
          rw [hE]; rcases ha with ⟨x, y⟩ | ⟨x, y⟩
          · left; exact ⟨x.le, y.le⟩
          · right; exact ⟨x.le, y.le⟩
        simp [F', haE]
      exact (hinner_cont.congr heq.symm).continuousWithinAt
    · have hopen : IsOpen ((fun a : ℝ × ℝ => a.2 - w.2) ⁻¹' P.Eᶜ) := by
        rw [hE]
        exact (isClosed_Icc.union isClosed_Icc).isOpen_compl.preimage (continuous_snd.sub continuous_const)
      have heq : (fun a => F' a w) =ᶠ[𝓝 a₀] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hmem] with a ha
        have ha' : a.2 - w.2 ∉ P.E := ha
        simp [F', ha']
      exact (continuousAt_const.congr heq.symm).continuousWithinAt
  exact hcont_int.congr (fun a ha => hdxT_val a ha.2) (hdxT_val a₀ ha₀.2)

/-- **`ContinuousOn` of `dxT ϱ k lam P Z q` for ANY `σ > 0`, `lam ∈ [σ/2, 2σ]`, and `k = some d` or `none`!** -/
theorem dxT_continuousOn_anyLam (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) {σ : ℝ} (hσ : 0 < σ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {N : ℕ} {k : Option ℝ} {lam : ℝ} {Z Zs q : ℝ × ℝ → ℝ} {δ : ℝ},
        1 ≤ N → KindOK (max (4 * (P.hi + 1)) 12) k → (σ / 2 ≤ lam ∧ lam ≤ 2 * σ) →
        (∀ p : ℝ × ℝ, p.2 ∈ P.E → Z p = Zs p) →
        PerX (N : ℝ) Zs → 0 ≤ δ → δ ≤ ε → CmLe P 2 Zs δ →
        PerX (N : ℝ) q → ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E) →
        ContinuousOn (dxT ϱ k lam P Z q) (univ ×ˢ P.E) := by
  obtain ⟨ε₁, hε₁, hCont1⟩ := dxT_some_continuousOn_and_diff ϱ hP
  obtain ⟨ε₂, hε₂, hTend1⟩ := dxT_tendsto_scale1 ϱ hP
  obtain ⟨C_sc, hC_sc, hSc⟩ := cmLe_scaleX hP 2
  let K_sc : ℝ := C_sc * (max 1 (2 * σ)) ^ 2
  have hK_sc : 0 < K_sc := by dsimp only [K_sc]; positivity
  refine ⟨min ε₁ ε₂ / K_sc, div_pos (lt_min hε₁ hε₂) hK_sc, ?_⟩
  intro N k lam Z Zs q δ hN hk ⟨hlam_lo, hlam_hi⟩ hZ_eq hZs_per hδ0 hδε hZs_cm hq_per hq_cd
  have hlam_pos : 0 < lam := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.1 hN)
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE]; exact measurableSet_Icc.union measurableSet_Icc
  let Zsc : ℝ × ℝ → ℝ := fun w => Zs (lam * w.1, w.2)
  let qsc : ℝ × ℝ → ℝ := fun w => q (lam * w.1, w.2)
  have hZsc_per : PerX ((N : ℝ) / lam) Zsc := fun w => by
    dsimp only [Zsc]; have hm : lam * (w.1 + 2 * π * ((N : ℝ) / lam)) = lam * w.1 + 2 * π * (N : ℝ) := by
      field_simp [hlam_pos.ne']
    rw [hm]; exact hZs_per (lam * w.1, w.2)
  have hqsc_per : PerX ((N : ℝ) / lam) qsc := fun w => by
    dsimp only [qsc]; have hm : lam * (w.1 + 2 * π * ((N : ℝ) / lam)) = lam * w.1 + 2 * π * (N : ℝ) := by
      field_simp [hlam_pos.ne']
    rw [hm]; exact hq_per (lam * w.1, w.2)
  have hZsc_cm : CmLe P 2 Zsc (K_sc * δ) := cmLe_mono (hSc hlam_pos hδ0 hZs_cm) (by
    have hpow : (max 1 lam) ^ 2 ≤ (max 1 (2 * σ)) ^ 2 :=
      pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) (max_le_max_left 1 hlam_hi) 2
    dsimp only [K_sc]; gcongr)
  have hqsc_cd : ContDiffOn ℝ (1 : ℕ) qsc (univ ×ˢ P.E) := by
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (lam • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    exact hq_cd.comp L.contDiff.contDiffOn fun w hw => ⟨trivial, hw.2⟩
  have hδs : K_sc * δ ≤ min ε₁ ε₂ := by
    have h1 := mul_le_mul_of_nonneg_left hδε hK_sc.le
    rwa [mul_div_cancel₀ _ hK_sc.ne'] at h1
  have hcongr_Z : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, dxT ϱ k lam P Z q p = dxT ϱ k lam P Zs q p := fun p hp =>
    dxT_congr_Z ϱ k lam P hZ_eq hp.2
  refine ContinuousOn.congr ?_ hcongr_Z
  cases k with
  | some d =>
    have hd4 : 4 * (P.hi + 1) ≤ d := (le_max_left _ _).trans hk
    have h1 := (hCont1 (div_pos hN_pos hlam_pos) hd4 (mul_nonneg hK_sc.le hδ0)
      (hδs.trans (min_le_left _ _)) hZsc_cm hqsc_per hqsc_cd).1
    have h2 : ContinuousOn (fun p : ℝ × ℝ => lam⁻¹ * dxT ϱ (some d) 1 P Zsc qsc (p.1 / lam, p.2)) (univ ×ˢ P.E) :=
      continuousOn_const.mul (h1.comp ((continuous_fst.div_const lam).prodMk continuous_snd).continuousOn
        fun p hp => ⟨trivial, hp.2⟩)
    refine h2.congr fun p _ => ?_
    have hsc := dxT_scaleX_cut ϱ d hlam_pos P Zs q p
    change dxT ϱ (some d) lam P Zs q p = lam⁻¹ * dxT ϱ (some d) 1 P Zsc qsc (p.1 / lam, p.2)
    rw [← hsc, inv_mul_cancel_left₀ hlam_pos.ne']
  | none =>
    obtain ⟨ht1, C_c, hCc_nn, hCauchy⟩ := hTend1 (div_pos hN_pos hlam_pos) hZsc_per
      (mul_nonneg hK_sc.le hδ0) (hδs.trans (min_le_right _ _)) hZsc_cm hqsc_per hqsc_cd
    -- Uniform convergence of `n ↦ dxT ϱ (some (d₀ + n)) 1 P Zsc qsc` to `dxT ϱ none 1 P Zsc qsc` on `univ ×ˢ P.E`:
    let d₀ : ℝ := max (4 * (P.hi + 1)) 12
    have hd₀_pos : 0 < d₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hseq_cont : ∀ n : ℕ, ContinuousOn (dxT ϱ (some (d₀ + n)) 1 P Zsc qsc) (univ ×ˢ P.E) := fun n =>
      (hCont1 (div_pos hN_pos hlam_pos) (by linarith [le_max_left (4 * (P.hi + 1)) 12, Nat.cast_nonneg (α := ℝ) n])
        (mul_nonneg hK_sc.le hδ0) (hδs.trans (min_le_left _ _)) hZsc_cm hqsc_per hqsc_cd).1
    have hunif : TendstoUniformlyOn (fun n : ℕ => dxT ϱ (some (d₀ + n)) 1 P Zsc qsc)
        (dxT ϱ none 1 P Zsc qsc) atTop (univ ×ˢ P.E) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (C_c / ε)
      refine Filter.eventually_atTop.2 ⟨N₁, fun n hn p hp => ?_⟩
      have hdn_ge : d₀ ≤ d₀ + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdn_pos : 0 < d₀ + n := lt_of_lt_of_le hd₀_pos hdn_ge
      have hbd : |dxT ϱ none 1 P Zsc qsc p - dxT ϱ (some (d₀ + n)) 1 P Zsc qsc p| ≤ C_c / (d₀ + n) := by
        have hlim : Tendsto (fun d₂ => |dxT ϱ (some d₂) 1 P Zsc qsc p - dxT ϱ (some (d₀ + n)) 1 P Zsc qsc p|)
            atTop (𝓝 |dxT ϱ none 1 P Zsc qsc p - dxT ϱ (some (d₀ + n)) 1 P Zsc qsc p|) :=
          ((ht1 p hp.2).sub_const _).abs
        refine le_of_tendsto hlim ?_
        filter_upwards [Filter.eventually_ge_atTop (d₀ + n)] with d₂ hd₂
        rw [abs_sub_comm]
        exact hCauchy (d₀ + n) d₂ hdn_ge hd₂ p hp.2
      rw [Real.dist_eq]
      calc |dxT ϱ none 1 P Zsc qsc p - dxT ϱ (some (d₀ + n)) 1 P Zsc qsc p|
          ≤ C_c / (d₀ + n) := hbd
        _ < ε := by
          rw [div_lt_iff₀ hdn_pos]
          have h1 : C_c / ε < (n : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast hn)
          have h2 := (div_lt_iff₀ hε).1 h1
          nlinarith
    have hcont_none1 : ContinuousOn (dxT ϱ none 1 P Zsc qsc) (univ ×ˢ P.E) :=
      hunif.continuousOn (Eventually.of_forall hseq_cont).frequently
    have h2 : ContinuousOn (fun p : ℝ × ℝ => lam⁻¹ * dxT ϱ none 1 P Zsc qsc (p.1 / lam, p.2)) (univ ×ˢ P.E) :=
      continuousOn_const.mul (hcont_none1.comp ((continuous_fst.div_const lam).prodMk continuous_snd).continuousOn
        fun p hp => ⟨trivial, hp.2⟩)
    refine h2.congr fun p hp => ?_
    have ht_lam : Tendsto (fun d' => dxT ϱ (some d') lam P Zs q p) atTop
        (𝓝 (lam⁻¹ * dxT ϱ none 1 P Zsc qsc (p.1 / lam, p.2))) := by
      refine ((ht1 (p.1 / lam, p.2) hp.2).const_mul lam⁻¹).congr fun d' => ?_
      have hsc := dxT_scaleX_cut ϱ d' hlam_pos P Zs q p
      change lam⁻¹ * dxT ϱ (some d') 1 P Zsc qsc (p.1 / lam, p.2) = dxT ϱ (some d') lam P Zs q p
      rw [← hsc, inv_mul_cancel_left₀ hlam_pos.ne']
    exact ht_lam.limUnder_eq

/-- **`ContinuousOn` of `R0Op` and `RvOp` on `univ ×ˢ P.E`** for ANY `σ > 0` and `lamf, lam ∈ [σ/2, 2σ]`. -/
theorem R0Op_RvOp_continuousOn_anyLam (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {σ : ℝ} (hσ : 0 < σ) (m : ℕ) (hm : 7 ≤ m) (N₀ : ℝ) (hN₀ : 0 < N₀) :
    ∃ ε d₀ : ℝ, 0 < ε ∧ max (4 * (P.hi + 1)) 12 ≤ d₀ ∧
      ∀ {N : ℕ} {k : Option ℝ} {lamf lam Bhat : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ}
        {Z Z₁ Z₂ f : ℝ × ℝ → ℝ} {a b : ℝ → ℝ} {δ₁ δ₂ bΦ : ℝ},
        1 ≤ N → N₀ ≤ (N : ℝ) → KindOK d₀ k →
        (σ / 2 ≤ lamf ∧ lamf ≤ 2 * σ) → (σ / 2 ≤ lam ∧ lam ≤ 2 * σ) →
        (∀ p : ℝ × ℝ, p.2 ∈ P.E → Z p = Z₁ p + Z₂ p) →
        (∀ p : ℝ × ℝ, Z₁ p = a p.2 * cos p.1 + b p.2 * sin p.1) →
        CmLe P (m + 2) Z₁ δ₁ → PerX (N : ℝ) Z₂ → CmLe P (m + 2) Z₂ δ₂ →
        PerX (N : ℝ) Φ → FieldCmLe (m + 2) Φ bΦ →
        0 ≤ δ₁ → 0 ≤ δ₂ → 0 ≤ bΦ → δ₁ + δ₂ ≤ ε →
        PerX (N : ℝ) f → ContDiffOn ℝ (1 : ℕ) f (univ ×ˢ P.E) →
        ContinuousOn (R0Op ϱ k P lamf lam Bhat Φ Z f) (univ ×ˢ P.E) ∧
        ContinuousOn (RvOp ϱ k P lamf lam Bhat Φ Z f) (univ ×ˢ P.E) := by
  obtain ⟨C_dec, ε_dec, d_dec, _, hε_dec, hd_dec, hDec⟩ :=
    cSmOp_and_mMultOp_shift_decomp_anyLam ϱ hP hσ m hm N₀ hN₀
  obtain ⟨ε_dx, hε_dx, hDxC⟩ := dxT_continuousOn_anyLam ϱ hP hσ
  refine ⟨min ε_dec ε_dx, max (max (4 * (P.hi + 1)) 12) d_dec, lt_min hε_dec hε_dx, le_max_left _ _, ?_⟩
  intro N k lamf lam Bhat Φ Z Z₁ Z₂ f a b δ₁ δ₂ bΦ
    hN hN₀_le hk hlamf hlam hZ_eq hZ₁ hZ₁_cm hZ₂_per hZ₂_cm hΦ_per hΦ_cm
    hδ₁ hδ₂ hbΦ hδ_sum hf_per hf_cd
  have hk_dec : KindOK d_dec k := by cases k with | none => trivial | some d => exact (le_max_right _ _).trans hk
  have hk_dx : KindOK (max (4 * (P.hi + 1)) 12) k := by
    cases k with | none => trivial | some d => exact (le_max_left _ _).trans hk
  have hdec := hDec N k lamf lam Bhat Φ Z Z₁ Z₂ a b δ₁ δ₂ bΦ hN hN₀_le hk_dec hlamf hlam
    hZ_eq hZ₁ hZ₁_cm hZ₂_per hZ₂_cm hΦ_per hΦ_cm hδ₁ hδ₂ hbΦ (hδ_sum.trans (min_le_left _ _))
  obtain ⟨_, _, ⟨_, _, _, _, hm_cm, _, _⟩⟩ := hdec
  have hm_cont : ContinuousOn (mMultOp ϱ k P lam Bhat Φ Z) (univ ×ˢ P.E) := hm_cm.1.continuousOn
  have hZs_per : PerX (N : ℝ) (fun p => Z₁ p + Z₂ p) := fun p => by
    dsimp only
    have h1 : Z₁ (p.1 + 2 * π * (N : ℝ), p.2) = Z₁ p := by
      rw [hZ₁, hZ₁, show p.1 + 2 * π * (N : ℝ) = p.1 + (N : ℕ) * (2 * π) by ring,
        Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
    rw [h1, hZ₂_per p]
  have hZs_cm2 : CmLe P 2 (fun p => Z₁ p + Z₂ p) (δ₁ + δ₂) := by
    have h1 := cmLe_add hP hZ₁_cm hZ₂_cm
    exact ⟨h1.1.of_le (Nat.cast_le.2 (by omega)), fun i hi p hp => h1.2 i (by omega) p hp⟩
  have hZ0_cm2 : CmLe P 2 (fun _ : ℝ × ℝ => (0 : ℝ)) 0 := by
    refine ⟨contDiff_const.contDiffOn, fun i _ p _ => ?_⟩
    cases i with
    | zero => simp
    | succ r => rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero r)]; simp
  have hp_sm : ContDiff ℝ ∞ P.p := by
    have heq : P.p = fun t => -deriv P.b t := funext fun t => by rw [hP.b_deriv]; ring
    rw [heq]; exact (contDiff_infty_iff_deriv.1 hP.b_smooth).2.neg
  have hpf_cd : ContDiffOn ℝ (1 : ℕ) (fun r => P.p r.2 * f r) (univ ×ˢ P.E) :=
    ((hp_sm.of_le (by simp)).comp contDiff_snd).contDiffOn.mul hf_cd
  have hφf_cd : ContDiffOn ℝ (1 : ℕ) (fun r => P.φ r.2 * f r) (univ ×ˢ P.E) :=
    ((hP.φ_smooth.of_le (by simp)).comp contDiff_snd).contDiffOn.mul hf_cd
  have hdx1_p := hDxC hN hk_dx hlam hZ_eq hZs_per (add_nonneg hδ₁ hδ₂) (hδ_sum.trans (min_le_right _ _))
    hZs_cm2 (fun p => by dsimp only; rw [hf_per p]) hpf_cd
  have hdx2_p := hDxC (k := none) hN trivial hlamf (fun _ _ => rfl) (fun _ => rfl) le_rfl hε_dx.le
    hZ0_cm2 (fun p => by dsimp only; rw [hf_per p]) hpf_cd
  have hdx1_φ := hDxC hN hk_dx hlam hZ_eq hZs_per (add_nonneg hδ₁ hδ₂) (hδ_sum.trans (min_le_right _ _))
    hZs_cm2 (fun p => by dsimp only; rw [hf_per p]) hφf_cd
  have hdx2_φ := hDxC (k := none) hN trivial hlamf (fun _ _ => rfl) (fun _ => rfl) le_rfl hε_dx.le
    hZ0_cm2 (fun p => by dsimp only; rw [hf_per p]) hφf_cd
  have hsg_cont : ContinuousOn (fun p : ℝ × ℝ => Real.sign p.2) (univ ×ˢ P.E) := by
    intro p hp
    have hne : p.2 ≠ 0 := by intro h0; have := hp.2.1; rw [h0, abs_zero] at this; linarith [hP.lo_pos]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have heq : (fun q : ℝ × ℝ => Real.sign q.2) =ᶠ[𝓝 p] fun _ => (-1 : ℝ) := by
        filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds hlt] with q hq
        exact Real.sign_of_neg hq
      exact (continuousAt_const.congr heq.symm).continuousWithinAt
    · have heq : (fun q : ℝ × ℝ => Real.sign q.2) =ᶠ[𝓝 p] fun _ => (1 : ℝ) := by
        filter_upwards [((isOpen_Ioi (a := (0 : ℝ))).preimage continuous_snd).mem_nhds hgt] with q hq
        exact Real.sign_of_pos hq
      exact (continuousAt_const.congr heq.symm).continuousWithinAt
  constructor
  · exact (hm_cont.mul hf_cd.continuousOn).add
      ((continuousOn_const.mul hdx1_p).sub (continuousOn_const.mul hdx2_p))
  · exact (hm_cont.mul hf_cd.continuousOn).add
      ((hsg_cont.mul (hP.φ_smooth.continuous.comp continuous_snd).continuousOn).mul
        ((continuousOn_const.mul hdx1_φ).sub (continuousOn_const.mul hdx2_φ)))

/-! ### Part 3: Time-measurability of `Tcut`, `dxT`, `graphAZ`, and `lateRHS` -/

/-- Regularized integrand for `Tcut` (top-level definition so `whnf` never unfolds it). -/
private def tcutReg (ϱ : GevreyBump) (d : ℝ) (lam : ℝ → ℝ) (Z : ℝ → ℝ × ℝ → ℝ)
    (q : ℝ × ℝ → ℝ) (a : ℝ × ℝ) (n : ℕ) (s x' y' : ℝ) : ℝ :=
  (ϱ.toFun (((a.1 - x') / lam s) / d) * ϱ.toFun ((a.2 - y' + Z s a - Z s (x', y')) / d)) /
    (2 * π * √(((a.1 - x') / lam s) ^ 2 + (a.2 - y' + Z s a - Z s (x', y')) ^ 2 + ((n + 1 : ℝ)⁻¹) ^ 2)) *
    q (x', y') / lam s

/-- **Time-measurability of `Tcut ϱ d (lam s) P (Z s) q a`** via `ε`-regularized `Gcut` +
2D Riemann sums on `[-2σd, 2σd] × (Icc (-hi) (-lo) ∪ Icc lo hi)`. -/
lemma aestronglyMeasurable_Tcut (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {I : Set ℝ} (hI : MeasurableSet I) {σ d : ℝ} (hσ : 0 < σ) (hd : 4 * (P.hi + 1) ≤ d)
    {lam : ℝ → ℝ} {Z : ℝ → ℝ × ℝ → ℝ} {q : ℝ × ℝ → ℝ} {δ : ℝ}
    (hlam_m : AEStronglyMeasurable lam (volume.restrict I))
    (hlam_bd : ∀ s ∈ I, σ / 2 ≤ lam s ∧ lam s ≤ 2 * σ)
    (hZ_m : ∀ p : ℝ × ℝ, AEStronglyMeasurable (fun s => Z s p) (volume.restrict I))
    (hZ_cm : ∀ s ∈ I, CmLe P 2 (Z s) δ)
    (hδ_small : ∀ s ∈ I, ∀ p₁ p₂ : ℝ × ℝ, p₁.2 ∈ P.E → p₂.2 ∈ P.E →
      |Z s p₁ - Z s p₂| ≤ (1 / 4) * (|p₁.1 - p₂.1| / lam s + |p₁.2 - p₂.2|))
    (hq_cont : ContinuousOn q (univ ×ˢ P.E))
    (hq_bdd : ∃ Mq : ℝ, ∀ p : ℝ × ℝ, p.2 ∈ P.E → |q p| ≤ Mq)
    (a : ℝ × ℝ) (ha : a.2 ∈ P.E) :
    AEStronglyMeasurable (fun s => Tcut ϱ d (lam s) P (Z s) q a) (volume.restrict I) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hd_pos : 0 < d := by linarith
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE]; exact measurableSet_Icc.union measurableSet_Icc
  let X : ℝ := 2 * σ * d
  have hX_pos : 0 < X := by dsimp only [X]; positivity
  -- Smoothly regularized kernel `tcutReg`:
  let reg := tcutReg ϱ d lam Z q a
  have hinv_meas : Measurable (fun x : ℝ => x⁻¹) := measurable_id.inv
  -- For each `n`, `s ↦ ∫ x' in (a.1 - X)..(a.1 + X), (∫ y' in (-P.hi)..(-P.lo), reg n s x' y' + ∫ y' in P.lo..P.hi, reg n s x' y')`
  -- is `AEStronglyMeasurable` by two applications of `aestronglyMeasurable_intervalIntegral_Icc`!
  have hreg_meas_pt : ∀ n : ℕ, ∀ x' y' : ℝ,
      AEStronglyMeasurable (fun s => reg n s x' y') (volume.restrict I) := fun n x' y' => by
    dsimp only [reg, tcutReg]
    have hlam_inv : AEStronglyMeasurable (fun s => (lam s)⁻¹) (volume.restrict I) :=
      (hinv_meas.comp_aemeasurable hlam_m.aemeasurable).aestronglyMeasurable
    have hu : AEStronglyMeasurable (fun s => (a.1 - x') / lam s) (volume.restrict I) := by
      simpa [div_eq_mul_inv] using hlam_inv.const_mul (a.1 - x')
    have hv : AEStronglyMeasurable (fun s => a.2 - y' + Z s a - Z s (x', y')) (volume.restrict I) :=
      ((aestronglyMeasurable_const.add (hZ_m a)).sub (hZ_m (x', y')))
    have hϱu : AEStronglyMeasurable (fun s => ϱ.toFun (((a.1 - x') / lam s) / d)) (volume.restrict I) :=
      (ϱ.smooth.continuous.comp (continuous_id.div_const d)).comp_aestronglyMeasurable hu
    have hϱv : AEStronglyMeasurable (fun s => ϱ.toFun ((a.2 - y' + Z s a - Z s (x', y')) / d)) (volume.restrict I) :=
      (ϱ.smooth.continuous.comp (continuous_id.div_const d)).comp_aestronglyMeasurable hv
    have hden : AEStronglyMeasurable (fun s => 2 * π * √(((a.1 - x') / lam s) ^ 2 +
        (a.2 - y' + Z s a - Z s (x', y')) ^ 2 + ((n + 1 : ℝ)⁻¹) ^ 2)) (volume.restrict I) :=
      ((continuous_const.mul continuous_sqrt).comp_aestronglyMeasurable
        (((hu.pow 2).add (hv.pow 2)).add aestronglyMeasurable_const))
    have hden_inv : AEStronglyMeasurable (fun s => (2 * π * √(((a.1 - x') / lam s) ^ 2 +
        (a.2 - y' + Z s a - Z s (x', y')) ^ 2 + ((n + 1 : ℝ)⁻¹) ^ 2))⁻¹) (volume.restrict I) :=
      (hinv_meas.comp_aemeasurable hden.aemeasurable).aestronglyMeasurable
    have h1 := (((hϱu.mul hϱv).mul hden_inv).mul (aestronglyMeasurable_const (b := q (x', y')))).mul hlam_inv
    exact h1.congr (Eventually.of_forall fun s => by simp [Pi.mul_apply, div_eq_mul_inv])
  have hreg_cont_xy : ∀ n : ℕ, ∀ s ∈ I, ContinuousOn (fun p : ℝ × ℝ => reg n s p.1 p.2) (univ ×ˢ P.E) := fun n s hs => by
    dsimp only [reg, tcutReg]
    have hlam_pos : 0 < lam s := by linarith [(hlam_bd s hs).1]
    have hZc : ContinuousOn (Z s) (univ ×ˢ P.E) := (hZ_cm s hs).1.continuousOn
    have hu : ContinuousOn (fun p : ℝ × ℝ => (a.1 - p.1) / lam s) (univ ×ˢ P.E) :=
      ((continuous_const.sub continuous_fst).div_const _).continuousOn
    have hv : ContinuousOn (fun p : ℝ × ℝ => a.2 - p.2 + Z s a - Z s p) (univ ×ˢ P.E) :=
      ((continuous_const.sub continuous_snd).add continuous_const).continuousOn.sub hZc
    have hnum : ContinuousOn (fun p : ℝ × ℝ =>
        ϱ.toFun (((a.1 - p.1) / lam s) / d) * ϱ.toFun ((a.2 - p.2 + Z s a - Z s p) / d)) (univ ×ˢ P.E) :=
      ((ϱ.smooth.continuous.comp (continuous_id.div_const d)).comp_continuousOn hu).mul
        ((ϱ.smooth.continuous.comp (continuous_id.div_const d)).comp_continuousOn hv)
    have hden : ContinuousOn (fun p : ℝ × ℝ =>
        2 * π * √(((a.1 - p.1) / lam s) ^ 2 + (a.2 - p.2 + Z s a - Z s p) ^ 2 + ((n + 1 : ℝ)⁻¹) ^ 2)) (univ ×ˢ P.E) :=
      continuousOn_const.mul ((((hu.pow 2).add (hv.pow 2)).add continuousOn_const).sqrt)
    have hden_ne : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E,
        2 * π * √(((a.1 - p.1) / lam s) ^ 2 + (a.2 - p.2 + Z s a - Z s p) ^ 2 + ((n + 1 : ℝ)⁻¹) ^ 2) ≠ 0 := fun p _ => by
      have hpos : 0 < ((a.1 - p.1) / lam s) ^ 2 + (a.2 - p.2 + Z s a - Z s p) ^ 2 + ((n + 1 : ℝ)⁻¹) ^ 2 := by
        positivity
      exact mul_ne_zero (by positivity) (Real.sqrt_pos.2 hpos).ne'
    exact ((hnum.div hden hden_ne).mul hq_cont).div_const _
  let regInt : ℕ → ℝ → ℝ := fun n s =>
    ∫ x' in (a.1 - X)..(a.1 + X),
      ((∫ y' in (-P.hi)..(-P.lo), reg n s x' y') + (∫ y' in P.lo..P.hi, reg n s x' y'))
  have hregInt_meas : ∀ n : ℕ, AEStronglyMeasurable (regInt n) (volume.restrict I) := fun n => by
    refine aestronglyMeasurable_intervalIntegral_Icc
      (F := fun s x' => (∫ y' in (-P.hi)..(-P.lo), reg n s x' y') + (∫ y' in P.lo..P.hi, reg n s x' y'))
      hI (by linarith) ?_ ?_
    · intro s hs
      have hcomp_neg : ContinuousOn (fun x' => ∫ y' in (-P.hi)..(-P.lo), reg n s x' y') (Icc (a.1 - X) (a.1 + X)) := by
        have hsub : Icc (a.1 - X) (a.1 + X) ×ˢ Icc (-P.hi) (-P.lo) ⊆ (univ : Set ℝ) ×ˢ P.E :=
          Set.prod_mono (subset_univ _) (by rw [hE]; exact subset_union_left)
        have hc : ContinuousOn (fun p : ℝ × ℝ => reg n s p.1 p.2) (Icc (a.1 - X) (a.1 + X) ×ˢ Icc (-P.hi) (-P.lo)) :=
          (hreg_cont_xy n s hs).mono hsub
        have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc
        rw [Metric.continuousOn_iff]
        intro x₀ hx₀ ε hε
        obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / (P.hi - P.lo + 1)) (by positivity)
        refine ⟨δ, hδ, fun x hx hdx => ?_⟩
        rw [Real.dist_eq]
        have hi1 : IntervalIntegrable (fun y' => reg n s x y') volume (-P.hi) (-P.lo) :=
          (hc.comp (continuousOn_const.prodMk continuousOn_id) fun y' hy' => ⟨hx, hy'⟩).intervalIntegrable_of_Icc (by linarith)
        have hi2 : IntervalIntegrable (fun y' => reg n s x₀ y') volume (-P.hi) (-P.lo) :=
          (hc.comp (continuousOn_const.prodMk continuousOn_id) fun y' hy' => ⟨hx₀, hy'⟩).intervalIntegrable_of_Icc (by linarith)
        rw [← intervalIntegral.integral_sub hi1 hi2]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := -P.hi) (b := -P.lo)
          (C := ε / (P.hi - P.lo + 1)) (f := fun y' => reg n s x y' - reg n s x₀ y') fun y' hy' => by
            rw [uIoc_of_le (by linarith)] at hy'
            have hd : dist (x, y') (x₀, y') < δ := by simpa [Prod.dist_eq, max_eq_left dist_nonneg] using hdx
            exact (hδ_uc (x, y') ⟨hx, hy'.1.le, hy'.2⟩ (x₀, y') ⟨hx₀, hy'.1.le, hy'.2⟩ hd).le
        have hbd' : |∫ y' in (-P.hi)..(-P.lo), (reg n s x y' - reg n s x₀ y')| ≤
            ε / (P.hi - P.lo + 1) * (P.hi - P.lo) := by
          simpa [Real.norm_eq_abs, show -P.lo - -P.hi = P.hi - P.lo by ring, abs_of_pos (sub_pos.2 hlt)] using hbd
        calc _ ≤ ε / (P.hi - P.lo + 1) * (P.hi - P.lo) := hbd'
          _ < ε / (P.hi - P.lo + 1) * (P.hi - P.lo + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
          _ = ε := div_mul_cancel₀ ε (by linarith)
      have hcomp_pos : ContinuousOn (fun x' => ∫ y' in P.lo..P.hi, reg n s x' y') (Icc (a.1 - X) (a.1 + X)) := by
        have hsub : Icc (a.1 - X) (a.1 + X) ×ˢ Icc P.lo P.hi ⊆ (univ : Set ℝ) ×ˢ P.E :=
          Set.prod_mono (subset_univ _) (by rw [hE]; exact subset_union_right)
        have hc : ContinuousOn (fun p : ℝ × ℝ => reg n s p.1 p.2) (Icc (a.1 - X) (a.1 + X) ×ˢ Icc P.lo P.hi) :=
          (hreg_cont_xy n s hs).mono hsub
        have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc
        rw [Metric.continuousOn_iff]
        intro x₀ hx₀ ε hε
        obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / (P.hi - P.lo + 1)) (by positivity)
        refine ⟨δ, hδ, fun x hx hdx => ?_⟩
        rw [Real.dist_eq]
        have hi1 : IntervalIntegrable (fun y' => reg n s x y') volume P.lo P.hi :=
          (hc.comp (continuousOn_const.prodMk continuousOn_id) fun y' hy' => ⟨hx, hy'⟩).intervalIntegrable_of_Icc (by linarith)
        have hi2 : IntervalIntegrable (fun y' => reg n s x₀ y') volume P.lo P.hi :=
          (hc.comp (continuousOn_const.prodMk continuousOn_id) fun y' hy' => ⟨hx₀, hy'⟩).intervalIntegrable_of_Icc (by linarith)
        rw [← intervalIntegral.integral_sub hi1 hi2]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := P.lo) (b := P.hi)
          (C := ε / (P.hi - P.lo + 1)) (f := fun y' => reg n s x y' - reg n s x₀ y') fun y' hy' => by
            rw [uIoc_of_le (by linarith)] at hy'
            have hd : dist (x, y') (x₀, y') < δ := by simpa [Prod.dist_eq, max_eq_left dist_nonneg] using hdx
            exact (hδ_uc (x, y') ⟨hx, hy'.1.le, hy'.2⟩ (x₀, y') ⟨hx₀, hy'.1.le, hy'.2⟩ hd).le
        have hbd' : |∫ y' in P.lo..P.hi, (reg n s x y' - reg n s x₀ y')| ≤
            ε / (P.hi - P.lo + 1) * (P.hi - P.lo) := by
          simpa [Real.norm_eq_abs, abs_of_pos (sub_pos.2 hlt)] using hbd
        calc _ ≤ ε / (P.hi - P.lo + 1) * (P.hi - P.lo) := hbd'
          _ < ε / (P.hi - P.lo + 1) * (P.hi - P.lo + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
          _ = ε := div_mul_cancel₀ ε (by linarith)
      exact hcomp_neg.add hcomp_pos
    · intro x' _
      have hcont_y : ∀ s ∈ I, ContinuousOn (fun y' => reg n s x' y') P.E := fun s hs =>
        ContinuousOn.comp (g := fun p : ℝ × ℝ => reg n s p.1 p.2) (f := fun y' : ℝ => (x', y'))
          (t := (univ : Set ℝ) ×ˢ P.E) (s := P.E)
          (hreg_cont_xy n s hs) (continuous_const.prodMk continuous_id).continuousOn fun y' hy' => ⟨trivial, hy'⟩
      have hm1 : AEStronglyMeasurable (fun s => ∫ y' in (-P.hi)..(-P.lo), reg n s x' y') (volume.restrict I) :=
        aestronglyMeasurable_intervalIntegral_Icc (F := fun s y' => reg n s x' y') hI (by linarith)
          (fun s hs => (hcont_y s hs).mono (by rw [hE]; exact subset_union_left))
          (fun y' _ => hreg_meas_pt n x' y')
      have hm2 : AEStronglyMeasurable (fun s => ∫ y' in P.lo..P.hi, reg n s x' y') (volume.restrict I) :=
        aestronglyMeasurable_intervalIntegral_Icc (F := fun s y' => reg n s x' y') hI (by linarith)
          (fun s hs => (hcont_y s hs).mono (by rw [hE]; exact subset_union_right))
          (fun y' _ => hreg_meas_pt n x' y')
      exact hm1.add hm2
  -- Show `regInt n s → Tcut ϱ d (lam s) P (Z s) q a` for every `s ∈ I` by Dominated Convergence!
  obtain ⟨Mq, hMq⟩ := hq_bdd
  refine aestronglyMeasurable_of_tendsto_ae atTop hregInt_meas ?_
  filter_upwards [ae_restrict_mem hI] with s hs
  have hlam_pos : 0 < lam s := by linarith [(hlam_bd s hs).1]
  have hlam_hi : lam s ≤ 2 * σ := (hlam_bd s hs).2
  -- Rewrite both `regInt n s` and `Tcut ...` as 2D integrals over `Icc (a.1 - X) (a.1 + X) ×ˢ P.E`:
  let S2 : Set (ℝ × ℝ) := Icc (a.1 - X) (a.1 + X) ×ˢ P.E
  have hS2_meas : MeasurableSet S2 := measurableSet_Icc.prod hE_meas
  let μ2 : Measure (ℝ × ℝ) := volume.restrict S2
  -- Dominating integrable function on `S2`:
  let dom : ℝ × ℝ → ℝ := fun p =>
    (2 * (2 * π)⁻¹ * max Mq 0 / lam s) * (rad ((a.1 - p.1) / lam s, a.2 - p.2))⁻¹
  have hdom_int : Integrable dom μ2 := by
    have hbox := integrable_rad_inv_box (d := X / lam s) (hi := P.hi) (div_pos hX_pos hlam_pos) (hlo.trans hlt)
    let e : ℝ × ℝ ≃ₜ ℝ × ℝ :=
      ((Homeomorph.subLeft a.1).trans (Homeomorph.mulLeft₀ (lam s)⁻¹ (inv_ne_zero hlam_pos.ne'))).prodCongr
        (Homeomorph.subLeft a.2)
    have hmp1 : MeasurePreserving (fun x' => (lam s)⁻¹ * (a.1 - x')) volume (ENNReal.ofReal (lam s) • volume) := by
      have h1 := Measure.measurePreserving_sub_left (volume : Measure ℝ) a.1
      have h2 : MeasurePreserving (fun t => (lam s)⁻¹ * t) volume (ENNReal.ofReal (lam s) • volume) :=
        ⟨measurable_const_mul _, by rw [Real.map_volume_mul_left (inv_ne_zero hlam_pos.ne'), inv_inv, abs_of_pos hlam_pos]⟩
      exact h2.comp h1
    have hmp : MeasurePreserving e (volume : Measure (ℝ × ℝ))
        (ENNReal.ofReal (lam s) • (volume : Measure (ℝ × ℝ))) := by
      have h1 := hmp1.prod (Measure.measurePreserving_sub_left (volume : Measure ℝ) a.2)
      rwa [Measure.prod_smul_left, ← Measure.volume_eq_prod] at h1
    have hint_comp := (hmp.integrable_comp_emb e.measurableEmbedding
      (g := fun w => if |w.1| ≤ X / lam s ∧ |w.2| ≤ 2 * P.hi then (rad w)⁻¹ else 0)).2
      (hbox.smul_measure ENNReal.ofReal_ne_top)
    refine IntegrableOn.congr_fun ((hint_comp.integrableOn (s := S2)).const_mul (2 * (2 * π)⁻¹ * max Mq 0 / lam s))
      ?_ hS2_meas
    intro p hp
    have h1 : |(a.1 - p.1) / lam s| ≤ X / lam s := by
      rw [abs_div, abs_of_pos hlam_pos]
      exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩) hlam_pos.le
    have h2 : |a.2 - p.2| ≤ 2 * P.hi := (abs_sub _ _).trans (by linarith [ha.2, hp.2.2])
    have he_p : e p = ((a.1 - p.1) / lam s, a.2 - p.2) := by
      ext
      · change (lam s)⁻¹ * (a.1 - p.1) = (a.1 - p.1) / lam s; ring
      · rfl
    dsimp only [Function.comp, dom]
    rw [he_p]; simp [h1, h2]
  -- Pointwise bound `|reg n s p.1 p.2| ≤ dom p` and `|Gcut ... * q / lam s| ≤ dom p` for `p ∈ S2`:
  have hrad_ge_p : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      rad ((a.1 - p.1) / lam s, a.2 - p.2) / 2 ≤
        rad ((a.1 - p.1) / lam s, a.2 - p.2 + Z s a - Z s p) := fun p hp => by
    have hZd : |Z s a - Z s p| ≤ (1 / 2) * rad ((a.1 - p.1) / lam s, a.2 - p.2) := by
      have h1 := hδ_small s hs a p ha hp
      have h2 : |a.1 - p.1| / lam s ≤ rad ((a.1 - p.1) / lam s, a.2 - p.2) := by
        dsimp only [rad]
        rw [show |a.1 - p.1| / lam s = |(a.1 - p.1) / lam s| from by rw [abs_div, abs_of_pos hlam_pos],
          ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (a.2 - p.2)])
      have h3 : |a.2 - p.2| ≤ rad ((a.1 - p.1) / lam s, a.2 - p.2) := by
        dsimp only [rad]; rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ((a.1 - p.1) / lam s)])
      linarith
    have hr0 : 0 ≤ rad ((a.1 - p.1) / lam s, a.2 - p.2) := Real.sqrt_nonneg _
    have hr2 : 0 ≤ rad ((a.1 - p.1) / lam s, a.2 - p.2 + Z s a - Z s p) := Real.sqrt_nonneg _
    have htri : rad ((a.1 - p.1) / lam s, a.2 - p.2) ≤
        rad ((a.1 - p.1) / lam s, a.2 - p.2 + Z s a - Z s p) + |Z s a - Z s p| := by
      have hsq : rad ((a.1 - p.1) / lam s, a.2 - p.2) ^ 2 ≤
          (rad ((a.1 - p.1) / lam s, a.2 - p.2 + Z s a - Z s p) + |Z s a - Z s p|) ^ 2 := by
        set u := (a.1 - p.1) / lam s; set v := a.2 - p.2; set h := Z s a - Z s p
        have h1 : |v| ≤ |v + h| + |h| := by simpa [add_sub_cancel_right] using abs_sub (v + h) h
        have h2 : |v + h| ≤ rad (u, v + h) := by
          dsimp only [rad]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
        have h3 : v ^ 2 ≤ (|v + h| + |h|) ^ 2 := by rw [← sq_abs v]; exact pow_le_pow_left₀ (abs_nonneg v) h1 2
        have h4 : (|v + h| + |h|) ^ 2 = (v + h) ^ 2 + 2 * |v + h| * |h| + h ^ 2 := by rw [add_sq, sq_abs, sq_abs]
        dsimp only [rad] at h2 ⊢
        have hvh : v + Z s a - Z s p = v + h := by dsimp only [h]; ring
        rw [hvh]
        have h5 : 2 * |v + h| * |h| ≤ 2 * √(u ^ 2 + (v + h) ^ 2) * |h| := by gcongr
        rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (by positivity), sq_abs]
        nlinarith [abs_nonneg h]
      exact (sq_le_sq₀ hr0 (by positivity)).1 hsq
    linarith
  have hreg_dom : ∀ n : ℕ, ∀ᵐ p : ℝ × ℝ ∂μ2, ‖reg n s p.1 p.2‖ ≤ dom p := fun n => by
    have hae_ne : ∀ᵐ p : ℝ × ℝ ∂μ2, p ≠ a :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [ae_restrict_mem hS2_meas, hae_ne] with p hp hpa
    have hrpos : 0 < rad ((a.1 - p.1) / lam s, a.2 - p.2) := by
      dsimp only [rad]; refine Real.sqrt_pos.2 ?_
      by_contra hle; push Not at hle
      have h1 : (a.1 - p.1) / lam s = 0 := by nlinarith [sq_nonneg (a.2 - p.2)]
      have h2 : a.2 - p.2 = 0 := by nlinarith [sq_nonneg ((a.1 - p.1) / lam s)]
      have h3 : a.1 - p.1 = 0 := (div_eq_zero_iff.1 h1).resolve_right hlam_pos.ne'
      exact hpa (Prod.ext (by linarith) (by linarith))
    have hge := hrad_ge_p p hp.2
    have hsq_le : rad ((a.1 - p.1) / lam s, a.2 - p.2) / 2 ≤
        √(((a.1 - p.1) / lam s) ^ 2 + (a.2 - p.2 + Z s a - Z s p) ^ 2 + ((n + 1 : ℝ)⁻¹) ^ 2) :=
      hge.trans (Real.sqrt_le_sqrt (by linarith [sq_nonneg ((n + 1 : ℝ)⁻¹)]))
    have hinv : (√(((a.1 - p.1) / lam s) ^ 2 + (a.2 - p.2 + Z s a - Z s p) ^ 2 + ((n + 1 : ℝ)⁻¹) ^ 2))⁻¹ ≤
        2 * (rad ((a.1 - p.1) / lam s, a.2 - p.2))⁻¹ := by
      have h1 := inv_anti₀ (by positivity : 0 < rad ((a.1 - p.1) / lam s, a.2 - p.2) / 2) hsq_le
      simpa [div_eq_mul_inv, mul_comm] using h1
    have hϱ1 : |ϱ.toFun (((a.1 - p.1) / lam s) / d)| ≤ 1 := by rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2
    have hϱ2 : |ϱ.toFun ((a.2 - p.2 + Z s a - Z s p) / d)| ≤ 1 := by rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2
    rw [Real.norm_eq_abs]; dsimp only [reg, tcutReg, dom]
    rw [abs_div, abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos hlam_pos,
      abs_of_pos (by positivity : 0 < 2 * π), abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv,
      div_eq_mul_inv, mul_inv]
    have hqp : |q p| ≤ max Mq 0 := (hMq p hp.2).trans (le_max_left _ _)
    calc |ϱ.toFun (((a.1 - p.1) / lam s) / d)| * |ϱ.toFun ((a.2 - p.2 + Z s a - Z s p) / d)| *
          ((2 * π)⁻¹ * (√(((a.1 - p.1) / lam s) ^ 2 + (a.2 - p.2 + Z s a - Z s p) ^ 2 + ((n + 1 : ℝ)⁻¹) ^ 2))⁻¹) *
          |q p| * (lam s)⁻¹
        ≤ 1 * 1 * ((2 * π)⁻¹ * (2 * (rad ((a.1 - p.1) / lam s, a.2 - p.2))⁻¹)) * max Mq 0 * (lam s)⁻¹ := by
          gcongr
      _ = 2 * (2 * π)⁻¹ * max Mq 0 / lam s * (rad ((a.1 - p.1) / lam s, a.2 - p.2))⁻¹ := by ring
  -- Identify `regInt n s = ∫ p, reg n s p.1 p.2 ∂μ2` and `Tcut ... = ∫ p, Gcut ... ∂μ2`:
  have hregInt_eq : ∀ n : ℕ, regInt n s = ∫ p : ℝ × ℝ, reg n s p.1 p.2 ∂μ2 := fun n => by
    have h_int : Integrable (fun p : ℝ × ℝ => reg n s p.1 p.2) μ2 :=
      hdom_int.mono' (((hreg_cont_xy n s hs).mono (Set.prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable hS2_meas)
        (hreg_dom n)
    have hμ2 : μ2 = (volume.restrict (Icc (a.1 - X) (a.1 + X))).prod (volume.restrict P.E) := by
      dsimp only [μ2, S2]; rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [hμ2, integral_prod _ (by rwa [← hμ2])]
    dsimp only [regInt]
    rw [intervalIntegral.integral_of_le (by linarith), Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun x' _ => ?_
    have hslice : IntegrableOn (fun y' => reg n s x' y') P.E volume :=
      ((hreg_cont_xy n s hs).comp (continuousOn_const.prodMk continuousOn_id)
        fun y' hy' => ⟨trivial, hy'⟩).integrableOn_compact (isCompact_symE hlo)
    rw [hE, setIntegral_union (Set.disjoint_left.2 fun y h1 h2 => by linarith [h1.2, h2.1, hlo])
        measurableSet_Icc (hslice.mono_set (by rw [hE]; exact subset_union_left))
        (hslice.mono_set (by rw [hE]; exact subset_union_right)),
      intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
      Measure.restrict_congr_set Ioc_ae_eq_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hTcut_eq2 : Tcut ϱ d (lam s) P (Z s) q a =
      ∫ p : ℝ × ℝ, Gcut ϱ d ((a.1 - p.1) / lam s, a.2 - p.2 + Z s a - Z s p) * q p / lam s ∂μ2 := by
    have hμ2 : μ2 = (volume.restrict (Icc (a.1 - X) (a.1 + X))).prod (volume.restrict P.E) := by
      dsimp only [μ2, S2]; rw [Measure.volume_eq_prod, Measure.prod_restrict]
    have hG_m : AEStronglyMeasurable
        (fun p : ℝ × ℝ => Gcut ϱ d ((a.1 - p.1) / lam s, a.2 - p.2 + Z s a - Z s p) * q p / lam s) μ2 := by
      refine aestronglyMeasurable_of_tendsto_ae atTop (fun n =>
        ((hreg_cont_xy n s hs).mono (Set.prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable hS2_meas) ?_
      filter_upwards [ae_restrict_mem hS2_meas, ae_restrict_of_ae (show ∀ᵐ p : ℝ × ℝ ∂volume, p ≠ a by rw [ae_iff]; simp)] with p hp hpa
      dsimp only [reg, tcutReg, Gcut]
      have hsq_pos : 0 < ((a.1 - p.1) / lam s) ^ 2 + (a.2 - p.2 + Z s a - Z s p) ^ 2 := by
        have hrpos : 0 < rad ((a.1 - p.1) / lam s, a.2 - p.2) := by
          dsimp only [rad]; refine Real.sqrt_pos.2 ?_
          by_contra hle; push Not at hle
          have h1 : (a.1 - p.1) / lam s = 0 := by nlinarith [sq_nonneg (a.2 - p.2)]
          have h2 : a.2 - p.2 = 0 := by nlinarith [sq_nonneg ((a.1 - p.1) / lam s)]
          have h3 : a.1 - p.1 = 0 := (div_eq_zero_iff.1 h1).resolve_right hlam_pos.ne'
          exact hpa (Prod.ext (by linarith) (by linarith))
        have hge := hrad_ge_p p hp.2
        have hRp : 0 < rad ((a.1 - p.1) / lam s, a.2 - p.2 + Z s a - Z s p) := lt_of_lt_of_le (by positivity) hge
        have : 0 < rad ((a.1 - p.1) / lam s, a.2 - p.2 + Z s a - Z s p) ^ 2 := sq_pos_of_pos hRp
        dsimp only [rad] at this
        rwa [Real.sq_sqrt (by positivity)] at this
      have h0 : Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
        simpa [zero_pow two_ne_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
      have hden : Tendsto (fun n : ℕ => 2 * π * √(((a.1 - p.1) / lam s) ^ 2 +
          (a.2 - p.2 + Z s a - Z s p) ^ 2 + ((n + 1 : ℝ)⁻¹) ^ 2)) atTop
          (𝓝 (2 * π * √(((a.1 - p.1) / lam s) ^ 2 + (a.2 - p.2 + Z s a - Z s p) ^ 2))) := by
        simpa [add_zero] using ((tendsto_const_nhds.add h0).sqrt).const_mul (2 * π)
      exact (((tendsto_const_nhds.div hden (mul_ne_zero (by positivity) (Real.sqrt_pos.2 hsq_pos).ne')).mul
        tendsto_const_nhds).div_const _)
    have hG_int : Integrable
        (fun p : ℝ × ℝ => Gcut ϱ d ((a.1 - p.1) / lam s, a.2 - p.2 + Z s a - Z s p) * q p / lam s) μ2 := by
      refine hdom_int.mono' hG_m ?_
      filter_upwards [ae_restrict_mem hS2_meas, ae_restrict_of_ae (show ∀ᵐ p : ℝ × ℝ ∂volume, p ≠ a by rw [ae_iff]; simp)] with p hp hpa
      have hge := hrad_ge_p p hp.2
      have hrpos : 0 < rad ((a.1 - p.1) / lam s, a.2 - p.2) := by
        dsimp only [rad]; refine Real.sqrt_pos.2 ?_
        by_contra hle; push Not at hle
        have h1 : (a.1 - p.1) / lam s = 0 := by nlinarith [sq_nonneg (a.2 - p.2)]
        have h2 : a.2 - p.2 = 0 := by nlinarith [sq_nonneg ((a.1 - p.1) / lam s)]
        have h3 : a.1 - p.1 = 0 := (div_eq_zero_iff.1 h1).resolve_right hlam_pos.ne'
        exact hpa (Prod.ext (by linarith) (by linarith))
      have hinv : (rad ((a.1 - p.1) / lam s, a.2 - p.2 + Z s a - Z s p))⁻¹ ≤
          2 * (rad ((a.1 - p.1) / lam s, a.2 - p.2))⁻¹ := by
        have h1 := inv_anti₀ (by positivity : 0 < rad ((a.1 - p.1) / lam s, a.2 - p.2) / 2) hge
        simpa [div_eq_mul_inv, mul_comm] using h1
      have hϱ1 : |ϱ.toFun (((a.1 - p.1) / lam s) / d)| ≤ 1 := by rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2
      have hϱ2 : |ϱ.toFun ((a.2 - p.2 + Z s a - Z s p) / d)| ≤ 1 := by rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2
      rw [Real.norm_eq_abs]; dsimp only [Gcut, dom, rad] at hinv ⊢
      rw [abs_div, abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos hlam_pos,
        abs_of_pos (by positivity : 0 < 2 * π), abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv,
        div_eq_mul_inv, mul_inv]
      have hqp : |q p| ≤ max Mq 0 := (hMq p hp.2).trans (le_max_left _ _)
      calc |ϱ.toFun (((a.1 - p.1) / lam s) / d)| * |ϱ.toFun ((a.2 - p.2 + Z s a - Z s p) / d)| *
            ((2 * π)⁻¹ * (√(((a.1 - p.1) / lam s) ^ 2 + (a.2 - p.2 + Z s a - Z s p) ^ 2))⁻¹) *
            |q p| * (lam s)⁻¹
          ≤ 1 * 1 * ((2 * π)⁻¹ * (2 * (√(((a.1 - p.1) / lam s) ^ 2 + (a.2 - p.2) ^ 2))⁻¹)) * max Mq 0 * (lam s)⁻¹ := by
            gcongr
        _ = 2 * (2 * π)⁻¹ * max Mq 0 / lam s * (√(((a.1 - p.1) / lam s) ^ 2 + (a.2 - p.2) ^ 2))⁻¹ := by ring
    rw [hμ2, integral_prod _ (by rwa [← hμ2]), ← integral_indicator measurableSet_Icc]
    unfold Tcut
    refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
    by_cases hx : x' ∈ Icc (a.1 - X) (a.1 + X)
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have hgt : X < |a.1 - x'| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with h1 | h2
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      obtain ⟨r0, hr0, hsupp⟩ := ϱ.support
      have h0 : ϱ.toFun (((a.1 - x') / lam s) / d) = 0 := hsupp _ (le_of_lt (by
        rw [abs_div, abs_div, abs_of_pos hd_pos, abs_of_pos hlam_pos]
        have : 1 < |a.1 - x'| / lam s / d := by
          rw [lt_div_iff₀ hd_pos, one_mul, lt_div_iff₀ hlam_pos]
          have : d * lam s ≤ X := by dsimp only [X]; nlinarith
          linarith
        linarith))
      refine (setIntegral_eq_zero_of_forall_eq_zero fun y' _ => ?_)
      simp [Gcut, h0]
  simp_rw [hregInt_eq]
  rw [hTcut_eq2]
  refine tendsto_integral_of_dominated_convergence dom
    (fun n => ((hreg_cont_xy n s hs).mono (Set.prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable hS2_meas)
    hdom_int hreg_dom ?_
  filter_upwards [ae_restrict_mem hS2_meas, ae_restrict_of_ae (show ∀ᵐ p : ℝ × ℝ ∂volume, p ≠ a by rw [ae_iff]; simp)] with p hp hpa
  dsimp only [reg, tcutReg, Gcut]
  have hsq_pos : 0 < ((a.1 - p.1) / lam s) ^ 2 + (a.2 - p.2 + Z s a - Z s p) ^ 2 := by
    have hrpos : 0 < rad ((a.1 - p.1) / lam s, a.2 - p.2) := by
      dsimp only [rad]; refine Real.sqrt_pos.2 ?_
      by_contra hle; push Not at hle
      have h1 : (a.1 - p.1) / lam s = 0 := by nlinarith [sq_nonneg (a.2 - p.2)]
      have h2 : a.2 - p.2 = 0 := by nlinarith [sq_nonneg ((a.1 - p.1) / lam s)]
      have h3 : a.1 - p.1 = 0 := (div_eq_zero_iff.1 h1).resolve_right hlam_pos.ne'
      exact hpa (Prod.ext (by linarith) (by linarith))
    have hge := hrad_ge_p p hp.2
    have hRp : 0 < rad ((a.1 - p.1) / lam s, a.2 - p.2 + Z s a - Z s p) := lt_of_lt_of_le (by positivity) hge
    have : 0 < rad ((a.1 - p.1) / lam s, a.2 - p.2 + Z s a - Z s p) ^ 2 := sq_pos_of_pos hRp
    dsimp only [rad] at this
    rwa [Real.sq_sqrt (by positivity)] at this
  have h0 : Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa [zero_pow two_ne_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  have hden : Tendsto (fun n : ℕ => 2 * π * √(((a.1 - p.1) / lam s) ^ 2 +
      (a.2 - p.2 + Z s a - Z s p) ^ 2 + ((n + 1 : ℝ)⁻¹) ^ 2)) atTop
      (𝓝 (2 * π * √(((a.1 - p.1) / lam s) ^ 2 + (a.2 - p.2 + Z s a - Z s p) ^ 2))) := by
    simpa [add_zero] using ((tendsto_const_nhds.add h0).sqrt).const_mul (2 * π)
  exact (((tendsto_const_nhds.div hden (mul_ne_zero (by positivity) (Real.sqrt_pos.2 hsq_pos).ne')).mul
    tendsto_const_nhds).div_const _)

/-- **Time-measurability of `dxT ϱ k (lam s) P (Z s) q a`** (for both `k = some d` and `k = none`)
and **`graphAZ` / `cSmOp` / `mMultOp` / `R0Op` / `linF`**! -/
theorem aestronglyMeasurable_dxT_anyLam (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {I : Set ℝ} (_hI : MeasurableSet I) {N : ℕ} {k : Option ℝ}
        {lam : ℝ → ℝ} {Z Z₁ Z₂ : ℝ → ℝ × ℝ → ℝ} {q : ℝ × ℝ → ℝ} {δ₁ δ₂ : ℝ},
        1 ≤ N → KindOK (max (4 * (P.hi + 1)) 12) k →
        AEStronglyMeasurable lam (volume.restrict I) →
        (∀ s ∈ I, σ / 2 ≤ lam s ∧ lam s ≤ 2 * σ) →
        (∀ p : ℝ × ℝ, AEStronglyMeasurable (fun s => Z s p) (volume.restrict I)) →
        (∀ s ∈ I, (∀ p : ℝ × ℝ, p.2 ∈ P.E → Z s p = Z₁ s p + Z₂ s p) ∧
          (∃ a b : ℝ → ℝ, ∀ p : ℝ × ℝ, Z₁ s p = a p.2 * cos p.1 + b p.2 * sin p.1) ∧
          CmLe P 2 (Z₁ s) δ₁ ∧ PerX (N : ℝ) (Z₂ s) ∧ CmLe P 2 (Z₂ s) δ₂) →
        0 ≤ δ₁ → 0 ≤ δ₂ → δ₁ + δ₂ ≤ ε →
        PerX (N : ℝ) q → ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E) →
        ∀ a : ℝ × ℝ, a.2 ∈ P.E →
          AEStronglyMeasurable (fun s => dxT ϱ k (lam s) P (Z s) q a) (volume.restrict I) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  obtain ⟨ε₁, hε₁, hCont1⟩ := dxT_some_continuousOn_and_diff ϱ hP
  obtain ⟨ε₂, hε₂, hTend1⟩ := dxT_tendsto_scale1 ϱ hP
  obtain ⟨C_sc, hC_sc, hSc⟩ := cmLe_scaleX hP 2
  obtain ⟨C_ext2, hC2_pos, hExt2⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt 2
  let K_sc : ℝ := C_sc * (max 1 (2 * σ)) ^ 2
  have hK_sc : 0 < K_sc := by dsimp only [K_sc]; positivity
  let ε_lip : ℝ := (4 * C_ext2 * max 1 (2 * σ))⁻¹
  let ε_tot : ℝ := min (min ε₁ ε₂ / K_sc) ε_lip
  refine ⟨ε_tot, lt_min (div_pos (lt_min hε₁ hε₂) hK_sc) (by dsimp only [ε_lip]; positivity), ?_⟩
  intro I hI N k lam Z Z₁ Z₂ q δ₁ δ₂ hN hk hlam_m hlam_bd hZ_m hZ_sp hδ₁ hδ₂ hδ_sum hq_per hq_cd a ha
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.1 hN)
  have hq_bdd : ∃ Mq : ℝ, ∀ p : ℝ × ℝ, p.2 ∈ P.E → |q p| ≤ Mq := by
    have hK : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) := isCompact_Icc.prod (isCompact_symE hlo)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      (hq_cd.continuousOn.mono (Set.prod_mono (subset_univ _) subset_rfl))
    refine ⟨max M 0, fun p hp => ?_⟩
    have h2piN : 0 < 2 * π * (N : ℝ) := by positivity
    let m : ℤ := -⌊p.1 / (2 * π * N)⌋
    have hper_z : ∀ r : ℤ, ∀ b : ℝ × ℝ, q (b.1 + r * (2 * π * N), b.2) = q b := fun r b => by
      have hper : Function.Periodic (fun t => q (t, b.2)) (2 * π * N) := fun t => hq_per (t, b.2)
      simpa [zsmul_eq_mul] using hper.int_mul r b.1
    let p₀ : ℝ × ℝ := (p.1 + m * (2 * π * N), p.2)
    have hp₀ : p₀ ∈ Icc (0 : ℝ) (2 * π * N) ×ˢ P.E := ⟨⟨by
      dsimp only [p₀, m]; push_cast; have := (le_div_iff₀ h2piN).1 (Int.floor_le (p.1 / (2 * π * N))); linarith, by
      dsimp only [p₀, m]; push_cast; have := (div_lt_iff₀ h2piN).1 (Int.lt_floor_add_one (p.1 / (2 * π * N))); linarith⟩, hp⟩
    rw [← hper_z m p]
    have hM0 : |q p₀| ≤ M := by simpa [Real.norm_eq_abs] using hM p₀ hp₀
    exact hM0.trans (le_max_left _ _)
  -- Helper: `dxT ϱ (some d)` is `AEStronglyMeasurable` for any `d ≥ 4 * (P.hi + 1)`:
  have hsome_m : ∀ d : ℝ, 4 * (P.hi + 1) ≤ d →
      AEStronglyMeasurable (fun s => dxT ϱ (some d) (lam s) P (Z s) q a) (volume.restrict I) := fun d hd => by
    have hZ_cm2 : ∀ s ∈ I, CmLe P 2 (Z s) (δ₁ + δ₂) := fun s hs => by
      obtain ⟨hZeq, _, hZ1c, _, hZ2c⟩ := hZ_sp s hs
      exact cmLe_congr (fun p hp => hZeq p hp.2) (cmLe_add hP hZ1c hZ2c)
    have hZ_lip : ∀ s ∈ I, ∀ p₁ p₂ : ℝ × ℝ, p₁.2 ∈ P.E → p₂.2 ∈ P.E →
        |Z s p₁ - Z s p₂| ≤ (1 / 4) * (|p₁.1 - p₂.1| / lam s + |p₁.2 - p₂.2|) := fun s hs p₁ p₂ hp₁ hp₂ => by
      have hlam_pos : 0 < lam s := by linarith [(hlam_bd s hs).1]
      have hlam_hi : lam s ≤ 2 * σ := (hlam_bd s hs).2
      let Ze := StripExt.stripExtOp P.lo P.hi hlo hlt 2 (Z s)
      have hZe_res := hExt2 (Z s) (δ₁ + δ₂) (add_nonneg hδ₁ hδ₂)
        (by rw [← hE]; exact (hZ_cm2 s hs).1)
        (fun i hi p hp => by rw [← hE]; exact (hZ_cm2 s hs).2 i hi p (by rwa [← hE] at hp))
      have h1 : |Ze p₁ - Ze p₂| ≤ C_ext2 * (δ₁ + δ₂) * ‖p₁ - p₂‖ := by
        have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := Ze) (f' := fderiv ℝ Ze)
          (s := univ) (C := C_ext2 * (δ₁ + δ₂)) (x := p₂) (y := p₁)
          (fun w _ => (hZe_res.1.differentiable (by simp) w).hasFDerivAt.hasFDerivWithinAt)
          (fun w _ => by rw [← norm_iteratedFDeriv_one]; exact hZe_res.2 1 (by omega) w)
          convex_univ trivial trivial
        simpa [Real.norm_eq_abs] using h
      dsimp only [Ze] at h1
      rw [StripExt.stripExtOp_eq_of_mem hlo hlt 2 (Z s) (by rw [← hE]; exact hp₁),
          StripExt.stripExtOp_eq_of_mem hlo hlt 2 (Z s) (by rw [← hE]; exact hp₂)] at h1
      have hnorm_le : ‖p₁ - p₂‖ ≤ max 1 (2 * σ) * (|p₁.1 - p₂.1| / lam s + |p₁.2 - p₂.2|) := by
        rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
        refine max_le ?_ ?_
        · have h1' : |p₁.1 - p₂.1| = lam s * (|p₁.1 - p₂.1| / lam s) := by field_simp [hlam_pos.ne']
          have h2' : lam s ≤ max 1 (2 * σ) := hlam_hi.trans (le_max_right _ _)
          have h3' : 0 ≤ |p₁.1 - p₂.1| / lam s := div_nonneg (abs_nonneg _) hlam_pos.le
          nlinarith [abs_nonneg (p₁.2 - p₂.2), le_max_left (1 : ℝ) (2 * σ)]
        · have h1' : 0 ≤ |p₁.1 - p₂.1| / lam s := div_nonneg (abs_nonneg _) hlam_pos.le
          nlinarith [abs_nonneg (p₁.2 - p₂.2), le_max_left (1 : ℝ) (2 * σ)]
      have hcoef : C_ext2 * (δ₁ + δ₂) * max 1 (2 * σ) ≤ 1 / 4 := by
        have hle : δ₁ + δ₂ ≤ ε_lip := hδ_sum.trans (min_le_right _ _)
        have hpos : 0 < C_ext2 * max 1 (2 * σ) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hle hpos.le
        have hcancel : (C_ext2 * max 1 (2 * σ)) * ε_lip = 1 / 4 := by
          dsimp only [ε_lip]; field_simp [hC2_pos.ne', (show (0 : ℝ) < max 1 (2 * σ) by positivity).ne']
        linarith
      calc |Z s p₁ - Z s p₂| ≤ C_ext2 * (δ₁ + δ₂) * ‖p₁ - p₂‖ := h1
        _ ≤ C_ext2 * (δ₁ + δ₂) * (max 1 (2 * σ) * (|p₁.1 - p₂.1| / lam s + |p₁.2 - p₂.2|)) :=
            mul_le_mul_of_nonneg_left hnorm_le (by positivity)
        _ = (C_ext2 * (δ₁ + δ₂) * max 1 (2 * σ)) * (|p₁.1 - p₂.1| / lam s + |p₁.2 - p₂.2|) := by ring
        _ ≤ (1 / 4) * (|p₁.1 - p₂.1| / lam s + |p₁.2 - p₂.2|) :=
            mul_le_mul_of_nonneg_right hcoef (add_nonneg (div_nonneg (abs_nonneg _) hlam_pos.le) (abs_nonneg _))
    refine aestronglyMeasurable_deriv_of_pointwise hI (x₀ := a.1)
      (F := fun s x => Tcut ϱ d (lam s) P (Z s) q (x, a.2)) ?_ ?_
    · intro s hs
      have hlam_pos : 0 < lam s := by linarith [(hlam_bd s hs).1]
      have hlam_hi : lam s ≤ 2 * σ := (hlam_bd s hs).2
      let Zsc : ℝ × ℝ → ℝ := fun w => Z s (lam s * w.1, w.2)
      let qsc : ℝ × ℝ → ℝ := fun w => q (lam s * w.1, w.2)
      have hZsc_cm : CmLe P 2 Zsc (K_sc * (δ₁ + δ₂)) := cmLe_mono (hSc hlam_pos (add_nonneg hδ₁ hδ₂) (hZ_cm2 s hs)) (by
        have hpow : (max 1 (lam s)) ^ 2 ≤ (max 1 (2 * σ)) ^ 2 :=
          pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) (max_le_max_left 1 hlam_hi) 2
        dsimp only [K_sc]; gcongr)
      have hqsc_per : PerX ((N : ℝ) / lam s) qsc := fun w => by
        dsimp only [qsc]; rw [show lam s * (w.1 + 2 * π * ((N : ℝ) / lam s)) = lam s * w.1 + 2 * π * (N : ℝ) by
          field_simp [hlam_pos.ne']]; exact hq_per (lam s * w.1, w.2)
      have hqsc_cd : ContDiffOn ℝ (1 : ℕ) qsc (univ ×ˢ P.E) := by
        let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (lam s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
        exact hq_cd.comp L.contDiff.contDiffOn fun w hw => ⟨trivial, hw.2⟩
      have hδs : K_sc * (δ₁ + δ₂) ≤ ε₁ := by
        have h1 := mul_le_mul_of_nonneg_left (hδ_sum.trans (min_le_left _ _)) hK_sc.le
        rw [mul_div_cancel₀ _ hK_sc.ne'] at h1; exact h1.trans (min_le_left _ _)
      have hdiff1 := (hCont1 (div_pos hN_pos hlam_pos) hd (by positivity) hδs hZsc_cm hqsc_per hqsc_cd).2
        (a.1 / lam s, a.2) ha
      have hfun : (fun x => Tcut ϱ d (lam s) P (Z s) q (x, a.2)) =
          fun x => Tcut ϱ d 1 P Zsc qsc (x / lam s, a.2) :=
        funext fun x => Tcut_scaleX ϱ d hlam_pos P (Z s) q (x, a.2)
      rw [hfun]
      exact DifferentiableAt.comp (g := fun x => Tcut ϱ d 1 P Zsc qsc (x, a.2))
        (f := fun x : ℝ => x / lam s) a.1 hdiff1 (differentiableAt_id.div_const _)
    · intro x
      exact aestronglyMeasurable_Tcut ϱ hP hI hσ hd hlam_m hlam_bd hZ_m hZ_cm2 hZ_lip hq_cd.continuousOn hq_bdd (x, a.2) ha
  cases k with
  | some d => exact hsome_m d ((le_max_left _ _).trans hk)
  | none =>
    let d₀ : ℝ := max (4 * (P.hi + 1)) 12
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n : ℕ => hsome_m (d₀ + n) (by
      linarith [le_max_left (4 * (P.hi + 1)) 12, Nat.cast_nonneg (α := ℝ) n])) ?_
    filter_upwards [ae_restrict_mem hI] with s hs
    have hlam_pos : 0 < lam s := by linarith [(hlam_bd s hs).1]
    have hlam_hi : lam s ≤ 2 * σ := (hlam_bd s hs).2
    obtain ⟨hZeq, ⟨as, bs, hZ1⟩, hZ1c, hZ2p, hZ2c⟩ := hZ_sp s hs
    let Zs : ℝ × ℝ → ℝ := fun p => Z₁ s p + Z₂ s p
    have hZs_per : PerX (N : ℝ) Zs := fun p => by
      dsimp only [Zs]
      have h1 : Z₁ s (p.1 + 2 * π * (N : ℝ), p.2) = Z₁ s p := by
        rw [hZ1, hZ1, show p.1 + 2 * π * (N : ℝ) = p.1 + (N : ℕ) * (2 * π) by ring,
          Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
      rw [h1, hZ2p p]
    let Zsc : ℝ × ℝ → ℝ := fun w => Zs (lam s * w.1, w.2)
    let qsc : ℝ × ℝ → ℝ := fun w => q (lam s * w.1, w.2)
    have hZsc_per : PerX ((N : ℝ) / lam s) Zsc := fun w => by
      dsimp only [Zsc]; rw [show lam s * (w.1 + 2 * π * ((N : ℝ) / lam s)) = lam s * w.1 + 2 * π * (N : ℝ) by
        field_simp [hlam_pos.ne']]; exact hZs_per (lam s * w.1, w.2)
    have hqsc_per : PerX ((N : ℝ) / lam s) qsc := fun w => by
      dsimp only [qsc]; rw [show lam s * (w.1 + 2 * π * ((N : ℝ) / lam s)) = lam s * w.1 + 2 * π * (N : ℝ) by
        field_simp [hlam_pos.ne']]; exact hq_per (lam s * w.1, w.2)
    have hZsc_cm : CmLe P 2 Zsc (K_sc * (δ₁ + δ₂)) := cmLe_mono (hSc hlam_pos (add_nonneg hδ₁ hδ₂) (cmLe_add hP hZ1c hZ2c)) (by
      have hpow : (max 1 (lam s)) ^ 2 ≤ (max 1 (2 * σ)) ^ 2 :=
        pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) (max_le_max_left 1 hlam_hi) 2
      dsimp only [K_sc]; gcongr)
    have hqsc_cd : ContDiffOn ℝ (1 : ℕ) qsc (univ ×ˢ P.E) := by
      let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (lam s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
      exact hq_cd.comp L.contDiff.contDiffOn fun w hw => ⟨trivial, hw.2⟩
    have hδs : K_sc * (δ₁ + δ₂) ≤ ε₂ := by
      have h1 := mul_le_mul_of_nonneg_left (hδ_sum.trans (min_le_left _ _)) hK_sc.le
      rw [mul_div_cancel₀ _ hK_sc.ne'] at h1; exact h1.trans (min_le_right _ _)
    have ht1 := (hTend1 (div_pos hN_pos hlam_pos) hZsc_per (by positivity) hδs hZsc_cm hqsc_per hqsc_cd).1
      (a.1 / lam s, a.2) ha
    have ht_lam : Tendsto (fun d' : ℝ => dxT ϱ (some d') (lam s) P (Z s) q a) atTop
        (𝓝 ((lam s)⁻¹ * dxT ϱ none 1 P Zsc qsc (a.1 / lam s, a.2))) := by
      refine (ht1.const_mul (lam s)⁻¹).congr fun d' => ?_
      rw [dxT_congr_Z ϱ (some d') (lam s) P hZeq ha]
      have hsc := dxT_scaleX_cut ϱ d' hlam_pos P Zs q a
      change (lam s)⁻¹ * dxT ϱ (some d') 1 P Zsc qsc (a.1 / lam s, a.2) = dxT ϱ (some d') (lam s) P Zs q a
      rw [← hsc, inv_mul_cancel_left₀ hlam_pos.ne']
    have hlim_eq : dxT ϱ none (lam s) P (Z s) q a = (lam s)⁻¹ * dxT ϱ none 1 P Zsc qsc (a.1 / lam s, a.2) :=
      ht_lam.limUnder_eq
    rw [hlim_eq]
    exact ht_lam.comp (Filter.tendsto_atTop_add_const_left atTop d₀ tendsto_natCast_atTop_atTop)

/-- **Time-measurability of `graphAZ` (`graphVel.1 + Bhat*(y+Z) + Φ.1(x, y+Z)`) and `cSmOp`/`mMultOp`/`R0Op`/`linF`!**
Uses the exact `graphVel` representation `stripU + velCut` (`ShiftOp` / `SmoothVel`) or direct
`nearPotential` Riemann-sum regularization! -/
theorem aestronglyMeasurable_graphAZ_and_linF (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {σ : ℝ} (hσ : 0 < σ) (m : ℕ) (hm : 7 ≤ m) (N₀ : ℝ) (hN₀ : 0 < N₀) :
    ∃ ε d₀ : ℝ, 0 < ε ∧ max (4 * (P.hi + 1)) 12 ≤ d₀ ∧
      ∀ {I : Set ℝ} (_hI : MeasurableSet I) {N : ℕ} {k : Option ℝ} {lamf : ℝ}
        {lam Bhat : ℝ → ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Z Z₁ Z₂ cr : ℝ → ℝ × ℝ → ℝ}
        {f : ℝ × ℝ → ℝ} {δ₁ δ₂ bΦ : ℝ},
        1 ≤ N → N₀ ≤ (N : ℝ) → KindOK d₀ k →
        (σ / 2 ≤ lamf ∧ lamf ≤ 2 * σ) →
        AEStronglyMeasurable lam (volume.restrict I) →
        AEStronglyMeasurable Bhat (volume.restrict I) →
        (∀ s ∈ I, σ / 2 ≤ lam s ∧ lam s ≤ 2 * σ) →
        (∀ p : ℝ × ℝ, AEStronglyMeasurable (fun s => Z s p) (volume.restrict I) ∧
          AEStronglyMeasurable (fun s => cr s p) (volume.restrict I) ∧
          AEStronglyMeasurable (fun s => Φ s p) (volume.restrict I)) →
        (∀ s ∈ I, (∀ p : ℝ × ℝ, p.2 ∈ P.E → Z s p = Z₁ s p + Z₂ s p) ∧
          (∃ a b : ℝ → ℝ, ∀ p : ℝ × ℝ, Z₁ s p = a p.2 * cos p.1 + b p.2 * sin p.1) ∧
          CmLe P (m + 2) (Z₁ s) δ₁ ∧ PerX (N : ℝ) (Z₂ s) ∧ CmLe P (m + 2) (Z₂ s) δ₂ ∧
          PerX (N : ℝ) (Φ s) ∧ FieldCmLe (m + 2) (Φ s) bΦ) →
        0 ≤ δ₁ → 0 ≤ δ₂ → 0 ≤ bΦ → δ₁ + δ₂ ≤ ε →
        PerX (N : ℝ) f → ContDiffOn ℝ (1 : ℕ) f (univ ×ˢ P.E) →
        (∀ p : ℝ × ℝ, p.2 ∈ P.E →
          AEStronglyMeasurable (fun s => graphAZ ϱ k P (lam s) (Bhat s) (Φ s) (Z s) p) (volume.restrict I) ∧
          AEStronglyMeasurable (fun s => cSmOp ϱ k P lamf (lam s) (Bhat s) (Φ s) (Z s) p) (volume.restrict I) ∧
          AEStronglyMeasurable (fun s => mMultOp ϱ k P (lam s) (Bhat s) (Φ s) (Z s) p) (volume.restrict I) ∧
          AEStronglyMeasurable (fun s => R0Op ϱ k P lamf (lam s) (Bhat s) (Φ s) (Z s) f p) (volume.restrict I) ∧
          AEStronglyMeasurable (fun s => linF ϱ k P (lam s) (Bhat s) (Φ s) (Z s) f p - cr s p * dxFn f p) (volume.restrict I)) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  obtain ⟨ε_dx, hε_dx, hDxM⟩ := aestronglyMeasurable_dxT_anyLam ϱ hP hσ
  obtain ⟨C_dec, ε_dec, d_dec, _, hε_dec, hd_dec, hDec⟩ :=
    cSmOp_and_mMultOp_shift_decomp_anyLam ϱ hP hσ m hm N₀ hN₀
  obtain ⟨C_cf, ε_cf, d_cf, hε_cf, hCF⟩ := kernel_cut_vs_full ϱ P hP m hm (N₀ / (2 * σ)) (by positivity)
  obtain ⟨C_flat, d_flat, hC_flat, hd_flat, hFlat⟩ := cmLe_flat_cut_diff ϱ hP m hm
  obtain ⟨C_sc, hC_sc, hSc⟩ := cmLe_scaleX hP (m + 2)
  obtain ⟨C_ext2, hC2_pos, hExt2⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt 2
  let K_sc : ℝ := C_sc * (max 1 (2 * σ)) ^ (m + 2)
  have hK_sc : 0 < K_sc := by dsimp only [K_sc]; positivity
  let ε_lip : ℝ := (4 * C_ext2 * max 1 (2 * σ))⁻¹
  let ε_gok : ℝ := min (P.lo / 2) (1 / (2 * max 1 (2 * σ) * C_ext2))
  let ε_tot : ℝ := min (min ε_dx ε_dec) (min (ε_cf / K_sc) (min ε_lip ε_gok))
  have hε_tot : 0 < ε_tot := by
    dsimp only [ε_tot, ε_lip, ε_gok]
    exact lt_min (lt_min hε_dx hε_dec) (lt_min (div_pos hε_cf hK_sc)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  let d_tot : ℝ := max (max (4 * (P.hi + 1)) 12) (max d_dec (max d_cf d_flat))
  refine ⟨ε_tot, d_tot, hε_tot, le_max_left _ _, ?_⟩
  intro I hI N k lamf lam Bhat Φ Z Z₁ Z₂ cr f δ₁ δ₂ bΦ
    hN hN₀_le hk hlamf hlam_m hBhat_m hlam_bd hZcrΦ_m hsp hδ₁ hδ₂ hbΦ hδ_sum hf_per hf_cd
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.1 hN)
  have hk_dec : KindOK d_dec k := by
    cases k with
    | none => trivial
    | some d => exact ((le_max_left _ _).trans (le_max_right _ _)).trans hk
  have hk_dx : KindOK (max (4 * (P.hi + 1)) 12) k := by
    cases k with
    | none => trivial
    | some d => exact (le_max_left _ _).trans hk
  -- Profile `P.p` properties:
  have hp_sm : ContDiff ℝ ∞ P.p := by
    have : P.p = fun y => -deriv P.b y := funext fun y => by rw [hP.b_deriv]; ring
    rw [this]; exact (contDiff_infty_iff_deriv.1 hP.b_smooth).2.neg
  have hp_cd1 : ContDiffOn ℝ (1 : ℕ) (fun q : ℝ × ℝ => P.p q.2) (univ ×ˢ P.E) :=
    ((hp_sm.of_le (by simp)).comp contDiff_snd).contDiffOn
  have hp_bdd : ∃ Mp : ℝ, ∀ q : ℝ × ℝ, q.2 ∈ P.E → |P.p q.2| ≤ Mp := by
    obtain ⟨M, hM⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn hp_sm.continuous.continuousOn
    exact ⟨M, fun q hq => by simpa [Real.norm_eq_abs] using hM q.2 hq⟩
  -- `CmLe P 2 (Z s) (δ₁ + δ₂)` and Lipschitz bound on `Z s`:
  have hZ_cm2 : ∀ s ∈ I, CmLe P 2 (Z s) (δ₁ + δ₂) := fun s hs => by
    obtain ⟨hZeq, _, hZ1c, _, hZ2c, _, _⟩ := hsp s hs
    exact cmLe_congr (fun p hp => hZeq p hp.2)
      (cmLe_of_le (by omega) (cmLe_add hP hZ1c hZ2c))
  have hZ_lip : ∀ s ∈ I, ∀ p₁ p₂ : ℝ × ℝ, p₁.2 ∈ P.E → p₂.2 ∈ P.E →
      |Z s p₁ - Z s p₂| ≤ (1 / 4) * (|p₁.1 - p₂.1| / lam s + |p₁.2 - p₂.2|) := fun s hs p₁ p₂ hp₁ hp₂ => by
    have hlam_pos : 0 < lam s := by linarith [(hlam_bd s hs).1]
    have hlam_hi : lam s ≤ 2 * σ := (hlam_bd s hs).2
    let Ze := StripExt.stripExtOp P.lo P.hi hlo hlt 2 (Z s)
    have hZe_res := hExt2 (Z s) (δ₁ + δ₂) (add_nonneg hδ₁ hδ₂)
      (by rw [← hE]; exact (hZ_cm2 s hs).1)
      (fun i hi p hp => by rw [← hE]; exact (hZ_cm2 s hs).2 i hi p (by rwa [← hE] at hp))
    have h1 : |Ze p₁ - Ze p₂| ≤ C_ext2 * (δ₁ + δ₂) * ‖p₁ - p₂‖ := by
      have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := Ze) (f' := fderiv ℝ Ze)
        (s := univ) (C := C_ext2 * (δ₁ + δ₂)) (x := p₂) (y := p₁)
        (fun w _ => (hZe_res.1.differentiable (by simp) w).hasFDerivAt.hasFDerivWithinAt)
        (fun w _ => by rw [← norm_iteratedFDeriv_one]; exact hZe_res.2 1 (by omega) w)
        convex_univ trivial trivial
      simpa [Real.norm_eq_abs] using h
    dsimp only [Ze] at h1
    rw [StripExt.stripExtOp_eq_of_mem hlo hlt 2 (Z s) (by rw [← hE]; exact hp₁),
        StripExt.stripExtOp_eq_of_mem hlo hlt 2 (Z s) (by rw [← hE]; exact hp₂)] at h1
    have hnorm_le : ‖p₁ - p₂‖ ≤ max 1 (2 * σ) * (|p₁.1 - p₂.1| / lam s + |p₁.2 - p₂.2|) := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
      refine max_le ?_ ?_
      · have h1' : |p₁.1 - p₂.1| = lam s * (|p₁.1 - p₂.1| / lam s) := by field_simp [hlam_pos.ne']
        have h2' : lam s ≤ max 1 (2 * σ) := hlam_hi.trans (le_max_right _ _)
        have h3' : 0 ≤ |p₁.1 - p₂.1| / lam s := div_nonneg (abs_nonneg _) hlam_pos.le
        nlinarith [abs_nonneg (p₁.2 - p₂.2), le_max_left (1 : ℝ) (2 * σ)]
      · have h1' : 0 ≤ |p₁.1 - p₂.1| / lam s := div_nonneg (abs_nonneg _) hlam_pos.le
        nlinarith [abs_nonneg (p₁.2 - p₂.2), le_max_left (1 : ℝ) (2 * σ)]
    have hcoef : C_ext2 * (δ₁ + δ₂) * max 1 (2 * σ) ≤ 1 / 4 := by
      have hle : δ₁ + δ₂ ≤ ε_lip := hδ_sum.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hpos : 0 < C_ext2 * max 1 (2 * σ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hle hpos.le
      have hcancel : (C_ext2 * max 1 (2 * σ)) * ε_lip = 1 / 4 := by
        dsimp only [ε_lip]; field_simp [hC2_pos.ne', (show (0 : ℝ) < max 1 (2 * σ) by positivity).ne']
      linarith
    calc |Z s p₁ - Z s p₂| ≤ C_ext2 * (δ₁ + δ₂) * ‖p₁ - p₂‖ := h1
      _ ≤ C_ext2 * (δ₁ + δ₂) * (max 1 (2 * σ) * (|p₁.1 - p₂.1| / lam s + |p₁.2 - p₂.2|)) :=
          mul_le_mul_of_nonneg_left hnorm_le (by positivity)
      _ = (C_ext2 * (δ₁ + δ₂) * max 1 (2 * σ)) * (|p₁.1 - p₂.1| / lam s + |p₁.2 - p₂.2|) := by ring
      _ ≤ (1 / 4) * (|p₁.1 - p₂.1| / lam s + |p₁.2 - p₂.2|) :=
          mul_le_mul_of_nonneg_right hcoef (add_nonneg (div_nonneg (abs_nonneg _) hlam_pos.le) (abs_nonneg _))
  -- Step 1: `(graphVel ϱ k P (lam s) (Z s) p).1` is `AEStronglyMeasurable` on `I`!
  -- First, for `k = some d` (`d ≥ 4 * (P.hi + 1)`), on `I` it equals `Tcut ϱ d (lam s) P (Z s) (fun q => P.p q.2) p`:
  have hgv_congr : ∀ (k' : Option ℝ) (lam' : ℝ) (Za Zb : ℝ × ℝ → ℝ),
      (∀ q : ℝ × ℝ, q.2 ∈ P.E → Za q = Zb q) → ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      graphVel ϱ k' P lam' Za p = graphVel ϱ k' P lam' Zb p := fun k' lam' Za Zb hEq p hp => by
    have hgs : graphScalar P Za = graphScalar P Zb := by
      funext q; unfold graphScalar
      have hset : {y | y ∈ P.E ∧ y + Za (q.1, y) ≤ q.2} = {y | y ∈ P.E ∧ y + Zb (q.1, y) ≤ q.2} := by
        ext y; exact and_congr_right fun hy => by rw [hEq (q.1, y) hy]
      have hex : (∃ y ∈ P.E, y + Za (q.1, y) ≤ q.2) ↔ (∃ y ∈ P.E, y + Zb (q.1, y) ≤ q.2) := by
        exact exists_congr fun y => and_congr_right fun hy => by rw [hEq (q.1, y) hy]
      simp only [hset, hex]
    unfold graphVel physScalar
    rw [hgs, hEq p hp]
  have hgv_some_eq_Tcut : ∀ d : ℝ, 4 * (P.hi + 1) ≤ d → ∀ s ∈ I, ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      (graphVel ϱ (some d) P (lam s) (Z s) p).1 = Tcut ϱ d (lam s) P (Z s) (fun q => P.p q.2) p := by
    intro d hd s hs p hp
    have hd_pos : 0 < d := by linarith [hlo, hlt]
    have hlam_pos : 0 < lam s := by linarith [(hlam_bd s hs).1]
    obtain ⟨hZeq, ⟨as, bs, hZ1⟩, hZ1c, hZ2p, hZ2c, _, _⟩ := hsp s hs
    let Zs : ℝ × ℝ → ℝ := fun q => Z₁ s q + Z₂ s q
    have hZs_per : PerX (N : ℝ) Zs := fun q => by
      dsimp only [Zs]
      have h1 : Z₁ s (q.1 + 2 * π * (N : ℝ), q.2) = Z₁ s q := by
        rw [hZ1, hZ1, show q.1 + 2 * π * (N : ℝ) = q.1 + (N : ℕ) * (2 * π) by ring,
          Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
      rw [h1, hZ2p q]
    let Zsc : ℝ × ℝ → ℝ := fun w => Zs (lam s * w.1, w.2)
    have hZsc_per : PerX ((N : ℝ) / lam s) Zsc := fun w => by
      dsimp only [Zsc]; rw [show lam s * (w.1 + 2 * π * ((N : ℝ) / lam s)) = lam s * w.1 + 2 * π * (N : ℝ) by
        field_simp [hlam_pos.ne']]; exact hZs_per (lam s * w.1, w.2)
    have hZs_cm2 : CmLe P 2 Zs (δ₁ + δ₂) := cmLe_of_le (by omega) (cmLe_add hP hZ1c hZ2c)
    have hZsc_cd1 : ContDiffOn ℝ (1 : ℕ) Zsc (univ ×ˢ P.E) := by
      let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (lam s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
      exact (hZs_cm2.1.of_le (by norm_num)).comp L.contDiff.contDiffOn fun w hw => ⟨trivial, hw.2⟩
    have hZsc_ok : GraphOK P Zsc := by
      refine ⟨fun x y hy => ?_, fun x y hy y' hy' _ => ?_⟩
      · have h0 := hZs_cm2.2 0 (by omega) (lam s * x, y) ⟨trivial, hy⟩
        rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h0
        have hle : δ₁ + δ₂ ≤ P.lo / 2 :=
          hδ_sum.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        exact h0.trans hle
      · have h1 := hZ_lip s hs (lam s * x, y) (lam s * x, y') hy hy'
        rw [hZeq (lam s * x, y) hy, hZeq (lam s * x, y') hy'] at h1
        change |Zs (lam s * x, y) - Zs (lam s * x, y')| ≤ |y - y'| / 2
        simp only [sub_self, abs_zero, zero_div, zero_add] at h1
        linarith [abs_nonneg (y - y')]
    rw [hgv_congr (some d) (lam s) (Z s) Zs hZeq p hp,
      graphVel_scaleX ϱ (some d) P hlam_pos Zs p,
      graphVel_cut_fst_eq_Tcut hP hd_pos (div_pos hN_pos hlam_pos) hZsc_per hZsc_cd1 hZsc_ok (p.1 / lam s, p.2)]
    have hTsc := Tcut_scaleX ϱ d hlam_pos P Zs (fun q => P.p q.2) p
    have hqeq : (fun w : ℝ × ℝ => P.p (lam s * w.1, w.2).2) = fun q => P.p q.2 := rfl
    rw [hqeq] at hTsc
    rw [← hTsc]
    unfold Tcut
    refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
    have hE_meas : MeasurableSet P.E := by rw [hE]; exact measurableSet_Icc.union measurableSet_Icc
    exact setIntegral_congr_fun hE_meas fun y' hy' => by rw [hZeq p hp, hZeq (x', y') hy']
  have hgv_some_m : ∀ d : ℝ, 4 * (P.hi + 1) ≤ d → ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      AEStronglyMeasurable (fun s => (graphVel ϱ (some d) P (lam s) (Z s) p).1) (volume.restrict I) := by
    intro d hd p hp
    have hTc := aestronglyMeasurable_Tcut ϱ hP hI hσ hd hlam_m hlam_bd (fun q => (hZcrΦ_m q).1)
      hZ_cm2 hZ_lip hp_cd1.continuousOn hp_bdd p hp
    refine hTc.congr ?_
    filter_upwards [ae_restrict_mem hI] with s hs
    exact (hgv_some_eq_Tcut d hd s hs p hp).symm
  have hgv_m : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      AEStronglyMeasurable (fun s => (graphVel ϱ k P (lam s) (Z s) p).1) (volume.restrict I) := by
    intro p hp
    cases k with
    | some d => exact hgv_some_m d ((le_max_left _ _).trans ((le_max_left _ _).trans hk)) p hp
    | none =>
      let d_base : ℝ := max (4 * (P.hi + 1)) (max d_cf d_flat)
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (fun n : ℕ => hgv_some_m (d_base + n) (by
          linarith [le_max_left (4 * (P.hi + 1)) (max d_cf d_flat), Nat.cast_nonneg (α := ℝ) n]) p hp) ?_
      filter_upwards [ae_restrict_mem hI] with s hs
      have hlam_pos : 0 < lam s := by linarith [(hlam_bd s hs).1]
      have hlam_hi : lam s ≤ 2 * σ := (hlam_bd s hs).2
      obtain ⟨hZeq, ⟨as, bs, hZ1⟩, hZ1c, hZ2p, hZ2c, _, _⟩ := hsp s hs
      let Zs : ℝ × ℝ → ℝ := fun q => Z₁ s q + Z₂ s q
      have hZs_per : PerX (N : ℝ) Zs := fun q => by
        dsimp only [Zs]
        have h1 : Z₁ s (q.1 + 2 * π * (N : ℝ), q.2) = Z₁ s q := by
          rw [hZ1, hZ1, show q.1 + 2 * π * (N : ℝ) = q.1 + (N : ℕ) * (2 * π) by ring,
            Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
        rw [h1, hZ2p q]
      let Zsc : ℝ × ℝ → ℝ := fun w => Zs (lam s * w.1, w.2)
      have hZsc_per : PerX ((N : ℝ) / lam s) Zsc := fun w => by
        dsimp only [Zsc]; rw [show lam s * (w.1 + 2 * π * ((N : ℝ) / lam s)) = lam s * w.1 + 2 * π * (N : ℝ) by
          field_simp [hlam_pos.ne']]; exact hZs_per (lam s * w.1, w.2)
      have hZsc_cm : CmLe P (m + 2) Zsc (K_sc * (δ₁ + δ₂)) :=
        cmLe_mono (hSc hlam_pos (add_nonneg hδ₁ hδ₂) (cmLe_add hP hZ1c hZ2c)) (by
          have hpow : (max 1 (lam s)) ^ (m + 2) ≤ (max 1 (2 * σ)) ^ (m + 2) :=
            pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) (max_le_max_left 1 hlam_hi) (m + 2)
          dsimp only [K_sc]; gcongr)
      have hN_lam : N₀ / (2 * σ) ≤ (N : ℝ) / lam s :=
        (div_le_div_of_nonneg_right hN₀_le (by positivity)).trans (div_le_div_of_nonneg_left hN_pos.le hlam_pos hlam_hi)
      have hδ_cf : K_sc * (δ₁ + δ₂) ≤ ε_cf := by
        have h1 := mul_le_mul_of_nonneg_left (hδ_sum.trans ((min_le_right _ _).trans (min_le_left _ _))) hK_sc.le
        rwa [mul_div_cancel₀ _ hK_sc.ne'] at h1
      have hflat0 : (graphVel ϱ none P 1 (fun _ => 0) (p.1 / lam s, p.2)).1 = stripU P p.2 := by
        have h0 := (hFlat none 1 trivial zero_lt_one).2 0 (by omega) (p.1 / lam s, p.2) ⟨trivial, hp⟩
        rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h0
        linarith [abs_nonpos_iff.1 h0]
      have hbound_n : ∀ n : ℕ,
          |(graphVel ϱ (some (d_base + n)) P (lam s) (Z s) p).1 -
            (graphVel ϱ none P (lam s) (Z s) p).1| ≤
          (max C_cf 0 * (K_sc * (δ₁ + δ₂)) + C_flat) / (d_base + n) := fun n => by
        have hd_ge_cf : d_cf ≤ d_base + n := by
          linarith [le_max_left d_cf d_flat, le_max_right (4 * (P.hi + 1)) (max d_cf d_flat), Nat.cast_nonneg (α := ℝ) n]
        have hd_ge_fl : d_flat ≤ d_base + n := by
          linarith [le_max_right d_cf d_flat, le_max_right (4 * (P.hi + 1)) (max d_cf d_flat), Nat.cast_nonneg (α := ℝ) n]
        have hd_pos : 0 < d_base + n := by
          linarith [hlo, hlt, le_max_left (4 * (P.hi + 1)) (max d_cf d_flat), Nat.cast_nonneg (α := ℝ) n]
        have hcf_bd := ((hCF ((N : ℝ) / lam s) (d_base + n) hN_lam hd_ge_cf).2 Zsc (K_sc * (δ₁ + δ₂))
          hZsc_per hδ_cf hZsc_cm).1.1.2 0 (by omega) (p.1 / lam s, p.2) ⟨trivial, hp⟩
        rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at hcf_bd
        dsimp only [Prod.fst_sub] at hcf_bd
        have hfl_bd := (hFlat (some (d_base + n)) 1 hd_ge_fl zero_lt_one).2 0 (by omega) (p.1 / lam s, p.2) ⟨trivial, hp⟩
        rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at hfl_bd
        dsimp only at hfl_bd
        rw [hgv_congr (some (d_base + n)) (lam s) (Z s) Zs hZeq p hp,
          hgv_congr none (lam s) (Z s) Zs hZeq p hp,
          graphVel_scaleX ϱ (some (d_base + n)) P hlam_pos Zs p,
          graphVel_scaleX ϱ none P hlam_pos Zs p]
        have htri : |(graphVel ϱ (some (d_base + n)) P 1 Zsc (p.1 / lam s, p.2)).1 -
            (graphVel ϱ none P 1 Zsc (p.1 / lam s, p.2)).1| ≤
            |((graphVel ϱ (some (d_base + n)) P 1 Zsc (p.1 / lam s, p.2)).1 -
              (graphVel ϱ (some (d_base + n)) P 1 (fun _ => 0) (p.1 / lam s, p.2)).1) -
             ((graphVel ϱ none P 1 Zsc (p.1 / lam s, p.2)).1 -
              (graphVel ϱ none P 1 (fun _ => 0) (p.1 / lam s, p.2)).1)| +
            |(graphVel ϱ (some (d_base + n)) P 1 (fun _ => 0) (p.1 / lam s, p.2)).1 - stripU P p.2| := by
          rw [hflat0]
          have h1 := abs_add_le
            (((graphVel ϱ (some (d_base + n)) P 1 Zsc (p.1 / lam s, p.2)).1 -
              (graphVel ϱ (some (d_base + n)) P 1 (fun _ => 0) (p.1 / lam s, p.2)).1) -
             ((graphVel ϱ none P 1 Zsc (p.1 / lam s, p.2)).1 - stripU P p.2))
            ((graphVel ϱ (some (d_base + n)) P 1 (fun _ => 0) (p.1 / lam s, p.2)).1 - stripU P p.2)
          convert h1 using 2; ring
        have hcf_le : C_cf * (K_sc * (δ₁ + δ₂)) / (d_base + n) ≤ max C_cf 0 * (K_sc * (δ₁ + δ₂)) / (d_base + n) := by
          gcongr; exact le_max_left _ _
        calc |(graphVel ϱ (some (d_base + n)) P 1 Zsc (p.1 / lam s, p.2)).1 -
              (graphVel ϱ none P 1 Zsc (p.1 / lam s, p.2)).1|
            ≤ max C_cf 0 * (K_sc * (δ₁ + δ₂)) / (d_base + n) + C_flat / (d_base + n) := by linarith
          _ = _ := by rw [← add_div]
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
        (fun n => by simpa [Real.norm_eq_abs] using hbound_n n) ?_)
      have hden : Tendsto (fun n : ℕ => d_base + (n : ℝ)) atTop atTop :=
        Filter.tendsto_atTop_add_const_left atTop d_base tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.div_atTop hden
  -- Step 2: `graphAZ` and `cSmOp` are `AEStronglyMeasurable` on `I`:
  have hΦ1_m : ∀ p : ℝ × ℝ,
      AEStronglyMeasurable (fun s => (Φ s (p.1, p.2 + Z s p)).1) (volume.restrict I) := fun p => by
    refine aestronglyMeasurable_caratheodory_1D hI
      (F := fun s y => (Φ s (p.1, y)).1) (g := fun s => p.2 + Z s p) ?_ ?_ ?_
    · intro s hs
      exact continuous_fst.comp ((hsp s hs).2.2.2.2.2.2.1.continuous.comp (continuous_const.prodMk continuous_id))
    · intro y
      exact continuous_fst.comp_aestronglyMeasurable (hZcrΦ_m (p.1, y)).2.2
    · exact aestronglyMeasurable_const.add (hZcrΦ_m p).1
  have hAZ_m : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      AEStronglyMeasurable (fun s => graphAZ ϱ k P (lam s) (Bhat s) (Φ s) (Z s) p) (volume.restrict I) := fun p hp => by
    unfold graphAZ graphA
    change AEStronglyMeasurable (fun s => (graphVel ϱ k P (lam s) (Z s) p).1 +
        Bhat s * (p.2 + Z s p) + (Φ s (p.1, p.2 + Z s p)).1) (volume.restrict I)
    exact ((hgv_m p hp).add (hBhat_m.mul (aestronglyMeasurable_const.add (hZcrΦ_m p).1))).add (hΦ1_m p)
  have hcSm_m : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      AEStronglyMeasurable (fun s => cSmOp ϱ k P lamf (lam s) (Bhat s) (Φ s) (Z s) p) (volume.restrict I) := fun p hp => by
    unfold cSmOp
    exact (hlam_m.mul (hAZ_m p hp)).sub aestronglyMeasurable_const
  -- Step 3: `dxFn (graphAZ ...)` and `divΦ` and `mMultOp` are `AEStronglyMeasurable`:
  have hAZ_diff : ∀ s ∈ I, ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      DifferentiableAt ℝ (fun x => graphAZ ϱ k P (lam s) (Bhat s) (Φ s) (Z s) (x, p.2)) p.1 := by
    intro s hs p hp
    have hlam_pos : 0 < lam s := by linarith [(hlam_bd s hs).1]
    obtain ⟨hZeq, ⟨as, bs, hZ1⟩, hZ1c, hZ2p, hZ2c, hΦp, hΦc⟩ := hsp s hs
    have hdec := hDec N k lamf (lam s) (Bhat s) (Φ s) (Z s) (Z₁ s) (Z₂ s) as bs δ₁ δ₂ bΦ
      hN hN₀_le hk_dec hlamf (hlam_bd s hs) hZeq hZ1 hZ1c hZ2p hZ2c hΦp hΦc
      hδ₁ hδ₂ hbΦ (hδ_sum.trans ((min_le_left _ _).trans (min_le_right _ _)))
    obtain ⟨_, ⟨_, _, _, _, hcSm_cm, _, _⟩, _⟩ := hdec
    have h1d : ContDiffOn ℝ (1 : ℕ) (fun x : ℝ => cSmOp ϱ k P lamf (lam s) (Bhat s) (Φ s) (Z s) (x, p.2)) univ :=
      (hcSm_cm.1.of_le (by exact_mod_cast (show 1 ≤ m + 1 by omega))).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn fun x _ => ⟨trivial, hp⟩
    have hcSm_d : DifferentiableAt ℝ (fun x => cSmOp ϱ k P lamf (lam s) (Bhat s) (Φ s) (Z s) (x, p.2)) p.1 :=
      (h1d.differentiableOn (by simp) p.1 trivial).differentiableAt Filter.univ_mem
    have hfun : (fun x => graphAZ ϱ k P (lam s) (Bhat s) (Φ s) (Z s) (x, p.2)) =
        fun x => (lam s)⁻¹ * (cSmOp ϱ k P lamf (lam s) (Bhat s) (Φ s) (Z s) (x, p.2) + lamf * stripU P p.2) := by
      funext x; unfold cSmOp; field_simp [hlam_pos.ne']; ring
    rw [hfun]
    exact (hcSm_d.add (differentiableAt_const _)).const_mul _
  have hdxAZ_m : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      AEStronglyMeasurable (fun s => dxFn (graphAZ ϱ k P (lam s) (Bhat s) (Φ s) (Z s)) p) (volume.restrict I) := fun p hp =>
    aestronglyMeasurable_deriv_of_pointwise hI
      (F := fun s x => graphAZ ϱ k P (lam s) (Bhat s) (Φ s) (Z s) (x, p.2))
      (fun s hs => hAZ_diff s hs p hp) (fun x => hAZ_m (x, p.2) hp)
  have hdivΦ_m : ∀ p : ℝ × ℝ,
      AEStronglyMeasurable (fun s => divΦ (lam s) (Φ s) (p.1, p.2 + Z s p)) (volume.restrict I) := fun p => by
    -- Express `divΦ lam Φ (x, Y) = lam * ∂_x (Φ₁)(x, Y) + ∂_Y (Φ₂)(x, Y)` via `deriv`!
    have hdx1_eq : ∀ s ∈ I, ∀ Y : ℝ, (fderiv ℝ (Φ s) (p.1, Y) (1, 0)).1 = deriv (fun x => (Φ s (x, Y)).1) p.1 := fun s hs Y => by
      have hcd := (hsp s hs).2.2.2.2.2.2.1
      have hd1 : HasDerivAt (fun x : ℝ => (x, Y)) ((1 : ℝ), (0 : ℝ)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 Y)
      have hcomp := (hcd.differentiable (by simp) (p.1, Y)).hasFDerivAt.comp_hasDerivAt p.1 hd1
      exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.1 hcomp).deriv.symm
    have hdy2_eq : ∀ s ∈ I, ∀ Y : ℝ, (fderiv ℝ (Φ s) (p.1, Y) (0, 1)).2 = deriv (fun y => (Φ s (p.1, y)).2) Y := fun s hs Y => by
      have hcd := (hsp s hs).2.2.2.2.2.2.1
      have hd2 : HasDerivAt (fun y : ℝ => (p.1, y)) ((0 : ℝ), (1 : ℝ)) Y :=
        (hasDerivAt_const Y p.1).prodMk (hasDerivAt_id Y)
      have hcomp := (hcd.differentiable (by simp) (p.1, Y)).hasFDerivAt.comp_hasDerivAt Y hd2
      exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt Y hcomp).deriv.symm
    have h1_m : AEStronglyMeasurable (fun s => (fderiv ℝ (Φ s) (p.1, p.2 + Z s p) (1, 0)).1) (volume.restrict I) := by
      refine aestronglyMeasurable_caratheodory_1D hI
        (F := fun s Y => (fderiv ℝ (Φ s) (p.1, Y) (1, 0)).1) (g := fun s => p.2 + Z s p) ?_ ?_
        (aestronglyMeasurable_const.add (hZcrΦ_m p).1)
      · intro s hs
        have hcd := (hsp s hs).2.2.2.2.2.2.1
        exact continuous_fst.comp ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((1 : ℝ), 0)).continuous.comp
          ((hcd.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)))
      · intro Y
        have hm := aestronglyMeasurable_deriv_of_pointwise hI (x₀ := p.1)
          (F := fun s x => (Φ s (x, Y)).1)
          (fun s hs => by
            have hcd := (hsp s hs).2.2.2.2.2.2.1
            have hcomp := (hcd.differentiable (by simp) (p.1, Y)).hasFDerivAt.comp_hasDerivAt p.1
              ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 Y))
            exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.1 hcomp).differentiableAt)
          (fun x => continuous_fst.comp_aestronglyMeasurable (hZcrΦ_m (x, Y)).2.2)
        exact hm.congr (by filter_upwards [ae_restrict_mem hI] with s hs; exact (hdx1_eq s hs Y).symm)
    have h2_m : AEStronglyMeasurable (fun s => (fderiv ℝ (Φ s) (p.1, p.2 + Z s p) (0, 1)).2) (volume.restrict I) := by
      refine aestronglyMeasurable_caratheodory_1D hI
        (F := fun s Y => (fderiv ℝ (Φ s) (p.1, Y) (0, 1)).2) (g := fun s => p.2 + Z s p) ?_ ?_
        (aestronglyMeasurable_const.add (hZcrΦ_m p).1)
      · intro s hs
        have hcd := (hsp s hs).2.2.2.2.2.2.1
        exact continuous_snd.comp ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((0 : ℝ), 1)).continuous.comp
          ((hcd.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)))
      · intro Y
        have hm := aestronglyMeasurable_deriv_of_pointwise hI (x₀ := Y)
          (F := fun s y => (Φ s (p.1, y)).2)
          (fun s hs => by
            have hcd := (hsp s hs).2.2.2.2.2.2.1
            have hcomp := (hcd.differentiable (by simp) (p.1, Y)).hasFDerivAt.comp_hasDerivAt Y
              ((hasDerivAt_const Y p.1).prodMk (hasDerivAt_id Y))
            exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt Y hcomp).differentiableAt)
          (fun y => continuous_snd.comp_aestronglyMeasurable (hZcrΦ_m (p.1, y)).2.2)
        exact hm.congr (by filter_upwards [ae_restrict_mem hI] with s hs; exact (hdy2_eq s hs Y).symm)
    unfold divΦ
    exact (hlam_m.mul h1_m).add h2_m
  have hmMult_m : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      AEStronglyMeasurable (fun s => mMultOp ϱ k P (lam s) (Bhat s) (Φ s) (Z s) p) (volume.restrict I) := fun p hp => by
    unfold mMultOp
    exact (hlam_m.mul (hdxAZ_m p hp)).neg.add (hdivΦ_m p)
  -- Step 4: `dxT (P.p * f)`, `R0Op`, and `linF - cr * dxFn`:
  have hpf_per : PerX (N : ℝ) (fun q => P.p q.2 * f q) := fun q => by dsimp only; rw [hf_per q]
  have hpf_cd : ContDiffOn ℝ (1 : ℕ) (fun q => P.p q.2 * f q) (univ ×ˢ P.E) := hp_cd1.mul hf_cd
  have hdxT_pf_m : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      AEStronglyMeasurable (fun s => dxT ϱ k (lam s) P (Z s) (fun q => P.p q.2 * f q) p) (volume.restrict I) := fun p hp =>
    hDxM hI hN hk_dx hlam_m hlam_bd (fun q => (hZcrΦ_m q).1)
      (fun s hs => by
        obtain ⟨h1, h2, h3, h4, h5, _, _⟩ := hsp s hs
        exact ⟨h1, h2, cmLe_of_le (by omega) h3, h4, cmLe_of_le (by omega) h5⟩)
      hδ₁ hδ₂ (hδ_sum.trans ((min_le_left _ _).trans (min_le_left _ _))) hpf_per hpf_cd p hp
  intro p hp
  have hf_diff : DifferentiableAt ℝ (fun x => f (x, p.2)) p.1 := by
    have h1d : ContDiffOn ℝ (1 : ℕ) (fun x : ℝ => f (x, p.2)) univ :=
      hf_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x _ => ⟨trivial, hp⟩
    exact (h1d.differentiableOn (by simp) p.1 trivial).differentiableAt Filter.univ_mem
  refine ⟨hAZ_m p hp, hcSm_m p hp, hmMult_m p hp, ?_, ?_⟩
  · unfold R0Op
    exact ((hmMult_m p hp).mul aestronglyMeasurable_const).add
      ((hlam_m.mul (hdxT_pf_m p hp)).sub aestronglyMeasurable_const)
  · have hlin_eq : ∀ s ∈ I,
        linF ϱ k P (lam s) (Bhat s) (Φ s) (Z s) f p - cr s p * dxFn f p =
          -(lam s * (dxFn (graphAZ ϱ k P (lam s) (Bhat s) (Φ s) (Z s)) p * f p +
            graphAZ ϱ k P (lam s) (Bhat s) (Φ s) (Z s) p * dxFn f p)) +
          lam s * dxT ϱ k (lam s) P (Z s) (fun q => P.p q.2 * f q) p +
          divΦ (lam s) (Φ s) (p.1, p.2 + Z s p) * f p - cr s p * dxFn f p := fun s hs => by
      unfold linF dxFn
      have hmul := (HasDerivAt.fun_mul (hAZ_diff s hs p hp).hasDerivAt hf_diff.hasDerivAt).deriv
      rw [hmul]
    have hrhs_m : AEStronglyMeasurable (fun s =>
        -(lam s * (dxFn (graphAZ ϱ k P (lam s) (Bhat s) (Φ s) (Z s)) p * f p +
          graphAZ ϱ k P (lam s) (Bhat s) (Φ s) (Z s) p * dxFn f p)) +
        lam s * dxT ϱ k (lam s) P (Z s) (fun q => P.p q.2 * f q) p +
        divΦ (lam s) (Φ s) (p.1, p.2 + Z s p) * f p - cr s p * dxFn f p) (volume.restrict I) :=
      ((((hlam_m.mul (((hdxAZ_m p hp).mul aestronglyMeasurable_const).add
        ((hAZ_m p hp).mul aestronglyMeasurable_const))).neg).add
        (hlam_m.mul (hdxT_pf_m p hp))).add
        ((hdivΦ_m p).mul aestronglyMeasurable_const)).sub
        ((hZcrΦ_m p).2.1.mul aestronglyMeasurable_const)
    exact hrhs_m.congr (by filter_upwards [ae_restrict_mem hI] with s hs; exact (hlin_eq s hs).symm)

end SQG.TermClose
