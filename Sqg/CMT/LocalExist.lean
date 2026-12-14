/-
Category B1a (`sqg.tex` §5.1, CMT local existence): passage to the limit for the linear-transport
Picard iteration of `Sqg/CMT/Picard.lean`, yielding:
* `SQG.CMT.local_existence_Hs5`: quantitative local smooth existence on `[0, T]` for every
  `0 < T ≤ existTime (Hs 5 θ₀)` (used directly for BKM continuation in Category B1b);
* `SQG.CMT.CMT_local_existence_proved`: exact definitional match (`rfl`) to `SQG.CMT_local_existence`.

Zero `sorry`, strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/
import Sqg.CMT.Smooth
import Sqg.CMT.Picard

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Metric Filter Topology
open scoped ContDiff

noncomputable section

namespace SQG.CMT

/-! ### Part 1: Fourier Cauchy–Schwarz Interpolation -/

private lemma kw_append (v w : List Bool) (k : ℤ × ℤ) : kw (v ++ w) k = kw v k * kw w k := by
  simp only [kw, List.map_append, List.prod_append]

/-- **Fourier `L²` interpolation**: `N2 (∂^w f) ≤ √(N2 f) * √(N2 (∂^{w ++ w} f))`. -/
theorem N2_pdw_le_interp {f : ℝ × ℝ → ℝ} (hf : SP f) (w : List Bool) :
    N2 (pdw w f) ≤ √(N2 f) * √(N2 (pdw (w ++ w) f)) := by
  have hπ : (0 : ℝ) < ((2 * π) ^ 2 : ℝ)⁻¹ := by positivity
  set a : ℤ × ℤ → ℝ := fun k => ‖fourierCoeff (fun z => (f z : ℂ)) k‖
  set b : ℤ × ℤ → ℝ := fun k => ‖fourierCoeff (fun z => (pdw (w ++ w) f z : ℂ)) k‖
  have hpa : HasSum (fun k => a k ^ 2) (((2 * π) ^ 2 : ℝ)⁻¹ * N2 f) := hf.parseval
  have hpb : HasSum (fun k => b k ^ 2) (((2 * π) ^ 2 : ℝ)⁻¹ * N2 (pdw (w ++ w) f)) :=
    (hf.pdw (w ++ w)).parseval
  have hpw : HasSum (fun k => ‖fourierCoeff (fun z => (pdw w f z : ℂ)) k‖ ^ 2)
      (((2 * π) ^ 2 : ℝ)⁻¹ * N2 (pdw w f)) := (hf.pdw w).parseval
  have hterm : ∀ k : ℤ × ℤ, ‖fourierCoeff (fun z => (pdw w f z : ℂ)) k‖ ^ 2 = a k * b k := by
    intro k
    simp only [a, b, fourierCoeff_pdw hf, kw_append, norm_mul]
    ring
  have hcs := (tsum_mul_sq_le (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    hpa.summable hpb.summable).2
  have hsum_eq : ∑' k, a k * b k = ((2 * π) ^ 2 : ℝ)⁻¹ * N2 (pdw w f) := by
    simp_rw [← hterm]
    exact hpw.tsum_eq
  rw [hsum_eq, hpa.tsum_eq, hpb.tsum_eq] at hcs
  have hsq : (((2 * π) ^ 2 : ℝ)⁻¹ * N2 (pdw w f)) ^ 2 ≤
      (((2 * π) ^ 2 : ℝ)⁻¹ * (√(N2 f) * √(N2 (pdw (w ++ w) f)))) ^ 2 := by
    calc (((2 * π) ^ 2 : ℝ)⁻¹ * N2 (pdw w f)) ^ 2
        ≤ (((2 * π) ^ 2 : ℝ)⁻¹ * N2 f) * (((2 * π) ^ 2 : ℝ)⁻¹ * N2 (pdw (w ++ w) f)) := hcs
      _ = (((2 * π) ^ 2 : ℝ)⁻¹) ^ 2 * (N2 f * N2 (pdw (w ++ w) f)) := by ring
      _ = (((2 * π) ^ 2 : ℝ)⁻¹) ^ 2 * (√(N2 f) ^ 2 * √(N2 (pdw (w ++ w) f)) ^ 2) := by
          rw [Real.sq_sqrt (N2_nonneg _), Real.sq_sqrt (N2_nonneg _)]
      _ = (((2 * π) ^ 2 : ℝ)⁻¹ * (√(N2 f) * √(N2 (pdw (w ++ w) f)))) ^ 2 := by ring
  have hnn1 : 0 ≤ ((2 * π) ^ 2 : ℝ)⁻¹ * N2 (pdw w f) := mul_nonneg hπ.le (N2_nonneg _)
  have hnn2 : 0 ≤ ((2 * π) ^ 2 : ℝ)⁻¹ * (√(N2 f) * √(N2 (pdw (w ++ w) f))) :=
    mul_nonneg hπ.le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hle : ((2 * π) ^ 2 : ℝ)⁻¹ * N2 (pdw w f) ≤
      ((2 * π) ^ 2 : ℝ)⁻¹ * (√(N2 f) * √(N2 (pdw (w ++ w) f))) := by
    nlinarith only [hsq, hnn1, hnn2]
  exact le_of_mul_le_mul_left hle hπ

/-- **Sup-norm interpolation**: `|∂^w f(z)| ≤ C_w * √(√(Hs (2(|w|+2)) f)) * √(√(N2 f))`. -/
theorem abs_pdw_le_interp {f : ℝ × ℝ → ℝ} (hf : SP f) (w : List Bool) (z : ℝ × ℝ) :
    |pdw w f z| ≤ √(sobC * ((words (w.length + 2)).card : ℝ)) *
      √(√(Hs (2 * (w.length + 2)) f)) * √(√(N2 f)) := by
  have hsob := sobolev_Hs hf (s := w.length + 2) (w := w) le_rfl z
  have hHs_le : Hs (w.length + 2) f ≤
      ((words (w.length + 2)).card : ℝ) * (√(N2 f) * √(Hs (2 * (w.length + 2)) f)) := by
    unfold Hs
    calc ∑ v ∈ words (w.length + 2), N2 (pdw v f)
        ≤ ∑ _v ∈ words (w.length + 2), (√(N2 f) * √(Hs (2 * (w.length + 2)) f)) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hvl : v.length ≤ w.length + 2 := mem_words.mp hv
          have h1 := N2_pdw_le_interp hf v
          have h2 : N2 (pdw (v ++ v) f) ≤ Hs (2 * (w.length + 2)) f :=
            N2_pdw_le_Hs (by simp; omega) f
          exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _))
      _ = ((words (w.length + 2)).card : ℝ) * (√(N2 f) * √(Hs (2 * (w.length + 2)) f)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsq : pdw w f z ^ 2 ≤
      sobC * ((words (w.length + 2)).card : ℝ) *
        (√(Hs (2 * (w.length + 2)) f) * √(N2 f)) := by
    calc pdw w f z ^ 2 ≤ sobC * Hs (w.length + 2) f := hsob
      _ ≤ sobC * (((words (w.length + 2)).card : ℝ) *
            (√(N2 f) * √(Hs (2 * (w.length + 2)) f))) :=
          mul_le_mul_of_nonneg_left hHs_le sobC_nonneg
      _ = _ := by ring
  have h1 := Real.abs_le_sqrt hsq
  have hnn1 : 0 ≤ sobC * ((words (w.length + 2)).card : ℝ) :=
    mul_nonneg sobC_nonneg (Nat.cast_nonneg _)
  rw [Real.sqrt_mul hnn1, Real.sqrt_mul (Real.sqrt_nonneg _)] at h1
  linarith only [h1]

/-! ### Part 2: Geometric Uniform Convergence & Spatial Smoothness of Uniform Limits -/

/-- If `|F (n + 1) x - F n x| ≤ C * r ^ n` on `S` with `0 ≤ r < 1`, then `F n` converges
uniformly on `S` to a function `g` with `|F n x - g x| ≤ C / (1 - r) * r ^ n`. -/
lemma exists_tendstoUniformlyOn_of_geom {α : Type*} {S : Set α} {F : ℕ → α → ℝ}
    {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : ∀ n : ℕ, ∀ x ∈ S, |F (n + 1) x - F n x| ≤ C * r ^ n) :
    ∃ g : α → ℝ, TendstoUniformlyOn F g atTop S ∧
      ∀ n : ℕ, ∀ x ∈ S, |F n x - g x| ≤ (C / (1 - r)) * r ^ n := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hdiff : ∀ n m : ℕ, n ≤ m → ∀ x ∈ S, |F m x - F n x| ≤ (C / (1 - r)) * r ^ n := by
    intro n m hnm x hx
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    clear hnm
    have htel : F (n + k) x - F n x = ∑ j ∈ Finset.range k, (F (n + j + 1) x - F (n + j) x) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih, show n + (k + 1) = n + k + 1 by omega]
        ring
    have hsum_le : |F (n + k) x - F n x| ≤ C * r ^ n * ∑ j ∈ Finset.range k, r ^ j := by
      rw [htel, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      have h1 := hstep (n + j) x hx
      rw [pow_add] at h1
      linarith only [h1]
    have hgeom : ∑ j ∈ Finset.range k, r ^ j ≤ (1 - r)⁻¹ := by
      have h1 := geom_sum_eq hr1.ne k
      rw [h1]
      have h2 : (r ^ k - 1) / (r - 1) = (1 - r ^ k) / (1 - r) := by
        rw [← neg_sub 1 (r ^ k), ← neg_sub 1 r, neg_div_neg_eq]
      rw [h2, div_eq_mul_inv]
      have hrk : 0 ≤ r ^ k := pow_nonneg hr0 k
      calc (1 - r ^ k) * (1 - r)⁻¹ ≤ 1 * (1 - r)⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr h1mr.le)
        _ = (1 - r)⁻¹ := one_mul _
    calc |F (n + k) x - F n x|
        ≤ C * r ^ n * ∑ j ∈ Finset.range k, r ^ j := hsum_le
      _ ≤ C * r ^ n * (1 - r)⁻¹ :=
          mul_le_mul_of_nonneg_left hgeom (mul_nonneg hC (pow_nonneg hr0 n))
      _ = (C / (1 - r)) * r ^ n := by ring
  have hcauchy : ∀ x ∈ S, CauchySeq (fun n => F n x) := by
    intro x hx
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend : Tendsto (fun n => (C / (1 - r)) * r ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (C / (1 - r))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hN' : (C / (1 - r)) * r ^ N < ε := by
      have := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    rcases le_total n m with hle | hle
    · rw [Real.dist_eq]
      calc |F m x - F n x| ≤ (C / (1 - r)) * r ^ n := hdiff n m hle x hx
        _ ≤ (C / (1 - r)) * r ^ N :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1.le hn) (by positivity)
        _ < ε := hN'
    · rw [Real.dist_eq, abs_sub_comm]
      calc |F n x - F m x| ≤ (C / (1 - r)) * r ^ m := hdiff m n hle x hx
        _ ≤ (C / (1 - r)) * r ^ N :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1.le hm) (by positivity)
        _ < ε := hN'
  let g : α → ℝ := fun x => limUnder atTop (fun n => F n x)
  have hpt : ∀ x ∈ S, Tendsto (fun n => F n x) atTop (𝓝 (g x)) := fun x hx =>
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy x hx))
  have hbd : ∀ n : ℕ, ∀ x ∈ S, |F n x - g x| ≤ (C / (1 - r)) * r ^ n := by
    intro n x hx
    have hlim : Tendsto (fun m => |F m x - F n x|) atTop (𝓝 |g x - F n x|) :=
      ((hpt x hx).sub tendsto_const_nhds).abs
    rw [abs_sub_comm]
    exact le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨n, fun m hm => hdiff n m hm x hx⟩)
  refine ⟨g, ?_, hbd⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htend : Tendsto (fun n => (C / (1 - r)) * r ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (C / (1 - r))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn x hx => ?_⟩
  have hNn : (C / (1 - r)) * r ^ n < ε := by
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  rw [Real.dist_eq, abs_sub_comm]
  exact (hbd n x hx).trans_lt hNn

/-- Uniform convergence on `uIcc a b` swaps with `intervalIntegral`. -/
lemma tendsto_intervalIntegral_of_tendstoUniformlyOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : ℕ → ℝ → E} {g : ℝ → E} {a b : ℝ}
    (hF : ∀ n, IntervalIntegrable (F n) volume a b) (hg : IntervalIntegrable g volume a b)
    (hunif : TendstoUniformlyOn F g atTop (uIcc a b)) :
    Tendsto (fun n => ∫ s in a..b, F n s) atTop (𝓝 (∫ s in a..b, g s)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlen : 0 ≤ |b - a| := abs_nonneg _
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hunif (ε / (|b - a| + 1)) (by positivity))
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hF n) hg]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := ε / (|b - a| + 1)) (fun s hs => by
      have h1 := hN n hn s (uIoc_subset_uIcc hs)
      rw [dist_comm, dist_eq_norm] at h1
      exact h1.le)
  calc ‖∫ s in a..b, (F n s - g s)‖
      ≤ ε / (|b - a| + 1) * |b - a| := hle
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [hlen, hε]

/-- 1D uniform derivative limit: if `f_n → f` pointwise on `ℝ`, `f_n` has
continuous derivative `f'_n` converging uniformly to continuous `g` on `ℝ`, then `HasDerivAt f (g x) x`. -/
lemma hasDerivAt_of_tendstoUniformly_real {f_seq f'_seq : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hf_pt : ∀ x, Tendsto (fun n => f_seq n x) atTop (𝓝 (f x)))
    (hderiv : ∀ n x, HasDerivAt (f_seq n) (f'_seq n x) x)
    (hf'_cont : ∀ n, Continuous (f'_seq n))
    (hg_cont : Continuous g)
    (hg_unif : TendstoUniformly f'_seq g atTop) (x : ℝ) :
    HasDerivAt f (g x) x := by
  have hint_eq : ∀ y : ℝ, f y - f x = ∫ s in x..y, g s := by
    intro y
    have hftc : ∀ n : ℕ, f_seq n y - f_seq n x = ∫ s in x..y, f'_seq n s := fun n =>
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv n s)
        ((hf'_cont n).intervalIntegrable x y)).symm
    have hlhs : Tendsto (fun n => f_seq n y - f_seq n x) atTop (𝓝 (f y - f x)) :=
      (hf_pt y).sub (hf_pt x)
    have hrhs : Tendsto (fun n => ∫ s in x..y, f'_seq n s) atTop (𝓝 (∫ s in x..y, g s)) :=
      tendsto_intervalIntegral_of_tendstoUniformlyOn
        (fun n => (hf'_cont n).intervalIntegrable x y)
        (hg_cont.intervalIntegrable x y)
        hg_unif.tendstoUniformlyOn
    simp_rw [hftc] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  have h1 := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable x x)
    (hg_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hg_cont.continuousAt
  have h2 : f = fun y => (∫ s in x..y, g s) + f x := by
    funext y; linarith only [hint_eq y]
  rw [h2]
  simpa using h1.add_const (f x)

/-- Continuous partial derivatives on `ℝ × ℝ` of class `C^k` imply `ContDiff ℝ (k + 1)`. -/
private lemma contDiff_succ_of_partials_plane {k : ℕ} {f fx fy : ℝ × ℝ → ℝ}
    (hfx : ContDiff ℝ k fx) (hfy : ContDiff ℝ k fy)
    (hdx : ∀ x y : ℝ, HasDerivAt (fun r => f (r, y)) (fx (x, y)) x)
    (hdy : ∀ x y : ℝ, HasDerivAt (fun r => f (x, r)) (fy (x, y)) y) :
    ContDiff ℝ (k + 1 : ℕ) f := by
  let L : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p =>
    fx p • ContinuousLinearMap.fst ℝ ℝ ℝ + fy p • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL : ContDiff ℝ k L := (hfx.smul contDiff_const).add (hfy.smul contDiff_const)
  have hfd : ∀ p₀ : ℝ × ℝ, HasFDerivAt f (L p₀) p₀ := by
    rintro ⟨x₀, y₀⟩
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hε2 : 0 < ε / 2 := by positivity
    obtain ⟨δx, hδx, hBx⟩ := Metric.mem_nhds_iff.mp
      (hfx.continuous.continuousAt.eventually (Metric.ball_mem_nhds _ hε2))
    obtain ⟨δy, hδy, hBy⟩ := Metric.mem_nhds_iff.mp
      (hfy.continuous.continuousAt.eventually (Metric.ball_mem_nhds _ hε2))
    set δ := min δx δy
    have hδ : 0 < δ := lt_min hδx hδy
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (x₀, y₀) hδ) ?_
    rintro ⟨x, y⟩ hp_ball
    have hdist : ‖((x, y) : ℝ × ℝ) - (x₀, y₀)‖ < δ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hp_ball
    have hdx_n : |x - x₀| ≤ ‖((x, y) : ℝ × ℝ) - (x₀, y₀)‖ :=
      norm_fst_le (((x, y) : ℝ × ℝ) - (x₀, y₀))
    have hdy_n : |y - y₀| ≤ ‖((x, y) : ℝ × ℝ) - (x₀, y₀)‖ :=
      norm_snd_le (((x, y) : ℝ × ℝ) - (x₀, y₀))
    have h1 : |f (x, y) - f (x₀, y) - fx (x₀, y₀) * (x - x₀)| ≤ (ε / 2) * |x - x₀| := by
      let φ : ℝ → ℝ := fun r => f (r, y) - fx (x₀, y₀) * r
      have heq : f (x, y) - f (x₀, y) - fx (x₀, y₀) * (x - x₀) = φ x - φ x₀ := by dsimp [φ]; ring
      rw [heq, ← Real.norm_eq_abs]
      have key := (convex_Icc (min x₀ x) (max x₀ x)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := φ) (f' := fun r => fx (r, y) - fx (x₀, y₀))
        (fun r _ => ((hdx r y).sub (((hasDerivAt_id r).const_mul (fx (x₀, y₀))).congr_deriv
          (by ring))).hasDerivWithinAt)
        (fun r hr => by
          rw [Real.norm_eq_abs]
          have hr_in : (r, y) ∈ ball (x₀, y₀) δx := by
            rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def]
            have hr1 : |r - x₀| ≤ |x - x₀| := by
              rw [abs_le]
              rcases le_total x₀ x with hle | hle
              · rw [min_eq_left hle, max_eq_right hle] at hr
                rw [abs_of_nonneg (sub_nonneg.mpr hle)]
                exact ⟨by linarith [hr.1, hle], by linarith [hr.2]⟩
              · rw [min_eq_right hle, max_eq_left hle] at hr
                rw [abs_of_nonpos (sub_nonpos.mpr hle)]
                exact ⟨by linarith [hr.1], by linarith [hr.2, hle]⟩
            exact max_lt (lt_of_le_of_lt (hr1.trans hdx_n) (lt_of_lt_of_le hdist (min_le_left _ _)))
              (lt_of_le_of_lt hdy_n (lt_of_lt_of_le hdist (min_le_left _ _)))
          exact (by simpa [Metric.mem_ball, Real.dist_eq] using hBx hr_in :
            |fx (r, y) - fx (x₀, y₀)| < ε / 2).le)
        ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
      simpa [Real.norm_eq_abs] using key
    have h2 : |f (x₀, y) - f (x₀, y₀) - fy (x₀, y₀) * (y - y₀)| ≤ (ε / 2) * |y - y₀| := by
      let ψ : ℝ → ℝ := fun r => f (x₀, r) - fy (x₀, y₀) * r
      have heq : f (x₀, y) - f (x₀, y₀) - fy (x₀, y₀) * (y - y₀) = ψ y - ψ y₀ := by dsimp [ψ]; ring
      rw [heq, ← Real.norm_eq_abs]
      have key := (convex_Icc (min y₀ y) (max y₀ y)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := ψ) (f' := fun r => fy (x₀, r) - fy (x₀, y₀))
        (fun r _ => ((hdy x₀ r).sub (((hasDerivAt_id r).const_mul (fy (x₀, y₀))).congr_deriv
          (by ring))).hasDerivWithinAt)
        (fun r hr => by
          rw [Real.norm_eq_abs]
          have hr_in : (x₀, r) ∈ ball (x₀, y₀) δy := by
            rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def]
            have hr1 : |r - y₀| ≤ |y - y₀| := by
              rw [abs_le]
              rcases le_total y₀ y with hle | hle
              · rw [min_eq_left hle, max_eq_right hle] at hr
                rw [abs_of_nonneg (sub_nonneg.mpr hle)]
                exact ⟨by linarith [hr.1, hle], by linarith [hr.2]⟩
              · rw [min_eq_right hle, max_eq_left hle] at hr
                rw [abs_of_nonpos (sub_nonpos.mpr hle)]
                exact ⟨by linarith [hr.1], by linarith [hr.2, hle]⟩
            simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
            exact max_lt hδy (lt_of_le_of_lt (hr1.trans hdy_n)
              (lt_of_lt_of_le hdist (min_le_right _ _)))
          exact (by simpa [Metric.mem_ball, Real.dist_eq] using hBy hr_in :
            |fy (x₀, r) - fy (x₀, y₀)| < ε / 2).le)
        ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
      simpa [Real.norm_eq_abs] using key
    have hsplit : f (x, y) - f (x₀, y₀) - L (x₀, y₀) ((x, y) - (x₀, y₀)) =
        (f (x, y) - f (x₀, y) - fx (x₀, y₀) * (x - x₀)) +
        (f (x₀, y) - f (x₀, y₀) - fy (x₀, y₀) * (y - y₀)) := by
      simp [L]; ring
    rw [Real.norm_eq_abs, hsplit]
    calc |(f (x, y) - f (x₀, y) - fx (x₀, y₀) * (x - x₀)) +
            (f (x₀, y) - f (x₀, y₀) - fy (x₀, y₀) * (y - y₀))|
        ≤ (ε / 2) * |x - x₀| + (ε / 2) * |y - y₀| := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ (ε / 2) * ‖((x, y) : ℝ × ℝ) - (x₀, y₀)‖ + (ε / 2) * ‖((x, y) : ℝ × ℝ) - (x₀, y₀)‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hdx_n hε2.le)
            (mul_le_mul_of_nonneg_left hdy_n hε2.le)
      _ = ε * ‖((x, y) : ℝ × ℝ) - (x₀, y₀)‖ := by ring
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
  refine ⟨fun p => (hfd p).differentiableAt, ?_, ?_⟩
  · simp
  · have heq : fderiv ℝ f = L := funext fun p => (hfd p).fderiv
    rw [heq]; exact hL

/-- If smooth periodic `f_n` satisfy `pdw w f_n → g w` uniformly on `ℝ × ℝ` for every word `w`,
then `g []` is `ContDiff ℝ ∞`, `Periodic2 (g [])`, and `pdw w (g []) = g w` for all `w`. -/
lemma smooth_and_pdw_eq_of_tendstoUniformly {f_seq : ℕ → ℝ × ℝ → ℝ}
    {g : List Bool → ℝ × ℝ → ℝ} (hf : ∀ n, SP (f_seq n))
    (hunif : ∀ w : List Bool, TendstoUniformly (fun n => pdw w (f_seq n)) (g w) atTop) :
    ContDiff ℝ ∞ (g []) ∧ Periodic2 (g []) ∧ ∀ w : List Bool, pdw w (g []) = g w := by
  have hg_cont : ∀ w : List Bool, Continuous (g w) := fun w =>
    (hunif w).continuous (Filter.Eventually.of_forall fun n => ((hf n).pdw w).continuous).frequently
  have hdx : ∀ w : List Bool, ∀ x y : ℝ,
      HasDerivAt (fun r => g w (r, y)) (g (true :: w) (x, y)) x := by
    intro w x y
    refine hasDerivAt_of_tendstoUniformly_real
      (f_seq := fun n r => pdw w (f_seq n) (r, y))
      (f'_seq := fun n r => pdw (true :: w) (f_seq n) (r, y))
      (fun r => (hunif w).tendsto_at (r, y))
      (fun n r => ((hf n).pdw w).hasDerivAt_fst r y)
      (fun n => ((hf n).pdw (true :: w)).continuous.comp (continuous_id.prodMk continuous_const))
      ((hg_cont (true :: w)).comp (continuous_id.prodMk continuous_const)) ?_ x
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp (hunif (true :: w)) ε hε] with n hn r using
      hn (r, y)
  have hdy : ∀ w : List Bool, ∀ x y : ℝ,
      HasDerivAt (fun r => g w (x, r)) (g (false :: w) (x, y)) y := by
    intro w x y
    refine hasDerivAt_of_tendstoUniformly_real
      (f_seq := fun n r => pdw w (f_seq n) (x, r))
      (f'_seq := fun n r => pdw (false :: w) (f_seq n) (x, r))
      (fun r => (hunif w).tendsto_at (x, r))
      (fun n r => ((hf n).pdw w).hasDerivAt_snd x r)
      (fun n => ((hf n).pdw (false :: w)).continuous.comp (continuous_const.prodMk continuous_id))
      ((hg_cont (false :: w)).comp (continuous_const.prodMk continuous_id)) ?_ y
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp (hunif (false :: w)) ε hε] with n hn r using
      hn (x, r)
  have hcd : ∀ k : ℕ, ∀ w : List Bool, ContDiff ℝ k (g w) := by
    intro k
    induction k with
    | zero => intro w; exact contDiff_zero.mpr (hg_cont w)
    | succ k ih =>
      intro w
      exact contDiff_succ_of_partials_plane (ih (true :: w)) (ih (false :: w)) (hdx w) (hdy w)
  have hsm : ∀ w : List Bool, ContDiff ℝ ∞ (g w) := fun w =>
    contDiff_infty.mpr fun k => hcd k w
  have hpd_eq : ∀ w : List Bool, pd true (g w) = g (true :: w) ∧ pd false (g w) = g (false :: w) := by
    intro w
    constructor
    · funext ⟨x, y⟩
      have hd1 : HasDerivAt (fun r => g w (r, y)) (pd true (g w) (x, y)) x := by
        have h1 := ((hsm w).differentiable (by simp) (x, y)).hasFDerivAt
        exact h1.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
      exact hd1.unique (hdx w x y)
    · funext ⟨x, y⟩
      have hd1 : HasDerivAt (fun r => g w (x, r)) (pd false (g w) (x, y)) y := by
        have h1 := ((hsm w).differentiable (by simp) (x, y)).hasFDerivAt
        exact h1.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
      exact hd1.unique (hdy w x y)
  have hpdw : ∀ w : List Bool, pdw w (g []) = g w := by
    intro w
    induction w with
    | nil => rfl
    | cons b w ih =>
      rw [pdw_cons, ih]
      cases b
      · exact (hpd_eq w).2
      · exact (hpd_eq w).1
  have hper : Periodic2 (g []) := by
    intro x y
    constructor
    · have h1 := (hunif []).tendsto_at (x + 2 * π, y)
      have h2 := (hunif []).tendsto_at (x, y)
      have heq : (fun n => pdw [] (f_seq n) (x + 2 * π, y)) = fun n => pdw [] (f_seq n) (x, y) :=
        funext fun n => ((hf n).per x y).1
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
    · have h1 := (hunif []).tendsto_at (x, y + 2 * π)
      have h2 := (hunif []).tendsto_at (x, y)
      have heq : (fun n => pdw [] (f_seq n) (x, y + 2 * π)) = fun n => pdw [] (f_seq n) (x, y) :=
        funext fun n => ((hf n).per x y).2
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
  exact ⟨hsm [], hper, hpdw⟩

/-! ### Part 3: Uniform Limit of `fourierCoeff` & `IsSQGVelocity` -/

/-- Uniform convergence on `ℝ × ℝ` of real functions implies convergence of `fourierCoeff`. -/
lemma tendsto_fourierCoeff_of_tendstoUniformly {f_seq : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hc : ∀ n, Continuous (f_seq n)) (hunif : TendstoUniformly f_seq f atTop) (k : ℤ × ℤ) :
    Tendsto (fun n => fourierCoeff (fun z => (f_seq n z : ℂ)) k) atTop
      (𝓝 (fourierCoeff (fun z => (f z : ℂ)) k)) := by
  have hfc : Continuous f := hunif.continuous (Filter.Eventually.of_forall hc).frequently
  have hinner : TendstoUniformlyOn
      (fun n (x : ℝ) => ∫ y in (0 : ℝ)..(2 * π),
        Complex.exp (-Complex.I * ((k.1 : ℂ) * (x : ℂ) + (k.2 : ℂ) * (y : ℂ))) * (f_seq n (x, y) : ℂ))
      (fun (x : ℝ) => ∫ y in (0 : ℝ)..(2 * π),
        Complex.exp (-Complex.I * ((k.1 : ℂ) * (x : ℂ) + (k.2 : ℂ) * (y : ℂ))) * (f (x, y) : ℂ))
      atTop (uIcc (0 : ℝ) (2 * π)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hπ : 0 < 2 * π := Real.two_pi_pos
    rw [Metric.tendstoUniformly_iff] at hunif
    filter_upwards [hunif (ε / (2 * π + 1)) (by positivity)] with n hn x _
    rw [dist_eq_norm, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun y : ℝ =>
          Complex.exp (-Complex.I * ((k.1 : ℂ) * (x : ℂ) + (k.2 : ℂ) * (y : ℂ))) *
            (f (x, y) : ℂ)).intervalIntegrable _ _)
      ((by have := hc n; fun_prop : Continuous fun y : ℝ =>
          Complex.exp (-Complex.I * ((k.1 : ℂ) * (x : ℂ) + (k.2 : ℂ) * (y : ℂ))) *
            (f_seq n (x, y) : ℂ)).intervalIntegrable _ _)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π)
      (f := fun y : ℝ =>
        Complex.exp (-Complex.I * ((k.1 : ℂ) * (x : ℂ) + (k.2 : ℂ) * (y : ℂ))) * (f (x, y) : ℂ) -
        Complex.exp (-Complex.I * ((k.1 : ℂ) * (x : ℂ) + (k.2 : ℂ) * (y : ℂ))) *
          (f_seq n (x, y) : ℂ))
      (C := ε / (2 * π + 1)) (fun y _ => by
        rw [← mul_sub, norm_mul]
        have hexp : ‖Complex.exp (-Complex.I * ((k.1 : ℂ) * (x : ℂ) + (k.2 : ℂ) * (y : ℂ)))‖ = 1 := by
          have heq : -Complex.I * ((k.1 : ℂ) * (x : ℂ) + (k.2 : ℂ) * (y : ℂ)) =
              ((-(k.1 * x + k.2 * y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [heq, Complex.norm_exp_ofReal_mul_I]
        rw [hexp, one_mul, ← Complex.ofReal_sub, Complex.norm_real]
        exact (by simpa [Real.dist_eq] using hn (x, y) : |f (x, y) - f_seq n (x, y)| < ε / (2 * π + 1)).le)
    have hsub : |2 * π - 0| = 2 * π := by rw [sub_zero, abs_of_pos hπ]
    rw [hsub] at hle
    calc _ ≤ ε / (2 * π + 1) * (2 * π) := hle
      _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [hπ, hε]
  have houter := tendsto_intervalIntegral_of_tendstoUniformlyOn
    (fun n => (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y : ℝ =>
        Complex.exp (-Complex.I * ((k.1 : ℂ) * (x : ℂ) + (k.2 : ℂ) * (y : ℂ))) *
          (f_seq n (x, y) : ℂ))
      (by have := hc n; unfold Function.uncurry; fun_prop) 0 (2 * π)).intervalIntegrable _ _)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y : ℝ =>
        Complex.exp (-Complex.I * ((k.1 : ℂ) * (x : ℂ) + (k.2 : ℂ) * (y : ℂ))) *
          (f (x, y) : ℂ))
      (by unfold Function.uncurry; fun_prop) 0 (2 * π)).intervalIntegrable _ _)
    hinner
  exact houter.const_mul _

/-- Uniform limits preserve `IsSQGVelocity`. -/
lemma isSQGVelocity_of_tendstoUniformly {θ_seq : ℕ → ℝ × ℝ → ℝ} {u_seq : ℕ → ℝ × ℝ → ℝ × ℝ}
    {θ : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ}
    (hθc : ∀ n, Continuous (θ_seq n)) (hvel : ∀ n, IsSQGVelocity (θ_seq n) (u_seq n))
    (hθu : TendstoUniformly θ_seq θ atTop)
    (hu1 : TendstoUniformly (fun n z => (u_seq n z).1) (fun z => (u z).1) atTop)
    (hu2 : TendstoUniformly (fun n z => (u_seq n z).2) (fun z => (u z).2) atTop) :
    IsSQGVelocity θ u := by
  have hu1c : Continuous (fun z => (u z).1) :=
    hu1.continuous (Filter.Eventually.of_forall fun n => continuous_fst.comp (hvel n).1).frequently
  have hu2c : Continuous (fun z => (u z).2) :=
    hu2.continuous (Filter.Eventually.of_forall fun n => continuous_snd.comp (hvel n).1).frequently
  have huc : Continuous u := hu1c.prodMk hu2c
  have huper : Periodic2 u := by
    intro x y
    have hpt : ∀ z, Tendsto (fun n => u_seq n z) atTop (𝓝 (u z)) := fun z => by
      have := (hu1.tendsto_at z).prodMk_nhds (hu2.tendsto_at z)
      simpa using this
    constructor
    · have h1 := hpt (x + 2 * π, y)
      have h2 := hpt (x, y)
      have heq : (fun n => u_seq n (x + 2 * π, y)) = fun n => u_seq n (x, y) :=
        funext fun n => ((hvel n).2.1 x y).1
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
    · have h1 := hpt (x, y + 2 * π)
      have h2 := hpt (x, y)
      have heq : (fun n => u_seq n (x, y + 2 * π)) = fun n => u_seq n (x, y) :=
        funext fun n => ((hvel n).2.1 x y).2
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
  have hfcθ := tendsto_fourierCoeff_of_tendstoUniformly hθc hθu
  have hfcu1 := tendsto_fourierCoeff_of_tendstoUniformly
    (f_seq := fun n z => (u_seq n z).1) (fun n => continuous_fst.comp (hvel n).1) hu1
  have hfcu2 := tendsto_fourierCoeff_of_tendstoUniformly
    (f_seq := fun n z => (u_seq n z).2) (fun n => continuous_snd.comp (hvel n).1) hu2
  refine ⟨huc, huper, ?_, ?_, fun k hk => ⟨?_, ?_⟩⟩
  · have h1 := hfcu1 0
    have heq : (fun n => fourierCoeff (fun z => ((u_seq n z).1 : ℂ)) 0) = fun _ => 0 :=
      funext fun n => (hvel n).2.2.1
    rw [heq] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  · have h1 := hfcu2 0
    have heq : (fun n => fourierCoeff (fun z => ((u_seq n z).2 : ℂ)) 0) = fun _ => 0 :=
      funext fun n => (hvel n).2.2.2.1
    rw [heq] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  · have h1 := hfcu1 k
    have heq : (fun n => fourierCoeff (fun z => ((u_seq n z).1 : ℂ)) k) =
        fun n => Complex.I * (-(k.2 : ℂ)) / (√((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) : ℝ) *
          fourierCoeff (fun z => (θ_seq n z : ℂ)) k :=
      funext fun n => ((hvel n).2.2.2.2 k hk).1
    rw [heq] at h1
    exact tendsto_nhds_unique h1 ((hfcθ k).const_mul _)
  · have h1 := hfcu2 k
    have heq : (fun n => fourierCoeff (fun z => ((u_seq n z).2 : ℂ)) k) =
        fun n => Complex.I * (k.1 : ℂ) / (√((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) : ℝ) *
          fourierCoeff (fun z => (θ_seq n z : ℂ)) k :=
      funext fun n => ((hvel n).2.2.2.2 k hk).2
    rw [heq] at h1
    exact tendsto_nhds_unique h1 ((hfcθ k).const_mul _)

/-! ### Part 4: Quantitative Local Existence & `CMT_local_existence_proved` -/

/-- **Quantitative local smooth existence** (`sqg.tex` §5.1, CMT): for any smooth `2π`-periodic
initial datum `θ₀` and any `0 < T ≤ existTime (Hs 5 θ₀)`, there exists a smooth solution
`SmoothSolutionOn θ₀ T θ u` on `[0, T]`. -/
theorem local_existence_Hs5 {θ₀ : ℝ × ℝ → ℝ} (hθ₀ : SP θ₀) {T : ℝ}
    (hT : 0 < T) (hTle : T ≤ existTime (Hs 5 θ₀)) :
    ∃ (θ : ℝ → ℝ × ℝ → ℝ) (u : ℝ → ℝ × ℝ → ℝ × ℝ), SmoothSolutionOn θ₀ T θ u := by
  let seq := picardSeq hθ₀ hT.le
  have hHs_all := picardSeq_Hs_bound hθ₀ hT hTle
  obtain ⟨D₀, hD₀_nn, hL2⟩ := picardSeq_L2_contraction hθ₀ hT hTle
  -- Geometric contraction factor `r = √(√(1/3)) < 1`
  set r : ℝ := √(√(1 / 3 : ℝ)) with hrdef
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 := by
    have h1 : √(1 / 3 : ℝ) < 1 := by
      rw [Real.sqrt_lt' one_pos]; norm_num
    rw [hrdef, Real.sqrt_lt' one_pos]; linarith
  have hsqrt_pow : ∀ {x : ℝ}, 0 ≤ x → ∀ n : ℕ, √(x ^ n) = (√x) ^ n := by
    intro x hx n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih]
  have hsqrt4_pow : ∀ n : ℕ, √(√(D₀ * (1 / 3 : ℝ) ^ n)) = √(√D₀) * r ^ n := by
    intro n
    rw [Real.sqrt_mul hD₀_nn, Real.sqrt_mul (Real.sqrt_nonneg D₀),
      hsqrt_pow (by norm_num : (0 : ℝ) ≤ 1 / 3), hsqrt_pow (Real.sqrt_nonneg _)]
  -- Step 1: Geometric uniform convergence of `∂^w θ⁽ⁿ⁾`, `∂^w u⁽ⁿ⁾₁`, `∂^w u⁽ⁿ⁾₂` on `Icc 0 T ×ˢ univ`
  have hdiff_θ_bound : ∀ w : List Bool, ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, ∀ p ∈ Icc 0 T ×ˢ (univ : Set (ℝ × ℝ)),
        |pdw w ((seq (n + 1)).θ p.1) p.2 - pdw w ((seq n).θ p.1) p.2| ≤ C * r ^ n := by
    intro w
    obtain ⟨M, hM_nn, hM⟩ := hHs_all (2 * (w.length + 2))
    refine ⟨√(sobC * ((words (w.length + 2)).card : ℝ)) * √(√(4 * M)) * √(√D₀),
      by have := sobC_nonneg; positivity, fun n p hp => ?_⟩
    have hsp_diff : SP (fun z => (seq (n + 1)).θ p.1 z - (seq n).θ p.1 z) :=
      ((seq (n + 1)).sp hp.1).sub ((seq n).sp hp.1)
    have hpd_sub : pdw w (fun z => (seq (n + 1)).θ p.1 z - (seq n).θ p.1 z) p.2 =
        pdw w ((seq (n + 1)).θ p.1) p.2 - pdw w ((seq n).θ p.1) p.2 :=
      congrFun (pdw_sub ((seq (n + 1)).sp hp.1) ((seq n).sp hp.1) w) p.2
    rw [← hpd_sub]
    have hint := abs_pdw_le_interp hsp_diff w p.2
    have hHs_diff : Hs (2 * (w.length + 2)) (fun z => (seq (n + 1)).θ p.1 z - (seq n).θ p.1 z) ≤
        4 * M := by
      unfold Hs
      calc ∑ v ∈ words (2 * (w.length + 2)),
              N2 (pdw v (fun z => (seq (n + 1)).θ p.1 z - (seq n).θ p.1 z))
          ≤ ∑ v ∈ words (2 * (w.length + 2)),
              (2 * N2 (pdw v ((seq (n + 1)).θ p.1)) + 2 * N2 (pdw v ((seq n).θ p.1))) := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [pdw_sub ((seq (n + 1)).sp hp.1) ((seq n).sp hp.1) v]
            have hneg : (fun z => pdw v ((seq (n + 1)).θ p.1) z - pdw v ((seq n).θ p.1) z) =
                fun z => pdw v ((seq (n + 1)).θ p.1) z + (-pdw v ((seq n).θ p.1) z) := by
              funext z; ring
            rw [hneg]
            have hadd := N2_add_le (((seq (n + 1)).sp hp.1).pdw v).continuous
              (((seq n).sp hp.1).pdw v).neg.continuous
            have hnn2 : N2 (fun z => -pdw v ((seq n).θ p.1) z) = N2 (pdw v ((seq n).θ p.1)) := by
              unfold N2; simp
            linarith only [hadd, hnn2]
        _ = 2 * Hs (2 * (w.length + 2)) ((seq (n + 1)).θ p.1) +
              2 * Hs (2 * (w.length + 2)) ((seq n).θ p.1) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
        _ ≤ 4 * M := by linarith only [hM (n + 1) p.1 hp.1, hM n p.1 hp.1]
    have hN2_le := hL2 n p.1 hp.1
    calc |pdw w (fun z => (seq (n + 1)).θ p.1 z - (seq n).θ p.1 z) p.2|
        ≤ √(sobC * ((words (w.length + 2)).card : ℝ)) *
            √(√(Hs (2 * (w.length + 2)) (fun z => (seq (n + 1)).θ p.1 z - (seq n).θ p.1 z))) *
            √(√(N2 (fun z => (seq (n + 1)).θ p.1 z - (seq n).θ p.1 z))) := hint
      _ ≤ √(sobC * ((words (w.length + 2)).card : ℝ)) * √(√(4 * M)) *
            √(√(D₀ * (1 / 3 : ℝ) ^ n)) := by
          have h1 : √(√(Hs (2 * (w.length + 2))
              (fun z => (seq (n + 1)).θ p.1 z - (seq n).θ p.1 z))) ≤ √(√(4 * M)) :=
            Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hHs_diff)
          have h2 : √(√(N2 (fun z => (seq (n + 1)).θ p.1 z - (seq n).θ p.1 z))) ≤
              √(√(D₀ * (1 / 3 : ℝ) ^ n)) :=
            Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hN2_le)
          gcongr
      _ = √(sobC * ((words (w.length + 2)).card : ℝ)) * √(√(4 * M)) * √(√D₀) * r ^ n := by
          rw [hsqrt4_pow]; ring
  have hdiff_u_bound : ∀ (w : List Bool) (comp : Bool), ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, ∀ p ∈ Icc 0 T ×ˢ (univ : Set (ℝ × ℝ)),
        |pdw w (fun z => if comp then ((seq (n + 1)).u p.1 z).1 else ((seq (n + 1)).u p.1 z).2) p.2 -
          pdw w (fun z => if comp then ((seq n).u p.1 z).1 else ((seq n).u p.1 z).2) p.2| ≤
        C * r ^ n := by
    intro w comp
    obtain ⟨M, hM_nn, hM⟩ := hHs_all (2 * (w.length + 2))
    refine ⟨√(sobC * ((words (w.length + 2)).card : ℝ)) * √(√(4 * M)) * √(√D₀),
      by have := sobC_nonneg; positivity, fun n p hp => ?_⟩
    have hsp_diff : SP (fun z => (seq (n + 1)).θ p.1 z - (seq n).θ p.1 z) :=
      ((seq (n + 1)).sp hp.1).sub ((seq n).sp hp.1)
    have hv_diff : VelOf (fun z => (seq (n + 1)).θ p.1 z - (seq n).θ p.1 z)
        (fun z => ((seq (n + 1)).u p.1 z).1 - ((seq n).u p.1 z).1)
        (fun z => ((seq (n + 1)).u p.1 z).2 - ((seq n).u p.1 z).2) :=
      (((seq n).u_vel p.1 hp.1).sub ((seq (n + 1)).u_vel p.1 hp.1)
        ((seq n).sp hp.1).continuous ((seq (n + 1)).sp hp.1).continuous).velOf hsp_diff
    have hHs_diff : Hs (2 * (w.length + 2)) (fun z => (seq (n + 1)).θ p.1 z - (seq n).θ p.1 z) ≤
        4 * M := by
      unfold Hs
      calc ∑ v ∈ words (2 * (w.length + 2)),
              N2 (pdw v (fun z => (seq (n + 1)).θ p.1 z - (seq n).θ p.1 z))
          ≤ ∑ v ∈ words (2 * (w.length + 2)),
              (2 * N2 (pdw v ((seq (n + 1)).θ p.1)) + 2 * N2 (pdw v ((seq n).θ p.1))) := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [pdw_sub ((seq (n + 1)).sp hp.1) ((seq n).sp hp.1) v]
            have hneg : (fun z => pdw v ((seq (n + 1)).θ p.1) z - pdw v ((seq n).θ p.1) z) =
                fun z => pdw v ((seq (n + 1)).θ p.1) z + (-pdw v ((seq n).θ p.1) z) := by
              funext z; ring
            rw [hneg]
            have hadd := N2_add_le (((seq (n + 1)).sp hp.1).pdw v).continuous
              (((seq n).sp hp.1).pdw v).neg.continuous
            have hnn2 : N2 (fun z => -pdw v ((seq n).θ p.1) z) = N2 (pdw v ((seq n).θ p.1)) := by
              unfold N2; simp
            linarith only [hadd, hnn2]
        _ = 2 * Hs (2 * (w.length + 2)) ((seq (n + 1)).θ p.1) +
              2 * Hs (2 * (w.length + 2)) ((seq n).θ p.1) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
        _ ≤ 4 * M := by linarith only [hM (n + 1) p.1 hp.1, hM n p.1 hp.1]
    have hN2_le := hL2 n p.1 hp.1
    cases comp
    · simp only [Bool.false_eq_true, ite_false]
      have hpd_sub : pdw w (fun z => ((seq (n + 1)).u p.1 z).2 - ((seq n).u p.1 z).2) p.2 =
          pdw w (fun z => ((seq (n + 1)).u p.1 z).2) p.2 -
            pdw w (fun z => ((seq n).u p.1 z).2) p.2 :=
        congrFun (pdw_sub ((seq (n + 1)).velOf hp.1).sp2 ((seq n).velOf hp.1).sp2 w) p.2
      rw [← hpd_sub]
      calc |pdw w (fun z => ((seq (n + 1)).u p.1 z).2 - ((seq n).u p.1 z).2) p.2|
          ≤ √(sobC * ((words (w.length + 2)).card : ℝ)) *
              √(√(Hs (2 * (w.length + 2)) (fun z => ((seq (n + 1)).u p.1 z).2 - ((seq n).u p.1 z).2))) *
              √(√(N2 (fun z => ((seq (n + 1)).u p.1 z).2 - ((seq n).u p.1 z).2))) :=
            abs_pdw_le_interp hv_diff.sp2 w p.2
        _ ≤ √(sobC * ((words (w.length + 2)).card : ℝ)) * √(√(4 * M)) *
              √(√(D₀ * (1 / 3 : ℝ) ^ n)) := by
            have h1 : √(√(Hs (2 * (w.length + 2))
                (fun z => ((seq (n + 1)).u p.1 z).2 - ((seq n).u p.1 z).2))) ≤ √(√(4 * M)) :=
              Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ((hv_diff.Hs_le2 _).trans hHs_diff))
            have h2 : √(√(N2 (fun z => ((seq (n + 1)).u p.1 z).2 - ((seq n).u p.1 z).2))) ≤
                √(√(D₀ * (1 / 3 : ℝ) ^ n)) :=
              Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ((hv_diff.bound2 []).trans hN2_le))
            gcongr
        _ = √(sobC * ((words (w.length + 2)).card : ℝ)) * √(√(4 * M)) * √(√D₀) * r ^ n := by
            rw [hsqrt4_pow]; ring
    · simp only [ite_true]
      have hpd_sub : pdw w (fun z => ((seq (n + 1)).u p.1 z).1 - ((seq n).u p.1 z).1) p.2 =
          pdw w (fun z => ((seq (n + 1)).u p.1 z).1) p.2 -
            pdw w (fun z => ((seq n).u p.1 z).1) p.2 :=
        congrFun (pdw_sub ((seq (n + 1)).velOf hp.1).sp1 ((seq n).velOf hp.1).sp1 w) p.2
      rw [← hpd_sub]
      calc |pdw w (fun z => ((seq (n + 1)).u p.1 z).1 - ((seq n).u p.1 z).1) p.2|
          ≤ √(sobC * ((words (w.length + 2)).card : ℝ)) *
              √(√(Hs (2 * (w.length + 2)) (fun z => ((seq (n + 1)).u p.1 z).1 - ((seq n).u p.1 z).1))) *
              √(√(N2 (fun z => ((seq (n + 1)).u p.1 z).1 - ((seq n).u p.1 z).1))) :=
            abs_pdw_le_interp hv_diff.sp1 w p.2
        _ ≤ √(sobC * ((words (w.length + 2)).card : ℝ)) * √(√(4 * M)) *
              √(√(D₀ * (1 / 3 : ℝ) ^ n)) := by
            have h1 : √(√(Hs (2 * (w.length + 2))
                (fun z => ((seq (n + 1)).u p.1 z).1 - ((seq n).u p.1 z).1))) ≤ √(√(4 * M)) :=
              Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ((hv_diff.Hs_le1 _).trans hHs_diff))
            have h2 : √(√(N2 (fun z => ((seq (n + 1)).u p.1 z).1 - ((seq n).u p.1 z).1))) ≤
                √(√(D₀ * (1 / 3 : ℝ) ^ n)) :=
              Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ((hv_diff.bound1 []).trans hN2_le))
            gcongr
        _ = √(sobC * ((words (w.length + 2)).card : ℝ)) * √(√(4 * M)) * √(√D₀) * r ^ n := by
            rw [hsqrt4_pow]; ring
  -- Extract uniform limits `gθ w`, `gu1 w`, `gu2 w` on `Icc 0 T ×ˢ univ`
  have hlim_θ : ∀ w : List Bool, ∃ g : ℝ × (ℝ × ℝ) → ℝ,
      TendstoUniformlyOn (fun n p => pdw w ((seq n).θ p.1) p.2) g atTop (Icc 0 T ×ˢ univ) := by
    intro w
    obtain ⟨C, hC, hstep⟩ := hdiff_θ_bound w
    obtain ⟨g, hg, _⟩ := exists_tendstoUniformlyOn_of_geom hC hr0 hr1 hstep
    exact ⟨g, hg⟩
  have hlim_u1 : ∀ w : List Bool, ∃ g : ℝ × (ℝ × ℝ) → ℝ,
      TendstoUniformlyOn (fun n p => pdw w (fun z => ((seq n).u p.1 z).1) p.2) g atTop
        (Icc 0 T ×ˢ univ) := by
    intro w
    obtain ⟨C, hC, hstep⟩ := hdiff_u_bound w true
    simp only [ite_true] at hstep
    obtain ⟨g, hg, _⟩ := exists_tendstoUniformlyOn_of_geom hC hr0 hr1 hstep
    exact ⟨g, hg⟩
  have hlim_u2 : ∀ w : List Bool, ∃ g : ℝ × (ℝ × ℝ) → ℝ,
      TendstoUniformlyOn (fun n p => pdw w (fun z => ((seq n).u p.1 z).2) p.2) g atTop
        (Icc 0 T ×ˢ univ) := by
    intro w
    obtain ⟨C, hC, hstep⟩ := hdiff_u_bound w false
    simp only [Bool.false_eq_true, ite_false] at hstep
    obtain ⟨g, hg, _⟩ := exists_tendstoUniformlyOn_of_geom hC hr0 hr1 hstep
    exact ⟨g, hg⟩
  choose gθ hgθ using hlim_θ
  choose gu1 hgu1 using hlim_u1
  choose gu2 hgu2 using hlim_u2
  let θ : ℝ → ℝ × ℝ → ℝ := fun t x => gθ [] (t, x)
  let u : ℝ → ℝ × ℝ → ℝ × ℝ := fun t x => (gu1 [] (t, x), gu2 [] (t, x))
  -- Step 2: Spatial smoothness, periodicity, `pdw w (θ t) = gθ w (t, ·)`, joint continuity
  have hslice_θ : ∀ t ∈ Icc 0 T,
      ContDiff ℝ ∞ (θ t) ∧ Periodic2 (θ t) ∧ ∀ w : List Bool, pdw w (θ t) = fun x => gθ w (t, x) := by
    intro t ht
    refine smooth_and_pdw_eq_of_tendstoUniformly (f_seq := fun n => (seq n).θ t)
      (g := fun w x => gθ w (t, x)) (fun n => (seq n).sp ht) (fun w => ?_)
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hw := Metric.tendstoUniformlyOn_iff.mp (hgθ w) ε hε
    filter_upwards [hw] with n hn x using hn (t, x) ⟨ht, mem_univ _⟩
  have hslice_u1 : ∀ t ∈ Icc 0 T,
      ∀ w : List Bool, pdw w (fun x => (u t x).1) = fun x => gu1 w (t, x) := by
    intro t ht
    refine (smooth_and_pdw_eq_of_tendstoUniformly (f_seq := fun n x => ((seq n).u t x).1)
      (g := fun w x => gu1 w (t, x)) (fun n => ((seq n).velOf ht).sp1) (fun w => ?_)).2.2
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hw := Metric.tendstoUniformlyOn_iff.mp (hgu1 w) ε hε
    filter_upwards [hw] with n hn x using hn (t, x) ⟨ht, mem_univ _⟩
  have hslice_u2 : ∀ t ∈ Icc 0 T,
      ∀ w : List Bool, pdw w (fun x => (u t x).2) = fun x => gu2 w (t, x) := by
    intro t ht
    refine (smooth_and_pdw_eq_of_tendstoUniformly (f_seq := fun n x => ((seq n).u t x).2)
      (g := fun w x => gu2 w (t, x)) (fun n => ((seq n).velOf ht).sp2) (fun w => ?_)).2.2
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hw := Metric.tendstoUniformlyOn_iff.mp (hgu2 w) ε hε
    filter_upwards [hw] with n hn x using hn (t, x) ⟨ht, mem_univ _⟩
  have hgθ_cont : ∀ w : List Bool, ContinuousOn (gθ w) (Icc 0 T ×ˢ univ) := fun w =>
    (hgθ w).continuousOn (Filter.Eventually.of_forall fun n =>
      ((seq n).fam.sliceD_fam (uniqueDiffOn_Icc hT) w).1.continuousOn).frequently
  have hgu1_cont : ∀ w : List Bool, ContinuousOn (gu1 w) (Icc 0 T ×ˢ univ) := fun w =>
    (hgu1 w).continuousOn (Filter.Eventually.of_forall fun n =>
      have hfam : Fam (Icc 0 T) (fun p => ((seq n).u p.1 p.2).1) :=
        ⟨contDiff_fst.comp_contDiffOn (seq n).u_sm, fun t ht => ((seq n).u_per ht).comp Prod.fst⟩
      (hfam.sliceD_fam (uniqueDiffOn_Icc hT) w).1.continuousOn).frequently
  have hgu2_cont : ∀ w : List Bool, ContinuousOn (gu2 w) (Icc 0 T ×ˢ univ) := fun w =>
    (hgu2 w).continuousOn (Filter.Eventually.of_forall fun n =>
      have hfam : Fam (Icc 0 T) (fun p => ((seq n).u p.1 p.2).2) :=
        ⟨contDiff_snd.comp_contDiffOn (seq n).u_sm, fun t ht => ((seq n).u_per ht).comp Prod.snd⟩
      (hfam.sliceD_fam (uniqueDiffOn_Icc hT) w).1.continuousOn).frequently
  have hθ_cont : ∀ w : List Bool,
      ContinuousOn (fun p : ℝ × (ℝ × ℝ) => pdw w (θ p.1) p.2) (Icc 0 T ×ˢ univ) := fun w =>
    (hgθ_cont w).congr fun p hp => congrFun ((hslice_θ p.1 hp.1).2.2 w) p.2
  -- Step 3: `IsSQGVelocity (θ t) (u t)` and initial value `θ 0 = θ₀`
  have hvel : ∀ t ∈ Icc 0 T, IsSQGVelocity (θ t) (u t) := by
    intro t ht
    refine isSQGVelocity_of_tendstoUniformly (fun n => ((seq n).sp ht).continuous)
      (fun n => (seq n).u_vel t ht) ?_ ?_ ?_
    · rw [Metric.tendstoUniformly_iff]; intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hgθ []) ε hε] with n hn x using
        hn (t, x) ⟨ht, mem_univ _⟩
    · rw [Metric.tendstoUniformly_iff]; intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hgu1 []) ε hε] with n hn x using
        hn (t, x) ⟨ht, mem_univ _⟩
    · rw [Metric.tendstoUniformly_iff]; intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hgu2 []) ε hε] with n hn x using
        hn (t, x) ⟨ht, mem_univ _⟩
  have hθ_init : θ 0 = θ₀ := by
    funext x
    have hpt := (hgθ []).tendsto_at (x := (0, x)) ⟨⟨le_rfl, hT.le⟩, mem_univ x⟩
    have heq : (fun n => pdw [] ((seq n).θ 0) x) = fun _ => θ₀ x :=
      funext fun n => congrFun (seq n).θ_init x
    rw [heq] at hpt
    exact tendsto_nhds_unique hpt tendsto_const_nhds
  -- Step 4: Differentiated PDE `∂ₜ (∂^w θ) = -∂^w(u · ∇θ)` on `(0, T)` via FTC limit!
  have heqn_pdw : ∀ w : List Bool, ∀ t ∈ Ioo 0 T, ∀ x : ℝ × ℝ,
      HasDerivAt (fun s => pdw w (θ s) x)
        (-pdw w (fun y => fderiv ℝ (θ t) y (u t y)) x) t := by
    intro w t ht x
    -- Define the finite Leibniz sum for `-pdw w (u_n · ∇θ_{n+1})` and `-pdw w (u · ∇θ)`
    let rhs_n : ℕ → ℝ → ℝ := fun n s =>
      -(((splits w).map fun q =>
          pdw q.1 (fun y => ((seq n).u s y).1) x * pdw (q.2 ++ [true]) ((seq (n + 1)).θ s) x).sum +
        ((splits w).map fun q =>
          pdw q.1 (fun y => ((seq n).u s y).2) x * pdw (q.2 ++ [false]) ((seq (n + 1)).θ s) x).sum)
    let rhs : ℝ → ℝ := fun s =>
      -(((splits w).map fun q =>
          gu1 q.1 (s, x) * gθ (q.2 ++ [true]) (s, x)).sum +
        ((splits w).map fun q =>
          gu2 q.1 (s, x) * gθ (q.2 ++ [false]) (s, x)).sum)
    have hrhs_eq : ∀ s ∈ Icc 0 T,
        rhs s = -pdw w (fun y => fderiv ℝ (θ s) y (u s y)) x := by
      intro s hs
      have hsp : SP (θ s) := ⟨(hslice_θ s hs).1, (hslice_θ s hs).2.1⟩
      have hv := (hvel s hs).velOf hsp
      have hadv : (fun y => fderiv ℝ (θ s) y (u s y)) =
          fun y => (u s y).1 * pd true (θ s) y + (u s y).2 * pd false (θ s) y := by
        funext y; rw [clm_apply_eq]; unfold pd; simp [dir]
      rw [hadv, pdw_add (hv.sp1.mul (hsp.pd true)) (hv.sp2.mul (hsp.pd false)),
        pdw_mul hv.sp1 (hsp.pd true), pdw_mul hv.sp2 (hsp.pd false)]
      dsimp only [rhs]
      congr 1; congr 1
      · congr 1; refine List.map_congr_left fun q _ => ?_
        rw [← congrFun (hslice_u1 s hs q.1) x, ← congrFun ((hslice_θ s hs).2.2 (q.2 ++ [true])) x,
          pdw_append]; rfl
      · congr 1; refine List.map_congr_left fun q _ => ?_
        rw [← congrFun (hslice_u2 s hs q.1) x, ← congrFun ((hslice_θ s hs).2.2 (q.2 ++ [false])) x,
          pdw_append]; rfl
    have hrhs_n_eq : ∀ n : ℕ, ∀ s ∈ Ioo 0 T,
        HasDerivAt (fun τ => pdw w ((seq (n + 1)).θ τ) x) (rhs_n n s) s := by
      intro n s hs
      have hsI : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
      have htr : IsTransported T (seq n).u θ₀ (seq (n + 1)).θ := picardSeq_transported hθ₀ hT.le n
      have hopen : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (seq (n + 1)).θ p.1 p.2)
          (Ioo 0 T ×ˢ univ) := (seq (n + 1)).θ_sm.mono (prod_mono Ioo_subset_Icc_self subset_rfl)
      obtain ⟨hφ, hφt⟩ := sliceD_time isOpen_Ioo w hopen
      have hd := hasDerivAt_time isOpen_Ioo hφ hs x
      have hDt : (fun y => Dt (fun p : ℝ × (ℝ × ℝ) => (seq (n + 1)).θ p.1 p.2) (s, y)) =
          fun y => -(((seq n).u s y).1 * pd true ((seq (n + 1)).θ s) y +
            ((seq n).u s y).2 * pd false ((seq (n + 1)).θ s) y) := by
        funext y
        have h1 := (hasDerivAt_time isOpen_Ioo hopen hs y).deriv
        have h2 := htr.eqn s hs y
        change deriv (fun τ => (seq (n + 1)).θ τ y) s =
          Dt (fun p : ℝ × (ℝ × ℝ) => (seq (n + 1)).θ p.1 p.2) (s, y) at h1
        rw [h1, clm_apply_eq] at h2
        unfold pd; simp only [dir_true, dir_false]; linarith
      have heq_val : Dt (sliceD w (fun p : ℝ × (ℝ × ℝ) => (seq (n + 1)).θ p.1 p.2)) (s, x) =
          rhs_n n s := by
        rw [hφt (s, x) ⟨hs, mem_univ _⟩]
        change pdw w (fun y => Dt (fun p : ℝ × (ℝ × ℝ) => (seq (n + 1)).θ p.1 p.2) (s, y)) x = _
        rw [hDt]
        have hvn := (seq n).velOf hsI
        have hfn := (seq (n + 1)).sp hsI
        rw [pdw_neg ((hvn.sp1.mul (hfn.pd true)).add (hvn.sp2.mul (hfn.pd false))),
          pdw_add (hvn.sp1.mul (hfn.pd true)) (hvn.sp2.mul (hfn.pd false)),
          pdw_mul hvn.sp1 (hfn.pd true), pdw_mul hvn.sp2 (hfn.pd false)]
        dsimp only [rhs_n]
        congr 1; congr 1
        · congr 1; refine List.map_congr_left fun q _ => ?_
          rw [pdw_append]; rfl
        · congr 1; refine List.map_congr_left fun q _ => ?_
          rw [pdw_append]; rfl
      rw [heq_val] at hd
      exact hd
    -- Uniform convergence of `rhs_n` to `rhs` on `Icc 0 T` (compact!)
    have hprod_unif : ∀ {A_seq B_seq : ℕ → ℝ → ℝ} {A B : ℝ → ℝ},
        ContinuousOn A (Icc 0 T) → ContinuousOn B (Icc 0 T) →
        TendstoUniformlyOn A_seq A atTop (Icc 0 T) →
        TendstoUniformlyOn B_seq B atTop (Icc 0 T) →
        TendstoUniformlyOn (fun n s => A_seq n s * B_seq n s) (fun s => A s * B s) atTop (Icc 0 T) := by
      intro A_seq B_seq A B hAc hBc hAu hBu
      obtain ⟨MA, hMA⟩ := isCompact_Icc.exists_bound_of_continuousOn hAc
      obtain ⟨MB, hMB⟩ := isCompact_Icc.exists_bound_of_continuousOn hBc
      have hMA0 : 0 ≤ max MA 0 := le_max_right _ _
      have hMB0 : 0 ≤ max MB 0 := le_max_right _ _
      rw [Metric.tendstoUniformlyOn_iff] at hAu hBu ⊢
      intro ε hε
      set δ := min 1 (ε / (2 * (max MA 0 + max MB 0 + 1)))
      have hδ : 0 < δ := lt_min one_pos (by positivity)
      filter_upwards [hAu δ hδ, hBu δ hδ] with n hAn hBn s hs
      have hA_le : |A s| ≤ max MA 0 := (hMA s hs).trans (le_max_left _ _)
      have hB_le : |B s| ≤ max MB 0 := (hMB s hs).trans (le_max_left _ _)
      have hdA : |A s - A_seq n s| < δ := by simpa [Real.dist_eq] using hAn s hs
      have hdB : |B s - B_seq n s| < δ := by simpa [Real.dist_eq] using hBn s hs
      have hAs_le : |A_seq n s| ≤ max MA 0 + 1 := by
        have h1 : |A_seq n s| ≤ |A s| + |A s - A_seq n s| := by
          have := abs_sub_le (A_seq n s) (A s) 0
          rw [sub_zero, sub_zero, abs_sub_comm (A_seq n s) (A s)] at this; linarith
        linarith [min_le_left (1 : ℝ) (ε / (2 * (max MA 0 + max MB 0 + 1)))]
      rw [Real.dist_eq]
      have hsplit : A s * B s - A_seq n s * B_seq n s =
          (A s - A_seq n s) * B s + A_seq n s * (B s - B_seq n s) := by ring
      rw [hsplit]
      have hδ_le : δ ≤ ε / (2 * (max MA 0 + max MB 0 + 1)) := min_le_right _ _
      calc |(A s - A_seq n s) * B s + A_seq n s * (B s - B_seq n s)|
          ≤ |A s - A_seq n s| * |B s| + |A_seq n s| * |B s - B_seq n s| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ δ * max MB 0 + (max MA 0 + 1) * δ :=
            add_le_add (mul_le_mul hdA.le hB_le (abs_nonneg _) hδ.le)
              (mul_le_mul hAs_le hdB.le (abs_nonneg _) (by linarith))
        _ = δ * (max MA 0 + max MB 0 + 1) := by ring
        _ ≤ (ε / (2 * (max MA 0 + max MB 0 + 1))) * (max MA 0 + max MB 0 + 1) :=
            mul_le_mul_of_nonneg_right hδ_le (by linarith)
        _ = ε / 2 := by
            have hpos : (max MA 0 + max MB 0 + 1) ≠ 0 := by linarith
            field_simp
        _ < ε := by linarith
    have hlist_unif : ∀ (l : List (List Bool × List Bool)) (b : Bool),
        TendstoUniformlyOn
          (fun n s => (l.map fun q =>
            (if b then pdw q.1 (fun y => ((seq n).u s y).1) x
              else pdw q.1 (fun y => ((seq n).u s y).2) x) *
            pdw (q.2 ++ [b]) ((seq (n + 1)).θ s) x).sum)
          (fun s => (l.map fun q =>
            (if b then gu1 q.1 (s, x) else gu2 q.1 (s, x)) * gθ (q.2 ++ [b]) (s, x)).sum)
          atTop (Icc 0 T) ∧
        ContinuousOn (fun s => (l.map fun q =>
          (if b then gu1 q.1 (s, x) else gu2 q.1 (s, x)) * gθ (q.2 ++ [b]) (s, x)).sum) (Icc 0 T) ∧
        ∀ n, ContinuousOn (fun s => (l.map fun q =>
          (if b then pdw q.1 (fun y => ((seq n).u s y).1) x
            else pdw q.1 (fun y => ((seq n).u s y).2) x) *
          pdw (q.2 ++ [b]) ((seq (n + 1)).θ s) x).sum) (Icc 0 T) := by
      intro l b
      induction l with
      | nil =>
        refine ⟨?_, continuousOn_const, fun _ => continuousOn_const⟩
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        exact Filter.Eventually.of_forall fun _ _ _ => by simpa using hε
      | cons q l ihl =>
        simp only [List.map_cons, List.sum_cons]
        have hθ_u : TendstoUniformlyOn (fun n s => pdw (q.2 ++ [b]) ((seq (n + 1)).θ s) x)
            (fun s => gθ (q.2 ++ [b]) (s, x)) atTop (Icc 0 T) := by
          rw [Metric.tendstoUniformlyOn_iff]
          intro ε hε
          have h1 := Metric.tendstoUniformlyOn_iff.mp (hgθ (q.2 ++ [b])) ε hε
          obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h1
          exact Filter.eventually_atTop.mpr ⟨N, fun n hn s hs => hN (n + 1) (by omega) (s, x) ⟨hs, mem_univ _⟩⟩
        have hθ_c : ContinuousOn (fun s => gθ (q.2 ++ [b]) (s, x)) (Icc 0 T) :=
          (hgθ_cont (q.2 ++ [b])).comp (continuous_id.prodMk continuous_const).continuousOn
            (fun s hs => ⟨hs, mem_univ _⟩)
        have hθ_nc : ∀ n, ContinuousOn (fun s => pdw (q.2 ++ [b]) ((seq (n + 1)).θ s) x) (Icc 0 T) :=
          fun n => ((seq (n + 1)).fam.sliceD_fam (uniqueDiffOn_Icc hT)
            (q.2 ++ [b])).1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun s hs => ⟨hs, mem_univ _⟩)
        have hu_all : TendstoUniformlyOn
            (fun n s => if b then pdw q.1 (fun y => ((seq n).u s y).1) x
              else pdw q.1 (fun y => ((seq n).u s y).2) x)
            (fun s => if b then gu1 q.1 (s, x) else gu2 q.1 (s, x)) atTop (Icc 0 T) ∧
          ContinuousOn (fun s => if b then gu1 q.1 (s, x) else gu2 q.1 (s, x)) (Icc 0 T) ∧
          ∀ n, ContinuousOn (fun s => if b then pdw q.1 (fun y => ((seq n).u s y).1) x
            else pdw q.1 (fun y => ((seq n).u s y).2) x) (Icc 0 T) := by
          cases b
          · simp only [Bool.false_eq_true, ite_false]
            refine ⟨?_, (hgu2_cont q.1).comp (continuous_id.prodMk continuous_const).continuousOn
              (fun s hs => ⟨hs, mem_univ _⟩), fun n => ?_⟩
            · rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
              filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hgu2 q.1) ε hε] with n hn s hs using
                hn (s, x) ⟨hs, mem_univ _⟩
            · have hfam : Fam (Icc 0 T) (fun p => ((seq n).u p.1 p.2).2) :=
                ⟨contDiff_snd.comp_contDiffOn (seq n).u_sm,
                  fun s hs => ((seq n).u_per hs).comp Prod.snd⟩
              exact (hfam.sliceD_fam (uniqueDiffOn_Icc hT) q.1).1.continuousOn.comp
                (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs, mem_univ _⟩)
          · simp only [ite_true]
            refine ⟨?_, (hgu1_cont q.1).comp (continuous_id.prodMk continuous_const).continuousOn
              (fun s hs => ⟨hs, mem_univ _⟩), fun n => ?_⟩
            · rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
              filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hgu1 q.1) ε hε] with n hn s hs using
                hn (s, x) ⟨hs, mem_univ _⟩
            · have hfam : Fam (Icc 0 T) (fun p => ((seq n).u p.1 p.2).1) :=
                ⟨contDiff_fst.comp_contDiffOn (seq n).u_sm,
                  fun s hs => ((seq n).u_per hs).comp Prod.fst⟩
              exact (hfam.sliceD_fam (uniqueDiffOn_Icc hT) q.1).1.continuousOn.comp
                (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs, mem_univ _⟩)
        have hhead := hprod_unif hu_all.2.1 hθ_c hu_all.1 hθ_u
        refine ⟨?_, (hu_all.2.1.mul hθ_c).add ihl.2.1, fun n => ((hu_all.2.2 n).mul (hθ_nc n)).add (ihl.2.2 n)⟩
        rw [Metric.tendstoUniformlyOn_iff] at hhead ihl ⊢
        intro ε hε
        filter_upwards [hhead (ε / 2) (by positivity), ihl.1 (ε / 2) (by positivity)] with n h1 h2 s hs
        have htri : ∀ a b c d : ℝ, |(a + b) - (c + d)| ≤ |a - c| + |b - d| := fun a b c d => by
          rw [show a + b - (c + d) = (a - c) + (b - d) by ring]; exact abs_add_le _ _
        have h1' := h1 s hs
        have h2' := h2 s hs
        rw [Real.dist_eq] at h1' h2' ⊢
        exact (htri _ _ _ _).trans_lt (by linarith)
    have hL1 := hlist_unif (splits w) true
    have hL2' := hlist_unif (splits w) false
    simp only [ite_true] at hL1
    simp only [Bool.false_eq_true, ite_false] at hL2'
    have hrhs_unif : TendstoUniformlyOn rhs_n rhs atTop (Icc 0 T) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hL1.1 (ε / 2) (by positivity),
        Metric.tendstoUniformlyOn_iff.mp hL2'.1 (ε / 2) (by positivity)] with n h1 h2 s hs
      have htri : ∀ a b c d : ℝ, |-(a + b) - -(c + d)| ≤ |a - c| + |b - d| := fun a b c d => by
        rw [show -(a + b) - -(c + d) = -((a - c) + (b - d)) by ring, abs_neg]
        exact abs_add_le _ _
      have h1' := h1 s hs
      have h2' := h2 s hs
      rw [Real.dist_eq] at h1' h2' ⊢
      dsimp only [rhs, rhs_n]
      exact (htri _ _ _ _).trans_lt (by linarith)
    have hrhs_cont : ContinuousOn rhs (Icc 0 T) := (hL1.2.1.add hL2'.2.1).neg
    have hrhs_nc : ∀ n, ContinuousOn (rhs_n n) (Icc 0 T) := fun n => ((hL1.2.2 n).add (hL2'.2.2 n)).neg
    -- Pass FTC on `uIcc t y ⊆ Ioo 0 T` to the limit `n → ∞`
    have hint_eq : ∀ y ∈ Ioo 0 T, pdw w (θ y) x - pdw w (θ t) x = ∫ s in t..y, rhs s := by
      intro y hy
      have hsub : uIcc t y ⊆ Ioo 0 T := by
        intro s hs
        rw [mem_uIcc] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨lt_of_lt_of_le ht.1 h1, lt_of_le_of_lt h2 hy.2⟩
        · exact ⟨lt_of_lt_of_le hy.1 h1, lt_of_le_of_lt h2 ht.2⟩
      have hsub_Icc : uIcc t y ⊆ Icc 0 T := hsub.trans Ioo_subset_Icc_self
      have hftc : ∀ n : ℕ, pdw w ((seq (n + 1)).θ y) x - pdw w ((seq (n + 1)).θ t) x =
          ∫ s in t..y, rhs_n n s := fun n =>
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs => hrhs_n_eq n s (hsub hs))
          ((hrhs_nc n).mono hsub_Icc).intervalIntegrable).symm
      have hpt_y : Tendsto (fun n => pdw w ((seq (n + 1)).θ y) x) atTop (𝓝 (pdw w (θ y) x)) := by
        rw [congrFun ((hslice_θ y (Ioo_subset_Icc_self hy)).2.2 w) x]
        exact ((hgθ w).tendsto_at (x := (y, x)) ⟨Ioo_subset_Icc_self hy, mem_univ x⟩).comp
          (tendsto_add_atTop_nat 1)
      have hpt_t : Tendsto (fun n => pdw w ((seq (n + 1)).θ t) x) atTop (𝓝 (pdw w (θ t) x)) := by
        rw [congrFun ((hslice_θ t (Ioo_subset_Icc_self ht)).2.2 w) x]
        exact ((hgθ w).tendsto_at (x := (t, x)) ⟨Ioo_subset_Icc_self ht, mem_univ x⟩).comp
          (tendsto_add_atTop_nat 1)
      have hlhs := hpt_y.sub hpt_t
      simp_rw [hftc] at hlhs
      have hrhs_lim := tendsto_intervalIntegral_of_tendstoUniformlyOn
        (fun n => ((hrhs_nc n).mono hsub_Icc).intervalIntegrable)
        ((hrhs_cont.mono hsub_Icc).intervalIntegrable)
        (hrhs_unif.mono hsub_Icc)
      exact tendsto_nhds_unique hlhs hrhs_lim
    -- Differentiate `y ↦ ∫ s in t..y, rhs s` at `t ∈ Ioo 0 T`
    have hcontAt : ContinuousAt rhs t :=
      hrhs_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hder_int := intervalIntegral.integral_hasDerivAt_right
      ((hrhs_cont.mono (uIcc_subset_Icc ⟨ht.1.le, ht.2.le⟩ ⟨ht.1.le, ht.2.le⟩)).intervalIntegrable)
      ((hrhs_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      hcontAt
    have hev : (fun y => pdw w (θ y) x) =ᶠ[𝓝 t] fun y => (∫ s in t..y, rhs s) + pdw w (θ t) x := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
      linarith only [hint_eq y hy]
    have hres := (hder_int.add_const (pdw w (θ t) x)).congr_of_eventuallyEq hev
    rw [hrhs_eq t (Ioo_subset_Icc_self ht)] at hres
    exact hres
  -- Step 5: Apply `contDiffOn_of_eqn` to obtain joint `C^∞` smoothness on `[0, T] × ℝ²`!
  have hsmooth : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => θ p.1 p.2) (Icc 0 T ×ˢ univ) :=
    contDiffOn_of_eqn hT (fun t ht => (hslice_θ t ht).1) (fun t ht => (hslice_θ t ht).2.1)
      hθ_cont hvel heqn_pdw
  refine ⟨θ, u, hsmooth, fun t ht => (hslice_θ t ht).2.1, hθ_init, hvel, fun t ht x => ?_⟩
  have h1 := heqn_pdw [] t ht x
  simp only [pdw_nil] at h1
  rw [h1.deriv]; ring

/-- **Category B1a — Local smooth existence for 2D periodic SQG** (`sqg.tex` §5.1).
Matches `SQG.CMT_local_existence` definitionally (`rfl`). -/
theorem CMT_local_existence_proved {θ₀ : ℝ × ℝ → ℝ} (hsm : ContDiff ℝ ∞ θ₀)
    (hper : Periodic2 θ₀) :
    ∃ T : ℝ, 0 < T ∧ ∃ θ : ℝ → ℝ × ℝ → ℝ, IsSmoothSolution θ₀ T θ := by
  have hθ₀ : SP θ₀ := ⟨hsm, hper⟩
  set T : ℝ := existTime (Hs 5 θ₀)
  have hT : 0 < T := existTime_pos _
  obtain ⟨θ, u, hsol⟩ := local_existence_Hs5 hθ₀ hT le_rfl
  refine ⟨T, hT, θ, ?_, fun t ht => hsol.periodic t (Ico_subset_Icc_self ht), hsol.init,
    u, fun t ht => hsol.vel t (Ico_subset_Icc_self ht), hsol.eqn⟩
  exact hsol.smooth.mono (prod_mono Ico_subset_Icc_self subset_rfl)

end SQG.CMT
