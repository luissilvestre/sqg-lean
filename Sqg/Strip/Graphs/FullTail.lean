/-
Helper for `Sqg/Strip/Graphs.lean` (`variation_full`, Lemma `l:variation` for `k = none`):
uniform-in-parameter `O(1/d)` horizontal tail Cauchy bounds for `Tcut` and `∂_x Tcut` as `d → ∞`,
together with the general uniform-Cauchy-to-`TendstoUniformlyOn` lemma.
-/
import Sqg.Strip.Graphs.NearPot

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.FullTail

/-- If `|F d₁ p - F d₂ p| ≤ C * (1 / d₁ + 1 / d₂)` for all `d₁, d₂ ≥ d₀` and `p ∈ S`, then
`F d p` converges as `d → ∞` uniformly on `S` to `limUnder atTop (fun d => F d p)` with explicit
error bound `≤ C / d`. -/
lemma tendstoUniformlyOn_limUnder_of_cauchy_inv {α : Type*} {F : ℝ → α → ℝ} {S : Set α}
    {C d₀ : ℝ} (hC : 0 ≤ C) (hd₀ : 0 < d₀)
    (hcauchy : ∀ d₁ ≥ d₀, ∀ d₂ ≥ d₀, ∀ p ∈ S, |F d₁ p - F d₂ p| ≤ C * (1 / d₁ + 1 / d₂)) :
    let L : α → ℝ := fun p => limUnder atTop (fun d : ℝ => F d p)
    (∀ p ∈ S, Tendsto (fun d : ℝ => F d p) atTop (𝓝 (L p))) ∧
    (∀ d ≥ d₀, ∀ p ∈ S, |F d p - L p| ≤ C / d) ∧
    TendstoUniformlyOn F L atTop S := by
  intro L
  have hconv : ∀ p ∈ S, Tendsto (fun d : ℝ => F d p) atTop (𝓝 (L p)) := by
    intro p hp
    have hcp : Cauchy (Filter.map (fun d : ℝ => F d p) atTop) := by
      rw [Metric.cauchy_iff]
      refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
      let M : ℝ := max d₀ (4 * C / ε + 1)
      refine ⟨(fun d : ℝ => F d p) '' Ici M, Filter.image_mem_map (Ici_mem_atTop M), ?_⟩
      rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
      rw [mem_Ici] at hd₁ hd₂
      have hd₁0 : d₀ ≤ d₁ := le_trans (le_max_left _ _) hd₁
      have hd₂0 : d₀ ≤ d₂ := le_trans (le_max_left _ _) hd₂
      have hd₁pos : 0 < d₁ := lt_of_lt_of_le hd₀ hd₁0
      have hd₂pos : 0 < d₂ := lt_of_lt_of_le hd₀ hd₂0
      have h1 : C * (1 / d₁) < ε / 2 := by
        by_cases hC0 : C = 0
        · rw [hC0, zero_mul]; linarith
        · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
          have hbig : 4 * C / ε < d₁ := by
            have : 4 * C / ε + 1 ≤ M := le_max_right _ _
            linarith
          have h2C : 2 * C / ε < d₁ := by
            have : 4 * C / ε = 2 * (2 * C / ε) := by ring
            have : 0 < 2 * C / ε := by positivity
            linarith
          rw [mul_one_div, div_lt_iff₀ hd₁pos]
          have hmul := mul_lt_mul_of_pos_left h2C (show (0 : ℝ) < ε / 2 by linarith)
          have hsimp : ε / 2 * (2 * C / ε) = C := by field_simp [hε.ne']
          linarith
      have h2 : C * (1 / d₂) < ε / 2 := by
        by_cases hC0 : C = 0
        · rw [hC0, zero_mul]; linarith
        · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
          have hbig : 4 * C / ε < d₂ := by
            have : 4 * C / ε + 1 ≤ M := le_max_right _ _
            linarith
          have h2C : 2 * C / ε < d₂ := by
            have : 4 * C / ε = 2 * (2 * C / ε) := by ring
            have : 0 < 2 * C / ε := by positivity
            linarith
          rw [mul_one_div, div_lt_iff₀ hd₂pos]
          have hmul := mul_lt_mul_of_pos_left h2C (show (0 : ℝ) < ε / 2 by linarith)
          have hsimp : ε / 2 * (2 * C / ε) = C := by field_simp [hε.ne']
          linarith
      rw [Real.dist_eq]
      calc |F d₁ p - F d₂ p| ≤ C * (1 / d₁ + 1 / d₂) := hcauchy d₁ hd₁0 d₂ hd₂0 p hp
        _ = C * (1 / d₁) + C * (1 / d₂) := by ring
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := by ring
    obtain ⟨l, hl⟩ := CompleteSpace.complete hcp
    have htend : Tendsto (fun d : ℝ => F d p) atTop (𝓝 l) := hl
    have hL : L p = l := htend.limUnder_eq
    rwa [hL]
  have herr : ∀ d ≥ d₀, ∀ p ∈ S, |F d p - L p| ≤ C / d := by
    intro d hd p hp
    have ht1 : Tendsto (fun d₂ : ℝ => |F d p - F d₂ p|) atTop (𝓝 |F d p - L p|) :=
      (tendsto_const_nhds.sub (hconv p hp)).abs
    have ht2 : Tendsto (fun d₂ : ℝ => C * (1 / d + 1 / d₂)) atTop (𝓝 (C * (1 / d + 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop tendsto_id))
    have hle : ∀ᶠ d₂ : ℝ in atTop, |F d p - F d₂ p| ≤ C * (1 / d + 1 / d₂) := by
      filter_upwards [eventually_ge_atTop d₀] with d₂ hd₂
      exact hcauchy d hd d₂ hd₂ p hp
    have hlim := le_of_tendsto_of_tendsto ht1 ht2 hle
    simpa [div_eq_mul_inv] using hlim
  refine ⟨hconv, herr, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let M : ℝ := max d₀ (2 * C / ε + 1)
  filter_upwards [eventually_ge_atTop M] with d hd p hp
  have hd_d0 : d₀ ≤ d := le_trans (le_max_left _ _) hd
  have hd_pos : 0 < d := lt_of_lt_of_le hd₀ hd_d0
  rw [Real.dist_eq, abs_sub_comm]
  calc |F d p - L p| ≤ C / d := herr d hd_d0 p hp
    _ < ε := by
        rw [div_lt_iff₀ hd_pos]
        have hbig : 2 * C / ε + 1 ≤ d := le_trans (le_max_right _ _) hd
        have h1 : 2 * C / ε < d := by linarith
        have hmul := mul_lt_mul_of_pos_left h1 hε
        have hsimp : ε * (2 * C / ε) = 2 * C := by field_simp [hε.ne']
        linarith

/-- Elementary bound `|1/√(r² + Y²) - 1/r| ≤ Y² / (2 r³)` for `r > 0`. -/
lemma abs_inv_sqrt_sq_add_sub_inv_le {r Y : ℝ} (hr : 0 < r) :
    |1 / √(r ^ 2 + Y ^ 2) - 1 / r| ≤ Y ^ 2 / (2 * r ^ 3) := by
  have hsq_pos : 0 < r ^ 2 + Y ^ 2 := by positivity
  have hsqrt_ge : r ≤ √(r ^ 2 + Y ^ 2) := by
    calc r = √(r ^ 2) := (Real.sqrt_sq hr.le).symm
      _ ≤ √(r ^ 2 + Y ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg Y])
  have hsqrt_pos : 0 < √(r ^ 2 + Y ^ 2) := lt_of_lt_of_le hr hsqrt_ge
  have hdiff : 1 / r - 1 / √(r ^ 2 + Y ^ 2) =
      Y ^ 2 / (r * √(r ^ 2 + Y ^ 2) * (√(r ^ 2 + Y ^ 2) + r)) := by
    have hsum_pos : 0 < √(r ^ 2 + Y ^ 2) + r := by positivity
    have hsq : (√(r ^ 2 + Y ^ 2)) ^ 2 - r ^ 2 = Y ^ 2 := by
      rw [Real.sq_sqrt hsq_pos.le]; ring
    field_simp [hr.ne', hsqrt_pos.ne', hsum_pos.ne']
    nlinarith [hsq]
  have hnonneg : 0 ≤ 1 / r - 1 / √(r ^ 2 + Y ^ 2) := by
    rw [hdiff]; positivity
  rw [abs_sub_comm, abs_of_nonneg hnonneg, hdiff]
  have hden : 2 * r ^ 3 ≤ r * √(r ^ 2 + Y ^ 2) * (√(r ^ 2 + Y ^ 2) + r) := by
    nlinarith [hsqrt_ge, mul_nonneg hr.le (le_of_lt hsqrt_pos)]
  exact div_le_div_of_nonneg_left (sq_nonneg Y) (by positivity) hden

/-- Bound on `∫ |ϱ(u/(lam*d₁)) - ϱ(u/(lam*d₂))| * |u|^{-3} du` for `d₁, d₂ > 0`. -/
lemma integral_bump_diff_abs_pow_neg_three (ϱ : GevreyBump) {lam d₁ d₂ : ℝ}
    (hlam : 0 < lam) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    let χ : ℝ → ℝ := fun u => ϱ.toFun (u / (lam * d₁)) - ϱ.toFun (u / (lam * d₂))
    Integrable (fun u : ℝ => |χ u| * |u| ^ (-3 : ℤ)) volume ∧
    ∫ u : ℝ, |χ u| * |u| ^ (-3 : ℤ) ≤ 8 / (lam ^ 2 * (min d₁ d₂) ^ 2) := by
  intro χ
  let a : ℝ := lam * min d₁ d₂ / 2
  have ha : 0 < a := by positivity
  let b : ℝ := lam * max d₁ d₂ + 1
  have hab : a < b := by
    have hmin_pos : 0 < min d₁ d₂ := lt_min hd₁ hd₂
    have hle : min d₁ d₂ ≤ max d₁ d₂ := min_le_max
    dsimp only [a, b]; nlinarith
  have hχ_zero_small : ∀ u : ℝ, |u| ≤ a → χ u = 0 := by
    intro u hu
    have h1 : |u / (lam * d₁)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (mul_pos hlam hd₁), div_le_iff₀ (mul_pos hlam hd₁)]
      have : min d₁ d₂ ≤ d₁ := min_le_left _ _
      dsimp only [a] at hu; nlinarith
    have h2 : |u / (lam * d₂)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (mul_pos hlam hd₂), div_le_iff₀ (mul_pos hlam hd₂)]
      have : min d₁ d₂ ≤ d₂ := min_le_right _ _
      dsimp only [a] at hu; nlinarith
    simp [χ, ϱ.one _ h1, ϱ.one _ h2]
  have hχ_zero_big : ∀ u : ℝ, b ≤ |u| → χ u = 0 := by
    intro u hu
    obtain ⟨r, hr, hsupp⟩ := ϱ.support
    have h1 : r ≤ |u / (lam * d₁)| := by
      rw [abs_div, abs_of_pos (mul_pos hlam hd₁)]
      have hle : lam * d₁ ≤ |u| := by
        have : d₁ ≤ max d₁ d₂ := le_max_left _ _
        dsimp only [b] at hu; nlinarith
      have : 1 ≤ |u| / (lam * d₁) := (one_le_div (mul_pos hlam hd₁)).2 hle
      linarith
    have h2 : r ≤ |u / (lam * d₂)| := by
      rw [abs_div, abs_of_pos (mul_pos hlam hd₂)]
      have hle : lam * d₂ ≤ |u| := by
        have : d₂ ≤ max d₁ d₂ := le_max_right _ _
        dsimp only [b] at hu; nlinarith
      have : 1 ≤ |u| / (lam * d₂) := (one_le_div (mul_pos hlam hd₂)).2 hle
      linarith
    simp [χ, hsupp _ h1, hsupp _ h2]
  have hχ_bdd : ∀ u : ℝ, |χ u| ≤ 2 := fun u => by
    have h1 := ϱ.range (u / (lam * d₁))
    have h2 := ϱ.range (u / (lam * d₂))
    dsimp only [χ]
    rw [abs_le]; constructor <;> linarith
  have hχ_cont : Continuous χ :=
    (ϱ.smooth.continuous.comp (continuous_id.div_const _)).sub
      (ϱ.smooth.continuous.comp (continuous_id.div_const _))
  let f : ℝ → ℝ := fun u => |χ u| * |u| ^ (-3 : ℤ)
  have hf_supp : ∀ u, u ∉ Icc (-b) (-a) ∪ Icc a b → f u = 0 := by
    intro u hu
    simp only [mem_union, mem_Icc, not_or] at hu
    by_cases hsm : |u| ≤ a
    · simp [f, hχ_zero_small u hsm]
    · push Not at hsm
      by_cases hbg : b ≤ |u|
      · simp [f, hχ_zero_big u hbg]
      · push Not at hbg
        rcases le_total 0 u with h0 | h0
        · rw [abs_of_nonneg h0] at hsm hbg
          exact absurd ⟨hsm.le, hbg.le⟩ hu.2
        · rw [abs_of_nonpos h0] at hsm hbg
          exact absurd ⟨by linarith, by linarith⟩ hu.1
  have hf_cont_pos : ContinuousOn f (Icc a b) :=
    hχ_cont.abs.continuousOn.mul
      ((continuous_abs.continuousOn.zpow₀ (-3 : ℤ)) (fun u hu => Or.inl (by
        exact (abs_pos.2 (lt_of_lt_of_le ha hu.1).ne').ne')))
  have hf_cont_neg : ContinuousOn f (Icc (-b) (-a)) :=
    hχ_cont.abs.continuousOn.mul
      ((continuous_abs.continuousOn.zpow₀ (-3 : ℤ)) (fun u hu => Or.inl (by
        exact (abs_pos.2 (lt_of_le_of_lt hu.2 (by linarith)).ne).ne')))
  have hint_pos : IntegrableOn f (Icc a b) volume := hf_cont_pos.integrableOn_Icc
  have hint_neg : IntegrableOn f (Icc (-b) (-a)) volume := hf_cont_neg.integrableOn_Icc
  have hint : Integrable f volume := by
    have heq : (Icc (-b) (-a) ∪ Icc a b).indicator f = f := by
      ext u; by_cases hu : u ∈ Icc (-b) (-a) ∪ Icc a b
      · exact indicator_of_mem hu _
      · rw [indicator_of_notMem hu, hf_supp u hu]
    rw [← heq, integrable_indicator_iff (measurableSet_Icc.union measurableSet_Icc)]
    exact hint_neg.union hint_pos
  refine ⟨hint, ?_⟩
  have hdisj : Disjoint (Icc (-b) (-a)) (Icc a b) :=
    Set.disjoint_left.2 fun u h1 h2 => by linarith [h1.2, h2.1]
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hf_supp,
    MeasureTheory.setIntegral_union hdisj measurableSet_Icc hint_neg hint_pos]
  have hc2u : ContinuousOn (fun u : ℝ => (2 : ℝ) * u ^ (-3 : ℤ)) (Icc a b) := by
    have hpow : ContinuousOn (fun u : ℝ => u ^ (-3 : ℤ)) (Icc a b) :=
      continuousOn_id.zpow₀ (-3 : ℤ) fun u (hu : u ∈ Icc a b) => Or.inl (lt_of_lt_of_le ha hu.1).ne'
    exact continuousOn_const.mul hpow
  have hftc : ∫ u in a..b, (2 : ℝ) * u ^ (-3 : ℤ) = a ^ (-2 : ℤ) - b ^ (-2 : ℤ) := by
    have hd : ∀ u ∈ uIcc a b, HasDerivAt (fun t : ℝ => -(t ^ (-2 : ℤ))) (2 * u ^ (-3 : ℤ)) u := by
      intro u hu
      rw [Set.uIcc_of_le hab.le] at hu
      have hu0 : u ≠ 0 := (lt_of_lt_of_le ha hu.1).ne'
      have h1 := (hasDerivAt_zpow (-2 : ℤ) u (Or.inl hu0)).neg
      convert h1 using 1
      norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc2u.intervalIntegrable_of_Icc hab.le)]
    ring
  have hbound_pos : ∫ u in Icc a b, f u ≤ a ^ (-2 : ℤ) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
    have hle : ∫ u in a..b, f u ≤ ∫ u in a..b, (2 : ℝ) * u ^ (-3 : ℤ) := by
      refine intervalIntegral.integral_mono_on hab.le
        (hf_cont_pos.intervalIntegrable_of_Icc hab.le)
        (hc2u.intervalIntegrable_of_Icc hab.le)
        fun u hu => ?_
      have hu0 : 0 < u := lt_of_lt_of_le ha hu.1
      dsimp only [f]; rw [abs_of_pos hu0]
      exact mul_le_mul_of_nonneg_right (hχ_bdd u) (by positivity)
    have hb2 : 0 ≤ b ^ (-2 : ℤ) := by positivity
    linarith
  have hbound_neg : ∫ u in Icc (-b) (-a), f u ≤ a ^ (-2 : ℤ) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hsub := intervalIntegral.integral_comp_neg (a := a) (b := b) f
    rw [← hsub]
    have hf_neg_cont : ContinuousOn (fun u => f (-u)) (Icc a b) :=
      hf_cont_neg.comp continuous_neg.continuousOn (fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    have hle : ∫ u in a..b, f (-u) ≤ ∫ u in a..b, (2 : ℝ) * u ^ (-3 : ℤ) := by
      refine intervalIntegral.integral_mono_on hab.le
        (hf_neg_cont.intervalIntegrable_of_Icc hab.le)
        (hc2u.intervalIntegrable_of_Icc hab.le)
        fun u hu => ?_
      have hu0 : 0 < u := lt_of_lt_of_le ha hu.1
      dsimp only [f]; rw [abs_neg, abs_of_pos hu0]
      exact mul_le_mul_of_nonneg_right (hχ_bdd (-u)) (by positivity)
    have hb2 : 0 ≤ b ^ (-2 : ℤ) := by positivity
    linarith
  have ha_eq : 2 * a ^ (-2 : ℤ) = 8 / (lam ^ 2 * (min d₁ d₂) ^ 2) := by
    have h1 : a ^ (-2 : ℤ) = (a ^ 2)⁻¹ := by rw [zpow_neg, zpow_two, sq]
    rw [h1]; dsimp only [a]
    field_simp [hlam.ne', (lt_min hd₁ hd₂).ne']; ring
  linarith

/-- 1D integration-by-parts bound on `∫ (ϱ(u/(lam*d₁)) - ϱ(u/(lam*d₂))) * |u|⁻¹ * Q(x - u) du`
when `Q = Φ'` with `|Φ| ≤ M_Φ`. The constant `C_ϱ` depends ONLY on `ϱ`. -/
lemma abs_integral_bump_diff_inv_mul_le (ϱ : GevreyBump) :
    ∃ C_ϱ : ℝ, 0 ≤ C_ϱ ∧ ∀ {lam d₁ d₂ M_Φ : ℝ} (_hlam : 0 < lam) (_hd₁ : 0 < d₁) (_hd₂ : 0 < d₂)
      (_hM : 0 ≤ M_Φ) {Q Φ : ℝ → ℝ} (_hQ : Continuous Q)
      (_hΦ : ∀ t, HasDerivAt Φ (Q t) t) (_hΦ_bdd : ∀ t, |Φ t| ≤ M_Φ) (x : ℝ),
      let χ : ℝ → ℝ := fun u => ϱ.toFun (u / (lam * d₁)) - ϱ.toFun (u / (lam * d₂))
      Integrable (fun u : ℝ => χ u * |u|⁻¹ * Q (x - u)) volume ∧
      |∫ u : ℝ, χ u * |u|⁻¹ * Q (x - u)| ≤ C_ϱ * (M_Φ / lam) * (1 / d₁ + 1 / d₂) := by
  obtain ⟨Mϱ', hMϱ'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) (ϱ.smooth.continuous_deriv (by simp)).continuousOn
  let M1 : ℝ := max Mϱ' 0
  have hM1 : 0 ≤ M1 := le_max_right _ _
  have hϱ'_bdd : ∀ t : ℝ, |deriv ϱ.toFun t| ≤ M1 := by
    intro t
    by_cases ht : |t| ≤ 1
    · have h := hMϱ' t (abs_le.1 ht)
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_max_left _ _)
    · push Not at ht
      obtain ⟨r, hr, hsupp⟩ := ϱ.support
      have hev : ϱ.toFun =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {s : ℝ | r < |s|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds (lt_trans hr ht)] with s hs
        exact hsupp s hs.le
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact hM1
  have hϱ'_supp : ∀ t : ℝ, (|t| < 1 / 2 ∨ 1 ≤ |t|) → deriv ϱ.toFun t = 0 := by
    intro t ht
    rcases ht with hlt | hge
    · have hev : ϱ.toFun =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        have hopen : IsOpen {s : ℝ | |s| < 1 / 2} := isOpen_lt continuous_abs continuous_const
        filter_upwards [hopen.mem_nhds hlt] with s hs
        exact ϱ.one s hs.le
      rw [hev.deriv_eq, deriv_const]
    · obtain ⟨r, hr, hsupp⟩ := ϱ.support
      have hev : ϱ.toFun =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {s : ℝ | r < |s|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds (lt_of_lt_of_le hr hge)] with s hs
        exact hsupp s hs.le
      rw [hev.deriv_eq, deriv_const]
  refine ⟨2 * M1 + 8, by positivity, fun {lam d₁ d₂ M_Φ} hlam hd₁ hd₂ hM {Q Φ} hQ hΦ hΦ_bdd x => ?_⟩
  intro χ
  let a : ℝ := lam * min d₁ d₂ / 2
  have ha : 0 < a := by positivity
  let b : ℝ := lam * max d₁ d₂ + 1
  have hab : a < b := by
    have hmin_pos : 0 < min d₁ d₂ := lt_min hd₁ hd₂
    have hle : min d₁ d₂ ≤ max d₁ d₂ := min_le_max
    dsimp only [a, b]; nlinarith
  have hχ_zero_small : ∀ u : ℝ, |u| ≤ a → χ u = 0 := by
    intro u hu
    have h1 : |u / (lam * d₁)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (mul_pos hlam hd₁), div_le_iff₀ (mul_pos hlam hd₁)]
      have : min d₁ d₂ ≤ d₁ := min_le_left _ _
      dsimp only [a] at hu; nlinarith
    have h2 : |u / (lam * d₂)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (mul_pos hlam hd₂), div_le_iff₀ (mul_pos hlam hd₂)]
      have : min d₁ d₂ ≤ d₂ := min_le_right _ _
      dsimp only [a] at hu; nlinarith
    simp [χ, ϱ.one _ h1, ϱ.one _ h2]
  have hχ_zero_big : ∀ u : ℝ, lam * max d₁ d₂ ≤ |u| → χ u = 0 := by
    intro u hu
    obtain ⟨r, hr, hsupp⟩ := ϱ.support
    have h1 : r ≤ |u / (lam * d₁)| := by
      rw [abs_div, abs_of_pos (mul_pos hlam hd₁)]
      have hle : lam * d₁ ≤ |u| := by have : d₁ ≤ max d₁ d₂ := le_max_left _ _; nlinarith
      have : 1 ≤ |u| / (lam * d₁) := (one_le_div (mul_pos hlam hd₁)).2 hle
      linarith
    have h2 : r ≤ |u / (lam * d₂)| := by
      rw [abs_div, abs_of_pos (mul_pos hlam hd₂)]
      have hle : lam * d₂ ≤ |u| := by have : d₂ ≤ max d₁ d₂ := le_max_right _ _; nlinarith
      have : 1 ≤ |u| / (lam * d₂) := (one_le_div (mul_pos hlam hd₂)).2 hle
      linarith
    simp [χ, hsupp _ h1, hsupp _ h2]
  have hχ_bdd : ∀ u : ℝ, |χ u| ≤ 2 := fun u => by
    have h1 := ϱ.range (u / (lam * d₁))
    have h2 := ϱ.range (u / (lam * d₂))
    dsimp only [χ]; rw [abs_le]; constructor <;> linarith
  let χ' : ℝ → ℝ := fun u =>
    (lam * d₁)⁻¹ * deriv ϱ.toFun (u / (lam * d₁)) -
      (lam * d₂)⁻¹ * deriv ϱ.toFun (u / (lam * d₂))
  have hχ_deriv : ∀ u : ℝ, HasDerivAt χ (χ' u) u := fun u => by
    have h1 : HasDerivAt (fun t => ϱ.toFun (t / (lam * d₁)))
        ((lam * d₁)⁻¹ * deriv ϱ.toFun (u / (lam * d₁))) u := by
      have hd := (ϱ.smooth.differentiable (by simp) (u / (lam * d₁))).hasDerivAt
      have hdiv : HasDerivAt (fun t : ℝ => t / (lam * d₁)) (lam * d₁)⁻¹ u := by
        simpa [one_div] using (hasDerivAt_id u).div_const (lam * d₁)
      simpa [Function.comp_def, mul_comm] using hd.comp u hdiv
    have h2 : HasDerivAt (fun t => ϱ.toFun (t / (lam * d₂)))
        ((lam * d₂)⁻¹ * deriv ϱ.toFun (u / (lam * d₂))) u := by
      have hd := (ϱ.smooth.differentiable (by simp) (u / (lam * d₂))).hasDerivAt
      have hdiv : HasDerivAt (fun t : ℝ => t / (lam * d₂)) (lam * d₂)⁻¹ u := by
        simpa [one_div] using (hasDerivAt_id u).div_const (lam * d₂)
      simpa [Function.comp_def, mul_comm] using hd.comp u hdiv
    exact h1.sub h2
  have hχ_cont : Continuous χ := continuous_iff_continuousAt.2 fun u => (hχ_deriv u).continuousAt
  have hχ'_cont : Continuous χ' :=
    (continuous_const.mul ((ϱ.smooth.continuous_deriv (by simp)).comp (continuous_id.div_const _))).sub
      (continuous_const.mul ((ϱ.smooth.continuous_deriv (by simp)).comp (continuous_id.div_const _)))
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.2 fun t => (hΦ t).continuousAt
  -- Integrability and support in `Icc (-b) (-a) ∪ Icc a b`
  let f : ℝ → ℝ := fun u => χ u * |u|⁻¹ * Q (x - u)
  have hf_supp : ∀ u, u ∉ Icc (-b) (-a) ∪ Icc a b → f u = 0 := by
    intro u hu
    simp only [mem_union, mem_Icc, not_or] at hu
    by_cases hsm : |u| ≤ a
    · simp [f, hχ_zero_small u hsm]
    · push Not at hsm
      by_cases hbg : b ≤ |u|
      · simp [f, hχ_zero_big u (by dsimp only [b] at hbg; linarith)]
      · push Not at hbg
        rcases le_total 0 u with h0 | h0
        · rw [abs_of_nonneg h0] at hsm hbg
          exact absurd ⟨hsm.le, hbg.le⟩ hu.2
        · rw [abs_of_nonpos h0] at hsm hbg
          exact absurd ⟨by linarith, by linarith⟩ hu.1
  have hQ_cont : Continuous (fun u => Q (x - u)) := hQ.comp (continuous_const.sub continuous_id)
  have hf_cont_pos : ContinuousOn f (Icc a b) :=
    (hχ_cont.continuousOn.mul (continuous_abs.continuousOn.inv₀ fun u (hu : u ∈ Icc a b) =>
      (abs_pos.2 (lt_of_lt_of_le ha hu.1).ne').ne')).mul hQ_cont.continuousOn
  have hf_cont_neg : ContinuousOn f (Icc (-b) (-a)) :=
    (hχ_cont.continuousOn.mul (continuous_abs.continuousOn.inv₀ fun u (hu : u ∈ Icc (-b) (-a)) =>
      (abs_pos.2 (lt_of_le_of_lt hu.2 (by linarith)).ne).ne')).mul hQ_cont.continuousOn
  have hint_pos : IntegrableOn f (Icc a b) volume := hf_cont_pos.integrableOn_Icc
  have hint_neg : IntegrableOn f (Icc (-b) (-a)) volume := hf_cont_neg.integrableOn_Icc
  have hint : Integrable f volume := by
    have heq : (Icc (-b) (-a) ∪ Icc a b).indicator f = f := by
      ext u; by_cases hu : u ∈ Icc (-b) (-a) ∪ Icc a b
      · exact indicator_of_mem hu _
      · rw [indicator_of_notMem hu, hf_supp u hu]
    rw [← heq, integrable_indicator_iff (measurableSet_Icc.union measurableSet_Icc)]
    exact hint_neg.union hint_pos
  refine ⟨hint, ?_⟩
  have hdisj : Disjoint (Icc (-b) (-a)) (Icc a b) :=
    Set.disjoint_left.2 fun u h1 h2 => by linarith [h1.2, h2.1]
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hf_supp,
    MeasureTheory.setIntegral_union hdisj measurableSet_Icc hint_neg hint_pos,
    MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -b ≤ -a),
    ← intervalIntegral.integral_of_le hab.le]
  -- Bound on `∫_a^b (lam * d)⁻¹ * |ϱ'(s * u / (lam * d))| / u du ≤ M1 / (lam * d)`
  have hint_d_term : ∀ (d : ℝ) (hd : 0 < d) (s : ℝ), s = 1 ∨ s = -1 →
      ∫ u in a..b, (lam * d)⁻¹ * |deriv ϱ.toFun (s * u / (lam * d))| / u ≤ M1 / (lam * d) := by
    intro d hd s hs
    have hcont : ContinuousOn (fun u => (lam * d)⁻¹ * |deriv ϱ.toFun (s * u / (lam * d))| / u) (Icc a b) :=
      (continuousOn_const.mul
        ((ϱ.smooth.continuous_deriv (by simp)).abs.comp
          ((continuous_const.mul continuous_id).div_const _)).continuousOn).div
        continuousOn_id (fun u hu => (lt_of_lt_of_le ha hu.1).ne')
    let g : ℝ → ℝ := (Icc (lam * d / 2) (lam * d)).indicator (fun _ => 2 * M1 / (lam * d) ^ 2)
    have hle : ∀ u ∈ Icc a b,
        (lam * d)⁻¹ * |deriv ϱ.toFun (s * u / (lam * d))| / u ≤ g u := by
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
      have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
      have habs : |s * u / (lam * d)| = u / (lam * d) := by
        rw [abs_div, abs_mul, hs_abs, one_mul, abs_of_pos hu_pos, abs_of_pos (mul_pos hlam hd)]
      by_cases hmem : u ∈ Icc (lam * d / 2) (lam * d)
      · dsimp only [g]; rw [indicator_of_mem hmem]
        have hu_inv : u⁻¹ ≤ 2 / (lam * d) := by
          rw [← one_div, div_le_div_iff₀ hu_pos (mul_pos hlam hd)]; linarith [hmem.1]
        calc (lam * d)⁻¹ * |deriv ϱ.toFun (s * u / (lam * d))| / u
            = (lam * d)⁻¹ * |deriv ϱ.toFun (s * u / (lam * d))| * u⁻¹ := by ring
          _ ≤ (lam * d)⁻¹ * M1 * (2 / (lam * d)) := by gcongr; exact hϱ'_bdd _
          _ = 2 * M1 / (lam * d) ^ 2 := by ring
      · dsimp only [g]; rw [indicator_of_notMem hmem]
        have hnot : |s * u / (lam * d)| < 1 / 2 ∨ 1 ≤ |s * u / (lam * d)| := by
          rw [habs]
          simp only [mem_Icc, not_and_or, not_le] at hmem
          rcases hmem with h1 | h2
          · left; rw [div_lt_iff₀ (mul_pos hlam hd)]; linarith
          · right; rw [le_div_iff₀ (mul_pos hlam hd)]; linarith
        rw [hϱ'_supp _ hnot, abs_zero, mul_zero, zero_div]
    have hg_int_R : Integrable g volume :=
      (integrable_indicator_iff measurableSet_Icc).2
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
    have h1 := intervalIntegral.integral_mono_on hab.le
      (hcont.intervalIntegrable_of_Icc hab.le) hg_int_R.intervalIntegrable hle
    have h2 : ∫ u in a..b, g u ≤ ∫ u : ℝ, g u := by
      rw [intervalIntegral.integral_of_le hab.le]
      exact MeasureTheory.setIntegral_le_integral hg_int_R (Filter.Eventually.of_forall fun u => by
        dsimp only [g]; by_cases hm : u ∈ Icc (lam * d / 2) (lam * d)
        · rw [indicator_of_mem hm]; positivity
        · rw [indicator_of_notMem hm]; rfl)
    have h3 : ∫ u : ℝ, g u = M1 / (lam * d) := by
      dsimp only [g]
      rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
        Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [mul_pos hlam hd]),
        smul_eq_mul]
      field_simp [hlam.ne', hd.ne']; ring
    linarith
  -- Bound on `∫_a^b 2 / u^2 du ≤ 4 / (lam * min d₁ d₂) ≤ 4 / lam * (1 / d₁ + 1 / d₂)`
  have hint_sq : ∫ u in a..b, (2 : ℝ) / u ^ 2 ≤ 4 / lam * (1 / d₁ + 1 / d₂) := by
    have hftc : ∫ u in a..b, (2 : ℝ) / u ^ 2 = 2 / a - 2 / b := by
      have hd : ∀ u ∈ uIcc a b, HasDerivAt (fun t : ℝ => -(2 / t)) (2 / u ^ 2) u := by
        intro u hu
        rw [Set.uIcc_of_le hab.le] at hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le ha hu.1).ne'
        have h1 : HasDerivAt (fun t : ℝ => -(2 * t⁻¹)) (-(2 * -(u ^ 2)⁻¹)) u :=
          ((hasDerivAt_inv hu0).const_mul 2).neg
        have hfun : (fun t : ℝ => -(2 * t⁻¹)) = fun t : ℝ => -(2 / t) := by ext t; ring
        rw [hfun] at h1
        convert h1 using 1
        ring
      have hc : ContinuousOn (fun u : ℝ => (2 : ℝ) / u ^ 2) (uIcc a b) := by
        rw [Set.uIcc_of_le hab.le]
        exact continuousOn_const.div (continuousOn_id.pow 2) fun u hu =>
          pow_ne_zero 2 (lt_of_lt_of_le ha hu.1).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
      ring
    have hmin_inv : 1 / min d₁ d₂ ≤ 1 / d₁ + 1 / d₂ := by
      rcases le_total d₁ d₂ with h | h
      · rw [min_eq_left h]; linarith [show 0 ≤ 1 / d₂ by positivity]
      · rw [min_eq_right h]; linarith [show 0 ≤ 1 / d₁ by positivity]
    have h2a : 2 / a = 4 / lam * (1 / min d₁ d₂) := by
      dsimp only [a]; field_simp [hlam.ne', (lt_min hd₁ hd₂).ne']; ring
    have hb_pos : 0 ≤ 2 / b := by positivity
    calc ∫ u in a..b, (2 : ℝ) / u ^ 2 = 2 / a - 2 / b := hftc
      _ ≤ 2 / a := by linarith
      _ = 4 / lam * (1 / min d₁ d₂) := h2a
      _ ≤ 4 / lam * (1 / d₁ + 1 / d₂) := mul_le_mul_of_nonneg_left hmin_inv (by positivity)
  -- Integration by parts on `[a, b]`
  have hpos_part : |∫ u in a..b, f u| ≤ (M1 + 4) * (M_Φ / lam) * (1 / d₁ + 1 / d₂) := by
    have hftc : ∫ u in a..b, (f u - (χ' u / u - χ u / u ^ 2) * Φ (x - u)) = 0 := by
      have hd : ∀ u ∈ uIcc a b, HasDerivAt (fun t : ℝ => -(χ t / t) * Φ (x - t))
          (f u - (χ' u / u - χ u / u ^ 2) * Φ (x - u)) u := by
        intro u hu
        rw [Set.uIcc_of_le hab.le] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
        have hq : HasDerivAt (fun t => -(χ t / t)) (-(χ' u / u - χ u / u ^ 2)) u := by
          have h1 := ((hχ_deriv u).div (hasDerivAt_id u) hu_pos.ne').neg
          have hfun : -(χ / id) = fun t => -(χ t / t) := rfl
          rw [hfun] at h1
          convert h1 using 1
          simp only [id_eq]; field_simp [hu_pos.ne']
        have hΦsub : HasDerivAt (fun t => Φ (x - t)) (-Q (x - u)) u := by
          have hs : HasDerivAt (fun t : ℝ => x - t) (-1) u := by
            have h := (hasDerivAt_const u x).sub (hasDerivAt_id u)
            rwa [zero_sub] at h
          simpa [Function.comp_def] using (hΦ (x - u)).comp u hs
        have hm := hq.mul hΦsub
        convert hm using 1
        dsimp only [f]
        rw [abs_of_pos hu_pos]
        field_simp [hu_pos.ne']
        ring
      have hcont_g : ContinuousOn (fun u => (χ' u / u - χ u / u ^ 2) * Φ (x - u)) (Icc a b) :=
        ((hχ'_cont.continuousOn.div continuousOn_id fun u (hu : u ∈ Icc a b) => (lt_of_lt_of_le ha hu.1).ne').sub
          (hχ_cont.continuousOn.div (continuousOn_id.pow 2) fun u (hu : u ∈ Icc a b) =>
            pow_ne_zero 2 (lt_of_lt_of_le ha hu.1).ne')).mul
          (hΦ_cont.comp (continuous_const.sub continuous_id)).continuousOn
      have hcont_sub : ContinuousOn (fun u => f u - (χ' u / u - χ u / u ^ 2) * Φ (x - u)) (uIcc a b) := by
        rw [Set.uIcc_of_le hab.le]; exact hf_cont_pos.sub hcont_g
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_sub.intervalIntegrable]
      have hχa : χ a = 0 := hχ_zero_small a (by rw [abs_of_pos ha])
      have hχb : χ b = 0 := hχ_zero_big b (by rw [abs_of_pos (ha.trans hab)]; dsimp only [b]; linarith)
      simp [hχa, hχb]
    have hcont_g : ContinuousOn (fun u => (χ' u / u - χ u / u ^ 2) * Φ (x - u)) (Icc a b) :=
      ((hχ'_cont.continuousOn.div continuousOn_id fun u (hu : u ∈ Icc a b) => (lt_of_lt_of_le ha hu.1).ne').sub
        (hχ_cont.continuousOn.div (continuousOn_id.pow 2) fun u (hu : u ∈ Icc a b) =>
          pow_ne_zero 2 (lt_of_lt_of_le ha hu.1).ne')).mul
        (hΦ_cont.comp (continuous_const.sub continuous_id)).continuousOn
    have heq_int : ∫ u in a..b, f u = ∫ u in a..b, (χ' u / u - χ u / u ^ 2) * Φ (x - u) := by
      have := intervalIntegral.integral_sub (hf_cont_pos.intervalIntegrable_of_Icc (μ := volume) hab.le)
        (hcont_g.intervalIntegrable_of_Icc (μ := volume) hab.le)
      linarith
    rw [heq_int]
    let bound : ℝ → ℝ := fun u =>
      ((lam * d₁)⁻¹ * |deriv ϱ.toFun (1 * u / (lam * d₁))| / u +
       (lam * d₂)⁻¹ * |deriv ϱ.toFun (1 * u / (lam * d₂))| / u + 2 / u ^ 2) * M_Φ
    have hcont_b1 : ContinuousOn (fun u => (lam * d₁)⁻¹ * |deriv ϱ.toFun (1 * u / (lam * d₁))| / u) (Icc a b) :=
      (continuousOn_const.mul ((ϱ.smooth.continuous_deriv (by simp)).abs.comp
        ((continuous_const.mul continuous_id).div_const _)).continuousOn).div
        continuousOn_id (fun u hu => (lt_of_lt_of_le ha hu.1).ne')
    have hcont_b2 : ContinuousOn (fun u => (lam * d₂)⁻¹ * |deriv ϱ.toFun (1 * u / (lam * d₂))| / u) (Icc a b) :=
      (continuousOn_const.mul ((ϱ.smooth.continuous_deriv (by simp)).abs.comp
        ((continuous_const.mul continuous_id).div_const _)).continuousOn).div
        continuousOn_id (fun u hu => (lt_of_lt_of_le ha hu.1).ne')
    have hcont_b3 : ContinuousOn (fun u : ℝ => (2 : ℝ) / u ^ 2) (Icc a b) :=
      continuousOn_const.div (continuousOn_id.pow 2) (fun u hu => pow_ne_zero 2 (lt_of_lt_of_le ha hu.1).ne')
    have hle_b : ∀ u ∈ Icc a b, |(χ' u / u - χ u / u ^ 2) * Φ (x - u)| ≤ bound u := by
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
      rw [abs_mul]
      refine mul_le_mul ?_ (hΦ_bdd (x - u)) (abs_nonneg _) (by positivity)
      calc |χ' u / u - χ u / u ^ 2|
          ≤ |χ' u / u| + |χ u / u ^ 2| := abs_sub _ _
        _ = |χ' u| / u + |χ u| / u ^ 2 := by
            rw [abs_div, abs_div, abs_of_pos hu_pos, abs_of_pos (sq_pos_of_pos hu_pos)]
        _ ≤ ((lam * d₁)⁻¹ * |deriv ϱ.toFun (1 * u / (lam * d₁))| +
             (lam * d₂)⁻¹ * |deriv ϱ.toFun (1 * u / (lam * d₂))|) / u + 2 / u ^ 2 := by
            gcongr
            · dsimp only [χ']
              calc |(lam * d₁)⁻¹ * deriv ϱ.toFun (u / (lam * d₁)) -
                      (lam * d₂)⁻¹ * deriv ϱ.toFun (u / (lam * d₂))|
                  ≤ |(lam * d₁)⁻¹ * deriv ϱ.toFun (u / (lam * d₁))| +
                      |(lam * d₂)⁻¹ * deriv ϱ.toFun (u / (lam * d₂))| := abs_sub _ _
                _ = (lam * d₁)⁻¹ * |deriv ϱ.toFun (1 * u / (lam * d₁))| +
                      (lam * d₂)⁻¹ * |deriv ϱ.toFun (1 * u / (lam * d₂))| := by
                    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 (mul_pos hlam hd₁)),
                      abs_of_pos (inv_pos.2 (mul_pos hlam hd₂))]
                    simp only [one_mul]
            · exact hχ_bdd u
        _ = _ := by ring
    have hcont_b12 : ContinuousOn (fun u =>
        (lam * d₁)⁻¹ * |deriv ϱ.toFun (1 * u / (lam * d₁))| / u +
        (lam * d₂)⁻¹ * |deriv ϱ.toFun (1 * u / (lam * d₂))| / u) (Icc a b) :=
      hcont_b1.add hcont_b2
    have h1 : |∫ u in a..b, (χ' u / u - χ u / u ^ 2) * Φ (x - u)| ≤
        ∫ u in a..b, |(χ' u / u - χ u / u ^ 2) * Φ (x - u)| :=
      intervalIntegral.abs_integral_le_integral_abs hab.le
    have h2 := intervalIntegral.integral_mono_on hab.le
      (hcont_g.abs.intervalIntegrable_of_Icc (μ := volume) hab.le)
      (((hcont_b12.add hcont_b3).mul continuousOn_const).intervalIntegrable_of_Icc (μ := volume) hab.le)
      hle_b
    have h3 : ∫ u in a..b, bound u =
        ((∫ u in a..b, (lam * d₁)⁻¹ * |deriv ϱ.toFun (1 * u / (lam * d₁))| / u) +
         (∫ u in a..b, (lam * d₂)⁻¹ * |deriv ϱ.toFun (1 * u / (lam * d₂))| / u) +
         (∫ u in a..b, (2 : ℝ) / u ^ 2)) * M_Φ := by
      dsimp only [bound]
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_add (hcont_b12.intervalIntegrable_of_Icc (μ := volume) hab.le)
          (hcont_b3.intervalIntegrable_of_Icc (μ := volume) hab.le),
        intervalIntegral.integral_add (hcont_b1.intervalIntegrable_of_Icc (μ := volume) hab.le)
          (hcont_b2.intervalIntegrable_of_Icc (μ := volume) hab.le)]
    have hb1 := hint_d_term d₁ hd₁ 1 (Or.inl rfl)
    have hb2 := hint_d_term d₂ hd₂ 1 (Or.inl rfl)
    have hsum_le : (∫ u in a..b, (lam * d₁)⁻¹ * |deriv ϱ.toFun (1 * u / (lam * d₁))| / u) +
        (∫ u in a..b, (lam * d₂)⁻¹ * |deriv ϱ.toFun (1 * u / (lam * d₂))| / u) +
        (∫ u in a..b, (2 : ℝ) / u ^ 2) ≤ (M1 + 4) / lam * (1 / d₁ + 1 / d₂) := by
      calc _ ≤ M1 / (lam * d₁) + M1 / (lam * d₂) + 4 / lam * (1 / d₁ + 1 / d₂) := by linarith [hb1, hb2, hint_sq]
        _ = (M1 + 4) / lam * (1 / d₁ + 1 / d₂) := by field_simp [hlam.ne', hd₁.ne', hd₂.ne']
    calc |∫ u in a..b, (χ' u / u - χ u / u ^ 2) * Φ (x - u)|
        ≤ ∫ u in a..b, bound u := h1.trans h2
      _ ≤ ((M1 + 4) / lam * (1 / d₁ + 1 / d₂)) * M_Φ := by
          rw [h3]; exact mul_le_mul_of_nonneg_right hsum_le hM
      _ = (M1 + 4) * (M_Φ / lam) * (1 / d₁ + 1 / d₂) := by ring
  -- Integration by parts on `[-b, -a]` via substitution `u ↦ -u`
  have hneg_part : |∫ u in (-b)..(-a), f u| ≤ (M1 + 4) * (M_Φ / lam) * (1 / d₁ + 1 / d₂) := by
    have hsub := intervalIntegral.integral_comp_neg (a := a) (b := b) f
    rw [← hsub]
    have hf_neg_cont : ContinuousOn (fun u => f (-u)) (Icc a b) :=
      hf_cont_neg.comp continuous_neg.continuousOn (fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    have hftc : ∫ u in a..b, (f (-u) - (-(χ' (-u) / u) - χ (-u) / u ^ 2) * (-Φ (x + u))) = 0 := by
      have hd : ∀ u ∈ uIcc a b, HasDerivAt (fun t : ℝ => (χ (-t) / t) * Φ (x + t))
          (f (-u) - (-(χ' (-u) / u) - χ (-u) / u ^ 2) * (-Φ (x + u))) u := by
        intro u hu
        rw [Set.uIcc_of_le hab.le] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
        have hχn : HasDerivAt (fun t => χ (-t)) (-χ' (-u)) u := by
          simpa [Function.comp_def] using (hχ_deriv (-u)).comp u (hasDerivAt_neg u)
        have hq : HasDerivAt (fun t => χ (-t) / t) (-(χ' (-u) / u) - χ (-u) / u ^ 2) u := by
          have h1 := hχn.div (hasDerivAt_id u) hu_pos.ne'
          have hfun : ((fun t => χ (-t)) / id) = fun t => χ (-t) / t := rfl
          rw [hfun] at h1
          convert h1 using 1
          simp only [id_eq]; field_simp [hu_pos.ne']
        have hΦadd : HasDerivAt (fun t => Φ (x + t)) (Q (x + u)) u := by
          have hs : HasDerivAt (fun t : ℝ => x + t) 1 u := by
            have h := (hasDerivAt_const u x).add (hasDerivAt_id u)
            rwa [zero_add] at h
          simpa [Function.comp_def] using (hΦ (x + u)).comp u hs
        have hm := hq.mul hΦadd
        convert hm using 1
        dsimp only [f]
        rw [sub_neg_eq_add, abs_neg, abs_of_pos hu_pos]
        field_simp [hu_pos.ne']
        ring
      have hcont_g : ContinuousOn (fun u => (-(χ' (-u) / u) - χ (-u) / u ^ 2) * (-Φ (x + u))) (Icc a b) :=
        ((((hχ'_cont.comp continuous_neg).continuousOn.div continuousOn_id
            fun u (hu : u ∈ Icc a b) => (lt_of_lt_of_le ha hu.1).ne').neg).sub
          ((hχ_cont.comp continuous_neg).continuousOn.div (continuousOn_id.pow 2)
            fun u (hu : u ∈ Icc a b) => pow_ne_zero 2 (lt_of_lt_of_le ha hu.1).ne')).mul
          ((hΦ_cont.comp (continuous_const.add continuous_id)).neg).continuousOn
      have hcont_sub : ContinuousOn (fun u => f (-u) - (-(χ' (-u) / u) - χ (-u) / u ^ 2) * (-Φ (x + u))) (uIcc a b) := by
        rw [Set.uIcc_of_le hab.le]; exact hf_neg_cont.sub hcont_g
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_sub.intervalIntegrable]
      have hχa : χ (-a) = 0 := hχ_zero_small (-a) (by rw [abs_neg, abs_of_pos ha])
      have hχb : χ (-b) = 0 := hχ_zero_big (-b) (by rw [abs_neg, abs_of_pos (ha.trans hab)]; dsimp only [b]; linarith)
      simp [hχa, hχb]
    have hcont_g : ContinuousOn (fun u => (-(χ' (-u) / u) - χ (-u) / u ^ 2) * (-Φ (x + u))) (Icc a b) :=
      ((((hχ'_cont.comp continuous_neg).continuousOn.div continuousOn_id
          fun u (hu : u ∈ Icc a b) => (lt_of_lt_of_le ha hu.1).ne').neg).sub
        ((hχ_cont.comp continuous_neg).continuousOn.div (continuousOn_id.pow 2)
          fun u (hu : u ∈ Icc a b) => pow_ne_zero 2 (lt_of_lt_of_le ha hu.1).ne')).mul
        ((hΦ_cont.comp (continuous_const.add continuous_id)).neg).continuousOn
    have heq_int : ∫ u in a..b, f (-u) = ∫ u in a..b, (-(χ' (-u) / u) - χ (-u) / u ^ 2) * (-Φ (x + u)) := by
      have := intervalIntegral.integral_sub (hf_neg_cont.intervalIntegrable_of_Icc (μ := volume) hab.le)
        (hcont_g.intervalIntegrable_of_Icc (μ := volume) hab.le)
      linarith
    rw [heq_int]
    let bound : ℝ → ℝ := fun u =>
      ((lam * d₁)⁻¹ * |deriv ϱ.toFun ((-1) * u / (lam * d₁))| / u +
       (lam * d₂)⁻¹ * |deriv ϱ.toFun ((-1) * u / (lam * d₂))| / u + 2 / u ^ 2) * M_Φ
    have hcont_b1 : ContinuousOn (fun u => (lam * d₁)⁻¹ * |deriv ϱ.toFun ((-1) * u / (lam * d₁))| / u) (Icc a b) :=
      (continuousOn_const.mul ((ϱ.smooth.continuous_deriv (by simp)).abs.comp
        ((continuous_const.mul continuous_id).div_const _)).continuousOn).div
        continuousOn_id (fun u hu => (lt_of_lt_of_le ha hu.1).ne')
    have hcont_b2 : ContinuousOn (fun u => (lam * d₂)⁻¹ * |deriv ϱ.toFun ((-1) * u / (lam * d₂))| / u) (Icc a b) :=
      (continuousOn_const.mul ((ϱ.smooth.continuous_deriv (by simp)).abs.comp
        ((continuous_const.mul continuous_id).div_const _)).continuousOn).div
        continuousOn_id (fun u hu => (lt_of_lt_of_le ha hu.1).ne')
    have hcont_b3 : ContinuousOn (fun u : ℝ => (2 : ℝ) / u ^ 2) (Icc a b) :=
      continuousOn_const.div (continuousOn_id.pow 2) (fun u hu => pow_ne_zero 2 (lt_of_lt_of_le ha hu.1).ne')
    have hle_b : ∀ u ∈ Icc a b, |(-(χ' (-u) / u) - χ (-u) / u ^ 2) * (-Φ (x + u))| ≤ bound u := by
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
      rw [abs_mul, abs_neg]
      refine mul_le_mul ?_ (hΦ_bdd (x + u)) (abs_nonneg _) (by positivity)
      calc |-(χ' (-u) / u) - χ (-u) / u ^ 2|
          ≤ |-(χ' (-u) / u)| + |χ (-u) / u ^ 2| := abs_sub _ _
        _ = |χ' (-u)| / u + |χ (-u)| / u ^ 2 := by
            rw [abs_neg, abs_div, abs_div, abs_of_pos hu_pos, abs_of_pos (sq_pos_of_pos hu_pos)]
        _ ≤ ((lam * d₁)⁻¹ * |deriv ϱ.toFun ((-1) * u / (lam * d₁))| +
             (lam * d₂)⁻¹ * |deriv ϱ.toFun ((-1) * u / (lam * d₂))|) / u + 2 / u ^ 2 := by
            gcongr
            · dsimp only [χ']
              calc |(lam * d₁)⁻¹ * deriv ϱ.toFun (-u / (lam * d₁)) -
                      (lam * d₂)⁻¹ * deriv ϱ.toFun (-u / (lam * d₂))|
                  ≤ |(lam * d₁)⁻¹ * deriv ϱ.toFun (-u / (lam * d₁))| +
                      |(lam * d₂)⁻¹ * deriv ϱ.toFun (-u / (lam * d₂))| := abs_sub _ _
                _ = (lam * d₁)⁻¹ * |deriv ϱ.toFun ((-1) * u / (lam * d₁))| +
                      (lam * d₂)⁻¹ * |deriv ϱ.toFun ((-1) * u / (lam * d₂))| := by
                    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 (mul_pos hlam hd₁)),
                      abs_of_pos (inv_pos.2 (mul_pos hlam hd₂))]
                    simp only [neg_one_mul]
            · exact hχ_bdd (-u)
        _ = _ := by ring
    have hcont_b12 : ContinuousOn (fun u =>
        (lam * d₁)⁻¹ * |deriv ϱ.toFun ((-1) * u / (lam * d₁))| / u +
        (lam * d₂)⁻¹ * |deriv ϱ.toFun ((-1) * u / (lam * d₂))| / u) (Icc a b) :=
      hcont_b1.add hcont_b2
    have h1 : |∫ u in a..b, (-(χ' (-u) / u) - χ (-u) / u ^ 2) * (-Φ (x + u))| ≤
        ∫ u in a..b, |(-(χ' (-u) / u) - χ (-u) / u ^ 2) * (-Φ (x + u))| :=
      intervalIntegral.abs_integral_le_integral_abs hab.le
    have h2 := intervalIntegral.integral_mono_on hab.le
      (hcont_g.abs.intervalIntegrable_of_Icc (μ := volume) hab.le)
      (((hcont_b12.add hcont_b3).mul continuousOn_const).intervalIntegrable_of_Icc (μ := volume) hab.le)
      hle_b
    have h3 : ∫ u in a..b, bound u =
        ((∫ u in a..b, (lam * d₁)⁻¹ * |deriv ϱ.toFun ((-1) * u / (lam * d₁))| / u) +
         (∫ u in a..b, (lam * d₂)⁻¹ * |deriv ϱ.toFun ((-1) * u / (lam * d₂))| / u) +
         (∫ u in a..b, (2 : ℝ) / u ^ 2)) * M_Φ := by
      dsimp only [bound]
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_add (hcont_b12.intervalIntegrable_of_Icc (μ := volume) hab.le)
          (hcont_b3.intervalIntegrable_of_Icc (μ := volume) hab.le),
        intervalIntegral.integral_add (hcont_b1.intervalIntegrable_of_Icc (μ := volume) hab.le)
          (hcont_b2.intervalIntegrable_of_Icc (μ := volume) hab.le)]
    have hb1 := hint_d_term d₁ hd₁ (-1) (Or.inr rfl)
    have hb2 := hint_d_term d₂ hd₂ (-1) (Or.inr rfl)
    have hsum_le : (∫ u in a..b, (lam * d₁)⁻¹ * |deriv ϱ.toFun ((-1) * u / (lam * d₁))| / u) +
        (∫ u in a..b, (lam * d₂)⁻¹ * |deriv ϱ.toFun ((-1) * u / (lam * d₂))| / u) +
        (∫ u in a..b, (2 : ℝ) / u ^ 2) ≤ (M1 + 4) / lam * (1 / d₁ + 1 / d₂) := by
      calc _ ≤ M1 / (lam * d₁) + M1 / (lam * d₂) + 4 / lam * (1 / d₁ + 1 / d₂) := by linarith [hb1, hb2, hint_sq]
        _ = (M1 + 4) / lam * (1 / d₁ + 1 / d₂) := by field_simp [hlam.ne', hd₁.ne', hd₂.ne']
    calc |∫ u in a..b, (-(χ' (-u) / u) - χ (-u) / u ^ 2) * (-Φ (x + u))|
        ≤ ∫ u in a..b, bound u := h1.trans h2
      _ ≤ ((M1 + 4) / lam * (1 / d₁ + 1 / d₂)) * M_Φ := by
          rw [h3]; exact mul_le_mul_of_nonneg_right hsum_le hM
      _ = (M1 + 4) * (M_Φ / lam) * (1 / d₁ + 1 / d₂) := by ring
  calc |(∫ u in (-b)..(-a), f u) + ∫ u in a..b, f u|
      ≤ |∫ u in (-b)..(-a), f u| + |∫ u in a..b, f u| := abs_add_le _ _
    _ ≤ (M1 + 4) * (M_Φ / lam) * (1 / d₁ + 1 / d₂) +
          (M1 + 4) * (M_Φ / lam) * (1 / d₁ + 1 / d₂) := add_le_add hneg_part hpos_part
    _ = (2 * M1 + 8) * (M_Φ / lam) * (1 / d₁ + 1 / d₂) := by ring

/-- Tail difference bound for the raw `Tcut` integral when `d₁, d₂ ≥ max 1 (4 * R + 1)` and
`x' ↦ ∫ y' in E, q (x', y')` has a bounded antiderivative `Φ_Q`. -/
lemma TcutRaw_diff_le (ϱ : GevreyBump) {E : Set ℝ} (hE_meas : MeasurableSet E)
    {R_E lam R M_q M_Φ : ℝ} (hE_sub : E ⊆ Icc (-R_E) R_E) (hR_E : 0 ≤ R_E)
    (hlam : 0 < lam) (hR : 1 ≤ R) (hMq : 0 ≤ M_q) (hMΦ : 0 ≤ M_Φ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {d₁ d₂ : ℝ} (_hd₁ : max 1 (4 * R + 1) ≤ d₁) (_hd₂ : max 1 (4 * R + 1) ≤ d₂)
        {W q : ℝ × ℝ → ℝ} {Φ_Q : ℝ → ℝ}
        (_hW_cont : ContinuousOn W (univ ×ˢ E)) (_hq_cont : ContinuousOn q (univ ×ˢ E))
        (_hY_bdd : ∀ x, ∀ y ∈ E, |y + W (x, y)| ≤ R)
        (_hq_bdd : ∀ x, ∀ y ∈ E, |q (x, y)| ≤ M_q)
        (_hΦQ : ∀ x, HasDerivAt Φ_Q (∫ y' in E, q (x, y')) x)
        (_hΦQ_bdd : ∀ x, |Φ_Q x| ≤ M_Φ)
        {x y : ℝ} (_hy : y ∈ E)
        (_hint₁ : Integrable (fun x' => ∫ y' in E,
          Gcut ϱ d₁ ((x - x') / lam, y - y' + W (x, y) - W (x', y')) * q (x', y') / lam) volume)
        (_hint₂ : Integrable (fun x' => ∫ y' in E,
          Gcut ϱ d₂ ((x - x') / lam, y - y' + W (x, y) - W (x', y')) * q (x', y') / lam) volume),
        |(∫ x', ∫ y' in E, Gcut ϱ d₁ ((x - x') / lam, y - y' + W (x, y) - W (x', y')) * q (x', y') / lam) -
         (∫ x', ∫ y' in E, Gcut ϱ d₂ ((x - x') / lam, y - y' + W (x, y) - W (x', y')) * q (x', y') / lam)|
          ≤ C * (1 / d₁ + 1 / d₂) := by
  obtain ⟨C_ϱ, hC_ϱ, hIBP⟩ := abs_integral_bump_diff_inv_mul_le ϱ
  let μE : ℝ := 2 * R_E
  have hμE : (volume E).toReal ≤ μE := by
    have h1 : volume E ≤ volume (Icc (-R_E) R_E) := measure_mono hE_sub
    have h2 : volume (Icc (-R_E) R_E) ≠ ⊤ := measure_Icc_lt_top.ne
    calc (volume E).toReal ≤ (volume (Icc (-R_E) R_E)).toReal := ENNReal.toReal_mono h2 h1
      _ = 2 * R_E := by rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  let C : ℝ := (2 * π)⁻¹ * (C_ϱ * (M_Φ / lam) + 16 * R ^ 2 * M_q * μE)
  refine ⟨C, by positivity, fun {d₁ d₂} hd₁ hd₂ {W q} {Φ_Q} hW_cont hq_cont hY_bdd hq_bdd
      hΦQ hΦQ_bdd {x y} hy hint₁ hint₂ => ?_⟩
  have hd₁_ge1 : 1 ≤ d₁ := le_trans (le_max_left _ _) hd₁
  have hd₂_ge1 : 1 ≤ d₂ := le_trans (le_max_left _ _) hd₂
  have hd₁_pos : 0 < d₁ := by linarith
  have hd₂_pos : 0 < d₂ := by linarith
  have hmin_ge1 : 1 ≤ min d₁ d₂ := le_min hd₁_ge1 hd₂_ge1
  let χ : ℝ → ℝ := fun u => ϱ.toFun (u / (lam * d₁)) - ϱ.toFun (u / (lam * d₂))
  let a : ℝ := lam * min d₁ d₂ / 2
  have ha_pos : 0 < a := by positivity
  have hχ_zero_small : ∀ u : ℝ, |u| ≤ a → χ u = 0 := by
    intro u hu
    have h1 : |u / (lam * d₁)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (mul_pos hlam hd₁_pos), div_le_iff₀ (mul_pos hlam hd₁_pos)]
      have : min d₁ d₂ ≤ d₁ := min_le_left _ _; dsimp only [a] at hu; nlinarith
    have h2 : |u / (lam * d₂)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (mul_pos hlam hd₂_pos), div_le_iff₀ (mul_pos hlam hd₂_pos)]
      have : min d₁ d₂ ≤ d₂ := min_le_right _ _; dsimp only [a] at hu; nlinarith
    simp [χ, ϱ.one _ h1, ϱ.one _ h2]
  -- Vertical cutoff is identically 1 for `d₁, d₂ ≥ 4 * R + 1`
  have hϱY : ∀ (d : ℝ), max 1 (4 * R + 1) ≤ d → ∀ (x' y' : ℝ), y' ∈ E →
      ϱ.toFun ((y - y' + W (x, y) - W (x', y')) / d) = 1 := by
    intro d hd x' y' hy'
    have hd_pos : 0 < d := lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) hd)
    have h4R : 4 * R + 1 ≤ d := le_trans (le_max_right _ _) hd
    apply ϱ.one
    rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
    have h1 := hY_bdd x y hy
    have h2 := hY_bdd x' y' hy'
    have htri : |y - y' + W (x, y) - W (x', y')| ≤ |y + W (x, y)| + |y' + W (x', y')| := by
      have : y - y' + W (x, y) - W (x', y') = (y + W (x, y)) - (y' + W (x', y')) := by ring
      rw [this]; exact abs_sub _ _
    linarith
  -- Combine the two integrals and substitute `u = x - x'`
  rw [← MeasureTheory.integral_sub hint₁ hint₂]
  have hshift := MeasureTheory.integral_sub_left_eq_self
    (fun u : ℝ =>
      (∫ y' in E, Gcut ϱ d₁ (u / lam, y - y' + W (x, y) - W (x - u, y')) * q (x - u, y') / lam) -
      (∫ y' in E, Gcut ϱ d₂ (u / lam, y - y' + W (x, y) - W (x - u, y')) * q (x - u, y') / lam))
    volume x
  have hrew : (∫ x' : ℝ,
      ((∫ y' in E, Gcut ϱ d₁ ((x - x') / lam, y - y' + W (x, y) - W (x', y')) * q (x', y') / lam) -
       (∫ y' in E, Gcut ϱ d₂ ((x - x') / lam, y - y' + W (x, y) - W (x', y')) * q (x', y') / lam))) =
      ∫ u : ℝ,
        ((∫ y' in E, Gcut ϱ d₁ (u / lam, y - y' + W (x, y) - W (x - u, y')) * q (x - u, y') / lam) -
         (∫ y' in E, Gcut ϱ d₂ (u / lam, y - y' + W (x, y) - W (x - u, y')) * q (x - u, y') / lam)) := by
    convert hshift using 1
    congr 1; ext x'; simp only [sub_sub_cancel]
  rw [hrew]
  -- Pointwise rewrite of the inner difference using `χ u` and splitting `1/√(r² + Y²) = 1/r + rem`
  let Q : ℝ → ℝ := fun t => ∫ y' in E, q (t, y')
  let rem : ℝ → ℝ := fun u =>
    ∫ y' in E, (1 / √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2) - 1 / |u / lam|) *
      q (x - u, y') / lam
  have hinner_eq : ∀ u : ℝ,
      (∫ y' in E, Gcut ϱ d₁ (u / lam, y - y' + W (x, y) - W (x - u, y')) * q (x - u, y') / lam) -
      (∫ y' in E, Gcut ϱ d₂ (u / lam, y - y' + W (x, y) - W (x - u, y')) * q (x - u, y') / lam) =
      (2 * π)⁻¹ * (χ u * |u|⁻¹ * Q (x - u) + χ u * rem u) := by
    intro u
    by_cases hsm : |u| ≤ a
    · have hχ0 : χ u = 0 := hχ_zero_small u hsm
      have hGeq : ∀ y' ∈ E,
          Gcut ϱ d₁ (u / lam, y - y' + W (x, y) - W (x - u, y')) =
          Gcut ϱ d₂ (u / lam, y - y' + W (x, y) - W (x - u, y')) := by
        intro y' hy'
        have h1 : ϱ.toFun (u / lam / d₁) = ϱ.toFun (u / lam / d₂) := by
          rw [div_div, div_div]
          dsimp only [χ] at hχ0; linarith
        simp only [Gcut, hϱY d₁ hd₁ (x - u) y' hy', hϱY d₂ hd₂ (x - u) y' hy', h1]
      have hsub0 : (∫ y' in E, Gcut ϱ d₁ (u / lam, y - y' + W (x, y) - W (x - u, y')) * q (x - u, y') / lam) =
          ∫ y' in E, Gcut ϱ d₂ (u / lam, y - y' + W (x, y) - W (x - u, y')) * q (x - u, y') / lam :=
        MeasureTheory.setIntegral_congr_fun hE_meas fun y' hy' => by rw [hGeq y' hy']
      rw [hsub0, sub_self, hχ0]; ring
    · push Not at hsm
      have hu_pos : 0 < |u| := lt_trans ha_pos hsm
      have hr_pos : 0 < |u / lam| := by rw [abs_div, abs_of_pos hlam]; positivity
      have hE_fin : volume E ≠ ⊤ := (lt_of_le_of_lt (measure_mono hE_sub) measure_Icc_lt_top).ne
      have hK_cont : ContinuousOn (fun y' => 1 / √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2)) E := by
        have hW' : ContinuousOn (fun y' => W (x - u, y')) E :=
          hW_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩)
        refine continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn
          (continuousOn_const.add (((continuousOn_const.sub continuousOn_id).add continuousOn_const).sub hW' |>.pow 2)))
          fun y' _ => (Real.sqrt_pos.2 (by
            have : 0 < (u / lam) ^ 2 := sq_pos_of_ne_zero (abs_pos.1 hr_pos)
            linarith [sq_nonneg (y - y' + W (x, y) - W (x - u, y'))])).ne'
      have hq'_cont : ContinuousOn (fun y' => q (x - u, y')) E :=
        hq_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩)
      have hG_int : ∀ (d : ℝ), max 1 (4 * R + 1) ≤ d →
          IntegrableOn (fun y' => Gcut ϱ d (u / lam, y - y' + W (x, y) - W (x - u, y')) * q (x - u, y') / lam) E volume := by
        intro d hd
        have hbd : ∀ y' ∈ E, ‖Gcut ϱ d (u / lam, y - y' + W (x, y) - W (x - u, y')) * q (x - u, y') / lam‖ ≤
            (2 * π)⁻¹ * (1 / |u / lam|) * M_q / lam := by
          intro y' hy'
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hlam, abs_mul, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d _)]
          have hGle : Gcut ϱ d (u / lam, y - y' + W (x, y) - W (x - u, y')) ≤ (2 * π)⁻¹ * (1 / |u / lam|) := by
            simp only [Gcut, hϱY d hd (x - u) y' hy', mul_one]
            have hϱ1 : ϱ.toFun (u / lam / d) ≤ 1 := (ϱ.range _).2
            have hsq : |u / lam| ≤ √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2) := by
              calc |u / lam| = √((u / lam) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
                _ ≤ _ := Real.sqrt_le_sqrt (by linarith [sq_nonneg (y - y' + W (x, y) - W (x - u, y'))])
            have hinv : 1 / √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2) ≤ 1 / |u / lam| :=
              one_div_le_one_div_of_le hr_pos hsq
            have hrew_g : ϱ.toFun (u / lam / d) / (2 * π * √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2)) =
                (2 * π)⁻¹ * (ϱ.toFun (u / lam / d) / √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2)) := by
              ring
            rw [hrew_g]
            calc (2 * π)⁻¹ * (ϱ.toFun (u / lam / d) / √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2))
                ≤ (2 * π)⁻¹ * (1 / √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2)) := by
                  gcongr
              _ ≤ (2 * π)⁻¹ * (1 / |u / lam|) := by gcongr
          gcongr; exact hq_bdd (x - u) y' hy'
        have hcont_d : ContinuousOn (fun y' => (2 * π)⁻¹ * (ϱ.toFun (u / lam / d) *
            (1 / √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2))) * q (x - u, y') / lam) E :=
          ((continuousOn_const.mul (continuousOn_const.mul hK_cont)).mul hq'_cont).div_const lam
        have hmeas : AEStronglyMeasurable (fun y' => Gcut ϱ d (u / lam, y - y' + W (x, y) - W (x - u, y')) *
            q (x - u, y') / lam) (volume.restrict E) := by
          refine (hcont_d.aestronglyMeasurable hE_meas).congr ?_
          filter_upwards [ae_restrict_mem hE_meas] with y' hy'
          simp only [Gcut, hϱY d hd (x - u) y' hy', mul_one]; ring
        exact (integrableOn_const (hs := hE_fin)).mono' hmeas
          ((ae_restrict_iff' hE_meas).2 (Filter.Eventually.of_forall hbd))
      rw [← MeasureTheory.integral_sub (hG_int d₁ hd₁) (hG_int d₂ hd₂)]
      have hpt : ∀ y' ∈ E,
          Gcut ϱ d₁ (u / lam, y - y' + W (x, y) - W (x - u, y')) * q (x - u, y') / lam -
          Gcut ϱ d₂ (u / lam, y - y' + W (x, y) - W (x - u, y')) * q (x - u, y') / lam =
          (2 * π)⁻¹ * χ u * (|u|⁻¹ * q (x - u, y') +
            (1 / √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2) - 1 / |u / lam|) *
              q (x - u, y') / lam) := by
        intro y' hy'
        simp only [Gcut, hϱY d₁ hd₁ (x - u) y' hy', hϱY d₂ hd₂ (x - u) y' hy', mul_one]
        have hdiv1 : u / lam / d₁ = u / (lam * d₁) := div_div u lam d₁
        have hdiv2 : u / lam / d₂ = u / (lam * d₂) := div_div u lam d₂
        have habs_lam : 1 / |u / lam| / lam = |u|⁻¹ := by
          rw [abs_div, abs_of_pos hlam]
          field_simp [hu_pos.ne', hlam.ne']
        rw [hdiv1, hdiv2]
        dsimp only [χ]
        have hsplit : 1 / √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2) * q (x - u, y') / lam =
            |u|⁻¹ * q (x - u, y') +
            (1 / √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2) - 1 / |u / lam|) * q (x - u, y') / lam := by
          have : (1 / |u / lam|) * q (x - u, y') / lam = |u|⁻¹ * q (x - u, y') := by
            rw [← habs_lam]; ring
          linarith [show (1 / √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2) - 1 / |u / lam|) *
              q (x - u, y') / lam =
              1 / √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2) * q (x - u, y') / lam -
              (1 / |u / lam|) * q (x - u, y') / lam by ring]
        calc ϱ.toFun (u / (lam * d₁)) / (2 * π * √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2)) *
                q (x - u, y') / lam -
              ϱ.toFun (u / (lam * d₂)) / (2 * π * √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2)) *
                q (x - u, y') / lam
            = (2 * π)⁻¹ * (ϱ.toFun (u / (lam * d₁)) - ϱ.toFun (u / (lam * d₂))) *
                (1 / √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2) * q (x - u, y') / lam) := by ring
          _ = _ := by rw [hsplit]
      rw [MeasureTheory.setIntegral_congr_fun hE_meas hpt, MeasureTheory.integral_const_mul]
      have hint_qE : IntegrableOn (fun y' => q (x - u, y')) E volume :=
        (integrableOn_const (hs := hE_fin) (C := M_q)).mono' (hq'_cont.aestronglyMeasurable hE_meas)
          ((ae_restrict_iff' hE_meas).2 (Filter.Eventually.of_forall fun y' hy' => by
            rw [Real.norm_eq_abs]; exact hq_bdd (x - u) y' hy'))
      have hint_remE : IntegrableOn (fun y' =>
          (1 / √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2) - 1 / |u / lam|) *
            q (x - u, y') / lam) E volume := by
        have hcont_r : ContinuousOn (fun y' =>
            (1 / √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2) - 1 / |u / lam|) *
              q (x - u, y') / lam) E :=
          ((hK_cont.sub continuousOn_const).mul hq'_cont).div_const lam
        refine (integrableOn_const (hs := hE_fin) (C := (4 * R ^ 2 / (2 * |u / lam| ^ 3)) * M_q / lam)).mono'
          (hcont_r.aestronglyMeasurable hE_meas)
          ((ae_restrict_iff' hE_meas).2 (Filter.Eventually.of_forall fun y' hy' => ?_))
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hlam, abs_mul]
        have hrem_le : |1 / √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2) - 1 / (|u / lam|)| ≤
            4 * R ^ 2 / (2 * |u / lam| ^ 3) := by
          have h1 := abs_inv_sqrt_sq_add_sub_inv_le (r := |u / lam|) (Y := y - y' + W (x, y) - W (x - u, y')) hr_pos
          rw [sq_abs] at h1
          have hY2 : (y - y' + W (x, y) - W (x - u, y')) ^ 2 ≤ 4 * R ^ 2 := by
            have htri : |y - y' + W (x, y) - W (x - u, y')| ≤ 2 * R := by
              have hsub : y - y' + W (x, y) - W (x - u, y') = (y + W (x, y)) - (y' + W (x - u, y')) := by ring
              rw [hsub]
              linarith [abs_sub (y + W (x, y)) (y' + W (x - u, y')), hY_bdd x y hy, hY_bdd (x - u) y' hy']
            nlinarith [sq_abs (y - y' + W (x, y) - W (x - u, y')), abs_nonneg (y - y' + W (x, y) - W (x - u, y'))]
          exact h1.trans (div_le_div_of_nonneg_right hY2 (by positivity))
        gcongr; exact hq_bdd (x - u) y' hy'
      rw [MeasureTheory.integral_add (hint_qE.const_mul _) hint_remE,
        MeasureTheory.integral_const_mul]
      dsimp only [Q, rem]
      ring
  simp_rw [hinner_eq]
  -- Continuity of `Q` for `hIBP`
  have hQ_cont : Continuous Q := continuous_iff_continuousAt.2 fun t => by
    have hE_fin : volume E ≠ ⊤ := (lt_of_le_of_lt (measure_mono hE_sub) measure_Icc_lt_top).ne
    refine continuousAt_of_dominated (bound := fun _ => M_q) ?_ ?_ (integrableOn_const (hs := hE_fin)) ?_
    · refine Filter.Eventually.of_forall fun s => ?_
      exact (hq_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y' hy' => ⟨trivial, hy'⟩)).aestronglyMeasurable hE_meas
    · refine Filter.Eventually.of_forall fun s => ?_
      filter_upwards [ae_restrict_mem hE_meas] with y' hy'
      rw [Real.norm_eq_abs]; exact hq_bdd s y' hy'
    · filter_upwards [ae_restrict_mem hE_meas] with y' hy'
      exact (hq_cont.comp_continuous (continuous_id.prodMk continuous_const)
        (fun _ => ⟨trivial, hy'⟩)).continuousAt
  obtain ⟨hint_Q, hle_Q⟩ := hIBP hlam hd₁_pos hd₂_pos hMΦ hQ_cont hΦQ hΦQ_bdd x
  -- Bound and integrability of `χ u * rem u` via `integral_bump_diff_abs_pow_neg_three`
  obtain ⟨hint_u3, hle_u3⟩ := integral_bump_diff_abs_pow_neg_three ϱ hlam hd₁_pos hd₂_pos
  have hrem_pt : ∀ u : ℝ, |χ u * rem u| ≤ 2 * R ^ 2 * lam ^ 2 * M_q * μE * (|χ u| * |u| ^ (-3 : ℤ)) := by
    intro u
    by_cases hsm : |u| ≤ a
    · simp [hχ_zero_small u hsm]
    · push Not at hsm
      have hu_pos : 0 < |u| := lt_trans ha_pos hsm
      have hr_pos : 0 < |u / lam| := by rw [abs_div, abs_of_pos hlam]; positivity
      rw [abs_mul]
      have hrem_le : |rem u| ≤ 2 * R ^ 2 * lam ^ 2 * M_q * μE * |u| ^ (-3 : ℤ) := by
        dsimp only [rem]
        have h1 := MeasureTheory.norm_integral_le_integral_norm
          (f := fun y' => (1 / √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2) - 1 / |u / lam|) *
            q (x - u, y') / lam) (μ := volume.restrict E)
        have hE_fin : volume E ≠ ⊤ := (lt_of_le_of_lt (measure_mono hE_sub) measure_Icc_lt_top).ne
        have hpt_r : ∀ y' ∈ E, ‖(1 / √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2) - 1 / |u / lam|) *
            q (x - u, y') / lam‖ ≤ 2 * R ^ 2 * lam ^ 2 * M_q * |u| ^ (-3 : ℤ) := by
          intro y' hy'
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hlam, abs_mul]
          have hsq_le := abs_inv_sqrt_sq_add_sub_inv_le (r := |u / lam|)
            (Y := y - y' + W (x, y) - W (x - u, y')) hr_pos
          rw [sq_abs] at hsq_le
          have hY2 : (y - y' + W (x, y) - W (x - u, y')) ^ 2 ≤ 4 * R ^ 2 := by
            have htri : |y - y' + W (x, y) - W (x - u, y')| ≤ 2 * R := by
              have hsub : y - y' + W (x, y) - W (x - u, y') = (y + W (x, y)) - (y' + W (x - u, y')) := by ring
              rw [hsub]
              linarith [abs_sub (y + W (x, y)) (y' + W (x - u, y')), hY_bdd x y hy, hY_bdd (x - u) y' hy']
            nlinarith [sq_abs (y - y' + W (x, y) - W (x - u, y')), abs_nonneg (y - y' + W (x, y) - W (x - u, y'))]
          have h1' : |1 / √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2) - 1 / (|u / lam|)| ≤
              2 * R ^ 2 * lam ^ 3 * |u| ^ (-3 : ℤ) := by
            refine hsq_le.trans ((div_le_div_of_nonneg_right hY2 (by positivity)).trans_eq ?_)
            rw [abs_div, abs_of_pos hlam, zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]
            field_simp [hu_pos.ne', hlam.ne']; ring
          calc _ ≤ (2 * R ^ 2 * lam ^ 3 * |u| ^ (-3 : ℤ)) * M_q / lam := by
                gcongr; exact hq_bdd (x - u) y' hy'
            _ = 2 * R ^ 2 * lam ^ 2 * M_q * |u| ^ (-3 : ℤ) := by field_simp [hlam.ne']
        have h2 : ∫ y' in E, ‖(1 / √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2) - 1 / |u / lam|) *
            q (x - u, y') / lam‖ ≤ (volume E).toReal * (2 * R ^ 2 * lam ^ 2 * M_q * |u| ^ (-3 : ℤ)) := by
          calc _ ≤ ∫ _ in E, (2 * R ^ 2 * lam ^ 2 * M_q * |u| ^ (-3 : ℤ)) :=
                MeasureTheory.setIntegral_mono_on ?_ (integrableOn_const (hs := hE_fin)) hE_meas hpt_r
            _ = _ := by rw [MeasureTheory.setIntegral_const, Measure.real_def, smul_eq_mul]
          · have hW' : ContinuousOn (fun y' => W (x - u, y')) E :=
              hW_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩)
            have hq' : ContinuousOn (fun y' => q (x - u, y')) E :=
              hq_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩)
            have hK' : ContinuousOn (fun y' => 1 / √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2)) E :=
              continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn
                (continuousOn_const.add (((continuousOn_const.sub continuousOn_id).add continuousOn_const).sub hW' |>.pow 2)))
                fun y' _ => (Real.sqrt_pos.2 (by
                  have : 0 < (u / lam) ^ 2 := sq_pos_of_ne_zero (abs_pos.1 hr_pos)
                  linarith [sq_nonneg (y - y' + W (x, y) - W (x - u, y'))])).ne'
            have hcont_r : ContinuousOn (fun y' =>
                (1 / √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2) - 1 / |u / lam|) *
                  q (x - u, y') / lam) E := ((hK'.sub continuousOn_const).mul hq').div_const lam
            exact (integrableOn_const (hs := hE_fin) (C := 2 * R ^ 2 * lam ^ 2 * M_q * |u| ^ (-3 : ℤ))).mono'
              (hcont_r.norm.aestronglyMeasurable hE_meas)
              ((ae_restrict_iff' hE_meas).2 (Filter.Eventually.of_forall fun y' hy' => by
                rw [norm_norm]; exact hpt_r y' hy'))
        rw [Real.norm_eq_abs] at h1
        calc |rem u| ≤ (volume E).toReal * (2 * R ^ 2 * lam ^ 2 * M_q * |u| ^ (-3 : ℤ)) := h1.trans h2
          _ ≤ μE * (2 * R ^ 2 * lam ^ 2 * M_q * |u| ^ (-3 : ℤ)) :=
              mul_le_mul_of_nonneg_right hμE (by positivity)
          _ = 2 * R ^ 2 * lam ^ 2 * M_q * μE * |u| ^ (-3 : ℤ) := by ring
      calc |χ u| * |rem u|
          ≤ |χ u| * (2 * R ^ 2 * lam ^ 2 * M_q * μE * |u| ^ (-3 : ℤ)) :=
            mul_le_mul_of_nonneg_left hrem_le (abs_nonneg _)
        _ = 2 * R ^ 2 * lam ^ 2 * M_q * μE * (|χ u| * |u| ^ (-3 : ℤ)) := by ring
  have hint_rem : Integrable (fun u : ℝ => χ u * rem u) volume := by
    have hmeas_rem : AEStronglyMeasurable (fun u : ℝ => χ u * rem u) volume := by
      have hlhs_int : Integrable (fun u : ℝ =>
          (2 * π)⁻¹ * (χ u * |u|⁻¹ * Q (x - u) + χ u * rem u)) volume := by
        have h1 : Integrable (fun u : ℝ =>
            (∫ y' in E, Gcut ϱ d₁ (u / lam, y - y' + W (x, y) - W (x - u, y')) * q (x - u, y') / lam) -
            (∫ y' in E, Gcut ϱ d₂ (u / lam, y - y' + W (x, y) - W (x - u, y')) * q (x - u, y') / lam)) volume := by
          have := (hint₁.sub hint₂).comp_sub_left x
          convert this using 1
          ext u; simp only [Pi.sub_apply, sub_sub_cancel]
        exact h1.congr (Filter.Eventually.of_forall hinner_eq)
      have h2 := (hlhs_int.const_mul (2 * π)).sub hint_Q
      refine h2.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun u => ?_)
      have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
      change 2 * π * ((2 * π)⁻¹ * (χ u * |u|⁻¹ * Q (x - u) + χ u * rem u)) -
          χ u * |u|⁻¹ * Q (x - u) = χ u * rem u
      field_simp [h2pi]; ring
    exact (hint_u3.const_mul (2 * R ^ 2 * lam ^ 2 * M_q * μE)).mono' hmeas_rem
      (Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hrem_pt u)
  have hle_rem : |∫ u : ℝ, χ u * rem u| ≤ 16 * R ^ 2 * M_q * μE * (1 / d₁ + 1 / d₂) := by
    have h1 := MeasureTheory.norm_integral_le_integral_norm (f := fun u : ℝ => χ u * rem u) (μ := volume)
    rw [Real.norm_eq_abs] at h1
    have h2 : ∫ u : ℝ, ‖χ u * rem u‖ ≤
        2 * R ^ 2 * lam ^ 2 * M_q * μE * ∫ u : ℝ, |χ u| * |u| ^ (-3 : ℤ) := by
      rw [← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_mono hint_rem.norm (hint_u3.const_mul _) fun u => by
        rw [Real.norm_eq_abs]; exact hrem_pt u
    have hmin_sq : 1 / (min d₁ d₂) ^ 2 ≤ 1 / d₁ + 1 / d₂ := by
      have h1 : 1 / (min d₁ d₂) ^ 2 ≤ 1 / min d₁ d₂ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
        nlinarith [hmin_ge1]
      have h2 : 1 / min d₁ d₂ ≤ 1 / d₁ + 1 / d₂ := by
        rcases le_total d₁ d₂ with h | h
        · rw [min_eq_left h]; linarith [show 0 ≤ 1 / d₂ by positivity]
        · rw [min_eq_right h]; linarith [show 0 ≤ 1 / d₁ by positivity]
      linarith
    calc |∫ u : ℝ, χ u * rem u|
        ≤ 2 * R ^ 2 * lam ^ 2 * M_q * μE * (8 / (lam ^ 2 * (min d₁ d₂) ^ 2)) :=
          (h1.trans h2).trans (mul_le_mul_of_nonneg_left hle_u3 (by positivity))
      _ = 16 * R ^ 2 * M_q * μE * (1 / (min d₁ d₂) ^ 2) := by
          field_simp [hlam.ne', (lt_min hd₁_pos hd₂_pos).ne']; ring
      _ ≤ 16 * R ^ 2 * M_q * μE * (1 / d₁ + 1 / d₂) :=
          mul_le_mul_of_nonneg_left hmin_sq (by positivity)
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hint_Q hint_rem,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
  calc (2 * π)⁻¹ * |(∫ u : ℝ, χ u * |u|⁻¹ * Q (x - u)) + ∫ u : ℝ, χ u * rem u|
      ≤ (2 * π)⁻¹ * (|∫ u : ℝ, χ u * |u|⁻¹ * Q (x - u)| + |∫ u : ℝ, χ u * rem u|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ ≤ (2 * π)⁻¹ * (C_ϱ * (M_Φ / lam) * (1 / d₁ + 1 / d₂) +
          16 * R ^ 2 * M_q * μE * (1 / d₁ + 1 / d₂)) :=
        mul_le_mul_of_nonneg_left (add_le_add hle_Q hle_rem) (by positivity)
    _ = C * (1 / d₁ + 1 / d₂) := by dsimp only [C]; ring

private lemma continuousOn_setIntegral_bdd {S E : Set ℝ} (hE_meas : MeasurableSet E)
    (hE_fin : volume E ≠ ⊤) {F : ℝ × ℝ → ℝ} (hF_cont : ContinuousOn F (S ×ˢ E))
    (B : ℝ) (hF_bdd : ∀ u ∈ S, ∀ y' ∈ E, |F (u, y')| ≤ B) :
    ContinuousOn (fun u => ∫ y' in E, F (u, y')) S := by
  intro u₀ hu₀
  refine continuousWithinAt_of_dominated (bound := fun _ => B) ?_ ?_
    (integrableOn_const (hs := hE_fin)) ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y' hy' => ⟨hu, hy'⟩)).aestronglyMeasurable hE_meas
  · filter_upwards [self_mem_nhdsWithin] with u hu
    filter_upwards [ae_restrict_mem hE_meas] with y' hy'
    rw [Real.norm_eq_abs]; exact hF_bdd u hu y' hy'
  · filter_upwards [ae_restrict_mem hE_meas] with y' hy'
    have hc : ContinuousOn (fun u : ℝ => F (u, y')) S :=
      hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn (fun u hu => ⟨hu, hy'⟩)
    exact hc u₀ hu₀

private lemma aestronglyMeasurable_of_continuousOn_support {S : Set ℝ} (hS : MeasurableSet S)
    {f : ℝ → ℝ} (hf : ContinuousOn f S) (hsupp : ∀ u, u ∉ S → f u = 0) :
    AEStronglyMeasurable f volume := by
  have hind : S.indicator f = f := by
    ext u; by_cases hu : u ∈ S
    · exact indicator_of_mem hu _
    · rw [indicator_of_notMem hu, hsupp u hu]
  rw [← hind]
  exact (aestronglyMeasurable_indicator_iff hS).2 (hf.aestronglyMeasurable hS)

private def Ktail (lam : ℝ) (W : ℝ × ℝ → ℝ) (y x u y' : ℝ) : ℝ :=
  1 / √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2)

private def FtailDeriv (ϱ : GevreyBump) (E : Set ℝ) (lam d₁ d₂ : ℝ)
    (W W_x q q_x : ℝ × ℝ → ℝ) (y x u : ℝ) : ℝ :=
  if |u| ≤ lam * min d₁ d₂ / 2 then 0 else
    (2 * π)⁻¹ * (ϱ.toFun (u / (lam * d₁)) - ϱ.toFun (u / (lam * d₂))) * ∫ y' in E,
      (Ktail lam W y x u y' * q_x (x - u, y') / lam -
        Ktail lam W y x u y' ^ 3 * (y - y' + W (x, y) - W (x - u, y')) *
          (W_x (x, y) - W_x (x - u, y')) * q (x - u, y') / lam)

private lemma FtailDeriv_meas_and_bdd (ϱ : GevreyBump) {E : Set ℝ} (hE_meas : MeasurableSet E)
    {R_E lam R M_W M_q d₁ d₂ : ℝ} (hE_sub : E ⊆ Icc (-R_E) R_E) (hR_E : 0 ≤ R_E)
    (hlam : 0 < lam) (hR : 1 ≤ R) (hMW : 0 ≤ M_W) (hMq : 0 ≤ M_q)
    (hd₁ : max 1 (4 * R + 1) ≤ d₁) (hd₂ : max 1 (4 * R + 1) ≤ d₂)
    {W W_x q q_x : ℝ × ℝ → ℝ}
    (hW_cont : ContinuousOn W (univ ×ˢ E)) (hWx_cont : ContinuousOn W_x (univ ×ˢ E))
    (hq_cont : ContinuousOn q (univ ×ˢ E)) (hqx_cont : ContinuousOn q_x (univ ×ˢ E))
    (hY_bdd : ∀ x, ∀ y' ∈ E, |y' + W (x, y')| ≤ R)
    (hWx_bdd : ∀ x, ∀ y' ∈ E, |W_x (x, y')| ≤ M_W)
    (hq_bdd : ∀ x, ∀ y' ∈ E, |q (x, y')| ≤ M_q)
    (hqx_bdd : ∀ x, ∀ y' ∈ E, |q_x (x, y')| ≤ M_q)
    {x₀ y : ℝ} (hy : y ∈ E) :
    let a : ℝ := lam * min d₁ d₂ / 2
    let b : ℝ := lam * max d₁ d₂ + 1
    let B_u : ℝ → ℝ := (Icc (-b) b).indicator (fun _ =>
      (2 * π)⁻¹ * 2 * ((lam / a) * M_q / lam + (lam / a) ^ 3 * (2 * R) * (2 * M_W) * M_q / lam) * (2 * R_E))
    AEStronglyMeasurable (fun u => FtailDeriv ϱ E lam d₁ d₂ W W_x q q_x y x₀ u) volume ∧
    ∀ u t : ℝ, ‖FtailDeriv ϱ E lam d₁ d₂ W W_x q q_x y t u‖ ≤ B_u u := by
  let μE : ℝ := 2 * R_E
  have hE_fin : volume E ≠ ⊤ := (lt_of_le_of_lt (measure_mono hE_sub) measure_Icc_lt_top).ne
  have hμE : (volume E).toReal ≤ μE := by
    have h1 : volume E ≤ volume (Icc (-R_E) R_E) := measure_mono hE_sub
    have h2 : volume (Icc (-R_E) R_E) ≠ ⊤ := measure_Icc_lt_top.ne
    calc (volume E).toReal ≤ (volume (Icc (-R_E) R_E)).toReal := ENNReal.toReal_mono h2 h1
      _ = 2 * R_E := by rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hd₁_pos : 0 < d₁ := lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) hd₁)
  have hd₂_pos : 0 < d₂ := lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) hd₂)
  let χ : ℝ → ℝ := fun u => ϱ.toFun (u / (lam * d₁)) - ϱ.toFun (u / (lam * d₂))
  let a : ℝ := lam * min d₁ d₂ / 2
  have ha_pos : 0 < a := by positivity
  let b : ℝ := lam * max d₁ d₂ + 1
  have hχ_zero_small : ∀ u : ℝ, |u| ≤ a → χ u = 0 := by
    intro u hu
    have h1 : |u / (lam * d₁)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (mul_pos hlam hd₁_pos), div_le_iff₀ (mul_pos hlam hd₁_pos)]
      have : min d₁ d₂ ≤ d₁ := min_le_left _ _; dsimp only [a] at hu; nlinarith
    have h2 : |u / (lam * d₂)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (mul_pos hlam hd₂_pos), div_le_iff₀ (mul_pos hlam hd₂_pos)]
      have : min d₁ d₂ ≤ d₂ := min_le_right _ _; dsimp only [a] at hu; nlinarith
    simp [χ, ϱ.one _ h1, ϱ.one _ h2]
  have hχ_zero_big : ∀ u : ℝ, b ≤ |u| → χ u = 0 := by
    intro u hu
    obtain ⟨r, hr, hsupp⟩ := ϱ.support
    have h1 : r ≤ |u / (lam * d₁)| := by
      rw [abs_div, abs_of_pos (mul_pos hlam hd₁_pos)]
      have hle : lam * d₁ ≤ |u| := by have : d₁ ≤ max d₁ d₂ := le_max_left _ _; dsimp only [b] at hu; nlinarith
      have : 1 ≤ |u| / (lam * d₁) := (one_le_div (mul_pos hlam hd₁_pos)).2 hle
      linarith
    have h2 : r ≤ |u / (lam * d₂)| := by
      rw [abs_div, abs_of_pos (mul_pos hlam hd₂_pos)]
      have hle : lam * d₂ ≤ |u| := by have : d₂ ≤ max d₁ d₂ := le_max_right _ _; dsimp only [b] at hu; nlinarith
      have : 1 ≤ |u| / (lam * d₂) := (one_le_div (mul_pos hlam hd₂_pos)).2 hle
      linarith
    simp [χ, hsupp _ h1, hsupp _ h2]
  have hχ_bdd : ∀ u : ℝ, |χ u| ≤ 2 := fun u => by
    have h1 := ϱ.range (u / (lam * d₁))
    have h2 := ϱ.range (u / (lam * d₂))
    dsimp only [χ]; rw [abs_le]; constructor <;> linarith
  have hχ_cont : Continuous χ :=
    (ϱ.smooth.continuous.comp (continuous_id.div_const _)).sub
      (ϱ.smooth.continuous.comp (continuous_id.div_const _))
  let K : ℝ → ℝ → ℝ → ℝ := Ktail lam W y
  let F_in' : ℝ → ℝ → ℝ := FtailDeriv ϱ E lam d₁ d₂ W W_x q q_x y
  let B_u_const : ℝ := (2 * π)⁻¹ * 2 * ((lam / a) * M_q / lam + (lam / a) ^ 3 * (2 * R) * (2 * M_W) * M_q / lam) * μE
  let B_u : ℝ → ℝ := (Icc (-b) b).indicator (fun _ => B_u_const)
  constructor
  · have hcont_on : ContinuousOn (fun u => F_in' x₀ u) (Icc (-b) (-a) ∪ Icc a b) := by
      have hK2 : ContinuousOn (fun p : ℝ × ℝ =>
          K x₀ p.1 p.2 * q_x (x₀ - p.1, p.2) / lam -
          K x₀ p.1 p.2 ^ 3 * (y - p.2 + W (x₀, y) - W (x₀ - p.1, p.2)) *
            (W_x (x₀, y) - W_x (x₀ - p.1, p.2)) * q (x₀ - p.1, p.2) / lam)
          ((Icc (-b) (-a) ∪ Icc a b) ×ˢ E) := by
        have hW_p : ContinuousOn (fun p : ℝ × ℝ => W (x₀ - p.1, p.2)) ((Icc (-b) (-a) ∪ Icc a b) ×ˢ E) :=
          hW_cont.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
            (fun p hp => ⟨trivial, hp.2⟩)
        have hWx_p : ContinuousOn (fun p : ℝ × ℝ => W_x (x₀ - p.1, p.2)) ((Icc (-b) (-a) ∪ Icc a b) ×ˢ E) :=
          hWx_cont.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
            (fun p hp => ⟨trivial, hp.2⟩)
        have hq_p : ContinuousOn (fun p : ℝ × ℝ => q (x₀ - p.1, p.2)) ((Icc (-b) (-a) ∪ Icc a b) ×ˢ E) :=
          hq_cont.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
            (fun p hp => ⟨trivial, hp.2⟩)
        have hqx_p : ContinuousOn (fun p : ℝ × ℝ => q_x (x₀ - p.1, p.2)) ((Icc (-b) (-a) ∪ Icc a b) ×ˢ E) :=
          hqx_cont.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
            (fun p hp => ⟨trivial, hp.2⟩)
        have hK_p : ContinuousOn (fun p : ℝ × ℝ => K x₀ p.1 p.2) ((Icc (-b) (-a) ∪ Icc a b) ×ˢ E) :=
          continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn
            (((continuous_fst.div_const lam).pow 2).continuousOn.add
              ((((continuousOn_const.sub continuousOn_snd).add continuousOn_const).sub hW_p).pow 2)))
            fun p hp => (Real.sqrt_pos.2 (by
              have hu_ne : p.1 ≠ 0 := by
                rcases hp.1 with h1 | h2
                · linarith [h1.2]
                · linarith [h2.1]
              have : 0 < (p.1 / lam) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hu_ne hlam.ne')
              linarith [sq_nonneg (y - p.2 + W (x₀, y) - W (x₀ - p.1, p.2))])).ne'
        exact ((hK_p.mul hqx_p).div_const lam).sub
          ((((((hK_p.pow 3).mul (((continuousOn_const.sub continuousOn_snd).add continuousOn_const).sub hW_p)).mul
            (continuousOn_const.sub hWx_p)).mul hq_p).div_const lam))
      have hint_cont : ContinuousOn (fun u => ∫ y' in E,
          (K x₀ u y' * q_x (x₀ - u, y') / lam -
            K x₀ u y' ^ 3 * (y - y' + W (x₀, y) - W (x₀ - u, y')) *
              (W_x (x₀, y) - W_x (x₀ - u, y')) * q (x₀ - u, y') / lam)) (Icc (-b) (-a) ∪ Icc a b) := by
        refine continuousOn_setIntegral_bdd
          (F := fun p : ℝ × ℝ =>
            K x₀ p.1 p.2 * q_x (x₀ - p.1, p.2) / lam -
            K x₀ p.1 p.2 ^ 3 * (y - p.2 + W (x₀, y) - W (x₀ - p.1, p.2)) *
              (W_x (x₀, y) - W_x (x₀ - p.1, p.2)) * q (x₀ - p.1, p.2) / lam)
          hE_meas hE_fin hK2
          ((lam / a) * M_q / lam + (lam / a) ^ 3 * (2 * R) * (2 * M_W) * M_q / lam) fun u hu y' hy' => ?_
        have hu_ge : a ≤ |u| := by
          rcases hu with h1 | h2
          · rw [abs_of_neg (by linarith [h1.2])]; linarith [h1.2]
          · rw [abs_of_pos (by linarith [h2.1])]; linarith [h2.1]
        have hr_ge : a / lam ≤ |u / lam| := by
          rw [abs_div, abs_of_pos hlam]; exact div_le_div_of_nonneg_right hu_ge hlam.le
        have hKle : K x₀ u y' ≤ lam / a := by
          have hsq : |u / lam| ≤ √((u / lam) ^ 2 + (y - y' + W (x₀, y) - W (x₀ - u, y')) ^ 2) := by
            calc |u / lam| = √((u / lam) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
              _ ≤ _ := Real.sqrt_le_sqrt (by linarith [sq_nonneg (y - y' + W (x₀, y) - W (x₀ - u, y'))])
          calc K x₀ u y' ≤ 1 / |u / lam| := one_div_le_one_div_of_le (lt_of_lt_of_le (by positivity) hr_ge) hsq
            _ ≤ 1 / (a / lam) := one_div_le_one_div_of_le (by positivity) hr_ge
            _ = lam / a := by field_simp [hlam.ne', ha_pos.ne']
        have hYle : |y - y' + W (x₀, y) - W (x₀ - u, y')| ≤ 2 * R := by
          have hsub : y - y' + W (x₀, y) - W (x₀ - u, y') = (y + W (x₀, y)) - (y' + W (x₀ - u, y')) := by ring
          rw [hsub]; linarith [abs_sub (y + W (x₀, y)) (y' + W (x₀ - u, y')), hY_bdd x₀ y hy, hY_bdd (x₀ - u) y' hy']
        have hWxle : |W_x (x₀, y) - W_x (x₀ - u, y')| ≤ 2 * M_W := by
          linarith [abs_sub (W_x (x₀, y)) (W_x (x₀ - u, y')), hWx_bdd x₀ y hy, hWx_bdd (x₀ - u) y' hy']
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_div, abs_of_pos hlam, abs_mul, abs_of_nonneg (by dsimp only [K, Ktail]; positivity)]
          exact div_le_div_of_nonneg_right
            (mul_le_mul hKle (hqx_bdd (x₀ - u) y' hy') (abs_nonneg _) (by positivity)) hlam.le
        · rw [abs_div, abs_of_pos hlam, abs_mul, abs_mul, abs_mul, abs_pow,
            abs_of_nonneg (by dsimp only [K, Ktail]; positivity)]
          have hK3 : K x₀ u y' ^ 3 ≤ (lam / a) ^ 3 :=
            pow_le_pow_left₀ (by dsimp only [K, Ktail]; positivity) hKle 3
          have h12 : K x₀ u y' ^ 3 * |y - y' + W (x₀, y) - W (x₀ - u, y')| ≤ (lam / a) ^ 3 * (2 * R) :=
            mul_le_mul hK3 hYle (abs_nonneg _) (by positivity)
          have h123 : K x₀ u y' ^ 3 * |y - y' + W (x₀, y) - W (x₀ - u, y')| * |W_x (x₀, y) - W_x (x₀ - u, y')| ≤
              (lam / a) ^ 3 * (2 * R) * (2 * M_W) :=
            mul_le_mul h12 hWxle (abs_nonneg _) (by positivity)
          exact div_le_div_of_nonneg_right
            (mul_le_mul h123 (hq_bdd (x₀ - u) y' hy') (abs_nonneg _) (by positivity)) hlam.le
      exact ((continuousOn_const.mul hχ_cont.continuousOn).mul hint_cont).congr fun u _ => by
        dsimp only [F_in', FtailDeriv]
        split_ifs with hsm
        · have h0 : χ u = 0 := hχ_zero_small u hsm
          simp [h0]
        · rfl
    refine aestronglyMeasurable_of_continuousOn_support (measurableSet_Icc.union measurableSet_Icc)
      hcont_on fun u hu => ?_
    simp only [mem_union, mem_Icc, not_or] at hu
    dsimp only [F_in', FtailDeriv]
    split_ifs with hsm
    · rfl
    · push Not at hsm
      by_cases hbg : b ≤ |u|
      · have h0 : ϱ.toFun (u / (lam * d₁)) - ϱ.toFun (u / (lam * d₂)) = 0 := hχ_zero_big u hbg
        simp [h0]
      · push Not at hbg
        rcases le_total 0 u with h0 | h0
        · rw [abs_of_nonneg h0] at hsm hbg; exact absurd ⟨hsm.le, hbg.le⟩ hu.2
        · rw [abs_of_nonpos h0] at hsm hbg; dsimp only [a] at hu; exact absurd ⟨by linarith, by linarith⟩ hu.1
  · intro u t
    by_cases hmem : u ∈ Icc (-b) b
    · rw [indicator_of_mem hmem]
      dsimp only [F_in', FtailDeriv]
      split_ifs with hsm
      · rw [norm_zero]; positivity
      · push Not at hsm
        have hr_ge : a / lam ≤ |u / lam| := by
          rw [abs_div, abs_of_pos hlam]; exact div_le_div_of_nonneg_right hsm.le hlam.le
        have hKle : ∀ y', K t u y' ≤ lam / a := fun y' => by
          have hsq : |u / lam| ≤ √((u / lam) ^ 2 + (y - y' + W (t, y) - W (t - u, y')) ^ 2) := by
            calc |u / lam| = √((u / lam) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
              _ ≤ _ := Real.sqrt_le_sqrt (by linarith [sq_nonneg (y - y' + W (t, y) - W (t - u, y'))])
          calc K t u y' ≤ 1 / |u / lam| := one_div_le_one_div_of_le (lt_of_lt_of_le (by positivity) hr_ge) hsq
            _ ≤ 1 / (a / lam) := one_div_le_one_div_of_le (by positivity) hr_ge
            _ = lam / a := by field_simp [hlam.ne', ha_pos.ne']
        have hpt : ∀ y' ∈ E, ‖K t u y' * q_x (t - u, y') / lam -
            K t u y' ^ 3 * (y - y' + W (t, y) - W (t - u, y')) *
              (W_x (t, y) - W_x (t - u, y')) * q (t - u, y') / lam‖ ≤
            (lam / a) * M_q / lam + (lam / a) ^ 3 * (2 * R) * (2 * M_W) * M_q / lam := fun y' hy' => by
          have hYle : |y - y' + W (t, y) - W (t - u, y')| ≤ 2 * R := by
            have hsub : y - y' + W (t, y) - W (t - u, y') = (y + W (t, y)) - (y' + W (t - u, y')) := by ring
            rw [hsub]; linarith [abs_sub (y + W (t, y)) (y' + W (t - u, y')), hY_bdd t y hy, hY_bdd (t - u) y' hy']
          have hWxle : |W_x (t, y) - W_x (t - u, y')| ≤ 2 * M_W := by
            linarith [abs_sub (W_x (t, y)) (W_x (t - u, y')), hWx_bdd t y hy, hWx_bdd (t - u) y' hy']
          rw [Real.norm_eq_abs]
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · rw [abs_div, abs_of_pos hlam, abs_mul, abs_of_nonneg (by dsimp only [K, Ktail]; positivity)]
            exact div_le_div_of_nonneg_right
              (mul_le_mul (hKle y') (hqx_bdd (t - u) y' hy') (abs_nonneg _) (by positivity)) hlam.le
          · rw [abs_div, abs_of_pos hlam, abs_mul, abs_mul, abs_mul, abs_pow,
              abs_of_nonneg (by dsimp only [K, Ktail]; positivity)]
            have hK3 : K t u y' ^ 3 ≤ (lam / a) ^ 3 :=
              pow_le_pow_left₀ (by dsimp only [K, Ktail]; positivity) (hKle y') 3
            have h12 : K t u y' ^ 3 * |y - y' + W (t, y) - W (t - u, y')| ≤ (lam / a) ^ 3 * (2 * R) :=
              mul_le_mul hK3 hYle (abs_nonneg _) (by positivity)
            have h123 : K t u y' ^ 3 * |y - y' + W (t, y) - W (t - u, y')| * |W_x (t, y) - W_x (t - u, y')| ≤
                (lam / a) ^ 3 * (2 * R) * (2 * M_W) :=
              mul_le_mul h12 hWxle (abs_nonneg _) (by positivity)
            exact div_le_div_of_nonneg_right
              (mul_le_mul h123 (hq_bdd (t - u) y' hy') (abs_nonneg _) (by positivity)) hlam.le
        have hint_n : IntegrableOn (fun y' => ‖K t u y' * q_x (t - u, y') / lam -
            K t u y' ^ 3 * (y - y' + W (t, y) - W (t - u, y')) *
              (W_x (t, y) - W_x (t - u, y')) * q (t - u, y') / lam‖) E volume := by
          have hW' : ContinuousOn (fun y' => W (t - u, y')) E :=
            hW_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩)
          have hWx' : ContinuousOn (fun y' => W_x (t - u, y')) E :=
            hWx_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩)
          have hq' : ContinuousOn (fun y' => q (t - u, y')) E :=
            hq_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩)
          have hqx' : ContinuousOn (fun y' => q_x (t - u, y')) E :=
            hqx_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩)
          have hK' : ContinuousOn (fun y' => K t u y') E :=
            continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn
              (continuousOn_const.add (((continuousOn_const.sub continuousOn_id).add continuousOn_const).sub hW' |>.pow 2)))
              fun y' _ => (Real.sqrt_pos.2 (by
                have : 0 < (u / lam) ^ 2 := sq_pos_of_ne_zero (div_ne_zero (abs_pos.1 (lt_trans ha_pos hsm)) hlam.ne')
                linarith [sq_nonneg (y - y' + W (t, y) - W (t - u, y'))])).ne'
          exact (integrableOn_const (hs := hE_fin) (C := (lam / a) * M_q / lam +
            (lam / a) ^ 3 * (2 * R) * (2 * M_W) * M_q / lam)).mono'
            (((((hK'.mul hqx').div_const lam).sub
              ((((((hK'.pow 3).mul (((continuousOn_const.sub continuousOn_id).add continuousOn_const).sub hW')).mul
                (continuousOn_const.sub hWx')).mul hq').div_const lam))).norm).aestronglyMeasurable hE_meas)
            ((ae_restrict_iff' hE_meas).2 (Filter.Eventually.of_forall fun y' hy' => by
              rw [norm_norm]; exact hpt y' hy'))
        have hnorm_in : ‖∫ y' in E, (K t u y' * q_x (t - u, y') / lam -
            K t u y' ^ 3 * (y - y' + W (t, y) - W (t - u, y')) *
              (W_x (t, y) - W_x (t - u, y')) * q (t - u, y') / lam)‖ ≤
            ((lam / a) * M_q / lam + (lam / a) ^ 3 * (2 * R) * (2 * M_W) * M_q / lam) * μE := by
          have h1 := MeasureTheory.norm_integral_le_integral_norm
            (f := fun y' => K t u y' * q_x (t - u, y') / lam -
              K t u y' ^ 3 * (y - y' + W (t, y) - W (t - u, y')) *
                (W_x (t, y) - W_x (t - u, y')) * q (t - u, y') / lam) (μ := volume.restrict E)
          calc _ ≤ ∫ _ in E, ((lam / a) * M_q / lam + (lam / a) ^ 3 * (2 * R) * (2 * M_W) * M_q / lam) :=
                h1.trans (MeasureTheory.setIntegral_mono_on hint_n (integrableOn_const (hs := hE_fin)) hE_meas hpt)
            _ = (volume E).toReal * ((lam / a) * M_q / lam + (lam / a) ^ 3 * (2 * R) * (2 * M_W) * M_q / lam) := by
                rw [MeasureTheory.setIntegral_const, Measure.real_def, smul_eq_mul]
            _ ≤ μE * ((lam / a) * M_q / lam + (lam / a) ^ 3 * (2 * R) * (2 * M_W) * M_q / lam) :=
                mul_le_mul_of_nonneg_right hμE (by positivity)
            _ = _ := by ring
        rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹), Real.norm_eq_abs]
        calc (2 * π)⁻¹ * |χ u| * ‖∫ y' in E, _‖
            ≤ (2 * π)⁻¹ * 2 * (((lam / a) * M_q / lam + (lam / a) ^ 3 * (2 * R) * (2 * M_W) * M_q / lam) * μE) := by
              gcongr; exact hχ_bdd u
          _ = B_u_const := by dsimp only [B_u_const]; ring
    · rw [indicator_of_notMem hmem]
      have hbg : b ≤ |u| := by by_contra hlt; push Not at hlt; exact hmem (abs_le.1 hlt.le)
      dsimp only [F_in', FtailDeriv]; split_ifs
      · simp
      · have h0 : ϱ.toFun (u / (lam * d₁)) - ϱ.toFun (u / (lam * d₂)) = 0 := hχ_zero_big u hbg
        simp [h0]

private lemma TcutRaw_diff_hasDerivAt (ϱ : GevreyBump) {E : Set ℝ} (hE_meas : MeasurableSet E)
    {R_E lam R M_W M_q d₁ d₂ : ℝ} (hE_sub : E ⊆ Icc (-R_E) R_E) (hR_E : 0 ≤ R_E)
    (hlam : 0 < lam) (hR : 1 ≤ R) (hMW : 0 ≤ M_W) (hMq : 0 ≤ M_q)
    (hd₁ : max 1 (4 * R + 1) ≤ d₁) (hd₂ : max 1 (4 * R + 1) ≤ d₂)
    {W W_x q q_x : ℝ × ℝ → ℝ}
    (hW_cont : ContinuousOn W (univ ×ˢ E)) (hWx_cont : ContinuousOn W_x (univ ×ˢ E))
    (hq_cont : ContinuousOn q (univ ×ˢ E)) (hqx_cont : ContinuousOn q_x (univ ×ˢ E))
    (hW_deriv : ∀ y' ∈ E, ∀ x, HasDerivAt (fun t => W (t, y')) (W_x (x, y')) x)
    (hq_deriv : ∀ y' ∈ E, ∀ x, HasDerivAt (fun t => q (t, y')) (q_x (x, y')) x)
    (hY_bdd : ∀ x, ∀ y' ∈ E, |y' + W (x, y')| ≤ R)
    (hWx_bdd : ∀ x, ∀ y' ∈ E, |W_x (x, y')| ≤ M_W)
    (hq_bdd : ∀ x, ∀ y' ∈ E, |q (x, y')| ≤ M_q)
    (hqx_bdd : ∀ x, ∀ y' ∈ E, |q_x (x, y')| ≤ M_q)
    {x₀ y : ℝ} (hy : y ∈ E)
    (hint₁ : ∀ x, Integrable (fun x' => ∫ y' in E,
      Gcut ϱ d₁ ((x - x') / lam, y - y' + W (x, y) - W (x', y')) * q (x', y') / lam) volume)
    (hint₂ : ∀ x, Integrable (fun x' => ∫ y' in E,
      Gcut ϱ d₂ ((x - x') / lam, y - y' + W (x, y) - W (x', y')) * q (x', y') / lam) volume) :
    Integrable (fun u => FtailDeriv ϱ E lam d₁ d₂ W W_x q q_x y x₀ u) volume ∧
    HasDerivAt (fun x =>
      (∫ x', ∫ y' in E, Gcut ϱ d₁ ((x - x') / lam, y - y' + W (x, y) - W (x', y')) * q (x', y') / lam) -
      (∫ x', ∫ y' in E, Gcut ϱ d₂ ((x - x') / lam, y - y' + W (x, y) - W (x', y')) * q (x', y') / lam))
      (∫ u : ℝ, FtailDeriv ϱ E lam d₁ d₂ W W_x q q_x y x₀ u) x₀ := by
  let μE : ℝ := 2 * R_E
  have hE_fin : volume E ≠ ⊤ := (lt_of_le_of_lt (measure_mono hE_sub) measure_Icc_lt_top).ne
  have hμE : (volume E).toReal ≤ μE := by
    have h1 : volume E ≤ volume (Icc (-R_E) R_E) := measure_mono hE_sub
    have h2 : volume (Icc (-R_E) R_E) ≠ ⊤ := measure_Icc_lt_top.ne
    calc (volume E).toReal ≤ (volume (Icc (-R_E) R_E)).toReal := ENNReal.toReal_mono h2 h1
      _ = 2 * R_E := by rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hd₁_ge1 : 1 ≤ d₁ := le_trans (le_max_left _ _) hd₁
  have hd₂_ge1 : 1 ≤ d₂ := le_trans (le_max_left _ _) hd₂
  have hd₁_pos : 0 < d₁ := by linarith
  have hd₂_pos : 0 < d₂ := by linarith
  have hmin_ge1 : 1 ≤ min d₁ d₂ := le_min hd₁_ge1 hd₂_ge1
  let χ : ℝ → ℝ := fun u => ϱ.toFun (u / (lam * d₁)) - ϱ.toFun (u / (lam * d₂))
  let a : ℝ := lam * min d₁ d₂ / 2
  have ha_pos : 0 < a := by positivity
  let b : ℝ := lam * max d₁ d₂ + 1
  have hab : a < b := by
    have hmin_pos : 0 < min d₁ d₂ := lt_min hd₁_pos hd₂_pos
    have hle : min d₁ d₂ ≤ max d₁ d₂ := min_le_max
    dsimp only [a, b]; nlinarith
  have hχ_zero_small : ∀ u : ℝ, |u| ≤ a → χ u = 0 := by
    intro u hu
    have h1 : |u / (lam * d₁)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (mul_pos hlam hd₁_pos), div_le_iff₀ (mul_pos hlam hd₁_pos)]
      have : min d₁ d₂ ≤ d₁ := min_le_left _ _; dsimp only [a] at hu; nlinarith
    have h2 : |u / (lam * d₂)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (mul_pos hlam hd₂_pos), div_le_iff₀ (mul_pos hlam hd₂_pos)]
      have : min d₁ d₂ ≤ d₂ := min_le_right _ _; dsimp only [a] at hu; nlinarith
    simp [χ, ϱ.one _ h1, ϱ.one _ h2]
  have hχ_zero_big : ∀ u : ℝ, b ≤ |u| → χ u = 0 := by
    intro u hu
    obtain ⟨r, hr, hsupp⟩ := ϱ.support
    have h1 : r ≤ |u / (lam * d₁)| := by
      rw [abs_div, abs_of_pos (mul_pos hlam hd₁_pos)]
      have hle : lam * d₁ ≤ |u| := by have : d₁ ≤ max d₁ d₂ := le_max_left _ _; dsimp only [b] at hu; nlinarith
      have : 1 ≤ |u| / (lam * d₁) := (one_le_div (mul_pos hlam hd₁_pos)).2 hle
      linarith
    have h2 : r ≤ |u / (lam * d₂)| := by
      rw [abs_div, abs_of_pos (mul_pos hlam hd₂_pos)]
      have hle : lam * d₂ ≤ |u| := by have : d₂ ≤ max d₁ d₂ := le_max_right _ _; dsimp only [b] at hu; nlinarith
      have : 1 ≤ |u| / (lam * d₂) := (one_le_div (mul_pos hlam hd₂_pos)).2 hle
      linarith
    simp [χ, hsupp _ h1, hsupp _ h2]
  have hχ_bdd : ∀ u : ℝ, |χ u| ≤ 2 := fun u => by
    have h1 := ϱ.range (u / (lam * d₁))
    have h2 := ϱ.range (u / (lam * d₂))
    dsimp only [χ]; rw [abs_le]; constructor <;> linarith
  have hχ_cont : Continuous χ :=
    (ϱ.smooth.continuous.comp (continuous_id.div_const _)).sub
      (ϱ.smooth.continuous.comp (continuous_id.div_const _))
  -- Vertical cutoff is 1 everywhere for `d ≥ max 1 (4 * R + 1)`
  have hϱY : ∀ (d : ℝ), max 1 (4 * R + 1) ≤ d → ∀ (x x' y' : ℝ), y' ∈ E →
      ϱ.toFun ((y - y' + W (x, y) - W (x', y')) / d) = 1 := by
    intro d hd x x' y' hy'
    have hd_pos : 0 < d := lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) hd)
    have h4R : 4 * R + 1 ≤ d := le_trans (le_max_right _ _) hd
    apply ϱ.one
    rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
    have h1 := hY_bdd x y hy
    have h2 := hY_bdd x' y' hy'
    have htri : |y - y' + W (x, y) - W (x', y')| ≤ |y + W (x, y)| + |y' + W (x', y')| := by
      have : y - y' + W (x, y) - W (x', y') = (y + W (x, y)) - (y' + W (x', y')) := by ring
      rw [this]; exact abs_sub _ _
    linarith
  -- Smooth kernel `K` and its `x`-derivative `K'` on `|u| > a`
  let K : ℝ → ℝ → ℝ → ℝ := Ktail lam W y
  let F_in : ℝ → ℝ → ℝ := fun x u =>
    if |u| ≤ a then 0 else (2 * π)⁻¹ * χ u * ∫ y' in E, K x u y' * q (x - u, y') / lam
  let F_in' : ℝ → ℝ → ℝ := FtailDeriv ϱ E lam d₁ d₂ W W_x q q_x y
  -- Rewrite the difference of `TcutRaw` as `∫ u, F_in x u` for every `x`
  have hdiff_eq : ∀ x : ℝ,
      (∫ x', ∫ y' in E, Gcut ϱ d₁ ((x - x') / lam, y - y' + W (x, y) - W (x', y')) * q (x', y') / lam) -
      (∫ x', ∫ y' in E, Gcut ϱ d₂ ((x - x') / lam, y - y' + W (x, y) - W (x', y')) * q (x', y') / lam) =
      ∫ u : ℝ, F_in x u := by
    intro x
    rw [← MeasureTheory.integral_sub (hint₁ x) (hint₂ x)]
    have hshift := MeasureTheory.integral_sub_left_eq_self
      (fun u : ℝ =>
        (∫ y' in E, Gcut ϱ d₁ (u / lam, y - y' + W (x, y) - W (x - u, y')) * q (x - u, y') / lam) -
        (∫ y' in E, Gcut ϱ d₂ (u / lam, y - y' + W (x, y) - W (x - u, y')) * q (x - u, y') / lam))
      volume x
    have hrew : (∫ x' : ℝ,
        ((∫ y' in E, Gcut ϱ d₁ ((x - x') / lam, y - y' + W (x, y) - W (x', y')) * q (x', y') / lam) -
         (∫ y' in E, Gcut ϱ d₂ ((x - x') / lam, y - y' + W (x, y) - W (x', y')) * q (x', y') / lam))) =
        ∫ u : ℝ,
          ((∫ y' in E, Gcut ϱ d₁ (u / lam, y - y' + W (x, y) - W (x - u, y')) * q (x - u, y') / lam) -
           (∫ y' in E, Gcut ϱ d₂ (u / lam, y - y' + W (x, y) - W (x - u, y')) * q (x - u, y') / lam)) := by
      convert hshift using 1
      congr 1; ext x'; simp only [sub_sub_cancel]
    rw [hrew]
    congr 1; ext u
    dsimp only [F_in]
    split_ifs with hsm
    · have hχ0 : χ u = 0 := hχ_zero_small u hsm
      have hGeq : ∀ y' ∈ E,
          Gcut ϱ d₁ (u / lam, y - y' + W (x, y) - W (x - u, y')) =
          Gcut ϱ d₂ (u / lam, y - y' + W (x, y) - W (x - u, y')) := by
        intro y' hy'
        have h1 : ϱ.toFun (u / lam / d₁) = ϱ.toFun (u / lam / d₂) := by
          rw [div_div, div_div]; dsimp only [χ] at hχ0; linarith
        simp only [Gcut, hϱY d₁ hd₁ x (x - u) y' hy', hϱY d₂ hd₂ x (x - u) y' hy', h1]
      have hsub0 : (∫ y' in E, Gcut ϱ d₁ (u / lam, y - y' + W (x, y) - W (x - u, y')) * q (x - u, y') / lam) =
          ∫ y' in E, Gcut ϱ d₂ (u / lam, y - y' + W (x, y) - W (x - u, y')) * q (x - u, y') / lam :=
        MeasureTheory.setIntegral_congr_fun hE_meas fun y' hy' => by rw [hGeq y' hy']
      linarith
    · push Not at hsm
      have hu_pos : 0 < |u| := lt_trans ha_pos hsm
      have hr_pos : 0 < |u / lam| := by rw [abs_div, abs_of_pos hlam]; positivity
      have hK_cont : ContinuousOn (fun y' => K x u y') E := by
        have hW' : ContinuousOn (fun y' => W (x - u, y')) E :=
          hW_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩)
        exact continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn
          (continuousOn_const.add (((continuousOn_const.sub continuousOn_id).add continuousOn_const).sub hW' |>.pow 2)))
          fun y' _ => (Real.sqrt_pos.2 (by
            have : 0 < (u / lam) ^ 2 := sq_pos_of_ne_zero (abs_pos.1 hr_pos)
            linarith [sq_nonneg (y - y' + W (x, y) - W (x - u, y'))])).ne'
      have hq'_cont : ContinuousOn (fun y' => q (x - u, y')) E :=
        hq_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩)
      have hG_int : ∀ (d : ℝ), max 1 (4 * R + 1) ≤ d →
          IntegrableOn (fun y' => Gcut ϱ d (u / lam, y - y' + W (x, y) - W (x - u, y')) * q (x - u, y') / lam) E volume := by
        intro d hd
        have hcont_d : ContinuousOn (fun y' => (2 * π)⁻¹ * (ϱ.toFun (u / lam / d) * K x u y') * q (x - u, y') / lam) E :=
          ((continuousOn_const.mul (continuousOn_const.mul hK_cont)).mul hq'_cont).div_const lam
        have hmeas : AEStronglyMeasurable (fun y' => Gcut ϱ d (u / lam, y - y' + W (x, y) - W (x - u, y')) *
            q (x - u, y') / lam) (volume.restrict E) := by
          refine (hcont_d.aestronglyMeasurable hE_meas).congr ?_
          filter_upwards [ae_restrict_mem hE_meas] with y' hy'
          simp only [Gcut, K, Ktail, hϱY d hd x (x - u) y' hy', mul_one]; ring
        refine (integrableOn_const (hs := hE_fin) (C := (2 * π)⁻¹ * (1 / |u / lam|) * M_q / lam)).mono' hmeas
          ((ae_restrict_iff' hE_meas).2 (Filter.Eventually.of_forall fun y' hy' => ?_))
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hlam, abs_mul, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d _)]
        have hGle : Gcut ϱ d (u / lam, y - y' + W (x, y) - W (x - u, y')) ≤ (2 * π)⁻¹ * (1 / |u / lam|) := by
          simp only [Gcut, hϱY d hd x (x - u) y' hy', mul_one]
          have hϱ1 : ϱ.toFun (u / lam / d) ≤ 1 := (ϱ.range _).2
          have hsq : |u / lam| ≤ √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2) := by
            calc |u / lam| = √((u / lam) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
              _ ≤ _ := Real.sqrt_le_sqrt (by linarith [sq_nonneg (y - y' + W (x, y) - W (x - u, y'))])
          have hinv : 1 / √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2) ≤ 1 / |u / lam| :=
            one_div_le_one_div_of_le hr_pos hsq
          have hrew_g : ϱ.toFun (u / lam / d) / (2 * π * √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2)) =
              (2 * π)⁻¹ * (ϱ.toFun (u / lam / d) / √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2)) := by
            ring
          rw [hrew_g]
          calc _ ≤ (2 * π)⁻¹ * (1 / √((u / lam) ^ 2 + (y - y' + W (x, y) - W (x - u, y')) ^ 2)) := by gcongr
            _ ≤ (2 * π)⁻¹ * (1 / |u / lam|) := by gcongr
        gcongr; exact hq_bdd (x - u) y' hy'
      rw [← MeasureTheory.integral_sub (hG_int d₁ hd₁) (hG_int d₂ hd₂), ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun hE_meas fun y' hy' => ?_
      simp only [Gcut, K, Ktail, χ, hϱY d₁ hd₁ x (x - u) y' hy', hϱY d₂ hd₂ x (x - u) y' hy', mul_one, div_div]
      ring
  -- Pointwise `HasDerivAt` of `x ↦ F_in x u` for every `u` and `x`
  have hF_in_deriv : ∀ u x : ℝ, HasDerivAt (fun t => F_in t u) (F_in' x u) x := by
    intro u x
    dsimp only [F_in, F_in', FtailDeriv, a, χ]
    split_ifs with hsm
    · exact hasDerivAt_const x (0 : ℝ)
    · push Not at hsm
      have hu_pos : 0 < |u| := lt_trans ha_pos hsm
      have hr_pos : 0 < |u / lam| := by rw [abs_div, abs_of_pos hlam]; positivity
      have hK_le : ∀ t y', 0 ≤ K t u y' ∧ K t u y' ≤ 1 / |u / lam| := fun t y' => by
        have hsq : |u / lam| ≤ √((u / lam) ^ 2 + (y - y' + W (t, y) - W (t - u, y')) ^ 2) := by
          calc |u / lam| = √((u / lam) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
            _ ≤ _ := Real.sqrt_le_sqrt (by linarith [sq_nonneg (y - y' + W (t, y) - W (t - u, y'))])
        exact ⟨by dsimp only [K, Ktail]; positivity, one_div_le_one_div_of_le hr_pos hsq⟩
      have hpt_deriv : ∀ y' ∈ E, ∀ t : ℝ,
          HasDerivAt (fun s => K s u y' * q (s - u, y') / lam)
            (K t u y' * q_x (t - u, y') / lam -
              K t u y' ^ 3 * (y - y' + W (t, y) - W (t - u, y')) *
                (W_x (t, y) - W_x (t - u, y')) * q (t - u, y') / lam) t := by
        intro y' hy' t
        have hW1 : HasDerivAt (fun s => W (s, y)) (W_x (t, y)) t := hW_deriv y hy t
        have hW2 : HasDerivAt (fun s => W (s - u, y')) (W_x (t - u, y')) t := by
          have hs : HasDerivAt (fun s : ℝ => s - u) 1 t := (hasDerivAt_id t).sub_const u
          simpa [Function.comp_def] using (hW_deriv y' hy' (t - u)).comp t hs
        have hY_d : HasDerivAt (fun s => y - y' + W (s, y) - W (s - u, y')) (W_x (t, y) - W_x (t - u, y')) t := by
          have h1 := (hasDerivAt_const t (y - y')).add hW1
          rw [zero_add] at h1
          exact h1.sub hW2
        have hsq_pos : 0 < (u / lam) ^ 2 + (y - y' + W (t, y) - W (t - u, y')) ^ 2 := by
          have : 0 < (u / lam) ^ 2 := sq_pos_of_ne_zero (abs_pos.1 hr_pos)
          linarith [sq_nonneg (y - y' + W (t, y) - W (t - u, y'))]
        have hrad_d : HasDerivAt (fun s => (u / lam) ^ 2 + (y - y' + W (s, y) - W (s - u, y')) ^ 2)
            (2 * (y - y' + W (t, y) - W (t - u, y')) * (W_x (t, y) - W_x (t - u, y'))) t := by
          have h := (hasDerivAt_const t ((u / lam) ^ 2)).add (hY_d.pow 2)
          rw [zero_add, pow_one] at h
          exact h
        have hsqrt_d : HasDerivAt (fun s => √((u / lam) ^ 2 + (y - y' + W (s, y) - W (s - u, y')) ^ 2))
            ((y - y' + W (t, y) - W (t - u, y')) * (W_x (t, y) - W_x (t - u, y')) /
              √((u / lam) ^ 2 + (y - y' + W (t, y) - W (t - u, y')) ^ 2)) t := by
          have h := hrad_d.sqrt hsq_pos.ne'
          convert h using 1; ring
        have hK_d : HasDerivAt (fun s => K s u y')
            (-(K t u y' ^ 3 * (y - y' + W (t, y) - W (t - u, y')) * (W_x (t, y) - W_x (t - u, y')))) t := by
          have hinv := (hsqrt_d.inv (Real.sqrt_pos.2 hsq_pos).ne')
          have hfun : (fun s => √((u / lam) ^ 2 + (y - y' + W (s, y) - W (s - u, y')) ^ 2))⁻¹ =
              fun s => K s u y' := by ext s; simp [K, Ktail, Pi.inv_apply]
          rw [hfun] at hinv
          convert hinv using 1
          dsimp only [K, Ktail]
          have hsq_ne : √((u / lam) ^ 2 + (y - y' + W (t, y) - W (t - u, y')) ^ 2) ≠ 0 :=
            (Real.sqrt_pos.2 hsq_pos).ne'
          field_simp [hsq_ne]
        have hq_d : HasDerivAt (fun s => q (s - u, y')) (q_x (t - u, y')) t := by
          have hs : HasDerivAt (fun s : ℝ => s - u) 1 t := (hasDerivAt_id t).sub_const u
          simpa [Function.comp_def] using (hq_deriv y' hy' (t - u)).comp t hs
        have hprod := (hK_d.mul hq_d).div_const lam
        convert hprod using 1; ring
      let B_y : ℝ := (1 / |u / lam|) * M_q / lam + (1 / |u / lam|) ^ 3 * (2 * R) * (2 * M_W) * M_q / lam
      have hK_cont_t : ∀ t, ContinuousOn (fun y' => K t u y') E := fun t => by
        have hW' : ContinuousOn (fun y' => W (t - u, y')) E :=
          hW_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩)
        exact continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn
          (continuousOn_const.add (((continuousOn_const.sub continuousOn_id).add continuousOn_const).sub hW' |>.pow 2)))
          fun y' _ => (Real.sqrt_pos.2 (by
            have : 0 < (u / lam) ^ 2 := sq_pos_of_ne_zero (abs_pos.1 hr_pos)
            linarith [sq_nonneg (y - y' + W (t, y) - W (t - u, y'))])).ne'
      have hint_inner := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
        (μ := volume.restrict E) (s := univ) univ_mem
        (F := fun t y' => K t u y' * q (t - u, y') / lam)
        (F' := fun t y' => K t u y' * q_x (t - u, y') / lam -
          K t u y' ^ 3 * (y - y' + W (t, y) - W (t - u, y')) *
            (W_x (t, y) - W_x (t - u, y')) * q (t - u, y') / lam)
        (bound := fun _ => B_y)
        (Filter.Eventually.of_forall fun t =>
          (((hK_cont_t t).mul (hq_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun y' hy' => ⟨trivial, hy'⟩))).div_const lam).aestronglyMeasurable hE_meas)
        ((integrableOn_const (hs := hE_fin) (C := (1 / |u / lam|) * M_q / lam)).mono'
          ((((hK_cont_t x).mul (hq_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun y' hy' => ⟨trivial, hy'⟩))).div_const lam).aestronglyMeasurable hE_meas)
          ((ae_restrict_iff' hE_meas).2 (Filter.Eventually.of_forall fun y' hy' => by
            rw [Real.norm_eq_abs, abs_div, abs_of_pos hlam, abs_mul, abs_of_nonneg (hK_le x y').1]
            gcongr; exact (hK_le x y').2; exact hq_bdd (x - u) y' hy')))
        (by
          have hW' : ContinuousOn (fun y' => W (x - u, y')) E :=
            hW_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩)
          have hWx' : ContinuousOn (fun y' => W_x (x - u, y')) E :=
            hWx_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩)
          have hq' : ContinuousOn (fun y' => q (x - u, y')) E :=
            hq_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩)
          have hqx' : ContinuousOn (fun y' => q_x (x - u, y')) E :=
            hqx_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩)
          exact ((((hK_cont_t x).mul hqx').div_const lam).sub
            ((((((hK_cont_t x).pow 3).mul
              (((continuousOn_const.sub continuousOn_id).add continuousOn_const).sub hW')).mul
              (continuousOn_const.sub hWx')).mul hq').div_const lam)).aestronglyMeasurable hE_meas)
        ((ae_restrict_iff' hE_meas).2 (Filter.Eventually.of_forall fun y' hy' t _ => by
          rw [Real.norm_eq_abs]
          have hYle : |y - y' + W (t, y) - W (t - u, y')| ≤ 2 * R := by
            have hsub : y - y' + W (t, y) - W (t - u, y') = (y + W (t, y)) - (y' + W (t - u, y')) := by ring
            rw [hsub]; linarith [abs_sub (y + W (t, y)) (y' + W (t - u, y')), hY_bdd t y hy, hY_bdd (t - u) y' hy']
          have hWxle : |W_x (t, y) - W_x (t - u, y')| ≤ 2 * M_W := by
            linarith [abs_sub (W_x (t, y)) (W_x (t - u, y')), hWx_bdd t y hy, hWx_bdd (t - u) y' hy']
          have ht1 : |K t u y' * q_x (t - u, y') / lam| ≤ (1 / |u / lam|) * M_q / lam := by
            rw [abs_div, abs_of_pos hlam, abs_mul, abs_of_nonneg (hK_le t y').1]
            gcongr; exact (hK_le t y').2; exact hqx_bdd (t - u) y' hy'
          have ht2 : |K t u y' ^ 3 * (y - y' + W (t, y) - W (t - u, y')) *
              (W_x (t, y) - W_x (t - u, y')) * q (t - u, y') / lam| ≤
              (1 / |u / lam|) ^ 3 * (2 * R) * (2 * M_W) * M_q / lam := by
            rw [abs_div, abs_of_pos hlam, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg (hK_le t y').1]
            have hK3 : K t u y' ^ 3 ≤ (1 / |u / lam|) ^ 3 :=
              pow_le_pow_left₀ (hK_le t y').1 (hK_le t y').2 3
            have h12 : K t u y' ^ 3 * |y - y' + W (t, y) - W (t - u, y')| ≤ (1 / |u / lam|) ^ 3 * (2 * R) :=
              mul_le_mul hK3 hYle (abs_nonneg _) (by positivity)
            have h123 : K t u y' ^ 3 * |y - y' + W (t, y) - W (t - u, y')| * |W_x (t, y) - W_x (t - u, y')| ≤
                (1 / |u / lam|) ^ 3 * (2 * R) * (2 * M_W) :=
              mul_le_mul h12 hWxle (abs_nonneg _) (by positivity)
            exact div_le_div_of_nonneg_right
              (mul_le_mul h123 (hq_bdd (t - u) y' hy') (abs_nonneg _) (by positivity)) hlam.le
          exact (abs_sub _ _).trans (add_le_add ht1 ht2)))
        (integrableOn_const (hs := hE_fin))
        ((ae_restrict_iff' hE_meas).2 (Filter.Eventually.of_forall fun y' hy' t _ => hpt_deriv y' hy' t))
      exact hint_inner.2.const_mul ((2 * π)⁻¹ * χ u)
  -- Differentiate the outer `u`-integral using `hasDerivAt_integral_of_dominated_loc_of_deriv_le`
  let B_u_const : ℝ := (2 * π)⁻¹ * 2 * ((lam / a) * M_q / lam + (lam / a) ^ 3 * (2 * R) * (2 * M_W) * M_q / lam) * μE
  let B_u : ℝ → ℝ := (Icc (-b) b).indicator (fun _ => B_u_const)
  have hBu_int : Integrable B_u volume :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hF_in_cont_on : ∀ t : ℝ, ContinuousOn (fun u => F_in t u) (Icc (-b) (-a) ∪ Icc a b) := by
    intro t
    have hK2 : ContinuousOn (fun p : ℝ × ℝ => K t p.1 p.2 * q (t - p.1, p.2) / lam)
        ((Icc (-b) (-a) ∪ Icc a b) ×ˢ E) := by
      have hW_p : ContinuousOn (fun p : ℝ × ℝ => W (t - p.1, p.2)) ((Icc (-b) (-a) ∪ Icc a b) ×ˢ E) :=
        hW_cont.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
          (fun p hp => ⟨trivial, hp.2⟩)
      have hq_p : ContinuousOn (fun p : ℝ × ℝ => q (t - p.1, p.2)) ((Icc (-b) (-a) ∪ Icc a b) ×ˢ E) :=
        hq_cont.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
          (fun p hp => ⟨trivial, hp.2⟩)
      have hK_p : ContinuousOn (fun p : ℝ × ℝ => K t p.1 p.2) ((Icc (-b) (-a) ∪ Icc a b) ×ˢ E) :=
        continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn
          (((continuous_fst.div_const lam).pow 2).continuousOn.add
            ((((continuousOn_const.sub continuousOn_snd).add continuousOn_const).sub hW_p).pow 2)))
          fun p hp => (Real.sqrt_pos.2 (by
            have hu_ne : p.1 ≠ 0 := by
              rcases hp.1 with h1 | h2
              · linarith [h1.2]
              · linarith [h2.1]
            have : 0 < (p.1 / lam) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hu_ne hlam.ne')
            linarith [sq_nonneg (y - p.2 + W (t, y) - W (t - p.1, p.2))])).ne'
      exact (hK_p.mul hq_p).div_const lam
    have hint_cont : ContinuousOn (fun u => ∫ y' in E, K t u y' * q (t - u, y') / lam) (Icc (-b) (-a) ∪ Icc a b) := by
      refine continuousOn_setIntegral_bdd (F := fun p : ℝ × ℝ => K t p.1 p.2 * q (t - p.1, p.2) / lam)
        hE_meas hE_fin hK2 ((lam / a) * M_q / lam) fun u hu y' hy' => ?_
      have hu_ge : a ≤ |u| := by
        rcases hu with h1 | h2
        · rw [abs_of_neg (by linarith [h1.2])]; linarith [h1.2]
        · rw [abs_of_pos (by linarith [h2.1])]; linarith [h2.1]
      have hr_ge : a / lam ≤ |u / lam| := by
        rw [abs_div, abs_of_pos hlam]; exact div_le_div_of_nonneg_right hu_ge hlam.le
      have hKle : K t u y' ≤ lam / a := by
        have hsq : |u / lam| ≤ √((u / lam) ^ 2 + (y - y' + W (t, y) - W (t - u, y')) ^ 2) := by
          calc |u / lam| = √((u / lam) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
            _ ≤ _ := Real.sqrt_le_sqrt (by linarith [sq_nonneg (y - y' + W (t, y) - W (t - u, y'))])
        calc K t u y' ≤ 1 / |u / lam| := one_div_le_one_div_of_le (lt_of_lt_of_le (by positivity) hr_ge) hsq
          _ ≤ 1 / (a / lam) := one_div_le_one_div_of_le (by positivity) hr_ge
          _ = lam / a := by field_simp [hlam.ne', ha_pos.ne']
      rw [abs_div, abs_of_pos hlam, abs_mul, abs_of_nonneg (by dsimp only [K, Ktail]; positivity)]
      gcongr; exact hq_bdd (t - u) y' hy'
    have hprod : ContinuousOn (fun u => (2 * π)⁻¹ * χ u * ∫ y' in E, K t u y' * q (t - u, y') / lam)
        (Icc (-b) (-a) ∪ Icc a b) :=
      (continuousOn_const.mul hχ_cont.continuousOn).mul hint_cont
    refine hprod.congr fun u _ => ?_
    dsimp only [F_in]
    split_ifs with hsm
    · simp [hχ_zero_small u hsm]
    · rfl
  have hF_in_meas : ∀ t : ℝ, AEStronglyMeasurable (fun u => F_in t u) volume := fun t => by
    refine aestronglyMeasurable_of_continuousOn_support (measurableSet_Icc.union measurableSet_Icc)
      (hF_in_cont_on t) fun u hu => ?_
    simp only [mem_union, mem_Icc, not_or] at hu
    dsimp only [F_in]
    split_ifs with hsm
    · rfl
    · push Not at hsm
      by_cases hbg : b ≤ |u|
      · simp [hχ_zero_big u hbg]
      · push Not at hbg
        rcases le_total 0 u with h0 | h0
        · rw [abs_of_nonneg h0] at hsm hbg; exact absurd ⟨hsm.le, hbg.le⟩ hu.2
        · rw [abs_of_nonpos h0] at hsm hbg; exact absurd ⟨by linarith, by linarith⟩ hu.1
  have hF_in_int : Integrable (fun u => F_in x₀ u) volume := by
    have hbd : ∀ u : ℝ, ‖F_in x₀ u‖ ≤ B_u u := by
      intro u
      by_cases hmem : u ∈ Icc (-b) b
      · dsimp only [B_u]; rw [indicator_of_mem hmem]
        dsimp only [F_in]
        split_ifs with hsm
        · rw [norm_zero]; positivity
        · push Not at hsm
          have hr_ge : a / lam ≤ |u / lam| := by
            rw [abs_div, abs_of_pos hlam]; exact div_le_div_of_nonneg_right hsm.le hlam.le
          have hKle : ∀ y', K x₀ u y' ≤ lam / a := fun y' => by
            have hsq : |u / lam| ≤ √((u / lam) ^ 2 + (y - y' + W (x₀, y) - W (x₀ - u, y')) ^ 2) := by
              calc |u / lam| = √((u / lam) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
                _ ≤ _ := Real.sqrt_le_sqrt (by linarith [sq_nonneg (y - y' + W (x₀, y) - W (x₀ - u, y'))])
            calc K x₀ u y' ≤ 1 / |u / lam| := one_div_le_one_div_of_le (lt_of_lt_of_le (by positivity) hr_ge) hsq
              _ ≤ 1 / (a / lam) := one_div_le_one_div_of_le (by positivity) hr_ge
              _ = lam / a := by field_simp [hlam.ne', ha_pos.ne']
          have hnorm_in : ‖∫ y' in E, K x₀ u y' * q (x₀ - u, y') / lam‖ ≤ (lam / a) * M_q / lam * μE := by
            have h1 := MeasureTheory.norm_integral_le_integral_norm
              (f := fun y' => K x₀ u y' * q (x₀ - u, y') / lam) (μ := volume.restrict E)
            have hpt : ∀ y' ∈ E, ‖K x₀ u y' * q (x₀ - u, y') / lam‖ ≤ (lam / a) * M_q / lam := fun y' hy' => by
              rw [Real.norm_eq_abs, abs_div, abs_of_pos hlam, abs_mul, abs_of_nonneg (by dsimp only [K, Ktail]; positivity)]
              gcongr; exact hKle y'; exact hq_bdd (x₀ - u) y' hy'
            have hint_n : IntegrableOn (fun y' => ‖K x₀ u y' * q (x₀ - u, y') / lam‖) E volume := by
              have hW' : ContinuousOn (fun y' => W (x₀ - u, y')) E :=
                hW_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩)
              have hq' : ContinuousOn (fun y' => q (x₀ - u, y')) E :=
                hq_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩)
              have hK' : ContinuousOn (fun y' => K x₀ u y') E :=
                continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn
                  (continuousOn_const.add (((continuousOn_const.sub continuousOn_id).add continuousOn_const).sub hW' |>.pow 2)))
                  fun y' _ => (Real.sqrt_pos.2 (by
                    have : 0 < (u / lam) ^ 2 := sq_pos_of_ne_zero (div_ne_zero (abs_pos.1 (lt_trans ha_pos hsm)) hlam.ne')
                    linarith [sq_nonneg (y - y' + W (x₀, y) - W (x₀ - u, y'))])).ne'
              exact (integrableOn_const (hs := hE_fin) (C := (lam / a) * M_q / lam)).mono'
                (((hK'.mul hq').div_const lam).norm.aestronglyMeasurable hE_meas)
                ((ae_restrict_iff' hE_meas).2 (Filter.Eventually.of_forall fun y' hy' => by
                  rw [norm_norm]; exact hpt y' hy'))
            calc _ ≤ ∫ _ in E, ((lam / a) * M_q / lam) :=
                  h1.trans (MeasureTheory.setIntegral_mono_on hint_n (integrableOn_const (hs := hE_fin)) hE_meas hpt)
              _ = (volume E).toReal * ((lam / a) * M_q / lam) := by
                  rw [MeasureTheory.setIntegral_const, Measure.real_def, smul_eq_mul]
              _ ≤ μE * ((lam / a) * M_q / lam) := mul_le_mul_of_nonneg_right hμE (by positivity)
              _ = (lam / a) * M_q / lam * μE := by ring
          rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹), Real.norm_eq_abs]
          calc (2 * π)⁻¹ * |χ u| * ‖∫ y' in E, K x₀ u y' * q (x₀ - u, y') / lam‖
              ≤ (2 * π)⁻¹ * 2 * ((lam / a) * M_q / lam * μE) := by gcongr; exact hχ_bdd u
            _ ≤ B_u_const := by
                dsimp only [B_u_const]
                have hpos2 : 0 ≤ (2 * π)⁻¹ * 2 * ((lam / a) ^ 3 * (2 * R) * (2 * M_W) * M_q / lam) * μE := by
                  positivity
                linarith
      · dsimp only [B_u]; rw [indicator_of_notMem hmem]
        have hbg : b ≤ |u| := by
          by_contra hlt; push Not at hlt; exact hmem (abs_le.1 hlt.le)
        dsimp only [F_in]; split_ifs
        · simp
        · simp [hχ_zero_big u hbg]
    exact hBu_int.mono' (hF_in_meas x₀) (Filter.Eventually.of_forall hbd)
  -- Measurability & domination of `F_in'`
  obtain ⟨hF_in'_meas, hF_in'_bdd⟩ := FtailDeriv_meas_and_bdd ϱ hE_meas hE_sub hR_E hlam hR hMW hMq hd₁ hd₂
    hW_cont hWx_cont hq_cont hqx_cont hY_bdd hWx_bdd hq_bdd hqx_bdd (x₀ := x₀) hy
  have houter := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (μ := volume) (s := univ) univ_mem
    (F := F_in) (F' := F_in') (bound := B_u)
    (Filter.Eventually.of_forall hF_in_meas) hF_in_int hF_in'_meas
    (Filter.Eventually.of_forall fun u t _ => hF_in'_bdd u t) hBu_int
    (Filter.Eventually.of_forall fun u t _ => hF_in_deriv u t)
  refine ⟨houter.1, ?_⟩
  have hfun : (fun x =>
      (∫ x', ∫ y' in E, Gcut ϱ d₁ ((x - x') / lam, y - y' + W (x, y) - W (x', y')) * q (x', y') / lam) -
      (∫ x', ∫ y' in E, Gcut ϱ d₂ ((x - x') / lam, y - y' + W (x, y) - W (x', y')) * q (x', y') / lam)) =
      fun x => ∫ u : ℝ, F_in x u := funext hdiff_eq
  rw [hfun]
  exact houter.2

/-- Horizontal derivative and uniform `O(1/d)` tail Cauchy bound for `x ↦ TcutRaw d₁ (x, y) - TcutRaw d₂ (x, y)`
when `d₁, d₂ ≥ max 1 (4 * R + 1)`. Since `Gcut ϱ d₁ - Gcut ϱ d₂` vanishes identically for
`|u| ≤ lam * min d₁ d₂ / 2`, differentiation under the integral sign avoids the singularity completely. -/
lemma TcutRaw_diff_hasDerivAt_and_le (ϱ : GevreyBump) {E : Set ℝ} (hE_meas : MeasurableSet E)
    {R_E lam R M_W M_q : ℝ} (hE_sub : E ⊆ Icc (-R_E) R_E) (hR_E : 0 ≤ R_E)
    (hlam : 0 < lam) (hR : 1 ≤ R) (hMW : 0 ≤ M_W) (hMq : 0 ≤ M_q) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {d₁ d₂ : ℝ} (_hd₁ : max 1 (4 * R + 1) ≤ d₁) (_hd₂ : max 1 (4 * R + 1) ≤ d₂)
        {W W_x q q_x : ℝ × ℝ → ℝ}
        (_hW_cont : ContinuousOn W (univ ×ˢ E)) (_hWx_cont : ContinuousOn W_x (univ ×ˢ E))
        (_hq_cont : ContinuousOn q (univ ×ˢ E)) (_hqx_cont : ContinuousOn q_x (univ ×ˢ E))
        (_hW_deriv : ∀ y' ∈ E, ∀ x, HasDerivAt (fun t => W (t, y')) (W_x (x, y')) x)
        (_hq_deriv : ∀ y' ∈ E, ∀ x, HasDerivAt (fun t => q (t, y')) (q_x (x, y')) x)
        (_hY_bdd : ∀ x, ∀ y' ∈ E, |y' + W (x, y')| ≤ R)
        (_hWx_bdd : ∀ x, ∀ y' ∈ E, |W_x (x, y')| ≤ M_W)
        (_hq_bdd : ∀ x, ∀ y' ∈ E, |q (x, y')| ≤ M_q)
        (_hqx_bdd : ∀ x, ∀ y' ∈ E, |q_x (x, y')| ≤ M_q)
        {x₀ y : ℝ} (_hy : y ∈ E)
        (_hint₁ : ∀ x, Integrable (fun x' => ∫ y' in E,
          Gcut ϱ d₁ ((x - x') / lam, y - y' + W (x, y) - W (x', y')) * q (x', y') / lam) volume)
        (_hint₂ : ∀ x, Integrable (fun x' => ∫ y' in E,
          Gcut ϱ d₂ ((x - x') / lam, y - y' + W (x, y) - W (x', y')) * q (x', y') / lam) volume),
        ∃ D : ℝ,
          HasDerivAt (fun x =>
            (∫ x', ∫ y' in E, Gcut ϱ d₁ ((x - x') / lam, y - y' + W (x, y) - W (x', y')) * q (x', y') / lam) -
            (∫ x', ∫ y' in E, Gcut ϱ d₂ ((x - x') / lam, y - y' + W (x, y) - W (x', y')) * q (x', y') / lam))
            D x₀ ∧
          |D| ≤ C * (1 / d₁ + 1 / d₂) := by
  obtain ⟨C_ϱ, hC_ϱ, hIBP⟩ := abs_integral_bump_diff_inv_mul_le ϱ
  let μE : ℝ := 2 * R_E
  have hE_fin : volume E ≠ ⊤ := (lt_of_le_of_lt (measure_mono hE_sub) measure_Icc_lt_top).ne
  have hμE : (volume E).toReal ≤ μE := by
    have h1 : volume E ≤ volume (Icc (-R_E) R_E) := measure_mono hE_sub
    have h2 : volume (Icc (-R_E) R_E) ≠ ⊤ := measure_Icc_lt_top.ne
    calc (volume E).toReal ≤ (volume (Icc (-R_E) R_E)).toReal := ENNReal.toReal_mono h2 h1
      _ = 2 * R_E := by rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  let C : ℝ := (2 * π)⁻¹ * (C_ϱ * (M_q * μE / lam) + 16 * R ^ 2 * M_q * μE + 32 * R * M_W * M_q * μE)
  refine ⟨C, by positivity, fun {d₁ d₂} hd₁ hd₂ {W W_x q q_x} hW_cont hWx_cont hq_cont hqx_cont
      hW_deriv hq_deriv hY_bdd hWx_bdd hq_bdd hqx_bdd {x₀ y} hy hint₁ hint₂ => ?_⟩
  have houter := TcutRaw_diff_hasDerivAt ϱ hE_meas hE_sub hR_E hlam hR hMW hMq hd₁ hd₂
    hW_cont hWx_cont hq_cont hqx_cont hW_deriv hq_deriv hY_bdd hWx_bdd hq_bdd hqx_bdd (x₀ := x₀) hy hint₁ hint₂
  have hd₁_ge1 : 1 ≤ d₁ := le_trans (le_max_left _ _) hd₁
  have hd₂_ge1 : 1 ≤ d₂ := le_trans (le_max_left _ _) hd₂
  have hd₁_pos : 0 < d₁ := by linarith
  have hd₂_pos : 0 < d₂ := by linarith
  have hmin_ge1 : 1 ≤ min d₁ d₂ := le_min hd₁_ge1 hd₂_ge1
  let χ : ℝ → ℝ := fun u => ϱ.toFun (u / (lam * d₁)) - ϱ.toFun (u / (lam * d₂))
  let a : ℝ := lam * min d₁ d₂ / 2
  have ha_pos : 0 < a := by positivity
  have hχ_zero_small : ∀ u : ℝ, |u| ≤ a → χ u = 0 := by
    intro u hu
    have h1 : |u / (lam * d₁)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (mul_pos hlam hd₁_pos), div_le_iff₀ (mul_pos hlam hd₁_pos)]
      have : min d₁ d₂ ≤ d₁ := min_le_left _ _; dsimp only [a] at hu; nlinarith
    have h2 : |u / (lam * d₂)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (mul_pos hlam hd₂_pos), div_le_iff₀ (mul_pos hlam hd₂_pos)]
      have : min d₁ d₂ ≤ d₂ := min_le_right _ _; dsimp only [a] at hu; nlinarith
    simp [χ, ϱ.one _ h1, ϱ.one _ h2]
  let K : ℝ → ℝ → ℝ → ℝ := fun x u y' => Ktail lam W y x u y'
  let F_in' : ℝ → ℝ → ℝ := fun x u => FtailDeriv ϱ E lam d₁ d₂ W W_x q q_x y x u
  refine ⟨∫ u : ℝ, F_in' x₀ u, houter.2, ?_⟩
  · -- Bound `|∫ u, F_in' x₀ u| ≤ C * (1 / d₁ + 1 / d₂)` by splitting off `χ u * |u|⁻¹ * Q'(x₀ - u)`
    let Φ_Q : ℝ → ℝ := fun t => ∫ y' in E, q (t, y')
    let Q' : ℝ → ℝ := fun t => ∫ y' in E, q_x (t, y')
    have hΦQ_deriv : ∀ t : ℝ, HasDerivAt Φ_Q (Q' t) t := fun t => by
      have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume.restrict E)
        (s := univ) univ_mem (F := fun s y' => q (s, y')) (F' := fun s y' => q_x (s, y'))
        (bound := fun _ => M_q)
        (Filter.Eventually.of_forall fun s =>
          (hq_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun y' hy' => ⟨trivial, hy'⟩)).aestronglyMeasurable hE_meas)
        ((integrableOn_const (hs := hE_fin) (C := M_q)).mono'
          ((hq_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun y' hy' => ⟨trivial, hy'⟩)).aestronglyMeasurable hE_meas)
          ((ae_restrict_iff' hE_meas).2 (Filter.Eventually.of_forall fun y' hy' => by
            rw [Real.norm_eq_abs]; exact hq_bdd t y' hy')))
        ((hqx_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y' hy' => ⟨trivial, hy'⟩)).aestronglyMeasurable hE_meas)
        ((ae_restrict_iff' hE_meas).2 (Filter.Eventually.of_forall fun y' hy' s _ => by
          rw [Real.norm_eq_abs]; exact hqx_bdd s y' hy'))
        (integrableOn_const (hs := hE_fin))
        ((ae_restrict_iff' hE_meas).2 (Filter.Eventually.of_forall fun y' hy' s _ => hq_deriv y' hy' s))
      exact h.2
    have hΦQ_bdd : ∀ t : ℝ, |Φ_Q t| ≤ M_q * μE := fun t => by
      have h1 := MeasureTheory.norm_integral_le_integral_norm (f := fun y' => q (t, y')) (μ := volume.restrict E)
      have hint_n : IntegrableOn (fun y' => ‖q (t, y')‖) E volume :=
        (integrableOn_const (hs := hE_fin) (C := M_q)).mono'
          ((hq_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun y' hy' => ⟨trivial, hy'⟩)).norm.aestronglyMeasurable hE_meas)
          ((ae_restrict_iff' hE_meas).2 (Filter.Eventually.of_forall fun y' hy' => by
            rw [norm_norm, Real.norm_eq_abs]; exact hq_bdd t y' hy'))
      rw [Real.norm_eq_abs] at h1
      calc |Φ_Q t| ≤ ∫ _ in E, M_q :=
            h1.trans (MeasureTheory.setIntegral_mono_on hint_n (integrableOn_const (hs := hE_fin)) hE_meas
              fun y' hy' => by rw [Real.norm_eq_abs]; exact hq_bdd t y' hy')
        _ = (volume E).toReal * M_q := by rw [MeasureTheory.setIntegral_const, Measure.real_def, smul_eq_mul]
        _ ≤ μE * M_q := mul_le_mul_of_nonneg_right hμE hMq
        _ = M_q * μE := mul_comm _ _
    have hQ'_cont : Continuous Q' := continuous_iff_continuousAt.2 fun t => by
      refine continuousAt_of_dominated (bound := fun _ => M_q) ?_ ?_ (integrableOn_const (hs := hE_fin)) ?_
      · refine Filter.Eventually.of_forall fun s =>
          (hqx_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun y' hy' => ⟨trivial, hy'⟩)).aestronglyMeasurable hE_meas
      · refine Filter.Eventually.of_forall fun s => ?_
        filter_upwards [ae_restrict_mem hE_meas] with y' hy'
        rw [Real.norm_eq_abs]; exact hqx_bdd s y' hy'
      · filter_upwards [ae_restrict_mem hE_meas] with y' hy'
        exact (hqx_cont.comp_continuous (continuous_id.prodMk continuous_const)
          (fun _ => ⟨trivial, hy'⟩)).continuousAt
    obtain ⟨hint_Q', hle_Q'⟩ := hIBP hlam hd₁_pos hd₂_pos (by positivity) hQ'_cont hΦQ_deriv hΦQ_bdd x₀
    obtain ⟨hint_u3, hle_u3⟩ := integral_bump_diff_abs_pow_neg_three ϱ hlam hd₁_pos hd₂_pos
    let rem' : ℝ → ℝ := fun u => F_in' x₀ u - (2 * π)⁻¹ * (χ u * |u|⁻¹ * Q' (x₀ - u))
    have hint_rem' : Integrable rem' volume := houter.1.sub (hint_Q'.const_mul (2 * π)⁻¹)
    have hrem'_pt : ∀ u : ℝ, |rem' u| ≤
        (2 * π)⁻¹ * (2 * R ^ 2 + 4 * R * M_W) * lam ^ 2 * M_q * μE * (|χ u| * |u| ^ (-3 : ℤ)) := by
      intro u
      by_cases hsm : |u| ≤ a
      · dsimp only [rem', F_in', FtailDeriv]
        have h0 : ϱ.toFun (u / (lam * d₁)) - ϱ.toFun (u / (lam * d₂)) = 0 := hχ_zero_small u hsm
        simp [h0, χ]
      · push Not at hsm
        have hu_pos : 0 < |u| := lt_trans ha_pos hsm
        have hr_pos : 0 < |u / lam| := by rw [abs_div, abs_of_pos hlam]; positivity
        have habs_lam : 1 / |u / lam| / lam = |u|⁻¹ := by
          rw [abs_div, abs_of_pos hlam]; field_simp [hu_pos.ne', hlam.ne']
        have hrem'_eq : rem' u = (2 * π)⁻¹ * χ u * ∫ y' in E,
            ((K x₀ u y' - 1 / |u / lam|) * q_x (x₀ - u, y') / lam -
              K x₀ u y' ^ 3 * (y - y' + W (x₀, y) - W (x₀ - u, y')) *
                (W_x (x₀, y) - W_x (x₀ - u, y')) * q (x₀ - u, y') / lam) := by
          dsimp only [rem', F_in', FtailDeriv, Q']
          have hnotle : ¬(|u| ≤ lam * min d₁ d₂ / 2) := not_le.2 hsm
          simp only [hnotle, ↓reduceIte]
          have hW' : ContinuousOn (fun y' => W (x₀ - u, y')) E :=
            hW_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩)
          have hWx' : ContinuousOn (fun y' => W_x (x₀ - u, y')) E :=
            hWx_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩)
          have hq' : ContinuousOn (fun y' => q (x₀ - u, y')) E :=
            hq_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩)
          have hqx' : ContinuousOn (fun y' => q_x (x₀ - u, y')) E :=
            hqx_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩)
          have hK' : ContinuousOn (fun y' => K x₀ u y') E :=
            continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn
              (continuousOn_const.add (((continuousOn_const.sub continuousOn_id).add continuousOn_const).sub hW' |>.pow 2)))
              fun y' _ => (Real.sqrt_pos.2 (by
                have : 0 < (u / lam) ^ 2 := sq_pos_of_ne_zero (abs_pos.1 hr_pos)
                linarith [sq_nonneg (y - y' + W (x₀, y) - W (x₀ - u, y'))])).ne'
          have hKle : ∀ y', K x₀ u y' ≤ 1 / |u / lam| := fun y' => by
            have hsq : |u / lam| ≤ √((u / lam) ^ 2 + (y - y' + W (x₀, y) - W (x₀ - u, y')) ^ 2) := by
              calc |u / lam| = √((u / lam) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
                _ ≤ _ := Real.sqrt_le_sqrt (by linarith [sq_nonneg (y - y' + W (x₀, y) - W (x₀ - u, y'))])
            exact one_div_le_one_div_of_le hr_pos hsq
          have hint_A : IntegrableOn (fun y' => K x₀ u y' * q_x (x₀ - u, y') / lam -
              K x₀ u y' ^ 3 * (y - y' + W (x₀, y) - W (x₀ - u, y')) *
                (W_x (x₀, y) - W_x (x₀ - u, y')) * q (x₀ - u, y') / lam) E volume := by
            refine (integrableOn_const (hs := hE_fin) (C := (1 / |u / lam|) * M_q / lam +
              (1 / |u / lam|) ^ 3 * (2 * R) * (2 * M_W) * M_q / lam)).mono'
              ((((hK'.mul hqx').div_const lam).sub
                ((((((hK'.pow 3).mul (((continuousOn_const.sub continuousOn_id).add continuousOn_const).sub hW')).mul
                  (continuousOn_const.sub hWx')).mul hq').div_const lam))).aestronglyMeasurable hE_meas)
              ((ae_restrict_iff' hE_meas).2 (Filter.Eventually.of_forall fun y' hy' => by
                have hYle : |y - y' + W (x₀, y) - W (x₀ - u, y')| ≤ 2 * R := by
                  have hsub : y - y' + W (x₀, y) - W (x₀ - u, y') = (y + W (x₀, y)) - (y' + W (x₀ - u, y')) := by ring
                  rw [hsub]; linarith [abs_sub (y + W (x₀, y)) (y' + W (x₀ - u, y')), hY_bdd x₀ y hy, hY_bdd (x₀ - u) y' hy']
                have hWxle : |W_x (x₀, y) - W_x (x₀ - u, y')| ≤ 2 * M_W := by
                  linarith [abs_sub (W_x (x₀, y)) (W_x (x₀ - u, y')), hWx_bdd x₀ y hy, hWx_bdd (x₀ - u) y' hy']
                rw [Real.norm_eq_abs]; refine (abs_sub _ _).trans (add_le_add ?_ ?_)
                · rw [abs_div, abs_of_pos hlam, abs_mul, abs_of_nonneg (by dsimp only [K, Ktail]; positivity)]
                  gcongr; exact hKle y'; exact hqx_bdd (x₀ - u) y' hy'
                · rw [abs_div, abs_of_pos hlam, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by dsimp only [K, Ktail]; positivity)]
                  have hK3 : K x₀ u y' ^ 3 ≤ (1 / |u / lam|) ^ 3 :=
                    pow_le_pow_left₀ (by dsimp only [K, Ktail]; positivity) (hKle y') 3
                  have h12 : K x₀ u y' ^ 3 * |y - y' + W (x₀, y) - W (x₀ - u, y')| ≤ (1 / |u / lam|) ^ 3 * (2 * R) :=
                    mul_le_mul hK3 hYle (abs_nonneg _) (by positivity)
                  have h123 : K x₀ u y' ^ 3 * |y - y' + W (x₀, y) - W (x₀ - u, y')| * |W_x (x₀, y) - W_x (x₀ - u, y')| ≤
                      (1 / |u / lam|) ^ 3 * (2 * R) * (2 * M_W) :=
                    mul_le_mul h12 hWxle (abs_nonneg _) (by positivity)
                  exact div_le_div_of_nonneg_right
                    (mul_le_mul h123 (hq_bdd (x₀ - u) y' hy') (abs_nonneg _) (by positivity)) hlam.le))
          have hint_B : IntegrableOn (fun y' => |u|⁻¹ * q_x (x₀ - u, y')) E volume :=
            ((integrableOn_const (hs := hE_fin) (C := M_q)).mono' (hqx'.aestronglyMeasurable hE_meas)
              ((ae_restrict_iff' hE_meas).2 (Filter.Eventually.of_forall fun y' hy' => by
                rw [Real.norm_eq_abs]; exact hqx_bdd (x₀ - u) y' hy'))).const_mul _
          have hsub_int := MeasureTheory.integral_sub hint_A hint_B
          rw [MeasureTheory.integral_const_mul] at hsub_int
          have hpt_sub : ∀ y' ∈ E,
              (K x₀ u y' * q_x (x₀ - u, y') / lam -
                K x₀ u y' ^ 3 * (y - y' + W (x₀, y) - W (x₀ - u, y')) *
                  (W_x (x₀, y) - W_x (x₀ - u, y')) * q (x₀ - u, y') / lam) -
                |u|⁻¹ * q_x (x₀ - u, y') =
              (K x₀ u y' - 1 / |u / lam|) * q_x (x₀ - u, y') / lam -
                K x₀ u y' ^ 3 * (y - y' + W (x₀, y) - W (x₀ - u, y')) *
                  (W_x (x₀, y) - W_x (x₀ - u, y')) * q (x₀ - u, y') / lam := fun y' _ => by
            rw [← habs_lam]; ring
          have hrew_sub : (∫ y' in E, (K x₀ u y' * q_x (x₀ - u, y') / lam -
                K x₀ u y' ^ 3 * (y - y' + W (x₀, y) - W (x₀ - u, y')) *
                  (W_x (x₀, y) - W_x (x₀ - u, y')) * q (x₀ - u, y') / lam)) -
              |u|⁻¹ * ∫ y' in E, q_x (x₀ - u, y') =
              ∫ y' in E, ((K x₀ u y' - 1 / |u / lam|) * q_x (x₀ - u, y') / lam -
                K x₀ u y' ^ 3 * (y - y' + W (x₀, y) - W (x₀ - u, y')) *
                  (W_x (x₀, y) - W_x (x₀ - u, y')) * q (x₀ - u, y') / lam) := by
            rw [← hsub_int]; exact MeasureTheory.setIntegral_congr_fun hE_meas hpt_sub
          rw [← hrew_sub]; dsimp only [χ, K]; ring
        rw [hrem'_eq, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
        have hpt_r : ∀ y' ∈ E,
            ‖(K x₀ u y' - 1 / |u / lam|) * q_x (x₀ - u, y') / lam -
              K x₀ u y' ^ 3 * (y - y' + W (x₀, y) - W (x₀ - u, y')) *
                (W_x (x₀, y) - W_x (x₀ - u, y')) * q (x₀ - u, y') / lam‖ ≤
            (2 * R ^ 2 + 4 * R * M_W) * lam ^ 2 * M_q * |u| ^ (-3 : ℤ) := fun y' hy' => by
          have hYle : |y - y' + W (x₀, y) - W (x₀ - u, y')| ≤ 2 * R := by
            have hsub : y - y' + W (x₀, y) - W (x₀ - u, y') = (y + W (x₀, y)) - (y' + W (x₀ - u, y')) := by ring
            rw [hsub]; linarith [abs_sub (y + W (x₀, y)) (y' + W (x₀ - u, y')), hY_bdd x₀ y hy, hY_bdd (x₀ - u) y' hy']
          have hWxle : |W_x (x₀, y) - W_x (x₀ - u, y')| ≤ 2 * M_W := by
            linarith [abs_sub (W_x (x₀, y)) (W_x (x₀ - u, y')), hWx_bdd x₀ y hy, hWx_bdd (x₀ - u) y' hy']
          have hKle : K x₀ u y' ≤ 1 / |u / lam| := by
            have hsq : |u / lam| ≤ √((u / lam) ^ 2 + (y - y' + W (x₀, y) - W (x₀ - u, y')) ^ 2) := by
              calc |u / lam| = √((u / lam) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
                _ ≤ _ := Real.sqrt_le_sqrt (by linarith [sq_nonneg (y - y' + W (x₀, y) - W (x₀ - u, y'))])
            exact one_div_le_one_div_of_le hr_pos hsq
          have ht1 : |(K x₀ u y' - 1 / |u / lam|) * q_x (x₀ - u, y') / lam| ≤
              2 * R ^ 2 * lam ^ 2 * M_q * |u| ^ (-3 : ℤ) := by
            rw [abs_div, abs_of_pos hlam, abs_mul]
            have hsq_le := abs_inv_sqrt_sq_add_sub_inv_le (r := |u / lam|)
              (Y := y - y' + W (x₀, y) - W (x₀ - u, y')) hr_pos
            rw [sq_abs] at hsq_le
            have hY2 : (y - y' + W (x₀, y) - W (x₀ - u, y')) ^ 2 ≤ 4 * R ^ 2 := by
              nlinarith [sq_abs (y - y' + W (x₀, y) - W (x₀ - u, y')), abs_nonneg (y - y' + W (x₀, y) - W (x₀ - u, y'))]
            have h1' : |K x₀ u y' - 1 / (|u / lam|)| ≤ 2 * R ^ 2 * lam ^ 3 * |u| ^ (-3 : ℤ) := by
              refine hsq_le.trans ((div_le_div_of_nonneg_right hY2 (by positivity)).trans_eq ?_)
              rw [abs_div, abs_of_pos hlam, zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]
              field_simp [hu_pos.ne', hlam.ne']; ring
            calc _ ≤ (2 * R ^ 2 * lam ^ 3 * |u| ^ (-3 : ℤ)) * M_q / lam := by
                  gcongr; exact hqx_bdd (x₀ - u) y' hy'
              _ = 2 * R ^ 2 * lam ^ 2 * M_q * |u| ^ (-3 : ℤ) := by field_simp [hlam.ne']
          have ht2 : |K x₀ u y' ^ 3 * (y - y' + W (x₀, y) - W (x₀ - u, y')) *
              (W_x (x₀, y) - W_x (x₀ - u, y')) * q (x₀ - u, y') / lam| ≤
              4 * R * M_W * lam ^ 2 * M_q * |u| ^ (-3 : ℤ) := by
            rw [abs_div, abs_of_pos hlam, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by dsimp only [K, Ktail]; positivity)]
            have hK3 : (1 / |u / lam|) ^ 3 = lam ^ 3 * |u| ^ (-3 : ℤ) := by
              rw [abs_div, abs_of_pos hlam, zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]
              field_simp [hu_pos.ne', hlam.ne']
            calc _ ≤ (1 / |u / lam|) ^ 3 * (2 * R) * (2 * M_W) * M_q / lam := by
                  have hK3' : K x₀ u y' ^ 3 ≤ (1 / |u / lam|) ^ 3 :=
                    pow_le_pow_left₀ (by dsimp only [K, Ktail]; positivity) hKle 3
                  have h12 : K x₀ u y' ^ 3 * |y - y' + W (x₀, y) - W (x₀ - u, y')| ≤ (1 / |u / lam|) ^ 3 * (2 * R) :=
                    mul_le_mul hK3' hYle (abs_nonneg _) (by positivity)
                  have h123 : K x₀ u y' ^ 3 * |y - y' + W (x₀, y) - W (x₀ - u, y')| * |W_x (x₀, y) - W_x (x₀ - u, y')| ≤
                      (1 / |u / lam|) ^ 3 * (2 * R) * (2 * M_W) :=
                    mul_le_mul h12 hWxle (abs_nonneg _) (by positivity)
                  exact div_le_div_of_nonneg_right
                    (mul_le_mul h123 (hq_bdd (x₀ - u) y' hy') (abs_nonneg _) (by positivity)) hlam.le
              _ = 4 * R * M_W * lam ^ 2 * M_q * |u| ^ (-3 : ℤ) := by
                  rw [hK3]; field_simp [hlam.ne']; ring
          rw [Real.norm_eq_abs]
          calc _ ≤ 2 * R ^ 2 * lam ^ 2 * M_q * |u| ^ (-3 : ℤ) +
                4 * R * M_W * lam ^ 2 * M_q * |u| ^ (-3 : ℤ) := (abs_sub _ _).trans (add_le_add ht1 ht2)
            _ = (2 * R ^ 2 + 4 * R * M_W) * lam ^ 2 * M_q * |u| ^ (-3 : ℤ) := by ring
        have hnorm_in : |∫ y' in E, ((K x₀ u y' - 1 / |u / lam|) * q_x (x₀ - u, y') / lam -
            K x₀ u y' ^ 3 * (y - y' + W (x₀, y) - W (x₀ - u, y')) *
              (W_x (x₀, y) - W_x (x₀ - u, y')) * q (x₀ - u, y') / lam)| ≤
            (2 * R ^ 2 + 4 * R * M_W) * lam ^ 2 * M_q * μE * |u| ^ (-3 : ℤ) := by
          have h1 := MeasureTheory.norm_integral_le_integral_norm
            (f := fun y' => (K x₀ u y' - 1 / |u / lam|) * q_x (x₀ - u, y') / lam -
              K x₀ u y' ^ 3 * (y - y' + W (x₀, y) - W (x₀ - u, y')) *
                (W_x (x₀, y) - W_x (x₀ - u, y')) * q (x₀ - u, y') / lam) (μ := volume.restrict E)
          have hint_n : IntegrableOn (fun y' => ‖(K x₀ u y' - 1 / |u / lam|) * q_x (x₀ - u, y') / lam -
              K x₀ u y' ^ 3 * (y - y' + W (x₀, y) - W (x₀ - u, y')) *
                (W_x (x₀, y) - W_x (x₀ - u, y')) * q (x₀ - u, y') / lam‖) E volume := by
            have hW' : ContinuousOn (fun y' => W (x₀ - u, y')) E :=
              hW_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩)
            have hWx' : ContinuousOn (fun y' => W_x (x₀ - u, y')) E :=
              hWx_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩)
            have hq' : ContinuousOn (fun y' => q (x₀ - u, y')) E :=
              hq_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩)
            have hqx' : ContinuousOn (fun y' => q_x (x₀ - u, y')) E :=
              hqx_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩)
            have hK' : ContinuousOn (fun y' => K x₀ u y') E :=
              continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn
                (continuousOn_const.add (((continuousOn_const.sub continuousOn_id).add continuousOn_const).sub hW' |>.pow 2)))
                fun y' _ => (Real.sqrt_pos.2 (by
                  have : 0 < (u / lam) ^ 2 := sq_pos_of_ne_zero (abs_pos.1 hr_pos)
                  linarith [sq_nonneg (y - y' + W (x₀, y) - W (x₀ - u, y'))])).ne'
            exact (integrableOn_const (hs := hE_fin) (C := (2 * R ^ 2 + 4 * R * M_W) * lam ^ 2 * M_q * |u| ^ (-3 : ℤ))).mono'
              (((((hK'.sub continuousOn_const).mul hqx').div_const lam).sub
                ((((((hK'.pow 3).mul (((continuousOn_const.sub continuousOn_id).add continuousOn_const).sub hW')).mul
                  (continuousOn_const.sub hWx')).mul hq').div_const lam))).norm.aestronglyMeasurable hE_meas)
              ((ae_restrict_iff' hE_meas).2 (Filter.Eventually.of_forall fun y' hy' => by
                rw [norm_norm]; exact hpt_r y' hy'))
          rw [Real.norm_eq_abs] at h1
          calc _ ≤ ∫ _ in E, ((2 * R ^ 2 + 4 * R * M_W) * lam ^ 2 * M_q * |u| ^ (-3 : ℤ)) :=
                h1.trans (MeasureTheory.setIntegral_mono_on hint_n (integrableOn_const (hs := hE_fin)) hE_meas hpt_r)
            _ = (volume E).toReal * ((2 * R ^ 2 + 4 * R * M_W) * lam ^ 2 * M_q * |u| ^ (-3 : ℤ)) := by
                rw [MeasureTheory.setIntegral_const, Measure.real_def, smul_eq_mul]
            _ ≤ μE * ((2 * R ^ 2 + 4 * R * M_W) * lam ^ 2 * M_q * |u| ^ (-3 : ℤ)) :=
                mul_le_mul_of_nonneg_right hμE (by positivity)
            _ = _ := by ring
        calc (2 * π)⁻¹ * |χ u| * |∫ y' in E, _|
            ≤ (2 * π)⁻¹ * |χ u| * ((2 * R ^ 2 + 4 * R * M_W) * lam ^ 2 * M_q * μE * |u| ^ (-3 : ℤ)) := by gcongr
          _ = _ := by ring
    have hle_rem' : |∫ u : ℝ, rem' u| ≤
        (2 * π)⁻¹ * (16 * R ^ 2 * M_q * μE + 32 * R * M_W * M_q * μE) * (1 / d₁ + 1 / d₂) := by
      have h1 := MeasureTheory.norm_integral_le_integral_norm (f := rem') (μ := volume)
      rw [Real.norm_eq_abs] at h1
      have h2 : ∫ u : ℝ, ‖rem' u‖ ≤
          (2 * π)⁻¹ * (2 * R ^ 2 + 4 * R * M_W) * lam ^ 2 * M_q * μE * ∫ u : ℝ, |χ u| * |u| ^ (-3 : ℤ) := by
        rw [← MeasureTheory.integral_const_mul]
        exact MeasureTheory.integral_mono hint_rem'.norm (hint_u3.const_mul _) fun u => by
          rw [Real.norm_eq_abs]; exact hrem'_pt u
      have hmin_sq : 1 / (min d₁ d₂) ^ 2 ≤ 1 / d₁ + 1 / d₂ := by
        have h1' : 1 / (min d₁ d₂) ^ 2 ≤ 1 / min d₁ d₂ := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]; nlinarith [hmin_ge1]
        have h2' : 1 / min d₁ d₂ ≤ 1 / d₁ + 1 / d₂ := by
          rcases le_total d₁ d₂ with h | h
          · rw [min_eq_left h]; linarith [show 0 ≤ 1 / d₂ by positivity]
          · rw [min_eq_right h]; linarith [show 0 ≤ 1 / d₁ by positivity]
        linarith
      calc |∫ u : ℝ, rem' u|
          ≤ (2 * π)⁻¹ * (2 * R ^ 2 + 4 * R * M_W) * lam ^ 2 * M_q * μE * (8 / (lam ^ 2 * (min d₁ d₂) ^ 2)) :=
            (h1.trans h2).trans (mul_le_mul_of_nonneg_left hle_u3 (by positivity))
        _ = (2 * π)⁻¹ * (16 * R ^ 2 * M_q * μE + 32 * R * M_W * M_q * μE) * (1 / (min d₁ d₂) ^ 2) := by
            field_simp [hlam.ne', (lt_min hd₁_pos hd₂_pos).ne']; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hmin_sq (by positivity)
    have hsplit_tot : ∫ u : ℝ, F_in' x₀ u =
        (2 * π)⁻¹ * (∫ u : ℝ, χ u * |u|⁻¹ * Q' (x₀ - u)) + ∫ u : ℝ, rem' u := by
      have heq : (fun u => F_in' x₀ u) = fun u => (2 * π)⁻¹ * (χ u * |u|⁻¹ * Q' (x₀ - u)) + rem' u := by
        ext u; dsimp only [rem']; ring
      rw [heq, MeasureTheory.integral_add (hint_Q'.const_mul _) hint_rem', MeasureTheory.integral_const_mul]
    rw [hsplit_tot]
    calc |(2 * π)⁻¹ * (∫ u : ℝ, χ u * |u|⁻¹ * Q' (x₀ - u)) + ∫ u : ℝ, rem' u|
        ≤ |(2 * π)⁻¹ * (∫ u : ℝ, χ u * |u|⁻¹ * Q' (x₀ - u))| + |∫ u : ℝ, rem' u| := abs_add_le _ _
      _ = (2 * π)⁻¹ * |∫ u : ℝ, χ u * |u|⁻¹ * Q' (x₀ - u)| + |∫ u : ℝ, rem' u| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
      _ ≤ (2 * π)⁻¹ * (C_ϱ * (M_q * μE / lam) * (1 / d₁ + 1 / d₂)) +
            (2 * π)⁻¹ * (16 * R ^ 2 * M_q * μE + 32 * R * M_W * M_q * μE) * (1 / d₁ + 1 / d₂) :=
          add_le_add (mul_le_mul_of_nonneg_left hle_Q' (by positivity)) hle_rem'
      _ = C * (1 / d₁ + 1 / d₂) := by dsimp only [C]; ring

end SQG.FullTail
