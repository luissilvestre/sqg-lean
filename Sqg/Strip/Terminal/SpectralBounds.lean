/-
Spectral gap, tuning asymptotics, and high-frequency coercivity for Section 10 (`s:terminal`).

All proofs here are 100% verified (0 `sorry`s in this file, depending only on the upstream
statements in `Sqg.Strip.Spectrum` and `Sqg.Strip.Wave`):

* `apStrict_one_core`: `𝒫 = 0` when `N = 1` (`sqg.tex` line 1950).
* `tuned_gap`: `c₁ μ² ≤ λ_c - λ_f ≤ C₁ μ²` and `(5/4) λ_c ≤ (3/2) λ_f` from `Tuned` for large `L`.
* `high_freq_D_coercive`, `high_freq_K_coercive`: uniform comparability of `𝒟(κ, B)` and
  `𝒦(κ, B)` to `(1 + B) id` for `κ ≥ (5/4) λ_c`, `B ≥ 0` (`sqg.tex` line 1917).
* `level_S_bound`: exact formula and polynomial bounds on `S = (log Q)² / h` for large `L`
  (`sqg.tex` line 2022).
-/
import Sqg.Strip.Wave

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.Terminal

/-! ### Helper: `N = 1` implies `Ap = ∅` (`sqg.tex` line 1950) -/

/-- When `N = 1`, no integer frequency `n ≥ 1` satisfies `σ_f(n) > h`, because `σ_f(1) = h` and
for `n ≥ 2` we have `n λ_f ≥ 2 (λ_c / 2) = λ_c`, where `Δ ≥ 0` and hence `σ_f = 0`. -/
theorem apStrict_one_core {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ L₀ : ℝ, ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (Ap : Finset ℕ), L₀ ≤ lv.L →
      Tuned S lv.L lamf q Pv →
      (∀ n : ℕ, n ∈ Ap ↔ 1 ≤ n ∧ lv.h lamf < S.sigma (lamf * n / (1 : ℕ)) 0) →
      Ap = ∅ := by
  refine ⟨1, fun lv lamf q Pv Ap hL hT hAp => ?_⟩
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hlamf_pos : 0 < lamf := by linarith [hT.near]
  have hLpos : 0 < lv.L := by linarith
  have hh_pos : 0 < lv.h lamf := div_pos hlamf_pos (pow_pos hLpos 12)
  rw [Finset.eq_empty_iff_forall_notMem]
  intro n hn
  obtain ⟨hn1, hgt⟩ := (hAp n).1 hn
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · -- `n = 1`: `σ_f(1) = λ_f · L^{-12} = h`, contradicting `h < σ_f(1)`.
    have harg : lamf * (1 : ℕ) / (1 : ℕ) = lamf := by simp
    rw [harg] at hgt
    have hz : S.zOf lamf 0 = (lv.L ^ 12)⁻¹ := zOf_eq hS lamf 0 hlamf_pos le_rfl hT.crit
    have hsig : S.sigma lamf 0 = lv.h lamf := by
      rw [Shear.sigma, hz, Level.h, div_eq_mul_inv]
    linarith
  · -- `n ≥ 2`: `κ = n λ_f ≥ 2 (λ_c / 2) = λ_c`, so `Δ(κ, 0) ≥ 0` and `σ_f(n) = 0`.
    have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hκ_eq : lamf * (n : ℕ) / (1 : ℕ) = lamf * (n : ℝ) := by simp
    rw [hκ_eq] at hgt
    set κ : ℝ := lamf * (n : ℝ)
    have hκ_ge : S.lamC ≤ κ := by
      have : 2 * lamf ≤ κ := by
        dsimp [κ]
        nlinarith [hlamf_pos]
      linarith [hT.near]
    have hκ_pos : 0 < κ := lt_of_lt_of_le hlc hκ_ge
    have hDelta_nonneg : ¬ S.Delta κ 0 < 0 := by
      rcases eq_or_lt_of_le hκ_ge with hEq | hLt
      · rw [← hEq]
        change ¬ S.Delta (S.kappaC 0) 0 < 0
        rw [(blocks_crossing hS 0 le_rfl).2.1]
        exact lt_irrefl 0
      · exact not_lt.2 ((blocks_crossing hS 0 le_rfl).2.2.2.2.2 κ hLt).le
    have hnot_crit : ¬ ∃ z q' Pv', S.IsCritical κ 0 z q' Pv' := by
      rwa [critical_iff hS κ 0 hκ_pos le_rfl]
    have hz0 : S.zOf κ 0 = 0 := by
      unfold Shear.zOf
      exact dite_eq_right (fun h => absurd h hnot_crit)
    have hsig0 : S.sigma κ 0 = 0 := by
      rw [Shear.sigma, hz0, mul_zero]
    linarith

/-! ### Tuning gap `λ_c - λ_f ≍ L^{-24}` from `Tuned` -/

/-- From `Tuned S L lamf q Pv` alone (without re-invoking `exists_tuned`), for `L` sufficiently
large we automatically have `c₁ L^{-24} ≤ λ_c - λ_f ≤ C₁ L^{-24}`, `lamf ≥ (5/6) λ_c`, and
`(3/2) lamf ≥ (5/4) λ_c`. -/
theorem tuned_gap {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ c₁ C₁ L₀ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 1 ≤ L₀ ∧
      ∀ (L lamf : ℝ) (q Pv : ℝ → ℝ), L₀ ≤ L → Tuned S L lamf q Pv →
        c₁ * ((L ^ 12)⁻¹) ^ 2 ≤ S.lamC - lamf ∧
        S.lamC - lamf ≤ C₁ * ((L ^ 12)⁻¹) ^ 2 ∧
        (5 / 6 : ℝ) * S.lamC ≤ lamf ∧
        (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lamf := by
  obtain ⟨δ, c', C', hδ, hδ_lt, hc', hup⟩ := frozen_upper hS
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  set δ' : ℝ := min δ (S.lamC / 6) with hδ'_def
  have hδ'_pos : 0 < δ' := lt_min hδ (by linarith)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have hδ'_6 : δ' ≤ S.lamC / 6 := min_le_right _ _
  -- On `[λ_c / 2, λ_c - δ']`, `zOf · 0` is continuous and strictly positive, hence has a positive min.
  have hab : S.lamC / 2 ≤ S.lamC - δ' := by linarith
  have hsub : Icc (S.lamC / 2) (S.lamC - δ') ⊆ Ioo 0 S.lamC := by
    intro κ hκ
    exact ⟨by linarith [hκ.1], by linarith [hκ.2]⟩
  have hcont : ContinuousOn (fun κ => S.zOf κ 0) (Icc (S.lamC / 2) (S.lamC - δ')) :=
    (zOf_continuousOn hS).mono hsub
  obtain ⟨κ₀, hκ₀_mem, hκ₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hcont
  have hκ₀_Ioo : κ₀ ∈ Ioo 0 S.lamC := hsub hκ₀_mem
  have hDelta_neg : S.Delta κ₀ 0 < 0 :=
    (blocks_crossing hS 0 le_rfl).2.2.2.2.1 κ₀ hκ₀_Ioo.1 hκ₀_Ioo.2
  obtain ⟨z₀, q₀, P₀, hcr₀⟩ := (critical_iff hS κ₀ 0 hκ₀_Ioo.1 le_rfl).2 hDelta_neg
  have hz₀_eq : S.zOf κ₀ 0 = z₀ := zOf_eq hS κ₀ 0 hκ₀_Ioo.1 le_rfl hcr₀
  have hz₀_pos : 0 < S.zOf κ₀ 0 := hz₀_eq ▸ hcr₀.z_pos
  -- Positivity of `C'` from `hup` at `λ_c - δ'`:
  obtain ⟨zu, qu, Pu, hcru, hlowu, huppu, -⟩ :=
    hup (S.lamC - δ') (by linarith) (by linarith)
  have hC'_pos : 0 < C' := by
    have h1 : 0 < c' * √(S.lamC - (S.lamC - δ')) := mul_pos hc' (sqrt_pos.2 (by linarith))
    have h2 : 0 < C' * √(S.lamC - (S.lamC - δ')) := by linarith
    by_contra hle
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) (sqrt_nonneg (S.lamC - (S.lamC - δ')))
    linarith
  set c₁ : ℝ := (S.lamC / (2 * C')) ^ 2
  set C₁ : ℝ := (S.lamC / c') ^ 2
  set L₀ : ℝ := max 1 (2 / S.zOf κ₀ 0)
  refine ⟨c₁, C₁, L₀, by positivity, by positivity, le_max_left _ _, ?_⟩
  intro L lamf q Pv hL hT
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLpos : 0 < L := by linarith
  have hL_z : 2 / S.zOf κ₀ 0 ≤ L := (le_max_right _ _).trans hL
  have hlamf_pos : 0 < lamf := by linarith [hT.near]
  have hμ_pos : 0 < (L ^ 12)⁻¹ := by positivity
  -- Show `L^{-12} < S.zOf κ₀ 0`, so `lamf` cannot lie in `[λ_c/2, λ_c - δ']`.
  have hμ_lt : (L ^ 12)⁻¹ < S.zOf κ₀ 0 := by
    have hpow : L ≤ L ^ 12 := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 12 := pow_le_pow_right₀ hL1 (by norm_num)
    have h1 : (L ^ 12)⁻¹ ≤ L⁻¹ := inv_anti₀ hLpos hpow
    have h2 : L⁻¹ ≤ S.zOf κ₀ 0 / 2 := by
      rw [inv_le_comm₀ hLpos (half_pos hz₀_pos)]
      simpa [div_eq_mul_inv] using hL_z
    linarith
  have hz_lamf : S.zOf lamf 0 = (L ^ 12)⁻¹ := zOf_eq hS lamf 0 hlamf_pos le_rfl hT.crit
  have hlamf_gt : S.lamC - δ' < lamf := by
    by_contra hle
    have hmem : lamf ∈ Icc (S.lamC / 2) (S.lamC - δ') := ⟨hT.near, not_lt.1 hle⟩
    have hmin : S.zOf κ₀ 0 ≤ S.zOf lamf 0 := hκ₀_min hmem
    linarith
  have hlamf_56 : (5 / 6 : ℝ) * S.lamC ≤ lamf := by linarith
  have hlamf_54 : (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lamf := by linarith
  -- Now apply `frozen_upper` at `lamf ∈ [λ_c - δ, λ_c)`.
  obtain ⟨z, q', P', hcr, hlow, hupp, -⟩ := hup lamf (by linarith) hT.lt
  have hzeq : z = (L ^ 12)⁻¹ := by
    have := zOf_eq hS lamf 0 hlamf_pos le_rfl hcr
    linarith
  rw [hzeq] at hlow hupp
  have hgap_nonneg : 0 ≤ S.lamC - lamf := by linarith [hT.lt]
  refine ⟨?_, ?_, hlamf_56, hlamf_54⟩
  · -- lower bound: `S.lamC / 2 * μ ≤ lamf * μ ≤ C' * √(λ_c - λ_f)`
    have h1 : (S.lamC / 2) * (L ^ 12)⁻¹ ≤ C' * √(S.lamC - lamf) := by
      have : (S.lamC / 2) * (L ^ 12)⁻¹ ≤ lamf * (L ^ 12)⁻¹ :=
        mul_le_mul_of_nonneg_right hT.near hμ_pos.le
      linarith
    have h2 : (S.lamC / (2 * C')) * (L ^ 12)⁻¹ ≤ √(S.lamC - lamf) := by
      have : (S.lamC / (2 * C')) * (L ^ 12)⁻¹ = (S.lamC / 2) * (L ^ 12)⁻¹ / C' := by ring
      rw [this, div_le_iff₀ hC'_pos]
      linarith
    calc c₁ * ((L ^ 12)⁻¹) ^ 2 = ((S.lamC / (2 * C')) * (L ^ 12)⁻¹) ^ 2 := by dsimp [c₁]; ring
      _ ≤ √(S.lamC - lamf) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = S.lamC - lamf := sq_sqrt hgap_nonneg
  · -- upper bound: `c' * √(λ_c - λ_f) ≤ lamf * μ ≤ S.lamC * μ`
    have h1 : c' * √(S.lamC - lamf) ≤ S.lamC * (L ^ 12)⁻¹ := by
      have : lamf * (L ^ 12)⁻¹ ≤ S.lamC * (L ^ 12)⁻¹ :=
        mul_le_mul_of_nonneg_right hT.lt.le hμ_pos.le
      linarith
    have h2 : √(S.lamC - lamf) ≤ (S.lamC / c') * (L ^ 12)⁻¹ := by
      have : (S.lamC / c') * (L ^ 12)⁻¹ = S.lamC * (L ^ 12)⁻¹ / c' := by ring
      rw [this, le_div_iff₀ hc']
      linarith
    calc S.lamC - lamf = √(S.lamC - lamf) ^ 2 := (sq_sqrt hgap_nonneg).symm
      _ ≤ ((S.lamC / c') * (L ^ 12)⁻¹) ^ 2 := pow_le_pow_left₀ (sqrt_nonneg _) h2 2
      _ = C₁ * ((L ^ 12)⁻¹) ^ 2 := by dsimp [C₁]; ring

/-! ### High-frequency coercivity of `𝒟(κ, B)` and `𝒦(κ, B)` (`sqg.tex` line 1917) -/

private lemma ip_nonneg {S : Shear} (hlo : S.P.lo ≤ S.P.hi) (e : ℝ → ℝ) :
    0 ≤ S.ip e e := by
  unfold Shear.ip
  have h : 0 ≤ ∫ y in S.P.lo..S.P.hi, e y * e y :=
    intervalIntegral.integral_nonneg hlo (fun y _ => mul_self_nonneg (e y))
  linarith

private lemma intervalIntegrable_mul_of_L2 {S : Shear} (hlo : S.P.lo ≤ S.P.hi)
    {e f : ℝ → ℝ} (he : S.L2 e) (hf : S.L2 f) :
    IntervalIntegrable (fun y => e y * f y) volume S.P.lo S.P.hi := by
  have hint : IntegrableOn (fun y => e y * f y) (Icc S.P.lo S.P.hi) volume :=
    he.integrable_mul hf
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlo]
  exact hint.mono_set Ioc_subset_Icc_self

private lemma ip_cauchy_schwarz {S : Shear} (hlo : S.P.lo ≤ S.P.hi)
    {e f : ℝ → ℝ} (he : S.L2 e) (hf : S.L2 f) :
    |S.ip e f| ≤ √(S.ip e e) * √(S.ip f f) := by
  have h1 := intervalIntegrable_mul_of_L2 hlo he he
  have h2 := intervalIntegrable_mul_of_L2 hlo hf hf
  have h12 := intervalIntegrable_mul_of_L2 hlo he hf
  have hquad : ∀ t : ℝ, 0 ≤ S.ip e e + 2 * t * S.ip e f + t ^ 2 * S.ip f f := by
    intro t
    have hnn : 0 ≤ 2 * ∫ y in S.P.lo..S.P.hi, (e y + t * f y) * (e y + t * f y) := by
      have : 0 ≤ ∫ y in S.P.lo..S.P.hi, (e y + t * f y) * (e y + t * f y) :=
        intervalIntegral.integral_nonneg hlo (fun y _ => mul_self_nonneg (e y + t * f y))
      linarith
    have hexp : (fun y => (e y + t * f y) * (e y + t * f y)) =
        fun y => e y * e y + (2 * t) * (e y * f y) + (t ^ 2) * (f y * f y) := by
      ext y; ring
    rw [hexp, intervalIntegral.integral_add (h1.add (h12.const_mul _)) (h2.const_mul _),
      intervalIntegral.integral_add h1 (h12.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    unfold Shear.ip
    linarith
  have hee : 0 ≤ S.ip e e := ip_nonneg hlo e
  have hff : 0 ≤ S.ip f f := ip_nonneg hlo f
  have hsq : S.ip e f ^ 2 ≤ S.ip e e * S.ip f f := by
    rcases eq_or_lt_of_le hff with h0 | hpos
    · have hlin : ∀ t : ℝ, 0 ≤ S.ip e e + 2 * t * S.ip e f := by
        intro t; have := hquad t; rw [← h0, mul_zero, add_zero] at this; exact this
      have heq0 : S.ip e f = 0 := by
        by_contra hne
        have := hlin (-(S.ip e e + 1) / (2 * S.ip e f))
        have hcalc : 2 * (-(S.ip e e + 1) / (2 * S.ip e f)) * S.ip e f = -(S.ip e e + 1) := by
          field_simp
        linarith
      rw [heq0, ← h0]; norm_num
    · have := hquad (-S.ip e f / S.ip f f)
      have hcalc : S.ip e e + 2 * (-S.ip e f / S.ip f f) * S.ip e f +
          (-S.ip e f / S.ip f f) ^ 2 * S.ip f f = S.ip e e - S.ip e f ^ 2 / S.ip f f := by
        field_simp; ring
      rw [hcalc] at this
      have : S.ip e f ^ 2 / S.ip f f ≤ S.ip e e := by linarith
      rwa [div_le_iff₀ hpos] at this
  calc |S.ip e f| = √(S.ip e f ^ 2) := (sqrt_sq_eq_abs _).symm
    _ ≤ √(S.ip e e * S.ip f f) := sqrt_le_sqrt hsq
    _ = √(S.ip e e) * √(S.ip f f) := sqrt_mul hee _

private lemma ip_u_u_eq_one {S : Shear} (hstrip : S.P.IsStrip) : S.ip S.u S.u = 1 := by
  have hφpos : 0 < S.P.normSqφ := by
    unfold Profile.normSqφ
    have hcont : ContinuousOn (fun y => S.P.φ y ^ 2) (Icc S.P.lo S.P.hi) :=
      (hstrip.φ_smooth.continuous.pow 2).continuousOn
    have hmid : (S.P.lo + S.P.hi) / 2 ∈ Ioo S.P.lo S.P.hi :=
      ⟨by linarith [hstrip.lo_lt_hi], by linarith [hstrip.lo_lt_hi]⟩
    have hpos_mid : 0 < S.P.φ ((S.P.lo + S.P.hi) / 2) ^ 2 :=
      pow_pos (hstrip.φ_pos _ hmid) 2
    have h1 : 0 < ∫ y in S.P.lo..S.P.hi, S.P.φ y ^ 2 :=
      intervalIntegral.integral_pos hstrip.lo_lt_hi hcont (fun y _ => sq_nonneg _)
        ⟨(S.P.lo + S.P.hi) / 2, Ioo_subset_Icc_self hmid, hpos_mid⟩
    linarith
  unfold Shear.ip Shear.u
  have hfun : (fun y => (S.P.φ y / √S.P.normSqφ) * (S.P.φ y / √S.P.normSqφ)) =
      fun y => (S.P.normSqφ)⁻¹ * (S.P.φ y ^ 2) := by
    ext y
    rw [div_mul_div_comm, ← sq, ← sq, sq_sqrt hφpos.le, div_eq_inv_mul]
  rw [hfun, intervalIntegral.integral_const_mul]
  have hdef : 2 * ∫ y in S.P.lo..S.P.hi, S.P.φ y ^ 2 = S.P.normSqφ := rfl
  have : 2 * (S.P.normSqφ⁻¹ * ∫ y in S.P.lo..S.P.hi, S.P.φ y ^ 2) =
      S.P.normSqφ⁻¹ * (2 * ∫ y in S.P.lo..S.P.hi, S.P.φ y ^ 2) := by ring
  rw [this, hdef, inv_mul_cancel₀ hφpos.ne']

private lemma L2_u {S : Shear} (hstrip : S.P.IsStrip) : S.L2 S.u := by
  unfold Shear.L2 Shear.u
  have hcont : ContinuousOn (fun y => S.P.φ y / √S.P.normSqφ) S.P.Eplus :=
    (hstrip.φ_smooth.continuous.div_const _).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have : IsFiniteMeasure (volume.restrict S.P.Eplus) :=
    ⟨by simp [Profile.Eplus, Real.volume_Icc]⟩
  exact MemLp.of_bound (hcont.aestronglyMeasurable measurableSet_Icc) M
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hM))

private lemma delta_mul_ip_le_opD {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {κ : ℝ} (hκ : 0 < κ) {e : ℝ → ℝ} (he : S.L2 e) :
    S.Delta κ 0 * S.ip e e ≤ S.ip e (S.opD κ 0 e) := by
  have hlo : S.P.lo ≤ S.P.hi := hS.strip.lo_lt_hi.le
  have hB := hS.blocks κ 0 hκ le_rfl
  have hee : 0 ≤ S.ip e e := ip_nonneg hlo e
  have huL2 : S.L2 S.u := L2_u hS.strip
  have hu1 : S.ip S.u S.u = 1 := ip_u_u_eq_one hS.strip
  have hbdd : BddBelow {a | ∃ f, S.L2 f ∧ S.ip f f = 1 ∧ a = S.ip f (S.opD κ 0 f) / (1 + 0)} := by
    refine ⟨-(|C| + |S.mstar κ 0|), ?_⟩
    rintro a ⟨f, hf, hf1, rfl⟩
    have hAb := hB.A_bound f f hf hf
    rw [hf1, sqrt_one, mul_one, mul_one] at hAb
    have hcs : |S.ip f S.u| ≤ 1 := by
      have := ip_cauchy_schwarz hlo hf huL2
      rwa [hf1, hu1, sqrt_one, mul_one] at this
    have hsym : S.ip S.u f = S.ip f S.u := by
      unfold Shear.ip; congr 1; apply intervalIntegral.integral_congr; intro y _; ring
    rw [hsym] at hAb
    have hsq1 : S.ip f S.u * S.ip f S.u ≤ 1 := by
      have h1 : |S.ip f S.u| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      simpa [sq_abs, sq] using h1
    have hprod_le : |S.mstar κ 0 * S.ip f S.u * S.ip f S.u| ≤ |S.mstar κ 0| := by
      rw [mul_assoc, abs_mul, abs_of_nonneg (mul_self_nonneg (S.ip f S.u))]
      calc |S.mstar κ 0| * (S.ip f S.u * S.ip f S.u) ≤ |S.mstar κ 0| * 1 :=
            mul_le_mul_of_nonneg_left hsq1 (abs_nonneg _)
        _ = |S.mstar κ 0| := mul_one _
    have h1 := (abs_le.1 hAb).1
    have h2 := (abs_le.1 hprod_le).2
    have hC : -|C| ≤ -C := neg_le_neg (le_abs_self C)
    linarith
  rcases eq_or_lt_of_le hee with h0 | hpos
  · have hcs := ip_cauchy_schwarz hlo he (hB.D_L2 e he)
    rw [← h0, sqrt_zero, zero_mul] at hcs
    have hzero : S.ip e (S.opD κ 0 e) = 0 := abs_nonpos_iff.1 hcs
    rw [← h0, mul_zero, hzero]
  · set r : ℝ := (√(S.ip e e))⁻¹
    have hr_pos : 0 < r := inv_pos.2 (sqrt_pos.2 hpos)
    let f : ℝ → ℝ := fun y => r * e y
    have hf_L2 : S.L2 f := he.const_mul r
    have hf_ip : S.ip f f = 1 := by
      unfold Shear.ip
      have hfun : (fun y => f y * f y) = fun y => r ^ 2 * (e y * e y) := by ext y; dsimp [f]; ring
      rw [hfun, intervalIntegral.integral_const_mul]
      have : 2 * (r ^ 2 * ∫ y in S.P.lo..S.P.hi, e y * e y) = r ^ 2 * S.ip e e := by
        unfold Shear.ip; ring
      rw [this]
      dsimp [r]
      rw [inv_pow, sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have hopD_scale : ∀ y, S.opD κ 0 f y = r * S.opD κ 0 e y := by
      intro y
      unfold Shear.opD Shear.Gev
      have hfun : (fun y' => (S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * f y')) =
          fun y' => r * ((S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * e y')) := by
        ext y'; dsimp [f]; ring
      rw [hfun, intervalIntegral.integral_const_mul]
      dsimp [f]; ring
    have hf_opD : S.ip f (S.opD κ 0 f) = r ^ 2 * S.ip e (S.opD κ 0 e) := by
      unfold Shear.ip
      have hfun : (fun y => f y * S.opD κ 0 f y) = fun y => r ^ 2 * (e y * S.opD κ 0 e y) := by
        ext y; rw [hopD_scale]; dsimp [f]; ring
      rw [hfun, intervalIntegral.integral_const_mul]
      ring
    have hmem : S.ip f (S.opD κ 0 f) / (1 + 0) ∈
        {a | ∃ g, S.L2 g ∧ S.ip g g = 1 ∧ a = S.ip g (S.opD κ 0 g) / (1 + 0)} :=
      ⟨f, hf_L2, hf_ip, rfl⟩
    have hle : S.Delta κ 0 ≤ S.ip f (S.opD κ 0 f) / (1 + 0) := csInf_le hbdd hmem
    rw [add_zero, div_one, hf_opD] at hle
    have hr2 : r ^ 2 = (S.ip e e)⁻¹ := by dsimp [r]; rw [inv_pow, sq_sqrt hpos.le]
    rw [hr2, inv_mul_eq_div, le_div_iff₀ hpos] at hle
    exact hle

/-- **High-frequency coercivity of `𝒟(κ, B)`** (`sqg.tex` line 1917): for `κ ≥ (5/4) λ_c` and
`B ≥ 0`, given monotonicity `𝒟((5/4)λ_c, 0) ≤ 𝒟(κ, 0)` (supplied by `Passage.forms_monotone`),
we have `c₀ (1 + B) ‖e‖² ≤ ⟨e, 𝒟(κ, B) e⟩ ≤ C₀ (1 + B) ‖e‖²`. -/
theorem high_freq_D_coercive {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ (κ B : ℝ) (e : ℝ → ℝ),
      (5 / 4 : ℝ) * S.lamC ≤ κ → 0 ≤ B → S.L2 e →
      S.ip e (S.opD ((5 / 4 : ℝ) * S.lamC) 0 e) ≤ S.ip e (S.opD κ 0 e) →
      c₀ * (1 + B) * S.ip e e ≤ S.ip e (S.opD κ B e) ∧
      S.ip e (S.opD κ B e) ≤ C₀ * (1 + B) * S.ip e e := by
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  set κ₀ : ℝ := (5 / 4 : ℝ) * S.lamC
  have hκ₀_pos : 0 < κ₀ := by positivity
  have hκ₀_gt : S.lamC < κ₀ := by dsimp [κ₀]; linarith
  have hDelta0 : 0 < S.Delta κ₀ 0 := (blocks_crossing hS 0 le_rfl).2.2.2.2.2 κ₀ hκ₀_gt
  have hlo_pos : 0 < S.P.lo := hS.strip.lo_pos
  have hlo : S.P.lo ≤ S.P.hi := hS.strip.lo_lt_hi.le
  set c₀ : ℝ := min (S.Delta κ₀ 0) S.P.lo
  set C₀ : ℝ := |C| + 1
  refine ⟨c₀, C₀, lt_min hDelta0 hlo_pos, by positivity, fun κ B e hκ hB he hmono => ?_⟩
  have hκ_pos : 0 < κ := lt_of_lt_of_le hκ₀_pos hκ
  have hB1 : 0 < 1 + B := by linarith
  have hee : 0 ≤ S.ip e e := ip_nonneg hlo e
  have hdecomp : ∀ y ∈ Icc S.P.lo S.P.hi, S.opD κ B e y = S.opD κ 0 e y + B * y * e y := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hlo_pos hy.1
    have hU_pos : 0 < S.U y := lt_of_lt_of_le hS.c_pos (hS.U_lower y hy)
    have hUB_pos : 0 < S.U y + B * y := by nlinarith
    unfold Shear.opD Shear.UB
    rw [zero_mul, add_zero, abs_of_pos hUB_pos, abs_of_pos hU_pos]
    ring
  have hint_By : IntervalIntegrable (fun y => B * y * (e y * e y)) volume S.P.lo S.P.hi := by
    have hee_int : IntegrableOn (fun y => e y * e y) (Icc S.P.lo S.P.hi) volume :=
      he.integrable_mul he
    have hcont : ContinuousOn (fun y => B * y) (Icc S.P.lo S.P.hi) :=
      (continuous_const.mul continuous_id).continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hprod : IntegrableOn (fun y => (B * y) * (e y * e y)) (Icc S.P.lo S.P.hi) volume :=
      hee_int.bdd_mul (hcont.aestronglyMeasurable measurableSet_Icc)
        ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hM))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlo]
    exact hprod.mono_set Ioc_subset_Icc_self
  have hip_eq : S.ip e (S.opD κ B e) = S.ip e (S.opD κ 0 e) +
      2 * ∫ y in S.P.lo..S.P.hi, B * y * (e y * e y) := by
    have hD0_L2 : S.L2 (S.opD κ 0 e) := (hS.blocks κ 0 hκ_pos le_rfl).D_L2 e he
    have hint1 : IntervalIntegrable (fun y => e y * S.opD κ 0 e y) volume S.P.lo S.P.hi :=
      intervalIntegrable_mul_of_L2 hlo he hD0_L2
    unfold Shear.ip
    have hcongr : ∫ y in S.P.lo..S.P.hi, e y * S.opD κ B e y =
        ∫ y in S.P.lo..S.P.hi, (e y * S.opD κ 0 e y + B * y * (e y * e y)) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hlo] at hy
      dsimp only
      rw [hdecomp y hy]
      ring
    rw [hcongr, intervalIntegral.integral_add hint1 hint_By]
    ring
  constructor
  · have hlow0 : S.Delta κ₀ 0 * S.ip e e ≤ S.ip e (S.opD κ 0 e) :=
      (delta_mul_ip_le_opD hS hκ₀_pos he).trans hmono
    have hint_ee := intervalIntegrable_mul_of_L2 hlo he he
    have hlowB : B * S.P.lo * S.ip e e ≤ 2 * ∫ y in S.P.lo..S.P.hi, B * y * (e y * e y) := by
      have h1 : ∫ y in S.P.lo..S.P.hi, (B * S.P.lo) * (e y * e y) ≤
          ∫ y in S.P.lo..S.P.hi, B * y * (e y * e y) := by
        apply intervalIntegral.integral_mono_on hlo (hint_ee.const_mul _) hint_By
        intro y hy
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy.1 hB) (mul_self_nonneg _)
      rw [intervalIntegral.integral_const_mul] at h1
      unfold Shear.ip
      linarith
    have hc0_1 : c₀ ≤ S.Delta κ₀ 0 := min_le_left _ _
    have hc0_2 : c₀ ≤ S.P.lo := min_le_right _ _
    rw [hip_eq]
    nlinarith [mul_le_mul_of_nonneg_right hc0_1 hee,
      mul_le_mul_of_nonneg_right hc0_2 (mul_nonneg hB hee)]
  · have hBk := hS.blocks κ B hκ_pos hB
    have hAb := hBk.A_bound e e he he
    have hsym : S.ip S.u e = S.ip e S.u := by
      unfold Shear.ip; congr 1; apply intervalIntegral.integral_congr; intro y _; ring
    rw [hsym, mul_assoc C, mul_self_sqrt hee] at hAb
    have hmstar_nn : 0 ≤ S.mstar κ B := by
      unfold Shear.mstar Profile.normSqφ
      have h1 : 0 ≤ ∫ y in S.P.lo..S.P.hi, S.P.φ y ^ 2 :=
        intervalIntegral.integral_nonneg hlo (fun y _ => sq_nonneg _)
      have h2 : 0 ≤ max (log (1 / κ)) 0 := le_max_right _ _
      positivity
    have hterm_nn : 0 ≤ S.mstar κ B * S.ip e S.u * S.ip e S.u := by
      rw [mul_assoc]; exact mul_nonneg hmstar_nn (mul_self_nonneg _)
    have h1 := (abs_le.1 hAb).2
    have hdiv : S.ip e (S.opD κ B e) / (1 + B) ≤ C₀ * S.ip e e := by
      have hCle : C ≤ C₀ := (le_abs_self C).trans (by dsimp [C₀]; linarith)
      nlinarith [mul_le_mul_of_nonneg_right hCle hee]
    have := (div_le_iff₀ hB1).1 hdiv
    linarith

/-- **High-frequency coercivity of `𝒦(κ, B)`** (`sqg.tex` line 1917): for `κ ≥ (5/4) λ_c` and
`B ≥ 0`, `c₀ (1 + B) ‖e‖² ≤ ⟨e, 𝒦(κ, B) e⟩ ≤ C₀ (1 + B) ‖e‖²`. -/
theorem high_freq_K_coercive {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ (κ B : ℝ) (e : ℝ → ℝ),
      (5 / 4 : ℝ) * S.lamC ≤ κ → 0 ≤ B → S.L2 e →
      c₀ * (1 + B) * S.ip e e ≤ S.ip e (S.opK κ B e) ∧
      S.ip e (S.opK κ B e) ≤ C₀ * (1 + B) * S.ip e e := by
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  set κ₀ : ℝ := (5 / 4 : ℝ) * S.lamC
  have hκ₀_pos : 0 < κ₀ := by positivity
  set ϑ₀ : ℝ := min 1 (κ₀ ^ 2)
  have hϑ₀_pos : 0 < ϑ₀ := lt_min zero_lt_one (pow_pos hκ₀_pos 2)
  have hlo : S.P.lo ≤ S.P.hi := hS.strip.lo_lt_hi.le
  have huL2 : S.L2 S.u := L2_u hS.strip
  have hu1 : S.ip S.u S.u = 1 := ip_u_u_eq_one hS.strip
  refine ⟨c * ϑ₀, |C| + 1, mul_pos hS.c_pos hϑ₀_pos, by positivity, fun κ B e hκ hB he => ?_⟩
  have hκ_pos : 0 < κ := lt_of_lt_of_le hκ₀_pos hκ
  have hB1 : 0 < 1 + B := by linarith
  have hee : 0 ≤ S.ip e e := ip_nonneg hlo e
  have hBk := hS.blocks κ B hκ_pos hB
  have hcs : S.ip S.u e ^ 2 ≤ S.ip e e := by
    have h1 := ip_cauchy_schwarz hlo huL2 he
    rw [hu1, sqrt_one, one_mul] at h1
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs, sq_sqrt hee] at h2
  have hϑ_ge : ϑ₀ ≤ vartheta κ B := by
    unfold vartheta ell
    apply min_le_min le_rfl
    have h1 : 1 ≤ 1 + max (log (1 / κ)) 0 := by linarith [le_max_right (log (1 / κ)) 0]
    have h2 : κ₀ ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ hκ₀_pos.le hκ 2
    nlinarith [sq_nonneg κ]
  have hϑ_le : vartheta κ B ≤ 1 := min_le_left _ _
  have hϑ₀_le : ϑ₀ ≤ 1 := min_le_left _ _
  constructor
  · have hlow := hBk.K_lower e he
    have h1 : ϑ₀ * S.ip e e ≤ vartheta κ B * S.ip S.u e ^ 2 + (S.ip e e - S.ip S.u e ^ 2) := by
      have hge1 : ϑ₀ * S.ip S.u e ^ 2 ≤ vartheta κ B * S.ip S.u e ^ 2 :=
        mul_le_mul_of_nonneg_right hϑ_ge (sq_nonneg _)
      have hge2 : ϑ₀ * (S.ip e e - S.ip S.u e ^ 2) ≤ S.ip e e - S.ip S.u e ^ 2 := by
        nlinarith
      linarith
    have h2 : c * ϑ₀ * S.ip e e ≤ S.ip e (S.opK κ B e) / (1 + B) := by
      have := mul_le_mul_of_nonneg_left h1 hS.c_pos.le
      linarith
    have := (le_div_iff₀ hB1).1 h2
    linarith
  · have hupp := hBk.K_upper e he
    have h1 : vartheta κ B * S.ip S.u e ^ 2 + (S.ip e e - S.ip S.u e ^ 2) ≤ S.ip e e := by
      nlinarith [sq_nonneg (S.ip S.u e)]
    have hCpos : 0 < |C| + 1 := by positivity
    have hCle : C ≤ |C| + 1 := (le_abs_self C).trans (by linarith)
    have h2 : S.ip e (S.opK κ B e) / (1 + B) ≤ (|C| + 1) * S.ip e e := by
      have hnn : 0 ≤ vartheta κ B * S.ip S.u e ^ 2 + (S.ip e e - S.ip S.u e ^ 2) := by
        have hϑ_nn : 0 ≤ vartheta κ B := le_trans hϑ₀_pos.le hϑ_ge
        nlinarith [sq_nonneg (S.ip S.u e)]
      calc S.ip e (S.opK κ B e) / (1 + B)
          ≤ C * (vartheta κ B * S.ip S.u e ^ 2 + (S.ip e e - S.ip S.u e ^ 2)) := hupp
        _ ≤ (|C| + 1) * (vartheta κ B * S.ip S.u e ^ 2 + (S.ip e e - S.ip S.u e ^ 2)) :=
            mul_le_mul_of_nonneg_right hCle hnn
        _ ≤ (|C| + 1) * S.ip e e := mul_le_mul_of_nonneg_left h1 hCpos.le
    have := (div_le_iff₀ hB1).1 h2
    linarith

/-! ### Asymptotics of `h = λ_f / L^{12}` and `S = (log Q)² / h` -/

/-- Elementary logarithmic bound: for any `α > 0`, `log x ≤ x ^ α / α` for `x > 0`. -/
lemma log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    log x ≤ x ^ α / α := by
  have h1 : log (x ^ α) ≤ x ^ α := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)]
  rw [Real.log_rpow hx] at h1
  rwa [le_div_iff₀ hα, mul_comm]

/-- For any `C : ℝ`, `k : ℕ`, `ε > 0`, there is `L₀ ≥ 1` such that for all `L ≥ L₀`,
`C * (log L) ^ k ≤ L ^ ε`. -/
lemma mul_log_pow_le_rpow (C : ℝ) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → C * (log L) ^ k ≤ L ^ ε := by
  set C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rcases eq_or_ne k 0 with rfl | hk
  · refine ⟨max 1 (C' ^ (1 / ε)), le_max_left _ _, fun L hL => ?_⟩
    have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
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
    have hlog : log L ≤ L ^ α / α := log_le_rpow_div hLpos hα_pos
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

/-- Exact formula and polynomial upper bound for `S = (log Q)² / h` (`sqg.tex` line 2022):
`S = (log L)^4 * L^{12} / lamf ≤ (2 / λ_c) * L^{12} * (log L)^4`, and for any `ε > 0`,
`S ≤ L^{12 + ε}` for sufficiently large `L`. -/
theorem level_S_bound {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (ε : ℝ) (hε : 0 < ε) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ),
      L₀ ≤ lv.L → lv.Q = exp (log lv.L ^ 2) → Tuned S lv.L lamf q Pv →
      0 < lv.h lamf ∧ 0 < lv.S lamf ∧
      lv.S lamf = (log lv.L) ^ 4 * lv.L ^ 12 / lamf ∧
      lv.S lamf ≤ (2 / S.lamC) * lv.L ^ 12 * (log lv.L) ^ 4 ∧
      lv.S lamf ≤ lv.L ^ (12 + ε) := by
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨L₁, hL₁, hlog⟩ := mul_log_pow_le_rpow (2 / S.lamC) 4 ε hε
  refine ⟨max (exp 1) L₁, le_trans (one_le_exp zero_le_one) (le_max_left _ _),
    fun lv lamf q Pv hL hQ_eq hT => ?_⟩
  have hL_e : exp 1 ≤ lv.L := (le_max_left _ _).trans hL
  have hL_1 : L₁ ≤ lv.L := (le_max_right _ _).trans hL
  have hL1 : 1 ≤ lv.L := le_trans (one_le_exp zero_le_one) hL_e
  have hLpos : 0 < lv.L := by linarith
  have hlog_pos : 0 < log lv.L := by
    have : 1 ≤ log lv.L := by rw [← log_exp 1]; exact log_le_log (exp_pos 1) hL_e
    linarith
  have hlamf_pos : 0 < lamf := by linarith [hT.near]
  have hh_pos : 0 < lv.h lamf := div_pos hlamf_pos (pow_pos hLpos 12)
  have hlogQ : log lv.Q = (log lv.L) ^ 2 := by rw [hQ_eq, log_exp]
  have hS_eq : lv.S lamf = (log lv.L) ^ 4 * lv.L ^ 12 / lamf := by
    unfold Level.S Level.h
    rw [hlogQ]
    field_simp
  have hS_pos : 0 < lv.S lamf := by rw [hS_eq]; positivity
  have hS_le1 : lv.S lamf ≤ (2 / S.lamC) * lv.L ^ 12 * (log lv.L) ^ 4 := by
    rw [hS_eq]
    have hinv : lamf⁻¹ ≤ 2 / S.lamC := by
      rw [inv_le_comm₀ hlamf_pos (by positivity)]
      simpa [div_eq_mul_inv] using hT.near
    calc (log lv.L) ^ 4 * lv.L ^ 12 / lamf
        = lamf⁻¹ * (lv.L ^ 12 * (log lv.L) ^ 4) := by ring
      _ ≤ (2 / S.lamC) * (lv.L ^ 12 * (log lv.L) ^ 4) :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = (2 / S.lamC) * lv.L ^ 12 * (log lv.L) ^ 4 := by ring
  have hS_le2 : lv.S lamf ≤ lv.L ^ (12 + ε) := by
    have h1 := hlog lv.L hL_1
    have hpow12 : lv.L ^ (12 : ℝ) = lv.L ^ (12 : ℕ) := Real.rpow_natCast lv.L 12
    calc lv.S lamf ≤ (2 / S.lamC) * lv.L ^ 12 * (log lv.L) ^ 4 := hS_le1
      _ = lv.L ^ 12 * ((2 / S.lamC) * (log lv.L) ^ 4) := by ring
      _ ≤ lv.L ^ 12 * lv.L ^ ε := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = lv.L ^ (12 : ℝ) * lv.L ^ ε := by rw [hpow12]
      _ = lv.L ^ (12 + ε) := (Real.rpow_add hLpos 12 ε).symm
  exact ⟨hh_pos, hS_pos, hS_eq, hS_le1, hS_le2⟩

end SQG.Terminal
