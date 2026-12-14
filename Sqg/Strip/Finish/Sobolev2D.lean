/-
Elementary 2D Sobolev embedding `H^{m+2}(ℝ²) ↪ C^m(ℝ²)` and mollification estimates
(`sqg.tex` §13.5, line 2545) — completely self-contained, zero external results, zero `sorry`.

1. `sobolev2D_Linf_le`: for any `u ∈ C²(ℝ²)` with `u, Du, D²u ∈ L²(ℝ²)` bounded by `A`,
   `∀ z, |u z| ≤ C * A` (proved via 2D FTC on `[x₀ - 1, x₀] × [y₀ - 1, y₀]` using `ϱ`
   and elementary Cauchy–Schwarz).
2. `sobolev2D_Cm_le`: for any `u ∈ C^{m+2}(ℝ²)` with `‖D^i u‖_{L²} ≤ A` for `i ≤ m + 2`,
   `∀ i ≤ m, ∀ z, ‖iteratedFDeriv ℝ i u z‖ ≤ C * A` (applying `sobolev2D_Linf_le` to
   `z ↦ iteratedFDeriv ℝ i u z v` for unit vectors `v`, giving a constant `C` independent of `m`!).
3. General properties of the 2D bump mollifier `mollifyAux ϱ ε f`:
   smoothness (`ContDiff ℝ ∞`), evenness, `[0, 1]` range, vanishing/plateau, closeness to `f`,
   kernel-derivative bounds (`C(ϱ, n) * ε⁻ⁿ`), and `f`-derivative preservation (`≤ B`).
-/
import Sqg.Strip.Finish.KdCmBound

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.FinishAux

/-! ### Part 1: Elementary 2D Sobolev embedding `H^{m+2}(ℝ²) ↪ C^m(ℝ²)` -/

/-- Elementary Cauchy–Schwarz on a set of measure `1`: if `0 ≤ g ≤ ...` is integrable on `S`
with `volume.real S = 1`, `g²` is integrable on `S`, and `∫ z in S, (g z) ^ 2 ≤ B ^ 2` with `0 ≤ B`,
then `∫ z in S, g z ≤ B`. -/
lemma setIntegral_le_of_sq_le {S : Set (ℝ × ℝ)} (hS : volume.real S = 1)
    {g : ℝ × ℝ → ℝ} (_hg_nn : ∀ z, 0 ≤ g z)
    (hg_int : IntegrableOn g S volume) (hg2_int : IntegrableOn (fun z => (g z) ^ 2) S volume)
    {B : ℝ} (hB : 0 ≤ B) (hsq : ∫ z in S, (g z) ^ 2 ≤ B ^ 2) :
    ∫ z in S, g z ≤ B := by
  have h1_int : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) S volume := by
    refine integrableOn_const ?_
    intro htop
    have : volume.real S = 0 := by simp [Measure.real_def, htop]
    linarith
  -- For any `R > 0`, `g z ≤ R / 2 + (g z)² / (2 R)`, so `∫_S g ≤ R / 2 + B² / (2 R)`.
  have hR : ∀ R : ℝ, 0 < R → ∫ z in S, g z ≤ R / 2 + B ^ 2 / (2 * R) := by
    intro R hR_pos
    have hpt : ∀ z : ℝ × ℝ, g z ≤ R / 2 + (1 / (2 * R)) * (g z) ^ 2 := fun z => by
      have hsq_nn : 0 ≤ (R - g z) ^ 2 := sq_nonneg _
      have : 2 * R * g z ≤ R ^ 2 + (g z) ^ 2 := by nlinarith
      have hdiv : g z ≤ (R ^ 2 + (g z) ^ 2) / (2 * R) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      calc g z ≤ (R ^ 2 + (g z) ^ 2) / (2 * R) := hdiv
        _ = R / 2 + (1 / (2 * R)) * (g z) ^ 2 := by field_simp [hR_pos.ne']
    have hconst_int : IntegrableOn (fun _ : ℝ × ℝ => R / 2) S volume := by
      refine integrableOn_const ?_
      intro htop
      have : volume.real S = 0 := by simp [Measure.real_def, htop]
      linarith
    have hmono' : ∫ z in S, g z ≤ ∫ z in S, (R / 2 + (1 / (2 * R)) * (g z) ^ 2) :=
      integral_mono hg_int (hconst_int.add (hg2_int.const_mul _)) hpt
    calc ∫ z in S, g z
        ≤ ∫ z in S, (R / 2 + (1 / (2 * R)) * (g z) ^ 2) := hmono'
      _ = (∫ _ in S, (R / 2 : ℝ)) + ∫ z in S, (1 / (2 * R)) * (g z) ^ 2 :=
          integral_add hconst_int (hg2_int.const_mul _)
      _ = volume.real S * (R / 2) + (1 / (2 * R)) * ∫ z in S, (g z) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, integral_const_mul]
      _ ≤ 1 * (R / 2) + (1 / (2 * R)) * B ^ 2 := by
          rw [hS]
          gcongr
      _ = R / 2 + B ^ 2 / (2 * R) := by ring
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · -- `B = 0`: `∫_S g ≤ R / 2` for every `R > 0`, so `∫_S g ≤ 0`
    by_contra hgt
    push Not at hgt
    have := hR (∫ z in S, g z) hgt
    simp only [sq, zero_mul, zero_div, add_zero] at this
    linarith
  · have := hR B hBpos
    have heq : B / 2 + B ^ 2 / (2 * B) = B := by field_simp [hBpos.ne']; ring
    linarith

/-- Elementary 2D Sobolev embedding `H²(ℝ²) ↪ L^∞(ℝ²)` proved via 2D FTC with `ϱ`. -/
theorem sobolev2D_Linf_le (ϱ : GevreyBump) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : ℝ) (u : ℝ × ℝ → ℝ), 0 ≤ A → ContDiff ℝ 2 u →
      (∀ i ≤ 2, Integrable (fun z => ‖iteratedFDeriv ℝ i u z‖ ^ 2) volume ∧
        ∫ z, ‖iteratedFDeriv ℝ i u z‖ ^ 2 ≤ A ^ 2) →
      ∀ z₀ : ℝ × ℝ, |u z₀| ≤ C * A := by
  obtain ⟨M₁, hM₁_nn, hM₁_raw⟩ := gevreyBump_deriv_bound ϱ 1
  have hM₁ : ∀ t : ℝ, |deriv ϱ.toFun t| ≤ M₁ := fun t => by
    simpa [iteratedDeriv_one, Real.norm_eq_abs] using hM₁_raw t
  let M : ℝ := (M₁ + 1) ^ 2
  have hM_pos : 0 < M := by positivity
  refine ⟨3 * M, by positivity, fun A u hA hu hL2 z₀ => ?_⟩
  rcases z₀ with ⟨x₀, y₀⟩
  -- Smoothness & derivatives of `u`
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hu_cont : Continuous u := hu.continuous
  have hfd_sm : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ))
  have hfd_cont : Continuous (fderiv ℝ u) := hfd_sm.continuous
  have hfd2_cont : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    (hfd_sm.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ (1 : ℕ))).continuous
  -- Partial derivatives of `u`
  let u1 : ℝ × ℝ → ℝ := fun z => fderiv ℝ u z (1, 0)
  let u2 : ℝ × ℝ → ℝ := fun z => fderiv ℝ u z (0, 1)
  let u12 : ℝ × ℝ → ℝ := fun z => fderiv ℝ (fderiv ℝ u) z (1, 0) (0, 1)
  have hu1_cont : Continuous u1 := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp hfd_cont
  have hu2_cont : Continuous u2 := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp hfd_cont
  have hu12_cont : Continuous u12 :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp
      ((ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ) ((1 : ℝ), (0 : ℝ))).continuous.comp hfd2_cont))
  -- Shifted bump `χ₁ x = ϱ(x - x₀)` and `χ₂ y = ϱ(y - y₀)`
  let χ₁ : ℝ → ℝ := fun x => ϱ.toFun (x - x₀)
  let χ₂ : ℝ → ℝ := fun y => ϱ.toFun (y - y₀)
  have hχ₁_deriv : ∀ x, HasDerivAt χ₁ (deriv ϱ.toFun (x - x₀)) x := fun x => by
    have h := ((ϱ.smooth.differentiable (by simp) (x - x₀)).hasDerivAt).comp x
      ((hasDerivAt_id' x).sub_const x₀)
    rw [mul_one] at h; exact h
  have hχ₂_deriv : ∀ y, HasDerivAt χ₂ (deriv ϱ.toFun (y - y₀)) y := fun y => by
    have h := ((ϱ.smooth.differentiable (by simp) (y - y₀)).hasDerivAt).comp y
      ((hasDerivAt_id' y).sub_const y₀)
    rw [mul_one] at h; exact h
  have hχ₁_bd : ∀ x, |χ₁ x| ≤ 1 := fun x => by
    have hr := ϱ.range (x - x₀)
    rw [abs_of_nonneg hr.1]; exact hr.2
  have hχ₂_bd : ∀ y, |χ₂ y| ≤ 1 := fun y => by
    have hr := ϱ.range (y - y₀)
    rw [abs_of_nonneg hr.1]; exact hr.2
  have hχ₁_0 : χ₁ x₀ = 1 := by simp [χ₁, ϱ.one 0 (by norm_num)]
  have hχ₂_0 : χ₂ y₀ = 1 := by simp [χ₂, ϱ.one 0 (by norm_num)]
  have hχ₁_m1 : χ₁ (x₀ - 1) = 0 := by
    simp only [χ₁, sub_sub_cancel_left]
    exact gevreyBump_eq_zero_of_abs_ge_one ϱ (by norm_num)
  have hχ₂_m1 : χ₂ (y₀ - 1) = 0 := by
    simp only [χ₂, sub_sub_cancel_left]
    exact gevreyBump_eq_zero_of_abs_ge_one ϱ (by norm_num)
  have hχ₁'_m1 : deriv ϱ.toFun ((x₀ - 1) - x₀) = 0 := by
    rw [show (x₀ - 1) - x₀ = -1 by ring]
    exact gevreyBump_deriv_eq_zero_of_abs_ge_one ϱ (by norm_num)
  have hχ₂'_m1 : deriv ϱ.toFun ((y₀ - 1) - y₀) = 0 := by
    rw [show (y₀ - 1) - y₀ = -1 by ring]
    exact gevreyBump_deriv_eq_zero_of_abs_ge_one ϱ (by norm_num)
  -- The mixed partial `w(x, y) = ∂_x ∂_y (χ₁(x) χ₂(y) u(x, y))`
  let w : ℝ × ℝ → ℝ := fun z =>
    deriv ϱ.toFun (z.1 - x₀) * deriv ϱ.toFun (z.2 - y₀) * u z +
    deriv ϱ.toFun (z.1 - x₀) * χ₂ z.2 * u2 z +
    χ₁ z.1 * deriv ϱ.toFun (z.2 - y₀) * u1 z +
    χ₁ z.1 * χ₂ z.2 * u12 z
  have hϱ'_cont : Continuous (deriv ϱ.toFun) := ϱ.smooth.continuous_deriv (by simp)
  have hw_cont : Continuous w := by
    have hc1 : Continuous (fun z : ℝ × ℝ => deriv ϱ.toFun (z.1 - x₀)) :=
      hϱ'_cont.comp (continuous_fst.sub continuous_const)
    have hc2 : Continuous (fun z : ℝ × ℝ => deriv ϱ.toFun (z.2 - y₀)) :=
      hϱ'_cont.comp (continuous_snd.sub continuous_const)
    have hb1 : Continuous (fun z : ℝ × ℝ => χ₁ z.1) :=
      ϱ.smooth.continuous.comp (continuous_fst.sub continuous_const)
    have hb2 : Continuous (fun z : ℝ × ℝ => χ₂ z.2) :=
      ϱ.smooth.continuous.comp (continuous_snd.sub continuous_const)
    exact ((((hc1.mul hc2).mul hu_cont).add ((hc1.mul hb2).mul hu2_cont)).add
      ((hb1.mul hc2).mul hu1_cont)).add ((hb1.mul hb2).mul hu12_cont)
  -- Step 1: 2D FTC identity `u (x₀, y₀) = ∫ y in (y₀ - 1)..y₀, ∫ x in (x₀ - 1)..x₀, w (x, y)`
  have hinner_ftc : ∀ y : ℝ,
      ∫ x in (x₀ - 1)..x₀, w (x, y) =
        deriv ϱ.toFun (y - y₀) * u (x₀, y) + χ₂ y * u2 (x₀, y) := by
    intro y
    let F : ℝ → ℝ := fun x => χ₁ x * (deriv ϱ.toFun (y - y₀) * u (x, y) + χ₂ y * u2 (x, y))
    have hF_deriv : ∀ x : ℝ, HasDerivAt F (w (x, y)) x := by
      intro x
      have hu_x : HasDerivAt (fun s : ℝ => u (s, y)) (u1 (x, y)) x := by
        have h := ((hu1.differentiable (by simp) (x, y)).hasFDerivAt).comp_hasDerivAt x
          ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
        exact h
      have hu2_x : HasDerivAt (fun s : ℝ => u2 (s, y)) (u12 (x, y)) x := by
        have hfd_x : HasDerivAt (fun s : ℝ => fderiv ℝ u (s, y))
            (fderiv ℝ (fderiv ℝ u) (x, y) (1, 0)) x := by
          have h := ((hfd_sm.differentiable (by simp) (x, y)).hasFDerivAt).comp_hasDerivAt x
            ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
          exact h
        exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt).comp_hasDerivAt x hfd_x
      have hG : HasDerivAt (fun s : ℝ => deriv ϱ.toFun (y - y₀) * u (s, y) + χ₂ y * u2 (s, y))
          (deriv ϱ.toFun (y - y₀) * u1 (x, y) + χ₂ y * u12 (x, y)) x :=
        (hu_x.const_mul _).add (hu2_x.const_mul _)
      have hprod := (hχ₁_deriv x).mul hG
      convert hprod using 1; dsimp [w]; ring
    have hcont_x : Continuous (fun x => w (x, y)) := hw_cont.comp (continuous_id.prodMk continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF_deriv x) (hcont_x.intervalIntegrable _ _)]
    simp [F, hχ₁_0, hχ₁_m1]
  have hu_ftc : u (x₀, y₀) = ∫ y in (y₀ - 1)..y₀, ∫ x in (x₀ - 1)..x₀, w (x, y) := by
    simp_rw [hinner_ftc]
    let G : ℝ → ℝ := fun y => χ₂ y * u (x₀, y)
    have hG_deriv : ∀ y : ℝ, HasDerivAt G (deriv ϱ.toFun (y - y₀) * u (x₀, y) + χ₂ y * u2 (x₀, y)) y := by
      intro y
      have hu_y : HasDerivAt (fun t : ℝ => u (x₀, t)) (u2 (x₀, y)) y := by
        have h := ((hu1.differentiable (by simp) (x₀, y)).hasFDerivAt).comp_hasDerivAt y
          ((hasDerivAt_const y x₀).prodMk (hasDerivAt_id' y))
        exact h
      exact (hχ₂_deriv y).mul hu_y
    have hcont_y : Continuous (fun y => deriv ϱ.toFun (y - y₀) * u (x₀, y) + χ₂ y * u2 (x₀, y)) :=
      ((hϱ'_cont.comp (continuous_id.sub continuous_const)).mul
        (hu_cont.comp (continuous_const.prodMk continuous_id))).add
      ((ϱ.smooth.continuous.comp (continuous_id.sub continuous_const)).mul
        (hu2_cont.comp (continuous_const.prodMk continuous_id)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hG_deriv y) (hcont_y.intervalIntegrable _ _)]
    simp [G, hχ₂_0, hχ₂_m1]
  -- Step 2: Rewrite the iterated integral over `[x₀ - 1, x₀] × [y₀ - 1, y₀]` as a set integral over `S`
  let S : Set (ℝ × ℝ) := Ioc (x₀ - 1) x₀ ×ˢ Ioc (y₀ - 1) y₀
  have hS_meas : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioc
  have hS_vol : volume.real S = 1 := by
    simp [S, Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
  have hw_intS : IntegrableOn w S volume :=
    (hw_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hu_eq_set : u (x₀, y₀) = ∫ z in S, w z := by
    rw [hu_ftc]
    have h1 : ∀ y : ℝ, ∫ x in (x₀ - 1)..x₀, w (x, y) = ∫ x in Ioc (x₀ - 1) x₀, w (x, y) :=
      fun y => intervalIntegral.integral_of_le (by linarith)
    simp_rw [h1]
    rw [intervalIntegral.integral_of_le (by linarith)]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (MeasureTheory.integral_prod_symm w (by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hw_intS)).symm
  -- Step 3: Pointwise bound `|w z| ≤ M * (‖D⁰u z‖ + ‖D¹u z‖ + ‖D²u z‖)`
  have hw_pt : ∀ z : ℝ × ℝ,
      |w z| ≤ M * (‖iteratedFDeriv ℝ 0 u z‖ + ‖iteratedFDeriv ℝ 1 u z‖ + ‖iteratedFDeriv ℝ 2 u z‖) := by
    intro z
    have h0 : |u z| = ‖iteratedFDeriv ℝ 0 u z‖ := by simp [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have h1_u1 : |u1 z| ≤ ‖iteratedFDeriv ℝ 1 u z‖ := by
      have : ‖iteratedFDeriv ℝ 1 u z‖ = ‖fderiv ℝ u z‖ := by
        rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]
      rw [this]
      calc |u1 z| = ‖fderiv ℝ u z (1, 0)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ u z‖ * ‖((1 : ℝ), (0 : ℝ))‖ := (fderiv ℝ u z).le_opNorm _
        _ = ‖fderiv ℝ u z‖ := by simp [Prod.norm_def]
    have h1_u2 : |u2 z| ≤ ‖iteratedFDeriv ℝ 1 u z‖ := by
      have : ‖iteratedFDeriv ℝ 1 u z‖ = ‖fderiv ℝ u z‖ := by
        rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]
      rw [this]
      calc |u2 z| = ‖fderiv ℝ u z (0, 1)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ u z‖ * ‖((0 : ℝ), (1 : ℝ))‖ := (fderiv ℝ u z).le_opNorm _
        _ = ‖fderiv ℝ u z‖ := by simp [Prod.norm_def]
    have h2_u12 : |u12 z| ≤ ‖iteratedFDeriv ℝ 2 u z‖ := by
      have : ‖iteratedFDeriv ℝ 2 u z‖ = ‖fderiv ℝ (fderiv ℝ u) z‖ := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv,
          show (1 : ℕ) = 0 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]
      rw [this]
      calc |u12 z| = ‖fderiv ℝ (fderiv ℝ u) z (1, 0) (0, 1)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (fderiv ℝ u) z (1, 0)‖ * ‖((0 : ℝ), (1 : ℝ))‖ :=
            (fderiv ℝ (fderiv ℝ u) z (1, 0)).le_opNorm _
        _ = ‖fderiv ℝ (fderiv ℝ u) z (1, 0)‖ := by simp [Prod.norm_def]
        _ ≤ ‖fderiv ℝ (fderiv ℝ u) z‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
            (fderiv ℝ (fderiv ℝ u) z).le_opNorm _
        _ = ‖fderiv ℝ (fderiv ℝ u) z‖ := by simp [Prod.norm_def]
    have hd1 : |deriv ϱ.toFun (z.1 - x₀)| ≤ M₁ := hM₁ _
    have hd2 : |deriv ϱ.toFun (z.2 - y₀)| ≤ M₁ := hM₁ _
    have hb1 : |χ₁ z.1| ≤ 1 := hχ₁_bd _
    have hb2 : |χ₂ z.2| ≤ 1 := hχ₂_bd _
    have hterm1 : |deriv ϱ.toFun (z.1 - x₀) * deriv ϱ.toFun (z.2 - y₀) * u z| ≤
        M₁ * M₁ * ‖iteratedFDeriv ℝ 0 u z‖ := by
      rw [abs_mul, abs_mul, h0]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hd1 hd2 (abs_nonneg _) hM₁_nn) (norm_nonneg _)
    have hterm2 : |deriv ϱ.toFun (z.1 - x₀) * χ₂ z.2 * u2 z| ≤
        M₁ * 1 * ‖iteratedFDeriv ℝ 1 u z‖ := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hd1 hb2 (abs_nonneg _) hM₁_nn) h1_u2 (abs_nonneg _) (by positivity)
    have hterm3 : |χ₁ z.1 * deriv ϱ.toFun (z.2 - y₀) * u1 z| ≤
        1 * M₁ * ‖iteratedFDeriv ℝ 1 u z‖ := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hb1 hd2 (abs_nonneg _) zero_le_one) h1_u1 (abs_nonneg _) (by positivity)
    have hterm4 : |χ₁ z.1 * χ₂ z.2 * u12 z| ≤ 1 * 1 * ‖iteratedFDeriv ℝ 2 u z‖ := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hb1 hb2 (abs_nonneg _) zero_le_one) h2_u12 (abs_nonneg _) (by norm_num)
    have htri : |w z| ≤ |deriv ϱ.toFun (z.1 - x₀) * deriv ϱ.toFun (z.2 - y₀) * u z| +
        |deriv ϱ.toFun (z.1 - x₀) * χ₂ z.2 * u2 z| +
        |χ₁ z.1 * deriv ϱ.toFun (z.2 - y₀) * u1 z| +
        |χ₁ z.1 * χ₂ z.2 * u12 z| := by
      let a := deriv ϱ.toFun (z.1 - x₀) * deriv ϱ.toFun (z.2 - y₀) * u z
      let b := deriv ϱ.toFun (z.1 - x₀) * χ₂ z.2 * u2 z
      let c := χ₁ z.1 * deriv ϱ.toFun (z.2 - y₀) * u1 z
      let d := χ₁ z.1 * χ₂ z.2 * u12 z
      change |a + b + c + d| ≤ |a| + |b| + |c| + |d|
      calc |a + b + c + d| ≤ |a + b + c| + |d| := abs_add_le _ _
        _ ≤ |a + b| + |c| + |d| := by linarith [abs_add_le (a + b) c]
        _ ≤ |a| + |b| + |c| + |d| := by linarith [abs_add_le a b]
    have hM_eq : M = M₁ * M₁ + 2 * M₁ + 1 := by dsimp [M]; ring
    nlinarith [norm_nonneg (iteratedFDeriv ℝ 0 u z), norm_nonneg (iteratedFDeriv ℝ 1 u z),
      norm_nonneg (iteratedFDeriv ℝ 2 u z)]
  -- Step 4: Square bound `|w z|² ≤ 3 M² (‖D⁰u‖² + ‖D¹u‖² + ‖D²u‖²)` and Cauchy–Schwarz on `S`
  have hw_sq_pt : ∀ z : ℝ × ℝ, |w z| ^ 2 ≤ 3 * M ^ 2 *
      (‖iteratedFDeriv ℝ 0 u z‖ ^ 2 + ‖iteratedFDeriv ℝ 1 u z‖ ^ 2 + ‖iteratedFDeriv ℝ 2 u z‖ ^ 2) := by
    intro z
    have h1 := hw_pt z
    have ha := norm_nonneg (iteratedFDeriv ℝ 0 u z)
    have hb := norm_nonneg (iteratedFDeriv ℝ 1 u z)
    have hc := norm_nonneg (iteratedFDeriv ℝ 2 u z)
    have hsq3 : (‖iteratedFDeriv ℝ 0 u z‖ + ‖iteratedFDeriv ℝ 1 u z‖ + ‖iteratedFDeriv ℝ 2 u z‖) ^ 2 ≤
        3 * (‖iteratedFDeriv ℝ 0 u z‖ ^ 2 + ‖iteratedFDeriv ℝ 1 u z‖ ^ 2 + ‖iteratedFDeriv ℝ 2 u z‖ ^ 2) := by
      nlinarith [sq_nonneg (‖iteratedFDeriv ℝ 0 u z‖ - ‖iteratedFDeriv ℝ 1 u z‖),
        sq_nonneg (‖iteratedFDeriv ℝ 1 u z‖ - ‖iteratedFDeriv ℝ 2 u z‖),
        sq_nonneg (‖iteratedFDeriv ℝ 2 u z‖ - ‖iteratedFDeriv ℝ 0 u z‖)]
    calc |w z| ^ 2
        ≤ (M * (‖iteratedFDeriv ℝ 0 u z‖ + ‖iteratedFDeriv ℝ 1 u z‖ + ‖iteratedFDeriv ℝ 2 u z‖)) ^ 2 := by
          have hnn : 0 ≤ M * (‖iteratedFDeriv ℝ 0 u z‖ + ‖iteratedFDeriv ℝ 1 u z‖ + ‖iteratedFDeriv ℝ 2 u z‖) := by positivity
          nlinarith [abs_nonneg (w z)]
      _ = M ^ 2 * (‖iteratedFDeriv ℝ 0 u z‖ + ‖iteratedFDeriv ℝ 1 u z‖ + ‖iteratedFDeriv ℝ 2 u z‖) ^ 2 := by ring
      _ ≤ M ^ 2 * (3 * (‖iteratedFDeriv ℝ 0 u z‖ ^ 2 + ‖iteratedFDeriv ℝ 1 u z‖ ^ 2 + ‖iteratedFDeriv ℝ 2 u z‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq3 (sq_nonneg M)
      _ = 3 * M ^ 2 * (‖iteratedFDeriv ℝ 0 u z‖ ^ 2 + ‖iteratedFDeriv ℝ 1 u z‖ ^ 2 + ‖iteratedFDeriv ℝ 2 u z‖ ^ 2) := by ring
  have hw2_intS : IntegrableOn (fun z => |w z| ^ 2) S volume :=
    ((hw_cont.abs.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hsum_int : Integrable (fun z => 3 * M ^ 2 *
      (‖iteratedFDeriv ℝ 0 u z‖ ^ 2 + ‖iteratedFDeriv ℝ 1 u z‖ ^ 2 + ‖iteratedFDeriv ℝ 2 u z‖ ^ 2)) volume :=
    (((hL2 0 (by omega)).1.add (hL2 1 (by omega)).1).add (hL2 2 (by omega)).1).const_mul (3 * M ^ 2)
  have hsq_int_le : ∫ z in S, |w z| ^ 2 ≤ (3 * M * A) ^ 2 := by
    calc ∫ z in S, |w z| ^ 2
        ≤ ∫ z in S, 3 * M ^ 2 *
            (‖iteratedFDeriv ℝ 0 u z‖ ^ 2 + ‖iteratedFDeriv ℝ 1 u z‖ ^ 2 + ‖iteratedFDeriv ℝ 2 u z‖ ^ 2) :=
          integral_mono hw2_intS hsum_int.integrableOn hw_sq_pt
      _ ≤ ∫ z : ℝ × ℝ, 3 * M ^ 2 *
            (‖iteratedFDeriv ℝ 0 u z‖ ^ 2 + ‖iteratedFDeriv ℝ 1 u z‖ ^ 2 + ‖iteratedFDeriv ℝ 2 u z‖ ^ 2) :=
          setIntegral_le_integral hsum_int (Filter.Eventually.of_forall fun z => by positivity)
      _ = 3 * M ^ 2 * ((∫ z, ‖iteratedFDeriv ℝ 0 u z‖ ^ 2) + (∫ z, ‖iteratedFDeriv ℝ 1 u z‖ ^ 2) +
            (∫ z, ‖iteratedFDeriv ℝ 2 u z‖ ^ 2)) := by
          have h01 : Integrable (fun z => ‖iteratedFDeriv ℝ 0 u z‖ ^ 2 + ‖iteratedFDeriv ℝ 1 u z‖ ^ 2) volume :=
            (hL2 0 (by omega)).1.add (hL2 1 (by omega)).1
          rw [integral_const_mul, integral_add h01 (hL2 2 (by omega)).1,
            integral_add (hL2 0 (by omega)).1 (hL2 1 (by omega)).1]
      _ ≤ 3 * M ^ 2 * (A ^ 2 + A ^ 2 + A ^ 2) := by
          gcongr
          · exact (hL2 0 (by omega)).2
          · exact (hL2 1 (by omega)).2
          · exact (hL2 2 (by omega)).2
      _ = (3 * M * A) ^ 2 := by ring
  calc |u (x₀, y₀)|
      = |∫ z in S, w z| := by rw [hu_eq_set]
    _ = ‖∫ z in S, w z‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ z in S, ‖w z‖ := norm_integral_le_integral_norm _
    _ = ∫ z in S, |w z| := by simp only [Real.norm_eq_abs]
    _ ≤ 3 * M * A := setIntegral_le_of_sq_le hS_vol (fun _ => abs_nonneg _)
        (show Integrable (fun x => |w x|) (volume.restrict S) from by
          simpa only [Real.norm_eq_abs] using hw_intS.norm) hw2_intS (by positivity) hsq_int_le

/-- `‖iteratedFDeriv ℝ r (iteratedFDeriv ℝ i f) p‖ = ‖iteratedFDeriv ℝ (r + i) f p‖`
for any `r, i : ℕ` and any function `f` into a normed space! -/
lemma norm_iteratedFDeriv_iteratedFDeriv_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r i : ℕ) (f : ℝ × ℝ → F) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ r (iteratedFDeriv ℝ i f) p‖ = ‖iteratedFDeriv ℝ (r + i) f p‖ := by
  induction i generalizing F with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, add_zero]
  | succ i ih =>
    have hfun : iteratedFDeriv ℝ (i + 1) f =
        ⇑(continuousMultilinearCurryRightEquiv' ℝ i (ℝ × ℝ) F).symm ∘
          iteratedFDeriv ℝ i (fderiv ℝ f) := funext fun x => iteratedFDeriv_succ_eq_comp_right
    rw [hfun, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, ih (fderiv ℝ f),
      norm_iteratedFDeriv_fderiv, add_assoc]

/-- Higher-order 2D Sobolev embedding `H^{m+2}(ℝ²) ↪ C^m(ℝ²)` with constant `C` independent of `m`! -/
theorem sobolev2D_Cm_le (ϱ : GevreyBump) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (A : ℝ) (u : ℝ × ℝ → ℝ), 0 ≤ A → ContDiff ℝ (m + 2 : ℕ) u →
      (∀ i ≤ m + 2, Integrable (fun z => ‖iteratedFDeriv ℝ i u z‖ ^ 2) volume ∧
        ∫ z, ‖iteratedFDeriv ℝ i u z‖ ^ 2 ≤ A ^ 2) →
      ∀ i ≤ m, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ i u z‖ ≤ C * A := by
  obtain ⟨C, hC_pos, hSob⟩ := sobolev2D_Linf_le ϱ
  refine ⟨C, hC_pos, fun m A u hA hu hL2 i hi z => ?_⟩
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  by_cases h0 : ∃ k : Fin i, v k = 0
  · obtain ⟨k, hk⟩ := h0
    rw [ContinuousMultilinearMap.map_coord_zero _ k hk, norm_zero]
    positivity
  · push Not at h0
    let w : Fin i → ℝ × ℝ := fun k => ‖v k‖⁻¹ • v k
    have hw_norm : ∀ k, ‖w k‖ = 1 := fun k => by
      dsimp [w]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (h0 k))]
    have hv_eq : v = fun k => ‖v k‖ • w k := funext fun k => by
      dsimp [w]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (h0 k)), one_smul]
    have hmap : iteratedFDeriv ℝ i u z v = (∏ k : Fin i, ‖v k‖) * iteratedFDeriv ℝ i u z w := by
      conv_lhs => rw [hv_eq]
      rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
    rw [hmap, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)]
    -- Apply `sobolev2D_Linf_le` to `uw p := iteratedFDeriv ℝ i u p w`!
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin i => ℝ × ℝ) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => ℝ × ℝ) ℝ w
    have hev_norm : ‖ev‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
        rw [one_mul]
        calc ‖ev T‖ = ‖T w‖ := rfl
          _ ≤ ‖T‖ * ∏ k : Fin i, ‖w k‖ := T.le_opNorm w
          _ = ‖T‖ := by simp [hw_norm]
    let uw : ℝ × ℝ → ℝ := fun p => ev (iteratedFDeriv ℝ i u p)
    have hiter_sm : ContDiff ℝ 2 (iteratedFDeriv ℝ i u) := by
      have hcast : ((m + 2 : ℕ) : WithTop ℕ∞) ≥ (i : WithTop ℕ∞) + (2 : ℕ) := by
        exact_mod_cast (show i + 2 ≤ m + 2 by omega)
      exact (hu.of_le hcast).iteratedFDeriv_right (by norm_cast; omega)
    have huw_sm : ContDiff ℝ 2 uw := ev.contDiff.comp hiter_sm
    have huw_L2 : ∀ r ≤ 2, Integrable (fun p => ‖iteratedFDeriv ℝ r uw p‖ ^ 2) volume ∧
        ∫ p, ‖iteratedFDeriv ℝ r uw p‖ ^ 2 ≤ A ^ 2 := by
      intro r hr
      have hpt : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r uw p‖ ≤ ‖iteratedFDeriv ℝ (r + i) u p‖ := by
        intro p
        have hcomp := ev.norm_iteratedFDeriv_comp_left (f := iteratedFDeriv ℝ i u)
          (hiter_sm.contDiffAt (x := p)) (show (r : WithTop ℕ∞) ≤ (2 : ℕ) by exact_mod_cast hr)
        calc ‖iteratedFDeriv ℝ r uw p‖
            ≤ ‖ev‖ * ‖iteratedFDeriv ℝ r (iteratedFDeriv ℝ i u) p‖ := hcomp
          _ ≤ 1 * ‖iteratedFDeriv ℝ r (iteratedFDeriv ℝ i u) p‖ :=
              mul_le_mul_of_nonneg_right hev_norm (norm_nonneg _)
          _ = ‖iteratedFDeriv ℝ (r + i) u p‖ := by
              rw [one_mul, norm_iteratedFDeriv_iteratedFDeriv_eq]
      have hpt_sq : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r uw p‖ ^ 2 ≤ ‖iteratedFDeriv ℝ (r + i) u p‖ ^ 2 :=
        fun p => sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]; exact hpt p)
      have hcont_r : Continuous (fun p => ‖iteratedFDeriv ℝ r uw p‖ ^ 2) :=
        ((huw_sm.continuous_iteratedFDeriv (show (r : WithTop ℕ∞) ≤ (2 : ℕ) by exact_mod_cast hr)).norm).pow 2
      have hL2_ri := hL2 (r + i) (by omega)
      have hint_r : Integrable (fun p => ‖iteratedFDeriv ℝ r uw p‖ ^ 2) volume :=
        hL2_ri.1.mono' hcont_r.aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt_sq p)
      refine ⟨hint_r, (integral_mono hint_r hL2_ri.1 hpt_sq).trans hL2_ri.2⟩
    have huw_bd : |uw z| ≤ C * A := hSob A uw hA huw_sm huw_L2 z
    rw [Real.norm_eq_abs]
    calc (∏ k : Fin i, ‖v k‖) * |iteratedFDeriv ℝ i u z w|
        = |uw z| * (∏ k : Fin i, ‖v k‖) := by change (∏ k : Fin i, ‖v k‖) * |uw z| = _; ring
      _ ≤ (C * A) * (∏ k : Fin i, ‖v k‖) :=
          mul_le_mul_of_nonneg_right huw_bd (Finset.prod_nonneg fun _ _ => norm_nonneg _)

end SQG.FinishAux
