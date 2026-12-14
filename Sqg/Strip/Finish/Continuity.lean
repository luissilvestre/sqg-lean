/-
Self-contained Category C/D analytic core for `SQG.strip_continuity` (`sqg.tex` §13.5, lines
2547–2549) in `Sqg/Strip/Assembly.lean`.

Contents:
1. **Part 1 (Local `Kd` formula, interpolation, and box convergence):**
   - `integrable_Gcut`, `Kd_apply_of_c1`, `norm_Kd_sub_le_of_c1_box`.
   - `abs_le_of_L2_box_and_lip` (`L²` on a box + Lipschitz ⇒ `L^∞`).
   - `norm_fderiv_le_of_linf_box_and_c2` (`L^∞` on a box + `C²` ⇒ `C¹`).
2. **Part 2 (Weighted `L²(ψ)` commutator and backward nonlocal PDE stability):**
   - Smooth rational weights `weightOmega p = (1 + p.1² + p.2²)⁻²` and `weightPsi p = weightOmega p ^ 2`.
   - `Kd_comm_weightOmega_apply` (exact 1D FTC commutator identity for `[weightOmega, K_d]`).
   - `Kd_weighted_L2_local_le` (uniform-on-boxes weighted `L²(ψ)` bound for `K_d`).
   - `gronwall_iter_inhom` and `weighted_L2_backward_gronwall` (inhomogeneous weighted `L²(ψ)`
     stability for `∂_t w + b · ∇w + ν K_d(w) · g = F`).
3. **Part 3 (Frame uniform convergence & characteristic stability):**
   - `frame_unif_tendsto` (uniform convergence of `F, g, R, ν, s, χ, b_*` on `[0, T]` from `M_n → M`).
   - `char_diff_le_gronwall` (uniform stability of characteristics under uniform box convergence of `b`).
4. **Part 4 (Output convergence wrappers for `q⁰` and `A`):**
   - `frob_jac_Kd_sub_le_of_box` (finite-box Jacobian difference bound for `A(t)` with NO tail error).
   - `smoothTendsto_q0_of_unif_box` (`SmoothTendsto` of `q0Of` from uniform convergence of `W(0)`).
-/
import Sqg.Strip.Finish.EarlyAndLip
import Sqg.Strip.Finish.Mollify

open Real Set MeasureTheory Filter
open scoped ContDiff NNReal Topology

noncomputable section

namespace SQG.FinishAux

/-! ### Part 1: Local `Kd` formula, interpolation, and box convergence -/

lemma integrable_Gcut (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) : Integrable (Gcut ϱ d) := by
  have h1 : Integrable (fun w : ℝ × ℝ => d⁻¹ * Gcut ϱ 1 w) :=
    (SQG.CZ.integrable_Gcut_one ϱ).const_mul d⁻¹
  have h2 : Integrable (fun w : ℝ × ℝ => Gcut ϱ d (d • w)) :=
    h1.congr (Eventually.of_forall fun w => (SQG.CZ.Gcut_scale ϱ hd w).symm)
  exact (integrable_comp_smul_iff (μ := (volume : Measure (ℝ × ℝ))) (f := Gcut ϱ d) (R := d) hd.ne').mp h2

lemma Kd_apply_of_c1 (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (z : ℝ × ℝ) :
    Kd ϱ d f z =
      (-(∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ f (z - y) (0, 1)),
       ∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ f (z - y) (1, 0)) := by
  -- Cut off `f` smoothly outside a box containing `z + [-2d-2, 2d+2]²` so `g` has compact support.
  let S : ℝ := 2 * (‖z‖ + 2 * d + 2)
  have hS : 0 < S := by positivity
  let χ : ℝ × ℝ → ℝ := fun p => ϱ.toFun (p.1 / S) * ϱ.toFun (p.2 / S)
  let g : ℝ × ℝ → ℝ := fun p => χ p * f p
  have hχ_cd : ContDiff ℝ ∞ χ :=
    (ϱ.smooth.comp (contDiff_fst.div_const S)).mul (ϱ.smooth.comp (contDiff_snd.div_const S))
  have hg_cd : ContDiff ℝ 1 g := (hχ_cd.of_le (by simp)).mul hf
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (K := Icc (-S) S ×ˢ Icc (-S) S)
      (isCompact_Icc.prod isCompact_Icc) fun p hp => ?_
    by_contra hnot
    apply hp
    simp only [g, χ, mem_prod, mem_Icc] at hnot ⊢
    by_cases h1 : |p.1| ≤ S
    · have h2 : S ≤ |p.2| := by
        by_contra h2'; push Not at h2'
        exact hnot ⟨abs_le.mp h1, abs_le.mp h2'.le⟩
      have harg : 1 ≤ |p.2 / S| := by rw [abs_div, abs_of_pos hS]; exact (one_le_div hS).2 h2
      simp [gevreyBump_eq_zero_of_abs_ge_one ϱ harg]
    · push Not at h1
      have harg : 1 ≤ |p.1 / S| := by rw [abs_div, abs_of_pos hS]; exact (one_le_div hS).2 h1.le
      simp [gevreyBump_eq_zero_of_abs_ge_one ϱ harg]
  have hχ_one : ∀ w : ℝ × ℝ, |w.1 - z.1| ≤ 2 * d + 2 → |w.2 - z.2| ≤ 2 * d + 2 → χ w = 1 := by
    intro w hw1 hw2
    have hz1 : |z.1| ≤ ‖z‖ := le_max_left _ _
    have hz2 : |z.2| ≤ ‖z‖ := le_max_right _ _
    have ha1 : |w.1 / S| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hS, div_le_iff₀ hS]
      have := abs_sub_abs_le_abs_sub w.1 z.1
      dsimp only [S]; linarith
    have ha2 : |w.2 / S| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hS, div_le_iff₀ hS]
      have := abs_sub_abs_le_abs_sub w.2 z.2
      dsimp only [S]; linarith
    simp [χ, ϱ.one _ ha1, ϱ.one _ ha2]
  have hKd_eq : Kd ϱ d f z = Kd ϱ d g z :=
    Kd_eq_of_eq_on_box ϱ hd fun w hw1 hw2 => by
      dsimp only [g]; rw [hχ_one w (by linarith) (by linarith), one_mul]
  -- Scale `Kd ϱ d g z = Kd ϱ 1 (g ∘ (d • ·)) (d⁻¹ • z)` and apply `Kd_one_apply`.
  let gs : ℝ × ℝ → ℝ := fun u => g (d • u)
  have hgs_cd : ContDiff ℝ 1 gs :=
    hg_cd.comp ((contDiff_const : ContDiff ℝ 1 (fun _ : ℝ × ℝ => d)).smul contDiff_id)
  have hgs_supp : HasCompactSupport gs := by
    refine HasCompactSupport.of_support_subset_isCompact (K := Icc (-(S / d)) (S / d) ×ˢ Icc (-(S / d)) (S / d))
      (isCompact_Icc.prod isCompact_Icc) fun u hu => ?_
    have hdu : d • u ∈ Icc (-S) S ×ˢ Icc (-S) S := by
      by_contra hnot
      apply hu
      simp only [gs, g, χ, mem_prod, mem_Icc, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hnot ⊢
      by_cases h1 : |d * u.1| ≤ S
      · have h2 : S ≤ |d * u.2| := by
          by_contra h2'; push Not at h2'
          exact hnot ⟨abs_le.mp h1, abs_le.mp h2'.le⟩
        have harg : 1 ≤ |d * u.2 / S| := by rw [abs_div, abs_of_pos hS]; exact (one_le_div hS).2 h2
        simp [gevreyBump_eq_zero_of_abs_ge_one ϱ harg]
      · push Not at h1
        have harg : 1 ≤ |d * u.1 / S| := by rw [abs_div, abs_of_pos hS]; exact (one_le_div hS).2 h1.le
        simp [gevreyBump_eq_zero_of_abs_ge_one ϱ harg]
    have h1 : |u.1| ≤ S / d := by
      rw [le_div_iff₀ hd]
      have : |d * u.1| ≤ S := abs_le.mpr hdu.1
      rw [abs_mul, abs_of_pos hd] at this; linarith
    have h2 : |u.2| ≤ S / d := by
      rw [le_div_iff₀ hd]
      have : |d * u.2| ≤ S := abs_le.mpr hdu.2
      rw [abs_mul, abs_of_pos hd] at this; linarith
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  have hz_sc : d • (d⁻¹ • z) = z := smul_inv_smul₀ hd.ne' z
  have hscale : Kd ϱ d g z = Kd ϱ 1 gs (d⁻¹ • z) := by
    conv_lhs => rw [← hz_sc]
    exact SQG.CZ.Kd_scale ϱ hd g (d⁻¹ • z)
  have hgs_fderiv : ∀ u v : ℝ × ℝ, fderiv ℝ gs u v = d * fderiv ℝ g (d • u) v := fun u v => by
    have hL : HasFDerivAt (fun x : ℝ × ℝ => d • x) (d • ContinuousLinearMap.id ℝ (ℝ × ℝ)) u :=
      (hasFDerivAt_id u).const_smul d
    have hcomp := (hg_cd.differentiable (by simp) (d • u)).hasFDerivAt.comp u hL
    have hfd := hcomp.fderiv
    change fderiv ℝ gs u = (fderiv ℝ g (d • u)).comp (d • ContinuousLinearMap.id ℝ (ℝ × ℝ)) at hfd
    rw [hfd]; simp [smul_eq_mul]
  have hcoord : ∀ v : ℝ × ℝ,
      ∫ u : ℝ × ℝ, Gcut ϱ 1 u * fderiv ℝ gs (d⁻¹ • z - u) v =
        ∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ f (z - y) v := by
    intro v
    have hch := SQG.CZ.integral_comp_smul_prod hd (fun y => Gcut ϱ d y * fderiv ℝ g (z - y) v)
    have hlhs : ∫ u : ℝ × ℝ, Gcut ϱ 1 u * fderiv ℝ gs (d⁻¹ • z - u) v =
        d ^ 2 * ∫ u : ℝ × ℝ, Gcut ϱ d (d • u) * fderiv ℝ g (z - d • u) v := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      rw [hgs_fderiv, smul_sub, hz_sc, SQG.CZ.Gcut_scale ϱ hd u]
      field_simp [hd.ne']
    rw [hlhs, hch, smul_eq_mul]
    have hcancel : d ^ 2 * ((d ^ 2)⁻¹ * ∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ g (z - y) v) =
        ∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ g (z - y) v := by
      field_simp [hd.ne']
    rw [hcancel]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy : |y.1| ≤ d ∧ |y.2| ≤ d
    · have hfd_eq : fderiv ℝ g (z - y) = fderiv ℝ f (z - y) := by
        refine Filter.EventuallyEq.fderiv_eq ?_
        filter_upwards [Metric.ball_mem_nhds (z - y) one_pos] with w hw
        rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
          Real.norm_eq_abs, Real.norm_eq_abs] at hw
        have h1' : |w.1 - (z.1 - y.1)| ≤ 1 := (le_max_left _ _).trans hw.le
        have h2' : |w.2 - (z.2 - y.2)| ≤ 1 := (le_max_right _ _).trans hw.le
        have h1 : |w.1 - z.1| ≤ 2 * d + 2 := by
          obtain ⟨a1, a2⟩ := abs_le.mp h1'; obtain ⟨b1, b2⟩ := abs_le.mp hy.1
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have h2 : |w.2 - z.2| ≤ 2 * d + 2 := by
          obtain ⟨a1, a2⟩ := abs_le.mp h2'; obtain ⟨b1, b2⟩ := abs_le.mp hy.2
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        dsimp only [g]; rw [hχ_one w h1 h2, one_mul]
      rw [hfd_eq]
    · have hG0 : Gcut ϱ d y = 0 := by
        rw [not_and_or, not_le, not_le] at hy
        rcases hy with h1 | h2
        · have harg : 1 ≤ |y.1 / d| := by rw [abs_div, abs_of_pos hd]; exact (one_le_div hd).2 h1.le
          simp [Gcut, gevreyBump_eq_zero_of_abs_ge_one ϱ harg]
        · have harg : 1 ≤ |y.2 / d| := by rw [abs_div, abs_of_pos hd]; exact (one_le_div hd).2 h2.le
          simp [Gcut, gevreyBump_eq_zero_of_abs_ge_one ϱ harg]
      rw [hG0, zero_mul, zero_mul]
  rw [hKd_eq, hscale, SQG.CZ.Kd_one_apply ϱ hgs_cd hgs_supp (d⁻¹ • z), hcoord (0, 1), hcoord (1, 0)]

/-- Uniform box convergence of `Kd ϱ d` from uniform `C¹` convergence on the `d`-enlarged box. -/
lemma norm_Kd_sub_le_of_c1_box (ϱ : GevreyBump) {d R δ : ℝ} (hd : 0 < d) (hδ : 0 ≤ δ)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂)
    (hclose : ∀ w : ℝ × ℝ, |w.1| ≤ R + d → |w.2| ≤ R + d →
      ‖fderiv ℝ f₁ w - fderiv ℝ f₂ w‖ ≤ δ)
    {z : ℝ × ℝ} (hz1 : |z.1| ≤ R) (hz2 : |z.2| ≤ R) :
    ‖Kd ϱ d f₁ z - Kd ϱ d f₂ z‖ ≤ (∫ y : ℝ × ℝ, Gcut ϱ d y) * δ := by
  have hG_int := integrable_Gcut ϱ hd
  have hG_nn : ∀ y, 0 ≤ Gcut ϱ d y := SQG.CZ.Gcut_nonneg ϱ d
  have hcoord : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 →
      |(∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ f₁ (z - y) v) -
        (∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ f₂ (z - y) v)| ≤ (∫ y : ℝ × ℝ, Gcut ϱ d y) * δ := by
    intro v hv
    have hint_one : ∀ (f : ℝ × ℝ → ℝ), ContDiff ℝ 1 f →
        Integrable (fun y : ℝ × ℝ => Gcut ϱ d y * fderiv ℝ f (z - y) v) := by
      intro f hf
      have hK : IsCompact (Icc (-d) d ×ˢ Icc (-d) d) := isCompact_Icc.prod isCompact_Icc
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
        (((hf.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).clm_apply
          continuous_const).continuousOn
      refine (hG_int.const_mul (max M 0)).mono'
        (hG_int.aestronglyMeasurable.mul
          (((hf.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).clm_apply
            continuous_const).aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
      by_cases hy : |y.1| ≤ d ∧ |y.2| ≤ d
      · rw [norm_mul, Real.norm_of_nonneg (hG_nn y)]
        have h1 : ‖fderiv ℝ f (z - y) v‖ ≤ max M 0 :=
          (hM y ⟨abs_le.mp hy.1, abs_le.mp hy.2⟩).trans (le_max_left _ _)
        calc Gcut ϱ d y * ‖fderiv ℝ f (z - y) v‖ ≤ Gcut ϱ d y * max M 0 :=
              mul_le_mul_of_nonneg_left h1 (hG_nn y)
          _ = max M 0 * Gcut ϱ d y := mul_comm _ _
      · have hG0 : Gcut ϱ d y = 0 := by
          rw [not_and_or, not_le, not_le] at hy
          rcases hy with h1 | h2
          · have harg : 1 ≤ |y.1 / d| := by rw [abs_div, abs_of_pos hd]; exact (one_le_div hd).2 h1.le
            simp [Gcut, gevreyBump_eq_zero_of_abs_ge_one ϱ harg]
          · have harg : 1 ≤ |y.2 / d| := by rw [abs_div, abs_of_pos hd]; exact (one_le_div hd).2 h2.le
            simp [Gcut, gevreyBump_eq_zero_of_abs_ge_one ϱ harg]
        simp [hG0]
    rw [← integral_sub (hint_one f₁ hf₁) (hint_one f₂ hf₂)]
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ y : ℝ × ℝ, |Gcut ϱ d y * fderiv ℝ f₁ (z - y) v - Gcut ϱ d y * fderiv ℝ f₂ (z - y) v|
        ≤ ∫ y : ℝ × ℝ, Gcut ϱ d y * δ := by
          refine integral_mono (((hint_one f₁ hf₁).sub (hint_one f₂ hf₂)).abs)
            (hG_int.mul_const δ) fun y => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (hG_nn y)]
          by_cases hy : |y.1| ≤ d ∧ |y.2| ≤ d
          · have hw1 : |(z - y).1| ≤ R + d := by
              change |z.1 - y.1| ≤ R + d
              exact (abs_sub z.1 y.1).trans (add_le_add hz1 hy.1)
            have hw2 : |(z - y).2| ≤ R + d := by
              change |z.2 - y.2| ≤ R + d
              exact (abs_sub z.2 y.2).trans (add_le_add hz2 hy.2)
            have hdiff : |fderiv ℝ f₁ (z - y) v - fderiv ℝ f₂ (z - y) v| ≤ δ := by
              change |(fderiv ℝ f₁ (z - y) - fderiv ℝ f₂ (z - y)) v| ≤ δ
              exact ((fderiv ℝ f₁ (z - y) - fderiv ℝ f₂ (z - y)).le_opNorm v).trans
                ((mul_le_mul_of_nonneg_right (hclose (z - y) hw1 hw2) (norm_nonneg v)).trans
                  (mul_le_of_le_one_right hδ hv))
            exact mul_le_mul_of_nonneg_left hdiff (hG_nn y)
          · have hG0 : Gcut ϱ d y = 0 := by
              rw [not_and_or, not_le, not_le] at hy
              rcases hy with h1 | h2
              · have harg : 1 ≤ |y.1 / d| := by rw [abs_div, abs_of_pos hd]; exact (one_le_div hd).2 h1.le
                simp [Gcut, gevreyBump_eq_zero_of_abs_ge_one ϱ harg]
              · have harg : 1 ≤ |y.2 / d| := by rw [abs_div, abs_of_pos hd]; exact (one_le_div hd).2 h2.le
                simp [Gcut, gevreyBump_eq_zero_of_abs_ge_one ϱ harg]
            simp [hG0]
      _ = (∫ y : ℝ × ℝ, Gcut ϱ d y) * δ := integral_mul_const _ _
  rw [Kd_apply_of_c1 ϱ hd hf₁ z, Kd_apply_of_c1 ϱ hd hf₂ z, Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, neg_sub_neg]
  exact max_le (by rw [abs_sub_comm]; exact hcoord (0, 1) (by simp [Prod.norm_def]))
    (hcoord (1, 0) (by simp [Prod.norm_def]))

/-- Elementary `L² + Lipschitz ⇒ L^∞` interpolation on a 2D box. -/
lemma abs_le_of_L2_box_and_lip {R L δ : ℝ} (_hR : 0 ≤ R) (hL : 0 < L) (hδ : 0 < δ)
    {f : ℝ × ℝ → ℝ} (hf_lip : ∀ p q : ℝ × ℝ, |f p - f q| ≤ L * ‖p - q‖)
    (hf_int : IntegrableOn (fun p : ℝ × ℝ => f p ^ 2)
      (Icc (-(R + 1)) (R + 1) ×ˢ Icc (-(R + 1)) (R + 1)))
    (hf_L2 : ∫ p in Icc (-(R + 1)) (R + 1) ×ˢ Icc (-(R + 1)) (R + 1), f p ^ 2 <
      (min 1 (δ / (2 * L))) ^ 2 * δ ^ 2)
    {p : ℝ × ℝ} (hp1 : |p.1| ≤ R) (hp2 : |p.2| ≤ R) :
    |f p| ≤ δ := by
  by_contra hgt
  push Not at hgt
  let r : ℝ := min 1 (δ / (2 * L))
  have hr_pos : 0 < r := lt_min one_pos (by positivity)
  have hr_le1 : r ≤ 1 := min_le_left _ _
  have hr_le : r ≤ δ / (2 * L) := min_le_right _ _
  let Q : Set (ℝ × ℝ) := Icc (p.1 - r) (p.1 + r) ×ˢ Icc (p.2 - r) (p.2 + r)
  let B : Set (ℝ × ℝ) := Icc (-(R + 1)) (R + 1) ×ˢ Icc (-(R + 1)) (R + 1)
  have hQ_meas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hQ_sub : Q ⊆ B := fun q hq => by
    have hp1' := abs_le.mp hp1
    have hp2' := abs_le.mp hp2
    exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
  have hQ_vol : (volume Q).toReal = 4 * r ^ 2 := by
    rw [show Q = Icc (p.1 - r) (p.1 + r) ×ˢ Icc (p.2 - r) (p.2 + r) from rfl,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
    ring
  have hlow : ∀ q ∈ Q, (δ / 2) ^ 2 ≤ f q ^ 2 := fun q hq => by
    have hnorm : ‖q - p‖ ≤ r := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (abs_le.mpr ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩)
        (abs_le.mpr ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩)
    have hdiff : |f q - f p| ≤ δ / 2 := by
      calc |f q - f p| ≤ L * ‖q - p‖ := hf_lip q p
        _ ≤ L * r := mul_le_mul_of_nonneg_left hnorm hL.le
        _ ≤ L * (δ / (2 * L)) := mul_le_mul_of_nonneg_left hr_le hL.le
        _ = δ / 2 := by field_simp [hL.ne']
    have hfq : δ / 2 ≤ |f q| := by
      have := abs_sub_abs_le_abs_sub (f p) (f q)
      rw [abs_sub_comm] at this; linarith
    rw [← sq_abs (f q)]
    exact pow_le_pow_left₀ (by positivity) hfq 2
  have hconst_int : IntegrableOn (fun _ : ℝ × ℝ => (δ / 2) ^ 2) Q :=
    integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hge : r ^ 2 * δ ^ 2 ≤ ∫ q in B, f q ^ 2 := by
    calc r ^ 2 * δ ^ 2 = (4 * r ^ 2) * (δ / 2) ^ 2 := by ring
      _ = ∫ _ in Q, (δ / 2) ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, hQ_vol]
      _ ≤ ∫ q in Q, f q ^ 2 := setIntegral_mono_on hconst_int (hf_int.mono_set hQ_sub) hQ_meas hlow
      _ ≤ ∫ q in B, f q ^ 2 :=
            setIntegral_mono_set hf_int (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hQ_sub)
  linarith

/-- Elementary `L^∞ + C² ⇒ C¹` interpolation on a 2D box (no square roots). -/
lemma norm_fderiv_le_of_linf_box_and_c2 {R M₂ δ : ℝ} (_hR : 0 ≤ R) (hM₂ : 0 < M₂) (hδ : 0 < δ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf2 : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 2 f p‖ ≤ M₂)
    (hf0 : ∀ p : ℝ × ℝ, |p.1| ≤ R + 1 → |p.2| ≤ R + 1 →
      |f p| ≤ min 1 (δ / (4 * M₂)) * (δ / 4))
    {p : ℝ × ℝ} (hp1 : |p.1| ≤ R) (hp2 : |p.2| ≤ R) :
    ‖fderiv ℝ f p‖ ≤ δ := by
  let h : ℝ := min 1 (δ / (4 * M₂))
  have hh_pos : 0 < h := lt_min one_pos (by positivity)
  have hh_le1 : h ≤ 1 := min_le_left _ _
  have hh_le : h ≤ δ / (4 * M₂) := min_le_right _ _
  have hunit : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → |fderiv ℝ f p v| ≤ δ := by
    intro v hv
    let g : ℝ → ℝ := fun t => f (p + t • v)
    let g' : ℝ → ℝ := fun t => fderiv ℝ f (p + t • v) v
    have hg_der : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
      have hlin : HasDerivAt (fun s : ℝ => p + s • v) v t := by
        simpa using (hasDerivAt_id t).smul_const v |>.const_add p
      exact (hf.differentiable (by norm_num) (p + t • v)).hasFDerivAt.comp_hasDerivAt t hlin
    have hg'_cont : Continuous g' := by
      have hfd_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
      exact (hfd_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
        continuous_const
    have hftc : ∫ t in (0 : ℝ)..h, g' t = g h - g 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg_der t)
        (hg'_cont.intervalIntegrable 0 h)
    have hfd_lip : ∀ t ∈ Icc (0 : ℝ) h, |g' t - g' 0| ≤ M₂ * t := by
      intro t ht
      have hfd_diff : ∀ q : ℝ × ℝ, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) q) q := fun q =>
        ((hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by simp) q).hasFDerivAt
      have hfd_bd : ∀ q : ℝ × ℝ, ‖fderiv ℝ (fderiv ℝ f) q‖ ≤ M₂ := fun q => by
        refine ContinuousLinearMap.opNorm_le_bound _ hM₂.le fun u₁ => ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM₂.le (norm_nonneg u₁)) fun u₂ => ?_
        have heq_it : fderiv ℝ (fderiv ℝ f) q u₁ u₂ = iteratedFDeriv ℝ 2 f q ![u₁, u₂] := by
          simp [iteratedFDeriv_two_apply]
        rw [heq_it]
        calc ‖iteratedFDeriv ℝ 2 f q ![u₁, u₂]‖
            ≤ ‖iteratedFDeriv ℝ 2 f q‖ * ∏ i : Fin 2, ‖![u₁, u₂] i‖ :=
              (iteratedFDeriv ℝ 2 f q).le_opNorm _
          _ = ‖iteratedFDeriv ℝ 2 f q‖ * (‖u₁‖ * ‖u₂‖) := by simp [Fin.prod_univ_two]
          _ ≤ M₂ * (‖u₁‖ * ‖u₂‖) := mul_le_mul_of_nonneg_right (hf2 q) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = M₂ * ‖u₁‖ * ‖u₂‖ := by ring
      have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fderiv ℝ f) (f' := fderiv ℝ (fderiv ℝ f)) (s := univ)
        (fun q _ => (hfd_diff q).hasFDerivWithinAt) (fun q _ => hfd_bd q) convex_univ
        (mem_univ p) (mem_univ (p + t • v))
      have hsub : (p + t • v) - p = t • v := by abel
      rw [hsub, norm_smul, Real.norm_of_nonneg ht.1] at hmvt
      have h1 : |g' t - g' 0| ≤ ‖fderiv ℝ f (p + t • v) - fderiv ℝ f p‖ * ‖v‖ := by
        have hEq : g' t - g' 0 = (fderiv ℝ f (p + t • v) - fderiv ℝ f p) v := by
          dsimp only [g']; simp
        rw [hEq]
        exact (fderiv ℝ f (p + t • v) - fderiv ℝ f p).le_opNorm v
      calc |g' t - g' 0| ≤ (M₂ * (t * ‖v‖)) * ‖v‖ :=
            h1.trans (mul_le_mul_of_nonneg_right hmvt (norm_nonneg v))
        _ ≤ (M₂ * (t * 1)) * 1 := by
            have ht0 := ht.1
            have : t * ‖v‖ ≤ t * 1 := mul_le_mul_of_nonneg_left hv ht0
            have : M₂ * (t * ‖v‖) ≤ M₂ * (t * 1) := mul_le_mul_of_nonneg_left this hM₂.le
            exact mul_le_mul this hv (norm_nonneg v) (by positivity)
        _ = M₂ * t := by ring
    have hint_diff : |∫ t in (0 : ℝ)..h, (g' t - g' 0)| ≤ M₂ * h ^ 2 / 2 := by
      have hsub_int : IntervalIntegrable (fun t => g' t - g' 0) volume 0 h :=
        (hg'_cont.sub continuous_const).intervalIntegrable 0 h
      have hlin_int : IntervalIntegrable (fun t => M₂ * t) volume 0 h :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 h
      have h1 : |∫ t in (0 : ℝ)..h, (g' t - g' 0)| ≤ ∫ t in (0 : ℝ)..h, |g' t - g' 0| :=
        intervalIntegral.abs_integral_le_integral_abs hh_pos.le
      have h2 : ∫ t in (0 : ℝ)..h, |g' t - g' 0| ≤ ∫ t in (0 : ℝ)..h, M₂ * t :=
        intervalIntegral.integral_mono_on hh_pos.le hsub_int.abs hlin_int hfd_lip
      have h3 : ∫ t in (0 : ℝ)..h, M₂ * t = M₂ * h ^ 2 / 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]; ring
      linarith
    have hsplit : h * g' 0 = (g h - g 0) - ∫ t in (0 : ℝ)..h, (g' t - g' 0) := by
      rw [intervalIntegral.integral_sub (hg'_cont.intervalIntegrable 0 h)
        (continuous_const.intervalIntegrable 0 h), intervalIntegral.integral_const, smul_eq_mul,
        sub_zero, hftc]
      ring
    have hph1 : |(p + h • v).1| ≤ R + 1 := by
      change |p.1 + h * v.1| ≤ R + 1
      have hv1 : |v.1| ≤ 1 := (le_max_left _ _).trans hv
      calc |p.1 + h * v.1| ≤ |p.1| + |h * v.1| := abs_add_le _ _
        _ = |p.1| + h * |v.1| := by rw [abs_mul, abs_of_pos hh_pos]
        _ ≤ R + 1 * 1 := add_le_add hp1 (mul_le_mul hh_le1 hv1 (abs_nonneg _) zero_le_one)
        _ = R + 1 := by ring
    have hph2 : |(p + h • v).2| ≤ R + 1 := by
      change |p.2 + h * v.2| ≤ R + 1
      have hv2 : |v.2| ≤ 1 := (le_max_right _ _).trans hv
      calc |p.2 + h * v.2| ≤ |p.2| + |h * v.2| := abs_add_le _ _
        _ = |p.2| + h * |v.2| := by rw [abs_mul, abs_of_pos hh_pos]
        _ ≤ R + 1 * 1 := add_le_add hp2 (mul_le_mul hh_le1 hv2 (abs_nonneg _) zero_le_one)
        _ = R + 1 := by ring
    have hgh : |g h| ≤ h * (δ / 4) := hf0 (p + h • v) hph1 hph2
    have hg0 : |g 0| ≤ h * (δ / 4) := by
      simpa [g] using hf0 p (by linarith) (by linarith)
    have hmul_bd : h * |g' 0| ≤ h * δ := by
      have h1 : |h * g' 0| ≤ |g h| + |g 0| + |∫ t in (0 : ℝ)..h, (g' t - g' 0)| := by
        rw [hsplit]
        calc |(g h - g 0) - ∫ t in (0 : ℝ)..h, (g' t - g' 0)|
            ≤ |g h - g 0| + |∫ t in (0 : ℝ)..h, (g' t - g' 0)| := abs_sub _ _
          _ ≤ (|g h| + |g 0|) + |∫ t in (0 : ℝ)..h, (g' t - g' 0)| := by linarith [abs_sub (g h) (g 0)]
      rw [abs_mul, abs_of_pos hh_pos] at h1
      have hM2h : M₂ * h ≤ δ / 4 := by
        calc M₂ * h ≤ M₂ * (δ / (4 * M₂)) := mul_le_mul_of_nonneg_left hh_le hM₂.le
          _ = δ / 4 := by field_simp [hM₂.ne']
      have h2 : M₂ * h ^ 2 / 2 ≤ h * (δ / 8) := by
        have : M₂ * h ^ 2 / 2 = h * (M₂ * h / 2) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (by linarith) hh_pos.le
      have hhd : 0 ≤ h * δ := mul_nonneg hh_pos.le hδ.le
      linarith
    have hres : |g' 0| ≤ δ := le_of_mul_le_mul_left hmul_bd hh_pos
    simpa [g'] using hres
  refine ContinuousLinearMap.opNorm_le_bound _ hδ.le fun v => ?_
  by_cases hv0 : ‖v‖ = 0
  · rw [norm_eq_zero.mp hv0, map_zero, norm_zero, norm_zero, mul_zero]
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    have hu : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    have h1 := hunit (‖v‖⁻¹ • v) hu
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_le_iff₀ hv_pos] at h1
    simpa [Real.norm_eq_abs, mul_comm] using h1

/-! ### Part 2: Weighted `L²(ψ)` commutator and backward nonlocal PDE stability -/

/-- Smooth rational amplitude weight `ω(p) = (1 + p₁² + p₂²)⁻²`. -/
def weightOmega (p : ℝ × ℝ) : ℝ := ((1 + p.1 ^ 2 + p.2 ^ 2)⁻¹) ^ 2

/-- Smooth rational energy weight `ψ(p) = ω(p)² = (1 + p₁² + p₂²)⁻⁴`. -/
def weightPsi (p : ℝ × ℝ) : ℝ := weightOmega p ^ 2

lemma one_add_sq_add_sq_ge_one (p : ℝ × ℝ) : 1 ≤ 1 + p.1 ^ 2 + p.2 ^ 2 := by
  nlinarith [sq_nonneg p.1, sq_nonneg p.2]

lemma weightOmega_pos (p : ℝ × ℝ) : 0 < weightOmega p := by
  unfold weightOmega
  have h1 : 0 < 1 + p.1 ^ 2 + p.2 ^ 2 := by linarith [one_add_sq_add_sq_ge_one p]
  positivity

lemma weightOmega_le_one (p : ℝ × ℝ) : weightOmega p ≤ 1 := by
  unfold weightOmega
  have h1 : (1 + p.1 ^ 2 + p.2 ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_add_sq_add_sq_ge_one p)
  have h0 : 0 ≤ (1 + p.1 ^ 2 + p.2 ^ 2)⁻¹ := by positivity
  nlinarith

lemma weightPsi_pos (p : ℝ × ℝ) : 0 < weightPsi p := sq_pos_of_pos (weightOmega_pos p)

lemma weightPsi_le_one (p : ℝ × ℝ) : weightPsi p ≤ 1 := by
  unfold weightPsi
  have h0 := (weightOmega_pos p).le
  have h1 := weightOmega_le_one p
  nlinarith

lemma weightOmega_contDiff : ContDiff ℝ ∞ weightOmega := by
  unfold weightOmega
  have hden : ContDiff ℝ ∞ (fun p : ℝ × ℝ => 1 + p.1 ^ 2 + p.2 ^ 2) :=
    (contDiff_const.add (contDiff_fst.pow 2)).add (contDiff_snd.pow 2)
  exact (hden.inv fun p => by linarith [one_add_sq_add_sq_ge_one p]).pow 2

lemma weightPsi_contDiff : ContDiff ℝ ∞ weightPsi := weightOmega_contDiff.pow 2

lemma weightOmega_le_prod_inv (p : ℝ × ℝ) :
    weightOmega p ≤ (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹ := by
  unfold weightOmega
  have h1 : 0 < 1 + p.1 ^ 2 := by nlinarith [sq_nonneg p.1]
  have h2 : 0 < 1 + p.2 ^ 2 := by nlinarith [sq_nonneg p.2]
  have h12 : 0 < 1 + p.1 ^ 2 + p.2 ^ 2 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  rw [inv_pow, ← mul_inv, inv_le_inv₀ (sq_pos_of_pos h12) (mul_pos h1 h2)]
  nlinarith [sq_nonneg p.1, sq_nonneg p.2, sq_nonneg (p.1 ^ 2), sq_nonneg (p.2 ^ 2),
    mul_nonneg (sq_nonneg p.1) (sq_nonneg p.2)]

lemma integrable_one_add_sq_mul_weightPsi :
    Integrable (fun p : ℝ × ℝ => (1 + p.1 ^ 2 + p.2 ^ 2) * weightPsi p) := by
  have hprod : Integrable (fun p : ℝ × ℝ => (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) :=
    MeasureTheory.Integrable.mul_prod integrable_inv_one_add_sq integrable_inv_one_add_sq
  refine hprod.mono' (((continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2)).mul
    weightPsi_contDiff.continuous).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  have h12 : 1 ≤ 1 + p.1 ^ 2 + p.2 ^ 2 := one_add_sq_add_sq_ge_one p
  have hnn : 0 ≤ (1 + p.1 ^ 2 + p.2 ^ 2) * weightPsi p :=
    mul_nonneg (by linarith) (weightPsi_pos p).le
  rw [Real.norm_of_nonneg hnn]
  have hle : (1 + p.1 ^ 2 + p.2 ^ 2) * weightPsi p ≤ weightOmega p := by
    unfold weightPsi weightOmega
    have hinv_le1 : (1 + p.1 ^ 2 + p.2 ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h12
    have hinv_pos : 0 < (1 + p.1 ^ 2 + p.2 ^ 2)⁻¹ := inv_pos.mpr (by linarith)
    have hmul : (1 + p.1 ^ 2 + p.2 ^ 2) * ((1 + p.1 ^ 2 + p.2 ^ 2)⁻¹ ^ 2) ^ 2 =
        (1 + p.1 ^ 2 + p.2 ^ 2)⁻¹ * ((1 + p.1 ^ 2 + p.2 ^ 2)⁻¹ ^ 2) := by
      have hne : 1 + p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by linarith
      field_simp [hne]
    rw [hmul]
    exact mul_le_of_le_one_left (sq_nonneg _) hinv_le1
  exact hle.trans (weightOmega_le_prod_inv p)

lemma integrable_weightPsi : Integrable weightPsi := by
  refine integrable_one_add_sq_mul_weightPsi.mono' weightPsi_contDiff.continuous.aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (weightPsi_pos p).le]
  exact le_mul_of_one_le_left (weightPsi_pos p).le (one_add_sq_add_sq_ge_one p)

lemma fderiv_weightPsi_apply (p v : ℝ × ℝ) :
    fderiv ℝ weightPsi p v =
      -(8 * (p.1 * v.1 + p.2 * v.2) * (1 + p.1 ^ 2 + p.2 ^ 2)⁻¹) * weightPsi p := by
  let q : ℝ × ℝ → ℝ := fun z => 1 + z.1 ^ 2 + z.2 ^ 2
  have hq_pos : 0 < q p := by dsimp only [q]; linarith [one_add_sq_add_sq_ge_one p]
  have hq_der : HasFDerivAt q
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h1 : HasFDerivAt (fun z : ℝ × ℝ => z.1 ^ 2) ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2
      simpa [pow_one] using h
    have h2 : HasFDerivAt (fun z : ℝ × ℝ => z.2 ^ 2) ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have h := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2
      simpa [pow_one] using h
    have hsum := ((hasFDerivAt_const (1 : ℝ) p).add h1).add h2
    convert hsum using 1
    exact ContinuousLinearMap.ext fun v => by simp [smul_eq_mul]
  have hinv_der : HasFDerivAt (fun z => (q z)⁻¹)
      (-(q p ^ 2)⁻¹ • ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    have h := (hasDerivAt_inv hq_pos.ne').comp_hasFDerivAt p hq_der
    simpa [Function.comp_def] using h
  have hpow4 : weightPsi = fun z => ((q z)⁻¹) ^ 4 := by
    funext z; unfold weightPsi weightOmega; dsimp only [q]; ring
  have hpsi_der : HasFDerivAt (fun z => ((q z)⁻¹) ^ 4)
      ((4 * ((q p)⁻¹) ^ 3) • (-(q p ^ 2)⁻¹ • ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ))) p := by
    have h := hinv_der.pow 4
    simpa [Nat.cast_ofNat] using h
  rw [hpow4, hpsi_der.fderiv]
  have heval : (((4 * (q p)⁻¹ ^ 3) • (-(q p ^ 2)⁻¹ •
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ))) v) =
      (4 * (q p)⁻¹ ^ 3) * (-(q p ^ 2)⁻¹ * (2 * p.1 * v.1 + 2 * p.2 * v.2)) := by
    simp [smul_eq_mul]; ring
  rw [heval]
  dsimp only [q, weightPsi, weightOmega]
  field_simp [hq_pos.ne']
  ring

lemma abs_fderiv_weightPsi_le {C_lin M_b : ℝ} (hC : 0 ≤ C_lin) (hM : 0 ≤ M_b)
    (p v : ℝ × ℝ) (hv : ‖v‖ ≤ C_lin * ‖p‖ + M_b) :
    |fderiv ℝ weightPsi p v| ≤ (32 * C_lin + 16 * M_b) * weightPsi p := by
  rw [fderiv_weightPsi_apply, abs_mul, abs_of_pos (weightPsi_pos p), abs_neg, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 8),
    abs_of_pos (inv_pos.mpr (by linarith [one_add_sq_add_sq_ge_one p] : 0 < 1 + p.1 ^ 2 + p.2 ^ 2))]
  refine mul_le_mul_of_nonneg_right ?_ (weightPsi_pos p).le
  have hden : 0 < 1 + p.1 ^ 2 + p.2 ^ 2 := by linarith [one_add_sq_add_sq_ge_one p]
  rw [mul_inv_le_iff₀ hden]
  have hv1 : |v.1| ≤ ‖v‖ := le_max_left _ _
  have hv2 : |v.2| ≤ ‖v‖ := le_max_right _ _
  have hdot : |p.1 * v.1 + p.2 * v.2| ≤ (|p.1| + |p.2|) * (C_lin * ‖p‖ + M_b) := by
    calc |p.1 * v.1 + p.2 * v.2| ≤ |p.1 * v.1| + |p.2 * v.2| := abs_add_le _ _
      _ = |p.1| * |v.1| + |p.2| * |v.2| := by rw [abs_mul, abs_mul]
      _ ≤ |p.1| * ‖v‖ + |p.2| * ‖v‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hv1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hv2 (abs_nonneg _))
      _ = (|p.1| + |p.2|) * ‖v‖ := by ring
      _ ≤ (|p.1| + |p.2|) * (C_lin * ‖p‖ + M_b) :=
          mul_le_mul_of_nonneg_left hv (by positivity)
  have hp_norm_sq : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases max_cases |p.1| |p.2| with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1, sq_abs]; nlinarith [sq_nonneg p.2]
    · rw [h1, sq_abs]; nlinarith [sq_nonneg p.1]
  have hsum_norm : (|p.1| + |p.2|) * ‖p‖ ≤ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) := by
    have h1 : |p.1| ≤ ‖p‖ := le_max_left _ _
    have h2 : |p.2| ≤ ‖p‖ := le_max_right _ _
    nlinarith [norm_nonneg p, hp_norm_sq]
  have hsum_lin : |p.1| + |p.2| ≤ 1 + p.1 ^ 2 + p.2 ^ 2 := by
    nlinarith [sq_nonneg (|p.1| - 1 / 2), sq_nonneg (|p.2| - 1 / 2), sq_abs p.1, sq_abs p.2]
  have h3 : (|p.1| + |p.2|) * (C_lin * ‖p‖ + M_b) =
      C_lin * ((|p.1| + |p.2|) * ‖p‖) + M_b * (|p.1| + |p.2|) := by ring
  nlinarith [hdot, h3, hsum_norm, hsum_lin]

lemma abs_weightOmega_sub_le {d : ℝ} (hd : 0 ≤ d) {z y : ℝ × ℝ} (hy : ‖y‖ ≤ d) :
    |weightOmega (z - y) - weightOmega z| ≤
      2 * (1 + d) * (3 + 4 * d ^ 2) * ‖y‖ * weightOmega (z - y) := by
  let a : ℝ := 1 + (z.1 - y.1) ^ 2 + (z.2 - y.2) ^ 2
  let b : ℝ := 1 + z.1 ^ 2 + z.2 ^ 2
  have ha1 : 1 ≤ a := by dsimp only [a]; nlinarith [sq_nonneg (z.1 - y.1), sq_nonneg (z.2 - y.2)]
  have hb1 : 1 ≤ b := by dsimp only [b]; nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hy1 : |y.1| ≤ ‖y‖ := le_max_left _ _
  have hy2 : |y.2| ≤ ‖y‖ := le_max_right _ _
  have ha_le : a ≤ (2 + 4 * d ^ 2) * b := by
    have h1 : (z.1 - y.1) ^ 2 ≤ 2 * z.1 ^ 2 + 2 * d ^ 2 := by
      have : y.1 ^ 2 ≤ d ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hy1.trans hy) 2
      nlinarith [sq_nonneg (z.1 + y.1)]
    have h2 : (z.2 - y.2) ^ 2 ≤ 2 * z.2 ^ 2 + 2 * d ^ 2 := by
      have : y.2 ^ 2 ≤ d ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hy2.trans hy) 2
      nlinarith [sq_nonneg (z.2 + y.2)]
    dsimp only [a, b]; nlinarith [sq_nonneg d, sq_nonneg z.1, sq_nonneg z.2]
  have hba : |b - a| ≤ 2 * (1 + d) * ‖y‖ * b := by
    have hfac : b - a = y.1 * (2 * z.1 - y.1) + y.2 * (2 * z.2 - y.2) := by
      dsimp only [a, b]; ring
    have ht1 : |2 * z.1 - y.1| ≤ (1 + d) * b := by
      have h1 : |2 * z.1 - y.1| ≤ 2 * |z.1| + |y.1| := by
        calc |2 * z.1 - y.1| ≤ |2 * z.1| + |y.1| := abs_sub _ _
          _ = 2 * |z.1| + |y.1| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h2 : 2 * |z.1| ≤ 1 + z.1 ^ 2 := by nlinarith [sq_nonneg (|z.1| - 1), sq_abs z.1]
      have h3 : 1 + z.1 ^ 2 ≤ b := by dsimp only [b]; nlinarith [sq_nonneg z.2]
      have h4 : |y.1| ≤ d * b := by nlinarith [hy1.trans hy, hb1]
      linarith
    have ht2 : |2 * z.2 - y.2| ≤ (1 + d) * b := by
      have h1 : |2 * z.2 - y.2| ≤ 2 * |z.2| + |y.2| := by
        calc |2 * z.2 - y.2| ≤ |2 * z.2| + |y.2| := abs_sub _ _
          _ = 2 * |z.2| + |y.2| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h2 : 2 * |z.2| ≤ 1 + z.2 ^ 2 := by nlinarith [sq_nonneg (|z.2| - 1), sq_abs z.2]
      have h3 : 1 + z.2 ^ 2 ≤ b := by dsimp only [b]; nlinarith [sq_nonneg z.1]
      have h4 : |y.2| ≤ d * b := by nlinarith [hy2.trans hy, hb1]
      linarith
    rw [hfac]
    calc |y.1 * (2 * z.1 - y.1) + y.2 * (2 * z.2 - y.2)|
        ≤ |y.1| * |2 * z.1 - y.1| + |y.2| * |2 * z.2 - y.2| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ ‖y‖ * ((1 + d) * b) + ‖y‖ * ((1 + d) * b) :=
            add_le_add (mul_le_mul hy1 ht1 (abs_nonneg _) (norm_nonneg _))
              (mul_le_mul hy2 ht2 (abs_nonneg _) (norm_nonneg _))
      _ = 2 * (1 + d) * ‖y‖ * b := by ring
  change |(a⁻¹) ^ 2 - (b⁻¹) ^ 2| ≤ 2 * (1 + d) * (3 + 4 * d ^ 2) * ‖y‖ * (a⁻¹) ^ 2
  have hdiff : (a⁻¹) ^ 2 - (b⁻¹) ^ 2 = ((b - a) * (b + a)) / (a ^ 2 * b ^ 2) := by
    field_simp [ha_pos.ne', hb_pos.ne']; ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos (by positivity : 0 < a ^ 2 * b ^ 2),
    abs_of_pos (by linarith : 0 < b + a), div_le_iff₀ (by positivity : 0 < a ^ 2 * b ^ 2)]
  have hsum : b + a ≤ (3 + 4 * d ^ 2) * b := by linarith
  have hprod : |b - a| * (b + a) ≤ (2 * (1 + d) * ‖y‖ * b) * ((3 + 4 * d ^ 2) * b) :=
    mul_le_mul hba hsum (by linarith) (by positivity)
  have hrhs : 2 * (1 + d) * (3 + 4 * d ^ 2) * ‖y‖ * a⁻¹ ^ 2 * (a ^ 2 * b ^ 2) =
      (2 * (1 + d) * ‖y‖ * b) * ((3 + 4 * d ^ 2) * b) := by
    field_simp [ha_pos.ne']
  linarith

/-- Helper: `‖y‖⁻¹` is integrable on `[-d, d]²` (directly from `SQG.CZ.lintegral_inv_max_on_box`). -/
lemma integrableOn_inv_norm_box {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun y : ℝ × ℝ => ‖y‖⁻¹) (Icc (-d) d ×ˢ Icc (-d) d) := by
  have hmeas : AEStronglyMeasurable (fun y : ℝ × ℝ => ‖y‖⁻¹)
      (volume.restrict (Icc (-d) d ×ˢ Icc (-d) d)) :=
    (continuous_norm.measurable.inv).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  have hsub : ∀ y : ℝ × ℝ, ‖‖y‖⁻¹‖ₑ = ENNReal.ofReal (max |y.1| |y.2|)⁻¹ := fun y => by
    rw [Real.eNorm_eq_ofReal (inv_nonneg.mpr (norm_nonneg y)), Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  simp_rw [hsub]
  have hlt := SQG.CZ.lintegral_inv_max_on_box hd
  exact hlt.trans_lt ENNReal.ofReal_lt_top

/-- Exact commutator formula for `[weightOmega, K_d]` via 1D FTC on non-zero horizontal/vertical lines. -/
lemma Kd_comm_weightOmega_apply (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {w : ℝ × ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) (z : ℝ × ℝ) :
    (Kd ϱ d (fun p => weightOmega p * w p) z).2 - weightOmega z * (Kd ϱ d w z).2 =
      ∫ y in Icc (-d) d ×ˢ Icc (-d) d,
        fderiv ℝ (Gcut ϱ d) y (1, 0) * (weightOmega (z - y) - weightOmega z) * w (z - y) ∧
    (Kd ϱ d (fun p => weightOmega p * w p) z).1 - weightOmega z * (Kd ϱ d w z).1 =
      -(∫ y in Icc (-d) d ×ˢ Icc (-d) d,
        fderiv ℝ (Gcut ϱ d) y (0, 1) * (weightOmega (z - y) - weightOmega z) * w (z - y)) := by
  have hωw_cd : ContDiff ℝ 1 (fun p => weightOmega p * w p) :=
    (weightOmega_contDiff.of_le (by simp)).mul hw
  have hG_int := integrable_Gcut ϱ hd
  have hG_nn := SQG.CZ.Gcut_nonneg ϱ d
  have hG_zero : ∀ y : ℝ × ℝ, ¬ (|y.1| ≤ d ∧ |y.2| ≤ d) → Gcut ϱ d y = 0 := fun y hy => by
    rw [not_and_or, not_le, not_le] at hy
    rcases hy with h1 | h2
    · have harg : 1 ≤ |y.1 / d| := by rw [abs_div, abs_of_pos hd]; exact (one_le_div hd).2 h1.le
      simp [Gcut, gevreyBump_eq_zero_of_abs_ge_one ϱ harg]
    · have harg : 1 ≤ |y.2 / d| := by rw [abs_div, abs_of_pos hd]; exact (one_le_div hd).2 h2.le
      simp [Gcut, gevreyBump_eq_zero_of_abs_ge_one ϱ harg]
  have hG_bdry : ∀ y : ℝ × ℝ, (|y.1| = d ∨ |y.2| = d) → Gcut ϱ d y = 0 := fun y hy => by
    rcases hy with h1 | h2
    · have harg : 1 ≤ |y.1 / d| := by rw [abs_div, abs_of_pos hd, h1, div_self hd.ne']
      simp [Gcut, gevreyBump_eq_zero_of_abs_ge_one ϱ harg]
    · have harg : 1 ≤ |y.2 / d| := by rw [abs_div, abs_of_pos hd, h2, div_self hd.ne']
      simp [Gcut, gevreyBump_eq_zero_of_abs_ge_one ϱ harg]
  let B : Set (ℝ × ℝ) := Icc (-d) d ×ˢ Icc (-d) d
  have hB_comp : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hB_meas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  -- Continuity and integrability on `B` of the product-rule integrands and the commutator integrand.
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := norm_iteratedFDeriv_Gcut_le ϱ 1
  have hG'_bd : ∀ y : ℝ × ℝ, y ≠ 0 → ‖fderiv ℝ (Gcut ϱ d) y‖ ≤ K₁ / ‖y‖ ^ 2 := fun y hy => by
    rw [← norm_iteratedFDeriv_one]
    exact hK₁ hd y hy
  have hC_ω : ∀ y ∈ B, |weightOmega (z - y) - weightOmega z| ≤
      2 * (1 + d) * (3 + 4 * d ^ 2) * ‖y‖ := fun y hy => by
    have hy_norm : ‖y‖ ≤ d := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (abs_le.mpr hy.1) (abs_le.mpr hy.2)
    exact (abs_weightOmega_sub_le hd.le hy_norm).trans
      (mul_le_of_le_one_right (by positivity) (weightOmega_le_one _))
  obtain ⟨Mw, hMw⟩ := hB_comp.exists_bound_of_continuousOn
    (hw.continuous.comp (continuous_const.sub continuous_id)).continuousOn
  have hInt_comm : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 →
      IntegrableOn (fun y : ℝ × ℝ =>
        fderiv ℝ (Gcut ϱ d) y v * (weightOmega (z - y) - weightOmega z) * w (z - y)) B := by
    intro v hv
    let C0 : ℝ := K₁ * (2 * (1 + d) * (3 + 4 * d ^ 2)) * max Mw 0
    refine ((integrableOn_inv_norm_box hd).const_mul C0).mono' (by
      have h1 : Measurable (fun y : ℝ × ℝ => fderiv ℝ (Gcut ϱ d) y v) :=
        (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_fderiv ℝ (Gcut ϱ d))
      have h2 : Continuous (fun y : ℝ × ℝ => weightOmega (z - y) - weightOmega z) :=
        (weightOmega_contDiff.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const
      have h3 : Continuous (fun y : ℝ × ℝ => w (z - y)) :=
        hw.continuous.comp (continuous_const.sub continuous_id)
      exact ((h1.mul h2.measurable).mul h3.measurable).aestronglyMeasurable) ?_
    refine (ae_restrict_mem hB_meas).mono fun y hy => ?_
    by_cases hy0 : y = 0
    · rw [hy0, sub_zero, sub_self, mul_zero, zero_mul, norm_zero]
      exact mul_nonneg (by positivity) (inv_nonneg.mpr (norm_nonneg _))
    · have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have hf1 : |fderiv ℝ (Gcut ϱ d) y v| ≤ K₁ / ‖y‖ ^ 2 :=
        ((fderiv ℝ (Gcut ϱ d) y).le_opNorm v).trans
          ((mul_le_mul_of_nonneg_right (hG'_bd y hy0) (norm_nonneg v)).trans
            (mul_le_of_le_one_right (by positivity) hv))
      have hf2 : |weightOmega (z - y) - weightOmega z| ≤ 2 * (1 + d) * (3 + 4 * d ^ 2) * ‖y‖ :=
        hC_ω y hy
      have hf3 : |w (z - y)| ≤ max Mw 0 := by
        have := hMw y hy; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
      calc |fderiv ℝ (Gcut ϱ d) y v| * |weightOmega (z - y) - weightOmega z| * |w (z - y)|
          ≤ (K₁ / ‖y‖ ^ 2) * (2 * (1 + d) * (3 + 4 * d ^ 2) * ‖y‖) * max Mw 0 := by
            gcongr
        _ = C0 * ‖y‖⁻¹ := by dsimp only [C0]; field_simp [hny.ne']
  have hInt_G_cont : ∀ (F : ℝ × ℝ → ℝ), Continuous F →
      Integrable (fun y : ℝ × ℝ => Gcut ϱ d y * F y) := by
    intro F hF
    obtain ⟨MF, hMF⟩ := hB_comp.exists_bound_of_continuousOn hF.continuousOn
    refine (hG_int.const_mul (max MF 0)).mono'
      (hG_int.aestronglyMeasurable.mul hF.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ B
    · rw [norm_mul, Real.norm_of_nonneg (hG_nn y)]
      calc Gcut ϱ d y * ‖F y‖ ≤ Gcut ϱ d y * max MF 0 :=
            mul_le_mul_of_nonneg_left ((hMF y hy).trans (le_max_left _ _)) (hG_nn y)
        _ = max MF 0 * Gcut ϱ d y := mul_comm _ _
    · have hnot : ¬ (|y.1| ≤ d ∧ |y.2| ≤ d) := fun h => hy ⟨abs_le.mp h.1, abs_le.mp h.2⟩
      simp [hG_zero y hnot]
  have hToBox : ∀ (F : ℝ × ℝ → ℝ),
      ∫ y : ℝ × ℝ, Gcut ϱ d y * F y = ∫ y in B, Gcut ϱ d y * F y := fun F => by
    rw [← integral_indicator hB_meas]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ B
    · simp [hy]
    · have hnot : ¬ (|y.1| ≤ d ∧ |y.2| ≤ d) := fun h => hy ⟨abs_le.mp h.1, abs_le.mp h.2⟩
      simp [hy, hG_zero y hnot]
  have hprod_fd : ∀ p v : ℝ × ℝ,
      fderiv ℝ (fun q => weightOmega q * w q) p v - weightOmega z * fderiv ℝ w p v =
        (weightOmega p - weightOmega z) * fderiv ℝ w p v + w p * fderiv ℝ weightOmega p v := fun p v => by
    have hd1 := (weightOmega_contDiff.differentiable (by simp) p).hasFDerivAt
    have hd2 := (hw.differentiable (by simp) p).hasFDerivAt
    have hm := (hd1.mul hd2).fderiv
    change fderiv ℝ (fun q => weightOmega q * w q) p =
      weightOmega p • fderiv ℝ w p + w p • fderiv ℝ weightOmega p at hm
    rw [hm]; simp [smul_eq_mul]; ring
  have hInt_lhs : ∀ v : ℝ × ℝ,
      IntegrableOn (fun y : ℝ × ℝ =>
        Gcut ϱ d y * ((weightOmega (z - y) - weightOmega z) * fderiv ℝ w (z - y) v +
          w (z - y) * fderiv ℝ weightOmega (z - y) v)) B := fun v =>
    (hInt_G_cont _ ((((weightOmega_contDiff.continuous.comp (continuous_const.sub continuous_id)).sub
      continuous_const).mul (((hw.continuous_fderiv (by simp)).comp
        (continuous_const.sub continuous_id)).clm_apply continuous_const)).add
      ((hw.continuous.comp (continuous_const.sub continuous_id)).mul
        (((weightOmega_contDiff.continuous_fderiv (by simp)).comp
          (continuous_const.sub continuous_id)).clm_apply continuous_const)))).integrableOn
  -- First component (coordinate 2 of `Kd`, derivative along `(1, 0)`): Fubini over `y₂` then 1D FTC in `y₁`.
  have h2 : ∫ y in B, Gcut ϱ d y *
        ((weightOmega (z - y) - weightOmega z) * fderiv ℝ w (z - y) (1, 0) +
          w (z - y) * fderiv ℝ weightOmega (z - y) (1, 0)) =
      ∫ y in B, fderiv ℝ (Gcut ϱ d) y (1, 0) * (weightOmega (z - y) - weightOmega z) * w (z - y) := by
    let F1 : ℝ × ℝ → ℝ := fun y =>
      Gcut ϱ d y * ((weightOmega (z - y) - weightOmega z) * fderiv ℝ w (z - y) (1, 0) +
        w (z - y) * fderiv ℝ weightOmega (z - y) (1, 0))
    let F2 : ℝ × ℝ → ℝ := fun y =>
      fderiv ℝ (Gcut ϱ d) y (1, 0) * (weightOmega (z - y) - weightOmega z) * w (z - y)
    have hF1 : IntegrableOn F1 B := hInt_lhs (1, 0)
    have hF2 : IntegrableOn F2 B := hInt_comm (1, 0) (by simp [Prod.norm_def])
    -- Swap to iterated integral `∫ y₂ in -d..d, ∫ y₁ in -d..d, ...`
    have hsw : ∀ (F : ℝ × ℝ → ℝ), IntegrableOn F B →
        ∫ y in B, F y = ∫ y₂ in Icc (-d) d, ∫ y₁ in Icc (-d) d, F (y₁, y₂) := fun F hF => by
      have hF' : Integrable F ((volume.restrict (Icc (-d) d)).prod (volume.restrict (Icc (-d) d))) := by
        simpa [B, IntegrableOn, Measure.volume_eq_prod, Measure.prod_restrict] using hF
      rw [show B = Icc (-d) d ×ˢ Icc (-d) d from rfl, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact integral_prod_symm F hF'
    rw [hsw F1 hF1, hsw F2 hF2]
    refine setIntegral_congr_ae measurableSet_Icc ?_
    have hne0 : ∀ᵐ y₂ : ℝ ∂volume, y₂ ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [hne0] with y₂ hy₂ _
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -d ≤ d),
      ← intervalIntegral.integral_of_le (by linarith : -d ≤ d)]
    -- 1D FTC on `[-d, d]` for `H(y₁) = Gcut ϱ d (y₁, y₂) * (ω(z - (y₁, y₂)) - ω z) * w(z - (y₁, y₂))`
    let H : ℝ → ℝ := fun y₁ =>
      Gcut ϱ d (y₁, y₂) * (weightOmega (z - (y₁, y₂)) - weightOmega z) * w (z - (y₁, y₂))
    have hH_der : ∀ y₁ : ℝ, HasDerivAt H (F2 (y₁, y₂) - F1 (y₁, y₂)) y₁ := fun y₁ => by
      have hne : ((y₁, y₂) : ℝ × ℝ) ≠ 0 := fun h0 => hy₂ (congrArg Prod.snd h0)
      have hline : HasDerivAt (fun x : ℝ => (x, y₂)) ((1 : ℝ), (0 : ℝ)) y₁ :=
        (hasDerivAt_id y₁).prodMk (hasDerivAt_const y₁ y₂)
      have hsub : HasDerivAt (fun x : ℝ => z - (x, y₂)) (-((1 : ℝ), (0 : ℝ))) y₁ := by
        convert (hasDerivAt_const y₁ z).sub hline using 1; simp
      have hdG : HasDerivAt (fun x => Gcut ϱ d (x, y₂)) (fderiv ℝ (Gcut ϱ d) (y₁, y₂) (1, 0)) y₁ := by
        simpa [Function.comp_def] using
          ((contDiffAt_Gcut ϱ d hne).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y₁ hline
      have hdω : HasDerivAt (fun x => weightOmega (z - (x, y₂)) - weightOmega z)
          (-(fderiv ℝ weightOmega (z - (y₁, y₂)) (1, 0))) y₁ := by
        have h := ((weightOmega_contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y₁ hsub).sub_const (weightOmega z)
        rw [map_neg] at h
        exact h
      have hdw : HasDerivAt (fun x => w (z - (x, y₂))) (-(fderiv ℝ w (z - (y₁, y₂)) (1, 0))) y₁ := by
        have h := (hw.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y₁ hsub
        rw [map_neg] at h
        exact h
      have hmul := (hdG.mul hdω).mul hdw
      convert hmul using 1
      dsimp only [F1, F2, Pi.mul_apply]; ring
    have hcont : Continuous (fun y₁ => F2 (y₁, y₂) - F1 (y₁, y₂)) := by
      have hGc : Continuous (fun y₁ : ℝ => Gcut ϱ d (y₁, y₂)) :=
        continuous_iff_continuousAt.mpr fun y₁ =>
          (contDiffAt_Gcut ϱ d (fun h0 => hy₂ (congrArg Prod.snd h0))).continuousAt.comp
            (continuous_id.prodMk continuous_const).continuousAt
      have hG'c : Continuous (fun y₁ : ℝ => fderiv ℝ (Gcut ϱ d) (y₁, y₂) (1, 0)) :=
        continuous_iff_continuousAt.mpr fun y₁ =>
          (((contDiffAt_Gcut ϱ d (fun h0 => hy₂ (congrArg Prod.snd h0))).continuousAt_fderiv (by simp)).comp
            (continuous_id.prodMk continuous_const).continuousAt).clm_apply continuousAt_const
      have hsub_c : Continuous (fun y₁ : ℝ => z - (y₁, y₂)) :=
        continuous_const.sub (continuous_id.prodMk continuous_const)
      have hωc : Continuous (fun y₁ : ℝ => weightOmega (z - (y₁, y₂)) - weightOmega z) :=
        (weightOmega_contDiff.continuous.comp hsub_c).sub continuous_const
      have hwc : Continuous (fun y₁ : ℝ => w (z - (y₁, y₂))) := hw.continuous.comp hsub_c
      have hw'c : Continuous (fun y₁ : ℝ => fderiv ℝ w (z - (y₁, y₂)) (1, 0)) :=
        ((hw.continuous_fderiv (by simp)).comp hsub_c).clm_apply continuous_const
      have hω'c : Continuous (fun y₁ : ℝ => fderiv ℝ weightOmega (z - (y₁, y₂)) (1, 0)) :=
        ((weightOmega_contDiff.continuous_fderiv (by simp)).comp hsub_c).clm_apply continuous_const
      exact (hG'c.mul hωc |>.mul hwc).sub (hGc.mul ((hωc.mul hw'c).add (hwc.mul hω'c)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y₁ _ => hH_der y₁)
      (hcont.intervalIntegrable (-d) d)
    have hHd : H d = 0 := by
      dsimp only [H]; rw [hG_bdry (d, y₂) (Or.inl (abs_of_pos hd)), zero_mul, zero_mul]
    have hHnd : H (-d) = 0 := by
      dsimp only [H]; rw [hG_bdry (-d, y₂) (Or.inl (by rw [abs_neg, abs_of_pos hd])), zero_mul, zero_mul]
    rw [hHd, hHnd, sub_zero] at hftc
    have hsub_eq : ∫ y₁ in (-d)..d, (F2 (y₁, y₂) - F1 (y₁, y₂)) =
        (∫ y₁ in (-d)..d, F2 (y₁, y₂)) - ∫ y₁ in (-d)..d, F1 (y₁, y₂) := by
      have hF1_c : Continuous (fun y₁ => F1 (y₁, y₂)) := by
        have hGc : Continuous (fun y₁ : ℝ => Gcut ϱ d (y₁, y₂)) :=
          continuous_iff_continuousAt.mpr fun y₁ =>
            (contDiffAt_Gcut ϱ d (fun h0 => hy₂ (congrArg Prod.snd h0))).continuousAt.comp
              (continuous_id.prodMk continuous_const).continuousAt
        have hsub_c : Continuous (fun y₁ : ℝ => z - (y₁, y₂)) :=
          continuous_const.sub (continuous_id.prodMk continuous_const)
        exact hGc.mul ((((weightOmega_contDiff.continuous.comp hsub_c).sub continuous_const).mul
          (((hw.continuous_fderiv (by simp)).comp hsub_c).clm_apply continuous_const)).add
          ((hw.continuous.comp hsub_c).mul
            (((weightOmega_contDiff.continuous_fderiv (by simp)).comp hsub_c).clm_apply continuous_const)))
      have hF2_c : Continuous (fun y₁ => F2 (y₁, y₂)) := by
        have hG'c : Continuous (fun y₁ : ℝ => fderiv ℝ (Gcut ϱ d) (y₁, y₂) (1, 0)) :=
          continuous_iff_continuousAt.mpr fun y₁ =>
            (((contDiffAt_Gcut ϱ d (fun h0 => hy₂ (congrArg Prod.snd h0))).continuousAt_fderiv (by simp)).comp
              (continuous_id.prodMk continuous_const).continuousAt).clm_apply continuousAt_const
        have hsub_c : Continuous (fun y₁ : ℝ => z - (y₁, y₂)) :=
          continuous_const.sub (continuous_id.prodMk continuous_const)
        exact (hG'c.mul ((weightOmega_contDiff.continuous.comp hsub_c).sub continuous_const)).mul
          (hw.continuous.comp hsub_c)
      exact intervalIntegral.integral_sub (hF2_c.intervalIntegrable (-d) d) (hF1_c.intervalIntegrable (-d) d)
    linarith
  -- Second component (coordinate 1 of `Kd`, derivative along `(0, 1)`): Fubini over `y₁` then 1D FTC in `y₂`.
  have h1 : ∫ y in B, Gcut ϱ d y *
        ((weightOmega (z - y) - weightOmega z) * fderiv ℝ w (z - y) (0, 1) +
          w (z - y) * fderiv ℝ weightOmega (z - y) (0, 1)) =
      ∫ y in B, fderiv ℝ (Gcut ϱ d) y (0, 1) * (weightOmega (z - y) - weightOmega z) * w (z - y) := by
    let F1 : ℝ × ℝ → ℝ := fun y =>
      Gcut ϱ d y * ((weightOmega (z - y) - weightOmega z) * fderiv ℝ w (z - y) (0, 1) +
        w (z - y) * fderiv ℝ weightOmega (z - y) (0, 1))
    let F2 : ℝ × ℝ → ℝ := fun y =>
      fderiv ℝ (Gcut ϱ d) y (0, 1) * (weightOmega (z - y) - weightOmega z) * w (z - y)
    have hF1 : IntegrableOn F1 B := hInt_lhs (0, 1)
    have hF2 : IntegrableOn F2 B := hInt_comm (0, 1) (by simp [Prod.norm_def])
    have hsw : ∀ (F : ℝ × ℝ → ℝ), IntegrableOn F B →
        ∫ y in B, F y = ∫ y₁ in Icc (-d) d, ∫ y₂ in Icc (-d) d, F (y₁, y₂) := fun F hF => by
      have hF' : Integrable F ((volume.restrict (Icc (-d) d)).prod (volume.restrict (Icc (-d) d))) := by
        simpa [B, IntegrableOn, Measure.volume_eq_prod, Measure.prod_restrict] using hF
      rw [show B = Icc (-d) d ×ˢ Icc (-d) d from rfl, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact integral_prod F hF'
    rw [hsw F1 hF1, hsw F2 hF2]
    refine setIntegral_congr_ae measurableSet_Icc ?_
    have hne0 : ∀ᵐ y₁ : ℝ ∂volume, y₁ ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [hne0] with y₁ hy₁ _
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -d ≤ d),
      ← intervalIntegral.integral_of_le (by linarith : -d ≤ d)]
    let H : ℝ → ℝ := fun y₂ =>
      Gcut ϱ d (y₁, y₂) * (weightOmega (z - (y₁, y₂)) - weightOmega z) * w (z - (y₁, y₂))
    have hH_der : ∀ y₂ : ℝ, HasDerivAt H (F2 (y₁, y₂) - F1 (y₁, y₂)) y₂ := fun y₂ => by
      have hne : ((y₁, y₂) : ℝ × ℝ) ≠ 0 := fun h0 => hy₁ (congrArg Prod.fst h0)
      have hline : HasDerivAt (fun x : ℝ => (y₁, x)) ((0 : ℝ), (1 : ℝ)) y₂ :=
        (hasDerivAt_const y₂ y₁).prodMk (hasDerivAt_id y₂)
      have hsub : HasDerivAt (fun x : ℝ => z - (y₁, x)) (-((0 : ℝ), (1 : ℝ))) y₂ := by
        convert (hasDerivAt_const y₂ z).sub hline using 1; simp
      have hdG : HasDerivAt (fun x => Gcut ϱ d (y₁, x)) (fderiv ℝ (Gcut ϱ d) (y₁, y₂) (0, 1)) y₂ := by
        simpa [Function.comp_def] using
          ((contDiffAt_Gcut ϱ d hne).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y₂ hline
      have hdω : HasDerivAt (fun x => weightOmega (z - (y₁, x)) - weightOmega z)
          (-(fderiv ℝ weightOmega (z - (y₁, y₂)) (0, 1))) y₂ := by
        have h := ((weightOmega_contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y₂ hsub).sub_const (weightOmega z)
        rw [map_neg] at h
        exact h
      have hdw : HasDerivAt (fun x => w (z - (y₁, x))) (-(fderiv ℝ w (z - (y₁, y₂)) (0, 1))) y₂ := by
        have h := (hw.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y₂ hsub
        rw [map_neg] at h
        exact h
      have hmul := (hdG.mul hdω).mul hdw
      convert hmul using 1
      dsimp only [F1, F2, Pi.mul_apply]; ring
    have hF1_c : Continuous (fun y₂ => F1 (y₁, y₂)) := by
      have hGc : Continuous (fun y₂ : ℝ => Gcut ϱ d (y₁, y₂)) :=
        continuous_iff_continuousAt.mpr fun y₂ =>
          (contDiffAt_Gcut ϱ d (fun h0 => hy₁ (congrArg Prod.fst h0))).continuousAt.comp
            (continuous_const.prodMk continuous_id).continuousAt
      have hsub_c : Continuous (fun y₂ : ℝ => z - (y₁, y₂)) :=
        continuous_const.sub (continuous_const.prodMk continuous_id)
      exact hGc.mul ((((weightOmega_contDiff.continuous.comp hsub_c).sub continuous_const).mul
        (((hw.continuous_fderiv (by simp)).comp hsub_c).clm_apply continuous_const)).add
        ((hw.continuous.comp hsub_c).mul
          (((weightOmega_contDiff.continuous_fderiv (by simp)).comp hsub_c).clm_apply continuous_const)))
    have hF2_c : Continuous (fun y₂ => F2 (y₁, y₂)) := by
      have hG'c : Continuous (fun y₂ : ℝ => fderiv ℝ (Gcut ϱ d) (y₁, y₂) (0, 1)) :=
        continuous_iff_continuousAt.mpr fun y₂ =>
          (((contDiffAt_Gcut ϱ d (fun h0 => hy₁ (congrArg Prod.fst h0))).continuousAt_fderiv (by simp)).comp
            (continuous_const.prodMk continuous_id).continuousAt).clm_apply continuousAt_const
      have hsub_c : Continuous (fun y₂ : ℝ => z - (y₁, y₂)) :=
        continuous_const.sub (continuous_const.prodMk continuous_id)
      exact (hG'c.mul ((weightOmega_contDiff.continuous.comp hsub_c).sub continuous_const)).mul
        (hw.continuous.comp hsub_c)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y₂ _ => hH_der y₂)
      ((hF2_c.sub hF1_c).intervalIntegrable (-d) d)
    have hHd : H d = 0 := by
      dsimp only [H]; rw [hG_bdry (y₁, d) (Or.inr (abs_of_pos hd)), zero_mul, zero_mul]
    have hHnd : H (-d) = 0 := by
      dsimp only [H]; rw [hG_bdry (y₁, -d) (Or.inr (by rw [abs_neg, abs_of_pos hd])), zero_mul, zero_mul]
    rw [hHd, hHnd, sub_zero] at hftc
    have hsub_eq := intervalIntegral.integral_sub (hF2_c.intervalIntegrable (μ := volume) (-d) d)
      (hF1_c.intervalIntegrable (μ := volume) (-d) d)
    linarith
  -- Assemble both coordinates from `Kd_apply_of_c1`.
  have hint_w : ∀ v : ℝ × ℝ, Integrable (fun y : ℝ × ℝ => Gcut ϱ d y * fderiv ℝ w (z - y) v) := fun v =>
    hInt_G_cont _ (((hw.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).clm_apply continuous_const)
  have hint_ωw : ∀ v : ℝ × ℝ,
      Integrable (fun y : ℝ × ℝ => Gcut ϱ d y * fderiv ℝ (fun p => weightOmega p * w p) (z - y) v) := fun v =>
    hInt_G_cont _ (((hωw_cd.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).clm_apply continuous_const)
  have hcombine : ∀ v : ℝ × ℝ,
      (∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ (fun p => weightOmega p * w p) (z - y) v) -
        weightOmega z * (∫ y : ℝ × ℝ, Gcut ϱ d y * fderiv ℝ w (z - y) v) =
      ∫ y in B, Gcut ϱ d y *
        ((weightOmega (z - y) - weightOmega z) * fderiv ℝ w (z - y) v +
          w (z - y) * fderiv ℝ weightOmega (z - y) v) := fun v => by
    rw [← integral_const_mul, ← integral_sub (hint_ωw v) ((hint_w v).const_mul (weightOmega z))]
    have hpt : (fun y : ℝ × ℝ =>
        Gcut ϱ d y * fderiv ℝ (fun p => weightOmega p * w p) (z - y) v -
          weightOmega z * (Gcut ϱ d y * fderiv ℝ w (z - y) v)) =
        fun y => Gcut ϱ d y *
          ((weightOmega (z - y) - weightOmega z) * fderiv ℝ w (z - y) v +
            w (z - y) * fderiv ℝ weightOmega (z - y) v) := by
      funext y
      have h := hprod_fd (z - y) v
      have h1 : Gcut ϱ d y * fderiv ℝ (fun p => weightOmega p * w p) (z - y) v -
          weightOmega z * (Gcut ϱ d y * fderiv ℝ w (z - y) v) =
          Gcut ϱ d y * (fderiv ℝ (fun p => weightOmega p * w p) (z - y) v -
            weightOmega z * fderiv ℝ w (z - y) v) := by ring
      rw [h1, h]
    rw [hpt, hToBox]
  rw [Kd_apply_of_c1 ϱ hd hωw_cd z, Kd_apply_of_c1 ϱ hd hw z]
  constructor
  · exact (hcombine (1, 0)).trans h2
  · have := (hcombine (0, 1)).trans h1
    linarith

/-- Young `L¹ * L² → L²` convolution bound (nonnegative kernel supported on a box). -/
lemma young_L1_L2_box {d : ℝ} (_hd : 0 < d) {K : ℝ × ℝ → ℝ}
    (hK_nn : ∀ y, 0 ≤ K y) (hK_int : IntegrableOn K (Icc (-d) d ×ˢ Icc (-d) d))
    {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g) (hg_L2 : Integrable (fun p : ℝ × ℝ => g p ^ 2)) :
    ∀ R > 0,
      ∫ z in Icc (-R) R ×ˢ Icc (-R) R, (∫ y in Icc (-d) d ×ˢ Icc (-d) d, K y * |g (z - y)|) ^ 2 ≤
        (∫ y in Icc (-d) d ×ˢ Icc (-d) d, K y) ^ 2 * ∫ p : ℝ × ℝ, g p ^ 2 := by
  intro R _
  let B : Set (ℝ × ℝ) := Icc (-d) d ×ˢ Icc (-d) d
  let Q : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  have hB_meas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hQ_meas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hB_comp : IsCompact B := isCompact_Icc.prod isCompact_Icc
  let IK : ℝ := ∫ y in B, K y
  have hIK_nn : 0 ≤ IK := setIntegral_nonneg hB_meas fun y _ => hK_nn y
  -- Pointwise Cauchy–Schwarz: `(∫_B K y * |g(z-y)|)² ≤ IK * ∫_B K y * g(z-y)²`.
  have hcs : ∀ z : ℝ × ℝ,
      (∫ y in B, K y * |g (z - y)|) ^ 2 ≤ IK * ∫ y in B, K y * g (z - y) ^ 2 := by
    intro z
    obtain ⟨Mg, hMg⟩ := hB_comp.exists_bound_of_continuousOn
      (hg_cont.comp (continuous_const.sub continuous_id)).continuousOn
    have h1_int : IntegrableOn (fun y => K y * |g (z - y)|) B := by
      refine (hK_int.const_mul (max Mg 0)).mono'
        (hK_int.aestronglyMeasurable.mul
          (hg_cont.comp (continuous_const.sub continuous_id)).abs.aestronglyMeasurable) ?_
      refine (ae_restrict_mem hB_meas).mono fun y hy => ?_
      rw [norm_mul, Real.norm_of_nonneg (hK_nn y), Real.norm_of_nonneg (abs_nonneg _)]
      have : |g (z - y)| ≤ max Mg 0 := by
        have := hMg y hy; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
      calc K y * |g (z - y)| ≤ K y * max Mg 0 := mul_le_mul_of_nonneg_left this (hK_nn y)
        _ = max Mg 0 * K y := mul_comm _ _
    have h2_int : IntegrableOn (fun y => K y * g (z - y) ^ 2) B := by
      refine (hK_int.const_mul ((max Mg 0) ^ 2)).mono'
        (hK_int.aestronglyMeasurable.mul
          ((hg_cont.comp (continuous_const.sub continuous_id)).pow 2).aestronglyMeasurable) ?_
      refine (ae_restrict_mem hB_meas).mono fun y hy => ?_
      rw [norm_mul, Real.norm_of_nonneg (hK_nn y), Real.norm_of_nonneg (sq_nonneg _)]
      have hsq : g (z - y) ^ 2 ≤ (max Mg 0) ^ 2 := by
        rw [← sq_abs]
        have := hMg y hy; rw [Real.norm_eq_abs] at this
        exact pow_le_pow_left₀ (abs_nonneg _) (this.trans (le_max_left _ _)) 2
      calc K y * g (z - y) ^ 2 ≤ K y * (max Mg 0) ^ 2 := mul_le_mul_of_nonneg_left hsq (hK_nn y)
        _ = (max Mg 0) ^ 2 * K y := mul_comm _ _
    -- Quadratic discriminant trick: `∀ t : ℝ, 0 ≤ ∫_B K y * (t - |g(z-y)|)² = IK * t² - 2 A t + C`.
    let A : ℝ := ∫ y in B, K y * |g (z - y)|
    let C : ℝ := ∫ y in B, K y * g (z - y) ^ 2
    have hquad : ∀ t : ℝ, 0 ≤ IK * t ^ 2 - 2 * A * t + C := fun t => by
      have hnn : 0 ≤ ∫ y in B, K y * (t - |g (z - y)|) ^ 2 :=
        setIntegral_nonneg hB_meas fun y _ => mul_nonneg (hK_nn y) (sq_nonneg _)
      have hexp : ∀ y, K y * (t - |g (z - y)|) ^ 2 =
          (t ^ 2 * K y - (2 * t) * (K y * |g (z - y)|)) + K y * g (z - y) ^ 2 := fun y => by
        rw [sub_sq, sq_abs]; ring
      simp_rw [hexp] at hnn
      have hi1 : IntegrableOn (fun y => t ^ 2 * K y) B := hK_int.const_mul (t ^ 2)
      have hi2 : IntegrableOn (fun y => (2 * t) * (K y * |g (z - y)|)) B := h1_int.const_mul (2 * t)
      have hadd := integral_add (hi1.sub hi2) h2_int
      have hsub := integral_sub hi1 hi2
      rw [integral_const_mul, integral_const_mul] at hsub
      change (∫ y in B, (t ^ 2 * K y - (2 * t) * (K y * |g (z - y)|)) + K y * g (z - y) ^ 2) =
          (∫ y in B, (t ^ 2 * K y - (2 * t) * (K y * |g (z - y)|))) + ∫ y in B, K y * g (z - y) ^ 2 at hadd
      change (∫ y in B, (t ^ 2 * K y - (2 * t) * (K y * |g (z - y)|))) =
          t ^ 2 * (∫ y in B, K y) - (2 * t) * (∫ y in B, K y * |g (z - y)|) at hsub
      dsimp only [IK, A, C]
      linarith
    change A ^ 2 ≤ IK * C
    by_cases hIK0 : IK = 0
    · have hA0 : A = 0 := by
        by_contra hAne
        have := hquad ((C + 1) / (2 * A))
        rw [hIK0, zero_mul, zero_sub] at this
        have hmul : 2 * A * ((C + 1) / (2 * A)) = C + 1 := by field_simp [hAne]
        linarith
      rw [hIK0, hA0]; norm_num
    · have hIK_pos : 0 < IK := lt_of_le_of_ne hIK_nn (Ne.symm hIK0)
      have := hquad (A / IK)
      have hsimp : IK * (A / IK) ^ 2 - 2 * A * (A / IK) + C = C - A ^ 2 / IK := by
        field_simp [hIK_pos.ne']; ring
      rw [hsimp] at this
      have : A ^ 2 / IK ≤ C := by linarith
      exact (div_le_iff₀ hIK_pos).mp this |>.trans_eq (mul_comm C IK)
  -- Integrate `∫_B K y * g(z - y)²` over `z ∈ Q` and swap by Fubini!
  have hprod_int : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => K p.2 * g (p.1 - p.2) ^ 2)
      ((volume.restrict Q).prod (volume.restrict B)) := by
    have hQ_comp : IsCompact Q := isCompact_Icc.prod isCompact_Icc
    obtain ⟨Mg, hMg⟩ := (hQ_comp.prod hB_comp).exists_bound_of_continuousOn
      ((hg_cont.comp (continuous_fst.sub continuous_snd)).pow 2).continuousOn
    have hK_prod : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (max Mg 0) * K p.2)
        ((volume.restrict Q).prod (volume.restrict B)) := by
      have h1 : Integrable (fun _ : ℝ × ℝ => max Mg 0) (volume.restrict Q) :=
        integrableOn_const hQ_comp.measure_lt_top.ne
      exact h1.mul_prod hK_int
    refine hK_prod.mono'
      ((hK_int.aestronglyMeasurable.comp_snd).mul
        ((hg_cont.comp (continuous_fst.sub continuous_snd)).pow 2).aestronglyMeasurable) ?_
    rw [Measure.prod_restrict]
    refine (ae_restrict_mem (hQ_meas.prod hB_meas)).mono fun p hp => ?_
    rw [norm_mul, Real.norm_of_nonneg (hK_nn p.2), Real.norm_of_nonneg (sq_nonneg _)]
    have hbd : g (p.1 - p.2) ^ 2 ≤ max Mg 0 := by
      have h1 : ‖g (p.1 - p.2) ^ 2‖ ≤ Mg := hMg p hp
      rw [Real.norm_of_nonneg (sq_nonneg _)] at h1; exact h1.trans (le_max_left _ _)
    calc K p.2 * g (p.1 - p.2) ^ 2 ≤ K p.2 * max Mg 0 := mul_le_mul_of_nonneg_left hbd (hK_nn p.2)
      _ = max Mg 0 * K p.2 := mul_comm _ _
  have hswap : ∫ z in Q, ∫ y in B, K y * g (z - y) ^ 2 =
      ∫ y in B, K y * ∫ z in Q, g (z - y) ^ 2 := by
    have h1 := integral_integral_swap (f := fun z y => K y * g (z - y) ^ 2) hprod_int
    rw [h1]
    refine setIntegral_congr_fun hB_meas fun y _ => ?_
    rw [integral_const_mul]
  have hinner : ∀ y : ℝ × ℝ, ∫ z in Q, g (z - y) ^ 2 ≤ ∫ p : ℝ × ℝ, g p ^ 2 := fun y => by
    have hshift : Integrable (fun z : ℝ × ℝ => g (z - y) ^ 2) :=
      hg_L2.comp_sub_right y
    calc ∫ z in Q, g (z - y) ^ 2 ≤ ∫ z : ℝ × ℝ, g (z - y) ^ 2 :=
          setIntegral_le_integral hshift (Eventually.of_forall fun _ => sq_nonneg _)
      _ = ∫ p : ℝ × ℝ, g p ^ 2 := MeasureTheory.integral_sub_right_eq_self (fun p => g p ^ 2) y
  have hF_int : IntegrableOn (fun z => ∫ y in B, K y * g (z - y) ^ 2) Q :=
    hprod_int.integral_prod_left
  have hL_int : IntegrableOn (fun z => (∫ y in B, K y * |g (z - y)|) ^ 2) Q := by
    have hmeas : AEStronglyMeasurable (fun z => (∫ y in B, K y * |g (z - y)|) ^ 2)
        (volume.restrict Q) := by
      have hQ_comp : IsCompact Q := isCompact_Icc.prod isCompact_Icc
      obtain ⟨Mg, hMg⟩ := (hQ_comp.prod hB_comp).exists_bound_of_continuousOn
        (hg_cont.comp (continuous_fst.sub continuous_snd)).continuousOn
      have hp1 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => K p.2 * |g (p.1 - p.2)|)
          ((volume.restrict Q).prod (volume.restrict B)) := by
        have hK_prod : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (max Mg 0) * K p.2)
            ((volume.restrict Q).prod (volume.restrict B)) :=
          (integrableOn_const hQ_comp.measure_lt_top.ne).mul_prod hK_int
        refine hK_prod.mono'
          ((hK_int.aestronglyMeasurable.comp_snd).mul
            (hg_cont.comp (continuous_fst.sub continuous_snd)).abs.aestronglyMeasurable) ?_
        rw [Measure.prod_restrict]
        refine (ae_restrict_mem (hQ_meas.prod hB_meas)).mono fun p hp => ?_
        rw [norm_mul, Real.norm_of_nonneg (hK_nn p.2), Real.norm_of_nonneg (abs_nonneg _)]
        have hbd : |g (p.1 - p.2)| ≤ max Mg 0 := by
          have h1 : ‖g (p.1 - p.2)‖ ≤ Mg := hMg p hp
          rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left _ _)
        calc K p.2 * |g (p.1 - p.2)| ≤ K p.2 * max Mg 0 := mul_le_mul_of_nonneg_left hbd (hK_nn p.2)
          _ = max Mg 0 * K p.2 := mul_comm _ _
      exact (hp1.integral_prod_left.aestronglyMeasurable).pow 2
    refine (hF_int.const_mul IK).mono' hmeas (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hcs z
  calc ∫ z in Q, (∫ y in B, K y * |g (z - y)|) ^ 2
      ≤ ∫ z in Q, IK * ∫ y in B, K y * g (z - y) ^ 2 :=
        setIntegral_mono_on hL_int (hF_int.const_mul IK) hQ_meas fun z _ => hcs z
    _ = IK * ∫ z in Q, ∫ y in B, K y * g (z - y) ^ 2 := integral_const_mul _ _
    _ = IK * ∫ y in B, K y * ∫ z in Q, g (z - y) ^ 2 := by rw [hswap]
    _ ≤ IK * ∫ y in B, K y * ∫ p : ℝ × ℝ, g p ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hIK_nn
        refine setIntegral_mono_on ?_ (hK_int.mul_const _) hB_meas fun y _ =>
          mul_le_mul_of_nonneg_left (hinner y) (hK_nn y)
        have h2 := hprod_int.integral_prod_right
        refine h2.congr (Eventually.of_forall fun y => ?_)
        change ∫ x in Q, K y * g (x - y) ^ 2 = K y * ∫ x in Q, g (x - y) ^ 2
        rw [integral_const_mul]
    _ = IK ^ 2 * ∫ p : ℝ × ℝ, g p ^ 2 := by
        rw [integral_mul_const]; ring

/-- Uniform-on-boxes weighted `L²(ψ)` bound for `Kd ϱ d` (for fixed `d > 0`). -/
lemma Kd_weighted_L2_local_le (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) :
    ∃ C_w : ℝ, 0 ≤ C_w ∧ ∀ {R : ℝ}, 0 < R →
      ∀ {w : ℝ × ℝ → ℝ}, ContDiff ℝ 1 w → Integrable (fun p => weightPsi p * w p ^ 2) →
        IntegrableOn (fun p => weightPsi p * ‖Kd ϱ d w p‖ ^ 2) (Icc (-R) R ×ˢ Icc (-R) R) ∧
        ∫ p in Icc (-R) R ×ˢ Icc (-R) R, weightPsi p * ‖Kd ϱ d w p‖ ^ 2 ≤
          C_w * ∫ p : ℝ × ℝ, weightPsi p * w p ^ 2 := by
  obtain ⟨C_CZ, hC_CZ_nn, hCZ⟩ := Kd_L2_local_le ϱ
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := norm_iteratedFDeriv_Gcut_le ϱ 1
  let B : Set (ℝ × ℝ) := Icc (-d) d ×ˢ Icc (-d) d
  have hB_meas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  let C_ker : ℝ := K₁ * (2 * (1 + d) * (3 + 4 * d ^ 2))
  let K : ℝ × ℝ → ℝ := fun y => C_ker * ‖y‖⁻¹
  have hK_nn : ∀ y, 0 ≤ K y := fun y => mul_nonneg (by positivity) (inv_nonneg.mpr (norm_nonneg y))
  have hK_int : IntegrableOn K B := (integrableOn_inv_norm_box hd).const_mul C_ker
  let IK : ℝ := ∫ y in B, K y
  let C_w : ℝ := 2 * C_CZ + 2 * IK ^ 2
  refine ⟨C_w, by dsimp only [C_w]; positivity, fun {R} hR {w} hw hw_int => ?_⟩
  let Q : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  have hQ_meas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hQ_comp : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  let g : ℝ × ℝ → ℝ := fun p => weightOmega p * w p
  have hg_cd : ContDiff ℝ 1 g := (weightOmega_contDiff.of_le (by simp)).mul hw
  have hg_L2_eq : (fun p => g p ^ 2) = fun p => weightPsi p * w p ^ 2 := by
    funext p; dsimp only [g, weightPsi]; ring
  have hg_L2 : Integrable (fun p => g p ^ 2) := by rwa [hg_L2_eq]
  obtain ⟨hKd_g_int, hKd_g_le⟩ := hCZ hd hR hg_cd hg_L2
  have hcomm_bd : ∀ z : ℝ × ℝ,
      ‖Kd ϱ d g z - weightOmega z • Kd ϱ d w z‖ ≤ ∫ y in B, K y * |g (z - y)| := by
    intro z
    obtain ⟨hc2, hc1⟩ := Kd_comm_weightOmega_apply ϱ hd hw z
    have hcoord_le : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 →
        |∫ y in B, fderiv ℝ (Gcut ϱ d) y v * (weightOmega (z - y) - weightOmega z) * w (z - y)| ≤
          ∫ y in B, K y * |g (z - y)| := by
      intro v hv
      have hB_comp : IsCompact B := isCompact_Icc.prod isCompact_Icc
      obtain ⟨Mg, hMg⟩ := hB_comp.exists_bound_of_continuousOn
        (hg_cd.continuous.comp (continuous_const.sub continuous_id)).continuousOn
      have hRHS_int : IntegrableOn (fun y => K y * |g (z - y)|) B := by
        refine (hK_int.const_mul (max Mg 0)).mono'
          (hK_int.aestronglyMeasurable.mul
            (hg_cd.continuous.comp (continuous_const.sub continuous_id)).abs.aestronglyMeasurable) ?_
        refine (ae_restrict_mem hB_meas).mono fun y hy => ?_
        rw [norm_mul, Real.norm_of_nonneg (hK_nn y), Real.norm_of_nonneg (abs_nonneg _)]
        have : |g (z - y)| ≤ max Mg 0 := by
          have := hMg y hy; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
        calc K y * |g (z - y)| ≤ K y * max Mg 0 := mul_le_mul_of_nonneg_left this (hK_nn y)
          _ = max Mg 0 * K y := mul_comm _ _
      have hpt : ∀ y ∈ B,
          |fderiv ℝ (Gcut ϱ d) y v * (weightOmega (z - y) - weightOmega z) * w (z - y)| ≤
            K y * |g (z - y)| := fun y hy => by
        by_cases hy0 : y = 0
        · rw [hy0, sub_zero, sub_self, mul_zero, zero_mul, abs_zero]
          exact mul_nonneg (hK_nn 0) (abs_nonneg _)
        · have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
          have hy_norm : ‖y‖ ≤ d := by
            rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
            exact max_le (abs_le.mpr hy.1) (abs_le.mpr hy.2)
          have h1 : |fderiv ℝ (Gcut ϱ d) y v| ≤ K₁ / ‖y‖ ^ 2 := by
            have hG' : ‖fderiv ℝ (Gcut ϱ d) y‖ ≤ K₁ / ‖y‖ ^ 2 := by
              rw [← norm_iteratedFDeriv_one]; exact hK₁ hd y hy0
            exact ((fderiv ℝ (Gcut ϱ d) y).le_opNorm v).trans
              ((mul_le_mul_of_nonneg_right hG' (norm_nonneg v)).trans
                (mul_le_of_le_one_right (by positivity) hv))
          have h2 := abs_weightOmega_sub_le hd.le hy_norm (z := z)
          rw [abs_mul, abs_mul]
          calc |fderiv ℝ (Gcut ϱ d) y v| * |weightOmega (z - y) - weightOmega z| * |w (z - y)|
              ≤ (K₁ / ‖y‖ ^ 2) * (2 * (1 + d) * (3 + 4 * d ^ 2) * ‖y‖ * weightOmega (z - y)) * |w (z - y)| := by
                gcongr
            _ = C_ker * ‖y‖⁻¹ * (weightOmega (z - y) * |w (z - y)|) := by
                dsimp only [C_ker]; field_simp [hny.ne']
            _ = K y * |g (z - y)| := by
                dsimp only [K, g]; rw [abs_mul, abs_of_pos (weightOmega_pos _)]
      have hLHS_int : IntegrableOn (fun y =>
          fderiv ℝ (Gcut ϱ d) y v * (weightOmega (z - y) - weightOmega z) * w (z - y)) B := by
        have hmeas : AEStronglyMeasurable (fun y =>
            fderiv ℝ (Gcut ϱ d) y v * (weightOmega (z - y) - weightOmega z) * w (z - y))
            (volume.restrict B) := by
          have hm1 : Measurable (fun y : ℝ × ℝ => fderiv ℝ (Gcut ϱ d) y v) :=
            (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_fderiv ℝ (Gcut ϱ d))
          have hm2 : Continuous (fun y : ℝ × ℝ => weightOmega (z - y) - weightOmega z) :=
            (weightOmega_contDiff.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const
          have hm3 : Continuous (fun y : ℝ × ℝ => w (z - y)) :=
            hw.continuous.comp (continuous_const.sub continuous_id)
          exact ((hm1.mul hm2.measurable).mul hm3.measurable).aestronglyMeasurable
        exact hRHS_int.mono' hmeas ((ae_restrict_mem hB_meas).mono fun y hy => by
          rw [Real.norm_eq_abs]; exact hpt y hy)
      exact abs_integral_le_integral_abs.trans (setIntegral_mono_on hLHS_int.abs hRHS_int hB_meas hpt)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [hc1, hc2, abs_neg]
    exact max_le (hcoord_le (0, 1) (by simp [Prod.norm_def])) (hcoord_le (1, 0) (by simp [Prod.norm_def]))
  have hpt_sq : ∀ z : ℝ × ℝ,
      weightPsi z * ‖Kd ϱ d w z‖ ^ 2 ≤
        2 * ‖Kd ϱ d g z‖ ^ 2 + 2 * (∫ y in B, K y * |g (z - y)|) ^ 2 := fun z => by
    have h1 : weightPsi z * ‖Kd ϱ d w z‖ ^ 2 = ‖weightOmega z • Kd ϱ d w z‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (weightOmega_pos z).le, mul_pow]; rfl
    rw [h1]
    have htri : ‖weightOmega z • Kd ϱ d w z‖ ≤
        ‖Kd ϱ d g z‖ + ‖Kd ϱ d g z - weightOmega z • Kd ϱ d w z‖ := by
      have : weightOmega z • Kd ϱ d w z = Kd ϱ d g z - (Kd ϱ d g z - weightOmega z • Kd ϱ d w z) := by abel
      conv_lhs => rw [this]
      exact norm_sub_le _ _
    have h2 : ‖weightOmega z • Kd ϱ d w z‖ ≤ ‖Kd ϱ d g z‖ + ∫ y in B, K y * |g (z - y)| :=
      htri.trans (add_le_add le_rfl (hcomm_bd z))
    have h3 : ‖weightOmega z • Kd ϱ d w z‖ ^ 2 ≤ (‖Kd ϱ d g z‖ + ∫ y in B, K y * |g (z - y)|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (‖Kd ϱ d g z‖ - ∫ y in B, K y * |g (z - y)|)]
  have hYoung := young_L1_L2_box hd hK_nn hK_int hg_cd.continuous hg_L2 R hR
  -- Integrability of `z ↦ (∫_B K y * |g(z-y)|)²` on `Q` (bounded by constant on compact `Q`).
  have hConv_int : IntegrableOn (fun z => (∫ y in B, K y * |g (z - y)|) ^ 2) Q := by
    have hB_comp : IsCompact B := isCompact_Icc.prod isCompact_Icc
    obtain ⟨Mg, hMg⟩ := (hQ_comp.prod hB_comp).exists_bound_of_continuousOn
      (hg_cd.continuous.comp (continuous_fst.sub continuous_snd)).continuousOn
    have hp1 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => K p.2 * |g (p.1 - p.2)|)
        ((volume.restrict Q).prod (volume.restrict B)) := by
      have hK_prod : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (max Mg 0) * K p.2)
          ((volume.restrict Q).prod (volume.restrict B)) :=
        (integrableOn_const hQ_comp.measure_lt_top.ne).mul_prod hK_int
      refine hK_prod.mono'
        ((hK_int.aestronglyMeasurable.comp_snd).mul
          (hg_cd.continuous.comp (continuous_fst.sub continuous_snd)).abs.aestronglyMeasurable) ?_
      rw [Measure.prod_restrict]
      refine (ae_restrict_mem (hQ_meas.prod hB_meas)).mono fun p hp => ?_
      rw [norm_mul, Real.norm_of_nonneg (hK_nn p.2), Real.norm_of_nonneg (abs_nonneg _)]
      have hbd : |g (p.1 - p.2)| ≤ max Mg 0 := by
        have h1 : ‖g (p.1 - p.2)‖ ≤ Mg := hMg p hp
        rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left _ _)
      calc K p.2 * |g (p.1 - p.2)| ≤ K p.2 * max Mg 0 := mul_le_mul_of_nonneg_left hbd (hK_nn p.2)
        _ = max Mg 0 * K p.2 := mul_comm _ _
    have hmeas := (hp1.integral_prod_left.aestronglyMeasurable).pow 2
    refine (integrableOn_const (C := (max Mg 0 * IK) ^ 2) hQ_comp.measure_lt_top.ne).mono' hmeas ?_
    refine (ae_restrict_mem hQ_meas).mono fun z hz => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : ∫ y in B, K y * |g (z - y)| ≤ max Mg 0 * IK := by
      have h1 : ∫ y in B, K y * |g (z - y)| ≤ ∫ y in B, max Mg 0 * K y := by
        refine setIntegral_mono_on ?_ (hK_int.const_mul _) hB_meas fun y hy => ?_
        · refine (hK_int.const_mul (max Mg 0)).mono'
            (hK_int.aestronglyMeasurable.mul
              (hg_cd.continuous.comp (continuous_const.sub continuous_id)).abs.aestronglyMeasurable) ?_
          refine (ae_restrict_mem hB_meas).mono fun y hy => ?_
          rw [norm_mul, Real.norm_of_nonneg (hK_nn y), Real.norm_of_nonneg (abs_nonneg _)]
          have hbd : |g (z - y)| ≤ max Mg 0 := by
            have h1 : ‖g (z - y)‖ ≤ Mg := hMg (z, y) ⟨hz, hy⟩
            rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left _ _)
          calc K y * |g (z - y)| ≤ K y * max Mg 0 := mul_le_mul_of_nonneg_left hbd (hK_nn y)
            _ = max Mg 0 * K y := mul_comm _ _
        · have hbd : |g (z - y)| ≤ max Mg 0 := by
            have h1 : ‖g (z - y)‖ ≤ Mg := hMg (z, y) ⟨hz, hy⟩
            rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left _ _)
          calc K y * |g (z - y)| ≤ K y * max Mg 0 := mul_le_mul_of_nonneg_left hbd (hK_nn y)
            _ = max Mg 0 * K y := mul_comm _ _
      exact h1.trans_eq (integral_const_mul _ _)
    exact pow_le_pow_left₀ (setIntegral_nonneg hB_meas fun y _ => mul_nonneg (hK_nn y) (abs_nonneg _)) hle 2
  have hKd_w_meas : AEStronglyMeasurable (fun p => weightPsi p * ‖Kd ϱ d w p‖ ^ 2) (volume.restrict Q) := by
    have hKdw_meas : Measurable (Kd ϱ d w) := by
      unfold Kd
      exact (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.measurable.comp
        (measurable_fderiv ℝ (nearPotential ϱ d w))).neg).prodMk
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.measurable.comp
          (measurable_fderiv ℝ (nearPotential ϱ d w)))
    exact (weightPsi_contDiff.continuous.measurable.mul (hKdw_meas.norm.pow_const 2)).aestronglyMeasurable
  have hIntOn : IntegrableOn (fun p => weightPsi p * ‖Kd ϱ d w p‖ ^ 2) Q :=
    ((hKd_g_int.const_mul 2).add (hConv_int.const_mul 2)).mono' hKd_w_meas
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (mul_nonneg (weightPsi_pos z).le (sq_nonneg _))]
        exact hpt_sq z)
  refine ⟨hIntOn, ?_⟩
  have hadd_dom : IntegrableOn (fun p => 2 * ‖Kd ϱ d g p‖ ^ 2 +
      2 * (∫ y in B, K y * |g (p - y)|) ^ 2) Q :=
    (hKd_g_int.const_mul 2).add (hConv_int.const_mul 2)
  have hsum_eq : ∫ p in Q, (2 * ‖Kd ϱ d g p‖ ^ 2 + 2 * (∫ y in B, K y * |g (p - y)|) ^ 2) =
      2 * (∫ p in Q, ‖Kd ϱ d g p‖ ^ 2) + 2 * (∫ p in Q, (∫ y in B, K y * |g (p - y)|) ^ 2) := by
    have h1 := integral_add (hKd_g_int.const_mul 2) (hConv_int.const_mul 2)
    rw [integral_const_mul, integral_const_mul] at h1
    exact h1
  calc ∫ p in Q, weightPsi p * ‖Kd ϱ d w p‖ ^ 2
      ≤ ∫ p in Q, (2 * ‖Kd ϱ d g p‖ ^ 2 + 2 * (∫ y in B, K y * |g (p - y)|) ^ 2) :=
        setIntegral_mono_on hIntOn hadd_dom hQ_meas fun z _ => hpt_sq z
    _ = 2 * (∫ p in Q, ‖Kd ϱ d g p‖ ^ 2) + 2 * (∫ p in Q, (∫ y in B, K y * |g (p - y)|) ^ 2) := hsum_eq
    _ ≤ 2 * (C_CZ * ∫ p, g p ^ 2) + 2 * (IK ^ 2 * ∫ p, g p ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hKd_g_le zero_le_two)
          (mul_le_mul_of_nonneg_left hYoung zero_le_two)
    _ = C_w * ∫ p, weightPsi p * w p ^ 2 := by
        rw [hg_L2_eq]; dsimp only [C_w]; ring

/-- Inhomogeneous backward integral Grönwall inequality:
if `0 ≤ E(t) ≤ M₀` and `E(t) ≤ A + K ∫_t^{t₀} E(s) ds` on `[0, t₀]`, then
`E(t) ≤ A * exp (K * (t₀ - t))`. -/
lemma gronwall_iter_inhom {t0 M0 A K : ℝ} (_ht0 : 0 ≤ t0) (_hM0 : 0 ≤ M0) (hA : 0 ≤ A) (hK : 0 ≤ K)
    {E : ℝ → ℝ} (_hE_nn : ∀ t ∈ Icc 0 t0, 0 ≤ E t) (hE_le : ∀ t ∈ Icc 0 t0, E t ≤ M0)
    (hE_int : ∀ t ∈ Icc 0 t0, IntervalIntegrable E volume t t0)
    (hgron : ∀ t ∈ Icc 0 t0, E t ≤ A + K * ∫ τ in t..t0, E τ) :
    ∀ t ∈ Icc 0 t0, E t ≤ A * exp (K * (t0 - t)) := by
  by_cases hK0 : K = 0
  · intro t ht
    have h := hgron t ht
    rw [hK0, zero_mul, add_zero] at h
    rw [hK0, zero_mul, exp_zero, mul_one]; exact h
  have hK_pos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
  have hiter : ∀ n : ℕ, ∀ t ∈ Icc 0 t0,
      E t ≤ A * exp (K * (t0 - t)) + M0 * (K * (t0 - t)) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      have hnn : 0 ≤ A * exp (K * (t0 - t)) := mul_nonneg hA (exp_pos _).le
      linarith [hE_le t ht]
    | succ n ih =>
      intro t ht
      have hc1 : Continuous (fun τ : ℝ => A * exp (K * (t0 - τ))) :=
        continuous_const.mul (continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      have hc2 : Continuous (fun τ : ℝ => M0 * (K * (t0 - τ)) ^ n / (n.factorial : ℝ)) :=
        (continuous_const.mul ((continuous_const.mul (continuous_const.sub continuous_id)).pow n)).div_const _
      have hmono : ∫ τ in t..t0, E τ ≤
          ∫ τ in t..t0, (A * exp (K * (t0 - τ)) + M0 * (K * (t0 - τ)) ^ n / (n.factorial : ℝ)) :=
        intervalIntegral.integral_mono_on ht.2 (hE_int t ht) ((hc1.add hc2).intervalIntegrable t t0)
          fun τ hτ => ih τ ⟨ht.1.trans hτ.1, hτ.2⟩
      have hF1 : ∀ τ : ℝ, HasDerivAt (fun s => -(A / K * exp (K * (t0 - s)))) (A * exp (K * (t0 - τ))) τ := fun τ => by
        have hsub : HasDerivAt (fun s : ℝ => K * (t0 - s)) (-K) τ := by
          simpa using ((hasDerivAt_id' τ).const_sub t0).const_mul K
        have h := ((hsub.exp).const_mul (A / K)).neg
        convert h using 1; field_simp [hK_pos.ne']
      have hI1 : ∫ τ in t..t0, A * exp (K * (t0 - τ)) = A / K * (exp (K * (t0 - t)) - 1) := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hF1 τ) (hc1.intervalIntegrable t t0)
        rw [sub_self, mul_zero, exp_zero, mul_one] at h; linarith
      have hF2 : ∀ τ : ℝ, HasDerivAt
          (fun s => -(M0 * K ^ n * (t0 - s) ^ (n + 1) / ((n + 1).factorial : ℝ)))
          (M0 * (K * (t0 - τ)) ^ n / (n.factorial : ℝ)) τ := fun τ => by
        have hsub : HasDerivAt (fun s : ℝ => t0 - s) (-1) τ := by
          simpa using (hasDerivAt_id' τ).const_sub t0
        have hpow : HasDerivAt ((fun s : ℝ => t0 - s) ^ (n + 1))
            (((n + 1 : ℕ) : ℝ) * (t0 - τ) ^ n * (-1)) τ := by
          simpa only [Nat.add_sub_cancel] using hsub.pow (n + 1)
        have h := ((hpow.const_mul (M0 * K ^ n)).div_const ((n + 1).factorial : ℝ)).neg
        convert h using 1
        have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hN1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        rw [hfac, mul_pow]; field_simp [hfac_ne, hN1_ne]
      have hI2 : ∫ τ in t..t0, M0 * (K * (t0 - τ)) ^ n / (n.factorial : ℝ) =
          M0 * K ^ n * (t0 - t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hF2 τ) (hc2.intervalIntegrable t t0)
        rw [sub_self, zero_pow (Nat.succ_ne_zero n), mul_zero, zero_div, neg_zero, zero_sub, neg_neg] at h
        exact h
      have hadd := intervalIntegral.integral_add (hc1.intervalIntegrable (μ := volume) t t0)
        (hc2.intervalIntegrable (μ := volume) t t0)
      rw [hI1, hI2] at hadd
      have hstep := (hgron t ht).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hmono.trans_eq hadd) hK))
      refine hstep.trans_eq ?_
      rw [mul_pow, pow_succ]
      field_simp [hK_pos.ne']
      ring
  intro t ht
  have htend : Tendsto (fun n : ℕ => A * exp (K * (t0 - t)) +
      M0 * ((K * (t0 - t)) ^ n / (n.factorial : ℝ))) atTop (𝓝 (A * exp (K * (t0 - t)) + M0 * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (Real.summable_pow_div_factorial (K * (t0 - t))).tendsto_atTop_zero)
  rw [mul_zero, add_zero] at htend
  exact ge_of_tendsto htend (Eventually.of_forall fun n => by
    have := hiter n t ht; linarith [mul_div_assoc M0 ((K * (t0 - t)) ^ n) (n.factorial : ℝ)])

set_option maxHeartbeats 1200000 in
/-- Weighted `L²(ψ)` backward stability for an inhomogeneous linear nonlocal transport PDE on
`[0, t₀] × ℝ²`: if `∂_t w + b · ∇w + ν K_d(w) · g = F` with `∫ ψ w(t₀)² ≤ E₀` and
`∫ ψ F(t)² ≤ η²`, then `∫ ψ w(t)² ≤ (E₀ + t₀ * η²) * exp (K_gr * (t₀ - t))`. -/
lemma weighted_L2_backward_gronwall (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) :
    ∃ C_w : ℝ, 0 ≤ C_w ∧ ∀ {t0 M0 C_lin M_b C_div M_g E0 η : ℝ},
      0 < t0 → 0 ≤ M0 → 0 ≤ C_lin → 0 ≤ M_b → 0 ≤ C_div → 0 ≤ M_g → 0 ≤ E0 → 0 ≤ η →
      ∀ {w F : ℝ → ℝ × ℝ → ℝ} {b g : ℝ → ℝ × ℝ → ℝ × ℝ} {ν : ℝ → ℝ},
      ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => w a.1 a.2) (Icc 0 t0 ×ˢ univ) →
      (∀ t ∈ Icc 0 t0, Integrable (fun p => weightPsi p * w t p ^ 2) ∧
        ∫ p, weightPsi p * w t p ^ 2 ≤ M0) →
      (∫ p, weightPsi p * w t0 p ^ 2 ≤ E0) →
      (∀ t ∈ Icc 0 t0, ContDiff ℝ 1 (b t)) →
      (∀ t ∈ Icc 0 t0, ∀ p, ‖b t p‖ ≤ C_lin * ‖p‖ + M_b) →
      (∀ t ∈ Icc 0 t0, ∀ p, |(fderiv ℝ (b t) p (1, 0)).1 + (fderiv ℝ (b t) p (0, 1)).2| ≤ C_div) →
      (∀ t ∈ Icc 0 t0, |ν t| ≤ 1) →
      (∀ t ∈ Icc 0 t0, ∀ p, ‖g t p‖ ≤ M_g) →
      (∀ t ∈ Icc 0 t0, Integrable (fun p => weightPsi p * F t p ^ 2) ∧
        ∫ p, weightPsi p * F t p ^ 2 ≤ η ^ 2) →
      (∀ t ∈ Ioo 0 t0, ∀ p : ℝ × ℝ,
        deriv (fun s => w s p) t + fderiv ℝ (w t) p (b t p) +
          ν t * ((Kd ϱ d (w t) p).1 * (g t p).1 + (Kd ϱ d (w t) p).2 * (g t p).2) = F t p) →
      ∀ t ∈ Icc 0 t0,
        ∫ p, weightPsi p * w t p ^ 2 ≤
          (E0 + t0 * η ^ 2) *
            exp ((C_div + 32 * C_lin + 16 * M_b + 3 + 2 * M_g ^ 2 * C_w) * (t0 - t)) := by
  obtain ⟨C_w, hC_w_nn, hCW⟩ := Kd_weighted_L2_local_le ϱ hd
  obtain ⟨Mϱ1, hMϱ1_nn, hMϱ1⟩ := gevreyBump_deriv_bound ϱ 1
  have hϱ'_le : ∀ x, |deriv ϱ.toFun x| ≤ Mϱ1 := fun x => by
    have := hMϱ1 x; rwa [iteratedDeriv_one, Real.norm_eq_abs] at this
  refine ⟨C_w, hC_w_nn, fun {t0 M0 C_lin M_b C_div M_g E0 η} ht0 hM0 hC_lin hM_b hC_div hM_g hE0 hη
    {w F b g ν} hw_c1 hw_L2 hw_term hb_c1 hb_growth hb_div hν_bd hg_bd hF_L2 hpde => ?_⟩
  let W : ℝ × (ℝ × ℝ) → ℝ := fun a => w a.1 a.2
  let Sdom : Set (ℝ × (ℝ × ℝ)) := Icc 0 t0 ×ˢ univ
  have hSdom_ud : UniqueDiffOn ℝ Sdom := (uniqueDiffOn_Icc ht0).prod uniqueDiffOn_univ
  have hW_cont : ContinuousOn W Sdom := hw_c1.continuousOn
  have hW'_cont : ContinuousOn (fderivWithin ℝ W Sdom) Sdom :=
    hw_c1.continuousOn_fderivWithin hSdom_ud (by simp)
  let wt : ℝ → ℝ × ℝ → ℝ := fun τ p => fderivWithin ℝ W Sdom (τ, p) ((1 : ℝ), (0 : ℝ × ℝ))
  have hwt_cont : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => wt a.1 a.2) Sdom :=
    hW'_cont.clm_apply continuousOn_const
  have hwt_deriv : ∀ τ ∈ Ioo 0 t0, ∀ p : ℝ × ℝ, HasDerivAt (fun s => w s p) (wt τ p) τ := by
    intro τ hτ p
    have hnhds : Sdom ∈ 𝓝 (τ, p) := prod_mem_nhds (Icc_mem_nhds hτ.1 hτ.2) Filter.univ_mem
    have hdiff : HasFDerivAt W (fderivWithin ℝ W Sdom (τ, p)) (τ, p) :=
      ((hw_c1.differentiableOn (by simp) (τ, p) ⟨Ioo_subset_Icc_self hτ, mem_univ p⟩).hasFDerivWithinAt).hasFDerivAt hnhds
    exact hdiff.comp_hasDerivAt τ ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ p))
  have hw_slice : ∀ t ∈ Icc 0 t0, ContDiff ℝ 1 (w t) := fun t ht =>
    contDiffOn_univ.mp (hw_c1.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ _ => ⟨ht, mem_univ _⟩))
  let E : ℝ → ℝ := fun t => ∫ p : ℝ × ℝ, weightPsi p * w t p ^ 2
  let φ : ℝ → ℝ × ℝ → ℝ := fun R p => ϱ.toFun (p.1 / R) * ϱ.toFun (p.2 / R)
  have hφ_cd : ∀ R > 0, ContDiff ℝ 1 (φ R) := fun R _ =>
    ((ϱ.smooth.comp (contDiff_fst.div_const R)).mul
      (ϱ.smooth.comp (contDiff_snd.div_const R))).of_le (by simp)
  have hφ_rng : ∀ R p, 0 ≤ φ R p ∧ φ R p ≤ 1 := fun R p => by
    have r1 := ϱ.range (p.1 / R); have r2 := ϱ.range (p.2 / R)
    exact ⟨mul_nonneg r1.1 r2.1, (mul_le_mul r1.2 r2.2 r2.1 zero_le_one).trans_eq (one_mul 1)⟩
  have hφ_bdry : ∀ R > 0, ∀ p : ℝ × ℝ, (|p.1| = R ∨ |p.2| = R) → φ R p = 0 := by
    intro R hR p hp
    rcases hp with h1 | h2
    · have harg : 1 ≤ |p.1 / R| := by rw [abs_div, abs_of_pos hR, h1, div_self hR.ne']
      simp [φ, gevreyBump_eq_zero_of_abs_ge_one ϱ harg]
    · have harg : 1 ≤ |p.2 / R| := by rw [abs_div, abs_of_pos hR, h2, div_self hR.ne']
      simp [φ, gevreyBump_eq_zero_of_abs_ge_one ϱ harg]
  have hφ_grad : ∀ R ≥ 1, ∀ p : ℝ × ℝ,
      ‖fderiv ℝ (φ R) p‖ ≤ 2 * Mϱ1 / R ∧ (‖p‖ < R / 2 → fderiv ℝ (φ R) p = 0) := by
    intro R hR p
    have hRpos : 0 < R := by linarith
    have h1 : HasFDerivAt (fun z : ℝ × ℝ => ϱ.toFun (z.1 / R))
        ((deriv ϱ.toFun (p.1 / R) / R) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      have ha : HasFDerivAt (fun z : ℝ × ℝ => z.1 / R) ((1 / R) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
        simpa [div_eq_inv_mul] using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul (1 / R)
      have hcomp := (ϱ.smooth.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p ha
      have hclm : deriv ϱ.toFun (p.1 / R) • ((1 / R) • ContinuousLinearMap.fst ℝ ℝ ℝ) =
          (deriv ϱ.toFun (p.1 / R) / R) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
        refine ContinuousLinearMap.ext fun v => ?_; simp [div_eq_mul_inv]; ring
      rwa [hclm] at hcomp
    have h2 : HasFDerivAt (fun z : ℝ × ℝ => ϱ.toFun (z.2 / R))
        ((deriv ϱ.toFun (p.2 / R) / R) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have ha : HasFDerivAt (fun z : ℝ × ℝ => z.2 / R) ((1 / R) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
        simpa [div_eq_inv_mul] using (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul (1 / R)
      have hcomp := (ϱ.smooth.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p ha
      have hclm : deriv ϱ.toFun (p.2 / R) • ((1 / R) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
          (deriv ϱ.toFun (p.2 / R) / R) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        refine ContinuousLinearMap.ext fun v => ?_; simp [div_eq_mul_inv]; ring
      rwa [hclm] at hcomp
    have hmul : fderiv ℝ (φ R) p =
        (ϱ.toFun (p.1 / R) * (deriv ϱ.toFun (p.2 / R) / R)) • ContinuousLinearMap.snd ℝ ℝ ℝ +
        (ϱ.toFun (p.2 / R) * (deriv ϱ.toFun (p.1 / R) / R)) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
      have hm := (h1.mul h2).fderiv
      change fderiv ℝ (φ R) p = _ at hm
      rw [hm]
      refine ContinuousLinearMap.ext fun v => ?_
      simp [smul_eq_mul]; ring
    constructor
    · rw [hmul]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have heval : (((ϱ.toFun (p.1 / R) * (deriv ϱ.toFun (p.2 / R) / R)) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          (ϱ.toFun (p.2 / R) * (deriv ϱ.toFun (p.1 / R) / R)) • ContinuousLinearMap.fst ℝ ℝ ℝ) v) =
          ϱ.toFun (p.1 / R) * (deriv ϱ.toFun (p.2 / R) / R) * v.2 +
          ϱ.toFun (p.2 / R) * (deriv ϱ.toFun (p.1 / R) / R) * v.1 := by simp [smul_eq_mul]
      rw [heval, Real.norm_eq_abs]
      have r1 := ϱ.range (p.1 / R); have r2 := ϱ.range (p.2 / R)
      have d1 := hϱ'_le (p.1 / R); have d2 := hϱ'_le (p.2 / R)
      have hv1 : |v.1| ≤ ‖v‖ := le_max_left _ _
      have hv2 : |v.2| ≤ ‖v‖ := le_max_right _ _
      have ht1 : |ϱ.toFun (p.1 / R) * (deriv ϱ.toFun (p.2 / R) / R) * v.2| ≤ Mϱ1 / R * ‖v‖ := by
        rw [abs_mul, abs_mul, abs_div, abs_of_nonneg r1.1, abs_of_pos hRpos]
        calc ϱ.toFun (p.1 / R) * (|deriv ϱ.toFun (p.2 / R)| / R) * |v.2|
            ≤ 1 * (Mϱ1 / R) * ‖v‖ := by gcongr; exact r1.2
          _ = Mϱ1 / R * ‖v‖ := by ring
      have ht2 : |ϱ.toFun (p.2 / R) * (deriv ϱ.toFun (p.1 / R) / R) * v.1| ≤ Mϱ1 / R * ‖v‖ := by
        rw [abs_mul, abs_mul, abs_div, abs_of_nonneg r2.1, abs_of_pos hRpos]
        calc ϱ.toFun (p.2 / R) * (|deriv ϱ.toFun (p.1 / R)| / R) * |v.1|
            ≤ 1 * (Mϱ1 / R) * ‖v‖ := by gcongr; exact r2.2
          _ = Mϱ1 / R * ‖v‖ := by ring
      have hsum : Mϱ1 / R * ‖v‖ + Mϱ1 / R * ‖v‖ = 2 * Mϱ1 / R * ‖v‖ := by ring
      exact (abs_add_le _ _).trans (by linarith)
    · intro hp
      have hfd0 : ∀ x : ℝ, |x| < 1 / 2 → deriv ϱ.toFun x = 0 := fun x hx => by
        have hev : ϱ.toFun =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
          exact ϱ.one y hy.le
        rw [hev.deriv_eq, deriv_const]
      have hx1 : |p.1 / R| < 1 / 2 := by
        rw [abs_div, abs_of_pos hRpos, div_lt_iff₀ hRpos]
        have h1' : |p.1| ≤ ‖p‖ := le_max_left _ _
        linarith
      have hx2 : |p.2 / R| < 1 / 2 := by
        rw [abs_div, abs_of_pos hRpos, div_lt_iff₀ hRpos]
        have h2' : |p.2| ≤ ‖p‖ := le_max_right _ _
        linarith
      rw [hmul, hfd0 _ hx1, hfd0 _ hx2]; simp
  -- Step 1: Measurability & integrability of `E` and `tail R` on `[0, t0]`.
  have hbox_cont : ∀ R > 0,
      ContinuousOn (fun τ => ∫ p in Icc (-R) R ×ˢ Icc (-R) R, weightPsi p * w τ p ^ 2) (Icc 0 t0) := by
    intro R _
    let B : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
    have hB_comp : IsCompact B := isCompact_Icc.prod isCompact_Icc
    have hB_meas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
    have hjoint : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => weightPsi a.2 * w a.1 a.2 ^ 2) (Icc 0 t0 ×ˢ B) :=
      (weightPsi_contDiff.continuous.comp continuous_snd).continuousOn.mul
        ((hW_cont.mono (prod_mono le_rfl (subset_univ _))).pow 2)
    obtain ⟨Mbox, hMbox⟩ := (isCompact_Icc.prod hB_comp).exists_bound_of_continuousOn hjoint
    refine continuousOn_of_dominated (bound := fun _ => max Mbox 0) ?_ ?_
      (integrableOn_const hB_comp.measure_lt_top.ne) ?_
    · intro τ hτ
      exact (weightPsi_contDiff.continuous.mul ((hw_slice τ hτ).continuous.pow 2)).aestronglyMeasurable
    · intro τ hτ
      filter_upwards [ae_restrict_mem hB_meas] with p hp
      exact (hMbox (τ, p) ⟨hτ, hp⟩).trans (le_max_left _ _)
    · filter_upwards [ae_restrict_mem hB_meas] with p _
      exact continuousOn_const.mul
        ((hW_cont.pow 2).comp (continuousOn_id.prodMk continuousOn_const) (fun τ hτ => ⟨hτ, mem_univ p⟩))
  have hE_tend : ∀ τ ∈ Icc 0 t0,
      Tendsto (fun n : ℕ => ∫ p in Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) ×ˢ
        Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ), weightPsi p * w τ p ^ 2) atTop (𝓝 (E τ)) := by
    intro τ hτ
    have heq : ∀ n : ℕ,
        ∫ p in Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) ×ˢ
          Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ), weightPsi p * w τ p ^ 2 =
        ∫ p : ℝ × ℝ, (Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) ×ˢ
          Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)).indicator (fun p => weightPsi p * w τ p ^ 2) p := fun n =>
      (integral_indicator (measurableSet_Icc.prod measurableSet_Icc)).symm
    simp_rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun p => weightPsi p * w τ p ^ 2) ?_ (hw_L2 τ hτ).1 ?_ ?_
    · intro n
      exact (weightPsi_contDiff.continuous.mul ((hw_slice τ hτ).continuous.pow 2)).aestronglyMeasurable.indicator
        (measurableSet_Icc.prod measurableSet_Icc)
    · intro n
      refine Eventually.of_forall fun p => ?_
      rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => mul_nonneg (weightPsi_pos _).le (sq_nonneg _)) _)]
      exact indicator_le_self' (fun _ _ => mul_nonneg (weightPsi_pos _).le (sq_nonneg _)) p
    · refine Eventually.of_forall fun p => ?_
      have hev : ∀ᶠ n : ℕ in atTop,
          (Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) ×ˢ
            Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)).indicator
            (fun q => weightPsi q * w τ q ^ 2) p = weightPsi p * w τ p ^ 2 := by
        obtain ⟨N, hN⟩ := exists_nat_gt ‖p‖
        filter_upwards [eventually_ge_atTop N] with n hn
        have hlt : ‖p‖ < ((n + 1 : ℕ) : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
        have hmem : p ∈ Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) ×ˢ
            Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) :=
          ⟨abs_le.mp ((le_max_left _ _).trans hlt.le), abs_le.mp ((le_max_right _ _).trans hlt.le)⟩
        exact indicator_of_mem hmem _
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have hE_meas : AEStronglyMeasurable E (volume.restrict (Icc 0 t0)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n =>
      (hbox_cont ((n + 1 : ℕ) : ℝ) (by positivity)).aestronglyMeasurable measurableSet_Icc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact hE_tend τ hτ
  have hE_int : IntervalIntegrable E volume 0 t0 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht0.le]
    refine (integrableOn_const isCompact_Icc.measure_lt_top.ne (C := M0)).mono' hE_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [Real.norm_of_nonneg (integral_nonneg fun p => mul_nonneg (weightPsi_pos p).le (sq_nonneg _))]
    exact (hw_L2 τ hτ).2
  let tail : ℝ → ℝ → ℝ := fun R τ =>
    E τ - ∫ p in Icc (-(R / 4)) (R / 4) ×ˢ Icc (-(R / 4)) (R / 4), weightPsi p * w τ p ^ 2
  have htail_eq : ∀ R ≥ 1, ∀ τ ∈ Icc 0 t0,
      tail R τ = ∫ p in (Icc (-(R / 4)) (R / 4) ×ˢ Icc (-(R / 4)) (R / 4))ᶜ, weightPsi p * w τ p ^ 2 := by
    intro R _ τ hτ
    have hB : MeasurableSet (Icc (-(R / 4)) (R / 4) ×ˢ Icc (-(R / 4)) (R / 4)) :=
      measurableSet_Icc.prod measurableSet_Icc
    have hadd := integral_add_compl hB (hw_L2 τ hτ).1
    dsimp only [tail, E]; linarith
  have htail_int : ∀ R ≥ 1, IntervalIntegrable (tail R) volume 0 t0 := fun R hR =>
    hE_int.sub ((hbox_cont (R / 4) (by linarith)).intervalIntegrable_of_Icc ht0.le)
  let K_gr : ℝ := C_div + 32 * C_lin + 16 * M_b + 3 + 2 * M_g ^ 2 * C_w
  let C_tail : ℝ := 4 * Mϱ1 * (C_lin + M_b)
  have hK_gr_nn : 0 ≤ K_gr := by dsimp only [K_gr]; positivity
  have hC_tail_nn : 0 ≤ C_tail := by dsimp only [C_tail]; positivity
  -- Cutoff energy `E_R(t) = ∫_{[-R, R]²} ψ(p) * φ_R(p)² * w(t, p)²`.
  let E_R : ℝ → ℝ → ℝ := fun R t =>
    ∫ p in Icc (-R) R ×ˢ Icc (-R) R, weightPsi p * φ R p ^ 2 * w t p ^ 2
  have hER_le_E : ∀ R ≥ 1, ∀ t ∈ Icc 0 t0, E_R R t ≤ E t := by
    intro R hR t ht
    let B : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
    have hB_meas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
    have hint : IntegrableOn (fun p => weightPsi p * φ R p ^ 2 * w t p ^ 2) B := by
      refine (hw_L2 t ht).1.integrableOn.mono' ?_ (Eventually.of_forall fun p => ?_)
      · exact ((weightPsi_contDiff.continuous.mul ((hφ_cd R (by linarith)).continuous.pow 2)).mul
          ((hw_slice t ht).continuous.pow 2)).aestronglyMeasurable
      · have hφ2 : φ R p ^ 2 ≤ 1 := by have hr := hφ_rng R p; nlinarith
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (weightPsi_pos p).le (sq_nonneg _)) (sq_nonneg _))]
        calc weightPsi p * φ R p ^ 2 * w t p ^ 2 ≤ weightPsi p * 1 * w t p ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ2 (weightPsi_pos p).le) (sq_nonneg _)
          _ = weightPsi p * w t p ^ 2 := by ring
    calc E_R R t ≤ ∫ p in B, weightPsi p * w t p ^ 2 :=
          setIntegral_mono_on hint (hw_L2 t ht).1.integrableOn hB_meas fun p _ => by
            have hφ2 : φ R p ^ 2 ≤ 1 := by have hr := hφ_rng R p; nlinarith
            calc weightPsi p * φ R p ^ 2 * w t p ^ 2 ≤ weightPsi p * 1 * w t p ^ 2 :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ2 (weightPsi_pos p).le) (sq_nonneg _)
              _ = weightPsi p * w t p ^ 2 := by ring
      _ ≤ E t := setIntegral_le_integral (hw_L2 t ht).1
          (Eventually.of_forall fun p => mul_nonneg (weightPsi_pos p).le (sq_nonneg _))
  -- Step 2: Energy inequality for each `R ≥ 1` and `t ∈ [0, t0]`.
  have hER_bound : ∀ R ≥ 1, ∀ t ∈ Icc 0 t0,
      E_R R t ≤ E0 + t0 * η ^ 2 + K_gr * (∫ τ in t..t0, E τ) +
        C_tail * (∫ τ in t..t0, tail R τ) := by
    intro R hR t ht
    have hRpos : 0 < R := by linarith
    let B : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
    have hB_comp : IsCompact B := isCompact_Icc.prod isCompact_Icc
    have hB_meas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
    let Bsmall : Set (ℝ × ℝ) := Icc (-(R / 4)) (R / 4) ×ˢ Icc (-(R / 4)) (R / 4)
    have hBs_meas : MeasurableSet Bsmall := measurableSet_Icc.prod measurableSet_Icc
    let ψφ : ℝ × ℝ → ℝ := fun p => weightOmega p * φ R p
    have hψφ_sq : ∀ p, ψφ p ^ 2 = weightPsi p * φ R p ^ 2 := fun p => by
      dsimp only [ψφ, weightPsi]; ring
    have hψφ_cd : ContDiff ℝ 1 ψφ := (weightOmega_contDiff.of_le (by simp)).mul (hφ_cd R hRpos)
    have hψφ_bdry : ∀ p : ℝ × ℝ, (|p.1| = R ∨ |p.2| = R) → ψφ p = 0 := fun p hp => by
      dsimp only [ψφ]; rw [hφ_bdry R hRpos p hp, mul_zero]
    -- FTC + Fubini on `[t, t0] × B`:
    have hftc_pt : ∀ p ∈ B, ψφ p ^ 2 * w t p ^ 2 =
        ψφ p ^ 2 * w t0 p ^ 2 + ∫ τ in t..t0, -(2 * ψφ p ^ 2 * w τ p * wt τ p) := by
      intro p _
      have hcont : ContinuousOn (fun τ => -(2 * ψφ p ^ 2 * w τ p * wt τ p)) (Icc t t0) :=
        ((continuousOn_const.mul (hW_cont.comp (continuousOn_id.prodMk continuousOn_const (s := Icc t t0))
            (fun τ hτ => ⟨⟨ht.1.trans hτ.1, hτ.2⟩, mem_univ p⟩))).mul
          (hwt_cont.comp (continuousOn_id.prodMk continuousOn_const (s := Icc t t0))
            (fun τ hτ => ⟨⟨ht.1.trans hτ.1, hτ.2⟩, mem_univ p⟩))).neg
      have hcont_w : ContinuousOn (fun τ => -(ψφ p ^ 2 * w τ p ^ 2)) (Icc t t0) :=
        (continuousOn_const.mul ((hW_cont.comp (continuousOn_id.prodMk continuousOn_const (s := Icc t t0))
          (fun τ hτ => ⟨⟨ht.1.trans hτ.1, hτ.2⟩, mem_univ p⟩)).pow 2)).neg
      have hder : ∀ τ ∈ Ioo t t0, HasDerivAt (fun s => -(ψφ p ^ 2 * w s p ^ 2)) (-(2 * ψφ p ^ 2 * w τ p * wt τ p)) τ := by
        intro τ hτ
        have h1 := (((hwt_deriv τ ⟨ht.1.trans_lt hτ.1, hτ.2⟩ p).pow 2).const_mul (ψφ p ^ 2)).neg
        convert h1 using 1; ring
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2 hcont_w hder
        (hcont.intervalIntegrable_of_Icc ht.2)
      linarith
    let G : ℝ × (ℝ × ℝ) → ℝ := fun a => -(2 * ψφ a.2 ^ 2 * w a.1 a.2 * wt a.1 a.2)
    have hG_prod : Integrable G ((volume.restrict (Icc t t0)).prod (volume.restrict B)) := by
      have hsub_dom : Icc t t0 ×ˢ B ⊆ Sdom := prod_mono (Icc_subset_Icc ht.1 le_rfl) (subset_univ _)
      have hcont_joint : ContinuousOn G (Icc t t0 ×ˢ B) :=
        (((continuousOn_const.mul ((hψφ_cd.continuous.pow 2).comp continuous_snd).continuousOn).mul
          (hW_cont.mono hsub_dom)).mul (hwt_cont.mono hsub_dom)).neg
      have hcomp : IsCompact (Icc t t0 ×ˢ B) := isCompact_Icc.prod hB_comp
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hcont_joint.integrableOn_compact hcomp
    have hfub : E_R R t = E_R R t0 + ∫ τ in t..t0, ∫ p in B, G (τ, p) := by
      have hint_t0 : IntegrableOn (fun p => ψφ p ^ 2 * w t0 p ^ 2) B :=
        ((hψφ_cd.continuous.pow 2).mul ((hw_slice t0 ⟨ht0.le, le_rfl⟩).continuous.pow 2)).continuousOn.integrableOn_compact hB_comp
      have hint_int : IntegrableOn (fun p => ∫ τ in t..t0, G (τ, p)) B := by
        have heq : ∀ p, (∫ τ in t..t0, G (τ, p)) = ∫ τ in Icc t t0, G (τ, p) := fun p => by
          rw [intervalIntegral.integral_of_le ht.2, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        simp_rw [heq]
        exact hG_prod.integral_prod_right
      have hER_eq : ∀ s, E_R R s = ∫ p in B, ψφ p ^ 2 * w s p ^ 2 := fun s => by
        dsimp only [E_R, B]; simp_rw [hψφ_sq]
      rw [hER_eq t, hER_eq t0, setIntegral_congr_fun hB_meas hftc_pt, integral_add hint_t0 hint_int]
      congr 1
      have h1 : ∀ p, (∫ τ in t..t0, G (τ, p)) = ∫ τ in Icc t t0, G (τ, p) := fun p => by
        rw [intervalIntegral.integral_of_le ht.2, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      simp_rw [h1]
      rw [← integral_integral_swap (f := fun τ p => G (τ, p)) hG_prod, intervalIntegral.integral_of_le ht.2,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    -- Bound the spatial slice `∫_B G(τ, p)` for each `τ ∈ Ioo t t0`.
    have hslice : ∀ τ ∈ Ioo t t0,
        ∫ p in B, G (τ, p) ≤ K_gr * E τ + η ^ 2 + C_tail * tail R τ := by
      intro τ hτ
      have hτ_oo : τ ∈ Ioo 0 t0 := ⟨ht.1.trans_lt hτ.1, hτ.2⟩
      have hτ_cc : τ ∈ Icc 0 t0 := Ioo_subset_Icc_self hτ_oo
      have hibp := ibp_box_advection hRpos (hw_slice τ hτ_cc) hψφ_cd (hb_c1 τ hτ_cc) hψφ_bdry
      have hI1_int : IntegrableOn (fun p => 2 * ψφ p ^ 2 * w τ p * fderiv ℝ (w τ) p (b τ p)) B :=
        (((continuous_const.mul (hψφ_cd.continuous.pow 2)).mul (hw_slice τ hτ_cc).continuous).mul
          (((hw_slice τ hτ_cc).continuous_fderiv (by simp)).clm_apply (hb_c1 τ hτ_cc).continuous)).continuousOn.integrableOn_compact hB_comp
      have hG_slice_int : IntegrableOn (fun p => G (τ, p)) B :=
        ((((continuous_const.mul (hψφ_cd.continuous.pow 2)).mul (hw_slice τ hτ_cc).continuous).continuousOn).mul
          (hwt_cont.comp (continuousOn_const.prodMk continuousOn_id (s := B))
            (fun _ _ => ⟨hτ_cc, mem_univ _⟩))).neg.integrableOn_compact hB_comp
      have hrem_int : IntegrableOn (fun p => G (τ, p) - 2 * ψφ p ^ 2 * w τ p * fderiv ℝ (w τ) p (b τ p)) B :=
        hG_slice_int.sub hI1_int
      -- Bound Term 1 (`I1 = -∫_B w² (ψφ² div b + 2 ψφ (b·∇ψφ))` via `ibp_box_advection`).
      have hT1 : ∫ p in B, 2 * ψφ p ^ 2 * w τ p * fderiv ℝ (w τ) p (b τ p) ≤
          (C_div + 32 * C_lin + 16 * M_b) * E τ + C_tail * tail R τ := by
        rw [hibp, ← integral_neg]
        have hdom : IntegrableOn (fun p =>
            (C_div + 32 * C_lin + 16 * M_b) * (weightPsi p * w τ p ^ 2) +
              C_tail * Bsmallᶜ.indicator (fun p => weightPsi p * w τ p ^ 2) p) B :=
          (((hw_L2 τ hτ_cc).1.const_mul _).add
            (((hw_L2 τ hτ_cc).1.indicator hBs_meas.compl).const_mul _)).integrableOn
        have hpt1 : ∀ p ∈ B,
            -(w τ p ^ 2 * (ψφ p ^ 2 * ((fderiv ℝ (b τ) p (1, 0)).1 + (fderiv ℝ (b τ) p (0, 1)).2) +
              2 * ψφ p * fderiv ℝ ψφ p (b τ p))) ≤
            (C_div + 32 * C_lin + 16 * M_b) * (weightPsi p * w τ p ^ 2) +
              C_tail * Bsmallᶜ.indicator (fun p => weightPsi p * w τ p ^ 2) p := by
          intro p hp
          have hfd_prod : 2 * ψφ p * fderiv ℝ ψφ p (b τ p) =
              2 * weightPsi p * φ R p * fderiv ℝ (φ R) p (b τ p) + φ R p ^ 2 * fderiv ℝ weightPsi p (b τ p) := by
            have h1 := ((weightOmega_contDiff.differentiable (by simp) p).hasFDerivAt.mul
              ((hφ_cd R hRpos).differentiable (by simp) p).hasFDerivAt).fderiv
            change fderiv ℝ ψφ p = weightOmega p • fderiv ℝ (φ R) p + φ R p • fderiv ℝ weightOmega p at h1
            have h2 := ((weightOmega_contDiff.differentiable (by simp) p).hasFDerivAt.pow 2).fderiv
            have h2' : fderiv ℝ weightPsi p = (2 * weightOmega p) • fderiv ℝ weightOmega p := by
              change fderiv ℝ (fun z => weightOmega z ^ 2) p = _
              rw [h2]; exact ContinuousLinearMap.ext fun v => by simp [Nat.cast_ofNat, pow_one, smul_eq_mul]
            rw [h1, h2']
            have he1 : ((weightOmega p • fderiv ℝ (φ R) p + φ R p • fderiv ℝ weightOmega p) (b τ p)) =
                weightOmega p * fderiv ℝ (φ R) p (b τ p) + φ R p * fderiv ℝ weightOmega p (b τ p) := by
              simp [smul_eq_mul]
            have he2 : (((2 * weightOmega p) • fderiv ℝ weightOmega p) (b τ p)) =
                2 * weightOmega p * fderiv ℝ weightOmega p (b τ p) := by
              simp [smul_eq_mul]
            rw [he1, he2]
            dsimp only [ψφ, weightPsi]; ring
          have hφ_bd := hφ_rng R p
          have hφ2_le : φ R p ^ 2 ≤ 1 := by nlinarith
          have hdiv_bd : |ψφ p ^ 2 * ((fderiv ℝ (b τ) p (1, 0)).1 + (fderiv ℝ (b τ) p (0, 1)).2)| ≤
              C_div * weightPsi p := by
            rw [abs_mul, hψφ_sq, abs_of_nonneg (mul_nonneg (weightPsi_pos p).le (sq_nonneg _))]
            have hψφ_le : weightPsi p * φ R p ^ 2 ≤ weightPsi p :=
              mul_le_of_le_one_right (weightPsi_pos p).le hφ2_le
            exact (mul_le_mul hψφ_le (hb_div τ hτ_cc p) (abs_nonneg _) (weightPsi_pos p).le).trans_eq (mul_comm _ _)
          have hpsi_bd : |φ R p ^ 2 * fderiv ℝ weightPsi p (b τ p)| ≤
              (32 * C_lin + 16 * M_b) * weightPsi p := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
            have h1 := abs_fderiv_weightPsi_le hC_lin hM_b p (b τ p) (hb_growth τ hτ_cc p)
            calc φ R p ^ 2 * |fderiv ℝ weightPsi p (b τ p)|
                ≤ 1 * ((32 * C_lin + 16 * M_b) * weightPsi p) :=
                  mul_le_mul hφ2_le h1 (abs_nonneg _) zero_le_one
              _ = (32 * C_lin + 16 * M_b) * weightPsi p := one_mul _
          have hphi_bd : |2 * weightPsi p * φ R p * fderiv ℝ (φ R) p (b τ p)| ≤
              C_tail * Bsmallᶜ.indicator weightPsi p := by
            by_cases hsm : ‖p‖ < R / 2
            · rw [(hφ_grad R hR p).2 hsm]; simp
              exact mul_nonneg hC_tail_nn (indicator_nonneg (fun _ _ => (weightPsi_pos _).le) p)
            · push Not at hsm
              have hnot_sm : p ∈ Bsmallᶜ := by
                intro hmem
                have h1 : |p.1| ≤ R / 4 := abs_le.mpr hmem.1
                have h2 : |p.2| ≤ R / 4 := abs_le.mpr hmem.2
                have : ‖p‖ ≤ R / 4 := by
                  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact max_le h1 h2
                linarith
              rw [indicator_of_mem hnot_sm, abs_mul, abs_mul, abs_mul,
                abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (weightPsi_pos p),
                abs_of_nonneg hφ_bd.1]
              have hp_le_R : ‖p‖ ≤ R := by
                rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
                exact max_le (abs_le.mpr hp.1) (abs_le.mpr hp.2)
              have hb_le : ‖b τ p‖ ≤ (C_lin + M_b) * R := by
                calc ‖b τ p‖ ≤ C_lin * ‖p‖ + M_b := hb_growth τ hτ_cc p
                  _ ≤ C_lin * R + M_b * R := add_le_add (mul_le_mul_of_nonneg_left hp_le_R hC_lin)
                        (le_mul_of_one_le_right hM_b hR)
                  _ = (C_lin + M_b) * R := by ring
              have h1 : 2 * |fderiv ℝ (φ R) p (b τ p)| ≤ C_tail := by
                calc 2 * |fderiv ℝ (φ R) p (b τ p)| ≤ 2 * (‖fderiv ℝ (φ R) p‖ * ‖b τ p‖) :=
                      mul_le_mul_of_nonneg_left ((fderiv ℝ (φ R) p).le_opNorm _) zero_le_two
                  _ ≤ 2 * ((2 * Mϱ1 / R) * ((C_lin + M_b) * R)) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul (hφ_grad R hR p).1 hb_le (norm_nonneg _) (by positivity)) zero_le_two
                  _ = C_tail := by dsimp only [C_tail]; field_simp [hRpos.ne']; ring
              calc 2 * weightPsi p * φ R p * |fderiv ℝ (φ R) p (b τ p)|
                  ≤ 2 * weightPsi p * 1 * |fderiv ℝ (φ R) p (b τ p)| :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ_bd.2 (mul_nonneg zero_le_two (weightPsi_pos p).le)) (abs_nonneg _)
                _ = weightPsi p * (2 * |fderiv ℝ (φ R) p (b τ p)|) := by ring
                _ ≤ weightPsi p * C_tail := mul_le_mul_of_nonneg_left h1 (weightPsi_pos p).le
                _ = C_tail * weightPsi p := mul_comm _ _
          have htot : |ψφ p ^ 2 * ((fderiv ℝ (b τ) p (1, 0)).1 + (fderiv ℝ (b τ) p (0, 1)).2) +
                2 * ψφ p * fderiv ℝ ψφ p (b τ p)| ≤
              (C_div + 32 * C_lin + 16 * M_b) * weightPsi p + C_tail * Bsmallᶜ.indicator weightPsi p := by
            rw [hfd_prod]
            calc |ψφ p ^ 2 * ((fderiv ℝ (b τ) p (1, 0)).1 + (fderiv ℝ (b τ) p (0, 1)).2) +
                    (2 * weightPsi p * φ R p * fderiv ℝ (φ R) p (b τ p) + φ R p ^ 2 * fderiv ℝ weightPsi p (b τ p))|
                ≤ |ψφ p ^ 2 * ((fderiv ℝ (b τ) p (1, 0)).1 + (fderiv ℝ (b τ) p (0, 1)).2)| +
                    |2 * weightPsi p * φ R p * fderiv ℝ (φ R) p (b τ p)| +
                    |φ R p ^ 2 * fderiv ℝ weightPsi p (b τ p)| := by
                  linarith [abs_add_le (ψφ p ^ 2 * ((fderiv ℝ (b τ) p (1, 0)).1 + (fderiv ℝ (b τ) p (0, 1)).2))
                    (2 * weightPsi p * φ R p * fderiv ℝ (φ R) p (b τ p) + φ R p ^ 2 * fderiv ℝ weightPsi p (b τ p)),
                    abs_add_le (2 * weightPsi p * φ R p * fderiv ℝ (φ R) p (b τ p))
                      (φ R p ^ 2 * fderiv ℝ weightPsi p (b τ p))]
              _ ≤ _ := by linarith
          have hind_mul : Bsmallᶜ.indicator weightPsi p * w τ p ^ 2 =
              Bsmallᶜ.indicator (fun q => weightPsi q * w τ q ^ 2) p := by
            by_cases hmem : p ∈ Bsmallᶜ <;> simp [hmem]
          have hneg_le : -(w τ p ^ 2 * (ψφ p ^ 2 * ((fderiv ℝ (b τ) p (1, 0)).1 + (fderiv ℝ (b τ) p (0, 1)).2) +
              2 * ψφ p * fderiv ℝ ψφ p (b τ p))) ≤
              w τ p ^ 2 * |ψφ p ^ 2 * ((fderiv ℝ (b τ) p (1, 0)).1 + (fderiv ℝ (b τ) p (0, 1)).2) +
                2 * ψφ p * fderiv ℝ ψφ p (b τ p)| := by
            have := neg_le_abs (ψφ p ^ 2 * ((fderiv ℝ (b τ) p (1, 0)).1 + (fderiv ℝ (b τ) p (0, 1)).2) +
              2 * ψφ p * fderiv ℝ ψφ p (b τ p))
            nlinarith [sq_nonneg (w τ p)]
          calc _ ≤ w τ p ^ 2 * ((C_div + 32 * C_lin + 16 * M_b) * weightPsi p +
                C_tail * Bsmallᶜ.indicator weightPsi p) :=
                hneg_le.trans (mul_le_mul_of_nonneg_left htot (sq_nonneg _))
            _ = (C_div + 32 * C_lin + 16 * M_b) * (weightPsi p * w τ p ^ 2) +
                C_tail * Bsmallᶜ.indicator (fun q => weightPsi q * w τ q ^ 2) p := by
                rw [← hind_mul]; ring
        have hneg_int : IntegrableOn (fun p => -(w τ p ^ 2 * (ψφ p ^ 2 *
            ((fderiv ℝ (b τ) p (1, 0)).1 + (fderiv ℝ (b τ) p (0, 1)).2) +
            2 * ψφ p * fderiv ℝ ψφ p (b τ p)))) B := by
          have h1c : Continuous (fun p => 2 * ψφ p * fderiv ℝ ψφ p (b τ p)) :=
            (continuous_const.mul hψφ_cd.continuous).mul
              ((hψφ_cd.continuous_fderiv (by simp)).clm_apply (hb_c1 τ hτ_cc).continuous)
          have h2c : Continuous (fun p => (fderiv ℝ (b τ) p (1, 0)).1 + (fderiv ℝ (b τ) p (0, 1)).2) :=
            (continuous_fst.comp (((hb_c1 τ hτ_cc).continuous_fderiv (by simp)).clm_apply continuous_const)).add
              (continuous_snd.comp (((hb_c1 τ hτ_cc).continuous_fderiv (by simp)).clm_apply continuous_const))
          exact ((((hw_slice τ hτ_cc).continuous.pow 2).mul (((hψφ_cd.continuous.pow 2).mul h2c).add h1c)).neg).continuousOn.integrableOn_compact hB_comp
        refine (setIntegral_mono_on hneg_int hdom hB_meas hpt1).trans ?_
        have hadd_eq : ∫ p in B, ((C_div + 32 * C_lin + 16 * M_b) * (weightPsi p * w τ p ^ 2) +
              C_tail * Bsmallᶜ.indicator (fun p => weightPsi p * w τ p ^ 2) p) =
            (C_div + 32 * C_lin + 16 * M_b) * (∫ p in B, weightPsi p * w τ p ^ 2) +
              C_tail * (∫ p in B, Bsmallᶜ.indicator (fun p => weightPsi p * w τ p ^ 2) p) := by
          have h1 := integral_add (((hw_L2 τ hτ_cc).1.const_mul (C_div + 32 * C_lin + 16 * M_b)).integrableOn (s := B))
            ((((hw_L2 τ hτ_cc).1.indicator hBs_meas.compl).const_mul C_tail).integrableOn (s := B))
          rw [integral_const_mul, integral_const_mul] at h1
          exact h1
        rw [hadd_eq]
        have hle1 : ∫ p in B, weightPsi p * w τ p ^ 2 ≤ E τ :=
          setIntegral_le_integral (hw_L2 τ hτ_cc).1
            (Eventually.of_forall fun p => mul_nonneg (weightPsi_pos p).le (sq_nonneg _))
        have hle2 : ∫ p in B, Bsmallᶜ.indicator (fun p => weightPsi p * w τ p ^ 2) p ≤ tail R τ := by
          rw [htail_eq R hR τ hτ_cc, ← integral_indicator hBs_meas.compl]
          exact setIntegral_le_integral ((hw_L2 τ hτ_cc).1.indicator hBs_meas.compl)
            (Eventually.of_forall fun p => indicator_nonneg (fun _ _ => mul_nonneg (weightPsi_pos _).le (sq_nonneg _)) p)
        exact add_le_add (mul_le_mul_of_nonneg_left hle1 (by positivity))
          (mul_le_mul_of_nonneg_left hle2 hC_tail_nn)
      -- Bound Term 2 + Term 3 (`G - I1 = 2 ψφ² w (ν Kd(w)·g - F) ≤ 3 ψ w² + 2 M_g² ψ ‖Kd w‖² + ψ F²`).
      obtain ⟨hKd_int, hKd_le⟩ := hCW hRpos (hw_slice τ hτ_cc) (hw_L2 τ hτ_cc).1
      have hdom23 : IntegrableOn (fun p =>
          3 * (weightPsi p * w τ p ^ 2) + 2 * M_g ^ 2 * (weightPsi p * ‖Kd ϱ d (w τ) p‖ ^ 2) +
            weightPsi p * F τ p ^ 2) B :=
        (((hw_L2 τ hτ_cc).1.integrableOn.const_mul 3).add (hKd_int.const_mul (2 * M_g ^ 2))).add
          (hF_L2 τ hτ_cc).1.integrableOn
      have hT23 : ∫ p in B, (G (τ, p) - 2 * ψφ p ^ 2 * w τ p * fderiv ℝ (w τ) p (b τ p)) ≤
          (3 + 2 * M_g ^ 2 * C_w) * E τ + η ^ 2 := by
        have hpt23 : ∀ p ∈ B,
            G (τ, p) - 2 * ψφ p ^ 2 * w τ p * fderiv ℝ (w τ) p (b τ p) ≤
              3 * (weightPsi p * w τ p ^ 2) + 2 * M_g ^ 2 * (weightPsi p * ‖Kd ϱ d (w τ) p‖ ^ 2) +
                weightPsi p * F τ p ^ 2 := by
          intro p _
          have hwt_eq : wt τ p = deriv (fun s => w s p) τ := (hwt_deriv τ hτ_oo p).deriv.symm
          have hp := hpde τ hτ_oo p
          have hrem_eq : G (τ, p) - 2 * ψφ p ^ 2 * w τ p * fderiv ℝ (w τ) p (b τ p) =
              2 * ψφ p ^ 2 * w τ p * (ν τ * ((Kd ϱ d (w τ) p).1 * (g τ p).1 + (Kd ϱ d (w τ) p).2 * (g τ p).2)) -
                2 * ψφ p ^ 2 * w τ p * F τ p := by
            have hsum_pde : deriv (fun s => w s p) τ + fderiv ℝ (w τ) p (b τ p) =
                F τ p - ν τ * ((Kd ϱ d (w τ) p).1 * (g τ p).1 + (Kd ϱ d (w τ) p).2 * (g τ p).2) := by linarith
            dsimp only [G]; rw [hwt_eq]
            calc -(2 * ψφ p ^ 2 * w τ p * deriv (fun s => w s p) τ) -
                    2 * ψφ p ^ 2 * w τ p * fderiv ℝ (w τ) p (b τ p)
                = -(2 * ψφ p ^ 2 * w τ p * (deriv (fun s => w s p) τ + fderiv ℝ (w τ) p (b τ p))) := by ring
              _ = -(2 * ψφ p ^ 2 * w τ p * (F τ p -
                    ν τ * ((Kd ϱ d (w τ) p).1 * (g τ p).1 + (Kd ϱ d (w τ) p).2 * (g τ p).2))) := by rw [hsum_pde]
              _ = _ := by ring
          rw [hrem_eq]
          have hφ_bd := hφ_rng R p
          have hφ2_le : φ R p ^ 2 ≤ 1 := by nlinarith
          have hdot : |(Kd ϱ d (w τ) p).1 * (g τ p).1 + (Kd ϱ d (w τ) p).2 * (g τ p).2| ≤
              2 * M_g * ‖Kd ϱ d (w τ) p‖ := by
            have hk1 : |(Kd ϱ d (w τ) p).1| ≤ ‖Kd ϱ d (w τ) p‖ := le_max_left _ _
            have hk2 : |(Kd ϱ d (w τ) p).2| ≤ ‖Kd ϱ d (w τ) p‖ := le_max_right _ _
            have hg1 : |(g τ p).1| ≤ M_g := (le_max_left _ _).trans (hg_bd τ hτ_cc p)
            have hg2 : |(g τ p).2| ≤ M_g := (le_max_right _ _).trans (hg_bd τ hτ_cc p)
            calc |(Kd ϱ d (w τ) p).1 * (g τ p).1 + (Kd ϱ d (w τ) p).2 * (g τ p).2|
                ≤ |(Kd ϱ d (w τ) p).1| * |(g τ p).1| + |(Kd ϱ d (w τ) p).2| * |(g τ p).2| := by
                  rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
              _ ≤ ‖Kd ϱ d (w τ) p‖ * M_g + ‖Kd ϱ d (w τ) p‖ * M_g :=
                  add_le_add (mul_le_mul hk1 hg1 (abs_nonneg _) (norm_nonneg _))
                    (mul_le_mul hk2 hg2 (abs_nonneg _) (norm_nonneg _))
              _ = 2 * M_g * ‖Kd ϱ d (w τ) p‖ := by ring
          have hterm2 : 2 * ψφ p ^ 2 * w τ p * (ν τ * ((Kd ϱ d (w τ) p).1 * (g τ p).1 + (Kd ϱ d (w τ) p).2 * (g τ p).2)) ≤
              2 * (weightPsi p * w τ p ^ 2) + 2 * M_g ^ 2 * (weightPsi p * ‖Kd ϱ d (w τ) p‖ ^ 2) := by
            have h1 : |2 * ψφ p ^ 2 * w τ p * (ν τ * ((Kd ϱ d (w τ) p).1 * (g τ p).1 + (Kd ϱ d (w τ) p).2 * (g τ p).2))| ≤
                weightPsi p * (4 * M_g * |w τ p| * ‖Kd ϱ d (w τ) p‖) := by
              rw [hψφ_sq, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
                abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (weightPsi_pos p),
                abs_of_nonneg (sq_nonneg (φ R p))]
              have hφν : φ R p ^ 2 * |ν τ| ≤ 1 := by
                calc φ R p ^ 2 * |ν τ| ≤ 1 * 1 := mul_le_mul hφ2_le (hν_bd τ hτ_cc) (abs_nonneg _) zero_le_one
                  _ = 1 := one_mul 1
              have hfac : 2 * (weightPsi p * φ R p ^ 2) * |w τ p| *
                  (|ν τ| * |(Kd ϱ d (w τ) p).1 * (g τ p).1 + (Kd ϱ d (w τ) p).2 * (g τ p).2|) =
                  weightPsi p * ((φ R p ^ 2 * |ν τ|) * (2 * |w τ p| *
                    |(Kd ϱ d (w τ) p).1 * (g τ p).1 + (Kd ϱ d (w τ) p).2 * (g τ p).2|)) := by ring
              rw [hfac]
              refine mul_le_mul_of_nonneg_left ?_ (weightPsi_pos p).le
              calc (φ R p ^ 2 * |ν τ|) * (2 * |w τ p| *
                      |(Kd ϱ d (w τ) p).1 * (g τ p).1 + (Kd ϱ d (w τ) p).2 * (g τ p).2|)
                  ≤ 1 * (2 * |w τ p| * (2 * M_g * ‖Kd ϱ d (w τ) p‖)) :=
                    mul_le_mul hφν (mul_le_mul_of_nonneg_left hdot (by positivity)) (by positivity) zero_le_one
                _ = 4 * M_g * |w τ p| * ‖Kd ϱ d (w τ) p‖ := by ring
            have ham : 4 * M_g * |w τ p| * ‖Kd ϱ d (w τ) p‖ ≤
                2 * w τ p ^ 2 + 2 * M_g ^ 2 * ‖Kd ϱ d (w τ) p‖ ^ 2 := by
              nlinarith [sq_nonneg (|w τ p| - M_g * ‖Kd ϱ d (w τ) p‖), sq_abs (w τ p)]
            have hle := (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left ham (weightPsi_pos p).le))
            linarith
          have hterm3 : -(2 * ψφ p ^ 2 * w τ p * F τ p) ≤
              weightPsi p * w τ p ^ 2 + weightPsi p * F τ p ^ 2 := by
            have h1 : |2 * ψφ p ^ 2 * w τ p * F τ p| ≤ weightPsi p * (2 * |w τ p| * |F τ p|) := by
              rw [hψφ_sq, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_pos (weightPsi_pos p), abs_of_nonneg (sq_nonneg (φ R p))]
              have hfac : 2 * (weightPsi p * φ R p ^ 2) * |w τ p| * |F τ p| =
                  weightPsi p * (φ R p ^ 2 * (2 * |w τ p| * |F τ p|)) := by ring
              rw [hfac]
              exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hφ2_le) (weightPsi_pos p).le
            have ham : 2 * |w τ p| * |F τ p| ≤ w τ p ^ 2 + F τ p ^ 2 := by
              nlinarith [sq_nonneg (|w τ p| - |F τ p|), sq_abs (w τ p), sq_abs (F τ p)]
            have hle := (neg_le_abs _).trans (h1.trans (mul_le_mul_of_nonneg_left ham (weightPsi_pos p).le))
            linarith
          linarith
        refine (setIntegral_mono_on hrem_int hdom23 hB_meas hpt23).trans ?_
        have hsum23 : ∫ p in B, (3 * (weightPsi p * w τ p ^ 2) +
              2 * M_g ^ 2 * (weightPsi p * ‖Kd ϱ d (w τ) p‖ ^ 2) + weightPsi p * F τ p ^ 2) =
            3 * (∫ p in B, weightPsi p * w τ p ^ 2) +
              2 * M_g ^ 2 * (∫ p in B, weightPsi p * ‖Kd ϱ d (w τ) p‖ ^ 2) +
              ∫ p in B, weightPsi p * F τ p ^ 2 := by
          have h1 := integral_add
            (show IntegrableOn (fun p => 3 * (weightPsi p * w τ p ^ 2) +
              2 * M_g ^ 2 * (weightPsi p * ‖Kd ϱ d (w τ) p‖ ^ 2)) B volume from
              ((hw_L2 τ hτ_cc).1.integrableOn (s := B) |>.const_mul 3).add (hKd_int.const_mul (2 * M_g ^ 2)))
            (hF_L2 τ hτ_cc).1.integrableOn
          have h2 := integral_add ((hw_L2 τ hτ_cc).1.integrableOn (s := B) |>.const_mul 3)
            (hKd_int.const_mul (2 * M_g ^ 2))
          rw [integral_const_mul, integral_const_mul] at h2
          exact h1.trans (congrArg (· + _) h2)
        rw [hsum23]
        have hleW : ∫ p in B, weightPsi p * w τ p ^ 2 ≤ E τ :=
          setIntegral_le_integral (hw_L2 τ hτ_cc).1
            (Eventually.of_forall fun p => mul_nonneg (weightPsi_pos p).le (sq_nonneg _))
        have hleF : ∫ p in B, weightPsi p * F τ p ^ 2 ≤ η ^ 2 :=
          (setIntegral_le_integral (hF_L2 τ hτ_cc).1
            (Eventually.of_forall fun p => mul_nonneg (weightPsi_pos p).le (sq_nonneg _))).trans (hF_L2 τ hτ_cc).2
        have hleK : 2 * M_g ^ 2 * ∫ p in B, weightPsi p * ‖Kd ϱ d (w τ) p‖ ^ 2 ≤
            2 * M_g ^ 2 * (C_w * E τ) :=
          mul_le_mul_of_nonneg_left hKd_le (by positivity)
        dsimp only [E] at hleW hleK ⊢
        nlinarith [hleW, hleF, hleK]
      have hsplit_int : ∫ p in B, G (τ, p) =
          (∫ p in B, 2 * ψφ p ^ 2 * w τ p * fderiv ℝ (w τ) p (b τ p)) +
            ∫ p in B, (G (τ, p) - 2 * ψφ p ^ 2 * w τ p * fderiv ℝ (w τ) p (b τ p)) := by
        rw [integral_sub hG_slice_int hI1_int]; ring
      rw [hsplit_int]
      dsimp only [K_gr]; linarith [hT1, hT23]
    -- Integrate `hslice` over `τ ∈ [t, t0]`
    have hlhs_int : IntervalIntegrable (fun τ => ∫ p in B, G (τ, p)) volume t t0 := by
      have h1 : IntegrableOn (fun τ => ∫ p in B, G (τ, p)) (Icc t t0) :=
        hG_prod.integral_prod_left
      rwa [intervalIntegrable_iff_integrableOn_Icc_of_le ht.2]
    have hEt_int : IntervalIntegrable E volume t t0 :=
      hE_int.mono_set (by rw [uIcc_of_le ht.2, uIcc_of_le ht0.le]; exact Icc_subset_Icc ht.1 le_rfl)
    have htail_t_int : IntervalIntegrable (tail R) volume t t0 :=
      (htail_int R hR).mono_set (by rw [uIcc_of_le ht.2, uIcc_of_le ht0.le]; exact Icc_subset_Icc ht.1 le_rfl)
    have hrhs_int : IntervalIntegrable (fun τ => K_gr * E τ + η ^ 2 + C_tail * tail R τ) volume t t0 :=
      ((hEt_int.const_mul K_gr).add (intervalIntegrable_const)).add (htail_t_int.const_mul C_tail)
    have hmono_t : ∫ τ in t..t0, (∫ p in B, G (τ, p)) ≤
        ∫ τ in t..t0, (K_gr * E τ + η ^ 2 + C_tail * tail R τ) := by
      rw [intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le ht.2]
      refine setIntegral_mono_ae_restrict hlhs_int.1 hrhs_int.1 ?_
      have hae : ∀ᵐ τ ∂(volume.restrict (Ioc t t0)), τ ∈ Ioo t t0 := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        have hsing : volume ({t0} : Set ℝ) = 0 := volume_singleton
        filter_upwards [compl_mem_ae_iff.mpr hsing] with τ hτne hτmem
        exact ⟨hτmem.1, lt_of_le_of_ne hτmem.2 hτne⟩
      exact hae.mono fun τ hτ => hslice τ hτ
    have hER_t0 : E_R R t0 ≤ E0 := (hER_le_E R hR t0 ⟨ht0.le, le_rfl⟩).trans hw_term
    have hrhs_eval : ∫ τ in t..t0, (K_gr * E τ + η ^ 2 + C_tail * tail R τ) =
        K_gr * (∫ τ in t..t0, E τ) + (t0 - t) * η ^ 2 + C_tail * (∫ τ in t..t0, tail R τ) := by
      rw [intervalIntegral.integral_add ((hEt_int.const_mul K_gr).add intervalIntegrable_const)
          (htail_t_int.const_mul C_tail),
        intervalIntegral.integral_add (hEt_int.const_mul K_gr) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
    have hη_le : (t0 - t) * η ^ 2 ≤ t0 * η ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [ht.1]) (sq_nonneg η)
    calc E_R R t = E_R R t0 + ∫ τ in t..t0, ∫ p in B, G (τ, p) := hfub
      _ ≤ E0 + (K_gr * (∫ τ in t..t0, E τ) + (t0 - t) * η ^ 2 + C_tail * (∫ τ in t..t0, tail R τ)) :=
            add_le_add hER_t0 (hmono_t.trans_eq hrhs_eval)
      _ ≤ E0 + t0 * η ^ 2 + K_gr * (∫ τ in t..t0, E τ) + C_tail * (∫ τ in t..t0, tail R τ) := by linarith
  -- Step 3: Pass `R = (n + 1 : ℝ) → ∞` via DCT to obtain `E t ≤ (E0 + t0 * η²) + K_gr * ∫_t^{t0} E`.
  have hE_gron : ∀ t ∈ Icc 0 t0, E t ≤ (E0 + t0 * η ^ 2) + K_gr * ∫ τ in t..t0, E τ := by
    intro t ht
    have hL_tend : Tendsto (fun n : ℕ => E_R ((n + 1 : ℕ) : ℝ) t) atTop (𝓝 (E t)) := by
      have heq : ∀ n : ℕ, E_R ((n + 1 : ℕ) : ℝ) t =
          ∫ p : ℝ × ℝ, (Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) ×ˢ
            Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)).indicator
            (fun p => weightPsi p * φ ((n + 1 : ℕ) : ℝ) p ^ 2 * w t p ^ 2) p := fun n =>
        (integral_indicator (measurableSet_Icc.prod measurableSet_Icc)).symm
      simp_rw [heq]
      refine tendsto_integral_of_dominated_convergence (fun p => weightPsi p * w t p ^ 2) ?_
        (hw_L2 t ht).1 ?_ ?_
      · intro n
        exact ((weightPsi_contDiff.continuous.mul ((hφ_cd _ (by positivity)).continuous.pow 2)).mul
          ((hw_slice t ht).continuous.pow 2)).aestronglyMeasurable.indicator
          (measurableSet_Icc.prod measurableSet_Icc)
      · intro n
        refine Eventually.of_forall fun p => ?_
        have hφ2 : φ ((n + 1 : ℕ) : ℝ) p ^ 2 ≤ 1 := by
          have hr := hφ_rng ((n + 1 : ℕ) : ℝ) p; nlinarith
        have hnn_all : ∀ q, 0 ≤ weightPsi q * φ ((n + 1 : ℕ) : ℝ) q ^ 2 * w t q ^ 2 := fun q =>
          mul_nonneg (mul_nonneg (weightPsi_pos q).le (sq_nonneg _)) (sq_nonneg _)
        rw [Real.norm_of_nonneg (indicator_nonneg (fun q _ => hnn_all q) _)]
        refine (indicator_le_self' (fun q _ => hnn_all q) p).trans ?_
        calc weightPsi p * φ ((n + 1 : ℕ) : ℝ) p ^ 2 * w t p ^ 2
            ≤ weightPsi p * 1 * w t p ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ2 (weightPsi_pos p).le) (sq_nonneg _)
          _ = weightPsi p * w t p ^ 2 := by ring
      · refine Eventually.of_forall fun p => ?_
        have hev : ∀ᶠ n : ℕ in atTop,
            (Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) ×ˢ
              Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)).indicator
              (fun q => weightPsi q * φ ((n + 1 : ℕ) : ℝ) q ^ 2 * w t q ^ 2) p =
            weightPsi p * w t p ^ 2 := by
          obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖p‖)
          filter_upwards [eventually_ge_atTop N] with n hn
          have hR_gt : 2 * ‖p‖ < ((n + 1 : ℕ) : ℝ) :=
            lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
          have hR_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          have hp1 : |p.1| ≤ ‖p‖ := le_max_left _ _
          have hp2 : |p.2| ≤ ‖p‖ := le_max_right _ _
          have hmem : p ∈ Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) ×ˢ
              Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) :=
            ⟨abs_le.mp (hp1.trans (by linarith [norm_nonneg p])),
             abs_le.mp (hp2.trans (by linarith [norm_nonneg p]))⟩
          rw [indicator_of_mem hmem]
          have h1 : |p.1 / ((n + 1 : ℕ) : ℝ)| ≤ 1 / 2 := by
            rw [abs_div, abs_of_pos hR_pos, div_le_iff₀ hR_pos]; linarith
          have h2 : |p.2 / ((n + 1 : ℕ) : ℝ)| ≤ 1 / 2 := by
            rw [abs_div, abs_of_pos hR_pos, div_le_iff₀ hR_pos]; linarith
          dsimp only [φ]
          rw [ϱ.one _ h1, ϱ.one _ h2]; ring
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    have htail_zero : Tendsto (fun n : ℕ => ∫ τ in t..t0, tail ((n + 1 : ℕ) : ℝ) τ) atTop (𝓝 0) := by
      have heq : ∀ n : ℕ, ∫ τ in t..t0, tail ((n + 1 : ℕ) : ℝ) τ =
          ∫ τ in Ioc t t0, tail ((n + 1 : ℕ) : ℝ) τ := fun n => intervalIntegral.integral_of_le ht.2
      simp_rw [heq]
      have hzero : (0 : ℝ) = ∫ _ in Ioc t t0, (0 : ℝ) := by simp
      rw [hzero]
      refine tendsto_integral_of_dominated_convergence (fun _ => M0) ?_
        (integrableOn_const isCompact_Icc.measure_lt_top.ne |>.mono_set Ioc_subset_Icc_self) ?_ ?_
      · intro n
        exact ((htail_int ((n + 1 : ℕ) : ℝ) (by exact_mod_cast Nat.succ_pos n)).mono_set
          (by rw [uIcc_of_le ht.2, uIcc_of_le ht0.le]; exact Icc_subset_Icc ht.1 le_rfl)).1.aestronglyMeasurable
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        have hτ_cc : τ ∈ Icc 0 t0 := ⟨ht.1.trans hτ.1.le, hτ.2⟩
        have hnn : 0 ≤ tail ((n + 1 : ℕ) : ℝ) τ := by
          rw [htail_eq _ (by exact_mod_cast Nat.succ_pos n) τ hτ_cc]
          exact setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc).compl
            fun p _ => mul_nonneg (weightPsi_pos p).le (sq_nonneg _)
        rw [Real.norm_of_nonneg hnn]
        have hle : tail ((n + 1 : ℕ) : ℝ) τ ≤ E τ := by
          dsimp only [tail]
          have hpos : 0 ≤ ∫ p in Icc (-(((n + 1 : ℕ) : ℝ) / 4)) (((n + 1 : ℕ) : ℝ) / 4) ×ˢ
              Icc (-(((n + 1 : ℕ) : ℝ) / 4)) (((n + 1 : ℕ) : ℝ) / 4), weightPsi p * w τ p ^ 2 :=
            setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc)
              fun p _ => mul_nonneg (weightPsi_pos p).le (sq_nonneg _)
          linarith
        exact hle.trans (hw_L2 τ hτ_cc).2
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        have hτ_cc : τ ∈ Icc 0 t0 := ⟨ht.1.trans hτ.1.le, hτ.2⟩
        have hbox_tend : Tendsto (fun n : ℕ =>
            ∫ p in Icc (-(((n + 1 : ℕ) : ℝ) / 4)) (((n + 1 : ℕ) : ℝ) / 4) ×ˢ
              Icc (-(((n + 1 : ℕ) : ℝ) / 4)) (((n + 1 : ℕ) : ℝ) / 4),
              weightPsi p * w τ p ^ 2) atTop (𝓝 (E τ)) := by
          have heq' : ∀ n : ℕ,
              ∫ p in Icc (-(((n + 1 : ℕ) : ℝ) / 4)) (((n + 1 : ℕ) : ℝ) / 4) ×ˢ
                Icc (-(((n + 1 : ℕ) : ℝ) / 4)) (((n + 1 : ℕ) : ℝ) / 4),
                weightPsi p * w τ p ^ 2 =
              ∫ p : ℝ × ℝ, (Icc (-(((n + 1 : ℕ) : ℝ) / 4)) (((n + 1 : ℕ) : ℝ) / 4) ×ˢ
                Icc (-(((n + 1 : ℕ) : ℝ) / 4)) (((n + 1 : ℕ) : ℝ) / 4)).indicator
                (fun p => weightPsi p * w τ p ^ 2) p := fun n =>
            (integral_indicator (measurableSet_Icc.prod measurableSet_Icc)).symm
          simp_rw [heq']
          refine tendsto_integral_of_dominated_convergence (fun p => weightPsi p * w τ p ^ 2) ?_
            (hw_L2 τ hτ_cc).1 ?_ ?_
          · intro n
            exact (weightPsi_contDiff.continuous.mul ((hw_slice τ hτ_cc).continuous.pow 2)).aestronglyMeasurable.indicator
              (measurableSet_Icc.prod measurableSet_Icc)
          · intro n
            refine Eventually.of_forall fun p => ?_
            rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => mul_nonneg (weightPsi_pos _).le (sq_nonneg _)) _)]
            exact indicator_le_self' (fun _ _ => mul_nonneg (weightPsi_pos _).le (sq_nonneg _)) p
          · refine Eventually.of_forall fun p => ?_
            have hev : ∀ᶠ n : ℕ in atTop,
                (Icc (-(((n + 1 : ℕ) : ℝ) / 4)) (((n + 1 : ℕ) : ℝ) / 4) ×ˢ
                  Icc (-(((n + 1 : ℕ) : ℝ) / 4)) (((n + 1 : ℕ) : ℝ) / 4)).indicator
                  (fun q => weightPsi q * w τ q ^ 2) p = weightPsi p * w τ p ^ 2 := by
              obtain ⟨N, hN⟩ := exists_nat_gt (4 * ‖p‖)
              filter_upwards [eventually_ge_atTop N] with n hn
              have hlt : 4 * ‖p‖ < ((n + 1 : ℕ) : ℝ) :=
                lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
              have hp1 : |p.1| ≤ ‖p‖ := le_max_left _ _
              have hp2 : |p.2| ≤ ‖p‖ := le_max_right _ _
              have hmem : p ∈ Icc (-(((n + 1 : ℕ) : ℝ) / 4)) (((n + 1 : ℕ) : ℝ) / 4) ×ˢ
                  Icc (-(((n + 1 : ℕ) : ℝ) / 4)) (((n + 1 : ℕ) : ℝ) / 4) :=
                ⟨abs_le.mp (hp1.trans (by linarith)), abs_le.mp (hp2.trans (by linarith))⟩
              exact indicator_of_mem hmem _
            exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
        have hsub := tendsto_const_nhds (x := E τ) |>.sub hbox_tend
        simpa [tail, sub_self] using hsub
    have hR_tend : Tendsto (fun n : ℕ =>
        E0 + t0 * η ^ 2 + K_gr * (∫ τ in t..t0, E τ) +
          C_tail * (∫ τ in t..t0, tail ((n + 1 : ℕ) : ℝ) τ))
        atTop (𝓝 (E0 + t0 * η ^ 2 + K_gr * (∫ τ in t..t0, E τ) + C_tail * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul htail_zero)
    rw [mul_zero, add_zero] at hR_tend
    exact le_of_tendsto_of_tendsto hL_tend hR_tend (Eventually.of_forall fun n =>
      hER_bound ((n + 1 : ℕ) : ℝ) (by exact_mod_cast Nat.succ_pos n) t ht)
  -- Step 4: Conclude via `gronwall_iter_inhom`.
  exact gronwall_iter_inhom ht0.le hM0 (by positivity) hK_gr_nn
    (fun t _ => integral_nonneg fun p => mul_nonneg (weightPsi_pos p).le (sq_nonneg _))
    (fun t ht => (hw_L2 t ht).2)
    (fun t ht => hE_int.mono_set (by rw [uIcc_of_le ht.2, uIcc_of_le ht0.le]; exact Icc_subset_Icc ht.1 le_rfl))
    hE_gron

/-! ### Part 3: Frame uniform convergence & characteristic stability -/

private lemma frob_mul_le_cont (A B : Mat2) : frob (A * B) ≤ frob A * frob B := by
  have h1 : 0 ≤ frob A * frob B := mul_nonneg (frob_nonneg A) (frob_nonneg B)
  rw [← Real.sqrt_sq h1, frob]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, frob_sq, frob_sq]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  nlinarith [sq_nonneg (A 0 0 * B 1 0 - A 0 1 * B 0 0),
    sq_nonneg (A 0 0 * B 1 1 - A 0 1 * B 0 1),
    sq_nonneg (A 1 0 * B 1 0 - A 1 1 * B 0 0),
    sq_nonneg (A 1 0 * B 1 1 - A 1 1 * B 0 1)]

private lemma unif_mul_cont {s : Set ℝ} {fn gn : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {Bf Bg : ℝ}
    (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hf_bd : ∀ t ∈ s, |f t| ≤ Bf) (hg_bd : ∀ t ∈ s, |g t| ≤ Bg)
    (hf : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ s, |fn n t - f t| ≤ ε)
    (hg : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ s, |gn n t - g t| ≤ ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ s, |fn n t * gn n t - f t * g t| ≤ ε := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := hf (min 1 (ε / (2 * (Bg + 1)))) (lt_min one_pos (by positivity))
  obtain ⟨N2, hN2⟩ := hg (ε / (2 * (Bf + 1))) (by positivity)
  refine ⟨max N1 N2, fun n hn t ht => ?_⟩
  have h1 := hN1 n ((le_max_left _ _).trans hn) t ht
  have h2 := hN2 n ((le_max_right _ _).trans hn) t ht
  have hfn_bd : |fn n t| ≤ Bf + 1 := by
    have := abs_sub_abs_le_abs_sub (fn n t) (f t)
    linarith [hf_bd t ht, h1.trans (min_le_left _ _)]
  have hfac : fn n t * gn n t - f t * g t = fn n t * (gn n t - g t) + (fn n t - f t) * g t := by ring
  rw [hfac]
  calc |fn n t * (gn n t - g t) + (fn n t - f t) * g t|
      ≤ |fn n t| * |gn n t - g t| + |fn n t - f t| * |g t| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ (Bf + 1) * (ε / (2 * (Bf + 1))) + (ε / (2 * (Bg + 1))) * (Bg + 1) :=
        add_le_add (mul_le_mul hfn_bd h2 (abs_nonneg _) (by positivity))
          (mul_le_mul (h1.trans (min_le_right _ _)) ((hg_bd t ht).trans (by linarith)) (abs_nonneg _) (by positivity))
    _ = ε := by
        have h1' : Bf + 1 ≠ 0 := by linarith
        have h2' : Bg + 1 ≠ 0 := by linarith
        field_simp [h1', h2']; ring

private lemma unif_div_cont {s : Set ℝ} {fn gn : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {Bf mg : ℝ}
    (hBf : 0 ≤ Bf) (hmg : 0 < mg)
    (hf_bd : ∀ t ∈ s, |f t| ≤ Bf) (hg_lo : ∀ t ∈ s, mg ≤ g t)
    (hf : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ s, |fn n t - f t| ≤ ε)
    (hg : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ s, |gn n t - g t| ≤ ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ s, |fn n t / gn n t - f t / g t| ≤ ε := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := hf (ε * mg / 4) (by positivity)
  obtain ⟨N2, hN2⟩ := hg (min (mg / 2) (ε * mg ^ 2 / (4 * (Bf + 1)))) (lt_min (by positivity) (by positivity))
  refine ⟨max N1 N2, fun n hn t ht => ?_⟩
  have h1 := hN1 n ((le_max_left _ _).trans hn) t ht
  have h2 := hN2 n ((le_max_right _ _).trans hn) t ht
  have hg_pos : 0 < g t := lt_of_lt_of_le hmg (hg_lo t ht)
  have hgn_lo : mg / 2 ≤ gn n t := by
    have := (abs_le.mp (h2.trans (min_le_left _ _))).1
    linarith [hg_lo t ht]
  have hgn_pos : 0 < gn n t := lt_of_lt_of_le (by positivity) hgn_lo
  have hfac : fn n t / gn n t - f t / g t = ((fn n t - f t) * g t - f t * (gn n t - g t)) / (gn n t * g t) := by
    field_simp [hgn_pos.ne', hg_pos.ne']; ring
  rw [hfac, abs_div, abs_of_pos (mul_pos hgn_pos hg_pos)]
  have hnum : |(fn n t - f t) * g t - f t * (gn n t - g t)| ≤
      |fn n t - f t| * g t + Bf * |gn n t - g t| := by
    calc |(fn n t - f t) * g t - f t * (gn n t - g t)|
        ≤ |(fn n t - f t) * g t| + |f t * (gn n t - g t)| := abs_sub _ _
      _ = |fn n t - f t| * g t + |f t| * |gn n t - g t| := by rw [abs_mul, abs_mul, abs_of_pos hg_pos]
      _ ≤ |fn n t - f t| * g t + Bf * |gn n t - g t| :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (hf_bd t ht) (abs_nonneg _))
  have ht1 : |fn n t - f t| * g t / (gn n t * g t) ≤ ε / 2 := by
    rw [mul_div_mul_right _ _ hg_pos.ne', div_le_iff₀ hgn_pos]
    calc |fn n t - f t| ≤ ε * mg / 4 := h1
      _ = (ε / 2) * (mg / 2) := by ring
      _ ≤ (ε / 2) * gn n t := mul_le_mul_of_nonneg_left hgn_lo (by positivity)
  have ht2 : Bf * |gn n t - g t| / (gn n t * g t) ≤ ε / 2 := by
    rw [div_le_iff₀ (mul_pos hgn_pos hg_pos)]
    have hden : mg ^ 2 / 2 ≤ gn n t * g t := by
      calc mg ^ 2 / 2 = (mg / 2) * mg := by ring
        _ ≤ gn n t * g t := mul_le_mul hgn_lo (hg_lo t ht) hmg.le hgn_pos.le
    calc Bf * |gn n t - g t| ≤ (Bf + 1) * (ε * mg ^ 2 / (4 * (Bf + 1))) :=
          mul_le_mul (by linarith) (h2.trans (min_le_right _ _)) (abs_nonneg _) (by positivity)
      _ = (ε / 2) * (mg ^ 2 / 2) := by
          have hBf1 : Bf + 1 ≠ 0 := by linarith
          field_simp [hBf1]; ring
      _ ≤ (ε / 2) * (gn n t * g t) := mul_le_mul_of_nonneg_left hden (by positivity)
  calc |(fn n t - f t) * g t - f t * (gn n t - g t)| / (gn n t * g t)
      ≤ (|fn n t - f t| * g t + Bf * |gn n t - g t|) / (gn n t * g t) :=
        div_le_div_of_nonneg_right hnum (mul_pos hgn_pos hg_pos).le
    _ = |fn n t - f t| * g t / (gn n t * g t) + Bf * |gn n t - g t| / (gn n t * g t) := add_div _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add ht1 ht2
    _ = ε := add_halves ε

private lemma unif_add_cont {s : Set ℝ} {fn gn : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hf : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ s, |fn n t - f t| ≤ ε)
    (hg : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ s, |gn n t - g t| ≤ ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ s, |(fn n t + gn n t) - (f t + g t)| ≤ ε := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := hf (ε / 2) (by positivity)
  obtain ⟨N2, hN2⟩ := hg (ε / 2) (by positivity)
  refine ⟨max N1 N2, fun n hn t ht => ?_⟩
  have h1 := hN1 n ((le_max_left _ _).trans hn) t ht
  have h2 := hN2 n ((le_max_right _ _).trans hn) t ht
  calc |(fn n t + gn n t) - (f t + g t)| = |(fn n t - f t) + (gn n t - g t)| := by ring_nf
    _ ≤ |fn n t - f t| + |gn n t - g t| := abs_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := add_halves ε

/-- Uniform convergence of the linear flow `F_n → F` and all frame quantities
`g, R, ν, s, χ, b_*` on `[0, T]` from uniform convergence `M_n → M`. -/
lemma frame_unif_tendsto {K : OldConsts} {τ : ℝ} {lv : Level} (hT : 0 < lv.T) (hH : 0 < lv.H)
    {hn : ℕ → StripInput} {h : StripInput}
    (holdn : ∀ n, OldHyp K τ lv (hn n).M (hn n).F (hn n).b0)
    (hold : OldHyp K τ lv h.M h.F h.b0)
    (hM : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, frob ((hn n).M t - h.M t) ≤ ε) :
    (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, frob ((hn n).F t - h.F t) ≤ ε) ∧
    (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |Frame.g (hn n).F t - Frame.g h.F t| ≤ ε) ∧
    (∀ ε > 0, ∃ N, ∀ n ≥ N, |lv.R (hn n).F - lv.R h.F| ≤ ε) ∧
    (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |lv.nu (hn n).F t - lv.nu h.F t| ≤ ε) ∧
    (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |lv.s (hn n).F t - lv.s h.F t| ≤ ε) ∧
    (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |Frame.chi (hn n).M (hn n).F t - Frame.chi h.M h.F t| ≤ ε) ∧
    (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |Frame.bStar (hn n).M (hn n).F t - Frame.bStar h.M h.F t| ≤ ε) := by
  have hT_nn : 0 ≤ lv.T := hT.le
  have hF_cont : ContinuousOn h.F (Icc 0 lv.T) :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => fun _ ht => (hold.flow.entry ht i j).continuousWithinAt
  have hFn_cont : ∀ n, ContinuousOn (hn n).F (Icc 0 lv.T) := fun n =>
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => fun _ ht => ((holdn n).flow.entry ht i j).continuousWithinAt
  have hfrob_cont : ∀ {A : ℝ → Mat2}, ContinuousOn A (Icc 0 lv.T) → ContinuousOn (fun t => frob (A t)) (Icc 0 lv.T) := by
    intro A hA; unfold frob
    exact (((((continuousOn_entry hA 0 0).pow 2).add ((continuousOn_entry hA 0 1).pow 2)).add
      ((continuousOn_entry hA 1 0).pow 2)).add ((continuousOn_entry hA 1 1).pow 2)).sqrt
  have hcb : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 lv.T) → ∃ B ≥ (0 : ℝ), ∀ t ∈ Icc 0 lv.T, |f t| ≤ B := by
    intro f hf
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT_nn) hf.abs
    exact ⟨max 0 |f t₀|, le_max_left _ _, fun t ht => (ht₀ ht).trans (le_max_right _ _)⟩
  -- Step 1: `F_n → F` uniformly on `[0, T]` via `d/ds (exp(-K s) frob(Fn s - F s)²) ≤ (δ * BF)²`.
  obtain ⟨BM, hBM_nn, hBM⟩ := hcb (hfrob_cont hold.cont)
  obtain ⟨BF, hBF_nn, hBF⟩ := hcb (hfrob_cont hF_cont)
  have hMbd' : ∀ t ∈ Icc 0 lv.T, frob (h.M t) ≤ BM := fun t ht => by
    have := hBM t ht; rwa [abs_of_nonneg (frob_nonneg _)] at this
  have hFbd' : ∀ t ∈ Icc 0 lv.T, frob (h.F t) ≤ BF := fun t ht => by
    have := hBF t ht; rwa [abs_of_nonneg (frob_nonneg _)] at this
  have hF_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, frob ((hn n).F t - h.F t) ≤ ε := by
    intro ε hε
    let K_f : ℝ := 2 * (BM + 1) + 1
    have hKf_pos : 0 < K_f := by dsimp only [K_f]; linarith
    let C_f : ℝ := (BF + 1) * √((lv.T + 1) * exp (K_f * lv.T))
    have hCf_pos : 0 < C_f := by dsimp only [C_f]; positivity
    let δ : ℝ := ε / C_f
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨N0, hN0⟩ := hM 1 one_pos
    obtain ⟨N1, hN1⟩ := hM δ hδ_pos
    refine ⟨max N0 N1, fun n hn' t ht => ?_⟩
    have hn0 : N0 ≤ n := (le_max_left _ _).trans hn'
    have hn1 : N1 ≤ n := (le_max_right _ _).trans hn'
    have hMnb : ∀ s ∈ Icc 0 lv.T, frob ((hn n).M s) ≤ BM + 1 := fun s hs => by
      have e : (hn n).M s = ((hn n).M s - h.M s) + h.M s := by abel
      rw [e]; exact (frob_add_le _ _).trans (by linarith [hN0 n hn0 s hs, hMbd' s hs])
    let D : ℝ → Mat2 := fun s => (hn n).F s - h.F s
    let ψ : ℝ → ℝ := fun s => frob (D s) ^ 2
    let φ : ℝ → ℝ := fun s => exp (-K_f * s) * ψ s - (δ * BF) ^ 2 * s
    have hD_entry : ∀ s ∈ Icc 0 lv.T, ∀ i j : Fin 2,
        HasDerivWithinAt (fun u => D u i j)
          (((hn n).M s * D s + ((hn n).M s - h.M s) * h.F s) i j) (Icc 0 lv.T) s := by
      intro s hs i j
      have h1 := ((holdn n).flow.entry hs i j).sub (hold.flow.entry hs i j)
      have heq : ((hn n).M s i 0 * (hn n).F s 0 j + (hn n).M s i 1 * (hn n).F s 1 j) -
          (h.M s i 0 * h.F s 0 j + h.M s i 1 * h.F s 1 j) =
          ((hn n).M s * D s + ((hn n).M s - h.M s) * h.F s) i j := by
        simp only [D, Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two]; ring
      rwa [heq] at h1
    have hψ_der : ∀ s ∈ Icc 0 lv.T,
        HasDerivWithinAt ψ
          (2 * (D s 0 0 * ((hn n).M s * D s + ((hn n).M s - h.M s) * h.F s) 0 0 +
                D s 0 1 * ((hn n).M s * D s + ((hn n).M s - h.M s) * h.F s) 0 1 +
                D s 1 0 * ((hn n).M s * D s + ((hn n).M s - h.M s) * h.F s) 1 0 +
                D s 1 1 * ((hn n).M s * D s + ((hn n).M s - h.M s) * h.F s) 1 1)) (Icc 0 lv.T) s := by
      intro s hs
      have hsq : ∀ i j : Fin 2, HasDerivWithinAt (fun u => D u i j ^ 2)
          (2 * D s i j * ((hn n).M s * D s + ((hn n).M s - h.M s) * h.F s) i j) (Icc 0 lv.T) s := by
        intro i j
        convert (hD_entry s hs i j).mul (hD_entry s hs i j) using 1
        · ext u; simp [sq]
        · ring
      have hsum := (((hsq 0 0).add (hsq 0 1)).add (hsq 1 0)).add (hsq 1 1)
      convert hsum using 1
      · ext u; exact frob_sq (D u)
      · ring
    have hinner : ∀ A B : Mat2,
        A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 1 0 * B 1 0 + A 1 1 * B 1 1 ≤ frob A * frob B := fun A B => by
      have hsq : (A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 1 0 * B 1 0 + A 1 1 * B 1 1) ^ 2 ≤
          (frob A * frob B) ^ 2 := by
        rw [mul_pow, frob_sq, frob_sq]
        nlinarith [sq_nonneg (A 0 0 * B 0 1 - A 0 1 * B 0 0),
          sq_nonneg (A 0 0 * B 1 0 - A 1 0 * B 0 0),
          sq_nonneg (A 0 0 * B 1 1 - A 1 1 * B 0 0),
          sq_nonneg (A 0 1 * B 1 0 - A 1 0 * B 0 1),
          sq_nonneg (A 0 1 * B 1 1 - A 1 1 * B 0 1),
          sq_nonneg (A 1 0 * B 1 1 - A 1 1 * B 1 0)]
      exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (mul_nonneg (frob_nonneg A) (frob_nonneg B)))
    have hφ_der : ∀ s ∈ Icc 0 lv.T, ∃ φ', HasDerivWithinAt φ φ' (Icc 0 lv.T) s ∧ φ' ≤ 0 := by
      intro s hs
      have hexp : HasDerivWithinAt (fun u => exp (-K_f * u)) (-K_f * exp (-K_f * s)) (Icc 0 lv.T) s := by
        have h1 : HasDerivAt (fun u => -K_f * u) (-K_f) s := by
          simpa using (hasDerivAt_id s).const_mul (-K_f)
        simpa [mul_comm] using (h1.exp).hasDerivWithinAt
      have hlin : HasDerivWithinAt (fun u => (δ * BF) ^ 2 * u) ((δ * BF) ^ 2) (Icc 0 lv.T) s := by
        simpa using ((hasDerivAt_id s).const_mul ((δ * BF) ^ 2)).hasDerivWithinAt
      have hcomb := (hexp.mul (hψ_der s hs)).sub hlin
      refine ⟨_, hcomb, ?_⟩
      set Bmat : Mat2 := (hn n).M s * D s + ((hn n).M s - h.M s) * h.F s
      have hBmat : frob Bmat ≤ (BM + 1) * frob (D s) + δ * BF := by
        refine (frob_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (frob_mul_le_cont _ _).trans
            (mul_le_mul_of_nonneg_right (hMnb s hs) (frob_nonneg _))
        · exact (frob_mul_le_cont _ _).trans
            (mul_le_mul (hN1 n hn1 s hs) (hFbd' s hs) (frob_nonneg _) hδ_pos.le)
      have h1 : 2 * (D s 0 0 * Bmat 0 0 + D s 0 1 * Bmat 0 1 + D s 1 0 * Bmat 1 0 + D s 1 1 * Bmat 1 1) ≤
          K_f * ψ s + (δ * BF) ^ 2 := by
        have hi := hinner (D s) Bmat
        have h2 : 2 * frob (D s) * frob Bmat ≤ 2 * (BM + 1) * frob (D s) ^ 2 + 2 * frob (D s) * (δ * BF) := by
          nlinarith [frob_nonneg (D s), hBmat]
        have h3 : 2 * frob (D s) * (δ * BF) ≤ frob (D s) ^ 2 + (δ * BF) ^ 2 := by
          nlinarith [sq_nonneg (frob (D s) - δ * BF)]
        dsimp only [K_f, ψ]; nlinarith
      have hexp_le1 : exp (-K_f * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hs.1])
      have hexp_nn : 0 ≤ exp (-K_f * s) := (exp_pos _).le
      nlinarith [sq_nonneg (δ * BF)]
    have hφ_anti : AntitoneOn φ (Icc 0 lv.T) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 lv.T)
      · intro s hs; exact (hφ_der s hs).choose_spec.1.continuousWithinAt
      · intro s hs
        have hs_int : s ∈ Ioo 0 lv.T := by rwa [interior_Icc] at hs
        have hd := (hφ_der s (Ioo_subset_Icc_self hs_int)).choose_spec.1
        exact (hd.hasDerivAt (Icc_mem_nhds hs_int.1 hs_int.2)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs_int : s ∈ Ioo 0 lv.T := by rwa [interior_Icc] at hs
        have hd := (hφ_der s (Ioo_subset_Icc_self hs_int)).choose_spec.1
        rw [(hd.hasDerivAt (Icc_mem_nhds hs_int.1 hs_int.2)).deriv]
        exact (hφ_der s (Ioo_subset_Icc_self hs_int)).choose_spec.2
    have hφ0 : φ 0 = 0 := by
      simp [φ, ψ, D, (holdn n).flow.init, hold.flow.init, frob]
    have hφt : φ t ≤ 0 := hφ0 ▸ hφ_anti (left_mem_Icc.2 hT_nn) ht ht.1
    have hψ_le : ψ t ≤ (δ * BF) ^ 2 * t * exp (K_f * t) := by
      have h1 : exp (-K_f * t) * ψ t ≤ (δ * BF) ^ 2 * t := by dsimp only [φ] at hφt; linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (exp_pos (K_f * t)).le
      have hcan : exp (K_f * t) * (exp (-K_f * t) * ψ t) = ψ t := by
        rw [← mul_assoc, ← exp_add]; ring_nf; simp
      rw [hcan] at hmul; linarith
    have hsq_le : frob (D t) ^ 2 ≤ ε ^ 2 := by
      have hC_sq : C_f ^ 2 = (BF + 1) ^ 2 * ((lv.T + 1) * exp (K_f * lv.T)) := by
        dsimp only [C_f]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h1 : t * exp (K_f * t) ≤ (lv.T + 1) * exp (K_f * lv.T) :=
        mul_le_mul (by linarith [ht.2]) (exp_le_exp.2 (by nlinarith [ht.2])) (exp_pos _).le (by linarith [hT])
      have h2 : (δ * BF) ^ 2 ≤ (δ * (BF + 1)) ^ 2 := by
        have hle : δ * BF ≤ δ * (BF + 1) := by nlinarith
        exact pow_le_pow_left₀ (by positivity) hle 2
      calc frob (D t) ^ 2 = ψ t := rfl
        _ ≤ (δ * BF) ^ 2 * (t * exp (K_f * t)) := by linarith
        _ ≤ (δ * (BF + 1)) ^ 2 * ((lv.T + 1) * exp (K_f * lv.T)) :=
            mul_le_mul h2 h1 (mul_nonneg ht.1 (exp_pos _).le) (sq_nonneg _)
        _ = δ ^ 2 * C_f ^ 2 := by rw [hC_sq]; ring
        _ = ε ^ 2 := by dsimp only [δ]; field_simp [hCf_pos.ne']
    nlinarith [frob_nonneg (D t), hε, hsq_le]
  -- Step 2: `g_n → g`, `R_n → R`, `ν_n → ν`, `s_n → s`
  have hg_lip : ∀ A B : Mat2, |√(A 0 0 ^ 2 + A 1 0 ^ 2) - √(B 0 0 ^ 2 + B 1 0 ^ 2)| ≤ frob (A - B) := by
    intro A B
    have htri : ∀ a₁ a₂ b₁ b₂ : ℝ, |√(a₁ ^ 2 + a₂ ^ 2) - √(b₁ ^ 2 + b₂ ^ 2)| ≤ √((a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2) := by
      intro a₁ a₂ b₁ b₂
      have hcs : a₁ * b₁ + a₂ * b₂ ≤ √(a₁ ^ 2 + a₂ ^ 2) * √(b₁ ^ 2 + b₂ ^ 2) := by
        rw [← Real.sqrt_mul (add_nonneg (sq_nonneg a₁) (sq_nonneg a₂))]
        refine (le_abs_self _).trans (Real.le_sqrt_of_sq_le ?_)
        nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁), sq_abs (a₁ * b₁ + a₂ * b₂)]
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      rw [sub_sq, Real.sq_sqrt (add_nonneg (sq_nonneg a₁) (sq_nonneg a₂)),
        Real.sq_sqrt (add_nonneg (sq_nonneg b₁) (sq_nonneg b₂))]
      nlinarith
    refine (htri (A 0 0) (A 1 0) (B 0 0) (B 1 0)).trans ?_
    unfold frob
    apply Real.sqrt_le_sqrt
    simp only [Matrix.sub_apply]
    nlinarith [sq_nonneg (A 0 1 - B 0 1), sq_nonneg (A 1 1 - B 1 1)]
  have hg_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |Frame.g (hn n).F t - Frame.g h.F t| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hF_unif ε hε
    exact ⟨N, fun n hn' t ht => (hg_lip ((hn n).F t) (h.F t)).trans (hN n hn' t ht)⟩
  have hR_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, |lv.R (hn n).F - lv.R h.F| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hg_unif ε hε
    exact ⟨N, fun n hn' => hN n hn' lv.T (right_mem_Icc.2 hT_nn)⟩
  have hg_cont : ContinuousOn (Frame.g h.F) (Icc 0 lv.T) :=
    (((continuousOn_entry hF_cont 0 0).pow 2).add ((continuousOn_entry hF_cont 1 0).pow 2)).sqrt
  have hgn_cont : ∀ n, ContinuousOn (Frame.g (hn n).F) (Icc 0 lv.T) := fun n =>
    (((continuousOn_entry (hFn_cont n) 0 0).pow 2).add ((continuousOn_entry (hFn_cont n) 1 0).pow 2)).sqrt
  obtain ⟨gm, hgm_pos, hgm⟩ : ∃ m > 0, ∀ t ∈ Icc 0 lv.T, m ≤ Frame.g h.F t := by
    obtain ⟨t₀, ht₀_mem, ht₀⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT_nn) hg_cont
    exact ⟨Frame.g h.F t₀, hold.flow.g_pos hold.trace ht₀_mem, fun t ht => ht₀ ht⟩
  obtain ⟨gM, hgM_nn, hgM⟩ := hcb hg_cont
  have hR_pos : 0 < lv.R h.F := hold.flow.g_pos hold.trace (right_mem_Icc.2 hT_nn)
  have hnu_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |lv.nu (hn n).F t - lv.nu h.F t| ≤ ε :=
    unif_div_cont (mul_nonneg hH.le hgM_nn) hR_pos
      (fun t ht => by rw [abs_mul, abs_of_pos hH]; exact mul_le_mul_of_nonneg_left (hgM t ht) hH.le)
      (fun _ _ => le_rfl)
      (fun ε hε => by
        obtain ⟨N, hN⟩ := hg_unif (ε / lv.H) (by positivity)
        exact ⟨N, fun n hn' t ht => by
          rw [← mul_sub, abs_mul, abs_of_pos hH]
          exact (mul_le_mul_of_nonneg_left (hN n hn' t ht) hH.le).trans_eq (mul_div_cancel₀ _ hH.ne')⟩)
      (fun ε hε => by obtain ⟨N, hN⟩ := hR_unif ε hε; exact ⟨N, fun n hn' _ _ => hN n hn'⟩)
  have hs_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |lv.s (hn n).F t - lv.s h.F t| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hnu_unif (ε / lv.T) (by positivity)
    have hnu_cont : ContinuousOn (lv.nu h.F) (Icc 0 lv.T) := (continuousOn_const.mul hg_cont).div_const _
    have hnun_cont : ∀ n, ContinuousOn (lv.nu (hn n).F) (Icc 0 lv.T) := fun n =>
      (continuousOn_const.mul (hgn_cont n)).div_const _
    refine ⟨N, fun n hn' t ht => ?_⟩
    unfold Level.s
    have hi1 : IntervalIntegrable (lv.nu (hn n).F) volume t lv.T :=
      ((hnun_cont n).mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2
    have hi2 : IntervalIntegrable (lv.nu h.F) volume t lv.T :=
      (hnu_cont.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2
    have heq : (-∫ u in t..lv.T, lv.nu (hn n).F u) - (-∫ u in t..lv.T, lv.nu h.F u) =
        -(∫ u in t..lv.T, (lv.nu (hn n).F u - lv.nu h.F u)) := by
      rw [intervalIntegral.integral_sub hi1 hi2]; ring
    rw [heq, abs_neg]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := lv.T)
      (f := fun u => lv.nu (hn n).F u - lv.nu h.F u) (C := ε / lv.T) (fun u hu => by
        rw [Real.norm_eq_abs]
        rw [uIoc_of_le ht.2] at hu
        exact hN n hn' u ⟨ht.1.trans hu.1.le, hu.2⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.2)] at hbd
    exact hbd.trans ((mul_le_mul_of_nonneg_left (by linarith [ht.1]) (by positivity)).trans_eq (div_mul_cancel₀ _ hT.ne'))
  -- Step 3: Entrywise convergence of `e_n → e`, `M_n → M`, hence `chi_n → chi` and `bStar_n → bStar`.
  have hM_entry : ∀ i j : Fin 2, ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |(hn n).M t i j - h.M t i j| ≤ ε := fun i j ε hε => by
    obtain ⟨N, hN⟩ := hM ε hε
    refine ⟨N, fun n hn' t ht => ?_⟩
    have h1 : |(hn n).M t i j - h.M t i j| ≤ frob ((hn n).M t - h.M t) := by
      rw [← Matrix.sub_apply, frob, ← Real.sqrt_sq (abs_nonneg _), sq_abs]
      apply Real.sqrt_le_sqrt
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
        nlinarith [sq_nonneg (((hn n).M t - h.M t) 0 0), sq_nonneg (((hn n).M t - h.M t) 0 1),
          sq_nonneg (((hn n).M t - h.M t) 1 0), sq_nonneg (((hn n).M t - h.M t) 1 1)]
    exact h1.trans (hN n hn' t ht)
  have hF_entry : ∀ i j : Fin 2, ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |(hn n).F t i j - h.F t i j| ≤ ε := fun i j ε hε => by
    obtain ⟨N, hN⟩ := hF_unif ε hε
    refine ⟨N, fun n hn' t ht => ?_⟩
    have h1 : |(hn n).F t i j - h.F t i j| ≤ frob ((hn n).F t - h.F t) := by
      rw [← Matrix.sub_apply, frob, ← Real.sqrt_sq (abs_nonneg _), sq_abs]
      apply Real.sqrt_le_sqrt
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
        nlinarith [sq_nonneg (((hn n).F t - h.F t) 0 0), sq_nonneg (((hn n).F t - h.F t) 0 1),
          sq_nonneg (((hn n).F t - h.F t) 1 0), sq_nonneg (((hn n).F t - h.F t) 1 1)]
    exact h1.trans (hN n hn' t ht)
  have he_unif : ∀ i : Fin 2, ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |Frame.e (hn n).F t i - Frame.e h.F t i| ≤ ε := fun i => by
    have hFi_bd : ∀ t ∈ Icc 0 lv.T, |h.F t i 0| ≤ BF := fun t ht => by
      have h1 : |h.F t i 0| ≤ frob (h.F t) := by
        rw [frob, ← Real.sqrt_sq (abs_nonneg _), sq_abs]
        apply Real.sqrt_le_sqrt
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
          nlinarith [sq_nonneg (h.F t 0 0), sq_nonneg (h.F t 0 1), sq_nonneg (h.F t 1 0), sq_nonneg (h.F t 1 1)]
      have h2 := hBF t ht; rw [abs_of_nonneg (frob_nonneg _)] at h2; linarith
    have heq : ∀ (F : ℝ → Mat2) (t : ℝ), Frame.e F t i = F t i 0 / Frame.g F t := fun F t => by
      fin_cases i <;> rfl
    simp_rw [heq]
    exact unif_div_cont hBF_nn hgm_pos hFi_bd hgm (hF_entry i 0) hg_unif
  have he_bd : ∀ i : Fin 2, ∀ t ∈ Icc 0 lv.T, |Frame.e h.F t i| ≤ 1 := fun i t ht => by
    have hg_pos : 0 < Frame.g h.F t := hold.flow.g_pos hold.trace ht
    have h1 : |h.F t i 0| ≤ Frame.g h.F t := by
      unfold Frame.g
      rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
      apply Real.sqrt_le_sqrt
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
        nlinarith [sq_nonneg (h.F t 0 0), sq_nonneg (h.F t 1 0)]
    have heq : Frame.e h.F t i = h.F t i 0 / Frame.g h.F t := by fin_cases i <;> rfl
    rw [heq, abs_div, abs_of_pos hg_pos, div_le_one hg_pos]; exact h1
  have hM_bd : ∀ i j : Fin 2, ∀ t ∈ Icc 0 lv.T, |h.M t i j| ≤ BM := fun i j t ht => by
    have h1 : |h.M t i j| ≤ frob (h.M t) := by
      rw [frob, ← Real.sqrt_sq (abs_nonneg _), sq_abs]
      apply Real.sqrt_le_sqrt
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
        nlinarith [sq_nonneg (h.M t 0 0), sq_nonneg (h.M t 0 1), sq_nonneg (h.M t 1 0), sq_nonneg (h.M t 1 1)]
    have h2 := hBM t ht; rw [abs_of_nonneg (frob_nonneg _)] at h2; linarith
  have htriple : ∀ i j k : Fin 2,
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
        |Frame.e (hn n).F t i * ((hn n).M t j k * Frame.e (hn n).F t k) -
          Frame.e h.F t i * (h.M t j k * Frame.e h.F t k)| ≤ ε := fun i j k => by
    have hMk : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
        |(hn n).M t j k * Frame.e (hn n).F t k - h.M t j k * Frame.e h.F t k| ≤ ε :=
      unif_mul_cont hBM_nn zero_le_one (hM_bd j k) (he_bd k) (hM_entry j k) (he_unif k)
    refine unif_mul_cont zero_le_one hBM_nn (he_bd i) (fun t ht => by
      rw [abs_mul]; exact (mul_le_mul (hM_bd j k t ht) (he_bd k t ht) (abs_nonneg _) hBM_nn).trans_eq (mul_one _))
      (he_unif i) hMk
  have hchi_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |Frame.chi (hn n).M (hn n).F t - Frame.chi h.M h.F t| ≤ ε := by
    have hchi_eq : ∀ (M F : ℝ → Mat2) (t : ℝ),
        Frame.chi M F t =
          (Frame.e F t 0 * (M t 0 0 * Frame.e F t 0) + Frame.e F t 0 * (M t 0 1 * Frame.e F t 1)) +
          (Frame.e F t 1 * (M t 1 0 * Frame.e F t 0) + Frame.e F t 1 * (M t 1 1 * Frame.e F t 1)) := by
      intro M F t; unfold Frame.chi
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    simp_rw [hchi_eq]
    exact unif_add_cont (unif_add_cont (htriple 0 0 0) (htriple 0 0 1))
      (unif_add_cont (htriple 1 1 0) (htriple 1 1 1))
  have hbStar_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |Frame.bStar (hn n).M (hn n).F t - Frame.bStar h.M h.F t| ≤ ε := by
    have hneg_unif : ∀ {fn : ℕ → ℝ → ℝ} {f : ℝ → ℝ},
        (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |fn n t - f t| ≤ ε) →
        ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |(-fn n t) - (-f t)| ≤ ε := by
      intro fn f hf ε hε
      obtain ⟨N, hN⟩ := hf ε hε
      exact ⟨N, fun n hn' t ht => by rw [neg_sub_neg, abs_sub_comm]; exact hN n hn' t ht⟩
    have htriple2 : ∀ i j k : Fin 2,
        ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
          |Frame.e (hn n).F t i * ((hn n).M t j k * Frame.e (hn n).F t (if k = 0 then 1 else 0)) -
            Frame.e h.F t i * (h.M t j k * Frame.e h.F t (if k = 0 then 1 else 0))| ≤ ε := fun i j k => by
      let k' : Fin 2 := if k = 0 then 1 else 0
      have hMk : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
          |(hn n).M t j k * Frame.e (hn n).F t k' - h.M t j k * Frame.e h.F t k'| ≤ ε :=
        unif_mul_cont hBM_nn zero_le_one (hM_bd j k) (he_bd k') (hM_entry j k) (he_unif k')
      exact unif_mul_cont zero_le_one hBM_nn (he_bd i) (fun t ht => by
        rw [abs_mul]; exact (mul_le_mul (hM_bd j k t ht) (he_bd k' t ht) (abs_nonneg _) hBM_nn).trans_eq (mul_one _))
        (he_unif i) hMk
    have hbS_eq : ∀ (M F : ℝ → Mat2) (t : ℝ),
        Frame.bStar M F t =
          ((- (Frame.e F t 0 * (M t 0 0 * Frame.e F t 1)) + Frame.e F t 0 * (M t 0 1 * Frame.e F t 0)) +
           (- (Frame.e F t 1 * (M t 1 0 * Frame.e F t 1)) + Frame.e F t 1 * (M t 1 1 * Frame.e F t 0))) +
          ((- (Frame.e F t 1 * (M t 0 0 * Frame.e F t 0)) + -(Frame.e F t 1 * (M t 0 1 * Frame.e F t 1))) +
           (Frame.e F t 0 * (M t 1 0 * Frame.e F t 0) + Frame.e F t 0 * (M t 1 1 * Frame.e F t 1))) := by
      intro M F t; unfold Frame.bStar Frame.ePerp
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    simp_rw [hbS_eq]
    exact unif_add_cont
      (unif_add_cont
        (unif_add_cont (hneg_unif (htriple2 0 0 0)) (htriple2 0 0 1))
        (unif_add_cont (hneg_unif (htriple2 1 1 0)) (htriple2 1 1 1)))
      (unif_add_cont
        (unif_add_cont (hneg_unif (htriple 1 0 0)) (hneg_unif (htriple 1 0 1)))
        (unif_add_cont (htriple 0 1 0) (htriple 0 1 1)))
  exact ⟨hF_unif, hg_unif, hR_unif, hnu_unif, hs_unif, hchi_unif, hbStar_unif⟩

/-- ODE Grönwall stability of characteristics on `[t, t₁]`: if `γ₁, γ₂` solve `γᵢ' = bᵢ(s, γᵢ)`
with `γ₁ t = γ₂ t`, `‖γᵢ s‖ ≤ R'`, `b₁` is `K`-Lipschitz in space, and `‖b₁ - b₂‖ ≤ δ` on
`[t, t₁] × [-R', R']²`, then `‖γ₁ t₁ - γ₂ t₁‖ ≤ δ * (t₁ - t) * exp (K * (t₁ - t))`. -/
lemma char_diff_le_gronwall {t t1 R' K δ : ℝ} (ht : t ≤ t1) (hK : 0 < K) (hδ : 0 ≤ δ)
    {b1 b2 : ℝ → ℝ × ℝ → ℝ × ℝ} {γ1 γ2 : ℝ → ℝ × ℝ}
    (hγ1_cont : ContinuousOn γ1 (Icc t t1)) (hγ2_cont : ContinuousOn γ2 (Icc t t1))
    (hinit : γ1 t = γ2 t)
    (hγ1_der : ∀ s ∈ Ico t t1, HasDerivWithinAt γ1 (b1 s (γ1 s)) (Ici s) s)
    (hγ2_der : ∀ s ∈ Ico t t1, HasDerivWithinAt γ2 (b2 s (γ2 s)) (Ici s) s)
    (hγ2_bd : ∀ s ∈ Icc t t1, ‖γ2 s‖ ≤ R')
    (hb1_lip : ∀ s ∈ Icc t t1, ∀ x y : ℝ × ℝ, ‖b1 s x - b1 s y‖ ≤ K * ‖x - y‖)
    (hclose : ∀ s ∈ Icc t t1, ∀ q : ℝ × ℝ, ‖q‖ ≤ R' → ‖b1 s q - b2 s q‖ ≤ δ) :
    ‖γ1 t1 - γ2 t1‖ ≤ δ * (t1 - t) * exp (K * (t1 - t)) := by
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (a := t) (b := t1)
    (f := fun s => γ1 s - γ2 s) (f' := fun s => b1 s (γ1 s) - b2 s (γ2 s))
    (δ := 0) (K := K) (ε := δ)
    (hγ1_cont.sub hγ2_cont)
    (fun s hs => (hγ1_der s hs).sub (hγ2_der s hs))
    (by rw [hinit, sub_self, norm_zero])
    (fun s hs => by
      have hs_cc : s ∈ Icc t t1 := Ico_subset_Icc_self hs
      have hsplit : b1 s (γ1 s) - b2 s (γ2 s) = (b1 s (γ1 s) - b1 s (γ2 s)) + (b1 s (γ2 s) - b2 s (γ2 s)) := by abel
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add (hb1_lip s hs_cc (γ1 s) (γ2 s))
        (hclose s hs_cc (γ2 s) (hγ2_bd s hs_cc))))
    t1 (right_mem_Icc.mpr ht)
  simp only [gronwallBound, hK.ne', ↓reduceIte, zero_mul, zero_add] at hgron
  -- Elementary bound `(exp (K * Δ) - 1) / K ≤ Δ * exp (K * Δ)` for `Δ ≥ 0, K > 0`
  have hΔ : 0 ≤ t1 - t := sub_nonneg.mpr ht
  have hexp_bound : (exp (K * (t1 - t)) - 1) / K ≤ (t1 - t) * exp (K * (t1 - t)) := by
    rw [div_le_iff₀ hK]
    have h1 : 1 - K * (t1 - t) ≤ exp (-(K * (t1 - t))) := by
      have := add_one_le_exp (-(K * (t1 - t))); linarith
    have hmul := mul_le_mul_of_nonneg_right h1 (exp_pos (K * (t1 - t))).le
    rw [← exp_add, neg_add_cancel, exp_zero] at hmul
    linarith
  calc ‖γ1 t1 - γ2 t1‖ ≤ δ / K * (exp (K * (t1 - t)) - 1) := hgron
    _ = δ * ((exp (K * (t1 - t)) - 1) / K) := by ring
    _ ≤ δ * ((t1 - t) * exp (K * (t1 - t))) := mul_le_mul_of_nonneg_left hexp_bound hδ
    _ = δ * (t1 - t) * exp (K * (t1 - t)) := by ring

/-! ### Part 4: Output convergence wrappers for `A(t)` and `q⁰` -/

/-- **Finite-box Jacobian difference bound for `A(t) = jac (Kd ϱ d (W t)) 0`**:
eliminates the tail term `δ₂ / M²` in `frob_jac_Kd_sub_le_of_band` by horizontally clamping
outside `|w.1| ≤ 2 * d + 2`, where `Kd ϱ d` near `0` is completely unaffected. -/
lemma frob_jac_Kd_sub_le_of_box (ϱ : GevreyBump) {r₀ R : ℝ} (hr₀ : 0 < r₀) (hR : r₀ < R) :
    ∃ C_box ≥ (0 : ℝ), ∀ {d B₁ B₂ δ : ℝ} {W₁ W₂ : ℝ × ℝ → ℝ},
      1 ≤ d → 0 ≤ B₁ → 0 ≤ B₂ → 0 ≤ δ →
      Continuous W₁ → Continuous W₂ →
      (∀ w, |W₁ w| ≤ B₁) → (∀ w, |W₂ w| ≤ B₂) →
      (∀ w : ℝ × ℝ, |w.2| ≤ r₀ → W₁ w = 1) →
      (∀ w : ℝ × ℝ, |w.2| ≤ r₀ → W₂ w = 1) →
      (∀ w : ℝ × ℝ, R ≤ |w.2| → W₁ w = W₂ w) →
      (∀ w : ℝ × ℝ, |w.1| ≤ 2 * d + 2 → |w.2| ≤ R → |W₁ w - W₂ w| ≤ δ) →
      frob (jac (Kd ϱ d W₁) 0 - jac (Kd ϱ d W₂) 0) ≤ C_box * δ := by
  obtain ⟨C_band, hC_nn, hBand⟩ := frob_jac_Kd_sub_le_of_band ϱ hr₀ hR
  refine ⟨2 * C_band, by positivity, fun {d B₁ B₂ δ W₁ W₂} hd hB₁ hB₂ hδ
    hW₁_cont hW₂_cont hW₁_bd hW₂_bd hW₁_one hW₂_one hW_eq hbox => ?_⟩
  have hd_pos : 0 < d := by linarith
  let L : ℝ := 2 * d + 2
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  let cl : ℝ → ℝ := fun x => max (-L) (min L x)
  have hcl_cont : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hcl_bd : ∀ x : ℝ, |cl x| ≤ L := fun x =>
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcl_id : ∀ x : ℝ, |x| ≤ L → cl x = x := fun x hx => by
    obtain ⟨h1, h2⟩ := abs_le.mp hx
    dsimp only [cl]; rw [min_eq_right h2, max_eq_right h1]
  let W₁' : ℝ × ℝ → ℝ := fun w => W₁ (cl w.1, w.2)
  let W₂' : ℝ × ℝ → ℝ := fun w => W₂ (cl w.1, w.2)
  have hjac_eq : ∀ (W : ℝ × ℝ → ℝ), jac (Kd ϱ d (fun w => W (cl w.1, w.2))) 0 = jac (Kd ϱ d W) 0 := by
    intro W
    have hev : Kd ϱ d (fun w => W (cl w.1, w.2)) =ᶠ[𝓝 (0 : ℝ × ℝ)] Kd ϱ d W := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) one_pos] with z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hz1 : |z.1| < 1 := (le_max_left _ _).trans_lt hz
      refine Kd_eq_of_eq_on_box ϱ hd_pos fun w hw1 _ => ?_
      have hw1_le : |w.1| ≤ L := by
        have := abs_sub_abs_le_abs_sub w.1 z.1
        dsimp only [L]; linarith
      rw [hcl_id w.1 hw1_le]
    unfold jac
    rw [hev.fderiv_eq]
  rw [← hjac_eq W₁, ← hjac_eq W₂]
  have hW₁'_cont : Continuous W₁' := hW₁_cont.comp ((hcl_cont.comp continuous_fst).prodMk continuous_snd)
  have hW₂'_cont : Continuous W₂' := hW₂_cont.comp ((hcl_cont.comp continuous_fst).prodMk continuous_snd)
  have hdiff_all : ∀ w : ℝ × ℝ, |W₁' w - W₂' w| ≤ δ := fun w => by
    by_cases hw2 : |w.2| ≤ R
    · exact hbox (cl w.1, w.2) (hcl_bd w.1) hw2
    · push Not at hw2
      rw [show W₁' w = W₂' w from hW_eq (cl w.1, w.2) hw2.le, sub_self, abs_zero]
      exact hδ
  have hres := hBand hd hB₁ hB₂ le_rfl hδ hδ hW₁'_cont hW₂'_cont
    (fun w => hW₁_bd _) (fun w => hW₂_bd _)
    (fun w hw => hW₁_one _ hw) (fun w hw => hW₂_one _ hw)
    (fun w hw => hW_eq _ hw) (fun w _ => hdiff_all w) hdiff_all
  calc frob (jac (Kd ϱ d W₁') 0 - jac (Kd ϱ d W₂') 0)
      ≤ C_band * (δ + δ / 1 ^ 2) := hres
    _ = (2 * C_band) * δ := by ring

/-- `SmoothTendsto` of `q0` from uniform convergence of `W0_n → W0` on `[-Rb/4, Rb/4] × [-R_y, R_y]`. -/
lemma smoothTendsto_q0_of_unif_box (ϱ : GevreyBump) {ε w Rb Ry : ℝ}
    (hε : 0 < ε) (hw : 0 < w) (hRb : 0 < Rb)
    {W0n : ℕ → ℝ × ℝ → ℝ} {W0 : ℝ × ℝ → ℝ}
    (hW0n_cont : ∀ n, Continuous (W0n n)) (hW0_cont : Continuous W0)
    (hW0n_bd : ∀ n p, |W0n n p| ≤ 1) (hW0_bd : ∀ p, |W0 p| ≤ 1)
    (hW0n_van : ∀ n (p : ℝ × ℝ), Ry ≤ |p.2| → W0n n p = 0)
    (hW0_van : ∀ p : ℝ × ℝ, Ry ≤ |p.2| → W0 p = 0)
    (hunif : ∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ p : ℝ × ℝ, |p.1| ≤ Rb / 4 → |p.2| ≤ Ry →
      |W0n n p - W0 p| ≤ δ) :
    SmoothTendsto
      (fun n z => mollifyAux ϱ ε (fun p => ϱ.toFun (4 * p.1 / Rb) * W0n n p) (w⁻¹ • z))
      (fun z => mollifyAux ϱ ε (fun p => ϱ.toFun (4 * p.1 / Rb) * W0 p) (w⁻¹ • z)) := by
  obtain ⟨CK, hCK_nn, hMoll⟩ := mollifyAux_smooth_and_Linf_bounds ϱ
  intro r η hη
  let Cfac : ℝ := (w⁻¹ ^ r) * (CK r * (ε⁻¹ ^ r)) + 1
  have hCfac_pos : 0 < Cfac := by dsimp only [Cfac]; have := hCK_nn r; positivity
  obtain ⟨N, hN⟩ := hunif (η / Cfac) (by positivity)
  refine ⟨N, fun n hn z => ?_⟩
  let g1 : ℝ × ℝ → ℝ := fun p => ϱ.toFun (4 * p.1 / Rb) * W0n n p
  let g2 : ℝ × ℝ → ℝ := fun p => ϱ.toFun (4 * p.1 / Rb) * W0 p
  have hχ_cont : Continuous (fun p : ℝ × ℝ => ϱ.toFun (4 * p.1 / Rb)) :=
    ϱ.smooth.continuous.comp ((continuous_const.mul continuous_fst).div_const Rb)
  have hg1_cont : Continuous g1 := hχ_cont.mul (hW0n_cont n)
  have hg2_cont : Continuous g2 := hχ_cont.mul hW0_cont
  have hg1_bd : ∀ p, |g1 p| ≤ 1 := fun p => by
    dsimp only [g1]; rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
    exact (mul_le_mul (ϱ.range _).2 (hW0n_bd n p) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hg2_bd : ∀ p, |g2 p| ≤ 1 := fun p => by
    dsimp only [g2]; rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
    exact (mul_le_mul (ϱ.range _).2 (hW0_bd p) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hdiff_bd : ∀ p, |g1 p - g2 p| ≤ η / Cfac := fun p => by
    by_cases hx : |p.1| ≤ Rb / 4
    · by_cases hy : |p.2| ≤ Ry
      · dsimp only [g1, g2]
        rw [← mul_sub, abs_mul, abs_of_nonneg (ϱ.range _).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (ϱ.range _).2).trans (hN n hn p hx hy)
      · push Not at hy
        dsimp only [g1, g2]; rw [hW0n_van n p hy.le, hW0_van p hy.le]
        simp; positivity
    · push Not at hx
      have harg : 1 ≤ |4 * p.1 / Rb| := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hRb, one_le_div hRb]
        linarith
      dsimp only [g1, g2]
      rw [gevreyBump_eq_zero_of_abs_ge_one ϱ harg]
      simp; positivity
  have hm1_sm : ContDiff ℝ ∞ (mollifyAux ϱ ε g1) := (hMoll hε zero_le_one hg1_cont hg1_bd).1
  have hm2_sm : ContDiff ℝ ∞ (mollifyAux ϱ ε g2) := (hMoll hε zero_le_one hg2_cont hg2_bd).1
  have hmd_bd := (hMoll hε (by positivity) (hg1_cont.sub hg2_cont) hdiff_bd).2 r (w⁻¹ • z)
  have hm_sub : (fun x => mollifyAux ϱ ε g1 (w⁻¹ • x)) - (fun x => mollifyAux ϱ ε g2 (w⁻¹ • x)) =
      fun x => mollifyAux ϱ ε (fun p => g1 p - g2 p) (w⁻¹ • x) := by
    funext x
    exact (mollifyAux_sub ϱ hε hg1_cont hg2_cont ⟨1, hg1_bd⟩ ⟨1, hg2_bd⟩ (w⁻¹ • x)).symm
  have hcomp_sm1 : ContDiff ℝ ∞ (fun x : ℝ × ℝ => mollifyAux ϱ ε g1 (w⁻¹ • x)) :=
    hm1_sm.comp ((contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => w⁻¹)).smul contDiff_id)
  have hcomp_sm2 : ContDiff ℝ ∞ (fun x : ℝ × ℝ => mollifyAux ϱ ε g2 (w⁻¹ • x)) :=
    hm2_sm.comp ((contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => w⁻¹)).smul contDiff_id)
  have hfd_sub : iteratedFDeriv ℝ r (fun x => mollifyAux ϱ ε g1 (w⁻¹ • x)) z -
      iteratedFDeriv ℝ r (fun x => mollifyAux ϱ ε g2 (w⁻¹ • x)) z =
      iteratedFDeriv ℝ r (fun x => mollifyAux ϱ ε (fun p => g1 p - g2 p) (w⁻¹ • x)) z := by
    rw [← hm_sub]
    exact (iteratedFDeriv_sub_apply (hcomp_sm1.contDiffAt.of_le (by simp))
      (hcomp_sm2.contDiffAt.of_le (by simp))).symm
  rw [hfd_sub]
  have hsc := norm_iteratedFDeriv_comp_inv_smul (m := r) (i := r) hw
    ((hMoll hε (by positivity) (hg1_cont.sub hg2_cont) hdiff_bd).1.of_le (by simp)) le_rfl z
  have hwr_pos : 0 < w ^ r := pow_pos hw r
  have h1 : ‖iteratedFDeriv ℝ r (fun x => mollifyAux ϱ ε (fun p => g1 p - g2 p) (w⁻¹ • x)) z‖ ≤
      w⁻¹ ^ r * (CK r * ε⁻¹ ^ r * (η / Cfac)) := by
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀' hwr_pos]
    exact hsc.trans hmd_bd
  calc ‖iteratedFDeriv ℝ r (fun x => mollifyAux ϱ ε (fun p => g1 p - g2 p) (w⁻¹ • x)) z‖
      ≤ (w⁻¹ ^ r * (CK r * ε⁻¹ ^ r)) * (η / Cfac) := by linarith
    _ ≤ Cfac * (η / Cfac) := mul_le_mul_of_nonneg_right (by dsimp only [Cfac]; linarith) (by positivity)
    _ = η := mul_div_cancel₀ η hCfac_pos.ne'

end SQG.FinishAux
