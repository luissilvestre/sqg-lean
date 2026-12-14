/-
Self-contained Category C/D analytic core for Batch 5b (`early_displacement`,
`strip_matrix_early`, `strip_matrix_lip` in `Sqg/Strip/Assembly.lean`):

1. **Part 1 (Parity, locality, and `L²` uniqueness for the early backward PDE):**
   - `Gcut_neg`, `Kd_comp_neg`, `Kd_even_odd`, `Kd_eq_of_eq_on_box`.
   - `Kd_L2_local_le`: uniform-in-`d` local `L²` bound for `Kd ϱ d w` on `[-R, R]²` from
     `SQG.CZ.Kd_L2_bound_proved`.
   - `gronwall_iter_zero`: iterated integral Grönwall inequality (`E(t) ≤ K ∫_t^{t₀} E → E = 0`).
   - `L2_zero_of_backward_linear_pde`: uniqueness (`w ≡ 0`) for a `C¹` bounded `L²` solution
     of a homogeneous linear backward nonlocal transport PDE with `w(t₀) = 0`.
2. **Part 2 (Characteristics with linear growth for `e.W` on `[0, t₀]`):**
   - `exists_char_linear_growth`: global characteristics on `[0, t₀]` through any `(t_*, p)`
     for velocities with linear spatial growth and uniform spatial Lipschitz bound, via
     1-Lipschitz box clamping + `IsPicardLindelof` + Grönwall.
   - `c1_transport_eq_along_char` and `transport_even_and_vertical_disp`: evenness and
     uniform vertical displacement bound `|γ(t₀).2 - p.2| ≤ M_v * t₀` for `e.W`.
3. **Part 3 (Band `L^∞` bound without `log d` and `λ`-scaling Lipschitz bound for `A(t)`):**
   - `norm_iteratedFDeriv_Gcut_le`: uniform-in-`d > 0` bound
     `‖iteratedFDeriv ℝ n (Gcut ϱ d) w‖ ≤ K_n / ‖w‖ ^ (n + 1)` for all `n : ℕ` via dilation
     scaling `Gcut_scale` and homogeneity of `(2π ‖u‖)⁻¹`.
   - `Kd_band_Linf_bound`: uniform-in-`d ≥ 2` `L^∞` bound `‖Kd ϱ d g p‖ ≤ C_b * B` with NO
     `log d` factor for `C¹` scalars `g` supported in a horizontal band `|z.2| ≤ R`.
   - `frob_jac_Kd_scale_lip`: uniform-in-`d ≥ 1` Lipschitz bound in the horizontal scale `λ`
     for `skewMatOfBilin (hessI2 ϱ d r₀ (fun w => h (λ * w.1, w.2)))`.
-/
import Sqg.Strip.Finish.DriftAndMatrix
import Sqg.CZ.KdL2

open Real Set MeasureTheory Filter
open scoped ContDiff NNReal Topology

noncomputable section

namespace SQG.FinishAux

/-! ### Part 1: Parity, locality, local `L²` bound, and `L²` uniqueness -/

lemma Gcut_neg (ϱ : GevreyBump) (d : ℝ) (u : ℝ × ℝ) :
    Gcut ϱ d (-u) = Gcut ϱ d u := by
  unfold Gcut
  simp only [Prod.fst_neg, Prod.snd_neg, neg_div, ϱ.even, neg_sq]

lemma nearPotential_comp_neg (ϱ : GevreyBump) {d B : ℝ} (_hd : 0 < d) {f : ℝ × ℝ → ℝ}
    (_hf_cont : Continuous f) (_hf_bd : ∀ w, |f w| ≤ B) (z : ℝ × ℝ) :
    nearPotential ϱ d (fun w => f (-w)) z = nearPotential ϱ d f (-z) := by
  rw [NearPot.nearPotential_eq_sub, NearPot.nearPotential_eq_sub]
  have h1 : (fun u : ℝ × ℝ => Gcut ϱ d u * f (-(z - u))) =
      fun u => Gcut ϱ d (-u) * f (-z - (-u)) := by
    funext u
    rw [Gcut_neg]
    congr 2
    ext <;> simp [sub_eq_add_neg] <;> ring
  rw [h1]
  exact integral_neg_eq_self (fun u : ℝ × ℝ => Gcut ϱ d u * f (-z - u)) volume

lemma Kd_comp_neg (ϱ : GevreyBump) {d B : ℝ} (hd : 0 < d) {f : ℝ × ℝ → ℝ}
    (hf_cont : Continuous f) (hf_bd : ∀ w, |f w| ≤ B) {z : ℝ × ℝ}
    (hdiff : DifferentiableAt ℝ (nearPotential ϱ d f) (-z)) :
    Kd ϱ d (fun w => f (-w)) z = -Kd ϱ d f (-z) := by
  have heq : nearPotential ϱ d (fun w => f (-w)) = fun x => nearPotential ϱ d f (-x) :=
    funext (nearPotential_comp_neg ϱ hd hf_cont hf_bd)
  have hhd : HasFDerivAt (fun x : ℝ × ℝ => nearPotential ϱ d f (-x))
      ((fderiv ℝ (nearPotential ϱ d f) (-z)).comp (-ContinuousLinearMap.id ℝ (ℝ × ℝ))) z :=
    hdiff.hasFDerivAt.comp z (hasFDerivAt_id z).neg
  have hfd : fderiv ℝ (nearPotential ϱ d (fun w => f (-w))) z =
      (fderiv ℝ (nearPotential ϱ d f) (-z)).comp (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
    rw [heq]; exact hhd.fderiv
  unfold Kd
  rw [hfd]
  ext <;> simp

lemma Kd_even_odd (ϱ : GevreyBump) {d B : ℝ} (hd : 0 < d) {f : ℝ × ℝ → ℝ}
    (hf_cont : Continuous f) (hf_bd : ∀ w, |f w| ≤ B) (heven : ∀ w, f (-w) = f w)
    {z : ℝ × ℝ} (hdiff : DifferentiableAt ℝ (nearPotential ϱ d f) (-z)) :
    Kd ϱ d f (-z) = -Kd ϱ d f z := by
  have h1 := Kd_comp_neg ϱ hd hf_cont hf_bd hdiff (z := z)
  have hfun : (fun w => f (-w)) = f := funext heven
  rw [hfun] at h1
  ext
  · have := congrArg Prod.fst h1; simp at this ⊢; linarith
  · have := congrArg Prod.snd h1; simp at this ⊢; linarith

lemma Kd_eq_of_eq_on_box (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {f g : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (heq : ∀ w : ℝ × ℝ, |w.1 - z.1| ≤ 2 * d + 1 → |w.2 - z.2| ≤ 2 * d + 1 → f w = g w) :
    Kd ϱ d f z = Kd ϱ d g z := by
  have hnear : nearPotential ϱ d f =ᶠ[𝓝 z] nearPotential ϱ d g := by
    filter_upwards [Metric.ball_mem_nhds z (show (0 : ℝ) < 1 by norm_num)] with x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hx1 : |x.1 - z.1| < 1 := lt_of_le_of_lt (le_max_left _ _) hx
    have hx2 : |x.2 - z.2| < 1 := lt_of_le_of_lt (le_max_right _ _) hx
    rw [NearPot.nearPotential_eq_sub, NearPot.nearPotential_eq_sub]
    congr 1; funext u
    by_cases hu : |u.1| ≤ d ∧ |u.2| ≤ d
    · have hw1 : |(x - u).1 - z.1| ≤ 2 * d + 1 := by
        have htri := abs_add_le (x.1 - z.1) (-u.1)
        have : (x - u).1 - z.1 = (x.1 - z.1) + (-u.1) := by simp; ring
        rw [this]; rw [abs_neg] at htri; linarith
      have hw2 : |(x - u).2 - z.2| ≤ 2 * d + 1 := by
        have htri := abs_add_le (x.2 - z.2) (-u.2)
        have : (x - u).2 - z.2 = (x.2 - z.2) + (-u.2) := by simp; ring
        rw [this]; rw [abs_neg] at htri; linarith
      rw [heq (x - u) hw1 hw2]
    · push Not at hu
      have hG0 : Gcut ϱ d u = 0 := by
        unfold Gcut
        by_cases hu1 : d ≤ |u.1|
        · have harg : 1 ≤ |u.1 / d| := by rw [abs_div, abs_of_pos hd]; exact (one_le_div hd).2 hu1
          rw [gevreyBump_eq_zero_of_abs_ge_one ϱ harg]; simp
        · push Not at hu1
          have hu2 : d ≤ |u.2| := (hu hu1.le).le
          have harg : 1 ≤ |u.2 / d| := by rw [abs_div, abs_of_pos hd]; exact (one_le_div hd).2 hu2
          rw [gevreyBump_eq_zero_of_abs_ge_one ϱ harg]; simp
      simp [hG0]
  unfold Kd
  rw [hnear.fderiv_eq]

/-- Uniform-in-`d` local `L²` bound for `Kd ϱ d w` on `[-R, R]²` for any `C¹` `L²` function `w`,
obtained by multiplying `w` by a large smooth cutoff and invoking `SQG.CZ.Kd_L2_bound_proved`. -/
lemma Kd_L2_local_le (ϱ : GevreyBump) :
    ∃ C_CZ : ℝ, 0 ≤ C_CZ ∧ ∀ {d R : ℝ}, 0 < d → 0 < R →
      ∀ {w : ℝ × ℝ → ℝ}, ContDiff ℝ 1 w → Integrable (fun z => w z ^ 2) →
        IntegrableOn (fun z => ‖Kd ϱ d w z‖ ^ 2) (Icc (-R) R ×ˢ Icc (-R) R) ∧
        ∫ z in Icc (-R) R ×ˢ Icc (-R) R, ‖Kd ϱ d w z‖ ^ 2 ≤ C_CZ * ∫ z, w z ^ 2 := by
  obtain ⟨C₀, hC₀⟩ := SQG.CZ.Kd_L2_bound_proved ϱ
  refine ⟨max C₀ 0, le_max_right _ _, fun {d R} hd hR {w} hw_cd hw_int => ?_⟩
  let S : ℝ := 2 * (R + 2 * d + 2)
  have hS : 0 < S := by positivity
  let χ : ℝ × ℝ → ℝ := fun z => ϱ.toFun (z.1 / S) * ϱ.toFun (z.2 / S)
  let g : ℝ × ℝ → ℝ := fun z => χ z * w z
  have hχ_cd : ContDiff ℝ ∞ χ :=
    (ϱ.smooth.comp (contDiff_fst.div_const S)).mul (ϱ.smooth.comp (contDiff_snd.div_const S))
  have hg_cd : ContDiff ℝ 1 g := (hχ_cd.of_le (by simp)).mul hw_cd
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (K := Icc (-S) S ×ˢ Icc (-S) S)
      (isCompact_Icc.prod isCompact_Icc) fun z hz => ?_
    by_contra hnot
    apply hz
    simp only [g, χ, mem_prod, mem_Icc] at hnot ⊢
    by_cases h1 : |z.1| ≤ S
    · have h2 : S ≤ |z.2| := by
        by_contra h2'; push Not at h2'
        exact hnot ⟨abs_le.mp h1, abs_le.mp h2'.le⟩
      have harg : 1 ≤ |z.2 / S| := by rw [abs_div, abs_of_pos hS]; exact (one_le_div hS).2 h2
      simp [gevreyBump_eq_zero_of_abs_ge_one ϱ harg]
    · push Not at h1
      have harg : 1 ≤ |z.1 / S| := by rw [abs_div, abs_of_pos hS]; exact (one_le_div hS).2 h1.le
      simp [gevreyBump_eq_zero_of_abs_ge_one ϱ harg]
  obtain ⟨hKd_int, hKd_le⟩ := hC₀ d hd g hg_cd hg_supp
  let B : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  have hB_meas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hagree : ∀ z ∈ B, Kd ϱ d w z = Kd ϱ d g z := by
    intro z hz
    refine Kd_eq_of_eq_on_box ϱ hd fun u hu1 hu2 => ?_
    have hz1 : |z.1| ≤ R := abs_le.mpr hz.1
    have hz2 : |z.2| ≤ R := abs_le.mpr hz.2
    have hu1' : |u.1 / S| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hS, div_le_iff₀ hS]
      have := abs_sub_abs_le_abs_sub u.1 z.1
      dsimp only [S]; linarith
    have hu2' : |u.2 / S| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hS, div_le_iff₀ hS]
      have := abs_sub_abs_le_abs_sub u.2 z.2
      dsimp only [S]; linarith
    simp [g, χ, ϱ.one _ hu1', ϱ.one _ hu2']
  have hIntOn : IntegrableOn (fun z => ‖Kd ϱ d w z‖ ^ 2) B :=
    hKd_int.integrableOn.congr_fun (fun z hz => by rw [hagree z hz]) hB_meas
  refine ⟨hIntOn, ?_⟩
  have h1 : ∫ z in B, ‖Kd ϱ d w z‖ ^ 2 = ∫ z in B, ‖Kd ϱ d g z‖ ^ 2 :=
    setIntegral_congr_fun hB_meas fun z hz => by rw [hagree z hz]
  have h2 : ∫ z in B, ‖Kd ϱ d g z‖ ^ 2 ≤ ∫ z, ‖Kd ϱ d g z‖ ^ 2 :=
    setIntegral_le_integral hKd_int (Eventually.of_forall fun _ => sq_nonneg _)
  have hg_int : Integrable (fun z => g z ^ 2) := by
    refine hw_int.mono' ((hg_cd.continuous.pow 2).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hχ1 : |χ z| ≤ 1 := by
      have r1 := ϱ.range (z.1 / S); have r2 := ϱ.range (z.2 / S)
      rw [abs_of_nonneg (mul_nonneg r1.1 r2.1)]
      exact (mul_le_mul r1.2 r2.2 r2.1 zero_le_one).trans_eq (one_mul 1)
    have hsq : χ z ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (χ z), hχ1]
    calc g z ^ 2 = χ z ^ 2 * w z ^ 2 := by dsimp only [g]; ring
      _ ≤ 1 * w z ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = w z ^ 2 := one_mul _
  have hg_le_w : ∫ z, g z ^ 2 ≤ ∫ z, w z ^ 2 := by
    refine integral_mono hg_int hw_int fun z => ?_
    have hχ1 : |χ z| ≤ 1 := by
      have r1 := ϱ.range (z.1 / S); have r2 := ϱ.range (z.2 / S)
      rw [abs_of_nonneg (mul_nonneg r1.1 r2.1)]
      exact (mul_le_mul r1.2 r2.2 r2.1 zero_le_one).trans_eq (one_mul 1)
    have hsq : χ z ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (χ z), hχ1]
    calc g z ^ 2 = χ z ^ 2 * w z ^ 2 := by dsimp only [g]; ring
      _ ≤ 1 * w z ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = w z ^ 2 := one_mul _
  have hg_nn : 0 ≤ ∫ z, g z ^ 2 := integral_nonneg fun _ => sq_nonneg _
  calc ∫ z in B, ‖Kd ϱ d w z‖ ^ 2
      = ∫ z in B, ‖Kd ϱ d g z‖ ^ 2 := h1
    _ ≤ ∫ z, ‖Kd ϱ d g z‖ ^ 2 := h2
    _ ≤ C₀ * ∫ z, g z ^ 2 := hKd_le
    _ ≤ max C₀ 0 * ∫ z, g z ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) hg_nn
    _ ≤ max C₀ 0 * ∫ z, w z ^ 2 := mul_le_mul_of_nonneg_left hg_le_w (le_max_right _ _)

/-- Iterated integral Grönwall inequality: if `0 ≤ E(t) ≤ M₀` on `[0, t₀]` and
`E(t) ≤ K ∫_t^{t₀} E(τ) dτ`, then `E(t) = 0` on `[0, t₀]`. -/
lemma gronwall_iter_zero {t0 M0 K : ℝ} (ht0 : 0 ≤ t0) (_hM0 : 0 ≤ M0) (hK : 0 ≤ K)
    {E : ℝ → ℝ} (hE_int : IntervalIntegrable E volume 0 t0)
    (hE_bd : ∀ t ∈ Icc 0 t0, 0 ≤ E t ∧ E t ≤ M0)
    (hE_gron : ∀ t ∈ Icc 0 t0, E t ≤ K * ∫ τ in t..t0, E τ) :
    ∀ t ∈ Icc 0 t0, E t = 0 := by
  have hiter : ∀ N : ℕ, ∀ t ∈ Icc 0 t0,
      E t ≤ M0 * (K * (t0 - t)) ^ N / (N.factorial : ℝ) := by
    intro N
    induction N with
    | zero =>
      intro t ht; simp [(hE_bd t ht).2]
    | succ N ih =>
      intro t ht
      have hsub_int : IntervalIntegrable E volume t t0 :=
        hE_int.mono_set (by rw [uIcc_of_le ht.2, uIcc_of_le ht0]; exact Icc_subset_Icc ht.1 le_rfl)
      have hrhs_int : IntervalIntegrable (fun τ => M0 * (K * (t0 - τ)) ^ N / (N.factorial : ℝ))
          volume t t0 :=
        (continuous_const.mul ((continuous_const.mul (continuous_const.sub continuous_id)).pow N)
          |>.div_const _).intervalIntegrable t t0
      have hint_le : ∫ τ in t..t0, E τ ≤
          ∫ τ in t..t0, M0 * (K * (t0 - τ)) ^ N / (N.factorial : ℝ) :=
        intervalIntegral.integral_mono_on ht.2 hsub_int hrhs_int fun τ hτ =>
          ih τ ⟨ht.1.trans hτ.1, hτ.2⟩
      have hF : ∀ τ : ℝ, HasDerivAt
          (fun s => -(M0 * K ^ N * (t0 - s) ^ (N + 1) / ((N + 1).factorial : ℝ)))
          (M0 * (K * (t0 - τ)) ^ N / (N.factorial : ℝ)) τ := by
        intro τ
        have h1 : HasDerivAt (fun s => (t0 - s) ^ (N + 1))
            (((N + 1 : ℕ) : ℝ) * (t0 - τ) ^ N * (-1)) τ := by
          have hsub : HasDerivAt (fun s : ℝ => t0 - s) (-1) τ := by
            simpa using (hasDerivAt_id' τ).const_sub t0
          have hpow := hsub.pow (N + 1)
          have hpow' : HasDerivAt ((fun s : ℝ => t0 - s) ^ (N + 1))
              (((N + 1 : ℕ) : ℝ) * (t0 - τ) ^ N * (-1)) τ := by
            simpa only [Nat.add_sub_cancel] using hpow
          exact hpow'
        have h2 := ((h1.const_mul (M0 * K ^ N)).div_const ((N + 1).factorial : ℝ)).neg
        convert h2 using 1
        have hfac : ((N + 1).factorial : ℝ) = ((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
        have hN1_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
        rw [hfac, mul_pow]
        field_simp [hfac_ne, hN1_ne]
      have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hF τ) hrhs_int
      have h0pow : (t0 - t0) ^ (N + 1) = 0 := by simp
      rw [h0pow] at hval
      have hmul := (hE_gron t ht).trans (mul_le_mul_of_nonneg_left (hint_le.trans_eq hval) hK)
      refine hmul.trans_eq ?_
      rw [mul_pow, pow_succ]
      ring
  intro t ht
  have hle0 : E t ≤ 0 := by
    have htend : Tendsto (fun N : ℕ => M0 * ((K * (t0 - t)) ^ N / (N.factorial : ℝ))) atTop (𝓝 0) := by
      simpa using (Real.summable_pow_div_factorial (K * (t0 - t))).tendsto_atTop_zero.const_mul M0
    exact ge_of_tendsto htend (Eventually.of_forall fun N => by
      have := hiter N t ht; linarith [mul_div_assoc M0 ((K * (t0 - t)) ^ N) (N.factorial : ℝ)])
  exact le_antisymm hle0 (hE_bd t ht).1

/-- Integration by parts on the box `[-R, R]²` for `2 φ² w (b · ∇w)` when `φ` vanishes on the
boundary `|x| = R ∨ |y| = R`. -/
lemma ibp_box_advection {R : ℝ} (hR : 0 < R) {w φ : ℝ × ℝ → ℝ} {b : ℝ × ℝ → ℝ × ℝ}
    (hw : ContDiff ℝ 1 w) (hφ : ContDiff ℝ 1 φ) (hb : ContDiff ℝ 1 b)
    (hφ_bdry : ∀ p : ℝ × ℝ, (|p.1| = R ∨ |p.2| = R) → φ p = 0) :
    ∫ p in Icc (-R) R ×ˢ Icc (-R) R, 2 * φ p ^ 2 * w p * fderiv ℝ w p (b p) =
      - ∫ p in Icc (-R) R ×ˢ Icc (-R) R,
        w p ^ 2 * (φ p ^ 2 * ((fderiv ℝ b p (1, 0)).1 + (fderiv ℝ b p (0, 1)).2) +
          2 * φ p * fderiv ℝ φ p (b p)) := by
  let B : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  have hR_le : -R ≤ R := by linarith
  have hF1 : Continuous (fun p : ℝ × ℝ => 2 * φ p ^ 2 * w p * fderiv ℝ w p (b p)) :=
    ((continuous_const.mul (hφ.continuous.pow 2)).mul hw.continuous).mul
      ((hw.continuous_fderiv (by simp)).clm_apply hb.continuous)
  have hF2 : Continuous (fun p : ℝ × ℝ =>
      w p ^ 2 * (φ p ^ 2 * ((fderiv ℝ b p (1, 0)).1 + (fderiv ℝ b p (0, 1)).2) +
        2 * φ p * fderiv ℝ φ p (b p))) := by
    have hdb : Continuous (fderiv ℝ b) := hb.continuous_fderiv (by simp)
    have hdiv : Continuous (fun p : ℝ × ℝ => (fderiv ℝ b p (1, 0)).1 + (fderiv ℝ b p (0, 1)).2) :=
      (continuous_fst.comp (hdb.clm_apply continuous_const)).add
        (continuous_snd.comp (hdb.clm_apply continuous_const))
    exact (hw.continuous.pow 2).mul (((hφ.continuous.pow 2).mul hdiv).add
      ((continuous_const.mul hφ.continuous).mul ((hφ.continuous_fderiv (by simp)).clm_apply hb.continuous)))
  suffices hsum : ∫ p in B,
      (2 * φ p ^ 2 * w p * fderiv ℝ w p (b p) +
        w p ^ 2 * (φ p ^ 2 * ((fderiv ℝ b p (1, 0)).1 + (fderiv ℝ b p (0, 1)).2) +
          2 * φ p * fderiv ℝ φ p (b p))) = 0 by
    have h1 : IntegrableOn (fun p => 2 * φ p ^ 2 * w p * fderiv ℝ w p (b p)) B :=
      hF1.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have h2 : IntegrableOn (fun p => w p ^ 2 * (φ p ^ 2 * ((fderiv ℝ b p (1, 0)).1 +
        (fderiv ℝ b p (0, 1)).2) + 2 * φ p * fderiv ℝ φ p (b p))) B :=
      hF2.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [integral_add h1 h2] at hsum
    linarith
  let gx : ℝ × ℝ → ℝ := fun p =>
    2 * φ p ^ 2 * w p * (b p).1 * fderiv ℝ w p (1, 0) +
    w p ^ 2 * (φ p ^ 2 * (fderiv ℝ b p (1, 0)).1 + 2 * φ p * (b p).1 * fderiv ℝ φ p (1, 0))
  let gy : ℝ × ℝ → ℝ := fun p =>
    2 * φ p ^ 2 * w p * (b p).2 * fderiv ℝ w p (0, 1) +
    w p ^ 2 * (φ p ^ 2 * (fderiv ℝ b p (0, 1)).2 + 2 * φ p * (b p).2 * fderiv ℝ φ p (0, 1))
  have hpt_eq : ∀ p : ℝ × ℝ,
      2 * φ p ^ 2 * w p * fderiv ℝ w p (b p) +
        w p ^ 2 * (φ p ^ 2 * ((fderiv ℝ b p (1, 0)).1 + (fderiv ℝ b p (0, 1)).2) +
          2 * φ p * fderiv ℝ φ p (b p)) = gx p + gy p := by
    intro p
    have hbp : b p = (b p).1 • ((1 : ℝ), (0 : ℝ)) + (b p).2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have hdw : fderiv ℝ w p (b p) = (b p).1 * fderiv ℝ w p (1, 0) + (b p).2 * fderiv ℝ w p (0, 1) := by
      conv_lhs => rw [hbp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hdφ : fderiv ℝ φ p (b p) = (b p).1 * fderiv ℝ φ p (1, 0) + (b p).2 * fderiv ℝ φ p (0, 1) := by
      conv_lhs => rw [hbp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hdw, hdφ]; dsimp only [gx, gy]; ring
  have hgx_cont : Continuous gx := by
    have hdw : Continuous (fun p : ℝ × ℝ => fderiv ℝ w p (1, 0)) :=
      (hw.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdb : Continuous (fun p : ℝ × ℝ => (fderiv ℝ b p (1, 0)).1) :=
      continuous_fst.comp ((hb.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hdφ : Continuous (fun p : ℝ × ℝ => fderiv ℝ φ p (1, 0)) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (((continuous_const.mul (hφ.continuous.pow 2)).mul hw.continuous).mul
      (continuous_fst.comp hb.continuous) |>.mul hdw).add
      ((hw.continuous.pow 2).mul (((hφ.continuous.pow 2).mul hdb).add
        (((continuous_const.mul hφ.continuous).mul (continuous_fst.comp hb.continuous)).mul hdφ)))
  have hgy_cont : Continuous gy := by
    have hdw : Continuous (fun p : ℝ × ℝ => fderiv ℝ w p (0, 1)) :=
      (hw.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdb : Continuous (fun p : ℝ × ℝ => (fderiv ℝ b p (0, 1)).2) :=
      continuous_snd.comp ((hb.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hdφ : Continuous (fun p : ℝ × ℝ => fderiv ℝ φ p (0, 1)) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (((continuous_const.mul (hφ.continuous.pow 2)).mul hw.continuous).mul
      (continuous_snd.comp hb.continuous) |>.mul hdw).add
      ((hw.continuous.pow 2).mul (((hφ.continuous.pow 2).mul hdb).add
        (((continuous_const.mul hφ.continuous).mul (continuous_snd.comp hb.continuous)).mul hdφ)))
  have hgx_int : IntegrableOn gx B :=
    hgx_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hgy_int : IntegrableOn gy B :=
    hgy_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hIx : ∫ p in B, gx p = 0 := by
    have hgx_prod : Integrable gx ((volume.restrict (Icc (-R) R)).prod (volume.restrict (Icc (-R) R))) := by
      rwa [IntegrableOn, show B = Icc (-R) R ×ˢ Icc (-R) R from rfl, Measure.volume_eq_prod, ← Measure.prod_restrict] at hgx_int
    rw [show B = Icc (-R) R ×ˢ Icc (-R) R from rfl, Measure.volume_eq_prod, ← Measure.prod_restrict]
    rw [integral_prod_symm gx hgx_prod]
    have hinner : ∀ y : ℝ, ∫ x in Icc (-R) R, gx (x, y) = 0 := fun y => by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR_le]
      have hder : ∀ x : ℝ, HasDerivAt (fun t => φ (t, y) ^ 2 * (b (t, y)).1 * w (t, y) ^ 2)
          (gx (x, y)) x := fun x => by
        have hpath : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : ℝ)) x :=
          (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
        have h1 : HasDerivAt (fun t => φ (t, y)) (fderiv ℝ φ (x, y) (1, 0)) x :=
          (hφ.differentiable (by simp) (x, y)).hasFDerivAt.comp_hasDerivAt x hpath
        have h2 : HasDerivAt (fun t => (b (t, y)).1) ((fderiv ℝ b (x, y) (1, 0)).1) x :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x
            ((hb.differentiable (by simp) (x, y)).hasFDerivAt.comp_hasDerivAt x hpath)
        have h3 : HasDerivAt (fun t => w (t, y)) (fderiv ℝ w (x, y) (1, 0)) x :=
          (hw.differentiable (by simp) (x, y)).hasFDerivAt.comp_hasDerivAt x hpath
        have hprod := ((h1.pow 2).mul h2).mul (h3.pow 2)
        convert hprod using 1; simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, gx]; ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
        ((hgx_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-R) R)
      rw [hftc, hφ_bdry (R, y) (Or.inl (abs_of_pos hR)),
        hφ_bdry (-R, y) (Or.inl (by rw [abs_neg, abs_of_pos hR]))]
      ring
    simp [hinner]
  have hIy : ∫ p in B, gy p = 0 := by
    have hgy_prod : Integrable gy ((volume.restrict (Icc (-R) R)).prod (volume.restrict (Icc (-R) R))) := by
      rwa [IntegrableOn, show B = Icc (-R) R ×ˢ Icc (-R) R from rfl, Measure.volume_eq_prod, ← Measure.prod_restrict] at hgy_int
    rw [show B = Icc (-R) R ×ˢ Icc (-R) R from rfl, Measure.volume_eq_prod, ← Measure.prod_restrict]
    rw [integral_prod gy hgy_prod]
    have hinner : ∀ x : ℝ, ∫ y in Icc (-R) R, gy (x, y) = 0 := fun x => by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR_le]
      have hder : ∀ y : ℝ, HasDerivAt (fun t => φ (x, t) ^ 2 * (b (x, t)).2 * w (x, t) ^ 2)
          (gy (x, y)) y := fun y => by
        have hpath : HasDerivAt (fun t : ℝ => (x, t)) ((0 : ℝ), (1 : ℝ)) y :=
          (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
        have h1 : HasDerivAt (fun t => φ (x, t)) (fderiv ℝ φ (x, y) (0, 1)) y :=
          (hφ.differentiable (by simp) (x, y)).hasFDerivAt.comp_hasDerivAt y hpath
        have h2 : HasDerivAt (fun t => (b (x, t)).2) ((fderiv ℝ b (x, y) (0, 1)).2) y :=
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y
            ((hb.differentiable (by simp) (x, y)).hasFDerivAt.comp_hasDerivAt y hpath)
        have h3 : HasDerivAt (fun t => w (x, t)) (fderiv ℝ w (x, y) (0, 1)) y :=
          (hw.differentiable (by simp) (x, y)).hasFDerivAt.comp_hasDerivAt y hpath
        have hprod := ((h1.pow 2).mul h2).mul (h3.pow 2)
        convert hprod using 1; simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, gy]; ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hder y)
        ((hgy_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-R) R)
      rw [hftc, hφ_bdry (x, R) (Or.inr (abs_of_pos hR)),
        hφ_bdry (x, -R) (Or.inr (by rw [abs_neg, abs_of_pos hR]))]
      ring
    simp [hinner]
  rw [integral_congr_ae (Eventually.of_forall hpt_eq), integral_add hgx_int hgy_int, hIx, hIy, add_zero]

set_option maxHeartbeats 600000 in
/-- `L²` uniqueness for a homogeneous linear backward nonlocal transport PDE on `[0, t₀] × ℝ²`:
if `w(t₀) = 0`, `w ∈ C¹([0, t₀] × ℝ²)`, `∫ w(t)² ≤ M₀`, and
`∂_t w + b · ∇w + ν K_d(w) · g = 0` with linearly growing `b` of bounded divergence and
bounded `ν, g`, then `w ≡ 0` on `[0, t₀] × ℝ²`. -/
lemma L2_zero_of_backward_linear_pde (ϱ : GevreyBump) {t0 d M0 C_lin M_b C_div M_g : ℝ}
    (ht0 : 0 < t0) (hd : 0 < d) (hM0 : 0 ≤ M0)
    (hC_lin : 0 ≤ C_lin) (hM_b : 0 ≤ M_b) (hC_div : 0 ≤ C_div) (hM_g : 0 ≤ M_g)
    {w : ℝ → ℝ × ℝ → ℝ} {b g : ℝ → ℝ × ℝ → ℝ × ℝ} {ν : ℝ → ℝ}
    (hw_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => w a.1 a.2) (Icc 0 t0 ×ˢ univ))
    (hw_term : ∀ p, w t0 p = 0)
    (hw_L2 : ∀ t ∈ Icc 0 t0, Integrable (fun p => w t p ^ 2) ∧ ∫ p, w t p ^ 2 ≤ M0)
    (hb_c1 : ∀ t ∈ Icc 0 t0, ContDiff ℝ 1 (b t))
    (hb_growth : ∀ t ∈ Icc 0 t0, ∀ p, ‖b t p‖ ≤ C_lin * ‖p‖ + M_b)
    (hb_div : ∀ t ∈ Icc 0 t0, ∀ p, |(fderiv ℝ (b t) p (1, 0)).1 + (fderiv ℝ (b t) p (0, 1)).2| ≤ C_div)
    (hν_bd : ∀ t ∈ Icc 0 t0, |ν t| ≤ 1)
    (hg_bd : ∀ t ∈ Icc 0 t0, ∀ p, ‖g t p‖ ≤ M_g)
    (hpde : ∀ t ∈ Ioo 0 t0, ∀ p : ℝ × ℝ,
      deriv (fun s => w s p) t + fderiv ℝ (w t) p (b t p) +
        ν t * ((Kd ϱ d (w t) p).1 * (g t p).1 + (Kd ϱ d (w t) p).2 * (g t p).2) = 0) :
    ∀ t ∈ Icc 0 t0, ∀ p : ℝ × ℝ, w t p = 0 := by
  obtain ⟨C_CZ, hC_CZ_nn, hCZ⟩ := Kd_L2_local_le ϱ
  obtain ⟨Mϱ1, hMϱ1_nn, hMϱ1⟩ := gevreyBump_deriv_bound ϱ 1
  have hϱ'_le : ∀ x, |deriv ϱ.toFun x| ≤ Mϱ1 := fun x => by
    have := hMϱ1 x; rwa [iteratedDeriv_one, Real.norm_eq_abs] at this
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
  -- Define `E(t) = ∫ w(t)²` and smooth cutoffs `φ_R(p) = ϱ(p.1/R) * ϱ(p.2/R)` for `R ≥ 1`.
  let E : ℝ → ℝ := fun t => ∫ p : ℝ × ℝ, w t p ^ 2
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
      have hb' : HasDerivAt ϱ.toFun (deriv ϱ.toFun (p.1 / R)) (p.1 / R) :=
        (ϱ.smooth.differentiable (by simp) _).hasDerivAt
      have hcomp := hb'.comp_hasFDerivAt p ha
      have hclm : deriv ϱ.toFun (p.1 / R) • ((1 / R) • ContinuousLinearMap.fst ℝ ℝ ℝ) =
          (deriv ϱ.toFun (p.1 / R) / R) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
        refine ContinuousLinearMap.ext fun v => ?_; simp [div_eq_mul_inv]; ring
      rwa [hclm] at hcomp
    have h2 : HasFDerivAt (fun z : ℝ × ℝ => ϱ.toFun (z.2 / R))
        ((deriv ϱ.toFun (p.2 / R) / R) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have ha : HasFDerivAt (fun z : ℝ × ℝ => z.2 / R) ((1 / R) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
        simpa [div_eq_inv_mul] using (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul (1 / R)
      have hb' : HasDerivAt ϱ.toFun (deriv ϱ.toFun (p.2 / R)) (p.2 / R) :=
        (ϱ.smooth.differentiable (by simp) _).hasDerivAt
      have hcomp := hb'.comp_hasFDerivAt p ha
      have hclm : deriv ϱ.toFun (p.2 / R) • ((1 / R) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
          (deriv ϱ.toFun (p.2 / R) / R) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        refine ContinuousLinearMap.ext fun v => ?_; simp [div_eq_mul_inv]; ring
      rwa [hclm] at hcomp
    have hfd : fderiv ℝ (φ R) p =
        (ϱ.toFun (p.1 / R) * (deriv ϱ.toFun (p.2 / R) / R)) • ContinuousLinearMap.snd ℝ ℝ ℝ +
        (ϱ.toFun (p.2 / R) * (deriv ϱ.toFun (p.1 / R) / R)) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
      have hm := h1.mul h2
      have hφ_eq : φ R = (fun z : ℝ × ℝ => ϱ.toFun (z.1 / R)) * (fun z : ℝ × ℝ => ϱ.toFun (z.2 / R)) := rfl
      rw [hφ_eq, hm.fderiv]
      refine ContinuousLinearMap.ext fun v => ?_; simp; ring
    constructor
    · rw [hfd]
      refine (norm_add_le _ _).trans ?_
      have hfst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
      have hsnd : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
      have ha : ‖(ϱ.toFun (p.1 / R) * (deriv ϱ.toFun (p.2 / R) / R)) • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ Mϱ1 / R := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hRpos]
        have r1 := ϱ.range (p.1 / R)
        have h1' : |ϱ.toFun (p.1 / R)| ≤ 1 := by rw [abs_of_nonneg r1.1]; exact r1.2
        calc |ϱ.toFun (p.1 / R)| * (|deriv ϱ.toFun (p.2 / R)| / R) * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖
            ≤ (1 * (Mϱ1 / R)) * 1 := mul_le_mul (mul_le_mul h1' (div_le_div_of_nonneg_right (hϱ'_le _) hRpos.le)
              (by positivity) zero_le_one) hsnd (norm_nonneg _) (by positivity)
          _ = Mϱ1 / R := by ring
      have hb' : ‖(ϱ.toFun (p.2 / R) * (deriv ϱ.toFun (p.1 / R) / R)) • ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ Mϱ1 / R := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hRpos]
        have r2 := ϱ.range (p.2 / R)
        have h2' : |ϱ.toFun (p.2 / R)| ≤ 1 := by rw [abs_of_nonneg r2.1]; exact r2.2
        calc |ϱ.toFun (p.2 / R)| * (|deriv ϱ.toFun (p.1 / R)| / R) * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖
            ≤ (1 * (Mϱ1 / R)) * 1 := mul_le_mul (mul_le_mul h2' (div_le_div_of_nonneg_right (hϱ'_le _) hRpos.le)
              (by positivity) zero_le_one) hfst (norm_nonneg _) (by positivity)
          _ = Mϱ1 / R := by ring
      calc _ ≤ Mϱ1 / R + Mϱ1 / R := add_le_add ha hb'
        _ = 2 * Mϱ1 / R := by ring
    · intro hp
      have hopen : IsOpen {z : ℝ × ℝ | ‖z‖ < R / 2} := isOpen_lt continuous_norm continuous_const
      have hzero_nhds : φ R =ᶠ[𝓝 p] Function.const (ℝ × ℝ) (1 : ℝ) := by
        filter_upwards [hopen.mem_nhds hp] with z hz
        have hz1 : |z.1 / R| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hRpos, div_le_iff₀ hRpos]
          have hle : |z.1| ≤ ‖z‖ := le_max_left _ _
          linarith
        have hz2 : |z.2 / R| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hRpos, div_le_iff₀ hRpos]
          have hle : |z.2| ≤ ‖z‖ := le_max_right _ _
          linarith
        simp [φ, ϱ.one _ hz1, ϱ.one _ hz2]
      rw [hzero_nhds.fderiv_eq, fderiv_const]; rfl
  -- Step 1: Continuity of truncated energies `E_n` and `IntervalIntegrable` of `E` and `tail R`.
  have hbox_cont : ∀ R > 0, ContinuousOn (fun τ => ∫ p in Icc (-R) R ×ˢ Icc (-R) R, w τ p ^ 2) (Icc 0 t0) := by
    intro R _
    let B : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
    have hK : IsCompact (Icc 0 t0 ×ˢ B) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    obtain ⟨Mbox, hMbox⟩ := hK.exists_bound_of_continuousOn
      ((hW_cont.pow 2).mono (prod_mono_right (subset_univ _)))
    refine continuousOn_of_dominated (bound := fun _ => max Mbox 0) ?_ ?_
      (integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne) ?_
    · intro τ hτ
      exact ((hw_slice τ hτ).continuous.pow 2).aestronglyMeasurable
    · intro τ hτ
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
      exact (hMbox (τ, p) ⟨hτ, hp⟩).trans (le_max_left _ _)
    · filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p _
      exact (hW_cont.pow 2).comp (continuousOn_id.prodMk continuousOn_const) (fun τ hτ => ⟨hτ, mem_univ p⟩)
  have hE_tend : ∀ τ ∈ Icc 0 t0,
      Tendsto (fun n : ℕ => ∫ p in Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) ×ˢ
        Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ), w τ p ^ 2) atTop (𝓝 (E τ)) := by
    intro τ hτ
    have heq : ∀ n : ℕ,
        ∫ p in Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) ×ˢ
          Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ), w τ p ^ 2 =
        ∫ p : ℝ × ℝ, (Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) ×ˢ
          Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)).indicator (fun p => w τ p ^ 2) p := fun n =>
      (integral_indicator (measurableSet_Icc.prod measurableSet_Icc)).symm
    simp_rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun p => w τ p ^ 2) ?_ (hw_L2 τ hτ).1 ?_ ?_
    · intro n
      exact ((hw_slice τ hτ).continuous.pow 2).aestronglyMeasurable.indicator
        (measurableSet_Icc.prod measurableSet_Icc)
    · intro n
      refine Eventually.of_forall fun p => ?_
      rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => sq_nonneg _) _)]
      exact indicator_le_self' (fun _ _ => sq_nonneg _) p
    · refine Eventually.of_forall fun p => ?_
      have hev : ∀ᶠ n : ℕ in atTop,
          (Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) ×ˢ
            Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)).indicator (fun q => w τ q ^ 2) p = w τ p ^ 2 := by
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
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact (hw_L2 τ hτ).2
  -- Define `tail R τ = E τ - ∫_{[-R/4, R/4]²} w(τ)²` for `R ≥ 1`.
  let tail : ℝ → ℝ → ℝ := fun R τ => E τ - ∫ p in Icc (-(R / 4)) (R / 4) ×ˢ Icc (-(R / 4)) (R / 4), w τ p ^ 2
  have htail_eq : ∀ R ≥ 1, ∀ τ ∈ Icc 0 t0,
      tail R τ = ∫ p in (Icc (-(R / 4)) (R / 4) ×ˢ Icc (-(R / 4)) (R / 4))ᶜ, w τ p ^ 2 := by
    intro R _ τ hτ
    have hB : MeasurableSet (Icc (-(R / 4)) (R / 4) ×ˢ Icc (-(R / 4)) (R / 4)) :=
      measurableSet_Icc.prod measurableSet_Icc
    have hadd := integral_add_compl hB (hw_L2 τ hτ).1
    dsimp only [tail, E]; linarith
  have htail_int : ∀ R ≥ 1, IntervalIntegrable (tail R) volume 0 t0 := fun R hR => by
    have h1 : IntervalIntegrable (fun τ => ∫ p in Icc (-(R / 4)) (R / 4) ×ˢ Icc (-(R / 4)) (R / 4), w τ p ^ 2)
        volume 0 t0 :=
      (hbox_cont (R / 4) (by linarith)).intervalIntegrable_of_Icc ht0.le
    exact hE_int.sub h1
  -- Step 2: Energy inequality for each `R ≥ 1` and `t ∈ [0, t0]`.
  let K_gron : ℝ := C_div + 2 * M_g * (1 + C_CZ)
  let C_tail : ℝ := 4 * Mϱ1 * (C_lin + M_b)
  have hK_gron_nn : 0 ≤ K_gron := by dsimp only [K_gron]; positivity
  have hC_tail_nn : 0 ≤ C_tail := by dsimp only [C_tail]; positivity
  have hEphi_le : ∀ R ≥ 1, ∀ t ∈ Icc 0 t0,
      ∫ p in Icc (-R) R ×ˢ Icc (-R) R, φ R p ^ 2 * w t p ^ 2 ≤
        K_gron * (∫ τ in t..t0, E τ) + C_tail * (∫ τ in t..t0, tail R τ) := by
    intro R hR t ht
    have hRpos : 0 < R := by linarith
    let B : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
    have hB_meas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
    have hB_comp : IsCompact B := isCompact_Icc.prod isCompact_Icc
    -- Jointly continuous integrand `F(τ, p) = -2 * φ R p ^ 2 * w τ p * wt τ p` on `[t, t0] × B`
    let F : ℝ × (ℝ × ℝ) → ℝ := fun a => -2 * φ R a.2 ^ 2 * w a.1 a.2 * wt a.1 a.2
    have hF_cont : ContinuousOn F (Icc t t0 ×ˢ B) := by
      have hsub : Icc t t0 ×ˢ B ⊆ Sdom := prod_mono (Icc_subset_Icc ht.1 le_rfl) (subset_univ _)
      have hφc : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => φ R a.2) (Icc t t0 ×ˢ B) :=
        ((hφ_cd R hRpos).continuous.comp continuous_snd).continuousOn
      exact (((continuousOn_const.mul (hφc.pow 2)).mul (hW_cont.mono hsub)).mul (hwt_cont.mono hsub))
    -- By FTC for each fixed `p ∈ B`: `φ R p ^ 2 * w t p ^ 2 = ∫ τ in t..t0, F (τ, p)`
    have hftc_p : ∀ p ∈ B, φ R p ^ 2 * w t p ^ 2 = ∫ τ in t..t0, F (τ, p) := by
      intro p hp
      have hcont_p : ContinuousOn (fun τ => -(φ R p ^ 2 * w τ p ^ 2)) (Icc t t0) :=
        (continuousOn_const.mul ((hW_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (s := Icc t t0) (fun τ hτ => ⟨⟨ht.1.trans hτ.1, hτ.2⟩, mem_univ p⟩)).pow 2)).neg
      have hder_p : ∀ τ ∈ Ioo t t0, HasDerivAt (fun s => -(φ R p ^ 2 * w s p ^ 2)) (F (τ, p)) τ := by
        intro τ hτ
        have h1 := hwt_deriv τ ⟨lt_of_le_of_lt ht.1 hτ.1, hτ.2⟩ p
        have h2 := ((h1.pow 2).const_mul (φ R p ^ 2)).neg
        convert h2 using 1; dsimp only [F]; ring
      have hint_p : IntervalIntegrable (fun τ => F (τ, p)) volume t t0 :=
        (hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun τ hτ => ⟨hτ, hp⟩)).intervalIntegrable_of_Icc ht.2
      have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2 hcont_p hder_p hint_p
      rw [hw_term p] at hval; linarith
    -- Fubini on `Icc t t0 × B`
    have hF_int : IntegrableOn F (Icc t t0 ×ˢ B) :=
      hF_cont.integrableOn_compact (isCompact_Icc.prod hB_comp)
    have hfub : ∫ p in B, φ R p ^ 2 * w t p ^ 2 = ∫ τ in t..t0, (∫ p in B, F (τ, p)) := by
      have h1 : ∫ p in B, φ R p ^ 2 * w t p ^ 2 = ∫ p in B, ∫ τ in Icc t t0, F (τ, p) := by
        refine setIntegral_congr_fun hB_meas fun p hp => ?_
        rw [hftc_p p hp, intervalIntegral.integral_of_le ht.2, MeasureTheory.integral_Icc_eq_integral_Ioc]
      rw [h1]
      have h2 : ∫ p in B, ∫ τ in Icc t t0, F (τ, p) = ∫ τ in Icc t t0, ∫ p in B, F (τ, p) := by
        rw [← integral_prod_symm F (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]),
          ← integral_prod F (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod])]
      rw [h2, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.2]
    rw [hfub]
    -- Pointwise bound on `∫ p in B, F (τ, p)` for `τ ∈ Ioo t t0`
    have hslice_le : ∀ τ ∈ Ioo t t0, ∫ p in B, F (τ, p) ≤ K_gron * E τ + C_tail * tail R τ := by
      intro τ hτ
      have hτ_oo : τ ∈ Ioo 0 t0 := ⟨lt_of_le_of_lt ht.1 hτ.1, hτ.2⟩
      have hτ_cc : τ ∈ Icc 0 t0 := Ioo_subset_Icc_self hτ_oo
      have hwt_eq : ∀ p, wt τ p = deriv (fun s => w s p) τ := fun p => (hwt_deriv τ hτ_oo p).deriv.symm
      have hF_split : ∀ p : ℝ × ℝ, F (τ, p) =
          2 * φ R p ^ 2 * w τ p * fderiv ℝ (w τ) p (b τ p) +
          2 * φ R p ^ 2 * w τ p * (ν τ * ((Kd ϱ d (w τ) p).1 * (g τ p).1 +
            (Kd ϱ d (w τ) p).2 * (g τ p).2)) := by
        intro p
        have heq := hpde τ hτ_oo p
        dsimp only [F]; rw [hwt_eq p]
        have hmul : -2 * φ R p ^ 2 * w τ p * deriv (fun s => w s p) τ =
            2 * φ R p ^ 2 * w τ p * (-deriv (fun s => w s p) τ) := by ring
        rw [hmul, show -deriv (fun s => w s p) τ = fderiv ℝ (w τ) p (b τ p) +
          ν τ * ((Kd ϱ d (w τ) p).1 * (g τ p).1 + (Kd ϱ d (w τ) p).2 * (g τ p).2) by linarith]
        ring
      have hadv_cont : Continuous (fun p => 2 * φ R p ^ 2 * w τ p * fderiv ℝ (w τ) p (b τ p)) :=
        ((continuous_const.mul ((hφ_cd R hRpos).continuous.pow 2)).mul (hw_slice τ hτ_cc).continuous).mul
          (((hw_slice τ hτ_cc).continuous_fderiv (by simp)).clm_apply (hb_c1 τ hτ_cc).continuous)
      have hadv_int : IntegrableOn (fun p => 2 * φ R p ^ 2 * w τ p * fderiv ℝ (w τ) p (b τ p)) B :=
        hadv_cont.continuousOn.integrableOn_compact hB_comp
      have hF_slice_int : IntegrableOn (fun p => F (τ, p)) B :=
        (hF_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun p hp => ⟨Ioo_subset_Icc_self hτ, hp⟩)).integrableOn_compact hB_comp
      have hnl_int : IntegrableOn (fun p => 2 * φ R p ^ 2 * w τ p *
          (ν τ * ((Kd ϱ d (w τ) p).1 * (g τ p).1 + (Kd ϱ d (w τ) p).2 * (g τ p).2))) B := by
        have hdiff : (fun p => 2 * φ R p ^ 2 * w τ p *
            (ν τ * ((Kd ϱ d (w τ) p).1 * (g τ p).1 + (Kd ϱ d (w τ) p).2 * (g τ p).2))) =
            fun p => F (τ, p) - 2 * φ R p ^ 2 * w τ p * fderiv ℝ (w τ) p (b τ p) := by
          funext p; linarith [hF_split p]
        rw [hdiff]; exact hF_slice_int.sub hadv_int
      rw [setIntegral_congr_fun hB_meas (fun p _ => hF_split p), integral_add hadv_int hnl_int]
      -- Bound Term 1 (advection via IBP)
      have hT1 : ∫ p in B, 2 * φ R p ^ 2 * w τ p * fderiv ℝ (w τ) p (b τ p) ≤
          C_div * E τ + C_tail * tail R τ := by
        rw [ibp_box_advection hRpos (hw_slice τ hτ_cc) (hφ_cd R hRpos) (hb_c1 τ hτ_cc) (hφ_bdry R hRpos)]
        rw [← integral_neg]
        let Bsmall : Set (ℝ × ℝ) := Icc (-(R / 4)) (R / 4) ×ˢ Icc (-(R / 4)) (R / 4)
        have hBs_meas : MeasurableSet Bsmall := measurableSet_Icc.prod measurableSet_Icc
        have hdom_int : IntegrableOn (fun p => C_div * w τ p ^ 2 +
            C_tail * Bsmallᶜ.indicator (fun p => w τ p ^ 2) p) B :=
          ((hw_L2 τ hτ_cc).1.const_mul C_div).integrableOn.add
            ((((hw_L2 τ hτ_cc).1.indicator hBs_meas.compl).const_mul C_tail).integrableOn)
        have hibp_int : IntegrableOn (fun p => -(w τ p ^ 2 * (φ R p ^ 2 *
            ((fderiv ℝ (b τ) p (1, 0)).1 + (fderiv ℝ (b τ) p (0, 1)).2) +
              2 * φ R p * fderiv ℝ (φ R) p (b τ p)))) B := by
          have hdb := (hb_c1 τ hτ_cc).continuous_fderiv (by simp)
          have hdiv : Continuous (fun p : ℝ × ℝ => (fderiv ℝ (b τ) p (1, 0)).1 + (fderiv ℝ (b τ) p (0, 1)).2) :=
            (continuous_fst.comp (hdb.clm_apply continuous_const)).add
              (continuous_snd.comp (hdb.clm_apply continuous_const))
          have hc : Continuous (fun p => -(w τ p ^ 2 * (φ R p ^ 2 *
              ((fderiv ℝ (b τ) p (1, 0)).1 + (fderiv ℝ (b τ) p (0, 1)).2) +
                2 * φ R p * fderiv ℝ (φ R) p (b τ p)))) :=
            (((hw_slice τ hτ_cc).continuous.pow 2).mul ((((hφ_cd R hRpos).continuous.pow 2).mul hdiv).add
              ((continuous_const.mul (hφ_cd R hRpos).continuous).mul
                (((hφ_cd R hRpos).continuous_fderiv (by simp)).clm_apply (hb_c1 τ hτ_cc).continuous)))).neg
          exact hc.continuousOn.integrableOn_compact hB_comp
        have hmono : ∫ p in B, -(w τ p ^ 2 * (φ R p ^ 2 *
              ((fderiv ℝ (b τ) p (1, 0)).1 + (fderiv ℝ (b τ) p (0, 1)).2) +
                2 * φ R p * fderiv ℝ (φ R) p (b τ p))) ≤
            ∫ p in B, (C_div * w τ p ^ 2 + C_tail * Bsmallᶜ.indicator (fun p => w τ p ^ 2) p) := by
          refine setIntegral_mono_on hibp_int hdom_int hB_meas fun p hp => ?_
          have hφ1 : φ R p ^ 2 ≤ 1 := by
            have hr := hφ_rng R p; nlinarith
          have hdiv1 : |φ R p ^ 2 * ((fderiv ℝ (b τ) p (1, 0)).1 + (fderiv ℝ (b τ) p (0, 1)).2)| ≤ C_div := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
            calc φ R p ^ 2 * |(fderiv ℝ (b τ) p (1, 0)).1 + (fderiv ℝ (b τ) p (0, 1)).2|
                ≤ 1 * C_div := mul_le_mul hφ1 (hb_div τ hτ_cc p) (abs_nonneg _) zero_le_one
              _ = C_div := one_mul _
          have hgrad1 : |2 * φ R p * fderiv ℝ (φ R) p (b τ p)| ≤
              C_tail * Bsmallᶜ.indicator (fun _ => (1 : ℝ)) p := by
            by_cases hps : p ∈ Bsmall
            · have hpnorm : ‖p‖ < R / 2 := by
                rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
                have h1 := abs_le.mpr hps.1; have h2 := abs_le.mpr hps.2
                exact max_lt (by linarith) (by linarith)
              rw [(hφ_grad R hR p).2 hpnorm]
              simp [indicator_of_notMem (Set.notMem_compl_iff.mpr hps)]
            · rw [indicator_of_mem hps, mul_one]
              have hpnorm : ‖p‖ ≤ R := by
                rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
                exact max_le (abs_le.mpr hp.1) (abs_le.mpr hp.2)
              have hb_le : ‖b τ p‖ ≤ (C_lin + M_b) * R := by
                have h1 := hb_growth τ hτ_cc p
                nlinarith [hR, hC_lin, hM_b, hpnorm]
              have hφ_le := (hφ_grad R hR p).1
              have hr := hφ_rng R p
              have hfd_le : |fderiv ℝ (φ R) p (b τ p)| ≤ (2 * Mϱ1 / R) * ((C_lin + M_b) * R) := by
                calc |fderiv ℝ (φ R) p (b τ p)| = ‖fderiv ℝ (φ R) p (b τ p)‖ := (Real.norm_eq_abs _).symm
                  _ ≤ ‖fderiv ℝ (φ R) p‖ * ‖b τ p‖ := (fderiv ℝ (φ R) p).le_opNorm _
                  _ ≤ (2 * Mϱ1 / R) * ((C_lin + M_b) * R) :=
                      mul_le_mul hφ_le hb_le (norm_nonneg _) (by positivity)
              have hcancel : (2 * Mϱ1 / R) * ((C_lin + M_b) * R) = 2 * Mϱ1 * (C_lin + M_b) := by
                field_simp [hRpos.ne']
              rw [hcancel] at hfd_le
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hr.1]
              dsimp only [C_tail]
              nlinarith [hr.1, hr.2, hfd_le]
          have hind_eq : w τ p ^ 2 * (C_tail * Bsmallᶜ.indicator (fun _ => (1 : ℝ)) p) =
              C_tail * Bsmallᶜ.indicator (fun q => w τ q ^ 2) p := by
            by_cases hps : p ∈ Bsmallᶜ
            · simp [indicator_of_mem hps]; ring
            · simp [indicator_of_notMem hps]
          have hneg_le : -(φ R p ^ 2 * ((fderiv ℝ (b τ) p (1, 0)).1 + (fderiv ℝ (b τ) p (0, 1)).2) +
              2 * φ R p * fderiv ℝ (φ R) p (b τ p)) ≤
              C_div + C_tail * Bsmallᶜ.indicator (fun _ => (1 : ℝ)) p := by
            have h1 := (abs_le.mp hdiv1).1; have h2 := (abs_le.mp hgrad1).1
            linarith
          have hmul := mul_le_mul_of_nonneg_left hneg_le (sq_nonneg (w τ p))
          linarith [hmul, hind_eq]
        refine hmono.trans ?_
        rw [integral_add (((hw_L2 τ hτ_cc).1.const_mul C_div).integrableOn)
          ((((hw_L2 τ hτ_cc).1.indicator hBs_meas.compl).const_mul C_tail).integrableOn),
          integral_const_mul, integral_const_mul]
        have hle1 : ∫ p in B, w τ p ^ 2 ≤ E τ :=
          setIntegral_le_integral (hw_L2 τ hτ_cc).1 (Eventually.of_forall fun _ => sq_nonneg _)
        have hle2 : ∫ p in B, Bsmallᶜ.indicator (fun p => w τ p ^ 2) p ≤ tail R τ := by
          rw [htail_eq R hR τ hτ_cc, ← integral_indicator hBs_meas.compl]
          exact setIntegral_le_integral ((hw_L2 τ hτ_cc).1.indicator hBs_meas.compl)
            (Eventually.of_forall fun p => indicator_nonneg (fun _ _ => sq_nonneg _) p)
        exact add_le_add (mul_le_mul_of_nonneg_left hle1 hC_div) (mul_le_mul_of_nonneg_left hle2 hC_tail_nn)
      -- Bound Term 2 (nonlocal term via `hCZ`)
      have hT2 : ∫ p in B, 2 * φ R p ^ 2 * w τ p *
          (ν τ * ((Kd ϱ d (w τ) p).1 * (g τ p).1 + (Kd ϱ d (w τ) p).2 * (g τ p).2)) ≤
          2 * M_g * (1 + C_CZ) * E τ := by
        obtain ⟨hKd_int, hKd_le⟩ := hCZ hd hRpos (hw_slice τ hτ_cc) (hw_L2 τ hτ_cc).1
        have hdom_int : IntegrableOn (fun p => 2 * M_g * (w τ p ^ 2 + ‖Kd ϱ d (w τ) p‖ ^ 2)) B :=
          (((hw_L2 τ hτ_cc).1.integrableOn).add hKd_int).const_mul (2 * M_g)
        have hmono : ∫ p in B, 2 * φ R p ^ 2 * w τ p *
            (ν τ * ((Kd ϱ d (w τ) p).1 * (g τ p).1 + (Kd ϱ d (w τ) p).2 * (g τ p).2)) ≤
            ∫ p in B, 2 * M_g * (w τ p ^ 2 + ‖Kd ϱ d (w τ) p‖ ^ 2) := by
          refine setIntegral_mono_on hnl_int hdom_int hB_meas fun p _ => ?_
          have hφ1 : φ R p ^ 2 ≤ 1 := by have hr := hφ_rng R p; nlinarith
          have hdot : |(Kd ϱ d (w τ) p).1 * (g τ p).1 + (Kd ϱ d (w τ) p).2 * (g τ p).2| ≤
              2 * M_g * ‖Kd ϱ d (w τ) p‖ := by
            have hk1 : |(Kd ϱ d (w τ) p).1| ≤ ‖Kd ϱ d (w τ) p‖ := le_max_left _ _
            have hk2 : |(Kd ϱ d (w τ) p).2| ≤ ‖Kd ϱ d (w τ) p‖ := le_max_right _ _
            have hg1 : |(g τ p).1| ≤ M_g := (le_max_left _ _).trans (hg_bd τ hτ_cc p)
            have hg2 : |(g τ p).2| ≤ M_g := (le_max_right _ _).trans (hg_bd τ hτ_cc p)
            calc |(Kd ϱ d (w τ) p).1 * (g τ p).1 + (Kd ϱ d (w τ) p).2 * (g τ p).2|
                ≤ |(Kd ϱ d (w τ) p).1 * (g τ p).1| + |(Kd ϱ d (w τ) p).2 * (g τ p).2| := abs_add_le _ _
              _ = |(Kd ϱ d (w τ) p).1| * |(g τ p).1| + |(Kd ϱ d (w τ) p).2| * |(g τ p).2| := by
                  rw [abs_mul, abs_mul]
              _ ≤ ‖Kd ϱ d (w τ) p‖ * M_g + ‖Kd ϱ d (w τ) p‖ * M_g :=
                  add_le_add (mul_le_mul hk1 hg1 (abs_nonneg _) (norm_nonneg _))
                    (mul_le_mul hk2 hg2 (abs_nonneg _) (norm_nonneg _))
              _ = 2 * M_g * ‖Kd ϱ d (w τ) p‖ := by ring
          have habs : |2 * φ R p ^ 2 * w τ p * (ν τ * ((Kd ϱ d (w τ) p).1 * (g τ p).1 +
              (Kd ϱ d (w τ) p).2 * (g τ p).2))| ≤ 2 * M_g * (2 * |w τ p| * ‖Kd ϱ d (w τ) p‖) := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_nonneg (sq_nonneg _)]
            have h1 : φ R p ^ 2 * |ν τ| ≤ 1 := by
              calc φ R p ^ 2 * |ν τ| ≤ 1 * 1 := mul_le_mul hφ1 (hν_bd τ hτ_cc) (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            have h2 : 2 * φ R p ^ 2 * |w τ p| * (|ν τ| * |(Kd ϱ d (w τ) p).1 * (g τ p).1 +
                (Kd ϱ d (w τ) p).2 * (g τ p).2|) =
                (φ R p ^ 2 * |ν τ|) * (2 * |w τ p| * |(Kd ϱ d (w τ) p).1 * (g τ p).1 +
                  (Kd ϱ d (w τ) p).2 * (g τ p).2|) := by ring
            rw [h2]
            calc (φ R p ^ 2 * |ν τ|) * (2 * |w τ p| * |(Kd ϱ d (w τ) p).1 * (g τ p).1 +
                  (Kd ϱ d (w τ) p).2 * (g τ p).2|)
                ≤ 1 * (2 * |w τ p| * (2 * M_g * ‖Kd ϱ d (w τ) p‖)) :=
                  mul_le_mul h1 (mul_le_mul_of_nonneg_left hdot (by positivity))
                    (by positivity) zero_le_one
              _ = 2 * M_g * (2 * |w τ p| * ‖Kd ϱ d (w τ) p‖) := by ring
          have hamgm : 2 * |w τ p| * ‖Kd ϱ d (w τ) p‖ ≤ w τ p ^ 2 + ‖Kd ϱ d (w τ) p‖ ^ 2 := by
            nlinarith [sq_nonneg (|w τ p| - ‖Kd ϱ d (w τ) p‖), sq_abs (w τ p)]
          exact (le_abs_self _).trans (habs.trans (mul_le_mul_of_nonneg_left hamgm (by positivity)))
        refine hmono.trans ?_
        rw [integral_const_mul, integral_add (hw_L2 τ hτ_cc).1.integrableOn hKd_int]
        have hle1 : ∫ p in B, w τ p ^ 2 ≤ E τ :=
          setIntegral_le_integral (hw_L2 τ hτ_cc).1 (Eventually.of_forall fun _ => sq_nonneg _)
        have hsum : (∫ p in B, w τ p ^ 2) + ∫ p in B, ‖Kd ϱ d (w τ) p‖ ^ 2 ≤ (1 + C_CZ) * E τ := by
          dsimp only [E] at hle1 ⊢; linarith
        calc 2 * M_g * ((∫ p in B, w τ p ^ 2) + ∫ p in B, ‖Kd ϱ d (w τ) p‖ ^ 2)
            ≤ 2 * M_g * ((1 + C_CZ) * E τ) := mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = 2 * M_g * (1 + C_CZ) * E τ := by ring
      dsimp only [K_gron]; linarith [hT1, hT2]
    -- Integrate `hslice_le` over `τ ∈ [t, t0]`
    have hlhs_int : IntervalIntegrable (fun τ => ∫ p in B, F (τ, p)) volume t t0 := by
      have hF_prod : Integrable F ((volume.restrict (Icc t t0)).prod (volume.restrict B)) := by
        rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hF_int
      have h1 : IntegrableOn (fun τ => ∫ p in B, F (τ, p)) (Icc t t0) :=
        hF_prod.integral_prod_left
      rwa [intervalIntegrable_iff_integrableOn_Icc_of_le ht.2]
    have hEt_int : IntervalIntegrable E volume t t0 :=
      hE_int.mono_set (by rw [uIcc_of_le ht.2, uIcc_of_le ht0.le]; exact Icc_subset_Icc ht.1 le_rfl)
    have htail_t_int : IntervalIntegrable (tail R) volume t t0 :=
      (htail_int R hR).mono_set (by rw [uIcc_of_le ht.2, uIcc_of_le ht0.le]; exact Icc_subset_Icc ht.1 le_rfl)
    have hrhs_int : IntervalIntegrable (fun τ => K_gron * E τ + C_tail * tail R τ) volume t t0 :=
      (hEt_int.const_mul K_gron).add (htail_t_int.const_mul C_tail)
    have hmono_t : ∫ τ in t..t0, (∫ p in B, F (τ, p)) ≤
        ∫ τ in t..t0, (K_gron * E τ + C_tail * tail R τ) := by
      rw [intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le ht.2]
      refine setIntegral_mono_ae_restrict hlhs_int.1 hrhs_int.1 ?_
      have hae : ∀ᵐ τ ∂(volume.restrict (Ioc t t0)), τ ∈ Ioo t t0 := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        have hsing : volume ({t0} : Set ℝ) = 0 := volume_singleton
        filter_upwards [compl_mem_ae_iff.mpr hsing] with τ hτne hτmem
        exact ⟨hτmem.1, lt_of_le_of_ne hτmem.2 hτne⟩
      exact hae.mono fun τ hτ => hslice_le τ hτ
    refine hmono_t.trans_eq ?_
    rw [intervalIntegral.integral_add (hEt_int.const_mul K_gron) (htail_t_int.const_mul C_tail),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  -- Step 3: Pass `R = (n + 1 : ℝ) → ∞` to obtain `E t ≤ K_gron * ∫ τ in t..t0, E τ`.
  have hE_gron : ∀ t ∈ Icc 0 t0, E t ≤ K_gron * ∫ τ in t..t0, E τ := by
    intro t ht
    have hL_tend : Tendsto (fun n : ℕ =>
        ∫ p in Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) ×ˢ
          Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ),
          φ ((n + 1 : ℕ) : ℝ) p ^ 2 * w t p ^ 2) atTop (𝓝 (E t)) := by
      have heq : ∀ n : ℕ,
          ∫ p in Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) ×ˢ
            Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ),
            φ ((n + 1 : ℕ) : ℝ) p ^ 2 * w t p ^ 2 =
          ∫ p : ℝ × ℝ, (Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) ×ˢ
            Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)).indicator
            (fun p => φ ((n + 1 : ℕ) : ℝ) p ^ 2 * w t p ^ 2) p := fun n =>
        (integral_indicator (measurableSet_Icc.prod measurableSet_Icc)).symm
      simp_rw [heq]
      refine tendsto_integral_of_dominated_convergence (fun p => w t p ^ 2) ?_ (hw_L2 t ht).1 ?_ ?_
      · intro n
        exact (((hφ_cd _ (by positivity)).continuous.pow 2).mul
          ((hw_slice t ht).continuous.pow 2)).aestronglyMeasurable.indicator
          (measurableSet_Icc.prod measurableSet_Icc)
      · intro n
        refine Eventually.of_forall fun p => ?_
        rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) _)]
        refine (indicator_le_self' (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) p).trans ?_
        have hr := hφ_rng ((n + 1 : ℕ) : ℝ) p
        have hsq : φ ((n + 1 : ℕ) : ℝ) p ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (w t p)]
      · refine Eventually.of_forall fun p => ?_
        have hev : ∀ᶠ n : ℕ in atTop,
            (Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) ×ˢ
              Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ)).indicator
              (fun q => φ ((n + 1 : ℕ) : ℝ) q ^ 2 * w t q ^ 2) p = w t p ^ 2 := by
          obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖p‖)
          filter_upwards [eventually_ge_atTop N] with n hn
          have hRpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          have hlt : 2 * ‖p‖ < ((n + 1 : ℕ) : ℝ) :=
            lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
          have hmem : p ∈ Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) ×ˢ
              Icc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) :=
            ⟨abs_le.mp (by have : |p.1| ≤ ‖p‖ := le_max_left _ _; linarith [norm_nonneg p]),
             abs_le.mp (by have : |p.2| ≤ ‖p‖ := le_max_right _ _; linarith [norm_nonneg p])⟩
          have h1 : |p.1 / ((n + 1 : ℕ) : ℝ)| ≤ 1 / 2 := by
            rw [abs_div, abs_of_pos hRpos, div_le_iff₀ hRpos]
            have : |p.1| ≤ ‖p‖ := le_max_left _ _; linarith
          have h2 : |p.2 / ((n + 1 : ℕ) : ℝ)| ≤ 1 / 2 := by
            rw [abs_div, abs_of_pos hRpos, div_le_iff₀ hRpos]
            have : |p.2| ≤ ‖p‖ := le_max_right _ _; linarith
          rw [indicator_of_mem hmem]; dsimp only [φ]
          rw [ϱ.one _ h1, ϱ.one _ h2]; ring
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    have hR_tend : Tendsto (fun n : ℕ => ∫ τ in t..t0, tail ((n + 1 : ℕ) : ℝ) τ) atTop (𝓝 0) := by
      simp_rw [intervalIntegral.integral_of_le ht.2]
      have h0 : (0 : ℝ) = ∫ _ in Ioc t t0, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun _ => M0) ?_
        (integrableOn_const isCompact_Icc.measure_lt_top.ne |>.mono_set Ioc_subset_Icc_self) ?_ ?_
      · intro n
        have h1 : 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        exact ((htail_int _ h1).mono_set
          (by rw [uIcc_of_le ht.2, uIcc_of_le ht0.le]; exact Icc_subset_Icc ht.1 le_rfl)).1.aestronglyMeasurable
      · intro n
        have h1 : 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        have hτ_cc : τ ∈ Icc 0 t0 := ⟨ht.1.trans hτ.1.le, hτ.2⟩
        rw [htail_eq _ h1 τ hτ_cc, Real.norm_of_nonneg (setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc).compl (fun _ _ => sq_nonneg _))]
        exact (setIntegral_le_integral (hw_L2 τ hτ_cc).1 (Eventually.of_forall fun _ => sq_nonneg _)).trans (hw_L2 τ hτ_cc).2
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        have hτ_cc : τ ∈ Icc 0 t0 := ⟨ht.1.trans hτ.1.le, hτ.2⟩
        have hsub : Tendsto (fun n : ℕ => ∫ p in Icc (-(((n + 1 : ℕ) : ℝ) / 4)) ((((n + 1 : ℕ) : ℝ) / 4)) ×ˢ
            Icc (-(((n + 1 : ℕ) : ℝ) / 4)) ((((n + 1 : ℕ) : ℝ) / 4)), w τ p ^ 2) atTop (𝓝 (E τ)) := by
          have heq : ∀ n : ℕ,
              ∫ p in Icc (-(((n + 1 : ℕ) : ℝ) / 4)) ((((n + 1 : ℕ) : ℝ) / 4)) ×ˢ
                Icc (-(((n + 1 : ℕ) : ℝ) / 4)) ((((n + 1 : ℕ) : ℝ) / 4)), w τ p ^ 2 =
              ∫ p : ℝ × ℝ, (Icc (-(((n + 1 : ℕ) : ℝ) / 4)) ((((n + 1 : ℕ) : ℝ) / 4)) ×ˢ
                Icc (-(((n + 1 : ℕ) : ℝ) / 4)) ((((n + 1 : ℕ) : ℝ) / 4))).indicator (fun p => w τ p ^ 2) p := fun n =>
            (integral_indicator (measurableSet_Icc.prod measurableSet_Icc)).symm
          simp_rw [heq]
          refine tendsto_integral_of_dominated_convergence (fun p => w τ p ^ 2) ?_ (hw_L2 τ hτ_cc).1 ?_ ?_
          · intro n
            exact ((hw_slice τ hτ_cc).continuous.pow 2).aestronglyMeasurable.indicator
              (measurableSet_Icc.prod measurableSet_Icc)
          · intro n
            refine Eventually.of_forall fun p => ?_
            rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => sq_nonneg _) _)]
            exact indicator_le_self' (fun _ _ => sq_nonneg _) p
          · refine Eventually.of_forall fun p => ?_
            have hev : ∀ᶠ n : ℕ in atTop,
                (Icc (-(((n + 1 : ℕ) : ℝ) / 4)) ((((n + 1 : ℕ) : ℝ) / 4)) ×ˢ
                  Icc (-(((n + 1 : ℕ) : ℝ) / 4)) ((((n + 1 : ℕ) : ℝ) / 4))).indicator (fun q => w τ q ^ 2) p = w τ p ^ 2 := by
              obtain ⟨N, hN⟩ := exists_nat_gt (4 * ‖p‖)
              filter_upwards [eventually_ge_atTop N] with n hn
              have hlt : 4 * ‖p‖ < ((n + 1 : ℕ) : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
              have hmem : p ∈ Icc (-(((n + 1 : ℕ) : ℝ) / 4)) ((((n + 1 : ℕ) : ℝ) / 4)) ×ˢ
                  Icc (-(((n + 1 : ℕ) : ℝ) / 4)) ((((n + 1 : ℕ) : ℝ) / 4)) :=
                ⟨abs_le.mp (by have : |p.1| ≤ ‖p‖ := le_max_left _ _; linarith),
                 abs_le.mp (by have : |p.2| ≤ ‖p‖ := le_max_right _ _; linarith)⟩
              exact indicator_of_mem hmem _
            exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
        have hsub0 : Tendsto (fun n : ℕ => E τ - ∫ p in Icc (-(((n + 1 : ℕ) : ℝ) / 4)) ((((n + 1 : ℕ) : ℝ) / 4)) ×ˢ
            Icc (-(((n + 1 : ℕ) : ℝ) / 4)) ((((n + 1 : ℕ) : ℝ) / 4)), w τ p ^ 2) atTop (𝓝 (E τ - E τ)) :=
          tendsto_const_nhds.sub hsub
        simpa only [tail, sub_self] using hsub0
    have hRHS_tend : Tendsto (fun n : ℕ => K_gron * (∫ τ in t..t0, E τ) +
        C_tail * (∫ τ in t..t0, tail ((n + 1 : ℕ) : ℝ) τ)) atTop
        (𝓝 (K_gron * (∫ τ in t..t0, E τ) + C_tail * 0)) :=
      tendsto_const_nhds.add (hR_tend.const_mul C_tail)
    rw [mul_zero, add_zero] at hRHS_tend
    exact le_of_tendsto_of_tendsto hL_tend hRHS_tend (Eventually.of_forall fun n =>
      hEphi_le ((n + 1 : ℕ) : ℝ) (by exact_mod_cast Nat.succ_pos n) t ht)
  -- Step 4: Iterated Grönwall gives `E t = 0`, hence `w t p = 0` everywhere by continuity!
  have hE_zero := gronwall_iter_zero ht0.le hM0 hK_gron_nn hE_int
    (fun t ht => ⟨integral_nonneg fun _ => sq_nonneg _, (hw_L2 t ht).2⟩) hE_gron
  intro t ht p
  have hae : (fun q => w t q ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (hw_L2 t ht).1).mp (hE_zero t ht)
  have hcont_sq : Continuous (fun q => w t q ^ 2) := (hw_slice t ht).continuous.pow 2
  have hsq0 : w t p ^ 2 = 0 := congrFun (hcont_sq.ae_eq_iff_eq volume continuous_const |>.mp hae) p
  exact sq_eq_zero_iff.mp hsq0

/-! ### Part 2: Global characteristics with linear growth and transport properties -/

/-- 1-Lipschitz projection of `ℝ × ℝ` onto the `‖·‖_∞`-ball `[-R, R]²`. -/
def clampBox (R : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (max (-R) (min R z.1), max (-R) (min R z.2))

lemma norm_clampBox_le {R : ℝ} (hR : 0 ≤ R) (z : ℝ × ℝ) : ‖clampBox R z‖ ≤ R := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  refine max_le (abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
    (abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)

lemma clampBox_eq_self {R : ℝ} {z : ℝ × ℝ} (hz : ‖z‖ ≤ R) : clampBox R z = z := by
  have h1 := abs_le.mp ((le_max_left |z.1| |z.2|).trans hz)
  have h2 := abs_le.mp ((le_max_right |z.1| |z.2|).trans hz)
  ext <;> simp [clampBox, min_eq_right h1.2, max_eq_right h1.1, min_eq_right h2.2, max_eq_right h2.1]

lemma lipschitzWith_clampBox (R : ℝ) : LipschitzWith 1 (clampBox R) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, Prod.norm_def, Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, clampBox]
  have h1d : ∀ a b : ℝ, |max (-R) (min R a) - max (-R) (min R b)| ≤ |a - b| := fun a b => by
    have h1 := abs_max_sub_max_le_abs (min R a) (min R b) (-R)
    have h2 : |min R a - min R b| ≤ |a - b| := by
      rcases le_total R a with ha | ha <;> rcases le_total R b with hb | hb
      · simp [min_eq_left ha, min_eq_left hb]
      · simp only [min_eq_left ha, min_eq_right hb, abs_le]
        constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
      · simp only [min_eq_right ha, min_eq_left hb, abs_le]
        constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
      · simp [min_eq_right ha, min_eq_right hb]
    simpa [max_comm] using h1.trans h2
  exact max_le ((h1d x.1 y.1).trans (le_max_left _ _)) ((h1d x.2 y.2).trans (le_max_right _ _))

/-- Global existence of characteristics on `[0, t₀]` through any `(t_*, p)` for a velocity with
uniform spatial Lipschitz constant `K` and linear spatial growth `‖u t z‖ ≤ K ‖z‖ + M`. -/
lemma exists_char_linear_growth {t0 K M : ℝ} (ht0 : 0 ≤ t0) (hK : 0 ≤ K) (hM : 0 ≤ M)
    {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hcont : ∀ z, ContinuousOn (fun t => u t z) (Icc 0 t0))
    (hlip : ∀ t ∈ Icc 0 t0, ∀ z₁ z₂, ‖u t z₁ - u t z₂‖ ≤ K * ‖z₁ - z₂‖)
    (hgrow : ∀ t ∈ Icc 0 t0, ∀ z, ‖u t z‖ ≤ K * ‖z‖ + M)
    {tstar : ℝ} (htstar : tstar ∈ Icc 0 t0) (p : ℝ × ℝ) :
    ∃ γ : ℝ → ℝ × ℝ, γ tstar = p ∧
      ∀ t ∈ Icc 0 t0, HasDerivWithinAt γ (u t (γ t)) (Icc 0 t0) t := by
  let R : ℝ := (‖p‖ + M * t0 + 1) * exp (K * t0) + 1
  have hR_pos : 0 < R := by positivity
  let ut : ℝ → ℝ × ℝ → ℝ × ℝ := fun t z => u t (clampBox R z)
  let M_trunc : ℝ≥0 := ⟨K * R + M, by positivity⟩
  let K_nn : ℝ≥0 := ⟨K, hK⟩
  have hut_lip : ∀ t ∈ Icc 0 t0, LipschitzWith K_nn (ut t) := fun t ht => by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have h1 := hlip t ht (clampBox R z₁) (clampBox R z₂)
    have h2 : ‖clampBox R z₁ - clampBox R z₂‖ ≤ ‖z₁ - z₂‖ := by
      simpa [dist_eq_norm] using (lipschitzWith_clampBox R).dist_le_mul z₁ z₂
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hK)
  have hut_bd : ∀ t ∈ Icc 0 t0, ∀ z, ‖ut t z‖ ≤ M_trunc := fun t ht z => by
    exact (hgrow t ht (clampBox R z)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (norm_clampBox_le hR_pos.le z) hK) le_rfl)
  have hpl : IsPicardLindelof ut (tmin := 0) (tmax := t0) ⟨tstar, htstar⟩ p
      (M_trunc * t0.toNNReal) 0 M_trunc K_nn :=
    { lipschitzOnWith := fun t ht => (hut_lip t ht).lipschitzOnWith
      continuousOn := fun z _ => hcont (clampBox R z)
      norm_le := fun t ht z _ => hut_bd t ht z
      mul_max_le := by
        simp only [sub_zero, NNReal.coe_mul, NNReal.coe_zero, Real.coe_toNNReal t0 ht0]
        refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) M_trunc.2 <;> linarith [htstar.1, htstar.2] }
  obtain ⟨γ, hγ_star, hγ_der⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  -- Show `‖γ t‖ ≤ R` for ALL `t ∈ Icc 0 t0` via Grönwall forward and backward from `tstar`.
  have hγ_norm_le : ∀ t ∈ Icc 0 t0, ‖γ t‖ ≤ R := by
    have hgron_fwd : ∀ t ∈ Icc tstar t0, ‖γ t‖ ≤ gronwallBound ‖p‖ K M (t - tstar) := by
      have hγc : ContinuousOn γ (Icc tstar t0) :=
        fun s hs => (hγ_der s ⟨htstar.1.trans hs.1, hs.2⟩).continuousWithinAt.mono (Icc_subset_Icc htstar.1 le_rfl)
      have hkey := norm_le_gronwallBound_of_norm_deriv_right_le (f := γ) (f' := fun s => ut s (γ s))
        (δ := ‖p‖) (K := K) (ε := M) (a := tstar) (b := t0) hγc
        (fun s hs => (hγ_der s ⟨htstar.1.trans hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem ⟨htstar.1.trans hs.1, hs.2⟩))
        (by rw [hγ_star])
        (fun s hs => by
          have hs' : s ∈ Icc 0 t0 := ⟨htstar.1.trans hs.1, hs.2.le⟩
          have h1 := hgrow s hs' (clampBox R (γ s))
          have h2 : ‖clampBox R (γ s)‖ ≤ ‖γ s‖ := by
            have h0 : clampBox R 0 = 0 := clampBox_eq_self (by simp [hR_pos.le])
            have hlip1 := (lipschitzWith_clampBox R).dist_le_mul (γ s) 0
            simpa [h0, dist_eq_norm] using hlip1
          exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 hK) le_rfl))
      exact hkey
    have hgron_bwd : ∀ t ∈ Icc 0 tstar, ‖γ t‖ ≤ gronwallBound ‖p‖ K M (tstar - t) := by
      let δ : ℝ → ℝ × ℝ := fun s => γ (tstar - s)
      have hmem : ∀ s ∈ Icc 0 tstar, tstar - s ∈ Icc 0 t0 := fun s hs =>
        ⟨by linarith [hs.2], by linarith [hs.1, htstar.2]⟩
      have hδ : ∀ s ∈ Icc 0 tstar, HasDerivWithinAt δ (-(ut (tstar - s) (γ (tstar - s)))) (Icc 0 tstar) s := by
        intro s hs
        have h1 : HasDerivWithinAt (fun r : ℝ => tstar - r) (-1) (Icc 0 tstar) s :=
          ((hasDerivAt_id s).const_sub tstar).hasDerivWithinAt
        have h2 : HasDerivWithinAt δ ((-1 : ℝ) • ut (tstar - s) (γ (tstar - s))) (Icc 0 tstar) s :=
          (hγ_der (tstar - s) (hmem s hs)).scomp s h1 hmem
        simpa using h2
      have hkey := norm_le_gronwallBound_of_norm_deriv_right_le (f := δ)
        (f' := fun s => -(ut (tstar - s) (γ (tstar - s)))) (δ := ‖p‖) (K := K) (ε := M)
        (a := 0) (b := tstar) (fun s hs => (hδ s hs).continuousWithinAt)
        (fun s hs => (hδ s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
        (by simp [δ, hγ_star])
        (fun s hs => by
          rw [norm_neg]
          have hs' := hmem s (Ico_subset_Icc_self hs)
          have h1 := hgrow _ hs' (clampBox R (γ (tstar - s)))
          have h2 : ‖clampBox R (γ (tstar - s))‖ ≤ ‖γ (tstar - s)‖ := by
            have h0 : clampBox R 0 = 0 := clampBox_eq_self (by simp [hR_pos.le])
            simpa [h0, dist_eq_norm] using (lipschitzWith_clampBox R).dist_le_mul (γ (tstar - s)) 0
          exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 hK) le_rfl))
      intro t ht
      have := hkey (tstar - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simpa [δ] using this
    have hgb_le : ∀ x ∈ Icc 0 t0, gronwallBound ‖p‖ K M x ≤ R := by
      intro x hx
      unfold gronwallBound
      split_ifs with hK0
      · have h1 : M * x ≤ M * t0 := mul_le_mul_of_nonneg_left hx.2 hM
        dsimp only [R]; rw [hK0, zero_mul, Real.exp_zero, mul_one]; linarith
      · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
        have hexp_le : exp (K * x) - 1 ≤ K * x * exp (K * x) := by
          have h1 : 1 - K * x ≤ exp (-(K * x)) := by linarith [Real.add_one_le_exp (-(K * x))]
          have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (K * x)).le
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
          nlinarith
        have hterm2 : M / K * (exp (K * x) - 1) ≤ M * x * exp (K * x) := by
          calc M / K * (exp (K * x) - 1) ≤ M / K * (K * x * exp (K * x)) :=
                mul_le_mul_of_nonneg_left hexp_le (by positivity)
            _ = M * x * exp (K * x) := by field_simp [hKpos.ne']
        have hexp_mono : exp (K * x) ≤ exp (K * t0) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hK)
        have hMx_le : M * x ≤ M * t0 := mul_le_mul_of_nonneg_left hx.2 hM
        calc ‖p‖ * exp (K * x) + M / K * (exp (K * x) - 1)
            ≤ ‖p‖ * exp (K * x) + M * x * exp (K * x) := add_le_add le_rfl hterm2
          _ = (‖p‖ + M * x) * exp (K * x) := by ring
          _ ≤ (‖p‖ + M * t0 + 1) * exp (K * t0) :=
              mul_le_mul (by linarith) hexp_mono (exp_pos _).le (by positivity)
          _ ≤ R := by dsimp only [R]; linarith
    intro t ht
    rcases le_total tstar t with h | h
    · exact (hgron_fwd t ⟨h, ht.2⟩).trans (hgb_le (t - tstar) ⟨by linarith, by linarith [htstar.1, ht.2]⟩)
    · exact (hgron_bwd t ⟨ht.1, h⟩).trans (hgb_le (tstar - t) ⟨by linarith, by linarith [ht.1, htstar.2]⟩)
  refine ⟨γ, hγ_star, fun t ht => ?_⟩
  have hcl : clampBox R (γ t) = γ t := clampBox_eq_self (hγ_norm_le t ht)
  simpa only [ut, hcl] using hγ_der t ht

/-- A `C¹([0, t₀] × ℝ²)` solution of `∂_t W + u · ∇W = 0` is constant along any characteristic
of `u` on `[0, t₀]`. -/
lemma c1_transport_eq_along_char {t0 : ℝ} (ht0 : 0 ≤ t0) {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    {W : ℝ → ℝ × ℝ → ℝ}
    (hW_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => W a.1 a.2) (Icc 0 t0 ×ˢ univ))
    (hW_eqn : ∀ t ∈ Ioo 0 t0, ∀ p : ℝ × ℝ,
      deriv (fun s => W s p) t + fderiv ℝ (W t) p (u t p) = 0)
    {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t ∈ Icc 0 t0, HasDerivWithinAt γ (u t (γ t)) (Icc 0 t0) t) :
    ∀ t ∈ Icc 0 t0, W t (γ t) = W t0 (γ t0) := by
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rfl
  let F : ℝ × (ℝ × ℝ) → ℝ := fun a => W a.1 a.2
  let g : ℝ → ℝ := fun s => W s (γ s)
  have hγc : ContinuousOn γ (Icc t t0) :=
    fun s hs => (hγ s ⟨ht.1.trans hs.1, hs.2⟩).continuousWithinAt.mono (Icc_subset_Icc ht.1 le_rfl)
  have hgc : ContinuousOn g (Icc t t0) :=
    hW_c1.continuousOn.comp (continuousOn_id.prodMk hγc) (fun s hs => ⟨⟨ht.1.trans hs.1, hs.2⟩, mem_univ _⟩)
  have hgd : ∀ s ∈ Ioo t t0, HasDerivAt g 0 s := by
    intro s hs
    have hs_oo : s ∈ Ioo 0 t0 := ⟨lt_of_le_of_lt ht.1 hs.1, hs.2⟩
    have hs_cc : s ∈ Icc 0 t0 := Ioo_subset_Icc_self hs_oo
    have hnhds : Icc 0 t0 ×ˢ (univ : Set (ℝ × ℝ)) ∈ 𝓝 (s, γ s) :=
      prod_mem_nhds (Icc_mem_nhds hs_oo.1 hs_oo.2) Filter.univ_mem
    have hF' : HasFDerivAt F (fderiv ℝ F (s, γ s)) (s, γ s) :=
      ((hW_c1.differentiableOn (by simp) (s, γ s) ⟨hs_cc, mem_univ _⟩).differentiableAt hnhds).hasFDerivAt
    have hγ' : HasDerivAt γ (u s (γ s)) s := (hγ s hs_cc).hasDerivAt (Icc_mem_nhds hs_oo.1 hs_oo.2)
    have hcomp : HasDerivAt g (fderiv ℝ F (s, γ s) ((1 : ℝ), u s (γ s))) s :=
      HasFDerivAt.comp_hasDerivAt (l := F) s hF' ((hasDerivAt_id s).prodMk hγ')
    have ht1 : HasDerivAt (fun r => W r (γ s)) (fderiv ℝ F (s, γ s) ((1 : ℝ), (0 : ℝ × ℝ))) s :=
      HasFDerivAt.comp_hasDerivAt (l := F) s hF' ((hasDerivAt_id s).prodMk (hasDerivAt_const s (γ s)))
    have hx1 : HasFDerivAt (W s) ((fderiv ℝ F (s, γ s)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) (γ s) :=
      hF'.comp (γ s) (hasFDerivAt_prodMk_right s (γ s))
    have e := hW_eqn s hs_oo (γ s)
    rw [ht1.deriv, hx1.fderiv] at e
    have hz : fderiv ℝ F (s, γ s) ((1 : ℝ), u s (γ s)) = 0 := by
      have : ((1 : ℝ), u s (γ s)) = ((1 : ℝ), (0 : ℝ × ℝ)) + ((0 : ℝ), u s (γ s)) := by simp
      rw [this, map_add]; simpa using e
    rwa [hz] at hcomp
  obtain ⟨c, _, hc'⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hlt hgc hgd
  have hne : t0 - t ≠ 0 := by linarith
  have := (eq_div_iff hne).mp hc'
  dsimp only [g] at this; linarith

/-- Combined transport consequences on `[0, t₀]`:
1. If `u t` is odd and `W t₀` is even, then `W t` is even for all `t ∈ [0, t₀]`.
2. If `|(u t z).2| ≤ M_v` everywhere, then for every `(t, p)` there is `q` with
   `W t p = W t₀ q` and `|q.2 - p.2| ≤ M_v * t₀`. -/
lemma transport_even_and_vertical_disp {t0 K M M_v : ℝ} (ht0 : 0 ≤ t0) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hMv : 0 ≤ M_v) {u : ℝ → ℝ × ℝ → ℝ × ℝ} {W : ℝ → ℝ × ℝ → ℝ}
    (hcont : ∀ z, ContinuousOn (fun t => u t z) (Icc 0 t0))
    (hlip : ∀ t ∈ Icc 0 t0, ∀ z₁ z₂, ‖u t z₁ - u t z₂‖ ≤ K * ‖z₁ - z₂‖)
    (hgrow : ∀ t ∈ Icc 0 t0, ∀ z, ‖u t z‖ ≤ K * ‖z‖ + M)
    (hodd : ∀ t ∈ Icc 0 t0, ∀ z, u t (-z) = -u t z)
    (hvert : ∀ t ∈ Icc 0 t0, ∀ z, |(u t z).2| ≤ M_v)
    (hW_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => W a.1 a.2) (Icc 0 t0 ×ˢ univ))
    (hW_even0 : ∀ z, W t0 (-z) = W t0 z)
    (hW_eqn : ∀ t ∈ Ioo 0 t0, ∀ p : ℝ × ℝ,
      deriv (fun s => W s p) t + fderiv ℝ (W t) p (u t p) = 0) :
    (∀ t ∈ Icc 0 t0, ∀ p : ℝ × ℝ, W t (-p) = W t p) ∧
    (∀ t ∈ Icc 0 t0, ∀ p : ℝ × ℝ, ∃ q : ℝ × ℝ, W t p = W t0 q ∧ |q.2 - p.2| ≤ M_v * t0) := by
  constructor
  · intro t ht p
    obtain ⟨γ, hγt, hγd⟩ := exists_char_linear_growth ht0 hK hM hcont hlip hgrow ht p
    have hneg_d : ∀ s ∈ Icc 0 t0, HasDerivWithinAt (fun r => -(γ r)) (u s (-(γ s))) (Icc 0 t0) s := by
      intro s hs; rw [hodd s hs (γ s)]; exact (hγd s hs).neg
    have h1 := c1_transport_eq_along_char ht0 hW_c1 hW_eqn hγd t ht
    have h2 := c1_transport_eq_along_char ht0 hW_c1 hW_eqn hneg_d t ht
    rw [hγt] at h1 h2
    rw [h2, hW_even0, ← h1]
  · intro t ht p
    obtain ⟨γ, hγt, hγd⟩ := exists_char_linear_growth ht0 hK hM hcont hlip hgrow ht p
    refine ⟨γ t0, ?_, ?_⟩
    · have h1 := c1_transport_eq_along_char ht0 hW_c1 hW_eqn hγd t ht
      rwa [hγt] at h1
    · have h2d : ∀ s ∈ Icc t t0, HasDerivWithinAt (fun r => (γ r).2) (u s (γ s)).2 (Icc t t0) s :=
        fun s hs => by
          have h := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ s)).comp_hasDerivWithinAt s
            (hγd s ⟨ht.1.trans hs.1, hs.2⟩)
          exact h.mono (Icc_subset_Icc ht.1 le_rfl)
      have hbd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r => (γ r).2) (f' := fun s => (u s (γ s)).2) (s := Icc t t0) h2d
        (fun s hs => by rw [Real.norm_eq_abs]; exact hvert s ⟨ht.1.trans hs.1, hs.2⟩ (γ s))
        (convex_Icc t t0) (left_mem_Icc.mpr ht.2) (right_mem_Icc.mpr ht.2)
      rw [Real.norm_eq_abs, hγt, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hbd
      have hsub : t0 - t ≤ t0 := by linarith [ht.1]
      exact hbd.trans (mul_le_mul_of_nonneg_left hsub hMv)

/-! ### Part 3: Scaling derivative bounds for `Gcut`, band `L^∞` bound without `log d`, and `λ`-Lipschitz -/

/-- Exact scaling of `‖iteratedFDeriv ℝ n‖` under isotropic dilation `x ↦ c • x` (`c > 0`). -/
private lemma norm_iteratedFDeriv_comp_smul {n : ℕ} {f : ℝ × ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    {u : ℝ × ℝ} (hu : u ≠ 0) (hf : ContDiffOn ℝ n f {x : ℝ × ℝ | x ≠ 0}) :
    ‖iteratedFDeriv ℝ n (fun x : ℝ × ℝ => f (c • x)) u‖ =
      c ^ n * ‖iteratedFDeriv ℝ n f (c • u)‖ := by
  let S : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := c • ContinuousLinearMap.id ℝ (ℝ × ℝ)
  have hpre : S ⁻¹' {x : ℝ × ℝ | x ≠ 0} = {x : ℝ × ℝ | x ≠ 0} := by
    ext x; simp [S, hc.ne']
  have hcu : S u ∈ {x : ℝ × ℝ | x ≠ 0} := by
    change c • u ≠ 0; simp [hc.ne', hu]
  have hcomp := S.iteratedFDerivWithin_comp_right hf isOpen_ne.uniqueDiffOn
    (by rw [hpre]; exact isOpen_ne.uniqueDiffOn) hcu (i := n) le_rfl
  rw [hpre, iteratedFDerivWithin_of_isOpen n isOpen_ne hu,
    iteratedFDerivWithin_of_isOpen n isOpen_ne hcu] at hcomp
  change ‖iteratedFDeriv ℝ n (f ∘ S) u‖ = _
  rw [hcomp]
  have hfun : (iteratedFDeriv ℝ n f (S u)).compContinuousLinearMap (fun _ : Fin n => S) =
      (c ^ n) • iteratedFDeriv ℝ n f (c • u) := by
    ext v
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      smul_apply, S, ContinuousLinearMap.id_apply, ContinuousMultilinearMap.map_smul_univ,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hfun, norm_smul, Real.norm_of_nonneg (pow_nonneg hc.le n)]

/-- Uniform-in-`d > 0` `n`-th derivative bound for `Gcut ϱ d` at `w ≠ 0`:
`‖iteratedFDeriv ℝ n (Gcut ϱ d) w‖ ≤ K_n / ‖w‖ ^ (n + 1)` for every `n : ℕ`. -/
lemma norm_iteratedFDeriv_Gcut_le (ϱ : GevreyBump) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {d : ℝ}, 0 < d → ∀ w : ℝ × ℝ, w ≠ 0 →
      ‖iteratedFDeriv ℝ n (Gcut ϱ d) w‖ ≤ K / ‖w‖ ^ (n + 1) := by
  -- Step 1: Bound `G₀(u) = (2π √(u.1² + u.2²))⁻¹` on the compact unit sphere `‖u‖ = 1`.
  let G0 : ℝ × ℝ → ℝ := fun u => (2 * π * √(u.1 ^ 2 + u.2 ^ 2))⁻¹
  have hG0_cd : ∀ u : ℝ × ℝ, u ≠ 0 → ContDiffAt ℝ ∞ G0 u := fun u hu => by
    have hsq : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := by
      intro h0; apply hu
      have h1 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      have h2 : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      exact Prod.ext h1 h2
    have hpos : 0 < 2 * π * √(u.1 ^ 2 + u.2 ^ 2) := by
      have h2 : 0 < u.1 ^ 2 + u.2 ^ 2 := lt_of_le_of_ne (by positivity) hsq.symm
      exact mul_pos (by positivity) (Real.sqrt_pos.mpr h2)
    have hcd_sq : ContDiffAt ℝ ∞ (fun v : ℝ × ℝ => v.1 ^ 2 + v.2 ^ 2) u :=
      (contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)
    exact (contDiffAt_const.mul (hcd_sq.sqrt hsq)).inv hpos.ne'
  have hG0_scale : ∀ {t : ℝ}, 0 < t → ∀ u : ℝ × ℝ, G0 (t • u) = t⁻¹ * G0 u := by
    intro t ht u
    dsimp only [G0]
    have h1 : (t • u).1 ^ 2 + (t • u).2 ^ 2 = t ^ 2 * (u.1 ^ 2 + u.2 ^ 2) := by
      simp [smul_eq_mul]; ring
    rw [h1, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
    field_simp [ht.ne']
  have hSph_comp : IsCompact {u : ℝ × ℝ | ‖u‖ = 1} := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℝ × ℝ) 1)
      (isClosed_eq continuous_norm continuous_const) fun u hu => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_eq hu
  have hG0_cont : ContinuousOn (fun u => ‖iteratedFDeriv ℝ n G0 u‖) {u : ℝ × ℝ | ‖u‖ = 1} := by
    have h1 : ContDiffOn ℝ ∞ G0 {u : ℝ × ℝ | u ≠ 0} :=
      fun u hu => (hG0_cd u hu).contDiffWithinAt
    have hsub : {u : ℝ × ℝ | ‖u‖ = 1} ⊆ {u : ℝ × ℝ | u ≠ 0} := fun u hu h0 => by
      simp [h0] at hu
    exact ((h1.continuousOn_iteratedFDerivWithin (by simp) isOpen_ne.uniqueDiffOn).mono hsub).congr
      (fun u hu => (iteratedFDerivWithin_of_isOpen n isOpen_ne (hsub hu)).symm) |>.norm
  obtain ⟨M_sph, hM_sph⟩ := hSph_comp.exists_bound_of_continuousOn hG0_cont
  -- Step 2: Bound `Gcut ϱ 1` on the compact annulus `1/4 ≤ ‖u‖ ≤ 1`.
  let Kann : Set (ℝ × ℝ) := {u : ℝ × ℝ | 1 / 4 ≤ ‖u‖ ∧ ‖u‖ ≤ 1}
  have hAnn_comp : IsCompact Kann := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℝ × ℝ) 1)
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun u hu => by simp [Metric.mem_closedBall, dist_zero_right, hu.2]
  have hG1_cont : ContinuousOn (fun u => ‖iteratedFDeriv ℝ n (Gcut ϱ 1) u‖) Kann := by
    have h1 : ContDiffOn ℝ ∞ (Gcut ϱ 1) {u : ℝ × ℝ | u ≠ 0} :=
      fun u hu => (contDiffAt_Gcut ϱ 1 hu).contDiffWithinAt
    have hsub : Kann ⊆ {u : ℝ × ℝ | u ≠ 0} := fun u hu h0 => by
      have := hu.1; rw [h0, norm_zero] at this; norm_num at this
    exact ((h1.continuousOn_iteratedFDerivWithin (by simp) isOpen_ne.uniqueDiffOn).mono hsub).congr
      (fun u hu => (iteratedFDerivWithin_of_isOpen n isOpen_ne (hsub hu)).symm) |>.norm
  obtain ⟨M_ann, hM_ann⟩ := hAnn_comp.exists_bound_of_continuousOn hG1_cont
  let K : ℝ := max (max M_sph M_ann) 0
  have hK_nn : 0 ≤ K := le_max_right _ _
  -- Step 3: Prove the bound for `d = 1`.
  have hunit : ∀ u : ℝ × ℝ, u ≠ 0 → ‖iteratedFDeriv ℝ n (Gcut ϱ 1) u‖ ≤ K / ‖u‖ ^ (n + 1) := by
    intro u hu
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    by_cases hbig : 1 ≤ ‖u‖
    · -- Outside support: `Gcut ϱ 1 =ᶠ[𝓝 u] 0`
      obtain ⟨r₀, hr₀, hsupp₀⟩ := ϱ.support
      have hzero : Gcut ϱ 1 =ᶠ[𝓝 u] Function.const (ℝ × ℝ) (0 : ℝ) := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, le_max_iff] at hbig
        rcases hbig with h1 | h2
        · have hopen : {v : ℝ × ℝ | r₀ < |v.1|} ∈ 𝓝 u :=
            (isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).mem_nhds
              (show r₀ < |u.1| by linarith [h1, hr₀])
          filter_upwards [hopen] with v hv
          unfold Gcut; rw [div_one, hsupp₀ _ hv.le]; simp
        · have hopen : {v : ℝ × ℝ | r₀ < |v.2|} ∈ 𝓝 u :=
            (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).mem_nhds
              (show r₀ < |u.2| by linarith [h2, hr₀])
          filter_upwards [hopen] with v hv
          unfold Gcut; rw [div_one, div_one, hsupp₀ _ hv.le]; simp
      rw [(hzero.iteratedFDeriv ℝ n).self_of_nhds]
      have h0 : iteratedFDeriv ℝ n (Function.const (ℝ × ℝ) (0 : ℝ)) u = 0 := by
        cases n with
        | zero => ext; simp
        | succ m =>
          change iteratedFDeriv ℝ (m + 1) (fun _ : ℝ × ℝ => (0 : ℝ)) u = 0
          rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]; rfl
      rw [h0, norm_zero]
      positivity
    · push Not at hbig
      by_cases hmid : 1 / 4 ≤ ‖u‖
      · have h1 : ‖iteratedFDeriv ℝ n (Gcut ϱ 1) u‖ ≤ M_ann := by
          have := hM_ann u ⟨hmid, hbig.le⟩
          rwa [Real.norm_of_nonneg (norm_nonneg _)] at this
        have hpow : ‖u‖ ^ (n + 1) ≤ 1 := pow_le_one₀ hu_pos.le hbig.le
        calc ‖iteratedFDeriv ℝ n (Gcut ϱ 1) u‖ ≤ M_ann := h1
          _ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
          _ = K / 1 := (div_one K).symm
          _ ≤ K / ‖u‖ ^ (n + 1) := div_le_div_of_nonneg_left hK_nn (pow_pos hu_pos _) hpow
      · push Not at hmid
        -- Inside `0 < ‖u‖ < 1/4`: `Gcut ϱ 1 =ᶠ[𝓝 u] G0`
        have heq_nhds : Gcut ϱ 1 =ᶠ[𝓝 u] G0 := by
          have hopen : {v : ℝ × ℝ | ‖v‖ < 1 / 2} ∈ 𝓝 u :=
            (isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖u‖ < 1 / 2 by linarith [hmid])
          filter_upwards [hopen] with v hv
          have hv1 : |v.1| ≤ 1 / 2 := (le_max_left _ _).trans hv.le
          have hv2 : |v.2| ≤ 1 / 2 := (le_max_right _ _).trans hv.le
          unfold Gcut; dsimp only [G0]
          rw [div_one, div_one, ϱ.one _ hv1, ϱ.one _ hv2]; ring
        rw [(heq_nhds.iteratedFDeriv ℝ n).self_of_nhds]
        let t : ℝ := ‖u‖
        let uhat : ℝ × ℝ := t⁻¹ • u
        have huhat_norm : ‖uhat‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
        have huhat_ne : uhat ≠ 0 := by intro h0; rw [h0, norm_zero] at huhat_norm; norm_num at huhat_norm
        have hu_eq : t • uhat = u := by
          dsimp only [uhat]; rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
        have hsc := norm_iteratedFDeriv_comp_smul (n := n) (f := G0) hu_pos huhat_ne
          (fun x hx => ((hG0_cd x hx).of_le (by simp)).contDiffWithinAt)
        rw [hu_eq] at hsc
        have hfun : (fun x : ℝ × ℝ => G0 (t • x)) = fun x => t⁻¹ • G0 x := funext (hG0_scale hu_pos)
        rw [hfun] at hsc
        have hsmul : ‖iteratedFDeriv ℝ n (fun x => t⁻¹ • G0 x) uhat‖ =
            t⁻¹ * ‖iteratedFDeriv ℝ n G0 uhat‖ := by
          have h1 : iteratedFDeriv ℝ n (fun x => t⁻¹ • G0 x) uhat =
              t⁻¹ • iteratedFDeriv ℝ n G0 uhat :=
            iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (f := G0) (x := uhat) (i := n) (a := t⁻¹)
              ((hG0_cd uhat huhat_ne).of_le (by simp))
          rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le)]
        rw [hsmul] at hsc
        have hbd_sph : ‖iteratedFDeriv ℝ n G0 uhat‖ ≤ K := by
          have := hM_sph uhat huhat_norm
          rw [Real.norm_of_nonneg (norm_nonneg _)] at this
          exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
        have hsolve : ‖iteratedFDeriv ℝ n G0 u‖ =
            ‖iteratedFDeriv ℝ n G0 uhat‖ / t ^ (n + 1) := by
          have hmul_eq : t ^ (n + 1) * ‖iteratedFDeriv ℝ n G0 u‖ = ‖iteratedFDeriv ℝ n G0 uhat‖ := by
            rw [pow_succ', mul_assoc, ← hsc, ← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul]
          rw [eq_div_iff (pow_pos hu_pos _).ne']
          linarith
        rw [hsolve]
        exact div_le_div_of_nonneg_right hbd_sph (pow_nonneg hu_pos.le _)
  -- Step 4: Scale from `d = 1` to general `d > 0` via `SQG.CZ.Gcut_scale`.
  refine ⟨K, hK_nn, fun {d} hd w hw => ?_⟩
  let u : ℝ × ℝ := d⁻¹ • w
  have hu : u ≠ 0 := by intro h0; apply hw; have := congrArg (d • ·) h0; simpa [u, smul_smul, mul_inv_cancel₀ hd.ne'] using this
  have hw_eq : d • u = w := by
    dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  have hsc := norm_iteratedFDeriv_comp_smul (n := n) (f := Gcut ϱ d) hd hu
    (fun x hx => ((contDiffAt_Gcut ϱ d hx).of_le (by simp)).contDiffWithinAt)
  rw [hw_eq] at hsc
  have hfun : (fun x : ℝ × ℝ => Gcut ϱ d (d • x)) = fun x => d⁻¹ • Gcut ϱ 1 x :=
    funext (SQG.CZ.Gcut_scale ϱ hd)
  rw [hfun] at hsc
  have hsmul : ‖iteratedFDeriv ℝ n (fun x => d⁻¹ • Gcut ϱ 1 x) u‖ =
      d⁻¹ * ‖iteratedFDeriv ℝ n (Gcut ϱ 1) u‖ := by
    have h1 : iteratedFDeriv ℝ n (fun x => d⁻¹ • Gcut ϱ 1 x) u =
        d⁻¹ • iteratedFDeriv ℝ n (Gcut ϱ 1) u :=
      iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (f := Gcut ϱ 1) (x := u) (i := n) (a := d⁻¹)
        ((contDiffAt_Gcut ϱ 1 hu).of_le (by simp))
    rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
  rw [hsmul] at hsc
  have hnorm_u : ‖u‖ = d⁻¹ * ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
  have h1 := hunit u hu
  rw [hnorm_u] at h1
  have hsolve : ‖iteratedFDeriv ℝ n (Gcut ϱ d) w‖ =
      ‖iteratedFDeriv ℝ n (Gcut ϱ 1) u‖ / d ^ (n + 1) := by
    have hmul_eq : d ^ (n + 1) * ‖iteratedFDeriv ℝ n (Gcut ϱ d) w‖ = ‖iteratedFDeriv ℝ n (Gcut ϱ 1) u‖ := by
      rw [pow_succ', mul_assoc, ← hsc, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
    rw [eq_div_iff (pow_pos hd _).ne']
    linarith
  rw [hsolve]
  have hcalc : (K / (d⁻¹ * ‖w‖) ^ (n + 1)) / d ^ (n + 1) = K / ‖w‖ ^ (n + 1) := by
    have hwn : ‖w‖ ^ (n + 1) ≠ 0 := (pow_pos (norm_pos_iff.mpr hw) _).ne'
    have hdn : d ^ (n + 1) ≠ 0 := (pow_pos hd _).ne'
    rw [mul_pow, inv_pow]; field_simp [hdn, hwn]
  exact (div_le_div_of_nonneg_right h1 (pow_nonneg hd.le _)).trans_eq hcalc

/-- Uniform-in-`d ≥ 2` `L^∞` bound for `Kd ϱ d g` on the band `|p.2| ≤ R` with **NO `log d`**
factor, for any `C¹` scalar `g` supported in `|z.2| ≤ R` with `|g|, ‖∇g‖ ≤ B`. -/
lemma Kd_band_Linf_bound (ϱ : GevreyBump) {R : ℝ} (hR : 0 < R) :
    ∃ C_b : ℝ, 0 ≤ C_b ∧ ∀ {d B : ℝ}, 2 ≤ d → 0 ≤ B → ∀ {g : ℝ × ℝ → ℝ},
      ContDiff ℝ 1 g → (∀ z, |g z| ≤ B) → (∀ z, ‖fderiv ℝ g z‖ ≤ B) →
      (∀ z : ℝ × ℝ, R ≤ |z.2| → g z = 0) →
      ∀ p : ℝ × ℝ, |p.2| ≤ R → ‖Kd ϱ d g p‖ ≤ C_b * B := by
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := norm_iteratedFDeriv_Gcut_le ϱ 1
  obtain ⟨Mϱ1, hMϱ1_nn, hMϱ1⟩ := gevreyBump_deriv_bound ϱ 1
  have hϱ'_le : ∀ x, |deriv ϱ.toFun x| ≤ Mϱ1 := fun x => by
    have := hMϱ1 x; rwa [iteratedDeriv_one, Real.norm_eq_abs] at this
  let χ₁ : ℝ × ℝ → ℝ := fun u => ϱ.toFun u.1 * ϱ.toFun u.2
  have hχ₁_cd : ContDiff ℝ ∞ χ₁ :=
    (ϱ.smooth.comp contDiff_fst).mul (ϱ.smooth.comp contDiff_snd)
  have hχ₁_rng : ∀ u, 0 ≤ χ₁ u ∧ χ₁ u ≤ 1 := fun u => by
    have r1 := ϱ.range u.1; have r2 := ϱ.range u.2
    exact ⟨mul_nonneg r1.1 r2.1, (mul_le_mul r1.2 r2.2 r2.1 zero_le_one).trans_eq (one_mul 1)⟩
  have hχ₁_grad : ∀ u, ‖fderiv ℝ χ₁ u‖ ≤ 2 * Mϱ1 := fun u => by
    have h1 : HasFDerivAt (fun v : ℝ × ℝ => ϱ.toFun v.1)
        (deriv ϱ.toFun u.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) u := by
      have h := (ϱ.smooth.differentiable (by simp) u.1).hasDerivAt.comp_hasFDerivAt u
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u))
      convert h using 1; ext v; simp
    have h2 : HasFDerivAt (fun v : ℝ × ℝ => ϱ.toFun v.2)
        (deriv ϱ.toFun u.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
      have h := (ϱ.smooth.differentiable (by simp) u.2).hasDerivAt.comp_hasFDerivAt u
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u))
      convert h using 1; ext v; simp
    have hχ₁_eq : χ₁ = (fun v : ℝ × ℝ => ϱ.toFun v.1) * (fun v : ℝ × ℝ => ϱ.toFun v.2) := rfl
    rw [hχ₁_eq, (h1.mul h2).fderiv]
    refine (norm_add_le _ _).trans ?_
    have hfst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
    have hsnd : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
    have ha : ‖ϱ.toFun u.1 • (deriv ϱ.toFun u.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)‖ ≤ Mϱ1 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have r1 := ϱ.range u.1; have h1' : |ϱ.toFun u.1| ≤ 1 := by rw [abs_of_nonneg r1.1]; exact r1.2
      calc |ϱ.toFun u.1| * (|deriv ϱ.toFun u.2| * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖)
          ≤ 1 * (Mϱ1 * 1) := mul_le_mul h1' (mul_le_mul (hϱ'_le _) hsnd (norm_nonneg _) hMϱ1_nn)
            (by positivity) zero_le_one
        _ = Mϱ1 := by ring
    have hb : ‖ϱ.toFun u.2 • (deriv ϱ.toFun u.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)‖ ≤ Mϱ1 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have r2 := ϱ.range u.2; have h2' : |ϱ.toFun u.2| ≤ 1 := by rw [abs_of_nonneg r2.1]; exact r2.2
      calc |ϱ.toFun u.2| * (|deriv ϱ.toFun u.1| * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖)
          ≤ 1 * (Mϱ1 * 1) := mul_le_mul h2' (mul_le_mul (hϱ'_le _) hfst (norm_nonneg _) hMϱ1_nn)
            (by positivity) zero_le_one
        _ = Mϱ1 := by ring
    linarith
  -- Choose `C_b` depending ONLY on `ϱ` and `R`.
  let C_near : ℝ := 8 / (2 * π)
  let C_ann : ℝ := 4 * (2 * Mϱ1 / π + 4 * K₁)
  let C_far : ℝ := 4 * R * (2 * K₁ + 2 * K₁)
  let C_b : ℝ := C_near + C_ann + C_far
  refine ⟨C_b, by dsimp only [C_b, C_near, C_ann, C_far]; positivity, fun {d B} hd hB {g} hg_cd hg_bd hg'_bd hg_supp p hp => ?_⟩
  have hd_pos : 0 < d := by linarith
  -- Split `nearPotential ϱ d g = Φ₁ + Φ₂` where `Gcut = χ₁ * Gcut + (1 - χ₁) * Gcut`.
  let G1 : ℝ × ℝ → ℝ := fun u => χ₁ u * Gcut ϱ d u
  let G2 : ℝ × ℝ → ℝ := fun u => (1 - χ₁ u) * Gcut ϱ d u
  have hGcut_int : Integrable (Gcut ϱ d) volume := NearPot.Gcut_integrable ϱ hd_pos
  have hG1_int : Integrable G1 volume := by
    refine hGcut_int.norm.mono' ((hχ₁_cd.continuous.aestronglyMeasurable).mul hGcut_int.aestronglyMeasurable)
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have r := hχ₁_rng u; rw [abs_of_nonneg r.1]
    exact (mul_le_mul_of_nonneg_right r.2 (abs_nonneg _)).trans_eq (one_mul _)
  have hG2_cd : ContDiff ℝ 1 G2 := by
    refine contDiff_iff_contDiffAt.mpr fun u => ?_
    by_cases hu : ‖u‖ < 1 / 2
    · have hzero : G2 =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hu] with v hv
        have hv1 : |v.1| ≤ 1 / 2 := (le_max_left _ _).trans hv.le
        have hv2 : |v.2| ≤ 1 / 2 := (le_max_right _ _).trans hv.le
        simp [G2, χ₁, ϱ.one _ hv1, ϱ.one _ hv2]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
    · have hne : u ≠ 0 := fun h0 => hu (by rw [h0, norm_zero]; norm_num)
      exact ((contDiffAt_const.sub (hχ₁_cd.contDiffAt)).mul (contDiffAt_Gcut ϱ d hne)).of_le (by simp)
  have hG2_supp : ∀ u : ℝ × ℝ, d ≤ |u.1| ∨ d ≤ |u.2| → G2 u = 0 := fun u hu => by
    unfold G2 Gcut
    rcases hu with h1 | h2
    · have harg : 1 ≤ |u.1 / d| := by rw [abs_div, abs_of_pos hd_pos]; exact (one_le_div hd_pos).2 h1
      rw [gevreyBump_eq_zero_of_abs_ge_one ϱ harg]; simp
    · have harg : 1 ≤ |u.2 / d| := by rw [abs_div, abs_of_pos hd_pos]; exact (one_le_div hd_pos).2 h2
      rw [gevreyBump_eq_zero_of_abs_ge_one ϱ harg]; simp
  have hG2_int : Integrable G2 volume := by
    have hcs : HasCompactSupport G2 := HasCompactSupport.of_support_subset_isCompact
      (K := Icc (-d) d ×ˢ Icc (-d) d) (isCompact_Icc.prod isCompact_Icc) fun u hu => by
        by_contra hnot; apply hu; apply hG2_supp
        simp only [mem_prod, mem_Icc] at hnot
        by_cases h1 : |u.1| ≤ d
        · right; by_contra h2; push Not at h2; exact hnot ⟨abs_le.mp h1, abs_le.mp h2.le⟩
        · left; push Not at h1; exact h1.le
    exact hG2_cd.continuous.integrable_of_hasCompactSupport hcs
  have hG2'_int : Integrable (fderiv ℝ G2) volume := by
    have hcs : HasCompactSupport (fderiv ℝ G2) := (HasCompactSupport.of_support_subset_isCompact
      (K := Icc (-d) d ×ˢ Icc (-d) d) (isCompact_Icc.prod isCompact_Icc) fun u hu => by
        by_contra hnot; apply hu; apply hG2_supp
        simp only [mem_prod, mem_Icc] at hnot
        by_cases h1 : |u.1| ≤ d
        · right; by_contra h2; push Not at h2; exact hnot ⟨abs_le.mp h1, abs_le.mp h2.le⟩
        · left; push Not at h1; exact h1.le).fderiv ℝ
    exact (hG2_cd.continuous_fderiv (by simp)).integrable_of_hasCompactSupport hcs
  -- Differentiate `Φ₁(x) = ∫ u, G1 u * g (x - u)` (on `g`) and `Φ₂(x) = ∫ w, G2 (x - w) * g w` (on `G2`)!
  let Φ1 : ℝ × ℝ → ℝ := fun x => ∫ u : ℝ × ℝ, G1 u * g (x - u)
  let Φ2 : ℝ × ℝ → ℝ := fun x => ∫ w : ℝ × ℝ, G2 (x - w) * g w
  have hnear_split : nearPotential ϱ d g = fun x => Φ1 x + Φ2 x := by
    funext x
    rw [NearPot.nearPotential_eq_sub]
    have hpt : ∀ u : ℝ × ℝ, Gcut ϱ d u * g (x - u) = G1 u * g (x - u) + G2 u * g (x - u) :=
      fun u => by dsimp only [G1, G2]; ring
    have hi1 : Integrable (fun u => G1 u * g (x - u)) :=
      (hG1_int.norm.mul_const B).mono'
        (hG1_int.aestronglyMeasurable.mul (hg_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hg_bd _) (abs_nonneg _))
    have hi2 : Integrable (fun u => G2 u * g (x - u)) :=
      (hG2_int.norm.mul_const B).mono'
        (hG2_int.aestronglyMeasurable.mul (hg_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hg_bd _) (abs_nonneg _))
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_add hi1 hi2]
    congr 1
    dsimp only [Φ2]
    have hsub2 : ∫ u : ℝ × ℝ, G2 u * g (x - u) = ∫ w : ℝ × ℝ, G2 (x - w) * g w := by
      have h := integral_sub_left_eq_self (fun w : ℝ × ℝ => G2 (x - w) * g w) volume x
      rw [← h]
      congr 1; funext u; rw [sub_sub_cancel]
    exact hsub2
  have hΦ1_der : HasFDerivAt Φ1 (∫ u : ℝ × ℝ, G1 u • fderiv ℝ g (p - u)) p :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x u => G1 u * g (x - u))
      (F' := fun x u => G1 u • fderiv ℝ g (x - u)) (s := univ) (x₀ := p) Filter.univ_mem
      (Eventually.of_forall fun x =>
        hG1_int.aestronglyMeasurable.mul (hg_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      ((hG1_int.norm.mul_const B).mono'
        (hG1_int.aestronglyMeasurable.mul (hg_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hg_bd _) (abs_nonneg _)))
      (hG1_int.aestronglyMeasurable.smul
        ((hg_cd.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun u x _ => by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hg'_bd _) (norm_nonneg _))
      (hG1_int.norm.mul_const B)
      (Eventually.of_forall fun u x _ => by
        have hcomp : HasFDerivAt (fun y : ℝ × ℝ => g (y - u)) (fderiv ℝ g (x - u)) x := by
          have := (hg_cd.differentiable (by simp) (x - u)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const u)
          simpa [Function.comp_def, ContinuousLinearMap.comp_id] using this
        exact hcomp.const_mul (G1 u))
  have hΦ2_der : HasFDerivAt Φ2 (∫ w : ℝ × ℝ, g w • fderiv ℝ G2 (p - w)) p := by
    -- Compact support of `x ↦ G2 (x - w)` for `x ∈ ball p 1` restricts `w` to `ball p (d + 2)`.
    let Kdom : Set (ℝ × ℝ) := Icc (p.1 - (d + 2)) (p.1 + (d + 2)) ×ˢ Icc (p.2 - (d + 2)) (p.2 + (d + 2))
    obtain ⟨MG2', hMG2'⟩ := ((isCompact_Icc (a := -d) (b := d)).prod (isCompact_Icc (a := -d) (b := d))).exists_bound_of_continuousOn
      (hG2_cd.continuous_fderiv (by simp)).continuousOn
    have hG2'_glob : ∀ u : ℝ × ℝ, ‖fderiv ℝ G2 u‖ ≤ max MG2' 0 := fun u => by
      by_cases hu : u ∈ Icc (-d) d ×ˢ Icc (-d) d
      · exact (hMG2' u hu).trans (le_max_left _ _)
      · have hzero : G2 =ᶠ[𝓝 u] Function.const (ℝ × ℝ) (0 : ℝ) := by
          obtain ⟨r₀, hr₀, hsupp₀⟩ := ϱ.support
          simp only [mem_prod, mem_Icc] at hu
          by_cases h1 : |u.1| ≤ d
          · have h2 : d < |u.2| := by by_contra h2'; push Not at h2'; exact hu ⟨abs_le.mp h1, abs_le.mp h2'⟩
            have hopen : {v : ℝ × ℝ | r₀ < |v.2 / d|} ∈ 𝓝 u :=
              (isOpen_lt continuous_const (continuous_abs.comp (continuous_snd.div_const d))).mem_nhds
                (show r₀ < |u.2 / d| by rw [abs_div, abs_of_pos hd_pos]; have := (one_lt_div hd_pos).2 h2; linarith)
            filter_upwards [hopen] with v hv; unfold G2 Gcut; rw [hsupp₀ _ hv.le]; simp
          · push Not at h1
            have hopen : {v : ℝ × ℝ | r₀ < |v.1 / d|} ∈ 𝓝 u :=
              (isOpen_lt continuous_const (continuous_abs.comp (continuous_fst.div_const d))).mem_nhds
                (show r₀ < |u.1 / d| by rw [abs_div, abs_of_pos hd_pos]; have := (one_lt_div hd_pos).2 h1; linarith)
            filter_upwards [hopen] with v hv; unfold G2 Gcut; rw [hsupp₀ _ hv.le]; simp
        rw [hzero.fderiv_eq, fderiv_const, Pi.zero_apply, norm_zero]; exact le_max_right _ _
    have hdom_int : Integrable (Kdom.indicator fun _ : ℝ × ℝ => B * max MG2' 0) volume :=
      (integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne).integrable_indicator
        (measurableSet_Icc.prod measurableSet_Icc)
    have h2 := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x w => G2 (x - w) * g w)
      (F' := fun x w => g w • fderiv ℝ G2 (x - w))
      (s := Metric.ball p 1) (Metric.ball_mem_nhds p zero_lt_one)
      (Eventually.of_forall fun x =>
        ((hG2_cd.continuous.comp (continuous_const.sub continuous_id)).mul hg_cd.continuous).aestronglyMeasurable)
      (by
        have hcomp : Integrable (fun w => G2 (p - w)) :=
          (hG2_int.comp_sub_left p)
        exact (hcomp.norm.mul_const B).mono'
          (((hG2_cd.continuous.comp (continuous_const.sub continuous_id)).mul hg_cd.continuous).aestronglyMeasurable)
          (Eventually.of_forall fun w => by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hg_bd _) (abs_nonneg _)))
      ((hg_cd.continuous.smul ((hG2_cd.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      (Eventually.of_forall fun w x hx => by
        rw [Metric.mem_ball, dist_eq_norm] at hx
        by_cases hw : w ∈ Kdom
        · rw [indicator_of_mem hw, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hg_bd w) (hG2'_glob (x - w)) (norm_nonneg _) hB
        · rw [indicator_of_notMem hw]
          have hbig : d < |(x - w).1| ∨ d < |(x - w).2| := by
            simp only [Kdom, mem_prod, mem_Icc] at hw
            have hx1 : |x.1 - p.1| < 1 := lt_of_le_of_lt (le_max_left _ _) hx
            have hx2 : |x.2 - p.2| < 1 := lt_of_le_of_lt (le_max_right _ _) hx
            by_cases h1 : |w.1 - p.1| ≤ d + 2
            · right
              have h2 : d + 2 < |w.2 - p.2| := by
                by_contra h2'; push Not at h2'
                exact hw ⟨⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩,
                  ⟨by linarith [(abs_le.mp h2').1], by linarith [(abs_le.mp h2').2]⟩⟩
              have htri := abs_sub_abs_le_abs_sub (w.2 - p.2) (x.2 - p.2)
              have heq' : (w.2 - p.2) - (x.2 - p.2) = -(x - w).2 := by simp
              rw [heq', abs_neg] at htri; linarith
            · left; push Not at h1
              have htri := abs_sub_abs_le_abs_sub (w.1 - p.1) (x.1 - p.1)
              have heq' : (w.1 - p.1) - (x.1 - p.1) = -(x - w).1 := by simp
              rw [heq', abs_neg] at htri; linarith
          have hzero : G2 =ᶠ[𝓝 (x - w)] Function.const (ℝ × ℝ) (0 : ℝ) := by
            obtain ⟨r₀, hr₀, hsupp₀⟩ := ϱ.support
            rcases hbig with h1 | h2
            · have hopen : {v : ℝ × ℝ | r₀ < |v.1 / d|} ∈ 𝓝 (x - w) :=
                (isOpen_lt continuous_const (continuous_abs.comp (continuous_fst.div_const d))).mem_nhds
                  (show r₀ < |(x - w).1 / d| by rw [abs_div, abs_of_pos hd_pos]; have := (one_lt_div hd_pos).2 h1; linarith)
              filter_upwards [hopen] with v hv; unfold G2 Gcut; rw [hsupp₀ _ hv.le]; simp
            · have hopen : {v : ℝ × ℝ | r₀ < |v.2 / d|} ∈ 𝓝 (x - w) :=
                (isOpen_lt continuous_const (continuous_abs.comp (continuous_snd.div_const d))).mem_nhds
                  (show r₀ < |(x - w).2 / d| by rw [abs_div, abs_of_pos hd_pos]; have := (one_lt_div hd_pos).2 h2; linarith)
              filter_upwards [hopen] with v hv; unfold G2 Gcut; rw [hsupp₀ _ hv.le]; simp
          rw [hzero.fderiv_eq, fderiv_const, Pi.zero_apply, smul_zero, norm_zero])
      hdom_int
      (Eventually.of_forall fun w x _ => by
        have hcomp : HasFDerivAt (fun y : ℝ × ℝ => G2 (y - w)) (fderiv ℝ G2 (x - w)) x := by
          have := (hG2_cd.differentiable (by simp) (x - w)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const w)
          simpa [Function.comp_def, ContinuousLinearMap.comp_id] using this
        simpa [mul_comm] using hcomp.mul_const (g w))
    exact h2
  -- Bound `‖fderiv ℝ (nearPotential ϱ d g) p‖` by `‖DΦ1‖ + ‖DΦ2‖`.
  have hfd_eq : fderiv ℝ (nearPotential ϱ d g) p =
      (∫ u : ℝ × ℝ, G1 u • fderiv ℝ g (p - u)) + (∫ w : ℝ × ℝ, g w • fderiv ℝ G2 (p - w)) := by
    rw [hnear_split]; exact (hΦ1_der.add hΦ2_der).fderiv
  -- Term 1 bound: `‖∫ G1 u • fderiv g (p - u)‖ ≤ C_near * B`
  have hT1 : ‖∫ u : ℝ × ℝ, G1 u • fderiv ℝ g (p - u)‖ ≤ C_near * B := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ u : ℝ × ℝ, ‖G1 u • fderiv ℝ g (p - u)‖ ≤
        ((Icc (-1) 1 ×ˢ Icc (-1) 1 : Set (ℝ × ℝ)).indicator (fun u => ‖u‖⁻¹ / (2 * π)) u) * B := by
      intro u
      rw [norm_smul, Real.norm_eq_abs]
      by_cases hu : u ∈ (Icc (-1) 1 ×ˢ Icc (-1) 1 : Set (ℝ × ℝ))
      · rw [indicator_of_mem hu]
        have hG1_le : |G1 u| ≤ ‖u‖⁻¹ / (2 * π) := by
          have r := hχ₁_rng u
          by_cases hu0 : u = 0
          · subst hu0; simp [G1, Gcut]
          · have hnorm_le : ‖u‖ ≤ √(u.1 ^ 2 + u.2 ^ 2) := by
              rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
              exact max_le (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u.2]))
                (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u.1]))
            have hGcut_le : |Gcut ϱ d u| ≤ ‖u‖⁻¹ / (2 * π) := by
              unfold Gcut
              have r1 := ϱ.range (u.1 / d); have r2 := ϱ.range (u.2 / d)
              have hnn : 0 ≤ ϱ.toFun (u.1 / d) * ϱ.toFun (u.2 / d) / (2 * π * √(u.1 ^ 2 + u.2 ^ 2)) :=
                div_nonneg (mul_nonneg r1.1 r2.1) (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
              rw [abs_of_nonneg hnn]
              have hnum : ϱ.toFun (u.1 / d) * ϱ.toFun (u.2 / d) ≤ 1 :=
                (mul_le_mul r1.2 r2.2 r2.1 zero_le_one).trans_eq (one_mul 1)
              have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
              calc ϱ.toFun (u.1 / d) * ϱ.toFun (u.2 / d) / (2 * π * √(u.1 ^ 2 + u.2 ^ 2))
                  ≤ 1 / (2 * π * √(u.1 ^ 2 + u.2 ^ 2)) := div_le_div_of_nonneg_right hnum (by positivity)
                _ ≤ 1 / (2 * π * ‖u‖) := div_le_div_of_nonneg_left zero_le_one (by positivity)
                    (mul_le_mul_of_nonneg_left hnorm_le (by positivity))
                _ = ‖u‖⁻¹ / (2 * π) := by field_simp [hupos.ne', Real.pi_ne_zero]
            rw [abs_mul, abs_of_nonneg r.1]
            exact (mul_le_mul r.2 hGcut_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact mul_le_mul hG1_le (hg'_bd _) (norm_nonneg _) (by positivity)
      · rw [indicator_of_notMem hu, zero_mul]
        have hG1_0 : G1 u = 0 := by
          simp only [mem_prod, mem_Icc] at hu
          by_cases h1 : |u.1| ≤ 1
          · have h2 : 1 ≤ |u.2| := by by_contra h2'; push Not at h2'; exact hu ⟨abs_le.mp h1, abs_le.mp h2'.le⟩
            simp [G1, χ₁, gevreyBump_eq_zero_of_abs_ge_one ϱ h2]
          · push Not at h1
            simp [G1, χ₁, gevreyBump_eq_zero_of_abs_ge_one ϱ h1.le]
        simp [hG1_0]
    have hint_box : Integrable ((Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)).indicator
        (fun u : ℝ × ℝ => ‖u‖⁻¹ / (2 * π))) volume := by
      have hlin := SQG.CZ.lintegral_inv_max_on_box (a := 1) zero_lt_one
      have hint1 : IntegrableOn (fun u : ℝ × ℝ => ‖u‖⁻¹) (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) volume := by
        refine ⟨(continuous_norm.measurable.inv).aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        have heq : ∫⁻ u in Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ‖‖u‖⁻¹‖ₑ =
            ∫⁻ u in Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ENNReal.ofReal (‖u‖⁻¹) := by
          refine lintegral_congr fun u => ?_
          rw [Real.eNorm_eq_ofReal (by positivity)]
        rw [heq]; exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
      exact (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr (hint1.div_const (2 * π))
    have hle := integral_mono (((hG1_int.norm.mul_const B).mono'
      (hG1_int.aestronglyMeasurable.smul ((hg_cd.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable).norm
      (Eventually.of_forall fun u => by
        change ‖‖G1 u • fderiv ℝ g (p - u)‖‖ ≤ ‖G1 u‖ * B
        rw [norm_norm, norm_smul]; exact mul_le_mul_of_nonneg_left (hg'_bd _) (norm_nonneg _))))
      (hint_box.mul_const B) hpt
    refine hle.trans ?_
    rw [integral_mul_const]
    have hval : ∫ u : ℝ × ℝ, (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)).indicator
        (fun u : ℝ × ℝ => ‖u‖⁻¹ / (2 * π)) u ≤ C_near := by
      rw [integral_indicator (measurableSet_Icc.prod measurableSet_Icc), integral_div]
      have hlin := SQG.CZ.lintegral_inv_max_on_box (a := 1) zero_lt_one
      have h1 : ∫ u in Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ‖u‖⁻¹ ≤ 8 := by
        have hnn : 0 ≤ᵐ[volume.restrict (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)] fun u : ℝ × ℝ => ‖u‖⁻¹ :=
          Eventually.of_forall fun _ => by positivity
        rw [integral_eq_lintegral_of_nonneg_ae hnn (continuous_norm.measurable.inv).aestronglyMeasurable]
        have hto : ENNReal.toReal (∫⁻ u in Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ENNReal.ofReal (‖u‖⁻¹)) ≤
            ENNReal.toReal (ENNReal.ofReal (8 * 1)) :=
          ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hlin
        simpa using hto
      exact div_le_div_of_nonneg_right h1 (by positivity)
    exact mul_le_mul_of_nonneg_right hval hB
  -- Term 2 bound: `‖∫ g w • fderiv G2 (p - w)‖ ≤ (C_ann + C_far) * B`
  have hT2 : ‖∫ w : ℝ × ℝ, g w • fderiv ℝ G2 (p - w)‖ ≤ (C_ann + C_far) * B := by
    have hsub_eq : ∫ w : ℝ × ℝ, g w • fderiv ℝ G2 (p - w) =
        ∫ u : ℝ × ℝ, g (p - u) • fderiv ℝ G2 u := by
      simpa [sub_sub_cancel] using
        (integral_sub_left_eq_self (fun w => g w • fderiv ℝ G2 (p - w)) volume p).symm
    rw [hsub_eq]
    refine (norm_integral_le_integral_norm _).trans ?_
    -- Split `u` into `{u | ‖u‖ ≤ 1}` (annulus `1/2 ≤ ‖u‖ ≤ 1`) and `{u | 1 < ‖u‖ ∧ |u.2| ≤ 2 * R}`!
    let Sann : Set (ℝ × ℝ) := {u : ℝ × ℝ | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1}
    let Sfar1 : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ (Icc (-(2 * R)) (2 * R))
    let Sfar2 : Set (ℝ × ℝ) := {u : ℝ × ℝ | 1 < |u.1| ∧ |u.2| ≤ 2 * R}
    have hdom_pt : ∀ u : ℝ × ℝ, ‖g (p - u) • fderiv ℝ G2 u‖ ≤
        B * (Sann.indicator (fun _ => 2 * Mϱ1 / π + 4 * K₁) u +
             Sfar1.indicator (fun _ => K₁) u +
             Sfar2.indicator (fun u => K₁ / u.1 ^ 2) u) := by
      intro u
      rw [norm_smul, Real.norm_eq_abs]
      by_cases hu0 : ‖u‖ < 1 / 2
      · have hzero : G2 =ᶠ[𝓝 u] Function.const (ℝ × ℝ) (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hu0] with v hv
          simp [G2, χ₁, ϱ.one _ ((le_max_left _ _).trans hv.le), ϱ.one _ ((le_max_right _ _).trans hv.le)]
        rw [hzero.fderiv_eq, fderiv_const, Pi.zero_apply, norm_zero, mul_zero]
        have : 0 ≤ Sann.indicator (fun _ => 2 * Mϱ1 / π + 4 * K₁) u +
            Sfar1.indicator (fun _ => K₁) u + Sfar2.indicator (fun u => K₁ / u.1 ^ 2) u := by
          refine add_nonneg (add_nonneg (indicator_nonneg (fun _ _ => by positivity) _)
            (indicator_nonneg (fun _ _ => hK₁_nn) _)) (indicator_nonneg (fun _ _ => by positivity) _)
        exact mul_nonneg hB this
      · push Not at hu0
        have hne : u ≠ 0 := fun h0 => by rw [h0, norm_zero] at hu0; norm_num at hu0
        by_cases hu1 : ‖u‖ ≤ 1
        · -- `u ∈ Sann`: bound `‖fderiv G2 u‖ ≤ 2 * Mϱ1 / π + 4 * K₁`
          have hfd_G2 : ‖fderiv ℝ G2 u‖ ≤ 2 * Mϱ1 / π + 4 * K₁ := by
            have hd1 : HasFDerivAt (fun v => 1 - χ₁ v) (0 - fderiv ℝ χ₁ u) u :=
              (hasFDerivAt_const 1 u).sub (hχ₁_cd.differentiable (by simp) u).hasFDerivAt
            have hd2 : HasFDerivAt (Gcut ϱ d) (fderiv ℝ (Gcut ϱ d) u) u :=
              ((contDiffAt_Gcut ϱ d hne).differentiableAt (by simp)).hasFDerivAt
            have hG2_eq : G2 = (fun v => 1 - χ₁ v) * Gcut ϱ d := rfl
            rw [hG2_eq, (hd1.mul hd2).fderiv]
            refine (norm_add_le _ _).trans ?_
            have h1 : ‖(1 - χ₁ u) • fderiv ℝ (Gcut ϱ d) u‖ ≤ 4 * K₁ := by
              rw [norm_smul, Real.norm_eq_abs]
              have r := hχ₁_rng u
              have hr1 : |1 - χ₁ u| ≤ 1 := by rw [abs_of_nonneg (by linarith [r.2])]; linarith [r.1]
              have hG' : ‖fderiv ℝ (Gcut ϱ d) u‖ ≤ K₁ / ‖u‖ ^ 2 := by
                have := hK₁ hd_pos u hne; rwa [norm_iteratedFDeriv_one] at this
              have h4 : K₁ / ‖u‖ ^ 2 ≤ 4 * K₁ := by
                have hsq : (1 / 4 : ℝ) ≤ ‖u‖ ^ 2 := by nlinarith [hu0]
                calc K₁ / ‖u‖ ^ 2 ≤ K₁ / (1 / 4) := div_le_div_of_nonneg_left hK₁_nn (by norm_num) hsq
                  _ = 4 * K₁ := by ring
              calc |1 - χ₁ u| * ‖fderiv ℝ (Gcut ϱ d) u‖ ≤ 1 * (4 * K₁) :=
                    mul_le_mul hr1 (hG'.trans h4) (norm_nonneg _) zero_le_one
                _ = 4 * K₁ := one_mul _
            have h2 : ‖Gcut ϱ d u • (0 - fderiv ℝ χ₁ u)‖ ≤ 2 * Mϱ1 / π := by
              rw [zero_sub, norm_smul, norm_neg, Real.norm_eq_abs]
              have hG_le : |Gcut ϱ d u| ≤ 1 / π := by
                unfold Gcut
                have r1 := ϱ.range (u.1 / d); have r2 := ϱ.range (u.2 / d)
                rw [abs_of_nonneg (div_nonneg (mul_nonneg r1.1 r2.1) (mul_nonneg (by positivity) (Real.sqrt_nonneg _)))]
                have hnum : ϱ.toFun (u.1 / d) * ϱ.toFun (u.2 / d) ≤ 1 :=
                  (mul_le_mul r1.2 r2.2 r2.1 zero_le_one).trans_eq (one_mul 1)
                have hrad : 1 / 2 ≤ √(u.1 ^ 2 + u.2 ^ 2) := by
                  have : ‖u‖ ≤ √(u.1 ^ 2 + u.2 ^ 2) := by
                    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
                    exact max_le (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u.2]))
                      (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u.1]))
                  linarith
                calc ϱ.toFun (u.1 / d) * ϱ.toFun (u.2 / d) / (2 * π * √(u.1 ^ 2 + u.2 ^ 2))
                    ≤ 1 / (2 * π * (1 / 2)) := div_le_div₀ zero_le_one hnum (by positivity)
                      (mul_le_mul_of_nonneg_left hrad (by positivity))
                  _ = 1 / π := by field_simp [Real.pi_ne_zero]
              calc |Gcut ϱ d u| * ‖fderiv ℝ χ₁ u‖ ≤ (1 / π) * (2 * Mϱ1) :=
                    mul_le_mul hG_le (hχ₁_grad u) (norm_nonneg _) (by positivity)
                _ = 2 * Mϱ1 / π := by ring
            linarith
          have hmem : u ∈ Sann := ⟨hu0, hu1⟩
          have hnn1 : 0 ≤ Sfar1.indicator (fun _ => K₁) u := indicator_nonneg (fun _ _ => hK₁_nn) _
          have hnn2 : 0 ≤ Sfar2.indicator (fun u => K₁ / u.1 ^ 2) u := indicator_nonneg (fun _ _ => by positivity) _
          rw [indicator_of_mem hmem]
          calc |g (p - u)| * ‖fderiv ℝ G2 u‖ ≤ B * (2 * Mϱ1 / π + 4 * K₁) :=
                mul_le_mul (hg_bd _) hfd_G2 (norm_nonneg _) hB
            _ ≤ B * (2 * Mϱ1 / π + 4 * K₁ + Sfar1.indicator (fun _ => K₁) u +
                Sfar2.indicator (fun u => K₁ / u.1 ^ 2) u) :=
                mul_le_mul_of_nonneg_left (by linarith) hB
        · push Not at hu1
          -- `1 < ‖u‖`: `G2 =ᶠ[𝓝 u] Gcut ϱ d`, so `‖fderiv G2 u‖ ≤ K₁ / ‖u‖²`.
          by_cases hu2 : 2 * R < |u.2|
          · have hpu2 : R ≤ |(p - u).2| := by
              have htri := abs_sub_abs_le_abs_sub u.2 p.2
              have heq' : u.2 - p.2 = -(p - u).2 := by simp
              rw [heq', abs_neg] at htri; linarith
            rw [hg_supp (p - u) hpu2, abs_zero, zero_mul]
            have : 0 ≤ Sann.indicator (fun _ => 2 * Mϱ1 / π + 4 * K₁) u +
                Sfar1.indicator (fun _ => K₁) u + Sfar2.indicator (fun u => K₁ / u.1 ^ 2) u := by
              refine add_nonneg (add_nonneg (indicator_nonneg (fun _ _ => by positivity) _)
                (indicator_nonneg (fun _ _ => hK₁_nn) _)) (indicator_nonneg (fun _ _ => by positivity) _)
            exact mul_nonneg hB this
          · push Not at hu2
            have heq_nhds : G2 =ᶠ[𝓝 u] Gcut ϱ d := by
              obtain ⟨r₀, hr₀, hsupp₀⟩ := ϱ.support
              rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lt_max_iff] at hu1
              rcases hu1 with h1 | h2
              · filter_upwards [(isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).mem_nhds
                  (show r₀ < |u.1| by linarith)] with v hv
                simp [G2, χ₁, hsupp₀ _ hv.le]
              · filter_upwards [(isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).mem_nhds
                  (show r₀ < |u.2| by linarith)] with v hv
                simp [G2, χ₁, hsupp₀ _ hv.le]
            have hG' : ‖fderiv ℝ G2 u‖ ≤ K₁ / ‖u‖ ^ 2 := by
              rw [heq_nhds.fderiv_eq]
              have := hK₁ hd_pos u hne; rwa [norm_iteratedFDeriv_one] at this
            have hnn_a : 0 ≤ Sann.indicator (fun _ => 2 * Mϱ1 / π + 4 * K₁) u :=
              indicator_nonneg (fun _ _ => by positivity) _
            by_cases hx1 : |u.1| ≤ 1
            · have hmem : u ∈ Sfar1 := ⟨abs_le.mp hx1, abs_le.mp hu2⟩
              have hle1 : K₁ / ‖u‖ ^ 2 ≤ K₁ := by
                have : (1 : ℝ) ≤ ‖u‖ ^ 2 := by nlinarith [hu1]
                exact (div_le_self hK₁_nn this)
              have hnn2 : 0 ≤ Sfar2.indicator (fun u => K₁ / u.1 ^ 2) u :=
                indicator_nonneg (fun _ _ => by positivity) _
              rw [indicator_of_mem hmem]
              calc |g (p - u)| * ‖fderiv ℝ G2 u‖ ≤ B * K₁ :=
                    mul_le_mul (hg_bd _) (hG'.trans hle1) (norm_nonneg _) hB
                _ ≤ B * (Sann.indicator (fun _ => 2 * Mϱ1 / π + 4 * K₁) u + K₁ +
                    Sfar2.indicator (fun u => K₁ / u.1 ^ 2) u) :=
                    mul_le_mul_of_nonneg_left (by linarith) hB
            · push Not at hx1
              have hmem : u ∈ Sfar2 := ⟨hx1, hu2⟩
              have hle2 : K₁ / ‖u‖ ^ 2 ≤ K₁ / u.1 ^ 2 := by
                have h1 : u.1 ^ 2 ≤ ‖u‖ ^ 2 := by
                  rw [← sq_abs u.1]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
                have hu1_pos : 0 < u.1 ^ 2 := by rw [← sq_abs]; nlinarith [hx1]
                exact div_le_div_of_nonneg_left hK₁_nn hu1_pos h1
              have hnn1 : 0 ≤ Sfar1.indicator (fun _ => K₁) u :=
                indicator_nonneg (fun _ _ => hK₁_nn) _
              rw [indicator_of_mem hmem]
              calc |g (p - u)| * ‖fderiv ℝ G2 u‖ ≤ B * (K₁ / u.1 ^ 2) :=
                    mul_le_mul (hg_bd _) (hG'.trans hle2) (norm_nonneg _) hB
                _ ≤ B * (Sann.indicator (fun _ => 2 * Mϱ1 / π + 4 * K₁) u +
                    Sfar1.indicator (fun _ => K₁) u + K₁ / u.1 ^ 2) :=
                    mul_le_mul_of_nonneg_left (by linarith) hB
    -- Integrability and exact integral bounds for `Sann`, `Sfar1`, `Sfar2`!
    have hSann_meas : MeasurableSet Sann :=
      (isClosed_le continuous_const continuous_norm).measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet
    have hSann_sub : Sann ⊆ Icc (-1) 1 ×ˢ Icc (-1) 1 := fun u hu =>
      ⟨abs_le.mp ((le_max_left _ _).trans hu.2), abs_le.mp ((le_max_right _ _).trans hu.2)⟩
    have hSann_fin : volume Sann < ⊤ :=
      lt_of_le_of_lt (measure_mono hSann_sub) (isCompact_Icc.prod isCompact_Icc).measure_lt_top
    have hI_ann_int : Integrable (Sann.indicator (fun _ : ℝ × ℝ => 2 * Mϱ1 / π + 4 * K₁)) volume :=
      (integrableOn_const hSann_fin.ne).integrable_indicator hSann_meas
    have hI_ann_le : ∫ u, Sann.indicator (fun _ : ℝ × ℝ => 2 * Mϱ1 / π + 4 * K₁) u ≤ C_ann := by
      rw [integral_indicator hSann_meas, setIntegral_const, smul_eq_mul, Measure.real]
      have hvol : (volume Sann).toReal ≤ 4 := by
        have h1 : volume Sann ≤ volume (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := measure_mono hSann_sub
        have h2 : volume (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) = ENNReal.ofReal 4 := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
          rw [show (1 : ℝ) - (-1) = 2 by ring, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
        rw [h2] at h1
        simpa using ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne h1
      dsimp only [C_ann]; exact mul_le_mul_of_nonneg_right hvol (by positivity)
    have hSfar1_meas : MeasurableSet Sfar1 := measurableSet_Icc.prod measurableSet_Icc
    have hI_far1_int : Integrable (Sfar1.indicator (fun _ : ℝ × ℝ => K₁)) volume :=
      (integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne).integrable_indicator hSfar1_meas
    have hI_far1_le : ∫ u, Sfar1.indicator (fun _ : ℝ × ℝ => K₁) u ≤ 8 * R * K₁ := by
      rw [integral_indicator hSfar1_meas, setIntegral_const, smul_eq_mul, Measure.real]
      have hvol : (volume Sfar1).toReal = 8 * R := by
        dsimp only [Sfar1]
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by linarith)]
        ring
      rw [hvol]
    have hSfar2_eq : Sfar2 = {x : ℝ | 1 < |x|} ×ˢ Icc (-(2 * R)) (2 * R) := by
      ext u; simp [Sfar2, abs_le]
    have hSfar2_meas : MeasurableSet Sfar2 := by
      rw [hSfar2_eq]
      exact (isOpen_lt continuous_const continuous_abs).measurableSet.prod measurableSet_Icc
    have h1d_inv_sq : IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) {x : ℝ | 1 < |x|} volume ∧
        ∫ x in {x : ℝ | 1 < |x|}, (x ^ 2)⁻¹ ≤ 2 := by
      have hset : {x : ℝ | 1 < |x|} = Ioi (1 : ℝ) ∪ Iio (-1 : ℝ) := by
        ext x; simp only [mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio, lt_abs]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (by linarith)
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (by linarith)
      have hpos_int : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ioi 1) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
      have hpos_eq : EqOn (fun x : ℝ => (x ^ 2)⁻¹) (fun x : ℝ => x ^ (-2 : ℝ)) (Ioi 1) := by
        intro x hx
        have hx0 : 0 ≤ x := by linarith [mem_Ioi.mp hx]
        change (x ^ 2)⁻¹ = x ^ (-2 : ℝ)
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0, Real.rpow_natCast]
      have hpos : IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) (Ioi 1) volume :=
        hpos_int.congr_fun (fun x hx => (hpos_eq hx).symm) measurableSet_Ioi
      have hneg : IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) (Iio (-1)) volume := by
        have h := hpos.comp_neg
        simpa [neg_sq] using h
      refine ⟨by rw [hset]; exact hpos.union hneg, ?_⟩
      rw [hset, setIntegral_union (Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ => by linarith [mem_Ioi.mp h1, mem_Iio.mp h2])
        measurableSet_Iio hpos hneg]
      have hval_pos : ∫ x in Ioi (1 : ℝ), (x ^ 2)⁻¹ = 1 := by
        rw [setIntegral_congr_fun measurableSet_Ioi hpos_eq, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
        norm_num
      have hval_neg : ∫ x in Iio (-1 : ℝ), (x ^ 2)⁻¹ = 1 := by
        have h := integral_neg_eq_self (fun x : ℝ => (Ioi (1 : ℝ)).indicator (fun t => (t ^ 2)⁻¹) x) volume
        have hcomp : (fun x : ℝ => (Ioi (1 : ℝ)).indicator (fun t => (t ^ 2)⁻¹) (-x)) =
            (Iio (-1 : ℝ)).indicator (fun t => (t ^ 2)⁻¹) := by
          funext x; by_cases hx : x < -1
          · rw [indicator_of_mem (show -x ∈ Ioi 1 by simp; linarith), indicator_of_mem hx, neg_sq]
          · rw [indicator_of_notMem (show -x ∉ Ioi 1 by simp; linarith), indicator_of_notMem hx]
        rw [hcomp, integral_indicator measurableSet_Iio, integral_indicator measurableSet_Ioi] at h
        rw [h, hval_pos]
      linarith
    have hI_far2_int : Integrable (Sfar2.indicator (fun u : ℝ × ℝ => K₁ / u.1 ^ 2)) volume := by
      rw [hSfar2_eq, integrable_indicator_iff ((isOpen_lt continuous_const continuous_abs).measurableSet.prod measurableSet_Icc)]
      have hprod : IntegrableOn (fun u : ℝ × ℝ => (K₁ * (u.1 ^ 2)⁻¹) * (1 : ℝ))
          ({x : ℝ | 1 < |x|} ×ˢ Icc (-(2 * R)) (2 * R)) volume := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact (h1d_inv_sq.1.const_mul K₁).mul_prod (integrableOn_const isCompact_Icc.measure_lt_top.ne)
      simpa [div_eq_mul_inv] using hprod
    have hI_far2_le : ∫ u, Sfar2.indicator (fun u : ℝ × ℝ => K₁ / u.1 ^ 2) u ≤ 8 * R * K₁ := by
      rw [integral_indicator hSfar2_meas, hSfar2_eq, Measure.volume_eq_prod, ← Measure.prod_restrict]
      have hprod_eq : (fun u : ℝ × ℝ => K₁ / u.1 ^ 2) = fun u => (K₁ * (u.1 ^ 2)⁻¹) * (1 : ℝ) := by
        funext u; ring
      rw [hprod_eq, integral_prod_mul (f := fun x => K₁ * (x ^ 2)⁻¹) (g := fun _ => (1 : ℝ)),
        integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real,
        Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      have h1 : K₁ * (∫ x in {x : ℝ | 1 < |x|}, (x ^ 2)⁻¹) ≤ K₁ * 2 :=
        mul_le_mul_of_nonneg_left h1d_inv_sq.2 hK₁_nn
      nlinarith [hR, hK₁_nn]
    have hdom_full_int : Integrable (fun u : ℝ × ℝ =>
        B * (Sann.indicator (fun _ => 2 * Mϱ1 / π + 4 * K₁) u +
             Sfar1.indicator (fun _ => K₁) u +
             Sfar2.indicator (fun u => K₁ / u.1 ^ 2) u)) volume :=
      ((hI_ann_int.add hI_far1_int).add hI_far2_int).const_mul B
    have hlhs_int : Integrable (fun u : ℝ × ℝ => ‖g (p - u) • fderiv ℝ G2 u‖) volume := by
      refine (hG2'_int.norm.const_mul B).mono'
        ((hg_cd.continuous.comp (continuous_const.sub continuous_id)).smul
          (hG2_cd.continuous_fderiv (by simp))).norm.aestronglyMeasurable
        (Eventually.of_forall fun u => by
          rw [norm_norm, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hg_bd _) (norm_nonneg _))
    refine (integral_mono hlhs_int hdom_full_int hdom_pt).trans ?_
    rw [integral_const_mul]
    have hsplit_int : ∫ u : ℝ × ℝ, (Sann.indicator (fun _ => 2 * Mϱ1 / π + 4 * K₁) u +
          Sfar1.indicator (fun _ => K₁) u + Sfar2.indicator (fun u => K₁ / u.1 ^ 2) u) =
        (∫ u, Sann.indicator (fun _ => 2 * Mϱ1 / π + 4 * K₁) u) +
        (∫ u, Sfar1.indicator (fun _ => K₁) u) +
        (∫ u, Sfar2.indicator (fun u => K₁ / u.1 ^ 2) u) := by
      have h12 : Integrable (fun u => Sann.indicator (fun _ => 2 * Mϱ1 / π + 4 * K₁) u +
          Sfar1.indicator (fun _ => K₁) u) volume := hI_ann_int.add hI_far1_int
      rw [integral_add h12 hI_far2_int, integral_add hI_ann_int hI_far1_int]
    rw [hsplit_int]
    have hsum : (∫ u, Sann.indicator (fun _ => 2 * Mϱ1 / π + 4 * K₁) u) +
        (∫ u, Sfar1.indicator (fun _ => K₁) u) +
        (∫ u, Sfar2.indicator (fun u => K₁ / u.1 ^ 2) u) ≤ C_ann + C_far := by
      dsimp only [C_far]; linarith [hI_ann_le, hI_far1_le, hI_far2_le]
    calc B * _ ≤ B * (C_ann + C_far) := mul_le_mul_of_nonneg_left hsum hB
      _ = (C_ann + C_far) * B := mul_comm _ _
  -- Combine `hT1` and `hT2` into `‖Kd ϱ d g p‖`!
  have hnorm_fd : ‖fderiv ℝ (nearPotential ϱ d g) p‖ ≤ C_b * B := by
    rw [hfd_eq]
    refine (norm_add_le _ _).trans ?_
    dsimp only [C_b]; linarith [hT1, hT2]
  unfold Kd
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
  have h1 : |fderiv ℝ (nearPotential ϱ d g) p (0, 1)| ≤ ‖fderiv ℝ (nearPotential ϱ d g) p‖ := by
    have := (fderiv ℝ (nearPotential ϱ d g) p).le_opNorm (0, 1)
    simpa [Prod.norm_def] using this
  have h2 : |fderiv ℝ (nearPotential ϱ d g) p (1, 0)| ≤ ‖fderiv ℝ (nearPotential ϱ d g) p‖ := by
    have := (fderiv ℝ (nearPotential ϱ d g) p).le_opNorm (1, 0)
    simpa [Prod.norm_def] using this
  exact max_le (h1.trans hnorm_fd) (h2.trans hnorm_fd)

/-- Uniform-in-`d ≥ max 1 R` Lipschitz bound in the horizontal scale `λ ∈ [lam_lo, lam_hi]`
for the Jacobian matrix `skewMatOfBilin (hessI2 ϱ d r₀ (fun w => h (λ * w.1, w.2)))` when
`h` is continuous, `|h| ≤ 1`, and supported in `r₀ ≤ |w.2| ≤ R`. -/
lemma frob_jac_Kd_scale_lip (ϱ : GevreyBump) {r₀ R lam_lo lam_hi : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hlo : 0 < lam_lo) (hhi : lam_lo ≤ lam_hi) :
    ∃ C_sc : ℝ, 0 ≤ C_sc ∧ ∀ {d lam₁ lam₂ : ℝ}, max 1 R ≤ d →
      lam₁ ∈ Icc lam_lo lam_hi → lam₂ ∈ Icc lam_lo lam_hi →
      ∀ {h : ℝ × ℝ → ℝ}, Continuous h → (∀ w, |h w| ≤ 1) →
        (∀ w : ℝ × ℝ, (|w.2| ≤ r₀ ∨ R ≤ |w.2|) → h w = 0) →
        frob (skewMatOfBilin (hessI2 ϱ d r₀ (fun w => h (lam₁ * w.1, w.2))) -
              skewMatOfBilin (hessI2 ϱ d r₀ (fun w => h (lam₂ * w.1, w.2)))) ≤
          C_sc * |lam₁ - lam₂| := by
  obtain ⟨K₂, hK₂_nn, hK₂⟩ := norm_iteratedFDeriv_Gcut_le ϱ 2
  obtain ⟨K₃, hK₃_nn, hK₃⟩ := norm_iteratedFDeriv_Gcut_le ϱ 3
  -- Bound the derivative of `lam ↦ lam⁻¹ • D²(Gcut ϱ d)(-x / lam, -y) v w` for `lam ∈ [lam_lo, lam_hi]`.
  let M_kern : ℝ := (K₂ + K₃) / lam_lo ^ 2
  have hM_kern_nn : 0 ≤ M_kern := by dsimp only [M_kern]; positivity
  -- Integrability and bound of `1 / (max (|x| / lam_hi) r₀) ^ 3` over `x ∈ ℝ`
  have h1d_int : Integrable (fun x : ℝ => (max (|x| / lam_hi) r₀)⁻¹ ^ 3) volume := by
    have hlam_hi_pos : 0 < lam_hi := lt_of_lt_of_le hlo hhi
    let I1 : Set ℝ := Icc (-(lam_hi * r₀)) (lam_hi * r₀)
    have hcont : Continuous (fun x : ℝ => (max (|x| / lam_hi) r₀)⁻¹ ^ 3) :=
      ((continuous_abs.div_const lam_hi |>.max continuous_const).inv₀
        (fun x => (lt_of_lt_of_le hr₀ (le_max_right _ _)).ne')).pow 3
    have hpos_int : IntegrableOn (fun x : ℝ => (lam_hi / x) ^ 3) (Ioi (lam_hi * r₀)) volume := by
      have h1 : IntegrableOn (fun x : ℝ => x ^ (-3 : ℝ)) (Ioi (lam_hi * r₀)) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) (mul_pos hlam_hi_pos hr₀)
      have heq : EqOn (fun x : ℝ => (lam_hi / x) ^ 3) (fun x : ℝ => lam_hi ^ 3 * x ^ (-3 : ℝ))
          (Ioi (lam_hi * r₀)) := fun x hx => by
        have hxpos : 0 < x := lt_trans (mul_pos hlam_hi_pos hr₀) (mem_Ioi.mp hx)
        change (lam_hi / x) ^ 3 = lam_hi ^ 3 * x ^ (-3 : ℝ)
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hxpos.le, Real.rpow_natCast, div_pow, div_eq_mul_inv]
      have h1_mul : IntegrableOn (fun x : ℝ => lam_hi ^ 3 * x ^ (-3 : ℝ)) (Ioi (lam_hi * r₀)) volume :=
        h1.const_mul (lam_hi ^ 3)
      exact h1_mul.congr_fun (fun x hx => (heq hx).symm) measurableSet_Ioi
    have hneg_int : IntegrableOn (fun x : ℝ => (lam_hi / (-x)) ^ 3) (Iio (-(lam_hi * r₀))) volume := by
      simpa using hpos_int.comp_neg
    have hdom_int : Integrable (fun x : ℝ =>
        I1.indicator (fun _ => r₀⁻¹ ^ 3) x +
        (Ioi (lam_hi * r₀)).indicator (fun x => (lam_hi / x) ^ 3) x +
        (Iio (-(lam_hi * r₀))).indicator (fun x => (lam_hi / (-x)) ^ 3) x) volume :=
      (((integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc).add
        (hpos_int.integrable_indicator measurableSet_Ioi)).add
        (hneg_int.integrable_indicator measurableSet_Iio)
    refine hdom_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases h1 : |x| ≤ lam_hi * r₀
    · have hmem : x ∈ I1 := abs_le.mp h1
      have hmax : max (|x| / lam_hi) r₀ = r₀ := max_eq_right ((div_le_iff₀ hlam_hi_pos).mpr (by linarith))
      rw [hmax, indicator_of_mem hmem]
      have hnn1 : 0 ≤ (Ioi (lam_hi * r₀)).indicator (fun t => (lam_hi / t) ^ 3) x :=
        indicator_nonneg (fun t ht => by have := lt_trans (mul_pos hlam_hi_pos hr₀) (mem_Ioi.mp ht); positivity) _
      have hnn2 : 0 ≤ (Iio (-(lam_hi * r₀))).indicator (fun t => (lam_hi / (-t)) ^ 3) x :=
        indicator_nonneg (fun t ht => by
          have : 0 < -t := by linarith [mem_Iio.mp ht, mul_pos hlam_hi_pos hr₀]
          positivity) _
      linarith
    · push Not at h1
      have hmax : max (|x| / lam_hi) r₀ = |x| / lam_hi :=
        max_eq_left ((le_div_iff₀ hlam_hi_pos).mpr (by linarith))
      rw [hmax, inv_div]
      have hnn0 : 0 ≤ I1.indicator (fun _ => r₀⁻¹ ^ 3) x := indicator_nonneg (fun _ _ => by positivity) _
      rcases lt_or_gt_of_ne (show x ≠ 0 by intro h0; rw [h0, abs_zero] at h1; linarith [mul_pos hlam_hi_pos hr₀]) with hx | hx
      · rw [abs_of_neg hx] at h1 ⊢
        have hmem : x ∈ Iio (-(lam_hi * r₀)) := by simp; linarith
        have hnn1 : 0 ≤ (Ioi (lam_hi * r₀)).indicator (fun t => (lam_hi / t) ^ 3) x :=
          indicator_nonneg (fun t ht => by have := lt_trans (mul_pos hlam_hi_pos hr₀) (mem_Ioi.mp ht); positivity) _
        rw [indicator_of_mem hmem]; linarith
      · rw [abs_of_pos hx] at h1 ⊢
        have hmem : x ∈ Ioi (lam_hi * r₀) := h1
        have hnn2 : 0 ≤ (Iio (-(lam_hi * r₀))).indicator (fun t => (lam_hi / (-t)) ^ 3) x :=
          indicator_nonneg (fun t ht => by
            have : 0 < -t := by linarith [mem_Iio.mp ht, mul_pos hlam_hi_pos hr₀]
            positivity) _
        rw [indicator_of_mem hmem]; linarith
  let I_1d : ℝ := ∫ x : ℝ, (max (|x| / lam_hi) r₀)⁻¹ ^ 3
  have hI_1d_nn : 0 ≤ I_1d := integral_nonneg fun _ => by positivity
  let C_sc : ℝ := 2 * (2 * R * M_kern * I_1d)
  refine ⟨C_sc, by dsimp only [C_sc]; have : 0 < R := hr₀.trans hR; positivity, fun {d lam₁ lam₂} hd hlam₁ hlam₂ {h} hh_cont hh_bd hh_supp => ?_⟩
  have hd1 : 1 ≤ d := (le_max_left 1 R).trans hd
  have hdR : R ≤ d := (le_max_right 1 R).trans hd
  have hd_pos : 0 < d := by linarith
  have hlam₁_pos : 0 < lam₁ := lt_of_lt_of_le hlo hlam₁.1
  have hlam₂_pos : 0 < lam₂ := lt_of_lt_of_le hlo hlam₂.1
  have hlam_hi_pos : 0 < lam_hi := lt_of_lt_of_le hlo hhi
  -- Rewrite `hessI2 ϱ d r₀ (fun w => h (lam * w.1, w.2)) v w` as a 2D integral over `ℝ × [-R, R]`
  -- with variable `x = lam * w.1`!
  let Bstrip : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-R) R
  have hBstrip_meas : MeasurableSet Bstrip := MeasurableSet.univ.prod measurableSet_Icc
  have hfd2_cont : ContinuousOn (fun u => fderiv ℝ (fderiv ℝ (Gcut ϱ d)) u) {u : ℝ × ℝ | u ≠ 0} :=
    fun u hu =>
      ((((contDiffAt_Gcut ϱ d hu).of_le (by simp : (3 : WithTop ℕ∞) ≤ ∞)).fderiv_right
        (by norm_num : ((2 : ℕ) : WithTop ℕ∞) + 1 ≤ 3)).fderiv_right
        (by norm_num : ((1 : ℕ) : WithTop ℕ∞) + 1 ≤ 2)).continuousAt.continuousWithinAt
  have hint_B_lam : ∀ (lam : ℝ), lam ∈ Icc lam_lo lam_hi → ∀ (v₁ v₂ : ℝ × ℝ), ‖v₁‖ ≤ 1 → ‖v₂‖ ≤ 1 →
      IntegrableOn (fun q : ℝ × ℝ =>
        h q * (lam⁻¹ * (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-(q.1 / lam), -q.2) v₁ v₂))) Bstrip volume := by
    intro lam hlam v₁ v₂ hv₁ hv₂
    have hlam_pos : 0 < lam := lt_of_lt_of_le hlo hlam.1
    have hdom2d : IntegrableOn (fun q : ℝ × ℝ =>
        (K₂ / lam_lo) * (max (|q.1| / lam_hi) r₀)⁻¹ ^ 3) Bstrip volume := by
      rw [show Bstrip = univ ×ˢ Icc (-R) R from rfl, IntegrableOn, Measure.volume_eq_prod,
        ← Measure.prod_restrict, Measure.restrict_univ]
      have hprod : Integrable (fun q : ℝ × ℝ =>
          ((K₂ / lam_lo) * (max (|q.1| / lam_hi) r₀)⁻¹ ^ 3) * (1 : ℝ))
          (volume.prod (volume.restrict (Icc (-R) R))) :=
        (h1d_int.const_mul (K₂ / lam_lo)).mul_prod (integrableOn_const isCompact_Icc.measure_lt_top.ne)
      simpa using hprod
    have hmeas : AEStronglyMeasurable (fun q : ℝ × ℝ =>
        h q * (lam⁻¹ * (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-(q.1 / lam), -q.2) v₁ v₂)))
        (volume.restrict Bstrip) := by
      have hopen_sub : MeasurableSet ({q : ℝ × ℝ | r₀ < |q.2|} : Set (ℝ × ℝ)) :=
        (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).measurableSet
      have hcont_on : ContinuousOn (fun q : ℝ × ℝ =>
          h q * (lam⁻¹ * (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-(q.1 / lam), -q.2) v₁ v₂)))
          {q : ℝ × ℝ | r₀ < |q.2|} := by
        have hmap : MapsTo (fun q : ℝ × ℝ => (-(q.1 / lam), -q.2)) {q : ℝ × ℝ | r₀ < |q.2|}
            {u : ℝ × ℝ | u ≠ 0} := fun q hq h0 => by
          have hq2_0 : q.2 = 0 := by have := congrArg Prod.snd h0; simp at this; exact this
          have hq' : r₀ < |q.2| := hq
          rw [hq2_0, abs_zero] at hq'; linarith
        exact hh_cont.continuousOn.mul (continuousOn_const.mul
          (((hfd2_cont.comp ((continuous_fst.div_const lam).neg.prodMk continuous_snd.neg).continuousOn hmap).clm_apply
            continuousOn_const).clm_apply continuousOn_const))
      have hpt0 : ∀ q : ℝ × ℝ,
          h q * (lam⁻¹ * (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-(q.1 / lam), -q.2) v₁ v₂)) =
          ({q : ℝ × ℝ | r₀ < |q.2|}).indicator (fun q =>
            h q * (lam⁻¹ * (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-(q.1 / lam), -q.2) v₁ v₂))) q := by
        intro q
        by_cases hq : r₀ < |q.2|
        · rw [indicator_of_mem hq]
        · push Not at hq; rw [indicator_of_notMem (not_lt.mpr hq), hh_supp q (Or.inl hq), zero_mul]
      rw [funext hpt0]
      exact ((aestronglyMeasurable_indicator_iff hopen_sub).mpr
        (hcont_on.aestronglyMeasurable hopen_sub)).mono_measure Measure.restrict_le_self
    refine hdom2d.mono' hmeas (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hlam_pos)]
    by_cases hq : |q.2| ≤ r₀
    · rw [hh_supp q (Or.inl hq), abs_zero, zero_mul]; positivity
    · push Not at hq
      let u : ℝ × ℝ := (-(q.1 / lam), -q.2)
      have hu_ne : u ≠ 0 := fun h0 => by
        have hq2_0 : q.2 = 0 := by have := congrArg Prod.snd h0; simp [u] at this; exact this
        rw [hq2_0, abs_zero] at hq; linarith
      have hu_norm_ge : max (|q.1| / lam_hi) r₀ ≤ ‖u‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        simp only [u, abs_neg, abs_div, abs_of_pos hlam_pos]
        exact max_le (le_trans (div_le_div_of_nonneg_left (abs_nonneg _) hlam_pos hlam.2) (le_max_left _ _))
          (hq.le.trans (le_max_right _ _))
      have hmax_pos : 0 < max (|q.1| / lam_hi) r₀ := lt_of_lt_of_le hr₀ (le_max_right _ _)
      have hinv_u3 : ‖u‖⁻¹ ^ 3 ≤ (max (|q.1| / lam_hi) r₀)⁻¹ ^ 3 :=
        pow_le_pow_left₀ (by positivity) (inv_anti₀ hmax_pos hu_norm_ge) 3
      have hH2_bd : |fderiv ℝ (fderiv ℝ (Gcut ϱ d)) u v₁ v₂| ≤ K₂ * ‖u‖⁻¹ ^ 3 := by
        have heq_it : fderiv ℝ (fderiv ℝ (Gcut ϱ d)) u v₁ v₂ = iteratedFDeriv ℝ 2 (Gcut ϱ d) u ![v₁, v₂] := by
          rw [iteratedFDeriv_two_apply]; rfl
        rw [heq_it, ← Real.norm_eq_abs]
        have h1 : ‖iteratedFDeriv ℝ 2 (Gcut ϱ d) u ![v₁, v₂]‖ ≤ ‖iteratedFDeriv ℝ 2 (Gcut ϱ d) u‖ := by
          calc ‖iteratedFDeriv ℝ 2 (Gcut ϱ d) u ![v₁, v₂]‖
              ≤ ‖iteratedFDeriv ℝ 2 (Gcut ϱ d) u‖ * ∏ i : Fin 2, ‖![v₁, v₂] i‖ :=
                (iteratedFDeriv ℝ 2 (Gcut ϱ d) u).le_opNorm _
            _ = ‖iteratedFDeriv ℝ 2 (Gcut ϱ d) u‖ * (‖v₁‖ * ‖v₂‖) := by simp [Fin.prod_univ_two]
            _ ≤ ‖iteratedFDeriv ℝ 2 (Gcut ϱ d) u‖ * (1 * 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hv₁ hv₂ (norm_nonneg _) zero_le_one) (norm_nonneg _)
            _ = ‖iteratedFDeriv ℝ 2 (Gcut ϱ d) u‖ := by ring
        exact h1.trans ((hK₂ hd_pos u hu_ne).trans_eq (by rw [inv_pow, div_eq_mul_inv]))
      calc |h q| * (lam⁻¹ * |fderiv ℝ (fderiv ℝ (Gcut ϱ d)) u v₁ v₂|)
          ≤ 1 * (lam_lo⁻¹ * (K₂ * (max (|q.1| / lam_hi) r₀)⁻¹ ^ 3)) :=
            mul_le_mul (hh_bd q) (mul_le_mul (inv_anti₀ hlo hlam.1)
              (hH2_bd.trans (mul_le_mul_of_nonneg_left hinv_u3 hK₂_nn)) (abs_nonneg _) (by positivity))
              (by positivity) zero_le_one
        _ = (K₂ / lam_lo) * (max (|q.1| / lam_hi) r₀)⁻¹ ^ 3 := by ring
  have hhess_eval : ∀ (lam : ℝ), lam ∈ Icc lam_lo lam_hi → ∀ (v₁ v₂ : ℝ × ℝ), ‖v₁‖ ≤ 1 → ‖v₂‖ ≤ 1 →
      hessI2 ϱ d r₀ (fun w => h (lam * w.1, w.2)) v₁ v₂ =
        ∫ q in Bstrip, h q * (lam⁻¹ * (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-(q.1 / lam), -q.2) v₁ v₂)) := by
    intro lam hlam_mem v₁ v₂ hv₁ hv₂
    have hlam : 0 < lam := lt_of_lt_of_le hlo hlam_mem.1
    -- First evaluate `hessI2` at `(v₁, v₂)` inside the Bochner integral.
    have hint_k : Integrable ((Kbox d r₀).indicator
        (fun w => h (lam * w.1, w.2) • fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-w))) volume := by
      have hcont_k : ContinuousOn (fun w : ℝ × ℝ => h (lam * w.1, w.2) • fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-w))
          (Kbox d r₀) := by
        refine (hh_cont.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)).continuousOn.smul ?_
        have hsub : (fun w : ℝ × ℝ => -w) '' (Kbox d r₀) ⊆ {u : ℝ × ℝ | u ≠ 0} := by
          rintro _ ⟨w, hw, rfl⟩ h0
          have hw2_0 : w.2 = 0 := by have := congrArg Prod.snd h0; simp at this; exact this
          have hle := hw.1; rw [hw2_0, abs_zero] at hle; linarith
        exact hfd2_cont.comp continuous_neg.continuousOn fun w hw => hsub ⟨w, hw, rfl⟩
      have hK_comp : IsCompact (Kbox d r₀) := by
        refine IsCompact.of_isClosed_subset
          ((isCompact_Icc (a := -(2 * d)) (b := 2 * d)).prod (isCompact_Icc (a := -(2 * d)) (b := 2 * d))) ?_
          (Kbox_subset_square d r₀)
        exact (isClosed_le continuous_const (continuous_abs.comp continuous_snd)).inter
          ((isClosed_le (continuous_abs.comp continuous_fst) continuous_const).inter
            (isClosed_le (continuous_abs.comp continuous_snd) continuous_const))
      exact (hcont_k.integrableOn_compact hK_comp).integrable_indicator (measurableSet_Kbox d r₀)
    let ev : ((ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ v₂).comp (ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ) v₁)
    have hev1 : hessI2 ϱ d r₀ (fun w => h (lam * w.1, w.2)) v₁ v₂ =
        ∫ w : ℝ × ℝ, (Kbox d r₀).indicator
          (fun w => h (lam * w.1, w.2) * (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-w) v₁ v₂)) w := by
      change ev (hessI2 ϱ d r₀ (fun w => h (lam * w.1, w.2))) = _
      unfold hessI2
      rw [← ev.integral_comp_comm hint_k]
      congr 1; funext w
      by_cases hw : w ∈ Kbox d r₀ <;> simp [ev, hw, smul_eq_mul]
    rw [hev1]
    -- The integrand vanishes outside `Kbox d r₀` on `Bstrip` AND outside `Bstrip` on `Kbox d r₀`!
    have hpt_eq : (Kbox d r₀).indicator
          (fun w => h (lam * w.1, w.2) * (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-w) v₁ v₂)) =
        Bstrip.indicator
          (fun w => h (lam * w.1, w.2) * (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-w) v₁ v₂)) := by
      funext w
      by_cases hwB : w ∈ Bstrip
      · by_cases hwK : w ∈ Kbox d r₀
        · rw [indicator_of_mem hwK, indicator_of_mem hwB]
        · rw [indicator_of_notMem hwK, indicator_of_mem hwB]
          have hw2 : |w.2| ≤ R := abs_le.mpr hwB.2
          by_cases hr : |w.2| ≤ r₀
          · rw [hh_supp (lam * w.1, w.2) (Or.inl hr), zero_mul]
          · push Not at hr
            have hbig : 2 * d < |w.1| := by
              by_contra h1; push Not at h1
              exact hwK ⟨hr.le, h1, hw2.trans (by linarith)⟩
            obtain ⟨r₁, hr₁, hsupp₁⟩ := ϱ.support
            have hzero : Gcut ϱ d =ᶠ[𝓝 (-w)] Function.const (ℝ × ℝ) (0 : ℝ) := by
              have hopen : {u : ℝ × ℝ | r₁ < |u.1 / d|} ∈ 𝓝 (-w) :=
                (isOpen_lt continuous_const (continuous_abs.comp (continuous_fst.div_const d))).mem_nhds
                  (show r₁ < |(-w).1 / d| by
                    rw [Prod.fst_neg, neg_div, abs_neg, abs_div, abs_of_pos hd_pos]
                    have : (2 : ℝ) < |w.1| / d := (lt_div_iff₀ hd_pos).mpr (by linarith)
                    linarith)
              filter_upwards [hopen] with u hu; unfold Gcut; rw [hsupp₁ _ hu.le]; simp
            have hfd1 : fderiv ℝ (Gcut ϱ d) =ᶠ[𝓝 (-w)] Function.const (ℝ × ℝ) (0 : (ℝ × ℝ) →L[ℝ] ℝ) :=
              hzero.eventuallyEq_nhds.mono fun u hu => by rw [hu.fderiv_eq, fderiv_const]; rfl
            rw [hfd1.fderiv_eq, fderiv_const]; simp
      · rw [indicator_of_notMem hwB]
        by_cases hwK : w ∈ Kbox d r₀
        · rw [indicator_of_mem hwK]
          have hRlt : R < |w.2| := by
            by_contra hle; push Not at hle; exact hwB ⟨mem_univ _, abs_le.mp hle⟩
          rw [hh_supp (lam * w.1, w.2) (Or.inr hRlt.le), zero_mul]
        · rw [indicator_of_notMem hwK]
    rw [hpt_eq, integral_indicator hBstrip_meas]
    have hint_B : IntegrableOn (fun w : ℝ × ℝ =>
        h (lam * w.1, w.2) * (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-w) v₁ v₂)) Bstrip volume := by
      rw [← integrable_indicator_iff hBstrip_meas, ← hpt_eq]
      exact (ev.integrable_comp hint_k).congr (Eventually.of_forall fun w => by
        by_cases hw : w ∈ Kbox d r₀ <;> simp [ev, hw, smul_eq_mul])
    have hch : ∀ y : ℝ, ∫ x : ℝ, h (lam * x, y) * (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-x, -y) v₁ v₂) =
        ∫ x : ℝ, h (x, y) * (lam⁻¹ * (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-(x / lam), -y) v₁ v₂)) := by
      intro y
      have h1 := Measure.integral_comp_mul_left
        (fun t : ℝ => h (t, y) * (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-(t / lam), -y) v₁ v₂)) lam
      rw [abs_of_pos (inv_pos.mpr hlam), smul_eq_mul, ← integral_const_mul] at h1
      have hlhs : (fun x : ℝ => h (lam * x, y) * (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-x, -y) v₁ v₂)) =
          fun x => h (lam * x, y) * (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-(lam * x / lam), -y) v₁ v₂) := by
        funext x; rw [mul_div_cancel_left₀ _ hlam.ne']
      rw [hlhs, h1]
      congr 1; funext x; ring
    have hint_B1_prod : Integrable (fun w : ℝ × ℝ =>
        h (lam * w.1, w.2) * (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-w) v₁ v₂))
        (volume.prod (volume.restrict (Icc (-R) R))) := by
      rwa [IntegrableOn, show Bstrip = univ ×ˢ Icc (-R) R from rfl, Measure.volume_eq_prod,
        ← Measure.prod_restrict, Measure.restrict_univ] at hint_B
    have hint_B2_prod : Integrable (fun q : ℝ × ℝ =>
        h q * (lam⁻¹ * (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-(q.1 / lam), -q.2) v₁ v₂)))
        (volume.prod (volume.restrict (Icc (-R) R))) := by
      have h2 := hint_B_lam lam hlam_mem v₁ v₂ hv₁ hv₂
      rwa [IntegrableOn, show Bstrip = univ ×ˢ Icc (-R) R from rfl, Measure.volume_eq_prod,
        ← Measure.prod_restrict, Measure.restrict_univ] at h2
    rw [show Bstrip = univ ×ˢ Icc (-R) R from rfl, Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_univ, integral_prod_symm _ hint_B1_prod, integral_prod_symm _ hint_B2_prod]
    exact setIntegral_congr_fun measurableSet_Icc fun y _ => hch y
  -- Pointwise MVT bound for `lam ↦ lam⁻¹ * D²(Gcut ϱ d)(-x / lam, -y) v₁ v₂` on `[lam_lo, lam_hi]`!
  have hkern_lip : ∀ (v₁ v₂ : ℝ × ℝ), ‖v₁‖ ≤ 1 → ‖v₂‖ ≤ 1 →
      ∀ q : ℝ × ℝ, r₀ ≤ |q.2| →
      |lam₁⁻¹ * (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-(q.1 / lam₁), -q.2) v₁ v₂) -
       lam₂⁻¹ * (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-(q.1 / lam₂), -q.2) v₁ v₂)| ≤
        M_kern * (max (|q.1| / lam_hi) r₀)⁻¹ ^ 3 * |lam₁ - lam₂| := by
    intro v₁ v₂ hv₁ hv₂ q hq2
    let φk : ℝ → ℝ := fun lam => lam⁻¹ * (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-(q.1 / lam), -q.2) v₁ v₂)
    have hder : ∀ lam ∈ Icc lam_lo lam_hi, ∃ dφ : ℝ, HasDerivAt φk dφ lam ∧
        |dφ| ≤ M_kern * (max (|q.1| / lam_hi) r₀)⁻¹ ^ 3 := by
      intro lam hlam
      have hlam_pos : 0 < lam := lt_of_lt_of_le hlo hlam.1
      let u : ℝ × ℝ := (-(q.1 / lam), -q.2)
      have hu_ne : u ≠ 0 := fun h0 => by
        have : q.2 = 0 := by have := congrArg Prod.snd h0; simp [u] at this; exact this
        rw [this, abs_zero] at hq2; linarith
      have hu_norm_ge : max (|q.1| / lam_hi) r₀ ≤ ‖u‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        simp only [u, abs_neg, abs_div, abs_of_pos hlam_pos]
        exact max_le (le_trans (div_le_div_of_nonneg_left (abs_nonneg _) hlam_pos hlam.2) (le_max_left _ _))
          (hq2.trans (le_max_right _ _))
      have hpath : HasDerivAt (fun t : ℝ => (-(q.1 / t), -q.2)) ((q.1 / lam ^ 2, (0 : ℝ))) lam := by
        have h1 : HasDerivAt (fun t : ℝ => -(q.1 / t)) (q.1 / lam ^ 2) lam := by
          have := ((hasDerivAt_inv hlam_pos.ne').const_mul q.1).neg
          convert this using 1
          · funext t; simp [div_eq_mul_inv]
          · ring
        exact h1.prodMk (hasDerivAt_const lam (-q.2))
      have hcd3 : ContDiffAt ℝ 3 (Gcut ϱ d) u := (contDiffAt_Gcut ϱ d hu_ne).of_le (by simp)
      have hit2_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 (Gcut ϱ d)) u :=
        (hcd3.iteratedFDeriv_right (by norm_num : ((1 : ℕ) : WithTop ℕ∞) + 2 ≤ 3)).differentiableAt (by simp)
      let ev2 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ ![v₁, v₂]
      have hev2_norm : ‖ev2‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B => by
        change |B ![v₁, v₂]| ≤ 1 * ‖B‖
        rw [one_mul, ← Real.norm_eq_abs]
        calc ‖B ![v₁, v₂]‖ ≤ ‖B‖ * ∏ i : Fin 2, ‖![v₁, v₂] i‖ := B.le_opNorm _
          _ = ‖B‖ * (‖v₁‖ * ‖v₂‖) := by simp [Fin.prod_univ_two]
          _ ≤ ‖B‖ * (1 * 1) := mul_le_mul_of_nonneg_left
              (mul_le_mul hv₁ hv₂ (norm_nonneg _) zero_le_one) (norm_nonneg _)
          _ = ‖B‖ := by ring
      have hfun_eq : (fun t => fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-(q.1 / t), -q.2) v₁ v₂) =
          fun t => ev2 (iteratedFDeriv ℝ 2 (Gcut ϱ d) (-(q.1 / t), -q.2)) := by
        funext t
        change fderiv ℝ (fderiv ℝ (Gcut ϱ d)) _ v₁ v₂ = iteratedFDeriv ℝ 2 (Gcut ϱ d) _ ![v₁, v₂]
        rw [iteratedFDeriv_two_apply]; rfl
      have hH_der : HasDerivAt (fun t => fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-(q.1 / t), -q.2) v₁ v₂)
          (ev2 (fderiv ℝ (iteratedFDeriv ℝ 2 (Gcut ϱ d)) u (q.1 / lam ^ 2, 0))) lam := by
        rw [hfun_eq]
        exact ev2.hasFDerivAt.comp_hasDerivAt lam (hit2_diff.hasFDerivAt.comp_hasDerivAt lam hpath)
      have htot := (hasDerivAt_inv hlam_pos.ne').mul hH_der
      refine ⟨_, htot, ?_⟩
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      have hmax_pos : 0 < max (|q.1| / lam_hi) r₀ := lt_of_lt_of_le hr₀ (le_max_right _ _)
      have hinv_u3 : ‖u‖⁻¹ ^ 3 ≤ (max (|q.1| / lam_hi) r₀)⁻¹ ^ 3 :=
        pow_le_pow_left₀ (by positivity) (inv_anti₀ hmax_pos hu_norm_ge) 3
      have hH2_bd : |fderiv ℝ (fderiv ℝ (Gcut ϱ d)) u v₁ v₂| ≤ K₂ / ‖u‖ ^ 3 := by
        have heq_it : fderiv ℝ (fderiv ℝ (Gcut ϱ d)) u v₁ v₂ = iteratedFDeriv ℝ 2 (Gcut ϱ d) u ![v₁, v₂] := by
          rw [iteratedFDeriv_two_apply]; rfl
        rw [heq_it, ← Real.norm_eq_abs]
        calc ‖iteratedFDeriv ℝ 2 (Gcut ϱ d) u ![v₁, v₂]‖
            = ‖ev2 (iteratedFDeriv ℝ 2 (Gcut ϱ d) u)‖ := rfl
          _ ≤ ‖ev2‖ * ‖iteratedFDeriv ℝ 2 (Gcut ϱ d) u‖ := ev2.le_opNorm _
          _ ≤ 1 * (K₂ / ‖u‖ ^ 3) := mul_le_mul hev2_norm (hK₂ hd_pos u hu_ne) (norm_nonneg _) zero_le_one
          _ = K₂ / ‖u‖ ^ 3 := one_mul _
      have hH3_bd : |ev2 (fderiv ℝ (iteratedFDeriv ℝ 2 (Gcut ϱ d)) u (q.1 / lam ^ 2, 0))| ≤
          K₃ / lam / ‖u‖ ^ 3 := by
        rw [← Real.norm_eq_abs]
        have hvec_norm : ‖((q.1 / lam ^ 2), (0 : ℝ))‖ ≤ ‖u‖ / lam := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero, max_eq_left (abs_nonneg _),
            abs_div, abs_of_pos (sq_pos_of_pos hlam_pos)]
          have h1 : |q.1| / lam ≤ ‖u‖ := by
            show |q.1| / lam ≤ max |-(q.1 / lam)| |-q.2|
            rw [abs_neg, abs_div, abs_of_pos hlam_pos]
            exact le_max_left _ _
          calc |q.1| / lam ^ 2 = (|q.1| / lam) / lam := by field_simp [hlam_pos.ne']
            _ ≤ ‖u‖ / lam := div_le_div_of_nonneg_right h1 hlam_pos.le
        have hfd3_le : ‖fderiv ℝ (iteratedFDeriv ℝ 2 (Gcut ϱ d)) u‖ ≤ K₃ / ‖u‖ ^ 4 := by
          rw [norm_fderiv_iteratedFDeriv]
          exact hK₃ hd_pos u hu_ne
        calc ‖ev2 (fderiv ℝ (iteratedFDeriv ℝ 2 (Gcut ϱ d)) u (q.1 / lam ^ 2, 0))‖
            ≤ ‖ev2‖ * ‖fderiv ℝ (iteratedFDeriv ℝ 2 (Gcut ϱ d)) u (q.1 / lam ^ 2, 0)‖ := ev2.le_opNorm _
          _ ≤ 1 * (‖fderiv ℝ (iteratedFDeriv ℝ 2 (Gcut ϱ d)) u‖ * ‖((q.1 / lam ^ 2), (0 : ℝ))‖) :=
              mul_le_mul hev2_norm ((fderiv ℝ (iteratedFDeriv ℝ 2 (Gcut ϱ d)) u).le_opNorm _) (norm_nonneg _) zero_le_one
          _ ≤ (K₃ / ‖u‖ ^ 4) * (‖u‖ / lam) := by
              rw [one_mul]; exact mul_le_mul hfd3_le hvec_norm (norm_nonneg _) (by positivity)
          _ = K₃ / lam / ‖u‖ ^ 3 := by field_simp [hlam_pos.ne', hu_pos.ne']
      have hlam_sq : lam_lo ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hlo.le hlam.1 2
      have ht1 : |-(lam ^ 2)⁻¹ * fderiv ℝ (fderiv ℝ (Gcut ϱ d)) u v₁ v₂| ≤ (K₂ / lam_lo ^ 2) * ‖u‖⁻¹ ^ 3 := by
        rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hlam_pos))]
        calc (lam ^ 2)⁻¹ * |fderiv ℝ (fderiv ℝ (Gcut ϱ d)) u v₁ v₂|
            ≤ (lam_lo ^ 2)⁻¹ * (K₂ / ‖u‖ ^ 3) :=
              mul_le_mul (inv_anti₀ (sq_pos_of_pos hlo) hlam_sq) hH2_bd (abs_nonneg _) (by positivity)
          _ = (K₂ / lam_lo ^ 2) * ‖u‖⁻¹ ^ 3 := by rw [inv_pow]; ring
      have ht2 : |lam⁻¹ * ev2 (fderiv ℝ (iteratedFDeriv ℝ 2 (Gcut ϱ d)) u (q.1 / lam ^ 2, 0))| ≤
          (K₃ / lam_lo ^ 2) * ‖u‖⁻¹ ^ 3 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hlam_pos)]
        calc lam⁻¹ * |ev2 (fderiv ℝ (iteratedFDeriv ℝ 2 (Gcut ϱ d)) u (q.1 / lam ^ 2, 0))|
            ≤ lam⁻¹ * (K₃ / lam / ‖u‖ ^ 3) := mul_le_mul_of_nonneg_left hH3_bd (by positivity)
          _ = (K₃ / lam ^ 2) * ‖u‖⁻¹ ^ 3 := by rw [inv_pow]; field_simp [hlam_pos.ne', hu_pos.ne']
          _ ≤ (K₃ / lam_lo ^ 2) * ‖u‖⁻¹ ^ 3 :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hK₃_nn (sq_pos_of_pos hlo) hlam_sq) (by positivity)
      have htri : |-(lam ^ 2)⁻¹ * fderiv ℝ (fderiv ℝ (Gcut ϱ d)) u v₁ v₂ +
          lam⁻¹ * ev2 (fderiv ℝ (iteratedFDeriv ℝ 2 (Gcut ϱ d)) u (q.1 / lam ^ 2, 0))| ≤
          M_kern * ‖u‖⁻¹ ^ 3 := by
        refine (abs_add_le _ _).trans ?_
        have : (K₂ / lam_lo ^ 2) * ‖u‖⁻¹ ^ 3 + (K₃ / lam_lo ^ 2) * ‖u‖⁻¹ ^ 3 = M_kern * ‖u‖⁻¹ ^ 3 := by
          dsimp only [M_kern]; ring
        linarith [ht1, ht2]
      exact htri.trans (mul_le_mul_of_nonneg_left hinv_u3 hM_kern_nn)
    choose dφ hdφ_der hdφ_bd using hder
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φk) (f' := fun lam => if h : lam ∈ Icc lam_lo lam_hi then dφ lam h else 0)
      (s := Icc lam_lo lam_hi)
      (fun lam hlam => by
        rw [dite_eq_left_of_eq_true (eq_true hlam)]
        exact (hdφ_der lam hlam).hasDerivWithinAt)
      (fun lam hlam => by
        rw [dite_eq_left_of_eq_true (eq_true hlam), Real.norm_eq_abs]
        exact hdφ_bd lam hlam)
      (convex_Icc lam_lo lam_hi) hlam₂ hlam₁
    simpa only [φk, Real.norm_eq_abs] using hmvt
  -- Entrywise bound on `|hessI2 ... lam₁ v₁ v₂ - hessI2 ... lam₂ v₁ v₂|`
  have hentry : ∀ (v₁ v₂ : ℝ × ℝ), ‖v₁‖ ≤ 1 → ‖v₂‖ ≤ 1 →
      |hessI2 ϱ d r₀ (fun w => h (lam₁ * w.1, w.2)) v₁ v₂ -
       hessI2 ϱ d r₀ (fun w => h (lam₂ * w.1, w.2)) v₁ v₂| ≤
        (2 * R * M_kern * I_1d) * |lam₁ - lam₂| := by
    intro v₁ v₂ hv₁ hv₂
    rw [hhess_eval lam₁ hlam₁ v₁ v₂ hv₁ hv₂, hhess_eval lam₂ hlam₂ v₁ v₂ hv₁ hv₂]
    rw [← integral_sub (hint_B_lam lam₁ hlam₁ v₁ v₂ hv₁ hv₂) (hint_B_lam lam₂ hlam₂ v₁ v₂ hv₁ hv₂)]
    have hdom_diff : IntegrableOn (fun q : ℝ × ℝ =>
        (M_kern * |lam₁ - lam₂|) * (max (|q.1| / lam_hi) r₀)⁻¹ ^ 3) Bstrip volume := by
      rw [show Bstrip = univ ×ˢ Icc (-R) R from rfl, IntegrableOn, Measure.volume_eq_prod,
        ← Measure.prod_restrict, Measure.restrict_univ]
      have hprod : Integrable (fun q : ℝ × ℝ =>
          ((M_kern * |lam₁ - lam₂|) * (max (|q.1| / lam_hi) r₀)⁻¹ ^ 3) * (1 : ℝ))
          (volume.prod (volume.restrict (Icc (-R) R))) :=
        (h1d_int.const_mul (M_kern * |lam₁ - lam₂|)).mul_prod (integrableOn_const isCompact_Icc.measure_lt_top.ne)
      simpa using hprod
    refine (abs_integral_le_integral_abs).trans ?_
    have hmono := setIntegral_mono_on ((hint_B_lam lam₁ hlam₁ v₁ v₂ hv₁ hv₂).sub
        (hint_B_lam lam₂ hlam₂ v₁ v₂ hv₁ hv₂)).abs
      hdom_diff hBstrip_meas fun q _ => by
      change |h q * (lam₁⁻¹ * (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-(q.1 / lam₁), -q.2) v₁ v₂)) -
          h q * (lam₂⁻¹ * (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-(q.1 / lam₂), -q.2) v₁ v₂))| ≤ _
      have hfac : h q * (lam₁⁻¹ * (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-(q.1 / lam₁), -q.2) v₁ v₂)) -
          h q * (lam₂⁻¹ * (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-(q.1 / lam₂), -q.2) v₁ v₂)) =
          h q * (lam₁⁻¹ * (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-(q.1 / lam₁), -q.2) v₁ v₂) -
                 lam₂⁻¹ * (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-(q.1 / lam₂), -q.2) v₁ v₂)) := by ring
      rw [hfac, abs_mul]
      by_cases hq : |q.2| ≤ r₀
      · rw [hh_supp q (Or.inl hq), abs_zero, zero_mul]; positivity
      · push Not at hq
        calc |h q| * |lam₁⁻¹ * (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-(q.1 / lam₁), -q.2) v₁ v₂) -
              lam₂⁻¹ * (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (-(q.1 / lam₂), -q.2) v₁ v₂)|
            ≤ 1 * (M_kern * (max (|q.1| / lam_hi) r₀)⁻¹ ^ 3 * |lam₁ - lam₂|) :=
              mul_le_mul (hh_bd q) (hkern_lip v₁ v₂ hv₁ hv₂ q hq.le) (abs_nonneg _) zero_le_one
          _ = (M_kern * |lam₁ - lam₂|) * (max (|q.1| / lam_hi) r₀)⁻¹ ^ 3 := by ring
    refine hmono.trans_eq ?_
    rw [show Bstrip = univ ×ˢ Icc (-R) R from rfl, Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_univ]
    have hprod_eq : (fun q : ℝ × ℝ => (M_kern * |lam₁ - lam₂|) * (max (|q.1| / lam_hi) r₀)⁻¹ ^ 3) =
        fun q => ((M_kern * |lam₁ - lam₂|) * (max (|q.1| / lam_hi) r₀)⁻¹ ^ 3) * (1 : ℝ) := by
      funext q; ring
    rw [hprod_eq, integral_prod_mul (f := fun x => (M_kern * |lam₁ - lam₂|) * (max (|x| / lam_hi) r₀)⁻¹ ^ 3)
      (g := fun _ => (1 : ℝ)), integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    dsimp only [I_1d]; ring
  -- Combine the 4 matrix entries into `frob`!
  have he1 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  have he2 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  let B_e : ℝ := (2 * R * M_kern * I_1d) * |lam₁ - lam₂|
  have hB_e_nn : 0 ≤ B_e := by dsimp only [B_e]; have : 0 < R := hr₀.trans hR; positivity
  have h00 : |(skewMatOfBilin (hessI2 ϱ d r₀ (fun w => h (lam₁ * w.1, w.2))) -
      skewMatOfBilin (hessI2 ϱ d r₀ (fun w => h (lam₂ * w.1, w.2)))) 0 0| ≤ B_e := by
    simp only [Matrix.sub_apply, skewMatOfBilin, Matrix.of_apply, Matrix.cons_val_zero, neg_sub_neg]
    rw [abs_sub_comm]; exact hentry (1, 0) (0, 1) he1 he2
  have h01 : |(skewMatOfBilin (hessI2 ϱ d r₀ (fun w => h (lam₁ * w.1, w.2))) -
      skewMatOfBilin (hessI2 ϱ d r₀ (fun w => h (lam₂ * w.1, w.2)))) 0 1| ≤ B_e := by
    simp only [Matrix.sub_apply, skewMatOfBilin, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, neg_sub_neg]
    rw [abs_sub_comm]; exact hentry (0, 1) (0, 1) he2 he2
  have h10 : |(skewMatOfBilin (hessI2 ϱ d r₀ (fun w => h (lam₁ * w.1, w.2))) -
      skewMatOfBilin (hessI2 ϱ d r₀ (fun w => h (lam₂ * w.1, w.2)))) 1 0| ≤ B_e := by
    simp only [Matrix.sub_apply, skewMatOfBilin, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact hentry (1, 0) (1, 0) he1 he1
  have h11 : |(skewMatOfBilin (hessI2 ϱ d r₀ (fun w => h (lam₁ * w.1, w.2))) -
      skewMatOfBilin (hessI2 ϱ d r₀ (fun w => h (lam₂ * w.1, w.2)))) 1 1| ≤ B_e := by
    simp only [Matrix.sub_apply, skewMatOfBilin, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact hentry (0, 1) (1, 0) he2 he1
  let Mdiff := skewMatOfBilin (hessI2 ϱ d r₀ (fun w => h (lam₁ * w.1, w.2))) -
      skewMatOfBilin (hessI2 ϱ d r₀ (fun w => h (lam₂ * w.1, w.2)))
  have hsq : Mdiff 0 0 ^ 2 + Mdiff 0 1 ^ 2 + Mdiff 1 0 ^ 2 + Mdiff 1 1 ^ 2 ≤ (2 * B_e) ^ 2 := by
    have s00 : Mdiff 0 0 ^ 2 ≤ B_e ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h00 2
    have s01 : Mdiff 0 1 ^ 2 ≤ B_e ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h01 2
    have s10 : Mdiff 1 0 ^ 2 ≤ B_e ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h10 2
    have s11 : Mdiff 1 1 ^ 2 ≤ B_e ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h11 2
    nlinarith
  calc frob Mdiff = √(Mdiff 0 0 ^ 2 + Mdiff 0 1 ^ 2 + Mdiff 1 0 ^ 2 + Mdiff 1 1 ^ 2) := rfl
    _ ≤ √((2 * B_e) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 2 * B_e := Real.sqrt_sq (by positivity)
    _ = C_sc * |lam₁ - lam₂| := by dsimp only [C_sc, B_e]; ring

end SQG.FinishAux
