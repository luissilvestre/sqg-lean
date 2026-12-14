/-
Fourier cosine transform of `Gcut ϱ d` and the flat operator `dxT` on trigonometric modes,
for `Sqg/Strip/Wave.lean` (`Z1_eigen` and Lemma 8.1 `series`).
-/
import Sqg.Strip.Wave.Kernel

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.WaveCosine

/-! ### Gaussian cosine and sine-moment integrals -/

/-- `∫ u, cos(λ u) e^{-s u²} du = √(π / s) e^{-λ² / (4s)}` for `s > 0`. -/
lemma integral_cos_mul_exp_neg_mul_sq {s lam : ℝ} (hs : 0 < s) :
    ∫ u : ℝ, cos (lam * u) * exp (-s * u ^ 2) = √(π / s) * exp (-lam ^ 2 / (4 * s)) := by
  have hb : 0 < ((s : ℂ)).re := by simpa using hs
  have hF := fourierIntegral_gaussian hb (lam : ℂ)
  have hint : Integrable (fun u : ℝ => Complex.exp (Complex.I * (lam : ℂ) * (u : ℂ)) *
      Complex.exp (-(s : ℂ) * (u : ℂ) ^ 2)) := by
    have h := integrable_cexp_quadratic hb (Complex.I * (lam : ℂ)) 0
    refine h.congr (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [← Complex.exp_add]
    congr 1; ring
  have hre := Complex.reCLM.integral_comp_comm hint
  rw [hF] at hre
  have hL : (fun u : ℝ => Complex.reCLM
      (Complex.exp (Complex.I * (lam : ℂ) * (u : ℂ)) * Complex.exp (-(s : ℂ) * (u : ℂ) ^ 2))) =
      fun u : ℝ => cos (lam * u) * exp (-s * u ^ 2) := by
    funext u
    have h1 : Complex.I * (lam : ℂ) * (u : ℂ) = ((lam * u : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : -(s : ℂ) * (u : ℂ) ^ 2 = ((-s * u ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero]
  have hR : Complex.reCLM
      (((π : ℂ) / (s : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp (-(lam : ℂ) ^ 2 / (4 * (s : ℂ)))) =
      √(π / s) * exp (-lam ^ 2 / (4 * s)) := by
    have hdiv : ((π : ℂ) / (s : ℂ)) = ((π / s : ℝ) : ℂ) := by push_cast; rfl
    have hpow : ((π / s : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((√(π / s) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      push_cast; rfl
    have hexp : Complex.exp (-(lam : ℂ) ^ 2 / (4 * (s : ℂ))) =
        ((exp (-lam ^ 2 / (4 * s)) : ℝ) : ℂ) := by
      rw [show -(lam : ℂ) ^ 2 / (4 * (s : ℂ)) = ((-lam ^ 2 / (4 * s) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
    rw [hdiv, hpow, hexp, ← Complex.ofReal_mul]
    simp only [Complex.reCLM_apply, Complex.ofReal_re]
  rw [hL, hR] at hre
  exact hre

/-- `|u| e^{-s u²}` is integrable on `ℝ` for `s > 0`, with integral `1 / s`. -/
lemma integrable_abs_mul_exp_neg_mul_sq {s : ℝ} (hs : 0 < s) :
    Integrable (fun u : ℝ => |u| * exp (-s * u ^ 2)) := by
  have h0 : Integrable (fun u : ℝ => exp (-(s / 2) * u ^ 2)) :=
    integrable_exp_neg_mul_sq (by linarith)
  have hC : ∀ u : ℝ, |u| * exp (-s * u ^ 2) ≤ (1 + (2 / s)) * exp (-(s / 2) * u ^ 2) := by
    intro u
    have h1 : |u| ≤ exp ((s / 2) * u ^ 2) * (1 + 2 / s) := by
      have hexp : 1 + (s / 2) * u ^ 2 ≤ exp ((s / 2) * u ^ 2) := by
        linarith [add_one_le_exp ((s / 2) * u ^ 2)]
      by_cases hu : |u| ≤ 1
      · have hpos : 1 ≤ exp ((s / 2) * u ^ 2) := one_le_exp (by positivity)
        have h2 : 0 ≤ 2 / s := by positivity
        nlinarith
      · push Not at hu
        have hsq : |u| ≤ u ^ 2 := by
          have := mul_le_mul_of_nonneg_left hu.le (abs_nonneg u)
          rwa [mul_one, ← sq, sq_abs] at this
        have h2 : (2 / s) * ((s / 2) * u ^ 2) = u ^ 2 := by field_simp
        have h3 : (1 + 2 / s) * (1 + (s / 2) * u ^ 2) ≥ u ^ 2 := by
          nlinarith [show 0 ≤ (s / 2) * u ^ 2 by positivity, show 0 ≤ 2 / s by positivity]
        have h4 : (1 + 2 / s) * (1 + (s / 2) * u ^ 2) ≤ (1 + 2 / s) * exp ((s / 2) * u ^ 2) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
        linarith
    have hmul : exp (-s * u ^ 2) = exp (-(s / 2) * u ^ 2) * exp (-((s / 2) * u ^ 2)) := by
      rw [← exp_add]; congr 1; ring
    rw [hmul]
    calc |u| * (exp (-(s / 2) * u ^ 2) * exp (-((s / 2) * u ^ 2)))
        ≤ (exp ((s / 2) * u ^ 2) * (1 + 2 / s)) *
            (exp (-(s / 2) * u ^ 2) * exp (-((s / 2) * u ^ 2))) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (1 + 2 / s) * exp (-(s / 2) * u ^ 2) *
            (exp ((s / 2) * u ^ 2) * exp (-((s / 2) * u ^ 2))) := by ring
      _ = (1 + 2 / s) * exp (-(s / 2) * u ^ 2) := by
          rw [← exp_add, add_neg_cancel, exp_zero, mul_one]
  refine (h0.const_mul (1 + 2 / s)).mono' (by fun_prop) (Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (exp_pos _).le)]
  exact hC u

/-- `∫ u, |u| e^{-s u²} du = 1 / s` for `s > 0`. -/
lemma integral_abs_mul_exp_neg_mul_sq {s : ℝ} (hs : 0 < s) :
    ∫ u : ℝ, |u| * exp (-s * u ^ 2) = 1 / s := by
  have hint := integrable_abs_mul_exp_neg_mul_sq hs
  have heven : ∀ u : ℝ, |-u| * exp (-s * (-u) ^ 2) = |u| * exp (-s * u ^ 2) := fun u => by
    rw [abs_neg, neg_sq]
  have hsplit : ∫ u : ℝ, |u| * exp (-s * u ^ 2) =
      2 * ∫ u in Ioi (0 : ℝ), u * exp (-s * u ^ 2) := by
    have h1 : (∫ u in Iic (0 : ℝ), |u| * exp (-s * u ^ 2)) +
        (∫ u in Ioi (0 : ℝ), |u| * exp (-s * u ^ 2)) = ∫ u : ℝ, |u| * exp (-s * u ^ 2) := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn, Iic_union_Ioi, setIntegral_univ]
    have hIic : ∫ u in Iic (0 : ℝ), |u| * exp (-s * u ^ 2) =
        ∫ u in Ioi (0 : ℝ), u * exp (-s * u ^ 2) := by
      have hneg := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := fun u => |u| * exp (-s * u ^ 2))
      rw [neg_zero] at hneg
      rw [← hneg]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      rw [heven, abs_of_pos (mem_Ioi.mp hu)]
    have hIoi : ∫ u in Ioi (0 : ℝ), |u| * exp (-s * u ^ 2) =
        ∫ u in Ioi (0 : ℝ), u * exp (-s * u ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [abs_of_pos (mem_Ioi.mp hu)]
    linarith
  rw [hsplit]
  have hpos : ∫ u in Ioi (0 : ℝ), u * exp (-s * u ^ 2) = 1 / (2 * s) := by
    have hderiv : ∀ u ∈ Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ => -(2 * s)⁻¹ * exp (-s * x ^ 2)) (u * exp (-s * u ^ 2)) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ => -s * x ^ 2) (-s * (2 * u)) u := by
        simpa [pow_one] using (hasDerivAt_pow 2 u).const_mul (-s)
      have h2 := (h1.exp).const_mul (-(2 * s)⁻¹)
      convert h2 using 1
      field_simp
    have hlim : Tendsto (fun x : ℝ => -(2 * s)⁻¹ * exp (-s * x ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => -s * x ^ 2) atTop atBot := by
        have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
          tendsto_pow_atTop (by norm_num : 2 ≠ 0)
        exact Tendsto.const_mul_atTop_of_neg (by linarith) hsq
      simpa using (tendsto_exp_atBot.comp h1).const_mul (-(2 * s)⁻¹)
    have hint_oi : IntegrableOn (fun u : ℝ => u * exp (-s * u ^ 2)) (Ioi (0 : ℝ)) := by
      refine hint.integrableOn.congr_fun (fun u hu => ?_) measurableSet_Ioi
      dsimp only; rw [abs_of_pos (mem_Ioi.mp hu)]
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_oi hlim
    rw [sq, mul_zero, mul_zero, exp_zero, mul_one] at hftc
    rw [hftc]; field_simp; ring
  rw [hpos]; ring

/-- `∫ u, sin(λ u) u e^{-s u²} du = (λ / (2s)) √(π / s) e^{-λ² / (4s)}` for `s > 0`. -/
lemma integral_sin_mul_id_mul_exp_neg_mul_sq {s lam : ℝ} (hs : 0 < s) :
    ∫ u : ℝ, sin (lam * u) * u * exp (-s * u ^ 2) =
      (lam / (2 * s)) * √(π / s) * exp (-lam ^ 2 / (4 * s)) := by
  let u_fn : ℝ → ℝ := fun x => sin (lam * x)
  let u' : ℝ → ℝ := fun x => lam * cos (lam * x)
  let v_fn : ℝ → ℝ := fun x => -(2 * s)⁻¹ * exp (-s * x ^ 2)
  let v' : ℝ → ℝ := fun x => x * exp (-s * x ^ 2)
  have hu : ∀ x, HasDerivAt u_fn (u' x) x := fun x => by
    have h := (hasDerivAt_id x).const_mul lam
    simpa [u_fn, u', mul_comm] using h.sin
  have hv : ∀ x, HasDerivAt v_fn (v' x) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => -s * t ^ 2) (-s * (2 * x)) x := by
      simpa [pow_one] using (hasDerivAt_pow 2 x).const_mul (-s)
    convert (h1.exp).const_mul (-(2 * s)⁻¹) using 1
    simp only [v']; field_simp
  have huv' : Integrable (u_fn * v') := by
    refine (integrable_abs_mul_exp_neg_mul_sq hs).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, u_fn, v', Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    calc |sin (lam * x)| * (|x| * exp (-s * x ^ 2))
        ≤ 1 * (|x| * exp (-s * x ^ 2)) := by
          gcongr; exact abs_sin_le_one _
      _ = |x| * exp (-s * x ^ 2) := one_mul _
  have hu'v : Integrable (u' * v_fn) := by
    refine ((integrable_exp_neg_mul_sq hs).const_mul (|lam| * (2 * s)⁻¹)).mono'
      (by fun_prop) (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, u', v_fn, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (exp_pos _), abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * s))]
    calc |lam| * |cos (lam * x)| * ((2 * s)⁻¹ * exp (-s * x ^ 2))
        ≤ |lam| * 1 * ((2 * s)⁻¹ * exp (-s * x ^ 2)) := by
          gcongr; exact abs_cos_le_one _
      _ = |lam| * (2 * s)⁻¹ * exp (-s * x ^ 2) := by ring
  have huv : Integrable (u_fn * v_fn) := by
    refine ((integrable_exp_neg_mul_sq hs).const_mul (2 * s)⁻¹).mono'
      (by fun_prop) (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, u_fn, v_fn, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (exp_pos _), abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * s))]
    calc |sin (lam * x)| * ((2 * s)⁻¹ * exp (-s * x ^ 2))
        ≤ 1 * ((2 * s)⁻¹ * exp (-s * x ^ 2)) := by
          gcongr; exact abs_sin_le_one _
      _ = (2 * s)⁻¹ * exp (-s * x ^ 2) := by ring
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => hu x) (fun x _ => hv x) huv' hu'v huv
  have hL : ∫ x : ℝ, sin (lam * x) * x * exp (-s * x ^ 2) = ∫ x : ℝ, u_fn x * v' x := by
    congr 1; funext x; simp only [u_fn, v']; ring
  have hR : -∫ x : ℝ, u' x * v_fn x = (lam / (2 * s)) * ∫ x : ℝ, cos (lam * x) * exp (-s * x ^ 2) := by
    have hfn : (fun x => u' x * v_fn x) =
        (fun x => -(lam / (2 * s)) * (cos (lam * x) * exp (-s * x ^ 2))) := by
      funext x; simp only [u', v_fn]; ring
    rw [hfn, integral_const_mul]; ring
  rw [hL, hibp, hR, integral_cos_mul_exp_neg_mul_sq hs]
  ring

/-! ### Exact cosine transform formula for `gker` -/

/-- `(2π λ)⁻¹ ∫_ℝ sin(λ u) u / (u² + v²)^{3/2} du = gker λ v` for `λ > 0`, `v ≠ 0`. -/
theorem integral_sin_mul_id_div_rpow_three_halves {lam v : ℝ} (hlam : 0 < lam) (hv : v ≠ 0) :
    (2 * π * lam)⁻¹ * ∫ u : ℝ, sin (lam * u) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ) = gker lam v := by
  have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  have hΓ : Real.Gamma (3 / 2 : ℝ) = √π / 2 := by
    have h1 := Real.Gamma_add_one (show (1 / 2 : ℝ) ≠ 0 by norm_num)
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, Real.Gamma_one_half_eq] at h1
    linarith
  -- Subordination: `(u² + v²)^{-3/2} = (2/√π) ∫_0^∞ s^{1/2} exp(-s(u² + v²)) ds`
  have hsub : ∀ u : ℝ, (u ^ 2 + v ^ 2) ^ (-(3 / 2 : ℝ)) =
      (2 / √π) * ∫ s in Ioi (0 : ℝ), s ^ (1 / 2 : ℝ) * exp (-s * u ^ 2) * exp (-s * v ^ 2) := by
    intro u
    have ha : 0 < u ^ 2 + v ^ 2 := by positivity
    have hG := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3 / 2) (r := u ^ 2 + v ^ 2)
      (by norm_num) ha
    rw [hΓ, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at hG
    have hfn : (fun s : ℝ => s ^ (1 / 2 : ℝ) * exp (-s * u ^ 2) * exp (-s * v ^ 2)) =
        (fun s : ℝ => s ^ (1 / 2 : ℝ) * exp (-((u ^ 2 + v ^ 2) * s))) := by
      funext s; rw [mul_assoc, ← exp_add]; congr 2; ring
    rw [hfn, hG, rpow_neg ha.le]
    have hsp : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
    have hinv : (1 / (u ^ 2 + v ^ 2)) ^ (3 / 2 : ℝ) = ((u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ))⁻¹ := by
      rw [one_div, inv_rpow ha.le]
    rw [hinv]
    field_simp
  -- Joint integrability of `F(u, s) = sin(λ u) u s^{1/2} e^{-s u²} e^{-s v²}` on `ℝ × (0, ∞)`
  set ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun u s =>
    sin (lam * u) * u * (s ^ (1 / 2 : ℝ) * exp (-s * u ^ 2) * exp (-s * v ^ 2))
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (volume.prod ν) := by
    have hm : Measurable (Function.uncurry F) := by
      unfold Function.uncurry F; fun_prop
    exact hm.aestronglyMeasurable
  have hF_int : Integrable (Function.uncurry F) (volume.prod ν) := by
    rw [integrable_prod_iff' hF_meas]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := mem_Ioi.mp hs
      dsimp only [Function.uncurry, F]
      refine ((integrable_abs_mul_exp_neg_mul_sq hs0).const_mul
        (s ^ (1 / 2 : ℝ) * exp (-s * v ^ 2))).mono' (by fun_prop) (Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (rpow_nonneg hs0.le _), abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]
      have h1 : |sin (lam * u)| * |u| ≤ 1 * |u| :=
        mul_le_mul_of_nonneg_right (abs_sin_le_one _) (abs_nonneg _)
      have h2 : 0 ≤ s ^ (1 / 2 : ℝ) * exp (-s * u ^ 2) * exp (-s * v ^ 2) := by positivity
      have := mul_le_mul_of_nonneg_right h1 h2
      linarith
    · have hdom : Integrable (fun s : ℝ => s ^ ((1 / 2 : ℝ) - 1) * exp (-(v ^ 2 * s))) ν := by
        by_contra hnot
        have h1 := integral_undef hnot
        have h2 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := v ^ 2)
          (by norm_num) hv2
        change ∫ s in Ioi (0 : ℝ), s ^ ((1 / 2 : ℝ) - 1) * exp (-(v ^ 2 * s)) = 0 at h1
        rw [h2] at h1
        have hpos : 0 < (1 / v ^ 2) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
          have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
          positivity
        linarith
      have hFn_sm : StronglyMeasurable (fun p : ℝ × ℝ => ‖Function.uncurry F p‖) :=
        Measurable.stronglyMeasurable (by unfold Function.uncurry F; fun_prop)
      refine hdom.mono' (hFn_sm.integral_prod_left'.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := mem_Ioi.mp hs
      dsimp only [Function.uncurry, F]
      have hnn : 0 ≤ ∫ u : ℝ, ‖sin (lam * u) * u *
          (s ^ (1 / 2 : ℝ) * exp (-s * u ^ 2) * exp (-s * v ^ 2))‖ :=
        integral_nonneg fun _ => norm_nonneg _
      rw [Real.norm_of_nonneg hnn]
      have hle : ∫ u : ℝ, ‖sin (lam * u) * u *
            (s ^ (1 / 2 : ℝ) * exp (-s * u ^ 2) * exp (-s * v ^ 2))‖ ≤
          ∫ u : ℝ, (s ^ (1 / 2 : ℝ) * exp (-s * v ^ 2)) * (|u| * exp (-s * u ^ 2)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          ((integrable_abs_mul_exp_neg_mul_sq hs0).const_mul _) (Eventually.of_forall fun u => ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (rpow_nonneg hs0.le _), abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]
        have h1 : |sin (lam * u)| * |u| ≤ 1 * |u| :=
          mul_le_mul_of_nonneg_right (abs_sin_le_one _) (abs_nonneg _)
        have h2 : 0 ≤ s ^ (1 / 2 : ℝ) * exp (-s * u ^ 2) * exp (-s * v ^ 2) := by positivity
        have := mul_le_mul_of_nonneg_right h1 h2
        linarith
      rw [integral_const_mul, integral_abs_mul_exp_neg_mul_sq hs0] at hle
      refine hle.trans (le_of_eq ?_)
      have hpow : s ^ (1 / 2 : ℝ) * (1 / s) = s ^ ((1 / 2 : ℝ) - 1) := by
        rw [show (1 : ℝ) / s = s ^ (-1 : ℝ) by rw [rpow_neg_one, one_div], ← rpow_add hs0]
        rfl
      have hexp : exp (-s * v ^ 2) = exp (-(v ^ 2 * s)) := by congr 1; ring
      rw [hexp, mul_right_comm, hpow]
  -- Swap integrals via Fubini
  have hL : ∫ u : ℝ, sin (lam * u) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ) =
      (2 / √π) * ∫ u : ℝ, (∫ s, F u s ∂ν) := by
    rw [← integral_const_mul]
    congr 1; funext u
    have h1 : sin (lam * u) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ) =
        sin (lam * u) * u * (u ^ 2 + v ^ 2) ^ (-(3 / 2 : ℝ)) := by
      rw [rpow_neg (by positivity), div_eq_mul_inv]
    rw [h1, hsub u, ← mul_assoc, mul_comm (sin (lam * u) * u) (2 / √π), mul_assoc,
      ← integral_const_mul]
  rw [hL, integral_integral_swap hF_int]
  -- Evaluate the inner Gaussian integral for each `s > 0`
  have hinner : ∫ s, (∫ u : ℝ, F u s) ∂ν =
      (lam * √π / 2) * ∫ s in Ioi (0 : ℝ), exp (-s * v ^ 2 - lam ^ 2 / (4 * s)) / s := by
    change ∫ s in Ioi (0 : ℝ), (∫ u : ℝ, F u s) = _
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hfn : (fun u : ℝ => F u s) =
        (fun u : ℝ => (s ^ (1 / 2 : ℝ) * exp (-s * v ^ 2)) * (sin (lam * u) * u * exp (-s * u ^ 2))) := by
      funext u; simp only [F]; ring
    rw [hfn, integral_const_mul, integral_sin_mul_id_mul_exp_neg_mul_sq hs0]
    have hsq : √(π / s) = √π / s ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_div pi_pos.le, Real.sqrt_eq_rpow s]
    rw [hsq, show exp (-s * v ^ 2 - lam ^ 2 / (4 * s)) =
        exp (-s * v ^ 2) * exp (-lam ^ 2 / (4 * s)) by rw [← exp_add]; congr 1; ring]
    have hsp : s ^ (1 / 2 : ℝ) ≠ 0 := (rpow_pos_of_pos hs0 _).ne'
    field_simp
  rw [hinner]
  -- Change variables `t = lam² / (4s)` on `Ioi 0`
  have hcov : ∫ s in Ioi (0 : ℝ), exp (-s * v ^ 2 - lam ^ 2 / (4 * s)) / s =
      ∫ t in Ioi (0 : ℝ), exp (-t - lam ^ 2 * v ^ 2 / (4 * t)) / t := by
    -- Step 1: `s = x⁻¹` via `integral_comp_rpow_Ioi (p := -1)`
    have h1 := integral_comp_rpow_Ioi (fun s : ℝ => exp (-s * v ^ 2 - lam ^ 2 / (4 * s)) / s)
      (p := -1) (by norm_num)
    have h1' : ∫ x in Ioi (0 : ℝ), exp (-(v ^ 2 / x) - lam ^ 2 * x / 4) / x =
        ∫ s in Ioi (0 : ℝ), exp (-s * v ^ 2 - lam ^ 2 / (4 * s)) / s := by
      rw [← h1]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 < x := mem_Ioi.mp hx
      rw [abs_neg, abs_one, one_mul, show (-1 : ℝ) - 1 = -2 by norm_num,
        rpow_neg hx0.le, rpow_two, rpow_neg_one, smul_eq_mul]
      have harg : -(x⁻¹ * v ^ 2) - lam ^ 2 / (4 * x⁻¹) = -(v ^ 2 / x) - lam ^ 2 * x / 4 := by
        field_simp
      rw [show -x⁻¹ * v ^ 2 - lam ^ 2 / (4 * x⁻¹) = -(x⁻¹ * v ^ 2) - lam ^ 2 / (4 * x⁻¹) by ring,
        harg]
      field_simp
    -- Step 2: `x = (4 / lam²) * t` via `integral_comp_mul_left_Ioi`
    rw [← h1']
    have hc : 0 < 4 / lam ^ 2 := by positivity
    have h2 := integral_comp_mul_left_Ioi
      (fun x : ℝ => exp (-(v ^ 2 / x) - lam ^ 2 * x / 4) / x) (0 : ℝ) hc
    rw [mul_zero, smul_eq_mul] at h2
    have h2' : (4 / lam ^ 2) * ∫ t in Ioi (0 : ℝ),
        exp (-(v ^ 2 / (4 / lam ^ 2 * t)) - lam ^ 2 * (4 / lam ^ 2 * t) / 4) /
          (4 / lam ^ 2 * t) =
        ∫ t in Ioi (0 : ℝ), exp (-t - lam ^ 2 * v ^ 2 / (4 * t)) / t := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := mem_Ioi.mp ht
      have harg : -(v ^ 2 / (4 / lam ^ 2 * t)) - lam ^ 2 * (4 / lam ^ 2 * t) / 4 =
          -t - lam ^ 2 * v ^ 2 / (4 * t) := by field_simp; ring
      rw [harg]; field_simp
    rw [← h2', h2, mul_inv_cancel_left₀ hc.ne']
  rw [hcov]
  unfold gker
  have hsp : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  have hcoeff : (2 * π * lam)⁻¹ * (2 / √π) * (lam * √π / 2) = (2 * π)⁻¹ := by field_simp
  rw [← mul_assoc, ← mul_assoc, hcoeff]

/-! ### Integration by parts, uniform domination, and convergence for `Gcut` cosine transform -/

/-- `|sin x| ≤ |x|^{2/3}` for all `x ∈ ℝ`. -/
lemma abs_sin_le_rpow_two_thirds (x : ℝ) : |sin x| ≤ |x| ^ (2 / 3 : ℝ) := by
  by_cases hx : |x| ≤ 1
  · have h1 : |sin x| ≤ |x| := abs_sin_le_abs
    have h2 : |x| ≤ |x| ^ (2 / 3 : ℝ) := by
      rcases eq_or_lt_of_le (abs_nonneg x) with h0 | hpos
      · rw [← h0, zero_rpow (by norm_num)]
      · calc |x| = |x| ^ (1 : ℝ) := (rpow_one _).symm
          _ ≤ |x| ^ (2 / 3 : ℝ) := rpow_le_rpow_of_exponent_ge hpos hx (by norm_num)
    exact h1.trans h2
  · push Not at hx
    have h1 : |sin x| ≤ 1 := abs_sin_le_one x
    have h2 : (1 : ℝ) ≤ |x| ^ (2 / 3 : ℝ) := one_le_rpow hx.le (by norm_num)
    exact h1.trans h2

/-- `∫_ℝ |s|^{5/3} / (s² + 1)^{3/2} ds ≤ 8`. -/
lemma integrable_and_bound_rpow_five_thirds :
    Integrable (fun s : ℝ => |s| ^ (5 / 3 : ℝ) / (s ^ 2 + 1) ^ (3 / 2 : ℝ)) ∧
    ∫ s : ℝ, |s| ^ (5 / 3 : ℝ) / (s ^ 2 + 1) ^ (3 / 2 : ℝ) ≤ 8 := by
  let g : ℝ → ℝ := fun s => if |s| ≤ 1 then 1 else |s| ^ (-(4 / 3 : ℝ))
  have hg_int : Integrable g := by
    have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (-1) 1) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have h2 : IntegrableOn (fun s : ℝ => s ^ (-(4 / 3 : ℝ))) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    have h3 : IntegrableOn (fun s : ℝ => (-s) ^ (-(4 / 3 : ℝ))) (Iio (-1)) := by
      have := h2.comp_neg
      simpa using this
    have h2' : IntegrableOn g (Ioi 1) := by
      refine h2.congr_fun (fun s hs => ?_) measurableSet_Ioi
      have hs1 : 1 < s := mem_Ioi.mp hs
      have hnot : ¬(|s| ≤ 1) := by rw [abs_of_pos (by linarith : 0 < s)]; linarith
      dsimp only [g]; rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim), abs_of_pos (by linarith : 0 < s)]
    have h3' : IntegrableOn g (Iio (-1)) := by
      refine h3.congr_fun (fun s hs => ?_) measurableSet_Iio
      have hs1 : s < -1 := mem_Iio.mp hs
      have hnot : ¬(|s| ≤ 1) := by rw [abs_of_neg (by linarith : s < 0)]; linarith
      dsimp only [g]; rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim), abs_of_neg (by linarith : s < 0)]
    have h1' : IntegrableOn g (Icc (-1) 1) := by
      refine h1.congr_fun (fun s hs => ?_) measurableSet_Icc
      simp [g, abs_le.mpr hs]
    have hunion : Iio (-1 : ℝ) ∪ Icc (-1) 1 ∪ Ioi 1 = univ := by
      ext s; simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
      rcases lt_or_ge s (-1) with h | h
      · left; left; exact h
      · rcases le_or_gt s 1 with h' | h'
        · left; right; exact ⟨h, h'⟩
        · right; exact h'
    rw [← integrableOn_univ, ← hunion]
    exact (h3'.union h1').union h2'
  have hle : ∀ s : ℝ, |s| ^ (5 / 3 : ℝ) / (s ^ 2 + 1) ^ (3 / 2 : ℝ) ≤ g s := by
    intro s
    by_cases hs : |s| ≤ 1
    · simp only [g, hs, ite_true]
      have hnum : |s| ^ (5 / 3 : ℝ) ≤ 1 := rpow_le_one (abs_nonneg s) hs (by norm_num)
      have hden : 1 ≤ (s ^ 2 + 1) ^ (3 / 2 : ℝ) := one_le_rpow (by nlinarith) (by norm_num)
      exact (div_le_one (by positivity)).mpr (hnum.trans hden)
    · simp only [g, hs, ite_false]
      push Not at hs
      have hspos : 0 < |s| := by linarith
      have hden : |s| ^ (3 : ℝ) ≤ (s ^ 2 + 1) ^ (3 / 2 : ℝ) := by
        have h1 : |s| ^ (3 : ℝ) = (|s| ^ (2 : ℝ)) ^ (3 / 2 : ℝ) := by
          rw [← rpow_mul hspos.le]; norm_num
        rw [h1, rpow_two, sq_abs]
        exact rpow_le_rpow (sq_nonneg s) (by linarith) (by norm_num)
      calc |s| ^ (5 / 3 : ℝ) / (s ^ 2 + 1) ^ (3 / 2 : ℝ)
          ≤ |s| ^ (5 / 3 : ℝ) / |s| ^ (3 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = |s| ^ (-(4 / 3 : ℝ)) := by
            rw [← rpow_sub hspos]; congr 1; norm_num
  have hint : Integrable (fun s : ℝ => |s| ^ (5 / 3 : ℝ) / (s ^ 2 + 1) ^ (3 / 2 : ℝ)) := by
    have hcont : Continuous (fun s : ℝ => |s| ^ (5 / 3 : ℝ) / (s ^ 2 + 1) ^ (3 / 2 : ℝ)) :=
      (continuous_abs.rpow_const fun _ => Or.inr (by norm_num)).div
        (((continuous_pow 2).add continuous_const).rpow_const fun _ => Or.inr (by norm_num))
        (fun s => ne_of_gt (rpow_pos_of_pos (by positivity) _))
    refine hg_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hle s
  refine ⟨hint, ?_⟩
  have hmono : ∫ s : ℝ, |s| ^ (5 / 3 : ℝ) / (s ^ 2 + 1) ^ (3 / 2 : ℝ) ≤ ∫ s : ℝ, g s :=
    integral_mono hint hg_int hle
  -- Evaluate `∫ g = 2 + 3 + 3 = 8`
  have hg_eq : ∫ s : ℝ, g s = 8 := by
    have h1 : ∫ s in Icc (-1 : ℝ) 1, g s = 2 := by
      have hc : ∫ s in Icc (-1 : ℝ) 1, g s = ∫ _ in Icc (-1 : ℝ) 1, (1 : ℝ) :=
        setIntegral_congr_fun measurableSet_Icc fun s hs => by simp [g, abs_le.mpr hs]
      rw [hc, setIntegral_const, Measure.real, Real.volume_Icc]
      norm_num
    have h2 : ∫ s in Ioi (1 : ℝ), g s = 3 := by
      have hc : ∫ s in Ioi (1 : ℝ), g s = ∫ s in Ioi (1 : ℝ), s ^ (-(4 / 3 : ℝ)) :=
        setIntegral_congr_fun measurableSet_Ioi fun s hs => by
          have hs1 : 1 < s := mem_Ioi.mp hs
          have hnot : ¬(|s| ≤ 1) := by rw [abs_of_pos (by linarith : 0 < s)]; linarith
          dsimp only [g]; rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim), abs_of_pos (by linarith : 0 < s)]
      rw [hc, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
      norm_num
    have h3 : ∫ s in Iio (-1 : ℝ), g s = 3 := by
      have hc : ∫ s in Iio (-1 : ℝ), g s = ∫ s in Ioi (1 : ℝ), g s := by
        have hneg := integral_comp_neg_Ioi (c := (1 : ℝ)) (f := g)
        rw [setIntegral_congr_set Iio_ae_eq_Iic, ← hneg]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
        simp [g, abs_neg]
      rw [hc, h2]
    have hsplit1 : ∫ s : ℝ, g s = (∫ s in Iic (1 : ℝ), g s) + (∫ s in Ioi (1 : ℝ), g s) := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hg_int.integrableOn hg_int.integrableOn, Iic_union_Ioi, setIntegral_univ]
    have hsplit2 : ∫ s in Iic (1 : ℝ), g s =
        (∫ s in Iio (-1 : ℝ), g s) + (∫ s in Icc (-1 : ℝ) 1, g s) := by
      have hun : Iic (1 : ℝ) = Iio (-1 : ℝ) ∪ Icc (-1 : ℝ) 1 := by
        ext s; simp only [mem_Iic, mem_union, mem_Iio, mem_Icc]
        constructor
        · intro h; rcases lt_or_ge s (-1) with h' | h'
          · exact Or.inl h'
          · exact Or.inr ⟨h', h⟩
        · rintro (h | h) <;> linarith
      rw [hun, setIntegral_union (by rw [Set.disjoint_left]; intro s hs1 hs2; linarith [mem_Iio.mp hs1, hs2.1])
        measurableSet_Icc hg_int.integrableOn hg_int.integrableOn]
    linarith
  linarith

/-- Integration by parts for `∫ u, Gcut ϱ d (u, v) * cos(λ u) du` when `|v| ≤ d/2`, `v ≠ 0`. -/
theorem Gcut_cosine_ibp (ϱ : GevreyBump) {d lam v : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hv : v ≠ 0) (hvd : |v| ≤ d / 2) :
    ∫ u : ℝ, Gcut ϱ d (u, v) * cos (lam * u) =
      (2 * π * lam)⁻¹ * ∫ u : ℝ, sin (lam * u) *
        (ϱ.toFun (u / d) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ) -
          (deriv ϱ.toFun (u / d) / d) / √(u ^ 2 + v ^ 2)) := by
  have hv2_pos : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  have hϱv : ϱ.toFun (v / d) = 1 := ϱ.one (v / d) (by
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]; linarith)
  have hGeq : ∀ u : ℝ, Gcut ϱ d (u, v) = ϱ.toFun (u / d) / (2 * π * √(u ^ 2 + v ^ 2)) := fun u => by
    unfold Gcut; rw [hϱv, mul_one]
  obtain ⟨r, hr1, hsupp⟩ := ϱ.support
  have hzero_out : ∀ u : ℝ, d ≤ |u| → ϱ.toFun (u / d) = 0 := fun u hu => by
    apply hsupp
    rw [abs_div, abs_of_pos hd, le_div_iff₀ hd]
    nlinarith
  have hdzero_out : ∀ u : ℝ, d < |u| → deriv ϱ.toFun (u / d) = 0 := fun u hu => by
    have hev : ϱ.toFun =ᶠ[𝓝 (u / d)] fun _ => (0 : ℝ) := by
      have hgt : r < |u / d| := by
        rw [abs_div, abs_of_pos hd, lt_div_iff₀ hd]; nlinarith
      have hopen : IsOpen {x : ℝ | r < |x|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hgt] with x hx
      exact hsupp x (le_of_lt hx)
    rw [hev.deriv_eq, deriv_const]
  let u_fn : ℝ → ℝ := fun u => ϱ.toFun (u / d) / (2 * π * √(u ^ 2 + v ^ 2))
  let u' : ℝ → ℝ := fun u =>
    (2 * π)⁻¹ * ((deriv ϱ.toFun (u / d) / d) / √(u ^ 2 + v ^ 2) -
      ϱ.toFun (u / d) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ))
  let v_fn : ℝ → ℝ := fun u => sin (lam * u) / lam
  let v' : ℝ → ℝ := fun u => cos (lam * u)
  have hu : ∀ u : ℝ, HasDerivAt u_fn (u' u) u := fun u => by
    have hv2 : 0 < u ^ 2 + v ^ 2 := by positivity
    have hsq : 0 < √(u ^ 2 + v ^ 2) := sqrt_pos.mpr hv2
    have h1 : HasDerivAt (fun t => ϱ.toFun (t / d)) (deriv ϱ.toFun (u / d) / d) u := by
      have hd1 : HasDerivAt ϱ.toFun (deriv ϱ.toFun (u / d)) (u / d) :=
        (ϱ.smooth.differentiable (by simp) _).hasDerivAt
      have hd2 : HasDerivAt (fun t : ℝ => t / d) (1 / d) u := (hasDerivAt_id u).div_const d
      have hcomp := hd1.comp u hd2
      simpa [Function.comp_def, div_eq_mul_inv] using hcomp
    have h2 : HasDerivAt (fun t : ℝ => √(t ^ 2 + v ^ 2)) (u / √(u ^ 2 + v ^ 2)) u := by
      have ha : HasDerivAt (fun t : ℝ => t ^ 2 + v ^ 2) (2 * u) u := by
        simpa [pow_one] using (hasDerivAt_pow 2 u).add_const (v ^ 2)
      convert ha.sqrt hv2.ne' using 1
      ring
    have h3 : HasDerivAt (fun t : ℝ => 2 * π * √(t ^ 2 + v ^ 2))
        (2 * π * (u / √(u ^ 2 + v ^ 2))) u := h2.const_mul (2 * π)
    have hq := h1.div h3 (by positivity)
    convert hq using 1
    have hpow : (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ) = (u ^ 2 + v ^ 2) * √(u ^ 2 + v ^ 2) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hv2, rpow_one, ← Real.sqrt_eq_rpow]
    have hsq2 : √(u ^ 2 + v ^ 2) ^ 2 = u ^ 2 + v ^ 2 := sq_sqrt hv2.le
    simp only [u']
    rw [hpow]
    have hpi : (π : ℝ) ≠ 0 := pi_ne_zero
    field_simp
    rw [hsq2]
  have hv_d : ∀ u : ℝ, HasDerivAt v_fn (v' u) u := fun u => by
    have h1 : HasDerivAt (fun x : ℝ => sin (lam * x)) (cos (lam * u) * lam) u := by
      have h := (hasDerivAt_id u).const_mul lam
      simpa [id_eq, mul_one] using h.sin
    have h2 := h1.div_const lam
    have hdiv : cos (lam * u) * lam / lam = cos (lam * u) := by field_simp
    rw [hdiv] at h2
    exact h2
  -- Compactly supported continuous functions are integrable on `ℝ`
  have hcomp_int : ∀ (f : ℝ → ℝ), Continuous f → (∀ u, d < |u| → f u = 0) → Integrable f := by
    intro f hfc hf0
    refine (hfc.integrableOn_Icc (a := -d) (b := d)).integrable_of_forall_notMem_eq_zero ?_
    intro u hu
    apply hf0
    simp only [mem_Icc, not_and_or, not_le] at hu
    rcases hu with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; exact h
  have huc : Continuous u_fn := by
    refine (ϱ.smooth.continuous.comp (continuous_id.div_const d)).div ?_
      (fun u => ne_of_gt (mul_pos (by positivity) (sqrt_pos.mpr (by positivity))))
    exact continuous_const.mul (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))
  have hu'c : Continuous u' := by
    have h1 : Continuous (fun u : ℝ => deriv ϱ.toFun (u / d)) :=
      (ϱ.smooth.continuous_deriv (by simp)).comp (continuous_id.div_const d)
    have h2 : Continuous (fun u : ℝ => ϱ.toFun (u / d)) :=
      ϱ.smooth.continuous.comp (continuous_id.div_const d)
    refine continuous_const.mul ((h1.div_const d |>.div
      (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))
      (fun u => ne_of_gt (sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg u) hv2_pos)))).sub ((h2.mul continuous_id).div
      (((continuous_pow 2).add continuous_const).rpow_const fun _ => Or.inr (by norm_num))
      (fun u => ne_of_gt (rpow_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg u) hv2_pos) _))))
  have hvc : Continuous v_fn := (Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const _
  have hv'c : Continuous v' := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have huv' : Integrable (u_fn * v') := hcomp_int _ (huc.mul hv'c) fun u hu => by
    simp [Pi.mul_apply, u_fn, hzero_out u hu.le]
  have hu'v : Integrable (u' * v_fn) := hcomp_int _ (hu'c.mul hvc) fun u hu => by
    simp [Pi.mul_apply, u', hzero_out u hu.le, hdzero_out u hu]
  have huv : Integrable (u_fn * v_fn) := hcomp_int _ (huc.mul hvc) fun u hu => by
    simp [Pi.mul_apply, u_fn, hzero_out u hu.le]
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun u _ => hu u) (fun u _ => hv_d u) huv' hu'v huv
  have hL : ∫ u : ℝ, Gcut ϱ d (u, v) * cos (lam * u) = ∫ u : ℝ, u_fn u * v' u := by
    congr 1; funext u; rw [hGeq u]
  rw [hL, hibp, ← integral_const_mul, ← integral_neg]
  congr 1; funext u
  simp only [u', v_fn]; field_simp; ring

/-- Uniform `L²`-friendly bound on `∫ u, Gcut ϱ d (u, v) * cos(λ u) du` for `d ≥ max 1 (2|v|)`. -/
theorem Gcut_cosine_bound (ϱ : GevreyBump) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C0 C1 : ℝ, 0 < C0 ∧ 0 < C1 ∧ ∀ d v : ℝ, 1 ≤ d → v ≠ 0 → |v| ≤ d / 2 →
      |∫ u : ℝ, Gcut ϱ d (u, v) * cos (lam * u)| ≤ C0 / d + C1 * |v| ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨Cϱ, hCϱ⟩ := ϱ.gevrey
  set M1 : ℝ := max (Cϱ ^ 2) 1
  have hM1_pos : 0 < M1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hderiv_bdd : ∀ x : ℝ, |deriv ϱ.toFun x| ≤ M1 := fun x => by
    have h1 := hCϱ 1 x
    rw [iteratedDeriv_one] at h1
    simp only [Nat.factorial_one, Nat.cast_one, one_pow, mul_one] at h1
    exact h1.trans (le_max_left _ _)
  refine ⟨4 * M1 / (2 * π * lam), 8 * lam ^ (2 / 3 : ℝ) / (2 * π * lam),
    by positivity, by positivity, fun d v hd1 hv hvd => ?_⟩
  have hd : 0 < d := by linarith
  rw [Gcut_cosine_ibp ϱ hd hlam hv hvd, abs_mul, abs_of_pos (by positivity : 0 < (2 * π * lam)⁻¹)]
  -- Bound the integrand by `term1 + term2`
  let f1 : ℝ → ℝ := fun u => lam ^ (2 / 3 : ℝ) * |u| ^ (5 / 3 : ℝ) / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ)
  let f2 : ℝ → ℝ := fun u => if |u| ∈ Icc (d / 2) d then 2 * M1 / d ^ 2 else 0
  have hf1_int : Integrable f1 ∧ ∫ u : ℝ, f1 u ≤ 8 * lam ^ (2 / 3 : ℝ) * |v| ^ (-(1 / 3 : ℝ)) := by
    obtain ⟨hs_int, hs_le⟩ := integrable_and_bound_rpow_five_thirds
    have hvpos : 0 < |v| := abs_pos.mpr hv
    have hcomp := hs_int.comp_div hvpos.ne'
    have hsc : Integrable (fun u : ℝ => lam ^ (2 / 3 : ℝ) * |v| ^ (-(4 / 3 : ℝ)) *
        (abs (u / |v|) ^ (5 / 3 : ℝ) / ((u / |v|) ^ 2 + 1) ^ (3 / 2 : ℝ))) := hcomp.const_mul _
    have hfn : f1 = fun u : ℝ => lam ^ (2 / 3 : ℝ) * |v| ^ (-(4 / 3 : ℝ)) *
        (abs (u / |v|) ^ (5 / 3 : ℝ) / ((u / |v|) ^ 2 + 1) ^ (3 / 2 : ℝ)) := by
      funext u
      simp only [f1]
      have h1 : abs (u / |v|) ^ (5 / 3 : ℝ) = |u| ^ (5 / 3 : ℝ) / |v| ^ (5 / 3 : ℝ) := by
        rw [abs_div, abs_abs, div_rpow (abs_nonneg u) hvpos.le]
      have h2 : ((u / |v|) ^ 2 + 1) ^ (3 / 2 : ℝ) = (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ) / |v| ^ (3 : ℝ) := by
        have hsq : (u / |v|) ^ 2 + 1 = (u ^ 2 + v ^ 2) / |v| ^ 2 := by
          rw [div_pow, sq_abs]; field_simp
        rw [hsq, div_rpow (by positivity) (by positivity),
          show (|v| ^ 2) ^ (3 / 2 : ℝ) = |v| ^ (3 : ℝ) by
            rw [← rpow_natCast |v| 2, ← rpow_mul hvpos.le]; norm_num]
      rw [h1, h2]
      have h3 : |v| ^ (-(4 / 3 : ℝ)) * |v| ^ (3 : ℝ) / |v| ^ (5 / 3 : ℝ) = 1 := by
        rw [← rpow_add hvpos, ← rpow_sub hvpos]
        norm_num
      have hv53 : |v| ^ (5 / 3 : ℝ) ≠ 0 := (rpow_pos_of_pos hvpos _).ne'
      have hv3 : |v| ^ (3 : ℝ) ≠ 0 := (rpow_pos_of_pos hvpos _).ne'
      have hv2_pos : 0 < v ^ 2 := sq_pos_of_ne_zero hv
      have hden : (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ) ≠ 0 := (rpow_pos_of_pos (by positivity) _).ne'
      calc lam ^ (2 / 3 : ℝ) * |u| ^ (5 / 3 : ℝ) / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ)
          = (lam ^ (2 / 3 : ℝ) * |u| ^ (5 / 3 : ℝ) / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ)) *
              (|v| ^ (-(4 / 3 : ℝ)) * |v| ^ (3 : ℝ) / |v| ^ (5 / 3 : ℝ)) := by rw [h3, mul_one]
        _ = lam ^ (2 / 3 : ℝ) * |v| ^ (-(4 / 3 : ℝ)) *
              (|u| ^ (5 / 3 : ℝ) / |v| ^ (5 / 3 : ℝ) / ((u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ) / |v| ^ (3 : ℝ))) := by
            field_simp
    refine ⟨by rw [hfn]; exact hsc, ?_⟩
    rw [hfn, integral_const_mul]
    have hcov : ∫ u : ℝ, abs (u / |v|) ^ (5 / 3 : ℝ) / ((u / |v|) ^ 2 + 1) ^ (3 / 2 : ℝ) =
        |v| * ∫ s : ℝ, |s| ^ (5 / 3 : ℝ) / (s ^ 2 + 1) ^ (3 / 2 : ℝ) := by
      have h := Measure.integral_comp_div
        (g := fun s : ℝ => |s| ^ (5 / 3 : ℝ) / (s ^ 2 + 1) ^ (3 / 2 : ℝ)) |v|
      simpa [abs_of_pos hvpos, smul_eq_mul] using h
    rw [hcov]
    have hpow : |v| ^ (-(4 / 3 : ℝ)) * |v| = |v| ^ (-(1 / 3 : ℝ)) := by
      conv_lhs => rhs; rw [← rpow_one |v|]
      rw [← rpow_add hvpos]; norm_num
    have hstep : lam ^ (2 / 3 : ℝ) * |v| ^ (-(4 / 3 : ℝ)) *
        (|v| * ∫ s : ℝ, |s| ^ (5 / 3 : ℝ) / (s ^ 2 + 1) ^ (3 / 2 : ℝ)) =
        lam ^ (2 / 3 : ℝ) * |v| ^ (-(1 / 3 : ℝ)) *
          ∫ s : ℝ, |s| ^ (5 / 3 : ℝ) / (s ^ 2 + 1) ^ (3 / 2 : ℝ) := by
      rw [← mul_assoc, mul_assoc (lam ^ (2 / 3 : ℝ)), hpow]
    rw [hstep]
    have := mul_le_mul_of_nonneg_left hs_le (by positivity : 0 ≤ lam ^ (2 / 3 : ℝ) * |v| ^ (-(1 / 3 : ℝ)))
    linarith
  have hf2_int : Integrable f2 ∧ ∫ u : ℝ, f2 u ≤ 4 * M1 / d := by
    let g2 : ℝ → ℝ := (Icc (-d) d).indicator (fun _ => 2 * M1 / d ^ 2)
    have hg2_int : Integrable g2 :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hf2_meas : Measurable f2 :=
      Measurable.ite (measurableSet_Icc.preimage measurable_abs) measurable_const measurable_const
    have hf2_le : ∀ u : ℝ, 0 ≤ f2 u ∧ f2 u ≤ g2 u := fun u => by
      simp only [f2, g2, Set.indicator]
      split_ifs with h1 h2
      · exact ⟨by positivity, le_rfl⟩
      · exfalso; exact h2 (abs_le.mp h1.2)
      · exact ⟨le_rfl, by positivity⟩
      · exact ⟨le_rfl, le_rfl⟩
    have hf2_i : Integrable f2 :=
      hg2_int.mono' hf2_meas.aestronglyMeasurable (Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (hf2_le u).1]; exact (hf2_le u).2)
    refine ⟨hf2_i, ?_⟩
    calc ∫ u : ℝ, f2 u ≤ ∫ u : ℝ, g2 u := integral_mono hf2_i hg2_int (fun u => (hf2_le u).2)
      _ = 4 * M1 / d := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real,
            Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
          field_simp; ring
  -- Pointwise bound on the IBP integrand
  have hderiv_zero_in : ∀ u : ℝ, |u| < d / 2 → deriv ϱ.toFun (u / d) = 0 := fun u hu => by
    have hev : ϱ.toFun =ᶠ[𝓝 (u / d)] fun _ => (1 : ℝ) := by
      have hlt : |u / d| < 1 / 2 := by rw [abs_div, abs_of_pos hd, div_lt_iff₀ hd]; linarith
      have hopen : IsOpen {x : ℝ | |x| < 1 / 2} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds hlt] with x hx
      exact ϱ.one x (le_of_lt hx)
    rw [hev.deriv_eq, deriv_const]
  obtain ⟨r, hr1, hsupp⟩ := ϱ.support
  have hderiv_zero_out : ∀ u : ℝ, d < |u| → deriv ϱ.toFun (u / d) = 0 := fun u hu => by
    have hev : ϱ.toFun =ᶠ[𝓝 (u / d)] fun _ => (0 : ℝ) := by
      have hgt : r < |u / d| := by rw [abs_div, abs_of_pos hd, lt_div_iff₀ hd]; nlinarith
      have hopen : IsOpen {x : ℝ | r < |x|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hgt] with x hx
      exact hsupp x (le_of_lt hx)
    rw [hev.deriv_eq, deriv_const]
  have hpw : ∀ u : ℝ, |sin (lam * u) *
        (ϱ.toFun (u / d) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ) -
          (deriv ϱ.toFun (u / d) / d) / √(u ^ 2 + v ^ 2))| ≤ f1 u + f2 u := by
    intro u
    have htri : |sin (lam * u) * (ϱ.toFun (u / d) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ) -
          (deriv ϱ.toFun (u / d) / d) / √(u ^ 2 + v ^ 2))| ≤
        |sin (lam * u) * (ϱ.toFun (u / d) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ))| +
        |sin (lam * u) * ((deriv ϱ.toFun (u / d) / d) / √(u ^ 2 + v ^ 2))| := by
      rw [mul_sub]; exact abs_sub _ _
    have h1 : |sin (lam * u) * (ϱ.toFun (u / d) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ))| ≤ f1 u := by
      have hv2_pos : 0 < v ^ 2 := sq_pos_of_ne_zero hv
      rw [abs_mul, abs_div, abs_mul,
        abs_of_pos (rpow_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg u) hv2_pos) _),
        abs_of_nonneg (ϱ.range _).1, ← mul_div_assoc]
      have hsin : |sin (lam * u)| ≤ lam ^ (2 / 3 : ℝ) * |u| ^ (2 / 3 : ℝ) := by
        calc |sin (lam * u)| ≤ |lam * u| ^ (2 / 3 : ℝ) := abs_sin_le_rpow_two_thirds _
          _ = lam ^ (2 / 3 : ℝ) * |u| ^ (2 / 3 : ℝ) := by
              rw [abs_mul, abs_of_pos hlam, mul_rpow hlam.le (abs_nonneg u)]
      have hu_pow : |u| ^ (2 / 3 : ℝ) * |u| = |u| ^ (5 / 3 : ℝ) := by
        rcases eq_or_lt_of_le (abs_nonneg u) with h0 | hpos
        · rw [← h0, zero_rpow (by norm_num), zero_rpow (by norm_num), zero_mul]
        · conv_lhs => rhs; rw [← rpow_one |u|]
          rw [← rpow_add hpos]; norm_num
      have hnum : |sin (lam * u)| * (ϱ.toFun (u / d) * |u|) ≤
          lam ^ (2 / 3 : ℝ) * |u| ^ (5 / 3 : ℝ) := by
        calc |sin (lam * u)| * (ϱ.toFun (u / d) * |u|)
            ≤ (lam ^ (2 / 3 : ℝ) * |u| ^ (2 / 3 : ℝ)) * (1 * |u|) :=
              mul_le_mul hsin (mul_le_mul_of_nonneg_right (ϱ.range _).2 (abs_nonneg _))
                (mul_nonneg (ϱ.range _).1 (abs_nonneg _)) (by positivity)
          _ = lam ^ (2 / 3 : ℝ) * (|u| ^ (2 / 3 : ℝ) * |u|) := by ring
          _ = lam ^ (2 / 3 : ℝ) * |u| ^ (5 / 3 : ℝ) := by rw [hu_pow]
      exact div_le_div_of_nonneg_right hnum (rpow_nonneg (add_nonneg (sq_nonneg u) (sq_nonneg v)) _)
    have h2 : |sin (lam * u) * ((deriv ϱ.toFun (u / d) / d) / √(u ^ 2 + v ^ 2))| ≤ f2 u := by
      have hv2_pos : 0 < v ^ 2 := sq_pos_of_ne_zero hv
      simp only [f2]
      by_cases hmem : |u| ∈ Icc (d / 2) d
      · simp only [hmem, ite_true]
        have hsq_low : d / 2 ≤ √(u ^ 2 + v ^ 2) := by
          calc d / 2 ≤ |u| := hmem.1
            _ = √(u ^ 2) := (sqrt_sq_eq_abs u).symm
            _ ≤ √(u ^ 2 + v ^ 2) := sqrt_le_sqrt (by linarith [sq_nonneg v])
        rw [abs_mul, abs_div, abs_div, abs_of_pos hd, abs_of_pos (sqrt_pos.mpr (by positivity))]
        calc |sin (lam * u)| * (|deriv ϱ.toFun (u / d)| / d / √(u ^ 2 + v ^ 2))
            ≤ 1 * (M1 / d / (d / 2)) := by
              refine mul_le_mul (abs_sin_le_one _) ?_ (by positivity) zero_le_one
              exact div_le_div₀ (by positivity) (div_le_div_of_nonneg_right (hderiv_bdd _) hd.le)
                (by positivity) hsq_low
          _ = 2 * M1 / d ^ 2 := by field_simp
      · simp only [hmem, ite_false]
        simp only [mem_Icc, not_and_or, not_le] at hmem
        rcases hmem with hlt | hgt
        · rw [hderiv_zero_in u hlt]; simp
        · rw [hderiv_zero_out u hgt]; simp
    linarith
  have hIBP_int : Integrable (fun u : ℝ => sin (lam * u) *
        (ϱ.toFun (u / d) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ) -
          (deriv ϱ.toFun (u / d) / d) / √(u ^ 2 + v ^ 2))) := by
    have hv2_pos : 0 < v ^ 2 := sq_pos_of_ne_zero hv
    have hcont : Continuous (fun u : ℝ => sin (lam * u) *
        (ϱ.toFun (u / d) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ) -
          (deriv ϱ.toFun (u / d) / d) / √(u ^ 2 + v ^ 2))) := by
      have h1 : Continuous (fun u : ℝ => ϱ.toFun (u / d)) :=
        ϱ.smooth.continuous.comp (continuous_id.div_const d)
      have h2 : Continuous (fun u : ℝ => deriv ϱ.toFun (u / d)) :=
        (ϱ.smooth.continuous_deriv (by simp)).comp (continuous_id.div_const d)
      refine (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul ?_
      refine ((h1.mul continuous_id).div
        (((continuous_pow 2).add continuous_const).rpow_const fun _ => Or.inr (by norm_num))
        (fun u => ne_of_gt (rpow_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg u) hv2_pos) _))).sub ?_
      exact (h2.div_const d).div (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))
        (fun u => ne_of_gt (sqrt_pos.mpr (by positivity)))
    refine (hf1_int.1.add hf2_int.1).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hpw u)
  have hint_le : |∫ u : ℝ, sin (lam * u) *
        (ϱ.toFun (u / d) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ) -
          (deriv ϱ.toFun (u / d) / d) / √(u ^ 2 + v ^ 2))| ≤
      8 * lam ^ (2 / 3 : ℝ) * |v| ^ (-(1 / 3 : ℝ)) + 4 * M1 / d := by
    calc |∫ u : ℝ, sin (lam * u) *
          (ϱ.toFun (u / d) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ) -
            (deriv ϱ.toFun (u / d) / d) / √(u ^ 2 + v ^ 2))|
        ≤ ∫ u : ℝ, |sin (lam * u) *
          (ϱ.toFun (u / d) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ) -
            (deriv ϱ.toFun (u / d) / d) / √(u ^ 2 + v ^ 2))| := abs_integral_le_integral_abs
      _ ≤ ∫ u : ℝ, (f1 u + f2 u) := integral_mono hIBP_int.abs (hf1_int.1.add hf2_int.1) hpw
      _ = (∫ u : ℝ, f1 u) + ∫ u : ℝ, f2 u := integral_add hf1_int.1 hf2_int.1
      _ ≤ 8 * lam ^ (2 / 3 : ℝ) * |v| ^ (-(1 / 3 : ℝ)) + 4 * M1 / d :=
          add_le_add hf1_int.2 hf2_int.2
  have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ (2 * π * lam)⁻¹)
  refine hmul.trans (le_of_eq ?_)
  field_simp; ring

/-- Pointwise convergence of the cut-off cosine transform:
`∫ u, Gcut ϱ d (u, v) cos(λ u) du → gker λ v` as `d → ∞`, for `λ > 0` and `v ≠ 0`. -/
theorem Gcut_cosine_tendsto (ϱ : GevreyBump) {lam v : ℝ} (hlam : 0 < lam) (hv : v ≠ 0) :
    Tendsto (fun d : ℝ => ∫ u : ℝ, Gcut ϱ d (u, v) * cos (lam * u)) atTop (𝓝 (gker lam v)) := by
  have hv2_pos : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  obtain ⟨Cϱ, hCϱ⟩ := ϱ.gevrey
  set M1 : ℝ := max (Cϱ ^ 2) 1
  have hM1_pos : 0 < M1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hderiv_bdd : ∀ x : ℝ, |deriv ϱ.toFun x| ≤ M1 := fun x => by
    have h1 := hCϱ 1 x
    rw [iteratedDeriv_one] at h1
    simp only [Nat.factorial_one, Nat.cast_one, one_pow, mul_one] at h1
    exact h1.trans (le_max_left _ _)
  -- Rewrite target using `integral_sin_mul_id_div_rpow_three_halves`
  rw [← integral_sin_mul_id_div_rpow_three_halves hlam hv]
  -- Dominated convergence for the main term and `O(1/d)` decay for the cutoff-derivative term
  have hdom_int : Integrable (fun u : ℝ => |u| / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ)) := by
    have h1 : IntegrableOn (fun u : ℝ => u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ)) (Ioi 0) := by
      have hderiv : ∀ u : ℝ,
          HasDerivAt (fun x : ℝ => -(√(x ^ 2 + v ^ 2))⁻¹)
            (u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ)) u := by
        intro u
        have hv2 : 0 < u ^ 2 + v ^ 2 := by positivity
        have ha : HasDerivAt (fun x : ℝ => x ^ 2 + v ^ 2) (2 * u) u := by
          simpa [pow_one] using (hasDerivAt_pow 2 u).add_const (v ^ 2)
        have hsq : HasDerivAt (fun x : ℝ => √(x ^ 2 + v ^ 2)) (u / √(u ^ 2 + v ^ 2)) u := by
          convert ha.sqrt hv2.ne' using 1; ring
        have hinv := (hsq.inv (sqrt_pos.mpr hv2).ne').neg
        have hval : -(-(u / √(u ^ 2 + v ^ 2)) / √(u ^ 2 + v ^ 2) ^ 2) =
            u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ) := by
          have hpow : (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ) = (u ^ 2 + v ^ 2) * √(u ^ 2 + v ^ 2) := by
            rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hv2, rpow_one, ← sqrt_eq_rpow]
          rw [hpow, sq_sqrt hv2.le]
          have hsp : √(u ^ 2 + v ^ 2) ≠ 0 := (sqrt_pos.mpr hv2).ne'
          field_simp
        rw [hval] at hinv
        exact hinv
      have hlim : Tendsto (fun x : ℝ => -(√(x ^ 2 + v ^ 2))⁻¹) atTop (𝓝 0) := by
        have hsq : Tendsto (fun x : ℝ => √(x ^ 2 + v ^ 2)) atTop atTop :=
          tendsto_sqrt_atTop.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds)
        simpa using (tendsto_inv_atTop_zero.comp hsq).neg
      exact integrableOn_Ioi_deriv_of_nonneg
        (hderiv 0).continuousAt.continuousWithinAt
        (fun u _ => hderiv u)
        (fun u hu => div_nonneg (le_of_lt (mem_Ioi.mp hu)) (by positivity)) hlim
    have hpos_int : IntegrableOn (fun u : ℝ => |u| / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ)) (Ioi 0) :=
      h1.congr_fun (fun u hu => by dsimp only; rw [abs_of_pos (mem_Ioi.mp hu)]) measurableSet_Ioi
    have hneg_int : IntegrableOn (fun u : ℝ => |u| / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ)) (Iio 0) := by
      have hcomp : IntegrableOn (fun u : ℝ => |-u| / ((-u) ^ 2 + v ^ 2) ^ (3 / 2 : ℝ)) (Iio 0) := by
        simpa [Set.neg_Ioi] using hpos_int.comp_neg
      refine hcomp.congr_fun (fun u _ => ?_) measurableSet_Iio
      simp [abs_neg]
    have hIic : IntegrableOn (fun u : ℝ => |u| / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ)) (Iic 0) :=
      hneg_int.congr_set_ae Iio_ae_eq_Iic.symm
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic.union hpos_int
  have hmain : Tendsto (fun d : ℝ => ∫ u : ℝ, sin (lam * u) *
        (ϱ.toFun (u / d) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ))) atTop
      (𝓝 (∫ u : ℝ, sin (lam * u) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun u : ℝ => |u| / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ)) ?_ ?_ hdom_int ?_
    · exact Eventually.of_forall fun d =>
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
          (((ϱ.smooth.continuous.comp (continuous_id.div_const d)).mul continuous_id).div
            (((continuous_pow 2).add continuous_const).rpow_const fun _ => Or.inr (by norm_num))
            (fun u => ne_of_gt (rpow_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg u) hv2_pos) _)))).aestronglyMeasurable
    · exact Eventually.of_forall fun d => Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul,
          abs_of_nonneg (ϱ.range _).1,
          abs_of_pos (rpow_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg u) hv2_pos) _),
          ← mul_div_assoc]
        have h1 : |sin (lam * u)| * (ϱ.toFun (u / d) * |u|) ≤ 1 * (1 * |u|) :=
          mul_le_mul (abs_sin_le_one _) (mul_le_mul_of_nonneg_right (ϱ.range _).2 (abs_nonneg _))
            (mul_nonneg (ϱ.range _).1 (abs_nonneg _)) zero_le_one
        rw [one_mul, one_mul] at h1
        exact div_le_div_of_nonneg_right h1 (rpow_nonneg (add_nonneg (sq_nonneg u) (sq_nonneg v)) _)
    · refine Eventually.of_forall fun u => ?_
      have hev : ∀ᶠ d : ℝ in atTop, ϱ.toFun (u / d) = 1 := by
        filter_upwards [eventually_ge_atTop (max 1 (2 * |u|))] with d hd
        have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hd)
        have h2u : 2 * |u| ≤ d := (le_max_right _ _).trans hd
        exact ϱ.one (u / d) (by rw [abs_div, abs_of_pos hd0, div_le_iff₀ hd0]; linarith)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with d hd
      rw [hd, one_mul]; ring
  have hrem : Tendsto (fun d : ℝ => ∫ u : ℝ, sin (lam * u) *
        ((deriv ϱ.toFun (u / d) / d) / √(u ^ 2 + v ^ 2))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id (a := 4 * M1))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with d hd1
    have hd : 0 < d := by linarith
    obtain ⟨r, hr1, hsupp⟩ := ϱ.support
    have hderiv_zero_in : ∀ u : ℝ, |u| < d / 2 → deriv ϱ.toFun (u / d) = 0 := fun u hu => by
      have hev : ϱ.toFun =ᶠ[𝓝 (u / d)] fun _ => (1 : ℝ) := by
        have hlt : |u / d| < 1 / 2 := by rw [abs_div, abs_of_pos hd, div_lt_iff₀ hd]; linarith
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with x hx
        exact ϱ.one x (le_of_lt hx)
      rw [hev.deriv_eq, deriv_const]
    have hderiv_zero_out : ∀ u : ℝ, d < |u| → deriv ϱ.toFun (u / d) = 0 := fun u hu => by
      have hev : ϱ.toFun =ᶠ[𝓝 (u / d)] fun _ => (0 : ℝ) := by
        have hgt : r < |u / d| := by rw [abs_div, abs_of_pos hd, lt_div_iff₀ hd]; nlinarith
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with x hx
        exact hsupp x (le_of_lt hx)
      rw [hev.deriv_eq, deriv_const]
    let g2 : ℝ → ℝ := (Icc (-d) d).indicator (fun _ => 2 * M1 / d ^ 2)
    have hg2_int : Integrable g2 :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hpw : ∀ u : ℝ, |sin (lam * u) * ((deriv ϱ.toFun (u / d) / d) / √(u ^ 2 + v ^ 2))| ≤ g2 u := by
      intro u
      simp only [g2, Set.indicator]
      by_cases hmem : |u| ∈ Icc (d / 2) d
      · have hIcc : u ∈ Icc (-d) d := abs_le.mp hmem.2
        simp only [hIcc, ite_true]
        have hsq_low : d / 2 ≤ √(u ^ 2 + v ^ 2) := by
          calc d / 2 ≤ |u| := hmem.1
            _ = √(u ^ 2) := (sqrt_sq_eq_abs u).symm
            _ ≤ √(u ^ 2 + v ^ 2) := sqrt_le_sqrt (by linarith [sq_nonneg v])
        rw [abs_mul, abs_div, abs_div, abs_of_pos hd, abs_of_pos (sqrt_pos.mpr (by positivity))]
        calc |sin (lam * u)| * (|deriv ϱ.toFun (u / d)| / d / √(u ^ 2 + v ^ 2))
            ≤ 1 * (M1 / d / (d / 2)) := by
              refine mul_le_mul (abs_sin_le_one _) ?_ (by positivity) zero_le_one
              exact div_le_div₀ (by positivity) (div_le_div_of_nonneg_right (hderiv_bdd _) hd.le)
                (by positivity) hsq_low
          _ = 2 * M1 / d ^ 2 := by field_simp
      · simp only [mem_Icc, not_and_or, not_le] at hmem
        have h0 : deriv ϱ.toFun (u / d) = 0 := by
          rcases hmem with hlt | hgt
          · exact hderiv_zero_in u hlt
          · exact hderiv_zero_out u hgt
        rw [h0]; simp only [zero_div, mul_zero, abs_zero]
        split_ifs <;> positivity
    have hcont : Continuous (fun u : ℝ => sin (lam * u) *
        ((deriv ϱ.toFun (u / d) / d) / √(u ^ 2 + v ^ 2))) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
        ((((ϱ.smooth.continuous_deriv (by simp)).comp (continuous_id.div_const d)).div_const d).div
          (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))
          (fun _ => by positivity))
    have hint : Integrable (fun u : ℝ => sin (lam * u) *
        ((deriv ϱ.toFun (u / d) / d) / √(u ^ 2 + v ^ 2))) :=
      hg2_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs]; exact hpw u)
    rw [Real.norm_eq_abs]
    calc |∫ u : ℝ, sin (lam * u) * ((deriv ϱ.toFun (u / d) / d) / √(u ^ 2 + v ^ 2))|
        ≤ ∫ u : ℝ, |sin (lam * u) * ((deriv ϱ.toFun (u / d) / d) / √(u ^ 2 + v ^ 2))| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ u : ℝ, g2 u := integral_mono hint.abs hg2_int hpw
      _ = 4 * M1 / d := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real,
            Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
          field_simp; ring
  have hcomb : Tendsto (fun d : ℝ => (2 * π * lam)⁻¹ *
      ((∫ u : ℝ, sin (lam * u) * (ϱ.toFun (u / d) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ))) -
       (∫ u : ℝ, sin (lam * u) * ((deriv ϱ.toFun (u / d) / d) / √(u ^ 2 + v ^ 2))))) atTop
      (𝓝 ((2 * π * lam)⁻¹ * (∫ u : ℝ, sin (lam * u) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ)))) := by
    have hsub := hmain.sub hrem
    rw [sub_zero] at hsub
    exact hsub.const_mul _
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 (2 * |v|))] with d hd
  have hd1 : 1 ≤ d := (le_max_left _ _).trans hd
  have hd0 : 0 < d := by linarith
  have hvd : |v| ≤ d / 2 := by have := (le_max_right _ _).trans hd; linarith
  rw [Gcut_cosine_ibp ϱ hd0 hlam hv hvd]
  congr 1
  have hI1 : Integrable (fun u : ℝ => sin (lam * u) *
      (ϱ.toFun (u / d) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ))) := by
    have hcont : Continuous (fun u : ℝ => sin (lam * u) *
        (ϱ.toFun (u / d) * u / (u ^ 2 + v ^ 2) ^ (3 / 2 : ℝ))) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
        (((ϱ.smooth.continuous.comp (continuous_id.div_const d)).mul continuous_id).div
          (((continuous_pow 2).add continuous_const).rpow_const fun _ => Or.inr (by norm_num))
          (fun u => ne_of_gt (rpow_pos_of_pos (by positivity) _)))
    refine hdom_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_nonneg (ϱ.range _).1,
      abs_of_pos (rpow_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg u) hv2_pos) _), ← mul_div_assoc]
    have h1 : |sin (lam * u)| * (ϱ.toFun (u / d) * |u|) ≤ 1 * (1 * |u|) :=
      mul_le_mul (abs_sin_le_one _) (mul_le_mul_of_nonneg_right (ϱ.range _).2 (abs_nonneg _))
        (mul_nonneg (ϱ.range _).1 (abs_nonneg _)) zero_le_one
    rw [one_mul, one_mul] at h1
    exact div_le_div_of_nonneg_right h1 (rpow_nonneg (add_nonneg (sq_nonneg u) (sq_nonneg v)) _)
  have hI2 : Integrable (fun u : ℝ => sin (lam * u) *
      ((deriv ϱ.toFun (u / d) / d) / √(u ^ 2 + v ^ 2))) := by
    obtain ⟨r, hr1, hsupp⟩ := ϱ.support
    have hcont : Continuous (fun u : ℝ => sin (lam * u) *
        ((deriv ϱ.toFun (u / d) / d) / √(u ^ 2 + v ^ 2))) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
        ((((ϱ.smooth.continuous_deriv (by simp)).comp (continuous_id.div_const d)).div_const d).div
          (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))
          (fun _ => by positivity))
    refine (hcont.integrableOn_Icc (a := -d) (b := d)).integrable_of_forall_notMem_eq_zero ?_
    intro u hu
    have hgt : d < |u| := by
      simp only [mem_Icc, not_and_or, not_le] at hu
      rcases hu with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact h
    have hev : ϱ.toFun =ᶠ[𝓝 (u / d)] fun _ => (0 : ℝ) := by
      have hgt' : r < |u / d| := by rw [abs_div, abs_of_pos hd0, lt_div_iff₀ hd0]; nlinarith
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt'] with x hx
      exact hsupp x (le_of_lt hx)
    rw [hev.deriv_eq, deriv_const]; simp
  rw [← integral_sub hI1 hI2]
  congr 1; funext u; ring

/-! ### Action of the flat operator `dxT` on trigonometric modes -/

/-- `P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi` when `0 < P.lo`. -/
lemma profile_E_eq_union {P : Profile} (hlo : 0 < P.lo) :
    P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := by
  ext y
  simp only [Profile.E, mem_ofPred_eq, mem_union, mem_Icc]
  constructor
  · intro ⟨h1, h2⟩
    rcases le_total 0 y with hy | hy
    · right; rw [abs_of_nonneg hy] at h1 h2; exact ⟨h1, h2⟩
    · left; rw [abs_of_nonpos hy] at h1 h2; exact ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith⟩
    · rw [abs_of_pos (by linarith)]; exact ⟨h1, h2⟩

lemma measurableSet_profile_E {P : Profile} (hlo : 0 < P.lo) : MeasurableSet P.E := by
  rw [profile_E_eq_union hlo]
  exact measurableSet_Icc.union measurableSet_Icc

/-- Splitting an integral over `P.E = (-E₊) ∪ E₊` into an interval integral over `E₊ = [lo, hi]`. -/
lemma setIntegral_E_eq {P : Profile} (hlo : 0 < P.lo) (hab : P.lo ≤ P.hi) {f : ℝ → ℝ}
    (hf : IntegrableOn f P.E) :
    ∫ y' in P.E, f y' = ∫ y' in P.lo..P.hi, (f y' + f (-y')) := by
  have hun : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hlo
  have hdisj : Disjoint (Icc (-P.hi) (-P.lo)) (Icc P.lo P.hi) := by
    rw [Set.disjoint_left]; intro y h1 h2; linarith [h1.2, h2.1]
  have hf_neg : IntegrableOn f (Icc (-P.hi) (-P.lo)) := hf.mono_set (by rw [hun]; exact subset_union_left)
  have hf_pos : IntegrableOn f (Icc P.lo P.hi) := hf.mono_set (by rw [hun]; exact subset_union_right)
  rw [hun, setIntegral_union hdisj measurableSet_Icc hf_neg hf_pos]
  have hpos_eq : ∫ y' in Icc P.lo P.hi, f y' = ∫ y' in P.lo..P.hi, f y' := by
    rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
  have hneg_eq : ∫ y' in Icc (-P.hi) (-P.lo), f y' = ∫ y' in P.lo..P.hi, f (-y') := by
    have hcomp := intervalIntegral.integral_comp_neg (a := P.lo) (b := P.hi) f
    rw [hcomp, intervalIntegral.integral_of_le (by linarith : -P.hi ≤ -P.lo),
      setIntegral_congr_set Ioc_ae_eq_Icc]
  have hI1 : IntervalIntegrable f volume P.lo P.hi :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hf_pos
  have hI2 : IntervalIntegrable (fun y' => f (-y')) volume P.lo P.hi := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ?_
    have h1 : IntegrableOn (fun y' => f (-y')) ((fun y' : ℝ => -y') ⁻¹' Icc (-P.hi) (-P.lo)) :=
      hf_neg.comp_neg
    rwa [show ((fun y' : ℝ => -y') ⁻¹' Icc (-P.hi) (-P.lo)) = Icc P.lo P.hi by
      ext t; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩] at h1
  rw [hpos_eq, hneg_eq, add_comm, intervalIntegral.integral_add hI1 hI2]

/-- Young inequality: `|u|^{2/3} |v|^{1/3} ≤ √(u² + v²)`. -/
lemma rpow_mul_rpow_le_sqrt_add_sq (u v : ℝ) :
    |u| ^ (2 / 3 : ℝ) * |v| ^ (1 / 3 : ℝ) ≤ √(u ^ 2 + v ^ 2) := by
  have hy := Real.geom_mean_le_arith_mean2_weighted (show (0 : ℝ) ≤ 2 / 3 by norm_num)
    (show (0 : ℝ) ≤ 1 / 3 by norm_num) (sq_nonneg u) (sq_nonneg v) (by norm_num)
  have h1 : (u ^ 2) ^ (2 / 3 : ℝ) * (v ^ 2) ^ (1 / 3 : ℝ) ≤ u ^ 2 + v ^ 2 := by
    have : 2 / 3 * u ^ 2 + 1 / 3 * v ^ 2 ≤ u ^ 2 + v ^ 2 := by linarith [sq_nonneg u, sq_nonneg v]
    exact hy.trans this
  have hsq := Real.sqrt_le_sqrt h1
  refine le_trans (le_of_eq ?_) hsq
  rw [Real.sqrt_mul (rpow_nonneg (sq_nonneg u) _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← sq_abs u, ← sq_abs v, ← rpow_natCast |u| 2, ← rpow_natCast |v| 2,
    ← rpow_mul (abs_nonneg u), ← rpow_mul (abs_nonneg v),
    ← rpow_mul (abs_nonneg u), ← rpow_mul (abs_nonneg v)]
  norm_num

/-- `MemLp (fun y' => |y - y'|^{-1/3}) 2 (volume.restrict P.E)` for `y ∈ P.E`. -/
lemma memLp_abs_sub_neg_third_E {P : Profile} (hlo : 0 < P.lo) (hab : P.lo ≤ P.hi)
    {y : ℝ} (hy : y ∈ P.E) :
    MemLp (fun y' : ℝ => |y - y'| ^ (-(1 / 3 : ℝ))) 2 (volume.restrict P.E) := by
  have hsub : P.E ⊆ Icc (-P.hi) P.hi := fun t ht => abs_le.mp ht.2
  have hyI : y ∈ Icc (-P.hi) P.hi := hsub hy
  have hint := (WaveKernel.integral_abs_sub_rpow_le (by linarith : -P.hi ≤ P.hi) hyI).1.mono_set hsub
  have hm : AEStronglyMeasurable (fun y' : ℝ => |y - y'| ^ (-(1 / 3 : ℝ))) (volume.restrict P.E) := by
    have hmeas : Measurable (fun y' : ℝ => |y - y'| ^ (-(1 / 3 : ℝ))) :=
      ((measurable_const.sub measurable_id).abs).pow_const _
    exact hmeas.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  refine hint.congr_fun (fun y' _ => ?_) (measurableSet_profile_E hlo)
  dsimp only
  rcases eq_or_lt_of_le (abs_nonneg (y - y')) with h0 | hpos
  · rw [← h0, zero_rpow (by norm_num), zero_rpow (by norm_num), zero_pow (by norm_num)]
  · rw [← rpow_natCast (|y - y'| ^ (-(1 / 3 : ℝ))) 2, ← rpow_mul hpos.le]; norm_num

/-- Action of `dxT ϱ none lam P 0` on a pure trigonometric mode `k ≥ 1`. -/
theorem dxT_flat_trig (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {lam : ℝ} (hlam : 0 < lam) {k : ℕ} (hk : 1 ≤ k)
    {g_re g_im : ℝ → ℝ}
    (hg_re : MemLp g_re 2 (volume.restrict P.E))
    (hg_im : MemLp g_im 2 (volume.restrict P.E))
    (a : ℝ × ℝ) (ha : a.2 ∈ P.E) :
    dxT ϱ none lam P (fun _ => 0)
      (fun q => -(cos ((k : ℝ) * q.1) * g_re q.2) + sin ((k : ℝ) * q.1) * g_im q.2) a =
      (k : ℝ) * sin ((k : ℝ) * a.1) * (∫ y' in P.E, gker ((k : ℝ) * lam) (a.2 - y') * g_re y') +
      (k : ℝ) * cos ((k : ℝ) * a.1) * (∫ y' in P.E, gker ((k : ℝ) * lam) (a.2 - y') * g_im y') := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hab : P.lo ≤ P.hi := hP.lo_lt_hi.le
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set κ : ℝ := (k : ℝ) * lam
  have hκ : 0 < κ := mul_pos hk_pos hlam
  set y : ℝ := a.2
  set Q : ℝ × ℝ → ℝ := fun q => -(cos ((k : ℝ) * q.1) * g_re q.2) + sin ((k : ℝ) * q.1) * g_im q.2
  set μE : Measure ℝ := volume.restrict P.E
  have hmeasE : MeasurableSet P.E := measurableSet_profile_E hlo
  have hE_sub : P.E ⊆ Icc (-P.hi) P.hi := fun t ht => abs_le.mp ht.2
  have : IsFiniteMeasure μE := by
    have hlt : volume P.E < ⊤ := (measure_mono hE_sub).trans_lt measure_Icc_lt_top
    exact ⟨by simpa [μE] using hlt⟩
  -- For every `d > 0`, compute `Tcut ϱ d lam P 0 Q (x, y)` explicitly as `-(cos(k x)) A_d + sin(k x) B_d`
  let Kd : ℝ → ℝ → ℝ := fun d v => ∫ u : ℝ, Gcut ϱ d (u, v) * cos (κ * u)
  have hTcut_eq : ∀ d > 0, ∀ x : ℝ,
      Tcut ϱ d lam P (fun _ => 0) Q (x, y) =
        -(cos ((k : ℝ) * x) * (∫ y' in P.E, Kd d (y - y') * g_re y')) +
          sin ((k : ℝ) * x) * (∫ y' in P.E, Kd d (y - y') * g_im y') := by
    intro d hd x
    unfold Tcut
    simp only [add_zero, sub_zero]
    -- Establish joint integrability on `ℝ × P.E` via Young's inequality
    let F : ℝ → ℝ → ℝ := fun x' y' => Gcut ϱ d ((x - x') / lam, y - y') * Q (x', y') / lam
    have hG_meas : Measurable (fun p : ℝ × ℝ => Gcut ϱ d ((x - p.1) / lam, y - p.2)) := by
      unfold Gcut
      have hm1 : Measurable (fun p : ℝ × ℝ => (x - p.1) / lam) :=
        (measurable_const.sub measurable_fst).div_const lam
      have hm2 : Measurable (fun p : ℝ × ℝ => y - p.2) := measurable_const.sub measurable_snd
      exact ((ϱ.smooth.continuous.measurable.comp (hm1.div_const d)).mul
        (ϱ.smooth.continuous.measurable.comp (hm2.div_const d))).div
        (measurable_const.mul (Real.continuous_sqrt.measurable.comp
          ((hm1.pow_const 2).add (hm2.pow_const 2))))
    have hQ_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => Q p) (volume.prod μE) := by
      have hc : Measurable (fun p : ℝ × ℝ => cos ((k : ℝ) * p.1)) :=
        Real.continuous_cos.measurable.comp (measurable_const.mul measurable_fst)
      have hs : Measurable (fun p : ℝ × ℝ => sin ((k : ℝ) * p.1)) :=
        Real.continuous_sin.measurable.comp (measurable_const.mul measurable_fst)
      exact ((hc.aestronglyMeasurable.mul hg_re.aestronglyMeasurable.comp_snd).neg).add
        (hs.aestronglyMeasurable.mul hg_im.aestronglyMeasurable.comp_snd)
    have hF_meas : AEStronglyMeasurable (Function.uncurry F) (volume.prod μE) := by
      have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ =>
          Gcut ϱ d ((x - p.1) / lam, y - p.2) * Q p * lam⁻¹) (volume.prod μE) :=
        (hG_meas.aestronglyMeasurable.mul hQ_meas).mul aestronglyMeasurable_const
      refine h1.congr (Eventually.of_forall fun p => ?_)
      rcases p with ⟨x', y'⟩
      simp only [Function.uncurry, F, div_eq_mul_inv]
    -- Factorized dominating function `h1(x') * h2(y')`
    let h1 : ℝ → ℝ := fun x' =>
      (Icc (x - lam * d) (x + lam * d)).indicator (fun t => |(x - t) / lam| ^ (-(2 / 3 : ℝ))) x' /
        (2 * π * lam)
    let h2 : ℝ → ℝ := fun y' => |y - y'| ^ (-(1 / 3 : ℝ)) * (|g_re y'| + |g_im y'|)
    have hh1_int : Integrable h1 := by
      have hbase : IntegrableOn (fun t : ℝ => |x - t| ^ (-(2 / 3 : ℝ)))
          (Icc (x - lam * d) (x + lam * d)) :=
        (WaveKernel.integral_abs_sub_rpow_le (by nlinarith) ⟨by nlinarith, by nlinarith⟩).1
      have hbase' : IntegrableOn (fun t : ℝ => |(x - t) / lam| ^ (-(2 / 3 : ℝ)))
          (Icc (x - lam * d) (x + lam * d)) := by
        refine IntegrableOn.congr_fun (hbase.const_mul (lam ^ (2 / 3 : ℝ))) (fun t _ => ?_) measurableSet_Icc
        rw [abs_div, abs_of_pos hlam, div_rpow (abs_nonneg _) hlam.le,
          rpow_neg hlam.le, div_inv_eq_mul, mul_comm]
      exact (hbase'.integrable_indicator measurableSet_Icc).div_const (2 * π * lam)
    have hh2_int : Integrable h2 μE := by
      have hpow : MemLp (fun y' : ℝ => |y - y'| ^ (-(1 / 3 : ℝ))) 2 μE :=
        memLp_abs_sub_neg_third_E hlo hab ha
      have hgabs : MemLp (fun y' : ℝ => |g_re y'| + |g_im y'|) 2 μE := by
        have h1' : MemLp (fun y' => |g_re y'|) 2 μE := by simpa [Real.norm_eq_abs] using hg_re.norm
        have h2' : MemLp (fun y' => |g_im y'|) 2 μE := by simpa [Real.norm_eq_abs] using hg_im.norm
        exact h1'.add h2'
      exact hpow.integrable_mul hgabs
    have hF_int : Integrable (Function.uncurry F) (volume.prod μE) := by
      refine (hh1_int.mul_prod hh2_int).mono' hF_meas ?_
      have hne_x : ∀ᵐ x' : ℝ, x' ≠ x := by simp [ae_iff]
      have hne_y : ∀ᵐ y' ∂μE, y' ≠ y := ae_restrict_of_ae (by simp [ae_iff])
      have hne_prod : ∀ᵐ p : ℝ × ℝ ∂(volume.prod μE), p.1 ≠ x ∧ p.2 ≠ y := by
        rw [Measure.ae_prod_iff_ae_ae (by
          exact ((isClosed_singleton.preimage continuous_fst).isOpen_compl.measurableSet).inter
            ((isClosed_singleton.preimage continuous_snd).isOpen_compl.measurableSet))]
        filter_upwards [hne_x] with x' hx'
        filter_upwards [hne_y] with y' hy'
        exact ⟨hx', hy'⟩
      filter_upwards [hne_prod] with ⟨x', y'⟩ ⟨hx', hy'⟩
      dsimp only [Function.uncurry, F, h1, h2]
      have hQ_le : |Q (x', y')| ≤ |g_re y'| + |g_im y'| := by
        simp only [Q]
        calc |-(cos ((k : ℝ) * x') * g_re y') + sin ((k : ℝ) * x') * g_im y'|
            ≤ |-(cos ((k : ℝ) * x') * g_re y')| + |sin ((k : ℝ) * x') * g_im y'| := abs_add_le _ _
          _ = |cos ((k : ℝ) * x')| * |g_re y'| + |sin ((k : ℝ) * x')| * |g_im y'| := by
              rw [abs_neg, abs_mul, abs_mul]
          _ ≤ 1 * |g_re y'| + 1 * |g_im y'| :=
              add_le_add (mul_le_mul_of_nonneg_right (abs_cos_le_one _) (abs_nonneg _))
                (mul_le_mul_of_nonneg_right (abs_sin_le_one _) (abs_nonneg _))
          _ = |g_re y'| + |g_im y'| := by ring
      have hG_nn : 0 ≤ Gcut ϱ d ((x - x') / lam, y - y') := by
        unfold Gcut; exact div_nonneg (mul_nonneg (ϱ.range _).1 (ϱ.range _).1) (by positivity)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hlam, abs_of_nonneg hG_nn]
      by_cases hmem : x' ∈ Icc (x - lam * d) (x + lam * d)
      · rw [Set.indicator_of_mem hmem]
        have hu_ne : (x - x') / lam ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hx')) hlam.ne'
        have hv_ne : y - y' ≠ 0 := sub_ne_zero.mpr (Ne.symm hy')
        have hu_pos : 0 < |(x - x') / lam| := abs_pos.mpr hu_ne
        have hv_pos : 0 < |y - y'| := abs_pos.mpr hv_ne
        have hsq_low : |(x - x') / lam| ^ (2 / 3 : ℝ) * |y - y'| ^ (1 / 3 : ℝ) ≤
            √(((x - x') / lam) ^ 2 + (y - y') ^ 2) := rpow_mul_rpow_le_sqrt_add_sq _ _
        have hG_le : Gcut ϱ d ((x - x') / lam, y - y') ≤
            |(x - x') / lam| ^ (-(2 / 3 : ℝ)) * |y - y'| ^ (-(1 / 3 : ℝ)) / (2 * π) := by
          unfold Gcut
          have hnum : ϱ.toFun ((x - x') / lam / d) * ϱ.toFun ((y - y') / d) ≤ 1 := by
            calc ϱ.toFun _ * ϱ.toFun _ ≤ 1 * 1 :=
                  mul_le_mul (ϱ.range _).2 (ϱ.range _).2 (ϱ.range _).1 zero_le_one
              _ = 1 := one_mul 1
          have hden_pos : 0 < 2 * π * (|(x - x') / lam| ^ (2 / 3 : ℝ) * |y - y'| ^ (1 / 3 : ℝ)) := by
            positivity
          calc ϱ.toFun ((x - x') / lam / d) * ϱ.toFun ((y - y') / d) /
                (2 * π * √(((x - x') / lam) ^ 2 + (y - y') ^ 2))
              ≤ 1 / (2 * π * (|(x - x') / lam| ^ (2 / 3 : ℝ) * |y - y'| ^ (1 / 3 : ℝ))) :=
                div_le_div₀ zero_le_one hnum hden_pos (mul_le_mul_of_nonneg_left hsq_low (by positivity))
            _ = |(x - x') / lam| ^ (-(2 / 3 : ℝ)) * |y - y'| ^ (-(1 / 3 : ℝ)) / (2 * π) := by
                rw [rpow_neg hu_pos.le, rpow_neg hv_pos.le]; field_simp
        calc Gcut ϱ d ((x - x') / lam, y - y') * |Q (x', y')| / lam
            ≤ (|(x - x') / lam| ^ (-(2 / 3 : ℝ)) * |y - y'| ^ (-(1 / 3 : ℝ)) / (2 * π)) *
                (|g_re y'| + |g_im y'|) / lam := by
              gcongr
          _ = |(x - x') / lam| ^ (-(2 / 3 : ℝ)) / (2 * π * lam) *
                (|y - y'| ^ (-(1 / 3 : ℝ)) * (|g_re y'| + |g_im y'|)) := by ring
      · rw [Set.indicator_of_notMem hmem, zero_div, zero_mul]
        obtain ⟨r, hr1, hsupp⟩ := ϱ.support
        have hgt : d < |(x - x') / lam| := by
          rw [abs_div, abs_of_pos hlam, lt_div_iff₀ hlam]
          simp only [mem_Icc, not_and_or, not_le] at hmem
          rcases hmem with h | h
          · rw [abs_of_pos (by nlinarith)]; linarith
          · rw [abs_of_neg (by nlinarith)]; linarith
        have h0 : ϱ.toFun ((x - x') / lam / d) = 0 := by
          apply hsupp
          rw [abs_div, abs_of_pos hd, le_div_iff₀ hd]; nlinarith
        unfold Gcut; rw [h0]; simp
    -- Swap the integrals by Fubini
    change ∫ x', ∫ y', F x' y' ∂μE = _
    rw [integral_integral_swap hF_int]
    -- Compute the inner `x'` integral for a.e. `y' ∈ P.E` (namely `y' ≠ y`)
    have hinner : ∀ᵐ y' ∂μE, ∫ x' : ℝ, F x' y' =
        -(cos ((k : ℝ) * x) * (Kd d (y - y') * g_re y')) +
          sin ((k : ℝ) * x) * (Kd d (y - y') * g_im y') := by
      have hne_y : ∀ᵐ y' ∂μE, y' ≠ y := ae_restrict_of_ae (by simp [ae_iff])
      filter_upwards [hne_y] with y' hy'
      have hv_ne : y - y' ≠ 0 := sub_ne_zero.mpr (Ne.symm hy')
      -- Change variables `u = (x - x') / lam`, i.e., `x' = x - lam * u`
      have hcov : ∫ x' : ℝ, F x' y' =
          ∫ u : ℝ, Gcut ϱ d (u, y - y') * Q (x - lam * u, y') := by
        have hsub1 := integral_sub_left_eq_self
          (fun t => Gcut ϱ d (t / lam, y - y') * Q (x - t, y') / lam) volume x
        have hsub2 := Measure.integral_comp_mul_left
          (g := fun t => Gcut ϱ d (t / lam, y - y') * Q (x - t, y') / lam) lam
        simp only [sub_sub_cancel] at hsub1
        rw [abs_of_pos (inv_pos.mpr hlam), smul_eq_mul] at hsub2
        have h2 : ∫ u : ℝ, Gcut ϱ d (u, y - y') * Q (x - lam * u, y') =
            lam * ∫ u : ℝ, Gcut ϱ d (lam * u / lam, y - y') * Q (x - lam * u, y') / lam := by
          rw [← integral_const_mul]
          congr 1; funext u
          rw [mul_div_cancel_left₀ _ hlam.ne', mul_div_cancel₀ _ hlam.ne']
        rw [h2, hsub2, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul, ← hsub1]
      rw [hcov]
      -- `Gcut ϱ d (·, y - y')` is integrable (continuous + compactly supported) and even
      have hG_cont : Continuous (fun u : ℝ => Gcut ϱ d (u, y - y')) := by
        simp only [Gcut]
        have hv2 : 0 < (y - y') ^ 2 := sq_pos_of_ne_zero hv_ne
        exact ((ϱ.smooth.continuous.comp (continuous_id.div_const d)).mul continuous_const).div
          (continuous_const.mul (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)))
          (fun u => ne_of_gt (mul_pos (by positivity : (0 : ℝ) < 2 * π)
            (sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg u) hv2))))
      have hG_int : Integrable (fun u : ℝ => Gcut ϱ d (u, y - y')) := by
        obtain ⟨r, hr1, hsupp⟩ := ϱ.support
        refine (hG_cont.integrableOn_Icc (a := -d) (b := d)).integrable_of_forall_notMem_eq_zero ?_
        intro u hu
        have hgt : d < |u| := by
          simp only [mem_Icc, not_and_or, not_le] at hu
          rcases hu with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; exact h
        have h0 : ϱ.toFun (u / d) = 0 := by
          apply hsupp; rw [abs_div, abs_of_pos hd, le_div_iff₀ hd]; nlinarith
        unfold Gcut; rw [h0]; simp
      have hG_cos_int : Integrable (fun u : ℝ => Gcut ϱ d (u, y - y') * cos (κ * u)) :=
        hG_int.mono' (hG_cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
          (Eventually.of_forall fun u => by
            have hnn : 0 ≤ Gcut ϱ d (u, y - y') := by
              unfold Gcut; exact div_nonneg (mul_nonneg (ϱ.range _).1 (ϱ.range _).1) (by positivity)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
            calc Gcut ϱ d (u, y - y') * |cos (κ * u)| ≤ Gcut ϱ d (u, y - y') * 1 :=
                  mul_le_mul_of_nonneg_left (abs_cos_le_one _) hnn
              _ = Gcut ϱ d (u, y - y') := mul_one _)
      have hG_sin_int : Integrable (fun u : ℝ => Gcut ϱ d (u, y - y') * sin (κ * u)) :=
        hG_int.mono' (hG_cont.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
          (Eventually.of_forall fun u => by
            have hnn : 0 ≤ Gcut ϱ d (u, y - y') := by
              unfold Gcut; exact div_nonneg (mul_nonneg (ϱ.range _).1 (ϱ.range _).1) (by positivity)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
            calc Gcut ϱ d (u, y - y') * |sin (κ * u)| ≤ Gcut ϱ d (u, y - y') * 1 :=
                  mul_le_mul_of_nonneg_left (abs_sin_le_one _) hnn
              _ = Gcut ϱ d (u, y - y') := mul_one _)
      have hsin_zero : ∫ u : ℝ, Gcut ϱ d (u, y - y') * sin (κ * u) = 0 := by
        have hodd := integral_neg_eq_self (fun u : ℝ => Gcut ϱ d (u, y - y') * sin (κ * u)) volume
        have hneg_eq : (fun u : ℝ => Gcut ϱ d (-u, y - y') * sin (κ * -u)) =
            fun u => -(Gcut ϱ d (u, y - y') * sin (κ * u)) := by
          funext u
          have hGe : Gcut ϱ d (-u, y - y') = Gcut ϱ d (u, y - y') := by
            unfold Gcut; rw [neg_div, ϱ.even, neg_sq]
          rw [hGe, mul_neg, sin_neg]; ring
        rw [hneg_eq, integral_neg] at hodd
        linarith
      -- Expand `Q(x - lam * u, y')` in `cos(κ u)` and `sin(κ u)`
      have hexp : (fun u : ℝ => Gcut ϱ d (u, y - y') * Q (x - lam * u, y')) =
          fun u => (-(cos ((k : ℝ) * x) * g_re y') + sin ((k : ℝ) * x) * g_im y') *
              (Gcut ϱ d (u, y - y') * cos (κ * u)) +
            (-(sin ((k : ℝ) * x) * g_re y') - cos ((k : ℝ) * x) * g_im y') *
              (Gcut ϱ d (u, y - y') * sin (κ * u)) := by
        funext u
        have harg : (k : ℝ) * (x - lam * u) = (k : ℝ) * x - κ * u := by simp only [κ]; ring
        simp only [Q, harg, Real.cos_sub, Real.sin_sub]
        ring
      rw [hexp, integral_add (hG_cos_int.const_mul _) (hG_sin_int.const_mul _),
        integral_const_mul, integral_const_mul, hsin_zero, mul_zero, add_zero]
      simp only [Kd]; ring
    rw [integral_congr_ae hinner]
    -- `y' ↦ Kd d (y - y') * g_re y'` and `g_im` are integrable on `P.E` (from `Gcut_cosine_bound` or `F`)
    have hKd_int : ∀ (g : ℝ → ℝ), MemLp g 2 μE → Integrable (fun y' => Kd d (y - y') * g y') μE := by
      intro g hg
      -- Bound `|Kd d (y - y')| ≤ C_d * |y - y'|^{-1/3}` directly from Young's inequality!
      have hbound_u : IntegrableOn (fun u : ℝ => |u| ^ (-(2 / 3 : ℝ))) (Icc (-d) d) := by
        have h0 := (WaveKernel.integral_abs_sub_rpow_le (y := 0)
          (by linarith : -d ≤ d) ⟨by linarith, by linarith⟩).1
        refine h0.congr_fun (fun u _ => ?_) measurableSet_Icc
        simp
      set Id := (2 * π)⁻¹ * ∫ u in Icc (-d) d, |u| ^ (-(2 / 3 : ℝ))
      have hKd_le : ∀ᵐ y' ∂μE, |Kd d (y - y')| ≤ Id * |y - y'| ^ (-(1 / 3 : ℝ)) := by
        filter_upwards [ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ y' : ℝ, y' ≠ y)] with y' hy'
        have hv_ne : y - y' ≠ 0 := sub_ne_zero.mpr (Ne.symm hy')
        have hv_pos : 0 < |y - y'| := abs_pos.mpr hv_ne
        have hv2 : 0 < (y - y') ^ 2 := sq_pos_of_ne_zero hv_ne
        let gdom : ℝ → ℝ := (Icc (-d) d).indicator
          (fun u => (2 * π)⁻¹ * |y - y'| ^ (-(1 / 3 : ℝ)) * |u| ^ (-(2 / 3 : ℝ)))
        have hgdom_int : Integrable gdom :=
          IntegrableOn.integrable_indicator (hbound_u.const_mul _) measurableSet_Icc
        have hG_cont : Continuous (fun u : ℝ => Gcut ϱ d (u, y - y') * cos (κ * u)) := by
          simp only [Gcut]
          exact (((ϱ.smooth.continuous.comp (continuous_id.div_const d)).mul continuous_const).div
            (continuous_const.mul (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)))
            (fun u => ne_of_gt (mul_pos (by positivity : (0 : ℝ) < 2 * π)
              (sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg u) hv2))))).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id))
        have hpw : ∀ᵐ u : ℝ, |Gcut ϱ d (u, y - y') * cos (κ * u)| ≤ gdom u := by
          filter_upwards [(by simp [ae_iff] : ∀ᵐ u : ℝ, u ≠ 0)] with u hu
          have hu_pos : 0 < |u| := abs_pos.mpr hu
          have hnn : 0 ≤ Gcut ϱ d (u, y - y') := by
            unfold Gcut; exact div_nonneg (mul_nonneg (ϱ.range _).1 (ϱ.range _).1) (by positivity)
          rw [abs_mul, abs_of_nonneg hnn]
          by_cases hmem : u ∈ Icc (-d) d
          · simp only [gdom, Set.indicator_of_mem hmem]
            have hsq := rpow_mul_rpow_le_sqrt_add_sq u (y - y')
            have hnum : ϱ.toFun (u / d) * ϱ.toFun ((y - y') / d) ≤ 1 := by
              calc _ ≤ 1 * 1 := mul_le_mul (ϱ.range _).2 (ϱ.range _).2 (ϱ.range _).1 zero_le_one
                _ = 1 := one_mul 1
            have hG_le : Gcut ϱ d (u, y - y') ≤
                (2 * π)⁻¹ * |y - y'| ^ (-(1 / 3 : ℝ)) * |u| ^ (-(2 / 3 : ℝ)) := by
              unfold Gcut
              have hden : 0 < 2 * π * (|u| ^ (2 / 3 : ℝ) * |y - y'| ^ (1 / 3 : ℝ)) := by positivity
              calc ϱ.toFun (u / d) * ϱ.toFun ((y - y') / d) / (2 * π * √(u ^ 2 + (y - y') ^ 2))
                  ≤ 1 / (2 * π * (|u| ^ (2 / 3 : ℝ) * |y - y'| ^ (1 / 3 : ℝ))) :=
                    div_le_div₀ zero_le_one hnum hden (mul_le_mul_of_nonneg_left hsq (by positivity))
                _ = (2 * π)⁻¹ * |y - y'| ^ (-(1 / 3 : ℝ)) * |u| ^ (-(2 / 3 : ℝ)) := by
                    rw [rpow_neg hu_pos.le, rpow_neg hv_pos.le]; field_simp
            calc Gcut ϱ d (u, y - y') * |cos (κ * u)| ≤ Gcut ϱ d (u, y - y') * 1 :=
                  mul_le_mul_of_nonneg_left (abs_cos_le_one _) hnn
              _ = Gcut ϱ d (u, y - y') := mul_one _
              _ ≤ _ := hG_le
          · simp only [gdom, Set.indicator_of_notMem hmem]
            obtain ⟨r, hr1, hsupp⟩ := ϱ.support
            have hgt : d < |u| := by
              simp only [mem_Icc, not_and_or, not_le] at hmem
              rcases hmem with h | h
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; exact h
            have h0 : ϱ.toFun (u / d) = 0 := by
              apply hsupp; rw [abs_div, abs_of_pos hd, le_div_iff₀ hd]; nlinarith
            unfold Gcut; rw [h0]; simp
        have hint_u : Integrable (fun u : ℝ => Gcut ϱ d (u, y - y') * cos (κ * u)) :=
          hgdom_int.mono' hG_cont.aestronglyMeasurable (by
            filter_upwards [hpw] with u hu; rw [Real.norm_eq_abs]; exact hu)
        calc |Kd d (y - y')| ≤ ∫ u : ℝ, |Gcut ϱ d (u, y - y') * cos (κ * u)| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ u : ℝ, gdom u := integral_mono_ae hint_u.abs hgdom_int hpw
          _ = Id * |y - y'| ^ (-(1 / 3 : ℝ)) := by
              simp only [gdom, integral_indicator measurableSet_Icc, integral_const_mul, Id]
              ring
      have hKd_meas : Measurable (fun y' : ℝ => Kd d (y - y')) := by
        have hm : StronglyMeasurable (fun p : ℝ × ℝ => Gcut ϱ d (p.2, y - p.1) * cos (κ * p.2)) := by
          refine Measurable.stronglyMeasurable ?_
          unfold Gcut
          exact (((ϱ.smooth.continuous.measurable.comp (measurable_snd.div_const d)).mul
            (ϱ.smooth.continuous.measurable.comp ((measurable_const.sub measurable_fst).div_const d))).div
            (measurable_const.mul (Real.continuous_sqrt.measurable.comp
              ((measurable_snd.pow_const 2).add ((measurable_const.sub measurable_fst).pow_const 2))))).mul
            (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_snd))
        exact (hm.integral_prod_right' (ν := volume)).measurable
      have hdom_g : Integrable (fun y' : ℝ => (Id * |y - y'| ^ (-(1 / 3 : ℝ))) * |g y'|) μE :=
        ((memLp_abs_sub_neg_third_E hlo hab ha).const_mul Id).integrable_mul
          (by simpa [Real.norm_eq_abs] using hg.norm)
      refine hdom_g.mono' (hKd_meas.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
      filter_upwards [hKd_le] with y' hy'
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hy' (abs_nonneg _)
    have hI1 : Integrable (fun y' => -(cos ((k : ℝ) * x) * (Kd d (y - y') * g_re y'))) μE :=
      ((hKd_int g_re hg_re).const_mul (cos ((k : ℝ) * x))).neg
    have hI2 : Integrable (fun y' => sin ((k : ℝ) * x) * (Kd d (y - y') * g_im y')) μE :=
      (hKd_int g_im hg_im).const_mul (sin ((k : ℝ) * x))
    rw [integral_add hI1 hI2, integral_neg, integral_const_mul, integral_const_mul]
  -- Differentiate in `x` at `a.1` for every `d > 0`
  have hderiv_eq : ∀ d > 0,
      deriv (fun x => Tcut ϱ d lam P (fun _ => 0) Q (x, y)) a.1 =
        (k : ℝ) * sin ((k : ℝ) * a.1) * (∫ y' in P.E, Kd d (y - y') * g_re y') +
        (k : ℝ) * cos ((k : ℝ) * a.1) * (∫ y' in P.E, Kd d (y - y') * g_im y') := by
    intro d hd
    have hfn : (fun x => Tcut ϱ d lam P (fun _ => 0) Q (x, y)) =
        fun x => -(cos ((k : ℝ) * x) * (∫ y' in P.E, Kd d (y - y') * g_re y')) +
          sin ((k : ℝ) * x) * (∫ y' in P.E, Kd d (y - y') * g_im y') :=
      funext (hTcut_eq d hd)
    rw [hfn]
    have h1 : HasDerivAt (fun x => cos ((k : ℝ) * x)) (-(sin ((k : ℝ) * a.1) * (k : ℝ))) a.1 := by
      have h := (hasDerivAt_id a.1).const_mul (k : ℝ)
      simpa [id_eq, mul_one] using h.cos
    have h2 : HasDerivAt (fun x => sin ((k : ℝ) * x)) (cos ((k : ℝ) * a.1) * (k : ℝ)) a.1 := by
      have h := (hasDerivAt_id a.1).const_mul (k : ℝ)
      simpa [id_eq, mul_one] using h.sin
    have htot : HasDerivAt
        (fun x => -(cos ((k : ℝ) * x) * ∫ y' in P.E, Kd d (y - y') * g_re y') +
          sin ((k : ℝ) * x) * ∫ y' in P.E, Kd d (y - y') * g_im y')
        (-(-(sin ((k : ℝ) * a.1) * (k : ℝ)) * ∫ y' in P.E, Kd d (y - y') * g_re y') +
          cos ((k : ℝ) * a.1) * (k : ℝ) * ∫ y' in P.E, Kd d (y - y') * g_im y') a.1 :=
      ((h1.mul_const (∫ y' in P.E, Kd d (y - y') * g_re y')).neg).add
        (h2.mul_const (∫ y' in P.E, Kd d (y - y') * g_im y'))
    rw [htot.deriv]; ring
  -- Pass to `d → ∞` via Dominated Convergence on `P.E`
  obtain ⟨C0, C1, hC0, hC1, hKbdd⟩ := Gcut_cosine_bound ϱ hκ
  have htend_comp : ∀ (g : ℝ → ℝ), MemLp g 2 μE →
      Tendsto (fun d : ℝ => ∫ y' in P.E, Kd d (y - y') * g y') atTop
        (𝓝 (∫ y' in P.E, gker κ (y - y') * g y')) := by
    intro g hg
    have hdom_g : Integrable (fun y' : ℝ => (C0 + C1 * |y - y'| ^ (-(1 / 3 : ℝ))) * |g y'|) μE :=
      ((memLp_const C0).add ((memLp_abs_sub_neg_third_E hlo hab ha).const_mul C1)).integrable_mul
        (by simpa [Real.norm_eq_abs] using hg.norm)
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun y' => (C0 + C1 * |y - y'| ^ (-(1 / 3 : ℝ))) * |g y'|) ?_ ?_ hdom_g ?_
    · refine Eventually.of_forall fun d => ?_
      have hKd_meas : Measurable (fun y' : ℝ => Kd d (y - y')) := by
        have hm : StronglyMeasurable (fun p : ℝ × ℝ => Gcut ϱ d (p.2, y - p.1) * cos (κ * p.2)) := by
          refine Measurable.stronglyMeasurable ?_
          unfold Gcut
          exact (((ϱ.smooth.continuous.measurable.comp (measurable_snd.div_const d)).mul
            (ϱ.smooth.continuous.measurable.comp ((measurable_const.sub measurable_fst).div_const d))).div
            (measurable_const.mul (Real.continuous_sqrt.measurable.comp
              ((measurable_snd.pow_const 2).add ((measurable_const.sub measurable_fst).pow_const 2))))).mul
            (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_snd))
        exact (hm.integral_prod_right' (ν := volume)).measurable
      exact hKd_meas.aestronglyMeasurable.mul hg.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (max 1 (4 * P.hi))] with d hd
      have hd1 : 1 ≤ d := (le_max_left _ _).trans hd
      have hd4 : 4 * P.hi ≤ d := (le_max_right _ _).trans hd
      filter_upwards [ae_restrict_mem hmeasE,
        ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ y' : ℝ, y' ≠ y)] with y' hy' hne
      have hv_ne : y - y' ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hvd : |y - y'| ≤ d / 2 := by
        have h1 : |y - y'| ≤ |y| + |y'| := by
          simpa [sub_eq_add_neg, abs_neg] using abs_add_le y (-y')
        linarith [ha.2, hy'.2]
      have hle := hKbdd d (y - y') hd1 hv_ne hvd
      have hC0d : C0 / d ≤ C0 := div_le_self hC0.le hd1
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    · filter_upwards [ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ y' : ℝ, y' ≠ y)] with y' hne
      have hv_ne : y - y' ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      exact (Gcut_cosine_tendsto ϱ hκ hv_ne).mul_const (g y')
  have hlim : Tendsto (fun d : ℝ => deriv (fun x => Tcut ϱ d lam P (fun _ => 0) Q (x, y)) a.1) atTop
      (𝓝 ((k : ℝ) * sin ((k : ℝ) * a.1) * (∫ y' in P.E, gker κ (y - y') * g_re y') +
        (k : ℝ) * cos ((k : ℝ) * a.1) * (∫ y' in P.E, gker κ (y - y') * g_im y'))) := by
    have hcomb := ((htend_comp g_re hg_re).const_mul ((k : ℝ) * sin ((k : ℝ) * a.1))).add
      ((htend_comp g_im hg_im).const_mul ((k : ℝ) * cos ((k : ℝ) * a.1)))
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
    exact (hderiv_eq d hd).symm
  exact hlim.limUnder_eq

end SQG.WaveCosine

