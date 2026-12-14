/-
1D periodic Fourier-Sobolev spaces `H^s(𝕋)` (`𝕋 = ℝ / 2πℤ`) and the `1`-derivative gain
of `gkerT κ * ·`, used for `Z1_bounds`, `Z1_bounds_torus`, and Lemma 8.1 (`series` / `series_torus`)
in `Sqg/Strip/Wave.lean`.
-/
import Mathlib

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.WaveFourier

lemma neg_pi_lt_pi : -π < π := by linarith [pi_pos]

lemma two_pi_eq_sub : π - (-π) = 2 * π := by ring

/-- The `n`-th Fourier coefficient on `[-π, π]`:
`fcoeff f n = (2π)⁻¹ ∫_{-π}^π f(y) e^{-i n y} dy`. -/
def fcoeff (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ y in (-π)..π, f y * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))

lemma fourier_neg_eq_cexp (n : ℤ) (y : ℝ) :
    (AddCircle.fourier (T := π - (-π)) (-n) (y : AddCircle (π - (-π))) : ℂ) =
      Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)) := by
  rw [AddCircle.fourier_coe_apply]
  congr 1
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hsub : ((π - (-π) : ℝ) : ℂ) = 2 * (π : ℂ) := by push_cast; ring
  rw [hsub]
  push_cast
  field_simp

lemma fourier_pos_eq_cexp (n : ℤ) (y : ℝ) :
    (AddCircle.fourier (T := π - (-π)) n (y : AddCircle (π - (-π))) : ℂ) =
      Complex.exp (Complex.I * (n : ℂ) * (y : ℂ)) := by
  have h := fourier_neg_eq_cexp (-n) y
  simpa using h

/-- `fcoeff f n` agrees with Mathlib's `AddCircle.fourierCoeffOn neg_pi_lt_pi f n`. -/
lemma fcoeff_eq_fourierCoeffOn (f : ℝ → ℂ) (n : ℤ) :
    fcoeff f n = AddCircle.fourierCoeffOn neg_pi_lt_pi f n := by
  rw [AddCircle.fourierCoeffOn_eq_integral]
  unfold fcoeff
  have hsub : π - (-π) = 2 * π := by ring
  rw [Complex.real_smul]
  have h1 : ((1 / (π - -π) : ℝ) : ℂ) = (2 * π : ℂ)⁻¹ := by
    rw [hsub]; push_cast; rw [one_div]
  rw [h1]
  congr 1
  refine intervalIntegral.integral_congr fun y _ => ?_
  rw [smul_eq_mul, fourier_neg_eq_cexp, mul_comm]

lemma fcoeff_congr_ae {f g : ℝ → ℂ} (h : f =ᵐ[volume.restrict (Icc (-π) π)] g) (n : ℤ) :
    fcoeff f n = fcoeff g n := by
  unfold fcoeff
  congr 1
  rw [intervalIntegral.integral_of_le neg_pi_lt_pi.le,
    intervalIntegral.integral_of_le neg_pi_lt_pi.le,
    setIntegral_congr_set Ioc_ae_eq_Icc, setIntegral_congr_set Ioc_ae_eq_Icc]
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

lemma fcoeff_add {f g : ℝ → ℂ}
    (hf : IntervalIntegrable f volume (-π) π) (hg : IntervalIntegrable g volume (-π) π) (n : ℤ) :
    fcoeff (fun y => f y + g y) n = fcoeff f n + fcoeff g n := by
  unfold fcoeff
  have hcont : Continuous (fun y : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))) := by
    fun_prop
  have hf' : IntervalIntegrable (fun y => f y * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)))
      volume (-π) π := hf.mul_continuousOn hcont.continuousOn
  have hg' : IntervalIntegrable (fun y => g y * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)))
      volume (-π) π := hg.mul_continuousOn hcont.continuousOn
  have hfn : (fun y => (f y + g y) * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))) =
      fun y => f y * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)) +
        g y * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)) := by funext y; ring
  rw [hfn, intervalIntegral.integral_add hf' hg', mul_add]

lemma fcoeff_sub {f g : ℝ → ℂ}
    (hf : IntervalIntegrable f volume (-π) π) (hg : IntervalIntegrable g volume (-π) π) (n : ℤ) :
    fcoeff (fun y => f y - g y) n = fcoeff f n - fcoeff g n := by
  unfold fcoeff
  have hcont : Continuous (fun y : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))) := by
    fun_prop
  have hf' : IntervalIntegrable (fun y => f y * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)))
      volume (-π) π := hf.mul_continuousOn hcont.continuousOn
  have hg' : IntervalIntegrable (fun y => g y * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)))
      volume (-π) π := hg.mul_continuousOn hcont.continuousOn
  have hfn : (fun y => (f y - g y) * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))) =
      fun y => f y * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)) -
        g y * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)) := by funext y; ring
  rw [hfn, intervalIntegral.integral_sub hf' hg', mul_sub]

lemma fcoeff_const_mul (c : ℂ) (f : ℝ → ℂ) (n : ℤ) :
    fcoeff (fun y => c * f y) n = c * fcoeff f n := by
  unfold fcoeff
  have hfn : (fun y => c * f y * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))) =
      fun y => c * (f y * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))) := by funext y; ring
  rw [hfn, intervalIntegral.integral_const_mul]
  ring

/-- Parseval's identity for `fcoeff`. -/
theorem hasSum_sq_fcoeff {f : ℝ → ℂ} (hL2 : MemLp f 2 (volume.restrict (Icc (-π) π))) :
    HasSum (fun n : ℤ => ‖fcoeff f n‖ ^ 2) ((2 * π)⁻¹ * ∫ y in (-π)..π, ‖f y‖ ^ 2) := by
  have hL2' : MemLp f 2 (volume.restrict (Ioc (-π) π)) :=
    hL2.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have h := AddCircle.hasSum_sq_fourierCoeffOn neg_pi_lt_pi hL2'
  simp only [two_pi_eq_sub, smul_eq_mul] at h
  simpa only [fcoeff_eq_fourierCoeffOn] using h

/-- Pointwise Fourier inversion for continuous `2π`-periodic functions with summable `fcoeff`. -/
theorem hasSum_fourier_of_summable {f : ℝ → ℂ} (hcont : Continuous f)
    (hper : Function.Periodic f (2 * π)) (hsum : Summable (fcoeff f)) (y : ℝ) :
    HasSum (fun n : ℤ => fcoeff f n * Complex.exp (Complex.I * (n : ℂ) * (y : ℂ))) (f y) := by
  have hT : 0 < π - (-π) := by linarith [pi_pos]
  have : Fact (0 < π - (-π)) := ⟨hT⟩
  have hper' : Function.Periodic f (π - (-π)) := by rwa [show π - (-π) = 2 * π by ring]
  let F : C(AddCircle (π - (-π)), ℂ) := ⟨hper'.lift, hcont.quotient_liftOn' _⟩
  have hF_apply : ∀ t : ℝ, F (t : AddCircle (π - (-π))) = f t := fun _ => rfl
  have hF_coeff : ∀ n : ℤ, AddCircle.fourierCoeff (⇑F) n = fcoeff f n := by
    intro n
    rw [fcoeff_eq_fourierCoeffOn, AddCircle.fourierCoeffOn_eq_integral,
      AddCircle.fourierCoeff_eq_intervalIntegral (⇑F) n (-π)]
    rw [show -π + (π - -π) = π by ring]
    simp only [hF_apply]
  have hsumF : Summable (AddCircle.fourierCoeff (⇑F)) := by
    rwa [show AddCircle.fourierCoeff (⇑F) = fcoeff f from funext hF_coeff]
  have h := AddCircle.hasSum_fourier_series_apply_of_summable hsumF (y : AddCircle (π - (-π)))
  rw [hF_apply y] at h
  refine h.congr_fun fun n => ?_
  rw [hF_coeff n, smul_eq_mul, fourier_pos_eq_cexp]

/-! ### Integration by parts and Fourier decay of smooth `2π`-periodic functions -/

lemma norm_cexp_neg_I_mul (n : ℤ) (y : ℝ) :
    ‖Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))‖ = 1 := by
  have h : -Complex.I * (n : ℂ) * (y : ℂ) = ((-(n : ℝ) * y : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma norm_cexp_I_mul (n : ℤ) (y : ℝ) :
    ‖Complex.exp (Complex.I * (n : ℂ) * (y : ℂ))‖ = 1 := by
  have h : Complex.I * (n : ℂ) * (y : ℂ) = (((n : ℝ) * y : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- One integration by parts: `fcoeff (deriv f) n = i n * fcoeff f n` for `2π`-periodic `C¹` `f`. -/
lemma fcoeff_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hper : Function.Periodic f (2 * π)) (n : ℤ) :
    fcoeff (deriv f) n = Complex.I * (n : ℂ) * fcoeff f n := by
  unfold fcoeff
  have hf_d : ∀ y ∈ uIcc (-π) π, HasDerivAt f (deriv f y) y := fun y _ =>
    (hf.differentiable (by simp) y).hasDerivAt
  have he_d : ∀ y ∈ uIcc (-π) π,
      HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)))
        ((-Complex.I * (n : ℂ)) * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))) y := fun y _ => by
    have h1 : HasDerivAt (fun t : ℝ => (-Complex.I * (n : ℂ)) * (t : ℂ)) (-Complex.I * (n : ℂ)) y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (-Complex.I * (n : ℂ))
    simpa [mul_comm] using h1.cexp
  have hcont_f' : IntervalIntegrable (deriv f) volume (-π) π :=
    (hf.continuous_deriv (by simp)).intervalIntegrable _ _
  have hcont_e' : IntervalIntegrable
      (fun y : ℝ => (-Complex.I * (n : ℂ)) * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)))
      volume (-π) π := by
    refine Continuous.intervalIntegrable ?_ _ _
    fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf_d he_d hcont_f' hcont_e'
  have hbdry : f π * Complex.exp (-Complex.I * (n : ℂ) * (π : ℂ)) -
      f (-π) * Complex.exp (-Complex.I * (n : ℂ) * ((-π : ℝ) : ℂ)) = 0 := by
    have hf_eq : f π = f (-π) := by
      have := hper (-π)
      rwa [show -π + 2 * π = π by ring] at this
    have he_eq : Complex.exp (-Complex.I * (n : ℂ) * (π : ℂ)) =
        Complex.exp (-Complex.I * (n : ℂ) * ((-π : ℝ) : ℂ)) := by
      rw [show -Complex.I * (n : ℂ) * (π : ℂ) =
        -Complex.I * (n : ℂ) * ((-π : ℝ) : ℂ) + (-n : ℤ) * (2 * π * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hf_eq, he_eq, sub_self]
  rw [hbdry, zero_sub] at hibp
  have hfn : (fun y => f y * ((-Complex.I * (n : ℂ)) * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)))) =
      fun y => (-Complex.I * (n : ℂ)) * (f y * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))) := by
    funext y; ring
  rw [hfn, intervalIntegral.integral_const_mul] at hibp
  have heq_int : ∫ y in (-π)..π, deriv f y * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)) =
      Complex.I * (n : ℂ) * ∫ y in (-π)..π, f y * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)) := by
    have h1 := congrArg Neg.neg hibp
    simp only [neg_neg] at h1
    rw [← h1]; ring
  rw [heq_int]; ring

lemma periodic_deriv {f : ℝ → ℂ} (hper : Function.Periodic f (2 * π)) :
    Function.Periodic (deriv f) (2 * π) := by
  intro y
  have heq : (fun t => f (t + 2 * π)) = f := funext hper
  have h := deriv_comp_add_const f (2 * π) y
  rw [heq] at h
  exact h.symm

lemma periodic_iteratedDeriv {f : ℝ → ℂ} (hper : Function.Periodic f (2 * π)) (k : ℕ) :
    Function.Periodic (iteratedDeriv k f) (2 * π) := by
  induction k with
  | zero => simpa using hper
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact periodic_deriv ih

lemma contDiff_iteratedDeriv_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) : ∀ {f : ℝ → E}, ContDiff ℝ (k + 1 : ℕ) f → ContDiff ℝ 1 (iteratedDeriv k f) := by
  induction k with
  | zero => intro f hf; simpa using hf
  | succ k ih =>
    intro f hf
    rw [iteratedDeriv_succ']
    have hd : ContDiff ℝ (k + 1 : ℕ) (deriv f) := by
      have h1 : ContDiff ℝ (((k + 1 : ℕ) : ℕ) + 1 : ℕ∞) f := by exact_mod_cast hf
      exact (contDiff_succ_iff_deriv.mp h1).2.2
    exact ih hd

lemma fcoeff_iteratedDeriv {f : ℝ → ℂ} (hper : Function.Periodic f (2 * π)) :
    ∀ k : ℕ, ContDiff ℝ k f → ∀ n : ℤ,
      fcoeff (iteratedDeriv k f) n = (Complex.I * (n : ℂ)) ^ k * fcoeff f n := by
  intro k
  induction k with
  | zero => intro _ n; simp
  | succ k ih =>
    intro hf n
    have hfk : ContDiff ℝ k f := hf.of_le (by exact_mod_cast Nat.le_succ k)
    have hdk : ContDiff ℝ 1 (iteratedDeriv k f) := contDiff_iteratedDeriv_one k hf
    rw [iteratedDeriv_succ, fcoeff_deriv hdk (periodic_iteratedDeriv hper k) n, ih hfk n, pow_succ']
    ring

lemma iteratedDeriv_ofReal_comp (f : ℝ → ℝ) :
    ∀ k : ℕ, ContDiff ℝ k f → ∀ y : ℝ,
      iteratedDeriv k (fun t : ℝ => (f t : ℂ)) y = ((iteratedDeriv k f y : ℝ) : ℂ) := by
  intro k
  induction k with
  | zero => intro _ y; simp
  | succ k ih =>
    intro hf y
    have hfk : ContDiff ℝ k f := hf.of_le (by exact_mod_cast Nat.le_succ k)
    have heq : iteratedDeriv k (fun t : ℝ => (f t : ℂ)) = fun t => ((iteratedDeriv k f t : ℝ) : ℂ) :=
      funext (ih hfk)
    rw [iteratedDeriv_succ, heq, iteratedDeriv_succ]
    have hd : HasDerivAt (iteratedDeriv k f) (deriv (iteratedDeriv k f) y) y :=
      ((contDiff_iteratedDeriv_one k hf).differentiable (by simp) y).hasDerivAt
    have hcomp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd
    simpa [Function.comp_def] using hcomp.deriv

/-- Uniform `|n|^{-k}` decay of Fourier coefficients for `2π`-periodic `C^k` real functions. -/
lemma norm_fcoeff_le_of_contDiff {f : ℝ → ℝ} {k : ℕ} {M : ℝ}
    (hf : ContDiff ℝ k f) (hper : Function.Periodic f (2 * π))
    (_hM : 0 ≤ M) (hbdd : ∀ j ≤ k, ∀ y : ℝ, |iteratedDeriv j f y| ≤ M) (n : ℤ) :
    ‖fcoeff (fun y => (f y : ℂ)) n‖ ≤ M / (max 1 |(n : ℝ)|) ^ k := by
  have hfC : ContDiff ℝ k (fun y : ℝ => (f y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hf
  have hperC : Function.Periodic (fun y : ℝ => (f y : ℂ)) (2 * π) := fun y => by
    simp [hper y]
  have h0 : ∀ j ≤ k, ‖fcoeff (iteratedDeriv j (fun y : ℝ => (f y : ℂ))) n‖ ≤ M := by
    intro j hj
    unfold fcoeff
    rw [norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg pi_pos.le]
    have hint : ‖∫ y in (-π)..π, iteratedDeriv j (fun t : ℝ => (f t : ℂ)) y *
        Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))‖ ≤ M * (π - (-π)) := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π)
        (C := M) (f := fun y => iteratedDeriv j (fun t : ℝ => (f t : ℂ)) y *
          Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))) (fun y _ => by
          rw [norm_mul, norm_cexp_neg_I_mul, mul_one,
            iteratedDeriv_ofReal_comp f j (hf.of_le (by exact_mod_cast hj)) y,
            Complex.norm_real, Real.norm_eq_abs]
          exact hbdd j hj y)
      rwa [abs_of_pos (by linarith [pi_pos] : 0 < π - (-π))] at hle
    have hmul := mul_le_mul_of_nonneg_left hint (by positivity : 0 ≤ (2 * π)⁻¹)
    refine hmul.trans (le_of_eq ?_)
    have : π - (-π) = 2 * π := by ring
    rw [this]; field_simp
  by_cases hn : n = 0
  · subst hn
    have hmax : max (1 : ℝ) |(0 : ℤ)| = 1 := by simp
    rw [hmax, one_pow, div_one]
    simpa using h0 0 (Nat.zero_le k)
  · have hge1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hn
    rw [max_eq_right hge1]
    have heq := fcoeff_iteratedDeriv hperC k hfC n
    have hnorm := h0 k le_rfl
    rw [heq, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_intCast] at hnorm
    rw [le_div_iff₀ (by positivity)]
    linarith

/-- Explicit constant for the `C^{s+2} → ℓ¹_s` Fourier bound. -/
def Cw1 (s : ℕ) : ℝ := 2 ^ ((s : ℝ) / 2) * ∑' n : ℤ, (1 / (max 1 |(n : ℝ)|) ^ 2)

lemma summable_inv_max_sq : Summable (fun n : ℤ => 1 / (max 1 |(n : ℝ)|) ^ 2) := by
  have hbase : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 2) := by
    simpa using Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)
  refine hbase.congr_cofinite ?_
  rw [Filter.EventuallyEq, Filter.eventually_cofinite]
  refine (Set.finite_singleton (0 : ℤ)).subset fun n hn => ?_
  by_contra hnot
  simp only [Set.mem_singleton_iff] at hnot
  apply hn
  have hge1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hnot
  simp [max_eq_right hge1, sq_abs]

lemma Cw1_pos (s : ℕ) : 0 < Cw1 s := by
  unfold Cw1
  have hpos : 0 < ∑' n : ℤ, 1 / (max 1 |(n : ℝ)|) ^ 2 := by
    have h0 : 0 < 1 / (max (1 : ℝ) |((0 : ℤ) : ℝ)|) ^ 2 := by norm_num
    exact lt_of_lt_of_le h0 (summable_inv_max_sq.le_tsum 0 fun _ _ => by positivity)
  positivity

/-- For `2π`-periodic `C^{s+2}` real `f` bounded by `M`,
`∑' n, (1 + n²)^{s/2} ‖fcoeff f n‖ ≤ Cw1 s * M`. -/
lemma weighted_l1_fcoeff_of_contDiff {f : ℝ → ℝ} {s : ℕ} {M : ℝ}
    (hf : ContDiff ℝ (s + 2) f) (hper : Function.Periodic f (2 * π))
    (hM : 0 ≤ M) (hbdd : ∀ j ≤ s + 2, ∀ y : ℝ, |iteratedDeriv j f y| ≤ M) :
    Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ ((s : ℝ) / 2) * ‖fcoeff (fun y => (f y : ℂ)) n‖) ∧
    ∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ ((s : ℝ) / 2) * ‖fcoeff (fun y => (f y : ℂ)) n‖ ≤ Cw1 s * M := by
  have hpw : ∀ n : ℤ, (1 + (n : ℝ) ^ 2) ^ ((s : ℝ) / 2) * ‖fcoeff (fun y => (f y : ℂ)) n‖ ≤
      (2 ^ ((s : ℝ) / 2) * M) * (1 / (max 1 |(n : ℝ)|) ^ 2) := by
    intro n
    have hdec := norm_fcoeff_le_of_contDiff hf hper hM hbdd n
    set m : ℝ := max 1 |(n : ℝ)|
    have hm1 : 1 ≤ m := le_max_left _ _
    have hm_pos : 0 < m := by linarith
    have h1n : 1 + (n : ℝ) ^ 2 ≤ 2 * m ^ 2 := by
      have h1 : (1 : ℝ) ≤ m ^ 2 := by nlinarith
      have h2 : (n : ℝ) ^ 2 ≤ m ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
      linarith
    have hpow : (1 + (n : ℝ) ^ 2) ^ ((s : ℝ) / 2) ≤ 2 ^ ((s : ℝ) / 2) * m ^ s := by
      calc (1 + (n : ℝ) ^ 2) ^ ((s : ℝ) / 2)
          ≤ (2 * m ^ 2) ^ ((s : ℝ) / 2) := rpow_le_rpow (by positivity) h1n (by positivity)
        _ = 2 ^ ((s : ℝ) / 2) * (m ^ 2) ^ ((s : ℝ) / 2) :=
            mul_rpow (by norm_num) (sq_nonneg m)
        _ = 2 ^ ((s : ℝ) / 2) * m ^ s := by
            rw [← rpow_natCast m 2, ← rpow_mul hm_pos.le,
              show ((2 : ℕ) : ℝ) * ((s : ℝ) / 2) = (s : ℝ) by push_cast; ring, rpow_natCast]
    calc (1 + (n : ℝ) ^ 2) ^ ((s : ℝ) / 2) * ‖fcoeff (fun y => (f y : ℂ)) n‖
        ≤ (2 ^ ((s : ℝ) / 2) * m ^ s) * (M / m ^ (s + 2)) :=
          mul_le_mul hpow hdec (norm_nonneg _) (by positivity)
      _ = (2 ^ ((s : ℝ) / 2) * M) * (1 / m ^ 2) := by
          rw [pow_add]; field_simp
  have hdom : Summable (fun n : ℤ => (2 ^ ((s : ℝ) / 2) * M) * (1 / (max 1 |(n : ℝ)|) ^ 2)) :=
    summable_inv_max_sq.mul_left _
  have hsum : Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ ((s : ℝ) / 2) *
      ‖fcoeff (fun y => (f y : ℂ)) n‖) :=
    hdom.of_nonneg_of_le (fun _ => by positivity) hpw
  refine ⟨hsum, ?_⟩
  calc ∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ ((s : ℝ) / 2) * ‖fcoeff (fun y => (f y : ℂ)) n‖
      ≤ ∑' n : ℤ, (2 ^ ((s : ℝ) / 2) * M) * (1 / (max 1 |(n : ℝ)|) ^ 2) :=
        hsum.tsum_le_tsum hpw hdom
    _ = Cw1 s * M := by rw [tsum_mul_left]; unfold Cw1; ring

/-! ### Discrete `H^s(𝕋)` norm, Young's `ℓ¹ * ℓ² → ℓ²` inequality, and product bound -/

/-- `HsLe s f B` states that `f` has `H^s(𝕋)` norm at most `B` (predicate form). -/
def HsLe (s : ℕ) (f : ℝ → ℂ) (B : ℝ) : Prop :=
  Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ s * ‖fcoeff f n‖ ^ 2) ∧
  ∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ s * ‖fcoeff f n‖ ^ 2 ≤ B ^ 2

lemma HsLe_congr_ae {s : ℕ} {f g : ℝ → ℂ} {B : ℝ}
    (h : f =ᵐ[volume.restrict (Icc (-π) π)] g) (hf : HsLe s f B) : HsLe s g B := by
  have heq : (fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ s * ‖fcoeff g n‖ ^ 2) =
      fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ s * ‖fcoeff f n‖ ^ 2 := by
    funext n; rw [fcoeff_congr_ae h n]
  unfold HsLe; rw [heq]; exact hf

lemma HsLe_zero_of_L2 {f : ℝ → ℂ} {B : ℝ} (hL2 : MemLp f 2 (volume.restrict (Icc (-π) π)))
    (hB : (2 * π)⁻¹ * ∫ y in (-π)..π, ‖f y‖ ^ 2 ≤ B ^ 2) : HsLe 0 f B := by
  have hp := hasSum_sq_fcoeff hL2
  refine ⟨by simpa using hp.summable, ?_⟩
  simpa [hp.tsum_eq] using hB

lemma HsLe_add {s : ℕ} {f g : ℝ → ℂ} {Bf Bg : ℝ}
    (hf_int : IntervalIntegrable f volume (-π) π) (hg_int : IntervalIntegrable g volume (-π) π)
    (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg) (hf : HsLe s f Bf) (hg : HsLe s g Bg) :
    HsLe s (fun y => f y + g y) (√2 * (Bf + Bg)) := by
  have hpw : ∀ n : ℤ, (1 + (n : ℝ) ^ 2) ^ s * ‖fcoeff (fun y => f y + g y) n‖ ^ 2 ≤
      2 * ((1 + (n : ℝ) ^ 2) ^ s * ‖fcoeff f n‖ ^ 2) +
      2 * ((1 + (n : ℝ) ^ 2) ^ s * ‖fcoeff g n‖ ^ 2) := by
    intro n
    rw [fcoeff_add hf_int hg_int n]
    have htri : ‖fcoeff f n + fcoeff g n‖ ^ 2 ≤ 2 * ‖fcoeff f n‖ ^ 2 + 2 * ‖fcoeff g n‖ ^ 2 := by
      have h1 := norm_add_le (fcoeff f n) (fcoeff g n)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖fcoeff f n‖ - ‖fcoeff g n‖)]
    have := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ (1 + (n : ℝ) ^ 2) ^ s)
    linarith
  have hdom : Summable (fun n : ℤ => 2 * ((1 + (n : ℝ) ^ 2) ^ s * ‖fcoeff f n‖ ^ 2) +
      2 * ((1 + (n : ℝ) ^ 2) ^ s * ‖fcoeff g n‖ ^ 2)) :=
    (hf.1.mul_left 2).add (hg.1.mul_left 2)
  have hsum := hdom.of_nonneg_of_le (fun _ => by positivity) hpw
  refine ⟨hsum, ?_⟩
  calc ∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ s * ‖fcoeff (fun y => f y + g y) n‖ ^ 2
      ≤ ∑' n : ℤ, (2 * ((1 + (n : ℝ) ^ 2) ^ s * ‖fcoeff f n‖ ^ 2) +
          2 * ((1 + (n : ℝ) ^ 2) ^ s * ‖fcoeff g n‖ ^ 2)) := hsum.tsum_le_tsum hpw hdom
    _ = 2 * (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ s * ‖fcoeff f n‖ ^ 2) +
        2 * (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ s * ‖fcoeff g n‖ ^ 2) := by
          rw [(hf.1.mul_left 2).tsum_add (hg.1.mul_left 2), tsum_mul_left, tsum_mul_left]
    _ ≤ 2 * Bf ^ 2 + 2 * Bg ^ 2 := by linarith [hf.2, hg.2]
    _ ≤ (√2 * (Bf + Bg)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith

lemma HsLe_sub {s : ℕ} {f g : ℝ → ℂ} {Bf Bg : ℝ}
    (hf_int : IntervalIntegrable f volume (-π) π) (hg_int : IntervalIntegrable g volume (-π) π)
    (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg) (hf : HsLe s f Bf) (hg : HsLe s g Bg) :
    HsLe s (fun y => f y - g y) (√2 * (Bf + Bg)) := by
  have hg' : HsLe s (fun y => -g y) Bg := by
    have heq : (fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ s * ‖fcoeff (fun y => -g y) n‖ ^ 2) =
        fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ s * ‖fcoeff g n‖ ^ 2 := by
      funext n
      have h1 : (fun y => -g y) = fun y => (-1 : ℂ) * g y := by funext y; ring
      rw [h1, fcoeff_const_mul, norm_mul, norm_neg, norm_one, one_mul]
    unfold HsLe; rw [heq]; exact hg
  have hfn : (fun y => f y - g y) = fun y => f y + (-g y) := by funext y; ring
  rw [hfn]
  exact HsLe_add hf_int hg_int.neg hBf hBg hf hg'

lemma HsLe_of_contDiff {f : ℝ → ℝ} {s : ℕ} {M : ℝ}
    (hf : ContDiff ℝ (s + 2) f) (hper : Function.Periodic f (2 * π))
    (hM : 0 ≤ M) (hbdd : ∀ j ≤ s + 2, ∀ y : ℝ, |iteratedDeriv j f y| ≤ M) :
    HsLe s (fun y => (f y : ℂ)) (Cw1 s * M) := by
  obtain ⟨hl1, hl1_le⟩ := weighted_l1_fcoeff_of_contDiff hf hper hM hbdd
  have hsq : ∀ n : ℤ, (1 + (n : ℝ) ^ 2) ^ s * ‖fcoeff (fun y => (f y : ℂ)) n‖ ^ 2 =
      ((1 + (n : ℝ) ^ 2) ^ ((s : ℝ) / 2) * ‖fcoeff (fun y => (f y : ℂ)) n‖) ^ 2 := by
    intro n
    rw [mul_pow, ← rpow_natCast ((1 + (n : ℝ) ^ 2) ^ ((s : ℝ) / 2)) 2,
      ← rpow_mul (by positivity), show (s : ℝ) / 2 * (2 : ℕ) = (s : ℝ) by push_cast; ring,
      rpow_natCast]
  have hterm_le : ∀ n : ℤ,
      ((1 + (n : ℝ) ^ 2) ^ ((s : ℝ) / 2) * ‖fcoeff (fun y => (f y : ℂ)) n‖) ^ 2 ≤
        (Cw1 s * M) * ((1 + (n : ℝ) ^ 2) ^ ((s : ℝ) / 2) * ‖fcoeff (fun y => (f y : ℂ)) n‖) := by
    intro n
    have h1 : (1 + (n : ℝ) ^ 2) ^ ((s : ℝ) / 2) * ‖fcoeff (fun y => (f y : ℂ)) n‖ ≤ Cw1 s * M :=
      (hl1.le_tsum n fun _ _ => by positivity).trans hl1_le
    rw [sq]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hdom : Summable (fun n : ℤ => (Cw1 s * M) *
      ((1 + (n : ℝ) ^ 2) ^ ((s : ℝ) / 2) * ‖fcoeff (fun y => (f y : ℂ)) n‖)) :=
    hl1.mul_left _
  have hsum : Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ s * ‖fcoeff (fun y => (f y : ℂ)) n‖ ^ 2) := by
    simp_rw [hsq]
    exact hdom.of_nonneg_of_le (fun _ => sq_nonneg _) hterm_le
  have hsum' : Summable (fun n : ℤ =>
      ((1 + (n : ℝ) ^ 2) ^ ((s : ℝ) / 2) * ‖fcoeff (fun y => (f y : ℂ)) n‖) ^ 2) := by
    simp_rw [← hsq]; exact hsum
  refine ⟨hsum, ?_⟩
  simp_rw [hsq]
  calc ∑' n : ℤ, ((1 + (n : ℝ) ^ 2) ^ ((s : ℝ) / 2) * ‖fcoeff (fun y => (f y : ℂ)) n‖) ^ 2
      ≤ ∑' n : ℤ, (Cw1 s * M) *
          ((1 + (n : ℝ) ^ 2) ^ ((s : ℝ) / 2) * ‖fcoeff (fun y => (f y : ℂ)) n‖) :=
        hsum'.tsum_le_tsum hterm_le hdom
    _ = (Cw1 s * M) * ∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ ((s : ℝ) / 2) *
          ‖fcoeff (fun y => (f y : ℂ)) n‖ := tsum_mul_left
    _ ≤ (Cw1 s * M) * (Cw1 s * M) :=
        mul_le_mul_of_nonneg_left hl1_le (mul_nonneg (Cw1_pos s).le hM)
    _ = (Cw1 s * M) ^ 2 := (sq _).symm

/-- Young's `ℓ¹ * ℓ² → ℓ²` convolution inequality on `ℤ` via Cauchy–Schwarz + Tonelli (`ENNReal`). -/
lemma young_l1_l2_int {a b : ℤ → ℝ} (ha_nn : ∀ k, 0 ≤ a k) (hb_nn : ∀ k, 0 ≤ b k)
    (ha : Summable a) (hb : Summable (fun m : ℤ => b m ^ 2)) :
    (∀ n : ℤ, Summable (fun k : ℤ => a k * b (n - k))) ∧
    Summable (fun n : ℤ => (∑' k : ℤ, a k * b (n - k)) ^ 2) ∧
    ∑' n : ℤ, (∑' k : ℤ, a k * b (n - k)) ^ 2 ≤ (∑' k : ℤ, a k) ^ 2 * ∑' m : ℤ, b m ^ 2 := by
  have hB2_nn : 0 ≤ ∑' m : ℤ, b m ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hA_nn : 0 ≤ ∑' k : ℤ, a k := tsum_nonneg ha_nn
  have hb_bdd : ∀ m : ℤ, b m ≤ √(∑' j : ℤ, b j ^ 2) := fun m => by
    have h1 : b m ^ 2 ≤ ∑' j : ℤ, b j ^ 2 := hb.le_tsum m fun _ _ => sq_nonneg _
    rw [← Real.sqrt_sq (hb_nn m)]
    exact Real.sqrt_le_sqrt h1
  have hconv_sum : ∀ n : ℤ, Summable (fun k : ℤ => a k * b (n - k)) := fun n =>
    (ha.mul_right (√(∑' j : ℤ, b j ^ 2))).of_nonneg_of_le
      (fun k => mul_nonneg (ha_nn k) (hb_nn _))
      (fun k => mul_le_mul_of_nonneg_left (hb_bdd (n - k)) (ha_nn k))
  -- Pointwise Cauchy–Schwarz on each `n`: `(∑_k a_k b_{n-k})² ≤ (∑_k a_k) * (∑_k a_k b_{n-k}²)`
  have hcs_n : ∀ n : ℤ,
      Summable (fun k : ℤ => a k * b (n - k) ^ 2) ∧
      (∑' k : ℤ, a k * b (n - k)) ^ 2 ≤ (∑' k : ℤ, a k) * ∑' k : ℤ, a k * b (n - k) ^ 2 := by
    intro n
    have hkb : Summable (fun k : ℤ => a k * b (n - k) ^ 2) := by
      have hle : ∀ k : ℤ, a k * b (n - k) ^ 2 ≤ a k * (∑' j : ℤ, b j ^ 2) := fun k =>
        mul_le_mul_of_nonneg_left (hb.le_tsum (n - k) fun _ _ => sq_nonneg _) (ha_nn k)
      exact (ha.mul_right _).of_nonneg_of_le (fun k => mul_nonneg (ha_nn k) (sq_nonneg _)) hle
    refine ⟨hkb, ?_⟩
    -- Prove finite partial sum CS then pass to `tsum` via `HasSum`
    have hfin : ∀ s : Finset ℤ, (∑ k ∈ s, a k * b (n - k)) ^ 2 ≤
        (∑ k ∈ s, a k) * (∑ k ∈ s, a k * b (n - k) ^ 2) := by
      intro s
      have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun k => √(a k)) (fun k => √(a k) * b (n - k))
      have h1 : ∑ k ∈ s, √(a k) * (√(a k) * b (n - k)) = ∑ k ∈ s, a k * b (n - k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (ha_nn k)]
      have h2 : ∑ k ∈ s, √(a k) ^ 2 = ∑ k ∈ s, a k :=
        Finset.sum_congr rfl fun k _ => Real.sq_sqrt (ha_nn k)
      have h3 : ∑ k ∈ s, (√(a k) * b (n - k)) ^ 2 = ∑ k ∈ s, a k * b (n - k) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow, Real.sq_sqrt (ha_nn k)]
      rwa [h1, h2, h3] at h
    have hlimL : Tendsto (fun s : Finset ℤ => (∑ k ∈ s, a k * b (n - k)) ^ 2) atTop
        (𝓝 ((∑' k : ℤ, a k * b (n - k)) ^ 2)) :=
      ((hconv_sum n).hasSum).pow 2
    have hlimR : Tendsto (fun s : Finset ℤ => (∑ k ∈ s, a k) * (∑ k ∈ s, a k * b (n - k) ^ 2)) atTop
        (𝓝 ((∑' k : ℤ, a k) * (∑' k : ℤ, a k * b (n - k) ^ 2))) :=
      Tendsto.mul ha.hasSum hkb.hasSum
    exact le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall hfin)
  -- Sum `∑_n ∑_k a_k b_{n-k}² = (∑_k a_k) * (∑_m b_m²)` via `tsum_comm`
  have htonelli : Summable (fun n : ℤ => ∑' k : ℤ, a k * b (n - k) ^ 2) ∧
      ∑' n : ℤ, ∑' k : ℤ, a k * b (n - k) ^ 2 = (∑' k : ℤ, a k) * ∑' m : ℤ, b m ^ 2 := by
    have henn : ∑' n : ℤ, ∑' k : ℤ, ENNReal.ofReal (a k * b (n - k) ^ 2) =
        ENNReal.ofReal ((∑' k : ℤ, a k) * ∑' m : ℤ, b m ^ 2) := by
      rw [tsum_comm]
      have hinner : ∀ k : ℤ, ∑' n : ℤ, ENNReal.ofReal (a k * b (n - k) ^ 2) =
          ENNReal.ofReal (a k * ∑' m : ℤ, b m ^ 2) := by
        intro k
        have hshift : (∑' n : ℤ, ENNReal.ofReal (a k * b (n - k) ^ 2)) =
            ∑' m : ℤ, ENNReal.ofReal (a k * b m ^ 2) :=
          Equiv.tsum_eq (Equiv.subRight k) (fun m => ENNReal.ofReal (a k * b m ^ 2))
        rw [hshift, ← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (ha_nn k) (sq_nonneg _))
          (hb.mul_left (a k)), tsum_mul_left]
      simp_rw [hinner]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (ha_nn k) hB2_nn)
        (ha.mul_right _), tsum_mul_right]
    have hsum_n : Summable (fun n : ℤ => ∑' k : ℤ, a k * b (n - k) ^ 2) := by
      refine summable_of_sum_le (c := (∑' k : ℤ, a k) * ∑' m : ℤ, b m ^ 2)
        (fun n => tsum_nonneg fun k => mul_nonneg (ha_nn k) (sq_nonneg _)) fun s => ?_
      have h1 : ENNReal.ofReal (∑ n ∈ s, ∑' k : ℤ, a k * b (n - k) ^ 2) ≤
          ENNReal.ofReal ((∑' k : ℤ, a k) * ∑' m : ℤ, b m ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => tsum_nonneg fun k => mul_nonneg (ha_nn k) (sq_nonneg _))]
        have hcongr : ∀ n : ℤ, ENNReal.ofReal (∑' k : ℤ, a k * b (n - k) ^ 2) =
            ∑' k : ℤ, ENNReal.ofReal (a k * b (n - k) ^ 2) := fun n =>
          ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (ha_nn k) (sq_nonneg _)) (hcs_n n).1
        simp_rw [hcongr]
        rw [← henn]
        exact sum_le_tsum s
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA_nn hB2_nn)).mp h1
    refine ⟨hsum_n, ?_⟩
    have hcongr : ENNReal.ofReal (∑' n : ℤ, ∑' k : ℤ, a k * b (n - k) ^ 2) =
        ENNReal.ofReal ((∑' k : ℤ, a k) * ∑' m : ℤ, b m ^ 2) := by
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun n => tsum_nonneg fun k => mul_nonneg (ha_nn k) (sq_nonneg _)) hsum_n]
      have hc : (fun n : ℤ => ENNReal.ofReal (∑' k : ℤ, a k * b (n - k) ^ 2)) =
          fun n : ℤ => ∑' k : ℤ, ENNReal.ofReal (a k * b (n - k) ^ 2) := by
        funext n
        exact ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (ha_nn k) (sq_nonneg _)) (hcs_n n).1
      rw [hc, henn]
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun n => tsum_nonneg fun k =>
      mul_nonneg (ha_nn k) (sq_nonneg _)) (mul_nonneg hA_nn hB2_nn)).mp hcongr
  have hsum_sq : Summable (fun n : ℤ => (∑' k : ℤ, a k * b (n - k)) ^ 2) :=
    (htonelli.1.mul_left (∑' k : ℤ, a k)).of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun n => (hcs_n n).2)
  refine ⟨hconv_sum, hsum_sq, ?_⟩
  calc ∑' n : ℤ, (∑' k : ℤ, a k * b (n - k)) ^ 2
      ≤ ∑' n : ℤ, (∑' k : ℤ, a k) * ∑' k : ℤ, a k * b (n - k) ^ 2 :=
        hsum_sq.tsum_le_tsum (fun n => (hcs_n n).2) (htonelli.1.mul_left _)
    _ = (∑' k : ℤ, a k) * ∑' n : ℤ, ∑' k : ℤ, a k * b (n - k) ^ 2 := tsum_mul_left
    _ = (∑' k : ℤ, a k) ^ 2 * ∑' m : ℤ, b m ^ 2 := by rw [htonelli.2]; ring

/-- Fourier coefficient of a product `a * f` when `a` has summable Fourier series and `f ∈ L²`. -/
lemma fcoeff_mul {a f : ℝ → ℂ} (ha_cont : Continuous a) (ha_per : Function.Periodic a (2 * π))
    (ha_sum : Summable (fun k : ℤ => ‖fcoeff a k‖))
    (hf : MemLp f 2 (volume.restrict (Icc (-π) π))) (n : ℤ) :
    fcoeff (fun y => a y * f y) n = ∑' k : ℤ, fcoeff a k * fcoeff f (n - k) := by
  have : IsFiniteMeasure (volume.restrict (Icc (-π) π)) := inferInstance
  have hf_int : IntegrableOn f (Icc (-π) π) := hf.integrable one_le_two
  have ha_hasSum : ∀ y : ℝ,
      HasSum (fun k : ℤ => fcoeff a k * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) (a y) :=
    hasSum_fourier_of_summable ha_cont ha_per ha_sum.of_norm
  -- Swap `∫_{[-π, π]}` and `∑'_k` by `MeasureTheory.integral_tsum`
  have hmeas : ∀ k : ℤ, AEStronglyMeasurable
      (fun y : ℝ => (fcoeff a k * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) *
        (f y * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))))
      (volume.restrict (Icc (-π) π)) := fun k => by
    have h1 : Continuous (fun y : ℝ => fcoeff a k * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) := by
      fun_prop
    have h2 : Continuous (fun y : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))) := by fun_prop
    exact h1.aestronglyMeasurable.mul (hf.aestronglyMeasurable.mul h2.aestronglyMeasurable)
  have hnorm_sum : ∑' k : ℤ, (∫⁻ y,
      ‖(fcoeff a k * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) *
        (f y * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)))‖ₑ ∂(volume.restrict (Icc (-π) π))) ≠ ⊤ := by
    have hterm : ∀ k : ℤ, (∫⁻ y,
        ‖(fcoeff a k * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) *
          (f y * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)))‖ₑ ∂(volume.restrict (Icc (-π) π))) =
        ‖fcoeff a k‖ₑ * (∫⁻ y, ‖f y‖ₑ ∂(volume.restrict (Icc (-π) π))) := by
      intro k
      rw [← lintegral_const_mul' _ _ (by simp : ‖fcoeff a k‖ₑ ≠ ⊤)]
      refine lintegral_congr fun y => ?_
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      congr 1
      simp only [norm_mul, norm_cexp_I_mul, norm_cexp_neg_I_mul, mul_one]
    simp_rw [hterm, ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ hf_int.2.ne
    have hfin : ∑' k : ℤ, ENNReal.ofReal ‖fcoeff a k‖ ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) ha_sum]
      exact ENNReal.ofReal_ne_top
    simpa [ofReal_norm] using hfin
  have hswap := integral_tsum hmeas hnorm_sum
  have hLHS : ∫ y in (-π)..π, (a y * f y) * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)) =
      ∫ y in Icc (-π) π, ∑' k : ℤ, (fcoeff a k * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) *
        (f y * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))) := by
    rw [intervalIntegral.integral_of_le neg_pi_lt_pi.le, setIntegral_congr_set Ioc_ae_eq_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    have hmul := (ha_hasSum y).mul_right (f y * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)))
    rw [mul_assoc, ← hmul.tsum_eq]
  rw [show fcoeff (fun y => a y * f y) n = (2 * π : ℂ)⁻¹ *
      ∫ y in (-π)..π, (a y * f y) * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)) from rfl,
    hLHS, hswap, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hfn : (fun y : ℝ => (fcoeff a k * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) *
      (f y * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)))) =
      fun y : ℝ => fcoeff a k * (f y * Complex.exp (-Complex.I * ((n - k : ℤ) : ℂ) * (y : ℂ))) := by
    funext y
    have hexp : Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) *
        Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)) =
        Complex.exp (-Complex.I * ((n - k : ℤ) : ℂ) * (y : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc (fcoeff a k * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) *
          (f y * Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)))
        = fcoeff a k * (f y * (Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) *
            Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)))) := by ring
      _ = fcoeff a k * (f y * Complex.exp (-Complex.I * ((n - k : ℤ) : ℂ) * (y : ℂ))) := by rw [hexp]
  rw [hfn, integral_const_mul,
    show fcoeff f (n - k) = (2 * π : ℂ)⁻¹ *
      ∫ y in (-π)..π, f y * Complex.exp (-Complex.I * ((n - k : ℤ) : ℂ) * (y : ℂ)) from rfl,
    intervalIntegral.integral_of_le neg_pi_lt_pi.le, setIntegral_congr_set Ioc_ae_eq_Icc]
  ring

/-- Product estimate: multiplying by a smooth `2π`-periodic real function preserves `H^s(𝕋)`. -/
lemma HsLe_mul_of_contDiff {a : ℝ → ℝ} {f : ℝ → ℂ} {s : ℕ} {M B : ℝ}
    (ha_cd : ContDiff ℝ (s + 2) a) (ha_per : Function.Periodic a (2 * π))
    (hM : 0 ≤ M) (ha_bdd : ∀ j ≤ s + 2, ∀ y : ℝ, |iteratedDeriv j a y| ≤ M)
    (hf_L2 : MemLp f 2 (volume.restrict (Icc (-π) π)))
    (_hB : 0 ≤ B) (hf_Hs : HsLe s f B) :
    HsLe s (fun y => (a y : ℂ) * f y) (2 ^ ((s : ℝ) / 2) * Cw1 s * M * B) := by
  obtain ⟨ha_wl1, ha_wl1_le⟩ := weighted_l1_fcoeff_of_contDiff ha_cd ha_per hM ha_bdd
  have ha_l1 : Summable (fun k : ℤ => ‖fcoeff (fun y => (a y : ℂ)) k‖) :=
    ha_wl1.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
      have h1 : (1 : ℝ) ≤ (1 + (k : ℝ) ^ 2) ^ ((s : ℝ) / 2) :=
        one_le_rpow (by nlinarith) (by positivity)
      calc ‖fcoeff (fun y => (a y : ℂ)) k‖ = 1 * ‖fcoeff (fun y => (a y : ℂ)) k‖ := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  let A : ℤ → ℝ := fun k => (1 + (k : ℝ) ^ 2) ^ ((s : ℝ) / 2) * ‖fcoeff (fun y => (a y : ℂ)) k‖
  let Bf : ℤ → ℝ := fun m => (1 + (m : ℝ) ^ 2) ^ ((s : ℝ) / 2) * ‖fcoeff f m‖
  have hBf_sq : ∀ m : ℤ, Bf m ^ 2 = (1 + (m : ℝ) ^ 2) ^ s * ‖fcoeff f m‖ ^ 2 := fun m => by
    dsimp only [Bf]
    rw [mul_pow, ← rpow_natCast ((1 + (m : ℝ) ^ 2) ^ ((s : ℝ) / 2)) 2,
      ← rpow_mul (by positivity), show (s : ℝ) / 2 * ((2 : ℕ) : ℝ) = (s : ℝ) by push_cast; ring,
      rpow_natCast]
  have hBf_sum : Summable (fun m : ℤ => Bf m ^ 2) := by
    simp_rw [hBf_sq]; exact hf_Hs.1
  obtain ⟨hconv_sum, hysum, hyle⟩ := young_l1_l2_int (fun _ => by positivity) (fun _ => by positivity)
    ha_wl1 hBf_sum
  -- Peetre inequality: `1 + n² ≤ 2 (1 + k²) (1 + (n - k)²)`
  have hpeetre : ∀ n k : ℤ, (1 + (n : ℝ) ^ 2) ^ ((s : ℝ) / 2) ≤
      2 ^ ((s : ℝ) / 2) * ((1 + (k : ℝ) ^ 2) ^ ((s : ℝ) / 2) * (1 + ((n - k : ℤ) : ℝ) ^ 2) ^ ((s : ℝ) / 2)) := by
    intro n k
    have h1 : 1 + (n : ℝ) ^ 2 ≤ 2 * ((1 + (k : ℝ) ^ 2) * (1 + ((n - k : ℤ) : ℝ) ^ 2)) := by
      have hsub : (n : ℝ) = (k : ℝ) + ((n - k : ℤ) : ℝ) := by push_cast; ring
      rw [hsub]
      nlinarith [sq_nonneg ((k : ℝ) - ((n - k : ℤ) : ℝ)), sq_nonneg ((k : ℝ) * ((n - k : ℤ) : ℝ))]
    calc (1 + (n : ℝ) ^ 2) ^ ((s : ℝ) / 2)
        ≤ (2 * ((1 + (k : ℝ) ^ 2) * (1 + ((n - k : ℤ) : ℝ) ^ 2))) ^ ((s : ℝ) / 2) :=
          rpow_le_rpow (by positivity) h1 (by positivity)
      _ = 2 ^ ((s : ℝ) / 2) * ((1 + (k : ℝ) ^ 2) ^ ((s : ℝ) / 2) *
            (1 + ((n - k : ℤ) : ℝ) ^ 2) ^ ((s : ℝ) / 2)) := by
          rw [mul_rpow (by norm_num) (by positivity), mul_rpow (by positivity) (by positivity)]
  have hpw_n : ∀ n : ℤ,
      (1 + (n : ℝ) ^ 2) ^ s * ‖fcoeff (fun y => (a y : ℂ) * f y) n‖ ^ 2 ≤
        2 ^ s * (∑' k : ℤ, A k * Bf (n - k)) ^ 2 := by
    intro n
    have haC_cont : Continuous (fun y : ℝ => (a y : ℂ)) :=
      Complex.continuous_ofReal.comp ha_cd.continuous
    have haC_per : Function.Periodic (fun y : ℝ => (a y : ℂ)) (2 * π) := fun y => by simp [ha_per y]
    rw [fcoeff_mul haC_cont haC_per ha_l1 hf_L2 n]
    have hnorm_le : (1 + (n : ℝ) ^ 2) ^ ((s : ℝ) / 2) *
        ‖∑' k : ℤ, fcoeff (fun y => (a y : ℂ)) k * fcoeff f (n - k)‖ ≤
        2 ^ ((s : ℝ) / 2) * ∑' k : ℤ, A k * Bf (n - k) := by
      have hterm_s : Summable (fun k : ℤ => ‖fcoeff (fun y => (a y : ℂ)) k * fcoeff f (n - k)‖) := by
        refine (hconv_sum n).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
        rw [norm_mul]
        have h1 : (1 : ℝ) ≤ (1 + (k : ℝ) ^ 2) ^ ((s : ℝ) / 2) :=
          one_le_rpow (by nlinarith) (by positivity)
        have h2 : (1 : ℝ) ≤ (1 + ((n - k : ℤ) : ℝ) ^ 2) ^ ((s : ℝ) / 2) :=
          one_le_rpow (by nlinarith) (by positivity)
        simp only [Bf]
        calc ‖fcoeff (fun y => (a y : ℂ)) k‖ * ‖fcoeff f (n - k)‖
            = (1 * ‖fcoeff (fun y => (a y : ℂ)) k‖) * (1 * ‖fcoeff f (n - k)‖) := by ring
          _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
              (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (by positivity) (by positivity)
      calc (1 + (n : ℝ) ^ 2) ^ ((s : ℝ) / 2) *
            ‖∑' k : ℤ, fcoeff (fun y => (a y : ℂ)) k * fcoeff f (n - k)‖
          ≤ (1 + (n : ℝ) ^ 2) ^ ((s : ℝ) / 2) *
              ∑' k : ℤ, ‖fcoeff (fun y => (a y : ℂ)) k * fcoeff f (n - k)‖ :=
            mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hterm_s) (by positivity)
        _ = ∑' k : ℤ, (1 + (n : ℝ) ^ 2) ^ ((s : ℝ) / 2) *
              ‖fcoeff (fun y => (a y : ℂ)) k * fcoeff f (n - k)‖ := tsum_mul_left.symm
        _ ≤ ∑' k : ℤ, 2 ^ ((s : ℝ) / 2) * (A k * Bf (n - k)) := by
            refine (hterm_s.mul_left _).tsum_le_tsum (fun k => ?_) ((hconv_sum n).mul_left _)
            rw [norm_mul]
            have hp := hpeetre n k
            simp only [A, Bf]
            calc (1 + (n : ℝ) ^ 2) ^ ((s : ℝ) / 2) *
                  (‖fcoeff (fun y => (a y : ℂ)) k‖ * ‖fcoeff f (n - k)‖)
                ≤ (2 ^ ((s : ℝ) / 2) * ((1 + (k : ℝ) ^ 2) ^ ((s : ℝ) / 2) *
                    (1 + ((n - k : ℤ) : ℝ) ^ 2) ^ ((s : ℝ) / 2))) *
                  (‖fcoeff (fun y => (a y : ℂ)) k‖ * ‖fcoeff f (n - k)‖) :=
                  mul_le_mul_of_nonneg_right hp (by positivity)
              _ = _ := by ring
        _ = 2 ^ ((s : ℝ) / 2) * ∑' k : ℤ, A k * Bf (n - k) := tsum_mul_left
    have hsq := pow_le_pow_left₀ (by positivity) hnorm_le 2
    rw [mul_pow, mul_pow,
      ← rpow_natCast ((1 + (n : ℝ) ^ 2) ^ ((s : ℝ) / 2)) 2, ← rpow_mul (by positivity),
      ← rpow_natCast ((2 : ℝ) ^ ((s : ℝ) / 2)) 2, ← rpow_mul (by norm_num),
      show (s : ℝ) / 2 * (2 : ℕ) = (s : ℝ) by push_cast; ring, rpow_natCast, rpow_natCast] at hsq
    exact hsq
  have hsum : Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ s * ‖fcoeff (fun y => (a y : ℂ) * f y) n‖ ^ 2) :=
    (hysum.mul_left (2 ^ s)).of_nonneg_of_le (fun _ => by positivity) hpw_n
  refine ⟨hsum, ?_⟩
  have hA_le : (∑' k : ℤ, A k) ^ 2 ≤ (Cw1 s * M) ^ 2 :=
    pow_le_pow_left₀ (tsum_nonneg fun _ => by positivity) ha_wl1_le 2
  have hB_le : ∑' m : ℤ, Bf m ^ 2 ≤ B ^ 2 := by
    simp_rw [hBf_sq]; exact hf_Hs.2
  calc ∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ s * ‖fcoeff (fun y => (a y : ℂ) * f y) n‖ ^ 2
      ≤ ∑' n : ℤ, 2 ^ s * (∑' k : ℤ, A k * Bf (n - k)) ^ 2 :=
        hsum.tsum_le_tsum hpw_n (hysum.mul_left _)
    _ = 2 ^ s * ∑' n : ℤ, (∑' k : ℤ, A k * Bf (n - k)) ^ 2 := tsum_mul_left
    _ ≤ 2 ^ s * ((∑' k : ℤ, A k) ^ 2 * ∑' m : ℤ, Bf m ^ 2) :=
        mul_le_mul_of_nonneg_left hyle (by positivity)
    _ ≤ 2 ^ s * ((Cw1 s * M) ^ 2 * B ^ 2) := by gcongr
    _ = (2 ^ ((s : ℝ) / 2) * Cw1 s * M * B) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, ← rpow_natCast ((2 : ℝ) ^ ((s : ℝ) / 2)) 2,
          ← rpow_mul (by norm_num), show (s : ℝ) / 2 * ((2 : ℕ) : ℝ) = (s : ℝ) by push_cast; ring,
          rpow_natCast]
        ring

/-! ### 1D Sobolev embedding `H^{m+1}(𝕋) ↪ C^m(ℝ)` -/

def Cemb : ℝ := √(∑' n : ℤ, (1 + (n : ℝ) ^ 2)⁻¹)

lemma summable_inv_one_add_sq : Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2)⁻¹) := by
  refine summable_inv_max_sq.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  rw [one_div]
  refine inv_anti₀ (by positivity) ?_
  have h1 : (max (1 : ℝ) |(n : ℝ)|) ^ 2 ≤ 1 + (n : ℝ) ^ 2 := by
    rcases le_total 1 |(n : ℝ)| with h | h
    · rw [max_eq_right h, sq_abs]; linarith
    · rw [max_eq_left h, one_pow]; linarith [sq_nonneg (n : ℝ)]
  exact h1

lemma Cemb_pos : 0 < Cemb := by
  unfold Cemb
  apply Real.sqrt_pos.mpr
  have h0 : (0 : ℝ) < (1 + ((0 : ℤ) : ℝ) ^ 2)⁻¹ := by norm_num
  exact lt_of_lt_of_le h0 (summable_inv_one_add_sq.le_tsum 0 fun _ _ => by positivity)

/-- Cauchy–Schwarz on `ℤ`: `∑' n, |n|^j * ‖c n‖ ≤ Cemb * B` when `HsLe (m+1) f B` and `j ≤ m`. -/
lemma summable_pow_mul_fcoeff_of_HsLe {f : ℝ → ℂ} {m j : ℕ} {B : ℝ}
    (hj : j ≤ m) (hB : 0 ≤ B) (hf : HsLe (m + 1) f B) :
    Summable (fun n : ℤ => |(n : ℝ)| ^ j * ‖fcoeff f n‖) ∧
    ∑' n : ℤ, |(n : ℝ)| ^ j * ‖fcoeff f n‖ ≤ Cemb * B := by
  let a : ℤ → ℝ := fun n => (1 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))
  let b : ℤ → ℝ := fun n => (1 + (n : ℝ) ^ 2) ^ (((m + 1 : ℕ) : ℝ) / 2) * ‖fcoeff f n‖
  have ha2 : Summable (fun n : ℤ => a n ^ 2) := by
    have heq : (fun n : ℤ => a n ^ 2) = fun n : ℤ => (1 + (n : ℝ) ^ 2)⁻¹ := by
      funext n
      simp only [a, ← rpow_natCast ((1 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))) 2,
        ← rpow_mul (by positivity : (0 : ℝ) ≤ 1 + (n : ℝ) ^ 2)]
      norm_num; rw [rpow_neg_one]
    rw [heq]; exact summable_inv_one_add_sq
  have hb2 : Summable (fun n : ℤ => b n ^ 2) := by
    have heq : (fun n : ℤ => b n ^ 2) = fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ (m + 1) * ‖fcoeff f n‖ ^ 2 := by
      funext n
      simp only [b, mul_pow, ← rpow_natCast ((1 + (n : ℝ) ^ 2) ^ (((m + 1 : ℕ) : ℝ) / 2)) 2,
        ← rpow_mul (by positivity : (0 : ℝ) ≤ 1 + (n : ℝ) ^ 2),
        show ((m + 1 : ℕ) : ℝ) / 2 * (2 : ℕ) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, rpow_natCast]
    rw [heq]; exact hf.1
  have hab : ∀ n : ℤ, |(n : ℝ)| ^ j * ‖fcoeff f n‖ ≤ a n * b n := by
    intro n
    have h1 : |(n : ℝ)| ^ j ≤ (1 + (n : ℝ) ^ 2) ^ ((m : ℝ) / 2) := by
      have hsq : |(n : ℝ)| ^ 2 ≤ 1 + (n : ℝ) ^ 2 := by rw [sq_abs]; linarith
      have hj1 : |(n : ℝ)| ^ j ≤ (1 + (n : ℝ) ^ 2) ^ ((j : ℝ) / 2) := by
        have h2 : |(n : ℝ)| ^ j = (|(n : ℝ)| ^ 2) ^ ((j : ℝ) / 2) := by
          rcases eq_or_lt_of_le (abs_nonneg (n : ℝ)) with h0 | hpos
          · rcases Nat.eq_zero_or_pos j with rfl | hj0
            · simp
            · rw [← h0, zero_pow hj0.ne', zero_pow (by norm_num), zero_rpow (by positivity)]
          · rw [← rpow_natCast |(n : ℝ)| 2, ← rpow_mul hpos.le,
              show ((2 : ℕ) : ℝ) * ((j : ℝ) / 2) = (j : ℝ) by push_cast; ring, rpow_natCast]
        rw [h2]
        exact rpow_le_rpow (sq_nonneg _) hsq (by positivity)
      have hj2 : (1 + (n : ℝ) ^ 2) ^ ((j : ℝ) / 2) ≤ (1 + (n : ℝ) ^ 2) ^ ((m : ℝ) / 2) :=
        rpow_le_rpow_of_exponent_le (by nlinarith) (by gcongr)
      exact hj1.trans hj2
    have hab_eq : a n * b n = (1 + (n : ℝ) ^ 2) ^ ((m : ℝ) / 2) * ‖fcoeff f n‖ := by
      simp only [a, b, ← mul_assoc, ← rpow_add (by positivity : (0 : ℝ) < 1 + (n : ℝ) ^ 2)]
      congr 2; push_cast; ring
    rw [hab_eq]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  -- AM-GM / Cauchy–Schwarz: `∑ a_n b_n ≤ √(∑ a_n²) * √(∑ b_n²)`
  have hsum_ab : Summable (fun n : ℤ => a n * b n) := by
    refine ((ha2.add hb2).mul_left (1 / 2)).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    nlinarith [sq_nonneg (a n - b n)]
  have hsum : Summable (fun n : ℤ => |(n : ℝ)| ^ j * ‖fcoeff f n‖) :=
    hsum_ab.of_nonneg_of_le (fun _ => by positivity) hab
  refine ⟨hsum, ?_⟩
  have hcs : ∑' n : ℤ, a n * b n ≤ √(∑' n : ℤ, a n ^ 2) * √(∑' n : ℤ, b n ^ 2) := by
    have hfin : ∀ s : Finset ℤ, (∑ n ∈ s, a n * b n) ^ 2 ≤ (∑ n ∈ s, a n ^ 2) * (∑ n ∈ s, b n ^ 2) :=
      fun s => Finset.sum_mul_sq_le_sq_mul_sq s a b
    have hlimL : Tendsto (fun s : Finset ℤ => (∑ n ∈ s, a n * b n) ^ 2) atTop
        (𝓝 ((∑' n : ℤ, a n * b n) ^ 2)) := hsum_ab.hasSum.pow 2
    have hlimR : Tendsto (fun s : Finset ℤ => (∑ n ∈ s, a n ^ 2) * (∑ n ∈ s, b n ^ 2)) atTop
        (𝓝 ((∑' n : ℤ, a n ^ 2) * (∑' n : ℤ, b n ^ 2))) := Tendsto.mul ha2.hasSum hb2.hasSum
    have hsq := le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall hfin)
    have h1 : ∑' n : ℤ, a n * b n ≤ √((∑' n : ℤ, a n ^ 2) * (∑' n : ℤ, b n ^ 2)) := by
      rw [← Real.sqrt_sq (tsum_nonneg fun _ => by positivity)]
      exact Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_mul (tsum_nonneg fun _ => sq_nonneg _)] at h1
  have ha_eq : √(∑' n : ℤ, a n ^ 2) = Cemb := by
    unfold Cemb; congr 1; refine tsum_congr fun n => ?_
    simp only [a, ← rpow_natCast ((1 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))) 2,
      ← rpow_mul (by positivity : (0 : ℝ) ≤ 1 + (n : ℝ) ^ 2)]
    norm_num; rw [rpow_neg_one]
  have hb_le : √(∑' n : ℤ, b n ^ 2) ≤ B := by
    have hle : ∑' n : ℤ, b n ^ 2 ≤ B ^ 2 := by
      have heq : (fun n : ℤ => b n ^ 2) = fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ (m + 1) * ‖fcoeff f n‖ ^ 2 := by
        funext n
        simp only [b, mul_pow, ← rpow_natCast ((1 + (n : ℝ) ^ 2) ^ (((m + 1 : ℕ) : ℝ) / 2)) 2,
          ← rpow_mul (by positivity : (0 : ℝ) ≤ 1 + (n : ℝ) ^ 2),
          show ((m + 1 : ℕ) : ℝ) / 2 * (2 : ℕ) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, rpow_natCast]
      rw [heq]; exact hf.2
    calc √(∑' n : ℤ, b n ^ 2) ≤ √(B ^ 2) := Real.sqrt_le_sqrt hle
      _ = B := Real.sqrt_sq hB
  calc ∑' n : ℤ, |(n : ℝ)| ^ j * ‖fcoeff f n‖
      ≤ ∑' n : ℤ, a n * b n := hsum.tsum_le_tsum hab hsum_ab
    _ ≤ √(∑' n : ℤ, a n ^ 2) * √(∑' n : ℤ, b n ^ 2) := hcs
    _ ≤ Cemb * B := by rw [ha_eq]; exact mul_le_mul_of_nonneg_left hb_le Cemb_pos.le

/-- `iteratedDeriv k (fun y => c * cexp (I * n * y)) y = c * (I * n)^k * cexp (I * n * y)`. -/
lemma iteratedDeriv_cexp_mode (c : ℂ) (n : ℤ) :
    ∀ k : ℕ, ∀ y : ℝ,
      iteratedDeriv k (fun t : ℝ => c * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))) y =
        c * (Complex.I * (n : ℂ)) ^ k * Complex.exp (Complex.I * (n : ℂ) * (y : ℂ)) := by
  intro k
  induction k with
  | zero => intro y; simp
  | succ k ih =>
    intro y
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun t : ℝ => c * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))) =
        fun t : ℝ => c * (Complex.I * (n : ℂ)) ^ k * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) from funext ih]
    have h1 : HasDerivAt (fun t : ℝ => (Complex.I * (n : ℂ)) * (t : ℂ)) (Complex.I * (n : ℂ)) y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (Complex.I * (n : ℂ))
    have h2 := (h1.cexp).const_mul (c * (Complex.I * (n : ℂ)) ^ k)
    rw [h2.deriv, pow_succ]; ring

/-- Sobolev embedding `H^{m+1}(𝕋) ↪ C^m(ℝ)` with explicit uniform derivative bound `Cemb * B`. -/
theorem contDiff_and_iteratedDeriv_le_of_HsLe {f : ℝ → ℝ} {m : ℕ} {B : ℝ}
    (hcont : Continuous f) (hper : Function.Periodic f (2 * π))
    (hB : 0 ≤ B) (hf : HsLe (m + 1) (fun y => (f y : ℂ)) B) :
    ContDiff ℝ m f ∧ ∀ j ≤ m, ∀ y : ℝ, |iteratedDeriv j f y| ≤ Cemb * B := by
  let g : ℤ → ℝ → ℂ := fun n y => fcoeff (fun t => (f t : ℂ)) n * Complex.exp (Complex.I * (n : ℂ) * (y : ℂ))
  have hsum0 : Summable (fcoeff (fun t => (f t : ℂ))) := by
    have h0 := (summable_pow_mul_fcoeff_of_HsLe (j := 0) (Nat.zero_le m) hB hf).1
    exact (by simpa using h0 : Summable (fun n => ‖fcoeff (fun t => (f t : ℂ)) n‖)).of_norm
  have hfeq : (fun y : ℝ => (f y : ℂ)) = fun y => ∑' n : ℤ, g n y := by
    funext y
    exact (hasSum_fourier_of_summable (Complex.continuous_ofReal.comp hcont)
      (fun t => by simp [hper t]) hsum0 y).tsum_eq.symm
  have hg_cd : ∀ n : ℤ, ContDiff ℝ m (g n) := fun n => by
    have h1 : ContDiff ℝ m (fun y : ℝ => Complex.I * (n : ℂ) * (y : ℂ)) :=
      contDiff_const.mul Complex.ofRealCLM.contDiff
    exact contDiff_const.mul (Complex.contDiff_exp.of_le le_top |>.comp h1)
  have hg_bound : ∀ (k : ℕ) (n : ℤ) (y : ℝ), (k : ℕ∞) ≤ (m : ℕ∞) →
      ‖iteratedFDeriv ℝ k (g n) y‖ ≤ |(n : ℝ)| ^ k * ‖fcoeff (fun t => (f t : ℂ)) n‖ := by
    intro k n y _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_cexp_mode,
      norm_mul, norm_mul, norm_cexp_I_mul, mul_one, norm_pow, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_intCast]
    ring_nf; rfl
  have hv_sum : ∀ k : ℕ, (k : ℕ∞) ≤ (m : ℕ∞) →
      Summable (fun n : ℤ => |(n : ℝ)| ^ k * ‖fcoeff (fun t => (f t : ℂ)) n‖) := fun k hk =>
    (summable_pow_mul_fcoeff_of_HsLe (Nat.cast_le.mp hk) hB hf).1
  have hcdC : ContDiff ℝ m (fun y : ℝ => (f y : ℂ)) := by
    rw [hfeq]; exact contDiff_tsum hg_cd hv_sum hg_bound
  have hcdR : ContDiff ℝ m f := by
    have hre : f = fun y => Complex.reCLM ((f y : ℂ)) := by funext y; simp
    rw [hre]; exact Complex.reCLM.contDiff.comp hcdC
  refine ⟨hcdR, fun j hj y => ?_⟩
  have hnorm_eq : |iteratedDeriv j f y| = ‖iteratedFDeriv ℝ j (fun t : ℝ => (f t : ℂ)) y‖ := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_ofReal_comp f j (hcdR.of_le (by exact_mod_cast hj)) y,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, hfeq,
    iteratedFDeriv_tsum hg_cd hv_sum hg_bound (by exact_mod_cast hj)]
  have hsum_j : Summable (fun n : ℤ => ‖iteratedFDeriv ℝ j (g n) y‖) :=
    (hv_sum j (by exact_mod_cast hj)).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => hg_bound j n y (by exact_mod_cast hj))
  calc ‖∑' n : ℤ, iteratedFDeriv ℝ j (g n) y‖
      ≤ ∑' n : ℤ, ‖iteratedFDeriv ℝ j (g n) y‖ := norm_tsum_le_tsum_norm hsum_j
    _ ≤ ∑' n : ℤ, |(n : ℝ)| ^ j * ‖fcoeff (fun t => (f t : ℂ)) n‖ :=
        hsum_j.tsum_le_tsum (fun n => hg_bound j n y (by exact_mod_cast hj))
          (hv_sum j (by exact_mod_cast hj))
    _ ≤ Cemb * B := (summable_pow_mul_fcoeff_of_HsLe hj hB hf).2

/-! ### Part 4: `gkerRaw`, `gkerTRaw`, and exact `H^s → H^{s+1}` Fourier multiplier -/

/-- The Bessel kernel `G_κ` on `ℝ` (definitionally identical to `SQG.gker`). -/
def gkerRaw (κ v : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ t in Ioi (0 : ℝ), Real.exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t

/-- Periodized Bessel kernel on `𝕋 = ℝ / 2πℤ` (definitionally identical to `SQG.gkerT`). -/
def gkerTRaw (κ v : ℝ) : ℝ := ∑' n : ℤ, gkerRaw κ (v + 2 * π * n)

/-- Periodic convolution with `gkerTRaw κ` on `[-π, π]`. -/
def gkerTRawConv (κ : ℝ) (h : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ y' in (-π)..π, gkerTRaw κ (y - y') * h y'

lemma gkerRaw_nonneg (κ v : ℝ) : 0 ≤ gkerRaw κ v := by
  unfold gkerRaw
  exact mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_Ioi fun t ht => div_nonneg (Real.exp_pos _).le (mem_Ioi.mp ht).le)

lemma gkerRaw_even (κ v : ℝ) : gkerRaw κ (-v) = gkerRaw κ v := by
  unfold gkerRaw; simp

private lemma rpow_le_exp_aux {x p : ℝ} (hx : 0 < x) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    x ^ p ≤ Real.exp x := by
  have h1 : x ^ p ≤ 1 + x := by
    rcases le_or_gt x 1 with hx1 | hx1
    · exact (rpow_le_one hx.le hx1 hp0).trans (by linarith)
    · have := rpow_le_rpow_of_exponent_le hx1.le hp1
      rw [rpow_one] at this; linarith
  exact h1.trans (by linarith [Real.add_one_le_exp x])

private lemma gkerRaw_integrand_le {a p t : ℝ} (ha : 0 < a) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (ht : 0 < t) :
    Real.exp (-t - a / t) / t ≤ a ^ (-p) * (t ^ (p - 1) * Real.exp (-t)) := by
  have hat : 0 < a / t := div_pos ha ht
  have hexp : (a / t) ^ p ≤ Real.exp (a / t) := rpow_le_exp_aux hat hp0.le hp1
  have hinv : Real.exp (-(a / t)) ≤ (a / t) ^ (-p) := by
    rw [Real.exp_neg, rpow_neg hat.le]
    exact inv_anti₀ (rpow_pos_of_pos hat p) hexp
  have hsplit : Real.exp (-t - a / t) = Real.exp (-t) * Real.exp (-(a / t)) := by
    rw [← Real.exp_add]; ring_nf
  rw [hsplit]
  calc Real.exp (-t) * Real.exp (-(a / t)) / t
      ≤ Real.exp (-t) * (a / t) ^ (-p) / t := by gcongr
    _ = a ^ (-p) * (t ^ (p - 1) * Real.exp (-t)) := by
      rw [div_rpow ha.le ht.le, rpow_sub ht, rpow_one, rpow_neg ht.le p, div_inv_eq_mul]; ring

lemma gkerRaw_integrableOn {κ v : ℝ} (hκ : 0 < κ) (hv : v ≠ 0) :
    IntegrableOn (fun t : ℝ => Real.exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) (Ioi (0 : ℝ)) := by
  have ha : 0 < κ ^ 2 * v ^ 2 / 4 := by positivity
  have h0 : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi (0 : ℝ)) := by
    simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
  have hdom : IntegrableOn
      (fun t : ℝ => (κ ^ 2 * v ^ 2 / 4) ^ (-1 : ℝ) * (t ^ ((1 : ℝ) - 1) * Real.exp (-t)))
      (Ioi (0 : ℝ)) :=
    (h0.congr_fun (fun t _ => by simp) measurableSet_Ioi).const_mul _
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  have ht0 : 0 < t := mem_Ioi.mp ht
  rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le ht0.le),
    show κ ^ 2 * v ^ 2 / (4 * t) = (κ ^ 2 * v ^ 2 / 4) / t by ring]
  exact gkerRaw_integrand_le ha zero_lt_one le_rfl ht0

lemma gkerRaw_le_rpow {κ v p : ℝ} (hκ : 0 < κ) (hv : v ≠ 0) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    gkerRaw κ v ≤ (2 * π)⁻¹ * (Real.Gamma p * (κ ^ 2 * v ^ 2 / 4) ^ (-p)) := by
  have ha : 0 < κ ^ 2 * v ^ 2 / 4 := by positivity
  have hG : ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-t) = Real.Gamma p := by
    have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := p) (r := 1) hp0 one_pos
    simpa [one_mul, div_one, one_rpow] using this
  have h0 : IntegrableOn (fun t : ℝ => t ^ (p - 1) * Real.exp (-t)) (Ioi (0 : ℝ)) := by
    by_contra hnot
    have h1 := integral_undef hnot
    rw [hG] at h1
    exact (Real.Gamma_pos_of_pos hp0).ne' h1
  unfold gkerRaw
  have hint : ∫ t in Ioi (0 : ℝ), Real.exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t ≤
      ∫ t in Ioi (0 : ℝ), (κ ^ 2 * v ^ 2 / 4) ^ (-p) * (t ^ (p - 1) * Real.exp (-t)) := by
    refine setIntegral_mono_on (gkerRaw_integrableOn hκ hv) (h0.const_mul _) measurableSet_Ioi
      fun t ht => ?_
    rw [show κ ^ 2 * v ^ 2 / (4 * t) = (κ ^ 2 * v ^ 2 / 4) / t by ring]
    exact gkerRaw_integrand_le ha hp0 hp1 (mem_Ioi.mp ht)
  rw [integral_const_mul, hG] at hint
  have := mul_le_mul_of_nonneg_left hint (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹)
  linarith

lemma gkerRaw_le_inv_sq {κ v : ℝ} (hκ : 0 < κ) (hv : v ≠ 0) :
    gkerRaw κ v ≤ 2 / (π * κ ^ 2 * v ^ 2) := by
  have h := gkerRaw_le_rpow hκ hv zero_lt_one le_rfl
  rw [Real.Gamma_one, one_mul, rpow_neg_one] at h
  refine h.trans (le_of_eq ?_)
  field_simp; ring

def CgkerRaw : ℝ := (2 * π)⁻¹ * Real.Gamma (1 / 6 : ℝ) * (4 : ℝ) ^ (1 / 6 : ℝ)

lemma CgkerRaw_pos : 0 < CgkerRaw := by
  unfold CgkerRaw
  have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 6)
  positivity

lemma gkerRaw_le_rpow_neg_third {κ v : ℝ} (hκ : 0 < κ) (hv : v ≠ 0) :
    gkerRaw κ v ≤ CgkerRaw * (κ * |v|) ^ (-(1 / 3 : ℝ)) := by
  have h := gkerRaw_le_rpow hκ hv (p := 1 / 6) (by norm_num) (by norm_num)
  refine h.trans (le_of_eq ?_)
  have habs : 0 < κ * |v| := mul_pos hκ (abs_pos.mpr hv)
  have hsq : κ ^ 2 * v ^ 2 = (κ * |v|) ^ 2 := by rw [mul_pow, sq_abs]
  rw [hsq, div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 4),
    rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul,
    show ((κ * |v|) ^ 2) ^ (-(1 / 6 : ℝ)) = (κ * |v|) ^ (-(1 / 3 : ℝ)) by
      rw [← rpow_natCast (κ * |v|) 2, ← rpow_mul habs.le]; norm_num]
  unfold CgkerRaw; ring

lemma measurable_gkerRaw (κ : ℝ) : Measurable (gkerRaw κ) := by
  unfold gkerRaw
  have hprod : Measurable (Function.uncurry fun (v t : ℝ) =>
      Real.exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) := by
    change Measurable (fun p : ℝ × ℝ => Real.exp (-p.2 - κ ^ 2 * p.1 ^ 2 / (4 * p.2)) / p.2)
    fun_prop
  exact (hprod.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable.const_mul _

/-- Complex Gaussian Fourier transform:
`∫_ℝ exp(-a x²) exp(-i ξ x) dx = √(π / a) exp(-ξ² / (4a))`. -/
lemma integral_exp_neg_mul_sq_mul_cexp {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    ∫ x : ℝ, (Real.exp (-a * x ^ 2) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) =
      ((√(π / a) * Real.exp (-ξ ^ 2 / (4 * a)) : ℝ) : ℂ) := by
  have hre : 0 < (a : ℂ).re := by simp [ha]
  have hgauss := fourierIntegral_gaussian hre (-(ξ : ℂ))
  have hfn : (fun x : ℝ => (Real.exp (-a * x ^ 2) : ℂ) *
      Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))) =
      fun x : ℝ => Complex.exp (Complex.I * (-(ξ : ℂ)) * (x : ℂ)) *
        Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2) := by
    funext x
    rw [Complex.ofReal_exp, mul_comm]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [hfn, hgauss]
  have hcpow : ((π : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) = (√(π / a) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ← Complex.ofReal_div,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_cpow (div_nonneg pi_pos.le ha.le)]
  have hexp : Complex.exp (-(-(ξ : ℂ)) ^ 2 / (4 * (a : ℂ))) =
      (Real.exp (-ξ ^ 2 / (4 * a)) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hcpow, hexp, Complex.ofReal_mul]

/-- Exact Fourier transform of `gkerRaw κ` on `ℝ`:
`∫_ℝ gkerRaw κ v * exp(-i ξ v) dv = (κ² + ξ²)^{-1/2}`. -/
theorem integral_gkerRaw_cexp {κ : ℝ} (hκ : 0 < κ) (ξ : ℝ) :
    ∫ v : ℝ, (gkerRaw κ v : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (v : ℂ)) =
      (((κ ^ 2 + ξ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  let μt : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ × ℝ → ℂ := fun p =>
    ((2 * π : ℝ)⁻¹ : ℂ) *
      ((Real.exp (-p.2 - κ ^ 2 * p.1 ^ 2 / (4 * p.2)) / p.2 : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (ξ : ℂ) * (p.1 : ℂ))
  -- Joint integrability of `F` on `volume.prod μt`
  have hF_meas : AEStronglyMeasurable F (volume.prod μt) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold F; fun_prop
  have hF_int : Integrable F (volume.prod μt) := by
    rw [integrable_prod_iff' hF_meas]
    have hnorm : ∀ p : ℝ × ℝ, 0 < p.2 → ‖F p‖ =
        (2 * π)⁻¹ * (Real.exp (-p.2) / p.2) * Real.exp (-(κ ^ 2 / (4 * p.2)) * p.1 ^ 2) := by
      intro p hp
      have harg : -p.2 - κ ^ 2 * p.1 ^ 2 / (4 * p.2) = -p.2 + -(κ ^ 2 / (4 * p.2)) * p.1 ^ 2 := by
        ring
      simp only [F, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos pi_pos,
        abs_of_nonneg (div_nonneg (Real.exp_pos _).le hp.le)]
      have hexp1 : ‖Complex.exp (-Complex.I * (ξ : ℂ) * (p.1 : ℂ))‖ = 1 := by
        rw [show -Complex.I * (ξ : ℂ) * (p.1 : ℂ) = (((-ξ * p.1 : ℝ) : ℂ) * Complex.I) by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, mul_one, harg, Real.exp_add]
      ring
    constructor
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht0 : 0 < t := mem_Ioi.mp ht
      have hgauss : Integrable (fun v : ℝ => Real.exp (-(κ ^ 2 / (4 * t)) * v ^ 2)) :=
        integrable_exp_neg_mul_sq (by positivity)
      have hdom := (hgauss.const_mul ((2 * π)⁻¹ * (Real.exp (-t) / t)))
      refine hdom.mono' (by unfold F; fun_prop) (Eventually.of_forall fun v => ?_)
      rw [hnorm (v, t) ht0]
    · have hinner : ∀ t : ℝ, 0 < t → ∫ v : ℝ, ‖F (v, t)‖ =
          (κ * √π)⁻¹ * (t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t)) := by
        intro t ht
        have hcongr : (fun v : ℝ => ‖F (v, t)‖) =
            fun v : ℝ => ((2 * π)⁻¹ * (Real.exp (-t) / t)) *
              Real.exp (-(κ ^ 2 / (4 * t)) * v ^ 2) := funext fun v => hnorm (v, t) ht
        rw [hcongr, integral_const_mul, integral_gaussian (κ ^ 2 / (4 * t))]
        have hsqrt : √(π / (κ ^ 2 / (4 * t))) = 2 * √π * √t / κ := by
          rw [show π / (κ ^ 2 / (4 * t)) = (4 * π * t) / κ ^ 2 by field_simp,
            Real.sqrt_div (by positivity), Real.sqrt_sq hκ.le,
            Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        rw [hsqrt, show t ^ ((1 / 2 : ℝ) - 1) = (√t)⁻¹ by
          rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, rpow_neg ht.le, Real.sqrt_eq_rpow]]
        have hpi : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
        have hts : √t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
        have ht_eq : t = √t * √t := (Real.mul_self_sqrt ht.le).symm
        have hpi_eq : π = √π * √π := (Real.mul_self_sqrt pi_pos.le).symm
        calc (2 * π)⁻¹ * (Real.exp (-t) / t) * (2 * √π * √t / κ)
            = (2 * (√π * √π))⁻¹ * (Real.exp (-t) / (√t * √t)) * (2 * √π * √t / κ) := by
              rw [← ht_eq, ← hpi_eq]
          _ = (κ * √π)⁻¹ * ((√t)⁻¹ * Real.exp (-t)) := by field_simp
      have hG : ∫ t in Ioi (0 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t) = Real.Gamma (1 / 2) := by
        have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := 1) (by norm_num) one_pos
        simpa [one_mul, div_one, one_rpow] using this
      have hgam_int : IntegrableOn (fun t : ℝ => t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t)) (Ioi 0) := by
        by_contra hnot
        have := integral_undef hnot
        rw [hG] at this
        exact (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne' this
      exact (hgam_int.const_mul (κ * √π)⁻¹).congr
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht =>
          (hinner t (mem_Ioi.mp ht)).symm))
  -- Rewrite LHS as `∫ v, ∫ t in Ioi 0, F (v, t)` and swap by Fubini
  have hLHS : ∫ v : ℝ, (gkerRaw κ v : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (v : ℂ)) =
      ∫ v : ℝ, ∫ t in Ioi (0 : ℝ), F (v, t) := by
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only [gkerRaw, F]
    rw [Complex.ofReal_mul]
    have hstep : ∀ t : ℝ, ((2 * π : ℝ)⁻¹ : ℂ) *
        ((Real.exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (ξ : ℂ) * (v : ℂ)) =
        (((2 * π : ℝ)⁻¹ : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (v : ℂ))) *
        ((Real.exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t : ℝ) : ℂ) := fun t => by ring
    simp_rw [hstep, integral_const_mul]
    have hofR : (∫ t in Ioi (0 : ℝ), ((Real.exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t : ℝ) : ℂ)) =
        ((∫ t in Ioi (0 : ℝ), Real.exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t : ℝ) : ℂ) :=
      integral_ofReal
    rw [hofR]
    push_cast; ring
  rw [hLHS, integral_integral_swap hF_int]
  -- Evaluate the inner `v`-integral for each `t > 0`
  have hinner_eval : ∀ t ∈ Ioi (0 : ℝ), ∫ v : ℝ, F (v, t) =
      (((κ * √π)⁻¹ * (t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((κ ^ 2 + ξ ^ 2) / κ ^ 2) * t)) : ℝ) : ℂ) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hsplit : ∀ v : ℝ, F (v, t) =
        (((2 * π)⁻¹ * (Real.exp (-t) / t) : ℝ) : ℂ) *
          ((Real.exp (-(κ ^ 2 / (4 * t)) * v ^ 2) : ℂ) *
            Complex.exp (-Complex.I * (ξ : ℂ) * (v : ℂ))) := fun v => by
      unfold F
      have harg : -t - κ ^ 2 * v ^ 2 / (4 * t) = -t + -(κ ^ 2 / (4 * t)) * v ^ 2 := by ring
      rw [harg, Real.exp_add]
      push_cast; ring
    simp_rw [hsplit]
    rw [integral_const_mul, integral_exp_neg_mul_sq_mul_cexp (by positivity : 0 < κ ^ 2 / (4 * t)) ξ]
    rw [← Complex.ofReal_mul]
    congr 1
    have hsqrt : √(π / (κ ^ 2 / (4 * t))) = 2 * √π * √t / κ := by
      rw [show π / (κ ^ 2 / (4 * t)) = (4 * π * t) / κ ^ 2 by field_simp,
        Real.sqrt_div (by positivity), Real.sqrt_sq hκ.le,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hsqrt, show t ^ ((1 / 2 : ℝ) - 1) = (√t)⁻¹ by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, rpow_neg ht0.le, Real.sqrt_eq_rpow]]
    have hpi : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
    have hts : √t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
    have ht_eq : t = √t * √t := (Real.mul_self_sqrt ht0.le).symm
    have hpi_eq : π = √π * √π := (Real.mul_self_sqrt pi_pos.le).symm
    have hexp_comb : Real.exp (-t) * Real.exp (-ξ ^ 2 / (4 * (κ ^ 2 / (4 * t)))) =
        Real.exp (-((κ ^ 2 + ξ ^ 2) / κ ^ 2) * t) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    calc (2 * π)⁻¹ * (Real.exp (-t) / t) *
          (2 * √π * √t / κ * Real.exp (-ξ ^ 2 / (4 * (κ ^ 2 / (4 * t)))))
        = (2 * (√π * √π))⁻¹ * ((√t * √t)⁻¹ * (2 * √π * √t / κ)) *
            (Real.exp (-t) * Real.exp (-ξ ^ 2 / (4 * (κ ^ 2 / (4 * t))))) := by
          rw [← ht_eq, ← hpi_eq]; ring
      _ = (κ * √π)⁻¹ * ((√t)⁻¹ * Real.exp (-((κ ^ 2 + ξ ^ 2) / κ ^ 2) * t)) := by
          rw [hexp_comb]; field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hinner_eval]
  have hofR : ∫ t in Ioi (0 : ℝ),
      (((κ * √π)⁻¹ * (t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((κ ^ 2 + ξ ^ 2) / κ ^ 2) * t)) : ℝ) : ℂ) =
      ((∫ t in Ioi (0 : ℝ),
        (κ * √π)⁻¹ * (t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((κ ^ 2 + ξ ^ 2) / κ ^ 2) * t)) : ℝ) : ℂ) := by
    exact integral_ofReal
  rw [hofR]
  congr 1
  rw [integral_const_mul]
  have hr : 0 < (κ ^ 2 + ξ ^ 2) / κ ^ 2 := by positivity
  have hgam := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (1 / 2 : ℝ))
    (r := (κ ^ 2 + ξ ^ 2) / κ ^ 2) (by norm_num) hr
  have hneg : (fun t : ℝ => t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((κ ^ 2 + ξ ^ 2) / κ ^ 2) * t)) =
      fun t : ℝ => t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(((κ ^ 2 + ξ ^ 2) / κ ^ 2) * t)) := by
    funext t; ring_nf
  rw [hneg, hgam, Real.Gamma_one_half_eq]
  rw [one_div, inv_rpow hr.le, div_rpow (by positivity) (by positivity),
    show (κ ^ 2) ^ (1 / 2 : ℝ) = κ by
      rw [← rpow_natCast κ 2, ← rpow_mul hκ.le]; norm_num,
    rpow_neg (by positivity)]
  have hpi : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  field_simp

lemma gkerRaw_integrable {κ : ℝ} (hκ : 0 < κ) : Integrable (gkerRaw κ) := by
  have hC : Integrable (fun v : ℝ => (gkerRaw κ v : ℂ)) := by
    by_contra hnot
    have h0 := integral_undef hnot
    have h1 := integral_gkerRaw_cexp hκ 0
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, sq,
      add_zero] at h1
    rw [h0] at h1
    have hpos : (0 : ℝ) < (κ * κ) ^ (-(1 / 2 : ℝ)) := rpow_pos_of_pos (mul_pos hκ hκ) _
    exact hpos.ne' (Complex.ofReal_eq_zero.mp h1.symm)
  simpa using Complex.reCLM.integrable_comp hC

lemma gkerTRaw_nonneg (κ v : ℝ) : 0 ≤ gkerTRaw κ v :=
  tsum_nonneg fun _ => gkerRaw_nonneg _ _

lemma gkerTRaw_even (κ v : ℝ) : gkerTRaw κ (-v) = gkerTRaw κ v := by
  unfold gkerTRaw
  rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
  refine tsum_congr fun n => ?_
  have : -v + 2 * π * (-n : ℤ) = -(v + 2 * π * (n : ℤ)) := by push_cast; ring
  rw [Equiv.neg_apply, this, gkerRaw_even]

lemma gkerTRaw_periodic (κ : ℝ) : Function.Periodic (gkerTRaw κ) (2 * π) := by
  intro v
  unfold gkerTRaw
  rw [← Equiv.tsum_eq (Equiv.addRight (-1 : ℤ))]
  refine tsum_congr fun n => ?_
  congr 1
  change v + 2 * π + 2 * π * ((n + (-1 : ℤ) : ℤ) : ℝ) = v + 2 * π * (n : ℝ)
  push_cast; ring

lemma measurable_gkerTRaw (κ : ℝ) : Measurable (gkerTRaw κ) := by
  unfold gkerTRaw
  exact Measurable.tsum fun n => (measurable_gkerRaw κ).comp (measurable_id.add measurable_const)

/-- Exact Fourier integral of `gkerTRaw κ` on `[-π, π]`:
`∫_{-π}^π gkerTRaw κ v * exp(-i n v) dv = (κ² + n²)^{-1/2}`. -/
theorem integral_gkerTRaw_cexp {κ : ℝ} (hκ : 0 < κ) (n : ℤ) :
    ∫ v in (-π)..π, (gkerTRaw κ v : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (v : ℂ)) =
      (((κ ^ 2 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  have hint_g : Integrable (gkerRaw κ) := gkerRaw_integrable hκ
  let S : ℤ → Set ℝ := fun m => Ioc (-π + 2 * π * m) (π + 2 * π * m)
  have hS_meas : ∀ m : ℤ, MeasurableSet (S m) := fun _ => measurableSet_Ioc
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro m₁ m₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (m₁ : ℝ) + 1 ≤ m₂ := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      nlinarith [hx₁.2, hx₂.1, pi_pos]
    · have : (m₂ : ℝ) + 1 ≤ m₁ := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      nlinarith [hx₂.2, hx₁.1, pi_pos]
  have hS_union : (⋃ m : ℤ, S m) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true, S, mem_Ioc]
    let m : ℤ := ⌈(x - π) / (2 * π)⌉
    refine ⟨m, ?_, ?_⟩
    · have hm2 : (m : ℝ) < (x - π) / (2 * π) + 1 := Int.ceil_lt_add_one _
      have hm2' : (m : ℝ) - 1 < (x - π) / (2 * π) := by linarith
      have h2 := (lt_div_iff₀ Real.two_pi_pos).mp hm2'
      nlinarith
    · have hm : (x - π) / (2 * π) ≤ m := Int.le_ceil _
      have h1 := (div_le_iff₀ Real.two_pi_pos).mp hm
      nlinarith
  have hshift_lint : ∀ m : ℤ,
      ∫⁻ v in Ioc (-π) π, ‖(gkerRaw κ (v + 2 * π * m) : ℂ) *
        Complex.exp (-Complex.I * (n : ℂ) * (v : ℂ))‖ₑ =
      ∫⁻ w in S m, ‖gkerRaw κ w‖ₑ := by
    intro m
    have hnorm : ∀ v : ℝ, ‖(gkerRaw κ (v + 2 * π * m) : ℂ) *
        Complex.exp (-Complex.I * (n : ℂ) * (v : ℂ))‖ₑ = ‖gkerRaw κ (v + 2 * π * m)‖ₑ := fun v => by
      rw [← ofReal_norm, ← ofReal_norm, norm_mul, norm_cexp_neg_I_mul, mul_one, Complex.norm_real]
    simp_rw [hnorm]
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator (hS_meas m),
      ← lintegral_sub_right_eq_self _ (2 * π * m)]
    refine lintegral_congr fun w => ?_
    by_cases hw : w ∈ S m
    · have hw' : w - 2 * π * m ∈ Ioc (-π) π := ⟨by linarith [hw.1], by linarith [hw.2]⟩
      rw [indicator_of_mem hw', indicator_of_mem hw, sub_add_cancel]
    · have hw' : w - 2 * π * m ∉ Ioc (-π) π := fun h => hw ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [indicator_of_notMem hw', indicator_of_notMem hw]
  have hnorm_sum : ∑' m : ℤ, ∫⁻ v in Ioc (-π) π,
      ‖(gkerRaw κ (v + 2 * π * m) : ℂ) *
        Complex.exp (-Complex.I * (n : ℂ) * (v : ℂ))‖ₑ ≠ ⊤ := by
    simp_rw [hshift_lint]
    rw [← lintegral_iUnion hS_meas hS_disj, hS_union, Measure.restrict_univ]
    exact hint_g.2.ne
  have hmeas : ∀ m : ℤ, AEStronglyMeasurable
      (fun v : ℝ => (gkerRaw κ (v + 2 * π * m) : ℂ) *
        Complex.exp (-Complex.I * (n : ℂ) * (v : ℂ)))
      (volume.restrict (Ioc (-π) π)) := fun m => by
    have h1 : Measurable (fun v : ℝ => (gkerRaw κ (v + 2 * π * m) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        ((measurable_gkerRaw κ).comp (measurable_id.add measurable_const))
    have h2 : Continuous (fun v : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (v : ℂ))) := by fun_prop
    exact h1.aestronglyMeasurable.mul h2.aestronglyMeasurable
  have hswap := integral_tsum hmeas hnorm_sum
  have hLHS : ∫ v in (-π)..π, (gkerTRaw κ v : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (v : ℂ)) =
      ∫ v in Ioc (-π) π, ∑' m : ℤ, (gkerRaw κ (v + 2 * π * m) : ℂ) *
        Complex.exp (-Complex.I * (n : ℂ) * (v : ℂ)) := by
    rw [intervalIntegral.integral_of_le neg_pi_lt_pi.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun v _ => ?_
    unfold gkerTRaw
    rw [Complex.ofReal_tsum, ← tsum_mul_right]
  rw [hLHS, hswap]
  have hterm : ∀ m : ℤ, ∫ v in Ioc (-π) π, (gkerRaw κ (v + 2 * π * m) : ℂ) *
      Complex.exp (-Complex.I * (n : ℂ) * (v : ℂ)) =
      ∫ w in S m, (gkerRaw κ w : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (w : ℂ)) := by
    intro m
    have hper : ∀ v : ℝ, Complex.exp (-Complex.I * (n : ℂ) * (v : ℂ)) =
        Complex.exp (-Complex.I * (n : ℂ) * ((v + 2 * π * m : ℝ) : ℂ)) := fun v => by
      have hexp : Complex.exp (-Complex.I * (n : ℂ) * ((2 * π * m : ℝ) : ℂ)) = 1 := by
        rw [show -Complex.I * (n : ℂ) * ((2 * π * m : ℝ) : ℂ) =
          ((-n * m : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I]
      calc Complex.exp (-Complex.I * (n : ℂ) * (v : ℂ))
          = Complex.exp (-Complex.I * (n : ℂ) * (v : ℂ)) *
              Complex.exp (-Complex.I * (n : ℂ) * ((2 * π * m : ℝ) : ℂ)) := by rw [hexp, mul_one]
        _ = Complex.exp (-Complex.I * (n : ℂ) * ((v + 2 * π * m : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hfn : (fun v : ℝ => (gkerRaw κ (v + 2 * π * m) : ℂ) *
        Complex.exp (-Complex.I * (n : ℂ) * (v : ℂ))) =
        fun v : ℝ => (gkerRaw κ (v + 2 * π * m) : ℂ) *
          Complex.exp (-Complex.I * (n : ℂ) * ((v + 2 * π * m : ℝ) : ℂ)) :=
      funext fun v => by rw [hper v]
    rw [hfn, ← intervalIntegral.integral_of_le neg_pi_lt_pi.le,
      intervalIntegral.integral_comp_add_right
        (fun w => (gkerRaw κ w : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (w : ℂ))) (2 * π * m),
      intervalIntegral.integral_of_le (by linarith [pi_pos])]
  simp_rw [hterm]
  have hf_int : Integrable (fun w : ℝ => (gkerRaw κ w : ℂ) *
      Complex.exp (-Complex.I * (n : ℂ) * (w : ℂ))) := by
    refine hint_g.mono' ?_ (Eventually.of_forall fun w => ?_)
    · have h1 : Measurable (fun w : ℝ => (gkerRaw κ w : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (measurable_gkerRaw κ)
      have h2 : Continuous (fun w : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (w : ℂ))) := by fun_prop
      exact h1.aestronglyMeasurable.mul h2.aestronglyMeasurable
    · rw [norm_mul, norm_cexp_neg_I_mul, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (gkerRaw_nonneg _ _)]
  rw [← integral_iUnion hS_meas hS_disj hf_int.integrableOn, hS_union, setIntegral_univ]
  exact integral_gkerRaw_cexp hκ (n : ℝ)

/-- Every translate `y' ↦ gkerTRaw κ (y - y')` belongs to `L²([-π, π])`. -/
lemma gkerTRaw_sub_memLp {κ : ℝ} (hκ : 0 < κ) (y : ℝ) :
    MemLp (fun y' : ℝ => (gkerTRaw κ (y - y') : ℂ)) 2 (volume.restrict (Icc (-π) π)) := by
  have : IsFiniteMeasure (volume.restrict (Icc (-π) π)) := inferInstance
  -- Shift `y` into `(-π, π]` by `2π`-periodicity of `gkerTRaw κ`
  let y₀ : ℝ := toIocMod Real.two_pi_pos (-π) y
  have hy₀_mem : y₀ ∈ Ioc (-π) π := by
    have h := toIocMod_mem_Ioc Real.two_pi_pos (-π) y
    rwa [show -π + 2 * π = π by ring] at h
  have hper_eq : ∀ y' : ℝ, gkerTRaw κ (y - y') = gkerTRaw κ (y₀ - y') := by
    intro y'
    have hm := toIocMod_sub_self Real.two_pi_pos (-π) y
    set m : ℤ := -toIocDiv Real.two_pi_pos (-π) y
    have hdiff : y₀ - y' = (y - y') + (m : ℝ) * (2 * π) := by
      have hm' : y₀ - y = (m : ℝ) * (2 * π) := by
        simp [y₀, m, zsmul_eq_mul]
      linarith
    rw [hdiff]
    simpa [zsmul_eq_mul] using ((gkerTRaw_periodic κ).int_mul m (y - y')).symm
  simp_rw [hper_eq]
  -- Split `gkerTRaw κ (y₀ - y')` into `|n| ≤ 1` (three `|y' - c|^{-1/3}` terms) and `|n| ≥ 2` (bounded tail)
  let S3 : Finset ℤ := {-1, 0, 1}
  let Ctail : ℝ := 2 / (π ^ 3 * κ ^ 2) * ∑' n : ℤ, 1 / (n : ℝ) ^ 2
  have h_inv_sq : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 2) := by
    have h2 : Summable (fun n : ℤ => 2 / (1 + (n : ℝ) ^ 2)) :=
      (summable_inv_one_add_sq.mul_left 2).congr fun n => by ring
    refine h2.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    by_cases hn : n = 0
    · subst hn; norm_num
    · have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
        nlinarith [sq_abs (n : ℝ)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  have hpoint : ∀ y' ∈ Icc (-π) π,
      (∀ k ∈ S3, y₀ - y' + 2 * π * (k : ℝ) ≠ 0) →
      gkerTRaw κ (y₀ - y') ≤
        (∑ k ∈ S3, CgkerRaw * κ ^ (-(1 / 3 : ℝ)) * |y' - (y₀ + 2 * π * (k : ℝ))| ^ (-(1 / 3 : ℝ))) +
          Ctail := by
    intro y' hy' hne
    have hterm_le : ∀ n : ℤ, n ∉ S3 → gkerRaw κ (y₀ - y' + 2 * π * n) ≤
        2 / (π ^ 3 * κ ^ 2) * (1 / (n : ℝ) ^ 2) := by
      intro n hn
      have hn2 : (2 : ℝ) ≤ |(n : ℝ)| := by
        have hlt : ¬(|n| < 2) := by
          intro h
          have : n = -1 ∨ n = 0 ∨ n = 1 := by rw [abs_lt] at h; omega
          rcases this with rfl | rfl | rfl <;> simp [S3] at hn
        exact_mod_cast not_lt.mp hlt
      have hdiff_le : |y₀ - y'| ≤ 2 * π := by
        rw [abs_le]; constructor <;> linarith [hy₀_mem.1, hy₀_mem.2, hy'.1, hy'.2]
      have hdist : π * |(n : ℝ)| ≤ |y₀ - y' + 2 * π * (n : ℝ)| := by
        have htri := abs_sub_abs_le_abs_add (2 * π * (n : ℝ)) (y₀ - y')
        rw [add_comm, abs_mul, abs_of_pos Real.two_pi_pos] at htri
        nlinarith [pi_pos]
      have hw_ne : y₀ - y' + 2 * π * (n : ℝ) ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hdist; nlinarith [pi_pos]
      have hsq : (π * |(n : ℝ)|) ^ 2 ≤ (y₀ - y' + 2 * π * (n : ℝ)) ^ 2 := by
        rw [← sq_abs (y₀ - y' + 2 * π * (n : ℝ))]
        exact pow_le_pow_left₀ (by positivity) hdist 2
      have hinv := gkerRaw_le_inv_sq hκ hw_ne
      refine hinv.trans ?_
      have hsq' : π ^ 2 * (n : ℝ) ^ 2 ≤ (y₀ - y' + 2 * π * (n : ℝ)) ^ 2 := by
        simpa [mul_pow, sq_abs] using hsq
      have hn_ne : (n : ℝ) ≠ 0 := by intro h0; rw [h0, abs_zero] at hn2; linarith
      have hden_pos : 0 < π * κ ^ 2 * (π ^ 2 * (n : ℝ) ^ 2) := by positivity
      calc 2 / (π * κ ^ 2 * (y₀ - y' + 2 * π * (n : ℝ)) ^ 2)
          ≤ 2 / (π * κ ^ 2 * (π ^ 2 * (n : ℝ) ^ 2)) := by gcongr
        _ = 2 / (π ^ 3 * κ ^ 2) * (1 / (n : ℝ) ^ 2) := by ring
    let f1 : ℤ → ℝ := fun n => if n ∈ S3 then gkerRaw κ (y₀ - y' + 2 * π * n) else 0
    let f2 : ℤ → ℝ := fun n => if n ∈ S3 then 0 else gkerRaw κ (y₀ - y' + 2 * π * n)
    have hf1_sum : Summable f1 := summable_of_ne_finset_zero (s := S3) fun n hn => by
      simp [f1, hn]
    have hf2_sum : Summable f2 := by
      refine (h_inv_sq.mul_left (2 / (π ^ 3 * κ ^ 2))).of_nonneg_of_le (fun n => by
        dsimp only [f2]; split_ifs; exact le_rfl; exact gkerRaw_nonneg _ _) fun n => ?_
      dsimp only [f2]
      split_ifs with hn
      · positivity
      · exact hterm_le n hn
    have hsplit : gkerTRaw κ (y₀ - y') = (∑' n : ℤ, f1 n) + ∑' n : ℤ, f2 n := by
      unfold gkerTRaw
      rw [← hf1_sum.tsum_add hf2_sum]
      refine tsum_congr fun n => ?_
      dsimp only [f1, f2]; split_ifs <;> ring
    rw [hsplit]
    have h1_le : ∑' n : ℤ, f1 n ≤
        ∑ k ∈ S3, CgkerRaw * κ ^ (-(1 / 3 : ℝ)) * |y' - (y₀ + 2 * π * (k : ℝ))| ^ (-(1 / 3 : ℝ)) := by
      rw [tsum_eq_sum (s := S3) (fun n hn => by simp [f1, hn])]
      refine Finset.sum_le_sum fun k hk => ?_
      simp only [f1, hk, ↓reduceIte]
      have h3 := gkerRaw_le_rpow_neg_third hκ (hne k hk)
      refine h3.trans (le_of_eq ?_)
      rw [mul_rpow hκ.le (abs_nonneg _),
        show |y₀ - y' + 2 * π * (k : ℝ)| = |y' - (y₀ + 2 * π * (k : ℝ))| by
          rw [← abs_neg]; congr 1; ring]
      ring
    have h2_le : ∑' n : ℤ, f2 n ≤ Ctail := by
      calc ∑' n : ℤ, f2 n
          ≤ ∑' n : ℤ, 2 / (π ^ 3 * κ ^ 2) * (1 / (n : ℝ) ^ 2) :=
            hf2_sum.tsum_le_tsum (fun n => by
              dsimp only [f2]; split_ifs with hn; positivity; exact hterm_le n hn)
              (h_inv_sq.mul_left _)
        _ = Ctail := tsum_mul_left
    linarith
  -- Each `|y' - c|^{-1/3}` is in `L²([-π, π])`
  have hrpow_memLp : ∀ c : ℝ,
      MemLp (fun y' : ℝ => |y' - c| ^ (-(1 / 3 : ℝ))) 2 (volume.restrict (Icc (-π) π)) := by
    intro c
    have hmeas : AEStronglyMeasurable (fun y' : ℝ => |y' - c| ^ (-(1 / 3 : ℝ)))
        (volume.restrict (Icc (-π) π)) := by
      refine Measurable.aestronglyMeasurable ?_; fun_prop
    refine (memLp_two_iff_integrable_sq hmeas).mpr ?_
    have hsq : ∀ y' : ℝ, (|y' - c| ^ (-(1 / 3 : ℝ))) ^ 2 = |y' - c| ^ (-(2 / 3 : ℝ)) := fun y' => by
      rw [← rpow_natCast (|y' - c| ^ (-(1 / 3 : ℝ))) 2, ← rpow_mul (abs_nonneg _)]; norm_num
    simp_rw [hsq]
    have hR : 0 < π + |c| := by linarith [pi_pos, abs_nonneg c]
    have hsub : Icc (-π) π ⊆ Icc (c - (π + |c|)) (c + (π + |c|)) := fun y' hy' =>
      ⟨by linarith [hy'.1, le_abs_self c], by linarith [hy'.2, neg_abs_le c]⟩
    have hint_R : IntegrableOn (fun u : ℝ => |u| ^ (-(2 / 3 : ℝ)))
        (Icc (-(π + |c|)) (π + |c|)) := by
      have h1 : IntervalIntegrable (fun u : ℝ => |u| ^ (-(2 / 3 : ℝ))) volume (-(π + |c|)) 0 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
        have hpos : IntervalIntegrable (fun u : ℝ => u ^ (-(2 / 3 : ℝ))) volume 0 (π + |c|) :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le] at hpos
        have hcomp : IntegrableOn (fun u : ℝ => (-u) ^ (-(2 / 3 : ℝ))) (Ico (-(π + |c|)) 0) := by
          have := hpos.comp_neg
          rwa [Set.neg_Ioc, neg_zero] at this
        refine (hcomp.congr_set_ae Ico_ae_eq_Ioc.symm).congr_fun (fun u hu => ?_) measurableSet_Ioc
        rw [abs_of_nonpos hu.2]
      have h2 : IntervalIntegrable (fun u : ℝ => |u| ^ (-(2 / 3 : ℝ))) volume 0 (π + |c|) := by
        have hpos : IntervalIntegrable (fun u : ℝ => u ^ (-(2 / 3 : ℝ))) volume 0 (π + |c|) :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le] at hpos ⊢
        exact hpos.congr_fun (fun u hu => by rw [abs_of_nonneg hu.1.le]) measurableSet_Ioc
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp (h1.trans h2)
    have hshift : IntegrableOn (fun y' : ℝ => |y' - c| ^ (-(2 / 3 : ℝ)))
        (Icc (c - (π + |c|)) (c + (π + |c|))) := by
      have hii : IntervalIntegrable (fun u : ℝ => |u| ^ (-(2 / 3 : ℝ))) volume
          (-(π + |c|)) (π + |c|) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hint_R
      have hii' : IntervalIntegrable (fun y' : ℝ => |y' - c| ^ (-(2 / 3 : ℝ))) volume
          (c - (π + |c|)) (c + (π + |c|)) := by
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hii.comp_sub_right c
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp hii'
    exact hshift.mono_set hsub
  have hdom_memLp : MemLp
      (fun y' : ℝ => (∑ k ∈ S3, CgkerRaw * κ ^ (-(1 / 3 : ℝ)) *
        |y' - (y₀ + 2 * π * (k : ℝ))| ^ (-(1 / 3 : ℝ))) + Ctail)
      2 (volume.restrict (Icc (-π) π)) := by
    have hsum : MemLp (fun y' : ℝ => ∑ k ∈ S3, CgkerRaw * κ ^ (-(1 / 3 : ℝ)) *
        |y' - (y₀ + 2 * π * (k : ℝ))| ^ (-(1 / 3 : ℝ)))
        2 (volume.restrict (Icc (-π) π)) := by
      have h3 : (fun y' : ℝ => ∑ k ∈ S3, CgkerRaw * κ ^ (-(1 / 3 : ℝ)) *
          |y' - (y₀ + 2 * π * (k : ℝ))| ^ (-(1 / 3 : ℝ))) =
          fun y' : ℝ =>
            (CgkerRaw * κ ^ (-(1 / 3 : ℝ)) * |y' - (y₀ + 2 * π * ((-1 : ℤ) : ℝ))| ^ (-(1 / 3 : ℝ)) +
             CgkerRaw * κ ^ (-(1 / 3 : ℝ)) * |y' - (y₀ + 2 * π * ((0 : ℤ) : ℝ))| ^ (-(1 / 3 : ℝ))) +
             CgkerRaw * κ ^ (-(1 / 3 : ℝ)) * |y' - (y₀ + 2 * π * ((1 : ℤ) : ℝ))| ^ (-(1 / 3 : ℝ)) := by
        funext y'; simp [S3]; ring
      rw [h3]
      exact (((hrpow_memLp _).const_mul _).add ((hrpow_memLp _).const_mul _)).add
        ((hrpow_memLp _).const_mul _)
    exact hsum.add (memLp_const Ctail)
  have hmeas_g : AEStronglyMeasurable (fun y' : ℝ => (gkerTRaw κ (y₀ - y') : ℂ))
      (volume.restrict (Icc (-π) π)) :=
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_gkerTRaw κ).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  refine hdom_memLp.mono' hmeas_g ?_
  have hbad : ∀ k ∈ S3, ∀ᵐ y' ∂(volume.restrict (Icc (-π) π)), y₀ - y' + 2 * π * (k : ℝ) ≠ 0 := by
    intro k _
    have hne : ∀ᵐ y' : ℝ, y' ≠ y₀ + 2 * π * (k : ℝ) := by
      rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hne] with y' hy'
    intro h0; exact hy' (by linarith)
  have hall : ∀ᵐ y' ∂(volume.restrict (Icc (-π) π)),
      y' ∈ Icc (-π) π ∧ ∀ k ∈ S3, y₀ - y' + 2 * π * (k : ℝ) ≠ 0 := by
    have h1 := ae_restrict_mem measurableSet_Icc (μ := volume) (s := Icc (-π) π)
    have h2 : ∀ᵐ y' ∂(volume.restrict (Icc (-π) π)),
        ∀ k ∈ S3, y₀ - y' + 2 * π * (k : ℝ) ≠ 0 := (ae_ball_iff S3.countable_toSet).mpr hbad
    filter_upwards [h1, h2] with y' hy1 hy2
    exact ⟨hy1, hy2⟩
  filter_upwards [hall] with y' ⟨hy', hne⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (gkerTRaw_nonneg _ _)]
  exact hpoint y' hy' hne

/-- Polarized Parseval identity for `fcoeff` on `L²([-π, π])`. -/
theorem hasSum_mul_conj_fcoeff {u v : ℝ → ℂ}
    (hu : MemLp u 2 (volume.restrict (Icc (-π) π)))
    (hv : MemLp v 2 (volume.restrict (Icc (-π) π))) :
    HasSum (fun n : ℤ => fcoeff u n * starRingEnd ℂ (fcoeff v n))
      ((2 * π : ℂ)⁻¹ * ∫ y in (-π)..π, u y * starRingEnd ℂ (v y)) := by
  have : IsFiniteMeasure (volume.restrict (Icc (-π) π)) := inferInstance
  have hu_int : IntervalIntegrable u volume (-π) π :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le neg_pi_lt_pi.le).mpr (hu.integrable one_le_two)
  have hv_int : IntervalIntegrable v volume (-π) π :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le neg_pi_lt_pi.le).mpr (hv.integrable one_le_two)
  have h1 := hasSum_sq_fcoeff (hu.add hv)
  have h2 := hasSum_sq_fcoeff (hu.sub hv)
  have h3 := hasSum_sq_fcoeff (hu.add (hv.const_mul Complex.I))
  have h4 := hasSum_sq_fcoeff (hu.sub (hv.const_mul Complex.I))
  have h1C : HasSum (fun n : ℤ => ((‖fcoeff (fun y => u y + v y) n‖ ^ 2 : ℝ) : ℂ))
      ((((2 * π)⁻¹ * ∫ y in (-π)..π, ‖u y + v y‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.hasSum h1
  have h2C : HasSum (fun n : ℤ => ((‖fcoeff (fun y => u y - v y) n‖ ^ 2 : ℝ) : ℂ))
      ((((2 * π)⁻¹ * ∫ y in (-π)..π, ‖u y - v y‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.hasSum h2
  have h3C : HasSum (fun n : ℤ => ((‖fcoeff (fun y => u y + Complex.I * v y) n‖ ^ 2 : ℝ) : ℂ))
      ((((2 * π)⁻¹ * ∫ y in (-π)..π, ‖u y + Complex.I * v y‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.hasSum h3
  have h4C : HasSum (fun n : ℤ => ((‖fcoeff (fun y => u y - Complex.I * v y) n‖ ^ 2 : ℝ) : ℂ))
      ((((2 * π)⁻¹ * ∫ y in (-π)..π, ‖u y - Complex.I * v y‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.hasSum h4
  have hcomb := ((h1C.sub h2C).add ((h3C.sub h4C).mul_left Complex.I)).mul_left (4 : ℂ)⁻¹
  have hpol : ∀ a b : ℂ,
      (4 : ℂ)⁻¹ * ((((‖a + b‖ ^ 2 : ℝ) : ℂ) - ((‖a - b‖ ^ 2 : ℝ) : ℂ)) +
        Complex.I * ((((‖a + Complex.I * b‖ ^ 2 : ℝ) : ℂ) -
          ((‖a - Complex.I * b‖ ^ 2 : ℝ) : ℂ)))) = a * starRingEnd ℂ b := by
    intro a b
    have hnsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [hnsq, map_add, map_sub, map_mul, Complex.conj_I]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -(1 / 2 : ℂ) * a * starRingEnd ℂ b * hI2 +
      (1 / 2 : ℂ) * b * starRingEnd ℂ a * hI2
  have hterm : ∀ n : ℤ,
      (4 : ℂ)⁻¹ * ((((‖fcoeff (fun y => u y + v y) n‖ ^ 2 : ℝ) : ℂ) -
        ((‖fcoeff (fun y => u y - v y) n‖ ^ 2 : ℝ) : ℂ)) +
        Complex.I * ((((‖fcoeff (fun y => u y + Complex.I * v y) n‖ ^ 2 : ℝ) : ℂ) -
          ((‖fcoeff (fun y => u y - Complex.I * v y) n‖ ^ 2 : ℝ) : ℂ)))) =
      fcoeff u n * starRingEnd ℂ (fcoeff v n) := fun n => by
    rw [fcoeff_add hu_int hv_int, fcoeff_sub hu_int hv_int,
      fcoeff_add hu_int (hv_int.const_mul Complex.I),
      fcoeff_sub hu_int (hv_int.const_mul Complex.I), fcoeff_const_mul]
    exact hpol (fcoeff u n) (fcoeff v n)
  have hsum_eq : (4 : ℂ)⁻¹ * (((((2 * π)⁻¹ * ∫ y in (-π)..π, ‖u y + v y‖ ^ 2 : ℝ) : ℂ) -
        (((2 * π)⁻¹ * ∫ y in (-π)..π, ‖u y - v y‖ ^ 2 : ℝ) : ℂ)) +
        Complex.I * (((((2 * π)⁻¹ * ∫ y in (-π)..π, ‖u y + Complex.I * v y‖ ^ 2 : ℝ) : ℂ) -
          (((2 * π)⁻¹ * ∫ y in (-π)..π, ‖u y - Complex.I * v y‖ ^ 2 : ℝ) : ℂ)))) =
      (2 * π : ℂ)⁻¹ * ∫ y in (-π)..π, u y * starRingEnd ℂ (v y) := by
    have hint1 : IntervalIntegrable (fun y => ((‖u y + v y‖ ^ 2 : ℝ) : ℂ)) volume (-π) π :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le neg_pi_lt_pi.le).mpr
        (Complex.ofRealCLM.integrable_comp (hu.add hv).norm.integrable_sq)
    have hint2 : IntervalIntegrable (fun y => ((‖u y - v y‖ ^ 2 : ℝ) : ℂ)) volume (-π) π :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le neg_pi_lt_pi.le).mpr
        (Complex.ofRealCLM.integrable_comp (hu.sub hv).norm.integrable_sq)
    have hint3 : IntervalIntegrable (fun y => ((‖u y + Complex.I * v y‖ ^ 2 : ℝ) : ℂ)) volume (-π) π :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le neg_pi_lt_pi.le).mpr
        (Complex.ofRealCLM.integrable_comp (hu.add (hv.const_mul Complex.I)).norm.integrable_sq)
    have hint4 : IntervalIntegrable (fun y => ((‖u y - Complex.I * v y‖ ^ 2 : ℝ) : ℂ)) volume (-π) π :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le neg_pi_lt_pi.le).mpr
        (Complex.ofRealCLM.integrable_comp (hu.sub (hv.const_mul Complex.I)).norm.integrable_sq)
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat,
      ← intervalIntegral.integral_ofReal]
    have hfac : ∀ (a b c d : ℂ),
        (4 : ℂ)⁻¹ * (((2 * (π : ℂ))⁻¹ * a - (2 * (π : ℂ))⁻¹ * b) +
          Complex.I * ((2 * (π : ℂ))⁻¹ * c - (2 * (π : ℂ))⁻¹ * d)) =
        (2 * (π : ℂ))⁻¹ * ((4 : ℂ)⁻¹ * ((a - b) + Complex.I * (c - d))) := fun a b c d => by ring
    rw [hfac]
    congr 1
    rw [← intervalIntegral.integral_sub hint1 hint2, ← intervalIntegral.integral_sub hint3 hint4,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hint1.sub hint2) ((hint3.sub hint4).const_mul _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => hpol (u y) (v y)
  rw [hsum_eq] at hcomb
  exact hcomb.congr_fun fun n => (hterm n).symm

/-- Fourier coefficient of `y' ↦ gkerTRaw κ (y - y')`. -/
lemma fcoeff_gkerTRaw_sub {κ : ℝ} (hκ : 0 < κ) (y : ℝ) (n : ℤ) :
    fcoeff (fun y' : ℝ => (gkerTRaw κ (y - y') : ℂ)) n =
      (2 * π : ℂ)⁻¹ * (((κ ^ 2 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)) := by
  unfold fcoeff
  have hsub : ∫ y' in (-π)..π, (gkerTRaw κ (y - y') : ℂ) *
      Complex.exp (-Complex.I * (n : ℂ) * (y' : ℂ)) =
      Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)) *
        ∫ v in (-π)..π, (gkerTRaw κ v : ℂ) * Complex.exp (-Complex.I * ((-n : ℤ) : ℂ) * (v : ℂ)) := by
    have hsplit : ∀ y' : ℝ, (gkerTRaw κ (y - y') : ℂ) *
        Complex.exp (-Complex.I * (n : ℂ) * (y' : ℂ)) =
        Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)) *
          ((gkerTRaw κ (y - y') : ℂ) *
            Complex.exp (-Complex.I * ((-n : ℤ) : ℂ) * ((y - y' : ℝ) : ℂ))) := fun y' => by
      have hexp : Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)) *
          Complex.exp (-Complex.I * ((-n : ℤ) : ℂ) * ((y - y' : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (n : ℂ) * (y' : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc (gkerTRaw κ (y - y') : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (y' : ℂ))
          = (gkerTRaw κ (y - y') : ℂ) * (Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)) *
              Complex.exp (-Complex.I * ((-n : ℤ) : ℂ) * ((y - y' : ℝ) : ℂ))) := by rw [hexp]
        _ = _ := by ring
    simp_rw [hsplit]
    rw [intervalIntegral.integral_const_mul]
    apply congrArg (Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)) * ·)
    let g : ℝ → ℂ := fun v => (gkerTRaw κ v : ℂ) * Complex.exp (-Complex.I * ((-n : ℤ) : ℂ) * (v : ℂ))
    have hg_per : Function.Periodic g (2 * π) := fun v => by
      dsimp only [g]
      rw [gkerTRaw_periodic κ v]
      have hexp : Complex.exp (-Complex.I * ((-n : ℤ) : ℂ) * ((2 * π : ℝ) : ℂ)) = 1 := by
        rw [show -Complex.I * ((-n : ℤ) : ℂ) * ((2 * π : ℝ) : ℂ) =
          ((n : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I]
      rw [show ((v + 2 * π : ℝ) : ℂ) = (v : ℂ) + ((2 * π : ℝ) : ℂ) by push_cast; ring,
        mul_add, Complex.exp_add, hexp, mul_one]
    have hcomp : ∫ y' in (-π)..π, g (y - y') = ∫ v in (y - π)..(y + π), g v := by
      have h := intervalIntegral.integral_comp_sub_left g y (a := -π) (b := π)
      rwa [sub_neg_eq_add] at h
    have hshift := hg_per.intervalIntegral_add_eq (y - π) (-π)
    rw [show y - π + 2 * π = y + π by ring, show -π + 2 * π = π by ring] at hshift
    exact hcomp.trans hshift
  rw [hsub, integral_gkerTRaw_cexp hκ (-n)]
  have hsq : ((-n : ℤ) : ℝ) ^ 2 = (n : ℝ) ^ 2 := by push_cast; ring
  rw [hsq]; ring

/-- Pointwise Fourier series of `gkerTRawConv κ h` at EVERY `y : ℝ` for any `h ∈ L²([-π, π])`. -/
theorem hasSum_gkerTRawConv {κ : ℝ} (hκ : 0 < κ) {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Icc (-π) π))) (y : ℝ) :
    HasSum (fun n : ℤ => (((κ ^ 2 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        fcoeff (fun t => (h t : ℂ)) n * Complex.exp (Complex.I * (n : ℂ) * (y : ℂ)))
      ((gkerTRawConv κ h y : ℂ)) := by
  have hhC : MemLp (fun t : ℝ => (h t : ℂ)) 2 (volume.restrict (Icc (-π) π)) :=
    hh.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable hh.aestronglyMeasurable)
      (Eventually.of_forall fun t => by simp)
  have hgC : MemLp (fun t : ℝ => (gkerTRaw κ (y - t) : ℂ)) 2 (volume.restrict (Icc (-π) π)) :=
    gkerTRaw_sub_memLp hκ y
  have hpar := (hasSum_mul_conj_fcoeff hhC hgC).mul_left (2 * π : ℂ)
  have hpiC : (2 * π : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  have hsum_eq : (2 * π : ℂ) * ((2 * π : ℂ)⁻¹ *
      ∫ t in (-π)..π, (h t : ℂ) * starRingEnd ℂ (gkerTRaw κ (y - t) : ℂ)) =
      (gkerTRawConv κ h y : ℂ) := by
    rw [← mul_assoc, mul_inv_cancel₀ hpiC, one_mul]
    unfold gkerTRawConv
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp [mul_comm]
  rw [hsum_eq] at hpar
  refine hpar.congr_fun fun n => ?_
  symm
  rw [fcoeff_gkerTRaw_sub hκ y n, map_mul, map_mul, map_inv₀, map_mul, map_ofNat,
    Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj]
  have hconj_arg : starRingEnd ℂ (-Complex.I * (n : ℂ) * (y : ℂ)) =
      Complex.I * (n : ℂ) * (y : ℂ) := by
    simp [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  rw [hconj_arg]
  have hcancel : (2 * π : ℂ) * (2 * π : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hpiC
  calc (2 * π : ℂ) * (fcoeff (fun t => (h t : ℂ)) n *
        ((2 * π : ℂ)⁻¹ * (((κ ^ 2 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (n : ℂ) * (y : ℂ))))
      = ((2 * π : ℂ) * (2 * π : ℂ)⁻¹) *
          ((((κ ^ 2 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * fcoeff (fun t => (h t : ℂ)) n *
            Complex.exp (Complex.I * (n : ℂ) * (y : ℂ))) := by ring
    _ = _ := by rw [hcancel, one_mul]

lemma periodic_gkerTRawConv (κ : ℝ) (h : ℝ → ℝ) :
    Function.Periodic (gkerTRawConv κ h) (2 * π) := fun y => by
  unfold gkerTRawConv
  refine intervalIntegral.integral_congr fun y' _ => ?_
  rw [show y + 2 * π - y' = (y - y') + 2 * π by ring, gkerTRaw_periodic κ (y - y')]

lemma continuous_gkerTRawConv {κ : ℝ} (hκ : 0 < κ) {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Icc (-π) π))) :
    Continuous (gkerTRawConv κ h) := by
  have hhC : MemLp (fun t : ℝ => (h t : ℂ)) 2 (volume.restrict (Icc (-π) π)) :=
    hh.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable hh.aestronglyMeasurable)
      (Eventually.of_forall fun t => by simp)
  have hpar := hasSum_sq_fcoeff hhC
  have hsum_coeff : Summable (fun n : ℤ =>
      ((κ ^ 2 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))) * ‖fcoeff (fun t => (h t : ℂ)) n‖) := by
    have hmul_sq : Summable (fun n : ℤ => (κ ^ 2 + (n : ℝ) ^ 2) ^ (-1 : ℝ)) := by
      have hC : Summable (fun n : ℤ => max (1 / κ ^ 2) 1 * (1 + (n : ℝ) ^ 2)⁻¹) :=
        summable_inv_one_add_sq.mul_left _
      refine hC.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
      rw [rpow_neg_one]
      have hden : min (κ ^ 2) 1 * (1 + (n : ℝ) ^ 2) ≤ κ ^ 2 + (n : ℝ) ^ 2 := by
        nlinarith [min_le_left (κ ^ 2) 1, min_le_right (κ ^ 2) 1, sq_nonneg (n : ℝ)]
      have hmin : 0 < min (κ ^ 2) 1 := lt_min (by positivity) zero_lt_one
      calc (κ ^ 2 + (n : ℝ) ^ 2)⁻¹
          ≤ (min (κ ^ 2) 1 * (1 + (n : ℝ) ^ 2))⁻¹ :=
            inv_anti₀ (by positivity) hden
        _ = (min (κ ^ 2) 1)⁻¹ * (1 + (n : ℝ) ^ 2)⁻¹ := mul_inv _ _
        _ ≤ max (1 / κ ^ 2) 1 * (1 + (n : ℝ) ^ 2)⁻¹ := by
            gcongr
            rcases le_total (κ ^ 2) 1 with hle | hle
            · rw [min_eq_left hle, ← one_div]; exact le_max_left _ _
            · rw [min_eq_right hle, inv_one]; exact le_max_right _ _
    refine ((hmul_sq.add hpar.summable).mul_left (1 / 2 : ℝ)).of_nonneg_of_le
      (fun _ => by positivity) fun n => ?_
    have hsq : ((κ ^ 2 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 = (κ ^ 2 + (n : ℝ) ^ 2) ^ (-1 : ℝ) := by
      rw [← rpow_natCast _ 2, ← rpow_mul (by positivity)]; norm_num
    nlinarith [sq_nonneg ((κ ^ 2 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) - ‖fcoeff (fun t => (h t : ℂ)) n‖),
      hsq]
  have hcontC : Continuous (fun y : ℝ => (gkerTRawConv κ h y : ℂ)) := by
    have heq : (fun y : ℝ => (gkerTRawConv κ h y : ℂ)) =
        fun y : ℝ => ∑' n : ℤ, (((κ ^ 2 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          fcoeff (fun t => (h t : ℂ)) n * Complex.exp (Complex.I * (n : ℂ) * (y : ℂ)) :=
      funext fun y => (hasSum_gkerTRawConv hκ hh y).tsum_eq.symm
    rw [heq]
    refine continuous_tsum (fun n => by fun_prop) hsum_coeff fun n y => ?_
    rw [norm_mul, norm_mul, norm_cexp_I_mul, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (rpow_nonneg (by positivity) _)]
  exact Complex.reCLM.continuous.comp hcontC

/-- Exact Fourier multiplier formula for `gkerTRawConv κ h`:
`fcoeff (gkerTRawConv κ h) n = (κ² + n²)^{-1/2} * fcoeff h n`. -/
theorem fcoeff_gkerTRawConv {κ : ℝ} (hκ : 0 < κ) {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Icc (-π) π))) (n : ℤ) :
    fcoeff (fun y => (gkerTRawConv κ h y : ℂ)) n =
      (((κ ^ 2 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * fcoeff (fun t => (h t : ℂ)) n := by
  have hhC : MemLp (fun t : ℝ => (h t : ℂ)) 2 (volume.restrict (Icc (-π) π)) :=
    hh.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable hh.aestronglyMeasurable)
      (Eventually.of_forall fun t => by simp)
  have hpar := hasSum_sq_fcoeff hhC
  let c : ℤ → ℂ := fun k =>
    (((κ ^ 2 + (k : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * fcoeff (fun t => (h t : ℂ)) k
  have hc_sum : Summable (fun k : ℤ => ‖c k‖) := by
    have hmul_sq : Summable (fun k : ℤ => (κ ^ 2 + (k : ℝ) ^ 2) ^ (-1 : ℝ)) := by
      have hC : Summable (fun k : ℤ => max (1 / κ ^ 2) 1 * (1 + (k : ℝ) ^ 2)⁻¹) :=
        summable_inv_one_add_sq.mul_left _
      refine hC.of_nonneg_of_le (fun _ => by positivity) fun k => ?_
      rw [rpow_neg_one]
      have hden : min (κ ^ 2) 1 * (1 + (k : ℝ) ^ 2) ≤ κ ^ 2 + (k : ℝ) ^ 2 := by
        nlinarith [min_le_left (κ ^ 2) 1, min_le_right (κ ^ 2) 1, sq_nonneg (k : ℝ)]
      have hmin : 0 < min (κ ^ 2) 1 := lt_min (by positivity) zero_lt_one
      calc (κ ^ 2 + (k : ℝ) ^ 2)⁻¹
          ≤ (min (κ ^ 2) 1 * (1 + (k : ℝ) ^ 2))⁻¹ := inv_anti₀ (by positivity) hden
        _ = (min (κ ^ 2) 1)⁻¹ * (1 + (k : ℝ) ^ 2)⁻¹ := mul_inv _ _
        _ ≤ max (1 / κ ^ 2) 1 * (1 + (k : ℝ) ^ 2)⁻¹ := by
            gcongr
            rcases le_total (κ ^ 2) 1 with hle | hle
            · rw [min_eq_left hle, ← one_div]; exact le_max_left _ _
            · rw [min_eq_right hle, inv_one]; exact le_max_right _ _
    refine ((hmul_sq.add hpar.summable).mul_left (1 / 2 : ℝ)).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun k => ?_
    have hnk : ‖c k‖ = (κ ^ 2 + (k : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) * ‖fcoeff (fun t => (h t : ℂ)) k‖ := by
      dsimp only [c]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rpow_nonneg (by positivity) _)]
    have hsq : ((κ ^ 2 + (k : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 = (κ ^ 2 + (k : ℝ) ^ 2) ^ (-1 : ℝ) := by
      rw [← rpow_natCast _ 2, ← rpow_mul (by positivity)]; norm_num
    rw [hnk]
    nlinarith [sq_nonneg ((κ ^ 2 + (k : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) - ‖fcoeff (fun t => (h t : ℂ)) k‖),
      hsq]
  -- Integrate the uniformly convergent Fourier series term-by-term against `e^{-i n y}`
  have hmeas : ∀ k : ℤ, AEStronglyMeasurable
      (fun y : ℝ => c k * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) *
        Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)))
      (volume.restrict (Icc (-π) π)) := fun k => by
    have : Continuous (fun y : ℝ => c k * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) *
        Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))) := by fun_prop
    exact this.aestronglyMeasurable
  have hnorm_sum : ∑' k : ℤ, ∫⁻ y,
      ‖c k * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) *
        Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))‖ₑ ∂(volume.restrict (Icc (-π) π)) ≠ ⊤ := by
    have hterm : ∀ k : ℤ, ∫⁻ y,
        ‖c k * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) *
          Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))‖ₑ ∂(volume.restrict (Icc (-π) π)) =
        ‖c k‖ₑ * ENNReal.ofReal (2 * π) := by
      intro k
      have hpt : ∀ y : ℝ, ‖c k * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) *
          Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ))‖ₑ = ‖c k‖ₑ := fun y => by
        rw [← ofReal_norm, ← ofReal_norm]
        congr 1
        simp only [norm_mul, norm_cexp_I_mul, norm_cexp_neg_I_mul, mul_one]
      simp_rw [hpt, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
        show π - (-π) = 2 * π by ring]
    simp_rw [hterm, ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top
    have hfin : ∑' k : ℤ, ENNReal.ofReal ‖c k‖ ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hc_sum]
      exact ENNReal.ofReal_ne_top
    simpa [ofReal_norm] using hfin
  have hswap := integral_tsum hmeas hnorm_sum
  have hLHS : ∫ y in (-π)..π, (gkerTRawConv κ h y : ℂ) *
      Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)) =
      ∫ y in Icc (-π) π, ∑' k : ℤ, c k * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) *
        Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)) := by
    rw [intervalIntegral.integral_of_le neg_pi_lt_pi.le, setIntegral_congr_set Ioc_ae_eq_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    have hmul := (hasSum_gkerTRawConv hκ hh y).mul_right
      (Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)))
    exact hmul.tsum_eq.symm
  have horth : ∀ k : ℤ, ∫ y in Icc (-π) π,
      c k * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) *
        Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)) =
      if k = n then (2 * π : ℂ) * c n else 0 := by
    intro k
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le neg_pi_lt_pi.le]
    have hcomb : ∀ y : ℝ, c k * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) *
        Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)) =
        c k * Complex.exp (Complex.I * ((k - n : ℤ) : ℂ) * (y : ℂ)) := fun y => by
      rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    simp_rw [hcomb, intervalIntegral.integral_const_mul]
    split_ifs with hkn
    · subst hkn
      simp [show π - (-π) = 2 * π by ring]; ring
    · have hne : (Complex.I * ((k - n : ℤ) : ℂ)) ≠ 0 := by
        refine mul_ne_zero Complex.I_ne_zero ?_
        exact_mod_cast sub_ne_zero.mpr hkn
      have hderiv : ∀ y : ℝ, HasDerivAt
          (fun t : ℝ => Complex.exp (Complex.I * ((k - n : ℤ) : ℂ) * (t : ℂ)) /
            (Complex.I * ((k - n : ℤ) : ℂ)))
          (Complex.exp (Complex.I * ((k - n : ℤ) : ℂ) * (y : ℂ))) y := fun y => by
        have h1 : HasDerivAt (fun t : ℝ => Complex.I * ((k - n : ℤ) : ℂ) * (t : ℂ))
            (Complex.I * ((k - n : ℤ) : ℂ)) y := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul
            (Complex.I * ((k - n : ℤ) : ℂ))
        have h2 := (Complex.hasDerivAt_exp _).comp y h1
        have h3 := h2.div_const (Complex.I * ((k - n : ℤ) : ℂ))
        rwa [mul_div_cancel_right₀ _ hne] at h3
      have hint : ∫ y in (-π)..π, Complex.exp (Complex.I * ((k - n : ℤ) : ℂ) * (y : ℂ)) = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        have heq : Complex.exp (Complex.I * ((k - n : ℤ) : ℂ) * (π : ℂ)) =
            Complex.exp (Complex.I * ((k - n : ℤ) : ℂ) * ((-π : ℝ) : ℂ)) := by
          have h2pi : Complex.exp (Complex.I * ((k - n : ℤ) : ℂ) * ((2 * π : ℝ) : ℂ)) = 1 := by
            rw [show Complex.I * ((k - n : ℤ) : ℂ) * ((2 * π : ℝ) : ℂ) =
              ((k - n : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
              Complex.exp_int_mul_two_pi_mul_I]
          calc Complex.exp (Complex.I * ((k - n : ℤ) : ℂ) * (π : ℂ))
              = Complex.exp (Complex.I * ((k - n : ℤ) : ℂ) * ((-π : ℝ) : ℂ) +
                  Complex.I * ((k - n : ℤ) : ℂ) * ((2 * π : ℝ) : ℂ)) := by
                congr 1; push_cast; ring
            _ = Complex.exp (Complex.I * ((k - n : ℤ) : ℂ) * ((-π : ℝ) : ℂ)) * 1 := by
                rw [Complex.exp_add, h2pi]
            _ = _ := mul_one _
        rw [heq, sub_self]
      rw [hint, mul_zero]
  rw [show fcoeff (fun y => (gkerTRawConv κ h y : ℂ)) n =
      (2 * π : ℂ)⁻¹ * ∫ y in (-π)..π, (gkerTRawConv κ h y : ℂ) *
        Complex.exp (-Complex.I * (n : ℂ) * (y : ℂ)) from rfl,
    hLHS, hswap]
  simp_rw [horth]
  rw [tsum_ite_eq]
  have hpiC : (2 * π : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)
  rw [← mul_assoc, inv_mul_cancel₀ hpiC, one_mul]

/-- One full derivative gain of `gkerTRawConv κ` in periodic Sobolev spaces `H^s → H^{s+1}`,
uniform in `κ ≥ κ₀ > 0`. -/
theorem HsLe_gkerTRawConv {κ₀ κ : ℝ} (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ) {h : ℝ → ℝ} {s : ℕ} {B : ℝ}
    (hh : MemLp h 2 (volume.restrict (Icc (-π) π)))
    (hHs : HsLe s (fun t => (h t : ℂ)) B) :
    HsLe (s + 1) (fun y => (gkerTRawConv κ h y : ℂ)) (max (1 / κ₀) 1 * B) := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le hκ₀ hκ
  have hmult : ∀ n : ℤ, (1 + (n : ℝ) ^ 2) * ((κ ^ 2 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 ≤
      (max (1 / κ₀) 1) ^ 2 := by
    intro n
    have hsq : ((κ ^ 2 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 = (κ ^ 2 + (n : ℝ) ^ 2)⁻¹ := by
      rw [← rpow_natCast _ 2, ← rpow_mul (by positivity)]; norm_num
      exact rpow_neg_one _
    rw [hsq, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ (max (1 / κ₀) 1) ^ 2 := by
      have : 1 ≤ max (1 / κ₀) 1 := le_max_right _ _
      nlinarith
    have h2 : 1 ≤ (max (1 / κ₀) 1) ^ 2 * κ ^ 2 := by
      have hinv : 1 / κ₀ ≤ max (1 / κ₀) 1 := le_max_left _ _
      have hmul : 1 ≤ max (1 / κ₀) 1 * κ := by
        calc (1 : ℝ) = (1 / κ₀) * κ₀ := by field_simp
          _ ≤ max (1 / κ₀) 1 * κ := mul_le_mul hinv hκ hκ₀.le (by positivity)
      nlinarith [sq_nonneg (max (1 / κ₀) 1 * κ - 1)]
    nlinarith [sq_nonneg (n : ℝ)]
  have hterm : ∀ n : ℤ,
      (1 + (n : ℝ) ^ 2) ^ (s + 1) * ‖fcoeff (fun y => (gkerTRawConv κ h y : ℂ)) n‖ ^ 2 ≤
      (max (1 / κ₀) 1) ^ 2 * ((1 + (n : ℝ) ^ 2) ^ s * ‖fcoeff (fun t => (h t : ℂ)) n‖ ^ 2) := by
    intro n
    rw [fcoeff_gkerTRawConv hκ_pos hh n, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (rpow_nonneg (by positivity) _), pow_succ]
    calc (1 + (n : ℝ) ^ 2) ^ s * (1 + (n : ℝ) ^ 2) *
          (((κ ^ 2 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 * ‖fcoeff (fun t => (h t : ℂ)) n‖ ^ 2)
        = ((1 + (n : ℝ) ^ 2) * ((κ ^ 2 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2) *
            ((1 + (n : ℝ) ^ 2) ^ s * ‖fcoeff (fun t => (h t : ℂ)) n‖ ^ 2) := by ring
      _ ≤ (max (1 / κ₀) 1) ^ 2 * ((1 + (n : ℝ) ^ 2) ^ s * ‖fcoeff (fun t => (h t : ℂ)) n‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (hmult n) (by positivity)
  have hsum : Summable (fun n : ℤ =>
      (1 + (n : ℝ) ^ 2) ^ (s + 1) * ‖fcoeff (fun y => (gkerTRawConv κ h y : ℂ)) n‖ ^ 2) :=
    (hHs.1.mul_left ((max (1 / κ₀) 1) ^ 2)).of_nonneg_of_le (fun _ => by positivity) hterm
  refine ⟨hsum, ?_⟩
  calc ∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ (s + 1) * ‖fcoeff (fun y => (gkerTRawConv κ h y : ℂ)) n‖ ^ 2
      ≤ ∑' n : ℤ, (max (1 / κ₀) 1) ^ 2 *
          ((1 + (n : ℝ) ^ 2) ^ s * ‖fcoeff (fun t => (h t : ℂ)) n‖ ^ 2) :=
        hsum.tsum_le_tsum hterm (hHs.1.mul_left _)
    _ = (max (1 / κ₀) 1) ^ 2 *
          ∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ s * ‖fcoeff (fun t => (h t : ℂ)) n‖ ^ 2 := tsum_mul_left
    _ ≤ (max (1 / κ₀) 1) ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left hHs.2 (by positivity)
    _ = (max (1 / κ₀) 1 * B) ^ 2 := by ring

/-! ### Part 5: Elliptic bootstrap for coupled `gkerT` systems -/

/-- Recursive `H^s` constant for `bootstrap_gkerT_system`. -/
def CbootStep (κ₀ M : ℝ) : ℕ → ℝ
  | 0 => 1
  | s + 1 =>
    4 * (2 ^ (((s + 1 : ℕ) : ℝ) / 2) * Cw1 (s + 1) * M) * (max (1 / κ₀) 1 * CbootStep κ₀ M s) +
      √2 * Cw1 (s + 1)

private lemma CbootStep_pos {κ₀ M : ℝ} (hκ₀ : 0 < κ₀) (hM : 0 ≤ M) :
    ∀ s : ℕ, 0 ≤ CbootStep κ₀ M s
  | 0 => by simp [CbootStep]
  | s + 1 => by
    simp only [CbootStep]
    have hih := CbootStep_pos hκ₀ hM s
    have h1 : 0 ≤ Cw1 (s + 1) := (Cw1_pos (s + 1)).le
    positivity

/-- Uniform `H^s` → `C^m` elliptic bootstrap for coupled `gkerTRawConv` systems.
Covers both torus (`r1 = r2 = 0`, `κ = 1`) and strip (`r1, r2` from `KtailCut`, `κ = lamf * R`)
as well as all higher harmonics in Lemma 8.1. -/
theorem bootstrap_gkerT_system {κ₀ κ : ℝ} (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ)
    {m : ℕ} {B0 M R : ℝ} (hB0 : 0 ≤ B0) (hM : 0 ≤ M) (hR : 0 ≤ R)
    {g1 g2 a1 a2 r1 r2 : ℝ → ℝ}
    (hg1_L2 : MemLp g1 2 (volume.restrict (Icc (-π) π)))
    (hg2_L2 : MemLp g2 2 (volume.restrict (Icc (-π) π)))
    (hg1_n : ∫ y in (-π)..π, g1 y ^ 2 ≤ B0 ^ 2)
    (hg2_n : ∫ y in (-π)..π, g2 y ^ 2 ≤ B0 ^ 2)
    (ha1_cd : ContDiff ℝ (m + 3) a1) (ha1_per : Function.Periodic a1 (2 * π))
    (ha1_bdd : ∀ j ≤ m + 3, ∀ y, |iteratedDeriv j a1 y| ≤ M)
    (ha2_cd : ContDiff ℝ (m + 3) a2) (ha2_per : Function.Periodic a2 (2 * π))
    (ha2_bdd : ∀ j ≤ m + 3, ∀ y, |iteratedDeriv j a2 y| ≤ M)
    (hr1_cd : ContDiff ℝ (m + 3) r1) (hr1_per : Function.Periodic r1 (2 * π))
    (hr1_bdd : ∀ j ≤ m + 3, ∀ y, |iteratedDeriv j r1 y| ≤ R)
    (hr2_cd : ContDiff ℝ (m + 3) r2) (hr2_per : Function.Periodic r2 (2 * π))
    (hr2_bdd : ∀ j ≤ m + 3, ∀ y, |iteratedDeriv j r2 y| ≤ R)
    (heq1 : (fun y => g1 y) =ᵐ[volume.restrict (Icc (-π) π)]
      fun y => a1 y * gkerTRawConv κ g1 y - a2 y * gkerTRawConv κ g2 y + r1 y)
    (heq2 : (fun y => g2 y) =ᵐ[volume.restrict (Icc (-π) π)]
      fun y => a1 y * gkerTRawConv κ g2 y + a2 y * gkerTRawConv κ g1 y + r2 y) :
    ContDiff ℝ m (gkerTRawConv κ g1) ∧ ContDiff ℝ m (gkerTRawConv κ g2) ∧
      (∀ j ≤ m, ∀ y : ℝ,
        |iteratedDeriv j (gkerTRawConv κ g1) y| ≤
          Cemb * (max (1 / κ₀) 1 * CbootStep κ₀ M m) * (B0 / √(2 * π) + R) ∧
        |iteratedDeriv j (gkerTRawConv κ g2) y| ≤
          Cemb * (max (1 / κ₀) 1 * CbootStep κ₀ M m) * (B0 / √(2 * π) + R)) := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le hκ₀ hκ
  have : IsFiniteMeasure (volume.restrict (Icc (-π) π)) := inferInstance
  set u1 : ℝ → ℝ := gkerTRawConv κ g1
  set u2 : ℝ → ℝ := gkerTRawConv κ g2
  have hu1_cont : Continuous u1 := continuous_gkerTRawConv hκ_pos hg1_L2
  have hu2_cont : Continuous u2 := continuous_gkerTRawConv hκ_pos hg2_L2
  have hu1_per : Function.Periodic u1 (2 * π) := periodic_gkerTRawConv κ g1
  have hu2_per : Function.Periodic u2 (2 * π) := periodic_gkerTRawConv κ g2
  have hu1_L2C : MemLp (fun y => (u1 y : ℂ)) 2 (volume.restrict (Icc (-π) π)) := by
    obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((Complex.continuous_ofReal.comp hu1_cont).continuousOn (s := Icc (-π) π))
    exact MemLp.of_bound (Complex.continuous_ofReal.comp hu1_cont).aestronglyMeasurable C1
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hC1))
  have hu2_L2C : MemLp (fun y => (u2 y : ℂ)) 2 (volume.restrict (Icc (-π) π)) := by
    obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((Complex.continuous_ofReal.comp hu2_cont).continuousOn (s := Icc (-π) π))
    exact MemLp.of_bound (Complex.continuous_ofReal.comp hu2_cont).aestronglyMeasurable C2
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hC2))
  have hg1_L2C : MemLp (fun y => (g1 y : ℂ)) 2 (volume.restrict (Icc (-π) π)) :=
    hg1_L2.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable hg1_L2.aestronglyMeasurable)
      (Eventually.of_forall fun _ => by simp)
  have hg2_L2C : MemLp (fun y => (g2 y : ℂ)) 2 (volume.restrict (Icc (-π) π)) :=
    hg2_L2.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable hg2_L2.aestronglyMeasurable)
      (Eventually.of_forall fun _ => by simp)
  have heq1C : (fun y => (g1 y : ℂ)) =ᵐ[volume.restrict (Icc (-π) π)]
      fun y => ((a1 y : ℂ) * (u1 y : ℂ) - (a2 y : ℂ) * (u2 y : ℂ)) + (r1 y : ℂ) := by
    filter_upwards [heq1] with y hy
    rw [hy]; push_cast; ring
  have heq2C : (fun y => (g2 y : ℂ)) =ᵐ[volume.restrict (Icc (-π) π)]
      fun y => ((a1 y : ℂ) * (u2 y : ℂ) + (a2 y : ℂ) * (u1 y : ℂ)) + (r2 y : ℂ) := by
    filter_upwards [heq2] with y hy
    rw [hy]; push_cast; ring
  set E0 : ℝ := B0 / √(2 * π) + R
  have hE0 : 0 ≤ E0 := by positivity
  -- Inductive step: `HsLe s g1 (CbootStep κ₀ M s * E0)` and `HsLe s g2 (CbootStep κ₀ M s * E0)` for `s ≤ m`
  have hind : ∀ s ≤ m,
      HsLe s (fun y => (g1 y : ℂ)) (CbootStep κ₀ M s * E0) ∧
      HsLe s (fun y => (g2 y : ℂ)) (CbootStep κ₀ M s * E0) := by
    intro s
    induction s with
    | zero =>
      intro _
      simp only [CbootStep, one_mul]
      have h01 : HsLe 0 (fun y => (g1 y : ℂ)) (B0 / √(2 * π)) := by
        refine HsLe_zero_of_L2 hg1_L2C ?_
        have hsq : (fun y : ℝ => ‖(g1 y : ℂ)‖ ^ 2) = fun y => g1 y ^ 2 := by
          funext y; simp [Complex.norm_real]
        rw [hsq, div_pow, Real.sq_sqrt Real.two_pi_pos.le, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hg1_n (by positivity)
      have h02 : HsLe 0 (fun y => (g2 y : ℂ)) (B0 / √(2 * π)) := by
        refine HsLe_zero_of_L2 hg2_L2C ?_
        have hsq : (fun y : ℝ => ‖(g2 y : ℂ)‖ ^ 2) = fun y => g2 y ^ 2 := by
          funext y; simp [Complex.norm_real]
        rw [hsq, div_pow, Real.sq_sqrt Real.two_pi_pos.le, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hg2_n (by positivity)
      have hle : B0 / √(2 * π) ≤ E0 := by dsimp only [E0]; linarith
      exact ⟨⟨h01.1, h01.2.trans (pow_le_pow_left₀ (by positivity) hle 2)⟩,
        ⟨h02.1, h02.2.trans (pow_le_pow_left₀ (by positivity) hle 2)⟩⟩
    | succ s ih =>
      intro hs
      have hs_le : s ≤ m := Nat.le_of_succ_le hs
      obtain ⟨hg1_s, hg2_s⟩ := ih hs_le
      have hu1_s1 := HsLe_gkerTRawConv hκ₀ hκ hg1_L2 hg1_s
      have hu2_s1 := HsLe_gkerTRawConv hκ₀ hκ hg2_L2 hg2_s
      have hle_m3 : (s + 1) + 2 ≤ m + 3 := by omega
      have hcd_a1 : ContDiff ℝ ((s + 1) + 2) a1 := ha1_cd.of_le (by exact_mod_cast hle_m3)
      have hcd_a2 : ContDiff ℝ ((s + 1) + 2) a2 := ha2_cd.of_le (by exact_mod_cast hle_m3)
      have hcd_r1 : ContDiff ℝ ((s + 1) + 2) r1 := hr1_cd.of_le (by exact_mod_cast hle_m3)
      have hcd_r2 : ContDiff ℝ ((s + 1) + 2) r2 := hr2_cd.of_le (by exact_mod_cast hle_m3)
      have hB_nn : 0 ≤ max (1 / κ₀) 1 * (CbootStep κ₀ M s * E0) :=
        mul_nonneg (by positivity) (mul_nonneg (CbootStep_pos hκ₀ hM s) hE0)
      have ha1u1 := HsLe_mul_of_contDiff hcd_a1 ha1_per hM
        (fun j hj => ha1_bdd j (hj.trans hle_m3)) hu1_L2C hB_nn hu1_s1
      have ha2u2 := HsLe_mul_of_contDiff hcd_a2 ha2_per hM
        (fun j hj => ha2_bdd j (hj.trans hle_m3)) hu2_L2C hB_nn hu2_s1
      have ha1u2 := HsLe_mul_of_contDiff hcd_a1 ha1_per hM
        (fun j hj => ha1_bdd j (hj.trans hle_m3)) hu2_L2C hB_nn hu2_s1
      have ha2u1 := HsLe_mul_of_contDiff hcd_a2 ha2_per hM
        (fun j hj => ha2_bdd j (hj.trans hle_m3)) hu1_L2C hB_nn hu1_s1
      have hr1_s1 := HsLe_of_contDiff (s := s + 1) hcd_r1 hr1_per hR
        (fun j hj => hr1_bdd j (hj.trans hle_m3))
      have hr2_s1 := HsLe_of_contDiff (s := s + 1) hcd_r2 hr2_per hR
        (fun j hj => hr2_bdd j (hj.trans hle_m3))
      have ha1_ii : Continuous (fun y : ℝ => (a1 y : ℂ)) :=
        Complex.continuous_ofReal.comp (ha1_cd.continuous)
      have ha2_ii : Continuous (fun y : ℝ => (a2 y : ℂ)) :=
        Complex.continuous_ofReal.comp (ha2_cd.continuous)
      have hr1_ii : Continuous (fun y : ℝ => (r1 y : ℂ)) :=
        Complex.continuous_ofReal.comp (hr1_cd.continuous)
      have hr2_ii : Continuous (fun y : ℝ => (r2 y : ℂ)) :=
        Complex.continuous_ofReal.comp (hr2_cd.continuous)
      have hcw_nn : 0 ≤ Cw1 (s + 1) := (Cw1_pos (s + 1)).le
      have hprod_nn : 0 ≤ 2 ^ (((s + 1 : ℕ) : ℝ) / 2) * Cw1 (s + 1) * M *
          (max (1 / κ₀) 1 * (CbootStep κ₀ M s * E0)) := by positivity
      have hsub_nn : 0 ≤ √2 * (2 ^ (((s + 1 : ℕ) : ℝ) / 2) * Cw1 (s + 1) * M *
            (max (1 / κ₀) 1 * (CbootStep κ₀ M s * E0)) +
          2 ^ (((s + 1 : ℕ) : ℝ) / 2) * Cw1 (s + 1) * M *
            (max (1 / κ₀) 1 * (CbootStep κ₀ M s * E0))) := by positivity
      have hr_nn : 0 ≤ Cw1 (s + 1) * R := mul_nonneg hcw_nn hR
      have h1_sub := HsLe_sub
        ((ha1_ii.mul (Complex.continuous_ofReal.comp hu1_cont)).intervalIntegrable (-π) π)
        ((ha2_ii.mul (Complex.continuous_ofReal.comp hu2_cont)).intervalIntegrable (-π) π)
        hprod_nn hprod_nn ha1u1 ha2u2
      have h1_add := HsLe_add
        (((ha1_ii.mul (Complex.continuous_ofReal.comp hu1_cont)).sub
          (ha2_ii.mul (Complex.continuous_ofReal.comp hu2_cont))).intervalIntegrable (-π) π)
        (hr1_ii.intervalIntegrable (-π) π) hsub_nn hr_nn h1_sub hr1_s1
      have h2_add0 := HsLe_add
        ((ha1_ii.mul (Complex.continuous_ofReal.comp hu2_cont)).intervalIntegrable (-π) π)
        ((ha2_ii.mul (Complex.continuous_ofReal.comp hu1_cont)).intervalIntegrable (-π) π)
        hprod_nn hprod_nn ha1u2 ha2u1
      have h2_add := HsLe_add
        (((ha1_ii.mul (Complex.continuous_ofReal.comp hu2_cont)).add
          (ha2_ii.mul (Complex.continuous_ofReal.comp hu1_cont))).intervalIntegrable (-π) π)
        (hr2_ii.intervalIntegrable (-π) π) hsub_nn hr_nn h2_add0 hr2_s1
      have hbound_le :
          √2 * (√2 * (2 ^ (((s + 1 : ℕ) : ℝ) / 2) * Cw1 (s + 1) * M *
              (max (1 / κ₀) 1 * (CbootStep κ₀ M s * E0)) +
            2 ^ (((s + 1 : ℕ) : ℝ) / 2) * Cw1 (s + 1) * M *
              (max (1 / κ₀) 1 * (CbootStep κ₀ M s * E0))) +
            Cw1 (s + 1) * R) ≤
          CbootStep κ₀ M (s + 1) * E0 := by
        simp only [CbootStep]
        have hRle : R ≤ E0 := by dsimp only [E0]; linarith [show 0 ≤ B0 / √(2 * π) by positivity]
        have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
        nlinarith [hsq2, mul_le_mul_of_nonneg_left hRle (mul_nonneg (Real.sqrt_nonneg 2) hcw_nn)]
      have hsum_nn : 0 ≤ √2 * (√2 * (2 ^ (((s + 1 : ℕ) : ℝ) / 2) * Cw1 (s + 1) * M *
              (max (1 / κ₀) 1 * (CbootStep κ₀ M s * E0)) +
            2 ^ (((s + 1 : ℕ) : ℝ) / 2) * Cw1 (s + 1) * M *
              (max (1 / κ₀) 1 * (CbootStep κ₀ M s * E0))) +
            Cw1 (s + 1) * R) := by positivity
      have hcongr1 : ∀ n : ℤ, fcoeff (fun y => (g1 y : ℂ)) n =
          fcoeff (fun y => ((a1 y : ℂ) * (u1 y : ℂ) - (a2 y : ℂ) * (u2 y : ℂ)) + (r1 y : ℂ)) n :=
        fcoeff_congr_ae heq1C
      have hcongr2 : ∀ n : ℤ, fcoeff (fun y => (g2 y : ℂ)) n =
          fcoeff (fun y => ((a1 y : ℂ) * (u2 y : ℂ) + (a2 y : ℂ) * (u1 y : ℂ)) + (r2 y : ℂ)) n :=
        fcoeff_congr_ae heq2C
      constructor
      · refine ⟨?_, ?_⟩
        · simpa only [hcongr1, Function.comp_def, Pi.sub_apply, Pi.mul_apply] using h1_add.1
        · simpa only [hcongr1, Function.comp_def, Pi.sub_apply, Pi.mul_apply] using
            h1_add.2.trans (pow_le_pow_left₀ hsum_nn hbound_le 2)
      · refine ⟨?_, ?_⟩
        · simpa only [hcongr2, Function.comp_def, Pi.add_apply, Pi.mul_apply] using h2_add.1
        · simpa only [hcongr2, Function.comp_def, Pi.add_apply, Pi.mul_apply] using
            h2_add.2.trans (pow_le_pow_left₀ hsum_nn hbound_le 2)
  obtain ⟨hg1_m, hg2_m⟩ := hind m le_rfl
  have hu1_m1 := HsLe_gkerTRawConv hκ₀ hκ hg1_L2 hg1_m
  have hu2_m1 := HsLe_gkerTRawConv hκ₀ hκ hg2_L2 hg2_m
  have hBu_nn : 0 ≤ max (1 / κ₀) 1 * (CbootStep κ₀ M m * E0) :=
    mul_nonneg (by positivity) (mul_nonneg (CbootStep_pos hκ₀ hM m) hE0)
  obtain ⟨hu1_cd, hu1_bdd⟩ := contDiff_and_iteratedDeriv_le_of_HsLe hu1_cont hu1_per hBu_nn hu1_m1
  obtain ⟨hu2_cd, hu2_bdd⟩ := contDiff_and_iteratedDeriv_le_of_HsLe hu2_cont hu2_per hBu_nn hu2_m1
  refine ⟨hu1_cd, hu2_cd, fun j hj y => ?_⟩
  have h1 := hu1_bdd j hj y
  have h2 := hu2_bdd j hj y
  have hring : Cemb * (max (1 / κ₀) 1 * (CbootStep κ₀ M m * E0)) =
      Cemb * (max (1 / κ₀) 1 * CbootStep κ₀ M m) * E0 := by ring
  rw [hring] at h1 h2
  exact ⟨h1, h2⟩

/-! ### Part 6: Differentiation under the integral sign, periodic extension, and smooth tail -/

/-- Differentiating a finite convolution `y ↦ ∫_{-R}^R K(u) f(y - u) du` `m` times under the
integral sign for `K ∈ L¹([-R, R])` and globally bounded `f ∈ C^m(ℝ)`. -/
theorem contDiff_conv_integrable {R : ℝ} (hR : 0 < R) {K f : ℝ → ℝ} {m : ℕ} {M : ℝ}
    (hK : IntegrableOn K (Icc (-R) R)) (hf : ContDiff ℝ m f)
    (_hM : 0 ≤ M) (hf_bdd : ∀ j ≤ m, ∀ t : ℝ, |iteratedDeriv j f t| ≤ M) :
    ContDiff ℝ m (fun y : ℝ => ∫ u in (-R)..R, K u * f (y - u)) ∧
    (∀ j ≤ m, ∀ y : ℝ,
      iteratedDeriv j (fun y' : ℝ => ∫ u in (-R)..R, K u * f (y' - u)) y =
        ∫ u in (-R)..R, K u * iteratedDeriv j f (y - u)) ∧
    (∀ j ≤ m, ∀ y : ℝ,
      |iteratedDeriv j (fun y' : ℝ => ∫ u in (-R)..R, K u * f (y' - u)) y| ≤
        (∫ u in (-R)..R, |K u|) * M) := by
  have hRle : -R ≤ R := by linarith
  have hK_Ioc : IntegrableOn K (Ioc (-R) R) := hK.mono_set Ioc_subset_Icc_self
  have hstep : ∀ (g : ℝ → ℝ), ContDiff ℝ 1 g → (∀ t, |g t| ≤ M) → (∀ t, |deriv g t| ≤ M) →
      (∀ y : ℝ, HasDerivAt (fun y' : ℝ => ∫ u in (-R)..R, K u * g (y' - u))
        (∫ u in (-R)..R, K u * deriv g (y - u)) y) := by
    intro g hg hg0 hg1 y₀
    simp_rw [intervalIntegral.integral_of_le hRle]
    have hF_meas : ∀ᶠ y in 𝓝 y₀, AEStronglyMeasurable (fun u => K u * g (y - u))
        (volume.restrict (Ioc (-R) R)) := Eventually.of_forall fun y =>
      hK_Ioc.aestronglyMeasurable.mul
        ((hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    have hF_int : Integrable (fun u => K u * g (y₀ - u)) (volume.restrict (Ioc (-R) R)) := by
      refine (hK_Ioc.norm.mul_const M).mono'
        (hK_Ioc.aestronglyMeasurable.mul
          ((hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable))
        (Eventually.of_forall fun u => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hg0 (y₀ - u)) (abs_nonneg _)
    have hF'_meas : AEStronglyMeasurable (fun u => K u * deriv g (y₀ - u))
        (volume.restrict (Ioc (-R) R)) :=
      hK_Ioc.aestronglyMeasurable.mul
        (((hg.continuous_deriv le_rfl).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    have hbound : ∀ᵐ u ∂(volume.restrict (Ioc (-R) R)), ∀ y ∈ Metric.ball y₀ 1,
        ‖K u * deriv g (y - u)‖ ≤ |K u| * M :=
      Eventually.of_forall fun u y _ => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hg1 (y - u)) (abs_nonneg _)
    have hbound_int : Integrable (fun u => |K u| * M) (volume.restrict (Ioc (-R) R)) :=
      hK_Ioc.norm.mul_const M
    have hdiff : ∀ᵐ u ∂(volume.restrict (Ioc (-R) R)), ∀ y ∈ Metric.ball y₀ 1,
        HasDerivAt (fun y' => K u * g (y' - u)) (K u * deriv g (y - u)) y :=
      Eventually.of_forall fun u y _ => by
        have hsub : HasDerivAt (fun y' : ℝ => y' - u) 1 y := by
          simpa using (hasDerivAt_id y).sub_const u
        have hcomp := ((hg.differentiable (by simp) (y - u)).hasDerivAt).comp y hsub
        simpa [mul_one] using hcomp.const_mul (K u)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds y₀ zero_lt_one)
      hF_meas hF_int hF'_meas hbound hbound_int hdiff).2
  have hcont : ∀ (g : ℝ → ℝ), Continuous g → (∀ t, |g t| ≤ M) →
      Continuous (fun y : ℝ => ∫ u in (-R)..R, K u * g (y - u)) := by
    intro g hg hg0
    simp_rw [intervalIntegral.integral_of_le hRle]
    refine continuous_of_dominated (bound := fun u => |K u| * M) ?_ ?_ (hK_Ioc.norm.mul_const M) ?_
    · intro y
      exact hK_Ioc.aestronglyMeasurable.mul
        ((hg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    · intro y
      exact Eventually.of_forall fun u => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hg0 (y - u)) (abs_nonneg _)
    · exact Eventually.of_forall fun u =>
        continuous_const.mul (hg.comp (continuous_id.sub continuous_const))
  -- Prove `ContDiff` and `iteratedDeriv` formula together by induction on `m`
  have hmain : ∀ (k : ℕ) (g : ℝ → ℝ), ContDiff ℝ k g →
      (∀ j ≤ k, ∀ t : ℝ, |iteratedDeriv j g t| ≤ M) →
      ContDiff ℝ k (fun y : ℝ => ∫ u in (-R)..R, K u * g (y - u)) ∧
      ∀ j ≤ k, ∀ y : ℝ,
        iteratedDeriv j (fun y' : ℝ => ∫ u in (-R)..R, K u * g (y' - u)) y =
          ∫ u in (-R)..R, K u * iteratedDeriv j g (y - u) := by
    intro k
    induction k with
    | zero =>
      intro g hg hg_bdd
      refine ⟨contDiff_zero.mpr (hcont g hg.continuous (fun t => by simpa using hg_bdd 0 le_rfl t)),
        fun j hj y => ?_⟩
      obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
      simp
    | succ k ih =>
      intro g hg hg_bdd
      have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
      have hd_eq : deriv (fun y' : ℝ => ∫ u in (-R)..R, K u * g (y' - u)) =
          fun y : ℝ => ∫ u in (-R)..R, K u * deriv g (y - u) := by
        funext y
        exact (hstep g hg1 (fun t => by simpa using hg_bdd 0 (Nat.zero_le _) t)
          (fun t => by simpa [iteratedDeriv_one] using hg_bdd 1 (Nat.succ_le_succ (Nat.zero_le _)) t) y).deriv
      have hdg_cd : ContDiff ℝ k (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
      have hdg_bdd : ∀ j ≤ k, ∀ t : ℝ, |iteratedDeriv j (deriv g) t| ≤ M := fun j hj t => by
        rw [← iteratedDeriv_succ']
        exact hg_bdd (j + 1) (Nat.succ_le_succ hj) t
      obtain ⟨hd_cd, hd_iter⟩ := ih (deriv g) hdg_cd hdg_bdd
      have hcd : ContDiff ℝ (k + 1) (fun y : ℝ => ∫ u in (-R)..R, K u * g (y - u)) := by
        rw [contDiff_succ_iff_deriv]
        refine ⟨fun y => (hstep g hg1 (fun t => by simpa using hg_bdd 0 (Nat.zero_le _) t)
          (fun t => by simpa [iteratedDeriv_one] using hg_bdd 1 (Nat.succ_le_succ (Nat.zero_le _)) t) y).differentiableAt,
          by simp, ?_⟩
        rwa [hd_eq]
      refine ⟨hcd, fun j hj y => ?_⟩
      cases j with
      | zero => simp
      | succ j' =>
        rw [iteratedDeriv_succ', hd_eq, hd_iter j' (Nat.le_of_succ_le_succ hj) y]
        congr 1; funext u; rw [← iteratedDeriv_succ']
  obtain ⟨hcd, hiter⟩ := hmain m f hf hf_bdd
  refine ⟨hcd, hiter, fun j hj y => ?_⟩
  rw [hiter j hj y]
  have habs_int : ∫ u in (-R)..R, |K u * iteratedDeriv j f (y - u)| ≤
      ∫ u in (-R)..R, |K u| * M := by
    refine intervalIntegral.integral_mono_on hRle ?_ ?_ fun u _ => ?_
    · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hRle).mpr
        ((hK_Ioc.norm.mul_const M).mono'
          ((hK_Ioc.aestronglyMeasurable.mul
            (((hf.continuous_iteratedDeriv j (by exact_mod_cast hj)).comp
              (continuous_const.sub continuous_id)).aestronglyMeasurable)).norm)
          (Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (hf_bdd j hj (y - u)) (abs_nonneg _))))
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hRle).mpr (hK_Ioc.norm.mul_const M)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf_bdd j hj (y - u)) (abs_nonneg _)
  calc |∫ u in (-R)..R, K u * iteratedDeriv j f (y - u)|
      ≤ ∫ u in (-R)..R, |K u * iteratedDeriv j f (y - u)| :=
        intervalIntegral.abs_integral_le_integral_abs hRle
    _ ≤ ∫ u in (-R)..R, |K u| * M := habs_int
    _ = (∫ u in (-R)..R, |K u|) * M := intervalIntegral.integral_mul_const M _

private lemma iteratedDeriv_zero_fun (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun _ : ℝ => (0 : ℝ)) x = 0 := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv j (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 from funext ih]
    simp

/-- Smooth `2π`-periodic extension of a `C^m` function supported in `(-3π/4, 3π/4)`. -/
def periodicExt (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  f (toIocMod Real.two_pi_pos (-π) y)

lemma periodicExt_periodic (f : ℝ → ℝ) : Function.Periodic (periodicExt f) (2 * π) := fun y => by
  unfold periodicExt
  rw [toIocMod_add_right]

lemma periodicExt_eq_of_mem {f : ℝ → ℝ} (hsupp : ∀ y, 3 * π / 4 ≤ |y| → f y = 0)
    {y : ℝ} (hy : y ∈ Icc (-π) π) : periodicExt f y = f y := by
  unfold periodicExt
  by_cases hy_neg : y = -π
  · subst hy_neg
    have h1 : toIocMod Real.two_pi_pos (-π) (-π) = π := by
      have h : toIocMod Real.two_pi_pos (-π) π = π :=
        (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      have hper : toIocMod Real.two_pi_pos (-π) (-π) = toIocMod Real.two_pi_pos (-π) (-π + 2 * π) :=
        (toIocMod_add_right Real.two_pi_pos (-π) (-π)).symm
      rw [hper, show -π + 2 * π = π by ring, h]
    rw [h1, hsupp π (by rw [abs_of_pos pi_pos]; linarith [pi_pos]),
      hsupp (-π) (by rw [abs_neg, abs_of_pos pi_pos]; linarith [pi_pos])]
  · have hy_ioc : y ∈ Ioc (-π) (-π + 2 * π) :=
      ⟨lt_of_le_of_ne hy.1 (Ne.symm hy_neg), by linarith [hy.2]⟩
    rw [(toIocMod_eq_self Real.two_pi_pos).mpr hy_ioc]

theorem contDiff_periodicExt {f : ℝ → ℝ} {m : ℕ} {M : ℝ}
    (hf : ContDiff ℝ m f) (hsupp : ∀ y, 3 * π / 4 ≤ |y| → f y = 0)
    (hM : 0 ≤ M) (hbdd : ∀ j ≤ m, ∀ y : ℝ, |iteratedDeriv j f y| ≤ M) :
    ContDiff ℝ m (periodicExt f) ∧
    ∀ j ≤ m, ∀ y : ℝ, |iteratedDeriv j (periodicExt f) y| ≤ M := by
  have hloc : ∀ y : ℝ, ∃ k : ℤ,
      periodicExt f =ᶠ[𝓝 y] (fun t => f (t - (k : ℝ) * (2 * π))) ∨
      periodicExt f =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
    intro y
    set y₀ := toIocMod Real.two_pi_pos (-π) y
    set k := toIocDiv Real.two_pi_pos (-π) y
    have hy₀_mem : y₀ ∈ Ioc (-π) π := by
      have h := toIocMod_mem_Ioc Real.two_pi_pos (-π) y
      rwa [show -π + 2 * π = π by ring] at h
    have hy₀_eq : y₀ = y - (k : ℝ) * (2 * π) := by
      have h' : y₀ - y = -(k : ℝ) * (2 * π) := by simp [y₀, k, zsmul_eq_mul]
      linarith
    by_cases hmid : |y₀| < 7 * π / 8
    · refine ⟨k, Or.inl ?_⟩
      have hδ : 0 < π / 8 := by positivity
      filter_upwards [Metric.ball_mem_nhds y hδ] with t ht
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have ht_ioc : t - (k : ℝ) * (2 * π) ∈ Ioc (-π) (-π + 2 * π) := by
        rw [abs_lt] at hmid ht
        constructor <;> linarith [pi_pos]
      have hmod : toIocMod Real.two_pi_pos (-π) t = t - (k : ℝ) * (2 * π) := by
        have h1 : t = (t - (k : ℝ) * (2 * π)) + k • (2 * π) := by
          simp [zsmul_eq_mul]
        conv_lhs => rw [h1]
        rw [toIocMod_add_zsmul, (toIocMod_eq_self Real.two_pi_pos).mpr ht_ioc]
      simp [periodicExt, hmod]
    · refine ⟨0, Or.inr ?_⟩
      have hge : 7 * π / 8 ≤ |y₀| := not_lt.mp hmid
      have hδ : 0 < π / 16 := by positivity
      filter_upwards [Metric.ball_mem_nhds y hδ] with t ht
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have hmem_t : toIocMod Real.two_pi_pos (-π) t ∈ Ioc (-π) π := by
        have h := toIocMod_mem_Ioc Real.two_pi_pos (-π) t
        rwa [show -π + 2 * π = π by ring] at h
      -- Show `3π/4 ≤ |toIocMod ... t|`
      have hfar : 3 * π / 4 ≤ |toIocMod Real.two_pi_pos (-π) t| := by
        set t₀ := toIocMod Real.two_pi_pos (-π) t
        set m_t := toIocDiv Real.two_pi_pos (-π) t
        have ht₀_eq : t₀ = t - (m_t : ℝ) * (2 * π) := by
          have h' : t₀ - t = -(m_t : ℝ) * (2 * π) := by simp [t₀, m_t, zsmul_eq_mul]
          linarith
        have hdiff_mod : |(t₀ - y₀) + ((m_t - k : ℤ) : ℝ) * (2 * π)| < π / 16 := by
          have : (t₀ - y₀) + ((m_t - k : ℤ) : ℝ) * (2 * π) = t - y := by push_cast; linarith
          rwa [this]
        have hmk : m_t - k = -1 ∨ m_t - k = 0 ∨ m_t - k = 1 := by
          have h1 : |t₀ - y₀| ≤ 2 * π := by
            rw [abs_le]; constructor <;> linarith [hmem_t.1, hmem_t.2, hy₀_mem.1, hy₀_mem.2]
          have h2 : |((m_t - k : ℤ) : ℝ)| * (2 * π) ≤ 2 * π + π / 16 := by
            have htri := abs_sub_abs_le_abs_add (((m_t - k : ℤ) : ℝ) * (2 * π)) (t₀ - y₀)
            rw [add_comm, abs_mul, abs_of_pos Real.two_pi_pos] at htri
            linarith
          have h3 : |(m_t - k : ℤ)| < 2 := by
            have : (|((m_t - k : ℤ) : ℝ)|) < 2 := by nlinarith [pi_pos]
            exact_mod_cast this
          rw [abs_lt] at h3; omega
        rw [abs_lt] at hdiff_mod
        rcases hmk with hmk | hmk | hmk
        · rw [hmk] at hdiff_mod; push_cast at hdiff_mod
          have : π - π / 16 < t₀ := by linarith [hy₀_mem.1]
          rw [abs_of_pos (by linarith [pi_pos])]; linarith [pi_pos]
        · rw [hmk] at hdiff_mod; push_cast at hdiff_mod
          rcases le_or_gt 0 y₀ with hy | hy
          · rw [abs_of_nonneg hy] at hge
            rw [abs_of_nonneg (by linarith [pi_pos])]; linarith [pi_pos]
          · rw [abs_of_neg hy] at hge
            rw [abs_of_neg (by linarith [pi_pos])]; linarith [pi_pos]
        · rw [hmk] at hdiff_mod; push_cast at hdiff_mod
          have : t₀ < -π + π / 16 := by linarith [hy₀_mem.2]
          rw [abs_of_neg (by linarith [pi_pos])]; linarith [pi_pos]
      exact hsupp _ hfar
  have hcd : ContDiff ℝ m (periodicExt f) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    obtain ⟨k, hk | hk⟩ := hloc y
    · exact (hf.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq hk
    · exact contDiffAt_const.congr_of_eventuallyEq hk
  refine ⟨hcd, fun j hj y => ?_⟩
  obtain ⟨k, hk | hk⟩ := hloc y
  · have heq := hk.iteratedDeriv j
    rw [heq.self_of_nhds,
      show (fun t : ℝ => f (t - (k : ℝ) * (2 * π))) = fun t => f (t + -((k : ℝ) * (2 * π))) by
        funext t; rw [sub_eq_add_neg],
      iteratedDeriv_comp_add_const]
    exact hbdd j hj _
  · have heq := hk.iteratedDeriv j
    rw [heq.self_of_nhds, iteratedDeriv_zero_fun, abs_zero]
    exact hM

/-! ### Smoothness and uniform `C^m` bounds of the off-zero tail `Ktail` -/

private lemma iteratedDeriv_exp_neg_sq (j : ℕ) :
    ∃ P : Polynomial ℝ, ∀ x : ℝ,
      iteratedDeriv j (fun t : ℝ => Real.exp (-t ^ 2)) x = P.eval x * Real.exp (-x ^ 2) := by
  induction j with
  | zero => exact ⟨1, fun x => by simp⟩
  | succ j ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨Polynomial.derivative P - 2 * Polynomial.X * P, fun x => ?_⟩
    rw [iteratedDeriv_succ, show iteratedDeriv j (fun t : ℝ => Real.exp (-t ^ 2)) =
      fun t => P.eval t * Real.exp (-t ^ 2) from funext hP]
    have h1 : HasDerivAt (fun t : ℝ => P.eval t) ((Polynomial.derivative P).eval x) x :=
      P.hasDerivAt x
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2)) (Real.exp (-x ^ 2) * (-2 * x)) x := by
      have ha : HasDerivAt (fun t : ℝ => -t ^ 2) (-2 * x) x := by
        simpa [neg_mul] using ((hasDerivAt_pow 2 x).const_mul (-1 : ℝ))
      exact ha.exp
    have hmul : HasDerivAt (fun t : ℝ => P.eval t * Real.exp (-t ^ 2))
        ((Polynomial.derivative P).eval x * Real.exp (-x ^ 2) +
          P.eval x * (Real.exp (-x ^ 2) * (-2 * x))) x := h1.mul h2
    rw [hmul.deriv]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    ring

private lemma abs_iteratedDeriv_exp_neg_sq_le (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ,
      |iteratedDeriv j (fun t : ℝ => Real.exp (-t ^ 2)) x| ≤ C * Real.exp (-x ^ 2 / 2) := by
  obtain ⟨P, hP⟩ := iteratedDeriv_exp_neg_sq j
  -- Elementary bound: `|P.eval x| ≤ (∑ i ∈ range (natDegree+1), |coeff i| * 2^i * (1 + i!)) * exp(x^2 / 2)`
  let C : ℝ := ∑ i ∈ Finset.range (P.natDegree + 1),
    |P.coeff i| * (2 : ℝ) ^ i * (1 + (Nat.factorial i : ℝ))
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨C, hC, fun x => ?_⟩
  rw [hP x, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hpow : ∀ i : ℕ, |x| ^ i ≤ (2 : ℝ) ^ i * (1 + (Nat.factorial i : ℝ)) * Real.exp (x ^ 2 / 2) := by
    intro i
    have hy : 0 ≤ x ^ 2 / 2 := by positivity
    have h1 : |x| ^ i ≤ 2 ^ i * (1 + (x ^ 2 / 2) ^ i) := by
      rcases le_or_gt |x| 2 with hx2 | hx2
      · calc |x| ^ i ≤ 2 ^ i := pow_le_pow_left₀ (abs_nonneg x) hx2 i
          _ ≤ 2 ^ i * (1 + (x ^ 2 / 2) ^ i) := by nlinarith [pow_nonneg hy i, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) i]
      · have hxsq : |x| ≤ x ^ 2 / 2 := by nlinarith [sq_abs x]
        calc |x| ^ i ≤ (x ^ 2 / 2) ^ i := pow_le_pow_left₀ (abs_nonneg x) hxsq i
          _ ≤ 2 ^ i * (1 + (x ^ 2 / 2) ^ i) := by
            have h2i : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
            nlinarith [pow_nonneg hy i]
    have h2 : (x ^ 2 / 2) ^ i ≤ (Nat.factorial i : ℝ) * Real.exp (x ^ 2 / 2) := by
      have := Real.pow_div_factorial_le_exp (x ^ 2 / 2) hy i
      have hfac : (0 : ℝ) < (Nat.factorial i : ℝ) := by exact_mod_cast Nat.factorial_pos i
      rw [div_le_iff₀ hfac, mul_comm] at this
      exact this
    have h3 : 1 ≤ Real.exp (x ^ 2 / 2) := Real.one_le_exp hy
    calc |x| ^ i ≤ 2 ^ i * (1 + (x ^ 2 / 2) ^ i) := h1
      _ ≤ 2 ^ i * (Real.exp (x ^ 2 / 2) + (Nat.factorial i : ℝ) * Real.exp (x ^ 2 / 2)) := by
          gcongr
      _ = 2 ^ i * (1 + (Nat.factorial i : ℝ)) * Real.exp (x ^ 2 / 2) := by ring
  have hP_le : |P.eval x| ≤ C * Real.exp (x ^ 2 / 2) := by
    rw [Polynomial.eval_eq_sum_range]
    calc |∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ i|
        ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * |x| ^ i := by
          refine Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_pow]
      _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1),
            |P.coeff i| * ((2 : ℝ) ^ i * (1 + (Nat.factorial i : ℝ)) * Real.exp (x ^ 2 / 2)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpow i) (abs_nonneg _)
      _ = C * Real.exp (x ^ 2 / 2) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
  calc |P.eval x| * Real.exp (-x ^ 2)
      ≤ (C * Real.exp (x ^ 2 / 2)) * Real.exp (-x ^ 2) :=
        mul_le_mul_of_nonneg_right hP_le (Real.exp_pos _).le
    _ = C * Real.exp (-x ^ 2 / 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma iteratedDeriv_comp_const_mul_smooth (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    ∀ (j : ℕ) (w : ℝ), iteratedDeriv j (fun x : ℝ => f (c * x)) w = c ^ j * iteratedDeriv j f (c * w)
  | 0, w => by simp
  | j + 1, w => by
    have hfn : iteratedDeriv j (fun x : ℝ => f (c * x)) = fun x => c ^ j * iteratedDeriv j f (c * x) :=
      funext (iteratedDeriv_comp_const_mul_smooth f hf c j)
    rw [iteratedDeriv_succ, hfn]
    have hd1 : HasDerivAt (fun x : ℝ => c * x) c w := by simpa using (hasDerivAt_id w).const_mul c
    have hd2 : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f (c * w)) (c * w) := by
      rw [iteratedDeriv_succ]
      exact ((contDiff_iteratedDeriv_one j (hf.of_le (by simp))).differentiable (by simp) (c * w)).hasDerivAt
    have hd : HasDerivAt (fun x : ℝ => c ^ j * iteratedDeriv j f (c * x))
        (c ^ j * (iteratedDeriv (j + 1) f (c * w) * c)) w :=
      (hd2.comp w hd1).const_mul (c ^ j)
    rw [hd.deriv, pow_succ]; ring

private lemma abs_iteratedDeriv_exp_neg_mul_sq_le (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℝ}, 0 < a → ∀ w : ℝ,
      |iteratedDeriv j (fun x : ℝ => Real.exp (-a * x ^ 2)) w| ≤
        C * (√a) ^ j * Real.exp (-a * w ^ 2 / 2) := by
  obtain ⟨C, hC, hle⟩ := abs_iteratedDeriv_exp_neg_sq_le j
  refine ⟨C, hC, fun {a} ha w => ?_⟩
  have hcomp : (fun x : ℝ => Real.exp (-a * x ^ 2)) =
      fun x : ℝ => (fun t : ℝ => Real.exp (-t ^ 2)) (√a * x) := by
    funext x; congr 1; rw [mul_pow, Real.sq_sqrt ha.le]; ring
  have hcd0 : ContDiff ℝ ∞ (fun t : ℝ => Real.exp (-t ^ 2)) := by fun_prop
  rw [hcomp, iteratedDeriv_comp_const_mul_smooth (fun t : ℝ => Real.exp (-t ^ 2)) hcd0 (√a) j w,
    abs_mul, abs_pow, abs_of_nonneg (Real.sqrt_nonneg a)]
  calc (√a) ^ j * |iteratedDeriv j (fun t => Real.exp (-t ^ 2)) (√a * w)|
      ≤ (√a) ^ j * (C * Real.exp (-(√a * w) ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (hle (√a * w)) (by positivity)
    _ = C * (√a) ^ j * Real.exp (-a * w ^ 2 / 2) := by
        rw [mul_pow, Real.sq_sqrt ha.le]; ring_nf

/-- Smoothness and uniform `|w|^{-2}` derivative decay of `gkerRaw κ` away from `0`:
for `|w| ≥ r > 0` and `κ ≥ κ₀ > 0`, `|iteratedDeriv j (gkerRaw κ) w| ≤ C(j, κ₀, r) / w^2`. -/
lemma contDiffOn_gkerRaw_away {κ₀ r : ℝ} (hκ₀ : 0 < κ₀) (hr : 0 < r) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {κ : ℝ}, κ₀ ≤ κ →
      ContDiffOn ℝ m (gkerRaw κ) {w : ℝ | r < |w|} ∧
      ∀ j ≤ m, ∀ w : ℝ, r < |w| → |iteratedDeriv j (gkerRaw κ) w| ≤ C / w ^ 2 := by
  -- For each `j`, bound `|iteratedDeriv j (fun w => exp(-t - κ² w²/(4t))/t) w|` uniformly on `|w| > r`
  have hker_bound : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ {κ : ℝ}, κ₀ ≤ κ → ∀ {w t : ℝ}, r < |w| → 0 < t →
        |iteratedDeriv j (fun x : ℝ => Real.exp (-t - κ ^ 2 * x ^ 2 / (4 * t)) / t) w| ≤
          B * (t ^ ((j : ℝ) / 2 + 1) * Real.exp (-t)) / w ^ 2 := by
    intro j
    obtain ⟨Cj, hCj, hle⟩ := abs_iteratedDeriv_exp_neg_mul_sq_le j
    set k : ℕ := j + 2
    set B : ℝ := Cj * (Nat.factorial k : ℝ) * (8 : ℝ) ^ k /
      ((2 : ℝ) ^ j * κ₀ ^ (j + 4) * r ^ (2 * (j + 1)))
    have hB : 0 ≤ B := by positivity
    refine ⟨B, hB, fun {κ} hκ {w t} hw ht => ?_⟩
    have hκ_pos : 0 < κ := lt_of_lt_of_le hκ₀ hκ
    have ha : 0 < κ ^ 2 / (4 * t) := by positivity
    have hw_pos : 0 < |w| := lt_trans hr hw
    have hsplit : (fun x : ℝ => Real.exp (-t - κ ^ 2 * x ^ 2 / (4 * t)) / t) =
        fun x : ℝ => (Real.exp (-t) / t) * Real.exp (-(κ ^ 2 / (4 * t)) * x ^ 2) := by
      funext x
      rw [show -t - κ ^ 2 * x ^ 2 / (4 * t) = -t + -(κ ^ 2 / (4 * t)) * x ^ 2 by ring,
        Real.exp_add]; ring
    rw [hsplit, iteratedDeriv_const_mul_field, abs_mul,
      abs_of_nonneg (div_nonneg (Real.exp_pos _).le ht.le)]
    have h1 := hle ha w
    have hsqrt : √(κ ^ 2 / (4 * t)) = κ / (2 * √t) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq hκ_pos.le,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hexp : Real.exp (-(κ ^ 2 / (4 * t)) * w ^ 2 / 2) ≤
        (Nat.factorial k : ℝ) * (8 * t / (κ ^ 2 * w ^ 2)) ^ k := by
      have hw0 : w ≠ 0 := abs_pos.mp hw_pos
      have hy : 0 < κ ^ 2 * w ^ 2 / (8 * t) := by positivity
      have hfac := Real.pow_div_factorial_le_exp (κ ^ 2 * w ^ 2 / (8 * t)) hy.le k
      have hinv : Real.exp (-(κ ^ 2 * w ^ 2 / (8 * t))) ≤
          (Nat.factorial k : ℝ) / (κ ^ 2 * w ^ 2 / (8 * t)) ^ k := by
        rw [Real.exp_neg, le_div_iff₀ (by positivity)]
        have hpos_f : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
        rw [div_le_iff₀ hpos_f] at hfac
        calc (Real.exp (κ ^ 2 * w ^ 2 / (8 * t)))⁻¹ * (κ ^ 2 * w ^ 2 / (8 * t)) ^ k
            ≤ (Real.exp (κ ^ 2 * w ^ 2 / (8 * t)))⁻¹ *
                (Real.exp (κ ^ 2 * w ^ 2 / (8 * t)) * (Nat.factorial k : ℝ)) :=
              mul_le_mul_of_nonneg_left hfac (by positivity)
          _ = (Nat.factorial k : ℝ) := by field_simp
      rw [show -(κ ^ 2 / (4 * t)) * w ^ 2 / 2 = -(κ ^ 2 * w ^ 2 / (8 * t)) by ring]
      refine hinv.trans (le_of_eq ?_)
      rw [div_pow, div_pow]; field_simp
    have hcomb : (Real.exp (-t) / t) * (Cj * (κ / (2 * √t)) ^ j *
          ((Nat.factorial k : ℝ) * (8 * t / (κ ^ 2 * w ^ 2)) ^ k)) ≤
        B * (t ^ ((j : ℝ) / 2 + 1) * Real.exp (-t)) / w ^ 2 := by
      have hκ_pow : κ₀ ^ (j + 4) ≤ κ ^ (j + 4) := pow_le_pow_left₀ hκ₀.le hκ (j + 4)
      have hr_pow : r ^ (2 * (j + 1)) ≤ |w| ^ (2 * (j + 1)) :=
        pow_le_pow_left₀ hr.le hw.le (2 * (j + 1))
      have hw_even : |w| ^ (2 * (j + 1)) = w ^ (2 * (j + 1)) := by
        rw [pow_mul, sq_abs, ← pow_mul]
      rw [hw_even] at hr_pow
      have ht_pow : (√t) ^ j = t ^ ((j : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← rpow_natCast (t ^ (1 / 2 : ℝ)) j, ← rpow_mul ht.le]
        congr 1; ring
      have ht_comb : t ^ k / (t * t ^ ((j : ℝ) / 2)) = t ^ ((j : ℝ) / 2 + 1) := by
        have hk_eq : t ^ k = t ^ ((j : ℝ) + 2) := by
          rw [← rpow_natCast t k]; congr 1; simp [k]
        rw [hk_eq, show t * t ^ ((j : ℝ) / 2) = t ^ ((j : ℝ) / 2 + 1) by
          rw [rpow_add ht, rpow_one]; ring, ← rpow_sub ht]
        congr 1; ring
      have hrew : (Real.exp (-t) / t) * (Cj * (κ / (2 * √t)) ^ j *
            ((Nat.factorial k : ℝ) * (8 * t / (κ ^ 2 * w ^ 2)) ^ k)) =
          (Cj * (Nat.factorial k : ℝ) * (8 : ℝ) ^ k / ((2 : ℝ) ^ j * κ ^ (j + 4) * w ^ (2 * (j + 1)))) *
            (t ^ ((j : ℝ) / 2 + 1) * Real.exp (-t)) / w ^ 2 := by
        rw [div_pow, mul_pow, ht_pow, div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
        have hts : t ^ ((j : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos ht _).ne'
        have hw0 : w ≠ 0 := abs_pos.mp hw_pos
        have hκc : κ ^ (2 * k) / κ ^ j = κ ^ (j + 4) := by
          rw [show 2 * k = j + (j + 4) by omega, pow_add,
            mul_div_cancel_left₀ _ (pow_ne_zero j hκ_pos.ne')]
        have hwc : w ^ (2 * k) / w ^ 2 = w ^ (2 * (j + 1)) := by
          rw [show 2 * k = 2 * (j + 1) + 2 by omega, pow_add,
            mul_div_cancel_right₀ _ (pow_ne_zero 2 hw0)]
        calc (Real.exp (-t) / t) * (Cj * (κ ^ j / (2 ^ j * t ^ ((j : ℝ) / 2))) *
              ((Nat.factorial k : ℝ) * (8 ^ k * t ^ k / (κ ^ (2 * k) * w ^ (2 * k)))))
            = (Cj * (Nat.factorial k : ℝ) * 8 ^ k / (2 ^ j * (κ ^ (2 * k) / κ ^ j) * (w ^ (2 * k) / w ^ 2))) *
                ((t ^ k / (t * t ^ ((j : ℝ) / 2))) * Real.exp (-t)) / w ^ 2 := by
              field_simp
          _ = _ := by rw [ht_comb, hκc, hwc]
      rw [hrew]
      have hcoef : Cj * (Nat.factorial k : ℝ) * (8 : ℝ) ^ k /
            ((2 : ℝ) ^ j * κ ^ (j + 4) * w ^ (2 * (j + 1))) ≤ B := by
        dsimp only [B]
        gcongr
      have hpos_t : 0 ≤ t ^ ((j : ℝ) / 2 + 1) * Real.exp (-t) := by positivity
      gcongr
    calc (Real.exp (-t) / t) * |iteratedDeriv j (fun x => Real.exp (-(κ ^ 2 / (4 * t)) * x ^ 2)) w|
        ≤ (Real.exp (-t) / t) * (Cj * (√(κ ^ 2 / (4 * t))) ^ j *
            Real.exp (-(κ ^ 2 / (4 * t)) * w ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (Real.exp (-t) / t) * (Cj * (κ / (2 * √t)) ^ j *
            ((Nat.factorial k : ℝ) * (8 * t / (κ ^ 2 * w ^ 2)) ^ k)) := by
          rw [hsqrt]; gcongr
      _ ≤ B * (t ^ ((j : ℝ) / 2 + 1) * Real.exp (-t)) / w ^ 2 := hcomb
  -- Extract uniform `B_j` for `j ≤ m` via `Finset.range (m + 1)`
  choose Bf hBf_nn hBf_le using hker_bound
  have hgam_int : ∀ j : ℕ, IntegrableOn (fun t : ℝ => t ^ ((j : ℝ) / 2 + 1) * Real.exp (-t))
      (Ioi (0 : ℝ)) := by
    intro j
    have ha : (0 : ℝ) < (j : ℝ) / 2 + 2 := by positivity
    have hG : ∫ t in Ioi (0 : ℝ), t ^ (((j : ℝ) / 2 + 2) - 1) * Real.exp (-t) =
        Real.Gamma ((j : ℝ) / 2 + 2) := by
      have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (j : ℝ) / 2 + 2) (r := 1) ha one_pos
      simpa [one_mul, div_one, one_rpow] using this
    have h0 : IntegrableOn (fun t : ℝ => t ^ (((j : ℝ) / 2 + 2) - 1) * Real.exp (-t)) (Ioi 0) := by
      by_contra hnot
      have h1 := integral_undef hnot
      rw [hG] at h1
      exact (Real.Gamma_pos_of_pos ha).ne' h1
    have heq : ((j : ℝ) / 2 + 2) - 1 = (j : ℝ) / 2 + 1 := by ring
    rwa [heq] at h0
  let C : ℝ := ∑ j ∈ Finset.range (m + 1),
    (2 * π)⁻¹ * Bf j * Real.Gamma ((j : ℝ) / 2 + 2)
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ => by
    have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (j : ℝ) / 2 + 2)
    have := hBf_nn j
    positivity
  refine ⟨C, hC, fun {κ} hκ => ?_⟩
  have hκ_pos : 0 < κ := lt_of_lt_of_le hκ₀ hκ
  -- Differentiate `∫_{t>0} exp(-t - κ² w² / (4t)) / t dt` `j` times on `{w | r < |w|}`
  have hopen : IsOpen {w : ℝ | r < |w|} := isOpen_lt continuous_const continuous_abs
  have hmeas_all : ∀ (j : ℕ) (w : ℝ), AEStronglyMeasurable
      (fun t : ℝ => iteratedDeriv j (fun x => Real.exp (-t - κ ^ 2 * x ^ 2 / (4 * t)) / t) w)
      (volume.restrict (Ioi 0)) := fun j w => by
    obtain ⟨Pj, hPj⟩ := iteratedDeriv_exp_neg_sq j
    have hfn : ∀ t ∈ Ioi (0 : ℝ),
        iteratedDeriv j (fun x => Real.exp (-t - κ ^ 2 * x ^ 2 / (4 * t)) / t) w =
        (Real.exp (-t) / t) * ((√(κ ^ 2 / (4 * t))) ^ j *
          (Pj.eval (√(κ ^ 2 / (4 * t)) * w) * Real.exp (-(√(κ ^ 2 / (4 * t)) * w) ^ 2))) := by
      intro t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      have hsplit : (fun x : ℝ => Real.exp (-t - κ ^ 2 * x ^ 2 / (4 * t)) / t) =
          fun x : ℝ => (Real.exp (-t) / t) * (fun u => Real.exp (-u ^ 2)) (√(κ ^ 2 / (4 * t)) * x) := by
        funext x
        dsimp only
        rw [mul_pow, Real.sq_sqrt (by positivity),
          show -t - κ ^ 2 * x ^ 2 / (4 * t) = -t + -(κ ^ 2 / (4 * t) * x ^ 2) by ring,
          Real.exp_add]; ring
      have hcd0 : ContDiff ℝ ∞ (fun u : ℝ => Real.exp (-u ^ 2)) := by fun_prop
      rw [hsplit, iteratedDeriv_const_mul_field,
        iteratedDeriv_comp_const_mul_smooth _ hcd0 _ j w, hPj]
    refine AEStronglyMeasurable.congr ?_
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => (hfn t ht).symm))
    refine Measurable.aestronglyMeasurable ?_
    have hPmeas : Measurable (fun u : ℝ => Pj.eval u) := Pj.continuous.measurable
    fun_prop
  have hstep : ∀ j : ℕ, ∀ w₀ : ℝ, r < |w₀| →
      HasDerivAt
        (fun w => ∫ t in Ioi (0 : ℝ),
          iteratedDeriv j (fun x => Real.exp (-t - κ ^ 2 * x ^ 2 / (4 * t)) / t) w)
        (∫ t in Ioi (0 : ℝ),
          iteratedDeriv (j + 1) (fun x => Real.exp (-t - κ ^ 2 * x ^ 2 / (4 * t)) / t) w₀) w₀ := by
    intro j w₀ hw₀
    let δ : ℝ := (|w₀| - r) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hball_sub : Metric.ball w₀ δ ⊆ {w : ℝ | r < |w|} := fun w hw => by
      rw [Metric.mem_ball, Real.dist_eq] at hw
      have htri := abs_sub_abs_le_abs_sub w₀ w
      rw [abs_sub_comm] at htri
      dsimp only [δ] at hw
      show r < |w|
      linarith
    have hF_int : Integrable
        (fun t : ℝ => iteratedDeriv j (fun x => Real.exp (-t - κ ^ 2 * x ^ 2 / (4 * t)) / t) w₀)
        (volume.restrict (Ioi 0)) := by
      refine ((hgam_int j).const_mul (Bf j / w₀ ^ 2)).mono' (hmeas_all j w₀) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      rw [Real.norm_eq_abs]
      have h1 := hBf_le j hκ hw₀ (mem_Ioi.mp ht)
      linarith [show Bf j * (t ^ ((j : ℝ) / 2 + 1) * Real.exp (-t)) / w₀ ^ 2 =
        Bf j / w₀ ^ 2 * (t ^ ((j : ℝ) / 2 + 1) * Real.exp (-t)) by ring]
    have hbound_int : Integrable
        (fun t : ℝ => (Bf (j + 1) / r ^ 2) * (t ^ (((j + 1 : ℕ) : ℝ) / 2 + 1) * Real.exp (-t)))
        (volume.restrict (Ioi 0)) := (hgam_int (j + 1)).const_mul _
    have hbound : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ w ∈ Metric.ball w₀ δ,
        ‖iteratedDeriv (j + 1) (fun x => Real.exp (-t - κ ^ 2 * x ^ 2 / (4 * t)) / t) w‖ ≤
          (Bf (j + 1) / r ^ 2) * (t ^ (((j + 1 : ℕ) : ℝ) / 2 + 1) * Real.exp (-t)) := by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht w hw => ?_)
      have hwr : r < |w| := hball_sub hw
      rw [Real.norm_eq_abs]
      have h1 := hBf_le (j + 1) hκ hwr (mem_Ioi.mp ht)
      have hrw : r ^ 2 ≤ w ^ 2 := by
        rw [← sq_abs w]; exact pow_le_pow_left₀ hr.le hwr.le 2
      have h2 : Bf (j + 1) * (t ^ (((j + 1 : ℕ) : ℝ) / 2 + 1) * Real.exp (-t)) / w ^ 2 ≤
          Bf (j + 1) * (t ^ (((j + 1 : ℕ) : ℝ) / 2 + 1) * Real.exp (-t)) / r ^ 2 := by
        have ht0 : 0 < t := mem_Ioi.mp ht
        have := hBf_nn (j + 1)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hrw
      linarith [show Bf (j + 1) * (t ^ (((j + 1 : ℕ) : ℝ) / 2 + 1) * Real.exp (-t)) / r ^ 2 =
        Bf (j + 1) / r ^ 2 * (t ^ (((j + 1 : ℕ) : ℝ) / 2 + 1) * Real.exp (-t)) by ring]
    have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ w ∈ Metric.ball w₀ δ,
        HasDerivAt
          (fun w' => iteratedDeriv j (fun x => Real.exp (-t - κ ^ 2 * x ^ 2 / (4 * t)) / t) w')
          (iteratedDeriv (j + 1) (fun x => Real.exp (-t - κ ^ 2 * x ^ 2 / (4 * t)) / t) w) w := by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t _ w _ => ?_)
      have hcd_x : ContDiff ℝ ∞ (fun x : ℝ => Real.exp (-t - κ ^ 2 * x ^ 2 / (4 * t)) / t) := by
        fun_prop
      rw [iteratedDeriv_succ]
      exact ((contDiff_iteratedDeriv_one j (hcd_x.of_le (by simp))).differentiable (by simp) w).hasDerivAt
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ hδ)
      (Eventually.of_forall (hmeas_all j)) hF_int (hmeas_all (j + 1) w₀)
      hbound hbound_int hdiff).2
  -- Show by induction on `k` that `gkerRaw κ` is `C^k` on `{w | r < |w|}` with exact `iteratedDeriv`
  let Gj : ℕ → ℝ → ℝ := fun j w => (2 * π)⁻¹ * ∫ t in Ioi (0 : ℝ),
    iteratedDeriv j (fun x => Real.exp (-t - κ ^ 2 * x ^ 2 / (4 * t)) / t) w
  have hGj_deriv : ∀ j w₀, r < |w₀| → HasDerivAt (Gj j) (Gj (j + 1) w₀) w₀ := fun j w₀ hw₀ =>
    (hstep j w₀ hw₀).const_mul (2 * π)⁻¹
  have hGj_cd : ∀ (k : ℕ) (j : ℕ), ContDiffOn ℝ k (Gj j) {w : ℝ | r < |w|} := by
    intro k
    induction k with
    | zero =>
      intro j
      exact contDiffOn_zero.mpr fun w₀ hw₀ =>
        (hGj_deriv j w₀ hw₀).continuousAt.continuousWithinAt
    | succ k ih =>
      intro j
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen hopen]
      refine ⟨fun w₀ hw₀ => (hGj_deriv j w₀ hw₀).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      refine (ih (j + 1)).congr fun w₀ hw₀ => ?_
      exact (hGj_deriv j w₀ hw₀).deriv
  have hGj_iter : ∀ j w₀, r < |w₀| → iteratedDeriv j (gkerRaw κ) w₀ = Gj j w₀ := by
    intro j
    induction j with
    | zero => intro w₀ _; simp [Gj, gkerRaw]
    | succ j ih =>
      intro w₀ hw₀
      have hev : iteratedDeriv j (gkerRaw κ) =ᶠ[𝓝 w₀] Gj j := by
        filter_upwards [hopen.mem_nhds hw₀] with w hw
        exact ih w hw
      rw [iteratedDeriv_succ, hev.deriv_eq, (hGj_deriv j w₀ hw₀).deriv]
  have hGj0 : Gj 0 = gkerRaw κ := by funext w; simp [Gj, gkerRaw]
  refine ⟨hGj0 ▸ hGj_cd m 0, fun j hj w hw => ?_⟩
  rw [hGj_iter j w hw]
  dsimp only [Gj]
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹)]
  have hG : ∫ t in Ioi (0 : ℝ), t ^ ((j : ℝ) / 2 + 1) * Real.exp (-t) =
      Real.Gamma ((j : ℝ) / 2 + 2) := by
    have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (j : ℝ) / 2 + 2) (r := 1)
      (by positivity) one_pos
    simpa [one_mul, div_one, one_rpow, show ((j : ℝ) / 2 + 2) - 1 = (j : ℝ) / 2 + 1 by ring] using this
  have hint_le : |∫ t in Ioi (0 : ℝ),
      iteratedDeriv j (fun x => Real.exp (-t - κ ^ 2 * x ^ 2 / (4 * t)) / t) w| ≤
      (Bf j / w ^ 2) * Real.Gamma ((j : ℝ) / 2 + 2) := by
    have habs_int : ∫ t in Ioi (0 : ℝ),
        |iteratedDeriv j (fun x => Real.exp (-t - κ ^ 2 * x ^ 2 / (4 * t)) / t) w| ≤
        ∫ t in Ioi (0 : ℝ), (Bf j / w ^ 2) * (t ^ ((j : ℝ) / 2 + 1) * Real.exp (-t)) := by
      have hdom : IntegrableOn (fun t : ℝ => (Bf j / w ^ 2) * (t ^ ((j : ℝ) / 2 + 1) * Real.exp (-t)))
          (Ioi 0) := (hgam_int j).const_mul _
      refine setIntegral_mono_on ?_ hdom measurableSet_Ioi fun t ht => ?_
      · refine hdom.mono' (hmeas_all j w).norm ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
        rw [Real.norm_eq_abs, abs_abs]
        have := hBf_le j hκ hw (mem_Ioi.mp ht)
        linarith [show Bf j * (t ^ ((j : ℝ) / 2 + 1) * Real.exp (-t)) / w ^ 2 =
          Bf j / w ^ 2 * (t ^ ((j : ℝ) / 2 + 1) * Real.exp (-t)) by ring]
      · have := hBf_le j hκ hw (mem_Ioi.mp ht)
        linarith [show Bf j * (t ^ ((j : ℝ) / 2 + 1) * Real.exp (-t)) / w ^ 2 =
          Bf j / w ^ 2 * (t ^ ((j : ℝ) / 2 + 1) * Real.exp (-t)) by ring]
    calc |∫ t in Ioi (0 : ℝ),
            iteratedDeriv j (fun x => Real.exp (-t - κ ^ 2 * x ^ 2 / (4 * t)) / t) w|
        ≤ ∫ t in Ioi (0 : ℝ),
            |iteratedDeriv j (fun x => Real.exp (-t - κ ^ 2 * x ^ 2 / (4 * t)) / t) w| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t in Ioi (0 : ℝ), (Bf j / w ^ 2) * (t ^ ((j : ℝ) / 2 + 1) * Real.exp (-t)) := habs_int
      _ = (Bf j / w ^ 2) * Real.Gamma ((j : ℝ) / 2 + 2) := by rw [integral_const_mul, hG]
  have hterm_le : (2 * π)⁻¹ * Bf j * Real.Gamma ((j : ℝ) / 2 + 2) ≤ C :=
    Finset.single_le_sum (f := fun i => (2 * π)⁻¹ * Bf i * Real.Gamma ((i : ℝ) / 2 + 2))
      (fun i _ => by
        have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (i : ℝ) / 2 + 2)
        have := hBf_nn i; positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  calc (2 * π)⁻¹ * |∫ t in Ioi (0 : ℝ),
          iteratedDeriv j (fun x => Real.exp (-t - κ ^ 2 * x ^ 2 / (4 * t)) / t) w|
      ≤ (2 * π)⁻¹ * ((Bf j / w ^ 2) * Real.Gamma ((j : ℝ) / 2 + 2)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = ((2 * π)⁻¹ * Bf j * Real.Gamma ((j : ℝ) / 2 + 2)) / w ^ 2 := by ring
    _ ≤ C / w ^ 2 := div_le_div_of_nonneg_right hterm_le (sq_nonneg w)

/-- Smooth globally bounded cutoff of the off-zero periodization tail
`v ↦ ∑'_{n ≠ 0} gkerRaw κ (v + 2π n)`, agreeing with the exact tail on `[-3π/4, 3π/4]`,
with uniform `C^m` bounds for all `κ ≥ κ₀ > 0`. -/
theorem KtailCut_smooth {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (m : ℕ) :
    ∃ (Ctail : ℝ) (KtailCut : ℝ → ℝ → ℝ), 0 ≤ Ctail ∧ ∀ {κ : ℝ}, κ₀ ≤ κ →
      ContDiff ℝ m (KtailCut κ) ∧
      (∀ j ≤ m, ∀ v : ℝ, |iteratedDeriv j (KtailCut κ) v| ≤ Ctail) ∧
      (∀ v ∈ Icc (-(3 * π / 4)) (3 * π / 4),
        KtailCut κ v = ∑' n : ℤ, if n = 0 then 0 else gkerRaw κ (v + 2 * π * n)) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨3 * π / 4, 7 * π / 8, by positivity, by linarith [pi_pos]⟩
  have hχ_cd : ContDiff ℝ ∞ χ := χ.contDiff
  have hχ_one : ∀ v ∈ Icc (-(3 * π / 4)) (3 * π / 4), χ v = 1 := fun v hv => by
    apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    exact hv
  have hχ_supp : ∀ v : ℝ, 7 * π / 8 ≤ |v| → χ v = 0 := fun v hv => by
    apply χ.zero_of_le_dist
    simpa [Real.dist_eq, sub_zero] using hv
  have hχ_bdd : ∃ Mχ : ℝ, 0 ≤ Mχ ∧ ∀ j ≤ m, ∀ v : ℝ, |iteratedDeriv j χ v| ≤ Mχ := by
    have heach : ∀ j : ℕ, ∃ Mj : ℝ, 0 ≤ Mj ∧ ∀ v : ℝ, |iteratedDeriv j χ v| ≤ Mj := fun j => by
      obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hχ_cd.continuous_iteratedDeriv j (by simp)).continuousOn (s := Icc (-π) π))
      refine ⟨max M0 0, le_max_right _ _, fun v => ?_⟩
      by_cases hv : v ∈ Icc (-π) π
      · exact (hM0 v hv).trans (le_max_left _ _)
      · have hzero : χ =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
          have hout : 7 * π / 8 < |v| := by
            by_contra hle
            have := not_lt.mp hle
            rw [abs_le] at this
            exact hv ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
          have hδ : 0 < |v| - 7 * π / 8 := by linarith
          filter_upwards [Metric.ball_mem_nhds v hδ] with t ht
          rw [Metric.mem_ball, Real.dist_eq] at ht
          have := abs_sub_abs_le_abs_sub v t
          rw [abs_sub_comm] at this
          exact hχ_supp t (by linarith)
        rw [hzero.iteratedDeriv j |>.self_of_nhds, iteratedDeriv_zero_fun, abs_zero]
        exact le_max_right _ _
    choose Mf hMf_nn hMf_le using heach
    refine ⟨∑ j ∈ Finset.range (m + 1), Mf j, Finset.sum_nonneg fun j _ => hMf_nn j, fun j hj v => ?_⟩
    exact (hMf_le j v).trans (Finset.single_le_sum (fun i _ => hMf_nn i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  obtain ⟨Mχ, hMχ, hχ_der⟩ := hχ_bdd
  obtain ⟨Cg, hCg, hg_away⟩ := contDiffOn_gkerRaw_away hκ₀ (r := π) pi_pos m
  have h_inv_sq : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 2) := by
    have h2 : Summable (fun n : ℤ => 2 / (1 + (n : ℝ) ^ 2)) :=
      (summable_inv_one_add_sq.mul_left 2).congr fun n => by ring
    refine h2.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    by_cases hn : n = 0
    · subst hn; norm_num
    · have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
        nlinarith [sq_abs (n : ℝ)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  let KtailCut : ℝ → ℝ → ℝ := fun κ v =>
    ∑' n : ℤ, if n = 0 then 0 else χ v * gkerRaw κ (v + 2 * π * n)
  let Cterm : ℝ := (2 : ℝ) ^ m * Mχ * Cg / π ^ 2
  let Ctail : ℝ := Cterm * ∑' n : ℤ, 1 / (n : ℝ) ^ 2
  have hCterm_nn : 0 ≤ Cterm := by positivity
  have hCtail_nn : 0 ≤ Ctail := mul_nonneg hCterm_nn (tsum_nonneg fun _ => by positivity)
  refine ⟨Ctail, KtailCut, hCtail_nn, fun {κ} hκ => ?_⟩
  obtain ⟨hg_cd, hg_der⟩ := hg_away hκ
  let term : ℤ → ℝ → ℝ := fun n v => if n = 0 then 0 else χ v * gkerRaw κ (v + 2 * π * n)
  have hterm_cd : ∀ n : ℤ, ContDiff ℝ m (term n) := fun n => by
    dsimp only [term]
    split_ifs with hn
    · exact contDiff_const
    · rw [contDiff_iff_contDiffAt]
      intro v
      by_cases hv : |v| < 15 * π / 16
      · have hdist : π < |v + 2 * π * (n : ℝ)| := by
          have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
          have htri := abs_sub_abs_le_abs_add (2 * π * (n : ℝ)) v
          rw [add_comm, abs_mul, abs_of_pos Real.two_pi_pos] at htri
          nlinarith [pi_pos]
        have hopen : IsOpen {w : ℝ | π < |w|} := isOpen_lt continuous_const continuous_abs
        have hcd_g : ContDiffAt ℝ m (fun t => gkerRaw κ (t + 2 * π * n)) v :=
          ContDiffAt.comp (g := gkerRaw κ) (f := fun t => t + 2 * π * n) v
            (hg_cd.contDiffAt (hopen.mem_nhds hdist))
            ((contDiff_id.add contDiff_const).contDiffAt)
        exact (hχ_cd.of_le (by simp)).contDiffAt.mul hcd_g
      · have hge : 15 * π / 16 ≤ |v| := not_lt.mp hv
        have hδ : 0 < π / 16 := by positivity
        have hev : (fun t => χ t * gkerRaw κ (t + 2 * π * n)) =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
          filter_upwards [Metric.ball_mem_nhds v hδ] with t ht
          rw [Metric.mem_ball, Real.dist_eq] at ht
          have := abs_sub_abs_le_abs_sub v t
          rw [abs_sub_comm] at this
          rw [hχ_supp t (by linarith [pi_pos]), zero_mul]
        exact contDiffAt_const.congr_of_eventuallyEq hev
  have hterm_bound : ∀ (k : ℕ) (n : ℤ) (v : ℝ), (k : ℕ∞) ≤ (m : ℕ∞) →
      ‖iteratedFDeriv ℝ k (term n) v‖ ≤ Cterm * (1 / (n : ℝ) ^ 2) := by
    intro k n v hk
    have hkm : k ≤ m := Nat.cast_le.mp hk
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    dsimp only [term]
    split_ifs with hn
    · rw [iteratedDeriv_zero_fun, abs_zero]; positivity
    · by_cases hv : 7 * π / 8 < |v|
      · have hδ : 0 < |v| - 7 * π / 8 := by linarith
        have hev : (fun t => χ t * gkerRaw κ (t + 2 * π * n)) =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
          filter_upwards [Metric.ball_mem_nhds v hδ] with t ht
          rw [Metric.mem_ball, Real.dist_eq] at ht
          have := abs_sub_abs_le_abs_sub v t
          rw [abs_sub_comm] at this
          rw [hχ_supp t (by linarith), zero_mul]
        rw [hev.iteratedDeriv k |>.self_of_nhds, iteratedDeriv_zero_fun, abs_zero]; positivity
      · have hv_le : |v| ≤ 7 * π / 8 := not_lt.mp hv
        have hdist : π * |(n : ℝ)| ≤ |v + 2 * π * (n : ℝ)| := by
          have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
          have htri := abs_sub_abs_le_abs_add (2 * π * (n : ℝ)) v
          rw [add_comm, abs_mul, abs_of_pos Real.two_pi_pos] at htri
          nlinarith [pi_pos]
        have hgt : π < |v + 2 * π * (n : ℝ)| := by
          have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
          have htri := abs_sub_abs_le_abs_add (2 * π * (n : ℝ)) v
          rw [add_comm, abs_mul, abs_of_pos Real.two_pi_pos] at htri
          nlinarith [pi_pos]
        have hopen : IsOpen {w : ℝ | π < |w|} := isOpen_lt continuous_const continuous_abs
        have hcd_g : ContDiffAt ℝ k (fun t => gkerRaw κ (t + 2 * π * n)) v :=
          ContDiffAt.comp (g := gkerRaw κ) (f := fun t => t + 2 * π * n) v
            ((hg_cd.of_le (by exact_mod_cast hkm : (k : WithTop ℕ∞) ≤ (m : WithTop ℕ∞))).contDiffAt
              (hopen.mem_nhds hgt))
            ((contDiff_id.add contDiff_const).contDiffAt)
        have hleib := iteratedDeriv_mul ((hχ_cd.of_le (by simp)).contDiffAt) hcd_g
        change |iteratedDeriv k ((⇑χ) * fun t => gkerRaw κ (t + 2 * π * (n : ℝ))) v| ≤ _
        rw [hleib]
        have hsq_le : π ^ 2 * (n : ℝ) ^ 2 ≤ (v + 2 * π * (n : ℝ)) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hdist 2
          simpa [mul_pow, sq_abs] using h1
        have hn_ne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
        have hinv_le : Cg / (v + 2 * π * (n : ℝ)) ^ 2 ≤ Cg / (π ^ 2 * (n : ℝ) ^ 2) := by
          gcongr
        calc |∑ i ∈ Finset.range (k + 1),
                (k.choose i : ℝ) * iteratedDeriv i χ v *
                  iteratedDeriv (k - i) (fun t => gkerRaw κ (t + 2 * π * n)) v|
            ≤ ∑ i ∈ Finset.range (k + 1),
                |(k.choose i : ℝ) * iteratedDeriv i χ v *
                  iteratedDeriv (k - i) (fun t => gkerRaw κ (t + 2 * π * n)) v| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.range (k + 1),
                (k.choose i : ℝ) * (Mχ * (Cg / (π ^ 2 * (n : ℝ) ^ 2))) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
                iteratedDeriv_comp_add_const]
              have h1 := hχ_der i (hik.trans hkm) v
              have h2 := (hg_der (k - i) ((Nat.sub_le k i).trans hkm) (v + 2 * π * n) hgt).trans hinv_le
              calc (k.choose i : ℝ) * |iteratedDeriv i χ v| *
                    |iteratedDeriv (k - i) (gkerRaw κ) (v + 2 * π * n)|
                  ≤ (k.choose i : ℝ) * Mχ * (Cg / (π ^ 2 * (n : ℝ) ^ 2)) := by gcongr
                _ = _ := by ring
          _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * (Mχ * (Cg / (π ^ 2 * (n : ℝ) ^ 2))) := by
              rw [Finset.sum_mul]
          _ = (2 : ℝ) ^ k * (Mχ * (Cg / (π ^ 2 * (n : ℝ) ^ 2))) := by
              rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
          _ ≤ (2 : ℝ) ^ m * (Mχ * (Cg / (π ^ 2 * (n : ℝ) ^ 2))) := by
              have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hkm
              gcongr
          _ = Cterm * (1 / (n : ℝ) ^ 2) := by dsimp only [Cterm]; ring
  have hv_sum : ∀ k : ℕ, (k : ℕ∞) ≤ (m : ℕ∞) → Summable (fun n : ℤ => Cterm * (1 / (n : ℝ) ^ 2)) :=
    fun _ _ => h_inv_sq.mul_left Cterm
  have hK_cd : ContDiff ℝ m (KtailCut κ) := contDiff_tsum hterm_cd hv_sum hterm_bound
  refine ⟨hK_cd, fun j hj v => ?_, fun v hv => ?_⟩
  · have hnorm_eq : |iteratedDeriv j (KtailCut κ) v| = ‖iteratedFDeriv ℝ j (KtailCut κ) v‖ := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    rw [hnorm_eq, show KtailCut κ = fun t => ∑' n : ℤ, term n t from rfl,
      iteratedFDeriv_tsum hterm_cd hv_sum hterm_bound (by exact_mod_cast hj)]
    have hsum_j : Summable (fun n : ℤ => ‖iteratedFDeriv ℝ j (term n) v‖) :=
      (hv_sum j (by exact_mod_cast hj)).of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun n => hterm_bound j n v (by exact_mod_cast hj))
    calc ‖∑' n : ℤ, iteratedFDeriv ℝ j (term n) v‖
        ≤ ∑' n : ℤ, ‖iteratedFDeriv ℝ j (term n) v‖ := norm_tsum_le_tsum_norm hsum_j
      _ ≤ ∑' n : ℤ, Cterm * (1 / (n : ℝ) ^ 2) :=
          hsum_j.tsum_le_tsum (fun n => hterm_bound j n v (by exact_mod_cast hj))
            (hv_sum j (by exact_mod_cast hj))
      _ = Ctail := tsum_mul_left
  · dsimp only [KtailCut]
    refine tsum_congr fun n => ?_
    split_ifs with hn
    · rfl
    · rw [hχ_one v hv, one_mul]

end SQG.WaveFourier
