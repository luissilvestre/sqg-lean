/-
The Fourier side of the heat kernel formula for the velocity:

* `component_time_integral`: a component `v` of the velocity of `f` is
  `∫_0^∞ (π t)^{-1/2} (a_t * f) dt`, where `a_t` is the multiplier `i ν(k) e^{-t|k|²}`;
* `conv_amult_eq`: for fixed `t > 0` the convolutions with the multipliers
  `∓ i k_j e^{-t|k|²}` are the components of `∫_{cell} (f(x+z) - f(x)) heatPer t (-z) dz`.
-/
import Sqg.Torus.Repr.Poisson
import Sqg.Torus.Repr.Shift
import Sqg.Torus.Repr.Heat
import Sqg.Torus.Velocity

open Real Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace SQG.Repr

/-- The multiplier `i ν(k) e^{-t|k|²}`. -/
def amultν (ν : ℤ × ℤ → ℤ) (t : ℝ) (k : ℤ × ℤ) : ℂ :=
  Complex.I * (ν k : ℂ) * (Real.exp (-t * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) : ℝ)

/-- The multiplier `i ν(k) / |k|`. -/
def msym (ν : ℤ × ℤ → ℤ) (k : ℤ × ℤ) : ℂ :=
  Complex.I * (ν k : ℂ) / (√((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) : ℝ)

lemma amult1_eq (t : ℝ) : amult1 t = amultν (fun k => -k.2) t := by
  funext k
  simp only [amult1, amultν]
  push_cast
  ring

lemma amult2_eq (t : ℝ) : amult2 t = amultν (fun k => k.1) t := rfl

/-- The Fourier coefficients of a smooth periodic function, times a bounded multiplier of
the form `i ν(k)/|k|`, are summable. -/
lemma summable_msym_fourierCoeff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic2 f)
    {ν : ℤ × ℤ → ℤ} (hν : ∀ k : ℤ × ℤ, (ν k : ℝ) ^ 2 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) :
    Summable fun k => ‖msym ν k * fourierCoeff (fun x => (f x : ℂ)) k‖ := by
  have hφ : Fam univ (fun p : ℝ × (ℝ × ℝ) => f p.2) :=
    ⟨(hf.comp contDiff_snd).contDiffOn, fun t _ => hper⟩
  have hG := hφ.reg uniqueDiffOn_univ
  have h0 : (0 : ℝ) ∈ (univ : Set ℝ) := mem_univ _
  have h1 := summable_norm_conv_coeff (summable_mult hν) (hG.continuous_slice' h0)
    (hG.2 0 h0).ofReal
  refine h1.congr fun k => ?_
  rw [hφ.fourierCoeff_reg uniqueDiffOn_univ h0, mult_mul]
  rfl

/-- A continuous periodic function with summable Fourier coefficients is the sum of its
Fourier series. -/
lemma hasSum_of_fourierCoeff {v : ℝ × ℝ → ℂ} (hv : Continuous v) (hvp : Periodic2 v)
    {c : ℤ × ℤ → ℂ} (hc : Summable fun k => ‖c k‖) (h : ∀ k, fourierCoeff v k = c k)
    (x : ℝ × ℝ) : HasSum (fun k => c k * ek k x) (v x) := by
  have hcont : Continuous (fun x => ∑' k, c k * ek k x) :=
    continuous_tsum (fun k => continuous_const.mul (continuous_ek k)) hc
      (fun k z => by rw [norm_mul, norm_ek, mul_one])
  have hper : Periodic2 (fun x => ∑' k, c k * ek k x) := fun a b =>
    ⟨by simp only [(periodic2_ek _ a b).1], by simp only [(periodic2_ek _ a b).2]⟩
  have e : v = fun x => ∑' k, c k * ek k x :=
    fourierCoeff_ext hv hcont hvp hper (fun k => by rw [h k, fourierCoeff_tsum hc])
  rw [e]
  have hs : Summable fun k => ‖c k * ek k x‖ := by
    simpa [norm_mul, norm_ek] using hc
  exact hs.of_norm.hasSum

lemma integral_cw_amultν {ν : ℤ × ℤ → ℤ}
    (hν : ∀ k : ℤ × ℤ, (ν k : ℝ) ^ 2 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) (k : ℤ × ℤ) (C : ℂ) :
    IntegrableOn (fun t => (cw t : ℂ) * (amultν ν t k * C)) (Ioi (0 : ℝ)) ∧
    ∫ t in Ioi (0 : ℝ), (cw t : ℂ) * (amultν ν t k * C) = msym ν k * C ∧
    ∫ t in Ioi (0 : ℝ), ‖(cw t : ℂ) * (amultν ν t k * C)‖ = ‖msym ν k * C‖ := by
  by_cases hk : k = 0
  · subst hk
    have h0 : ν 0 = 0 := by
      have := hν 0
      simp only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero] at this
      have h1 : (ν 0 : ℝ) = 0 := by nlinarith [sq_nonneg (ν 0 : ℝ)]
      exact_mod_cast h1
    have e1 : ∀ t, (cw t : ℂ) * (amultν ν t 0 * C) = 0 := by
      intro t
      simp [amultν, h0]
    have e2 : msym ν 0 = 0 := by simp [msym, h0]
    simp only [e1, e2, zero_mul, norm_zero, integral_zero, and_self, and_true]
    exact integrableOn_zero
  · set A : ℝ := (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 with hA
    have hApos : 0 < A := by
      have h : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hk (Prod.ext hcon.1 hcon.2)
      rcases h with h | h
      · have : (0 : ℝ) < (k.1 : ℝ) ^ 2 := by positivity
        nlinarith [sq_nonneg (k.2 : ℝ)]
      · have : (0 : ℝ) < (k.2 : ℝ) ^ 2 := by positivity
        nlinarith [sq_nonneg (k.1 : ℝ)]
    have e : ∀ t, (cw t : ℂ) * (amultν ν t k * C) =
        ((cw t * Real.exp (-(A * t)) : ℝ) : ℂ) * (Complex.I * (ν k : ℂ) * C) := by
      intro t
      simp only [amultν]
      rw [show -t * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) = -(A * t) by rw [hA]; ring]
      push_cast
      ring
    have hI : IntegrableOn (fun t => ((cw t * Real.exp (-(A * t)) : ℝ) : ℂ) *
        (Complex.I * (ν k : ℂ) * C)) (Ioi (0 : ℝ)) :=
      ((integrableOn_cw_exp hApos).ofReal).mul_const _
    have hval : ∫ t in Ioi (0 : ℝ), ((cw t * Real.exp (-(A * t)) : ℝ) : ℂ) *
        (Complex.I * (ν k : ℂ) * C) = ((1 / √A : ℝ) : ℂ) * (Complex.I * (ν k : ℂ) * C) := by
      rw [integral_mul_const, integral_complex_ofReal, integral_cw_exp hApos]
    have hsq : ((√A : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hApos).ne'
    have hm : msym ν k * C = ((1 / √A : ℝ) : ℂ) * (Complex.I * (ν k : ℂ) * C) := by
      simp only [msym, ← hA]
      push_cast
      field_simp
    simp_rw [e]
    refine ⟨hI, by rw [hval, hm], ?_⟩
    have hn : ∀ t, ‖((cw t * Real.exp (-(A * t)) : ℝ) : ℂ) * (Complex.I * (ν k : ℂ) * C)‖ =
        cw t * Real.exp (-(A * t)) * ‖Complex.I * (ν k : ℂ) * C‖ := by
      intro t
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (cw_nonneg t) (Real.exp_pos _).le)]
    simp_rw [hn]
    rw [integral_mul_const, integral_cw_exp hApos, hm, norm_mul (((1 / √A : ℝ)) : ℂ),
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- **Heat kernel formula, Fourier side.** A continuous periodic function `v` with Fourier
coefficients `i ν(k)/|k| f̂(k)` is `∫_0^∞ (π t)^{-1/2} (a_t * f) dt`, where `a_t * f` has
Fourier coefficients `i ν(k) e^{-t|k|²} f̂(k)`. -/
theorem component_time_integral {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic2 f)
    {ν : ℤ × ℤ → ℤ} (hν : ∀ k : ℤ × ℤ, (ν k : ℝ) ^ 2 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)
    (ha : ∀ t, 0 < t → Summable fun k => ‖amultν ν t k‖)
    {v : ℝ × ℝ → ℂ} (hv : Continuous v) (hvp : Periodic2 v)
    (hcoef : ∀ k, fourierCoeff v k = msym ν k * fourierCoeff (fun x => (f x : ℂ)) k)
    (x : ℝ × ℝ) :
    v x = ∫ t in Ioi (0 : ℝ), (cw t : ℂ) * conv (amultν ν t) (fun z => (f z : ℂ)) x := by
  set fc := fourierCoeff (fun x => (f x : ℂ)) with hfc
  have hfcont : Continuous fun z => (f z : ℂ) :=
    Complex.continuous_ofReal.comp hf.continuous
  have hsum := summable_msym_fourierCoeff hf hper hν
  have h1 := hasSum_of_fourierCoeff hv hvp hsum hcoef x
  set F : ℤ × ℤ → ℝ → ℂ := fun k t => (cw t : ℂ) * (amultν ν t k * (fc k * ek k x)) with hFdef
  have hF := fun k => integral_cw_amultν hν k (fc k * ek k x)
  have h2 := hasSum_integral_of_summable_integral_norm (F := F)
    (μ := volume.restrict (Ioi (0 : ℝ))) (fun k => (hF k).1) (by
      simp only [hFdef]
      simp_rw [fun k => (hF k).2.2]
      refine hsum.congr fun k => ?_
      rw [← mul_assoc, norm_mul _ (ek k x), norm_ek, mul_one])
  have h3 : (fun k => ∫ t in Ioi (0 : ℝ), F k t) = fun k => msym ν k * fc k * ek k x :=
    funext fun k => by rw [(hF k).2.1, mul_assoc]
  rw [h3] at h2
  rw [h1.unique h2]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [hFdef]
  rw [tsum_mul_left, ← (hasSum_conv (ha t ht) hfcont hper.ofReal x).tsum_eq]
  congr 1
  exact tsum_congr fun k => by ring

/-! ### The space side, for fixed `t > 0` -/

lemma periodic2_comp_add_left {E : Type*} {g : ℝ × ℝ → E} (hg : Periodic2 g) (x : ℝ × ℝ) :
    Periodic2 (fun z => g (x + z)) := by
  intro a b
  have h := hg (x.1 + a) (x.2 + b)
  have e1 : x + (a + 2 * π, b) = (x.1 + a + 2 * π, x.2 + b) := by
    ext <;> simp [add_assoc]
  have e2 : x + (a, b + 2 * π) = (x.1 + a, x.2 + b + 2 * π) := by
    ext <;> simp [add_assoc]
  have e3 : x + (a, b) = (x.1 + a, x.2 + b) := rfl
  simp only [e1, e2, e3]
  exact h

lemma periodic2_ker (a : ℤ × ℤ → ℂ) : Periodic2 (ker a) := fun x y =>
  ⟨by simp only [ker, (periodic2_ek _ x y).1], by simp only [ker, (periodic2_ek _ x y).2]⟩

lemma isCompact_cell : IsCompact cell := isCompact_Icc.prod isCompact_Icc

lemma conv_one_eq_zero {a : ℤ × ℤ → ℂ} (ha : Summable fun k => ‖a k‖) (h0 : a 0 = 0)
    (x : ℝ × ℝ) : conv a (fun _ => (1 : ℂ)) x = 0 := by
  have h := hasSum_conv ha (g := fun _ => (1 : ℂ)) continuous_const (fun _ _ => ⟨rfl, rfl⟩) x
  have hz : (fun k => a k * fourierCoeff (fun _ : ℝ × ℝ => (1 : ℂ)) k * ek k x) =
      fun _ => 0 := by
    funext k
    have h1 : fourierCoeff (fun _ : ℝ × ℝ => (1 : ℂ)) k = if (0 : ℤ × ℤ) = k then 1 else 0 := by
      rw [← fourierCoeff_ek 0 k]
      congr 1
      funext z
      simp
    rw [h1]
    by_cases hk : (0 : ℤ × ℤ) = k
    · subst hk
      simp [h0]
    · simp [hk]
  rw [hz] at h
  exact h.unique hasSum_zero

/-- A convolution whose kernel is real, written as an integral over the centered period
square, with the value at the center subtracted (the multiplier vanishes at zero). -/
lemma conv_eq_cell_integral {a : ℤ × ℤ → ℂ} (ha : Summable fun k => ‖a k‖) (h0 : a 0 = 0)
    {p : ℝ × ℝ → ℝ} (hp : Continuous p)
    (hker : ∀ z, ker a z = (((2 * π) ^ 2 : ℝ) : ℂ) * (p z : ℂ))
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) (hper : Periodic2 f) (x : ℝ × ℝ) :
    conv a (fun z => (f z : ℂ)) x = ((∫ z in cell, (f (x + z) - f x) * p z : ℝ) : ℂ) := by
  have hπ : (((2 * π) ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have key : ∀ g : ℝ × ℝ → ℂ, Continuous g → Periodic2 g →
      conv a g x = ∫ z in cell, (p z : ℂ) * g (x + z) := by
    intro g hg hgp
    unfold conv
    have hc : Continuous (fun z => ker a z * g (x + z)) :=
      (continuous_ker ha).mul (hg.comp (continuous_const.add continuous_id))
    have hpd : Periodic2 (fun z => ker a z * g (x + z)) :=
      (periodic2_ker a).mul (periodic2_comp_add_left hgp x)
    rw [← setIntegral_cell_eq_Q hc hpd, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [hker]
    rw [Complex.ofReal_inv]
    field_simp
  have hfc : Continuous fun z => (f z : ℂ) := Complex.continuous_ofReal.comp hf
  have hpc : Continuous fun z => (p z : ℂ) := Complex.continuous_ofReal.comp hp
  have k1 := key _ hfc hper.ofReal
  have k2 := key (fun _ => 1) continuous_const (fun _ _ => ⟨rfl, rfl⟩)
  rw [conv_one_eq_zero ha h0] at k2
  rw [k1, ← integral_complex_ofReal]
  have e : ∀ z, (((f (x + z) - f x) * p z : ℝ) : ℂ) =
      (p z : ℂ) * (f (x + z) : ℂ) - (f x : ℂ) * ((p z : ℂ) * 1) := by
    intro z
    push_cast
    ring
  simp_rw [e]
  have i1 : IntegrableOn (fun z => (p z : ℂ) * (f (x + z) : ℂ)) cell :=
    (hpc.mul (hfc.comp (continuous_const.add continuous_id))).continuousOn.integrableOn_compact
      isCompact_cell
  have i2 : IntegrableOn (fun z => (f x : ℂ) * ((p z : ℂ) * 1)) cell :=
    (continuous_const.mul (hpc.mul continuous_const)).continuousOn.integrableOn_compact
      isCompact_cell
  rw [integral_sub i1 i2, integral_const_mul, ← k2, mul_zero, sub_zero]

/-- The periodized gradient of the Gaussian is continuous. -/
lemma continuous_heatPer {t : ℝ} (ht : 0 < t) : Continuous (heatPer t) := by
  have hπ : ((2 * π) ^ 2 : ℝ) ≠ 0 := by positivity
  have h1 : ∀ w, (heatPer t w).1 = (ker (amult1 t) (-w)).re / (2 * π) ^ 2 := by
    intro w
    rw [ker_amult1 ht, neg_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp
  have h2 : ∀ w, (heatPer t w).2 = (ker (amult2 t) (-w)).re / (2 * π) ^ 2 := by
    intro w
    rw [ker_amult2 ht, neg_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp
  have e : heatPer t = fun w => ((ker (amult1 t) (-w)).re / (2 * π) ^ 2,
      (ker (amult2 t) (-w)).re / (2 * π) ^ 2) := by
    funext w
    exact Prod.ext (h1 w) (h2 w)
  rw [e]
  have c1 := continuous_ker (summable_amult1 ht)
  have c2 := continuous_ker (summable_amult2 ht)
  fun_prop

/-- **Heat kernel formula, space side.** For `t > 0`, the convolutions with the multipliers
`∓ i k_j e^{-t|k|²}` are the components of `∫ (f(x+z) - f(x)) J∇p_t(-z) dz`. -/
theorem conv_amult_eq {t : ℝ} (ht : 0 < t) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (hper : Periodic2 f) (x : ℝ × ℝ) :
    conv (amult1 t) (fun z => (f z : ℂ)) x =
        (((∫ z in cell, (f (x + z) - f x) • heatPer t (-z)).1 : ℝ) : ℂ) ∧
    conv (amult2 t) (fun z => (f z : ℂ)) x =
        (((∫ z in cell, (f (x + z) - f x) • heatPer t (-z)).2 : ℝ) : ℂ) := by
  have hP : Continuous fun z => heatPer t (-z) := (continuous_heatPer ht).comp continuous_neg
  have hI : IntegrableOn (fun z => (f (x + z) - f x) • heatPer t (-z)) cell :=
    (((hf.comp (continuous_const.add continuous_id)).sub continuous_const).smul
      hP).continuousOn.integrableOn_compact isCompact_cell
  constructor
  · rw [fst_integral hI]
    exact conv_eq_cell_integral (summable_amult1 ht) (by simp [amult1])
      (p := fun z => (heatPer t (-z)).1) (continuous_fst.comp hP)
      (fun z => ker_amult1 ht z) hf hper x
  · rw [snd_integral hI]
    exact conv_eq_cell_integral (summable_amult2 ht) (by simp [amult2])
      (p := fun z => (heatPer t (-z)).2) (continuous_snd.comp hP)
      (fun z => ker_amult2 ht z) hf hper x

end SQG.Repr
