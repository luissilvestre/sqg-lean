/-
Basic calculus of the Fourier coefficients `SQG.fourierCoeff` of periodic functions on
`ℝ × ℝ`: linearity, translations, reflections, conjugation, integration by parts,
termwise integration of trigonometric series.

Everything in this file is proved (no `sorry`).
-/
import Sqg.Reduction
import Sqg.Torus.Uniqueness

open Real Set MeasureTheory
open scoped ContDiff ComplexConjugate

noncomputable section

namespace SQG

/-! ### The period square and the exponentials -/

/-- The period square `[0, 2π]²`. -/
def Q : Set (ℝ × ℝ) := Icc 0 (2 * π) ×ˢ Icc 0 (2 * π)

lemma isCompact_Q : IsCompact Q := isCompact_Icc.prod isCompact_Icc

lemma integrableOn_Q {h : ℝ × ℝ → ℂ} (hh : Continuous h) : IntegrableOn h Q :=
  hh.continuousOn.integrableOn_compact isCompact_Q

/-- Iterated interval integrals over a period are integrals over the period square. -/
lemma iterated_eq_setIntegral {h : ℝ × ℝ → ℂ} (hh : Continuous h) :
    ∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π), h (x, y) = ∫ z in Q, h z := by
  have hπ : (0 : ℝ) ≤ 2 * π := by positivity
  simp_rw [intervalIntegral.integral_of_le hπ, ← integral_Icc_eq_integral_Ioc]
  rw [Q, Measure.volume_eq_prod, setIntegral_prod]
  exact integrableOn_Q hh

/-- The order of integration can be exchanged. -/
lemma iterated_swap {h : ℝ × ℝ → ℂ} (hh : Continuous h) :
    ∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π), h (x, y) =
      ∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π), h (y, x) := by
  have h2 := iterated_eq_setIntegral (h := fun z => h z.swap) (by fun_prop)
  simp only [Prod.swap_prod_mk] at h2
  rw [iterated_eq_setIntegral hh, h2]
  rw [Q, Measure.volume_eq_prod, setIntegral_prod_swap]

/-- The exponential `e^{i k·z}`. -/
def ek (k : ℤ × ℤ) (z : ℝ × ℝ) : ℂ := Complex.exp (Complex.I * (k.1 * z.1 + k.2 * z.2))

lemma continuous_ek (k : ℤ × ℤ) : Continuous (ek k) := by
  unfold ek; fun_prop

lemma ek_neg_apply (k : ℤ × ℤ) (z : ℝ × ℝ) :
    ek (-k) z = Complex.exp (-Complex.I * (k.1 * z.1 + k.2 * z.2)) := by
  unfold ek
  congr 1
  push_cast [Prod.fst_neg, Prod.snd_neg]
  ring

lemma ek_add_index (k l : ℤ × ℤ) (z : ℝ × ℝ) : ek (k + l) z = ek k z * ek l z := by
  unfold ek
  rw [← Complex.exp_add]
  congr 1
  push_cast [Prod.fst_add, Prod.snd_add]
  ring

lemma ek_add (k : ℤ × ℤ) (z w : ℝ × ℝ) : ek k (z + w) = ek k z * ek k w := by
  unfold ek
  rw [← Complex.exp_add]
  congr 1
  push_cast [Prod.fst_add, Prod.snd_add]
  ring

@[simp] lemma ek_zero_index (z : ℝ × ℝ) : ek 0 z = 1 := by
  simp [ek]

@[simp] lemma ek_zero (k : ℤ × ℤ) : ek k 0 = 1 := by
  simp [ek]

lemma ek_mul_ek_neg (k : ℤ × ℤ) (z : ℝ × ℝ) : ek k z * ek (-k) z = 1 := by
  rw [← ek_add_index, add_neg_cancel, ek_zero_index]

lemma norm_ek (k : ℤ × ℤ) (z : ℝ × ℝ) : ‖ek k z‖ = 1 := by
  unfold ek
  have : Complex.I * ((k.1 : ℂ) * (z.1 : ℂ) + (k.2 : ℂ) * (z.2 : ℂ)) =
      ((k.1 * z.1 + k.2 * z.2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma conj_ek (k : ℤ × ℤ) (z : ℝ × ℝ) : conj (ek k z) = ek (-k) z := by
  rw [ek_neg_apply]
  unfold ek
  rw [← Complex.exp_conj]
  congr 1
  simp

lemma periodic2_ek (k : ℤ × ℤ) : Periodic2 (ek k) := by
  intro x y
  have h1 : ek k (x + 2 * π, y) = ek k (x, y) * ek k (2 * π, 0) := by
    rw [← ek_add]; simp
  have h2 : ek k (x, y + 2 * π) = ek k (x, y) * ek k (0, 2 * π) := by
    rw [← ek_add]; simp
  have h3 : ek k (2 * π, 0) = 1 := by
    unfold ek
    have : Complex.I * ((k.1 : ℂ) * ((2 * π : ℝ) : ℂ) + (k.2 : ℂ) * ((0 : ℝ) : ℂ)) =
        (k.1 : ℂ) * (2 * π * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  have h4 : ek k (0, 2 * π) = 1 := by
    unfold ek
    have : Complex.I * ((k.1 : ℂ) * ((0 : ℝ) : ℂ) + (k.2 : ℂ) * ((2 * π : ℝ) : ℂ)) =
        (k.2 : ℂ) * (2 * π * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  rw [h1, h2, h3, h4, mul_one]
  exact ⟨rfl, rfl⟩

lemma Periodic2.mul {f g : ℝ × ℝ → ℂ} (hf : Periodic2 f) (hg : Periodic2 g) :
    Periodic2 (fun z => f z * g z) := fun x y =>
  ⟨by simp only [(hf x y).1, (hg x y).1], by simp only [(hf x y).2, (hg x y).2]⟩

lemma Periodic2.ofReal {f : ℝ × ℝ → ℝ} (hf : Periodic2 f) :
    Periodic2 (fun z => (f z : ℂ)) := fun x y =>
  ⟨by simp only [(hf x y).1], by simp only [(hf x y).2]⟩

lemma Periodic2.comp {E F : Type*} {f : ℝ × ℝ → E} (hf : Periodic2 f) (φ : E → F) :
    Periodic2 (fun z => φ (f z)) := fun x y =>
  ⟨by simp only [(hf x y).1], by simp only [(hf x y).2]⟩

lemma Periodic2.comp_neg {E : Type*} {f : ℝ × ℝ → E} (hf : Periodic2 f) :
    Periodic2 (fun z => f (-z)) := by
  intro x y
  have h1 := (hf (-(x + 2 * π)) (-y)).1
  have h2 := (hf (-x) (-(y + 2 * π))).2
  rw [show -(x + 2 * π) + 2 * π = -x by ring] at h1
  rw [show -(y + 2 * π) + 2 * π = -y by ring] at h2
  simp only [Prod.neg_mk]
  exact ⟨h1.symm, h2.symm⟩

lemma Periodic2.fst {f : ℝ × ℝ → ℂ} (hf : Periodic2 f) (y : ℝ) :
    Function.Periodic (fun x => f (x, y)) (2 * π) := fun x => (hf x y).1

lemma Periodic2.snd {f : ℝ × ℝ → ℂ} (hf : Periodic2 f) (x : ℝ) :
    Function.Periodic (fun y => f (x, y)) (2 * π) := fun y => (hf x y).2

/-- The Fourier coefficient as an integral over the period square. -/
lemma fourierCoeff_eq {f : ℝ × ℝ → ℂ} (hf : Continuous f) (k : ℤ × ℤ) :
    fourierCoeff f k = ((2 * π) ^ 2 : ℝ)⁻¹ * ∫ z in Q, ek (-k) z * f z := by
  unfold fourierCoeff
  rw [← iterated_eq_setIntegral (h := fun z => ek (-k) z * f z)
    ((continuous_ek _).mul hf)]
  simp_rw [ek_neg_apply]

/-- The Fourier coefficient as an iterated integral with `ek`. -/
lemma fourierCoeff_eq' (f : ℝ × ℝ → ℂ) (k : ℤ × ℤ) :
    fourierCoeff f k = ((2 * π) ^ 2 : ℝ)⁻¹ *
      ∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π), ek (-k) (x, y) * f (x, y) := by
  unfold fourierCoeff
  simp_rw [ek_neg_apply]

/-! ### Linearity -/

lemma fourierCoeff_add {f g : ℝ × ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (k : ℤ × ℤ) :
    fourierCoeff (fun z => f z + g z) k = fourierCoeff f k + fourierCoeff g k := by
  rw [fourierCoeff_eq hf, fourierCoeff_eq hg,
    fourierCoeff_eq (f := fun z => f z + g z) (by fun_prop), ← mul_add]
  congr 1
  simp_rw [mul_add]
  exact integral_add (integrableOn_Q ((continuous_ek _).mul hf))
    (integrableOn_Q ((continuous_ek _).mul hg))

lemma fourierCoeff_const_mul (c : ℂ) (f : ℝ × ℝ → ℂ) (k : ℤ × ℤ) :
    fourierCoeff (fun z => c * f z) k = c * fourierCoeff f k := by
  unfold fourierCoeff
  simp_rw [mul_left_comm _ c, intervalIntegral.integral_const_mul]
  ring

lemma fourierCoeff_neg (f : ℝ × ℝ → ℂ) (k : ℤ × ℤ) :
    fourierCoeff (fun z => -f z) k = -fourierCoeff f k := by
  have := fourierCoeff_const_mul (-1) f k
  simpa using this

lemma fourierCoeff_sub {f g : ℝ × ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (k : ℤ × ℤ) :
    fourierCoeff (fun z => f z - g z) k = fourierCoeff f k - fourierCoeff g k := by
  simp_rw [sub_eq_add_neg]
  rw [fourierCoeff_add hf (g := fun z => -g z) (by fun_prop), fourierCoeff_neg]

/-- The exponentials are orthonormal. -/
lemma fourierCoeff_ek (l k : ℤ × ℤ) : fourierCoeff (ek l) k = if l = k then 1 else 0 := by
  rw [fourierCoeff_eq']
  simp_rw [← ek_add_index]
  split_ifs with h
  · subst h
    simp only [neg_add_cancel, ek_zero_index, intervalIntegral.integral_const, sub_zero]
    have hπ : (2 * π : ℂ) ≠ 0 := by
      exact_mod_cast (show (2 * π : ℝ) ≠ 0 by positivity)
    simp only [Complex.real_smul]
    push_cast
    field_simp
  · have hne : k - l ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    rw [show -k + l = -(k - l) by ring]
    simp_rw [ek_neg_apply]
    rw [integral_exp_neg_pair hne, mul_zero]

/-! ### Translations and reflections -/

lemma integral_shift_period {f : ℝ → ℂ} (hf : Function.Periodic f (2 * π)) (a : ℝ) :
    ∫ x in (0 : ℝ)..(2 * π), f (x + a) = ∫ x in (0 : ℝ)..(2 * π), f x := by
  rw [intervalIntegral.integral_comp_add_right]
  have := hf.intervalIntegral_add_eq a 0
  rw [zero_add] at this
  rw [zero_add, add_comm (2 * π) a, this]

lemma integral_neg_period {f : ℝ → ℂ} (hf : Function.Periodic f (2 * π)) :
    ∫ x in (0 : ℝ)..(2 * π), f (-x) = ∫ x in (0 : ℝ)..(2 * π), f x := by
  rw [intervalIntegral.integral_comp_neg]
  have := hf.intervalIntegral_add_eq (-(2 * π)) 0
  rw [neg_add_cancel, zero_add] at this
  rw [neg_zero, this]

lemma iterated_shift {h : ℝ × ℝ → ℂ} (hp : Periodic2 h) (a : ℝ × ℝ) :
    ∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π), h (x + a.1, y + a.2) =
      ∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π), h (x, y) := by
  have h1 : ∀ x : ℝ, ∫ y in (0 : ℝ)..(2 * π), h (x + a.1, y + a.2) =
      ∫ y in (0 : ℝ)..(2 * π), h (x + a.1, y) := fun x =>
    integral_shift_period (f := fun y => h (x + a.1, y)) (hp.snd _) a.2
  simp_rw [h1]
  exact integral_shift_period (f := fun x => ∫ y in (0 : ℝ)..(2 * π), h (x, y))
    (fun x => by simp only [(hp x _).1]) a.1

lemma iterated_neg {h : ℝ × ℝ → ℂ} (hp : Periodic2 h) :
    ∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π), h (-x, -y) =
      ∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π), h (x, y) := by
  have h1 : ∀ x : ℝ, ∫ y in (0 : ℝ)..(2 * π), h (-x, -y) =
      ∫ y in (0 : ℝ)..(2 * π), h (-x, y) := fun x =>
    integral_neg_period (f := fun y => h (-x, y)) (hp.snd _)
  simp_rw [h1]
  exact integral_neg_period (f := fun x => ∫ y in (0 : ℝ)..(2 * π), h (x, y))
    (fun x => by simp only [(hp x _).1])

lemma setIntegral_shift {h : ℝ × ℝ → ℂ} (hc : Continuous h) (hp : Periodic2 h) (a : ℝ × ℝ) :
    ∫ z in Q, h (z + a) = ∫ z in Q, h z := by
  rw [← iterated_eq_setIntegral hc,
    ← iterated_eq_setIntegral (h := fun z => h (z + a)) (by fun_prop)]
  exact iterated_shift hp a

lemma ek_neg_neg (k : ℤ × ℤ) (z : ℝ × ℝ) : ek (-k) (-z) = ek k z := by
  unfold ek
  congr 1
  push_cast [Prod.fst_neg, Prod.snd_neg]
  ring

lemma ek_swap (k : ℤ × ℤ) (z : ℝ × ℝ) : ek k.swap z.swap = ek k z := by
  unfold ek
  congr 1
  simp only [Prod.fst_swap, Prod.snd_swap]
  ring

/-- Fourier coefficients of the reflected function. -/
lemma fourierCoeff_comp_neg {g : ℝ × ℝ → ℂ} (hg : Periodic2 g) (k : ℤ × ℤ) :
    fourierCoeff (fun z => g (-z)) k = fourierCoeff g (-k) := by
  rw [fourierCoeff_eq', fourierCoeff_eq']
  refine congrArg _ ?_
  rw [← iterated_neg (h := fun z => ek (- -k) z * g z) ((periodic2_ek _).mul hg)]
  refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ => ?_
  have := ek_neg_neg (-k) (x, y)
  simp only [Prod.neg_mk] at this ⊢
  rw [this]

lemma intervalIntegral_conj (f : ℝ → ℂ) (a b : ℝ) :
    ∫ x in a..b, conj (f x) = conj (∫ x in a..b, f x) := by
  simp only [intervalIntegral, integral_conj, map_sub]

/-- Fourier coefficients of the conjugate function. -/
lemma fourierCoeff_conj (f : ℝ × ℝ → ℂ) (k : ℤ × ℤ) :
    fourierCoeff (fun z => conj (f z)) k = conj (fourierCoeff f (-k)) := by
  rw [fourierCoeff_eq', fourierCoeff_eq', map_mul, Complex.conj_ofReal]
  refine congrArg _ ?_
  simp_rw [← intervalIntegral_conj, map_mul, conj_ek, neg_neg]

/-- Fourier coefficients of the real part. -/
lemma fourierCoeff_re {f : ℝ × ℝ → ℂ} (hf : Continuous f) (k : ℤ × ℤ) :
    fourierCoeff (fun z => ((f z).re : ℂ)) k =
      (fourierCoeff f k + conj (fourierCoeff f (-k))) / 2 := by
  have h1 : (fun z => ((f z).re : ℂ)) = fun z => (1 / 2 : ℂ) * (f z + conj (f z)) := by
    funext z
    rw [Complex.re_eq_add_conj]
    ring
  rw [h1, fourierCoeff_const_mul,
    fourierCoeff_add hf (g := fun z => conj (f z)) (Complex.continuous_conj.comp hf),
    fourierCoeff_conj]
  ring

/-- The Fourier coefficients of a real function are conjugate symmetric. -/
lemma fourierCoeff_ofReal_conj (g : ℝ × ℝ → ℝ) (k : ℤ × ℤ) :
    conj (fourierCoeff (fun z => (g z : ℂ)) (-k)) = fourierCoeff (fun z => (g z : ℂ)) k := by
  rw [← fourierCoeff_conj]
  simp only [Complex.conj_ofReal]

/-! ### Integration by parts -/

lemma hasDerivAt_ek_snd (k : ℤ × ℤ) (x y : ℝ) :
    HasDerivAt (fun r : ℝ => ek k (x, r)) (Complex.I * k.2 * ek k (x, y)) y := by
  have hF : HasDerivAt (fun w : ℂ => Complex.exp (Complex.I * (k.1 * x + k.2 * w)))
      (Complex.exp (Complex.I * (k.1 * x + k.2 * (y : ℂ))) * (Complex.I * k.2)) (y : ℂ) := by
    have h1 : HasDerivAt (fun w : ℂ => Complex.I * (k.1 * x + k.2 * w)) (Complex.I * k.2)
        (y : ℂ) := by
      have := (((hasDerivAt_id (y : ℂ)).const_mul (k.2 : ℂ)).const_add
        ((k.1 : ℂ) * x)).const_mul Complex.I
      simpa using this
    exact h1.cexp
  have := hF.comp_ofReal
  unfold ek
  convert this using 1
  ring

/-- Fourier coefficients of the derivative in the second variable. -/
lemma fourierCoeff_deriv_snd {g g' : ℝ × ℝ → ℂ} (hg' : Continuous g')
    (hgp : Periodic2 g) (hd : ∀ x y, HasDerivAt (fun r => g (x, r)) (g' (x, y)) y)
    (k : ℤ × ℤ) : fourierCoeff g' k = Complex.I * k.2 * fourierCoeff g k := by
  rw [fourierCoeff_eq', fourierCoeff_eq', mul_left_comm]
  refine congrArg _ ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hint := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := 2 * π)
    (u := fun y : ℝ => ek (-k) (x, y)) (u' := fun y : ℝ => Complex.I * (-k).2 * ek (-k) (x, y))
    (v := fun y : ℝ => g (x, y)) (v' := fun y : ℝ => g' (x, y))
    (fun y _ => hasDerivAt_ek_snd (-k) x y) (fun y _ => hd x y)
    (Continuous.intervalIntegrable (by have := continuous_ek (-k); fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [hint]
  have hb1 : g (x, 2 * π) = g (x, 0) := by
    have := (hgp x 0).2
    rwa [zero_add] at this
  have hb2 : ek (-k) (x, 2 * π) = ek (-k) (x, 0) := by
    have := (periodic2_ek (-k) x 0).2
    rwa [zero_add] at this
  rw [hb1, hb2, sub_self, zero_sub, ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [Prod.snd_neg]
  push_cast
  ring

lemma fourierCoeff_swap {f : ℝ × ℝ → ℂ} (hf : Continuous f) (k : ℤ × ℤ) :
    fourierCoeff (fun z => f z.swap) k.swap = fourierCoeff f k := by
  rw [fourierCoeff_eq', fourierCoeff_eq']
  refine congrArg _ ?_
  rw [iterated_swap (h := fun z => ek (-k) z * f z) ((continuous_ek _).mul hf)]
  refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ => ?_
  have := ek_swap (-k) (y, x)
  simp only [Prod.swap_prod_mk] at this ⊢
  rw [← this]
  rfl

/-- Fourier coefficients of the derivative in the first variable. -/
lemma fourierCoeff_deriv_fst {g g' : ℝ × ℝ → ℂ} (hg : Continuous g) (hg' : Continuous g')
    (hgp : Periodic2 g) (hd : ∀ x y, HasDerivAt (fun r => g (r, y)) (g' (x, y)) x)
    (k : ℤ × ℤ) : fourierCoeff g' k = Complex.I * k.1 * fourierCoeff g k := by
  rw [← fourierCoeff_swap hg', ← fourierCoeff_swap hg]
  exact fourierCoeff_deriv_snd (g := fun z => g z.swap) (g' := fun z => g' z.swap)
    (by fun_prop) (fun x y => ⟨(hgp y x).2, (hgp y x).1⟩) (fun x y => hd y x) k.swap

/-! ### Termwise integration, kernels and Fourier multipliers -/

lemma hasSum_integral_Q {ι : Type*} [Countable ι] {F : ι → ℝ × ℝ → ℂ} {b : ι → ℝ}
    (hF : ∀ i, Continuous (F i)) (hb : ∀ i, ∀ z ∈ Q, ‖F i z‖ ≤ b i) (hs : Summable b) :
    HasSum (fun i => ∫ z in Q, F i z) (∫ z in Q, ∑' i, F i z) := by
  have hQ : MeasurableSet Q := isCompact_Q.measurableSet
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by simpa using isCompact_Q.measure_lt_top⟩
  refine hasSum_integral_of_dominated_convergence (fun i _ => b i)
    (fun i => (hF i).aestronglyMeasurable) ?_ ?_ ?_ ?_
  · intro i
    exact (ae_restrict_iff' hQ).mpr (Filter.Eventually.of_forall (hb i))
  · exact Filter.Eventually.of_forall fun _ => hs
  · exact integrable_const _
  · refine (ae_restrict_iff' hQ).mpr (Filter.Eventually.of_forall fun z hz => ?_)
    exact (Summable.of_norm_bounded hs (fun i => hb i z hz)).hasSum

/-- The Fourier coefficients of an absolutely convergent trigonometric series. -/
lemma fourierCoeff_tsum {c : ℤ × ℤ → ℂ} (hc : Summable fun k => ‖c k‖) (l : ℤ × ℤ) :
    fourierCoeff (fun x => ∑' k, c k * ek k x) l = c l := by
  have hcont : Continuous (fun x => ∑' k, c k * ek k x) :=
    continuous_tsum (fun k => continuous_const.mul (continuous_ek k)) hc
      (fun k z => by rw [norm_mul, norm_ek, mul_one])
  rw [fourierCoeff_eq hcont]
  have h1 := hasSum_integral_Q (F := fun k z => ek (-l) z * (c k * ek k z))
    (b := fun k => ‖c k‖)
    (fun k => (continuous_ek _).mul (continuous_const.mul (continuous_ek k)))
    (fun k z _ => by rw [norm_mul, norm_mul, norm_ek, norm_ek, mul_one, one_mul]) hc
  simp_rw [tsum_mul_left] at h1
  have hπ : (((2 * π) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have h3 : ∀ k, ∫ z in Q, ek (-l) z * (c k * ek k z) =
      if k = l then c l * ((2 * π) ^ 2 : ℝ) else 0 := by
    intro k
    have h4 := fourierCoeff_ek k l
    rw [fourierCoeff_eq (continuous_ek k)] at h4
    simp_rw [mul_left_comm _ (c k)]
    rw [integral_const_mul]
    have h5 : ∫ z in Q, ek (-l) z * ek k z =
        ((2 * π) ^ 2 : ℝ) * (if k = l then (1 : ℂ) else 0) := by
      rw [← h4, ← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hπ, one_mul]
    rw [h5]
    split_ifs with h
    · subst h; ring
    · ring
  simp_rw [h3] at h1
  rw [h1.unique (hasSum_ite_eq l _), ← mul_assoc, mul_comm _ (c l), mul_assoc,
    Complex.ofReal_inv, inv_mul_cancel₀ hπ, mul_one]

/-- The kernel with Fourier coefficients `a`. -/
def ker (a : ℤ × ℤ → ℂ) (z : ℝ × ℝ) : ℂ := ∑' k, a k * ek (-k) z

lemma continuous_ker {a : ℤ × ℤ → ℂ} (ha : Summable fun k => ‖a k‖) : Continuous (ker a) :=
  continuous_tsum (fun k => continuous_const.mul (continuous_ek _)) ha
    (fun k z => by rw [norm_mul, norm_ek, mul_one])

/-- The Fourier multiplier operator with (summable) multiplier `a`, written as a
convolution with the kernel `ker a`. -/
def conv (a : ℤ × ℤ → ℂ) (g : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ :=
  ((2 * π) ^ 2 : ℝ)⁻¹ * ∫ z in Q, ker a z * g (x + z)

lemma hasSum_conv {a : ℤ × ℤ → ℂ} (ha : Summable fun k => ‖a k‖) {g : ℝ × ℝ → ℂ}
    (hg : Continuous g) (hgp : Periodic2 g) (x : ℝ × ℝ) :
    HasSum (fun k => a k * fourierCoeff g k * ek k x) (conv a g x) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ z ∈ Q, ‖g (x + z)‖ ≤ M :=
    isCompact_Q.exists_bound_of_continuousOn (f := fun z => g (x + z))
      (by fun_prop : Continuous fun z => g (x + z)).continuousOn
  have h1 := hasSum_integral_Q (F := fun k z => a k * ek (-k) z * g (x + z))
    (b := fun k => ‖a k‖ * M)
    (fun k => by have := continuous_ek (-k); fun_prop)
    (fun k z hz => by
      rw [norm_mul, norm_mul, norm_ek, mul_one]
      exact mul_le_mul_of_nonneg_left (hM z hz) (norm_nonneg _))
    (ha.mul_right M)
  have h2 : ∀ z, ∑' k, a k * ek (-k) z * g (x + z) = ker a z * g (x + z) := fun z => by
    rw [ker, tsum_mul_right]
  simp_rw [h2] at h1
  have hπ : (((2 * π) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have h3 : ∀ k, ∫ z in Q, a k * ek (-k) z * g (x + z) =
      ((2 * π) ^ 2 : ℝ) * (a k * fourierCoeff g k * ek k x) := by
    intro k
    have h4 := setIntegral_shift (h := fun z => ek (-k) z * g z)
      ((continuous_ek _).mul hg) ((periodic2_ek _).mul hgp) x
    have h5 : ∀ z, a k * ek (-k) z * g (x + z) =
        (a k * ek k x) * (ek (-k) (z + x) * g (z + x)) := by
      intro z
      rw [ek_add, add_comm z x]
      have := ek_mul_ek_neg k x
      linear_combination (a k * ek (-k) z * g (x + z)) * (-this)
    simp_rw [h5]
    rw [integral_const_mul, h4, fourierCoeff_eq hg, Complex.ofReal_inv]
    field_simp
  simp_rw [h3] at h1
  have h6 := h1.mul_left ((((2 * π) ^ 2 : ℝ)⁻¹ : ℝ) : ℂ)
  have h7 : ∀ k, ((((2 * π) ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) *
      (((2 * π) ^ 2 : ℝ) * (a k * fourierCoeff g k * ek k x)) =
      a k * fourierCoeff g k * ek k x := by
    intro k
    rw [← mul_assoc, Complex.ofReal_inv, inv_mul_cancel₀ hπ, one_mul]
  simp_rw [h7] at h6
  exact h6

lemma summable_norm_conv_coeff {a : ℤ × ℤ → ℂ} (ha : Summable fun k => ‖a k‖)
    {g : ℝ × ℝ → ℂ} (hg : Continuous g) (hgp : Periodic2 g) :
    Summable fun k => ‖a k * fourierCoeff g k‖ := by
  have := (hasSum_conv ha hg hgp 0).summable
  simp only [ek_zero, mul_one] at this
  exact this.norm

lemma conv_eq_tsum {a : ℤ × ℤ → ℂ} (ha : Summable fun k => ‖a k‖) {g : ℝ × ℝ → ℂ}
    (hg : Continuous g) (hgp : Periodic2 g) :
    conv a g = fun x => ∑' k, a k * fourierCoeff g k * ek k x :=
  funext fun x => (hasSum_conv ha hg hgp x).tsum_eq.symm

lemma continuous_conv {a : ℤ × ℤ → ℂ} (ha : Summable fun k => ‖a k‖) {g : ℝ × ℝ → ℂ}
    (hg : Continuous g) (hgp : Periodic2 g) : Continuous (conv a g) := by
  rw [conv_eq_tsum ha hg hgp]
  exact continuous_tsum (fun k => continuous_const.mul (continuous_ek k))
    (summable_norm_conv_coeff ha hg hgp) (fun k z => by rw [norm_mul, norm_ek, mul_one])

lemma periodic2_conv {a : ℤ × ℤ → ℂ} (ha : Summable fun k => ‖a k‖) {g : ℝ × ℝ → ℂ}
    (hg : Continuous g) (hgp : Periodic2 g) : Periodic2 (conv a g) := by
  rw [conv_eq_tsum ha hg hgp]
  intro x y
  exact ⟨by simp only [(periodic2_ek _ x y).1], by simp only [(periodic2_ek _ x y).2]⟩

/-- The operator `conv a` multiplies the Fourier coefficients by `a`. -/
lemma fourierCoeff_conv {a : ℤ × ℤ → ℂ} (ha : Summable fun k => ‖a k‖) {g : ℝ × ℝ → ℂ}
    (hg : Continuous g) (hgp : Periodic2 g) (k : ℤ × ℤ) :
    fourierCoeff (conv a g) k = a k * fourierCoeff g k := by
  rw [conv_eq_tsum ha hg hgp]
  exact fourierCoeff_tsum (summable_norm_conv_coeff ha hg hgp) k

/-- For a conjugate symmetric multiplier and a real function, the real part of `conv a g`
has the same Fourier coefficients. -/
lemma fourierCoeff_re_conv {a : ℤ × ℤ → ℂ} (ha : Summable fun k => ‖a k‖)
    (hsym : ∀ k, conj (a (-k)) = a k) {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (hgp : Periodic2 g) (k : ℤ × ℤ) :
    fourierCoeff (fun x => ((conv a (fun z => (g z : ℂ)) x).re : ℂ)) k =
      a k * fourierCoeff (fun z => (g z : ℂ)) k := by
  have hgc : Continuous fun z => (g z : ℂ) := by fun_prop
  rw [fourierCoeff_re (continuous_conv ha hgc hgp.ofReal), fourierCoeff_conv ha hgc hgp.ofReal,
    fourierCoeff_conv ha hgc hgp.ofReal, map_mul, hsym, fourierCoeff_ofReal_conj]
  ring

end SQG
