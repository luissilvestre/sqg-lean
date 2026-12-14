/-
Helper module for `SQG.series` and `SQG.series_torus` (`sqg.tex` Lemma `l:series`, lines 1533–1577):
- Section 1: 1D trig orthogonality on `[0, 2π]`, Fourier coefficients `fourierCosCoeff`/`fourierSinCoeff`,
  Dirichlet kernel `dirichletKer`, Fourier projection `fourierProj`, `IsTrigPolyX` equivalence,
  symmetry & smoothness bounds for Fourier coefficients (shared by strip, torus, and `Series.lean`).
- Section 2: Symmetries (`PerX 1`, `OddGraph`, half-period shift), `fourierProj` preservation, and
  multilinearity of `multiOpStrip`.
- Section 3: Strip forcing `stripForcing`, polynomial tail `stripPolyTail`, remainder `stripRemTerm`,
  exact Taylor expansion `graphF_strip_taylor_eq`, zero horizontal mean `stripForcing_zero_mean`,
  and `CmLe` bounds with exact `(L^12)^(2 * ((J - 2) / 2))` scaling.
-/
import Sqg.Strip.Wave.StripMultiOp

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal

noncomputable section

namespace SQG.WaveStripForcing

open SQG.WaveTaylor SQG.WaveStripTaylor SQG.WaveStripMultiOp SQG.WaveMode

/-! ### Section 1: Trig orthogonality, `fourierProj`, and Fourier coefficient regularity -/

lemma integral_cos_nat_mul (n : ℕ) :
    ∫ x in (0 : ℝ)..(2 * π), cos ((n : ℝ) * x) = if n = 0 then 2 * π else 0 := by
  split_ifs with hn
  · subst hn; simp
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun t : ℝ => sin ((n : ℝ) * t) / (n : ℝ)) (cos ((n : ℝ) * x)) x := fun x _ => by
      have h1 := (Real.hasDerivAt_sin ((n : ℝ) * x)).scomp x ((hasDerivAt_id x).const_mul (n : ℝ))
      have h2 := h1.div_const (n : ℝ)
      refine h2.congr_deriv ?_
      rw [smul_eq_mul]; field_simp [hn']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have h1 : sin ((n : ℝ) * (2 * π)) = 0 := by
      rw [show (n : ℝ) * (2 * π) = ((2 * n : ℕ) : ℝ) * π by push_cast; ring]
      exact Real.sin_nat_mul_pi (2 * n)
    simp [h1]

lemma integral_sin_nat_mul (n : ℕ) :
    ∫ x in (0 : ℝ)..(2 * π), sin ((n : ℝ) * x) = 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun t : ℝ => -cos ((n : ℝ) * t) / (n : ℝ)) (sin ((n : ℝ) * x)) x := fun x _ => by
      have h1 := (Real.hasDerivAt_cos ((n : ℝ) * x)).scomp x ((hasDerivAt_id x).const_mul (n : ℝ))
      have h2 := (h1.neg).div_const (n : ℝ)
      refine h2.congr_deriv ?_
      rw [smul_eq_mul]; field_simp [hn']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have h1 : cos ((n : ℝ) * (2 * π)) = 1 := by
      simp [Real.cos_nat_mul_two_pi]
    simp [h1]

lemma integral_cos_mul_cos (j k : ℕ) :
    ∫ x in (0 : ℝ)..(2 * π), cos ((j : ℝ) * x) * cos ((k : ℝ) * x) =
      if j = k then (if j = 0 then 2 * π else π) else 0 := by
  set d : ℕ := if j ≤ k then k - j else j - k
  have hprod : ∀ x : ℝ, cos ((j : ℝ) * x) * cos ((k : ℝ) * x) =
      (1 / 2 : ℝ) * cos (((j + k : ℕ) : ℝ) * x) + (1 / 2 : ℝ) * cos ((d : ℝ) * x) := fun x => by
    have h1 : cos ((j : ℝ) * x + (k : ℝ) * x) + cos ((j : ℝ) * x - (k : ℝ) * x) =
        2 * (cos ((j : ℝ) * x) * cos ((k : ℝ) * x)) := by
      rw [Real.cos_add, Real.cos_sub]; ring
    have hsum : ((j + k : ℕ) : ℝ) * x = (j : ℝ) * x + (k : ℝ) * x := by push_cast; ring
    have hdiff : cos ((d : ℝ) * x) = cos ((j : ℝ) * x - (k : ℝ) * x) := by
      dsimp only [d]; split_ifs with hle
      · rw [Nat.cast_sub hle, sub_mul, ← Real.cos_neg]; congr 1; ring
      · push Not at hle; rw [Nat.cast_sub hle.le, sub_mul]
    rw [hsum, hdiff]; linarith
  simp_rw [hprod]
  have hi1 : IntervalIntegrable (fun x => (1 / 2 : ℝ) * cos (((j + k : ℕ) : ℝ) * x)) volume 0 (2 * π) :=
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => (1 / 2 : ℝ) * cos ((d : ℝ) * x)) volume 0 (2 * π) :=
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_nat_mul (j + k), integral_cos_nat_mul d]
  by_cases hjk : j = k
  · subst hjk
    have hd0 : d = 0 := by dsimp only [d]; simp
    rw [hd0]; simp only [↓reduceIte]
    by_cases hj0 : j = 0
    · subst hj0; simp; ring
    · simp [hj0]
  · have hd_ne : d ≠ 0 := by dsimp only [d]; split_ifs <;> omega
    have hjk0 : ¬(j = 0 ∧ k = 0) := by omega
    simp [hjk, hd_ne, hjk0]

lemma integral_sin_mul_sin (j k : ℕ) :
    ∫ x in (0 : ℝ)..(2 * π), sin ((j : ℝ) * x) * sin ((k : ℝ) * x) =
      if j = k ∧ j ≠ 0 then π else 0 := by
  set d : ℕ := if j ≤ k then k - j else j - k
  have hprod : ∀ x : ℝ, sin ((j : ℝ) * x) * sin ((k : ℝ) * x) =
      (1 / 2 : ℝ) * cos ((d : ℝ) * x) - (1 / 2 : ℝ) * cos (((j + k : ℕ) : ℝ) * x) := fun x => by
    have h1 : cos ((j : ℝ) * x - (k : ℝ) * x) - cos ((j : ℝ) * x + (k : ℝ) * x) =
        2 * (sin ((j : ℝ) * x) * sin ((k : ℝ) * x)) := by
      rw [Real.cos_add, Real.cos_sub]; ring
    have hsum : ((j + k : ℕ) : ℝ) * x = (j : ℝ) * x + (k : ℝ) * x := by push_cast; ring
    have hdiff : cos ((d : ℝ) * x) = cos ((j : ℝ) * x - (k : ℝ) * x) := by
      dsimp only [d]; split_ifs with hle
      · rw [Nat.cast_sub hle, sub_mul, ← Real.cos_neg]; congr 1; ring
      · push Not at hle; rw [Nat.cast_sub hle.le, sub_mul]
    rw [hsum, hdiff]; linarith
  simp_rw [hprod]
  have hi1 : IntervalIntegrable (fun x => (1 / 2 : ℝ) * cos ((d : ℝ) * x)) volume 0 (2 * π) :=
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => (1 / 2 : ℝ) * cos (((j + k : ℕ) : ℝ) * x)) volume 0 (2 * π) :=
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_nat_mul d, integral_cos_nat_mul (j + k)]
  by_cases hjk : j = k
  · subst hjk
    have hd0 : d = 0 := by dsimp only [d]; simp
    rw [hd0]; simp only [↓reduceIte]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · simp [hj0]
  · have hd_ne : d ≠ 0 := by dsimp only [d]; split_ifs <;> omega
    have hjk0 : ¬(j = 0 ∧ k = 0) := by omega
    simp [hjk, hd_ne, hjk0]

lemma integral_cos_mul_sin (j k : ℕ) :
    ∫ x in (0 : ℝ)..(2 * π), cos ((j : ℝ) * x) * sin ((k : ℝ) * x) = 0 := by
  set d : ℕ := if j ≤ k then k - j else j - k
  set sgn : ℝ := if j ≤ k then -1 else 1
  have hprod : ∀ x : ℝ, cos ((j : ℝ) * x) * sin ((k : ℝ) * x) =
      (1 / 2 : ℝ) * sin (((j + k : ℕ) : ℝ) * x) - (1 / 2 : ℝ) * sgn * sin ((d : ℝ) * x) := fun x => by
    have h1 : sin ((j : ℝ) * x + (k : ℝ) * x) - sin ((j : ℝ) * x - (k : ℝ) * x) =
        2 * (cos ((j : ℝ) * x) * sin ((k : ℝ) * x)) := by
      rw [Real.sin_add, Real.sin_sub]; ring
    have hsum : ((j + k : ℕ) : ℝ) * x = (j : ℝ) * x + (k : ℝ) * x := by push_cast; ring
    have hdiff : sgn * sin ((d : ℝ) * x) = sin ((j : ℝ) * x - (k : ℝ) * x) := by
      dsimp only [d, sgn]; split_ifs with hle
      · rw [Nat.cast_sub hle, sub_mul, neg_one_mul, ← Real.sin_neg]; congr 1; ring
      · push Not at hle; rw [Nat.cast_sub hle.le, sub_mul, one_mul]
    rw [hsum, mul_assoc, hdiff]; linarith
  simp_rw [hprod]
  have hi1 : IntervalIntegrable (fun x => (1 / 2 : ℝ) * sin (((j + k : ℕ) : ℝ) * x)) volume 0 (2 * π) :=
    (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => (1 / 2 : ℝ) * sgn * sin ((d : ℝ) * x)) volume 0 (2 * π) :=
    (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin_nat_mul (j + k), integral_sin_nat_mul d]
  ring

/-- `k`-th cosine Fourier coefficient of `x ↦ f (x, y)` on `[0, 2π]`. -/
def fourierCosCoeff (k : ℕ) (f : ℝ × ℝ → ℝ) (y : ℝ) : ℝ :=
  (if k = 0 then (2 * π)⁻¹ else π⁻¹) * ∫ x in (0 : ℝ)..(2 * π), f (x, y) * cos ((k : ℝ) * x)

/-- `k`-th sine Fourier coefficient of `x ↦ f (x, y)` on `[0, 2π]`. -/
def fourierSinCoeff (k : ℕ) (f : ℝ × ℝ → ℝ) (y : ℝ) : ℝ :=
  π⁻¹ * ∫ x in (0 : ℝ)..(2 * π), f (x, y) * sin ((k : ℝ) * x)

/-- Dirichlet projection kernel of degree `D`. -/
def dirichletKer (D : ℕ) (θ : ℝ) : ℝ :=
  (2 * π)⁻¹ + ∑ k ∈ Finset.Icc 1 D, π⁻¹ * cos ((k : ℝ) * θ)

/-- Degree-`D` Fourier projection of `f` in the horizontal variable `x`. -/
def fourierProj (D : ℕ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∑ k ∈ Finset.range (D + 1),
    (fourierCosCoeff k f q.2 * cos ((k : ℝ) * q.1) + fourierSinCoeff k f q.2 * sin ((k : ℝ) * q.1))

lemma abs_dirichletKer_le (D : ℕ) (θ : ℝ) :
    |dirichletKer D θ| ≤ ((D : ℝ) + 1) / π := by
  unfold dirichletKer
  calc |(2 * π)⁻¹ + ∑ k ∈ Finset.Icc 1 D, π⁻¹ * cos ((k : ℝ) * θ)|
      ≤ |(2 * π)⁻¹| + |∑ k ∈ Finset.Icc 1 D, π⁻¹ * cos ((k : ℝ) * θ)| := abs_add_le _ _
    _ ≤ (2 * π)⁻¹ + ∑ k ∈ Finset.Icc 1 D, |π⁻¹ * cos ((k : ℝ) * θ)| := by
        rw [abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
        exact add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (2 * π)⁻¹ + ∑ _k ∈ Finset.Icc 1 D, π⁻¹ := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul, abs_of_pos (inv_pos.mpr pi_pos)]
        exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (inv_nonneg.mpr pi_pos.le)).trans (by rw [mul_one])
    _ = (2 * π)⁻¹ + (D : ℝ) * π⁻¹ := by
        simp [Finset.sum_const, Nat.card_Icc]
    _ ≤ π⁻¹ + (D : ℝ) * π⁻¹ := by
        have : (2 * π)⁻¹ ≤ π⁻¹ := inv_anti₀ pi_pos (by linarith [pi_pos])
        linarith
    _ = ((D : ℝ) + 1) / π := by field_simp [pi_pos.ne']; ring

lemma continuous_dirichletKer (D : ℕ) : Continuous (dirichletKer D) := by
  unfold dirichletKer
  refine continuous_const.add ?_
  classical
  have hfin : ∀ s : Finset ℕ, Continuous (fun θ : ℝ => ∑ k ∈ s, π⁻¹ * cos ((k : ℝ) * θ)) := fun s => by
    refine Finset.induction_on s ?_ ?_
    · simpa using continuous_const
    · intro c t hct ih
      have heq : (fun θ : ℝ => ∑ k ∈ insert c t, π⁻¹ * cos ((k : ℝ) * θ)) =
          fun θ => π⁻¹ * cos ((c : ℝ) * θ) + ∑ k ∈ t, π⁻¹ * cos ((k : ℝ) * θ) :=
        funext fun θ => Finset.sum_insert hct
      rw [heq]
      exact (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add ih
  exact hfin (Finset.Icc 1 D)

lemma fourierProj_isTrigPolyX (D : ℕ) (f : ℝ × ℝ → ℝ) : IsTrigPolyX D (fourierProj D f) :=
  ⟨fun k y => fourierCosCoeff k f y, fun k y => fourierSinCoeff k f y, fun _ => rfl⟩

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {a b : ℝ} (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _; simp
  · intro c t hct ih hf
    have hc := hf c (Finset.mem_insert_self c t)
    have ht_int : IntervalIntegrable (fun x => ∑ i ∈ t, f i x) volume a b := by
      have hf' := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      clear hc ih hf hct
      revert hf'
      refine Finset.induction_on t ?_ ?_
      · intro _; simp
      · intro c2 t2 hc2 ih2 hf2
        have heq : (fun x => ∑ i ∈ insert c2 t2, f i x) = fun x => f c2 x + ∑ i ∈ t2, f i x :=
          funext fun x => Finset.sum_insert hc2
        rw [heq]; exact (hf2 c2 (Finset.mem_insert_self _ _)).add (ih2 fun i hi => hf2 i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert c t, f i x) = fun x => f c x + ∑ i ∈ t, f i x :=
      funext fun x => Finset.sum_insert hct
    rw [heq, intervalIntegral.integral_add hc ht_int, Finset.sum_insert hct,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- `fourierProj D f` equals convolution with `dirichletKer D` for any `x`-integrable `f`. -/
lemma fourierProj_eq_integral (D : ℕ) {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hf : IntervalIntegrable (fun t => f (t, q.2)) volume 0 (2 * π)) :
    fourierProj D f q = ∫ t in (0 : ℝ)..(2 * π), f (t, q.2) * dirichletKer D (q.1 - t) := by
  have hker_expand : ∀ t : ℝ, f (t, q.2) * dirichletKer D (q.1 - t) =
      (2 * π)⁻¹ * f (t, q.2) + ∑ k ∈ Finset.Icc 1 D,
        ((π⁻¹ * cos ((k : ℝ) * q.1)) * (f (t, q.2) * cos ((k : ℝ) * t)) +
          (π⁻¹ * sin ((k : ℝ) * q.1)) * (f (t, q.2) * sin ((k : ℝ) * t))) := fun t => by
    unfold dirichletKer
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_sub, Real.cos_sub]; ring
  simp_rw [hker_expand]
  have hmul_cos : ∀ k : ℕ, IntervalIntegrable (fun t => f (t, q.2) * cos ((k : ℝ) * t)) volume 0 (2 * π) := fun k =>
    hf.mul_continuousOn (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  have hmul_sin : ∀ k : ℕ, IntervalIntegrable (fun t => f (t, q.2) * sin ((k : ℝ) * t)) volume 0 (2 * π) := fun k =>
    hf.mul_continuousOn (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have hterm_int : ∀ k ∈ Finset.Icc 1 D, IntervalIntegrable (fun t =>
      (π⁻¹ * cos ((k : ℝ) * q.1)) * (f (t, q.2) * cos ((k : ℝ) * t)) +
        (π⁻¹ * sin ((k : ℝ) * q.1)) * (f (t, q.2) * sin ((k : ℝ) * t))) volume 0 (2 * π) := fun k _ =>
    ((hmul_cos k).const_mul _).add ((hmul_sin k).const_mul _)
  have hsum_int : IntervalIntegrable (fun t => ∑ k ∈ Finset.Icc 1 D,
      ((π⁻¹ * cos ((k : ℝ) * q.1)) * (f (t, q.2) * cos ((k : ℝ) * t)) +
        (π⁻¹ * sin ((k : ℝ) * q.1)) * (f (t, q.2) * sin ((k : ℝ) * t)))) volume 0 (2 * π) := by
    revert hterm_int
    refine Finset.induction_on (Finset.Icc 1 D) ?_ ?_
    · intro _; simp
    · intro c t hct ih ht
      have heq : (fun x => ∑ k ∈ insert c t,
          ((π⁻¹ * cos ((k : ℝ) * q.1)) * (f (x, q.2) * cos ((k : ℝ) * x)) +
            (π⁻¹ * sin ((k : ℝ) * q.1)) * (f (x, q.2) * sin ((k : ℝ) * x)))) =
          fun x => ((π⁻¹ * cos ((c : ℝ) * q.1)) * (f (x, q.2) * cos ((c : ℝ) * x)) +
              (π⁻¹ * sin ((c : ℝ) * q.1)) * (f (x, q.2) * sin ((c : ℝ) * x))) +
            ∑ k ∈ t, ((π⁻¹ * cos ((k : ℝ) * q.1)) * (f (x, q.2) * cos ((k : ℝ) * x)) +
              (π⁻¹ * sin ((k : ℝ) * q.1)) * (f (x, q.2) * sin ((k : ℝ) * x))) :=
        funext fun x => Finset.sum_insert hct
      rw [heq]
      exact (ht c (Finset.mem_insert_self c t)).add (ih fun k hk => ht k (Finset.mem_insert_of_mem hk))
  rw [intervalIntegral.integral_add (hf.const_mul _) hsum_int, intervalIntegral.integral_const_mul,
    intervalIntegral_finset_sum (Finset.Icc 1 D) _ hterm_int]
  -- Split `Finset.range (D + 1)` into `{0} ∪ Finset.Icc 1 D`
  have hrange : Finset.range (D + 1) = insert 0 (Finset.Icc 1 D) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0not : (0 : ℕ) ∉ Finset.Icc 1 D := by simp
  unfold fourierProj
  rw [hrange, Finset.sum_insert h0not]
  congr 1
  · unfold fourierCosCoeff fourierSinCoeff; simp
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    rw [intervalIntegral.integral_add ((hmul_cos k).const_mul _) ((hmul_sin k).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    unfold fourierCosCoeff fourierSinCoeff
    simp only [hk0, ↓reduceIte]; ring

/-- Every `IsTrigPolyX D` function equals its own degree-`D` Fourier projection. -/
lemma IsTrigPolyX_eq_fourierProj {D : ℕ} {f : ℝ × ℝ → ℝ} (hf : IsTrigPolyX D f) (q : ℝ × ℝ) :
    f q = fourierProj D f q := by
  obtain ⟨a, b, hab⟩ := hf
  have hcos : ∀ k ∈ Finset.range (D + 1), fourierCosCoeff k f q.2 = a k q.2 := fun k hk => by
    unfold fourierCosCoeff
    have hfun : (fun x : ℝ => f (x, q.2) * cos ((k : ℝ) * x)) =
        fun x => ∑ j ∈ Finset.range (D + 1),
          (a j q.2 * (cos ((j : ℝ) * x) * cos ((k : ℝ) * x)) +
            b j q.2 * (sin ((j : ℝ) * x) * cos ((k : ℝ) * x))) := funext fun x => by
      rw [hab (x, q.2), Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfun, intervalIntegral_finset_sum]
    · have hsum_eq : ∑ j ∈ Finset.range (D + 1), ∫ x in (0 : ℝ)..(2 * π),
          (a j q.2 * (cos ((j : ℝ) * x) * cos ((k : ℝ) * x)) +
            b j q.2 * (sin ((j : ℝ) * x) * cos ((k : ℝ) * x))) =
          a k q.2 * (if k = 0 then 2 * π else π) := by
        rw [Finset.sum_eq_single k]
        · have hi1 : IntervalIntegrable (fun x => a k q.2 * (cos ((k : ℝ) * x) * cos ((k : ℝ) * x))) volume 0 (2 * π) :=
            (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
              (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
          have hi2 : IntervalIntegrable (fun x => b k q.2 * (sin ((k : ℝ) * x) * cos ((k : ℝ) * x))) volume 0 (2 * π) :=
            (continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
              (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
          rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, integral_cos_mul_cos]
          have hsc : ∫ x in (0 : ℝ)..(2 * π), sin ((k : ℝ) * x) * cos ((k : ℝ) * x) = 0 := by
            simpa only [mul_comm] using integral_cos_mul_sin k k
          rw [hsc, mul_zero, add_zero]; simp
        · intro j _ hjk
          have hi1 : IntervalIntegrable (fun x => a j q.2 * (cos ((j : ℝ) * x) * cos ((k : ℝ) * x))) volume 0 (2 * π) :=
            (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
              (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
          have hi2 : IntervalIntegrable (fun x => b j q.2 * (sin ((j : ℝ) * x) * cos ((k : ℝ) * x))) volume 0 (2 * π) :=
            (continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
              (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
          rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, integral_cos_mul_cos]
          have hsc : ∫ x in (0 : ℝ)..(2 * π), sin ((j : ℝ) * x) * cos ((k : ℝ) * x) = 0 := by
            simpa only [mul_comm] using integral_cos_mul_sin k j
          rw [hsc, ite_eq_right_iff.mpr fun h => absurd h hjk]; ring
        · intro hnot; exact absurd hk hnot
      rw [hsum_eq]
      split_ifs <;> field_simp [pi_pos.ne']
    · intro j _
      exact ((continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).add
        (continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))))).intervalIntegrable _ _
  have hsin : ∀ k ∈ Finset.range (D + 1), k ≠ 0 → fourierSinCoeff k f q.2 = b k q.2 := fun k hk hk0 => by
    unfold fourierSinCoeff
    have hfun : (fun x : ℝ => f (x, q.2) * sin ((k : ℝ) * x)) =
        fun x => ∑ j ∈ Finset.range (D + 1),
          (a j q.2 * (cos ((j : ℝ) * x) * sin ((k : ℝ) * x)) +
            b j q.2 * (sin ((j : ℝ) * x) * sin ((k : ℝ) * x))) := funext fun x => by
      rw [hab (x, q.2), Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfun, intervalIntegral_finset_sum]
    · have hsum_eq : ∑ j ∈ Finset.range (D + 1), ∫ x in (0 : ℝ)..(2 * π),
          (a j q.2 * (cos ((j : ℝ) * x) * sin ((k : ℝ) * x)) +
            b j q.2 * (sin ((j : ℝ) * x) * sin ((k : ℝ) * x))) = b k q.2 * π := by
        rw [Finset.sum_eq_single k]
        · have hi1 : IntervalIntegrable (fun x => a k q.2 * (cos ((k : ℝ) * x) * sin ((k : ℝ) * x))) volume 0 (2 * π) :=
            (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
              (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
          have hi2 : IntervalIntegrable (fun x => b k q.2 * (sin ((k : ℝ) * x) * sin ((k : ℝ) * x))) volume 0 (2 * π) :=
            (continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
              (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
          rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, integral_cos_mul_sin, integral_sin_mul_sin]
          simp [hk0]
        · intro j _ hjk
          have hi1 : IntervalIntegrable (fun x => a j q.2 * (cos ((j : ℝ) * x) * sin ((k : ℝ) * x))) volume 0 (2 * π) :=
            (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
              (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
          have hi2 : IntervalIntegrable (fun x => b j q.2 * (sin ((j : ℝ) * x) * sin ((k : ℝ) * x))) volume 0 (2 * π) :=
            (continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
              (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
          rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, integral_cos_mul_sin, integral_sin_mul_sin]
          have : ¬(j = k ∧ j ≠ 0) := fun h => hjk h.1
          rw [ite_eq_right_iff.mpr fun h => absurd h this]; ring
        · intro hnot; exact absurd hk hnot
      rw [hsum_eq]; field_simp [pi_pos.ne']
    · intro j _
      exact ((continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).add
        (continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))))).intervalIntegrable _ _
  rw [hab q]
  unfold fourierProj
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hcos k hk]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · rw [hsin k hk hk0]

lemma IsTrigPolyX.shift_x {n : ℕ} {f : ℝ × ℝ → ℝ} (hf : IsTrigPolyX n f) (u : ℝ) :
    IsTrigPolyX n (fun q => f (q.1 - u, q.2)) := by
  obtain ⟨a, b, hab⟩ := hf
  refine ⟨fun k y => a k y * cos ((k : ℝ) * u) - b k y * sin ((k : ℝ) * u),
    fun k y => a k y * sin ((k : ℝ) * u) + b k y * cos ((k : ℝ) * u), fun q => ?_⟩
  dsimp only
  rw [hab (q.1 - u, q.2)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_sub, Real.cos_sub, Real.sin_sub]; ring

lemma IsTrigPolyX.eval_y {n : ℕ} {f : ℝ × ℝ → ℝ} (hf : IsTrigPolyX n f) (y' : ℝ) :
    IsTrigPolyX n (fun q => f (q.1, y')) := by
  obtain ⟨a, b, hab⟩ := hf
  exact ⟨fun k _ => a k y', fun k _ => b k y', fun q => hab (q.1, y')⟩

lemma IsTrigPolyX.prod_fin {p : ℕ} {d : Fin p → ℕ} {fs : Fin p → ℝ × ℝ → ℝ}
    (hfs : ∀ i, IsTrigPolyX (d i) (fs i)) :
    IsTrigPolyX (∑ i : Fin p, d i) (fun q => ∏ i : Fin p, fs i q) := by
  classical
  have hfin : ∀ s : Finset (Fin p), IsTrigPolyX (∑ i ∈ s, d i) (fun q => ∏ i ∈ s, fs i q) := fun s => by
    refine Finset.induction_on s ?_ ?_
    · simpa using IsTrigPolyX.const_y (fun _ => (1 : ℝ))
    · intro c t hct ih
      rw [Finset.sum_insert hct]
      have heq : (fun q => ∏ i ∈ insert c t, fs i q) = fun q => fs c q * ∏ i ∈ t, fs i q :=
        funext fun q => Finset.prod_insert hct
      rw [heq]
      exact (hfs c).mul ih
  exact hfin Finset.univ

lemma IsTrigPolyX.continuous_x {n : ℕ} {f : ℝ × ℝ → ℝ} (hf : IsTrigPolyX n f) (y : ℝ) :
    Continuous (fun x => f (x, y)) := by
  obtain ⟨a, b, hab⟩ := hf
  have heq : (fun x => f (x, y)) = fun x =>
      ∑ k ∈ Finset.range (n + 1), (a k y * cos ((k : ℝ) * x) + b k y * sin ((k : ℝ) * x)) :=
    funext fun x => hab (x, y)
  rw [heq]
  classical
  have hfin : ∀ s : Finset ℕ, Continuous (fun x : ℝ =>
      ∑ k ∈ s, (a k y * cos ((k : ℝ) * x) + b k y * sin ((k : ℝ) * x))) := fun s => by
    refine Finset.induction_on s ?_ ?_
    · simpa using continuous_const
    · intro c t hct ih
      have h1 : (fun x : ℝ => ∑ k ∈ insert c t, (a k y * cos ((k : ℝ) * x) + b k y * sin ((k : ℝ) * x))) =
          fun x => (a c y * cos ((c : ℝ) * x) + b c y * sin ((c : ℝ) * x)) +
            ∑ k ∈ t, (a k y * cos ((k : ℝ) * x) + b k y * sin ((k : ℝ) * x)) :=
        funext fun x => Finset.sum_insert hct
      rw [h1]
      exact ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).add ih
  exact hfin (Finset.range (n + 1))

lemma IsTrigPolyX.perX_one {n : ℕ} {f : ℝ × ℝ → ℝ} (hf : IsTrigPolyX n f) : PerX 1 f := by
  obtain ⟨a, b, hab⟩ := hf
  intro q
  rw [hab (q.1 + 2 * π * 1, q.2), hab q]
  refine Finset.sum_congr rfl fun k _ => ?_
  have harg : (k : ℝ) * (q.1 + 2 * π * 1) = (k : ℝ) * q.1 + (k : ℝ) * (2 * π) := by ring
  rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- Symmetry of Fourier coefficients for `OddGraph` + `PerX 1`:
`fourierCosCoeff k f` is ODD in `y`, `fourierSinCoeff k f` is EVEN in `y`. -/
lemma fourierCoeff_parity_of_oddGraph (k : ℕ) {f : ℝ × ℝ → ℝ}
    (hodd : OddGraph f) (hper : PerX 1 f) (y : ℝ) :
    fourierCosCoeff k f (-y) = -fourierCosCoeff k f y ∧
    fourierSinCoeff k f (-y) = fourierSinCoeff k f y := by
  have hper' : ∀ x y' : ℝ, f (x + 2 * π, y') = f (x, y') := fun x y' => by
    simpa using hper (x, y')
  have hflip : ∀ t : ℝ, f (2 * π - t, -y) = -f (t, y) := fun t => by
    have h1 : f (2 * π - t, -y) = f (-t, -y) := by
      rw [show (2 * π - t : ℝ) = -t + 2 * π by ring, hper' (-t) (-y)]
    rw [h1]
    exact hodd (t, y)
  have hcos_sub : ∀ t : ℝ, cos ((k : ℝ) * (2 * π - t)) = cos ((k : ℝ) * t) := fun t => by
    rw [show (k : ℝ) * (2 * π - t) = -((k : ℝ) * t) + (k : ℝ) * (2 * π) by ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_neg]
  have hsin_sub : ∀ t : ℝ, sin ((k : ℝ) * (2 * π - t)) = -sin ((k : ℝ) * t) := fun t => by
    rw [show (k : ℝ) * (2 * π - t) = -((k : ℝ) * t) + (k : ℝ) * (2 * π) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_neg]
  constructor
  · unfold fourierCosCoeff
    have hch := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ => f (x, -y) * cos ((k : ℝ) * x)) (2 * π) (a := (0 : ℝ)) (b := 2 * π)
    simp only [sub_self, sub_zero] at hch
    rw [← hch]
    have heq : (fun t : ℝ => f (2 * π - t, -y) * cos ((k : ℝ) * (2 * π - t))) =
        fun t => -(f (t, y) * cos ((k : ℝ) * t)) := funext fun t => by
      rw [hflip t, hcos_sub t]; ring
    rw [heq, intervalIntegral.integral_neg]; ring
  · unfold fourierSinCoeff
    have hch := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ => f (x, -y) * sin ((k : ℝ) * x)) (2 * π) (a := (0 : ℝ)) (b := 2 * π)
    simp only [sub_self, sub_zero] at hch
    rw [← hch]
    have heq : (fun t : ℝ => f (2 * π - t, -y) * sin ((k : ℝ) * (2 * π - t))) =
        fun t => f (t, y) * sin ((k : ℝ) * t) := funext fun t => by
      rw [hflip t, hsin_sub t]; ring
    rw [heq]

/-- Half-period shift `f (x + π, y) = (-1)^J * f (x, y)` kills all Fourier modes with `k % 2 ≠ J % 2`. -/
lemma fourierCoeff_eq_zero_of_half_shift {J k : ℕ} {f : ℝ × ℝ → ℝ}
    (hhalf : ∀ q : ℝ × ℝ, f (q.1 + π, q.2) = (-1 : ℝ) ^ J * f q)
    (hkJ : k % 2 ≠ J % 2) {y : ℝ}
    (hint : IntervalIntegrable (fun x => f (x, y)) volume 0 (2 * π)) :
    fourierCosCoeff k f y = 0 ∧ fourierSinCoeff k f y = 0 := by
  have hsign : (-1 : ℝ) ^ J * (-1 : ℝ) ^ k = -1 := by
    rw [← pow_add]
    have hodd : (J + k) % 2 = 1 := by omega
    rw [← Nat.div_add_mod (J + k) 2, hodd, pow_add, pow_mul]
    norm_num
  have hcos_shift : ∀ x : ℝ, cos ((k : ℝ) * (x + π)) = (-1 : ℝ) ^ k * cos ((k : ℝ) * x) := fun x => by
    rw [mul_add, Real.cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring
  have hsin_shift : ∀ x : ℝ, sin ((k : ℝ) * (x + π)) = (-1 : ℝ) ^ k * sin ((k : ℝ) * x) := fun x => by
    rw [mul_add, Real.sin_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring
  have h2pi : (2 * π : ℝ) = π + π := by ring
  have hint1 : IntervalIntegrable (fun x => f (x, y)) volume 0 π :=
    hint.mono_set (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨pi_pos.le, by linarith [pi_pos]⟩)))
  have hint2 : IntervalIntegrable (fun x => f (x, y)) volume π (2 * π) :=
    hint.mono_set (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨pi_pos.le, by linarith [pi_pos]⟩)))
  constructor
  · unfold fourierCosCoeff
    have hi1 : IntervalIntegrable (fun x => f (x, y) * cos ((k : ℝ) * x)) volume 0 π :=
      hint1.mul_continuousOn (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
    have hi2 : IntervalIntegrable (fun x => f (x, y) * cos ((k : ℝ) * x)) volume π (2 * π) :=
      hint2.mul_continuousOn (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hch := intervalIntegral.integral_comp_add_right
      (fun x : ℝ => f (x, y) * cos ((k : ℝ) * x)) π (a := (0 : ℝ)) (b := π)
    simp only [zero_add] at hch
    rw [← h2pi] at hch
    rw [← hch]
    have heq : (fun x : ℝ => f (x + π, y) * cos ((k : ℝ) * (x + π))) =
        fun x => -(f (x, y) * cos ((k : ℝ) * x)) := funext fun x => by
      rw [hhalf (x, y), hcos_shift x]
      calc (-1 : ℝ) ^ J * f (x, y) * ((-1 : ℝ) ^ k * cos ((k : ℝ) * x))
          = ((-1 : ℝ) ^ J * (-1 : ℝ) ^ k) * (f (x, y) * cos ((k : ℝ) * x)) := by ring
        _ = -(f (x, y) * cos ((k : ℝ) * x)) := by rw [hsign]; ring
    rw [heq, intervalIntegral.integral_neg, add_neg_cancel, mul_zero]
  · unfold fourierSinCoeff
    have hi1 : IntervalIntegrable (fun x => f (x, y) * sin ((k : ℝ) * x)) volume 0 π :=
      hint1.mul_continuousOn (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
    have hi2 : IntervalIntegrable (fun x => f (x, y) * sin ((k : ℝ) * x)) volume π (2 * π) :=
      hint2.mul_continuousOn (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hch := intervalIntegral.integral_comp_add_right
      (fun x : ℝ => f (x, y) * sin ((k : ℝ) * x)) π (a := (0 : ℝ)) (b := π)
    simp only [zero_add] at hch
    rw [← h2pi] at hch
    rw [← hch]
    have heq : (fun x : ℝ => f (x + π, y) * sin ((k : ℝ) * (x + π))) =
        fun x => -(f (x, y) * sin ((k : ℝ) * x)) := funext fun x => by
      rw [hhalf (x, y), hsin_shift x]
      calc (-1 : ℝ) ^ J * f (x, y) * ((-1 : ℝ) ^ k * sin ((k : ℝ) * x))
          = ((-1 : ℝ) ^ J * (-1 : ℝ) ^ k) * (f (x, y) * sin ((k : ℝ) * x)) := by ring
        _ = -(f (x, y) * sin ((k : ℝ) * x)) := by rw [hsign]; ring
    rw [heq, intervalIntegral.integral_neg, add_neg_cancel, mul_zero]

/-- If `f` has zero horizontal mean, half-period parity `(-1)^J`, and equals `fourierProj J f`,
then `f` expands into `modeFun k` over `1 ≤ k ≤ J` with `k % 2 = J % 2`. -/
lemma fourierProj_eq_sum_modeFun {J : ℕ} {f : ℝ × ℝ → ℝ}
    (hhalf : ∀ q : ℝ × ℝ, f (q.1 + π, q.2) = (-1 : ℝ) ^ J * f q)
    {y : ℝ}
    (hint : IntervalIntegrable (fun x => f (x, y)) volume 0 (2 * π))
    (hmean : ∫ x in (0 : ℝ)..(2 * π), f (x, y) = 0) (x : ℝ) :
    fourierProj J f (x, y) =
      ∑ k ∈ (Finset.Icc 1 J).filter (fun k => k % 2 = J % 2),
        modeFun k (fun y' => -fourierCosCoeff k f y') (fun y' => fourierSinCoeff k f y') (x, y) := by
  unfold fourierProj
  have hrange : Finset.range (J + 1) = insert 0 (Finset.Icc 1 J) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 J)]
  have h0 : fourierCosCoeff 0 f y * cos (((0 : ℕ) : ℝ) * x) +
      fourierSinCoeff 0 f y * sin (((0 : ℕ) : ℝ) * x) = 0 := by
    unfold fourierCosCoeff fourierSinCoeff
    simp [hmean]
  rw [h0, zero_add]
  symm
  rw [← Finset.sum_subset (Finset.filter_subset (fun k : ℕ => k % 2 = J % 2) (Finset.Icc 1 J))]
  · refine Finset.sum_congr rfl fun k _ => ?_
    unfold modeFun; simp only; ring
  · intro k hk hnot
    have hpar : k % 2 ≠ J % 2 := fun heq => hnot (Finset.mem_filter.mpr ⟨hk, heq⟩)
    obtain ⟨hc0, hs0⟩ := fourierCoeff_eq_zero_of_half_shift hhalf hpar hint
    rw [hc0, hs0]; ring

/-- 1D `C^m` smoothness and derivative bound for a slice `y ↦ g (0, y)` of a 2D `C^m` function on `univ ×ˢ Icc a b`. -/
private lemma contDiffOn_slice_zero_strip {a b : ℝ} (hab : a < b) {m : ℕ} {g : ℝ × ℝ → ℝ} {M : ℝ}
    (hg : ContDiffOn ℝ m g (univ ×ˢ Icc a b))
    (hgb : ∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a b,
      ‖iteratedFDerivWithin ℝ k g (univ ×ˢ Icc a b) q‖ ≤ M) :
    ContDiffOn ℝ m (fun y : ℝ => g (0, y)) (Icc a b) ∧
    ∀ k ≤ m, ∀ y ∈ Icc a b, |iteratedDerivWithin k (fun t => g (0, t)) (Icc a b) y| ≤ M := by
  set S : Set (ℝ × ℝ) := univ ×ˢ Icc a b
  have hUS : UniqueDiffOn ℝ S := uniqueDiffOn_strip hab
  have hUI : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  let L : ℝ →L[ℝ] (ℝ × ℝ) := (0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)
  have hL_eq : ∀ y : ℝ, L y = (0, y) := fun y => rfl
  have hL_norm : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    change max ‖(0 : ℝ)‖ ‖v‖ ≤ 1 * ‖v‖
    rw [norm_zero, max_eq_right (norm_nonneg _), one_mul]
  have hmaps : MapsTo L (Icc a b) S := fun y hy => ⟨trivial, hy⟩
  have hcd : ContDiffOn ℝ m (fun y : ℝ => g (0, y)) (Icc a b) :=
    hg.comp L.contDiff.contDiffOn hmaps
  have hiter : ∀ k ≤ m, ∀ y ∈ Icc a b,
      iteratedFDerivWithin ℝ k (fun t : ℝ => g (0, t)) (Icc a b) y =
        (iteratedFDerivWithin ℝ k g S (0, y)).compContinuousLinearMap (fun _ => L) := by
    intro k hk
    induction k with
    | zero =>
      intro y _
      ext; simp [iteratedFDerivWithin_zero_apply]
    | succ k ih =>
      intro y hy
      have hk_le : k ≤ m := Nat.le_of_succ_le hk
      let postL : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℝ →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) ℝ :=
        ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => L)
      have hfeq : EqOn (iteratedFDerivWithin ℝ k (fun t => g (0, t)) (Icc a b))
          (fun t => postL (iteratedFDerivWithin ℝ k g S (L t))) (Icc a b) := fun t ht => ih hk_le t ht
      have hdiff_k : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ k g S) S (L y) :=
        (hg.differentiableOn_iteratedFDerivWithin (by exact_mod_cast hk : (k : WithTop ℕ∞) < m) hUS)
          (L y) (hmaps hy)
      have hcomp := postL.hasFDerivAt.comp_hasFDerivWithinAt y
        (hdiff_k.hasFDerivWithinAt.comp y (L.hasFDerivWithinAt (s := Icc a b) (x := y)) hmaps)
      have hfd_eq : fderivWithin ℝ (iteratedFDerivWithin ℝ k (fun t => g (0, t)) (Icc a b)) (Icc a b) y =
          postL.comp ((fderivWithin ℝ (iteratedFDerivWithin ℝ k g S) S (L y)).comp L) := by
        rw [fderivWithin_congr hfeq (hfeq hy)]
        exact hcomp.fderivWithin (hUI y hy)
      ext
      rw [iteratedFDerivWithin_succ_apply_left, hfd_eq]
      simp only [postL, ContinuousLinearMap.comp_apply,
        ContinuousMultilinearMap.compContinuousLinearMapL_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply,
        iteratedFDerivWithin_succ_apply_left, hL_eq]
      congr 1
  refine ⟨hcd, fun k hk y hy => ?_⟩
  rw [← Real.norm_eq_abs, ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, hiter k hk y hy]
  have h1 := (iteratedFDerivWithin ℝ k g S (0, y)).norm_compContinuousLinearMap_le (fun _ => L)
  have hprod : (∏ _ : Fin k, ‖L‖) ≤ 1 := by
    calc ∏ _ : Fin k, ‖L‖ = ‖L‖ ^ k := by simp
      _ ≤ 1 ^ k := pow_le_pow_left₀ (norm_nonneg _) hL_norm k
      _ = 1 := one_pow k
  calc ‖(iteratedFDerivWithin ℝ k g S (0, y)).compContinuousLinearMap (fun _ => L)‖
      ≤ ‖iteratedFDerivWithin ℝ k g S (0, y)‖ * ∏ _ : Fin k, ‖L‖ := h1
    _ ≤ ‖iteratedFDerivWithin ℝ k g S (0, y)‖ * 1 := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ‖iteratedFDerivWithin ℝ k g S (0, y)‖ := mul_one _
    _ ≤ M := hgb k hk (0, y) ⟨trivial, hy⟩

/-- Smoothness and `C^m` bounds for `y ↦ ∫ t in 0..2π, f (t, y) * w t` on a strip `P.E`. -/
lemma contDiffOn_weighted_x_integral {P : Profile} (hlo : 0 < P.lo) (hlt : P.lo < P.hi)
    {m : ℕ} {f : ℝ × ℝ → ℝ} {M : ℝ} (_hM : 0 ≤ M) (hf : CmLe P m f M)
    {w : ℝ → ℝ} {Mw : ℝ} (hMw : 0 ≤ Mw) (hw_cont : Continuous w) (hw_bdd : ∀ t, |w t| ≤ Mw) :
    let g : ℝ → ℝ := fun y => ∫ t in (0 : ℝ)..(2 * π), f (t, y) * w t
    ContDiffOn ℝ m g P.E ∧
    ∀ k ≤ m, ∀ y ∈ P.E, |iteratedDerivWithin k g P.E y| ≤ 2 * π * Mw * M := by
  intro g
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := WaveCosine.profile_E_eq_union hlo
  have hlt_neg : -P.hi < -P.lo := by linarith
  have hf_two := (CmLe_iff_two_strips hlo hlt (m := m)).mp hf
  have h02pi : (0 : ℝ) ≤ 2 * π := by positivity
  set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have hμ_fin : μ univ = ENNReal.ofReal (2 * π) := by
    simp [μ, Real.volume_Ioc, sub_zero]
  have hstrip : ∀ {a b : ℝ}, a < b →
      (ContDiffOn ℝ m f (univ ×ˢ Icc a b) ∧
        ∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a b, ‖iteratedFDerivWithin ℝ k f (univ ×ˢ Icc a b) q‖ ≤ M) →
      ContDiffOn ℝ m g (Icc a b) ∧
      ∀ k ≤ m, ∀ y ∈ Icc a b, |iteratedDerivWithin k g (Icc a b) y| ≤ 2 * π * Mw * M := by
    intro a b hab hfS
    set S : Set (ℝ × ℝ) := univ ×ˢ Icc a b
    have hU : UniqueDiffOn ℝ S := uniqueDiffOn_strip hab
    let G : ℝ → (ℝ × ℝ) → ℝ := fun t q => w t * f (t, q.2)
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hL_norm : ‖L‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      change max ‖(0 : ℝ)‖ ‖v.2‖ ≤ 1 * max ‖v.1‖ ‖v.2‖
      rw [norm_zero, max_eq_right (norm_nonneg _), one_mul]
      exact le_max_right _ _
    have hG_cd_bd : ∀ t : ℝ, ContDiffOn ℝ m (G t) S ∧
        ∀ k ≤ m, ∀ q ∈ S, ‖iteratedFDerivWithin ℝ k (G t) S q‖ ≤ Mw * M := fun t => by
      let φ : ℝ × ℝ → ℝ × ℝ := fun q => L q + (t, 0)
      have hφ_eq : ∀ q : ℝ × ℝ, φ q = (t, q.2) := fun q => by ext <;> simp [φ, L]
      have hφ_maps : MapsTo φ S S := fun q hq => by rw [hφ_eq]; exact ⟨trivial, hq.2⟩
      have hcomp_cd : ContDiffOn ℝ m (fun q : ℝ × ℝ => f (t, q.2)) S := by
        have heq : (fun q : ℝ × ℝ => f (t, q.2)) = f ∘ φ := funext fun q => by simp [hφ_eq]
        rw [heq]; exact hfS.1.comp (L.contDiff.contDiffOn.add contDiffOn_const) hφ_maps
      have hiter : ∀ k ≤ m, ∀ q ∈ S,
          iteratedFDerivWithin ℝ k (fun p : ℝ × ℝ => f (t, p.2)) S q =
            (iteratedFDerivWithin ℝ k f S (t, q.2)).compContinuousLinearMap (fun _ => L) := by
        intro k hk
        induction k with
        | zero => intro q _; ext v; simp [iteratedFDerivWithin_zero_apply]
        | succ k ih =>
          intro q hq
          have hk_le : k ≤ m := Nat.le_of_succ_le hk
          let postL : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℝ →L[ℝ]
              ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℝ :=
            ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => L)
          have hfeq : EqOn (iteratedFDerivWithin ℝ k (fun p => f (t, p.2)) S)
              (fun p => postL (iteratedFDerivWithin ℝ k f S (φ p))) S := fun p hp => by
            dsimp only [postL]
            rw [hφ_eq p, ContinuousMultilinearMap.compContinuousLinearMapL_apply]
            exact ih hk_le p hp
          have hdiff_k : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ k f S) S (φ q) :=
            (hfS.1.differentiableOn_iteratedFDerivWithin (by exact_mod_cast hk : (k : WithTop ℕ∞) < m) hU)
              (φ q) (hφ_maps hq)
          have hφ_der : HasFDerivWithinAt φ L S q :=
            ((L.hasFDerivWithinAt (s := S) (x := q)).add (hasFDerivWithinAt_const (t, 0) q S)).congr_fderiv (by simp)
          have hcomp := postL.hasFDerivAt.comp_hasFDerivWithinAt q
            (hdiff_k.hasFDerivWithinAt.comp q hφ_der hφ_maps)
          have hfd_eq : fderivWithin ℝ (iteratedFDerivWithin ℝ k (fun p => f (t, p.2)) S) S q =
              postL.comp ((fderivWithin ℝ (iteratedFDerivWithin ℝ k f S) S (φ q)).comp L) := by
            rw [fderivWithin_congr hfeq (hfeq hq)]
            exact hcomp.fderivWithin (hU q hq)
          ext v
          rw [iteratedFDerivWithin_succ_apply_left, hfd_eq]
          simp only [postL, ContinuousLinearMap.comp_apply,
            ContinuousMultilinearMap.compContinuousLinearMapL_apply,
            ContinuousMultilinearMap.compContinuousLinearMap_apply,
            iteratedFDerivWithin_succ_apply_left, hφ_eq]
          congr 1
      refine ⟨contDiffOn_const.mul hcomp_cd, fun k hk q hq => ?_⟩
      change ‖iteratedFDerivWithin ℝ k (w t • fun p => f (t, p.2)) S q‖ ≤ Mw * M
      rw [iteratedFDerivWithin_const_smul_apply ((hcomp_cd q hq).of_le (by exact_mod_cast hk)) hU hq,
        norm_smul, Real.norm_eq_abs, hiter k hk q hq]
      have h1 := (iteratedFDerivWithin ℝ k f S (t, q.2)).norm_compContinuousLinearMap_le (fun _ => L)
      have hprod : (∏ _ : Fin k, ‖L‖) ≤ 1 := by
        calc ∏ _ : Fin k, ‖L‖ = ‖L‖ ^ k := by simp
          _ ≤ 1 ^ k := pow_le_pow_left₀ (norm_nonneg _) hL_norm k
          _ = 1 := one_pow k
      have hnorm : ‖(iteratedFDerivWithin ℝ k f S (t, q.2)).compContinuousLinearMap (fun _ => L)‖ ≤ M :=
        h1.trans ((mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans (by rw [mul_one]; exact hfS.2 k hk (t, q.2) ⟨trivial, hq.2⟩))
      exact mul_le_mul (hw_bdd t) hnorm (norm_nonneg _) hMw
    have hG_meas0 : ∀ q ∈ S, AEStronglyMeasurable (fun t : ℝ => G t q) μ := fun q hq => by
      have hcont : Continuous (fun t : ℝ => G t q) := by
        have hfc : Continuous (fun t : ℝ => f (t, q.2)) :=
          hfS.1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun t => ⟨trivial, hq.2⟩
        exact hw_cont.mul hfc
      exact hcont.aestronglyMeasurable
    have hB_int : Integrable (fun _ : ℝ => Mw * M) μ :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
    obtain ⟨hint_cd, hint_bd⟩ := contDiffOn_integral_of_dominated hab m G (fun _ => Mw * M)
      (Eventually.of_forall fun t => (hG_cd_bd t).1)
      (fun k hk q hq => aesm_iteratedFDerivWithin_strip hab k G
        (Eventually.of_forall fun t => (hG_cd_bd t).1.of_le (by exact_mod_cast hk)) hG_meas0 q hq)
      (fun k hk => Eventually.of_forall fun t => (hG_cd_bd t).2 k hk)
      hB_int
    have hInt_val : ∫ _ : ℝ, (Mw * M) ∂μ = 2 * π * Mw * M := by
      rw [MeasureTheory.integral_const, smul_eq_mul]
      simp only [Measure.real, hμ_fin, ENNReal.toReal_ofReal h02pi]; ring
    have hg_eq : ∀ y : ℝ, g y = ∫ t : ℝ, G t (0, y) ∂μ := fun y => by
      simp only [g, G, intervalIntegral.integral_of_le h02pi, μ]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => by ring)
    obtain ⟨hsl_cd, hsl_bd⟩ := contDiffOn_slice_zero_strip hab hint_cd fun k hk q hq => by
      have h1 := (hint_bd k hk q hq).2
      rwa [hInt_val] at h1
    refine ⟨hsl_cd.congr fun y _ => hg_eq y, fun k hk y hy => ?_⟩
    rw [iteratedDerivWithin_congr (fun t _ => hg_eq t) hy]
    exact hsl_bd k hk y hy
  obtain ⟨hpos_cd, hpos_bd⟩ := hstrip hlt hf_two.1
  obtain ⟨hneg_cd, hneg_bd⟩ := hstrip hlt_neg hf_two.2
  have hdisj_pos : ∀ y ∈ Icc P.lo P.hi, Icc P.lo P.hi ∈ 𝓝[P.E] y := fun y hy => by
    rw [mem_nhdsWithin]
    refine ⟨Ioi 0, isOpen_Ioi, lt_of_lt_of_le hlo hy.1, fun z hz => ?_⟩
    have hz0 : 0 < z := hz.1
    have hzE : z ∈ Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := by rw [← hE_eq]; exact hz.2
    rcases hzE with h1 | h2
    · exact absurd hz0 (by linarith [h1.2])
    · exact h2
  have hdisj_neg : ∀ y ∈ Icc (-P.hi) (-P.lo), Icc (-P.hi) (-P.lo) ∈ 𝓝[P.E] y := fun y hy => by
    rw [mem_nhdsWithin]
    refine ⟨Iio 0, isOpen_Iio, lt_of_le_of_lt hy.2 (by linarith : -P.lo < 0), fun z hz => ?_⟩
    have hz0 : z < 0 := hz.1
    have hzE : z ∈ Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := by rw [← hE_eq]; exact hz.2
    rcases hzE with h1 | h2
    · exact h1
    · exact absurd hz0 (by linarith [h2.1])
  refine ⟨fun y hy => ?_, fun k hk y hy => ?_⟩
  · rw [hE_eq] at hy
    rcases hy with h1 | h2
    · exact (hneg_cd y h1).mono_of_mem_nhdsWithin (hdisj_neg y h1)
    · exact (hpos_cd y h2).mono_of_mem_nhdsWithin (hdisj_pos y h2)
  · rw [hE_eq] at hy
    rcases hy with h1 | h2
    · have hnhds : 𝓝[Icc (-P.hi) (-P.lo)] y = 𝓝[P.E] y := by
        apply le_antisymm
        · exact nhdsWithin_mono y (by rw [hE_eq]; exact subset_union_left)
        · exact nhdsWithin_le_iff.mpr (hdisj_neg y h1)
      have heq_d : iteratedDerivWithin k g P.E y = iteratedDerivWithin k g (Icc (-P.hi) (-P.lo)) y := by
        have h := iteratedFDerivWithin_congr_set (𝕜 := ℝ) (f := g) (n := k) (x := y) (s := P.E) (t := Icc (-P.hi) (-P.lo))
        have hmem : (P.E : Set ℝ) =ᶠ[𝓝 y] Icc (-P.hi) (-P.lo) := by
          filter_upwards [Iio_mem_nhds (lt_of_le_of_lt h1.2 (by linarith : -P.lo < 0))] with z hz
          have hz0 : z < 0 := hz
          change z ∈ P.E ↔ z ∈ Icc (-P.hi) (-P.lo)
          rw [hE_eq]
          refine ⟨fun h => h.elim id (fun h2 => absurd hz0 (by linarith [h2.1])), Or.inl⟩
        simpa [iteratedDerivWithin] using congrArg (fun M => M (fun _ => 1)) (h hmem)
      rw [heq_d]; exact hneg_bd k hk y h1
    · have heq_d : iteratedDerivWithin k g P.E y = iteratedDerivWithin k g (Icc P.lo P.hi) y := by
        have h := iteratedFDerivWithin_congr_set (𝕜 := ℝ) (f := g) (n := k) (x := y) (s := P.E) (t := Icc P.lo P.hi)
        have hmem : (P.E : Set ℝ) =ᶠ[𝓝 y] Icc P.lo P.hi := by
          filter_upwards [Ioi_mem_nhds (lt_of_lt_of_le hlo h2.1)] with z hz
          have hz0 : 0 < z := hz
          change z ∈ P.E ↔ z ∈ Icc P.lo P.hi
          rw [hE_eq]
          refine ⟨fun h => h.elim (fun h1 => absurd hz0 (by linarith [h1.2])) id, Or.inr⟩
        simpa [iteratedDerivWithin] using congrArg (fun M => M (fun _ => 1)) (h hmem)
      rw [heq_d]; exact hpos_bd k hk y h2

/-- `C^m` smoothness and derivative bounds for `fourierCosCoeff k f` and `fourierSinCoeff k f` on `P.E`. -/
lemma contDiffOn_fourierCoeff {P : Profile} (hlo : 0 < P.lo) (hlt : P.lo < P.hi)
    (k : ℕ) {m : ℕ} {f : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : CmLe P m f M) :
    ContDiffOn ℝ m (fourierCosCoeff k f) P.E ∧
    ContDiffOn ℝ m (fourierSinCoeff k f) P.E ∧
    ∀ i ≤ m, ∀ y ∈ P.E,
      |iteratedDerivWithin i (fourierCosCoeff k f) P.E y| ≤ 2 * M ∧
      |iteratedDerivWithin i (fourierSinCoeff k f) P.E y| ≤ 2 * M := by
  have hcos := contDiffOn_weighted_x_integral hlo hlt hM hf
    (w := fun t => cos ((k : ℝ) * t)) (Mw := 1) zero_le_one
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)) (fun t => Real.abs_cos_le_one _)
  have hsin := contDiffOn_weighted_x_integral hlo hlt hM hf
    (w := fun t => sin ((k : ℝ) * t)) (Mw := 1) zero_le_one
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)) (fun t => Real.abs_sin_le_one _)
  set c : ℝ := if k = 0 then (2 * π)⁻¹ else π⁻¹
  have hc_nn : 0 ≤ c := by dsimp only [c]; split_ifs <;> positivity
  have hc_le : c ≤ π⁻¹ := by
    dsimp only [c]; split_ifs
    · exact inv_anti₀ pi_pos (by linarith [pi_pos])
    · exact le_rfl
  have hU : UniqueDiffOn ℝ P.E := WaveZ1.uniqueDiffOn_profile_E hlo hlt
  refine ⟨contDiffOn_const.mul hcos.1, contDiffOn_const.mul hsin.1, fun i hi y hy => ?_⟩
  constructor
  · have heq : fourierCosCoeff k f = c • fun y' => ∫ t in (0 : ℝ)..(2 * π), f (t, y') * cos ((k : ℝ) * t) := rfl
    have hsmul : iteratedDerivWithin i (fourierCosCoeff k f) P.E y =
        c * iteratedDerivWithin i (fun y' => ∫ t in (0 : ℝ)..(2 * π), f (t, y') * cos ((k : ℝ) * t)) P.E y := by
      simp only [iteratedDerivWithin, heq,
        iteratedFDerivWithin_const_smul_apply ((hcos.1 y hy).of_le (by exact_mod_cast hi)) hU hy,
        smul_apply, smul_eq_mul]
    rw [hsmul, abs_mul, abs_of_nonneg hc_nn]
    calc c * |iteratedDerivWithin i (fun y' => ∫ t in (0 : ℝ)..(2 * π), f (t, y') * cos ((k : ℝ) * t)) P.E y|
        ≤ π⁻¹ * (2 * π * 1 * M) := mul_le_mul hc_le (hcos.2 i hi y hy) (abs_nonneg _) (inv_nonneg.mpr pi_pos.le)
      _ = 2 * M := by field_simp [pi_pos.ne']
  · have heq : fourierSinCoeff k f = π⁻¹ • fun y' => ∫ t in (0 : ℝ)..(2 * π), f (t, y') * sin ((k : ℝ) * t) := rfl
    have hsmul : iteratedDerivWithin i (fourierSinCoeff k f) P.E y =
        π⁻¹ * iteratedDerivWithin i (fun y' => ∫ t in (0 : ℝ)..(2 * π), f (t, y') * sin ((k : ℝ) * t)) P.E y := by
      simp only [iteratedDerivWithin, heq,
        iteratedFDerivWithin_const_smul_apply ((hsin.1 y hy).of_le (by exact_mod_cast hi)) hU hy,
        smul_apply, smul_eq_mul]
    rw [hsmul, abs_mul, abs_of_pos (inv_pos.mpr pi_pos)]
    calc π⁻¹ * |iteratedDerivWithin i (fun y' => ∫ t in (0 : ℝ)..(2 * π), f (t, y') * sin ((k : ℝ) * t)) P.E y|
        ≤ π⁻¹ * (2 * π * 1 * M) := mul_le_mul_of_nonneg_left (hsin.2 i hi y hy) (inv_nonneg.mpr pi_pos.le)
      _ = 2 * M := by field_simp [pi_pos.ne']

/-! ### Section 2: Symmetries, `fourierProj` preservation, and multilinearity of `multiOpStrip` -/

/-- `P.p (-y) = -P.p y` whenever `P.φ` is even (both strip and torus). -/
lemma profile_p_neg {P : Profile} (hφ_even : ∀ y, P.φ (-y) = P.φ y) (y : ℝ) :
    P.p (-y) = -P.p y := by
  unfold Profile.p
  rw [Real.sign_neg, hφ_even]; ring

/-- `P.E` is symmetric under negation. -/
lemma mem_profile_E_neg_iff {P : Profile} {y : ℝ} : -y ∈ P.E ↔ y ∈ P.E := by
  simp [Profile.E, abs_neg]

/-- `P.E` is measurable when `0 < P.lo`. -/
lemma measurableSet_E {P : Profile} (hlo : 0 < P.lo) : MeasurableSet P.E := by
  rw [WaveCosine.profile_E_eq_union hlo]
  exact measurableSet_Icc.union measurableSet_Icc

/-- Lipschitz bound on `univ ×ˢ P.E` from `CmLe P 1 f Mf`. -/
lemma abs_sub_le_of_CmLe_one {P : Profile} (hP : P.IsStrip) {lam : ℝ} (hlam : 0 < lam)
    {f : ℝ × ℝ → ℝ} {Mf : ℝ} (hMf : 0 ≤ Mf) (hf : CmLe P 1 f Mf)
    {x y x' y' : ℝ} (hy : y ∈ P.E) (hy' : y' ∈ P.E) :
    |f (x, y) - f (x', y')| ≤ ((lam + 1) * Mf + 2 * Mf / P.lo) * √(((x - x') / lam) ^ 2 + (y - y') ^ 2) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := WaveCosine.profile_E_eq_union hlo
  set r : ℝ := √(((x - x') / lam) ^ 2 + (y - y') ^ 2)
  have hu_le : |(x - x') / lam| ≤ r := by
    calc |(x - x') / lam| = √(((x - x') / lam) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ r := Real.sqrt_le_sqrt (by linarith [sq_nonneg (y - y')])
  have hv_le : |y - y'| ≤ r := by
    calc |y - y'| = √((y - y') ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ r := Real.sqrt_le_sqrt (by linarith [sq_nonneg ((x - x') / lam)])
  have hx_le : |x - x'| ≤ lam * r := by
    rw [abs_div, abs_of_pos hlam, div_le_iff₀ hlam] at hu_le; linarith
  have htwo := (CmLe_iff_two_strips hlo hlt (m := 1)).mp hf
  have hsame : ∀ {a b : ℝ}, a < b →
      (ContDiffOn ℝ 1 f (univ ×ˢ Icc a b) ∧
        ∀ k ≤ 1, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a b, ‖iteratedFDerivWithin ℝ k f (univ ×ˢ Icc a b) q‖ ≤ Mf) →
      y ∈ Icc a b → y' ∈ Icc a b →
      |f (x, y) - f (x', y')| ≤ (lam + 1) * Mf * r := by
    intro a b hab hfS hya hya'
    have hconv : Convex ℝ ((univ : Set ℝ) ×ˢ Icc a b) := convex_univ.prod (convex_Icc a b)
    have hdiff : DifferentiableOn ℝ f (univ ×ˢ Icc a b) := hfS.1.differentiableOn (by simp)
    have hfd_le : ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a b, ‖fderivWithin ℝ f (univ ×ˢ Icc a b) q‖ ≤ Mf := fun q hq => by
      have h1 := hfS.2 1 le_rfl q hq
      have heq : ‖iteratedFDerivWithin ℝ 1 f (univ ×ˢ Icc a b) q‖ = ‖fderivWithin ℝ f (univ ×ˢ Icc a b) q‖ :=
        norm_iteratedFDerivWithin_one (𝕜 := ℝ) (f := f) (s := univ ×ˢ Icc a b) (x := q) (uniqueDiffOn_strip hab q hq)
      rwa [heq] at h1
    have hmv := hconv.norm_image_sub_le_of_norm_fderivWithin_le hdiff hfd_le
      (⟨trivial, hya'⟩ : (x', y') ∈ (univ : Set ℝ) ×ˢ Icc a b)
      (⟨trivial, hya⟩ : (x, y) ∈ (univ : Set ℝ) ×ˢ Icc a b)
    rw [Real.norm_eq_abs] at hmv
    have hdist : ‖((x, y) : ℝ × ℝ) - (x', y')‖ ≤ (lam + 1) * r := by
      change max ‖x - x'‖ ‖y - y'‖ ≤ (lam + 1) * r
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (hx_le.trans (by nlinarith [Real.sqrt_nonneg (((x - x') / lam) ^ 2 + (y - y') ^ 2)]))
        (hv_le.trans (by nlinarith [Real.sqrt_nonneg (((x - x') / lam) ^ 2 + (y - y') ^ 2)]))
    calc |f (x, y) - f (x', y')| ≤ Mf * ‖((x, y) : ℝ × ℝ) - (x', y')‖ := hmv
      _ ≤ Mf * ((lam + 1) * r) := mul_le_mul_of_nonneg_left hdist hMf
      _ = (lam + 1) * Mf * r := by ring
  have hopp : 2 * P.lo ≤ |y - y'| →
      |f (x, y) - f (x', y')| ≤ (2 * Mf / P.lo) * r := fun hsep => by
    have h0 : |f (x, y) - f (x', y')| ≤ 2 * Mf := by
      have h1 := hf.2 0 (Nat.zero_le 1) (x, y) ⟨trivial, hy⟩
      have h2 := hf.2 0 (Nat.zero_le 1) (x', y') ⟨trivial, hy'⟩
      rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1 h2
      calc |f (x, y) - f (x', y')| ≤ |f (x, y)| + |f (x', y')| := abs_sub _ _
        _ ≤ Mf + Mf := add_le_add h1 h2
        _ = 2 * Mf := by ring
    have hr_ge : P.lo ≤ r := by linarith
    calc |f (x, y) - f (x', y')| ≤ 2 * Mf := h0
      _ = (2 * Mf / P.lo) * P.lo := by field_simp [hlo.ne']
      _ ≤ (2 * Mf / P.lo) * r := mul_le_mul_of_nonneg_left hr_ge (by positivity)
  rw [hE_eq] at hy hy'
  rcases hy with hy1 | hy2 <;> rcases hy' with hy'1 | hy'2
  · refine (hsame (by linarith) htwo.2 hy1 hy'1).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have : 0 ≤ 2 * Mf / P.lo := by positivity
    linarith
  · have hsep : 2 * P.lo ≤ |y - y'| := by rw [abs_of_neg (by linarith [hy1.2, hy'2.1])]; linarith [hy1.2, hy'2.1]
    refine (hopp hsep).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have : 0 ≤ (lam + 1) * Mf := by positivity
    linarith
  · have hsep : 2 * P.lo ≤ |y - y'| := by rw [abs_of_pos (by linarith [hy2.1, hy'1.2])]; linarith [hy2.1, hy'1.2]
    refine (hopp hsep).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have : 0 ≤ (lam + 1) * Mf := by positivity
    linarith
  · refine (hsame hlt htwo.1 hy2 hy'2).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have : 0 ≤ 2 * Mf / P.lo := by positivity
    linarith

/-- `PerX 1` preservation by `multiOpStrip`. -/
lemma perX_one_multiOpStrip {P : Profile} {lam : ℝ} {p : ℕ}
    {fs : Fin p → ℝ × ℝ → ℝ} {h : ℝ × ℝ → ℝ}
    (hfs : ∀ i, PerX 1 (fs i)) (hh : PerX 1 h) :
    PerX 1 (multiOpStrip P lam p fs h) := by
  intro a
  unfold multiOpStrip
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y' => ?_)
  dsimp only
  have hch := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun x' : ℝ => kpKer p ((a.1 + 2 * π * 1 - x') / lam) (a.2 - y') *
      (∏ i : Fin p, (fs i (a.1 + 2 * π * 1, a.2) - fs i (x', y'))) *
      (P.p y' * h (x', y')) / lam) (2 * π * 1)
  rw [← hch]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x' => ?_)
  have h1 : a.1 + 2 * π * 1 - (x' + 2 * π * 1) = a.1 - x' := by ring
  have h2 : ∀ i, fs i (a.1 + 2 * π * 1, a.2) = fs i a := fun i => hfs i a
  have h3 : ∀ i, fs i (x' + 2 * π * 1, y') = fs i (x', y') := fun i => hfs i (x', y')
  have h4 : h (x' + 2 * π * 1, y') = h (x', y') := hh (x', y')
  simp only [h1, h2, h3, h4]

/-- `OddGraph` of `multiOpStrip` when each `fs i` is `OddGraph` and `h` is even (`h (-q) = h q`). -/
lemma oddGraph_multiOpStrip {P : Profile} (hφ_even : ∀ y, P.φ (-y) = P.φ y)
    {lam : ℝ} {p : ℕ} {fs : Fin p → ℝ × ℝ → ℝ} {h : ℝ × ℝ → ℝ}
    (hfs : ∀ i, OddGraph (fs i)) (hh_even : ∀ q : ℝ × ℝ, h (-q) = h q) :
    OddGraph (multiOpStrip P lam p fs h) := by
  intro a
  unfold multiOpStrip
  have hE_neg : Neg.neg ⁻¹' P.E = P.E := by ext y; exact mem_profile_E_neg_iff
  have hy_ch : ∫ y' in P.E, (∫ x' : ℝ, kpKer p ((-a.1 - x') / lam) (-a.2 - y') *
        (∏ i : Fin p, (fs i (-a) - fs i (x', y'))) * (P.p y' * h (x', y')) / lam) =
      ∫ y' in P.E, (∫ x' : ℝ, kpKer p ((-a.1 - x') / lam) (-a.2 - (-y')) *
        (∏ i : Fin p, (fs i (-a) - fs i (x', -y'))) * (P.p (-y') * h (x', -y')) / lam) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun y' : ℝ => ∫ x' : ℝ, kpKer p ((-a.1 - x') / lam) (-a.2 - y') *
        (∏ i : Fin p, (fs i (-a) - fs i (x', y'))) * (P.p y' * h (x', y')) / lam) P.E
    simpa only [hE_neg] using h1.symm
  show (∫ y' in P.E, ∫ x' : ℝ, kpKer p ((-a.1 - x') / lam) (-a.2 - y') *
      (∏ i : Fin p, (fs i (-a) - fs i (x', y'))) * (P.p y' * h (x', y')) / lam) = -_
  rw [hy_ch, ← MeasureTheory.integral_neg]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y' => ?_)
  dsimp only
  have hx_ch := MeasureTheory.integral_neg_eq_self (μ := (volume : Measure ℝ))
    (fun x' : ℝ => kpKer p ((-a.1 - x') / lam) (-a.2 - (-y')) *
      (∏ i : Fin p, (fs i (-a) - fs i (x', -y'))) * (P.p (-y') * h (x', -y')) / lam)
  rw [← hx_ch, ← MeasureTheory.integral_neg]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x' => ?_)
  have hu : (-a.1 - -x') / lam = -((a.1 - x') / lam) := by ring
  have hv : -a.2 - -y' = -(a.2 - y') := by ring
  have hprod : ∏ i : Fin p, (fs i (-a) - fs i (-x', -y')) =
      (-1 : ℝ) ^ p * ∏ i : Fin p, (fs i a - fs i (x', y')) := by
    have h1 : ∀ i : Fin p, fs i (-a) - fs i (-x', -y') = (-1 : ℝ) * (fs i a - fs i (x', y')) := fun i => by
      have ha1 := hfs i a
      have hq1 := hfs i (x', y')
      simp only [Prod.neg_mk] at hq1
      rw [ha1, hq1]; ring
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hh_eq : h (-x', -y') = h (x', y') := by simpa only [Prod.neg_mk] using hh_even (x', y')
  dsimp only
  rw [hu, hv, kpKer_neg, hprod, profile_p_neg hφ_even, hh_eq]
  have hsign : (-1 : ℝ) ^ p * (-1 : ℝ) ^ p = 1 := by
    rw [← mul_pow]; norm_num
  calc (-1 : ℝ) ^ p * kpKer p ((a.1 - x') / lam) (a.2 - y') *
        ((-1 : ℝ) ^ p * ∏ i : Fin p, (fs i a - fs i (x', y'))) * (-P.p y' * h (x', y')) / lam
      = -(((-1 : ℝ) ^ p * (-1 : ℝ) ^ p) * (kpKer p ((a.1 - x') / lam) (a.2 - y') *
          (∏ i : Fin p, (fs i a - fs i (x', y'))) * (P.p y' * h (x', y')) / lam)) := by ring
    _ = -(kpKer p ((a.1 - x') / lam) (a.2 - y') *
          (∏ i : Fin p, (fs i a - fs i (x', y'))) * (P.p y' * h (x', y')) / lam) := by
        rw [hsign, one_mul]

/-- Half-period shift `(x, y) ↦ (x + π, y)` on `multiOpStrip`. -/
lemma half_shift_multiOpStrip {P : Profile} {lam : ℝ} {p : ℕ}
    {α : Fin p → ℕ} {k : ℕ} {fs : Fin p → ℝ × ℝ → ℝ} {h : ℝ × ℝ → ℝ}
    (hfs : ∀ i (q : ℝ × ℝ), fs i (q.1 + π, q.2) = (-1 : ℝ) ^ (α i) * fs i q)
    (hh : ∀ q : ℝ × ℝ, h (q.1 + π, q.2) = (-1 : ℝ) ^ k * h q)
    (a : ℝ × ℝ) :
    multiOpStrip P lam p fs h (a.1 + π, a.2) =
      (-1 : ℝ) ^ ((∑ i : Fin p, α i) + k) * multiOpStrip P lam p fs h a := by
  unfold multiOpStrip
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y' => ?_)
  dsimp only
  have hch := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun x' : ℝ => kpKer p ((a.1 + π - x') / lam) (a.2 - y') *
      (∏ i : Fin p, (fs i (a.1 + π, a.2) - fs i (x', y'))) * (P.p y' * h (x', y')) / lam) π
  rw [← hch, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x' => ?_)
  have h1 : a.1 + π - (x' + π) = a.1 - x' := by ring
  have hprod : ∏ i : Fin p, (fs i (a.1 + π, a.2) - fs i (x' + π, y')) =
      (-1 : ℝ) ^ (∑ i : Fin p, α i) * ∏ i : Fin p, (fs i a - fs i (x', y')) := by
    have hstep : ∀ i : Fin p, fs i (a.1 + π, a.2) - fs i (x' + π, y') =
        (-1 : ℝ) ^ (α i) * (fs i a - fs i (x', y')) := fun i => by
      rw [hfs i a, hfs i (x', y')]; ring
    simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  dsimp only
  rw [h1, hprod, hh (x', y'), pow_add]; ring

/-- `multiOpStrip` preserves degree bounds of trigonometric polynomials in `x` (via `dirichletKer` + Fubini). -/
lemma multiOpStrip_eq_fourierProj {P : Profile} (hP : P.IsStrip) {lam : ℝ} (hlam : 0 < lam)
    {p : ℕ} (hp : 1 ≤ p) {d : Fin p → ℕ} {dh : ℕ}
    {fs : Fin p → ℝ × ℝ → ℝ} {Mfs : Fin p → ℝ} {h : ℝ × ℝ → ℝ} {Mh : ℝ}
    (hMfs : ∀ i, 0 ≤ Mfs i) (hMh : 0 ≤ Mh)
    (hfs_cm : ∀ i, CmLe P 1 (fs i) (Mfs i)) (hh_cm : CmLe P 0 h Mh)
    (hfs_tp : ∀ i, IsTrigPolyX (d i) (fs i)) (hh_tp : IsTrigPolyX dh h)
    {a : ℝ × ℝ} (ha : a.2 ∈ P.E) :
    multiOpStrip P lam p fs h a = fourierProj ((∑ i : Fin p, d i) + dh) (multiOpStrip P lam p fs h) a := by
  set D : ℕ := (∑ i : Fin p, d i) + dh
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hmeasE : MeasurableSet P.E := measurableSet_E hlo
  set μE : Measure ℝ := volume.restrict P.E
  set μt : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have h02pi : (0 : ℝ) ≤ 2 * π := by positivity
  -- First, `multiOpStrip` is `C^0` on `univ ×ˢ P.E`, hence continuous in `x`
  obtain ⟨Cm, _, hCm⟩ := CmLe_multiOpStrip hP (lam₁ := lam) (lam₂ := lam) hlam le_rfl hp 0
  have hF_cm : CmLe P 0 (multiOpStrip P lam p fs h) (Cm * (∏ i, Mfs i) * Mh) :=
    hCm le_rfl le_rfl hMfs hMh hfs_cm hh_cm
  have hF_cont : Continuous (fun t => multiOpStrip P lam p fs h (t, a.2)) :=
    hF_cm.1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun t => ⟨trivial, ha⟩
  rw [fourierProj_eq_integral D (hF_cont.intervalIntegrable _ _)]
  -- Rewrite `multiOpStrip P lam p fs h (t, a.2)` in shifted `(u, y')` variables independent of `t`
  let F : ℝ × (ℝ × ℝ) → ℝ := fun ⟨t, w⟩ =>
    (kpKer p (w.1 / lam) (a.2 - w.2) *
      (∏ i : Fin p, (fs i (t, a.2) - fs i (t - w.1, w.2))) *
      (P.p w.2 * h (t - w.1, w.2)) / lam) * dirichletKer D (a.1 - t)
  have hmulti_shift : ∀ t : ℝ, multiOpStrip P lam p fs h (t, a.2) =
      ∫ w : ℝ × ℝ, kpKer p (w.1 / lam) (a.2 - w.2) *
        (∏ i : Fin p, (fs i (t, a.2) - fs i (t - w.1, w.2))) *
        (P.p w.2 * h (t - w.1, w.2)) / lam ∂(volume.prod μE) := fun t => by
    have hh_meas : AEStronglyMeasurable h (volume.prod μE) :=
      (hh_cm.1.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod hmeasE)).mono_measure
        (by rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict])
    have hh_bdd : ∀ q : ℝ × ℝ, q.2 ∈ P.E → |h q| ≤ Mh := fun q hq => by
      have := hh_cm.2 0 le_rfl q ⟨trivial, hq⟩
      rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
    have hint := integrable_multiOpStrip_prod hP hlam hp hMfs hMh hfs_cm hh_meas hh_bdd (a := (t, a.2)) ha
    unfold multiOpStrip
    rw [← MeasureTheory.integral_prod_symm _ hint]
    -- Change of variable `w.1 = t - q.1`, i.e., `q.1 = t - w.1`
    let e_sub : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (MeasurableEquiv.subLeft t).prodCongr (MeasurableEquiv.refl ℝ)
    have hmp : MeasurePreserving e_sub (volume.prod μE) (volume.prod μE) :=
      (Measure.measurePreserving_sub_left volume t).prod (MeasurePreserving.id μE)
    have hch := hmp.integral_comp' (g := fun q : ℝ × ℝ =>
      kpKer p ((t - q.1) / lam) (a.2 - q.2) *
        (∏ i : Fin p, (fs i (t, a.2) - fs i q)) * (P.p q.2 * h q) / lam)
    have he_sub : ∀ w : ℝ × ℝ, e_sub w = (t - w.1, w.2) := fun _ => rfl
    rw [← hch]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
    have hsub : t - (t - w.1) = w.1 := by ring
    simp only [he_sub, hsub]
  -- Joint integrability of `F` on `μt.prod (volume.prod μE)` via a `t`-independent dominating function!
  obtain ⟨Mp, hMp1, hMp⟩ := WaveSaddle.strip_p_bounded hP
  have hMp_nn : 0 ≤ Mp := by linarith
  obtain ⟨Cp, hCp_nn, hCp⟩ := kpKer_bound p
  have hprod_nn : 0 ≤ ∏ i : Fin p, Mfs i := Finset.prod_nonneg fun i _ => hMfs i
  have hfs_diff : ∀ i (t u y' : ℝ), y' ∈ P.E →
      |fs i (t, a.2) - fs i (t - u, y')| ≤
        min (2 * Mfs i) (((lam + 1) * Mfs i + 2 * Mfs i / P.lo) * √((u / lam) ^ 2 + (a.2 - y') ^ 2)) := fun i t u y' hy' => by
    refine le_min ?_ ?_
    · calc |fs i (t, a.2) - fs i (t - u, y')| ≤ |fs i (t, a.2)| + |fs i (t - u, y')| := abs_sub _ _
        _ ≤ Mfs i + Mfs i := add_le_add
            (by have := (hfs_cm i).2 0 (Nat.zero_le 1) (t, a.2) ⟨trivial, ha⟩
                rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this)
            (by have := (hfs_cm i).2 0 (Nat.zero_le 1) (t - u, y') ⟨trivial, hy'⟩
                rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this)
        _ = 2 * Mfs i := by ring
    · have hlip := abs_sub_le_of_CmLe_one hP hlam (hMfs i) (hfs_cm i) ha hy' (x := t) (x' := t - u)
      have hsub : t - (t - u) = u := by ring
      simpa only [hsub] using hlip
  have hLfac_nn : ∀ i : Fin p, 0 ≤ (lam + 1) * Mfs i + 2 * Mfs i / P.lo := fun i => by
    have := hMfs i; positivity
  set C1 : ℝ := max (Cp * (∏ i : Fin p, ((lam + 1) * Mfs i + 2 * Mfs i / P.lo)))
    (max (2 * P.hi * (∏ i : Fin p, (2 * Mfs i))) (Cp * (∏ i : Fin p, (2 * Mfs i))))
  set Cdom : ℝ := C1 * (Mp * Mh) / lam * (((D : ℝ) + 1) / π)
  have hC1_nn : 0 ≤ C1 := le_trans (mul_nonneg hCp_nn (Finset.prod_nonneg fun i _ => hLfac_nn i)) (le_max_left _ _)
  have hCdom_nn : 0 ≤ Cdom := by positivity
  -- Dominating function `w ↦ Cdom * dom(w)` on `volume.prod μE` is integrable, hence `(t, w) ↦ Cdom * dom(w)` is integrable on `μt.prod (volume.prod μE)`
  have hdom_w : Integrable (fun w : ℝ × ℝ =>
      if |w.1 / lam| ≤ 1 then (√((w.1 / lam) ^ 2 + (a.2 - w.2) ^ 2))⁻¹
      else |w.1 / lam| ^ (-(3 : ℝ))) (volume.prod μE) := by
    have h0 := integrable_strip_dom hP hlam (0, a.2)
    let e_neg : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)
    have he_neg : ∀ w : ℝ × ℝ, e_neg w = (-w.1, w.2) := fun _ => rfl
    have hmp : MeasurePreserving e_neg (volume.prod μE) (volume.prod μE) :=
      (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id μE)
    have h1 := (hmp.integrable_comp_emb e_neg.measurableEmbedding).mpr h0
    refine h1.congr (Eventually.of_forall fun w => ?_)
    have hsub : ((0 : ℝ) - -w.1) / lam = w.1 / lam := by ring
    simp only [Function.comp_def, he_neg, hsub]
  have hdom_joint : Integrable (fun z : ℝ × (ℝ × ℝ) =>
      Cdom * (if |z.2.1 / lam| ≤ 1 then (√((z.2.1 / lam) ^ 2 + (a.2 - z.2.2) ^ 2))⁻¹
      else |z.2.1 / lam| ^ (-(3 : ℝ)))) (μt.prod (volume.prod μE)) := by
    have h1 : Integrable (fun _ : ℝ => Cdom) μt :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
    simpa only [mul_assoc] using h1.mul_prod hdom_w
  -- Joint measurability of `F` on `μt.prod (volume.prod μE)`
  have hF_meas : AEStronglyMeasurable F (μt.prod (volume.prod μE)) := by
    have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := WaveCosine.profile_E_eq_union hlo
    set Ω : Set (ℝ × (ℝ × ℝ)) := {z | z.2.2 ∈ P.E ∧ z.2.1 ≠ 0}
    have hΩ_meas : MeasurableSet Ω :=
      (hmeasE.preimage (continuous_snd.comp continuous_snd).measurable).inter
        (isOpen_ne.preimage (continuous_fst.comp continuous_snd)).measurableSet
    have hcont : ContinuousOn F Ω := by
      have hmaps_kp : MapsTo (fun z : ℝ × (ℝ × ℝ) => (z.2.1 / lam, a.2 - z.2.2)) Ω ({(0, 0)}ᶜ) := by
        intro z hz heq
        have h1 : z.2.1 / lam = 0 := congrArg Prod.fst heq
        rw [div_eq_zero_iff] at h1
        exact h1.elim hz.2 (fun h0 => absurd h0 hlam.ne')
      have hc_kp : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => kpKer p (z.2.1 / lam) (a.2 - z.2.2)) Ω :=
        (continuousOn_kpKer p).comp
          (((continuous_fst.comp continuous_snd).div_const lam).prodMk
            (continuous_const.sub (continuous_snd.comp continuous_snd))).continuousOn hmaps_kp
      have hc_fs : ContinuousOn (fun z : ℝ × (ℝ × ℝ) =>
          ∏ i : Fin p, (fs i (z.1, a.2) - fs i (z.1 - z.2.1, z.2.2))) Ω := by
        have hfin : ∀ s : Finset (Fin p), ContinuousOn (fun z : ℝ × (ℝ × ℝ) =>
            ∏ i ∈ s, (fs i (z.1, a.2) - fs i (z.1 - z.2.1, z.2.2))) Ω := fun s => by
          classical
          refine Finset.induction_on s ?_ ?_
          · simpa using continuousOn_const (c := (1 : ℝ))
          · intro c t hct ih
            have heq : (fun z : ℝ × (ℝ × ℝ) => ∏ i ∈ insert c t, (fs i (z.1, a.2) - fs i (z.1 - z.2.1, z.2.2))) =
                fun z => (fs c (z.1, a.2) - fs c (z.1 - z.2.1, z.2.2)) *
                  ∏ i ∈ t, (fs i (z.1, a.2) - fs i (z.1 - z.2.1, z.2.2)) :=
              funext fun z => Finset.prod_insert hct
            rw [heq]
            have hc1 : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => fs c (z.1, a.2)) Ω :=
              (hfs_cm c).1.continuousOn.comp (continuous_fst.prodMk continuous_const).continuousOn
                (fun z _ => ⟨trivial, ha⟩)
            have hc2 : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => fs c (z.1 - z.2.1, z.2.2)) Ω :=
              (hfs_cm c).1.continuousOn.comp
                ((continuous_fst.sub (continuous_fst.comp continuous_snd)).prodMk
                  (continuous_snd.comp continuous_snd)).continuousOn (fun z hz => ⟨trivial, hz.1⟩)
            exact (hc1.sub hc2).mul ih
        exact hfin Finset.univ
      have hc_ph : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => P.p z.2.2 * h (z.1 - z.2.1, z.2.2)) Ω :=
        ((WaveSaddle.strip_p_continuous hP).comp (continuous_snd.comp continuous_snd)).continuousOn.mul
          (hh_cm.1.continuousOn.comp
            ((continuous_fst.sub (continuous_fst.comp continuous_snd)).prodMk
              (continuous_snd.comp continuous_snd)).continuousOn (fun z hz => ⟨trivial, hz.1⟩))
      have hc_dir : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => dirichletKer D (a.1 - z.1)) Ω :=
        ((continuous_dirichletKer D).comp (continuous_const.sub continuous_fst)).continuousOn
      exact (((hc_kp.mul hc_fs).mul hc_ph).div_const lam).mul hc_dir
    have hind := aesm_indicator_of_continuousOn (μ := μt.prod (volume.prod μE)) hcont hΩ_meas
    have hae_E : ∀ᵐ z : ℝ × (ℝ × ℝ) ∂(μt.prod (volume.prod μE)), z.2.2 ∈ P.E :=
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).ae
        (ae_restrict_mem hmeasE)
    have hae_ne : ∀ᵐ z : ℝ × (ℝ × ℝ) ∂(μt.prod (volume.prod μE)), z.2.1 ≠ 0 :=
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae
        (show ∀ᵐ u : ℝ ∂volume, u ≠ 0 by
          rw [ae_iff, show {u : ℝ | ¬u ≠ 0} = {0} by ext x; simp]; exact measure_singleton 0)
    refine hind.congr ?_
    filter_upwards [hae_E, hae_ne] with z hzE hzne
    have hmem : z ∈ Ω := ⟨hzE, hzne⟩
    exact Set.indicator_of_mem hmem F
  have hF_int : Integrable F (μt.prod (volume.prod μE)) := by
    have hae_E : ∀ᵐ z : ℝ × (ℝ × ℝ) ∂(μt.prod (volume.prod μE)), z.2.2 ∈ P.E :=
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).ae
        (ae_restrict_mem hmeasE)
    have hae_ne : ∀ᵐ z : ℝ × (ℝ × ℝ) ∂(μt.prod (volume.prod μE)), z.2.1 ≠ 0 :=
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae
        (show ∀ᵐ u : ℝ ∂volume, u ≠ 0 by
          rw [ae_iff, show {u : ℝ | ¬u ≠ 0} = {0} by ext x; simp]; exact measure_singleton 0)
    refine hdom_joint.mono' hF_meas ?_
    filter_upwards [hae_E, hae_ne] with z hzE hzne
    set u : ℝ := z.2.1 / lam
    set v : ℝ := a.2 - z.2.2
    set r : ℝ := √(u ^ 2 + v ^ 2)
    have hu_ne : u ≠ 0 := div_ne_zero hzne hlam.ne'
    have huv_ne : ¬(u = 0 ∧ v = 0) := fun h => hu_ne h.1
    have hr_pos : 0 < r := sqrt_sq_add_sq_pos huv_ne
    have hph : |P.p z.2.2 * h (z.1 - z.2.1, z.2.2)| ≤ Mp * Mh := by
      rw [abs_mul]
      have hh0 : |h (z.1 - z.2.1, z.2.2)| ≤ Mh := by
        have := hh_cm.2 0 le_rfl (z.1 - z.2.1, z.2.2) ⟨trivial, hzE⟩
        rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
      exact mul_le_mul (hMp z.2.2) hh0 (abs_nonneg _) hMp_nn
    have hprod_le_fn : ∀ (s : Finset (Fin p)) (g₁ g₂ : Fin p → ℝ), (∀ i ∈ s, 0 ≤ g₁ i) → (∀ i ∈ s, g₁ i ≤ g₂ i) →
        ∏ i ∈ s, g₁ i ≤ ∏ i ∈ s, g₂ i := by
      classical
      intro s g₁ g₂ h1 h2
      revert h1 h2
      refine Finset.induction_on s (fun _ _ => by simp) fun c t hct ih h1 h2 => ?_
      rw [Finset.prod_insert hct, Finset.prod_insert hct]
      exact mul_le_mul (h2 c (Finset.mem_insert_self c t))
        (ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi)) (fun i hi => h2 i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => h1 i (Finset.mem_insert_of_mem hi))
        (le_trans (h1 c (Finset.mem_insert_self c t)) (h2 c (Finset.mem_insert_self c t)))
    rw [Real.norm_eq_abs]
    simp only [F]
    rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos hlam]
    have hdir := abs_dirichletKer_le D (a.1 - z.1)
    by_cases hu1 : |u| ≤ 1
    · simp only [hu1, ↓reduceIte]
      have hprod_le : |∏ i : Fin p, (fs i (z.1, a.2) - fs i (z.1 - z.2.1, z.2.2))| ≤
          (∏ i : Fin p, ((lam + 1) * Mfs i + 2 * Mfs i / P.lo)) * r ^ p := by
        rw [Finset.abs_prod]
        calc ∏ i : Fin p, |fs i (z.1, a.2) - fs i (z.1 - z.2.1, z.2.2)|
            ≤ ∏ i : Fin p, (((lam + 1) * Mfs i + 2 * Mfs i / P.lo) * r) :=
              hprod_le_fn Finset.univ _ _ (fun _ _ => abs_nonneg _) fun i _ =>
                (hfs_diff i z.1 z.2.1 z.2.2 hzE).trans (min_le_right _ _)
          _ = (∏ i : Fin p, ((lam + 1) * Mfs i + 2 * Mfs i / P.lo)) * r ^ p := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hkp_prod : |kpKer p u v| * |∏ i : Fin p, (fs i (z.1, a.2) - fs i (z.1 - z.2.1, z.2.2))| ≤
          C1 * r⁻¹ := by
        calc |kpKer p u v| * |∏ i : Fin p, (fs i (z.1, a.2) - fs i (z.1 - z.2.1, z.2.2))|
            ≤ (Cp / r ^ (p + 1)) * ((∏ i : Fin p, ((lam + 1) * Mfs i + 2 * Mfs i / P.lo)) * r ^ p) :=
              mul_le_mul (hCp u v huv_ne) hprod_le (abs_nonneg _) (div_nonneg hCp_nn (pow_nonneg hr_pos.le _))
          _ = Cp * (∏ i : Fin p, ((lam + 1) * Mfs i + 2 * Mfs i / P.lo)) * r⁻¹ := by
              set Pprod : ℝ := ∏ i : Fin p, ((lam + 1) * Mfs i + 2 * Mfs i / P.lo)
              rw [pow_succ]; field_simp [hr_pos.ne']
          _ ≤ C1 * r⁻¹ := mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hr_pos.le)
      calc |kpKer p u v| * |∏ i : Fin p, (fs i (z.1, a.2) - fs i (z.1 - z.2.1, z.2.2))| *
            |P.p z.2.2 * h (z.1 - z.2.1, z.2.2)| / lam * |dirichletKer D (a.1 - z.1)|
          ≤ (C1 * r⁻¹) * (Mp * Mh) / lam * (((D : ℝ) + 1) / π) :=
            mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul hkp_prod hph (abs_nonneg _) (by positivity)) hlam.le)
              hdir (abs_nonneg _) (by positivity)
        _ = Cdom * r⁻¹ := by simp only [Cdom]; ring
    · simp only [hu1, ↓reduceIte]
      push Not at hu1
      have hu_pos : 0 < |u| := by linarith
      have hr_ge_u : |u| ≤ r := by
        calc |u| = √(u ^ 2) := (Real.sqrt_sq_eq_abs u).symm
          _ ≤ √(u ^ 2 + v ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg v])
      have hprod_le : |∏ i : Fin p, (fs i (z.1, a.2) - fs i (z.1 - z.2.1, z.2.2))| ≤
          ∏ i : Fin p, (2 * Mfs i) := by
        rw [Finset.abs_prod]
        exact hprod_le_fn Finset.univ _ _ (fun _ _ => abs_nonneg _) fun i _ =>
          (hfs_diff i z.1 z.2.1 z.2.2 hzE).trans (min_le_left _ _)
      have hu3_eq : |u| ^ (-(3 : ℝ)) = (|u| ^ 3)⁻¹ := by
        rw [Real.rpow_neg hu_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hkp_le : |kpKer p u v| * |∏ i : Fin p, (fs i (z.1, a.2) - fs i (z.1 - z.2.1, z.2.2))| ≤
          C1 * |u| ^ (-(3 : ℝ)) := by
        rw [hu3_eq, ← div_eq_mul_inv]
        rcases eq_or_lt_of_le hp with rfl | hp2
        · have hv_le : |v| ≤ 2 * P.hi := by
            calc |a.2 - z.2.2| ≤ |a.2| + |z.2.2| := abs_sub _ _
              _ ≤ P.hi + P.hi := add_le_add ha.2 hzE.2
              _ = 2 * P.hi := by ring
          have h1 : |kpKer 1 u v| ≤ 2 * P.hi / |u| ^ 3 := by
            simp only [kpKer_one, huv_ne, ↓reduceIte]
            rw [abs_neg, abs_div, abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
              abs_of_pos (pow_pos hr_pos 3), show (2 * π)⁻¹ * |v| / r ^ 3 = |v| / (2 * π * r ^ 3) by ring]
            calc |v| / (2 * π * r ^ 3)
                ≤ (2 * P.hi) / (1 * |u| ^ 3) := by
                  refine div_le_div₀ (by linarith [hlo, hlt]) hv_le (by positivity) ?_
                  have h2pi : (1 : ℝ) ≤ 2 * π := by linarith [pi_gt_three]
                  exact mul_le_mul h2pi (pow_le_pow_left₀ hu_pos.le hr_ge_u 3) (by positivity) (by positivity)
              _ = 2 * P.hi / |u| ^ 3 := by rw [one_mul]
          have h2 : |kpKer 1 u v| * |∏ i : Fin 1, (fs i (z.1, a.2) - fs i (z.1 - z.2.1, z.2.2))| ≤
              (2 * P.hi * ∏ i : Fin 1, (2 * Mfs i)) / |u| ^ 3 := by
            have h2pi_nn : 0 ≤ 2 * P.hi / |u| ^ 3 := by
              have : 0 ≤ 2 * P.hi := by linarith [hlo, hlt]
              positivity
            calc |kpKer 1 u v| * |∏ i : Fin 1, (fs i (z.1, a.2) - fs i (z.1 - z.2.1, z.2.2))|
                ≤ (2 * P.hi / |u| ^ 3) * (∏ i : Fin 1, (2 * Mfs i)) :=
                  mul_le_mul h1 hprod_le (abs_nonneg _) h2pi_nn
              _ = (2 * P.hi * ∏ i : Fin 1, (2 * Mfs i)) / |u| ^ 3 := by ring
          exact h2.trans (div_le_div_of_nonneg_right
            ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
        · have hr3 : |u| ^ 3 ≤ r ^ (p + 1) := by
            have h1 : |u| ^ 3 ≤ |u| ^ (p + 1) := pow_le_pow_right₀ hu1.le (by omega)
            exact h1.trans (pow_le_pow_left₀ hu_pos.le hr_ge_u (p + 1))
          have h2 : |kpKer p u v| * |∏ i : Fin p, (fs i (z.1, a.2) - fs i (z.1 - z.2.1, z.2.2))| ≤
              (Cp * ∏ i : Fin p, (2 * Mfs i)) / |u| ^ 3 := by
            calc |kpKer p u v| * |∏ i : Fin p, (fs i (z.1, a.2) - fs i (z.1 - z.2.1, z.2.2))|
                ≤ (Cp / r ^ (p + 1)) * (∏ i : Fin p, (2 * Mfs i)) :=
                  mul_le_mul (hCp u v huv_ne) hprod_le (abs_nonneg _) (by positivity)
              _ ≤ (Cp / |u| ^ 3) * (∏ i : Fin p, (2 * Mfs i)) :=
                  mul_le_mul_of_nonneg_right
                    (div_le_div_of_nonneg_left hCp_nn (by positivity) hr3)
                    (Finset.prod_nonneg fun i _ => by linarith [hMfs i])
              _ = (Cp * ∏ i : Fin p, (2 * Mfs i)) / |u| ^ 3 := by ring
          exact h2.trans (div_le_div_of_nonneg_right
            ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))
      calc |kpKer p u v| * |∏ i : Fin p, (fs i (z.1, a.2) - fs i (z.1 - z.2.1, z.2.2))| *
            |P.p z.2.2 * h (z.1 - z.2.1, z.2.2)| / lam * |dirichletKer D (a.1 - z.1)|
          ≤ (C1 * |u| ^ (-(3 : ℝ))) * (Mp * Mh) / lam * (((D : ℝ) + 1) / π) :=
            mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul hkp_le hph (abs_nonneg _) (by positivity)) hlam.le)
              hdir (abs_nonneg _) (by positivity)
        _ = Cdom * |u| ^ (-(3 : ℝ)) := by simp only [Cdom]; ring
  -- Apply Fubini (`integral_prod` and `integral_prod_symm`)!
  rw [intervalIntegral.integral_of_le h02pi]
  have hL : ∫ t : ℝ, multiOpStrip P lam p fs h (t, a.2) * dirichletKer D (a.1 - t) ∂μt =
      ∫ z : ℝ × (ℝ × ℝ), F z ∂(μt.prod (volume.prod μE)) := by
    rw [MeasureTheory.integral_prod F hF_int]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [hmulti_shift t, ← MeasureTheory.integral_mul_const]
  rw [hL, MeasureTheory.integral_prod_symm F hF_int, hmulti_shift a.1]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
  -- For fixed `w`, `t ↦ (∏ i, (fs i (t, a.2) - fs i (t - w.1, w.2))) * h (t - w.1, w.2)` is `IsTrigPolyX D`!
  let G_w : ℝ × ℝ → ℝ := fun q =>
    (∏ i : Fin p, (fs i (q.1, a.2) - fs i (q.1 - w.1, w.2))) * h (q.1 - w.1, w.2)
  have hGw_tp : IsTrigPolyX D G_w := by
    have hprod_tp : IsTrigPolyX (∑ i : Fin p, d i)
        (fun q : ℝ × ℝ => ∏ i : Fin p, (fs i (q.1, a.2) - fs i (q.1 - w.1, w.2))) :=
      IsTrigPolyX.prod_fin fun i =>
        (IsTrigPolyX.eval_y (hfs_tp i) a.2).sub (IsTrigPolyX.shift_x (IsTrigPolyX.eval_y (hfs_tp i) w.2) w.1)
    exact hprod_tp.mul (IsTrigPolyX.shift_x (IsTrigPolyX.eval_y hh_tp w.2) w.1)
  have hproj_Gw := IsTrigPolyX_eq_fourierProj hGw_tp a
  rw [fourierProj_eq_integral D ((IsTrigPolyX.continuous_x hGw_tp a.2).intervalIntegrable _ _),
    intervalIntegral.integral_of_le h02pi] at hproj_Gw
  have hGw_eq : ∀ t : ℝ, F (t, w) = (kpKer p (w.1 / lam) (a.2 - w.2) * P.p w.2 / lam) *
      (G_w (t, a.2) * dirichletKer D (a.1 - t)) := fun t => by
    simp only [F, G_w]; ring
  simp_rw [hGw_eq]
  rw [MeasureTheory.integral_const_mul, ← hproj_Gw]
  simp only [G_w]; ring

/-- Multilinear expansion of `multiOpStrip` over finite sums `Z = ∑ j ∈ s, r^j * Zc j`
and `H = ∑ k ∈ t, r^k * Hc k`. -/
lemma multiOpStrip_sum {P : Profile} (hP : P.IsStrip) {lam : ℝ} (hlam : 0 < lam)
    {p : ℕ} (hp : 1 ≤ p) (s t : Finset ℕ) (r : ℝ)
    (Zc Hc : ℕ → ℝ × ℝ → ℝ) (MZ MH : ℕ → ℝ)
    (hMZ : ∀ j ∈ s, 0 ≤ MZ j) (hMH : ∀ k ∈ t, 0 ≤ MH k)
    (hZc : ∀ j ∈ s, CmLe P 1 (Zc j) (MZ j)) (hHc : ∀ k ∈ t, CmLe P 0 (Hc k) (MH k))
    {a : ℝ × ℝ} (ha : a.2 ∈ P.E) :
    multiOpStrip P lam p (fun _ => fun q => ∑ j ∈ s, r ^ j * Zc j q)
        (fun q => ∑ k ∈ t, r ^ k * Hc k q) a =
      ∑ α ∈ Fintype.piFinset (fun _ : Fin p => s), ∑ k ∈ t,
        r ^ ((∑ i : Fin p, α i) + k) * multiOpStrip P lam p (fun i => Zc (α i)) (Hc k) a := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hmeasE : MeasurableSet P.E := measurableSet_E hlo
  set μE : Measure ℝ := volume.restrict P.E
  have hterm_int : ∀ α ∈ Fintype.piFinset (fun _ : Fin p => s), ∀ k ∈ t,
      Integrable (fun q : ℝ × ℝ =>
        r ^ ((∑ i : Fin p, α i) + k) *
          (kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) *
            (∏ i : Fin p, (Zc (α i) a - Zc (α i) q)) * (P.p q.2 * Hc k q) / lam))
        (volume.prod μE) := fun α hα k hk => by
    have hαi : ∀ i : Fin p, α i ∈ s := fun i => Fintype.mem_piFinset.mp hα i
    have hh_meas : AEStronglyMeasurable (Hc k) (volume.prod μE) :=
      ((hHc k hk).1.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod hmeasE)).mono_measure
        (by rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict])
    have hh_bdd : ∀ q : ℝ × ℝ, q.2 ∈ P.E → |Hc k q| ≤ MH k := fun q hq => by
      have := (hHc k hk).2 0 le_rfl q ⟨trivial, hq⟩
      rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
    exact (integrable_multiOpStrip_prod hP hlam hp (fun i => hMZ (α i) (hαi i)) (hMH k hk)
      (fun i => hZc (α i) (hαi i)) hh_meas hh_bdd ha).const_mul _
  -- Integrability of the LHS product
  have hZ_cm : CmLe P 1 (fun q => ∑ j ∈ s, r ^ j * Zc j q) (∑ j ∈ s, |r ^ j| * MZ j) :=
    CmLe_sum hlo hlt s (fun j q => r ^ j * Zc j q) (fun j => |r ^ j| * MZ j)
      (fun j hj => CmLe_const_mul hlo hlt (r ^ j) (hZc j hj))
  have hH_cm : CmLe P 0 (fun q => ∑ k ∈ t, r ^ k * Hc k q) (∑ k ∈ t, |r ^ k| * MH k) :=
    CmLe_sum hlo hlt t (fun k q => r ^ k * Hc k q) (fun k => |r ^ k| * MH k)
      (fun k hk => CmLe_const_mul hlo hlt (r ^ k) (hHc k hk))
  have hH_meas : AEStronglyMeasurable (fun q => ∑ k ∈ t, r ^ k * Hc k q) (volume.prod μE) :=
    (hH_cm.1.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod hmeasE)).mono_measure
      (by rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict])
  have hH_bdd : ∀ q : ℝ × ℝ, q.2 ∈ P.E → |∑ k ∈ t, r ^ k * Hc k q| ≤ ∑ k ∈ t, |r ^ k| * MH k := fun q hq => by
    have := hH_cm.2 0 le_rfl q ⟨trivial, hq⟩
    rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
  have hlhs_int := integrable_multiOpStrip_prod hP hlam hp
    (fun _ => Finset.sum_nonneg fun j hj => mul_nonneg (abs_nonneg _) (hMZ j hj))
    (Finset.sum_nonneg fun k hk => mul_nonneg (abs_nonneg _) (hMH k hk))
    (fun _ => hZ_cm) hH_meas hH_bdd ha
  -- Pointwise algebraic expansion of the integrand
  have hpt : ∀ q : ℝ × ℝ,
      kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) *
        (∏ _ : Fin p, ((∑ j ∈ s, r ^ j * Zc j a) - ∑ j ∈ s, r ^ j * Zc j q)) *
        (P.p q.2 * ∑ k ∈ t, r ^ k * Hc k q) / lam =
      ∑ α ∈ Fintype.piFinset (fun _ : Fin p => s), ∑ k ∈ t,
        r ^ ((∑ i : Fin p, α i) + k) *
          (kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) *
            (∏ i : Fin p, (Zc (α i) a - Zc (α i) q)) * (P.p q.2 * Hc k q) / lam) := fun q => by
    have hdiff : (∑ j ∈ s, r ^ j * Zc j a) - ∑ j ∈ s, r ^ j * Zc j q =
        ∑ j ∈ s, r ^ j * (Zc j a - Zc j q) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hprod_sum : ∏ _i : Fin p, (∑ j ∈ s, r ^ j * (Zc j a - Zc j q)) =
        ∑ α ∈ Fintype.piFinset (fun _ : Fin p => s), ∏ i : Fin p, (r ^ (α i) * (Zc (α i) a - Zc (α i) q)) := by
      have h1 := Finset.prod_univ_sum (t := fun _ : Fin p => s) (f := fun (_ : Fin p) j => r ^ j * (Zc j a - Zc j q))
      exact h1
    rw [hdiff, hprod_sum]
    simp_rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add]; ring
  -- Helper: pull finite sum out of Bochner integral
  have hint_sum : ∀ {ι : Type} (u : Finset ι) (F : ι → ℝ × ℝ → ℝ),
      (∀ i ∈ u, Integrable (F i) (volume.prod μE)) →
      ∫ q : ℝ × ℝ, (∑ i ∈ u, F i q) ∂(volume.prod μE) = ∑ i ∈ u, ∫ q : ℝ × ℝ, F i q ∂(volume.prod μE) := by
    classical
    intro ι u F hF
    revert hF
    refine Finset.induction_on u ?_ ?_
    · intro _; simp
    · intro c u' hcu' ih hF
      have hc := hF c (Finset.mem_insert_self c u')
      have hu' : Integrable (fun q => ∑ i ∈ u', F i q) (volume.prod μE) := by
        have hF' := fun i hi => hF i (Finset.mem_insert_of_mem hi)
        clear hc ih hF hcu'
        revert hF'
        refine Finset.induction_on u' ?_ ?_
        · intro _; simp
        · intro c2 u2 hc2 ih2 hF2
          have heq : (fun q => ∑ i ∈ insert c2 u2, F i q) = F c2 + fun q => ∑ i ∈ u2, F i q :=
            funext fun q => Finset.sum_insert hc2
          rw [heq]; exact (hF2 c2 (Finset.mem_insert_self _ _)).add (ih2 fun i hi => hF2 i (Finset.mem_insert_of_mem hi))
      have heq : (fun q => ∑ i ∈ insert c u', F i q) = fun q => F c q + ∑ i ∈ u', F i q :=
        funext fun q => Finset.sum_insert hcu'
      rw [heq, MeasureTheory.integral_add hc hu', Finset.sum_insert hcu', ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]
  unfold multiOpStrip
  rw [← MeasureTheory.integral_prod_symm _ hlhs_int]
  have hint_eq : (∫ q : ℝ × ℝ, kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) *
        (∏ _ : Fin p, ((∑ j ∈ s, r ^ j * Zc j a) - ∑ j ∈ s, r ^ j * Zc j q)) *
        (P.p q.2 * ∑ k ∈ t, r ^ k * Hc k q) / lam ∂(volume.prod μE)) =
      ∫ q : ℝ × ℝ, (∑ α ∈ Fintype.piFinset (fun _ : Fin p => s), ∑ k ∈ t,
        r ^ ((∑ i : Fin p, α i) + k) *
          (kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) *
            (∏ i : Fin p, (Zc (α i) a - Zc (α i) q)) * (P.p q.2 * Hc k q) / lam)) ∂(volume.prod μE) :=
    MeasureTheory.integral_congr_ae (Eventually.of_forall hpt)
  rw [hint_eq]
  have hinner_int : ∀ α ∈ Fintype.piFinset (fun _ : Fin p => s),
      Integrable (fun q : ℝ × ℝ => ∑ k ∈ t,
        r ^ ((∑ i : Fin p, α i) + k) *
          (kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) *
            (∏ i : Fin p, (Zc (α i) a - Zc (α i) q)) * (P.p q.2 * Hc k q) / lam))
        (volume.prod μE) := fun α hα => by
    have hkt := fun k hk => hterm_int α hα k hk
    clear hlhs_int hterm_int hint_eq
    revert hkt
    refine Finset.induction_on t ?_ ?_
    · intro _; simp
    · intro c t' hct' ih hkt
      have heq : (fun q : ℝ × ℝ => ∑ k ∈ insert c t',
          r ^ ((∑ i : Fin p, α i) + k) *
            (kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) *
              (∏ i : Fin p, (Zc (α i) a - Zc (α i) q)) * (P.p q.2 * Hc k q) / lam)) =
          (fun q => r ^ ((∑ i : Fin p, α i) + c) *
            (kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) *
              (∏ i : Fin p, (Zc (α i) a - Zc (α i) q)) * (P.p q.2 * Hc c q) / lam)) +
          (fun q => ∑ k ∈ t', r ^ ((∑ i : Fin p, α i) + k) *
            (kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) *
              (∏ i : Fin p, (Zc (α i) a - Zc (α i) q)) * (P.p q.2 * Hc k q) / lam)) :=
        funext fun q => Finset.sum_insert hct'
      rw [heq]; exact (hkt c (Finset.mem_insert_self _ _)).add (ih fun k hk => hkt k (Finset.mem_insert_of_mem hk))
  rw [hint_sum (Fintype.piFinset (fun _ : Fin p => s))
    (fun α q => ∑ k ∈ t, r ^ ((∑ i : Fin p, α i) + k) *
      (kpKer p ((a.1 - q.1) / lam) (a.2 - q.2) *
        (∏ i : Fin p, (Zc (α i) a - Zc (α i) q)) * (P.p q.2 * Hc k q) / lam)) hinner_int]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [hint_sum _ _ fun k hk => hterm_int α hα k hk]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hαi : ∀ i : Fin p, α i ∈ s := fun i => Fintype.mem_piFinset.mp hα i
  have hh_meas : AEStronglyMeasurable (Hc k) (volume.prod μE) :=
    ((hHc k hk).1.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod hmeasE)).mono_measure
      (by rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict])
  have hh_bdd : ∀ q : ℝ × ℝ, q.2 ∈ P.E → |Hc k q| ≤ MH k := fun q hq => by
    have := (hHc k hk).2 0 le_rfl q ⟨trivial, hq⟩
    rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
  have hbase_int := integrable_multiOpStrip_prod hP hlam hp
    (fun i => hMZ (α i) (hαi i)) (hMH k hk) (fun i => hZc (α i) (hαi i)) hh_meas hh_bdd ha
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_prod_symm _ hbase_int]

/-! ### Section 3: Strip forcing, polynomial tail, remainder, Taylor expansion, and bounds -/

/-- Degree-`J` nonlinear forcing (`J ≥ 2`) in the strip graph equation. Depends only on `Zc 1, ..., Zc (J - 1)`. -/
def stripForcing (P : Profile) (lam : ℝ) (Zc : ℕ → ℝ × ℝ → ℝ) (J : ℕ) (a : ℝ × ℝ) : ℝ :=
  lam * ∑ p ∈ Finset.Icc 1 (J - 1),
    ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 (J - 1)),
      ∑ k ∈ Finset.Icc 1 (J - 1),
        if (∑ i : Fin p, α i) + k = J then
          multiOpStrip P lam p (fun i => Zc (α i)) (fun q => deriv (fun x => Zc k (x, q.2)) q.1) a -
            multiOpStrip P lam p (fun i => Zc (α i)) (fun _ => 1) a *
              deriv (fun x => Zc k (x, a.2)) a.1
        else 0

/-- Polynomial tail of degrees `> n` arising from expanding `p ∈ [1, n]` on `∑_{j=1}^n r^j Zc j`. -/
def stripPolyTail (P : Profile) (lam : ℝ) (n : ℕ) (Zc : ℕ → ℝ × ℝ → ℝ) (r : ℝ) (a : ℝ × ℝ) : ℝ :=
  lam * ∑ p ∈ Finset.Icc 1 n,
    ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
      ∑ k ∈ Finset.Icc 1 n,
        if n < (∑ i : Fin p, α i) + k then
          r ^ ((∑ i : Fin p, α i) + k) *
            (multiOpStrip P lam p (fun i => Zc (α i)) (fun q => deriv (fun x => Zc k (x, q.2)) q.1) a -
              multiOpStrip P lam p (fun i => Zc (α i)) (fun _ => 1) a *
                deriv (fun x => Zc k (x, a.2)) a.1)
        else 0

/-- `(n + 1)`-th Taylor remainder in the strip graph equation. -/
def stripRemTerm (P : Profile) (lam : ℝ) (n : ℕ) (Z : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ :=
  lam * (remOpStrip P lam n Z (fun q => deriv (fun x => Z (x, q.2)) q.1) a -
    remOpStrip P lam n Z (fun _ => 1) a * deriv (fun x => Z (x, a.2)) a.1)

/-- `stripForcing P lam Zc J` depends only on `Zc j` for `1 ≤ j < J`. -/
lemma stripForcing_congr_lt {P : Profile} {lam : ℝ} {Zc Zc' : ℕ → ℝ × ℝ → ℝ} {J : ℕ}
    (h : ∀ j, 1 ≤ j → j < J → Zc j = Zc' j) (a : ℝ × ℝ) :
    stripForcing P lam Zc J a = stripForcing P lam Zc' J a := by
  unfold stripForcing
  refine congrArg (lam * ·) ?_
  refine Finset.sum_congr rfl fun p hp => ?_
  refine Finset.sum_congr rfl fun α hα => ?_
  refine Finset.sum_congr rfl fun k hk => ?_
  have hαi : ∀ i : Fin p, 1 ≤ α i ∧ α i < J := fun i => by
    have hmem := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hα i)
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
    have hpJ : p ≤ J - 1 := (Finset.mem_Icc.mp hp).2
    exact ⟨hmem.1, by omega⟩
  have hk' : 1 ≤ k ∧ k < J := by
    have hmem := Finset.mem_Icc.mp hk
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
    have hpJ : p ≤ J - 1 := (Finset.mem_Icc.mp hp).2
    exact ⟨hmem.1, by omega⟩
  have hfun : (fun i : Fin p => Zc (α i)) = fun i => Zc' (α i) :=
    funext fun i => h (α i) (hαi i).1 (hαi i).2
  rw [hfun, h k hk'.1 hk'.2]

/-- Combinatorial regrouping: for any `F(p, α, k)`, partitioning `p, α i, k ∈ [1, n]` into
degrees `J ∈ [2, n]` vs `> n` matches `stripForcing` + `stripPolyTail`. -/
lemma sum_regroup_degree {n : ℕ} (r : ℝ)
    (F : (p : ℕ) → (Fin p → ℕ) → ℕ → ℝ) :
    ∑ p ∈ Finset.Icc 1 n,
      ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
        ∑ k ∈ Finset.Icc 1 n, r ^ ((∑ i : Fin p, α i) + k) * F p α k =
    (∑ J ∈ Finset.Icc 2 n, r ^ J *
      ∑ p ∈ Finset.Icc 1 (J - 1),
        ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 (J - 1)),
          ∑ k ∈ Finset.Icc 1 (J - 1),
            if (∑ i : Fin p, α i) + k = J then F p α k else 0) +
    (∑ p ∈ Finset.Icc 1 n,
      ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
        ∑ k ∈ Finset.Icc 1 n,
          if n < (∑ i : Fin p, α i) + k then r ^ ((∑ i : Fin p, α i) + k) * F p α k else 0) := by
  -- Step 1: Split each term on LHS into `(≤ n)` and `(> n)`
  have hsplit : ∀ p ∈ Finset.Icc 1 n,
      ∀ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
      ∀ k ∈ Finset.Icc 1 n,
        r ^ ((∑ i : Fin p, α i) + k) * F p α k =
          (if (∑ i : Fin p, α i) + k ≤ n then r ^ ((∑ i : Fin p, α i) + k) * F p α k else 0) +
          (if n < (∑ i : Fin p, α i) + k then r ^ ((∑ i : Fin p, α i) + k) * F p α k else 0) := by
    intro p _ α _ k _
    by_cases hle : (∑ i : Fin p, α i) + k ≤ n
    · have hnot : ¬n < (∑ i : Fin p, α i) + k := by omega
      simp [hle, hnot]
    · have hgt : n < (∑ i : Fin p, α i) + k := by omega
      simp [hle, hgt]
  trans (∑ p ∈ Finset.Icc 1 n,
      ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
        ∑ k ∈ Finset.Icc 1 n,
          if (∑ i : Fin p, α i) + k ≤ n then r ^ ((∑ i : Fin p, α i) + k) * F p α k else 0) +
    (∑ p ∈ Finset.Icc 1 n,
      ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
        ∑ k ∈ Finset.Icc 1 n,
          if n < (∑ i : Fin p, α i) + k then r ^ ((∑ i : Fin p, α i) + k) * F p α k else 0)
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk => hsplit p hp α hα k hk
  congr 1
  -- Step 2: Expand `(≤ n)` as `∑ J ∈ Icc 2 n, if deg = J then ... else 0`
  have hdeg_ge : ∀ p ∈ Finset.Icc 1 n,
      ∀ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
      ∀ k ∈ Finset.Icc 1 n, p + 1 ≤ (∑ i : Fin p, α i) + k := fun p hp α hα k hk => by
    have hsum_ge : p ≤ ∑ i : Fin p, α i := by
      calc p = ∑ _i : Fin p, 1 := by simp
        _ ≤ ∑ i : Fin p, α i := Finset.sum_le_sum fun i _ => (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hα i)).1
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    omega
  have hind : ∀ p ∈ Finset.Icc 1 n,
      ∀ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
      ∀ k ∈ Finset.Icc 1 n,
        (if (∑ i : Fin p, α i) + k ≤ n then r ^ ((∑ i : Fin p, α i) + k) * F p α k else 0) =
        ∑ J ∈ Finset.Icc 2 n, if (∑ i : Fin p, α i) + k = J then r ^ J * F p α k else 0 := fun p hp α hα k hk => by
    have hge : 2 ≤ (∑ i : Fin p, α i) + k := by
      have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
      have := hdeg_ge p hp α hα k hk
      omega
    by_cases hle : (∑ i : Fin p, α i) + k ≤ n
    · simp only [hle, ↓reduceIte]
      symm
      rw [Finset.sum_eq_single ((∑ i : Fin p, α i) + k)]
      · simp
      · intro J _ hJ; simp [Ne.symm hJ]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hge, hle⟩) hnot
    · simp only [hle, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun J hJ => ?_
      have hJn : J ≤ n := (Finset.mem_Icc.mp hJ).2
      rw [ite_eq_right_iff.mpr fun h => by omega]
  have h1 : (∑ p ∈ Finset.Icc 1 n,
      ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
        ∑ k ∈ Finset.Icc 1 n,
          if (∑ i : Fin p, α i) + k ≤ n then r ^ ((∑ i : Fin p, α i) + k) * F p α k else 0) =
      ∑ J ∈ Finset.Icc 2 n,
        ∑ p ∈ Finset.Icc 1 n,
          ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
            ∑ k ∈ Finset.Icc 1 n,
              if (∑ i : Fin p, α i) + k = J then r ^ J * F p α k else 0 := by
    calc _ = ∑ p ∈ Finset.Icc 1 n,
          ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
            ∑ k ∈ Finset.Icc 1 n,
              ∑ J ∈ Finset.Icc 2 n, if (∑ i : Fin p, α i) + k = J then r ^ J * F p α k else 0 :=
          Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun α hα =>
            Finset.sum_congr rfl fun k hk => hind p hp α hα k hk
      _ = ∑ p ∈ Finset.Icc 1 n, ∑ J ∈ Finset.Icc 2 n,
            ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
              ∑ k ∈ Finset.Icc 1 n, if (∑ i : Fin p, α i) + k = J then r ^ J * F p α k else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          calc _ = ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n), ∑ J ∈ Finset.Icc 2 n,
                ∑ k ∈ Finset.Icc 1 n, if (∑ i : Fin p, α i) + k = J then r ^ J * F p α k else 0 :=
              Finset.sum_congr rfl fun α _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [h1]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hJ2 : 2 ≤ J := (Finset.mem_Icc.mp hJ).1
  have hJn : J ≤ n := (Finset.mem_Icc.mp hJ).2
  rw [Finset.mul_sum]
  -- Shrink `Icc 1 n` to `Icc 1 (J - 1)` for `p`, `α`, and `k` using `sum_subset`!
  symm
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : J - 1 ≤ n))]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
    rw [Finset.mul_sum]
    have hpi_sub : Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 (J - 1)) ⊆
        Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n) := fun α hα =>
      Fintype.mem_piFinset.mpr fun i => Finset.Icc_subset_Icc_right (by omega : J - 1 ≤ n) (Fintype.mem_piFinset.mp hα i)
    rw [← Finset.sum_subset hpi_sub]
    · refine Finset.sum_congr rfl fun α hα => ?_
      rw [Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : J - 1 ≤ n))]
      · refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
      · intro k hk hnot
        have hsum_ge : 1 ≤ ∑ i : Fin p, α i := by
          have : p ≤ ∑ i : Fin p, α i := by
            calc p = ∑ _i : Fin p, 1 := by simp
              _ ≤ ∑ i : Fin p, α i := Finset.sum_le_sum fun i _ =>
                  (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hα i)).1
          omega
        have hk_gt : J - 1 < k := by
          by_contra hle; push Not at hle
          exact hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hle⟩)
        rw [ite_eq_right_iff.mpr fun h => by omega]
    · intro α hα hnot
      refine Finset.sum_eq_zero fun k hk => ?_
      have hbad : ∃ i : Fin p, J - 1 < α i := by
        by_contra hall; push Not at hall
        exact hnot (Fintype.mem_piFinset.mpr fun i =>
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hα i)).1, hall i⟩)
      obtain ⟨i0, hi0⟩ := hbad
      have hsum_ge : α i0 ≤ ∑ i : Fin p, α i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [ite_eq_right_iff.mpr fun h => by omega]
  · intro p hp hnot
    refine Finset.sum_eq_zero fun α hα => Finset.sum_eq_zero fun k hk => ?_
    have hp_gt : J - 1 < p := by
      by_contra hle; push Not at hle
      exact hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp).1, hle⟩)
    have hge := hdeg_ge p hp α hα k hk
    rw [ite_eq_right_iff.mpr fun h => by omega]

/-- Scaling of `flatL` on `modeFun k (c * A) (c * B)`. -/
lemma flatL_modeFun_smul (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {lamf : ℝ} (hlam : 0 < lamf) {k : ℕ} (hk : 1 ≤ k) (r : ℝ)
    {A B : ℝ → ℝ} (hA_odd : ∀ y, A (-y) = -A y) (hB_even : ∀ y, B (-y) = B y)
    (hA_L2 : MemLp A 2 (volume.restrict S.P.E)) (hB_L2 : MemLp B 2 (volume.restrict S.P.E))
    {a : ℝ × ℝ} (ha : a.2 ∈ S.P.E) :
    flatL ϱ S.P lamf 0 (modeFun k (fun y => r * A y) (fun y => r * B y)) a =
      r * flatL ϱ S.P lamf 0 (modeFun k A B) a := by
  have h1 := flatL_modeFun_strip ϱ hS hlam hk (fun y => by rw [hA_odd y]; ring)
    (fun y => by rw [hB_even y]) (hA_L2.const_mul r) (hB_L2.const_mul r) ha
  have h2 := flatL_modeFun_strip ϱ hS hlam hk hA_odd hB_even hA_L2 hB_L2 ha
  rw [h1, h2]
  have hGod : S.God ((k : ℝ) * lamf) (fun t => S.P.φ t * (S.P.φ t * (r * B t))) |a.2| =
      r * S.God ((k : ℝ) * lamf) (fun t => S.P.φ t * (S.P.φ t * B t)) |a.2| := by
    unfold Shear.God
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  have hGev : S.Gev ((k : ℝ) * lamf) (fun t => S.P.φ t * (S.P.φ t * (r * A t))) |a.2| =
      r * S.Gev ((k : ℝ) * lamf) (fun t => S.P.φ t * (S.P.φ t * A t)) |a.2| := by
    unfold Shear.Gev
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hGod, hGev]; ring

/-- Exact order-`n` Taylor expansion of `graphF ϱ none S.P lamf 0 0 (∑_{j=1}^n r^j Zc j)`. -/
theorem graphF_strip_taylor_eq (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {lamf M0 M1 : ℝ} (hlam : 0 < lamf) {n : ℕ} (hn : 1 ≤ n) (r : ℝ)
    (Zc : ℕ → ℝ × ℝ → ℝ) (MZ : ℕ → ℝ)
    (idx : ℕ → Finset ℕ) (A B : ℕ → ℕ → ℝ → ℝ)
    (hZc_eq : ∀ j ∈ Finset.Icc 1 n, Zc j = fun q => ∑ k ∈ idx j, modeFun k (A j k) (B j k) q)
    (hk_pos : ∀ j ∈ Finset.Icc 1 n, ∀ k ∈ idx j, 1 ≤ k)
    (hA_odd : ∀ j ∈ Finset.Icc 1 n, ∀ k ∈ idx j, ∀ y, A j k (-y) = -A j k y)
    (hB_even : ∀ j ∈ Finset.Icc 1 n, ∀ k ∈ idx j, ∀ y, B j k (-y) = B j k y)
    (hAB_cd : ∀ j ∈ Finset.Icc 1 n, ∀ k ∈ idx j, SmoothBdd S.P (modeFun k (A j k) (B j k)))
    (hA_L2 : ∀ j ∈ Finset.Icc 1 n, ∀ k ∈ idx j, MemLp (A j k) 2 (volume.restrict S.P.E))
    (hB_L2 : ∀ j ∈ Finset.Icc 1 n, ∀ k ∈ idx j, MemLp (B j k) 2 (volume.restrict S.P.E))
    (hMZ : ∀ j ∈ Finset.Icc 1 n, 0 ≤ MZ j)
    (hZc_cm : ∀ j ∈ Finset.Icc 1 n, CmLe S.P 1 (Zc j) (MZ j))
    (hSmall : SmallZ S.P lamf M0 M1 (fun q => ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q)) :
    let Z : ℝ × ℝ → ℝ := fun q => ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q
    (∀ a : ℝ × ℝ, a.2 ∈ S.P.E →
      graphF ϱ none S.P lamf 0 (fun _ => 0) Z a =
        (∑ j ∈ Finset.Icc 1 n, r ^ j * ∑ k ∈ idx j, flatL ϱ S.P lamf 0 (modeFun k (A j k) (B j k)) a) +
        (∑ J ∈ Finset.Icc 2 n, r ^ J * stripForcing S.P lamf Zc J a) +
        stripPolyTail S.P lamf n Zc r a +
        stripRemTerm S.P lamf n Z a) ∧
    (∀ y ∈ S.P.E, ∫ x in (0 : ℝ)..(2 * π), graphF ϱ none S.P lamf 0 (fun _ => 0) Z (x, y) = 0) := by
  intro Z
  have hP : S.P.IsStrip := hS.strip
  have hlo : 0 < S.P.lo := hP.lo_pos
  have hlt : S.P.lo < S.P.hi := hP.lo_lt_hi
  have hmeasE : MeasurableSet S.P.E := measurableSet_E hlo
  set μE : Measure ℝ := volume.restrict S.P.E
  set s : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 1 n).sigma idx
  let As : (Σ _ : ℕ, ℕ) → ℝ → ℝ := fun p y => r ^ p.1 * A p.1 p.2 y
  let Bs : (Σ _ : ℕ, ℕ) → ℝ → ℝ := fun p y => r ^ p.1 * B p.1 p.2 y
  have hmode_smul : ∀ (c : ℝ) (k : ℕ) (f g : ℝ → ℝ) (q : ℝ × ℝ),
      modeFun k (fun y => c * f y) (fun y => c * g y) q = c * modeFun k f g q := fun c k f g q => by
    unfold modeFun; ring
  have hZ_mode : Z = fun q => ∑ p ∈ s, modeFun p.2 (As p) (Bs p) q := by
    funext q
    simp only [Z, s, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hZc_eq j hj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => (hmode_smul (r ^ j) k (A j k) (B j k) q).symm
  have hSmall' : SmallZ S.P lamf M0 M1 (fun q => ∑ p ∈ s, modeFun p.2 (As p) (Bs p) q) := by
    rwa [← hZ_mode]
  have hAs_cd : ∀ p ∈ s, SmoothBdd S.P (modeFun p.2 (As p) (Bs p)) := fun p hp m => by
    have hp1 : p.1 ∈ Finset.Icc 1 n := (Finset.mem_sigma.mp hp).1
    have hp2 : p.2 ∈ idx p.1 := (Finset.mem_sigma.mp hp).2
    obtain ⟨Cm, hCm⟩ := hAB_cd p.1 hp1 p.2 hp2 m
    refine ⟨|r ^ p.1| * Cm, ?_⟩
    have heq : modeFun p.2 (As p) (Bs p) = fun q => r ^ p.1 * modeFun p.2 (A p.1 p.2) (B p.1 p.2) q :=
      funext fun q => hmode_smul (r ^ p.1) p.2 (A p.1 p.2) (B p.1 p.2) q
    rw [heq]; exact CmLe_const_mul hlo hlt (r ^ p.1) hCm
  obtain ⟨hgraph_eq, hzero_mean⟩ := graphF_strip_eq_and_zero_mean ϱ hS hlam s (fun p => p.2) As Bs
    (fun p hp => hk_pos p.1 (Finset.mem_sigma.mp hp).1 p.2 (Finset.mem_sigma.mp hp).2)
    (fun p hp y => by simp only [As, hA_odd p.1 (Finset.mem_sigma.mp hp).1 p.2 (Finset.mem_sigma.mp hp).2 y]; ring)
    (fun p hp y => by simp only [Bs, hB_even p.1 (Finset.mem_sigma.mp hp).1 p.2 (Finset.mem_sigma.mp hp).2 y])
    hAs_cd
    (fun p hp => (hA_L2 p.1 (Finset.mem_sigma.mp hp).1 p.2 (Finset.mem_sigma.mp hp).2).const_mul (r ^ p.1))
    (fun p hp => (hB_L2 p.1 (Finset.mem_sigma.mp hp).1 p.2 (Finset.mem_sigma.mp hp).2).const_mul (r ^ p.1))
    hSmall'
  rw [← hZ_mode] at hgraph_eq hzero_mean
  refine ⟨fun a ha => ?_, hzero_mean⟩
  rw [hgraph_eq a ha]
  -- Step 1: Linear term
  have hlin : ∑ p ∈ s, flatL ϱ S.P lamf 0 (modeFun p.2 (As p) (Bs p)) a =
      ∑ j ∈ Finset.Icc 1 n, r ^ j * ∑ k ∈ idx j, flatL ϱ S.P lamf 0 (modeFun k (A j k) (B j k)) a := by
    simp only [s, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk =>
      flatL_modeFun_smul ϱ hS hlam (hk_pos j hj k hk) (r ^ j)
        (hA_odd j hj k hk) (hB_even j hj k hk) (hA_L2 j hj k hk) (hB_L2 j hj k hk) ha
  -- Step 2: Expand `deltaT` via `deltaT_eq_sum_add_rem`
  have hZx_cm : CmLe S.P 0 (fun q => deriv (fun x => Z (x, q.2)) q.1) M1 :=
    CmLe_deriv_x hlo hlt hSmall.bound1
  have hZx_meas : AEStronglyMeasurable (fun q => deriv (fun x => Z (x, q.2)) q.1) (volume.prod μE) :=
    (hZx_cm.1.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod hmeasE)).mono_measure
      (by rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict])
  have hZx_bdd : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → |deriv (fun x => Z (x, q.2)) q.1| ≤ M1 := fun q hq => by
    have := hZx_cm.2 0 le_rfl q ⟨trivial, hq⟩
    rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
  have h1_meas : AEStronglyMeasurable (fun _ : ℝ × ℝ => (1 : ℝ)) (volume.prod μE) :=
    aestronglyMeasurable_const
  have h1_bdd : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → |(1 : ℝ)| ≤ 1 := fun _ _ => by simp
  have hdT1 := deltaT_eq_sum_add_rem hP hlam hn hSmall hSmall.M1_nonneg hZx_meas hZx_bdd ha
  have hdT2 := deltaT_eq_sum_add_rem hP hlam hn hSmall zero_le_one h1_meas h1_bdd ha
  have hones : (fun q : ℝ × ℝ => S.P.p q.2 * (1 : ℝ)) = fun q => S.P.p q.2 := funext fun q => mul_one _
  rw [hones] at hdT2
  -- Step 3: `deriv (fun x => Z (x, y)) x = ∑ k ∈ Icc 1 n, r^k * deriv (fun x => Zc k (x, y)) x`
  have hZ_deriv_eq : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
      deriv (fun x => Z (x, q.2)) q.1 =
        ∑ k ∈ Finset.Icc 1 n, r ^ k * deriv (fun x => Zc k (x, q.2)) q.1 := fun q hq => by
    have hdiff : ∀ k ∈ Finset.Icc 1 n, DifferentiableAt ℝ (fun x => Zc k (x, q.2)) q.1 := fun k hk => by
      have hfd := ((hZc_cm k hk).1.differentiableOn (by simp)) q ⟨trivial, hq⟩
      have hline : HasDerivWithinAt (fun x : ℝ => (x, q.2)) (1, 0) univ q.1 :=
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)).hasDerivWithinAt
      have hcomp := hfd.hasFDerivWithinAt.comp_hasDerivWithinAt q.1 hline
        (fun x _ => (⟨trivial, hq⟩ : (x, q.2) ∈ (univ : Set ℝ) ×ˢ S.P.E))
      rw [hasDerivWithinAt_univ] at hcomp
      exact hcomp.differentiableAt
    have hsum : HasDerivAt (fun x => ∑ k ∈ Finset.Icc 1 n, r ^ k * Zc k (x, q.2))
        (∑ k ∈ Finset.Icc 1 n, r ^ k * deriv (fun x => Zc k (x, q.2)) q.1) q.1 :=
      HasDerivAt.fun_sum fun k hk => (hdiff k hk).hasDerivAt.const_mul (r ^ k)
    exact hsum.deriv
  have hZc_deriv_cm : ∀ k ∈ Finset.Icc 1 n,
      CmLe S.P 0 (fun q => deriv (fun x => Zc k (x, q.2)) q.1) (MZ k) := fun k hk =>
    CmLe_deriv_x hlo hlt (hZc_cm k hk)
  -- Step 4: Multilinear expansion of each `p ∈ Icc 1 n` term
  have hmulti_eq : ∀ p ∈ Finset.Icc 1 n,
      multiOpStrip S.P lamf p (fun _ => Z) (fun q => deriv (fun x => Z (x, q.2)) q.1) a -
        multiOpStrip S.P lamf p (fun _ => Z) (fun _ => 1) a * deriv (fun x => Z (x, a.2)) a.1 =
      ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n), ∑ k ∈ Finset.Icc 1 n,
        r ^ ((∑ i : Fin p, α i) + k) *
          (multiOpStrip S.P lamf p (fun i => Zc (α i)) (fun q => deriv (fun x => Zc k (x, q.2)) q.1) a -
            multiOpStrip S.P lamf p (fun i => Zc (α i)) (fun _ => 1) a *
              deriv (fun x => Zc k (x, a.2)) a.1) := fun p hp => by
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
    have hm1 : multiOpStrip S.P lamf p (fun _ => Z) (fun q => deriv (fun x => Z (x, q.2)) q.1) a =
        ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n), ∑ k ∈ Finset.Icc 1 n,
          r ^ ((∑ i : Fin p, α i) + k) *
            multiOpStrip S.P lamf p (fun i => Zc (α i)) (fun q => deriv (fun x => Zc k (x, q.2)) q.1) a := by
      have hcongr : multiOpStrip S.P lamf p (fun _ => Z) (fun q => deriv (fun x => Z (x, q.2)) q.1) a =
          multiOpStrip S.P lamf p (fun _ => Z) (fun q => ∑ k ∈ Finset.Icc 1 n, r ^ k * deriv (fun x => Zc k (x, q.2)) q.1) a := by
        unfold multiOpStrip
        refine MeasureTheory.setIntegral_congr_fun hmeasE fun y' hy' => ?_
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x' => ?_)
        dsimp only
        rw [hZ_deriv_eq (x', y') hy']
      rw [hcongr]
      exact multiOpStrip_sum hP hlam hp1 (Finset.Icc 1 n) (Finset.Icc 1 n) r
        Zc (fun k q => deriv (fun x => Zc k (x, q.2)) q.1) MZ MZ hMZ hMZ hZc_cm hZc_deriv_cm ha
    have hm2 : multiOpStrip S.P lamf p (fun _ => Z) (fun _ => 1) a =
        ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
          r ^ (∑ i : Fin p, α i) * multiOpStrip S.P lamf p (fun i => Zc (α i)) (fun _ => 1) a := by
      have h1_eq : (fun _ : ℝ × ℝ => (1 : ℝ)) = fun q => ∑ k ∈ ({0} : Finset ℕ), r ^ k * (1 : ℝ) := by
        funext q; simp
      have h1_cm : ∀ k ∈ ({0} : Finset ℕ), CmLe S.P 0 (fun _ : ℝ × ℝ => (1 : ℝ)) 1 := fun _ _ =>
        ⟨contDiffOn_const, fun i hi q _ => by
          rcases Nat.le_zero.mp hi with rfl; simp⟩
      have hms := multiOpStrip_sum hP hlam hp1 (Finset.Icc 1 n) {0} r
        Zc (fun _ _ => (1 : ℝ)) MZ (fun _ => 1) hMZ (fun _ _ => zero_le_one) hZc_cm h1_cm ha
      rw [← h1_eq] at hms
      simpa only [Finset.sum_singleton, add_zero] using hms
    rw [hm1, hm2, hZ_deriv_eq a ha, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add]; ring
  -- Step 5: Combine everything using `sum_regroup_degree`!
  rw [hlin, hdT1, hdT2]
  have halg : lamf * (((∑ p ∈ Finset.Icc 1 n, multiOpStrip S.P lamf p (fun _ => Z) (fun q => deriv (fun x => Z (x, q.2)) q.1) a) +
        remOpStrip S.P lamf n Z (fun q => deriv (fun x => Z (x, q.2)) q.1) a) -
      ((∑ p ∈ Finset.Icc 1 n, multiOpStrip S.P lamf p (fun _ => Z) (fun _ => 1) a) +
        remOpStrip S.P lamf n Z (fun _ => 1) a) * deriv (fun x => Z (x, a.2)) a.1) =
      lamf * (∑ p ∈ Finset.Icc 1 n,
        (multiOpStrip S.P lamf p (fun _ => Z) (fun q => deriv (fun x => Z (x, q.2)) q.1) a -
          multiOpStrip S.P lamf p (fun _ => Z) (fun _ => 1) a * deriv (fun x => Z (x, a.2)) a.1)) +
      stripRemTerm S.P lamf n Z a := by
    unfold stripRemTerm
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
  rw [halg]
  have hsum_eq : ∑ p ∈ Finset.Icc 1 n,
        (multiOpStrip S.P lamf p (fun _ => Z) (fun q => deriv (fun x => Z (x, q.2)) q.1) a -
          multiOpStrip S.P lamf p (fun _ => Z) (fun _ => 1) a * deriv (fun x => Z (x, a.2)) a.1) =
      ∑ p ∈ Finset.Icc 1 n,
        ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n), ∑ k ∈ Finset.Icc 1 n,
          r ^ ((∑ i : Fin p, α i) + k) *
            (multiOpStrip S.P lamf p (fun i => Zc (α i)) (fun q => deriv (fun x => Zc k (x, q.2)) q.1) a -
              multiOpStrip S.P lamf p (fun i => Zc (α i)) (fun _ => 1) a *
                deriv (fun x => Zc k (x, a.2)) a.1) :=
    Finset.sum_congr rfl fun p hp => hmulti_eq p hp
  rw [hsum_eq, sum_regroup_degree r]
  unfold stripForcing stripPolyTail
  rw [mul_add, Finset.mul_sum]
  have hterm_r : ∀ J ∈ Finset.Icc 2 n,
      lamf * (r ^ J * ∑ p ∈ Finset.Icc 1 (J - 1),
        ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 (J - 1)),
          ∑ k ∈ Finset.Icc 1 (J - 1),
            if (∑ i : Fin p, α i) + k = J then
              multiOpStrip S.P lamf p (fun i => Zc (α i)) (fun q => deriv (fun x => Zc k (x, q.2)) q.1) a -
                multiOpStrip S.P lamf p (fun i => Zc (α i)) (fun _ => 1) a *
                  deriv (fun x => Zc k (x, a.2)) a.1
            else 0) =
      r ^ J * (lamf * ∑ p ∈ Finset.Icc 1 (J - 1),
        ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 (J - 1)),
          ∑ k ∈ Finset.Icc 1 (J - 1),
            if (∑ i : Fin p, α i) + k = J then
              multiOpStrip S.P lamf p (fun i => Zc (α i)) (fun q => deriv (fun x => Zc k (x, q.2)) q.1) a -
                multiOpStrip S.P lamf p (fun i => Zc (α i)) (fun _ => 1) a *
                  deriv (fun x => Zc k (x, a.2)) a.1
            else 0) := fun J _ => by ring
  rw [Finset.sum_congr rfl hterm_r]; ring

/-- Symmetries and Fourier projection property of `stripForcing` at degree `J ≥ 2`. -/
lemma stripForcing_symm {P : Profile} (hP : P.IsStrip) {lam : ℝ} (hlam : 0 < lam)
    {J : ℕ} (hJ : 2 ≤ J) {Zc : ℕ → ℝ × ℝ → ℝ} {MZ : ℕ → ℝ}
    (hMZ : ∀ j, 1 ≤ j → j < J → 0 ≤ MZ j)
    (hZc_cm : ∀ j, 1 ≤ j → j < J → CmLe P 1 (Zc j) (MZ j))
    (hZc_odd : ∀ j, 1 ≤ j → j < J → OddGraph (Zc j))
    (hZc_per : ∀ j, 1 ≤ j → j < J → PerX 1 (Zc j))
    (hZc_half : ∀ j, 1 ≤ j → j < J → ∀ q : ℝ × ℝ, Zc j (q.1 + π, q.2) = (-1 : ℝ) ^ j * Zc j q)
    (hZc_tp : ∀ j, 1 ≤ j → j < J → IsTrigPolyX j (Zc j)) :
    OddGraph (stripForcing P lam Zc J) ∧
    PerX 1 (stripForcing P lam Zc J) ∧
    (∀ q : ℝ × ℝ, stripForcing P lam Zc J (q.1 + π, q.2) = (-1 : ℝ) ^ J * stripForcing P lam Zc J q) ∧
    (∀ a : ℝ × ℝ, a.2 ∈ P.E →
      stripForcing P lam Zc J a = fourierProj J (stripForcing P lam Zc J) a) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hderiv_even : ∀ j, 1 ≤ j → j < J → ∀ q : ℝ × ℝ,
      deriv (fun x => Zc j (x, (-q).2)) (-q).1 = deriv (fun x => Zc j (x, q.2)) q.1 := fun j hj1 hjJ q => by
    have hneg_fn : (fun x : ℝ => Zc j (x, -q.2)) = fun x => -Zc j (-x, q.2) := funext fun x => by
      have h1 := hZc_odd j hj1 hjJ (-x, q.2)
      simp only [Prod.neg_mk, neg_neg] at h1; exact h1
    have h1 : deriv (fun x : ℝ => Zc j (x, -q.2)) (-q.1) = deriv (-(fun x => Zc j (-x, q.2))) (-q.1) :=
      congrArg (fun f => deriv f (-q.1)) hneg_fn
    rw [Prod.snd_neg, Prod.fst_neg, h1, deriv.neg, deriv_comp_neg (f := fun x => Zc j (x, q.2))]
    simp
  have hderiv_per : ∀ j, 1 ≤ j → j < J → PerX 1 (fun q => deriv (fun x => Zc j (x, q.2)) q.1) := fun j hj1 hjJ q => by
    have hshift : (fun x : ℝ => Zc j (x + 2 * π * 1, q.2)) = fun x => Zc j (x, q.2) :=
      funext fun x => hZc_per j hj1 hjJ (x, q.2)
    have h1 := congrArg (fun f => deriv f q.1) hshift
    rw [deriv_comp_add_const (f := fun x => Zc j (x, q.2)) (2 * π * 1)] at h1
    exact h1
  have hderiv_half : ∀ j, 1 ≤ j → j < J → ∀ q : ℝ × ℝ,
      deriv (fun x => Zc j (x, q.2)) (q.1 + π) = (-1 : ℝ) ^ j * deriv (fun x => Zc j (x, q.2)) q.1 := fun j hj1 hjJ q => by
    have hshift : (fun x : ℝ => Zc j (x + π, q.2)) = fun x => (-1 : ℝ) ^ j * Zc j (x, q.2) :=
      funext fun x => hZc_half j hj1 hjJ (x, q.2)
    have h1 := congrArg (fun f => deriv f q.1) hshift
    rw [deriv_comp_add_const (f := fun x => Zc j (x, q.2)) π, deriv_const_mul_field] at h1
    exact h1
  have h1_cm : CmLe P 0 (fun _ : ℝ × ℝ => (1 : ℝ)) 1 :=
    ⟨contDiffOn_const, fun i hi _ _ => by rcases Nat.le_zero.mp hi with rfl; simp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- OddGraph
    intro a
    unfold stripForcing
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    refine congrArg (lam * ·) ?_
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hαi : ∀ i : Fin p, 1 ≤ α i ∧ α i < J := fun i => by
      have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hα i); exact ⟨this.1, by omega⟩
    have hk' : 1 ≤ k ∧ k < J := by have := Finset.mem_Icc.mp hk; exact ⟨this.1, by omega⟩
    split_ifs
    · have hm1 := oddGraph_multiOpStrip hP.φ_even (lam := lam)
        (fun i => hZc_odd (α i) (hαi i).1 (hαi i).2)
        (h := fun q => deriv (fun x => Zc k (x, q.2)) q.1) (hderiv_even k hk'.1 hk'.2) a
      have hm2 := oddGraph_multiOpStrip hP.φ_even (lam := lam)
        (fun i => hZc_odd (α i) (hαi i).1 (hαi i).2) (h := fun _ => (1 : ℝ)) (fun _ => rfl) a
      have hd := hderiv_even k hk'.1 hk'.2 a
      rw [hm1, hm2, hd]; ring
    · simp
  · -- PerX 1
    intro a
    unfold stripForcing
    refine congrArg (lam * ·) ?_
    refine Finset.sum_congr rfl fun p hp => ?_
    refine Finset.sum_congr rfl fun α hα => ?_
    refine Finset.sum_congr rfl fun k hk => ?_
    have hαi : ∀ i : Fin p, 1 ≤ α i ∧ α i < J := fun i => by
      have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hα i); exact ⟨this.1, by omega⟩
    have hk' : 1 ≤ k ∧ k < J := by have := Finset.mem_Icc.mp hk; exact ⟨this.1, by omega⟩
    split_ifs
    · have hm1 := perX_one_multiOpStrip (P := P) (lam := lam)
        (fun i => hZc_per (α i) (hαi i).1 (hαi i).2) (hderiv_per k hk'.1 hk'.2) a
      have hm2 := perX_one_multiOpStrip (P := P) (lam := lam)
        (fun i => hZc_per (α i) (hαi i).1 (hαi i).2) (h := fun _ => (1 : ℝ)) (fun _ => rfl) a
      have hd := hderiv_per k hk'.1 hk'.2 a
      dsimp only at hd
      rw [hm1, hm2, hd]
    · rfl
  · -- Half-period shift
    intro a
    unfold stripForcing
    rw [mul_left_comm]
    refine congrArg (lam * ·) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hαi : ∀ i : Fin p, 1 ≤ α i ∧ α i < J := fun i => by
      have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hα i); exact ⟨this.1, by omega⟩
    have hk' : 1 ≤ k ∧ k < J := by have := Finset.mem_Icc.mp hk; exact ⟨this.1, by omega⟩
    split_ifs with hdeg
    · have hm1 := half_shift_multiOpStrip (P := P) (lam := lam)
        (fun i => hZc_half (α i) (hαi i).1 (hαi i).2)
        (h := fun q => deriv (fun x => Zc k (x, q.2)) q.1) (hderiv_half k hk'.1 hk'.2) a
      have hm2 := half_shift_multiOpStrip (P := P) (lam := lam) (k := 0)
        (fun i => hZc_half (α i) (hαi i).1 (hαi i).2) (h := fun _ => (1 : ℝ)) (fun q => by simp) a
      have hd := hderiv_half k hk'.1 hk'.2 a
      rw [hm1, hm2, hd, hdeg, add_zero, ← hdeg, pow_add]; ring
    · ring
  · -- `stripForcing = fourierProj J stripForcing` on `P.E`
    intro a ha
    let G : ℝ × ℝ → ℝ := fun q =>
      lam * ∑ p ∈ Finset.Icc 1 (J - 1),
        ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 (J - 1)),
          ∑ k ∈ Finset.Icc 1 (J - 1),
            if (∑ i : Fin p, α i) + k = J then
              fourierProj J (multiOpStrip P lam p (fun i => Zc (α i)) (fun q' => deriv (fun x => Zc k (x, q'.2)) q'.1)) q -
                fourierProj (∑ i : Fin p, α i) (multiOpStrip P lam p (fun i => Zc (α i)) (fun _ => 1)) q *
                  deriv (fun x => Zc k (x, q.2)) q.1
            else 0
    have hG_tp : IsTrigPolyX J G := by
      refine IsTrigPolyX.const_mul lam ?_
      refine IsTrigPolyX.sum _ _ _ fun p _ => ?_
      refine IsTrigPolyX.sum _ _ _ fun α _ => ?_
      refine IsTrigPolyX.sum _ _ _ fun k hk => ?_
      have hk' : 1 ≤ k ∧ k < J := by have := Finset.mem_Icc.mp hk; exact ⟨this.1, by omega⟩
      split_ifs with hdeg
      · refine (fourierProj_isTrigPolyX J _).sub ?_
        have hmul := (fourierProj_isTrigPolyX (∑ i : Fin p, α i)
          (multiOpStrip P lam p (fun i => Zc (α i)) (fun _ => 1))).mul (hZc_tp k hk'.1 hk'.2).deriv_x
        rwa [hdeg] at hmul
      · exact IsTrigPolyX.zero J
    have hG_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → stripForcing P lam Zc J q = G q := fun q hq => by
      unfold stripForcing
      dsimp only [G]
      refine congrArg (lam * ·) ?_
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
      refine Finset.sum_congr rfl fun α hα => ?_
      refine Finset.sum_congr rfl fun k hk => ?_
      have hαi : ∀ i : Fin p, 1 ≤ α i ∧ α i < J := fun i => by
        have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hα i); exact ⟨this.1, by omega⟩
      have hk' : 1 ≤ k ∧ k < J := by have := Finset.mem_Icc.mp hk; exact ⟨this.1, by omega⟩
      split_ifs with hdeg
      · have hm1 := multiOpStrip_eq_fourierProj hP hlam hp1
          (fun i => hMZ (α i) (hαi i).1 (hαi i).2) (hMZ k hk'.1 hk'.2)
          (fun i => hZc_cm (α i) (hαi i).1 (hαi i).2) (CmLe_deriv_x hlo hlt (hZc_cm k hk'.1 hk'.2))
          (fun i => hZc_tp (α i) (hαi i).1 (hαi i).2) (hZc_tp k hk'.1 hk'.2).deriv_x hq
        rw [hdeg] at hm1
        have hm2 := multiOpStrip_eq_fourierProj hP hlam hp1
          (fun i => hMZ (α i) (hαi i).1 (hαi i).2) zero_le_one
          (fun i => hZc_cm (α i) (hαi i).1 (hαi i).2) h1_cm
          (fun i => hZc_tp (α i) (hαi i).1 (hαi i).2) (IsTrigPolyX.const_y (fun _ => 1)) hq
        rw [add_zero] at hm2
        rw [hm1, hm2]
      · rfl
    have hproj_eq : fourierProj J (stripForcing P lam Zc J) a = fourierProj J G a := by
      unfold fourierProj fourierCosCoeff fourierSinCoeff
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc : ∫ x in (0 : ℝ)..(2 * π), stripForcing P lam Zc J (x, a.2) * cos ((k : ℝ) * x) =
          ∫ x in (0 : ℝ)..(2 * π), G (x, a.2) * cos ((k : ℝ) * x) :=
        intervalIntegral.integral_congr fun x _ => by rw [hG_eq (x, a.2) ha]
      have hs : ∫ x in (0 : ℝ)..(2 * π), stripForcing P lam Zc J (x, a.2) * sin ((k : ℝ) * x) =
          ∫ x in (0 : ℝ)..(2 * π), G (x, a.2) * sin ((k : ℝ) * x) :=
        intervalIntegral.integral_congr fun x _ => by rw [hG_eq (x, a.2) ha]
      rw [hc, hs]
    rw [hG_eq a ha, hproj_eq, IsTrigPolyX_eq_fourierProj hG_tp a]

/-- `CmLe` bound on `stripForcing` with exact `(L^12)^(2 * ((J - 2) / 2))` exponent. -/
theorem stripForcing_CmLe {P : Profile} (hP : P.IsStrip) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₁₂ : lam₁ ≤ lam₂) (J m : ℕ) (hJ : 2 ≤ J) :
    ∃ Cf : ℝ, 0 < Cf ∧
      ∀ {lam L : ℝ} (_hlam1 : lam₁ ≤ lam) (_hlam2 : lam ≤ lam₂) (_hL : 1 ≤ L)
        {Zc : ℕ → ℝ × ℝ → ℝ} {B : ℝ} (_hB : 0 ≤ B),
        (∀ j, 1 ≤ j → j < J →
          CmLe P (m + 1) (Zc j) (B * (L ^ 12) ^ (2 * ((j - 1) / 2)))) →
        CmLe P m (stripForcing P lam Zc J) (Cf * (1 + B) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2))) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hlam₂_pos : 0 < lam₂ := lt_of_lt_of_le hlam₁ hlam₁₂
  -- Choose uniform `CmLe_multiOpStrip` constant for `1 ≤ p ≤ J - 1`
  have hC_ex : ∀ p : ℕ, 1 ≤ p → ∃ Cp : ℝ, 0 < Cp ∧
      ∀ {lam : ℝ}, lam₁ ≤ lam → lam ≤ lam₂ →
        ∀ {fs : Fin p → ℝ × ℝ → ℝ} {Mfs : Fin p → ℝ} {h : ℝ × ℝ → ℝ} {Mh : ℝ},
          (∀ i, 0 ≤ Mfs i) → 0 ≤ Mh →
          (∀ i, CmLe P (m + 1) (fs i) (Mfs i)) → CmLe P m h Mh →
          CmLe P m (multiOpStrip P lam p fs h) (Cp * (∏ i, Mfs i) * Mh) := fun p hp =>
    CmLe_multiOpStrip hP hlam₁ hlam₁₂ hp m
  choose Cp hCp_pos hCp using fun p : {p : ℕ // 1 ≤ p} => hC_ex p.1 p.2
  set Cmax : ℝ := ∑ p ∈ Finset.Icc 1 (J - 1), if hp : 1 ≤ p then Cp ⟨p, hp⟩ else 0
  have hCmax_nn : 0 ≤ Cmax := Finset.sum_nonneg fun p _ => by
    split_ifs with hp
    · exact (hCp_pos ⟨p, hp⟩).le
    · exact le_rfl
  set Ntot : ℝ := ∑ p ∈ Finset.Icc 1 (J - 1),
    ∑ _α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 (J - 1)),
      ∑ _k ∈ Finset.Icc 1 (J - 1), (1 : ℝ)
  have hNtot_nn : 0 ≤ Ntot := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => zero_le_one
  set Cf : ℝ := lam₂ * (Ntot + 1) * (Cmax + 2 ^ m * Cmax + 1)
  refine ⟨Cf, by positivity, fun {lam L} hlam1 hlam2 hL {Zc B} hB hZc => ?_⟩
  have hlam : 0 < lam := lt_of_lt_of_le hlam₁ hlam1
  have hL12_ge1 : (1 : ℝ) ≤ L ^ 12 := one_le_pow₀ hL
  have h1_cm : CmLe P m (fun _ : ℝ × ℝ => (1 : ℝ)) 1 :=
    ⟨contDiffOn_const, fun i _ _ _ => by
      rcases i with _ | i
      · simp
      · rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero i)]; simp⟩
  have hterm : ∀ p ∈ Finset.Icc 1 (J - 1),
      ∀ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 (J - 1)),
      ∀ k ∈ Finset.Icc 1 (J - 1),
        CmLe P m (fun a => if (∑ i : Fin p, α i) + k = J then
            multiOpStrip P lam p (fun i => Zc (α i)) (fun q => deriv (fun x => Zc k (x, q.2)) q.1) a -
              multiOpStrip P lam p (fun i => Zc (α i)) (fun _ => 1) a *
                deriv (fun x => Zc k (x, a.2)) a.1
          else 0) ((Cmax + 2 ^ m * Cmax + 1) * (1 + B) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2))) := by
    intro p hp α hα k hk
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
    have hαi : ∀ i : Fin p, 1 ≤ α i ∧ α i < J := fun i => by
      have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hα i); exact ⟨this.1, by omega⟩
    have hk' : 1 ≤ k ∧ k < J := by have := Finset.mem_Icc.mp hk; exact ⟨this.1, by omega⟩
    by_cases hdeg : (∑ i : Fin p, α i) + k = J
    · simp only [hdeg, ↓reduceIte]
      let Mfs : Fin p → ℝ := fun i => B * (L ^ 12) ^ (2 * ((α i - 1) / 2))
      set Mk : ℝ := B * (L ^ 12) ^ (2 * ((k - 1) / 2))
      have hMfs_nn : ∀ i, 0 ≤ Mfs i := fun i => by dsimp only [Mfs]; positivity
      have hMk_nn : 0 ≤ Mk := by positivity
      have hm1 := hCp ⟨p, hp1⟩ hlam1 hlam2 hMfs_nn hMk_nn
        (fun i => hZc (α i) (hαi i).1 (hαi i).2)
        (CmLe_deriv_x hlo hlt (hZc k hk'.1 hk'.2))
      have hm2 := hCp ⟨p, hp1⟩ hlam1 hlam2 hMfs_nn zero_le_one
        (fun i => hZc (α i) (hαi i).1 (hαi i).2) h1_cm
      have hm2_mul := CmLe_mul hlo hlt
        (mul_nonneg (mul_nonneg (hCp_pos ⟨p, hp1⟩).le (Finset.prod_nonneg fun i _ => hMfs_nn i)) zero_le_one)
        hMk_nn hm2 (CmLe_deriv_x hlo hlt (hZc k hk'.1 hk'.2))
      have hsub := CmLe_sub hlo hlt hm1 hm2_mul
      -- Compare exponent and constant!
      have hexp : (∑ i : Fin p, 2 * ((α i - 1) / 2)) + 2 * ((k - 1) / 2) ≤ 2 * ((J - 2) / 2) := by
        have hsum_fl := WaveInvert.sum_floor_half_le (Finset.univ : Finset (Fin p)) α (fun i _ => (hαi i).1)
        simp only [Finset.card_univ, Fintype.card_fin] at hsum_fl
        rw [← Finset.mul_sum]
        have h2a : 2 * (((∑ i : Fin p, α i) - p) / 2) ≤ (∑ i : Fin p, α i) - p := Nat.mul_div_le _ 2
        have h2k : 2 * ((k - 1) / 2) ≤ k - 1 := Nat.mul_div_le _ 2
        have hsum_ge : p ≤ ∑ i : Fin p, α i := by
          calc p = ∑ _i : Fin p, 1 := by simp
            _ ≤ ∑ i : Fin p, α i := Finset.sum_le_sum fun i _ => (hαi i).1
        omega
      have hprod_eq : (∏ i : Fin p, Mfs i) * Mk =
          B ^ (p + 1) * (L ^ 12) ^ ((∑ i : Fin p, 2 * ((α i - 1) / 2)) + 2 * ((k - 1) / 2)) := by
        dsimp only [Mfs, Mk]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_pow_eq_pow_sum, pow_succ, pow_add]; ring
      have hp1_le_J : p + 1 ≤ J := by
        have hsum_ge : p ≤ ∑ i : Fin p, α i := by
          calc p = ∑ _i : Fin p, 1 := by simp
            _ ≤ ∑ i : Fin p, α i := Finset.sum_le_sum fun i _ => (hαi i).1
        omega
      have hB_pow : B ^ (p + 1) ≤ (1 + B) ^ J := by
        calc B ^ (p + 1) ≤ (1 + B) ^ (p + 1) := pow_le_pow_left₀ hB (by linarith) _
          _ ≤ (1 + B) ^ J := pow_le_pow_right₀ (by linarith) hp1_le_J
      have hL_pow : (L ^ 12) ^ ((∑ i : Fin p, 2 * ((α i - 1) / 2)) + 2 * ((k - 1) / 2)) ≤
          (L ^ 12) ^ (2 * ((J - 2) / 2)) :=
        pow_le_pow_right₀ hL12_ge1 hexp
      have hCp_le : Cp ⟨p, hp1⟩ ≤ Cmax := by
        have hmem : p ∈ Finset.Icc 1 (J - 1) := hp
        have h1 := Finset.single_le_sum (f := fun q => if hq : 1 ≤ q then Cp ⟨q, hq⟩ else 0)
          (fun q _ => by split_ifs with hq; exact (hCp_pos ⟨q, hq⟩).le; exact le_rfl) hmem
        simpa only [hp1, ↓reduceDIte] using h1
      refine CmLe_mono ?_ hsub
      have hrew : Cp ⟨p, hp1⟩ * (∏ i : Fin p, Mfs i) * Mk +
          2 ^ m * (Cp ⟨p, hp1⟩ * (∏ i : Fin p, Mfs i) * 1) * Mk =
          (Cp ⟨p, hp1⟩ + 2 ^ m * Cp ⟨p, hp1⟩) * ((∏ i : Fin p, Mfs i) * Mk) := by ring
      rw [hrew, hprod_eq]
      have hC_le : Cp ⟨p, hp1⟩ + 2 ^ m * Cp ⟨p, hp1⟩ ≤ Cmax + 2 ^ m * Cmax + 1 := by
        have : 2 ^ m * Cp ⟨p, hp1⟩ ≤ 2 ^ m * Cmax :=
          mul_le_mul_of_nonneg_left hCp_le (by positivity)
        linarith
      calc (Cp ⟨p, hp1⟩ + 2 ^ m * Cp ⟨p, hp1⟩) *
            (B ^ (p + 1) * (L ^ 12) ^ ((∑ i : Fin p, 2 * ((α i - 1) / 2)) + 2 * ((k - 1) / 2)))
          ≤ (Cmax + 2 ^ m * Cmax + 1) * ((1 + B) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2))) :=
            mul_le_mul hC_le (mul_le_mul hB_pow hL_pow (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = (Cmax + 2 ^ m * Cmax + 1) * (1 + B) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2)) := by ring
    · simp only [hdeg, ↓reduceIte]
      exact CmLe_zero m (by positivity)
  have hsum := CmLe_sum hlo hlt (Finset.Icc 1 (J - 1)) _ _ fun p hp =>
    CmLe_sum hlo hlt (Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 (J - 1))) _ _ fun α hα =>
      CmLe_sum hlo hlt (Finset.Icc 1 (J - 1)) _ _ fun k hk => hterm p hp α hα k hk
  have hscaled := CmLe_const_mul hlo hlt lam hsum
  refine CmLe_mono ?_ hscaled
  rw [abs_of_pos hlam]
  have hsum_eq : (∑ p ∈ Finset.Icc 1 (J - 1),
      ∑ _α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 (J - 1)),
        ∑ _k ∈ Finset.Icc 1 (J - 1),
          (Cmax + 2 ^ m * Cmax + 1) * (1 + B) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2))) =
      Ntot * ((Cmax + 2 ^ m * Cmax + 1) * (1 + B) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2))) := by
    simp only [Ntot, Finset.sum_mul, one_mul]
  rw [hsum_eq]
  calc lam * (Ntot * ((Cmax + 2 ^ m * Cmax + 1) * (1 + B) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2))))
      ≤ lam₂ * ((Ntot + 1) * ((Cmax + 2 ^ m * Cmax + 1) * (1 + B) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2)))) := by
        refine mul_le_mul hlam2 (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          (by positivity) hlam₂_pos.le
    _ = Cf * (1 + B) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2)) := by simp only [Cf]; ring

/-- `CmLe` bounds on `stripPolyTail` and `stripRemTerm` for `0 < r ≤ (L^22)⁻¹` (and `1 ≤ L`):
both are `≤ C * r * (L^(10 * n))⁻¹`! -/
theorem strip_tail_rem_CmLe {P : Profile} (hP : P.IsStrip) {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₁₂ : lam₁ ≤ lam₂) (n m : ℕ) (hn : 1 ≤ n) :
    ∃ Ct Cr : ℝ, 0 < Ct ∧ 0 < Cr ∧
      ∀ {lam L r B : ℝ}, lam₁ ≤ lam → lam ≤ lam₂ → 1 ≤ L → 0 < r → r ≤ (L ^ 22)⁻¹ → 0 ≤ B →
        ∀ {Zc : ℕ → ℝ × ℝ → ℝ},
          (∀ j ∈ Finset.Icc 1 n, CmLe P (m + 1) (Zc j) (B * (L ^ 12) ^ (2 * ((j - 1) / 2)))) →
          CmLe P m (stripPolyTail P lam n Zc r)
            (Ct * (1 + B) ^ (n + 1) * r * (L ^ (10 * n))⁻¹) ∧
          (∀ {M0 M1 : ℝ}, SmallZ P lam M0 M1 (fun q => ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q) →
            CmLe P m (stripRemTerm P lam n (fun q => ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q))
              (Cr * (1 + B) ^ (n + m + 2) * r ^ (n + 2))) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hlam₂_pos : 0 < lam₂ := lt_of_lt_of_le hlam₁ hlam₁₂
  -- Uniform `multiOpStrip` constant for `1 ≤ p ≤ n`
  have hC_ex : ∀ p : ℕ, 1 ≤ p → ∃ Cp : ℝ, 0 < Cp ∧
      ∀ {lam : ℝ}, lam₁ ≤ lam → lam ≤ lam₂ →
        ∀ {fs : Fin p → ℝ × ℝ → ℝ} {Mfs : Fin p → ℝ} {h : ℝ × ℝ → ℝ} {Mh : ℝ},
          (∀ i, 0 ≤ Mfs i) → 0 ≤ Mh →
          (∀ i, CmLe P (m + 1) (fs i) (Mfs i)) → CmLe P m h Mh →
          CmLe P m (multiOpStrip P lam p fs h) (Cp * (∏ i, Mfs i) * Mh) := fun p hp =>
    CmLe_multiOpStrip hP hlam₁ hlam₁₂ hp m
  choose Cp hCp_pos hCp using fun p : {p : ℕ // 1 ≤ p} => hC_ex p.1 p.2
  set Cmax : ℝ := ∑ p ∈ Finset.Icc 1 n, if hp : 1 ≤ p then Cp ⟨p, hp⟩ else 0
  have hCmax_nn : 0 ≤ Cmax := Finset.sum_nonneg fun p _ => by
    split_ifs with hp
    · exact (hCp_pos ⟨p, hp⟩).le
    · exact le_rfl
  set Ntot : ℝ := ∑ p ∈ Finset.Icc 1 n,
    ∑ _α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
      ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ)
  have hNtot_nn : 0 ≤ Ntot := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => zero_le_one
  set Ct : ℝ := lam₂ * (Ntot + 1) * (Cmax + 2 ^ m * Cmax + 1)
  -- Uniform `remOpStrip` constant
  obtain ⟨Crem, hCrem_pos, hCrem⟩ := CmLe_remOpStrip hP hlam₁ hlam₁₂ hn m
  set Cr : ℝ := lam₂ * (Crem + 2 ^ m * Crem) * ((n : ℝ) + 1) ^ (n + m + 2)
  refine ⟨Ct, Cr, by positivity, by positivity,
    fun {lam L r B} hlam1 hlam2 hL hr0 hr_le hB {Zc} hZc => ?_⟩
  have hlam : 0 < lam := lt_of_lt_of_le hlam₁ hlam1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hL12_ge1 : (1 : ℝ) ≤ L ^ 12 := one_le_pow₀ hL
  have hrL12 : r * L ^ 12 ≤ (L ^ 10)⁻¹ := by
    calc r * L ^ 12 ≤ (L ^ 22)⁻¹ * L ^ 12 := mul_le_mul_of_nonneg_right hr_le (by positivity)
      _ = (L ^ 10)⁻¹ := by
          have : L ^ 22 = L ^ 10 * L ^ 12 := by rw [← pow_add]
          rw [this, mul_inv]; field_simp [hL_pos.ne']
  have hrL12_le1 : r * L ^ 12 ≤ 1 := hrL12.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hL))
  have hr_le1 : r ≤ 1 := hr_le.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hL))
  have h1_cm : CmLe P m (fun _ : ℝ × ℝ => (1 : ℝ)) 1 :=
    ⟨contDiffOn_const, fun i _ _ _ => by
      rcases i with _ | i
      · simp
      · rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero i)]; simp⟩
  constructor
  · -- Part 1: `stripPolyTail`
    have hterm : ∀ p ∈ Finset.Icc 1 n,
        ∀ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
        ∀ k ∈ Finset.Icc 1 n,
          CmLe P m (fun a => if n < (∑ i : Fin p, α i) + k then
              r ^ ((∑ i : Fin p, α i) + k) *
                (multiOpStrip P lam p (fun i => Zc (α i)) (fun q => deriv (fun x => Zc k (x, q.2)) q.1) a -
                  multiOpStrip P lam p (fun i => Zc (α i)) (fun _ => 1) a *
                    deriv (fun x => Zc k (x, a.2)) a.1)
            else 0) ((Cmax + 2 ^ m * Cmax + 1) * (1 + B) ^ (n + 1) * r * (L ^ (10 * n))⁻¹) := by
      intro p hp α hα k hk
      have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
      have hpn : p ≤ n := (Finset.mem_Icc.mp hp).2
      have hαi : ∀ i : Fin p, α i ∈ Finset.Icc 1 n := fun i => Fintype.mem_piFinset.mp hα i
      by_cases hgt : n < (∑ i : Fin p, α i) + k
      · simp only [hgt, ↓reduceIte]
        set d : ℕ := (∑ i : Fin p, α i) + k
        let Mfs : Fin p → ℝ := fun i => B * (L ^ 12) ^ (2 * ((α i - 1) / 2))
        set Mk : ℝ := B * (L ^ 12) ^ (2 * ((k - 1) / 2))
        have hMfs_nn : ∀ i, 0 ≤ Mfs i := fun i => by dsimp only [Mfs]; positivity
        have hMk_nn : 0 ≤ Mk := by positivity
        have hm1 := hCp ⟨p, hp1⟩ hlam1 hlam2 hMfs_nn hMk_nn
          (fun i => hZc (α i) (hαi i)) (CmLe_deriv_x hlo hlt (hZc k hk))
        have hm2 := hCp ⟨p, hp1⟩ hlam1 hlam2 hMfs_nn zero_le_one
          (fun i => hZc (α i) (hαi i)) h1_cm
        have hm2_mul := CmLe_mul hlo hlt
          (mul_nonneg (mul_nonneg (hCp_pos ⟨p, hp1⟩).le (Finset.prod_nonneg fun i _ => hMfs_nn i)) zero_le_one)
          hMk_nn hm2 (CmLe_deriv_x hlo hlt (hZc k hk))
        have hsub := CmLe_const_mul hlo hlt (r ^ d) (CmLe_sub hlo hlt hm1 hm2_mul)
        -- Exponent: `2 * ∑ (α i - 1)/2 + 2 * (k - 1)/2 ≤ d - 1`
        have hexp : (∑ i : Fin p, 2 * ((α i - 1) / 2)) + 2 * ((k - 1) / 2) ≤ d - 1 := by
          have hsum_fl := WaveInvert.sum_floor_half_le (Finset.univ : Finset (Fin p)) α
            (fun i _ => (Finset.mem_Icc.mp (hαi i)).1)
          simp only [Finset.card_univ, Fintype.card_fin] at hsum_fl
          rw [← Finset.mul_sum]
          have h2a : 2 * (((∑ i : Fin p, α i) - p) / 2) ≤ (∑ i : Fin p, α i) - p := Nat.mul_div_le _ 2
          have h2k : 2 * ((k - 1) / 2) ≤ k - 1 := Nat.mul_div_le _ 2
          have hsum_ge : p ≤ ∑ i : Fin p, α i := by
            calc p = ∑ _i : Fin p, 1 := by simp
              _ ≤ ∑ i : Fin p, α i := Finset.sum_le_sum fun i _ => (Finset.mem_Icc.mp (hαi i)).1
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          omega
        have hr_L : r ^ d * (L ^ 12) ^ ((∑ i : Fin p, 2 * ((α i - 1) / 2)) + 2 * ((k - 1) / 2)) ≤
            r * (L ^ (10 * n))⁻¹ := by
          have hd1 : 1 ≤ d := by omega
          have hd_sub : d - 1 ≥ n := by omega
          calc r ^ d * (L ^ 12) ^ ((∑ i : Fin p, 2 * ((α i - 1) / 2)) + 2 * ((k - 1) / 2))
              ≤ r ^ d * (L ^ 12) ^ (d - 1) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL12_ge1 hexp) (pow_nonneg hr0.le _)
            _ = r * (r * L ^ 12) ^ (d - 1) := by
                rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hd1]
            _ ≤ r * (r * L ^ 12) ^ n :=
                mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hrL12_le1 hd_sub) hr0.le
            _ ≤ r * ((L ^ 10)⁻¹) ^ n :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrL12 n) hr0.le
            _ = r * (L ^ (10 * n))⁻¹ := by rw [inv_pow, ← pow_mul]
        have hprod_eq : (∏ i : Fin p, Mfs i) * Mk =
            B ^ (p + 1) * (L ^ 12) ^ ((∑ i : Fin p, 2 * ((α i - 1) / 2)) + 2 * ((k - 1) / 2)) := by
          dsimp only [Mfs, Mk]
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Finset.prod_pow_eq_pow_sum, pow_succ, pow_add]; ring
        have hB_pow : B ^ (p + 1) ≤ (1 + B) ^ (n + 1) :=
          (pow_le_pow_left₀ hB (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))
        have hCp_le : Cp ⟨p, hp1⟩ ≤ Cmax := by
          have h1 := Finset.single_le_sum (f := fun q => if hq : 1 ≤ q then Cp ⟨q, hq⟩ else 0)
            (fun q _ => by split_ifs with hq; exact (hCp_pos ⟨q, hq⟩).le; exact le_rfl) hp
          simpa only [hp1, ↓reduceDIte] using h1
        refine CmLe_mono ?_ hsub
        rw [abs_of_pos (pow_pos hr0 d)]
        have hrew : r ^ d * (Cp ⟨p, hp1⟩ * (∏ i : Fin p, Mfs i) * Mk +
            2 ^ m * (Cp ⟨p, hp1⟩ * (∏ i : Fin p, Mfs i) * 1) * Mk) =
            (Cp ⟨p, hp1⟩ + 2 ^ m * Cp ⟨p, hp1⟩) * B ^ (p + 1) *
              (r ^ d * (L ^ 12) ^ ((∑ i : Fin p, 2 * ((α i - 1) / 2)) + 2 * ((k - 1) / 2))) := by
          rw [show Cp ⟨p, hp1⟩ * (∏ i : Fin p, Mfs i) * Mk +
              2 ^ m * (Cp ⟨p, hp1⟩ * (∏ i : Fin p, Mfs i) * 1) * Mk =
              (Cp ⟨p, hp1⟩ + 2 ^ m * Cp ⟨p, hp1⟩) * ((∏ i : Fin p, Mfs i) * Mk) by ring, hprod_eq]; ring
        rw [hrew]
        have hC_le : Cp ⟨p, hp1⟩ + 2 ^ m * Cp ⟨p, hp1⟩ ≤ Cmax + 2 ^ m * Cmax + 1 := by
          have : 2 ^ m * Cp ⟨p, hp1⟩ ≤ 2 ^ m * Cmax := mul_le_mul_of_nonneg_left hCp_le (by positivity)
          linarith
        calc (Cp ⟨p, hp1⟩ + 2 ^ m * Cp ⟨p, hp1⟩) * B ^ (p + 1) *
              (r ^ d * (L ^ 12) ^ ((∑ i : Fin p, 2 * ((α i - 1) / 2)) + 2 * ((k - 1) / 2)))
            ≤ ((Cmax + 2 ^ m * Cmax + 1) * (1 + B) ^ (n + 1)) * (r * (L ^ (10 * n))⁻¹) :=
              mul_le_mul (mul_le_mul hC_le hB_pow (by positivity) (by positivity))
                hr_L (by positivity) (by positivity)
          _ = (Cmax + 2 ^ m * Cmax + 1) * (1 + B) ^ (n + 1) * r * (L ^ (10 * n))⁻¹ := by ring
      · simp only [hgt, ↓reduceIte]
        exact CmLe_zero m (by positivity)
    have hsum := CmLe_sum hlo hlt (Finset.Icc 1 n) _ _ fun p hp =>
      CmLe_sum hlo hlt (Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n)) _ _ fun α hα =>
        CmLe_sum hlo hlt (Finset.Icc 1 n) _ _ fun k hk => hterm p hp α hα k hk
    have hscaled := CmLe_const_mul hlo hlt lam hsum
    refine CmLe_mono ?_ hscaled
    rw [abs_of_pos hlam]
    have hsum_eq : (∑ p ∈ Finset.Icc 1 n,
        ∑ _α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
          ∑ _k ∈ Finset.Icc 1 n,
            (Cmax + 2 ^ m * Cmax + 1) * (1 + B) ^ (n + 1) * r * (L ^ (10 * n))⁻¹) =
        Ntot * ((Cmax + 2 ^ m * Cmax + 1) * (1 + B) ^ (n + 1) * r * (L ^ (10 * n))⁻¹) := by
      simp only [Ntot, Finset.sum_mul, one_mul]
    rw [hsum_eq]
    calc lam * (Ntot * ((Cmax + 2 ^ m * Cmax + 1) * (1 + B) ^ (n + 1) * r * (L ^ (10 * n))⁻¹))
        ≤ lam₂ * ((Ntot + 1) * ((Cmax + 2 ^ m * Cmax + 1) * (1 + B) ^ (n + 1) * r * (L ^ (10 * n))⁻¹)) :=
          mul_le_mul hlam2 (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
            (by positivity) hlam₂_pos.le
      _ = Ct * (1 + B) ^ (n + 1) * r * (L ^ (10 * n))⁻¹ := by simp only [Ct]; ring
  · -- Part 2: `stripRemTerm`
    intro M0 M1 hSmall
    set Z : ℝ × ℝ → ℝ := fun q => ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q
    -- Note `CmLe P (m + 1) Z (((n : ℝ) * B) * r)` because `r^j * (L^12)^(2 * ((j - 1) / 2)) ≤ r`!
    have hZ_term : ∀ j ∈ Finset.Icc 1 n, CmLe P (m + 1) (fun q => r ^ j * Zc j q) (B * r) := fun j hj => by
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have h1 := CmLe_const_mul hlo hlt (r ^ j) (hZc j hj)
      refine CmLe_mono ?_ h1
      rw [abs_of_pos (pow_pos hr0 j)]
      have hexp : 2 * ((j - 1) / 2) ≤ j - 1 := Nat.mul_div_le (j - 1) 2
      have hpow : r ^ j * (L ^ 12) ^ (2 * ((j - 1) / 2)) ≤ r := by
        calc r ^ j * (L ^ 12) ^ (2 * ((j - 1) / 2))
            ≤ r ^ j * (L ^ 12) ^ (j - 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL12_ge1 hexp) (pow_nonneg hr0.le _)
          _ = r * (r * L ^ 12) ^ (j - 1) := by
              rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hj1]
          _ ≤ r * 1 ^ (j - 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrL12_le1 _) hr0.le
          _ = r := by rw [one_pow, mul_one]
      calc r ^ j * (B * (L ^ 12) ^ (2 * ((j - 1) / 2)))
          = B * (r ^ j * (L ^ 12) ^ (2 * ((j - 1) / 2))) := by ring
        _ ≤ B * r := mul_le_mul_of_nonneg_left hpow hB
    set MZ : ℝ := (n : ℝ) * B * r
    have hMZ_nn : 0 ≤ MZ := by positivity
    have hZ_cm : CmLe P (m + 1) Z MZ := by
      have hsum := CmLe_sum hlo hlt (Finset.Icc 1 n) (fun j q => r ^ j * Zc j q) (fun _ => B * r) hZ_term
      refine CmLe_mono ?_ hsum
      have hcard : ∑ _j ∈ Finset.Icc 1 n, (B * r) = (n : ℝ) * (B * r) := by
        simp [Finset.sum_const, Nat.card_Icc]
      rw [hcard]; dsimp only [MZ]; exact le_of_eq (by ring)
    have hMZ_le : MZ ≤ ((n : ℝ) + 1) * (1 + B) * r := by
      dsimp only [MZ]
      nlinarith [mul_nonneg hB hr0.le, hr0]
    have h1_MZ : 1 + MZ ≤ ((n : ℝ) + 1) * (1 + B) := by
      dsimp only [MZ]
      have hBr : B * r ≤ B * 1 := mul_le_mul_of_nonneg_left hr_le1 hB
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hrem1 := hCrem hlam1 hlam2 hSmall hMZ_nn hMZ_nn hZ_cm (CmLe_deriv_x hlo hlt hZ_cm)
    have hrem2 := hCrem hlam1 hlam2 hSmall hMZ_nn zero_le_one hZ_cm h1_cm
    have hrem2_mul := CmLe_mul hlo hlt (by positivity) hMZ_nn hrem2 (CmLe_deriv_x hlo hlt hZ_cm)
    have hsub := CmLe_const_mul hlo hlt lam (CmLe_sub hlo hlt hrem1 hrem2_mul)
    refine CmLe_mono ?_ hsub
    rw [abs_of_pos hlam]
    have hrew : lam * (Crem * MZ ^ (n + 1) * (1 + MZ) ^ m * MZ +
        2 ^ m * (Crem * MZ ^ (n + 1) * (1 + MZ) ^ m * 1) * MZ) =
        lam * (Crem + 2 ^ m * Crem) * MZ ^ (n + 2) * (1 + MZ) ^ m := by
      rw [show MZ ^ (n + 2) = MZ ^ (n + 1) * MZ by rw [pow_succ]]; ring
    rw [hrew]
    have hpow1 : MZ ^ (n + 2) ≤ (((n : ℝ) + 1) * (1 + B)) ^ (n + 2) * r ^ (n + 2) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hMZ_nn hMZ_le _
    have hpow2 : (1 + MZ) ^ m ≤ (((n : ℝ) + 1) * (1 + B)) ^ m :=
      pow_le_pow_left₀ (by positivity) h1_MZ _
    calc lam * (Crem + 2 ^ m * Crem) * MZ ^ (n + 2) * (1 + MZ) ^ m
        ≤ lam₂ * (Crem + 2 ^ m * Crem) * ((((n : ℝ) + 1) * (1 + B)) ^ (n + 2) * r ^ (n + 2)) *
            (((n : ℝ) + 1) * (1 + B)) ^ m :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hlam2 (by positivity)) hpow1 (by positivity) (by positivity))
            hpow2 (by positivity) (by positivity)
      _ = lam₂ * (Crem + 2 ^ m * Crem) * (((n : ℝ) + 1) * (1 + B)) ^ (n + m + 2) * r ^ (n + 2) := by
          have : n + m + 2 = (n + 2) + m := by omega
          rw [this, pow_add]; ring
      _ = Cr * (1 + B) ^ (n + m + 2) * r ^ (n + 2) := by
          simp only [Cr, mul_pow]; ring

/-- Zero horizontal mean of `stripForcing` at degree `J ≥ 2` via `poly_coeffs_eq_zero_of_bigO`! -/
theorem stripForcing_zero_mean (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {lamf : ℝ} (hlam : 0 < lamf) {J : ℕ} (hJ : 2 ≤ J)
    (Zc : ℕ → ℝ × ℝ → ℝ) (idx : ℕ → Finset ℕ) (A B : ℕ → ℕ → ℝ → ℝ)
    (hZc_eq : ∀ j, 1 ≤ j → j < J → Zc j = fun q => ∑ k ∈ idx j, modeFun k (A j k) (B j k) q)
    (hk_pos : ∀ j, 1 ≤ j → j < J → ∀ k ∈ idx j, 1 ≤ k)
    (hA_odd : ∀ j, 1 ≤ j → j < J → ∀ k ∈ idx j, ∀ y, A j k (-y) = -A j k y)
    (hB_even : ∀ j, 1 ≤ j → j < J → ∀ k ∈ idx j, ∀ y, B j k (-y) = B j k y)
    (hAB_cd : ∀ j, 1 ≤ j → j < J → ∀ k ∈ idx j, SmoothBdd S.P (modeFun k (A j k) (B j k)))
    (hA_L2 : ∀ j, 1 ≤ j → j < J → ∀ k ∈ idx j, MemLp (A j k) 2 (volume.restrict S.P.E))
    (hB_L2 : ∀ j, 1 ≤ j → j < J → ∀ k ∈ idx j, MemLp (B j k) 2 (volume.restrict S.P.E)) :
    ∀ y ∈ S.P.E, ∫ x in (0 : ℝ)..(2 * π), stripForcing S.P lamf Zc J (x, y) = 0 := by
  have hP : S.P.IsStrip := hS.strip
  have hlo : 0 < S.P.lo := hP.lo_pos
  have hlt : S.P.lo < S.P.hi := hP.lo_lt_hi
  -- Truncate at `J`: `Zc' j := if j < J then Zc j else 0`, `idx' j := if j < J then idx j else ∅`
  let Zc' : ℕ → ℝ × ℝ → ℝ := fun j => if j < J then Zc j else fun _ => 0
  let idx' : ℕ → Finset ℕ := fun j => if j < J then idx j else ∅
  have hZc'_eq : ∀ j ∈ Finset.Icc 1 J, Zc' j = fun q => ∑ k ∈ idx' j, modeFun k (A j k) (B j k) q := fun j hj => by
    by_cases hltJ : j < J
    · simp only [Zc', idx', hltJ, ↓reduceIte]
      exact hZc_eq j (Finset.mem_Icc.mp hj).1 hltJ
    · simp [Zc', idx', hltJ]
  -- `CmLe S.P 1` bounds for `Zc' j` (`1 ≤ j ≤ J`)
  have hZc'_cm_ex : ∀ j ∈ Finset.Icc 1 J, ∃ M ≥ 0, CmLe S.P 1 (Zc' j) M := fun j hj => by
    by_cases hltJ : j < J
    · have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have h1 : ∀ k ∈ idx j, ∃ M, CmLe S.P 1 (modeFun k (A j k) (B j k)) M := fun k hk => hAB_cd j hj1 hltJ k hk 1
      choose Mk hMk using fun k : {k // k ∈ idx j} => h1 k.1 k.2
      classical
      set M : ℝ := ∑ k ∈ idx j, if hk : k ∈ idx j then max (Mk ⟨k, hk⟩) 0 else 0
      refine ⟨M, Finset.sum_nonneg fun k hk => by simp only [hk, ↓reduceDIte]; exact le_max_right _ _, ?_⟩
      simp only [Zc', hltJ, ↓reduceIte]
      rw [hZc_eq j hj1 hltJ]
      exact CmLe_sum hlo hlt (idx j) (fun k => modeFun k (A j k) (B j k))
        (fun k => if hk : k ∈ idx j then max (Mk ⟨k, hk⟩) 0 else 0)
        (fun k hk => by simp only [hk, ↓reduceDIte]; exact CmLe_mono (le_max_left _ _) (hMk ⟨k, hk⟩))
    · refine ⟨0, le_rfl, ?_⟩
      simp only [Zc', hltJ, ↓reduceIte]
      exact CmLe_zero 1 le_rfl
  choose MZ hMZ_all using fun j : {j // j ∈ Finset.Icc 1 J} => hZc'_cm_ex j.1 j.2
  let MZf : ℕ → ℝ := fun j => if hj : j ∈ Finset.Icc 1 J then MZ ⟨j, hj⟩ else 0
  set B₀ : ℝ := ∑ j ∈ Finset.Icc 1 J, MZf j
  have hB_nn : 0 ≤ B₀ := Finset.sum_nonneg fun j hj => by
    simp only [MZf, hj, ↓reduceDIte]; exact (hMZ_all ⟨j, hj⟩).1
  have hZc'_B : ∀ j ∈ Finset.Icc 1 J, CmLe S.P 1 (Zc' j) B₀ := fun j hj => by
    have hle : MZf j ≤ B₀ := Finset.single_le_sum (fun i hi => by
      simp only [MZf, hi, ↓reduceDIte]; exact (hMZ_all ⟨i, hi⟩).1) hj
    have hcm : CmLe S.P 1 (Zc' j) (MZf j) := by
      simp only [MZf, hj, ↓reduceDIte]; exact (hMZ_all ⟨j, hj⟩).2
    exact CmLe_mono hle hcm
  -- Uniform `CmLe` bounds on `stripPolyTail` and `stripRemTerm` for `L = 1` and small `r`!
  obtain ⟨Ct, Cr, hCt_pos, hCr_pos, htr⟩ := strip_tail_rem_CmLe hP (lam₁ := lamf) (lam₂ := lamf) hlam le_rfl J 0 (by omega)
  -- Choose `r₀ > 0` small enough that `Z_r` is `SmallZ` and `0 < r ≤ r₀ ≤ 1`
  set Mlin : ℝ := ((J : ℝ) + 1) * (B₀ + 1)
  have hMlin_pos : 0 < Mlin := by positivity
  set r₀ : ℝ := min 1 (min (S.P.lo / (8 * Mlin)) (1 / (8 * (lamf + 1) * Mlin)))
  have hr₀_pos : 0 < r₀ := by
    apply lt_min zero_lt_one
    apply lt_min (by positivity) (by positivity)
  intro y hy
  -- Define polynomial coefficients `c_j := ∫_0^{2π} [∑_{k ∈ idx' j} flatL (modeFun k) + (if 2 ≤ j then stripForcing Zc' j else 0)]`
  let c_coeff : ℕ → ℝ := fun j =>
    ∫ x in (0 : ℝ)..(2 * π),
      ((∑ k ∈ idx' j, flatL ϱ S.P lamf 0 (modeFun k (A j k) (B j k)) (x, y)) +
        if 2 ≤ j then stripForcing S.P lamf Zc' j (x, y) else 0)
  -- For `j = J`: `idx' J = ∅` and `stripForcing Zc' J = stripForcing Zc J`, so `c_coeff J = ∫ stripForcing Zc J`!
  have hcJ_eq : c_coeff J = ∫ x in (0 : ℝ)..(2 * π), stripForcing S.P lamf Zc J (x, y) := by
    dsimp only [c_coeff]
    have hnot : ¬J < J := lt_irrefl J
    simp only [idx', hnot, ↓reduceIte, Finset.sum_empty, zero_add, hJ]
    refine intervalIntegral.integral_congr fun x _ => ?_
    exact stripForcing_congr_lt (fun j hj1 hjJ => by simp [Zc', hjJ]) (x, y)
  rw [← hcJ_eq]
  have hC_p : ∀ p : ℕ, 1 ≤ p → ∃ Cp : ℝ, 0 < Cp ∧
      ∀ {fs : Fin p → ℝ × ℝ → ℝ} {Mfs : Fin p → ℝ} {h : ℝ × ℝ → ℝ} {Mh : ℝ},
        (∀ i, 0 ≤ Mfs i) → 0 ≤ Mh →
        (∀ i, CmLe S.P 1 (fs i) (Mfs i)) → CmLe S.P 0 h Mh →
        CmLe S.P 0 (multiOpStrip S.P lamf p fs h) (Cp * (∏ i, Mfs i) * Mh) := fun p hp => by
    obtain ⟨Cp, hCp_pos, hCp⟩ := CmLe_multiOpStrip hP (lam₁ := lamf) (lam₂ := lamf) hlam le_rfl hp 0
    exact ⟨Cp, hCp_pos, fun hMfs hMh hfs hh => hCp le_rfl le_rfl hMfs hMh hfs hh⟩
  choose Cp hCp_pos hCp using fun p : {p : ℕ // 1 ≤ p} => hC_p p.1 p.2
  set Cmax : ℝ := ∑ p ∈ Finset.Icc 1 J, if hp : 1 ≤ p then Cp ⟨p, hp⟩ else 0
  have hCmax_nn : 0 ≤ Cmax := Finset.sum_nonneg fun p _ => by
    split_ifs with hp; exact (hCp_pos ⟨p, hp⟩).le; exact le_rfl
  set Ntot : ℝ := ∑ p ∈ Finset.Icc 1 J,
    ∑ _α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 J),
      ∑ _k ∈ Finset.Icc 1 J, (1 : ℝ)
  set Mtail : ℝ := lamf * Ntot * (2 * Cmax + 1) * (1 + B₀) ^ (J + 1)
  set Mrem : ℝ := Cr * (1 + B₀) ^ (J + 2)
  set Mbig : ℝ := 2 * π * (Mtail + Mrem)
  have hbigO : ∀ r : ℝ, 0 < r → r ≤ r₀ →
      |∑ j ∈ Finset.Icc 1 J, c_coeff j * r ^ j| ≤ Mbig * r ^ (J + 1) := fun r hr0 hr_le => by
    have hr1 : r ≤ 1 := hr_le.trans (min_le_left _ _)
    set Z : ℝ × ℝ → ℝ := fun q => ∑ j ∈ Finset.Icc 1 J, r ^ j * Zc' j q
    have hZ_cm1 : CmLe S.P 1 Z (Mlin * r) := by
      have h1 := CmLe_sum hlo hlt (Finset.Icc 1 J) (fun j q => r ^ j * Zc' j q) (fun _ => B₀ * r)
        fun j hj => by
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hcm := CmLe_const_mul hlo hlt (r ^ j) (hZc'_B j hj)
          refine CmLe_mono ?_ hcm
          rw [abs_of_pos (pow_pos hr0 j)]
          have hrj : r ^ j ≤ r := by
            calc r ^ j ≤ r ^ 1 := pow_le_pow_of_le_one hr0.le hr1 hj1
              _ = r := pow_one r
          calc r ^ j * B₀ ≤ r * B₀ := mul_le_mul_of_nonneg_right hrj hB_nn
            _ = B₀ * r := mul_comm _ _
      refine CmLe_mono ?_ h1
      have hcard : ∑ _j ∈ Finset.Icc 1 J, (B₀ * r) = (J : ℝ) * (B₀ * r) := by
        simp [Finset.sum_const, Nat.card_Icc]
      rw [hcard]; dsimp only [Mlin]; nlinarith [hB_nn, hr0]
    have hSmall : SmallZ S.P lamf (Mlin * r) (Mlin * r) Z := {
      M0_nonneg := by positivity
      M1_nonneg := by positivity
      small0 := by
        have h1 : r ≤ S.P.lo / (8 * Mlin) := (hr_le.trans (min_le_right _ _)).trans (min_le_left _ _)
        have h2 : Mlin * r ≤ S.P.lo / 8 := by
          calc Mlin * r ≤ Mlin * (S.P.lo / (8 * Mlin)) := mul_le_mul_of_nonneg_left h1 hMlin_pos.le
            _ = S.P.lo / 8 := by field_simp [hMlin_pos.ne']
        linarith [hlo]
      small1 := by
        have h1 : r ≤ 1 / (8 * (lamf + 1) * Mlin) :=
          (hr_le.trans (min_le_right _ _)).trans (min_le_right _ _)
        have hfac_pos : 0 < lamf + 1 := by positivity
        have h2 : Mlin * r * (lamf + 1) ≤ 1 / 8 := by
          calc Mlin * r * (lamf + 1)
              ≤ Mlin * (1 / (8 * (lamf + 1) * Mlin)) * (lamf + 1) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hMlin_pos.le) hfac_pos.le
            _ = 1 / 8 := by field_simp [hMlin_pos.ne', hfac_pos.ne']
        linarith
      bound0 := fun q hq => by
        have := hZ_cm1.2 0 (Nat.zero_le 1) q hq
        rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
      bound1 := hZ_cm1
    }
    obtain ⟨htaylor, hzero⟩ := graphF_strip_taylor_eq ϱ hS hlam (by omega : 1 ≤ J) r Zc' (fun _ => B₀) idx' A B
      hZc'_eq
      (fun j hj k hk => by
        by_cases hltJ : j < J
        · simp only [idx', hltJ, ↓reduceIte] at hk; exact hk_pos j (Finset.mem_Icc.mp hj).1 hltJ k hk
        · simp [idx', hltJ] at hk)
      (fun j hj k hk => by
        by_cases hltJ : j < J
        · simp only [idx', hltJ, ↓reduceIte] at hk; exact hA_odd j (Finset.mem_Icc.mp hj).1 hltJ k hk
        · simp [idx', hltJ] at hk)
      (fun j hj k hk => by
        by_cases hltJ : j < J
        · simp only [idx', hltJ, ↓reduceIte] at hk; exact hB_even j (Finset.mem_Icc.mp hj).1 hltJ k hk
        · simp [idx', hltJ] at hk)
      (fun j hj k hk => by
        by_cases hltJ : j < J
        · simp only [idx', hltJ, ↓reduceIte] at hk; exact hAB_cd j (Finset.mem_Icc.mp hj).1 hltJ k hk
        · simp [idx', hltJ] at hk)
      (fun j hj k hk => by
        by_cases hltJ : j < J
        · simp only [idx', hltJ, ↓reduceIte] at hk; exact hA_L2 j (Finset.mem_Icc.mp hj).1 hltJ k hk
        · simp [idx', hltJ] at hk)
      (fun j hj k hk => by
        by_cases hltJ : j < J
        · simp only [idx', hltJ, ↓reduceIte] at hk; exact hB_L2 j (Finset.mem_Icc.mp hj).1 hltJ k hk
        · simp [idx', hltJ] at hk)
      (fun _ _ => hB_nn) hZc'_B hSmall
    -- Bound `stripPolyTail` pointwise on `y ∈ S.P.E` by `Mtail * r^(J+1)`
    have h1_cm : CmLe S.P 0 (fun _ : ℝ × ℝ => (1 : ℝ)) 1 :=
      ⟨contDiffOn_const, fun i hi _ _ => by rcases Nat.le_zero.mp hi with rfl; simp⟩
    have htail_cm : CmLe S.P 0 (stripPolyTail S.P lamf J Zc' r) (Mtail * r ^ (J + 1)) := by
      have hterm : ∀ p ∈ Finset.Icc 1 J,
          ∀ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 J),
          ∀ k ∈ Finset.Icc 1 J,
            CmLe S.P 0 (fun a => if J < (∑ i : Fin p, α i) + k then
                r ^ ((∑ i : Fin p, α i) + k) *
                  (multiOpStrip S.P lamf p (fun i => Zc' (α i)) (fun q => deriv (fun x => Zc' k (x, q.2)) q.1) a -
                    multiOpStrip S.P lamf p (fun i => Zc' (α i)) (fun _ => 1) a *
                      deriv (fun x => Zc' k (x, a.2)) a.1)
              else 0) ((2 * Cmax + 1) * (1 + B₀) ^ (J + 1) * r ^ (J + 1)) := fun p hp α hα k hk => by
        have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
        have hpJ : p ≤ J := (Finset.mem_Icc.mp hp).2
        have hαi : ∀ i : Fin p, α i ∈ Finset.Icc 1 J := fun i => Fintype.mem_piFinset.mp hα i
        by_cases hgt : J < (∑ i : Fin p, α i) + k
        · simp only [hgt, ↓reduceIte]
          have hm1 := hCp ⟨p, hp1⟩ (fun _ => hB_nn) hB_nn (fun i => hZc'_B (α i) (hαi i))
            (CmLe_deriv_x hlo hlt (hZc'_B k hk))
          have hm2 := hCp ⟨p, hp1⟩ (fun _ => hB_nn) zero_le_one (fun i => hZc'_B (α i) (hαi i)) h1_cm
          have hm2_mul := CmLe_mul hlo hlt
            (mul_nonneg (mul_nonneg (hCp_pos ⟨p, hp1⟩).le (Finset.prod_nonneg fun _ _ => hB_nn)) zero_le_one)
            hB_nn hm2 (CmLe_deriv_x hlo hlt (hZc'_B k hk))
          have hsub := CmLe_const_mul hlo hlt (r ^ ((∑ i : Fin p, α i) + k)) (CmLe_sub hlo hlt hm1 hm2_mul)
          refine CmLe_mono ?_ hsub
          rw [abs_of_pos (pow_pos hr0 _)]
          have hCp_le : Cp ⟨p, hp1⟩ ≤ Cmax := by
            have h1 := Finset.single_le_sum (f := fun q => if hq : 1 ≤ q then Cp ⟨q, hq⟩ else 0)
              (fun q _ => by split_ifs with hq; exact (hCp_pos ⟨q, hq⟩).le; exact le_rfl) hp
            simpa only [hp1, ↓reduceDIte] using h1
          have hprod : (∏ _ : Fin p, B₀) * B₀ = B₀ ^ (p + 1) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ]
          have hB_pow : B₀ ^ (p + 1) ≤ (1 + B₀) ^ (J + 1) :=
            (pow_le_pow_left₀ hB_nn (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))
          have hr_pow : r ^ ((∑ i : Fin p, α i) + k) ≤ r ^ (J + 1) :=
            pow_le_pow_of_le_one hr0.le hr1 (by omega)
          have hrew : r ^ ((∑ i : Fin p, α i) + k) * (Cp ⟨p, hp1⟩ * (∏ _ : Fin p, B₀) * B₀ +
              2 ^ 0 * (Cp ⟨p, hp1⟩ * (∏ _ : Fin p, B₀) * 1) * B₀) =
              (2 * Cp ⟨p, hp1⟩) * B₀ ^ (p + 1) * r ^ ((∑ i : Fin p, α i) + k) := by
            rw [show Cp ⟨p, hp1⟩ * (∏ _ : Fin p, B₀) * B₀ + 2 ^ 0 * (Cp ⟨p, hp1⟩ * (∏ _ : Fin p, B₀) * 1) * B₀ =
              (2 * Cp ⟨p, hp1⟩) * ((∏ _ : Fin p, B₀) * B₀) by ring, hprod]; ring
          rw [hrew]
          exact mul_le_mul (mul_le_mul (by linarith) hB_pow (by positivity) (by positivity))
            hr_pow (by positivity) (by positivity)
        · simp only [hgt, ↓reduceIte]
          exact CmLe_zero 0 (by positivity)
      have hsum := CmLe_sum hlo hlt (Finset.Icc 1 J) _ _ fun p hp =>
        CmLe_sum hlo hlt (Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 J)) _ _ fun α hα =>
          CmLe_sum hlo hlt (Finset.Icc 1 J) _ _ fun k hk => hterm p hp α hα k hk
      have hscaled := CmLe_const_mul hlo hlt lamf hsum
      refine CmLe_mono ?_ hscaled
      rw [abs_of_pos hlam]
      have hsum_eq : (∑ p ∈ Finset.Icc 1 J, ∑ _α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 J),
          ∑ _k ∈ Finset.Icc 1 J, (2 * Cmax + 1) * (1 + B₀) ^ (J + 1) * r ^ (J + 1)) =
          Ntot * ((2 * Cmax + 1) * (1 + B₀) ^ (J + 1) * r ^ (J + 1)) := by
        simp only [Ntot, Finset.sum_mul, one_mul]
      rw [hsum_eq]; simp only [Mtail]; exact le_of_eq (by ring)
    -- Bound `stripRemTerm` using `htr` at `L = 1`!
    have hrem_cm : CmLe S.P 0 (stripRemTerm S.P lamf J Z) (Mrem * r ^ (J + 1)) := by
      have h1 := (htr (lam := lamf) (L := 1) (r := r) (B := B₀) le_rfl le_rfl le_rfl hr0
        (by simpa using hr1) hB_nn (Zc := Zc') (fun j hj => by
          simpa only [one_pow, mul_one] using hZc'_B j hj)).2 hSmall
      refine CmLe_mono ?_ h1
      simp only [Mrem, add_zero]
      have hr_pow : r ^ (J + 2) ≤ r ^ (J + 1) := pow_le_pow_of_le_one hr0.le hr1 (by omega)
      exact mul_le_mul_of_nonneg_left hr_pow (by positivity)
    -- Now integrate the Taylor identity over `x ∈ [0, 2π]`!
    have hflat_int : ∀ j ∈ Finset.Icc 1 J, IntervalIntegrable
        (fun x => ∑ k ∈ idx' j, flatL ϱ S.P lamf 0 (modeFun k (A j k) (B j k)) (x, y)) volume 0 (2 * π) := fun j hj => by
      have hterm_cont : ∀ k ∈ idx' j, Continuous (fun x => flatL ϱ S.P lamf 0 (modeFun k (A j k) (B j k)) (x, y)) := fun k hk => by
        by_cases hltJ : j < J
        · simp only [idx', hltJ, ↓reduceIte] at hk
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hfl : (fun x => flatL ϱ S.P lamf 0 (modeFun k (A j k) (B j k)) (x, y)) = fun x =>
              -(cos ((k : ℝ) * x) * ((k : ℝ) * lamf * (S.U y * B j k y -
                Real.sign y * S.God ((k : ℝ) * lamf) (fun t => S.P.φ t * (S.P.φ t * B j k t)) |y|))) +
              sin ((k : ℝ) * x) * ((k : ℝ) * lamf * (-S.U y * A j k y +
                S.Gev ((k : ℝ) * lamf) (fun t => S.P.φ t * (S.P.φ t * A j k t)) |y|)) :=
            funext fun x => flatL_modeFun_strip ϱ hS hlam (hk_pos j hj1 hltJ k hk)
              (hA_odd j hj1 hltJ k hk) (hB_even j hj1 hltJ k hk) (hA_L2 j hj1 hltJ k hk) (hB_L2 j hj1 hltJ k hk) hy
          rw [hfl]; fun_prop
        · simp [idx', hltJ] at hk
      classical
      have hcont : Continuous (fun x => ∑ k ∈ idx' j, flatL ϱ S.P lamf 0 (modeFun k (A j k) (B j k)) (x, y)) := by
        revert hterm_cont
        refine Finset.induction_on (idx' j) ?_ ?_
        · intro _; simp; exact continuous_const
        · intro c t hct ih hc
          have heq : (fun x => ∑ k ∈ insert c t, flatL ϱ S.P lamf 0 (modeFun k (A j k) (B j k)) (x, y)) =
              fun x => flatL ϱ S.P lamf 0 (modeFun c (A j c) (B j c)) (x, y) +
                ∑ k ∈ t, flatL ϱ S.P lamf 0 (modeFun k (A j k) (B j k)) (x, y) :=
            funext fun x => Finset.sum_insert hct
          rw [heq]
          exact (hc c (Finset.mem_insert_self _ _)).add (ih fun k hk => hc k (Finset.mem_insert_of_mem hk))
      exact hcont.intervalIntegrable _ _
    have hforc_int : ∀ j ∈ Finset.Icc 1 J, IntervalIntegrable
        (fun x => if 2 ≤ j then stripForcing S.P lamf Zc' j (x, y) else 0) volume 0 (2 * π) := fun j hj => by
      by_cases hj2 : 2 ≤ j
      · simp only [hj2, ↓reduceIte]
        obtain ⟨Cf, _, hCf⟩ := stripForcing_CmLe hP (lam₁ := lamf) (lam₂ := lamf) hlam le_rfl j 0 hj2
        have hcm := hCf le_rfl le_rfl le_rfl hB_nn fun i hi1 hij => by
          have hiJ : i ∈ Finset.Icc 1 J := Finset.mem_Icc.mpr ⟨hi1, by have := (Finset.mem_Icc.mp hj).2; omega⟩
          simpa only [one_pow, mul_one] using hZc'_B i hiJ
        exact (hcm.1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun x => ⟨trivial, hy⟩).intervalIntegrable _ _
      · simp only [hj2, ↓reduceIte]; exact intervalIntegrable_const
    have htail_int : IntervalIntegrable (fun x => stripPolyTail S.P lamf J Zc' r (x, y)) volume 0 (2 * π) :=
      (htail_cm.1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun x => ⟨trivial, hy⟩).intervalIntegrable _ _
    have hrem_int : IntervalIntegrable (fun x => stripRemTerm S.P lamf J Z (x, y)) volume 0 (2 * π) :=
      (hrem_cm.1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun x => ⟨trivial, hy⟩).intervalIntegrable _ _
    have hpt_eq : ∀ x : ℝ, graphF ϱ none S.P lamf 0 (fun _ => 0) Z (x, y) =
        (∑ j ∈ Finset.Icc 1 J, r ^ j *
          ((∑ k ∈ idx' j, flatL ϱ S.P lamf 0 (modeFun k (A j k) (B j k)) (x, y)) +
            if 2 ≤ j then stripForcing S.P lamf Zc' j (x, y) else 0)) +
        (stripPolyTail S.P lamf J Zc' r (x, y) + stripRemTerm S.P lamf J Z (x, y)) := fun x => by
      rw [htaylor (x, y) hy]
      have h12 : Finset.Icc 1 J = insert 1 (Finset.Icc 2 J) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsum_split : ∑ j ∈ Finset.Icc 1 J, r ^ j * (if 2 ≤ j then stripForcing S.P lamf Zc' j (x, y) else 0) =
          ∑ j ∈ Finset.Icc 2 J, r ^ j * stripForcing S.P lamf Zc' j (x, y) := by
        rw [h12, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 J)]
        simp only [show ¬(2 ≤ (1 : ℕ)) by omega, ↓reduceIte, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
        simp [hj2]
      have hdist : ∑ j ∈ Finset.Icc 1 J, r ^ j *
            ((∑ k ∈ idx' j, flatL ϱ S.P lamf 0 (modeFun k (A j k) (B j k)) (x, y)) +
              if 2 ≤ j then stripForcing S.P lamf Zc' j (x, y) else 0) =
          (∑ j ∈ Finset.Icc 1 J, r ^ j * ∑ k ∈ idx' j, flatL ϱ S.P lamf 0 (modeFun k (A j k) (B j k)) (x, y)) +
          ∑ j ∈ Finset.Icc 1 J, r ^ j * (if 2 ≤ j then stripForcing S.P lamf Zc' j (x, y) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hdist, hsum_split]; ring
    have hpoly_int : IntervalIntegrable (fun x => ∑ j ∈ Finset.Icc 1 J, r ^ j *
          ((∑ k ∈ idx' j, flatL ϱ S.P lamf 0 (modeFun k (A j k) (B j k)) (x, y)) +
            if 2 ≤ j then stripForcing S.P lamf Zc' j (x, y) else 0)) volume 0 (2 * π) := by
      have hsum_eq : (fun x => ∑ j ∈ Finset.Icc 1 J, r ^ j *
            ((∑ k ∈ idx' j, flatL ϱ S.P lamf 0 (modeFun k (A j k) (B j k)) (x, y)) +
              if 2 ≤ j then stripForcing S.P lamf Zc' j (x, y) else 0)) =
          ∑ j ∈ Finset.Icc 1 J, fun x => r ^ j *
            ((∑ k ∈ idx' j, flatL ϱ S.P lamf 0 (modeFun k (A j k) (B j k)) (x, y)) +
              if 2 ≤ j then stripForcing S.P lamf Zc' j (x, y) else 0) := by
        funext x; simp [Finset.sum_apply]
      rw [hsum_eq]
      exact IntervalIntegrable.sum (Finset.Icc 1 J) fun j hj => ((hflat_int j hj).add (hforc_int j hj)).const_mul (r ^ j)
    have hzero_y : ∫ x in (0 : ℝ)..(2 * π), graphF ϱ none S.P lamf 0 (fun _ => 0) Z (x, y) = 0 := hzero y hy
    simp_rw [hpt_eq] at hzero_y
    rw [intervalIntegral.integral_add hpoly_int (htail_int.add hrem_int),
      intervalIntegral_finset_sum (Finset.Icc 1 J) _ fun j hj => ((hflat_int j hj).add (hforc_int j hj)).const_mul (r ^ j)] at hzero_y
    have hsum_c : (∑ j ∈ Finset.Icc 1 J, ∫ x in (0 : ℝ)..(2 * π), r ^ j *
          ((∑ k ∈ idx' j, flatL ϱ S.P lamf 0 (modeFun k (A j k) (B j k)) (x, y)) +
            if 2 ≤ j then stripForcing S.P lamf Zc' j (x, y) else 0)) =
        ∑ j ∈ Finset.Icc 1 J, c_coeff j * r ^ j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul]; dsimp only [c_coeff]; ring
    rw [hsum_c] at hzero_y
    have heq_neg : ∑ j ∈ Finset.Icc 1 J, c_coeff j * r ^ j =
        -(∫ x in (0 : ℝ)..(2 * π), (stripPolyTail S.P lamf J Zc' r (x, y) + stripRemTerm S.P lamf J Z (x, y))) := by
      linarith
    rw [heq_neg, abs_neg]
    have h02pi : (0 : ℝ) ≤ 2 * π := by positivity
    calc |∫ x in (0 : ℝ)..(2 * π), (stripPolyTail S.P lamf J Zc' r (x, y) + stripRemTerm S.P lamf J Z (x, y))|
        ≤ ∫ x in (0 : ℝ)..(2 * π), |stripPolyTail S.P lamf J Zc' r (x, y) + stripRemTerm S.P lamf J Z (x, y)| :=
          intervalIntegral.abs_integral_le_integral_abs h02pi
      _ ≤ ∫ _ in (0 : ℝ)..(2 * π), (Mtail + Mrem) * r ^ (J + 1) := by
          refine intervalIntegral.integral_mono_on h02pi (htail_int.add hrem_int).abs intervalIntegrable_const fun x _ => ?_
          have h1 : |stripPolyTail S.P lamf J Zc' r (x, y)| ≤ Mtail * r ^ (J + 1) := by
            have := htail_cm.2 0 le_rfl (x, y) ⟨trivial, hy⟩
            rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
          have h2 : |stripRemTerm S.P lamf J Z (x, y)| ≤ Mrem * r ^ (J + 1) := by
            have := hrem_cm.2 0 le_rfl (x, y) ⟨trivial, hy⟩
            rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
          exact (abs_add_le _ _).trans (by linarith)
      _ = Mbig * r ^ (J + 1) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; simp only [Mbig]; ring
  exact poly_coeffs_eq_zero_of_bigO hr₀_pos hbigO J (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)

end SQG.WaveStripForcing
