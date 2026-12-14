/-
Helper for `Sqg/Strip/Passage.lean`: orthogonality and Bessel's inequality for the
horizontal trigonometric modes `cos(n x / N)` and `sin(n x / N)` on `[0, 2πN]`.
-/
import Mathlib

open Real Set MeasureTheory

noncomputable section

namespace SQG.PassageAux

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hi_int : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hs_int : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b := by
      have : ∀ (t : Finset ι), (∀ j ∈ t, IntervalIntegrable (f j) volume a b) →
          IntervalIntegrable (fun x => ∑ j ∈ t, f j x) volume a b := by
        intro t ht
        induction t using Finset.induction_on with
        | empty => simp
        | @insert j t hj iht =>
          simp_rw [Finset.sum_insert hj]
          exact (ht j (Finset.mem_insert_self j t)).add
            (iht fun k hk => ht k (Finset.mem_insert_of_mem hk))
      exact this s fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add hi_int hs_int, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private theorem continuous_memLp_Ioc {a b : ℝ} (h : ℝ → ℝ) (hh : Continuous h) :
    MemLp h 2 (volume.restrict (Ioc a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hh.continuousOn
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp [Real.volume_Ioc]⟩
  refine MemLp.of_bound hh.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hC x (Ioc_subset_Icc_self hx)

/-- `∫_0^{2πN} cos(k x / N) dx = 0` for any nonzero integer `k`. -/
theorem integral_cos_int_div (N : ℕ) (hN : 1 ≤ N) (k : ℤ) (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..(2 * π * N), cos ((k : ℝ) * x / N) = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * π * N),
      HasDerivAt (fun t => ((N : ℝ) / (k : ℝ)) * sin ((k : ℝ) * t / N))
        (cos ((k : ℝ) * x / N)) x := by
    intro x _
    have h1 : HasDerivAt (fun t => (k : ℝ) * t / (N : ℝ)) ((k : ℝ) / (N : ℝ)) x := by
      have := (hasDerivAt_id x).const_mul (k : ℝ) |>.div_const (N : ℝ)
      simpa using this
    have h2 : HasDerivAt (fun t => ((N : ℝ) / (k : ℝ)) * sin ((k : ℝ) * t / (N : ℝ)))
        (((N : ℝ) / (k : ℝ)) * (cos ((k : ℝ) * x / (N : ℝ)) * ((k : ℝ) / (N : ℝ)))) x :=
      ((Real.hasDerivAt_sin _).comp x h1).const_mul ((N : ℝ) / (k : ℝ))
    have heq : ((N : ℝ) / (k : ℝ)) * (cos ((k : ℝ) * x / (N : ℝ)) * ((k : ℝ) / (N : ℝ))) =
        cos ((k : ℝ) * x / (N : ℝ)) := by field_simp
    rwa [heq] at h2
  have hcont : Continuous (fun x => cos ((k : ℝ) * x / N)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have harg : (k : ℝ) * (2 * π * N) / (N : ℝ) = (k : ℝ) * (2 * π) := by field_simp
  rw [harg, mul_zero, zero_div, sin_zero, mul_zero, sub_zero]
  have hsin : sin ((k : ℝ) * (2 * π)) = 0 := by
    have : (k : ℝ) * (2 * π) = ((2 * k : ℤ) : ℝ) * π := by push_cast; ring
    rw [this, Real.sin_int_mul_pi]
  rw [hsin, mul_zero]

/-- `∫_0^{2πN} sin(k x / N) dx = 0` for any integer `k`. -/
theorem integral_sin_int_div (N : ℕ) (hN : 1 ≤ N) (k : ℤ) :
    ∫ x in (0 : ℝ)..(2 * π * N), sin ((k : ℝ) * x / N) = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * π * N),
      HasDerivAt (fun t => -((N : ℝ) / (k : ℝ)) * cos ((k : ℝ) * t / N))
        (sin ((k : ℝ) * x / N)) x := by
    intro x _
    have h1 : HasDerivAt (fun t => (k : ℝ) * t / (N : ℝ)) ((k : ℝ) / (N : ℝ)) x := by
      have := (hasDerivAt_id x).const_mul (k : ℝ) |>.div_const (N : ℝ)
      simpa using this
    have h2 : HasDerivAt (fun t => -((N : ℝ) / (k : ℝ)) * cos ((k : ℝ) * t / (N : ℝ)))
        (-((N : ℝ) / (k : ℝ)) * (-sin ((k : ℝ) * x / (N : ℝ)) * ((k : ℝ) / (N : ℝ)))) x :=
      ((Real.hasDerivAt_cos _).comp x h1).const_mul (-((N : ℝ) / (k : ℝ)))
    have heq : -((N : ℝ) / (k : ℝ)) * (-sin ((k : ℝ) * x / (N : ℝ)) * ((k : ℝ) / (N : ℝ))) =
        sin ((k : ℝ) * x / (N : ℝ)) := by field_simp
    rwa [heq] at h2
  have hcont : Continuous (fun x => sin ((k : ℝ) * x / N)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have harg : (k : ℝ) * (2 * π * N) / (N : ℝ) = (k : ℝ) * (2 * π) := by field_simp
  rw [harg, mul_zero, zero_div, cos_zero]
  have hcos : cos ((k : ℝ) * (2 * π)) = 1 := by
    simpa [mul_comm] using Real.cos_int_mul_two_pi k
  rw [hcos, sub_self]

theorem integral_cos_mul_cos (N : ℕ) (hN : 1 ≤ N) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..(2 * π * N), cos (m * x / N) * cos (n * x / N) =
      if m = n then π * N else 0 := by
  have hrewrite : ∀ x : ℝ, cos (m * x / N) * cos (n * x / N) =
      (1 / 2) * cos (((m : ℤ) - (n : ℤ) : ℤ) * x / N) +
      (1 / 2) * cos (((m : ℤ) + (n : ℤ) : ℤ) * x / N) := by
    intro x
    have h1 := Real.cos_sub (m * x / N) (n * x / N)
    have h2 := Real.cos_add (m * x / N) (n * x / N)
    push_cast
    have ha : ((m : ℝ) - (n : ℝ)) * x / N = m * x / N - n * x / N := by ring
    have hb : ((m : ℝ) + (n : ℝ)) * x / N = m * x / N + n * x / N := by ring
    rw [ha, hb]; linarith
  simp_rw [hrewrite]
  have hc1 : Continuous (fun x => (1 / 2 : ℝ) * cos (((m : ℤ) - (n : ℤ) : ℤ) * x / N)) := by fun_prop
  have hc2 : Continuous (fun x => (1 / 2 : ℝ) * cos (((m : ℤ) + (n : ℤ) : ℤ) * x / N)) := by fun_prop
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hsum : ((m : ℤ) + (n : ℤ)) ≠ 0 := by omega
  rw [integral_cos_int_div N hN ((m : ℤ) + (n : ℤ)) hsum, mul_zero, add_zero]
  split_ifs with hmn
  · subst hmn
    simp only [sub_self, Int.cast_zero, zero_mul, zero_div, cos_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  · have hdiff : ((m : ℤ) - (n : ℤ)) ≠ 0 := by omega
    rw [integral_cos_int_div N hN ((m : ℤ) - (n : ℤ)) hdiff, mul_zero]

theorem integral_sin_mul_sin (N : ℕ) (hN : 1 ≤ N) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..(2 * π * N), sin (m * x / N) * sin (n * x / N) =
      if m = n then π * N else 0 := by
  have hrewrite : ∀ x : ℝ, sin (m * x / N) * sin (n * x / N) =
      (1 / 2) * cos (((m : ℤ) - (n : ℤ) : ℤ) * x / N) -
      (1 / 2) * cos (((m : ℤ) + (n : ℤ) : ℤ) * x / N) := by
    intro x
    have h1 := Real.cos_sub (m * x / N) (n * x / N)
    have h2 := Real.cos_add (m * x / N) (n * x / N)
    push_cast
    have ha : ((m : ℝ) - (n : ℝ)) * x / N = m * x / N - n * x / N := by ring
    have hb : ((m : ℝ) + (n : ℝ)) * x / N = m * x / N + n * x / N := by ring
    rw [ha, hb]; linarith
  simp_rw [hrewrite]
  have hc1 : Continuous (fun x => (1 / 2 : ℝ) * cos (((m : ℤ) - (n : ℤ) : ℤ) * x / N)) := by fun_prop
  have hc2 : Continuous (fun x => (1 / 2 : ℝ) * cos (((m : ℤ) + (n : ℤ) : ℤ) * x / N)) := by fun_prop
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hsum : ((m : ℤ) + (n : ℤ)) ≠ 0 := by omega
  rw [integral_cos_int_div N hN ((m : ℤ) + (n : ℤ)) hsum, mul_zero, sub_zero]
  split_ifs with hmn
  · subst hmn
    simp only [sub_self, Int.cast_zero, zero_mul, zero_div, cos_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  · have hdiff : ((m : ℤ) - (n : ℤ)) ≠ 0 := by omega
    rw [integral_cos_int_div N hN ((m : ℤ) - (n : ℤ)) hdiff, mul_zero]

theorem integral_cos_mul_sin (N : ℕ) (hN : 1 ≤ N) (m n : ℕ) :
    ∫ x in (0 : ℝ)..(2 * π * N), cos (m * x / N) * sin (n * x / N) = 0 := by
  have hrewrite : ∀ x : ℝ, cos (m * x / N) * sin (n * x / N) =
      (1 / 2) * sin (((n : ℤ) + (m : ℤ) : ℤ) * x / N) +
      (1 / 2) * sin (((n : ℤ) - (m : ℤ) : ℤ) * x / N) := by
    intro x
    have h1 := Real.sin_add (n * x / N) (m * x / N)
    have h2 := Real.sin_sub (n * x / N) (m * x / N)
    push_cast
    have ha : ((n : ℝ) + (m : ℝ)) * x / N = n * x / N + m * x / N := by ring
    have hb : ((n : ℝ) - (m : ℝ)) * x / N = n * x / N - m * x / N := by ring
    rw [ha, hb]; linarith
  simp_rw [hrewrite]
  have hc1 : Continuous (fun x => (1 / 2 : ℝ) * sin (((n : ℤ) + (m : ℤ) : ℤ) * x / N)) := by fun_prop
  have hc2 : Continuous (fun x => (1 / 2 : ℝ) * sin (((n : ℤ) - (m : ℤ) : ℤ) * x / N)) := by fun_prop
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_int_div N hN, integral_sin_int_div N hN]
  ring

/-- `L²` norm of a finite trigonometric polynomial on `[0, 2πN]`. -/
theorem integral_sq_trigSum (N : ℕ) (hN : 1 ≤ N) (Ap : Finset ℕ) (hAp : ∀ n ∈ Ap, 1 ≤ n)
    (A B : ℕ → ℝ) :
    ∫ x in (0 : ℝ)..(2 * π * N),
      (∑ n ∈ Ap, (A n * cos (n * x / N) + B n * sin (n * x / N))) ^ 2 =
    π * N * ∑ n ∈ Ap, (A n ^ 2 + B n ^ 2) := by
  have hsq : ∀ x : ℝ,
      (∑ n ∈ Ap, (A n * cos (n * x / N) + B n * sin (n * x / N))) ^ 2 =
      ∑ m ∈ Ap, ∑ n ∈ Ap,
        (A m * A n * (cos (m * x / N) * cos (n * x / N)) +
         A m * B n * (cos (m * x / N) * sin (n * x / N)) +
         B m * A n * (cos (n * x / N) * sin (m * x / N)) +
         B m * B n * (sin (m * x / N) * sin (n * x / N))) := by
    intro x
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  simp_rw [hsq]
  rw [intervalIntegral_finset_sum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [intervalIntegral_finset_sum]
    · have hinner : ∀ n ∈ Ap,
          (∫ x in (0 : ℝ)..(2 * π * N),
            (A m * A n * (cos (m * x / N) * cos (n * x / N)) +
             A m * B n * (cos (m * x / N) * sin (n * x / N)) +
             B m * A n * (cos (n * x / N) * sin (m * x / N)) +
             B m * B n * (sin (m * x / N) * sin (n * x / N)))) =
          if m = n then π * N * (A m ^ 2 + B m ^ 2) else 0 := by
        intro n hn
        have hc1 : Continuous (fun x => A m * A n * (cos (m * x / N) * cos (n * x / N))) := by fun_prop
        have hc2 : Continuous (fun x => A m * B n * (cos (m * x / N) * sin (n * x / N))) := by fun_prop
        have hc3 : Continuous (fun x => B m * A n * (cos (n * x / N) * sin (m * x / N))) := by fun_prop
        have hc4 : Continuous (fun x => B m * B n * (sin (m * x / N) * sin (n * x / N))) := by fun_prop
        have hc12 : Continuous (fun x => A m * A n * (cos (m * x / N) * cos (n * x / N)) +
            A m * B n * (cos (m * x / N) * sin (n * x / N))) := by fun_prop
        have hc123 : Continuous (fun x => A m * A n * (cos (m * x / N) * cos (n * x / N)) +
            A m * B n * (cos (m * x / N) * sin (n * x / N)) +
            B m * A n * (cos (n * x / N) * sin (m * x / N))) := by fun_prop
        rw [intervalIntegral.integral_add (hc123.intervalIntegrable _ _) (hc4.intervalIntegrable _ _),
          intervalIntegral.integral_add (hc12.intervalIntegrable _ _) (hc3.intervalIntegrable _ _),
          intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_cos_mul_cos N hN m n (hAp m hm) (hAp n hn),
          integral_cos_mul_sin N hN m n, integral_cos_mul_sin N hN n m,
          integral_sin_mul_sin N hN m n (hAp m hm) (hAp n hn)]
        split_ifs with hmn
        · subst hmn; ring
        · ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq Ap m, ite_eq_left_iff]
      intro hnot; exact absurd hm hnot
    · intro n _
      have hc : Continuous (fun x =>
          A m * A n * (cos (m * x / N) * cos (n * x / N)) +
          A m * B n * (cos (m * x / N) * sin (n * x / N)) +
          B m * A n * (cos (n * x / N) * sin (m * x / N)) +
          B m * B n * (sin (m * x / N) * sin (n * x / N))) := by fun_prop
      exact hc.intervalIntegrable _ _
  · intro m _
    have hc : Continuous (fun x => ∑ n ∈ Ap,
        (A m * A n * (cos (m * x / N) * cos (n * x / N)) +
         A m * B n * (cos (m * x / N) * sin (n * x / N)) +
         B m * A n * (cos (n * x / N) * sin (m * x / N)) +
         B m * B n * (sin (m * x / N) * sin (n * x / N)))) := by fun_prop
    exact hc.intervalIntegrable _ _

/-- Bessel's inequality for horizontal modes `n ∈ Ap` (`n ≥ 1`) on `[0, 2πN]`. -/
theorem bessel_trig (N : ℕ) (hN : 1 ≤ N) (Ap : Finset ℕ) (hAp : ∀ n ∈ Ap, 1 ≤ n)
    (g : ℝ → ℝ) (hg : MemLp g 2 (volume.restrict (Ioc 0 (2 * π * N)))) :
    π * N * ∑ n ∈ Ap,
      (((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), g x * cos (n * x / N)) ^ 2 +
       ((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), g x * sin (n * x / N)) ^ 2) ≤
    ∫ x in (0 : ℝ)..(2 * π * N), g x ^ 2 := by
  have h2πN : 0 ≤ 2 * π * (N : ℝ) := by positivity
  have hπN : 0 < π * (N : ℝ) := by positivity
  set A : ℕ → ℝ := fun n => (π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), g x * cos (n * x / N)
  set B : ℕ → ℝ := fun n => (π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), g x * sin (n * x / N)
  set S : ℝ → ℝ := fun x => ∑ n ∈ Ap, (A n * cos (n * x / N) + B n * sin (n * x / N))
  have hS_cont : Continuous S := by dsimp [S]; fun_prop
  have hS_int : IntervalIntegrable (fun x => S x ^ 2) volume 0 (2 * π * N) :=
    (hS_cont.pow 2).intervalIntegrable _ _
  have hg_sq : IntervalIntegrable (fun x => g x ^ 2) volume 0 (2 * π * N) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2πN]
    exact hg.integrable_sq
  have hgS : IntervalIntegrable (fun x => g x * S x) volume 0 (2 * π * N) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2πN]
    exact hg.integrable_mul (continuous_memLp_Ioc S hS_cont)
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..(2 * π * N), (g x - S x) ^ 2 :=
    intervalIntegral.integral_nonneg h2πN (fun x _ => sq_nonneg _)
  have hexpand : (∫ x in (0 : ℝ)..(2 * π * N), (g x - S x) ^ 2) =
      (∫ x in (0 : ℝ)..(2 * π * N), g x ^ 2) -
      2 * (∫ x in (0 : ℝ)..(2 * π * N), g x * S x) +
      (∫ x in (0 : ℝ)..(2 * π * N), S x ^ 2) := by
    have h1 : ∀ x, (g x - S x) ^ 2 = g x ^ 2 - 2 * (g x * S x) + S x ^ 2 := fun x => by ring
    simp_rw [h1]
    rw [intervalIntegral.integral_add (hg_sq.sub (hgS.const_mul 2)) hS_int,
      intervalIntegral.integral_sub hg_sq (hgS.const_mul 2),
      intervalIntegral.integral_const_mul]
  have hcross : (∫ x in (0 : ℝ)..(2 * π * N), g x * S x) =
      π * N * ∑ n ∈ Ap, (A n ^ 2 + B n ^ 2) := by
    have h1 : ∀ x, g x * S x = ∑ n ∈ Ap, (A n * (g x * cos (n * x / N)) + B n * (g x * sin (n * x / N))) := by
      intro x; dsimp [S]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
    simp_rw [h1]
    have hgi : ∀ (h : ℝ → ℝ), Continuous h →
        IntervalIntegrable (fun x => g x * h x) volume 0 (2 * π * N) := by
      intro h hh
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2πN]
      exact hg.integrable_mul (continuous_memLp_Ioc h hh)
    rw [intervalIntegral_finset_sum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [intervalIntegral.integral_add ((hgi _ (by fun_prop)).const_mul (A n))
        ((hgi _ (by fun_prop)).const_mul (B n)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hA : (∫ x in (0 : ℝ)..(2 * π * N), g x * cos (n * x / N)) = π * N * A n := by
        dsimp [A]; field_simp
      have hB : (∫ x in (0 : ℝ)..(2 * π * N), g x * sin (n * x / N)) = π * N * B n := by
        dsimp [B]; field_simp
      rw [hA, hB]; ring
    · intro n _
      exact ((hgi _ (by fun_prop)).const_mul (A n)).add ((hgi _ (by fun_prop)).const_mul (B n))
  have hSsq : (∫ x in (0 : ℝ)..(2 * π * N), S x ^ 2) =
      π * N * ∑ n ∈ Ap, (A n ^ 2 + B n ^ 2) := integral_sq_trigSum N hN Ap hAp A B
  linarith

end SQG.PassageAux
