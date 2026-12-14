/-
Brouwer's fixed point theorem for `C^1` self-maps of the closed unit ball, deduced from the
non-existence of a `C^1` retraction onto the sphere.
-/
import Sqg.Brouwer.NoRetraction

open Set Metric

namespace SQG.Brouwer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A `C^1` map sending the closed unit ball into itself has a fixed point in it. -/
theorem smooth_brouwer_unit_ball (f : E → E) (hf : ContDiff ℝ 1 f)
    (hmaps : ∀ x : E, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1) : ∃ x : E, ‖x‖ ≤ 1 ∧ f x = x := by
  by_contra hno
  push Not at hno
  -- the direction `u x = x - f x` and the coefficients of the quadratic `‖x + λ u‖² = 1`
  let u : E → E := fun x => x - f x
  let a : E → ℝ := fun x => ‖u x‖ ^ 2
  let b : E → ℝ := fun x => inner ℝ x (u x)
  let D : E → ℝ := fun x => b x ^ 2 - a x * (‖x‖ ^ 2 - 1)
  have hu_cd : ContDiff ℝ 1 u := contDiff_id.sub hf
  have ha_cd : ContDiff ℝ 1 a := hu_cd.norm_sq ℝ
  have hb_cd : ContDiff ℝ 1 b := contDiff_id.inner ℝ hu_cd
  have hD_cd : ContDiff ℝ 1 D :=
    (hb_cd.pow 2).sub (ha_cd.mul ((contDiff_id.norm_sq ℝ).sub contDiff_const))
  let U : Set E := {x | u x ≠ 0 ∧ 0 < D x}
  have hU : IsOpen U := by
    have h1 : IsOpen {x | u x ≠ (0 : E)} :=
      isOpen_ne_fun hu_cd.continuous continuous_const
    have h2 : IsOpen {x | (0 : ℝ) < D x} := isOpen_lt continuous_const hD_cd.continuous
    exact h1.inter h2
  have hu_ne : ∀ x, ‖x‖ ≤ 1 → u x ≠ 0 := fun x hx h =>
    hno x hx (sub_eq_zero.mp h).symm
  have ha_pos : ∀ x, u x ≠ 0 → 0 < a x := fun x hx => by
    have : 0 < ‖u x‖ := norm_pos_iff.mpr hx
    positivity
  have hb_pos : ∀ x, ‖x‖ = 1 → 0 < b x := by
    intro x hx
    have h1 : b x = 1 - inner ℝ x (f x) := by
      simp only [b, u, inner_sub_right, real_inner_self_eq_norm_sq, hx]
      norm_num
    have hfx : ‖f x‖ ≤ 1 := hmaps x hx.le
    have h2 : inner ℝ x (f x) ≤ 1 := by
      calc inner ℝ x (f x) ≤ ‖x‖ * ‖f x‖ := real_inner_le_norm _ _
        _ ≤ 1 := by rw [hx, one_mul]; exact hfx
    rcases h2.lt_or_eq with h | h
    · linarith
    · exfalso
      have h3 : ‖x - f x‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x (f x) + ‖f x‖ ^ 2 :=
        norm_sub_sq_real x (f x)
      have h4 : ‖f x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (f x)]
      have h5 : ‖x - f x‖ ^ 2 ≤ 0 := by rw [h3, hx, h]; linarith
      have h6 : ‖x - f x‖ = 0 := by nlinarith [norm_nonneg (x - f x)]
      exact hno x hx.le (sub_eq_zero.mp (norm_eq_zero.mp h6)).symm
  have hBU : closedBall (0 : E) 1 ⊆ U := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    refine ⟨hu_ne x hx, ?_⟩
    rcases hx.lt_or_eq with h | h
    · have h1 : 0 < a x * (1 - ‖x‖ ^ 2) :=
        mul_pos (ha_pos x (hu_ne x hx)) (by nlinarith [norm_nonneg x])
      change 0 < b x ^ 2 - a x * (‖x‖ ^ 2 - 1)
      nlinarith [sq_nonneg (b x)]
    · have h1 := hb_pos x h
      change 0 < b x ^ 2 - a x * (‖x‖ ^ 2 - 1)
      rw [h]
      nlinarith
  let g : E → E := fun x => x + ((-b x + √(D x)) / a x) • u x
  have hg : ContDiffOn ℝ 1 g U := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    have hsq : ContDiffAt ℝ 1 (fun x => √(D x)) x := hD_cd.contDiffAt.sqrt hx.2.ne'
    have hlam : ContDiffAt ℝ 1 (fun x => (-b x + √(D x)) / a x) x :=
      (hb_cd.contDiffAt.neg.add hsq).div ha_cd.contDiffAt (ha_pos x hx.1).ne'
    exact contDiffAt_id.add (hlam.smul hu_cd.contDiffAt)
  apply no_C1_retraction g U hU hBU hg
  · intro x hx
    have hbx := hb_pos x hx
    have hDx : D x = b x ^ 2 := by
      change b x ^ 2 - a x * (‖x‖ ^ 2 - 1) = b x ^ 2
      rw [hx]; ring
    change x + ((-b x + √(D x)) / a x) • u x = x
    rw [hDx, Real.sqrt_sq hbx.le]
    simp
  · intro x hx
    have hxU := hBU (mem_closedBall_zero_iff.mpr hx)
    have hapos := ha_pos x hxU.1
    have hs : √(D x) ^ 2 = b x ^ 2 - a x * (‖x‖ ^ 2 - 1) := Real.sq_sqrt hxU.2.le
    obtain ⟨lam, hlam⟩ : ∃ lam, lam = (-b x + √(D x)) / a x := ⟨_, rfl⟩
    have hq : a x * lam ^ 2 + 2 * b x * lam + (‖x‖ ^ 2 - 1) = 0 := by
      rw [hlam]
      field_simp
      linear_combination hs
    have hgx : ‖g x‖ ^ 2 = 1 := by
      change ‖x + ((-b x + √(D x)) / a x) • u x‖ ^ 2 = 1
      rw [← hlam]
      have h1 : ‖x + lam • u x‖ ^ 2
          = ‖x‖ ^ 2 + 2 * inner ℝ x (lam • u x) + ‖lam • u x‖ ^ 2 := norm_add_sq_real _ _
      rw [inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h1
      rw [h1]
      change ‖x‖ ^ 2 + 2 * (lam * b x) + lam ^ 2 * a x = 1
      linear_combination hq
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hgx

end SQG.Brouwer
