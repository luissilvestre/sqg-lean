/-
Auxiliary localization and mid-range smoothness lemmas for `graphVel` continuity:
1. Smooth unit-width plateaus (`unitPlateau`, with uniform derivative bounds independent of width)
   and periodic partition bumps (`periodicPartitionBump`).
2. Period-restriction + dilation theorem `hmCylJ_of_eqOn_period_dilateX` (and `hmLe_of_eqOn_period_dilateX`),
   passing `HmCylJ P₂` bounds on a larger fixed period `P₂` down to `HmCylJ P₁` on a smaller period `P₁`
   under horizontal dilation `q ↦ G (q.1 / r, q.2)` (`r ∈ [1/2, 2]`), with ZERO smoothness assumed on `F` or `G`.
3. Smooth mid-range kernel `Gcut_mid_contDiff` and quantitative `C^{m-1}` continuity `graphVel_mid_diff_CmLe`
   for `graphVel (some d₂) - graphVel (some d₁)` (`4 * (P.hi + 1) ≤ d₁ ≤ d₂`).
4. Exact local equality `graphVel_cut_local_eq` for `graphVel ϱ (some d)`.

All proofs here have ZERO `sorry`s and depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/
import Sqg.Strip.NonlinClose.GraphVelTail

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal BigOperators Classical

noncomputable section

namespace SQG.NonlinClose

open SQG SQG.Legendre SQG.SmoothVel SQG.CylWeak SQG.CylSobolev SQG.CylAlgebra SQG.MultiVel

/-! ### Section 1: Unit-Width Smooth Plateaus & Periodic Partition Bumps -/

private lemma contDiff_iteratedDeriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.1 ih).2

private lemma iteratedDeriv_comp_sub_const {f : ℝ → ℝ} (c : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t => f (t - c)) x = iteratedDeriv n f (x - c) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfn : iteratedDeriv n (fun t => f (t - c)) = fun t => iteratedDeriv n f (t - c) :=
      funext fun t => ih t
    rw [hfn]
    exact deriv_comp_sub_const (iteratedDeriv n f) c x

private lemma iteratedDeriv_comp_add_const {f : ℝ → ℝ} (c : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t => f (t + c)) x = iteratedDeriv n f (x + c) := by
  have h := iteratedDeriv_comp_sub_const (f := f) (-c) n x
  simpa only [sub_neg_eq_add] using h

private lemma iteratedDeriv_const_zero' (n : ℕ) :
    iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iteratedDeriv_succ, ih]; ext y; simp

private lemma iteratedDeriv_const_one_of_pos {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := by
  cases n with
  | zero => omega
  | succ k =>
    rw [iteratedDeriv_succ']
    have hd : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := by ext y; simp
    rw [hd]
    exact iteratedDeriv_const_zero' k

/-- Smooth plateau equal to `1` on `[b, c]` and `0` outside `(b - 1, c + 1)`, with unit transition widths. -/
def unitPlateau (b c : ℝ) (x : ℝ) : ℝ :=
  ramp1D (x - b + 2) * (1 - ramp1D (x - c + 1))

lemma unitPlateau_smooth (b c : ℝ) : ContDiff ℝ ∞ (unitPlateau b c) :=
  (ramp1D_smooth.comp ((contDiff_id.sub contDiff_const).add contDiff_const)).mul
    (contDiff_const.sub (ramp1D_smooth.comp ((contDiff_id.sub contDiff_const).add contDiff_const)))

lemma unitPlateau_bounds (b c x : ℝ) : 0 ≤ unitPlateau b c x ∧ unitPlateau b c x ≤ 1 := by
  have h1 := ramp1D_bounds (x - b + 2)
  have h2 := ramp1D_bounds (x - c + 1)
  unfold unitPlateau
  exact ⟨mul_nonneg h1.1 (by linarith), by nlinarith⟩

lemma unitPlateau_eq_one {b c x : ℝ} (hb : b ≤ x) (hc : x ≤ c) : unitPlateau b c x = 1 := by
  unfold unitPlateau
  rw [ramp1D_eq_one_of_ge_two (by linarith), ramp1D_eq_zero_of_le_one (by linarith)]
  ring

lemma unitPlateau_eq_zero_left {b c x : ℝ} (hx : x ≤ b - 1) : unitPlateau b c x = 0 := by
  unfold unitPlateau
  rw [ramp1D_eq_zero_of_le_one (by linarith), zero_mul]

lemma unitPlateau_eq_zero_right {b c x : ℝ} (hx : c + 1 ≤ x) : unitPlateau b c x = 0 := by
  unfold unitPlateau
  rw [ramp1D_eq_one_of_ge_two (t := x - c + 1) (by linarith), sub_self, mul_zero]

lemma unitPlateau_supp {b c x : ℝ} (hx : x ∉ Icc (b - 1) (c + 1)) : unitPlateau b c x = 0 := by
  rcases lt_or_ge x (b - 1) with h1 | h1
  · exact unitPlateau_eq_zero_left h1.le
  · have h2 : c + 1 < x := by by_contra hc; push Not at hc; exact hx ⟨h1, hc⟩
    exact unitPlateau_eq_zero_right h2.le

/-- Derivative bounds for `ramp1D` of all orders `l ≤ k` (global on `ℝ`). -/
lemma ramp1D_iteratedDeriv_bdd (k : ℕ) :
    ∃ M ≥ (1 : ℝ), ∀ l ≤ k, ∀ x : ℝ, |iteratedDeriv l ramp1D x| ≤ M := by
  have h1 : ∀ l : ℕ, ∃ Cl ≥ (0 : ℝ), ∀ x : ℝ, |iteratedDeriv l ramp1D x| ≤ Cl := fun l => by
    obtain ⟨Cl, hCl⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) 3) ((contDiff_iteratedDeriv_infty ramp1D_smooth l).continuous.abs.continuousOn)
    refine ⟨max (max Cl 1) 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : x ∈ Icc (0 : ℝ) 3
    · have h := hCl x hx; rw [Real.norm_eq_abs, abs_abs] at h
      exact h.trans ((le_max_left _ _).trans (le_max_left _ _))
    · rcases lt_or_ge x 0 with hlt | hge
      · have h0 : ramp1D =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
          filter_upwards [isOpen_Iio.mem_nhds (show x < 1 by linarith)] with y hy
          exact ramp1D_eq_zero_of_le_one (le_of_lt hy)
        rw [h0.iteratedDeriv_eq, congrFun (iteratedDeriv_const_zero' l) x, abs_zero]
        exact le_max_right _ _
      · have hgt : 3 < x := by by_contra h; push Not at h; exact hx ⟨hge, h⟩
        have h1' : ramp1D =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
          filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.2 (show (2 : ℝ) < x by linarith))] with y hy
          exact ramp1D_eq_one_of_ge_two (le_of_lt hy)
        rw [h1'.iteratedDeriv_eq]
        cases l with
        | zero => simp
        | succ l =>
          rw [congrFun (iteratedDeriv_const_one_of_pos (Nat.succ_pos l)) x, abs_zero]
          exact le_max_right _ _
  choose Cl hCl_nn hCl using h1
  refine ⟨1 + ∑ l ∈ Finset.range (k + 1), Cl l,
    by linarith [Finset.sum_nonneg (s := Finset.range (k + 1)) fun l _ => hCl_nn l],
    fun l hl x => ?_⟩
  exact (hCl l x).trans ((Finset.single_le_sum (f := Cl) (s := Finset.range (k + 1))
    (fun j _ => hCl_nn j) (Finset.mem_range.2 (by omega))).trans (by linarith))

/-- Uniform-in-`(b, c)` global `C^k` bound on `unitPlateau b c`! -/
lemma unitPlateau_iteratedDeriv_bdd (k : ℕ) :
    ∃ M ≥ (1 : ℝ), ∀ (b c : ℝ), ∀ l ≤ k, ∀ x : ℝ, |iteratedDeriv l (unitPlateau b c) x| ≤ M := by
  obtain ⟨Mr, hMr_ge1, hMr⟩ := ramp1D_iteratedDeriv_bdd k
  let M : ℝ := (2 : ℝ) ^ k * (Mr + 1) ^ 2
  have hM_ge1 : 1 ≤ M := by
    dsimp only [M]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
    have h2 : (1 : ℝ) ≤ (Mr + 1) ^ 2 := by nlinarith
    nlinarith
  refine ⟨M, hM_ge1, fun b c l hl x => ?_⟩
  let f1 : ℝ → ℝ := fun t => ramp1D (t - (b - 2))
  let f2 : ℝ → ℝ := fun t => 1 - ramp1D (t - (c - 1))
  have hf_eq : unitPlateau b c = fun t => f1 t * f2 t := funext fun t => by
    unfold unitPlateau; dsimp only [f1, f2]; congr 2 <;> ring
  rw [hf_eq]
  -- Leibniz formula for `iteratedDeriv l (f1 * f2) x`:
  have hleib : ∀ (n : ℕ) (x : ℝ), iteratedDeriv n (fun t => f1 t * f2 t) x =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * iteratedDeriv j f1 x * iteratedDeriv (n - j) f2 x := by
    intro n
    have hf1_cd : ContDiff ℝ ∞ f1 := ramp1D_smooth.comp (contDiff_id.sub contDiff_const)
    have hf2_cd : ContDiff ℝ ∞ f2 := contDiff_const.sub (ramp1D_smooth.comp (contDiff_id.sub contDiff_const))
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [iteratedDeriv_succ, show iteratedDeriv n (fun t => f1 t * f2 t) =
        fun t => ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * iteratedDeriv j f1 t * iteratedDeriv (n - j) f2 t
        from funext ih]
      have hdiff_j : ∀ j ∈ Finset.range (n + 1),
          HasDerivAt (fun t => (n.choose j : ℝ) * iteratedDeriv j f1 t * iteratedDeriv (n - j) f2 t)
            ((n.choose j : ℝ) * iteratedDeriv (j + 1) f1 x * iteratedDeriv (n - j) f2 x +
             (n.choose j : ℝ) * iteratedDeriv j f1 x * iteratedDeriv (n - j + 1) f2 x) x := fun j _ => by
        have hd1 : HasDerivAt (iteratedDeriv j f1) (iteratedDeriv (j + 1) f1 x) x := by
          rw [iteratedDeriv_succ]
          exact ((contDiff_iteratedDeriv_infty hf1_cd j).differentiable (by simp) x).hasDerivAt
        have hd2 : HasDerivAt (iteratedDeriv (n - j) f2) (iteratedDeriv (n - j + 1) f2 x) x := by
          rw [iteratedDeriv_succ]
          exact ((contDiff_iteratedDeriv_infty hf2_cd (n - j)).differentiable (by simp) x).hasDerivAt
        convert (hd1.const_mul (n.choose j : ℝ)).mul hd2 using 1
      rw [(HasDerivAt.fun_sum hdiff_j).deriv, Finset.sum_add_distrib]
      have h1 : (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * iteratedDeriv (j + 1) f1 x * iteratedDeriv (n - j) f2 x) =
          ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * iteratedDeriv (j + 1) f1 x * iteratedDeriv (n + 1 - (j + 1)) f2 x :=
        Finset.sum_congr rfl fun j _ => by rw [Nat.succ_sub_succ]
      have h2 : (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * iteratedDeriv j f1 x * iteratedDeriv (n - j + 1) f2 x) =
          ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * iteratedDeriv j f1 x * iteratedDeriv (n + 1 - j) f2 x :=
        Finset.sum_congr rfl fun j hj => by
          have : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          rw [show n - j + 1 = n + 1 - j by omega]
      rw [h1, h2,
        Finset.sum_range_succ' (f := fun j => ((n + 1).choose j : ℝ) * iteratedDeriv j f1 x * iteratedDeriv (n + 1 - j) f2 x) (n + 1),
        Finset.sum_range_succ' (f := fun j => (n.choose j : ℝ) * iteratedDeriv j f1 x * iteratedDeriv (n + 1 - j) f2 x) n,
        Finset.sum_range_succ (f := fun j => (n.choose j : ℝ) * iteratedDeriv (j + 1) f1 x * iteratedDeriv (n + 1 - (j + 1)) f2 x) n]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, Nat.cast_one]
      rw [Finset.sum_range_succ (f := fun j => ((n + 1).choose (j + 1) : ℝ) * iteratedDeriv (j + 1) f1 x *
        iteratedDeriv (n + 1 - (j + 1)) f2 x) n]
      simp only [Nat.choose_self, Nat.sub_self, Nat.cast_one]
      have hmid : (∑ j ∈ Finset.range n, (n.choose j : ℝ) * iteratedDeriv (j + 1) f1 x * iteratedDeriv (n + 1 - (j + 1)) f2 x) +
          (∑ j ∈ Finset.range n, (n.choose (j + 1) : ℝ) * iteratedDeriv (j + 1) f1 x * iteratedDeriv (n + 1 - (j + 1)) f2 x) =
          ∑ j ∈ Finset.range n, ((n + 1).choose (j + 1) : ℝ) * iteratedDeriv (j + 1) f1 x * iteratedDeriv (n + 1 - (j + 1)) f2 x := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [Nat.choose_succ_succ, Nat.cast_add]; ring
      linarith
  have hf1_bd : ∀ j ≤ k, |iteratedDeriv j f1 x| ≤ Mr + 1 := fun j hj => by
    dsimp only [f1]; rw [iteratedDeriv_comp_sub_const]; exact (hMr j hj _).trans (by linarith)
  have hf2_bd : ∀ j ≤ k, |iteratedDeriv j f2 x| ≤ Mr + 1 := fun j hj => by
    cases j with
    | zero =>
      dsimp only [f2]; rw [iteratedDeriv_zero]
      have hb := ramp1D_bounds (x - (c - 1))
      rw [abs_of_nonneg (by linarith)]; linarith
    | succ j =>
      have hderiv_sub : iteratedDeriv (j + 1) f2 x = -iteratedDeriv (j + 1) (fun t => ramp1D (t - (c - 1))) x := by
        have h1 : ∀ n : ℕ, 1 ≤ n → iteratedDeriv n (fun t => (1 : ℝ) - ramp1D (t - (c - 1))) =
            fun t => -iteratedDeriv n (fun t => ramp1D (t - (c - 1))) t := fun n hn => by
          cases n with
          | zero => omega
          | succ n =>
            induction n with
            | zero =>
              ext t; rw [iteratedDeriv_one, iteratedDeriv_one]
              have hd : HasDerivAt (fun s => (1 : ℝ) - ramp1D (s - (c - 1)))
                  (0 - deriv (fun s => ramp1D (s - (c - 1))) t) t :=
                (hasDerivAt_const t (1 : ℝ)).sub
                  (((ramp1D_smooth.comp (contDiff_id.sub contDiff_const)).differentiable (by simp) t).hasDerivAt)
              rw [hd.deriv, zero_sub]
            | succ n ih =>
              ext t
              rw [iteratedDeriv_succ, ih (Nat.succ_pos n)]
              rw [iteratedDeriv_succ (n := n + 1)]
              exact deriv.neg
        exact congrFun (h1 (j + 1) (Nat.succ_pos j)) x
      rw [hderiv_sub, abs_neg, iteratedDeriv_comp_sub_const]
      exact (hMr (j + 1) hj _).trans (by linarith)
  rw [hleib l x]
  calc |∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ) * iteratedDeriv j f1 x * iteratedDeriv (l - j) f2 x|
      ≤ ∑ j ∈ Finset.range (l + 1), |(l.choose j : ℝ) * iteratedDeriv j f1 x * iteratedDeriv (l - j) f2 x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ) * (Mr + 1) ^ 2 := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_le : j ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), sq, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hf1_bd j (hj_le.trans hl)) (hf2_bd (l - j) (by omega)) (abs_nonneg _) (by linarith))
          (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ l * (Mr + 1) ^ 2 := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ M := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hl) (sq_nonneg _)

/-- Periodic partition-of-unity bump `θ` for period `P₁ > 0`, supported in `Icc (1 + δ) (1 + P₁ + 2 * δ) ⊂ Ioo 1 (P₁ + 2)`
where `δ = min (1 / 4) (P₁ / 4)`, satisfying `θ x + θ (x + P₁) = 1` on `Icc (1 + δ) (1 + 2 * δ)` and `θ = 1` on
`Icc (1 + 2 * δ) (1 + P₁ + δ)`. -/
def periodicPartitionBump (P₁ : ℝ) (x : ℝ) : ℝ :=
  let δ := min (1 / 4 : ℝ) (P₁ / 4)
  ramp1D (1 + (x - (1 + δ)) / δ) * (1 - ramp1D (1 + (x - (1 + P₁ + δ)) / δ))

lemma periodicPartitionBump_props {P₁ : ℝ} (hP₁ : 0 < P₁) :
    let δ := min (1 / 4 : ℝ) (P₁ / 4)
    let θ := periodicPartitionBump P₁
    0 < δ ∧ 4 * δ ≤ P₁ ∧ 4 * δ ≤ 1 ∧
    ContDiff ℝ ∞ θ ∧
    (∀ x : ℝ, 0 ≤ θ x ∧ θ x ≤ 1) ∧
    (∀ x : ℝ, x ∉ Icc (1 + δ) (1 + P₁ + 2 * δ) → θ x = 0) ∧
    (∀ x ∈ Icc (1 + 2 * δ) (1 + P₁ + δ), θ x = 1) ∧
    (∀ x ∈ Ioo (1 + δ / 2) (1 + 2 * δ + δ / 2), θ x + θ (x + P₁) = 1) := by
  intro δ θ
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have h4δ_P : 4 * δ ≤ P₁ := by have := min_le_right (1 / 4 : ℝ) (P₁ / 4); linarith
  have h4δ_1 : 4 * δ ≤ 1 := by have := min_le_left (1 / 4 : ℝ) (P₁ / 4); linarith
  have hθ_cd : ContDiff ℝ ∞ θ :=
    (ramp1D_smooth.comp (contDiff_const.add ((contDiff_id.sub contDiff_const).div_const δ))).mul
      (contDiff_const.sub (ramp1D_smooth.comp (contDiff_const.add ((contDiff_id.sub contDiff_const).div_const δ))))
  have hθ_bd : ∀ x : ℝ, 0 ≤ θ x ∧ θ x ≤ 1 := fun x => by
    have h1 := ramp1D_bounds (1 + (x - (1 + δ)) / δ)
    have h2 := ramp1D_bounds (1 + (x - (1 + P₁ + δ)) / δ)
    dsimp only [θ, periodicPartitionBump]
    exact ⟨mul_nonneg h1.1 (by linarith), by nlinarith⟩
  have hθ_supp : ∀ x : ℝ, x ∉ Icc (1 + δ) (1 + P₁ + 2 * δ) → θ x = 0 := fun x hx => by
    dsimp only [θ, periodicPartitionBump]
    rcases lt_or_ge x (1 + δ) with h1 | h1
    · have hle : 1 + (x - (1 + δ)) / δ ≤ 1 := by
        have : (x - (1 + δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le
        linarith
      rw [ramp1D_eq_zero_of_le_one hle, zero_mul]
    · have h2 : 1 + P₁ + 2 * δ < x := by by_contra hc; push Not at hc; exact hx ⟨h1, hc⟩
      have hge : 2 ≤ 1 + (x - (1 + P₁ + δ)) / δ := by
        have : 1 ≤ (x - (1 + P₁ + δ)) / δ := (one_le_div hδ_pos).2 (by linarith)
        linarith
      rw [ramp1D_eq_one_of_ge_two hge, sub_self, mul_zero]
  have hθ_one : ∀ x ∈ Icc (1 + 2 * δ) (1 + P₁ + δ), θ x = 1 := fun x hx => by
    dsimp only [θ, periodicPartitionBump]
    have h1 : 2 ≤ 1 + (x - (1 + δ)) / δ := by
      have : 1 ≤ (x - (1 + δ)) / δ := (one_le_div hδ_pos).2 (by linarith [hx.1])
      linarith
    have h2 : 1 + (x - (1 + P₁ + δ)) / δ ≤ 1 := by
      have : (x - (1 + P₁ + δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hδ_pos.le
      linarith
    rw [ramp1D_eq_one_of_ge_two h1, ramp1D_eq_zero_of_le_one h2]; ring
  have hθ_sum : ∀ x ∈ Ioo (1 + δ / 2) (1 + 2 * δ + δ / 2), θ x + θ (x + P₁) = 1 := fun x hx => by
    dsimp only [θ, periodicPartitionBump]
    have h1 : 1 + (x - (1 + P₁ + δ)) / δ ≤ 1 := by
      have : (x - (1 + P₁ + δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2, h4δ_P]) hδ_pos.le
      linarith
    have h2 : 2 ≤ 1 + (x + P₁ - (1 + δ)) / δ := by
      have : 1 ≤ (x + P₁ - (1 + δ)) / δ := (one_le_div hδ_pos).2 (by linarith [hx.1, h4δ_P])
      linarith
    rw [ramp1D_eq_zero_of_le_one h1, ramp1D_eq_one_of_ge_two h2,
      show x + P₁ - (1 + P₁ + δ) = x - (1 + δ) by ring]
    ring
  exact ⟨hδ_pos, h4δ_P, h4δ_1, hθ_cd, hθ_bd, hθ_supp, hθ_one, hθ_sum⟩

/-! ### Section 2: Period-Restriction + Dilation Theorem `hmCylJ_of_eqOn_period_dilateX` -/

set_option maxHeartbeats 400000 in
/-- **Period-restriction + horizontal-dilation transfer for `HmCylJ` (NO smoothness required on `F` or `G`!):**
If `0 < P₁`, `2 * (P₁ + 3) < P₂`, `r ∈ [1/2, 2]`, `F` is `P₁`-periodic & integrable on `cylμ P₁`,
`HmCylJ P₂ lo hi k k G A` (`0 ≤ A`), and `F q = G (q.1 / r, q.2)` for all `q.1 ∈ Icc 1 (P₁ + 2)` and `q.2 ∈ cylE lo hi`,
then `HmCylJ P₁ lo hi k k F (2 ^ (k + 1) * A)`! -/
theorem hmCylJ_of_eqOn_period_dilateX {P₁ P₂ lo hi r A : ℝ} {k : ℕ}
    (hP₁ : 0 < P₁) (hP₂ : 2 * (P₁ + 3) < P₂) (hlo : 0 < lo) (hlt : lo < hi)
    (hr_lo : 1 / 2 ≤ r) (hr_hi : r ≤ 2) (_hA : 0 ≤ A)
    {F G : ℝ × ℝ → ℝ}
    (hF_per : ∀ x y : ℝ, F (x + P₁, y) = F (x, y))
    (hF_int : Integrable F (cylμ P₁ lo hi))
    (hG_hm : HmCylJ P₂ lo hi k k G A)
    (heq : ∀ q : ℝ × ℝ, q.1 ∈ Icc 1 (P₁ + 2) → q.2 ∈ cylE lo hi → F q = G (q.1 / r, q.2)) :
    HmCylJ P₁ lo hi k k F ((2 : ℝ) ^ (k + 1) * A) := by
  have hP₂_pos : 0 < P₂ := by linarith
  have hr_pos : 0 < r := by linarith
  let μ₁ := cylμ P₁ lo hi
  let μ₂ := cylμ P₂ lo hi
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_cylμ hP₁ hlo hlt
  have : IsFiniteMeasure μ₂ := isFiniteMeasure_cylμ hP₂_pos hlo hlt
  obtain ⟨hδ_pos, h4δ_P, h4δ_1, hθ_cd, hθ_bd, hθ_supp, hθ_one, hθ_sum⟩ :=
    periodicPartitionBump_props hP₁
  set δ : ℝ := min (1 / 4 : ℝ) (P₁ / 4)
  set θ : ℝ → ℝ := periodicPartitionBump P₁
  -- Derivative antisymmetry / support of `iteratedDeriv l θ` for `l ≥ 1`:
  have hθ_deriv_anti : ∀ l : ℕ, 1 ≤ l → ∀ x ∈ Icc (1 + δ) (1 + 2 * δ),
      iteratedDeriv l θ (x + P₁) = -iteratedDeriv l θ x := fun l hl x hx => by
    have hnhd : (fun t => θ t + θ (t + P₁)) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo (1 + δ / 2) (1 + 2 * δ + δ / 2) from
        ⟨by linarith [hx.1], by linarith [hx.2]⟩)] with t ht
      exact hθ_sum t ht
    have h0 : iteratedDeriv l (fun t => θ t + θ (t + P₁)) x = 0 := by
      rw [hnhd.iteratedDeriv_eq, congrFun (iteratedDeriv_const_one_of_pos hl) x]
    have hadd : iteratedDeriv l (fun t => θ t + θ (t + P₁)) x =
        iteratedDeriv l θ x + iteratedDeriv l (fun t => θ (t + P₁)) x := by
      have hlin : ∀ n : ℕ, iteratedDeriv n (fun t => θ t + θ (t + P₁)) =
          fun t => iteratedDeriv n θ t + iteratedDeriv n (fun s => θ (s + P₁)) t := fun n => by
        induction n with
        | zero => ext t; simp
        | succ n ih =>
          ext t; rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, ih]
          have hd1 := ((contDiff_iteratedDeriv_infty hθ_cd n).differentiable (by simp) t).hasDerivAt
          have hd2 := ((contDiff_iteratedDeriv_infty (hθ_cd.comp (contDiff_id.add (contDiff_const (c := P₁)))) n).differentiable (by simp) t).hasDerivAt
          exact (hd1.add hd2).deriv
      exact congrFun (hlin l) x
    rw [hadd, iteratedDeriv_comp_add_const] at h0
    linarith
  have hθ_deriv_zero_mid : ∀ l : ℕ, 1 ≤ l → ∀ x : ℝ,
      x ∉ Icc (1 + δ) (1 + 2 * δ) → x ∉ Icc (1 + P₁ + δ) (1 + P₁ + 2 * δ) →
      iteratedDeriv l θ x = 0 := fun l hl x hx1 hx2 => by
    by_cases hlt1 : x < 1 + δ
    · have h0 : θ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [isOpen_Iio.mem_nhds hlt1] with t ht
        exact hθ_supp t (fun h => not_lt.2 h.1 ht)
      rw [h0.iteratedDeriv_eq, congrFun (iteratedDeriv_const_zero' l) x]
    · push Not at hlt1
      have hgt1 : 1 + 2 * δ < x := by by_contra h; push Not at h; exact hx1 ⟨hlt1, h⟩
      by_cases hlt2 : x < 1 + P₁ + δ
      · have h1 : θ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt1, hlt2⟩] with t ht
          exact hθ_one t ⟨ht.1.le, ht.2.le⟩
        rw [h1.iteratedDeriv_eq, congrFun (iteratedDeriv_const_one_of_pos hl) x]
      · push Not at hlt2
        have hgt2 : 1 + P₁ + 2 * δ < x := by by_contra h; push Not at h; exact hx2 ⟨hlt2, h⟩
        have h0 : θ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
          filter_upwards [isOpen_Ioi.mem_nhds hgt2] with t ht
          exact hθ_supp t (fun h => not_lt.2 h.2 ht)
        rw [h0.iteratedDeriv_eq, congrFun (iteratedDeriv_const_zero' l) x]
  -- Core step: for every `i + j ≤ k`, `weakL2Cyl P₁ lo hi i j F ≤ 2 ^ (i + 1) * weakL2Cyl P₂ lo hi i j G`!
  have hweak_le : ∀ i j : ℕ, i + j ≤ k →
      weakL2Cyl P₁ lo hi i j F ≤ ENNReal.ofReal ((2 : ℝ) ^ (i + 1)) * weakL2Cyl P₂ lo hi i j G := by
    intro i j _hij
    unfold weakL2Cyl
    refine iSup_le fun ⟨ψ, hψ_test, hψ_L2⟩ => ?_
    -- Build dilated `P₂`-periodic test function `ψ_dil(u, y) = perMod P₂ (fun q => (1/√2) * r * θ (r * q.1) * ψ (r * q.1, q.2))`!
    -- Support of `u ↦ θ (r * u)` is in `Icc ((1 + δ) / r) ((1 + P₁ + 2 * δ) / r) ⊂ Ioo 0 P₂`!
    have ha_pos : 0 < (1 + δ) / r := by positivity
    have hab : (1 + δ) / r < (1 + P₁ + 2 * δ) / r := div_lt_div_of_pos_right (by linarith) hr_pos
    have hb_lt : (1 + P₁ + 2 * δ) / r < P₂ := by
      have h1 : (1 + P₁ + 2 * δ) / r ≤ 2 * (1 + P₁ + 2 * δ) := by rw [div_le_iff₀ hr_pos]; nlinarith
      linarith
    let c_norm : ℝ := r / √2
    have hcnorm_pos : 0 < c_norm := by dsimp only [c_norm]; positivity
    let φ_raw : ℝ × ℝ → ℝ := fun q => c_norm * (θ (r * q.1) * ψ (r * q.1, q.2))
    let φ : ℝ × ℝ → ℝ := perMod P₂ φ_raw
    have hφ_raw_cd : ContDiff ℝ ∞ φ_raw :=
      contDiff_const.mul ((hθ_cd.comp (contDiff_const.mul contDiff_fst)).mul
        (hψ_test.1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)))
    have hφ_raw_supp : ∀ q : ℝ × ℝ, q.1 ∉ Icc ((1 + δ) / r) ((1 + P₁ + 2 * δ) / r) → φ_raw q = 0 := fun q hq => by
      have hnot : r * q.1 ∉ Icc (1 + δ) (1 + P₁ + 2 * δ) := fun h => hq
        ⟨(div_le_iff₀ hr_pos).2 (by linarith [h.1]), (le_div_iff₀ hr_pos).2 (by linarith [h.2])⟩
      dsimp only [φ_raw]; rw [hθ_supp (r * q.1) hnot, zero_mul, mul_zero]
    have hφ_test : IsTestCyl P₂ lo hi φ := by
      obtain ⟨δψ, hδψ_pos, hδψ⟩ := hψ_test.2.2
      refine ⟨perMod_contDiff hP₂_pos ha_pos hab hb_lt hφ_raw_cd hφ_raw_supp,
        perMod_periodic hP₂_pos φ_raw, ⟨δψ, hδψ_pos, fun q hq => ?_⟩⟩
      dsimp only [φ, perMod, φ_raw]
      rw [hδψ (r * (q.1 - ↑⌊q.1 / P₂⌋ * P₂), q.2) hq, mul_zero, mul_zero]
    -- Show `∫ q, φ q ^ 2 ∂μ₂ ≤ 1`:
    have hφ_L2 : ∫ q, φ q ^ 2 ∂μ₂ ≤ 1 := by
      -- On `Ioc 0 P₂`, `φ q = φ_raw q` a.e. (off the singleton `q.1 = P₂`):
      have hae_φ : ∀ᵐ q ∂μ₂, φ q ^ 2 = φ_raw q ^ 2 := by
        dsimp only [μ₂]; rw [cylμ_eq_restrict]
        have hne_pt : ∀ᵐ x ∂(volume.restrict (Ioc 0 P₂)), x ≠ P₂ := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          have : ({P₂} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton _
          filter_upwards [this] with x hx _; exact hx
        have h1 : ∀ᵐ q ∂(volume.restrict (Ioc 0 P₂ ×ˢ cylE lo hi)), q.1 ∈ Ioo 0 P₂ := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
          exact (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)).2 (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_pt] with x hx hne
            exact Eventually.of_forall fun _ => ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩)
        filter_upwards [h1] with q hq
        dsimp only [φ]; rw [perMod_eq_of_mem hP₂_pos φ_raw hq.1.le hq.2]
      rw [integral_congr_ae hae_φ]
      have hφ_int : Integrable (fun q => φ_raw q ^ 2) μ₂ := by
        obtain ⟨Mφ, hMφ⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (s := Icc 0 P₂ ×ˢ Icc (-hi) hi) (hφ_raw_cd.continuous.pow 2).continuousOn
        refine (integrable_const (max Mφ 0)).mono' (hφ_raw_cd.continuous.pow 2).aestronglyMeasurable ?_
        dsimp only [μ₂]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
        have hq' : q ∈ Icc 0 P₂ ×ˢ Icc (-hi) hi := by
          refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
          rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
        exact (hMφ q hq').trans (le_max_left _ _)
      dsimp only [μ₂, cylμ]
      rw [MeasureTheory.integral_prod_symm _ hφ_int]
      have hinner_y : ∀ y : ℝ, ∫ u in Ioc 0 P₂, φ_raw (u, y) ^ 2 ≤ ∫ x in Ioc 0 P₁, ψ (x, y) ^ 2 := fun y => by
        -- `φ_raw (u, y) ^ 2 = (r² / 2) * θ (r * u) ^ 2 * ψ (r * u, y) ^ 2`, supported on `Ioc 0 P₂`, so equals `∫ u : ℝ`!
        have hsupp_u : ∀ u : ℝ, u ∉ Ioc 0 P₂ → φ_raw (u, y) ^ 2 = 0 := fun u hu => by
          have hnot : u ∉ Icc ((1 + δ) / r) ((1 + P₁ + 2 * δ) / r) := fun h =>
            hu ⟨lt_of_lt_of_le ha_pos h.1, h.2.trans hb_lt.le⟩
          rw [hφ_raw_supp (u, y) hnot]; norm_num
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_u]
        have hsub := Measure.integral_comp_mul_left (g := fun x => (c_norm * (θ x * ψ (x, y))) ^ 2) r
        simp only [abs_inv, abs_of_pos hr_pos, smul_eq_mul] at hsub
        dsimp only [φ_raw]
        rw [hsub]
        have hcn_sq : r⁻¹ * c_norm ^ 2 = r / 2 := by
          dsimp only [c_norm]; rw [div_pow, Real.sq_sqrt zero_le_two]; field_simp [hr_pos.ne']
        have hrew : (fun x : ℝ => (c_norm * (θ x * ψ (x, y))) ^ 2) =
            fun x => c_norm ^ 2 * (θ x ^ 2 * ψ (x, y) ^ 2) := funext fun _ => by ring
        rw [hrew, integral_const_mul, ← mul_assoc, hcn_sq]
        have hle1 : r / 2 ≤ 1 := by linarith
        have hθψ_int : Integrable (fun x => θ x * ψ (x, y) ^ 2) volume := by
          have hcont : Continuous (fun x => θ x * ψ (x, y) ^ 2) :=
            hθ_cd.continuous.mul ((hψ_test.1.continuous.comp (continuous_id.prodMk continuous_const)).pow 2)
          have hsupp : ∀ x, x ∉ Icc (1 + δ) (1 + P₁ + 2 * δ) → θ x * ψ (x, y) ^ 2 = 0 := fun x hx => by
            rw [hθ_supp x hx, zero_mul]
          have hind : (Icc (1 + δ) (1 + P₁ + 2 * δ)).indicator (fun x => θ x * ψ (x, y) ^ 2) =
              fun x => θ x * ψ (x, y) ^ 2 := funext fun x => by
            by_cases hx : x ∈ Icc (1 + δ) (1 + P₁ + 2 * δ)
            · simp [Set.indicator_of_mem hx]
            · rw [Set.indicator_of_notMem hx, hsupp x hx]
          rw [← hind, integrable_indicator_iff measurableSet_Icc]
          exact hcont.continuousOn.integrableOn_Icc
        have hθ2_int : Integrable (fun x => θ x ^ 2 * ψ (x, y) ^ 2) volume := by
          refine hθψ_int.mono' (hθ_cd.continuous.pow 2 |>.mul
            ((hψ_test.1.continuous.comp (continuous_id.prodMk continuous_const)).pow 2)).aestronglyMeasurable
            (Eventually.of_forall fun x => ?_)
          have hb := hθ_bd x
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        have hstep1 : ∫ x : ℝ, θ x ^ 2 * ψ (x, y) ^ 2 ≤ ∫ x : ℝ, θ x * ψ (x, y) ^ 2 :=
          integral_mono hθ2_int hθψ_int fun x => by
            have hb := hθ_bd x; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        -- Compute `∫ x : ℝ, θ x * ψ (x, y) ^ 2 = ∫ x in Ioc 0 P₁, ψ (x, y) ^ 2` by splitting `[1 + δ, 1 + P₁ + 2δ]`!
        have hpart : ∫ x : ℝ, θ x * ψ (x, y) ^ 2 = ∫ x in Ioc 0 P₁, ψ (x, y) ^ 2 := by
          have hsupp : ∀ x, x ∉ Ioc (1 + δ) (1 + P₁ + 2 * δ) → θ x * ψ (x, y) ^ 2 = 0 := fun x hx => by
            by_cases h1 : x = 1 + δ
            · subst h1
              have hle : 1 + (1 + δ - (1 + δ)) / δ ≤ 1 := by simp
              dsimp only [θ, periodicPartitionBump]; rw [ramp1D_eq_zero_of_le_one hle, zero_mul, zero_mul]
            · have hnot : x ∉ Icc (1 + δ) (1 + P₁ + 2 * δ) := fun h => hx ⟨lt_of_le_of_ne h.1 (Ne.symm h1), h.2⟩
              rw [hθ_supp x hnot, zero_mul]
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
          have hcont_θψ : Continuous (fun x => θ x * ψ (x, y) ^ 2) :=
            hθ_cd.continuous.mul ((hψ_test.1.continuous.comp (continuous_id.prodMk continuous_const)).pow 2)
          have hcont_ψ2 : Continuous (fun x => ψ (x, y) ^ 2) :=
            (hψ_test.1.continuous.comp (continuous_id.prodMk continuous_const)).pow 2
          have hper_ψ2 : Function.Periodic (fun x => ψ (x, y) ^ 2) P₁ := fun x => by
            dsimp only; rw [hψ_test.2.1 x y]
          have hle1 : 1 + δ ≤ 1 + 2 * δ := by linarith
          have hle2 : 1 + 2 * δ ≤ 1 + P₁ + δ := by linarith
          have hle3 : 1 + P₁ + δ ≤ 1 + P₁ + 2 * δ := by linarith
          rw [← intervalIntegral.integral_of_le (hle1.trans (hle2.trans hle3)),
            ← intervalIntegral.integral_add_adjacent_intervals
              (hcont_θψ.intervalIntegrable (1 + δ) (1 + P₁ + δ))
              (hcont_θψ.intervalIntegrable (1 + P₁ + δ) (1 + P₁ + 2 * δ)),
            ← intervalIntegral.integral_add_adjacent_intervals
              (hcont_θψ.intervalIntegrable (1 + δ) (1 + 2 * δ))
              (hcont_θψ.intervalIntegrable (1 + 2 * δ) (1 + P₁ + δ))]
          -- Shift third interval `[1 + P₁ + δ, 1 + P₁ + 2 * δ]` back by `P₁`:
          have hshift3 : ∫ x in (1 + P₁ + δ)..(1 + P₁ + 2 * δ), θ x * ψ (x, y) ^ 2 =
              ∫ x in (1 + δ)..(1 + 2 * δ), θ (x + P₁) * ψ (x, y) ^ 2 := by
            have h1 := intervalIntegral.integral_comp_add_right (fun x => θ x * ψ (x, y) ^ 2) P₁
              (a := 1 + δ) (b := 1 + 2 * δ)
            rw [show 1 + δ + P₁ = 1 + P₁ + δ by ring, show 1 + 2 * δ + P₁ = 1 + P₁ + 2 * δ by ring] at h1
            rw [← h1]
            exact intervalIntegral.integral_congr fun x _ => by rw [hψ_test.2.1 x y]
          have hcont_θsh : Continuous (fun x => θ (x + P₁) * ψ (x, y) ^ 2) :=
            (hθ_cd.continuous.comp (continuous_id.add continuous_const)).mul hcont_ψ2
          rw [hshift3, add_right_comm,
            ← intervalIntegral.integral_add (hcont_θψ.intervalIntegrable _ _)
              (hcont_θsh.intervalIntegrable _ _)]
          have hcomb1 : ∫ x in (1 + δ)..(1 + 2 * δ), (θ x * ψ (x, y) ^ 2 + θ (x + P₁) * ψ (x, y) ^ 2) =
              ∫ x in (1 + δ)..(1 + 2 * δ), ψ (x, y) ^ 2 := by
            refine intervalIntegral.integral_congr fun x hx => ?_
            rw [Set.uIcc_of_le hle1] at hx
            have hs := hθ_sum x ⟨by linarith [hx.1], by linarith [hx.2]⟩
            rw [← add_mul, hs, one_mul]
          have hcomb2 : ∫ x in (1 + 2 * δ)..(1 + P₁ + δ), θ x * ψ (x, y) ^ 2 =
              ∫ x in (1 + 2 * δ)..(1 + P₁ + δ), ψ (x, y) ^ 2 := by
            refine intervalIntegral.integral_congr fun x hx => ?_
            rw [Set.uIcc_of_le hle2] at hx
            rw [hθ_one x hx, one_mul]
          rw [hcomb1, hcomb2, intervalIntegral.integral_add_adjacent_intervals
              (hcont_ψ2.intervalIntegrable _ _) (hcont_ψ2.intervalIntegrable _ _),
            show 1 + P₁ + δ = (1 + δ) + P₁ by ring,
            show ∫ x in (1 + δ)..((1 + δ) + P₁), ψ (x, y) ^ 2 = ∫ x in (0 : ℝ)..(0 + P₁), ψ (x, y) ^ 2 from
              hper_ψ2.intervalIntegral_add_eq (1 + δ) 0,
            zero_add, intervalIntegral.integral_of_le hP₁.le]
        have hnn : 0 ≤ ∫ x : ℝ, θ x ^ 2 * ψ (x, y) ^ 2 := integral_nonneg fun _ => by positivity
        calc r / 2 * ∫ x : ℝ, θ x ^ 2 * ψ (x, y) ^ 2
            ≤ 1 * ∫ x : ℝ, θ x ^ 2 * ψ (x, y) ^ 2 := mul_le_mul_of_nonneg_right hle1 hnn
          _ = ∫ x : ℝ, θ x ^ 2 * ψ (x, y) ^ 2 := one_mul _
          _ ≤ ∫ x : ℝ, θ x * ψ (x, y) ^ 2 := hstep1
          _ = ∫ x in Ioc 0 P₁, ψ (x, y) ^ 2 := hpart
      have hψ2_int : Integrable (fun q => ψ q ^ 2) μ₁ := by
        obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (s := Icc 0 P₁ ×ˢ Icc (-hi) hi) (hψ_test.1.continuous.pow 2).continuousOn
        refine (integrable_const (max Mψ 0)).mono' (hψ_test.1.continuous.pow 2).aestronglyMeasurable ?_
        dsimp only [μ₁]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
        have hq' : q ∈ Icc 0 P₁ ×ˢ Icc (-hi) hi := by
          refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
          rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
        exact (hMψ q hq').trans (le_max_left _ _)
      calc ∫ y in cylE lo hi, ∫ u in Ioc 0 P₂, φ_raw (u, y) ^ 2
          ≤ ∫ y in cylE lo hi, ∫ x in Ioc 0 P₁, ψ (x, y) ^ 2 :=
            setIntegral_mono_on hφ_int.integral_prod_right hψ2_int.integral_prod_right
              (cylE_measurableSet lo hi) (fun y _ => hinner_y y)
        _ = ∫ q, ψ q ^ 2 ∂μ₁ := (MeasureTheory.integral_prod_symm _ hψ2_int).symm
        _ ≤ 1 := hψ_L2
    -- Now prove the exact pairing identity:
    -- `∫ q, G q * dxyAux i j φ q ∂μ₂ = (r ^ i / √2) * ∫ q, F q * dxyAux i j ψ q ∂μ₁`!
    have hpair : ∫ q, G q * TailDxT.dxyAux i j φ q ∂μ₂ =
        (r ^ i / √2) * ∫ q, F q * TailDxT.dxyAux i j ψ q ∂μ₁ := by
      -- On `Ioo 0 P₂`, `dxyAux i j φ q = dxyAux i j φ_raw q = c_norm * r^i * dxyAux i j (fun p => θ p.1 * ψ p) (r * q.1, q.2)`:
      have hφ_dxy : ∀ q : ℝ × ℝ, q.1 ∈ Ioo 0 P₂ →
          TailDxT.dxyAux i j φ q =
            c_norm * r ^ i * TailDxT.dxyAux i j (fun p => θ p.1 * ψ p) (r * q.1, q.2) := fun q hq => by
        have hnhd : φ =ᶠ[𝓝 q] φ_raw := by
          have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < P₂} :=
            show IsOpen ({p : ℝ × ℝ | 0 < p.1} ∩ {p : ℝ × ℝ | p.1 < P₂}) from
              (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
          filter_upwards [hopen.mem_nhds hq] with p hp
          exact perMod_eq_of_mem hP₂_pos φ_raw hp.1.le hp.2
        have hfd : iteratedFDeriv ℝ (i + j) φ q = iteratedFDeriv ℝ (i + j) φ_raw q :=
          (hnhd.iteratedFDeriv ℝ (i + j)).eq_of_nhds
        have h1 : TailDxT.dxyAux i j φ q = TailDxT.dxyAux i j φ_raw q := by
          dsimp only [TailDxT.dxyAux]; rw [hfd]
        rw [h1]
        have hcmul : TailDxT.dxyAux i j φ_raw q =
            c_norm * TailDxT.dxyAux i j (fun p => (fun s : ℝ × ℝ => θ s.1 * ψ s) (p.1 / r⁻¹, p.2)) q := by
          let g_raw : ℝ × ℝ → ℝ := fun p => (fun s : ℝ × ℝ => θ s.1 * ψ s) (p.1 / r⁻¹, p.2)
          have hg_raw_cd : ContDiff ℝ ∞ g_raw :=
            ((hθ_cd.comp contDiff_fst).mul hψ_test.1).comp ((contDiff_fst.div_const r⁻¹).prodMk contDiff_snd)
          have hfn : φ_raw = c_norm • g_raw := by
            ext p; dsimp only [φ_raw, g_raw, Pi.smul_apply]; simp [div_inv_eq_mul, mul_comm]
          change TailDxT.dxyAux i j φ_raw q = c_norm * TailDxT.dxyAux i j g_raw q
          rw [hfn]; dsimp only [TailDxT.dxyAux]
          rw [iteratedFDeriv_const_smul_apply (hg_raw_cd.of_le (by simp)).contDiffAt]
          simp [smul_eq_mul]
        have hθψ_cd : ContDiff ℝ ∞ (fun s : ℝ × ℝ => θ s.1 * ψ s) :=
          (hθ_cd.comp contDiff_fst).mul hψ_test.1
        rw [hcmul, dxyAux_dilateX i j (inv_ne_zero hr_pos.ne') hθψ_cd q,
          inv_inv, div_inv_eq_mul, mul_comm q.1 r, mul_assoc]
      have hae_G : ∀ᵐ q ∂μ₂, G q * TailDxT.dxyAux i j φ q =
          G q * (c_norm * r ^ i * TailDxT.dxyAux i j (fun p => θ p.1 * ψ p) (r * q.1, q.2)) := by
        dsimp only [μ₂]; rw [cylμ_eq_restrict]
        have hne_pt : ∀ᵐ x ∂(volume.restrict (Ioc 0 P₂)), x ≠ P₂ := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          have : ({P₂} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton _
          filter_upwards [this] with x hx _; exact hx
        have h1 : ∀ᵐ q ∂(volume.restrict (Ioc 0 P₂ ×ˢ cylE lo hi)), q.1 ∈ Ioo 0 P₂ := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
          exact (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)).2 (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_pt] with x hx hne
            exact Eventually.of_forall fun _ => ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩)
        filter_upwards [h1] with q hq
        rw [hφ_dxy q hq]
      rw [integral_congr_ae hae_G]
      -- Integrability of the LHS on `μ₂` and RHS on `μ₁`:
      have hG_prod_int : Integrable (fun q : ℝ × ℝ =>
          G q * (c_norm * r ^ i * TailDxT.dxyAux i j (fun p => θ p.1 * ψ p) (r * q.1, q.2))) μ₂ := by
        have hcont : Continuous (fun q : ℝ × ℝ => c_norm * r ^ i * TailDxT.dxyAux i j (fun p => θ p.1 * ψ p) (r * q.1, q.2)) := by
          let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
          have h1 : Continuous (TailDxT.dxyAux i j (fun p => θ p.1 * ψ p)) :=
            (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
              (((hθ_cd.comp contDiff_fst).mul hψ_test.1).continuous_iteratedFDeriv (by simp))
          exact continuous_const.mul (h1.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd))
        obtain ⟨Mb, hMb⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (s := Icc 0 P₂ ×ˢ Icc (-hi) hi) hcont.continuousOn
        refine (hG_hm.1.norm.const_mul (max Mb 0)).mono' (hG_hm.1.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
        rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
        have hq' : q ∈ Icc 0 P₂ ×ˢ Icc (-hi) hi := by
          refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
          rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
        rw [norm_mul, mul_comm (max Mb 0)]
        exact mul_le_mul_of_nonneg_left ((hMb q hq').trans (le_max_left _ _)) (norm_nonneg _)
      have hF_prod_int : Integrable (fun q : ℝ × ℝ => F q * TailDxT.dxyAux i j ψ q) μ₁ := by
        let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
        have hcont : Continuous (TailDxT.dxyAux i j ψ) :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
            (hψ_test.1.continuous_iteratedFDeriv (by simp))
        obtain ⟨Mb, hMb⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (s := Icc 0 P₁ ×ˢ Icc (-hi) hi) hcont.continuousOn
        refine (hF_int.norm.const_mul (max Mb 0)).mono' (hF_int.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
        rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
        have hq' : q ∈ Icc 0 P₁ ×ˢ Icc (-hi) hi := by
          refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
          rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
        rw [norm_mul, mul_comm (max Mb 0)]
        exact mul_le_mul_of_nonneg_left ((hMb q hq').trans (le_max_left _ _)) (norm_nonneg _)
      -- Fubini on both sides!
      dsimp only [μ₂, μ₁, cylμ]
      rw [MeasureTheory.integral_prod_symm _ hG_prod_int, MeasureTheory.integral_prod_symm _ hF_prod_int,
        ← integral_const_mul]
      -- For a.e. `y ∈ cylE lo hi`, `x ↦ F (x, y)` is `IntegrableOn` `Ioc 0 P₁` (hence on `Ioc (1 + δ) (1 + P₁ + 2δ)`),
      -- and the 1D `x`-integral matches identically!
      have hae_Fy : ∀ᵐ y ∂(volume.restrict (cylE lo hi)),
          IntegrableOn (fun x => F (x, y)) (Ioc 0 P₁) volume :=
        (MeasureTheory.integrable_prod_iff' hF_int.aestronglyMeasurable).1 hF_int |>.1
      refine setIntegral_congr_ae (cylE_measurableSet lo hi) ?_
      filter_upwards [ae_restrict_iff' (cylE_measurableSet lo hi) |>.1 hae_Fy] with y hFy hy
      have hFy' : IntegrableOn (fun x => F (x, y)) (Ioc 0 P₁) volume := hFy hy
      -- Change variable `x = r * u` in the LHS `u`-integral!
      have hsupp_dxy : ∀ x : ℝ, x ∉ Icc (1 + δ) (1 + P₁ + 2 * δ) →
          TailDxT.dxyAux i j (fun p => θ p.1 * ψ p) (x, y) = 0 := fun x hx => by
        rw [dxyAux_mul_fst i j hθ_cd hψ_test.1 (x, y)]
        refine Finset.sum_eq_zero fun l _ => ?_
        have h0 : iteratedDeriv l θ x = 0 := by
          have hnhd : θ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
            filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with t ht; exact hθ_supp t ht
          rw [hnhd.iteratedDeriv_eq, congrFun (iteratedDeriv_const_zero' l) x]
        rw [h0, mul_zero, zero_mul]
      have hsupp_u : ∀ u : ℝ, u ∉ Ioc 0 P₂ →
          G (u, y) * (c_norm * r ^ i * TailDxT.dxyAux i j (fun p => θ p.1 * ψ p) (r * u, y)) = 0 := fun u hu => by
        have hnot : r * u ∉ Icc (1 + δ) (1 + P₁ + 2 * δ) := fun h =>
          hu ⟨by have : (1 + δ) / r ≤ u := (div_le_iff₀ hr_pos).2 (by linarith [h.1]); linarith,
              by have : u ≤ (1 + P₁ + 2 * δ) / r := (le_div_iff₀ hr_pos).2 (by linarith [h.2]); linarith⟩
        rw [hsupp_dxy (r * u) hnot, mul_zero, mul_zero]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_u]
      have hsub_x := Measure.integral_comp_mul_left (g := fun x =>
        G (x / r, y) * (c_norm * r ^ i * TailDxT.dxyAux i j (fun p => θ p.1 * ψ p) (x, y))) r
      simp only [abs_inv, abs_of_pos hr_pos, smul_eq_mul, mul_div_cancel_left₀ _ hr_pos.ne'] at hsub_x
      rw [hsub_x]
      have hconst : r⁻¹ * (c_norm * r ^ i) = r ^ i / √2 := by
        dsimp only [c_norm]; field_simp [hr_pos.ne']
      have hrew1 : (fun x : ℝ => G (x / r, y) * (c_norm * r ^ i * TailDxT.dxyAux i j (fun p => θ p.1 * ψ p) (x, y))) =
          fun x => (c_norm * r ^ i) * (F (x, y) * TailDxT.dxyAux i j (fun p => θ p.1 * ψ p) (x, y)) := by
        ext x
        by_cases hx : x ∈ Icc (1 + δ) (1 + P₁ + 2 * δ)
        · have hx12 : x ∈ Icc 1 (P₁ + 2) := ⟨by linarith [hx.1], by linarith [hx.2, h4δ_1]⟩
          rw [← heq (x, y) hx12 hy]; ring
        · rw [hsupp_dxy x hx]; ring
      rw [hrew1, integral_const_mul, ← mul_assoc, hconst]
      congr 1
      -- Finally prove `∫ x : ℝ, F (x, y) * dxyAux i j (θ * ψ) (x, y) = ∫ x in Ioc 0 P₁, F (x, y) * dxyAux i j ψ (x, y)`!
      -- Expand `dxyAux i j (θ * ψ)` by `dxyAux_mul_fst`: all `l ≥ 1` terms vanish by antisymmetry of `iteratedDeriv l θ`!
      have hF_per_y : Function.Periodic (fun x => F (x, y)) P₁ := fun x => hF_per x y
      have hF_int_shift : ∀ a b : ℝ, IntegrableOn (fun x => F (x, y)) (Ioc a b) volume := fun a b => by
        let k₁ : ℤ := ⌊a / P₁⌋
        let k₂ : ℤ := ⌈b / P₁⌉
        have hcover : Ioc a b ⊆ ⋃ m ∈ Finset.Ico (k₁ - 1) (k₂ + 1), Ioc ((m : ℝ) * P₁) (((m : ℝ) + 1) * P₁) := by
          intro x hx
          let m : ℤ := ⌊x / P₁⌋
          have hm_lo : (m : ℝ) * P₁ ≤ x := (le_div_iff₀ hP₁).1 (Int.floor_le (x / P₁))
          have hm_hi : x < ((m : ℝ) + 1) * P₁ := by
            have := (div_lt_iff₀ hP₁).1 (Int.lt_floor_add_one (x / P₁)); linarith
          have hk1_le : k₁ ≤ m := Int.floor_mono (div_le_div_of_nonneg_right hx.1.le hP₁.le)
          have hm_lt : m < k₂ + 1 := by
            have h1 : (m : ℝ) ≤ x / P₁ := Int.floor_le (x / P₁)
            have h2 : x / P₁ ≤ b / P₁ := div_le_div_of_nonneg_right hx.2 hP₁.le
            have h3 : b / P₁ ≤ (k₂ : ℝ) := Int.le_ceil (b / P₁)
            exact_mod_cast (show (m : ℝ) < (k₂ : ℝ) + 1 by linarith)
          refine Set.mem_iUnion₂.2 ?_
          by_cases hlt : (m : ℝ) * P₁ < x
          · exact ⟨m, Finset.mem_Ico.2 ⟨by omega, hm_lt⟩, hlt, hm_hi.le⟩
          · have heq_x : x = (m : ℝ) * P₁ := le_antisymm (le_of_not_gt hlt) hm_lo
            refine ⟨m - 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_, ?_⟩
            · push_cast; linarith
            · push_cast; linarith
        have hpiece : ∀ m : ℤ, IntegrableOn (fun x => F (x, y)) (Ioc ((m : ℝ) * P₁) (((m : ℝ) + 1) * P₁)) volume := fun m => by
          have hmp := measurePreserving_add_right volume ((m : ℝ) * P₁)
          have hemb := (MeasurableEquiv.addRight ((m : ℝ) * P₁)).measurableEmbedding
          have hpre : (fun x : ℝ => x + (m : ℝ) * P₁) ⁻¹' Ioc ((m : ℝ) * P₁) (((m : ℝ) + 1) * P₁) = Ioc 0 P₁ := by
            ext x; simp only [Set.mem_preimage, Set.mem_Ioc]; constructor <;> intro h <;> constructor <;> linarith
          have hcomp : ((fun x => F (x, y)) ∘ fun x => x + (m : ℝ) * P₁) = fun x => F (x, y) := by
            ext x; exact hF_per_y.int_mul m x
          exact (hmp.integrableOn_comp_preimage hemb).1 (by rwa [hpre, hcomp])
        have hunion : ∀ s : Finset ℤ,
            IntegrableOn (fun x => F (x, y)) (⋃ m ∈ s, Ioc ((m : ℝ) * P₁) (((m : ℝ) + 1) * P₁)) volume := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [integrableOn_empty]
          | @insert m s hms ih =>
            simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
            exact (hpiece m).union ih
        exact (hunion (Finset.Ico (k₁ - 1) (k₂ + 1))).mono_set hcover
      have hdxy_per : ∀ a b : ℕ, Function.Periodic (fun x => TailDxT.dxyAux a b ψ (x, y)) P₁ := fun a b x => by
        have h1 : iteratedFDeriv ℝ (a + b) ψ (x + P₁, y) =
            iteratedFDeriv ℝ (a + b) (fun p : ℝ × ℝ => ψ (p + (P₁, (0 : ℝ)))) (x, y) := by
          rw [iteratedFDeriv_comp_add_right (a + b) (f := ψ) (P₁, (0 : ℝ)) (x, y)]
          simp [Prod.mk_add_mk]
        have h2 : (fun p : ℝ × ℝ => ψ (p + (P₁, (0 : ℝ)))) = ψ := funext fun p => by
          change ψ (p.1 + P₁, p.2 + 0) = ψ p; rw [add_zero, hψ_test.2.1]
        dsimp only [TailDxT.dxyAux]; rw [h1, h2]
      have hdxy_cont : ∀ a b : ℕ, Continuous (fun x => TailDxT.dxyAux a b ψ (x, y)) := fun a b => by
        let e : Fin (a + b) → ℝ × ℝ := fun l => if (l : ℕ) < a then (1, 0) else (0, 1)
        exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (a + b) => ℝ × ℝ) ℝ e).continuous.comp
          (hψ_test.1.continuous_iteratedFDeriv (by simp))).comp (continuous_id.prodMk continuous_const)
      have hterm_int_on : ∀ (h : ℝ → ℝ) (a b : ℝ), Continuous h →
          IntegrableOn (fun x => h x * F (x, y)) (Ioc a b) volume := fun h a b hh => by
        by_cases hab' : a ≤ b
        · obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hh.continuousOn
          refine ((hF_int_shift a b).norm.const_mul (max Mh 0)).mono'
            (hh.aestronglyMeasurable.mul (hF_int_shift a b).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right ((hMh x ⟨hx.1.le, hx.2⟩).trans (le_max_left _ _)) (norm_nonneg _)
        · rw [Set.Ioc_eq_empty_of_le (le_of_not_ge hab')]; exact integrableOn_empty
      have hterm_ii : ∀ (h : ℝ → ℝ) (a b : ℝ), Continuous h → a ≤ b →
          IntervalIntegrable (fun x => h x * F (x, y)) volume a b := fun h a b hh hab' =>
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab').2 (hterm_int_on h a b hh)
      have hterm_int : ∀ l : ℕ, l ≤ i →
          Integrable (fun x => (Nat.choose i l : ℝ) *
            (iteratedDeriv l θ x * (F (x, y) * TailDxT.dxyAux (i - l) j ψ (x, y)))) volume := fun l _ => by
        have hsupp_l : ∀ x : ℝ, x ∉ Icc (1 + δ) (1 + P₁ + 2 * δ) →
            (Nat.choose i l : ℝ) * (iteratedDeriv l θ x * (F (x, y) * TailDxT.dxyAux (i - l) j ψ (x, y))) = 0 := fun x hx => by
          have hnhd : θ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
            filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with t ht; exact hθ_supp t ht
          rw [hnhd.iteratedDeriv_eq, congrFun (iteratedDeriv_const_zero' l) x, zero_mul, mul_zero]
        have hind : (Icc (1 + δ) (1 + P₁ + 2 * δ)).indicator (fun x => (Nat.choose i l : ℝ) *
            (iteratedDeriv l θ x * (F (x, y) * TailDxT.dxyAux (i - l) j ψ (x, y)))) =
            fun x => (Nat.choose i l : ℝ) *
              (iteratedDeriv l θ x * (F (x, y) * TailDxT.dxyAux (i - l) j ψ (x, y))) := funext fun x => by
          by_cases hx : x ∈ Icc (1 + δ) (1 + P₁ + 2 * δ)
          · simp [Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx, hsupp_l x hx]
        rw [← hind, integrable_indicator_iff measurableSet_Icc, integrableOn_Icc_iff_integrableOn_Ioc]
        have hcont_l : Continuous (fun x => (Nat.choose i l : ℝ) * iteratedDeriv l θ x * TailDxT.dxyAux (i - l) j ψ (x, y)) :=
          (continuous_const.mul (hθ_cd.continuous_iteratedDeriv l (by simp))).mul (hdxy_cont (i - l) j)
        have heq_f : (fun x => (Nat.choose i l : ℝ) * (iteratedDeriv l θ x * (F (x, y) * TailDxT.dxyAux (i - l) j ψ (x, y)))) =
            fun x => ((Nat.choose i l : ℝ) * iteratedDeriv l θ x * TailDxT.dxyAux (i - l) j ψ (x, y)) * F (x, y) :=
          funext fun _ => by ring
        rw [heq_f]
        exact hterm_int_on _ _ _ hcont_l
      have hexpand : (fun x : ℝ => F (x, y) * TailDxT.dxyAux i j (fun p => θ p.1 * ψ p) (x, y)) =
          fun x => ∑ l ∈ Finset.range (i + 1), (Nat.choose i l : ℝ) *
            (iteratedDeriv l θ x * (F (x, y) * TailDxT.dxyAux (i - l) j ψ (x, y))) := by
        ext x; rw [dxyAux_mul_fst i j hθ_cd hψ_test.1 (x, y), Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hexpand]
      have hint_sum : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℝ), (∀ l ∈ s, Integrable (f l) volume) →
          ∫ x : ℝ, ∑ l ∈ s, f l x = ∑ l ∈ s, ∫ x : ℝ, f l x := by
        intro s f hf
        have hint_fin : ∀ (t : Finset ℕ), (∀ l ∈ t, Integrable (f l) volume) →
            Integrable (fun x => ∑ l ∈ t, f l x) volume := by
          intro t ht
          induction t using Finset.induction_on with
          | empty => simp
          | @insert b t hbt iht =>
            simp only [Finset.sum_insert hbt]
            exact (ht b (Finset.mem_insert_self b t)).add
              (iht fun l hl => ht l (Finset.mem_insert_of_mem hl))
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
          simp only [Finset.sum_insert has]
          rw [integral_add (hf a (Finset.mem_insert_self a s))
              (hint_fin s fun l hl => hf l (Finset.mem_insert_of_mem hl)),
            ih fun l hl => hf l (Finset.mem_insert_of_mem hl)]
      rw [hint_sum _ _ fun l hl => hterm_int l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]
      have hle1 : 1 + δ ≤ 1 + 2 * δ := by linarith
      have hle2 : 1 + 2 * δ ≤ 1 + P₁ + δ := by linarith
      have hle3 : 1 + P₁ + δ ≤ 1 + P₁ + 2 * δ := by linarith
      -- Every `l ≥ 1` integral vanishes identically!
      have hzero_l : ∀ l ∈ Finset.range (i + 1), l ≠ 0 →
          ∫ x : ℝ, (Nat.choose i l : ℝ) *
            (iteratedDeriv l θ x * (F (x, y) * TailDxT.dxyAux (i - l) j ψ (x, y))) = 0 := fun l _ hl0 => by
        have hl : 1 ≤ l := Nat.one_le_iff_ne_zero.2 hl0
        have hsupp_l : ∀ x : ℝ, x ∉ Icc (1 + δ) (1 + P₁ + 2 * δ) →
            (Nat.choose i l : ℝ) * (iteratedDeriv l θ x * (F (x, y) * TailDxT.dxyAux (i - l) j ψ (x, y))) = 0 := fun x hx => by
          have hnhd : θ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
            filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with t ht; exact hθ_supp t ht
          rw [hnhd.iteratedDeriv_eq, congrFun (iteratedDeriv_const_zero' l) x, zero_mul, mul_zero]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_l,
          MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (hle1.trans (hle2.trans hle3)),
          intervalIntegral.integral_const_mul]
        suffices hcore : ∫ x in (1 + δ)..(1 + P₁ + 2 * δ),
            iteratedDeriv l θ x * (F (x, y) * TailDxT.dxyAux (i - l) j ψ (x, y)) = 0 by
          rw [hcore, mul_zero]
        let g : ℝ → ℝ := fun x => iteratedDeriv l θ x * (F (x, y) * TailDxT.dxyAux (i - l) j ψ (x, y))
        have hg_ii : ∀ a b : ℝ, a ≤ b → IntervalIntegrable g volume a b := fun a b hab' => by
          have heq_g : g = fun x => (iteratedDeriv l θ x * TailDxT.dxyAux (i - l) j ψ (x, y)) * F (x, y) :=
            funext fun _ => by dsimp only [g]; ring
          rw [heq_g]
          exact hterm_ii _ a b ((hθ_cd.continuous_iteratedDeriv l (by simp)).mul (hdxy_cont (i - l) j)) hab'
        change ∫ x in (1 + δ)..(1 + P₁ + 2 * δ), g x = 0
        rw [← intervalIntegral.integral_add_adjacent_intervals (hg_ii _ _ (hle1.trans hle2)) (hg_ii _ _ hle3),
          ← intervalIntegral.integral_add_adjacent_intervals (hg_ii _ _ hle1) (hg_ii _ _ hle2)]
        -- Middle integral `(1 + 2 * δ)..(1 + P₁ + δ)` vanishes:
        have hmid0 : ∫ x in (1 + 2 * δ)..(1 + P₁ + δ), g x = 0 := by
          rw [intervalIntegral.integral_of_le hle2]
          have hae0 : ∀ᵐ x ∂(volume.restrict (Ioc (1 + 2 * δ) (1 + P₁ + δ))), g x = 0 := by
            have hne_hi : ∀ᵐ x ∂(volume.restrict (Ioc (1 + 2 * δ) (1 + P₁ + δ))), x ≠ 1 + P₁ + δ := by
              rw [ae_restrict_iff' measurableSet_Ioc]
              have : ({1 + P₁ + δ} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton _
              filter_upwards [this] with x hx _; exact hx
            filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_hi] with x hx hne
            have hxlt : x < 1 + P₁ + δ := lt_of_le_of_ne hx.2 hne
            have hnot1 : x ∉ Icc (1 + δ) (1 + 2 * δ) := fun h => not_lt.2 h.2 hx.1
            have hnot2 : x ∉ Icc (1 + P₁ + δ) (1 + P₁ + 2 * δ) := fun h => not_lt.2 h.1 hxlt
            dsimp only [g]; rw [hθ_deriv_zero_mid l hl x hnot1 hnot2, zero_mul]
          rw [integral_congr_ae hae0, integral_zero]
        -- Third integral `(1 + P₁ + δ)..(1 + P₁ + 2 * δ)` equals `-` first integral `(1 + δ)..(1 + 2 * δ)`:
        have hthird : ∫ x in (1 + P₁ + δ)..(1 + P₁ + 2 * δ), g x = -(∫ x in (1 + δ)..(1 + 2 * δ), g x) := by
          have hsh := intervalIntegral.integral_comp_add_right g P₁ (a := 1 + δ) (b := 1 + 2 * δ)
          rw [show 1 + δ + P₁ = 1 + P₁ + δ by ring, show 1 + 2 * δ + P₁ = 1 + P₁ + 2 * δ by ring] at hsh
          rw [← hsh, intervalIntegral.integral_of_le hle1, intervalIntegral.integral_of_le hle1, ← integral_neg]
          refine setIntegral_congr_ae measurableSet_Ioc ?_
          have hne_hi : ∀ᵐ x ∂volume, x ≠ 1 + 2 * δ := by
            have : ({1 + 2 * δ} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton _
            filter_upwards [this] with x hx; exact hx
          filter_upwards [hne_hi] with x hne hx
          have hx_cc : x ∈ Icc (1 + δ) (1 + 2 * δ) := ⟨hx.1.le, hx.2⟩
          have hdxy_eq : TailDxT.dxyAux (i - l) j ψ (x + P₁, y) = TailDxT.dxyAux (i - l) j ψ (x, y) :=
            hdxy_per (i - l) j x
          dsimp only [g]
          rw [hθ_deriv_anti l hl x hx_cc, hF_per x y, hdxy_eq]; ring
        rw [hmid0, add_zero, hthird, add_neg_cancel]
      rw [Finset.sum_eq_single 0 hzero_l (fun h => absurd (Finset.mem_range.2 (Nat.succ_pos i)) h)]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero]
      -- Compute the `l = 0` term: `∫ x : ℝ, θ x * (F (x, y) * dxyAux i j ψ (x, y)) = ∫ x in Ioc 0 P₁, F (x, y) * dxyAux i j ψ (x, y)`!
      let qF : ℝ → ℝ := fun x => F (x, y) * TailDxT.dxyAux i j ψ (x, y)
      have hqF_per : Function.Periodic qF P₁ := fun x => by
        change F (x + P₁, y) * TailDxT.dxyAux i j ψ (x + P₁, y) = F (x, y) * TailDxT.dxyAux i j ψ (x, y)
        have hdxy_eq : TailDxT.dxyAux i j ψ (x + P₁, y) = TailDxT.dxyAux i j ψ (x, y) := hdxy_per i j x
        rw [hF_per x y, hdxy_eq]
      have hqF_ii : ∀ a b : ℝ, a ≤ b → IntervalIntegrable qF volume a b := fun a b hab' => by
        have heq_q : qF = fun x => TailDxT.dxyAux i j ψ (x, y) * F (x, y) := funext fun _ => by dsimp only [qF]; ring
        rw [heq_q]; exact hterm_ii _ a b (hdxy_cont i j) hab'
      have hθq_ii : ∀ a b : ℝ, a ≤ b → IntervalIntegrable (fun x => θ x * qF x) volume a b := fun a b hab' => by
        have heq_q : (fun x => θ x * qF x) = fun x => (θ x * TailDxT.dxyAux i j ψ (x, y)) * F (x, y) :=
          funext fun _ => by dsimp only [qF]; ring
        rw [heq_q]; exact hterm_ii _ a b (hθ_cd.continuous.mul (hdxy_cont i j)) hab'
      have hsupp0 : ∀ x : ℝ, x ∉ Icc (1 + δ) (1 + P₁ + 2 * δ) → θ x * qF x = 0 := fun x hx => by
        rw [hθ_supp x hx, zero_mul]
      change ∫ x : ℝ, θ x * qF x = ∫ x in Ioc 0 P₁, qF x
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp0,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (hle1.trans (hle2.trans hle3)),
        ← intervalIntegral.integral_add_adjacent_intervals (hθq_ii _ _ (hle1.trans hle2)) (hθq_ii _ _ hle3),
        ← intervalIntegral.integral_add_adjacent_intervals (hθq_ii _ _ hle1) (hθq_ii _ _ hle2)]
      have hshift3 : ∫ x in (1 + P₁ + δ)..(1 + P₁ + 2 * δ), θ x * qF x =
          ∫ x in (1 + δ)..(1 + 2 * δ), θ (x + P₁) * qF x := by
        have h1 := intervalIntegral.integral_comp_add_right (fun x => θ x * qF x) P₁ (a := 1 + δ) (b := 1 + 2 * δ)
        rw [show 1 + δ + P₁ = 1 + P₁ + δ by ring, show 1 + 2 * δ + P₁ = 1 + P₁ + 2 * δ by ring] at h1
        rw [← h1]
        exact intervalIntegral.integral_congr fun x _ => by rw [hqF_per x]
      have hθsh_ii : IntervalIntegrable (fun x => θ (x + P₁) * qF x) volume (1 + δ) (1 + 2 * δ) := by
        have heq_q : (fun x => θ (x + P₁) * qF x) = fun x => (θ (x + P₁) * TailDxT.dxyAux i j ψ (x, y)) * F (x, y) :=
          funext fun _ => by dsimp only [qF]; ring
        rw [heq_q]
        exact hterm_ii _ _ _ ((hθ_cd.continuous.comp (continuous_id.add continuous_const)).mul (hdxy_cont i j)) hle1
      rw [hshift3, add_right_comm, ← intervalIntegral.integral_add (hθq_ii _ _ hle1) hθsh_ii]
      have hcomb1 : ∫ x in (1 + δ)..(1 + 2 * δ), (θ x * qF x + θ (x + P₁) * qF x) =
          ∫ x in (1 + δ)..(1 + 2 * δ), qF x := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le hle1] at hx
        rw [← add_mul, hθ_sum x ⟨by linarith [hx.1], by linarith [hx.2]⟩, one_mul]
      have hcomb2 : ∫ x in (1 + 2 * δ)..(1 + P₁ + δ), θ x * qF x =
          ∫ x in (1 + 2 * δ)..(1 + P₁ + δ), qF x := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le hle2] at hx
        rw [hθ_one x hx, one_mul]
      rw [hcomb1, hcomb2,
        intervalIntegral.integral_add_adjacent_intervals (hqF_ii _ _ hle1) (hqF_ii _ _ hle2),
        show 1 + P₁ + δ = (1 + δ) + P₁ by ring]
      -- Periodic invariance of `∫ x in a..(a + P₁), qF x` for `IntervalIntegrable` `qF`:
      have hper_int : ∀ a : ℝ, ∫ x in a..(a + P₁), qF x = ∫ x in (0 : ℝ)..P₁, qF x := fun a => by
        let n : ℤ := ⌊a / P₁⌋
        have hn_le : (n : ℝ) * P₁ ≤ a := (le_div_iff₀ hP₁).1 (Int.floor_le (a / P₁))
        have hn_lt : a ≤ ((n : ℝ) + 1) * P₁ := by
          have := (div_lt_iff₀ hP₁).1 (Int.lt_floor_add_one (a / P₁)); linarith
        have hstep_n : ∫ x in ((n : ℝ) * P₁)..(((n : ℝ) + 1) * P₁), qF x = ∫ x in (0 : ℝ)..P₁, qF x := by
          have h1 := intervalIntegral.integral_comp_add_right qF ((n : ℝ) * P₁) (a := 0) (b := P₁)
          rw [zero_add, show P₁ + (n : ℝ) * P₁ = ((n : ℝ) + 1) * P₁ by ring] at h1
          rw [← h1]
          exact intervalIntegral.integral_congr fun x _ => hqF_per.int_mul n x
        have hsh_tail : ∫ x in (((n : ℝ) + 1) * P₁)..(a + P₁), qF x = ∫ x in ((n : ℝ) * P₁)..a, qF x := by
          have h1 := intervalIntegral.integral_comp_add_right qF P₁ (a := (n : ℝ) * P₁) (b := a)
          rw [show (n : ℝ) * P₁ + P₁ = ((n : ℝ) + 1) * P₁ by ring] at h1
          rw [← h1]
          exact intervalIntegral.integral_congr fun x _ => hqF_per x
        rw [← intervalIntegral.integral_add_adjacent_intervals (hqF_ii _ _ hn_lt) (hqF_ii _ _ (by linarith)),
          hsh_tail, add_comm,
          intervalIntegral.integral_add_adjacent_intervals (hqF_ii _ _ hn_le) (hqF_ii _ _ hn_lt),
          hstep_n]
      rw [hper_int (1 + δ), intervalIntegral.integral_of_le hP₁.le]
    -- Finish `weakL2Cyl` inequality from `hpair` and `hφ_L2`:
    have hG_ge := le_iSup (fun (φ' : {φ' : ℝ × ℝ → ℝ // IsTestCyl P₂ lo hi φ' ∧ ∫ q, φ' q ^ 2 ∂μ₂ ≤ 1}) =>
      ENNReal.ofReal |∫ q, G q * TailDxT.dxyAux i j φ'.1 q ∂μ₂|) ⟨φ, hφ_test, hφ_L2⟩
    dsimp only at hG_ge
    rw [hpair, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < r ^ i / √2)] at hG_ge
    have hcoeff : (2 : ℝ) ^ (i + 1) * (r ^ i / √2) ≥ 1 := by
      have h1 : (2 : ℝ) ^ i * r ^ i ≥ 1 := by
        rw [← mul_pow]
        exact one_le_pow₀ (by linarith)
      have h2 : √2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
      rw [pow_succ, mul_div_assoc', ge_iff_le, one_le_div (by positivity)]
      calc √2 ≤ 2 := h2
        _ = 1 * 2 := (one_mul 2).symm
        _ ≤ ((2 : ℝ) ^ i * r ^ i) * 2 := mul_le_mul_of_nonneg_right h1 zero_le_two
        _ = (2 : ℝ) ^ i * 2 * r ^ i := by ring
    calc ENNReal.ofReal |∫ q, F q * TailDxT.dxyAux i j ψ q ∂μ₁|
        ≤ ENNReal.ofReal (((2 : ℝ) ^ (i + 1) * (r ^ i / √2)) * |∫ q, F q * TailDxT.dxyAux i j ψ q ∂μ₁|) :=
          ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (abs_nonneg _) hcoeff)
      _ = ENNReal.ofReal ((2 : ℝ) ^ (i + 1)) * ENNReal.ofReal ((r ^ i / √2) * |∫ q, F q * TailDxT.dxyAux i j ψ q ∂μ₁|) := by
          rw [mul_assoc, ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (i + 1)) * ⨆ (φ' : {φ' : ℝ × ℝ → ℝ // IsTestCyl P₂ lo hi φ' ∧ ∫ q, φ' q ^ 2 ∂μ₂ ≤ 1}),
            ENNReal.ofReal |∫ q, G q * TailDxT.dxyAux i j φ'.1 q ∂μ₂| :=
          mul_le_mul_of_nonneg_left hG_ge (by positivity)
  -- Sum `hweak_le` over `i, j`:
  refine ⟨hF_int, ?_⟩
  unfold hmSqCyl
  calc ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (min k (k - i) + 1), weakL2Cyl P₁ lo hi i j F ^ 2
      ≤ ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (min k (k - i) + 1),
          (ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) * weakL2Cyl P₂ lo hi i j G) ^ 2 := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
        have hi_le : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have hj_le : j ≤ min k (k - i) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have hij : i + j ≤ k := by have := hj_le.trans (min_le_right _ _); omega
        refine pow_le_pow_left₀ (by positivity) ((hweak_le i j hij).trans ?_) 2
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ one_le_two (by omega))) (by positivity)
    _ = ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) ^ 2 *
          ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (min k (k - i) + 1), weakL2Cyl P₂ lo hi i j G ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) ^ 2 * ENNReal.ofReal (A ^ 2) := mul_le_mul_of_nonneg_left hG_hm.2 (by positivity)
    _ = ENNReal.ofReal (((2 : ℝ) ^ (k + 1) * A) ^ 2) := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_pow]

/-- `HmLe` wrapper for `hmCylJ_of_eqOn_period_dilateX` with `N₁, N₂ : ℝ` and `r ∈ [1/2, 2]`. -/
theorem hmLe_of_eqOn_period_dilateX {P : Profile} (hP : P.IsStrip) {N₁ N₂ r A : ℝ} {k : ℕ}
    (hN₁ : 0 < N₁) (hN₂ : 2 * (2 * π * N₁ + 3) < 2 * π * N₂)
    (hr_lo : 1 / 2 ≤ r) (hr_hi : r ≤ 2) (hA : 0 ≤ A)
    {F G : ℝ × ℝ → ℝ}
    (hF_per : PerX N₁ F) (hF_int : Integrable F (cylMeasure N₁ P))
    (hG_hm : HmLe N₂ P k G A)
    (heq : ∀ q : ℝ × ℝ, q.1 ∈ Icc 1 (2 * π * N₁ + 2) → q.2 ∈ P.E → F q = G (q.1 / r, q.2)) :
    HmLe N₁ P k F ((2 : ℝ) ^ (k + 1) * A) := by
  have hE_eq : P.E = cylE P.lo P.hi := profile_E_eq_union hP
  rw [hmLe_iff_hmCylJ N₁ hP]
  rw [hmLe_iff_hmCylJ N₂ hP] at hG_hm
  rw [cylMeasure_eq_cylμ N₁ hP] at hF_int
  exact hmCylJ_of_eqOn_period_dilateX (by positivity) hN₂ hP.lo_pos hP.lo_lt_hi hr_lo hr_hi hA
    (fun x y => hF_per (x, y)) hF_int hG_hm
    (fun q hq1 hq2 => heq q hq1 (by rwa [hE_eq]))

/-- `HmLe` wrapper with `r = 1`: local equality on `Icc 1 (2 * π * N₁ + 2) ×ˢ P.E` transfers
`HmLe N₂ P k G A` to `HmLe N₁ P k F (2 ^ (k + 1) * A)`. -/
theorem hmLe_of_eqOn_period {P : Profile} (hP : P.IsStrip) {N₁ N₂ A : ℝ} {k : ℕ}
    (hN₁ : 0 < N₁) (hN₂ : 2 * (2 * π * N₁ + 3) < 2 * π * N₂) (hA : 0 ≤ A)
    {F G : ℝ × ℝ → ℝ}
    (hF_per : PerX N₁ F) (hF_int : Integrable F (cylMeasure N₁ P))
    (hG_hm : HmLe N₂ P k G A)
    (heq : ∀ q : ℝ × ℝ, q.1 ∈ Icc 1 (2 * π * N₁ + 2) → q.2 ∈ P.E → F q = G q) :
    HmLe N₁ P k F ((2 : ℝ) ^ (k + 1) * A) :=
  hmLe_of_eqOn_period_dilateX hP hN₁ hN₂ (r := 1) (by norm_num) (by norm_num) hA hF_per hF_int hG_hm
    (fun q hq1 hq2 => by simpa only [div_one] using heq q hq1 hq2)

/-! ### Section 3: Smooth mid-range kernel `Gmid` and `graphVel_mid_diff_CmLe` -/

/-- The smooth compactly supported annular kernel `Gcut ϱ d₂ - Gcut ϱ d₁` (`0 < d₁ ≤ d₂`). -/
def Gmid (ϱ : GevreyBump) (d₁ d₂ : ℝ) (z : ℝ × ℝ) : ℝ :=
  Gcut ϱ d₂ z - Gcut ϱ d₁ z

lemma Gmid_eq_zero_of_small {ϱ : GevreyBump} {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂)
    {z : ℝ × ℝ} (h1 : |z.1| ≤ d₁ / 2) (h2 : |z.2| ≤ d₁ / 2) :
    Gmid ϱ d₁ d₂ z = 0 := by
  have hd₂ : 0 < d₂ := lt_of_lt_of_le hd₁ hd₁₂
  have h11 : |z.1 / d₁| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hd₁, div_le_iff₀ hd₁]; linarith
  have h12 : |z.2 / d₁| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hd₁, div_le_iff₀ hd₁]; linarith
  have h21 : |z.1 / d₂| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hd₂, div_le_iff₀ hd₂]; linarith
  have h22 : |z.2 / d₂| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hd₂, div_le_iff₀ hd₂]; linarith
  dsimp only [Gmid, Gcut]
  rw [ϱ.one _ h11, ϱ.one _ h12, ϱ.one _ h21, ϱ.one _ h22, sub_self]

lemma Gmid_eq_zero_of_large {ϱ : GevreyBump} {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂)
    {z : ℝ × ℝ} (h : d₂ ≤ |z.1| ∨ d₂ ≤ |z.2|) :
    Gmid ϱ d₁ d₂ z = 0 := by
  have hd₂ : 0 < d₂ := lt_of_lt_of_le hd₁ hd₁₂
  obtain ⟨r, hr_lt, hr_zero⟩ := ϱ.support
  dsimp only [Gmid, Gcut]
  rcases h with h1 | h2
  · have ha2 : r ≤ |z.1 / d₂| := by
      rw [abs_div, abs_of_pos hd₂, le_div_iff₀ hd₂]; nlinarith
    have ha1 : r ≤ |z.1 / d₁| := by
      rw [abs_div, abs_of_pos hd₁, le_div_iff₀ hd₁]; nlinarith
    rw [hr_zero _ ha2, hr_zero _ ha1]; simp
  · have ha2 : r ≤ |z.2 / d₂| := by
      rw [abs_div, abs_of_pos hd₂, le_div_iff₀ hd₂]; nlinarith
    have ha1 : r ≤ |z.2 / d₁| := by
      rw [abs_div, abs_of_pos hd₁, le_div_iff₀ hd₁]; nlinarith
    rw [hr_zero _ ha2, hr_zero _ ha1]; simp

/-- `Gmid ϱ d₁ d₂` is globally `C^∞` on `ℝ × ℝ` with all derivatives up to order `k` uniformly bounded. -/
lemma Gmid_contDiff_and_bdd (ϱ : GevreyBump) {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂) (k : ℕ) :
    ContDiff ℝ ∞ (Gmid ϱ d₁ d₂) ∧
    ∃ M ≥ (1 : ℝ), ∀ i ≤ k, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ i (Gmid ϱ d₁ d₂) z‖ ≤ M := by
  have hd₂ : 0 < d₂ := lt_of_lt_of_le hd₁ hd₁₂
  have hcd : ContDiff ℝ ∞ (Gmid ϱ d₁ d₂) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hsm : |z.1| < d₁ / 2 ∧ |z.2| < d₁ / 2
    · have hopen : IsOpen {w : ℝ × ℝ | |w.1| < d₁ / 2 ∧ |w.2| < d₁ / 2} :=
        (isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const)
      have h0 : Gmid ϱ d₁ d₂ =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
        filter_upwards [hopen.mem_nhds hsm] with w hw
        exact Gmid_eq_zero_of_small hd₁ hd₁₂ hw.1.le hw.2.le
      exact contDiffAt_const.congr_of_eventuallyEq h0
    · have hpos : 0 < z.1 ^ 2 + z.2 ^ 2 := by
        have hor : d₁ / 2 ≤ |z.1| ∨ d₁ / 2 ≤ |z.2| := by
          by_contra hc; push Not at hc; exact hsm hc
        rcases hor with h1 | h2
        · have : 0 < z.1 ^ 2 := by nlinarith [sq_abs z.1]
          nlinarith [sq_nonneg z.2]
        · have : 0 < z.2 ^ 2 := by nlinarith [sq_abs z.2]
          nlinarith [sq_nonneg z.1]
      have hsq : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => w.1 ^ 2 + w.2 ^ 2) z :=
        ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffAt
      have hsqrt : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => √(w.1 ^ 2 + w.2 ^ 2)) z :=
        hsq.sqrt hpos.ne'
      have hden : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => 2 * π * √(w.1 ^ 2 + w.2 ^ 2)) z :=
        contDiffAt_const.mul hsqrt
      have hden_ne : 2 * π * √(z.1 ^ 2 + z.2 ^ 2) ≠ 0 := by positivity
      have hnum : ∀ d : ℝ, ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => ϱ.toFun (w.1 / d) * ϱ.toFun (w.2 / d)) z := fun d =>
        ((ϱ.smooth.comp (contDiff_fst.div_const d)).mul (ϱ.smooth.comp (contDiff_snd.div_const d))).contDiffAt
      exact ((hnum d₂).div hden hden_ne).sub ((hnum d₁).div hden hden_ne)
  refine ⟨hcd, ?_⟩
  have hbd_i : ∀ i : ℕ, ∃ Ci ≥ (0 : ℝ), ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ i (Gmid ϱ d₁ d₂) z‖ ≤ Ci := fun i => by
    obtain ⟨Ci, hCi⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc (-d₂) d₂ ×ˢ Icc (-d₂) d₂) ((hcd.continuous_iteratedFDeriv (by simp)).norm.continuousOn)
    refine ⟨max Ci 0, le_max_right _ _, fun z => ?_⟩
    by_cases hz : z ∈ Icc (-d₂) d₂ ×ˢ Icc (-d₂) d₂
    · have h := hCi z hz; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
      exact h.trans (le_max_left _ _)
    · have hnhd : Gmid ϱ d₁ d₂ =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_Icc.prod isClosed_Icc).isOpen_compl.mem_nhds hz] with w hw
        have hor : d₂ < |w.1| ∨ d₂ < |w.2| := by
          by_contra hc; push Not at hc
          exact hw ⟨abs_le.1 hc.1, abs_le.1 hc.2⟩
        exact Gmid_eq_zero_of_large hd₁ hd₁₂ (hor.imp le_of_lt le_of_lt)
      have heq0 : iteratedFDeriv ℝ i (Gmid ϱ d₁ d₂) z = iteratedFDeriv ℝ i (fun _ : ℝ × ℝ => (0 : ℝ)) z :=
        (hnhd.iteratedFDeriv ℝ i).eq_of_nhds
      rw [heq0]
      cases i with
      | zero => simp
      | succ i => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i)]; simp
  choose Ci hCi_nn hCi using hbd_i
  refine ⟨1 + ∑ i ∈ Finset.range (k + 1), Ci i,
    by linarith [Finset.sum_nonneg (s := Finset.range (k + 1)) fun i _ => hCi_nn i],
    fun i hi z => (hCi i z).trans ((Finset.single_le_sum (f := Ci) (s := Finset.range (k + 1))
      (fun j _ => hCi_nn j) (Finset.mem_range.2 (by omega))).trans (by linarith))⟩

/-- Joint `ContDiff ℝ k` on `E × F` implies continuity in `w : F` of `iteratedFDeriv ℝ i (·, w) a`. -/
private lemma continuous_iteratedFDeriv_fst_of_contDiff_prod {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {G : E × F → ℝ} (hG : ContDiff ℝ k G) (i : ℕ) (hi : i ≤ k) (a : E) :
    Continuous (fun w : F => iteratedFDeriv ℝ i (fun x => G (x, w)) a) := by
  let inlL : E →L[ℝ] E × F := ContinuousLinearMap.inl ℝ E F
  have hrew : (fun w : F => iteratedFDeriv ℝ i (fun x => G (x, w)) a) =
      fun w => (iteratedFDeriv ℝ i G (a, w)).compContinuousLinearMap (fun _ => inlL) := by
    ext w m
    have hsh : ContDiff ℝ k (fun p : E × F => G (p + (0, w))) :=
      hG.comp (contDiff_id.add contDiff_const)
    have hfn : (fun x : E => G (x, w)) = (fun p : E × F => G (p + (0, w))) ∘ inlL := by
      ext x; simp [inlL, Prod.mk_add_mk]
    rw [hfn, inlL.iteratedFDeriv_comp_right hsh a (i := i) (by exact_mod_cast hi),
      iteratedFDeriv_comp_add_right]
    simp [inlL, Prod.mk_add_mk]
  rw [hrew]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin i => inlL)).continuous.comp
    ((hG.continuous_iteratedFDeriv (by exact_mod_cast hi)).comp (continuous_const.prodMk continuous_id))

private lemma iteratedFDeriv_add_fun {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {i : ℕ} {f g : E → F} {a : E} (hf : ContDiffAt ℝ i f a) (hg : ContDiffAt ℝ i g a) :
    iteratedFDeriv ℝ i (fun x => f x + g x) a = iteratedFDeriv ℝ i f a + iteratedFDeriv ℝ i g a :=
  iteratedFDeriv_add_apply hf hg

private lemma iteratedFDeriv_sub_fun {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {i : ℕ} {f g : E → F} {a : E} (hf : ContDiffAt ℝ i f a) (hg : ContDiffAt ℝ i g a) :
    iteratedFDeriv ℝ i (fun x => f x - g x) a = iteratedFDeriv ℝ i f a - iteratedFDeriv ℝ i g a :=
  iteratedFDeriv_sub_apply hf hg

private lemma iteratedFDeriv_const_smul_fun {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {i : ℕ} {c : ℝ} {f : E → F} {a : E} (hf : ContDiffAt ℝ i f a) :
    iteratedFDeriv ℝ i (fun x => c • f x) a = c • iteratedFDeriv ℝ i f a :=
  iteratedFDeriv_const_smul_apply' hf

/-- Pointwise `C^k` bound for a product of two globally `C^k` functions `f, g : ℝ × ℝ → ℝ`. -/
private lemma norm_iteratedFDeriv_mul_const_le {k : ℕ} {f g : ℝ × ℝ → ℝ} {Bf Bg : ℝ}
    (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hf_cd : ContDiff ℝ k f) (hg_cd : ContDiff ℝ k g)
    (hf_bd : ∀ i ≤ k, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i f a‖ ≤ Bf)
    (hg_bd : ∀ i ≤ k, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i g a‖ ≤ Bg)
    {i : ℕ} (hi : i ≤ k) (a : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ i (fun x => f x * g x) a‖ ≤ (2 : ℝ) ^ k * Bf * Bg := by
  have hik : (i : WithTop ℕ∞) ≤ (k : ℕ) := by exact_mod_cast hi
  have hle := norm_iteratedFDeriv_mul_le (n := i) (hf_cd.of_le hik) (hg_cd.of_le hik) a le_rfl
  calc ‖iteratedFDeriv ℝ i (fun x => f x * g x) a‖
      ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j f a‖ * ‖iteratedFDeriv ℝ (i - j) g a‖ := hle
    _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * Bf * Bg := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_le : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hf_bd j (hj_le.trans hi) a) (hg_bd (i - j) (by omega) a) (norm_nonneg _) hBf)
          (Nat.cast_nonneg _)
    _ = (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ)) * Bf * Bg := by
        rw [Finset.sum_mul, Finset.sum_mul]
    _ = (2 : ℝ) ^ i * Bf * Bg := by
        have hsum : (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ)) = (2 : ℝ) ^ i := by
          exact_mod_cast Nat.sum_range_choose i
        rw [hsum]
    _ ≤ (2 : ℝ) ^ k * Bf * Bg := by
        have hpow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ one_le_two hi
        nlinarith [mul_nonneg hBf hBg]

/-- Elementary 1D integrability of `|t| ^ (-(1/2 : ℝ))` on `Icc (-R) R`, with explicit bound `4 * √R`. -/
private lemma integrableOn_abs_rpow_neg_half {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Icc (-R) R) volume ∧
    ∫ t in Icc (-R) R, |t| ^ (-(1 / 2 : ℝ)) = 4 * √R := by
  have hint_pos : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hval_pos : ∫ t in (0 : ℝ)..R, t ^ (-(1 / 2 : ℝ)) = 2 * √R := by
    rw [integral_rpow (Or.inl (by norm_num))]
    have h1 : (-(1 / 2 : ℝ)) + 1 = 1 / 2 := by norm_num
    rw [h1, Real.zero_rpow (by norm_num), sub_zero, Real.sqrt_eq_rpow]
    ring
  have hval_neg : ∫ t in (-R)..(0 : ℝ), (-t) ^ (-(1 / 2 : ℝ)) = 2 * √R := by
    have h1 := intervalIntegral.integral_comp_neg (f := fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (a := -R) (b := 0)
    rw [neg_zero, neg_neg] at h1
    exact h1.trans hval_pos
  have hpos_eq : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Ioc 0 R) volume := by
    have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).1 hint_pos
    refine h.congr_fun (fun t ht => by rw [abs_of_pos ht.1]) measurableSet_Ioc
  have hneg_eq : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Ioc (-R) 0) volume := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hemb := (MeasurableEquiv.neg ℝ).measurableEmbedding
    have hpre : (fun t : ℝ => -t) ⁻¹' Icc 0 R = Icc (-R) 0 := by
      ext t; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
    have hcomp : ((fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) ∘ fun t => -t) = fun t => |t| ^ (-(1 / 2 : ℝ)) := by
      ext t; simp [abs_neg]
    have hcc_pos : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Icc 0 R) volume :=
      (integrableOn_Icc_iff_integrableOn_Ioc).2 hpos_eq
    have hcc_neg : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Icc (-R) 0) volume := by
      have h1 := (hmp.integrableOn_comp_preimage hemb).2 hcc_pos
      rwa [hpre, hcomp] at h1
    exact (integrableOn_Icc_iff_integrableOn_Ioc).1 hcc_neg
  have hunion : Ioc (-R) R = Ioc (-R) 0 ∪ Ioc 0 R := (Set.Ioc_union_Ioc_eq_Ioc (by linarith) hR.le).symm
  have hint_all : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Icc (-R) R) volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc, hunion]
    exact hneg_eq.union hpos_eq
  refine ⟨hint_all, ?_⟩
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, hunion,
    MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hneg_eq hpos_eq]
  have h1 : ∫ t in Ioc (-R) 0, |t| ^ (-(1 / 2 : ℝ)) = 2 * √R := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht => by rw [abs_of_nonpos ht.2]),
      ← intervalIntegral.integral_of_le (by linarith : -R ≤ 0), hval_neg]
  have h2 : ∫ t in Ioc 0 R, |t| ^ (-(1 / 2 : ℝ)) = 2 * √R := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht => by rw [abs_of_pos ht.1]),
      ← intervalIntegral.integral_of_le hR.le, hval_pos]
  rw [h1, h2]; ring

/-- On any compact interval `Icc a b` where `φ` is continuous and `1/2`-expansive (`|φ y₁ - φ y₂| ≥ |y₁ - y₂|/2`),
the `y'`-integral of `|c - φ y'|^{-1/2}` is bounded by `8 * √(b - a)` uniformly in `c`! -/
private lemma integral_inv_sqrt_expansive_le {a b c : ℝ} (hab : a < b) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Icc a b))
    (hφ_exp : ∀ y₁ ∈ Icc a b, ∀ y₂ ∈ Icc a b, |y₁ - y₂| / 2 ≤ |φ y₁ - φ y₂|) :
    ∃ y₀ ∈ Icc a b, ∀ y ∈ Icc a b, |y - y₀| / 2 ≤ |c - φ y| := by
  have hne : (Icc a b).Nonempty := ⟨a, le_rfl, hab.le⟩
  obtain ⟨y_min, hy_min, hmin⟩ := isCompact_Icc.exists_isMinOn hne hφ_cont
  obtain ⟨y_max, hy_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hφ_cont
  by_cases hlt : c < φ y_min
  · refine ⟨y_min, hy_min, fun y hy => ?_⟩
    have hle : φ y_min ≤ φ y := hmin hy
    have hexp := hφ_exp y hy y_min hy_min
    rw [abs_of_nonneg (sub_nonneg.2 hle)] at hexp
    rw [abs_of_nonpos (show c - φ y ≤ 0 by linarith)]; linarith
  · push Not at hlt
    by_cases hgt : φ y_max < c
    · refine ⟨y_max, hy_max, fun y hy => ?_⟩
      have hle : φ y ≤ φ y_max := hmax hy
      have hexp := hφ_exp y hy y_max hy_max
      rw [abs_of_nonpos (sub_nonpos.2 hle)] at hexp
      rw [abs_of_nonneg (show 0 ≤ c - φ y by linarith)]; linarith
    · push Not at hgt
      have hsub_uIcc : Set.uIcc y_min y_max ⊆ Icc a b := by
        intro t ht
        rw [Set.mem_uIcc] at ht
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨hy_min.1.trans h1, h2.trans hy_max.2⟩
        · exact ⟨hy_max.1.trans h1, h2.trans hy_min.2⟩
      have hc_mem : c ∈ Set.uIcc (φ y_min) (φ y_max) := by
        rw [Set.uIcc_of_le (hmin hy_max)]; exact ⟨hlt, hgt⟩
      obtain ⟨y₀, hy₀, hφy₀⟩ := intermediate_value_uIcc (hφ_cont.mono hsub_uIcc) hc_mem
      exact ⟨y₀, hsub_uIcc hy₀, fun y hy => by
        rw [← hφy₀, abs_sub_comm y y₀]
        exact hφ_exp y₀ (hsub_uIcc hy₀) y hy⟩

private lemma ftc_hadamard_1d {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (a b : ℝ) :
    g b - g a = (b - a) * ∫ t in (0 : ℝ)..1, deriv g ((1 - t) * a + t * b) := by
  let γ : ℝ → ℝ := fun t => g ((1 - t) * a + t * b)
  have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt γ ((b - a) * deriv g ((1 - t) * a + t * b)) t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) * a + s * b) (b - a) t := by
      have h1a := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const a).add
        ((hasDerivAt_id t).mul_const b)
      have hval_d : (0 - 1) * a + 1 * b = b - a := by ring
      rwa [hval_d] at h1a
    have h2 : HasDerivAt g (deriv g ((1 - t) * a + t * b)) ((1 - t) * a + t * b) :=
      (hg.differentiable (by simp) _).hasDerivAt
    have hc := HasDerivAt.comp t h2 h1
    change HasDerivAt γ _ t
    simpa [γ, Function.comp_def, mul_comm] using hc
  have hcont : Continuous (fun t : ℝ => (b - a) * deriv g ((1 - t) * a + t * b)) :=
    continuous_const.mul ((contDiff_infty_iff_deriv.1 hg).2.continuous.comp
      (((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)))
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hval
  simpa [γ] using hval.symm

private lemma mid_hadamard_comp_diff_bd {k : ℕ} {g : ℝ → ℝ} {u₁ u₂ : ℝ × ℝ → ℝ}
    {MG Bu Cu Δ : ℝ} (hMG : 0 ≤ MG) (hBu1 : 1 ≤ Bu) (hCu : 0 ≤ Cu) (hΔ : 0 ≤ Δ)
    (hg_cd : ContDiff ℝ ∞ g) (hg_bd : ∀ j ≤ k + 1, ∀ u : ℝ, ‖iteratedFDeriv ℝ j g u‖ ≤ MG)
    (hu1_cd : ContDiff ℝ k u₁) (hu2_cd : ContDiff ℝ k u₂)
    (hu1_bd : ∀ l : ℕ, 1 ≤ l → l ≤ k → ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ l u₁ a‖ ≤ Bu)
    (hu2_bd : ∀ l : ℕ, 1 ≤ l → l ≤ k → ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ l u₂ a‖ ≤ Bu)
    (hudiff_bd : ∀ i ≤ k, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun p => u₁ p - u₂ p) a‖ ≤ Cu * Δ) :
    ∀ i ≤ k, ∀ a : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i (fun p => g (u₁ p) - g (u₂ p)) a‖ ≤
        ((2 : ℝ) ^ k * Cu * ((k.factorial : ℝ) * MG * Bu ^ k)) * Δ := by
  have hdg_cd : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg_cd).2
  have hdg_bd : ∀ j ≤ k, ∀ u : ℝ, ‖iteratedFDeriv ℝ j (deriv g) u‖ ≤ MG := fun j hj u => by
    have h1 : ‖iteratedFDeriv ℝ j (deriv g) u‖ = ‖iteratedFDeriv ℝ (j + 1) g u‖ := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        ← iteratedDeriv_succ']
    rw [h1]; exact hg_bd (j + 1) (by omega) u
  have hBu_pos : 0 < Bu := by linarith
  let CG' : ℝ := (k.factorial : ℝ) * MG * Bu ^ k
  have hCG'_nn : 0 ≤ CG' := by positivity
  let μ1 : Measure (ℝ × ℝ) := volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hμ1_vol : (μ1 Set.univ).toReal = 1 := by
    dsimp only [μ1]
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    norm_num
  have hIntCG : Integrable (fun _ : ℝ × ℝ => CG') μ1 := by
    have : IsFiniteMeasure μ1 := ⟨by
      simp only [μ1, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top⟩
    exact integrable_const CG'
  let F_had : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a τ => deriv g ((1 - τ.1) * u₂ a + τ.1 * u₁ a)
  have hFhad_joint : ContDiff ℝ k (fun p : (ℝ × ℝ) × (ℝ × ℝ) => F_had p.1 p.2) :=
    (hdg_cd.of_le (by simp)).comp
      (((contDiff_const.sub (contDiff_fst.comp contDiff_snd)).mul (hu2_cd.comp contDiff_fst)).add
        ((contDiff_fst.comp contDiff_snd).mul (hu1_cd.comp contDiff_fst)))
  have hdom_had := SmoothVel.contDiff_integral_of_dominated hIntCG (fun _ => hCG'_nn) k F_had
    (fun τ => (hdg_cd.of_le (by simp)).comp ((contDiff_const.mul hu2_cd).add (contDiff_const.mul hu1_cd)))
    (fun i hi a => (continuous_iteratedFDeriv_fst_of_contDiff_prod hFhad_joint i hi a).aestronglyMeasurable)
    (fun i hi => by
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with τ hτ a
      have ht0 : 0 ≤ τ.1 := hτ.1.1
      have ht1 : τ.1 ≤ 1 := hτ.1.2
      let u_τ : ℝ × ℝ → ℝ := fun p => (1 - τ.1) * u₂ p + τ.1 * u₁ p
      have huτ_cd : ContDiff ℝ k u_τ := (contDiff_const.mul hu2_cd).add (contDiff_const.mul hu1_cd)
      have huτ_bd : ∀ l : ℕ, 1 ≤ l → l ≤ i → ‖iteratedFDeriv ℝ l u_τ a‖ ≤ Bu := fun l hl1 hli => by
        have hlik : ((l : ℕ) : WithTop ℕ∞) ≤ (k : ℕ) := by exact_mod_cast (hli.trans hi)
        have h1 : ContDiff ℝ (l : ℕ) (fun p => (1 - τ.1) • u₂ p) := (hu2_cd.of_le hlik).const_smul (1 - τ.1)
        have h2 : ContDiff ℝ (l : ℕ) (fun p => τ.1 • u₁ p) := (hu1_cd.of_le hlik).const_smul τ.1
        have hfn : u_τ = fun p => (1 - τ.1) • u₂ p + τ.1 • u₁ p := funext fun _ => by simp [u_τ]
        rw [hfn, iteratedFDeriv_add_fun h1.contDiffAt h2.contDiffAt,
          iteratedFDeriv_const_smul_fun (hu2_cd.of_le hlik).contDiffAt,
          iteratedFDeriv_const_smul_fun (hu1_cd.of_le hlik).contDiffAt]
        calc ‖(1 - τ.1) • iteratedFDeriv ℝ l u₂ a + τ.1 • iteratedFDeriv ℝ l u₁ a‖
            ≤ ‖(1 - τ.1) • iteratedFDeriv ℝ l u₂ a‖ + ‖τ.1 • iteratedFDeriv ℝ l u₁ a‖ := norm_add_le _ _
          _ = (1 - τ.1) * ‖iteratedFDeriv ℝ l u₂ a‖ + τ.1 * ‖iteratedFDeriv ℝ l u₁ a‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_nonneg (by linarith), abs_of_nonneg ht0]
          _ ≤ (1 - τ.1) * Bu + τ.1 * Bu :=
              add_le_add (mul_le_mul_of_nonneg_left (hu2_bd l hl1 (hli.trans hi) a) (by linarith))
                (mul_le_mul_of_nonneg_left (hu1_bd l hl1 (hli.trans hi) a) ht0)
          _ = Bu := by ring
      have hle := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := i) (N := (k : ℕ))
        (hdg_cd.of_le (by simp)) huτ_cd (by exact_mod_cast hi) a
        (fun l hl => hdg_bd l (hl.trans hi) (u_τ a))
        (fun l hl1 hli => (huτ_bd l hl1 hli).trans (le_self_pow₀ hBu1 (by omega)))
      have hfac : (i.factorial : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hi
      have hpow : Bu ^ i ≤ Bu ^ k := pow_le_pow_right₀ hBu1 hi
      calc ‖iteratedFDeriv ℝ i (fun x => F_had x τ) a‖
          ≤ (i.factorial : ℝ) * MG * Bu ^ i := hle
        _ ≤ (k.factorial : ℝ) * MG * Bu ^ k :=
            mul_le_mul (mul_le_mul_of_nonneg_right hfac hMG) hpow (by positivity) (by positivity))
  have hhad_eq : (fun p : ℝ × ℝ => g (u₁ p) - g (u₂ p)) =
      fun p => (u₁ p - u₂ p) * ∫ τ, F_had p τ ∂μ1 := by
    ext p
    rw [ftc_hadamard_1d hg_cd (u₂ p) (u₁ p)]; congr 1
    dsimp only [μ1, F_had]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hpm := MeasureTheory.integral_prod_mul (μ := volume.restrict (Icc (0 : ℝ) 1))
      (ν := volume.restrict (Icc (0 : ℝ) 1))
      (f := fun t : ℝ => deriv g ((1 - t) * u₂ p + t * u₁ p)) (g := fun _ : ℝ => (1 : ℝ))
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one] at hpm
    simpa [Real.volume_Icc] using hpm.symm
  rw [hhad_eq]
  intro i hi a
  have hdom_bd : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (fun p => ∫ τ, F_had p τ ∂μ1) x‖ ≤ CG' := fun j hj x =>
    (hdom_had.2 j hj x).trans (by rw [integral_const, smul_eq_mul, Measure.real, hμ1_vol, one_mul])
  exact (norm_iteratedFDeriv_mul_const_le (mul_nonneg hCu hΔ) hCG'_nn (hu1_cd.sub hu2_cd)
    hdom_had.1 hudiff_bd hdom_bd hi a).trans (by dsimp only [CG']; linarith)

/-- Pointwise representation of `Tcut ϱ d₂ - Tcut ϱ d₁` as a bounded integral over `Icc (-d₂) d₂ ×ˢ P.E`. -/
private lemma mid_Tcut_rep (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {d₁ d₂ lam : ℝ} (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂) (hlam : 0 < lam)
    {Z Ze q : ℝ × ℝ → ℝ} (hZ_ok : GraphOK P Z) (hZe_cont : Continuous Ze)
    (hZe_eq' : ∀ p : ℝ × ℝ, p.2 ∈ P.E → Ze p = Z p)
    (hq_cont : ContinuousOn q ((univ : Set ℝ) ×ˢ P.E))
    (hq_bd : ∃ Mq ≥ (0 : ℝ), ∀ p : ℝ × ℝ, p.2 ∈ P.E → |q p| ≤ Mq)
    {a : ℝ × ℝ} (haE : a.2 ∈ P.E) :
    Tcut ϱ d₂ lam P Z q a - Tcut ϱ d₁ lam P Z q a =
      ∫ w in Icc (-d₂) d₂ ×ˢ P.E,
        Gmid ϱ d₁ d₂ (w.1, a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2)) *
          q (a.1 - lam * w.1, w.2) := by
  have hd₂ : 0 < d₂ := lt_of_lt_of_le hd₁ hd₁₂
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc
  let Sdom : Set (ℝ × ℝ) := Icc (-d₂) d₂ ×ˢ P.E
  have hSdom_meas : MeasurableSet Sdom := measurableSet_Icc.prod hE_meas
  have hE_sub_hi : P.E ⊆ Icc (-P.hi) P.hi := fun y hy => by
    rw [hE_eq] at hy; rcases hy with h | h <;>
      exact ⟨by linarith [h.1, hP.lo_pos, hP.lo_lt_hi], by linarith [h.2, hP.lo_pos, hP.lo_lt_hi]⟩
  have hSdom_fin : volume Sdom < ⊤ := by
    refine lt_of_le_of_lt (measure_mono (Set.prod_mono Subset.rfl hE_sub_hi)) ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  obtain ⟨hG_cd, MG, hMG1, hG_bd⟩ := Gmid_contDiff_and_bdd ϱ hd₁ hd₁₂ 0
  obtain ⟨Mq, hMq_nn, hMq⟩ := hq_bd
  have hTone : ∀ d : ℝ, 0 < d → d ≤ d₂ →
      Tcut ϱ d lam P Z q a =
        ∫ s in Icc (-d₂) d₂, ∫ y' in P.E,
          Gcut ϱ d (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) * q (a.1 - lam * s, y') := fun d hd _hdd₂ => by
    dsimp only [Tcut]
    have hsub1 := MeasureTheory.integral_sub_left_eq_self (μ := volume) (fun t =>
      ∫ y' in P.E, Gcut ϱ d (t / lam, a.2 - y' + Z a - Z (a.1 - t, y')) * q (a.1 - t, y') / lam) a.1
    have hsub1' : (∫ x', ∫ y' in P.E, Gcut ϱ d ((a.1 - x') / lam, a.2 - y' + Z a - Z (x', y')) * q (x', y') / lam) =
        ∫ t, ∫ y' in P.E, Gcut ϱ d (t / lam, a.2 - y' + Z a - Z (a.1 - t, y')) * q (a.1 - t, y') / lam := by
      simpa only [sub_sub_cancel] using hsub1
    rw [hsub1']
    have hsub2 := Measure.integral_comp_mul_left (g := fun t =>
      ∫ y' in P.E, Gcut ϱ d (t / lam, a.2 - y' + Z a - Z (a.1 - t, y')) * q (a.1 - t, y') / lam) lam
    simp only [abs_inv, abs_of_pos hlam, smul_eq_mul, mul_div_cancel_left₀ _ hlam.ne'] at hsub2
    have hsub2' : (∫ t, ∫ y' in P.E, Gcut ϱ d (t / lam, a.2 - y' + Z a - Z (a.1 - t, y')) * q (a.1 - t, y') / lam) =
        ∫ s, lam * ∫ y' in P.E, Gcut ϱ d (s, a.2 - y' + Z a - Z (a.1 - lam * s, y')) * q (a.1 - lam * s, y') / lam := by
      rw [integral_const_mul, hsub2, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
    rw [hsub2']
    have hrew_s : (fun s : ℝ => lam * ∫ y' in P.E, Gcut ϱ d (s, a.2 - y' + Z a - Z (a.1 - lam * s, y')) * q (a.1 - lam * s, y') / lam) =
        fun s => ∫ y' in P.E, Gcut ϱ d (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) * q (a.1 - lam * s, y') := by
      ext s; rw [← integral_const_mul]
      refine setIntegral_congr_fun hE_meas fun y' hy' => ?_
      rw [hZe_eq' a haE, hZe_eq' (a.1 - lam * s, y') hy']; field_simp [hlam.ne']
    rw [hrew_s]
    have hsupp_s : ∀ s : ℝ, s ∉ Icc (-d₂) d₂ →
        (∫ y' in P.E, Gcut ϱ d (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) * q (a.1 - lam * s, y')) = 0 := fun s hs => by
      have hgt : d₂ < |s| := by by_contra hc; push Not at hc; exact hs (abs_le.1 hc)
      obtain ⟨r, hr_lt, hr_zero⟩ := ϱ.support
      have hr_le : r ≤ |s / d| := by rw [abs_div, abs_of_pos hd, le_div_iff₀ hd]; nlinarith
      have h0 : ∀ y' : ℝ, Gcut ϱ d (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) * q (a.1 - lam * s, y') = 0 := fun y' => by
        dsimp only [Gcut]; rw [hr_zero _ hr_le]; simp
      simp only [h0, integral_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_s]
  rw [hTone d₂ hd₂ le_rfl, hTone d₁ hd₁ hd₁₂]
  have hint_cut : ∀ d : ℝ, 0 < d →
      IntegrableOn (fun s => ∫ y' in P.E, Gcut ϱ d (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) * q (a.1 - lam * s, y'))
        (Icc (-d₂) d₂) volume := fun d hd => by
    have hmeas_2d : AEStronglyMeasurable (fun w : ℝ × ℝ =>
        Gcut ϱ d (w.1, a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2)) * q (a.1 - lam * w.1, w.2))
        (volume.restrict Sdom) := by
      have hG_meas : Measurable (Gcut ϱ d) := by
        unfold Gcut
        exact (((ϱ.smooth.continuous.comp (continuous_fst.div_const d)).mul
          (ϱ.smooth.continuous.comp (continuous_snd.div_const d))).measurable).div
          ((continuous_const.mul (((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt)).measurable)
      have hu_cont : Continuous (fun w : ℝ × ℝ => (w.1, a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2))) :=
        continuous_fst.prodMk (((continuous_const.sub continuous_snd).add continuous_const).sub
          (hZe_cont.comp ((continuous_const.sub (continuous_const.mul continuous_fst)).prodMk continuous_snd)))
      have hq_meas : AEStronglyMeasurable (fun w : ℝ × ℝ => q (a.1 - lam * w.1, w.2)) (volume.restrict Sdom) :=
        (hq_cont.comp (s := Sdom) ((continuous_const.sub (continuous_const.mul continuous_fst)).prodMk continuous_snd).continuousOn
          (fun w hw => ⟨Set.mem_univ _, hw.2⟩)).aestronglyMeasurable hSdom_meas
      exact (hG_meas.comp hu_cont.measurable).aestronglyMeasurable.mul hq_meas
    have hinner_meas : AEStronglyMeasurable (fun s : ℝ => ∫ y' in P.E,
        Gcut ϱ d (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) * q (a.1 - lam * s, y'))
        (volume.restrict (Icc (-d₂) d₂)) := by
      dsimp only [Sdom] at hmeas_2d
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hmeas_2d
      exact hmeas_2d.integral_prod_right'
    let R_y : ℝ := P.hi - P.lo
    have hRy_pos : 0 < R_y := sub_pos.2 hP.lo_lt_hi
    let C_env : ℝ := Mq * (8 * √R_y) / (2 * π)
    have hdom_int : IntegrableOn (fun s : ℝ => C_env * |s| ^ (-(1 / 2 : ℝ))) (Icc (-d₂) d₂) volume :=
      (integrableOn_abs_rpow_neg_half hd₂).1.const_mul C_env
    refine hdom_int.mono' hinner_meas ?_
    have hne0 : ∀ᵐ s ∂(volume.restrict (Icc (-d₂) d₂)), s ≠ 0 := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton _
      filter_upwards [this] with s hs _; exact hs
    filter_upwards [hne0] with s hs0
    have hG_bd_pt : ∀ u : ℝ, |Gcut ϱ d (s, u)| ≤ 1 / (2 * π * √(s ^ 2 + u ^ 2)) := fun u => by
      dsimp only [Gcut]
      rw [abs_div, abs_mul, abs_of_nonneg (ϱ.range _).1, abs_of_nonneg (ϱ.range _).1,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * √(s ^ 2 + u ^ 2))]
      exact div_le_div_of_nonneg_right
        ((mul_le_mul (ϱ.range _).2 (ϱ.range _).2 (ϱ.range _).1 zero_le_one).trans (by norm_num)) (by positivity)
    have hpiece : ∀ (a₁ b₁ : ℝ), a₁ < b₁ → b₁ - a₁ = R_y → Icc a₁ b₁ ⊆ P.E →
        (∀ y₁ ∈ Icc a₁ b₁, ∀ y₂ ∈ Icc a₁ b₁, 0 < y₁ * y₂) →
        ∫ y' in Icc a₁ b₁, ‖Gcut ϱ d (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) * q (a.1 - lam * s, y')‖ ≤
          (Mq * (4 * √R_y) / (2 * π)) * |s| ^ (-(1 / 2 : ℝ)) := fun a₁ b₁ hab₁ hlen hsub hpos_prod => by
      let φ : ℝ → ℝ := fun y' => y' + Ze (a.1 - lam * s, y')
      have hφ_cont : ContinuousOn φ (Icc a₁ b₁) :=
        (continuous_id.add (hZe_cont.comp (continuous_const.prodMk continuous_id))).continuousOn
      have hφ_exp : ∀ y₁ ∈ Icc a₁ b₁, ∀ y₂ ∈ Icc a₁ b₁, |y₁ - y₂| / 2 ≤ |φ y₁ - φ y₂| := fun y₁ hy₁ y₂ hy₂ => by
        have hlip := hZ_ok.lip (a.1 - lam * s) y₁ (hsub hy₁) y₂ (hsub hy₂) (hpos_prod y₁ hy₁ y₂ hy₂)
        rw [← hZe_eq' (a.1 - lam * s, y₁) (hsub hy₁), ← hZe_eq' (a.1 - lam * s, y₂) (hsub hy₂)] at hlip
        dsimp only [φ]
        have htri : |y₁ - y₂| ≤ |(y₁ + Ze (a.1 - lam * s, y₁)) - (y₂ + Ze (a.1 - lam * s, y₂))| +
            |Ze (a.1 - lam * s, y₁) - Ze (a.1 - lam * s, y₂)| := by
          calc |y₁ - y₂| = |((y₁ + Ze (a.1 - lam * s, y₁)) - (y₂ + Ze (a.1 - lam * s, y₂))) -
                  (Ze (a.1 - lam * s, y₁) - Ze (a.1 - lam * s, y₂))| := by congr 1; ring
            _ ≤ _ := abs_sub _ _
        linarith
      obtain ⟨y₀, hy₀, hlow⟩ := integral_inv_sqrt_expansive_le (c := a.2 + Ze a) hab₁ hφ_cont hφ_exp
      have hshift_int : IntegrableOn (fun y' : ℝ => |y' - y₀| ^ (-(1 / 2 : ℝ))) (Icc a₁ b₁) volume := by
        have h1 := (integrableOn_abs_rpow_neg_half hRy_pos).1
        have hmp := measurePreserving_sub_right volume y₀
        have hemb := (MeasurableEquiv.subRight y₀).measurableEmbedding
        have hsub_pre : Icc a₁ b₁ ⊆ (fun y' => y' - y₀) ⁻¹' Icc (-R_y) R_y := fun y' hy' =>
          ⟨by linarith [hy'.1, hy₀.2, hlen], by linarith [hy'.2, hy₀.1, hlen]⟩
        exact ((hmp.integrableOn_comp_preimage hemb).2 h1).mono_set hsub_pre
      have hshift_le : ∫ y' in Icc a₁ b₁, |y' - y₀| ^ (-(1 / 2 : ℝ)) ≤ 4 * √R_y := by
        have hmp := measurePreserving_sub_right volume y₀
        have hemb := (MeasurableEquiv.subRight y₀).measurableEmbedding
        have hsub_pre : Icc a₁ b₁ ⊆ (fun y' => y' - y₀) ⁻¹' Icc (-R_y) R_y := fun y' hy' =>
          ⟨by linarith [hy'.1, hy₀.2, hlen], by linarith [hy'.2, hy₀.1, hlen]⟩
        calc ∫ y' in Icc a₁ b₁, |y' - y₀| ^ (-(1 / 2 : ℝ))
            ≤ ∫ y' in (fun y' => y' - y₀) ⁻¹' Icc (-R_y) R_y, |y' - y₀| ^ (-(1 / 2 : ℝ)) :=
              setIntegral_mono_set ((hmp.integrableOn_comp_preimage hemb).2 (integrableOn_abs_rpow_neg_half hRy_pos).1)
                (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _) (Eventually.of_forall hsub_pre)
          _ = ∫ t in Icc (-R_y) R_y, |t| ^ (-(1 / 2 : ℝ)) :=
              MeasurePreserving.setIntegral_preimage_emb hmp hemb (fun t => |t| ^ (-(1 / 2 : ℝ))) (Icc (-R_y) R_y)
          _ = 4 * √R_y := (integrableOn_abs_rpow_neg_half hRy_pos).2
      have hpt : ∀ y' ∈ Icc a₁ b₁, y' ≠ y₀ →
          ‖Gcut ϱ d (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) * q (a.1 - lam * s, y')‖ ≤
            (Mq / (2 * π) * |s| ^ (-(1 / 2 : ℝ))) * |y' - y₀| ^ (-(1 / 2 : ℝ)) := fun y' hy' hne_y => by
        have hlow' := hlow y' hy'
        have habs_s : 0 < |s| := abs_pos.2 hs0
        have habs_y : 0 < |y' - y₀| := abs_pos.2 (sub_ne_zero.2 hne_y)
        have hu_eq : a.2 - y' + Ze a - Ze (a.1 - lam * s, y') = (a.2 + Ze a) - φ y' := by dsimp only [φ]; ring
        have hsq_ge : |s| * |y' - y₀| ≤ s ^ 2 + (a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) ^ 2 := by
          rw [hu_eq]
          have h1 : |y' - y₀| / 2 ≤ |(a.2 + Ze a) - φ y'| := hlow'
          have h2 : 2 * |s| * |(a.2 + Ze a) - φ y'| ≤ s ^ 2 + ((a.2 + Ze a) - φ y') ^ 2 := by
            have := sq_nonneg (|s| - |(a.2 + Ze a) - φ y'|)
            nlinarith [sq_abs s, sq_abs ((a.2 + Ze a) - φ y')]
          nlinarith
        have hsqrt_ge : √(|s| * |y' - y₀|) ≤ √(s ^ 2 + (a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) ^ 2) :=
          Real.sqrt_le_sqrt hsq_ge
        have hinv_le : 1 / √(s ^ 2 + (a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) ^ 2) ≤
            |s| ^ (-(1 / 2 : ℝ)) * |y' - y₀| ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg habs_s.le, Real.rpow_neg habs_y.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
            ← mul_inv, ← Real.sqrt_mul habs_s.le, one_div]
          exact inv_anti₀ (Real.sqrt_pos.2 (mul_pos habs_s habs_y)) hsqrt_ge
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        calc |Gcut ϱ d (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y'))| * |q (a.1 - lam * s, y')|
            ≤ (1 / (2 * π * √(s ^ 2 + (a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) ^ 2))) * Mq :=
              mul_le_mul (hG_bd_pt _) (hMq _ (hsub hy')) (abs_nonneg _) (by positivity)
          _ = (Mq / (2 * π)) * (1 / √(s ^ 2 + (a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) ^ 2)) := by ring
          _ ≤ (Mq / (2 * π)) * (|s| ^ (-(1 / 2 : ℝ)) * |y' - y₀| ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left hinv_le (by positivity)
          _ = (Mq / (2 * π) * |s| ^ (-(1 / 2 : ℝ))) * |y' - y₀| ^ (-(1 / 2 : ℝ)) := by ring
      have hint_lhs : IntegrableOn (fun y' => ‖Gcut ϱ d (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) * q (a.1 - lam * s, y')‖)
          (Icc a₁ b₁) volume := by
        have hmeas_y : AEStronglyMeasurable (fun y' => Gcut ϱ d (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) * q (a.1 - lam * s, y'))
            (volume.restrict (Icc a₁ b₁)) := by
          have hG_meas : Measurable (Gcut ϱ d) := by
            unfold Gcut
            exact (((ϱ.smooth.continuous.comp (continuous_fst.div_const d)).mul
              (ϱ.smooth.continuous.comp (continuous_snd.div_const d))).measurable).div
              ((continuous_const.mul (((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt)).measurable)
          have hu_cont : Continuous (fun y' : ℝ => (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y'))) :=
            continuous_const.prodMk (((continuous_const.sub continuous_id).add continuous_const).sub
              (hZe_cont.comp (continuous_const.prodMk continuous_id)))
          have hq_y : AEStronglyMeasurable (fun y' : ℝ => q (a.1 - lam * s, y')) (volume.restrict (Icc a₁ b₁)) :=
            (hq_cont.comp (s := Icc a₁ b₁) (continuous_const.prodMk continuous_id).continuousOn
              (fun y' hy' => ⟨Set.mem_univ _, hsub hy'⟩)).aestronglyMeasurable measurableSet_Icc
          exact (hG_meas.comp hu_cont.measurable).aestronglyMeasurable.mul hq_y
        refine (hshift_int.const_mul (Mq / (2 * π) * |s| ^ (-(1 / 2 : ℝ)))).mono' hmeas_y.norm ?_
        have hne_y : ∀ᵐ y' ∂(volume.restrict (Icc a₁ b₁)), y' ≠ y₀ := by
          rw [ae_restrict_iff' measurableSet_Icc]
          have : ({y₀} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton _
          filter_upwards [this] with y' hy' _; exact hy'
        filter_upwards [ae_restrict_mem measurableSet_Icc, hne_y] with y' hy' hne
        simpa only [norm_norm] using hpt y' hy' hne
      calc ∫ y' in Icc a₁ b₁, ‖Gcut ϱ d (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) * q (a.1 - lam * s, y')‖
          ≤ ∫ y' in Icc a₁ b₁, (Mq / (2 * π) * |s| ^ (-(1 / 2 : ℝ))) * |y' - y₀| ^ (-(1 / 2 : ℝ)) := by
            refine setIntegral_mono_ae_restrict hint_lhs (hshift_int.const_mul _) ?_
            have hne_y : ∀ᵐ y' ∂(volume.restrict (Icc a₁ b₁)), y' ≠ y₀ := by
              rw [ae_restrict_iff' measurableSet_Icc]
              have : ({y₀} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton _
              filter_upwards [this] with y' hy' _; exact hy'
            filter_upwards [ae_restrict_mem measurableSet_Icc, hne_y] with y' hy' hne
            exact hpt y' hy' hne
        _ = (Mq / (2 * π) * |s| ^ (-(1 / 2 : ℝ))) * ∫ y' in Icc a₁ b₁, |y' - y₀| ^ (-(1 / 2 : ℝ)) :=
            integral_const_mul _ _
        _ ≤ (Mq / (2 * π) * |s| ^ (-(1 / 2 : ℝ))) * (4 * √R_y) :=
            mul_le_mul_of_nonneg_left hshift_le (by positivity)
        _ = (Mq * (4 * √R_y) / (2 * π)) * |s| ^ (-(1 / 2 : ℝ)) := by ring
    have hp1 := hpiece (-P.hi) (-P.lo) (by linarith [hP.lo_lt_hi]) (by dsimp only [R_y]; ring)
      (by rw [hE_eq]; exact Set.subset_union_left)
      (fun y₁ hy₁ y₂ hy₂ => mul_pos_of_neg_of_neg (by linarith [hy₁.2, hP.lo_pos]) (by linarith [hy₂.2, hP.lo_pos]))
    have hp2 := hpiece P.lo P.hi hP.lo_lt_hi rfl
      (by rw [hE_eq]; exact Set.subset_union_right)
      (fun y₁ hy₁ y₂ hy₂ => mul_pos (by linarith [hy₁.1, hP.lo_pos]) (by linarith [hy₂.1, hP.lo_pos]))
    have hdisj : Disjoint (Icc (-P.hi) (-P.lo)) (Icc P.lo P.hi) :=
      Set.disjoint_left.2 fun y h1 h2 => by linarith [h1.2, h2.1, hP.lo_pos]
    have hbd_E : ∫ y' in P.E, ‖Gcut ϱ d (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) * q (a.1 - lam * s, y')‖ ≤
        C_env * |s| ^ (-(1 / 2 : ℝ)) := by
      rw [hE_eq]
      have hint_on_s : ∀ s_set : Set ℝ, MeasurableSet s_set → s_set ⊆ P.E →
          IntegrableOn (fun y' => Gcut ϱ d (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) * q (a.1 - lam * s, y'))
            s_set volume := fun s_set hs_meas hs_sub => by
        have hfin : volume s_set < ⊤ :=
          lt_of_le_of_lt (measure_mono (hs_sub.trans hE_sub_hi)) measure_Icc_lt_top
        have : IsFiniteMeasure (volume.restrict s_set) := ⟨by simp [hfin]⟩
        have hG_meas : Measurable (Gcut ϱ d) := by
          unfold Gcut
          exact (((ϱ.smooth.continuous.comp (continuous_fst.div_const d)).mul
            (ϱ.smooth.continuous.comp (continuous_snd.div_const d))).measurable).div
            ((continuous_const.mul (((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt)).measurable)
        have hu_cont : Continuous (fun y' : ℝ => (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y'))) :=
          continuous_const.prodMk (((continuous_const.sub continuous_id).add continuous_const).sub
            (hZe_cont.comp (continuous_const.prodMk continuous_id)))
        have hq_y : AEStronglyMeasurable (fun y' : ℝ => q (a.1 - lam * s, y')) (volume.restrict s_set) :=
          (hq_cont.comp (s := s_set) (continuous_const.prodMk continuous_id).continuousOn
            (fun y' hy' => ⟨Set.mem_univ _, hs_sub hy'⟩)).aestronglyMeasurable hs_meas
        refine (integrable_const (Mq / (2 * π * |s|))).mono'
          ((hG_meas.comp hu_cont.measurable).aestronglyMeasurable.mul hq_y) ?_
        filter_upwards [ae_restrict_mem hs_meas] with y' hy'
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have hrad : |s| ≤ √(s ^ 2 + (a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (a.2 - y' + Ze a - Ze (a.1 - lam * s, y'))])
        have h1 : |Gcut ϱ d (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y'))| ≤ 1 / (2 * π * |s|) :=
          (hG_bd_pt _).trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
            (mul_le_mul_of_nonneg_left hrad (by positivity)))
        calc |Gcut ϱ d (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y'))| * |q (a.1 - lam * s, y')|
            ≤ (1 / (2 * π * |s|)) * Mq := mul_le_mul h1 (hMq _ (hs_sub hy')) (abs_nonneg _) (by positivity)
          _ = Mq / (2 * π * |s|) := by ring
      rw [MeasureTheory.setIntegral_union hdisj measurableSet_Icc
        (hint_on_s _ measurableSet_Icc (by rw [hE_eq]; exact Set.subset_union_left)).norm
        (hint_on_s _ measurableSet_Icc (by rw [hE_eq]; exact Set.subset_union_right)).norm]
      have hsum_env : (Mq * (4 * √R_y) / (2 * π)) * |s| ^ (-(1 / 2 : ℝ)) +
          (Mq * (4 * √R_y) / (2 * π)) * |s| ^ (-(1 / 2 : ℝ)) = C_env * |s| ^ (-(1 / 2 : ℝ)) := by
        dsimp only [C_env]; ring
      linarith [hp1, hp2, hsum_env]
    exact (MeasureTheory.norm_integral_le_integral_norm _).trans hbd_E
  rw [← integral_sub (hint_cut d₂ hd₂) (hint_cut d₁ hd₁)]
  have hcomb_s : ∫ s in Icc (-d₂) d₂,
      ((∫ y' in P.E, Gcut ϱ d₂ (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) * q (a.1 - lam * s, y')) -
       (∫ y' in P.E, Gcut ϱ d₁ (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) * q (a.1 - lam * s, y'))) =
      ∫ s in Icc (-d₂) d₂, ∫ y' in P.E,
        Gmid ϱ d₁ d₂ (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) * q (a.1 - lam * s, y') := by
    refine setIntegral_congr_ae measurableSet_Icc ?_
    have hne0 : ∀ᵐ (s : ℝ) ∂volume, s ≠ 0 := by
      have : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by rw [mem_ae_iff, compl_compl]; exact measure_singleton _
      filter_upwards [this] with s hs; exact hs
    filter_upwards [hne0] with s hs0 _
    have hint_y : ∀ d : ℝ, 0 < d →
        IntegrableOn (fun y' => Gcut ϱ d (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) * q (a.1 - lam * s, y'))
          P.E volume := fun d hd => by
      have hfin : volume P.E < ⊤ := lt_of_le_of_lt (measure_mono hE_sub_hi) measure_Icc_lt_top
      have : IsFiniteMeasure (volume.restrict P.E) := ⟨by simp [hfin]⟩
      have hG_meas : Measurable (Gcut ϱ d) := by
        unfold Gcut
        exact (((ϱ.smooth.continuous.comp (continuous_fst.div_const d)).mul
          (ϱ.smooth.continuous.comp (continuous_snd.div_const d))).measurable).div
          ((continuous_const.mul (((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt)).measurable)
      have hu_cont : Continuous (fun y' : ℝ => (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y'))) :=
        continuous_const.prodMk (((continuous_const.sub continuous_id).add continuous_const).sub
          (hZe_cont.comp (continuous_const.prodMk continuous_id)))
      have hq_y : AEStronglyMeasurable (fun y' : ℝ => q (a.1 - lam * s, y')) (volume.restrict P.E) :=
        (hq_cont.comp (s := P.E) (continuous_const.prodMk continuous_id).continuousOn
          (fun y' hy' => ⟨Set.mem_univ _, hy'⟩)).aestronglyMeasurable hE_meas
      refine (integrable_const (Mq / (2 * π * |s|))).mono'
        ((hG_meas.comp hu_cont.measurable).aestronglyMeasurable.mul hq_y) ?_
      filter_upwards [ae_restrict_mem hE_meas] with y' hy'
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hrad : |s| ≤ √(s ^ 2 + (a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (a.2 - y' + Ze a - Ze (a.1 - lam * s, y'))])
      have h1 : |Gcut ϱ d (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y'))| ≤ 1 / (2 * π * |s|) := by
        dsimp only [Gcut]
        rw [abs_div, abs_mul, abs_of_nonneg (ϱ.range _).1, abs_of_nonneg (ϱ.range _).1,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * √(s ^ 2 + (a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) ^ 2))]
        exact (div_le_div_of_nonneg_right
          ((mul_le_mul (ϱ.range _).2 (ϱ.range _).2 (ϱ.range _).1 zero_le_one).trans (by norm_num)) (by positivity)).trans
          (div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hrad (by positivity)))
      calc |Gcut ϱ d (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y'))| * |q (a.1 - lam * s, y')|
          ≤ (1 / (2 * π * |s|)) * Mq := mul_le_mul h1 (hMq _ hy') (abs_nonneg _) (by positivity)
        _ = Mq / (2 * π * |s|) := by ring
    rw [← integral_sub (hint_y d₂ hd₂) (hint_y d₁ hd₁)]
    refine setIntegral_congr_fun hE_meas fun y' _ => ?_
    dsimp only [Gmid]; ring
  rw [hcomb_s]
  have hint_mid : IntegrableOn (fun w : ℝ × ℝ =>
      Gmid ϱ d₁ d₂ (w.1, a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2)) * q (a.1 - lam * w.1, w.2))
      Sdom volume := by
    have : IsFiniteMeasure (volume.restrict Sdom) := ⟨by simp [hSdom_fin]⟩
    have hcont_G : Continuous (fun w : ℝ × ℝ => Gmid ϱ d₁ d₂ (w.1, a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2))) :=
      hG_cd.continuous.comp (continuous_fst.prodMk (((continuous_const.sub continuous_snd).add continuous_const).sub
        (hZe_cont.comp ((continuous_const.sub (continuous_const.mul continuous_fst)).prodMk continuous_snd))))
    have hq_meas : AEStronglyMeasurable (fun w : ℝ × ℝ => q (a.1 - lam * w.1, w.2)) (volume.restrict Sdom) :=
      (hq_cont.comp (s := Sdom) ((continuous_const.sub (continuous_const.mul continuous_fst)).prodMk continuous_snd).continuousOn
        (fun w hw => ⟨Set.mem_univ _, hw.2⟩)).aestronglyMeasurable hSdom_meas
    refine (integrable_const (MG * Mq)).mono' (hcont_G.aestronglyMeasurable.mul hq_meas) ?_
    filter_upwards [ae_restrict_mem hSdom_meas] with w hw
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |Gmid ϱ d₁ d₂ (w.1, a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2))| ≤ MG := by
      simpa [norm_iteratedFDeriv_zero] using hG_bd 0 (Nat.zero_le _) _
    exact mul_le_mul h1 (hMq _ hw.2) (abs_nonneg _) (by positivity)
  unfold IntegrableOn at hint_mid
  dsimp only [Sdom] at hint_mid ⊢
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_mid ⊢
  exact (MeasureTheory.integral_prod _ hint_mid).symm

/-- Horizontal partial derivative `∂_x f` of a globally `C^r` function `f : ℝ × ℝ → ℝ` is `C^{r-1}` with same norm bound. -/
private lemma mid_dx_props (f : ℝ × ℝ → ℝ) (r : ℕ) (B : ℝ) (hr : 1 ≤ r) (_hB : 0 ≤ B)
    (hf : ContDiff ℝ r f) (hbd : ∀ i ≤ r, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i f q‖ ≤ B) :
    ContDiff ℝ (r - 1 : ℕ) (fun q : ℝ × ℝ => deriv (fun x => f (x, q.2)) q.1) ∧
    ∀ i ≤ r - 1, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ => deriv (fun x => f (x, p.2)) p.1) q‖ ≤ B := by
  let evX : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, (0 : ℝ))
  have hevX_norm : ‖evX‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
    rw [one_mul]
    calc ‖L (1, (0 : ℝ))‖ ≤ ‖L‖ * ‖((1 : ℝ), (0 : ℝ))‖ := L.le_opNorm _
      _ = ‖L‖ := by simp [Prod.norm_def]
  have hdx_eq : (fun q : ℝ × ℝ => deriv (fun x => f (x, q.2)) q.1) = evX ∘ fderiv ℝ f := by
    ext q
    have hfd : HasFDerivAt f (fderiv ℝ f q) q :=
      (hf.differentiable (by exact_mod_cast (show r ≠ 0 by omega)) q).hasFDerivAt
    have hcomp : HasDerivAt (fun x : ℝ => (x, q.2)) (1, (0 : ℝ)) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    exact (hfd.comp_hasDerivAt q.1 hcomp).deriv
  rw [hdx_eq]
  have hfd_cd : ContDiff ℝ (r - 1 : ℕ) (fderiv ℝ f) := by
    have h1 : ((r - 1 : ℕ) : WithTop ℕ∞) + 1 = (r : WithTop ℕ∞) := by norm_cast; omega
    exact (contDiff_succ_iff_fderiv.1 (h1 ▸ hf)).2.2
  refine ⟨evX.contDiff.comp hfd_cd, fun i hi q => ?_⟩
  rw [evX.iteratedFDeriv_comp_left ((hfd_cd.of_le (by exact_mod_cast hi)).contDiffAt) le_rfl]
  calc ‖evX.compContinuousMultilinearMap (iteratedFDeriv ℝ i (fderiv ℝ f) q)‖
      ≤ ‖evX‖ * ‖iteratedFDeriv ℝ i (fderiv ℝ f) q‖ := evX.norm_compContinuousMultilinearMap_le _
    _ ≤ 1 * ‖iteratedFDeriv ℝ i (fderiv ℝ f) q‖ := mul_le_mul_of_nonneg_right hevX_norm (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ (i + 1) f q‖ := by rw [one_mul, norm_iteratedFDeriv_fderiv]
    _ ≤ B := hbd (i + 1) (by omega) q

/-- Horizontal slice `a ↦ f (a.1 - c, y')` of a globally `C^r` function `f : ℝ × ℝ → ℝ` has same `C^r` norm bound. -/
private lemma mid_slice_props (f : ℝ × ℝ → ℝ) (r : ℕ) (B c y' : ℝ) (_hB : 0 ≤ B)
    (hf : ContDiff ℝ r f) (hbd : ∀ i ≤ r, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i f q‖ ≤ B) :
    ContDiff ℝ r (fun a : ℝ × ℝ => f (a.1 - c, y')) ∧
    ∀ i ≤ r, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ => f (p.1 - c, y')) a‖ ≤ B := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hL_norm : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    rw [one_mul]; change ‖(p.1, (0 : ℝ))‖ ≤ ‖p‖
    simp [Prod.norm_def]
  have hfn : (fun a : ℝ × ℝ => f (a.1 - c, y')) = (fun q => f (q + (-c, y'))) ∘ L := by
    ext a; simp [L, Prod.mk_add_mk, sub_eq_add_neg]
  rw [hfn]
  have hsh_cd : ContDiff ℝ r (fun q : ℝ × ℝ => f (q + (-c, y'))) :=
    hf.comp (contDiff_id.add contDiff_const)
  refine ⟨hsh_cd.comp L.contDiff, fun i hi a => ?_⟩
  rw [L.iteratedFDeriv_comp_right hsh_cd a (i := i) (by exact_mod_cast hi)]
  have h1 : ‖(iteratedFDeriv ℝ i (fun q => f (q + (-c, y'))) (L a)).compContinuousLinearMap (fun _ => L)‖ ≤
      ‖iteratedFDeriv ℝ i (fun q => f (q + (-c, y'))) (L a)‖ * ∏ _ : Fin i, ‖L‖ :=
    ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
  have hprod : ∏ _ : Fin i, ‖L‖ ≤ 1 := by
    calc ∏ _ : Fin i, ‖L‖ = ‖L‖ ^ i := by simp
      _ ≤ 1 ^ i := pow_le_pow_left₀ (norm_nonneg _) hL_norm i
      _ = 1 := one_pow i
  calc ‖(iteratedFDeriv ℝ i (fun q => f (q + (-c, y'))) (L a)).compContinuousLinearMap (fun _ => L)‖
      ≤ ‖iteratedFDeriv ℝ i (fun q => f (q + (-c, y'))) (L a)‖ * 1 :=
        h1.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
    _ = ‖iteratedFDeriv ℝ i f (L a + (-c, y'))‖ := by
        rw [mul_one, iteratedFDeriv_comp_add_right]
    _ ≤ B := hbd i hi _

/-- FTC difference `a ↦ f (a.1 - c₁, y') - f (a.1 - c₂, y')` is `C^{r-1}` bounded by `|c₁ - c₂| * B`. -/
private lemma mid_shift_diff_props (f : ℝ × ℝ → ℝ) (r : ℕ) (B c₁ c₂ y' : ℝ) (hr : 1 ≤ r) (hB : 0 ≤ B)
    (hf : ContDiff ℝ r f) (hbd : ∀ i ≤ r, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i f q‖ ≤ B) :
    ContDiff ℝ (r - 1 : ℕ) (fun a : ℝ × ℝ => f (a.1 - c₁, y') - f (a.1 - c₂, y')) ∧
    ∀ i ≤ r - 1, ∀ a : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ => f (p.1 - c₁, y') - f (p.1 - c₂, y')) a‖ ≤ |c₁ - c₂| * B := by
  obtain ⟨hfx_cd, hfx_bd⟩ := mid_dx_props f r B hr hB hf hbd
  let fx : ℝ × ℝ → ℝ := fun q => deriv (fun x => f (x, q.2)) q.1
  have hftc : ∀ a : ℝ × ℝ, f (a.1 - c₁, y') - f (a.1 - c₂, y') =
      (c₂ - c₁) * ∫ τ in Icc (0 : ℝ) 1, fx (a.1 - (c₂ + τ * (c₁ - c₂)), y') := fun a => by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    let γ : ℝ → ℝ := fun τ => f (a.1 - (c₂ + τ * (c₁ - c₂)), y')
    have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt γ ((c₂ - c₁) * fx (a.1 - (c₂ + τ * (c₁ - c₂)), y')) τ := fun τ _ => by
      have h1 : HasDerivAt (fun t : ℝ => a.1 - (c₂ + t * (c₁ - c₂))) (c₂ - c₁) τ := by
        have := ((hasDerivAt_id τ).mul_const (c₁ - c₂)).const_add c₂ |>.const_sub a.1
        simpa [show -(0 + (1 * (c₁ - c₂))) = c₂ - c₁ by ring] using this
      have h2_raw := (hf.differentiable (by exact_mod_cast (show r ≠ 0 by omega)) _).hasFDerivAt.comp_hasDerivAt
        (a.1 - (c₂ + τ * (c₁ - c₂))) ((hasDerivAt_id _).prodMk (hasDerivAt_const _ y'))
      have h2 : HasDerivAt (fun x : ℝ => f (x, y')) (fx (a.1 - (c₂ + τ * (c₁ - c₂)), y'))
          (a.1 - (c₂ + τ * (c₁ - c₂))) := h2_raw.differentiableAt.hasDerivAt
      have hc_deriv := HasDerivAt.comp τ h2 h1
      change HasDerivAt γ _ τ
      simpa [γ, Function.comp_def, mul_comm] using hc_deriv
    have hcont : Continuous (fun τ : ℝ => (c₂ - c₁) * fx (a.1 - (c₂ + τ * (c₁ - c₂)), y')) :=
      continuous_const.mul (hfx_cd.continuous.comp
        ((continuous_const.sub (continuous_const.add (continuous_id.mul continuous_const))).prodMk continuous_const))
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul] at hval
    simpa [γ] using hval.symm
  let μ1 : Measure (ℝ × ℝ) := volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hμ1_vol : (μ1 Set.univ).toReal = 1 := by
    dsimp only [μ1]
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    norm_num
  have hIntB : Integrable (fun _ : ℝ × ℝ => B) μ1 := by
    have : IsFiniteMeasure μ1 := ⟨by
      simp only [μ1, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top⟩
    exact integrable_const B
  let F_tau : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a w => fx (a.1 - (c₂ + w.1 * (c₁ - c₂)), y')
  have hF_joint : ContDiff ℝ (r - 1 : ℕ) (fun p : (ℝ × ℝ) × (ℝ × ℝ) => F_tau p.1 p.2) :=
    hfx_cd.comp (((contDiff_fst.comp contDiff_fst).sub
      (contDiff_const.add ((contDiff_fst.comp contDiff_snd).mul contDiff_const))).prodMk contDiff_const)
  have hdom := SmoothVel.contDiff_integral_of_dominated hIntB (fun _ => hB) (r - 1) F_tau
    (fun w => (mid_slice_props fx (r - 1) B (c₂ + w.1 * (c₁ - c₂)) y' hB hfx_cd hfx_bd).1)
    (fun i hi a => (continuous_iteratedFDeriv_fst_of_contDiff_prod hF_joint i hi a).aestronglyMeasurable)
    (fun i hi => Eventually.of_forall fun w a =>
      (mid_slice_props fx (r - 1) B (c₂ + w.1 * (c₁ - c₂)) y' hB hfx_cd hfx_bd).2 i hi a)
  have heq_int : (fun a : ℝ × ℝ => f (a.1 - c₁, y') - f (a.1 - c₂, y')) =
      (c₂ - c₁) • (fun a => ∫ w, F_tau a w ∂μ1) := by
    ext a; rw [Pi.smul_apply, smul_eq_mul, hftc a]; congr 1
    dsimp only [μ1, F_tau]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hpm := MeasureTheory.integral_prod_mul (μ := volume.restrict (Icc (0 : ℝ) 1))
      (ν := volume.restrict (Icc (0 : ℝ) 1))
      (f := fun τ : ℝ => fx (a.1 - (c₂ + τ * (c₁ - c₂)), y')) (g := fun _ : ℝ => (1 : ℝ))
    simpa [Real.volume_Icc] using hpm.symm
  rw [heq_int]
  refine ⟨hdom.1.const_smul (c₂ - c₁), fun i hi a => ?_⟩
  rw [iteratedFDeriv_const_smul_apply ((hdom.1.of_le (by exact_mod_cast hi)).contDiffAt),
    norm_smul, Real.norm_eq_abs, abs_sub_comm]
  calc |c₁ - c₂| * ‖iteratedFDeriv ℝ i (fun a => ∫ w, F_tau a w ∂μ1) a‖
      ≤ |c₁ - c₂| * ∫ _w, B ∂μ1 := mul_le_mul_of_nonneg_left (hdom.2 i hi a) (abs_nonneg _)
    _ = |c₁ - c₂| * B := by rw [integral_const, smul_eq_mul, Measure.real, hμ1_vol, one_mul]

/-- Pointwise `C^k` bounds in `a` on the mid-range integrands `I1(·, w)` and `I2(·, w)` for fixed `w`. -/
private lemma mid_integrand_bounds (k : ℕ) {G : ℝ × ℝ → ℝ} {p : ℝ → ℝ}
    {d₂ lam_hi MG Mp Cext M_Z : ℝ}
    (hd₂ : 0 < d₂) (hlam_hi_pos : 0 < lam_hi) (hMG1 : 1 ≤ MG) (hMp_pos : 0 < Mp)
    (hCext_pos : 0 < Cext) (hM_Z : 0 ≤ M_Z)
    (hG_cd : ContDiff ℝ ∞ G) (hG_bd : ∀ i ≤ k + 1, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ i G z‖ ≤ MG) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {Ze₁ Ze₂ : ℝ × ℝ → ℝ} {lam₁ lam₂ Δ : ℝ} {w : ℝ × ℝ},
        0 < lam₁ → lam₁ ≤ lam_hi → 0 < lam₂ → lam₂ ≤ lam_hi → 0 ≤ Δ → |lam₁ - lam₂| ≤ Δ →
        ContDiff ℝ (k + 2 : ℕ) Ze₁ →
        (∀ i ≤ k + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze₁ q‖ ≤ Cext * M_Z) →
        ContDiff ℝ (k + 2 : ℕ) Ze₂ →
        (∀ i ≤ k + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze₂ q‖ ≤ Cext * M_Z) →
        ContDiff ℝ (k + 2 : ℕ) (fun q => Ze₁ q - Ze₂ q) →
        (∀ i ≤ k + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun q => Ze₁ q - Ze₂ q) q‖ ≤ Cext * Δ) →
        |w.1| ≤ d₂ → |p w.2| ≤ Mp →
        (∀ i ≤ k, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun x : ℝ × ℝ =>
            (G (w.1, x.2 - w.2 + Ze₁ x - Ze₁ (x.1 - lam₁ * w.1, w.2)) -
             G (w.1, x.2 - w.2 + Ze₂ x - Ze₂ (x.1 - lam₂ * w.1, w.2))) * p w.2) a‖ ≤ Mp * C₁ * Δ) ∧
        (∀ i ≤ k, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun x : ℝ × ℝ =>
            (G (w.1, x.2 - w.2 + Ze₁ x - Ze₁ (x.1 - lam₁ * w.1, w.2)) *
                (lam₁ * deriv (fun t => Ze₁ (t, w.2)) (x.1 - lam₁ * w.1)) -
             G (w.1, x.2 - w.2 + Ze₂ x - Ze₂ (x.1 - lam₂ * w.1, w.2)) *
                (lam₂ * deriv (fun t => Ze₂ (t, w.2)) (x.1 - lam₂ * w.1))) * p w.2) a‖ ≤ Mp * C₂ * Δ) := by
  obtain ⟨MZ, hMZ_def⟩ : ∃ x : ℝ, x = Cext * M_Z + 1 := ⟨_, rfl⟩
  have hMZ1 : 1 ≤ MZ := by rw [hMZ_def]; linarith [mul_nonneg hCext_pos.le hM_Z]
  have hMZ_pos : 0 < MZ := by linarith
  obtain ⟨B_u, hBu_def⟩ : ∃ x : ℝ, x = 1 + 4 * MZ := ⟨_, rfl⟩
  have hBu1 : 1 ≤ B_u := by rw [hBu_def]; linarith
  have hBu_pos : 0 < B_u := by linarith
  have hMG_pos : 0 < MG := by linarith
  obtain ⟨C_u, hCu_def⟩ : ∃ x : ℝ, x = 2 * Cext + d₂ * MZ := ⟨_, rfl⟩
  have hCu_pos : 0 < C_u := by rw [hCu_def]; positivity
  obtain ⟨C_G, hCG_def⟩ : ∃ x : ℝ, x = (k.factorial : ℝ) * MG * B_u ^ k := ⟨_, rfl⟩
  have hCG_pos : 0 < C_G := by rw [hCG_def]; positivity
  obtain ⟨C_1, hC1_def⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ k * C_u * C_G := ⟨_, rfl⟩
  have hC1_pos : 0 < C_1 := by rw [hC1_def]; positivity
  obtain ⟨C_h1, hCh1_def⟩ : ∃ x : ℝ, x = lam_hi * MZ + 1 := ⟨_, rfl⟩
  have hCh1_pos : 0 < C_h1 := by rw [hCh1_def]; positivity
  obtain ⟨C_dh, hCdh_def⟩ : ∃ x : ℝ, x = MZ + lam_hi * (Cext + d₂ * MZ) := ⟨_, rfl⟩
  have hCdh_pos : 0 < C_dh := by rw [hCdh_def]; positivity
  obtain ⟨C_2, hC2_def⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ k * C_1 * C_h1 + (2 : ℝ) ^ k * C_G * C_dh := ⟨_, rfl⟩
  have hC2_pos : 0 < C_2 := by rw [hC2_def]; positivity
  refine ⟨C_1, C_2, hC1_pos, hC2_pos, fun {Ze₁ Ze₂ lam₁ lam₂ Δ w} hlam₁ hlam₁_hi hlam₂ hlam₂_hi hΔ hlam_diff
      hZe₁_cd hZe₁_bd hZe₂_cd hZe₂_bd hZed_cd hZed_bd hw1 hpw => ?_⟩
  obtain ⟨hZe1x_cd, hZe1x_bd⟩ := mid_dx_props Ze₁ (k + 2) (Cext * M_Z) (by omega) (mul_nonneg hCext_pos.le hM_Z) hZe₁_cd hZe₁_bd
  obtain ⟨hZe2x_cd, hZe2x_bd⟩ := mid_dx_props Ze₂ (k + 2) (Cext * M_Z) (by omega) (mul_nonneg hCext_pos.le hM_Z) hZe₂_cd hZe₂_bd
  obtain ⟨hZedx_cd, hZedx_bd⟩ := mid_dx_props (fun q => Ze₁ q - Ze₂ q) (k + 2) (Cext * Δ) (by omega) (mul_nonneg hCext_pos.le hΔ) hZed_cd hZed_bd
  let u₁ : ℝ × ℝ → ℝ := fun a => a.2 - w.2 + Ze₁ a - Ze₁ (a.1 - lam₁ * w.1, w.2)
  let u₂ : ℝ × ℝ → ℝ := fun a => a.2 - w.2 + Ze₂ a - Ze₂ (a.1 - lam₂ * w.1, w.2)
  let h₁ : ℝ × ℝ → ℝ := fun a => lam₁ * deriv (fun t => Ze₁ (t, w.2)) (a.1 - lam₁ * w.1)
  let h₂ : ℝ × ℝ → ℝ := fun a => lam₂ * deriv (fun t => Ze₂ (t, w.2)) (a.1 - lam₂ * w.1)
  have hu_deriv_bd : ∀ (lam : ℝ) (Ze : ℝ × ℝ → ℝ), ContDiff ℝ (k + 2) Ze →
      (∀ i ≤ k + 2, ∀ q, ‖iteratedFDeriv ℝ i Ze q‖ ≤ Cext * M_Z) →
      ContDiff ℝ k (fun a : ℝ × ℝ => a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2)) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ a : ℝ × ℝ,
        ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ => p.2 - w.2 + Ze p - Ze (p.1 - lam * w.1, w.2)) a‖ ≤ 1 + 2 * MZ :=
    fun lam Ze hZe_cd hZe_bd => by
      obtain ⟨hsl_cd, hsl_bd⟩ := mid_slice_props Ze (k + 2) (Cext * M_Z) (lam * w.1) w.2 (mul_nonneg hCext_pos.le hM_Z) hZe_cd hZe_bd
      have hcd_all : ContDiff ℝ k (fun a : ℝ × ℝ => a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2)) :=
        (((contDiff_snd.sub contDiff_const).add (hZe_cd.of_le (by exact_mod_cast (by omega : k ≤ k + 2)))).sub
          (hsl_cd.of_le (by exact_mod_cast (by omega : k ≤ k + 2))))
      refine ⟨hcd_all, fun i hi1 hik a => ?_⟩
      have hlin_cd : ContDiff ℝ (i : ℕ) (fun p : ℝ × ℝ => p.2 - w.2) := contDiff_snd.sub contDiff_const
      have hZe_i : ContDiff ℝ (i : ℕ) Ze := hZe_cd.of_le (by exact_mod_cast (by omega : i ≤ k + 2))
      have hsl_i : ContDiff ℝ (i : ℕ) (fun p : ℝ × ℝ => Ze (p.1 - lam * w.1, w.2)) :=
        hsl_cd.of_le (by exact_mod_cast (by omega : i ≤ k + 2))
      rw [iteratedFDeriv_sub_fun (hlin_cd.add hZe_i).contDiffAt hsl_i.contDiffAt,
        iteratedFDeriv_add_fun hlin_cd.contDiffAt hZe_i.contDiffAt]
      have h1 : ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ => p.2 - w.2) a‖ ≤ 1 := by
        have hsub_c : iteratedFDeriv ℝ i (fun p : ℝ × ℝ => p.2 - w.2) a =
            iteratedFDeriv ℝ i (fun p : ℝ × ℝ => p.2) a := by
          rw [iteratedFDeriv_sub_fun contDiff_snd.contDiffAt contDiff_const.contDiffAt,
            iteratedFDeriv_const_of_ne (by omega : i ≠ 0), Pi.zero_apply, sub_zero]
        rw [hsub_c]
        cases i with
        | zero => omega
        | succ i' =>
          cases i' with
          | zero =>
            rw [norm_iteratedFDeriv_one]
            have : fderiv ℝ (fun p : ℝ × ℝ => p.2) a = ContinuousLinearMap.snd ℝ ℝ ℝ :=
              (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fderiv
            rw [this]
            exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
              rw [one_mul]; exact norm_snd_le p
          | succ i'' =>
            have h0 : iteratedFDeriv ℝ (i'' + 2) (⇑(ContinuousLinearMap.snd ℝ ℝ ℝ)) a = 0 := by
              rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
              have hf : fderiv ℝ (⇑(ContinuousLinearMap.snd ℝ ℝ ℝ)) = fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ :=
                funext fun _ => ContinuousLinearMap.fderiv _
              rw [hf, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i''), Pi.zero_apply, map_zero]
            change ‖iteratedFDeriv ℝ (i'' + 2) (⇑(ContinuousLinearMap.snd ℝ ℝ ℝ)) a‖ ≤ 1
            rw [h0, norm_zero]; exact zero_le_one
      have h2 : ‖iteratedFDeriv ℝ i Ze a‖ ≤ MZ := (hZe_bd i (by omega) a).trans (by rw [hMZ_def]; linarith)
      have h3 : ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ => Ze (p.1 - lam * w.1, w.2)) a‖ ≤ MZ :=
        (hsl_bd i (by omega) a).trans (by rw [hMZ_def]; linarith)
      calc ‖iteratedFDeriv ℝ i (fun p => p.2 - w.2) a + iteratedFDeriv ℝ i Ze a -
              iteratedFDeriv ℝ i (fun p => Ze (p.1 - lam * w.1, w.2)) a‖
          ≤ ‖iteratedFDeriv ℝ i (fun p => p.2 - w.2) a + iteratedFDeriv ℝ i Ze a‖ +
            ‖iteratedFDeriv ℝ i (fun p => Ze (p.1 - lam * w.1, w.2)) a‖ := norm_sub_le _ _
        _ ≤ ‖iteratedFDeriv ℝ i (fun p => p.2 - w.2) a‖ + ‖iteratedFDeriv ℝ i Ze a‖ +
            ‖iteratedFDeriv ℝ i (fun p => Ze (p.1 - lam * w.1, w.2)) a‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ 1 + 2 * MZ := by linarith
  obtain ⟨hu1_cd, hu1_bd⟩ := hu_deriv_bd lam₁ Ze₁ hZe₁_cd hZe₁_bd
  obtain ⟨hu2_cd, hu2_bd⟩ := hu_deriv_bd lam₂ Ze₂ hZe₂_cd hZe₂_bd
  have hudiff_bd : ∀ i ≤ k, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun x => u₁ x - u₂ x) a‖ ≤ C_u * Δ := fun i hi a => by
    have hdecomp : (fun x : ℝ × ℝ => u₁ x - u₂ x) =
        fun x => ((Ze₁ x - Ze₂ x) - (Ze₁ (x.1 - lam₁ * w.1, w.2) - Ze₂ (x.1 - lam₁ * w.1, w.2))) -
          (Ze₂ (x.1 - lam₁ * w.1, w.2) - Ze₂ (x.1 - lam₂ * w.1, w.2)) := by
      ext x; dsimp only [u₁, u₂]; ring
    rw [hdecomp]
    obtain ⟨hsd_cd, hsd_bd⟩ := mid_slice_props (fun q => Ze₁ q - Ze₂ q) (k + 2) (Cext * Δ) (lam₁ * w.1) w.2
      (mul_nonneg hCext_pos.le hΔ) hZed_cd hZed_bd
    obtain ⟨hsh_cd, hsh_bd⟩ := mid_shift_diff_props Ze₂ (k + 2) (Cext * M_Z) (lam₁ * w.1) (lam₂ * w.1) w.2
      (by omega) (mul_nonneg hCext_pos.le hM_Z) hZe₂_cd hZe₂_bd
    have h1_cd : ContDiff ℝ (i : ℕ) (fun q => Ze₁ q - Ze₂ q) :=
      hZed_cd.of_le (by exact_mod_cast (by omega : i ≤ k + 2))
    have h2_cd : ContDiff ℝ (i : ℕ) (fun x : ℝ × ℝ => Ze₁ (x.1 - lam₁ * w.1, w.2) - Ze₂ (x.1 - lam₁ * w.1, w.2)) :=
      hsd_cd.of_le (by exact_mod_cast (by omega : i ≤ k + 2))
    have h3_cd : ContDiff ℝ (i : ℕ) (fun x : ℝ × ℝ => Ze₂ (x.1 - lam₁ * w.1, w.2) - Ze₂ (x.1 - lam₂ * w.1, w.2)) :=
      hsh_cd.of_le (by exact_mod_cast (by omega : i ≤ k + 2 - 1))
    rw [iteratedFDeriv_sub_fun (h1_cd.sub h2_cd).contDiffAt h3_cd.contDiffAt,
      iteratedFDeriv_sub_fun h1_cd.contDiffAt h2_cd.contDiffAt]
    have hb1 : ‖iteratedFDeriv ℝ i (fun q => Ze₁ q - Ze₂ q) a‖ ≤ Cext * Δ := hZed_bd i (by omega) a
    have hb2 : ‖iteratedFDeriv ℝ i (fun x => Ze₁ (x.1 - lam₁ * w.1, w.2) - Ze₂ (x.1 - lam₁ * w.1, w.2)) a‖ ≤ Cext * Δ :=
      hsd_bd i (by omega) a
    have hb3 : ‖iteratedFDeriv ℝ i (fun x => Ze₂ (x.1 - lam₁ * w.1, w.2) - Ze₂ (x.1 - lam₂ * w.1, w.2)) a‖ ≤ d₂ * MZ * Δ := by
      have h := hsh_bd i (by omega) a
      have hlamw : |lam₁ * w.1 - lam₂ * w.1| ≤ d₂ * Δ := by
        rw [← sub_mul, abs_mul, mul_comm d₂ Δ]
        exact mul_le_mul hlam_diff hw1 (abs_nonneg _) hΔ
      calc ‖iteratedFDeriv ℝ i (fun x => Ze₂ (x.1 - lam₁ * w.1, w.2) - Ze₂ (x.1 - lam₂ * w.1, w.2)) a‖
          ≤ |lam₁ * w.1 - lam₂ * w.1| * (Cext * M_Z) := h
        _ ≤ (d₂ * Δ) * MZ := mul_le_mul hlamw (by rw [hMZ_def]; linarith) (mul_nonneg hCext_pos.le hM_Z) (by positivity)
        _ = d₂ * MZ * Δ := by ring
    calc ‖iteratedFDeriv ℝ i (fun q => Ze₁ q - Ze₂ q) a -
            iteratedFDeriv ℝ i (fun x => Ze₁ (x.1 - lam₁ * w.1, w.2) - Ze₂ (x.1 - lam₁ * w.1, w.2)) a -
            iteratedFDeriv ℝ i (fun x => Ze₂ (x.1 - lam₁ * w.1, w.2) - Ze₂ (x.1 - lam₂ * w.1, w.2)) a‖
        ≤ ‖iteratedFDeriv ℝ i (fun q => Ze₁ q - Ze₂ q) a -
            iteratedFDeriv ℝ i (fun x => Ze₁ (x.1 - lam₁ * w.1, w.2) - Ze₂ (x.1 - lam₁ * w.1, w.2)) a‖ +
          ‖iteratedFDeriv ℝ i (fun x => Ze₂ (x.1 - lam₁ * w.1, w.2) - Ze₂ (x.1 - lam₂ * w.1, w.2)) a‖ := norm_sub_le _ _
      _ ≤ ‖iteratedFDeriv ℝ i (fun q => Ze₁ q - Ze₂ q) a‖ +
          ‖iteratedFDeriv ℝ i (fun x => Ze₁ (x.1 - lam₁ * w.1, w.2) - Ze₂ (x.1 - lam₁ * w.1, w.2)) a‖ +
          ‖iteratedFDeriv ℝ i (fun x => Ze₂ (x.1 - lam₁ * w.1, w.2) - Ze₂ (x.1 - lam₂ * w.1, w.2)) a‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ C_u * Δ := by rw [hCu_def]; linarith
  let g_w : ℝ → ℝ := fun u => G (w.1, u)
  have hgw_cd : ContDiff ℝ ∞ g_w := hG_cd.comp (contDiff_const.prodMk contDiff_id)
  have hgw_bd : ∀ j ≤ k + 1, ∀ u : ℝ, ‖iteratedFDeriv ℝ j g_w u‖ ≤ MG := fun j hj u => by
    let inrL : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inr ℝ ℝ ℝ
    have hinr_n : ‖inrL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => by
      rw [one_mul]; change ‖((0 : ℝ), t)‖ ≤ ‖t‖; simp [Prod.norm_def]
    have hsh_G : ContDiff ℝ ∞ (fun q : ℝ × ℝ => G (q + (w.1, 0))) :=
      hG_cd.comp (contDiff_id.add contDiff_const)
    have hfn : g_w = (fun q : ℝ × ℝ => G (q + (w.1, 0))) ∘ inrL := by
      ext t; simp [g_w, inrL, Prod.mk_add_mk]
    rw [hfn, inrL.iteratedFDeriv_comp_right hsh_G u (i := j) (by simp)]
    have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ j (fun q : ℝ × ℝ => G (q + (w.1, 0))) (inrL u)) (fun _ : Fin j => inrL)
    have hprod : ∏ _ : Fin j, ‖inrL‖ ≤ 1 := by
      calc ∏ _ : Fin j, ‖inrL‖ = ‖inrL‖ ^ j := by simp
        _ ≤ 1 ^ j := pow_le_pow_left₀ (norm_nonneg _) hinr_n j
        _ = 1 := one_pow j
    calc ‖(iteratedFDeriv ℝ j (fun q : ℝ × ℝ => G (q + (w.1, 0))) (inrL u)).compContinuousLinearMap (fun _ => inrL)‖
        ≤ ‖iteratedFDeriv ℝ j (fun q : ℝ × ℝ => G (q + (w.1, 0))) (inrL u)‖ * 1 :=
          h1.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
      _ = ‖iteratedFDeriv ℝ j G (inrL u + (w.1, 0))‖ := by rw [mul_one, iteratedFDeriv_comp_add_right]
      _ ≤ MG := hG_bd j hj _
  have hGdiff_bd : ∀ i ≤ k, ∀ a : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i (fun x => G (w.1, u₁ x) - G (w.1, u₂ x)) a‖ ≤ C_1 * Δ := fun i hi a => by
    have h := mid_hadamard_comp_diff_bd hMG_pos.le hBu1 hCu_pos.le hΔ hgw_cd hgw_bd hu1_cd hu2_cd
      (fun l hl1 hlk x => (hu1_bd l hl1 hlk x).trans (by rw [hBu_def]; linarith))
      (fun l hl1 hlk x => (hu2_bd l hl1 hlk x).trans (by rw [hBu_def]; linarith))
      hudiff_bd i hi a
    exact h.trans (le_of_eq (by rw [hC1_def, hCG_def]))
  have hGu2_bd : ∀ i ≤ k, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun x => G (w.1, u₂ x)) a‖ ≤ C_G := fun i hi a => by
    have hle := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := i) (N := (k : ℕ))
      (hgw_cd.of_le (by simp)) hu2_cd (by exact_mod_cast hi) a
      (fun l hl => hgw_bd l (by omega) (u₂ a))
      (fun l hl1 hli => ((hu2_bd l hl1 (hli.trans hi) a).trans (by rw [hBu_def]; linarith)).trans
        (le_self_pow₀ hBu1 (by omega)))
    have hfac : (i.factorial : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hi
    have hpow : B_u ^ i ≤ B_u ^ k := pow_le_pow_right₀ hBu1 hi
    rw [hCG_def]
    calc ‖iteratedFDeriv ℝ i (fun x => G (w.1, u₂ x)) a‖
        ≤ (i.factorial : ℝ) * MG * B_u ^ i := hle
      _ ≤ (k.factorial : ℝ) * MG * B_u ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_right hfac hMG_pos.le) hpow (by positivity) (by positivity)
  obtain ⟨hh1_sl_cd, hh1_sl_bd⟩ := mid_slice_props (fun q => deriv (fun t => Ze₁ (t, q.2)) q.1) (k + 2 - 1)
    (Cext * M_Z) (lam₁ * w.1) w.2 (mul_nonneg hCext_pos.le hM_Z) hZe1x_cd hZe1x_bd
  have hh1_cd : ContDiff ℝ k h₁ :=
    contDiff_const.mul (hh1_sl_cd.of_le (by exact_mod_cast (by omega : k ≤ k + 2 - 1)))
  have hh1_bd : ∀ i ≤ k, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i h₁ a‖ ≤ C_h1 := fun i hi a => by
    have hfn : h₁ = lam₁ • (fun x => deriv (fun t => Ze₁ (t, w.2)) (x.1 - lam₁ * w.1)) := rfl
    rw [hfn, iteratedFDeriv_const_smul_apply (hh1_sl_cd.of_le (by exact_mod_cast (by omega : i ≤ k + 2 - 1))).contDiffAt,
      norm_smul, Real.norm_eq_abs, abs_of_pos hlam₁]
    calc lam₁ * ‖iteratedFDeriv ℝ i (fun x => deriv (fun t => Ze₁ (t, w.2)) (x.1 - lam₁ * w.1)) a‖
        ≤ lam_hi * (Cext * M_Z) := mul_le_mul hlam₁_hi (hh1_sl_bd i (by omega) a) (norm_nonneg _) hlam_hi_pos.le
      _ ≤ C_h1 := by rw [hCh1_def, hMZ_def]; nlinarith
  have hhdiff_bd : ∀ i ≤ k, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun x => h₁ x - h₂ x) a‖ ≤ C_dh * Δ := fun i hi a => by
    have hdx_sub : ∀ q : ℝ × ℝ, deriv (fun t => Ze₁ (t, q.2)) q.1 - deriv (fun t => Ze₂ (t, q.2)) q.1 =
        deriv (fun t => Ze₁ (t, q.2) - Ze₂ (t, q.2)) q.1 := fun q => by
      have h1 : DifferentiableAt ℝ (fun t => Ze₁ (t, q.2)) q.1 :=
        (hZe₁_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) q.1
      have h2 : DifferentiableAt ℝ (fun t => Ze₂ (t, q.2)) q.1 :=
        (hZe₂_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) q.1
      exact (deriv_sub h1 h2).symm
    have hdecomp : (fun x : ℝ × ℝ => h₁ x - h₂ x) =
        fun x => (lam₁ - lam₂) • (deriv (fun t => Ze₁ (t, w.2)) (x.1 - lam₁ * w.1)) +
          lam₂ • ((deriv (fun t => Ze₁ (t, w.2) - Ze₂ (t, w.2)) (x.1 - lam₁ * w.1)) +
            (deriv (fun t => Ze₂ (t, w.2)) (x.1 - lam₁ * w.1) - deriv (fun t => Ze₂ (t, w.2)) (x.1 - lam₂ * w.1))) := by
      ext x; simp only [smul_eq_mul, ← hdx_sub (x.1 - lam₁ * w.1, w.2)]; dsimp only [h₁, h₂]; ring
    obtain ⟨hdx_sl_cd, hdx_sl_bd⟩ := mid_slice_props (fun q => deriv (fun t => Ze₁ (t, q.2) - Ze₂ (t, q.2)) q.1)
      (k + 2 - 1) (Cext * Δ) (lam₁ * w.1) w.2 (mul_nonneg hCext_pos.le hΔ) hZedx_cd hZedx_bd
    obtain ⟨hdx_sh_cd, hdx_sh_bd⟩ := mid_shift_diff_props (fun q => deriv (fun t => Ze₂ (t, q.2)) q.1)
      (k + 2 - 1) (Cext * M_Z) (lam₁ * w.1) (lam₂ * w.1) w.2 (by omega) (mul_nonneg hCext_pos.le hM_Z) hZe2x_cd hZe2x_bd
    have ht1_cd : ContDiff ℝ (i : ℕ) (fun x : ℝ × ℝ => deriv (fun t => Ze₁ (t, w.2)) (x.1 - lam₁ * w.1)) :=
      hh1_sl_cd.of_le (by exact_mod_cast (by omega : i ≤ k + 2 - 1))
    have ht2_cd : ContDiff ℝ (i : ℕ) (fun x : ℝ × ℝ => deriv (fun t => Ze₁ (t, w.2) - Ze₂ (t, w.2)) (x.1 - lam₁ * w.1)) :=
      hdx_sl_cd.of_le (by exact_mod_cast (by omega : i ≤ k + 2 - 1))
    have ht3_cd : ContDiff ℝ (i : ℕ) (fun x : ℝ × ℝ => deriv (fun t => Ze₂ (t, w.2)) (x.1 - lam₁ * w.1) -
        deriv (fun t => Ze₂ (t, w.2)) (x.1 - lam₂ * w.1)) :=
      hdx_sh_cd.of_le (by exact_mod_cast (by omega : i ≤ k + 2 - 1 - 1))
    rw [hdecomp, iteratedFDeriv_add_fun (ht1_cd.const_smul (lam₁ - lam₂)).contDiffAt
        ((ht2_cd.add ht3_cd).const_smul lam₂).contDiffAt,
      iteratedFDeriv_const_smul_fun ht1_cd.contDiffAt,
      iteratedFDeriv_const_smul_fun (ht2_cd.add ht3_cd).contDiffAt,
      iteratedFDeriv_add_fun ht2_cd.contDiffAt ht3_cd.contDiffAt]
    have hb1 : ‖(lam₁ - lam₂) • iteratedFDeriv ℝ i (fun x => deriv (fun t => Ze₁ (t, w.2)) (x.1 - lam₁ * w.1)) a‖ ≤ MZ * Δ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |lam₁ - lam₂| * ‖iteratedFDeriv ℝ i (fun x => deriv (fun t => Ze₁ (t, w.2)) (x.1 - lam₁ * w.1)) a‖
          ≤ Δ * (Cext * M_Z) := mul_le_mul hlam_diff (hh1_sl_bd i (by omega) a) (norm_nonneg _) hΔ
        _ ≤ MZ * Δ := by rw [hMZ_def]; nlinarith
    have hb2 : ‖iteratedFDeriv ℝ i (fun x => deriv (fun t => Ze₁ (t, w.2) - Ze₂ (t, w.2)) (x.1 - lam₁ * w.1)) a‖ ≤ Cext * Δ :=
      hdx_sl_bd i (by omega) a
    have hb3 : ‖iteratedFDeriv ℝ i (fun x => deriv (fun t => Ze₂ (t, w.2)) (x.1 - lam₁ * w.1) -
        deriv (fun t => Ze₂ (t, w.2)) (x.1 - lam₂ * w.1)) a‖ ≤ d₂ * MZ * Δ := by
      have hlamw : |lam₁ * w.1 - lam₂ * w.1| ≤ d₂ * Δ := by
        rw [← sub_mul, abs_mul, mul_comm d₂ Δ]
        exact mul_le_mul hlam_diff hw1 (abs_nonneg _) hΔ
      calc ‖iteratedFDeriv ℝ i (fun x => deriv (fun t => Ze₂ (t, w.2)) (x.1 - lam₁ * w.1) -
              deriv (fun t => Ze₂ (t, w.2)) (x.1 - lam₂ * w.1)) a‖
          ≤ |lam₁ * w.1 - lam₂ * w.1| * (Cext * M_Z) := hdx_sh_bd i (by omega) a
        _ ≤ (d₂ * Δ) * MZ := mul_le_mul hlamw (by rw [hMZ_def]; linarith) (mul_nonneg hCext_pos.le hM_Z) (by positivity)
        _ = d₂ * MZ * Δ := by ring
    have hb23 : ‖lam₂ • (iteratedFDeriv ℝ i (fun x => deriv (fun t => Ze₁ (t, w.2) - Ze₂ (t, w.2)) (x.1 - lam₁ * w.1)) a +
        iteratedFDeriv ℝ i (fun x => deriv (fun t => Ze₂ (t, w.2)) (x.1 - lam₁ * w.1) -
          deriv (fun t => Ze₂ (t, w.2)) (x.1 - lam₂ * w.1)) a)‖ ≤ lam_hi * (Cext + d₂ * MZ) * Δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam₂]
      calc lam₂ * ‖iteratedFDeriv ℝ i (fun x => deriv (fun t => Ze₁ (t, w.2) - Ze₂ (t, w.2)) (x.1 - lam₁ * w.1)) a +
              iteratedFDeriv ℝ i (fun x => deriv (fun t => Ze₂ (t, w.2)) (x.1 - lam₁ * w.1) -
                deriv (fun t => Ze₂ (t, w.2)) (x.1 - lam₂ * w.1)) a‖
          ≤ lam_hi * (Cext * Δ + d₂ * MZ * Δ) :=
            mul_le_mul hlam₂_hi ((norm_add_le _ _).trans (add_le_add hb2 hb3)) (norm_nonneg _) hlam_hi_pos.le
        _ = lam_hi * (Cext + d₂ * MZ) * Δ := by ring
    calc ‖(lam₁ - lam₂) • _ + lam₂ • _‖ ≤ _ + _ := norm_add_le _ _
      _ ≤ MZ * Δ + lam_hi * (Cext + d₂ * MZ) * Δ := add_le_add hb1 hb23
      _ = C_dh * Δ := by rw [hCdh_def]; ring
  refine ⟨fun i hi a => ?_, fun i hi a => ?_⟩
  · have hfn : (fun x : ℝ × ℝ => (G (w.1, u₁ x) - G (w.1, u₂ x)) * p w.2) =
        (p w.2) • (fun x => G (w.1, u₁ x) - G (w.1, u₂ x)) := by
      ext x; simp [mul_comm]
    have hcd_diff : ContDiff ℝ k (fun x => G (w.1, u₁ x) - G (w.1, u₂ x)) :=
      ((hgw_cd.of_le (by simp)).comp hu1_cd).sub ((hgw_cd.of_le (by simp)).comp hu2_cd)
    change ‖iteratedFDeriv ℝ i (fun x : ℝ × ℝ => (G (w.1, u₁ x) - G (w.1, u₂ x)) * p w.2) a‖ ≤ Mp * C_1 * Δ
    rw [hfn, iteratedFDeriv_const_smul_apply (hcd_diff.of_le (by exact_mod_cast hi)).contDiffAt,
      norm_smul, Real.norm_eq_abs]
    calc |p w.2| * ‖iteratedFDeriv ℝ i (fun x => G (w.1, u₁ x) - G (w.1, u₂ x)) a‖
        ≤ Mp * (C_1 * Δ) := mul_le_mul hpw (hGdiff_bd i hi a) (norm_nonneg _) hMp_pos.le
      _ = Mp * C_1 * Δ := by ring
  · have hfn : (fun x : ℝ × ℝ => (G (w.1, u₁ x) * h₁ x - G (w.1, u₂ x) * h₂ x) * p w.2) =
        (p w.2) • (fun x => (G (w.1, u₁ x) - G (w.1, u₂ x)) * h₁ x + G (w.1, u₂ x) * (h₁ x - h₂ x)) := by
      ext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hcd_Gd : ContDiff ℝ k (fun x => G (w.1, u₁ x) - G (w.1, u₂ x)) :=
      ((hgw_cd.of_le (by simp)).comp hu1_cd).sub ((hgw_cd.of_le (by simp)).comp hu2_cd)
    have hcd_Gu2 : ContDiff ℝ k (fun x => G (w.1, u₂ x)) := (hgw_cd.of_le (by simp)).comp hu2_cd
    have hcd_h2 : ContDiff ℝ k h₂ := by
      obtain ⟨hh2_sl_cd, _⟩ := mid_slice_props (fun q => deriv (fun t => Ze₂ (t, q.2)) q.1) (k + 2 - 1)
        (Cext * M_Z) (lam₂ * w.1) w.2 (mul_nonneg hCext_pos.le hM_Z) hZe2x_cd hZe2x_bd
      exact contDiff_const.mul (hh2_sl_cd.of_le (by exact_mod_cast (by omega : k ≤ k + 2 - 1)))
    have hcd_hd : ContDiff ℝ k (fun x => h₁ x - h₂ x) := hh1_cd.sub hcd_h2
    change ‖iteratedFDeriv ℝ i (fun x : ℝ × ℝ => (G (w.1, u₁ x) * h₁ x - G (w.1, u₂ x) * h₂ x) * p w.2) a‖ ≤ Mp * C_2 * Δ
    rw [hfn, iteratedFDeriv_const_smul_apply (((hcd_Gd.mul hh1_cd).add (hcd_Gu2.mul hcd_hd)).of_le (by exact_mod_cast hi)).contDiffAt,
      iteratedFDeriv_add_fun ((hcd_Gd.mul hh1_cd).of_le (by exact_mod_cast hi)).contDiffAt
        ((hcd_Gu2.mul hcd_hd).of_le (by exact_mod_cast hi)).contDiffAt,
      norm_smul, Real.norm_eq_abs]
    have ht1 := norm_iteratedFDeriv_mul_const_le (mul_nonneg hC1_pos.le hΔ) hCh1_pos.le hcd_Gd hh1_cd hGdiff_bd hh1_bd hi a
    have ht2 := norm_iteratedFDeriv_mul_const_le hCG_pos.le (mul_nonneg hCdh_pos.le hΔ) hcd_Gu2 hcd_hd hGu2_bd hhdiff_bd hi a
    have hsum : ‖iteratedFDeriv ℝ i (fun x => (G (w.1, u₁ x) - G (w.1, u₂ x)) * h₁ x) a +
        iteratedFDeriv ℝ i (fun x => G (w.1, u₂ x) * (h₁ x - h₂ x)) a‖ ≤ C_2 * Δ :=
      (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans (by rw [hC2_def]; linarith))
    calc |p w.2| * _ ≤ Mp * (C_2 * Δ) := mul_le_mul hpw hsum (norm_nonneg _) hMp_pos.le
      _ = Mp * C_2 * Δ := by ring

private lemma mid_vel_diff_rep (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {d₁ d₂ lam₁ lam₂ lam_hi M_Z Cext MG Mp N : ℝ} {k : ℕ}
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂) (hN : 0 < N)
    (hlam₁ : 0 < lam₁) (hlam₁_hi : lam₁ ≤ lam_hi) (hlam₂ : 0 < lam₂) (hlam₂_hi : lam₂ ≤ lam_hi)
    (hM_Z : 0 ≤ M_Z) (hCext_pos : 0 < Cext) (hMG1 : 1 ≤ MG) (hMp_pos : 0 < Mp)
    {Z₁ Z₂ Ze₁ Ze₂ : ℝ × ℝ → ℝ}
    (hZ₁_per : PerX N Z₁) (hZ₂_per : PerX N Z₂)
    (hZ₁_ok : GraphOK P Z₁) (hZ₂_ok : GraphOK P Z₂)
    (hZ₁_cm : CmLe P (k + 2) Z₁ M_Z) (hZ₂_cm : CmLe P (k + 2) Z₂ M_Z)
    (hZe₁_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Ze₁ q = Z₁ q)
    (hZe₂_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Ze₂ q = Z₂ q)
    (hZe₁_props : ContDiff ℝ (k + 2 : ℕ) Ze₁ ∧ ∀ i ≤ k + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze₁ q‖ ≤ Cext * M_Z)
    (hZe₂_props : ContDiff ℝ (k + 2 : ℕ) Ze₂ ∧ ∀ i ≤ k + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze₂ q‖ ≤ Cext * M_Z)
    (hG_cd : ContDiff ℝ ∞ (Gmid ϱ d₁ d₂))
    (hG_bd : ∀ i ≤ k + 1, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ i (Gmid ϱ d₁ d₂) z‖ ≤ MG)
    (hp_cd : ContDiff ℝ ∞ P.p) (hp_bd : ∀ y ∈ P.E, |P.p y| ≤ Mp)
    {a : ℝ × ℝ} (haE : a.2 ∈ P.E) :
    (graphVel ϱ (some d₂) P lam₁ Z₁ a - graphVel ϱ (some d₁) P lam₁ Z₁ a) -
    (graphVel ϱ (some d₂) P lam₂ Z₂ a - graphVel ϱ (some d₁) P lam₂ Z₂ a) =
    (∫ w in Icc (-d₂) d₂ ×ˢ P.E,
      (Gmid ϱ d₁ d₂ (w.1, a.2 - w.2 + Ze₁ a - Ze₁ (a.1 - lam₁ * w.1, w.2)) -
       Gmid ϱ d₁ d₂ (w.1, a.2 - w.2 + Ze₂ a - Ze₂ (a.1 - lam₂ * w.1, w.2))) * P.p w.2,
     ∫ w in Icc (-d₂) d₂ ×ˢ P.E,
      (Gmid ϱ d₁ d₂ (w.1, a.2 - w.2 + Ze₁ a - Ze₁ (a.1 - lam₁ * w.1, w.2)) *
        (lam₁ * deriv (fun x => Ze₁ (x, w.2)) (a.1 - lam₁ * w.1)) -
       Gmid ϱ d₁ d₂ (w.1, a.2 - w.2 + Ze₂ a - Ze₂ (a.1 - lam₂ * w.1, w.2)) *
        (lam₂ * deriv (fun x => Ze₂ (x, w.2)) (a.1 - lam₂ * w.1))) * P.p w.2) := by
  have hd₂ : 0 < d₂ := lt_of_lt_of_le hd₁ hd₁₂
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc
  let Sdom : Set (ℝ × ℝ) := Icc (-d₂) d₂ ×ˢ P.E
  have hSdom_meas : MeasurableSet Sdom := measurableSet_Icc.prod hE_meas
  have hSdom_fin : volume Sdom < ⊤ := by
    refine lt_of_le_of_lt (measure_mono (Set.prod_mono Subset.rfl (show P.E ⊆ Icc (-P.hi) P.hi from fun y hy => by
      rw [hE_eq] at hy; rcases hy with h | h <;> exact ⟨by linarith [h.1, hP.lo_pos, hP.lo_lt_hi], by linarith [h.2, hP.lo_pos, hP.lo_lt_hi]⟩))) ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  have hZ₁_cm1 : CmLe P 1 Z₁ M_Z := ⟨hZ₁_cm.1.of_le (by exact_mod_cast (by omega : 1 ≤ k + 2)),
    fun i hi => hZ₁_cm.2 i (by omega)⟩
  have hZ₂_cm1 : CmLe P 1 Z₂ M_Z := ⟨hZ₂_cm.1.of_le (by exact_mod_cast (by omega : 1 ≤ k + 2)),
    fun i hi => hZ₂_cm.2 i (by omega)⟩
  have hV12 := Vgraph_cut_of_cmLe1 ϱ hP hN hd₂ hlam₁ hZ₁_per hZ₁_cm1 hZ₁_ok a
  have hV11 := Vgraph_cut_of_cmLe1 ϱ hP hN hd₁ hlam₁ hZ₁_per hZ₁_cm1 hZ₁_ok a
  have hV22 := Vgraph_cut_of_cmLe1 ϱ hP hN hd₂ hlam₂ hZ₂_per hZ₂_cm1 hZ₂_ok a
  have hV21 := Vgraph_cut_of_cmLe1 ϱ hP hN hd₁ hlam₂ hZ₂_per hZ₂_cm1 hZ₂_ok a
  have hTmid : ∀ (lam : ℝ) (Z Ze q : ℝ × ℝ → ℝ), 0 < lam →
      GraphOK P Z → ContDiff ℝ (k + 2) Ze →
      (∀ p : ℝ × ℝ, p.2 ∈ P.E → Ze p = Z p) →
      ContinuousOn q ((univ : Set ℝ) ×ˢ P.E) → (∃ Mq ≥ (0 : ℝ), ∀ p, p.2 ∈ P.E → |q p| ≤ Mq) →
      Tcut ϱ d₂ lam P Z q a - Tcut ϱ d₁ lam P Z q a =
        ∫ w in Sdom, Gmid ϱ d₁ d₂ (w.1, a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2)) *
          q (a.1 - lam * w.1, w.2) := fun lam Z Ze q hlam hZ_ok hZe_cd hZe_eq' hq_cont hq_bd =>
    mid_Tcut_rep ϱ hP hd₁ hd₁₂ hlam hZ_ok hZe_cd.continuous hZe_eq' hq_cont hq_bd haE
  have hp_cont : ContinuousOn (fun p : ℝ × ℝ => P.p p.2) ((univ : Set ℝ) ×ˢ P.E) :=
    (hp_cd.continuous.comp continuous_snd).continuousOn
  have hZ1x_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      deriv (fun x => Z₁ (x, p.2)) p.1 = deriv (fun x => Ze₁ (x, p.2)) p.1 := fun p hp => by
    have hfn : (fun x => Z₁ (x, p.2)) = (fun x => Ze₁ (x, p.2)) :=
      funext fun x => (hZe₁_eq (x, p.2) hp).symm
    rw [hfn]
  have hZ2x_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      deriv (fun x => Z₂ (x, p.2)) p.1 = deriv (fun x => Ze₂ (x, p.2)) p.1 := fun p hp => by
    have hfn : (fun x => Z₂ (x, p.2)) = (fun x => Ze₂ (x, p.2)) :=
      funext fun x => (hZe₂_eq (x, p.2) hp).symm
    rw [hfn]
  obtain ⟨hZe1x_cd, hZe1x_bd⟩ := mid_dx_props Ze₁ (k + 2) (Cext * M_Z) (by omega) (mul_nonneg hCext_pos.le hM_Z)
    hZe₁_props.1 hZe₁_props.2
  obtain ⟨hZe2x_cd, hZe2x_bd⟩ := mid_dx_props Ze₂ (k + 2) (Cext * M_Z) (by omega) (mul_nonneg hCext_pos.le hM_Z)
    hZe₂_props.1 hZe₂_props.2
  have hT11 := hTmid lam₁ Z₁ Ze₁ (fun p => P.p p.2) hlam₁ hZ₁_ok hZe₁_props.1 hZe₁_eq hp_cont
    ⟨Mp, hMp_pos.le, fun p hp => hp_bd p.2 hp⟩
  have hT21 := hTmid lam₂ Z₂ Ze₂ (fun p => P.p p.2) hlam₂ hZ₂_ok hZe₂_props.1 hZe₂_eq hp_cont
    ⟨Mp, hMp_pos.le, fun p hp => hp_bd p.2 hp⟩
  have hq1_cont : ContinuousOn (fun p : ℝ × ℝ => P.p p.2 * deriv (fun x => Z₁ (x, p.2)) p.1) ((univ : Set ℝ) ×ˢ P.E) :=
    ((hp_cd.continuous.comp continuous_snd).mul hZe1x_cd.continuous).continuousOn.congr fun p hp => by
      rw [hZ1x_eq p hp.2]; rfl
  have hq2_cont : ContinuousOn (fun p : ℝ × ℝ => P.p p.2 * deriv (fun x => Z₂ (x, p.2)) p.1) ((univ : Set ℝ) ×ˢ P.E) :=
    ((hp_cd.continuous.comp continuous_snd).mul hZe2x_cd.continuous).continuousOn.congr fun p hp => by
      rw [hZ2x_eq p hp.2]; rfl
  have hT12 := hTmid lam₁ Z₁ Ze₁ (fun p => P.p p.2 * deriv (fun x => Z₁ (x, p.2)) p.1) hlam₁ hZ₁_ok
    hZe₁_props.1 hZe₁_eq hq1_cont ⟨Mp * (Cext * M_Z), by positivity, fun p hp => by
      rw [abs_mul, hZ1x_eq p hp]
      exact mul_le_mul (hp_bd p.2 hp) (by simpa [norm_iteratedFDeriv_zero] using hZe1x_bd 0 (Nat.zero_le _) p)
        (abs_nonneg _) hMp_pos.le⟩
  have hT22 := hTmid lam₂ Z₂ Ze₂ (fun p => P.p p.2 * deriv (fun x => Z₂ (x, p.2)) p.1) hlam₂ hZ₂_ok
    hZe₂_props.1 hZe₂_eq hq2_cont ⟨Mp * (Cext * M_Z), by positivity, fun p hp => by
      rw [abs_mul, hZ2x_eq p hp]
      exact mul_le_mul (hp_bd p.2 hp) (by simpa [norm_iteratedFDeriv_zero] using hZe2x_bd 0 (Nat.zero_le _) p)
        (abs_nonneg _) hMp_pos.le⟩
  have : IsFiniteMeasure (volume.restrict Sdom) := ⟨by simp [hSdom_fin]⟩
  have hint_S1 : ∀ (lam : ℝ) (Ze : ℝ × ℝ → ℝ), ContDiff ℝ (k + 2) Ze →
      IntegrableOn (fun w : ℝ × ℝ => Gmid ϱ d₁ d₂ (w.1, a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2)) * P.p w.2)
        Sdom volume := fun lam Ze hZe_cd => by
    have hcont : Continuous (fun w : ℝ × ℝ => Gmid ϱ d₁ d₂ (w.1, a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2)) * P.p w.2) :=
      (hG_cd.continuous.comp (continuous_fst.prodMk (((continuous_const.sub continuous_snd).add continuous_const).sub
        (hZe_cd.continuous.comp ((continuous_const.sub (continuous_const.mul continuous_fst)).prodMk continuous_snd))))).mul
        (hp_cd.continuous.comp continuous_snd)
    refine (integrable_const (MG * Mp)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSdom_meas] with w hw
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (by simpa [norm_iteratedFDeriv_zero] using hG_bd 0 (Nat.zero_le _) _) (hp_bd w.2 hw.2)
      (abs_nonneg _) (by positivity)
  rw [hV12, hV11, hV22, hV21]
  apply Prod.ext
  · change (Tcut ϱ d₂ lam₁ P Z₁ (fun q => P.p q.2) a - Tcut ϱ d₁ lam₁ P Z₁ (fun q => P.p q.2) a) -
      (Tcut ϱ d₂ lam₂ P Z₂ (fun q => P.p q.2) a - Tcut ϱ d₁ lam₂ P Z₂ (fun q => P.p q.2) a) = _
    rw [hT11, hT21, ← integral_sub (hint_S1 lam₁ Ze₁ hZe₁_props.1) (hint_S1 lam₂ Ze₂ hZe₂_props.1)]
    refine setIntegral_congr_fun hSdom_meas fun w _ => ?_
    ring
  · change (lam₁ * Tcut ϱ d₂ lam₁ P Z₁ (fun q => P.p q.2 * deriv (fun x => Z₁ (x, q.2)) q.1) a -
      lam₁ * Tcut ϱ d₁ lam₁ P Z₁ (fun q => P.p q.2 * deriv (fun x => Z₁ (x, q.2)) q.1) a) -
      (lam₂ * Tcut ϱ d₂ lam₂ P Z₂ (fun q => P.p q.2 * deriv (fun x => Z₂ (x, q.2)) q.1) a -
      lam₂ * Tcut ϱ d₁ lam₂ P Z₂ (fun q => P.p q.2 * deriv (fun x => Z₂ (x, q.2)) q.1) a) = _
    rw [← mul_sub, ← mul_sub, hT12, hT22, ← integral_const_mul, ← integral_const_mul]
    have hrew_2a : ∫ w in Sdom, lam₁ * (Gmid ϱ d₁ d₂ (w.1, a.2 - w.2 + Ze₁ a - Ze₁ (a.1 - lam₁ * w.1, w.2)) *
        (P.p w.2 * deriv (fun x => Z₁ (x, w.2)) (a.1 - lam₁ * w.1))) =
        ∫ w in Sdom, Gmid ϱ d₁ d₂ (w.1, a.2 - w.2 + Ze₁ a - Ze₁ (a.1 - lam₁ * w.1, w.2)) *
          (lam₁ * deriv (fun x => Ze₁ (x, w.2)) (a.1 - lam₁ * w.1)) * P.p w.2 :=
      setIntegral_congr_fun hSdom_meas fun w hw => by
        rw [hZ1x_eq (a.1 - lam₁ * w.1, w.2) hw.2]; ring
    have hrew_2b : ∫ w in Sdom, lam₂ * (Gmid ϱ d₁ d₂ (w.1, a.2 - w.2 + Ze₂ a - Ze₂ (a.1 - lam₂ * w.1, w.2)) *
        (P.p w.2 * deriv (fun x => Z₂ (x, w.2)) (a.1 - lam₂ * w.1))) =
        ∫ w in Sdom, Gmid ϱ d₁ d₂ (w.1, a.2 - w.2 + Ze₂ a - Ze₂ (a.1 - lam₂ * w.1, w.2)) *
          (lam₂ * deriv (fun x => Ze₂ (x, w.2)) (a.1 - lam₂ * w.1)) * P.p w.2 :=
      setIntegral_congr_fun hSdom_meas fun w hw => by
        rw [hZ2x_eq (a.1 - lam₂ * w.1, w.2) hw.2]; ring
    rw [hrew_2a, hrew_2b]
    have hint2 : ∀ (lam : ℝ) (Ze : ℝ × ℝ → ℝ), 0 < lam → lam ≤ lam_hi → ContDiff ℝ (k + 2 : ℕ) Ze →
        (∀ i ≤ k + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze q‖ ≤ Cext * M_Z) →
        IntegrableOn (fun w : ℝ × ℝ => Gmid ϱ d₁ d₂ (w.1, a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2)) *
          (lam * deriv (fun x => Ze (x, w.2)) (a.1 - lam * w.1)) * P.p w.2) Sdom volume := by
      intro lam Ze hlam hlam_hi' hZe_cd hZe_bd
      obtain ⟨hZex_cd, hZex_bd⟩ := mid_dx_props Ze (k + 2) (Cext * M_Z) (by omega) (mul_nonneg hCext_pos.le hM_Z)
        hZe_cd hZe_bd
      have hcont : Continuous (fun w : ℝ × ℝ => Gmid ϱ d₁ d₂ (w.1, a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2)) *
          (lam * deriv (fun x => Ze (x, w.2)) (a.1 - lam * w.1)) * P.p w.2) :=
        ((hG_cd.continuous.comp (continuous_fst.prodMk (((continuous_const.sub continuous_snd).add continuous_const).sub
          (hZe_cd.continuous.comp ((continuous_const.sub (continuous_const.mul continuous_fst)).prodMk continuous_snd))))).mul
          (continuous_const.mul (hZex_cd.continuous.comp ((continuous_const.sub (continuous_const.mul continuous_fst)).prodMk continuous_snd)))).mul
          (hp_cd.continuous.comp continuous_snd)
      refine (integrable_const (MG * (lam_hi * (Cext * M_Z)) * Mp)).mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hSdom_meas] with w hw
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have hg : |Gmid ϱ d₁ d₂ (w.1, a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2))| ≤ MG := by
        simpa [norm_iteratedFDeriv_zero] using hG_bd 0 (Nat.zero_le _) (w.1, a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2))
      have hh : |lam * deriv (fun x => Ze (x, w.2)) (a.1 - lam * w.1)| ≤ lam_hi * (Cext * M_Z) := by
        rw [abs_mul, abs_of_pos hlam]
        exact mul_le_mul hlam_hi'
          (by simpa [norm_iteratedFDeriv_zero] using hZex_bd 0 (Nat.zero_le _) (a.1 - lam * w.1, w.2))
          (abs_nonneg _) (by linarith)
      have hlam_hi_nn : 0 ≤ lam_hi := le_trans hlam.le hlam_hi'
      exact mul_le_mul (mul_le_mul hg hh (abs_nonneg _) (by positivity)) (hp_bd w.2 hw.2) (abs_nonneg _) (by positivity)
    rw [← integral_sub (hint2 lam₁ Ze₁ hlam₁ hlam₁_hi hZe₁_props.1 hZe₁_props.2)
      (hint2 lam₂ Ze₂ hlam₂ hlam₂_hi hZe₂_props.1 hZe₂_props.2)]
    refine setIntegral_congr_fun hSdom_meas fun w _ => ?_
    ring

theorem graphVel_mid_diff_CmLe (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {d₁ d₂ lam_lo lam_hi M_Z : ℝ} (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂)
    (hlam_lo : 0 < lam_lo) (hlam_hi : lam_lo ≤ lam_hi) (hM_Z : 0 ≤ M_Z) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N lam₁ lam₂ Δ : ℝ} {Z₁ Z₂ : ℝ × ℝ → ℝ},
      0 < N → lam_lo ≤ lam₁ → lam₁ ≤ lam_hi → lam_lo ≤ lam₂ → lam₂ ≤ lam_hi → 0 ≤ Δ →
      PerX N Z₁ → PerX N Z₂ → GraphOK P Z₁ → GraphOK P Z₂ →
      CmLe P (k + 2) Z₁ M_Z → CmLe P (k + 2) Z₂ M_Z →
      CmLe P (k + 2) (fun q => Z₁ q - Z₂ q) Δ → |lam₁ - lam₂| ≤ Δ →
      CmLe2 P k (fun q =>
        (graphVel ϱ (some d₂) P lam₁ Z₁ q - graphVel ϱ (some d₁) P lam₁ Z₁ q) -
        (graphVel ϱ (some d₂) P lam₂ Z₂ q - graphVel ϱ (some d₁) P lam₂ Z₂ q)) (C * Δ) := by
  have hd₂ : 0 < d₂ := lt_of_lt_of_le hd₁ hd₁₂
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  obtain ⟨hG_cd, MG, hMG1, hG_bd⟩ := Gmid_contDiff_and_bdd ϱ hd₁ hd₁₂ (k + 1)
  obtain ⟨Cext, hCext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi (k + 2)
  have hp_cd : ContDiff ℝ ∞ P.p := by
    have heq : P.p = fun y => -deriv P.b y := funext fun y => by rw [hP.b_deriv]; ring
    rw [heq]; exact (contDiff_infty_iff_deriv.1 hP.b_smooth).2.neg
  obtain ⟨Mp_raw, hMp_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-P.hi) P.hi) hp_cd.continuous.continuousOn
  obtain ⟨Mp, hMp_def⟩ : ∃ x : ℝ, x = max Mp_raw 1 := ⟨_, rfl⟩
  have hMp_pos : 0 < Mp := by rw [hMp_def]; exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hhi_pos : 0 < P.hi := lt_trans hP.lo_pos hP.lo_lt_hi
  have hlam_hi_pos : 0 < lam_hi := lt_of_lt_of_le hlam_lo hlam_hi
  have hp_bd : ∀ y ∈ P.E, |P.p y| ≤ Mp := fun y hy => by
    have hy' : y ∈ Icc (-P.hi) P.hi := by
      rw [hE_eq] at hy; rcases hy with h | h <;> exact ⟨by linarith [h.1, hP.lo_pos, hP.lo_lt_hi], by linarith [h.2, hP.lo_pos, hP.lo_lt_hi]⟩
    have h1 : |P.p y| ≤ Mp_raw := by simpa [Real.norm_eq_abs] using hMp_raw y hy'
    rw [hMp_def]; exact h1.trans (le_max_left _ _)
  let Sdom : Set (ℝ × ℝ) := Icc (-d₂) d₂ ×ˢ P.E
  have hE_meas : MeasurableSet P.E := by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc
  have hSdom_meas : MeasurableSet Sdom := measurableSet_Icc.prod hE_meas
  have hSdom_fin : volume Sdom < ⊤ := by
    refine lt_of_le_of_lt (measure_mono (Set.prod_mono Subset.rfl (show P.E ⊆ Icc (-P.hi) P.hi from fun y hy => by
      rw [hE_eq] at hy; rcases hy with h | h <;> exact ⟨by linarith [h.1, hP.lo_pos, hP.lo_lt_hi], by linarith [h.2, hP.lo_pos, hP.lo_lt_hi]⟩))) ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  have hvol_Sdom : (volume Sdom).toReal ≤ (2 * d₂) * (2 * P.hi) := by
    have hsub : Sdom ⊆ Icc (-d₂) d₂ ×ˢ Icc (-P.hi) P.hi := Set.prod_mono Subset.rfl (fun y hy => by
      rw [hE_eq] at hy; rcases hy with h | h <;> exact ⟨by linarith [h.1, hP.lo_pos, hP.lo_lt_hi], by linarith [h.2, hP.lo_pos, hP.lo_lt_hi]⟩)
    have h1 : volume Sdom ≤ volume (Icc (-d₂) d₂ ×ˢ Icc (-P.hi) P.hi) := measure_mono hsub
    have h2 : volume (Icc (-d₂) d₂ ×ˢ Icc (-P.hi) P.hi) = ENNReal.ofReal ((2 * d₂) * (2 * P.hi)) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by linarith)]
      congr 1; ring
    rw [h2] at h1
    exact (ENNReal.toReal_le_toReal hSdom_fin.ne ENNReal.ofReal_ne_top).2 h1 |>.trans
      (by rw [ENNReal.toReal_ofReal (by positivity)])
  obtain ⟨Vol, hVol_def⟩ : ∃ x : ℝ, x = (2 * d₂) * (2 * P.hi) + 1 := ⟨_, rfl⟩
  have hVol_pos : 0 < Vol := by rw [hVol_def]; positivity
  obtain ⟨C_1, C_2, hC1_pos, hC2_pos, hMidBd⟩ :=
    mid_integrand_bounds (p := P.p) k hd₂ hlam_hi_pos hMG1 hMp_pos hCext_pos hM_Z hG_cd hG_bd
  obtain ⟨C_tot, hCtot_def⟩ : ∃ x : ℝ, x = Mp * Vol * (C_1 + C_2) + 1 := ⟨_, rfl⟩
  refine ⟨C_tot, by rw [hCtot_def]; positivity, fun {N lam₁ lam₂ Δ} {Z₁ Z₂} hN hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hΔ
      hZ₁_per hZ₂_per hZ₁_ok hZ₂_ok hZ₁_cm hZ₂_cm hdiff_cm hlam_diff => ?_⟩
  have hlam₁ : 0 < lam₁ := lt_of_lt_of_le hlam_lo hlam₁_lo
  have hlam₂ : 0 < lam₂ := lt_of_lt_of_le hlam_lo hlam₂_lo
  -- Global smooth extensions `Ze₁, Ze₂` of `Z₁, Z₂` (opaque local variables so `isDefEq` never unfolds `stripExtOp`!):
  obtain ⟨Ze₁, hZe₁_def⟩ : ∃ f : ℝ × ℝ → ℝ, f = StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (k + 2) Z₁ := ⟨_, rfl⟩
  obtain ⟨Ze₂, hZe₂_def⟩ : ∃ f : ℝ × ℝ → ℝ, f = StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (k + 2) Z₂ := ⟨_, rfl⟩
  have hZe₁_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Ze₁ q = Z₁ q := fun q hq => by
    rw [hZe₁_def]; exact StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi (k + 2) Z₁ (by rwa [← hE_eq])
  have hZe₂_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Ze₂ q = Z₂ q := fun q hq => by
    rw [hZe₂_def]; exact StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi (k + 2) Z₂ (by rwa [← hE_eq])
  have hZe₁_props : ContDiff ℝ (k + 2 : ℕ) Ze₁ ∧ ∀ i ≤ k + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze₁ q‖ ≤ Cext * M_Z := by
    rw [hZe₁_def]
    exact hExt Z₁ M_Z hM_Z (by rw [← hE_eq]; exact hZ₁_cm.1) (fun i hi q hq => by
      rw [← hE_eq] at hq ⊢; exact hZ₁_cm.2 i hi q hq)
  have hZe₂_props : ContDiff ℝ (k + 2 : ℕ) Ze₂ ∧ ∀ i ≤ k + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze₂ q‖ ≤ Cext * M_Z := by
    rw [hZe₂_def]
    exact hExt Z₂ M_Z hM_Z (by rw [← hE_eq]; exact hZ₂_cm.1) (fun i hi q hq => by
      rw [← hE_eq] at hq ⊢; exact hZ₂_cm.2 i hi q hq)
  have hZe_diff_eq : (fun q => Ze₁ q - Ze₂ q) =
      StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (k + 2) (fun q => Z₁ q - Z₂ q) := by
    ext q
    have hsub : (fun p => Z₁ p - Z₂ p) = fun p => Z₁ p + (-1 : ℝ) * Z₂ p := funext fun _ => by ring
    rw [hsub, StripExt.stripExtOp_add, StripExt.stripExtOp_smul, ← hZe₁_def, ← hZe₂_def]; ring
  have hZe_diff_props : ContDiff ℝ (k + 2 : ℕ) (fun q => Ze₁ q - Ze₂ q) ∧
      ∀ i ≤ k + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun q => Ze₁ q - Ze₂ q) q‖ ≤ Cext * Δ := by
    rw [hZe_diff_eq]
    exact hExt (fun q => Z₁ q - Z₂ q) Δ hΔ (by rw [← hE_eq]; exact hdiff_cm.1)
      (fun i hi q hq => by rw [← hE_eq] at hq ⊢; exact hdiff_cm.2 i hi q hq)
  -- Define the global smooth integrand functions `I1 a (s, y')` and `I2 a (s, y')`:
  let u₁ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a w => a.2 - w.2 + Ze₁ a - Ze₁ (a.1 - lam₁ * w.1, w.2)
  let u₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a w => a.2 - w.2 + Ze₂ a - Ze₂ (a.1 - lam₂ * w.1, w.2)
  let I1 : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a w =>
    (Gmid ϱ d₁ d₂ (w.1, u₁ a w) - Gmid ϱ d₁ d₂ (w.1, u₂ a w)) * P.p w.2
  let h₁ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a w =>
    lam₁ * deriv (fun x => Ze₁ (x, w.2)) (a.1 - lam₁ * w.1)
  let h₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a w =>
    lam₂ * deriv (fun x => Ze₂ (x, w.2)) (a.1 - lam₂ * w.1)
  let I2 : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a w =>
    (Gmid ϱ d₁ d₂ (w.1, u₁ a w) * h₁ a w - Gmid ϱ d₁ d₂ (w.1, u₂ a w) * h₂ a w) * P.p w.2
  -- Step A: For every `a ∈ ℝ × P.E`, the mid-range velocity difference equals
  -- `(∫ w in Sdom, I1 a w, ∫ w in Sdom, I2 a w)`!
  have hrep : ∀ a : ℝ × ℝ, a.2 ∈ P.E →
      (graphVel ϱ (some d₂) P lam₁ Z₁ a - graphVel ϱ (some d₁) P lam₁ Z₁ a) -
      (graphVel ϱ (some d₂) P lam₂ Z₂ a - graphVel ϱ (some d₁) P lam₂ Z₂ a) =
      (∫ w in Sdom, I1 a w, ∫ w in Sdom, I2 a w) := fun a haE =>
    mid_vel_diff_rep ϱ hP hd₁ hd₁₂ hN hlam₁ hlam₁_hi hlam₂ hlam₂_hi hM_Z hCext_pos hMG1 hMp_pos
      hZ₁_per hZ₂_per hZ₁_ok hZ₂_ok hZ₁_cm hZ₂_cm hZe₁_eq hZe₂_eq hZe₁_props hZe₂_props
      hG_cd hG_bd hp_cd hp_bd haE
  -- Step B: Uniform `C^k` bounds on `I1 (·, w)` and `I2 (·, w)` for every `w ∈ Sdom`, then `contDiff_integral_of_dominated`!
  obtain ⟨hZe1x_cd, _⟩ := mid_dx_props Ze₁ (k + 2) (Cext * M_Z) (by omega) (mul_nonneg hCext_pos.le hM_Z)
    hZe₁_props.1 hZe₁_props.2
  obtain ⟨hZe2x_cd, _⟩ := mid_dx_props Ze₂ (k + 2) (Cext * M_Z) (by omega) (mul_nonneg hCext_pos.le hM_Z)
    hZe₂_props.1 hZe₂_props.2
  have hu1_joint : ContDiff ℝ k (fun p : (ℝ × ℝ) × (ℝ × ℝ) => u₁ p.1 p.2) :=
    ((((contDiff_snd.comp contDiff_fst).sub (contDiff_snd.comp contDiff_snd)).add
      ((hZe₁_props.1.of_le (by exact_mod_cast (by omega : k ≤ k + 2))).comp contDiff_fst)).sub
      ((hZe₁_props.1.of_le (by exact_mod_cast (by omega : k ≤ k + 2))).comp
        (((contDiff_fst.comp contDiff_fst).sub (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).prodMk
          (contDiff_snd.comp contDiff_snd))))
  have hu2_joint : ContDiff ℝ k (fun p : (ℝ × ℝ) × (ℝ × ℝ) => u₂ p.1 p.2) :=
    ((((contDiff_snd.comp contDiff_fst).sub (contDiff_snd.comp contDiff_snd)).add
      ((hZe₂_props.1.of_le (by exact_mod_cast (by omega : k ≤ k + 2))).comp contDiff_fst)).sub
      ((hZe₂_props.1.of_le (by exact_mod_cast (by omega : k ≤ k + 2))).comp
        (((contDiff_fst.comp contDiff_fst).sub (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).prodMk
          (contDiff_snd.comp contDiff_snd))))
  have hI1_joint : ContDiff ℝ k (fun p : (ℝ × ℝ) × (ℝ × ℝ) => I1 p.1 p.2) :=
    ((((hG_cd.of_le (by simp)).comp ((contDiff_fst.comp contDiff_snd).prodMk hu1_joint)).sub
      ((hG_cd.of_le (by simp)).comp ((contDiff_fst.comp contDiff_snd).prodMk hu2_joint))).mul
      ((hp_cd.of_le (by simp)).comp (contDiff_snd.comp contDiff_snd)))
  have hh1_joint : ContDiff ℝ k (fun p : (ℝ × ℝ) × (ℝ × ℝ) => h₁ p.1 p.2) :=
    contDiff_const.mul ((hZe1x_cd.of_le (by exact_mod_cast (by omega : k ≤ k + 2 - 1))).comp
      (((contDiff_fst.comp contDiff_fst).sub (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).prodMk
        (contDiff_snd.comp contDiff_snd)))
  have hh2_joint : ContDiff ℝ k (fun p : (ℝ × ℝ) × (ℝ × ℝ) => h₂ p.1 p.2) :=
    contDiff_const.mul ((hZe2x_cd.of_le (by exact_mod_cast (by omega : k ≤ k + 2 - 1))).comp
      (((contDiff_fst.comp contDiff_fst).sub (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).prodMk
        (contDiff_snd.comp contDiff_snd)))
  have hI2_joint : ContDiff ℝ k (fun p : (ℝ × ℝ) × (ℝ × ℝ) => I2 p.1 p.2) :=
    (((((hG_cd.of_le (by simp)).comp ((contDiff_fst.comp contDiff_snd).prodMk hu1_joint)).mul hh1_joint).sub
      (((hG_cd.of_le (by simp)).comp ((contDiff_fst.comp contDiff_snd).prodMk hu2_joint)).mul hh2_joint)).mul
      ((hp_cd.of_le (by simp)).comp (contDiff_snd.comp contDiff_snd)))
  have hbound_w : ∀ w ∈ Sdom,
      (∀ i ≤ k, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun x => I1 x w) a‖ ≤ Mp * C_1 * Δ) ∧
      (∀ i ≤ k, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun x => I2 x w) a‖ ≤ Mp * C_2 * Δ) := fun w hw =>
    hMidBd hlam₁ hlam₁_hi hlam₂ hlam₂_hi hΔ hlam_diff
      hZe₁_props.1 hZe₁_props.2 hZe₂_props.1 hZe₂_props.2 hZe_diff_props.1 hZe_diff_props.2
      (abs_le.2 hw.1) (hp_bd w.2 hw.2)
  have : IsFiniteMeasure (volume.restrict Sdom) := ⟨by simp [hSdom_fin]⟩
  have hdom1 := SmoothVel.contDiff_integral_of_dominated
    (integrable_const (μ := volume.restrict Sdom) (Mp * C_1 * Δ))
    (fun _ => by positivity) k I1
    (fun w => hI1_joint.comp (f := fun x : ℝ × ℝ => (x, w)) (contDiff_id.prodMk contDiff_const))
    (fun i hi a => (continuous_iteratedFDeriv_fst_of_contDiff_prod hI1_joint i hi a).aestronglyMeasurable)
    (fun i hi => by
      filter_upwards [ae_restrict_mem hSdom_meas] with w hw a
      exact (hbound_w w hw).1 i hi a)
  have hdom2 := SmoothVel.contDiff_integral_of_dominated
    (integrable_const (μ := volume.restrict Sdom) (Mp * C_2 * Δ))
    (fun _ => by positivity) k I2
    (fun w => hI2_joint.comp (f := fun x : ℝ × ℝ => (x, w)) (contDiff_id.prodMk contDiff_const))
    (fun i hi a => (continuous_iteratedFDeriv_fst_of_contDiff_prod hI2_joint i hi a).aestronglyMeasurable)
    (fun i hi => by
      filter_upwards [ae_restrict_mem hSdom_meas] with w hw a
      exact (hbound_w w hw).2 i hi a)
  have hU : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := uniqueDiffOn_univ_prod_E hP
  have hrep1 : Set.EqOn (fun q =>
      ((graphVel ϱ (some d₂) P lam₁ Z₁ q - graphVel ϱ (some d₁) P lam₁ Z₁ q) -
       (graphVel ϱ (some d₂) P lam₂ Z₂ q - graphVel ϱ (some d₁) P lam₂ Z₂ q)).1)
      (fun q => ∫ w in Sdom, I1 q w) ((univ : Set ℝ) ×ˢ P.E) := fun q hq => by
    dsimp only; rw [hrep q hq.2]
  have hrep2 : Set.EqOn (fun q =>
      ((graphVel ϱ (some d₂) P lam₁ Z₁ q - graphVel ϱ (some d₁) P lam₁ Z₁ q) -
       (graphVel ϱ (some d₂) P lam₂ Z₂ q - graphVel ϱ (some d₁) P lam₂ Z₂ q)).2)
      (fun q => ∫ w in Sdom, I2 q w) ((univ : Set ℝ) ×ˢ P.E) := fun q hq => by
    dsimp only; rw [hrep q hq.2]
  refine ⟨⟨hdom1.1.contDiffOn.congr hrep1, fun i hi a ha => ?_⟩,
          ⟨hdom2.1.contDiffOn.congr hrep2, fun i hi a ha => ?_⟩⟩
  · rw [iteratedFDerivWithin_congr hrep1 ha,
      iteratedFDerivWithin_eq_iteratedFDeriv hU (hdom1.1.of_le (by exact_mod_cast hi)).contDiffAt ha]
    calc ‖iteratedFDeriv ℝ i (fun q => ∫ w in Sdom, I1 q w) a‖
        ≤ ∫ _w in Sdom, Mp * C_1 * Δ := hdom1.2 i hi a
      _ = (volume Sdom).toReal * (Mp * C_1 * Δ) := by rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ ≤ Vol * (Mp * C_1 * Δ) := mul_le_mul_of_nonneg_right (hvol_Sdom.trans (by rw [hVol_def]; linarith)) (by positivity)
      _ = Mp * Vol * C_1 * Δ := by ring
      _ ≤ C_tot * Δ := mul_le_mul_of_nonneg_right (by rw [hCtot_def]; nlinarith [mul_pos hMp_pos hVol_pos]) hΔ
  · rw [iteratedFDerivWithin_congr hrep2 ha,
      iteratedFDerivWithin_eq_iteratedFDeriv hU (hdom2.1.of_le (by exact_mod_cast hi)).contDiffAt ha]
    calc ‖iteratedFDeriv ℝ i (fun q => ∫ w in Sdom, I2 q w) a‖
        ≤ ∫ _w in Sdom, Mp * C_2 * Δ := hdom2.2 i hi a
      _ = (volume Sdom).toReal * (Mp * C_2 * Δ) := by rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ ≤ Vol * (Mp * C_2 * Δ) := mul_le_mul_of_nonneg_right (hvol_Sdom.trans (by rw [hVol_def]; linarith)) (by positivity)
      _ = Mp * Vol * C_2 * Δ := by ring
      _ ≤ C_tot * Δ := mul_le_mul_of_nonneg_right (by rw [hCtot_def]; nlinarith [mul_pos hMp_pos hVol_pos]) hΔ

/-! ### Section 4: Exact local equality `graphVel_cut_local_eq` -/

/-- Exact local equality of cut-off graph velocity `graphVel ϱ (some d) P r Y₁ q` with
`graphVel ϱ (some d) P 1 W (q.1 / r, q.2)` whenever `W (x', y') = Y₁ (r * x', y')` on
`|x' - q.1 / r| ≤ d`, `y' ∈ P.E`! -/
theorem graphVel_cut_local_eq (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {N₁ N₂ d r C₁ C₂ : ℝ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hd : 0 < d) (hr : 0 < r)
    {Y₁ W : ℝ × ℝ → ℝ}
    (hY₁_per : PerX N₁ Y₁) (hY₁_cm : CmLe P 1 Y₁ C₁) (hY₁_ok : GraphOK P Y₁)
    (hW_per : PerX N₂ W) (hW_cm : CmLe P 1 W C₂) (hW_ok : GraphOK P W)
    {q : ℝ × ℝ} (hqE : q.2 ∈ P.E)
    (heq : ∀ x' : ℝ, |x' - q.1 / r| ≤ d → ∀ y' ∈ P.E, W (x', y') = Y₁ (r * x', y')) :
    graphVel ϱ (some d) P r Y₁ q = graphVel ϱ (some d) P 1 W (q.1 / r, q.2) := by
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc
  rw [Vgraph_cut_of_cmLe1 ϱ hP hN₁ hd hr hY₁_per hY₁_cm hY₁_ok q,
    Vgraph_cut_of_cmLe1 ϱ hP hN₂ hd one_pos hW_per hW_cm hW_ok (q.1 / r, q.2)]
  have hWq : W (q.1 / r, q.2) = Y₁ q := by
    have h := heq (q.1 / r) (by simp [hd.le]) q.2 hqE
    rwa [mul_div_cancel₀ _ hr.ne'] at h
  obtain ⟨r₀, hr₀_lt, hr₀_zero⟩ := ϱ.support
  have hGcut_zero : ∀ x' y' : ℝ, d ≤ |x' - q.1 / r| →
      Gcut ϱ d ((q.1 - r * x') / r, y') = 0 ∧ Gcut ϱ d ((q.1 / r - x') / 1, y') = 0 := fun x' y' hge => by
    have h1 : (q.1 - r * x') / r = q.1 / r - x' := by field_simp [hr.ne']
    have h2 : r₀ ≤ |(q.1 / r - x') / d| := by
      rw [abs_div, abs_of_pos hd, abs_sub_comm, le_div_iff₀ hd]; nlinarith
    dsimp only [Gcut]; rw [h1, div_one, hr₀_zero _ h2]; simp
  -- Helper: change variable `x = r * x'` in `Tcut ϱ d r P Y₁ g₁ q`:
  have hT_eq : ∀ (g₁ g₂ : ℝ × ℝ → ℝ) (c : ℝ),
      (∀ x' : ℝ, |x' - q.1 / r| < d → ∀ y' ∈ P.E, c * g₁ (r * x', y') = g₂ (x', y')) →
      c * Tcut ϱ d r P Y₁ g₁ q = Tcut ϱ d 1 P W g₂ (q.1 / r, q.2) := fun g₁ g₂ c hg => by
    dsimp only [Tcut]
    have hsub := Measure.integral_comp_mul_left (g := fun x =>
      ∫ y' in P.E, Gcut ϱ d ((q.1 - x) / r, q.2 - y' + Y₁ q - Y₁ (x, y')) * g₁ (x, y') / r) r
    simp only [abs_inv, abs_of_pos hr, smul_eq_mul] at hsub
    have hrew : (∫ x, ∫ y' in P.E, Gcut ϱ d ((q.1 - x) / r, q.2 - y' + Y₁ q - Y₁ (x, y')) * g₁ (x, y') / r) =
        r * ∫ x', ∫ y' in P.E, Gcut ϱ d ((q.1 - r * x') / r, q.2 - y' + Y₁ q - Y₁ (r * x', y')) * g₁ (r * x', y') / r := by
      rw [hsub, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    rw [hrew, ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
    dsimp only
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun hE_meas fun y' hy' => ?_
    by_cases hlt : |x' - q.1 / r| < d
    · have h1 : (q.1 - r * x') / r = (q.1 / r - x') / 1 := by field_simp [hr.ne']
      rw [h1, ← hWq, ← heq x' hlt.le y' hy', ← hg x' hlt y' hy']; field_simp [hr.ne']
    · push Not at hlt
      have hz1 := (hGcut_zero x' (q.2 - y' + Y₁ q - Y₁ (r * x', y')) hlt).1
      have hz2 := (hGcut_zero x' (q.2 - y' + W (q.1 / r, q.2) - W (x', y')) hlt).2
      rw [hz1, hz2]; ring
  apply Prod.ext
  · simpa only [one_mul] using hT_eq (fun p => P.p p.2) (fun p => P.p p.2) 1 (fun _ _ _ _ => one_mul _)
  · rw [one_mul]
    refine hT_eq (fun p => P.p p.2 * deriv (fun x => Y₁ (x, p.2)) p.1)
      (fun p => P.p p.2 * deriv (fun x => W (x, p.2)) p.1) r fun x' hlt y' hy' => ?_
    have hnhd : (fun t => W (t, y')) =ᶠ[𝓝 x'] (fun t => Y₁ (r * t, y')) := by
      have hopen : IsOpen {t : ℝ | |t - q.1 / r| < d} :=
        isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
      filter_upwards [hopen.mem_nhds hlt] with t ht
      exact heq t ht.le y' hy'
    have hdiff_Y1 : DifferentiableAt ℝ (fun t : ℝ => Y₁ (t, y')) (r * x') := by
      have h1 : DifferentiableWithinAt ℝ Y₁ ((univ : Set ℝ) ×ˢ P.E) (r * x', y') :=
        hY₁_cm.1.differentiableOn (by simp) (r * x', y') ⟨Set.mem_univ _, hy'⟩
      have h2 : DifferentiableWithinAt ℝ (fun t : ℝ => (t, y')) Set.univ (r * x') :=
        (differentiable_id.prodMk (differentiable_const y') (r * x')).differentiableWithinAt
      have h3 : DifferentiableWithinAt ℝ (Y₁ ∘ fun t : ℝ => (t, y')) Set.univ (r * x') :=
        DifferentiableWithinAt.comp (s := Set.univ) (t := (univ : Set ℝ) ×ˢ P.E) (r * x') h1 h2
          (fun t _ => ⟨Set.mem_univ _, hy'⟩)
      exact h3.differentiableAt Filter.univ_mem
    have hder : deriv (fun t => W (t, y')) x' = r * deriv (fun t => Y₁ (t, y')) (r * x') := by
      rw [hnhd.deriv_eq]
      have hmul : HasDerivAt (fun t : ℝ => r * t) r x' := by
        simpa using (hasDerivAt_id x').const_mul r
      have hcomp := HasDerivAt.comp x' hdiff_Y1.hasDerivAt hmul
      change deriv ((fun t => Y₁ (t, y')) ∘ fun t => r * t) x' = _
      rw [hcomp.deriv, mul_comm]
    rw [hder]; ring

end SQG.NonlinClose
