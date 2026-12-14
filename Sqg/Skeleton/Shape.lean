/-
`sqg.tex`, Section 5.2, after (e:sumdata): the qualitative properties of a sum of strips

  `θ₀ = ∑ⱼ aⱼ qⱼ⁰`.

The strips are indexed by `ℕ` starting from `0` here (strip `j` of the paper is index `j-1`).
-/
import Sqg.Defs

open Real
open scoped ContDiff

noncomputable section

namespace SQG

/-- The properties of the amplitudes `aⱼ` and of the initial strips `qⱼ⁰` used to show that
`θ₀ = ∑ aⱼ qⱼ⁰` is smooth, even, with a strict flat maximum at the origin. -/
structure StripFamily (a : ℕ → ℝ) (q : ℕ → ℝ × ℝ → ℝ) : Prop where
  a_pos : ∀ j, 0 < a j
  smooth : ∀ j, ContDiff ℝ ∞ (q j)
  periodic : ∀ j, Periodic2 (q j)
  even : ∀ j x, q j (-x) = q j x
  range : ∀ j x, 0 ≤ q j x ∧ q j x ≤ 1
  /-- each strip is equal to one in a neighborhood of the origin -/
  one_near_zero : ∀ j, ∃ ρ > 0, ∀ x : ℝ × ℝ, |x.1| < ρ → |x.2| < ρ → q j x = 1
  /-- the supports (in the period square) shrink to the origin -/
  shrinking : ∀ ε > 0, ∃ j, ∀ x : ℝ × ℝ, |x.1| ≤ π → |x.2| ≤ π →
    (ε ≤ |x.1| ∨ ε ≤ |x.2|) → q j x = 0
  /-- the series converges in every `C^m` -/
  summable : ∀ m : ℕ, ∃ b : ℕ → ℝ, Summable b ∧
    ∀ j x, a j * ‖iteratedFDeriv ℝ m (q j) x‖ ≤ b j

/-- A doubly periodic function is invariant under translations by `(2πm, 2πn)`. -/
private lemma periodic2_int {f : ℝ × ℝ → ℝ} (hf : Periodic2 f) (m n : ℤ) (x y : ℝ) :
    f (x + m * (2 * π), y + n * (2 * π)) = f (x, y) := by
  have h1 : ∀ y, Function.Periodic (fun x => f (x, y)) (2 * π) := fun y x => (hf x y).1
  have h2 : ∀ x, Function.Periodic (fun y => f (x, y)) (2 * π) := fun x y => (hf x y).2
  have e1 := (h1 (y + n * (2 * π))).int_mul m x
  have e2 := (h2 x).int_mul n y
  exact e1.trans e2

private lemma StripFamily.q_zero {a : ℕ → ℝ} {q : ℕ → ℝ × ℝ → ℝ} (h : StripFamily a q) (j : ℕ) :
    q j 0 = 1 := by
  obtain ⟨ρ, hρ, hq⟩ := h.one_near_zero j
  exact hq 0 (by simpa using hρ) (by simpa using hρ)

private lemma StripFamily.summable_at {a : ℕ → ℝ} {q : ℕ → ℝ × ℝ → ℝ} (h : StripFamily a q)
    (x : ℝ × ℝ) : Summable (fun j => a j * q j x) := by
  obtain ⟨b, hb, hbd⟩ := h.summable 0
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (h.a_pos j).le (h.range j x).1) ?_ hb
  intro j
  have := hbd j x
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (h.range j x).1] at this
  exact this

private lemma StripFamily.iteratedFDeriv_term {a : ℕ → ℝ} {q : ℕ → ℝ × ℝ → ℝ}
    (h : StripFamily a q) (k j : ℕ) (x : ℝ × ℝ) :
    iteratedFDeriv ℝ k (fun x => a j * q j x) x = a j • iteratedFDeriv ℝ k (q j) x := by
  have hc : ContDiffAt ℝ k (q j) x := (h.smooth j).contDiffAt.of_le (mod_cast le_top)
  exact iteratedFDeriv_const_smul_apply' (a := a j) hc

/-- Section 5.2, after (e:sumdata): the sum of the strips is smooth, periodic and even, the
origin is its unique maximum, and all derivatives of positive order vanish there.
(This should be provable with what is already in Mathlib.) -/
theorem StripFamily.shape {a : ℕ → ℝ} {q : ℕ → ℝ × ℝ → ℝ} (h : StripFamily a q) :
    ContDiff ℝ ∞ (fun x => ∑' j, a j * q j x) ∧
    Periodic2 (fun x => ∑' j, a j * q j x) ∧
    (∀ x, (∑' j, a j * q j (-x)) = ∑' j, a j * q j x) ∧
    (∀ x : ℝ × ℝ, (∀ m n : ℤ, x ≠ (2 * π * m, 2 * π * n)) →
      (∑' j, a j * q j x) < ∑' j, a j * q j 0) ∧
    (∀ n : ℕ, 1 ≤ n → iteratedFDeriv ℝ n (fun x => ∑' j, a j * q j x) 0 = 0) := by
  choose b hb hbd using h.summable
  have hf : ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => a j * q j x) :=
    fun j => contDiff_const.mul (h.smooth j)
  have hv : ∀ k : ℕ, (k : ℕ∞) ≤ (⊤ : ℕ∞) → Summable (b k) := fun k _ => hb k
  have h'f : ∀ (k : ℕ) (j : ℕ) (x : ℝ × ℝ), (k : ℕ∞) ≤ (⊤ : ℕ∞) →
      ‖iteratedFDeriv ℝ k (fun x => a j * q j x) x‖ ≤ b k j := by
    intro k j x _
    rw [h.iteratedFDeriv_term, norm_smul, Real.norm_eq_abs, abs_of_pos (h.a_pos j)]
    exact hbd k j x
  refine ⟨contDiff_tsum hf hv h'f, ?_, ?_, ?_, ?_⟩
  · intro x y
    constructor
    · exact tsum_congr fun j => by rw [((h.periodic j) x y).1]
    · exact tsum_congr fun j => by rw [((h.periodic j) x y).2]
  · intro x
    exact tsum_congr fun j => by rw [h.even j x]
  · intro x hx
    set m : ℤ := round (x.1 / (2 * π)) with hm
    set n : ℤ := round (x.2 / (2 * π)) with hn
    set x' : ℝ × ℝ := (x.1 - m * (2 * π), x.2 - n * (2 * π)) with hx'
    have hπ : 0 < 2 * π := by positivity
    have key : ∀ t : ℝ, |t - round (t / (2 * π)) * (2 * π)| ≤ π := by
      intro t
      have h1 := abs_sub_round (t / (2 * π))
      have h2 : t - round (t / (2 * π)) * (2 * π)
          = (t / (2 * π) - round (t / (2 * π))) * (2 * π) := by
        field_simp
      rw [h2, abs_mul, abs_of_pos hπ]
      nlinarith
    have h1 : |x'.1| ≤ π := key x.1
    have h2 : |x'.2| ≤ π := key x.2
    have hqx : ∀ j, q j x = q j x' := by
      intro j
      have := periodic2_int (h.periodic j) m n x'.1 x'.2
      rw [← this]
      congr 1
      ext <;> simp [hx']
    have hne : x' ≠ 0 := by
      intro h0
      apply hx m n
      have e1 : x'.1 = 0 := by rw [h0]; rfl
      have e2 : x'.2 = 0 := by rw [h0]; rfl
      simp only [hx'] at e1 e2
      ext
      · simp only; linarith
      · simp only; linarith
    have hε : 0 < max |x'.1| |x'.2| := by
      by_contra hcon
      apply hne
      have h3 : |x'.1| ≤ 0 := le_trans (le_max_left _ _) (not_lt.mp hcon)
      have h4 : |x'.2| ≤ 0 := le_trans (le_max_right _ _) (not_lt.mp hcon)
      ext
      · exact abs_nonpos_iff.mp h3
      · exact abs_nonpos_iff.mp h4
    obtain ⟨j, hj⟩ := h.shrinking _ hε
    have hj0 : q j x' = 0 := by
      apply hj x' h1 h2
      rcases le_total |x'.1| |x'.2| with hle | hle
      · right; rw [max_eq_right hle]
      · left; rw [max_eq_left hle]
    refine Summable.tsum_lt_tsum (i := j) ?_ ?_ (h.summable_at x) (h.summable_at 0)
    · intro i
      simp only [h.q_zero i]
      exact mul_le_mul_of_nonneg_left (h.range i x).2 (h.a_pos i).le
    · simp only [hqx j, hj0, h.q_zero j, mul_zero, mul_one]
      exact h.a_pos j
  · intro n hn
    rw [iteratedFDeriv_tsum_apply hf hv h'f (k := n) le_top 0]
    have hz : ∀ j, iteratedFDeriv ℝ n (fun x => a j * q j x) 0 = 0 := by
      intro j
      obtain ⟨ρ, hρ, hq⟩ := h.one_near_zero j
      have hev : (fun x => a j * q j x) =ᶠ[nhds 0] (fun _ => a j) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hρ] with y hy
        rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs,
          Real.norm_eq_abs] at hy
        simp [hq y hy.1 hy.2]
      have := (hev.iteratedFDeriv ℝ n).self_of_nhds
      rw [this, iteratedFDeriv_const_of_ne (by omega)]
      rfl
    simp only [hz, tsum_zero]

end SQG
