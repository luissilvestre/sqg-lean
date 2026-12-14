/-
Bounded Lipschitz scalar functions on a set, with explicit constants. Used for the
derivative bounds `|d M̂_j / dt| ≤ C H_j² / L_j^{22}` and `|ḃ_0| ≤ C H_j² / L_j^{22}` of
Lemma 3.1, which are stated as Lipschitz bounds.
-/
import Sqg.Stretch.Tools

open Set

namespace SQG.Stretch

/-- `f` is bounded by `B` and Lipschitz with constant `K` on `S`. -/
def LipB (f : ℝ → ℝ) (K B : ℝ) (S : Set ℝ) : Prop :=
  (∀ x ∈ S, |f x| ≤ B) ∧ ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ K * |x - y|

namespace LipB

variable {f g : ℝ → ℝ} {K K' B B' K₁ K₂ B₁ B₂ : ℝ} {S S' : Set ℝ}

theorem mono (h : LipB f K B S) (hK : K ≤ K') (hB : B ≤ B') : LipB f K' B' S :=
  ⟨fun x hx => (h.1 x hx).trans hB, fun x hx y hy =>
    (h.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hK (abs_nonneg _))⟩

theorem subset (h : LipB f K B S) (hS : S' ⊆ S) : LipB f K B S' :=
  ⟨fun x hx => h.1 x (hS hx), fun x hx y hy => h.2 x (hS hx) y (hS hy)⟩

theorem congr (h : LipB f K B S) (hfg : ∀ x ∈ S, g x = f x) : LipB g K B S :=
  ⟨fun x hx => by rw [hfg x hx]; exact h.1 x hx,
    fun x hx y hy => by rw [hfg x hx, hfg y hy]; exact h.2 x hx y hy⟩

theorem add (h₁ : LipB f K₁ B₁ S) (h₂ : LipB g K₂ B₂ S) :
    LipB (fun x => f x + g x) (K₁ + K₂) (B₁ + B₂) S := by
  refine ⟨fun x hx => (abs_add_le _ _).trans (add_le_add (h₁.1 x hx) (h₂.1 x hx)), ?_⟩
  intro x hx y hy
  have : f x + g x - (f y + g y) = (f x - f y) + (g x - g y) := by ring
  rw [this, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h₁.2 x hx y hy) (h₂.2 x hx y hy))

theorem neg (h : LipB f K B S) : LipB (fun x => -f x) K B S := by
  refine ⟨fun x hx => by rw [abs_neg]; exact h.1 x hx, ?_⟩
  intro x hx y hy
  have : -f x - -f y = -(f x - f y) := by ring
  rw [this, abs_neg]
  exact h.2 x hx y hy

theorem sub (h₁ : LipB f K₁ B₁ S) (h₂ : LipB g K₂ B₂ S) :
    LipB (fun x => f x - g x) (K₁ + K₂) (B₁ + B₂) S := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

theorem mul (h₁ : LipB f K₁ B₁ S) (h₂ : LipB g K₂ B₂ S) :
    LipB (fun x => f x * g x) (K₁ * B₂ + B₁ * K₂) (B₁ * B₂) S := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (h₁.1 x hx) (h₂.1 x hx) (abs_nonneg _) ((abs_nonneg _).trans (h₁.1 x hx))
  · intro x hx y hy
    have e : f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul]
    have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans (h₁.1 y hy)
    have a1 : |f x - f y| * |g x| ≤ K₁ * |x - y| * B₂ :=
      mul_le_mul (h₁.2 x hx y hy) (h₂.1 x hx) (abs_nonneg _)
        ((abs_nonneg _).trans (h₁.2 x hx y hy))
    have a2 : |f y| * |g x - g y| ≤ B₁ * (K₂ * |x - y|) :=
      mul_le_mul (h₁.1 y hy) (h₂.2 x hx y hy) (abs_nonneg _) hB₁
    nlinarith

theorem const_mul (c : ℝ) (h : LipB f K B S) : LipB (fun x => c * f x) (|c| * K) (|c| * B) S := by
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h.1 x hx) (abs_nonneg _)
  · have : c * f x - c * f y = c * (f x - f y) := by ring
    rw [this, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.2 x hx y hy) (abs_nonneg _)

/-- A function with bounded derivative on an interval. -/
theorem of_deriv {f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hB : ∀ x ∈ Icc a b, |f x| ≤ B) (hK : ∀ x ∈ Icc a b, |f' x| ≤ K) :
    LipB f K B (Icc a b) :=
  ⟨hB, abs_sub_le_of_deriv_bound hf hK⟩

end LipB

end SQG.Stretch
