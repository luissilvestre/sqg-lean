/-
A continuity (bootstrap) form of Grönwall's inequality: if `E' ≤ K E` holds whenever `E ≤ 1`,
and `E(0) e^{KT} < 1`, then `E(t) ≤ E(0) e^{Kt}` on `[0, T]`.

Everything in this file is proved (no `sorry`).
-/
import Mathlib

open Real Set Filter Topology

namespace SQG

theorem bootstrap {E : ℝ → ℝ} {T K : ℝ} (hK : 0 ≤ K) (hc : ContinuousOn E (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ E t)
    (hb : ∀ t ∈ Ioo 0 T, E t ≤ 1 → deriv E t ≤ K * E t)
    (hE0 : 0 ≤ E 0) (h0 : E 0 * exp (K * T) < 1) :
    ∀ t ∈ Icc 0 T, E t ≤ E 0 * exp (K * t) := by
  set s : Set ℝ := {t | E t ≤ E 0 * exp (K * t)} with hs
  have hclosed : IsClosed (s ∩ Icc 0 T) := by
    have h1 := isClosed_Icc.isClosed_le hc
      (by fun_prop : Continuous fun t : ℝ => E 0 * exp (K * t)).continuousOn
    have h2 : s ∩ Icc 0 T = {x | x ∈ Icc 0 T ∧ E x ≤ E 0 * exp (K * x)} := by
      ext x
      simp only [hs, mem_inter_iff, mem_ofPred_eq]
      tauto
    rw [h2]
    exact h1
  have hsub : Icc 0 T ⊆ s := by
    refine hclosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_
    · simp [hs]
    · rintro x ⟨hxs, hx0, hxT⟩
      have hx1 : E x < 1 := by
        have h1 : E 0 * exp (K * x) ≤ E 0 * exp (K * T) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxT.le hK)) hE0
        exact lt_of_le_of_lt (hxs.trans h1) h0
      -- `E < 1` on a right neighbourhood of `x`
      have hcx : ContinuousWithinAt E (Icc 0 T) x := hc x ⟨hx0, hxT.le⟩
      have hev : ∀ᶠ t in 𝓝[Icc 0 T] x, E t < 1 := hcx.eventually (gt_mem_nhds hx1)
      obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.mp hev
      set η := min ε (T - x) with hη
      have hηpos : 0 < η := lt_min hε (by linarith)
      have hlt1 : ∀ τ ∈ Ico x (x + η), E τ < 1 := by
        intro τ hτ
        have h1 : τ ∈ Metric.ball x ε := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have := min_le_left ε (T - x)
          constructor <;> linarith [hτ.1, hτ.2]
        have h2 : τ ∈ Icc 0 T := by
          have := min_le_right ε (T - x)
          exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        exact hεs ⟨h1, h2⟩
      refine mem_of_superset (Ioo_mem_nhdsGT (show x < x + η by linarith)) ?_
      intro t ht
      -- `g = e^{-Kτ} E(τ)` is nonincreasing on `[x, t]`
      set g : ℝ → ℝ := fun τ => exp (-K * τ) * E τ with hg
      have hIcc : Icc x t ⊆ Icc 0 T := by
        intro τ hτ
        have := min_le_right ε (T - x)
        exact ⟨by linarith [hτ.1], by linarith [hτ.2, ht.2]⟩
      have hIoo : Ioo x t ⊆ Ioo 0 T := by
        intro τ hτ
        have := min_le_right ε (T - x)
        exact ⟨by linarith [hτ.1], by linarith [hτ.2, ht.2]⟩
      have hgc : ContinuousOn g (Icc x t) :=
        (by fun_prop : Continuous fun τ : ℝ => exp (-K * τ)).continuousOn.mul (hc.mono hIcc)
      have hgd : ∀ τ ∈ Ioo x t, HasDerivAt g
          (-K * exp (-K * τ) * E τ + exp (-K * τ) * deriv E τ) τ := by
        intro τ hτ
        have h1 : HasDerivAt (fun τ : ℝ => exp (-K * τ)) (exp (-K * τ) * (-K)) τ := by
          have := ((hasDerivAt_id τ).const_mul (-K)).exp
          simpa using this
        have h2 := h1.mul (hd τ (hIoo hτ)).hasDerivAt
        convert h2 using 1
        ring
      have hanti : AntitoneOn g (Icc x t) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc x t) hgc ?_ ?_
        · rw [interior_Icc]
          exact fun τ hτ => (hgd τ hτ).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro τ hτ
          rw [(hgd τ hτ).deriv]
          have h1 := hb τ (hIoo hτ) (hlt1 τ ⟨hτ.1.le, by linarith [hτ.2, ht.2]⟩).le
          have h2 : 0 < exp (-K * τ) := exp_pos _
          nlinarith
      have h3 := hanti (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le) ht.1.le
      -- conclude
      show E t ≤ E 0 * exp (K * t)
      have h4 : exp (-K * t) * E t ≤ exp (-K * x) * E x := h3
      have h5 : exp (-K * x) * E x ≤ E 0 := by
        have : exp (-K * x) * (E 0 * exp (K * x)) = E 0 := by
          rw [mul_comm, mul_assoc, ← exp_add]
          simp
        calc exp (-K * x) * E x ≤ exp (-K * x) * (E 0 * exp (K * x)) :=
              mul_le_mul_of_nonneg_left hxs (exp_pos _).le
          _ = E 0 := this
      have h6 : E t = exp (K * t) * (exp (-K * t) * E t) := by
        rw [← mul_assoc, ← exp_add]
        simp
      rw [h6, mul_comm (E 0)]
      exact mul_le_mul_of_nonneg_left (h4.trans h5) (exp_pos _).le
  exact fun t ht => hsub ht

end SQG
