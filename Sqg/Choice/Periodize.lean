/-
Elementary properties of `wrap` and `periodize` for smooth functions supported strictly inside
the period square `(-π, π)²`. Used for `out_ok` (`Fields.lean`) and `params_valid` (`Main.lean`).
-/
import Sqg.Choice.Basic

open Real Set Filter Topology
open scoped ContDiff

noncomputable section

namespace SQG

namespace PeriodizeAux

lemma two_pi_pos : (0 : ℝ) < 2 * π := by positivity

lemma abs_wrap_le_pi (s : ℝ) : |wrap s| ≤ π := by
  unfold wrap
  have h1 := abs_sub_round (s / (2 * π))
  have h2 : s - 2 * π * (round (s / (2 * π)) : ℝ) =
      (2 * π) * (s / (2 * π) - (round (s / (2 * π)) : ℝ)) := by
    field_simp
  rw [h2, abs_mul, abs_of_pos two_pi_pos]
  nlinarith [pi_pos]

lemma wrap_add_two_pi (s : ℝ) : wrap (s + 2 * π) = wrap s := by
  unfold wrap
  have h : (s + 2 * π) / (2 * π) = s / (2 * π) + (1 : ℤ) := by
    push_cast
    field_simp
  rw [h, round_add_intCast]
  push_cast
  ring

lemma wrap_eq_self {s : ℝ} (h1 : -π ≤ s) (h2 : s < π) : wrap s = s := by
  unfold wrap
  have h3 : -(1 / 2 : ℝ) ≤ s / (2 * π) := by
    rw [le_div_iff₀ two_pi_pos]
    linarith
  have h4 : s / (2 * π) < 1 / 2 := by
    rw [div_lt_iff₀ two_pi_pos]
    linarith
  have hr : round (s / (2 * π)) = 0 := by
    rw [round_eq]
    exact Int.floor_eq_zero_iff.2 ⟨by linarith, by linarith⟩
  simp [hr]

lemma wrap_pi : wrap π = -π := by
  unfold wrap
  have h : π / (2 * π) = 1 / 2 := by field_simp
  rw [h, round_eq]
  have : ⌊(1 / 2 : ℝ) + 1 / 2⌋ = 1 := by norm_num
  rw [this]
  push_cast
  ring

lemma abs_wrap_eq_of_abs_le_pi {s : ℝ} (hs : |s| ≤ π) : |wrap s| = |s| := by
  rcases eq_or_lt_of_le (abs_le.1 hs).2 with rfl | hlt
  · rw [wrap_pi, abs_neg]
  · rw [wrap_eq_self (abs_le.1 hs).1 hlt]

lemma round_const_near {s : ℝ} (h : |wrap s| < π) :
    ∀ᶠ y in 𝓝 s, wrap y = y - 2 * π * (round (s / (2 * π)) : ℝ) := by
  set k : ℤ := round (s / (2 * π))
  have hlt : |s - 2 * π * (k : ℝ)| < π := h
  have hδ : 0 < (π - |s - 2 * π * (k : ℝ)|) / 2 := by linarith
  filter_upwards [Metric.ball_mem_nhds s hδ] with y hy
  rw [Metric.mem_ball, Real.dist_eq] at hy
  have hdiff : |y - 2 * π * (k : ℝ)| < π := by
    have htri : |y - 2 * π * (k : ℝ)| ≤ |y - s| + |s - 2 * π * (k : ℝ)| := by
      simpa [sub_add_sub_cancel] using abs_add_le (y - s) (s - 2 * π * (k : ℝ))
    linarith
  have h1 : -(1 / 2 : ℝ) < (y - 2 * π * (k : ℝ)) / (2 * π) := by
    rw [lt_div_iff₀ two_pi_pos]
    linarith [(abs_lt.1 hdiff).1]
  have h2 : (y - 2 * π * (k : ℝ)) / (2 * π) < 1 / 2 := by
    rw [div_lt_iff₀ two_pi_pos]
    linarith [(abs_lt.1 hdiff).2]
  have hr : round (y / (2 * π)) = k := by
    have hy' : y / (2 * π) = (y - 2 * π * (k : ℝ)) / (2 * π) + (k : ℤ) := by
      field_simp
      ring
    rw [hy', round_add_intCast, round_eq]
    have : ⌊(y - 2 * π * (k : ℝ)) / (2 * π) + 1 / 2⌋ = 0 :=
      Int.floor_eq_zero_iff.2 ⟨by linarith, by linarith⟩
    rw [this, zero_add]
  unfold wrap
  rw [hr]

lemma wrap_far_near {s R : ℝ} (hR : R < π) (hs : π ≤ |wrap s|) :
    ∀ᶠ y in 𝓝 s, R < |wrap y| := by
  have heq : |wrap s| = π := le_antisymm (abs_wrap_le_pi s) hs
  have hδ : 0 < (π - R) / 2 := by linarith
  filter_upwards [Metric.ball_mem_nhds s hδ] with y hy
  rw [Metric.mem_ball, Real.dist_eq] at hy
  set ks : ℤ := round (s / (2 * π))
  set ky : ℤ := round (y / (2 * π))
  have hws : |s - 2 * π * (ks : ℝ)| = π := heq
  set A : ℝ := (s - 2 * π * (ks : ℝ)) + 2 * π * ((ks - ky : ℤ) : ℝ) with hAdef
  have hrew : wrap y = A + (y - s) := by
    unfold wrap
    rw [hAdef]
    push_cast
    ring
  have hdist : π ≤ |A| := by
    rw [hAdef]
    rcases (abs_eq pi_pos.le).1 hws with hpos | hneg
    · rw [hpos]
      have : π + 2 * π * ((ks - ky : ℤ) : ℝ) = π * (1 + 2 * ((ks - ky : ℤ) : ℝ)) := by ring
      rw [this, abs_mul, abs_of_pos pi_pos]
      have hne : (1 : ℤ) + 2 * (ks - ky) ≠ 0 := by omega
      have hint : (1 : ℤ) ≤ |(1 : ℤ) + 2 * (ks - ky)| := Int.one_le_abs hne
      have hreal : (1 : ℝ) ≤ |((1 : ℤ) + 2 * (ks - ky) : ℝ)| := by exact_mod_cast hint
      have hreal' : (1 : ℝ) ≤ |1 + 2 * ((ks - ky : ℤ) : ℝ)| := by
        simpa using hreal
      nlinarith [pi_pos]
    · rw [hneg]
      have : -π + 2 * π * ((ks - ky : ℤ) : ℝ) = π * (-1 + 2 * ((ks - ky : ℤ) : ℝ)) := by ring
      rw [this, abs_mul, abs_of_pos pi_pos]
      have hne : (-1 : ℤ) + 2 * (ks - ky) ≠ 0 := by omega
      have hint : (1 : ℤ) ≤ |(-1 : ℤ) + 2 * (ks - ky)| := Int.one_le_abs hne
      have hreal : (1 : ℝ) ≤ |((-1 : ℤ) + 2 * (ks - ky) : ℝ)| := by exact_mod_cast hint
      have hreal' : (1 : ℝ) ≤ |-1 + 2 * ((ks - ky : ℤ) : ℝ)| := by
        simpa using hreal
      nlinarith [pi_pos]
  have htri : |A| - |y - s| ≤ |wrap y| := by
    rw [hrew]
    have hsub := abs_sub_abs_le_abs_sub A (-(y - s))
    rw [sub_neg_eq_add, abs_neg] at hsub
    exact hsub
  linarith

lemma wrap_neg_of_abs_lt {s : ℝ} (h : |wrap s| < π) : wrap (-s) = -wrap s := by
  set k : ℤ := round (s / (2 * π))
  have hlt : |s - 2 * π * (k : ℝ)| < π := h
  have h1 : -(1 / 2 : ℝ) < (s - 2 * π * (k : ℝ)) / (2 * π) := by
    rw [lt_div_iff₀ two_pi_pos]
    linarith [(abs_lt.1 hlt).1]
  have h2 : (s - 2 * π * (k : ℝ)) / (2 * π) < 1 / 2 := by
    rw [div_lt_iff₀ two_pi_pos]
    linarith [(abs_lt.1 hlt).2]
  have hr : round ((-s) / (2 * π)) = -k := by
    have e : (-s) / (2 * π) = (-(s - 2 * π * (k : ℝ))) / (2 * π) + ((-k : ℤ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [e, round_add_intCast, round_eq]
    have : ⌊(-(s - 2 * π * (k : ℝ))) / (2 * π) + 1 / 2⌋ = 0 := by
      rw [neg_div]
      exact Int.floor_eq_zero_iff.2 ⟨by linarith, by linarith⟩
    rw [this, zero_add]
  unfold wrap
  rw [hr]
  push_cast
  ring

lemma abs_wrap_neg (s : ℝ) : |wrap (-s)| = |wrap s| := by
  by_cases h : |wrap s| < π
  · rw [wrap_neg_of_abs_lt h, abs_neg]
  · have heq : |wrap s| = π := le_antisymm (abs_wrap_le_pi s) (not_lt.1 h)
    by_cases h' : |wrap (-s)| < π
    · have := wrap_neg_of_abs_lt h'
      rw [neg_neg] at this
      have : |wrap s| = |wrap (-s)| := by rw [this, abs_neg]
      linarith
    · rw [heq]
      exact le_antisymm (abs_wrap_le_pi (-s)) (not_lt.1 h')

end PeriodizeAux

open PeriodizeAux

theorem periodize_periodic (f : ℝ × ℝ → ℝ) : Periodic2 (periodize f) := by
  intro x y
  simp [periodize, wrap_add_two_pi]

theorem periodize_even {f : ℝ × ℝ → ℝ} {R : ℝ} (hR : R < π)
    (hsupp : ∀ z : ℝ × ℝ, R < |z.1| ∨ R < |z.2| → f z = 0) (heven : ∀ z, f (-z) = f z)
    (z : ℝ × ℝ) : periodize f (-z) = periodize f z := by
  by_cases h1 : |wrap z.1| < π ∧ |wrap z.2| < π
  · unfold periodize
    simp only [Prod.fst_neg, Prod.snd_neg, wrap_neg_of_abs_lt h1.1, wrap_neg_of_abs_lt h1.2]
    exact heven (wrap z.1, wrap z.2)
  · rw [not_and_or, not_lt, not_lt] at h1
    have hf1 : f (wrap (-z.1), wrap (-z.2)) = 0 := by
      apply hsupp
      rcases h1 with h | h
      · left; rw [abs_wrap_neg]; linarith
      · right; rw [abs_wrap_neg]; linarith
    have hf2 : f (wrap z.1, wrap z.2) = 0 := by
      apply hsupp
      rcases h1 with h | h
      · left; linarith
      · right; linarith
    simp [periodize, hf1, hf2]

theorem periodize_eq_self_of_abs_le_pi {f : ℝ × ℝ → ℝ} {R : ℝ} (hR : R < π)
    (hsupp : ∀ z : ℝ × ℝ, R < |z.1| ∨ R < |z.2| → f z = 0)
    {z : ℝ × ℝ} (h1 : |z.1| ≤ π) (h2 : |z.2| ≤ π) : periodize f z = f z := by
  by_cases hlt : z.1 < π ∧ z.2 < π
  · unfold periodize
    rw [PeriodizeAux.wrap_eq_self (abs_le.1 h1).1 hlt.1,
      PeriodizeAux.wrap_eq_self (abs_le.1 h2).1 hlt.2]
  · rw [not_and_or, not_lt, not_lt] at hlt
    have hz1 : f (wrap z.1, wrap z.2) = 0 := by
      apply hsupp
      rcases hlt with h | h
      · left; rw [abs_wrap_eq_of_abs_le_pi h1]; linarith [le_abs_self z.1]
      · right; rw [abs_wrap_eq_of_abs_le_pi h2]; linarith [le_abs_self z.2]
    have hz2 : f z = 0 := by
      apply hsupp
      rcases hlt with h | h
      · left; linarith [le_abs_self z.1]
      · right; linarith [le_abs_self z.2]
    simp [periodize, hz1, hz2]

private lemma periodize_eventuallyEq_sub {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (h : |wrap z.1| < π ∧ |wrap z.2| < π) :
    periodize f =ᶠ[𝓝 z] fun y : ℝ × ℝ =>
      f (y - (2 * π * (round (z.1 / (2 * π)) : ℝ), 2 * π * (round (z.2 / (2 * π)) : ℝ))) := by
  have h1 : ∀ᶠ y : ℝ × ℝ in 𝓝 z, wrap y.1 = y.1 - 2 * π * (round (z.1 / (2 * π)) : ℝ) :=
    continuous_fst.continuousAt.preimage_mem_nhds (round_const_near h.1)
  have h2 : ∀ᶠ y : ℝ × ℝ in 𝓝 z, wrap y.2 = y.2 - 2 * π * (round (z.2 / (2 * π)) : ℝ) :=
    continuous_snd.continuousAt.preimage_mem_nhds (round_const_near h.2)
  filter_upwards [h1, h2] with y hy1 hy2
  simp only [periodize, Prod.sub_def, hy1, hy2]

theorem periodize_contDiff {f : ℝ × ℝ → ℝ} {R : ℝ} (hR : R < π)
    (hsupp : ∀ z : ℝ × ℝ, R < |z.1| ∨ R < |z.2| → f z = 0) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (periodize f) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases h : |wrap z.1| < π ∧ |wrap z.2| < π
  · have hsm : ContDiffAt ℝ ∞
        (fun y : ℝ × ℝ => f (y - (2 * π * (round (z.1 / (2 * π)) : ℝ),
          2 * π * (round (z.2 / (2 * π)) : ℝ)))) z :=
      hf.contDiffAt.comp z (contDiffAt_id.sub contDiffAt_const)
    exact hsm.congr_of_eventuallyEq (periodize_eventuallyEq_sub h)
  · rw [not_and_or, not_lt, not_lt] at h
    have hev : periodize f =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      rcases h with h1 | h2
      · filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (wrap_far_near hR h1)] with y hy
        exact hsupp (wrap y.1, wrap y.2) (Or.inl hy)
      · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (wrap_far_near hR h2)] with y hy
        exact hsupp (wrap y.1, wrap y.2) (Or.inr hy)
    exact contDiffAt_const.congr_of_eventuallyEq hev

theorem iteratedFDeriv_periodize {f : ℝ × ℝ → ℝ} {R : ℝ} (hR : R < π)
    (hsupp : ∀ z : ℝ × ℝ, R < |z.1| ∨ R < |z.2| → f z = 0) (k : ℕ) (z : ℝ × ℝ) :
    iteratedFDeriv ℝ k (periodize f) z = iteratedFDeriv ℝ k f (wrap z.1, wrap z.2) := by
  by_cases h : |wrap z.1| < π ∧ |wrap z.2| < π
  · have h1 := ((periodize_eventuallyEq_sub (f := f) h).iteratedFDeriv ℝ k).eq_of_nhds
    rw [h1, iteratedFDeriv_comp_sub]
    rfl
  · rw [not_and_or, not_lt, not_lt] at h
    have hev1 : periodize f =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      rcases h with h1 | h2
      · filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (wrap_far_near hR h1)] with y hy
        exact hsupp (wrap y.1, wrap y.2) (Or.inl hy)
      · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (wrap_far_near hR h2)] with y hy
        exact hsupp (wrap y.1, wrap y.2) (Or.inr hy)
    have hev2 : f =ᶠ[𝓝 (wrap z.1, wrap z.2)] fun _ => (0 : ℝ) := by
      have hδ : 0 < (π - R) / 2 := by linarith
      filter_upwards [Metric.ball_mem_nhds (wrap z.1, wrap z.2) hδ] with y hy
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hy
      apply hsupp
      rcases h with h1 | h2
      · left
        have := abs_sub_abs_le_abs_sub (wrap z.1) y.1
        have hcomm : |wrap z.1 - y.1| = |y.1 - wrap z.1| := abs_sub_comm _ _
        linarith [hy.1]
      · right
        have := abs_sub_abs_le_abs_sub (wrap z.2) y.2
        have hcomm : |wrap z.2 - y.2| = |y.2 - wrap z.2| := abs_sub_comm _ _
        linarith [hy.2]
    rw [(hev1.iteratedFDeriv ℝ k).eq_of_nhds, (hev2.iteratedFDeriv ℝ k).eq_of_nhds]
    simp

theorem periodize_smoothTendsto {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} {R : ℝ} (hR : R < π)
    (hsn : ∀ n, ∀ z : ℝ × ℝ, R < |z.1| ∨ R < |z.2| → fn n z = 0)
    (hs : ∀ z : ℝ × ℝ, R < |z.1| ∨ R < |z.2| → f z = 0)
    (ht : SmoothTendsto fn f) :
    SmoothTendsto (fun n => periodize (fn n)) (periodize f) := by
  intro k ε hε
  obtain ⟨N, hN⟩ := ht k ε hε
  refine ⟨N, fun n hn z => ?_⟩
  rw [iteratedFDeriv_periodize hR (hsn n), iteratedFDeriv_periodize hR hs]
  exact hN n hn (wrap z.1, wrap z.2)

/-! ### Boundedness of derivatives of a smooth periodic function -/

theorem periodic2_iteratedFDeriv_bound {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hper : Periodic2 f) (k : ℕ) : ∃ B : ℝ, ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ B := by
  have hcont : Continuous (iteratedFDeriv ℝ k f) := hf.continuous_iteratedFDeriv (mod_cast le_top)
  obtain ⟨B, hB⟩ := isCompact_cell.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨B, fun z => ?_⟩
  set m₁ : ℤ := round (z.1 / (2 * π))
  set m₂ : ℤ := round (z.2 / (2 * π))
  set c : ℝ × ℝ := (2 * π * (m₁ : ℝ), 2 * π * (m₂ : ℝ))
  set w : ℝ × ℝ := (wrap z.1, wrap z.2)
  have hwcell : w ∈ cell :=
    ⟨abs_le.1 (abs_wrap_le_pi z.1), abs_le.1 (abs_wrap_le_pi z.2)⟩
  have hshift : (fun y : ℝ × ℝ => f (y - c)) = f := by
    funext y
    have h1 : ∀ b, Function.Periodic (fun a => f (a, b)) (2 * π) := fun b a => (hper a b).1
    have h2 : ∀ a, Function.Periodic (fun b => f (a, b)) (2 * π) := fun a b => (hper a b).2
    have e1 := (h1 (y.2 + ((-m₂ : ℤ) : ℝ) * (2 * π))).int_mul (-m₁) y.1
    have e2 := (h2 y.1).int_mul (-m₂) y.2
    have eq1 : y - c = (y.1 + ((-m₁ : ℤ) : ℝ) * (2 * π), y.2 + ((-m₂ : ℤ) : ℝ) * (2 * π)) := by
      ext <;> simp [c] <;> ring
    rw [eq1, e1, e2]
  have heq : iteratedFDeriv ℝ k f z = iteratedFDeriv ℝ k f w := by
    have h1 := iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := f) (n := k) (a := c) (x := z)
    rw [hshift] at h1
    have h2 : z - c = w := by ext <;> simp [w, c, wrap, m₁, m₂]
    rw [h2] at h1
    exact h1
  rw [heq]
  exact hB w hwcell

/-! ### Fixed rescaled cutoff for `params_valid.nonempty` -/

/-- The unscaled cutoff `q₀(z) = ϱ(z₁) ϱ(z₂)`. -/
def baseCutoff (ϱ : GevreyBump) (z : ℝ × ℝ) : ℝ := ϱ.toFun z.1 * ϱ.toFun z.2

theorem baseCutoff_contDiff (ϱ : GevreyBump) : ContDiff ℝ ∞ (baseCutoff ϱ) :=
  (ϱ.smooth.comp contDiff_fst).mul (ϱ.smooth.comp contDiff_snd)

theorem baseCutoff_bound (ϱ : GevreyBump) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖iteratedFDeriv ℝ k (baseCutoff ϱ) z‖ ≤ B := by
  have hcont : Continuous (iteratedFDeriv ℝ k (baseCutoff ϱ)) :=
    (baseCutoff_contDiff ϱ).continuous_iteratedFDeriv (mod_cast le_top)
  obtain ⟨r, hr1, hr0⟩ := ϱ.support
  have hcomp : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun z => ?_⟩
  by_cases hz : |z.1| ≤ 1 ∧ |z.2| ≤ 1
  · exact (hB z ⟨abs_le.1 hz.1, abs_le.1 hz.2⟩).trans (le_max_left _ _)
  · rw [not_and_or, not_le, not_le] at hz
    have hev : baseCutoff ϱ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      have hδ : 0 < (1 - r) / 2 := by linarith
      filter_upwards [Metric.ball_mem_nhds z hδ] with y hy
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hy
      rcases hz with h1 | h2
      · have : r ≤ |y.1| := by
          have := abs_sub_abs_le_abs_sub z.1 y.1
          have hcomm : |z.1 - y.1| = |y.1 - z.1| := abs_sub_comm _ _
          linarith [hy.1]
        simp [baseCutoff, hr0 y.1 this]
      · have : r ≤ |y.2| := by
          have := abs_sub_abs_le_abs_sub z.2 y.2
          have hcomm : |z.2 - y.2| = |y.2 - z.2| := abs_sub_comm _ _
          linarith [hy.2]
        simp [baseCutoff, hr0 y.2 this]
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
    simp

/-- The fixed cutoff bounds `Bcut₀ ϱ` (independent of `W`). -/
def baseCutoffBound (ϱ : GevreyBump) (k : ℕ) : ℝ :=
  Classical.choose (baseCutoff_bound ϱ k)

theorem baseCutoffBound_spec (ϱ : GevreyBump) (k : ℕ) :
    0 ≤ baseCutoffBound ϱ k ∧ ∀ z, ‖iteratedFDeriv ℝ k (baseCutoff ϱ) z‖ ≤ baseCutoffBound ϱ k :=
  Classical.choose_spec (baseCutoff_bound ϱ k)

/-- Rescaled periodic cutoff `z ↦ periodize (fun u => baseCutoff ϱ (w⁻¹ • u)) z`. -/
def rescaledCutoff (ϱ : GevreyBump) (w : ℝ) : ℝ × ℝ → ℝ :=
  periodize (fun u => baseCutoff ϱ (w⁻¹ • u))

theorem rescaledCutoff_stripShape (ϱ : GevreyBump) {w rad wid core : ℝ} {bnd : ℕ → ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) (hrad : 2 * w ≤ rad) (hwid : w ≤ wid) (hcore : core ≤ w / 2)
    (hbnd : ∀ k, baseCutoffBound ϱ k / w ^ k ≤ bnd k) :
    StripShape rad wid core bnd (rescaledCutoff ϱ w) := by
  obtain ⟨r, hr1, hr0⟩ := ϱ.support
  set f : ℝ × ℝ → ℝ := fun u => baseCutoff ϱ (w⁻¹ • u)
  have hsupp : ∀ z : ℝ × ℝ, w < |z.1| ∨ w < |z.2| → f z = 0 := by
    intro z hz
    simp only [f, baseCutoff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rcases hz with h1 | h2
    · have : r ≤ |w⁻¹ * z.1| := by
        rw [abs_mul, abs_inv, abs_of_pos hw, inv_mul_eq_div, le_div_iff₀ hw]
        nlinarith
      simp [hr0 _ this]
    · have : r ≤ |w⁻¹ * z.2| := by
        rw [abs_mul, abs_inv, abs_of_pos hw, inv_mul_eq_div, le_div_iff₀ hw]
        nlinarith
      simp [hr0 _ this]
  have hwpi : w < π := lt_of_le_of_lt hw1 (by linarith [pi_gt_three])
  have hf_sm : ContDiff ℝ ∞ f :=
    (baseCutoff_contDiff ϱ).comp (contDiff_id.const_smul w⁻¹)
  have hf_even : ∀ u, f (-u) = f u := by
    intro u
    simp [f, baseCutoff, ϱ.even]
  refine ⟨periodize_contDiff hwpi hsupp hf_sm, periodize_periodic f,
    periodize_even hwpi hsupp hf_even, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    simp only [rescaledCutoff, periodize, baseCutoff]
    have h1 := ϱ.range (w⁻¹ • (wrap z.1, wrap z.2)).1
    have h2 := ϱ.range (w⁻¹ • (wrap z.1, wrap z.2)).2
    exact ⟨mul_nonneg h1.1 h2.1, by nlinarith⟩
  · intro z h1 h2 hfar
    rw [rescaledCutoff, periodize_eq_self_of_abs_le_pi hwpi hsupp h1 h2]
    apply hsupp
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    have hsq : z.1 ^ 2 + z.2 ^ 2 ≤ 2 * w ^ 2 := by
      have e1 : z.1 ^ 2 ≤ w ^ 2 := by
        rw [← sq_abs z.1]; exact pow_le_pow_left₀ (abs_nonneg _) hcon.1 2
      have e2 : z.2 ^ 2 ≤ w ^ 2 := by
        rw [← sq_abs z.2]; exact pow_le_pow_left₀ (abs_nonneg _) hcon.2 2
      linarith
    have hrt : √(z.1 ^ 2 + z.2 ^ 2) ≤ 2 * w := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by nlinarith⟩
    linarith
  · intro z h1 h2 hstrip
    rw [rescaledCutoff, periodize_eq_self_of_abs_le_pi hwpi hsupp h1 h2]
    simp only [f, baseCutoff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have : r ≤ |w⁻¹ * z.2| := by
      rw [abs_mul, abs_inv, abs_of_pos hw, inv_mul_eq_div, le_div_iff₀ hw]
      nlinarith
    simp [hr0 _ this]
  · intro z hc
    have hz1 : |z.1| ≤ core := (Real.abs_le_sqrt (by nlinarith [sq_nonneg z.2])).trans hc
    have hz2 : |z.2| ≤ core := (Real.abs_le_sqrt (by nlinarith [sq_nonneg z.1])).trans hc
    have h1 : |z.1| ≤ π := by linarith
    have h2 : |z.2| ≤ π := by linarith
    rw [rescaledCutoff, periodize_eq_self_of_abs_le_pi hwpi hsupp h1 h2]
    simp only [f, baseCutoff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have ha1 : |w⁻¹ * z.1| ≤ 1 / 2 := by
      rw [abs_mul, abs_inv, abs_of_pos hw, inv_mul_eq_div, div_le_iff₀ hw]; linarith
    have ha2 : |w⁻¹ * z.2| ≤ 1 / 2 := by
      rw [abs_mul, abs_inv, abs_of_pos hw, inv_mul_eq_div, div_le_iff₀ hw]; linarith
    rw [ϱ.one _ ha1, ϱ.one _ ha2, mul_one]
  · intro k z
    rw [rescaledCutoff, iteratedFDeriv_periodize hwpi hsupp k z]
    set u : ℝ × ℝ := (wrap z.1, wrap z.2)
    have hlin : f = baseCutoff ϱ ∘ (w⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
      funext y; simp [f]
    rw [hlin, ContinuousLinearMap.iteratedFDeriv_comp_right
      (w⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) (baseCutoff_contDiff ϱ) u (mod_cast le_top)]
    have hnorm : ‖(iteratedFDeriv ℝ k (baseCutoff ϱ) ((w⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) u)).compContinuousLinearMap
        (fun _ => w⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ))‖ ≤
        ‖iteratedFDeriv ℝ k (baseCutoff ϱ) (w⁻¹ • u)‖ * ∏ _i : Fin k, ‖w⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    refine hnorm.trans ?_
    have hclm : ‖w⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ = w⁻¹ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw, ContinuousLinearMap.norm_id, mul_one]
    simp only [hclm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hbd := (baseCutoffBound_spec ϱ k).2 (w⁻¹ • u)
    calc ‖iteratedFDeriv ℝ k (baseCutoff ϱ) (w⁻¹ • u)‖ * (w⁻¹) ^ k
        ≤ baseCutoffBound ϱ k * (w⁻¹) ^ k :=
          mul_le_mul_of_nonneg_right hbd (by positivity)
      _ = baseCutoffBound ϱ k / w ^ k := by rw [inv_pow, div_eq_mul_inv]
      _ ≤ bnd k := hbnd k

end SQG
