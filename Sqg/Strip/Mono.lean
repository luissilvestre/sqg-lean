/-
`sqg.tex`, Sections 2 and 13: how the constants of the wave are shared by
Propositions 2.1 and 2.2.

The structure `WaveConsts` bundles the constants `c, C` of (e:matrixwave), the shear `β₀`
and the small number `γ`. The two propositions are proved with two different shear
profiles, so each proof produces its own constants. This file proves, for real, that the
DRAFT statements `FirstStripProp` and `OneStripProp` of `Sqg/Skeleton/Strip.lean` are
monotone in `c` (decreasing) and `C` (increasing), which is what allows the two sets of
constants to be merged in `Sqg/Strip/Finish.lean`.

They are **not** monotone in `γ`: the plateau `|Y| ≤ 4γ` gets weaker as `γ` decreases but
the drift bound `≤ γ/4` in (e:drift) gets stronger. Hence the nodes of `Finish.lean` are
stated for every sufficiently small `γ`.
-/
import Sqg.Skeleton.Strip

open Real Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace SQG

/-- The amplitude `r(s)` is nonnegative. -/
theorem Level.r_nonneg (lv : Level) (lamf s : ℝ) : 0 ≤ lv.r lamf s := by
  unfold Level.r
  exact div_nonneg (exp_pos _).le (by positivity)

/-- (e:matrixwave) and the bound on `∂_s A` are monotone in the constants. -/
theorem WaveHyp.mono {W W' : WaveConsts} {τ : ℝ} {n₀ : ℕ} {lv : Level} {lamf : ℝ}
    {sfun : ℝ → ℝ} {A : ℝ → Mat2} (hc : W'.c ≤ W.c) (hC : W.C ≤ W'.C)
    (hβ : W'.beta0 = W.beta0) (h : WaveHyp W τ n₀ lv lamf sfun A) :
    WaveHyp W' τ n₀ lv lamf sfun A := by
  refine ⟨h.cont, h.trace, ?_, ?_, ?_⟩
  · intro t ht hs
    rw [hβ]
    exact h.early t ht hs
  · intro t ht hs
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h.wave t ht hs
    have hr := lv.r_nonneg lamf (sfun t)
    have e1 : W.C * lv.r lamf (sfun t) ≤ W'.C * lv.r lamf (sfun t) :=
      mul_le_mul_of_nonneg_right hC hr
    have e2 : W'.c * lv.r lamf (sfun t) ≤ W.c * lv.r lamf (sfun t) :=
      mul_le_mul_of_nonneg_right hc hr
    exact ⟨⟨hc.trans h1, h2.trans hC⟩, by linarith, by linarith, by linarith⟩
  · intro t₁ h₁ t₂ h₂ hs₁ hs₂
    refine (h.lip t₁ h₁ t₂ h₂ hs₁ hs₂).trans ?_
    have hL : (0 : ℝ) ≤ lv.L ^ 22 := by positivity
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC hL) (abs_nonneg _)

/-- The lower index `n₀` in `WaveHyp.early` can be decreased when `Q ≥ 1`. -/
theorem WaveHyp.mono_index {W : WaveConsts} {τ : ℝ} {n₀ n₁ : ℕ} {lv : Level} {lamf : ℝ}
    {sfun : ℝ → ℝ} {A : ℝ → Mat2} (hQ : 1 ≤ lv.Q) (hn : n₁ ≤ n₀)
    (h : WaveHyp W τ n₀ lv lamf sfun A) : WaveHyp W τ n₁ lv lamf sfun A := by
  refine ⟨h.cont, h.trace, ?_, h.wave, h.lip⟩
  intro t ht hs
  refine (h.early t ht hs).trans ?_
  have h0 : (0 : ℝ) < lv.Q ^ n₁ := by positivity
  exact inv_anti₀ h0 (pow_le_pow_right₀ hQ hn)

/-- The time range of the Lipschitz bound in `WaveHyp` shrinks with `τ`. -/
theorem WaveHyp.mono_tau {W : WaveConsts} {τ τ' : ℝ} {n₀ : ℕ} {lv : Level} {lamf : ℝ}
    {sfun : ℝ → ℝ} {A : ℝ → Mat2} (hτ : τ' ≤ τ)
    (h : WaveHyp W τ n₀ lv lamf sfun A) : WaveHyp W τ' n₀ lv lamf sfun A := by
  refine ⟨h.cont, h.trace, h.early, h.wave, ?_⟩
  intro t₁ h₁ t₂ h₂ hs₁ hs₂
  have hL : (0 : ℝ) ≤ lv.L ^ 12 := by positivity
  have key : -2 * τ * lv.L ^ 12 ≤ -2 * τ' * lv.L ^ 12 := by nlinarith
  exact h.lip t₁ h₁ t₂ h₂ (key.trans hs₁) (key.trans hs₂)

/-- The conclusions of Proposition 2.2 are monotone in the constants `c, C`. -/
theorem FirstStripSolution.mono {W W' : WaveConsts} {L1 a₁ : ℝ} {q0 : ℝ × ℝ → ℝ}
    {V : ℝ → ℝ × ℝ → ℝ × ℝ} {W1 : ℝ → ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hc : W'.c ≤ W.c) (hC : W.C ≤ W'.C) (hβ : W'.beta0 = W.beta0)
    (hγ : W'.gamma = W.gamma) (h : FirstStripSolution W L1 a₁ q0 V W1 u) :
    FirstStripSolution W' L1 a₁ q0 V W1 u where
  c1 := h.c1
  periodic := h.periodic
  init := h.init
  vel := h.vel
  eqn := h.eqn
  grad := h.grad
  even := h.even
  range := h.range
  plateau := by rw [hγ]; exact h.plateau
  drift := by rw [hγ]; exact h.drift
  wave := fun n₀ => (h.wave n₀).mono hc hC hβ

/-- **Proposition 2.2 is monotone in the constants `c, C`** (same `β₀` and `γ`). -/
theorem FirstStripProp.mono {W W' : WaveConsts} (hc : W'.c ≤ W.c) (hC : W.C ≤ W'.C)
    (hβ : W'.beta0 = W.beta0) (hγ : W'.gamma = W.gamma) (h : FirstStripProp W) :
    FirstStripProp W' := by
  intro c₁ Cs hc₁
  obtain ⟨L₀, hL₀⟩ := h c₁ Cs hc₁
  refine ⟨L₀, fun L1 hL1 => ?_⟩
  obtain ⟨a₁, q0, sol, vel, ha, hq1, hq2, hq3, hq4, hq5, hsol, hcont⟩ := hL₀ L1 hL1
  refine ⟨a₁, q0, sol, vel, ⟨hc.trans ha.1, ha.2.trans hC⟩, hq1, hq2, hq3, hq4, ?_, ?_, hcont⟩
  · rw [hγ]; exact hq5
  · intro V hV hb
    exact (hsol V hV hb).mono hc hC hβ hγ

/-- The conclusions of Proposition 2.1 are monotone in the constants `c, C`. -/
theorem StripOutput.Good.mono {ϱ : GevreyBump} {W W' : WaveConsts} {τ : ℝ} {m : ℕ}
    {Ci Bi : ℕ → ℝ} {lamf : ℝ} {lv : Level} {h : StripInput} {o : StripOutput}
    (hc : W'.c ≤ W.c) (hC : W.C ≤ W'.C) (hβ : W'.beta0 = W.beta0)
    (hγ : W'.gamma = W.gamma) (hg : o.Good ϱ W τ m Ci Bi lamf lv h) :
    o.Good ϱ W' τ m Ci Bi lamf lv h where
  even := hg.even
  meas := hg.meas
  range_all := hg.range_all
  plateau := by rw [hγ]; exact hg.plateau
  vanish := hg.vanish
  grad := hg.grad
  cont := hg.cont
  pieces := hg.pieces
  drift := by rw [hγ]; exact hg.drift
  q0_smooth := hg.q0_smooth
  q0_even := hg.q0_even
  q0_range := hg.q0_range
  q0_support := hg.q0_support
  q0_strip := hg.q0_strip
  q0_one := by rw [hγ]; exact hg.q0_one
  q0_match := hg.q0_match
  q0_bounds := hg.q0_bounds
  q0_bounds_all := hg.q0_bounds_all
  wave := hg.wave.mono hc hC hβ

/-- **Proposition 2.1 is monotone in the constants `c, C`** (same `β₀` and `γ`). -/
theorem OneStripProp.mono {ϱ : GevreyBump} {W W' : WaveConsts} (hc : W'.c ≤ W.c)
    (hC : W.C ≤ W'.C) (hβ : W'.beta0 = W.beta0) (hγ : W'.gamma = W.gamma)
    (h : OneStripProp ϱ W) : OneStripProp ϱ W' := by
  obtain ⟨lamf, hlam, h⟩ := h
  refine ⟨lamf, fun L => ⟨hc.trans (hlam L).1, (hlam L).2.trans hC⟩, ?_⟩
  intro K τ c₁ CV hτ hτ1 hc₁ hCV
  obtain ⟨Ci, L₀, h⟩ := h K τ c₁ CV hτ hτ1 hc₁ hCV
  refine ⟨Ci, L₀, fun m => ?_⟩
  obtain ⟨Lm, h⟩ := h m
  refine ⟨Lm, fun L1 j hL1 hj hLm => ?_⟩
  obtain ⟨Bi, h⟩ := h L1 j hL1 hj hLm
  refine ⟨Bi, fun 𝒦 hadm hcpt => ?_⟩
  obtain ⟨sol, hgood, hcont⟩ := h 𝒦 hadm hcpt
  exact ⟨sol, fun h' hh' => (hgood h' hh').mono hc hC hβ hγ, hcont⟩

end SQG
