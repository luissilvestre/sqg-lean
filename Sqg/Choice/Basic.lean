/-
`sqg.tex`, Sections 2–5: notation shared by the skeleton of Sections 4 and 5.2–5.4.

* the action of a matrix on a point, the chart `(X, Y) ↦ z = δ O (X, Y)ᵗ` of (e:coords);
* `velOf f = 𝒰 f`, the cut-off `ψ_r` and the measured matrix `M^o = D𝒰(ψ_r P)(0)` of (e:measured);
* periodization of a function supported near the origin;
* the notions of convergence used for the continuity of the map of Section 5.3;
* small proved lemmas: the triangle inequality for `frob`, dependent choice.

Everything here is elementary. Nodes (statements with `sorry`) are marked **Node**.
-/
import Sqg.Skeleton.Solutions
import Sqg.Skeleton.DataSet
import Sqg.Torus.Kernel

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG

/-! ### The norm `frob` -/

theorem frob_nonneg' (A : Mat2) : 0 ≤ frob A := Real.sqrt_nonneg _

/-- The triangle inequality for the Euclidean norm of the entries. -/
theorem frob_add_le' (A B : Mat2) : frob (A + B) ≤ frob A + frob B := by
  unfold frob
  set a := A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2 with ha
  set b := B 0 0 ^ 2 + B 0 1 ^ 2 + B 1 0 ^ 2 + B 1 1 ^ 2 with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hcs : A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 1 0 * B 1 0 + A 1 1 * B 1 1 ≤ √a * √b := by
    rw [← Real.sqrt_mul ha0]
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    rw [ha, hb]
    nlinarith [sq_nonneg (A 0 0 * B 0 1 - A 0 1 * B 0 0), sq_nonneg (A 0 0 * B 1 0 - A 1 0 * B 0 0),
      sq_nonneg (A 0 0 * B 1 1 - A 1 1 * B 0 0), sq_nonneg (A 0 1 * B 1 0 - A 1 0 * B 0 1),
      sq_nonneg (A 0 1 * B 1 1 - A 1 1 * B 0 1), sq_nonneg (A 1 0 * B 1 1 - A 1 1 * B 1 0)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have e1 : √a ^ 2 = a := Real.sq_sqrt ha0
  have e2 : √b ^ 2 = b := Real.sq_sqrt hb0
  simp only [Matrix.add_apply]
  nlinarith

theorem frob_neg' (A : Mat2) : frob (-A) = frob A := by
  unfold frob
  simp only [Matrix.neg_apply, neg_sq]

theorem frob_sub_le' (A B : Mat2) : frob (A - B) ≤ frob A + frob B := by
  rw [sub_eq_add_neg]
  exact (frob_add_le' A (-B)).trans (by rw [frob_neg'])

/-- Lipschitz bounds add up under subtraction. -/
theorem MatLipOn.sub' {f g : ℝ → Mat2} {K₁ K₂ a b : ℝ} (hf : MatLipOn f K₁ a b)
    (hg : MatLipOn g K₂ a b) : MatLipOn (fun t => f t - g t) (K₁ + K₂) a b := by
  intro t₁ h₁ t₂ h₂
  have e : f t₁ - g t₁ - (f t₂ - g t₂) = (f t₁ - f t₂) - (g t₁ - g t₂) := by abel
  rw [e, add_mul]
  exact (frob_sub_le' _ _).trans (add_le_add (hf t₁ h₁ t₂ h₂) (hg t₁ h₁ t₂ h₂))

theorem MatTendstoUniformly.add' {T : ℝ} {An Bn : ℕ → ℝ → Mat2} {A B : ℝ → Mat2}
    (hA : MatTendstoUniformly T An A) (hB : MatTendstoUniformly T Bn B) :
    MatTendstoUniformly T (fun n t => An n t + Bn n t) (fun t => A t + B t) := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := hA (ε / 2) (by positivity)
  obtain ⟨N₂, h₂⟩ := hB (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn t ht => ?_⟩
  have e : An n t + Bn n t - (A t + B t) = (An n t - A t) + (Bn n t - B t) := by abel
  rw [e]
  have := add_le_add (h₁ n (le_trans (le_max_left _ _) hn) t ht)
    (h₂ n (le_trans (le_max_right _ _) hn) t ht)
  exact (frob_add_le' _ _).trans (by linarith)

theorem MatTendstoUniformly.sub' {T : ℝ} {An Bn : ℕ → ℝ → Mat2} {A B : ℝ → Mat2}
    (hA : MatTendstoUniformly T An A) (hB : MatTendstoUniformly T Bn B) :
    MatTendstoUniformly T (fun n t => An n t - Bn n t) (fun t => A t - B t) := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := hA (ε / 2) (by positivity)
  obtain ⟨N₂, h₂⟩ := hB (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn t ht => ?_⟩
  have e : An n t - Bn n t - (A t - B t) = (An n t - A t) - (Bn n t - B t) := by abel
  rw [e]
  have := add_le_add (h₁ n (le_trans (le_max_left _ _) hn) t ht)
    (h₂ n (le_trans (le_max_right _ _) hn) t ht)
  exact (frob_sub_le' _ _).trans (by linarith)

/-! ### Monotonicity of (e:matrixwave) in `τ` and in the power of `1/Q`

(The same two lemmas are proved in `Sqg/Strip/Mono.lean`; they are repeated here under primed
names so that this folder does not depend on that one.) -/

theorem WaveHyp.mono_index' {W : WaveConsts} {τ : ℝ} {n₀ n₁ : ℕ} {lv : Level} {lamf : ℝ}
    {sfun : ℝ → ℝ} {A : ℝ → Mat2} (hQ : 1 ≤ lv.Q) (hn : n₁ ≤ n₀)
    (h : WaveHyp W τ n₀ lv lamf sfun A) : WaveHyp W τ n₁ lv lamf sfun A := by
  refine ⟨h.cont, h.trace, ?_, h.wave, h.lip⟩
  intro t ht hs
  refine (h.early t ht hs).trans ?_
  have h0 : (0 : ℝ) < lv.Q ^ n₁ := by positivity
  exact inv_anti₀ h0 (pow_le_pow_right₀ hQ hn)

theorem WaveHyp.mono_tau' {W : WaveConsts} {τ τ' : ℝ} {n₀ : ℕ} {lv : Level} {lamf : ℝ}
    {sfun : ℝ → ℝ} {A : ℝ → Mat2} (hτ : τ' ≤ τ)
    (h : WaveHyp W τ n₀ lv lamf sfun A) : WaveHyp W τ' n₀ lv lamf sfun A := by
  refine ⟨h.cont, h.trace, h.early, h.wave, ?_⟩
  intro t₁ h₁ t₂ h₂ hs₁ hs₂
  have hL : (0 : ℝ) ≤ lv.L ^ 12 := by positivity
  have key : -2 * τ * lv.L ^ 12 ≤ -2 * τ' * lv.L ^ 12 := by nlinarith
  exact h.lip t₁ h₁ t₂ h₂ (key.trans hs₁) (key.trans hs₂)

/-! ### Matrices acting on points; the chart (e:coords) -/

/-- The action of a `2 × 2` matrix on a point of the plane. -/
def mulP (A : Mat2) (p : ℝ × ℝ) : ℝ × ℝ :=
  (A 0 0 * p.1 + A 0 1 * p.2, A 1 0 * p.1 + A 1 1 * p.2)

namespace Level

variable (lv : Level) (F : ℝ → Mat2) (t : ℝ)

/-- `D_* = D^{100}`, (e:boxes). -/
def Dstar : ℝ := lv.D ^ 100

/-- The chart (e:coords) at time `t`: `(X, Y) ↦ z = δ O (X, Y)ᵗ`. -/
def chart (p : ℝ × ℝ) : ℝ × ℝ := lv.delta F t • mulP (Frame.O F t) p

/-- The inverse of the chart: `z ↦ (X, Y) = Oᵗ z / δ`. -/
def chartInv (z : ℝ × ℝ) : ℝ × ℝ := (lv.delta F t)⁻¹ • mulP (Frame.O F t).transpose z

/-- A velocity `u` in the physical variables, written in the frame and the variables `(X, Y)`,
without the division by `δ`: `p ↦ Oᵗ u(δ O p)`. -/
def frameV (u : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  mulP (Frame.O F t).transpose (u (lv.chart F t p))

/-- The rectangle `Ω_ξ(t)` of (e:rect) as a set of points `z` of the physical plane. -/
def OmegaPhys (ξ : ℝ) : Set (ℝ × ℝ) := {z | lv.chartInv F t z ∈ lv.OmegaXY F ξ t}

end Level

/-! ### The velocity operator as a function -/

open Classical in
/-- `𝒰 f`: the velocity of the scalar `f` (zero if `f` has no velocity in the sense of
`IsSQGVelocity`; every smooth periodic `f` has one, by `exists_velocity`). -/
def velOf (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ × ℝ :=
  if h : ∃ u, IsSQGVelocity f u then h.choose else 0

theorem velOf_eq {f : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ} (h : IsSQGVelocity f u) : velOf f = u := by
  have hex : ∃ u, IsSQGVelocity f u := ⟨u, h⟩
  unfold velOf
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.unique h

theorem velOf_spec {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic2 f) :
    IsSQGVelocity f (velOf f) := by
  obtain ⟨u, -, hu⟩ := exists_velocity hf hper
  rw [velOf_eq hu]
  exact hu

/-! ### Periodization and the cut-off at the origin -/

/-- The representative of `s` modulo `2π` nearest to zero. -/
def wrap (s : ℝ) : ℝ := s - 2 * π * round (s / (2 * π))

/-- The periodic function which agrees on the period square with a function supported
near the origin. -/
def periodize (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := f (wrap z.1, wrap z.2)

/-- The square of the distance to zero on the torus. -/
def tdist2 (z : ℝ × ℝ) : ℝ := wrap z.1 ^ 2 + wrap z.2 ^ 2

/-- The cut-off `ψ` of (e:measured) with radius `r`: "a fixed smooth radial cutoff rescaled to
vanish on `B_{r/2}` and equal one off `B_r`, with values in `[0, 1]`", made periodic. -/
def cutoffAt (ϱ : GevreyBump) (r : ℝ) (z : ℝ × ℝ) : ℝ := 1 - ϱ.toFun (tdist2 z / r ^ 2)

lemma wrap_add_two_pi (s : ℝ) : wrap (s + 2 * π) = wrap s := by
  unfold wrap
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have hdiv : (s + 2 * π) / (2 * π) = s / (2 * π) + 1 := by
    rw [add_div, div_self hpi]
  rw [hdiv, show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, round_add_intCast]
  push_cast
  ring

lemma abs_wrap_le_pi (s : ℝ) : |wrap s| ≤ π := by
  unfold wrap
  have h := abs_sub_round (s / (2 * π))
  have e : s - 2 * π * (round (s / (2 * π)) : ℝ) =
      2 * π * (s / (2 * π) - (round (s / (2 * π)) : ℝ)) := by
    have hpi : (2 * π : ℝ) ≠ 0 := by positivity
    field_simp
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  nlinarith [pi_pos]

lemma round_eq_of_abs_sub_lt_half {x : ℝ} {k : ℤ} (h : |x - k| < 1 / 2) : round x = k := by
  have h1 := abs_sub_round x
  have h2 : |((round x - k : ℤ) : ℝ)| < 1 := by
    have e : ((round x - k : ℤ) : ℝ) = (x - k) - (x - round x) := by push_cast; ring
    rw [e]
    exact (abs_sub _ _).trans_lt (by linarith)
  have h3 : |round x - k| < 1 := by exact_mod_cast h2
  rw [abs_lt] at h3
  omega

lemma wrap_eq_sub_of_abs_sub_lt_pi {s : ℝ} {k : ℤ} (h : |s - 2 * π * k| < π) :
    wrap s = s - 2 * π * k := by
  unfold wrap
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hdiv : |s / (2 * π) - k| < 1 / 2 := by
    have e : s / (2 * π) - k = (s - 2 * π * k) / (2 * π) := by field_simp
    rw [e, abs_div, abs_of_pos hpi, div_lt_iff₀ hpi]
    linarith
  rw [round_eq_of_abs_sub_lt_half hdiv]

lemma wrap_eq_self {s : ℝ} (hs : |s| < π) : wrap s = s := by
  have h := wrap_eq_sub_of_abs_sub_lt_pi (s := s) (k := 0) (by simpa using hs)
  simpa using h

/-- For `0 < r ≤ 1` the function `cutoffAt ϱ r` is a cut-off in the
sense of `IsCutoffAtZero`. It vanishes for `|z| ≤ r/2`, because `ϱ = 1` on `[-1/2, 1/2]`, and
it is smooth because `ϱ(|z|²/r²)` is supported in `|z| < r ≤ 1 < π`, away from the points where
`wrap` is discontinuous. -/
theorem cutoffAt_isCutoff (ϱ : GevreyBump) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    IsCutoffAtZero (cutoffAt ϱ r) := by
  have hpi : (3 : ℝ) < π := pi_gt_three
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- smoothness
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases h1 : |wrap z.1| ≤ 3 / 2 ∧ |wrap z.2| ≤ 3 / 2
    · set k1 : ℤ := round (z.1 / (2 * π))
      set k2 : ℤ := round (z.2 / (2 * π))
      have hloc : cutoffAt ϱ r =ᶠ[𝓝 z]
          fun w => 1 - ϱ.toFun (((w.1 - 2 * π * k1) ^ 2 + (w.2 - 2 * π * k2) ^ 2) / r ^ 2) := by
        have hmem : Metric.ball z (1 / 2) ∈ 𝓝 z := Metric.ball_mem_nhds z (by norm_num)
        filter_upwards [hmem] with w hw
        rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def] at hw
        have hw1 : |w.1 - z.1| < 1 / 2 := (le_max_left _ _).trans_lt hw
        have hw2 : |w.2 - z.2| < 1 / 2 := (le_max_right _ _).trans_lt hw
        have hwa1 : |w.1 - 2 * π * k1| < π := by
          have : w.1 - 2 * π * k1 = (w.1 - z.1) + wrap z.1 := by unfold wrap; ring
          rw [this]
          exact (abs_add_le _ _).trans_lt (by linarith [h1.1])
        have hwa2 : |w.2 - 2 * π * k2| < π := by
          have : w.2 - 2 * π * k2 = (w.2 - z.2) + wrap z.2 := by unfold wrap; ring
          rw [this]
          exact (abs_add_le _ _).trans_lt (by linarith [h1.2])
        simp only [cutoffAt, tdist2, wrap_eq_sub_of_abs_sub_lt_pi hwa1,
          wrap_eq_sub_of_abs_sub_lt_pi hwa2]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hloc
      have hpoly : ContDiff ℝ ∞
          (fun w : ℝ × ℝ => ((w.1 - 2 * π * k1) ^ 2 + (w.2 - 2 * π * k2) ^ 2) / r ^ 2) :=
        ((((contDiff_fst.sub contDiff_const).pow 2).add
          ((contDiff_snd.sub contDiff_const).pow 2)).div_const (r ^ 2))
      exact (contDiff_const.sub (ϱ.smooth.comp hpoly)).contDiffAt
    · -- away from the support of ϱ, cutoffAt ϱ r = 1 locally
      obtain ⟨rsupp, hrsupp, hsupp⟩ := ϱ.support
      have hfar : 3 / 2 < |wrap z.1| ∨ 3 / 2 < |wrap z.2| := by
        by_contra hcon
        push Not at hcon
        exact h1 hcon
      have hstep : ∀ {x t : ℝ}, 3 / 2 < |wrap x| → |t - x| < 1 / 4 → 1 < |wrap t| := by
        intro x t hx ht
        by_contra hle
        push Not at hle
        set m : ℤ := round (t / (2 * π))
        have htm : |t - 2 * π * m| ≤ 1 := hle
        have hxm : |x - 2 * π * m| < π := by
          have : x - 2 * π * m = (x - t) + (t - 2 * π * m) := by ring
          rw [this]
          have hxt : |x - t| < 1 / 4 := by rwa [abs_sub_comm]
          exact (abs_add_le _ _).trans_lt (by linarith)
        have hwx : wrap x = x - 2 * π * m := wrap_eq_sub_of_abs_sub_lt_pi hxm
        have : |x - 2 * π * m| < 5 / 4 := by
          have : x - 2 * π * m = (x - t) + (t - 2 * π * m) := by ring
          rw [this]
          have hxt : |x - t| < 1 / 4 := by rwa [abs_sub_comm]
          exact (abs_add_le _ _).trans_lt (by linarith)
        rw [hwx] at hx
        linarith
      have hloc : cutoffAt ϱ r =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
        have hmem : Metric.ball z (1 / 4) ∈ 𝓝 z := Metric.ball_mem_nhds z (by norm_num)
        filter_upwards [hmem] with w hw
        rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def] at hw
        have hw1 : |w.1 - z.1| < 1 / 4 := (le_max_left _ _).trans_lt hw
        have hw2 : |w.2 - z.2| < 1 / 4 := (le_max_right _ _).trans_lt hw
        have htd : 1 < tdist2 w := by
          unfold tdist2
          rcases hfar with hfx | hfy
          · have hgt := hstep hfx hw1
            have hsq : 1 < wrap w.1 ^ 2 := by
              rw [← sq_abs]
              nlinarith [abs_nonneg (wrap w.1)]
            nlinarith [sq_nonneg (wrap w.2)]
          · have hgt := hstep hfy hw2
            have hsq : 1 < wrap w.2 ^ 2 := by
              rw [← sq_abs]
              nlinarith [abs_nonneg (wrap w.2)]
            nlinarith [sq_nonneg (wrap w.1)]
        have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
        have hr2_le : r ^ 2 ≤ 1 := by nlinarith
        have hdiv : rsupp ≤ |tdist2 w / r ^ 2| := by
          rw [abs_of_pos (div_pos (by linarith) hr2)]
          have : 1 ≤ tdist2 w / r ^ 2 := (one_le_div hr2).mpr (by linarith)
          linarith
        simp only [cutoffAt, hsupp _ hdiv, sub_zero]
      exact contDiffAt_const.congr_of_eventuallyEq hloc
  · -- periodicity
    intro x y
    constructor <;> simp only [cutoffAt, tdist2, wrap_add_two_pi]
  · -- range
    intro z
    have h := ϱ.range (tdist2 z / r ^ 2)
    unfold cutoffAt
    constructor <;> linarith
  · -- zero_near
    refine ⟨r / 2, by positivity, fun z hz1 hz2 => ?_⟩
    have h1 : |z.1| < π := by linarith
    have h2 : |z.2| < π := by linarith
    have htd : tdist2 z = z.1 ^ 2 + z.2 ^ 2 := by
      simp [tdist2, wrap_eq_self h1, wrap_eq_self h2]
    have hle : |tdist2 z / r ^ 2| ≤ 1 / 2 := by
      rw [htd, abs_of_nonneg (by positivity)]
      rw [div_le_iff₀ (sq_pos_of_pos hr)]
      have s1 : z.1 ^ 2 ≤ (r / 2) ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg z.1]
      have s2 : z.2 ^ 2 ≤ (r / 2) ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg z.2]
      nlinarith
    simp only [cutoffAt, ϱ.one _ hle, sub_self]

/-- The measured matrix of (e:measured): `M^o = D𝒰(ψ_r f)(0)`. -/
def measuredMatrix (ϱ : GevreyBump) (r : ℝ) (f : ℝ × ℝ → ℝ) : Mat2 :=
  jac (velOf (fun z => cutoffAt ϱ r z * f z)) 0

/-- The open Euclidean disk `B_r` around the origin. -/
def disk (r : ℝ) : Set (ℝ × ℝ) := {z | elen z < r}

/-! ### The fields of (e:measurefields) -/

namespace Level

variable (ϱ : GevreyBump) (lv : Level) (M F : ℝ → Mat2) (t : ℝ)

/-- `𝒰(P 𝟙_{Ω_{D_*}^c})(z)` for `z` well inside `Ω_{D_*}(t)`: the integral of `P` against the
periodic kernel over the part of the period square outside the rectangle. (For such `z` the
kernel is bounded on the domain of integration.) -/
def oldFar (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ∫ y in cell, (lv.OmegaPhys F t lv.Dstar)ᶜ.indicator f y • velKernel (z - y)

/-- `Oᵗ (𝒰 - K_{δ dd}) f` at `z = δ O (X, Y)ᵗ`, where the square in `K_{δ dd}` is oriented by
the frame `O`. By the homogeneity of the kernel,
`Oᵗ K_{δ dd} f (δ O p) = K_dd (f ∘ chart) (p)`. -/
def farXY (dd : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  lv.frameV F t (velOf f) p - Kd ϱ dd (fun p' => f (lv.chart F t p')) p

/-- The field `V₀^o` of (e:measurefields) in terms of the old scalar `Pold`, the amplitude `a`
and the strip `q` at time `t`:
`V₀^o = (Oᵗ/δ) [𝒰(P 𝟙_{Ω_{D_*}^c})(z) - M z + a (𝒰 - K_{δd}) q (z)]`, `z = δ O (X, Y)ᵗ`. -/
def V0sharp (Pold : ℝ × ℝ → ℝ) (a : ℝ) (q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (lv.delta F t)⁻¹ • lv.frameV F t (fun z => lv.oldFar F t Pold z - mulP (M t) z) p +
    (a / lv.delta F t) • lv.farXY ϱ F t lv.d q p

/-- The field `V₁` of (e:measurefields) in terms of the scalar `tail = v_j^+` at time `t`:
`V₁ = (Oᵗ/δ) (𝒰 - K_{δ d₁}) v_j^+ (z)` with `d₁ = γ/4`. -/
def V1sharp (γ : ℝ) (tail : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (lv.delta F t)⁻¹ • lv.farXY ϱ F t (γ / 4) tail p

end Level

/-! ### Notions of convergence -/

/-- Convergence of sequences of strips: the amplitudes converge and every initial scalar
converges in `C^∞`. On `dataSet P` this is the convergence of the product topology
(see `continuousOn_of_dataTendsto`). -/
def DataTendsto (xn : ℕ → DataSpace) (x : DataSpace) : Prop :=
  ∀ j, Tendsto (fun n => (xn n j).1) atTop (𝓝 (x j).1) ∧
    SmoothTendsto (fun n => (xn n j).2) (x j).2

/-- A sequence in `dataSet P` converging to a point of `dataSet P`. -/
structure SeqIn (P : DataParams) (xn : ℕ → DataSpace) (x : DataSpace) : Prop where
  mem : ∀ n, xn n ∈ dataSet P
  lim : x ∈ dataSet P
  tendsto : DataTendsto xn x

/-- Convergence of time dependent scalars on `[0, T]`, uniform in time, in every `C^k` in
space. (This is the conclusion of `SmoothSolutionOn.tendsto`.) -/
def FamTendsto (T : ℝ) (fn : ℕ → ℝ → ℝ × ℝ → ℝ) (f : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, ∀ z,
    ‖iteratedFDeriv ℝ k (fn n t) z - iteratedFDeriv ℝ k (f t) z‖ ≤ ε

/-- Convergence of time dependent fields on the square `|X|, |Y| ≤ ρ`, uniform in time, in
every `C^k` on the square. (This is the convergence of the fields in `StripInput.Tendsto`.) -/
def FieldTendsto (T ρ : ℝ) (Vn : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ) (V : ℝ → ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ i : ℕ, ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, ∀ x ∈ sqr ρ,
    ‖iteratedFDerivWithin ℝ i (Vn n t) (sqr ρ) x -
      iteratedFDerivWithin ℝ i (V t) (sqr ρ) x‖ ≤ ε

/-- One line of (e:givenfields) at a fixed time: the part of `GevreyField` which does not
involve the time. -/
structure GevreyAt (ρ size CV d : ℝ) (V : ℝ × ℝ → ℝ × ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ V (sqr ρ)
  odd : ∀ x ∈ sqr ρ, V (-x) = -V x
  bound : ∀ n : ℕ, ∀ x ∈ sqr ρ,
    ‖iteratedFDerivWithin ℝ n V (sqr ρ) x‖ ≤ size * CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n

/-! ### Dependent choice -/

/-- A sequence built step by step, each step being allowed by an invariant. -/
theorem exists_chain_of {α : Type*} (Inv : ℕ → α → Prop) (R0 : α → Prop)
    (R : ℕ → α → α → Prop) (h0 : ∃ s, R0 s ∧ Inv 0 s)
    (hstep : ∀ i s, Inv i s → ∃ s', R i s s' ∧ Inv (i + 1) s') :
    ∃ st : ℕ → α, R0 (st 0) ∧ ∀ i, R i (st i) (st (i + 1)) := by
  classical
  let f : ∀ i : ℕ, {s : α // Inv i s} := fun i =>
    Nat.rec (motive := fun i => {s : α // Inv i s}) ⟨h0.choose, h0.choose_spec.2⟩
      (fun i s => ⟨(hstep i s.1 s.2).choose, (hstep i s.1 s.2).choose_spec.2⟩) i
  refine ⟨fun i => (f i).1, h0.choose_spec.1, fun i => ?_⟩
  exact (hstep i (f i).1 (f i).2).choose_spec.1

end SQG
