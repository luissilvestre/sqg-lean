/-
`sqg.tex`, Section 5.1: the facts about smooth solutions of SQG used in the proof.
Only uniqueness and continuous dependence on the initial datum are needed; existence is
never used, because the proof of Theorem 1.1 argues by contradiction from the assumption
that solutions exist.
-/
import Sqg.Skeleton.SolutionDefs
import Sqg.WellPosed.Stability

open Real Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace SQG

/-- **Uniqueness of smooth solutions.** (Section 5.1: "the `L²` norm of the difference grows
at a rate bounded by the Lipschitz norm of either smooth solution times the norm of the
difference".) -/
theorem SmoothSolutionOn.unique {θ₀ : ℝ × ℝ → ℝ} {T : ℝ} {θ₁ θ₂ : ℝ → ℝ × ℝ → ℝ}
    {u₁ u₂ : ℝ → ℝ × ℝ → ℝ × ℝ} (h₁ : SmoothSolutionOn θ₀ T θ₁ u₁)
    (h₂ : SmoothSolutionOn θ₀ T θ₂ u₂) : ∀ t ∈ Icc 0 T, θ₁ t = θ₂ t := by
  intro t ht
  rcases lt_or_eq_of_le (ht.1.trans ht.2) with hT | hT
  · obtain ⟨K, -, hstab⟩ := h₂.stability hT (s := 4) le_rfl
    have h0 : (fun z => θ₁ 0 z - θ₂ 0 z) = fun _ => 0 := by
      funext z
      rw [h₁.init, h₂.init, sub_self]
    have h1 := hstab h₁ (by rw [h0, Hs_zero, zero_mul]; exact one_pos) t ht
    rw [h0, Hs_zero, zero_mul] at h1
    have h2 : Hs 4 (fun z => θ₁ t z - θ₂ t z) = 0 := le_antisymm h1 (Hs_nonneg _ _)
    funext z
    have h3 := sobolev_Hs ((h₁.sp ht).sub (h₂.sp ht)) (s := 4) (w := []) (by simp) z
    rw [h2, mul_zero] at h3
    have h4 : (θ₁ t z - θ₂ t z) ^ 2 ≤ 0 := h3
    have h5 : θ₁ t z - θ₂ t z = 0 := by
      have := sq_nonneg (θ₁ t z - θ₂ t z)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h4 this)
    linarith
  · have ht0 : t = 0 := le_antisymm (ht.2.trans hT.ge) ht.1
    subst ht0
    rw [h₁.init, h₂.init]

/-- **Continuity in the smooth topology** on a closed interval of smooth existence
(Section 5.1). If the initial data converge in `C^∞` and all of them have smooth solutions
on `[0, T]`, the solutions converge in every `C^k`, uniformly in time. -/
theorem SmoothSolutionOn.tendsto {T : ℝ} {θ₀n : ℕ → ℝ × ℝ → ℝ} {θ₀ : ℝ × ℝ → ℝ}
    {θn : ℕ → ℝ → ℝ × ℝ → ℝ} {un : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    {u : ℝ → ℝ × ℝ → ℝ × ℝ} (hconv : SmoothTendsto θ₀n θ₀)
    (hn : ∀ n, SmoothSolutionOn (θ₀n n) T (θn n) (un n)) (h : SmoothSolutionOn θ₀ T θ u) :
    ∀ k : ℕ, ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, ∀ z,
      ‖iteratedFDeriv ℝ k (θn n t) z - iteratedFDeriv ℝ k (θ t) z‖ ≤ ε := by
  intro k ε hε
  rcases lt_trichotomy T 0 with hT | hT | hT
  · exact ⟨0, fun n _ t ht => absurd (ht.1.trans ht.2) (not_le.mpr hT)⟩
  · subst hT
    obtain ⟨N, hN⟩ := hconv k ε hε
    refine ⟨N, fun n hn' t ht z => ?_⟩
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    rw [(hn n).init, h.init]
    exact hN n hn' z
  · -- the main case: the `H^s` stability estimate with `s = k + 4`
    obtain ⟨K, hK, hstab⟩ := h.stability hT (s := k + 4) (by omega)
    have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    set c : ℝ := ((words (k + 4)).card : ℝ) * volume.real Q * exp (K * T) with hc
    have hc0 : 0 ≤ c := by positivity
    have hS := sobC_nonneg
    set m : ℝ := min (1 / 2) ((ε / 2 ^ k) ^ 2 / (sobC + 1)) with hm
    have hmpos : 0 < m := lt_min (by norm_num) (by positivity)
    set B : ℝ := √(m / (c + 1)) with hB
    have hBpos : 0 < B := Real.sqrt_pos.mpr (by positivity)
    have hBsq : B ^ 2 = m / (c + 1) := Real.sq_sqrt (by positivity)
    choose Nf hNf using fun i => hconv i B hBpos
    refine ⟨(Finset.range (k + 4 + 1)).sup Nf, fun n hn' t ht z => ?_⟩
    have hδ0 : SP (fun z => θn n 0 z - θ 0 z) := ((hn n).sp h0T).sub (h.sp h0T)
    have hbound : ∀ i ≤ k + 4, ∀ z,
        ‖iteratedFDeriv ℝ i (fun z => θn n 0 z - θ 0 z) z‖ ≤ B := by
      intro i hi z
      have e : iteratedFDeriv ℝ i (fun z => θn n 0 z - θ 0 z) z =
          iteratedFDeriv ℝ i (θ₀n n) z - iteratedFDeriv ℝ i θ₀ z := by
        rw [← (hn n).init, ← h.init]
        exact iteratedFDeriv_sub_apply
          ((((hn n).sp h0T).smooth.of_le (by exact_mod_cast le_top)).contDiffAt)
          (((h.sp h0T).smooth.of_le (by exact_mod_cast le_top)).contDiffAt)
      rw [e]
      refine hNf i n (le_trans ?_ hn') z
      exact Finset.le_sup (f := Nf) (Finset.mem_range.mpr (by omega))
    have hη := Hs_le_of_iteratedFDeriv_le hδ0 hbound
    have hη0 := Hs_nonneg (k + 4) (fun z => θn n 0 z - θ 0 z)
    have hexp : 0 < exp (K * T) := exp_pos _
    have hηm : Hs (k + 4) (fun z => θn n 0 z - θ 0 z) * exp (K * T) ≤ m := by
      have h1 : Hs (k + 4) (fun z => θn n 0 z - θ 0 z) * exp (K * T) ≤ c * B ^ 2 := by
        calc _ ≤ ((words (k + 4)).card * (B ^ 2 * volume.real Q)) * exp (K * T) :=
              mul_le_mul_of_nonneg_right hη hexp.le
          _ = c * B ^ 2 := by rw [hc]; ring
      have h2 : c * B ^ 2 ≤ m := by
        rw [hBsq, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      exact h1.trans h2
    have hsmall : Hs (k + 4) (fun z => θn n 0 z - θ 0 z) * exp (K * T) < 1 :=
      lt_of_le_of_lt (hηm.trans (min_le_left _ _)) (by norm_num)
    have hst := hstab (hn n) hsmall t ht
    have hEt : Hs (k + 4) (fun z => θn n t z - θ t z) ≤ m := by
      refine hst.trans (le_trans ?_ hηm)
      exact mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK)) hη0
    have hδt : SP (fun z => θn n t z - θ t z) := ((hn n).sp ht).sub (h.sp ht)
    have e : iteratedFDeriv ℝ k (θn n t) z - iteratedFDeriv ℝ k (θ t) z =
        iteratedFDeriv ℝ k (fun z => θn n t z - θ t z) z :=
      (iteratedFDeriv_sub_apply
        ((((hn n).sp ht).smooth.of_le (by exact_mod_cast le_top)).contDiffAt)
        (((h.sp ht).smooth.of_le (by exact_mod_cast le_top)).contDiffAt)).symm
    rw [e]
    refine (norm_iteratedFDeriv_le_Hs hδt (by omega : k + 2 ≤ k + 4) z).trans ?_
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have h3 : sobC * Hs (k + 4) (fun z => θn n t z - θ t z) ≤ (ε / 2 ^ k) ^ 2 := by
      have h4 : m ≤ (ε / 2 ^ k) ^ 2 / (sobC + 1) := min_le_right _ _
      have h5 : sobC * ((ε / 2 ^ k) ^ 2 / (sobC + 1)) ≤ (ε / 2 ^ k) ^ 2 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (ε / 2 ^ k)]
      exact (mul_le_mul_of_nonneg_left (hEt.trans h4) hS).trans h5
    have h6 : √(sobC * Hs (k + 4) (fun z => θn n t z - θ t z)) ≤ ε / 2 ^ k := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ε / 2 ^ k)]
      exact Real.sqrt_le_sqrt h3
    calc 2 ^ k * √(sobC * Hs (k + 4) (fun z => θn n t z - θ t z)) ≤ 2 ^ k * (ε / 2 ^ k) :=
          mul_le_mul_of_nonneg_left h6 h2k.le
      _ = ε := by field_simp

end SQG
