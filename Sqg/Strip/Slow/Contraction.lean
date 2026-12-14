/-
`sqg.tex`, Section 12 (`s:slow`, lines 2290–2368): parametrized Banach contractions with
quantitative stability and symmetry invariance (early/late integral equations including
time-derivative convergence for `SlowOut.Tendsto`), periodization stretched-exponential tail
summation (line 2357), and the 1D Taylor remainder justification for `(e:slowpot)` (line 2296).

Leaf module (imports ONLY `Mathlib`) — zero diamond risk.
All results proved here with 0 `sorry`s and strictly standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/
import Mathlib

open Real Set MeasureTheory Filter
open scoped Topology

noncomputable section

namespace SQG.Slow

/-! ### 1. Parametrized Banach contraction with stability & symmetry invariance -/

/-- **Parametrized Banach contraction on a closed ball** (`sqg.tex` lines 2325–2336, 2361–2368):
given a Banach space `X`, a closed ball `B = {u | ‖u‖ ≤ R}`, a closed symmetry set `S_sym`
containing `0`, and a family `T : ι → X → X` of uniform `θ`-contractions (`0 ≤ θ < 1`) with
`‖T h 0‖ ≤ (1 - θ) R`, there exists a unique fixed point `u*(h) ∈ B` for every `h ∈ 𝒦`, satisfying:
1. `‖u*(h)‖ ≤ (1 - θ)⁻¹ ‖T h 0‖ ≤ R`,
2. symmetry invariance `u*(h) ∈ S_sym`,
3. exact quantitative stability `‖u*(h₁) - u*(h₂)‖ ≤ (1 - θ)⁻¹ ‖T h₁ (u*(h₂)) - T h₂ (u*(h₂))‖`,
4. sequential continuity: `T (hn n) (u*(h)) → T h (u*(h))` implies `u*(hn n) → u*(h)`. -/
theorem slow_picard_contraction {ι X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    {𝒦 : Set ι} {S_sym : Set X} {T : ι → X → X} {R θ : ℝ}
    (hR : 0 ≤ R) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (h0S : (0 : X) ∈ S_sym) (hS_closed : IsClosed S_sym)
    (hT0 : ∀ h ∈ 𝒦, ‖T h 0‖ ≤ (1 - θ) * R)
    (hTlip : ∀ h ∈ 𝒦, ∀ u v : X, ‖u‖ ≤ R → ‖v‖ ≤ R → ‖T h u - T h v‖ ≤ θ * ‖u - v‖)
    (hTsym : ∀ h ∈ 𝒦, ∀ u : X, ‖u‖ ≤ R → u ∈ S_sym → T h u ∈ S_sym) :
    ∃ sol : ι → X,
      (∀ h ∈ 𝒦,
        ‖sol h‖ ≤ R ∧
        ‖sol h‖ ≤ (1 - θ)⁻¹ * ‖T h 0‖ ∧
        T h (sol h) = sol h ∧
        sol h ∈ S_sym ∧
        (∀ u : X, ‖u‖ ≤ R → T h u = u → u = sol h)) ∧
      (∀ h₁ ∈ 𝒦, ∀ h₂ ∈ 𝒦,
        ‖sol h₁ - sol h₂‖ ≤ (1 - θ)⁻¹ * ‖T h₁ (sol h₂) - T h₂ (sol h₂)‖) ∧
      (∀ (hn : ℕ → ι) (h : ι), (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 →
        Tendsto (fun n => T (hn n) (sol h)) atTop (𝓝 (T h (sol h))) →
        Tendsto (fun n => sol (hn n)) atTop (𝓝 (sol h))) := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  have hself : ∀ h ∈ 𝒦, ∀ u : X, ‖u‖ ≤ R → ‖T h u‖ ≤ R := by
    intro h hh u hu
    have h1 := hTlip h hh u 0 hu (by simpa using hR)
    rw [sub_zero] at h1
    have h2 : ‖T h u‖ ≤ ‖T h 0‖ + ‖T h u - T h 0‖ := norm_le_insert' _ _
    have h3 : θ * ‖u‖ ≤ θ * R := mul_le_mul_of_nonneg_left hu hθ0
    linarith [hT0 h hh]
  have hex : ∀ h : ι, ∃ u : X, h ∈ 𝒦 →
      ‖u‖ ≤ R ∧ ‖u‖ ≤ (1 - θ)⁻¹ * ‖T h 0‖ ∧ T h u = u ∧ u ∈ S_sym ∧
      ∀ v : X, ‖v‖ ≤ R → T h v = v → v = u := by
    intro h
    by_cases hh : h ∈ 𝒦
    · let u : ℕ → X := fun k => (T h)^[k] 0
      have hu_inv : ∀ k : ℕ, ‖u k‖ ≤ R ∧ u k ∈ S_sym ∧ ‖u (k + 1) - u k‖ ≤ θ ^ k * ‖T h 0‖ := by
        intro k
        induction k with
        | zero =>
          refine ⟨by simpa [u] using hR, h0S, ?_⟩
          simp [u]
        | succ k ih =>
          obtain ⟨hbk, hsk, hstep⟩ := ih
          have hbk1 : ‖u (k + 1)‖ ≤ R := by
            rw [show u (k + 1) = T h (u k) from Function.iterate_succ_apply' (T h) k 0]
            exact hself h hh (u k) hbk
          have hsk1 : u (k + 1) ∈ S_sym := by
            rw [show u (k + 1) = T h (u k) from Function.iterate_succ_apply' (T h) k 0]
            exact hTsym h hh (u k) hbk hsk
          refine ⟨hbk1, hsk1, ?_⟩
          have heq1 : u (k + 2) = T h (u (k + 1)) := Function.iterate_succ_apply' (T h) (k + 1) 0
          have heq2 : u (k + 1) = T h (u k) := Function.iterate_succ_apply' (T h) k 0
          rw [heq1, heq2]
          calc ‖T h (T h (u k)) - T h (u k)‖
              ≤ θ * ‖T h (u k) - u k‖ := hTlip h hh (T h (u k)) (u k) (heq2 ▸ hbk1) hbk
            _ = θ * ‖u (k + 1) - u k‖ := by rw [heq2]
            _ ≤ θ * (θ ^ k * ‖T h 0‖) := mul_le_mul_of_nonneg_left hstep hθ0
            _ = θ ^ (k + 1) * ‖T h 0‖ := by rw [pow_succ']; ring
      have hcauchy : CauchySeq u :=
        cauchySeq_of_le_geometric θ ‖T h 0‖ hθ1 (fun k => by
          rw [dist_comm, dist_eq_norm, mul_comm]; exact (hu_inv k).2.2)
      obtain ⟨u_lim, hu_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
      have hu_norm_R : ‖u_lim‖ ≤ R :=
        le_of_tendsto hu_tend.norm (Eventually.of_forall fun k => (hu_inv k).1)
      have hu_sym : u_lim ∈ S_sym :=
        hS_closed.mem_of_tendsto hu_tend (Eventually.of_forall fun k => (hu_inv k).2.1)
      have hu_fix : T h u_lim = u_lim := by
        have hshift : Tendsto (fun k => u (k + 1)) atTop (𝓝 u_lim) :=
          hu_tend.comp (tendsto_add_atTop_nat 1)
        have hT_tend : Tendsto (fun k => u (k + 1)) atTop (𝓝 (T h u_lim)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hu_tend ε hε
          refine ⟨N, fun k hk => ?_⟩
          rw [dist_eq_norm, show u (k + 1) = T h (u k) from Function.iterate_succ_apply' (T h) k 0]
          calc ‖T h (u k) - T h u_lim‖ ≤ θ * ‖u k - u_lim‖ :=
                hTlip h hh (u k) u_lim (hu_inv k).1 hu_norm_R
            _ ≤ 1 * ‖u k - u_lim‖ := mul_le_mul_of_nonneg_right hθ1.le (norm_nonneg _)
            _ = dist (u k) u_lim := by rw [one_mul, dist_eq_norm]
            _ < ε := hN k hk
        exact tendsto_nhds_unique hT_tend hshift
      have hu_norm_T0 : ‖u_lim‖ ≤ (1 - θ)⁻¹ * ‖T h 0‖ := by
        have h1 : ‖u_lim‖ = ‖T h u_lim‖ := by rw [hu_fix]
        have h2 : ‖T h u_lim‖ ≤ ‖T h 0‖ + ‖T h u_lim - T h 0‖ := norm_le_insert' _ _
        have h3 : ‖T h u_lim - T h 0‖ ≤ θ * ‖u_lim‖ := by
          simpa using hTlip h hh u_lim 0 hu_norm_R (by simpa using hR)
        have h4 : (1 - θ) * ‖u_lim‖ ≤ ‖T h 0‖ := by linarith
        rwa [inv_mul_eq_div, le_div_iff₀' h1θ]
      have hu_uniq : ∀ v : X, ‖v‖ ≤ R → T h v = v → v = u_lim := by
        intro v hv hfv
        have h1 : ‖v - u_lim‖ ≤ θ * ‖v - u_lim‖ := by
          calc ‖v - u_lim‖ = ‖T h v - T h u_lim‖ := by rw [hfv, hu_fix]
            _ ≤ θ * ‖v - u_lim‖ := hTlip h hh v u_lim hv hu_norm_R
        have h2 : (1 - θ) * ‖v - u_lim‖ ≤ 0 := by linarith
        have h3 : ‖v - u_lim‖ = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_right h2 h1θ) (norm_nonneg _)
        exact sub_eq_zero.1 (norm_eq_zero.1 h3)
      exact ⟨u_lim, fun _ => ⟨hu_norm_R, hu_norm_T0, hu_fix, hu_sym, hu_uniq⟩⟩
    · exact ⟨0, fun h' => absurd h' hh⟩
  choose sol hsol using hex
  have hstab : ∀ h₁ ∈ 𝒦, ∀ h₂ ∈ 𝒦,
      ‖sol h₁ - sol h₂‖ ≤ (1 - θ)⁻¹ * ‖T h₁ (sol h₂) - T h₂ (sol h₂)‖ := by
    intro h₁ hh₁ h₂ hh₂
    have h1 := hsol h₁ hh₁
    have h2 := hsol h₂ hh₂
    have htri : ‖sol h₁ - sol h₂‖ ≤
        ‖T h₁ (sol h₁) - T h₁ (sol h₂)‖ + ‖T h₁ (sol h₂) - T h₂ (sol h₂)‖ := by
      calc ‖sol h₁ - sol h₂‖ = ‖T h₁ (sol h₁) - T h₂ (sol h₂)‖ := by rw [h1.2.2.1, h2.2.2.1]
        _ = ‖(T h₁ (sol h₁) - T h₁ (sol h₂)) + (T h₁ (sol h₂) - T h₂ (sol h₂))‖ := by abel_nf
        _ ≤ ‖T h₁ (sol h₁) - T h₁ (sol h₂)‖ + ‖T h₁ (sol h₂) - T h₂ (sol h₂)‖ := norm_add_le _ _
    have hlip := hTlip h₁ hh₁ (sol h₁) (sol h₂) h1.1 h2.1
    have hsub : (1 - θ) * ‖sol h₁ - sol h₂‖ ≤ ‖T h₁ (sol h₂) - T h₂ (sol h₂)‖ := by linarith
    rwa [inv_mul_eq_div, le_div_iff₀' h1θ]
  refine ⟨sol, hsol, hstab, fun hn h hhn hh htend => ?_⟩
  rw [Metric.tendsto_atTop] at htend ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := htend ((1 - θ) * ε) (mul_pos h1θ hε)
  refine ⟨N, fun n hn' => ?_⟩
  rw [dist_eq_norm]
  have hs := hstab (hn n) (hhn n) h hh
  have hd := hN n hn'
  rw [dist_eq_norm] at hd
  calc ‖sol (hn n) - sol h‖ ≤ (1 - θ)⁻¹ * ‖T (hn n) (sol h) - T h (sol h)‖ := hs
    _ < (1 - θ)⁻¹ * ((1 - θ) * ε) := mul_lt_mul_of_pos_left hd (inv_pos.2 h1θ)
    _ = ε := by rw [← mul_assoc, inv_mul_cancel₀ h1θ.ne', one_mul]

/-! ### 2. Late Volterra ODE fixed point + time-derivative convergence (`sqg.tex` l.2361–2368) -/

/-- Clamping `ℝ` onto `Icc 0 1`. -/
def clamp01 (σ : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 σ), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clamp01_eq_self {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) : clamp01 σ = ⟨σ, hσ⟩ := by
  apply Subtype.ext
  change max 0 (min 1 σ) = σ
  rw [min_eq_right hσ.2, max_eq_right hσ.1]

/-- **Late integral equation & `∂_s Z_b` convergence** (`sqg.tex` lines 2361–2368, matching
`SlowOut.Tendsto` lines 154–160): on the normalized interval `Icc 0 1`, solving
`Z(τ) = Z_i(h) + L_s(h) • ∫_0^τ G(h, σ, Z(σ)) dσ` in `C(Icc 0 1, X)` yields a unique `C¹`
solution with `HasDerivWithinAt`, symmetry invariance, and simultaneous uniform convergence of
BOTH `Z*(hn n) → Z*(h)` AND the derivative `G(hn n, ·, Z*(hn n)) → G(h, ·, Z*(h))`! -/
theorem late_ode_contraction_and_deriv {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {𝒦 : Set ι} {S_sym : Set X} {R L_G M₀ L_max : ℝ}
    {Z_i : ι → X} {L_s : ι → ℝ} {G : ι → ℝ → X → X}
    (hR : 0 ≤ R) (hLG : 0 ≤ L_G) (hM0 : 0 ≤ M₀) (hLmax : 0 ≤ L_max)
    (h0S : (0 : X) ∈ S_sym) (hS_closed : IsClosed S_sym)
    (hS_sub : ∀ a b : X, a ∈ S_sym → b ∈ S_sym → a + b ∈ S_sym)
    (hS_smul : ∀ (c : ℝ) (a : X), a ∈ S_sym → c • a ∈ S_sym)
    (hZi_bd : ∀ h ∈ 𝒦, ‖Z_i h‖ ≤ R / 4)
    (hZi_sym : ∀ h ∈ 𝒦, Z_i h ∈ S_sym)
    (hLs_bd : ∀ h ∈ 𝒦, 0 ≤ L_s h ∧ L_s h ≤ L_max)
    (hsmall_M : L_max * M₀ ≤ R / 4)
    (hsmall_L : L_max * L_G ≤ 1 / 2)
    (hG_cont : ∀ h ∈ 𝒦, ∀ Z : C(Icc (0 : ℝ) 1, X), ‖Z‖ ≤ R →
      ContinuousOn (fun σ => G h σ (Z (clamp01 σ))) (Icc 0 1))
    (hG0 : ∀ h ∈ 𝒦, ∀ σ ∈ Icc (0 : ℝ) 1, ‖G h σ 0‖ ≤ M₀)
    (hGlip : ∀ h ∈ 𝒦, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ u v : X, ‖u‖ ≤ R → ‖v‖ ≤ R →
      ‖G h σ u - G h σ v‖ ≤ L_G * ‖u - v‖)
    (hGsym : ∀ h ∈ 𝒦, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ u : X, ‖u‖ ≤ R → u ∈ S_sym → G h σ u ∈ S_sym) :
    ∃ sol : ι → C(Icc (0 : ℝ) 1, X),
      (∀ h ∈ 𝒦,
        ‖sol h‖ ≤ R ∧
        (∀ τ : Icc (0 : ℝ) 1, sol h τ ∈ S_sym) ∧
        (∀ τ : Icc (0 : ℝ) 1,
          sol h τ = Z_i h + L_s h • ∫ σ in (0 : ℝ)..(τ : ℝ), G h σ (sol h (clamp01 σ))) ∧
        (∀ τ : Icc (0 : ℝ) 1,
          HasDerivWithinAt
            (fun t => Z_i h + L_s h • ∫ σ in (0 : ℝ)..t, G h σ (sol h (clamp01 σ)))
            (L_s h • G h τ (sol h τ)) (Icc 0 1) τ)) ∧
      (∀ (hn : ℕ → ι) (h : ι), (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 →
        Tendsto (fun n => Z_i (hn n)) atTop (𝓝 (Z_i h)) →
        Tendsto (fun n => L_s (hn n)) atTop (𝓝 (L_s h)) →
        (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ σ : Icc (0 : ℝ) 1,
          ‖G (hn n) σ (sol h σ) - G h σ (sol h σ)‖ ≤ ε) →
        Tendsto (fun n => sol (hn n)) atTop (𝓝 (sol h)) ∧
        (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ σ : Icc (0 : ℝ) 1,
          ‖G (hn n) σ (sol (hn n) σ) - G h σ (sol h σ)‖ ≤ ε)) := by
  classical
  have hG_bd : ∀ h ∈ 𝒦, ∀ Z : C(Icc (0 : ℝ) 1, X), ‖Z‖ ≤ R →
      ∀ σ ∈ Icc (0 : ℝ) 1, ‖G h σ (Z (clamp01 σ))‖ ≤ M₀ + L_G * R := by
    intro h hh Z hZ σ hσ
    have hZσ : ‖Z (clamp01 σ)‖ ≤ R := (ContinuousMap.norm_coe_le_norm Z (clamp01 σ)).trans hZ
    have h1 := hGlip h hh σ hσ (Z (clamp01 σ)) 0 hZσ (by simpa using hR)
    rw [sub_zero] at h1
    have h2 : ‖G h σ (Z (clamp01 σ))‖ ≤ ‖G h σ 0‖ + ‖G h σ (Z (clamp01 σ)) - G h σ 0‖ :=
      norm_le_insert' _ _
    have h3 : L_G * ‖Z (clamp01 σ)‖ ≤ L_G * R := mul_le_mul_of_nonneg_left hZσ hLG
    linarith [hG0 h hh σ hσ]
  have hcont_int : ∀ h ∈ 𝒦, ∀ Z : C(Icc (0 : ℝ) 1, X), ‖Z‖ ≤ R →
      Continuous (fun τ : Icc (0 : ℝ) 1 =>
        Z_i h + L_s h • ∫ σ in (0 : ℝ)..(τ : ℝ), G h σ (Z (clamp01 σ))) := by
    intro h hh Z hZ
    have hc := hG_cont h hh Z hZ
    have hI : ContinuousOn (fun t : ℝ => ∫ σ in (0 : ℝ)..t, G h σ (Z (clamp01 σ))) (Icc 0 1) := by
      intro t ht
      exact Metric.continuousWithinAt_iff.2 fun ε hε => ⟨ε / (M₀ + L_G * R + 1), by positivity,
        fun t' ht' hd => by
          rw [dist_eq_norm] at hd ⊢
          have hi1 : IntervalIntegrable (fun σ => G h σ (Z (clamp01 σ))) volume 0 t :=
            (hc.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
          have hi2 : IntervalIntegrable (fun σ => G h σ (Z (clamp01 σ))) volume t t' :=
            (hc.mono (uIcc_subset_Icc ht ht')).intervalIntegrable
          have hsub : (∫ σ in (0 : ℝ)..t', G h σ (Z (clamp01 σ))) -
              (∫ σ in (0 : ℝ)..t, G h σ (Z (clamp01 σ))) =
              ∫ σ in t..t', G h σ (Z (clamp01 σ)) :=
            (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals hi1 hi2)).symm
          rw [hsub]
          have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t')
            (C := M₀ + L_G * R) (fun σ hσ =>
              hG_bd h hh Z hZ σ (uIcc_subset_Icc ht ht' (uIoc_subset_uIcc hσ)))
          calc ‖∫ σ in t..t', G h σ (Z (clamp01 σ))‖
              ≤ (M₀ + L_G * R) * |t' - t| := hbd
            _ ≤ (M₀ + L_G * R + 1) * |t' - t| :=
                mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
            _ < (M₀ + L_G * R + 1) * (ε / (M₀ + L_G * R + 1)) := by
                rw [Real.norm_eq_abs] at hd
                exact mul_lt_mul_of_pos_left hd (by positivity)
            _ = ε := mul_div_cancel₀ _ (by positivity)⟩
    exact continuous_const.add (continuous_const.smul
      (hI.comp_continuous continuous_subtypeVal fun τ => τ.2))
  let T : ι → C(Icc (0 : ℝ) 1, X) → C(Icc (0 : ℝ) 1, X) := fun h Z =>
    if hOK : h ∈ 𝒦 ∧ ‖Z‖ ≤ R then
      ⟨fun τ => Z_i h + L_s h • ∫ σ in (0 : ℝ)..(τ : ℝ), G h σ (Z (clamp01 σ)),
        hcont_int h hOK.1 Z hOK.2⟩
    else 0
  have hT_eq : ∀ h ∈ 𝒦, ∀ Z : C(Icc (0 : ℝ) 1, X), ‖Z‖ ≤ R → ∀ τ : Icc (0 : ℝ) 1,
      T h Z τ = Z_i h + L_s h • ∫ σ in (0 : ℝ)..(τ : ℝ), G h σ (Z (clamp01 σ)) := by
    intro h hh Z hZ τ
    have hOK : h ∈ 𝒦 ∧ ‖Z‖ ≤ R := ⟨hh, hZ⟩
    dsimp only [T]
    rw [dite_eq_left hOK]
    rfl
  let S_fun : Set C(Icc (0 : ℝ) 1, X) := {Z | ∀ τ : Icc (0 : ℝ) 1, Z τ ∈ S_sym}
  have hS_fun_closed : IsClosed S_fun := by
    have heq : S_fun = ⋂ τ : Icc (0 : ℝ) 1, {Z : C(Icc (0 : ℝ) 1, X) | Z τ ∈ S_sym} := by
      ext Z; simp [S_fun]
    rw [heq]
    refine isClosed_iInter fun τ => hS_closed.preimage ?_
    exact (LipschitzWith.of_dist_le_mul (K := 1) fun Z₁ Z₂ => by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      exact ContinuousMap.norm_coe_le_norm (Z₁ - Z₂) τ).continuous
  have hT0 : ∀ h ∈ 𝒦, ‖T h 0‖ ≤ (1 - 1 / 2) * R := by
    intro h hh
    rw [ContinuousMap.norm_le _ (by linarith)]
    intro τ
    rw [hT_eq h hh 0 (by simpa using hR) τ]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (τ : ℝ))
      (f := fun σ => G h σ 0) (C := M₀) (fun σ hσ => by
        rw [uIoc_of_le τ.2.1] at hσ
        exact hG0 h hh σ ⟨hσ.1.le, hσ.2.trans τ.2.2⟩)
    rw [sub_zero, abs_of_nonneg τ.2.1] at hbd
    have hLs := hLs_bd h hh
    calc ‖Z_i h + L_s h • ∫ σ in (0 : ℝ)..(τ : ℝ), G h σ 0‖
        ≤ ‖Z_i h‖ + ‖L_s h • ∫ σ in (0 : ℝ)..(τ : ℝ), G h σ 0‖ := norm_add_le _ _
      _ = ‖Z_i h‖ + L_s h * ‖∫ σ in (0 : ℝ)..(τ : ℝ), G h σ 0‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hLs.1]
      _ ≤ R / 4 + L_max * (M₀ * (τ : ℝ)) := by
          gcongr
          · exact hZi_bd h hh
          · exact hLs.2
      _ ≤ R / 4 + L_max * (M₀ * 1) := by gcongr; exact τ.2.2
      _ ≤ (1 - 1 / 2) * R := by linarith [hsmall_M]
  have hTlip : ∀ h ∈ 𝒦, ∀ u v : C(Icc (0 : ℝ) 1, X), ‖u‖ ≤ R → ‖v‖ ≤ R →
      ‖T h u - T h v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := by
    intro h hh u v hu hv
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro τ
    change ‖T h u τ - T h v τ‖ ≤ (1 / 2 : ℝ) * ‖u - v‖
    rw [hT_eq h hh u hu τ, hT_eq h hh v hv τ, add_sub_add_left_eq_sub,
      ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hLs_bd h hh).1]
    have hi_u : IntervalIntegrable (fun σ => G h σ (u (clamp01 σ))) volume 0 (τ : ℝ) :=
      ((hG_cont h hh u hu).mono (Icc_subset_Icc le_rfl τ.2.2)).intervalIntegrable_of_Icc τ.2.1
    have hi_v : IntervalIntegrable (fun σ => G h σ (v (clamp01 σ))) volume 0 (τ : ℝ) :=
      ((hG_cont h hh v hv).mono (Icc_subset_Icc le_rfl τ.2.2)).intervalIntegrable_of_Icc τ.2.1
    rw [← intervalIntegral.integral_sub hi_u hi_v]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (τ : ℝ))
      (f := fun σ => G h σ (u (clamp01 σ)) - G h σ (v (clamp01 σ))) (C := L_G * ‖u - v‖)
      (fun σ hσ => by
        rw [uIoc_of_le τ.2.1] at hσ
        have hσ' : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1.le, hσ.2.trans τ.2.2⟩
        have h1 := hGlip h hh σ hσ' (u (clamp01 σ)) (v (clamp01 σ))
          ((ContinuousMap.norm_coe_le_norm u _).trans hu)
          ((ContinuousMap.norm_coe_le_norm v _).trans hv)
        have h2 : ‖u (clamp01 σ) - v (clamp01 σ)‖ ≤ ‖u - v‖ :=
          ContinuousMap.norm_coe_le_norm (u - v) (clamp01 σ)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hLG))
    rw [sub_zero, abs_of_nonneg τ.2.1] at hbd
    calc L_s h * ‖∫ σ in (0 : ℝ)..(τ : ℝ), (G h σ (u (clamp01 σ)) - G h σ (v (clamp01 σ)))‖
        ≤ L_max * (L_G * ‖u - v‖ * (τ : ℝ)) :=
          mul_le_mul (hLs_bd h hh).2 hbd (norm_nonneg _) hLmax
      _ ≤ L_max * (L_G * ‖u - v‖ * 1) := by gcongr; exact τ.2.2
      _ = (L_max * L_G) * ‖u - v‖ := by ring
      _ ≤ (1 / 2) * ‖u - v‖ := mul_le_mul_of_nonneg_right hsmall_L (norm_nonneg _)
  have hTsym : ∀ h ∈ 𝒦, ∀ u : C(Icc (0 : ℝ) 1, X), ‖u‖ ≤ R → u ∈ S_fun → T h u ∈ S_fun := by
    intro h hh u hu hus τ
    rw [hT_eq h hh u hu τ]
    apply hS_sub _ _ (hZi_sym h hh)
    apply hS_smul
    have hconv : Convex ℝ S_sym := by
      intro x hx y hy a b _ _ _
      exact hS_sub _ _ (hS_smul a x hx) (hS_smul b y hy)
    rcases eq_or_lt_of_le τ.2.1 with h0 | hpos
    · rw [← h0, intervalIntegral.integral_same]; exact h0S
    · have hi : IntegrableOn (fun σ => G h σ (u (clamp01 σ))) (Ioc 0 (τ : ℝ)) volume :=
        (((hG_cont h hh u hu).mono (Icc_subset_Icc le_rfl τ.2.2)).intervalIntegrable_of_Icc
          τ.2.1).1
      rw [intervalIntegral.integral_of_le τ.2.1]
      have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (τ : ℝ))) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      have : NeZero (volume.restrict (Ioc (0 : ℝ) (τ : ℝ))) :=
        ⟨by
          intro hzero
          have := congrArg (fun m : Measure ℝ => m univ) hzero
          simp only [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, FunLike.coe_zero,
            Pi.zero_apply] at this
          exact (ENNReal.ofReal_pos.2 hpos).ne' this⟩
      have havg := Convex.average_mem hconv hS_closed
        (μ := volume.restrict (Ioc (0 : ℝ) (τ : ℝ)))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ =>
          hGsym h hh σ ⟨hσ.1.le, hσ.2.trans τ.2.2⟩ (u (clamp01 σ))
            ((ContinuousMap.norm_coe_le_norm u _).trans hu) (hus (clamp01 σ))) hi
      rw [average_eq, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal τ.2.1] at havg
      have hback := hS_smul (τ : ℝ) _ havg
      rwa [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at hback
  obtain ⟨sol, hsol, _, hcont_sol⟩ := slow_picard_contraction (θ := 1 / 2)
    hR (by norm_num) (by norm_num) (fun _ => h0S) hS_fun_closed hT0 hTlip hTsym
  refine ⟨sol, fun h hh => ?_, fun hn h hhn hh hZi_t hLs_t hG_t => ?_⟩
  · have hs := hsol h hh
    refine ⟨hs.1, hs.2.2.2.1, fun τ => ?_, fun τ => ?_⟩
    · calc sol h τ = T h (sol h) τ := by rw [hs.2.2.1]
        _ = Z_i h + L_s h • ∫ σ in (0 : ℝ)..(τ : ℝ), G h σ (sol h (clamp01 σ)) :=
            hT_eq h hh (sol h) hs.1 τ
    · have hcont_g := hG_cont h hh (sol h) hs.1
      let gext : ℝ → X := fun σ => G h (clamp01 σ : ℝ) (sol h (clamp01 σ))
      have hgext_cont : Continuous gext := by
        have hclamp_cont : Continuous (fun σ : ℝ => (clamp01 σ : ℝ)) :=
          continuous_const.max (continuous_const.min continuous_id)
        have hgext_eq : gext = (fun u => G h u (sol h (clamp01 u))) ∘ (fun σ => (clamp01 σ : ℝ)) := by
          ext σ
          simp only [gext, Function.comp_apply]
          congr 2
          exact (clamp01_eq_self (clamp01 σ).2).symm
        rw [hgext_eq]
        exact hcont_g.comp_continuous hclamp_cont fun σ => (clamp01 σ).2
      have hderiv_ext : HasDerivAt (fun t => ∫ σ in (0 : ℝ)..t, gext σ) (gext (τ : ℝ)) (τ : ℝ) :=
        intervalIntegral.integral_hasDerivAt_right (hgext_cont.intervalIntegrable 0 (τ : ℝ))
          (hgext_cont.stronglyMeasurableAtFilter volume (𝓝 (τ : ℝ))) hgext_cont.continuousAt
      have hderiv_int : HasDerivWithinAt (fun t => ∫ σ in (0 : ℝ)..t, G h σ (sol h (clamp01 σ)))
          (G h τ (sol h τ)) (Icc 0 1) (τ : ℝ) := by
        have hval : gext (τ : ℝ) = G h τ (sol h τ) := by
          simp only [gext, clamp01_eq_self τ.2]
        rw [← hval]
        refine hderiv_ext.hasDerivWithinAt.congr (fun t ht => ?_) ?_
        · refine intervalIntegral.integral_congr fun σ hσ => ?_
          rw [uIcc_of_le ht.1] at hσ
          have hσ' : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1, hσ.2.trans ht.2⟩
          simp only [gext, clamp01_eq_self hσ']
        · refine intervalIntegral.integral_congr fun σ hσ => ?_
          rw [uIcc_of_le τ.2.1] at hσ
          have hσ' : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1, hσ.2.trans τ.2.2⟩
          simp only [gext, clamp01_eq_self hσ']
      have htot := (hasDerivWithinAt_const (τ : ℝ) (Icc (0 : ℝ) 1) (Z_i h)).add
        (hderiv_int.const_smul (L_s h))
      rwa [zero_add] at htot
  · have hT_tend : Tendsto (fun n => T (hn n) (sol h)) atTop (𝓝 (T h (sol h))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hZi_t (ε / 4) (by positivity)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hLs_t (ε / (4 * (M₀ + L_G * R + 1))) (by positivity)
      obtain ⟨N₃, hN₃⟩ := hG_t (ε / (4 * (L_max + 1))) (by positivity)
      refine ⟨max N₁ (max N₂ N₃), fun n hn' => ?_⟩
      rw [dist_eq_norm]
      have hle : ‖T (hn n) (sol h) - T h (sol h)‖ ≤ 3 / 4 * ε := by
        rw [ContinuousMap.norm_le _ (by positivity)]
        intro τ
        change ‖T (hn n) (sol h) τ - T h (sol h) τ‖ ≤ 3 / 4 * ε
        rw [hT_eq (hn n) (hhn n) (sol h) (hsol h hh).1 τ,
          hT_eq h hh (sol h) (hsol h hh).1 τ]
        set In := ∫ σ in (0 : ℝ)..(τ : ℝ), G (hn n) σ (sol h (clamp01 σ))
        set I0 := ∫ σ in (0 : ℝ)..(τ : ℝ), G h σ (sol h (clamp01 σ))
        have hI0_bd : ‖I0‖ ≤ M₀ + L_G * R := by
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (τ : ℝ))
            (f := fun σ => G h σ (sol h (clamp01 σ))) (C := M₀ + L_G * R) (fun σ hσ => by
              rw [uIoc_of_le τ.2.1] at hσ
              exact hG_bd h hh (sol h) (hsol h hh).1 σ ⟨hσ.1.le, hσ.2.trans τ.2.2⟩)
          rw [sub_zero, abs_of_nonneg τ.2.1] at h1
          exact h1.trans (mul_le_of_le_one_right (by positivity) τ.2.2)
        have hIdiff : ‖In - I0‖ ≤ ε / (4 * (L_max + 1)) := by
          have hi1 : IntervalIntegrable (fun σ => G (hn n) σ (sol h (clamp01 σ))) volume 0 (τ : ℝ) :=
            ((hG_cont (hn n) (hhn n) (sol h) (hsol h hh).1).mono
              (Icc_subset_Icc le_rfl τ.2.2)).intervalIntegrable_of_Icc τ.2.1
          have hi2 : IntervalIntegrable (fun σ => G h σ (sol h (clamp01 σ))) volume 0 (τ : ℝ) :=
            ((hG_cont h hh (sol h) (hsol h hh).1).mono
              (Icc_subset_Icc le_rfl τ.2.2)).intervalIntegrable_of_Icc τ.2.1
          dsimp only [In, I0]
          rw [← intervalIntegral.integral_sub hi1 hi2]
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (τ : ℝ))
            (f := fun σ => G (hn n) σ (sol h (clamp01 σ)) - G h σ (sol h (clamp01 σ)))
            (C := ε / (4 * (L_max + 1))) (fun σ hσ => by
              rw [uIoc_of_le τ.2.1] at hσ
              have hσ' : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1.le, hσ.2.trans τ.2.2⟩
              rw [clamp01_eq_self hσ']
              exact hN₃ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn') ⟨σ, hσ'⟩)
          rw [sub_zero, abs_of_nonneg τ.2.1] at h1
          exact h1.trans (mul_le_of_le_one_right (by positivity) τ.2.2)
        have hsplit : (Z_i (hn n) + L_s (hn n) • In) - (Z_i h + L_s h • I0) =
            (Z_i (hn n) - Z_i h) + (L_s (hn n) - L_s h) • I0 + L_s (hn n) • (In - I0) := by
          rw [sub_smul, smul_sub]; abel
        rw [hsplit]
        have h1 : ‖Z_i (hn n) - Z_i h‖ ≤ ε / 4 := by
          have := (hN₁ n ((le_max_left _ _).trans hn')).le
          rwa [dist_eq_norm] at this
        have h2 : ‖(L_s (hn n) - L_s h) • I0‖ ≤ ε / 4 := by
          rw [norm_smul, Real.norm_eq_abs]
          have hd := hN₂ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn')
          rw [Real.dist_eq] at hd
          calc |L_s (hn n) - L_s h| * ‖I0‖
              ≤ (ε / (4 * (M₀ + L_G * R + 1))) * (M₀ + L_G * R + 1) :=
                mul_le_mul hd.le (by linarith) (norm_nonneg _) (by positivity)
            _ = ε / 4 := by field_simp
        have h3 : ‖L_s (hn n) • (In - I0)‖ ≤ ε / 4 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hLs_bd (hn n) (hhn n)).1]
          calc L_s (hn n) * ‖In - I0‖
              ≤ (L_max + 1) * (ε / (4 * (L_max + 1))) :=
                mul_le_mul ((hLs_bd (hn n) (hhn n)).2.trans (by linarith)) hIdiff
                  (norm_nonneg _) (by positivity)
            _ = ε / 4 := by field_simp
        calc ‖(Z_i (hn n) - Z_i h) + (L_s (hn n) - L_s h) • I0 + L_s (hn n) • (In - I0)‖
            ≤ ‖(Z_i (hn n) - Z_i h) + (L_s (hn n) - L_s h) • I0‖ +
                ‖L_s (hn n) • (In - I0)‖ := norm_add_le _ _
          _ ≤ ‖Z_i (hn n) - Z_i h‖ + ‖(L_s (hn n) - L_s h) • I0‖ +
                ‖L_s (hn n) • (In - I0)‖ := add_le_add (norm_add_le _ _) le_rfl
          _ ≤ ε / 4 + ε / 4 + ε / 4 := add_le_add (add_le_add h1 h2) h3
          _ = 3 / 4 * ε := by ring
      linarith
    have hsol_t : Tendsto (fun n => sol (hn n)) atTop (𝓝 (sol h)) :=
      hcont_sol hn h hhn hh hT_tend
    refine ⟨hsol_t, fun ε hε => ?_⟩
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hsol_t (ε / (2 * (L_G + 1))) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hG_t (ε / 2) (by positivity)
    refine ⟨max N₁ N₂, fun n hn' σ => ?_⟩
    have h1 : ‖G (hn n) σ (sol (hn n) σ) - G (hn n) σ (sol h σ)‖ ≤ ε / 2 := by
      have hlip := hGlip (hn n) (hhn n) σ σ.2 (sol (hn n) σ) (sol h σ)
        ((ContinuousMap.norm_coe_le_norm _ _).trans (hsol (hn n) (hhn n)).1)
        ((ContinuousMap.norm_coe_le_norm _ _).trans (hsol h hh).1)
      have hdist : ‖sol (hn n) σ - sol h σ‖ ≤ ε / (2 * (L_G + 1)) := by
        have hd : ‖sol (hn n) - sol h‖ ≤ ε / (2 * (L_G + 1)) := by
          have := (hN₁ n ((le_max_left _ _).trans hn')).le
          rwa [dist_eq_norm] at this
        exact (ContinuousMap.norm_coe_le_norm (sol (hn n) - sol h) σ).trans hd
      calc ‖G (hn n) σ (sol (hn n) σ) - G (hn n) σ (sol h σ)‖
          ≤ L_G * ‖sol (hn n) σ - sol h σ‖ := hlip
        _ ≤ (L_G + 1) * (ε / (2 * (L_G + 1))) :=
            mul_le_mul (by linarith) hdist (norm_nonneg _) (by positivity)
        _ = ε / 2 := by field_simp
    have h2 : ‖G (hn n) σ (sol h σ) - G h σ (sol h σ)‖ ≤ ε / 2 :=
      hN₂ n ((le_max_right _ _).trans hn') σ
    calc ‖G (hn n) σ (sol (hn n) σ) - G h σ (sol h σ)‖
        = ‖(G (hn n) σ (sol (hn n) σ) - G (hn n) σ (sol h σ)) +
            (G (hn n) σ (sol h σ) - G h σ (sol h σ))‖ := by abel_nf
      _ ≤ ‖G (hn n) σ (sol (hn n) σ) - G (hn n) σ (sol h σ)‖ +
          ‖G (hn n) σ (sol h σ) - G h σ (sol h σ)‖ := norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
      _ = ε := add_halves ε

/-! ### 3. Periodization stretched-exponential tail sum (`sqg.tex` line 2357) -/

/-- **Periodization tail summation bound** (`sqg.tex` line 2357):
for `0 < α`, `0 < N`, `0 < Λ`, and any horizontal derivative order `k : ℕ`,
`∑_{|n/N| > Λ} |n/N|^k exp(-α √|n/N|) ≤ C(k, α, N) exp(-(α/2) √Λ)` with explicit constant
`C(k, α, N) = 4 N² (2k + 4)! / (α / 2)^{2k + 4}`. -/
theorem periodization_tail_sum_le {α N Λ : ℝ} (hα : 0 < α) (hN : 0 < N) (hΛ : 0 < Λ) (k : ℕ) :
    (∑' n : ℤ, if Λ < |(n : ℝ) / N|
        then |(n : ℝ) / N| ^ k * exp (-α * √|(n : ℝ) / N|) else 0) ≤
      (4 * N ^ 2 * (Nat.factorial (2 * k + 4) : ℝ) / (α / 2) ^ (2 * k + 4)) *
        exp (-(α / 2) * √Λ) := by
  set M : ℝ := (Nat.factorial (2 * k + 4) : ℝ) / (α / 2) ^ (2 * k + 4)
  have hM_nn : 0 ≤ M := by positivity
  have hpt : ∀ n : ℤ,
      (if Λ < |(n : ℝ) / N| then |(n : ℝ) / N| ^ k * exp (-α * √|(n : ℝ) / N|) else 0) ≤
        (M * N ^ 2 * exp (-(α / 2) * √Λ)) * (if n = 0 then 0 else ((n : ℝ) ^ 2)⁻¹) := by
    intro n
    split_ifs with hgt hn0
    · subst hn0; simp at hgt; linarith
    · set x := |(n : ℝ) / N|
      have hx_pos : 0 < x := lt_trans hΛ hgt
      have hfac := Real.pow_div_factorial_le_exp ((α / 2) * √x) (by positivity) (2 * k + 4)
      have hsqrt_pow : (√x) ^ (2 * k + 4) = x ^ (k + 2) := by
        rw [show 2 * k + 4 = 2 * (k + 2) by ring, pow_mul, Real.sq_sqrt hx_pos.le]
      have hbound1 : x ^ (k + 2) * exp (-(α / 2) * √x) ≤ M := by
        have hmul : ((α / 2) * √x) ^ (2 * k + 4) / (Nat.factorial (2 * k + 4) : ℝ) *
            exp (-((α / 2) * √x)) ≤ 1 := by
          calc ((α / 2) * √x) ^ (2 * k + 4) / (Nat.factorial (2 * k + 4) : ℝ) *
                exp (-((α / 2) * √x))
              ≤ exp ((α / 2) * √x) * exp (-((α / 2) * √x)) :=
                mul_le_mul_of_nonneg_right hfac (exp_pos _).le
            _ = 1 := by rw [← exp_add]; simp
        dsimp only [M]
        rw [le_div_iff₀ (by positivity)]
        have hrew : x ^ (k + 2) * exp (-(α / 2) * √x) * (α / 2) ^ (2 * k + 4) =
            (Nat.factorial (2 * k + 4) : ℝ) *
              (((α / 2) * √x) ^ (2 * k + 4) / (Nat.factorial (2 * k + 4) : ℝ) *
                exp (-((α / 2) * √x))) := by
          rw [mul_pow, hsqrt_pow, neg_mul]
          have hfac_ne : (Nat.factorial (2 * k + 4) : ℝ) ≠ 0 := by positivity
          field_simp
        rw [hrew]
        exact mul_le_of_le_one_right (by positivity) hmul
      have hbound2 : exp (-(α / 2) * √x) ≤ exp (-(α / 2) * √Λ) :=
        exp_le_exp.mpr (by
          have hsq : √Λ ≤ √x := Real.sqrt_le_sqrt hgt.le
          nlinarith)
      have hprod : x ^ (k + 2) * exp (-α * √x) ≤ M * exp (-(α / 2) * √Λ) := by
        have hcomb : (x ^ (k + 2) * exp (-(α / 2) * √x)) * exp (-(α / 2) * √x) =
            x ^ (k + 2) * exp (-α * √x) := by
          rw [mul_assoc, ← exp_add]; congr 2; ring
        rw [← hcomb]
        exact mul_le_mul hbound1 hbound2 (exp_pos _).le hM_nn
      have hx2 : x ^ 2 = (n : ℝ) ^ 2 / N ^ 2 := by
        dsimp only [x]; rw [sq_abs, div_pow]
      have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
      have hdiv : x ^ k * exp (-α * √x) ≤ (M * exp (-(α / 2) * √Λ)) / x ^ 2 := by
        rw [le_div_iff₀ hx2_pos]
        calc x ^ k * exp (-α * √x) * x ^ 2 = x ^ (k + 2) * exp (-α * √x) := by
              rw [pow_add]; ring
          _ ≤ M * exp (-(α / 2) * √Λ) := hprod
      have hrew_rhs : (M * exp (-(α / 2) * √Λ)) / x ^ 2 =
          (M * N ^ 2 * exp (-(α / 2) * √Λ)) * ((n : ℝ) ^ 2)⁻¹ := by
        rw [hx2]
        have hn_ne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn0
        have hN_ne : N ≠ 0 := hN.ne'
        field_simp
      rwa [hrew_rhs] at hdiv
    · simp
    · positivity
  have hsum_nat : Summable (fun m : ℕ => ((m + 1 : ℝ) ^ 2)⁻¹) ∧
      (∑' m : ℕ, ((m + 1 : ℝ) ^ 2)⁻¹) ≤ 2 := by
    have hsum : Summable (fun m : ℕ => ((m + 1 : ℝ) ^ 2)⁻¹) := by
      have h1 : Summable (fun m : ℕ => (1 : ℝ) / ((m : ℝ) ^ 2)) := by
        have := Real.summable_one_div_nat_rpow.2 (show (1 : ℝ) < 2 by norm_num)
        simpa only [rpow_two] using this
      have h2 := (summable_nat_add_iff 1).2 h1
      simpa only [one_div, Nat.cast_add, Nat.cast_one] using h2
    refine ⟨hsum, ?_⟩
    have hpart : ∀ K : ℕ, ∑ m ∈ Finset.range (K + 1), ((m + 1 : ℝ) ^ 2)⁻¹ ≤ 2 - 1 / (K + 1 : ℝ) := by
      intro K
      induction K with
      | zero => simp; norm_num
      | succ K ih =>
        rw [Finset.sum_range_succ]
        have hK1 : (0 : ℝ) < K + 1 := by positivity
        have hK2 : (0 : ℝ) < K + 2 := by positivity
        have hstep : (((K + 1 : ℕ) + 1 : ℝ) ^ 2)⁻¹ ≤ 1 / (K + 1 : ℝ) - 1 / ((K + 1 : ℕ) + 1 : ℝ) := by
          push_cast
          have h1 : 1 / (K + 1 : ℝ) - 1 / ((K : ℝ) + 1 + 1) =
              1 / (((K : ℝ) + 1) * ((K : ℝ) + 2)) := by
            field_simp; ring
          rw [h1, one_div]
          exact inv_anti₀ (by positivity) (by nlinarith)
        linarith
    exact hsum.tsum_le_of_sum_range_le fun K => by
      cases K with
      | zero => simp
      | succ K =>
        have := hpart K
        have : (0 : ℝ) ≤ 1 / (K + 1 : ℝ) := by positivity
        linarith
  have hsum_int : Summable (fun n : ℤ => if n = 0 then (0 : ℝ) else ((n : ℝ) ^ 2)⁻¹) ∧
      (∑' n : ℤ, if n = 0 then (0 : ℝ) else ((n : ℝ) ^ 2)⁻¹) ≤ 4 := by
    let g : ℤ → ℝ := fun n => if n = 0 then 0 else ((n : ℝ) ^ 2)⁻¹
    have hg_nn : ∀ n : ℤ, 0 ≤ g n := fun n => by dsimp only [g]; split_ifs <;> positivity
    have hg_pos_succ : (fun m : ℕ => g ((m + 1 : ℕ) : ℤ)) = fun m : ℕ => ((m + 1 : ℝ) ^ 2)⁻¹ := by
      ext m
      have hne : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
      simp only [g, hne, ↓reduceIte]; push_cast; rfl
    have hpos_sum : Summable (fun m : ℕ => g (m : ℤ)) :=
      (summable_nat_add_iff 1).1 (hg_pos_succ ▸ hsum_nat.1)
    have hneg_eq : (fun m : ℕ => g (-(m : ℤ))) = fun m : ℕ => g (m : ℤ) := by
      ext m; dsimp only [g]
      by_cases hm : (m : ℤ) = 0
      · simp [hm]
      · have hne : -(m : ℤ) ≠ 0 := neg_ne_zero.2 hm
        simp only [hm, hne, ↓reduceIte, Int.cast_neg, neg_sq]
    have htot_sum : Summable g :=
      summable_int_iff_summable_nat_and_neg.2 ⟨hpos_sum, hneg_eq ▸ hpos_sum⟩
    refine ⟨htot_sum, Real.tsum_le_of_sum_le hg_nn fun S => ?_⟩
    set K : ℕ := S.sup Int.natAbs + 1
    let Spos : Finset ℤ := (Finset.range K).image (fun m : ℕ => ((m + 1 : ℕ) : ℤ))
    let Sneg : Finset ℤ := (Finset.range K).image (fun m : ℕ => -((m + 1 : ℕ) : ℤ))
    have hsub : S.filter (fun n => n ≠ 0) ⊆ Spos ∪ Sneg := by
      intro n hn
      obtain ⟨hnS, hn0⟩ := Finset.mem_filter.1 hn
      have hlt : n.natAbs < K := Nat.lt_succ_of_le (Finset.le_sup (f := Int.natAbs) hnS)
      have hpos_abs : 1 ≤ n.natAbs := Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 hn0)
      rcases lt_or_gt_of_ne hn0 with hlt0 | hgt0
      · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨n.natAbs - 1,
          Finset.mem_range.2 (by omega), ?_⟩)
        omega
      · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨n.natAbs - 1,
          Finset.mem_range.2 (by omega), ?_⟩)
        omega
    have hsum_eq : ∑ n ∈ S, g n = ∑ n ∈ S.filter (fun n => n ≠ 0), g n := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun n => n ≠ 0)]
      have hzero : ∑ n ∈ S.filter (fun n => ¬ n ≠ 0), g n = 0 :=
        Finset.sum_eq_zero fun n hn => by
          have : n = 0 := not_not.1 (Finset.mem_filter.1 hn).2
          simp [g, this]
      linarith
    have hsum_pos : ∑ n ∈ Spos, g n ≤ 2 := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
      have hrew : ∑ m ∈ Finset.range K, g ((m + 1 : ℕ) : ℤ) =
          ∑ m ∈ Finset.range K, ((m + 1 : ℝ) ^ 2)⁻¹ :=
        Finset.sum_congr rfl fun m _ => congrFun hg_pos_succ m
      rw [hrew]
      exact (hsum_nat.1.sum_le_tsum (Finset.range K) (fun m _ => by positivity)).trans hsum_nat.2
    have hsum_neg : ∑ n ∈ Sneg, g n ≤ 2 := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
      have hrew : ∑ m ∈ Finset.range K, g (-((m + 1 : ℕ) : ℤ)) =
          ∑ m ∈ Finset.range K, ((m + 1 : ℝ) ^ 2)⁻¹ :=
        Finset.sum_congr rfl fun m _ => by
          have hne : -((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
          simp only [g, hne, ↓reduceIte]; push_cast; rw [neg_sq]
      rw [hrew]
      exact (hsum_nat.1.sum_le_tsum (Finset.range K) (fun m _ => by positivity)).trans hsum_nat.2
    have hdisj : Disjoint Spos Sneg := Finset.disjoint_left.2 fun n hn1 hn2 => by
      obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.1 hn1
      obtain ⟨m₂, _, h2⟩ := Finset.mem_image.1 hn2
      omega
    calc ∑ n ∈ S, g n = ∑ n ∈ S.filter (fun n => n ≠ 0), g n := hsum_eq
      _ ≤ ∑ n ∈ Spos ∪ Sneg, g n := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hg_nn n)
      _ = (∑ n ∈ Spos, g n) + (∑ n ∈ Sneg, g n) := Finset.sum_union hdisj
      _ ≤ 2 + 2 := add_le_add hsum_pos hsum_neg
      _ = 4 := by norm_num
  have hrhs_sum : Summable (fun n : ℤ =>
      (M * N ^ 2 * exp (-(α / 2) * √Λ)) * (if n = 0 then 0 else ((n : ℝ) ^ 2)⁻¹)) :=
    hsum_int.1.mul_left _
  have hlhs_sum : Summable (fun n : ℤ =>
      if Λ < |(n : ℝ) / N| then |(n : ℝ) / N| ^ k * exp (-α * √|(n : ℝ) / N|) else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) hpt hrhs_sum
  calc (∑' n : ℤ, if Λ < |(n : ℝ) / N|
          then |(n : ℝ) / N| ^ k * exp (-α * √|(n : ℝ) / N|) else 0)
      ≤ ∑' n : ℤ, (M * N ^ 2 * exp (-(α / 2) * √Λ)) *
          (if n = 0 then 0 else ((n : ℝ) ^ 2)⁻¹) := hlhs_sum.tsum_le_tsum hpt hrhs_sum
    _ = (M * N ^ 2 * exp (-(α / 2) * √Λ)) *
          (∑' n : ℤ, if n = 0 then 0 else ((n : ℝ) ^ 2)⁻¹) := tsum_mul_left
    _ ≤ (M * N ^ 2 * exp (-(α / 2) * √Λ)) * 4 :=
          mul_le_mul_of_nonneg_left hsum_int.2 (by positivity)
    _ = (4 * N ^ 2 * (Nat.factorial (2 * k + 4) : ℝ) / (α / 2) ^ (2 * k + 4)) *
          exp (-(α / 2) * √Λ) := by dsimp only [M]; ring

/-! ### 4. Potential expansion Taylor remainder justification (`sqg.tex` line 2296) -/

/-- Near-diagonal distance lower bound for the 1D potential perturbation `(r, y + t)`:
if `|t| ≤ √(r² + y²) / 2`, then `√(r² + (y + t)²) ≥ √(r² + y²) / 2` (`sqg.tex` line 2296). -/
theorem slowpot_dist_lower {r y t : ℝ} (ht : |t| ≤ √(r ^ 2 + y ^ 2) / 2) :
    √(r ^ 2 + y ^ 2) / 2 ≤ √(r ^ 2 + (y + t) ^ 2) := by
  have hρ : 0 ≤ √(r ^ 2 + y ^ 2) := Real.sqrt_nonneg _
  rw [← Real.sqrt_sq (by linarith : 0 ≤ √(r ^ 2 + y ^ 2) / 2)]
  apply Real.sqrt_le_sqrt
  have hsq : (√(r ^ 2 + y ^ 2) / 2) ^ 2 = (r ^ 2 + y ^ 2) / 4 := by
    rw [div_pow, Real.sq_sqrt (add_nonneg (sq_nonneg r) (sq_nonneg y))]; norm_num
  rw [hsq]
  have hy : |y| ≤ √(r ^ 2 + y ^ 2) := Real.abs_le_sqrt (by nlinarith [sq_nonneg r])
  have hyt : |y * t| ≤ (r ^ 2 + y ^ 2) / 2 := by
    rw [abs_mul]
    calc |y| * |t| ≤ √(r ^ 2 + y ^ 2) * (√(r ^ 2 + y ^ 2) / 2) :=
          mul_le_mul hy ht (abs_nonneg _) hρ
      _ = (√(r ^ 2 + y ^ 2) ^ 2) / 2 := by ring
      _ = (r ^ 2 + y ^ 2) / 2 := by rw [Real.sq_sqrt (add_nonneg (sq_nonneg r) (sq_nonneg y))]
  have hyt_lo := (abs_le.1 hyt).1
  have ht2_lo : 0 ≤ t ^ 2 := sq_nonneg t
  nlinarith [sq_nonneg r, sq_nonneg y]

/-- Exact 1D Taylor remainder bound justifying `(e:slowpot)` (`sqg.tex` line 2296) for any sign
of the displacement `Δ : ℝ`: if `f : ℝ → ℝ` is `C^{n+1}` and `|f^{(n+1)}(y + t Δ)| ≤ B` on
`t ∈ [0, 1]`, then
`|f (y + Δ) - ∑_{k=0}^n f^{(k)}(y) / k! · Δ^k| ≤ B * |Δ|^(n+1) / n!`. -/
theorem slowpot_taylor_remainder_bound {f : ℝ → ℝ} {y Δ B : ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n + 1) f)
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv (n + 1) f (y + t * Δ)| ≤ B) :
    |f (y + Δ) - ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f y / (Nat.factorial k : ℝ) * Δ ^ k| ≤
      B * |Δ| ^ (n + 1) / (Nat.factorial n : ℝ) := by
  let g : ℝ → ℝ := fun t => f (y + t * Δ)
  have hiter : ∀ k ≤ n + 1, ∀ t : ℝ,
      iteratedDeriv k g t = Δ ^ k * iteratedDeriv k f (y + t * Δ) := by
    intro k
    induction k with
    | zero => intro _ t; simp [g]
    | succ k ih =>
      intro hk t
      have hfk_diff : Differentiable ℝ (iteratedDeriv k f) :=
        hf.differentiable_iteratedDeriv k (by exact_mod_cast (Nat.lt_of_succ_le hk))
      have hfun : iteratedDeriv k g = fun s => Δ ^ k * iteratedDeriv k f (y + s * Δ) := by
        ext s; exact ih (Nat.le_of_succ_le hk) s
      rw [iteratedDeriv_succ, hfun]
      have hlin : HasDerivAt (fun s => y + s * Δ) Δ t := by
        simpa using ((hasDerivAt_id t).mul_const Δ).const_add y
      have hcomp : HasDerivAt (fun s => iteratedDeriv k f (y + s * Δ))
          (deriv (iteratedDeriv k f) (y + t * Δ) * Δ) t := by
        simpa [Function.comp_def] using (hfk_diff (y + t * Δ)).hasDerivAt.comp t hlin
      have hmul := hcomp.const_mul (Δ ^ k)
      rw [hmul.deriv, iteratedDeriv_succ, pow_succ]
      ring
  have hg_cd : ContDiff ℝ (n + 1) g :=
    hf.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hbound := taylor_mean_remainder_bound (f := g) (a := (0 : ℝ)) (b := 1) (x := 1)
    (n := n) (C := B * |Δ| ^ (n + 1)) hg_cd.contDiffOn (right_mem_Icc.2 zero_le_one)
    (fun u hu => by
      rw [Real.norm_eq_abs, iteratedDerivWithin_eq_iteratedDeriv huniq hg_cd.contDiffAt hu,
        hiter (n + 1) le_rfl u, abs_mul, abs_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB u hu) (pow_nonneg (abs_nonneg Δ) _))
  have htaylor_sum : ∀ m : ℕ, taylorWithinEval g m (Icc (0 : ℝ) 1) 0 1 =
      ∑ k ∈ Finset.range (m + 1),
        (Nat.factorial k : ℝ)⁻¹ * iteratedDerivWithin k g (Icc (0 : ℝ) 1) 0 := by
    intro m
    induction m with
    | zero =>
      simp [taylor_within_zero_eval]
    | succ m ih =>
      rw [taylorWithinEval_succ, ih]
      conv_rhs => rw [Finset.sum_range_succ, Nat.factorial_succ]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, sub_zero, one_pow, mul_one, smul_eq_mul]
  have htaylor : taylorWithinEval g n (Icc (0 : ℝ) 1) 0 1 =
      ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f y / (Nat.factorial k : ℝ) * Δ ^ k := by
    rw [htaylor_sum n]
    apply Finset.sum_congr rfl
    intro k hk
    have hk_le : k ≤ n + 1 := (Finset.mem_range.1 hk).le
    rw [iteratedDerivWithin_eq_iteratedDeriv huniq
      ((hg_cd.of_le (by exact_mod_cast hk_le)).contDiffAt) (left_mem_Icc.2 zero_le_one),
      hiter k hk_le 0]
    simp only [zero_mul, add_zero]
    ring
  have hg1 : g 1 = f (y + Δ) := by simp [g]
  rw [hg1, htaylor, Real.norm_eq_abs, sub_zero, one_pow, mul_one] at hbound
  exact hbound

end SQG.Slow
