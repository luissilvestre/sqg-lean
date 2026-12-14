import Sqg.Defs
import Sqg.Skeleton.Data
import Sqg.ExternalResults

open Real
open scoped ContDiff

namespace SQG

/-- **Theorem 1.1 of `sqg.tex`.** There is a smooth, periodic, zero-average initial datum
`θ₀` for which the smooth solution of SQG does not exist up to some finite time `T`
(that is, the maximal time of existence satisfies `T_* ≤ T < ∞`). Moreover `θ₀` is even,
has a strict maximum at the origin (unique on the torus), and all its derivatives of
positive order vanish at the origin. -/
theorem sqg_blowup :
    ∃ θ₀ : ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ θ₀ ∧ Periodic2 θ₀ ∧
      (∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π), θ₀ (x, y)) = 0 ∧
      (∀ x, θ₀ (-x) = θ₀ x) ∧
      (∀ x : ℝ × ℝ, (∀ m n : ℤ, x ≠ (2 * π * m, 2 * π * n)) → θ₀ x < θ₀ 0) ∧
      (∀ n : ℕ, 1 ≤ n → iteratedFDeriv ℝ n θ₀ 0 = 0) ∧
      ∃ T : ℝ, 0 < T ∧ ¬ ∃ θ : ℝ → ℝ × ℝ → ℝ, IsSmoothSolution θ₀ T θ := by
  obtain ⟨θ₀, hθ₀⟩ := exists_blowup_datum
  obtain ⟨c, ⟨h1, h2, h3, h4, h5, h6⟩, hmean⟩ := hθ₀.sub_average
  exact ⟨_, h1, h2, hmean, h3, h4, h5, h6⟩

private theorem isSmoothSolution_mono {θ₀ : ℝ × ℝ → ℝ} {T₁ T₂ : ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    (h : IsSmoothSolution θ₀ T₂ θ) (hle : T₁ ≤ T₂) : IsSmoothSolution θ₀ T₁ θ := by
  obtain ⟨hsm, hper, h0, u, hu, heq⟩ := h
  have hsub : Set.Ico 0 T₁ ⊆ Set.Ico 0 T₂ := fun t ht => ⟨ht.1, lt_of_lt_of_le ht.2 hle⟩
  exact ⟨hsm.mono (Set.prod_mono hsub subset_rfl), fun t ht => hper t (hsub ht), h0, u,
    fun t ht => hu t (hsub ht), fun t ht x => heq t ⟨ht.1, lt_of_lt_of_le ht.2 hle⟩ x⟩

private theorem isSmoothSolution_unique {θ₀ : ℝ × ℝ → ℝ} {T₁ T₂ : ℝ} {θ₁ θ₂ : ℝ → ℝ × ℝ → ℝ}
    (h₁ : IsSmoothSolution θ₀ T₁ θ₁) (h₂ : IsSmoothSolution θ₀ T₂ θ₂)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < T₁) (ht2 : t < T₂) : θ₁ t = θ₂ t := by
  let Tm := (t + min T₁ T₂) / 2
  have hlt : t < min T₁ T₂ := lt_min ht1 ht2
  have hTm_lt : Tm < min T₁ T₂ := by dsimp [Tm]; linarith
  have hTm1 : Tm < T₁ := lt_of_lt_of_le hTm_lt (min_le_left T₁ T₂)
  have hTm2 : Tm < T₂ := lt_of_lt_of_le hTm_lt (min_le_right T₁ T₂)
  have htTm : t ≤ Tm := by dsimp [Tm]; linarith
  obtain ⟨u₁, hu₁⟩ := h₁.restrict hTm1
  obtain ⟨u₂, hu₂⟩ := h₂.restrict hTm2
  exact hu₁.unique hu₂ t ⟨ht0, htTm⟩

/-- **Theorem 1.1 of `sqg.tex` (full statement, conditional on Category B1 external results
`CMT_local_existence` and `CMT_bkm_criterion`).**

Combines `sqg_blowup` with the classical Constantin–Majda–Tabak (1994) local smooth existence
and BKM/CMT continuation theorems (`Sqg/ExternalResults.lean`) and the already-verified
uniqueness theorem (`SmoothSolutionOn.unique`) to produce a finite maximal smooth existence time
`0 < T_* < ∞` and a smooth solution `θ` on `[0, T_*)` satisfying
`∫_0^{T_*} ‖∇θ(t, ·)‖_{L^∞} dt = +∞`. -/
theorem sqg_blowup_full :
    ∃ θ₀ : ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ θ₀ ∧ Periodic2 θ₀ ∧
      (∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π), θ₀ (x, y)) = 0 ∧
      (∀ x, θ₀ (-x) = θ₀ x) ∧
      (∀ x : ℝ × ℝ, (∀ m n : ℤ, x ≠ (2 * π * m, 2 * π * n)) → θ₀ x < θ₀ 0) ∧
      (∀ n : ℕ, 1 ≤ n → iteratedFDeriv ℝ n θ₀ 0 = 0) ∧
      ∃ (Tstar : ℝ) (θ : ℝ → ℝ × ℝ → ℝ),
        0 < Tstar ∧
        IsSmoothSolution θ₀ Tstar θ ∧
        (∀ T' : ℝ, Tstar < T' → ¬ ∃ θ' : ℝ → ℝ × ℝ → ℝ, IsSmoothSolution θ₀ T' θ') ∧
        (∫⁻ t in Set.Ico 0 Tstar, ⨆ x : ℝ × ℝ, ENNReal.ofReal ‖fderiv ℝ (θ t) x‖) = ⊤ := by
  classical
  obtain ⟨θ₀, hsm, hper, hmean, heven, hmax, hflat, Tfail, hTfail_pos, hno⟩ := sqg_blowup
  refine ⟨θ₀, hsm, hper, hmean, heven, hmax, hflat, ?_⟩
  let S : Set ℝ := {T : ℝ | 0 < T ∧ ∃ θ : ℝ → ℝ × ℝ → ℝ, IsSmoothSolution θ₀ T θ}
  have hS_ne : S.Nonempty := by
    obtain ⟨T₀, hT₀, θ, hθ⟩ := CMT_local_existence hsm hper
    exact ⟨T₀, hT₀, θ, hθ⟩
  have hS_bdd : BddAbove S := by
    refine ⟨Tfail, fun T hT => ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨_, θ, hθ⟩ := hT
    exact hno ⟨θ, isSmoothSolution_mono hθ hlt.le⟩
  set Tstar := sSup S
  have hTstar_pos : 0 < Tstar := by
    obtain ⟨T₀, hT₀⟩ := hS_ne
    exact lt_of_lt_of_le hT₀.1 (le_csSup hS_bdd hT₀)
  have hmax_Tstar : ∀ T' : ℝ, Tstar < T' → ¬ ∃ θ' : ℝ → ℝ × ℝ → ℝ, IsSmoothSolution θ₀ T' θ' := by
    intro T' hT' h
    have hmem : T' ∈ S := ⟨lt_trans hTstar_pos hT', h⟩
    exact not_le.mpr hT' (le_csSup hS_bdd hmem)
  -- Glue solutions on `[0, T₁)` for `T₁ ∈ S` into a maximal solution on `[0, Tstar)`.
  have hex : ∀ t : ℝ, t ∈ Set.Ico 0 Tstar →
      ∃ (T₁ : ℝ) (θ₁ : ℝ → ℝ × ℝ → ℝ) (u₁ : ℝ → ℝ × ℝ → ℝ × ℝ),
        t < T₁ ∧ IsSmoothSolution θ₀ T₁ θ₁ ∧
        (∀ s ∈ Set.Ico 0 T₁, IsSQGVelocity (θ₁ s) (u₁ s)) ∧
        ∀ s ∈ Set.Ioo 0 T₁, ∀ x : ℝ × ℝ,
          deriv (fun r => θ₁ r x) s + fderiv ℝ (θ₁ s) x (u₁ s x) = 0 := by
    intro t ht
    obtain ⟨T₁, hT₁S, htT₁⟩ := exists_lt_of_lt_csSup hS_ne ht.2
    obtain ⟨_, θ₁, hθ₁⟩ := hT₁S
    have ⟨_, _, _, u₁, hu₁, heq₁⟩ := hθ₁
    exact ⟨T₁, θ₁, u₁, htT₁, hθ₁, hu₁, heq₁⟩
  let θ : ℝ → ℝ × ℝ → ℝ := fun t =>
    if ht : t ∈ Set.Ico 0 Tstar then (hex t ht).choose_spec.choose t else fun _ => 0
  let u : ℝ → ℝ × ℝ → ℝ × ℝ := fun t =>
    if ht : t ∈ Set.Ico 0 Tstar then (hex t ht).choose_spec.choose_spec.choose t else fun _ => 0
  have hagree : ∀ (T₁ : ℝ) (θ₁ : ℝ → ℝ × ℝ → ℝ) (u₁ : ℝ → ℝ × ℝ → ℝ × ℝ),
      IsSmoothSolution θ₀ T₁ θ₁ →
      (∀ s ∈ Set.Ico 0 T₁, IsSQGVelocity (θ₁ s) (u₁ s)) →
      ∀ s ∈ Set.Ico 0 (min T₁ Tstar), θ s = θ₁ s ∧ u s = u₁ s := by
    intro T₁ θ₁ u₁ hθ₁ hu₁ s hs
    have hs_star : s ∈ Set.Ico 0 Tstar := ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
    have hs_1 : s < T₁ := lt_of_lt_of_le hs.2 (min_le_left _ _)
    have hsp := (hex s hs_star).choose_spec.choose_spec.choose_spec
    have hθs : (hex s hs_star).choose_spec.choose s = θ₁ s :=
      isSmoothSolution_unique hsp.2.1 hθ₁ hs.1 hsp.1 hs_1
    have hθ_eq : θ s = θ₁ s := by
      simp only [θ, dite_eq_left_of_eq_true (eq_true hs_star)]
      exact hθs
    have hu_eq : u s = u₁ s := by
      simp only [u, dite_eq_left_of_eq_true (eq_true hs_star)]
      have hv1 := hsp.2.2.1 s ⟨hs.1, hsp.1⟩
      have hv2 := hu₁ s ⟨hs.1, hs_1⟩
      rw [hθs] at hv1
      exact hv1.unique hv2
    exact ⟨hθ_eq, hu_eq⟩
  have hθ_sol : IsSmoothSolution θ₀ Tstar θ := by
    refine ⟨?_, ?_, ?_, u, ?_, ?_⟩
    · -- ContDiffOn ℝ ∞ on [0, Tstar) × univ
      intro p hp
      obtain ⟨T₁, θ₁, u₁, hpT₁, hθ₁, hu₁, _⟩ := hex p.1 hp.1
      have hT₁_le : T₁ ≤ Tstar := le_csSup hS_bdd ⟨lt_of_le_of_lt hp.1.1 hpT₁, θ₁, hθ₁⟩
      have hmin : min T₁ Tstar = T₁ := min_eq_left hT₁_le
      have h1 : ContDiffWithinAt ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => θ₁ q.1 q.2)
          (Set.Ico 0 Tstar ×ˢ Set.univ) p := by
        have hopen : {q : ℝ × (ℝ × ℝ) | q.1 < T₁} ∈ nhds p :=
          (isOpen_lt continuous_fst continuous_const).mem_nhds hpT₁
        have hsub : (Set.Ico 0 Tstar ×ˢ Set.univ) ∩ {q : ℝ × (ℝ × ℝ) | q.1 < T₁} ⊆
            Set.Ico 0 T₁ ×ˢ Set.univ := fun q hq => ⟨⟨hq.1.1.1, hq.2⟩, Set.mem_univ _⟩
        exact (hθ₁.1 p ⟨⟨hp.1.1, hpT₁⟩, Set.mem_univ _⟩).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (inter_mem_nhdsWithin _ hopen) hsub)
      refine h1.congr_of_eventuallyEq ?_ ?_
      · have hopen : {q : ℝ × (ℝ × ℝ) | q.1 < T₁} ∈ nhds p :=
          (isOpen_lt continuous_fst continuous_const).mem_nhds hpT₁
        filter_upwards [inter_mem_nhdsWithin (Set.Ico 0 Tstar ×ˢ Set.univ) hopen] with q hq
        have hq1 : q.1 ∈ Set.Ico 0 (min T₁ Tstar) := by
          rw [hmin]; exact ⟨hq.1.1.1, hq.2⟩
        exact congrFun (hagree T₁ θ₁ u₁ hθ₁ hu₁ q.1 hq1).1 q.2
      · have hp1 : p.1 ∈ Set.Ico 0 (min T₁ Tstar) := by
          rw [hmin]; exact ⟨hp.1.1, hpT₁⟩
        exact congrFun (hagree T₁ θ₁ u₁ hθ₁ hu₁ p.1 hp1).1 p.2
    · -- Periodic2
      intro t ht
      obtain ⟨T₁, θ₁, u₁, htT₁, hθ₁, hu₁, _⟩ := hex t ht
      rw [(hagree T₁ θ₁ u₁ hθ₁ hu₁ t ⟨ht.1, lt_min htT₁ ht.2⟩).1]
      exact hθ₁.2.1 t ⟨ht.1, htT₁⟩
    · -- Initial condition θ 0 = θ₀
      have h0 : (0 : ℝ) ∈ Set.Ico 0 Tstar := ⟨le_rfl, hTstar_pos⟩
      obtain ⟨T₁, θ₁, u₁, h0T₁, hθ₁, hu₁, _⟩ := hex 0 h0
      rw [(hagree T₁ θ₁ u₁ hθ₁ hu₁ 0 ⟨le_rfl, lt_min h0T₁ hTstar_pos⟩).1]
      exact hθ₁.2.2.1
    · -- IsSQGVelocity
      intro t ht
      obtain ⟨T₁, θ₁, u₁, htT₁, hθ₁, hu₁, _⟩ := hex t ht
      obtain ⟨hθeq, hueq⟩ := hagree T₁ θ₁ u₁ hθ₁ hu₁ t ⟨ht.1, lt_min htT₁ ht.2⟩
      rw [hθeq, hueq]
      exact hu₁ t ⟨ht.1, htT₁⟩
    · -- PDE
      intro t ht x
      obtain ⟨T₁, θ₁, u₁, htT₁, hθ₁, hu₁, heq₁⟩ := hex t ⟨ht.1.le, ht.2⟩
      obtain ⟨hθeq, hueq⟩ := hagree T₁ θ₁ u₁ hθ₁ hu₁ t ⟨ht.1.le, lt_min htT₁ ht.2⟩
      have hderiv : deriv (fun s => θ s x) t = deriv (fun s => θ₁ s x) t := by
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [Ioo_mem_nhds ht.1 (lt_min htT₁ ht.2)] with s hs
        exact congrFun (hagree T₁ θ₁ u₁ hθ₁ hu₁ s ⟨hs.1.le, hs.2⟩).1 x
      rw [hderiv, hθeq, hueq]
      exact heq₁ t ⟨ht.1, htT₁⟩ x
  refine ⟨Tstar, θ, hTstar_pos, hθ_sol, hmax_Tstar, ?_⟩
  by_contra hfin
  obtain ⟨T', hT', θ', hθ'⟩ := CMT_bkm_criterion hsm hper hTstar_pos hθ_sol hfin
  exact hmax_Tstar T' hT' ⟨θ', hθ'⟩

end SQG
