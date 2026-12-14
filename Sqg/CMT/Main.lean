/-
# Category B1 — Main Entry Point (`CMT_local_existence_proved` & `CMT_bkm_criterion_proved`)

Combines:
- `Sqg/CMT/LocalExist.lean`: quantitative local smooth existence (`local_existence_Hs5`) and
  **Category B1a** (`CMT_local_existence_proved`).
- `Sqg/CMT/BKMBound.lean`: the BKM a priori `H^5` bound (`Hs5_bounded_of_bkm`).
- `Sqg/WellPosed/Stability.lean`: `H^4` stability (`SmoothSolutionOn.stability`), yielding
  uniqueness on overlapping intervals.

Proves **Category B1b** (`CMT_bkm_criterion_proved`), matching `SQG.CMT_bkm_criterion` in
`Sqg/ExternalResults.lean` definitionally (`rfl`).

Zero `sorry`, strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/
import Sqg.CMT.LocalExist
import Sqg.CMT.BKMBound

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Topology Filter
open scoped ContDiff

noncomputable section

namespace SQG.CMT

/-! ### Uniqueness of smooth solutions on a closed time interval -/

/-- Two smooth solutions on `[0, τ]` (`τ > 0`) with the same initial datum agree identically. -/
private lemma smoothSolutionOn_unique {θ₀ : ℝ × ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    {θ₁ θ₂ : ℝ → ℝ × ℝ → ℝ} {u₁ u₂ : ℝ → ℝ × ℝ → ℝ × ℝ}
    (h₁ : SmoothSolutionOn θ₀ τ θ₁ u₁) (h₂ : SmoothSolutionOn θ₀ τ θ₂ u₂) :
    ∀ s ∈ Icc 0 τ, θ₁ s = θ₂ s := by
  obtain ⟨K, _, hstab⟩ := h₁.stability hτ (s := 4) le_rfl
  have h0 : (fun z => θ₂ 0 z - θ₁ 0 z) = fun _ => 0 := by
    funext z; rw [h₂.init, h₁.init, sub_self]
  have hsmall : Hs 4 (fun z => θ₂ 0 z - θ₁ 0 z) * exp (K * τ) < 1 := by
    rw [h0, Hs_zero, zero_mul]; norm_num
  intro s hs
  have hle : Hs 4 (fun z => θ₂ s z - θ₁ s z) ≤ 0 := by
    have := hstab h₂ hsmall s hs
    rwa [h0, Hs_zero, zero_mul] at this
  funext z
  have hsq := sobolev_Hs ((h₂.sp hs).sub (h₁.sp hs)) (s := 4) (w := []) (by simp) z
  simp only [pdw_nil] at hsq
  have hle0 : (θ₂ s z - θ₁ s z) ^ 2 ≤ 0 :=
    hsq.trans (mul_nonpos_of_nonneg_of_nonpos sobC_nonneg hle)
  nlinarith [sq_nonneg (θ₂ s z - θ₁ s z)]

/-- Shifting a smooth solution `IsSmoothSolution θ₀ Tstar θ` to start at `t₁ ∈ [0, Tstar)` on
`[0, τ]` with `t₁ + τ < Tstar` yields a `SmoothSolutionOn (θ t₁) τ`. -/
private lemma smoothSolutionOn_shift {Tstar : ℝ}
    {θ : ℝ → ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hsm : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => θ p.1 p.2) (Ico 0 Tstar ×ˢ univ))
    (hper : ∀ t ∈ Ico 0 Tstar, Periodic2 (θ t))
    (hvel : ∀ t ∈ Ico 0 Tstar, IsSQGVelocity (θ t) (u t))
    (heqn : ∀ t ∈ Ioo 0 Tstar, ∀ x : ℝ × ℝ,
      deriv (fun s => θ s x) t + fderiv ℝ (θ t) x (u t x) = 0)
    {t₁ τ : ℝ} (ht₁ : 0 ≤ t₁) (hsum : t₁ + τ < Tstar) :
    SmoothSolutionOn (θ t₁) τ (fun s => θ (t₁ + s)) (fun s => u (t₁ + s)) where
  smooth := by
    have hshift : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (t₁ + p.1, p.2)) :=
      (contDiff_const.add contDiff_fst).prodMk contDiff_snd
    exact hsm.comp hshift.contDiffOn fun p hp =>
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
  periodic := fun s hs => hper (t₁ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  init := by simp
  vel := fun s hs => hvel (t₁ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  eqn := fun s hs x => by
    have hcomp : deriv (fun r => θ (t₁ + r) x) s = deriv (fun r => θ r x) (t₁ + s) := by
      have h1 := deriv_comp_const_add (fun r => θ r x) t₁ s
      simpa using h1
    rw [hcomp]
    exact heqn (t₁ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ x

/-- Restricting a `SmoothSolutionOn` from `[0, δ]` to `[0, τ]` (`τ ≤ δ`). -/
private lemma smoothSolutionOn_mono {θ₀ : ℝ × ℝ → ℝ} {δ τ : ℝ} (hτδ : τ ≤ δ)
    {θ : ℝ → ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (h : SmoothSolutionOn θ₀ δ θ u) :
    SmoothSolutionOn θ₀ τ θ u where
  smooth := h.smooth.mono (prod_mono (Icc_subset_Icc_right hτδ) subset_rfl)
  periodic := fun s hs => h.periodic s ⟨hs.1, hs.2.trans hτδ⟩
  init := h.init
  vel := fun s hs => h.vel s ⟨hs.1, hs.2.trans hτδ⟩
  eqn := fun s hs x => h.eqn s ⟨hs.1, lt_of_lt_of_le hs.2 hτδ⟩ x

/-! ### Category B1b — Constantin–Majda–Tabak / BKM continuation criterion -/

/-- **Category B1b — Constantin–Majda–Tabak / Beale–Kato–Majda continuation criterion for 2D SQG**
(`sqg.tex` §5.1). Matches `SQG.CMT_bkm_criterion` definitionally (`rfl`). -/
theorem CMT_bkm_criterion_proved {θ₀ : ℝ × ℝ → ℝ} (hsm : ContDiff ℝ ∞ θ₀) (hper : Periodic2 θ₀)
    {Tstar : ℝ} (hT : 0 < Tstar) {θ : ℝ → ℝ × ℝ → ℝ} (hsol : IsSmoothSolution θ₀ Tstar θ)
    (hfin : (∫⁻ t in Ico 0 Tstar, ⨆ x : ℝ × ℝ, ENNReal.ofReal ‖fderiv ℝ (θ t) x‖) ≠ ⊤) :
    ∃ T' : ℝ, Tstar < T' ∧ ∃ θ' : ℝ → ℝ × ℝ → ℝ, IsSmoothSolution θ₀ T' θ' := by
  -- Step 1: Uniform `H^5` a priori bound on `[0, T_*)`
  obtain ⟨M, hM⟩ := Hs5_bounded_of_bkm hT hsol hfin
  set δ : ℝ := existTime M
  have hδ : 0 < δ := existTime_pos M
  -- Case 1: `T_* < δ`, so local existence directly from `θ₀` extends past `T_*`
  by_cases hcase : Tstar < δ
  · have hM0 : Hs 5 θ₀ ≤ M := by
      have h0 := hM 0 ⟨le_rfl, hT⟩
      rwa [hsol.2.2.1] at h0
    have hδ_le : δ ≤ existTime (Hs 5 θ₀) := existTime_anti hM0
    obtain ⟨θ', u', hsol'⟩ := local_existence_Hs5 ⟨hsm, hper⟩ hδ hδ_le
    exact ⟨δ, hcase, θ',
      hsol'.smooth.mono (prod_mono Ico_subset_Icc_self subset_rfl),
      fun t ht => hsol'.periodic t (Ico_subset_Icc_self ht),
      hsol'.init, u',
      fun t ht => hsol'.vel t (Ico_subset_Icc_self ht),
      hsol'.eqn⟩
  -- Case 2: `δ ≤ T_*`, so launch a local smooth solution from `t₁ = T_* - δ / 2 ∈ (0, T_*)`
  push Not at hcase
  obtain ⟨hsm_θ, hper_θ, hinit_θ, u, hu_vel, heqn_θ⟩ := hsol
  set t₁ : ℝ := Tstar - δ / 2
  have ht₁_pos : 0 < t₁ := by dsimp [t₁]; linarith
  have ht₁_lt : t₁ < Tstar := by dsimp [t₁]; linarith
  have ht₁_mem : t₁ ∈ Ico 0 Tstar := ⟨ht₁_pos.le, ht₁_lt⟩
  set T' : ℝ := t₁ + δ
  have hT'_gt : Tstar < T' := by dsimp [T', t₁]; linarith
  -- Slice `θ t₁` is smooth and periodic with `Hs 5 (θ t₁) ≤ M`
  have hsp₁ : SP (θ t₁) := by
    refine ⟨?_, hper_θ t₁ ht₁_mem⟩
    have h1 : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (t₁, z)) := contDiff_prodMk_right t₁
    exact contDiffOn_univ.mp (hsm_θ.comp h1.contDiffOn fun _ _ => ⟨ht₁_mem, mem_univ _⟩)
  have hδ_le : δ ≤ existTime (Hs 5 (θ t₁)) := existTime_anti (hM t₁ ht₁_mem)
  obtain ⟨θ_ext, u_ext, hsol_ext⟩ := local_existence_Hs5 hsp₁ hδ hδ_le
  -- Agreement on `[t₁, T_*)` by `H^4` uniqueness
  have hagree : ∀ t ∈ Ico t₁ Tstar, θ t = θ_ext (t - t₁) := by
    intro t ht
    by_cases heq : t = t₁
    · subst heq; simp [hsol_ext.init]
    · have hτ : 0 < t - t₁ := sub_pos.mpr (lt_of_le_of_ne ht.1 (Ne.symm heq))
      have hsum : t₁ + (t - t₁) < Tstar := by linarith [ht.2]
      have hτδ : t - t₁ ≤ δ := by dsimp [t₁]; linarith [ht.2]
      have h₁ := smoothSolutionOn_shift hsm_θ hper_θ hu_vel heqn_θ ht₁_pos.le hsum
      have h₂ := smoothSolutionOn_mono hτδ hsol_ext
      have huniq := smoothSolutionOn_unique hτ h₁ h₂ (t - t₁) ⟨hτ.le, le_rfl⟩
      simpa [add_sub_cancel] using huniq
  -- Glue `θ` on `[0, T_*)` and `θ_ext (· - t₁)` on `[T_*, T')`
  let θ' : ℝ → ℝ × ℝ → ℝ := fun t x => if t < Tstar then θ t x else θ_ext (t - t₁) x
  let u' : ℝ → ℝ × ℝ → ℝ × ℝ := fun t x => if t < Tstar then u t x else u_ext (t - t₁) x
  have hθ'_left : ∀ t < Tstar, θ' t = θ t := fun t ht => by
    funext x; simp [θ', ht]
  have hθ'_right : ∀ t ∈ Ico t₁ T', θ' t = θ_ext (t - t₁) := fun t ht => by
    funext x; dsimp only [θ']
    split_ifs with hlt
    · exact congrFun (hagree t ⟨ht.1, hlt⟩) x
    · rfl
  have hu'_left : ∀ t < Tstar, u' t = u t := fun t ht => by
    funext x; simp [u', ht]
  have hu'_right : ∀ t, Tstar ≤ t → u' t = u_ext (t - t₁) := fun t ht => by
    funext x; simp [u', not_lt.mpr ht]
  -- Joint `C^∞` smoothness on `[0, T') × ℝ²` via local open cover
  have hsm' : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => θ' p.1 p.2) (Ico 0 T' ×ˢ univ) := by
    intro p hp
    rcases p with ⟨t, x⟩
    by_cases hlt : t < Tstar
    · -- Open neighborhood `Iio Tstar ×ˢ univ`: on `(Ico 0 T' ×ˢ univ) ∩ U = Ico 0 Tstar ×ˢ univ`, `θ' = θ`
      have hUopen : IsOpen (Iio Tstar ×ˢ (univ : Set (ℝ × ℝ))) := isOpen_Iio.prod isOpen_univ
      have hUmem : (t, x) ∈ Iio Tstar ×ˢ (univ : Set (ℝ × ℝ)) := ⟨hlt, mem_univ x⟩
      have hinter : (Ico 0 T' ×ˢ (univ : Set (ℝ × ℝ))) ∩ (Iio Tstar ×ˢ univ) =
          Ico 0 Tstar ×ˢ univ := by
        ext ⟨s, y⟩; simp only [mem_inter_iff, mem_prod, mem_Ico, mem_Iio, mem_univ, and_true]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, lt_trans h2 hT'_gt⟩, h2⟩⟩
      have hθ_at : ContDiffWithinAt ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => θ q.1 q.2)
          (Ico 0 Tstar ×ˢ univ) (t, x) := hsm_θ (t, x) ⟨⟨hp.1.1, hlt⟩, mem_univ x⟩
      have hθ'_at : ContDiffWithinAt ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => θ' q.1 q.2)
          (Ico 0 Tstar ×ˢ univ) (t, x) :=
        hθ_at.congr (fun q hq => by rw [hθ'_left q.1 hq.1.2]) (by rw [hθ'_left t hlt])
      rw [← hinter] at hθ'_at
      exact (contDiffWithinAt_inter (hUopen.mem_nhds hUmem)).mp hθ'_at
    · -- Open neighborhood `Ioo t₁ T' ×ˢ univ`: on `V`, `θ' (s, y) = θ_ext (s - t₁) y`
      have ht_ge : Tstar ≤ t := not_lt.mp hlt
      have hVopen : IsOpen (Ioo t₁ T' ×ˢ (univ : Set (ℝ × ℝ))) := isOpen_Ioo.prod isOpen_univ
      have hVmem : (t, x) ∈ Ioo t₁ T' ×ˢ (univ : Set (ℝ × ℝ)) :=
        ⟨⟨lt_of_lt_of_le ht₁_lt ht_ge, hp.1.2⟩, mem_univ x⟩
      have hshift : ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => (q.1 - t₁, q.2)) :=
        (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
      have hcomp : ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => θ_ext (q.1 - t₁) q.2)
          (Ioo t₁ T' ×ˢ univ) :=
        hsol_ext.smooth.comp hshift.contDiffOn fun q hq =>
          ⟨⟨by linarith [hq.1.1], by dsimp [T'] at hq; linarith [hq.1.2]⟩, mem_univ _⟩
      have hθ'_V : ContDiffWithinAt ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => θ' q.1 q.2)
          (Ioo t₁ T' ×ˢ univ) (t, x) :=
        (hcomp (t, x) hVmem).congr
          (fun q hq => by rw [hθ'_right q.1 ⟨hq.1.1.le, hq.1.2⟩])
          (by rw [hθ'_right t ⟨(lt_of_lt_of_le ht₁_lt ht_ge).le, hp.1.2⟩])
      exact (hθ'_V.contDiffAt (hVopen.mem_nhds hVmem)).contDiffWithinAt
  -- Assemble `IsSmoothSolution θ₀ T' θ'`
  refine ⟨T', hT'_gt, θ', hsm', ?_, ?_, u', ?_, ?_⟩
  · -- Periodicity on `[0, T')`
    intro t ht
    by_cases hlt : t < Tstar
    · rw [hθ'_left t hlt]; exact hper_θ t ⟨ht.1, hlt⟩
    · have ht_ge : Tstar ≤ t := not_lt.mp hlt
      rw [hθ'_right t ⟨(lt_of_lt_of_le ht₁_lt ht_ge).le, ht.2⟩]
      exact hsol_ext.periodic (t - t₁) ⟨by linarith, by dsimp [T'] at ht; linarith [ht.2]⟩
  · -- Initial condition `θ' 0 = θ₀`
    rw [hθ'_left 0 hT, hinit_θ]
  · -- Velocity relation on `[0, T')`
    intro t ht
    by_cases hlt : t < Tstar
    · rw [hθ'_left t hlt, hu'_left t hlt]; exact hu_vel t ⟨ht.1, hlt⟩
    · have ht_ge : Tstar ≤ t := not_lt.mp hlt
      rw [hθ'_right t ⟨(lt_of_lt_of_le ht₁_lt ht_ge).le, ht.2⟩, hu'_right t ht_ge]
      exact hsol_ext.vel (t - t₁) ⟨by linarith, by dsimp [T'] at ht; linarith [ht.2]⟩
  · -- PDE on `(0, T')`
    intro t ht x
    by_cases hlt : t < Tstar
    · have hev : (fun s => θ' s x) =ᶠ[𝓝 t] fun s => θ s x := by
        filter_upwards [Ioo_mem_nhds ht.1 hlt] with s hs
        exact congrFun (hθ'_left s hs.2) x
      rw [hev.deriv_eq, hθ'_left t hlt, hu'_left t hlt]
      exact heqn_θ t ⟨ht.1, hlt⟩ x
    · have ht_ge : Tstar ≤ t := not_lt.mp hlt
      have ht_gt₁ : t₁ < t := lt_of_lt_of_le ht₁_lt ht_ge
      have hev : (fun s => θ' s x) =ᶠ[𝓝 t] fun s => θ_ext (s - t₁) x := by
        filter_upwards [Ioo_mem_nhds ht_gt₁ ht.2] with s hs
        exact congrFun (hθ'_right s ⟨hs.1.le, hs.2⟩) x
      have hcomp : deriv (fun s => θ_ext (s - t₁) x) t = deriv (fun r => θ_ext r x) (t - t₁) := by
        have h1 := deriv_comp_sub_const (fun r => θ_ext r x) t₁ t
        simpa using h1
      rw [hev.deriv_eq, hcomp, hθ'_right t ⟨ht_gt₁.le, ht.2⟩, hu'_right t ht_ge]
      exact hsol_ext.eqn (t - t₁) ⟨by linarith, by dsimp [T'] at ht; linarith [ht.2]⟩ x

end SQG.CMT
