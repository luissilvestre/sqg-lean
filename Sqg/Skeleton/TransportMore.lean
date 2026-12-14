/-
More about scalars transported by a smooth periodic velocity (Section 5.2 of `sqg.tex`:
"transport the `q_j⁰` by the velocity of this solution ... All scalars remain even, with
`0 ≤ q_j ≤ 1`").
-/
import Sqg.Skeleton.Transport
import Sqg.Transport.FootMap

open Real Set Topology
open scoped ContDiff

noncomputable section

namespace SQG

/-- A transported scalar on `[0, T]` is a transported scalar on `[0, t]` for `t ≤ T`. -/
theorem IsTransported.restrict {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ} {f₀ : ℝ × ℝ → ℝ}
    {f : ℝ → ℝ × ℝ → ℝ} (h : IsTransported T u f₀ f) {t : ℝ} (ht : t ≤ T) :
    IsTransported t u f₀ f := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht
  exact
    { smooth := h.smooth.mono (prod_mono hsub Subset.rfl)
      periodic := fun s hs => h.periodic s (hsub hs)
      init := h.init
      eqn := fun s hs x => h.eqn s ⟨hs.1, hs.2.trans_le ht⟩ x }

/-- The value of a transported scalar at `(t, z)` is the value of the initial datum at the
foot of a characteristic through `(t, z)`. -/
theorem IsTransported.eq_foot {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ} {f₀ : ℝ × ℝ → ℝ}
    {f : ℝ → ℝ × ℝ → ℝ} (h : IsTransported T u f₀ f) {t : ℝ} (ht : t ∈ Icc 0 T)
    {γ : ℝ → ℝ × ℝ} (hγ : ∀ s ∈ Icc 0 t, HasDerivWithinAt γ (u s (γ s)) (Icc 0 t) s) :
    f t (γ t) = f₀ (γ 0) :=
  (h.restrict ht.2).eq_along_characteristic ht.1 hγ

/-- The transported scalar takes the same values as its initial datum. -/
theorem IsTransported.range {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hper : ∀ t ∈ Icc 0 T, Periodic2 (u t)) {f₀ : ℝ × ℝ → ℝ} {f : ℝ → ℝ × ℝ → ℝ}
    (h : IsTransported T u f₀ f) {a b : ℝ} (h0 : ∀ z, a ≤ f₀ z ∧ f₀ z ≤ b) :
    ∀ t ∈ Icc 0 T, ∀ z, a ≤ f t z ∧ f t z ≤ b := by
  intro t ht z
  obtain ⟨γ, hγt, hγ⟩ := exists_characteristic_through hu hper ht z
  have e := h.eq_foot ht hγ
  rw [hγt] at e
  rw [e]
  exact h0 _

/-- The transported scalar is unique. -/
theorem IsTransported.unique {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hper : ∀ t ∈ Icc 0 T, Periodic2 (u t)) {f₀ : ℝ × ℝ → ℝ} {f g : ℝ → ℝ × ℝ → ℝ}
    (hf : IsTransported T u f₀ f) (hg : IsTransported T u f₀ g) :
    ∀ t ∈ Icc 0 T, f t = g t := by
  intro t ht
  funext z
  obtain ⟨γ, hγt, hγ⟩ := exists_characteristic_through hu hper ht z
  have e1 := hf.eq_foot ht hγ
  have e2 := hg.eq_foot ht hγ
  rw [hγt] at e1 e2
  rw [e1, e2]

/-- An even scalar transported by an odd velocity remains even. -/
theorem IsTransported.even {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hper : ∀ t ∈ Icc 0 T, Periodic2 (u t))
    (hodd : ∀ t ∈ Icc 0 T, ∀ x, u t (-x) = -u t x) {f₀ : ℝ × ℝ → ℝ} {f : ℝ → ℝ × ℝ → ℝ}
    (h : IsTransported T u f₀ f) (heven : ∀ x, f₀ (-x) = f₀ x) :
    ∀ t ∈ Icc 0 T, ∀ x, f t (-x) = f t x := by
  intro t ht z
  obtain ⟨γ, hγt, hγ⟩ := exists_characteristic_through hu hper ht z
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hγ' : ∀ s ∈ Icc 0 t,
      HasDerivWithinAt (fun s => -γ s) (u s ((fun s => -γ s) s)) (Icc 0 t) s := by
    intro s hs
    have := (hγ s hs).neg
    rw [← hodd s (hsub hs)] at this
    exact this
  have e1 := h.eq_foot ht hγ
  have e2 := h.eq_foot ht hγ'
  simp only [hγt] at e1 e2
  rw [e1, e2, heven]

/-- The scalar `f₀ ∘ ψ`, where `ψ` is the foot map of the characteristics, is invariant under
any translation which leaves the velocity and `f₀` invariant. -/
theorem foot_translate {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hper : ∀ t ∈ Icc 0 T, Periodic2 (u t)) {f₀ : ℝ × ℝ → ℝ} {ψ : ℝ × (ℝ × ℝ) → ℝ × ℝ}
    (hfoot : ∀ t ∈ Icc 0 T, ∀ γ : ℝ → ℝ × ℝ,
      (∀ s ∈ Icc 0 t, HasDerivWithinAt γ (u s (γ s)) (Icc 0 t) s) → ψ (t, γ t) = γ 0)
    {c : ℝ × ℝ} (huc : ∀ s ∈ Icc 0 T, ∀ y, u s (y + c) = u s y) (hfc : ∀ y, f₀ (y + c) = f₀ y)
    {t : ℝ} (ht : t ∈ Icc 0 T) (z : ℝ × ℝ) : f₀ (ψ (t, z + c)) = f₀ (ψ (t, z)) := by
  obtain ⟨γ, hγt, hγ⟩ := exists_characteristic_through hu hper ht z
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hγ' : ∀ s ∈ Icc 0 t,
      HasDerivWithinAt (fun s => γ s + c) (u s ((fun s => γ s + c) s)) (Icc 0 t) s := by
    intro s hs
    have := (hγ s hs).add_const c
    rw [← huc s (hsub hs)] at this
    exact this
  have e1 := hfoot t ht γ hγ
  have e2 := hfoot t ht (fun s => γ s + c) hγ'
  simp only [hγt] at e1 e2
  rw [e1, e2, hfc]

/-- A smooth periodic scalar can be transported by a smooth periodic velocity. -/
theorem exists_transported {T : ℝ} (hT : 0 ≤ T) {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hper : ∀ t ∈ Icc 0 T, Periodic2 (u t)) {f₀ : ℝ × ℝ → ℝ} (hf₀ : ContDiff ℝ ∞ f₀)
    (hf₀per : Periodic2 f₀) : ∃ f : ℝ → ℝ × ℝ → ℝ, IsTransported T u f₀ f := by
  rcases hT.eq_or_lt with rfl | hTpos
  · refine ⟨fun _ => f₀, ?_, fun t _ => hf₀per, rfl, fun t ht => absurd ht.2 (not_lt.2 ht.1.le)⟩
    exact (hf₀.comp contDiff_snd).contDiffOn
  obtain ⟨ψ, hψ, hfoot⟩ := exists_foot_map hTpos hu hper
  have hF : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => f₀ (ψ p)) (Icc 0 T ×ˢ univ) :=
    hf₀.comp_contDiffOn hψ
  refine ⟨fun t x => f₀ (ψ (t, x)), hF, ?_, ?_, ?_⟩
  · -- periodicity
    intro t ht a b
    constructor
    · have h := foot_translate hu hper (f₀ := f₀) hfoot (c := (2 * π, 0))
        (fun s hs y => by
          rw [show y + ((2 * π, 0) : ℝ × ℝ) = (y.1 + 2 * π, y.2) from
            Prod.ext (by simp) (by simp)]
          exact (hper s hs y.1 y.2).1)
        (fun y => by
          rw [show y + ((2 * π, 0) : ℝ × ℝ) = (y.1 + 2 * π, y.2) from
            Prod.ext (by simp) (by simp)]
          exact (hf₀per y.1 y.2).1) ht (a, b)
      simpa using h
    · have h := foot_translate hu hper (f₀ := f₀) hfoot (c := (0, 2 * π))
        (fun s hs y => by
          rw [show y + ((0, 2 * π) : ℝ × ℝ) = (y.1, y.2 + 2 * π) from
            Prod.ext (by simp) (by simp)]
          exact (hper s hs y.1 y.2).2)
        (fun y => by
          rw [show y + ((0, 2 * π) : ℝ × ℝ) = (y.1, y.2 + 2 * π) from
            Prod.ext (by simp) (by simp)]
          exact (hf₀per y.1 y.2).2) ht (a, b)
      simpa using h
  · -- initial value
    funext x
    obtain ⟨γ, hγ0, hγ⟩ := exists_characteristic_through hu hper (left_mem_Icc.2 hTpos.le) x
    have := hfoot 0 (left_mem_Icc.2 hTpos.le) γ hγ
    rw [hγ0] at this
    change f₀ (ψ (0, x)) = f₀ x
    rw [this]
  · -- the transport equation
    intro t ht x
    have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    obtain ⟨γ, hγt, hγ⟩ := exists_characteristic_two_sided hTpos hu hper htI x
    set F : ℝ × (ℝ × ℝ) → ℝ := fun p => f₀ (ψ p) with hFdef
    have hconst : ∀ s ∈ Icc 0 T, F (s, γ s) = f₀ (γ 0) := by
      intro s hs
      have hsub : Icc (0 : ℝ) s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
      have := hfoot s hs γ (fun r hr => (hγ r (hsub hr)).mono hsub)
      simp only [hFdef]
      rw [this]
    have hnhds : Icc 0 T ×ˢ (univ : Set (ℝ × ℝ)) ∈ 𝓝 (t, x) :=
      prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) Filter.univ_mem
    have hFd : DifferentiableAt ℝ F (t, x) :=
      (hF.differentiableOn (by simp) _ ⟨htI, mem_univ _⟩).differentiableAt hnhds
    have hF' := hFd.hasFDerivAt
    set F' := fderiv ℝ F (t, x) with hF'def
    have hγ' : HasDerivAt γ (u t x) t := by
      have := (hγ t htI).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      rwa [hγt] at this
    have hpath : HasDerivAt (fun s => (s, γ s)) ((1 : ℝ), u t x) t :=
      (hasDerivAt_id t).prodMk hγ'
    have hF'γ : HasFDerivAt F F' ((fun s => (s, γ s)) t) := by
      simp only [hγt]; exact hF'
    have hcomp : HasDerivAt (fun s => F (s, γ s)) (F' (1, u t x)) t :=
      HasFDerivAt.comp_hasDerivAt (l := F) t hF'γ hpath
    have hzero : HasDerivAt (fun s => F (s, γ s)) 0 t := by
      have hev : (fun s => F (s, γ s)) =ᶠ[𝓝 t] fun _ => f₀ (γ 0) := by
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using hconst s hs
      exact (hasDerivAt_const t (f₀ (γ 0))).congr_of_eventuallyEq hev
    have hz : F' (1, u t x) = 0 := hcomp.unique hzero
    have ht1 : HasDerivAt (fun s => F (s, x)) (F' (1, 0)) t := by
      have : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : ℝ × ℝ)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      exact HasFDerivAt.comp_hasDerivAt (l := F) t hF' this
    have hx1 : HasFDerivAt (fun y => F (t, y)) (F'.comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) x :=
      hF'.comp x (hasFDerivAt_prodMk_right t x)
    change deriv (fun s => F (s, x)) t + fderiv ℝ (fun y => F (t, y)) x (u t x) = 0
    rw [ht1.deriv, hx1.fderiv]
    have : ((1 : ℝ), u t x) = (1, 0) + (0, u t x) := by simp
    rw [this, map_add] at hz
    simpa using hz

end SQG
