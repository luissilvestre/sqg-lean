/-
The superposition (Nemytskii) operator `β ↦ (σ ↦ g σ (β σ))` on the Banach space `C(I, P)` of
continuous curves on the unit interval, and its smoothness on the set of curves with values in a
convex set `S` with nonempty interior.
-/
import Mathlib

open Set Filter Topology
open scoped ContDiff

local notation "I" => unitInterval

noncomputable section

namespace SQG

universe u

variable {P F : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
/-- The superposition operator `β ↦ (σ ↦ g σ (β σ))` (junk value `0` if the result is not
continuous). -/
def nem (g : ℝ → P → F) (β : C(I, P)) : C(I, F) :=
  if h : Continuous (fun σ : I => g σ (β σ)) then ⟨fun σ : I => g σ (β σ), h⟩ else 0

/-- The curves with values in `S`. -/
def curvesIn (S : Set P) : Set C(I, P) := {β | ∀ σ, β σ ∈ S}

/-- Pointwise application of a curve of continuous linear maps to a curve. -/
def appC₀ (A : C(I, P →L[ℝ] F)) (h : C(I, P)) : C(I, F) :=
  ⟨fun σ => A σ (h σ), A.continuous.clm_apply h.continuous⟩

theorem norm_appC₀_le (A : C(I, P →L[ℝ] F)) (h : C(I, P)) : ‖appC₀ A h‖ ≤ 1 * ‖A‖ * ‖h‖ := by
  rw [one_mul]
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg h))).2 fun σ => ?_
  change ‖A σ (h σ)‖ ≤ ‖A‖ * ‖h‖
  exact ((A σ).le_opNorm (h σ)).trans
    (mul_le_mul (A.norm_coe_le_norm σ) (h.norm_coe_le_norm σ) (norm_nonneg _) (norm_nonneg A))

/-- Pointwise application of a curve of continuous linear maps to a curve, as a continuous
bilinear map. -/
def appC : C(I, P →L[ℝ] F) →L[ℝ] C(I, P) →L[ℝ] C(I, F) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (appC₀ (P := P) (F := F))
      (fun A₁ A₂ h => by ext σ; simp [appC₀])
      (fun c A h => by ext σ; simp [appC₀])
      (fun A h₁ h₂ => by ext σ; simp [appC₀])
      (fun c A h => by ext σ; simp [appC₀]))
    1 norm_appC₀_le

@[simp]
theorem appC_apply (A : C(I, P →L[ℝ] F)) (h : C(I, P)) (σ : I) : appC A h σ = A σ (h σ) := rfl

/-- The partial derivative of `g` in its second variable (within `S`), computed from the
derivative of `(σ, p) ↦ g σ p` within `[0, 1] × S`. -/
def dsnd (S : Set P) (g : ℝ → P → F) : ℝ → P → (P →L[ℝ] F) := fun σ p =>
  (fderivWithin ℝ (fun q : ℝ × P => g q.1 q.2) (Icc 0 1 ×ˢ S) (σ, p)).comp
    (ContinuousLinearMap.inr ℝ ℝ P)

omit [NormedSpace ℝ P] [NormedSpace ℝ F] in
/-- The superposition of a jointly continuous function with a curve with values in `S` is
continuous. -/
theorem continuous_nem_aux {S : Set P} {g : ℝ → P → F}
    (hg : ContinuousOn (fun q : ℝ × P => g q.1 q.2) (Icc 0 1 ×ˢ S)) {β : C(I, P)}
    (hβ : β ∈ curvesIn S) : Continuous (fun σ : I => g σ (β σ)) :=
  hg.comp_continuous (f := fun σ : I => ((σ : ℝ), β σ)) (by fun_prop) (fun σ => ⟨σ.2, hβ σ⟩)

set_option linter.unusedSectionVars false in
/-- The value of the superposition operator on curves with values in `S`. -/
theorem nem_apply {S : Set P} {g : ℝ → P → F}
    (hg : ContinuousOn (fun q : ℝ × P => g q.1 q.2) (Icc 0 1 ×ˢ S)) {β : C(I, P)}
    (hβ : β ∈ curvesIn S) (σ : I) : nem g β σ = g σ (β σ) := by
  simp only [nem, continuous_nem_aux hg hβ, ↓reduceDIte]
  rfl

/-- The set of curves with values in a convex set with nonempty interior has the unique
differentiability property. -/
theorem uniqueDiffOn_curvesIn {S : Set P} (hS : Convex ℝ S) (hSi : (interior S).Nonempty) :
    UniqueDiffOn ℝ (curvesIn S) := by
  refine uniqueDiffOn_convex ?_ ?_
  · intro β hβ γ hγ a b ha hb hab σ
    exact hS (hβ σ) (hγ σ) ha hb hab
  · obtain ⟨p₀, hp₀⟩ := hSi
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p₀ hp₀
    refine ⟨ContinuousMap.const I p₀,
      mem_interior.2 ⟨Metric.ball _ r, ?_, Metric.isOpen_ball, Metric.mem_ball_self hr⟩⟩
    intro β hβ σ
    apply interior_subset (hball _)
    exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist σ) hβ

/-- `dsnd S g` is smooth on `[0, 1] × S` if `g` is. -/
theorem contDiffOn_dsnd {S : Set P} (hS : Convex ℝ S) (hSi : (interior S).Nonempty)
    {g : ℝ → P → F} (hg : ContDiffOn ℝ ∞ (fun q : ℝ × P => g q.1 q.2) (Icc 0 1 ×ˢ S)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × P => dsnd S g q.1 q.2) (Icc 0 1 ×ˢ S) := by
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ S) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_convex hS hSi)
  have h1 : ContDiffOn ℝ ∞ (fderivWithin ℝ (fun q : ℝ × P => g q.1 q.2) (Icc 0 1 ×ˢ S))
      (Icc 0 1 ×ˢ S) := hg.fderivWithin hu le_rfl
  exact h1.clm_comp contDiffOn_const

omit [NormedSpace ℝ P] [NormedSpace ℝ F] in
/-- A function continuous on `[0, 1] × S` is uniformly continuous near the graph of a curve with
values in `S`. -/
theorem exists_dist_lt_near_curve {S : Set P} {G₀ : ℝ × P → F}
    (hG : ContinuousOn G₀ (Icc 0 1 ×ˢ S)) {β : C(I, P)} (hβ : β ∈ curvesIn S) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ σ : I, ∀ p ∈ S, dist p (β σ) < δ →
      dist (G₀ ((σ : ℝ), p)) (G₀ ((σ : ℝ), β σ)) < ε := by
  let D : Set (ℝ × P) := Icc 0 1 ×ˢ S
  let c : I → D := fun σ => ⟨((σ : ℝ), β σ), ⟨σ.2, hβ σ⟩⟩
  have hc : Continuous c := by fun_prop
  have hK : IsCompact (range c) := isCompact_range hc
  have hG' : Continuous (D.domRestrict G₀) := continuousOn_iff_continuous_domRestrict.1 hG
  have key := hK.uniformContinuousAt_of_continuousAt (D.domRestrict G₀)
    (fun a _ => hG'.continuousAt) (Metric.dist_mem_uniformity hε)
  rw [Metric.mem_uniformity_dist] at key
  obtain ⟨δ, hδ, h⟩ := key
  refine ⟨δ, hδ, fun σ p hp hd => ?_⟩
  have h2 : dist (c σ) (⟨((σ : ℝ), p), ⟨σ.2, hp⟩⟩ : D) < δ := by
    rw [Subtype.dist_eq, Prod.dist_eq]
    simpa [c, dist_comm] using hd
  have h3 := h h2 (mem_range_self σ)
  rw [dist_comm]
  exact h3

/-- The superposition operator is continuous on the curves with values in `S`. -/
theorem continuousOn_nem {S : Set P} {g : ℝ → P → F}
    (hg : ContinuousOn (fun q : ℝ × P => g q.1 q.2) (Icc 0 1 ×ˢ S)) :
    ContinuousOn (nem g) (curvesIn S) := by
  rw [Metric.continuousOn_iff]
  intro β hβ ε hε
  obtain ⟨δ, hδ, h⟩ := exists_dist_lt_near_curve hg hβ (half_pos hε)
  refine ⟨δ, hδ, fun β' hβ' hd => ?_⟩
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).2 fun σ => ?_) (half_lt_self hε)
  rw [nem_apply hg hβ', nem_apply hg hβ]
  exact (h σ (β' σ) (hβ' σ) (lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist σ) hd)).le

/-- The partial derivative of `g` in the second variable within `S` is `dsnd S g`. -/
theorem hasFDerivWithinAt_dsnd {S : Set P} {g : ℝ → P → F}
    (hg : ContDiffOn ℝ ∞ (fun q : ℝ × P => g q.1 q.2) (Icc 0 1 ×ˢ S)) (σ : I) {p : P}
    (hp : p ∈ S) : HasFDerivWithinAt (g σ) (dsnd S g σ p) S p := by
  have h1 : HasFDerivWithinAt (fun q : ℝ × P => g q.1 q.2)
      (fderivWithin ℝ (fun q : ℝ × P => g q.1 q.2) (Icc 0 1 ×ˢ S) ((σ : ℝ), p))
      (Icc 0 1 ×ˢ S) ((σ : ℝ), p) :=
    (hg.differentiableOn (by simp) _ ⟨σ.2, hp⟩).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun p : P => ((σ : ℝ), p)) (ContinuousLinearMap.inr ℝ ℝ P) S p :=
    (hasFDerivAt_prodMk_right _ _).hasFDerivWithinAt
  exact h1.comp p h2 (fun q hq => ⟨σ.2, hq⟩)

/-- The derivative of the superposition operator within the curves with values in `S`. -/
theorem hasFDerivWithinAt_nem {S : Set P} (hS : Convex ℝ S) (hSi : (interior S).Nonempty)
    {g : ℝ → P → F} (hg : ContDiffOn ℝ ∞ (fun q : ℝ × P => g q.1 q.2) (Icc 0 1 ×ˢ S))
    {β : C(I, P)} (hβ : β ∈ curvesIn S) :
    HasFDerivWithinAt (nem g) (appC (nem (dsnd S g) β)) (curvesIn S) β := by
  have hgc : ContinuousOn (fun q : ℝ × P => g q.1 q.2) (Icc 0 1 ×ˢ S) := hg.continuousOn
  have hdc : ContinuousOn (fun q : ℝ × P => dsnd S g q.1 q.2) (Icc 0 1 ×ˢ S) :=
    (contDiffOn_dsnd hS hSi hg).continuousOn
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := exists_dist_lt_near_curve hdc hβ hε
  filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds β hδ)] with β' hβ'
  obtain ⟨hβ', hd⟩ := hβ'
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro σ
  have e : (nem g β' - nem g β - appC (nem (dsnd S g) β) (β' - β)) σ
      = g σ (β' σ) - g σ (β σ) - dsnd S g σ (β σ) (β' σ - β σ) := by
    simp only [sub_apply, appC_apply, nem_apply hgc hβ', nem_apply hgc hβ,
      nem_apply hdc hβ]
  rw [e]
  have hconv : Convex ℝ (S ∩ Metric.ball (β σ) δ) := hS.inter (convex_ball _ _)
  have key := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := g σ)
    (f' := dsnd S g σ) (φ := dsnd S g σ (β σ)) (C := ε)
    (s := S ∩ Metric.ball (β σ) δ)
    (fun x hx => (hasFDerivWithinAt_dsnd hg σ hx.1).mono inter_subset_left)
    (fun x hx => by rw [← dist_eq_norm]; exact (h σ x hx.1 hx.2).le)
    ⟨hβ σ, Metric.mem_ball_self hδ⟩
    ⟨hβ' σ, lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist σ) hd⟩
  exact key.trans (mul_le_mul_of_nonneg_left ((β' - β).norm_coe_le_norm σ) hε.le)

/-- The superposition operator is `C^n` on the curves with values in `S`, for every `n : ℕ` and
every target space. -/
theorem contDiffOn_nem_nat {S : Set P} (hS : Convex ℝ S) (hSi : (interior S).Nonempty) (n : ℕ) :
    ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → P → F),
      ContDiffOn ℝ ∞ (fun q : ℝ × P => g q.1 q.2) (Icc 0 1 ×ˢ S) →
      ContDiffOn ℝ n (nem g) (curvesIn S) := by
  induction n with
  | zero =>
    intro F _ _ g hg
    rw [Nat.cast_zero]
    exact contDiffOn_zero.2 (continuousOn_nem hg.continuousOn)
  | succ n ih =>
    intro F _ _ g hg
    have hu := uniqueDiffOn_curvesIn hS hSi
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hu]
    refine ⟨fun β hβ => (hasFDerivWithinAt_nem hS hSi hg hβ).differentiableWithinAt, by simp, ?_⟩
    have h0 : ContDiff ℝ (n : WithTop ℕ∞) (appC (P := P) (F := F)) :=
      ContinuousLinearMap.contDiff _
    have h1 := h0.comp_contDiffOn
      (ih (P →L[ℝ] F) (dsnd S g) (contDiffOn_dsnd hS hSi hg))
    refine h1.congr fun β hβ => ?_
    exact (hasFDerivWithinAt_nem hS hSi hg hβ).fderivWithin (hu β hβ)

/-- The superposition operator is smooth on the curves with values in `S`. -/
theorem contDiffOn_nem {S : Set P} (hS : Convex ℝ S) (hSi : (interior S).Nonempty)
    {g : ℝ → P → F} (hg : ContDiffOn ℝ ∞ (fun q : ℝ × P => g q.1 q.2) (Icc 0 1 ×ˢ S)) :
    ContDiffOn ℝ ∞ (nem g) (curvesIn S) :=
  contDiffOn_infty.2 fun n => contDiffOn_nem_nat hS hSi n F g hg

end SQG
