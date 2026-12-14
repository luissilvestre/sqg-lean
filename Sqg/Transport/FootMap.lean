/-
Smooth dependence of backward characteristics on the final time and position: for a velocity
`u` which is smooth on `[0, T] × ℝ²` and periodic in space, the map sending `(t, x)` to the foot
at time `0` of the characteristic through `x` at time `t` is smooth on `[0, T] × ℝ²`.

The characteristic through `(t, x)` is rescaled to the unit interval, `β σ = γ (t (1 - σ))`, so
that `β' σ = -t u(t (1 - σ), β σ)`, `β 0 = x`, and the foot is `β 1`.  The curve `β` solves the
equation `G ((t, x), β) = 0` in the Banach space `C(I, ℝ²)`, where
`G ((t, x), β) = β - x - ∫₀^σ (-t u(t (1 - τ), β τ)) dτ`, and the implicit function theorem
(within the set `[0, T] × ℝ²` of parameters) applies.
-/
import Sqg.Skeleton.Transport
import Sqg.Transport.Nemytskii
import Sqg.Transport.Volterra
import Sqg.Transport.ImplicitWithin

open Real Set Filter Topology
open scoped ContDiff NNReal

local notation "I" => unitInterval

noncomputable section

namespace SQG

/-! ### Operators on curves -/

/-- The curve `σ ↦ (t, β σ)`, as a continuous linear map of `(t, β)`. -/
def liftC : ℝ × C(I, ℝ × ℝ) →L[ℝ] C(I, ℝ × (ℝ × ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun q => ⟨fun σ => (q.1, q.2 σ), continuous_const.prodMk q.2.continuous⟩
      map_add' := fun a b => by ext σ <;> simp
      map_smul' := fun c a => by ext σ <;> simp }
    1 (fun q => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg q)]
      intro σ
      exact max_le_max le_rfl (q.2.norm_coe_le_norm σ))

@[simp]
theorem liftC_apply (q : ℝ × C(I, ℝ × ℝ)) (σ : I) : liftC q σ = (q.1, q.2 σ) := rfl

/-- The constant curve, as a continuous linear map. -/
def constC : ℝ × ℝ →L[ℝ] C(I, ℝ × ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun x => ContinuousMap.const I x
      map_add' := fun a b => by ext σ <;> simp
      map_smul' := fun c a => by ext σ <;> simp }
    1 (fun x => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg x)]
      intro σ
      exact le_rfl)

@[simp]
theorem constC_apply (x : ℝ × ℝ) (σ : I) : constC x σ = x := rfl

/-- The slab `[0, T] × ℝ²`. -/
def slab (T : ℝ) : Set (ℝ × (ℝ × ℝ)) := Icc 0 T ×ˢ univ

theorem convex_slab (T : ℝ) : Convex ℝ (slab T) := (convex_Icc 0 T).prod convex_univ

theorem interior_slab_nonempty {T : ℝ} (hT : 0 < T) : (interior (slab T)).Nonempty := by
  refine ⟨(T / 2, 0), ?_⟩
  rw [slab, interior_prod_eq, interior_Icc, interior_univ]
  exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩

theorem uniqueDiffOn_slab {T : ℝ} (hT : 0 < T) : UniqueDiffOn ℝ (slab T) :=
  (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ

theorem liftC_mem_curvesIn {T : ℝ} {q : ℝ × C(I, ℝ × ℝ)} (hq : q.1 ∈ Icc 0 T) :
    liftC q ∈ curvesIn (slab T) := fun _ => ⟨hq, mem_univ _⟩

/-! ### The rescaled, reversed velocity -/

/-- The velocity of the rescaled, reversed characteristics: `(σ, (t, x)) ↦ -t u(t (1 - σ), x)`. -/
def rvel (u : ℝ → ℝ × ℝ → ℝ × ℝ) : ℝ → ℝ × (ℝ × ℝ) → ℝ × ℝ :=
  fun σ q => -(q.1 • u (q.1 * (1 - σ)) q.2)

theorem contDiffOn_rvel {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun r : ℝ × (ℝ × (ℝ × ℝ)) => rvel u r.1 r.2) (Icc 0 1 ×ˢ slab T) := by
  have h1 : ContDiff ℝ ∞ (fun r : ℝ × (ℝ × (ℝ × ℝ)) => (r.2.1 * (1 - r.1), r.2.2)) := by
    fun_prop
  have h2 : MapsTo (fun r : ℝ × (ℝ × (ℝ × ℝ)) => (r.2.1 * (1 - r.1), r.2.2))
      (Icc 0 1 ×ˢ slab T) (Icc 0 T ×ˢ univ) := by
    rintro r ⟨hr1, hr2, -⟩
    refine ⟨⟨mul_nonneg hr2.1 (by linarith [hr1.2]), ?_⟩, mem_univ _⟩
    calc r.2.1 * (1 - r.1) ≤ r.2.1 * 1 := by
          apply mul_le_mul_of_nonneg_left _ hr2.1; linarith [hr1.1]
      _ ≤ T := by rw [mul_one]; exact hr2.2
  have h3 := hu.comp h1.contDiffOn h2
  have h4 : ContDiffOn ℝ ∞ (fun r : ℝ × (ℝ × (ℝ × ℝ)) => r.2.1) (Icc 0 1 ×ˢ slab T) := by
    fun_prop
  exact (h4.smul h3).neg

/-- The rescaled velocity is Lipschitz in space. -/
theorem rvel_lipschitz {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0}
    (hL : ∀ t ∈ Icc 0 T, LipschitzWith L (u t)) {t σ : ℝ} (ht : t ∈ Icc 0 T)
    (hσ : σ ∈ Icc (0 : ℝ) 1) :
    LipschitzWith (T.toNNReal * L + 1) (fun y => rvel u σ (t, y)) := by
  have hm : t * (1 - σ) ∈ Icc 0 T := by
    refine ⟨mul_nonneg ht.1 (by linarith [hσ.2]), ?_⟩
    calc t * (1 - σ) ≤ t * 1 := by
          apply mul_le_mul_of_nonneg_left _ ht.1; linarith [hσ.1]
      _ ≤ T := by rw [mul_one]; exact ht.2
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h1 := (hL _ hm).dist_le_mul x y
  have h2 : rvel u σ (t, x) - rvel u σ (t, y)
      = -(t • (u (t * (1 - σ)) x - u (t * (1 - σ)) y)) := by
    simp only [rvel, smul_sub]; abel
  rw [dist_eq_norm, h2, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1,
    ← dist_eq_norm]
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  have h3 : ((T.toNNReal * L + 1 : ℝ≥0) : ℝ) = T * L + 1 := by
    push_cast; rw [Real.coe_toNNReal T hT0]
  rw [h3]
  have hd : 0 ≤ dist x y := dist_nonneg
  calc t * dist (u (t * (1 - σ)) x) (u (t * (1 - σ)) y) ≤ T * (L * dist x y) :=
        mul_le_mul ht.2 h1 dist_nonneg hT0
    _ ≤ (T * L + 1) * dist x y := by nlinarith

/-! ### The equation for the rescaled characteristics -/

/-- The map `G ((t, x), β) = β - x - ∫₀^σ (-t u(t (1 - τ), β τ)) dτ`. -/
def Gfun (u : ℝ → ℝ × ℝ → ℝ × ℝ) : (ℝ × (ℝ × ℝ)) × C(I, ℝ × ℝ) → C(I, ℝ × ℝ) :=
  fun q => q.2 - constC q.1.2 - intC (nem (rvel u) (liftC (q.1.1, q.2)))

/-- The projection `((t, x), β) ↦ (t, β)`. -/
def dropX : (ℝ × (ℝ × ℝ)) × C(I, ℝ × ℝ) →L[ℝ] ℝ × C(I, ℝ × ℝ) :=
  ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) C(I, ℝ × ℝ))).prod
    (ContinuousLinearMap.snd ℝ (ℝ × (ℝ × ℝ)) C(I, ℝ × ℝ))

@[simp]
theorem dropX_apply (q : (ℝ × (ℝ × ℝ)) × C(I, ℝ × ℝ)) : dropX q = (q.1.1, q.2) := rfl

theorem mapsTo_liftC_dropX (T : ℝ) :
    MapsTo (fun q : (ℝ × (ℝ × ℝ)) × C(I, ℝ × ℝ) => liftC (dropX q))
      (slab T ×ˢ univ) (curvesIn (slab T)) :=
  fun q hq => liftC_mem_curvesIn (q := dropX q) hq.1.1

/-- The derivative of `G` at `((t, x), β)`. -/
def Gder (T : ℝ) (u : ℝ → ℝ × ℝ → ℝ × ℝ) (p : ℝ × (ℝ × ℝ)) (β : C(I, ℝ × ℝ)) :
    (ℝ × (ℝ × ℝ)) × C(I, ℝ × ℝ) →L[ℝ] C(I, ℝ × ℝ) :=
  ContinuousLinearMap.snd ℝ (ℝ × (ℝ × ℝ)) C(I, ℝ × ℝ) -
    constC.comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) C(I, ℝ × ℝ))) -
    intC.comp ((appC (nem (dsnd (slab T) (rvel u)) (liftC (p.1, β)))).comp (liftC.comp dropX))

theorem hasFDerivWithinAt_Gfun {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ))
    {p : ℝ × (ℝ × ℝ)} (hp : p ∈ slab T) (β : C(I, ℝ × ℝ)) :
    HasFDerivWithinAt (Gfun u) (Gder T u p β) (slab T ×ˢ univ) (p, β) := by
  have hN := hasFDerivWithinAt_nem (convex_slab T) (interior_slab_nonempty hT)
    (contDiffOn_rvel hu) (β := liftC (p.1, β)) (liftC_mem_curvesIn hp.1)
  have hlin : HasFDerivWithinAt (fun q : (ℝ × (ℝ × ℝ)) × C(I, ℝ × ℝ) => liftC (dropX q))
      (liftC.comp dropX) (slab T ×ˢ univ) (p, β) :=
    (liftC.comp dropX).hasFDerivWithinAt
  have h1 := hN.comp (p, β) hlin (mapsTo_liftC_dropX T)
  have h2 := (intC (F := ℝ × ℝ)).hasFDerivAt.comp_hasFDerivWithinAt (p, β) h1
  have h3 : HasFDerivWithinAt (fun q : (ℝ × (ℝ × ℝ)) × C(I, ℝ × ℝ) => q.2)
      (ContinuousLinearMap.snd ℝ (ℝ × (ℝ × ℝ)) C(I, ℝ × ℝ)) (slab T ×ˢ univ) (p, β) :=
    hasFDerivWithinAt_snd
  have h4 : HasFDerivWithinAt (fun q : (ℝ × (ℝ × ℝ)) × C(I, ℝ × ℝ) => constC q.1.2)
      (constC.comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) C(I, ℝ × ℝ)))) (slab T ×ˢ univ) (p, β) :=
    (constC.comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) C(I, ℝ × ℝ)))).hasFDerivWithinAt
  exact (h3.sub h4).sub h2

theorem contDiffOn_Gfun {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (Gfun u) (slab T ×ˢ univ) := by
  have hN := contDiffOn_nem (convex_slab T) (interior_slab_nonempty hT) (contDiffOn_rvel hu)
  have hlin : ContDiff ℝ ∞ (fun q : (ℝ × (ℝ × ℝ)) × C(I, ℝ × ℝ) => liftC (dropX q)) :=
    (liftC.comp dropX).contDiff
  have h1 := hN.comp hlin.contDiffOn (mapsTo_liftC_dropX T)
  have h2 : ContDiffOn ℝ ∞ (fun q : (ℝ × (ℝ × ℝ)) × C(I, ℝ × ℝ) =>
      intC (nem (rvel u) (liftC (dropX q)))) (slab T ×ˢ univ) :=
    (intC (F := ℝ × ℝ)).contDiff.comp_contDiffOn h1
  have h3 : ContDiff ℝ ∞ (fun q : (ℝ × (ℝ × ℝ)) × C(I, ℝ × ℝ) => q.2) := contDiff_snd
  have h4 : ContDiff ℝ ∞ (fun q : (ℝ × (ℝ × ℝ)) × C(I, ℝ × ℝ) => constC q.1.2) :=
    (constC.comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) C(I, ℝ × ℝ)))).contDiff
  exact (h3.contDiffOn.sub h4.contDiffOn).sub h2

/-- The partial derivative of `G` in the curve is invertible. -/
theorem exists_equiv_Gder (T : ℝ) (u : ℝ → ℝ × ℝ → ℝ × ℝ) (p : ℝ × (ℝ × ℝ))
    (β : C(I, ℝ × ℝ)) : ∃ e : C(I, ℝ × ℝ) ≃L[ℝ] C(I, ℝ × ℝ), (e : C(I, ℝ × ℝ) →L[ℝ] C(I, ℝ × ℝ)) =
      (Gder T u p β).comp (ContinuousLinearMap.inr ℝ (ℝ × (ℝ × ℝ)) C(I, ℝ × ℝ)) := by
  set A : C(I, ℝ × (ℝ × ℝ) →L[ℝ] ℝ × ℝ) := nem (dsnd (slab T) (rvel u)) (liftC (p.1, β)) with hA
  set W : C(I, ℝ × ℝ) →L[ℝ] C(I, ℝ × ℝ) :=
    -(intC.comp ((appC A).comp (liftC.comp (ContinuousLinearMap.inr ℝ ℝ C(I, ℝ × ℝ))))) with hW
  have hbound : ∀ (h : C(I, ℝ × ℝ)) (σ : I),
      ‖W h σ‖ ≤ ‖A‖ * ∫ τ in (0 : ℝ)..σ, ‖h (projIcc 0 1 zero_le_one τ)‖ := by
    intro h σ
    set k : C(I, ℝ × ℝ) := appC A (liftC ((0 : ℝ), h)) with hk
    have e1 : W h σ = -∫ τ in (0 : ℝ)..σ, k (projIcc 0 1 zero_le_one τ) := rfl
    rw [e1, norm_neg]
    have hk1 : ∀ τ : ℝ, ‖k (projIcc 0 1 zero_le_one τ)‖
        ≤ ‖A‖ * ‖h (projIcc 0 1 zero_le_one τ)‖ := by
      intro τ
      set ρ : I := projIcc 0 1 zero_le_one τ
      have e2 : k ρ = A ρ ((0 : ℝ), h ρ) := rfl
      rw [e2]
      refine ((A ρ).le_opNorm _).trans ?_
      have e3 : ‖((0 : ℝ), h ρ)‖ = ‖h ρ‖ := by
        rw [Prod.norm_def, norm_zero]; exact max_eq_right (norm_nonneg _)
      rw [e3]
      exact mul_le_mul_of_nonneg_right (A.norm_coe_le_norm ρ) (norm_nonneg _)
    calc ‖∫ τ in (0 : ℝ)..σ, k (projIcc 0 1 zero_le_one τ)‖
        ≤ ∫ τ in (0 : ℝ)..σ, ‖k (projIcc 0 1 zero_le_one τ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm σ.2.1
      _ ≤ ∫ τ in (0 : ℝ)..σ, ‖A‖ * ‖h (projIcc 0 1 zero_le_one τ)‖ :=
          intervalIntegral.integral_mono_on σ.2.1
            ((continuous_comp_projIcc k).norm.intervalIntegrable _ _)
            (((continuous_comp_projIcc h).norm.const_mul ‖A‖).intervalIntegrable _ _)
            (fun τ _ => hk1 τ)
      _ = ‖A‖ * ∫ τ in (0 : ℝ)..σ, ‖h (projIcc 0 1 zero_le_one τ)‖ :=
          intervalIntegral.integral_const_mul _ _
  obtain ⟨e, he⟩ := exists_equiv_one_add_volterra W ‖A‖ hbound
  refine ⟨e, ?_⟩
  rw [he]
  refine ContinuousLinearMap.ext fun h => ?_
  refine ContinuousMap.ext fun σ => ?_
  have e1 : (Gder T u p β) ((0 : ℝ × (ℝ × ℝ)), h)
      = h - constC 0 - intC (appC A (liftC ((0 : ℝ), h))) := rfl
  have e2 : (ContinuousLinearMap.id ℝ C(I, ℝ × ℝ) + W) h
      = h + -(intC (appC A (liftC ((0 : ℝ), h)))) := rfl
  rw [e2]
  change _ = (Gder T u p β) ((0 : ℝ × (ℝ × ℝ)), h) σ
  rw [e1, map_zero, sub_zero, sub_eq_add_neg]

/-! ### Rescaled characteristics -/

/-- `β` is the rescaled, reversed characteristic through `x` at time `t`, for `p = (t, x)`:
`β 0 = x` and `β' σ = -t u(t (1 - σ), β σ)` on `[0, 1]`. -/
def IsSol (u : ℝ → ℝ × ℝ → ℝ × ℝ) (p : ℝ × (ℝ × ℝ)) (β : C(I, ℝ × ℝ)) : Prop :=
  β 0 = p.2 ∧ ∀ σ : I, HasDerivWithinAt (fun s : ℝ => β (projIcc 0 1 zero_le_one s))
    (rvel u σ (p.1, β σ)) (Icc 0 1) σ

/-- A rescaled characteristic solves `G (p, β) = 0`. -/
theorem IsSol.Gfun_eq_zero {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ))
    {p : ℝ × (ℝ × ℝ)} (hp : p ∈ slab T) {β : C(I, ℝ × ℝ)} (h : IsSol u p β) :
    Gfun u (p, β) = 0 := by
  set k : C(I, ℝ × ℝ) := nem (rvel u) (liftC (p.1, β)) with hk
  have hk1 : ∀ σ : I, k σ = rvel u σ (p.1, β σ) := fun σ =>
    nem_apply (contDiffOn_rvel hu).continuousOn (liftC_mem_curvesIn (q := (p.1, β)) hp.1) σ
  have h1 : ∀ σ : I, HasDerivWithinAt (fun s : ℝ => β (projIcc 0 1 zero_le_one s)) (k σ)
      (Icc 0 1) σ := fun σ => by rw [hk1]; exact h.2 σ
  refine ContinuousMap.ext fun σ => ?_
  have h2 := eq_add_intC_of_hasDerivWithinAt h1 σ
  simp only [projIcc_val] at h2
  have h3 : projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : I) := projIcc_left _
  rw [h3, h.1] at h2
  change β σ - p.2 - intC k σ = 0
  rw [h2]
  abel

/-- A characteristic on `[0, t]` gives a rescaled characteristic. -/
theorem exists_isSol_of_characteristic {u : ℝ → ℝ × ℝ → ℝ × ℝ} {t : ℝ} (ht : 0 ≤ t)
    {γ : ℝ → ℝ × ℝ} (hγ : ∀ s ∈ Icc 0 t, HasDerivWithinAt γ (u s (γ s)) (Icc 0 t) s) :
    ∃ β : C(I, ℝ × ℝ), IsSol u (t, γ t) β ∧ β 1 = γ 0 := by
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, t * (1 - s) ∈ Icc 0 t := by
    intro s hs
    refine ⟨mul_nonneg ht (by linarith [hs.2]), ?_⟩
    calc t * (1 - s) ≤ t * 1 := by
          apply mul_le_mul_of_nonneg_left _ ht; linarith [hs.1]
      _ = t := mul_one t
  have hγc : ContinuousOn γ (Icc 0 t) := fun s hs => (hγ s hs).continuousWithinAt
  have hc : Continuous (fun σ : I => γ (t * (1 - (σ : ℝ)))) := by
    refine hγc.comp_continuous (by fun_prop) (fun σ => hm σ σ.2)
  refine ⟨⟨fun σ : I => γ (t * (1 - (σ : ℝ))), hc⟩, ⟨?_, ?_⟩, ?_⟩
  · change γ (t * (1 - ((0 : I) : ℝ))) = γ t
    rw [Set.Icc.coe_zero, sub_zero, mul_one]
  · intro σ
    have h1 : HasDerivWithinAt (fun s : ℝ => t * (1 - s)) (t * -1) (Icc 0 1) σ :=
      (((hasDerivAt_id (σ : ℝ)).const_sub 1).const_mul t).hasDerivWithinAt
    have h0 : HasDerivWithinAt γ (u (t * (1 - (σ : ℝ))) (γ (t * (1 - (σ : ℝ))))) (Icc 0 t)
        (t * (1 - (σ : ℝ))) := hγ _ (hm σ σ.2)
    have h2 : HasDerivWithinAt (fun s : ℝ => γ (t * (1 - s)))
        ((t * -1) • u (t * (1 - (σ : ℝ))) (γ (t * (1 - (σ : ℝ))))) (Icc 0 1) σ :=
      HasDerivWithinAt.scomp (σ : ℝ) h0 h1 hm
    have h3 : HasDerivWithinAt (fun s : ℝ => γ (t * (1 - s)))
        (rvel u σ (t, γ (t * (1 - (σ : ℝ))))) (Icc 0 1) σ := by
      have e : rvel u σ (t, γ (t * (1 - (σ : ℝ))))
          = (t * -1) • u (t * (1 - (σ : ℝ))) (γ (t * (1 - (σ : ℝ)))) := by
        simp only [rvel, mul_neg, mul_one, neg_smul]
      rw [e]
      exact h2
    refine h3.congr (fun s hs => ?_) ?_
    · rw [projIcc_of_mem zero_le_one hs]; rfl
    · rw [projIcc_val]; rfl
  · change γ (t * (1 - ((1 : I) : ℝ))) = γ 0
    rw [Set.Icc.coe_one, sub_self, mul_zero]

/-- **Grönwall estimate** for rescaled characteristics with different parameters. -/
theorem IsSol.dist_le {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0}
    (hL : ∀ t ∈ Icc 0 T, LipschitzWith L (u t)) {p p' : ℝ × (ℝ × ℝ)} (hp' : p' ∈ slab T)
    {β β' : C(I, ℝ × ℝ)} (h : IsSol u p β) (h' : IsSol u p' β') {ε : ℝ}
    (hε : ∀ σ : I, dist (rvel u σ (p.1, β σ)) (rvel u σ (p'.1, β σ)) ≤ ε) (σ : I) :
    dist (β σ) (β' σ) ≤ (dist p.2 p'.2 + ε) * exp (T * L + 1) := by
  have hT0 : 0 ≤ T := hp'.1.1.trans hp'.1.2
  set K : ℝ≥0 := T.toNNReal * L + 1 with hK
  have hKr : (K : ℝ) = T * L + 1 := by
    rw [hK]; push_cast; rw [Real.coe_toNNReal T hT0]
  have hK1 : (1 : ℝ) ≤ K := by
    rw [hKr]; nlinarith [L.2]
  have hε0 : 0 ≤ ε := dist_nonneg.trans (hε 0)
  set f : ℝ → ℝ × ℝ := fun s => β (projIcc 0 1 zero_le_one s) with hf
  set g : ℝ → ℝ × ℝ := fun s => β' (projIcc 0 1 zero_le_one s) with hg
  have hmemI : ∀ s ∈ Ico (0 : ℝ) 1, s ∈ Icc (0 : ℝ) 1 := fun s hs => Ico_subset_Icc_self hs
  have key := dist_le_of_approx_trajectories_ODE_of_mem (v := fun s y => rvel u s (p'.1, y))
    (s := fun _ => univ) (K := K) (f := f) (g := g)
    (f' := fun s => rvel u s (p.1, f s)) (g' := fun s => rvel u s (p'.1, g s))
    (εf := ε) (εg := 0) (δ := dist p.2 p'.2) (a := 0) (b := 1)
    (fun s hs => (rvel_lipschitz hL hp'.1 (hmemI s hs)).lipschitzOnWith)
    (continuous_comp_projIcc β).continuousOn
    (fun s hs => by
      have h1 := h.2 ⟨s, hmemI s hs⟩
      have h2 : projIcc (0 : ℝ) 1 zero_le_one s = ⟨s, hmemI s hs⟩ := projIcc_of_mem _ _
      simp only [hf, h2]
      exact h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    (fun s hs => by
      have h1 := hε ⟨s, hmemI s hs⟩
      have h2 : projIcc (0 : ℝ) 1 zero_le_one s = ⟨s, hmemI s hs⟩ := projIcc_of_mem _ _
      simp only [hf, h2]
      exact h1)
    (fun _ _ => mem_univ _)
    (continuous_comp_projIcc β').continuousOn
    (fun s hs => by
      have h1 := h'.2 ⟨s, hmemI s hs⟩
      have h2 : projIcc (0 : ℝ) 1 zero_le_one s = ⟨s, hmemI s hs⟩ := projIcc_of_mem _ _
      simp only [hg, h2]
      exact h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    (fun s _ => by simp)
    (fun _ _ => mem_univ _)
    (by
      have h3 : projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : I) := projIcc_left _
      simp only [hf, hg, h3, h.1, h'.1]
      exact le_rfl)
    σ σ.2
  have e1 : f σ = β σ := by simp only [hf, projIcc_val]
  have e2 : g σ = β' σ := by simp only [hg, projIcc_val]
  rw [e1, e2, add_zero, sub_zero, gronwallBound_of_K_ne_0 (by linarith : (K : ℝ) ≠ 0)] at key
  refine key.trans ?_
  have hx : (K : ℝ) * σ ≤ K := by
    have := mul_le_mul_of_nonneg_left σ.2.2 (by linarith : (0 : ℝ) ≤ K)
    simpa using this
  have hx0 : 0 ≤ (K : ℝ) * σ := mul_nonneg (by linarith) σ.2.1
  have hexp : exp ((K : ℝ) * σ) ≤ exp K := exp_le_exp.2 hx
  have hexp1 : 1 ≤ exp ((K : ℝ) * σ) := one_le_exp hx0
  have hd : 0 ≤ dist p.2 p'.2 := dist_nonneg
  have h5 : ε / K ≤ ε := div_le_self hε0 hK1
  have h6 : 0 ≤ ε / K := div_nonneg hε0 (by linarith)
  rw [← hKr]
  calc dist p.2 p'.2 * exp ((K : ℝ) * σ) + ε / K * (exp ((K : ℝ) * σ) - 1)
      ≤ dist p.2 p'.2 * exp K + ε * exp K := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hexp hd
        · calc ε / K * (exp ((K : ℝ) * σ) - 1) ≤ ε / K * exp K :=
                mul_le_mul_of_nonneg_left (by linarith) h6
            _ ≤ ε * exp K := mul_le_mul_of_nonneg_right h5 (exp_pos _).le
    _ = (dist p.2 p'.2 + ε) * exp K := by ring

/-- Rescaled characteristics are unique. -/
theorem IsSol.unique {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0}
    (hL : ∀ t ∈ Icc 0 T, LipschitzWith L (u t)) {p : ℝ × (ℝ × ℝ)} (hp : p ∈ slab T)
    {β β' : C(I, ℝ × ℝ)} (h : IsSol u p β) (h' : IsSol u p β') : β = β' := by
  refine ContinuousMap.ext fun σ => ?_
  have := h.dist_le hL hp h' (ε := 0) (fun σ => by simp) σ
  rw [dist_self, add_zero, zero_mul] at this
  exact dist_le_zero.1 this

/-! ### Existence of characteristics -/

/-- For a smooth periodic velocity on `[0, T]`, there is a characteristic on `[0, t]` through
any point `z` at any time `t ∈ [0, T]`. -/
theorem exists_characteristic_through {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hper : ∀ t ∈ Icc 0 T, Periodic2 (u t)) {t : ℝ} (ht : t ∈ Icc 0 T) (z : ℝ × ℝ) :
    ∃ γ : ℝ → ℝ × ℝ, γ t = z ∧ ∀ s ∈ Icc 0 t, HasDerivWithinAt γ (u s (γ s)) (Icc 0 t) s := by
  rcases ht.1.eq_or_lt with rfl | htpos
  · refine ⟨fun _ => z, rfl, fun s hs => ?_⟩
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    subst hs0
    rw [Icc_self]
    refine HasFDerivWithinAt.of_not_accPt ?_
    rw [accPt_iff_clusterPt, Filter.inf_principal]
    simp [ClusterPt]
  · have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hu' : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 t ×ˢ univ) :=
      hu.mono (prod_mono hsub Subset.rfl)
    obtain ⟨M, L, hM, hL⟩ := exists_velocity_bounds htpos hu' (fun s hs => hper s (hsub hs))
    have hcont : ∀ x, ContinuousOn (fun s => u s x) (Icc 0 t) := by
      intro x
      have : ContinuousOn (fun s : ℝ => (s, x)) (Icc 0 t) :=
        (continuous_id.prodMk continuous_const).continuousOn
      exact hu'.continuousOn.comp this (fun s hs => ⟨hs, mem_univ _⟩)
    exact exists_characteristic ht.1 hcont hM hL z

/-- For a smooth periodic velocity on `[0, T]`, there is a characteristic on the whole of
`[0, T]` through any point `z` at any time `t ∈ [0, T]`. -/
theorem exists_characteristic_two_sided {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hper : ∀ t ∈ Icc 0 T, Periodic2 (u t)) {t : ℝ} (ht : t ∈ Icc 0 T) (z : ℝ × ℝ) :
    ∃ γ : ℝ → ℝ × ℝ, γ t = z ∧ ∀ s ∈ Icc 0 T, HasDerivWithinAt γ (u s (γ s)) (Icc 0 T) s := by
  obtain ⟨M, L, hM, hL⟩ := exists_velocity_bounds hT hu hper
  have hcont : ∀ x, ContinuousOn (fun s => u s x) (Icc 0 T) := by
    intro x
    have : ContinuousOn (fun s : ℝ => (s, x)) (Icc 0 T) :=
      (continuous_id.prodMk continuous_const).continuousOn
    exact hu.continuousOn.comp this (fun s hs => ⟨hs, mem_univ _⟩)
  have hpl : IsPicardLindelof u (tmin := 0) (tmax := T) ⟨t, ht⟩ z (M * T.toNNReal) 0 M L :=
    { lipschitzOnWith := fun s hs => (hL s hs).lipschitzOnWith
      continuousOn := fun x _ => hcont x
      norm_le := fun s hs x _ => hM s hs x
      mul_max_le := by
        simp only [NNReal.coe_mul, NNReal.coe_zero, sub_zero, Real.coe_toNNReal T hT.le]
        exact mul_le_mul_of_nonneg_left (max_le (by linarith [ht.1]) ht.2) M.2 }
  obtain ⟨γ, h0, h1⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨γ, h0, h1⟩

/-! ### The solution map -/

theorem exists_isSol {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hper : ∀ t ∈ Icc 0 T, Periodic2 (u t)) {p : ℝ × (ℝ × ℝ)} (hp : p ∈ slab T) :
    ∃ β : C(I, ℝ × ℝ), IsSol u p β := by
  obtain ⟨γ, hγt, hγ⟩ := exists_characteristic_through hu hper hp.1 p.2
  obtain ⟨β, hβ, -⟩ := exists_isSol_of_characteristic hp.1.1 hγ
  rw [hγt] at hβ
  exact ⟨β, hβ⟩

open Classical in
/-- The rescaled characteristic through `p = (t, x)`. -/
def solMap (u : ℝ → ℝ × ℝ → ℝ × ℝ) (p : ℝ × (ℝ × ℝ)) : C(I, ℝ × ℝ) :=
  if h : ∃ β : C(I, ℝ × ℝ), IsSol u p β then Classical.choose h else 0

theorem solMap_isSol {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hper : ∀ t ∈ Icc 0 T, Periodic2 (u t)) {p : ℝ × (ℝ × ℝ)} (hp : p ∈ slab T) :
    IsSol u p (solMap u p) := by
  have h := exists_isSol hu hper hp
  have e : solMap u p = Classical.choose h := by
    unfold solMap
    simp only [h, ↓reduceDIte]
  rw [e]
  exact Classical.choose_spec h

/-- The solution map is continuous on the slab. -/
theorem continuousOn_solMap {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hper : ∀ t ∈ Icc 0 T, Periodic2 (u t)) : ContinuousOn (solMap u) (slab T) := by
  obtain ⟨M, L, hM, hL⟩ := exists_velocity_bounds hT hu hper
  intro p hp
  set β := solMap u p with hβdef
  have hβ : IsSol u p β := solMap_isSol hu hper hp
  have hrc := (contDiffOn_rvel hu).continuousOn
  have hNc : ContinuousOn (nem (rvel u)) (curvesIn (slab T)) := continuousOn_nem hrc
  set e : ℝ × (ℝ × ℝ) → ℝ := fun p' =>
    dist (nem (rvel u) (liftC (p.1, β))) (nem (rvel u) (liftC (p'.1, β))) with he
  have hec : ContinuousWithinAt e (slab T) p := by
    have hlin : Continuous (fun p' : ℝ × (ℝ × ℝ) => liftC (p'.1, β)) :=
      liftC.continuous.comp (by fun_prop)
    have h1 : ContinuousOn (fun p' : ℝ × (ℝ × ℝ) => nem (rvel u) (liftC (p'.1, β)))
        (slab T) :=
      hNc.comp hlin.continuousOn
        (fun p' (hp' : p' ∈ slab T) => liftC_mem_curvesIn (q := (p'.1, β)) hp'.1)
    exact continuousWithinAt_const.dist (h1 p hp)
  set b : ℝ × (ℝ × ℝ) → ℝ := fun p' => (dist p.2 p'.2 + e p') * exp (T * L + 1) with hb
  have hbc : ContinuousWithinAt b (slab T) p :=
    ((continuousWithinAt_const.dist continuousWithinAt_snd).add hec).mul continuousWithinAt_const
  have hb0 : b p = 0 := by simp [hb, he]
  have hle : ∀ p' ∈ slab T, dist (solMap u p') β ≤ b p' := by
    intro p' hp'
    have hβ' : IsSol u p' (solMap u p') := solMap_isSol hu hper hp'
    have he0 : 0 ≤ e p' := dist_nonneg
    have hb0' : 0 ≤ b p' := mul_nonneg (add_nonneg dist_nonneg he0) (exp_pos _).le
    rw [dist_comm, ContinuousMap.dist_le hb0']
    intro σ
    refine hβ.dist_le hL hp' hβ' (fun τ => ?_) σ
    have h1 := ContinuousMap.dist_apply_le_dist (f := nem (rvel u) (liftC (p.1, β)))
      (g := nem (rvel u) (liftC (p'.1, β))) τ
    rw [nem_apply hrc (liftC_mem_curvesIn (q := (p.1, β)) hp.1),
      nem_apply hrc (liftC_mem_curvesIn (q := (p'.1, β)) hp'.1)] at h1
    exact h1
  have hbt : Tendsto b (𝓝[slab T] p) (𝓝 0) := by
    rw [← hb0]; exact hbc
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (eventually_mem_nhdsWithin.mono hle) hbt

/-- **Smooth dependence of the foot of the characteristic.** For a smooth periodic velocity on
`[0, T]`, there is a map `ψ`, smooth on `[0, T] × ℝ²`, such that `ψ (t, γ t) = γ 0` for every
characteristic `γ` on `[0, t]`, `t ∈ [0, T]`. -/
theorem exists_foot_map {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hper : ∀ t ∈ Icc 0 T, Periodic2 (u t)) :
    ∃ ψ : ℝ × (ℝ × ℝ) → ℝ × ℝ, ContDiffOn ℝ ∞ ψ (Icc 0 T ×ˢ univ) ∧
      ∀ t ∈ Icc 0 T, ∀ γ : ℝ → ℝ × ℝ,
        (∀ s ∈ Icc 0 t, HasDerivWithinAt γ (u s (γ s)) (Icc 0 t) s) → ψ (t, γ t) = γ 0 := by
  obtain ⟨M, L, hM, hL⟩ := exists_velocity_bounds hT hu hper
  have hY : ContDiffOn ℝ ∞ (solMap u) (slab T) := by
    refine contDiffOn_of_implicit (uniqueDiffOn_slab hT) (contDiffOn_Gfun hT hu)
      (continuousOn_solMap hT hu hper)
      (fun p hp => (solMap_isSol hu hper hp).Gfun_eq_zero hu hp) (fun p hp => ?_)
    have hd := (hasFDerivWithinAt_Gfun hT hu hp (solMap u p)).fderivWithin
      (((uniqueDiffOn_slab hT).prod uniqueDiffOn_univ) _ ⟨hp, mem_univ _⟩)
    rw [hd]
    exact exists_equiv_Gder T u p _
  refine ⟨fun p => solMap u p 1, ?_, ?_⟩
  · have hev : ContDiff ℝ ∞ (ContinuousMap.evalCLM ℝ (1 : I) : C(I, ℝ × ℝ) →L[ℝ] ℝ × ℝ) :=
      ContinuousLinearMap.contDiff _
    exact hev.comp_contDiffOn hY
  · intro t ht γ hγ
    obtain ⟨β, hβ, hβ1⟩ := exists_isSol_of_characteristic ht.1 hγ
    have hp : (t, γ t) ∈ slab T := ⟨ht, mem_univ _⟩
    have := (solMap_isSol hu hper hp).unique hL hp hβ
    change solMap u (t, γ t) 1 = γ 0
    rw [this]
    exact hβ1

end SQG
