/-
`sqg.tex`, Section 5.2: the set `𝒳` of initial strips is compact
("by the theorem of Arzelà and Ascoli and a diagonal argument").
-/
import Sqg.Skeleton.DataSet

open Real Set Filter Topology
open scoped ContDiff

noncomputable section

namespace SQG

section Limit

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative passes to the limit along a filter, when the functions and the
derivatives converge pointwise and the derivatives are uniformly Lipschitz. -/
theorem hasFDerivAt_of_tendsto_of_lipschitz {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → E → F} {f' : ι → E → E →L[ℝ] F} {g : E → F} {g' : E → E →L[ℝ] F} {L : ℝ}
    (hf : ∀ᶠ n in l, ∀ y, HasFDerivAt (f n) (f' n y) y)
    (hL : ∀ᶠ n in l, ∀ x y, dist (f' n x) (f' n y) ≤ L * dist x y)
    (hfg : ∀ y, Tendsto (fun n => f n y) l (𝓝 (g y)))
    (hfg' : ∀ y, Tendsto (fun n => f' n y) l (𝓝 (g' y))) (x : E) :
    HasFDerivAt g (g' x) x := by
  set K : ℝ := |L| + 1 with hK
  have hKpos : 0 < K := by positivity
  have hLK : L ≤ K := (le_abs_self L).trans (by linarith)
  have hL' : ∀ᶠ n in l, ∀ x y, dist (f' n x) (f' n y) ≤ K * dist x y := by
    filter_upwards [hL] with n hn x y
    exact (hn x y).trans (mul_le_mul_of_nonneg_right hLK dist_nonneg)
  have hg'L : ∀ x y, dist (g' x) (g' y) ≤ K * dist x y := by
    intro x y
    refine le_of_tendsto ((hfg' x).dist (hfg' y)) ?_
    filter_upwards [hL'] with n hn using hn x y
  refine hasFDerivAt_of_tendstoUniformlyOnFilter (f := f) (f' := f') (l := l) ?_ ?_
    (Eventually.of_forall hfg)
  · rw [Metric.tendstoUniformlyOnFilter_iff]
    intro ε hε
    have hδ : 0 < ε / (4 * K) := by positivity
    have h1 : ∀ᶠ n in l, dist (f' n x) (g' x) < ε / 4 :=
      (Metric.tendsto_nhds.1 (hfg' x)) _ (by positivity)
    have h2 : ∀ᶠ y in 𝓝 x, dist y x < ε / (4 * K) := Metric.ball_mem_nhds x hδ
    filter_upwards [(h1.and hL').prod_mk h2] with p hp
    obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
    have hKd : K * dist p.2 x < ε / 4 := by
      calc K * dist p.2 x < K * (ε / (4 * K)) := mul_lt_mul_of_pos_left hp3 hKpos
        _ = ε / 4 := by field_simp
    have e1 : dist (g' p.2) (g' x) < ε / 4 := (hg'L p.2 x).trans_lt hKd
    have e2 : dist (f' p.1 x) (f' p.1 p.2) < ε / 4 := by
      rw [dist_comm]; exact (hp2 p.2 x).trans_lt hKd
    have e3 : dist (g' x) (f' p.1 x) < ε / 4 := by rw [dist_comm]; exact hp1
    calc dist (g' p.2) (f' p.1 p.2)
        ≤ dist (g' p.2) (g' x) + dist (g' x) (f' p.1 x) + dist (f' p.1 x) (f' p.1 p.2) :=
          dist_triangle4 _ _ _ _
      _ < ε := by linarith
  · exact (hf.prod_inl (𝓝 x)).mono fun p hp => hp p.2

/-- A function with a chain of successive derivatives is smooth, and the chain consists
of its iterated derivatives. -/
theorem contDiff_of_hasFDerivAt_chain {f : E → F} {G : ∀ i : ℕ, E → E [×i]→L[ℝ] F}
    (h0 : ∀ z, (G 0 z).curry0 = f z)
    (hG : ∀ i z, HasFDerivAt (G i) (G (i + 1) z).curryLeft z) :
    ContDiff ℝ ∞ f ∧ ∀ i z, iteratedFDeriv ℝ i f z = G i z := by
  have H : HasFTaylorSeriesUpTo ∞ f (fun z i => G i z) :=
    ⟨h0, fun m _ z => hG m z,
      fun m _ => continuous_iff_continuousAt.2 fun z => (hG m z).continuousAt⟩
  exact ⟨H.contDiff, fun i z => (H.eq_iteratedFDeriv (mod_cast le_top) z).symm⟩

/-- The iterated derivative of order `i` of a smooth function is Lipschitz, with
constant any bound of the derivative of order `i + 1`. -/
theorem dist_iteratedFDeriv_le {q : E → F} (hq : ContDiff ℝ ∞ q) {i : ℕ} {C : ℝ}
    (hC : ∀ z, ‖iteratedFDeriv ℝ (i + 1) q z‖ ≤ C) (x y : E) :
    dist (iteratedFDeriv ℝ i q x) (iteratedFDeriv ℝ i q y) ≤ C * dist x y := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ i q) :=
    hq.differentiable_iteratedFDeriv (m := i) (mod_cast ENat.natCast_lt_top i)
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := iteratedFDeriv ℝ i q)
    (s := univ) (x := y) (y := x) (C := C) (fun z _ => hd z)
    (fun z _ => by rw [norm_fderiv_iteratedFDeriv]; exact hC z) convex_univ (mem_univ _)
    (mem_univ _)
  rwa [← dist_eq_norm, ← dist_eq_norm] at this

/-- **Arzelà–Ascoli, in the form needed here.** The set of smooth functions with given
bounds on all derivatives is closed under pointwise convergence (along an ultrafilter). -/
theorem smoothBounded_of_ultrafilter [∀ i : ℕ, ProperSpace (E [×i]→L[ℝ] F)] {bnd : ℕ → ℝ}
    {𝒰 : Ultrafilter (E → F)} {f : E → F} (h𝒰 : (𝒰 : Filter (E → F)) ≤ 𝓝 f)
    (hB : {q : E → F | ContDiff ℝ ∞ q ∧ ∀ i z, ‖iteratedFDeriv ℝ i q z‖ ≤ bnd i} ∈
      (𝒰 : Filter (E → F))) :
    ContDiff ℝ ∞ f ∧ ∀ i z, ‖iteratedFDeriv ℝ i f z‖ ≤ bnd i := by
  have hpt : ∀ z, Tendsto (fun q : E → F => q z) 𝒰 (𝓝 (f z)) := fun z =>
    ((continuous_apply z).tendsto f).mono_left h𝒰
  -- the derivatives of every order converge pointwise along the ultrafilter
  have hex : ∀ (i : ℕ) (z : E), ∃ G : E [×i]→L[ℝ] F, ‖G‖ ≤ bnd i ∧
      Tendsto (fun q : E → F => iteratedFDeriv ℝ i q z) 𝒰 (𝓝 G) := by
    intro i z
    obtain ⟨G, hG, hle⟩ :=
      (isCompact_closedBall (0 : E [×i]→L[ℝ] F) (bnd i)).ultrafilter_le_nhds'
        (𝒰.map fun q => iteratedFDeriv ℝ i q z) (by
          rw [Ultrafilter.mem_map]
          refine mem_of_superset hB fun q hq => ?_
          simpa using hq.2 i z)
    exact ⟨G, by simpa using hG, hle⟩
  choose G hGb hGt using hex
  have h0 : ∀ z, (G 0 z).curry0 = f z := by
    intro z
    have h1 : Tendsto (fun q : E → F => continuousMultilinearCurryFin0 ℝ E F
        (iteratedFDeriv ℝ 0 q z)) 𝒰 (𝓝 (continuousMultilinearCurryFin0 ℝ E F (G 0 z))) :=
      ((continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto _).comp (hGt 0 z)
    exact tendsto_nhds_unique h1 (hpt z)
  have hG : ∀ i z, HasFDerivAt (G i) (G (i + 1) z).curryLeft z := by
    intro i z
    refine hasFDerivAt_of_tendsto_of_lipschitz (l := (𝒰 : Filter (E → F)))
      (f := fun q => iteratedFDeriv ℝ i q)
      (f' := fun q y => (iteratedFDeriv ℝ (i + 1) q y).curryLeft)
      (g' := fun y => (G (i + 1) y).curryLeft) (L := bnd (i + 2)) ?_ ?_ (hGt i) ?_ z
    · filter_upwards [hB] with q hq y
      have hd : Differentiable ℝ (iteratedFDeriv ℝ i q) :=
        hq.1.differentiable_iteratedFDeriv (m := i) (mod_cast ENat.natCast_lt_top i)
      exact (hd y).hasFDerivAt
    · filter_upwards [hB] with q hq x y
      have := dist_iteratedFDeriv_le hq.1 (i := i + 1) (hq.2 (i + 2)) x y
      rwa [← (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) F).dist_map]
        at this
    · intro y
      exact ((continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (i + 1) => E) F).continuous.tendsto _).comp (hGt (i + 1) y)
  obtain ⟨hf, hfi⟩ := contDiff_of_hasFDerivAt_chain h0 hG
  exact ⟨hf, fun i z => by rw [hfi]; exact hGb i z⟩

end Limit

/-- The spaces of multilinear forms on the plane are finite dimensional, hence proper. -/
instance properSpace_multilinear_plane (i : ℕ) : ProperSpace ((ℝ × ℝ) [×i]→L[ℝ] ℝ) := by
  have : FiniteDimensional ℝ ((ℝ × ℝ) [×i]→L[ℝ] ℝ) :=
    FiniteDimensional.of_injective
      (ContinuousMultilinearMap.toMultilinearMapLinear (R' := ℝ) (A := ℝ)
        (M₁ := fun _ : Fin i => ℝ × ℝ) (M₂ := ℝ))
      ContinuousMultilinearMap.toMultilinearMap_injective
  exact FiniteDimensional.proper_real _

/-- The conditions on one strip are closed under pointwise convergence. -/
theorem isClosed_stripShape (rad wid core : ℝ) (bnd : ℕ → ℝ) :
    IsClosed {q : ℝ × ℝ → ℝ | StripShape rad wid core bnd q} := by
  rw [isClosed_iff_ultrafilter]
  intro f 𝒰 h𝒰 hA
  have hA' : {q : ℝ × ℝ → ℝ | StripShape rad wid core bnd q} ∈ (𝒰 : Filter (ℝ × ℝ → ℝ)) := hA
  have hpt : ∀ z, Tendsto (fun q : ℝ × ℝ → ℝ => q z) 𝒰 (𝓝 (f z)) := fun z =>
    ((continuous_apply z).tendsto f).mono_left h𝒰
  have heq : ∀ a b : ℝ × ℝ, (∀ q, StripShape rad wid core bnd q → q a = q b) → f a = f b := by
    intro a b h
    refine tendsto_nhds_unique_of_eventuallyEq (hpt a) (hpt b) ?_
    filter_upwards [hA'] with q hq using h q hq
  have hconst : ∀ (a : ℝ × ℝ) (c : ℝ), (∀ q, StripShape rad wid core bnd q → q a = c) →
      f a = c := by
    intro a c h
    refine tendsto_nhds_unique_of_eventuallyEq (hpt a) tendsto_const_nhds ?_
    filter_upwards [hA'] with q hq using h q hq
  have hsm := smoothBounded_of_ultrafilter (bnd := bnd) h𝒰
    (mem_of_superset hA' fun q hq => ⟨hq.smooth, hq.bound⟩)
  refine ⟨hsm.1, ?_, ?_, ?_, ?_, ?_, ?_, hsm.2⟩
  · intro x y
    exact ⟨heq _ _ fun q hq => (hq.periodic x y).1, heq _ _ fun q hq => (hq.periodic x y).2⟩
  · intro z
    exact heq _ _ fun q hq => hq.even z
  · intro z
    refine ⟨ge_of_tendsto (hpt z) ?_, le_of_tendsto (hpt z) ?_⟩
    · filter_upwards [hA'] with q hq using (hq.range z).1
    · filter_upwards [hA'] with q hq using (hq.range z).2
  · intro z h1 h2 h3
    exact hconst _ _ fun q hq => hq.zero_far z h1 h2 h3
  · intro z h1 h2 h3
    exact hconst _ _ fun q hq => hq.zero_strip z h1 h2 h3
  · intro z h1
    exact hconst _ _ fun q hq => hq.one_core z h1

/-- The set of strips of a given shape is compact for pointwise convergence. -/
theorem isCompact_stripShape (rad wid core : ℝ) (bnd : ℕ → ℝ) :
    IsCompact {q : ℝ × ℝ → ℝ | StripShape rad wid core bnd q} := by
  refine (isCompact_univ_pi fun _ : ℝ × ℝ =>
    isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_stripShape rad wid core bnd) ?_
  intro q hq z _
  exact hq.range z

/-- `𝒳` is compact in the product topology. This is the theorem of Arzelà and Ascoli:
a pointwise limit of smooth functions with uniform bounds on all derivatives is smooth,
with the same bounds. -/
theorem dataSet_isCompact (P : DataParams) : IsCompact (dataSet P) := by
  have key : dataSet P = Set.pi Set.univ (fun j : ℕ =>
      if j = 0 then ({(P.a₁, P.q₁)} : Set (ℝ × (ℝ × ℝ → ℝ)))
      else Icc (P.aLo j) (P.aHi j) ×ˢ
        {q | StripShape (P.rad j) (P.wid j) (P.core j) (P.bnd j) q}) := by
    ext x
    simp only [dataSet, mem_ofPred_eq, mem_univ_pi]
    constructor
    · rintro ⟨h0, h⟩ j
      by_cases hj : j = 0
      · subst hj
        simp [h0]
      · obtain ⟨h1, h2, h3⟩ := h j (Nat.one_le_iff_ne_zero.2 hj)
        rw [ite_eq_right hj]
        exact ⟨⟨h1, h2⟩, h3⟩
    · intro h
      refine ⟨by simpa using h 0, fun j hj => ?_⟩
      have hj' := h j
      rw [ite_eq_right (by omega)] at hj'
      exact ⟨hj'.1.1, hj'.1.2, hj'.2⟩
  rw [key]
  refine isCompact_univ_pi fun j => ?_
  split_ifs
  · exact isCompact_singleton
  · exact isCompact_Icc.prod (isCompact_stripShape _ _ _ _)

end SQG
