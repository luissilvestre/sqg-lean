/-
The Schauder–Tychonoff fixed point theorem, used in Section 5.3 of `sqg.tex`.
It is not in Mathlib. This is a standard theorem, independent of the paper.

The proof is the classical one, by the Schauder projection: for every open convex
neighbourhood `U` of `0` one covers `K` by finitely many translates `xᵢ + U`, builds from the
Minkowski functional of `U` a continuous partition of unity subordinate to this cover, and uses
it to define a continuous self-map of the standard simplex of `Fin n → ℝ`. Brouwer's theorem
gives a fixed point of that map, which yields `x ∈ K` with `f x - x ∈ U`. A compactness argument
then gives a genuine fixed point.
-/
import Sqg.Skeleton.Brouwer

open Set Filter Topology

namespace SQG

/-- Brouwer's fixed point theorem, transported from `EuclideanSpace ℝ (Fin n)` to
`Fin n → ℝ`. -/
theorem brouwer_fixed_point_pi {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsCompact S) (hconv : Convex ℝ S) (hne : S.Nonempty)
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hG : ContinuousOn G S) (hmaps : MapsTo G S S) :
    ∃ w ∈ S, G w = w := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have hK : IsCompact (e ⁻¹' S) := by
    have h : e ⁻¹' S = e.symm '' S := by
      ext z
      constructor
      · intro hz
        exact ⟨e z, hz, e.symm_apply_apply z⟩
      · rintro ⟨w, hw, rfl⟩
        simpa using hw
    rw [h]
    exact hS.image e.symm.continuous
  have hc : Convex ℝ (e ⁻¹' S) := hconv.linear_preimage (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)
  have hne' : (e ⁻¹' S).Nonempty := by
    obtain ⟨w, hw⟩ := hne
    exact ⟨e.symm w, by simpa using hw⟩
  have hf : ContinuousOn (fun z => e.symm (G (e z))) (e ⁻¹' S) :=
    e.symm.continuous.comp_continuousOn
      (hG.comp e.continuous.continuousOn (mapsTo_preimage _ _))
  have hm : MapsTo (fun z => e.symm (G (e z))) (e ⁻¹' S) (e ⁻¹' S) := by
    intro z hz
    have : G (e z) ∈ S := hmaps hz
    simpa using this
  obtain ⟨z, hz, hfz⟩ := brouwer_fixed_point hK hc hne' hf hm
  refine ⟨e z, hz, ?_⟩
  have := congrArg e hfz
  simpa using this

/-- The standard simplex in `Fin n → ℝ`. -/
def simplex (n : ℕ) : Set (Fin n → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

theorem isCompact_simplex (n : ℕ) : IsCompact (simplex n) := by
  have hcl : IsClosed (simplex n) := by
    have h : simplex n = (⋂ i, {w | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} := by
      ext w; simp [simplex]
    rw [h]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := (0 : ℝ)) (b := 1)) hcl ?_
  intro w hw i _
  refine ⟨hw.1 i, ?_⟩
  rw [← hw.2]
  exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)

theorem convex_simplex (n : ℕ) : Convex ℝ (simplex n) := by
  intro v hv w hw a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · have h1 := hv.1 i
    have h2 := hw.1 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hv.2, hw.2]
    linarith

/-- **Approximate fixed points** (Schauder projection): a continuous self-map of a nonempty
compact convex subset `K` of a real topological vector space moves some point of `K` by less
than any given open convex neighbourhood `U` of `0`. -/
theorem exists_approx_fixed_point {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    {f : E → E} (hf : ContinuousOn f K) (hmaps : MapsTo f K K)
    {U : Set E} (hU0 : (0 : E) ∈ U) (hUo : IsOpen U) (hUc : Convex ℝ U) :
    ∃ x ∈ K, f x - x ∈ U := by
  -- a finite cover of `K` by translates of `U`
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun x => {y | y - x ∈ U}) (fun x _ => by
    have h : IsOpen {y : E | y - x ∈ U} := hUo.preimage (continuous_id.sub continuous_const)
    exact h.mem_nhds (by simpa using hU0))
  obtain ⟨n, x, hxK, hcov'⟩ :
      ∃ (n : ℕ) (x : Fin n → E), (∀ i, x i ∈ K) ∧ ∀ y ∈ K, ∃ i, y - x i ∈ U := by
    refine ⟨t.card, fun i => (t.equivFin.symm i : E), fun i => htK _ (t.equivFin.symm i).2, ?_⟩
    intro y hy
    obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 (hcov hy)
    exact ⟨t.equivFin ⟨a, ha⟩, by simpa using hya⟩
  have hUn : U ∈ 𝓝 (0 : E) := hUo.mem_nhds hU0
  have hg : Continuous (gauge U) := continuous_gauge hUc hUn
  -- the partition of unity (before normalisation)
  obtain ⟨μ, hμc, hμ0, hμpos⟩ : ∃ μ : E → Fin n → ℝ, Continuous μ ∧ (∀ y i, 0 ≤ μ y i) ∧
      ∀ y i, 0 < μ y i ↔ y - x i ∈ U := by
    refine ⟨fun y i => max 0 (1 - gauge U (y - x i)), ?_, fun y i => le_max_left _ _, ?_⟩
    · exact continuous_pi fun i => continuous_const.max
        (continuous_const.sub (hg.comp (continuous_id.sub continuous_const)))
    · intro y i
      simp only [lt_max_iff, lt_self_iff_false, false_or, sub_pos]
      rw [gauge_lt_one_iff_mem_interior hUc hUn, hUo.interior_eq]
  obtain ⟨σ, hσ⟩ : ∃ σ : E → ℝ, ∀ y, σ y = ∑ i, μ y i := ⟨fun y => ∑ i, μ y i, fun _ => rfl⟩
  have hσc : Continuous σ := by
    have : σ = fun y => ∑ i, μ y i := funext hσ
    rw [this]
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp hμc
  have hσpos : ∀ y ∈ K, 0 < σ y := by
    intro y hy
    obtain ⟨i, hi⟩ := hcov' y hy
    rw [hσ]
    exact lt_of_lt_of_le ((hμpos y i).2 hi)
      (Finset.single_le_sum (fun j _ => hμ0 y j) (Finset.mem_univ i))
  -- the affine parametrisation of the convex hull of the `x i`
  obtain ⟨c, hc⟩ : ∃ c : (Fin n → ℝ) → E, ∀ w, c w = ∑ i, w i • x i :=
    ⟨fun w => ∑ i, w i • x i, fun _ => rfl⟩
  have hcc : Continuous c := by
    have : c = fun w => ∑ i, w i • x i := funext hc
    rw [this]
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  have hcK : MapsTo c (simplex n) K := fun w hw => by
    rw [hc]
    exact hconv.sum_mem (fun i _ => hw.1 i) hw.2 (fun i _ => hxK i)
  -- the self-map of the simplex
  have hfc : ContinuousOn (fun w => f (c w)) (simplex n) := hf.comp hcc.continuousOn hcK
  have hGc : ContinuousOn (fun w i => μ (f (c w)) i / σ (f (c w))) (simplex n) := by
    refine continuousOn_pi.2 fun i => ?_
    refine ContinuousOn.div ?_ ?_ ?_
    · exact ((continuous_apply i).comp hμc).comp_continuousOn hfc
    · exact hσc.comp_continuousOn hfc
    · intro w hw
      exact (hσpos _ (hmaps (hcK hw))).ne'
  have hGm : MapsTo (fun w i => μ (f (c w)) i / σ (f (c w))) (simplex n) (simplex n) := by
    intro w hw
    have hpos := hσpos _ (hmaps (hcK hw))
    refine ⟨fun i => div_nonneg (hμ0 _ _) hpos.le, ?_⟩
    change ∑ i, μ (f (c w)) i / σ (f (c w)) = 1
    rw [← Finset.sum_div, ← hσ]
    exact div_self hpos.ne'
  have hSne : (simplex n).Nonempty := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨i, -⟩ := hcov' y hy
    refine ⟨Pi.single i 1, fun j => ?_, ?_⟩
    · by_cases h : j = i
      · subst h; simp
      · simp [h]
    · simp
  obtain ⟨w, hw, hGw⟩ :=
    brouwer_fixed_point_pi (isCompact_simplex n) (convex_simplex n) hSne hGc hGm
  refine ⟨c w, hcK hw, ?_⟩
  have hzK : f (c w) ∈ K := hmaps (hcK hw)
  have hwi : ∀ i, w i = μ (f (c w)) i / σ (f (c w)) := fun i => (congrFun hGw i).symm
  have key : f (c w) - c w = ∑ i, w i • (if w i = 0 then 0 else f (c w) - x i) := by
    have h1 : ∀ i, w i • (if w i = 0 then (0 : E) else f (c w) - x i)
        = w i • f (c w) - w i • x i := by
      intro i
      by_cases h : w i = 0
      · simp [h]
      · simp [h, smul_sub]
    simp only [h1, Finset.sum_sub_distrib, ← Finset.sum_smul, hw.2, one_smul, ← hc]
  rw [key]
  refine hUc.sum_mem (fun i _ => hw.1 i) hw.2 fun i _ => ?_
  by_cases h : w i = 0
  · simp [h, hU0]
  · simp only [h, ite_false]
    refine (hμpos _ i).1 ?_
    have h0 : μ (f (c w)) i ≠ 0 := by
      intro h0
      apply h
      rw [hwi, h0, zero_div]
    exact lt_of_le_of_ne (hμ0 _ i) (Ne.symm h0)

/-- **The Schauder–Tychonoff fixed point theorem**: a continuous map of a nonempty compact
convex subset of a locally convex Hausdorff space into itself has a fixed point. -/
theorem schauder_tychonoff {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    {f : E → E} (hf : ContinuousOn f K) (hmaps : MapsTo f K K) : ∃ x ∈ K, f x = x := by
  by_contra hcon
  -- the set of displacements `f x - x` is compact, hence closed, and misses `0`
  have hh : ContinuousOn (fun x => f x - x) K := hf.sub continuousOn_id
  have hcomp : IsCompact ((fun x => f x - x) '' K) := hK.image_of_continuousOn hh
  have h0 : (0 : E) ∉ (fun x => f x - x) '' K := by
    rintro ⟨x, hx, hx0⟩
    exact hcon ⟨x, hx, sub_eq_zero.1 hx0⟩
  have hnhds : ((fun x => f x - x) '' K)ᶜ ∈ 𝓝 (0 : E) :=
    hcomp.isClosed.isOpen_compl.mem_nhds h0
  obtain ⟨U, ⟨hU0, hUo, hUc⟩, hUsub⟩ :=
    (LocallyConvexSpace.convex_open_basis_zero ℝ E).mem_iff.1 hnhds
  obtain ⟨x, hx, hxU⟩ := exists_approx_fixed_point hK hconv hne hf hmaps hU0 hUo hUc
  exact hUsub hxU ⟨x, hx, rfl⟩

end SQG
