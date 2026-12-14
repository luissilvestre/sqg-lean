/-
A version of the implicit function theorem for smoothness within a set: a continuous solution
`Y` of `G (p, Y p) = 0` on a set `S` with unique derivatives is smooth on `S` if `G` is smooth on
`S × univ` and its partial derivative in the second variable is invertible along the solution.
-/
import Mathlib

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace SQG

variable {P B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup B]
  [NormedSpace ℝ B]

/-- The map `(π, b) ↦ (π, L (π, b))`. -/
def graphMap (L : P × B →L[ℝ] B) : P × B →L[ℝ] P × B :=
  (ContinuousLinearMap.inl ℝ P B).comp (ContinuousLinearMap.fst ℝ P B) +
    (ContinuousLinearMap.inr ℝ P B).comp L

@[simp]
theorem graphMap_apply (L : P × B →L[ℝ] B) (x : P × B) : graphMap L x = (x.1, L x) := by
  simp [graphMap]

/-- The inverse of `graphMap L`, if `e = L (0, ·)` is invertible. -/
def graphInv (L : P × B →L[ℝ] B) (e : B ≃L[ℝ] B) : P × B →L[ℝ] P × B :=
  (ContinuousLinearMap.inl ℝ P B).comp (ContinuousLinearMap.fst ℝ P B) +
    (ContinuousLinearMap.inr ℝ P B).comp ((e.symm : B →L[ℝ] B).comp
      (ContinuousLinearMap.snd ℝ P B - L.comp
        ((ContinuousLinearMap.inl ℝ P B).comp (ContinuousLinearMap.fst ℝ P B))))

theorem graphInv_apply (L : P × B →L[ℝ] B) (e : B ≃L[ℝ] B) (x : P × B) :
    graphInv L e x = (x.1, e.symm (x.2 - L (x.1, 0))) := by
  simp [graphInv]

theorem graph_split (L : P × B →L[ℝ] B) (e : B ≃L[ℝ] B)
    (he : (e : B →L[ℝ] B) = L.comp (ContinuousLinearMap.inr ℝ P B)) (π : P) (b : B) :
    L (π, b) = L (π, 0) + e b := by
  have h1 : e b = L (0, b) := by
    rw [← ContinuousLinearEquiv.coe_coe, he]
    rfl
  rw [h1, ← map_add]
  congr 1
  ext <;> simp

/-- If `L (0, ·)` is invertible, then `(π, b) ↦ (π, L (π, b))` is invertible. -/
def graphEquiv (L : P × B →L[ℝ] B) (e : B ≃L[ℝ] B)
    (he : (e : B →L[ℝ] B) = L.comp (ContinuousLinearMap.inr ℝ P B)) : (P × B) ≃L[ℝ] (P × B) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (graphMap L) (graphInv L e)
    (by
      refine ContinuousLinearMap.ext fun x => ?_
      rw [ContinuousLinearMap.comp_apply, graphInv_apply, graphMap_apply,
        graph_split L e he x.1 (e.symm (x.2 - L (x.1, 0)))]
      simp)
    (by
      refine ContinuousLinearMap.ext fun x => ?_
      rw [ContinuousLinearMap.comp_apply, graphMap_apply, graphInv_apply]
      have := graph_split L e he x.1 x.2
      simp only [Prod.mk.eta] at this
      rw [this]
      simp)

theorem coe_graphEquiv (L : P × B →L[ℝ] B) (e : B ≃L[ℝ] B)
    (he : (e : B →L[ℝ] B) = L.comp (ContinuousLinearMap.inr ℝ P B)) :
    (graphEquiv L e he : P × B →L[ℝ] P × B) = graphMap L := rfl

variable [CompleteSpace P] [CompleteSpace B]

/-- **Implicit function theorem within a set.** A continuous solution `Y` of `G (p, Y p) = 0`
on `S` is smooth on `S`, provided `G` is smooth on `S × univ` and its partial derivative in the
second variable is invertible along the solution. -/
theorem contDiffOn_of_implicit {S : Set P} (hS : UniqueDiffOn ℝ S) {G : P × B → B}
    (hG : ContDiffOn ℝ ∞ G (S ×ˢ univ)) {Y : P → B} (hY : ContinuousOn Y S)
    (hGY : ∀ p ∈ S, G (p, Y p) = 0)
    (hinv : ∀ p ∈ S, ∃ e : B ≃L[ℝ] B, (e : B →L[ℝ] B) =
      (fderivWithin ℝ G (S ×ˢ univ) (p, Y p)).comp (ContinuousLinearMap.inr ℝ P B)) :
    ContDiffOn ℝ ∞ Y S := by
  set D : Set (P × B) := S ×ˢ univ with hD
  have hDu : UniqueDiffOn ℝ D := hS.prod uniqueDiffOn_univ
  set G' : P × B → (P × B →L[ℝ] B) := fderivWithin ℝ G D with hG'
  have hG'c : ContDiffOn ℝ ∞ G' D := hG.fderivWithin hDu (by simp)
  -- the candidate derivative
  set Φ : P → (P →L[ℝ] B) := fun p => (ContinuousLinearMap.snd ℝ P B).comp
    ((ContinuousLinearMap.inverse (graphMap (G' (p, Y p)))).comp (ContinuousLinearMap.inl ℝ P B))
    with hΦ
  have hder : ∀ p ∈ S, HasFDerivWithinAt Y (Φ p) S p := by
    intro p hp
    obtain ⟨e, he⟩ := hinv p hp
    set f : P × B → P × B := fun q => (q.1, G q) with hf
    set g : P × B → P × B := fun q => (q.1, Y q.1) with hg
    set s : Set (P × B) := S ×ˢ {0} with hs
    have hGd : HasFDerivWithinAt G (G' (p, Y p)) D (p, Y p) :=
      (hG.differentiableOn (by simp) (p, Y p) ⟨hp, mem_univ _⟩).hasFDerivWithinAt
    have hfd : HasFDerivWithinAt f
        ((graphEquiv (G' (p, Y p)) e he : (P × B) ≃L[ℝ] (P × B)) : P × B →L[ℝ] P × B) D
        (g (p, 0)) := by
      have h1 : HasFDerivWithinAt f ((ContinuousLinearMap.fst ℝ P B).prod (G' (p, Y p))) D
          (p, Y p) := hasFDerivWithinAt_fst.prodMk hGd
      convert h1 using 1
      ext x <;> simp [coe_graphEquiv]
    have hgc : Tendsto g (𝓝[s] (p, 0)) (𝓝[D] (g (p, 0))) := by
      have hcw : ContinuousWithinAt g s (p, 0) := by
        have h2 : ContinuousWithinAt (fun q : P × B => Y q.1) s (p, 0) :=
          ContinuousWithinAt.comp (t := S) (hY p hp) continuousWithinAt_fst
            (fun q hq => hq.1)
        exact continuousWithinAt_fst.prodMk h2
      exact hcw.tendsto_nhdsWithin (fun q hq => ⟨hq.1, mem_univ _⟩)
    have hfg : ∀ᶠ x in 𝓝[s] (p, 0), f (g x) = x := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx2 : x.2 = 0 := hx.2
      simp only [hf, hg]
      rw [hGY x.1 hx.1, ← hx2]
    have key := HasFDerivWithinAt.of_local_left_inverse hgc hfd (show (p, (0 : B)) ∈ s from
      ⟨hp, rfl⟩) hfg
    have hinl : HasFDerivWithinAt (fun p : P => (p, (0 : B))) (ContinuousLinearMap.inl ℝ P B) S
        p := (hasFDerivAt_prodMk_left p (0 : B)).hasFDerivWithinAt
    have h3 := key.comp p hinl
      (show MapsTo (fun p : P => (p, (0 : B))) S s from fun q hq => ⟨hq, rfl⟩)
    have h4 := (ContinuousLinearMap.snd ℝ P B).hasFDerivAt.comp_hasFDerivWithinAt p h3
    have e1 : Φ p = (ContinuousLinearMap.snd ℝ P B).comp
        ((((graphEquiv (G' (p, Y p)) e he).symm : (P × B) ≃L[ℝ] (P × B)) : P × B →L[ℝ] P × B).comp
          (ContinuousLinearMap.inl ℝ P B)) := by
      simp only [hΦ]
      rw [← coe_graphEquiv (G' (p, Y p)) e he, ContinuousLinearMap.inverse_equiv]
    rw [e1]
    exact h4
  have hfw : ∀ p ∈ S, fderivWithin ℝ Y S p = Φ p := fun p hp =>
    (hder p hp).fderivWithin (hS p hp)
  have hstep : ∀ n : ℕ, ContDiffOn ℝ n Y S → ContDiffOn ℝ n Φ S := by
    intro n hn
    have h1 : ContDiffOn ℝ n (fun p => G' (p, Y p)) S :=
      (hG'c.of_le (by exact_mod_cast le_top)).comp (contDiffOn_id.prodMk hn)
        (fun p hp => ⟨hp, mem_univ _⟩)
    have h2 : ContDiffOn ℝ n (fun p => graphMap (G' (p, Y p))) S := by
      simp only [graphMap]
      exact contDiffOn_const.add (contDiffOn_const.clm_comp h1)
    have h3 : ContDiffOn ℝ n (fun p => ContinuousLinearMap.inverse (graphMap (G' (p, Y p)))) S := by
      intro p hp
      obtain ⟨e, he⟩ := hinv p hp
      have h4 : ContDiffAt ℝ n ContinuousLinearMap.inverse (graphMap (G' (p, Y p))) := by
        rw [← coe_graphEquiv (G' (p, Y p)) e he]
        exact contDiffAt_map_inverse _
      exact h4.comp_contDiffWithinAt p (h2 p hp)
    exact contDiffOn_const.clm_comp (h3.clm_comp contDiffOn_const)
  have hall : ∀ n : ℕ, ContDiffOn ℝ n Y S := by
    intro n
    induction n with
    | zero => exact contDiffOn_zero.2 hY
    | succ n ih =>
      have : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by norm_cast
      rw [this, contDiffOn_succ_iff_fderivWithin hS]
      refine ⟨fun p hp => (hder p hp).differentiableWithinAt, by simp, ?_⟩
      exact (hstep n ih).congr hfw
  exact contDiffOn_infty.2 hall

end SQG
