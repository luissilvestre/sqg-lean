/-
1D Schur complement spectral theory on a real Hilbert space.

Given a real Hilbert space `H` and a unit vector `u : H` (`‖u‖ = 1`), any bounded self-adjoint
operator `T : H →L[ℝ] H` whose compression `T₁₁ = Q T Q` to `u^⊥` is strictly coercive
(`⟪x, T x⟫ ≥ c ‖x‖²` for `x ∈ u^⊥`, `c > 0`) has a 1D Schur complement
  `S(T) = ⟪u, T u⟫ - ⟪Q (T u), T₁₁⁻¹ (Q (T u))⟫`.

This elementary, completely self-contained module avoids compact-operator spectral theory,
operator square roots, and analytic resolvent perturbation, yet directly yields:
* Lax–Milgram invertibility of coercive bounded operators (`coercive_equiv`, `coercive_isInvertible`),
* exact quadratic-form splitting and spectral gap `c` on `e(T)^⊥` when `S(T) = 0` (`gap_on_mode_perp`),
* `blocks_eigen_abstract` (isolated simple lowest eigenvalue with uniform gap `c` on its complement),
* `critical_iff_abstract` (existence of `(z, q, P)` for `D q = -z P`, `K P = z q` iff `inf spec D < 0`),
* `ContDiffAt` smoothness and the envelope derivative formula for `S(T)` (`contDiffAt_schurVal`,
  `hasDerivAt_schurVal`),
* 1D implicit-function lemmas: continuity of a unique monotone root (`continuousAt_unique_root`),
  differentiability of a root (`hasDerivAt_root_of_hasFDerivAt`), and quadratic tuning via
  2nd-order Taylor + IVT (`ift_quadratic`).
-/
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

open Real Set Filter Topology ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace SQG
namespace SchurSpectral

section Coercive

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- A bounded linear operator `A : V →L[ℝ] V` satisfying `c ‖x‖² ≤ ⟪x, A x⟫` (`c > 0`) is a
continuous linear equivalence (Lax–Milgram). -/
def coerciveEquiv {A : V →L[ℝ] V} {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ x : V, c * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) : V ≃L[ℝ] V :=
  let B : V →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ).comp A
  have hB : IsCoercive B := ⟨c, hc, fun v => by
    change c * ‖v‖ * ‖v‖ ≤ ⟪A v, v⟫
    rw [real_inner_comm, mul_assoc, ← sq]
    exact hcoerc v⟩
  hB.continuousLinearEquivOfBilin

lemma coerciveEquiv_apply {A : V →L[ℝ] V} {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ x : V, c * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) (v : V) :
    coerciveEquiv hc hcoerc v = A v := by
  apply ext_inner_right ℝ
  intro w
  unfold coerciveEquiv
  exact IsCoercive.continuousLinearEquivOfBilin_apply _ v w

lemma coerciveEquiv_toCLM {A : V →L[ℝ] V} {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ x : V, c * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) :
    (coerciveEquiv hc hcoerc : V →L[ℝ] V) = A := by
  ext v; exact coerciveEquiv_apply hc hcoerc v

lemma coercive_isInvertible {A : V →L[ℝ] V} {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ x : V, c * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) : A.IsInvertible :=
  ⟨coerciveEquiv hc hcoerc, coerciveEquiv_toCLM hc hcoerc⟩

lemma coercive_comp_inverse {A : V →L[ℝ] V} {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ x : V, c * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) :
    A.comp A.inverse = ContinuousLinearMap.id ℝ V := by
  have h := coerciveEquiv_toCLM hc hcoerc
  rw [← h, ContinuousLinearMap.inverse_equiv]
  ext x; simp

lemma coercive_inverse_comp {A : V →L[ℝ] V} {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ x : V, c * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) :
    A.inverse.comp A = ContinuousLinearMap.id ℝ V := by
  have h := coerciveEquiv_toCLM hc hcoerc
  rw [← h, ContinuousLinearMap.inverse_equiv]
  ext x; simp

lemma coercive_apply_inverse {A : V →L[ℝ] V} {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ x : V, c * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) (x : V) :
    A (A.inverse x) = x := by
  have h := congrArg (fun f : V →L[ℝ] V => f x) (coercive_comp_inverse hc hcoerc)
  simpa using h

lemma coercive_inverse_apply {A : V →L[ℝ] V} {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ x : V, c * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) (x : V) :
    A.inverse (A x) = x := by
  have h := congrArg (fun f : V →L[ℝ] V => f x) (coercive_inverse_comp hc hcoerc)
  simpa using h

lemma coercive_inverse_symm {A : V →L[ℝ] V} {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ x : V, c * ‖x‖ ^ 2 ≤ ⟪x, A x⟫)
    (hsym : ∀ x y : V, ⟪x, A y⟫ = ⟪A x, y⟫) (x y : V) :
    ⟪x, A.inverse y⟫ = ⟪A.inverse x, y⟫ := by
  conv_lhs => rw [← coercive_apply_inverse hc hcoerc x]
  rw [← hsym (A.inverse x) (A.inverse y), coercive_apply_inverse hc hcoerc y]

lemma coercive_inverse_nonneg {A : V →L[ℝ] V} {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ x : V, c * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) (x : V) :
    0 ≤ ⟪x, A.inverse x⟫ := by
  have h1 := hcoerc (A.inverse x)
  rw [coercive_apply_inverse hc hcoerc x, real_inner_comm] at h1
  exact le_trans (by positivity) h1

lemma coercive_inverse_lower {A : V →L[ℝ] V} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hcoerc : ∀ x : V, c * ‖x‖ ^ 2 ≤ ⟪x, A x⟫)
    (hsym : ∀ x y : V, ⟪x, A y⟫ = ⟪A x, y⟫)
    (hupper : ∀ x : V, ⟪x, A x⟫ ≤ C * ‖x‖ ^ 2) (x : V) :
    (1 / C) * ‖x‖ ^ 2 ≤ ⟪x, A.inverse x⟫ := by
  set y := A.inverse x
  have hAy : A y = x := coercive_apply_inverse hc hcoerc x
  -- Cauchy-Schwarz for symmetric PSD form `⟪·, A ·⟫` applied to `y` and `x`:
  -- `⟪x, A y⟫² ≤ ⟪x, A x⟫ ⟪y, A y⟫`
  have hcs : ⟪x, A y⟫ ^ 2 ≤ ⟪x, A x⟫ * ⟪y, A y⟫ := by
    have hq : ∀ t : ℝ, 0 ≤ ⟪x, A x⟫ * (t * t) + 2 * ⟪x, A y⟫ * t + ⟪y, A y⟫ := by
      intro t
      have h1 := hcoerc (y + t • x)
      have hnn : 0 ≤ ⟪y + t • x, A (y + t • x)⟫ := le_trans (by positivity) h1
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, conj_trivial] at hnn
      have hxy : ⟪y, A x⟫ = ⟪x, A y⟫ := by rw [hsym y x, real_inner_comm]
      rw [hxy] at hnn
      nlinarith
    have := discrim_le_zero hq
    unfold discrim at this
    nlinarith
  rw [hAy, real_inner_self_eq_norm_sq] at hcs
  have hAy_nn : 0 ≤ ⟪y, x⟫ := by
    rw [← hAy]; exact le_trans (by positivity) (hcoerc y)
  have hstep : (‖x‖ ^ 2) ^ 2 ≤ (C * ‖x‖ ^ 2) * ⟪y, x⟫ :=
    hcs.trans (mul_le_mul_of_nonneg_right (hupper x) hAy_nn)
  rw [real_inner_comm] at hstep ⊢
  by_cases hx0 : ‖x‖ = 0
  · rw [hx0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]; exact hAy_nn
  · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0))
    have h1 : ‖x‖ ^ 2 ≤ C * ⟪x, y⟫ := by
      have : ‖x‖ ^ 2 * ‖x‖ ^ 2 ≤ (C * ⟪x, y⟫) * ‖x‖ ^ 2 := by linarith
      exact le_of_mul_le_mul_right this hpos
    rw [real_inner_comm] at h1
    rw [one_div_mul_eq_div, div_le_iff₀ hC]
    linarith

lemma coercive_inverse_norm_le {A : V →L[ℝ] V} {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ x : V, c * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) (x : V) :
    ‖A.inverse x‖ ≤ (1 / c) * ‖x‖ := by
  set y := A.inverse x
  have h1 := hcoerc y
  rw [coercive_apply_inverse hc hcoerc x] at h1
  have h2 : ⟪y, x⟫ ≤ ‖y‖ * ‖x‖ := real_inner_le_norm y x
  have h3 : c * ‖y‖ ^ 2 ≤ ‖y‖ * ‖x‖ := h1.trans h2
  by_cases hy0 : ‖y‖ = 0
  · rw [hy0]; positivity
  · have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
    have h4 : c * ‖y‖ ≤ ‖x‖ := by
      have : (c * ‖y‖) * ‖y‖ ≤ ‖x‖ * ‖y‖ := by linarith
      exact le_of_mul_le_mul_right this hypos
    rw [one_div_mul_eq_div, le_div_iff₀ hc]
    linarith

end Coercive

section Schur

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The closed hyperplane `u^⊥` orthogonal to a unit vector `u : H`. -/
abbrev Uperp (u : H) : Submodule ℝ H := (Submodule.span ℝ ({u} : Set H))ᗮ

instance (u : H) : CompleteSpace (Uperp u) :=
  (Submodule.span ℝ ({u} : Set H)).isClosed_orthogonal.completeSpace_coe

omit [CompleteSpace H] in
lemma mem_Uperp_iff {u x : H} : x ∈ Uperp u ↔ ⟪u, x⟫ = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h; exact h u (Submodule.subset_span (Set.mem_singleton u))
  · intro h y hy
    rw [Submodule.mem_span_singleton] at hy
    rcases hy with ⟨r, rfl⟩
    rw [inner_smul_left, conj_trivial, h, mul_zero]

omit [CompleteSpace H] in
lemma inner_u_subtypeL {u : H} (y : Uperp u) : ⟪u, (Uperp u).subtypeL y⟫ = 0 :=
  mem_Uperp_iff.1 y.2

omit [CompleteSpace H] in
lemma orthogonalProjectionOnto_u {u : H} : (Uperp u).orthogonalProjectionOnto u = 0 := by
  apply ext_inner_right ℝ
  intro y
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, inner_zero_left]
  exact mem_Uperp_iff.1 y.2

omit [CompleteSpace H] in
lemma decomp_u_Uperp {u : H} (hu : ‖u‖ = 1) (x : H) :
    x = ⟪u, x⟫ • u + (Uperp u).subtypeL ((Uperp u).orthogonalProjectionOnto x) := by
  have hmem : x - ⟪u, x⟫ • u ∈ Uperp u := by
    rw [mem_Uperp_iff, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow,
      mul_one, sub_self]
  have hproj : (Uperp u).orthogonalProjectionOnto x = ⟨x - ⟪u, x⟫ • u, hmem⟩ := by
    have h1 : (Uperp u).orthogonalProjectionOnto (x - ⟪u, x⟫ • u) = ⟨x - ⟪u, x⟫ • u, hmem⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x - ⟪u, x⟫ • u, hmem⟩
    rw [map_sub, map_smul, orthogonalProjectionOnto_u, smul_zero, sub_zero] at h1
    exact h1
  rw [hproj]
  change x = ⟪u, x⟫ • u + (x - ⟪u, x⟫ • u)
  abel

omit [CompleteSpace H] in
lemma norm_sq_decomp {u : H} (hu : ‖u‖ = 1) (x : H) :
    ‖x‖ ^ 2 = ⟪u, x⟫ ^ 2 + ‖(Uperp u).orthogonalProjectionOnto x‖ ^ 2 := by
  have h := decomp_u_Uperp hu x
  conv_lhs => rw [h]
  have hperp : ⟪u, (Uperp u).subtypeL ((Uperp u).orthogonalProjectionOnto x)⟫ = 0 :=
    inner_u_subtypeL _
  have hperp' : ⟪(Uperp u).subtypeL ((Uperp u).orthogonalProjectionOnto x), u⟫ = 0 := by
    rw [real_inner_comm]; exact hperp
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, conj_trivial,
    real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
    hperp, hperp', real_inner_self_eq_norm_sq]
  have hsubn : ‖(Uperp u).subtypeL ((Uperp u).orthogonalProjectionOnto x)‖ =
      ‖(Uperp u).orthogonalProjectionOnto x‖ := rfl
  rw [hsubn]
  ring

/-- Upper-left scalar entry `⟪u, T u⟫`, as a bounded linear map of `T`. -/
def block00 (u : H) : (H →L[ℝ] H) →L[ℝ] ℝ :=
  (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ H u)

/-- Off-diagonal vector `Q (T u) ∈ u^⊥`, as a bounded linear map of `T`. -/
def block10 (u : H) : (H →L[ℝ] H) →L[ℝ] Uperp u :=
  (Uperp u).orthogonalProjectionOnto.comp (ContinuousLinearMap.apply ℝ H u)

/-- Lower-right block `Q T Q|_{u^⊥} : u^⊥ →L[ℝ] u^⊥`, as a bounded linear map of `T`. -/
def block11 (u : H) : (H →L[ℝ] H) →L[ℝ] (Uperp u →L[ℝ] Uperp u) :=
  (ContinuousLinearMap.compL ℝ (Uperp u) H (Uperp u) (Uperp u).orthogonalProjectionOnto).comp
    ((ContinuousLinearMap.compL ℝ (Uperp u) H H).flip (Uperp u).subtypeL)

omit [CompleteSpace H] in
@[simp] lemma block00_apply (u : H) (T : H →L[ℝ] H) : block00 u T = ⟪u, T u⟫ := rfl

omit [CompleteSpace H] in
@[simp] lemma block10_apply (u : H) (T : H →L[ℝ] H) :
    block10 u T = (Uperp u).orthogonalProjectionOnto (T u) := rfl

omit [CompleteSpace H] in
@[simp] lemma block11_apply (u : H) (T : H →L[ℝ] H) (y : Uperp u) :
    block11 u T y = (Uperp u).orthogonalProjectionOnto (T ((Uperp u).subtypeL y)) := rfl

omit [CompleteSpace H] in
lemma inner_block11 (u : H) (T : H →L[ℝ] H) (x y : Uperp u) :
    ⟪x, block11 u T y⟫ = ⟪(Uperp u).subtypeL x, T ((Uperp u).subtypeL y)⟫ := by
  rw [block11_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rfl

omit [CompleteSpace H] in
lemma block11_symm (u : H) {T : H →L[ℝ] H} (hsym : ∀ x y : H, ⟪x, T y⟫ = ⟪T x, y⟫)
    (x y : Uperp u) : ⟪x, block11 u T y⟫ = ⟪block11 u T x, y⟫ := by
  rw [inner_block11, real_inner_comm y, inner_block11, hsym, real_inner_comm]

omit [CompleteSpace H] in
lemma block11_coercive {u : H} {T : H →L[ℝ] H} {c : ℝ}
    (hcoerc : ∀ x : H, ⟪u, x⟫ = 0 → c * ‖x‖ ^ 2 ≤ ⟪x, T x⟫) (y : Uperp u) :
    c * ‖y‖ ^ 2 ≤ ⟪y, block11 u T y⟫ := by
  rw [inner_block11]
  have h1 := hcoerc ((Uperp u).subtypeL y) (inner_u_subtypeL y)
  simpa using h1

/-- The `u^⊥` component `v(T) = T₁₁⁻¹ Q (T u)` of the Schur mode. -/
def schurVec (u : H) (T : H →L[ℝ] H) : Uperp u :=
  (block11 u T).inverse (block10 u T)

/-- The canonical Schur mode `e(T) = u - v(T)`. -/
def schurMode (u : H) (T : H →L[ℝ] H) : H :=
  u - (Uperp u).subtypeL (schurVec u T)

/-- The 1D Schur complement `S(T) = ⟪u, T u⟫ - ⟪Q (T u), T₁₁⁻¹ Q (T u)⟫`. -/
def schurVal (u : H) (T : H →L[ℝ] H) : ℝ :=
  block00 u T - ⟪block10 u T, schurVec u T⟫

omit [CompleteSpace H] in
lemma inner_u_schurMode {u : H} (hu : ‖u‖ = 1) (T : H →L[ℝ] H) :
    ⟪u, schurMode u T⟫ = 1 := by
  unfold schurMode
  rw [inner_sub_right, real_inner_self_eq_norm_sq, hu, one_pow, inner_u_subtypeL, sub_zero]

omit [CompleteSpace H] in
lemma schurMode_ne_zero {u : H} (hu : ‖u‖ = 1) (T : H →L[ℝ] H) :
    schurMode u T ≠ 0 := by
  intro h
  have := inner_u_schurMode hu T
  rw [h, inner_zero_right] at this
  norm_num at this

/-- Exact operator action `T (e(T)) = S(T) • u`. -/
lemma apply_schurMode {u : H} (hu : ‖u‖ = 1) {T : H →L[ℝ] H} {c : ℝ} (hc : 0 < c)
    (hsym : ∀ x y : H, ⟪x, T y⟫ = ⟪T x, y⟫)
    (hcoerc : ∀ x : H, ⟪u, x⟫ = 0 → c * ‖x‖ ^ 2 ≤ ⟪x, T x⟫) :
    T (schurMode u T) = schurVal u T • u := by
  have h11 := block11_coercive hcoerc
  have hinv := coercive_apply_inverse hc h11 (block10 u T)
  have hproj : (Uperp u).orthogonalProjectionOnto (T (schurMode u T)) = 0 := by
    unfold schurMode schurVec
    rw [map_sub, map_sub]
    change block10 u T - block11 u T ((block11 u T).inverse (block10 u T)) = 0
    rw [hinv, sub_self]
  have hu_comp : ⟪u, T (schurMode u T)⟫ = schurVal u T := by
    unfold schurMode schurVal
    rw [map_sub, inner_sub_right, hsym u ((Uperp u).subtypeL (schurVec u T))]
    have hinner : ⟪T u, (Uperp u).subtypeL (schurVec u T)⟫ = ⟪block10 u T, schurVec u T⟫ := by
      rw [block10_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
      rfl
    rw [hinner]
    rfl
  rw [decomp_u_Uperp hu (T (schurMode u T)), hu_comp, hproj, map_zero, add_zero]

/-- Exact quadratic-form splitting:
`⟪x, T x⟫ = S(T) ⟪u, x⟫² + ⟪P x + ⟪u, x⟫ v(T), T₁₁ (P x + ⟪u, x⟫ v(T))⟫`. -/
lemma quad_split {u : H} (hu : ‖u‖ = 1) {T : H →L[ℝ] H} {c : ℝ} (hc : 0 < c)
    (hsym : ∀ x y : H, ⟪x, T y⟫ = ⟪T x, y⟫)
    (hcoerc : ∀ x : H, ⟪u, x⟫ = 0 → c * ‖x‖ ^ 2 ≤ ⟪x, T x⟫) (x : H) :
    ⟪x, T x⟫ = schurVal u T * ⟪u, x⟫ ^ 2 +
      ⟪(Uperp u).orthogonalProjectionOnto x + ⟪u, x⟫ • schurVec u T,
       block11 u T ((Uperp u).orthogonalProjectionOnto x + ⟪u, x⟫ • schurVec u T)⟫ := by
  set α := ⟪u, x⟫
  set x₁ := (Uperp u).orthogonalProjectionOnto x
  set v := schurVec u T
  have h11 := block11_coercive hcoerc
  have hT11v : block11 u T v = block10 u T := coercive_apply_inverse hc h11 (block10 u T)
  have hsym11 := block11_symm u hsym
  have hx : x = α • u + (Uperp u).subtypeL x₁ := decomp_u_Uperp hu x
  have hL : ⟪x, T x⟫ = α ^ 2 * block00 u T + 2 * α * ⟪x₁, block10 u T⟫ + ⟪x₁, block11 u T x₁⟫ := by
    conv_lhs => rw [hx]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial]
    have hcross1 : ⟪u, T ((Uperp u).subtypeL x₁)⟫ = ⟪x₁, block10 u T⟫ := by
      rw [hsym, real_inner_comm, block10_apply]
      exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left x₁ (T u)).symm
    have hcross2 : ⟪(Uperp u).subtypeL x₁, T u⟫ = ⟪x₁, block10 u T⟫ := by
      rw [block10_apply]
      exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left x₁ (T u)).symm
    rw [hcross1, hcross2, ← inner_block11]
    have h00 : ⟪u, T u⟫ = block00 u T := rfl
    rw [h00]
    ring
  have hR : ⟪x₁ + α • v, block11 u T (x₁ + α • v)⟫ =
      ⟪x₁, block11 u T x₁⟫ + 2 * α * ⟪x₁, block10 u T⟫ + α ^ 2 * ⟪block10 u T, v⟫ := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial, hT11v]
    have h1 : ⟪v, block11 u T x₁⟫ = ⟪x₁, block10 u T⟫ := by
      rw [hsym11, hT11v, real_inner_comm]
    rw [h1, real_inner_comm v (block10 u T)]
    ring
  rw [hL, hR]
  unfold schurVal
  ring

/-- `S(T) = ⟪e(T), T (e(T))⟫`. -/
lemma schurVal_eq_inner_mode {u : H} (hu : ‖u‖ = 1) {T : H →L[ℝ] H} {c : ℝ} (hc : 0 < c)
    (hsym : ∀ x y : H, ⟪x, T y⟫ = ⟪T x, y⟫)
    (hcoerc : ∀ x : H, ⟪u, x⟫ = 0 → c * ‖x‖ ^ 2 ≤ ⟪x, T x⟫) :
    schurVal u T = ⟪schurMode u T, T (schurMode u T)⟫ := by
  rw [apply_schurMode hu hc hsym hcoerc, inner_smul_right, real_inner_comm,
    inner_u_schurMode hu T, mul_one]

/-- Variational characterization: `S(T) ≥ 0` iff `T` is positive semidefinite. -/
lemma schurVal_nonneg_iff {u : H} (hu : ‖u‖ = 1) {T : H →L[ℝ] H} {c : ℝ} (hc : 0 < c)
    (hsym : ∀ x y : H, ⟪x, T y⟫ = ⟪T x, y⟫)
    (hcoerc : ∀ x : H, ⟪u, x⟫ = 0 → c * ‖x‖ ^ 2 ≤ ⟪x, T x⟫) :
    0 ≤ schurVal u T ↔ ∀ x : H, 0 ≤ ⟪x, T x⟫ := by
  constructor
  · intro hS x
    rw [quad_split hu hc hsym hcoerc x]
    have h1 : 0 ≤ schurVal u T * ⟪u, x⟫ ^ 2 := mul_nonneg hS (sq_nonneg _)
    have h2 : 0 ≤ ⟪(Uperp u).orthogonalProjectionOnto x + ⟪u, x⟫ • schurVec u T,
        block11 u T ((Uperp u).orthogonalProjectionOnto x + ⟪u, x⟫ • schurVec u T)⟫ :=
      le_trans (by positivity) (block11_coercive hcoerc _)
    linarith
  · intro hT
    rw [schurVal_eq_inner_mode hu hc hsym hcoerc]
    exact hT _

/-- **Spectral gap on `e(T)^⊥`**: if `S(T) = 0`, then `⟪x, T x⟫ ≥ c ‖x‖²` for every `x ⊥ e(T)`!
The proof uses the miraculous identity `‖x₁ + α v‖² = ‖x₁‖² + 2 α² + α² ‖v‖² ≥ ‖x‖²` whenever
`α = ⟪x₁, v⟫`. -/
lemma gap_on_mode_perp {u : H} (hu : ‖u‖ = 1) {T : H →L[ℝ] H} {c : ℝ} (hc : 0 < c)
    (hsym : ∀ x y : H, ⟪x, T y⟫ = ⟪T x, y⟫)
    (hcoerc : ∀ x : H, ⟪u, x⟫ = 0 → c * ‖x‖ ^ 2 ≤ ⟪x, T x⟫)
    (hzero : schurVal u T = 0) {x : H} (hperp : ⟪schurMode u T, x⟫ = 0) :
    c * ‖x‖ ^ 2 ≤ ⟪x, T x⟫ := by
  set α := ⟪u, x⟫
  set x₁ := (Uperp u).orthogonalProjectionOnto x
  set v := schurVec u T
  have hα_eq : α = ⟪x₁, v⟫ := by
    unfold schurMode at hperp
    rw [inner_sub_left, sub_eq_zero] at hperp
    have h1 : ⟪(Uperp u).subtypeL v, x⟫ = ⟪v, x₁⟫ :=
      (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left v x).symm
    rw [h1] at hperp
    rw [real_inner_comm]
    exact hperp
  have hnorm_ge : ‖x‖ ^ 2 ≤ ‖x₁ + α • v‖ ^ 2 := by
    have hvx : ⟪v, x₁⟫ = α := by rw [real_inner_comm, ← hα_eq]
    rw [norm_sq_decomp hu x, ← real_inner_self_eq_norm_sq (x₁ + α • v), inner_add_left, inner_add_right,
      inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      conj_trivial, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hvx, ← hα_eq]
    nlinarith [sq_nonneg α, sq_nonneg ‖v‖]
  rw [quad_split hu hc hsym hcoerc x, hzero, zero_mul, zero_add]
  exact le_trans (mul_le_mul_of_nonneg_left hnorm_ge hc.le) (block11_coercive hcoerc _)

/-- **Abstract `blocks_eigen`:** if `D` is bounded symmetric with `D ≥ c` on `u^⊥` (`c > 0`), and
`Δ = inf_{‖x‖=1} ⟪x, D x⟫ < c`, then `Δ` is a simple isolated eigenvalue with unit eigenvector `e₀`
and `⟪x, D x⟫ ≥ c ‖x‖²` for every `x ⊥ e₀`! -/
theorem blocks_eigen_abstract {u : H} (hu : ‖u‖ = 1) {D : H →L[ℝ] H} {c Δ : ℝ} (_hc : 0 < c)
    (hsym : ∀ x y : H, ⟪x, D y⟫ = ⟪D x, y⟫)
    (hcoerc : ∀ x : H, ⟪u, x⟫ = 0 → c * ‖x‖ ^ 2 ≤ ⟪x, D x⟫)
    (hΔ_le : ∀ x : H, Δ * ‖x‖ ^ 2 ≤ ⟪x, D x⟫)
    (hΔ_inf : ∀ ε : ℝ, 0 < ε → ∃ x : H, ‖x‖ = 1 ∧ ⟪x, D x⟫ < Δ + ε)
    (hΔ_lt : Δ < c) :
    ∃ e₀ : H, ‖e₀‖ = 1 ∧ D e₀ = Δ • e₀ ∧
      ∀ x : H, ⟪e₀, x⟫ = 0 → c * ‖x‖ ^ 2 ≤ ⟪x, D x⟫ := by
  set T : H →L[ℝ] H := D - Δ • ContinuousLinearMap.id ℝ H
  have hT_sym : ∀ x y : H, ⟪x, T y⟫ = ⟪T x, y⟫ := fun x y => by
    simp only [T, sub_apply, smul_apply, id_apply, inner_sub_right, inner_sub_left,
      inner_smul_right, inner_smul_left, conj_trivial, hsym]
  have hT_coerc : ∀ x : H, ⟪u, x⟫ = 0 → (c - Δ) * ‖x‖ ^ 2 ≤ ⟪x, T x⟫ := fun x hx => by
    simp only [T, sub_apply, smul_apply, id_apply, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    linarith [hcoerc x hx]
  have hcΔ : 0 < c - Δ := sub_pos.2 hΔ_lt
  have hT_nn : ∀ x : H, 0 ≤ ⟪x, T x⟫ := fun x => by
    simp only [T, sub_apply, smul_apply, id_apply, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    linarith [hΔ_le x]
  have hS_nn : 0 ≤ schurVal u T := (schurVal_nonneg_iff hu hcΔ hT_sym hT_coerc).2 hT_nn
  have hS_zero : schurVal u T = 0 := by
    by_contra hne
    have hS_pos : 0 < schurVal u T := lt_of_le_of_ne hS_nn (Ne.symm hne)
    -- If `S(T) > 0`, then `T` is strictly positive: find `c₀ > 0` with `c₀ ‖x‖² ≤ ⟪x, T x⟫`
    -- using `‖x‖² = α² + ‖x₁‖²` and `‖x₁‖² ≤ 2 ‖x₁ + α v‖² + 2 α² ‖v‖²`
    set v := schurVec u T
    set c₀ := min (schurVal u T / (2 * (1 + 2 * ‖v‖ ^ 2))) ((c - Δ) / 2)
    have hc₀ : 0 < c₀ := lt_min (by positivity) (half_pos hcΔ)
    obtain ⟨x, hx1, hx_lt⟩ := hΔ_inf c₀ hc₀
    have hTx_lt : ⟪x, T x⟫ < c₀ := by
      simp only [T, sub_apply, smul_apply, id_apply, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hx1, one_pow, mul_one]
      linarith
    have hsplit := quad_split hu hcΔ hT_sym hT_coerc x
    have h11 := block11_coercive hT_coerc ((Uperp u).orthogonalProjectionOnto x + ⟪u, x⟫ • v)
    have hTx_ge : schurVal u T * ⟪u, x⟫ ^ 2 + (c - Δ) * ‖(Uperp u).orthogonalProjectionOnto x + ⟪u, x⟫ • v‖ ^ 2 ≤
        ⟪x, T x⟫ := by linarith
    have htri : ‖(Uperp u).orthogonalProjectionOnto x‖ ^ 2 ≤
        2 * ‖(Uperp u).orthogonalProjectionOnto x + ⟪u, x⟫ • v‖ ^ 2 + 2 * ⟪u, x⟫ ^ 2 * ‖v‖ ^ 2 := by
      have h1 : ‖(Uperp u).orthogonalProjectionOnto x‖ ≤
          ‖(Uperp u).orthogonalProjectionOnto x + ⟪u, x⟫ • v‖ + ‖⟪u, x⟫ • v‖ := by
        simpa [sub_eq_add_neg] using norm_sub_le ((Uperp u).orthogonalProjectionOnto x + ⟪u, x⟫ • v) (⟪u, x⟫ • v)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [norm_smul, Real.norm_eq_abs] at h2
      nlinarith [sq_nonneg (‖(Uperp u).orthogonalProjectionOnto x + ⟪u, x⟫ • v‖ - |⟪u, x⟫| * ‖v‖),
        sq_abs ⟪u, x⟫]
    have hdecomp := norm_sq_decomp hu x
    rw [hx1, one_pow] at hdecomp
    have hc0_le1 : c₀ * (1 + 2 * ‖v‖ ^ 2) ≤ schurVal u T / 2 := by
      have h1 : c₀ ≤ schurVal u T / (2 * (1 + 2 * ‖v‖ ^ 2)) := min_le_left _ _
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + 2 * ‖v‖ ^ 2))).1 h1
      linarith
    have hc0_le2 : 2 * c₀ ≤ c - Δ := by
      have : c₀ ≤ (c - Δ) / 2 := min_le_right _ _; linarith
    have hge : c₀ ≤ ⟪x, T x⟫ := by
      have h1 : 1 ≤ (1 + 2 * ‖v‖ ^ 2) * ⟪u, x⟫ ^ 2 +
          2 * ‖(Uperp u).orthogonalProjectionOnto x + ⟪u, x⟫ • v‖ ^ 2 := by linarith
      have h2 : c₀ ≤ c₀ * (1 + 2 * ‖v‖ ^ 2) * ⟪u, x⟫ ^ 2 +
          (2 * c₀) * ‖(Uperp u).orthogonalProjectionOnto x + ⟪u, x⟫ • v‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left h1 hc₀.le
        linarith
      nlinarith [sq_nonneg ⟪u, x⟫, sq_nonneg ‖(Uperp u).orthogonalProjectionOnto x + ⟪u, x⟫ • v‖]
    linarith
  set e := schurMode u T
  have he_ne : e ≠ 0 := schurMode_ne_zero hu T
  have he_norm : 0 < ‖e‖ := norm_pos_iff.2 he_ne
  set e₀ := ‖e‖⁻¹ • e
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀, norm_smul, inv_mul_cancel₀ he_norm.ne']
  have hTe : T e = 0 := by
    rw [apply_schurMode hu hcΔ hT_sym hT_coerc, hS_zero, zero_smul]
  have hDe₀ : D e₀ = Δ • e₀ := by
    have hDe : D e = Δ • e := by
      have : D e - Δ • e = 0 := hTe
      exact sub_eq_zero.1 this
    dsimp only [e₀]
    rw [map_smul, hDe, smul_comm]
  refine ⟨e₀, he₀_norm, hDe₀, fun x hx => ?_⟩
  have hperp : ⟪e, x⟫ = 0 := by
    simp only [e₀, inner_smul_left, conj_trivial] at hx
    exact (mul_eq_zero.1 hx).resolve_left (inv_ne_zero he_norm.ne')
  have hgap := gap_on_mode_perp hu hcΔ hT_sym hT_coerc hS_zero hperp
  simp only [T, sub_apply, smul_apply, id_apply, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq] at hgap
  linarith

/-- Smoothness of `schurVal u` at any operator `T` whose lower-right block `block11 u T` is
coercive. -/
lemma contDiffAt_schurVal {u : H} {T : H →L[ℝ] H} {c : ℝ} {n : WithTop ℕ∞} (hc : 0 < c)
    (hcoerc : ∀ x : H, ⟪u, x⟫ = 0 → c * ‖x‖ ^ 2 ≤ ⟪x, T x⟫) :
    ContDiffAt ℝ n (schurVal u) T := by
  have hinv : (block11 u T).IsInvertible := coercive_isInvertible hc (block11_coercive hcoerc)
  have h1 : ContDiffAt ℝ n (fun S : H →L[ℝ] H => block00 u S) T :=
    (ContinuousLinearMap.contDiff (block00 u)).contDiffAt
  have h2 : ContDiffAt ℝ n (fun S : H →L[ℝ] H => block10 u S) T :=
    (ContinuousLinearMap.contDiff (block10 u)).contDiffAt
  have hb11_cd : ContDiff ℝ n (fun S : H →L[ℝ] H => block11 u S) :=
    contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)
  have h3 : ContDiffAt ℝ n (fun S : H →L[ℝ] H => (block11 u S).inverse) T :=
    hinv.contDiffAt_map_inverse.comp T hb11_cd.contDiffAt
  have h4 : ContDiffAt ℝ n (schurVec u) T := h3.clm_apply h2
  exact h1.sub (ContDiffAt.inner ℝ h2 h4)

/-- Exact algebraic difference identity for the 1D Schur complement (no error term!):
`schurVal u T₂ - schurVal u T₁ = ⟪schurMode u T₁, (T₂ - T₁) (schurMode u T₂)⟫`. -/
lemma schurVal_sub_eq {u : H} (hu : ‖u‖ = 1) {T₁ T₂ : H →L[ℝ] H} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hT₁_sym : ∀ x y : H, ⟪x, T₁ y⟫ = ⟪T₁ x, y⟫)
    (hT₂_sym : ∀ x y : H, ⟪x, T₂ y⟫ = ⟪T₂ x, y⟫)
    (hcoerc₁ : ∀ x : H, ⟪u, x⟫ = 0 → c₁ * ‖x‖ ^ 2 ≤ ⟪x, T₁ x⟫)
    (hcoerc₂ : ∀ x : H, ⟪u, x⟫ = 0 → c₂ * ‖x‖ ^ 2 ≤ ⟪x, T₂ x⟫) :
    schurVal u T₂ - schurVal u T₁ = ⟪schurMode u T₁, (T₂ - T₁) (schurMode u T₂)⟫ := by
  have h1 : T₁ (schurMode u T₁) = schurVal u T₁ • u := apply_schurMode hu hc₁ hT₁_sym hcoerc₁
  have h2 : T₂ (schurMode u T₂) = schurVal u T₂ • u := apply_schurMode hu hc₂ hT₂_sym hcoerc₂
  simp only [sub_apply, inner_sub_right]
  have hA : ⟪schurMode u T₁, T₂ (schurMode u T₂)⟫ = schurVal u T₂ := by
    rw [h2, inner_smul_right, real_inner_comm, inner_u_schurMode hu, mul_one]
  have hB : ⟪schurMode u T₁, T₁ (schurMode u T₂)⟫ = schurVal u T₁ := by
    rw [hT₁_sym, h1, inner_smul_left, conj_trivial, inner_u_schurMode hu, mul_one]
  rw [hA, hB]

/-- Continuity of `schurMode u` at any operator `T` whose lower-right block `block11 u T` is
coercive. -/
lemma continuousAt_schurMode {u : H} {T : H →L[ℝ] H} {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ x : H, ⟪u, x⟫ = 0 → c * ‖x‖ ^ 2 ≤ ⟪x, T x⟫) :
    ContinuousAt (schurMode u) T := by
  have hinv : (block11 u T).IsInvertible := coercive_isInvertible hc (block11_coercive hcoerc)
  have hb11_cd : ContDiff ℝ 1 (fun S : H →L[ℝ] H => block11 u S) :=
    contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)
  have h2 : ContDiffAt ℝ 1 (fun S : H →L[ℝ] H => block10 u S) T :=
    (ContinuousLinearMap.contDiff (block10 u)).contDiffAt
  have h3 : ContDiffAt ℝ 1 (fun S : H →L[ℝ] H => (block11 u S).inverse) T :=
    hinv.contDiffAt_map_inverse.comp T hb11_cd.contDiffAt
  have hv : ContinuousAt (schurVec u) T := (h3.clm_apply h2).continuousAt
  exact continuousAt_const.sub ((Uperp u).subtypeL.continuous.continuousAt.comp hv)

/-- Envelope derivative formula: for any curve `t ↦ T t` of symmetric operators with
`HasDerivAt T T' t₀` and `block11 u (T t₀)` coercive,
`HasDerivAt (fun t => schurVal u (T t)) ⟪schurMode u (T t₀), T' (schurMode u (T t₀))⟫ t₀`. -/
lemma hasDerivAt_schurVal {u : H} (hu : ‖u‖ = 1) {T : ℝ → (H →L[ℝ] H)} {T' : H →L[ℝ] H}
    {t₀ c : ℝ} (hc : 0 < c)
    (hT_sym : ∀ᶠ t in 𝓝 t₀, ∀ x y : H, ⟪x, T t y⟫ = ⟪T t x, y⟫)
    (hcoerc : ∀ x : H, ⟪u, x⟫ = 0 → c * ‖x‖ ^ 2 ≤ ⟪x, T t₀ x⟫)
    (hdT : HasDerivAt T T' t₀) :
    HasDerivAt (fun t => schurVal u (T t))
      ⟪schurMode u (T t₀), T' (schurMode u (T t₀))⟫ t₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hT_sl : Tendsto (fun s : ℝ => s⁻¹ • (T (t₀ + s) - T t₀)) (𝓝[≠] 0) (𝓝 T') :=
    hasDerivAt_iff_tendsto_slope_zero.1 hdT
  have hshift : Tendsto (fun s : ℝ => t₀ + s) (𝓝[≠] 0) (𝓝 t₀) := by
    have h0 : Tendsto (fun s : ℝ => t₀ + s) (𝓝 (0 : ℝ)) (𝓝 (t₀ + 0)) :=
      tendsto_const_nhds.add tendsto_id
    rw [add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hT_cont : ContinuousAt T t₀ := hdT.continuousAt
  -- Near `t₀`, `T t` stays `c/2`-coercive on `u^⊥`
  have hcoerc_ev : ∀ᶠ t in 𝓝 t₀, ∀ x : H, ⟪u, x⟫ = 0 → (c / 2) * ‖x‖ ^ 2 ≤ ⟪x, T t x⟫ := by
    have hnear : ∀ᶠ t in 𝓝 t₀, ‖T t - T t₀‖ < c / 2 := by
      have h0 : ‖T t₀ - T t₀‖ < c / 2 := by simp [half_pos hc]
      exact (hT_cont.sub continuousAt_const).norm.eventually (gt_mem_nhds h0)
    filter_upwards [hnear] with t ht x hx
    have h1 := hcoerc x hx
    have hdiff : |⟪x, (T t - T t₀) x⟫| ≤ (c / 2) * ‖x‖ ^ 2 := by
      calc |⟪x, (T t - T t₀) x⟫| ≤ ‖x‖ * ‖(T t - T t₀) x‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖T t - T t₀‖ * ‖x‖) := mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)
        _ = ‖T t - T t₀‖ * ‖x‖ ^ 2 := by ring
        _ ≤ (c / 2) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right ht.le (sq_nonneg _)
    simp only [sub_apply, inner_sub_right] at hdiff
    linarith [(abs_le.1 hdiff).1]
  have he_lim : Tendsto (fun s : ℝ => schurMode u (T (t₀ + s))) (𝓝[≠] 0) (𝓝 (schurMode u (T t₀))) :=
    ((continuousAt_schurMode hc hcoerc).comp hT_cont).tendsto.comp hshift
  have hlim : Tendsto (fun s : ℝ => ⟪schurMode u (T t₀),
      (s⁻¹ • (T (t₀ + s) - T t₀)) (schurMode u (T (t₀ + s)))⟫)
      (𝓝[≠] 0) (𝓝 ⟪schurMode u (T t₀), T' (schurMode u (T t₀))⟫) := by
    have happ : Tendsto (fun s : ℝ => (s⁻¹ • (T (t₀ + s) - T t₀)) (schurMode u (T (t₀ + s))))
        (𝓝[≠] 0) (𝓝 (T' (schurMode u (T t₀)))) := by
      have hc_app : Continuous (fun p : (H →L[ℝ] H) × H => p.1 p.2) :=
        isBoundedBilinearMap_apply.continuous
      exact (hc_app.tendsto (T', schurMode u (T t₀))).comp (hT_sl.prodMk_nhds he_lim)
    exact tendsto_const_nhds.inner happ
  refine hlim.congr' ?_
  filter_upwards [hshift.eventually hT_sym, hshift.eventually hcoerc_ev] with s hsym_s hco_s
  have hsub := schurVal_sub_eq hu hc (half_pos hc) hT_sym.self_of_nhds hsym_s hcoerc hco_s
  rw [smul_eq_mul, hsub, smul_apply, inner_smul_right]

/-- **Abstract `critical_iff`:** if `D` is bounded symmetric with `D ≥ c` on `u^⊥` (`c > 0`),
`K` is bounded symmetric with `c_k ‖x‖² ≤ ⟪x, K x⟫ ≤ C ‖x‖²`, then there exist `ζ > 0` and `q, P`
with `D q = -ζ P`, `K P = ζ q`, `⟪q, D q⟫ = -1`, `⟪u, q⟫ > 0` iff `∃ x, ⟪x, D x⟫ < 0`. -/
theorem critical_iff_abstract {u : H} (hu : ‖u‖ = 1) {D K : H →L[ℝ] H} {c c_k C : ℝ}
    (hc : 0 < c) (hc_k : 0 < c_k) (hC : 0 < C)
    (hD_sym : ∀ x y : H, ⟪x, D y⟫ = ⟪D x, y⟫)
    (hK_sym : ∀ x y : H, ⟪x, K y⟫ = ⟪K x, y⟫)
    (hD_coerc : ∀ x : H, ⟪u, x⟫ = 0 → c * ‖x‖ ^ 2 ≤ ⟪x, D x⟫)
    (hK_lo : ∀ x : H, c_k * ‖x‖ ^ 2 ≤ ⟪x, K x⟫)
    (hK_hi : ∀ x : H, ⟪x, K x⟫ ≤ C * ‖x‖ ^ 2) :
    (∃ (ζ : ℝ) (q P : H), 0 < ζ ∧ D q = -ζ • P ∧ K P = ζ • q ∧
        ⟪q, D q⟫ = -1 ∧ 0 < ⟪u, q⟫) ↔
      ∃ x : H, ⟪x, D x⟫ < 0 := by
  constructor
  · rintro ⟨ζ, q, P, -, -, -, hnorm, -⟩
    exact ⟨q, by linarith⟩
  · rintro ⟨x₀, hx₀⟩
    set Kinv := K.inverse
    have hKinv_sym : ∀ x y : H, ⟪x, Kinv y⟫ = ⟪Kinv x, y⟫ :=
      coercive_inverse_symm hc_k hK_lo hK_sym
    have hKinv_nn : ∀ x : H, 0 ≤ ⟪x, Kinv x⟫ :=
      coercive_inverse_nonneg hc_k hK_lo
    have hKinv_lo : ∀ x : H, (1 / C) * ‖x‖ ^ 2 ≤ ⟪x, Kinv x⟫ :=
      coercive_inverse_lower hc_k hC hK_lo hK_sym hK_hi
    set M : ℝ → (H →L[ℝ] H) := fun ξ => D + ξ • Kinv
    have hM_sym : ∀ ξ x y, ⟪x, M ξ y⟫ = ⟪M ξ x, y⟫ := fun ξ x y => by
      simp only [M, add_apply, smul_apply, inner_add_right, inner_add_left,
        inner_smul_right, inner_smul_left, conj_trivial, hD_sym, hKinv_sym]
    have hM_coerc : ∀ {ξ}, 0 ≤ ξ → ∀ x : H, ⟪u, x⟫ = 0 → c * ‖x‖ ^ 2 ≤ ⟪x, M ξ x⟫ := by
      intro ξ hξ x hx
      simp only [M, add_apply, smul_apply, inner_add_right, inner_smul_right]
      have h1 := hD_coerc x hx
      have h2 : 0 ≤ ξ * ⟪x, Kinv x⟫ := mul_nonneg hξ (hKinv_nn x)
      linarith
    have hS0_neg : schurVal u (M 0) < 0 := by
      by_contra hge
      push Not at hge
      have hnn := (schurVal_nonneg_iff hu hc (hM_sym 0) (hM_coerc le_rfl)).1 hge x₀
      simp only [M, zero_smul, add_zero] at hnn
      linarith
    set R : ℝ := C * (‖D‖ + 1)
    have hR_pos : 0 < R := mul_pos hC (by positivity)
    have hSR_pos : 0 < schurVal u (M R) := by
      rw [schurVal_eq_inner_mode hu hc (hM_sym R) (hM_coerc hR_pos.le)]
      set e := schurMode u (M R)
      have he_pos : 0 < ‖e‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (schurMode_ne_zero hu _))
      simp only [M, add_apply, smul_apply, inner_add_right, inner_smul_right]
      have h1 : -(‖D‖ * ‖e‖ ^ 2) ≤ ⟪e, D e⟫ := by
        have := abs_real_inner_le_norm e (D e)
        have := (abs_le.1 this).1
        have := ContinuousLinearMap.le_opNorm D e
        nlinarith [norm_nonneg e]
      have h2 : (‖D‖ + 1) * ‖e‖ ^ 2 ≤ R * ⟪e, Kinv e⟫ := by
        have := mul_le_mul_of_nonneg_left (hKinv_lo e) hR_pos.le
        have hEq : R * ((1 / C) * ‖e‖ ^ 2) = (‖D‖ + 1) * ‖e‖ ^ 2 := by
          dsimp only [R]; field_simp [hC.ne']
        linarith
      linarith
    have hcont : ContinuousOn (fun ξ => schurVal u (M ξ)) (Icc 0 R) := by
      intro ξ hξ
      have hM_cd : ContDiffAt ℝ 1 M ξ :=
        contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
      exact ((contDiffAt_schurVal hc (hM_coerc hξ.1)).comp ξ hM_cd).continuousAt.continuousWithinAt
    have hmem : (0 : ℝ) ∈ Icc (schurVal u (M 0)) (schurVal u (M R)) := ⟨hS0_neg.le, hSR_pos.le⟩
    obtain ⟨ξ₀, hξ₀_mem, hSξ₀⟩ := intermediate_value_Icc hR_pos.le hcont hmem
    dsimp only at hSξ₀
    have hξ₀_pos : 0 < ξ₀ := by
      rcases eq_or_lt_of_le hξ₀_mem.1 with h0 | hpos
      · rw [← h0] at hSξ₀; linarith
      · exact hpos
    set q₀ := schurMode u (M ξ₀)
    have hMq₀ : M ξ₀ q₀ = 0 := by
      dsimp only [q₀]
      rw [apply_schurMode hu hc (hM_sym ξ₀) (hM_coerc hξ₀_pos.le), hSξ₀, zero_smul]
    have hDq₀ : D q₀ = -(ξ₀ • Kinv q₀) := by
      have : D q₀ + ξ₀ • Kinv q₀ = 0 := hMq₀
      exact eq_neg_of_add_eq_zero_left this
    have hq₀_ne : q₀ ≠ 0 := schurMode_ne_zero hu _
    have hq₀Kinv_pos : 0 < ⟪q₀, Kinv q₀⟫ :=
      lt_of_lt_of_le (mul_pos (div_pos one_pos hC) (sq_pos_of_pos (norm_pos_iff.2 hq₀_ne)))
        (hKinv_lo q₀)
    have hDq₀_neg : ⟪q₀, D q₀⟫ < 0 := by
      rw [hDq₀, inner_neg_right, inner_smul_right]
      linarith [mul_pos hξ₀_pos hq₀Kinv_pos]
    set s := √(-⟪q₀, D q₀⟫)
    have hs_pos : 0 < s := sqrt_pos.2 (by linarith)
    set ζ := √ξ₀
    have hζ_pos : 0 < ζ := sqrt_pos.2 hξ₀_pos
    set q := s⁻¹ • q₀
    set P := (ζ / s) • Kinv q₀
    refine ⟨ζ, q, P, hζ_pos, ?_, ?_, ?_, ?_⟩
    · simp only [q, P, map_smul, hDq₀, smul_smul, ← neg_smul]
      congr 1
      have hsq : ζ * (ζ / s) = s⁻¹ * ξ₀ := by
        rw [show ζ * (ζ / s) = (ζ * ζ) / s by ring, mul_self_sqrt hξ₀_pos.le]; ring
      linarith
    · simp only [q, P, map_smul, Kinv, coercive_apply_inverse hc_k hK_lo, smul_smul, div_eq_mul_inv]
    · simp only [q, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
      have hs2 : s * s = -⟪q₀, D q₀⟫ := mul_self_sqrt (by linarith)
      field_simp [hs_pos.ne']
      linarith
    · simp only [q, q₀, inner_smul_right, inner_u_schurMode hu, mul_one]
      exact inv_pos.2 hs_pos

end Schur

section Calculus1D

/-- Continuity of a root `x ↦ r x` of `F(x, r x) = 0` when `F` is continuous and strictly
increasing in its second argument. -/
lemma continuousAt_unique_root {F : ℝ → ℝ → ℝ} {r : ℝ → ℝ} {x₀ : ℝ}
    (hF_cont : ∀ y, ContinuousAt (fun x => F x y) x₀)
    (hF_mono : ∀ x, ∀ y₁ y₂, y₁ < y₂ → F x y₁ < F x y₂)
    (hroot : ∀ᶠ x in 𝓝 x₀, F x (r x) = 0) :
    ContinuousAt r x₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hr0 : F x₀ (r x₀) = 0 := hroot.self_of_nhds
  have hlo : F x₀ (r x₀ - ε / 2) < 0 := by
    rw [← hr0]; exact hF_mono x₀ _ _ (by linarith)
  have hhi : 0 < F x₀ (r x₀ + ε / 2) := by
    rw [← hr0]; exact hF_mono x₀ _ _ (by linarith)
  have h1 : ∀ᶠ x in 𝓝 x₀, F x (r x₀ - ε / 2) < 0 :=
    (hF_cont (r x₀ - ε / 2)).eventually (gt_mem_nhds hlo)
  have h2 : ∀ᶠ x in 𝓝 x₀, 0 < F x (r x₀ + ε / 2) :=
    (hF_cont (r x₀ + ε / 2)).eventually (lt_mem_nhds hhi)
  have hball := (hroot.and (h1.and h2))
  rw [Metric.eventually_nhds_iff] at hball
  obtain ⟨δ, hδ, hsub⟩ := hball
  refine ⟨δ, hδ, fun x hx => ?_⟩
  obtain ⟨hrx, hfx_lo, hfx_hi⟩ := hsub hx
  have hgt : r x₀ - ε / 2 < r x := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with h | h
    · rw [← h, hrx] at hfx_lo; linarith
    · linarith [hF_mono x _ _ h]
  have hlt : r x < r x₀ + ε / 2 := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with h | h
    · rw [h, hrx] at hfx_hi; linarith
    · linarith [hF_mono x _ _ h]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Differentiability of a continuous root `x ↦ r x` of `F(x, r x) = 0` at `x₀` when `F` is
Fréchet differentiable at `(x₀, r x₀)` with `b ≠ 0`. -/
lemma hasDerivAt_root_of_hasFDerivAt {F : ℝ × ℝ → ℝ} {r : ℝ → ℝ} {x₀ a b : ℝ}
    (hb : b ≠ 0)
    (hF : HasFDerivAt F (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (x₀, r x₀))
    (hr_cont : ContinuousAt r x₀)
    (hroot : ∀ᶠ x in 𝓝 x₀, F (x, r x) = 0) :
    HasDerivAt r (-a / b) x₀ := by
  have hr0 : F (x₀, r x₀) = 0 := hroot.self_of_nhds
  rw [hasDerivAt_iff_isLittleO]
  have hF_o := hF.isLittleO
  -- Pull back the little-o along `x ↦ (x, r x)`
  have hpair_cont : Tendsto (fun x => (x, r x)) (𝓝 x₀) (𝓝 (x₀, r x₀)) :=
    continuousAt_id.prodMk hr_cont
  have ho1 := hF_o.comp_tendsto hpair_cont
  -- First show `|r x - r x₀| ≤ (2*|a|/|b| + 1) |x - x₀|` near `x₀`
  have hbound := ho1.bound (half_pos (abs_pos.2 hb))
  have hlip : ∀ᶠ x in 𝓝 x₀, ‖r x - r x₀‖ ≤ (2 * |a| / |b| + 1) * ‖x - x₀‖ := by
    filter_upwards [hroot, hbound] with x hrx hbd
    dsimp only [Function.comp_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul] at hbd
    rw [hrx, hr0, sub_self, zero_sub, norm_neg] at hbd
    have hprod_norm : ‖(x, r x) - (x₀, r x₀)‖ ≤ ‖x - x₀‖ + ‖r x - r x₀‖ := by
      have : (x, r x) - (x₀, r x₀) = (x - x₀, r x - r x₀) := rfl
      rw [this, Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    have htri : |b| * ‖r x - r x₀‖ - |a| * ‖x - x₀‖ ≤ ‖a * (x - x₀) + b * (r x - r x₀)‖ := by
      simp only [Real.norm_eq_abs]
      have h1 := abs_sub_abs_le_abs_add (b * (r x - r x₀)) (a * (x - x₀))
      rw [add_comm, abs_mul, abs_mul] at h1
      linarith
    have hstep : |b| * ‖r x - r x₀‖ - |a| * ‖x - x₀‖ ≤ (|b| / 2) * (‖x - x₀‖ + ‖r x - r x₀‖) :=
      htri.trans (hbd.trans (mul_le_mul_of_nonneg_left hprod_norm (by positivity)))
    have hstep2 : (|b| / 2) * ‖r x - r x₀‖ ≤ (|a| + |b| / 2) * ‖x - x₀‖ := by linarith
    have hbpos : 0 < |b| := abs_pos.2 hb
    have hstep3 : ‖r x - r x₀‖ ≤ (2 * |a| / |b| + 1) * ‖x - x₀‖ := by
      have hmul : (|b| / 2) * ((2 * |a| / |b| + 1) * ‖x - x₀‖) = (|a| + |b| / 2) * ‖x - x₀‖ := by
        field_simp [hbpos.ne']
      have : (|b| / 2) * ‖r x - r x₀‖ ≤ (|b| / 2) * ((2 * |a| / |b| + 1) * ‖x - x₀‖) := by linarith
      exact le_of_mul_le_mul_left this (half_pos hbpos)
    exact hstep3
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set K := 2 * |a| / |b| + 2
  have hK : 0 < K := by positivity
  have hε : 0 < c * |b| / K := by
    have : 0 < |b| := abs_pos.2 hb; positivity
  filter_upwards [hroot, hlip, ho1.bound hε] with x hrx hl hbd
  dsimp only [Function.comp_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul] at hbd
  rw [hrx, hr0, sub_self, zero_sub, norm_neg] at hbd
  have hprod_norm : ‖(x, r x) - (x₀, r x₀)‖ ≤ K * ‖x - x₀‖ := by
    have : (x, r x) - (x₀, r x₀) = (x - x₀, r x - r x₀) := rfl
    rw [this, Prod.norm_def]
    have h1 : ‖x - x₀‖ + ‖r x - r x₀‖ ≤ K * ‖x - x₀‖ := by dsimp only [K]; linarith
    exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))).trans h1
  have hmul : |b| * ‖r x - r x₀ - (x - x₀) * (-a / b)‖ = ‖a * (x - x₀) + b * (r x - r x₀)‖ := by
    simp only [Real.norm_eq_abs, ← abs_mul]
    congr 1
    field_simp [hb]
    ring
  have hbd2 : |b| * ‖r x - r x₀ - (x - x₀) * (-a / b)‖ ≤ |b| * (c * ‖x - x₀‖) := by
    rw [hmul]
    calc ‖a * (x - x₀) + b * (r x - r x₀)‖
        ≤ (c * |b| / K) * ‖(x, r x) - (x₀, r x₀)‖ := hbd
      _ ≤ (c * |b| / K) * (K * ‖x - x₀‖) := mul_le_mul_of_nonneg_left hprod_norm hε.le
      _ = |b| * (c * ‖x - x₀‖) := by field_simp [hK.ne']
  simpa [smul_eq_mul] using le_of_mul_le_mul_left hbd2 (abs_pos.2 hb)

/-- **Quadratic implicit-function tuning via 2nd-order Taylor + 1D IVT:**
If `F : ℝ × ℝ → ℝ` is `C²` at `(x₀, 0)` with `F(x₀, 0) = 0`, `∂₁ F(x₀, 0) = a ≠ 0`,
`∂₂ F(x₀, 0) = b`, then setting `c_* := b / a`, there exist `ξ₀ > 0` and `C' ≥ 0` such that
for every `ξ ∈ (0, ξ₀]` there is `x` with `F(x, ξ) = 0` and `|x - (x₀ - c_* ξ)| ≤ C' ξ²`! -/
theorem ift_quadratic {F : ℝ × ℝ → ℝ} {x₀ a b : ℝ} (ha : a ≠ 0)
    (hF0 : F (x₀, 0) = 0)
    (hC2 : ContDiffAt ℝ 2 F (x₀, 0))
    (hd1 : HasDerivAt (fun x => F (x, 0)) a x₀)
    (hd2 : HasDerivAt (fun y => F (x₀, y)) b 0) :
    ∃ (C' ξ₀ : ℝ), 0 < ξ₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ →
      ∃ x : ℝ, F (x, ξ) = 0 ∧ |x - (x₀ - (b / a) * ξ)| ≤ C' * ξ ^ 2 := by
  set cstar := b / a
  -- Step 1: Extract a ball around `(x₀, 0)` on which `F` is `C²` with bounded 2nd derivative,
  -- and `∂₁ F` stays within `|a|/2` of `a`.
  set p₀ : ℝ × ℝ := (x₀, 0)
  obtain ⟨U, hU_nhds, hC2_on⟩ := hC2.contDiffOn (m := 2) le_rfl (by simp)
  rw [Metric.mem_nhds_iff] at hU_nhds
  obtain ⟨r₁, hr₁, hball₁⟩ := hU_nhds
  have hC2_ball : ContDiffOn ℝ 2 F (Metric.ball p₀ r₁) := hC2_on.mono hball₁
  -- Continuous `fderiv` and `iteratedFDeriv 2` on the closed ball of radius `r₁ / 2`
  set r₂ := r₁ / 2
  have hr₂ : 0 < r₂ := half_pos hr₁
  have hr₂_lt : r₂ < r₁ := half_lt_self hr₁
  have hsub_cl : Metric.closedBall p₀ r₂ ⊆ Metric.ball p₀ r₁ :=
    Metric.closedBall_subset_ball hr₂_lt
  have h2_cont : ContinuousOn (fun p => ‖fderiv ℝ (fderiv ℝ F) p‖) (Metric.closedBall p₀ r₂) := by
    have hfd_C1 : ContDiffOn ℝ 1 (fderiv ℝ F) (Metric.ball p₀ r₁) :=
      hC2_ball.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
    exact ((hfd_C1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).mono hsub_cl).norm
  -- Bound `‖fderiv ℝ (fderiv ℝ F) p‖ ≤ M` on `closedBall p₀ r₂`
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall p₀ r₂).exists_bound_of_continuousOn h2_cont
  set M := max M₀ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Verify `fderiv ℝ F p₀ (1, 0) = a` and `(0, 1) = b`
  have hF_diff0 : DifferentiableAt ℝ F p₀ :=
    hC2.differentiableAt (by norm_num)
  have hfd_10 : fderiv ℝ F p₀ (1, 0) = a := by
    have h1 : HasDerivAt (fun x => F (x, 0)) (fderiv ℝ F p₀ (1, 0)) x₀ := by
      have hpair : HasDerivAt (fun x : ℝ => (x, (0 : ℝ))) (1, 0) x₀ :=
        (hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ 0)
      exact hF_diff0.hasFDerivAt.comp_hasDerivAt x₀ hpair
    exact h1.unique hd1
  have hfd_01 : fderiv ℝ F p₀ (0, 1) = b := by
    have h1 : HasDerivAt (fun y => F (x₀, y)) (fderiv ℝ F p₀ (0, 1)) 0 := by
      have hpair : HasDerivAt (fun y : ℝ => (x₀, y)) (0, 1) 0 :=
        (hasDerivAt_const (0 : ℝ) x₀).prodMk (hasDerivAt_id (0 : ℝ))
      exact hF_diff0.hasFDerivAt.comp_hasDerivAt 0 hpair
    exact h1.unique hd2
  -- Shrink radius to `r₃ ≤ r₂` so `|fderiv ℝ F p (1, 0) - a| ≤ |a| / 2` on `closedBall p₀ r₃`
  have hcont_d1 : ContinuousAt (fun p => fderiv ℝ F p (1, 0)) p₀ := by
    have h1 : ContinuousAt (fderiv ℝ F) p₀ :=
      (hC2_ball.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_num)).continuousAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁))
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.continuousAt.comp h1
  have hnear_a : ∀ᶠ p in 𝓝 p₀, |fderiv ℝ F p (1, 0) - a| < |a| / 2 := by
    have hlt : |fderiv ℝ F p₀ (1, 0) - a| < |a| / 2 := by
      rw [hfd_10, sub_self, abs_zero]; exact half_pos (abs_pos.2 ha)
    exact (hcont_d1.sub continuousAt_const).abs.eventually (gt_mem_nhds hlt)
  rw [Metric.eventually_nhds_iff] at hnear_a
  obtain ⟨r₃', hr₃', hsub_a⟩ := hnear_a
  set r := min r₂ (r₃' / 2)
  have hr : 0 < r := lt_min hr₂ (half_pos hr₃')
  -- Step 2: 2nd-order Taylor bound along `s ↦ F (x₀ - cstar * s, s)`
  set K2 := M * (max |cstar| 1) ^ 2
  have hK2_pos : 0 < K2 := by
    have : 1 ≤ max |cstar| 1 := le_max_right _ _
    positivity
  set C' := 4 * K2 / |a|
  have hC'_pos : 0 < C' := div_pos (by positivity) (abs_pos.2 ha)
  set ξ₀ := min (r / (2 * (|cstar| + 1))) (min 1 (r / (2 * (C' + 1))))
  have hξ₀ : 0 < ξ₀ := lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  refine ⟨C', ξ₀, hξ₀, fun ξ hξ hξle => ?_⟩
  have hξ1 : ξ ≤ 1 := hξle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hξr1 : |cstar| * ξ ≤ r / 2 := by
    have h1 : ξ ≤ r / (2 * (|cstar| + 1)) := hξle.trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|cstar| + 1))).1 h1
    nlinarith [abs_nonneg cstar]
  have hξr2 : ξ ≤ r / 2 := by
    have h1 : ξ ≤ r / (2 * (|cstar| + 1)) := hξle.trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|cstar| + 1))).1 h1
    nlinarith [abs_nonneg cstar]
  have hξr3 : C' * ξ ^ 2 ≤ r / 2 := by
    have h1 : ξ ≤ r / (2 * (C' + 1)) := hξle.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (C' + 1))).1 h1
    have h3 : ξ ^ 2 ≤ ξ := by nlinarith
    nlinarith
  -- Step 2a: Show `|F (x₀ - cstar * ξ, ξ)| ≤ K2 * ξ^2` via two applications of 1D MVT on `γ`
  set γ : ℝ → ℝ := fun s => F (x₀ - cstar * s, s)
  have hγ_mem : ∀ s ∈ Icc 0 ξ, (x₀ - cstar * s, s) ∈ Metric.closedBall p₀ r := by
    intro s hs
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    have h1 : |x₀ - cstar * s - x₀| = |cstar| * s := by
      rw [show x₀ - cstar * s - x₀ = -(cstar * s) by ring, abs_neg, abs_mul, abs_of_nonneg hs.1]
    rw [h1, abs_of_nonneg hs.1]
    exact max_le (le_trans (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _)) (by linarith))
      (le_trans hs.2 (by linarith))
  have hγ_in_ball : ∀ s ∈ Icc 0 ξ, (x₀ - cstar * s, s) ∈ Metric.ball p₀ r₁ := fun s hs =>
    hsub_cl (Metric.closedBall_subset_closedBall (min_le_left _ _) (hγ_mem s hs))
  have hγ0 : γ 0 = 0 := by dsimp only [γ]; rw [mul_zero, sub_zero]; exact hF0
  set γ' : ℝ → ℝ := fun s => fderiv ℝ F (x₀ - cstar * s, s) (-cstar, 1)
  have hγ'_0 : γ' 0 = 0 := by
    dsimp only [γ']
    rw [mul_zero, sub_zero]
    have hvec : (-cstar, (1 : ℝ)) = (-cstar) • ((1 : ℝ), (0 : ℝ)) + (1 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, hfd_10, hfd_01, smul_eq_mul, smul_eq_mul]
    dsimp only [cstar]
    field_simp [ha]
    ring
  have hγ_deriv : ∀ s ∈ Icc 0 ξ, HasDerivAt γ (γ' s) s := by
    intro s hs
    have hdiff_s : DifferentiableAt ℝ F (x₀ - cstar * s, s) :=
      (hC2_ball.contDiffAt (Metric.isOpen_ball.mem_nhds (hγ_in_ball s hs))).differentiableAt (by norm_num)
    have hl_s : HasDerivAt (fun u : ℝ => (x₀ - cstar * u, u)) (-cstar, 1) s := by
      have h1 : HasDerivAt (fun u : ℝ => x₀ - cstar * u) (-cstar) s := by
        have h0 := (hasDerivAt_const s x₀).sub (HasDerivAt.const_mul cstar (hasDerivAt_id s))
        convert h0 using 1
        · ext u; rfl
        · ring
      exact h1.prodMk (hasDerivAt_id s)
    have hF_at : HasFDerivAt F (fderiv ℝ F (x₀ - cstar * s, s)) ((fun u : ℝ => (x₀ - cstar * u, u)) s) :=
      hdiff_s.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (x₀ - cstar * u, u)) s hF_at hl_s
  set γ'' : ℝ → ℝ := fun s => (fderiv ℝ (fderiv ℝ F) (x₀ - cstar * s, s) (-cstar, 1)) (-cstar, 1)
  have hγ'_deriv : ∀ s ∈ Icc 0 ξ, HasDerivAt γ' (γ'' s) s := by
    intro s hs
    have hfd_C1 : ContDiffAt ℝ 1 (fderiv ℝ F) (x₀ - cstar * s, s) :=
      (hC2_ball.contDiffAt (Metric.isOpen_ball.mem_nhds (hγ_in_ball s hs))).fderiv_right (m := 1) (by norm_num)
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ F) (x₀ - cstar * s, s) :=
      hfd_C1.differentiableAt (by norm_num)
    have hl_s : HasDerivAt (fun u : ℝ => (x₀ - cstar * u, u)) (-cstar, 1) s := by
      have h1 : HasDerivAt (fun u : ℝ => x₀ - cstar * u) (-cstar) s := by
        have h0 := (hasDerivAt_const s x₀).sub (HasDerivAt.const_mul cstar (hasDerivAt_id s))
        convert h0 using 1
        · ext u; rfl
        · ring
      exact h1.prodMk (hasDerivAt_id s)
    have hcomp : HasFDerivAt (fun p => fderiv ℝ F p (-cstar, 1))
        ((ContinuousLinearMap.apply ℝ ℝ ((-cstar : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ F) (x₀ - cstar * s, s)))
        ((fun u : ℝ => (x₀ - cstar * u, u)) s) :=
      (ContinuousLinearMap.apply ℝ ℝ ((-cstar : ℝ), (1 : ℝ))).hasFDerivAt.comp _ hfd_diff.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (x₀ - cstar * u, u)) s hcomp hl_s
  have hγ''_le : ∀ s ∈ Icc 0 ξ, |γ'' s| ≤ K2 := by
    intro s hs
    have hM_s : ‖fderiv ℝ (fderiv ℝ F) (x₀ - cstar * s, s)‖ ≤ M := by
      have h1 := hM₀ _ (Metric.closedBall_subset_closedBall (min_le_left _ _) (hγ_mem s hs))
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (fderiv ℝ (fderiv ℝ F) (x₀ - cstar * s, s)))] at h1
      exact h1.trans (le_max_left _ _)
    have hvec_norm : ‖((-cstar : ℝ), (1 : ℝ))‖ = max |cstar| 1 := by
      rw [Prod.norm_def, Real.norm_eq_abs, abs_neg, Real.norm_eq_abs, abs_one]
    change ‖(fderiv ℝ (fderiv ℝ F) (x₀ - cstar * s, s) (-cstar, 1)) (-cstar, 1)‖ ≤ K2
    calc ‖(fderiv ℝ (fderiv ℝ F) (x₀ - cstar * s, s) (-cstar, 1)) (-cstar, 1)‖
        ≤ ‖fderiv ℝ (fderiv ℝ F) (x₀ - cstar * s, s) (-cstar, 1)‖ * ‖((-cstar : ℝ), (1 : ℝ))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ F) (x₀ - cstar * s, s)‖ * ‖((-cstar : ℝ), (1 : ℝ))‖) *
            ‖((-cstar : ℝ), (1 : ℝ))‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖fderiv ℝ (fderiv ℝ F) (x₀ - cstar * s, s)‖ * (max |cstar| 1) ^ 2 := by
          rw [hvec_norm]; ring
      _ ≤ M * (max |cstar| 1) ^ 2 := mul_le_mul_of_nonneg_right hM_s (sq_nonneg _)
  have hγ_tail : |γ ξ| ≤ K2 * ξ ^ 2 := by
    obtain ⟨s₁, hs₁, hslope₁⟩ := exists_hasDerivAt_eq_slope γ γ' hξ
      (fun s hs => (hγ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs => hγ_deriv s ⟨hs.1.le, hs.2.le⟩)
    rw [hγ0, sub_zero, sub_zero] at hslope₁
    obtain ⟨s₂, hs₂, hslope₂⟩ := exists_hasDerivAt_eq_slope γ' γ'' hs₁.1
      (fun s hs => (hγ'_deriv s ⟨hs.1, hs.2.trans hs₁.2.le⟩).continuousAt.continuousWithinAt)
      (fun s hs => hγ'_deriv s ⟨hs.1.le, hs.2.le.trans hs₁.2.le⟩)
    rw [hγ'_0, sub_zero, sub_zero] at hslope₂
    have hγ_eq : γ ξ = γ' s₁ * ξ := ((eq_div_iff hξ.ne').1 hslope₁).symm
    have hγ'_eq : γ' s₁ = γ'' s₂ * s₁ := ((eq_div_iff hs₁.1.ne').1 hslope₂).symm
    have hbd₂ : |γ'' s₂| ≤ K2 := hγ''_le s₂ ⟨hs₂.1.le, hs₂.2.le.trans hs₁.2.le⟩
    rw [hγ_eq, hγ'_eq, abs_mul, abs_mul, abs_of_pos hs₁.1, abs_of_pos hξ]
    calc |γ'' s₂| * s₁ * ξ ≤ K2 * ξ * ξ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hbd₂ hs₁.2.le hs₁.1.le hK2_pos.le) hξ.le
      _ = K2 * ξ ^ 2 := by ring
  -- Step 3: On `[x_lin - C' ξ², x_lin + C' ξ²]`, `∂₁ F` stays within `|a|/2` of `a`, so IVT gives a root!
  set xlin := x₀ - cstar * ξ
  set δx := C' * ξ ^ 2
  have hδx_pos : 0 < δx := by positivity
  have hseg_mem : ∀ x ∈ Icc (xlin - δx) (xlin + δx), (x, ξ) ∈ Metric.closedBall p₀ r := by
    intro x hx
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hξ]
    have h1 : |x - x₀| ≤ |cstar| * ξ + δx := by
      have : x - x₀ = (x - xlin) - cstar * ξ := by dsimp only [xlin]; ring
      rw [this]
      calc |(x - xlin) - cstar * ξ| ≤ |x - xlin| + |cstar * ξ| := abs_sub _ _
        _ ≤ δx + |cstar| * ξ := by
            rw [abs_mul, abs_of_pos hξ]
            have : |x - xlin| ≤ δx := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
            linarith
        _ = |cstar| * ξ + δx := by ring
    exact max_le (by linarith) (by linarith)
  have hd_seg : ∀ x ∈ Icc (xlin - δx) (xlin + δx),
      HasDerivAt (fun t => F (t, ξ)) (fderiv ℝ F (x, ξ) (1, 0)) x ∧
      |fderiv ℝ F (x, ξ) (1, 0) - a| < |a| / 2 := by
    intro x hx
    have hmem_r := hseg_mem x hx
    have hball_x : (x, ξ) ∈ Metric.ball p₀ r₁ :=
      hsub_cl (Metric.closedBall_subset_closedBall (min_le_left _ _) hmem_r)
    have hdiff_x : DifferentiableAt ℝ F (x, ξ) :=
      (hC2_ball.contDiffAt (Metric.isOpen_ball.mem_nhds hball_x)).differentiableAt (by norm_num)
    have hpair : HasDerivAt (fun t : ℝ => (t, ξ)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x ξ)
    have hlt_r3 : dist (x, ξ) p₀ < r₃' := by
      have : dist (x, ξ) p₀ ≤ r := Metric.mem_closedBall.1 hmem_r
      have : r ≤ r₃' / 2 := min_le_right _ _
      linarith
    exact ⟨hdiff_x.hasFDerivAt.comp_hasDerivAt x hpair, hsub_a hlt_r3⟩
  have hcont_seg : ContinuousOn (fun t => F (t, ξ)) (Icc (xlin - δx) (xlin + δx)) :=
    fun x hx => (hd_seg x hx).1.continuousAt.continuousWithinAt
  -- MVT on `[xlin, xlin + δx]` and `[xlin - δx, xlin]`
  have hmvt_hi : ∃ c₁ ∈ Ioo xlin (xlin + δx),
      F (xlin + δx, ξ) - F (xlin, ξ) = fderiv ℝ F (c₁, ξ) (1, 0) * δx := by
    obtain ⟨c₁, hc₁, heq⟩ := exists_hasDerivAt_eq_slope (fun t => F (t, ξ))
      (fun t => fderiv ℝ F (t, ξ) (1, 0)) (by linarith : xlin < xlin + δx)
      (hcont_seg.mono (Icc_subset_Icc (by linarith) le_rfl))
      (fun t ht => (hd_seg t ⟨by linarith [ht.1], ht.2.le⟩).1)
    rw [show xlin + δx - xlin = δx by ring] at heq
    exact ⟨c₁, hc₁, ((eq_div_iff hδx_pos.ne').1 heq).symm⟩
  have hmvt_lo : ∃ c₂ ∈ Ioo (xlin - δx) xlin,
      F (xlin, ξ) - F (xlin - δx, ξ) = fderiv ℝ F (c₂, ξ) (1, 0) * δx := by
    obtain ⟨c₂, hc₂, heq⟩ := exists_hasDerivAt_eq_slope (fun t => F (t, ξ))
      (fun t => fderiv ℝ F (t, ξ) (1, 0)) (by linarith : xlin - δx < xlin)
      (hcont_seg.mono (Icc_subset_Icc le_rfl (by linarith)))
      (fun t ht => (hd_seg t ⟨ht.1.le, by linarith [ht.2]⟩).1)
    rw [show xlin - (xlin - δx) = δx by ring] at heq
    exact ⟨c₂, hc₂, ((eq_div_iff hδx_pos.ne').1 heq).symm⟩
  obtain ⟨c₁, hc₁, hdiff_hi⟩ := hmvt_hi
  obtain ⟨c₂, hc₂, hdiff_lo⟩ := hmvt_lo
  have hda₁ := (hd_seg c₁ ⟨by linarith [hc₁.1], hc₁.2.le⟩).2
  have hda₂ := (hd_seg c₂ ⟨hc₂.1.le, by linarith [hc₂.2]⟩).2
  have hFxlin : |F (xlin, ξ)| ≤ K2 * ξ ^ 2 := hγ_tail
  have hgap : (|a| / 2) * δx = 2 * (K2 * ξ ^ 2) := by
    dsimp only [δx, C']
    field_simp [(abs_pos.2 ha).ne']
    ring
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · -- `a < 0`: `F` decreases across `[xlin - δx, xlin + δx]`
    have hd1_neg : fderiv ℝ F (c₁, ξ) (1, 0) ≤ -(|a| / 2) := by
      have := (abs_lt.1 hda₁).2; rw [abs_of_neg ha_neg] at this ⊢; linarith
    have hd2_neg : fderiv ℝ F (c₂, ξ) (1, 0) ≤ -(|a| / 2) := by
      have := (abs_lt.1 hda₂).2; rw [abs_of_neg ha_neg] at this ⊢; linarith
    have hhi_le : F (xlin + δx, ξ) ≤ 0 := by
      have h1 : F (xlin, ξ) ≤ K2 * ξ ^ 2 := (abs_le.1 hFxlin).2
      nlinarith
    have hlo_ge : 0 ≤ F (xlin - δx, ξ) := by
      have h1 : -(K2 * ξ ^ 2) ≤ F (xlin, ξ) := (abs_le.1 hFxlin).1
      nlinarith
    obtain ⟨x, hx_mem, hFx⟩ := intermediate_value_Icc' (by linarith : xlin - δx ≤ xlin + δx)
      hcont_seg ⟨hhi_le, hlo_ge⟩
    exact ⟨x, hFx, abs_le.2 ⟨by linarith [hx_mem.1], by linarith [hx_mem.2]⟩⟩
  · -- `a > 0`: `F` increases across `[xlin - δx, xlin + δx]`
    have hd1_pos : |a| / 2 ≤ fderiv ℝ F (c₁, ξ) (1, 0) := by
      have := (abs_lt.1 hda₁).1; rw [abs_of_pos ha_pos] at this ⊢; linarith
    have hd2_pos : |a| / 2 ≤ fderiv ℝ F (c₂, ξ) (1, 0) := by
      have := (abs_lt.1 hda₂).1; rw [abs_of_pos ha_pos] at this ⊢; linarith
    have hhi_ge : 0 ≤ F (xlin + δx, ξ) := by
      have h1 : -(K2 * ξ ^ 2) ≤ F (xlin, ξ) := (abs_le.1 hFxlin).1
      nlinarith
    have hlo_le : F (xlin - δx, ξ) ≤ 0 := by
      have h1 : F (xlin, ξ) ≤ K2 * ξ ^ 2 := (abs_le.1 hFxlin).2
      nlinarith
    obtain ⟨x, hx_mem, hFx⟩ := intermediate_value_Icc (by linarith : xlin - δx ≤ xlin + δx)
      hcont_seg ⟨hlo_le, hhi_ge⟩
    exact ⟨x, hFx, abs_le.2 ⟨by linarith [hx_mem.1], by linarith [hx_mem.2]⟩⟩

end Calculus1D

end SchurSpectral
end SQG
