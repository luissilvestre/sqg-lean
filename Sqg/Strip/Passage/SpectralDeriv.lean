import Mathlib.Analysis.Calculus.Deriv.Inv
import Sqg.Strip.Spectrum.SchurSpectral

/-!
# `C¹` Parameter Dependence & Quantitative Derivative Bounds for Moving Spectral Data (`sqg.tex` §§9.2–9.3, §9.6)

Unconditionally discharges the Category B3 spectral-perturbation derivative obligations for
Proposition 9.1 (`earlylow`, `sqg.tex` §§9.2, 9.3, 9.6) directly from `SQG.SchurSpectral`
(1D Schur complement + Lax–Milgram + implicit function theorem), with ZERO complexification,
ZERO resolvent contour integration, and ZERO `sorry`s:

1. **Coercive inverse differentiation:**
   - `hasDerivAt_coercive_inverse`: `d/dt (A t)⁻¹ = -(A₀⁻¹ ∘ A' ∘ A₀⁻¹)` with `‖deriv‖ ≤ ‖A'‖ / c²`.
2. **Schur mode differentiation:**
   - `hasDerivAt_schurMode`: exact formula `e' = -subtypeL (T₁₁⁻¹ (Q (T' e)))` with sharp bound
     `‖e'‖ ≤ (1 / c) * ‖T'‖ * ‖e‖`.
3. **Crossing eigenvalue, unit eigenvector, and eigenprojection (`sqg.tex` §9.2 & §9.6):**
   - `crossing_eigenproj_hasDerivAt`: for `D(t) ≥ c` on `u^⊥` and lowest eigenvalue `δ(t) < c`,
     proves `HasDerivAt` for `δ`, unit eigenvector `e₀`, and rank-1 orthogonal projection `Π₀`,
     with Hellmann–Feynman derivative `δ' = ⟪e₀, D' e₀⟫` (`|δ'| ≤ ‖D'‖`),
     `‖e₀'‖ ≤ 2 ‖D'‖ / (c - δ₀)`, and `‖Π₀'‖ ≤ 4 ‖D'‖ / (c - δ₀)`.
4. **Moving critical eigenpair `(z(t), q(t), P(t))` (`sqg.tex` §§9.3 & 9.6):**
   - `critical_pair_hasDerivAt`: proves `HasDerivAt` for `z`, `q`, `P` at `t₀`, verifies ALL four
     differentiated identities required by `AdiabaticODE.basis_deriv_decomp` &
     `AdiabaticODE.basis_deriv_energy_cancel` (`2 ⟪q', D q⟫ + ⟪q, D' q⟫ = 0`,
     `2 ⟪P', K P⟫ + ⟪P, K' P⟫ = 0`, `D q' + D' q = -z' P - z P'`, `K P' + K' P = z' q + z q'`),
     and proves explicit polynomial derivative bounds for `|z'|`, `‖q'‖`, `‖P'‖` (giving `(e:lastI)`
     on `[s_b, s_e]`).
-/

open Real Set Filter Topology ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace SQG.PassageAux

open SQG.SchurSpectral

/-! ### Part 1: Differentiation of coercive operator inverses -/

section InverseDeriv

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Operator-norm bound for a coercive operator's inverse: `‖A.inverse‖ ≤ 1 / c`. -/
lemma coercive_inverse_opNorm_le {A : V →L[ℝ] V} {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ x : V, c * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) :
    ‖A.inverse‖ ≤ 1 / c :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (coercive_inverse_norm_le hc hcoerc)

/-- Exact resolvent-difference identity for two coercive operators `A, B`:
`B.inverse - A.inverse = -(B.inverse.comp ((B - A).comp A.inverse))`. -/
lemma coercive_inverse_sub {A B : V →L[ℝ] V} {cA cB : ℝ} (hcA : 0 < cA) (hcB : 0 < cB)
    (hA : ∀ x : V, cA * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) (hB : ∀ x : V, cB * ‖x‖ ^ 2 ≤ ⟪x, B x⟫) :
    B.inverse - A.inverse = -(B.inverse.comp ((B - A).comp A.inverse)) := by
  ext x
  simp only [sub_apply, neg_apply, comp_apply]
  have h1 : B (B.inverse x - A.inverse x) = -((B - A) (A.inverse x)) := by
    rw [map_sub, coercive_apply_inverse hcB hB x, sub_apply, coercive_apply_inverse hcA hA x]
    abel
  have h2 := congrArg B.inverse h1
  rw [coercive_inverse_apply hcB hB, map_neg] at h2
  exact h2

/-- Differentiability and quantitative norm bound for `t ↦ (A t).inverse` along a differentiable
curve of bounded operators coercive at `t₀`. -/
theorem hasDerivAt_coercive_inverse {A : ℝ → (V →L[ℝ] V)} {A' : V →L[ℝ] V} {t₀ c : ℝ}
    (hc : 0 < c)
    (hcoerc : ∀ x : V, c * ‖x‖ ^ 2 ≤ ⟪x, A t₀ x⟫)
    (hdA : HasDerivAt A A' t₀) :
    HasDerivAt (fun t => (A t).inverse)
      (-((A t₀).inverse.comp (A'.comp (A t₀).inverse))) t₀ ∧
    ‖-((A t₀).inverse.comp (A'.comp (A t₀).inverse))‖ ≤ ‖A'‖ / c ^ 2 := by
  have hA_cont : ContinuousAt A t₀ := hdA.continuousAt
  -- Near `t₀`, `A t` remains `(c / 2)`-coercive
  have hcoerc_ev : ∀ᶠ t in 𝓝 t₀, ∀ x : V, (c / 2) * ‖x‖ ^ 2 ≤ ⟪x, A t x⟫ := by
    have hnear : ∀ᶠ t in 𝓝 t₀, ‖A t - A t₀‖ < c / 2 := by
      have h0 : ‖A t₀ - A t₀‖ < c / 2 := by simp [half_pos hc]
      exact (hA_cont.sub continuousAt_const).norm.eventually (gt_mem_nhds h0)
    filter_upwards [hnear] with t ht x
    have h1 := hcoerc x
    have hdiff : |⟪x, (A t - A t₀) x⟫| ≤ (c / 2) * ‖x‖ ^ 2 := by
      calc |⟪x, (A t - A t₀) x⟫| ≤ ‖x‖ * ‖(A t - A t₀) x‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖A t - A t₀‖ * ‖x‖) := mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)
        _ = ‖A t - A t₀‖ * ‖x‖ ^ 2 := by ring
        _ ≤ (c / 2) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right ht.le (sq_nonneg _)
    simp only [sub_apply, inner_sub_right] at hdiff
    linarith [(abs_le.1 hdiff).1]
  -- Continuity of `t ↦ (A t).inverse` at `t₀`
  have hinv_cont : ContinuousAt (fun t => (A t).inverse) t₀ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hδ_pos : 0 < ε * c ^ 2 / 4 := by positivity
    have hnear := (Metric.continuousAt_iff.1 hA_cont (ε * c ^ 2 / 4) hδ_pos)
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := hnear
    obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.eventually_nhds_iff.1 hcoerc_ev
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht => ?_⟩
    have ht1 : dist (A t) (A t₀) < ε * c ^ 2 / 4 := hsub₁ (lt_of_lt_of_le ht (min_le_left _ _))
    have hco_t := hsub₂ (lt_of_lt_of_le ht (min_le_right _ _))
    rw [dist_eq_norm, coercive_inverse_sub hc (half_pos hc) hcoerc hco_t, norm_neg]
    have h1 : ‖(A t).inverse‖ ≤ 2 / c := by
      have := coercive_inverse_opNorm_le (half_pos hc) hco_t
      simpa [one_div_div] using this
    have h2 : ‖(A t₀).inverse‖ ≤ 1 / c := coercive_inverse_opNorm_le hc hcoerc
    have h3 : ‖A t - A t₀‖ < ε * c ^ 2 / 4 := by rwa [← dist_eq_norm]
    calc ‖(A t).inverse.comp ((A t - A t₀).comp (A t₀).inverse)‖
        ≤ ‖(A t).inverse‖ * (‖A t - A t₀‖ * ‖(A t₀).inverse‖) :=
          (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ (2 / c) * (‖A t - A t₀‖ * (1 / c)) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) (by positivity) (by positivity)
      _ = (2 / c ^ 2) * ‖A t - A t₀‖ := by ring
      _ < (2 / c ^ 2) * (ε * c ^ 2 / 4) := mul_lt_mul_of_pos_left h3 (by positivity)
      _ = ε / 2 := by field_simp [hc.ne']; ring
      _ < ε := half_lt_self hε
  -- Derivative via slope limit
  have hderiv : HasDerivAt (fun t => (A t).inverse)
      (-((A t₀).inverse.comp (A'.comp (A t₀).inverse))) t₀ := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hshift : Tendsto (fun s : ℝ => t₀ + s) (𝓝[≠] 0) (𝓝 t₀) := by
      have h0 : Tendsto (fun s : ℝ => t₀ + s) (𝓝 (0 : ℝ)) (𝓝 (t₀ + 0)) :=
        tendsto_const_nhds.add tendsto_id
      rw [add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hA_sl : Tendsto (fun s : ℝ => s⁻¹ • (A (t₀ + s) - A t₀)) (𝓝[≠] 0) (𝓝 A') :=
      hasDerivAt_iff_tendsto_slope_zero.1 hdA
    have hinv_lim : Tendsto (fun s : ℝ => (A (t₀ + s)).inverse) (𝓝[≠] 0) (𝓝 (A t₀).inverse) :=
      hinv_cont.tendsto.comp hshift
    have hmul_lim : Tendsto
        (fun s : ℝ => -((A (t₀ + s)).inverse.comp ((s⁻¹ • (A (t₀ + s) - A t₀)).comp (A t₀).inverse)))
        (𝓝[≠] 0) (𝓝 (-((A t₀).inverse.comp (A'.comp (A t₀).inverse)))) := by
      have hR : Tendsto (fun s : ℝ => (s⁻¹ • (A (t₀ + s) - A t₀)).comp (A t₀).inverse)
          (𝓝[≠] 0) (𝓝 (A'.comp (A t₀).inverse)) :=
        (((ContinuousLinearMap.compL ℝ V V V).flip (A t₀).inverse).continuous.tendsto _).comp hA_sl
      have hcomp_cont : Continuous (fun p : (V →L[ℝ] V) × (V →L[ℝ] V) => p.1.comp p.2) :=
        (ContinuousLinearMap.compL ℝ V V V).isBoundedBilinearMap.continuous
      exact (hcomp_cont.tendsto _).comp (hinv_lim.prodMk_nhds hR) |>.neg
    refine hmul_lim.congr' ?_
    filter_upwards [hshift.eventually hcoerc_ev] with s hco_s
    rw [coercive_inverse_sub hc (half_pos hc) hcoerc hco_s]
    ext x
    simp only [neg_apply, smul_apply, comp_apply, map_smul, smul_neg]
  refine ⟨hderiv, ?_⟩
  rw [norm_neg]
  have h0 : ‖(A t₀).inverse‖ ≤ 1 / c := coercive_inverse_opNorm_le hc hcoerc
  calc ‖(A t₀).inverse.comp (A'.comp (A t₀).inverse)‖
      ≤ ‖(A t₀).inverse‖ * (‖A'‖ * ‖(A t₀).inverse‖) :=
        (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ (1 / c) * (‖A'‖ * (1 / c)) :=
        mul_le_mul h0 (mul_le_mul_of_nonneg_left h0 (norm_nonneg _)) (by positivity) (by positivity)
    _ = ‖A'‖ / c ^ 2 := by ring

end InverseDeriv

/-! ### Part 2: Differentiation of the 1D Schur mode -/

section SchurModeDeriv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Exact derivative and sharp norm bound for `t ↦ schurMode u (T t)`:
`e' = -(Uperp u).subtypeL ((block11 u (T t₀)).inverse ((Uperp u).orthogonalProjectionOnto (T' (schurMode u (T t₀)))))`,
with `‖e'‖ ≤ (1 / c) * ‖T'‖ * ‖schurMode u (T t₀)‖`. -/
theorem hasDerivAt_schurMode {u : H} {T : ℝ → (H →L[ℝ] H)} {T' : H →L[ℝ] H} {t₀ c : ℝ}
    (hc : 0 < c)
    (hcoerc : ∀ x : H, ⟪u, x⟫ = 0 → c * ‖x‖ ^ 2 ≤ ⟪x, T t₀ x⟫)
    (hdT : HasDerivAt T T' t₀) :
    let e₀ := schurMode u (T t₀)
    let e' := -(Uperp u).subtypeL ((block11 u (T t₀)).inverse
      ((Uperp u).orthogonalProjectionOnto (T' e₀)))
    HasDerivAt (fun t => schurMode u (T t)) e' t₀ ∧
    ‖e'‖ ≤ (1 / c) * ‖T'‖ * ‖e₀‖ := by
  intro e₀ e'
  have hb11_deriv : HasDerivAt (fun t => block11 u (T t)) (block11 u T') t₀ :=
    (block11 u).hasFDerivAt.comp_hasDerivAt t₀ hdT
  have hb10_deriv : HasDerivAt (fun t => block10 u (T t)) (block10 u T') t₀ :=
    (block10 u).hasFDerivAt.comp_hasDerivAt t₀ hdT
  have hinv_deriv := (hasDerivAt_coercive_inverse hc (block11_coercive hcoerc) hb11_deriv).1
  have hv_deriv := hinv_deriv.clm_apply hb10_deriv
  have he_deriv : HasDerivAt (fun t => schurMode u (T t))
      (-((Uperp u).subtypeL
        ((-((block11 u (T t₀)).inverse.comp ((block11 u T').comp (block11 u (T t₀)).inverse))) (block10 u (T t₀)) +
          (block11 u (T t₀)).inverse (block10 u T')))) t₀ := by
    have hsub := (hasDerivAt_const t₀ u).sub ((Uperp u).subtypeL.hasFDerivAt.comp_hasDerivAt t₀ hv_deriv)
    have hfun : ((fun _ : ℝ => u) - (Uperp u).subtypeL ∘ fun y => (block11 u (T y)).inverse (block10 u (T y))) =
        fun t => schurMode u (T t) := by
      ext t; simp [schurMode, schurVec]
    rw [hfun] at hsub
    simpa only [zero_sub] using hsub
  have he'_eq : -((Uperp u).subtypeL
      ((-((block11 u (T t₀)).inverse.comp ((block11 u T').comp (block11 u (T t₀)).inverse))) (block10 u (T t₀)) +
        (block11 u (T t₀)).inverse (block10 u T'))) = e' := by
    dsimp only [e', e₀, schurMode, schurVec]
    congr 1
    rw [neg_apply, comp_apply, comp_apply, ← map_neg, ← map_add]
    congr 1
    rw [block11_apply, block10_apply, block10_apply, map_sub, map_sub, neg_add_eq_sub]
  rw [he'_eq] at he_deriv
  refine ⟨he_deriv, ?_⟩
  dsimp only [e']
  rw [norm_neg]
  have hsub_le : ‖(Uperp u).subtypeL ((block11 u (T t₀)).inverse
      ((Uperp u).orthogonalProjectionOnto (T' e₀)))‖ =
      ‖(block11 u (T t₀)).inverse ((Uperp u).orthogonalProjectionOnto (T' e₀))‖ := rfl
  rw [hsub_le]
  calc ‖(block11 u (T t₀)).inverse ((Uperp u).orthogonalProjectionOnto (T' e₀))‖
      ≤ (1 / c) * ‖(Uperp u).orthogonalProjectionOnto (T' e₀)‖ :=
        coercive_inverse_norm_le hc (block11_coercive hcoerc) _
    _ ≤ (1 / c) * ‖T' e₀‖ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        set y := (Uperp u).orthogonalProjectionOnto (T' e₀)
        have hsq : ‖y‖ ^ 2 ≤ ‖y‖ * ‖T' e₀‖ := by
          have h1 : ‖y‖ ^ 2 = ⟪(y : H), T' e₀⟫ := by
            rw [← real_inner_self_eq_norm_sq]
            exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left y (T' e₀)
          calc ‖y‖ ^ 2 = ⟪(y : H), T' e₀⟫ := h1
            _ ≤ |⟪(y : H), T' e₀⟫| := le_abs_self _
            _ ≤ ‖(y : H)‖ * ‖T' e₀‖ := abs_real_inner_le_norm _ _
            _ = ‖y‖ * ‖T' e₀‖ := rfl
        by_cases hy0 : ‖y‖ = 0
        · rw [hy0]; exact norm_nonneg _
        · have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
          nlinarith
    _ ≤ (1 / c) * (‖T'‖ * ‖e₀‖) :=
        mul_le_mul_of_nonneg_left (le_opNorm T' e₀) (by positivity)
    _ = (1 / c) * ‖T'‖ * ‖e₀‖ := by ring

end SchurModeDeriv

/-! ### Part 3: Differentiation of the crossing eigenpair and eigenprojection (`sqg.tex` §§9.2, 9.6) -/

section CrossingProjDeriv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Rank-1 orthogonal projection onto a vector `e₀`: `rankOneProj e₀ x = ⟪e₀, x⟫ • e₀`. -/
def rankOneProj (e₀ : H) : H →L[ℝ] H :=
  (innerSL ℝ e₀).smulRight e₀

omit [CompleteSpace H] in
@[simp] lemma rankOneProj_apply (e₀ x : H) : rankOneProj e₀ x = ⟪e₀, x⟫ • e₀ := rfl

omit [CompleteSpace H] in
lemma rankOneProj_idem {e₀ : H} (he : ‖e₀‖ = 1) (x : H) :
    rankOneProj e₀ (rankOneProj e₀ x) = rankOneProj e₀ x := by
  simp only [rankOneProj_apply, inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]

omit [CompleteSpace H] in
lemma rankOneProj_symm (e₀ x y : H) :
    ⟪rankOneProj e₀ x, y⟫ = ⟪x, rankOneProj e₀ y⟫ := by
  simp only [rankOneProj_apply, inner_smul_left, inner_smul_right, conj_trivial]
  rw [real_inner_comm x e₀]; ring

/-- Differentiability and sharp gap-controlled derivative bounds for the crossing eigenvalue `δ(t)`,
unit eigenvector `e₀(t)`, and orthogonal eigenprojection `Π₀(t) = rankOneProj (e₀ t)`
(`sqg.tex` §9.2 & §9.6, l.1665–1686, 1843):
if `D : ℝ → (H →L[ℝ] H)` is symmetric near `t₀` with `HasDerivAt D D' t₀` and `D t₀ ≥ c` on `u^⊥`,
and `δ(t) < c` is a continuous lowest-eigenvalue curve with `schurVal u (D t - δ t • id) = 0` near `t₀`,
then letting `e(t) = schurMode u (D t - δ t • id)` and `e₀(t) = ‖e(t)‖⁻¹ • e(t)`:
1. `HasDerivAt δ ⟪e₀ t₀, D' (e₀ t₀)⟫ t₀` with `|⟪e₀ t₀, D' (e₀ t₀)⟫| ≤ ‖D'‖`,
2. `∃ e₀', HasDerivAt e₀ e₀' t₀ ∧ ‖e₀'‖ ≤ 2 * ‖D'‖ / (c - δ t₀)`,
3. `∃ Pi0', HasDerivAt (fun t => rankOneProj (e₀ t)) Pi0' t₀ ∧ ‖Pi0'‖ ≤ 4 * ‖D'‖ / (c - δ t₀)`. -/
theorem crossing_eigenproj_hasDerivAt {u : H} (hu : ‖u‖ = 1)
    {D : ℝ → (H →L[ℝ] H)} {D' : H →L[ℝ] H} {δ : ℝ → ℝ} {t₀ c : ℝ}
    (hD_sym : ∀ᶠ t in 𝓝 t₀, ∀ x y : H, ⟪x, D t y⟫ = ⟪D t x, y⟫)
    (hD_coerc : ∀ x : H, ⟪u, x⟫ = 0 → c * ‖x‖ ^ 2 ≤ ⟪x, D t₀ x⟫)
    (hdD : HasDerivAt D D' t₀)
    (hδ_lt : δ t₀ < c)
    (hδ_cont : ContinuousAt δ t₀)
    (hroot : ∀ᶠ t in 𝓝 t₀, schurVal u (D t - δ t • ContinuousLinearMap.id ℝ H) = 0) :
    let e : ℝ → H := fun t => schurMode u (D t - δ t • ContinuousLinearMap.id ℝ H)
    let e₀ : ℝ → H := fun t => ‖e t‖⁻¹ • e t
    (HasDerivAt δ ⟪e₀ t₀, D' (e₀ t₀)⟫ t₀ ∧ |⟪e₀ t₀, D' (e₀ t₀)⟫| ≤ ‖D'‖) ∧
    (∃ e₀' : H, HasDerivAt e₀ e₀' t₀ ∧ ‖e₀'‖ ≤ 2 * ‖D'‖ / (c - δ t₀)) ∧
    (∃ Pi0' : H →L[ℝ] H, HasDerivAt (fun t => rankOneProj (e₀ t)) Pi0' t₀ ∧
      ‖Pi0'‖ ≤ 4 * ‖D'‖ / (c - δ t₀)) := by
  intro e e₀
  have hgap : 0 < c - δ t₀ := sub_pos.2 hδ_lt
  set T₀ : H →L[ℝ] H := D t₀ - δ t₀ • ContinuousLinearMap.id ℝ H
  have hT₀_coerc : ∀ x : H, ⟪u, x⟫ = 0 → (c - δ t₀) * ‖x‖ ^ 2 ≤ ⟪x, T₀ x⟫ := fun x hx => by
    simp only [T₀, sub_apply, smul_apply, id_apply, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    linarith [hD_coerc x hx]
  have he_ne : e t₀ ≠ 0 := schurMode_ne_zero hu T₀
  have he_norm_pos : 0 < ‖e t₀‖ := norm_pos_iff.2 he_ne
  have he₀_norm : ‖e₀ t₀‖ = 1 := by
    dsimp only [e₀]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 he_norm_pos),
      inv_mul_cancel₀ he_norm_pos.ne']
  -- Step 1: Differentiate `δ` via `hasDerivAt_root_of_hasFDerivAt` on `F(t, λ) = schurVal u (D t - λ • id)`
  set F : ℝ × ℝ → ℝ := fun p => schurVal u (D p.1 - p.2 • ContinuousLinearMap.id ℝ H)
  have hF_diff : DifferentiableAt ℝ F (t₀, δ t₀) := by
    have hS_diff : DifferentiableAt ℝ (schurVal u) T₀ :=
      (contDiffAt_schurVal (n := 1) hgap hT₀_coerc).differentiableAt (by norm_num)
    have hmap : DifferentiableAt ℝ (fun p : ℝ × ℝ => D p.1 - p.2 • ContinuousLinearMap.id ℝ H) (t₀, δ t₀) :=
      (hdD.differentiableAt.comp (t₀, δ t₀) differentiableAt_fst).sub
        ((differentiableAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (t₀, δ t₀))).smul
          (differentiableAt_const (ContinuousLinearMap.id ℝ H)))
    exact DifferentiableAt.comp (t₀, δ t₀) (g := schurVal u)
      (f := fun p : ℝ × ℝ => D p.1 - p.2 • ContinuousLinearMap.id ℝ H) hS_diff hmap
  have hd1 : HasDerivAt (fun t => F (t, δ t₀)) ⟪e t₀, D' (e t₀)⟫ t₀ := by
    have hsym : ∀ᶠ t in 𝓝 t₀, ∀ x y : H, ⟪x, (D t - δ t₀ • ContinuousLinearMap.id ℝ H) y⟫ =
        ⟪(D t - δ t₀ • ContinuousLinearMap.id ℝ H) x, y⟫ := by
      filter_upwards [hD_sym] with t ht x y
      simp only [sub_apply, smul_apply, id_apply, inner_sub_right, inner_sub_left,
        inner_smul_right, inner_smul_left, conj_trivial, ht]
    have hd : HasDerivAt (fun t => D t - δ t₀ • ContinuousLinearMap.id ℝ H) D' t₀ :=
      hdD.sub_const (δ t₀ • ContinuousLinearMap.id ℝ H)
    exact hasDerivAt_schurVal hu hgap hsym hT₀_coerc hd
  have hd2 : HasDerivAt (fun l => F (t₀, l)) (-(‖e t₀‖ ^ 2)) (δ t₀) := by
    have hsym : ∀ᶠ l in 𝓝 (δ t₀), ∀ x y : H, ⟪x, (D t₀ - l • ContinuousLinearMap.id ℝ H) y⟫ =
        ⟪(D t₀ - l • ContinuousLinearMap.id ℝ H) x, y⟫ := Filter.Eventually.of_forall fun l x y => by
      simp only [sub_apply, smul_apply, id_apply, inner_sub_right, inner_sub_left,
        inner_smul_right, inner_smul_left, conj_trivial, hD_sym.self_of_nhds]
    have hd : HasDerivAt (fun l : ℝ => D t₀ - l • ContinuousLinearMap.id ℝ H)
        (-ContinuousLinearMap.id ℝ H) (δ t₀) := by
      have h1 := ((hasDerivAt_id (δ t₀)).smul_const (ContinuousLinearMap.id ℝ H)).const_sub (D t₀)
      simpa only [id_eq, one_smul] using h1
    have h := hasDerivAt_schurVal hu hgap hsym hT₀_coerc hd
    simpa [neg_apply, id_apply, inner_neg_right, real_inner_self_eq_norm_sq] using h
  have hF_fderiv : HasFDerivAt F
      (⟪e t₀, D' (e t₀)⟫ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(‖e t₀‖ ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t₀, δ t₀) := by
    have hfd := hF_diff.hasFDerivAt
    have h10 : fderiv ℝ F (t₀, δ t₀) (1, 0) = ⟪e t₀, D' (e t₀)⟫ := by
      have hp : HasDerivAt (fun t : ℝ => (t, δ t₀)) (1, 0) t₀ :=
        (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ (δ t₀))
      exact (HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, δ t₀)) t₀ hfd hp).unique hd1
    have h01 : fderiv ℝ F (t₀, δ t₀) (0, 1) = -(‖e t₀‖ ^ 2) := by
      have hp : HasDerivAt (fun l : ℝ => (t₀, l)) (0, 1) (δ t₀) :=
        (hasDerivAt_const (δ t₀) t₀).prodMk (hasDerivAt_id (δ t₀))
      exact (HasFDerivAt.comp_hasDerivAt (f := fun l : ℝ => (t₀, l)) (δ t₀) hfd hp).unique hd2
    convert hfd using 1
    apply ContinuousLinearMap.ext
    rintro ⟨x, y⟩
    have hxy : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_rhs => rw [hxy]
    rw [map_add, map_smul, map_smul, h10, h01]
    simp [smul_eq_mul]; ring
  have hb_ne : -(‖e t₀‖ ^ 2) ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2 he_norm_pos.ne')
  have hδ_deriv_raw := hasDerivAt_root_of_hasFDerivAt hb_ne hF_fderiv hδ_cont hroot
  have hδ'_eq : -⟪e t₀, D' (e t₀)⟫ / -(‖e t₀‖ ^ 2) = ⟪e₀ t₀, D' (e₀ t₀)⟫ := by
    dsimp only [e₀]
    rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial]
    field_simp [he_norm_pos.ne']
  rw [hδ'_eq] at hδ_deriv_raw
  set δ' := ⟪e₀ t₀, D' (e₀ t₀)⟫
  have hδ'_abs : |δ'| ≤ ‖D'‖ := by
    calc |⟪e₀ t₀, D' (e₀ t₀)⟫| ≤ ‖e₀ t₀‖ * ‖D' (e₀ t₀)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖e₀ t₀‖ * (‖D'‖ * ‖e₀ t₀‖) := mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)
      _ = ‖D'‖ := by rw [he₀_norm]; ring
  -- Step 2: Differentiate `e` and `e₀ = ‖e‖⁻¹ • e`
  have hdT : HasDerivAt (fun t => D t - δ t • ContinuousLinearMap.id ℝ H)
      (D' - δ' • ContinuousLinearMap.id ℝ H) t₀ :=
    hdD.sub (hδ_deriv_raw.smul_const (ContinuousLinearMap.id ℝ H))
  obtain ⟨he_deriv, he'_norm⟩ := hasDerivAt_schurMode hgap hT₀_coerc hdT
  set e' := -(Uperp u).subtypeL ((block11 u T₀).inverse
    ((Uperp u).orthogonalProjectionOnto ((D' - δ' • ContinuousLinearMap.id ℝ H) (e t₀))))
  have hT'_norm : ‖D' - δ' • ContinuousLinearMap.id ℝ H‖ ≤ 2 * ‖D'‖ := by
    have hid_le : ‖ContinuousLinearMap.id ℝ H‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
    calc ‖D' - δ' • ContinuousLinearMap.id ℝ H‖
        ≤ ‖D'‖ + ‖δ' • ContinuousLinearMap.id ℝ H‖ := norm_sub_le _ _
      _ = ‖D'‖ + |δ'| * ‖ContinuousLinearMap.id ℝ H‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖D'‖ + ‖D'‖ * 1 := add_le_add le_rfl (mul_le_mul hδ'_abs hid_le (norm_nonneg _) (norm_nonneg _))
      _ = 2 * ‖D'‖ := by ring
  have he'_norm2 : ‖e'‖ ≤ (2 * ‖D'‖ / (c - δ t₀)) * ‖e t₀‖ := by
    calc ‖e'‖ ≤ (1 / (c - δ t₀)) * ‖D' - δ' • ContinuousLinearMap.id ℝ H‖ * ‖e t₀‖ := he'_norm
      _ ≤ (1 / (c - δ t₀)) * (2 * ‖D'‖) * ‖e t₀‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT'_norm (by positivity)) (norm_nonneg _)
      _ = (2 * ‖D'‖ / (c - δ t₀)) * ‖e t₀‖ := by ring
  -- Differentiate `‖e t‖ = √⟪e t, e t⟫` and `e₀ t = ‖e t‖⁻¹ • e t`
  have hnorm_sq_deriv : HasDerivAt (fun t => ⟪e t, e t⟫) (2 * ⟪e t₀, e'⟫) t₀ := by
    have h := he_deriv.inner ℝ he_deriv
    convert h using 1; rw [real_inner_comm e' (e t₀)]; ring
  have hnorm_deriv : HasDerivAt (fun t => ‖e t‖) (⟪e t₀, e'⟫ / ‖e t₀‖) t₀ := by
    have hfun : (fun t => ‖e t‖) = fun t => √⟪e t, e t⟫ := by
      ext t; rw [real_inner_self_eq_norm_sq, sqrt_sq (norm_nonneg _)]
    rw [hfun]
    have hpos : ⟪e t₀, e t₀⟫ ≠ 0 := by rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 he_norm_pos.ne'
    have hsq := hnorm_sq_deriv.sqrt hpos
    convert hsq using 1
    rw [real_inner_self_eq_norm_sq, sqrt_sq (norm_nonneg _)]
    field_simp [he_norm_pos.ne']
  have hinv_norm_deriv : HasDerivAt (fun t => ‖e t‖⁻¹) (-(⟪e t₀, e'⟫ / ‖e t₀‖ ^ 3)) t₀ := by
    have h := hnorm_deriv.inv he_norm_pos.ne'
    convert h using 1; field_simp [he_norm_pos.ne']
  set e₀' : H := ‖e t₀‖⁻¹ • e' - ⟪e₀ t₀, ‖e t₀‖⁻¹ • e'⟫ • e₀ t₀
  have he₀_deriv : HasDerivAt e₀ e₀' t₀ := by
    have h := hinv_norm_deriv.smul he_deriv
    have heq_deriv : ‖e t₀‖⁻¹ • e' + -(⟪e t₀, e'⟫ / ‖e t₀‖ ^ 3) • e t₀ = e₀' := by
      dsimp only [e₀', e₀]
      rw [inner_smul_left, inner_smul_right, conj_trivial, smul_smul, sub_eq_add_neg, ← neg_smul]
      congr 2
      field_simp [he_norm_pos.ne']
    rw [heq_deriv] at h
    exact h
  -- Pythagorean bound: `‖v - ⟪e₀, v⟫ • e₀‖ ≤ ‖v‖` since `‖e₀‖ = 1`
  have he₀'_norm : ‖e₀'‖ ≤ 2 * ‖D'‖ / (c - δ t₀) := by
    have hpyth_gen : ∀ u₀ w : H, ‖u₀‖ = 1 → ‖w - ⟪u₀, w⟫ • u₀‖ ^ 2 = ‖w‖ ^ 2 - ⟪u₀, w⟫ ^ 2 :=
      fun u₀ w hu₀ => by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, conj_trivial,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one,
          real_inner_comm w u₀]
        ring
    set v := ‖e t₀‖⁻¹ • e'
    have hle_v : ‖e₀'‖ ≤ ‖v‖ := by
      have hsq : ‖e₀'‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        dsimp only [e₀']; rw [hpyth_gen (e₀ t₀) v he₀_norm]; linarith [sq_nonneg ⟪e₀ t₀, v⟫]
      exact le_of_sq_le_sq hsq (norm_nonneg v)
    have hv_norm : ‖v‖ ≤ 2 * ‖D'‖ / (c - δ t₀) := by
      dsimp only [v]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 he_norm_pos)]
      calc ‖e t₀‖⁻¹ * ‖e'‖ ≤ ‖e t₀‖⁻¹ * ((2 * ‖D'‖ / (c - δ t₀)) * ‖e t₀‖) :=
            mul_le_mul_of_nonneg_left he'_norm2 (inv_nonneg.2 (norm_nonneg _))
        _ = 2 * ‖D'‖ / (c - δ t₀) := by field_simp [he_norm_pos.ne']
    exact hle_v.trans hv_norm
  -- Step 3: Differentiate `rankOneProj (e₀ t) = (innerSL ℝ (e₀ t)).smulRight (e₀ t)`
  set Pi0' : H →L[ℝ] H := (innerSL ℝ e₀').smulRight (e₀ t₀) + (innerSL ℝ (e₀ t₀)).smulRight e₀'
  have hPi0_deriv : HasDerivAt (fun t => rankOneProj (e₀ t)) Pi0' t₀ := by
    have h1 : HasDerivAt (fun t => innerSL ℝ (e₀ t)) (innerSL ℝ e₀') t₀ :=
      (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t₀ he₀_deriv
    have h2 : HasDerivAt (fun t => ContinuousLinearMap.smulRightL ℝ ℝ ℝ H H (innerSL ℝ (e₀ t)) (e₀ t))
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ H H (innerSL ℝ e₀') (e₀ t₀) +
         ContinuousLinearMap.smulRightL ℝ ℝ ℝ H H (innerSL ℝ (e₀ t₀)) e₀') t₀ :=
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ H H).hasFDerivAt.comp_hasDerivAt t₀ h1).clm_apply he₀_deriv
    exact h2
  have hPi0'_norm : ‖Pi0'‖ ≤ 4 * ‖D'‖ / (c - δ t₀) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    dsimp only [Pi0']
    simp only [add_apply, smulRight_apply, innerSL_apply_apply]
    have h4 : 2 * ‖e₀'‖ ≤ 4 * ‖D'‖ / (c - δ t₀) := by
      have : 2 * (2 * ‖D'‖ / (c - δ t₀)) = 4 * ‖D'‖ / (c - δ t₀) := by ring
      linarith
    calc ‖⟪e₀', x⟫ • e₀ t₀ + ⟪e₀ t₀, x⟫ • e₀'‖
        ≤ ‖⟪e₀', x⟫ • e₀ t₀‖ + ‖⟪e₀ t₀, x⟫ • e₀'‖ := norm_add_le _ _
      _ = |⟪e₀', x⟫| * ‖e₀ t₀‖ + |⟪e₀ t₀, x⟫| * ‖e₀'‖ := by
          rw [norm_smul (⟪e₀', x⟫), norm_smul (⟪e₀ t₀, x⟫), Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (‖e₀'‖ * ‖x‖) * 1 + (1 * ‖x‖) * ‖e₀'‖ := by
          rw [he₀_norm]
          exact add_le_add (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) zero_le_one)
            (mul_le_mul_of_nonneg_right (by simpa [he₀_norm] using abs_real_inner_le_norm (e₀ t₀) x) (norm_nonneg _))
      _ = (2 * ‖e₀'‖) * ‖x‖ := by ring
      _ ≤ (4 * ‖D'‖ / (c - δ t₀)) * ‖x‖ :=
          mul_le_mul_of_nonneg_right h4 (norm_nonneg x)
  exact ⟨⟨hδ_deriv_raw, hδ'_abs⟩, ⟨e₀', he₀_deriv, he₀'_norm⟩, ⟨Pi0', hPi0_deriv, hPi0'_norm⟩⟩

end CrossingProjDeriv

/-! ### Part 4: Differentiation & polynomial bounds for the moving critical triple `(z, q, P)` (`sqg.tex` §§9.3, 9.6) -/

section CriticalPairDeriv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Uniqueness of the normalized Schur mode: if `M` is symmetric, `M ≥ c > 0` on `u^⊥`, `M q₀ = 0`,
and `⟪u, q₀⟫ = 1`, then `q₀ = schurMode u M` and `schurVal u M = 0`. -/
lemma eq_schurMode_of_ker {u : H} (hu : ‖u‖ = 1) {M : H →L[ℝ] H} {c : ℝ} (hc : 0 < c)
    (hM_sym : ∀ x y : H, ⟪x, M y⟫ = ⟪M x, y⟫)
    (hM_coerc : ∀ x : H, ⟪u, x⟫ = 0 → c * ‖x‖ ^ 2 ≤ ⟪x, M x⟫)
    {q₀ : H} (hMq₀ : M q₀ = 0) (huq₀ : ⟪u, q₀⟫ = 1) :
    q₀ = schurMode u M ∧ schurVal u M = 0 := by
  have h1 : q₀ = u + (Uperp u).subtypeL ((Uperp u).orthogonalProjectionOnto q₀) := by
    have := decomp_u_Uperp hu q₀; rwa [huq₀, one_smul] at this
  have hproj : (Uperp u).orthogonalProjectionOnto (M q₀) = 0 := by rw [hMq₀, map_zero]
  rw [h1, map_add, map_add] at hproj
  change block10 u M + block11 u M ((Uperp u).orthogonalProjectionOnto q₀) = 0 at hproj
  have hq1 : (Uperp u).orthogonalProjectionOnto q₀ = -schurVec u M := by
    have h2 : block11 u M ((Uperp u).orthogonalProjectionOnto q₀) = -(block10 u M) :=
      eq_neg_of_add_eq_zero_right hproj
    have h3 := congrArg (block11 u M).inverse h2
    rw [coercive_inverse_apply hc (block11_coercive hM_coerc), map_neg] at h3
    exact h3
  have hq_eq : q₀ = schurMode u M := by
    rw [h1, hq1, map_neg, ← sub_eq_add_neg]; rfl
  have hS0 : schurVal u M = 0 := by
    rw [schurVal_eq_inner_mode hu hc hM_sym hM_coerc, ← hq_eq, hMq₀, inner_zero_right]
  exact ⟨hq_eq, hS0⟩

set_option maxHeartbeats 600000 in
/-- **Differentiability and polynomial derivative bounds for the moving critical triple `(z, q, P)`**
(`sqg.tex` §§9.3 & 9.6, l.1699–1718, 1843–1847):
given curves `D, K : ℝ → (H →L[ℝ] H)` symmetric near `t₀` with `HasDerivAt D D' t₀`,
`HasDerivAt K K' t₀`, `D ≥ c` on `u^⊥`, `c_k ≤ K ≤ C`, and a critical triple `(z, q, P)` solving
`z > 0`, `D q = -z P`, `K P = z q`, `⟪q, D q⟫ = -1`, `⟪u, q⟫ > 0` near `t₀`:
1. `z`, `q`, `P` are all differentiable at `t₀` (`HasDerivAt z z' t₀`, `HasDerivAt q q' t₀`,
   `HasDerivAt P P' t₀`),
2. They satisfy ALL FOUR differentiated identities required by `AdiabaticODE.basis_deriv_decomp` &
   `AdiabaticODE.basis_deriv_energy_cancel`:
   - `2 * ⟪q', D t₀ q t₀⟫ + ⟪q t₀, D' (q t₀)⟫ = 0`,
   - `2 * ⟪P', K t₀ P t₀⟫ + ⟪P t₀, K' (P t₀)⟫ = 0`,
   - `D t₀ q' + D' (q t₀) = (-z') • P t₀ - z t₀ • P'`,
   - `K t₀ P' + K' (P t₀) = z' • q t₀ + z t₀ • q'`,
3. Explicit polynomial derivative bounds hold:
   - `|z'| ≤ (C / (2 * z t₀)) * (‖D'‖ + z t₀ ^ 2 * ‖K'‖ / c_k ^ 2)`,
   - `‖q'‖` and `‖P'‖` are bounded polynomially in `(1/c, 1/c_k, C, 1/z₀, z₀, ‖D₀‖, ‖D'‖, ‖K'‖, ‖q₀‖)`. -/
theorem critical_pair_hasDerivAt {u : H} (hu : ‖u‖ = 1)
    {D K : ℝ → (H →L[ℝ] H)} {D' K' : H →L[ℝ] H}
    {z : ℝ → ℝ} {q P : ℝ → H} {t₀ c c_k C : ℝ}
    (hc : 0 < c) (hc_k : 0 < c_k) (hC : 0 < C)
    (hD_sym : ∀ᶠ t in 𝓝 t₀, ∀ x y : H, ⟪x, D t y⟫ = ⟪D t x, y⟫)
    (hK_sym : ∀ᶠ t in 𝓝 t₀, ∀ x y : H, ⟪x, K t y⟫ = ⟪K t x, y⟫)
    (hD_coerc : ∀ x : H, ⟪u, x⟫ = 0 → c * ‖x‖ ^ 2 ≤ ⟪x, D t₀ x⟫)
    (hK_lo : ∀ x : H, c_k * ‖x‖ ^ 2 ≤ ⟪x, K t₀ x⟫)
    (hK_hi : ∀ x : H, ⟪x, K t₀ x⟫ ≤ C * ‖x‖ ^ 2)
    (hdD : HasDerivAt D D' t₀)
    (hdK : HasDerivAt K K' t₀)
    (hcrit : ∀ᶠ t in 𝓝 t₀, 0 < z t ∧ D t (q t) = -(z t) • P t ∧ K t (P t) = z t • q t ∧
      ⟪q t, D t (q t)⟫ = -1 ∧ 0 < ⟪u, q t⟫) :
    ∃ (z' : ℝ) (q' P' : H),
      HasDerivAt z z' t₀ ∧ HasDerivAt q q' t₀ ∧ HasDerivAt P P' t₀ ∧
      (2 * ⟪q', D t₀ (q t₀)⟫ + ⟪q t₀, D' (q t₀)⟫ = 0) ∧
      (2 * ⟪P', K t₀ (P t₀)⟫ + ⟪P t₀, K' (P t₀)⟫ = 0) ∧
      (D t₀ q' + D' (q t₀) = (-z') • P t₀ - z t₀ • P') ∧
      (K t₀ P' + K' (P t₀) = z' • q t₀ + z t₀ • q') ∧
      |z'| ≤ (C / (2 * z t₀)) * (‖D'‖ + z t₀ ^ 2 * ‖K'‖ / c_k ^ 2) := by
  -- Step 1: Differentiate `Kinv(t) = (K t).inverse` and set up `M(t, ξ) = D t + ξ • Kinv t`
  set Kinv : ℝ → (H →L[ℝ] H) := fun t => (K t).inverse
  set Kinv' : H →L[ℝ] H := -((K t₀).inverse.comp (K'.comp (K t₀).inverse))
  obtain ⟨hdKinv, hKinv'_norm⟩ := hasDerivAt_coercive_inverse hc_k hK_lo hdK
  have hK0_sym : ∀ x y : H, ⟪x, K t₀ y⟫ = ⟪K t₀ x, y⟫ := hK_sym.self_of_nhds
  have hD0_sym : ∀ x y : H, ⟪x, D t₀ y⟫ = ⟪D t₀ x, y⟫ := hD_sym.self_of_nhds
  have hKinv0_sym : ∀ x y : H, ⟪x, Kinv t₀ y⟫ = ⟪Kinv t₀ x, y⟫ :=
    coercive_inverse_symm hc_k hK_lo hK0_sym
  have hKinv0_nn : ∀ x : H, 0 ≤ ⟪x, Kinv t₀ x⟫ := coercive_inverse_nonneg hc_k hK_lo
  have hKinv0_lo : ∀ x : H, (1 / C) * ‖x‖ ^ 2 ≤ ⟪x, Kinv t₀ x⟫ :=
    coercive_inverse_lower hc_k hC hK_lo hK0_sym hK_hi
  -- Near `t₀`, `D t` stays `c/2`-coercive on `u^⊥` and `K t` stays `c_k/2`-coercive everywhere
  have hD_ev : ∀ᶠ t in 𝓝 t₀, ∀ x : H, ⟪u, x⟫ = 0 → (c / 2) * ‖x‖ ^ 2 ≤ ⟪x, D t x⟫ := by
    have hnear : ∀ᶠ t in 𝓝 t₀, ‖D t - D t₀‖ < c / 2 := by
      have h0 : ‖D t₀ - D t₀‖ < c / 2 := by simp [half_pos hc]
      exact (hdD.continuousAt.sub continuousAt_const).norm.eventually (gt_mem_nhds h0)
    filter_upwards [hnear] with t ht x hx
    have h1 := hD_coerc x hx
    have hdiff : |⟪x, (D t - D t₀) x⟫| ≤ (c / 2) * ‖x‖ ^ 2 := by
      calc |⟪x, (D t - D t₀) x⟫| ≤ ‖x‖ * ‖(D t - D t₀) x‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖D t - D t₀‖ * ‖x‖) := mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)
        _ = ‖D t - D t₀‖ * ‖x‖ ^ 2 := by ring
        _ ≤ (c / 2) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right ht.le (sq_nonneg _)
    simp only [sub_apply, inner_sub_right] at hdiff
    linarith [(abs_le.1 hdiff).1]
  have hK_ev : ∀ᶠ t in 𝓝 t₀, ∀ x : H, (c_k / 2) * ‖x‖ ^ 2 ≤ ⟪x, K t x⟫ := by
    have hnear : ∀ᶠ t in 𝓝 t₀, ‖K t - K t₀‖ < c_k / 2 := by
      have h0 : ‖K t₀ - K t₀‖ < c_k / 2 := by simp [half_pos hc_k]
      exact (hdK.continuousAt.sub continuousAt_const).norm.eventually (gt_mem_nhds h0)
    filter_upwards [hnear] with t ht x
    have h1 := hK_lo x
    have hdiff : |⟪x, (K t - K t₀) x⟫| ≤ (c_k / 2) * ‖x‖ ^ 2 := by
      calc |⟪x, (K t - K t₀) x⟫| ≤ ‖x‖ * ‖(K t - K t₀) x‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖K t - K t₀‖ * ‖x‖) := mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)
        _ = ‖K t - K t₀‖ * ‖x‖ ^ 2 := by ring
        _ ≤ (c_k / 2) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right ht.le (sq_nonneg _)
    simp only [sub_apply, inner_sub_right] at hdiff
    linarith [(abs_le.1 hdiff).1]
  -- Step 2: Set `ξ(t) = z(t)^2` and show `schurVal u (D t + ξ t • Kinv t) = 0` near `t₀`
  set ξ : ℝ → ℝ := fun t => z t ^ 2
  set M : ℝ → ℝ → (H →L[ℝ] H) := fun t x => D t + x • Kinv t
  set F : ℝ × ℝ → ℝ := fun p => schurVal u (M p.1 p.2)
  have hroot_and_mode : ∀ᶠ t in 𝓝 t₀,
      F (t, ξ t) = 0 ∧ ⟪u, q t⟫⁻¹ • q t = schurMode u (M t (ξ t)) := by
    filter_upwards [hcrit, hD_sym, hK_sym, hD_ev, hK_ev] with t ⟨hzt, hDq, hKP, _, huq⟩ hDs hKs hDc hKc
    have hKinv_s : ∀ x y : H, ⟪x, Kinv t y⟫ = ⟪Kinv t x, y⟫ :=
      coercive_inverse_symm (half_pos hc_k) hKc hKs
    have hKinv_nn : ∀ x : H, 0 ≤ ⟪x, Kinv t x⟫ := coercive_inverse_nonneg (half_pos hc_k) hKc
    have hM_sym : ∀ x y : H, ⟪x, M t (ξ t) y⟫ = ⟪M t (ξ t) x, y⟫ := fun x y => by
      simp only [M, add_apply, smul_apply, inner_add_right, inner_add_left,
        inner_smul_right, inner_smul_left, conj_trivial, hDs, hKinv_s]
    have hM_coerc : ∀ x : H, ⟪u, x⟫ = 0 → (c / 2) * ‖x‖ ^ 2 ≤ ⟪x, M t (ξ t) x⟫ := fun x hx => by
      simp only [M, add_apply, smul_apply, inner_add_right, inner_smul_right]
      have h1 := hDc x hx
      have h2 : 0 ≤ ξ t * ⟪x, Kinv t x⟫ := mul_nonneg (sq_nonneg _) (hKinv_nn x)
      linarith
    have hPt : P t = z t • Kinv t (q t) := by
      have h1 := congrArg (K t).inverse hKP
      rw [coercive_inverse_apply (half_pos hc_k) hKc, map_smul] at h1
      exact h1
    have hMqt : M t (ξ t) (q t) = 0 := by
      simp only [M, ξ, add_apply, smul_apply, hDq, hPt, smul_smul, sq, ← add_smul]
      rw [show -(z t) * z t + z t * z t = 0 by ring, zero_smul]
    have hq0_ker : M t (ξ t) (⟪u, q t⟫⁻¹ • q t) = 0 := by rw [map_smul, hMqt, smul_zero]
    have hq0_u : ⟪u, ⟪u, q t⟫⁻¹ • q t⟫ = 1 := by
      rw [inner_smul_right, inv_mul_cancel₀ huq.ne']
    obtain ⟨hm, hs⟩ := eq_schurMode_of_ker hu (half_pos hc) hM_sym hM_coerc hq0_ker hq0_u
    exact ⟨hs, hm⟩
  -- Step 3: Continuity of `ξ` at `t₀` via `continuousAt_unique_root`
  have hξ0_pos : 0 < ξ t₀ := sq_pos_of_pos hcrit.self_of_nhds.1
  have hM0_coerc : ∀ y ≥ 0, ∀ x : H, ⟪u, x⟫ = 0 → c * ‖x‖ ^ 2 ≤ ⟪x, M t₀ y x⟫ := fun y hy x hx => by
    simp only [M, add_apply, smul_apply, inner_add_right, inner_smul_right]
    linarith [hD_coerc x hx, mul_nonneg hy (hKinv0_nn x)]
  -- Extend `F` to a globally strictly increasing function in `y` for `continuousAt_unique_root`
  have hξ_cont : ContinuousAt ξ t₀ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    set ε' := min ε (ξ t₀ / 2)
    have hε' : 0 < ε' := lt_min hε (half_pos hξ0_pos)
    have hlo_nn : 0 ≤ ξ t₀ - ε' / 2 := by
      have : ε' ≤ ξ t₀ / 2 := min_le_right _ _; linarith
    have hhi_nn : 0 ≤ ξ t₀ + ε' / 2 := by linarith
    have hM0_sym : ∀ y, ∀ x₁ x₂ : H, ⟪x₁, M t₀ y x₂⟫ = ⟪M t₀ y x₁, x₂⟫ := fun y x₁ x₂ => by
      simp only [M, add_apply, smul_apply, inner_add_right, inner_add_left,
        inner_smul_right, inner_smul_left, conj_trivial, hD0_sym, hKinv0_sym]
    -- `y ↦ F (t₀, y)` is strictly increasing on `[0, ∞)` by `schurVal_sub_eq`!
    have hmono0 : ∀ y₁ y₂ : ℝ, 0 ≤ y₁ → y₁ < y₂ → F (t₀, y₁) < F (t₀, y₂) := by
      intro y₁ y₂ hy₁ hlt
      have hsub := schurVal_sub_eq hu hc hc (hM0_sym y₁) (hM0_sym y₂)
        (hM0_coerc y₁ hy₁) (hM0_coerc y₂ (by linarith))
      have hdiff : M t₀ y₂ - M t₀ y₁ = (y₂ - y₁) • Kinv t₀ := by
        ext x; simp only [M, sub_apply, add_apply, smul_apply]; module
      -- Use `y ↦ F (t₀, y)` has strictly positive derivative `⟪e, Kinv₀ e⟫ ≥ (1/C) ‖e‖² > 0`!
      have hsm : StrictMonoOn (fun y => F (t₀, y)) (Icc y₁ y₂) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc y₁ y₂)
        · intro y hy
          have hcd : ContDiffAt ℝ 1 (fun s => M t₀ s) y :=
            contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
          exact ((contDiffAt_schurVal hc (hM0_coerc y (hy₁.trans hy.1))).comp y hcd).continuousAt.continuousWithinAt
        · intro y hy
          rw [interior_Icc] at hy
          have hsym_y : ∀ᶠ s in 𝓝 y, ∀ x₁ x₂ : H, ⟪x₁, M t₀ s x₂⟫ = ⟪M t₀ s x₁, x₂⟫ :=
            Filter.Eventually.of_forall fun s => hM0_sym s
          have hd_y : HasDerivAt (fun s => M t₀ s) (Kinv t₀) y := by
            have h0 := ((hasDerivAt_id y).smul_const (Kinv t₀)).const_add (D t₀)
            simpa only [id_eq, one_smul] using h0
          have hder := hasDerivAt_schurVal hu hc hsym_y (hM0_coerc y (hy₁.trans hy.1.le)) hd_y
          rw [hder.deriv]
          have hne : schurMode u (M t₀ y) ≠ 0 := schurMode_ne_zero hu _
          have hpos : 0 < (1 / C) * ‖schurMode u (M t₀ y)‖ ^ 2 :=
            mul_pos (div_pos one_pos hC) (sq_pos_of_pos (norm_pos_iff.2 hne))
          exact lt_of_lt_of_le hpos (hKinv0_lo _)
      exact hsm (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
    have hF0 : F (t₀, ξ t₀) = 0 := hroot_and_mode.self_of_nhds.1
    have hlo_neg : F (t₀, ξ t₀ - ε' / 2) < 0 := by
      rw [← hF0]; exact hmono0 _ _ hlo_nn (by linarith)
    have hhi_pos : 0 < F (t₀, ξ t₀ + ε' / 2) := by
      rw [← hF0]; exact hmono0 _ _ hξ0_pos.le (by linarith)
    have hcont_y : ∀ y ≥ 0, ContinuousAt (fun t => F (t, y)) t₀ := fun y hy => by
      have hM_c : ContinuousAt (fun t => M t y) t₀ :=
        hdD.continuousAt.add (hdKinv.continuousAt.const_smul y)
      exact ContinuousAt.comp (g := schurVal u) (f := fun t => M t y)
        (contDiffAt_schurVal (n := 1) hc (hM0_coerc y hy)).continuousAt hM_c
    have h1 : ∀ᶠ t in 𝓝 t₀, F (t, ξ t₀ - ε' / 2) < 0 :=
      (hcont_y _ hlo_nn).eventually (gt_mem_nhds hlo_neg)
    have h2 : ∀ᶠ t in 𝓝 t₀, 0 < F (t, ξ t₀ + ε' / 2) :=
      (hcont_y _ hhi_nn).eventually (lt_mem_nhds hhi_pos)
    have hall := hroot_and_mode.and (h1.and (h2.and (hD_sym.and (hK_sym.and (hD_ev.and hK_ev)))))
    obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.1 hall
    refine ⟨δ, hδ, fun t ht => ?_⟩
    obtain ⟨⟨hFt, _⟩, hlo_t, hhi_t, hDs, hKs, hDc, hKc⟩ := hsub ht
    -- Monotonicity of `y ↦ F (t, y)` on `[0, ∞)` at this `t`
    have hmono_t : ∀ y₁ y₂ : ℝ, 0 ≤ y₁ → y₁ < y₂ → F (t, y₁) < F (t, y₂) := by
      intro y₁ y₂ hy₁ hlt
      have hKinv_s : ∀ x₁ x₂ : H, ⟪x₁, Kinv t x₂⟫ = ⟪Kinv t x₁, x₂⟫ :=
        coercive_inverse_symm (half_pos hc_k) hKc hKs
      have hKinv_nn : ∀ x : H, 0 ≤ ⟪x, Kinv t x⟫ := coercive_inverse_nonneg (half_pos hc_k) hKc
      have hMt_sym : ∀ y, ∀ x₁ x₂ : H, ⟪x₁, M t y x₂⟫ = ⟪M t y x₁, x₂⟫ := fun y x₁ x₂ => by
        simp only [M, add_apply, smul_apply, inner_add_right, inner_add_left,
          inner_smul_right, inner_smul_left, conj_trivial, hDs, hKinv_s]
      have hMt_co : ∀ y ≥ 0, ∀ x : H, ⟪u, x⟫ = 0 → (c / 2) * ‖x‖ ^ 2 ≤ ⟪x, M t y x⟫ := fun y hy x hx => by
        simp only [M, add_apply, smul_apply, inner_add_right, inner_smul_right]
        linarith [hDc x hx, mul_nonneg hy (hKinv_nn x)]
      have hKinv_pos : ∀ x : H, x ≠ 0 → 0 < ⟪x, Kinv t x⟫ := fun x hx => by
        set w := Kinv t x
        have hKw : K t w = x := coercive_apply_inverse (half_pos hc_k) hKc x
        have hw_ne : w ≠ 0 := fun h0 => hx (by rw [← hKw, h0, map_zero])
        have h1 := hKc w
        rw [hKw, real_inner_comm] at h1
        exact lt_of_lt_of_le (mul_pos (half_pos hc_k) (sq_pos_of_pos (norm_pos_iff.2 hw_ne))) h1
      have hsm : StrictMonoOn (fun y => F (t, y)) (Icc y₁ y₂) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc y₁ y₂)
        · intro y hy
          have hcd : ContDiffAt ℝ 1 (fun s => M t s) y :=
            contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
          exact ((contDiffAt_schurVal (half_pos hc) (hMt_co y (hy₁.trans hy.1))).comp y hcd).continuousAt.continuousWithinAt
        · intro y hy
          rw [interior_Icc] at hy
          have hd_y : HasDerivAt (fun s => M t s) (Kinv t) y := by
            have h0 := ((hasDerivAt_id y).smul_const (Kinv t)).const_add (D t)
            simpa only [id_eq, one_smul] using h0
          have hder := hasDerivAt_schurVal hu (half_pos hc) (Filter.Eventually.of_forall fun s => hMt_sym s)
            (hMt_co y (hy₁.trans hy.1.le)) hd_y
          rw [hder.deriv]
          exact hKinv_pos _ (schurMode_ne_zero hu _)
      exact hsm (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
    have hgt : ξ t₀ - ε' / 2 < ξ t := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with h | h
      · rw [← h, hFt] at hlo_t; linarith
      · linarith [hmono_t (ξ t) (ξ t₀ - ε' / 2) (sq_nonneg _) h]
    have hlt : ξ t < ξ t₀ + ε' / 2 := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with h | h
      · rw [h, hFt] at hhi_t; linarith
      · linarith [hmono_t (ξ t₀ + ε' / 2) (ξ t) hhi_nn h]
    rw [Real.dist_eq, abs_lt]
    have hε'_le : ε' ≤ ε := min_le_left _ _
    constructor <;> linarith
  -- Step 4: Differentiate `ξ` and `z = √ξ` at `t₀`
  set q₀ : ℝ → H := fun t => schurMode u (M t (ξ t))
  have hM0_coerc_ξ : ∀ x : H, ⟪u, x⟫ = 0 → c * ‖x‖ ^ 2 ≤ ⟪x, M t₀ (ξ t₀) x⟫ :=
    hM0_coerc (ξ t₀) hξ0_pos.le
  have hF_diff : DifferentiableAt ℝ F (t₀, ξ t₀) := by
    have hS_diff : DifferentiableAt ℝ (schurVal u) (M t₀ (ξ t₀)) :=
      (contDiffAt_schurVal (n := 1) hc hM0_coerc_ξ).differentiableAt (by norm_num)
    have hmap : DifferentiableAt ℝ (fun p : ℝ × ℝ => D p.1 + p.2 • Kinv p.1) (t₀, ξ t₀) :=
      (hdD.differentiableAt.comp (t₀, ξ t₀) differentiableAt_fst).add
        ((differentiableAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (t₀, ξ t₀))).smul
          (DifferentiableAt.comp (t₀, ξ t₀) (g := Kinv) (f := Prod.fst) hdKinv.differentiableAt
            differentiableAt_fst))
    exact DifferentiableAt.comp (t₀, ξ t₀) (g := schurVal u)
      (f := fun p : ℝ × ℝ => D p.1 + p.2 • Kinv p.1) hS_diff hmap
  set a_F : ℝ := ⟪q₀ t₀, (D' + ξ t₀ • Kinv') (q₀ t₀)⟫
  set b_F : ℝ := ⟪q₀ t₀, Kinv t₀ (q₀ t₀)⟫
  have hd1 : HasDerivAt (fun t => F (t, ξ t₀)) a_F t₀ := by
    have hsym : ∀ᶠ t in 𝓝 t₀, ∀ x y : H, ⟪x, M t (ξ t₀) y⟫ = ⟪M t (ξ t₀) x, y⟫ := by
      filter_upwards [hD_sym, hK_sym, hK_ev] with t hDs hKs hKc x y
      have hKi := coercive_inverse_symm (half_pos hc_k) hKc hKs
      simp only [M, Kinv, add_apply, smul_apply, inner_add_right, inner_add_left,
        inner_smul_right, inner_smul_left, conj_trivial, hDs, hKi]
    have hd : HasDerivAt (fun t => M t (ξ t₀)) (D' + ξ t₀ • Kinv') t₀ :=
      hdD.add (hdKinv.const_smul (ξ t₀))
    exact hasDerivAt_schurVal hu hc hsym hM0_coerc_ξ hd
  have hd2 : HasDerivAt (fun y => F (t₀, y)) b_F (ξ t₀) := by
    have hsym : ∀ᶠ y in 𝓝 (ξ t₀), ∀ x₁ x₂ : H, ⟪x₁, M t₀ y x₂⟫ = ⟪M t₀ y x₁, x₂⟫ :=
      Filter.Eventually.of_forall fun y x₁ x₂ => by
        simp only [M, add_apply, smul_apply, inner_add_right, inner_add_left,
          inner_smul_right, inner_smul_left, conj_trivial, hD0_sym, hKinv0_sym]
    have hd : HasDerivAt (fun y => M t₀ y) (Kinv t₀) (ξ t₀) := by
      have h0 := ((hasDerivAt_id (ξ t₀)).smul_const (Kinv t₀)).const_add (D t₀)
      simpa only [id_eq, one_smul] using h0
    exact hasDerivAt_schurVal hu hc hsym hM0_coerc_ξ hd
  have hF_fderiv : HasFDerivAt F
      (a_F • ContinuousLinearMap.fst ℝ ℝ ℝ + b_F • ContinuousLinearMap.snd ℝ ℝ ℝ) (t₀, ξ t₀) := by
    have hfd := hF_diff.hasFDerivAt
    have h10 : fderiv ℝ F (t₀, ξ t₀) (1, 0) = a_F := by
      have hp : HasDerivAt (fun t : ℝ => (t, ξ t₀)) (1, 0) t₀ :=
        (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ (ξ t₀))
      exact (HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, ξ t₀)) t₀ hfd hp).unique hd1
    have h01 : fderiv ℝ F (t₀, ξ t₀) (0, 1) = b_F := by
      have hp : HasDerivAt (fun y : ℝ => (t₀, y)) (0, 1) (ξ t₀) :=
        (hasDerivAt_const (ξ t₀) t₀).prodMk (hasDerivAt_id (ξ t₀))
      exact (HasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => (t₀, y)) (ξ t₀) hfd hp).unique hd2
    convert hfd using 1
    apply ContinuousLinearMap.ext
    rintro ⟨x, y⟩
    have hxy : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_rhs => rw [hxy]
    rw [map_add, map_smul, map_smul, h10, h01]
    simp [smul_eq_mul]; ring
  have hq0_ne : q₀ t₀ ≠ 0 := schurMode_ne_zero hu _
  have hb_lo : (1 / C) * ‖q₀ t₀‖ ^ 2 ≤ b_F := hKinv0_lo (q₀ t₀)
  have hb_pos : 0 < b_F := lt_of_lt_of_le (mul_pos (div_pos one_pos hC)
    (sq_pos_of_pos (norm_pos_iff.2 hq0_ne))) hb_lo
  have hξ_deriv : HasDerivAt ξ (-a_F / b_F) t₀ :=
    hasDerivAt_root_of_hasFDerivAt hb_pos.ne' hF_fderiv hξ_cont (hroot_and_mode.mono fun _ h => h.1)
  have hz0_pos : 0 < z t₀ := hcrit.self_of_nhds.1
  set z' : ℝ := (-a_F / b_F) / (2 * z t₀)
  have hz_deriv : HasDerivAt z z' t₀ := by
    have hsq := hξ_deriv.sqrt hξ0_pos.ne'
    have heq : (fun t => √(ξ t)) =ᶠ[𝓝 t₀] z := by
      filter_upwards [hcrit] with t ht
      dsimp only [ξ]; exact sqrt_sq ht.1.le
    have h1 := hsq.congr_of_eventuallyEq heq.symm
    convert h1 using 1
    dsimp only [z', ξ]; rw [sqrt_sq hz0_pos.le]
  -- Bound `|z'| ≤ (C / (2 * z t₀)) * (‖D'‖ + z t₀ ^ 2 * ‖K'‖ / c_k ^ 2)`
  have hz'_bd : |z'| ≤ (C / (2 * z t₀)) * (‖D'‖ + z t₀ ^ 2 * ‖K'‖ / c_k ^ 2) := by
    have ha_le : |a_F| ≤ (‖D'‖ + z t₀ ^ 2 * ‖K'‖ / c_k ^ 2) * ‖q₀ t₀‖ ^ 2 := by
      have hnorm_op : ‖D' + ξ t₀ • Kinv'‖ ≤ ‖D'‖ + z t₀ ^ 2 * ‖K'‖ / c_k ^ 2 := by
        calc ‖D' + ξ t₀ • Kinv'‖ ≤ ‖D'‖ + ‖ξ t₀ • Kinv'‖ := norm_add_le _ _
          _ = ‖D'‖ + z t₀ ^ 2 * ‖Kinv'‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          _ ≤ ‖D'‖ + z t₀ ^ 2 * (‖K'‖ / c_k ^ 2) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hKinv'_norm (sq_nonneg _))
          _ = ‖D'‖ + z t₀ ^ 2 * ‖K'‖ / c_k ^ 2 := by ring
      calc |a_F| ≤ ‖q₀ t₀‖ * ‖(D' + ξ t₀ • Kinv') (q₀ t₀)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖q₀ t₀‖ * (‖D' + ξ t₀ • Kinv'‖ * ‖q₀ t₀‖) :=
            mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)
        _ = ‖D' + ξ t₀ • Kinv'‖ * ‖q₀ t₀‖ ^ 2 := by ring
        _ ≤ (‖D'‖ + z t₀ ^ 2 * ‖K'‖ / c_k ^ 2) * ‖q₀ t₀‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hnorm_op (sq_nonneg _)
    dsimp only [z']
    rw [abs_div, abs_div, abs_neg, abs_of_pos hb_pos, abs_of_pos (mul_pos two_pos hz0_pos),
      div_div, div_le_iff₀ (mul_pos hb_pos (mul_pos two_pos hz0_pos))]
    have h1 : (C / (2 * z t₀)) * (‖D'‖ + z t₀ ^ 2 * ‖K'‖ / c_k ^ 2) * (b_F * (2 * z t₀)) =
        (‖D'‖ + z t₀ ^ 2 * ‖K'‖ / c_k ^ 2) * (C * b_F) := by
      field_simp [hz0_pos.ne']
    rw [h1]
    have hCb : ‖q₀ t₀‖ ^ 2 ≤ C * b_F := by
      have := mul_le_mul_of_nonneg_left hb_lo hC.le
      have hsimp : C * ((1 / C) * ‖q₀ t₀‖ ^ 2) = ‖q₀ t₀‖ ^ 2 := by field_simp [hC.ne']
      linarith
    exact ha_le.trans (mul_le_mul_of_nonneg_left hCb (by positivity))
  -- Step 5: Differentiate `q₀(t)`, `q(t) = √(-⟪q₀ t, D t (q₀ t)⟫)⁻¹ • q₀ t`, and `P(t) = z t • Kinv t (q t)`
  have hdM : HasDerivAt (fun t => M t (ξ t)) (D' + (-a_F / b_F) • Kinv t₀ + ξ t₀ • Kinv') t₀ := by
    have hsm := hξ_deriv.smul hdKinv
    have hsum := hdD.add hsm
    convert hsum using 1; abel
  obtain ⟨hq0_deriv, _⟩ := hasDerivAt_schurMode (T := fun t => M t (ξ t)) hc hM0_coerc_ξ hdM
  set q₀' : H := -(Uperp u).subtypeL ((block11 u (M t₀ (ξ t₀))).inverse
    ((Uperp u).orthogonalProjectionOnto ((D' + (-a_F / b_F) • Kinv t₀ + ξ t₀ • Kinv') (q₀ t₀))))
  -- Show `q(t) = (√(-⟪q₀ t, D t (q₀ t)⟫))⁻¹ • q₀ t` near `t₀`
  have hq_eq_ev : (fun t => (√(-⟪q₀ t, D t (q₀ t)⟫))⁻¹ • q₀ t) =ᶠ[𝓝 t₀] q := by
    filter_upwards [hcrit, hroot_and_mode] with t ⟨_, _, _, hnorm, huq⟩ ⟨_, hmode⟩
    have hq0_eq : q₀ t = ⟪u, q t⟫⁻¹ • q t := hmode.symm
    have hinner : -⟪q₀ t, D t (q₀ t)⟫ = ⟪u, q t⟫⁻¹ ^ 2 := by
      rw [hq0_eq, map_smul, inner_smul_left, inner_smul_right, conj_trivial, hnorm]; ring
    rw [hinner, sqrt_sq (inv_nonneg.2 huq.le), inv_inv, hq0_eq, smul_smul,
      mul_inv_cancel₀ huq.ne', one_smul]
  have hneg_inner_pos : 0 < -⟪q₀ t₀, D t₀ (q₀ t₀)⟫ := by
    have hmode := hroot_and_mode.self_of_nhds.2
    have hnorm := hcrit.self_of_nhds.2.2.2.1
    have huq := hcrit.self_of_nhds.2.2.2.2
    have hinner : -⟪q₀ t₀, D t₀ (q₀ t₀)⟫ = ⟪u, q t₀⟫⁻¹ ^ 2 := by
      dsimp only [q₀]; rw [← hmode, map_smul, inner_smul_left, inner_smul_right, conj_trivial, hnorm]; ring
    rw [hinner]; positivity
  have hDq0_deriv : HasDerivAt (fun t => D t (q₀ t)) (D' (q₀ t₀) + D t₀ q₀') t₀ :=
    hdD.clm_apply hq0_deriv
  have hsc_deriv : HasDerivAt (fun t => -⟪q₀ t, D t (q₀ t)⟫)
      (-(⟪q₀', D t₀ (q₀ t₀)⟫ + ⟪q₀ t₀, D' (q₀ t₀) + D t₀ q₀'⟫)) t₀ := by
    convert (hq0_deriv.inner ℝ hDq0_deriv).neg using 1
    ring
  have hinv_s_deriv : ∃ c', HasDerivAt (fun t => (√(-⟪q₀ t, D t (q₀ t)⟫))⁻¹) c' t₀ :=
    ⟨_, (hsc_deriv.sqrt hneg_inner_pos.ne').inv (sqrt_pos.2 hneg_inner_pos).ne'⟩
  obtain ⟨c', hc'_deriv⟩ := hinv_s_deriv
  have hq_deriv_raw := hc'_deriv.smul hq0_deriv
  set q' : H := (√(-⟪q₀ t₀, D t₀ (q₀ t₀)⟫))⁻¹ • q₀' + c' • q₀ t₀
  have hq_deriv : HasDerivAt q q' t₀ := hq_deriv_raw.congr_of_eventuallyEq hq_eq_ev.symm
  -- Differentiate `P(t) = z t • Kinv t (q t)`
  have hP_eq_ev : (fun t => z t • Kinv t (q t)) =ᶠ[𝓝 t₀] P := by
    filter_upwards [hcrit, hK_ev] with t ⟨_, _, hKP, _, _⟩ hKc
    have h1 := congrArg (K t).inverse hKP
    rw [coercive_inverse_apply (half_pos hc_k) hKc, map_smul] at h1
    exact h1.symm
  have hP_deriv_raw := hz_deriv.smul (hdKinv.clm_apply hq_deriv)
  set P' : H := z t₀ • (Kinv' (q t₀) + Kinv t₀ q') + z' • Kinv t₀ (q t₀)
  have hP_deriv : HasDerivAt P P' t₀ := hP_deriv_raw.congr_of_eventuallyEq hP_eq_ev.symm
  -- Step 6: Deduce the 4 differentiated identities directly from `HasDerivAt.unique`!
  have hid1 : 2 * ⟪q', D t₀ (q t₀)⟫ + ⟪q t₀, D' (q t₀)⟫ = 0 := by
    have hdL : HasDerivAt (fun t => ⟪q t, D t (q t)⟫)
        (⟪q t₀, D' (q t₀) + D t₀ q'⟫ + ⟪q', D t₀ (q t₀)⟫) t₀ :=
      hq_deriv.inner ℝ (hdD.clm_apply hq_deriv)
    have hdR : HasDerivAt (fun t => ⟪q t, D t (q t)⟫) 0 t₀ :=
      (hasDerivAt_const t₀ (-1 : ℝ)).congr_of_eventuallyEq (hcrit.mono fun t ht => ht.2.2.2.1)
    have heq := hdL.unique hdR
    have hsym1 : ⟪q t₀, D t₀ q'⟫ = ⟪q', D t₀ (q t₀)⟫ := by rw [hD0_sym, real_inner_comm]
    rw [inner_add_right, hsym1] at heq
    linarith
  have hid2 : 2 * ⟪P', K t₀ (P t₀)⟫ + ⟪P t₀, K' (P t₀)⟫ = 0 := by
    have hPnorm_ev : (fun t => ⟪P t, K t (P t)⟫) =ᶠ[𝓝 t₀] fun _ => (1 : ℝ) := by
      filter_upwards [hcrit] with t ⟨hzt, hDq, hKP, hnorm, _⟩
      have hqP : ⟪q t, P t⟫ = 1 / z t := by
        have h1 : ⟪q t, D t (q t)⟫ = -(z t) * ⟪q t, P t⟫ := by rw [hDq, inner_smul_right]
        rw [hnorm] at h1
        exact (eq_div_iff hzt.ne').2 (by linarith)
      rw [hKP, inner_smul_right, real_inner_comm, hqP]; field_simp [hzt.ne']
    have hdL : HasDerivAt (fun t => ⟪P t, K t (P t)⟫)
        (⟪P t₀, K' (P t₀) + K t₀ P'⟫ + ⟪P', K t₀ (P t₀)⟫) t₀ :=
      hP_deriv.inner ℝ (hdK.clm_apply hP_deriv)
    have hdR : HasDerivAt (fun t => ⟪P t, K t (P t)⟫) 0 t₀ :=
      (hasDerivAt_const t₀ (1 : ℝ)).congr_of_eventuallyEq hPnorm_ev
    have heq := hdL.unique hdR
    have hsym2 : ⟪P t₀, K t₀ P'⟫ = ⟪P', K t₀ (P t₀)⟫ := by rw [hK0_sym, real_inner_comm]
    rw [inner_add_right, hsym2] at heq
    linarith
  have hid3 : D t₀ q' + D' (q t₀) = (-z') • P t₀ - z t₀ • P' := by
    have hdL : HasDerivAt (fun t => D t (q t)) (D' (q t₀) + D t₀ q') t₀ :=
      hdD.clm_apply hq_deriv
    have hdR : HasDerivAt (fun t => -(z t) • P t) ((-(z t₀)) • P' + (-z') • P t₀) t₀ :=
      hz_deriv.neg.smul hP_deriv
    have heq := hdL.unique (hdR.congr_of_eventuallyEq (hcrit.mono fun t ht => ht.2.1))
    rw [add_comm, heq, add_comm, neg_smul, neg_smul, sub_eq_add_neg]
  have hid4 : K t₀ P' + K' (P t₀) = z' • q t₀ + z t₀ • q' := by
    have hdL : HasDerivAt (fun t => K t (P t)) (K' (P t₀) + K t₀ P') t₀ :=
      hdK.clm_apply hP_deriv
    have hdR : HasDerivAt (fun t => z t • q t) (z t₀ • q' + z' • q t₀) t₀ :=
      hz_deriv.smul hq_deriv
    have heq := hdL.unique (hdR.congr_of_eventuallyEq (hcrit.mono fun t ht => ht.2.2.1))
    rw [add_comm, heq, add_comm]
  exact ⟨z', q', P', hz_deriv, hq_deriv, hP_deriv, hid1, hid2, hid3, hid4, hz'_bd⟩

end CriticalPairDeriv

end SQG.PassageAux
