/-
Helper file for `Sqg/Strip/Wave.lean`:
Purely real Hilbert-space Lax–Milgram solver for the mode-`k` linearized graph equation
`(j h - 𝓛_{λ_f, 0}) Z = g` in Lemma 8.1 (`sqg.tex`, lines 1546–1577):
- `invOfCoercive`: bounded symmetric positive inverse of a coercive operator via `IsCoercive.continuousLinearEquivOfBilin`;
- `solve_coercive_pair`: solves `γ e - K f = s₁`, `γ f + D e = s₂` when both `D, K ≥ c`;
- `solve_resonant_pair`: solves `(j μ) e - K f = s₁`, `(j μ) f + D e = s₂` (`j ≥ 2`) when
  `K ≥ c`, `D ≥ c` on `P^⊥`, `D w = -μ² P`, `K P = w`, `⟪w, P⟫ = 1/2`, via the exact
  `M`-orthogonal decomposition `H = ℝ w ⊕ P^⊥` (with `M = (j μ)² K⁻¹ + D`, `M w = (j² - 1) μ² P`);
- `sum_floor_half_le`: parity exponent inequality `∑ (i_a - 1)/2 ≤ (j - d)/2` (`sqg.tex` l.1571).
-/
import Mathlib

open Real InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace SQG.WaveInvert

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Bounded bilinear form `B(u, v) = ⟪T u, v⟫` associated to a bounded operator `T : H →L[ℝ] H`. -/
def bilinOfOp (T : H →L[ℝ] H) : H →L[ℝ] H →L[ℝ] ℝ :=
  (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).comp T

omit [CompleteSpace H] in
@[simp]
lemma bilinOfOp_apply (T : H →L[ℝ] H) (u v : H) : bilinOfOp T u v = ⟪T u, v⟫_ℝ := rfl

/-- Bounded symmetric positive inverse of a coercive bounded operator on a real Hilbert space,
constructed via Mathlib's Lax–Milgram theorem (`IsCoercive.continuousLinearEquivOfBilin`). -/
theorem invOfCoercive {T : H →L[ℝ] H} {c : ℝ} (hc : 0 < c)
    (hsym : ∀ u v : H, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ)
    (hcoerc : ∀ u : H, c * ‖u‖ ^ 2 ≤ ⟪T u, u⟫_ℝ) :
    ∃ Tinv : H →L[ℝ] H,
      (∀ y : H, T (Tinv y) = y) ∧
      (∀ x : H, Tinv (T x) = x) ∧
      (∀ u v : H, ⟪Tinv u, v⟫_ℝ = ⟪u, Tinv v⟫_ℝ) ∧
      (∀ y : H, 0 ≤ ⟪Tinv y, y⟫_ℝ) ∧
      (∀ y : H, ‖Tinv y‖ ≤ c⁻¹ * ‖y‖) := by
  have hB : IsCoercive (bilinOfOp T) :=
    ⟨c, hc, fun u => by simpa [bilinOfOp_apply, sq, mul_assoc] using hcoerc u⟩
  let e : H ≃L[ℝ] H := hB.continuousLinearEquivOfBilin
  have he_eq : ∀ u : H, e u = T u := fun u => by
    have h1 := hB.unique_continuousLinearEquivOfBilin (v := u) (f := T u)
      (fun w => rfl)
    exact h1.symm
  let Tinv : H →L[ℝ] H := e.symm.toContinuousLinearMap
  have hright : ∀ y : H, T (Tinv y) = y := fun y => by
    rw [← he_eq (Tinv y)]
    exact e.apply_symm_apply y
  have hleft : ∀ x : H, Tinv (T x) = x := fun x => by
    rw [← he_eq x]
    exact e.symm_apply_apply x
  have hinv_sym : ∀ u v : H, ⟪Tinv u, v⟫_ℝ = ⟪u, Tinv v⟫_ℝ := fun u v => by
    calc ⟪Tinv u, v⟫_ℝ = ⟪Tinv u, T (Tinv v)⟫_ℝ := by rw [hright v]
      _ = ⟪T (Tinv u), Tinv v⟫_ℝ := (hsym (Tinv u) (Tinv v)).symm
      _ = ⟪u, Tinv v⟫_ℝ := by rw [hright u]
  have hinv_pos : ∀ y : H, 0 ≤ ⟪Tinv y, y⟫_ℝ := fun y => by
    calc (0 : ℝ) ≤ c * ‖Tinv y‖ ^ 2 := by positivity
      _ ≤ ⟪T (Tinv y), Tinv y⟫_ℝ := hcoerc (Tinv y)
      _ = ⟪y, Tinv y⟫_ℝ := by rw [hright y]
      _ = ⟪Tinv y, y⟫_ℝ := (real_inner_comm y (Tinv y)).symm
  have hinv_norm : ∀ y : H, ‖Tinv y‖ ≤ c⁻¹ * ‖y‖ := fun y => by
    by_cases h0 : ‖Tinv y‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖Tinv y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h1 : c * ‖Tinv y‖ ^ 2 ≤ ‖y‖ * ‖Tinv y‖ := by
        calc c * ‖Tinv y‖ ^ 2 ≤ ⟪T (Tinv y), Tinv y⟫_ℝ := hcoerc (Tinv y)
          _ = ⟪y, Tinv y⟫_ℝ := by rw [hright y]
          _ ≤ ‖y‖ * ‖Tinv y‖ := real_inner_le_norm y (Tinv y)
      have h2 : c * ‖Tinv y‖ ≤ ‖y‖ := by
        nlinarith [sq (‖Tinv y‖)]
      rw [inv_mul_eq_div, le_div_iff₀' hc]
      exact h2
  exact ⟨Tinv, hright, hleft, hinv_sym, hinv_pos, hinv_norm⟩

/-- **Coercive mode solver (`k ≥ 2`):** solves `γ • e - K f = s₁`, `γ • f + D e = s₂` with
uniform bounds when both `D` and `K` are symmetric and coercive (`≥ c > 0`) and `γ ≥ 0`. -/
theorem solve_coercive_pair {D K : H →L[ℝ] H} {c γ : ℝ} (hc : 0 < c) (hγ : 0 ≤ γ)
    (hDsym : ∀ u v, ⟪D u, v⟫_ℝ = ⟪u, D v⟫_ℝ) (hDcoerc : ∀ u, c * ‖u‖ ^ 2 ≤ ⟪D u, u⟫_ℝ)
    (hKsym : ∀ u v, ⟪K u, v⟫_ℝ = ⟪u, K v⟫_ℝ) (hKcoerc : ∀ u, c * ‖u‖ ^ 2 ≤ ⟪K u, u⟫_ℝ)
    (s₁ s₂ : H) :
    ∃ e f : H,
      γ • e - K f = s₁ ∧
      γ • f + D e = s₂ ∧
      ‖e‖ ≤ c⁻¹ * (‖s₂‖ + γ * c⁻¹ * ‖s₁‖) ∧
      ‖f‖ ≤ c⁻¹ * (γ * ‖e‖ + ‖s₁‖) := by
  obtain ⟨Kinv, hKright, _, hKinv_sym, hKinv_pos, hKinv_norm⟩ :=
    invOfCoercive hc hKsym hKcoerc
  let M : H →L[ℝ] H := (γ ^ 2) • Kinv + D
  have hMsym : ∀ u v : H, ⟪M u, v⟫_ℝ = ⟪u, M v⟫_ℝ := fun u v => by
    simp only [M, add_apply, smul_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hKinv_sym, hDsym]
  have hMcoerc : ∀ u : H, c * ‖u‖ ^ 2 ≤ ⟪M u, u⟫_ℝ := fun u => by
    simp only [M, add_apply, smul_apply, inner_add_left, real_inner_smul_left]
    have h1 : 0 ≤ γ ^ 2 * ⟪Kinv u, u⟫_ℝ := mul_nonneg (sq_nonneg γ) (hKinv_pos u)
    linarith [hDcoerc u]
  obtain ⟨Minv, hMright, _, _, _, hMinv_norm⟩ := invOfCoercive hc hMsym hMcoerc
  let b : H := s₂ + γ • Kinv s₁
  let e : H := Minv b
  let f : H := Kinv (γ • e - s₁)
  have heq1 : γ • e - K f = s₁ := by
    dsimp only [f]; rw [hKright]; abel
  have heq2 : γ • f + D e = s₂ := by
    have hMe : M e = b := hMright b
    have hKf : γ • f = (γ ^ 2) • Kinv e - γ • Kinv s₁ := by
      dsimp only [f]
      rw [map_sub, map_smul, smul_sub, smul_smul, ← sq]
    have hsum : γ • f + D e = M e - γ • Kinv s₁ := by
      rw [hKf]; simp only [M, add_apply, smul_apply]; abel
    rw [hsum, hMe]; simp only [b]; abel
  have hb_norm : ‖b‖ ≤ ‖s₂‖ + γ * c⁻¹ * ‖s₁‖ := by
    calc ‖s₂ + γ • Kinv s₁‖ ≤ ‖s₂‖ + ‖γ • Kinv s₁‖ := norm_add_le _ _
      _ = ‖s₂‖ + γ * ‖Kinv s₁‖ := by rw [norm_smul, Real.norm_of_nonneg hγ]
      _ ≤ ‖s₂‖ + γ * (c⁻¹ * ‖s₁‖) := by gcongr; exact hKinv_norm s₁
      _ = ‖s₂‖ + γ * c⁻¹ * ‖s₁‖ := by ring
  have he_norm : ‖e‖ ≤ c⁻¹ * (‖s₂‖ + γ * c⁻¹ * ‖s₁‖) :=
    (hMinv_norm b).trans (mul_le_mul_of_nonneg_left hb_norm (by positivity))
  have hf_norm : ‖f‖ ≤ c⁻¹ * (γ * ‖e‖ + ‖s₁‖) := by
    calc ‖Kinv (γ • e - s₁)‖ ≤ c⁻¹ * ‖γ • e - s₁‖ := hKinv_norm _
      _ ≤ c⁻¹ * (‖γ • e‖ + ‖s₁‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ = c⁻¹ * (γ * ‖e‖ + ‖s₁‖) := by rw [norm_smul, Real.norm_of_nonneg hγ]
  exact ⟨e, f, heq1, heq2, he_norm, hf_norm⟩

/-- **Resonant mode solver (`k = 1`, `j ≥ 2`):** solves `(j μ) • e - K f = s₁`,
`(j μ) • f + D e = s₂` when `K ≥ c` on `H`, `D ≥ c` on `P^⊥`, `D w = -μ² • P`, `K P = w`,
and `⟪w, P⟫ = 1/2`. Exploits the exact `M`-orthogonal splitting `H = ℝ w ⊕ P^⊥` for
`M = (j μ)² K⁻¹ + D`, where `M w = (j² - 1) μ² • P`. -/
theorem solve_resonant_pair {D K : H →L[ℝ] H} {c μ : ℝ} {j : ℕ}
    (hc : 0 < c) (hμ : 0 < μ) (hj : 2 ≤ j)
    (hDsym : ∀ u v, ⟪D u, v⟫_ℝ = ⟪u, D v⟫_ℝ)
    (hKsym : ∀ u v, ⟪K u, v⟫_ℝ = ⟪u, K v⟫_ℝ) (hKcoerc : ∀ u, c * ‖u‖ ^ 2 ≤ ⟪K u, u⟫_ℝ)
    {w P : H} (hDw : D w = -(μ ^ 2) • P) (hKP : K P = w) (hwP : ⟪w, P⟫_ℝ = 1 / 2)
    (hDperp : ∀ u : H, ⟪u, P⟫_ℝ = 0 → c * ‖u‖ ^ 2 ≤ ⟪D u, u⟫_ℝ)
    (s₁ s₂ : H) :
    ∃ e f : H,
      ((j : ℝ) * μ) • e - K f = s₁ ∧
      ((j : ℝ) * μ) • f + D e = s₂ ∧
      ‖e‖ ≤ (2 * ‖w‖ ^ 2 / (((j : ℝ) ^ 2 - 1) * μ ^ 2) + c⁻¹) *
        (‖s₂‖ + ((j : ℝ) * μ) * c⁻¹ * ‖s₁‖) ∧
      ‖f‖ ≤ c⁻¹ * (((j : ℝ) * μ) * ‖e‖ + ‖s₁‖) := by
  set γ : ℝ := (j : ℝ) * μ
  have hγ : 0 < γ := by
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    positivity
  have hj2 : (0 : ℝ) < (j : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    nlinarith
  obtain ⟨Kinv, hKright, hKleft, hKinv_sym, hKinv_pos, hKinv_norm⟩ :=
    invOfCoercive hc hKsym hKcoerc
  let M : H →L[ℝ] H := (γ ^ 2) • Kinv + D
  have hMsym : ∀ u v : H, ⟪M u, v⟫_ℝ = ⟪u, M v⟫_ℝ := fun u v => by
    simp only [M, add_apply, smul_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hKinv_sym, hDsym]
  -- Exact eigenvector-like action: `M w = (j² - 1) μ² • P`
  have hMw : M w = (((j : ℝ) ^ 2 - 1) * μ ^ 2) • P := by
    have hKinv_w : Kinv w = P := by rw [← hKP, hKleft]
    simp only [M, add_apply, smul_apply, hKinv_w, hDw, γ, mul_pow, neg_smul]
    rw [← sub_eq_add_neg, ← sub_smul]
    congr 1; ring
  -- Closed subspace `V = P^⊥` is a real Hilbert space
  let V : Submodule ℝ H := (Submodule.span ℝ ({P} : Set H))ᗮ
  have : CompleteSpace V := (Submodule.span ℝ ({P} : Set H)).isClosed_orthogonal.completeSpace_coe
  have hmemV : ∀ u : H, u ∈ V ↔ ⟪u, P⟫_ℝ = 0 := fun u =>
    Submodule.mem_orthogonal_singleton_iff_inner_left
  -- Restrict `M` to `V` via `MV = proj_V ∘ M ∘ ι` and invert via `invOfCoercive`
  let ι : V →L[ℝ] H := V.subtypeL
  let MV : V →L[ℝ] V := V.orthogonalProjectionOnto.comp (M.comp ι)
  have hproj_inner : ∀ (x : H) (v : V), ⟪V.orthogonalProjectionOnto x, v⟫_ℝ = ⟪x, (v : H)⟫_ℝ := by
    intro x v
    have h0 := Submodule.starProjection_inner_eq_zero x (v : H) v.2
    rw [inner_sub_left, sub_eq_zero] at h0
    exact h0.symm
  have hMV_inner : ∀ u v : V, ⟪MV u, v⟫_ℝ = ⟪M (u : H), (v : H)⟫_ℝ := fun u v => by
    dsimp only [MV, ι, comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype]
    exact hproj_inner (M (u : H)) v
  have hMV_sym : ∀ u v : V, ⟪MV u, v⟫_ℝ = ⟪u, MV v⟫_ℝ := fun u v => by
    rw [hMV_inner u v, hMsym (u : H) (v : H), real_inner_comm (M (v : H)) (u : H),
      ← hMV_inner v u, real_inner_comm]
  have hMV_coerc : ∀ u : V, c * ‖u‖ ^ 2 ≤ ⟪MV u, u⟫_ℝ := fun u => by
    rw [hMV_inner u u]
    have huP : ⟪(u : H), P⟫_ℝ = 0 := (hmemV u).mp u.2
    simp only [M, add_apply, smul_apply, inner_add_left, real_inner_smul_left]
    have h1 : 0 ≤ γ ^ 2 * ⟪Kinv (u : H), (u : H)⟫_ℝ := mul_nonneg (sq_nonneg γ) (hKinv_pos (u : H))
    have h2 : c * ‖(u : H)‖ ^ 2 ≤ ⟪D (u : H), (u : H)⟫_ℝ := hDperp (u : H) huP
    have hnorm : ‖(u : H)‖ = ‖u‖ := rfl
    rw [hnorm] at h2
    linarith
  obtain ⟨MVinv, hMVright, _, _, _, hMVinv_norm⟩ := invOfCoercive hc hMV_sym hMV_coerc
  let b : H := s₂ + γ • Kinv s₁
  let bV : V := V.orthogonalProjectionOnto b
  have hbV_inner : ∀ v : V, ⟪bV, v⟫_ℝ = ⟪b, (v : H)⟫_ℝ := fun v => hproj_inner b v
  have hbV_norm : ‖bV‖ ≤ ‖b‖ := V.norm_orthogonalProjectionOnto_apply_le b
  let eV : V := MVinv bV
  have heV_eq : ∀ v : V, ⟪M (eV : H), (v : H)⟫_ℝ = ⟪b, (v : H)⟫_ℝ := fun v => by
    rw [← hMV_inner eV v, hMVright bV, hbV_inner v]
  have heV_norm : ‖(eV : H)‖ ≤ c⁻¹ * ‖b‖ := by
    have hnorm_eq : ‖(eV : H)‖ = ‖eV‖ := rfl
    rw [hnorm_eq]
    exact (hMVinv_norm bV).trans (mul_le_mul_of_nonneg_left hbV_norm (by positivity))
  -- Closed-form coefficient `α` along `w`, and full solution `e = α • w + eV`, `f = K⁻¹ (γ e - s₁)`
  let α : ℝ := 2 / (((j : ℝ) ^ 2 - 1) * μ ^ 2) * ⟪w, b⟫_ℝ
  let e : H := α • w + (eV : H)
  let f : H := Kinv (γ • e - s₁)
  -- Verify `M e = b` by testing against every `z ∈ H` via `z = (2 ⟪z, P⟫) • w + z_⊥`
  have hMe_eq : M e = b := by
    apply ext_inner_right ℝ
    intro z
    let β : ℝ := 2 * ⟪z, P⟫_ℝ
    let zperp : H := z - β • w
    have hzperp_mem : zperp ∈ V := by
      rw [hmemV]
      simp only [zperp, β, inner_sub_left, real_inner_smul_left, hwP]
      ring
    have hz_split : z = β • w + zperp := by dsimp only [zperp]; abel
    have htest_w : ⟪M e, w⟫_ℝ = ⟪b, w⟫_ℝ := by
      rw [hMsym e w, hMw, real_inner_smul_right]
      simp only [e, inner_add_left, real_inner_smul_left, hwP, (hmemV eV).mp eV.2, add_zero]
      dsimp only [α]
      have hne : ((j : ℝ) ^ 2 - 1) * μ ^ 2 ≠ 0 := by positivity
      rw [real_inner_comm b w]
      field_simp
    have htest_perp : ⟪M e, zperp⟫_ℝ = ⟪b, zperp⟫_ℝ := by
      simp only [e, map_add, map_smul, inner_add_left, real_inner_smul_left, hMw]
      have hPz : ⟪P, zperp⟫_ℝ = 0 := by
        rw [real_inner_comm]; exact (hmemV zperp).mp hzperp_mem
      rw [hPz, mul_zero, mul_zero, zero_add]
      exact heV_eq ⟨zperp, hzperp_mem⟩
    rw [hz_split, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      htest_w, htest_perp]
  have heq1 : γ • e - K f = s₁ := by
    dsimp only [f]; rw [hKright]; abel
  have heq2 : γ • f + D e = s₂ := by
    have hKf : γ • f = (γ ^ 2) • Kinv e - γ • Kinv s₁ := by
      dsimp only [f]
      rw [map_sub, map_smul, smul_sub, smul_smul, ← sq]
    have hsum : γ • f + D e = M e - γ • Kinv s₁ := by
      rw [hKf]; simp only [M, add_apply, smul_apply]; abel
    rw [hsum, hMe_eq]; simp only [b]; abel
  have hb_norm : ‖b‖ ≤ ‖s₂‖ + γ * c⁻¹ * ‖s₁‖ := by
    calc ‖s₂ + γ • Kinv s₁‖ ≤ ‖s₂‖ + ‖γ • Kinv s₁‖ := norm_add_le _ _
      _ = ‖s₂‖ + γ * ‖Kinv s₁‖ := by rw [norm_smul, Real.norm_of_nonneg hγ.le]
      _ ≤ ‖s₂‖ + γ * (c⁻¹ * ‖s₁‖) := by gcongr; exact hKinv_norm s₁
      _ = ‖s₂‖ + γ * c⁻¹ * ‖s₁‖ := by ring
  have hα_le : |α| * ‖w‖ ≤ 2 * ‖w‖ ^ 2 / (((j : ℝ) ^ 2 - 1) * μ ^ 2) * ‖b‖ := by
    dsimp only [α]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / (((j : ℝ) ^ 2 - 1) * μ ^ 2))]
    have hcs : |⟪w, b⟫_ℝ| ≤ ‖w‖ * ‖b‖ := abs_real_inner_le_norm w b
    calc 2 / (((j : ℝ) ^ 2 - 1) * μ ^ 2) * |⟪w, b⟫_ℝ| * ‖w‖
        ≤ 2 / (((j : ℝ) ^ 2 - 1) * μ ^ 2) * (‖w‖ * ‖b‖) * ‖w‖ := by gcongr
      _ = 2 * ‖w‖ ^ 2 / (((j : ℝ) ^ 2 - 1) * μ ^ 2) * ‖b‖ := by ring
  have he_norm : ‖e‖ ≤ (2 * ‖w‖ ^ 2 / (((j : ℝ) ^ 2 - 1) * μ ^ 2) + c⁻¹) *
      (‖s₂‖ + γ * c⁻¹ * ‖s₁‖) := by
    have h1 : ‖e‖ ≤ (2 * ‖w‖ ^ 2 / (((j : ℝ) ^ 2 - 1) * μ ^ 2) + c⁻¹) * ‖b‖ := by
      calc ‖α • w + (eV : H)‖ ≤ ‖α • w‖ + ‖(eV : H)‖ := norm_add_le _ _
        _ = |α| * ‖w‖ + ‖(eV : H)‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 2 * ‖w‖ ^ 2 / (((j : ℝ) ^ 2 - 1) * μ ^ 2) * ‖b‖ + c⁻¹ * ‖b‖ := add_le_add hα_le heV_norm
        _ = (2 * ‖w‖ ^ 2 / (((j : ℝ) ^ 2 - 1) * μ ^ 2) + c⁻¹) * ‖b‖ := by ring
    exact h1.trans (mul_le_mul_of_nonneg_left hb_norm (by positivity))
  have hf_norm : ‖f‖ ≤ c⁻¹ * (γ * ‖e‖ + ‖s₁‖) := by
    calc ‖Kinv (γ • e - s₁)‖ ≤ c⁻¹ * ‖γ • e - s₁‖ := hKinv_norm _
      _ ≤ c⁻¹ * (‖γ • e‖ + ‖s₁‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ = c⁻¹ * (γ * ‖e‖ + ‖s₁‖) := by rw [norm_smul, Real.norm_of_nonneg hγ.le]
  exact ⟨e, f, heq1, heq2, he_norm, hf_norm⟩

end Hilbert

/-! ### Parity exponent inequality (`sqg.tex` line 1571) -/

/-- `∑_{a ∈ s} ⌊(i a - 1) / 2⌋ ≤ ⌊(∑_{a ∈ s} i a - #s) / 2⌋` for positive `i a ≥ 1`. -/
lemma sum_floor_half_le {ι : Type*} (s : Finset ι) (i : ι → ℕ) (hi : ∀ a ∈ s, 1 ≤ i a) :
    ∑ a ∈ s, (i a - 1) / 2 ≤ ((∑ a ∈ s, i a) - s.card) / 2 := by
  have h1 : 2 * ∑ a ∈ s, (i a - 1) / 2 ≤ ∑ a ∈ s, (i a - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => Nat.mul_div_le (i a - 1) 2
  have h2 : ∑ a ∈ s, (i a - 1) = (∑ a ∈ s, i a) - s.card := by
    have hcard : s.card = ∑ _a ∈ s, 1 := by simp
    have hadd : (∑ a ∈ s, (i a - 1)) + s.card = ∑ a ∈ s, i a := by
      rw [hcard, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => Nat.sub_add_cancel (hi a ha)
    omega
  omega

end SQG.WaveInvert
