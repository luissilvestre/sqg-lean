/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Early-Time High-Frequency Solver (`§10.1`, Part 3): Difference Identity & Continuous Dependence

This module imports ONLY `Sqg.Strip.Cyl.EarlyAllHigh2` and establishes the three remaining
high-frequency ingredients needed for Clauses (2) and (4) of `EarlyAllFamilyType`:

1. **Section 1**: `K`- and `N`-uniform bounds on `galFlatOp` and `galFlatOp lam₁ B₁ - galFlatOp lam₂ B₂`
   (`galNormSq_incl_galFlatOp_le'`, `galFlatOp_sub_galNormSq_le`), using
   `GkerTriangular.gkerRaw_mul_kappa_sub_L1_le` (note `κ₁ / κ₂ = lam₁ / lam₂`, independent of `n, N`!).
2. **Section 2**: Exact fixed-`(lam, B, s₀, s_e)` two-perturbation difference identity
   `earlyHighSol_sub_eq` (`sqg.tex` l.2192), proved cleanly by passing finite-`K` subtraction to
   `K → ∞` at Sobolev order `5 ≤ m - 3`.
3. **Section 3**: Uniform `H^{m-1}` continuous dependence on the rescaled interval `[0, 1]`
   (`earlyHighSol_unifHmTendsto`, `sqg.tex` l.2204), proved via exact finite-`K` affine time rescaling
   (`intervalIntegral.integral_comp_mul_add`) + the `galProj_galSynth` black-box trick +
   `galHighSol_weighted_bound` + `hmLeRaw_of_tendsto_uniform`.
-/

import Sqg.Strip.Cyl.EarlyAllHigh2

noncomputable section

open MeasureTheory Set Filter Real
open scoped ContDiff Topology ENNReal BigOperators Classical

namespace SQG.Cyl

open SQG SQG.PassageAux

/-- Affine time identification `s0 + τ * (se - s0)` (definitionally equal to `SQG.timeI`). -/
abbrev timeIRaw (s0 se τ : ℝ) : ℝ := s0 + τ * (se - s0)

/-! ### Section 1: `K`- and `N`-Uniform `galFlatOp` and `galFlatOp` Difference Bounds -/

/-- General Leibniz `L²` bound for `H1D.derivL2CLM r j (H1D.mulSmoothCLM a u)` when `|a^{(l)}| ≤ M` on `symE`. -/
private lemma derivL2_mulSmooth_norm_le {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (r : ℕ)
    (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ l ≤ r, ∀ y ∈ symE lo hi, |iteratedDeriv l a y| ≤ M)
    (j : ℕ) (hj : j ≤ r) (u : H1D lo hi r) :
    ‖H1D.derivL2CLM hlo hlt r j (H1D.mulSmoothCLM hlo hlt r a ha u)‖ ≤
      (2 : ℝ) ^ r * M * ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt r k u‖ := by
  have hsum_ae : ∀ (s : Finset ℕ) (f : ℕ → L2E lo hi),
      ((∑ k ∈ s, f k : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
        fun y => ∑ k ∈ s, (f k : ℝ → ℝ) y := by
    intro s f
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (symE lo hi))] with y hy; simpa using hy
    | insert k s hk ih =>
      rw [Finset.sum_insert hk]
      filter_upwards [Lp.coeFn_add (f k) (∑ i ∈ s, f i), ih] with y h1 h2
      rw [h1, Pi.add_apply, h2, Finset.sum_insert hk]
  have hsplit : H1D.derivL2CLM hlo hlt r j (H1D.mulSmoothCLM hlo hlt r a ha u) =
      ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) •
        mulL2CLM hlo (iteratedDeriv (j - k) a) (contDiff_infty_iteratedDeriv_1d ha _).continuous.continuousOn
          (H1D.derivL2CLM hlo hlt r k u) := by
    refine Lp.ext ?_
    have hall : ∀ᵐ y ∂(volume.restrict (symE lo hi)), ∀ k ∈ (Finset.range (j + 1) : Set ℕ),
        (((j.choose k : ℝ) • mulL2CLM hlo (iteratedDeriv (j - k) a)
            (contDiff_infty_iteratedDeriv_1d ha _).continuous.continuousOn
            (H1D.derivL2CLM hlo hlt r k u) : L2E lo hi) : ℝ → ℝ) y =
        (j.choose k : ℝ) * iteratedDeriv (j - k) a y * H1D.derivRep lo hi r u k y := by
      rw [ae_ball_iff (Finset.countable_toSet _)]
      intro k hk
      have hk_le : k ≤ r := by have := Finset.mem_range.1 hk; omega
      filter_upwards [Lp.coeFn_smul (j.choose k : ℝ)
          (mulL2CLM hlo (iteratedDeriv (j - k) a)
            (contDiff_infty_iteratedDeriv_1d ha _).continuous.continuousOn
            (H1D.derivL2CLM hlo hlt r k u)),
        mulL2CLM_coeFn hlo _ _ _, H1D.derivL2CLM_coeFn hlo hlt r k hk_le u] with y h1 h2 h3
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]; ring
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r j hj _,
      (H1D.mulSmoothCLM_derivRep hlo hlt r a ha u j hj).1,
      hsum_ae (Finset.range (j + 1)) _, hall] with y h1 h2 h3 h4
    rw [h1, h2, h3]
    exact Finset.sum_congr rfl fun k hk => (h4 k hk).symm
  rw [hsplit]
  calc ‖∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) •
          mulL2CLM hlo (iteratedDeriv (j - k) a) (contDiff_infty_iteratedDeriv_1d ha _).continuous.continuousOn
            (H1D.derivL2CLM hlo hlt r k u)‖
      ≤ ∑ k ∈ Finset.range (j + 1), ‖(j.choose k : ℝ) •
          mulL2CLM hlo (iteratedDeriv (j - k) a) (contDiff_infty_iteratedDeriv_1d ha _).continuous.continuousOn
            (H1D.derivL2CLM hlo hlt r k u)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (j + 1), (2 : ℝ) ^ r * M * ‖H1D.derivL2CLM hlo hlt r k u‖ := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_le : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        have hch : (j.choose k : ℝ) ≤ (2 : ℝ) ^ r := by
          have h1 : j.choose k ≤ 2 ^ j :=
            (Finset.single_le_sum (s := Finset.range (j + 1)) (f := fun l => j.choose l)
              (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))).trans (by rw [Nat.sum_range_choose])
          exact_mod_cast h1.trans (Nat.pow_le_pow_right (by norm_num) hj)
        have hm := mulL2CLM_norm_le hlo (contDiff_infty_iteratedDeriv_1d ha (j - k)).continuous.continuousOn
          hM_nn (fun y hy => hM (j - k) (by omega) y hy) (H1D.derivL2CLM hlo hlt r k u)
        calc (j.choose k : ℝ) * ‖mulL2CLM hlo _ _ (H1D.derivL2CLM hlo hlt r k u)‖
            ≤ (2 : ℝ) ^ r * (M * ‖H1D.derivL2CLM hlo hlt r k u‖) :=
              mul_le_mul hch hm (norm_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ r * M * ‖H1D.derivL2CLM hlo hlt r k u‖ := by ring
    _ = (2 : ℝ) ^ r * M * ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt r k u‖ := by
        rw [Finset.mul_sum]

/-- `L²` convolution difference bound for `κ₁ • gkerConvH1D hκ₁ - κ₂ • gkerConvH1D hκ₂`
at every vertical derivative order `j ≤ r`, with constant `2 * |log (κ₁ / κ₂)|`! -/
private lemma derivL2_kappa_gkerConv_sub_le {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (r : ℕ)
    {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hp_zero : ∀ y, y ∉ Ioo (-hi) (-lo) ∪ Ioo lo hi → p y = 0)
    {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (j : ℕ) (hj : j ≤ r) (u : H1D lo hi r) :
    ‖H1D.derivL2CLM hlo hlt r j
        (κ₁ • gkerConvH1D hlo hlt r hκ₁ p hp u - κ₂ • gkerConvH1D hlo hlt r hκ₂ p hp u)‖ ≤
      2 * |log (κ₁ / κ₂)| * ‖H1D.derivL2CLM hlo hlt r j (H1D.mulSmoothCLM hlo hlt r p hp u)‖ := by
  set M_p := H1D.mulSmoothCLM hlo hlt r p hp
  have hK_int : Integrable (fun v => κ₁ * gkerRaw κ₁ v - κ₂ * gkerRaw κ₂ v) volume :=
    ((gkerRaw_L1_integral hκ₁).1.const_mul κ₁).sub ((gkerRaw_L1_integral hκ₂).1.const_mul κ₂)
  have hb := l2_conv_bound (measurableSet_symE hlo) hK_int (H1D.derivRep_memLp hlo hlt r (M_p u) j hj)
  have hL1_le : (∫ v : ℝ, |κ₁ * gkerRaw κ₁ v - κ₂ * gkerRaw κ₂ v|) ≤ 2 * |log (κ₁ / κ₂)| := by
    rcases le_total κ₂ κ₁ with hle | hle
    · have h1 := gkerRaw_mul_kappa_sub_L1_le hκ₂ hle
      have hlog_nn : 0 ≤ log (κ₁ / κ₂) := log_nonneg ((one_le_div hκ₂).2 hle)
      rwa [abs_of_nonneg hlog_nn]
    · have h1 := gkerRaw_mul_kappa_sub_L1_le hκ₁ hle
      have heq : (fun v => |κ₁ * gkerRaw κ₁ v - κ₂ * gkerRaw κ₂ v|) =
          fun v => |κ₂ * gkerRaw κ₂ v - κ₁ * gkerRaw κ₁ v| := funext fun v => abs_sub_comm _ _
      rw [heq]
      have hlog_eq : log (κ₂ / κ₁) = -log (κ₁ / κ₂) := by
        rw [← log_inv, inv_div]
      have hlog_nn : 0 ≤ log (κ₂ / κ₁) := log_nonneg ((one_le_div hκ₁).2 hle)
      have habs : |log (κ₁ / κ₂)| = log (κ₂ / κ₁) := by
        rw [show log (κ₁ / κ₂) = -log (κ₂ / κ₁) by linarith, abs_neg, abs_of_nonneg hlog_nn]
      rwa [habs]
  have hLHS : ‖H1D.derivL2CLM hlo hlt r j
        (κ₁ • gkerConvH1D hlo hlt r hκ₁ p hp u - κ₂ • gkerConvH1D hlo hlt r hκ₂ p hp u)‖ ^ 2 ≤
      ∫ y : ℝ, (∫ t in symE lo hi, (κ₁ * gkerRaw κ₁ (y - t) - κ₂ * gkerRaw κ₂ (y - t)) *
        H1D.derivRep lo hi r (M_p u) j t) ^ 2 := by
    have hsq_eq : ‖H1D.derivL2CLM hlo hlt r j
          (κ₁ • gkerConvH1D hlo hlt r hκ₁ p hp u - κ₂ • gkerConvH1D hlo hlt r hκ₂ p hp u)‖ ^ 2 =
        ∫ y in symE lo hi, (∫ t in symE lo hi, (κ₁ * gkerRaw κ₁ (y - t) - κ₂ * gkerRaw κ₂ (y - t)) *
          H1D.derivRep lo hi r (M_p u) j t) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, map_sub, map_smul, map_smul]
      have hi1 := ae_restrict_of_ae (s := symE lo hi) (l2_conv_bound (measurableSet_symE hlo) (gkerRaw_L1_integral hκ₁).1
        (H1D.derivRep_memLp hlo hlt r (M_p u) j hj)).1
      have hi2 := ae_restrict_of_ae (s := symE lo hi) (l2_conv_bound (measurableSet_symE hlo) (gkerRaw_L1_integral hκ₂).1
        (H1D.derivRep_memLp hlo hlt r (M_p u) j hj)).1
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub
          (κ₁ • H1D.derivL2CLM hlo hlt r j (gkerConvH1D hlo hlt r hκ₁ p hp u))
          (κ₂ • H1D.derivL2CLM hlo hlt r j (gkerConvH1D hlo hlt r hκ₂ p hp u)),
        Lp.coeFn_smul κ₁ (H1D.derivL2CLM hlo hlt r j (gkerConvH1D hlo hlt r hκ₁ p hp u)),
        Lp.coeFn_smul κ₂ (H1D.derivL2CLM hlo hlt r j (gkerConvH1D hlo hlt r hκ₂ p hp u)),
        H1D.derivL2CLM_coeFn hlo hlt r j hj (gkerConvH1D hlo hlt r hκ₁ p hp u),
        H1D.derivL2CLM_coeFn hlo hlt r j hj (gkerConvH1D hlo hlt r hκ₂ p hp u),
        (gkerConvH1D_derivRep hlo hlt r hκ₁ p hp hp_zero u j hj).1,
        (gkerConvH1D_derivRep hlo hlt r hκ₂ p hp hp_zero u j hj).1,
        hi1, hi2] with y hsub hs1 hs2 ha1 ha2 hb1 hb2 hint1 hint2
      rw [hsub, Pi.sub_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        ha1, ha2, hb1, hb2]
      have heq_int : κ₁ * (∫ t in symE lo hi, gkerRaw κ₁ (y - t) * H1D.derivRep lo hi r (M_p u) j t) -
          κ₂ * (∫ t in symE lo hi, gkerRaw κ₂ (y - t) * H1D.derivRep lo hi r (M_p u) j t) =
          ∫ t in symE lo hi, (κ₁ * gkerRaw κ₁ (y - t) - κ₂ * gkerRaw κ₂ (y - t)) *
            H1D.derivRep lo hi r (M_p u) j t := by
        rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hint1.const_mul κ₁) (hint2.const_mul κ₂)]
        congr 1; ext t; ring
      simp only [RCLike.inner_apply, conj_trivial]
      dsimp only [M_p] at heq_int ⊢
      rw [heq_int, sq]
    rw [hsq_eq]
    exact setIntegral_le_integral hb.2.1.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)
  have hRHS : (∫ t in symE lo hi, H1D.derivRep lo hi r (M_p u) j t ^ 2) =
      ‖H1D.derivL2CLM hlo hlt r j (M_p u)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r j hj (M_p u)] with t ht
    rw [ht]; simp only [RCLike.inner_apply, conj_trivial, sq]
  have hsq : ‖H1D.derivL2CLM hlo hlt r j
        (κ₁ • gkerConvH1D hlo hlt r hκ₁ p hp u - κ₂ • gkerConvH1D hlo hlt r hκ₂ p hp u)‖ ^ 2 ≤
      (2 * |log (κ₁ / κ₂)| * ‖H1D.derivL2CLM hlo hlt r j (M_p u)‖) ^ 2 := by
    calc ‖H1D.derivL2CLM hlo hlt r j _‖ ^ 2
        ≤ (∫ v : ℝ, |κ₁ * gkerRaw κ₁ v - κ₂ * gkerRaw κ₂ v|) ^ 2 *
            ∫ t in symE lo hi, H1D.derivRep lo hi r (M_p u) j t ^ 2 := hLHS.trans hb.2.2
      _ = (∫ v : ℝ, |κ₁ * gkerRaw κ₁ v - κ₂ * gkerRaw κ₂ v|) ^ 2 * ‖H1D.derivL2CLM hlo hlt r j (M_p u)‖ ^ 2 := by
          rw [hRHS]
      _ ≤ (2 * |log (κ₁ / κ₂)|) ^ 2 * ‖H1D.derivL2CLM hlo hlt r j (M_p u)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (integral_nonneg fun _ => abs_nonneg _) hL1_le 2) (sq_nonneg _)
      _ = (2 * |log (κ₁ / κ₂)| * ‖H1D.derivL2CLM hlo hlt r j (M_p u)‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- Public `K`- and `N`-uniform bound on `galNormSq_{r-1} (galInclCLM (galFlatOp U))`
in terms of `galNormSq_r U`. -/
theorem galNormSq_incl_galFlatOp_le' {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {r : ℕ} (hr : 2 ≤ r) :
    ∃ C_fl_op > 0, ∀ {N K : ℕ} (hN : 1 ≤ N) {lam B : ℝ} (hlam : 0 < lam), 0 ≤ B →
      ∀ (U : GalH S.P.lo S.P.hi N K r),
      galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K (r - 1)
        (galInclCLM hS.strip.lo_pos hS.strip.lo_lt_hi N K (Nat.sub_le r 1)
          (galFlatOp hS N K r hN hlam B U)) ≤
      C_fl_op * ((lam + 1) * (1 + B)) ^ 2 * galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r U := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  have hp_cd := profileP_contDiff hS.strip
  have hp_z := profileP_zero_outside hS.strip
  obtain ⟨M_U, hMU_nn, hMU_bd⟩ := stripUB_deriv_bound hS r
  have hMp_ex : ∃ M_p : ℝ, 0 ≤ M_p ∧ ∀ l ≤ r, ∀ y ∈ symE S.P.lo S.P.hi, |iteratedDeriv l S.P.p y| ≤ M_p := by
    have heach : ∀ l : ℕ, ∃ Ml : ℝ, 0 ≤ Ml ∧ ∀ y ∈ symE S.P.lo S.P.hi, |iteratedDeriv l S.P.p y| ≤ Ml := fun l => by
      obtain ⟨M, hM⟩ := (isCompact_symE (hi := S.P.hi) hlo).exists_bound_of_continuousOn
        (contDiff_infty_iteratedDeriv_1d hp_cd l).continuous.continuousOn
      exact ⟨max M 0, le_max_right _ _, fun y hy => (Real.norm_eq_abs _ ▸ hM y hy).trans (le_max_left _ _)⟩
    choose Ml hMl0 hMl using heach
    refine ⟨∑ l ∈ Finset.range (r + 1), Ml l, Finset.sum_nonneg fun l _ => hMl0 l, fun l hl y hy =>
      (hMl l y hy).trans (Finset.single_le_sum (fun k _ => hMl0 k) (Finset.mem_range.2 (by omega)))⟩
  obtain ⟨M_p, hMp_nn, hMp_bd⟩ := hMp_ex
  set C_g : ℝ := (2 : ℝ) ^ r * (M_U + M_p) + 1
  refine ⟨C_g ^ 2 * (r : ℝ) ^ 2, by positivity, fun {N K} hN {lam B} hlam hB U => ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hsingle : ∀ {κ : ℝ} (hκ : 0 < κ) (j : ℕ) (hj : j ≤ r - 1) (u : H1D S.P.lo S.P.hi (r - 1)),
      ‖H1D.derivL2CLM hlo hlt (r - 1) j (κ • graphOpSingle hS (r - 1) hκ B u)‖ ≤
        C_g * (κ + 1) * (1 + B) * ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ := by
    intro κ hκ j hj u
    have hsplit : κ • graphOpSingle hS (r - 1) hκ B u =
        κ • H1D.mulSmoothCLM hlo hlt (r - 1) (S.UB B) (stripUB_contDiff hS B) u -
        κ • gkerConvH1D hlo hlt (r - 1) hκ S.P.p hp_cd u := smul_sub _ _ _
    rw [hsplit, map_sub]
    refine (norm_sub_le _ _).trans ?_
    have hmul_UB : ‖H1D.derivL2CLM hlo hlt (r - 1) j (κ • H1D.mulSmoothCLM hlo hlt (r - 1) (S.UB B) (stripUB_contDiff hS B) u)‖ ≤
        (2 : ℝ) ^ (r - 1) * (M_U * (1 + B)) * κ * ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
      have h1 := derivL2_mulSmooth_norm_le hlo hlt (r - 1) (S.UB B) (stripUB_contDiff hS B)
        (by positivity : 0 ≤ M_U * (1 + B))
        (fun l hl y hy => by simpa [abs_of_nonneg hB] using hMU_bd B l (by omega) y hy) j hj u
      exact (mul_le_mul_of_nonneg_left h1 hκ.le).trans_eq (by ring)
    have hmul_p_le : ∀ l ≤ r - 1, ‖H1D.derivL2CLM hlo hlt (r - 1) l (H1D.mulSmoothCLM hlo hlt (r - 1) S.P.p hp_cd u)‖ ≤
        (2 : ℝ) ^ (r - 1) * M_p * ∑ k ∈ Finset.range (l + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ := fun l hl =>
      derivL2_mulSmooth_norm_le hlo hlt (r - 1) S.P.p hp_cd hMp_nn (fun d hd y hy => hMp_bd d (by omega) y hy) l hl u
    have hgker_bd : ‖H1D.derivL2CLM hlo hlt (r - 1) j (κ • gkerConvH1D hlo hlt (r - 1) hκ S.P.p hp_cd u)‖ ≤
        (2 : ℝ) ^ (r - 1) * M_p * (κ + 1) * (1 + B) * ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ := by
      have h1_le : (1 : ℝ) ≤ (κ + 1) * (1 + B) := by nlinarith
      by_cases hj0 : j = 0
      · subst hj0
        have h0 : ‖H1D.derivL2CLM hlo hlt (r - 1) 0 (κ • gkerConvH1D hlo hlt (r - 1) hκ S.P.p hp_cd u)‖ ≤
            ‖H1D.derivL2CLM hlo hlt (r - 1) 0 (H1D.mulSmoothCLM hlo hlt (r - 1) S.P.p hp_cd u)‖ := by
          rw [map_smul]; exact gkerConvH1D_L2_zero_le hlo hlt (r - 1) hκ S.P.p hp_cd hp_z u
        calc _ ≤ (2 : ℝ) ^ (r - 1) * M_p * ∑ k ∈ Finset.range 1, ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ :=
              h0.trans (hmul_p_le 0 (Nat.zero_le _))
          _ ≤ ((2 : ℝ) ^ (r - 1) * M_p) * ((κ + 1) * (1 + B)) * ∑ k ∈ Finset.range 1, ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ :=
              mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h1_le)
                (Finset.sum_nonneg fun _ _ => norm_nonneg _)
          _ = _ := by ring
      · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
        have htri := gkerConvH1D_triangular hlo hlt (r - 1) hκ S.P.p hp_cd hp_z j hj1 hj u
        have hsum_mono : ∑ k ∈ Finset.range (j - 1 + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ ≤
            ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => norm_nonneg _
        have h1 : ‖H1D.derivL2CLM hlo hlt (r - 1) j (κ • gkerConvH1D hlo hlt (r - 1) hκ S.P.p hp_cd u)‖ ≤
            κ * ((2 : ℝ) ^ (r - 1) * M_p * ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖) := by
          exact htri.trans (mul_le_mul_of_nonneg_left
            ((hmul_p_le (j - 1) (by omega)).trans (mul_le_mul_of_nonneg_left hsum_mono (by positivity))) hκ.le)
        have hκ_le : κ ≤ (κ + 1) * (1 + B) := by nlinarith [hB]
        calc _ ≤ ((2 : ℝ) ^ (r - 1) * M_p) * κ * ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ :=
              h1.trans_eq (by ring)
          _ ≤ ((2 : ℝ) ^ (r - 1) * M_p) * ((κ + 1) * (1 + B)) * ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ_le (by positivity))
                (Finset.sum_nonneg fun _ _ => norm_nonneg _)
          _ = _ := by ring
    have hpow_le : (2 : ℝ) ^ (r - 1) ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) (Nat.sub_le r 1)
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hcoeff : (2 : ℝ) ^ (r - 1) * (M_U * (1 + B)) * κ + (2 : ℝ) ^ (r - 1) * M_p * (κ + 1) * (1 + B) ≤
        C_g * (κ + 1) * (1 + B) := by
      have h1B : 0 ≤ 1 + B := by linarith
      have hκ1_nn : 0 ≤ κ + 1 := by linarith
      have h1 : (2 : ℝ) ^ (r - 1) * (M_U * (1 + B)) * κ ≤ (2 : ℝ) ^ r * M_U * (κ + 1) * (1 + B) := by
        calc (2 : ℝ) ^ (r - 1) * (M_U * (1 + B)) * κ
            = (2 : ℝ) ^ (r - 1) * κ * (M_U * (1 + B)) := by ring
          _ ≤ (2 : ℝ) ^ r * (κ + 1) * (M_U * (1 + B)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hpow_le (by linarith) hκ.le (by positivity)) (mul_nonneg hMU_nn h1B)
          _ = _ := by ring
      have h2 : (2 : ℝ) ^ (r - 1) * M_p * (κ + 1) * (1 + B) ≤ (2 : ℝ) ^ r * M_p * (κ + 1) * (1 + B) := by
        calc (2 : ℝ) ^ (r - 1) * M_p * (κ + 1) * (1 + B)
            = (2 : ℝ) ^ (r - 1) * (M_p * ((κ + 1) * (1 + B))) := by ring
          _ ≤ (2 : ℝ) ^ r * (M_p * ((κ + 1) * (1 + B))) :=
              mul_le_mul_of_nonneg_right hpow_le (mul_nonneg hMp_nn (mul_nonneg hκ1_nn h1B))
          _ = _ := by ring
      dsimp only [C_g]; nlinarith [mul_nonneg hκ1_nn h1B]
    calc _ ≤ _ := add_le_add hmul_UB hgker_bd
      _ = ((2 : ℝ) ^ (r - 1) * (M_U * (1 + B)) * κ + (2 : ℝ) ^ (r - 1) * M_p * (κ + 1) * (1 + B)) *
            ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ := by ring
      _ ≤ C_g * (κ + 1) * (1 + B) * ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ :=
          mul_le_mul_of_nonneg_right hcoeff hsum_nn
  -- Assemble `galNormSq_{r-1}` termwise by Cauchy–Schwarz on `∑ k ∈ range (j + 1)`
  rw [galFlatOp_inclCLM hS N K hN (Nat.sub_le r 1) hlam B U]
  set V := galInclCLM hlo hlt N K (Nat.sub_le r 1) U
  have hmode_bd : ∀ j ∈ Finset.range r, ∀ i ∈ Finset.range (r - j),
      ∀ n : {n : ℕ // n ∈ highFinset N K},
      ((n.1 : ℝ) / N) ^ (2 * i) *
        (‖H1D.derivL2CLM hlo hlt (r - 1) j (galFlatOp hS N K (r - 1) hN hlam B V n).1‖ ^ 2 +
         ‖H1D.derivL2CLM hlo hlt (r - 1) j (galFlatOp hS N K (r - 1) hN hlam B V n).2‖ ^ 2) ≤
      (C_g * (lam + 1) * (1 + B)) ^ 2 * (r : ℝ) *
        ∑ k ∈ Finset.range (j + 1), ((n.1 : ℝ) / N) ^ (2 * (i + 1)) *
          (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2) := by
    intro j hj i hi n
    have hj_le : j ≤ r - 1 := by have := Finset.mem_range.1 hj; omega
    have hn_ge1 : (1 : ℝ) ≤ (n.1 : ℝ) / N := by
      have h1 := (highFinset_pos hN n.2).2.2
      rw [one_le_div hNpos]; exact_mod_cast (show N ≤ n.1 by omega)
    have hκ : 0 < lam * (n.1 : ℝ) / N := by have := (highFinset_pos hN n.2).1; positivity
    have hκ1 : lam * (n.1 : ℝ) / N + 1 ≤ (lam + 1) * ((n.1 : ℝ) / N) := by
      have : lam * (n.1 : ℝ) / N = lam * ((n.1 : ℝ) / N) := by ring
      rw [this]; nlinarith
    have hpair : ∀ (w : H1D S.P.lo S.P.hi (r - 1)),
        ‖H1D.derivL2CLM hlo hlt (r - 1) j ((lam * (n.1 : ℝ) / N) • graphOpSingle hS (r - 1) hκ B w)‖ ^ 2 ≤
        (C_g * (lam + 1) * (1 + B)) ^ 2 * (r : ℝ) * ((n.1 : ℝ) / N) ^ 2 *
          ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k w‖ ^ 2 := fun w => by
      have h1 := hsingle hκ j hj_le w
      have hcs : (∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k w‖) ^ 2 ≤
          (j + 1 : ℝ) * ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k w‖ ^ 2 := by
        have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.range (j + 1)) (f := fun k => ‖H1D.derivL2CLM hlo hlt (r - 1) k w‖)
        simpa [Finset.card_range] using hsq
      have hjr : (j + 1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show j + 1 ≤ r by omega)
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h2 : C_g * (lam * (n.1 : ℝ) / N + 1) * (1 + B) ≤ C_g * (lam + 1) * (1 + B) * ((n.1 : ℝ) / N) := by
        have : C_g * (lam + 1) * (1 + B) * ((n.1 : ℝ) / N) = C_g * ((lam + 1) * ((n.1 : ℝ) / N)) * (1 + B) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ1 (by positivity)) (by linarith)
      have hsq2 : (C_g * (lam * (n.1 : ℝ) / N + 1) * (1 + B)) ^ 2 ≤
          (C_g * (lam + 1) * (1 + B)) ^ 2 * ((n.1 : ℝ) / N) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) h2 2; linarith [show (C_g * (lam + 1) * (1 + B) * ((n.1 : ℝ) / N)) ^ 2 =
          (C_g * (lam + 1) * (1 + B)) ^ 2 * ((n.1 : ℝ) / N) ^ 2 by ring]
      calc ‖H1D.derivL2CLM hlo hlt (r - 1) j _‖ ^ 2
          ≤ (C_g * (lam * (n.1 : ℝ) / N + 1) * (1 + B)) ^ 2 *
              (∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k w‖) ^ 2 :=
            hsq1.trans_eq (by ring)
        _ ≤ ((C_g * (lam + 1) * (1 + B)) ^ 2 * ((n.1 : ℝ) / N) ^ 2) *
              ((r : ℝ) * ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k w‖ ^ 2) :=
            mul_le_mul hsq2 (hcs.trans (mul_le_mul_of_nonneg_right hjr (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
              (sq_nonneg _) (by positivity)
        _ = _ := by ring
    have hcomp1 : ‖H1D.derivL2CLM hlo hlt (r - 1) j (galFlatOp hS N K (r - 1) hN hlam B V n).1‖ =
        ‖H1D.derivL2CLM hlo hlt (r - 1) j ((lam * (n.1 : ℝ) / N) • graphOpSingle hS (r - 1) hκ B (V n).2)‖ := by
      rw [galFlatOp_apply, graphOpPair_apply, map_neg, norm_neg]
    have hcomp2 : ‖H1D.derivL2CLM hlo hlt (r - 1) j (galFlatOp hS N K (r - 1) hN hlam B V n).2‖ =
        ‖H1D.derivL2CLM hlo hlt (r - 1) j ((lam * (n.1 : ℝ) / N) • graphOpSingle hS (r - 1) hκ B (V n).1)‖ := by
      rw [galFlatOp_apply, graphOpPair_apply]
    have hderiv_incl : ∀ k ∈ Finset.range (j + 1),
        ‖H1D.derivL2CLM hlo hlt (r - 1) k (V n).1‖ = ‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ∧
        ‖H1D.derivL2CLM hlo hlt (r - 1) k (V n).2‖ = ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ := fun k hk => by
      have hk_le : k ≤ r - 1 := by have := Finset.mem_range.1 hk; omega
      exact ⟨congrArg norm (H1D.derivL2CLM_inclCLM hlo hlt (Nat.sub_le r 1) k hk_le (U n).1),
        congrArg norm (H1D.derivL2CLM_inclCLM hlo hlt (Nat.sub_le r 1) k hk_le (U n).2)⟩
    rw [hcomp1, hcomp2]
    have hadd := add_le_add (hpair (V n).2) (hpair (V n).1)
    calc ((n.1 : ℝ) / N) ^ (2 * i) * (_ + _)
        ≤ ((n.1 : ℝ) / N) ^ (2 * i) * ((C_g * (lam + 1) * (1 + B)) ^ 2 * (r : ℝ) * ((n.1 : ℝ) / N) ^ 2 *
            (∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k (V n).2‖ ^ 2 +
             ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k (V n).1‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hadd.trans_eq (by ring)) (by positivity)
      _ = (C_g * (lam + 1) * (1 + B)) ^ 2 * (r : ℝ) *
            ∑ k ∈ Finset.range (j + 1), ((n.1 : ℝ) / N) ^ (2 * (i + 1)) *
              (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [(hderiv_incl k hk).1, (hderiv_incl k hk).2, show 2 * (i + 1) = 2 * i + 2 by omega, pow_add]; ring
  -- Sum over `j < r`, `i < r - j`, `n`, swapping `j` and `k`!
  have hr1 : r - 1 + 1 = r := by omega
  unfold galNormSq
  rw [hr1]
  let term : ℕ → ℕ → ℝ := fun k l =>
    π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K}, ((n.1 : ℝ) / N) ^ (2 * l) *
      (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2)
  have hterm_nn : ∀ k l, 0 ≤ term k l := fun k l => by dsimp [term]; positivity
  calc ∑ j ∈ Finset.range r, ∑ i ∈ Finset.range (r - j),
        π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K}, ((n.1 : ℝ) / N) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt (r - 1) j (galFlatOp hS N K (r - 1) hN hlam B V n).1‖ ^ 2 +
           ‖H1D.derivL2CLM hlo hlt (r - 1) j (galFlatOp hS N K (r - 1) hN hlam B V n).2‖ ^ 2)
      ≤ ∑ j ∈ Finset.range r, ∑ i ∈ Finset.range (r - j),
          (C_g * (lam + 1) * (1 + B)) ^ 2 * (r : ℝ) * ∑ k ∈ Finset.range (j + 1), term k (i + 1) := by
        refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i hi => ?_
        have hsum_n := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) => hmode_bd j hj i hi n
        calc π * (N : ℝ) * ∑ n, _
            ≤ π * (N : ℝ) * ∑ n, (C_g * (lam + 1) * (1 + B)) ^ 2 * (r : ℝ) *
                ∑ k ∈ Finset.range (j + 1), ((n.1 : ℝ) / N) ^ (2 * (i + 1)) *
                  (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_n (by positivity)
          _ = (C_g * (lam + 1) * (1 + B)) ^ 2 * (r : ℝ) * ∑ k ∈ Finset.range (j + 1), term k (i + 1) := by
              rw [← Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.range (j + 1)),
                Finset.mul_sum, Finset.mul_sum]
              dsimp only [term]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_; ring
    _ = (C_g * (lam + 1) * (1 + B)) ^ 2 * (r : ℝ) *
          ∑ j ∈ Finset.range r, ∑ k ∈ Finset.range (j + 1), ∑ i ∈ Finset.range (r - j), term k (i + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (C_g * (lam + 1) * (1 + B)) ^ 2 * (r : ℝ) *
          ∑ _j ∈ Finset.range r, ∑ k ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (r + 1 - k), term k l := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by positivity)
        have hj_lt : j < r := Finset.mem_range.1 hj
        refine (Finset.sum_le_sum fun k hk => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun k _ _ =>
            Finset.sum_nonneg fun _ _ => hterm_nn k _)
        have hk_le : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have hshift : ∑ i ∈ Finset.range (r - j), term k (i + 1) =
            ∑ l ∈ (Finset.range (r - j)).image (· + 1), term k l :=
          (Finset.sum_image fun _ _ _ _ h => Nat.succ_inj.1 h).symm
        rw [hshift]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hterm_nn k _
        intro l hl
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hl
        have hi_lt : i < r - j := Finset.mem_range.1 hi
        exact Finset.mem_range.2 (by omega)
    _ = C_g ^ 2 * (r : ℝ) ^ 2 * ((lam + 1) * (1 + B)) ^ 2 *
          ∑ k ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (r + 1 - k), term k l := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- **`K`- and `N`-uniform bound on `galFlatOp lam₁ B₁ - galFlatOp lam₂ B₂`**!
Because `κ₁ / κ₂ = lam₁ / lam₂` is independent of `n` and `N`, `gkerRaw_mul_kappa_sub_L1_le`
yields a clean `O(|lam₁ - lam₂| * (1 + |B₁|) + lam₂ * |B₁ - B₂| + |log (lam₁ / lam₂)|)` bound
losing only 1 horizontal derivative (`r → r - 1`)! -/
theorem galFlatOp_sub_galNormSq_le {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {r : ℕ} (hr : 2 ≤ r) :
    ∃ C_fl_diff > 0, ∀ {N K : ℕ} (hN : 1 ≤ N) {lam₁ lam₂ B₁ B₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂),
      ∀ (U : GalH S.P.lo S.P.hi N K r),
      galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K (r - 1)
        (galInclCLM hS.strip.lo_pos hS.strip.lo_lt_hi N K (Nat.sub_le r 1)
          (galFlatOp hS N K r hN hlam₁ B₁ U - galFlatOp hS N K r hN hlam₂ B₂ U)) ≤
      C_fl_diff * (|lam₁ - lam₂| * (1 + |B₁|) + lam₂ * |B₁ - B₂| + |log (lam₁ / lam₂)|) ^ 2 *
        galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r U := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  have hp_cd := profileP_contDiff hS.strip
  have hp_z := profileP_zero_outside hS.strip
  obtain ⟨M_U, hMU_nn, hMU_bd⟩ := stripUB_deriv_bound hS r
  have hMp_ex : ∃ M_p : ℝ, 0 ≤ M_p ∧ ∀ l ≤ r, ∀ y ∈ symE S.P.lo S.P.hi, |iteratedDeriv l S.P.p y| ≤ M_p := by
    have heach : ∀ l : ℕ, ∃ Ml : ℝ, 0 ≤ Ml ∧ ∀ y ∈ symE S.P.lo S.P.hi, |iteratedDeriv l S.P.p y| ≤ Ml := fun l => by
      obtain ⟨M, hM⟩ := (isCompact_symE (hi := S.P.hi) hlo).exists_bound_of_continuousOn
        (contDiff_infty_iteratedDeriv_1d hp_cd l).continuous.continuousOn
      exact ⟨max M 0, le_max_right _ _, fun y hy => (Real.norm_eq_abs _ ▸ hM y hy).trans (le_max_left _ _)⟩
    choose Ml hMl0 hMl using heach
    refine ⟨∑ l ∈ Finset.range (r + 1), Ml l, Finset.sum_nonneg fun l _ => hMl0 l, fun l hl y hy =>
      (hMl l y hy).trans (Finset.single_le_sum (fun k _ => hMl0 k) (Finset.mem_range.2 (by omega)))⟩
  obtain ⟨M_p, hMp_nn, hMp_bd⟩ := hMp_ex
  set M_id : ℝ := max S.P.hi 1
  have hMid_pos : 0 < M_id := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMid_bd : ∀ l ≤ r, ∀ y ∈ symE S.P.lo S.P.hi, |iteratedDeriv l (fun t : ℝ => t) y| ≤ M_id := fun l _ y hy => by
    match l with
    | 0 =>
      rw [iteratedDeriv_zero]
      have hy_hi : |y| ≤ S.P.hi := by
        rw [symE_eq_union hlo] at hy
        rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_neg (lt_of_le_of_lt h2 (neg_lt_zero.2 hlo))]; linarith
        · rw [abs_of_pos (lt_of_lt_of_le hlo h1)]; exact h2
      exact hy_hi.trans (le_max_left _ _)
    | 1 =>
      rw [iteratedDeriv_one, deriv_id'', abs_one]; exact le_max_right _ _
    | l + 2 =>
      have h1 : iteratedDeriv (l + 2) (fun t : ℝ => t) = fun _ => (0 : ℝ) := by
        have h2 : iteratedDeriv (l + 1 + 1) (fun t : ℝ => t) = iteratedDeriv (l + 1) (deriv (fun t : ℝ => t)) :=
          iteratedDeriv_succ'
        rw [h2, deriv_id'']
        funext x
        simp [iteratedDeriv_const]
      rw [h1, abs_zero]; exact hMid_pos.le
  set C_d : ℝ := (2 : ℝ) ^ r * (M_U + M_id + 2 * M_p) + 1
  refine ⟨C_d ^ 2 * (r : ℝ) ^ 2, by positivity, fun {N K} hN {lam₁ lam₂ B₁ B₂} hlam₁ hlam₂ U => ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  set Δ : ℝ := |lam₁ - lam₂| * (1 + |B₁|) + lam₂ * |B₁ - B₂| + |log (lam₁ / lam₂)|
  have hΔ_nn : 0 ≤ Δ := by dsimp [Δ]; positivity
  -- Single-component difference bound at mode `n` (note `κ₁ / κ₂ = lam₁ / lam₂`!)
  have hsingle_diff : ∀ (n : {n : ℕ // n ∈ highFinset N K}) (j : ℕ) (hj : j ≤ r - 1) (u : H1D S.P.lo S.P.hi (r - 1)),
      have hκ₁ : 0 < lam₁ * (n.1 : ℝ) / N := by have := (highFinset_pos hN n.2).1; positivity
      have hκ₂ : 0 < lam₂ * (n.1 : ℝ) / N := by have := (highFinset_pos hN n.2).1; positivity
      ‖H1D.derivL2CLM hlo hlt (r - 1) j
          ((lam₁ * (n.1 : ℝ) / N) • graphOpSingle hS (r - 1) hκ₁ B₁ u -
           (lam₂ * (n.1 : ℝ) / N) • graphOpSingle hS (r - 1) hκ₂ B₂ u)‖ ≤
        C_d * Δ * ((n.1 : ℝ) / N) * ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ := by
    intro n j hj u hκ₁ hκ₂
    have hn_ge1 : (1 : ℝ) ≤ (n.1 : ℝ) / N := by
      have := (highFinset_pos hN n.2).2.2; rw [one_le_div hNpos]; exact_mod_cast (show N ≤ n.1 by omega)
    set κ₁ := lam₁ * (n.1 : ℝ) / N
    set κ₂ := lam₂ * (n.1 : ℝ) / N
    have hsplit : κ₁ • graphOpSingle hS (r - 1) hκ₁ B₁ u - κ₂ • graphOpSingle hS (r - 1) hκ₂ B₂ u =
        (κ₁ • H1D.mulSmoothCLM hlo hlt (r - 1) (S.UB B₁) (stripUB_contDiff hS B₁) u -
         κ₂ • H1D.mulSmoothCLM hlo hlt (r - 1) (S.UB B₂) (stripUB_contDiff hS B₂) u) -
        (κ₁ • gkerConvH1D hlo hlt (r - 1) hκ₁ S.P.p hp_cd u -
         κ₂ • gkerConvH1D hlo hlt (r - 1) hκ₂ S.P.p hp_cd u) := by
      change κ₁ • (H1D.mulSmoothCLM hlo hlt (r - 1) (S.UB B₁) (stripUB_contDiff hS B₁) u -
          gkerConvH1D hlo hlt (r - 1) hκ₁ S.P.p hp_cd u) -
        κ₂ • (H1D.mulSmoothCLM hlo hlt (r - 1) (S.UB B₂) (stripUB_contDiff hS B₂) u -
          gkerConvH1D hlo hlt (r - 1) hκ₂ S.P.p hp_cd u) = _
      simp only [smul_sub]; abel
    rw [hsplit, map_sub]
    refine (norm_sub_le _ _).trans ?_
    -- Part 1: Multiplication difference `κ₁ U_{B₁} - κ₂ U_{B₂} = (n/N) * ((lam₁ - lam₂) U_{B₁} + lam₂ (B₁ - B₂) y)`!
    have hmul_eq : κ₁ • H1D.mulSmoothCLM hlo hlt (r - 1) (S.UB B₁) (stripUB_contDiff hS B₁) u -
        κ₂ • H1D.mulSmoothCLM hlo hlt (r - 1) (S.UB B₂) (stripUB_contDiff hS B₂) u =
        ((n.1 : ℝ) / N * (lam₁ - lam₂)) • H1D.mulSmoothCLM hlo hlt (r - 1) (S.UB B₁) (stripUB_contDiff hS B₁) u +
        ((n.1 : ℝ) / N * (lam₂ * (B₁ - B₂))) • H1D.mulSmoothCLM hlo hlt (r - 1) (fun t : ℝ => t) contDiff_id u := by
      refine H1D.eq_of_derivRep_zero_eq hlo hlt (r - 1) fun y hy => ?_
      have hsub := H1D.derivRep_add_pt hlo hlt (r - 1)
        (κ₁ • H1D.mulSmoothCLM hlo hlt (r - 1) (S.UB B₁) (stripUB_contDiff hS B₁) u)
        (-(κ₂ • H1D.mulSmoothCLM hlo hlt (r - 1) (S.UB B₂) (stripUB_contDiff hS B₂) u)) (r := 0) (by omega) hy
      have hadd := H1D.derivRep_add_pt hlo hlt (r - 1)
        (((n.1 : ℝ) / N * (lam₁ - lam₂)) • H1D.mulSmoothCLM hlo hlt (r - 1) (S.UB B₁) (stripUB_contDiff hS B₁) u)
        (((n.1 : ℝ) / N * (lam₂ * (B₁ - B₂))) • H1D.mulSmoothCLM hlo hlt (r - 1) (fun t : ℝ => t) contDiff_id u)
        (r := 0) (by omega) hy
      have hmul0 : ∀ (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a),
          H1D.derivRep S.P.lo S.P.hi (r - 1) (H1D.mulSmoothCLM hlo hlt (r - 1) a ha u) 0 y =
          a y * H1D.derivRep S.P.lo S.P.hi (r - 1) u 0 y := fun a ha => by
        have h := (H1D.mulSmoothCLM_derivRep hlo hlt (r - 1) a ha u 0 (Nat.zero_le _)).2 (by omega) y hy
        simpa using h
      rw [sub_eq_add_neg, hsub, hadd,
        H1D.derivRep_smul_pt hlo (r - 1) κ₁ _ (by omega) hy,
        show -(κ₂ • H1D.mulSmoothCLM hlo hlt (r - 1) (S.UB B₂) (stripUB_contDiff hS B₂) u) =
          (-κ₂) • H1D.mulSmoothCLM hlo hlt (r - 1) (S.UB B₂) (stripUB_contDiff hS B₂) u by simp,
        H1D.derivRep_smul_pt hlo (r - 1) (-κ₂) _ (by omega) hy,
        H1D.derivRep_smul_pt hlo (r - 1) _ _ (by omega) hy,
        H1D.derivRep_smul_pt hlo (r - 1) _ _ (by omega) hy,
        hmul0 (S.UB B₁) (stripUB_contDiff hS B₁),
        hmul0 (S.UB B₂) (stripUB_contDiff hS B₂),
        hmul0 (fun t : ℝ => t) contDiff_id]
      simp only [Shear.UB, κ₁, κ₂]; ring
    have hpart1 : ‖H1D.derivL2CLM hlo hlt (r - 1) j
          (κ₁ • H1D.mulSmoothCLM hlo hlt (r - 1) (S.UB B₁) (stripUB_contDiff hS B₁) u -
           κ₂ • H1D.mulSmoothCLM hlo hlt (r - 1) (S.UB B₂) (stripUB_contDiff hS B₂) u)‖ ≤
        (2 : ℝ) ^ (r - 1) * (M_U + M_id) * (|lam₁ - lam₂| * (1 + |B₁|) + lam₂ * |B₁ - B₂|) * ((n.1 : ℝ) / N) *
          ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ := by
      rw [hmul_eq, map_add, map_smul, map_smul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by positivity : 0 < (n.1 : ℝ) / N), abs_of_pos hlam₂]
      have h1 := derivL2_mulSmooth_norm_le hlo hlt (r - 1) (S.UB B₁) (stripUB_contDiff hS B₁)
        (by positivity : 0 ≤ M_U * (1 + |B₁|)) (fun l hl y hy => hMU_bd B₁ l (by omega) y hy) j hj u
      have h2 := derivL2_mulSmooth_norm_le hlo hlt (r - 1) (fun t : ℝ => t) contDiff_id
        hMid_pos.le (fun l hl y hy => hMid_bd l (by omega) y hy) j hj u
      have hb1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (n.1 : ℝ) / N * |lam₁ - lam₂|)
      have hb2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (n.1 : ℝ) / N * (lam₂ * |B₁ - B₂|))
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hc : (n.1 : ℝ) / N * |lam₁ - lam₂| * ((2 : ℝ) ^ (r - 1) * (M_U * (1 + |B₁|))) +
          (n.1 : ℝ) / N * (lam₂ * |B₁ - B₂|) * ((2 : ℝ) ^ (r - 1) * M_id) ≤
          (2 : ℝ) ^ (r - 1) * (M_U + M_id) * (|lam₁ - lam₂| * (1 + |B₁|) + lam₂ * |B₁ - B₂|) * ((n.1 : ℝ) / N) := by
        have hpos1 : 0 ≤ (2 : ℝ) ^ (r - 1) * ((n.1 : ℝ) / N) := by positivity
        have hpos2 : 0 ≤ |lam₁ - lam₂| * (1 + |B₁|) := by positivity
        have hpos3 : 0 ≤ lam₂ * |B₁ - B₂| := by positivity
        nlinarith [mul_nonneg hpos1 (mul_nonneg hMid_pos.le hpos2), mul_nonneg hpos1 (mul_nonneg hMU_nn hpos3)]
      calc _ ≤ _ := add_le_add hb1 hb2
        _ = ((n.1 : ℝ) / N * |lam₁ - lam₂| * ((2 : ℝ) ^ (r - 1) * (M_U * (1 + |B₁|))) +
             (n.1 : ℝ) / N * (lam₂ * |B₁ - B₂|) * ((2 : ℝ) ^ (r - 1) * M_id)) *
              ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hc hsum_nn
    -- Part 2: Convolution difference via `derivL2_kappa_gkerConv_sub_le` + `κ₁ / κ₂ = lam₁ / lam₂`!
    have hpart2 : ‖H1D.derivL2CLM hlo hlt (r - 1) j
          (κ₁ • gkerConvH1D hlo hlt (r - 1) hκ₁ S.P.p hp_cd u -
           κ₂ • gkerConvH1D hlo hlt (r - 1) hκ₂ S.P.p hp_cd u)‖ ≤
        (2 : ℝ) ^ (r - 1) * (2 * M_p) * |log (lam₁ / lam₂)| * ((n.1 : ℝ) / N) *
          ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ := by
      have hratio : κ₁ / κ₂ = lam₁ / lam₂ := by
        have hn_ne : (n.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (highFinset_pos hN n.2).1; omega)
        dsimp only [κ₁, κ₂]; field_simp [hn_ne, hNpos.ne', hlam₂.ne']
      have h1 := derivL2_kappa_gkerConv_sub_le hlo hlt (r - 1) hp_cd hp_z hκ₁ hκ₂ j hj u
      rw [hratio] at h1
      have h2 := derivL2_mulSmooth_norm_le hlo hlt (r - 1) S.P.p hp_cd hMp_nn (fun l hl y hy => hMp_bd l (by omega) y hy) j hj u
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      calc _ ≤ (2 : ℝ) ^ (r - 1) * (2 * M_p) * |log (lam₁ / lam₂)| * 1 *
            ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ := h3.trans_eq (by ring)
        _ ≤ (2 : ℝ) ^ (r - 1) * (2 * M_p) * |log (lam₁ / lam₂)| * ((n.1 : ℝ) / N) *
            ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn_ge1 (by positivity)) hsum_nn
    have hpow_le : (2 : ℝ) ^ (r - 1) ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) (Nat.sub_le r 1)
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hc_all : (2 : ℝ) ^ (r - 1) * (M_U + M_id) * (|lam₁ - lam₂| * (1 + |B₁|) + lam₂ * |B₁ - B₂|) * ((n.1 : ℝ) / N) +
        (2 : ℝ) ^ (r - 1) * (2 * M_p) * |log (lam₁ / lam₂)| * ((n.1 : ℝ) / N) ≤ C_d * Δ * ((n.1 : ℝ) / N) := by
      have ha1 : 0 ≤ |lam₁ - lam₂| * (1 + |B₁|) + lam₂ * |B₁ - B₂| := by positivity
      have ha2 : 0 ≤ |log (lam₁ / lam₂)| := abs_nonneg _
      have ha3 : 0 ≤ (n.1 : ℝ) / N := by positivity
      have h1 : (2 : ℝ) ^ (r - 1) * (M_U + M_id) ≤ C_d := by
        have hle := mul_le_mul_of_nonneg_right hpow_le (add_nonneg hMU_nn hMid_pos.le)
        dsimp [C_d]; nlinarith [mul_nonneg (show (0 : ℝ) ≤ (2 : ℝ) ^ r by positivity) hMp_nn]
      have h2 : (2 : ℝ) ^ (r - 1) * (2 * M_p) ≤ C_d := by
        have hle := mul_le_mul_of_nonneg_right hpow_le (mul_nonneg zero_le_two hMp_nn)
        dsimp [C_d]; nlinarith [mul_nonneg (show (0 : ℝ) ≤ (2 : ℝ) ^ r by positivity) (add_nonneg hMU_nn hMid_pos.le)]
      calc _ ≤ C_d * (|lam₁ - lam₂| * (1 + |B₁|) + lam₂ * |B₁ - B₂|) * ((n.1 : ℝ) / N) +
              C_d * |log (lam₁ / lam₂)| * ((n.1 : ℝ) / N) :=
            add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 ha1) ha3)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 ha2) ha3)
        _ = C_d * Δ * ((n.1 : ℝ) / N) := by dsimp [Δ]; ring
    calc _ ≤ _ := add_le_add hpart1 hpart2
      _ = ((2 : ℝ) ^ (r - 1) * (M_U + M_id) * (|lam₁ - lam₂| * (1 + |B₁|) + lam₂ * |B₁ - B₂|) * ((n.1 : ℝ) / N) +
           (2 : ℝ) ^ (r - 1) * (2 * M_p) * |log (lam₁ / lam₂)| * ((n.1 : ℝ) / N)) *
            ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ := by ring
      _ ≤ C_d * Δ * ((n.1 : ℝ) / N) * ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k u‖ :=
          mul_le_mul_of_nonneg_right hc_all hsum_nn
  -- Assemble `galNormSq_{r-1}` identically to `galNormSq_incl_galFlatOp_le'`!
  rw [ContinuousLinearMap.map_sub, galFlatOp_inclCLM hS N K hN (Nat.sub_le r 1) hlam₁ B₁ U,
    galFlatOp_inclCLM hS N K hN (Nat.sub_le r 1) hlam₂ B₂ U]
  set V := galInclCLM hlo hlt N K (Nat.sub_le r 1) U
  have hmode_bd : ∀ j ∈ Finset.range r, ∀ i ∈ Finset.range (r - j),
      ∀ n : {n : ℕ // n ∈ highFinset N K},
      ((n.1 : ℝ) / N) ^ (2 * i) *
        (‖H1D.derivL2CLM hlo hlt (r - 1) j ((galFlatOp hS N K (r - 1) hN hlam₁ B₁ V - galFlatOp hS N K (r - 1) hN hlam₂ B₂ V) n).1‖ ^ 2 +
         ‖H1D.derivL2CLM hlo hlt (r - 1) j ((galFlatOp hS N K (r - 1) hN hlam₁ B₁ V - galFlatOp hS N K (r - 1) hN hlam₂ B₂ V) n).2‖ ^ 2) ≤
      (C_d * Δ) ^ 2 * (r : ℝ) *
        ∑ k ∈ Finset.range (j + 1), ((n.1 : ℝ) / N) ^ (2 * (i + 1)) *
          (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2) := by
    intro j hj i _ n
    have hj_le : j ≤ r - 1 := by have := Finset.mem_range.1 hj; omega
    have hκ₁ : 0 < lam₁ * (n.1 : ℝ) / N := by have := (highFinset_pos hN n.2).1; positivity
    have hκ₂ : 0 < lam₂ * (n.1 : ℝ) / N := by have := (highFinset_pos hN n.2).1; positivity
    have hpair : ∀ (w : H1D S.P.lo S.P.hi (r - 1)),
        ‖H1D.derivL2CLM hlo hlt (r - 1) j
            ((lam₁ * (n.1 : ℝ) / N) • graphOpSingle hS (r - 1) hκ₁ B₁ w -
             (lam₂ * (n.1 : ℝ) / N) • graphOpSingle hS (r - 1) hκ₂ B₂ w)‖ ^ 2 ≤
        (C_d * Δ) ^ 2 * (r : ℝ) * ((n.1 : ℝ) / N) ^ 2 *
          ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k w‖ ^ 2 := fun w => by
      have h1 := hsingle_diff n j hj_le w
      have hcs : (∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k w‖) ^ 2 ≤
          (j + 1 : ℝ) * ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k w‖ ^ 2 := by
        simpa [Finset.card_range] using sq_sum_le_card_mul_sum_sq (s := Finset.range (j + 1))
          (f := fun k => ‖H1D.derivL2CLM hlo hlt (r - 1) k w‖)
      have hjr : (j + 1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show j + 1 ≤ r by omega)
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      calc ‖H1D.derivL2CLM hlo hlt (r - 1) j _‖ ^ 2
          ≤ (C_d * Δ) ^ 2 * ((n.1 : ℝ) / N) ^ 2 *
              (∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k w‖) ^ 2 :=
            hsq1.trans_eq (by ring)
        _ ≤ (C_d * Δ) ^ 2 * ((n.1 : ℝ) / N) ^ 2 *
              ((r : ℝ) * ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k w‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right hjr (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
              (by positivity)
        _ = _ := by ring
    have hcomp1 : ‖H1D.derivL2CLM hlo hlt (r - 1) j
          ((galFlatOp hS N K (r - 1) hN hlam₁ B₁ V - galFlatOp hS N K (r - 1) hN hlam₂ B₂ V) n).1‖ =
        ‖H1D.derivL2CLM hlo hlt (r - 1) j
          ((lam₁ * (n.1 : ℝ) / N) • graphOpSingle hS (r - 1) hκ₁ B₁ (V n).2 -
           (lam₂ * (n.1 : ℝ) / N) • graphOpSingle hS (r - 1) hκ₂ B₂ (V n).2)‖ := by
      simp only [Pi.sub_apply, Prod.fst_sub, galFlatOp_apply, graphOpPair_apply]
      rw [show -((lam₁ * (n.1 : ℝ) / N) • graphOpSingle hS (r - 1) hκ₁ B₁ (V n).2) -
          -((lam₂ * (n.1 : ℝ) / N) • graphOpSingle hS (r - 1) hκ₂ B₂ (V n).2) =
          -((lam₁ * (n.1 : ℝ) / N) • graphOpSingle hS (r - 1) hκ₁ B₁ (V n).2 -
            (lam₂ * (n.1 : ℝ) / N) • graphOpSingle hS (r - 1) hκ₂ B₂ (V n).2) by abel, map_neg, norm_neg]
    have hcomp2 : ‖H1D.derivL2CLM hlo hlt (r - 1) j
          ((galFlatOp hS N K (r - 1) hN hlam₁ B₁ V - galFlatOp hS N K (r - 1) hN hlam₂ B₂ V) n).2‖ =
        ‖H1D.derivL2CLM hlo hlt (r - 1) j
          ((lam₁ * (n.1 : ℝ) / N) • graphOpSingle hS (r - 1) hκ₁ B₁ (V n).1 -
           (lam₂ * (n.1 : ℝ) / N) • graphOpSingle hS (r - 1) hκ₂ B₂ (V n).1)‖ := by
      simp only [Pi.sub_apply, Prod.snd_sub, galFlatOp_apply, graphOpPair_apply]
    have hderiv_incl : ∀ k ∈ Finset.range (j + 1),
        ‖H1D.derivL2CLM hlo hlt (r - 1) k (V n).1‖ = ‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ∧
        ‖H1D.derivL2CLM hlo hlt (r - 1) k (V n).2‖ = ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ := fun k hk => by
      have hk_le : k ≤ r - 1 := by have := Finset.mem_range.1 hk; omega
      exact ⟨congrArg norm (H1D.derivL2CLM_inclCLM hlo hlt (Nat.sub_le r 1) k hk_le (U n).1),
        congrArg norm (H1D.derivL2CLM_inclCLM hlo hlt (Nat.sub_le r 1) k hk_le (U n).2)⟩
    rw [hcomp1, hcomp2]
    have hadd := add_le_add (hpair (V n).2) (hpair (V n).1)
    calc ((n.1 : ℝ) / N) ^ (2 * i) * (_ + _)
        ≤ ((n.1 : ℝ) / N) ^ (2 * i) * ((C_d * Δ) ^ 2 * (r : ℝ) * ((n.1 : ℝ) / N) ^ 2 *
            (∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k (V n).2‖ ^ 2 +
             ∑ k ∈ Finset.range (j + 1), ‖H1D.derivL2CLM hlo hlt (r - 1) k (V n).1‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hadd.trans_eq (by ring)) (by positivity)
      _ = (C_d * Δ) ^ 2 * (r : ℝ) *
            ∑ k ∈ Finset.range (j + 1), ((n.1 : ℝ) / N) ^ (2 * (i + 1)) *
              (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [(hderiv_incl k hk).1, (hderiv_incl k hk).2, show 2 * (i + 1) = 2 * i + 2 by omega, pow_add]; ring
  have hr1 : r - 1 + 1 = r := by omega
  unfold galNormSq
  rw [hr1]
  let term : ℕ → ℕ → ℝ := fun k l =>
    π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K}, ((n.1 : ℝ) / N) ^ (2 * l) *
      (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2)
  have hterm_nn : ∀ k l, 0 ≤ term k l := fun k l => by dsimp [term]; positivity
  calc ∑ j ∈ Finset.range r, ∑ i ∈ Finset.range (r - j),
        π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K}, ((n.1 : ℝ) / N) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt (r - 1) j ((galFlatOp hS N K (r - 1) hN hlam₁ B₁ V - galFlatOp hS N K (r - 1) hN hlam₂ B₂ V) n).1‖ ^ 2 +
           ‖H1D.derivL2CLM hlo hlt (r - 1) j ((galFlatOp hS N K (r - 1) hN hlam₁ B₁ V - galFlatOp hS N K (r - 1) hN hlam₂ B₂ V) n).2‖ ^ 2)
      ≤ ∑ j ∈ Finset.range r, ∑ i ∈ Finset.range (r - j),
          (C_d * Δ) ^ 2 * (r : ℝ) * ∑ k ∈ Finset.range (j + 1), term k (i + 1) := by
        refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i hi => ?_
        have hsum_n := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) => hmode_bd j hj i hi n
        calc π * (N : ℝ) * ∑ n, _
            ≤ π * (N : ℝ) * ∑ n, (C_d * Δ) ^ 2 * (r : ℝ) *
                ∑ k ∈ Finset.range (j + 1), ((n.1 : ℝ) / N) ^ (2 * (i + 1)) *
                  (‖H1D.derivL2CLM hlo hlt r k (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r k (U n).2‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_n (by positivity)
          _ = (C_d * Δ) ^ 2 * (r : ℝ) * ∑ k ∈ Finset.range (j + 1), term k (i + 1) := by
              rw [← Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.range (j + 1)),
                Finset.mul_sum, Finset.mul_sum]
              dsimp only [term]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_; ring
    _ = (C_d * Δ) ^ 2 * (r : ℝ) *
          ∑ j ∈ Finset.range r, ∑ k ∈ Finset.range (j + 1), ∑ i ∈ Finset.range (r - j), term k (i + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (C_d * Δ) ^ 2 * (r : ℝ) *
          ∑ _j ∈ Finset.range r, ∑ k ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (r + 1 - k), term k l := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by positivity)
        have hj_lt : j < r := Finset.mem_range.1 hj
        refine (Finset.sum_le_sum fun k hk => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun k _ _ =>
            Finset.sum_nonneg fun _ _ => hterm_nn k _)
        have hk_le : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have hshift : ∑ i ∈ Finset.range (r - j), term k (i + 1) =
            ∑ l ∈ (Finset.range (r - j)).image (· + 1), term k l :=
          (Finset.sum_image fun _ _ _ _ h => Nat.succ_inj.1 h).symm
        rw [hshift]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hterm_nn k _
        intro l hl
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hl
        have hi_lt : i < r - j := Finset.mem_range.1 hi
        exact Finset.mem_range.2 (by omega)
    _ = C_d ^ 2 * (r : ℝ) ^ 2 * Δ ^ 2 *
          ∑ k ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (r + 1 - k), term k l := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-! ### Section 2: Fixed-`(lam, B, s₀, s_e)` Two-Perturbation Difference Identity (`sqg.tex` l.2192) -/

/-- Exact difference identity for `earlyHighSol` at fixed `(lam, B, s₀, s_e)` between two admissible
perturbations `(csm₁, cr₁)` and `(csm₂, cr₂)` (`8 ≤ m`, `F₁ ∈ H^{m-1}`, `F₂ ∈ H^m`). -/
theorem earlyHighSol_sub_eq (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {m : ℕ} (hm : 8 ≤ m) {C_lam_pow C_B_pow : ℝ} (hCLp : 0 ≤ C_lam_pow) (hCBp : 0 ≤ C_B_pow) :
    ∃ P_min Q_min : ℝ, 2 ≤ Q_min ∧
      ∀ {N : ℕ} (hN : 1 ≤ N) {Q P s₀ s_e : ℝ},
        Q_min ≤ Q → P_min ≤ P → ∀ (hs : s₀ ≤ s_e), s_e - s₀ ≤ Q ^ 2 →
        ∀ {lam B : ℝ → ℝ},
          AntitoneOn lam (Icc s₀ s_e) → AntitoneOn B (Icc s₀ s_e) →
          (∀ s ∈ Icc s₀ s_e, 0 < lam s ∧ (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lam s ∧ lam s ≤ Q ^ C_lam_pow) →
          (∀ s ∈ Icc s₀ s_e, 0 ≤ B s ∧ B s ≤ Q ^ C_B_pow) →
          (hlam_cont : ContinuousOn lam (Icc s₀ s_e)) → (hB_cont : ContinuousOn B (Icc s₀ s_e)) →
          (hlam_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s) →
          ∀ {csm₁ cr₁ csm₂ cr₂ : ℝ → ℝ × ℝ → ℝ}
            (hpt₁ : RawPertOK S.P.lo S.P.hi N (m - 1) (Icc s₀ s_e) (Q ^ (-P)) csm₁ cr₁ (fun _ _ _ => 0))
            (hpt₂ : RawPertOK S.P.lo S.P.hi N m (Icc s₀ s_e) (Q ^ (-P)) csm₂ cr₂ (fun _ _ _ => 0))
            {F₁ F₂ ΔF : ℝ → ℝ × ℝ → ℝ} {A₁ A₂ AΔ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hAΔ : 0 ≤ AΔ)
            (hF₁_c : ∀ s ∈ Icc s₀ s_e, ContinuousOn (F₁ s) (univ ×ˢ S.P.E))
            (hF₁_hm : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi (m - 1) (F₁ s) A₁)
            (hF₁_m : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F₁ s q) (volume.restrict (Icc s₀ s_e)))
            (hF₂_c : ∀ s ∈ Icc s₀ s_e, ContinuousOn (F₂ s) (univ ×ˢ S.P.E))
            (hF₂_hm : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi m (F₂ s) A₂)
            (hF₂_m : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F₂ s q) (volume.restrict (Icc s₀ s_e)))
            (hΔF_c : ∀ s ∈ Icc s₀ s_e, ContinuousOn (ΔF s) (univ ×ˢ S.P.E))
            (hΔF_hm : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi (m - 1) (ΔF s) AΔ)
            (hΔF_m : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => ΔF s q) (volume.restrict (Icc s₀ s_e))),
            let f₁ := earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₁ hA₁ hF₁_c hF₁_hm hF₁_m
            let f₂ := earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₂ hA₂ hF₂_c hF₂_hm hF₂_m
            let fΔ := earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₁ hAΔ hΔF_c hΔF_hm hΔF_m
            (∀ s ∈ Icc s₀ s_e, ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
              ΔF s q = (F₁ s q - F₂ s q) -
                ((csm₁ s q + cr₁ s q) - (csm₂ s q + cr₂ s q)) * dxRaw (f₂ s) q) →
            ∀ s ∈ Icc s₀ s_e, ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
              f₁ s q - f₂ s q = fΔ s q := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  obtain ⟨P1, C_c1, C_01, Q1, hQ1_2, _, _, happ1⟩ := earlyHighSol_approx_rates ϱ hS (r := m - 1) (by omega) hCLp hCBp
  obtain ⟨P2, C_c2, C_02, Q2, hQ2_2, hCc2_nn, _, happ2⟩ := earlyHighSol_approx_rates ϱ hS (r := m) (by omega) hCLp hCBp
  obtain ⟨P5, C_E5, Q5, hQ5_2, hCE5_nn, hwb5⟩ := galHighSol_weighted_bound hS (r := 5) (by omega) hCLp hCBp
  obtain ⟨C_0, hC0_pos, hC0⟩ := abs_le_of_hmLeRaw_two hlo hlt
  obtain ⟨C_hm5, hChm5_pos, hmul5⟩ := hmLeRaw_mul_hm hlo hlt (m := 5) (by omega)
  refine ⟨max (max (max P1 P2) P5) 0, max (max Q1 Q2) Q5,
    hQ1_2.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro N hN Q P s₀ s_e hQ hP hs hlen lam B hlam_anti hB_anti hlam_all hB_all hlam_cont hB_cont hlam_pos
    csm₁ cr₁ csm₂ cr₂ hpt₁ hpt₂ F₁ F₂ ΔF A₁ A₂ AΔ hA₁ hA₂ hAΔ hF₁_c hF₁_hm hF₁_m hF₂_c hF₂_hm hF₂_m
    hΔF_c hΔF_hm hΔF_m
  dsimp only
  intro hΔF_eq s hs_m q hq
  have hQ1 : Q1 ≤ Q := ((le_max_left _ _).trans (le_max_left _ _)).trans hQ
  have hQ2 : Q2 ≤ Q := ((le_max_right _ _).trans (le_max_left _ _)).trans hQ
  have hQ5 : Q5 ≤ Q := (le_max_right _ _).trans hQ
  have hQpos : 0 < Q := by linarith [hQ1_2.trans hQ1]
  have hQ1_ge : 1 ≤ Q := by linarith [hQ1_2.trans hQ1]
  have hP1 : P1 ≤ P := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hP
  have hP2 : P2 ≤ P := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hP
  have hP5 : P5 ≤ P := ((le_max_right _ _).trans (le_max_left _ _)).trans hP
  have hP0 : 0 ≤ P := (le_max_right _ _).trans hP
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hε0 : 0 ≤ Q ^ (-P) := (Real.rpow_pos_of_pos hQpos _).le
  have hε_le1 : Q ^ (-P) ≤ 1 := by
    rw [Real.rpow_neg hQpos.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hQ1_ge hP0)
  have hwt1_nn : ∀ τ ∈ Icc s₀ s_e, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) τ := fun _ _ => zero_le_one
  have hwt1_mono : MonotoneOn (fun _ : ℝ => (1 : ℝ)) (Icc s₀ s_e) := fun _ _ _ _ _ => le_rfl
  -- Approximate `f₁`, `f₂`, `fΔ` by their `K`-Galerkin solutions (using `wt ≡ 1`)
  have hA1' : 0 ≤ A₁ * 1 := by simpa only [mul_one] using hA₁
  have hA2' : 0 ≤ A₂ * 1 := by simpa only [mul_one] using hA₂
  have hAΔ' : 0 ≤ AΔ * 1 := by simpa only [mul_one] using hAΔ
  have hhm1' : ∀ τ ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi (m - 1) (F₁ τ) (A₁ * 1) :=
    fun τ hτ => by simpa only [mul_one] using hF₁_hm τ hτ
  have hhm2' : ∀ τ ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi m (F₂ τ) (A₂ * 1) :=
    fun τ hτ => by simpa only [mul_one] using hF₂_hm τ hτ
  have hhmΔ' : ∀ τ ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi (m - 1) (ΔF τ) (AΔ * 1) :=
    fun τ hτ => by simpa only [mul_one] using hΔF_hm τ hτ
  have hlim1 := (happ1 hN hQ1 hP1 hs hlen hlam_anti hB_anti hlam_all hB_all hwt1_nn hwt1_mono hpt₁ hA₁
    hF₁_c hhm1' hF₁_m hlam_cont hB_cont hlam_pos hhm1' hA1').1 s hs_m q
  obtain ⟨hlim2_all, _, hcp2, _, _, _, hdx2_rate⟩ := happ2 hN hQ2 hP2 hs hlen hlam_anti hB_anti hlam_all hB_all
    hwt1_nn hwt1_mono hpt₂ hA₂ hF₂_c hhm2' hF₂_m hlam_cont hB_cont hlam_pos hhm2' hA2'
  have hlim2 := hlim2_all s hs_m q
  have hlimΔ := (happ1 hN hQ1 hP1 hs hlen hlam_anti hB_anti hlam_all hB_all hwt1_nn hwt1_mono hpt₁ hAΔ
    hΔF_c hhmΔ' hΔF_m hlam_cont hB_cont hlam_pos hhmΔ' hAΔ').1 s hs_m q
  dsimp only at hlim1 hlim2 hlimΔ hcp2 hdx2_rate
  have heq1 : earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₁ hA1' hF₁_c hhm1' hF₁_m =
      earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₁ hA₁ hF₁_c hF₁_hm hF₁_m :=
    earlyHighSol_bound_indep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have heq2 : earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₂ hA2' hF₂_c hhm2' hF₂_m =
      earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₂ hA₂ hF₂_c hF₂_hm hF₂_m :=
    earlyHighSol_bound_indep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have heqΔ : earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₁ hAΔ' hΔF_c hhmΔ' hΔF_m =
      earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₁ hAΔ hΔF_c hΔF_hm hΔF_m :=
    earlyHighSol_bound_indep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [heq1] at hlim1; rw [heq2] at hlim2 hcp2 hdx2_rate; rw [heqΔ] at hlimΔ
  set f₂ := earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₂ hA₂ hF₂_c hF₂_hm hF₂_m
  -- Order-5 perturbation data & `HmLeRaw 5` bound for `(c₁ - c₂) * h`
  have hpt₁_5 : RawPertOK S.P.lo S.P.hi N 5 (Icc s₀ s_e) (Q ^ (-P)) csm₁ cr₁ (fun _ _ _ => 0) :=
    rawPertOK_zero_mono (by omega) hpt₁
  set C_tr5 : ℝ := ((5 + 1 : ℕ) : ℝ) * (((5 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 5 + C_hm5)
  have hCtr5_pos : 0 < C_tr5 := by dsimp [C_tr5]; positivity
  -- For every `K ≥ 2 * N`, bound `|f₁_K s q - f₂_K s q - fΔ_K s q| ≤ M * (N / K)` via order-5 `galHighSol_weighted_bound`!
  have hrate_K : ∀ K ≥ 2 * N,
      |(if h : s ∈ Icc s₀ s_e then
          galSynth N K (m - 1) (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₁ hA1' hF₁_c hhm1' hF₁_m ⟨s, h⟩) q
        else 0) -
       (if h : s ∈ Icc s₀ s_e then
          galSynth N K m (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₂ hA2' hF₂_c hhm2' hF₂_m ⟨s, h⟩) q
        else 0) -
       (if h : s ∈ Icc s₀ s_e then
          galSynth N K (m - 1) (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₁ hAΔ' hΔF_c hhmΔ' hΔF_m ⟨s, h⟩) q
        else 0)| ≤
      C_0 * (Q ^ C_E5 * (((5 + 1 : ℕ) : ℝ) * (2 * C_tr5 * (Q ^ C_c2 * ((N : ℝ) / K) * A₂)))) := by
    intro K hK
    simp only [hs_m, ↓reduceDIte]
    set U₁ := galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₁ hA1' hF₁_c hhm1' hF₁_m
    set U₂ := galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₂ hA2' hF₂_c hhm2' hF₂_m
    set UΔ := galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₁ hAΔ' hΔF_c hhmΔ' hΔF_m
    set incl1 := galInclCLM hlo hlt N K (show 5 ≤ m - 1 by omega)
    set incl2 := galInclCLM hlo hlt N K (show 5 ≤ m by omega)
    let D : C(Icc s₀ s_e, GalH S.P.lo S.P.hi N K 5) :=
      ⟨fun t => incl1 (U₁ t) - incl2 (U₂ t) - incl1 (UΔ t),
       (incl1.continuous.comp U₁.continuous).sub (incl2.continuous.comp U₂.continuous) |>.sub
         (incl1.continuous.comp UΔ.continuous)⟩
    have hD0 : D ⟨s₀, left_mem_Icc.2 hs⟩ = 0 := by
      change incl1 (U₁ ⟨s₀, _⟩) - incl2 (U₂ ⟨s₀, _⟩) - incl1 (UΔ ⟨s₀, _⟩) = 0
      rw [galHighSolOf_zero, galHighSolOf_zero, galHighSolOf_zero,
        ContinuousLinearMap.map_zero, ContinuousLinearMap.map_zero, sub_self, sub_zero]
    -- Residual forcing `G τ p := -(((csm₁ + cr₁) - (csm₂ + cr₂)) * (dxRaw (f₂_K τ) - dxRaw (f₂ τ)))`
    let f₂K : ℝ → ℝ × ℝ → ℝ := fun τ =>
      galSynth N K m (U₂ (Set.projIcc s₀ s_e hs τ))
    let G : ℝ → ℝ × ℝ → ℝ := fun τ p =>
      ((csm₂ τ p + cr₂ τ p) - (csm₁ τ p + cr₁ τ p)) * (dxRaw (f₂K τ) p - dxRaw (f₂ τ) p)
    have hdx_diff_ok : ∀ τ ∈ Icc s₀ s_e,
        PerXRaw (N : ℝ) (fun p => dxRaw (f₂K τ) p - dxRaw (f₂ τ) p) ∧
        ContinuousOn (fun p => dxRaw (f₂K τ) p - dxRaw (f₂ τ) p) (univ ×ˢ S.P.E) ∧
        HmLeRaw (N : ℝ) S.P.lo S.P.hi 5 (fun p => dxRaw (f₂K τ) p - dxRaw (f₂ τ) p)
          (Q ^ C_c2 * ((N : ℝ) / K) * A₂) := by
      intro τ hτ
      have hf2K_eq : f₂K τ = (if h : τ ∈ Icc s₀ s_e then galSynth N K m (U₂ ⟨τ, h⟩) else 0) := by
        dsimp only [f₂K]; rw [Set.projIcc_of_mem hs hτ]; simp only [hτ, ↓reduceDIte]
      have h1_per : PerXRaw (N : ℝ) (dxRaw (f₂K τ)) := fun p => by
        dsimp only [f₂K]; rw [dxRaw_galSynth hlo N K (by omega), dxRaw_galSynth hlo N K (by omega)]
        exact perXRaw_galSynth hN _ p
      have h2_per : PerXRaw (N : ℝ) (dxRaw (f₂ τ)) := fun p => by
        have hfn : (fun t => f₂ τ (t, p.2)) = fun t => f₂ τ (t + 2 * π * N, p.2) :=
          funext fun t => ((hcp2 τ hτ).2 (t, p.2)).symm
        unfold dxRaw
        rw [(deriv_comp_add_const (fun t => f₂ τ (t, p.2)) (2 * π * N) p.1).symm, ← hfn]
      have h1_c : ContinuousOn (dxRaw (f₂K τ)) (univ ×ˢ S.P.E) := by
        have heq : dxRaw (f₂K τ) = galSynth N K m (galDxCLM N K m (U₂ (Set.projIcc s₀ s_e hs τ))) :=
          funext fun p => dxRaw_galSynth hlo N K (by omega) _ p
        rw [heq]; exact continuousOn_galSynth hlo hlt N K (by omega) _
      obtain ⟨h2_c, h2_hm⟩ := hdx2_rate K hK τ hτ
      simp only [mul_one] at h2_hm
      refine ⟨fun p => by
          change dxRaw (f₂K τ) (p.1 + 2 * π * N, p.2) - dxRaw (f₂ τ) (p.1 + 2 * π * N, p.2) = _
          rw [h1_per p, h2_per p],
        h1_c.sub h2_c, ?_⟩
      have heq_f : (fun p => dxRaw (f₂K τ) p - dxRaw (f₂ τ) p) =
          fun q => dxRaw (fun q => if h : τ ∈ Icc s₀ s_e then
            galSynth N K m (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₂ hA2' hF₂_c hhm2' hF₂_m ⟨τ, h⟩) q
          else 0) q - dxRaw (f₂ τ) q := by
        funext q
        have hfn : f₂K τ = fun q => if h : τ ∈ Icc s₀ s_e then
            galSynth N K m (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₂ hA2' hF₂_c hhm2' hF₂_m ⟨τ, h⟩) q
          else 0 := by
          funext a; simp only [f₂K, U₂, hτ, ↓reduceDIte, Set.projIcc_of_mem hs hτ]
        rw [hfn]
      rw [heq_f]
      simpa only [mul_one] using hmLeRaw_mono_order (by omega : 5 ≤ m - 3) h2_hm
    have htr5_one : ∀ {csm cr : ℝ → ℝ × ℝ → ℝ}
        (hpt : RawPertOK S.P.lo S.P.hi N 5 (Icc s₀ s_e) (Q ^ (-P)) csm cr (fun _ _ _ => 0))
        {τ : ℝ} (hτ : τ ∈ Icc s₀ s_e) {h : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A),
        PerXRaw (N : ℝ) h → ContinuousOn h (univ ×ˢ S.P.E) → HmLeRaw (N : ℝ) S.P.lo S.P.hi 5 h A →
        HmLeRaw (N : ℝ) S.P.lo S.P.hi 5 (fun p => (csm τ p + cr τ p) * h p) (C_tr5 * A) := by
      intro csm cr hpt τ hτ h A hA hper hc hhm
      have hmeas_eq : cylMeas (N : ℝ) S.P.lo S.P.hi =
          volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
        rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
      have hh_int : IntegrableOn h (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume := by
        show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hhm.1
      have h1 := hmLeRaw_mul_cm hN1 hlo hlt hε0 hA (hpt.csm_per τ hτ) (hpt.csm_cd τ hτ) (hpt.csm_bd τ hτ) hh_int hhm
      have h2 := hmul5 N hN (cr τ) h (Q ^ (-P)) A hε0 hA (hpt.cr_per τ hτ) (hpt.cr_cont τ hτ) (hpt.cr_hm τ hτ) hper hc hhm
      have hsum := hmLeRaw_add hlo (by positivity) (by positivity)
        (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h1.1)
        (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h2.1) h1 h2
      have heq : (fun p => (csm τ p + cr τ p) * h p) = fun p => csm τ p * h p + cr τ p * h p := funext fun p => by ring
      rw [heq]
      refine hmLeRaw_mono_bound (by positivity) ?_ hsum
      have hrew : ((5 + 1 : ℕ) : ℝ) * (((5 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 5 * Q ^ (-P) * A + C_hm5 * Q ^ (-P) * A) =
          C_tr5 * Q ^ (-P) * A := by dsimp [C_tr5]; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hε_le1 hCtr5_pos.le).trans_eq (mul_one _)) hA
    have hG_hm : ∀ τ ∈ Icc s₀ s_e,
        HmLeRaw (N : ℝ) S.P.lo S.P.hi 5 (G τ) (((5 + 1 : ℕ) : ℝ) * (2 * C_tr5 * (Q ^ C_c2 * ((N : ℝ) / K) * A₂))) := by
      intro τ hτ
      have hmeas_eq : cylMeas (N : ℝ) S.P.lo S.P.hi =
          volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
        rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
      obtain ⟨hp, hc, hhm⟩ := hdx_diff_ok τ hτ
      have h1 := htr5_one (rawPertOK_zero_mono (by omega) hpt₂) hτ (by positivity) hp hc hhm
      have h2 := hmLeRaw_smul (-1 : ℝ) (by positivity) (htr5_one hpt₁_5 hτ (by positivity) hp hc hhm)
      rw [abs_neg, abs_one, one_mul] at h2
      have hsum := hmLeRaw_add hlo (by positivity) (by positivity)
        (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h1.1)
        (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h2.1) h1 h2
      have heq : G τ = fun p => (csm₂ τ p + cr₂ τ p) * (dxRaw (f₂K τ) p - dxRaw (f₂ τ) p) +
          (-1 : ℝ) * ((csm₁ τ p + cr₁ τ p) * (dxRaw (f₂K τ) p - dxRaw (f₂ τ) p)) := funext fun p => by dsimp [G]; ring
      rw [heq]
      exact hmLeRaw_mono_bound (by positivity) (by ring_nf; exact le_rfl) hsum
    have hG_cont : ∀ τ ∈ Icc s₀ s_e, ContinuousOn (G τ) (univ ×ˢ S.P.E) := fun τ hτ =>
      ((((hpt₂.csm_cd τ hτ).continuousOn).add (hpt₂.cr_cont τ hτ)).sub
        (((hpt₁.csm_cd τ hτ).continuousOn).add (hpt₁.cr_cont τ hτ))).mul (hdx_diff_ok τ hτ).2.1
    have hG_meas : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → AEStronglyMeasurable (fun τ => G τ p) (volume.restrict (Icc s₀ s_e)) := by
      intro p hp
      have hdxK_m : AEStronglyMeasurable (fun τ => dxRaw (f₂K τ) p) (volume.restrict (Icc s₀ s_e)) := by
        have hcont : Continuous (fun τ => galSynth_evalCLM hlo hlt N K (by omega : 1 ≤ m) p hp
            (galDxCLM N K m (U₂ (Set.projIcc s₀ s_e hs τ)))) :=
          (galSynth_evalCLM hlo hlt N K (by omega) p hp).continuous.comp
            ((galDxCLM N K m).continuous.comp (U₂.continuous.comp continuous_projIcc))
        exact hcont.aestronglyMeasurable.congr (Eventually.of_forall fun τ => by
          dsimp only
          rw [galSynth_evalCLM_apply hlo hlt N K (by omega : 1 ≤ m) p hp]
          exact (dxRaw_galSynth hlo N K (by omega) _ p).symm)
      have hdx2_m : AEStronglyMeasurable (fun τ => dxRaw (f₂ τ) p) (volume.restrict (Icc s₀ s_e)) := by
        -- Pointwise limit of `dxRaw (f₂K_M τ) p` as `M → ∞`!
        refine aestronglyMeasurable_of_tendsto_ae atTop
          (f := fun M τ => dxRaw (galSynth N (M + 2 * N) m
            (galHighSolOf ϱ hS (M + 2 * N) hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₂ hA2' hF₂_c hhm2' hF₂_m
              (Set.projIcc s₀ s_e hs τ))) p)
          (fun M => by
            have hcont : Continuous (fun τ => galSynth_evalCLM hlo hlt N (M + 2 * N) (by omega : 1 ≤ m) p hp
                (galDxCLM N (M + 2 * N) m (galHighSolOf ϱ hS (M + 2 * N) hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₂
                  hA2' hF₂_c hhm2' hF₂_m (Set.projIcc s₀ s_e hs τ)))) :=
              (galSynth_evalCLM hlo hlt N (M + 2 * N) (by omega) p hp).continuous.comp
                ((galDxCLM N (M + 2 * N) m).continuous.comp ((galHighSolOf _ _ _ _ _ _ _ _ _ _ _ _ _ _).continuous.comp
                  continuous_projIcc))
            exact hcont.aestronglyMeasurable.congr (Eventually.of_forall fun τ => by
              dsimp only
              rw [galSynth_evalCLM_apply hlo hlt N (M + 2 * N) (by omega : 1 ≤ m) p hp]
              exact (dxRaw_galSynth hlo N (M + 2 * N) (by omega) _ p).symm))
          ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
        have hdx_u := (happ2 hN hQ2 hP2 hs hlen hlam_anti hB_anti hlam_all hB_all hwt1_nn hwt1_mono hpt₂ hA₂
          hF₂_c hhm2' hF₂_m hlam_cont hB_cont hlam_pos hhm2' hA2').2.2.2.2.2.1
        dsimp only at hdx_u; rw [heq2] at hdx_u
        rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨M₀, hM₀⟩ := exists_nat_gt (C_02 * Q ^ C_c2 * (N : ℝ) * A₂ / δ)
        refine ⟨M₀, fun M hM => ?_⟩
        rw [Real.dist_eq]
        have h1 := hdx_u (M + 2 * N) (Nat.le_add_left _ _) τ hτ p ⟨mem_univ _, hp⟩
        simp only [mul_one, hτ, ↓reduceDIte] at h1
        rw [Set.projIcc_of_mem hs hτ]
        have hpos : (0 : ℝ) < (M + 2 * N : ℕ) := Nat.cast_pos.2 (by omega)
        have hrew : C_02 * Q ^ C_c2 * ((N : ℝ) / (M + 2 * N : ℕ)) * A₂ =
            (C_02 * Q ^ C_c2 * (N : ℝ) * A₂) / (M + 2 * N : ℕ) := by ring
        refine h1.trans_lt ?_
        rw [hrew, div_lt_iff₀ hpos]
        have hlt' : C_02 * Q ^ C_c2 * (N : ℝ) * A₂ / δ < (M + 2 * N : ℕ) :=
          lt_of_lt_of_le hM₀ (by exact_mod_cast (hM.trans (Nat.le_add_right M (2 * N))))
        have h2 := (div_lt_iff₀ hδ).1 hlt'; linarith
      exact ((((hpt₂.meas p hp).1.add (hpt₂.meas p hp).2.1).sub
        ((hpt₁.meas p hp).1.add (hpt₁.meas p hp).2.1))).mul (hdxK_m.sub hdx2_m)
    -- Show `D` satisfies the exact order-5 `(lam, B, csm₁, cr₁)` `K`-Galerkin ODE with forcing `G`!
    have hD_eq : ∀ t : Icc s₀ s_e,
        D t = ∫ τ in s₀..(t : ℝ),
          ((if h : 0 < lam τ then galFlatOp hS N K 5 hN h (B τ) else 0) (D (Set.projIcc s₀ s_e hs τ)) +
           galProj N K 5 (fun p => -((csm₁ τ p + cr₁ τ p) * dxRaw (galSynth N K 5 (D (Set.projIcc s₀ s_e hs τ))) p)) +
           galProj N K 5 (G τ)) := by
      intro t
      have hi1 := galHighRHS_intervalIntegrable hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₁ hA1' hF₁_c hhm1' hF₁_m U₁ t
      have hi2 := galHighRHS_intervalIntegrable hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₂ hA2' hF₂_c hhm2' hF₂_m U₂ t
      have hiΔ := galHighRHS_intervalIntegrable hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₁ hAΔ' hΔF_c hhmΔ' hΔF_m UΔ t
      have h1 := congrArg incl1 (galHighSolOf_eq ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₁ hA1' hF₁_c hhm1' hF₁_m t)
      have h2 := congrArg incl2 (galHighSolOf_eq ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₂ hA2' hF₂_c hhm2' hF₂_m t)
      have hΔ := congrArg incl1 (galHighSolOf_eq ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₁ hAΔ' hΔF_c hhmΔ' hΔF_m t)
      rw [← incl1.intervalIntegral_comp_comm hi1] at h1
      rw [← incl2.intervalIntegral_comp_comm hi2] at h2
      rw [← incl1.intervalIntegral_comp_comm hiΔ] at hΔ
      have hi1' : IntervalIntegrable _ volume s₀ (t : ℝ) := ⟨incl1.integrable_comp hi1.1, incl1.integrable_comp hi1.2⟩
      have hi2' : IntervalIntegrable _ volume s₀ (t : ℝ) := ⟨incl2.integrable_comp hi2.1, incl2.integrable_comp hi2.2⟩
      have hiΔ' : IntervalIntegrable _ volume s₀ (t : ℝ) := ⟨incl1.integrable_comp hiΔ.1, incl1.integrable_comp hiΔ.2⟩
      change incl1 (U₁ t) - incl2 (U₂ t) - incl1 (UΔ t) = _
      rw [h1, h2, hΔ, ← intervalIntegral.integral_sub hi1' hi2', ← intervalIntegral.integral_sub (hi1'.sub hi2') hiΔ']
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      have hτ_m : τ ∈ Icc s₀ s_e := by
        rw [Set.uIcc_of_le t.2.1] at hτ; exact ⟨hτ.1, hτ.2.trans t.2.2⟩
      have hlam_τ := hlam_pos τ hτ_m
      have hproj_τ : Set.projIcc s₀ s_e hs τ = ⟨τ, hτ_m⟩ := Set.projIcc_of_mem hs hτ_m
      -- Distribute `incl1`/`incl2` over `+` and rewrite `galFlatOp` + `galProj` to order `5`!
      rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_add,
        ContinuousLinearMap.map_add, ContinuousLinearMap.map_add,
        ContinuousLinearMap.map_add, ContinuousLinearMap.map_add]
      have hflat : ∀ {r' : ℕ} (hr' : 5 ≤ r') (W : GalH S.P.lo S.P.hi N K r'),
          galInclCLM hlo hlt N K hr' ((if h : 0 < lam τ then galFlatOp hS N K r' hN h (B τ) else 0) W) =
          (if h : 0 < lam τ then galFlatOp hS N K 5 hN h (B τ) else 0) (galInclCLM hlo hlt N K hr' W) := fun hr' W => by
        simp only [hlam_τ, ↓reduceDIte]; exact galFlatOp_inclCLM hS N K hN hr' hlam_τ (B τ) W
      rw [hflat (by omega) (U₁ _), hflat (by omega) (U₂ _), hflat (by omega) (UΔ _)]
      -- All `galProj` terms reduce to order `5` via `galInclCLM_galProj`!
      have hproj_incl : ∀ {r' : ℕ} (hr' : 5 ≤ r') {h : ℝ × ℝ → ℝ} {A : ℝ}, 0 ≤ A →
          ContinuousOn h (univ ×ˢ S.P.E) → HmLeRaw (N : ℝ) S.P.lo S.P.hi r' h A →
          galInclCLM hlo hlt N K hr' (galProj N K r' h) = galProj N K 5 h := fun {r'} hr' h A hA hc hhm => by
        funext n
        refine Prod.ext (H1D.eq_of_derivRep_zero_eq hlo hlt 5 fun y hy => ?_)
          (H1D.eq_of_derivRep_zero_eq hlo hlt 5 fun y hy => ?_)
        · change H1D.derivRep S.P.lo S.P.hi 5 (H1D.inclCLM hlo hlt hr' (galProj N K r' h n).1) 0 y = _
          rw [(H1D.inclCLM_derivRep hlo hlt hr' _ 0 (Nat.zero_le _)).2 (by omega) y hy,
            (galProj_derivRep_zero hlo hlt hN (by omega : 1 ≤ r') hA hc hhm n hy).1,
            (galProj_derivRep_zero hlo hlt hN (by omega : 1 ≤ 5) hA hc (hmLeRaw_mono_order hr' hhm) n hy).1]
        · change H1D.derivRep S.P.lo S.P.hi 5 (H1D.inclCLM hlo hlt hr' (galProj N K r' h n).2) 0 y = _
          rw [(H1D.inclCLM_derivRep hlo hlt hr' _ 0 (Nat.zero_le _)).2 (by omega) y hy,
            (galProj_derivRep_zero hlo hlt hN (by omega : 1 ≤ r') hA hc hhm n hy).2,
            (galProj_derivRep_zero hlo hlt hN (by omega : 1 ≤ 5) hA hc (hmLeRaw_mono_order hr' hhm) n hy).2]
      obtain ⟨At1, hAt1, _, htc1, hth1⟩ := galTransport_hmLeRaw hlo hlt hN (by omega) hpt₁ hτ_m (U₁ (Set.projIcc s₀ s_e hs τ))
      obtain ⟨At2, hAt2, _, htc2, hth2⟩ := galTransport_hmLeRaw hlo hlt hN (by omega) hpt₂ hτ_m (U₂ (Set.projIcc s₀ s_e hs τ))
      obtain ⟨AtΔ, hAtΔ, _, htcΔ, hthΔ⟩ := galTransport_hmLeRaw hlo hlt hN (by omega) hpt₁ hτ_m (UΔ (Set.projIcc s₀ s_e hs τ))
      rw [hproj_incl (by omega) hAt1 htc1 hth1, hproj_incl (by omega) hAt2 htc2 hth2, hproj_incl (by omega) hAtΔ htcΔ hthΔ,
        hproj_incl (by omega) hA1' (hF₁_c τ hτ_m) (hhm1' τ hτ_m),
        hproj_incl (by omega) hA2' (hF₂_c τ hτ_m) (hhm2' τ hτ_m),
        hproj_incl (by omega) hAΔ' (hΔF_c τ hτ_m) (hhmΔ' τ hτ_m)]
      -- Identify the `galFlatOp` linear combination and the `galProj 5` linear combination!
      have hfl_lin : (if h : 0 < lam τ then galFlatOp hS N K 5 hN h (B τ) else 0) (incl1 (U₁ (Set.projIcc s₀ s_e hs τ))) -
          (if h : 0 < lam τ then galFlatOp hS N K 5 hN h (B τ) else 0) (incl2 (U₂ (Set.projIcc s₀ s_e hs τ))) -
          (if h : 0 < lam τ then galFlatOp hS N K 5 hN h (B τ) else 0) (incl1 (UΔ (Set.projIcc s₀ s_e hs τ))) =
          (if h : 0 < lam τ then galFlatOp hS N K 5 hN h (B τ) else 0) (D (Set.projIcc s₀ s_e hs τ)) := by
        simp only [hlam_τ, ↓reduceDIte]
        rw [← ContinuousLinearMap.map_sub, ← ContinuousLinearMap.map_sub]; rfl
      -- Compare `galProj 5` terms pointwise via `galProj_derivRep_zero` (all are in `H^5`!)
      obtain ⟨AtD, hAtD, _, htcD, hthD⟩ := galTransport_hmLeRaw hlo hlt hN (by omega) hpt₁_5 hτ_m (D (Set.projIcc s₀ s_e hs τ))
      have hproj_eq :
          (galProj (lo := S.P.lo) (hi := S.P.hi) N K 5 (fun p => -((csm₁ τ p + cr₁ τ p) * dxRaw (galSynth N K (m - 1) (U₁ (Set.projIcc s₀ s_e hs τ))) p)) +
           galProj N K 5 (F₁ τ)) -
          (galProj N K 5 (fun p => -((csm₂ τ p + cr₂ τ p) * dxRaw (galSynth N K m (U₂ (Set.projIcc s₀ s_e hs τ))) p)) +
           galProj N K 5 (F₂ τ)) -
          (galProj N K 5 (fun p => -((csm₁ τ p + cr₁ τ p) * dxRaw (galSynth N K (m - 1) (UΔ (Set.projIcc s₀ s_e hs τ))) p)) +
           galProj N K 5 (ΔF τ)) =
          galProj N K 5 (fun p => -((csm₁ τ p + cr₁ τ p) * dxRaw (galSynth N K 5 (D (Set.projIcc s₀ s_e hs τ))) p)) +
          galProj N K 5 (G τ) := by
        -- Pointwise identity on `p.2 ∈ S.P.E`!
        have hdx_D : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
            dxRaw (galSynth N K 5 (D (Set.projIcc s₀ s_e hs τ))) p =
            dxRaw (galSynth N K (m - 1) (U₁ (Set.projIcc s₀ s_e hs τ))) p -
            dxRaw (galSynth N K m (U₂ (Set.projIcc s₀ s_e hs τ))) p -
            dxRaw (galSynth N K (m - 1) (UΔ (Set.projIcc s₀ s_e hs τ))) p := fun p _ => by
          rw [dxRaw_galSynth hlo N K (by omega), dxRaw_galSynth hlo N K (by omega),
            dxRaw_galSynth hlo N K (by omega), dxRaw_galSynth hlo N K (by omega)]
          change galSynth N K 5 (galDxCLM N K 5 (incl1 (U₁ _) - incl2 (U₂ _) - incl1 (UΔ _))) p = _
          rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_sub,
            galSynth_sub hlo hlt N K (by omega), galSynth_sub hlo hlt N K (by omega)]
          have hdx_inc : ∀ {r' : ℕ} (hr' : 5 ≤ r') (W : GalH S.P.lo S.P.hi N K r'),
              galSynth N K 5 (galDxCLM N K 5 (galInclCLM hlo hlt N K hr' W)) p =
              galSynth N K r' (galDxCLM N K r' W) p := fun {r'} hr' W => by
            rw [← dxRaw_galSynth hlo N K (by omega), ← dxRaw_galSynth hlo N K (by omega)]
            congr 1; exact funext fun a => galSynth_inclCLM hlo hlt N K (by omega) hr' W a
          rw [hdx_inc (by omega), hdx_inc (by omega), hdx_inc (by omega)]
        have hpt_id : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
            (-((csm₁ τ p + cr₁ τ p) * dxRaw (galSynth N K (m - 1) (U₁ (Set.projIcc s₀ s_e hs τ))) p) + F₁ τ p) -
            (-((csm₂ τ p + cr₂ τ p) * dxRaw (galSynth N K m (U₂ (Set.projIcc s₀ s_e hs τ))) p) + F₂ τ p) -
            (-((csm₁ τ p + cr₁ τ p) * dxRaw (galSynth N K (m - 1) (UΔ (Set.projIcc s₀ s_e hs τ))) p) + ΔF τ p) =
            -((csm₁ τ p + cr₁ τ p) * dxRaw (galSynth N K 5 (D (Set.projIcc s₀ s_e hs τ))) p) + G τ p := fun p hp => by
          rw [hdx_D p hp, hΔF_eq τ hτ_m p hp]; dsimp only [G, f₂K]; ring
        -- Compare Fourier modes directly via `galProj_derivRep_zero`!
        funext n
        have hc_eq : ∀ (f_a : ℝ × ℝ → ℝ) (A : ℝ), 0 ≤ A → ContinuousOn f_a (univ ×ˢ S.P.E) →
            HmLeRaw (N : ℝ) S.P.lo S.P.hi 5 f_a A → ∀ y ∈ S.P.E,
            H1D.derivRep S.P.lo S.P.hi 5 (galProj N K 5 f_a n).1 0 y = cylModeC N f_a n.1 y ∧
            H1D.derivRep S.P.lo S.P.hi 5 (galProj N K 5 f_a n).2 0 y = cylModeS N f_a n.1 y :=
          fun f_a A hA hc hhm y hy => galProj_derivRep_zero hlo hlt hN (by omega) hA hc hhm n hy
        refine Prod.ext (H1D.eq_of_derivRep_zero_eq hlo hlt 5 fun y hy => ?_)
          (H1D.eq_of_derivRep_zero_eq hlo hlt 5 fun y hy => ?_)
        · -- Cosine mode
          have hsub_rep : ∀ u v : H1D S.P.lo S.P.hi 5,
              H1D.derivRep S.P.lo S.P.hi 5 (u - v) 0 y =
              H1D.derivRep S.P.lo S.P.hi 5 u 0 y - H1D.derivRep S.P.lo S.P.hi 5 v 0 y := fun u v => by
            rw [sub_eq_add_neg, H1D.derivRep_add_pt hlo hlt 5 u (-v) (by omega) hy,
              show -v = (-1 : ℝ) • v by simp, H1D.derivRep_smul_pt hlo 5 (-1) v (by omega) hy]; ring
          simp only [Pi.sub_apply, Pi.add_apply, Prod.fst_sub, Prod.fst_add]
          rw [hsub_rep, hsub_rep, H1D.derivRep_add_pt hlo hlt 5 _ _ (by omega) hy,
            H1D.derivRep_add_pt hlo hlt 5 _ _ (by omega) hy, H1D.derivRep_add_pt hlo hlt 5 _ _ (by omega) hy,
            H1D.derivRep_add_pt hlo hlt 5 _ _ (by omega) hy,
            (hc_eq _ _ hAt1 htc1 (hmLeRaw_mono_order (by omega) hth1) y hy).1,
            (hc_eq _ _ hA1' (hF₁_c τ hτ_m) (hmLeRaw_mono_order (by omega) (hhm1' τ hτ_m)) y hy).1,
            (hc_eq _ _ hAt2 htc2 (hmLeRaw_mono_order (by omega) hth2) y hy).1,
            (hc_eq _ _ hA2' (hF₂_c τ hτ_m) (hmLeRaw_mono_order (by omega) (hhm2' τ hτ_m)) y hy).1,
            (hc_eq _ _ hAtΔ htcΔ (hmLeRaw_mono_order (by omega) hthΔ) y hy).1,
            (hc_eq _ _ hAΔ' (hΔF_c τ hτ_m) (hmLeRaw_mono_order (by omega) (hhmΔ' τ hτ_m)) y hy).1,
            (hc_eq _ _ hAtD htcD hthD y hy).1,
            (hc_eq _ _ (by positivity) (hG_cont τ hτ_m) (hG_hm τ hτ_m) y hy).1]
          have hint_c : ∀ g : ℝ × ℝ → ℝ, ContinuousOn g (univ ×ˢ S.P.E) →
              IntervalIntegrable (fun x => g (x, y) * cos ((n.1 : ℝ) * x / N)) volume 0 (2 * π * N) := fun g hg =>
            ((continuousOn_univ.1 (hg.comp (continuous_id.prodMk continuous_const).continuousOn
              fun _ _ => ⟨mem_univ _, hy⟩)).mul (by fun_prop)).intervalIntegrable 0 (2 * π * N)
          unfold cylModeC
          have hI1 := intervalIntegral.integral_add (hint_c _ htc1) (hint_c _ (hF₁_c τ hτ_m))
          have hI2 := intervalIntegral.integral_add (hint_c _ htc2) (hint_c _ (hF₂_c τ hτ_m))
          have hIΔ := intervalIntegral.integral_add (hint_c _ htcΔ) (hint_c _ (hΔF_c τ hτ_m))
          have hID := intervalIntegral.integral_add (hint_c _ htcD) (hint_c _ (hG_cont τ hτ_m))
          have hI12 := intervalIntegral.integral_sub ((hint_c _ htc1).add (hint_c _ (hF₁_c τ hτ_m)))
            ((hint_c _ htc2).add (hint_c _ (hF₂_c τ hτ_m)))
          have hI12Δ := intervalIntegral.integral_sub
            (((hint_c _ htc1).add (hint_c _ (hF₁_c τ hτ_m))).sub ((hint_c _ htc2).add (hint_c _ (hF₂_c τ hτ_m))))
            ((hint_c _ htcΔ).add (hint_c _ (hΔF_c τ hτ_m)))
          have heq_int : (∫ x in (0 : ℝ)..(2 * π * N),
              (((-((csm₁ τ (x, y) + cr₁ τ (x, y)) * dxRaw (galSynth N K (m - 1) (U₁ (Set.projIcc s₀ s_e hs τ))) (x, y)) * cos ((n.1 : ℝ) * x / N) +
                 F₁ τ (x, y) * cos ((n.1 : ℝ) * x / N)) -
                (-((csm₂ τ (x, y) + cr₂ τ (x, y)) * dxRaw (galSynth N K m (U₂ (Set.projIcc s₀ s_e hs τ))) (x, y)) * cos ((n.1 : ℝ) * x / N) +
                 F₂ τ (x, y) * cos ((n.1 : ℝ) * x / N))) -
               (-((csm₁ τ (x, y) + cr₁ τ (x, y)) * dxRaw (galSynth N K (m - 1) (UΔ (Set.projIcc s₀ s_e hs τ))) (x, y)) * cos ((n.1 : ℝ) * x / N) +
                ΔF τ (x, y) * cos ((n.1 : ℝ) * x / N)))) =
              ∫ x in (0 : ℝ)..(2 * π * N),
                (-((csm₁ τ (x, y) + cr₁ τ (x, y)) * dxRaw (galSynth N K 5 (D (Set.projIcc s₀ s_e hs τ))) (x, y)) * cos ((n.1 : ℝ) * x / N) +
                 G τ (x, y) * cos ((n.1 : ℝ) * x / N)) :=
            intervalIntegral.integral_congr fun x _ => by
              have hpt := hpt_id (x, y) hy
              have := congrArg (· * cos ((n.1 : ℝ) * x / N)) hpt; linarith
          rw [← mul_add, ← mul_add, ← mul_add, ← mul_add, ← mul_sub, ← mul_sub]
          congr 1
          rw [← hI1, ← hI2, ← hIΔ, ← hID, ← hI12, ← hI12Δ]
          exact heq_int
        · -- Sine mode (identical)
          have hsub_rep : ∀ u v : H1D S.P.lo S.P.hi 5,
              H1D.derivRep S.P.lo S.P.hi 5 (u - v) 0 y =
              H1D.derivRep S.P.lo S.P.hi 5 u 0 y - H1D.derivRep S.P.lo S.P.hi 5 v 0 y := fun u v => by
            rw [sub_eq_add_neg, H1D.derivRep_add_pt hlo hlt 5 u (-v) (by omega) hy,
              show -v = (-1 : ℝ) • v by simp, H1D.derivRep_smul_pt hlo 5 (-1) v (by omega) hy]; ring
          simp only [Pi.sub_apply, Pi.add_apply, Prod.snd_sub, Prod.snd_add]
          rw [hsub_rep, hsub_rep, H1D.derivRep_add_pt hlo hlt 5 _ _ (by omega) hy,
            H1D.derivRep_add_pt hlo hlt 5 _ _ (by omega) hy, H1D.derivRep_add_pt hlo hlt 5 _ _ (by omega) hy,
            H1D.derivRep_add_pt hlo hlt 5 _ _ (by omega) hy,
            (hc_eq _ _ hAt1 htc1 (hmLeRaw_mono_order (by omega) hth1) y hy).2,
            (hc_eq _ _ hA1' (hF₁_c τ hτ_m) (hmLeRaw_mono_order (by omega) (hhm1' τ hτ_m)) y hy).2,
            (hc_eq _ _ hAt2 htc2 (hmLeRaw_mono_order (by omega) hth2) y hy).2,
            (hc_eq _ _ hA2' (hF₂_c τ hτ_m) (hmLeRaw_mono_order (by omega) (hhm2' τ hτ_m)) y hy).2,
            (hc_eq _ _ hAtΔ htcΔ (hmLeRaw_mono_order (by omega) hthΔ) y hy).2,
            (hc_eq _ _ hAΔ' (hΔF_c τ hτ_m) (hmLeRaw_mono_order (by omega) (hhmΔ' τ hτ_m)) y hy).2,
            (hc_eq _ _ hAtD htcD hthD y hy).2,
            (hc_eq _ _ (by positivity) (hG_cont τ hτ_m) (hG_hm τ hτ_m) y hy).2]
          have hint_s : ∀ g : ℝ × ℝ → ℝ, ContinuousOn g (univ ×ˢ S.P.E) →
              IntervalIntegrable (fun x => g (x, y) * sin ((n.1 : ℝ) * x / N)) volume 0 (2 * π * N) := fun g hg =>
            ((continuousOn_univ.1 (hg.comp (continuous_id.prodMk continuous_const).continuousOn
              fun _ _ => ⟨mem_univ _, hy⟩)).mul (by fun_prop)).intervalIntegrable 0 (2 * π * N)
          unfold cylModeS
          have hI1 := intervalIntegral.integral_add (hint_s _ htc1) (hint_s _ (hF₁_c τ hτ_m))
          have hI2 := intervalIntegral.integral_add (hint_s _ htc2) (hint_s _ (hF₂_c τ hτ_m))
          have hIΔ := intervalIntegral.integral_add (hint_s _ htcΔ) (hint_s _ (hΔF_c τ hτ_m))
          have hID := intervalIntegral.integral_add (hint_s _ htcD) (hint_s _ (hG_cont τ hτ_m))
          have hI12 := intervalIntegral.integral_sub ((hint_s _ htc1).add (hint_s _ (hF₁_c τ hτ_m)))
            ((hint_s _ htc2).add (hint_s _ (hF₂_c τ hτ_m)))
          have hI12Δ := intervalIntegral.integral_sub
            (((hint_s _ htc1).add (hint_s _ (hF₁_c τ hτ_m))).sub ((hint_s _ htc2).add (hint_s _ (hF₂_c τ hτ_m))))
            ((hint_s _ htcΔ).add (hint_s _ (hΔF_c τ hτ_m)))
          have heq_int : (∫ x in (0 : ℝ)..(2 * π * N),
              (((-((csm₁ τ (x, y) + cr₁ τ (x, y)) * dxRaw (galSynth N K (m - 1) (U₁ (Set.projIcc s₀ s_e hs τ))) (x, y)) * sin ((n.1 : ℝ) * x / N) +
                 F₁ τ (x, y) * sin ((n.1 : ℝ) * x / N)) -
                (-((csm₂ τ (x, y) + cr₂ τ (x, y)) * dxRaw (galSynth N K m (U₂ (Set.projIcc s₀ s_e hs τ))) (x, y)) * sin ((n.1 : ℝ) * x / N) +
                 F₂ τ (x, y) * sin ((n.1 : ℝ) * x / N))) -
               (-((csm₁ τ (x, y) + cr₁ τ (x, y)) * dxRaw (galSynth N K (m - 1) (UΔ (Set.projIcc s₀ s_e hs τ))) (x, y)) * sin ((n.1 : ℝ) * x / N) +
                ΔF τ (x, y) * sin ((n.1 : ℝ) * x / N)))) =
              ∫ x in (0 : ℝ)..(2 * π * N),
                (-((csm₁ τ (x, y) + cr₁ τ (x, y)) * dxRaw (galSynth N K 5 (D (Set.projIcc s₀ s_e hs τ))) (x, y)) * sin ((n.1 : ℝ) * x / N) +
                 G τ (x, y) * sin ((n.1 : ℝ) * x / N)) :=
            intervalIntegral.integral_congr fun x _ => by
              have hpt := hpt_id (x, y) hy
              have := congrArg (· * sin ((n.1 : ℝ) * x / N)) hpt; linarith
          rw [← mul_add, ← mul_add, ← mul_add, ← mul_add, ← mul_sub, ← mul_sub]
          congr 1
          rw [← hI1, ← hI2, ← hIΔ, ← hID, ← hI12, ← hI12Δ]
          exact heq_int
      calc _ = ((if h : 0 < lam τ then galFlatOp hS N K 5 hN h (B τ) else 0) (incl1 (U₁ (Set.projIcc s₀ s_e hs τ))) -
                (if h : 0 < lam τ then galFlatOp hS N K 5 hN h (B τ) else 0) (incl2 (U₂ (Set.projIcc s₀ s_e hs τ))) -
                (if h : 0 < lam τ then galFlatOp hS N K 5 hN h (B τ) else 0) (incl1 (UΔ (Set.projIcc s₀ s_e hs τ)))) +
               ((galProj N K 5 (fun p => -((csm₁ τ p + cr₁ τ p) * dxRaw (galSynth N K (m - 1) (U₁ (Set.projIcc s₀ s_e hs τ))) p)) +
                 galProj N K 5 (F₁ τ)) -
                (galProj N K 5 (fun p => -((csm₂ τ p + cr₂ τ p) * dxRaw (galSynth N K m (U₂ (Set.projIcc s₀ s_e hs τ))) p)) +
                 galProj N K 5 (F₂ τ)) -
                (galProj N K 5 (fun p => -((csm₁ τ p + cr₁ τ p) * dxRaw (galSynth N K (m - 1) (UΔ (Set.projIcc s₀ s_e hs τ))) p)) +
                 galProj N K 5 (ΔF τ))) := by abel
        _ = _ := by rw [hfl_lin, hproj_eq, add_assoc]
    -- Apply `galHighSol_weighted_bound` at order `5`!
    have hAG_nn : 0 ≤ ((5 + 1 : ℕ) : ℝ) * (2 * C_tr5 * (Q ^ C_c2 * ((N : ℝ) / K) * A₂)) := by positivity
    have hD_bd := hwb5 hN hQ5 hP5 hs hlen hlam_cont hB_cont hlam_anti hB_anti hlam_all hB_all hwt1_nn hwt1_mono
      hpt₁_5 hAG_nn hG_cont (fun τ hτ => by simpa only [mul_one] using hG_hm τ hτ) hG_meas D hD0 hD_eq s hs_m
    simp only [mul_one] at hD_bd
    have hsyn_D : galSynth N K (m - 1) (U₁ ⟨s, hs_m⟩) q - galSynth N K m (U₂ ⟨s, hs_m⟩) q -
        galSynth N K (m - 1) (UΔ ⟨s, hs_m⟩) q = galSynth N K 5 (D ⟨s, hs_m⟩) q := by
      change _ = galSynth N K 5 (incl1 (U₁ ⟨s, hs_m⟩) - incl2 (U₂ ⟨s, hs_m⟩) - incl1 (UΔ ⟨s, hs_m⟩)) q
      rw [galSynth_sub hlo hlt N K (by omega), galSynth_sub hlo hlt N K (by omega),
        galSynth_inclCLM hlo hlt N K (by omega) (show 5 ≤ m - 1 by omega),
        galSynth_inclCLM hlo hlt N K (by omega) (show 5 ≤ m by omega),
        galSynth_inclCLM hlo hlt N K (by omega) (show 5 ≤ m - 1 by omega)]
    rw [hsyn_D]
    exact hC0 hN (by positivity) (perXRaw_galSynth hN _) (continuousOn_galSynth hlo hlt N K (by omega) _)
      (hmLeRaw_mono_order (by omega : 2 ≤ 5) (hmLeRaw_mono_bound (Real.sqrt_nonneg _) hD_bd
        (hmLeRaw_galSynth_galNormSq hlo hlt hN (by omega) _))) q ⟨mem_univ _, hq⟩
  -- Pass `K → ∞`!
  have hlim_sub : Tendsto (fun K : ℕ =>
      (if h : s ∈ Icc s₀ s_e then
        galSynth N K (m - 1) (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₁ hA1' hF₁_c hhm1' hF₁_m ⟨s, h⟩) q
      else 0) -
      (if h : s ∈ Icc s₀ s_e then
        galSynth N K m (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₂ hA2' hF₂_c hhm2' hF₂_m ⟨s, h⟩) q
      else 0) -
      (if h : s ∈ Icc s₀ s_e then
        galSynth N K (m - 1) (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₁ hAΔ' hΔF_c hhmΔ' hΔF_m ⟨s, h⟩) q
      else 0)) atTop (𝓝 (earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₁ hA₁ hF₁_c hF₁_hm hF₁_m s q -
        f₂ s q - earlyHighSol ϱ hS hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₁ hAΔ hΔF_c hΔF_hm hΔF_m s q)) :=
    (hlim1.sub hlim2).sub hlimΔ
  have hlim_zero : Tendsto (fun K : ℕ =>
      (if h : s ∈ Icc s₀ s_e then
        galSynth N K (m - 1) (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₁ hA1' hF₁_c hhm1' hF₁_m ⟨s, h⟩) q
      else 0) -
      (if h : s ∈ Icc s₀ s_e then
        galSynth N K m (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₂ hA2' hF₂_c hhm2' hF₂_m ⟨s, h⟩) q
      else 0) -
      (if h : s ∈ Icc s₀ s_e then
        galSynth N K (m - 1) (galHighSolOf ϱ hS K hN (by omega) hs hlam_cont hB_cont hlam_pos hpt₁ hAΔ' hΔF_c hhmΔ' hΔF_m ⟨s, h⟩) q
      else 0)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set M_r : ℝ := C_0 * (Q ^ C_E5 * (((5 + 1 : ℕ) : ℝ) * (2 * C_tr5 * (Q ^ C_c2 * (N : ℝ) * A₂))))
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max (2 * (N : ℝ)) (M_r / δ))
    refine ⟨max (2 * N) K₀, fun K hK => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hK2N : 2 * N ≤ K := (le_max_left _ _).trans hK
    have hK0 : K₀ ≤ K := (le_max_right _ _).trans hK
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
    refine (hrate_K K hK2N).trans_lt ?_
    have hrew : C_0 * (Q ^ C_E5 * (((5 + 1 : ℕ) : ℝ) * (2 * C_tr5 * (Q ^ C_c2 * ((N : ℝ) / K) * A₂)))) =
        M_r / (K : ℝ) := by dsimp [M_r]; ring
    rw [hrew, div_lt_iff₀ hKpos]
    have h1 : M_r / δ < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hK₀ (Nat.cast_le.2 hK0))
    have h2 := (div_lt_iff₀ hδ).1 h1; linarith
  have hzero := tendsto_nhds_unique hlim_sub hlim_zero
  linarith

/-! ### Section 3: Uniform `H^r` Sequential Continuity on Rescaled `[0, 1]` (`sqg.tex` l.2204) -/

private lemma timeIRaw_mem_Icc {s₀ s_e t : ℝ} (hs : s₀ ≤ s_e) (ht : t ∈ Icc (0 : ℝ) 1) :
    timeIRaw s₀ s_e t ∈ Icc s₀ s_e := by
  dsimp only [timeIRaw]
  exact ⟨by nlinarith [ht.1, hs], by nlinarith [ht.2, hs]⟩

private lemma algebra_3_sq_le {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) :
    3 * (a ^ 2 + b ^ 2 + 3 * (c ^ 2 + d ^ 2)) ≤ (3 * (a + b + c + d + e)) ^ 2 := by
  nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg ha hd, mul_nonneg ha he,
    mul_nonneg hb hc, mul_nonneg hb hd, mul_nonneg hb he, mul_nonneg hc hd,
    mul_nonneg hc he, mul_nonneg hd he, sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e]

/-- Helper for `earlyHighSol_unifHmTendsto`: single-`K` rescaled Galerkin difference bound
in `HmLeRaw r` on `[s₀', s_e]` vs `[s₀, s_e]`. -/
private lemma earlyHighSol_unifHmTendsto_galK (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {r N K : ℕ} (hr : 6 ≤ r) (hN : 1 ≤ N)
    {C_lam_pow C_B_pow C_hm C_fl_diff C_fl_op C_E Q P s₀ s₀' s_e lam_min M_U AF δ ε : ℝ}
    (hQpos : 0 < Q) (hε_le1 : Q ^ (-P) ≤ 1)
    (hChm_pos : 0 < C_hm) (hCfldiff_pos : 0 < C_fl_diff) (hCflop_pos : 0 < C_fl_op)
    (hlam_min_pos : 0 < lam_min) (hMU_nn : 0 ≤ M_U) (hAF : 0 ≤ AF) (hδ_pos : 0 < δ)
    (hs_lt : s₀ < s_e) (hs'_lt : s₀' < s_e)
    (hcr_diff : |1 - (s_e - s₀) / (s_e - s₀')| ≤ δ)
    {lam B lam' B' : ℝ → ℝ}
    {csm_f cr_f F_f csm'_f cr'_f F'_f : ℝ → ℝ × ℝ → ℝ}
    (hlam_cont : ContinuousOn lam (Icc s₀ s_e)) (hB_cont : ContinuousOn B (Icc s₀ s_e))
    (hlam_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s)
    (hlam_all : ∀ s ∈ Icc s₀ s_e, 0 < lam s ∧ 5 / 4 * S.lamC ≤ 3 / 2 * lam s ∧ lam s ≤ Q ^ C_lam_pow)
    (hB_all : ∀ s ∈ Icc s₀ s_e, 0 ≤ B s ∧ B s ≤ Q ^ C_B_pow)
    (hlam_ge : ∀ s ∈ Icc s₀ s_e, lam_min ≤ lam s)
    (hlam'_cont : ContinuousOn lam' (Icc s₀' s_e)) (hB'_cont : ContinuousOn B' (Icc s₀' s_e))
    (hlam'_pos : ∀ s ∈ Icc s₀' s_e, 0 < lam' s)
    (hB'_all : ∀ s ∈ Icc s₀' s_e, 0 ≤ B' s ∧ B' s ≤ Q ^ C_B_pow)
    (hlam'_ge : ∀ s ∈ Icc s₀' s_e, lam_min ≤ lam' s)
    (hpt : RawPertOK S.P.lo S.P.hi N (r + 1) (Icc s₀ s_e) (Q ^ (-P)) csm_f cr_f (fun _ _ _ => 0))
    (hpt_r : RawPertOK S.P.lo S.P.hi N r (Icc s₀ s_e) (Q ^ (-P)) csm_f cr_f (fun _ _ _ => 0))
    (hpt' : RawPertOK S.P.lo S.P.hi N r (Icc s₀' s_e) (Q ^ (-P)) csm'_f cr'_f (fun _ _ _ => 0))
    (hF_cont : ∀ s ∈ Icc s₀ s_e, ContinuousOn (F_f s) (univ ×ˢ S.P.E))
    (hF_hm1 : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi (r + 1) (F_f s) AF)
    (hF_hm : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F_f s) AF)
    (hF_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F_f s q) (volume.restrict (Icc s₀ s_e)))
    (hF'_cont : ∀ s ∈ Icc s₀' s_e, ContinuousOn (F'_f s) (univ ×ˢ S.P.E))
    (hF'_hm : ∀ s ∈ Icc s₀' s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F'_f s) AF)
    (hF'_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F'_f s q) (volume.restrict (Icc s₀' s_e)))
    (hcoeff_δ : ∀ t ∈ Icc (0 : ℝ) 1,
      |lam' (timeIRaw s₀' s_e t) - lam (timeIRaw s₀ s_e t)| ≤ δ ∧
      |B' (timeIRaw s₀' s_e t) - B (timeIRaw s₀ s_e t)| ≤ δ)
    (hpert_δ : ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ k ≤ r, ∀ q ∈ (univ : Set ℝ) ×ˢ S.P.E,
        ‖iteratedFDerivWithin ℝ k (fun p => csm'_f (timeIRaw s₀' s_e t) p - csm_f (timeIRaw s₀ s_e t) p)
          (univ ×ˢ S.P.E) q‖ ≤ δ) ∧
      HmLeRaw (N : ℝ) S.P.lo S.P.hi r (fun p => cr'_f (timeIRaw s₀' s_e t) p - cr_f (timeIRaw s₀ s_e t) p) δ)
    (hF_δ : ∀ t ∈ Icc (0 : ℝ) 1,
      HmLeRaw (N : ℝ) S.P.lo S.P.hi r (fun p => F'_f (timeIRaw s₀' s_e t) p - F_f (timeIRaw s₀ s_e t) p) δ)
    (hmul_hm : ∀ (f g : ℝ × ℝ → ℝ) (Af Ag : ℝ), 0 ≤ Af → 0 ≤ Ag →
      PerXRaw (N : ℝ) f → ContinuousOn f (univ ×ˢ S.P.E) → HmLeRaw (N : ℝ) S.P.lo S.P.hi r f Af →
      PerXRaw (N : ℝ) g → ContinuousOn g (univ ×ˢ S.P.E) → HmLeRaw (N : ℝ) S.P.lo S.P.hi r g Ag →
      HmLeRaw (N : ℝ) S.P.lo S.P.hi r (fun p => f p * g p) (C_hm * Af * Ag))
    (hfl_diff : ∀ {lam₁ lam₂ B₁ B₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
      (U : GalH S.P.lo S.P.hi N K (r + 1)),
      galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r
        (galInclCLM hS.strip.lo_pos hS.strip.lo_lt_hi N K (Nat.sub_le (r + 1) 1)
          (galFlatOp hS N K (r + 1) hN hlam₁ B₁ U - galFlatOp hS N K (r + 1) hN hlam₂ B₂ U)) ≤
      C_fl_diff * (|lam₁ - lam₂| * (1 + |B₁|) + lam₂ * |B₁ - B₂| + |log (lam₁ / lam₂)|) ^ 2 *
        galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K (r + 1) U)
    (hfl_op : ∀ {lam₁ B₁ : ℝ} (hlam₁ : 0 < lam₁), 0 ≤ B₁ → ∀ (U : GalH S.P.lo S.P.hi N K (r + 1)),
      galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r
        (galInclCLM hS.strip.lo_pos hS.strip.lo_lt_hi N K (Nat.sub_le (r + 1) 1)
          (galFlatOp hS N K (r + 1) hN hlam₁ B₁ U)) ≤
      C_fl_op * ((lam₁ + 1) * (1 + B₁)) ^ 2 *
        galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K (r + 1) U)
    (hU1_bd : ∀ u (hu : u ∈ Icc s₀ s_e),
      √(galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K (r + 1)
        (galHighSolOf ϱ hS K hN (by omega : 3 ≤ r + 1) hs_lt.le hlam_cont hB_cont hlam_pos
          hpt hAF hF_cont hF_hm1 hF_meas ⟨u, hu⟩)) ≤ M_U)
    (hwb_n : ∀ {G : ℝ → ℝ × ℝ → ℝ} {AG : ℝ}, 0 ≤ AG →
      (∀ σ ∈ Icc s₀' s_e, ContinuousOn (G σ) (univ ×ˢ S.P.E)) →
      (∀ σ ∈ Icc s₀' s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (G σ) AG) →
      (∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun σ => G σ q) (volume.restrict (Icc s₀' s_e))) →
      ∀ (W : C(Icc s₀' s_e, GalH S.P.lo S.P.hi N K r)),
        W ⟨s₀', left_mem_Icc.2 hs'_lt.le⟩ = 0 →
        (∀ t : Icc s₀' s_e, W t = ∫ σ in s₀'..(t : ℝ),
          ((if h : 0 < lam' σ then galFlatOp hS N K r hN h (B' σ) else 0) (W (Set.projIcc s₀' s_e hs'_lt.le σ)) +
           galProj N K r (fun p => -((csm'_f σ p + cr'_f σ p) * dxRaw (galSynth N K r (W (Set.projIcc s₀' s_e hs'_lt.le σ))) p)) +
           galProj N K r (G σ))) →
        ∀ s (hs_m : s ∈ Icc s₀' s_e),
          √(galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r (W ⟨s, hs_m⟩)) ≤ Q ^ C_E * AG)
    (hδ_eps : Q ^ C_E * (3 * (
      √C_fl_diff * ((1 + Q ^ C_B_pow) + Q ^ C_lam_pow + lam_min⁻¹) * M_U +
      √C_fl_op * ((Q ^ C_lam_pow + 1) * (1 + Q ^ C_B_pow)) * M_U +
      ((r + 1 : ℕ) : ℝ) ^ 3 * ((2 : ℝ) ^ r + C_hm) * (2 * M_U) +
      ((r + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * (1 + AF) + 1)) * δ ≤ ε)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (ht'_m : timeIRaw s₀' s_e τ ∈ Icc s₀' s_e) (ht_m : timeIRaw s₀ s_e τ ∈ Icc s₀ s_e) :
    HmLeRaw (N : ℝ) S.P.lo S.P.hi r
      (fun p =>
        galSynth N K r (galHighSolOf ϱ hS K hN (by omega) hs'_lt.le hlam'_cont hB'_cont hlam'_pos
          hpt' hAF hF'_cont hF'_hm hF'_meas ⟨timeIRaw s₀' s_e τ, ht'_m⟩) p -
        galSynth N K r (galHighSolOf ϱ hS K hN (by omega) hs_lt.le hlam_cont hB_cont hlam_pos
          hpt_r hAF hF_cont hF_hm hF_meas ⟨timeIRaw s₀ s_e τ, ht_m⟩) p) ε := by
  have hlo : 0 < S.P.lo := hS.strip.lo_pos
  have hlt : S.P.lo < S.P.hi := hS.strip.lo_lt_hi
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hε0 : 0 ≤ Q ^ (-P) := (Real.rpow_pos_of_pos hQpos (-P)).le
  set L : ℝ := s_e - s₀
  have hL_pos : 0 < L := sub_pos.2 hs_lt
  set L_n : ℝ := s_e - s₀'
  have hLn_pos : 0 < L_n := sub_pos.2 hs'_lt
  set c_r : ℝ := L / L_n
  have hcr_pos : 0 < c_r := div_pos hL_pos hLn_pos
  have hLn_ne : s_e - s₀' ≠ 0 := hLn_pos.ne'
  set C_1 : ℝ := √C_fl_diff * ((1 + Q ^ C_B_pow) + Q ^ C_lam_pow + lam_min⁻¹) * M_U
  set C_2 : ℝ := √C_fl_op * ((Q ^ C_lam_pow + 1) * (1 + Q ^ C_B_pow)) * M_U
  set C_3 : ℝ := ((r + 1 : ℕ) : ℝ) ^ 3 * ((2 : ℝ) ^ r + C_hm) * (2 * M_U)
  set C_4 : ℝ := ((r + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * (1 + AF)
  set C_tot : ℝ := 3 * (C_1 + C_2 + C_3 + C_4 + 1)
  have hCtot_pos : 0 < C_tot := by dsimp [C_tot, C_1, C_2, C_3, C_4]; positivity
  let φ : ℝ → ℝ := fun σ => c_r * σ + (s₀ - c_r * s₀')
  have hφ_timeI : ∀ t ∈ Icc (0 : ℝ) 1, φ (timeIRaw s₀' s_e t) = timeIRaw s₀ s_e t := fun t _ => by
    dsimp only [φ, timeIRaw, c_r, L, L_n]; field_simp [hLn_ne]; ring
  have hφ_s0 : φ s₀' = s₀ := by dsimp only [φ]; ring
  have hφ_mem : ∀ σ ∈ Icc s₀' s_e, φ σ ∈ Icc s₀ s_e := fun σ hσ => by
    have ht_mem : (σ - s₀') / L_n ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 hσ.1) hLn_pos.le, (div_le_one hLn_pos).2 (by dsimp [L_n]; linarith [hσ.2])⟩
    have hσ_eq : σ = timeIRaw s₀' s_e ((σ - s₀') / L_n) := by
      dsimp only [timeIRaw, L_n]; field_simp [hLn_ne]; ring
    have hφ_eq : φ σ = timeIRaw s₀ s_e ((σ - s₀') / L_n) := by
      conv_lhs => rw [hσ_eq]
      exact hφ_timeI _ ht_mem
    rw [hφ_eq]; exact timeIRaw_mem_Icc hs_lt.le ht_mem
  set Un := galHighSolOf ϱ hS K hN (by omega : 3 ≤ r) hs'_lt.le hlam'_cont hB'_cont hlam'_pos
    hpt' hAF hF'_cont hF'_hm hF'_meas
  set U1 := galHighSolOf ϱ hS K hN (by omega : 3 ≤ r + 1) hs_lt.le hlam_cont hB_cont hlam_pos
    hpt hAF hF_cont hF_hm1 hF_meas
  set Ur := galHighSolOf ϱ hS K hN (by omega : 3 ≤ r) hs_lt.le hlam_cont hB_cont hlam_pos
    hpt_r hAF hF_cont hF_hm hF_meas
  have hUr_incl : ∀ t : Icc s₀ s_e, Ur t = galInclCLM hlo hlt N K (Nat.le_succ r) (U1 t) := fun t =>
    (galHighSolOf_inclCLM ϱ hS K hN (by omega) (Nat.le_succ r) hs_lt.le hlam_cont hB_cont hlam_pos hpt
      hAF hF_cont hF_hm1 hF_meas t).symm
  let φSub : Icc s₀' s_e → Icc s₀ s_e := fun t => ⟨φ t.1, hφ_mem t.1 t.2⟩
  have hφSub_cont : Continuous φSub :=
    Continuous.subtype_mk ((continuous_const.mul continuous_subtypeVal).add continuous_const) _
  let W : C(Icc s₀' s_e, GalH S.P.lo S.P.hi N K r) :=
    ⟨fun t => Un t - Ur (φSub t), Un.continuous.sub (Ur.continuous.comp hφSub_cont)⟩
  have hW0 : W ⟨s₀', left_mem_Icc.2 hs'_lt.le⟩ = 0 := by
    change Un ⟨s₀', _⟩ - Ur ⟨φ s₀', _⟩ = 0
    have hφ0 : (⟨φ s₀', hφ_mem s₀' (left_mem_Icc.2 hs'_lt.le)⟩ : Icc s₀ s_e) =
        ⟨s₀, left_mem_Icc.2 hs_lt.le⟩ := Subtype.ext hφ_s0
    rw [hφ0, galHighSolOf_zero, galHighSolOf_zero, sub_self]
  let G_gal : ℝ → GalH S.P.lo S.P.hi N K r := fun σ =>
    if hσ : σ ∈ Icc s₀' s_e then
      let u := φ σ
      let hu := hφ_mem σ hσ
      let V_u := Ur ⟨u, hu⟩
      (galFlatOp hS N K r hN (hlam'_pos σ hσ) (B' σ) V_u -
        galFlatOp hS N K r hN (hlam_pos u hu) (B u) V_u) +
      (1 - c_r) • galFlatOp hS N K r hN (hlam_pos u hu) (B u) V_u +
      (galProj N K r (fun p => -((csm'_f σ p + cr'_f σ p) * dxRaw (galSynth N K r V_u) p)) -
        c_r • galProj N K r (fun p => -((csm_f u p + cr_f u p) * dxRaw (galSynth N K r V_u) p))) +
      (galProj N K r (F'_f σ) - c_r • galProj N K r (F_f u))
    else 0
  let g_res : ℝ → ℝ × ℝ → ℝ := fun σ => galSynth N K r (G_gal σ)
  have hG_norm : ∀ σ ∈ Icc s₀' s_e, √(galNormSq hlo hlt N K r (G_gal σ)) ≤ C_tot * δ := by
    intro σ hσ
    have ht_mem : (σ - s₀') / L_n ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 hσ.1) hLn_pos.le, (div_le_one hLn_pos).2 (by dsimp [L_n]; linarith [hσ.2])⟩
    have hσ_t : σ = timeIRaw s₀' s_e ((σ - s₀') / L_n) := by
      dsimp only [timeIRaw, L_n]; field_simp [hLn_ne]; ring
    set u := φ σ
    have hu : u ∈ Icc s₀ s_e := hφ_mem σ hσ
    have hu_t : u = timeIRaw s₀ s_e ((σ - s₀') / L_n) := by
      dsimp only [u]; conv_lhs => rw [hσ_t]; exact hφ_timeI _ ht_mem
    have hcoeff_σ := hcoeff_δ ((σ - s₀') / L_n) ht_mem
    have hpert_σ := hpert_δ ((σ - s₀') / L_n) ht_mem
    have hF_σ := hF_δ ((σ - s₀') / L_n) ht_mem
    rw [← hσ_t, ← hu_t] at hcoeff_σ hpert_σ hF_σ
    set V_u := Ur ⟨u, hu⟩
    have hVu_eq : V_u = galInclCLM hlo hlt N K (Nat.le_succ r) (U1 ⟨u, hu⟩) := hUr_incl ⟨u, hu⟩
    have hU1_u := hU1_bd u hu
    -- Term 1
    set T1 := galFlatOp hS N K r hN (hlam'_pos σ hσ) (B' σ) V_u -
      galFlatOp hS N K r hN (hlam_pos u hu) (B u) V_u
    have hT1 : √(galNormSq hlo hlt N K r T1) ≤ C_1 * δ := by
      have hrew : T1 = galInclCLM hlo hlt N K (Nat.sub_le (r + 1) 1)
          (galFlatOp hS N K (r + 1) hN (hlam'_pos σ hσ) (B' σ) (U1 ⟨u, hu⟩) -
           galFlatOp hS N K (r + 1) hN (hlam_pos u hu) (B u) (U1 ⟨u, hu⟩)) := by
        rw [ContinuousLinearMap.map_sub, galFlatOp_inclCLM hS N K hN (Nat.sub_le (r + 1) 1),
          galFlatOp_inclCLM hS N K hN (Nat.sub_le (r + 1) 1)]
        dsimp only [T1]
        rw [hVu_eq]
        rfl
      have h1 := hfl_diff (hlam'_pos σ hσ) (hlam_pos u hu) (B₁ := B' σ) (B₂ := B u) (U1 ⟨u, hu⟩)
      rw [← hrew] at h1
      have hlog_le : |log (lam' σ / lam u)| ≤ lam_min⁻¹ * δ := by
        have hln := hlam'_ge σ hσ
        have hlu := hlam_ge u hu
        rcases le_total (lam u) (lam' σ) with hle | hle
        · have hge1 : 1 ≤ lam' σ / lam u := (one_le_div (hlam_pos u hu)).2 hle
          rw [abs_of_nonneg (log_nonneg hge1)]
          have hle_sub := Real.log_le_sub_one_of_pos (div_pos (hlam'_pos σ hσ) (hlam_pos u hu))
          have hdiv : lam' σ / lam u - 1 = (lam' σ - lam u) / lam u := by field_simp [(hlam_pos u hu).ne']
          rw [hdiv] at hle_sub
          calc log (lam' σ / lam u) ≤ (lam' σ - lam u) / lam u := hle_sub
            _ = |lam' σ - lam u| / lam u := by rw [abs_of_nonneg (sub_nonneg.2 hle)]
            _ ≤ δ / lam_min := div_le_div₀ hδ_pos.le hcoeff_σ.1 hlam_min_pos hlu
            _ = lam_min⁻¹ * δ := by ring
        · have hge1 : 1 ≤ lam u / lam' σ := (one_le_div (hlam'_pos σ hσ)).2 hle
          have habs : |log (lam' σ / lam u)| = log (lam u / lam' σ) := by
            rw [show lam' σ / lam u = (lam u / lam' σ)⁻¹ by rw [inv_div], log_inv, abs_neg, abs_of_nonneg (log_nonneg hge1)]
          rw [habs]
          have hle_sub := Real.log_le_sub_one_of_pos (div_pos (hlam_pos u hu) (hlam'_pos σ hσ))
          have hdiv : lam u / lam' σ - 1 = (lam u - lam' σ) / lam' σ := by field_simp [(hlam'_pos σ hσ).ne']
          rw [hdiv] at hle_sub
          calc log (lam u / lam' σ) ≤ (lam u - lam' σ) / lam' σ := hle_sub
            _ = |lam' σ - lam u| / lam' σ := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
            _ ≤ δ / lam_min := div_le_div₀ hδ_pos.le hcoeff_σ.1 hlam_min_pos hln
            _ = lam_min⁻¹ * δ := by ring
      have hΔ_le : |lam' σ - lam u| * (1 + |B' σ|) + lam u * |B' σ - B u| + |log (lam' σ / lam u)| ≤
          ((1 + Q ^ C_B_pow) + Q ^ C_lam_pow + lam_min⁻¹) * δ := by
        have hB1 : |B' σ| ≤ Q ^ C_B_pow := by rw [abs_of_nonneg (hB'_all σ hσ).1]; exact (hB'_all σ hσ).2
        have hl2 : lam u ≤ Q ^ C_lam_pow := (hlam_all u hu).2.2
        have h1' : |lam' σ - lam u| * (1 + |B' σ|) ≤ δ * (1 + Q ^ C_B_pow) :=
          mul_le_mul hcoeff_σ.1 (add_le_add le_rfl hB1) (by positivity) hδ_pos.le
        have h2' : lam u * |B' σ - B u| ≤ Q ^ C_lam_pow * δ :=
          mul_le_mul hl2 hcoeff_σ.2 (abs_nonneg _) (by positivity)
        linarith
      have hsq := Real.sqrt_le_sqrt h1
      have hΔ_nn : 0 ≤ |lam' σ - lam u| * (1 + |B' σ|) + lam u * |B' σ - B u| + |log (lam' σ / lam u)| := by
        have := hlam_pos u hu; positivity
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hCfldiff_pos.le, Real.sqrt_sq hΔ_nn] at hsq
      calc √(galNormSq hlo hlt N K r T1)
          ≤ √C_fl_diff * (|lam' σ - lam u| * (1 + |B' σ|) + lam u * |B' σ - B u| + |log (lam' σ / lam u)|) *
              √(galNormSq hlo hlt N K (r + 1) (U1 ⟨u, hu⟩)) := hsq
        _ ≤ √C_fl_diff * (((1 + Q ^ C_B_pow) + Q ^ C_lam_pow + lam_min⁻¹) * δ) * M_U :=
            mul_le_mul (mul_le_mul_of_nonneg_left hΔ_le (Real.sqrt_nonneg _)) hU1_u (Real.sqrt_nonneg _) (by positivity)
        _ = C_1 * δ := by dsimp [C_1]; ring
    -- Term 2
    set T2 := (1 - c_r) • galFlatOp hS N K r hN (hlam_pos u hu) (B u) V_u
    have hT2 : √(galNormSq hlo hlt N K r T2) ≤ C_2 * δ := by
      have hsmul_gn : galNormSq hlo hlt N K r T2 =
          (1 - c_r) ^ 2 * galNormSq hlo hlt N K r (galFlatOp hS N K r hN (hlam_pos u hu) (B u) V_u) := by
        unfold galNormSq
        simp only [T2, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, map_smul, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs, ← mul_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun m _ => by ring
      have hrew : galFlatOp hS N K r hN (hlam_pos u hu) (B u) V_u =
          galInclCLM hlo hlt N K (Nat.sub_le (r + 1) 1) (galFlatOp hS N K (r + 1) hN (hlam_pos u hu) (B u) (U1 ⟨u, hu⟩)) := by
        rw [galFlatOp_inclCLM hS N K hN (Nat.sub_le (r + 1) 1), ← hVu_eq]; rfl
      have h1 := hfl_op (hlam_pos u hu) (hB_all u hu).1 (U1 ⟨u, hu⟩)
      rw [← hrew] at h1
      rw [hsmul_gn, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
      have hsq := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hCflop_pos.le,
        Real.sqrt_sq (by have := (hlam_pos u hu); have := (hB_all u hu).1; positivity)] at hsq
      have hlamB : (lam u + 1) * (1 + B u) ≤ (Q ^ C_lam_pow + 1) * (1 + Q ^ C_B_pow) :=
        mul_le_mul (add_le_add (hlam_all u hu).2.2 le_rfl) (add_le_add le_rfl (hB_all u hu).2)
          (by linarith [(hB_all u hu).1]) (by positivity)
      calc |1 - c_r| * √(galNormSq hlo hlt N K r _)
          ≤ δ * (√C_fl_op * ((Q ^ C_lam_pow + 1) * (1 + Q ^ C_B_pow)) * M_U) :=
            mul_le_mul hcr_diff
              (hsq.trans (mul_le_mul (mul_le_mul_of_nonneg_left hlamB (Real.sqrt_nonneg _)) hU1_u
                (Real.sqrt_nonneg _) (by positivity))) (Real.sqrt_nonneg _) hδ_pos.le
        _ = C_2 * δ := by dsimp [C_2]; ring
    -- Term 3
    set T3 := galProj (lo := S.P.lo) (hi := S.P.hi) N K r (fun p => -((csm'_f σ p + cr'_f σ p) * dxRaw (galSynth N K r V_u) p)) -
      c_r • galProj N K r (fun p => -((csm_f u p + cr_f u p) * dxRaw (galSynth N K r V_u) p))
    have hT3 : √(galNormSq hlo hlt N K r T3) ≤ C_3 * δ := by
      have hmeas_eq : cylMeas (N : ℝ) S.P.lo S.P.hi =
          volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
        rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
      set hdx := dxRaw (galSynth N K r V_u)
      have hdx_eq : hdx = galSynth N K r (galInclCLM hlo hlt N K (Nat.sub_le (r + 1) 1) (galDxCLM N K (r + 1) (U1 ⟨u, hu⟩))) := by
        funext p; dsimp only [hdx]
        rw [hVu_eq, show galSynth N K r (galInclCLM hlo hlt N K (Nat.le_succ r) (U1 ⟨u, hu⟩)) =
            galSynth N K (r + 1) (U1 ⟨u, hu⟩) from funext fun a => galSynth_inclCLM hlo hlt N K (by omega) (Nat.le_succ r) _ a,
          dxRaw_galSynth hlo N K (by omega), ← galSynth_inclCLM hlo hlt N K (by omega) (Nat.sub_le (r + 1) 1)]
        rfl
      have hdx_per : PerXRaw (N : ℝ) hdx := by rw [hdx_eq]; exact perXRaw_galSynth hN _
      have hdx_cont : ContinuousOn hdx (univ ×ˢ S.P.E) := by rw [hdx_eq]; exact continuousOn_galSynth hlo hlt N K (by omega) _
      have hdx_hm : HmLeRaw (N : ℝ) S.P.lo S.P.hi r hdx M_U := by
        rw [hdx_eq]
        have hsq : √(galNormSq hlo hlt N K r (galInclCLM hlo hlt N K (Nat.sub_le (r + 1) 1) (galDxCLM N K (r + 1) (U1 ⟨u, hu⟩)))) ≤ M_U :=
          (Real.sqrt_le_sqrt (galNormSq_incl_galDx_le hlo hlt (r := r + 1) (by omega) (U1 ⟨u, hu⟩))).trans hU1_u
        exact hmLeRaw_mono_bound (Real.sqrt_nonneg _) hsq (hmLeRaw_galSynth_galNormSq hlo hlt hN (by omega) _)
      let csm_d : ℝ × ℝ → ℝ := fun p => csm'_f σ p - c_r * csm_f u p
      let cr_d : ℝ × ℝ → ℝ := fun p => cr'_f σ p - c_r * cr_f u p
      have hT3_eq : T3 = galProj N K r (fun p => -((csm_d p + cr_d p) * hdx p)) := by
        obtain ⟨A_a, hAa, _, hca, hha⟩ := galTransport_hmLeRaw hlo hlt hN (by omega) hpt' hσ V_u
        obtain ⟨A_b, hAb, _, hcb, hhb⟩ := galTransport_hmLeRaw hlo hlt hN (by omega) hpt_r hu V_u
        have hsm := hmLeRaw_smul (-c_r) hAb hhb
        have hadd := galProj_add hlo hlt (K := K) (g := fun p => (-c_r) * (-((csm_f u p + cr_f u p) * hdx p)))
          hN (by omega : 1 ≤ r) hAa (by positivity) hca hha (continuousOn_const.mul hcb) hsm
        have hsm_p := galProj_smul hlo hlt (K := K) hN (by omega : 1 ≤ r) (-c_r) hAb hcb hhb
        have heq_f : (fun p => -((csm_d p + cr_d p) * hdx p)) =
            fun p => -((csm'_f σ p + cr'_f σ p) * hdx p) + (-c_r) * (-((csm_f u p + cr_f u p) * hdx p)) :=
          funext fun p => by dsimp [csm_d, cr_d]; ring
        rw [heq_f, hadd, hsm_p]; simp [T3, sub_eq_add_neg]
      have hcsm_d_per : PerXRaw (N : ℝ) csm_d := fun p => by
        change csm'_f σ (p.1 + 2 * π * N, p.2) - c_r * csm_f u (p.1 + 2 * π * N, p.2) = _
        rw [hpt'.csm_per σ hσ p, hpt_r.csm_per u hu p]
      have hcsm_d_cd : ContDiffOn ℝ (r : ℕ) csm_d (univ ×ˢ S.P.E) :=
        (hpt'.csm_cd σ hσ).sub (contDiffOn_const.mul (hpt_r.csm_cd u hu))
      have hcsm_d_bd : ∀ k ≤ r, ∀ p ∈ (univ : Set ℝ) ×ˢ S.P.E,
          ‖iteratedFDerivWithin ℝ k csm_d (univ ×ˢ S.P.E) p‖ ≤ 2 * δ := fun k hk p hp => by
        have hsplit : csm_d = (fun a => csm'_f σ a - csm_f u a) + (fun a => (1 - c_r) * csm_f u a) :=
          funext fun a => by dsimp [csm_d]; ring
        have hcd1 : ContDiffOn ℝ (r : ℕ) (fun a => csm'_f σ a - csm_f u a) (univ ×ˢ S.P.E) :=
          (hpt'.csm_cd σ hσ).sub (hpt_r.csm_cd u hu)
        have hcd2 : ContDiffOn ℝ (r : ℕ) (fun a => (1 - c_r) * csm_f u a) (univ ×ˢ S.P.E) :=
          contDiffOn_const.mul (hpt_r.csm_cd u hu)
        have huE : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ S.P.E) := by
          have hE : S.P.E = Icc (-S.P.hi) (-S.P.lo) ∪ Icc S.P.lo S.P.hi := symE_eq_union hlo
          rw [hE]
          exact uniqueDiffOn_univ.prod (fun y hy => hy.elim
            (fun h' => (uniqueDiffOn_Icc (show -S.P.hi < -S.P.lo by linarith) y h').mono subset_union_left)
            (fun h' => (uniqueDiffOn_Icc hlt y h').mono subset_union_right))
        have hadd_f : iteratedFDerivWithin ℝ k csm_d (univ ×ˢ S.P.E) p =
            iteratedFDerivWithin ℝ k (fun a => csm'_f σ a - csm_f u a) (univ ×ˢ S.P.E) p +
            (1 - c_r) • iteratedFDerivWithin ℝ k (csm_f u) (univ ×ˢ S.P.E) p := by
          rw [hsplit, iteratedFDerivWithin_add_apply (hcd1.contDiffWithinAt hp |>.of_le (by exact_mod_cast hk))
            (hcd2.contDiffWithinAt hp |>.of_le (by exact_mod_cast hk)) huE hp]
          congr 1
          exact iteratedFDerivWithin_const_smul_apply (a := 1 - c_r)
            (hpt_r.csm_cd u hu |>.contDiffWithinAt hp |>.of_le (by exact_mod_cast hk)) huE hp
        rw [hadd_f]
        have h1 := hpert_σ.1 k hk p hp
        have h2 : ‖(1 - c_r) • iteratedFDerivWithin ℝ k (csm_f u) (univ ×ˢ S.P.E) p‖ ≤ δ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul hcr_diff ((hpt_r.csm_bd u hu k hk p hp).trans hε_le1) (norm_nonneg _) hδ_pos.le).trans_eq (mul_one _)
        exact (norm_add_le _ _).trans (by linarith)
      have hcr_d_per : PerXRaw (N : ℝ) cr_d := fun p => by
        change cr'_f σ (p.1 + 2 * π * N, p.2) - c_r * cr_f u (p.1 + 2 * π * N, p.2) = _
        rw [hpt'.cr_per σ hσ p, hpt_r.cr_per u hu p]
      have hcr_d_cont : ContinuousOn cr_d (univ ×ˢ S.P.E) :=
        (hpt'.cr_cont σ hσ).sub (continuousOn_const.mul (hpt_r.cr_cont u hu))
      have hcr_d_hm : HmLeRaw (N : ℝ) S.P.lo S.P.hi r cr_d (((r + 1 : ℕ) : ℝ) * (2 * δ)) := by
        have h1 := hpert_σ.2
        have h2 := hmLeRaw_smul (1 - c_r) hε0 (hpt_r.cr_hm u hu)
        have h2' : HmLeRaw (N : ℝ) S.P.lo S.P.hi r (fun p => (1 - c_r) * cr_f u p) δ :=
          hmLeRaw_mono_bound (by positivity)
            ((mul_le_mul hcr_diff hε_le1 hε0 hδ_pos.le).trans_eq (mul_one _)) h2
        have hsum := hmLeRaw_add hlo hδ_pos.le hδ_pos.le
          (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h1.1)
          (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h2'.1) h1 h2'
        have hsplit : cr_d = fun a => (cr'_f σ a - cr_f u a) + (1 - c_r) * cr_f u a := funext fun a => by dsimp [cr_d]; ring
        rw [hsplit]; exact hmLeRaw_mono_bound (by positivity) (by ring_nf; exact le_rfl) hsum
      have hdx_int : IntegrableOn hdx (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume := by
        show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hdx_hm.1
      have hm1 := hmLeRaw_mul_cm hN1 hlo hlt (by positivity) hMU_nn hcsm_d_per hcsm_d_cd hcsm_d_bd hdx_int hdx_hm
      have hm2 := hmul_hm cr_d hdx (((r + 1 : ℕ) : ℝ) * (2 * δ)) M_U (by positivity) hMU_nn
        hcr_d_per hcr_d_cont hcr_d_hm hdx_per hdx_cont hdx_hm
      have hsum := hmLeRaw_add hlo (by positivity) (by positivity)
        (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hm1.1)
        (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hm2.1) hm1 hm2
      have hneg := hmLeRaw_smul (-1 : ℝ) (by positivity) hsum
      rw [abs_neg, abs_one, one_mul] at hneg
      have heq_p : (fun p => -((csm_d p + cr_d p) * hdx p)) = fun p => (-1 : ℝ) * (csm_d p * hdx p + cr_d p * hdx p) :=
        funext fun p => by ring
      have hfull_hm : HmLeRaw (N : ℝ) S.P.lo S.P.hi r (fun p => -((csm_d p + cr_d p) * hdx p))
          (((r + 1 : ℕ) : ℝ) ^ 2 * ((2 : ℝ) ^ r + C_hm) * (2 * M_U * δ)) := by
        rw [heq_p]
        refine hmLeRaw_mono_bound (by positivity) ?_ hneg
        have heq_rhs : ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * (2 * δ) * M_U +
            C_hm * (((r + 1 : ℕ) : ℝ) * (2 * δ)) * M_U) =
            ((r + 1 : ℕ) : ℝ) ^ 2 * ((2 : ℝ) ^ r + C_hm) * (2 * M_U * δ) := by ring
        exact heq_rhs.le
      rw [hT3_eq]
      have hgn := galNormSq_galProj_le hlo hlt (K := K) hN (by omega : 1 ≤ r) (by positivity)
        (((hcsm_d_cd.continuousOn.add hcr_d_cont).mul hdx_cont).neg) hfull_hm
      have hsq := Real.sqrt_le_sqrt hgn
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hsq
      exact hsq.trans_eq (by dsimp [C_3]; ring)
    -- Term 4
    set T4 := galProj (lo := S.P.lo) (hi := S.P.hi) N K r (F'_f σ) - c_r • galProj N K r (F_f u)
    have hT4 : √(galNormSq hlo hlt N K r T4) ≤ C_4 * δ := by
      have hmeas_eq : cylMeas (N : ℝ) S.P.lo S.P.hi =
          volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
        rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
      have hT4_eq : T4 = galProj N K r (fun p => (F'_f σ p - F_f u p) + (1 - c_r) * F_f u p) := by
        have hsm := hmLeRaw_smul (-c_r) hAF (hF_hm u hu)
        have hadd := galProj_add hlo hlt (K := K) (g := fun p => (-c_r) * F_f u p)
          hN (by omega : 1 ≤ r) hAF (by positivity) (hF'_cont σ hσ) (hF'_hm σ hσ)
          (continuousOn_const.mul (hF_cont u hu)) hsm
        have hsm_p := galProj_smul hlo hlt (K := K) hN (by omega : 1 ≤ r) (-c_r) hAF (hF_cont u hu) (hF_hm u hu)
        have heq_f : (fun p => (F'_f σ p - F_f u p) + (1 - c_r) * F_f u p) = fun p => F'_f σ p + (-c_r) * F_f u p :=
          funext fun p => by ring
        rw [heq_f, hadd, hsm_p]; simp [T4, sub_eq_add_neg]
      have h2 := hmLeRaw_smul (1 - c_r) hAF (hF_hm u hu)
      have h2' : HmLeRaw (N : ℝ) S.P.lo S.P.hi r (fun p => (1 - c_r) * F_f u p) (δ * AF) :=
        hmLeRaw_mono_bound (by positivity) (mul_le_mul_of_nonneg_right hcr_diff hAF) h2
      have hsum := hmLeRaw_add hlo hδ_pos.le (by positivity)
        (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hF_σ.1)
        (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h2'.1) hF_σ h2'
      rw [hT4_eq]
      have hgn := galNormSq_galProj_le hlo hlt (K := K) hN (by omega : 1 ≤ r) (by positivity)
        (((hF'_cont σ hσ).sub (hF_cont u hu)).add (continuousOn_const.mul (hF_cont u hu))) hsum
      have hsq := Real.sqrt_le_sqrt hgn
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hsq
      exact hsq.trans_eq (by dsimp [C_4]; ring)
    have hG_eq : G_gal σ = T1 + T2 + (T3 + T4) := by
      dsimp only [G_gal]; simp only [hσ, ↓reduceDIte]
      change ((T1 + T2) + T3) + T4 = T1 + T2 + (T3 + T4)
      abel
    rw [hG_eq]
    have h3a := galNormSq_add3_le hlo hlt T1 T2 (T3 + T4)
    have h3b := galNormSq_add3_le hlo hlt T3 T4 0
    have hgn0 : galNormSq hlo hlt N K r (0 : GalH S.P.lo S.P.hi N K r) = 0 := by unfold galNormSq; simp
    rw [add_zero, hgn0, add_zero] at h3b
    have hsq1 : galNormSq hlo hlt N K r T1 ≤ (C_1 * δ) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hT1 2; rwa [Real.sq_sqrt (galNormSq_nonneg hlo hlt N K r _)] at this
    have hsq2 : galNormSq hlo hlt N K r T2 ≤ (C_2 * δ) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hT2 2; rwa [Real.sq_sqrt (galNormSq_nonneg hlo hlt N K r _)] at this
    have hsq3 : galNormSq hlo hlt N K r T3 ≤ (C_3 * δ) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hT3 2; rwa [Real.sq_sqrt (galNormSq_nonneg hlo hlt N K r _)] at this
    have hsq4 : galNormSq hlo hlt N K r T4 ≤ (C_4 * δ) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hT4 2; rwa [Real.sq_sqrt (galNormSq_nonneg hlo hlt N K r _)] at this
    have hgn_le : galNormSq hlo hlt N K r (T1 + T2 + (T3 + T4)) ≤ (C_tot * δ) ^ 2 := by
      have h1 : galNormSq hlo hlt N K r (T1 + T2 + (T3 + T4)) ≤
          3 * ((C_1 * δ) ^ 2 + (C_2 * δ) ^ 2 + 3 * ((C_3 * δ) ^ 2 + (C_4 * δ) ^ 2)) :=
        h3a.trans (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add hsq1 hsq2)
            (h3b.trans (mul_le_mul_of_nonneg_left (add_le_add hsq3 hsq4) (by norm_num))))
          (by norm_num))
      have h2 := algebra_3_sq_le
        (by dsimp [C_1]; positivity : 0 ≤ C_1 * δ) (by dsimp [C_2]; positivity : 0 ≤ C_2 * δ)
        (by dsimp [C_3]; positivity : 0 ≤ C_3 * δ) (by dsimp [C_4]; positivity : 0 ≤ C_4 * δ) hδ_pos.le
      have hrew : 3 * (C_1 * δ + C_2 * δ + C_3 * δ + C_4 * δ + δ) = C_tot * δ := by dsimp [C_tot]; ring
      rw [hrew] at h2
      exact h1.trans h2
    have hsqrt := Real.sqrt_le_sqrt hgn_le
    rwa [Real.sqrt_sq (by positivity)] at hsqrt
  have hg_cont : ∀ σ ∈ Icc s₀' s_e, ContinuousOn (g_res σ) (univ ×ˢ S.P.E) := fun σ _ =>
    continuousOn_galSynth hlo hlt N K (by omega) _
  have hg_hm : ∀ σ ∈ Icc s₀' s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (g_res σ) (C_tot * δ) := fun σ hσ =>
    hmLeRaw_mono_bound (Real.sqrt_nonneg _) (hG_norm σ hσ) (hmLeRaw_galSynth_galNormSq hlo hlt hN (by omega) _)
  let rhsU : ℝ → GalH S.P.lo S.P.hi N K r := fun u =>
    (if h : 0 < lam u then galFlatOp hS N K r hN h (B u) else 0) (Ur (Set.projIcc s₀ s_e hs_lt.le u)) +
    galProj N K r (fun p => -((csm_f u p + cr_f u p) * dxRaw (galSynth N K r (Ur (Set.projIcc s₀ s_e hs_lt.le u))) p)) +
    galProj N K r (F_f u)
  let rhsUn : ℝ → GalH S.P.lo S.P.hi N K r := fun σ =>
    (if h : 0 < lam' σ then galFlatOp hS N K r hN h (B' σ) else 0) (Un (Set.projIcc s₀' s_e hs'_lt.le σ)) +
    galProj N K r (fun p => -((csm'_f σ p + cr'_f σ p) * dxRaw (galSynth N K r (Un (Set.projIcc s₀' s_e hs'_lt.le σ))) p)) +
    galProj N K r (F'_f σ)
  let rhsW0 : ℝ → GalH S.P.lo S.P.hi N K r := fun σ =>
    (if h : 0 < lam' σ then galFlatOp hS N K r hN h (B' σ) else 0) (W (Set.projIcc s₀' s_e hs'_lt.le σ)) +
    galProj N K r (fun p => -((csm'_f σ p + cr'_f σ p) * dxRaw (galSynth N K r (W (Set.projIcc s₀' s_e hs'_lt.le σ))) p))
  have hG_alg : ∀ σ ∈ Icc s₀' s_e, rhsUn σ - c_r • rhsU (φ σ) = rhsW0 σ + G_gal σ := fun σ hσ_m => by
    have hu_m : φ σ ∈ Icc s₀ s_e := hφ_mem σ hσ_m
    have hproj_σ : Set.projIcc s₀' s_e hs'_lt.le σ = ⟨σ, hσ_m⟩ := Set.projIcc_of_mem hs'_lt.le hσ_m
    have hproj_u : Set.projIcc s₀ s_e hs_lt.le (φ σ) = ⟨φ σ, hu_m⟩ := Set.projIcc_of_mem hs_lt.le hu_m
    dsimp only [rhsUn, rhsU, rhsW0, G_gal]
    rw [hproj_σ, hproj_u]
    simp only [hσ_m, ↓reduceDIte, hlam'_pos σ hσ_m, hlam_pos (φ σ) hu_m, smul_add]
    have hW_sub : W ⟨σ, hσ_m⟩ = Un ⟨σ, hσ_m⟩ - Ur ⟨φ σ, hu_m⟩ := rfl
    rw [hW_sub, ContinuousLinearMap.map_sub]
    have htr_sub : galProj (lo := S.P.lo) (hi := S.P.hi) N K r
          (fun p => -((csm'_f σ p + cr'_f σ p) * dxRaw (galSynth N K r (Un ⟨σ, hσ_m⟩ - Ur ⟨φ σ, hu_m⟩)) p)) =
        galProj N K r (fun p => -((csm'_f σ p + cr'_f σ p) * dxRaw (galSynth N K r (Un ⟨σ, hσ_m⟩)) p)) -
        galProj N K r (fun p => -((csm'_f σ p + cr'_f σ p) * dxRaw (galSynth N K r (Ur ⟨φ σ, hu_m⟩)) p)) := by
      obtain ⟨Aa, hAa, _, hca, hha⟩ := galTransport_hmLeRaw hlo hlt hN (by omega) hpt' hσ_m (Un ⟨σ, hσ_m⟩)
      obtain ⟨Ab, hAb, _, hcb, hhb⟩ := galTransport_hmLeRaw hlo hlt hN (by omega) hpt' hσ_m (Ur ⟨φ σ, hu_m⟩)
      have hsm := hmLeRaw_smul (-1 : ℝ) hAb hhb
      rw [abs_neg, abs_one, one_mul] at hsm
      have hadd := galProj_add hlo hlt (K := K)
        (g := fun p => (-1 : ℝ) * (-((csm'_f σ p + cr'_f σ p) * dxRaw (galSynth N K r (Ur ⟨φ σ, hu_m⟩)) p)))
        hN (by omega : 1 ≤ r) hAa hAb hca hha (continuousOn_const.mul hcb) hsm
      have hsm_p := galProj_smul hlo hlt (K := K) hN (by omega : 1 ≤ r) (-1 : ℝ) hAb hcb hhb
      have hfn : (fun p => -((csm'_f σ p + cr'_f σ p) * dxRaw (galSynth N K r (Un ⟨σ, hσ_m⟩ - Ur ⟨φ σ, hu_m⟩)) p)) =
          fun p => -((csm'_f σ p + cr'_f σ p) * dxRaw (galSynth N K r (Un ⟨σ, hσ_m⟩)) p) +
            (-1 : ℝ) * (-((csm'_f σ p + cr'_f σ p) * dxRaw (galSynth N K r (Ur ⟨φ σ, hu_m⟩)) p)) := funext fun p => by
        rw [dxRaw_galSynth hlo N K (by omega), ContinuousLinearMap.map_sub, galSynth_sub hlo hlt N K (by omega),
          ← dxRaw_galSynth hlo N K (by omega), ← dxRaw_galSynth hlo N K (by omega)]; ring
      rw [hfn, hadd, hsm_p]; simp [sub_eq_add_neg]
    rw [htr_sub, sub_smul, one_smul]
    abel
  have hg_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun σ => g_res σ q) (volume.restrict (Icc s₀' s_e)) := by
    intro q hq
    have hiUn_e := galHighRHS_intervalIntegrable hS hN (by omega) hs'_lt.le hlam'_cont hB'_cont hlam'_pos
      hpt' hAF hF'_cont hF'_hm hF'_meas Un ⟨s_e, right_mem_Icc.2 hs'_lt.le⟩
    have hiUr_e := galHighRHS_intervalIntegrable hS hN (by omega) hs_lt.le hlam_cont hB_cont hlam_pos
      hpt_r hAF hF_cont hF_hm hF_meas Ur ⟨s_e, right_mem_Icc.2 hs_lt.le⟩
    have hiUr_cov_e : IntervalIntegrable (fun σ => c_r • rhsU (φ σ)) volume s₀' s_e := by
      have h1 := (hiUr_e.comp_add_right (s₀ - c_r * s₀')).comp_mul_left (c := c_r)
      have ha : (s₀ - (s₀ - c_r * s₀')) / c_r = s₀' := by field_simp [hcr_pos.ne']; ring
      have hb : (s_e - (s₀ - c_r * s₀')) / c_r = s_e := by
        have hL_ne : s_e - s₀ ≠ 0 := hL_pos.ne'
        dsimp only [c_r, L, L_n]; field_simp [hL_ne, hLn_ne]; ring
      rw [ha, hb] at h1
      exact h1.smul c_r
    have h0_hm : ∀ σ ∈ Icc s₀' s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (fun _ => (0 : ℝ)) 0 := fun _ _ => by
      have h0 := hmLeRaw_smul (0 : ℝ) hAF (hF'_hm s₀' (left_mem_Icc.2 hs'_lt.le))
      simpa only [zero_mul, abs_zero] using h0
    have hiW0_e := galHighRHS_intervalIntegrable hS hN (by omega) hs'_lt.le hlam'_cont hB'_cont hlam'_pos
      hpt' le_rfl (fun _ _ => continuousOn_const) h0_hm (fun _ _ => aestronglyMeasurable_const)
      W ⟨s_e, right_mem_Icc.2 hs'_lt.le⟩
    have hgp0 : galProj (lo := S.P.lo) (hi := S.P.hi) N K r (fun _ => (0 : ℝ)) = 0 := by
      have h0 := galProj_smul hlo hlt (K := K) hN (by omega : 1 ≤ r) (0 : ℝ) le_rfl continuousOn_const
        (h0_hm s₀' (left_mem_Icc.2 hs'_lt.le))
      simpa only [zero_mul, zero_smul] using h0
    have hW0_meas_ioc : AEStronglyMeasurable rhsW0 (volume.restrict (Ioc s₀' s_e)) := by
      have h1 : AEStronglyMeasurable (fun σ => rhsW0 σ + galProj (lo := S.P.lo) (hi := S.P.hi) N K r (fun _ => (0 : ℝ)))
          (volume.restrict (Ioc s₀' s_e)) := hiW0_e.1.aestronglyMeasurable
      simpa only [hgp0, add_zero] using h1
    have hG_meas_ioc : AEStronglyMeasurable G_gal (volume.restrict (Ioc s₀' s_e)) := by
      refine ((hiUn_e.1.aestronglyMeasurable.sub hiUr_cov_e.1.aestronglyMeasurable).sub hW0_meas_ioc).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
      exact (eq_sub_of_add_eq' (hG_alg σ ⟨hσ.1.le, hσ.2⟩).symm).symm
    have hG_meas : AEStronglyMeasurable G_gal (volume.restrict (Icc s₀' s_e)) := by
      rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hG_meas_ioc
    refine ((galSynth_evalCLM hlo hlt N K (by omega) q hq).continuous.comp_aestronglyMeasurable hG_meas).congr ?_
    exact Eventually.of_forall fun σ => galSynth_evalCLM_apply hlo hlt N K (by omega) q hq (G_gal σ)
  have hW_eq : ∀ t : Icc s₀' s_e,
      W t = ∫ σ in s₀'..(t : ℝ),
        ((if h : 0 < lam' σ then galFlatOp hS N K r hN h (B' σ) else 0) (W (Set.projIcc s₀' s_e hs'_lt.le σ)) +
         galProj N K r (fun p => -((csm'_f σ p + cr'_f σ p) * dxRaw (galSynth N K r (W (Set.projIcc s₀' s_e hs'_lt.le σ))) p)) +
         galProj N K r (g_res σ)) := by
    intro t
    have hUn_eq := galHighSolOf_eq ϱ hS K hN (by omega) hs'_lt.le hlam'_cont hB'_cont hlam'_pos
      hpt' hAF hF'_cont hF'_hm hF'_meas t
    have hUr_eq := galHighSolOf_eq ϱ hS K hN (by omega) hs_lt.le hlam_cont hB_cont hlam_pos
      hpt_r hAF hF_cont hF_hm hF_meas (φSub t)
    have hcov : (∫ u in s₀..(φSub t : ℝ), rhsU u) = ∫ σ in s₀'..(t : ℝ), c_r • rhsU (φ σ) := by
      have h1 := intervalIntegral.integral_comp_mul_add (a := s₀') (b := (t : ℝ)) rhsU hcr_pos.ne' (s₀ - c_r * s₀')
      have ha : c_r * s₀' + (s₀ - c_r * s₀') = s₀ := by ring
      have hb : c_r * (t : ℝ) + (s₀ - c_r * s₀') = (φSub t : ℝ) := rfl
      rw [ha, hb] at h1
      rw [intervalIntegral.integral_smul, h1, smul_smul, mul_inv_cancel₀ hcr_pos.ne', one_smul]
    have hiUn := galHighRHS_intervalIntegrable hS hN (by omega) hs'_lt.le hlam'_cont hB'_cont hlam'_pos
      hpt' hAF hF'_cont hF'_hm hF'_meas Un t
    have hiUr_raw := galHighRHS_intervalIntegrable hS hN (by omega) hs_lt.le hlam_cont hB_cont hlam_pos
      hpt_r hAF hF_cont hF_hm hF_meas Ur (φSub t)
    have hiUr_cov : IntervalIntegrable (fun σ => c_r • rhsU (φ σ)) volume s₀' (t : ℝ) := by
      have h1 := (hiUr_raw.comp_add_right (s₀ - c_r * s₀')).comp_mul_left (c := c_r)
      have ha : (s₀ - (s₀ - c_r * s₀')) / c_r = s₀' := by field_simp [hcr_pos.ne']; ring
      have hb : ((φSub t : ℝ) - (s₀ - c_r * s₀')) / c_r = (t : ℝ) := by
        change (c_r * (t : ℝ) + (s₀ - c_r * s₀') - (s₀ - c_r * s₀')) / c_r = (t : ℝ)
        field_simp [hcr_pos.ne']; ring
      rw [ha, hb] at h1
      exact h1.smul c_r
    change Un t - Ur (φSub t) = _
    rw [hUn_eq, hUr_eq, show (∫ u in s₀..(φSub t : ℝ), _) = ∫ u in s₀..(φSub t : ℝ), rhsU u from rfl,
      hcov, ← intervalIntegral.integral_sub hiUn hiUr_cov]
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    have hσ_m : σ ∈ Icc s₀' s_e := by
      rw [Set.uIcc_of_le t.2.1] at hσ; exact ⟨hσ.1, hσ.2.trans t.2.2⟩
    have hpg : galProj (lo := S.P.lo) (hi := S.P.hi) N K r (g_res σ) = G_gal σ :=
      galProj_galSynth hlo hlt hN (by omega) (G_gal σ)
    rw [hpg]
    exact hG_alg σ hσ_m
  have hW_bd := hwb_n (by positivity : 0 ≤ C_tot * δ) hg_cont hg_hm hg_meas W hW0 hW_eq (timeIRaw s₀' s_e τ) ht'_m
  have hW_eps : √(galNormSq hlo hlt N K r (W ⟨timeIRaw s₀' s_e τ, ht'_m⟩)) ≤ ε :=
    hW_bd.trans (by
      have hrew : Q ^ C_E * (C_tot * δ) = Q ^ C_E * C_tot * δ := by ring
      rw [hrew]; exact hδ_eps)
  have hφ_t : φSub ⟨timeIRaw s₀' s_e τ, ht'_m⟩ = ⟨timeIRaw s₀ s_e τ, ht_m⟩ :=
    Subtype.ext (hφ_timeI τ hτ)
  have hsyn_W : (fun p => galSynth N K r (Un ⟨timeIRaw s₀' s_e τ, ht'_m⟩) p -
      galSynth N K r (Ur ⟨timeIRaw s₀ s_e τ, ht_m⟩) p) =
      galSynth N K r (W ⟨timeIRaw s₀' s_e τ, ht'_m⟩) := funext fun p => by
    change _ = galSynth N K r (Un _ - Ur (φSub _)) p
    rw [hφ_t, galSynth_sub hlo hlt N K (by omega)]
  rw [hsyn_W]
  exact hmLeRaw_mono_bound (Real.sqrt_nonneg _) hW_eps (hmLeRaw_galSynth_galNormSq hlo hlt hN (by omega) _)

/-- **Uniform `H^r` continuous dependence of `earlyHighSol` on the rescaled time interval `[0, 1]`**
(`r ≥ 6`, `F` bounded in `H^{r+1}`):
if `s₀n n → s₀ < s_e`, `lamn, Bn → lam, B` uniformly on `[0, 1]`, `(csmn, crn) → (csm, cr)` in `C^r × H^r`
uniformly on `[0, 1]`, and `Fn → F` in `H^r` uniformly on `[0, 1]`, then
`earlyHighSol(n) (timeI (s₀n n) s_e τ) → earlyHighSol (timeI s₀ s_e τ)` in `H^r` uniformly in `τ ∈ [0, 1]`! -/
theorem earlyHighSol_unifHmTendsto (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {r : ℕ} (hr : 6 ≤ r) {C_lam_pow C_B_pow : ℝ} (hCLp : 0 ≤ C_lam_pow) (hCBp : 0 ≤ C_B_pow) :
    ∃ P_min Q_min : ℝ, 2 ≤ Q_min ∧
      ∀ {N : ℕ} (hN : 1 ≤ N) {Q P s_e : ℝ},
        Q_min ≤ Q → P_min ≤ P →
        ∀ {s₀n : ℕ → ℝ} {s₀ : ℝ} (hs_lt : s₀ < s_e) (hsn_lt : ∀ n, s₀n n < s_e)
          (hs_len : s_e - s₀ ≤ Q ^ 2) (hsn_len : ∀ n, s_e - s₀n n ≤ Q ^ 2)
          (hs_lim : Tendsto s₀n atTop (𝓝 s₀))
          {lamn Bn : ℕ → ℝ → ℝ} {lam B : ℝ → ℝ}
          (hlam_anti : AntitoneOn lam (Icc s₀ s_e)) (hB_anti : AntitoneOn B (Icc s₀ s_e))
          (hlam_all : ∀ s ∈ Icc s₀ s_e, 0 < lam s ∧ (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lam s ∧ lam s ≤ Q ^ C_lam_pow)
          (hB_all : ∀ s ∈ Icc s₀ s_e, 0 ≤ B s ∧ B s ≤ Q ^ C_B_pow)
          (hlam_cont : ContinuousOn lam (Icc s₀ s_e)) (hB_cont : ContinuousOn B (Icc s₀ s_e))
          (hlam_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s)
          (hlamn_anti : ∀ n, AntitoneOn (lamn n) (Icc (s₀n n) s_e))
          (hBn_anti : ∀ n, AntitoneOn (Bn n) (Icc (s₀n n) s_e))
          (hlamn_all : ∀ n, ∀ s ∈ Icc (s₀n n) s_e, 0 < lamn n s ∧ (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lamn n s ∧ lamn n s ≤ Q ^ C_lam_pow)
          (hBn_all : ∀ n, ∀ s ∈ Icc (s₀n n) s_e, 0 ≤ Bn n s ∧ Bn n s ≤ Q ^ C_B_pow)
          (hlamn_cont : ∀ n, ContinuousOn (lamn n) (Icc (s₀n n) s_e))
          (hBn_cont : ∀ n, ContinuousOn (Bn n) (Icc (s₀n n) s_e))
          (hlamn_pos : ∀ n, ∀ s ∈ Icc (s₀n n) s_e, 0 < lamn n s)
          (hcoeff_lim : ∀ δ > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1,
            |lamn n (timeIRaw (s₀n n) s_e τ) - lam (timeIRaw s₀ s_e τ)| ≤ δ ∧
            |Bn n (timeIRaw (s₀n n) s_e τ) - B (timeIRaw s₀ s_e τ)| ≤ δ)
          {csmn crn : ℕ → ℝ → ℝ × ℝ → ℝ} {csm cr : ℝ → ℝ × ℝ → ℝ}
          (hpt : RawPertOK S.P.lo S.P.hi N (r + 1) (Icc s₀ s_e) (Q ^ (-P)) csm cr (fun _ _ _ => 0))
          (hptn : ∀ n, RawPertOK S.P.lo S.P.hi N r (Icc (s₀n n) s_e) (Q ^ (-P)) (csmn n) (crn n) (fun _ _ _ => 0))
          (hpert_lim : ∀ δ > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1,
            (∀ k ≤ r, ∀ p ∈ (univ : Set ℝ) ×ˢ S.P.E,
              ‖iteratedFDerivWithin ℝ k (fun a => csmn n (timeIRaw (s₀n n) s_e τ) a - csm (timeIRaw s₀ s_e τ) a)
                (univ ×ˢ S.P.E) p‖ ≤ δ) ∧
            HmLeRaw (N : ℝ) S.P.lo S.P.hi r (fun a => crn n (timeIRaw (s₀n n) s_e τ) a - cr (timeIRaw s₀ s_e τ) a) δ)
          {Fn : ℕ → ℝ → ℝ × ℝ → ℝ} {F : ℝ → ℝ × ℝ → ℝ} {AF : ℝ} (hAF : 0 ≤ AF)
          (hF_cont : ∀ s ∈ Icc s₀ s_e, ContinuousOn (F s) (univ ×ˢ S.P.E))
          (hF_hm1 : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi (r + 1) (F s) AF)
          (hF_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s q) (volume.restrict (Icc s₀ s_e)))
          (hFn_cont : ∀ n, ∀ s ∈ Icc (s₀n n) s_e, ContinuousOn (Fn n s) (univ ×ˢ S.P.E))
          (hFn_hm : ∀ n, ∀ s ∈ Icc (s₀n n) s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (Fn n s) AF)
          (hFn_meas : ∀ n, ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => Fn n s q) (volume.restrict (Icc (s₀n n) s_e)))
          (hF_lim : ∀ δ > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1,
            HmLeRaw (N : ℝ) S.P.lo S.P.hi r (fun a => Fn n (timeIRaw (s₀n n) s_e τ) a - F (timeIRaw s₀ s_e τ) a) δ),
          let f := earlyHighSol ϱ hS hN (by omega) hs_lt.le hlam_cont hB_cont hlam_pos
            (rawPertOK_zero_mono (Nat.le_succ r) hpt) hAF hF_cont
            (fun s hm => hmLeRaw_mono_order (Nat.le_succ r) (hF_hm1 s hm)) hF_meas
          let fn : ℕ → ℝ → ℝ × ℝ → ℝ := fun n =>
            earlyHighSol ϱ hS hN (by omega) (hsn_lt n).le (hlamn_cont n) (hBn_cont n) (hlamn_pos n)
              (hptn n) hAF (hFn_cont n) (hFn_hm n) (hFn_meas n)
          ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1,
            HmLeRaw (N : ℝ) S.P.lo S.P.hi r
              (fun p => fn n (timeIRaw (s₀n n) s_e τ) p - f (timeIRaw s₀ s_e τ) p) ε := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  obtain ⟨P1, C_E, Q1, hQ1_2, hCE_nn, hwb⟩ := galHighSol_weighted_bound hS (r := r) (by omega) hCLp hCBp
  obtain ⟨P2, C_E1, Q2, hQ2_2, hCE1_nn, hwb1⟩ := galHighSol_weighted_bound hS (r := r + 1) (by omega) hCLp hCBp
  obtain ⟨P3, C_c, C_0, Q3, hQ3_2, hCc_nn, hC0_pos, happ⟩ := earlyHighSol_approx_rates ϱ hS hr hCLp hCBp
  obtain ⟨C_fl_op, hCflop_pos, hfl_op⟩ := galNormSq_incl_galFlatOp_le' hS (r := r + 1) (by omega)
  obtain ⟨C_fl_diff, hCfldiff_pos, hfl_diff⟩ := galFlatOp_sub_galNormSq_le hS (r := r + 1) (by omega)
  obtain ⟨C_hm, hChm_pos, hmul_hm⟩ := hmLeRaw_mul_hm hlo hlt (m := r) (by omega)
  refine ⟨max (max (max P1 P2) P3) 0, max (max Q1 Q2) Q3,
    hQ1_2.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro N hN Q P s_e hQ hP s₀n s₀ hs_lt hsn_lt hs_len hsn_len hs_lim lamn Bn lam B
    hlam_anti hB_anti hlam_all hB_all hlam_cont hB_cont hlam_pos
    hlamn_anti hBn_anti hlamn_all hBn_all hlamn_cont hBn_cont hlamn_pos hcoeff_lim
    csmn crn csm cr hpt hptn hpert_lim Fn F AF hAF hF_cont hF_hm1 hF_meas hFn_cont hFn_hm hFn_meas hF_lim
  dsimp only
  intro ε hε
  have hQ1 : Q1 ≤ Q := ((le_max_left _ _).trans (le_max_left _ _)).trans hQ
  have hQ2 : Q2 ≤ Q := ((le_max_right _ _).trans (le_max_left _ _)).trans hQ
  have hQ3 : Q3 ≤ Q := (le_max_right _ _).trans hQ
  have hQpos : 0 < Q := by linarith [hQ1_2.trans hQ1]
  have hQ1_ge : 1 ≤ Q := by linarith [hQ1_2.trans hQ1]
  have hP1 : P1 ≤ P := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hP
  have hP2 : P2 ≤ P := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hP
  have hP3 : P3 ≤ P := ((le_max_right _ _).trans (le_max_left _ _)).trans hP
  have hP0 : 0 ≤ P := (le_max_right _ _).trans hP
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hε0 : 0 ≤ Q ^ (-P) := (Real.rpow_pos_of_pos hQpos _).le
  have hε_le1 : Q ^ (-P) ≤ 1 := by
    rw [Real.rpow_neg hQpos.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hQ1_ge hP0)
  have hwt1_nn : ∀ (a b : ℝ) (s : ℝ), s ∈ Icc a b → (0 : ℝ) ≤ (fun _ => (1 : ℝ)) s := fun _ _ _ _ => zero_le_one
  have hwt1_mono : ∀ (a b : ℝ), MonotoneOn (fun _ : ℝ => (1 : ℝ)) (Icc a b) := fun _ _ _ _ _ _ _ => le_rfl
  have hAF' : 0 ≤ AF * 1 := by simpa only [mul_one] using hAF
  have hpt_r : RawPertOK S.P.lo S.P.hi N r (Icc s₀ s_e) (Q ^ (-P)) csm cr (fun _ _ _ => 0) :=
    rawPertOK_zero_mono (Nat.le_succ r) hpt
  have hF_hm : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) AF :=
    fun s hm => hmLeRaw_mono_order (Nat.le_succ r) (hF_hm1 s hm)
  -- Uniform `L^∞` convergence of `fK → f` and `fnK → fn` (for passing `K → ∞` at the end!)
  have happ_f := happ hN hQ3 hP3 hs_lt.le hs_len hlam_anti hB_anti hlam_all hB_all (hwt1_nn _ _) (hwt1_mono _ _)
    hpt_r hAF hF_cont (fun s hm => by simpa only [mul_one] using hF_hm s hm) hF_meas
    hlam_cont hB_cont hlam_pos (fun s hm => by simpa only [mul_one] using hF_hm s hm) hAF'
  have happ_fn : ∀ n,
      let f_n := earlyHighSol ϱ hS hN (by omega) (hsn_lt n).le (hlamn_cont n) (hBn_cont n) (hlamn_pos n)
        (hptn n) hAF (hFn_cont n) (hFn_hm n) (hFn_meas n)
      (∀ K ≥ 2 * N, ∀ s (hs_m : s ∈ Icc (s₀n n) s_e), ∀ q ∈ (univ : Set ℝ) ×ˢ S.P.E,
        |galSynth N K r (galHighSolOf ϱ hS K hN (by omega) (hsn_lt n).le (hlamn_cont n) (hBn_cont n) (hlamn_pos n)
            (hptn n) hAF (hFn_cont n) (hFn_hm n) (hFn_meas n) ⟨s, hs_m⟩) q - f_n s q| ≤
          C_0 * Q ^ C_c * ((N : ℝ) / K) * AF) ∧
      (∀ s ∈ Icc (s₀n n) s_e, ContinuousOn (f_n s) (univ ×ˢ S.P.E)) := by
    intro n
    have h1 := happ hN hQ3 hP3 (hsn_lt n).le (hsn_len n) (hlamn_anti n) (hBn_anti n) (hlamn_all n) (hBn_all n)
      (hwt1_nn _ _) (hwt1_mono _ _) (hptn n) hAF (hFn_cont n)
      (fun s hm => by simpa only [mul_one] using hFn_hm n s hm) (hFn_meas n)
      (hlamn_cont n) (hBn_cont n) (hlamn_pos n)
      (fun s hm => by simpa only [mul_one] using hFn_hm n s hm) hAF'
    dsimp only at h1
    have heq_n : earlyHighSol ϱ hS hN (by omega) (hsn_lt n).le (hlamn_cont n) (hBn_cont n) (hlamn_pos n)
        (hptn n) hAF' (hFn_cont n) (fun s hm => by simpa only [mul_one] using hFn_hm n s hm) (hFn_meas n) =
        earlyHighSol ϱ hS hN (by omega) (hsn_lt n).le (hlamn_cont n) (hBn_cont n) (hlamn_pos n)
        (hptn n) hAF (hFn_cont n) (hFn_hm n) (hFn_meas n) := earlyHighSol_bound_indep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    refine ⟨fun K hK s hs_m q hq => ?_, fun s hs_m => by rw [← heq_n]; exact (h1.2.2.1 s hs_m).1⟩
    have h2 := h1.2.1 K hK s hs_m q hq
    have hUeq : galHighSolOf ϱ hS K hN (by omega) (hsn_lt n).le (hlamn_cont n) (hBn_cont n) (hlamn_pos n)
        (hptn n) hAF' (hFn_cont n) (fun s hm => by simpa only [mul_one] using hFn_hm n s hm) (hFn_meas n) =
        galHighSolOf ϱ hS K hN (by omega) (hsn_lt n).le (hlamn_cont n) (hBn_cont n) (hlamn_pos n)
        (hptn n) hAF (hFn_cont n) (hFn_hm n) (hFn_meas n) :=
      galHighSolOf_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (galHighSolOf_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _)
        (galHighSolOf_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    rw [heq_n, hUeq] at h2
    simpa only [hs_m, ↓reduceDIte, mul_one] using h2
  -- Positive lower bound on `lam` (`lam_min := lam s_e / 2 > 0`) and `L := s_e - s₀ > 0`
  set lam_min : ℝ := lam s_e / 2
  have hlam_min_pos : 0 < lam_min := half_pos (hlam_pos s_e (right_mem_Icc.2 hs_lt.le))
  have hlam_ge : ∀ s ∈ Icc s₀ s_e, lam_min ≤ lam s := fun s hm => by
    have h1 := hlam_anti hm (right_mem_Icc.2 hs_lt.le) hm.2
    have h2 := hlam_pos s_e (right_mem_Icc.2 hs_lt.le)
    dsimp [lam_min]; linarith
  set L : ℝ := s_e - s₀
  have hL_pos : 0 < L := sub_pos.2 hs_lt
  set M_U : ℝ := Q ^ C_E1 * AF
  have hMU_nn : 0 ≤ M_U := by dsimp [M_U]; positivity
  -- Pick universal constant `C_tot > 0` controlling all 4 residual terms in `√(galNormSq_r)`!
  set C_tr : ℝ := ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r + C_hm)
  have hCtr_pos : 0 < C_tr := by dsimp [C_tr]; positivity
  set C_1 : ℝ := √C_fl_diff * ((1 + Q ^ C_B_pow) + Q ^ C_lam_pow + lam_min⁻¹) * M_U
  set C_2 : ℝ := √C_fl_op * ((Q ^ C_lam_pow + 1) * (1 + Q ^ C_B_pow)) * M_U
  set C_3 : ℝ := ((r + 1 : ℕ) : ℝ) ^ 3 * ((2 : ℝ) ^ r + C_hm) * (2 * M_U)
  set C_4 : ℝ := ((r + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * (1 + AF)
  set C_tot : ℝ := 3 * (C_1 + C_2 + C_3 + C_4 + 1)
  have hCtot_pos : 0 < C_tot := by dsimp [C_tot, C_1, C_2, C_3, C_4]; positivity
  -- Target residual smallness `δ > 0`: `Q ^ C_E * (C_tot * δ) ≤ ε` AND `δ ≤ lam_min`!
  set δ : ℝ := min (ε / (Q ^ C_E * C_tot)) (min lam_min (1 / 2))
  have hδ_pos : 0 < δ := by
    have hQE_pos : 0 < Q ^ C_E := Real.rpow_pos_of_pos hQpos C_E
    exact lt_min (by positivity) (lt_min hlam_min_pos (by norm_num))
  have hδ_le_lam : δ ≤ lam_min := (min_le_right _ _).trans (min_le_left _ _)
  -- Choose `n₀` simultaneously making `|1 - L / L_n| ≤ δ`, coeff diff `≤ δ`, pert diff `≤ δ`, `Fn - F ≤ δ`!
  have hratio_lim : Tendsto (fun n => L / (s_e - s₀n n)) atTop (𝓝 1) := by
    have hLn_lim : Tendsto (fun n => s_e - s₀n n) atTop (𝓝 L) :=
      tendsto_const_nhds.sub hs_lim
    rw [← div_self hL_pos.ne']
    exact tendsto_const_nhds.div hLn_lim hL_pos.ne'
  obtain ⟨n1, hn1⟩ := Metric.tendsto_atTop.1 hratio_lim δ hδ_pos
  obtain ⟨n2, hn2⟩ := hcoeff_lim δ hδ_pos
  obtain ⟨n3, hn3⟩ := hpert_lim δ hδ_pos
  obtain ⟨n4, hn4⟩ := hF_lim δ hδ_pos
  refine ⟨max (max n1 n2) (max n3 n4), fun n hn τ hτ => ?_⟩
  have hn_1 : n1 ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn_2 : n2 ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn_3 : n3 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_4 : n4 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  set L_n : ℝ := s_e - s₀n n
  have hLn_pos : 0 < L_n := sub_pos.2 (hsn_lt n)
  set c_r : ℝ := L / L_n
  have hcr_pos : 0 < c_r := div_pos hL_pos hLn_pos
  have hcr_diff : |1 - c_r| ≤ δ := by
    have h1 := hn1 n hn_1; rw [Real.dist_eq, abs_sub_comm] at h1; exact h1.le
  -- Affine map `φ : ℝ → ℝ`, `φ σ = c_r * σ + (s₀ - c_r * s₀n n)` mapping `Icc (s₀n n) s_e` onto `Icc s₀ s_e`!
  let φ : ℝ → ℝ := fun σ => c_r * σ + (s₀ - c_r * s₀n n)
  have hLn_ne : s_e - s₀n n ≠ 0 := hLn_pos.ne'
  have hφ_timeI : ∀ t ∈ Icc (0 : ℝ) 1, φ (timeIRaw (s₀n n) s_e t) = timeIRaw s₀ s_e t := fun t _ => by
    dsimp only [φ, timeIRaw, c_r, L, L_n]; field_simp [hLn_ne]; ring
  have hφ_s0 : φ (s₀n n) = s₀ := by dsimp only [φ]; ring
  have hφ_mem : ∀ σ ∈ Icc (s₀n n) s_e, φ σ ∈ Icc s₀ s_e := fun σ hσ => by
    have ht_mem : (σ - s₀n n) / L_n ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 hσ.1) hLn_pos.le, (div_le_one hLn_pos).2 (by dsimp [L_n]; linarith [hσ.2])⟩
    have hσ_eq : σ = timeIRaw (s₀n n) s_e ((σ - s₀n n) / L_n) := by
      dsimp only [timeIRaw, L_n]; field_simp [hLn_ne]; ring
    have hφ_eq : φ σ = timeIRaw s₀ s_e ((σ - s₀n n) / L_n) := by
      conv_lhs => rw [hσ_eq]
      exact hφ_timeI _ ht_mem
    rw [hφ_eq]; exact timeIRaw_mem_Icc hs_lt.le ht_mem
  have hlamn_ge : ∀ σ ∈ Icc (s₀n n) s_e, lam_min ≤ lamn n σ := fun σ hσ => by
    have ht_mem : (σ - s₀n n) / L_n ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 hσ.1) hLn_pos.le, (div_le_one hLn_pos).2 (by dsimp [L_n]; linarith [hσ.2])⟩
    have hσ_eq : σ = timeIRaw (s₀n n) s_e ((σ - s₀n n) / L_n) := by
      dsimp only [timeIRaw, L_n]; field_simp [hLn_ne]; ring
    have hφ_eq : φ σ = timeIRaw s₀ s_e ((σ - s₀n n) / L_n) := by
      conv_lhs => rw [hσ_eq]
      exact hφ_timeI _ ht_mem
    have hc := (hn2 n hn_2 ((σ - s₀n n) / L_n) ht_mem).1
    rw [← hσ_eq, ← hφ_eq] at hc
    have hlu := hlam_anti (hφ_mem σ hσ) (right_mem_Icc.2 hs_lt.le) (hφ_mem σ hσ).2
    have hsub : lam (φ σ) - lamn n σ ≤ δ := by linarith [(abs_le.1 hc).1]
    dsimp [lam_min] at hδ_le_lam ⊢; linarith
  -- For every `K ≥ 2 * N`, prove `HmLeRaw r (f_n_K (timeIRaw (s₀n n) s_e τ) - f_K (timeIRaw s₀ s_e τ)) ε` via `earlyHighSol_unifHmTendsto_galK`!
  have ht_n_mem : timeIRaw (s₀n n) s_e τ ∈ Icc (s₀n n) s_e := timeIRaw_mem_Icc (hsn_lt n).le hτ
  have ht_mem : timeIRaw s₀ s_e τ ∈ Icc s₀ s_e := timeIRaw_mem_Icc hs_lt.le hτ
  have hδ_eps : Q ^ C_E * C_tot * δ ≤ ε := by
    have hQE_pos : 0 < Q ^ C_E := Real.rpow_pos_of_pos hQpos C_E
    have hδ_le : δ ≤ ε / (Q ^ C_E * C_tot) := min_le_left _ _
    calc Q ^ C_E * C_tot * δ ≤ Q ^ C_E * C_tot * (ε / (Q ^ C_E * C_tot)) :=
          mul_le_mul_of_nonneg_left hδ_le (by positivity)
      _ = ε := by field_simp [hQE_pos.ne', hCtot_pos.ne']
  have hK_bd : ∀ K ≥ 2 * N,
      HmLeRaw (N : ℝ) S.P.lo S.P.hi r
        (fun p =>
          galSynth N K r (galHighSolOf ϱ hS K hN (by omega) (hsn_lt n).le (hlamn_cont n) (hBn_cont n) (hlamn_pos n)
            (hptn n) hAF (hFn_cont n) (hFn_hm n) (hFn_meas n) ⟨timeIRaw (s₀n n) s_e τ, ht_n_mem⟩) p -
          galSynth N K r (galHighSolOf ϱ hS K hN (by omega) hs_lt.le hlam_cont hB_cont hlam_pos
            hpt_r hAF hF_cont hF_hm hF_meas ⟨timeIRaw s₀ s_e τ, ht_mem⟩) p) ε := fun K _hK =>
    earlyHighSol_unifHmTendsto_galK ϱ hS hr hN hQpos hε_le1 hChm_pos hCfldiff_pos hCflop_pos
      hlam_min_pos hMU_nn hAF hδ_pos hs_lt (hsn_lt n) hcr_diff
      hlam_cont hB_cont hlam_pos hlam_all hB_all hlam_ge
      (hlamn_cont n) (hBn_cont n) (hlamn_pos n) (hBn_all n) hlamn_ge
      hpt hpt_r (hptn n) hF_cont hF_hm1 hF_hm hF_meas (hFn_cont n) (hFn_hm n) (hFn_meas n)
      (hn2 n hn_2) (hn3 n hn_3) (hn4 n hn_4) (hmul_hm N hN)
      (fun h1 h2 U => hfl_diff hN h1 h2 U) (fun h1 hB1 U => hfl_op hN h1 hB1 U)
      (fun u hu => by
        set U1 := galHighSolOf ϱ hS K hN (by omega : 3 ≤ r + 1) hs_lt.le hlam_cont hB_cont hlam_pos
          hpt hAF hF_cont hF_hm1 hF_meas
        have h1 := hwb1 hN hQ2 hP2 hs_lt.le hs_len hlam_cont hB_cont hlam_anti hB_anti hlam_all hB_all
          (hwt1_nn _ _) (hwt1_mono _ _) hpt hAF hF_cont (fun a ha => by simpa only [mul_one] using hF_hm1 a ha) hF_meas
          U1 (galHighSolOf_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _) (galHighSolOf_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _) u hu
        simpa only [mul_one] using h1)
      (fun hAG hGc hGhm hGm W hW0 hWeq s hs_m => by
        have h1 := hwb hN hQ1 hP1 (hsn_lt n).le (hsn_len n) (hlamn_cont n) (hBn_cont n)
          (hlamn_anti n) (hBn_anti n) (hlamn_all n) (hBn_all n) (hwt1_nn _ _) (hwt1_mono _ _)
          (hptn n) hAG hGc (fun σ hσ => by simpa only [mul_one] using hGhm σ hσ) hGm W hW0 hWeq s hs_m
        simpa only [mul_one] using h1)
      hδ_eps hτ ht_n_mem ht_mem
  have heq_f : earlyHighSol ϱ hS hN (by omega) hs_lt.le hlam_cont hB_cont hlam_pos hpt_r hAF' hF_cont
      (fun s hm => by simpa only [mul_one] using hF_hm s hm) hF_meas =
      earlyHighSol ϱ hS hN (by omega) hs_lt.le hlam_cont hB_cont hlam_pos hpt_r hAF hF_cont hF_hm hF_meas :=
    earlyHighSol_bound_indep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hfc : ContinuousOn (fun p =>
      earlyHighSol ϱ hS hN (by omega) (hsn_lt n).le (hlamn_cont n) (hBn_cont n) (hlamn_pos n) (hptn n) hAF
        (hFn_cont n) (hFn_hm n) (hFn_meas n) (timeIRaw (s₀n n) s_e τ) p -
      earlyHighSol ϱ hS hN (by omega) hs_lt.le hlam_cont hB_cont hlam_pos hpt_r hAF hF_cont hF_hm hF_meas
        (timeIRaw s₀ s_e τ) p) (univ ×ˢ S.P.E) :=
    ((happ_fn n).2 _ ht_n_mem).sub (by rw [← heq_f]; exact (happ_f.2.2.1 _ ht_mem).1)
  refine hmLeRaw_of_tendsto_uniform (Nat.cast_pos.2 (by omega)) hlo hlt hε.le
    (Cn := fun _ => ε) tendsto_const_nhds hfc
    (fn := fun j p =>
      galSynth N (2 * N + j) r (galHighSolOf ϱ hS (2 * N + j) hN (by omega) (hsn_lt n).le (hlamn_cont n) (hBn_cont n) (hlamn_pos n)
        (hptn n) hAF (hFn_cont n) (hFn_hm n) (hFn_meas n) ⟨timeIRaw (s₀n n) s_e τ, ht_n_mem⟩) p -
      galSynth N (2 * N + j) r (galHighSolOf ϱ hS (2 * N + j) hN (by omega) hs_lt.le hlam_cont hB_cont hlam_pos
        hpt_r hAF hF_cont hF_hm hF_meas ⟨timeIRaw s₀ s_e τ, ht_mem⟩) p)
    (fun j => hK_bd (2 * N + j) (Nat.le_add_right _ _))
    (fun δ' hδ' => by
      set M_u : ℝ := 2 * (C_0 * Q ^ C_c * (N : ℝ) * AF)
      obtain ⟨j₀, hj₀⟩ := exists_nat_gt (M_u / δ')
      refine ⟨j₀, fun j hj q hq => ?_⟩
      set K := 2 * N + j
      have hK2N : 2 * N ≤ K := Nat.le_add_right _ _
      have hKpos : (0 : ℝ) < (K : ℕ) := Nat.cast_pos.2 (by omega)
      have h1 := (happ_fn n).1 K hK2N (timeIRaw (s₀n n) s_e τ) ht_n_mem q hq
      have h2 := happ_f.2.1 K hK2N (timeIRaw s₀ s_e τ) ht_mem q hq
      dsimp only at h2
      have hUeq : galHighSolOf ϱ hS K hN (by omega) hs_lt.le hlam_cont hB_cont hlam_pos hpt_r hAF' hF_cont
          (fun s hm => by simpa only [mul_one] using hF_hm s hm) hF_meas =
          galHighSolOf ϱ hS K hN (by omega) hs_lt.le hlam_cont hB_cont hlam_pos hpt_r hAF hF_cont hF_hm hF_meas :=
        galHighSolOf_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (galHighSolOf_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _)
          (galHighSolOf_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      rw [heq_f, hUeq] at h2
      simp only [ht_mem, ↓reduceDIte, mul_one] at h2
      have htri : ∀ a b c d : ℝ, |(a - b) - (c - d)| ≤ |a - c| + |b - d| := fun a b c d => by
        calc |(a - b) - (c - d)| = |(a - c) + -(b - d)| := by ring_nf
          _ ≤ |a - c| + |-(b - d)| := abs_add_le _ _
          _ = |a - c| + |b - d| := by rw [abs_neg]
      refine (htri _ _ _ _).trans ((add_le_add h1 h2).trans ?_)
      have hrew : C_0 * Q ^ C_c * ((N : ℝ) / K) * AF + C_0 * Q ^ C_c * ((N : ℝ) / K) * AF = M_u / (K : ℕ) := by
        dsimp [M_u]; ring
      rw [hrew, div_le_iff₀ hKpos]
      have hlt' : M_u / δ' < (K : ℕ) := lt_of_lt_of_le hj₀ (by exact_mod_cast (hj.trans (Nat.le_add_left j (2 * N))))
      have h3 := (div_lt_iff₀ hδ').1 hlt'; linarith)

end SQG.Cyl
