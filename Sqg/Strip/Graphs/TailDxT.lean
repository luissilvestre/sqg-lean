/-
Helper for `Sqg/Strip/Graphs.lean` (`kernel_cut_vs_full` Part 3, Lemma `l:kernel` paragraph 2):
Proves the `O(A / d)` `H^m` difference bound between `dxT (some d) 1 P Z q` and
`dxT none 1 P Z q` uniformly in `N ≥ N₀` and `d ≥ d₀`:
1. `contDiffOn_ball_integral_of_dominated`: local dominated differentiation under a Bochner
   integral with separate `k = 0` and `1 ≤ k ≤ m` dominating functions (so `1 ≤ k` bounds are
   completely independent of the upper cutoff `d₂`).
2. `norm_iteratedFDeriv_invRad_le`: homogeneity + compactness bound
   `‖D^k ((u² + v²)^(-1/2))‖ ≤ M_k |u|^{-(k+1)}` for `|v| ≤ |u|`, `u ≠ 0`.
3. `norm_iteratedFDeriv_tailKernel_le`: `O(|a₀.1 - q'.1|^{-2})` bound on all derivatives of order
   `1 ≤ k ≤ m + 1` of the tail difference kernel `w(x - x') / √((x-x')² + (γ(y)-y'+Ze(x,γ(y))-Ze(x',y'))²)`
   for `a ∈ Metric.ball a₀ 1`.
4. `schur_tail_L2`: period-uniform cylinder Schur's test `‖(1_{|u| > a} |u|⁻²) * |q|‖_{L²(μ)} ≤ (8 hi / a) ‖q‖_{L²(μ)}`.
5. `ibp_dxy_cyl`: integration by parts on the cylinder `[0, 2πN] × E` for `C^m` `PerX N` functions
   against `IsTest` functions.
6. `tail_dxT_diff_and_limit`: combines (1)–(5) to prove uniform Cauchy convergence `dxT_d → dxT_∞`
   and the `O(A / d)` `H^m` weak-derivative bound for `dxT (some d) - dxT none`.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Sqg.Strip.Graphs.FlatCut
import Sqg.Strip.Graphs.StripExt
import Sqg.Strip.Graphs.KernelTL2

open Real Set MeasureTheory Filter
open scoped ContDiff Topology Pointwise ENNReal

noncomputable section

namespace SQG.TailDxT

private lemma gevreyBump_zero_of_ge_one (ϱ : GevreyBump) {s : ℝ} (hs : 1 ≤ |s|) :
    ϱ.toFun s = 0 := by
  obtain ⟨r, hr, hsupp⟩ := ϱ.support
  exact hsupp s (by linarith)

/-! ### 1. Local Dominated Differentiation Under Bochner Integrals (Separate `k = 0` & `k ≥ 1` Bounds) -/

/-- Dominated differentiation of a parametric Bochner integral on an open ball `Metric.ball a₀ r`,
allowing separate dominating functions `B₀` (for `j = 0`) and `B₁` (for `1 ≤ j ≤ k`).
This lets the `1 ≤ j ≤ k` derivative bounds be independent of any upper cutoff `d₂`! -/
theorem contDiffOn_ball_integral_of_dominated {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {B₀ B₁ : α → ℝ} (hB₀_int : Integrable B₀ μ) (hB₁_int : Integrable B₁ μ)
    {a₀ : ℝ × ℝ} {r : ℝ} (hr : 0 < r) :
    ∀ (k : ℕ) (F : (ℝ × ℝ) → α → E),
      (∀ z, ContDiffOn ℝ (k : ℕ) (fun x => F x z) (Metric.ball a₀ r)) →
      (∀ j ≤ k, ∀ a ∈ Metric.ball a₀ r,
        AEStronglyMeasurable (fun z => iteratedFDeriv ℝ j (fun x => F x z) a) μ) →
      (∀ᵐ z ∂μ, ∀ a ∈ Metric.ball a₀ r, ‖F a z‖ ≤ B₀ z) →
      (∀ j, 1 ≤ j → j ≤ k → ∀ᵐ z ∂μ, ∀ a ∈ Metric.ball a₀ r,
        ‖iteratedFDeriv ℝ j (fun x => F x z) a‖ ≤ B₁ z) →
      ContDiffOn ℝ (k : ℕ) (fun a => ∫ z, F a z ∂μ) (Metric.ball a₀ r) ∧
      (∀ a ∈ Metric.ball a₀ r, ‖∫ z, F a z ∂μ‖ ≤ ∫ z, B₀ z ∂μ) ∧
      (∀ j, 1 ≤ j → j ≤ k → ∀ a ∈ Metric.ball a₀ r,
        ‖iteratedFDeriv ℝ j (fun a => ∫ z, F a z ∂μ) a‖ ≤ ∫ z, B₁ z ∂μ) := by
  let _ := hr
  intro k
  revert hB₀_int
  induction k generalizing E B₀ with
  | zero =>
    intro hB₀_int F hF_cd hF_meas hF_bd0 _
    let U : Set (ℝ × ℝ) := Metric.ball a₀ r
    have hU_open : IsOpen U := Metric.isOpen_ball
    have hmeas0 : ∀ a ∈ U, AEStronglyMeasurable (fun z => F a z) μ := fun a ha => by
      have hm := hF_meas 0 le_rfl a ha
      have heq : (fun z => F a z) = fun z => iteratedFDeriv ℝ 0 (fun x => F x z) a Fin.elim0 := by
        funext z; simp [iteratedFDeriv_zero_apply]
      rw [heq]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) E Fin.elim0).continuous.comp_aestronglyMeasurable hm
    have hcont : ContinuousOn (fun a => ∫ z, F a z ∂μ) U := fun a ha => by
      have hca : ContinuousAt (fun x => ∫ z, F x z ∂μ) a :=
        continuousAt_of_dominated (bound := B₀)
          (by filter_upwards [hU_open.mem_nhds ha] with x hx using hmeas0 x hx)
          (by
            filter_upwards [hU_open.mem_nhds ha] with x hx
            filter_upwards [hF_bd0] with z hz using hz x hx)
          hB₀_int
          (Eventually.of_forall fun z => (contDiffOn_zero.1 (hF_cd z)).continuousAt (hU_open.mem_nhds ha))
      exact hca.continuousWithinAt
    refine ⟨contDiffOn_zero.2 hcont, fun a ha => ?_, fun j hj1 hj0 => by omega⟩
    calc ‖∫ z, F a z ∂μ‖ ≤ ∫ z, ‖F a z‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, B₀ z ∂μ := integral_mono_ae
          (hB₀_int.mono' (hmeas0 a ha) (hF_bd0.mono fun z hz => hz a ha)).norm hB₀_int
          (hF_bd0.mono fun z hz => hz a ha)
  | succ k ih =>
    intro hB₀_int F hF_cd hF_meas hF_bd0 hF_bd1
    let U : Set (ℝ × ℝ) := Metric.ball a₀ r
    have hU_open : IsOpen U := Metric.isOpen_ball
    let G : (ℝ × ℝ) → α → ((ℝ × ℝ) →L[ℝ] E) := fun a z => fderiv ℝ (fun x => F x z) a
    have hG_cd : ∀ z, ContDiffOn ℝ (k : ℕ) (fun a => G a z) U := fun z => by
      have h1 : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) (fun a => F a z) U := by
        simpa [Nat.cast_succ] using hF_cd z
      have h2 := ((contDiffOn_succ_iff_fderivWithin hU_open.uniqueDiffOn).1 h1).2.2
      exact h2.congr fun x hx => (fderivWithin_of_isOpen hU_open hx).symm
    have hG_meas : ∀ j ≤ k, ∀ a ∈ U,
        AEStronglyMeasurable (fun z => iteratedFDeriv ℝ j (fun x => G x z) a) μ := by
      intro j hj a ha
      have hm := hF_meas (j + 1) (Nat.succ_le_succ hj) a ha
      have heq' : (fun z => iteratedFDeriv ℝ j (fun x => G x z) a) =
          fun z => (continuousMultilinearCurryRightEquiv' ℝ j (ℝ × ℝ) E)
            (iteratedFDeriv ℝ (j + 1) (fun x => F x z) a) := by
        funext z
        change iteratedFDeriv ℝ j (fderiv ℝ (fun x => F x z)) a = _
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
          LinearIsometryEquiv.apply_symm_apply]
      rw [heq']
      exact (continuousMultilinearCurryRightEquiv' ℝ j (ℝ × ℝ) E).continuous.comp_aestronglyMeasurable hm
    have hG_bd0 : ∀ᵐ z ∂μ, ∀ a ∈ U, ‖G a z‖ ≤ B₁ z := by
      filter_upwards [hF_bd1 1 le_rfl (Nat.succ_le_succ (Nat.zero_le k))] with z hz a ha
      simpa [G, norm_iteratedFDeriv_one] using hz a ha
    have hG_bd1 : ∀ j, 1 ≤ j → j ≤ k → ∀ᵐ z ∂μ, ∀ a ∈ U,
        ‖iteratedFDeriv ℝ j (fun x => G x z) a‖ ≤ B₁ z := by
      intro j _ hjk
      filter_upwards [hF_bd1 (j + 1) (Nat.succ_pos j) (Nat.succ_le_succ hjk)] with z hz a ha
      dsimp only [G]
      rw [norm_iteratedFDeriv_fderiv]
      exact hz a ha
    obtain ⟨hG_int_cd, hG_int_bd0, hG_int_bd1⟩ :=
      ih (E := (ℝ × ℝ) →L[ℝ] E) (B₀ := B₁) hB₁_int G hG_cd hG_meas hG_bd0 hG_bd1
    have hmeas0 : ∀ a ∈ U, AEStronglyMeasurable (fun z => F a z) μ := fun a ha => by
      have hm := hF_meas 0 (Nat.zero_le _) a ha
      have heq : (fun z => F a z) = fun z => iteratedFDeriv ℝ 0 (fun x => F x z) a Fin.elim0 := by
        funext z; simp [iteratedFDeriv_zero_apply]
      rw [heq]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) E Fin.elim0).continuous.comp_aestronglyMeasurable hm
    have hG_meas0 : ∀ a ∈ U, AEStronglyMeasurable (fun z => G a z) μ := fun a ha => by
      have hm := hG_meas 0 (Nat.zero_le _) a ha
      have heq : (fun z => G a z) = fun z => iteratedFDeriv ℝ 0 (fun x => G x z) a Fin.elim0 := by
        funext z; simp [iteratedFDeriv_zero_apply]
      rw [heq]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ((ℝ × ℝ) →L[ℝ] E) Fin.elim0).continuous.comp_aestronglyMeasurable hm
    have hhasFDeriv : ∀ a ∈ U, HasFDerivAt (fun x => ∫ z, F x z ∂μ) (∫ z, G a z ∂μ) a := by
      intro a ha
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.1 hU_open a ha
      exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
        (F := F) (F' := G) (s := Metric.ball a ε) (x₀ := a) (bound := B₁)
        (Metric.ball_mem_nhds a hε_pos)
        (by filter_upwards [Metric.ball_mem_nhds a hε_pos] with x hx using hmeas0 x (hε_sub hx))
        (hB₀_int.mono' (hmeas0 a ha) (hF_bd0.mono fun z hz => hz a ha))
        (hG_meas0 a ha)
        (by filter_upwards [hG_bd0] with z hz x hx using hz x (hε_sub hx))
        hB₁_int
        (Eventually.of_forall fun z x hx =>
          ((hF_cd z).differentiableOn (by simp) x (hε_sub hx)).differentiableAt
            (hU_open.mem_nhds (hε_sub hx)) |>.hasFDerivAt)
    have hF_cd_succ : ContDiffOn ℝ (k + 1 : ℕ) (fun a => ∫ z, F a z ∂μ) U := by
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hU_open.uniqueDiffOn]
      refine ⟨fun a ha => (hhasFDeriv a ha).differentiableAt.differentiableWithinAt,
        fun h => absurd h (by simp), ?_⟩
      exact hG_int_cd.congr fun a ha => by
        rw [fderivWithin_of_isOpen hU_open ha, (hhasFDeriv a ha).fderiv]
    refine ⟨hF_cd_succ, fun a ha => ?_, fun j hj1 hjk a ha => ?_⟩
    · calc ‖∫ z, F a z ∂μ‖ ≤ ∫ z, ‖F a z‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ z, B₀ z ∂μ := integral_mono_ae
            (hB₀_int.mono' (hmeas0 a ha) (hF_bd0.mono fun z hz => hz a ha)).norm hB₀_int
            (hF_bd0.mono fun z hz => hz a ha)
    · cases j with
      | zero => omega
      | succ j' =>
        have hj'_le : j' ≤ k := Nat.le_of_succ_le_succ hjk
        have hloc_fd : fderiv ℝ (fun x => ∫ z, F x z ∂μ) =ᶠ[𝓝 a] fun x => ∫ z, G x z ∂μ := by
          filter_upwards [hU_open.mem_nhds ha] with x hx using (hhasFDeriv x hx).fderiv
        rw [norm_iteratedFDeriv_fderiv.symm, (hloc_fd.iteratedFDeriv ℝ j').eq_of_nhds]
        rcases Nat.eq_zero_or_pos j' with rfl | hj'_pos
        · simpa [norm_iteratedFDeriv_zero] using hG_int_bd0 a ha
        · exact hG_int_bd1 j' hj'_pos hj'_le a ha

/-! ### 2. Homogeneity + Compactness Bound for `Φ(u, v) = (u² + v²)^(-1/2)` -/

/-- The 2D potential kernel `Φ(u, v) = (u² + v²)^(-1/2)` on `ℝ²`. -/
def invRad (p : ℝ × ℝ) : ℝ := (p.1 ^ 2 + p.2 ^ 2) ^ (-1 / 2 : ℝ)

lemma invRad_eq_inv_sqrt (u v : ℝ) : invRad (u, v) = (√(u ^ 2 + v ^ 2))⁻¹ := by
  dsimp only [invRad]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
  norm_num

lemma contDiffOn_invRad : ContDiffOn ℝ ∞ invRad {p : ℝ × ℝ | p.1 ≠ 0} := by
  intro p hp
  have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
    have h1 : 0 < p.1 ^ 2 := sq_pos_of_ne_zero hp
    linarith [sq_nonneg p.2]
  have hsum : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) p :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffAt
  have hrpow : ContDiffAt ℝ ∞ (fun t : ℝ => t ^ (-1 / 2 : ℝ)) (p.1 ^ 2 + p.2 ^ 2) :=
    Real.contDiffAt_rpow_const_of_ne (p := (-1 / 2 : ℝ)) hpos.ne'
  exact (hrpow.comp p hsum).contDiffWithinAt

/-- Homogeneity + compactness bound for all derivatives of `invRad`:
for every `k : ℕ`, there is `M_k ≥ 0` such that for all `u ≠ 0` and `|v| ≤ |u|`,
`‖iteratedFDeriv ℝ k invRad (u, v)‖ ≤ M_k * |u|⁻¹ ^ (k + 1)`. -/
theorem norm_iteratedFDeriv_invRad_le (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u v : ℝ), u ≠ 0 → |v| ≤ |u| →
      ‖iteratedFDeriv ℝ k invRad (u, v)‖ ≤ M * |u|⁻¹ ^ (k + 1) := by
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage continuous_fst
  let K : Set (ℝ × ℝ) := ({(-1 : ℝ), (1 : ℝ)} : Set ℝ) ×ˢ Icc (-1) 1
  have hK_comp : IsCompact K := (isCompact_singleton.union isCompact_singleton).prod isCompact_Icc
  have hK_sub : K ⊆ U := fun p hp => by
    rcases hp.1 with h1 | h1
    · change p.1 ≠ 0; rw [h1]; norm_num
    · change p.1 ≠ 0; rw [h1]; norm_num
  have hcont_norm : ContinuousOn (fun p : ℝ × ℝ => ‖iteratedFDeriv ℝ k invRad p‖) K := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => ‖iteratedFDerivWithin ℝ k invRad U p‖) U :=
      (contDiffOn_invRad.continuousOn_iteratedFDerivWithin (m := k) (by simp)
        hU_open.uniqueDiffOn).norm
    refine (h1.mono hK_sub).congr fun p hp => ?_
    change ‖iteratedFDeriv ℝ k invRad p‖ = ‖iteratedFDerivWithin ℝ k invRad U p‖
    rw [iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) k hU_open (hK_sub hp)]
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hcont_norm
  refine ⟨max 0 M, le_max_left _ _, fun u v hu hvu => ?_⟩
  have hu_pos : 0 < |u| := abs_pos.2 hu
  let t : ℝ := |u|
  let p : ℝ × ℝ := (u / t, v / t)
  have hp_K : p ∈ K := by
    refine ⟨?_, ?_⟩
    · rcases lt_or_gt_of_ne hu with hneg | hpos
      · left; dsimp only [p, t]; rw [abs_of_neg hneg, div_neg, div_self hu]
      · right; dsimp only [p, t]; change u / |u| = 1; rw [abs_of_pos hpos, div_self hu]
    · apply abs_le.1; dsimp only [p, t]; rw [abs_div, abs_of_pos hu_pos, div_le_one hu_pos]; exact hvu
  have hp_U : p ∈ U := hK_sub hp_K
  have htp : t • p = (u, v) := by
    ext
    · simp [p, t, mul_div_cancel₀ _ hu_pos.ne']
    · simp [p, t, mul_div_cancel₀ _ hu_pos.ne']
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := t • ContinuousLinearMap.id ℝ (ℝ × ℝ)
  have hhom : ∀ q ∈ U, invRad (L q) = t⁻¹ * invRad q := by
    intro q hq
    have hq_pos : 0 < q.1 ^ 2 + q.2 ^ 2 := by
      have : 0 < q.1 ^ 2 := sq_pos_of_ne_zero hq
      linarith [sq_nonneg q.2]
    dsimp only [invRad, L]
    change ((t * q.1) ^ 2 + (t * q.2) ^ 2) ^ (-1 / 2 : ℝ) = t⁻¹ * (q.1 ^ 2 + q.2 ^ 2) ^ (-1 / 2 : ℝ)
    have hfac : (t * q.1) ^ 2 + (t * q.2) ^ 2 = t ^ 2 * (q.1 ^ 2 + q.2 ^ 2) := by ring
    rw [hfac, Real.mul_rpow (sq_nonneg t) hq_pos.le]
    have ht2 : (t ^ 2) ^ (-1 / 2 : ℝ) = t⁻¹ := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul hu_pos.le]
      norm_num
      rw [Real.rpow_neg_one]
    rw [ht2]
  have hloc : (invRad ∘ ⇑L) =ᶠ[𝓝 p] fun q => t⁻¹ • invRad q := by
    filter_upwards [hU_open.mem_nhds hp_U] with q hq
    exact hhom q hq
  have hL_p : L p = (u, v) := htp
  have hinv_cd_p : ContDiffAt ℝ (k : ℕ) invRad p :=
    (contDiffOn_invRad.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt (hU_open.mem_nhds hp_U)
  have hcomp_lhs : iteratedFDeriv ℝ k (invRad ∘ ⇑L) p =
      (t ^ k) • iteratedFDeriv ℝ k invRad (u, v) := by
    have h2 : iteratedFDeriv ℝ k (invRad ∘ ⇑L) p =
        (iteratedFDeriv ℝ k invRad (L p)).compContinuousLinearMap (fun _ => L) := by
      have hpre_eq : L ⁻¹' U = U := by
        ext q; change t * q.1 ≠ 0 ↔ q.1 ≠ 0
        exact ⟨fun h h0 => h (by rw [h0, mul_zero]), fun h => mul_ne_zero hu_pos.ne' h⟩
      have h3 := L.iteratedFDerivWithin_comp_right
        (contDiffOn_invRad.of_le (WithTop.coe_le_coe.2 le_top))
        hU_open.uniqueDiffOn (by rw [hpre_eq]; exact hU_open.uniqueDiffOn)
        (x := p) (i := k) (by rw [hL_p]; exact hu) le_rfl
      rw [hpre_eq, iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) k hU_open hp_U,
        iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) k hU_open (by rw [hL_p]; exact hu)] at h3
      exact h3
    rw [h2, hL_p]
    ext v_vec
    change (iteratedFDeriv ℝ k invRad (u, v)) (fun j => t • v_vec j) =
      t ^ k * (iteratedFDeriv ℝ k invRad (u, v)) v_vec
    rw [ContinuousMultilinearMap.map_smul_univ]
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcomp_rhs : iteratedFDeriv ℝ k (invRad ∘ ⇑L) p =
      t⁻¹ • iteratedFDeriv ℝ k invRad p := by
    rw [(hloc.iteratedFDeriv ℝ k).eq_of_nhds]
    exact iteratedFDeriv_const_smul_apply (a := t⁻¹) hinv_cd_p
  have heq_f : iteratedFDeriv ℝ k invRad (u, v) =
      (t⁻¹ ^ (k + 1)) • iteratedFDeriv ℝ k invRad p := by
    have h1 : (t ^ k) • iteratedFDeriv ℝ k invRad (u, v) = t⁻¹ • iteratedFDeriv ℝ k invRad p :=
      hcomp_lhs.symm.trans hcomp_rhs
    calc iteratedFDeriv ℝ k invRad (u, v)
        = (t ^ k)⁻¹ • ((t ^ k) • iteratedFDeriv ℝ k invRad (u, v)) := by
            rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero k hu_pos.ne'), one_smul]
      _ = (t ^ k)⁻¹ • (t⁻¹ • iteratedFDeriv ℝ k invRad p) := by rw [h1]
      _ = (t⁻¹ ^ (k + 1)) • iteratedFDeriv ℝ k invRad p := by
            rw [smul_smul, ← inv_pow, ← pow_succ]
  rw [heq_f, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hMp : ‖iteratedFDeriv ℝ k invRad p‖ ≤ max 0 M := by
    have h1 := hM p hp_K
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_right _ _)
  calc t⁻¹ ^ (k + 1) * ‖iteratedFDeriv ℝ k invRad p‖
      ≤ t⁻¹ ^ (k + 1) * max 0 M := by gcongr
    _ = max 0 M * |u|⁻¹ ^ (k + 1) := by dsimp only [t]; ring

/-! ### 3. Smooth Tail Difference Kernel Derivative Bounds (`1 ≤ k ≤ m + 1`) -/

/-- Smooth 1D clamping function `clampY hi`: `C^∞` on `ℝ`, equal to `y` for `|y| ≤ hi + 1/4`,
and `|clampY hi y| ≤ hi + 1/2` for ALL `y ∈ ℝ`, with globally bounded derivatives of every order! -/
def clampY (hi : ℝ) (hhi : 0 < hi) : ℝ → ℝ :=
  let b : ContDiffBump (0 : ℝ) := ⟨hi + 1 / 4, hi + 1 / 2, by linarith, by linarith⟩
  fun y => y * b y

lemma clampY_props {hi : ℝ} (hhi : 0 < hi) :
    ContDiff ℝ ∞ (clampY hi hhi) ∧
    (∀ y : ℝ, |y| ≤ hi + 1 / 4 → clampY hi hhi y = y) ∧
    (∀ y : ℝ, |clampY hi hhi y| ≤ hi + 1 / 2) ∧
    (∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, ‖iteratedFDeriv ℝ k (clampY hi hhi) y‖ ≤ M) := by
  let b : ContDiffBump (0 : ℝ) := ⟨hi + 1 / 4, hi + 1 / 2, by linarith, by linarith⟩
  have hcd : ContDiff ℝ ∞ (clampY hi hhi) := contDiff_id.mul b.contDiff
  have heq : ∀ y : ℝ, |y| ≤ hi + 1 / 4 → clampY hi hhi y = y := fun y hy => by
    dsimp only [clampY]
    have hmem : y ∈ Metric.closedBall (0 : ℝ) b.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact hy
    rw [b.one_of_mem_closedBall hmem, mul_one]
  have hbd : ∀ y : ℝ, |clampY hi hhi y| ≤ hi + 1 / 2 := fun y => by
    dsimp only [clampY]
    by_cases hy : |y| < hi + 1 / 2
    · rw [abs_mul, abs_of_nonneg b.nonneg]
      calc |y| * b y ≤ |y| * 1 := mul_le_mul_of_nonneg_left b.le_one (abs_nonneg y)
        _ = |y| := mul_one _
        _ ≤ hi + 1 / 2 := hy.le
    · push Not at hy
      have hnot : y ∉ Metric.ball (0 : ℝ) b.rOut := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact not_lt.2 hy
      have h0 : b y = 0 := by
        by_contra hne
        exact hnot (b.support_eq ▸ Function.mem_support.2 hne)
      rw [h0, mul_zero, abs_zero]; linarith
  have hder : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, ‖iteratedFDeriv ℝ k (clampY hi hhi) y‖ ≤ M := by
    intro k
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-(hi + 1)) (hi + 1))
      (hcd.continuous_iteratedFDeriv (m := k) (by simp)).norm.continuousOn
    refine ⟨max 0 M, le_max_left _ _, fun y => ?_⟩
    by_cases hy : |y| ≤ hi + 1
    · have h1 := hM y (abs_le.1 hy)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_right _ _)
    · push Not at hy
      have hopen : IsOpen ((Icc (-(hi + 1 / 2)) (hi + 1 / 2))ᶜ : Set ℝ) := isClosed_Icc.isOpen_compl
      have hmem : y ∈ ((Icc (-(hi + 1 / 2)) (hi + 1 / 2))ᶜ : Set ℝ) := fun h => by
        linarith [abs_le.2 h]
      have hloc : clampY hi hhi =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hmem] with s hs
        dsimp only [clampY]
        have hs_ge : hi + 1 / 2 ≤ |s| := by
          by_contra hlt; push Not at hlt; exact hs (abs_le.1 hlt.le)
        have hnot : s ∉ Metric.ball (0 : ℝ) b.rOut := by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact not_lt.2 hs_ge
        have h0 : b s = 0 := by
          by_contra hne
          exact hnot (b.support_eq ▸ Function.mem_support.2 hne)
        rw [h0, mul_zero]
      rw [(hloc.iteratedFDeriv ℝ k).eq_of_nhds]
      have h0 : iteratedFDeriv ℝ k (fun _ : ℝ => (0 : ℝ)) y = 0 := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · ext; simp
        · exact congrFun (iteratedFDeriv_const_of_ne hk.ne' (0 : ℝ)) y
      rw [h0, norm_zero]
      exact le_max_left _ _
  exact ⟨hcd, heq, hbd, hder⟩

/-- Derivative bound for `x ↦ ϱ((x.1 - x') / d)` of order `j ≥ 1`: vanishes for `|x.1 - x'| < d/2`
or `|x.1 - x'| ≥ d`, and satisfies `‖D^j‖ ≤ M_j * |x.1 - x'|⁻¹ ^ j` everywhere! -/
lemma norm_iteratedFDeriv_bump_shift_le (ϱ : GevreyBump) (j : ℕ) (hj : 1 ≤ j) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (d : ℝ), 0 < d → ∀ (x' : ℝ) (a : ℝ × ℝ),
      ‖iteratedFDeriv ℝ j (fun x : ℝ × ℝ => ϱ.toFun ((x.1 - x') / d)) a‖ ≤
        if |a.1 - x'| < d / 2 then 0 else M * |a.1 - x'|⁻¹ ^ j := by
  obtain ⟨r, hr1, hr0⟩ := ϱ.support
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1) 1) (ϱ.smooth.continuous_iteratedFDeriv (m := j) (by simp)).norm.continuousOn
  refine ⟨max 0 M0, le_max_left _ _, fun d hd x' a => ?_⟩
  let f : ℝ × ℝ → ℝ := fun x => ϱ.toFun ((x.1 - x') / d)
  by_cases hlt_half : |a.1 - x'| < d / 2
  · simp only [hlt_half, ↓reduceIte]
    have hopen : IsOpen {x : ℝ × ℝ | |x.1 - x'| < d / 2} :=
      isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
    have hloc : f =ᶠ[𝓝 a] fun _ => (1 : ℝ) := by
      filter_upwards [hopen.mem_nhds hlt_half] with x hx
      dsimp only [f]
      apply ϱ.one
      rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]; linarith
    rw [(hloc.iteratedFDeriv ℝ j).eq_of_nhds, congrFun (iteratedFDeriv_const_of_ne (by omega : j ≠ 0) (1 : ℝ)) a,
      Pi.zero_apply, norm_zero]
  · simp only [hlt_half, ↓reduceIte]
    push Not at hlt_half
    by_cases hge_d : d ≤ |a.1 - x'|
    · have hopen : IsOpen {x : ℝ × ℝ | r * d < |x.1 - x'|} :=
        isOpen_lt continuous_const (continuous_abs.comp (continuous_fst.sub continuous_const))
      have hmem : r * d < |a.1 - x'| := by nlinarith
      have hloc : f =ᶠ[𝓝 a] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hmem] with x hx
        dsimp only [f]
        apply hr0
        rw [abs_div, abs_of_pos hd, le_div_iff₀ hd]; exact hx.le
      rw [(hloc.iteratedFDeriv ℝ j).eq_of_nhds, congrFun (iteratedFDeriv_const_of_ne (by omega : j ≠ 0) (0 : ℝ)) a,
        Pi.zero_apply, norm_zero]
      have : 0 ≤ max 0 M0 := le_max_left _ _
      positivity
    · push Not at hge_d
      let L : (ℝ × ℝ) →L[ℝ] ℝ := d⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ
      have hL_norm : ‖L‖ ≤ d⁻¹ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        change |d⁻¹ * v.1| ≤ d⁻¹ * ‖v‖
        rw [abs_mul, abs_of_pos (inv_pos.2 hd)]
        exact mul_le_mul_of_nonneg_left (le_max_left |v.1| |v.2|) (by positivity)
      have hf_eq : f = (fun s => ϱ.toFun (s + (-x' / d))) ∘ ⇑L := by
        ext x; dsimp only [f, L, Function.comp_apply]
        change ϱ.toFun ((x.1 - x') / d) = ϱ.toFun (d⁻¹ * x.1 + -x' / d)
        congr 1; ring
      change ‖iteratedFDeriv ℝ j f a‖ ≤ _
      rw [hf_eq]
      have hcomp := L.iteratedFDeriv_comp_right
        (f := fun s => ϱ.toFun (s + (-x' / d)))
        ((ϱ.smooth.comp (contDiff_id.add contDiff_const)).of_le (WithTop.coe_le_coe.2 le_top))
        a (i := j) le_rfl
      rw [hcomp, iteratedFDeriv_comp_add_right (𝕜 := ℝ) j (f := ϱ.toFun) (-x' / d) (L a)]
      have harg : L a + (-x' / d) = (a.1 - x') / d := by
        change d⁻¹ * a.1 + -x' / d = (a.1 - x') / d; ring
      rw [harg]
      have harg_Icc : (a.1 - x') / d ∈ Icc (-1) 1 := by
        apply abs_le.1; rw [abs_div, abs_of_pos hd, div_le_one hd]; exact hge_d.le
      have hM_at : ‖iteratedFDeriv ℝ j ϱ.toFun ((a.1 - x') / d)‖ ≤ max 0 M0 := by
        have h1 := hM0 _ harg_Icc
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans (le_max_right _ _)
      have hcn : ‖(iteratedFDeriv ℝ j ϱ.toFun ((a.1 - x') / d)).compContinuousLinearMap (fun _ => L)‖ ≤
          ‖iteratedFDeriv ℝ j ϱ.toFun ((a.1 - x') / d)‖ * ‖L‖ ^ j := by
        have h1 := (iteratedFDeriv ℝ j ϱ.toFun ((a.1 - x') / d)).norm_compContinuousLinearMap_le (fun _ => L)
        simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h1
      have ha_pos : 0 < |a.1 - x'| := by linarith
      have hd_inv : d⁻¹ ≤ |a.1 - x'|⁻¹ := inv_anti₀ ha_pos hge_d.le
      calc ‖(iteratedFDeriv ℝ j ϱ.toFun ((a.1 - x') / d)).compContinuousLinearMap (fun _ => L)‖
          ≤ ‖iteratedFDeriv ℝ j ϱ.toFun ((a.1 - x') / d)‖ * ‖L‖ ^ j := hcn
        _ ≤ max 0 M0 * (|a.1 - x'|⁻¹) ^ j := by
            have h1 : ‖L‖ ^ j ≤ (|a.1 - x'|⁻¹) ^ j :=
              pow_le_pow_left₀ (norm_nonneg L) (hL_norm.trans hd_inv) j
            exact mul_le_mul hM_at h1 (pow_nonneg (norm_nonneg L) j) (le_max_left _ _)

/-- Master derivative bound for the smooth tail difference kernel:
`K_{d₁, d₂}(x; q') := (2π)⁻¹ * (ϱ((x.1 - q'.1)/d₁) - ϱ((x.1 - q'.1)/d₂)) * invRad (x.1 - q'.1, γ x.2 - q'.2 + Ze (x.1, γ x.2) - Ze q')`.
For `d₀ := max (4 * (hi + 1)) 12 ≤ d₁ ≤ d₂`, `‖D^i Ze‖ ≤ 1/4` (`i ≤ m + 2`), `|q'.2| ≤ hi`:
1. `x ↦ K_{d₁, d₂}(x; q')` is globally `C^{m+1}` on `ℝ²`;
2. For all `a₀ ∈ ℝ²`, `a ∈ Metric.ball a₀ 1`, and `1 ≤ k ≤ m + 1`:
   `‖iteratedFDeriv ℝ k (K_{d₁, d₂}(·; q')) a‖ ≤ C_m * (if |a₀.1 - q'.1| ≤ d₁ / 3 then 0 else (|a₀.1 - q'.1| ^ 2)⁻¹)`. -/
theorem tailKernel_contDiff_and_bound (ϱ : GevreyBump) {hi : ℝ} (hhi : 0 < hi) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d₁ d₂ : ℝ}, max (4 * (hi + 1)) 12 ≤ d₁ → d₁ ≤ d₂ →
      ∀ {Ze : ℝ × ℝ → ℝ}, ContDiff ℝ (m + 2 : ℕ) Ze →
        (∀ i ≤ m + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze q‖ ≤ 1 / 4) →
      ∀ (q' : ℝ × ℝ), |q'.2| ≤ hi →
        let K : ℝ × ℝ → ℝ := fun x =>
          (2 * π)⁻¹ * (ϱ.toFun ((x.1 - q'.1) / d₁) - ϱ.toFun ((x.1 - q'.1) / d₂)) *
            invRad (x.1 - q'.1, clampY hi hhi x.2 - q'.2 + Ze (x.1, clampY hi hhi x.2) - Ze q')
        ContDiff ℝ (m + 1 : ℕ) K ∧
        (∀ (a₀ a : ℝ × ℝ), a ∈ Metric.ball a₀ 1 →
          |K a| ≤ if |a₀.1 - q'.1| ≤ d₂ + 2 then (2 * π)⁻¹ * 2 else 0) ∧
        (∀ (a₀ a : ℝ × ℝ), a ∈ Metric.ball a₀ 1 → ∀ k : ℕ, 1 ≤ k → k ≤ m + 1 →
          ‖iteratedFDeriv ℝ k K a‖ ≤
            C * (if |a₀.1 - q'.1| ≤ d₁ / 3 then 0 else (|a₀.1 - q'.1| ^ 2)⁻¹)) := by
  -- Pre-collect finite `k ≤ m + 1` constants for `invRad`, `clampY`, `ϱ`!
  obtain ⟨hγ_cd, _, hγ_bd, hγ_der⟩ := clampY_props hhi
  choose Mφ hMφ_nn hMφ using fun k : ℕ => norm_iteratedFDeriv_invRad_le k
  choose Mγ hMγ_nn hMγ using hγ_der
  choose Mϱ hMϱ_nn hMϱ using fun k : ℕ => norm_iteratedFDeriv_bump_shift_le ϱ (k + 1) (Nat.succ_pos k)
  let Mφ_max : ℝ := (Finset.range (m + 2)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ Mφ
  have hMφ_max_nn : 0 ≤ Mφ_max := le_trans (hMφ_nn 0) (Finset.le_sup' Mφ (Finset.mem_range.2 (Nat.succ_pos _)))
  have hMφ_le : ∀ j ≤ m + 1, Mφ j ≤ Mφ_max := fun j hj =>
    Finset.le_sup' Mφ (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  let Mγ_max : ℝ := max 1 ((Finset.range (m + 2)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ Mγ)
  have hMγ_ge1 : 1 ≤ Mγ_max := le_max_left _ _
  have hMγ_le : ∀ j ≤ m + 1, Mγ j ≤ Mγ_max := fun j hj =>
    (Finset.le_sup' Mγ (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).trans (le_max_right _ _)
  let Mϱ_max : ℝ := max 1 ((Finset.range (m + 2)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ Mϱ)
  have hMϱ_ge1 : 1 ≤ Mϱ_max := le_max_left _ _
  have hMϱ_le : ∀ j, 1 ≤ j → j ≤ m + 1 → Mϱ (j - 1) ≤ Mϱ_max := fun j _ hj =>
    (Finset.le_sup' Mϱ (Finset.mem_range.2 (by omega))).trans (le_max_right _ _)
  -- Derivative bound `D` for `g(x) = (x.1 - q'.1, γ(x.2) - q'.2 + Ze(x.1, γ(x.2)) - Ze(q'))`:
  -- For `1 ≤ i ≤ m + 1`, `‖D^i (x.1, γ x.2)‖ ≤ max 1 Mγ_max = Mγ_max`,
  -- so `‖D^i (Ze ∘ (x.1, γ x.2))‖ ≤ i! * (1/4) * Mγ_max^i`, and `‖D^i g‖ ≤ D^i` for `D := (m+1)! * 2 * Mγ_max`!
  let D : ℝ := ((m + 1).factorial : ℝ) * 4 * Mγ_max
  have hD_ge1 : 1 ≤ D := by
    have hfac : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + 1)
    dsimp only [D]; nlinarith
  let C : ℝ := (2 * π)⁻¹ * ((2 : ℝ) ^ (m + 1)) * (2 * Mϱ_max) *
    (max 1 (((m + 1).factorial : ℝ) * Mφ_max * D ^ (m + 1))) * 4 + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ max 1 (((m + 1).factorial : ℝ) * Mφ_max * D ^ (m + 1)) := le_trans zero_le_one (le_max_left _ _)
    dsimp only [C]; positivity
  refine ⟨C, hC_pos, ?_⟩
  intro d₁ d₂ hd₁ hd12 Ze hZe_cd hZe_bd q' hq' K
  have hd₁_hi : 4 * (hi + 1) ≤ d₁ := (le_max_left _ _).trans hd₁
  have hd₁_12 : 12 ≤ d₁ := (le_max_right _ _).trans hd₁
  have hd₁_pos : 0 < d₁ := by linarith
  have hd₂_pos : 0 < d₂ := by linarith
  let w : ℝ × ℝ → ℝ := fun x => ϱ.toFun ((x.1 - q'.1) / d₁) - ϱ.toFun ((x.1 - q'.1) / d₂)
  let h_map : ℝ × ℝ → ℝ × ℝ := fun x => (x.1, clampY hi hhi x.2)
  let g : ℝ × ℝ → ℝ × ℝ := fun x => (x.1 - q'.1, clampY hi hhi x.2 - q'.2 + Ze (h_map x) - Ze q')
  have hw_cd : ContDiff ℝ ∞ w :=
    (ϱ.smooth.comp ((contDiff_fst.sub contDiff_const).div_const d₁)).sub
      (ϱ.smooth.comp ((contDiff_fst.sub contDiff_const).div_const d₂))
  have hh_cd : ContDiff ℝ ∞ h_map := contDiff_fst.prodMk (hγ_cd.comp contDiff_snd)
  have hg_cd : ContDiff ℝ (m + 1 : ℕ) g := by
    have h1 : ContDiff ℝ (m + 1 : ℕ) (fun x : ℝ × ℝ => x.1 - q'.1) :=
      (contDiff_fst.sub contDiff_const).of_le (WithTop.coe_le_coe.2 le_top)
    have h2 : ContDiff ℝ (m + 1 : ℕ) (fun x : ℝ × ℝ => clampY hi hhi x.2 - q'.2 + Ze (h_map x) - Ze q') :=
      ((((hγ_cd.comp contDiff_snd).of_le (WithTop.coe_le_coe.2 le_top)).sub contDiff_const).add
        ((hZe_cd.of_le (Nat.cast_le.2 (by omega))).comp
          (hh_cd.of_le (WithTop.coe_le_coe.2 le_top)))).sub contDiff_const
    exact h1.prodMk h2
  -- Key vanishing: `w x = 0` for `|x.1 - q'.1| < d₁ / 2`!
  have hw_zero_near : ∀ x : ℝ × ℝ, |x.1 - q'.1| < d₁ / 2 → w x = 0 := fun x hx => by
    have h1 : |(x.1 - q'.1) / d₁| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hd₁_pos, div_le_iff₀ hd₁_pos]; linarith
    have h2 : |(x.1 - q'.1) / d₂| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hd₂_pos, div_le_iff₀ hd₂_pos]; linarith
    dsimp only [w]; rw [ϱ.one _ h1, ϱ.one _ h2, sub_self]
  have hw_le2 : ∀ x : ℝ × ℝ, |w x| ≤ 2 := fun x => by
    dsimp only [w]
    have h1 := ϱ.range ((x.1 - q'.1) / d₁); have h2 := ϱ.range ((x.1 - q'.1) / d₂)
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1.1, abs_of_nonneg h2.1]; linarith)
  -- `K` is globally `C^{m+1}`: near `|x.1 - q'.1| < d₁ / 2`, `K = 0` identically; on `|x.1 - q'.1| > d₁ / 4`,
  -- `(g x).1 = x.1 - q'.1 ≠ 0`, so `invRad ∘ g` is `C^{m+1}`!
  have hK_cd : ContDiff ℝ (m + 1 : ℕ) K := by
    rw [contDiff_iff_contDiffAt]
    intro a
    by_cases hlt : |a.1 - q'.1| < d₁ / 2
    · have hopen : IsOpen {x : ℝ × ℝ | |x.1 - q'.1| < d₁ / 2} :=
        isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
      have hloc : K =ᶠ[𝓝 a] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hlt] with x hx
        change (2 * π)⁻¹ * w x * _ = 0
        rw [hw_zero_near x hx, mul_zero, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hloc
    · push Not at hlt
      have hne : (g a).1 ≠ 0 := by
        change a.1 - q'.1 ≠ 0
        intro h0; rw [h0, abs_zero] at hlt; linarith
      have hinv_at : ContDiffAt ℝ (m + 1 : ℕ) invRad (g a) :=
        (contDiffOn_invRad.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
          ((isOpen_ne.preimage continuous_fst).mem_nhds hne)
      have hcomp_at : ContDiffAt ℝ (m + 1 : ℕ) (invRad ∘ g) a :=
        hinv_at.comp a hg_cd.contDiffAt
      exact (contDiffAt_const.mul ((hw_cd.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt)).mul hcomp_at
  refine ⟨hK_cd, ?_, ?_⟩
  · -- `k = 0` compact-support bound `|K a| ≤ if |a₀.1 - q'.1| ≤ d₂ + 2 then (2π)⁻¹ * 2 else 0`
    intro a₀ a ha
    have hdist : |a.1 - a₀.1| < 1 := by
      have h1 : ‖a - a₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using ha
      exact lt_of_le_of_lt (le_max_left |a.1 - a₀.1| |a.2 - a₀.2|) h1
    by_cases hle : |a₀.1 - q'.1| ≤ d₂ + 2
    · simp only [hle, ↓reduceIte]
      by_cases hnear : |a.1 - q'.1| < d₁ / 2
      · change |(2 * π)⁻¹ * w a * _| ≤ _
        rw [hw_zero_near a hnear, mul_zero, zero_mul, abs_zero]; positivity
      · push Not at hnear
        have hu_gt1 : 1 ≤ |a.1 - q'.1| := by linarith
        have hinv_le1 : |invRad (g a)| ≤ 1 := by
          rw [invRad_eq_inv_sqrt, abs_of_nonneg (by positivity)]
          have hge1 : 1 ≤ √((g a).1 ^ 2 + (g a).2 ^ 2) := by
            calc (1 : ℝ) ≤ |a.1 - q'.1| := hu_gt1
              _ = √((a.1 - q'.1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
              _ ≤ √((g a).1 ^ 2 + (g a).2 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (g a).2])
          exact inv_le_one_of_one_le₀ hge1
        dsimp only [K]
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
        calc (2 * π)⁻¹ * |w a| * |invRad (g a)|
            ≤ (2 * π)⁻¹ * 2 * 1 := by
              have := hw_le2 a; gcongr
          _ = (2 * π)⁻¹ * 2 := mul_one _
    · push Not at hle
      simp only [not_le.2 hle, ↓reduceIte]
      have ha_gt : d₂ < |a.1 - q'.1| := by
        have htri : |a₀.1 - q'.1| ≤ |a.1 - q'.1| + |a.1 - a₀.1| := by
          have : a₀.1 - q'.1 = (a.1 - q'.1) - (a.1 - a₀.1) := by ring
          rw [this]; exact abs_sub _ _
        linarith
      have h1 : ϱ.toFun ((a.1 - q'.1) / d₁) = 0 :=
        gevreyBump_zero_of_ge_one ϱ (by rw [abs_div, abs_of_pos hd₁_pos, one_le_div hd₁_pos]; linarith)
      have h2 : ϱ.toFun ((a.1 - q'.1) / d₂) = 0 :=
        gevreyBump_zero_of_ge_one ϱ (by rw [abs_div, abs_of_pos hd₂_pos, one_le_div hd₂_pos]; linarith)
      dsimp only [K]; rw [h1, h2, sub_self, mul_zero, zero_mul, abs_zero]
  · -- `1 ≤ k ≤ m + 1` derivative bound `O(|a₀.1 - q'.1|⁻²)`!
    intro a₀ a ha k hk1 hkm
    have hdist : |a.1 - a₀.1| < 1 := by
      have h1 : ‖a - a₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using ha
      exact lt_of_le_of_lt (le_max_left |a.1 - a₀.1| |a.2 - a₀.2|) h1
    by_cases hnear0 : |a₀.1 - q'.1| ≤ d₁ / 3
    · simp only [hnear0, ↓reduceIte, mul_zero]
      have hnear_a : |a.1 - q'.1| < d₁ / 2 := by
        have htri : |a.1 - q'.1| ≤ |a₀.1 - q'.1| + |a.1 - a₀.1| := by
          have : a.1 - q'.1 = (a₀.1 - q'.1) + (a.1 - a₀.1) := by ring
          rw [this]; exact abs_add_le _ _
        linarith
      have hopen : IsOpen {x : ℝ × ℝ | |x.1 - q'.1| < d₁ / 2} :=
        isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
      have hloc : K =ᶠ[𝓝 a] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hnear_a] with x hx
        change (2 * π)⁻¹ * w x * _ = 0
        rw [hw_zero_near x hx, mul_zero, zero_mul]
      rw [(hloc.iteratedFDeriv ℝ k).eq_of_nhds, congrFun (iteratedFDeriv_const_of_ne (by omega : k ≠ 0) (0 : ℝ)) a,
        Pi.zero_apply, norm_zero]
    · push Not at hnear0
      simp only [not_le.2 hnear0, ↓reduceIte]
      by_cases hnear_a : |a.1 - q'.1| < d₁ / 2
      · have hopen : IsOpen {x : ℝ × ℝ | |x.1 - q'.1| < d₁ / 2} :=
          isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
        have hloc : K =ᶠ[𝓝 a] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hnear_a] with x hx
          change (2 * π)⁻¹ * w x * _ = 0
          rw [hw_zero_near x hx, mul_zero, zero_mul]
        rw [(hloc.iteratedFDeriv ℝ k).eq_of_nhds, congrFun (iteratedFDeriv_const_of_ne (by omega : k ≠ 0) (0 : ℝ)) a,
          Pi.zero_apply, norm_zero]
        positivity
      · push Not at hnear_a
        -- Here `|a.1 - q'.1| ≥ d₁ / 2 ≥ 6` AND `|a₀.1 - q'.1| ≤ |a.1 - q'.1| + 1 ≤ 2 * |a.1 - q'.1|`!
        have hu_pos : 0 < |a.1 - q'.1| := by linarith
        have hu_ge1 : 1 ≤ |a.1 - q'.1| := by linarith
        have ha0_pos : 0 < |a₀.1 - q'.1| := by linarith
        have hcmp_u : |a.1 - q'.1|⁻¹ ≤ 2 * |a₀.1 - q'.1|⁻¹ := by
          have htri : |a₀.1 - q'.1| ≤ 2 * |a.1 - q'.1| := by
            have : a₀.1 - q'.1 = (a.1 - q'.1) - (a.1 - a₀.1) := by ring
            have h1 := abs_sub (a.1 - q'.1) (a.1 - a₀.1)
            rw [← this] at h1; linarith
          calc |a.1 - q'.1|⁻¹ = 2 * (2 * |a.1 - q'.1|)⁻¹ := by field_simp [hu_pos.ne']
            _ ≤ 2 * |a₀.1 - q'.1|⁻¹ := by
                gcongr
        have hcmp_u2 : (|a.1 - q'.1| ^ 2)⁻¹ ≤ 4 * (|a₀.1 - q'.1| ^ 2)⁻¹ := by
          calc (|a.1 - q'.1| ^ 2)⁻¹ = |a.1 - q'.1|⁻¹ ^ 2 := (inv_pow _ 2).symm
            _ ≤ (2 * |a₀.1 - q'.1|⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) hcmp_u 2
            _ = 4 * (|a₀.1 - q'.1| ^ 2)⁻¹ := by rw [mul_pow, inv_pow]; ring
        -- Check `|(g a).2| ≤ |a.1 - q'.1|` so `norm_iteratedFDeriv_invRad_le` applies!
        have hv_le_u : |(g a).2| ≤ |a.1 - q'.1| := by
          have hZ1 : |Ze (h_map a)| ≤ 1 / 4 := by
            simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hZe_bd 0 (Nat.zero_le _) (h_map a)
          have hZ2 : |Ze q'| ≤ 1 / 4 := by
            simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hZe_bd 0 (Nat.zero_le _) q'
          have hγa := hγ_bd a.2
          have htri : |clampY hi hhi a.2 - q'.2 + Ze (h_map a) - Ze q'| ≤
              |clampY hi hhi a.2| + |q'.2| + |Ze (h_map a)| + |Ze q'| := by
            have h1 := abs_sub (clampY hi hhi a.2 - q'.2 + Ze (h_map a)) (Ze q')
            have h2 := abs_add_le (clampY hi hhi a.2 - q'.2) (Ze (h_map a))
            have h3 := abs_sub (clampY hi hhi a.2) q'.2
            linarith
          change |clampY hi hhi a.2 - q'.2 + Ze (h_map a) - Ze q'| ≤ |a.1 - q'.1|
          linarith
        -- Bound `‖D^j g a‖ ≤ D ^ j` for all `1 ≤ j ≤ m + 1`!
        have hg_der_bd : ∀ j, 1 ≤ j → j ≤ m + 1 → ‖iteratedFDeriv ℝ j g a‖ ≤ D ^ j := by
          intro j hj1 hjm
          -- First bound `‖D^i h_map a‖ ≤ Mγ_max` for `1 ≤ i ≤ m + 1`
          have hh_bd : ∀ i, 1 ≤ i → i ≤ m + 1 → ‖iteratedFDeriv ℝ i h_map a‖ ≤ Mγ_max := by
            intro i hi1 him
            have hfst_bd : ‖iteratedFDeriv ℝ i (fun x : ℝ × ℝ => x.1) a‖ ≤ 1 := by
              rcases eq_or_lt_of_le hi1 with rfl | hi_gt1
              · rw [norm_iteratedFDeriv_one]
                have h1 : fderiv ℝ (fun x : ℝ × ℝ => x.1) a = ContinuousLinearMap.fst ℝ ℝ ℝ :=
                  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fderiv
                rw [h1]
                exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
                  simp [Prod.norm_def]
              · have h0 : iteratedFDeriv ℝ i (fun x : ℝ × ℝ => x.1) a = 0 := by
                  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
                  have hfd : fderiv ℝ (fun x : ℝ × ℝ => x.1) = fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ :=
                    funext fun x => (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fderiv
                  rw [show 2 + k = (k + 1) + 1 by omega, iteratedFDeriv_succ_eq_comp_right,
                    Function.comp_apply, hfd,
                    congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (ContinuousLinearMap.fst ℝ ℝ ℝ)) a,
                    Pi.zero_apply]
                  exact map_zero _
                rw [h0, norm_zero]; exact zero_le_one
            have hsnd_bd : ‖iteratedFDeriv ℝ i (fun x : ℝ × ℝ => clampY hi hhi x.2) a‖ ≤ Mγ_max := by
              let sndL : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
              have hcomp := sndL.iteratedFDeriv_comp_right (f := clampY hi hhi)
                (hγ_cd.of_le (WithTop.coe_le_coe.2 le_top)) a (i := i) le_rfl
              have hsn_le : ‖sndL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
                simp [sndL, Prod.norm_def]
              change ‖iteratedFDeriv ℝ i ((clampY hi hhi) ∘ ⇑sndL) a‖ ≤ Mγ_max
              rw [hcomp]
              have hcn := (iteratedFDeriv ℝ i (clampY hi hhi) (sndL a)).norm_compContinuousLinearMap_le (fun _ => sndL)
              simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcn
              calc ‖(iteratedFDeriv ℝ i (clampY hi hhi) (sndL a)).compContinuousLinearMap (fun _ => sndL)‖
                  ≤ ‖iteratedFDeriv ℝ i (clampY hi hhi) (sndL a)‖ * ‖sndL‖ ^ i := hcn
                _ ≤ Mγ i * 1 ^ i := mul_le_mul (hMγ i (sndL a))
                    (pow_le_pow_left₀ (norm_nonneg _) hsn_le i) (pow_nonneg (norm_nonneg _) i) (hMγ_nn i)
                _ = Mγ i := by simp
                _ ≤ Mγ_max := hMγ_le i him
            refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
            have h1 := ContinuousLinearMap.iteratedFDeriv_comp_left
              (ContinuousLinearMap.fst ℝ ℝ ℝ) ((hh_cd.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt (x := a))
              (i := i) le_rfl
            have h2 := ContinuousLinearMap.iteratedFDeriv_comp_left
              (ContinuousLinearMap.snd ℝ ℝ ℝ) ((hh_cd.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt (x := a))
              (i := i) le_rfl
            rw [Prod.norm_def]
            apply max_le
            · have hf1 : (iteratedFDeriv ℝ i h_map a v).1 = iteratedFDeriv ℝ i (fun x : ℝ × ℝ => x.1) a v :=
                (congrFun (congrArg DFunLike.coe h1) v).symm
              rw [hf1]
              exact ((iteratedFDeriv ℝ i (fun x : ℝ × ℝ => x.1) a).le_opNorm v).trans
                (mul_le_mul_of_nonneg_right (hfst_bd.trans hMγ_ge1) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
            · have hf2 : (iteratedFDeriv ℝ i h_map a v).2 = iteratedFDeriv ℝ i (fun x : ℝ × ℝ => clampY hi hhi x.2) a v :=
                (congrFun (congrArg DFunLike.coe h2) v).symm
              rw [hf2]
              exact ((iteratedFDeriv ℝ i (fun x : ℝ × ℝ => clampY hi hhi x.2) a).le_opNorm v).trans
                (mul_le_mul_of_nonneg_right hsnd_bd (Finset.prod_nonneg fun _ _ => norm_nonneg _))
          -- Bound `‖D^j (Ze ∘ h_map) a‖` by `norm_iteratedFDeriv_comp_le`!
          have hZh_bd : ‖iteratedFDeriv ℝ j (Ze ∘ h_map) a‖ ≤
              (j.factorial : ℝ) * (1 / 4) * Mγ_max ^ j := by
            refine norm_iteratedFDeriv_comp_le (N := (m + 1 : ℕ))
              (hZe_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1)))
              (hh_cd.of_le (WithTop.coe_le_coe.2 le_top))
              (by exact_mod_cast hjm) a
              (fun i hi => hZe_bd i (hi.trans (hjm.trans (Nat.le_succ (m + 1)))) (h_map a))
              (fun i hi1 hij => (hh_bd i hi1 (hij.trans hjm)).trans (by
                have : Mγ_max ^ 1 ≤ Mγ_max ^ i := pow_le_pow_right₀ hMγ_ge1 hi1
                simpa using this))
          -- Bound `‖D^j g a‖` by bounding its two components!
          have hg1_bd : ‖iteratedFDeriv ℝ j (fun x : ℝ × ℝ => x.1 - q'.1) a‖ ≤ 1 := by
            have hsub := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := j) (x := a)
              (f := fun x : ℝ × ℝ => x.1) (g := fun _ : ℝ × ℝ => q'.1)
              (contDiff_fst.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt contDiffAt_const
            have h0 : iteratedFDeriv ℝ j (fun _ : ℝ × ℝ => q'.1) a = 0 :=
              congrFun (iteratedFDeriv_const_of_ne (by omega : j ≠ 0) q'.1) a
            change ‖iteratedFDeriv ℝ j ((fun x : ℝ × ℝ => x.1) - (fun _ => q'.1)) a‖ ≤ 1
            rw [hsub, h0, sub_zero]
            rcases eq_or_lt_of_le hj1 with rfl | hj_gt1
            · rw [norm_iteratedFDeriv_one]
              have h1 : fderiv ℝ (fun x : ℝ × ℝ => x.1) a = ContinuousLinearMap.fst ℝ ℝ ℝ :=
                (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fderiv
              rw [h1]
              exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
                simp [Prod.norm_def]
            · have h0 : iteratedFDeriv ℝ j (fun x : ℝ × ℝ => x.1) a = 0 := by
                obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
                have hfd : fderiv ℝ (fun x : ℝ × ℝ => x.1) = fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ :=
                  funext fun x => (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fderiv
                rw [show 2 + k = (k + 1) + 1 by omega, iteratedFDeriv_succ_eq_comp_right,
                  Function.comp_apply, hfd,
                  congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (ContinuousLinearMap.fst ℝ ℝ ℝ)) a,
                  Pi.zero_apply]
                exact map_zero _
              rw [h0, norm_zero]
              exact zero_le_one
          have hg2_bd : ‖iteratedFDeriv ℝ j (fun x : ℝ × ℝ => clampY hi hhi x.2 - q'.2 + Ze (h_map x) - Ze q') a‖ ≤
              Mγ_max + (j.factorial : ℝ) * (1 / 4) * Mγ_max ^ j := by
            have hcd_γ : ContDiffAt ℝ (j : ℕ) (fun x : ℝ × ℝ => clampY hi hhi x.2) a :=
              ((hγ_cd.comp contDiff_snd).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
            have hcd_Zh : ContDiffAt ℝ (j : ℕ) (Ze ∘ h_map) a :=
              ((hZe_cd.of_le (Nat.cast_le.2 (by omega))).comp
                (hh_cd.of_le (WithTop.coe_le_coe.2 le_top))).contDiffAt
            have hcd_sum : ContDiffAt ℝ (j : ℕ) ((fun x : ℝ × ℝ => clampY hi hhi x.2) + (Ze ∘ h_map)) a :=
              hcd_γ.add hcd_Zh
            have heq_f : (fun x : ℝ × ℝ => clampY hi hhi x.2 - q'.2 + Ze (h_map x) - Ze q') =
                ((fun x : ℝ × ℝ => clampY hi hhi x.2) + (Ze ∘ h_map)) + (fun _ => -q'.2 - Ze q') := by
              ext x; simp [Function.comp_apply]; ring
            rw [heq_f, iteratedFDeriv_add_apply hcd_sum contDiffAt_const,
              congrFun (iteratedFDeriv_const_of_ne (by omega : j ≠ 0) (-q'.2 - Ze q')) a, Pi.zero_apply, add_zero,
              iteratedFDeriv_add_apply hcd_γ hcd_Zh]
            have hγ2 : ‖iteratedFDeriv ℝ j (fun x : ℝ × ℝ => clampY hi hhi x.2) a‖ ≤ Mγ_max := by
              let sndL : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
              have hcomp := sndL.iteratedFDeriv_comp_right (f := clampY hi hhi)
                (hγ_cd.of_le (WithTop.coe_le_coe.2 le_top)) a (i := j) le_rfl
              have hsn_le : ‖sndL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
                simp [sndL, Prod.norm_def]
              change ‖iteratedFDeriv ℝ j ((clampY hi hhi) ∘ ⇑sndL) a‖ ≤ Mγ_max
              rw [hcomp]
              have hcn := (iteratedFDeriv ℝ j (clampY hi hhi) (sndL a)).norm_compContinuousLinearMap_le (fun _ => sndL)
              simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcn
              calc ‖(iteratedFDeriv ℝ j (clampY hi hhi) (sndL a)).compContinuousLinearMap (fun _ => sndL)‖
                  ≤ ‖iteratedFDeriv ℝ j (clampY hi hhi) (sndL a)‖ * ‖sndL‖ ^ j := hcn
                _ ≤ Mγ j * 1 ^ j := mul_le_mul (hMγ j (sndL a))
                    (pow_le_pow_left₀ (norm_nonneg _) hsn_le j) (pow_nonneg (norm_nonneg _) j) (hMγ_nn j)
                _ = Mγ j := by simp
                _ ≤ Mγ_max := hMγ_le j hjm
            exact (norm_add_le _ _).trans (add_le_add hγ2 hZh_bd)
          -- Compare `max 1 (Mγ_max + j! * (1/4) * Mγ_max^j) ≤ D ^ j`!
          have hcomp_le_D : Mγ_max + (j.factorial : ℝ) * (1 / 4) * Mγ_max ^ j ≤ D ^ j := by
            have hfac_le : (j.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
              exact_mod_cast Nat.factorial_le hjm
            have hfac_ge1 : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by
              exact_mod_cast Nat.factorial_pos (m + 1)
            have hMγ_pow : Mγ_max ≤ Mγ_max ^ j := by
              simpa using pow_le_pow_right₀ hMγ_ge1 hj1
            have h1 : Mγ_max + (j.factorial : ℝ) * (1 / 4) * Mγ_max ^ j ≤
                (((m + 1).factorial : ℝ) * 4) * Mγ_max ^ j := by
              have hpow_nn : 0 ≤ Mγ_max ^ j := by positivity
              nlinarith
            have h2 : (((m + 1).factorial : ℝ) * 4) ≤ (((m + 1).factorial : ℝ) * 4) ^ j := by
              have hbase : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) * 4 := by linarith
              simpa using pow_le_pow_right₀ hbase hj1
            calc Mγ_max + (j.factorial : ℝ) * (1 / 4) * Mγ_max ^ j
                ≤ (((m + 1).factorial : ℝ) * 4) * Mγ_max ^ j := h1
              _ ≤ (((m + 1).factorial : ℝ) * 4) ^ j * Mγ_max ^ j := by gcongr
              _ = D ^ j := by dsimp only [D]; rw [← mul_pow]
          refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
          have h1 := ContinuousLinearMap.iteratedFDeriv_comp_left
            (ContinuousLinearMap.fst ℝ ℝ ℝ) (hg_cd.contDiffAt (x := a)) (i := j) (Nat.cast_le.2 hjm)
          have h2 := ContinuousLinearMap.iteratedFDeriv_comp_left
            (ContinuousLinearMap.snd ℝ ℝ ℝ) (hg_cd.contDiffAt (x := a)) (i := j) (Nat.cast_le.2 hjm)
          rw [Prod.norm_def]
          apply max_le
          · have hf1 : (iteratedFDeriv ℝ j g a v).1 = iteratedFDeriv ℝ j (fun x : ℝ × ℝ => x.1 - q'.1) a v :=
              (congrFun (congrArg DFunLike.coe h1) v).symm
            rw [hf1]
            exact ((iteratedFDeriv ℝ j (fun x : ℝ × ℝ => x.1 - q'.1) a).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (hg1_bd.trans (one_le_pow₀ hD_ge1))
                (Finset.prod_nonneg fun _ _ => norm_nonneg _))
          · have hf2 : (iteratedFDeriv ℝ j g a v).2 =
                iteratedFDeriv ℝ j (fun x : ℝ × ℝ => clampY hi hhi x.2 - q'.2 + Ze (h_map x) - Ze q') a v :=
              (congrFun (congrArg DFunLike.coe h2) v).symm
            rw [hf2]
            exact ((iteratedFDeriv ℝ j (fun x : ℝ × ℝ => clampY hi hhi x.2 - q'.2 + Ze (h_map x) - Ze q') a).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (hg2_bd.trans hcomp_le_D)
                (Finset.prod_nonneg fun _ _ => norm_nonneg _))
        -- Now bound `‖D^j (invRad ∘ g) a‖` for ALL `0 ≤ j ≤ k`:
        -- For `j = 0`: `≤ |a.1 - q'.1|⁻¹`;
        -- For `1 ≤ j ≤ k`: subtract constant `invRad (g a)` and apply `norm_iteratedFDerivWithin_comp_le`!
        let U_pos : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≠ 0}
        have hUp_open : IsOpen U_pos := isOpen_ne.preimage continuous_fst
        have hga_U : g a ∈ U_pos := by
          change a.1 - q'.1 ≠ 0
          intro h0; rw [h0, abs_zero] at hnear_a; linarith
        have hcomp_bd : ∀ j ≤ k,
            ‖iteratedFDeriv ℝ j (invRad ∘ g) a‖ ≤
              if j = 0 then |a.1 - q'.1|⁻¹
              else ((m + 1).factorial : ℝ) * Mφ_max * D ^ (m + 1) * (|a.1 - q'.1| ^ 2)⁻¹ := by
          intro j hjk
          rcases Nat.eq_zero_or_pos j with rfl | hj1
          · simp only [↓reduceIte, norm_iteratedFDeriv_zero, Function.comp_apply, Real.norm_eq_abs]
            rw [invRad_eq_inv_sqrt, abs_of_nonneg (by positivity)]
            have hle : |a.1 - q'.1| ≤ √((g a).1 ^ 2 + (g a).2 ^ 2) := by
              rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (g a).2])
            exact inv_anti₀ hu_pos hle
          · simp only [Nat.ne_of_gt hj1, ↓reduceIte]
            -- Subtract constant `invRad (g a)` on the open ball `B := Metric.ball a (d₁ / 4)` where `g(B) ⊆ U_pos`!
            let B : Set (ℝ × ℝ) := Metric.ball a (d₁ / 4)
            have hB_open : IsOpen B := Metric.isOpen_ball
            have ha_B : a ∈ B := Metric.mem_ball_self (by positivity)
            have hmaps : MapsTo g B U_pos := fun x hx => by
              have h1 : |x.1 - a.1| < d₁ / 4 := by
                have h2 : ‖x - a‖ < d₁ / 4 := by simpa [B, Metric.mem_ball, dist_eq_norm] using hx
                exact lt_of_le_of_lt (le_max_left |x.1 - a.1| |x.2 - a.2|) h2
              change x.1 - q'.1 ≠ 0
              intro h0
              have : |a.1 - q'.1| = |x.1 - a.1| := by
                have : a.1 - q'.1 = -(x.1 - a.1) := by linarith
                rw [this, abs_neg]
              linarith
            let Φ₀ : ℝ × ℝ → ℝ := fun p => invRad p - invRad (g a)
            have hΦ₀_cd : ContDiffOn ℝ (m + 1 : ℕ) Φ₀ U_pos :=
              (contDiffOn_invRad.of_le (WithTop.coe_le_coe.2 le_top)).sub contDiffOn_const
            have hΦ₀_eq : iteratedFDeriv ℝ j (invRad ∘ g) a = iteratedFDerivWithin ℝ j (Φ₀ ∘ g) B a := by
              rw [iteratedFDerivWithin_of_isOpen j hB_open ha_B]
              have heq_f : (Φ₀ ∘ g) = (invRad ∘ g) - (fun _ => invRad (g a)) := rfl
              rw [heq_f, iteratedFDeriv_sub_apply
                ((((contDiffOn_invRad.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt (hUp_open.mem_nhds hga_U)).comp a
                  (hg_cd.contDiffAt)).of_le (by exact_mod_cast (hjk.trans hkm)))
                contDiffAt_const,
                congrFun (iteratedFDeriv_const_of_ne (Nat.ne_of_gt hj1) (invRad (g a))) a, Pi.zero_apply, sub_zero]
            rw [hΦ₀_eq]
            have hC_Φ₀ : ∀ i ≤ j, ‖iteratedFDerivWithin ℝ i Φ₀ U_pos (g a)‖ ≤ Mφ_max * (|a.1 - q'.1| ^ 2)⁻¹ := by
              intro i hij
              rw [iteratedFDerivWithin_of_isOpen i hUp_open hga_U]
              rcases Nat.eq_zero_or_pos i with rfl | hi1
              · rw [norm_iteratedFDeriv_zero]; dsimp only [Φ₀]; rw [sub_self, norm_zero]; positivity
              · have hsub := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := i) (x := g a)
                  (f := invRad) (g := fun _ => invRad (g a))
                  ((contDiffOn_invRad.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt (hUp_open.mem_nhds hga_U))
                  contDiffAt_const
                change ‖iteratedFDeriv ℝ i (invRad - fun _ => invRad (g a)) (g a)‖ ≤ _
                rw [hsub, congrFun (iteratedFDeriv_const_of_ne (Nat.ne_of_gt hi1) (invRad (g a))) (g a),
                  Pi.zero_apply, sub_zero]
                have hinv := hMφ i (g a).1 (g a).2 hga_U hv_le_u
                have hpow2 : |a.1 - q'.1|⁻¹ ^ (i + 1) ≤ (|a.1 - q'.1| ^ 2)⁻¹ := by
                  have hinv1 : |a.1 - q'.1|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu_ge1
                  have hge2 : 2 ≤ i + 1 := by omega
                  calc |a.1 - q'.1|⁻¹ ^ (i + 1) ≤ |a.1 - q'.1|⁻¹ ^ 2 :=
                        pow_le_pow_of_le_one (by positivity) hinv1 hge2
                    _ = (|a.1 - q'.1| ^ 2)⁻¹ := inv_pow _ 2
                calc ‖iteratedFDeriv ℝ i invRad (g a)‖
                    ≤ Mφ i * |a.1 - q'.1|⁻¹ ^ (i + 1) := hinv
                  _ ≤ Mφ_max * (|a.1 - q'.1| ^ 2)⁻¹ :=
                      mul_le_mul (hMφ_le i (hij.trans (hjk.trans hkm))) hpow2 (by positivity) hMφ_max_nn
            have hD_g : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDerivWithin ℝ i g B a‖ ≤ D ^ i := fun i hi1 hij => by
              rw [iteratedFDerivWithin_of_isOpen i hB_open ha_B]
              exact hg_der_bd i hi1 (hij.trans (hjk.trans hkm))
            have hbound := norm_iteratedFDerivWithin_comp_le (n := j) (N := (m + 1 : ℕ))
              hΦ₀_cd hg_cd.contDiffOn (by exact_mod_cast (hjk.trans hkm))
              hUp_open.uniqueDiffOn hB_open.uniqueDiffOn hmaps ha_B hC_Φ₀ hD_g
            have hfac_le : (j.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
              exact_mod_cast Nat.factorial_le (hjk.trans hkm)
            have hD_le : D ^ j ≤ D ^ (m + 1) := pow_le_pow_right₀ hD_ge1 (hjk.trans hkm)
            calc ‖iteratedFDerivWithin ℝ j (Φ₀ ∘ g) B a‖
                ≤ (j.factorial : ℝ) * (Mφ_max * (|a.1 - q'.1| ^ 2)⁻¹) * D ^ j := hbound
              _ = ((j.factorial : ℝ) * Mφ_max * D ^ j) * (|a.1 - q'.1| ^ 2)⁻¹ := by ring
              _ ≤ (((m + 1).factorial : ℝ) * Mφ_max * D ^ (m + 1)) * (|a.1 - q'.1| ^ 2)⁻¹ := by gcongr
        -- Bound `‖D^i w a‖` for all `0 ≤ i ≤ k`: `≤ 2` if `i = 0`, `≤ 2 * Mϱ_max * |a.1 - q'.1|⁻¹` if `i ≥ 1`!
        have hw_der_bd : ∀ i ≤ k,
            ‖iteratedFDeriv ℝ i w a‖ ≤
              if i = 0 then 2 else 2 * Mϱ_max * |a.1 - q'.1|⁻¹ := by
          intro i hik
          rcases Nat.eq_zero_or_pos i with rfl | hi1
          · simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hw_le2 a
          · simp only [Nat.ne_of_gt hi1, ↓reduceIte]
            have hsub := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := i) (x := a)
              (f := fun x : ℝ × ℝ => ϱ.toFun ((x.1 - q'.1) / d₁))
              (g := fun x : ℝ × ℝ => ϱ.toFun ((x.1 - q'.1) / d₂))
              ((ϱ.smooth.comp ((contDiff_fst.sub contDiff_const).div_const d₁)).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
              ((ϱ.smooth.comp ((contDiff_fst.sub contDiff_const).div_const d₂)).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
            change ‖iteratedFDeriv ℝ i ((fun x : ℝ × ℝ => ϱ.toFun ((x.1 - q'.1) / d₁)) -
              (fun x : ℝ × ℝ => ϱ.toFun ((x.1 - q'.1) / d₂))) a‖ ≤ _
            rw [hsub]
            have hM_i : ∀ (d' : ℝ), 0 < d' →
                ‖iteratedFDeriv ℝ i (fun x : ℝ × ℝ => ϱ.toFun ((x.1 - q'.1) / d')) a‖ ≤
                  Mϱ_max * |a.1 - q'.1|⁻¹ := by
              intro d' hd'
              have h1 := hMϱ (i - 1) d' hd' q'.1 a
              rw [Nat.sub_add_cancel hi1] at h1
              have hpow1 : |a.1 - q'.1|⁻¹ ^ i ≤ |a.1 - q'.1|⁻¹ := by
                have hinv1 : |a.1 - q'.1|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu_ge1
                simpa using pow_le_pow_of_le_one (by positivity) hinv1 hi1
              refine h1.trans ?_
              split_ifs
              · positivity
              · exact mul_le_mul (hMϱ_le i hi1 (hik.trans hkm)) hpow1 (by positivity) (by linarith)
            calc ‖iteratedFDeriv ℝ i (fun x : ℝ × ℝ => ϱ.toFun ((x.1 - q'.1) / d₁)) a -
                  iteratedFDeriv ℝ i (fun x : ℝ × ℝ => ϱ.toFun ((x.1 - q'.1) / d₂)) a‖
                ≤ ‖iteratedFDeriv ℝ i (fun x : ℝ × ℝ => ϱ.toFun ((x.1 - q'.1) / d₁)) a‖ +
                  ‖iteratedFDeriv ℝ i (fun x : ℝ × ℝ => ϱ.toFun ((x.1 - q'.1) / d₂)) a‖ := norm_sub_le _ _
              _ ≤ Mϱ_max * |a.1 - q'.1|⁻¹ + Mϱ_max * |a.1 - q'.1|⁻¹ :=
                  add_le_add (hM_i d₁ hd₁_pos) (hM_i d₂ hd₂_pos)
              _ = 2 * Mϱ_max * |a.1 - q'.1|⁻¹ := by ring
        -- Leibniz rule on `B := Metric.ball a (d₁ / 4)` for `K = (2π)⁻¹ • (w * (invRad ∘ g))`!
        let B : Set (ℝ × ℝ) := Metric.ball a (d₁ / 4)
        have hB_open : IsOpen B := Metric.isOpen_ball
        have ha_B : a ∈ B := Metric.mem_ball_self (by positivity)
        have hmaps : MapsTo g B U_pos := fun x hx => by
          have h1 : |x.1 - a.1| < d₁ / 4 := by
            have h2 : ‖x - a‖ < d₁ / 4 := by simpa [B, Metric.mem_ball, dist_eq_norm] using hx
            exact lt_of_le_of_lt (le_max_left |x.1 - a.1| |x.2 - a.2|) h2
          change x.1 - q'.1 ≠ 0
          intro h0
          have : |a.1 - q'.1| = |x.1 - a.1| := by
            have : a.1 - q'.1 = -(x.1 - a.1) := by linarith
            rw [this, abs_neg]
          linarith
        have hcomp_cdB : ContDiffOn ℝ (m + 1 : ℕ) (invRad ∘ g) B :=
          (contDiffOn_invRad.of_le (WithTop.coe_le_coe.2 le_top)).comp hg_cd.contDiffOn hmaps
        have hK_eq : K = ((2 * π)⁻¹ : ℝ) • (fun x => w x * (invRad ∘ g) x) := by
          ext x; dsimp only [K, w, g, h_map, Function.comp_apply]; simp [mul_assoc]
        rw [hK_eq, iteratedFDeriv_const_smul_apply
          (((hw_cd.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt.mul
            (hcomp_cdB.contDiffAt (hB_open.mem_nhds ha_B))).of_le (by exact_mod_cast hkm)),
          norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
        rw [← iteratedFDerivWithin_of_isOpen k hB_open ha_B]
        have hleib := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (n := k) (N := (m + 1 : ℕ))
          ((hw_cd.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn) hcomp_cdB
          hB_open.uniqueDiffOn ha_B (by exact_mod_cast hkm)
        let M_comb : ℝ := max 1 (((m + 1).factorial : ℝ) * Mφ_max * D ^ (m + 1))
        have hMc_ge1 : 1 ≤ M_comb := le_max_left _ _
        have hterm_le : ∀ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i w B a‖ *
              ‖iteratedFDerivWithin ℝ (k - i) (invRad ∘ g) B a‖ ≤
            (k.choose i : ℝ) * (2 * Mϱ_max * M_comb * (|a.1 - q'.1| ^ 2)⁻¹) := by
          intro i hi
          have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          rw [iteratedFDerivWithin_of_isOpen i hB_open ha_B,
            iteratedFDerivWithin_of_isOpen (k - i) hB_open ha_B]
          have hwi := hw_der_bd i hik
          have hgi := hcomp_bd (k - i) (Nat.sub_le k i)
          have hprod_le : ‖iteratedFDeriv ℝ i w a‖ * ‖iteratedFDeriv ℝ (k - i) (invRad ∘ g) a‖ ≤
              2 * Mϱ_max * M_comb * (|a.1 - q'.1| ^ 2)⁻¹ := by
            rcases Nat.eq_zero_or_pos i with rfl | hi1
            · -- `i = 0`, so `k - i = k ≥ 1`!
              simp only [↓reduceIte, Nat.sub_zero, Nat.ne_of_gt hk1] at hwi hgi
              have hM_le : ((m + 1).factorial : ℝ) * Mφ_max * D ^ (m + 1) ≤ M_comb := le_max_right _ _
              calc ‖iteratedFDeriv ℝ 0 w a‖ * ‖iteratedFDeriv ℝ k (invRad ∘ g) a‖
                  ≤ 2 * (((m + 1).factorial : ℝ) * Mφ_max * D ^ (m + 1) * (|a.1 - q'.1| ^ 2)⁻¹) :=
                    mul_le_mul hwi hgi (norm_nonneg _) (by norm_num)
                _ ≤ 2 * (Mϱ_max * (M_comb * (|a.1 - q'.1| ^ 2)⁻¹)) := by
                    have h1 : ((m + 1).factorial : ℝ) * Mφ_max * D ^ (m + 1) * (|a.1 - q'.1| ^ 2)⁻¹ ≤
                        M_comb * (|a.1 - q'.1| ^ 2)⁻¹ := by gcongr
                    have h2 : M_comb * (|a.1 - q'.1| ^ 2)⁻¹ ≤ Mϱ_max * (M_comb * (|a.1 - q'.1| ^ 2)⁻¹) := by
                      have hnn : 0 ≤ M_comb * (|a.1 - q'.1| ^ 2)⁻¹ := by positivity
                      nlinarith
                    linarith
                _ = 2 * Mϱ_max * M_comb * (|a.1 - q'.1| ^ 2)⁻¹ := by ring
            · -- `i ≥ 1`!
              simp only [Nat.ne_of_gt hi1, ↓reduceIte] at hwi
              rcases Nat.eq_zero_or_pos (k - i) with hki0 | hki1
              · simp only [hki0, ↓reduceIte] at hgi
                calc ‖iteratedFDeriv ℝ i w a‖ * ‖iteratedFDeriv ℝ (k - i) (invRad ∘ g) a‖
                    ≤ (2 * Mϱ_max * |a.1 - q'.1|⁻¹) * |a.1 - q'.1|⁻¹ :=
                      mul_le_mul hwi hgi (norm_nonneg _) (by positivity)
                  _ = 2 * Mϱ_max * 1 * (|a.1 - q'.1| ^ 2)⁻¹ := by rw [sq, mul_inv]; ring
                  _ ≤ 2 * Mϱ_max * M_comb * (|a.1 - q'.1| ^ 2)⁻¹ := by gcongr
              · simp only [Nat.ne_of_gt hki1, ↓reduceIte] at hgi
                have hinv1 : |a.1 - q'.1|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu_ge1
                have hM_le : ((m + 1).factorial : ℝ) * Mφ_max * D ^ (m + 1) ≤ M_comb := le_max_right _ _
                calc ‖iteratedFDeriv ℝ i w a‖ * ‖iteratedFDeriv ℝ (k - i) (invRad ∘ g) a‖
                    ≤ (2 * Mϱ_max * |a.1 - q'.1|⁻¹) *
                        (((m + 1).factorial : ℝ) * Mφ_max * D ^ (m + 1) * (|a.1 - q'.1| ^ 2)⁻¹) :=
                      mul_le_mul hwi hgi (norm_nonneg _) (by positivity)
                  _ ≤ (2 * Mϱ_max * 1) * (M_comb * (|a.1 - q'.1| ^ 2)⁻¹) := by gcongr
                  _ = 2 * Mϱ_max * M_comb * (|a.1 - q'.1| ^ 2)⁻¹ := by ring
          calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i w a‖ * ‖iteratedFDeriv ℝ (k - i) (invRad ∘ g) a‖
              = (k.choose i : ℝ) * (‖iteratedFDeriv ℝ i w a‖ * ‖iteratedFDeriv ℝ (k - i) (invRad ∘ g) a‖) := by ring
            _ ≤ (k.choose i : ℝ) * (2 * Mϱ_max * M_comb * (|a.1 - q'.1| ^ 2)⁻¹) :=
                mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
        have hsum_choose : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = (2 : ℝ) ^ k := by
          exact_mod_cast Nat.sum_range_choose k
        have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) hkm
        calc (2 * π)⁻¹ * ‖iteratedFDerivWithin ℝ k (fun x => w x * (invRad ∘ g) x) B a‖
            ≤ (2 * π)⁻¹ * ∑ i ∈ Finset.range (k + 1),
                (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i w B a‖ *
                  ‖iteratedFDerivWithin ℝ (k - i) (invRad ∘ g) B a‖ :=
              mul_le_mul_of_nonneg_left hleib (by positivity)
          _ ≤ (2 * π)⁻¹ * ∑ i ∈ Finset.range (k + 1),
                (k.choose i : ℝ) * (2 * Mϱ_max * M_comb * (|a.1 - q'.1| ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
          _ = (2 * π)⁻¹ * ((∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) *
                (2 * Mϱ_max * M_comb * (|a.1 - q'.1| ^ 2)⁻¹)) := by rw [← Finset.sum_mul]
          _ = (2 * π)⁻¹ * ((2 : ℝ) ^ k * (2 * Mϱ_max * M_comb * (|a.1 - q'.1| ^ 2)⁻¹)) := by rw [hsum_choose]
          _ ≤ (2 * π)⁻¹ * ((2 : ℝ) ^ (m + 1) * (2 * Mϱ_max * M_comb * (4 * (|a₀.1 - q'.1| ^ 2)⁻¹))) := by gcongr
          _ = ((2 * π)⁻¹ * ((2 : ℝ) ^ (m + 1)) * (2 * Mϱ_max) * M_comb * 4) * (|a₀.1 - q'.1| ^ 2)⁻¹ := by ring
          _ ≤ C * (|a₀.1 - q'.1| ^ 2)⁻¹ := by
              have hC_ge : (2 * π)⁻¹ * ((2 : ℝ) ^ (m + 1)) * (2 * Mϱ_max) * M_comb * 4 ≤ C := by
                dsimp only [C, M_comb]; linarith
              gcongr

/-! ### 4. Period-Uniform Cylinder Schur's Test for the Tail Envelope -/

/-- Period-uniform cylinder Schur's test for the tail kernel `K_a(u) = 1_{|u| > a} |u|⁻²`:
if `q` is `2πN`-periodic in `x`, `MemLp q 2 μ`, and `∫ q² ∂μ ≤ A²` (`0 ≤ A`), then
`g(x, y) := ∫ q' in univ ×ˢ E, (if |x - q'.1| ≤ a then 0 else (|x - q'.1| ^ 2)⁻¹) * |q q'|`
satisfies `∫ q, g q ^ 2 ∂μ ≤ (8 * hi / a) ^ 2 * A ^ 2`! -/
theorem schur_tail_L2 {N lo hi a A : ℝ} (hN : 0 < N) (hlo : 0 < lo) (hlt : lo < hi)
    (ha : 0 < a) (_hA : 0 ≤ A)
    {q : ℝ × ℝ → ℝ} (hq_per : ∀ p : ℝ × ℝ, q (p.1 + 2 * π * N, p.2) = q p)
    (hq_meas : Measurable q)
    (hq_bdd : ∃ M : ℝ, ∀ p ∈ (univ : Set ℝ) ×ˢ (Icc (-hi) (-lo) ∪ Icc lo hi), |q p| ≤ M)
    (hq_L2 : ∫ p, q p ^ 2 ∂((volume.restrict (Ioc 0 (2 * π * N))).prod
      (volume.restrict (Icc (-hi) (-lo) ∪ Icc lo hi))) ≤ A ^ 2) :
    let E : Set ℝ := Icc (-hi) (-lo) ∪ Icc lo hi
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict E)
    let K : ℝ → ℝ := fun u => if |u| ≤ a then 0 else (|u| ^ 2)⁻¹
    let g : ℝ × ℝ → ℝ := fun p => ∫ q' in (univ : Set ℝ) ×ˢ E, K (p.1 - q'.1) * |q q'|
    Integrable (fun p => g p ^ 2) μ ∧ ∫ p, g p ^ 2 ∂μ ≤ (8 * hi / a) ^ 2 * A ^ 2 := by
  intro E μ K g
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hP_pos : 0 < 2 * π * N := by positivity
  have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  have hE_vol : (volume E).toReal ≤ 2 * hi := by
    have hsub : E ⊆ Icc (-hi) hi := Set.union_subset
      (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) le_rfl)
    calc (volume E).toReal ≤ (volume (Icc (-hi) hi)).toReal :=
          ENNReal.toReal_mono measure_Icc_lt_top.ne (measure_mono hsub)
      _ = 2 * hi := by rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hK_nn : ∀ u, 0 ≤ K u := fun u => by dsimp only [K]; split_ifs <;> positivity
  have hK_meas : Measurable K :=
    Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const (continuous_abs.measurable.pow_const 2).inv
  have hK_int := FlatCut.tail_inv_sq_integrable_and_eq ha
  have hK_2d_int : IntegrableOn (fun q' : ℝ × ℝ => K q'.1) ((univ : Set ℝ) ×ˢ E) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) E volume :=
      integrableOn_const (hs := (measure_mono (Set.union_subset
        (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) le_rfl) : E ⊆ Icc (-hi) hi) |>.trans_lt
        measure_Icc_lt_top).ne)
    exact (hK_int.1.mul_prod hconst).congr (Eventually.of_forall fun z => by dsimp only [K]; split_ifs <;> ring)
  have hK_2d_eq : ∀ x : ℝ, ∫ q' in (univ : Set ℝ) ×ˢ E, K (x - q'.1) ≤ 4 * hi / a := by
    intro x
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hrew : (fun q' : ℝ × ℝ => K (x - q'.1)) = fun q' => K (x - q'.1) * (1 : ℝ) := by ext q'; ring
    rw [hrew, integral_prod_mul (f := fun u => K (x - u)) (g := fun _ => (1 : ℝ))]
    have hsh : ∫ u : ℝ, K (x - u) = 2 / a := by
      rw [integral_sub_left_eq_self K volume x]; exact hK_int.2
    rw [hsh, integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul, mul_one]
    calc (2 / a) * (volume E).toReal ≤ (2 / a) * (2 * hi) := by gcongr
      _ = 4 * hi / a := by ring
  obtain ⟨M, hM⟩ := hq_bdd
  have hM_nn : 0 ≤ M := by
    have hmem : (0, hi) ∈ (univ : Set ℝ) ×ˢ E := ⟨trivial, Or.inr ⟨hlt.le, le_rfl⟩⟩
    exact (abs_nonneg _).trans (hM _ hmem)
  -- Pointwise Cauchy–Schwarz in `q'`: `g(p)² ≤ (4 hi / a) * ∫ q' in univ ×ˢ E, K(p.1 - q'.1) * q(q')²`!
  have hg_sq_le : ∀ p : ℝ × ℝ,
      g p ^ 2 ≤ (4 * hi / a) * ∫ q' in (univ : Set ℝ) ×ˢ E, K (p.1 - q'.1) * q q' ^ 2 := by
    intro p
    have hK_sh : IntegrableOn (fun q' : ℝ × ℝ => K (p.1 - q'.1)) ((univ : Set ℝ) ×ˢ E) volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) E volume :=
        integrableOn_const (hs := (measure_mono (Set.union_subset
          (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) le_rfl) : E ⊆ Icc (-hi) hi) |>.trans_lt
          measure_Icc_lt_top).ne)
      exact ((hK_int.1.comp_sub_left p.1).mul_prod hconst).congr
        (Eventually.of_forall fun z => by dsimp only [K]; split_ifs <;> ring)
    have hKq2 : IntegrableOn (fun q' : ℝ × ℝ => K (p.1 - q'.1) * q q' ^ 2) ((univ : Set ℝ) ×ˢ E) volume := by
      refine (hK_sh.const_mul (M ^ 2)).mono'
        (((hK_meas.comp (measurable_const.sub measurable_fst)).mul (hq_meas.pow_const 2)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hE_meas)] with q' hq'
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nn _) (sq_nonneg _))]
      have h1 : q q' ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM q' hq') 2
      calc K (p.1 - q'.1) * q q' ^ 2 ≤ K (p.1 - q'.1) * M ^ 2 := mul_le_mul_of_nonneg_left h1 (hK_nn _)
        _ = M ^ 2 * K (p.1 - q'.1) := mul_comm _ _
    have hKq1 : IntegrableOn (fun q' : ℝ × ℝ => K (p.1 - q'.1) * |q q'|) ((univ : Set ℝ) ×ˢ E) volume := by
      refine (hK_sh.const_mul M).mono'
        (((hK_meas.comp (measurable_const.sub measurable_fst)).mul hq_meas.abs).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hE_meas)] with q' hq'
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nn _) (abs_nonneg _))]
      calc K (p.1 - q'.1) * |q q'| ≤ K (p.1 - q'.1) * M := mul_le_mul_of_nonneg_left (hM q' hq') (hK_nn _)
        _ = M * K (p.1 - q'.1) := mul_comm _ _
    -- Elementary discriminant Cauchy–Schwarz: for all `t : ℝ`,
    -- `0 ≤ ∫ K(p.1 - q'.1) * (t - |q q'|)² = t² I₀ - 2 t I₁ + I₂`, so `I₁² ≤ I₀ * I₂`!
    let I0 : ℝ := ∫ q' in (univ : Set ℝ) ×ˢ E, K (p.1 - q'.1)
    let I1 : ℝ := g p
    let I2 : ℝ := ∫ q' in (univ : Set ℝ) ×ˢ E, K (p.1 - q'.1) * q q' ^ 2
    have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ => hK_nn _
    have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ => mul_nonneg (hK_nn _) (sq_nonneg _)
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * I0 - 2 * t * I1 + I2 := by
      intro t
      have h0 : 0 ≤ ∫ q' in (univ : Set ℝ) ×ˢ E, K (p.1 - q'.1) * (t - |q q'|) ^ 2 :=
        integral_nonneg fun q' => mul_nonneg (hK_nn _) (sq_nonneg _)
      have hexp : (fun q' : ℝ × ℝ => K (p.1 - q'.1) * (t - |q q'|) ^ 2) =
          fun q' => (t ^ 2 * K (p.1 - q'.1) - 2 * t * (K (p.1 - q'.1) * |q q'|)) +
            K (p.1 - q'.1) * q q' ^ 2 := by
        ext q'; rw [sub_sq, sq_abs]; ring
      have hsub_int : IntegrableOn
          (fun q' : ℝ × ℝ => t ^ 2 * K (p.1 - q'.1) - 2 * t * (K (p.1 - q'.1) * |q q'|))
          ((univ : Set ℝ) ×ˢ E) volume :=
        (hK_sh.const_mul (t ^ 2)).sub (hKq1.const_mul (2 * t))
      rw [hexp, integral_add hsub_int hKq2,
        integral_sub (hK_sh.const_mul (t ^ 2)) (hKq1.const_mul (2 * t)),
        integral_const_mul, integral_const_mul] at h0
      exact h0
    have hcs : I1 ^ 2 ≤ I0 * I2 := by
      rcases eq_or_lt_of_le hI0_nn with h0 | hpos
      · have h1 := hquad (I1)
        have h2 := hquad (-I1)
        rw [← h0] at h1 h2
        -- Even simpler: if `I0 = 0`, then `t = n * I1` for large `n` forces `I1 = 0`!
        have hI1_0 : I1 = 0 := by
          by_contra hne
          have h3 := hquad ((I2 + 1) / (2 * I1))
          rw [← h0] at h3
          have hcancel : 2 * ((I2 + 1) / (2 * I1)) * I1 = I2 + 1 := by field_simp [hne]
          linarith
        rw [hI1_0, zero_pow two_ne_zero, ← h0, zero_mul]
      · have h3 := hquad (I1 / I0)
        have hrew : (I1 / I0) ^ 2 * I0 - 2 * (I1 / I0) * I1 + I2 = (I0 * I2 - I1 ^ 2) / I0 := by
          field_simp [hpos.ne']; ring
        rw [hrew, div_nonneg_iff] at h3
        rcases h3 with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
    calc I1 ^ 2 ≤ I0 * I2 := hcs
      _ ≤ (4 * hi / a) * I2 := mul_le_mul_of_nonneg_right (hK_2d_eq p.1) hI2_nn
  -- Measurability & uniform bound of `g`: `0 ≤ g p ≤ M * (4 hi / a)`, so `g^2` is integrable on finite-measure `μ`!
  have hg_meas : Measurable g := by
    have h2d : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => K (z.1.1 - z.2.1) * |q z.2|) :=
      (hK_meas.comp ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))).mul
        (hq_meas.comp measurable_snd).abs
    exact h2d.stronglyMeasurable.integral_prod_right.measurable
  have hμ_fin : IsFiniteMeasure μ := by
    have h1 : IsFiniteMeasure (volume.restrict (Ioc 0 (2 * π * N))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have h2 : IsFiniteMeasure (volume.restrict E) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono (Set.union_subset
          (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) le_rfl) : E ⊆ Icc (-hi) hi)).trans_lt
          measure_Icc_lt_top⟩
    infer_instance
  have hg_bdd : ∀ p : ℝ × ℝ, 0 ≤ g p ∧ g p ≤ M * (4 * hi / a) := fun p => by
    refine ⟨integral_nonneg fun _ => mul_nonneg (hK_nn _) (abs_nonneg _), ?_⟩
    have hK_sh : IntegrableOn (fun q' : ℝ × ℝ => K (p.1 - q'.1)) ((univ : Set ℝ) ×ˢ E) volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) E volume :=
        integrableOn_const (hs := (measure_mono (Set.union_subset
          (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) le_rfl) : E ⊆ Icc (-hi) hi) |>.trans_lt
          measure_Icc_lt_top).ne)
      exact ((hK_int.1.comp_sub_left p.1).mul_prod hconst).congr
        (Eventually.of_forall fun z => by dsimp only [K]; split_ifs <;> ring)
    have hKq1 : IntegrableOn (fun q' : ℝ × ℝ => K (p.1 - q'.1) * |q q'|) ((univ : Set ℝ) ×ˢ E) volume := by
      refine (hK_sh.const_mul M).mono'
        (((hK_meas.comp (measurable_const.sub measurable_fst)).mul hq_meas.abs).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hE_meas)] with q' hq'
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nn _) (abs_nonneg _))]
      calc K (p.1 - q'.1) * |q q'| ≤ K (p.1 - q'.1) * M := mul_le_mul_of_nonneg_left (hM q' hq') (hK_nn _)
        _ = M * K (p.1 - q'.1) := mul_comm _ _
    calc g p ≤ ∫ q' in (univ : Set ℝ) ×ˢ E, M * K (p.1 - q'.1) := by
          refine integral_mono_ae hKq1 (hK_sh.const_mul M) ?_
          filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hE_meas)] with q' hq'
          calc K (p.1 - q'.1) * |q q'| ≤ K (p.1 - q'.1) * M := mul_le_mul_of_nonneg_left (hM q' hq') (hK_nn _)
            _ = M * K (p.1 - q'.1) := mul_comm _ _
      _ = M * ∫ q' in (univ : Set ℝ) ×ˢ E, K (p.1 - q'.1) := integral_const_mul _ _
      _ ≤ M * (4 * hi / a) := mul_le_mul_of_nonneg_left (hK_2d_eq p.1) hM_nn
  have hg2_int : Integrable (fun p => g p ^ 2) μ :=
    Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable ((M * (4 * hi / a)) ^ 2)
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hg_bdd p).1 (hg_bdd p).2 2)
  refine ⟨hg2_int, ?_⟩
  -- Integrate `hg_sq_le` over `p` w.r.t. `μ` and apply Tonelli + periodic shift invariance!
  have hRHS_eq : ∫ p, (∫ q' in (univ : Set ℝ) ×ˢ E, K (p.1 - q'.1) * q q' ^ 2) ∂μ ≤
      (4 * hi / a) * A ^ 2 := by
    -- Switch to `lintegral` (everything is `≥ 0`!) so Tonelli applies with zero integrability boilerplate!
    have hnn_inner : ∀ p : ℝ × ℝ,
        0 ≤ ∫ q' in (univ : Set ℝ) ×ˢ E, K (p.1 - q'.1) * q q' ^ 2 := fun p =>
      integral_nonneg fun _ => mul_nonneg (hK_nn _) (sq_nonneg _)
    -- First rewrite `∫ q' in univ ×ˢ E, K(p.1 - q'.1) * q(q')²` by shifting `q'.1 = p.1 - u`!
    have hshift : ∀ p : ℝ × ℝ,
        ∫ q' in (univ : Set ℝ) ×ˢ E, K (p.1 - q'.1) * q q' ^ 2 =
        ∫ u : ℝ, K u * (∫ y' in E, q (p.1 - u, y') ^ 2) := by
      intro p
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      have hK_sh : Integrable (fun u : ℝ => K (p.1 - u)) volume := hK_int.1.comp_sub_left p.1
      have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) E volume :=
        integrableOn_const (hs := (measure_mono (Set.union_subset
          (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) le_rfl) : E ⊆ Icc (-hi) hi) |>.trans_lt
          measure_Icc_lt_top).ne)
      have hint_2d : Integrable (fun q' : ℝ × ℝ => K (p.1 - q'.1) * q q' ^ 2)
          (volume.prod (volume.restrict E)) := by
        refine ((hK_sh.mul_prod hconst).const_mul (M ^ 2)).mono'
          (((hK_meas.comp (measurable_const.sub measurable_fst)).mul (hq_meas.pow_const 2)).aestronglyMeasurable) ?_
        have haeE : ∀ᵐ q' : ℝ × ℝ ∂(volume.prod (volume.restrict E)), q'.2 ∈ E :=
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)
        filter_upwards [haeE] with q' hq'
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nn _) (sq_nonneg _))]
        have h1 : q q' ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM q' ⟨trivial, hq'⟩) 2
        calc K (p.1 - q'.1) * q q' ^ 2 ≤ K (p.1 - q'.1) * M ^ 2 := mul_le_mul_of_nonneg_left h1 (hK_nn _)
          _ = M ^ 2 * (K (p.1 - q'.1) * 1) := by ring
      rw [integral_prod _ hint_2d]
      simp_rw [integral_const_mul]
      rw [← integral_sub_left_eq_self (fun u => K u * ∫ y' in E, q (p.1 - u, y') ^ 2) volume p.1]
      congr 1; ext x'; simp [sub_sub_cancel]
    simp_rw [hshift]
    -- Now `∫ p ∂μ, ∫ u, K u * (∫ y' in E, q(p.1 - u, y')²)` has NO `p.2` dependence!
    -- Integrate over `p.2 ∈ E` (gives `(volume E).toReal ≤ 2 hi`), swap `∫ x in Ioc 0 P` with `∫ u` via Fubini,
    -- and apply periodic translation invariance `setIntegral_Ioc_periodic_sub`!
    have hF_int : Integrable (fun z : ℝ × ℝ => K z.2 * ∫ y' in E, q (z.1 - z.2, y') ^ 2)
        ((volume.restrict (Ioc 0 (2 * π * N))).prod volume) := by
      have hmeas_in : Measurable (fun p : ℝ × ℝ => ∫ y' in E, q (p.1 - p.2, y') ^ 2) := by
        have h1 : Measurable (fun w : (ℝ × ℝ) × ℝ => q (w.1.1 - w.1.2, w.2) ^ 2) :=
          (hq_meas.comp (((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst)).prodMk
            measurable_snd)).pow_const 2
        exact h1.stronglyMeasurable.integral_prod_right.measurable
      have hconstP : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc 0 (2 * π * N))) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      refine ((hconstP.mul_prod hK_int.1).const_mul (M ^ 2 * (volume E).toReal)).mono'
        (((hK_meas.comp measurable_snd).mul hmeas_in).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
      have hin_nn : 0 ≤ ∫ y' in E, q (z.1 - z.2, y') ^ 2 := integral_nonneg fun _ => sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nn _) hin_nn)]
      have hin_le : ∫ y' in E, q (z.1 - z.2, y') ^ 2 ≤ M ^ 2 * (volume E).toReal := by
        have hconstE : IntegrableOn (fun _ : ℝ => M ^ 2) E volume :=
          integrableOn_const (hs := (measure_mono (Set.union_subset
            (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) le_rfl) : E ⊆ Icc (-hi) hi) |>.trans_lt
            measure_Icc_lt_top).ne)
        have hint_q : IntegrableOn (fun y' : ℝ => q (z.1 - z.2, y') ^ 2) E volume := by
          refine hconstE.mono' ((hq_meas.comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem hE_meas] with y' hy'
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hM _ ⟨trivial, hy'⟩) 2
        calc ∫ y' in E, q (z.1 - z.2, y') ^ 2 ≤ ∫ _ in E, M ^ 2 := by
              refine integral_mono_ae hint_q hconstE ?_
              filter_upwards [ae_restrict_mem hE_meas] with y' hy'
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM _ ⟨trivial, hy'⟩) 2
          _ = M ^ 2 * (volume E).toReal := by
              rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
      calc K z.2 * ∫ y' in E, q (z.1 - z.2, y') ^ 2
          ≤ K z.2 * (M ^ 2 * (volume E).toReal) := mul_le_mul_of_nonneg_left hin_le (hK_nn _)
        _ = M ^ 2 * (volume E).toReal * (1 * K z.2) := by ring
    have hprod_eval :
        ∫ p, (∫ u : ℝ, K u * ∫ y' in E, q (p.1 - u, y') ^ 2) ∂μ =
        (volume E).toReal * ∫ x in Ioc 0 (2 * π * N), ∫ u : ℝ, K u * ∫ y' in E, q (x - u, y') ^ 2 := by
      dsimp only [μ]
      have hrew : (fun p : ℝ × ℝ => ∫ u : ℝ, K u * ∫ y' in E, q (p.1 - u, y') ^ 2) =
          fun p => (∫ u : ℝ, K u * ∫ y' in E, q (p.1 - u, y') ^ 2) * (1 : ℝ) := by ext p; ring
      rw [hrew, integral_prod_mul (f := fun x => ∫ u : ℝ, K u * ∫ y' in E, q (x - u, y') ^ 2)
        (g := fun _ => (1 : ℝ)), integral_const, Measure.real_def, Measure.restrict_apply_univ,
        smul_eq_mul, mul_one, mul_comm]
    rw [hprod_eval, ← integral_prod _ hF_int, integral_prod_symm _ hF_int]
    simp_rw [integral_const_mul]
    -- Apply periodic invariance in `x`!
    have hper_x : ∀ u : ℝ,
        ∫ x in Ioc 0 (2 * π * N), ∫ y' in E, q (x - u, y') ^ 2 =
        ∫ x in Ioc 0 (2 * π * N), ∫ y' in E, q (x, y') ^ 2 := fun u =>
      KernelTL2.setIntegral_Ioc_periodic_sub hP_pos
        (g := fun x => ∫ y' in E, q (x, y') ^ 2)
        (fun x => setIntegral_congr_ae hE_meas (Eventually.of_forall fun y' _ => by rw [hq_per (x, y')])) u
    simp_rw [hper_x]
    rw [integral_mul_const, hK_int.2]
    have hq2_int : Integrable (fun p : ℝ × ℝ => q p ^ 2) μ := by
      refine Integrable.of_bound (hq_meas.pow_const 2).aestronglyMeasurable (M ^ 2) ?_
      have haeE : ∀ᵐ p : ℝ × ℝ ∂μ, p.2 ∈ E :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)
      filter_upwards [haeE] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM p ⟨trivial, hp⟩) 2
    have hiter_eq : ∫ x in Ioc 0 (2 * π * N), ∫ y' in E, q (x, y') ^ 2 = ∫ p, q p ^ 2 ∂μ :=
      (integral_prod _ hq2_int).symm
    rw [hiter_eq]
    have hq2_nn : 0 ≤ ∫ p, q p ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    calc (volume E).toReal * ((2 / a) * ∫ p, q p ^ 2 ∂μ)
        ≤ (2 * hi) * ((2 / a) * A ^ 2) := by
          have h1 : (2 / a) * ∫ p, q p ^ 2 ∂μ ≤ (2 / a) * A ^ 2 := by gcongr
          exact mul_le_mul hE_vol h1 (by positivity) (by positivity)
      _ = (4 * hi / a) * A ^ 2 := by ring
  -- Integrate `hg_sq_le` using `integral_mono`!
  have hRHS_int : Integrable (fun p : ℝ × ℝ =>
      (4 * hi / a) * ∫ q' in (univ : Set ℝ) ×ˢ E, K (p.1 - q'.1) * q q' ^ 2) μ := by
    have hmeas_2d : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => K (z.1.1 - z.2.1) * q z.2 ^ 2) :=
      (hK_meas.comp ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))).mul
        ((hq_meas.comp measurable_snd).pow_const 2)
    refine Integrable.of_bound (hmeas_2d.stronglyMeasurable.integral_prod_right.measurable.const_mul _).aestronglyMeasurable
      ((4 * hi / a) * (M ^ 2 * (4 * hi / a))) (Eventually.of_forall fun p => ?_)
    have hnn : 0 ≤ ∫ q' in (univ : Set ℝ) ×ˢ E, K (p.1 - q'.1) * q q' ^ 2 :=
      integral_nonneg fun _ => mul_nonneg (hK_nn _) (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hnn)]
    have hK_sh : IntegrableOn (fun q' : ℝ × ℝ => K (p.1 - q'.1)) ((univ : Set ℝ) ×ˢ E) volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) E volume :=
        integrableOn_const (hs := (measure_mono (Set.union_subset
          (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) le_rfl) : E ⊆ Icc (-hi) hi) |>.trans_lt
          measure_Icc_lt_top).ne)
      exact ((hK_int.1.comp_sub_left p.1).mul_prod hconst).congr
        (Eventually.of_forall fun z => by dsimp only [K]; split_ifs <;> ring)
    have hKq2 : IntegrableOn (fun q' : ℝ × ℝ => K (p.1 - q'.1) * q q' ^ 2) ((univ : Set ℝ) ×ˢ E) volume := by
      refine (hK_sh.const_mul (M ^ 2)).mono'
        (((hK_meas.comp (measurable_const.sub measurable_fst)).mul (hq_meas.pow_const 2)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hE_meas)] with q' hq'
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nn _) (sq_nonneg _))]
      have h1 : q q' ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM q' hq') 2
      calc K (p.1 - q'.1) * q q' ^ 2 ≤ K (p.1 - q'.1) * M ^ 2 := mul_le_mul_of_nonneg_left h1 (hK_nn _)
        _ = M ^ 2 * K (p.1 - q'.1) := mul_comm _ _
    have hle_in : ∫ q' in (univ : Set ℝ) ×ˢ E, K (p.1 - q'.1) * q q' ^ 2 ≤ M ^ 2 * (4 * hi / a) := by
      calc ∫ q' in (univ : Set ℝ) ×ˢ E, K (p.1 - q'.1) * q q' ^ 2
          ≤ ∫ q' in (univ : Set ℝ) ×ˢ E, M ^ 2 * K (p.1 - q'.1) := by
            refine integral_mono_ae hKq2 (hK_sh.const_mul (M ^ 2)) ?_
            filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hE_meas)] with q' hq'
            have h1 : q q' ^ 2 ≤ M ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM q' hq') 2
            calc K (p.1 - q'.1) * q q' ^ 2 ≤ K (p.1 - q'.1) * M ^ 2 := mul_le_mul_of_nonneg_left h1 (hK_nn _)
              _ = M ^ 2 * K (p.1 - q'.1) := mul_comm _ _
        _ = M ^ 2 * ∫ q' in (univ : Set ℝ) ×ˢ E, K (p.1 - q'.1) := integral_const_mul _ _
        _ ≤ M ^ 2 * (4 * hi / a) := mul_le_mul_of_nonneg_left (hK_2d_eq p.1) (sq_nonneg M)
    exact mul_le_mul_of_nonneg_left hle_in (by positivity)
  calc ∫ p, g p ^ 2 ∂μ
      ≤ ∫ p, (4 * hi / a) * (∫ q' in (univ : Set ℝ) ×ˢ E, K (p.1 - q'.1) * q q' ^ 2) ∂μ :=
        integral_mono hg2_int hRHS_int hg_sq_le
    _ = (4 * hi / a) * ∫ p, (∫ q' in (univ : Set ℝ) ×ˢ E, K (p.1 - q'.1) * q q' ^ 2) ∂μ :=
        integral_const_mul _ _
    _ ≤ (4 * hi / a) * ((4 * hi / a) * A ^ 2) := mul_le_mul_of_nonneg_left hRHS_eq (by positivity)
    _ ≤ (8 * hi / a) ^ 2 * A ^ 2 := by
        have hnn : 0 ≤ (hi / a) ^ 2 * A ^ 2 := by positivity
        calc (4 * hi / a) * ((4 * hi / a) * A ^ 2) = 16 * ((hi / a) ^ 2 * A ^ 2) := by ring
          _ ≤ 64 * ((hi / a) ^ 2 * A ^ 2) := by nlinarith
          _ = (8 * hi / a) ^ 2 * A ^ 2 := by ring

/-! ### 5. Cylinder Integration by Parts `ibp_dxy_cyl` -/

/-- Mixed partial derivative matching `SQG.dxy`: `∂_x^i ∂_y^j f`. -/
def dxyAux (i j : ℕ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  iteratedFDeriv ℝ (i + j) f q (fun l : Fin (i + j) => if (l : ℕ) < i then (1, 0) else (0, 1))

/-- Reversed-slot mixed partial derivative `∂_y^j ∂_x^i f`: avoids Schwarz permutation machinery
in `ibp_dxy_cyl` while still being an entry of `iteratedFDeriv ℝ (j + i) f`! -/
def dyxAux (j i : ℕ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  iteratedFDeriv ℝ (j + i) f q (fun l : Fin (j + i) => if (l : ℕ) < j then (0, 1) else (1, 0))

lemma dxyAux_zero_zero (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : dxyAux 0 0 f q = f q := by
  simp [dxyAux]

lemma dyxAux_zero_zero (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : dyxAux 0 0 f q = f q := by
  simp [dyxAux]

/-- `dxyAux (i + 1) j f = deriv_x (dxyAux i j f)` for `C^{i + j + 1}` functions. -/
lemma dxyAux_succ_left {i j : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (i + j + 1 : ℕ) f) (q : ℝ × ℝ) :
    dxyAux (i + 1) j f q = deriv (fun x => dxyAux i j f (x, q.2)) q.1 := by
  have h1 : dxyAux (i + 1) j f q =
      fderiv ℝ (iteratedFDeriv ℝ (i + j) f) q (1, 0)
        (fun l : Fin (i + j) => if (l : ℕ) < i then (1, 0) else (0, 1)) := by
    dsimp only [dxyAux]
    have heq_idx : i + 1 + j = (i + j) + 1 := by omega
    have hcast : ∀ (n m : ℕ) (h : n = m) (v : Fin n → ℝ × ℝ),
        iteratedFDeriv ℝ n f q v = iteratedFDeriv ℝ m f q (v ∘ Fin.cast h.symm) := by
      intro n m h; subst h; intro v; rfl
    rw [hcast (i + 1 + j) (i + j + 1) heq_idx, iteratedFDeriv_succ_apply_left]
    refine congrArg₂ (fun a b => fderiv ℝ (iteratedFDeriv ℝ (i + j) f) q a b) ?_ ?_
    · simp only [Function.comp_apply, Fin.val_cast, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte]
    · funext l
      simp only [Function.comp_apply, Fin.tail, Fin.val_cast, Fin.val_succ, Nat.succ_lt_succ_iff]
  rw [h1]
  let v_ij : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
  have hdiff_iter : DifferentiableAt ℝ (iteratedFDeriv ℝ (i + j) f) q :=
    hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self (i + j)) q
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ v_ij
  have hhd_slice : HasDerivAt (fun x : ℝ => (x, q.2)) (1, 0) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  have hhd_comp : HasDerivAt (fun x : ℝ => ev (iteratedFDeriv ℝ (i + j) f (x, q.2)))
      (ev ((fderiv ℝ (iteratedFDeriv ℝ (i + j) f) q) (1, 0))) q.1 :=
    ev.hasFDerivAt.comp_hasDerivAt q.1 (hdiff_iter.hasFDerivAt.comp_hasDerivAt q.1 hhd_slice)
  exact hhd_comp.deriv.symm

/-- `dxyAux 0 (j + 1) f = deriv_y (dxyAux 0 j f)` for `C^{j + 1}` functions. -/
lemma dxyAux_succ_right {j : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (j + 1 : ℕ) f) (q : ℝ × ℝ) :
    dxyAux 0 (j + 1) f q = deriv (fun y => dxyAux 0 j f (q.1, y)) q.2 := by
  have h1 : dxyAux 0 (j + 1) f q =
      fderiv ℝ (iteratedFDeriv ℝ j f) q (0, 1) (fun _ : Fin j => (0, 1)) := by
    dsimp only [dxyAux]
    have hcast : ∀ (n m : ℕ) (h : n = m) (v : Fin n → ℝ × ℝ),
        iteratedFDeriv ℝ n f q v = iteratedFDeriv ℝ m f q (v ∘ Fin.cast h.symm) := by
      intro n m h; subst h; intro v; rfl
    rw [hcast (0 + (j + 1)) (j + 1) (Nat.zero_add _), iteratedFDeriv_succ_apply_left]
    simp only [Function.comp_apply, Nat.not_lt_zero, ↓reduceIte]
    rfl
  rw [h1]
  let v_j : Fin j → ℝ × ℝ := fun _ => (0, 1)
  have hdiff_iter : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) q :=
    hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self j) q
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ × ℝ) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => ℝ × ℝ) ℝ v_j
  have hhd_slice : HasDerivAt (fun y : ℝ => (q.1, y)) (0, 1) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  have hhd_comp : HasDerivAt (fun y : ℝ => ev (iteratedFDeriv ℝ j f (q.1, y)))
      (ev ((fderiv ℝ (iteratedFDeriv ℝ j f) q) (0, 1))) q.2 :=
    ev.hasFDerivAt.comp_hasDerivAt q.2 (hdiff_iter.hasFDerivAt.comp_hasDerivAt q.2 hhd_slice)
  have heq : (fun y => dxyAux 0 j f (q.1, y)) = fun y => ev (iteratedFDeriv ℝ j f (q.1, y)) := by
    ext y
    dsimp only [dxyAux, ev, v_j, ContinuousMultilinearMap.apply_apply]
    have hcast : ∀ (n m : ℕ) (h : n = m) (v : Fin n → ℝ × ℝ),
        iteratedFDeriv ℝ n f (q.1, y) v = iteratedFDeriv ℝ m f (q.1, y) (v ∘ Fin.cast h.symm) := by
      intro n m h; subst h; intro v; rfl
    rw [hcast (0 + j) j (Nat.zero_add j)]
    simp only [Nat.not_lt_zero, ↓reduceIte]
    rfl
  rw [heq]
  exact hhd_comp.deriv.symm

/-- `dyxAux j i (deriv_x f) = dyxAux j (i + 1) f` (right-slot `iteratedFDeriv_succ_apply_right`, zero Schwarz!). -/
lemma dyxAux_deriv_x {j i : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (j + i + 1 : ℕ) f) (q : ℝ × ℝ) :
    dyxAux j i (fun p => deriv (fun x => f (x, p.2)) p.1) q = dyxAux j (i + 1) f q := by
  let ev10 : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
  have hfx_eq : (fun p : ℝ × ℝ => deriv (fun x => f (x, p.2)) p.1) = ev10 ∘ fderiv ℝ f := by
    ext p; dsimp only [ev10, Function.comp_apply, ContinuousLinearMap.apply_apply]
    exact ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  have hfd_cd : ContDiff ℝ (j + i : ℕ) (fderiv ℝ f) :=
    ((contDiff_succ_iff_fderiv (n := j + i)).1 hf).2.2
  have hcomp := ev10.iteratedFDeriv_comp_left (hfd_cd.contDiffAt (x := q)) (i := j + i) le_rfl
  dsimp only [dyxAux]
  rw [hfx_eq, hcomp]
  have hcast : ∀ (n m : ℕ) (h : n = m) (v : Fin n → ℝ × ℝ),
      iteratedFDeriv ℝ n f q v = iteratedFDeriv ℝ m f q (v ∘ Fin.cast h.symm) := by
    intro n m h; subst h; intro v; rfl
  rw [hcast (j + (i + 1)) (j + i + 1) (by omega), iteratedFDeriv_succ_apply_right]
  change (iteratedFDeriv ℝ (j + i) (fderiv ℝ f) q (fun l => if (l : ℕ) < j then (0, 1) else (1, 0))) (1, 0) = _
  refine congrArg₂ (fun a b => iteratedFDeriv ℝ (j + i) (fderiv ℝ f) q a b) ?_ ?_
  · funext l
    simp only [Fin.init, Function.comp_apply, Fin.val_cast, Fin.val_castSucc]
  · simp only [Function.comp_apply, Fin.val_cast, Fin.val_last, show ¬ (j + i < j) by omega, ↓reduceIte]

/-- `dyxAux j 0 (deriv_y f) = dyxAux (j + 1) 0 f` (right-slot `iteratedFDeriv_succ_apply_right`, zero Schwarz!). -/
lemma dyxAux_deriv_y {j : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (j + 1 : ℕ) f) (q : ℝ × ℝ) :
    dyxAux j 0 (fun p => deriv (fun y => f (p.1, y)) p.2) q = dyxAux (j + 1) 0 f q := by
  let ev01 : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
  have hfy_eq : (fun p : ℝ × ℝ => deriv (fun y => f (p.1, y)) p.2) = ev01 ∘ fderiv ℝ f := by
    ext p; dsimp only [ev01, Function.comp_apply, ContinuousLinearMap.apply_apply]
    exact ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
  have hfd_cd : ContDiff ℝ (j : ℕ) (fderiv ℝ f) := ((contDiff_succ_iff_fderiv (n := j)).1 hf).2.2
  have hcomp := ev01.iteratedFDeriv_comp_left (hfd_cd.contDiffAt (x := q)) (i := j) le_rfl
  dsimp only [dyxAux]
  simp only [Nat.add_zero]
  rw [hfy_eq, hcomp, iteratedFDeriv_succ_apply_right]
  change (iteratedFDeriv ℝ j (fderiv ℝ f) q (fun l => if (l : ℕ) < j then (0, 1) else (1, 0))) (0, 1) = _
  refine congrArg₂ (fun a b => iteratedFDeriv ℝ j (fderiv ℝ f) q a b) ?_ ?_
  · funext l
    simp only [Fin.init, Fin.val_castSucc, l.isLt, Nat.lt_succ_of_lt l.isLt, ↓reduceIte]
  · simp only [Fin.val_last, Nat.lt_succ_self, ↓reduceIte]

lemma dxyAux_contDiff {i j m : ℕ} (hm : i + j ≤ m) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (m : ℕ) f) :
    ContDiff ℝ ((m - (i + j) : ℕ) : ℕ) (dxyAux i j f) := by
  let v : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ v
  have h1 : ContDiff ℝ ((m - (i + j) : ℕ) : ℕ) (iteratedFDeriv ℝ (i + j) f) :=
    hf.iteratedFDeriv_right (by exact_mod_cast (Nat.sub_add_cancel hm).le)
  exact ev.contDiff.comp h1

lemma dyxAux_contDiff {j i m : ℕ} (hm : j + i ≤ m) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (m : ℕ) f) :
    ContDiff ℝ ((m - (j + i) : ℕ) : ℕ) (dyxAux j i f) := by
  let v : Fin (j + i) → ℝ × ℝ := fun l => if (l : ℕ) < j then (0, 1) else (1, 0)
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin (j + i) => ℝ × ℝ) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin (j + i) => ℝ × ℝ) ℝ v
  have h1 : ContDiff ℝ ((m - (j + i) : ℕ) : ℕ) (iteratedFDeriv ℝ (j + i) f) :=
    hf.iteratedFDeriv_right (by exact_mod_cast (Nat.sub_add_cancel hm).le)
  exact ev.contDiff.comp h1

lemma dxyAux_perX {N : ℝ} {i j : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ∀ q : ℝ × ℝ, f (q.1 + 2 * π * N, q.2) = f q) :
    ∀ q : ℝ × ℝ, dxyAux i j f (q.1 + 2 * π * N, q.2) = dxyAux i j f q := fun q => by
  dsimp only [dxyAux]
  have hshift : (fun p : ℝ × ℝ => f (p + (2 * π * N, (0 : ℝ)))) = f :=
    funext fun p => by simpa [Prod.add_def] using hf p
  have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (i + j) (f := f) (2 * π * N, (0 : ℝ)) q
  rw [hshift] at h1
  have hpair : q + (2 * π * N, (0 : ℝ)) = (q.1 + 2 * π * N, q.2) := by ext <;> simp
  rw [hpair] at h1
  rw [← h1]

/-- `dxyAux` preserves vertical boundary vanishing! -/
lemma dxyAux_zero_of_abs {lo hi δ : ℝ} {i j : ℕ} {ψ : ℝ × ℝ → ℝ}
    (hψ : ∀ q : ℝ × ℝ, (|q.2| ≤ lo + δ ∨ hi - δ ≤ |q.2|) → ψ q = 0) :
    ∀ q : ℝ × ℝ, (|q.2| < lo + δ ∨ hi - δ < |q.2|) → dxyAux i j ψ q = 0 := by
  intro q hq
  have hopen : IsOpen {p : ℝ × ℝ | |p.2| < lo + δ ∨ hi - δ < |p.2|} :=
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).union
      (isOpen_lt continuous_const (continuous_abs.comp continuous_snd))
  have hloc : ψ =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hq] with p hp
    exact hψ p (hp.imp le_of_lt le_of_lt)
  dsimp only [dxyAux]
  rw [(hloc.iteratedFDeriv ℝ (i + j)).eq_of_nhds]
  rcases Nat.eq_zero_or_pos (i + j) with h0 | hpos
  · simp
  · rw [congrFun (iteratedFDeriv_const_of_ne hpos.ne' (0 : ℝ)) q]; simp

/-- 1-step horizontal IBP on `[0, 2πN] × E` for `C¹` `2πN`-periodic functions `f, g`. -/
lemma ibp_x_cyl {N lo hi : ℝ} (hN : 0 < N) (hlo : 0 < lo) (hlt : lo < hi)
    {f g : ℝ × ℝ → ℝ} (hf_cd : ContDiff ℝ (1 : ℕ) f) (hg_cd : ContDiff ℝ (1 : ℕ) g)
    (hf_per : ∀ q : ℝ × ℝ, f (q.1 + 2 * π * N, q.2) = f q)
    (hg_per : ∀ q : ℝ × ℝ, g (q.1 + 2 * π * N, q.2) = g q) :
    let E : Set ℝ := Icc (-hi) (-lo) ∪ Icc lo hi
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict E)
    ∫ q, f q * deriv (fun x => g (x, q.2)) q.1 ∂μ =
      -∫ q, deriv (fun x => f (x, q.2)) q.1 * g q ∂μ := by
  intro E μ
  have hP_pos : 0 < 2 * π * N := by positivity
  have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  have hfx_cont : Continuous (fun q : ℝ × ℝ => deriv (fun x => f (x, q.2)) q.1) := by
    have heq : (fun q : ℝ × ℝ => deriv (fun x => f (x, q.2)) q.1) = fun q => fderiv ℝ f q (1, 0) := by
      ext q
      exact ((hf_cd.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.1
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp (hf_cd.continuous_fderiv (by simp))
  have hgx_cont : Continuous (fun q : ℝ × ℝ => deriv (fun x => g (x, q.2)) q.1) := by
    have heq : (fun q : ℝ × ℝ => deriv (fun x => g (x, q.2)) q.1) = fun q => fderiv ℝ g q (1, 0) := by
      ext q
      exact ((hg_cd.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.1
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp (hg_cd.continuous_fderiv (by simp))
  have hK_comp : IsCompact (Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi) := isCompact_Icc.prod isCompact_Icc
  have hμ_supp : ∀ {h : ℝ × ℝ → ℝ}, Continuous h → Integrable h μ := fun {h} hh => by
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hh.continuousOn
    have hfin1 : IsFiniteMeasure (volume.restrict (Ioc 0 (2 * π * N))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hfin2 : IsFiniteMeasure (volume.restrict E) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono (Set.union_subset
          (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) le_rfl) : E ⊆ Icc (-hi) hi)).trans_lt
          measure_Icc_lt_top⟩
    refine Integrable.of_bound hh.aestronglyMeasurable (max 0 M) ?_
    have hae1 : ∀ᵐ q : ℝ × ℝ ∂μ, q.1 ∈ Ioc 0 (2 * π * N) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have hae2 : ∀ᵐ q : ℝ × ℝ ∂μ, q.2 ∈ E :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)
    filter_upwards [hae1, hae2] with q hq1 hq2
    have hmem : q ∈ Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi := by
      refine ⟨⟨hq1.1.le, hq1.2⟩, ?_⟩
      rcases hq2 with h1 | h2
      · exact ⟨h1.1, by linarith [h1.2]⟩
      · exact ⟨by linarith [h2.1], h2.2⟩
    exact (hM q hmem).trans (le_max_right _ _)
  have hint1 : Integrable (fun q => f q * deriv (fun x => g (x, q.2)) q.1) μ :=
    hμ_supp (hf_cd.continuous.mul hgx_cont)
  have hint2 : Integrable (fun q => deriv (fun x => f (x, q.2)) q.1 * g q) μ :=
    hμ_supp (hfx_cont.mul hg_cd.continuous)
  rw [integral_prod_symm _ hint1, integral_prod_symm _ hint2, ← integral_neg]
  refine setIntegral_congr_ae hE_meas (Eventually.of_forall fun y _ => ?_)
  rw [← intervalIntegral.integral_of_le hP_pos.le, ← intervalIntegral.integral_of_le hP_pos.le]
  have hf_d : ∀ x : ℝ, HasDerivAt (fun s => f (s, y)) (deriv (fun s => f (s, y)) x) x := fun x =>
    (((hf_cd.differentiable (by simp) (x, y)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).differentiableAt).hasDerivAt
  have hg_d : ∀ x : ℝ, HasDerivAt (fun s => g (s, y)) (deriv (fun s => g (s, y)) x) x := fun x =>
    (((hg_cd.differentiable (by simp) (x, y)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).differentiableAt).hasDerivAt
  have hc1 : Continuous (fun x => f (x, y) * deriv (fun s => g (s, y)) x) :=
    (hf_cd.continuous.comp (continuous_id.prodMk continuous_const)).mul
      (hgx_cont.comp (continuous_id.prodMk continuous_const))
  have hc2 : Continuous (fun x => deriv (fun s => f (s, y)) x * g (x, y)) :=
    (hfx_cont.comp (continuous_id.prodMk continuous_const)).mul
      (hg_cd.continuous.comp (continuous_id.prodMk continuous_const))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => f (x, y) * g (x, y))
    (f' := fun x => deriv (fun s => f (s, y)) x * g (x, y) + f (x, y) * deriv (fun s => g (s, y)) x)
    (a := 0) (b := 2 * π * N)
    (fun x _ => (hf_d x).mul (hg_d x))
    ((hc2.add hc1).intervalIntegrable 0 (2 * π * N))
  have hper_fg : f (2 * π * N, y) * g (2 * π * N, y) - f (0, y) * g (0, y) = 0 := by
    have h1 := hf_per (0, y); have h2 := hg_per (0, y)
    simp only [zero_add] at h1 h2
    rw [h1, h2, sub_self]
  rw [hper_fg] at hftc
  have hadd := intervalIntegral.integral_add (hc2.intervalIntegrable (μ := volume) 0 (2 * π * N))
    (hc1.intervalIntegrable (μ := volume) 0 (2 * π * N))
  linarith [hftc, hadd]

/-- 1-step vertical IBP on `[0, 2πN] × E` for `C¹` functions `f, g` when `g` vanishes at `∂E`. -/
lemma ibp_y_cyl {N lo hi : ℝ} (hN : 0 < N) (hlo : 0 < lo) (hlt : lo < hi)
    {f g : ℝ × ℝ → ℝ} (hf_cd : ContDiff ℝ (1 : ℕ) f) (hg_cd : ContDiff ℝ (1 : ℕ) g)
    (hg_bdry : ∀ x : ℝ, g (x, -hi) = 0 ∧ g (x, -lo) = 0 ∧ g (x, lo) = 0 ∧ g (x, hi) = 0) :
    let E : Set ℝ := Icc (-hi) (-lo) ∪ Icc lo hi
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict E)
    ∫ q, f q * deriv (fun y => g (q.1, y)) q.2 ∂μ =
      -∫ q, deriv (fun y => f (q.1, y)) q.2 * g q ∂μ := by
  intro E μ
  have hP_pos : 0 < 2 * π * N := by positivity
  have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  have hfy_cont : Continuous (fun q : ℝ × ℝ => deriv (fun y => f (q.1, y)) q.2) := by
    have heq : (fun q : ℝ × ℝ => deriv (fun y => f (q.1, y)) q.2) = fun q => fderiv ℝ f q (0, 1) := by
      ext q
      exact ((hf_cd.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.2
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp (hf_cd.continuous_fderiv (by simp))
  have hgy_cont : Continuous (fun q : ℝ × ℝ => deriv (fun y => g (q.1, y)) q.2) := by
    have heq : (fun q : ℝ × ℝ => deriv (fun y => g (q.1, y)) q.2) = fun q => fderiv ℝ g q (0, 1) := by
      ext q
      exact ((hg_cd.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.2
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp (hg_cd.continuous_fderiv (by simp))
  have hK_comp : IsCompact (Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi) := isCompact_Icc.prod isCompact_Icc
  have hμ_supp : ∀ {h : ℝ × ℝ → ℝ}, Continuous h → Integrable h μ := fun {h} hh => by
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hh.continuousOn
    have hfin1 : IsFiniteMeasure (volume.restrict (Ioc 0 (2 * π * N))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hfin2 : IsFiniteMeasure (volume.restrict E) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono (Set.union_subset
          (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) le_rfl) : E ⊆ Icc (-hi) hi)).trans_lt
          measure_Icc_lt_top⟩
    refine Integrable.of_bound hh.aestronglyMeasurable (max 0 M) ?_
    have hae1 : ∀ᵐ q : ℝ × ℝ ∂μ, q.1 ∈ Ioc 0 (2 * π * N) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have hae2 : ∀ᵐ q : ℝ × ℝ ∂μ, q.2 ∈ E :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)
    filter_upwards [hae1, hae2] with q hq1 hq2
    have hmem : q ∈ Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi := by
      refine ⟨⟨hq1.1.le, hq1.2⟩, ?_⟩
      rcases hq2 with h1 | h2
      · exact ⟨h1.1, by linarith [h1.2]⟩
      · exact ⟨by linarith [h2.1], h2.2⟩
    exact (hM q hmem).trans (le_max_right _ _)
  have hint1 : Integrable (fun q => f q * deriv (fun y => g (q.1, y)) q.2) μ :=
    hμ_supp (hf_cd.continuous.mul hgy_cont)
  have hint2 : Integrable (fun q => deriv (fun y => f (q.1, y)) q.2 * g q) μ :=
    hμ_supp (hfy_cont.mul hg_cd.continuous)
  rw [integral_prod _ hint1, integral_prod _ hint2, ← integral_neg]
  refine setIntegral_congr_ae measurableSet_Ioc (Eventually.of_forall fun x _ => ?_)
  have hdisj : Disjoint (Icc (-hi) (-lo)) (Icc lo hi) :=
    Set.disjoint_left.2 fun y h1 h2 => by linarith [h1.2, h2.1]
  have hc1 : Continuous (fun y => f (x, y) * deriv (fun s => g (x, s)) y) :=
    (hf_cd.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (hgy_cont.comp (continuous_const.prodMk continuous_id))
  have hc2 : Continuous (fun y => deriv (fun s => f (x, s)) y * g (x, y)) :=
    (hfy_cont.comp (continuous_const.prodMk continuous_id)).mul
      (hg_cd.continuous.comp (continuous_const.prodMk continuous_id))
  rw [setIntegral_union hdisj measurableSet_Icc hc1.integrableOn_Icc hc1.integrableOn_Icc,
    setIntegral_union hdisj measurableSet_Icc hc2.integrableOn_Icc hc2.integrableOn_Icc]
  have hibp_seg : ∀ a b : ℝ, a ≤ b → g (x, a) = 0 → g (x, b) = 0 →
      ∫ y in Icc a b, f (x, y) * deriv (fun s => g (x, s)) y =
        -∫ y in Icc a b, deriv (fun s => f (x, s)) y * g (x, y) := by
    intro a b hab hga hgb
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab]
    have hf_d : ∀ y : ℝ, HasDerivAt (fun s => f (x, s)) (deriv (fun s => f (x, s)) y) y := fun y =>
      (((hf_cd.differentiable (by simp) (x, y)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).differentiableAt).hasDerivAt
    have hg_d : ∀ y : ℝ, HasDerivAt (fun s => g (x, s)) (deriv (fun s => g (x, s)) y) y := fun y =>
      (((hg_cd.differentiable (by simp) (x, y)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).differentiableAt).hasDerivAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => f (x, y) * g (x, y))
      (f' := fun y => deriv (fun s => f (x, s)) y * g (x, y) + f (x, y) * deriv (fun s => g (x, s)) y)
      (a := a) (b := b) (fun y _ => (hf_d y).mul (hg_d y)) ((hc2.add hc1).intervalIntegrable a b)
    rw [hga, hgb, mul_zero, mul_zero, sub_self] at hftc
    have hadd := intervalIntegral.integral_add (hc2.intervalIntegrable (μ := volume) a b)
      (hc1.intervalIntegrable (μ := volume) a b)
    linarith [hftc, hadd]
  have hbd := hg_bdry x
  have hneg := hibp_seg (-hi) (-lo) (by linarith) hbd.1 hbd.2.1
  have hpos := hibp_seg lo hi hlt.le hbd.2.2.1 hbd.2.2.2
  linarith

/-- Full mixed-partial IBP on the cylinder `[0, 2πN] × E` (zero Schwarz needed!):
`∫ q, f q * dxyAux i j ψ q ∂μ = (-1)^(i+j) * ∫ q, dyxAux j i f q * ψ q ∂μ`. -/
theorem ibp_dxy_cyl {N lo hi : ℝ} (hN : 0 < N) (hlo : 0 < lo) (hlt : lo < hi)
    {i j : ℕ} {f ψ : ℝ × ℝ → ℝ}
    (hf_cd : ContDiff ℝ (i + j : ℕ) f)
    (hf_per : ∀ q : ℝ × ℝ, f (q.1 + 2 * π * N, q.2) = f q)
    (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_per : ∀ q : ℝ × ℝ, ψ (q.1 + 2 * π * N, q.2) = ψ q)
    {δ : ℝ} (hδ : 0 < δ) (hψ_zero : ∀ q : ℝ × ℝ, (|q.2| ≤ lo + δ ∨ hi - δ ≤ |q.2|) → ψ q = 0) :
    let E : Set ℝ := Icc (-hi) (-lo) ∪ Icc lo hi
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict E)
    ∫ q, f q * dxyAux i j ψ q ∂μ = (-1 : ℝ) ^ (i + j) * ∫ q, dyxAux j i f q * ψ q ∂μ := by
  intro E μ
  induction i generalizing f with
  | zero =>
    simp only [Nat.zero_add] at hf_cd ⊢
    induction j generalizing f with
    | zero => simp [dxyAux_zero_zero, dyxAux_zero_zero]
    | succ j ihj =>
      have hf1 : ContDiff ℝ (1 : ℕ) f := hf_cd.of_le (by exact_mod_cast (show 1 ≤ j + 1 by omega))
      have hψj_cd : ContDiff ℝ (1 : ℕ) (dxyAux 0 j ψ) :=
        (dxyAux_contDiff (m := j + 1) (by omega) (hψ_cd.of_le (WithTop.coe_le_coe.2 le_top))).of_le
          (by exact_mod_cast (show 1 ≤ j + 1 - (0 + j) by omega))
      have hψj_bdry : ∀ x : ℝ,
          dxyAux 0 j ψ (x, -hi) = 0 ∧ dxyAux 0 j ψ (x, -lo) = 0 ∧
          dxyAux 0 j ψ (x, lo) = 0 ∧ dxyAux 0 j ψ (x, hi) = 0 := fun x => by
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact dxyAux_zero_of_abs hψ_zero (x, -hi) (Or.inr (by rw [abs_neg, abs_of_pos (hlo.trans hlt)]; linarith))
        · exact dxyAux_zero_of_abs hψ_zero (x, -lo) (Or.inl (by rw [abs_neg, abs_of_pos hlo]; linarith))
        · exact dxyAux_zero_of_abs hψ_zero (x, lo) (Or.inl (by rw [abs_of_pos hlo]; linarith))
        · exact dxyAux_zero_of_abs hψ_zero (x, hi) (Or.inr (by rw [abs_of_pos (hlo.trans hlt)]; linarith))
      have hrew_ψ : (fun q => f q * dxyAux 0 (j + 1) ψ q) =
          fun q => f q * deriv (fun y => dxyAux 0 j ψ (q.1, y)) q.2 := by
        ext q; rw [dxyAux_succ_right (hψ_cd.of_le (WithTop.coe_le_coe.2 le_top)) q]
      rw [hrew_ψ, ibp_y_cyl hN hlo hlt hf1 hψj_cd hψj_bdry]
      let fy : ℝ × ℝ → ℝ := fun q => deriv (fun y => f (q.1, y)) q.2
      have hfy_eq : fy = dxyAux 0 1 f := by
        ext q; dsimp only [fy]
        rw [dxyAux_succ_right hf1 q]; simp [dxyAux_zero_zero]
      have hfy_cd : ContDiff ℝ (j : ℕ) fy := by
        rw [hfy_eq]
        exact (dxyAux_contDiff (m := j + 1) (by omega) hf_cd).of_le
          (by exact_mod_cast (show j ≤ j + 1 - (0 + 1) by omega))
      have hfy_per : ∀ q : ℝ × ℝ, fy (q.1 + 2 * π * N, q.2) = fy q := by
        rw [hfy_eq]; exact dxyAux_perX hf_per
      have hstep := ihj hfy_per hfy_cd
      rw [show ∫ q, deriv (fun y => f (q.1, y)) q.2 * dxyAux 0 j ψ q ∂μ =
          ∫ q, fy q * dxyAux 0 j ψ q ∂μ from rfl, hstep]
      have hcomm : ∀ q : ℝ × ℝ, dyxAux j 0 fy q = dyxAux (j + 1) 0 f q :=
        fun q => dyxAux_deriv_y hf_cd q
      simp_rw [hcomm]
      rw [pow_succ]; ring
  | succ i ihi =>
    have hf1 : ContDiff ℝ (1 : ℕ) f := hf_cd.of_le (by exact_mod_cast (show 1 ≤ i + 1 + j by omega))
    have hψij_cd : ContDiff ℝ (1 : ℕ) (dxyAux i j ψ) :=
      (dxyAux_contDiff (m := i + j + 1) (by omega) (hψ_cd.of_le (WithTop.coe_le_coe.2 le_top))).of_le
        (by exact_mod_cast (show 1 ≤ i + j + 1 - (i + j) by omega))
    have hrew_ψ : (fun q => f q * dxyAux (i + 1) j ψ q) =
        fun q => f q * deriv (fun x => dxyAux i j ψ (x, q.2)) q.1 := by
      ext q; rw [dxyAux_succ_left (hψ_cd.of_le (WithTop.coe_le_coe.2 le_top)) q]
    rw [hrew_ψ, ibp_x_cyl hN hlo hlt hf1 hψij_cd hf_per (dxyAux_perX hψ_per)]
    let fx : ℝ × ℝ → ℝ := fun q => deriv (fun x => f (x, q.2)) q.1
    have hfx_eq : fx = dxyAux 1 0 f := by
      ext q; dsimp only [fx]
      rw [dxyAux_succ_left hf1 q]; simp [dxyAux_zero_zero]
    have hfx_cd : ContDiff ℝ (i + j : ℕ) fx := by
      rw [hfx_eq]
      exact (dxyAux_contDiff (m := i + 1 + j) (by omega) hf_cd).of_le
        (by exact_mod_cast (show i + j ≤ i + 1 + j - (1 + 0) by omega))
    have hfx_per : ∀ q : ℝ × ℝ, fx (q.1 + 2 * π * N, q.2) = fx q := by
      rw [hfx_eq]; exact dxyAux_perX hf_per
    have hstep := ihi hfx_cd hfx_per
    rw [show ∫ q, deriv (fun x => f (x, q.2)) q.1 * dxyAux i j ψ q ∂μ =
        ∫ q, fx q * dxyAux i j ψ q ∂μ from rfl, hstep]
    have hcomm : ∀ q : ℝ × ℝ, dyxAux j i fx q = dyxAux j (i + 1) f q := fun q =>
      dyxAux_deriv_x (hf_cd.of_le (by exact_mod_cast (show j + i + 1 ≤ i + 1 + j by omega))) q
    simp_rw [hcomm]
    have hpow : (-1 : ℝ) ^ (i + 1 + j) = -((-1 : ℝ) ^ (i + j)) := by
      rw [show i + 1 + j = (i + j) + 1 by omega, pow_succ]; ring
    rw [hpow]; ring

/-! ### 6. Horizontal Differentiability of `Tcut` for `C¹` Periodic `q` & Master `O(A / d)` `H^m` Bound -/

/-- Horizontal differentiability of `T d' (x, y)` for `C²` small `Ze` and `C¹` bounded `qe` on `ℝ²`:
by shifting `u = x - x'` and applying `hasDerivAt_integral_of_dominated_loc_of_deriv_le`
(the `O(|u| + |y - y'|)` difference `Ze_x(x, y) - Ze_x(x - u, y')` cancels one power of the
`r⁻²` singularity of `∂_2 Gcut`, leaving the standard integrable `r⁻¹` envelope!). -/
lemma Tcut_differentiableAt_x (ϱ : GevreyBump) {lo hi d' : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (hd' : 4 * (hi + 1) ≤ d')
    {Ze qe : ℝ × ℝ → ℝ}
    (hZe_cd : ContDiff ℝ (2 : ℕ) Ze)
    (hZe_bd : ∀ i ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze p‖ ≤ 1 / 4)
    (hqe_cd : ContDiff ℝ (1 : ℕ) qe)
    {Mq : ℝ} (hMq_nn : 0 ≤ Mq)
    (hqe_bd : ∀ i ≤ 1, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i qe p‖ ≤ Mq)
    {a : ℝ × ℝ} (ha : |a.2| ≤ hi) :
    let E : Set ℝ := Icc (-hi) (-lo) ∪ Icc lo hi
    DifferentiableAt ℝ (fun x : ℝ =>
      ∫ x', ∫ y' in E, Gcut ϱ d' (x - x', a.2 - y' + Ze (x, a.2) - Ze (x', y')) * qe (x', y')) a.1 := by
  intro E
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hd'_pos : 0 < d' := by linarith
  have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  let μE : Measure (ℝ × ℝ) := volume.prod (volume.restrict E)
  -- Integrable 2D envelope `env (u, y') = g1(u, y') + g2(u, y')` dominating `1_{|u| ≤ d'} * (rad(u, a.2 - y'))⁻¹`!
  let g1 : ℝ × ℝ → ℝ := fun w =>
    (if |w.1| ≤ 1 then |w.1| ^ (-1 / 2 : ℝ) else 0) *
    (if |a.2 - w.2| ≤ 1 then |a.2 - w.2| ^ (-1 / 2 : ℝ) else 0)
  let g2 : ℝ × ℝ → ℝ := fun w => (if |w.1| ≤ d' then (1 : ℝ) else 0) * (1 : ℝ)
  have hg1_int : Integrable g1 μE := by
    have h1d : Integrable (fun t : ℝ => if |t| ≤ 1 then |t| ^ (-1 / 2 : ℝ) else 0) volume := by
      have h_Ioc : IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ)) (Ioc 0 1) volume :=
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)).1
      have hpos : Integrable (fun t : ℝ => (Ioc 0 1).indicator (fun s : ℝ => s ^ (-1 / 2 : ℝ)) t) volume :=
        (integrable_indicator_iff measurableSet_Ioc).2 h_Ioc
      refine (hpos.add hpos.comp_neg).congr ?_
      have hae : ∀ᵐ t : ℝ ∂volume, t ≠ 0 ∧ t ≠ -1 :=
        (by rw [ae_iff]; simp : ∀ᵐ t : ℝ ∂volume, t ≠ 0).and (by rw [ae_iff]; simp : ∀ᵐ t : ℝ ∂volume, t ≠ -1)
      filter_upwards [hae] with t ⟨ht0, _⟩
      rcases lt_or_gt_of_ne ht0 with hlt0 | hgt0
      · have hnot1 : t ∉ Ioc (0 : ℝ) 1 := fun h => by linarith [h.1]
        by_cases hle1 : |t| ≤ 1
        · have hle1' : -t ≤ 1 := by rwa [abs_of_neg hlt0] at hle1
          have hmem2 : -t ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, hle1'⟩
          simp only [Pi.add_apply, indicator_of_notMem hnot1, indicator_of_mem hmem2, zero_add,
            abs_of_neg hlt0, hle1', ↓reduceIte]
        · have hnot2 : -t ∉ Ioc (0 : ℝ) 1 := fun h => hle1 (by rw [abs_of_neg hlt0]; exact h.2)
          simp only [Pi.add_apply, indicator_of_notMem hnot1, indicator_of_notMem hnot2, add_zero, hle1, ↓reduceIte]
      · have hnot2 : -t ∉ Ioc (0 : ℝ) 1 := fun h => by linarith [h.1]
        by_cases hle1 : |t| ≤ 1
        · have hle1' : t ≤ 1 := by rwa [abs_of_pos hgt0] at hle1
          have hmem1 : t ∈ Ioc (0 : ℝ) 1 := ⟨hgt0, hle1'⟩
          simp only [Pi.add_apply, indicator_of_mem hmem1, indicator_of_notMem hnot2, add_zero,
            abs_of_pos hgt0, hle1', ↓reduceIte]
        · have hnot1 : t ∉ Ioc (0 : ℝ) 1 := fun h => hle1 (by rw [abs_of_pos hgt0]; exact h.2)
          simp only [Pi.add_apply, indicator_of_notMem hnot1, indicator_of_notMem hnot2, add_zero, hle1, ↓reduceIte]
    exact h1d.mul_prod (h1d.comp_sub_left a.2).integrableOn
  have hg2_int : Integrable g2 μE := by
    have h1d : Integrable (fun t : ℝ => if |t| ≤ d' then (1 : ℝ) else 0) volume := by
      have heq : (fun t : ℝ => if |t| ≤ d' then (1 : ℝ) else 0) = (Icc (-d') d').indicator (fun _ => (1 : ℝ)) := by
        ext t; by_cases h : |t| ≤ d'
        · simp only [h, ↓reduceIte, indicator_of_mem (s := Icc (-d') d') (abs_le.1 h)]
        · simp only [h, ↓reduceIte, indicator_of_notMem (s := Icc (-d') d') (fun hm => h (abs_le.2 hm))]
      rw [heq, integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hconstE : IntegrableOn (fun _ : ℝ => (1 : ℝ)) E volume :=
      integrableOn_const (hs := (measure_mono (Set.union_subset
        (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) le_rfl) : E ⊆ Icc (-hi) hi) |>.trans_lt
        measure_Icc_lt_top).ne)
    exact h1d.mul_prod hconstE
  -- Key geometric comparison: for all `x, u, y'`, `|Ze(x, a.2) - Ze(x - u, y')| ≤ (1/2) * √(u² + (a.2 - y')²)`!
  have hrad_cmp : ∀ (x u y' : ℝ),
      (1 / 2 : ℝ) * √(u ^ 2 + (a.2 - y') ^ 2) ≤ √(u ^ 2 + (a.2 - y' + Ze (x, a.2) - Ze (x - u, y')) ^ 2) := by
    intro x u y'
    have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := Ze) (s := univ) (C := 1 / 4)
      (fun p _ => hZe_cd.differentiable (by simp) p)
      (fun p _ => by simpa [norm_iteratedFDeriv_one] using hZe_bd 1 (by omega) p)
      convex_univ (mem_univ (x - u, y')) (mem_univ (x, a.2))
    rw [Real.norm_eq_abs] at hlip
    have hnorm_le : ‖(x, a.2) - (x - u, y')‖ ≤ √(u ^ 2 + (a.2 - y') ^ 2) := by
      rw [Prod.norm_def]
      apply max_le
      · change |x - (x - u)| ≤ _; rw [sub_sub_cancel, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (a.2 - y')])
      · change |a.2 - y'| ≤ _; rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
    have hsq_nn : 0 ≤ √(u ^ 2 + (a.2 - y') ^ 2) := Real.sqrt_nonneg _
    have hΔ : |Ze (x, a.2) - Ze (x - u, y')| ≤ (1 / 2 : ℝ) * √(u ^ 2 + (a.2 - y') ^ 2) := by linarith
    have htri : √(u ^ 2 + (a.2 - y') ^ 2) ≤
        √(u ^ 2 + (a.2 - y' + Ze (x, a.2) - Ze (x - u, y')) ^ 2) + |Ze (x, a.2) - Ze (x - u, y')| := by
      have hsq : (√(u ^ 2 + (a.2 - y') ^ 2)) ^ 2 ≤
          (√(u ^ 2 + (a.2 - y' + Ze (x, a.2) - Ze (x - u, y')) ^ 2) + |Ze (x, a.2) - Ze (x - u, y')|) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (by positivity), sq_abs]
        have h1 : |a.2 - y' + (Ze (x, a.2) - Ze (x - u, y'))| ≤
            √(u ^ 2 + (a.2 - y' + Ze (x, a.2) - Ze (x - u, y')) ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by
            have : a.2 - y' + (Ze (x, a.2) - Ze (x - u, y')) = a.2 - y' + Ze (x, a.2) - Ze (x - u, y') := by ring
            rw [this]; linarith [sq_nonneg u])
        have h2 : -(2 * (a.2 - y' + (Ze (x, a.2) - Ze (x - u, y'))) * (Ze (x, a.2) - Ze (x - u, y'))) ≤
            2 * √(u ^ 2 + (a.2 - y' + Ze (x, a.2) - Ze (x - u, y')) ^ 2) * |Ze (x, a.2) - Ze (x - u, y')| := by
          calc -(2 * (a.2 - y' + (Ze (x, a.2) - Ze (x - u, y'))) * (Ze (x, a.2) - Ze (x - u, y')))
              ≤ |2 * (a.2 - y' + (Ze (x, a.2) - Ze (x - u, y'))) * (Ze (x, a.2) - Ze (x - u, y'))| := neg_le_abs _
            _ = 2 * |a.2 - y' + (Ze (x, a.2) - Ze (x - u, y'))| * |Ze (x, a.2) - Ze (x - u, y')| := by
                rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
            _ ≤ 2 * √(u ^ 2 + (a.2 - y' + Ze (x, a.2) - Ze (x - u, y')) ^ 2) * |Ze (x, a.2) - Ze (x - u, y')| := by gcongr
        nlinarith
      have hnn1 : 0 ≤ √(u ^ 2 + (a.2 - y') ^ 2) := Real.sqrt_nonneg _
      have hnn2 : 0 ≤ √(u ^ 2 + (a.2 - y' + Ze (x, a.2) - Ze (x - u, y')) ^ 2) + |Ze (x, a.2) - Ze (x - u, y')| := by positivity
      nlinarith [sq_nonneg (√(u ^ 2 + (a.2 - y') ^ 2) -
        (√(u ^ 2 + (a.2 - y' + Ze (x, a.2) - Ze (x - u, y')) ^ 2) + |Ze (x, a.2) - Ze (x - u, y')|))]
    linarith
  -- Helper: `(√(u² + (a.2 - y')²))⁻¹ ≤ g1 (u, y') + g2 (u, y')` when `|u| ≤ d'`, `u ≠ 0`, `y' ≠ a.2`!
  have hinv_env : ∀ (u y' : ℝ), |u| ≤ d' → u ≠ 0 → y' ≠ a.2 →
      (√(u ^ 2 + (a.2 - y') ^ 2))⁻¹ ≤ g1 (u, y') + g2 (u, y') := by
    intro u y' hu_le hu0 hy0
    by_cases hr1 : √(u ^ 2 + (a.2 - y') ^ 2) ≤ 1
    · have hu1 : |u| ≤ 1 := by
        calc |u| = √(u ^ 2) := (Real.sqrt_sq_eq_abs u).symm
          _ ≤ √(u ^ 2 + (a.2 - y') ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (a.2 - y')])
          _ ≤ 1 := hr1
      have hv1 : |a.2 - y'| ≤ 1 := by
        calc |a.2 - y'| = √((a.2 - y') ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ √(u ^ 2 + (a.2 - y') ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
          _ ≤ 1 := hr1
      have ha_pos : 0 < |u| := abs_pos.2 hu0
      have hb_pos : 0 < |a.2 - y'| := abs_pos.2 (sub_ne_zero.2 hy0.symm)
      have hamgm : √(|u| * |a.2 - y'|) ≤ √(u ^ 2 + (a.2 - y') ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (|u| - |a.2 - y'|), sq_abs u, sq_abs (a.2 - y')])
      have hle_g1 : (√(u ^ 2 + (a.2 - y') ^ 2))⁻¹ ≤ g1 (u, y') := by
        dsimp only [g1]; simp only [hu1, hv1, ↓reduceIte]
        calc (√(u ^ 2 + (a.2 - y') ^ 2))⁻¹
            ≤ (√(|u| * |a.2 - y'|))⁻¹ := inv_anti₀ (Real.sqrt_pos.2 (mul_pos ha_pos hb_pos)) hamgm
          _ = (√|u|)⁻¹ * (√|a.2 - y'|)⁻¹ := by rw [Real.sqrt_mul ha_pos.le, mul_inv]
          _ = |u| ^ (-1 / 2 : ℝ) * |a.2 - y'| ^ (-1 / 2 : ℝ) := by
              rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_neg ha_pos.le,
                ← Real.rpow_neg hb_pos.le]; norm_num
      have hg2_nn : 0 ≤ g2 (u, y') := by dsimp only [g2]; simp [hu_le]
      linarith
    · push Not at hr1
      have hinv1 : (√(u ^ 2 + (a.2 - y') ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1.le
      have hg1_nn : 0 ≤ g1 (u, y') := by dsimp only [g1]; split_ifs <;> positivity
      have hg2_1 : g2 (u, y') = 1 := by dsimp only [g2]; simp [hu_le]
      linarith
  -- Rewrite the iterated integral as `∫ w ∂μE, F x w` where `w = (u, y')` (`u = x - x'`)!
  let F : ℝ → ℝ × ℝ → ℝ := fun x w =>
    (2 * π)⁻¹ * ϱ.toFun (w.1 / d') *
      (w.1 ^ 2 + (a.2 - w.2 + Ze (x, a.2) - Ze (x - w.1, w.2)) ^ 2) ^ (-1 / 2 : ℝ) * qe (x - w.1, w.2)
  have hZex_eq : ∀ p : ℝ × ℝ, HasDerivAt (fun x => Ze (x, p.2)) (fderiv ℝ Ze p (1, 0)) p.1 := fun p =>
    (hZe_cd.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hqex_eq : ∀ p : ℝ × ℝ, HasDerivAt (fun x => qe (x, p.2)) (fderiv ℝ qe p (1, 0)) p.1 := fun p =>
    (hqe_cd.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  let F' : ℝ → ℝ × ℝ → ℝ := fun x w =>
    (2 * π)⁻¹ * ϱ.toFun (w.1 / d') * (
      -((a.2 - w.2 + Ze (x, a.2) - Ze (x - w.1, w.2)) *
          (w.1 ^ 2 + (a.2 - w.2 + Ze (x, a.2) - Ze (x - w.1, w.2)) ^ 2) ^ (-3 / 2 : ℝ)) *
        (fderiv ℝ Ze (x, a.2) (1, 0) - fderiv ℝ Ze (x - w.1, w.2) (1, 0)) * qe (x - w.1, w.2) +
      (w.1 ^ 2 + (a.2 - w.2 + Ze (x, a.2) - Ze (x - w.1, w.2)) ^ 2) ^ (-1 / 2 : ℝ) *
        fderiv ℝ qe (x - w.1, w.2) (1, 0))
  -- Check `∀ x, (∫ x', ∫ y' in E, Gcut ... * qe) = ∫ w ∂μE, F x w`!
  have hF_int : ∀ x : ℝ, Integrable (F x) μE := by
    intro x
    have hmeas : Measurable (F x) := by
      have h1 : Measurable (fun w : ℝ × ℝ => (2 * π)⁻¹ * ϱ.toFun (w.1 / d')) :=
        (continuous_const.mul (ϱ.smooth.continuous.comp (continuous_fst.div_const d'))).measurable
      have h2 : Measurable (fun w : ℝ × ℝ =>
          (w.1 ^ 2 + (a.2 - w.2 + Ze (x, a.2) - Ze (x - w.1, w.2)) ^ 2) ^ (-1 / 2 : ℝ)) :=
        (measurable_id.pow_const (-1 / 2 : ℝ)).comp
          (((continuous_fst.pow 2).add ((((continuous_const.sub continuous_snd).add continuous_const).sub
            (hZe_cd.continuous.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd))).pow 2)).measurable)
      have h3 : Measurable (fun w : ℝ × ℝ => qe (x - w.1, w.2)) :=
        (hqe_cd.continuous.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)).measurable
      exact (h1.mul h2).mul h3
    refine ((hg1_int.add hg2_int).const_mul (2 * Mq * (2 * π)⁻¹)).mono' hmeas.aestronglyMeasurable ?_
    have hae1 : ∀ᵐ w : ℝ × ℝ ∂μE, w.1 ≠ 0 :=
      Measure.quasiMeasurePreserving_fst.ae (by rw [ae_iff]; simp : ∀ᵐ u : ℝ ∂volume, u ≠ 0)
    have hae2 : ∀ᵐ w : ℝ × ℝ ∂μE, w.2 ≠ a.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae (by rw [ae_iff]; simp : ∀ᵐ y : ℝ ∂volume, y ≠ a.2))
    filter_upwards [hae1, hae2] with w hw1 hw2
    rw [Real.norm_eq_abs]
    dsimp only [F]
    by_cases hu_le : |w.1| ≤ d'
    · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
        abs_of_nonneg (ϱ.range _).1]
      have hq_le : |qe (x - w.1, w.2)| ≤ Mq := by
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hqe_bd 0 (Nat.zero_le 1) (x - w.1, w.2)
      have hrp : |(w.1 ^ 2 + (a.2 - w.2 + Ze (x, a.2) - Ze (x - w.1, w.2)) ^ 2) ^ (-1 / 2 : ℝ)| ≤
          2 * (g1 w + g2 w) := by
        rw [show (w.1 ^ 2 + (a.2 - w.2 + Ze (x, a.2) - Ze (x - w.1, w.2)) ^ 2) ^ (-1 / 2 : ℝ) =
            (√(w.1 ^ 2 + (a.2 - w.2 + Ze (x, a.2) - Ze (x - w.1, w.2)) ^ 2))⁻¹ from
            invRad_eq_inv_sqrt _ _, abs_of_nonneg (by positivity)]
        have hr_pos : 0 < √(w.1 ^ 2 + (a.2 - w.2) ^ 2) :=
          Real.sqrt_pos.2 (by have : 0 < w.1 ^ 2 := sq_pos_of_ne_zero hw1; linarith [sq_nonneg (a.2 - w.2)])
        calc (√(w.1 ^ 2 + (a.2 - w.2 + Ze (x, a.2) - Ze (x - w.1, w.2)) ^ 2))⁻¹
            ≤ ((1 / 2 : ℝ) * √(w.1 ^ 2 + (a.2 - w.2) ^ 2))⁻¹ := inv_anti₀ (by positivity) (hrad_cmp x w.1 w.2)
          _ = 2 * (√(w.1 ^ 2 + (a.2 - w.2) ^ 2))⁻¹ := by rw [mul_inv]; norm_num
          _ ≤ 2 * (g1 w + g2 w) := mul_le_mul_of_nonneg_left (hinv_env w.1 w.2 hu_le hw1 hw2) (by norm_num)
      have hϱ1 : ϱ.toFun (w.1 / d') ≤ 1 := (ϱ.range _).2
      calc (2 * π)⁻¹ * ϱ.toFun (w.1 / d') *
            |(w.1 ^ 2 + (a.2 - w.2 + Ze (x, a.2) - Ze (x - w.1, w.2)) ^ 2) ^ (-1 / 2 : ℝ)| * |qe (x - w.1, w.2)|
          ≤ (2 * π)⁻¹ * 1 * (2 * (g1 w + g2 w)) * Mq := by
            have : 0 ≤ ϱ.toFun (w.1 / d') := (ϱ.range _).1
            gcongr
        _ = 2 * Mq * (2 * π)⁻¹ * (g1 w + g2 w) := by ring
    · push Not at hu_le
      have h0 : ϱ.toFun (w.1 / d') = 0 :=
        gevreyBump_zero_of_ge_one ϱ (by rw [abs_div, abs_of_pos hd'_pos, one_le_div hd'_pos]; exact hu_le.le)
      rw [h0, mul_zero, zero_mul, zero_mul, abs_zero]
      have hg1_nn : 0 ≤ g1 w := by dsimp only [g1]; split_ifs <;> positivity
      have hg2_nn : 0 ≤ g2 w := by dsimp only [g2]; split_ifs <;> positivity
      exact mul_nonneg (by positivity) (add_nonneg hg1_nn hg2_nn)
  have heq_T : ∀ x : ℝ,
      (∫ x', ∫ y' in E, Gcut ϱ d' (x - x', a.2 - y' + Ze (x, a.2) - Ze (x', y')) * qe (x', y')) =
        ∫ w, F x w ∂μE := by
    intro x
    rw [integral_prod _ (hF_int x), ← integral_sub_left_eq_self (fun u => ∫ y' in E, F x (u, y')) volume x]
    congr 1; ext x'
    refine setIntegral_congr_ae hE_meas (Eventually.of_forall fun y' hy' => ?_)
    have hy_abs : |y'| ≤ hi := by
      rcases hy' with h1 | h2
      · exact abs_le.2 ⟨h1.1, by linarith [h1.2]⟩
      · exact abs_le.2 ⟨by linarith [h2.1], h2.2⟩
    have hZ1 : |Ze (x, a.2)| ≤ 1 / 4 := by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hZe_bd 0 (Nat.zero_le 2) (x, a.2)
    have hZ2 : |Ze (x', y')| ≤ 1 / 4 := by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hZe_bd 0 (Nat.zero_le 2) (x', y')
    have hv_bd : |a.2 - y' + Ze (x, a.2) - Ze (x', y')| ≤ 2 * hi + 1 / 2 := by
      have h1 := abs_sub (a.2 - y' + Ze (x, a.2)) (Ze (x', y'))
      have h2 := abs_add_le (a.2 - y') (Ze (x, a.2))
      have h3 := abs_sub a.2 y'
      linarith
    have hϱ2 : ϱ.toFun ((a.2 - y' + Ze (x, a.2) - Ze (x', y')) / d') = 1 :=
      ϱ.one _ (by rw [abs_div, abs_of_pos hd'_pos, div_le_iff₀ hd'_pos]; linarith)
    dsimp only [Gcut, F]
    rw [sub_sub_cancel, hϱ2, mul_one]
    have hinv_eq : (√((x - x') ^ 2 + (a.2 - y' + Ze (x, a.2) - Ze (x', y')) ^ 2))⁻¹ =
        ((x - x') ^ 2 + (a.2 - y' + Ze (x, a.2) - Ze (x', y')) ^ 2) ^ (-1 / 2 : ℝ) :=
      (invRad_eq_inv_sqrt _ _).symm
    rw [div_eq_mul_inv, mul_inv, hinv_eq]; ring
  simp_rw [heq_T]
  -- Apply `hasDerivAt_integral_of_dominated_loc_of_deriv_le` at `a.1`!
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (F := F) (F' := F') (s := Metric.ball a.1 1) (x₀ := a.1)
    (bound := fun w => 4 * Mq * (2 * π)⁻¹ * (g1 w + g2 w))
    (Metric.ball_mem_nhds a.1 zero_lt_one)
    (Eventually.of_forall fun x => (hF_int x).aestronglyMeasurable)
    (hF_int a.1)
    (by
      have hZ_fc : Continuous (fun p : ℝ × ℝ => fderiv ℝ Ze p (1, 0)) :=
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp (hZe_cd.continuous_fderiv (by simp))
      have hq_fc : Continuous (fun p : ℝ × ℝ => fderiv ℝ qe p (1, 0)) :=
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp (hqe_cd.continuous_fderiv (by simp))
      have hmeas : Measurable (F' a.1) := by
        have h1 : Measurable (fun w : ℝ × ℝ => (2 * π)⁻¹ * ϱ.toFun (w.1 / d')) :=
          (continuous_const.mul (ϱ.smooth.continuous.comp (continuous_fst.div_const d'))).measurable
        have hv_c : Continuous (fun w : ℝ × ℝ => a.2 - w.2 + Ze (a.1, a.2) - Ze (a.1 - w.1, w.2)) :=
          ((continuous_const.sub continuous_snd).add continuous_const).sub
            (hZe_cd.continuous.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd))
        have hr2_c : Continuous (fun w : ℝ × ℝ => w.1 ^ 2 + (a.2 - w.2 + Ze (a.1, a.2) - Ze (a.1 - w.1, w.2)) ^ 2) :=
          (continuous_fst.pow 2).add (hv_c.pow 2)
        have hterm1 : Measurable (fun w : ℝ × ℝ =>
            -((a.2 - w.2 + Ze (a.1, a.2) - Ze (a.1 - w.1, w.2)) *
              (w.1 ^ 2 + (a.2 - w.2 + Ze (a.1, a.2) - Ze (a.1 - w.1, w.2)) ^ 2) ^ (-3 / 2 : ℝ)) *
            (fderiv ℝ Ze (a.1, a.2) (1, 0) - fderiv ℝ Ze (a.1 - w.1, w.2) (1, 0)) * qe (a.1 - w.1, w.2)) :=
          (((hv_c.measurable.mul ((measurable_id.pow_const (-3 / 2 : ℝ)).comp hr2_c.measurable)).neg).mul
            (measurable_const.sub (hZ_fc.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)).measurable)).mul
            (hqe_cd.continuous.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)).measurable
        have hterm2 : Measurable (fun w : ℝ × ℝ =>
            (w.1 ^ 2 + (a.2 - w.2 + Ze (a.1, a.2) - Ze (a.1 - w.1, w.2)) ^ 2) ^ (-1 / 2 : ℝ) *
              fderiv ℝ qe (a.1 - w.1, w.2) (1, 0)) :=
          ((measurable_id.pow_const (-1 / 2 : ℝ)).comp hr2_c.measurable).mul
            (hq_fc.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)).measurable
        exact h1.mul (hterm1.add hterm2)
      exact hmeas.aestronglyMeasurable)
    (by
      have hae1 : ∀ᵐ w : ℝ × ℝ ∂μE, w.1 ≠ 0 :=
        Measure.quasiMeasurePreserving_fst.ae (by rw [ae_iff]; simp : ∀ᵐ u : ℝ ∂volume, u ≠ 0)
      have hae2 : ∀ᵐ w : ℝ × ℝ ∂μE, w.2 ≠ a.2 :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae (by rw [ae_iff]; simp : ∀ᵐ y : ℝ ∂volume, y ≠ a.2))
      filter_upwards [hae1, hae2] with w hw1 hw2 x _
      rw [Real.norm_eq_abs]
      dsimp only [F']
      by_cases hu_le : |w.1| ≤ d'
      · rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
          abs_of_nonneg (ϱ.range _).1]
        let v : ℝ := a.2 - w.2 + Ze (x, a.2) - Ze (x - w.1, w.2)
        let r_til : ℝ := √(w.1 ^ 2 + v ^ 2)
        let r0 : ℝ := √(w.1 ^ 2 + (a.2 - w.2) ^ 2)
        have hr0_pos : 0 < r0 := Real.sqrt_pos.2 (by
          have : 0 < w.1 ^ 2 := sq_pos_of_ne_zero hw1; linarith [sq_nonneg (a.2 - w.2)])
        have hrt_ge : (1 / 2 : ℝ) * r0 ≤ r_til := hrad_cmp x w.1 w.2
        have hrt_pos : 0 < r_til := by linarith
        have hrt_sq : w.1 ^ 2 + v ^ 2 = r_til ^ 2 := (Real.sq_sqrt (by positivity)).symm
        have hv_r3 : |v * (w.1 ^ 2 + v ^ 2) ^ (-3 / 2 : ℝ)| ≤ r_til⁻¹ ^ 2 := by
          have hr3 : (w.1 ^ 2 + v ^ 2) ^ (-3 / 2 : ℝ) = r_til⁻¹ ^ 3 := by
            rw [hrt_sq, ← Real.rpow_natCast r_til 2, ← Real.rpow_mul hrt_pos.le,
              show ((2 : ℕ) : ℝ) * (-3 / 2 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
              Real.rpow_neg hrt_pos.le, Real.rpow_natCast, inv_pow]
          rw [hr3, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.2 hrt_pos.le) 3)]
          have hv_le : |v| ≤ r_til := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.1])
          calc |v| * r_til⁻¹ ^ 3 ≤ r_til * r_til⁻¹ ^ 3 := by gcongr
            _ = r_til⁻¹ ^ 2 := by field_simp [hrt_pos.ne']
        have hZx_diff : |fderiv ℝ Ze (x, a.2) (1, 0) - fderiv ℝ Ze (x - w.1, w.2) (1, 0)| ≤ (1 / 4 : ℝ) * r0 := by
          have hfd_cd : ContDiff ℝ (1 : ℕ) (fderiv ℝ Ze) := ((contDiff_succ_iff_fderiv (n := 1)).1 hZe_cd).2.2
          have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ Ze) (s := univ) (C := 1 / 4)
            (fun p _ => hfd_cd.differentiable (by simp) p)
            (fun p _ => by
              have h2 := hZe_bd 2 le_rfl p
              have hnorm2 : ‖fderiv ℝ (fderiv ℝ Ze) p‖ = ‖iteratedFDeriv ℝ 2 Ze p‖ := by
                rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map,
                  norm_iteratedFDeriv_one]
              rw [hnorm2]; exact h2)
            convex_univ (mem_univ (x - w.1, w.2)) (mem_univ (x, a.2))
          have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
          have hnorm_le : ‖(x, a.2) - (x - w.1, w.2)‖ ≤ r0 := by
            rw [Prod.norm_def]
            apply max_le
            · change |x - (x - w.1)| ≤ _; rw [sub_sub_cancel, ← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (a.2 - w.2)])
            · change |a.2 - w.2| ≤ _; rw [← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.1])
          calc |fderiv ℝ Ze (x, a.2) (1, 0) - fderiv ℝ Ze (x - w.1, w.2) (1, 0)|
              = ‖(fderiv ℝ Ze (x, a.2) - fderiv ℝ Ze (x - w.1, w.2)) ((1 : ℝ), (0 : ℝ))‖ := by
                rw [Real.norm_eq_abs]; rfl
            _ ≤ ‖fderiv ℝ Ze (x, a.2) - fderiv ℝ Ze (x - w.1, w.2)‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ (1 / 4 * ‖(x, a.2) - (x - w.1, w.2)‖) * 1 := by rw [h10]; gcongr
            _ ≤ (1 / 4 : ℝ) * r0 := by linarith
        have hq0 : |qe (x - w.1, w.2)| ≤ Mq := by
          simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hqe_bd 0 (Nat.zero_le 1) (x - w.1, w.2)
        have hq1 : |fderiv ℝ qe (x - w.1, w.2) (1, 0)| ≤ Mq := by
          have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
          calc |fderiv ℝ qe (x - w.1, w.2) (1, 0)| = ‖fderiv ℝ qe (x - w.1, w.2) (1, 0)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ qe (x - w.1, w.2)‖ * ‖((1 : ℝ), (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ Mq * 1 := by rw [h10]; gcongr; simpa [norm_iteratedFDeriv_one] using hqe_bd 1 le_rfl (x - w.1, w.2)
            _ = Mq := mul_one _
        have hrt_inv : r_til⁻¹ ≤ 2 * r0⁻¹ := by
          calc r_til⁻¹ ≤ ((1 / 2 : ℝ) * r0)⁻¹ := inv_anti₀ (by positivity) hrt_ge
            _ = 2 * r0⁻¹ := by rw [mul_inv]; norm_num
        have hterm1_bd : |-(v * (w.1 ^ 2 + v ^ 2) ^ (-3 / 2 : ℝ)) *
              (fderiv ℝ Ze (x, a.2) (1, 0) - fderiv ℝ Ze (x - w.1, w.2) (1, 0)) * qe (x - w.1, w.2)| ≤
            Mq * r0⁻¹ := by
          rw [abs_mul, abs_mul, abs_neg]
          calc |v * (w.1 ^ 2 + v ^ 2) ^ (-3 / 2 : ℝ)| *
                |fderiv ℝ Ze (x, a.2) (1, 0) - fderiv ℝ Ze (x - w.1, w.2) (1, 0)| * |qe (x - w.1, w.2)|
              ≤ r_til⁻¹ ^ 2 * ((1 / 4 : ℝ) * r0) * Mq := by gcongr
            _ ≤ (2 * r0⁻¹) ^ 2 * ((1 / 4 : ℝ) * r0) * Mq := by gcongr
            _ = Mq * r0⁻¹ := by field_simp [hr0_pos.ne']; ring
        have hterm2_bd : |(w.1 ^ 2 + v ^ 2) ^ (-1 / 2 : ℝ) * fderiv ℝ qe (x - w.1, w.2) (1, 0)| ≤
            2 * Mq * r0⁻¹ := by
          rw [show (w.1 ^ 2 + v ^ 2) ^ (-1 / 2 : ℝ) = r_til⁻¹ from invRad_eq_inv_sqrt _ _,
            abs_mul, abs_of_nonneg (by positivity)]
          calc r_til⁻¹ * |fderiv ℝ qe (x - w.1, w.2) (1, 0)| ≤ (2 * r0⁻¹) * Mq := by gcongr
            _ = 2 * Mq * r0⁻¹ := by ring
        have hsum_bd : |-(v * (w.1 ^ 2 + v ^ 2) ^ (-3 / 2 : ℝ)) *
              (fderiv ℝ Ze (x, a.2) (1, 0) - fderiv ℝ Ze (x - w.1, w.2) (1, 0)) * qe (x - w.1, w.2) +
              (w.1 ^ 2 + v ^ 2) ^ (-1 / 2 : ℝ) * fderiv ℝ qe (x - w.1, w.2) (1, 0)| ≤
            4 * Mq * (g1 w + g2 w) := by
          have h1 := (abs_add_le _ _).trans (add_le_add hterm1_bd hterm2_bd)
          have h2 : Mq * r0⁻¹ + 2 * Mq * r0⁻¹ ≤ 4 * Mq * r0⁻¹ := by nlinarith [inv_nonneg.2 hr0_pos.le]
          calc _ ≤ 4 * Mq * r0⁻¹ := h1.trans h2
            _ ≤ 4 * Mq * (g1 w + g2 w) := mul_le_mul_of_nonneg_left (hinv_env w.1 w.2 hu_le hw1 hw2) (by positivity)
        have hϱ1 : ϱ.toFun (w.1 / d') ≤ 1 := (ϱ.range _).2
        calc (2 * π)⁻¹ * ϱ.toFun (w.1 / d') *
              |-(v * (w.1 ^ 2 + v ^ 2) ^ (-3 / 2 : ℝ)) *
                (fderiv ℝ Ze (x, a.2) (1, 0) - fderiv ℝ Ze (x - w.1, w.2) (1, 0)) * qe (x - w.1, w.2) +
                (w.1 ^ 2 + v ^ 2) ^ (-1 / 2 : ℝ) * fderiv ℝ qe (x - w.1, w.2) (1, 0)|
            ≤ (2 * π)⁻¹ * 1 * (4 * Mq * (g1 w + g2 w)) := by
              have : 0 ≤ ϱ.toFun (w.1 / d') := (ϱ.range _).1
              have hg1_nn : 0 ≤ g1 w := by dsimp only [g1]; split_ifs <;> positivity
              have hg2_nn : 0 ≤ g2 w := by dsimp only [g2]; simp [hu_le]
              gcongr
          _ = 4 * Mq * (2 * π)⁻¹ * (g1 w + g2 w) := by ring
      · push Not at hu_le
        have h0 : ϱ.toFun (w.1 / d') = 0 :=
          gevreyBump_zero_of_ge_one ϱ (by rw [abs_div, abs_of_pos hd'_pos, one_le_div hd'_pos]; exact hu_le.le)
        rw [h0, mul_zero, zero_mul, abs_zero]
        have hg1_nn : 0 ≤ g1 w := by dsimp only [g1]; split_ifs <;> positivity
        have hg2_nn : 0 ≤ g2 w := by dsimp only [g2]; split_ifs <;> positivity
        positivity)
    ((hg1_int.add hg2_int).const_mul (4 * Mq * (2 * π)⁻¹))
    (by
      have hae1 : ∀ᵐ w : ℝ × ℝ ∂μE, w.1 ≠ 0 :=
        Measure.quasiMeasurePreserving_fst.ae (by rw [ae_iff]; simp : ∀ᵐ u : ℝ ∂volume, u ≠ 0)
      filter_upwards [hae1] with w hw1 x _
      -- Pointwise chain rule for `x ↦ F x w`!
      have hd_Z1 : HasDerivAt (fun s => Ze (s, a.2)) (fderiv ℝ Ze (x, a.2) (1, 0)) x := hZex_eq (x, a.2)
      have hd_Z2 : HasDerivAt (fun s => Ze (s - w.1, w.2)) (fderiv ℝ Ze (x - w.1, w.2) (1, 0)) x := by
        simpa [Function.comp_def, mul_one] using (hZex_eq (x - w.1, w.2)).comp x ((hasDerivAt_id x).sub_const w.1)
      have hd_v : HasDerivAt (fun s => a.2 - w.2 + Ze (s, a.2) - Ze (s - w.1, w.2))
          (fderiv ℝ Ze (x, a.2) (1, 0) - fderiv ℝ Ze (x - w.1, w.2) (1, 0)) x := by
        simpa [zero_add] using ((hasDerivAt_const x (a.2 - w.2)).fun_add hd_Z1).fun_sub hd_Z2
      have hd_r2 : HasDerivAt (fun s => w.1 ^ 2 + (a.2 - w.2 + Ze (s, a.2) - Ze (s - w.1, w.2)) ^ 2)
          (2 * (a.2 - w.2 + Ze (x, a.2) - Ze (x - w.1, w.2)) *
            (fderiv ℝ Ze (x, a.2) (1, 0) - fderiv ℝ Ze (x - w.1, w.2) (1, 0))) x := by
        have h1 := (hasDerivAt_const x (w.1 ^ 2)).fun_add (hd_v.fun_pow 2)
        convert h1 using 1; simp
      have hr2_pos : 0 < w.1 ^ 2 + (a.2 - w.2 + Ze (x, a.2) - Ze (x - w.1, w.2)) ^ 2 := by
        have : 0 < w.1 ^ 2 := sq_pos_of_ne_zero hw1
        linarith [sq_nonneg (a.2 - w.2 + Ze (x, a.2) - Ze (x - w.1, w.2))]
      have hd_rp : HasDerivAt (fun s => (w.1 ^ 2 + (a.2 - w.2 + Ze (s, a.2) - Ze (s - w.1, w.2)) ^ 2) ^ (-1 / 2 : ℝ))
          (-((a.2 - w.2 + Ze (x, a.2) - Ze (x - w.1, w.2)) *
            (w.1 ^ 2 + (a.2 - w.2 + Ze (x, a.2) - Ze (x - w.1, w.2)) ^ 2) ^ (-3 / 2 : ℝ)) *
            (fderiv ℝ Ze (x, a.2) (1, 0) - fderiv ℝ Ze (x - w.1, w.2) (1, 0))) x := by
        have h1 := hd_r2.rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hr2_pos.ne')
        convert h1 using 1
        norm_num; ring
      have hd_q : HasDerivAt (fun s => qe (s - w.1, w.2)) (fderiv ℝ qe (x - w.1, w.2) (1, 0)) x := by
        simpa [Function.comp_def, mul_one] using (hqex_eq (x - w.1, w.2)).comp x ((hasDerivAt_id x).sub_const w.1)
      have hmul := (hd_rp.fun_mul hd_q).const_mul ((2 * π)⁻¹ * ϱ.toFun (w.1 / d'))
      convert hmul using 1
      funext s; dsimp only [F]; ring)
  exact hres.2.differentiableAt

/-- Helper lemma: the smooth difference integral `G` agrees with `T d₁ - T d₂` on `ℝ × E`. -/
private lemma tail_dxT_diff_eq_T (ϱ : GevreyBump) {lo hi d₁ d₂ Mq : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (m : ℕ)
    (hd₁ : max (4 * (hi + 1)) 12 ≤ d₁) (hd12 : d₁ ≤ d₂)
    {Z Ze q q₀ : ℝ × ℝ → ℝ}
    (hZe_cd : ContDiff ℝ (m + 2 : ℕ) Ze)
    (hZe_bd : ∀ i ≤ m + 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze p‖ ≤ 1 / 4)
    (hZe_eq : ∀ p ∈ (univ : Set ℝ) ×ˢ (Icc (-hi) (-lo) ∪ Icc lo hi), Ze p = Z p)
    (hq₀_meas : Measurable q₀)
    (hq₀_eq : ∀ p ∈ (univ : Set ℝ) ×ˢ (Icc (-hi) (-lo) ∪ Icc lo hi), q₀ p = q p)
    (hMq : ∀ p ∈ (univ : Set ℝ) ×ˢ (Icc (-hi) (-lo) ∪ Icc lo hi), |q p| ≤ Mq)
    (_hMq_nn : 0 ≤ Mq) :
    let hhi_pos : 0 < hi := hlo.trans hlt
    let E : Set ℝ := Icc (-hi) (-lo) ∪ Icc lo hi
    let Kker : ℝ × ℝ → ℝ × ℝ → ℝ := fun x q' =>
      (2 * π)⁻¹ * (ϱ.toFun ((x.1 - q'.1) / d₁) - ϱ.toFun ((x.1 - q'.1) / d₂)) *
        invRad (x.1 - q'.1, clampY hi hhi_pos x.2 - q'.2 + Ze (x.1, clampY hi hhi_pos x.2) - Ze q')
    let G : ℝ × ℝ → ℝ := fun x => ∫ q' in (univ : Set ℝ) ×ˢ E, Kker x q' * q₀ q'
    let T : ℝ → ℝ × ℝ → ℝ := fun d' a =>
      ∫ x', ∫ y' in E, Gcut ϱ d' (a.1 - x', a.2 - y' + Z a - Z (x', y')) * q (x', y')
    ∀ a : ℝ × ℝ, a.2 ∈ E → G a = T d₁ a - T d₂ a := by
  intro hhi_pos E Kker G T a haE
  have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  obtain ⟨_, hγ_eq, _, _⟩ := clampY_props hhi_pos
  have hd₁_hi : 4 * (hi + 1) ≤ d₁ := (le_max_left _ _).trans hd₁
  have hd₁_12 : 12 ≤ d₁ := (le_max_right _ _).trans hd₁
  have hd₁_pos : 0 < d₁ := by linarith
  have hd₂_pos : 0 < d₂ := by linarith
  have ha_abs : |a.2| ≤ hi := by
    rcases haE with h1 | h2
    · exact abs_le.2 ⟨h1.1, by linarith [h1.2]⟩
    · exact abs_le.2 ⟨by linarith [h2.1], h2.2⟩
  have hT_int : ∀ d' : ℝ, max (4 * (hi + 1)) 12 ≤ d' →
      Integrable (fun q' : ℝ × ℝ =>
        Gcut ϱ d' (a.1 - q'.1, a.2 - q'.2 + Z a - Z q') * q q')
        (volume.prod (volume.restrict E)) := by
    intro d' hd'
    have hd'_hi : 4 * (hi + 1) ≤ d' := (le_max_left _ _).trans hd'
    have hd'_pos : 0 < d' := by linarith
    have hrad_cmp : ∀ q' : ℝ × ℝ, (a.1 - q'.1, a.2 - q'.2) ≠ (0, 0) → q'.2 ∈ E →
        (1 / 2 : ℝ) * √((a.1 - q'.1) ^ 2 + (a.2 - q'.2) ^ 2) ≤
          √((a.1 - q'.1) ^ 2 + (a.2 - q'.2 + Z a - Z q') ^ 2) := by
      intro q' _ hq'
      have hΔ : |Z a - Z q'| ≤ (1 / 2 : ℝ) * √((a.1 - q'.1) ^ 2 + (a.2 - q'.2) ^ 2) := by
        rw [← hZe_eq a ⟨trivial, haE⟩, ← hZe_eq q' ⟨trivial, hq'⟩]
        have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
          (f := Ze) (s := univ) (C := 1 / 4)
          (fun x _ => (hZe_cd.differentiable (by simp) x))
          (fun x _ => by simpa [norm_iteratedFDeriv_one] using hZe_bd 1 (by omega) x)
          convex_univ (mem_univ q') (mem_univ a)
        rw [Real.norm_eq_abs] at hlip
        have hnorm_le : ‖a - q'‖ ≤ √((a.1 - q'.1) ^ 2 + (a.2 - q'.2) ^ 2) := by
          rw [Prod.norm_def]
          apply max_le
          · change |a.1 - q'.1| ≤ _; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (a.2 - q'.2)])
          · change |a.2 - q'.2| ≤ _; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (a.1 - q'.1)])
        have hsq_nn : 0 ≤ √((a.1 - q'.1) ^ 2 + (a.2 - q'.2) ^ 2) := Real.sqrt_nonneg _
        linarith
      have htri : √((a.1 - q'.1) ^ 2 + (a.2 - q'.2) ^ 2) ≤
          √((a.1 - q'.1) ^ 2 + (a.2 - q'.2 + Z a - Z q') ^ 2) + |Z a - Z q'| := by
        have hsq : (√((a.1 - q'.1) ^ 2 + (a.2 - q'.2) ^ 2)) ^ 2 ≤
            (√((a.1 - q'.1) ^ 2 + (a.2 - q'.2 + Z a - Z q') ^ 2) + |Z a - Z q'|) ^ 2 := by
          rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (by positivity), sq_abs]
          have h1 : |a.2 - q'.2 + (Z a - Z q')| ≤ √((a.1 - q'.1) ^ 2 + (a.2 - q'.2 + Z a - Z q') ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by
              have : a.2 - q'.2 + (Z a - Z q') = a.2 - q'.2 + Z a - Z q' := by ring
              rw [this]; linarith [sq_nonneg (a.1 - q'.1)])
          have h2 : -(2 * (a.2 - q'.2 + (Z a - Z q')) * (Z a - Z q')) ≤
              2 * √((a.1 - q'.1) ^ 2 + (a.2 - q'.2 + Z a - Z q') ^ 2) * |Z a - Z q'| := by
            calc -(2 * (a.2 - q'.2 + (Z a - Z q')) * (Z a - Z q'))
                ≤ |2 * (a.2 - q'.2 + (Z a - Z q')) * (Z a - Z q')| := neg_le_abs _
              _ = 2 * |a.2 - q'.2 + (Z a - Z q')| * |Z a - Z q'| := by
                  rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
              _ ≤ 2 * √((a.1 - q'.1) ^ 2 + (a.2 - q'.2 + Z a - Z q') ^ 2) * |Z a - Z q'| := by gcongr
          nlinarith
        have hnn1 : 0 ≤ √((a.1 - q'.1) ^ 2 + (a.2 - q'.2) ^ 2) := Real.sqrt_nonneg _
        have hnn2 : 0 ≤ √((a.1 - q'.1) ^ 2 + (a.2 - q'.2 + Z a - Z q') ^ 2) + |Z a - Z q'| := by positivity
        nlinarith [sq_nonneg (√((a.1 - q'.1) ^ 2 + (a.2 - q'.2) ^ 2) -
          (√((a.1 - q'.1) ^ 2 + (a.2 - q'.2 + Z a - Z q') ^ 2) + |Z a - Z q'|))]
      linarith
    let g1 : ℝ × ℝ → ℝ := fun q' =>
      (if |a.1 - q'.1| ≤ 1 then |a.1 - q'.1| ^ (-1 / 2 : ℝ) else 0) *
      (if |a.2 - q'.2| ≤ 1 then |a.2 - q'.2| ^ (-1 / 2 : ℝ) else 0)
    let g2 : ℝ × ℝ → ℝ := fun q' => (if |a.1 - q'.1| ≤ d' then (1 : ℝ) else 0) * (1 : ℝ)
    have hg1_int : Integrable g1 (volume.prod (volume.restrict E)) := by
      have h1d_half : ∀ c : ℝ, Integrable (fun t : ℝ => if |c - t| ≤ 1 then |c - t| ^ (-1 / 2 : ℝ) else 0) volume := by
        intro c
        have h0 : Integrable (fun t : ℝ => if |t| ≤ 1 then |t| ^ (-1 / 2 : ℝ) else 0) volume := by
          have h_Ioc : IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ)) (Ioc 0 1) volume :=
            (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)).1
          have hpos : Integrable (fun t : ℝ => (Ioc 0 1).indicator (fun s : ℝ => s ^ (-1 / 2 : ℝ)) t) volume :=
            (integrable_indicator_iff measurableSet_Ioc).2 h_Ioc
          refine (hpos.add hpos.comp_neg).congr ?_
          have hae : ∀ᵐ t : ℝ ∂volume, t ≠ 0 ∧ t ≠ -1 :=
            (by rw [ae_iff]; simp : ∀ᵐ t : ℝ ∂volume, t ≠ 0).and (by rw [ae_iff]; simp : ∀ᵐ t : ℝ ∂volume, t ≠ -1)
          filter_upwards [hae] with t ⟨ht0, _⟩
          rcases lt_or_gt_of_ne ht0 with hlt0 | hgt0
          · have hnot1 : t ∉ Ioc (0 : ℝ) 1 := fun h => by linarith [h.1]
            by_cases hle1 : |t| ≤ 1
            · have hle1' : -t ≤ 1 := by rwa [abs_of_neg hlt0] at hle1
              have hmem2 : -t ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, hle1'⟩
              simp only [Pi.add_apply, indicator_of_notMem hnot1, indicator_of_mem hmem2, zero_add,
                abs_of_neg hlt0, hle1', ↓reduceIte]
            · have hnot2 : -t ∉ Ioc (0 : ℝ) 1 := fun h => hle1 (by rw [abs_of_neg hlt0]; exact h.2)
              simp only [Pi.add_apply, indicator_of_notMem hnot1, indicator_of_notMem hnot2, add_zero, hle1, ↓reduceIte]
          · have hnot2 : -t ∉ Ioc (0 : ℝ) 1 := fun h => by linarith [h.1]
            by_cases hle1 : |t| ≤ 1
            · have hle1' : t ≤ 1 := by rwa [abs_of_pos hgt0] at hle1
              have hmem1 : t ∈ Ioc (0 : ℝ) 1 := ⟨hgt0, hle1'⟩
              simp only [Pi.add_apply, indicator_of_mem hmem1, indicator_of_notMem hnot2, add_zero,
                abs_of_pos hgt0, hle1', ↓reduceIte]
            · have hnot1 : t ∉ Ioc (0 : ℝ) 1 := fun h => hle1 (by rw [abs_of_pos hgt0]; exact h.2)
              simp only [Pi.add_apply, indicator_of_notMem hnot1, indicator_of_notMem hnot2, add_zero, hle1, ↓reduceIte]
        exact h0.comp_sub_left c
      exact (h1d_half a.1).mul_prod (h1d_half a.2).integrableOn
    have hg2_int : Integrable g2 (volume.prod (volume.restrict E)) := by
      have h1d : Integrable (fun t : ℝ => if |a.1 - t| ≤ d' then (1 : ℝ) else 0) volume := by
        have heq : (fun t : ℝ => if |a.1 - t| ≤ d' then (1 : ℝ) else 0) =
            (Icc (a.1 - d') (a.1 + d')).indicator (fun _ => (1 : ℝ)) := by
          ext t; by_cases h : |a.1 - t| ≤ d'
          · have hm : t ∈ Icc (a.1 - d') (a.1 + d') := by have := abs_le.1 h; exact ⟨by linarith, by linarith⟩
            simp only [h, ↓reduceIte, indicator_of_mem hm]
          · have hm : t ∉ Icc (a.1 - d') (a.1 + d') := fun hm =>
              h (abs_le.2 ⟨by linarith [hm.2], by linarith [hm.1]⟩)
            simp only [h, ↓reduceIte, indicator_of_notMem hm]
        rw [heq, integrable_indicator_iff measurableSet_Icc]
        exact integrableOn_const (hs := measure_Icc_lt_top.ne)
      have hconstE : IntegrableOn (fun _ : ℝ => (1 : ℝ)) E volume :=
        integrableOn_const (hs := (measure_mono (Set.union_subset
          (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) le_rfl) : E ⊆ Icc (-hi) hi) |>.trans_lt
          measure_Icc_lt_top).ne)
      exact h1d.mul_prod hconstE
    have hmeas_int : AEStronglyMeasurable
        (fun q' : ℝ × ℝ => Gcut ϱ d' (a.1 - q'.1, a.2 - q'.2 + Z a - Z q') * q q')
        (volume.prod (volume.restrict E)) := by
      have haeE : ∀ᵐ q' : ℝ × ℝ ∂(volume.prod (volume.restrict E)), q'.2 ∈ E :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)
      have hmeas_alt : Measurable (fun q' : ℝ × ℝ =>
          Gcut ϱ d' (a.1 - q'.1, a.2 - q'.2 + Ze a - Ze q') * q₀ q') :=
        ((NearPot.Gcut_measurable ϱ d').comp
          ((measurable_const.sub measurable_fst).prodMk
            (((measurable_const.sub measurable_snd).add measurable_const).sub hZe_cd.continuous.measurable))).mul
          hq₀_meas
      exact hmeas_alt.aestronglyMeasurable.congr (haeE.mono fun q' hq' => by
        dsimp only
        rw [hZe_eq a ⟨trivial, haE⟩, hZe_eq q' ⟨trivial, hq'⟩, hq₀_eq q' ⟨trivial, hq'⟩])
    refine ((hg1_int.add hg2_int).const_mul (2 * Mq * (2 * π)⁻¹)).mono' hmeas_int ?_
    have haeE : ∀ᵐ q' : ℝ × ℝ ∂(volume.prod (volume.restrict E)), q'.2 ∈ E :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)
    have hae1 : ∀ᵐ q' : ℝ × ℝ ∂(volume.prod (volume.restrict E)), q'.1 ≠ a.1 :=
      Measure.quasiMeasurePreserving_fst.ae (by rw [ae_iff]; simp : ∀ᵐ x : ℝ ∂volume, x ≠ a.1)
    have hae2 : ∀ᵐ q' : ℝ × ℝ ∂(volume.prod (volume.restrict E)), q'.2 ≠ a.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae (by rw [ae_iff]; simp : ∀ᵐ y : ℝ ∂volume, y ≠ a.2))
    filter_upwards [haeE, hae1, hae2] with q' hq' hne1 hne2
    have hne : (a.1 - q'.1, a.2 - q'.2) ≠ (0, 0) := fun h => hne1 (sub_eq_zero.1 (congrArg Prod.fst h)).symm
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d' _)]
    have hG_le : Gcut ϱ d' (a.1 - q'.1, a.2 - q'.2 + Z a - Z q') ≤
        2 * (2 * π)⁻¹ * (g1 q' + g2 q') := by
      unfold Gcut
      by_cases hu_le : |a.1 - q'.1| ≤ d'
      · have hϱ1 : ϱ.toFun ((a.1 - q'.1) / d') ≤ 1 := (ϱ.range _).2
        have hϱ2 : ϱ.toFun ((a.2 - q'.2 + Z a - Z q') / d') ≤ 1 := (ϱ.range _).2
        have hϱ1_nn : 0 ≤ ϱ.toFun ((a.1 - q'.1) / d') := (ϱ.range _).1
        have hϱ2_nn : 0 ≤ ϱ.toFun ((a.2 - q'.2 + Z a - Z q') / d') := (ϱ.range _).1
        have hrc := hrad_cmp q' hne hq'
        have hr_pos : 0 < √((a.1 - q'.1) ^ 2 + (a.2 - q'.2) ^ 2) :=
          Real.sqrt_pos.2 (by
            have : 0 < (a.1 - q'.1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hne1.symm)
            linarith [sq_nonneg (a.2 - q'.2)])
        have hinv : (√((a.1 - q'.1) ^ 2 + (a.2 - q'.2 + Z a - Z q') ^ 2))⁻¹ ≤
            2 * (√((a.1 - q'.1) ^ 2 + (a.2 - q'.2) ^ 2))⁻¹ := by
          calc (√((a.1 - q'.1) ^ 2 + (a.2 - q'.2 + Z a - Z q') ^ 2))⁻¹
              ≤ ((1 / 2 : ℝ) * √((a.1 - q'.1) ^ 2 + (a.2 - q'.2) ^ 2))⁻¹ := inv_anti₀ (by positivity) hrc
            _ = 2 * (√((a.1 - q'.1) ^ 2 + (a.2 - q'.2) ^ 2))⁻¹ := by rw [mul_inv]; norm_num
        have hinv_le : (√((a.1 - q'.1) ^ 2 + (a.2 - q'.2) ^ 2))⁻¹ ≤ g1 q' + g2 q' := by
          by_cases hr1 : √((a.1 - q'.1) ^ 2 + (a.2 - q'.2) ^ 2) ≤ 1
          · have hu1 : |a.1 - q'.1| ≤ 1 := by
              calc |a.1 - q'.1| = √((a.1 - q'.1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
                _ ≤ √((a.1 - q'.1) ^ 2 + (a.2 - q'.2) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (a.2 - q'.2)])
                _ ≤ 1 := hr1
            have hv1 : |a.2 - q'.2| ≤ 1 := by
              calc |a.2 - q'.2| = √((a.2 - q'.2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
                _ ≤ √((a.1 - q'.1) ^ 2 + (a.2 - q'.2) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (a.1 - q'.1)])
                _ ≤ 1 := hr1
            have ha_pos : 0 < |a.1 - q'.1| := abs_pos.2 (sub_ne_zero.2 hne1.symm)
            have hb_pos : 0 < |a.2 - q'.2| := abs_pos.2 (sub_ne_zero.2 hne2.symm)
            have hamgm : √(|a.1 - q'.1| * |a.2 - q'.2|) ≤ √((a.1 - q'.1) ^ 2 + (a.2 - q'.2) ^ 2) :=
              Real.sqrt_le_sqrt (by
                nlinarith [sq_nonneg (|a.1 - q'.1| - |a.2 - q'.2|), sq_abs (a.1 - q'.1), sq_abs (a.2 - q'.2)])
            have hle_g1 : (√((a.1 - q'.1) ^ 2 + (a.2 - q'.2) ^ 2))⁻¹ ≤ g1 q' := by
              dsimp only [g1]; simp only [hu1, hv1, ↓reduceIte]
              calc (√((a.1 - q'.1) ^ 2 + (a.2 - q'.2) ^ 2))⁻¹
                  ≤ (√(|a.1 - q'.1| * |a.2 - q'.2|))⁻¹ := inv_anti₀ (Real.sqrt_pos.2 (mul_pos ha_pos hb_pos)) hamgm
                _ = (√|a.1 - q'.1|)⁻¹ * (√|a.2 - q'.2|)⁻¹ := by rw [Real.sqrt_mul ha_pos.le, mul_inv]
                _ = |a.1 - q'.1| ^ (-1 / 2 : ℝ) * |a.2 - q'.2| ^ (-1 / 2 : ℝ) := by
                    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_neg ha_pos.le,
                      ← Real.rpow_neg hb_pos.le]; norm_num
            have hg2_nn : 0 ≤ g2 q' := by dsimp only [g2]; simp [hu_le]
            linarith
          · push Not at hr1
            have hinv1 : (√((a.1 - q'.1) ^ 2 + (a.2 - q'.2) ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1.le
            have hg1_nn : 0 ≤ g1 q' := by dsimp only [g1]; split_ifs <;> positivity
            have hg2_1 : g2 q' = 1 := by dsimp only [g2]; simp [hu_le]
            linarith
        calc ϱ.toFun ((a.1 - q'.1) / d') * ϱ.toFun ((a.2 - q'.2 + Z a - Z q') / d') /
              (2 * π * √((a.1 - q'.1) ^ 2 + (a.2 - q'.2 + Z a - Z q') ^ 2))
            = (2 * π)⁻¹ * (ϱ.toFun ((a.1 - q'.1) / d') * ϱ.toFun ((a.2 - q'.2 + Z a - Z q') / d')) *
                (√((a.1 - q'.1) ^ 2 + (a.2 - q'.2 + Z a - Z q') ^ 2))⁻¹ := by ring
          _ ≤ (2 * π)⁻¹ * (1 * 1) * (2 * (√((a.1 - q'.1) ^ 2 + (a.2 - q'.2) ^ 2))⁻¹) := by
              have : ϱ.toFun ((a.1 - q'.1) / d') * ϱ.toFun ((a.2 - q'.2 + Z a - Z q') / d') ≤ 1 * 1 :=
                mul_le_mul hϱ1 hϱ2 hϱ2_nn zero_le_one
              have : 0 ≤ (√((a.1 - q'.1) ^ 2 + (a.2 - q'.2 + Z a - Z q') ^ 2))⁻¹ := by positivity
              gcongr
          _ = 2 * (2 * π)⁻¹ * (√((a.1 - q'.1) ^ 2 + (a.2 - q'.2) ^ 2))⁻¹ := by ring
          _ ≤ 2 * (2 * π)⁻¹ * (g1 q' + g2 q') := mul_le_mul_of_nonneg_left hinv_le (by positivity)
      · push Not at hu_le
        have h0 : ϱ.toFun ((a.1 - q'.1) / d') = 0 :=
          gevreyBump_zero_of_ge_one ϱ (by rw [abs_div, abs_of_pos hd'_pos, one_le_div hd'_pos]; exact hu_le.le)
        rw [h0, zero_mul, zero_div]
        have hg1_nn : 0 ≤ g1 q' := by dsimp only [g1]; split_ifs <;> positivity
        have hg2_nn : 0 ≤ g2 q' := by dsimp only [g2]; split_ifs <;> positivity
        exact mul_nonneg (by positivity) (add_nonneg hg1_nn hg2_nn)
    calc Gcut ϱ d' (a.1 - q'.1, a.2 - q'.2 + Z a - Z q') * |q q'|
        ≤ (2 * (2 * π)⁻¹ * (g1 q' + g2 q')) * Mq :=
          mul_le_mul hG_le (hMq q' ⟨trivial, hq'⟩) (abs_nonneg _) (by
            have hg1_nn : 0 ≤ g1 q' := by dsimp only [g1]; split_ifs <;> positivity
            have hg2_nn : 0 ≤ g2 q' := by dsimp only [g2]; split_ifs <;> positivity
            exact mul_nonneg (by positivity) (add_nonneg hg1_nn hg2_nn))
      _ = 2 * Mq * (2 * π)⁻¹ * (g1 q' + g2 q') := by ring
  have hT1 := hT_int d₁ hd₁
  have hT2 := hT_int d₂ (hd₁.trans hd12)
  dsimp only [G, T]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    ← integral_prod _ hT1, ← integral_prod _ hT2, ← integral_sub hT1 hT2]
  refine integral_congr_ae ?_
  have haeE : ∀ᵐ q' : ℝ × ℝ ∂(volume.prod (volume.restrict E)), q'.2 ∈ E :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)
  filter_upwards [haeE] with q' hq'
  have hq_abs : |q'.2| ≤ hi := by
    rcases hq' with h1 | h2
    · exact abs_le.2 ⟨h1.1, by linarith [h1.2]⟩
    · exact abs_le.2 ⟨by linarith [h2.1], h2.2⟩
  have hγa : clampY hi hhi_pos a.2 = a.2 := hγ_eq a.2 (by linarith)
  have hZa : Ze (a.1, clampY hi hhi_pos a.2) = Z a := by rw [hγa]; exact hZe_eq a ⟨trivial, haE⟩
  have hZq' : Ze q' = Z q' := hZe_eq q' ⟨trivial, hq'⟩
  have hZ_bd_a : |Z a| ≤ 1 / 4 := by
    rw [← hZe_eq a ⟨trivial, haE⟩]
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hZe_bd 0 (Nat.zero_le _) a
  have hZ_bd_q' : |Z q'| ≤ 1 / 4 := by
    rw [← hZe_eq q' ⟨trivial, hq'⟩]
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hZe_bd 0 (Nat.zero_le _) q'
  have hv_bd : |a.2 - q'.2 + Z a - Z q'| ≤ 2 * hi + 1 / 2 := by
    have h1 := abs_sub (a.2 - q'.2 + Z a) (Z q')
    have h2 := abs_add_le (a.2 - q'.2) (Z a)
    have h3 := abs_sub a.2 q'.2
    linarith
  have hϱ2_1 : ϱ.toFun ((a.2 - q'.2 + Z a - Z q') / d₁) = 1 :=
    ϱ.one _ (by rw [abs_div, abs_of_pos hd₁_pos, div_le_iff₀ hd₁_pos]; linarith)
  have hϱ2_2 : ϱ.toFun ((a.2 - q'.2 + Z a - Z q') / d₂) = 1 :=
    ϱ.one _ (by rw [abs_div, abs_of_pos hd₂_pos, div_le_iff₀ hd₂_pos]; linarith)
  dsimp only [Kker, Gcut]
  rw [hZa, hγa, hZq', hq₀_eq q' ⟨trivial, hq'⟩, hϱ2_1, hϱ2_2, invRad_eq_inv_sqrt]
  ring

/-- Helper lemma: properties of the smooth difference integral `G d₁ d₂` for `d₀ ≤ d₁ ≤ d₂`. -/
private lemma tail_dxT_diff_props (ϱ : GevreyBump) {lo hi N d₁ d₂ Mq C_ker : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (m : ℕ)
    (hd₁ : max (4 * (hi + 1)) 12 ≤ d₁) (hd12 : d₁ ≤ d₂)
    {Z Ze q q₀ : ℝ × ℝ → ℝ}
    (hZe_cd : ContDiff ℝ (m + 2 : ℕ) Ze)
    (hZe_bd : ∀ i ≤ m + 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze p‖ ≤ 1 / 4)
    (hZe_eq : ∀ p ∈ (univ : Set ℝ) ×ˢ (Icc (-hi) (-lo) ∪ Icc lo hi), Ze p = Z p)
    (hZe_per : ∀ p : ℝ × ℝ, Ze (p.1 + 2 * π * N, p.2) = Ze p)
    (hq₀_meas : Measurable q₀)
    (hq₀_per : ∀ p : ℝ × ℝ, q₀ (p.1 + 2 * π * N, p.2) = q₀ p)
    (hq₀_eq : ∀ p ∈ (univ : Set ℝ) ×ˢ (Icc (-hi) (-lo) ∪ Icc lo hi), q₀ p = q p)
    (hq₀_zero : ∀ p : ℝ × ℝ, p.2 ∉ Icc (-hi) (-lo) ∪ Icc lo hi → q₀ p = 0)
    (hMq : ∀ p ∈ (univ : Set ℝ) ×ˢ (Icc (-hi) (-lo) ∪ Icc lo hi), |q p| ≤ Mq)
    (hMq_nn : 0 ≤ Mq)
    (hC_ker_pos : 0 < C_ker)
    (hKer : ∀ {d₁ d₂ : ℝ}, max (4 * (hi + 1)) 12 ≤ d₁ → d₁ ≤ d₂ →
      ∀ {Ze : ℝ × ℝ → ℝ}, ContDiff ℝ (m + 2 : ℕ) Ze →
        (∀ i ≤ m + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze q‖ ≤ 1 / 4) →
      ∀ (q' : ℝ × ℝ), |q'.2| ≤ hi →
        let K : ℝ × ℝ → ℝ := fun x =>
          (2 * π)⁻¹ * (ϱ.toFun ((x.1 - q'.1) / d₁) - ϱ.toFun ((x.1 - q'.1) / d₂)) *
            invRad (x.1 - q'.1, clampY hi (hlo.trans hlt) x.2 - q'.2 + Ze (x.1, clampY hi (hlo.trans hlt) x.2) - Ze q')
        ContDiff ℝ (m + 1 : ℕ) K ∧
        (∀ (a₀ a : ℝ × ℝ), a ∈ Metric.ball a₀ 1 →
          |K a| ≤ if |a₀.1 - q'.1| ≤ d₂ + 2 then (2 * π)⁻¹ * 2 else 0) ∧
        (∀ (a₀ a : ℝ × ℝ), a ∈ Metric.ball a₀ 1 → ∀ k : ℕ, 1 ≤ k → k ≤ m + 1 →
          ‖iteratedFDeriv ℝ k K a‖ ≤
            C_ker * (if |a₀.1 - q'.1| ≤ d₁ / 3 then 0 else (|a₀.1 - q'.1| ^ 2)⁻¹)))
    (hT_diff : ∀ d' : ℝ, max (4 * (hi + 1)) 12 ≤ d' → ∀ a : ℝ × ℝ, a.2 ∈ Icc (-hi) (-lo) ∪ Icc lo hi →
      DifferentiableAt ℝ (fun x =>
        ∫ x', ∫ y' in Icc (-hi) (-lo) ∪ Icc lo hi,
          Gcut ϱ d' (x - x', a.2 - y' + Z (x, a.2) - Z (x', y')) * q (x', y')) a.1) :
    let hhi_pos : 0 < hi := hlo.trans hlt
    let E : Set ℝ := Icc (-hi) (-lo) ∪ Icc lo hi
    let Kker : ℝ × ℝ → ℝ × ℝ → ℝ := fun x q' =>
      (2 * π)⁻¹ * (ϱ.toFun ((x.1 - q'.1) / d₁) - ϱ.toFun ((x.1 - q'.1) / d₂)) *
        invRad (x.1 - q'.1, clampY hi hhi_pos x.2 - q'.2 + Ze (x.1, clampY hi hhi_pos x.2) - Ze q')
    let G : ℝ × ℝ → ℝ := fun x => ∫ q' in (univ : Set ℝ) ×ˢ E, Kker x q' * q₀ q'
    let T : ℝ → ℝ × ℝ → ℝ := fun d' a =>
      ∫ x', ∫ y' in E, Gcut ϱ d' (a.1 - x', a.2 - y' + Z a - Z (x', y')) * q (x', y')
    let D : ℝ → ℝ × ℝ → ℝ := fun d' a => deriv (fun x => T d' (x, a.2)) a.1
    ContDiff ℝ (m + 1 : ℕ) G ∧
    (∀ p : ℝ × ℝ, G (p.1 + 2 * π * N, p.2) = G p) ∧
    (∀ a : ℝ × ℝ, a.2 ∈ E → G a = T d₁ a - T d₂ a) ∧
    (∀ a : ℝ × ℝ, a.2 ∈ E → deriv (fun x => G (x, a.2)) a.1 = D d₁ a - D d₂ a) ∧
    (∀ (a : ℝ × ℝ) (k : ℕ), 1 ≤ k → k ≤ m + 1 →
      ‖iteratedFDeriv ℝ k G a‖ ≤
        C_ker * ∫ q' in (univ : Set ℝ) ×ˢ E,
          (if |a.1 - q'.1| ≤ d₁ / 3 then 0 else (|a.1 - q'.1| ^ 2)⁻¹) * |q₀ q'|) := by
  intro hhi_pos E Kker G T D
  have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  obtain ⟨_, hγ_eq, _, _⟩ := clampY_props hhi_pos
  have hd₁_hi : 4 * (hi + 1) ≤ d₁ := (le_max_left _ _).trans hd₁
  have hd₁_12 : 12 ≤ d₁ := (le_max_right _ _).trans hd₁
  have hd₁_pos : 0 < d₁ := by linarith
  have hd₂_pos : 0 < d₂ := by linarith
  have hlocal : ∀ a₀ : ℝ × ℝ,
      ContDiffOn ℝ (m + 1 : ℕ) G (Metric.ball a₀ 1) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ m + 1 →
        ‖iteratedFDeriv ℝ k G a₀‖ ≤
          C_ker * ∫ q' in (univ : Set ℝ) ×ˢ E,
            (if |a₀.1 - q'.1| ≤ d₁ / 3 then 0 else (|a₀.1 - q'.1| ^ 2)⁻¹) * |q₀ q'| := by
    intro a₀
    let B₀ : ℝ × ℝ → ℝ := fun q' =>
      (if |a₀.1 - q'.1| ≤ d₂ + 2 then (2 * π)⁻¹ * 2 else 0) * Mq
    let B₁ : ℝ × ℝ → ℝ := fun q' =>
      C_ker * (if |a₀.1 - q'.1| ≤ d₁ / 3 then 0 else (|a₀.1 - q'.1| ^ 2)⁻¹) * |q₀ q'|
    have hconstE : IntegrableOn (fun _ : ℝ => (1 : ℝ)) E volume :=
      integrableOn_const (hs := (measure_mono (Set.union_subset
        (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) le_rfl) : E ⊆ Icc (-hi) hi) |>.trans_lt
        measure_Icc_lt_top).ne)
    have hB₀_int : IntegrableOn B₀ ((univ : Set ℝ) ×ˢ E) volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      have h1d : Integrable (fun u : ℝ => if |a₀.1 - u| ≤ d₂ + 2 then (2 * π)⁻¹ * 2 * Mq else 0) volume := by
        have heq : (fun u : ℝ => if |a₀.1 - u| ≤ d₂ + 2 then (2 * π)⁻¹ * 2 * Mq else 0) =
            (Icc (a₀.1 - (d₂ + 2)) (a₀.1 + (d₂ + 2))).indicator (fun _ => (2 * π)⁻¹ * 2 * Mq) := by
          ext u; by_cases h : |a₀.1 - u| ≤ d₂ + 2
          · have hm : u ∈ Icc (a₀.1 - (d₂ + 2)) (a₀.1 + (d₂ + 2)) := by
              have := abs_le.1 h; exact ⟨by linarith, by linarith⟩
            simp only [h, ↓reduceIte, indicator_of_mem hm]
          · have hm : u ∉ Icc (a₀.1 - (d₂ + 2)) (a₀.1 + (d₂ + 2)) := fun hm =>
              h (abs_le.2 ⟨by linarith [hm.2], by linarith [hm.1]⟩)
            simp only [h, ↓reduceIte, indicator_of_notMem hm]
        rw [heq, integrable_indicator_iff measurableSet_Icc]
        exact integrableOn_const (hs := measure_Icc_lt_top.ne)
      refine (h1d.mul_prod hconstE).congr (Eventually.of_forall fun q' => ?_)
      dsimp only [B₀]; split_ifs <;> ring
    have hB₁_int : IntegrableOn B₁ ((univ : Set ℝ) ×ˢ E) volume := by
      have htail := FlatCut.tail_inv_sq_integrable_and_eq (show 0 < d₁ / 3 by positivity)
      have htail_sh : IntegrableOn (fun q' : ℝ × ℝ =>
          if |a₀.1 - q'.1| ≤ d₁ / 3 then (0 : ℝ) else (|a₀.1 - q'.1| ^ 2)⁻¹) ((univ : Set ℝ) ×ˢ E) volume := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
        exact ((htail.1.comp_sub_left a₀.1).mul_prod hconstE).congr
          (Eventually.of_forall fun z => by dsimp only; rw [mul_one])
      have hB₁_meas : AEStronglyMeasurable B₁ (volume.restrict ((univ : Set ℝ) ×ˢ E)) :=
        (htail_sh.const_mul C_ker).aestronglyMeasurable.mul hq₀_meas.abs.aestronglyMeasurable
      refine (htail_sh.const_mul (C_ker * Mq)).mono' hB₁_meas ?_
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hE_meas)] with q' hq'
      have hnn : 0 ≤ B₁ q' := by dsimp only [B₁]; split_ifs <;> positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      dsimp only [B₁]
      have hq_le : |q₀ q'| ≤ Mq := by rw [hq₀_eq q' hq']; exact hMq q' hq'
      split_ifs
      · simp
      · calc C_ker * (|a₀.1 - q'.1| ^ 2)⁻¹ * |q₀ q'|
            ≤ C_ker * (|a₀.1 - q'.1| ^ 2)⁻¹ * Mq := by gcongr
          _ = C_ker * Mq * (|a₀.1 - q'.1| ^ 2)⁻¹ := by ring
    have hF_meas : ∀ j ≤ m + 1, ∀ a ∈ Metric.ball a₀ 1,
        AEStronglyMeasurable (fun q' : ℝ × ℝ => iteratedFDeriv ℝ j (fun x => Kker x q' * q₀ q') a)
          (volume.restrict ((univ : Set ℝ) ×ˢ E)) := by
      intro j hj a _
      let H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun z => Kker z.1 z.2
      have hH_cd : ContDiff ℝ (m + 1 : ℕ) H := by
        rw [contDiff_iff_contDiffAt]
        intro z
        by_cases hlt_h : |z.1.1 - z.2.1| < d₁ / 2
        · have hopen : IsOpen {p : (ℝ × ℝ) × (ℝ × ℝ) | |p.1.1 - p.2.1| < d₁ / 2} :=
            isOpen_lt (continuous_abs.comp ((continuous_fst.comp continuous_fst).sub
              (continuous_fst.comp continuous_snd))) continuous_const
          have hloc : H =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
            filter_upwards [hopen.mem_nhds hlt_h] with p hp
            have h1 : |(p.1.1 - p.2.1) / d₁| ≤ 1 / 2 := by
              rw [abs_div, abs_of_pos hd₁_pos, div_le_iff₀ hd₁_pos]; linarith
            have h2 : |(p.1.1 - p.2.1) / d₂| ≤ 1 / 2 := by
              rw [abs_div, abs_of_pos hd₂_pos, div_le_iff₀ hd₂_pos]; linarith
            dsimp only [H, Kker]; rw [ϱ.one _ h1, ϱ.one _ h2, sub_self, mul_zero, zero_mul]
          exact contDiffAt_const.congr_of_eventuallyEq hloc
        · push Not at hlt_h
          have hne : z.1.1 - z.2.1 ≠ 0 := by intro h0; rw [h0, abs_zero] at hlt_h; linarith
          have hw_j : ContDiffAt ℝ (m + 1 : ℕ) (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
              (2 * π)⁻¹ * (ϱ.toFun ((p.1.1 - p.2.1) / d₁) - ϱ.toFun ((p.1.1 - p.2.1) / d₂))) z := by
            have hdiff : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1 - p.2.1) :=
              (contDiff_fst.comp contDiff_fst).sub (contDiff_fst.comp contDiff_snd)
            exact (contDiff_const.mul ((ϱ.smooth.comp (hdiff.div_const d₁)).sub
              (ϱ.smooth.comp (hdiff.div_const d₂)))).of_le (WithTop.coe_le_coe.2 le_top) |>.contDiffAt
          have hg_j : ContDiffAt ℝ (m + 1 : ℕ) (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
              (p.1.1 - p.2.1, clampY hi hhi_pos p.1.2 - p.2.2 + Ze (p.1.1, clampY hi hhi_pos p.1.2) - Ze p.2)) z := by
            have hγ_c := (clampY_props hhi_pos).1
            have h1 : ContDiff ℝ (m + 1 : ℕ) (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1 - p.2.1) :=
              ((contDiff_fst.comp contDiff_fst).sub (contDiff_fst.comp contDiff_snd)).of_le
                (WithTop.coe_le_coe.2 le_top)
            have h2 : ContDiff ℝ (m + 1 : ℕ) (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
                clampY hi hhi_pos p.1.2 - p.2.2 + Ze (p.1.1, clampY hi hhi_pos p.1.2) - Ze p.2) :=
              ((((hγ_c.comp (contDiff_snd.comp contDiff_fst)).of_le (WithTop.coe_le_coe.2 le_top)).sub
                ((contDiff_snd.comp contDiff_snd).of_le (WithTop.coe_le_coe.2 le_top))).add
                ((hZe_cd.of_le (Nat.cast_le.2 (by omega))).comp
                  (((contDiff_fst.comp contDiff_fst).prodMk (hγ_c.comp (contDiff_snd.comp contDiff_fst))).of_le
                    (WithTop.coe_le_coe.2 le_top)))).sub
                ((hZe_cd.of_le (Nat.cast_le.2 (by omega))).comp
                  (contDiff_snd.of_le (WithTop.coe_le_coe.2 le_top)))
            exact (h1.prodMk h2).contDiffAt
          have hinv_at : ContDiffAt ℝ (m + 1 : ℕ) invRad
              (z.1.1 - z.2.1, clampY hi hhi_pos z.1.2 - z.2.2 + Ze (z.1.1, clampY hi hhi_pos z.1.2) - Ze z.2) :=
            (contDiffOn_invRad.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
              ((isOpen_ne.preimage continuous_fst).mem_nhds hne)
          have hcomp : ContDiffAt ℝ (m + 1 : ℕ) (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
              invRad (p.1.1 - p.2.1, clampY hi hhi_pos p.1.2 - p.2.2 + Ze (p.1.1, clampY hi hhi_pos p.1.2) - Ze p.2)) z :=
            ContDiffAt.comp (g := invRad) z hinv_at hg_j
          exact hw_j.mul hcomp
      let inlL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) := ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)
      have hslice : ∀ q' : ℝ × ℝ,
          iteratedFDeriv ℝ j (fun x => Kker x q') a =
            (iteratedFDeriv ℝ j H (a, q')).compContinuousLinearMap (fun _ => inlL) := fun q' => by
        have heq : (fun x : ℝ × ℝ => Kker x q') = (fun p => H (p + ((0 : ℝ × ℝ), q'))) ∘ ⇑inlL := by
          ext x; simp [H, inlL]
        rw [heq]
        have hcomp := inlL.iteratedFDeriv_comp_right
          (f := fun p => H (p + ((0 : ℝ × ℝ), q')))
          ((hH_cd.comp (contDiff_id.add (contDiff_const (c := ((0 : ℝ × ℝ), q'))))).of_le
            (Nat.cast_le.2 hj)) a (i := j) le_rfl
        rw [hcomp, iteratedFDeriv_comp_add_right (𝕜 := ℝ) j (f := H) ((0 : ℝ × ℝ), q') (inlL a)]
        have hpair : inlL a + ((0 : ℝ × ℝ), q') = (a, q') := by ext <;> simp [inlL]
        rw [hpair]
      have hcont_K : Continuous (fun q' : ℝ × ℝ => iteratedFDeriv ℝ j (fun x => Kker x q') a) := by
        simp_rw [hslice]
        exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j => inlL)).continuous.comp
          ((hH_cd.continuous_iteratedFDeriv (m := j) (Nat.cast_le.2 hj)).comp
            (continuous_const.prodMk continuous_id))
      have hsmul_eq : (fun q' : ℝ × ℝ => iteratedFDeriv ℝ j (fun x => Kker x q' * q₀ q') a) =
          fun q' => q₀ q' • iteratedFDeriv ℝ j (fun x => Kker x q') a := by
        funext q'
        have hrew : (fun x : ℝ × ℝ => Kker x q' * q₀ q') = q₀ q' • fun x => Kker x q' := by
          ext x; simp [mul_comm]
        rw [hrew]
        exact iteratedFDeriv_const_smul_apply (a := q₀ q')
          (((hH_cd.comp (contDiff_id.prodMk contDiff_const)).of_le (Nat.cast_le.2 hj)).contDiffAt)
      rw [hsmul_eq]
      exact hq₀_meas.aestronglyMeasurable.smul hcont_K.aestronglyMeasurable
    have hF_cd : ∀ q' : ℝ × ℝ,
        ContDiffOn ℝ (m + 1 : ℕ) (fun x => Kker x q' * q₀ q') (Metric.ball a₀ 1) := by
      intro q'
      by_cases hqE : q'.2 ∈ E
      · have hq_abs : |q'.2| ≤ hi := by
          rcases hqE with h1 | h2
          · exact abs_le.2 ⟨h1.1, by linarith [h1.2]⟩
          · exact abs_le.2 ⟨by linarith [h2.1], h2.2⟩
        exact ((hKer hd₁ hd12 hZe_cd hZe_bd q' hq_abs).1.mul contDiff_const).contDiffOn
      · have hq0 : q₀ q' = 0 := hq₀_zero q' hqE
        simp [hq0]; exact contDiffOn_const
    have hres := contDiffOn_ball_integral_of_dominated
      (μ := volume.restrict ((univ : Set ℝ) ×ˢ E))
      hB₀_int hB₁_int zero_lt_one (m + 1)
      (fun x q' => Kker x q' * q₀ q') hF_cd hF_meas
      (by
        filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hE_meas)] with q' hq' a ha
        have hq_abs : |q'.2| ≤ hi := by
          rcases hq'.2 with h1 | h2
          · exact abs_le.2 ⟨h1.1, by linarith [h1.2]⟩
          · exact abs_le.2 ⟨by linarith [h2.1], h2.2⟩
        rw [Real.norm_eq_abs, abs_mul]
        have h1 := (hKer hd₁ hd12 hZe_cd hZe_bd q' hq_abs).2.1 a₀ a ha
        have h2 : |q₀ q'| ≤ Mq := by rw [hq₀_eq q' hq']; exact hMq q' hq'
        exact mul_le_mul h1 h2 (abs_nonneg _) (by split_ifs <;> positivity))
      (fun k hk1 hkm => by
        filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hE_meas)] with q' hq' a ha
        have hq_abs : |q'.2| ≤ hi := by
          rcases hq'.2 with h1 | h2
          · exact abs_le.2 ⟨h1.1, by linarith [h1.2]⟩
          · exact abs_le.2 ⟨by linarith [h2.1], h2.2⟩
        have hK_cd := (hKer hd₁ hd12 hZe_cd hZe_bd q' hq_abs).1
        have hK_bd := (hKer hd₁ hd12 hZe_cd hZe_bd q' hq_abs).2.2 a₀ a ha k hk1 hkm
        have hrew : (fun x => Kker x q' * q₀ q') = q₀ q' • fun x => Kker x q' := by
          ext x; simp [mul_comm]
        rw [hrew, iteratedFDeriv_const_smul_apply (a := q₀ q')
          (hK_cd.of_le (Nat.cast_le.2 hkm)).contDiffAt, norm_smul, Real.norm_eq_abs]
        calc |q₀ q'| * ‖iteratedFDeriv ℝ k (fun x => Kker x q') a‖
            ≤ |q₀ q'| * (C_ker * (if |a₀.1 - q'.1| ≤ d₁ / 3 then 0 else (|a₀.1 - q'.1| ^ 2)⁻¹)) :=
              mul_le_mul_of_nonneg_left hK_bd (abs_nonneg _)
          _ = B₁ q' := by dsimp only [B₁]; ring)
    refine ⟨hres.1, fun k hk1 hkm => ?_⟩
    have hbd_a0 := hres.2.2 k hk1 hkm a₀ (Metric.mem_ball_self zero_lt_one)
    refine hbd_a0.trans_eq ?_
    dsimp only [B₁]; rw [← integral_const_mul]; congr 1; ext q'; ring
  have hG_cd : ContDiff ℝ (m + 1 : ℕ) G := by
    rw [contDiff_iff_contDiffAt]
    intro a₀
    exact (hlocal a₀).1.contDiffAt (Metric.ball_mem_nhds a₀ zero_lt_one)
  have hG_per : ∀ p : ℝ × ℝ, G (p.1 + 2 * π * N, p.2) = G p := by
    intro p
    dsimp only [G]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hint_d : ∀ (a : ℝ × ℝ), Integrable (fun q' : ℝ × ℝ => Kker a q' * q₀ q')
        (volume.prod (volume.restrict E)) := by
      intro a
      have hconstE : IntegrableOn (fun _ : ℝ => (1 : ℝ)) E volume :=
        integrableOn_const (hs := (measure_mono (Set.union_subset
          (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) le_rfl) : E ⊆ Icc (-hi) hi) |>.trans_lt
          measure_Icc_lt_top).ne)
      have h1d : Integrable (fun u : ℝ => if |a.1 - u| ≤ d₂ + 2 then (2 * π)⁻¹ * 2 * Mq else 0) volume := by
        have heq : (fun u : ℝ => if |a.1 - u| ≤ d₂ + 2 then (2 * π)⁻¹ * 2 * Mq else 0) =
            (Icc (a.1 - (d₂ + 2)) (a.1 + (d₂ + 2))).indicator (fun _ => (2 * π)⁻¹ * 2 * Mq) := by
          ext u; by_cases h : |a.1 - u| ≤ d₂ + 2
          · have hm : u ∈ Icc (a.1 - (d₂ + 2)) (a.1 + (d₂ + 2)) := by
              have := abs_le.1 h; exact ⟨by linarith, by linarith⟩
            simp only [h, ↓reduceIte, indicator_of_mem hm]
          · have hm : u ∉ Icc (a.1 - (d₂ + 2)) (a.1 + (d₂ + 2)) := fun hm =>
              h (abs_le.2 ⟨by linarith [hm.2], by linarith [hm.1]⟩)
            simp only [h, ↓reduceIte, indicator_of_notMem hm]
        rw [heq, integrable_indicator_iff measurableSet_Icc]
        exact integrableOn_const (hs := measure_Icc_lt_top.ne)
      have hmeas_K : Measurable (fun q' : ℝ × ℝ => Kker a q') := by
        have h1 : Measurable (fun q' : ℝ × ℝ =>
            (2 * π)⁻¹ * (ϱ.toFun ((a.1 - q'.1) / d₁) - ϱ.toFun ((a.1 - q'.1) / d₂))) :=
          (continuous_const.mul ((ϱ.smooth.continuous.comp ((continuous_const.sub continuous_fst).div_const d₁)).sub
            (ϱ.smooth.continuous.comp ((continuous_const.sub continuous_fst).div_const d₂)))).measurable
        have h2 : Measurable (fun q' : ℝ × ℝ =>
            invRad (a.1 - q'.1, clampY hi hhi_pos a.2 - q'.2 + Ze (a.1, clampY hi hhi_pos a.2) - Ze q')) := by
          have hrp : Measurable (fun t : ℝ => t ^ (-1 / 2 : ℝ)) := measurable_id.pow_const (-1 / 2 : ℝ)
          have harg : Continuous (fun q' : ℝ × ℝ =>
              (a.1 - q'.1) ^ 2 + (clampY hi hhi_pos a.2 - q'.2 + Ze (a.1, clampY hi hhi_pos a.2) - Ze q') ^ 2) :=
            ((continuous_const.sub continuous_fst).pow 2).add
              ((((continuous_const.sub continuous_snd).add continuous_const).sub hZe_cd.continuous).pow 2)
          exact hrp.comp harg.measurable
        exact h1.mul h2
      refine (h1d.mul_prod hconstE).mono' (hmeas_K.mul hq₀_meas).aestronglyMeasurable ?_
      have haeE : ∀ᵐ q' : ℝ × ℝ ∂(volume.prod (volume.restrict E)), q'.2 ∈ E :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)
      filter_upwards [haeE] with q' hq'
      have hq_abs : |q'.2| ≤ hi := by
        rcases hq' with h1 | h2
        · exact abs_le.2 ⟨h1.1, by linarith [h1.2]⟩
        · exact abs_le.2 ⟨by linarith [h2.1], h2.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := (hKer hd₁ hd12 hZe_cd hZe_bd q' hq_abs).2.1 a a (Metric.mem_ball_self zero_lt_one)
      have h2 : |q₀ q'| ≤ Mq := by rw [hq₀_eq q' ⟨trivial, hq'⟩]; exact hMq q' ⟨trivial, hq'⟩
      have hmul := mul_le_mul h1 h2 (abs_nonneg _) (by split_ifs <;> positivity)
      refine hmul.trans_eq ?_
      split_ifs <;> ring
    rw [integral_prod _ (hint_d _), integral_prod _ (hint_d _),
      ← integral_add_right_eq_self (fun x' => ∫ y' in E, Kker (p.1 + 2 * π * N, p.2) (x', y') * q₀ (x', y'))
        (2 * π * N)]
    congr 1; ext x'; congr 1; ext y'
    dsimp only [Kker]
    rw [show p.1 + 2 * π * N - (x' + 2 * π * N) = p.1 - x' by ring,
      hZe_per (p.1, clampY hi hhi_pos p.2), hZe_per (x', y'), hq₀_per (x', y')]
  have hG_eq_T : ∀ a : ℝ × ℝ, a.2 ∈ E → G a = T d₁ a - T d₂ a :=
    tail_dxT_diff_eq_T ϱ hlo hlt m hd₁ hd12 hZe_cd hZe_bd hZe_eq hq₀_meas hq₀_eq hMq hMq_nn
  have hG_deriv : ∀ a : ℝ × ℝ, a.2 ∈ E → deriv (fun x => G (x, a.2)) a.1 = D d₁ a - D d₂ a := by
    intro a haE
    have heq_x : (fun x : ℝ => G (x, a.2)) = fun x => T d₁ (x, a.2) - T d₂ (x, a.2) :=
      funext fun x => hG_eq_T (x, a.2) haE
    rw [heq_x]
    exact deriv_sub (hT_diff d₁ hd₁ a haE) (hT_diff d₂ (hd₁.trans hd12) a haE)
  exact ⟨hG_cd, hG_per, hG_eq_T, hG_deriv, fun a k hk1 hkm => (hlocal a).2 k hk1 hkm⟩

/-- Master theorem for `kernel_cut_vs_full` Part 3:
given `ϱ`, `lo < hi`, `m`, `N > 0`, `d₀ = max (4 * (hi + 1)) 12`, `Z` (`C^{m+2}`, `PerX N`, small `≤ ε`),
and `q` (`PerX N`, `C¹` on `ℝ × E`, `∫ q² ∂μ ≤ A²`), the cut-off differentiated potentials
`dxT_d a := deriv (fun x => ∫ x', ∫ y' in E, Gcut ϱ d (x - x', a.2 - y' + Z (x, a.2) - Z (x', y')) * q (x', y')) a.1`
converge uniformly on `ℝ × E` as `d → ∞` to `dxT_∞ a := limUnder atTop (fun d => dxT_d a)`,
`dxT_d - dxT_∞` is integrable on `μ`, and for all `i + j ≤ m` and all smooth `2πN`-periodic test
functions `ψ` with `∫ ψ² ∂μ ≤ 1`,
`|∫ q', (dxT_d q' - dxT_∞ q') * dxyAux i j ψ q' ∂μ| ≤ C * |A| / d`! -/
theorem tail_dxT_weak_bound (ϱ : GevreyBump) {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (m : ℕ) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      ∀ {N d : ℝ}, 0 < N → max (4 * (hi + 1)) 12 ≤ d →
      ∀ {Z q : ℝ × ℝ → ℝ} {δ A : ℝ},
        (∀ p : ℝ × ℝ, Z (p.1 + 2 * π * N, p.2) = Z p) →
        δ ≤ ε →
        ContDiffOn ℝ (m + 2 : ℕ) Z ((univ : Set ℝ) ×ˢ (Icc (-hi) (-lo) ∪ Icc lo hi)) →
        (∀ i ≤ m + 2, ∀ p ∈ (univ : Set ℝ) ×ˢ (Icc (-hi) (-lo) ∪ Icc lo hi),
          ‖iteratedFDerivWithin ℝ i Z ((univ : Set ℝ) ×ˢ (Icc (-hi) (-lo) ∪ Icc lo hi)) p‖ ≤ δ) →
        (∀ p : ℝ × ℝ, q (p.1 + 2 * π * N, p.2) = q p) →
        ContDiffOn ℝ (1 : ℕ) q ((univ : Set ℝ) ×ˢ (Icc (-hi) (-lo) ∪ Icc lo hi)) →
        ∫ p, q p ^ 2 ∂((volume.restrict (Ioc 0 (2 * π * N))).prod
          (volume.restrict (Icc (-hi) (-lo) ∪ Icc lo hi))) ≤ A ^ 2 →
        let E : Set ℝ := Icc (-hi) (-lo) ∪ Icc lo hi
        let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict E)
        let T : ℝ → ℝ × ℝ → ℝ := fun d' a =>
          ∫ x', ∫ y' in E, Gcut ϱ d' (a.1 - x', a.2 - y' + Z a - Z (x', y')) * q (x', y')
        let D : ℝ → ℝ × ℝ → ℝ := fun d' a => deriv (fun x => T d' (x, a.2)) a.1
        let D_inf : ℝ × ℝ → ℝ := fun a => limUnder atTop (fun d' => D d' a)
        Integrable (fun p => D d p - D_inf p) μ ∧
        ∀ (i j : ℕ), i + j ≤ m →
          ∀ (ψ : ℝ × ℝ → ℝ),
            ContDiff ℝ ∞ ψ → (∀ p, ψ (p.1 + 2 * π * N, p.2) = ψ p) →
            (∃ δψ > 0, ∀ p : ℝ × ℝ, (|p.2| ≤ lo + δψ ∨ hi - δψ ≤ |p.2|) → ψ p = 0) →
            ∫ p, ψ p ^ 2 ∂μ ≤ 1 →
            |∫ p, (D d p - D_inf p) * dxyAux i j ψ p ∂μ| ≤ C * |A| / d := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  obtain ⟨C_ext, hC_ext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt (m + 2)
  obtain ⟨C_ext1, hC_ext1_pos, hExt1⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt 1
  obtain ⟨C_ker, hC_ker_pos, hKer⟩ := tailKernel_contDiff_and_bound ϱ hhi_pos m
  obtain ⟨_, hγ_eq, hγ_bd, _⟩ := clampY_props hhi_pos
  let ε : ℝ := (4 * C_ext)⁻¹
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  let C : ℝ := C_ker * (24 * hi)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, ε, hC_pos, hε_pos, ?_⟩
  intro N d hN hd Z q δ A hZ_per hδ_le hZ_cd hZ_bd hq_per hq_cd1 hq_L2 E μ T D D_inf
  have hP_pos : 0 < 2 * π * N := by positivity
  have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  have hq_cont : ContinuousOn q ((univ : Set ℝ) ×ˢ E) := hq_cd1.continuousOn
  have hδ_nn : 0 ≤ δ := by
    have hmem : (0, hi) ∈ (univ : Set ℝ) ×ˢ E := ⟨trivial, Or.inr ⟨hlt.le, le_rfl⟩⟩
    exact (norm_nonneg _).trans (hZ_bd 0 (Nat.zero_le _) _ hmem)
  -- Extend `Z` globally to `Ze` via `StripExt.stripExtOp`!
  let Ze : ℝ × ℝ → ℝ := StripExt.stripExtOp lo hi hlo hlt (m + 2) Z
  have hZe_res := hExt Z δ hδ_nn hZ_cd hZ_bd
  have hZe_cd : ContDiff ℝ (m + 2 : ℕ) Ze := hZe_res.1
  have hZe_bd : ∀ i ≤ m + 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze p‖ ≤ 1 / 4 := fun i hi p => by
    calc ‖iteratedFDeriv ℝ i Ze p‖ ≤ C_ext * δ := hZe_res.2 i hi p
      _ ≤ C_ext * ε := mul_le_mul_of_nonneg_left hδ_le hC_ext_pos.le
      _ = 1 / 4 := by dsimp only [ε]; field_simp [hC_ext_pos.ne']
  have hZe_eq : ∀ p ∈ (univ : Set ℝ) ×ˢ E, Ze p = Z p := fun p hp =>
    StripExt.stripExtOp_eq_of_mem hlo hlt (m + 2) Z hp.2
  have hZe_per : ∀ p : ℝ × ℝ, Ze (p.1 + 2 * π * N, p.2) = Ze p := fun p =>
    StripExt.stripExtOp_perX hlo hlt (m + 2) (2 * π * N) hZ_per p
  -- Bound `q` AND its `C¹` norm on `ℝ × E` by compactness of `[0, 2πN] × E` + `PerX N q`!
  have hq_c1_bdd : ∃ Mq1 : ℝ, 0 ≤ Mq1 ∧
      ∀ i ≤ 1, ∀ p ∈ (univ : Set ℝ) ×ˢ E,
        ‖iteratedFDerivWithin ℝ i q ((univ : Set ℝ) ×ˢ E) p‖ ≤ Mq1 := by
    have hK_comp : IsCompact (Icc 0 (2 * π * N) ×ˢ E) :=
      isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc)
    have hE_ud : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ E) :=
      uniqueDiffOn_univ.prod (fun y hy => hy.elim
        (fun h => (uniqueDiffOn_Icc (show -hi < -lo by linarith) y h).mono subset_union_left)
        (fun h => (uniqueDiffOn_Icc hlt y h).mono subset_union_right))
    obtain ⟨M0, hM0⟩ := hK_comp.exists_bound_of_continuousOn
      ((hq_cd1.continuousOn_iteratedFDerivWithin (m := 0) (by simp) hE_ud).norm.mono
        (Set.prod_mono (subset_univ _) Subset.rfl))
    obtain ⟨M1, hM1⟩ := hK_comp.exists_bound_of_continuousOn
      ((hq_cd1.continuousOn_iteratedFDerivWithin (m := 1) le_rfl hE_ud).norm.mono
        (Set.prod_mono (subset_univ _) Subset.rfl))
    refine ⟨max 0 (max M0 M1), le_max_left _ _, fun i hi p hp => ?_⟩
    -- Shift `p.1` by integer multiple of `2πN` into `[0, 2πN]`!
    let k : ℤ := ⌊p.1 / (2 * π * N)⌋
    let r : ℝ := p.1 - k * (2 * π * N)
    have hr0 : 0 ≤ r := by
      have := Int.floor_le (p.1 / (2 * π * N))
      have := (le_div_iff₀ hP_pos).1 this; dsimp only [r]; linarith
    have hrP : r ≤ 2 * π * N := by
      have := Int.lt_floor_add_one (p.1 / (2 * π * N))
      have := (div_lt_iff₀ hP_pos).1 this; dsimp only [r]; linarith
    have hper_shift : ∀ w : ℝ × ℝ, q (w + (k * (2 * π * N), (0 : ℝ))) = q w := fun w => by
      have hp_per : Function.Periodic (fun x => q (x, w.2)) (2 * π * N) := fun x => hq_per (x, w.2)
      have := hp_per.int_mul k w.1
      simpa [Prod.add_def, zsmul_eq_mul, add_comm] using this
    have hvadd_eq : ((k * (2 * π * N), (0 : ℝ)) +ᵥ ((univ : Set ℝ) ×ˢ E)) = (univ : Set ℝ) ×ˢ E := by
      ext w
      constructor
      · rintro ⟨v, ⟨_, hvE⟩, rfl⟩; exact ⟨trivial, by simpa using hvE⟩
      · rintro ⟨_, hwE⟩; exact ⟨(w.1 - k * (2 * π * N), w.2), ⟨trivial, hwE⟩, by ext <;> simp⟩
    have hder_shift : iteratedFDerivWithin ℝ i q ((univ : Set ℝ) ×ˢ E) p =
        iteratedFDerivWithin ℝ i q ((univ : Set ℝ) ×ˢ E) (r, p.2) := by
      have hcomp := iteratedFDerivWithin_comp_add_right (𝕜 := ℝ) (n := i) (f := q)
        (s := (univ : Set ℝ) ×ˢ E) (a := (k * (2 * π * N), (0 : ℝ))) (x := (r, p.2))
      rw [hvadd_eq] at hcomp
      have hfn : (fun w : ℝ × ℝ => q (w + (k * (2 * π * N), (0 : ℝ)))) = q := funext hper_shift
      rw [hfn] at hcomp
      have hpt : (r, p.2) + (k * (2 * π * N), (0 : ℝ)) = p := by ext <;> simp [r]
      rw [hpt] at hcomp
      exact hcomp.symm
    rw [hder_shift]
    have hrp_K : (r, p.2) ∈ Icc 0 (2 * π * N) ×ˢ E := ⟨⟨hr0, hrP⟩, hp.2⟩
    interval_cases i
    · have h1 := hM0 (r, p.2) hrp_K
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have h1 := hM1 (r, p.2) hrp_K
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨Mq1, hMq1_nn, hMq1⟩ := hq_c1_bdd
  -- Extend `q` globally to `C¹` `qe` via `StripExt.stripExtOp`!
  let qe : ℝ × ℝ → ℝ := StripExt.stripExtOp lo hi hlo hlt 1 q
  have hqe_res := hExt1 q Mq1 hMq1_nn hq_cd1 hMq1
  have hqe_eq : ∀ p ∈ (univ : Set ℝ) ×ˢ E, qe p = q p := fun p hp =>
    StripExt.stripExtOp_eq_of_mem hlo hlt 1 q hp.2
  have hMq : ∀ p ∈ (univ : Set ℝ) ×ˢ E, |q p| ≤ Mq1 := fun p hp => by
    simpa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] using hMq1 0 (Nat.zero_le 1) p hp
  let Mq : ℝ := Mq1
  have hMq_nn : 0 ≤ Mq := hMq1_nn
  let q₀ : ℝ × ℝ → ℝ := ((univ : Set ℝ) ×ˢ E).indicator q
  have hq₀_meas : Measurable q₀ := by
    have heq : q₀ = ((univ : Set ℝ) ×ˢ E).indicator qe := by
      ext p; dsimp only [q₀]; by_cases hp : p ∈ (univ : Set ℝ) ×ˢ E
      · rw [indicator_of_mem hp, indicator_of_mem hp, hqe_eq p hp]
      · rw [indicator_of_notMem hp, indicator_of_notMem hp]
    rw [heq]
    exact hqe_res.1.continuous.measurable.indicator (MeasurableSet.univ.prod hE_meas)
  have hq₀_per : ∀ p : ℝ × ℝ, q₀ (p.1 + 2 * π * N, p.2) = q₀ p := fun p => by
    dsimp only [q₀]
    by_cases hp : p.2 ∈ E
    · rw [indicator_of_mem (show (p.1 + 2 * π * N, p.2) ∈ (univ : Set ℝ) ×ˢ E from ⟨trivial, hp⟩),
        indicator_of_mem (show p ∈ (univ : Set ℝ) ×ˢ E from ⟨trivial, hp⟩), hq_per p]
    · rw [indicator_of_notMem (show (p.1 + 2 * π * N, p.2) ∉ (univ : Set ℝ) ×ˢ E from fun h => hp h.2),
        indicator_of_notMem (show p ∉ (univ : Set ℝ) ×ˢ E from fun h => hp h.2)]
  have hq₀_eq : ∀ p ∈ (univ : Set ℝ) ×ˢ E, q₀ p = q p := fun p hp => indicator_of_mem hp q
  have hq₀_L2 : ∫ p, q₀ p ^ 2 ∂μ ≤ |A| ^ 2 := by
    rw [sq_abs]
    have hae : ∀ᵐ p : ℝ × ℝ ∂μ, q₀ p ^ 2 = q p ^ 2 := by
      have haeE : ∀ᵐ p : ℝ × ℝ ∂μ, p.2 ∈ E :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)
      filter_upwards [haeE] with p hp using by rw [hq₀_eq p ⟨trivial, hp⟩]
    rw [integral_congr_ae hae]; exact hq_L2
  -- Horizontal differentiability of `T d' (x, y)` for all `d' ≥ d₀` and `y ∈ E`!
  let d₀ : ℝ := max (4 * (hi + 1)) 12
  have hT_diff : ∀ d' : ℝ, d₀ ≤ d' → ∀ a : ℝ × ℝ, a.2 ∈ E →
      DifferentiableAt ℝ (fun x => T d' (x, a.2)) a.1 := by
    intro d' hd' a haE
    have ha_abs : |a.2| ≤ hi := by
      rcases haE with h1 | h2
      · exact abs_le.2 ⟨h1.1, by linarith [h1.2]⟩
      · exact abs_le.2 ⟨by linarith [h2.1], h2.2⟩
    have hd'_hi : 4 * (hi + 1) ≤ d' := (le_max_left _ _).trans hd'
    have hZe_cd2 : ContDiff ℝ (2 : ℕ) Ze := hZe_cd.of_le (by exact_mod_cast Nat.le_add_left 2 m)
    have hZe_bd2 : ∀ i ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze p‖ ≤ 1 / 4 :=
      fun i hi p => hZe_bd i (hi.trans (Nat.le_add_left 2 m)) p
    have hdiff_til := Tcut_differentiableAt_x ϱ hlo hlt hd'_hi hZe_cd2 hZe_bd2 hqe_res.1
      (mul_nonneg hC_ext1_pos.le hMq1_nn) hqe_res.2 ha_abs
    refine hdiff_til.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    dsimp only [T]
    congr 1; ext x'
    refine setIntegral_congr_ae hE_meas (Eventually.of_forall fun y' hy' => ?_)
    change Gcut ϱ d' (x - x', a.2 - y' + Z (x, a.2) - Z (x', y')) * q (x', y') =
      Gcut ϱ d' (x - x', a.2 - y' + Ze (x, a.2) - Ze (x', y')) * qe (x', y')
    rw [hZe_eq (x, a.2) ⟨trivial, haE⟩, hZe_eq (x', y') ⟨trivial, hy'⟩, hqe_eq (x', y') ⟨trivial, hy'⟩]
  -- Step 2: For any `d₀ ≤ d₁ ≤ d₂`, build the global `C^{m+1}` difference `G d₁ d₂` matching `T d₁ - T d₂` on `ℝ × E`!
  let Kker : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ → ℝ := fun d₁ d₂ x q' =>
    (2 * π)⁻¹ * (ϱ.toFun ((x.1 - q'.1) / d₁) - ϱ.toFun ((x.1 - q'.1) / d₂)) *
      invRad (x.1 - q'.1, clampY hi hhi_pos x.2 - q'.2 + Ze (x.1, clampY hi hhi_pos x.2) - Ze q')
  let G : ℝ → ℝ → ℝ × ℝ → ℝ := fun d₁ d₂ x =>
    ∫ q' in (univ : Set ℝ) ×ˢ E, Kker d₁ d₂ x q' * q₀ q'
  have hG_props : ∀ d₁ d₂ : ℝ, d₀ ≤ d₁ → d₁ ≤ d₂ →
      ContDiff ℝ (m + 1 : ℕ) (G d₁ d₂) ∧
      (∀ p : ℝ × ℝ, G d₁ d₂ (p.1 + 2 * π * N, p.2) = G d₁ d₂ p) ∧
      (∀ a : ℝ × ℝ, a.2 ∈ E → G d₁ d₂ a = T d₁ a - T d₂ a) ∧
      (∀ a : ℝ × ℝ, a.2 ∈ E → deriv (fun x => G d₁ d₂ (x, a.2)) a.1 = D d₁ a - D d₂ a) ∧
      (∀ (a : ℝ × ℝ) (k : ℕ), 1 ≤ k → k ≤ m + 1 →
        ‖iteratedFDeriv ℝ k (G d₁ d₂) a‖ ≤
          C_ker * ∫ q' in (univ : Set ℝ) ×ˢ E,
            (if |a.1 - q'.1| ≤ d₁ / 3 then 0 else (|a.1 - q'.1| ^ 2)⁻¹) * |q₀ q'|) :=
    fun d₁ d₂ hd₁ hd12 =>
      tail_dxT_diff_props ϱ hlo hlt m hd₁ hd12 hZe_cd hZe_bd hZe_eq hZe_per
        hq₀_meas hq₀_per hq₀_eq (fun p hp => indicator_of_notMem (s := (univ : Set ℝ) ×ˢ E) (fun h => hp h.2) q)
        hMq hMq_nn hC_ker_pos hKer hT_diff
  -- Step 3: Uniform Cauchy bound `|D d₁ a - D d₂ a| ≤ C_ker * Mq * (12 * hi) / d₁` on `a.2 ∈ E`,
  -- giving uniform convergence `D d' a → D_inf a` on `a.2 ∈ E`!
  have hD_cauchy : ∀ d₁ d₂ : ℝ, d₀ ≤ d₁ → d₁ ≤ d₂ → ∀ a : ℝ × ℝ, a.2 ∈ E →
      |D d₁ a - D d₂ a| ≤ C_ker * Mq * (12 * hi) / d₁ := by
    intro d₁ d₂ hd₁ hd12 a haE
    have hd₁_pos : 0 < d₁ := by have : 12 ≤ d₁ := (le_max_right _ _).trans hd₁; linarith
    obtain ⟨hG_cd, _, _, hG_der, hG_bd⟩ := hG_props d₁ d₂ hd₁ hd12
    rw [← hG_der a haE]
    have hdx_eq : deriv (fun x => G d₁ d₂ (x, a.2)) a.1 = fderiv ℝ (G d₁ d₂) a (1, 0) := by
      simpa [Function.comp_def] using ((hG_cd.differentiable (by simp) a).hasFDerivAt.comp_hasDerivAt a.1
        ((hasDerivAt_id a.1).prodMk (hasDerivAt_const a.1 a.2))).deriv
    have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    have hnorm_le : |deriv (fun x => G d₁ d₂ (x, a.2)) a.1| ≤ ‖iteratedFDeriv ℝ 1 (G d₁ d₂) a‖ := by
      rw [hdx_eq, norm_iteratedFDeriv_one]
      calc |fderiv ℝ (G d₁ d₂) a (1, 0)| = ‖fderiv ℝ (G d₁ d₂) a (1, 0)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (G d₁ d₂) a‖ * ‖((1 : ℝ), (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (G d₁ d₂) a‖ := by rw [h10, mul_one]
    have h1 := hnorm_le.trans (hG_bd a 1 le_rfl (Nat.succ_le_succ (Nat.zero_le m)))
    -- Bound `∫ q' in univ ×ˢ E, tail * |q₀ q'| ≤ Mq * (12 * hi / d₁)`!
    have htail := FlatCut.tail_inv_sq_integrable_and_eq (show 0 < d₁ / 3 by positivity)
    have hconstE : IntegrableOn (fun _ : ℝ => (1 : ℝ)) E volume :=
      integrableOn_const (hs := (measure_mono (Set.union_subset
        (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) le_rfl) : E ⊆ Icc (-hi) hi) |>.trans_lt
        measure_Icc_lt_top).ne)
    have htail_sh : IntegrableOn (fun q' : ℝ × ℝ =>
        if |a.1 - q'.1| ≤ d₁ / 3 then (0 : ℝ) else (|a.1 - q'.1| ^ 2)⁻¹) ((univ : Set ℝ) ×ˢ E) volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      exact ((htail.1.comp_sub_left a.1).mul_prod hconstE).congr
        (Eventually.of_forall fun z => by dsimp only; rw [mul_one])
    have htail_eq : ∫ q' in (univ : Set ℝ) ×ˢ E,
        (if |a.1 - q'.1| ≤ d₁ / 3 then (0 : ℝ) else (|a.1 - q'.1| ^ 2)⁻¹) ≤ 12 * hi / d₁ := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      have hrew : (fun q' : ℝ × ℝ => if |a.1 - q'.1| ≤ d₁ / 3 then (0 : ℝ) else (|a.1 - q'.1| ^ 2)⁻¹) =
          fun q' => (if |a.1 - q'.1| ≤ d₁ / 3 then (0 : ℝ) else (|a.1 - q'.1| ^ 2)⁻¹) * (1 : ℝ) := by
        ext q'; ring
      rw [hrew, integral_prod_mul
        (f := fun u => if |a.1 - u| ≤ d₁ / 3 then (0 : ℝ) else (|a.1 - u| ^ 2)⁻¹)
        (g := fun _ => (1 : ℝ)),
        integral_sub_left_eq_self (fun u => if |u| ≤ d₁ / 3 then (0 : ℝ) else (|u| ^ 2)⁻¹) volume a.1,
        htail.2, integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul, mul_one]
      have hE_vol : (volume E).toReal ≤ 2 * hi := by
        have hsub : E ⊆ Icc (-hi) hi := Set.union_subset
          (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) le_rfl)
        calc (volume E).toReal ≤ (volume (Icc (-hi) hi)).toReal :=
              ENNReal.toReal_mono measure_Icc_lt_top.ne (measure_mono hsub)
          _ = 2 * hi := by rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
      calc (2 / (d₁ / 3)) * (volume E).toReal ≤ (2 / (d₁ / 3)) * (2 * hi) := by gcongr
        _ = 12 * hi / d₁ := by field_simp [hd₁_pos.ne']; ring
    have hq_int : IntegrableOn (fun q' : ℝ × ℝ =>
        (if |a.1 - q'.1| ≤ d₁ / 3 then (0 : ℝ) else (|a.1 - q'.1| ^ 2)⁻¹) * |q₀ q'|)
        ((univ : Set ℝ) ×ˢ E) volume := by
      have hmeas : Measurable (fun q' : ℝ × ℝ =>
          (if |a.1 - q'.1| ≤ d₁ / 3 then (0 : ℝ) else (|a.1 - q'.1| ^ 2)⁻¹) * |q₀ q'|) :=
        (Measurable.ite (measurableSet_le (continuous_abs.comp (continuous_const.sub continuous_fst)).measurable measurable_const)
          measurable_const ((continuous_abs.comp (continuous_const.sub continuous_fst)).measurable.pow_const 2).inv).mul
          hq₀_meas.abs
      refine (htail_sh.const_mul Mq).mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hE_meas)] with q' hq'
      have hnn : 0 ≤ (if |a.1 - q'.1| ≤ d₁ / 3 then (0 : ℝ) else (|a.1 - q'.1| ^ 2)⁻¹) * |q₀ q'| := by
        split_ifs <;> positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hq_le : |q₀ q'| ≤ Mq := by rw [hq₀_eq q' hq']; exact hMq q' hq'
      split_ifs
      · simp
      · calc (|a.1 - q'.1| ^ 2)⁻¹ * |q₀ q'| ≤ (|a.1 - q'.1| ^ 2)⁻¹ * Mq := by gcongr
          _ = Mq * (|a.1 - q'.1| ^ 2)⁻¹ := mul_comm _ _
    have hint_le : ∫ q' in (univ : Set ℝ) ×ˢ E,
        (if |a.1 - q'.1| ≤ d₁ / 3 then (0 : ℝ) else (|a.1 - q'.1| ^ 2)⁻¹) * |q₀ q'| ≤
        Mq * (12 * hi / d₁) := by
      calc ∫ q' in (univ : Set ℝ) ×ˢ E,
            (if |a.1 - q'.1| ≤ d₁ / 3 then (0 : ℝ) else (|a.1 - q'.1| ^ 2)⁻¹) * |q₀ q'|
          ≤ ∫ q' in (univ : Set ℝ) ×ˢ E,
              Mq * (if |a.1 - q'.1| ≤ d₁ / 3 then (0 : ℝ) else (|a.1 - q'.1| ^ 2)⁻¹) := by
            refine integral_mono_ae hq_int (htail_sh.const_mul Mq) ?_
            filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hE_meas)] with q' hq'
            have hq_le : |q₀ q'| ≤ Mq := by rw [hq₀_eq q' hq']; exact hMq q' hq'
            split_ifs
            · simp
            · calc (|a.1 - q'.1| ^ 2)⁻¹ * |q₀ q'| ≤ (|a.1 - q'.1| ^ 2)⁻¹ * Mq := by gcongr
                _ = Mq * (|a.1 - q'.1| ^ 2)⁻¹ := mul_comm _ _
        _ = Mq * ∫ q' in (univ : Set ℝ) ×ˢ E,
              (if |a.1 - q'.1| ≤ d₁ / 3 then (0 : ℝ) else (|a.1 - q'.1| ^ 2)⁻¹) := integral_const_mul _ _
        _ ≤ Mq * (12 * hi / d₁) := mul_le_mul_of_nonneg_left htail_eq hMq_nn
    calc |deriv (fun x => G d₁ d₂ (x, a.2)) a.1|
        ≤ C_ker * (Mq * (12 * hi / d₁)) := h1.trans (mul_le_mul_of_nonneg_left hint_le hC_ker_pos.le)
      _ = C_ker * Mq * (12 * hi) / d₁ := by ring
  -- Pointwise convergence `D d' a → D_inf a` for all `a.2 ∈ E`, with `|D d₁ a - D_inf a| ≤ C_ker * Mq * (12 * hi) / d₁`!
  have hD_tend : ∀ a : ℝ × ℝ, a.2 ∈ E → Tendsto (fun d' : ℝ => D d' a) atTop (𝓝 (D_inf a)) := by
    intro a haE
    let M_c : ℝ := C_ker * Mq * (12 * hi)
    have hC : Cauchy (Filter.map (fun d' => D d' a) atTop) := by
      rw [Metric.cauchy_iff]
      refine ⟨atTop_neBot.map _, fun r hr => ?_⟩
      let R0 : ℝ := max d₀ (M_c / r + 1)
      refine ⟨(fun d' => D d' a) '' Ici R0, Filter.image_mem_map (Filter.mem_atTop R0), ?_⟩
      rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
      have hdist : ∀ u v : ℝ, R0 ≤ u → u ≤ v → dist (D u a) (D v a) < r := fun u v hu huv => by
        have hu0 : d₀ ≤ u := (le_max_left _ _).trans hu
        have hu_pos : 0 < u := by have : 12 ≤ u := (le_max_right _ _).trans hu0; linarith
        rw [Real.dist_eq]
        have h1 := hD_cauchy u v hu0 huv a haE
        have h2 : M_c / u < r := by
          rw [div_lt_iff₀ hu_pos]
          have : M_c / r < u := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hu)
          linarith [(div_lt_iff₀ hr).1 this]
        exact h1.trans_lt h2
      rcases le_total d₁ d₂ with h12 | h21
      · exact hdist d₁ d₂ hd₁ h12
      · rw [dist_comm]; exact hdist d₂ d₁ hd₂ h21
    obtain ⟨L, hL⟩ := CompleteSpace.complete hC
    have hEq : D_inf a = L := Filter.Tendsto.limUnder_eq hL
    rwa [hEq]
  -- Step 4: Integrability of `p ↦ D d p - D_inf p` on `μ`!
  have hμ_fin : IsFiniteMeasure μ := by
    have h1 : IsFiniteMeasure (volume.restrict (Ioc 0 (2 * π * N))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have h2 : IsFiniteMeasure (volume.restrict E) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono (Set.union_subset
          (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) le_rfl) : E ⊆ Icc (-hi) hi)).trans_lt
          measure_Icc_lt_top⟩
    infer_instance
  have hD_diff_cont : ∀ n : ℕ, Continuous (fun p : ℝ × ℝ => deriv (fun x => G d (d + n) (x, p.2)) p.1) := fun n => by
    have hcd := (hG_props d (d + n) hd (by linarith)).1
    have heq : (fun p : ℝ × ℝ => deriv (fun x => G d (d + n) (x, p.2)) p.1) =
        fun p => fderiv ℝ (G d (d + n)) p (1, 0) := by
      ext p
      exact ((hcd.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp (hcd.continuous_fderiv (by simp))
  have hD_diff_tend : ∀ᵐ p : ℝ × ℝ ∂μ,
      Tendsto (fun n : ℕ => deriv (fun x => G d (d + n) (x, p.2)) p.1) atTop (𝓝 (D d p - D_inf p)) := by
    have haeE : ∀ᵐ p : ℝ × ℝ ∂μ, p.2 ∈ E :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)
    filter_upwards [haeE] with p hp
    have hdn : Tendsto (fun n : ℕ => d + (n : ℝ)) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ => D d p - D (d + n) p) atTop (𝓝 (D d p - D_inf p)) :=
      tendsto_const_nhds.sub ((hD_tend p hp).comp hdn)
    exact h1.congr fun n => ((hG_props d (d + n) hd (by linarith)).2.2.2.1 p hp).symm
  have hD_diff_meas : AEStronglyMeasurable (fun p => D d p - D_inf p) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hD_diff_cont n).aestronglyMeasurable) hD_diff_tend
  have hD_diff_int : Integrable (fun p => D d p - D_inf p) μ := by
    refine Integrable.of_bound hD_diff_meas (C_ker * Mq * (12 * hi) / d) ?_
    have haeE : ∀ᵐ p : ℝ × ℝ ∂μ, p.2 ∈ E :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)
    filter_upwards [haeE] with p hp
    rw [Real.norm_eq_abs]
    have hdn : Tendsto (fun n : ℕ => d + (n : ℝ)) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
    exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub ((hD_tend p hp).comp hdn)))
      (Eventually.of_forall fun n => hD_cauchy d (d + n) hd (by linarith) p hp)
  refine ⟨hD_diff_int, ?_⟩
  -- Step 5: Weak `H^m` bound! For each `n : ℕ`, bound `|∫ (D d - D (d + n)) * dxyAux i j ψ ∂μ| ≤ C * |A| / d`,
  -- then pass `n → ∞` by DCT!
  intro i j hij ψ hψ_cd hψ_per ⟨δψ, hδψ, hψ_zero⟩ hψ_L2
  have hstep_n : ∀ n : ℕ,
      |∫ p, deriv (fun x => G d (d + n) (x, p.2)) p.1 * dxyAux i j ψ p ∂μ| ≤ C * |A| / d := by
    intro n
    have hd2 : d ≤ d + n := by linarith
    obtain ⟨hG_cd, hG_per, _, _, hG_bd⟩ := hG_props d (d + n) hd hd2
    let f : ℝ × ℝ → ℝ := fun p => deriv (fun x => G d (d + n) (x, p.2)) p.1
    have hf_eq : f = dxyAux 1 0 (G d (d + n)) := by
      ext p; dsimp only [f]
      rw [dxyAux_succ_left (hG_cd.of_le (Nat.cast_le.2 (by omega))) p]
      simp [dxyAux_zero_zero]
    have hf_cd : ContDiff ℝ (i + j : ℕ) f := by
      rw [hf_eq]
      exact (dxyAux_contDiff (m := m + 1) (by omega) hG_cd).of_le
        (Nat.cast_le.2 (by omega))
    have hf_per : ∀ p : ℝ × ℝ, f (p.1 + 2 * π * N, p.2) = f p := by
      rw [hf_eq]; exact dxyAux_perX hG_per
    -- Apply `ibp_dxy_cyl`!
    rw [ibp_dxy_cyl hN hlo hlt hf_cd hf_per hψ_cd hψ_per hδψ hψ_zero, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hdxy_le : ∀ p : ℝ × ℝ, |dyxAux j i f p| ≤ ‖iteratedFDeriv ℝ (j + (i + 1)) (G d (d + n)) p‖ := by
      intro p
      have hcomm : dyxAux j i f p = dyxAux j (i + 1) (G d (d + n)) p :=
        dyxAux_deriv_x (hG_cd.of_le (Nat.cast_le.2 (by omega))) p
      rw [hcomm, ← Real.norm_eq_abs]
      dsimp only [dyxAux]
      let v : Fin (j + (i + 1)) → ℝ × ℝ := fun l => if (l : ℕ) < j then (0, 1) else (1, 0)
      have hnorm_v : ∀ l : Fin (j + (i + 1)), ‖v l‖ = 1 := fun l => by
        dsimp only [v]; split_ifs <;> simp [Prod.norm_def]
      calc ‖iteratedFDeriv ℝ (j + (i + 1)) (G d (d + n)) p v‖
          ≤ ‖iteratedFDeriv ℝ (j + (i + 1)) (G d (d + n)) p‖ * ∏ l : Fin (j + (i + 1)), ‖v l‖ :=
            (iteratedFDeriv ℝ (j + (i + 1)) (G d (d + n)) p).le_opNorm v
        _ = ‖iteratedFDeriv ℝ (j + (i + 1)) (G d (d + n)) p‖ := by simp [hnorm_v]
    have hd_pos : 0 < d := by have : 12 ≤ d := (le_max_right _ _).trans hd; linarith
    have hschur := schur_tail_L2 hN hlo hlt (show 0 < d / 3 by positivity) (abs_nonneg A)
      hq₀_per hq₀_meas ⟨Mq, fun p hp => by rw [hq₀_eq p hp]; exact hMq p hp⟩ hq₀_L2
    let g_env : ℝ × ℝ → ℝ := fun p =>
      ∫ q' in (univ : Set ℝ) ×ˢ E, (if |p.1 - q'.1| ≤ d / 3 then (0 : ℝ) else (|p.1 - q'.1| ^ 2)⁻¹) * |q₀ q'|
    have hL2_f : ∫ p, dyxAux j i f p ^ 2 ∂μ ≤ (C * |A| / d) ^ 2 := by
      have hf_ij_cont : Continuous (dyxAux j i f) :=
        (dyxAux_contDiff (m := i + j) (by omega) hf_cd).continuous
      have hf_ij_int : Integrable (fun p => dyxAux j i f p ^ 2) μ := by
        have hK_comp : IsCompact (Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi) := isCompact_Icc.prod isCompact_Icc
        obtain ⟨Mf, hMf⟩ := hK_comp.exists_bound_of_continuousOn (hf_ij_cont.pow 2).continuousOn
        refine Integrable.of_bound (hf_ij_cont.pow 2).aestronglyMeasurable (max 0 Mf) ?_
        have hae1 : ∀ᵐ q : ℝ × ℝ ∂μ, q.1 ∈ Ioc 0 (2 * π * N) :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
        have hae2 : ∀ᵐ q : ℝ × ℝ ∂μ, q.2 ∈ E :=
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)
        filter_upwards [hae1, hae2] with q hq1 hq2
        have hmem : q ∈ Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi := by
          refine ⟨⟨hq1.1.le, hq1.2⟩, ?_⟩
          rcases hq2 with h1 | h2
          · exact ⟨h1.1, by linarith [h1.2]⟩
          · exact ⟨by linarith [h2.1], h2.2⟩
        exact (hMf q hmem).trans (le_max_right _ _)
      have hpt_sq : ∀ p : ℝ × ℝ, dyxAux j i f p ^ 2 ≤ C_ker ^ 2 * g_env p ^ 2 := fun p => by
        have h1 := (hdxy_le p).trans (hG_bd p (j + (i + 1)) (by omega) (by omega))
        rw [← sq_abs]
        calc |dyxAux j i f p| ^ 2 ≤ (C_ker * g_env p) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = C_ker ^ 2 * g_env p ^ 2 := mul_pow _ _ 2
      calc ∫ p, dyxAux j i f p ^ 2 ∂μ
          ≤ ∫ p, C_ker ^ 2 * g_env p ^ 2 ∂μ := integral_mono hf_ij_int (hschur.1.const_mul _) hpt_sq
        _ = C_ker ^ 2 * ∫ p, g_env p ^ 2 ∂μ := integral_const_mul _ _
        _ ≤ C_ker ^ 2 * ((8 * hi / (d / 3)) ^ 2 * |A| ^ 2) := mul_le_mul_of_nonneg_left hschur.2 (sq_nonneg _)
        _ = (C * |A| / d) ^ 2 := by dsimp only [C]; field_simp [hd_pos.ne']; ring
    have hK_comp : IsCompact (Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi) := isCompact_Icc.prod isCompact_Icc
    have hμ_cont_int : ∀ {h : ℝ × ℝ → ℝ}, Continuous h → Integrable h μ := fun {h} hh => by
      obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hh.continuousOn
      refine Integrable.of_bound hh.aestronglyMeasurable (max 0 M) ?_
      have hae1 : ∀ᵐ q : ℝ × ℝ ∂μ, q.1 ∈ Ioc 0 (2 * π * N) :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
      have hae2 : ∀ᵐ q : ℝ × ℝ ∂μ, q.2 ∈ E :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)
      filter_upwards [hae1, hae2] with q hq1 hq2
      have hmem : q ∈ Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi := by
        refine ⟨⟨hq1.1.le, hq1.2⟩, ?_⟩
        rcases hq2 with h1 | h2
        · exact ⟨h1.1, by linarith [h1.2]⟩
        · exact ⟨by linarith [h2.1], h2.2⟩
      exact (hM q hmem).trans (le_max_right _ _)
    have hf_ij_cont : Continuous (dyxAux j i f) := (dyxAux_contDiff (m := i + j) (by omega) hf_cd).continuous
    have hsq_le : (∫ p, dyxAux j i f p * ψ p ∂μ) ^ 2 ≤ (C * |A| / d) ^ 2 := by
      let I0 : ℝ := ∫ p, dyxAux j i f p ^ 2 ∂μ
      let I1 : ℝ := ∫ p, dyxAux j i f p * ψ p ∂μ
      let I2 : ℝ := ∫ p, ψ p ^ 2 ∂μ
      have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ => sq_nonneg _
      have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ => sq_nonneg _
      have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * I0 - 2 * t * I1 + I2 := fun t => by
        have h0 : 0 ≤ ∫ p, (t * dyxAux j i f p - ψ p) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
        have hexp : (fun p => (t * dyxAux j i f p - ψ p) ^ 2) =
            fun p => (t ^ 2 * dyxAux j i f p ^ 2 - 2 * t * (dyxAux j i f p * ψ p)) + ψ p ^ 2 := by
          ext p; ring
        have hf2_int : Integrable (fun p => dyxAux j i f p ^ 2) μ := hμ_cont_int (hf_ij_cont.pow 2)
        have hfψ_int : Integrable (fun p => dyxAux j i f p * ψ p) μ := hμ_cont_int (hf_ij_cont.mul hψ_cd.continuous)
        have hψ2_int : Integrable (fun p => ψ p ^ 2) μ := hμ_cont_int (hψ_cd.continuous.pow 2)
        have hsub_int : Integrable (fun p => t ^ 2 * dyxAux j i f p ^ 2 - 2 * t * (dyxAux j i f p * ψ p)) μ :=
          (hf2_int.const_mul (t ^ 2)).sub (hfψ_int.const_mul (2 * t))
        rw [hexp, integral_add hsub_int hψ2_int,
          integral_sub (hf2_int.const_mul (t ^ 2)) (hfψ_int.const_mul (2 * t)),
          integral_const_mul, integral_const_mul] at h0
        exact h0
      have hcs : I1 ^ 2 ≤ I0 * I2 := by
        rcases eq_or_lt_of_le hI0_nn with h0 | hpos
        · have hI1_0 : I1 = 0 := by
            by_contra hne
            have h3 := hquad ((I2 + 1) / (2 * I1))
            rw [← h0] at h3
            have hcancel : 2 * ((I2 + 1) / (2 * I1)) * I1 = I2 + 1 := by field_simp [hne]
            linarith
          rw [hI1_0, zero_pow two_ne_zero, ← h0, zero_mul]
        · have h3 := hquad (I1 / I0)
          have hrew : (I1 / I0) ^ 2 * I0 - 2 * (I1 / I0) * I1 + I2 = (I0 * I2 - I1 ^ 2) / I0 := by
            field_simp [hpos.ne']; ring
          rw [hrew, div_nonneg_iff] at h3
          rcases h3 with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
      calc I1 ^ 2 ≤ I0 * I2 := hcs
        _ ≤ (C * |A| / d) ^ 2 * 1 := mul_le_mul hL2_f hψ_L2 hI2_nn (sq_nonneg _)
        _ = (C * |A| / d) ^ 2 := mul_one _
    have hnn : 0 ≤ C * |A| / d := by positivity
    nlinarith [sq_abs (∫ p, dyxAux j i f p * ψ p ∂μ),
      sq_nonneg (|∫ p, dyxAux j i f p * ψ p ∂μ| - C * |A| / d)]
  -- Step 6: Pass `n → ∞` under `∫ ... * dxyAux i j ψ ∂μ` by DCT!
  have hψ_ij_cont : Continuous (dxyAux i j ψ) :=
    (dxyAux_contDiff (m := i + j) le_rfl (hψ_cd.of_le (WithTop.coe_le_coe.2 le_top))).continuous
  obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi)).exists_bound_of_continuousOn
    hψ_ij_cont.continuousOn
  have hdct : Tendsto (fun n : ℕ => ∫ p, deriv (fun x => G d (d + n) (x, p.2)) p.1 * dxyAux i j ψ p ∂μ)
      atTop (𝓝 (∫ p, (D d p - D_inf p) * dxyAux i j ψ p ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (C_ker * Mq * (12 * hi) / d) * max 0 Mψ)
      (fun n => ((hD_diff_cont n).mul hψ_ij_cont).aestronglyMeasurable)
      (integrable_const _)
      (fun n => by
        have hae1 : ∀ᵐ p : ℝ × ℝ ∂μ, p.1 ∈ Ioc 0 (2 * π * N) :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
        have hae2 : ∀ᵐ p : ℝ × ℝ ∂μ, p.2 ∈ E :=
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)
        filter_upwards [hae1, hae2] with p hp1 hp2
        rw [Real.norm_eq_abs, abs_mul, (hG_props d (d + n) hd (by linarith)).2.2.2.1 p hp2]
        have hmem : p ∈ Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi := by
          refine ⟨⟨hp1.1.le, hp1.2⟩, ?_⟩
          rcases hp2 with h1 | h2
          · exact ⟨h1.1, by linarith [h1.2]⟩
          · exact ⟨by linarith [h2.1], h2.2⟩
        have h2 : |dxyAux i j ψ p| ≤ max 0 Mψ := by
          have := hMψ p hmem; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_right _ _)
        have hd_pos : 0 < d := by have : 12 ≤ d := (le_max_right _ _).trans hd; linarith
        exact mul_le_mul (hD_cauchy d (d + n) hd (by linarith) p hp2) h2 (abs_nonneg _) (by positivity))
      (by
        filter_upwards [hD_diff_tend] with p hp
        exact hp.mul tendsto_const_nhds)
  exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hdct) (Eventually.of_forall hstep_n)

end SQG.TailDxT
