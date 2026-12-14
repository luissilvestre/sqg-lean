/-
Finite-frequency Fourier projection calculus and the transport–projection commutator estimate
`(e:projecttransport)` (`sqg.tex` lines 1935–1940) on the two-strip cylinder `ℝ / (2πNℤ) × symE lo hi`:
* `cylProj_eq_finset_sum`: finite trigonometric polynomial representation for bounded masks `S`;
* `cylProj_finite_isCylTest`, `dxyRaw_cylProj_finite`: preservation of cylinder test functions and
  exact commutation `dxyRaw i j (cylProj N S ψ) = cylProj N S (dxyRaw i j ψ)`;
* `cylProj_finite_selfAdj`, `cylProj_finite_L2_le`, `cylProj_finite_dxy_x_L2_le`: self-adjointness,
  `L²` contraction, and horizontal Bernstein inequalities on test functions;
* `weakL2Raw_cylProj_finite_bernstein`: unrestricted Bernstein bound
  `weakL2Raw (i + d) j (cylProj N S u) ≤ R^d * weakL2Raw i j u` for all `i, j, d : ℕ`;
* `hmLeRaw_proj_comm_transport`: period-uniform `(e:projecttransport)` bound for `m ≥ 4` and
  `c = c_sm + c_r` (`c_sm ∈ C^m`, `c_r ∈ H^m`, `f ∈ H^m`).

Flat imports (`Sqg.Strip.Cyl.Algebra`, `Sqg.Strip.Cyl.Proj`); zero `sorry`, strictly standard axioms.
-/
import Sqg.Strip.Cyl.Algebra
import Sqg.Strip.Cyl.Proj

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace Classical

noncomputable section

namespace SQG.Cyl

open SQG.PassageAux

/-! ### 1. Finite-sum representation and smooth parameter differentiation of `cylProj` -/

/-- For a bounded mask `S` (`∀ n ∈ S, n / N ≤ R`), `cylProj N S f` equals the finite sum over
`F := (Finset.range (Nat.floor (R * N) + 1)).filter (· ∈ S)`. -/
lemma cylProj_eq_finset_sum {N : ℕ} (hN : 1 ≤ N) {R : ℝ} (_hR : 0 ≤ R)
    {S : Set ℕ} (hS : ∀ n ∈ S, (n : ℝ) / N ≤ R) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    cylProj N S f q =
      ∑ n ∈ (Finset.range (Nat.floor (R * N) + 1)).filter (· ∈ S),
        (if n = 0 then cylMode0 N f q.2
         else cylModeC N f n q.2 * cos ((n : ℝ) * q.1 / N) +
              cylModeS N f n q.2 * sin ((n : ℝ) * q.1 / N)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hsupp : Function.support (fun n : ℕ => if n ∈ S then
      (if n = 0 then cylMode0 N f q.2
       else cylModeC N f n q.2 * cos ((n : ℝ) * q.1 / N) +
            cylModeS N f n q.2 * sin ((n : ℝ) * q.1 / N))
      else 0) ⊆ ((Finset.range (Nat.floor (R * N) + 1)).filter (· ∈ S) : Set ℕ) := by
    intro n hn
    rw [Function.mem_support] at hn
    have hnS : n ∈ S := by by_contra h; exact hn (by simp [h])
    have hdiv : (n : ℝ) ≤ R * N := (div_le_iff₀ hNpos).1 (hS n hnS)
    have hfl : n ≤ Nat.floor (R * N) := Nat.le_floor hdiv
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hnS⟩)
  rw [cylProj, tsum_eq_sum (s := (Finset.range (Nat.floor (R * N) + 1)).filter (· ∈ S))]
  · refine Finset.sum_congr rfl fun n hn => ?_
    simp only [(Finset.mem_filter.1 hn).2, ↓reduceIte]
  · intro n hn
    by_contra hne
    exact hn (Finset.mem_coe.1 (hsupp (Function.mem_support.2 hne)))

/-- Single-step differentiation under a compact interval integral `y ↦ ∫_0^{2πN} ψ(x, y) * w(x) dx`. -/
private lemma hasDerivAt_integral_param_y {L : ℝ} (hL : 0 ≤ L)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {w : ℝ → ℝ} (hw : Continuous w) (y₀ : ℝ) :
    HasDerivAt (fun y => ∫ x in (0 : ℝ)..L, ψ (x, y) * w x)
      (∫ x in (0 : ℝ)..L, deriv (fun t => ψ (x, t)) y₀ * w x) y₀ := by
  have hmeas_eq : ∀ y : ℝ, (∫ x in (0 : ℝ)..L, ψ (x, y) * w x) =
      ∫ x in Ioc 0 L, ψ (x, y) * w x := fun y =>
    intervalIntegral.integral_of_le hL
  simp_rw [hmeas_eq, intervalIntegral.integral_of_le hL]
  let F : ℝ → ℝ → ℝ := fun y x => ψ (x, y) * w x
  let F' : ℝ → ℝ → ℝ := fun y x => deriv (fun t => ψ (x, t)) y * w x
  have hF'_cont : Continuous (fun p : ℝ × ℝ => deriv (fun t => ψ (p.1, t)) p.2 * w p.1) := by
    have hdy : Continuous (fun p : ℝ × ℝ => deriv (fun t => ψ (p.1, t)) p.2) := by
      have h1 : (fun p : ℝ × ℝ => deriv (fun t => ψ (p.1, t)) p.2) = dxyRaw 0 1 ψ := by
        ext p; rw [dxyRaw_eq_deriv_y 0 0 hψ p]; simp [dxyRaw_zero_zero]
      rw [h1]; exact (contDiff_dxyRaw 0 1 hψ).continuous
    exact hdy.mul (hw.comp continuous_fst)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_Icc (a := y₀ - 1) (b := y₀ + 1))).exists_bound_of_continuousOn
    (s := Icc 0 L ×ˢ Icc (y₀ - 1) (y₀ + 1)) hF'_cont.continuousOn
  let hbound : ℝ → ℝ := fun _ => max M 0
  have h_res := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc 0 L))
    (F := F) (F' := F') (x₀ := y₀) (s := Ioo (y₀ - 1) (y₀ + 1)) (bound := hbound)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun y =>
      ((hψ.continuous.comp (continuous_id.prodMk continuous_const)).mul hw).aestronglyMeasurable)
    ((((hψ.continuous.comp (continuous_id.prodMk continuous_const)).mul hw).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self)
    ((hF'_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx y hy
      exact (hM (x, y) ⟨Ioc_subset_Icc_self hx, Ioo_subset_Icc_self hy⟩).trans (le_max_left M 0))
    (by
      have : IsFiniteMeasure (volume.restrict (Ioc 0 L)) := ⟨by simp [Real.volume_Ioc]⟩
      exact integrable_const _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _ y _
      have hfd := (hψ.differentiable (by simp) (x, y)).hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ => (x, t)) (0, 1) y :=
        (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
      have hcomp : HasDerivAt (fun t => ψ (x, t)) (fderiv ℝ ψ (x, y) (0, 1)) y := by
        simpa [Function.comp_def] using HasFDerivAt.comp_hasDerivAt y hfd hline
      have hmul := hcomp.mul_const (w x)
      rw [← hcomp.deriv] at hmul
      exact hmul)
  exact h_res.2

/-- Smoothness and iterated `y`-differentiation of `y ↦ ∫_0^L ψ(x, y) * w(x) dx`. -/
private lemma contDiff_and_iteratedDeriv_integral_param_y {L : ℝ} (hL : 0 ≤ L)
    {w : ℝ → ℝ} (hw : Continuous w) :
    ∀ (k : ℕ) {ψ : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ ψ →
      ContDiff ℝ (k : ℕ) (fun y => ∫ x in (0 : ℝ)..L, ψ (x, y) * w x) ∧
      ∀ y, iteratedDeriv k (fun t => ∫ x in (0 : ℝ)..L, ψ (x, t) * w x) y =
        ∫ x in (0 : ℝ)..L, iteratedDeriv k (fun t => ψ (x, t)) y * w x
  | 0, ψ, hψ => by
      refine ⟨?_, fun y => by simp [iteratedDeriv_zero]⟩
      rw [Nat.cast_zero, contDiff_zero]
      have hcont : Continuous (fun y => ∫ x in (0 : ℝ)..L, ψ (x, y) * w x) :=
        continuous_iff_continuousAt.2 fun y₀ =>
          (hasDerivAt_integral_param_y hL hψ hw y₀).continuousAt
      exact hcont
  | k + 1, ψ, hψ => by
      have hψ_dy : ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv (fun t => ψ (p.1, t)) p.2) := by
        have h1 : (fun p : ℝ × ℝ => deriv (fun t => ψ (p.1, t)) p.2) = dxyRaw 0 1 ψ := by
          ext p; rw [dxyRaw_eq_deriv_y 0 0 hψ p]; simp [dxyRaw_zero_zero]
        rw [h1]; exact contDiff_dxyRaw 0 1 hψ
      have hderiv_eq : deriv (fun y => ∫ x in (0 : ℝ)..L, ψ (x, y) * w x) =
          fun y => ∫ x in (0 : ℝ)..L, deriv (fun t => ψ (x, t)) y * w x :=
        funext fun y => (hasDerivAt_integral_param_y hL hψ hw y).deriv
      have ih := contDiff_and_iteratedDeriv_integral_param_y hL hw k hψ_dy
      refine ⟨?_, fun y => ?_⟩
      · rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : ℕ) + 1 by push_cast; rfl, contDiff_succ_iff_deriv]
        refine ⟨fun y => (hasDerivAt_integral_param_y hL hψ hw y).differentiableAt, ?_, ?_⟩
        · simp
        · rw [hderiv_eq]; exact ih.1
      · rw [iteratedDeriv_succ', hderiv_eq, ih.2 y]
        refine intervalIntegral.integral_congr fun x _ => ?_
        rw [iteratedDeriv_succ']

private lemma contDiff_infty_integral_param_y {L : ℝ} (hL : 0 ≤ L)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {w : ℝ → ℝ} (hw : Continuous w) :
    ContDiff ℝ ∞ (fun y => ∫ x in (0 : ℝ)..L, ψ (x, y) * w x) := by
  rw [contDiff_infty]
  intro n
  exact (contDiff_and_iteratedDeriv_integral_param_y hL hw n hψ).1

private lemma cylMode0_contDiff_and_deriv {N : ℕ} (hN : 1 ≤ N)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (cylMode0 N ψ) ∧
    ∀ j y, iteratedDeriv j (cylMode0 N ψ) y = cylMode0 N (dxyRaw 0 j ψ) y := by
  have h2πN : (0 : ℝ) ≤ 2 * π * N := by positivity
  have hrew : cylMode0 N ψ = fun y => (2 * π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), ψ (x, y) * (1 : ℝ) := by
    ext y; simp [cylMode0]
  refine ⟨?_, fun j y => ?_⟩
  · rw [hrew]
    exact contDiff_const.mul (contDiff_infty_integral_param_y h2πN hψ continuous_const)
  · rw [hrew, iteratedDeriv_const_mul_field,
      (contDiff_and_iteratedDeriv_integral_param_y h2πN continuous_const j hψ).2 y]
    simp only [cylMode0, mul_one]
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    exact (dxyRaw_zero_j_eq_iteratedDeriv_y j hψ (x, y)).symm
where
  dxyRaw_zero_j_eq_iteratedDeriv_y : ∀ (j : ℕ) {ψ : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ ψ →
      ∀ q : ℝ × ℝ, dxyRaw 0 j ψ q = iteratedDeriv j (fun t => ψ (q.1, t)) q.2
    | 0, ψ, _, q => by rw [dxyRaw_zero_zero, iteratedDeriv_zero]
    | j + 1, ψ, hψ, q => by
        rw [dxyRaw_eq_deriv_y 0 j hψ q]
        have h1 : (fun t => dxyRaw 0 j ψ (q.1, t)) = fun t => iteratedDeriv j (fun s => ψ (q.1, s)) t :=
          funext fun t => dxyRaw_zero_j_eq_iteratedDeriv_y j hψ (q.1, t)
        rw [h1, ← iteratedDeriv_succ]

private lemma cylModeCS_contDiff_and_deriv {N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (cylModeC N ψ n) ∧
    ContDiff ℝ ∞ (cylModeS N ψ n) ∧
    (∀ j y, iteratedDeriv j (cylModeC N ψ n) y = cylModeC N (dxyRaw 0 j ψ) n y) ∧
    (∀ j y, iteratedDeriv j (cylModeS N ψ n) y = cylModeS N (dxyRaw 0 j ψ) n y) := by
  have h2πN : (0 : ℝ) ≤ 2 * π * N := by positivity
  have hwc : Continuous (fun x : ℝ => cos ((n : ℝ) * x / (N : ℝ))) := by fun_prop
  have hws : Continuous (fun x : ℝ => sin ((n : ℝ) * x / (N : ℝ))) := by fun_prop
  have hdy : ∀ j (x y : ℝ), iteratedDeriv j (fun t => ψ (x, t)) y = dxyRaw 0 j ψ (x, y) := by
    intro j x y
    induction j generalizing y with
    | zero => rw [iteratedDeriv_zero, dxyRaw_zero_zero]
    | succ j ih =>
      rw [iteratedDeriv_succ, dxyRaw_eq_deriv_y 0 j hψ (x, y)]
      congr 1; ext t; exact ih t
  refine ⟨?_, ?_, fun j y => ?_, fun j y => ?_⟩
  · exact contDiff_const.mul (contDiff_infty_integral_param_y h2πN hψ hwc)
  · exact contDiff_const.mul (contDiff_infty_integral_param_y h2πN hψ hws)
  · change iteratedDeriv j (fun t => (π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), ψ (x, t) * cos ((n : ℝ) * x / N)) y = _
    rw [iteratedDeriv_const_mul_field, (contDiff_and_iteratedDeriv_integral_param_y h2πN hwc j hψ).2 y]
    simp only [cylModeC]; congr 1
    refine intervalIntegral.integral_congr fun x _ => by rw [hdy j x y]
  · change iteratedDeriv j (fun t => (π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), ψ (x, t) * sin ((n : ℝ) * x / N)) y = _
    rw [iteratedDeriv_const_mul_field, (contDiff_and_iteratedDeriv_integral_param_y h2πN hws j hψ).2 y]
    simp only [cylModeS]; congr 1
    refine intervalIntegral.integral_congr fun x _ => by rw [hdy j x y]

/-- For a bounded mask `S`, `cylProj N S` maps `IsCylTest (N : ℝ) lo hi` into itself (preserving
the vertical support margin `δ`). -/
theorem cylProj_finite_isCylTest {N : ℕ} (hN : 1 ≤ N) {lo hi R : ℝ} (hR : 0 ≤ R)
    {S : Set ℕ} (hS : ∀ n ∈ S, (n : ℝ) / N ≤ R)
    {ψ : ℝ × ℝ → ℝ} (hψ : IsCylTest (N : ℝ) lo hi ψ) :
    IsCylTest (N : ℝ) lo hi (cylProj N S ψ) := by
  have hsum : cylProj N S ψ = fun q =>
      ∑ n ∈ (Finset.range (Nat.floor (R * N) + 1)).filter (· ∈ S),
        (if n = 0 then cylMode0 N ψ q.2
         else cylModeC N ψ n q.2 * cos ((n : ℝ) * q.1 / N) +
              cylModeS N ψ n q.2 * sin ((n : ℝ) * q.1 / N)) :=
    funext (cylProj_eq_finset_sum hN hR hS ψ)
  refine ⟨?_, perXRaw_cylProj N hN S ψ, ?_⟩
  · rw [hsum]
    refine ContDiff.sum fun n _ => ?_
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]
      exact (cylMode0_contDiff_and_deriv hN hψ.1).1.comp contDiff_snd
    · simp only [hn, ↓reduceIte]
      have hcs := cylModeCS_contDiff_and_deriv hN n hψ.1
      have harg : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (n : ℝ) * q.1 / (N : ℝ)) :=
        (contDiff_const.mul contDiff_fst).div_const _
      exact ((hcs.1.comp contDiff_snd).mul (Real.contDiff_cos.comp harg)).add
        ((hcs.2.1.comp contDiff_snd).mul (Real.contDiff_sin.comp harg))
  · obtain ⟨δ, hδ, hsupp⟩ := hψ.2.2
    refine ⟨δ, hδ, fun q hq => ?_⟩
    rw [cylProj_eq_finset_sum hN hR hS ψ q]
    refine Finset.sum_eq_zero fun n _ => ?_
    have hz : ∀ x : ℝ, ψ (x, q.2) = 0 := fun x => hsupp (x, q.2) hq
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte, cylMode0]
      have : (∫ x in (0 : ℝ)..(2 * π * N), ψ (x, q.2)) = 0 := by simp [hz]
      rw [this, mul_zero]
    · simp only [hn, ↓reduceIte, cylModeC, cylModeS]
      have hc0 : (∫ x in (0 : ℝ)..(2 * π * N), ψ (x, q.2) * cos ((n : ℝ) * x / N)) = 0 := by simp [hz]
      have hs0 : (∫ x in (0 : ℝ)..(2 * π * N), ψ (x, q.2) * sin ((n : ℝ) * x / N)) = 0 := by simp [hz]
      rw [hc0, hs0]; ring

/-- `cylProj N S` commutes with `dxRaw` on `IsCylTest (N : ℝ) lo hi`. -/
lemma dxRaw_cylProj_finite {N : ℕ} (hN : 1 ≤ N) {lo hi R : ℝ} (hR : 0 ≤ R)
    {S : Set ℕ} (hS : ∀ n ∈ S, (n : ℝ) / N ≤ R)
    {ψ : ℝ × ℝ → ℝ} (hψ : IsCylTest (N : ℝ) lo hi ψ) (q : ℝ × ℝ) :
    dxRaw (cylProj N S ψ) q = cylProj N S (dxRaw ψ) q := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hsum : (fun x => cylProj N S ψ (x, q.2)) = fun x =>
      ∑ n ∈ (Finset.range (Nat.floor (R * N) + 1)).filter (· ∈ S),
        (if n = 0 then cylMode0 N ψ q.2
         else cylModeC N ψ n q.2 * cos ((n : ℝ) * x / N) +
              cylModeS N ψ n q.2 * sin ((n : ℝ) * x / N)) :=
    funext fun x => cylProj_eq_finset_sum hN hR hS ψ (x, q.2)
  have hhd : HasDerivAt (fun x => cylProj N S ψ (x, q.2))
      (∑ n ∈ (Finset.range (Nat.floor (R * N) + 1)).filter (· ∈ S),
        (if n = 0 then (0 : ℝ)
         else (((n : ℝ) / N) * cylModeS N ψ n q.2) * cos ((n : ℝ) * q.1 / N) +
              (-(((n : ℝ) / N) * cylModeC N ψ n q.2)) * sin ((n : ℝ) * q.1 / N))) q.1 := by
    rw [hsum]
    have h := HasDerivAt.fun_sum (u := (Finset.range (Nat.floor (R * N) + 1)).filter (· ∈ S))
      (A := fun n x => if n = 0 then cylMode0 N ψ q.2
        else cylModeC N ψ n q.2 * cos ((n : ℝ) * x / N) +
             cylModeS N ψ n q.2 * sin ((n : ℝ) * x / N))
      (A' := fun n => if n = 0 then (0 : ℝ)
        else (((n : ℝ) / N) * cylModeS N ψ n q.2) * cos ((n : ℝ) * q.1 / N) +
             (-(((n : ℝ) / N) * cylModeC N ψ n q.2)) * sin ((n : ℝ) * q.1 / N))
      (x := q.1) fun n _ => by
        by_cases hn : n = 0
        · simp only [hn, ↓reduceIte]; exact hasDerivAt_const q.1 _
        · simp only [hn, ↓reduceIte]
          have harg : HasDerivAt (fun x : ℝ => (n : ℝ) * x / (N : ℝ)) ((n : ℝ) / N) q.1 := by
            have := ((hasDerivAt_id q.1).const_mul (n : ℝ)).div_const (N : ℝ)
            simpa using this
          have h1 := ((Real.hasDerivAt_cos _).comp q.1 harg).const_mul (cylModeC N ψ n q.2)
          have h2 := ((Real.hasDerivAt_sin _).comp q.1 harg).const_mul (cylModeS N ψ n q.2)
          have h12 : HasDerivAt (fun x => cylModeC N ψ n q.2 * cos ((n : ℝ) * x / N) +
                cylModeS N ψ n q.2 * sin ((n : ℝ) * x / N))
              (cylModeC N ψ n q.2 * (-sin ((n : ℝ) * q.1 / N) * ((n : ℝ) / N)) +
                cylModeS N ψ n q.2 * (cos ((n : ℝ) * q.1 / N) * ((n : ℝ) / N))) q.1 := by
            simpa [Function.comp_def] using h1.fun_add h2
          convert h12 using 1; ring
    exact h
  rw [dxRaw, hhd.deriv, cylProj_eq_finset_sum hN hR hS (dxRaw ψ) q]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hψ_x : ContDiff ℝ ∞ (fun x => ψ (x, q.2)) := hψ.1.comp (contDiff_id.prodMk contDiff_const)
  have hψ_per : ψ (2 * π * N, q.2) = ψ (0, q.2) := by simpa using hψ.2.1 (0, q.2)
  have hdx_cont : Continuous (fun x => dxRaw ψ (x, q.2)) :=
    ((contDiff_dxyRaw 1 0 hψ.1).continuous.comp (continuous_id.prodMk continuous_const)).congr fun x => by
      dsimp only [Function.comp_def, id_eq]
      rw [dxyRaw_eq_deriv_x 0 0 hψ.1 (x, q.2)]; simp [dxRaw, dxyRaw_zero_zero]
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte, cylMode0]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 2 * π * N)
      (f := fun x => ψ (x, q.2)) (f' := fun x => dxRaw ψ (x, q.2))
      (fun x _ => (hψ_x.differentiable (by simp) x).hasDerivAt)
      (hdx_cont.intervalIntegrable _ _)
    rw [hftc, hψ_per, sub_self, mul_zero]
  · simp only [hn, ↓reduceIte]
    have harg2π : (n : ℝ) * (2 * π * N) / (N : ℝ) = (n : ℕ) * (2 * π) := by field_simp
    have hcos_per : cos ((n : ℝ) * (2 * π * N) / N) = cos ((n : ℝ) * 0 / N) := by
      rw [harg2π, mul_zero, zero_div, cos_zero]; exact Real.cos_nat_mul_two_pi n
    have hsin_per : sin ((n : ℝ) * (2 * π * N) / N) = sin ((n : ℝ) * 0 / N) := by
      rw [harg2π, mul_zero, zero_div, sin_zero]
      have h2n : (n : ℝ) * (2 * π) = ((2 * n : ℕ) : ℝ) * π := by push_cast; ring
      rw [h2n, Real.sin_nat_mul_pi]
    have hibp_c : (∫ x in (0 : ℝ)..(2 * π * N), dxRaw ψ (x, q.2) * cos ((n : ℝ) * x / N)) =
        ((n : ℝ) / N) * ∫ x in (0 : ℝ)..(2 * π * N), ψ (x, q.2) * sin ((n : ℝ) * x / N) := by
      have hc1 : Continuous (fun x => dxRaw ψ (x, q.2) * cos ((n : ℝ) * x / N)) := hdx_cont.mul (by fun_prop)
      have hc2 : Continuous (fun x => ψ (x, q.2) * (-sin ((n : ℝ) * x / N) * ((n : ℝ) / N))) := hψ_x.continuous.mul (by fun_prop)
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 2 * π * N)
        (f := fun x => ψ (x, q.2) * cos ((n : ℝ) * x / N))
        (f' := fun x => dxRaw ψ (x, q.2) * cos ((n : ℝ) * x / N) +
          ψ (x, q.2) * (-sin ((n : ℝ) * x / N) * ((n : ℝ) / N)))
        (fun x _ => by
          have ha : HasDerivAt (fun t : ℝ => (n : ℝ) * t / (N : ℝ)) ((n : ℝ) / N) x := by
            simpa using ((hasDerivAt_id x).const_mul (n : ℝ)).div_const (N : ℝ)
          exact (hψ_x.differentiable (by simp) x).hasDerivAt.mul ((Real.hasDerivAt_cos _).comp x ha))
        ((hc1.add hc2).intervalIntegrable _ _)
      rw [hψ_per, hcos_per, sub_self] at h1
      rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)] at h1
      have hrew : (fun x => ψ (x, q.2) * (-sin ((n : ℝ) * x / N) * ((n : ℝ) / N))) =
          fun x => -((n : ℝ) / N) * (ψ (x, q.2) * sin ((n : ℝ) * x / N)) := funext fun _ => by ring
      rw [hrew, intervalIntegral.integral_const_mul] at h1; linarith
    have hibp_s : (∫ x in (0 : ℝ)..(2 * π * N), dxRaw ψ (x, q.2) * sin ((n : ℝ) * x / N)) =
        -((n : ℝ) / N) * ∫ x in (0 : ℝ)..(2 * π * N), ψ (x, q.2) * cos ((n : ℝ) * x / N) := by
      have hc1 : Continuous (fun x => dxRaw ψ (x, q.2) * sin ((n : ℝ) * x / N)) := hdx_cont.mul (by fun_prop)
      have hc2 : Continuous (fun x => ψ (x, q.2) * (cos ((n : ℝ) * x / N) * ((n : ℝ) / N))) := hψ_x.continuous.mul (by fun_prop)
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 2 * π * N)
        (f := fun x => ψ (x, q.2) * sin ((n : ℝ) * x / N))
        (f' := fun x => dxRaw ψ (x, q.2) * sin ((n : ℝ) * x / N) +
          ψ (x, q.2) * (cos ((n : ℝ) * x / N) * ((n : ℝ) / N)))
        (fun x _ => by
          have ha : HasDerivAt (fun t : ℝ => (n : ℝ) * t / (N : ℝ)) ((n : ℝ) / N) x := by
            simpa using ((hasDerivAt_id x).const_mul (n : ℝ)).div_const (N : ℝ)
          exact (hψ_x.differentiable (by simp) x).hasDerivAt.mul ((Real.hasDerivAt_sin _).comp x ha))
        ((hc1.add hc2).intervalIntegrable _ _)
      rw [hψ_per, hsin_per, sub_self] at h1
      rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)] at h1
      have hrew : (fun x => ψ (x, q.2) * (cos ((n : ℝ) * x / N) * ((n : ℝ) / N))) =
          fun x => ((n : ℝ) / N) * (ψ (x, q.2) * cos ((n : ℝ) * x / N)) := funext fun _ => by ring
      rw [hrew, intervalIntegral.integral_const_mul] at h1; linarith
    simp only [cylModeC, cylModeS, hibp_c, hibp_s]; ring

/-- `cylProj N S` commutes with `dxyRaw 0 j` on `IsCylTest (N : ℝ) lo hi`. -/
lemma dxyRaw_zero_j_cylProj_finite {N : ℕ} (hN : 1 ≤ N) {lo hi R : ℝ} (hR : 0 ≤ R)
    {S : Set ℕ} (hS : ∀ n ∈ S, (n : ℝ) / N ≤ R)
    (j : ℕ) {ψ : ℝ × ℝ → ℝ} (hψ : IsCylTest (N : ℝ) lo hi ψ) (q : ℝ × ℝ) :
    dxyRaw 0 j (cylProj N S ψ) q = cylProj N S (dxyRaw 0 j ψ) q := by
  have hproj_cd : ContDiff ℝ ∞ (cylProj N S ψ) := (cylProj_finite_isCylTest hN hR hS hψ).1
  have hdxy_y : ∀ (k : ℕ) (f : ℝ × ℝ → ℝ), ContDiff ℝ ∞ f →
      ∀ p : ℝ × ℝ, dxyRaw 0 k f p = iteratedDeriv k (fun t => f (p.1, t)) p.2 := by
    intro k; induction k with
    | zero => intro f _ p; rw [dxyRaw_zero_zero, iteratedDeriv_zero]
    | succ k ih =>
      intro f hf p
      rw [dxyRaw_eq_deriv_y 0 k hf p]
      have h1 : (fun t => dxyRaw 0 k f (p.1, t)) = fun t => iteratedDeriv k (fun s => f (p.1, s)) t :=
        funext fun t => ih f hf (p.1, t)
      rw [h1, ← iteratedDeriv_succ]
  rw [hdxy_y j _ hproj_cd q, cylProj_eq_finset_sum hN hR hS (dxyRaw 0 j ψ) q]
  have hsum : (fun t => cylProj N S ψ (q.1, t)) = fun t =>
      ∑ n ∈ (Finset.range (Nat.floor (R * N) + 1)).filter (· ∈ S),
        (if n = 0 then cylMode0 N ψ t
         else cylModeC N ψ n t * cos ((n : ℝ) * q.1 / N) +
              cylModeS N ψ n t * sin ((n : ℝ) * q.1 / N)) :=
    funext fun t => cylProj_eq_finset_sum hN hR hS ψ (q.1, t)
  rw [hsum]
  have hcd_term : ∀ n ∈ (Finset.range (Nat.floor (R * N) + 1)).filter (· ∈ S),
      ContDiff ℝ ∞ (fun t => if n = 0 then cylMode0 N ψ t
        else cylModeC N ψ n t * cos ((n : ℝ) * q.1 / N) +
             cylModeS N ψ n t * sin ((n : ℝ) * q.1 / N)) := fun n _ => by
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]; exact (cylMode0_contDiff_and_deriv hN hψ.1).1
    · simp only [hn, ↓reduceIte]
      have hcs := cylModeCS_contDiff_and_deriv hN n hψ.1
      exact (hcs.1.mul contDiff_const).add (hcs.2.1.mul contDiff_const)
  -- Iterated derivative commutes with finite sums of `C^∞` functions
  have hiter_sum : ∀ (k : ℕ) (s : Finset ℕ) (g : ℕ → ℝ → ℝ),
      (∀ n ∈ s, ContDiff ℝ ∞ (g n)) →
      ∀ y, iteratedDeriv k (fun t => ∑ n ∈ s, g n t) y = ∑ n ∈ s, iteratedDeriv k (g n) y := by
    intro k s g hg
    induction s using Finset.induction_on with
    | empty => intro y; simp
    | @insert a s ha ih =>
      intro y
      have hrew : (fun t => ∑ n ∈ insert a s, g n t) = g a + (fun t => ∑ n ∈ s, g n t) :=
        funext fun t => Finset.sum_insert ha
      rw [hrew, Finset.sum_insert ha]
      have hga : ContDiff ℝ ∞ (g a) := hg a (Finset.mem_insert_self _ _)
      have hgs : ContDiff ℝ ∞ (fun t => ∑ n ∈ s, g n t) :=
        ContDiff.sum fun n hn => hg n (Finset.mem_insert_of_mem hn)
      have hadd := iteratedDeriv_add (n := k) (x := y)
        (hga.contDiffAt.of_le (by simp)) (hgs.contDiffAt.of_le (by simp))
      rw [hadd, ih (fun n hn => hg n (Finset.mem_insert_of_mem hn)) y]
  rw [hiter_sum j _ _ hcd_term q.2]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte]
    exact (cylMode0_contDiff_and_deriv hN hψ.1).2 j q.2
  · simp only [hn, ↓reduceIte]
    have hcs := cylModeCS_contDiff_and_deriv hN n hψ.1
    have hrew : (fun t => cylModeC N ψ n t * cos ((n : ℝ) * q.1 / N) +
          cylModeS N ψ n t * sin ((n : ℝ) * q.1 / N)) =
        (fun t => cylModeC N ψ n t * cos ((n : ℝ) * q.1 / N)) +
        (fun t => cylModeS N ψ n t * sin ((n : ℝ) * q.1 / N)) := rfl
    rw [hrew]
    have hadd := iteratedDeriv_add (n := j) (x := q.2)
      (f := fun t => cylModeC N ψ n t * cos ((n : ℝ) * q.1 / N))
      (g := fun t => cylModeS N ψ n t * sin ((n : ℝ) * q.1 / N))
      ((hcs.1.mul contDiff_const).contDiffAt.of_le (by simp))
      ((hcs.2.1.mul contDiff_const).contDiffAt.of_le (by simp))
    rw [hadd, iteratedDeriv_mul_const_field, iteratedDeriv_mul_const_field, hcs.2.2.1 j q.2, hcs.2.2.2 j q.2]

/-- Exact commutation `dxyRaw i j (cylProj N S ψ) = cylProj N S (dxyRaw i j ψ)` for ALL `i, j : ℕ`. -/
theorem dxyRaw_cylProj_finite {N : ℕ} (hN : 1 ≤ N) {lo hi R : ℝ} (hR : 0 ≤ R)
    {S : Set ℕ} (hS : ∀ n ∈ S, (n : ℝ) / N ≤ R) :
    ∀ (i j : ℕ) {ψ : ℝ × ℝ → ℝ}, IsCylTest (N : ℝ) lo hi ψ →
      ∀ q : ℝ × ℝ, dxyRaw i j (cylProj N S ψ) q = cylProj N S (dxyRaw i j ψ) q
  | 0, j, ψ, hψ, q => dxyRaw_zero_j_cylProj_finite hN hR hS j hψ q
  | i + 1, j, ψ, hψ, q => by
      have hproj_cd := (cylProj_finite_isCylTest hN hR hS hψ).1
      rw [dxyRaw_eq_deriv_x i j hproj_cd q]
      have h1 : (fun x => dxyRaw i j (cylProj N S ψ) (x, q.2)) =
          fun x => cylProj N S (dxyRaw i j ψ) (x, q.2) :=
        funext fun x => dxyRaw_cylProj_finite hN hR hS i j hψ (x, q.2)
      rw [h1]
      change dxRaw (cylProj N S (dxyRaw i j ψ)) q = _
      rw [dxRaw_cylProj_finite hN hR hS (isCylTest_dxyRaw i j hψ) q]
      have h2 : dxRaw (dxyRaw i j ψ) = dxyRaw (i + 1) j ψ :=
        funext fun p => (dxyRaw_eq_deriv_x i j hψ.1 p).symm
      rw [h2]

/-! ### 2. Self-adjointness, `L²` contraction, and unrestricted Bernstein on bounded masks -/

/-- Self-adjointness of `cylProj N S` on `cylMeas (N : ℝ) lo hi` for bounded masks `S`. -/
theorem cylProj_finite_selfAdj {N : ℕ} (hN : 1 ≤ N) {lo hi R : ℝ} (hlo : 0 < lo) (hR : 0 ≤ R)
    {S : Set ℕ} (hS : ∀ n ∈ S, (n : ℝ) / N ≤ R)
    {u ψ : ℝ × ℝ → ℝ}
    (hu_int : IntegrableOn u (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume)
    (hψ : IsCylTest (N : ℝ) lo hi ψ) :
    (∫ q, cylProj N S u q * ψ q ∂(cylMeas (N : ℝ) lo hi)) =
      ∫ q, u q * cylProj N S ψ q ∂(cylMeas (N : ℝ) lo hi) := by
  have h2πN : (0 : ℝ) ≤ 2 * π * N := by positivity
  have hmeas_eq : cylMeas (N : ℝ) lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  let F := (Finset.range (Nat.floor (R * N) + 1)).filter (· ∈ S)
  let term : ℕ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := fun n f q =>
    if n = 0 then cylMode0 N f q.2
    else cylModeC N f n q.2 * cos ((n : ℝ) * q.1 / N) + cylModeS N f n q.2 * sin ((n : ℝ) * q.1 / N)
  have hLHS_rew : (fun q => cylProj N S u q * ψ q) = fun q => ∑ n ∈ F, term n u q * ψ q := by
    ext q; rw [cylProj_eq_finset_sum hN hR hS u q, Finset.sum_mul]
  have hRHS_rew : (fun q => u q * cylProj N S ψ q) = fun q => ∑ n ∈ F, u q * term n ψ q := by
    ext q; rw [cylProj_eq_finset_sum hN hR hS ψ q, Finset.mul_sum]
  -- Fubini-integrability of `u` on slices
  have hu_prod : Integrable u (cylMeas (N : ℝ) lo hi) := by rw [hmeas_eq]; exact hu_int
  have hu_slices : ∀ᵐ y ∂(volume.restrict (symE lo hi)),
      Integrable (fun x => u (x, y)) (volume.restrict (Ioc (0 : ℝ) (2 * π * N))) :=
    hu_prod.prod_left_ae
  -- For any bounded continuous `w : ℝ → ℝ`, `∫ (∫_x u(x,y) w(x)) * ψ(x',y) w(x') dx' dy = ∫ u(x,y) w(x) * (∫_{x'} ψ(x',y) w(x')) dx dy`
  have hmode_symm : ∀ (w : ℝ → ℝ), Continuous w →
      Integrable (fun q : ℝ × ℝ => (∫ x in (0 : ℝ)..(2 * π * N), u (x, q.2) * w x) * (w q.1 * ψ q))
        (cylMeas (N : ℝ) lo hi) ∧
      Integrable (fun q : ℝ × ℝ => u q * (w q.1 * ∫ x in (0 : ℝ)..(2 * π * N), ψ (x, q.2) * w x))
        (cylMeas (N : ℝ) lo hi) ∧
      (∫ q : ℝ × ℝ, (∫ x in (0 : ℝ)..(2 * π * N), u (x, q.2) * w x) * (w q.1 * ψ q) ∂(cylMeas (N : ℝ) lo hi)) =
        ∫ q : ℝ × ℝ, u q * (w q.1 * ∫ x in (0 : ℝ)..(2 * π * N), ψ (x, q.2) * w x) ∂(cylMeas (N : ℝ) lo hi) := by
    intro w hw
    obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) (2 * π * N)) hw.continuousOn
    obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) hψ.1.continuous.continuousOn
    have hMw' : ∀ x ∈ Ioc (0 : ℝ) (2 * π * N), |w x| ≤ max Mw 0 := fun x hx => by
      have := (hMw x (Ioc_subset_Icc_self hx)).trans (le_max_left Mw 0); rwa [Real.norm_eq_abs] at this
    have hMψ' : ∀ q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi, |ψ q| ≤ max Mψ 0 := fun q hq => by
      have := (hMψ q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left Mψ 0); rwa [Real.norm_eq_abs] at this
    have huw_int : Integrable (fun q : ℝ × ℝ => u q * w q.1) (cylMeas (N : ℝ) lo hi) := by
      rw [hmeas_eq]
      refine (hu_int.norm.const_mul (max Mw 0)).mono'
        (hu_int.aestronglyMeasurable.mul (hw.comp continuous_fst).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max Mw 0)]
      exact mul_le_mul_of_nonneg_left (hMw' q.1 hq.1) (abs_nonneg _)
    have hIu_int : Integrable (fun y => ∫ x in (0 : ℝ)..(2 * π * N), u (x, y) * w x) (volume.restrict (symE lo hi)) := by
      simp_rw [intervalIntegral.integral_of_le h2πN]
      exact huw_int.integral_prod_right
    have hIψ_cont : Continuous (fun y => ∫ x in (0 : ℝ)..(2 * π * N), ψ (x, y) * w x) :=
      (contDiff_infty_integral_param_y h2πN hψ.1 hw).continuous
    have hLHS_int : Integrable (fun q : ℝ × ℝ => (∫ x in (0 : ℝ)..(2 * π * N), u (x, q.2) * w x) * (w q.1 * ψ q))
        (cylMeas (N : ℝ) lo hi) := by
      have hdom : Integrable (fun q : ℝ × ℝ => (max Mw 0 * max Mψ 0) * |∫ x in (0 : ℝ)..(2 * π * N), u (x, q.2) * w x|)
          (cylMeas (N : ℝ) lo hi) := by
        have h1 : Integrable (fun x : ℝ => (1 : ℝ)) (volume.restrict (Ioc (0 : ℝ) (2 * π * N))) :=
          integrable_const _
        exact (h1.mul_prod (hIu_int.abs.const_mul (max Mw 0 * max Mψ 0))).congr (Eventually.of_forall fun _ => by ring)
      have hmeas_Iu : AEStronglyMeasurable (fun q : ℝ × ℝ => ∫ x in (0 : ℝ)..(2 * π * N), u (x, q.2) * w x)
          (cylMeas (N : ℝ) lo hi) :=
        hIu_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      refine hdom.mono' (hmeas_Iu.mul ((hw.comp continuous_fst).mul hψ.1.continuous).aestronglyMeasurable) ?_
      rw [hmeas_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_comm (max Mw 0 * max Mψ 0)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hMw' q.1 hq.1) (hMψ' q hq) (abs_nonneg _) (le_max_right _ _)) (abs_nonneg _)
    have hRHS_int : Integrable (fun q : ℝ × ℝ => u q * (w q.1 * ∫ x in (0 : ℝ)..(2 * π * N), ψ (x, q.2) * w x))
        (cylMeas (N : ℝ) lo hi) := by
      obtain ⟨MI, hMI⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn hIψ_cont.continuousOn
      rw [hmeas_eq]
      refine (hu_int.norm.const_mul (max Mw 0 * max MI 0)).mono'
        (hu_int.aestronglyMeasurable.mul
          ((hw.comp continuous_fst).mul (hIψ_cont.comp continuous_snd)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, mul_comm (max Mw 0 * max MI 0)]
      have hIbd : |∫ x in (0 : ℝ)..(2 * π * N), ψ (x, q.2) * w x| ≤ max MI 0 := by
        have := (hMI q.2 hq.2).trans (le_max_left MI 0); rwa [Real.norm_eq_abs] at this
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hMw' q.1 hq.1) hIbd (abs_nonneg _) (le_max_right _ _)) (abs_nonneg _)
    refine ⟨hLHS_int, hRHS_int, ?_⟩
    dsimp only [cylMeas] at hLHS_int hRHS_int ⊢
    rw [integral_prod_symm _ hLHS_int, integral_prod_symm _ hRHS_int]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    have h1 : (∫ x in Ioc (0 : ℝ) (2 * π * N), (∫ t in (0 : ℝ)..(2 * π * N), u (t, y) * w t) * (w x * ψ (x, y))) =
        (∫ t in (0 : ℝ)..(2 * π * N), u (t, y) * w t) * ∫ x in (0 : ℝ)..(2 * π * N), ψ (x, y) * w x := by
      rw [integral_const_mul]
      congr 1
      rw [intervalIntegral.integral_of_le h2πN]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    have h2 : (∫ x in Ioc (0 : ℝ) (2 * π * N), u (x, y) * (w x * ∫ t in (0 : ℝ)..(2 * π * N), ψ (t, y) * w t)) =
        (∫ t in (0 : ℝ)..(2 * π * N), ψ (t, y) * w t) * ∫ x in (0 : ℝ)..(2 * π * N), u (x, y) * w x := by
      have hrew : (fun x => u (x, y) * (w x * ∫ t in (0 : ℝ)..(2 * π * N), ψ (t, y) * w t)) =
          fun x => (∫ t in (0 : ℝ)..(2 * π * N), ψ (t, y) * w t) * (u (x, y) * w x) := funext fun _ => by ring
      rw [hrew, integral_const_mul]
      congr 1
      exact (intervalIntegral.integral_of_le h2πN).symm
    rw [h1, h2, mul_comm]
  have hterm_eq : ∀ n ∈ F,
      Integrable (fun q => term n u q * ψ q) (cylMeas (N : ℝ) lo hi) ∧
      Integrable (fun q => u q * term n ψ q) (cylMeas (N : ℝ) lo hi) ∧
      (∫ q, term n u q * ψ q ∂(cylMeas (N : ℝ) lo hi)) =
        ∫ q, u q * term n ψ q ∂(cylMeas (N : ℝ) lo hi) := fun n _ => by
    by_cases hn : n = 0
    · obtain ⟨hi1, hi2, heq⟩ := hmode_symm (fun _ => (1 : ℝ)) continuous_const
      have hr1 : (fun q => term n u q * ψ q) =
          fun q => (2 * π * (N : ℝ))⁻¹ * ((∫ x in (0 : ℝ)..(2 * π * N), u (x, q.2) * 1) * (1 * ψ q)) := by
        ext q; simp [term, hn, cylMode0]; ring
      have hr2 : (fun q => u q * term n ψ q) =
          fun q => (2 * π * (N : ℝ))⁻¹ * (u q * (1 * ∫ x in (0 : ℝ)..(2 * π * N), ψ (x, q.2) * 1)) := by
        ext q; simp [term, hn, cylMode0]; ring
      rw [hr1, hr2]
      exact ⟨hi1.const_mul _, hi2.const_mul _, by rw [integral_const_mul, integral_const_mul, heq]⟩
    · obtain ⟨hc1, hc2, hceq⟩ := hmode_symm (fun x => cos ((n : ℝ) * x / N)) (by fun_prop)
      obtain ⟨hs1, hs2, hseq⟩ := hmode_symm (fun x => sin ((n : ℝ) * x / N)) (by fun_prop)
      have hr1 : (fun q => term n u q * ψ q) =
          fun q => (π * (N : ℝ))⁻¹ * ((∫ x in (0 : ℝ)..(2 * π * N), u (x, q.2) * cos ((n : ℝ) * x / N)) *
            (cos ((n : ℝ) * q.1 / N) * ψ q)) +
          (π * (N : ℝ))⁻¹ * ((∫ x in (0 : ℝ)..(2 * π * N), u (x, q.2) * sin ((n : ℝ) * x / N)) *
            (sin ((n : ℝ) * q.1 / N) * ψ q)) := by
        ext q; simp only [term, hn, ↓reduceIte, cylModeC, cylModeS]; ring
      have hr2 : (fun q => u q * term n ψ q) =
          fun q => (π * (N : ℝ))⁻¹ * (u q * (cos ((n : ℝ) * q.1 / N) *
            ∫ x in (0 : ℝ)..(2 * π * N), ψ (x, q.2) * cos ((n : ℝ) * x / N))) +
          (π * (N : ℝ))⁻¹ * (u q * (sin ((n : ℝ) * q.1 / N) *
            ∫ x in (0 : ℝ)..(2 * π * N), ψ (x, q.2) * sin ((n : ℝ) * x / N))) := by
        ext q; simp only [term, hn, ↓reduceIte, cylModeC, cylModeS]; ring
      rw [hr1, hr2]
      refine ⟨(hc1.const_mul _).add (hs1.const_mul _), (hc2.const_mul _).add (hs2.const_mul _), ?_⟩
      rw [integral_add (hc1.const_mul _) (hs1.const_mul _), integral_add (hc2.const_mul _) (hs2.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, hceq, hseq]
  have hint_sum : ∀ (s : Finset ℕ) (G : ℕ → ℝ × ℝ → ℝ),
      (∀ n ∈ s, Integrable (G n) (cylMeas (N : ℝ) lo hi)) →
      Integrable (fun q => ∑ n ∈ s, G n q) (cylMeas (N : ℝ) lo hi) ∧
      (∫ q, ∑ n ∈ s, G n q ∂(cylMeas (N : ℝ) lo hi)) = ∑ n ∈ s, ∫ q, G n q ∂(cylMeas (N : ℝ) lo hi) := by
    intro s G hG
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp, by simp⟩
    | @insert a s ha ih =>
      have hih := ih fun n hn => hG n (Finset.mem_insert_of_mem hn)
      have ha_int := hG a (Finset.mem_insert_self _ _)
      have hrew : (fun q => ∑ n ∈ insert a s, G n q) = fun q => G a q + ∑ n ∈ s, G n q :=
        funext fun q => Finset.sum_insert ha
      rw [hrew, Finset.sum_insert ha]
      exact ⟨ha_int.add hih.1, by rw [integral_add ha_int hih.1, hih.2]⟩
  rw [hLHS_rew, hRHS_rew,
    (hint_sum F _ (fun n hn => (hterm_eq n hn).1)).2,
    (hint_sum F _ (fun n hn => (hterm_eq n hn).2.1)).2]
  exact Finset.sum_congr rfl fun n hn => (hterm_eq n hn).2.2

/-- Horizontal slice Bessel's inequality including the zero mode `n = 0`. -/
private lemma bessel_trig_with_zero {N : ℕ} (hN : 1 ≤ N) (Ap : Finset ℕ) (hAp : ∀ n ∈ Ap, 1 ≤ n)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (2 * π * N) * ((2 * π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), g x) ^ 2 +
    (π * N) * ∑ n ∈ Ap,
      (((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), g x * cos (n * x / N)) ^ 2 +
       ((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), g x * sin (n * x / N)) ^ 2) ≤
    ∫ x in (0 : ℝ)..(2 * π * N), g x ^ 2 := by
  have h2πN : (0 : ℝ) < 2 * π * N := by positivity
  set c0 : ℝ := (2 * π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), g x
  have hg_sub_memLp : MemLp (fun x => g x - c0) 2 (volume.restrict (Ioc 0 (2 * π * N))) := by
    have hc : Continuous (fun x => g x - c0) := hg.sub continuous_const
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 (2 * π * N)) hc.continuousOn
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π * N))) := ⟨by simp [Real.volume_Ioc]⟩
    refine MemLp.of_bound hc.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hM x (Ioc_subset_Icc_self hx)
  have hbess := bessel_trig N hN Ap hAp (fun x => g x - c0) hg_sub_memLp
  have hcos_eq : ∀ n ∈ Ap, (∫ x in (0 : ℝ)..(2 * π * N), (g x - c0) * cos (n * x / N)) =
      ∫ x in (0 : ℝ)..(2 * π * N), g x * cos (n * x / N) := fun n hn => by
    have hrew : (fun x => (g x - c0) * cos (n * x / N)) =
        fun x => g x * cos (n * x / N) - c0 * cos (n * x / N) := funext fun _ => by ring
    have hc1 : Continuous (fun x => g x * cos ((n : ℝ) * x / N)) := hg.mul (by fun_prop)
    have hc2 : Continuous (fun x => c0 * cos ((n : ℝ) * x / N)) := continuous_const.mul (by fun_prop)
    rw [hrew, intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    have h0 : (∫ x in (0 : ℝ)..(2 * π * N), cos (n * x / N)) = 0 := by
      have hn1 := hAp n hn; simpa using integral_cos_int_div N hN (n : ℤ) (by omega)
    rw [h0, mul_zero, sub_zero]
  have hsin_eq : ∀ n ∈ Ap, (∫ x in (0 : ℝ)..(2 * π * N), (g x - c0) * sin (n * x / N)) =
      ∫ x in (0 : ℝ)..(2 * π * N), g x * sin (n * x / N) := fun n hn => by
    have hrew : (fun x => (g x - c0) * sin (n * x / N)) =
        fun x => g x * sin (n * x / N) - c0 * sin (n * x / N) := funext fun _ => by ring
    have hc1 : Continuous (fun x => g x * sin ((n : ℝ) * x / N)) := hg.mul (by fun_prop)
    have hc2 : Continuous (fun x => c0 * sin ((n : ℝ) * x / N)) := continuous_const.mul (by fun_prop)
    rw [hrew, intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    have h0 : (∫ x in (0 : ℝ)..(2 * π * N), sin (n * x / N)) = 0 := by
      simpa using integral_sin_int_div N hN (n : ℤ)
    rw [h0, mul_zero, sub_zero]
  have hsum_eq : (∑ n ∈ Ap,
      (((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), (g x - c0) * cos (n * x / N)) ^ 2 +
       ((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), (g x - c0) * sin (n * x / N)) ^ 2)) =
      ∑ n ∈ Ap,
      (((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), g x * cos (n * x / N)) ^ 2 +
       ((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), g x * sin (n * x / N)) ^ 2) :=
    Finset.sum_congr rfl fun n hn => by rw [hcos_eq n hn, hsin_eq n hn]
  have hrhs : (∫ x in (0 : ℝ)..(2 * π * N), (g x - c0) ^ 2) =
      (∫ x in (0 : ℝ)..(2 * π * N), g x ^ 2) - (2 * π * N) * c0 ^ 2 := by
    have hrew : (fun x => (g x - c0) ^ 2) = fun x => (g x ^ 2 - (2 * c0) * g x) + c0 ^ 2 :=
      funext fun _ => by ring
    have hcg2 : Continuous (fun x => g x ^ 2) := hg.pow 2
    have hcg1 : Continuous (fun x => (2 * c0) * g x) := continuous_const.mul hg
    have hcsub : Continuous (fun x => g x ^ 2 - (2 * c0) * g x) := hcg2.sub hcg1
    rw [hrew, intervalIntegral.integral_add (hcsub.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hcg2.intervalIntegrable _ _) (hcg1.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hmean : (∫ x in (0 : ℝ)..(2 * π * N), g x) = (2 * π * N) * c0 := by
      dsimp only [c0]; field_simp
    rw [hmean]; ring
  rw [hsum_eq, hrhs] at hbess; linarith

/-- Explicit trigonometric polynomial formula for `dxyRaw r 0 (cylProj N S ψ)`. -/
private lemma dxyRaw_x_cylProj_finite_form {N : ℕ} (hN : 1 ≤ N) {lo hi R : ℝ} (hR : 0 ≤ R)
    {S : Set ℕ} (hS : ∀ n ∈ S, (n : ℝ) / N ≤ R)
    {ψ : ℝ × ℝ → ℝ} (hψ : IsCylTest (N : ℝ) lo hi ψ) (y : ℝ) :
    ∀ r : ℕ, ∀ x : ℝ,
      let F := (Finset.range (Nat.floor (R * N) + 1)).filter (· ∈ S)
      let Ap := F.filter (fun n => 1 ≤ n)
      dxyRaw r 0 (cylProj N S ψ) (x, y) =
        (if r = 0 ∧ 0 ∈ F then cylMode0 N ψ y else 0) +
        ∑ n ∈ Ap, ((trigDerivPair ((n : ℝ) / N) r (cylModeC N ψ n y, cylModeS N ψ n y)).1 * cos ((n : ℝ) * x / N) +
                   (trigDerivPair ((n : ℝ) / N) r (cylModeC N ψ n y, cylModeS N ψ n y)).2 * sin ((n : ℝ) * x / N)) := by
  have hproj_test := cylProj_finite_isCylTest hN hR hS hψ
  let F := (Finset.range (Nat.floor (R * N) + 1)).filter (· ∈ S)
  let Ap := F.filter (fun n => 1 ≤ n)
  have hAp : ∀ n ∈ Ap, 1 ≤ n := fun n hn => (Finset.mem_filter.1 hn).2
  intro r; induction r with
  | zero =>
    intro x
    change dxyRaw 0 0 (cylProj N S ψ) (x, y) =
      (if (0 : ℕ) = 0 ∧ 0 ∈ F then cylMode0 N ψ y else 0) +
      ∑ n ∈ Ap, ((trigDerivPair ((n : ℝ) / N) 0 (cylModeC N ψ n y, cylModeS N ψ n y)).1 * cos ((n : ℝ) * x / N) +
                 (trigDerivPair ((n : ℝ) / N) 0 (cylModeC N ψ n y, cylModeS N ψ n y)).2 * sin ((n : ℝ) * x / N))
    rw [dxyRaw_zero_zero, cylProj_eq_finset_sum hN hR hS ψ (x, y)]
    have hsplit : F = (if 0 ∈ F then {0} else ∅) ∪ Ap := by
      ext n; simp only [Ap, Finset.mem_union, Finset.mem_filter]
      by_cases h0 : 0 ∈ F
      · simp only [h0, ↓reduceIte, Finset.mem_singleton]
        constructor
        · intro hn; by_cases hn0 : n = 0
          · exact Or.inl hn0
          · exact Or.inr ⟨hn, by omega⟩
        · rintro (rfl | ⟨hn, _⟩); exact h0; exact hn
      · simp only [h0, ↓reduceIte, Finset.notMem_empty, false_or]
        constructor
        · intro hn; refine ⟨hn, ?_⟩; by_contra hlt; have : n = 0 := by omega
          subst this; exact h0 hn
        · exact fun h => h.1
    have hdisj : Disjoint (if 0 ∈ F then ({0} : Finset ℕ) else ∅) Ap := by
      rw [Finset.disjoint_left]; intro n hn1 hn2
      by_cases h0 : 0 ∈ F
      · simp only [h0, ↓reduceIte, Finset.mem_singleton] at hn1; subst hn1
        exact absurd (hAp 0 hn2) (by omega)
      · simp only [h0, ↓reduceIte, Finset.notMem_empty] at hn1
    change (∑ n ∈ F, _) = _
    rw [hsplit, Finset.sum_union hdisj]
    have hAp0 : 0 ∉ Ap := fun h => absurd (hAp 0 h) (by omega)
    congr 1
    · by_cases h0 : 0 ∈ F <;> simp [h0, hAp0]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := hAp n hn; omega
      simp [hn0, trigDerivPair]
  | succ r ih =>
    intro x
    dsimp only
    rw [dxyRaw_eq_deriv_x r 0 hproj_test.1 (x, y)]
    have hfun : (fun t => dxyRaw r 0 (cylProj N S ψ) (t, y)) = fun t =>
        (if r = 0 ∧ 0 ∈ F then cylMode0 N ψ y else 0) +
        ∑ n ∈ Ap, ((trigDerivPair ((n : ℝ) / N) r (cylModeC N ψ n y, cylModeS N ψ n y)).1 * cos ((n : ℝ) * t / N) +
                   (trigDerivPair ((n : ℝ) / N) r (cylModeC N ψ n y, cylModeS N ψ n y)).2 * sin ((n : ℝ) * t / N)) :=
      funext ih
    have hhd : HasDerivAt (fun t => dxyRaw r 0 (cylProj N S ψ) (t, y))
        (0 + ∑ n ∈ Ap,
          ((trigDerivPair ((n : ℝ) / N) (r + 1) (cylModeC N ψ n y, cylModeS N ψ n y)).1 * cos ((n : ℝ) * x / N) +
           (trigDerivPair ((n : ℝ) / N) (r + 1) (cylModeC N ψ n y, cylModeS N ψ n y)).2 * sin ((n : ℝ) * x / N))) x := by
      rw [hfun]
      refine (hasDerivAt_const x _).fun_add ?_
      refine HasDerivAt.fun_sum fun n _ => ?_
      have hcomm : ∀ (κ : ℝ) (j : ℕ) (a b : ℝ),
          (((κ * (trigDerivPair κ j (a, b)).2), -(κ * (trigDerivPair κ j (a, b)).1)) : ℝ × ℝ) =
            trigDerivPair κ (j + 1) (a, b) := by
        intro κ j; induction j with
        | zero => intro a b; rfl
        | succ j ihj => intro a b; exact ihj (κ * b) (-(κ * a))
      have harg : HasDerivAt (fun t : ℝ => (n : ℝ) * t / (N : ℝ)) ((n : ℝ) / N) x := by
        simpa using ((hasDerivAt_id x).const_mul (n : ℝ)).div_const (N : ℝ)
      set p := trigDerivPair ((n : ℝ) / N) r (cylModeC N ψ n y, cylModeS N ψ n y)
      have h1 := ((Real.hasDerivAt_cos _).comp x harg).const_mul p.1
      have h2 := ((Real.hasDerivAt_sin _).comp x harg).const_mul p.2
      have h12 : HasDerivAt (fun t => p.1 * cos ((n : ℝ) * t / N) + p.2 * sin ((n : ℝ) * t / N))
          (p.1 * (-sin ((n : ℝ) * x / N) * ((n : ℝ) / N)) + p.2 * (cos ((n : ℝ) * x / N) * ((n : ℝ) / N))) x := by
        simpa [Function.comp_def] using h1.fun_add h2
      have hEq := hcomm ((n : ℝ) / N) r (cylModeC N ψ n y) (cylModeS N ψ n y)
      have hc1 : (trigDerivPair ((n : ℝ) / N) (r + 1) (cylModeC N ψ n y, cylModeS N ψ n y)).1 =
          ((n : ℝ) / N) * p.2 := by rw [← hEq]
      have hc2 : (trigDerivPair ((n : ℝ) / N) (r + 1) (cylModeC N ψ n y, cylModeS N ψ n y)).2 =
          -(((n : ℝ) / N) * p.1) := by rw [← hEq]
      rw [hc1, hc2]; convert h12 using 1; ring
    rw [hhd.deriv]; simp; rfl

/-- Horizontal slice `L²` Bernstein bound on `[0, 2πN]` at fixed `y`. -/
private lemma cylProj_finite_dxy_x_L2_slice {N : ℕ} (hN : 1 ≤ N) {lo hi R : ℝ} (hR : 0 ≤ R)
    {S : Set ℕ} (hS : ∀ n ∈ S, (n : ℝ) / N ≤ R)
    (k : ℕ) {ψ : ℝ × ℝ → ℝ} (hψ : IsCylTest (N : ℝ) lo hi ψ) (y : ℝ) :
    (∫ x in (0 : ℝ)..(2 * π * N), dxyRaw k 0 (cylProj N S ψ) (x, y) ^ 2) ≤
      R ^ (2 * k) * ∫ x in (0 : ℝ)..(2 * π * N), ψ (x, y) ^ 2 := by
  have hπN : (0 : ℝ) < π * N := by positivity
  let F := (Finset.range (Nat.floor (R * N) + 1)).filter (· ∈ S)
  let Ap := F.filter (fun n => 1 ≤ n)
  have hAp : ∀ n ∈ Ap, 1 ≤ n := fun n hn => (Finset.mem_filter.1 hn).2
  have hdx_form := dxyRaw_x_cylProj_finite_form hN hR hS hψ y
  have hnorm_pair : ∀ (κ : ℝ) (r : ℕ) (a b : ℝ),
      (trigDerivPair κ r (a, b)).1 ^ 2 + (trigDerivPair κ r (a, b)).2 ^ 2 =
        κ ^ (2 * r) * (a ^ 2 + b ^ 2) := by
    intro κ r; induction r with
    | zero => intro a b; simp [trigDerivPair]
    | succ r ihr =>
      intro a b
      rw [trigDerivPair, ihr (κ * b) (-(κ * a))]
      have hp : κ ^ (2 * (r + 1)) = κ ^ (2 * r) * κ ^ 2 := by rw [mul_add, pow_add]
      rw [hp]; ring
  have hψy_cont : Continuous (fun x => ψ (x, y)) := hψ.1.continuous.comp (continuous_id.prodMk continuous_const)
  have hbess := bessel_trig_with_zero hN Ap hAp hψy_cont
  cases k with
  | zero =>
    simp only [mul_zero, pow_zero, one_mul]
    let c0 := if (0 : ℕ) = 0 ∧ 0 ∈ F then cylMode0 N ψ y else 0
    let Sx : ℝ → ℝ := fun x => ∑ n ∈ Ap, (cylModeC N ψ n y * cos ((n : ℝ) * x / N) +
      cylModeS N ψ n y * sin ((n : ℝ) * x / N))
    have hSx_cont : Continuous Sx := by dsimp [Sx]; fun_prop
    have hcross0 : (∫ x in (0 : ℝ)..(2 * π * N), Sx x) = 0 := by
      have hint_fsum : ∀ (s : Finset ℕ) (G : ℕ → ℝ → ℝ),
          (∀ n ∈ s, Continuous (G n)) →
          Continuous (fun x => ∑ n ∈ s, G n x) ∧
          (∫ x in (0 : ℝ)..(2 * π * N), ∑ n ∈ s, G n x) = ∑ n ∈ s, ∫ x in (0 : ℝ)..(2 * π * N), G n x := by
        intro s G hG
        induction s using Finset.induction_on with
        | empty => exact ⟨by simpa using continuous_const, by simp⟩
        | @insert a s ha ih =>
          have hih := ih fun n hn => hG n (Finset.mem_insert_of_mem hn)
          have hca := hG a (Finset.mem_insert_self _ _)
          have hrew : (fun x => ∑ n ∈ insert a s, G n x) = fun x => G a x + ∑ n ∈ s, G n x :=
            funext fun x => Finset.sum_insert ha
          rw [hrew, Finset.sum_insert ha]
          exact ⟨hca.add hih.1, by
            rw [intervalIntegral.integral_add (hca.intervalIntegrable _ _) (hih.1.intervalIntegrable _ _), hih.2]⟩
      dsimp only [Sx]
      rw [(hint_fsum Ap (fun n x => cylModeC N ψ n y * cos ((n : ℝ) * x / N) +
          cylModeS N ψ n y * sin ((n : ℝ) * x / N))
        fun n _ => (continuous_const.mul (by fun_prop)).add (continuous_const.mul (by fun_prop))).2]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hc1 : Continuous (fun x => cylModeC N ψ n y * cos ((n : ℝ) * x / N)) := continuous_const.mul (by fun_prop)
      have hc2 : Continuous (fun x => cylModeS N ψ n y * sin ((n : ℝ) * x / N)) := continuous_const.mul (by fun_prop)
      rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hc0 : (∫ x in (0 : ℝ)..(2 * π * N), cos ((n : ℝ) * x / N)) = 0 := by
        have := hAp n hn; simpa using integral_cos_int_div N hN (n : ℤ) (by omega)
      have hs0 : (∫ x in (0 : ℝ)..(2 * π * N), sin ((n : ℝ) * x / N)) = 0 := by
        simpa using integral_sin_int_div N hN (n : ℤ)
      rw [hc0, hs0]; ring
    have hexp : (∫ x in (0 : ℝ)..(2 * π * N), (c0 + Sx x) ^ 2) =
        (2 * π * N) * c0 ^ 2 + π * N * ∑ n ∈ Ap, (cylModeC N ψ n y ^ 2 + cylModeS N ψ n y ^ 2) := by
      have hrew : (fun x => (c0 + Sx x) ^ 2) = fun x => (c0 ^ 2 + (2 * c0) * Sx x) + Sx x ^ 2 :=
        funext fun _ => by ring
      have hc1 : Continuous (fun _ : ℝ => c0 ^ 2) := continuous_const
      have hc2 : Continuous (fun x => (2 * c0) * Sx x) := continuous_const.mul hSx_cont
      have hc12 : Continuous (fun x => c0 ^ 2 + (2 * c0) * Sx x) := hc1.add hc2
      have hc3 : Continuous (fun x => Sx x ^ 2) := hSx_cont.pow 2
      rw [hrew, intervalIntegral.integral_add (hc12.intervalIntegrable _ _) (hc3.intervalIntegrable _ _),
        intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        intervalIntegral.integral_const_mul, hcross0, mul_zero, add_zero,
        integral_sq_trigSum N hN Ap hAp (fun n => cylModeC N ψ n y) (fun n => cylModeS N ψ n y)]
    have htr0 : (∫ x in (0 : ℝ)..(2 * π * N), dxyRaw 0 0 (cylProj N S ψ) (x, y) ^ 2) =
        (∫ x in (0 : ℝ)..(2 * π * N), (c0 + Sx x) ^ 2) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [hdx_form 0 x]; dsimp only [c0, Sx, trigDerivPair]
    rw [htr0, hexp]
    have hc0_le : (2 * π * N) * c0 ^ 2 ≤ (2 * π * N) * cylMode0 N ψ y ^ 2 := by
      dsimp only [c0]; by_cases h0 : 0 ∈ F
      · simp only [h0, and_self, ↓reduceIte, le_rfl]
      · simp only [h0, and_false, ↓reduceIte, zero_pow two_ne_zero, mul_zero]; positivity
    have hbess' : (2 * π * N) * cylMode0 N ψ y ^ 2 +
        π * N * ∑ n ∈ Ap, (cylModeC N ψ n y ^ 2 + cylModeS N ψ n y ^ 2) ≤
        ∫ x in (0 : ℝ)..(2 * π * N), ψ (x, y) ^ 2 := hbess
    linarith
  | succ k' =>
    have hrew_k : ∀ x, dxyRaw (k' + 1) 0 (cylProj N S ψ) (x, y) ^ 2 =
        (∑ n ∈ Ap, ((trigDerivPair ((n : ℝ) / N) (k' + 1) (cylModeC N ψ n y, cylModeS N ψ n y)).1 * cos ((n : ℝ) * x / N) +
                    (trigDerivPair ((n : ℝ) / N) (k' + 1) (cylModeC N ψ n y, cylModeS N ψ n y)).2 * sin ((n : ℝ) * x / N))) ^ 2 := fun x => by
      rw [hdx_form (k' + 1) x]; simp; rfl
    simp_rw [hrew_k]
    rw [integral_sq_trigSum N hN Ap hAp
      (fun n => (trigDerivPair ((n : ℝ) / N) (k' + 1) (cylModeC N ψ n y, cylModeS N ψ n y)).1)
      (fun n => (trigDerivPair ((n : ℝ) / N) (k' + 1) (cylModeC N ψ n y, cylModeS N ψ n y)).2)]
    simp_rw [hnorm_pair]
    have hsum_le : (∑ n ∈ Ap, ((n : ℝ) / N) ^ (2 * (k' + 1)) * (cylModeC N ψ n y ^ 2 + cylModeS N ψ n y ^ 2)) ≤
        R ^ (2 * (k' + 1)) * ∑ n ∈ Ap, (cylModeC N ψ n y ^ 2 + cylModeS N ψ n y ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hnS : n ∈ S := (Finset.mem_filter.1 (Finset.mem_filter.1 hn).1).2
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hS n hnS) _) (by positivity)
    have hpos0 : 0 ≤ (2 * π * N) * ((2 * π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), ψ (x, y)) ^ 2 := by positivity
    have hsum_bess : π * N * ∑ n ∈ Ap, (cylModeC N ψ n y ^ 2 + cylModeS N ψ n y ^ 2) ≤
        ∫ x in (0 : ℝ)..(2 * π * N), ψ (x, y) ^ 2 := by
      have : (∑ n ∈ Ap, (cylModeC N ψ n y ^ 2 + cylModeS N ψ n y ^ 2)) =
          ∑ n ∈ Ap, (((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), ψ (x, y) * cos (n * x / N)) ^ 2 +
            ((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), ψ (x, y) * sin (n * x / N)) ^ 2) := rfl
      rw [this]; linarith
    calc π * N * ∑ n ∈ Ap, ((n : ℝ) / N) ^ (2 * (k' + 1)) * (cylModeC N ψ n y ^ 2 + cylModeS N ψ n y ^ 2)
        ≤ π * N * (R ^ (2 * (k' + 1)) * ∑ n ∈ Ap, (cylModeC N ψ n y ^ 2 + cylModeS N ψ n y ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le hπN.le
      _ = R ^ (2 * (k' + 1)) * (π * N * ∑ n ∈ Ap, (cylModeC N ψ n y ^ 2 + cylModeS N ψ n y ^ 2)) := by ring
      _ ≤ R ^ (2 * (k' + 1)) * ∫ x in (0 : ℝ)..(2 * π * N), ψ (x, y) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_bess (by positivity)

/-- `L²` contraction and horizontal Bernstein inequality on `IsCylTest (N : ℝ) lo hi` for bounded masks `S`
and ANY `k : ℕ`: `∫ (dxyRaw k 0 (cylProj N S ψ))² ≤ R^(2k) * ∫ ψ²`. -/
theorem cylProj_finite_dxy_x_L2_le {N : ℕ} (hN : 1 ≤ N) {lo hi R : ℝ} (hlo : 0 < lo) (hR : 0 ≤ R)
    {S : Set ℕ} (hS : ∀ n ∈ S, (n : ℝ) / N ≤ R)
    (k : ℕ) {ψ : ℝ × ℝ → ℝ} (hψ : IsCylTest (N : ℝ) lo hi ψ) :
    (∫ q, dxyRaw k 0 (cylProj N S ψ) q ^ 2 ∂(cylMeas (N : ℝ) lo hi)) ≤
      R ^ (2 * k) * ∫ q, ψ q ^ 2 ∂(cylMeas (N : ℝ) lo hi) := by
  have h2πN : (0 : ℝ) ≤ 2 * π * N := by positivity
  have hproj_test := cylProj_finite_isCylTest hN hR hS hψ
  have hd_test := isCylTest_dxyRaw k 0 hproj_test
  have hLHS_int : Integrable (fun q => dxyRaw k 0 (cylProj N S ψ) q ^ 2) (cylMeas (N : ℝ) lo hi) :=
    (memLp_two_iff_integrable_sq (isCylTest_memLp hlo hd_test).aestronglyMeasurable).1 (isCylTest_memLp hlo hd_test)
  have hRHS_int : Integrable (fun q => ψ q ^ 2) (cylMeas (N : ℝ) lo hi) :=
    (memLp_two_iff_integrable_sq (isCylTest_memLp hlo hψ).aestronglyMeasurable).1 (isCylTest_memLp hlo hψ)
  dsimp only [cylMeas] at hLHS_int hRHS_int ⊢
  rw [integral_prod_symm _ hLHS_int, integral_prod_symm _ hRHS_int, ← integral_const_mul]
  refine integral_mono (hLHS_int.integral_prod_right) (hRHS_int.integral_prod_right.const_mul _) fun y => ?_
  rw [← intervalIntegral.integral_of_le h2πN, ← intervalIntegral.integral_of_le h2πN]
  exact cylProj_finite_dxy_x_L2_slice hN hR hS k hψ y

/-- **Unrestricted Bernstein bound on bounded masks `S`** (all `i, j, d : ℕ`, no `ContinuousOn` or `1 ≤ i` needed!). -/
theorem weakL2Raw_cylProj_finite_bernstein {N : ℕ} (hN : 1 ≤ N) {lo hi R A : ℝ}
    (hlo : 0 < lo) (hR : 0 ≤ R) (hA : 0 ≤ A)
    {S : Set ℕ} (hS : ∀ n ∈ S, (n : ℝ) / N ≤ R)
    {u : ℝ × ℝ → ℝ} (hu_int : IntegrableOn u (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume)
    {i j : ℕ} (d : ℕ) (hu : weakL2Raw (N : ℝ) lo hi i j u ≤ ENNReal.ofReal A) :
    weakL2Raw (N : ℝ) lo hi (i + d) j (cylProj N S u) ≤ ENNReal.ofReal (R ^ d * A) := by
  refine iSup_le fun ⟨ψ, hψ_test, hψ_L2⟩ => ENNReal.ofReal_le_ofReal ?_
  have hd_test := isCylTest_dxyRaw (i + d) j hψ_test
  rw [cylProj_finite_selfAdj hN hlo hR hS hu_int hd_test]
  let φ : ℝ × ℝ → ℝ := dxyRaw d 0 (cylProj N S ψ)
  have hφ_test : IsCylTest (N : ℝ) lo hi φ := isCylTest_dxyRaw d 0 (cylProj_finite_isCylTest hN hR hS hψ_test)
  have hcomm : ∀ q, cylProj N S (dxyRaw (i + d) j ψ) q = dxyRaw i j φ q := fun q => by
    rw [← dxyRaw_cylProj_finite hN hR hS (i + d) j hψ_test q]
    have hcomp : ∀ r : ℕ, ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f →
        ∀ p, dxyRaw (r + d) j f p = dxyRaw r j (dxyRaw d 0 f) p := by
      intro r; induction r with
      | zero =>
        intro f hf p
        rw [zero_add]
        -- `dxyRaw d j f = dxyRaw 0 j (dxyRaw d 0 f)` by induction on `j`!
        have hbyj : ∀ j' : ℕ, ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g →
            ∀ x, dxyRaw d j' g x = dxyRaw 0 j' (dxyRaw d 0 g) x := by
          intro j'; induction j' with
          | zero => intro g _ x; rw [dxyRaw_zero_zero]
          | succ j' ihj =>
            intro g hg x
            rw [dxyRaw_eq_deriv_y d j' hg x, dxyRaw_eq_deriv_y 0 j' (contDiff_dxyRaw d 0 hg) x]
            congr 1; ext t; exact ihj g hg (x.1, t)
        exact hbyj j f hf p
      | succ r ihr =>
        intro f hf p
        have heq : (r + 1) + d = (r + d) + 1 := by omega
        rw [heq, dxyRaw_eq_deriv_x (r + d) j hf p, dxyRaw_eq_deriv_x r j (contDiff_dxyRaw d 0 hf) p]
        congr 1; ext t; exact ihr f hf (t, p.2)
    exact hcomp i (cylProj N S ψ) (cylProj_finite_isCylTest hN hR hS hψ_test).1 q
  simp_rw [hcomm]
  have hφ_lp := isCylTest_memLp hlo hφ_test
  have hbd := abs_integral_dxyRaw_le_of_weakL2Raw hA hu hφ_test
    ((memLp_two_iff_integrable_sq hφ_lp.aestronglyMeasurable).1 hφ_lp)
  have hL2 := cylProj_finite_dxy_x_L2_le hN hlo hR hS d hψ_test
  have hsq : ∫ q, φ q ^ 2 ∂(cylMeas (N : ℝ) lo hi) ≤ (R ^ d) ^ 2 := by
    calc ∫ q, φ q ^ 2 ∂(cylMeas (N : ℝ) lo hi)
        ≤ R ^ (2 * d) * ∫ q, ψ q ^ 2 ∂(cylMeas (N : ℝ) lo hi) := hL2
      _ ≤ R ^ (2 * d) * 1 := mul_le_mul_of_nonneg_left hψ_L2 (by positivity)
      _ = (R ^ d) ^ 2 := by rw [mul_one, mul_comm 2 d, pow_mul]
  have hsqrt : √(∫ q, φ q ^ 2 ∂(cylMeas (N : ℝ) lo hi)) ≤ R ^ d :=
    (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by positivity)])
  calc |∫ q, u q * dxyRaw i j φ q ∂(cylMeas (N : ℝ) lo hi)|
      ≤ A * √(∫ q, φ q ^ 2 ∂(cylMeas (N : ℝ) lo hi)) := hbd
    _ ≤ A * R ^ d := mul_le_mul_of_nonneg_left hsqrt hA
    _ = R ^ d * A := mul_comm _ _

/-- Continuity and `HmLeRaw` preservation of `cylProj N S` for bounded masks `S`. -/
lemma cylProj_finite_cont_and_hm {N : ℕ} (hN : 1 ≤ N) {lo hi R A : ℝ}
    (hlo : 0 < lo) (hR : 0 ≤ R) (hA : 0 ≤ A)
    {S : Set ℕ} (hS : ∀ n ∈ S, (n : ℝ) / N ≤ R) {m : ℕ}
    {f : ℝ × ℝ → ℝ} (hf_cont : ContinuousOn f (univ ×ˢ symE lo hi))
    (hf_hm : HmLeRaw (N : ℝ) lo hi m f A) :
    ContinuousOn (cylProj N S f) (univ ×ˢ symE lo hi) ∧
    HmLeRaw (N : ℝ) lo hi m (cylProj N S f) (((m + 1 : ℕ) : ℝ) * A) := by
  have hsum : cylProj N S f = fun q =>
      ∑ n ∈ (Finset.range (Nat.floor (R * N) + 1)).filter (· ∈ S),
        (if n = 0 then cylMode0 N f q.2
         else cylModeC N f n q.2 * cos ((n : ℝ) * q.1 / N) +
              cylModeS N f n q.2 * sin ((n : ℝ) * q.1 / N)) :=
    funext (cylProj_eq_finset_sum hN hR hS f)
  have hcont : ContinuousOn (cylProj N S f) (univ ×ˢ symE lo hi) := by
    rw [hsum]
    have hcsum : ∀ (s : Finset ℕ) (G : ℕ → ℝ × ℝ → ℝ),
        (∀ n ∈ s, ContinuousOn (G n) (univ ×ˢ symE lo hi)) →
        ContinuousOn (fun q => ∑ n ∈ s, G n q) (univ ×ˢ symE lo hi) := by
      intro s G hG
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert a s ha ih =>
        have hrew : (fun q => ∑ n ∈ insert a s, G n q) = fun q => G a q + ∑ n ∈ s, G n q :=
          funext fun q => Finset.sum_insert ha
        rw [hrew]
        exact (hG a (Finset.mem_insert_self _ _)).add (ih fun n hn => hG n (Finset.mem_insert_of_mem hn))
    refine hcsum _ _ fun n _ => ?_
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]
      exact (continuousOn_cylMode0 hf_cont).comp continuous_snd.continuousOn fun q hq => hq.2
    · simp only [hn, ↓reduceIte]
      have harg : Continuous (fun q : ℝ × ℝ => (n : ℝ) * q.1 / (N : ℝ)) := by fun_prop
      have hCc : ContinuousOn (fun q : ℝ × ℝ => cylModeC N f n q.2) (univ ×ˢ symE lo hi) :=
        (continuousOn_cylModeC hf_cont n).comp continuous_snd.continuousOn fun q hq => hq.2
      have hSc : ContinuousOn (fun q : ℝ × ℝ => cylModeS N f n q.2) (univ ×ˢ symE lo hi) :=
        (continuousOn_cylModeS hf_cont n).comp continuous_snd.continuousOn fun q hq => hq.2
      exact (hCc.mul (Real.continuous_cos.comp harg).continuousOn).add
        (hSc.mul (Real.continuous_sin.comp harg).continuousOn)
  have hf_int : IntegrableOn f (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
    ((hf_cont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hp_int : Integrable (cylProj N S f) (cylMeas (N : ℝ) lo hi) := by
    rw [cylMeas, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((hcont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  refine ⟨hcont, hmLeRaw_of_forall_weakL2Raw hA hp_int fun i j hij => ?_⟩
  simpa using weakL2Raw_cylProj_finite_bernstein hN hlo hR hA hS hf_int 0
    (weakL2Raw_le_of_hmLeRaw hA hij hf_hm)

/-! ### 3. Exact `∂_y^m (h * ∂_x f)` IBP identity for smooth `h` and `f ∈ C¹ ∩ H^m` -/

/-- For smooth `PerXRaw N` `u` and `φ : IsCylTest N lo hi`, and `f` having weak derivatives `(0, k)`
and `(1, k)`, one horizontal integration by parts yields:
`∫ (u * wf 0 k) * dxRaw φ + ∫ (dxRaw u * wf 0 k) * φ = - ∫ (u * wf 1 k) * φ`. -/
private lemma hasWeakDxy_x_comm_step {N lo hi : ℝ} (hlo : 0 < lo) (k : ℕ)
    {f u φ : ℝ × ℝ → ℝ} {w0 w1 : Lp ℝ 2 (cylMeas N lo hi)}
    (hu_cd : ContDiff ℝ ∞ u) (hu_per : PerXRaw N u) (hφ : IsCylTest N lo hi φ)
    (hw0 : HasWeakDxy N lo hi 0 k f w0) (hw1 : HasWeakDxy N lo hi 1 k f w1) :
    (∫ q, (u q * (w0 : ℝ × ℝ → ℝ) q) * dxRaw φ q ∂(cylMeas N lo hi)) +
      (∫ q, (dxRaw u q * (w0 : ℝ × ℝ → ℝ) q) * φ q ∂(cylMeas N lo hi)) =
      -(∫ q, (u q * (w1 : ℝ × ℝ → ℝ) q) * φ q ∂(cylMeas N lo hi)) := by
  have huφ : IsCylTest N lo hi (fun q => u q * φ q) := isCylTest_mul_smooth hu_cd hu_per hφ
  have hdx_prod : ∀ q : ℝ × ℝ, dxyRaw 1 0 (fun p => u p * φ p) q =
      dxRaw u q * φ q + u q * dxRaw φ q := fun q => by
    rw [dxyRaw_eq_deriv_x 0 0 huφ.1 q]
    have h0 : (fun x => dxyRaw 0 0 (fun p => u p * φ p) (x, q.2)) = fun x => u (x, q.2) * φ (x, q.2) :=
      funext fun x => dxyRaw_zero_zero _ _
    rw [h0]
    have hdu : HasDerivAt (fun x => u (x, q.2)) (dxRaw u q) q.1 :=
      ((hu_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) q.1).hasDerivAt
    have hdφ : HasDerivAt (fun x => φ (x, q.2)) (dxRaw φ q) q.1 :=
      ((hφ.1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) q.1).hasDerivAt
    exact (hdu.mul hdφ).deriv
  have hint1 : Integrable (fun q => (u q * (w0 : ℝ × ℝ → ℝ) q) * dxRaw φ q) (cylMeas N lo hi) := by
    have htest : IsCylTest N lo hi (fun q => u q * dxRaw φ q) :=
      isCylTest_mul_smooth hu_cd hu_per (isCylTest_deriv_x hφ)
    exact ((Lp.memLp w0).integrable_mul (isCylTest_memLp hlo htest)).congr
      (Eventually.of_forall fun q => by simp only [Pi.mul_apply]; ring)
  have hint2 : Integrable (fun q => (dxRaw u q * (w0 : ℝ × ℝ → ℝ) q) * φ q) (cylMeas N lo hi) := by
    have hdxu_cd : ContDiff ℝ ∞ (dxRaw u) := by
      have heq : dxRaw u = dxyRaw 1 0 u := funext fun p => by
        rw [dxyRaw_eq_deriv_x 0 0 hu_cd p]; simp [dxRaw, dxyRaw_zero_zero]
      rw [heq]; exact contDiff_dxyRaw 1 0 hu_cd
    have htest : IsCylTest N lo hi (fun q => dxRaw u q * φ q) :=
      isCylTest_mul_smooth hdxu_cd (perXRaw_dxRaw hu_per) hφ
    exact ((Lp.memLp w0).integrable_mul (isCylTest_memLp hlo htest)).congr
      (Eventually.of_forall fun q => by simp only [Pi.mul_apply]; ring)
  rw [← integral_add hint1 hint2]
  have hsum_eq : (∫ q, ((u q * (w0 : ℝ × ℝ → ℝ) q) * dxRaw φ q + (dxRaw u q * (w0 : ℝ × ℝ → ℝ) q) * φ q)
        ∂(cylMeas N lo hi)) =
      ∫ q, (w0 : ℝ × ℝ → ℝ) q * dxyRaw 1 0 (fun p => u p * φ p) q ∂(cylMeas N lo hi) :=
    integral_congr_ae (Eventually.of_forall fun q => by dsimp only; rw [hdx_prod q]; ring)
  rw [hsum_eq]
  have h0 := hw0 (dxyRaw 1 0 (fun p => u p * φ p)) (isCylTest_dxyRaw 1 0 huφ)
  have hcomp : ∀ q, dxyRaw 0 k (dxyRaw 1 0 (fun p => u p * φ p)) q = dxyRaw 1 k (fun p => u p * φ p) q := by
    have hbyk : ∀ j' : ℕ, ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g →
        ∀ p, dxyRaw 0 j' (dxyRaw 1 0 g) p = dxyRaw 1 j' g p := by
      intro j'; induction j' with
      | zero => intro g _ p; rw [dxyRaw_zero_zero]
      | succ j' ihj =>
        intro g hg p
        rw [dxyRaw_eq_deriv_y 0 j' (contDiff_dxyRaw 1 0 hg) p, dxyRaw_eq_deriv_y 1 j' hg p]
        congr 1; ext t; exact ihj g hg (p.1, t)
    exact hbyk k (fun p => u p * φ p) huφ.1
  simp_rw [hcomp] at h0
  have h1 := hw1 (fun p => u p * φ p) huφ
  have hrew : (∫ q, (w1 : ℝ × ℝ → ℝ) q * (u q * φ q) ∂(cylMeas N lo hi)) =
      ∫ q, (u q * (w1 : ℝ × ℝ → ℝ) q) * φ q ∂(cylMeas N lo hi) :=
    integral_congr_ae (Eventually.of_forall fun q => by ring)
  rw [← hrew]
  have hpow : (-1 : ℝ) ^ (1 + k) = -((-1 : ℝ) ^ (0 + k)) := by rw [zero_add, add_comm, pow_succ]; ring
  rw [hpow] at h1
  have hpow2 : (-1 : ℝ) ^ (0 + k) * (-1 : ℝ) ^ (0 + k) = 1 := by
    rw [← mul_pow]; norm_num
  -- `h0 : I_f = (-1)^k * I_w0`, `h1 : I_f = -(-1)^k * I_w1`, hence `(-1)^k * (I_w0 + I_w1) = 0`!
  have hmul : (-1 : ℝ) ^ (0 + k) * ((∫ q, (w0 : ℝ × ℝ → ℝ) q * dxyRaw 1 0 (fun p => u p * φ p) q ∂(cylMeas N lo hi)) +
      (∫ q, (w1 : ℝ × ℝ → ℝ) q * (u q * φ q) ∂(cylMeas N lo hi))) = 0 := by linarith
  have hne : (-1 : ℝ) ^ (0 + k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsum0 : (∫ q, (w0 : ℝ × ℝ → ℝ) q * dxyRaw 1 0 (fun p => u p * φ p) q ∂(cylMeas N lo hi)) +
      (∫ q, (w1 : ℝ × ℝ → ℝ) q * (u q * φ q) ∂(cylMeas N lo hi)) = 0 := (mul_eq_zero.1 hmul).resolve_left hne
  linarith

private lemma dxyWithinRaw_10_eq_dxRaw {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ (1 : ℕ) u (univ ×ˢ symE lo hi))
    {q : ℝ × ℝ} (hq : q ∈ (univ : Set ℝ) ×ˢ symE lo hi) :
    dxyWithinRaw lo hi 1 0 u q = dxRaw u q := by
  have huE : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ symE lo hi) := by
    rw [symE_eq_union hlo]
    exact uniqueDiffOn_univ.prod (fun y hy => hy.elim
      (fun h' => (uniqueDiffOn_Icc (show -hi < -lo by linarith) y h').mono subset_union_left)
      (fun h' => (uniqueDiffOn_Icc hlt y h').mono subset_union_right))
  have hfd := (hu.differentiableOn (by simp) q hq).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) univ q.1 :=
    (hasDerivWithinAt_id q.1 univ).prodMk (hasDerivWithinAt_const q.1 univ q.2)
  have hcomp : HasDerivAt (fun x => u (x, q.2)) (fderivWithin ℝ u (univ ×ˢ symE lo hi) q (1, 0)) q.1 := by
    have h1 : HasDerivWithinAt (fun x => u (x, q.2)) (fderivWithin ℝ u (univ ×ˢ symE lo hi) q (1, 0)) univ q.1 := by
      simpa [Function.comp_def] using
        HasFDerivWithinAt.comp_hasDerivWithinAt q.1 hfd hline (fun x _ => Set.mk_mem_prod (mem_univ x) hq.2)
    exact h1.hasDerivAt Filter.univ_mem
  rw [dxRaw, hcomp.deriv, dxyWithinRaw]
  have h1 := iteratedFDerivWithin_one_apply (𝕜 := ℝ) (f := u) (s := (univ : Set ℝ) ×ˢ symE lo hi) (x := q)
    (huE q hq) (m := fun _k : Fin 1 => ((1 : ℝ), (0 : ℝ)))
  simpa using h1

private lemma dxyWithinRaw_10_smooth_mul {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {h f : ℝ × ℝ → ℝ} (hh_cd : ContDiff ℝ ∞ h) (hf_cd : ContDiffOn ℝ (1 : ℕ) f (univ ×ˢ symE lo hi))
    {q : ℝ × ℝ} (hq : q ∈ (univ : Set ℝ) ×ˢ symE lo hi) :
    dxyWithinRaw lo hi 1 0 (fun p => h p * f p) q = dxRaw h q * f q + h q * dxRaw f q := by
  have hprod_cd : ContDiffOn ℝ (1 : ℕ) (fun p => h p * f p) (univ ×ˢ symE lo hi) :=
    (hh_cd.contDiffOn.of_le (by simp)).mul hf_cd
  rw [dxyWithinRaw_10_eq_dxRaw hlo hlt hprod_cd hq, dxRaw]
  have hfd_f := (hf_cd.differentiableOn (by simp) q hq).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) univ q.1 :=
    (hasDerivWithinAt_id q.1 univ).prodMk (hasDerivWithinAt_const q.1 univ q.2)
  have hcomp_f : HasDerivAt (fun x => f (x, q.2)) (fderivWithin ℝ f (univ ×ˢ symE lo hi) q (1, 0)) q.1 := by
    have h1 : HasDerivWithinAt (fun x => f (x, q.2)) (fderivWithin ℝ f (univ ×ˢ symE lo hi) q (1, 0)) univ q.1 := by
      simpa [Function.comp_def] using
        HasFDerivWithinAt.comp_hasDerivWithinAt q.1 hfd_f hline (fun x _ => Set.mk_mem_prod (mem_univ x) hq.2)
    exact h1.hasDerivAt Filter.univ_mem
  have hcomp_h : HasDerivAt (fun x => h (x, q.2)) (dxRaw h q) q.1 :=
    ((hh_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) q.1).hasDerivAt
  have hmul : HasDerivAt (fun x => h (x, q.2) * f (x, q.2)) (dxRaw h q * f q + h q * dxRaw f q) q.1 := by
    have h1 := hcomp_h.mul hcomp_f
    rw [← hcomp_f.deriv] at h1
    exact h1
  exact hmul.deriv

private lemma dxyRaw_10_0m_eq_0m_dx {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (m : ℕ) (q : ℝ × ℝ) :
    dxyRaw 1 0 (dxyRaw 0 m φ) q = dxyRaw 0 m (dxRaw φ) q := by
  have h1 : dxyRaw 1 0 (dxyRaw 0 m φ) q = dxyRaw 1 m φ q := by
    rw [dxyRaw_eq_deriv_x 0 0 (contDiff_dxyRaw 0 m hφ) q, dxyRaw_eq_deriv_x 0 m hφ q]
    simp [dxyRaw_zero_zero]
  have h2 : dxyRaw 0 m (dxRaw φ) q = dxyRaw 1 m φ q := by
    have heq : dxRaw φ = dxyRaw 1 0 φ := funext fun p => by
      rw [dxyRaw_eq_deriv_x 0 0 hφ p]; simp [dxRaw, dxyRaw_zero_zero]
    rw [heq]
    have hbyj : ∀ j' : ℕ, ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g →
        ∀ p, dxyRaw 0 j' (dxyRaw 1 0 g) p = dxyRaw 1 j' g p := by
      intro j'; induction j' with
      | zero => intro g _ p; rw [dxyRaw_zero_zero]
      | succ j' ihj =>
        intro g hg p
        rw [dxyRaw_eq_deriv_y 0 j' (contDiff_dxyRaw 1 0 hg) p, dxyRaw_eq_deriv_y 1 j' hg p]
        congr 1; ext t; exact ihj g hg (p.1, t)
    exact hbyj m φ hφ q
  rw [h1, h2]

private lemma ibp_smooth_mul_dx_y_split {N lo hi : ℝ} (hN : 0 < N) (hlo : 0 < lo) (hlt : lo < hi) (m : ℕ)
    {h f φ : ℝ × ℝ → ℝ}
    (hh_cd : ContDiff ℝ ∞ h) (hh_per : PerXRaw N h)
    (hf_per : PerXRaw N f) (hf_cd : ContDiffOn ℝ (1 : ℕ) f (univ ×ˢ symE lo hi))
    (hφ : IsCylTest N lo hi φ) :
    (∫ q, (h q * dxRaw f q) * dxyRaw 0 m φ q ∂(cylMeas N lo hi)) =
      -(∫ q, (h q * f q) * dxyRaw 0 m (dxRaw φ) q ∂(cylMeas N lo hi)) -
      (∫ q, (dxRaw h q * f q) * dxyRaw 0 m φ q ∂(cylMeas N lo hi)) := by
  have hmeas_eq : cylMeas N lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hprod_cd : ContDiffOn ℝ (1 : ℕ) (fun q => h q * f q) (univ ×ˢ symE lo hi) :=
    (hh_cd.contDiffOn.of_le (by simp)).mul hf_cd
  have hprod_per : PerXRaw N (fun q => h q * f q) := fun q => by dsimp only; rw [hh_per q, hf_per q]
  obtain ⟨hmem_hf, hw_hf⟩ := hasWeakDxy_of_contDiffOn hN hlo hlt hprod_per 1 0 (by simpa using hprod_cd)
  let w_hf : Lp ℝ 2 (cylMeas N lo hi) := hmem_hf.toLp (dxyWithinRaw lo hi 1 0 (fun p => h p * f p))
  have hdxh_cd : ContDiff ℝ ∞ (dxRaw h) := by
    have heq : dxRaw h = dxyRaw 1 0 h := funext fun p => by
      rw [dxyRaw_eq_deriv_x 0 0 hh_cd p]; simp [dxRaw, dxyRaw_zero_zero]
    rw [heq]; exact contDiff_dxyRaw 1 0 hh_cd
  have hint_hf : Integrable (fun q => (w_hf : ℝ × ℝ → ℝ) q * dxyRaw 0 m φ q) (cylMeas N lo hi) :=
    (Lp.memLp w_hf).integrable_mul (isCylTest_memLp hlo (isCylTest_dxyRaw 0 m hφ))
  have hint_dhf : Integrable (fun q => (dxRaw h q * f q) * dxyRaw 0 m φ q) (cylMeas N lo hi) := by
    rw [hmeas_eq]
    have hc : ContinuousOn (fun q => (dxRaw h q * f q) * dxyRaw 0 m φ q) (Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) :=
      ((hdxh_cd.continuous.continuousOn.mul (hf_cd.continuousOn.mono (prod_mono (subset_univ _) subset_rfl))).mul
        (contDiff_dxyRaw 0 m hφ.1).continuous.continuousOn)
    exact (hc.integrableOn_compact (isCompact_Icc.prod (isCompact_symE hlo))).mono_set
      (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hcongr1 : (∫ q, (h q * dxRaw f q) * dxyRaw 0 m φ q ∂(cylMeas N lo hi)) =
      ∫ q, ((w_hf : ℝ × ℝ → ℝ) q * dxyRaw 0 m φ q -
        (dxRaw h q * f q) * dxyRaw 0 m φ q) ∂(cylMeas N lo hi) := by
    refine integral_congr_ae ?_
    have hmem_E : ∀ᵐ q ∂(cylMeas N lo hi), q ∈ (univ : Set ℝ) ×ˢ symE lo hi := by
      rw [hmeas_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      exact ⟨mem_univ _, hq.2⟩
    filter_upwards [hmem_hf.coeFn_toLp, hmem_E] with q hq hE
    change (h q * dxRaw f q) * dxyRaw 0 m φ q =
      (hmem_hf.toLp (dxyWithinRaw lo hi 1 0 (fun p => h p * f p)) : ℝ × ℝ → ℝ) q * dxyRaw 0 m φ q -
      (dxRaw h q * f q) * dxyRaw 0 m φ q
    rw [hq, dxyWithinRaw_10_smooth_mul hlo hlt hh_cd hf_cd hE]; ring
  rw [hcongr1, integral_sub hint_hf hint_dhf]
  have hw1 : (∫ q, (h q * f q) * dxyRaw 1 0 (dxyRaw 0 m φ) q ∂(cylMeas N lo hi)) =
      (-1 : ℝ) ^ (1 + 0) * ∫ q, (w_hf : ℝ × ℝ → ℝ) q * dxyRaw 0 m φ q ∂(cylMeas N lo hi) :=
    hw_hf (dxyRaw 0 m φ) (isCylTest_dxyRaw 0 m hφ)
  simp_rw [dxyRaw_10_0m_eq_0m_dx hφ.1 m] at hw1
  simp only [add_zero, pow_one, neg_mul, one_mul] at hw1
  linarith

/-- Exact `∂_y^m (h * ∂_x f)` integration-by-parts identity for smooth `PerXRaw N` `h`,
`f ∈ C¹ ∩ H^m`, and `φ : IsCylTest (N : ℝ) lo hi`. -/
lemma ibp_smooth_mul_dx_y {N lo hi : ℝ} (hN : 0 < N) (hlo : 0 < lo) (hlt : lo < hi) (m : ℕ)
    {h f φ : ℝ × ℝ → ℝ}
    (hh_cd : ContDiff ℝ ∞ h) (hh_per : PerXRaw N h)
    (hf_per : PerXRaw N f) (hf_cd : ContDiffOn ℝ (1 : ℕ) f (univ ×ˢ symE lo hi))
    (wf : ℕ → ℕ → Lp ℝ 2 (cylMeas N lo hi))
    (hwf0 : ∀ b ≤ m, HasWeakDxy N lo hi 0 b f (wf 0 b))
    (hwf1 : ∀ b, 1 ≤ b → b ≤ m → HasWeakDxy N lo hi 1 (m - b) f (wf 1 (m - b)))
    (hφ : IsCylTest N lo hi φ) :
    (∫ q, (h q * dxRaw f q) * dxyRaw 0 m φ q ∂(cylMeas N lo hi)) =
      (-1 : ℝ) ^ m * (
        -(∫ q, (h q * (wf 0 m : ℝ × ℝ → ℝ) q) * dxRaw φ q ∂(cylMeas N lo hi)) -
        (∫ q, (dxRaw h q * (wf 0 m : ℝ × ℝ → ℝ) q) * φ q ∂(cylMeas N lo hi)) +
        ∑ b ∈ Finset.Icc 1 m, (m.choose b : ℝ) *
          ∫ q, (dxyRaw 0 b h q * (wf 1 (m - b) : ℝ × ℝ → ℝ) q) * φ q ∂(cylMeas N lo hi)) := by
  have hdxh_cd : ContDiff ℝ ∞ (dxRaw h) := by
    have heq : dxRaw h = dxyRaw 1 0 h := funext fun p => by
      rw [dxyRaw_eq_deriv_x 0 0 hh_cd p]; simp [dxRaw, dxyRaw_zero_zero]
    rw [heq]; exact contDiff_dxyRaw 1 0 hh_cd
  have hdxh_per : PerXRaw N (dxRaw h) := perXRaw_dxRaw hh_per
  have hsplit_int := ibp_smooth_mul_dx_y_split hN hlo hlt m hh_cd hh_per hf_per hf_cd hφ
  have hleib1 : (∫ q, (h q * f q) * dxyRaw 0 m (dxRaw φ) q ∂(cylMeas N lo hi)) =
      (-1 : ℝ) ^ (0 + m) * ∑ a ∈ Finset.range (0 + 1), ∑ b ∈ Finset.range (m + 1),
        (Nat.choose 0 a * m.choose b : ℝ) *
          ∫ q, (dxyRaw a b h q * (wf (0 - a) (m - b) : ℝ × ℝ → ℝ) q) * dxRaw φ q ∂(cylMeas N lo hi) :=
    hasWeakDxy_smooth_mul_leibniz (f := f) (i := 0) (j := m) hlo wf
      (fun a ha b hb => by cases a with | zero => exact hwf0 b hb | succ _ => omega)
      hh_cd hh_per (isCylTest_deriv_x hφ)
  have hleib2 := hasWeakDxy_smooth_mul_leibniz (f := f) (i := 0) (j := m) hlo wf
    (fun a ha b hb => by cases a with | zero => exact hwf0 b hb | succ _ => omega)
    hdxh_cd hdxh_per hφ
  simp only [Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul,
    Nat.sub_zero, zero_add] at hleib1 hleib2
  rw [hsplit_int, hleib1, hleib2]
  have hsplit_sum : ∀ (F : ℕ → ℝ),
      (∑ b ∈ Finset.range (m + 1), F b) = F 0 + ∑ b ∈ Finset.Icc 1 m, F b := fun F => by
    have hunion : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
      ext b; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hunion, Finset.sum_insert (by simp)]
  rw [hsplit_sum, hsplit_sum]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, dxyRaw_zero_zero]
  have hcomb : (∑ b ∈ Finset.Icc 1 m, (m.choose b : ℝ) *
        ∫ q, (dxyRaw 0 b h q * (wf 0 (m - b) : ℝ × ℝ → ℝ) q) * dxRaw φ q ∂(cylMeas N lo hi)) +
      (∑ b ∈ Finset.Icc 1 m, (m.choose b : ℝ) *
        ∫ q, (dxyRaw 0 b (dxRaw h) q * (wf 0 (m - b) : ℝ × ℝ → ℝ) q) * φ q ∂(cylMeas N lo hi)) =
      -(∑ b ∈ Finset.Icc 1 m, (m.choose b : ℝ) *
        ∫ q, (dxyRaw 0 b h q * (wf 1 (m - b) : ℝ × ℝ → ℝ) q) * φ q ∂(cylMeas N lo hi)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb1 : 1 ≤ b := (Finset.mem_Icc.1 hb).1
    have hbm : b ≤ m := (Finset.mem_Icc.1 hb).2
    have hcomm_h : dxyRaw 0 b (dxRaw h) = dxRaw (dxyRaw 0 b h) := by
      ext p
      have heq1 : dxRaw h = dxyRaw 1 0 h := funext fun q => by
        rw [dxyRaw_eq_deriv_x 0 0 hh_cd q]; simp [dxRaw, dxyRaw_zero_zero]
      have heq2 : dxRaw (dxyRaw 0 b h) p = dxyRaw 1 b h p :=
        (dxyRaw_eq_deriv_x 0 b hh_cd p).symm
      rw [heq1, heq2]
      have hbyj : ∀ j' : ℕ, ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g →
          ∀ q, dxyRaw 0 j' (dxyRaw 1 0 g) q = dxyRaw 1 j' g q := by
        intro j'; induction j' with
        | zero => intro g _ q; rw [dxyRaw_zero_zero]
        | succ j' ihj =>
          intro g hg q
          rw [dxyRaw_eq_deriv_y 0 j' (contDiff_dxyRaw 1 0 hg) q, dxyRaw_eq_deriv_y 1 j' hg q]
          congr 1; ext t; exact ihj g hg (q.1, t)
      exact hbyj b h hh_cd p
    rw [hcomm_h]
    have hstep := hasWeakDxy_x_comm_step hlo (m - b) (contDiff_dxyRaw 0 b hh_cd)
      (perXRaw_dxyRaw 0 b hh_per) hφ (hwf0 (m - b) (by omega)) (hwf1 b hb1 hbm)
    linear_combination (m.choose b : ℝ) * hstep
  linear_combination -((-1 : ℝ) ^ m) * hcomb
where
  perXRaw_dxyRaw : ∀ (a b : ℕ) {g : ℝ × ℝ → ℝ}, PerXRaw N g → PerXRaw N (dxyRaw a b g) := by
    intro a b g hg q
    dsimp only [dxyRaw]
    have hshift : g = (fun p => g (p.1 + 2 * π * N, p.2)) := funext fun p => (hg p).symm
    have hq_eq : (q.1 + 2 * π * N, q.2) = q + (2 * π * N, 0) := by ext <;> simp
    have htr' : (fun p : ℝ × ℝ => g (p.1 + 2 * π * N, p.2)) = fun p => g (p + (2 * π * N, 0)) :=
      funext fun p => congrArg g (by ext <;> simp)
    have hcomp : iteratedFDeriv ℝ (a + b) g (q.1 + 2 * π * N, q.2) =
        iteratedFDeriv ℝ (a + b) (fun p => g (p.1 + 2 * π * N, p.2)) q := by
      rw [hq_eq, htr']
      exact (iteratedFDeriv_comp_add_right (a + b) (2 * π * N, (0 : ℝ)) q).symm
    rw [hcomp, ← hshift]

/-! ### 4. Top-order `weakL2Raw 0 m` bound for `cylProj N S (h * dxRaw f)` and `(e:projecttransport)` -/

/-- Helper bounding Term A `|∫ (moll2D ε h * w) * dxRaw φ| ≤ R * M0 * A + η'` for small `ε`. -/
private lemma weakL2Raw_0_m_termA_bound {N : ℕ} (hN : 1 ≤ N) {lo hi δ R M0 A η' : ℝ}
    (hlo : 0 < lo) (hδ : 0 < δ) (hR : 0 ≤ R) (hM0 : 0 ≤ M0) (hA : 0 ≤ A) (hη' : 0 < η')
    {h φ : ℝ × ℝ → ℝ} {w : Lp ℝ 2 (cylMeas (N : ℝ) lo hi)}
    (hh_per : PerXRaw (N : ℝ) h) (hh_cont : ContinuousOn h (univ ×ˢ symE lo hi))
    (hh_bd0 : ∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi, |h q| ≤ M0)
    (hw_n : ‖w‖ ≤ A)
    (hφ_test : IsCylTest (N : ℝ) lo hi φ)
    (hdxφ_supp : ∀ q : ℝ × ℝ, |q.2| ≤ lo + δ ∨ hi - δ ≤ |q.2| → dxRaw φ q = 0)
    (hdxφ_L2 : ∫ q, dxRaw φ q ^ 2 ∂(cylMeas (N : ℝ) lo hi) ≤ R ^ 2) :
    ∃ ε_A > 0, ∀ ε : ℝ, 0 < ε → ε < ε_A →
      |∫ q, (moll2D lo hi ε h q * (w : ℝ × ℝ → ℝ) q) * dxRaw φ q ∂(cylMeas (N : ℝ) lo hi)| ≤
        R * M0 * A + η' := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hmeas_eq : cylMeas (N : ℝ) lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hh_int : IntegrableOn h (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
    ((hh_cont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hdxφ_test : IsCylTest (N : ℝ) lo hi (dxRaw φ) := isCylTest_deriv_x hφ_test
  have hwf_dxφ_int : Integrable (fun q => (w : ℝ × ℝ → ℝ) q * dxRaw φ q) (cylMeas (N : ℝ) lo hi) :=
    (Lp.memLp w).integrable_mul (isCylTest_memLp hlo hdxφ_test)
  let LA : ℝ := ∫ q, |(w : ℝ × ℝ → ℝ) q * dxRaw φ q| ∂(cylMeas (N : ℝ) lo hi)
  have hLA_nn : 0 ≤ LA := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨ε_A, hεA_pos, hεA⟩ := moll2D_tendsto_uniform hNpos hlo hδ hh_per hh_cont
    (η' / (LA + 1)) (by positivity)
  refine ⟨ε_A, hεA_pos, fun ε hε hε_lt_A => ?_⟩
  have hM_int : Integrable (fun q => (moll2D lo hi ε h q * (w : ℝ × ℝ → ℝ) q) * dxRaw φ q)
      (cylMeas (N : ℝ) lo hi) := by
    have hc := (contDiff_and_dxyRaw_moll2D hNpos hlo hε hh_per hh_int).1.continuous
    obtain ⟨M', hM'⟩ := (isCompact_Icc.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) hc.continuousOn
    refine (hwf_dxφ_int.norm.const_mul (max M' 0)).mono'
      ((hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable w)).mul hdxφ_test.1.continuous.aestronglyMeasurable) ?_
    have hae : ∀ᵐ q ∂(cylMeas (N : ℝ) lo hi), q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi := by
      rw [hmeas_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))
    filter_upwards [hae] with q hq
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, Real.norm_eq_abs]
    have := (hM' q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left M' 0)
    rw [Real.norm_eq_abs] at this
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  have hH_int : Integrable (fun q => (h q * (w : ℝ × ℝ → ℝ) q) * dxRaw φ q) (cylMeas (N : ℝ) lo hi) := by
    have hh_m : AEStronglyMeasurable h (cylMeas (N : ℝ) lo hi) := by
      rw [hmeas_eq]
      exact (hh_cont.mono (prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
        (measurableSet_Ioc.prod (measurableSet_symE hlo))
    refine (hwf_dxφ_int.norm.const_mul M0).mono'
      ((hh_m.mul (Lp.aestronglyMeasurable w)).mul hdxφ_test.1.continuous.aestronglyMeasurable) ?_
    have hae : ∀ᵐ q ∂(cylMeas (N : ℝ) lo hi), q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi := by
      rw [hmeas_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))
    filter_upwards [hae] with q hq
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hh_bd0 q ⟨mem_univ _, hq.2⟩) (abs_nonneg _)
  have hA_main : |∫ q, (h q * (w : ℝ × ℝ → ℝ) q) * dxRaw φ q ∂(cylMeas (N : ℝ) lo hi)| ≤ R * M0 * A := by
    have h1 : |∫ q, (h q * (w : ℝ × ℝ → ℝ) q) * dxRaw φ q ∂(cylMeas (N : ℝ) lo hi)| ≤
        ∫ q, |(h q * (w : ℝ × ℝ → ℝ) q) * dxRaw φ q| ∂(cylMeas (N : ℝ) lo hi) := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f := fun q => (h q * (w : ℝ × ℝ → ℝ) q) * dxRaw φ q) (μ := cylMeas (N : ℝ) lo hi)
    have h2 : (∫ q, |(h q * (w : ℝ × ℝ → ℝ) q) * dxRaw φ q| ∂(cylMeas (N : ℝ) lo hi)) ≤
        M0 * ∫ q, |(w : ℝ × ℝ → ℝ) q * dxRaw φ q| ∂(cylMeas (N : ℝ) lo hi) := by
      rw [← integral_const_mul]
      refine integral_mono_ae hH_int.abs (hwf_dxφ_int.abs.const_mul M0) ?_
      have hae : ∀ᵐ q ∂(cylMeas (N : ℝ) lo hi), q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi := by
        rw [hmeas_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))
      filter_upwards [hae] with q hq
      rw [mul_assoc, abs_mul]
      exact mul_le_mul_of_nonneg_right (hh_bd0 q ⟨mem_univ _, hq.2⟩) (abs_nonneg _)
    have h3 : (∫ q, |(w : ℝ × ℝ → ℝ) q * dxRaw φ q| ∂(cylMeas (N : ℝ) lo hi)) ≤ R * A := by
      have hdxφ_lp := isCylTest_memLp hlo hdxφ_test
      have hmem_abs : MemLp (fun q => |(w : ℝ × ℝ → ℝ) q|) 2 (cylMeas (N : ℝ) lo hi) := (Lp.memLp w).norm
      have hmem_dabs : MemLp (fun q => |dxRaw φ q|) 2 (cylMeas (N : ℝ) lo hi) := hdxφ_lp.norm
      let u1 := hmem_abs.toLp _
      let u2 := hmem_dabs.toLp _
      have hcs := abs_real_inner_le_norm u1 u2
      have hinner : ⟪u1, u2⟫ = ∫ q, |(w : ℝ × ℝ → ℝ) q * dxRaw φ q| ∂(cylMeas (N : ℝ) lo hi) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hmem_abs.coeFn_toLp, hmem_dabs.coeFn_toLp] with q h1' h2'
        rw [h1', h2', real_inner_eq_re_inner]; simp [abs_mul, mul_comm]
      have hn1 : ‖u1‖ ≤ A := by
        have hsq1 : ‖u1‖ ^ 2 = ‖w‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hmem_abs.coeFn_toLp] with q hq
          rw [hq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
        nlinarith [norm_nonneg u1, norm_nonneg w, hw_n]
      have hn2 : ‖u2‖ ≤ R := by
        have hsq2 : ‖u2‖ ^ 2 ≤ R ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have heq : (∫ q, ⟪(u2 : ℝ × ℝ → ℝ) q, (u2 : ℝ × ℝ → ℝ) q⟫ ∂(cylMeas (N : ℝ) lo hi)) =
              ∫ q, dxRaw φ q ^ 2 ∂(cylMeas (N : ℝ) lo hi) := by
            refine integral_congr_ae ?_
            filter_upwards [hmem_dabs.coeFn_toLp] with q hq
            rw [hq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_abs, sq_abs]
          rw [heq]; exact hdxφ_L2
        nlinarith [norm_nonneg u2, hR]
      rw [hinner, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hcs
      exact hcs.trans (by nlinarith [norm_nonneg u1, norm_nonneg u2, mul_le_mul hn1 hn2 (norm_nonneg u2) hA])
    exact h1.trans (h2.trans (by nlinarith [mul_le_mul_of_nonneg_left h3 hM0]))
  have hA_diff : |(∫ q, (moll2D lo hi ε h q * (w : ℝ × ℝ → ℝ) q) * dxRaw φ q ∂(cylMeas (N : ℝ) lo hi)) -
      (∫ q, (h q * (w : ℝ × ℝ → ℝ) q) * dxRaw φ q ∂(cylMeas (N : ℝ) lo hi))| ≤ η' := by
    rw [← integral_sub hM_int hH_int]
    have hrew : (fun q => (moll2D lo hi ε h q * (w : ℝ × ℝ → ℝ) q) * dxRaw φ q -
        (h q * (w : ℝ × ℝ → ℝ) q) * dxRaw φ q) =
        fun q => (moll2D lo hi ε h q - h q) * ((w : ℝ × ℝ → ℝ) q * dxRaw φ q) :=
      funext fun _ => by ring
    rw [hrew]
    have h1 : |∫ q, (moll2D lo hi ε h q - h q) * ((w : ℝ × ℝ → ℝ) q * dxRaw φ q) ∂(cylMeas (N : ℝ) lo hi)| ≤
        ∫ q, |(moll2D lo hi ε h q - h q) * ((w : ℝ × ℝ → ℝ) q * dxRaw φ q)| ∂(cylMeas (N : ℝ) lo hi) := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f := fun q => (moll2D lo hi ε h q - h q) * ((w : ℝ × ℝ → ℝ) q * dxRaw φ q))
        (μ := cylMeas (N : ℝ) lo hi)
    have h2 : (∫ q, |(moll2D lo hi ε h q - h q) * ((w : ℝ × ℝ → ℝ) q * dxRaw φ q)| ∂(cylMeas (N : ℝ) lo hi)) ≤
        (η' / (LA + 1)) * LA := by
      change _ ≤ (η' / (LA + 1)) * ∫ q, |(w : ℝ × ℝ → ℝ) q * dxRaw φ q| ∂(cylMeas (N : ℝ) lo hi)
      rw [← integral_const_mul]
      refine integral_mono (((hM_int.sub hH_int).congr (Eventually.of_forall fun _ => by simp only [Pi.sub_apply]; ring)).abs)
        (hwf_dxφ_int.abs.const_mul _) fun q => ?_
      by_cases hq : |q.2| ≤ lo + δ ∨ hi - δ ≤ |q.2|
      · rw [hdxφ_supp q hq, mul_zero, mul_zero, abs_zero, mul_zero]
      · rw [not_or] at hq; push Not at hq
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hεA ε hε hε_lt_A q hq.1.le hq.2.le) (abs_nonneg _)
    have h3 : (η' / (LA + 1)) * LA ≤ η' := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < LA + 1)]; nlinarith
    exact h1.trans (h2.trans h3)
  linarith [abs_sub_abs_le_abs_sub
    (∫ q, (moll2D lo hi ε h q * (w : ℝ × ℝ → ℝ) q) * dxRaw φ q ∂(cylMeas (N : ℝ) lo hi))
    (∫ q, (h q * (w : ℝ × ℝ → ℝ) q) * dxRaw φ q ∂(cylMeas (N : ℝ) lo hi))]

/-- Unified `weakL2Raw 0 m` bound for `cylProj N S (h * dxRaw f)` (`m ≥ 4`, period-uniform in `N ≥ 1`),
taking weak-derivative tables `wh` for `h` and `wf` for `f`. -/
private lemma weakL2Raw_0_m_cylProj_mul_dx_core {N : ℕ} (hN : 1 ≤ N) {lo hi R M0 M1 B A : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hR : 0 ≤ R) (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1) (hB : 0 ≤ B) (hA : 0 ≤ A)
    {S : Set ℕ} (hS : ∀ n ∈ S, (n : ℝ) / N ≤ R) {m : ℕ}
    {h f : ℝ × ℝ → ℝ}
    (hh_per : PerXRaw (N : ℝ) h) (hh_cd1 : ContDiffOn ℝ (1 : ℕ) h (univ ×ˢ symE lo hi))
    (hh_bd0 : ∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi, |h q| ≤ M0)
    (hh_bd1 : ∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi, |dxRaw h q| ≤ M1)
    (hf_per : PerXRaw (N : ℝ) f) (hf_cd1 : ContDiffOn ℝ (1 : ℕ) f (univ ×ˢ symE lo hi))
    (wh wf : ℕ → ℕ → Lp ℝ 2 (cylMeas (N : ℝ) lo hi))
    (hwh : ∀ a b, a + b ≤ m → HasWeakDxy (N : ℝ) lo hi a b h (wh a b))
    (hwf0 : ∀ b ≤ m, HasWeakDxy (N : ℝ) lo hi 0 b f (wf 0 b))
    (hwf1 : ∀ b, 1 ≤ b → b ≤ m → HasWeakDxy (N : ℝ) lo hi 1 (m - b) f (wf 1 (m - b)))
    (hwf0m_n : ‖wf 0 m‖ ≤ A)
    (hsplit : ∀ b, 1 ≤ b → b ≤ m →
      (∃ G : ℝ × ℝ → ℝ, PerXRaw (N : ℝ) G ∧ ContinuousOn G (univ ×ˢ symE lo hi) ∧
        (∀ᵐ q ∂(cylMeas (N : ℝ) lo hi), (wh 0 b : ℝ × ℝ → ℝ) q = G q) ∧
        ∃ Mg ≥ 0, (∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi, |G q| ≤ Mg) ∧ Mg * ‖wf 1 (m - b)‖ ≤ B) ∨
      (∃ F : ℝ × ℝ → ℝ, PerXRaw (N : ℝ) F ∧ ContinuousOn F (univ ×ˢ symE lo hi) ∧
        (∀ᵐ q ∂(cylMeas (N : ℝ) lo hi), (wf 1 (m - b) : ℝ × ℝ → ℝ) q = F q) ∧
        ∃ Mf ≥ 0, (∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi, |F q| ≤ Mf) ∧ ‖wh 0 b‖ * Mf ≤ B)) :
    weakL2Raw (N : ℝ) lo hi 0 m (cylProj N S (fun q => h q * dxRaw f q)) ≤
      ENNReal.ofReal ((R * M0 + M1) * A + (2 : ℝ) ^ m * B) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hmeas_eq : cylMeas (N : ℝ) lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hdx_f_cont : ContinuousOn (dxRaw f) (univ ×ˢ symE lo hi) :=
    (continuousOn_dxyWithinRaw hlo hlt (show ContDiffOn ℝ (1 + 0 : ℕ) f (univ ×ˢ symE lo hi) by simpa using hf_cd1)).congr
      fun q hq => (dxyWithinRaw_10_eq_dxRaw hlo hlt hf_cd1 hq).symm
  have hdx_h_cont : ContinuousOn (dxRaw h) (univ ×ˢ symE lo hi) :=
    (continuousOn_dxyWithinRaw hlo hlt (show ContDiffOn ℝ (1 + 0 : ℕ) h (univ ×ˢ symE lo hi) by simpa using hh_cd1)).congr
      fun q hq => (dxyWithinRaw_10_eq_dxRaw hlo hlt hh_cd1 hq).symm
  have hh_int : IntegrableOn h (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
    ((hh_cd1.continuousOn.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hhdxf_int : IntegrableOn (fun q => h q * dxRaw f q) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
    (((hh_cd1.continuousOn.mul hdx_f_cont).mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  refine iSup_le fun ⟨ψ, hψ_test, hψ_L2⟩ => ENNReal.ofReal_le_ofReal ?_
  -- Move `cylProj N S` onto `dxyRaw 0 m ψ` and commute with `dxyRaw 0 m`!
  rw [cylProj_finite_selfAdj hN hlo hR hS hhdxf_int (isCylTest_dxyRaw 0 m hψ_test)]
  let φ : ℝ × ℝ → ℝ := cylProj N S ψ
  have hφ_test : IsCylTest (N : ℝ) lo hi φ := cylProj_finite_isCylTest hN hR hS hψ_test
  have hcomm0m : ∀ q, cylProj N S (dxyRaw 0 m ψ) q = dxyRaw 0 m φ q := fun q =>
    (dxyRaw_cylProj_finite hN hR hS 0 m hψ_test q).symm
  simp_rw [hcomm0m]
  obtain ⟨δ, hδ, hφ_supp⟩ := hφ_test.2.2
  have hφ_lp := isCylTest_memLp hlo hφ_test
  have hφ_norm : ‖hφ_lp.toLp φ‖ ≤ 1 := by
    have hsq : ‖hφ_lp.toLp φ‖ ^ 2 ≤ 1 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have heq : (∫ q, ⟪(hφ_lp.toLp φ : ℝ × ℝ → ℝ) q, (hφ_lp.toLp φ : ℝ × ℝ → ℝ) q⟫ ∂(cylMeas (N : ℝ) lo hi)) =
          ∫ q, φ q ^ 2 ∂(cylMeas (N : ℝ) lo hi) := by
        refine integral_congr_ae ?_
        filter_upwards [hφ_lp.coeFn_toLp] with q hq
        rw [hq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      rw [heq]
      have h0 := cylProj_finite_dxy_x_L2_le hN hlo hR hS 0 hψ_test
      simp only [dxyRaw_zero_zero, mul_zero, pow_zero, one_mul] at h0
      exact h0.trans hψ_L2
    nlinarith [norm_nonneg (hφ_lp.toLp φ)]
  -- Also build normalized `dxRaw φ` test function for the first term!
  have hdxφ_test : IsCylTest (N : ℝ) lo hi (dxRaw φ) := isCylTest_deriv_x hφ_test
  have hdxφ_supp : ∀ q : ℝ × ℝ, |q.2| ≤ lo + δ ∨ hi - δ ≤ |q.2| → dxRaw φ q = 0 := fun q hq => by
    have hz : (fun x => φ (x, q.2)) = fun _ => (0 : ℝ) := funext fun x => hφ_supp (x, q.2) hq
    rw [dxRaw, hz, deriv_const]
  have hdxφ_L2 : ∫ q, dxRaw φ q ^ 2 ∂(cylMeas (N : ℝ) lo hi) ≤ R ^ 2 := by
    have h1 : (∫ q, dxyRaw 1 0 φ q ^ 2 ∂(cylMeas (N : ℝ) lo hi)) ≤
        R ^ (2 * 1) * ∫ q, ψ q ^ 2 ∂(cylMeas (N : ℝ) lo hi) :=
      cylProj_finite_dxy_x_L2_le hN hlo hR hS 1 hψ_test
    have hrew : ∀ q, dxyRaw 1 0 φ q = dxRaw φ q := fun q => by
      rw [dxyRaw_eq_deriv_x 0 0 hφ_test.1 q]
      have h0 : (fun x => dxyRaw 0 0 φ (x, q.2)) = fun x => φ (x, q.2) := funext fun x => dxyRaw_zero_zero _ _
      rw [h0]; rfl
    simp_rw [hrew] at h1
    calc ∫ q, dxRaw φ q ^ 2 ∂(cylMeas (N : ℝ) lo hi)
        ≤ R ^ (2 * 1) * ∫ q, ψ q ^ 2 ∂(cylMeas (N : ℝ) lo hi) := h1
      _ ≤ R ^ (2 * 1) * 1 := mul_le_mul_of_nonneg_left hψ_L2 (by positivity)
      _ = R ^ 2 := by ring
  -- Show `|∫ (h * dxRaw f) * dxyRaw 0 m φ| ≤ (R * M0 + M1) * A + 2^m * B + η` for all `η > 0`!
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hdxf_dxy_int : Integrable (fun q => dxRaw f q * dxyRaw 0 m φ q) (cylMeas (N : ℝ) lo hi) := by
    rw [hmeas_eq]
    exact (((hdx_f_cont.mono (prod_mono (subset_univ _) subset_rfl)).mul
      (contDiff_dxyRaw 0 m hφ_test.1).continuous.continuousOn).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  let Lf : ℝ := ∫ q, |dxRaw f q * dxyRaw 0 m φ q| ∂(cylMeas (N : ℝ) lo hi)
  have hLf_nn : 0 ≤ Lf := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨ε_h, hεh_pos, hεh⟩ := moll2D_tendsto_uniform hNpos hlo (show 0 < δ / 2 by linarith)
    hh_per hh_cd1.continuousOn ((η / 4) / (Lf + 1)) (by positivity)
  obtain ⟨ε_A, hεA_pos, hεA⟩ := weakL2Raw_0_m_termA_bound hN hlo hδ hR hM0 hA (show 0 < η / 4 by linarith)
    hh_per hh_cd1.continuousOn hh_bd0 hwf0m_n hφ_test hdxφ_supp hdxφ_L2
  -- Bound Term B: `|∫ (dxRaw h_ε * wf 0 m) * φ| ≤ M1 * A + η / 4` via `leibniz_term_case1` with `a = 1, b = 0`!
  have hdxh_weak : ∃ w10 : Lp ℝ 2 (cylMeas (N : ℝ) lo hi),
      HasWeakDxy (N : ℝ) lo hi 1 0 h w10 ∧ ∀ᵐ q ∂(cylMeas (N : ℝ) lo hi), (w10 : ℝ × ℝ → ℝ) q = dxRaw h q := by
    obtain ⟨hmem, hw⟩ := hasWeakDxy_of_contDiffOn hNpos hlo hlt hh_per 1 0 (by simpa using hh_cd1)
    refine ⟨hmem.toLp _, hw, ?_⟩
    have hae_E : ∀ᵐ q ∂(cylMeas (N : ℝ) lo hi), q ∈ (univ : Set ℝ) ×ˢ symE lo hi := by
      rw [hmeas_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      exact ⟨mem_univ _, hq.2⟩
    filter_upwards [hmem.coeFn_toLp, hae_E] with q hq hE
    rw [hq, dxyWithinRaw_10_eq_dxRaw hlo hlt hh_cd1 hE]
  obtain ⟨w10, hw10, hw10_ae⟩ := hdxh_weak
  obtain ⟨ε_B, hεB_pos, hεB⟩ := leibniz_term_case1 hN1 hlo hδ (show 0 < η / 4 by linarith)
    hh_per hh_int hw10 hφ_test hφ_supp hφ_norm (perXRaw_dxRaw hh_per) hdx_h_cont hw10_ae
    hM1 hh_bd1 (mul_le_mul_of_nonneg_left hwf0m_n hM1)
  -- Bound Terms `b ∈ Icc 1 m` via `leibniz_term_case1` / `leibniz_term_case2`!
  have hterm_b : ∀ b, 1 ≤ b → b ≤ m → ∃ ε_b > 0, ∀ ε : ℝ, 0 < ε → ε < ε_b →
      |∫ q, (dxyRaw 0 b (moll2D lo hi ε h) q * (wf 1 (m - b) : ℝ × ℝ → ℝ) q) * φ q ∂(cylMeas (N : ℝ) lo hi)| ≤
        B + (η / 4) / ((2 : ℝ) ^ m + 1) := fun b hb1 hbm => by
    rcases hsplit b hb1 hbm with ⟨G, hG_per, hG_cont, hG_ae, Mg, hMg0, hMg_bd, hMg_B⟩ |
      ⟨F, hF_per, hF_cont, hF_ae, Mf, hMf0, hMf_bd, hMf_B⟩
    · exact leibniz_term_case1 hN1 hlo hδ (by positivity) hh_per hh_int (hwh 0 b (by omega))
        hφ_test hφ_supp hφ_norm hG_per hG_cont hG_ae hMg0 hMg_bd hMg_B
    · exact leibniz_term_case2 hN1 hlo hδ (by positivity) hh_per hh_int (hwh 0 b (by omega))
        hφ_test hφ_supp hφ_norm hF_per hF_cont hF_ae hMf0 hMf_bd hMf_B
  choose ε_b hεb_pos hεb using hterm_b
  -- Pick one `ε > 0` below `ε_h, ε_A, ε_B` and all `ε_b`!
  have hε_ex : ∃ ε > 0, ε < ε_h ∧ ε < ε_A ∧ ε < ε_B ∧
      ∀ b ∈ Finset.Icc 1 m, ∀ hb1 : 1 ≤ b, ∀ hbm : b ≤ m, ε < ε_b b hb1 hbm := by
    let vals : Finset ℝ := (Finset.Icc 1 m).attach.image fun x =>
      ε_b x.1 (Finset.mem_Icc.1 x.2).1 (Finset.mem_Icc.1 x.2).2
    let all_vals : Finset ℝ := insert (min (min ε_h ε_A) ε_B) vals
    have hne : all_vals.Nonempty := Finset.insert_nonempty _ _
    let m0 := all_vals.min' hne
    have hm0_pos : 0 < m0 := by
      have hmem := Finset.min'_mem all_vals hne
      rcases Finset.mem_insert.1 hmem with hm0 | hvals
      · dsimp only [m0]; rw [hm0]; exact lt_min (lt_min hεh_pos hεA_pos) hεB_pos
      · rcases Finset.mem_image.1 hvals with ⟨x, _, hx⟩
        dsimp only [m0]; rw [← hx]; exact hεb_pos _ _ _
    have hm0_min : m0 ≤ min (min ε_h ε_A) ε_B := Finset.min'_le all_vals _ (Finset.mem_insert_self _ _)
    refine ⟨m0 / 2, by linarith,
      lt_of_lt_of_le (by linarith) (hm0_min.trans ((min_le_left _ _).trans (min_le_left _ _))),
      lt_of_lt_of_le (by linarith) (hm0_min.trans ((min_le_left _ _).trans (min_le_right _ _))),
      lt_of_lt_of_le (by linarith) (hm0_min.trans (min_le_right _ _)),
      fun b hb hb1 hbm => lt_of_lt_of_le (by linarith : m0 / 2 < m0) (Finset.min'_le all_vals _
        (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩)))⟩
  obtain ⟨ε, hε, hε_lt_h, hε_lt_A, hε_lt_B, hε_lt_b⟩ := hε_ex
  -- Apply `ibp_smooth_mul_dx_y` to `h_ε = moll2D lo hi ε h`!
  have hibp := ibp_smooth_mul_dx_y hNpos hlo hlt m
    (contDiff_and_dxyRaw_moll2D hNpos hlo hε hh_per hh_int).1 (perXRaw_moll2D hh_per)
    hf_per hf_cd1 wf hwf0 hwf1 hφ_test
  -- Bound Term A: `|∫ (moll2D ε h * wf 0 m) * dxRaw φ| ≤ R * M0 * A + η / 4`
  have hbd_A : |∫ q, (moll2D lo hi ε h q * (wf 0 m : ℝ × ℝ → ℝ) q) * dxRaw φ q ∂(cylMeas (N : ℝ) lo hi)| ≤
      R * M0 * A + η / 4 := hεA ε hε hε_lt_A
  -- Bound Term B: `|∫ (dxRaw (moll2D ε h) * wf 0 m) * φ| ≤ M1 * A + η / 4`
  have hbd_B : |∫ q, (dxRaw (moll2D lo hi ε h) q * (wf 0 m : ℝ × ℝ → ℝ) q) * φ q ∂(cylMeas (N : ℝ) lo hi)| ≤
      M1 * A + η / 4 := by
    have hdx_eq : ∀ q, dxRaw (moll2D lo hi ε h) q = dxyRaw 1 0 (moll2D lo hi ε h) q := fun q => by
      rw [dxyRaw_eq_deriv_x 0 0 (contDiff_and_dxyRaw_moll2D hNpos hlo hε hh_per hh_int).1 q]
      simp [dxRaw, dxyRaw_zero_zero]
    simp_rw [hdx_eq]
    exact hεB ε hε hε_lt_B
  -- Bound Sum over `b ∈ Icc 1 m`: `≤ 2^m * B + η / 4`
  have hbd_sum : |∑ b ∈ Finset.Icc 1 m, (m.choose b : ℝ) *
        ∫ q, (dxyRaw 0 b (moll2D lo hi ε h) q * (wf 1 (m - b) : ℝ × ℝ → ℝ) q) * φ q ∂(cylMeas (N : ℝ) lo hi)| ≤
      (2 : ℝ) ^ m * B + η / 4 := by
    have hsum_ch : (∑ b ∈ Finset.Icc 1 m, (m.choose b : ℝ)) ≤ (2 : ℝ) ^ m := by
      have htot : (∑ b ∈ Finset.range (m + 1), (m.choose b : ℝ)) = (2 : ℝ) ^ m := by
        exact_mod_cast Nat.sum_range_choose m
      rw [← htot]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun b hb => Finset.mem_range.2 (by have := (Finset.mem_Icc.1 hb).2; omega))
        fun _ _ _ => Nat.cast_nonneg _
    calc |∑ b ∈ Finset.Icc 1 m, (m.choose b : ℝ) *
            ∫ q, (dxyRaw 0 b (moll2D lo hi ε h) q * (wf 1 (m - b) : ℝ × ℝ → ℝ) q) * φ q ∂(cylMeas (N : ℝ) lo hi)|
        ≤ ∑ b ∈ Finset.Icc 1 m, (m.choose b : ℝ) *
            |∫ q, (dxyRaw 0 b (moll2D lo hi ε h) q * (wf 1 (m - b) : ℝ × ℝ → ℝ) q) * φ q ∂(cylMeas (N : ℝ) lo hi)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ ∑ b ∈ Finset.Icc 1 m, (m.choose b : ℝ) * (B + (η / 4) / ((2 : ℝ) ^ m + 1)) := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hb1 := (Finset.mem_Icc.1 hb).1
          have hbm := (Finset.mem_Icc.1 hb).2
          exact mul_le_mul_of_nonneg_left (hεb b hb1 hbm ε hε (hε_lt_b b hb hb1 hbm)) (Nat.cast_nonneg _)
      _ = (∑ b ∈ Finset.Icc 1 m, (m.choose b : ℝ)) * (B + (η / 4) / ((2 : ℝ) ^ m + 1)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (2 : ℝ) ^ m * (B + (η / 4) / ((2 : ℝ) ^ m + 1)) :=
          mul_le_mul_of_nonneg_right hsum_ch (by positivity)
      _ ≤ (2 : ℝ) ^ m * B + η / 4 := by
          have hle : (2 : ℝ) ^ m * ((η / 4) / ((2 : ℝ) ^ m + 1)) ≤ η / 4 := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m + 1)]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]
          linarith
  -- Bound mollifier approximation on LHS: `|∫ ((h - moll2D ε h) * dxRaw f) * dxyRaw 0 m φ| ≤ η / 4`!
  have hLHS_diff : |(∫ q, (h q * dxRaw f q) * dxyRaw 0 m φ q ∂(cylMeas (N : ℝ) lo hi)) -
      (∫ q, (moll2D lo hi ε h q * dxRaw f q) * dxyRaw 0 m φ q ∂(cylMeas (N : ℝ) lo hi))| ≤ η / 4 := by
    have hh_mul_int : Integrable (fun q => (h q * dxRaw f q) * dxyRaw 0 m φ q) (cylMeas (N : ℝ) lo hi) := by
      rw [hmeas_eq]
      exact ((((hh_cd1.continuousOn.mul hdx_f_cont).mono (prod_mono (subset_univ _) subset_rfl)).mul
        (contDiff_dxyRaw 0 m hφ_test.1).continuous.continuousOn).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    have hm_mul_int : Integrable (fun q => (moll2D lo hi ε h q * dxRaw f q) * dxyRaw 0 m φ q) (cylMeas (N : ℝ) lo hi) := by
      rw [hmeas_eq]
      exact ((((contDiff_and_dxyRaw_moll2D hNpos hlo hε hh_per hh_int).1.continuous.continuousOn.mul
        (hdx_f_cont.mono (prod_mono (subset_univ _) subset_rfl))).mul
        (contDiff_dxyRaw 0 m hφ_test.1).continuous.continuousOn).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    rw [← integral_sub hh_mul_int hm_mul_int]
    have hrew : (fun q => (h q * dxRaw f q) * dxyRaw 0 m φ q - (moll2D lo hi ε h q * dxRaw f q) * dxyRaw 0 m φ q) =
        fun q => (h q - moll2D lo hi ε h q) * (dxRaw f q * dxyRaw 0 m φ q) := funext fun _ => by ring
    rw [hrew]
    have h1 : |∫ q, (h q - moll2D lo hi ε h q) * (dxRaw f q * dxyRaw 0 m φ q) ∂(cylMeas (N : ℝ) lo hi)| ≤
        ∫ q, |(h q - moll2D lo hi ε h q) * (dxRaw f q * dxyRaw 0 m φ q)| ∂(cylMeas (N : ℝ) lo hi) := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f := fun q => (h q - moll2D lo hi ε h q) * (dxRaw f q * dxyRaw 0 m φ q)) (μ := cylMeas (N : ℝ) lo hi)
    have h2 : (∫ q, |(h q - moll2D lo hi ε h q) * (dxRaw f q * dxyRaw 0 m φ q)| ∂(cylMeas (N : ℝ) lo hi)) ≤
        ((η / 4) / (Lf + 1)) * Lf := by
      change _ ≤ ((η / 4) / (Lf + 1)) * ∫ q, |dxRaw f q * dxyRaw 0 m φ q| ∂(cylMeas (N : ℝ) lo hi)
      rw [← integral_const_mul]
      refine integral_mono (((hh_mul_int.sub hm_mul_int).congr (Eventually.of_forall fun _ => by simp only [Pi.sub_apply]; ring)).abs)
        (hdxf_dxy_int.abs.const_mul _) fun q => ?_
      by_cases hq : |q.2| ≤ lo + δ / 2 ∨ hi - δ / 2 ≤ |q.2|
      · have hd0 : dxyRaw 0 m φ q = 0 := by
          have hopen : IsOpen {p : ℝ × ℝ | |p.2| < lo + δ ∨ hi - δ < |p.2|} :=
            (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).union
              (isOpen_lt continuous_const (continuous_abs.comp continuous_snd))
          have hq_mem : q ∈ {p : ℝ × ℝ | |p.2| < lo + δ ∨ hi - δ < |p.2|} :=
            hq.elim (fun h' => Or.inl (by linarith)) (fun h' => Or.inr (by linarith))
          have hev : φ =ᶠ[nhds q] (fun _ => (0 : ℝ)) := by
            filter_upwards [hopen.mem_nhds hq_mem] with p hp
            exact hφ_supp p (hp.elim (fun h' => Or.inl h'.le) (fun h' => Or.inr h'.le))
          dsimp only [dxyRaw]
          rw [(hev.iteratedFDeriv ℝ (0 + m)).eq_of_nhds]; simp
        rw [hd0, mul_zero, mul_zero, abs_zero, mul_zero]
      · rw [not_or] at hq; push Not at hq
        rw [abs_mul, abs_sub_comm]
        exact mul_le_mul_of_nonneg_right (hεh ε hε hε_lt_h q hq.1.le hq.2.le) (abs_nonneg _)
    have h3 : ((η / 4) / (Lf + 1)) * Lf ≤ η / 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < Lf + 1)]; nlinarith
    exact h1.trans (h2.trans h3)
  -- Combine all 4 pieces!
  have hRHS_all : |∫ q, (moll2D lo hi ε h q * dxRaw f q) * dxyRaw 0 m φ q ∂(cylMeas (N : ℝ) lo hi)| ≤
      (R * M0 + M1) * A + (2 : ℝ) ^ m * B + 3 * (η / 4) := by
    rw [hibp, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    set tA := ∫ q, (moll2D lo hi ε h q * (wf 0 m : ℝ × ℝ → ℝ) q) * dxRaw φ q ∂(cylMeas (N : ℝ) lo hi)
    set tB := ∫ q, (dxRaw (moll2D lo hi ε h) q * (wf 0 m : ℝ × ℝ → ℝ) q) * φ q ∂(cylMeas (N : ℝ) lo hi)
    set tS := ∑ b ∈ Finset.Icc 1 m, (m.choose b : ℝ) *
      ∫ q, (dxyRaw 0 b (moll2D lo hi ε h) q * (wf 1 (m - b) : ℝ × ℝ → ℝ) q) * φ q ∂(cylMeas (N : ℝ) lo hi)
    have htri : |-tA - tB + tS| ≤ |tA| + |tB| + |tS| := by
      calc |-tA - tB + tS| ≤ |-tA - tB| + |tS| := abs_add_le _ _
        _ = |-(tA + tB)| + |tS| := by congr 1; ring
        _ = |tA + tB| + |tS| := by rw [abs_neg]
        _ ≤ |tA| + |tB| + |tS| := by linarith [abs_add_le tA tB]
    linarith
  linarith [abs_sub_abs_le_abs_sub
    (∫ q, (h q * dxRaw f q) * dxyRaw 0 m φ q ∂(cylMeas (N : ℝ) lo hi))
    (∫ q, (moll2D lo hi ε h q * dxRaw f q) * dxyRaw 0 m φ q ∂(cylMeas (N : ℝ) lo hi))]

/-- Helper: extract a weak-derivative table for any `H^m` function with `C^{m-2}` Sobolev embedding. -/
private lemma exists_weak_table_hm {N : ℕ} (hN : 1 ≤ N) {lo hi U : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (hU : 0 ≤ U) {m : ℕ} {u : ℝ × ℝ → ℝ}
    (hu_per : PerXRaw (N : ℝ) u) (hu_cont : ContinuousOn u (univ ×ˢ symE lo hi))
    (hu_hm : HmLeRaw (N : ℝ) lo hi m u U) (hu_cd : ContDiffOn ℝ (m - 2 : ℕ) u (univ ×ˢ symE lo hi)) :
    ∃ w : ℕ → ℕ → Lp ℝ 2 (cylMeas (N : ℝ) lo hi),
      (∀ a b, a + b ≤ m → ‖w a b‖ ≤ U ∧ HasWeakDxy (N : ℝ) lo hi a b u (w a b)) ∧
      (∀ a b, a + b ≤ m - 2 → ∀ᵐ q ∂(cylMeas (N : ℝ) lo hi), (w a b : ℝ × ℝ → ℝ) q = dxyWithinRaw lo hi a b u q) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hu_int : IntegrableOn u (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
    ((hu_cont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hex : ∀ a b : ℕ, ∃ w : Lp ℝ 2 (cylMeas (N : ℝ) lo hi),
      (a + b ≤ m → ‖w‖ ≤ U ∧ HasWeakDxy (N : ℝ) lo hi a b u w) ∧
      (a + b ≤ m - 2 → ∀ᵐ q ∂(cylMeas (N : ℝ) lo hi), (w : ℝ × ℝ → ℝ) q = dxyWithinRaw lo hi a b u q) := fun a b => by
    by_cases hlow : a + b ≤ m - 2
    · have hcd_ab : ContDiffOn ℝ (a + b : ℕ) u (univ ×ˢ symE lo hi) := hu_cd.of_le (by exact_mod_cast hlow)
      obtain ⟨hmem, hw⟩ := hasWeakDxy_of_contDiffOn hNpos hlo hlt hu_per a b hcd_ab
      have hwn := norm_toLp_le_of_hasWeakDxy_continuousOn hNpos hlo hlt hU
        (dxyWithinRaw_perX hu_per) (continuousOn_dxyWithinRaw hlo hlt hcd_ab) hmem hw
        (weakL2Raw_le_of_hmLeRaw hU (by omega) hu_hm)
      exact ⟨hmem.toLp _, ⟨fun _ => ⟨hwn, hw⟩, fun _ => hmem.coeFn_toLp⟩⟩
    · by_cases hhi : a + b ≤ m
      · obtain ⟨w, hwn, hw⟩ := exists_hasWeakDxy_of_weakL2Raw hlo hU hu_int (weakL2Raw_le_of_hmLeRaw hU hhi hu_hm)
        exact ⟨w, ⟨fun _ => ⟨hwn, hw⟩, fun h => (hlow h).elim⟩⟩
      · exact ⟨0, ⟨fun h => (hhi h).elim, fun h => (hlow h).elim⟩⟩
  choose w hw1 hw2 using hex
  exact ⟨w, hw1, hw2⟩

/-- **Main transport–projection commutator theorem `(e:projecttransport)` (`sqg.tex` l.1935–1940):**
For `m ≥ 4`, `R ≥ 0`, `N ≥ 1`, any bounded frequency mask `S ⊆ {n | n / N ≤ R}`, and
`c = c_sm + c_r` with `c_sm ∈ C^m`, `c_r ∈ H^m`, `f ∈ H^m`, ALL THREE of `P_S (c ∂_x f)`,
`c ∂_x (P_S f)`, and the commutator `P_S (c ∂_x f) - c ∂_x (P_S f)` are bounded in `H^m` by
`C(lo, hi, m, R) * (M_sm + M_r) * A`, completely uniform in the period `N ≥ 1`! -/
theorem hmLeRaw_proj_comm_transport {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {m : ℕ} (hm : 4 ≤ m) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C > 0, ∀ (N : ℕ), 1 ≤ N → ∀ (S : Set ℕ), (∀ n ∈ S, (n : ℝ) / N ≤ R) →
      ∀ (c_sm c_r f : ℝ × ℝ → ℝ) (M_sm M_r A : ℝ),
        0 ≤ M_sm → 0 ≤ M_r → 0 ≤ A →
        PerXRaw (N : ℝ) c_sm → ContDiffOn ℝ (m : ℕ) c_sm (univ ×ˢ symE lo hi) →
        (∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi,
          ‖iteratedFDerivWithin ℝ k c_sm (univ ×ˢ symE lo hi) q‖ ≤ M_sm) →
        PerXRaw (N : ℝ) c_r → ContinuousOn c_r (univ ×ˢ symE lo hi) → HmLeRaw (N : ℝ) lo hi m c_r M_r →
        PerXRaw (N : ℝ) f → ContinuousOn f (univ ×ˢ symE lo hi) → HmLeRaw (N : ℝ) lo hi m f A →
        let c : ℝ × ℝ → ℝ := fun q => c_sm q + c_r q
        HmLeRaw (N : ℝ) lo hi m (cylProj N S (fun q => c q * dxRaw f q)) (C * (M_sm + M_r) * A) ∧
        HmLeRaw (N : ℝ) lo hi m (fun q => c q * dxRaw (cylProj N S f) q) (C * (M_sm + M_r) * A) ∧
        HmLeRaw (N : ℝ) lo hi m
          (fun q => cylProj N S (fun p => c p * dxRaw f p) q - c q * dxRaw (cylProj N S f) q)
          (C * (M_sm + M_r) * A) := by
  obtain ⟨C_sob, hCsob_pos, hsob⟩ := cyl_sobolev_Ck_embedding hlo hlt (m - 2)
  obtain ⟨C_hm1, hChm1_pos, hmul_hm1⟩ := hmLeRaw_mul_hm hlo hlt (m := m - 1) (by omega)
  obtain ⟨C_hm, hChm_pos, hmul_hm⟩ := hmLeRaw_mul_hm hlo hlt (m := m) (by omega)
  -- Pick a clean period-uniform constant `C_half` bounding both `P_S(c ∂_x f)` and `c ∂_x(P_S f)`,
  -- then `C := 2 * (m + 1) * C_half` bounds all three!
  let K1 : ℝ := (max R 1) ^ m * (m : ℝ) * (((m : ℕ) : ℝ) * (2 : ℝ) ^ (m - 1) + C_hm1)
  let K2 : ℝ := ((m + 1 : ℕ) : ℝ) * (R + 1 + (2 : ℝ) ^ m) * (1 + C_sob)
  let K3 : ℝ := ((m + 1 : ℕ) : ℝ) * ((((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m + C_hm) * (((m + 1 : ℕ) : ℝ) * R))
  let C_half : ℝ := max (((m + 1 : ℕ) : ℝ) * (K1 + K2)) K3 + 1
  refine ⟨((m + 1 : ℕ) : ℝ) * (2 * C_half), by positivity,
    fun N hN S hS c_sm c_r f M_sm M_r A hMsm hMr hA hcsm_per hcsm_cd hcsm_bd hcr_per hcr_cont hcr_hm hf_per hf_cont hf_hm => ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hmeas_eq : cylMeas (N : ℝ) lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  -- Sobolev embeddings for `c_r` and `f` (`m - 2 ≥ 2 ≥ 1`)
  have hsob_cr := hsob N c_r M_r hN hMr hcr_per hcr_cont (by simpa [show m - 2 + 2 = m by omega] using hcr_hm)
  have hsob_f := hsob N f A hN hA hf_per hf_cont (by simpa [show m - 2 + 2 = m by omega] using hf_hm)
  have hcr_cd1 : ContDiffOn ℝ (1 : ℕ) c_r (univ ×ˢ symE lo hi) := hsob_cr.1.of_le (by exact_mod_cast (show 1 ≤ m - 2 by omega))
  have hf_cd1 : ContDiffOn ℝ (1 : ℕ) f (univ ×ˢ symE lo hi) := hsob_f.1.of_le (by exact_mod_cast (show 1 ≤ m - 2 by omega))
  have hcsm_cd1 : ContDiffOn ℝ (1 : ℕ) c_sm (univ ×ˢ symE lo hi) := hcsm_cd.of_le (by exact_mod_cast (show 1 ≤ m by omega))
  -- Helper: `|dxRaw u q| ≤ ‖iteratedFDerivWithin 1 u q‖` on `univ ×ˢ symE lo hi`
  have huE : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ symE lo hi) := by
    rw [symE_eq_union hlo]
    exact uniqueDiffOn_univ.prod (fun y hy => hy.elim
      (fun h' => (uniqueDiffOn_Icc (show -hi < -lo by linarith) y h').mono subset_union_left)
      (fun h' => (uniqueDiffOn_Icc hlt y h').mono subset_union_right))
  have hdx_eq_dxy : ∀ (u : ℝ × ℝ → ℝ), ContDiffOn ℝ (1 : ℕ) u (univ ×ˢ symE lo hi) →
      ∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi, dxRaw u q = dxyWithinRaw lo hi 1 0 u q := fun u hu q hq => by
    have hfd := (hu.differentiableOn (by simp) q hq).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) univ q.1 :=
      (hasDerivWithinAt_id q.1 univ).prodMk (hasDerivWithinAt_const q.1 univ q.2)
    have hcomp : HasDerivAt (fun x => u (x, q.2)) (fderivWithin ℝ u (univ ×ˢ symE lo hi) q (1, 0)) q.1 := by
      have h1 : HasDerivWithinAt (fun x => u (x, q.2)) (fderivWithin ℝ u (univ ×ˢ symE lo hi) q (1, 0)) univ q.1 := by
        simpa [Function.comp_def] using
          HasFDerivWithinAt.comp_hasDerivWithinAt q.1 hfd hline (fun x _ => Set.mk_mem_prod (mem_univ x) hq.2)
      exact h1.hasDerivAt Filter.univ_mem
    rw [dxRaw, hcomp.deriv, dxyWithinRaw]
    have h1 := iteratedFDerivWithin_one_apply (𝕜 := ℝ) (f := u) (s := (univ : Set ℝ) ×ˢ symE lo hi) (x := q)
      (huE q hq) (m := fun _k : Fin 1 => ((1 : ℝ), (0 : ℝ)))
    simpa using h1.symm
  have hdxf_cont : ContinuousOn (dxRaw f) (univ ×ˢ symE lo hi) :=
    (continuousOn_dxyWithinRaw hlo hlt (show ContDiffOn ℝ (1 + 0 : ℕ) f (univ ×ˢ symE lo hi) by simpa using hf_cd1)).congr
      fun q hq => hdx_eq_dxy f hf_cd1 q hq
  -- PART 1: Bound `P_S (c * dxRaw f)` in `H^m` by `C_half * (M_sm + M_r) * A`!
  have hpart1 : HmLeRaw (N : ℝ) lo hi m (cylProj N S (fun q => (c_sm q + c_r q) * dxRaw f q))
      (C_half * (M_sm + M_r) * A) := by
    have hdxf_hm1 : HmLeRaw (N : ℝ) lo hi (m - 1) (dxRaw f) A :=
      hmLeRaw_dxRaw hNpos hlo hlt hf_per hf_cd1 (by simpa [show m - 1 + 1 = m by omega] using hf_hm)
    have hdxf_int : IntegrableOn (dxRaw f) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
      ((hdxf_cont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    -- `c_sm * dxRaw f ∈ H^{m-1}` and `c_r * dxRaw f ∈ H^{m-1}`!
    have hsm_dxf : HmLeRaw (N : ℝ) lo hi (m - 1) (fun q => c_sm q * dxRaw f q)
        (((m : ℕ) : ℝ) * (2 : ℝ) ^ (m - 1) * M_sm * A) := by
      have h1 := hmLeRaw_mul_cm hN1 hlo hlt (m := m - 1) hMsm hA hcsm_per
        (hcsm_cd.of_le (by exact_mod_cast (show m - 1 ≤ m by omega)))
        (fun k hk => hcsm_bd k (by omega)) hdxf_int hdxf_hm1
      simpa [show m - 1 + 1 = m by omega] using h1
    have hcr_dxf : HmLeRaw (N : ℝ) lo hi (m - 1) (fun q => c_r q * dxRaw f q) (C_hm1 * M_r * A) :=
      hmul_hm1 N hN c_r (dxRaw f) M_r A hMr hA hcr_per hcr_cont
        (hmLeRaw_mono_order (by omega) hcr_hm) (perXRaw_dxRaw hf_per) hdxf_cont hdxf_hm1
    have hsm_int : IntegrableOn (fun q => c_sm q * dxRaw f q) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
      (((hcsm_cd.continuousOn.mul hdxf_cont).mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    have hcr_int : IntegrableOn (fun q => c_r q * dxRaw f q) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
      (((hcr_cont.mul hdxf_cont).mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    have hcdxf_hm1 : HmLeRaw (N : ℝ) lo hi (m - 1) (fun q => (c_sm q + c_r q) * dxRaw f q)
        ((m : ℝ) * (((m : ℕ) : ℝ) * (2 : ℝ) ^ (m - 1) + C_hm1) * (M_sm + M_r) * A) := by
      have hadd := hmLeRaw_add hlo (m := m - 1) (by positivity) (by positivity) hsm_int hcr_int hsm_dxf hcr_dxf
      have heq : (fun q => c_sm q * dxRaw f q + c_r q * dxRaw f q) = fun q => (c_sm q + c_r q) * dxRaw f q :=
        funext fun _ => by ring
      rw [heq] at hadd
      refine hmLeRaw_mono_bound (by positivity) ?_ hadd
      rw [show ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) by exact_mod_cast (show m - 1 + 1 = m by omega)]
      have hmid : ((m : ℕ) : ℝ) * (2 : ℝ) ^ (m - 1) * M_sm * A + C_hm1 * M_r * A ≤
          (((m : ℕ) : ℝ) * (2 : ℝ) ^ (m - 1) + C_hm1) * (M_sm + M_r) * A := by
        have hp1 : 0 ≤ ((m : ℕ) : ℝ) * (2 : ℝ) ^ (m - 1) := by positivity
        have hp2 : 0 ≤ C_hm1 := hChm1_pos.le
        have hstep : ((m : ℕ) : ℝ) * (2 : ℝ) ^ (m - 1) * M_sm + C_hm1 * M_r ≤
            (((m : ℕ) : ℝ) * (2 : ℝ) ^ (m - 1) + C_hm1) * (M_sm + M_r) := by nlinarith
        have := mul_le_mul_of_nonneg_right hstep hA
        linarith
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have := mul_le_mul_of_nonneg_left hmid hm_nn
      linarith
    have hcdxf_cont : ContinuousOn (fun q => (c_sm q + c_r q) * dxRaw f q) (univ ×ˢ symE lo hi) :=
      (hcsm_cd.continuousOn.add hcr_cont).mul hdxf_cont
    have hcdxf_int : IntegrableOn (fun q => (c_sm q + c_r q) * dxRaw f q)
        (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
      ((hcdxf_cont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    -- Also get `weakL2Raw 0 m` for `P_S (c_sm * dxRaw f)` and `P_S (c_r * dxRaw f)` via `weakL2Raw_0_m_cylProj_mul_dx_core`!
    obtain ⟨wf, hwf1, hwf2⟩ := exists_weak_table_hm hN hlo hlt hA hf_per hf_cont hf_hm hsob_f.1
    obtain ⟨wcr, hwcr1, hwcr2⟩ := exists_weak_table_hm hN hlo hlt hMr hcr_per hcr_cont hcr_hm hsob_cr.1
    -- Weak-derivative table for `c_sm`
    have hwcsm_ex : ∃ wcsm : ℕ → ℕ → Lp ℝ 2 (cylMeas (N : ℝ) lo hi),
        ∀ a b, a + b ≤ m → HasWeakDxy (N : ℝ) lo hi a b c_sm (wcsm a b) ∧
          ∀ᵐ q ∂(cylMeas (N : ℝ) lo hi), (wcsm a b : ℝ × ℝ → ℝ) q = dxyWithinRaw lo hi a b c_sm q := by
      have hex : ∀ a b : ℕ, ∃ w : Lp ℝ 2 (cylMeas (N : ℝ) lo hi),
          a + b ≤ m → HasWeakDxy (N : ℝ) lo hi a b c_sm w ∧
            ∀ᵐ q ∂(cylMeas (N : ℝ) lo hi), (w : ℝ × ℝ → ℝ) q = dxyWithinRaw lo hi a b c_sm q := fun a b => by
        by_cases h : a + b ≤ m
        · obtain ⟨hmem, hw⟩ := hasWeakDxy_of_contDiffOn hNpos hlo hlt hcsm_per a b (hcsm_cd.of_le (by exact_mod_cast h))
          exact ⟨hmem.toLp _, fun _ => ⟨hw, hmem.coeFn_toLp⟩⟩
        · exact ⟨0, fun h' => (h h').elim⟩
      choose w hw using hex; exact ⟨w, hw⟩
    obtain ⟨wcsm, hwcsm⟩ := hwcsm_ex
    have hw0m_sm : weakL2Raw (N : ℝ) lo hi 0 m (cylProj N S (fun q => c_sm q * dxRaw f q)) ≤
        ENNReal.ofReal ((R * M_sm + M_sm) * A + (2 : ℝ) ^ m * (M_sm * A)) :=
      weakL2Raw_0_m_cylProj_mul_dx_core hN hlo hlt hR hMsm hMsm (mul_nonneg hMsm hA) hA hS
        hcsm_per hcsm_cd1
        (fun q hq => by have := hcsm_bd 0 (Nat.zero_le _) q hq; rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this)
        (fun q hq => by
          rw [hdx_eq_dxy c_sm hcsm_cd1 q hq]
          exact (abs_dxyWithinRaw_le_norm_iteratedFDerivWithin lo hi 1 0 c_sm q).trans (hcsm_bd 1 (by omega) q hq))
        hf_per hf_cd1 wcsm wf
        (fun a b hab => (hwcsm a b hab).1)
        (fun b hb => (hwf1 0 b (by omega)).2)
        (fun b hb1 hbm => (hwf1 1 (m - b) (by omega)).2)
        (hwf1 0 m (by omega)).1
        (fun b hb1 hbm => Or.inl ⟨dxyWithinRaw lo hi 0 b c_sm, dxyWithinRaw_perX hcsm_per,
          continuousOn_dxyWithinRaw hlo hlt (hcsm_cd.of_le (by exact_mod_cast (show 0 + b ≤ m by omega))),
          (hwcsm 0 b (by omega)).2, M_sm, hMsm,
          fun q hq => (abs_dxyWithinRaw_le_norm_iteratedFDerivWithin lo hi 0 b c_sm q).trans (hcsm_bd (0 + b) (by omega) q hq),
          mul_le_mul_of_nonneg_left (hwf1 1 (m - b) (by omega)).1 hMsm⟩)
    have hw0m_cr : weakL2Raw (N : ℝ) lo hi 0 m (cylProj N S (fun q => c_r q * dxRaw f q)) ≤
        ENNReal.ofReal ((R * (C_sob * M_r) + (C_sob * M_r)) * A + (2 : ℝ) ^ m * (C_sob * M_r * A)) :=
      weakL2Raw_0_m_cylProj_mul_dx_core hN hlo hlt hR (mul_nonneg hCsob_pos.le hMr) (mul_nonneg hCsob_pos.le hMr)
        (by positivity) hA hS hcr_per hcr_cd1
        (fun q hq => by have := hsob_cr.2 0 (Nat.zero_le _) q hq; rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this)
        (fun q hq => by
          rw [hdx_eq_dxy c_r hcr_cd1 q hq]
          exact (abs_dxyWithinRaw_le_norm_iteratedFDerivWithin lo hi 1 0 c_r q).trans (hsob_cr.2 1 (by omega) q hq))
        hf_per hf_cd1 wcr wf
        (fun a b hab => (hwcr1 a b hab).2)
        (fun b hb => (hwf1 0 b (by omega)).2)
        (fun b hb1 hbm => (hwf1 1 (m - b) (by omega)).2)
        (hwf1 0 m (by omega)).1
        (fun b hb1 hbm => by
          by_cases hlow : b ≤ m - 2
          · left
            refine ⟨dxyWithinRaw lo hi 0 b c_r, dxyWithinRaw_perX hcr_per,
              continuousOn_dxyWithinRaw hlo hlt (hsob_cr.1.of_le (by exact_mod_cast (show 0 + b ≤ m - 2 by omega))),
              hwcr2 0 b (by omega), C_sob * M_r, by positivity,
              fun q hq => (abs_dxyWithinRaw_le_norm_iteratedFDerivWithin lo hi 0 b c_r q).trans
                (hsob_cr.2 (0 + b) (by omega) q hq),
              mul_le_mul_of_nonneg_left (hwf1 1 (m - b) (by omega)).1 (by positivity)⟩
          · right
            have hlow_f : 1 + (m - b) ≤ m - 2 := by omega
            refine ⟨dxyWithinRaw lo hi 1 (m - b) f, dxyWithinRaw_perX hf_per,
              continuousOn_dxyWithinRaw hlo hlt (hsob_f.1.of_le (by exact_mod_cast hlow_f)),
              hwf2 1 (m - b) hlow_f, C_sob * A, by positivity,
              fun q hq => (abs_dxyWithinRaw_le_norm_iteratedFDerivWithin lo hi 1 (m - b) f q).trans
                (hsob_f.2 (1 + (m - b)) hlow_f q hq), ?_⟩
            have h1 := mul_le_mul_of_nonneg_right (hwcr1 0 b (by omega)).1 (show 0 ≤ C_sob * A by positivity)
            linarith)
    -- On `univ ×ˢ symE lo hi`, `cylProj N S` is additive on continuous functions!
    have hproj_add_on : ∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi,
        cylProj N S (fun p => (c_sm p + c_r p) * dxRaw f p) q =
          cylProj N S (fun p => c_sm p * dxRaw f p) q + cylProj N S (fun p => c_r p * dxRaw f p) q := fun q hq => by
      rw [cylProj_eq_finset_sum hN hR hS _ q, cylProj_eq_finset_sum hN hR hS _ q,
        cylProj_eq_finset_sum hN hR hS _ q, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hc1 : Continuous (fun x => c_sm (x, q.2) * dxRaw f (x, q.2)) :=
        (hcsm_cd.continuousOn.mul hdxf_cont).comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨mem_univ _, hq.2⟩
      have hc2 : Continuous (fun x => c_r (x, q.2) * dxRaw f (x, q.2)) :=
        (hcr_cont.mul hdxf_cont).comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨mem_univ _, hq.2⟩
      by_cases hn : n = 0
      · simp only [hn, ↓reduceIte, cylMode0]
        have hrew : (fun x => (c_sm (x, q.2) + c_r (x, q.2)) * dxRaw f (x, q.2)) =
            fun x => c_sm (x, q.2) * dxRaw f (x, q.2) + c_r (x, q.2) * dxRaw f (x, q.2) := funext fun _ => by ring
        rw [hrew, intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]; ring
      · simp only [hn, ↓reduceIte, cylModeC, cylModeS]
        have hrewC : (fun x => (c_sm (x, q.2) + c_r (x, q.2)) * dxRaw f (x, q.2) * cos ((n : ℝ) * x / N)) =
            fun x => c_sm (x, q.2) * dxRaw f (x, q.2) * cos ((n : ℝ) * x / N) +
              c_r (x, q.2) * dxRaw f (x, q.2) * cos ((n : ℝ) * x / N) := funext fun _ => by ring
        have hrewS : (fun x => (c_sm (x, q.2) + c_r (x, q.2)) * dxRaw f (x, q.2) * sin ((n : ℝ) * x / N)) =
            fun x => c_sm (x, q.2) * dxRaw f (x, q.2) * sin ((n : ℝ) * x / N) +
              c_r (x, q.2) * dxRaw f (x, q.2) * sin ((n : ℝ) * x / N) := funext fun _ => by ring
        have hc1_c : Continuous (fun x => c_sm (x, q.2) * dxRaw f (x, q.2) * cos ((n : ℝ) * x / N)) := hc1.mul (by fun_prop)
        have hc2_c : Continuous (fun x => c_r (x, q.2) * dxRaw f (x, q.2) * cos ((n : ℝ) * x / N)) := hc2.mul (by fun_prop)
        have hc1_s : Continuous (fun x => c_sm (x, q.2) * dxRaw f (x, q.2) * sin ((n : ℝ) * x / N)) := hc1.mul (by fun_prop)
        have hc2_s : Continuous (fun x => c_r (x, q.2) * dxRaw f (x, q.2) * sin ((n : ℝ) * x / N)) := hc2.mul (by fun_prop)
        rw [hrewC, hrewS,
          intervalIntegral.integral_add (hc1_c.intervalIntegrable _ _) (hc2_c.intervalIntegrable _ _),
          intervalIntegral.integral_add (hc1_s.intervalIntegrable _ _) (hc2_s.intervalIntegrable _ _)]; ring
    have hw0m_eq : weakL2Raw (N : ℝ) lo hi 0 m (cylProj N S (fun q => (c_sm q + c_r q) * dxRaw f q)) =
        weakL2Raw (N : ℝ) lo hi 0 m
          (fun q => cylProj N S (fun p => c_sm p * dxRaw f p) q + cylProj N S (fun p => c_r p * dxRaw f p) q) := by
      unfold weakL2Raw
      refine iSup_congr fun ψ => ?_
      congr 2
      refine integral_congr_ae ?_
      have hae : ∀ᵐ q ∂(cylMeas (N : ℝ) lo hi), q.2 ∈ symE lo hi := by
        rw [hmeas_eq]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq; exact hq.2
      filter_upwards [hae] with q hq
      rw [hproj_add_on q ⟨mem_univ _, hq⟩]
    have hp_sm_int : IntegrableOn (cylProj N S (fun p => c_sm p * dxRaw f p))
        (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume := by
      have hcont := (cylProj_finite_cont_and_hm hN hlo hR (by positivity) hS (hcsm_cd.continuousOn.mul hdxf_cont) hsm_dxf).1
      exact ((hcont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    have hp_cr_int : IntegrableOn (cylProj N S (fun p => c_r p * dxRaw f p))
        (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume := by
      have hcont := (cylProj_finite_cont_and_hm hN hlo hR (by positivity) hS (hcr_cont.mul hdxf_cont) hcr_dxf).1
      exact ((hcont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    have hw0m_all : weakL2Raw (N : ℝ) lo hi 0 m (cylProj N S (fun q => (c_sm q + c_r q) * dxRaw f q)) ≤
        ENNReal.ofReal (K2 * (M_sm + M_r) * A) := by
      rw [hw0m_eq]
      refine (weakL2Raw_add_le hlo (by positivity) (by positivity) hp_sm_int hp_cr_int hw0m_sm hw0m_cr).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
      have hR12 : 0 ≤ R + 1 + (2 : ℝ) ^ m := by positivity
      have hsum_fac : ((R * M_sm + M_sm) * A + (2 : ℝ) ^ m * (M_sm * A)) +
          ((R * (C_sob * M_r) + (C_sob * M_r)) * A + (2 : ℝ) ^ m * (C_sob * M_r * A)) =
          (R + 1 + (2 : ℝ) ^ m) * ((M_sm + C_sob * M_r) * A) := by ring
      rw [hsum_fac]
      have hmid : M_sm + C_sob * M_r ≤ (1 + C_sob) * (M_sm + M_r) := by nlinarith [hCsob_pos]
      have h1 : (R + 1 + (2 : ℝ) ^ m) * ((M_sm + C_sob * M_r) * A) ≤
          (R + 1 + (2 : ℝ) ^ m) * (((1 + C_sob) * (M_sm + M_r)) * A) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmid hA) hR12
      have h2 : (R + 1 + (2 : ℝ) ^ m) * (((1 + C_sob) * (M_sm + M_r)) * A) ≤
          ((m + 1 : ℕ) : ℝ) * ((R + 1 + (2 : ℝ) ^ m) * (((1 + C_sob) * (M_sm + M_r)) * A)) :=
        le_mul_of_one_le_left (by positivity) hm1
      have h3 : ((m + 1 : ℕ) : ℝ) * ((R + 1 + (2 : ℝ) ^ m) * (((1 + C_sob) * (M_sm + M_r)) * A)) =
          K2 * (M_sm + M_r) * A := by dsimp only [K2]; ring
      linarith
    have hp_all_int : Integrable (cylProj N S (fun q => (c_sm q + c_r q) * dxRaw f q)) (cylMeas (N : ℝ) lo hi) := by
      have hcont := (cylProj_finite_cont_and_hm hN hlo hR (by positivity) hS hcdxf_cont hcdxf_hm1).1
      rw [hmeas_eq]
      exact ((hcont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    have hhm1 := hmLeRaw_of_forall_weakL2Raw (m := m) (B := (K1 + K2) * (M_sm + M_r) * A) (by positivity) hp_all_int fun i j hij => by
      by_cases hjm : j = m
      · subst hjm
        have hi0 : i = 0 := by omega
        subst hi0
        refine hw0m_all.trans (ENNReal.ofReal_le_ofReal ?_)
        have hK1_nn : 0 ≤ K1 := by positivity
        nlinarith [mul_nonneg (add_nonneg hMsm hMr) hA]
      · have hj1 : j ≤ m - 1 := by omega
        have hw0j := weakL2Raw_le_of_hmLeRaw (by positivity) (show 0 + j ≤ m - 1 by omega) hcdxf_hm1
        have hbern := weakL2Raw_cylProj_finite_bernstein hN hlo hR (by positivity) hS hcdxf_int i hw0j
        rw [zero_add] at hbern
        refine hbern.trans (ENNReal.ofReal_le_ofReal ?_)
        have hRi : R ^ i ≤ (max R 1) ^ m :=
          (pow_le_pow_left₀ hR (le_max_left R 1) i).trans (pow_le_pow_right₀ (le_max_right R 1) (by omega))
        have hK2_nn : 0 ≤ K2 := by positivity
        have hfac : 0 ≤ (m : ℝ) * (((m : ℕ) : ℝ) * (2 : ℝ) ^ (m - 1) + C_hm1) * (M_sm + M_r) * A := by positivity
        have hstep : R ^ i * ((m : ℝ) * (((m : ℕ) : ℝ) * (2 : ℝ) ^ (m - 1) + C_hm1) * (M_sm + M_r) * A) ≤
            K1 * (M_sm + M_r) * A := by
          dsimp only [K1]
          have := mul_le_mul_of_nonneg_right hRi hfac
          linarith
        nlinarith [mul_nonneg (add_nonneg hMsm hMr) hA]
    refine hmLeRaw_mono_bound (by positivity) ?_ hhm1
    have hCh : ((m + 1 : ℕ) : ℝ) * (K1 + K2) ≤ C_half := (le_max_left _ _).trans (by linarith)
    nlinarith [mul_nonneg (add_nonneg hMsm hMr) hA]
  -- PART 2: Bound `c * dxRaw (P_S f)` in `H^m` by `C_half * (M_sm + M_r) * A`!
  have hpart2 : HmLeRaw (N : ℝ) lo hi m (fun q => (c_sm q + c_r q) * dxRaw (cylProj N S f) q)
      (C_half * (M_sm + M_r) * A) := by
    have hf_int : IntegrableOn f (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
      ((hf_cont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    obtain ⟨hPf_cont, hPf_hm⟩ := cylProj_finite_cont_and_hm hN hlo hR hA hS hf_cont hf_hm
    have hPf_per : PerXRaw (N : ℝ) (cylProj N S f) := perXRaw_cylProj N hN S f
    have hsob_Pf := hsob N (cylProj N S f) (((m + 1 : ℕ) : ℝ) * A) hN (by positivity) hPf_per hPf_cont
      (by simpa [show m - 2 + 2 = m by omega] using hPf_hm)
    have hPf_cd1 : ContDiffOn ℝ (1 : ℕ) (cylProj N S f) (univ ×ˢ symE lo hi) :=
      hsob_Pf.1.of_le (by exact_mod_cast (show 1 ≤ m - 2 by omega))
    have hdxPf_cont : ContinuousOn (dxRaw (cylProj N S f)) (univ ×ˢ symE lo hi) :=
      (continuousOn_dxyWithinRaw hlo hlt (show ContDiffOn ℝ (1 + 0 : ℕ) (cylProj N S f) (univ ×ˢ symE lo hi) by simpa using hPf_cd1)).congr
        fun q hq => hdx_eq_dxy _ hPf_cd1 q hq
    have hdxPf_int : IntegrableOn (dxRaw (cylProj N S f)) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
      ((hdxPf_cont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    have hdxPf_hm : HmLeRaw (N : ℝ) lo hi m (dxRaw (cylProj N S f)) (((m + 1 : ℕ) : ℝ) * (R * A)) :=
      hmLeRaw_of_forall_weakL2Raw (mul_nonneg hR hA) (by rw [hmeas_eq]; exact hdxPf_int) fun i j hij => by
        refine (weakL2Raw_dxRaw_le hNpos hlo hlt hPf_per hPf_cd1 i j).trans ?_
        simpa [pow_one] using weakL2Raw_cylProj_finite_bernstein hN hlo hR hA hS hf_int 1
          (weakL2Raw_le_of_hmLeRaw hA hij hf_hm)
    have hsm_dxPf := hmLeRaw_mul_cm hN1 hlo hlt hMsm (by positivity) hcsm_per hcsm_cd hcsm_bd hdxPf_int hdxPf_hm
    have hcr_dxPf := hmul_hm N hN c_r (dxRaw (cylProj N S f)) M_r (((m + 1 : ℕ) : ℝ) * (R * A)) hMr (by positivity)
      hcr_per hcr_cont hcr_hm (perXRaw_dxRaw hPf_per) hdxPf_cont hdxPf_hm
    have h1_int : IntegrableOn (fun q => c_sm q * dxRaw (cylProj N S f) q) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
      (((hcsm_cd.continuousOn.mul hdxPf_cont).mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    have h2_int : IntegrableOn (fun q => c_r q * dxRaw (cylProj N S f) q) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
      (((hcr_cont.mul hdxPf_cont).mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    have hadd := hmLeRaw_add hlo (by positivity) (by positivity) h1_int h2_int hsm_dxPf hcr_dxPf
    have heq : (fun q => c_sm q * dxRaw (cylProj N S f) q + c_r q * dxRaw (cylProj N S f) q) =
        fun q => (c_sm q + c_r q) * dxRaw (cylProj N S f) q := funext fun _ => by ring
    rw [heq] at hadd
    refine hmLeRaw_mono_bound (by positivity) ?_ hadd
    have hCh : K3 ≤ C_half := (le_max_right _ _).trans (by linarith)
    have hK3_eq : K3 * (M_sm + M_r) * A =
        ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m * (M_sm + M_r) * (((m + 1 : ℕ) : ℝ) * (R * A)) +
          C_hm * (M_sm + M_r) * (((m + 1 : ℕ) : ℝ) * (R * A))) := by dsimp only [K3]; ring
    have hle1 : ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m * M_sm * (((m + 1 : ℕ) : ℝ) * (R * A)) +
          C_hm * M_r * (((m + 1 : ℕ) : ℝ) * (R * A))) ≤ K3 * (M_sm + M_r) * A := by
      rw [hK3_eq]
      have hpos1 : 0 ≤ ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m := by positivity
      have hpos2 : 0 ≤ ((m + 1 : ℕ) : ℝ) * (R * A) := by positivity
      have hstep : ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m * M_sm + C_hm * M_r ≤
          ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m * (M_sm + M_r) + C_hm * (M_sm + M_r) := by nlinarith [hChm_pos]
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hstep hpos2) (Nat.cast_nonneg (m + 1))
      linarith
    exact hle1.trans (by nlinarith [mul_nonneg (add_nonneg hMsm hMr) hA])
  -- PART 3: Combine Parts 1 & 2 for the commutator and lift to the common constant `C`!
  have hCh_pos : 0 ≤ C_half := by positivity
  have hC_ge : C_half * (M_sm + M_r) * A ≤ ((m + 1 : ℕ) : ℝ) * (2 * C_half) * (M_sm + M_r) * A := by
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
    have h1 : C_half ≤ ((m + 1 : ℕ) : ℝ) * (2 * C_half) := by nlinarith
    have := mul_le_mul_of_nonneg_right h1 (mul_nonneg (add_nonneg hMsm hMr) hA)
    linarith
  refine ⟨hmLeRaw_mono_bound (by positivity) hC_ge hpart1,
    hmLeRaw_mono_bound (by positivity) hC_ge hpart2, ?_⟩
  have hneg := hmLeRaw_smul (-1 : ℝ) (by positivity) hpart2
  have h1_int : IntegrableOn (cylProj N S (fun q => (c_sm q + c_r q) * dxRaw f q))
      (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume := by
    show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hpart1.1
  have h2_int : IntegrableOn (fun q => (-1 : ℝ) * ((c_sm q + c_r q) * dxRaw (cylProj N S f) q))
      (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume := by
    show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hneg.1
  have hdiff := hmLeRaw_add hlo (by positivity) (by positivity) h1_int h2_int hpart1 hneg
  have hrew : (fun q => cylProj N S (fun p => (c_sm p + c_r p) * dxRaw f p) q +
        (-1 : ℝ) * ((c_sm q + c_r q) * dxRaw (cylProj N S f) q)) =
      fun q => cylProj N S (fun p => (c_sm p + c_r p) * dxRaw f p) q -
        (c_sm q + c_r q) * dxRaw (cylProj N S f) q := funext fun _ => by ring
  rw [hrew] at hdiff
  refine hmLeRaw_mono_bound (by positivity) ?_ hdiff
  rw [abs_neg, abs_one, one_mul]
  exact le_of_eq (by ring)

end SQG.Cyl
