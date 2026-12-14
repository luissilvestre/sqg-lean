/-
General lemmas used in `Sqg/Torus/Kernel.lean`. (They live in the namespace `SQG.KernelAux` to
avoid name clashes with other files of the project.)

* `SQG.KernelAux.exists_iteratedFDeriv_bound_of_analyticAt`: a function analytic at a point has iterated
  derivatives bounded by `C^(n+1) n!` there (Cauchy estimates, from the power series).
* `SQG.KernelAux.iteratedFDeriv_tsum_of_isOpen`, `SQG.KernelAux.contDiffOn_tsum_of_isOpen`: a series of smooth
  functions on a preconnected open set, with summable bounds for all derivatives, is smooth and
  can be differentiated term by term.
* `SQG.KernelAux.summable_inv_norm_pow_int2`: `∑ ‖n‖^(-s)` over `ℤ × ℤ` converges for `s ≥ 3`.
* `SQG.KernelAux.analyticAt_sqrt`: the square root is analytic at positive numbers.
-/
import Mathlib

open Filter Topology Set
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace SQG.KernelAux

section Analytic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]

/-- **Cauchy estimates.** If `f` is analytic at `x`, its iterated derivatives at `x` are bounded
by `C^(n+1) n!`. -/
theorem exists_iteratedFDeriv_bound_of_analyticAt {f : E → F} {x : E} (hf : AnalyticAt ℝ f x) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ‖iteratedFDeriv ℝ n f x‖ ≤ C ^ (n + 1) * (n.factorial : ℝ) := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨ρ, hρ0, hρr⟩ : ∃ ρ : ℝ≥0, 0 < ρ ∧ (ρ : ℝ≥0∞) < r := by
    obtain ⟨ρ, h0, h1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
    exact ⟨ρ, by exact_mod_cast h0, h1⟩
  obtain ⟨M, hM, hbound⟩ := p.norm_mul_pow_le_of_lt_radius (hρr.trans_le hp.r_le)
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ0
  refine ⟨max 1 (max M (ρ : ℝ)⁻¹), le_max_left _ _, fun n => ?_⟩
  set C := max 1 (max M (ρ : ℝ)⁻¹)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hCM : M ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCρ : (ρ : ℝ)⁻¹ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hpn : ‖p n‖ ≤ C ^ (n + 1) := by
    have h1 : ‖p n‖ ≤ M * ((ρ : ℝ)⁻¹) ^ n := by
      have := hbound n
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hρ' n)]
      exact this
    calc ‖p n‖ ≤ M * ((ρ : ℝ)⁻¹) ^ n := h1
      _ ≤ C * C ^ n := by gcongr
      _ = C ^ (n + 1) := by ring
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [hp.iteratedFDeriv_eq_sum_of_completeSpace]
  have hprod : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  calc ‖∑ σ : Equiv.Perm (Fin n), p n (fun i => v (σ i))‖
      ≤ ∑ σ : Equiv.Perm (Fin n), ‖p n (fun i => v (σ i))‖ := norm_sum_le _ _
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ‖p n‖ * ∏ i, ‖v i‖ := by
        refine Finset.sum_le_sum fun σ _ => ?_
        refine ((p n).le_opNorm _).trans_eq ?_
        rw [Equiv.prod_comp σ (fun i => ‖v i‖)]
    _ = (n.factorial : ℝ) * (‖p n‖ * ∏ i, ‖v i‖) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_perm]
    _ ≤ (n.factorial : ℝ) * (C ^ (n + 1) * ∏ i, ‖v i‖) := by gcongr
    _ = C ^ (n + 1) * (n.factorial : ℝ) * ∏ i, ‖v i‖ := by ring

/-- The square root is analytic at positive numbers. -/
theorem analyticAt_sqrt {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have h : AnalyticAt ℝ (fun y : ℝ => Real.exp (Real.log y * (1 / 2))) x := by
    have h1 : AnalyticAt ℝ (fun y : ℝ => Real.log y * (1 / 2)) x :=
      (analyticAt_id.log hx).mul analyticAt_const
    exact h1.rexp
  refine h.congr ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]

end Analytic

section Series

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]

theorem hasFDerivAt_iteratedFDeriv_tsum_aux {U : Set E} (hU : IsOpen U) (hpc : IsPreconnected U)
    {f : ι → E → F} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) {v : ℕ → ι → ℝ}
    (hv : ∀ k, Summable (v k))
    (h : ∀ k i x, x ∈ U → ‖iteratedFDeriv ℝ k (f i) x‖ ≤ v k i) (k : ℕ)
    (hk : ∀ x ∈ U, iteratedFDeriv ℝ k (fun y => ∑' i, f i y) x
      = ∑' i, iteratedFDeriv ℝ k (f i) x)
    {x : E} (hx : x ∈ U) :
    HasFDerivAt (iteratedFDeriv ℝ k (fun y => ∑' i, f i y))
      (∑' i, fderiv ℝ (iteratedFDeriv ℝ k (f i)) x) x := by
  have key : HasFDerivAt (fun y => ∑' i, iteratedFDeriv ℝ k (f i) y)
      (∑' i, fderiv ℝ (iteratedFDeriv ℝ k (f i)) x) x := by
    refine hasFDerivAt_tsum_of_isPreconnected (hv (k + 1)) hU hpc (fun i y hy => ?_)
      (fun i y hy => ?_) hx ?_ hx
    · exact (((hf i).contDiffAt (hU.mem_nhds hy)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top k)).hasFDerivAt
    · rw [norm_fderiv_iteratedFDeriv]; exact h (k + 1) i y hy
    · exact Summable.of_norm_bounded (hv k) (fun i => h k i x hx)
  refine key.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hx] with y hy using hk y hy

/-- Term by term differentiation of a series of smooth functions on a preconnected open set,
with summable bounds for all the derivatives. -/
theorem iteratedFDeriv_tsum_of_isOpen {U : Set E} (hU : IsOpen U) (hpc : IsPreconnected U)
    {f : ι → E → F} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) {v : ℕ → ι → ℝ}
    (hv : ∀ k, Summable (v k))
    (h : ∀ k i x, x ∈ U → ‖iteratedFDeriv ℝ k (f i) x‖ ≤ v k i) (k : ℕ) :
    ∀ x ∈ U, iteratedFDeriv ℝ k (fun y => ∑' i, f i y) x
      = ∑' i, iteratedFDeriv ℝ k (f i) x := by
  induction k with
  | zero =>
    intro x hx
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.map_tsum
  | succ k ih =>
    intro x hx
    have hd := hasFDerivAt_iteratedFDeriv_tsum_aux hU hpc hf hv h k ih hx
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    rw [hd.fderiv]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E)
      F).symm.toContinuousLinearEquiv.map_tsum

/-- A series of smooth functions on a preconnected open set, with summable bounds for all the
derivatives, is smooth. -/
theorem contDiffOn_tsum_of_isOpen {U : Set E} (hU : IsOpen U) (hpc : IsPreconnected U)
    {f : ι → E → F} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) {v : ℕ → ι → ℝ}
    (hv : ∀ k, Summable (v k))
    (h : ∀ k i x, x ∈ U → ‖iteratedFDeriv ℝ k (f i) x‖ ≤ v k i) :
    ContDiffOn ℝ ∞ (fun y => ∑' i, f i y) U := by
  refine contDiffOn_of_differentiableOn fun m _ => ?_
  have hm : DifferentiableOn ℝ (iteratedFDeriv ℝ m (fun y => ∑' i, f i y)) U := fun x hx =>
    (hasFDerivAt_iteratedFDeriv_tsum_aux hU hpc hf hv h m
      (iteratedFDeriv_tsum_of_isOpen hU hpc hf hv h m) hx).differentiableAt.differentiableWithinAt
  exact hm.congr fun x hx => iteratedFDerivWithin_of_isOpen m hU hx

/-- A bound for the derivatives of the sum of the series. -/
theorem norm_iteratedFDeriv_tsum_le_of_isOpen {U : Set E} (hU : IsOpen U)
    (hpc : IsPreconnected U)
    {f : ι → E → F} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) {v : ℕ → ι → ℝ}
    (hv : ∀ k, Summable (v k))
    (h : ∀ k i x, x ∈ U → ‖iteratedFDeriv ℝ k (f i) x‖ ≤ v k i) (k : ℕ) {x : E} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ k (fun y => ∑' i, f i y) x‖ ≤ ∑' i, v k i := by
  rw [iteratedFDeriv_tsum_of_isOpen hU hpc hf hv h k x hx]
  exact tsum_of_norm_bounded (hv k).hasSum fun i => h k i x hx

end Series

section Lattice

/-- `∑ ‖n‖^(-s)` over `ℤ × ℤ` converges for `s ≥ 3`. -/
theorem summable_inv_norm_pow_int2 {s : ℕ} (hs : 3 ≤ s) :
    Summable fun n : ℤ × ℤ => ((‖n‖ : ℝ) ^ s)⁻¹ := by
  have h := EisensteinSeries.summable_one_div_norm_rpow (k := s)
    (by exact_mod_cast (by omega : 2 < s))
  rw [← (finTwoArrowEquiv ℤ).symm.summable_iff] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
  congr 2
  rw [EisensteinSeries.norm_eq_max_natAbs, Prod.norm_def]
  simp [Int.norm_eq_abs, Nat.cast_natAbs]

/-- Bounded sets of `ℤ × ℤ` are finite. -/
theorem finite_norm_lt_int2 (M : ℝ) : {n : ℤ × ℤ | ‖n‖ < M}.Finite := by
  have : {n : ℤ × ℤ | ‖n‖ < M} = Metric.ball 0 M := by ext; simp
  rw [this]
  exact ((isCompact_closedBall (0 : ℤ × ℤ) M).finite_of_discrete).subset Metric.ball_subset_closedBall

end Lattice

end SQG.KernelAux
