/-
No `C^1` retraction of the closed unit ball onto the unit sphere
(Milnor 1978 / Rogers 1980 volume argument).

Sketch: if `g` is such a retraction, the maps `φ_t x = x + t (g x - x)` are, for small `t ≥ 0`,
`C^1` diffeomorphisms of the open unit ball onto itself with positive Jacobian, so
`∫_B det (1 + t (Dg - 1)) = vol B`. The integrand is, for each `x`, a polynomial of degree
`≤ dim E` in `t`, so its value at `t = 1`, namely `det Dg(x) = 0` (as `g` takes values in the
sphere), is a fixed linear combination (Lagrange interpolation, weights summing to `1`) of its
values at `dim E + 1` small nodes. Integrating gives `0 = vol B`, a contradiction.
-/
import Mathlib

open Set Metric MeasureTheory

namespace SQG.Brouwer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `t ↦ det (1 + t A)` is a polynomial of degree at most `dim E`. -/
theorem exists_poly_det (A : E →ₗ[ℝ] E) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ Module.finrank ℝ E ∧
      ∀ t : ℝ, P.eval t = LinearMap.det (LinearMap.id + t • A) := by
  classical
  let b := Module.finBasis ℝ E
  let M := LinearMap.toMatrix b b A
  refine ⟨Matrix.det ((Polynomial.X : Polynomial ℝ) • M.map Polynomial.C +
    (1 : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ).map Polynomial.C), ?_, ?_⟩
  · simpa using Polynomial.natDegree_det_X_add_C_le M 1
  · intro t
    rw [← LinearMap.det_toMatrix b, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [M, Matrix.one_apply, LinearMap.toMatrix_apply]
    by_cases h : i = j <;> simp [h, add_comm, mul_comm]

/-- Lagrange interpolation weights at nodes in `(0, δ)` computing the value at `1` of any
polynomial of degree at most `n`. -/
theorem exists_lagrange_weights (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (t c : Fin (n + 1) → ℝ), (∀ j, 0 < t j ∧ t j < δ) ∧ ∑ j, c j = 1 ∧
      ∀ P : Polynomial ℝ, P.natDegree ≤ n → P.eval 1 = ∑ j, c j * P.eval (t j) := by
  classical
  let t : Fin (n + 1) → ℝ := fun j => δ * ((j : ℝ) + 1) / (n + 2)
  have htinj : Function.Injective t := by
    intro i j hij
    simp only [t] at hij
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    field_simp at hij
    have : (i : ℝ) = j := by linarith
    exact Fin.ext (by exact_mod_cast this)
  have hinj : Set.InjOn t (Finset.univ : Finset (Fin (n + 1))) := htinj.injOn
  refine ⟨t, fun j => (Lagrange.basis Finset.univ t j).eval 1, ?_, ?_, ?_⟩
  · intro j
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hj : ((j : ℕ) : ℝ) + 1 < n + 2 := by
      have := j.2
      have : ((j : ℕ) : ℝ) < n + 1 := by exact_mod_cast this
      linarith
    constructor
    · simp only [t]; positivity
    · simp only [t]
      rw [div_lt_iff₀ h2]
      nlinarith
  · rw [← Polynomial.eval_finsetSum, Lagrange.sum_basis hinj Finset.univ_nonempty]
    simp
  · intro P hP
    have hdeg : P.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hP)
    conv_lhs => rw [Lagrange.eq_interpolate hinj hdeg]
    simp [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, mul_comm]
open scoped Topology

/-- If `‖A‖ ≤ M` and `0 ≤ t`, `t * M < 1`, then `det (1 + t A) > 0`. -/
theorem det_pos_of_norm_le (A : E →L[ℝ] E) (M t : ℝ) (hA : ‖A‖ ≤ M) (ht0 : 0 ≤ t)
    (htM : t * M < 1) : 0 < (ContinuousLinearMap.id ℝ E + t • A).det := by
  obtain ⟨P, -, hP⟩ := exists_poly_det (A : E →ₗ[ℝ] E)
  have hM0 : 0 ≤ M := (norm_nonneg A).trans hA
  have hne : ∀ s ∈ Icc 0 t, P.eval s ≠ 0 := by
    intro s hs h0
    rw [hP] at h0
    have hker := LinearMap.bot_lt_ker_of_det_eq_zero h0
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker.ne'
    have hv' : v + s • A v = 0 := by simpa using hv
    have h1 : ‖v‖ = s * ‖A v‖ := by
      have h := congrArg norm (eq_neg_of_add_eq_zero_left hv')
      rw [h, norm_neg, norm_smul, Real.norm_of_nonneg hs.1]
    have h2 : ‖A v‖ ≤ M * ‖v‖ := (A.le_opNorm v).trans (by gcongr)
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    nlinarith [mul_le_mul_of_nonneg_left h2 hs.1,
      mul_le_mul_of_nonneg_right hs.2 (mul_nonneg hM0 hvpos.le), mul_lt_mul_of_pos_right htM hvpos]
  have h0 : P.eval 0 = 1 := by rw [hP]; simp
  have ht : P.eval t = (ContinuousLinearMap.id ℝ E + t • A).det := by rw [hP]; rfl
  rw [← ht]
  by_contra hneg
  push Not at hneg
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht0 (f := fun s => P.eval s)
    P.continuous.continuousOn ⟨hneg, by rw [h0]; exact zero_le_one⟩
  exact hne s hs hs0

/-- Volume computation for the deformation `x ↦ x + t (g x - x)`, for small `t`. -/
theorem integral_det_eq [MeasurableSpace E] [BorelSpace E] (g : E → E) (U : Set E) (hU : IsOpen U)
    (hBU : closedBall (0 : E) 1 ⊆ U) (hg : ContDiffOn ℝ 1 g U)
    (hsph : ∀ x : E, ‖x‖ = 1 → g x = x) (hnorm : ∀ x : E, ‖x‖ ≤ 1 → ‖g x‖ = 1)
    (M : ℝ) (hM : ∀ x ∈ closedBall (0 : E) 1, ‖fderiv ℝ g x - ContinuousLinearMap.id ℝ E‖ ≤ M)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) (htM : t * M < 1) :
    ∫ x in ball (0 : E) 1,
      (ContinuousLinearMap.id ℝ E + t • (fderiv ℝ g x - ContinuousLinearMap.id ℝ E)).det
      = volume.real (ball (0 : E) 1) := by
  set φ : E → E := fun x => x + t • (g x - x) with hφ
  set φ' : E → E →L[ℝ] E := fun x =>
    ContinuousLinearMap.id ℝ E + t • (fderiv ℝ g x - ContinuousLinearMap.id ℝ E) with hφ'
  have hstrict : ∀ x ∈ U, HasStrictFDerivAt φ (φ' x) x := by
    intro x hx
    have h1 : HasStrictFDerivAt g (fderiv ℝ g x) x :=
      (hg.contDiffAt (hU.mem_nhds hx)).hasStrictFDerivAt_fderiv one_ne_zero
    exact (hasStrictFDerivAt_id x).add ((h1.sub (hasStrictFDerivAt_id x)).const_smul t)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self zero_le_one))
  have hLip : ∀ x ∈ closedBall (0 : E) 1, ∀ y ∈ closedBall (0 : E) 1,
      ‖(g y - y) - (g x - x)‖ ≤ M * ‖y - x‖ := by
    intro x hx y hy
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun z => g z - z)
      (f' := fun z => fderiv ℝ g z - ContinuousLinearMap.id ℝ E) (fun z hz => ?_) hM
      (convex_closedBall 0 1) hx hy
    have h1 : HasFDerivAt g (fderiv ℝ g z) z :=
      ((hg.contDiffAt (hU.mem_nhds (hBU hz))).differentiableAt one_ne_zero).hasFDerivAt
    exact (h1.sub (hasFDerivAt_id z)).hasFDerivWithinAt
  have hinj : InjOn φ (closedBall 0 1) := by
    intro x hx y hy hxy
    have h1 : y - x = -(t • ((g y - y) - (g x - x))) := by
      simp only [hφ] at hxy
      linear_combination (norm := module) (-1 : ℝ) • hxy
    have h2 : ‖y - x‖ ≤ t * (M * ‖y - x‖) := by
      have h := congrArg norm h1
      rw [norm_neg, norm_smul, Real.norm_of_nonneg ht0] at h
      calc ‖y - x‖ = t * ‖g y - y - (g x - x)‖ := h
        _ ≤ t * (M * ‖y - x‖) := by
          gcongr
          exact hLip x hx y hy
    have h3 : ‖y - x‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖y - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      nlinarith [mul_lt_mul_of_pos_right htM hpos]
    exact (sub_eq_zero.mp (norm_eq_zero.mp h3)).symm
  have hdetpos : ∀ x ∈ closedBall (0 : E) 1, 0 < (φ' x).det := fun x hx =>
    det_pos_of_norm_le _ M t (hM x hx) ht0 htM
  have hsub : φ '' ball (0 : E) 1 ⊆ ball 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_ball_zero_iff] at hx ⊢
    have hgx := hnorm x hx.le
    have : φ x = (1 - t) • x + t • g x := by simp only [hφ]; module
    rw [this]
    calc ‖(1 - t) • x + t • g x‖ ≤ ‖(1 - t) • x‖ + ‖t • g x‖ := norm_add_le _ _
      _ = (1 - t) * ‖x‖ + t * 1 := by
        rw [norm_smul, norm_smul, hgx, Real.norm_of_nonneg ht0,
          Real.norm_of_nonneg (by linarith)]
      _ < 1 := by nlinarith
  have hmaps : φ '' ball (0 : E) 1 = ball 0 1 := by
    refine Subset.antisymm hsub ?_
    have hopen : IsOpen (φ '' ball (0 : E) 1) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨x, hx, rfl⟩
      have hxU := hBU (ball_subset_closedBall hx)
      have hsurj : (φ' x).range = ⊤ := by
        have hne := (hdetpos x (ball_subset_closedBall hx)).ne'
        refine LinearMap.range_eq_top.mpr ?_
        intro y
        obtain ⟨z, hz⟩ := ((φ' x).toContinuousLinearEquivOfDetNeZero hne).surjective y
        exact ⟨z, by simpa using hz⟩
      rw [← (hstrict x hxU).map_nhds_eq_of_surj hsurj]
      exact Filter.image_mem_map (isOpen_ball.mem_nhds hx)
    refine (convex_ball (0 : E) 1).isPreconnected.subset_of_closure_inter_subset hopen
      ⟨φ 0, ?_, mem_image_of_mem φ (mem_ball_self one_pos)⟩ ?_
    · exact hsub (mem_image_of_mem φ (mem_ball_self one_pos))
    · rintro y ⟨hy, hyb⟩
      have hcomp : IsCompact (φ '' closedBall (0 : E) 1) :=
        (isCompact_closedBall 0 1).image_of_continuousOn (fun x hx =>
          (hstrict x (hBU hx)).hasFDerivAt.continuousAt.continuousWithinAt)
      have hy' : y ∈ φ '' closedBall (0 : E) 1 :=
        (closure_minimal (image_mono ball_subset_closedBall) hcomp.isClosed) hy
      obtain ⟨x, hx, rfl⟩ := hy'
      refine ⟨x, ?_, rfl⟩
      rw [mem_ball_zero_iff]
      rw [mem_closedBall_zero_iff] at hx
      rcases hx.lt_or_eq with h | h
      · exact h
      · exfalso
        have hfix : φ x = x := by simp [hφ, hsph x h]
        rw [hfix, mem_ball_zero_iff, h] at hyb
        exact lt_irrefl _ hyb
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
    (fun x hx => (hstrict x (hBU (ball_subset_closedBall hx))).hasFDerivAt.hasFDerivWithinAt)
    (hinj.mono ball_subset_closedBall) (fun _ => (1 : ℝ))
  rw [hmaps] at hcov
  have hcongr : ∫ x in ball (0 : E) 1, (φ' x).det = ∫ x in ball (0 : E) 1, |(φ' x).det| • (1 : ℝ) :=
    setIntegral_congr_fun measurableSet_ball (fun x hx => by
      simp [abs_of_pos (hdetpos x (ball_subset_closedBall hx))])
  rw [hcongr, ← hcov]
  simp

/-- There is no `C^1` map `g`, defined near the closed unit ball, which is the identity on the
unit sphere and maps the closed unit ball into the unit sphere. -/
theorem no_C1_retraction (g : E → E) (U : Set E) (hU : IsOpen U)
    (hBU : closedBall (0 : E) 1 ⊆ U) (hg : ContDiffOn ℝ 1 g U)
    (hsph : ∀ x : E, ‖x‖ = 1 → g x = x) (hnorm : ∀ x : E, ‖x‖ ≤ 1 → ‖g x‖ = 1) : False := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h := hnorm 0 (by simp)
    rw [Subsingleton.elim (g 0) 0, norm_zero] at h
    exact zero_ne_one h
  borelize E
  have hAcont : ContinuousOn (fun x => fderiv ℝ g x - ContinuousLinearMap.id ℝ E) U :=
    (hg.continuousOn_fderiv_of_isOpen hU le_rfl).sub continuousOn_const
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn (hAcont.mono hBU)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self zero_le_one))
  set δ : ℝ := 1 / (M + 1) with hδ
  have hδpos : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by linarith)]; linarith
  have hδM : δ * M < 1 := by rw [hδ, div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]; linarith
  obtain ⟨t, c, ht, hc, hP⟩ := exists_lagrange_weights (Module.finrank ℝ E) δ hδpos
  have hV : ∀ j, ∫ x in ball (0 : E) 1,
      (ContinuousLinearMap.id ℝ E + t j • (fderiv ℝ g x - ContinuousLinearMap.id ℝ E)).det
      = volume.real (ball (0 : E) 1) := fun j =>
    integral_det_eq g U hU hBU hg hsph hnorm M hM (t j) (ht j).1.le
      (lt_of_lt_of_le (ht j).2 hδ1)
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (ht j).2.le hM0) hδM)
  have hvol : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hint : ∀ j, IntegrableOn (fun x =>
      (ContinuousLinearMap.id ℝ E + t j • (fderiv ℝ g x - ContinuousLinearMap.id ℝ E)).det)
      (ball (0 : E) 1) := fun j =>
    Integrable.of_integral_ne_zero (by rw [hV j]; exact hvol.ne')
  have hzero : ∀ x ∈ ball (0 : E) 1, ∑ j, c j *
      (ContinuousLinearMap.id ℝ E + t j • (fderiv ℝ g x - ContinuousLinearMap.id ℝ E)).det = 0 := by
    intro x hx
    have hdet0 : (fderiv ℝ g x).det = 0 := by
      by_contra hne
      have hxU := hBU (ball_subset_closedBall hx)
      have hs : HasStrictFDerivAt g (fderiv ℝ g x) x :=
        (hg.contDiffAt (hU.mem_nhds hxU)).hasStrictFDerivAt_fderiv one_ne_zero
      have hsurj : (fderiv ℝ g x).range = ⊤ := by
        refine LinearMap.range_eq_top.mpr ?_
        intro y
        obtain ⟨z, hz⟩ := ((fderiv ℝ g x).toContinuousLinearEquivOfDetNeZero hne).surjective y
        exact ⟨z, by simpa using hz⟩
      have h1 : g '' ball (0 : E) 1 ∈ 𝓝 (g x) := by
        rw [← hs.map_nhds_eq_of_surj hsurj]
        exact Filter.image_mem_map (isOpen_ball.mem_nhds hx)
      have h2 : g '' ball (0 : E) 1 ⊆ sphere 0 1 := by
        rintro _ ⟨z, hz, rfl⟩
        simp [hnorm z (mem_ball_zero_iff.mp hz).le]
      have h3 : g x ∈ interior (sphere (0 : E) 1) :=
        mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset h1 h2)
      rw [interior_sphere'] at h3
      exact h3
    obtain ⟨P, hdeg, hPe⟩ := exists_poly_det
      ((fderiv ℝ g x - ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E)
    have h1 := hP P hdeg
    have h2 : P.eval 1 = 0 := by
      rw [hPe 1, ← hdet0]
      simp [ContinuousLinearMap.det]
    rw [h2] at h1
    rw [h1]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hPe (t j)]
    rfl
  have hsum : ∫ x in ball (0 : E) 1, ∑ j, c j *
      (ContinuousLinearMap.id ℝ E + t j • (fderiv ℝ g x - ContinuousLinearMap.id ℝ E)).det
      = volume.real (ball (0 : E) 1) := by
    rw [integral_finsetSum _ (fun j _ => (hint j).const_mul (c j))]
    simp_rw [integral_const_mul, hV, ← Finset.sum_mul, hc, one_mul]
  rw [setIntegral_congr_fun measurableSet_ball hzero] at hsum
  simp at hsum
  linarith

end SQG.Brouwer
