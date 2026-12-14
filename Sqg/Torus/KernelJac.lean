/-
`sqg.tex`, Section 5.5: the kernel bound
`|D𝒰f(0)| ≤ C ∫ |z|^{-3} |f(z)| dz ≤ C A ∫ |z|^{-1} dz`
for a smooth periodic `f` that vanishes near the origin and satisfies `|f(z)| ≤ A |z|²` on the
period square.

The proof uses the kernel representation `velKernel_repr`, the smoothness of the kernel away
from the lattice (`velKernel_contDiffOn`) and the estimate (e:k) at order one
(`velKernel_bound`). Apart from those, everything in this file is proved.
-/
import Sqg.Torus.KernelRepr
import Sqg.Skeleton.Strip

open Real Set MeasureTheory Metric
open scoped ContDiff

noncomputable section

-- This is the project-wide value (`lakefile.toml`); it is repeated here so that the file also
-- compiles with a bare `lake env lean`.
set_option maxSynthPendingDepth 3

namespace SQG

/-! ### Integrability of `|y|⁻¹` on the period square -/

/-- `|t|^{-1/2}` is integrable on `[-π, π]`. -/
lemma integrableOn_inv_sqrt_abs : IntegrableOn (fun t : ℝ => (√|t|)⁻¹) (Icc (-π) π) := by
  have hpi : (0 : ℝ) ≤ π := pi_pos.le
  have h1 : IntervalIntegrable (fun t : ℝ => (√|t|)⁻¹) volume 0 π := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := π)
      (r := -(1 / 2)) (by norm_num)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi] at h ⊢
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioc
    simp only
    rw [abs_of_pos ht.1, Real.sqrt_eq_rpow, Real.rpow_neg ht.1.le]
  have h2 : IntervalIntegrable (fun t : ℝ => (√|t|)⁻¹) volume 0 (-π) := by
    rw [IntervalIntegrable.iff_comp_neg (by simp)]
    simpa using h1
  have h3 : IntervalIntegrable (fun t : ℝ => (√|t|)⁻¹) volume (-π) π := h2.symm.trans h1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at h3
  exact (integrableOn_Icc_iff_integrableOn_Ioc (by simp)).2 h3

/-- Almost every point of the plane is off the two coordinate axes. -/
lemma ae_fst_ne_zero_and_snd_ne_zero : ∀ᵐ y : ℝ × ℝ, y.1 ≠ 0 ∧ y.2 ≠ 0 := by
  have h1 : (volume : Measure (ℝ × ℝ)) (({0} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
  have h2 : (volume : Measure (ℝ × ℝ)) ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_union_null h1 h2)
  intro y hy
  simp only [mem_ofPred_eq, not_and_or, not_not] at hy
  rcases hy with h | h
  · left; exact ⟨h, mem_univ _⟩
  · right; exact ⟨mem_univ _, h⟩

lemma continuous_elen : Continuous elen := by
  unfold elen
  fun_prop

lemma elen_nonneg (z : ℝ × ℝ) : 0 ≤ elen z := Real.sqrt_nonneg _

lemma elen_neg (z : ℝ × ℝ) : elen (-z) = elen z := by
  simp [elen]

lemma elen_sq (z : ℝ × ℝ) : elen z ^ 2 = z.1 ^ 2 + z.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma elen_pos {z : ℝ × ℝ} (hz : z ≠ 0) : 0 < elen z := by
  apply Real.sqrt_pos.2
  have h : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (Prod.ext h.1 h.2)
  rcases h with h | h
  · have := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg z.2]
  · have := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg z.1]

/-- **`|y|⁻¹` is integrable on the period square.** -/
theorem integrableOn_inv_elen_cell : IntegrableOn (fun y => (elen y)⁻¹) cell := by
  have hg := integrableOn_inv_sqrt_abs
  have hprod : Integrable (fun y : ℝ × ℝ => (√|y.1|)⁻¹ * (√|y.2|)⁻¹)
      ((volume.restrict (Icc (-π) π)).prod (volume.restrict (Icc (-π) π))) :=
    Integrable.mul_prod hg hg
  rw [Measure.prod_restrict] at hprod
  unfold IntegrableOn cell
  rw [Measure.volume_eq_prod]
  refine Integrable.mono' hprod ?_ ?_
  · exact (continuous_elen.measurable.inv).aestronglyMeasurable
  · refine ae_restrict_of_ae ?_
    have hae := ae_fst_ne_zero_and_snd_ne_zero
    rw [Measure.volume_eq_prod] at hae
    filter_upwards [hae] with y hy
    have h1 : 0 < |y.1| := abs_pos.2 hy.1
    have h2 : 0 < |y.2| := abs_pos.2 hy.2
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (elen_nonneg y)), ← mul_inv,
      ← Real.sqrt_mul h1.le]
    apply inv_anti₀ (Real.sqrt_pos.2 (mul_pos h1 h2))
    unfold elen
    apply Real.sqrt_le_sqrt
    nlinarith [sq_abs y.1, sq_abs y.2, sq_nonneg (|y.1| - |y.2|)]

/-! ### Geometry: the period square and the lattice -/

lemma isCompact_cell : IsCompact cell := isCompact_Icc.prod isCompact_Icc

lemma measurableSet_cell : MeasurableSet cell := measurableSet_Icc.prod measurableSet_Icc

lemma norm_le_pi_of_mem_cell {y : ℝ × ℝ} (hy : y ∈ cell) : ‖y‖ ≤ π := by
  rw [Prod.norm_def]
  exact max_le (abs_le.2 ⟨hy.1.1, hy.1.2⟩) (abs_le.2 ⟨hy.2.1, hy.2.2⟩)

lemma neg_mem_cell {y : ℝ × ℝ} (hy : y ∈ cell) : -y ∈ cell := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hy
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [Prod.fst_neg, Prod.snd_neg] <;> linarith

/-- The open annulus `r < |w|_∞ < 2π`. -/
def annulus (r : ℝ) : Set (ℝ × ℝ) := {w | r < ‖w‖ ∧ ‖w‖ < 2 * π}

lemma isOpen_annulus (r : ℝ) : IsOpen (annulus r) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- The annulus `r < |w|_∞ < 2π` contains no point of the lattice of periods. -/
lemma annulus_subset_offLattice {r : ℝ} (hr : 0 ≤ r) : annulus r ⊆ offLattice := by
  intro w hw n hn
  subst hn
  by_cases h0 : n = 0
  · subst h0
    have h : latticePt 0 = 0 := by
      ext <;> simp [latticePt]
    have hw1 : r < ‖latticePt 0‖ := hw.1
    rw [h, norm_zero] at hw1
    linarith
  · have h2pi : (0 : ℝ) < 2 * π := by positivity
    have key : 2 * π ≤ ‖latticePt n‖ := by
      have hn' : n.1 ≠ 0 ∨ n.2 ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 (Prod.ext h.1 h.2)
      rw [Prod.norm_def]
      rcases hn' with h | h
      · refine le_trans ?_ (le_max_left _ _)
        have h1 : (1 : ℝ) ≤ |(n.1 : ℝ)| := by exact_mod_cast Int.one_le_abs h
        simp only [latticePt, Real.norm_eq_abs]
        rw [abs_mul, abs_of_pos h2pi]
        nlinarith
      · refine le_trans ?_ (le_max_right _ _)
        have h1 : (1 : ℝ) ≤ |(n.2 : ℝ)| := by exact_mod_cast Int.one_le_abs h
        simp only [latticePt, Real.norm_eq_abs]
        rw [abs_mul, abs_of_pos h2pi]
        nlinarith
    linarith [hw.2]

/-! ### Differentiating the kernel integral away from the singularity -/

/-- If the singularity is cut out, one may differentiate the kernel integral under the integral
sign at the origin. -/
lemma hasFDerivAt_kernel_integral {f : ℝ × ℝ → ℝ} (hf : Continuous f) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) :
    HasFDerivAt (fun x => ∫ y in cell \ ball (0 : ℝ × ℝ) r, f y • velKernel (x - y))
      (∫ y in cell \ ball (0 : ℝ × ℝ) r, f y • fderiv ℝ velKernel (0 - y)) 0 := by
  have hS : IsCompact (cell \ ball (0 : ℝ × ℝ) r) := isCompact_cell.diff isOpen_ball
  have hsub : ∀ p ∈ ball (0 : ℝ × ℝ) (r / 2), ∀ y ∈ cell \ ball (0 : ℝ × ℝ) r,
      p - y ∈ annulus (r / 4) := by
    intro p hp y hy
    have hp' : ‖p‖ < r / 2 := by simpa using hp
    have hy1 : ‖y‖ ≤ π := norm_le_pi_of_mem_cell hy.1
    have hy2 : r ≤ ‖y‖ := by
      have := hy.2
      simpa using this
    have h1 : ‖y‖ - ‖p‖ ≤ ‖p - y‖ := by
      rw [← norm_neg (p - y), neg_sub]
      exact norm_sub_norm_le y p
    have h2 : ‖p - y‖ ≤ ‖p‖ + ‖y‖ := norm_sub_le p y
    refine ⟨by linarith, ?_⟩
    have := pi_gt_three
    linarith
  have hopen := isOpen_annulus (r / 4)
  have hk : ContDiffOn ℝ ∞ velKernel (annulus (r / 4)) :=
    velKernel_contDiffOn.mono (annulus_subset_offLattice (by positivity))
  have hkc : ContinuousOn velKernel (annulus (r / 4)) := hk.continuousOn
  have hk'c : ContinuousOn (fderiv ℝ velKernel) (annulus (r / 4)) :=
    hk.continuousOn_fderiv_of_isOpen hopen (by simp)
  have hmaps : MapsTo (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1 - q.2)
      (ball (0 : ℝ × ℝ) (r / 2) ×ˢ (cell \ ball (0 : ℝ × ℝ) r)) (annulus (r / 4)) :=
    fun q hq => hsub q.1 hq.1 q.2 hq.2
  have hsubc : ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1 - q.2)
      (ball (0 : ℝ × ℝ) (r / 2) ×ˢ (cell \ ball (0 : ℝ × ℝ) r)) :=
    (continuous_fst.sub continuous_snd).continuousOn
  have hfc : ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) => f q.2)
      (ball (0 : ℝ × ℝ) (r / 2) ×ˢ (cell \ ball (0 : ℝ × ℝ) r)) :=
    (hf.comp continuous_snd).continuousOn
  have hΦ : ContinuousOn (Function.uncurry fun (p y : ℝ × ℝ) => f y • velKernel (p - y))
      (ball (0 : ℝ × ℝ) (r / 2) ×ˢ (cell \ ball (0 : ℝ × ℝ) r)) :=
    hfc.smul (hkc.comp hsubc hmaps)
  have hΦ' : ContinuousOn
      (Function.uncurry fun (p y : ℝ × ℝ) => f y • fderiv ℝ velKernel (p - y))
      (ball (0 : ℝ × ℝ) (r / 2) ×ˢ (cell \ ball (0 : ℝ × ℝ) r)) :=
    hfc.smul (hk'c.comp hsubc hmaps)
  have hd : ∀ p ∈ ball (0 : ℝ × ℝ) (r / 2), ∀ y ∈ cell \ ball (0 : ℝ × ℝ) r,
      HasFDerivWithinAt (fun p => f y • velKernel (p - y))
        (f y • fderiv ℝ velKernel (p - y)) (ball (0 : ℝ × ℝ) (r / 2)) p := by
    intro p hp y hy
    have hdiff : DifferentiableAt ℝ velKernel (p - y) :=
      (hk.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds (hsub p hp y hy))
    have h1 : HasFDerivAt (fun p => velKernel (p - y)) (fderiv ℝ velKernel (p - y)) p := by
      have h := HasFDerivAt.comp p (g := velKernel) (f := fun p => p - y) hdiff.hasFDerivAt
        ((hasFDerivAt_id p).sub_const y)
      simp only [ContinuousLinearMap.comp_id] at h
      exact h
    exact (h1.const_smul (f y)).hasFDerivWithinAt
  have h0 : (0 : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) (r / 2) := mem_ball_self (by positivity)
  have := hasFDerivWithinAt_setIntegral (μ := (volume : Measure (ℝ × ℝ)))
    (convex_ball (0 : ℝ × ℝ) (r / 2)) hS hΦ hd hΦ' h0
  exact this.hasFDerivAt (isOpen_ball.mem_nhds h0)

/-! ### The matrix norm and the operator norm -/

/-- The Euclidean norm of the entries of the Jacobian matrix is at most twice the operator norm
of the derivative. -/
lemma frob_jac_le (v : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : frob (jac v z) ≤ 2 * ‖fderiv ℝ v z‖ := by
  have h10 : ‖fderiv ℝ v z (1, 0)‖ ≤ ‖fderiv ℝ v z‖ := by
    have h := (fderiv ℝ v z).le_opNorm (1, 0)
    have h1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    rwa [h1, mul_one] at h
  have h01 : ‖fderiv ℝ v z (0, 1)‖ ≤ ‖fderiv ℝ v z‖ := by
    have h := (fderiv ℝ v z).le_opNorm (0, 1)
    have h1 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    rwa [h1, mul_one] at h
  have a1 : |(fderiv ℝ v z (1, 0)).1| ≤ ‖fderiv ℝ v z‖ :=
    le_trans (by rw [Prod.norm_def]; exact le_max_left _ _) h10
  have a2 : |(fderiv ℝ v z (1, 0)).2| ≤ ‖fderiv ℝ v z‖ :=
    le_trans (by rw [Prod.norm_def]; exact le_max_right _ _) h10
  have a3 : |(fderiv ℝ v z (0, 1)).1| ≤ ‖fderiv ℝ v z‖ :=
    le_trans (by rw [Prod.norm_def]; exact le_max_left _ _) h01
  have a4 : |(fderiv ℝ v z (0, 1)).2| ≤ ‖fderiv ℝ v z‖ :=
    le_trans (by rw [Prod.norm_def]; exact le_max_right _ _) h01
  have hL : 0 ≤ ‖fderiv ℝ v z‖ := norm_nonneg _
  have b1 := sq_le_sq' (abs_le.1 a1).1 (abs_le.1 a1).2
  have b2 := sq_le_sq' (abs_le.1 a2).1 (abs_le.1 a2).2
  have b3 := sq_le_sq' (abs_le.1 a3).1 (abs_le.1 a3).2
  have b4 := sq_le_sq' (abs_le.1 a4).1 (abs_le.1 a4).2
  unfold frob
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  simp only [jac, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  nlinarith

/-! ### The bound -/

/-- **The kernel bound used in Section 5.5** (a consequence of (e:k) at order one). If `f` is
smooth and periodic, vanishes near the origin, and `|f(z)| ≤ A |z|²` on the period square,
then `|D𝒰f(0)| ≤ C A` with a universal constant `C`. In the paper:
`|D𝒰 f(0)| ≤ C ∫ |z|^{-3} |f(z)| dz ≤ C A ∫ |z|^{-1} dz`. -/
theorem jac_velocity_le_of_quadratic :
    ∃ C : ℝ, ∀ (f : ℝ × ℝ → ℝ) (v : ℝ × ℝ → ℝ × ℝ) (A : ℝ),
      ContDiff ℝ ∞ f → Periodic2 f →
      (∃ ρ > 0, ∀ z : ℝ × ℝ, |z.1| < ρ → |z.2| < ρ → f z = 0) →
      (∀ z : ℝ × ℝ, |z.1| ≤ π → |z.2| ≤ π → |f z| ≤ A * (z.1 ^ 2 + z.2 ^ 2)) →
      IsSQGVelocity f v → frob (jac v 0) ≤ C * A := by
  obtain ⟨C, hC⟩ := velKernel_bound
  refine ⟨2 * (C ^ 2 * ∫ y in cell, (elen y)⁻¹), ?_⟩
  rintro f v A hf hper ⟨ρ, hρ, hvan⟩ hquad hv
  -- `A` is nonnegative
  have hA : 0 ≤ A := by
    by_contra hneg
    push Not at hneg
    have h1 := hquad (π, π) (by simp) (by simp)
    have h2 : A * (π ^ 2 + π ^ 2) < 0 :=
      mul_neg_of_neg_of_pos hneg (by positivity)
    linarith [abs_nonneg (f (π, π))]
  have hI : 0 ≤ ∫ y in cell, (elen y)⁻¹ :=
    integral_nonneg fun y => inv_nonneg.2 (elen_nonneg y)
  -- the radius of the excised ball
  set r : ℝ := min ρ 1 with hrdef
  have hr : 0 < r := lt_min hρ one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hrρ : r ≤ ρ := min_le_left _ _
  have hvan' : ∀ z : ℝ × ℝ, ‖z‖ < r → f z = 0 := by
    intro z hz
    rw [Prod.norm_def] at hz
    exact hvan z (lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hz hrρ))
      (lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hz hrρ))
  -- near the origin, the velocity is the kernel integral with the singularity cut out
  have hveq : ∀ x ∈ ball (0 : ℝ × ℝ) r,
      v x = ∫ y in cell \ ball (0 : ℝ × ℝ) r, f y • velKernel (x - y) := by
    intro x hx
    have hfx : f x = 0 := hvan' x (by simpa using hx)
    have h1 := (velKernel_repr hf hper hv x).2
    simp only [hfx, sub_zero] at h1
    rw [h1]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_cell sdiff_subset ?_
    intro y hy
    have hyb : y ∈ ball (0 : ℝ × ℝ) r := by
      by_contra hnb
      exact hy.2 ⟨hy.1, hnb⟩
    rw [hvan' y (by simpa using hyb), zero_smul]
  have hder := hasFDerivAt_kernel_integral hf.continuous hr hr1
  have hder' : HasFDerivAt v
      (∫ y in cell \ ball (0 : ℝ × ℝ) r, f y • fderiv ℝ velKernel (0 - y)) 0 := by
    refine hder.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with x hx
    exact hveq x hx
  -- the bound for the derivative
  have hint : IntegrableOn (fun y => A * (C ^ 2 * (elen y)⁻¹)) cell :=
    (integrableOn_inv_elen_cell.const_mul (C ^ 2)).const_mul A
  have hSmeas : MeasurableSet (cell \ ball (0 : ℝ × ℝ) r) :=
    measurableSet_cell.diff measurableSet_ball
  have hpt : ∀ y ∈ cell \ ball (0 : ℝ × ℝ) r,
      ‖f y • fderiv ℝ velKernel (0 - y)‖ ≤ A * (C ^ 2 * (elen y)⁻¹) := by
    intro y hy
    have hyr : r ≤ ‖y‖ := by
      have := hy.2
      simpa using this
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hyr
      linarith
    have hpos : 0 < elen y := elen_pos hy0
    have hk := hC 1 (-y) (neg_mem_cell hy.1) (neg_ne_zero.2 hy0)
    rw [norm_iteratedFDeriv_one, elen_neg] at hk
    simp only [Nat.factorial_one, Nat.cast_one, mul_one] at hk
    have hfq : |f y| ≤ A * elen y ^ 2 := by
      rw [elen_sq]
      exact hquad y (abs_le.2 ⟨hy.1.1.1, hy.1.1.2⟩) (abs_le.2 ⟨hy.1.2.1, hy.1.2.2⟩)
    rw [norm_smul, Real.norm_eq_abs, zero_sub]
    calc |f y| * ‖fderiv ℝ velKernel (-y)‖
        ≤ (A * elen y ^ 2) * (C ^ (1 + 1) / elen y ^ (1 + 2)) :=
          mul_le_mul hfq hk (norm_nonneg _) (le_trans (abs_nonneg _) hfq)
      _ = A * (C ^ 2 * (elen y)⁻¹) := by
          field_simp
  have hnorm : ‖fderiv ℝ v 0‖ ≤ A * (C ^ 2 * ∫ y in cell, (elen y)⁻¹) := by
    rw [hder'.fderiv]
    calc ‖∫ y in cell \ ball (0 : ℝ × ℝ) r, f y • fderiv ℝ velKernel (0 - y)‖
        ≤ ∫ y in cell \ ball (0 : ℝ × ℝ) r, A * (C ^ 2 * (elen y)⁻¹) :=
          norm_integral_le_of_norm_le (hint.mono_set sdiff_subset)
            (ae_restrict_of_forall_mem hSmeas hpt)
      _ ≤ ∫ y in cell, A * (C ^ 2 * (elen y)⁻¹) := by
          refine setIntegral_mono_set hint ?_ (Filter.Eventually.of_forall sdiff_subset)
          exact Filter.Eventually.of_forall fun y =>
            mul_nonneg hA (mul_nonneg (sq_nonneg C) (inv_nonneg.2 (elen_nonneg y)))
      _ = A * (C ^ 2 * ∫ y in cell, (elen y)⁻¹) := by
          rw [integral_const_mul, integral_const_mul]
  calc frob (jac v 0) ≤ 2 * ‖fderiv ℝ v 0‖ := frob_jac_le v 0
    _ ≤ 2 * (A * (C ^ 2 * ∫ y in cell, (elen y)⁻¹)) := by linarith
    _ = 2 * (C ^ 2 * ∫ y in cell, (elen y)⁻¹) * A := by ring

end SQG
