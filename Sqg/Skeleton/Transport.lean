/-
Scalars transported by a time dependent velocity on the torus (used in Sections 4 and 5
of `sqg.tex`), and the estimate for them used in Section 5.5.
-/
import Sqg.Defs

open Real Set
open scoped ContDiff NNReal Topology

noncomputable section

namespace SQG

/-- `f` is the scalar with initial value `f₀` transported by the velocity `u` on `[0, T]`:
`∂_t f + u · ∇f = 0`, `f(0) = f₀`. -/
structure IsTransported (T : ℝ) (u : ℝ → ℝ × ℝ → ℝ × ℝ) (f₀ : ℝ × ℝ → ℝ)
    (f : ℝ → ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => f p.1 p.2) (Icc 0 T ×ˢ univ)
  periodic : ∀ t ∈ Icc 0 T, Periodic2 (f t)
  init : f 0 = f₀
  eqn : ∀ t ∈ Ioo 0 T, ∀ x : ℝ × ℝ, deriv (fun s => f s x) t + fderiv ℝ (f t) x (u t x) = 0

/-- The value of a transported scalar at a fixed time is a smooth function. -/
theorem IsTransported.contDiff_slice {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ} {f₀ : ℝ × ℝ → ℝ}
    {f : ℝ → ℝ × ℝ → ℝ} (h : IsTransported T u f₀ f) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiff ℝ ∞ (f t) := by
  have h1 : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (t, z)) := contDiff_prodMk_right t
  have h2 := h.smooth.comp h1.contDiffOn (s := univ) (fun z _ => ⟨ht, mem_univ _⟩)
  exact contDiffOn_univ.mp h2

/-! ### Periodic functions -/

/-- A periodic function is invariant under translation by integer multiples of the periods. -/
theorem Periodic2.add_int {E : Type*} {g : ℝ × ℝ → E} (hg : Periodic2 g) (m n : ℤ)
    (y : ℝ × ℝ) : g (y + ((m : ℝ) * (2 * π), (n : ℝ) * (2 * π))) = g y := by
  have h1 : Function.Periodic (fun a => g (a, y.2 + n * (2 * π))) (2 * π) := fun a => (hg a _).1
  have h2 : Function.Periodic (fun b => g (y.1, b)) (2 * π) := fun b => (hg _ b).2
  have e1 := h1.int_mul m y.1
  have e2 := h2.int_mul n y.2
  change g (y.1 + m * (2 * π), y.2 + n * (2 * π)) = g y
  rw [e1, e2]

/-- Every point of the plane is an integer translate of a point of the period cell. -/
theorem exists_int_sub_mem_cell (x : ℝ × ℝ) : ∃ m n : ℤ,
    x - ((m : ℝ) * (2 * π), (n : ℝ) * (2 * π)) ∈ Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π) := by
  have hp : (0 : ℝ) < 2 * π := Real.two_pi_pos
  refine ⟨toIcoDiv hp 0 x.1, toIcoDiv hp 0 x.2, ?_, ?_⟩
  · have := toIcoMod_mem_Ico' hp x.1
    rw [toIcoMod, zsmul_eq_mul] at this
    exact Ico_subset_Icc_self this
  · have := toIcoMod_mem_Ico' hp x.2
    rw [toIcoMod, zsmul_eq_mul] at this
    exact Ico_subset_Icc_self this

/-! ### Bounds for a smooth periodic velocity -/

/-- A velocity which is smooth on `[0, T] × ℝ²` and periodic in space is bounded and
Lipschitz in space, uniformly in time. -/
theorem exists_velocity_bounds {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hper : ∀ t ∈ Icc 0 T, Periodic2 (u t)) :
    ∃ M L : ℝ≥0, (∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ M) ∧ ∀ t ∈ Icc 0 T, LipschitzWith L (u t) := by
  set U : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p => u p.1 p.2 with hU
  set S : Set (ℝ × (ℝ × ℝ)) := Icc 0 T ×ˢ univ with hS
  have hSu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hc1 : ContinuousOn (fderivWithin ℝ U S) S := hu.continuousOn_fderivWithin hSu (by simp)
  have hc0 : ContinuousOn U S := hu.continuousOn
  set K : Set (ℝ × (ℝ × ℝ)) := Icc 0 T ×ˢ (Icc 0 (2 * π) ×ˢ Icc 0 (2 * π)) with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hKS : K ⊆ S := prod_mono_right (subset_univ _)
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hc0.mono hKS)
  obtain ⟨L, hL⟩ := hKc.exists_bound_of_continuousOn (hc1.mono hKS)
  -- the derivative of a time slice
  have hslice : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ × ℝ, HasFDerivAt (u t)
      ((fderivWithin ℝ U S (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) x := by
    intro t ht x
    have h1 : HasFDerivWithinAt U (fderivWithin ℝ U S (t, x)) S (t, x) :=
      ((hu.differentiableOn (by simp)) (t, x) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
    have h2 : HasFDerivAt (fun y : ℝ × ℝ => (t, y)) (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) x :=
      hasFDerivAt_prodMk_right t x
    have h3 := h1.comp x h2.hasFDerivWithinAt (s := univ) (fun y _ => ⟨ht, mem_univ _⟩)
    exact hasFDerivWithinAt_univ.mp h3
  have hnorm : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ × ℝ, ‖u t x‖ ≤ M := by
    intro t ht x
    obtain ⟨m, n, hmn⟩ := exists_int_sub_mem_cell x
    have e := (hper t ht).add_int m n (x - ((m : ℝ) * (2 * π), (n : ℝ) * (2 * π)))
    rw [sub_add_cancel] at e
    rw [e]
    exact hM (t, x - ((m : ℝ) * (2 * π), (n : ℝ) * (2 * π))) ⟨ht, hmn⟩
  have hder : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ × ℝ, ‖fderiv ℝ (u t) x‖ ≤ L := by
    intro t ht x
    obtain ⟨m, n, hmn⟩ := exists_int_sub_mem_cell x
    set c : ℝ × ℝ := ((m : ℝ) * (2 * π), (n : ℝ) * (2 * π)) with hc
    have e1 : (fun y => u t (y + c)) = u t := funext fun y => (hper t ht).add_int m n y
    have e2 : fderiv ℝ (u t) x = fderiv ℝ (u t) (x - c) := by
      have := fderiv_comp_add_right (𝕜 := ℝ) (f := u t) (x := x - c) c
      rw [e1, sub_add_cancel] at this
      exact this.symm
    rw [e2, (hslice t ht (x - c)).fderiv]
    calc ‖(fderivWithin ℝ U S (t, x - c)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))‖
        ≤ ‖fderivWithin ℝ U S (t, x - c)‖ * ‖ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderivWithin ℝ U S (t, x - c)‖ * 1 := by
          gcongr
          exact ContinuousLinearMap.norm_inr_le_one _ _ _
      _ ≤ L := by
          rw [mul_one]
          exact hL (t, x - c) ⟨ht, hmn⟩
  refine ⟨M.toNNReal, L.toNNReal, fun t ht x => (hnorm t ht x).trans (Real.le_coe_toNNReal M),
    fun t ht => ?_⟩
  refine lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
    (fun x => (hslice t ht x).differentiableAt) (fun x => ?_)
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact (hder t ht x).trans (Real.le_coe_toNNReal L)

/-! ### Characteristics -/

/-- **Existence of backward characteristics.** For a velocity which is continuous in time,
bounded, and Lipschitz in space uniformly on `[0, T]`, there is a characteristic on `[0, T]`
through any given point at time `T`. -/
theorem exists_characteristic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T) {u : ℝ → E → E} {M L : ℝ≥0}
    (hcont : ∀ x, ContinuousOn (fun t => u t x) (Icc 0 T))
    (hM : ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ M) (hL : ∀ t ∈ Icc 0 T, LipschitzWith L (u t))
    (z : E) :
    ∃ γ : ℝ → E, γ T = z ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (u t (γ t)) (Icc 0 T) t := by
  have hpl : IsPicardLindelof u (tmin := 0) (tmax := T) ⟨T, right_mem_Icc.2 hT⟩ z
      (M * T.toNNReal) 0 M L :=
    { lipschitzOnWith := fun t ht => (hL t ht).lipschitzOnWith
      continuousOn := fun x _ => hcont x
      norm_le := fun t ht x _ => hM t ht x
      mul_max_le := by simp [hT] }
  obtain ⟨γ, h0, h1⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨γ, h0, h1⟩

/-- **Grönwall bound for characteristics.** If `‖u t x‖ ≤ L ‖x‖` on `[0, T]`, a characteristic
`γ` on `[0, T]` satisfies `‖γ t‖ ≤ ‖γ T‖ e^{L (T - t)}`. -/
theorem norm_characteristic_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {u : ℝ → E → E} {L : ℝ}
    (hL : ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ L * ‖x‖) {γ : ℝ → E}
    (hγ : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (u t (γ t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, ‖γ t‖ ≤ ‖γ T‖ * exp (L * (T - t)) := by
  set δ : ℝ → E := fun s => γ (T - s) with hδdef
  have hmem : ∀ s ∈ Icc 0 T, T - s ∈ Icc 0 T := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hδ : ∀ s ∈ Icc 0 T, HasDerivWithinAt δ (-(u (T - s) (γ (T - s)))) (Icc 0 T) s := by
    intro s hs
    have h1 : HasDerivWithinAt (fun s : ℝ => T - s) (-1) (Icc 0 T) s :=
      ((hasDerivAt_id s).const_sub T).hasDerivWithinAt
    have h2 : HasDerivWithinAt δ ((-1 : ℝ) • u (T - s) (γ (T - s))) (Icc 0 T) s :=
      (hγ (T - s) (hmem s hs)).scomp s h1 hmem
    simpa using h2
  have hδc : ContinuousOn δ (Icc 0 T) := fun s hs => (hδ s hs).continuousWithinAt
  have key := norm_le_gronwallBound_of_norm_deriv_right_le (f := δ)
    (f' := fun s => -(u (T - s) (γ (T - s)))) (δ := ‖γ T‖) (K := L) (ε := 0) (a := 0) (b := T) hδc
    (fun s hs => (hδ s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    (by simp [hδdef])
    (fun s hs => by
      rw [norm_neg, add_zero]
      exact hL _ (hmem s (Ico_subset_Icc_self hs)) _)
  intro t ht
  have := key (T - t) (hmem t ht)
  simpa [gronwallBound_ε0, hδdef] using this

/-- **A transported scalar is constant along characteristics.** -/
theorem IsTransported.eq_along_characteristic {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    {f₀ : ℝ × ℝ → ℝ} {f : ℝ → ℝ × ℝ → ℝ} (h : IsTransported T u f₀ f) (hT : 0 ≤ T)
    {γ : ℝ → ℝ × ℝ} (hγ : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (u t (γ t)) (Icc 0 T) t) :
    f T (γ T) = f₀ (γ 0) := by
  rcases hT.eq_or_lt with rfl | hT
  · rw [h.init]
  set F : ℝ × (ℝ × ℝ) → ℝ := fun p => f p.1 p.2 with hF
  set g : ℝ → ℝ := fun t => f t (γ t) with hg
  have hγc : ContinuousOn γ (Icc 0 T) := fun t ht => (hγ t ht).continuousWithinAt
  have hgc : ContinuousOn g (Icc 0 T) := by
    have : ContinuousOn (fun t => (t, γ t)) (Icc 0 T) := continuousOn_id.prodMk hγc
    exact h.smooth.continuousOn.comp this (fun t ht => ⟨ht, mem_univ _⟩)
  have hgd : ∀ t ∈ Ioo 0 T, HasDerivAt g 0 t := by
    intro t ht
    have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hnhds : Icc 0 T ×ˢ (univ : Set (ℝ × ℝ)) ∈ 𝓝 (t, γ t) :=
      prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) Filter.univ_mem
    have hFd : DifferentiableAt ℝ F (t, γ t) :=
      (h.smooth.differentiableOn (by simp) _ ⟨htI, mem_univ _⟩).differentiableAt hnhds
    have hF' := hFd.hasFDerivAt
    set F' := fderiv ℝ F (t, γ t) with hF'def
    have hγ' : HasDerivAt γ (u t (γ t)) t := (hγ t htI).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hpath : HasDerivAt (fun s => (s, γ s)) ((1 : ℝ), u t (γ t)) t :=
      (hasDerivAt_id t).prodMk hγ'
    have hcomp : HasDerivAt g (F' (1, u t (γ t))) t :=
      HasFDerivAt.comp_hasDerivAt (l := F) t hF' hpath
    have ht1 : HasDerivAt (fun s => f s (γ t)) (F' (1, 0)) t := by
      have : HasDerivAt (fun s : ℝ => (s, γ t)) ((1 : ℝ), (0 : ℝ × ℝ)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t (γ t))
      exact HasFDerivAt.comp_hasDerivAt (l := F) t hF' this
    have hx1 : HasFDerivAt (f t) (F'.comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) (γ t) :=
      hF'.comp (γ t) (hasFDerivAt_prodMk_right t (γ t))
    have e := h.eqn t ht (γ t)
    rw [ht1.deriv, hx1.fderiv] at e
    have hz : F' (1, u t (γ t)) = 0 := by
      have : ((1 : ℝ), u t (γ t)) = (1, 0) + (0, u t (γ t)) := by simp
      rw [this, map_add]
      simpa using e
    rwa [hz] at hcomp
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hT hgc hgd
  have hgT : g T = g 0 := by
    have hT' : T - 0 ≠ 0 := by simpa using hT.ne'
    have := (eq_div_iff hT').mp hc'
    linarith
  have : f T (γ T) = f 0 (γ 0) := hgT
  rw [this, h.init]

/-! ### Taylor expansion of an even function -/

/-- An even function with Hessian bounded by `b₂` satisfies `|f₀ y - f₀ 0| ≤ b₂ ‖y‖²`. -/
theorem abs_sub_le_of_even_of_hessian_bound {f₀ : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f₀)
    (heven : ∀ x, f₀ (-x) = f₀ x) {b₂ : ℝ} (hb₂ : ∀ z, ‖iteratedFDeriv ℝ 2 f₀ z‖ ≤ b₂)
    (y : ℝ × ℝ) : |f₀ y - f₀ 0| ≤ b₂ * ‖y‖ ^ 2 := by
  have hfd : Differentiable ℝ f₀ := hf.differentiable (by simp)
  have hd0 : fderiv ℝ f₀ 0 = 0 := by
    have h1 : (fun x => f₀ (-x)) = f₀ := funext heven
    have h2 : HasFDerivAt f₀ (fderiv ℝ f₀ 0) (-(0 : ℝ × ℝ)) := by
      rw [neg_zero]; exact (hfd 0).hasFDerivAt
    have h3 : HasFDerivAt (fun x : ℝ × ℝ => -x) (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 :=
      (hasFDerivAt_id (0 : ℝ × ℝ)).neg
    have h4 := h2.comp (0 : ℝ × ℝ) h3
    have h5 : f₀ ∘ (fun x : ℝ × ℝ => -x) = f₀ := h1
    rw [h5] at h4
    have h6 := h4.unique (hfd 0).hasFDerivAt
    refine ContinuousLinearMap.ext fun v => ?_
    have h7 := DFunLike.congr_fun h6 v
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg] at h7
    simp only [zero_apply]
    linarith
  have hdd : Differentiable ℝ (fderiv ℝ f₀) :=
    (hf.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have hb : ∀ x, ‖fderiv ℝ (fderiv ℝ f₀) x‖ ≤ b₂ := fun x => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hb₂ x
  have h1 : ∀ w, ‖fderiv ℝ f₀ w‖ ≤ b₂ * ‖w‖ := fun w => by
    have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun x _ => hdd x)
      (fun x _ => hb x) (mem_univ (0 : ℝ × ℝ)) (mem_univ w)
    simpa [hd0] using this
  have hb0 : 0 ≤ b₂ := (norm_nonneg _).trans (hb₂ 0)
  have h2 := (convex_closedBall (0 : ℝ × ℝ) ‖y‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := f₀) (C := b₂ * ‖y‖) (fun x _ => hfd x)
    (fun x hx => (h1 x).trans (by gcongr; simpa using hx))
    (Metric.mem_closedBall_self (norm_nonneg _)) (by simp : y ∈ Metric.closedBall 0 ‖y‖)
  rw [Real.norm_eq_abs, sub_zero] at h2
  calc |f₀ y - f₀ 0| ≤ b₂ * ‖y‖ * ‖y‖ := h2
    _ = b₂ * ‖y‖ ^ 2 := by ring

/-- The square of the sup norm is bounded by the square of the Euclidean norm. -/
theorem norm_sq_le_sq_add_sq (z : ℝ × ℝ) : ‖z‖ ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases max_cases |z.1| |z.2| with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h, sq_abs] <;>
    nlinarith [sq_nonneg z.1, sq_nonneg z.2]

/-- **Transport by a smooth odd velocity.** There is a constant, depending on the velocity,
such that every even scalar `f` transported from `f₀` satisfies
`|f(T, z) - f₀(0)| ≤ C (‖Df₀‖_∞ + ‖D²f₀‖_∞) |z|²`.

Indeed `f(T) = f₀ ∘ Φ⁻¹` for the flow `Φ` of the velocity, which is smooth, odd and fixes
the origin; so `f(T)` is even, `f(T, 0) = f₀(0)`, `∇f(T, 0) = 0`, and
`‖D²f(T)‖_∞ ≤ C(‖Df₀‖_∞ + ‖D²f₀‖_∞)`. -/
theorem transported_taylor {T : ℝ} (hT : 0 ≤ T) {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hper : ∀ t ∈ Icc 0 T, Periodic2 (u t))
    (hodd : ∀ t ∈ Icc 0 T, ∀ x, u t (-x) = -u t x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f₀ : ℝ × ℝ → ℝ) (f : ℝ → ℝ × ℝ → ℝ) (b₁ b₂ : ℝ),
      IsTransported T u f₀ f → (∀ x, f₀ (-x) = f₀ x) →
      (∀ z, ‖iteratedFDeriv ℝ 1 f₀ z‖ ≤ b₁) → (∀ z, ‖iteratedFDeriv ℝ 2 f₀ z‖ ≤ b₂) →
      ∀ z : ℝ × ℝ, |f T z - f₀ 0| ≤ C * (b₁ + b₂) * (z.1 ^ 2 + z.2 ^ 2) := by
  -- the final estimate, given a point `y` with `f T z = f₀ y` and `‖y‖ ≤ c ‖z‖`
  have final : ∀ (c : ℝ), 0 ≤ c → ∀ (f₀ : ℝ × ℝ → ℝ) (f : ℝ → ℝ × ℝ → ℝ) (b₁ b₂ : ℝ),
      IsTransported T u f₀ f → (∀ x, f₀ (-x) = f₀ x) →
      (∀ z, ‖iteratedFDeriv ℝ 1 f₀ z‖ ≤ b₁) → (∀ z, ‖iteratedFDeriv ℝ 2 f₀ z‖ ≤ b₂) →
      ∀ z y : ℝ × ℝ, f T z = f₀ y → ‖y‖ ≤ c * ‖z‖ →
        |f T z - f₀ 0| ≤ c ^ 2 * (b₁ + b₂) * (z.1 ^ 2 + z.2 ^ 2) := by
    intro c hc f₀ f b₁ b₂ h heven hb₁ hb₂ z y hy hyz
    have hf₀ : ContDiff ℝ ∞ f₀ := h.init ▸ h.contDiff_slice (left_mem_Icc.2 hT)
    have hb₁0 : 0 ≤ b₁ := (norm_nonneg _).trans (hb₁ 0)
    have hb₂0 : 0 ≤ b₂ := (norm_nonneg _).trans (hb₂ 0)
    have h1 := abs_sub_le_of_even_of_hessian_bound hf₀ heven hb₂ y
    have h2 : ‖y‖ ^ 2 ≤ c ^ 2 * (z.1 ^ 2 + z.2 ^ 2) := by
      calc ‖y‖ ^ 2 ≤ (c * ‖z‖) ^ 2 := by gcongr
        _ = c ^ 2 * ‖z‖ ^ 2 := by ring
        _ ≤ c ^ 2 * (z.1 ^ 2 + z.2 ^ 2) := by gcongr; exact norm_sq_le_sq_add_sq z
    rw [hy]
    calc |f₀ y - f₀ 0| ≤ b₂ * ‖y‖ ^ 2 := h1
      _ ≤ b₂ * (c ^ 2 * (z.1 ^ 2 + z.2 ^ 2)) := by gcongr
      _ ≤ (b₁ + b₂) * (c ^ 2 * (z.1 ^ 2 + z.2 ^ 2)) := by
          gcongr
          linarith
      _ = c ^ 2 * (b₁ + b₂) * (z.1 ^ 2 + z.2 ^ 2) := by ring
  rcases hT.eq_or_lt with rfl | hTpos
  · refine ⟨1 ^ 2, by positivity, ?_⟩
    intro f₀ f b₁ b₂ h heven hb₁ hb₂ z
    exact final 1 zero_le_one f₀ f b₁ b₂ h heven hb₁ hb₂ z z (by rw [h.init]) (by simp)
  · obtain ⟨M, L, hM, hL⟩ := exists_velocity_bounds hTpos hu hper
    have hu0 : ∀ t ∈ Icc 0 T, u t 0 = 0 := by
      intro t ht
      have := hodd t ht 0
      rw [neg_zero] at this
      exact self_eq_neg.mp this
    have hlin : ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ L * ‖x‖ := by
      intro t ht x
      have := (hL t ht).dist_le_mul x 0
      simpa [hu0 t ht] using this
    have hcont : ∀ x, ContinuousOn (fun t => u t x) (Icc 0 T) := by
      intro x
      have : ContinuousOn (fun t : ℝ => (t, x)) (Icc 0 T) :=
        (continuous_id.prodMk continuous_const).continuousOn
      exact hu.continuousOn.comp this (fun t ht => ⟨ht, mem_univ _⟩)
    refine ⟨exp (L * T) ^ 2, by positivity, ?_⟩
    intro f₀ f b₁ b₂ h heven hb₁ hb₂ z
    obtain ⟨γ, hγT, hγ⟩ := exists_characteristic hT hcont hM hL z
    have e1 := h.eq_along_characteristic hT hγ
    have e2 := norm_characteristic_le hlin hγ 0 (left_mem_Icc.2 hT)
    rw [hγT] at e1 e2
    refine final (exp (L * T)) (exp_pos _).le f₀ f b₁ b₂ h heven hb₁ hb₂ z (γ 0) e1 ?_
    rw [mul_comm]
    simpa using e2

end SQG
