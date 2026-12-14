/-
Higher-order `C^m` smoothness and `C^m` stability of `graphScalar P Z` via:
1. Smooth global extension of `t ↦ t⁻¹` on `[1/4, ∞)` (`invSmooth`);
2. Global `C^n` implicit function theorem + quantitative pointwise `C^n` derivative bounds
   (`globalImplicit_exists_contDiff`, `globalImplicit_deriv_bound`) for `g(u, Y) + F(u, g(u, Y)) = Y`;
3. Commutation of parameter derivative `∂_s` with spatial `iteratedFDeriv ℝ j` via Schwarz symmetry;
4. Combining with `Hestenes.lean` (`hestenesExt`) to prove:
   - `graphScalar_contDiff_and_bounds` (`ContDiff ℝ m (graphScalar P Z)` + uniform `C^m` bound),
   - `graphScalar_sub_cm_le` (homotopy `C^m` difference estimate on `|X| < R`),
   - Scale inequalities `tiny_match_scales` and `terminal_data_scales`.

Used to close `SQG.tiny_match` in `Sqg/Strip/Finish.lean` and `SQG.terminal_data` in
`Sqg/Strip/Assembly.lean`.
-/
import Sqg.Strip.Finish.Hestenes

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.FinishAux

/-! ### Part 1: Smooth inverse `invSmooth` on `[1/4, ∞)` and smooth transition bounds -/

/-- Smooth floor function equal to `t` on `[1/4, ∞)` and bounded below by `1/8` everywhere. -/
def invFloor (t : ℝ) : ℝ :=
  (1 - Real.smoothTransition (8 * t - 1)) * (1 / 8) + Real.smoothTransition (8 * t - 1) * t

lemma invFloor_ge_eighth (t : ℝ) : 1 / 8 ≤ invFloor t := by
  unfold invFloor
  set θ := Real.smoothTransition (8 * t - 1)
  have h0 : 0 ≤ θ := Real.smoothTransition.nonneg _
  have h1 : θ ≤ 1 := Real.smoothTransition.le_one _
  by_cases ht : t ≤ 1 / 8
  · have hθ : θ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hθ]; norm_num
  · push Not at ht
    nlinarith

lemma invFloor_eq_id {t : ℝ} (ht : 1 / 4 ≤ t) : invFloor t = t := by
  unfold invFloor
  have hθ : Real.smoothTransition (8 * t - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [hθ]; ring

/-- Globally smooth function equal to `t⁻¹` for all `t ≥ 1 / 4`. -/
def invSmooth (t : ℝ) : ℝ := (invFloor t)⁻¹

lemma invSmooth_contDiff : ContDiff ℝ ∞ invSmooth := by
  unfold invSmooth invFloor
  have htr : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (8 * t - 1)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hfl : ContDiff ℝ ∞ invFloor :=
    ((contDiff_const.sub htr).mul contDiff_const).add (htr.mul contDiff_id)
  exact hfl.inv fun t => ne_of_gt (lt_of_lt_of_le (by norm_num) (invFloor_ge_eighth t))

lemma invSmooth_eq_inv {t : ℝ} (ht : 1 / 4 ≤ t) : invSmooth t = t⁻¹ := by
  simp [invSmooth, invFloor_eq_id ht]

private lemma iteratedDeriv_inv_eq : ∀ (k : ℕ) {t : ℝ}, 0 < t →
    iteratedDeriv k (fun s : ℝ => s⁻¹) t =
      (-1 : ℝ) ^ k * (k.factorial : ℝ) * t ^ (-(k + 1 : ℤ)) := by
  intro k
  induction k with
  | zero =>
    intro t _
    simp
  | succ k ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun s : ℝ => s⁻¹) =ᶠ[𝓝 t]
        fun s : ℝ => (-1 : ℝ) ^ k * (k.factorial : ℝ) * s ^ (-(k + 1 : ℤ)) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact ih hs
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun s : ℝ => (-1 : ℝ) ^ k * (k.factorial : ℝ) * s ^ (-(k + 1 : ℤ)))
        ((-1 : ℝ) ^ k * (k.factorial : ℝ) * ((-(k + 1 : ℤ) : ℝ) * t ^ (-(k + 1 : ℤ) - 1))) t :=
      (hasDerivAt_zpow (-(k + 1 : ℤ)) t (Or.inl ht.ne')).const_mul _
    rw [hd.deriv]
    have hexp : (-(k + 1 : ℤ) - 1 : ℤ) = -((k + 1 : ℕ) + 1 : ℤ) := by omega
    rw [hexp, pow_succ, Nat.factorial_succ]
    push_cast
    ring

lemma norm_iteratedFDeriv_invSmooth_le (k : ℕ) {t : ℝ} (ht : 1 / 2 ≤ t) :
    ‖iteratedFDeriv ℝ k invSmooth t‖ ≤ (k.factorial : ℝ) * 2 ^ (k + 1) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have ht_gt : (1 / 4 : ℝ) < t := by linarith
  have hev : invSmooth =ᶠ[𝓝 t] fun s : ℝ => s⁻¹ := by
    filter_upwards [Ioi_mem_nhds ht_gt] with s hs
    exact invSmooth_eq_inv (le_of_lt hs)
  have heq_f : iteratedFDeriv ℝ k invSmooth t = iteratedFDeriv ℝ k (fun s : ℝ => s⁻¹) t := by
    rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
    exact Filter.EventuallyEq.iteratedFDerivWithin_eq (by rwa [nhdsWithin_univ])
      hev.self_of_nhds k
  have heq_it : iteratedDeriv k invSmooth t = iteratedDeriv k (fun s : ℝ => s⁻¹) t := by
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv, heq_f]
  rw [heq_it, iteratedDeriv_inv_eq k (by linarith), Real.norm_eq_abs, abs_mul, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
    zpow_neg, abs_inv]
  have ht_pos : 0 < t := by linarith
  have hpow : t ^ ((k + 1 : ℕ) : ℤ) = t ^ (k + 1) := zpow_natCast t (k + 1)
  rw [show (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, hpow,
    abs_of_pos (pow_pos ht_pos (k + 1))]
  have hinv : (t ^ (k + 1))⁻¹ ≤ 2 ^ (k + 1) := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr ht_pos.le)
      ((inv_le_comm₀ ht_pos (by norm_num)).mpr (by linarith)) (k + 1)
  exact mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)

/-- Uniform derivative bound on `Real.smoothTransition` up to order `k`. -/
lemma smoothTransition_deriv_bound (k : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ j ≤ k, ∀ s : ℝ, ‖iteratedFDeriv ℝ j Real.smoothTransition s‖ ≤ M := by
  have h1 : ∀ j : ℕ, ∃ B ≥ (1 : ℝ), ∀ s : ℝ, ‖iteratedFDeriv ℝ j Real.smoothTransition s‖ ≤ B := by
    intro j
    have hcont : Continuous (fun s : ℝ => ‖iteratedFDeriv ℝ j Real.smoothTransition s‖) :=
      (Real.smoothTransition.contDiff.continuous_iteratedFDeriv (by simp : (j : WithTop ℕ∞) ≤ ∞)).norm
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 2)) hcont.continuousOn
    refine ⟨max 1 ‖iteratedFDeriv ℝ j Real.smoothTransition s₀‖, le_max_left _ _, fun s => ?_⟩
    by_cases hs : s ∈ Icc (-1 : ℝ) 2
    · exact (hs₀ hs).trans (le_max_right _ _)
    · simp only [mem_Icc, not_and_or, not_le] at hs
      cases j with
      | zero =>
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg s)]
        exact (Real.smoothTransition.le_one s).trans (le_max_left _ _)
      | succ j =>
        rcases hs with hlt | hgt
        · have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
            filter_upwards [Iio_mem_nhds (show s < 0 by linarith)] with u hu
            exact Real.smoothTransition.zero_of_nonpos hu.le
          have h0 : iteratedFDeriv ℝ (j + 1) Real.smoothTransition s = 0 := by
            rw [← iteratedFDerivWithin_univ,
              Filter.EventuallyEq.iteratedFDerivWithin_eq (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds (j + 1),
              iteratedFDerivWithin_univ]
            exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) (0 : ℝ)) s
          rw [h0, norm_zero]; exact le_trans zero_le_one (le_max_left _ _)
        · have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
            filter_upwards [Ioi_mem_nhds (show 1 < s by linarith)] with u hu
            exact Real.smoothTransition.one_of_one_le hu.le
          have h0 : iteratedFDeriv ℝ (j + 1) Real.smoothTransition s = 0 := by
            rw [← iteratedFDerivWithin_univ,
              Filter.EventuallyEq.iteratedFDerivWithin_eq (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds (j + 1),
              iteratedFDerivWithin_univ]
            exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) (1 : ℝ)) s
          rw [h0, norm_zero]; exact le_trans zero_le_one (le_max_left _ _)
  choose B hB1 hB using h1
  refine ⟨max 1 (∑ j ∈ Finset.range (k + 1), B j), le_max_left _ _, fun j hj s => ?_⟩
  exact (hB j s).trans ((Finset.single_le_sum (fun r _ => le_trans zero_le_one (hB1 r))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_max_right _ _))

/-! ### Part 2: Global `C^n` implicit function & quantitative pointwise `C^n` bounds -/

/-- The invertible differential `DΦ(u, y)` of `Φ(u, y) = (u, y + F(u, y))` when `1 + ∂_y F ≥ 1/2`. -/
private def shearDiffEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : (E × ℝ) →L[ℝ] ℝ) (hL : 1 / 2 ≤ 1 + L (0, 1)) : (E × ℝ) ≃L[ℝ] (E × ℝ) :=
  let a : ℝ := 1 + L (0, 1)
  have ha : a ≠ 0 := ne_of_gt (by linarith)
  let fwd : (E × ℝ) →L[ℝ] (E × ℝ) :=
    (ContinuousLinearMap.fst ℝ E ℝ).prod (ContinuousLinearMap.snd ℝ E ℝ + L)
  let inv : (E × ℝ) →L[ℝ] (E × ℝ) :=
    (ContinuousLinearMap.fst ℝ E ℝ).prod
      (a⁻¹ • (ContinuousLinearMap.snd ℝ E ℝ -
        L.comp ((ContinuousLinearMap.inl ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ E ℝ))))
  { toLinearMap := fwd.toLinearMap
    invFun := inv
    left_inv := fun v => by
      have hsplit : L v = L (v.1, 0) + v.2 * L (0, 1) := by
        have hv : v = (v.1, (0 : ℝ)) + v.2 • ((0 : E), (1 : ℝ)) := by ext <;> simp
        conv_lhs => rw [hv]
        rw [map_add, map_smul, smul_eq_mul]
      ext
      · simp [fwd, inv]
      · change a⁻¹ * ((v.2 + L v) - L (v.1, 0)) = v.2
        rw [hsplit]
        have ha_eq : a = 1 + L (0, 1) := rfl
        field_simp [ha]
        linarith
    right_inv := fun v => by
      set y' := a⁻¹ * (v.2 - L (v.1, 0))
      have hsplit : L (v.1, y') = L (v.1, 0) + y' * L (0, 1) := by
        have hv : (v.1, y') = (v.1, (0 : ℝ)) + y' • ((0 : E), (1 : ℝ)) := by ext <;> simp
        conv_lhs => rw [hv]
        rw [map_add, map_smul, smul_eq_mul]
      ext
      · simp [fwd, inv]
      · change y' + L (v.1, y') = v.2
        rw [hsplit]
        have ha_eq : a = 1 + L (0, 1) := rfl
        dsimp only [y']
        field_simp [ha]
        linarith
    continuous_toFun := fwd.continuous
    continuous_invFun := inv.continuous }

/-- Existence, uniqueness, global `C^n` regularity, and explicit `fderiv` formula for the implicit
solution `g(u, Y) + F(u, g(u, Y)) = Y` when `F` is `C^n` (`1 ≤ n`) and `|∂_y F| ≤ 1/2`. -/
theorem globalImplicit_exists_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ} (hn : 1 ≤ n) {F : E × ℝ → ℝ}
    (hF : ContDiff ℝ n F) (hFy : ∀ u y, |fderiv ℝ F (u, y) (0, 1)| ≤ 1 / 2) :
    ∃ g : E × ℝ → ℝ,
      (∀ p, g p + F (p.1, g p) = p.2) ∧
      (∀ p y, y + F (p.1, y) = p.2 → y = g p) ∧
      ContDiff ℝ n g ∧
      ∀ p, fderiv ℝ g p =
        invSmooth (1 + fderiv ℝ F (p.1, g p) (0, 1)) •
          (ContinuousLinearMap.snd ℝ E ℝ -
            (fderiv ℝ F (p.1, g p)).comp
              ((ContinuousLinearMap.inl ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ E ℝ))) := by
  have h1n : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have hF_diff : Differentiable ℝ F := hF.differentiable (by intro h; rw [h] at h1n; simp at h1n)
  have hψ_deriv : ∀ u y, HasDerivAt (fun y' : ℝ => y' + F (u, y')) (1 + fderiv ℝ F (u, y) (0, 1)) y := by
    intro u y
    have h1 : HasDerivAt (fun y' : ℝ => (u, y')) (0, 1) y :=
      (hasDerivAt_const y u).prodMk (hasDerivAt_id y)
    have h2 : HasDerivAt (fun y' : ℝ => F (u, y')) (fderiv ℝ F (u, y) (0, 1)) y :=
      (hF_diff (u, y)).hasFDerivAt.comp_hasDerivAt y h1
    exact (hasDerivAt_id y).fun_add h2
  have hψ_mono : ∀ u y₁ y₂, y₁ ≤ y₂ → (y₂ - y₁) / 2 ≤ (y₂ + F (u, y₂)) - (y₁ + F (u, y₁)) := by
    intro u y₁ y₂ hy
    let φ : ℝ → ℝ := fun y => y + F (u, y) - y / 2
    have hφ_d : ∀ y, HasDerivAt φ (1 / 2 + fderiv ℝ F (u, y) (0, 1)) y := fun y => by
      have h1 : HasDerivAt φ (1 + fderiv ℝ F (u, y) (0, 1) - 1 / 2) y :=
        (hψ_deriv u y).fun_sub ((hasDerivAt_id y).div_const 2)
      convert h1 using 1; ring
    have hφ_mono : Monotone φ := monotone_of_deriv_nonneg
      (fun y => (hφ_d y).differentiableAt)
      (fun y => by rw [(hφ_d y).deriv]; linarith [(abs_le.mp (hFy u y)).1])
    have := hφ_mono hy
    dsimp only [φ] at this
    linarith
  have hex : ∀ p : E × ℝ, ∃! y : ℝ, y + F (p.1, y) = p.2 := by
    intro p
    let ψ : ℝ → ℝ := fun y => y + F (p.1, y)
    have hψ_cont : Continuous ψ :=
      continuous_id.add (hF_diff.continuous.comp (continuous_const.prodMk continuous_id))
    let M : ℝ := 2 * |p.2 - ψ 0| + 1
    have hM_pos : 0 < M := by dsimp only [M]; linarith [abs_nonneg (p.2 - ψ 0)]
    have hlo : ψ (-M) ≤ p.2 := by
      have h := hψ_mono p.1 (-M) 0 (by linarith)
      dsimp only [ψ] at h ⊢
      have := neg_abs_le (p.2 - (0 + F (p.1, 0)))
      linarith
    have hhi : p.2 ≤ ψ M := by
      have h := hψ_mono p.1 0 M (by linarith)
      dsimp only [ψ] at h ⊢
      have := le_abs_self (p.2 - (0 + F (p.1, 0)))
      linarith
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hψ_cont.continuousOn ⟨hlo, hhi⟩
    refine ⟨y, hy, fun y' hy' => ?_⟩
    rcases le_total y y' with hle | hle
    · have := hψ_mono p.1 y y' hle
      dsimp only [ψ] at hy; linarith
    · have := hψ_mono p.1 y' y hle
      dsimp only [ψ] at hy; linarith
  choose g hg_eq hg_uniq using hex
  let Φ : E × ℝ → E × ℝ := fun q => (q.1, q.2 + F q)
  have hΦ_cd : ContDiff ℝ n Φ := contDiff_fst.prodMk (contDiff_snd.add hF)
  have hΦ_fd : ∀ q : E × ℝ, HasFDerivAt Φ
      (shearDiffEquiv (fderiv ℝ F q) (by linarith [(abs_le.mp (hFy q.1 q.2)).1]) : (E × ℝ) →L[ℝ] (E × ℝ)) q := by
    intro q
    exact (hasFDerivAt_fst).prodMk (hasFDerivAt_snd.add (hF_diff q).hasFDerivAt)
  have hn_ne : (n : WithTop ℕ∞) ≠ 0 := by
    intro h0; rw [h0] at h1n; simp at h1n
  have hg_cd_and_fd : ∀ p : E × ℝ, ContDiffAt ℝ n g p ∧
      fderiv ℝ g p = invSmooth (1 + fderiv ℝ F (p.1, g p) (0, 1)) •
        (ContinuousLinearMap.snd ℝ E ℝ -
          (fderiv ℝ F (p.1, g p)).comp
            ((ContinuousLinearMap.inl ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ E ℝ))) := by
    intro p
    let q₀ : E × ℝ := (p.1, g p)
    have hΦq₀ : Φ q₀ = p := Prod.ext rfl (hg_eq p)
    have hL_ge : 1 / 2 ≤ 1 + fderiv ℝ F q₀ (0, 1) := by linarith [(abs_le.mp (hFy q₀.1 q₀.2)).1]
    let e := shearDiffEquiv (fderiv ℝ F q₀) hL_ge
    have hcdAt : ContDiffAt ℝ n Φ q₀ := hΦ_cd.contDiffAt
    have hfdAt : HasFDerivAt Φ (e : (E × ℝ) →L[ℝ] (E × ℝ)) q₀ := hΦ_fd q₀
    let locInv := hcdAt.localInverse hfdAt hn_ne
    have hloc_cd : ContDiffAt ℝ n locInv p := by
      rw [← hΦq₀]; exact hcdAt.to_localInverse hfdAt hn_ne
    have hloc_sfd : HasStrictFDerivAt Φ (e : (E × ℝ) →L[ℝ] (E × ℝ)) q₀ :=
      hcdAt.hasStrictFDerivAt hfdAt hn_ne
    have hloc_right : ∀ᶠ p' in 𝓝 p, Φ (locInv p') = p' := by
      rw [← hΦq₀]; exact hloc_sfd.eventually_right_inverse
    have hg_ev : g =ᶠ[𝓝 p] fun p' => (locInv p').2 := by
      filter_upwards [hloc_right] with p' hp'
      have h1 : (Φ (locInv p')).1 = p'.1 := congrArg Prod.fst hp'
      have h1' : (locInv p').1 = p'.1 := h1
      have h2 : (Φ (locInv p')).2 = p'.2 := congrArg Prod.snd hp'
      have h3 : (locInv p').2 + F (p'.1, (locInv p').2) = p'.2 := by
        change (locInv p').2 + F (locInv p') = p'.2 at h2
        rwa [show locInv p' = (p'.1, (locInv p').2) from Prod.ext h1' rfl] at h2
      exact (hg_uniq p' (locInv p').2 h3).symm
    have hg_cd_p : ContDiffAt ℝ n g p := (contDiffAt_snd.comp p hloc_cd).congr_of_eventuallyEq hg_ev
    have hloc_fd : HasFDerivAt locInv (e.symm : (E × ℝ) →L[ℝ] (E × ℝ)) p := by
      rw [← hΦq₀]; exact (hloc_sfd.to_localInverse).hasFDerivAt
    have hg_fd_p : HasFDerivAt g ((ContinuousLinearMap.snd ℝ E ℝ).comp (e.symm : (E × ℝ) →L[ℝ] (E × ℝ))) p :=
      (hasFDerivAt_snd.comp p hloc_fd).congr_of_eventuallyEq hg_ev
    refine ⟨hg_cd_p, ?_⟩
    rw [hg_fd_p.fderiv, invSmooth_eq_inv (by linarith : 1 / 4 ≤ 1 + fderiv ℝ F q₀ (0, 1))]
    refine ContinuousLinearMap.ext fun v => ?_
    rfl
  exact ⟨g, hg_eq, hg_uniq, contDiff_iff_contDiffAt.mpr fun p => (hg_cd_and_fd p).1,
    fun p => (hg_cd_and_fd p).2⟩

private lemma iteratedFDeriv_clm_eq_zero_of_ge_two {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {i : ℕ} (hi : 2 ≤ i) (x : E) :
    iteratedFDeriv ℝ i L x = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, i = r + 2 := ⟨i - 2, by omega⟩
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
  have hfd : (fun y : E => fderiv ℝ L y) = fun _ => L := funext fun y => L.hasFDerivAt.fderiv
  have h0 : iteratedFDeriv ℝ (r + 1) (fun _ : E => L) x = 0 :=
    congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r) L) x
  rw [hfd, h0]
  exact LinearIsometryEquiv.map_zero _

private lemma norm_iteratedFDeriv_prod_id_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {g : E × ℝ → ℝ} (hg : ContDiff ℝ n g) (p : E × ℝ)
    {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    ‖iteratedFDeriv ℝ i (fun q : E × ℝ => (q.1, g q)) p‖ ≤
      max 1 ‖iteratedFDeriv ℝ i g p‖ := by
  let inl : E →L[ℝ] (E × ℝ) := ContinuousLinearMap.inl ℝ E ℝ
  let inr : ℝ →L[ℝ] (E × ℝ) := ContinuousLinearMap.inr ℝ E ℝ
  let fst : (E × ℝ) →L[ℝ] E := ContinuousLinearMap.fst ℝ E ℝ
  have hinr : ‖inr‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simp [inr, Prod.norm_def]
  have hfst : ‖fst‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simp [fst, Prod.norm_def]
  have hsplit : (fun q : E × ℝ => (q.1, g q)) = (fun q => inl (fst q)) + (fun q => inr (g q)) := by
    funext q; ext <;> simp [inl, inr, fst]
  rw [hsplit]
  have hi_n : (i : WithTop ℕ∞) ≤ n := by exact_mod_cast hin
  have hcd1 : ContDiffAt ℝ i (fun q : E × ℝ => inl (fst q)) p := (inl.comp fst).contDiff.contDiffAt
  have hcd2 : ContDiffAt ℝ i (fun q : E × ℝ => inr (g q)) p :=
    inr.contDiff.contDiffAt.comp p (hg.contDiffAt.of_le hi_n)
  rw [iteratedFDeriv_add_apply hcd1 hcd2]
  have h2 : ‖iteratedFDeriv ℝ i (fun q : E × ℝ => inr (g q)) p‖ ≤ ‖iteratedFDeriv ℝ i g p‖ := by
    rw [show (fun q : E × ℝ => inr (g q)) = inr ∘ g from rfl,
      inr.iteratedFDeriv_comp_left (hg.contDiffAt.of_le hi_n) le_rfl]
    calc ‖inr.compContinuousMultilinearMap (iteratedFDeriv ℝ i g p)‖
        ≤ ‖inr‖ * ‖iteratedFDeriv ℝ i g p‖ := ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 1 * ‖iteratedFDeriv ℝ i g p‖ := mul_le_mul_of_nonneg_right hinr (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ i g p‖ := one_mul _
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · rw [← iteratedFDeriv_add_apply hcd1 hcd2, ← hsplit, norm_iteratedFDeriv_one]
    have h1n : (1 : WithTop ℕ∞) ≤ n := hi_n
    have hfd : fderiv ℝ (fun q : E × ℝ => (q.1, g q)) p = fst.prod (fderiv ℝ g p) :=
      (fst.hasFDerivAt.prodMk
        (hg.differentiable (by intro h; rw [h] at h1n; simp at h1n) p).hasFDerivAt).fderiv
    rw [hfd]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
    refine max_le ?_ ?_
    · calc ‖fst v‖ ≤ ‖fst‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hfst (norm_nonneg _)
        _ ≤ max 1 ‖iteratedFDeriv ℝ 1 g p‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · rw [norm_iteratedFDeriv_one]
      calc ‖fderiv ℝ g p v‖ ≤ ‖fderiv ℝ g p‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ max 1 ‖fderiv ℝ g p‖ * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · have hzero : iteratedFDeriv ℝ i (fun q : E × ℝ => inl (fst q)) p = 0 :=
      iteratedFDeriv_clm_eq_zero_of_ge_two (inl.comp fst) hi2 p
    rw [hzero, zero_add]
    exact h2.trans (le_max_right _ _)

/-- Structural-recursion pair `(C_k(B), D_k(B))` where `C_k(B)` bounds `‖D^k g‖` and
`D_k(B) = max_{1 ≤ j ≤ k} C_j(B)` (with `D_0(B) = 1`). -/
private def cimpPair : ℕ → ℝ → ℝ × ℝ
  | 0, _ => (1, 1)
  | 1, B => (4 * B, max 1 (4 * B))
  | k + 2, B =>
    let D := (cimpPair (k + 1) B).2
    let Ca := ((k + 1).factorial : ℝ) * (((k + 1).factorial : ℝ) * 2 ^ (k + 2)) * (B + 1) ^ (k + 1)
    let Cb := B + 1
    let A := max Ca (((k + 1).factorial : ℝ) * Ca * D ^ (k + 1))
    let B2 := max (Cb + 1) (((k + 1).factorial : ℝ) * Cb * D ^ (k + 1))
    let C := max 1 (∑ s ∈ Finset.range (k + 2), ((k + 1).choose s : ℝ) * A * B2)
    (C, max D C)

private lemma cimpPair_ge_one (k : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    1 ≤ (cimpPair k B).1 ∧ 1 ≤ (cimpPair k B).2 := by
  induction k with
  | zero => simp [cimpPair]
  | succ k ih =>
    cases k with
    | zero =>
      simp only [cimpPair]
      exact ⟨by linarith, le_max_left _ _⟩
    | succ k =>
      simp only [cimpPair]
      exact ⟨le_max_left _ _, ih.2.trans (le_max_left _ _)⟩

private lemma cimpPair_fst_le_snd_of_le {B : ℝ} :
    ∀ {j k : ℕ}, j ≤ k → (cimpPair j B).1 ≤ (cimpPair k B).2 := by
  intro j k hjk
  induction k with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp [cimpPair]
  | succ k ih =>
    rcases lt_or_eq_of_le hjk with hlt | rfl
    · have h1 := ih (Nat.lt_succ_iff.mp hlt)
      cases k with
      | zero =>
        simp only [cimpPair] at h1 ⊢
        exact h1.trans (le_max_left _ _)
      | succ k =>
        simp only [cimpPair]
        exact h1.trans (le_max_left _ _)
    · cases k with
      | zero => simp only [cimpPair]; exact le_max_right _ _
      | succ k => simp only [cimpPair]; exact le_max_right _ _

/-- **Quantitative pointwise `C^n` bound for the global implicit function**:
there exists `Cimp : ℕ → ℝ → ℝ` (independent of `E`, `F`, and `p`) such that if
`‖iteratedFDeriv ℝ j F (p.1, g p)‖ ≤ B` for `1 ≤ j ≤ n` (`1 ≤ B`), then
`‖iteratedFDeriv ℝ j g p‖ ≤ Cimp j B` for all `1 ≤ j ≤ n`! -/
theorem globalImplicit_deriv_bound :
    ∃ Cimp : ℕ → ℝ → ℝ, (∀ k B, 1 ≤ B → 1 ≤ Cimp k B) ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        {n : ℕ}, 1 ≤ n → ∀ {F g : E × ℝ → ℝ},
        ContDiff ℝ n F → (∀ u y, |fderiv ℝ F (u, y) (0, 1)| ≤ 1 / 2) →
        ContDiff ℝ n g →
        (∀ q, fderiv ℝ g q =
          invSmooth (1 + fderiv ℝ F (q.1, g q) (0, 1)) •
            (ContinuousLinearMap.snd ℝ E ℝ -
              (fderiv ℝ F (q.1, g q)).comp
                ((ContinuousLinearMap.inl ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ E ℝ)))) →
        ∀ (p : E × ℝ) (B : ℝ), 1 ≤ B →
        (∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j F (p.1, g p)‖ ≤ B) →
        ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j g p‖ ≤ Cimp j B := by
  refine ⟨fun k B => (cimpPair k B).1, fun k B hB => (cimpPair_ge_one k hB).1, ?_⟩
  intro E _ _ _ n hn F g hF hFy hg_cd hg_fd p B hB hF_bd
  suffices hstrong : ∀ m : ℕ, ∀ j, 1 ≤ j → j ≤ m → j ≤ n →
      ‖iteratedFDeriv ℝ j g p‖ ≤ (cimpPair j B).1 by
    intro j hj1 hjn
    exact hstrong n j hj1 hjn hjn
  intro m
  induction m with
  | zero => intro j hj1 hj0 _; omega
  | succ m ih =>
    intro j hj1 hjm hjn
    rcases lt_or_eq_of_le hjm with hlt | rfl
    · exact ih j hj1 (Nat.lt_succ_iff.mp hlt) hjn
    · cases m with
      | zero =>
        rw [norm_iteratedFDeriv_one, hg_fd p, norm_smul, Real.norm_eq_abs]
        have h12 : 1 / 2 ≤ 1 + fderiv ℝ F (p.1, g p) (0, 1) := by
          linarith [(abs_le.mp (hFy p.1 (g p))).1]
        have hinv : |invSmooth (1 + fderiv ℝ F (p.1, g p) (0, 1))| ≤ 2 := by
          rw [invSmooth_eq_inv (by linarith), abs_inv, abs_of_pos (by linarith),
            inv_le_comm₀ (by linarith) (by norm_num)]
          linarith
        have hsnd : ‖(ContinuousLinearMap.snd ℝ E ℝ)‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
        have hinl_fst : ‖((ContinuousLinearMap.inl ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ E ℝ))‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
        have hcomp : ‖(fderiv ℝ F (p.1, g p)).comp
            ((ContinuousLinearMap.inl ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ E ℝ))‖ ≤ B := by
          calc _ ≤ ‖fderiv ℝ F (p.1, g p)‖ *
                ‖((ContinuousLinearMap.inl ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ E ℝ))‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ B * 1 := mul_le_mul (by rw [← norm_iteratedFDeriv_one]; exact hF_bd 1 le_rfl hjn)
              hinl_fst (norm_nonneg _) (by linarith)
            _ = B := mul_one _
        have hsub : ‖ContinuousLinearMap.snd ℝ E ℝ -
            (fderiv ℝ F (p.1, g p)).comp
              ((ContinuousLinearMap.inl ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ E ℝ))‖ ≤ 1 + B :=
          (norm_sub_le _ _).trans (add_le_add hsnd hcomp)
        simp only [cimpPair]
        calc |invSmooth (1 + fderiv ℝ F (p.1, g p) (0, 1))| *
              ‖ContinuousLinearMap.snd ℝ E ℝ -
                (fderiv ℝ F (p.1, g p)).comp
                  ((ContinuousLinearMap.inl ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ E ℝ))‖
            ≤ 2 * (1 + B) := mul_le_mul hinv hsub (norm_nonneg _) (by norm_num)
          _ ≤ 4 * B := by linarith
      | succ k =>
        rw [← norm_iteratedFDeriv_fderiv]
        let φ : E × ℝ → E × ℝ := fun q => (q.1, g q)
        let eval01 : ((E × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))
        let compL : ((E × ℝ) →L[ℝ] ℝ) →L[ℝ] ((E × ℝ) →L[ℝ] ℝ) :=
          (ContinuousLinearMap.compL ℝ (E × ℝ) (E × ℝ) ℝ).flip
            ((ContinuousLinearMap.inl ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ E ℝ))
        let ψ₁ : E × ℝ → ℝ := fun z => invSmooth (1 + eval01 (fderiv ℝ F z))
        let ψ₂ : E × ℝ → ((E × ℝ) →L[ℝ] ℝ) := fun z => compL (fderiv ℝ F z)
        let a : E × ℝ → ℝ := ψ₁ ∘ φ
        let b : E × ℝ → ((E × ℝ) →L[ℝ] ℝ) := fun q => ContinuousLinearMap.snd ℝ E ℝ - ψ₂ (φ q)
        have hfg_eq : fderiv ℝ g = fun q => a q • b q := funext hg_fd
        rw [hfg_eq]
        have hk1_n : (k + 1 : ℕ) ≤ n := by omega
        have hF_fd_cd : ContDiff ℝ (k + 1 : ℕ) (fderiv ℝ F) :=
          (hF.of_le (show ((k + 1 + 1 : ℕ) : WithTop ℕ∞) ≤ n by exact_mod_cast hjn)).fderiv_right le_rfl
        have hφ_cd : ContDiff ℝ (k + 1 : ℕ) φ :=
          contDiff_fst.prodMk (hg_cd.of_le (by exact_mod_cast hk1_n))
        have hlin_cd : ContDiff ℝ (k + 1 : ℕ) (fun z : E × ℝ => 1 + eval01 (fderiv ℝ F z)) :=
          contDiff_const.add (eval01.contDiff.comp hF_fd_cd)
        have hψ₁_cd : ContDiff ℝ (k + 1 : ℕ) ψ₁ :=
          (invSmooth_contDiff.of_le (by simp)).comp hlin_cd
        have hψ₂_cd : ContDiff ℝ (k + 1 : ℕ) ψ₂ := compL.contDiff.comp hF_fd_cd
        have ha_cd : ContDiff ℝ (k + 1 : ℕ) a := hψ₁_cd.comp hφ_cd
        have hb_cd : ContDiff ℝ (k + 1 : ℕ) b := contDiff_const.sub (hψ₂_cd.comp hφ_cd)
        let D : ℝ := (cimpPair (k + 1) B).2
        have hD_ge : 1 ≤ D := (cimpPair_ge_one (k + 1) hB).2
        have hφ_bd : ∀ i, 1 ≤ i → i ≤ k + 1 → ‖iteratedFDeriv ℝ i φ p‖ ≤ D ^ i := by
          intro i hi1 hik1
          have h1 := norm_iteratedFDeriv_prod_id_le (hg_cd.of_le (by exact_mod_cast hk1_n)) p hi1 hik1
          have h2 : ‖iteratedFDeriv ℝ i g p‖ ≤ (cimpPair i B).1 := ih i hi1 hik1 (by omega)
          have h3 : (cimpPair i B).1 ≤ D := cimpPair_fst_le_snd_of_le hik1
          have h4 : max 1 ‖iteratedFDeriv ℝ i g p‖ ≤ D := max_le hD_ge (h2.trans h3)
          exact h1.trans (h4.trans (le_self_pow₀ hD_ge (by omega)))
        have heval01_norm : ‖eval01‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
          calc ‖L ((0 : E), (1 : ℝ))‖ ≤ ‖L‖ * ‖((0 : E), (1 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
            _ = ‖L‖ := by simp [Prod.norm_def]
            _ = 1 * ‖L‖ := (one_mul _).symm
        have hcompL_norm : ‖compL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
          have hinl_fst : ‖((ContinuousLinearMap.inl ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ E ℝ))‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
          calc ‖L.comp ((ContinuousLinearMap.inl ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ E ℝ))‖
              ≤ ‖L‖ * ‖((ContinuousLinearMap.inl ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ E ℝ))‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left hinl_fst (norm_nonneg _)
            _ = 1 * ‖L‖ := by ring
        have hlin_bd : ∀ i, 1 ≤ i → i ≤ k + 1 →
            ‖iteratedFDeriv ℝ i (fun z : E × ℝ => 1 + eval01 (fderiv ℝ F z)) (φ p)‖ ≤ (B + 1) ^ i := by
          intro i hi1 hik1
          have hadd : (fun z : E × ℝ => 1 + eval01 (fderiv ℝ F z)) =
              (fun _ : E × ℝ => (1 : ℝ)) + (eval01 ∘ fderiv ℝ F) := rfl
          have hi_k1 : (i : WithTop ℕ∞) ≤ (k + 1 : ℕ) := by exact_mod_cast hik1
          have h0 : iteratedFDeriv ℝ i (fun _ : E × ℝ => (1 : ℝ)) (φ p) = 0 :=
            congrFun (iteratedFDeriv_const_of_ne (by omega : i ≠ 0) (1 : ℝ)) (φ p)
          rw [hadd, iteratedFDeriv_add_apply contDiffAt_const
            ((eval01.contDiff.comp hF_fd_cd).contDiffAt.of_le hi_k1), h0, zero_add,
            eval01.iteratedFDeriv_comp_left (hF_fd_cd.contDiffAt.of_le hi_k1) le_rfl]
          calc ‖eval01.compContinuousMultilinearMap (iteratedFDeriv ℝ i (fderiv ℝ F) (φ p))‖
              ≤ ‖eval01‖ * ‖iteratedFDeriv ℝ i (fderiv ℝ F) (φ p)‖ :=
                ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
            _ ≤ 1 * ‖iteratedFDeriv ℝ (i + 1) F (φ p)‖ := by
                rw [norm_iteratedFDeriv_fderiv]
                exact mul_le_mul_of_nonneg_right heval01_norm (norm_nonneg _)
            _ = ‖iteratedFDeriv ℝ (i + 1) F (p.1, g p)‖ := one_mul _
            _ ≤ B := hF_bd (i + 1) (by omega) (by omega)
            _ ≤ B + 1 := by linarith
            _ ≤ (B + 1) ^ i := le_self_pow₀ (by linarith) (by omega)
        let Ca : ℝ := ((k + 1).factorial : ℝ) * (((k + 1).factorial : ℝ) * 2 ^ (k + 2)) * (B + 1) ^ (k + 1)
        have hCa_nn : 0 ≤ Ca := by positivity
        have hψ₁_bd : ∀ i ≤ k + 1, ‖iteratedFDeriv ℝ i ψ₁ (φ p)‖ ≤ Ca := by
          intro i hik1
          have h12 : 1 / 2 ≤ 1 + eval01 (fderiv ℝ F (φ p)) := by
            show 1 / 2 ≤ 1 + fderiv ℝ F (p.1, g p) (0, 1)
            linarith [(abs_le.mp (hFy p.1 (g p))).1]
          have hinv_bd : ∀ r ≤ i,
              ‖iteratedFDeriv ℝ r invSmooth (1 + eval01 (fderiv ℝ F (φ p)))‖ ≤
                ((k + 1).factorial : ℝ) * 2 ^ (k + 2) := fun r hr => by
            calc ‖iteratedFDeriv ℝ r invSmooth (1 + eval01 (fderiv ℝ F (φ p)))‖
                ≤ (r.factorial : ℝ) * 2 ^ (r + 1) := norm_iteratedFDeriv_invSmooth_le r h12
              _ ≤ ((k + 1).factorial : ℝ) * 2 ^ (k + 2) :=
                mul_le_mul (by exact_mod_cast Nat.factorial_le (by omega))
                  (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (Nat.cast_nonneg _)
          have hcomp := norm_iteratedFDeriv_comp_le (invSmooth_contDiff.of_le (by simp))
            hlin_cd (by exact_mod_cast hik1) (φ p) hinv_bd
            (fun r hr1 hri => hlin_bd r hr1 (hri.trans hik1))
          have hfac : (i.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le hik1
          have hpow : (B + 1) ^ i ≤ (B + 1) ^ (k + 1) := pow_le_pow_right₀ (by linarith) hik1
          calc ‖iteratedFDeriv ℝ i ψ₁ (φ p)‖
              ≤ (i.factorial : ℝ) * (((k + 1).factorial : ℝ) * 2 ^ (k + 2)) * (B + 1) ^ i := hcomp
            _ ≤ ((k + 1).factorial : ℝ) * (((k + 1).factorial : ℝ) * 2 ^ (k + 2)) * (B + 1) ^ (k + 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hfac (by positivity)) hpow (by positivity) (by positivity)
        let Cb : ℝ := B + 1
        have hCb_nn : 0 ≤ Cb := by positivity
        have hψ₂_bd : ∀ i ≤ k + 1, ‖iteratedFDeriv ℝ i ψ₂ (φ p)‖ ≤ Cb := by
          intro i hik1
          have hi_k1 : (i : WithTop ℕ∞) ≤ (k + 1 : ℕ) := by exact_mod_cast hik1
          rw [show ψ₂ = compL ∘ fderiv ℝ F from rfl,
            compL.iteratedFDeriv_comp_left (hF_fd_cd.contDiffAt.of_le hi_k1) le_rfl]
          calc ‖compL.compContinuousMultilinearMap (iteratedFDeriv ℝ i (fderiv ℝ F) (φ p))‖
              ≤ ‖compL‖ * ‖iteratedFDeriv ℝ i (fderiv ℝ F) (φ p)‖ :=
                ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
            _ ≤ 1 * ‖iteratedFDeriv ℝ (i + 1) F (φ p)‖ := by
                rw [norm_iteratedFDeriv_fderiv]
                exact mul_le_mul_of_nonneg_right hcompL_norm (norm_nonneg _)
            _ = ‖iteratedFDeriv ℝ (i + 1) F (p.1, g p)‖ := one_mul _
            _ ≤ B := hF_bd (i + 1) (by omega) (by omega)
            _ ≤ Cb := by linarith
        let A : ℝ := max Ca (((k + 1).factorial : ℝ) * Ca * D ^ (k + 1))
        let B2 : ℝ := max (Cb + 1) (((k + 1).factorial : ℝ) * Cb * D ^ (k + 1))
        have hA_nn : 0 ≤ A := le_trans hCa_nn (le_max_left _ _)
        have ha_bd : ∀ s ≤ k + 1, ‖iteratedFDeriv ℝ s a p‖ ≤ A := by
          intro s hsk1
          have hcomp := norm_iteratedFDeriv_comp_le hψ₁_cd hφ_cd (by exact_mod_cast hsk1) p
            (fun r hr => hψ₁_bd r (hr.trans hsk1))
            (fun r hr1 hrs => hφ_bd r hr1 (hrs.trans hsk1))
          have hfac : (s.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le hsk1
          have hpow : D ^ s ≤ D ^ (k + 1) := pow_le_pow_right₀ hD_ge hsk1
          calc ‖iteratedFDeriv ℝ s a p‖
              ≤ (s.factorial : ℝ) * Ca * D ^ s := hcomp
            _ ≤ ((k + 1).factorial : ℝ) * Ca * D ^ (k + 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hfac hCa_nn) hpow (by positivity) (by positivity)
            _ ≤ A := le_max_right _ _
        have hb_bd : ∀ s ≤ k + 1, ‖iteratedFDeriv ℝ s b p‖ ≤ B2 := by
          intro s hsk1
          have hcomp := norm_iteratedFDeriv_comp_le hψ₂_cd hφ_cd (by exact_mod_cast hsk1) p
            (fun r hr => hψ₂_bd r (hr.trans hsk1))
            (fun r hr1 hrs => hφ_bd r hr1 (hrs.trans hsk1))
          have hfac : (s.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le hsk1
          have hpow : D ^ s ≤ D ^ (k + 1) := pow_le_pow_right₀ hD_ge hsk1
          have hcomp' : ‖iteratedFDeriv ℝ s (ψ₂ ∘ φ) p‖ ≤ ((k + 1).factorial : ℝ) * Cb * D ^ (k + 1) :=
            hcomp.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac hCb_nn) hpow (by positivity) (by positivity))
          have hb_eq : b = (fun _ : E × ℝ => ContinuousLinearMap.snd ℝ E ℝ) - (ψ₂ ∘ φ) := rfl
          have hs_k1 : (s : WithTop ℕ∞) ≤ (k + 1 : ℕ) := by exact_mod_cast hsk1
          rw [hb_eq, iteratedFDeriv_sub_apply contDiffAt_const ((hψ₂_cd.comp hφ_cd).contDiffAt.of_le hs_k1)]
          cases s with
          | zero =>
            have hsnd : ‖(ContinuousLinearMap.snd ℝ E ℝ)‖ ≤ 1 :=
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
            have h1 := norm_sub_le (iteratedFDeriv ℝ 0 (fun _ : E × ℝ => ContinuousLinearMap.snd ℝ E ℝ) p)
              (iteratedFDeriv ℝ 0 (ψ₂ ∘ φ) p)
            rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero] at h1
            have h2 : ‖ψ₂ (φ p)‖ ≤ Cb := by simpa [norm_iteratedFDeriv_zero] using hψ₂_bd 0 (Nat.zero_le _)
            exact h1.trans ((add_le_add hsnd h2).trans
              (by linarith [le_max_left (Cb + 1) (((k + 1).factorial : ℝ) * Cb * D ^ (k + 1))]))
          | succ s' =>
            have h0 : iteratedFDeriv ℝ (s' + 1) (fun _ : E × ℝ => ContinuousLinearMap.snd ℝ E ℝ) p = 0 :=
              congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero s') (ContinuousLinearMap.snd ℝ E ℝ)) p
            rw [h0, zero_sub, norm_neg]
            exact hcomp'.trans (le_max_right _ _)
        have hleib := norm_iteratedFDeriv_smul_le ha_cd hb_cd p (n := k + 1) le_rfl
        have hsum_le : ∑ s ∈ Finset.range (k + 2), ((k + 1).choose s : ℝ) *
              ‖iteratedFDeriv ℝ s a p‖ * ‖iteratedFDeriv ℝ (k + 1 - s) b p‖ ≤
            ∑ s ∈ Finset.range (k + 2), ((k + 1).choose s : ℝ) * A * B2 := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hsk1 : s ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          have hc : 0 ≤ ((k + 1).choose s : ℝ) := Nat.cast_nonneg _
          exact mul_le_mul (mul_le_mul_of_nonneg_left (ha_bd s hsk1) hc)
            (hb_bd (k + 1 - s) (by omega)) (norm_nonneg _) (mul_nonneg hc hA_nn)
        simp only [cimpPair]
        exact (hleib.trans hsum_le).trans (le_max_right _ _)

/-! ### Part 3: Commuting `∂_s` with spatial `iteratedFDeriv ℝ j` via Schwarz symmetry -/

/-- For a `C^{j+1}` function `H : ℝ × (ℝ × ℝ) → G`, the `s`-derivative commutes with spatial
`iteratedFDeriv ℝ j`! -/
theorem hasDerivAt_iteratedFDeriv_param :
    ∀ (j : ℕ) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {H : ℝ × (ℝ × ℝ) → G}, ContDiff ℝ (j + 1 : ℕ) H → ∀ (s : ℝ) (p : ℝ × ℝ),
      HasDerivAt (fun s' => iteratedFDeriv ℝ j (fun q => H (s', q)) p)
        (iteratedFDeriv ℝ j (fun q => deriv (fun s' => H (s', q)) s) p) s := by
  intro j
  induction j with
  | zero =>
    intro G _ _ H hH s p
    have hdiff : Differentiable ℝ H := hH.differentiable (by simp)
    have hpath : HasDerivAt (fun s' : ℝ => (s', p)) ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s p)
    have hd : HasDerivAt (fun s' => H (s', p)) (deriv (fun s' => H (s', p)) s) s :=
      ((hdiff (s, p)).hasFDerivAt.comp_hasDerivAt s hpath).differentiableAt.hasDerivAt
    let e0 := (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) G).symm
    have heq : (fun s' => iteratedFDeriv ℝ 0 (fun q => H (s', q)) p) = fun s' => e0 (H (s', p)) := by
      funext s'; ext v; simp [e0]
    have hval : iteratedFDeriv ℝ 0 (fun q => deriv (fun s' => H (s', q)) s) p =
        e0 (deriv (fun s' => H (s', p)) s) := by
      ext v; simp [e0]
    rw [heq, hval]
    exact e0.hasFDerivAt.comp_hasDerivAt s hd
  | succ j ih =>
    intro G _ _ H hH s p
    let inr : (ℝ × ℝ) →L[ℝ] (ℝ × (ℝ × ℝ)) := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
    let H₁ : ℝ × (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] G) := fun a => fderiv ℝ (fun q => H (a.1, q)) a.2
    have hH₁_eq : H₁ = fun a => (fderiv ℝ H a).comp inr := by
      funext a
      have hdiff := (hH.differentiable (by simp) a).hasFDerivAt
      have hlin : HasFDerivAt (fun q : ℝ × ℝ => (a.1, q)) inr a.2 :=
        (hasFDerivAt_const a.1 a.2).prodMk (hasFDerivAt_id a.2)
      exact (hdiff.comp a.2 hlin).fderiv
    have hH_fd_cd : ContDiff ℝ (j + 1 : ℕ) (fderiv ℝ H) :=
      hH.fderiv_right (by exact_mod_cast le_rfl)
    let hcompL : ((ℝ × (ℝ × ℝ)) →L[ℝ] G) →L[ℝ] ((ℝ × ℝ) →L[ℝ] G) :=
      (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × (ℝ × ℝ)) G).flip inr
    have hH₁_cd : ContDiff ℝ (j + 1 : ℕ) H₁ := by
      rw [hH₁_eq]; exact hcompL.contDiff.comp hH_fd_cd
    have hschwarz : ∀ q : ℝ × ℝ,
        deriv (fun s' => H₁ (s', q)) s =
          fderiv ℝ (fun q' => deriv (fun s' => H (s', q')) s) q := by
      intro q
      have hH_c2 : ContDiffAt ℝ 2 H (s, q) :=
        hH.contDiffAt.of_le (by exact_mod_cast (show 2 ≤ j + 1 + 1 by omega))
      have hsymm := hH_c2.isSymmSndFDerivAt (by simp)
      have hfd2 : DifferentiableAt ℝ (fderiv ℝ H) (s, q) :=
        (hH_fd_cd.differentiable (by simp)) (s, q)
      have hpath_s : HasDerivAt (fun s' : ℝ => (s', q)) ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s q)
      have hd_H1 : HasDerivAt (fun s' => H₁ (s', q))
          (hcompL (fderiv ℝ (fderiv ℝ H) (s, q) ((1 : ℝ), ((0 : ℝ), (0 : ℝ))))) s := by
        rw [hH₁_eq]
        exact hcompL.hasFDerivAt.comp_hasDerivAt s (hfd2.hasFDerivAt.comp_hasDerivAt s hpath_s)
      have hds_eq : (fun q' => deriv (fun s' => H (s', q')) s) =
          fun q' => (fderiv ℝ H (s, q')) ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) := by
        funext q'
        have hpath' : HasDerivAt (fun s' : ℝ => (s', q')) ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s q')
        exact ((hH.differentiable (by simp) (s, q')).hasFDerivAt.comp_hasDerivAt s hpath').deriv
      let ev10 : ((ℝ × (ℝ × ℝ)) →L[ℝ] G) →L[ℝ] G :=
        ContinuousLinearMap.apply ℝ G ((1 : ℝ), ((0 : ℝ), (0 : ℝ)))
      have hfd_ds : HasFDerivAt (fun q' => deriv (fun s' => H (s', q')) s)
          (ev10.comp ((fderiv ℝ (fderiv ℝ H) (s, q)).comp inr)) q := by
        rw [hds_eq]
        have hlin : HasFDerivAt (fun q' : ℝ × ℝ => (s, q')) inr q :=
          (hasFDerivAt_const s q).prodMk (hasFDerivAt_id q)
        exact ev10.hasFDerivAt.comp q (hfd2.hasFDerivAt.comp q hlin)
      rw [hd_H1.deriv, hfd_ds.fderiv]
      refine ContinuousLinearMap.ext fun v => ?_
      simp only [hcompL, ev10, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.compL_apply, ContinuousLinearMap.apply_apply, inr,
        ContinuousLinearMap.inr_apply]
      exact hsymm.eq ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) ((0 : ℝ), v)
    have hIH := ih hH₁_cd s p
    simp_rw [hschwarz] at hIH
    let eR := (continuousMultilinearCurryRightEquiv' ℝ j (ℝ × ℝ) G).symm
    have hcomp := eR.hasFDerivAt.comp_hasDerivAt s hIH
    have hL : (fun s' => iteratedFDeriv ℝ (j + 1) (fun q => H (s', q)) p) =
        fun s' => eR (iteratedFDeriv ℝ j (fun q => H₁ (s', q)) p) := by
      funext s'
      rw [iteratedFDeriv_succ_eq_comp_right]; rfl
    have hR : iteratedFDeriv ℝ (j + 1) (fun q => deriv (fun s' => H (s', q)) s) p =
        eR (iteratedFDeriv ℝ j (fun q => fderiv ℝ (fun q' => deriv (fun s' => H (s', q')) s) q) p) := by
      rw [iteratedFDeriv_succ_eq_comp_right]; rfl
    rw [hL, hR]
    exact hcomp

/-! ### Part 4: `C^m` smoothness and `C^m` stability of `graphScalar P Z` -/

private lemma prod_le_one_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a t)
    have ha1 := h1 a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∏ i ∈ t, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    exact (mul_le_mul ha1 ht1 ht0 zero_le_one).trans_eq (one_mul 1)

private lemma graphOK_mono_same_sign_aux {P : Profile} {Z : ℝ × ℝ → ℝ} (hZ : GraphOK P Z)
    {x y₁ y₂ : ℝ} (h1 : y₁ ∈ P.E) (h2 : y₂ ∈ P.E) (hsgn : 0 < y₁ * y₂) (hle : y₁ ≤ y₂) :
    (y₂ - y₁) / 2 ≤ (y₂ + Z (x, y₂)) - (y₁ + Z (x, y₁)) := by
  have hlip := hZ.lip x y₂ h2 y₁ h1 (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hlip
  linarith [(abs_le.mp hlip).1]

private lemma graphScalar_eq_b_comp_implicit_pos {P : Profile} (hP : P.IsStrip)
    {Z Zt g : ℝ × ℝ → ℝ} (hZ_ok : GraphOK P Z)
    (hZt_eq : ∀ q : ℝ × ℝ, q.2 ∈ Icc P.lo P.hi → Zt q = Z q)
    (hZt_zero : ∀ q : ℝ × ℝ, q.2 ≤ P.lo / 2 → Zt q = 0)
    (hZt_mono : ∀ x y₁ y₂, y₁ < y₂ → y₁ + Zt (x, y₁) < y₂ + Zt (x, y₂))
    (hg : ∀ p, g p + Zt (p.1, g p) = p.2)
    {p : ℝ × ℝ} (hp : -P.lo / 2 < p.2) :
    graphScalar P Z p = P.b (g p) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hmem_lo : P.lo ∈ P.E := by simp [Profile.E, abs_of_pos hlo, hlt.le]
  have hmem_hi : P.hi ∈ P.E := by simp [Profile.E, abs_of_pos (hlo.trans hlt), hlt.le]
  have hmem_nlo : -P.lo ∈ P.E := by simp [Profile.E, abs_of_pos hlo, hlt.le]
  have hneg_lt : ∀ y ∈ P.E, y < 0 → y + Z (p.1, y) < p.2 := fun y hy hy0 => by
    have hy_le : y ≤ -P.lo := by have := hy.1; rw [abs_of_neg hy0] at this; linarith
    have hsm := (abs_le.mp (hZ_ok.small p.1 y hy)).2
    linarith
  have hhex : ∃ y ∈ P.E, y + Z (p.1, y) ≤ p.2 :=
    ⟨-P.lo, hmem_nlo, (hneg_lt (-P.lo) hmem_nlo (by linarith)).le⟩
  have hSbdd : BddAbove {y | y ∈ P.E ∧ y + Z (p.1, y) ≤ p.2} :=
    ⟨P.hi, fun y hy => (abs_le.mp hy.1.2).2⟩
  unfold graphScalar
  simp only [hhex, ↓reduceIte]
  by_cases h1 : g p < P.lo
  · have hp_lt : p.2 < P.lo + Z (p.1, P.lo) := by
      have hm := hZt_mono p.1 (g p) P.lo h1
      rw [hg p, hZt_eq (p.1, P.lo) ⟨le_rfl, hlt.le⟩] at hm; exact hm
    have hg_gt : -P.lo < g p := by
      by_contra hle; push Not at hle
      have h0 : Zt (p.1, g p) = 0 := hZt_zero (p.1, g p) (by linarith)
      have := hg p; linarith
    have hsup : sSup {y | y ∈ P.E ∧ y + Z (p.1, y) ≤ p.2} = -P.lo := by
      apply le_antisymm
      · refine csSup_le hhex fun y hy => ?_
        by_contra hgt; push Not at hgt
        rcases le_or_gt y 0 with hy0 | hy0
        · have hy_abs := hy.1.1
          rw [abs_of_nonpos hy0] at hy_abs; linarith
        · have hy_lo : P.lo ≤ y := by have := hy.1.1; rwa [abs_of_pos hy0] at this
          have hm := graphOK_mono_same_sign_aux hZ_ok (x := p.1) hmem_lo hy.1 (mul_pos hlo hy0) hy_lo
          linarith [hy.2]
      · exact le_csSup hSbdd ⟨hmem_nlo, (hneg_lt (-P.lo) hmem_nlo (by linarith)).le⟩
    rw [hsup, strip_b_eq_one_of_abs_le hP (by rw [abs_neg, abs_of_pos hlo]),
      strip_b_eq_one_of_abs_le hP (abs_le.mpr ⟨by linarith, by linarith⟩)]
  · push Not at h1
    by_cases h2 : g p ≤ P.hi
    · have hg_E : g p ∈ P.E := by
        simp [Profile.E, abs_of_pos (lt_of_lt_of_le hlo h1), h1, h2]
      have hg_root : g p + Z (p.1, g p) = p.2 := by
        rw [← hZt_eq (p.1, g p) ⟨h1, h2⟩]; exact hg p
      have hsup : sSup {y | y ∈ P.E ∧ y + Z (p.1, y) ≤ p.2} = g p := by
        apply le_antisymm
        · refine csSup_le hhex fun y hy => ?_
          by_contra hgt; push Not at hgt
          have hy_pos : 0 < y := by linarith
          have hm := graphOK_mono_same_sign_aux hZ_ok (x := p.1) hg_E hy.1
            (mul_pos (lt_of_lt_of_le hlo h1) hy_pos) hgt.le
          linarith [hy.2]
        · exact le_csSup hSbdd ⟨hg_E, hg_root.le⟩
      rw [hsup]
    · push Not at h2
      have hp_gt : P.hi + Z (p.1, P.hi) < p.2 := by
        have hm := hZt_mono p.1 P.hi (g p) h2
        rw [hg p, hZt_eq (p.1, P.hi) ⟨hlt.le, le_rfl⟩] at hm; exact hm
      have hsup : sSup {y | y ∈ P.E ∧ y + Z (p.1, y) ≤ p.2} = P.hi :=
        le_antisymm (csSup_le hhex fun y hy => (abs_le.mp hy.1.2).2)
          (le_csSup hSbdd ⟨hmem_hi, hp_gt.le⟩)
      rw [hsup, strip_b_eq_zero_of_abs_ge hP (by rw [abs_of_pos (hlo.trans hlt)]),
        strip_b_eq_zero_of_abs_ge hP (by rw [abs_of_pos (by linarith)]; exact h2.le)]

private lemma graphScalar_eq_b_comp_implicit_neg {P : Profile} (hP : P.IsStrip)
    {Z Zt g : ℝ × ℝ → ℝ} (hZ_ok : GraphOK P Z)
    (hZt_eq : ∀ q : ℝ × ℝ, q.2 ∈ Icc (-P.hi) (-P.lo) → Zt q = Z q)
    (hZt_zero : ∀ q : ℝ × ℝ, -P.lo / 2 ≤ q.2 → Zt q = 0)
    (hZt_mono : ∀ x y₁ y₂, y₁ < y₂ → y₁ + Zt (x, y₁) < y₂ + Zt (x, y₂))
    (hg : ∀ p, g p + Zt (p.1, g p) = p.2)
    {p : ℝ × ℝ} (hp : p.2 < P.lo / 2) :
    graphScalar P Z p = P.b (g p) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hmem_nlo : -P.lo ∈ P.E := by simp [Profile.E, abs_of_pos hlo, hlt.le]
  have hmem_nhi : -P.hi ∈ P.E := by simp [Profile.E, abs_of_pos (hlo.trans hlt), hlt.le]
  have hpos_gt : ∀ y ∈ P.E, 0 < y → p.2 < y + Z (p.1, y) := fun y hy hy0 => by
    have hy_ge : P.lo ≤ y := by have := hy.1; rwa [abs_of_pos hy0] at this
    have hsm := (abs_le.mp (hZ_ok.small p.1 y hy)).1
    linarith
  have hSbdd : BddAbove {y | y ∈ P.E ∧ y + Z (p.1, y) ≤ p.2} :=
    ⟨P.hi, fun y hy => (abs_le.mp hy.1.2).2⟩
  by_cases h1 : g p < -P.hi
  · have hp_lt : p.2 < -P.hi + Z (p.1, -P.hi) := by
      have hm := hZt_mono p.1 (g p) (-P.hi) h1
      rw [hg p, hZt_eq (p.1, -P.hi) ⟨le_rfl, by linarith⟩] at hm; exact hm
    have hno : ¬ ∃ y ∈ P.E, y + Z (p.1, y) ≤ p.2 := by
      rintro ⟨y, hyE, hy⟩
      rcases le_or_gt y 0 with hy0 | hy0
      · have hy_neg : y < 0 := lt_of_le_of_ne hy0 fun h0 => by
          have := hyE.1; rw [h0, abs_zero] at this; linarith
        have hy_ge : -P.hi ≤ y := (abs_le.mp hyE.2).1
        have hm := graphOK_mono_same_sign_aux hZ_ok (x := p.1) hmem_nhi hyE
          (mul_pos_of_neg_of_neg (by linarith) hy_neg) hy_ge
        linarith
      · linarith [hpos_gt y hyE hy0]
    unfold graphScalar
    simp only [hno, ↓reduceIte]
    have hnhi_abs : |-P.hi| = P.hi := by rw [abs_neg, abs_of_pos (hlo.trans hlt)]
    rw [strip_b_eq_zero_of_abs_ge hP (by rw [abs_of_pos (hlo.trans hlt)]),
      strip_b_eq_zero_of_abs_ge hP (by rw [abs_of_neg (by linarith)]; linarith)]
  · push Not at h1
    by_cases h2 : g p ≤ -P.lo
    · have hg_E : g p ∈ P.E := by
        have hgn : g p < 0 := by linarith
        simp only [Profile.E, mem_ofPred_eq, abs_of_neg hgn]
        exact ⟨by linarith, by linarith⟩
      have hg_root : g p + Z (p.1, g p) = p.2 := by
        rw [← hZt_eq (p.1, g p) ⟨h1, h2⟩]; exact hg p
      have hhex : ∃ y ∈ P.E, y + Z (p.1, y) ≤ p.2 := ⟨g p, hg_E, hg_root.le⟩
      unfold graphScalar
      simp only [hhex, ↓reduceIte]
      have hsup : sSup {y | y ∈ P.E ∧ y + Z (p.1, y) ≤ p.2} = g p := by
        apply le_antisymm
        · refine csSup_le hhex fun y hy => ?_
          by_contra hgt; push Not at hgt
          rcases le_or_gt y 0 with hy0 | hy0
          · have hy_neg : y < 0 := lt_of_le_of_ne hy0 fun h0 => by
              have := hy.1.1; rw [h0, abs_zero] at this; linarith
            have hm := graphOK_mono_same_sign_aux hZ_ok (x := p.1) hg_E hy.1
              (mul_pos_of_neg_of_neg (by linarith) hy_neg) hgt.le
            linarith [hy.2]
          · linarith [hpos_gt y hy.1 hy0, hy.2]
        · exact le_csSup hSbdd ⟨hg_E, hg_root.le⟩
      rw [hsup]
    · push Not at h2
      have hp_gt : -P.lo + Z (p.1, -P.lo) < p.2 := by
        have hm := hZt_mono p.1 (-P.lo) (g p) h2
        rw [hg p, hZt_eq (p.1, -P.lo) ⟨by linarith, le_rfl⟩] at hm; exact hm
      have hg_lt : g p < P.lo := by
        by_contra hge; push Not at hge
        have h0 : Zt (p.1, g p) = 0 := hZt_zero (p.1, g p) (by linarith)
        have := hg p; linarith
      have hhex : ∃ y ∈ P.E, y + Z (p.1, y) ≤ p.2 := ⟨-P.lo, hmem_nlo, hp_gt.le⟩
      unfold graphScalar
      simp only [hhex, ↓reduceIte]
      have hsup : sSup {y | y ∈ P.E ∧ y + Z (p.1, y) ≤ p.2} = -P.lo := by
        apply le_antisymm
        · refine csSup_le hhex fun y hy => ?_
          rcases le_or_gt y 0 with hy0 | hy0
          · have := hy.1.1; rw [abs_of_nonpos hy0] at this; linarith
          · linarith [hpos_gt y hy.1 hy0, hy.2]
        · exact le_csSup hSbdd ⟨hmem_nlo, hp_gt.le⟩
      rw [hsup, strip_b_eq_one_of_abs_le hP (by rw [abs_neg, abs_of_pos hlo]),
        strip_b_eq_one_of_abs_le hP (abs_le.mpr ⟨by linarith, by linarith⟩)]

private lemma mono_of_abs_fderiv_le_half {F : ℝ × ℝ → ℝ} (hF : Differentiable ℝ F)
    (hFy : ∀ x y, |fderiv ℝ F (x, y) (0, 1)| ≤ 1 / 2) :
    ∀ x y₁ y₂, y₁ < y₂ → y₁ + F (x, y₁) < y₂ + F (x, y₂) := by
  intro x y₁ y₂ hy
  let φ : ℝ → ℝ := fun y => y + F (x, y) - y / 2
  have hφ_d : ∀ y, HasDerivAt φ (1 / 2 + fderiv ℝ F (x, y) (0, 1)) y := fun y => by
    have h1 : HasDerivAt (fun y' : ℝ => (x, y')) (0, 1) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    have h2 : HasDerivAt (fun y' : ℝ => F (x, y')) (fderiv ℝ F (x, y) (0, 1)) y :=
      (hF (x, y)).hasFDerivAt.comp_hasDerivAt y h1
    have h3 : HasDerivAt φ (1 + fderiv ℝ F (x, y) (0, 1) - 1 / 2) y :=
      ((hasDerivAt_id y).fun_add h2).fun_sub ((hasDerivAt_id y).div_const 2)
    convert h3 using 1; ring
  have hφ_mono : Monotone φ := monotone_of_deriv_nonneg
    (fun y => (hφ_d y).differentiableAt)
    (fun y => by rw [(hφ_d y).deriv]; linarith [(abs_le.mp (hFy x y)).1])
  have := hφ_mono hy.le
  dsimp only [φ] at this
  linarith

/-- Uniform `C^k` bound on `P.b : ℝ → ℝ`. -/
lemma profile_b_deriv_bound {P : Profile} (hP : P.IsStrip) (k : ℕ) :
    ∃ Mb : ℝ, 1 ≤ Mb ∧ ∀ j ≤ k, ∀ y : ℝ, ‖iteratedFDeriv ℝ j P.b y‖ ≤ Mb := by
  have h1 : ∀ j : ℕ, ∃ B ≥ (1 : ℝ), ∀ y : ℝ, ‖iteratedFDeriv ℝ j P.b y‖ ≤ B := by
    intro j
    have hcont : Continuous (fun y : ℝ => ‖iteratedFDeriv ℝ j P.b y‖) :=
      (hP.b_smooth.continuous_iteratedFDeriv (by simp : (j : WithTop ℕ∞) ≤ ∞)).norm
    obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by linarith [hP.lo_pos, hP.lo_lt_hi] : -P.hi - 1 ≤ P.hi + 1))
      hcont.continuousOn
    refine ⟨max 1 ‖iteratedFDeriv ℝ j P.b y₀‖, le_max_left _ _, fun y => ?_⟩
    by_cases hy : y ∈ Icc (-P.hi - 1) (P.hi + 1)
    · exact (hy₀ hy).trans (le_max_right _ _)
    · simp only [mem_Icc, not_and_or, not_le] at hy
      have hev : P.b =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        rcases hy with hlt | hgt
        · filter_upwards [Iio_mem_nhds (show y < -P.hi by linarith)] with z hz
          have hz' : z < -P.hi := mem_Iio.mp hz
          exact strip_b_eq_zero_of_abs_ge hP
            (by rw [abs_of_neg (by linarith [hP.lo_pos, hP.lo_lt_hi])]; linarith)
        · filter_upwards [Ioi_mem_nhds (show P.hi < y by linarith)] with z hz
          have hz' : P.hi < z := mem_Ioi.mp hz
          exact strip_b_eq_zero_of_abs_ge hP
            (by rw [abs_of_pos (by linarith [hP.lo_pos, hP.lo_lt_hi])]; linarith)
      have h0 : iteratedFDeriv ℝ j P.b y = 0 := by
        rw [← iteratedFDerivWithin_univ,
          Filter.EventuallyEq.iteratedFDerivWithin_eq (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds j,
          iteratedFDerivWithin_univ]
        cases j with
        | zero => ext; simp
        | succ j => exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) (0 : ℝ)) y
      rw [h0, norm_zero]
      exact le_trans zero_le_one (le_max_left _ _)
  choose B hB1 hB using h1
  refine ⟨max 1 (∑ j ∈ Finset.range (k + 1), B j), le_max_left _ _, fun j hj y => ?_⟩
  exact (hB j y).trans ((Finset.single_le_sum (fun r _ => le_trans zero_le_one (hB1 r))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_max_right _ _))

/-- Restricting `iteratedFDerivWithin ℝ j f (univ ×ˢ P.E)` to `univ ×ˢ Icc a b` (one connected
component of `P.E`!) gives identical derivatives at every point of `univ ×ˢ Icc a b`! -/
private lemma iteratedFDerivWithin_restrict_component {P : Profile} (hP : P.IsStrip)
    {a b : ℝ} (hcomp : (a = P.lo ∧ b = P.hi) ∨ (a = -P.hi ∧ b = -P.lo))
    {f : ℝ × ℝ → ℝ} (j : ℕ) {p : ℝ × ℝ} (hp : p.2 ∈ Icc a b) :
    iteratedFDerivWithin ℝ j f ((univ : Set ℝ) ×ˢ Icc a b) p =
      iteratedFDerivWithin ℝ j f ((univ : Set ℝ) ×ˢ P.E) p := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hset : ((univ : Set ℝ) ×ˢ Icc a b : Set (ℝ × ℝ)) =ᶠ[𝓝 p] (univ : Set ℝ) ×ˢ P.E := by
    rw [Filter.eventuallyEqSet_iff]
    rcases hcomp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · filter_upwards [(isOpen_univ.prod isOpen_Ioi).mem_nhds
        (show p ∈ (univ : Set ℝ) ×ˢ Ioi 0 from ⟨mem_univ _, show (0 : ℝ) < p.2 by linarith [hlo, hp.1]⟩)] with q hq
      have hq0 : 0 < q.2 := hq.2
      simp only [mem_prod, mem_univ, true_and, mem_Icc, Profile.E, mem_ofPred_eq, abs_of_pos hq0]
    · filter_upwards [(isOpen_univ.prod isOpen_Iio).mem_nhds
        (show p ∈ (univ : Set ℝ) ×ˢ Iio 0 from ⟨mem_univ _, show p.2 < 0 by linarith [hlo, hp.2]⟩)] with q hq
      have hq0 : q.2 < 0 := hq.2
      simp only [mem_prod, mem_univ, true_and, mem_Icc, Profile.E, mem_ofPred_eq, abs_of_neg hq0]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  exact iteratedFDerivWithin_congr_set hset j

/-- **Theorem A (`graphScalar_contDiff_and_bounds`)**: for any strip profile `P` and order `m ≥ 1`,
if `Z` satisfies `GraphOK P Z` and `CmLe P m Z ε₀` for sufficiently small `ε₀ > 0`,
then `graphScalar P Z` is globally `ContDiff ℝ m` on `ℝ²` with uniformly bounded `C^m` norm! -/
theorem graphScalar_contDiff_and_bounds {P : Profile} (hP : P.IsStrip) (m : ℕ) (hm : 1 ≤ m) :
    ∃ ε₀ > (0 : ℝ), ∃ Cm ≥ (0 : ℝ), ∀ Z : ℝ × ℝ → ℝ,
      GraphOK P Z → CmLe P m Z ε₀ →
      ContDiff ℝ m (graphScalar P Z) ∧
      ∀ j ≤ m, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j (graphScalar P Z) p‖ ≤ Cm := by
  let η : ℝ := min ((P.hi - P.lo) / (4 * ((m : ℝ) + 1))) (P.lo / 2)
  have hη_pos : 0 < η :=
    lt_min (div_pos (sub_pos.mpr hP.lo_lt_hi) (by positivity)) (by linarith [hP.lo_pos])
  have hη_le : η ≤ (P.hi - P.lo) / (4 * ((m : ℝ) + 1)) := min_le_left _ _
  have hη_lo : η ≤ P.lo / 2 := min_le_right _ _
  have hη_le_neg : η ≤ ((-P.lo) - (-P.hi)) / (4 * ((m : ℝ) + 1)) := by
    have : (-P.lo) - (-P.hi) = P.hi - P.lo := by ring
    rw [this]; exact hη_le
  obtain ⟨Kp, hKp1, hExt_pos⟩ := hestenesExt_contDiff_and_pointwise_bound m hP.lo_lt_hi hη_pos hη_le
  obtain ⟨Kn, hKn1, hExt_neg⟩ := hestenesExt_contDiff_and_pointwise_bound m
    (by linarith [hP.lo_lt_hi] : -P.hi < -P.lo) hη_pos hη_le_neg
  obtain ⟨Cimp, hCimp_ge, hImp_bd⟩ := globalImplicit_deriv_bound
  obtain ⟨Mb, hMb1, hMb⟩ := profile_b_deriv_bound hP m
  let K : ℝ := max Kp Kn
  have hK1 : 1 ≤ K := hKp1.trans (le_max_left _ _)
  let ε₀ : ℝ := 1 / (4 * K)
  have hε₀_pos : 0 < ε₀ := by positivity
  let Dg : ℝ := max 1 (∑ r ∈ Finset.range (m + 1), Cimp r 1)
  have hDg1 : 1 ≤ Dg := le_max_left _ _
  let Cm : ℝ := max 1 ((m.factorial : ℝ) * Mb * Dg ^ m)
  refine ⟨ε₀, hε₀_pos, Cm, by positivity, fun Z hZ_ok hZ_cm => ?_⟩
  -- Build both Hestenes extensions `Ztp` (from `[P.lo, P.hi]`) and `Ztn` (from `[-P.hi, -P.lo]`)
  have hsub_pos : (univ : Set ℝ) ×ˢ Icc P.lo P.hi ⊆ (univ : Set ℝ) ×ˢ P.E :=
    fun q hq => ⟨mem_univ _, by simp [Profile.E, abs_of_pos (lt_of_lt_of_le hP.lo_pos hq.2.1), hq.2.1, hq.2.2]⟩
  have hsub_neg : (univ : Set ℝ) ×ˢ Icc (-P.hi) (-P.lo) ⊆ (univ : Set ℝ) ×ˢ P.E :=
    fun q hq => ⟨mem_univ _, by
      have hneg : q.2 < 0 := by linarith [hP.lo_pos, hq.2.2]
      simp [Profile.E, abs_of_neg hneg]; constructor <;> linarith [hq.2.1, hq.2.2]⟩
  obtain ⟨hZtp_cd, hZtp_bd⟩ := hExt_pos Z (hZ_cm.1.mono hsub_pos)
  obtain ⟨hZtn_cd, hZtn_bd⟩ := hExt_neg Z (hZ_cm.1.mono hsub_neg)
  -- Uniform `C^m` bound `≤ 1/4` for both `Ztp` and `Ztn`!
  have hZtp_le : ∀ j ≤ m, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j (hestenesExt m P.lo P.hi η Z) q‖ ≤ 1 / 4 := by
    intro j hj q
    have h1 := hZtp_bd q.1 ε₀ hε₀_pos.le (fun r hr y hy => by
      rw [iteratedFDerivWithin_restrict_component hP (Or.inl ⟨rfl, rfl⟩) r hy]
      exact hZ_cm.2 r hr (q.1, y) (hsub_pos ⟨mem_univ _, hy⟩)) j hj q.2
    have hKp_K : Kp * ε₀ ≤ 1 / 4 := by
      dsimp only [ε₀]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [le_max_left Kp Kn]
    exact h1.trans hKp_K
  have hZtn_le : ∀ j ≤ m, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j (hestenesExt m (-P.hi) (-P.lo) η Z) q‖ ≤ 1 / 4 := by
    intro j hj q
    have h1 := hZtn_bd q.1 ε₀ hε₀_pos.le (fun r hr y hy => by
      rw [iteratedFDerivWithin_restrict_component hP (Or.inr ⟨rfl, rfl⟩) r hy]
      exact hZ_cm.2 r hr (q.1, y) (hsub_neg ⟨mem_univ _, hy⟩)) j hj q.2
    have hKn_K : Kn * ε₀ ≤ 1 / 4 := by
      dsimp only [ε₀]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [le_max_right Kp Kn]
    exact h1.trans hKn_K
  -- Extract global implicit functions `gp` and `gn`!
  have hZtp_fy : ∀ x y, |fderiv ℝ (hestenesExt m P.lo P.hi η Z) (x, y) (0, 1)| ≤ 1 / 2 := fun x y => by
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ (hestenesExt m P.lo P.hi η Z) (x, y) (0, 1)‖
        ≤ ‖fderiv ℝ (hestenesExt m P.lo P.hi η Z) (x, y)‖ * ‖((0 : ℝ), (1 : ℝ))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 1 (hestenesExt m P.lo P.hi η Z) (x, y)‖ := by
          rw [norm_iteratedFDeriv_one]; simp [Prod.norm_def]
      _ ≤ 1 / 4 := hZtp_le 1 hm (x, y)
      _ ≤ 1 / 2 := by norm_num
  have hZtn_fy : ∀ x y, |fderiv ℝ (hestenesExt m (-P.hi) (-P.lo) η Z) (x, y) (0, 1)| ≤ 1 / 2 := fun x y => by
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ (hestenesExt m (-P.hi) (-P.lo) η Z) (x, y) (0, 1)‖
        ≤ ‖fderiv ℝ (hestenesExt m (-P.hi) (-P.lo) η Z) (x, y)‖ * ‖((0 : ℝ), (1 : ℝ))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 1 (hestenesExt m (-P.hi) (-P.lo) η Z) (x, y)‖ := by
          rw [norm_iteratedFDeriv_one]; simp [Prod.norm_def]
      _ ≤ 1 / 4 := hZtn_le 1 hm (x, y)
      _ ≤ 1 / 2 := by norm_num
  obtain ⟨gp, hgp_eq, _, hgp_cd, hgp_fd⟩ := globalImplicit_exists_contDiff hm hZtp_cd hZtp_fy
  obtain ⟨gn, hgn_eq, _, hgn_cd, hgn_fd⟩ := globalImplicit_exists_contDiff hm hZtn_cd hZtn_fy
  -- Helper bounding `‖iteratedFDeriv ℝ j (P.b ∘ g) p‖ ≤ Cm` for either `gp` or `gn`
  have hcomp_bd : ∀ {F g : ℝ × ℝ → ℝ}, ContDiff ℝ m F →
      (∀ x y, |fderiv ℝ F (x, y) (0, 1)| ≤ 1 / 2) →
      (∀ r ≤ m, ∀ q, ‖iteratedFDeriv ℝ r F q‖ ≤ 1 / 4) →
      ContDiff ℝ m g →
      (∀ q, fderiv ℝ g q = invSmooth (1 + fderiv ℝ F (q.1, g q) (0, 1)) •
        (ContinuousLinearMap.snd ℝ ℝ ℝ - (fderiv ℝ F (q.1, g q)).comp
          ((ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)))) →
      ∀ j ≤ m, ∀ p, ‖iteratedFDeriv ℝ j (P.b ∘ g) p‖ ≤ Cm := by
    intro F g hF hFy hF_le hg_cd hg_fd j hj p
    have hg_bd : ∀ r, 1 ≤ r → r ≤ j → ‖iteratedFDeriv ℝ r g p‖ ≤ Dg ^ r := fun r hr1 hrj => by
      have h1 := hImp_bd hm hF hFy hg_cd hg_fd p 1 le_rfl
        (fun s _ hsm => (hF_le s hsm _).trans (by norm_num)) r hr1 (hrj.trans hj)
      have h2 : Cimp r 1 ≤ Dg :=
        (Finset.single_le_sum (fun s _ => le_trans zero_le_one (hCimp_ge s 1 le_rfl))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (hrj.trans hj)))).trans (le_max_right _ _)
      exact h1.trans (h2.trans (le_self_pow₀ hDg1 (by omega)))
    have hcomp := norm_iteratedFDeriv_comp_le (hP.b_smooth.of_le (by simp)) hg_cd (by exact_mod_cast hj)
      p (fun r hr => hMb r (hr.trans hj) _) hg_bd
    have hfac : (j.factorial : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hj
    have hpow : Dg ^ j ≤ Dg ^ m := pow_le_pow_right₀ hDg1 hj
    calc ‖iteratedFDeriv ℝ j (P.b ∘ g) p‖
        ≤ (j.factorial : ℝ) * Mb * Dg ^ j := hcomp
      _ ≤ (m.factorial : ℝ) * Mb * Dg ^ m :=
        mul_le_mul (mul_le_mul_of_nonneg_right hfac (by positivity)) hpow (by positivity) (by positivity)
      _ ≤ Cm := le_max_right _ _
  -- Local agreement with `P.b ∘ gp` on `Y > -P.lo / 2` and `P.b ∘ gn` on `Y < P.lo / 2`!
  have h1m : (1 : WithTop ℕ∞) ≤ m := by exact_mod_cast hm
  have hZtp_diff : Differentiable ℝ (hestenesExt m P.lo P.hi η Z) :=
    hZtp_cd.differentiable (by intro h; rw [h] at h1m; simp at h1m)
  have hZtn_diff : Differentiable ℝ (hestenesExt m (-P.hi) (-P.lo) η Z) :=
    hZtn_cd.differentiable (by intro h; rw [h] at h1m; simp at h1m)
  have hev_pos : ∀ p : ℝ × ℝ, -P.lo / 2 < p.2 → graphScalar P Z =ᶠ[𝓝 p] P.b ∘ gp := fun p hp => by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hp] with q hq
    exact graphScalar_eq_b_comp_implicit_pos hP hZ_ok
      (fun w hw => hestenesExt_eq_on hη_pos Z hw)
      (fun w hw => hestenesExt_eq_zero hη_pos Z (Or.inl (by linarith)))
      (mono_of_abs_fderiv_le_half hZtp_diff hZtp_fy) hgp_eq hq
  have hev_neg : ∀ p : ℝ × ℝ, p.2 < P.lo / 2 → graphScalar P Z =ᶠ[𝓝 p] P.b ∘ gn := fun p hp => by
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hp] with q hq
    exact graphScalar_eq_b_comp_implicit_neg hP hZ_ok
      (fun w hw => hestenesExt_eq_on hη_pos Z hw)
      (fun w hw => hestenesExt_eq_zero hη_pos Z (Or.inr (by linarith)))
      (mono_of_abs_fderiv_le_half hZtn_diff hZtn_fy) hgn_eq hq
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro p
    rcases le_or_gt 0 p.2 with h0 | h0
    · exact ((hP.b_smooth.of_le (by simp)).comp hgp_cd).contDiffAt.congr_of_eventuallyEq
        (hev_pos p (by linarith [hP.lo_pos]))
    · exact ((hP.b_smooth.of_le (by simp)).comp hgn_cd).contDiffAt.congr_of_eventuallyEq
        (hev_neg p (by linarith [hP.lo_pos]))
  · intro j hj p
    rcases le_or_gt 0 p.2 with h0 | h0
    · have hev := hev_pos p (by linarith [hP.lo_pos])
      rw [← iteratedFDerivWithin_univ,
        Filter.EventuallyEq.iteratedFDerivWithin_eq (by rwa [nhdsWithin_univ]) hev.self_of_nhds j,
        iteratedFDerivWithin_univ]
      exact hcomp_bd hZtp_cd hZtp_fy hZtp_le hgp_cd hgp_fd j hj p
    · have hev := hev_neg p (by linarith [hP.lo_pos])
      rw [← iteratedFDerivWithin_univ,
        Filter.EventuallyEq.iteratedFDerivWithin_eq (by rwa [nhdsWithin_univ]) hev.self_of_nhds j,
        iteratedFDerivWithin_univ]
      exact hcomp_bd hZtn_cd hZtn_fy hZtn_le hgn_cd hgn_fd j hj p

/-- Core homotopy `C^m` difference lemma for two global `C^{m+1}` functions `Zt₁, Zt₂ : ℝ² → ℝ`
with `‖Zt₁‖_{C^{m+1}}, ‖Zt₂‖_{C^{m+1}} ≤ 1/4`, bounding `‖D^j (P.b ∘ g₁ - P.b ∘ g₂) p‖ ≤ C_m * δ`
at any point `p = (x, Y)` where `‖D^r (Zt₁ - Zt₂) (x, y)‖ ≤ δ` for all `y ∈ ℝ` and `r ≤ m`! -/
private lemma homotopy_implicit_diff_bound {P : Profile} (hP : P.IsStrip) (m : ℕ) :
    ∃ Ch ≥ (0 : ℝ), ∀ (Zt₁ Zt₂ g₁ g₂ : ℝ × ℝ → ℝ),
      ContDiff ℝ (m + 1 : ℕ) Zt₁ → ContDiff ℝ (m + 1 : ℕ) Zt₂ →
      (∀ r ≤ m + 1, ∀ q, ‖iteratedFDeriv ℝ r Zt₁ q‖ ≤ 1 / 4) →
      (∀ r ≤ m + 1, ∀ q, ‖iteratedFDeriv ℝ r Zt₂ q‖ ≤ 1 / 4) →
      (∀ q, g₁ q + Zt₁ (q.1, g₁ q) = q.2) →
      (∀ q, g₂ q + Zt₂ (q.1, g₂ q) = q.2) →
      ∀ (p : ℝ × ℝ) (δ : ℝ), 0 ≤ δ →
        (∀ r ≤ m, ∀ y : ℝ, ‖iteratedFDeriv ℝ r (fun q => Zt₁ q - Zt₂ q) (p.1, y)‖ ≤ δ) →
        ∀ j ≤ m, ‖iteratedFDeriv ℝ j (P.b ∘ g₁) p - iteratedFDeriv ℝ j (P.b ∘ g₂) p‖ ≤ Ch * δ := by
  obtain ⟨Mσ, hMσ1, hMσ⟩ := smoothTransition_deriv_bound (m + 1)
  obtain ⟨Mb, hMb1, hMb⟩ := profile_b_deriv_bound hP (m + 1)
  obtain ⟨Cimp, hCimp_ge, hImp_bd⟩ := globalImplicit_deriv_bound
  -- Explicit bound `BF` on `‖D^r F‖` for `F ((s, x), y) = Zt₂(x, y) + σ(s) * (Zt₁(x, y) - Zt₂(x, y))`!
  let BF : ℝ := max 1 (1 / 4 + ∑ s ∈ Finset.range (m + 2), ((m + 1).choose s : ℝ) * Mσ * (1 / 2))
  have hBF1 : 1 ≤ BF := le_max_left _ _
  let Dg : ℝ := max 1 (∑ r ∈ Finset.range (m + 2), Cimp r BF)
  have hDg1 : 1 ≤ Dg := le_max_left _ _
  let Cb' : ℝ := (m.factorial : ℝ) * Mb * Dg ^ m
  let Cinv1 : ℝ := (m.factorial : ℝ) * ((m.factorial : ℝ) * 2 ^ (m + 1)) * (BF + 1) ^ m
  let Cinv : ℝ := (m.factorial : ℝ) * Cinv1 * Dg ^ m
  let Cα : ℝ := Mσ * (∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) * Cb' * Cinv)
  let Cβ : ℝ := (m.factorial : ℝ) * Dg ^ m
  let Ch : ℝ := ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) * Cα * Cβ
  refine ⟨Ch, by positivity, fun Zt₁ Zt₂ g₁ g₂ hZt₁ hZt₂ hbd₁ hbd₂ hg₁ hg₂ p δ hδ hdiff_bd j hj => ?_⟩
  let σ : ℝ → ℝ := Real.smoothTransition
  let Δ : ℝ × ℝ → ℝ := fun q => Zt₁ q - Zt₂ q
  have hΔ_cd : ContDiff ℝ (m + 1 : ℕ) Δ := hZt₁.sub hZt₂
  have hΔ_bd : ∀ r ≤ m + 1, ∀ q, ‖iteratedFDeriv ℝ r Δ q‖ ≤ 1 / 2 := fun r hr q => by
    have hr' : (r : WithTop ℕ∞) ≤ (m + 1 : ℕ) := by exact_mod_cast hr
    rw [show Δ = Zt₁ - Zt₂ from rfl, iteratedFDeriv_sub_apply (hZt₁.contDiffAt.of_le hr') (hZt₂.contDiffAt.of_le hr')]
    calc ‖iteratedFDeriv ℝ r Zt₁ q - iteratedFDeriv ℝ r Zt₂ q‖
        ≤ ‖iteratedFDeriv ℝ r Zt₁ q‖ + ‖iteratedFDeriv ℝ r Zt₂ q‖ := norm_sub_le _ _
      _ ≤ 1 / 4 + 1 / 4 := add_le_add (hbd₁ r hr q) (hbd₂ r hr q)
      _ = 1 / 2 := by norm_num
  let πs : (ℝ × ℝ) × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let πxy : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
  have hπs_norm : ‖πs‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simp [πs, Prod.norm_def]
  have hπxy_norm : ‖πxy‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simp only [πxy, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.norm_def, one_mul]
    exact max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  let F : (ℝ × ℝ) × ℝ → ℝ := fun w => Zt₂ (πxy w) + σ (πs w) * Δ (πxy w)
  have hσ_cd : ContDiff ℝ (m + 1 : ℕ) σ := Real.smoothTransition.contDiff
  have hF_cd : ContDiff ℝ (m + 1 : ℕ) F :=
    (hZt₂.comp πxy.contDiff).add ((hσ_cd.comp πs.contDiff).mul (hΔ_cd.comp πxy.contDiff))
  have hF_bd_all : ∀ r ≤ m + 1, ∀ w : (ℝ × ℝ) × ℝ, ‖iteratedFDeriv ℝ r F w‖ ≤ BF := by
    intro r hr w
    have hr' : (r : WithTop ℕ∞) ≤ (m + 1 : ℕ) := by exact_mod_cast hr
    have hcd1 : ContDiff ℝ (m + 1 : ℕ) (Zt₂ ∘ πxy) := hZt₂.comp πxy.contDiff
    have hcd_σ : ContDiff ℝ (m + 1 : ℕ) (σ ∘ πs) := hσ_cd.comp πs.contDiff
    have hcd_Δ : ContDiff ℝ (m + 1 : ℕ) (Δ ∘ πxy) := hΔ_cd.comp πxy.contDiff
    have hcd2 : ContDiff ℝ (m + 1 : ℕ) (fun z => σ (πs z) * Δ (πxy z)) := hcd_σ.mul hcd_Δ
    have hF_add : F = (Zt₂ ∘ πxy) + fun z => σ (πs z) * Δ (πxy z) := rfl
    rw [hF_add, iteratedFDeriv_add_apply (hcd1.contDiffAt.of_le hr') (hcd2.contDiffAt.of_le hr')]
    have h1 : ‖iteratedFDeriv ℝ r (Zt₂ ∘ πxy) w‖ ≤ 1 / 4 := by
      rw [πxy.iteratedFDeriv_comp_right hZt₂ w hr']
      have hcomp := (iteratedFDeriv ℝ r Zt₂ (πxy w)).norm_compContinuousLinearMap_le (fun _ => πxy)
      have hprod : ∏ _i : Fin r, ‖πxy‖ ≤ 1 :=
        prod_le_one_aux Finset.univ (fun _ _ => norm_nonneg _) (fun _ _ => hπxy_norm)
      calc _ ≤ ‖iteratedFDeriv ℝ r Zt₂ (πxy w)‖ * 1 := hcomp.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
        _ = ‖iteratedFDeriv ℝ r Zt₂ (πxy w)‖ := mul_one _
        _ ≤ 1 / 4 := hbd₂ r hr (πxy w)
    have h2 : ‖iteratedFDeriv ℝ r (fun z => σ (πs z) * Δ (πxy z)) w‖ ≤
        ∑ s ∈ Finset.range (m + 2), ((m + 1).choose s : ℝ) * Mσ * (1 / 2) := by
      have hleib := norm_iteratedFDeriv_mul_le hcd_σ hcd_Δ w hr'
      have hsum_le : ∑ s ∈ Finset.range (r + 1), (r.choose s : ℝ) *
            ‖iteratedFDeriv ℝ s (σ ∘ πs) w‖ * ‖iteratedFDeriv ℝ (r - s) (Δ ∘ πxy) w‖ ≤
          ∑ s ∈ Finset.range (r + 1), ((m + 1).choose s : ℝ) * Mσ * (1 / 2) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have hσ_s : ‖iteratedFDeriv ℝ s (σ ∘ πs) w‖ ≤ Mσ := by
          rw [πs.iteratedFDeriv_comp_right hσ_cd w (by exact_mod_cast (hsr.trans hr))]
          have hcomp := (iteratedFDeriv ℝ s σ (πs w)).norm_compContinuousLinearMap_le (fun _ => πs)
          have hprod : ∏ _i : Fin s, ‖πs‖ ≤ 1 :=
            prod_le_one_aux Finset.univ (fun _ _ => norm_nonneg _) (fun _ _ => hπs_norm)
          calc _ ≤ ‖iteratedFDeriv ℝ s σ (πs w)‖ * 1 :=
                hcomp.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
            _ = ‖iteratedFDeriv ℝ s σ (πs w)‖ := mul_one _
            _ ≤ Mσ := hMσ s (hsr.trans hr) (πs w)
        have hΔ_rs : ‖iteratedFDeriv ℝ (r - s) (Δ ∘ πxy) w‖ ≤ 1 / 2 := by
          rw [πxy.iteratedFDeriv_comp_right hΔ_cd w (by exact_mod_cast (show r - s ≤ m + 1 by omega))]
          have hcomp := (iteratedFDeriv ℝ (r - s) Δ (πxy w)).norm_compContinuousLinearMap_le (fun _ => πxy)
          have hprod : ∏ _i : Fin (r - s), ‖πxy‖ ≤ 1 :=
            prod_le_one_aux Finset.univ (fun _ _ => norm_nonneg _) (fun _ _ => hπxy_norm)
          calc _ ≤ ‖iteratedFDeriv ℝ (r - s) Δ (πxy w)‖ * 1 :=
                hcomp.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
            _ = ‖iteratedFDeriv ℝ (r - s) Δ (πxy w)‖ := mul_one _
            _ ≤ 1 / 2 := hΔ_bd (r - s) (by omega) (πxy w)
        have hch : (r.choose s : ℝ) ≤ ((m + 1).choose s : ℝ) := by
          exact_mod_cast Nat.choose_le_choose s hr
        have hMσ_nn : 0 ≤ Mσ := le_trans zero_le_one hMσ1
        exact mul_le_mul (mul_le_mul hch hσ_s (norm_nonneg _) (Nat.cast_nonneg _))
          hΔ_rs (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hMσ_nn)
      have hsub : Finset.range (r + 1) ⊆ Finset.range (m + 2) := Finset.range_mono (by omega)
      exact (hleib.trans hsum_le).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ => by positivity)
    exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans (le_max_right _ _)
  -- Verify `|∂_y F ((s, x), y)| ≤ 1/2` globally using convexity `0 ≤ σ s ≤ 1`!
  have hFy : ∀ u y, |fderiv ℝ F (u, y) (0, 1)| ≤ 1 / 2 := by
    intro u y
    have h1m : (1 : WithTop ℕ∞) ≤ (m + 1 : ℕ) := by exact_mod_cast (Nat.succ_pos m)
    have hF_diff : Differentiable ℝ F := hF_cd.differentiable (by intro h; rw [h] at h1m; simp at h1m)
    have hZ1_diff : Differentiable ℝ Zt₁ := hZt₁.differentiable (by intro h; rw [h] at h1m; simp at h1m)
    have hZ2_diff : Differentiable ℝ Zt₂ := hZt₂.differentiable (by intro h; rw [h] at h1m; simp at h1m)
    have hpath : HasDerivAt (fun y' : ℝ => (u, y')) (0, 1) y :=
      (hasDerivAt_const y u).prodMk (hasDerivAt_id y)
    have hdF : HasDerivAt (fun y' : ℝ => F (u, y')) (fderiv ℝ F (u, y) (0, 1)) y :=
      (hF_diff (u, y)).hasFDerivAt.comp_hasDerivAt y hpath
    have hpath2 : HasDerivAt (fun y' : ℝ => (u.2, y')) (0, 1) y :=
      (hasDerivAt_const y u.2).prodMk (hasDerivAt_id y)
    have hd1 : HasDerivAt (fun y' : ℝ => Zt₁ (u.2, y')) (fderiv ℝ Zt₁ (u.2, y) (0, 1)) y :=
      (hZ1_diff (u.2, y)).hasFDerivAt.comp_hasDerivAt y hpath2
    have hd2 : HasDerivAt (fun y' : ℝ => Zt₂ (u.2, y')) (fderiv ℝ Zt₂ (u.2, y) (0, 1)) y :=
      (hZ2_diff (u.2, y)).hasFDerivAt.comp_hasDerivAt y hpath2
    have hd_conv : HasDerivAt (fun y' : ℝ => F (u, y'))
        ((1 - σ u.1) * fderiv ℝ Zt₂ (u.2, y) (0, 1) + σ u.1 * fderiv ℝ Zt₁ (u.2, y) (0, 1)) y := by
      have heq : (fun y' : ℝ => F (u, y')) = fun y' => (1 - σ u.1) * Zt₂ (u.2, y') + σ u.1 * Zt₁ (u.2, y') := by
        funext y'
        simp only [F, πxy, πs, Δ, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
        ring
      rw [heq]
      exact (hd2.const_mul (1 - σ u.1)).fun_add (hd1.const_mul (σ u.1))
    rw [hdF.unique hd_conv]
    have hσ0 : 0 ≤ σ u.1 := Real.smoothTransition.nonneg _
    have hσ1 : σ u.1 ≤ 1 := Real.smoothTransition.le_one _
    have hb1 : |fderiv ℝ Zt₁ (u.2, y) (0, 1)| ≤ 1 / 4 := by
      rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ Zt₁ (u.2, y) (0, 1)‖
          ≤ ‖fderiv ℝ Zt₁ (u.2, y)‖ * ‖((0 : ℝ), (1 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 1 Zt₁ (u.2, y)‖ := by rw [norm_iteratedFDeriv_one]; simp [Prod.norm_def]
        _ ≤ 1 / 4 := hbd₁ 1 (Nat.succ_pos m) (u.2, y)
    have hb2 : |fderiv ℝ Zt₂ (u.2, y) (0, 1)| ≤ 1 / 4 := by
      rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ Zt₂ (u.2, y) (0, 1)‖
          ≤ ‖fderiv ℝ Zt₂ (u.2, y)‖ * ‖((0 : ℝ), (1 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 1 Zt₂ (u.2, y)‖ := by rw [norm_iteratedFDeriv_one]; simp [Prod.norm_def]
        _ ≤ 1 / 4 := hbd₂ 1 (Nat.succ_pos m) (u.2, y)
    calc |(1 - σ u.1) * fderiv ℝ Zt₂ (u.2, y) (0, 1) + σ u.1 * fderiv ℝ Zt₁ (u.2, y) (0, 1)|
        ≤ |(1 - σ u.1) * fderiv ℝ Zt₂ (u.2, y) (0, 1)| + |σ u.1 * fderiv ℝ Zt₁ (u.2, y) (0, 1)| := abs_add_le _ _
      _ = (1 - σ u.1) * |fderiv ℝ Zt₂ (u.2, y) (0, 1)| + σ u.1 * |fderiv ℝ Zt₁ (u.2, y) (0, 1)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hσ0]
      _ ≤ (1 - σ u.1) * (1 / 4) + σ u.1 * (1 / 4) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hb2 (by linarith))
            (mul_le_mul_of_nonneg_left hb1 hσ0)
      _ ≤ 1 / 2 := by linarith
  -- Apply `globalImplicit_exists_contDiff` to `F`!
  obtain ⟨G, hG_eq, hG_uniq, hG_cd, hG_fd⟩ :=
    globalImplicit_exists_contDiff (Nat.succ_pos m) hF_cd hFy
  -- Identify `G ((0, q.1), q.2) = g₂ q` and `G ((1, q.1), q.2) = g₁ q`!
  have hG0 : ∀ q : ℝ × ℝ, G ((0, q.1), q.2) = g₂ q := fun q => by
    symm; refine hG_uniq ((0, q.1), q.2) (g₂ q) ?_
    simp only [F, πxy, πs, σ, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Real.smoothTransition.zero_of_nonpos le_rfl, zero_mul, add_zero]
    exact hg₂ q
  have hG1 : ∀ q : ℝ × ℝ, G ((1, q.1), q.2) = g₁ q := fun q => by
    symm; refine hG_uniq ((1, q.1), q.2) (g₁ q) ?_
    simp only [F, πxy, πs, Δ, σ, Real.smoothTransition.one_of_one_le le_rfl, one_mul,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    have := hg₁ q; linarith
  -- Define `H : ℝ × (ℝ × ℝ) → ℝ := fun (s, q) => P.b (G ((s, q.1), q.2))`!
  let sw : ℝ × (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ) :=
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hsw_apply : ∀ (s : ℝ) (q : ℝ × ℝ), sw (s, q) = ((s, q.1), q.2) := fun _ _ => rfl
  let H : ℝ × (ℝ × ℝ) → ℝ := fun a => P.b (G (sw a))
  have hH_cd : ContDiff ℝ (m + 1 : ℕ) H :=
    (hP.b_smooth.of_le (by simp)).comp (hG_cd.comp sw.contDiff)
  -- Compute `deriv (fun s' => H (s', q)) s`!
  have hds_H : ∀ (s : ℝ) (q : ℝ × ℝ),
      deriv (fun s' => H (s', q)) s =
        -(deriv P.b (G ((s, q.1), q.2)) *
          invSmooth (1 + fderiv ℝ F ((s, q.1), G ((s, q.1), q.2)) (0, 1)) *
          deriv σ s) * Δ (q.1, G ((s, q.1), q.2)) := by
    intro s q
    have h1m : (1 : WithTop ℕ∞) ≤ (m + 1 : ℕ) := by exact_mod_cast (Nat.succ_pos m)
    have hG_diff : Differentiable ℝ G := hG_cd.differentiable (by intro h; rw [h] at h1m; simp at h1m)
    have hF_diff : Differentiable ℝ F := hF_cd.differentiable (by intro h; rw [h] at h1m; simp at h1m)
    have hpath : HasDerivAt (fun s' : ℝ => ((s', q.1), q.2)) (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) s :=
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s q.1)).prodMk (hasDerivAt_const s q.2)
    have hdG : HasDerivAt (fun s' => G ((s', q.1), q.2))
        (fderiv ℝ G ((s, q.1), q.2) (((1 : ℝ), (0 : ℝ)), (0 : ℝ))) s :=
      (hG_diff ((s, q.1), q.2)).hasFDerivAt.comp_hasDerivAt s hpath
    have hdH : HasDerivAt (fun s' => H (s', q))
        (deriv P.b (G ((s, q.1), q.2)) * fderiv ℝ G ((s, q.1), q.2) (((1 : ℝ), (0 : ℝ)), (0 : ℝ))) s :=
      ((hP.b_smooth.differentiable (by simp) _).hasDerivAt).comp s hdG
    rw [hdH.deriv, hG_fd ((s, q.1), q.2)]
    change deriv P.b (G ((s, q.1), q.2)) *
        (invSmooth (1 + (fderiv ℝ F ((s, q.1), G ((s, q.1), q.2))) (0, 1)) *
          (0 - (fderiv ℝ F ((s, q.1), G ((s, q.1), q.2))) (((1 : ℝ), (0 : ℝ)), (0 : ℝ)))) = _
    -- Compute `fderiv ℝ F ((s, q.1), G ((s, q.1), q.2)) (((1, 0), 0)) = deriv σ s * Δ (q.1, G ...)`!
    set y0 := G ((s, q.1), q.2)
    have hpathF : HasDerivAt (fun s' : ℝ => ((s', q.1), y0)) (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) s :=
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s q.1)).prodMk (hasDerivAt_const s y0)
    have hdF1 : HasDerivAt (fun s' : ℝ => F ((s', q.1), y0))
        (fderiv ℝ F ((s, q.1), y0) (((1 : ℝ), (0 : ℝ)), (0 : ℝ))) s := by
      exact (hF_diff ((s, q.1), y0)).hasFDerivAt.comp_hasDerivAt s hpathF
    have hdF2 : HasDerivAt (fun s' : ℝ => F ((s', q.1), y0)) (deriv σ s * Δ (q.1, y0)) s := by
      have heq : (fun s' : ℝ => F ((s', q.1), y0)) = fun s' => Zt₂ (q.1, y0) + σ s' * Δ (q.1, y0) := by
        funext s'; rfl
      rw [heq]
      have hσd : HasDerivAt σ (deriv σ s) s :=
        ((Real.smoothTransition.contDiff (n := (1 : ℕ))).differentiable (by simp) s).hasDerivAt
      simpa using (hasDerivAt_const s (Zt₂ (q.1, y0))).fun_add (hσd.mul_const (Δ (q.1, y0)))
    rw [hdF1.unique hdF2]
    ring
  -- For EVERY fixed `s ∈ [0, 1]`, bound `‖iteratedFDeriv ℝ j (fun q => deriv (fun s' => H (s', q)) s) p‖ ≤ Ch * δ`!
  have hderiv_bound : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ j (fun q => deriv (fun s' => H (s', q)) s) p‖ ≤ Ch * δ := by
    intro s _
    -- Spatial slice `gs q := G ((s, q.1), q.2)` is `C^{m+1}` and `‖D^r gs p‖ ≤ Dg^r` for `1 ≤ r ≤ m`!
    let slice : ℝ × ℝ → (ℝ × ℝ) × ℝ := fun q => ((s, q.1), q.2)
    let sliceL : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ) :=
      (((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
    have hslice_eq : slice = fun q => ((s, 0), 0) + sliceL q := by
      funext q; ext <;> simp [slice, sliceL]
    have hsliceL_norm : ‖sliceL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simp [sliceL, Prod.norm_def]
    let gs : ℝ × ℝ → ℝ := G ∘ slice
    have hgs_cd : ContDiff ℝ (m + 1 : ℕ) gs :=
      hG_cd.comp (by rw [hslice_eq]; exact contDiff_const.add sliceL.contDiff)
    have hgs_bd : ∀ r, 1 ≤ r → r ≤ m → ‖iteratedFDeriv ℝ r gs p‖ ≤ Dg ^ r := by
      intro r hr1 hrm
      have h1 : iteratedFDeriv ℝ r gs p =
          (iteratedFDeriv ℝ r G (slice p)).compContinuousLinearMap (fun _ => sliceL) := by
        have hcomp : gs = (G ∘ fun w => (((s, (0 : ℝ)), (0 : ℝ)) + id w)) ∘ sliceL := by
          funext q; simp [gs, hslice_eq]
        rw [hcomp, sliceL.iteratedFDeriv_comp_right (hG_cd.comp (contDiff_const.add contDiff_id)) p
          (by exact_mod_cast (show r ≤ m + 1 by omega)),
          show (G ∘ fun w => ((s, (0 : ℝ)), (0 : ℝ)) + id w) = fun w => G (((s, (0 : ℝ)), (0 : ℝ)) + w) from rfl,
          iteratedFDeriv_comp_add_left]
        have hsp : ((s, (0 : ℝ)), (0 : ℝ)) + sliceL p = slice p := by
          rw [hslice_eq]
        rw [hsp]
      rw [h1]
      have hcomp := (iteratedFDeriv ℝ r G (slice p)).norm_compContinuousLinearMap_le (fun _ => sliceL)
      have hprod : ∏ _i : Fin r, ‖sliceL‖ ≤ 1 :=
        prod_le_one_aux Finset.univ (fun _ _ => norm_nonneg _) (fun _ _ => hsliceL_norm)
      have hG_r := hImp_bd (Nat.succ_pos m) hF_cd hFy hG_cd hG_fd (slice p) BF hBF1
        (fun k _ hkm => hF_bd_all k hkm _) r hr1 (by omega)
      have hC_Dg : Cimp r BF ≤ Dg :=
        (Finset.single_le_sum (fun k _ => le_trans zero_le_one (hCimp_ge k BF hBF1))
          (Finset.mem_range.mpr (by omega : r < m + 2))).trans (le_max_right _ _)
      calc _ ≤ ‖iteratedFDeriv ℝ r G (slice p)‖ * 1 :=
            hcomp.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
        _ = ‖iteratedFDeriv ℝ r G (slice p)‖ := mul_one _
        _ ≤ Cimp r BF := hG_r
        _ ≤ Dg := hC_Dg
        _ ≤ Dg ^ r := le_self_pow₀ hDg1 (by omega)
    -- Map `φs : ℝ × ℝ → (ℝ × ℝ) × ℝ := fun q => ((s, q.1), gs q)` and `ψs : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, gs q)`
    let ψs : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, gs q)
    let φs : ℝ × ℝ → (ℝ × ℝ) × ℝ := fun q => ((s, q.1), gs q)
    have hψs_cd : ContDiff ℝ m ψs := contDiff_fst.prodMk (hgs_cd.of_le (by exact_mod_cast Nat.le_succ m))
    have hφs_cd : ContDiff ℝ m φs :=
      (contDiff_const.prodMk contDiff_fst).prodMk (hgs_cd.of_le (by exact_mod_cast Nat.le_succ m))
    have hψs_bd : ∀ r, 1 ≤ r → r ≤ m → ‖iteratedFDeriv ℝ r ψs p‖ ≤ Dg ^ r := fun r hr1 hrm => by
      have h1 := norm_iteratedFDeriv_prod_id_le (hgs_cd.of_le (by exact_mod_cast Nat.le_succ m)) p hr1 hrm
      exact h1.trans (max_le (one_le_pow₀ hDg1) (hgs_bd r hr1 hrm))
    have hφs_bd : ∀ r, 1 ≤ r → r ≤ m → ‖iteratedFDeriv ℝ r φs p‖ ≤ Dg ^ r := fun r hr1 hrm => by
      have heq : φs = (fun w => ((s, 0), 0) + sliceL w) ∘ ψs := by
        funext q; ext <;> simp [φs, ψs, sliceL]
      have hcomp : iteratedFDeriv ℝ r φs p =
          sliceL.compContinuousMultilinearMap (iteratedFDeriv ℝ r ψs p) := by
        have hadd : φs = (fun _ : ℝ × ℝ => ((s, (0 : ℝ)), (0 : ℝ))) + (sliceL ∘ ψs) := by
          funext q; ext <;> simp [φs, ψs, sliceL]
        rw [hadd, iteratedFDeriv_add_apply contDiffAt_const
          ((sliceL.contDiff.comp hψs_cd).contDiffAt.of_le (by exact_mod_cast hrm)),
          congrFun (iteratedFDeriv_const_of_ne (by omega : r ≠ 0) ((s, (0 : ℝ)), (0 : ℝ))) p,
          Pi.zero_apply, zero_add,
          sliceL.iteratedFDeriv_comp_left (hψs_cd.contDiffAt.of_le (by exact_mod_cast hrm)) le_rfl]
      rw [hcomp]
      calc ‖sliceL.compContinuousMultilinearMap (iteratedFDeriv ℝ r ψs p)‖
          ≤ ‖sliceL‖ * ‖iteratedFDeriv ℝ r ψs p‖ := ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
        _ ≤ 1 * Dg ^ r := mul_le_mul hsliceL_norm (hψs_bd r hr1 hrm) (norm_nonneg _) zero_le_one
        _ = Dg ^ r := one_mul _
    -- Factor `fun q => deriv (fun s' => H (s', q)) s` as `α * β`!
    let f₁ : ℝ × ℝ → ℝ := (deriv P.b) ∘ gs
    let eval01 : (((ℝ × ℝ) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (((0 : ℝ), (0 : ℝ)), (1 : ℝ))
    let f₂_base : (ℝ × ℝ) × ℝ → ℝ := fun w => invSmooth (1 + eval01 (fderiv ℝ F w))
    let f₂ : ℝ × ℝ → ℝ := f₂_base ∘ φs
    let α : ℝ × ℝ → ℝ := fun q => (-(deriv σ s)) * (f₁ q * f₂ q)
    let β : ℝ × ℝ → ℝ := Δ ∘ ψs
    have hfac_eq : (fun q => deriv (fun s' => H (s', q)) s) = fun q => α q * β q := by
      funext q; rw [hds_H s q]
      simp only [α, β, f₁, f₂, f₂_base, φs, ψs, gs, slice, Function.comp_apply,
        eval01, ContinuousLinearMap.apply_apply]
      change -(deriv P.b (G ((s, q.1), q.2)) *
          invSmooth (1 + (fderiv ℝ F ((s, q.1), G ((s, q.1), q.2))) (((0 : ℝ), (0 : ℝ)), (1 : ℝ))) *
          deriv σ s) * Δ (q.1, G ((s, q.1), q.2)) = _
      ring
    rw [hfac_eq]
    -- Smoothness of `f₁, f₂, α, β` at order `m`
    have hPb'_cd : ContDiff ℝ m (deriv P.b) :=
      ((contDiff_succ_iff_deriv (n := (m : ℕ))).mp (hP.b_smooth.of_le (by simp))).2.2
    have hf₁_cd : ContDiff ℝ m f₁ :=
      hPb'_cd.comp (hgs_cd.of_le (by exact_mod_cast Nat.le_succ m))
    have hF_fd_cd : ContDiff ℝ m (fderiv ℝ F) := hF_cd.fderiv_right le_rfl
    have hlinF_cd : ContDiff ℝ m (fun w : (ℝ × ℝ) × ℝ => 1 + eval01 (fderiv ℝ F w)) :=
      contDiff_const.add (eval01.contDiff.comp hF_fd_cd)
    have hf₂_base_cd : ContDiff ℝ m f₂_base := (invSmooth_contDiff.of_le (by simp)).comp hlinF_cd
    have hf₂_cd : ContDiff ℝ m f₂ := hf₂_base_cd.comp hφs_cd
    have hα_cd : ContDiff ℝ m α := contDiff_const.mul (hf₁_cd.mul hf₂_cd)
    have hβ_cd : ContDiff ℝ m β := (hΔ_cd.of_le (by exact_mod_cast Nat.le_succ m)).comp hψs_cd
    -- Bound `‖iteratedFDeriv ℝ r f₁ p‖ ≤ Cb'` for `r ≤ m`
    have hf₁_bd : ∀ r ≤ m, ‖iteratedFDeriv ℝ r f₁ p‖ ≤ Cb' := by
      intro r hrm
      have hb'_bd : ∀ k ≤ r, ‖iteratedFDeriv ℝ k (deriv P.b) (gs p)‖ ≤ Mb := fun k hk => by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← iteratedDeriv_succ',
          ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact hMb (k + 1) (by omega) (gs p)
      have hcomp := norm_iteratedFDeriv_comp_le hPb'_cd
        (hgs_cd.of_le (by exact_mod_cast Nat.le_succ m)) (by exact_mod_cast hrm) p hb'_bd
        (fun k hk1 hkr => hgs_bd k hk1 (hkr.trans hrm))
      exact hcomp.trans (mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hrm) (by positivity))
        (pow_le_pow_right₀ hDg1 hrm) (by positivity) (by positivity))
    -- Bound `‖iteratedFDeriv ℝ r f₂ p‖ ≤ Cinv` for `r ≤ m`
    have hf₂_bd : ∀ r ≤ m, ‖iteratedFDeriv ℝ r f₂ p‖ ≤ Cinv := by
      intro r hrm
      have heval01_norm : ‖eval01‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
        calc ‖L (((0 : ℝ), (0 : ℝ)), (1 : ℝ))‖ ≤ ‖L‖ * ‖(((0 : ℝ), (0 : ℝ)), (1 : ℝ))‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = 1 * ‖L‖ := by simp [Prod.norm_def]
      have hlinF_bd : ∀ k, 1 ≤ k → k ≤ m →
          ‖iteratedFDeriv ℝ k (fun w : (ℝ × ℝ) × ℝ => 1 + eval01 (fderiv ℝ F w)) (φs p)‖ ≤ (BF + 1) ^ k := by
        intro k hk1 hkm
        have hk' : (k : WithTop ℕ∞) ≤ m := by exact_mod_cast hkm
        have hadd : (fun w : (ℝ × ℝ) × ℝ => 1 + eval01 (fderiv ℝ F w)) =
            (fun _ => (1 : ℝ)) + (eval01 ∘ fderiv ℝ F) := rfl
        have h0 : iteratedFDeriv ℝ k (fun _ : (ℝ × ℝ) × ℝ => (1 : ℝ)) (φs p) = 0 :=
          congrFun (iteratedFDeriv_const_of_ne (by omega : k ≠ 0) (1 : ℝ)) (φs p)
        rw [hadd, iteratedFDeriv_add_apply contDiffAt_const ((eval01.contDiff.comp hF_fd_cd).contDiffAt.of_le hk'),
          h0, zero_add, eval01.iteratedFDeriv_comp_left (hF_fd_cd.contDiffAt.of_le hk') le_rfl]
        calc ‖eval01.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ F) (φs p))‖
            ≤ ‖eval01‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ F) (φs p)‖ :=
              ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
          _ ≤ 1 * ‖iteratedFDeriv ℝ (k + 1) F (φs p)‖ := by
              rw [norm_iteratedFDeriv_fderiv]
              exact mul_le_mul_of_nonneg_right heval01_norm (norm_nonneg _)
          _ = ‖iteratedFDeriv ℝ (k + 1) F (φs p)‖ := one_mul _
          _ ≤ BF := hF_bd_all (k + 1) (by omega) (φs p)
          _ ≤ BF + 1 := by linarith
          _ ≤ (BF + 1) ^ k := le_self_pow₀ (by linarith) (by omega)
      have hf₂_base_bd : ∀ k ≤ r, ‖iteratedFDeriv ℝ k f₂_base (φs p)‖ ≤ Cinv1 := fun k hk => by
        have h12 : 1 / 2 ≤ 1 + eval01 (fderiv ℝ F (φs p)) := by
          change 1 / 2 ≤ 1 + (fderiv ℝ F ((s, p.1), gs p)) (0, 1)
          linarith [(abs_le.mp (hFy (s, p.1) (gs p))).1]
        have hinv_bd : ∀ i ≤ k, ‖iteratedFDeriv ℝ i invSmooth (1 + eval01 (fderiv ℝ F (φs p)))‖ ≤
            (m.factorial : ℝ) * 2 ^ (m + 1) := fun i hi =>
          (norm_iteratedFDeriv_invSmooth_le i h12).trans
            (mul_le_mul (by exact_mod_cast Nat.factorial_le (by omega))
              (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (Nat.cast_nonneg _))
        have hcomp := norm_iteratedFDeriv_comp_le (invSmooth_contDiff.of_le (by simp))
          hlinF_cd (by exact_mod_cast (hk.trans hrm)) (φs p) hinv_bd
          (fun i hi1 hik => hlinF_bd i hi1 (by omega))
        exact hcomp.trans (mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le (by omega))
          (by positivity)) (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity) (by positivity))
      have hcomp := norm_iteratedFDeriv_comp_le hf₂_base_cd hφs_cd (by exact_mod_cast hrm) p hf₂_base_bd
        (fun k hk1 hkr => hφs_bd k hk1 (hkr.trans hrm))
      exact hcomp.trans (mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hrm)
        (by positivity)) (pow_le_pow_right₀ hDg1 hrm) (by positivity) (by positivity))
    -- Bound `‖iteratedFDeriv ℝ r α p‖ ≤ Cα` for `r ≤ m`
    have hα_bd : ∀ r ≤ m, ‖iteratedFDeriv ℝ r α p‖ ≤ Cα := by
      intro r hrm
      have hσ' : |deriv σ s| ≤ Mσ := by
        have h := hMσ 1 (Nat.succ_pos m) s
        rwa [norm_iteratedFDeriv_one, norm_deriv_eq_norm_fderiv.symm, Real.norm_eq_abs] at h
      have hsm : iteratedFDeriv ℝ r α p = (-(deriv σ s)) • iteratedFDeriv ℝ r (fun q => f₁ q * f₂ q) p := by
        show iteratedFDeriv ℝ r ((-(deriv σ s)) • (fun q => f₁ q * f₂ q)) p = _
        rw [iteratedFDeriv_const_smul_apply ((hf₁_cd.mul hf₂_cd).contDiffAt.of_le (by exact_mod_cast hrm))]
      rw [hsm, norm_smul, Real.norm_eq_abs, abs_neg]
      have hleib := norm_iteratedFDeriv_mul_le hf₁_cd hf₂_cd p (by exact_mod_cast hrm)
      have hsum : ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) *
            ‖iteratedFDeriv ℝ k f₁ p‖ * ‖iteratedFDeriv ℝ (r - k) f₂ p‖ ≤
          ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * Cb' * Cinv := by
        calc _ ≤ ∑ k ∈ Finset.range (r + 1), (m.choose k : ℝ) * Cb' * Cinv := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              exact mul_le_mul (mul_le_mul (by exact_mod_cast Nat.choose_le_choose k hrm)
                (hf₁_bd k (hkr.trans hrm)) (norm_nonneg _) (Nat.cast_nonneg _))
                (hf₂_bd (r - k) (by omega)) (norm_nonneg _) (by positivity)
          _ ≤ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * Cb' * Cinv :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => by positivity
      exact mul_le_mul hσ' (hleib.trans hsum) (norm_nonneg _) (by positivity)
    -- Bound `‖iteratedFDeriv ℝ r β p‖ ≤ Cβ * δ` for `r ≤ m`! (Uses `hdiff_bd` at the SAME `p.1`!)
    have hβ_bd : ∀ r ≤ m, ‖iteratedFDeriv ℝ r β p‖ ≤ Cβ * δ := by
      intro r hrm
      have hcomp := norm_iteratedFDeriv_comp_le (hΔ_cd.of_le (by exact_mod_cast Nat.le_succ m))
        hψs_cd (by exact_mod_cast hrm) p
        (fun k hk => hdiff_bd k (hk.trans hrm) (gs p))
        (fun k hk1 hkr => hψs_bd k hk1 (hkr.trans hrm))
      have hfac : (r.factorial : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hrm
      have hpow : Dg ^ r ≤ Dg ^ m := pow_le_pow_right₀ hDg1 hrm
      calc ‖iteratedFDeriv ℝ r β p‖
          ≤ (r.factorial : ℝ) * δ * Dg ^ r := hcomp
        _ = (r.factorial : ℝ) * Dg ^ r * δ := by ring
        _ ≤ (m.factorial : ℝ) * Dg ^ m * δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hfac hpow (by positivity) (Nat.cast_nonneg _)) hδ
    -- Final Leibniz on `α * β` at order `j ≤ m`!
    have hleib := norm_iteratedFDeriv_mul_le hα_cd hβ_cd p (by exact_mod_cast hj)
    calc ‖iteratedFDeriv ℝ j (fun q => α q * β q) p‖
        ≤ ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) *
            ‖iteratedFDeriv ℝ r α p‖ * ‖iteratedFDeriv ℝ (j - r) β p‖ := hleib
      _ ≤ ∑ r ∈ Finset.range (j + 1), (m.choose r : ℝ) * Cα * (Cβ * δ) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          exact mul_le_mul (mul_le_mul (by exact_mod_cast Nat.choose_le_choose r hj)
            (hα_bd r (hrj.trans hj)) (norm_nonneg _) (Nat.cast_nonneg _))
            (hβ_bd (j - r) (by omega)) (norm_nonneg _) (by positivity)
      _ ≤ ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) * Cα * (Cβ * δ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => by positivity
      _ = Ch * δ := by
          dsimp only [Ch]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by ring
  -- Apply 1D MVT in `s ∈ [0, 1]` using `hasDerivAt_iteratedFDeriv_param`!
  have hH_j1 : ContDiff ℝ (j + 1 : ℕ) H := hH_cd.of_le (by exact_mod_cast (show j + 1 ≤ m + 1 by omega))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hasDerivAt_iteratedFDeriv_param j hH_j1 s p).hasDerivWithinAt)
    hderiv_bound (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  rw [sub_zero, Real.norm_eq_abs, abs_of_pos zero_lt_one, mul_one] at hmvt
  have hH1 : (fun q => H (1, q)) = P.b ∘ g₁ := funext fun q => by simp [H, sw, hG1 q]
  have hH0 : (fun q => H (0, q)) = P.b ∘ g₂ := funext fun q => by simp [H, sw, hG0 q]
  rwa [hH1, hH0] at hmvt

/-- **Theorem B (`graphScalar_sub_cm_le`)**: for any strip profile `P` and order `m`,
if `Z₁, Z₂` satisfy `GraphOK P`, `CmLe P (m + 1) Z₁ ε₀`, `CmLe P (m + 1) Z₂ ε₀`, and
`‖D^r (Z₁ - Z₂)‖ ≤ δ` on `Ioo (-R) R ×ˢ P.E` for `r ≤ m`, then for every `j ≤ m` and every
`p : ℝ × ℝ` with `|p.1| < R`:
`‖iteratedFDeriv ℝ j (fun z => graphScalar P Z₁ z - graphScalar P Z₂ z) p‖ ≤ Cm * δ`! -/
theorem graphScalar_sub_cm_le {P : Profile} (hP : P.IsStrip) (m : ℕ) :
    ∃ ε₀ > (0 : ℝ), ∃ Cm ≥ (0 : ℝ), ∀ (Z₁ Z₂ : ℝ × ℝ → ℝ) (R δ : ℝ),
      0 < R → 0 ≤ δ → GraphOK P Z₁ → GraphOK P Z₂ →
      CmLe P (m + 1) Z₁ ε₀ → CmLe P (m + 1) Z₂ ε₀ →
      (∀ r ≤ m + 1, ∀ q ∈ Ioo (-R) R ×ˢ P.E,
        ‖iteratedFDerivWithin ℝ r (fun z => Z₁ z - Z₂ z) ((univ : Set ℝ) ×ˢ P.E) q‖ ≤ δ) →
      ∀ j ≤ m, ∀ p : ℝ × ℝ, |p.1| < R →
        ‖iteratedFDeriv ℝ j (fun z => graphScalar P Z₁ z - graphScalar P Z₂ z) p‖ ≤ Cm * δ := by
  let m₁ : ℕ := m + 1
  let η : ℝ := min ((P.hi - P.lo) / (4 * ((m₁ : ℝ) + 1))) (P.lo / 2)
  have hη_pos : 0 < η :=
    lt_min (div_pos (sub_pos.mpr hP.lo_lt_hi) (by positivity)) (by linarith [hP.lo_pos])
  have hη_le : η ≤ (P.hi - P.lo) / (4 * ((m₁ : ℝ) + 1)) := min_le_left _ _
  have hη_lo : η ≤ P.lo / 2 := min_le_right _ _
  have hη_le_neg : η ≤ ((-P.lo) - (-P.hi)) / (4 * ((m₁ : ℝ) + 1)) := by
    have : (-P.lo) - (-P.hi) = P.hi - P.lo := by ring
    rw [this]; exact hη_le
  obtain ⟨Kp, hKp1, hExt_pos⟩ := hestenesExt_contDiff_and_pointwise_bound m₁ hP.lo_lt_hi hη_pos hη_le
  obtain ⟨Kn, hKn1, hExt_neg⟩ := hestenesExt_contDiff_and_pointwise_bound m₁
    (by linarith [hP.lo_lt_hi] : -P.hi < -P.lo) hη_pos hη_le_neg
  obtain ⟨Ch, hCh_nn, hHom⟩ := homotopy_implicit_diff_bound hP m
  let K : ℝ := max Kp Kn
  have hK1 : 1 ≤ K := hKp1.trans (le_max_left _ _)
  let ε₀ : ℝ := 1 / (4 * K)
  have hε₀_pos : 0 < ε₀ := by positivity
  refine ⟨ε₀, hε₀_pos, Ch * K, by positivity, fun Z₁ Z₂ R δ hR hδ hok₁ hok₂ hcm₁ hcm₂ hdiff j hj p hpR => ?_⟩
  have hsub_pos : (univ : Set ℝ) ×ˢ Icc P.lo P.hi ⊆ (univ : Set ℝ) ×ˢ P.E :=
    fun q hq => ⟨mem_univ _, by simp [Profile.E, abs_of_pos (lt_of_lt_of_le hP.lo_pos hq.2.1), hq.2.1, hq.2.2]⟩
  have hsub_neg : (univ : Set ℝ) ×ˢ Icc (-P.hi) (-P.lo) ⊆ (univ : Set ℝ) ×ˢ P.E :=
    fun q hq => ⟨mem_univ _, by
      have hneg : q.2 < 0 := by linarith [hP.lo_pos, hq.2.2]
      simp [Profile.E, abs_of_neg hneg]; constructor <;> linarith [hq.2.1, hq.2.2]⟩
  have hp1_Ioo : p.1 ∈ Ioo (-R) R := abs_lt.mp hpR
  have h1m : (1 : WithTop ℕ∞) ≤ (m₁ : ℕ) := by exact_mod_cast (Nat.succ_pos m)
  rcases le_or_gt 0 p.2 with h0 | h0
  · let Zt₁ := hestenesExt m₁ P.lo P.hi η Z₁
    let Zt₂ := hestenesExt m₁ P.lo P.hi η Z₂
    obtain ⟨hZt₁_cd, hZt₁_bd⟩ := hExt_pos Z₁ (hcm₁.1.mono hsub_pos)
    obtain ⟨hZt₂_cd, hZt₂_bd⟩ := hExt_pos Z₂ (hcm₂.1.mono hsub_pos)
    obtain ⟨_, hZtd_bd⟩ := hExt_pos (fun z => Z₁ z - Z₂ z) ((hcm₁.1.sub hcm₂.1).mono hsub_pos)
    have hbd₁ : ∀ r ≤ m₁, ∀ q, ‖iteratedFDeriv ℝ r Zt₁ q‖ ≤ 1 / 4 := fun r hr q => by
      have h1 := hZt₁_bd q.1 ε₀ hε₀_pos.le (fun s hs y hy => by
        rw [iteratedFDerivWithin_restrict_component hP (Or.inl ⟨rfl, rfl⟩) s hy]
        exact hcm₁.2 s hs (q.1, y) (hsub_pos ⟨mem_univ _, hy⟩)) r hr q.2
      exact h1.trans (by dsimp only [ε₀]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [le_max_left Kp Kn])
    have hbd₂ : ∀ r ≤ m₁, ∀ q, ‖iteratedFDeriv ℝ r Zt₂ q‖ ≤ 1 / 4 := fun r hr q => by
      have h1 := hZt₂_bd q.1 ε₀ hε₀_pos.le (fun s hs y hy => by
        rw [iteratedFDerivWithin_restrict_component hP (Or.inl ⟨rfl, rfl⟩) s hy]
        exact hcm₂.2 s hs (q.1, y) (hsub_pos ⟨mem_univ _, hy⟩)) r hr q.2
      exact h1.trans (by dsimp only [ε₀]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [le_max_left Kp Kn])
    have hfy₁ : ∀ x y, |fderiv ℝ Zt₁ (x, y) (0, 1)| ≤ 1 / 2 := fun x y => by
      rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ Zt₁ (x, y) (0, 1)‖ ≤ ‖fderiv ℝ Zt₁ (x, y)‖ * ‖((0 : ℝ), (1 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 1 Zt₁ (x, y)‖ := by rw [norm_iteratedFDeriv_one]; simp [Prod.norm_def]
        _ ≤ 1 / 4 := hbd₁ 1 (Nat.succ_pos m) (x, y)
        _ ≤ 1 / 2 := by norm_num
    have hfy₂ : ∀ x y, |fderiv ℝ Zt₂ (x, y) (0, 1)| ≤ 1 / 2 := fun x y => by
      rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ Zt₂ (x, y) (0, 1)‖ ≤ ‖fderiv ℝ Zt₂ (x, y)‖ * ‖((0 : ℝ), (1 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 1 Zt₂ (x, y)‖ := by rw [norm_iteratedFDeriv_one]; simp [Prod.norm_def]
        _ ≤ 1 / 4 := hbd₂ 1 (Nat.succ_pos m) (x, y)
        _ ≤ 1 / 2 := by norm_num
    obtain ⟨g₁, hg₁_eq, _, hg₁_cd, _⟩ := globalImplicit_exists_contDiff (Nat.succ_pos m) hZt₁_cd hfy₁
    obtain ⟨g₂, hg₂_eq, _, hg₂_cd, _⟩ := globalImplicit_exists_contDiff (Nat.succ_pos m) hZt₂_cd hfy₂
    have hdiff_p1 : ∀ r ≤ m, ∀ y : ℝ, ‖iteratedFDeriv ℝ r (fun q => Zt₁ q - Zt₂ q) (p.1, y)‖ ≤ K * δ := by
      intro r hr y
      have heq_sub : (fun q => Zt₁ q - Zt₂ q) = hestenesExt m₁ P.lo P.hi η (fun z => Z₁ z - Z₂ z) :=
        funext fun q => (hestenesExt_sub m₁ P.lo P.hi η Z₁ Z₂ q).symm
      rw [heq_sub]
      have h1 := hZtd_bd p.1 δ hδ (fun s hs z hz => by
        rw [iteratedFDerivWithin_restrict_component hP (Or.inl ⟨rfl, rfl⟩) s hz]
        exact hdiff s hs (p.1, z) ⟨hp1_Ioo, (hsub_pos ⟨mem_univ _, hz⟩).2⟩) r (by omega) y
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left Kp Kn) hδ)
    have hZt₁_diff : Differentiable ℝ Zt₁ := hZt₁_cd.differentiable (by intro h; rw [h] at h1m; simp at h1m)
    have hZt₂_diff : Differentiable ℝ Zt₂ := hZt₂_cd.differentiable (by intro h; rw [h] at h1m; simp at h1m)
    have hev : (fun z => graphScalar P Z₁ z - graphScalar P Z₂ z) =ᶠ[𝓝 p] fun z => P.b (g₁ z) - P.b (g₂ z) := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
        (show -P.lo / 2 < p.2 by linarith [hP.lo_pos])] with q hq
      have h1 := graphScalar_eq_b_comp_implicit_pos hP hok₁
        (fun w hw => hestenesExt_eq_on hη_pos Z₁ hw)
        (fun w hw => hestenesExt_eq_zero hη_pos Z₁ (Or.inl (by linarith)))
        (mono_of_abs_fderiv_le_half hZt₁_diff hfy₁) hg₁_eq hq
      have h2 := graphScalar_eq_b_comp_implicit_pos hP hok₂
        (fun w hw => hestenesExt_eq_on hη_pos Z₂ hw)
        (fun w hw => hestenesExt_eq_zero hη_pos Z₂ (Or.inl (by linarith)))
        (mono_of_abs_fderiv_le_half hZt₂_diff hfy₂) hg₂_eq hq
      simp only [h1, h2]
    have heq_it : iteratedFDeriv ℝ j (fun z => graphScalar P Z₁ z - graphScalar P Z₂ z) p =
        iteratedFDeriv ℝ j (P.b ∘ g₁) p - iteratedFDeriv ℝ j (P.b ∘ g₂) p := by
      rw [← iteratedFDerivWithin_univ,
        Filter.EventuallyEq.iteratedFDerivWithin_eq (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds j,
        iteratedFDerivWithin_univ]
      have hj' : (j : WithTop ℕ∞) ≤ (m₁ : ℕ) := by exact_mod_cast (by omega : j ≤ m₁)
      have hc1 : ContDiffAt ℝ j (P.b ∘ g₁) p :=
        ((hP.b_smooth.of_le (by simp)).comp hg₁_cd).contDiffAt.of_le hj'
      have hc2 : ContDiffAt ℝ j (P.b ∘ g₂) p :=
        ((hP.b_smooth.of_le (by simp)).comp hg₂_cd).contDiffAt.of_le hj'
      exact iteratedFDeriv_sub_apply hc1 hc2
    rw [heq_it, mul_assoc]
    exact hHom Zt₁ Zt₂ g₁ g₂ hZt₁_cd hZt₂_cd hbd₁ hbd₂ hg₁_eq hg₂_eq p (K * δ)
      (mul_nonneg (by linarith) hδ) hdiff_p1 j hj
  · let Zt₁ := hestenesExt m₁ (-P.hi) (-P.lo) η Z₁
    let Zt₂ := hestenesExt m₁ (-P.hi) (-P.lo) η Z₂
    obtain ⟨hZt₁_cd, hZt₁_bd⟩ := hExt_neg Z₁ (hcm₁.1.mono hsub_neg)
    obtain ⟨hZt₂_cd, hZt₂_bd⟩ := hExt_neg Z₂ (hcm₂.1.mono hsub_neg)
    obtain ⟨_, hZtd_bd⟩ := hExt_neg (fun z => Z₁ z - Z₂ z) ((hcm₁.1.sub hcm₂.1).mono hsub_neg)
    have hbd₁ : ∀ r ≤ m₁, ∀ q, ‖iteratedFDeriv ℝ r Zt₁ q‖ ≤ 1 / 4 := fun r hr q => by
      have h1 := hZt₁_bd q.1 ε₀ hε₀_pos.le (fun s hs y hy => by
        rw [iteratedFDerivWithin_restrict_component hP (Or.inr ⟨rfl, rfl⟩) s hy]
        exact hcm₁.2 s hs (q.1, y) (hsub_neg ⟨mem_univ _, hy⟩)) r hr q.2
      exact h1.trans (by dsimp only [ε₀]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [le_max_right Kp Kn])
    have hbd₂ : ∀ r ≤ m₁, ∀ q, ‖iteratedFDeriv ℝ r Zt₂ q‖ ≤ 1 / 4 := fun r hr q => by
      have h1 := hZt₂_bd q.1 ε₀ hε₀_pos.le (fun s hs y hy => by
        rw [iteratedFDerivWithin_restrict_component hP (Or.inr ⟨rfl, rfl⟩) s hy]
        exact hcm₂.2 s hs (q.1, y) (hsub_neg ⟨mem_univ _, hy⟩)) r hr q.2
      exact h1.trans (by dsimp only [ε₀]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [le_max_right Kp Kn])
    have hfy₁ : ∀ x y, |fderiv ℝ Zt₁ (x, y) (0, 1)| ≤ 1 / 2 := fun x y => by
      rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ Zt₁ (x, y) (0, 1)‖ ≤ ‖fderiv ℝ Zt₁ (x, y)‖ * ‖((0 : ℝ), (1 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 1 Zt₁ (x, y)‖ := by rw [norm_iteratedFDeriv_one]; simp [Prod.norm_def]
        _ ≤ 1 / 4 := hbd₁ 1 (Nat.succ_pos m) (x, y)
        _ ≤ 1 / 2 := by norm_num
    have hfy₂ : ∀ x y, |fderiv ℝ Zt₂ (x, y) (0, 1)| ≤ 1 / 2 := fun x y => by
      rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ Zt₂ (x, y) (0, 1)‖ ≤ ‖fderiv ℝ Zt₂ (x, y)‖ * ‖((0 : ℝ), (1 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 1 Zt₂ (x, y)‖ := by rw [norm_iteratedFDeriv_one]; simp [Prod.norm_def]
        _ ≤ 1 / 4 := hbd₂ 1 (Nat.succ_pos m) (x, y)
        _ ≤ 1 / 2 := by norm_num
    obtain ⟨g₁, hg₁_eq, _, hg₁_cd, _⟩ := globalImplicit_exists_contDiff (Nat.succ_pos m) hZt₁_cd hfy₁
    obtain ⟨g₂, hg₂_eq, _, hg₂_cd, _⟩ := globalImplicit_exists_contDiff (Nat.succ_pos m) hZt₂_cd hfy₂
    have hdiff_p1 : ∀ r ≤ m, ∀ y : ℝ, ‖iteratedFDeriv ℝ r (fun q => Zt₁ q - Zt₂ q) (p.1, y)‖ ≤ K * δ := by
      intro r hr y
      have heq_sub : (fun q => Zt₁ q - Zt₂ q) = hestenesExt m₁ (-P.hi) (-P.lo) η (fun z => Z₁ z - Z₂ z) :=
        funext fun q => (hestenesExt_sub m₁ (-P.hi) (-P.lo) η Z₁ Z₂ q).symm
      rw [heq_sub]
      have h1 := hZtd_bd p.1 δ hδ (fun s hs z hz => by
        rw [iteratedFDerivWithin_restrict_component hP (Or.inr ⟨rfl, rfl⟩) s hz]
        exact hdiff s hs (p.1, z) ⟨hp1_Ioo, (hsub_neg ⟨mem_univ _, hz⟩).2⟩) r (by omega) y
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right Kp Kn) hδ)
    have hZt₁_diff : Differentiable ℝ Zt₁ := hZt₁_cd.differentiable (by intro h; rw [h] at h1m; simp at h1m)
    have hZt₂_diff : Differentiable ℝ Zt₂ := hZt₂_cd.differentiable (by intro h; rw [h] at h1m; simp at h1m)
    have hev : (fun z => graphScalar P Z₁ z - graphScalar P Z₂ z) =ᶠ[𝓝 p] fun z => P.b (g₁ z) - P.b (g₂ z) := by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds
        (show p.2 < P.lo / 2 by linarith [hP.lo_pos])] with q hq
      have h1 := graphScalar_eq_b_comp_implicit_neg hP hok₁
        (fun w hw => hestenesExt_eq_on hη_pos Z₁ hw)
        (fun w hw => hestenesExt_eq_zero hη_pos Z₁ (Or.inr (by linarith)))
        (mono_of_abs_fderiv_le_half hZt₁_diff hfy₁) hg₁_eq hq
      have h2 := graphScalar_eq_b_comp_implicit_neg hP hok₂
        (fun w hw => hestenesExt_eq_on hη_pos Z₂ hw)
        (fun w hw => hestenesExt_eq_zero hη_pos Z₂ (Or.inr (by linarith)))
        (mono_of_abs_fderiv_le_half hZt₂_diff hfy₂) hg₂_eq hq
      simp only [h1, h2]
    have heq_it : iteratedFDeriv ℝ j (fun z => graphScalar P Z₁ z - graphScalar P Z₂ z) p =
        iteratedFDeriv ℝ j (P.b ∘ g₁) p - iteratedFDeriv ℝ j (P.b ∘ g₂) p := by
      rw [← iteratedFDerivWithin_univ,
        Filter.EventuallyEq.iteratedFDerivWithin_eq (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds j,
        iteratedFDerivWithin_univ]
      have hj' : (j : WithTop ℕ∞) ≤ (m₁ : ℕ) := by exact_mod_cast (by omega : j ≤ m₁)
      have hc1 : ContDiffAt ℝ j (P.b ∘ g₁) p :=
        ((hP.b_smooth.of_le (by simp)).comp hg₁_cd).contDiffAt.of_le hj'
      have hc2 : ContDiffAt ℝ j (P.b ∘ g₂) p :=
        ((hP.b_smooth.of_le (by simp)).comp hg₂_cd).contDiffAt.of_le hj'
      exact iteratedFDeriv_sub_apply hc1 hc2
    rw [heq_it, mul_assoc]
    exact hHom Zt₁ Zt₂ g₁ g₂ hZt₁_cd hZt₂_cd hbd₁ hbd₂ hg₁_eq hg₂_eq p (K * δ)
      (mul_nonneg (by linarith) hδ) hdiff_p1 j hj

/-! ### Part 5: Scale inequalities for `SQG.tiny_match` and `SQG.terminal_data` -/

private lemma scale_Rb_ge_10 {D Q1000 : ℝ} (hD : 10 ≤ D) (hQ : 1 ≤ Q1000) : 10 ≤ D * Q1000 := by
  calc (10 : ℝ) = 10 * 1 := (mul_one _).symm
    _ ≤ D * Q1000 := mul_le_mul hD hQ zero_le_one (by linarith)

private lemma scale_calM'_ge_alphaL {Q calM M' αL : ℝ} (hQ : 1 ≤ Q) (hαL : 0 ≤ αL) (hM' : M' = Q * calM)
    (h1 : αL ≤ calM) : αL ≤ M' := by
  rw [hM']
  have hM0 : 0 ≤ calM := hαL.trans h1
  calc αL ≤ calM := h1
    _ = 1 * calM := (one_mul _).symm
    _ ≤ Q * calM := mul_le_mul_of_nonneg_right hQ hM0

/-- All scale inequalities needed to close `SQG.tiny_match` (`(e:tinymatch)`). -/
lemma tiny_match_scales (m : ℕ) (A α₀ cr lamlo ε₀ Cm lo_P : ℝ)
    (hα₀ : 0 < α₀) (hcr : 0 < cr) (hlamlo : 0 < lamlo) (hε₀ : 0 < ε₀) (hCm : 0 ≤ Cm) (hlo : 0 < lo_P) :
    ∃ L₀ : ℝ, ∀ (L1 : ℝ) (j : ℕ) (lamf s0 : ℝ),
      1 ≤ L1 → 2 ≤ j → L₀ ≤ Params.L L1 j → lamlo ≤ lamf →
      cr * (level L1 j).Q * (level L1 j).l ^ 11 ≤ -s0 →
      let lv := level L1 j
      10 ≤ lv.Rb ∧
      lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) ≤ min (ε₀ / 2) (min (lo_P / 4) (1 / 2)) ∧
      lv.Q ^ ((3000 * (m + 1) : ℕ) : ℝ) *
        (lv.Q ^ A * (exp (-(log lv.Q ^ 2)) / lv.L ^ 22) + |A| / lv.D ^ (1 / 10 : ℝ)) ≤ min (ε₀ / 2) 1 ∧
      lv.Q ^ ((3000 * (m + 1) : ℕ) : ℝ) * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) ≤ ε₀ / 2 ∧
      α₀ * lv.L ≤ lv.h lamf * (-lv.S lamf - s0) ∧
      (∀ M' : ℝ, M' = lv.Q * lv.calM → Cm * (exp (-(α₀ * lv.L)) + exp (-M')) ≤ exp (-α₀ * lv.L / 2)) := by
  let δ_min : ℝ := min (min (ε₀ / 2) 1) (min (lo_P / 4) (1 / 2))
  have hδ_pos : 0 < δ_min := by positivity
  let K_exp : ℝ := (3000 * (m + 1) : ℕ) + |A| + 10
  obtain ⟨x_D, hxD1, hxD⟩ := Params.log_pow_le_sqrt (K_exp * (25 / 16))
    (-log (2 * (|A| + 2) / δ_min)) (0.001 * (1 / 10)) (by positivity) 2
  obtain ⟨x_log4, hx_log4⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (4 : ℝ) (s := 2) (by norm_num)).bound (c := 1) zero_lt_one)
  let B0 : ℝ := max (max (max 100 (K_exp + |log (δ_min / 2)| + 20))
      (max (|log (2 * Cm + 1)| / (α₀ / 2) + 20) (2 * (α₀ + 1) / (cr * lamlo) + |log (α₀ + 1)| + 20)))
    (max (max (x_D ^ (5 / 4 : ℝ)) x_log4) ((10000 : ℝ) ^ (5 / 4 : ℝ)))
  refine ⟨max (exp B0) B0, fun L1 j lamf s0 h1 hj hL hlam hs0 => ?_⟩
  intro lv
  have hL_eB0 : exp B0 ≤ lv.L := (le_max_left _ _).trans hL
  have hL_B0 : B0 ≤ lv.L := (le_max_right _ _).trans hL
  have hLpos : 0 < lv.L := Params.L_pos L1 j h1
  have hL1 : 1 ≤ lv.L := Params.one_le_L L1 j h1
  have hlogL : B0 ≤ log lv.L := by
    have := Real.log_le_log (exp_pos B0) hL_eB0; rwa [log_exp] at this
  have hB0_100 : 100 ≤ B0 := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hlogL_100 : 100 ≤ log lv.L := hB0_100.trans hlogL
  have hQ1 : 1 ≤ lv.Q := Params.one_le_Q L1 j
  have hQpos : 0 < lv.Q := Params.Q_pos L1 j
  have hD1 : 1 ≤ lv.D := one_le_exp (by positivity)
  have hlpos : 0 < lv.l := Params.L_pos L1 (j - 1) h1
  have hL_l : lv.L = lv.l ^ (5 / 4 : ℝ) := Params.L_pred L1 j h1 hj
  have hl_ge_xD : x_D ≤ lv.l := by
    have h := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL_B0
    rw [hL_l] at h
    exact (Real.rpow_le_rpow_iff (by linarith [hxD1]) hlpos.le (by norm_num : (0 : ℝ) < 5 / 4)).mp h
  have hl_ge_10000 : 10000 ≤ lv.l := by
    have h := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_B0
    rw [hL_l] at h
    exact (Real.rpow_le_rpow_iff (by norm_num) hlpos.le (by norm_num : (0 : ℝ) < 5 / 4)).mp h
  -- Core dominance: `(2 * (|A| + 2) / δ_min) * lv.Q ^ K_exp ≤ lv.D ^ (1 / 10 : ℝ)`!
  have hQD : (2 * (|A| + 2) / δ_min) * lv.Q ^ K_exp ≤ lv.D ^ (1 / 10 : ℝ) := by
    have hkey := hxD lv.l hl_ge_xD
    have hpos_c : 0 < 2 * (|A| + 2) / δ_min := by positivity
    have hceq : 2 * (|A| + 2) / δ_min = exp (log (2 * (|A| + 2) / δ_min)) := (Real.exp_log hpos_c).symm
    show (2 * (|A| + 2) / δ_min) * exp (log lv.L ^ 2) ^ K_exp ≤ exp (0.001 * √lv.l) ^ (1 / 10 : ℝ)
    rw [hceq, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add,
      show lv.L = Params.L L1 j from rfl, Params.log_L_pred L1 j h1 hj,
      show Params.L L1 (j - 1) = lv.l from rfl]
    apply Real.exp_le_exp.mpr
    have hmul : (5 / 4 * log lv.l) ^ 2 * K_exp = (K_exp * (25 / 16)) * log lv.l ^ 2 := by ring
    have hrhs : 0.001 * √lv.l * (1 / 10) = 0.001 * (1 / 10) * √lv.l := by ring
    linarith only [hkey, hmul, hrhs]
  have hQ_ge_10 : 10 ≤ lv.Q := by
    have h1 : (10 : ℝ) ≤ log lv.L ^ 2 := by nlinarith only [hlogL_100]
    exact h1.trans (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
  -- 1. `10 ≤ lv.Rb`
  have hRb10 : 10 ≤ lv.Rb := by
    show 10 ≤ lv.D * lv.Q ^ 1000
    have hQ1000 : 10 ≤ lv.Q ^ 1000 :=
      hQ_ge_10.trans (by simpa only [pow_one] using pow_le_pow_right₀ hQ1 (by norm_num : 1 ≤ 1000))
    calc (10 : ℝ) = 1 * 10 := (one_mul _).symm
      _ ≤ lv.D * lv.Q ^ 1000 := mul_le_mul hD1 hQ1000 (by norm_num) (by linarith)
  -- 2. `lv.Q ^ A / lv.D ^ (9/10) ≤ δ_min`
  have hD10_pos : 0 < lv.D ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos (exp_pos _) _
  have hD910_pos : 0 < lv.D ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos (exp_pos _) _
  have hD_mono : lv.D ^ (1 / 10 : ℝ) ≤ lv.D ^ (9 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
  have hZe_small : lv.Q ^ ((3000 * (m + 1) : ℕ) : ℝ) * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) ≤ δ_min / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hD910_pos]
    have hq_exp : lv.Q ^ ((3000 * (m + 1) : ℕ) : ℝ) * lv.Q ^ A ≤ lv.Q ^ K_exp := by
      rw [← Real.rpow_add hQpos]
      exact Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [K_exp]; linarith only [le_abs_self A])
    have h1 : (2 / δ_min) * lv.Q ^ K_exp ≤ lv.D ^ (1 / 10 : ℝ) := by
      have hc : 2 / δ_min ≤ 2 * (|A| + 2) / δ_min :=
        div_le_div_of_nonneg_right (by linarith [abs_nonneg A]) hδ_pos.le
      exact (mul_le_mul_of_nonneg_right hc (Real.rpow_pos_of_pos hQpos _).le).trans hQD
    have h2 : lv.Q ^ K_exp ≤ (δ_min / 2) * lv.D ^ (1 / 10 : ℝ) := by
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ δ_min / 2 by positivity)
      have hcancel : (δ_min / 2) * (2 / δ_min * lv.Q ^ K_exp) = lv.Q ^ K_exp := by
        field_simp [hδ_pos.ne']
      rwa [hcancel] at h3
    calc lv.Q ^ ((3000 * (m + 1) : ℕ) : ℝ) * lv.Q ^ A
        ≤ lv.Q ^ K_exp := hq_exp
      _ ≤ (δ_min / 2) * lv.D ^ (1 / 10 : ℝ) := h2
      _ ≤ (δ_min / 2) * lv.D ^ (9 / 10 : ℝ) := mul_le_mul_of_nonneg_left hD_mono (by positivity)
  have h2 : lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) ≤ min (ε₀ / 2) (min (lo_P / 4) (1 / 2)) := by
    have hQ3 : (1 : ℝ) ≤ lv.Q ^ ((3000 * (m + 1) : ℕ) : ℝ) := Real.one_le_rpow hQ1 (Nat.cast_nonneg _)
    have hle1 : lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) ≤ δ_min / 2 := by
      calc lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) = 1 * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) := (one_mul _).symm
        _ ≤ lv.Q ^ ((3000 * (m + 1) : ℕ) : ℝ) * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_right hQ3 (by positivity)
        _ ≤ δ_min / 2 := hZe_small
    have hδ_le : δ_min / 2 ≤ min (ε₀ / 2) (min (lo_P / 4) (1 / 2)) := by
      have : δ_min ≤ min (ε₀ / 2) (min (lo_P / 4) (1 / 2)) :=
        le_min ((min_le_left _ _).trans (min_le_left _ _)) (min_le_right _ _)
      linarith
    exact hle1.trans hδ_le
  -- 3. `Q^{3000(m+1)} * (Q^A * exp(-(log Q)^2)/L^22 + |A|/D^{1/10}) ≤ min (ε₀/2) 1`
  have h3 : lv.Q ^ ((3000 * (m + 1) : ℕ) : ℝ) *
      (lv.Q ^ A * (exp (-(log lv.Q ^ 2)) / lv.L ^ 22) + |A| / lv.D ^ (1 / 10 : ℝ)) ≤ min (ε₀ / 2) 1 := by
    have hterm1 : lv.Q ^ ((3000 * (m + 1) : ℕ) : ℝ) * (lv.Q ^ A * (exp (-(log lv.Q ^ 2)) / lv.L ^ 22)) ≤ δ_min / 2 := by
      have hQA : lv.Q ^ ((3000 * (m + 1) : ℕ) : ℝ) * lv.Q ^ A ≤ lv.Q ^ K_exp := by
        rw [← Real.rpow_add hQpos]
        exact Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [K_exp]; linarith only [le_abs_self A])
      have hlogQ_eq : log lv.Q = log lv.L ^ 2 := log_exp _
      have hK_logL : K_exp + |log (δ_min / 2)| + 20 ≤ log lv.L :=
        (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hlogL
      have hQ_exp : lv.Q ^ K_exp ≤ (δ_min / 2) * exp (log lv.Q ^ 2) := by
        have hδ2 : δ_min / 2 = exp (log (δ_min / 2)) := (Real.exp_log (by positivity)).symm
        show exp (log lv.L ^ 2) ^ K_exp ≤ (δ_min / 2) * exp (log lv.Q ^ 2)
        rw [hδ2, ← Real.exp_mul, ← Real.exp_add, hlogQ_eq]
        apply Real.exp_le_exp.mpr
        have h1 : -|log (δ_min / 2)| ≤ log (δ_min / 2) := neg_abs_le _
        have h2 : K_exp * log lv.L ^ 2 + |log (δ_min / 2)| ≤ log lv.L ^ 4 := by
          have hK_nn : 0 ≤ K_exp := by dsimp only [K_exp]; positivity
          have habs_nn : 0 ≤ |log (δ_min / 2)| := abs_nonneg _
          have hL2_ge : K_exp + |log (δ_min / 2)| + 20 ≤ log lv.L ^ 2 := by nlinarith only [hK_logL, hlogL_100]
          have hL2_100 : 100 ≤ log lv.L ^ 2 := by nlinarith only [hlogL_100]
          have hpow4 : log lv.L ^ 4 = log lv.L ^ 2 * log lv.L ^ 2 := by ring
          rw [hpow4]
          nlinarith only [hL2_ge, hL2_100, hK_nn, habs_nn]
        have hcomm : log lv.L ^ 2 * K_exp = K_exp * log lv.L ^ 2 := mul_comm _ _
        linarith only [h1, h2, hcomm]
      have hdiv : exp (-(log lv.Q ^ 2)) / lv.L ^ 22 ≤ exp (-(log lv.Q ^ 2)) :=
        div_le_self (exp_pos _).le (one_le_pow₀ hL1)
      calc lv.Q ^ ((3000 * (m + 1) : ℕ) : ℝ) * (lv.Q ^ A * (exp (-(log lv.Q ^ 2)) / lv.L ^ 22))
          = (lv.Q ^ ((3000 * (m + 1) : ℕ) : ℝ) * lv.Q ^ A) * (exp (-(log lv.Q ^ 2)) / lv.L ^ 22) := by ring
        _ ≤ ((δ_min / 2) * exp (log lv.Q ^ 2)) * exp (-(log lv.Q ^ 2)) :=
          mul_le_mul (hQA.trans hQ_exp) hdiv (by positivity) (by positivity)
        _ = δ_min / 2 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hterm2 : lv.Q ^ ((3000 * (m + 1) : ℕ) : ℝ) * (|A| / lv.D ^ (1 / 10 : ℝ)) ≤ δ_min / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hD10_pos]
      have hq_le : lv.Q ^ ((3000 * (m + 1) : ℕ) : ℝ) ≤ lv.Q ^ K_exp :=
        Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [K_exp]; linarith only [abs_nonneg A])
      have h2 : (|A| + 2) * lv.Q ^ K_exp ≤ (δ_min / 2) * lv.D ^ (1 / 10 : ℝ) := by
        have h3 := mul_le_mul_of_nonneg_left hQD (show 0 ≤ δ_min / 2 by positivity)
        have hcancel : (δ_min / 2) * (2 * (|A| + 2) / δ_min * lv.Q ^ K_exp) = (|A| + 2) * lv.Q ^ K_exp := by
          field_simp [hδ_pos.ne']
        rwa [hcancel] at h3
      calc lv.Q ^ ((3000 * (m + 1) : ℕ) : ℝ) * |A|
          ≤ lv.Q ^ K_exp * (|A| + 2) := mul_le_mul hq_le (by linarith) (abs_nonneg _) (Real.rpow_pos_of_pos hQpos _).le
        _ = (|A| + 2) * lv.Q ^ K_exp := mul_comm _ _
        _ ≤ (δ_min / 2) * lv.D ^ (1 / 10 : ℝ) := h2
    have hdist : lv.Q ^ ((3000 * (m + 1) : ℕ) : ℝ) *
        (lv.Q ^ A * (exp (-(log lv.Q ^ 2)) / lv.L ^ 22) + |A| / lv.D ^ (1 / 10 : ℝ)) =
      lv.Q ^ ((3000 * (m + 1) : ℕ) : ℝ) * (lv.Q ^ A * (exp (-(log lv.Q ^ 2)) / lv.L ^ 22)) +
      lv.Q ^ ((3000 * (m + 1) : ℕ) : ℝ) * (|A| / lv.D ^ (1 / 10 : ℝ)) := by ring
    have hδ_le : δ_min ≤ min (ε₀ / 2) 1 := min_le_left _ _
    linarith only [hdist, hterm1, hterm2, hδ_le]
  -- 4. `Q^{3000(m+1)} * (Q^A / D^{9/10}) ≤ ε₀ / 2`
  have h4 : lv.Q ^ ((3000 * (m + 1) : ℕ) : ℝ) * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) ≤ ε₀ / 2 := by
    have : δ_min / 2 ≤ ε₀ / 2 := by
      have h1 : δ_min ≤ ε₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    exact hZe_small.trans this
  -- 5. `α₀ * lv.L ≤ lv.h lamf * (-lv.S lamf - s0)`
  have h5 : α₀ * lv.L ≤ lv.h lamf * (-lv.S lamf - s0) := by
    have hlamf_pos : 0 < lamf := lt_of_lt_of_le hlamlo hlam
    have hh_pos : 0 < lv.h lamf := div_pos hlamf_pos (pow_pos hLpos 12)
    have hlog4_L2 : log lv.L ^ 4 ≤ lv.L ^ 2 := by
      have hL_xlog4 : x_log4 ≤ lv.L :=
        (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL_B0
      have hx := hx_log4 lv.L hL_xlog4
      have hnn1 : 0 ≤ log lv.L ^ 4 := by positivity
      have hnn2 : 0 ≤ lv.L ^ 2 := sq_nonneg _
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Real.rpow_two, abs_of_nonneg hnn1, abs_of_nonneg hnn2, one_mul] at hx
      exact hx
    have hL14_Q : 2 * ((α₀ + 1) / (cr * lamlo) + 1) * lv.L ^ 14 ≤ lv.Q := by
      have hc_le : 2 * (α₀ + 1) / (cr * lamlo) + |log (α₀ + 1)| + 20 ≤ log lv.L :=
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hlogL
      have hpos_c : 0 < 2 * ((α₀ + 1) / (cr * lamlo) + 1) := by positivity
      have hceq : 2 * ((α₀ + 1) / (cr * lamlo) + 1) = exp (log (2 * ((α₀ + 1) / (cr * lamlo) + 1))) :=
        (Real.exp_log hpos_c).symm
      have hL14_eq : lv.L ^ 14 = exp ((14 : ℕ) * log lv.L) := by
        rw [Real.exp_natCast_mul, Real.exp_log hLpos]
      show 2 * ((α₀ + 1) / (cr * lamlo) + 1) * lv.L ^ 14 ≤ exp (log lv.L ^ 2)
      rw [hceq, hL14_eq, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hlog_c : log (2 * ((α₀ + 1) / (cr * lamlo) + 1)) ≤ 2 * ((α₀ + 1) / (cr * lamlo) + 1) :=
        (Real.log_le_sub_one_of_pos hpos_c).trans (by linarith)
      have h2c : 2 * ((α₀ + 1) / (cr * lamlo) + 1) ≤ log lv.L := by
        have : 2 * ((α₀ + 1) / (cr * lamlo) + 1) = 2 * (α₀ + 1) / (cr * lamlo) + 2 := by ring
        linarith only [hc_le, this, abs_nonneg (log (α₀ + 1))]
      push_cast
      nlinarith only [hlog_c, h2c, hlogL_100]
    have hl11 : (1 : ℝ) ≤ lv.l ^ 11 := one_le_pow₀ (by linarith only [hl_ge_10000])
    have hQ_s0 : cr * lv.Q ≤ -s0 := by
      calc cr * lv.Q = cr * lv.Q * 1 := (mul_one _).symm
        _ ≤ cr * lv.Q * lv.l ^ 11 := mul_le_mul_of_nonneg_left hl11 (by positivity)
        _ ≤ -s0 := hs0
    have hh_S : lv.h lamf * lv.S lamf = log lv.L ^ 4 := by
      unfold Level.S
      rw [mul_div_cancel₀ _ hh_pos.ne', show log lv.Q = log lv.L ^ 2 from log_exp _]
      ring
    have hh_s0 : 2 * (α₀ + 1) * lv.L ^ 2 ≤ lv.h lamf * (-s0) := by
      have hh_ge : lamlo / lv.L ^ 12 ≤ lv.h lamf :=
        div_le_div_of_nonneg_right hlam (pow_nonneg hLpos.le 12)
      have h1 : (lamlo / lv.L ^ 12) * (cr * lv.Q) ≤ lv.h lamf * (-s0) :=
        mul_le_mul hh_ge hQ_s0 (by positivity) hh_pos.le
      have h2 : 2 * (α₀ + 1) * lv.L ^ 2 ≤ (lamlo / lv.L ^ 12) * (cr * lv.Q) := by
        have hfac : (lamlo / lv.L ^ 12) * (cr * (2 * ((α₀ + 1) / (cr * lamlo) + 1) * lv.L ^ 14)) =
            2 * (α₀ + 1 + cr * lamlo) * lv.L ^ 2 := by
          field_simp [hcr.ne', hlamlo.ne', hLpos.ne']
        have h3 : 2 * (α₀ + 1) * lv.L ^ 2 ≤ 2 * (α₀ + 1 + cr * lamlo) * lv.L ^ 2 := by
          have hpos : 0 ≤ cr * lamlo := by positivity
          nlinarith only [hpos, sq_nonneg lv.L]
        rw [← hfac] at h3
        exact h3.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL14_Q hcr.le) (by positivity))
      exact h2.trans h1
    have hsplit : lv.h lamf * (-lv.S lamf - s0) = lv.h lamf * (-s0) - lv.h lamf * lv.S lamf := by ring
    have hL_L2 : lv.L ≤ lv.L ^ 2 := by nlinarith only [hL1]
    rw [hsplit, hh_S]
    nlinarith only [hh_s0, hlog4_L2, hL_L2, hα₀, sq_nonneg lv.L]
  -- 6. `Cm * (exp (-(α₀ * L)) + exp (-M')) ≤ exp (-α₀ * L / 2)`
  have h6 : ∀ M' : ℝ, M' = lv.Q * lv.calM → Cm * (exp (-(α₀ * lv.L)) + exp (-M')) ≤ exp (-α₀ * lv.L / 2) := by
    intro M' hM'
    have hαL_M' : α₀ * lv.L ≤ M' := by
      have h1 : α₀ * lv.L ≤ lv.Q := by
        have hc_le : 2 * (α₀ + 1) / (cr * lamlo) + |log (α₀ + 1)| + 20 ≤ log lv.L :=
          (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hlogL
        have hpos_a : 0 < α₀ + 1 := by linarith
        have haeq : α₀ + 1 = exp (log (α₀ + 1)) := (Real.exp_log hpos_a).symm
        have hLeq : lv.L = exp (log lv.L) := (Real.exp_log hLpos).symm
        have hle1 : α₀ * lv.L ≤ (α₀ + 1) * lv.L := mul_le_mul_of_nonneg_right (by linarith) hLpos.le
        refine hle1.trans ?_
        show (α₀ + 1) * lv.L ≤ exp (log lv.L ^ 2)
        conv_lhs => rw [haeq, hLeq, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hlog_le : log (α₀ + 1) ≤ |log (α₀ + 1)| := le_abs_self _
        have hpos_t : 0 ≤ 2 * (α₀ + 1) / (cr * lamlo) := by positivity
        nlinarith only [hc_le, hlog_le, hpos_t, hlogL_100]
      have hQ_calM : lv.Q ≤ lv.calM := by
        show lv.Q ≤ lv.Q ^ 10000
        simpa only [pow_one] using pow_le_pow_right₀ hQ1 (by norm_num : 1 ≤ 10000)
      exact scale_calM'_ge_alphaL hQ1 (mul_nonneg hα₀.le hLpos.le) hM' (h1.trans hQ_calM)
    have hexp_M' : exp (-M') ≤ exp (-(α₀ * lv.L)) := Real.exp_le_exp.mpr (by linarith only [hαL_M'])
    have hCm_exp : (2 * Cm + 1) * exp (-(α₀ * lv.L)) ≤ exp (-α₀ * lv.L / 2) := by
      have hpos : 0 < 2 * Cm + 1 := by linarith
      have hceq : 2 * Cm + 1 = exp (log (2 * Cm + 1)) := (Real.exp_log hpos).symm
      rw [hceq, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hB : |log (2 * Cm + 1)| / (α₀ / 2) + 20 ≤ lv.L :=
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hL_B0
      have h1 : log (2 * Cm + 1) ≤ |log (2 * Cm + 1)| := le_abs_self _
      have h2 : |log (2 * Cm + 1)| ≤ (α₀ / 2) * lv.L := by
        have h3 : |log (2 * Cm + 1)| / (α₀ / 2) ≤ lv.L := by linarith only [hB]
        rwa [div_le_iff₀ (by positivity : 0 < α₀ / 2), mul_comm lv.L (α₀ / 2)] at h3
      linarith only [h1, h2]
    calc Cm * (exp (-(α₀ * lv.L)) + exp (-M'))
        ≤ Cm * (exp (-(α₀ * lv.L)) + exp (-(α₀ * lv.L))) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hexp_M') hCm
      _ = (2 * Cm) * exp (-(α₀ * lv.L)) := by ring
      _ ≤ (2 * Cm + 1) * exp (-(α₀ * lv.L)) :=
          mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
      _ ≤ exp (-α₀ * lv.L / 2) := hCm_exp
  exact ⟨hRb10, h2, h3, h4, h5, h6⟩

/-- Scale inequality for `SQG.terminal_data`: `C * √(lv.Rb * H) ≤ exp (1 * lv.l)` for large `L`! -/
lemma terminal_data_scales (C H : ℝ) (hC : 0 ≤ C) (hH : 0 < H) :
    ∃ L₀ : ℝ, ∀ (L1 : ℝ) (j : ℕ), 1 ≤ L1 → 2 ≤ j → L₀ ≤ Params.L L1 j →
      let lv := level L1 j
      10 ≤ lv.Rb ∧
      C * √(lv.Rb * H) ≤ exp (1 * lv.l) := by
  -- `lv.Rb = exp (0.001 √l) * exp (1000 * (5/4 * log l)^2)`; both exponents are `≪ l`!
  obtain ⟨x_log, _, hxlog⟩ := Params.log_pow_le_sqrt (1000 * (25 / 16))
    0 (1 / 2) (by norm_num) 2
  let B0 : ℝ := max (max 100 x_log) (max 10000 (2 * |log ((C + 1) ^ 2 * H + 1)| + 100))
  refine ⟨max (exp B0) (B0 ^ (5 / 4 : ℝ)), fun L1 j h1 hj hL => ?_⟩
  intro lv
  have hL_eB0 : exp B0 ≤ lv.L := (le_max_left _ _).trans hL
  have hL_B0 : B0 ^ (5 / 4 : ℝ) ≤ lv.L := (le_max_right _ _).trans hL
  have hlogL : B0 ≤ log lv.L := by
    have := Real.log_le_log (exp_pos B0) hL_eB0; rwa [log_exp] at this
  have hB0_100 : 100 ≤ B0 := (le_max_left _ _).trans (le_max_left _ _)
  have hlogL_100 : 100 ≤ log lv.L := hB0_100.trans hlogL
  have hQ1 : 1 ≤ lv.Q := Params.one_le_Q L1 j
  have hD1 : 1 ≤ lv.D := one_le_exp (by positivity)
  have hlpos : 0 < lv.l := Params.L_pos L1 (j - 1) h1
  have hL_l : lv.L = lv.l ^ (5 / 4 : ℝ) := Params.L_pred L1 j h1 hj
  have hl_ge_B0 : B0 ≤ lv.l := by
    rw [hL_l] at hL_B0
    exact (Real.rpow_le_rpow_iff (by linarith only [hB0_100]) hlpos.le (by norm_num : (0 : ℝ) < 5 / 4)).mp hL_B0
  have hl_xlog : x_log ≤ lv.l := ((le_max_right _ _).trans (le_max_left _ _)).trans hl_ge_B0
  have hl_10000 : 10000 ≤ lv.l := ((le_max_left _ _).trans (le_max_right _ _)).trans hl_ge_B0
  have hl_logc : 2 * |log ((C + 1) ^ 2 * H + 1)| + 100 ≤ lv.l :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hl_ge_B0
  have hQ_ge_10 : 10 ≤ lv.Q := by
    have h1 : (10 : ℝ) ≤ log lv.L ^ 2 := by nlinarith only [hlogL_100]
    exact h1.trans (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
  constructor
  · show 10 ≤ lv.D * lv.Q ^ 1000
    have hQ1000 : 10 ≤ lv.Q ^ 1000 :=
      hQ_ge_10.trans (by simpa only [pow_one] using pow_le_pow_right₀ hQ1 (by norm_num : 1 ≤ 1000))
    calc (10 : ℝ) = 1 * 10 := (one_mul _).symm
      _ ≤ lv.D * lv.Q ^ 1000 := mul_le_mul hD1 hQ1000 (by norm_num) (by linarith)
  · -- Show `(C + 1)^2 * (lv.Rb * H) ≤ exp (2 * lv.l)` and take square roots!
    have hsq_le : ((C + 1) ^ 2 * H + 1) * lv.Rb ≤ exp (2 * lv.l) := by
      have hpos_c : 0 < (C + 1) ^ 2 * H + 1 := by positivity
      have hceq : (C + 1) ^ 2 * H + 1 = exp (log ((C + 1) ^ 2 * H + 1)) := (Real.exp_log hpos_c).symm
      have hQ1000_eq : lv.Q ^ 1000 = exp ((1000 : ℕ) * log lv.L ^ 2) := by
        show exp (log lv.L ^ 2) ^ 1000 = _
        rw [← Real.exp_natCast_mul]
      show ((C + 1) ^ 2 * H + 1) * (exp (0.001 * √lv.l) * lv.Q ^ 1000) ≤ exp (2 * lv.l)
      rw [hceq, hQ1000_eq, ← Real.exp_add, ← Real.exp_add,
        show lv.L = Params.L L1 j from rfl, Params.log_L_pred L1 j h1 hj,
        show Params.L L1 (j - 1) = lv.l from rfl]
      apply Real.exp_le_exp.mpr
      have hkey := hxlog lv.l hl_xlog
      have hmul : ((1000 : ℕ) : ℝ) * (5 / 4 * log lv.l) ^ 2 = (1000 * (25 / 16)) * log lv.l ^ 2 := by
        push_cast; ring
      have hsqrt_le : √lv.l ≤ lv.l := by
        have h1 : √lv.l ^ 2 = lv.l := Real.sq_sqrt hlpos.le
        have h2 : 1 ≤ √lv.l := by
          rw [show (1 : ℝ) = √1 by norm_num]
          exact Real.sqrt_le_sqrt (by linarith only [hl_10000])
        nlinarith only [h1, h2]
      have hlogc_le : log ((C + 1) ^ 2 * H + 1) ≤ |log ((C + 1) ^ 2 * H + 1)| := le_abs_self _
      linarith only [hkey, hmul, hsqrt_le, hl_10000, hl_logc, hlogc_le]
    have hRb_nn : 0 ≤ lv.Rb := by
      show 0 ≤ lv.D * lv.Q ^ 1000
      have := exp_pos (0.001 * √lv.l); have := Params.Q_pos L1 j; positivity
    have hsq_C : (C * √(lv.Rb * H)) ^ 2 ≤ (exp (1 * lv.l)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hRb_nn hH.le), ← Real.exp_natCast_mul]
      have hC_le : C ^ 2 * (lv.Rb * H) ≤ ((C + 1) ^ 2 * H + 1) * lv.Rb := by
        have h1 : C ^ 2 ≤ (C + 1) ^ 2 := by nlinarith only [hC]
        have h2 : C ^ 2 * H ≤ (C + 1) ^ 2 * H + 1 := by
          linarith only [mul_le_mul_of_nonneg_right h1 hH.le]
        calc C ^ 2 * (lv.Rb * H) = (C ^ 2 * H) * lv.Rb := by ring
          _ ≤ ((C + 1) ^ 2 * H + 1) * lv.Rb := mul_le_mul_of_nonneg_right h2 hRb_nn
      exact hC_le.trans (by simpa [mul_assoc] using hsq_le)
    have hnn : 0 ≤ C * √(lv.Rb * H) := mul_nonneg hC (Real.sqrt_nonneg _)
    nlinarith only [hsq_C, hnn, exp_pos (1 * lv.l)]

end SQG.FinishAux
