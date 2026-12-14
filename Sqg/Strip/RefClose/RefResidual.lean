/-
`sqg.tex`, Section 13.1 (lines 2384–2404, `(e:refresidual)`):
Unconditional proof of `ref_residual_core` (`‖𝓕(Z) - Z_s‖_{W_*, H^m} ≤ D^{-1/5}` for
`Z = Z_b + Z_p`, `Φ_tot = Φ + Ψ`), depending ONLY on verified `0`-`sorry` modules
(`CmHm`, `CrossVel`, `Graphs.{kernel_smoothV, kernel_cut_vs_full}`, `Wave.Z1_bounds`,
`Passage.Coeffs.freeze`, `Nonlinear.PureAndFirst`).

All results here have **0 `sorry`s** and strictly standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/
import Sqg.Strip.RefClose.CrossVel

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.RefClose

/-! ### 1. Periodicity of `graphVel` and `C^m` smoothness of the flat velocity difference -/

lemma PerX_scale_nat {α : Type*} {f : ℝ × ℝ → α} {M : ℝ} (hf : PerX M f) (K : ℕ) :
    PerX ((K : ℝ) * M) f := by
  induction K with
  | zero => intro q; simp
  | succ K ih =>
    intro q
    have h2 : q.1 + 2 * π * (((K + 1 : ℕ) : ℝ) * M) = (q.1 + 2 * π * ((K : ℝ) * M)) + 2 * π * M := by
      push_cast; ring
    rw [h2]
    exact (hf (q.1 + 2 * π * ((K : ℝ) * M), q.2)).trans (ih q)

lemma PerX_scaleX {α : Type*} {f : ℝ × ℝ → α} {M lam : ℝ} (hlam : 0 < lam) (hf : PerX M f) :
    PerX (M / lam) (fun a => f (lam * a.1, a.2)) := by
  intro q
  have h1 : lam * (q.1 + 2 * π * (M / lam)) = lam * q.1 + 2 * π * M := by
    field_simp [hlam.ne']
  simp only [h1, hf (lam * q.1, q.2)]

lemma PerX_Kd {ϱ : GevreyBump} {d M : ℝ} {f : ℝ × ℝ → ℝ} (hf : PerX M f) :
    PerX M (Kd ϱ d f) := by
  intro q
  unfold Kd
  have hpot : (fun p : ℝ × ℝ => nearPotential ϱ d f (p + (2 * π * M, (0 : ℝ)))) = nearPotential ϱ d f := by
    funext p
    unfold nearPotential
    rw [← integral_add_right_eq_self (μ := volume) (fun w : ℝ × ℝ => Gcut ϱ d (p + (2 * π * M, (0 : ℝ)) - w) * f w) (2 * π * M, (0 : ℝ))]
    congr 1; funext w
    have hpw : p + (2 * π * M, (0 : ℝ)) - (w + (2 * π * M, (0 : ℝ))) = p - w := by abel
    have hfw : f (w + (2 * π * M, (0 : ℝ))) = f w := by
      have : w + (2 * π * M, (0 : ℝ)) = (w.1 + 2 * π * M, w.2) := by ext <;> simp
      rw [this, hf w]
    rw [hpw, hfw]
  have hfd : fderiv ℝ (nearPotential ϱ d f) (q.1 + 2 * π * M, q.2) =
      fderiv ℝ (nearPotential ϱ d f) q := by
    have hq : (q.1 + 2 * π * M, q.2) = q + (2 * π * M, (0 : ℝ)) := by ext <;> simp
    rw [hq, ← fderiv_comp_add_right (2 * π * M, (0 : ℝ))]
    exact congrArg (fun g => fderiv ℝ g q) hpot
  rw [hfd]

lemma PerX_selfVel {ϱ : GevreyBump} {k : Option ℝ} {M : ℝ} {f : ℝ × ℝ → ℝ} (hf : PerX M f) :
    PerX M (selfVel ϱ k f) := by
  cases k with
  | some d => exact PerX_Kd hf
  | none =>
    intro q
    simp only [selfVel, fullVel]
    have heq : (fun d : ℝ => Kd ϱ d f (q.1 + 2 * π * M, q.2)) = fun d => Kd ϱ d f q :=
      funext fun d => PerX_Kd (d := d) hf q
    rw [heq]

lemma PerX_physScalar {P : Profile} {lam M : ℝ} (hlam : 0 < lam) {Z : ℝ × ℝ → ℝ} (hZ : PerX M Z) :
    PerX (M / lam) (physScalar P lam Z) := by
  intro q
  unfold physScalar graphScalar
  have h1 : lam * (q.1 + 2 * π * (M / lam)) = lam * q.1 + 2 * π * M := by
    field_simp [hlam.ne']
  have hZ' : ∀ y : ℝ, Z (lam * (q.1 + 2 * π * (M / lam)), y) = Z (lam * q.1, y) := fun y => by
    rw [h1]; exact hZ (lam * q.1, y)
  have hiff : (∃ y ∈ P.E, y + Z (lam * (q.1 + 2 * π * (M / lam)), y) ≤ q.2) ↔
      (∃ y ∈ P.E, y + Z (lam * q.1, y) ≤ q.2) := by
    simp_rw [hZ']
  have hset : {y | y ∈ P.E ∧ y + Z (lam * (q.1 + 2 * π * (M / lam)), y) ≤ q.2} =
      {y | y ∈ P.E ∧ y + Z (lam * q.1, y) ≤ q.2} := by
    ext y; simp only [mem_ofPred_eq, hZ']
  classical
  exact if_congr hiff (by rw [hset]) rfl

lemma PerX_graphVel {ϱ : GevreyBump} {k : Option ℝ} {P : Profile} {lam N : ℝ} (hlam : 0 < lam)
    {Z : ℝ × ℝ → ℝ} (hZ : PerX N Z) :
    PerX N (graphVel ϱ k P lam Z) := by
  intro q
  unfold graphVel
  have h1 : (q.1 + 2 * π * N) / lam = q.1 / lam + 2 * π * (N / lam) := by ring
  rw [h1, hZ q]
  exact PerX_selfVel (PerX_physScalar hlam hZ) (q.1 / lam, q.2 + Z q)

/-- Uniform `C^{m+1}` bounds on `P.p` for a strip profile. -/
private lemma profile_p_bounds_ref {P : Profile} (hP : P.IsStrip) (m : ℕ) :
    ContDiff ℝ ∞ P.p ∧
    (∀ y : ℝ, |y| ∉ Ioo P.lo P.hi → P.p y = 0) ∧
    ∃ Mp : ℝ, 0 < Mp ∧ ∀ j ≤ m + 1, ∀ y : ℝ, ‖iteratedFDeriv ℝ j P.p y‖ ≤ Mp := by
  have hp_cd : ContDiff ℝ ∞ P.p := by
    have h1 : P.p = fun y => -(deriv P.b y) := funext fun y => by rw [hP.b_deriv, neg_neg]
    rw [h1]; exact (contDiff_infty_iff_deriv.mp hP.b_smooth).2.neg
  have hp_zero : ∀ y : ℝ, |y| ∉ Ioo P.lo P.hi → P.p y = 0 := by
    intro y hy
    have h1 : P.φ |y| = 0 := hP.φ_zero |y| (abs_nonneg y) hy
    have hφ : P.φ y = 0 := by
      rcases le_total 0 y with h | h
      · rwa [abs_of_nonneg h] at h1
      · rw [abs_of_nonpos h, hP.φ_even] at h1; exact h1
    simp [Profile.p, hφ]
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  have hM : ∀ j : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ, ‖iteratedFDeriv ℝ j P.p y‖ ≤ M := by
    intro j
    have hcont : Continuous (fun y => ‖iteratedFDeriv ℝ j P.p y‖) :=
      (hp_cd.continuous_iteratedFDeriv (by simp)).norm
    obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 (by linarith : -(P.hi + 1) ≤ P.hi + 1)) hcont.continuousOn
    refine ⟨max 1 ‖iteratedFDeriv ℝ j P.p y₀‖, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun y => ?_⟩
    by_cases hy : |y| ≤ P.hi + 1
    · exact (hy₀ (abs_le.mp hy)).trans (le_max_right _ _)
    · have hgt : P.hi + 1 < |y| := lt_of_not_ge hy
      have hloc : P.p =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (show P.hi < |y| by linarith)] with z hz
        exact hp_zero z (fun h => not_lt.mpr h.2.le hz)
      rw [(hloc.iteratedFDeriv ℝ j).eq_of_nhds]
      have h0 : iteratedFDeriv ℝ j (fun _ : ℝ => (0 : ℝ)) y = 0 := by
        cases j with
        | zero => ext; simp
        | succ k => exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0 : ℝ)) y
      rw [h0, norm_zero]
      exact le_trans zero_le_one (le_max_left _ _)
  choose M hM_pos hM_bd using hM
  refine ⟨hp_cd, hp_zero, 1 + ∑ j ∈ Finset.range (m + 2), M j, ?_, fun j hj y => ?_⟩
  · have : 0 ≤ ∑ j ∈ Finset.range (m + 2), M j := Finset.sum_nonneg fun j _ => (hM_pos j).le
    linarith
  · calc ‖iteratedFDeriv ℝ j P.p y‖ ≤ M j := hM_bd j y
      _ ≤ ∑ k ∈ Finset.range (m + 2), M k :=
          Finset.single_le_sum (fun k _ => (hM_pos k).le) (Finset.mem_range.2 (by omega))
      _ ≤ 1 + ∑ k ∈ Finset.range (m + 2), M k := by linarith

/-- Smoothness of `w ↦ Kd ϱ d (fun v => P.b v.2) w` on all of `ℝ²`. -/
private lemma Kd_flat_contDiff (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {d : ℝ} (hd : 0 < d) (m : ℕ) :
    ContDiff ℝ (m : ℕ) (fun w => Kd ϱ d (fun v => P.b v.2) w) := by
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  obtain ⟨hp_cd, _, Mp, hMp_pos, hp_bd⟩ := profile_p_bounds_ref hP m
  have hb_cd : ContDiff ℝ ∞ (fun v : ℝ × ℝ => P.b v.2) := hP.b_smooth.comp contDiff_snd
  -- Bound `‖iteratedFDeriv ℝ j (fun v => P.b v.2) v‖` for `j ≤ 2`
  have hbf_bd : ∃ Mb : ℝ, ∀ j ≤ 2, ∀ v : ℝ × ℝ, ‖iteratedFDeriv ℝ j (fun u : ℝ × ℝ => P.b u.2) v‖ ≤ Mb := by
    obtain ⟨_, _, Mp2, _, hp2⟩ := profile_p_bounds_ref hP 1
    obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 (by linarith : -P.hi ≤ P.hi)) hP.b_smooth.continuous.abs.continuousOn
    let M0 : ℝ := max 1 |P.b y₀|
    have hb_abs : ∀ y : ℝ, |P.b y| ≤ M0 := fun y => by
      by_cases hy : |y| ≤ P.hi
      · exact (hy₀ (abs_le.mp hy)).trans (le_max_right _ _)
      · have hgt : P.hi ≤ |y| := le_of_not_ge hy
        have h0 : P.b y = 0 := by
          rcases le_total 0 y with h | h
          · rw [abs_of_nonneg h] at hgt; exact hP.b_top y hgt
          · rw [abs_of_nonpos h] at hgt
            -- `b` is even since `b' = -p` is odd: prove `b(-y) = b(y)`
            have hderiv : ∀ t, HasDerivAt (fun s => P.b (-s) - P.b s) 0 t := fun t => by
              have h1 : HasDerivAt P.b (-P.p (-t)) (-t) := by
                have := (hP.b_smooth.differentiable (by simp) (-t)).hasDerivAt
                rwa [hP.b_deriv] at this
              have h2 : HasDerivAt P.b (-P.p t) t := by
                have := (hP.b_smooth.differentiable (by simp) t).hasDerivAt
                rwa [hP.b_deriv] at this
              have hp_odd : P.p (-t) = -P.p t := by
                simp only [Profile.p, hP.φ_even, Real.sign_neg]; ring
              have h1' : HasDerivAt (fun s => P.b (-s)) (-P.p (-t) * (-1)) t :=
                h1.comp t (hasDerivAt_neg t)
              have hsub : HasDerivAt (fun s => P.b (-s) - P.b s) (-P.p (-t) * (-1) - -P.p t) t :=
                h1'.sub h2
              rwa [hp_odd, show - -P.p t * -1 - -P.p t = 0 by ring] at hsub
            have hconst := is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt)
              (fun t => (hderiv t).deriv) y 0
            have hbeven : P.b (-y) = P.b y := by linarith [show P.b (-0) - P.b 0 = 0 by simp]
            rw [← hbeven]; exact hP.b_top (-y) hgt
        rw [h0, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
    let sndL : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hsnd_le : ‖sndL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
      simp [sndL, Prod.norm_def, Real.norm_eq_abs]
    refine ⟨max M0 Mp2, fun j hj v => ?_⟩
    have hcomp : iteratedFDeriv ℝ j (P.b ∘ ⇑sndL) v =
        (iteratedFDeriv ℝ j P.b v.2).compContinuousLinearMap fun _ => sndL :=
      sndL.iteratedFDeriv_comp_right (hP.b_smooth.of_le (by simp : ((j : ℕ) : WithTop ℕ∞) ≤ ∞)) v
        (by exact_mod_cast le_rfl)
    change ‖iteratedFDeriv ℝ j (P.b ∘ ⇑sndL) v‖ ≤ max M0 Mp2
    rw [hcomp]
    have hle1 : ‖(iteratedFDeriv ℝ j P.b v.2).compContinuousLinearMap fun _ => sndL‖ ≤
        ‖iteratedFDeriv ℝ j P.b v.2‖ := by
      calc _ ≤ ‖iteratedFDeriv ℝ j P.b v.2‖ * ∏ _l : Fin j, ‖sndL‖ :=
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ ≤ ‖iteratedFDeriv ℝ j P.b v.2‖ * ∏ _l : Fin j, (1 : ℝ) := by gcongr
        _ = ‖iteratedFDeriv ℝ j P.b v.2‖ := by simp
    refine hle1.trans ?_
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact (hb_abs v.2).trans (le_max_left _ _)
    | succ k =>
      have hderiv_eq : deriv P.b = -P.p := funext hP.b_deriv
      have hnorm_eq : ‖iteratedFDeriv ℝ (k + 1) P.b v.2‖ = ‖iteratedFDeriv ℝ k P.p v.2‖ := by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
          iteratedDeriv_succ', hderiv_eq, iteratedDeriv_neg, norm_neg]
      rw [hnorm_eq]
      exact (hp2 k (by omega) v.2).trans (le_max_right _ _)
  obtain ⟨Mb, hMb⟩ := hbf_bd
  -- Rewrite `Kd ϱ d (fun v => P.b v.2) w = (∫ z, Gcut ϱ d z * P.p (w.2 - z.2), 0)`
  have hKd_eq : (fun w => Kd ϱ d (fun v => P.b v.2) w) =
      fun w => (∫ z : ℝ × ℝ, Gcut ϱ d z * P.p (w.2 - z.2), (0 : ℝ)) := by
    funext w
    rw [NearPot.Kd_eq_integral_fderiv ϱ hd Mb hb_cd.continuous
      (hb_cd.continuous_fderiv (by simp))
      (fun p => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hMb 0 (Nat.zero_le 2) p)
      (fun p => by simpa [norm_iteratedFDeriv_one] using hMb 1 (by omega) p)
      (fun p => (hb_cd.differentiable (by simp) p).hasFDerivAt) w]
    have hshift : ∀ g : ℝ × ℝ → ℝ, (∫ z : ℝ × ℝ, Gcut ϱ d (w - z) * g z) =
        ∫ z : ℝ × ℝ, Gcut ϱ d z * g (w - z) := fun g => by
      simpa [sub_sub_cancel] using (integral_sub_left_eq_self (fun z : ℝ × ℝ => Gcut ϱ d (w - z) * g z) volume w).symm
    have hfd : ∀ u : ℝ × ℝ, ∀ v : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ => P.b p.2) u v = -P.p u.2 * v.2 := by
      intro u v
      have hbd : HasDerivAt P.b (-P.p u.2) u.2 := by
        have := (hP.b_smooth.differentiable (by simp) u.2).hasDerivAt
        rwa [hP.b_deriv] at this
      have h1 : HasFDerivAt (fun p : ℝ × ℝ => P.b p.2)
          ((ContinuousLinearMap.toSpanSingleton ℝ (-P.p u.2)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) u :=
        hbd.hasFDerivAt.comp u (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      rw [h1.fderiv]; simp; ring
    ext
    · dsimp only; rw [hshift]; simp only [hfd, mul_one, mul_neg, integral_neg, neg_neg, Prod.snd_sub]
    · dsimp only; rw [hshift]; simp only [hfd, mul_zero, integral_zero]
  rw [hKd_eq]
  refine ContDiff.prodMk ?_ contDiff_const
  have hG_int : Integrable (fun z : ℝ × ℝ => |Gcut ϱ d z|) volume :=
    (NearPot.Gcut_integrable ϱ hd).norm
  have hB_int : Integrable (fun z : ℝ × ℝ => |Gcut ϱ d z| * Mp) volume := hG_int.mul_const Mp
  have hB_nn : ∀ z : ℝ × ℝ, 0 ≤ |Gcut ϱ d z| * Mp := fun z => by positivity
  let F : ℝ × ℝ → ℝ × ℝ → ℝ := fun w z => Gcut ϱ d z * P.p (w.2 - z.2)
  have hF_cd : ∀ z, ContDiff ℝ (m : ℕ) (fun w => F w z) := fun z =>
    contDiff_const.mul ((hp_cd.of_le (by simp)).comp (contDiff_snd.sub contDiff_const))
  let sndL : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hsnd_le : ‖sndL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    simp [sndL, Prod.norm_def, Real.norm_eq_abs]
  have hF_iter : ∀ i ≤ m, ∀ w z : ℝ × ℝ,
      iteratedFDeriv ℝ i (fun u => F u z) w =
        Gcut ϱ d z • ((iteratedFDeriv ℝ i P.p (w.2 - z.2)).compContinuousLinearMap fun _ => sndL) := by
    intro i hi w z
    have hfun : (fun u : ℝ × ℝ => F u z) = Gcut ϱ d z • ((fun y => P.p (y + (-z.2))) ∘ ⇑sndL) := by
      funext u; simp [F, sub_eq_add_neg, sndL]
    have hp_sh : ContDiff ℝ (i : ℕ) (fun y : ℝ => P.p (y + (-z.2))) :=
      (hp_cd.of_le (by simp)).comp (contDiff_id.add contDiff_const)
    rw [hfun, iteratedFDeriv_const_smul_apply (hp_sh.comp sndL.contDiff).contDiffAt]
    congr 1
    rw [sndL.iteratedFDeriv_comp_right hp_sh w (by exact_mod_cast le_rfl)]
    change ((iteratedFDeriv ℝ i (fun y => P.p (y + -z.2)) w.2).compContinuousLinearMap fun _ => sndL) = _
    rw [iteratedFDeriv_comp_add_right (𝕜 := ℝ) i (-z.2) w.2, ← sub_eq_add_neg]
  have hF_meas : ∀ i ≤ m, ∀ w : ℝ × ℝ,
      AEStronglyMeasurable (fun z => iteratedFDeriv ℝ i (fun u => F u z) w) volume := by
    intro i hi w
    simp_rw [hF_iter i hi w]
    have hcont : Continuous (fun z : ℝ × ℝ =>
        (iteratedFDeriv ℝ i P.p (w.2 - z.2)).compContinuousLinearMap fun _ => sndL) := by
      have h1 : Continuous (fun z : ℝ × ℝ => iteratedFDeriv ℝ i P.p (w.2 - z.2)) :=
        (hp_cd.continuous_iteratedFDeriv (by simp)).comp (continuous_const.sub continuous_snd)
      exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin i => sndL)).continuous.comp h1
    exact (NearPot.Gcut_integrable ϱ hd).aestronglyMeasurable.smul hcont.aestronglyMeasurable
  have hF_bd : ∀ i ≤ m, ∀ᵐ z ∂volume, ∀ w : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i (fun u => F u z) w‖ ≤ |Gcut ϱ d z| * Mp := by
    intro i hi
    refine Eventually.of_forall fun z w => ?_
    rw [hF_iter i hi w z, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc ‖(iteratedFDeriv ℝ i P.p (w.2 - z.2)).compContinuousLinearMap fun _ => sndL‖
        ≤ ‖iteratedFDeriv ℝ i P.p (w.2 - z.2)‖ * ∏ _l : Fin i, ‖sndL‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ Mp * 1 := mul_le_mul (hp_bd i (by omega) _)
          (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_le_one₀ (norm_nonneg _) hsnd_le)
          (by positivity) hMp_pos.le
      _ = Mp := mul_one _
  exact (SmoothVel.contDiff_integral_of_dominated hB_int hB_nn m F hF_cd hF_meas hF_bd).1

/-- Smoothness of `w ↦ (stripU P w.2, 0)` on the open strip `univ ×ˢ Ioo (-(P.hi + 2)) (P.hi + 2)`. -/
private lemma stripU_contDiffOn {P : Profile} (hP : P.IsStrip) (m : ℕ) :
    ContDiffOn ℝ (m : ℕ) (fun w : ℝ × ℝ => (stripU P w.2, (0 : ℝ)))
      ((univ : Set ℝ) ×ˢ Ioo (-(P.hi + 2)) (P.hi + 2)) := by
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  obtain ⟨hp_cd, hp_zero, Mp, hMp_pos, hp_bd⟩ := profile_p_bounds_ref hP m
  let R : ℝ := 2 * P.hi + 2
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  -- `u ↦ |log |u||` is integrable on `Icc (-R) R` via `NearPot.integrableOn_abs_log_sub`
  have hlog_int : IntegrableOn (fun u : ℝ => |log (|u|)|) (Icc (-R) R) volume := by
    have h0 := NearPot.integrableOn_abs_log_sub 0 (-R) R (by linarith)
    refine h0.congr_fun (fun u _ => by simp) measurableSet_Icc
  -- Lift to 2D measure `μ2 = volume.restrict (Icc (-R) R ×ˢ Icc (0 : ℝ) 1)` so `SmoothVel.contDiff_integral_of_dominated` applies directly!
  let S2 : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (0 : ℝ) 1
  let μ2 : Measure (ℝ × ℝ) := volume.restrict S2
  have hμ2_eq : μ2 = (volume.restrict (Icc (-R) R)).prod (volume.restrict (Icc (0 : ℝ) 1)) := by
    dsimp only [μ2, S2]; rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hB_int : Integrable (fun z : ℝ × ℝ => |log (|z.1|)| * Mp) μ2 := by
    rw [hμ2_eq]
    have h1 : Integrable (fun u : ℝ => |log (|u|)| * Mp) (volume.restrict (Icc (-R) R)) :=
      hlog_int.mul_const Mp
    have h2 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Icc (0 : ℝ) 1)) :=
      integrableOn_const (by simp)
    simpa only [mul_one] using h1.mul_prod h2
  have hB_nn : ∀ z : ℝ × ℝ, 0 ≤ |log (|z.1|)| * Mp := fun z => by positivity
  let F : ℝ × ℝ → ℝ × ℝ → ℝ := fun w z => log |z.1| * P.p (w.2 - z.1)
  have hF_cd : ∀ z, ContDiff ℝ (m : ℕ) (fun w => F w z) := fun z =>
    contDiff_const.mul ((hp_cd.of_le (by simp)).comp (contDiff_snd.sub contDiff_const))
  let sndL : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hsnd_le : ‖sndL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    simp [sndL, Prod.norm_def, Real.norm_eq_abs]
  have hF_iter : ∀ i ≤ m, ∀ w z : ℝ × ℝ,
      iteratedFDeriv ℝ i (fun u => F u z) w =
        log |z.1| • ((iteratedFDeriv ℝ i P.p (w.2 - z.1)).compContinuousLinearMap fun _ => sndL) := by
    intro i _ w z
    have hfun : (fun u : ℝ × ℝ => F u z) = log |z.1| • ((fun y => P.p (y + (-z.1))) ∘ ⇑sndL) := by
      funext u; simp [F, sub_eq_add_neg, sndL]
    have hp_sh : ContDiff ℝ (i : ℕ) (fun y : ℝ => P.p (y + (-z.1))) :=
      (hp_cd.of_le (by simp)).comp (contDiff_id.add contDiff_const)
    rw [hfun, iteratedFDeriv_const_smul_apply (hp_sh.comp sndL.contDiff).contDiffAt]
    congr 1
    rw [sndL.iteratedFDeriv_comp_right hp_sh w (by exact_mod_cast le_rfl)]
    change ((iteratedFDeriv ℝ i (fun y => P.p (y + (-z.1))) w.2).compContinuousLinearMap fun _ => sndL) = _
    rw [iteratedFDeriv_comp_add_right (𝕜 := ℝ) i (-z.1) w.2, ← sub_eq_add_neg]
  have hF_meas : ∀ i ≤ m, ∀ w : ℝ × ℝ, AEStronglyMeasurable (fun z => iteratedFDeriv ℝ i (fun u => F u z) w) μ2 := by
    intro i hi w
    simp_rw [hF_iter i hi w]
    have hlog_m : Measurable (fun z : ℝ × ℝ => log |z.1|) :=
      Real.measurable_log.comp (continuous_abs.comp continuous_fst).measurable
    have hp_c : Continuous (fun z : ℝ × ℝ =>
        (iteratedFDeriv ℝ i P.p (w.2 - z.1)).compContinuousLinearMap fun _ => sndL) := by
      have h1 : Continuous (fun z : ℝ × ℝ => iteratedFDeriv ℝ i P.p (w.2 - z.1)) :=
        (hp_cd.continuous_iteratedFDeriv (by simp)).comp (continuous_const.sub continuous_fst)
      exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin i => sndL)).continuous.comp h1
    exact hlog_m.aestronglyMeasurable.smul hp_c.aestronglyMeasurable
  have hF_bd : ∀ i ≤ m, ∀ᵐ z ∂μ2, ∀ w : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun u => F u z) w‖ ≤ |log (|z.1|)| * Mp := by
    intro i hi
    refine Eventually.of_forall fun z w => ?_
    rw [hF_iter i hi w z, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc ‖(iteratedFDeriv ℝ i P.p (w.2 - z.1)).compContinuousLinearMap fun _ => sndL‖
        ≤ ‖iteratedFDeriv ℝ i P.p (w.2 - z.1)‖ * ∏ _l : Fin i, ‖sndL‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ Mp * 1 := mul_le_mul (hp_bd i (by omega) _)
          (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_le_one₀ (norm_nonneg _) hsnd_le)
          (by positivity) hMp_pos.le
      _ = Mp := mul_one _
  have h2d : ContDiff ℝ (m : ℕ) (fun w : ℝ × ℝ => (-(1 / π) * ∫ z, F w z ∂μ2, (0 : ℝ))) :=
    (contDiff_const.mul (SmoothVel.contDiff_integral_of_dominated hB_int hB_nn m F hF_cd hF_meas hF_bd).1).prodMk
      contDiff_const
  have hEq : ∀ w : ℝ × ℝ, w.2 ∈ Ioo (-(P.hi + 2)) (P.hi + 2) →
      stripU P w.2 = -(1 / π) * ∫ z, F w z ∂μ2 := by
    intro w hw
    have hint_prod : ∫ z, F w z ∂μ2 = ∫ u in Icc (-R) R, log |u| * P.p (w.2 - u) := by
      rw [hμ2_eq]
      have h1 : (fun z : ℝ × ℝ => F w z) = fun z => (log |z.1| * P.p (w.2 - z.1)) * (1 : ℝ) := by
        funext z; simp [F]
      rw [h1, integral_prod_mul (f := fun u : ℝ => log |u| * P.p (w.2 - u)) (g := fun _ : ℝ => (1 : ℝ))]
      simp
    rw [hint_prod]
    unfold stripU
    congr 1
    rw [← integral_sub_left_eq_self (fun z => log |w.2 - z| * P.p z) volume w.2]
    have hsub : (fun u : ℝ => log |w.2 - (w.2 - u)| * P.p (w.2 - u)) = fun u => log |u| * P.p (w.2 - u) := by
      funext u; simp
    rw [hsub]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
    have habs : R < |u| := by
      rw [mem_Icc] at hu
      by_contra hle
      exact hu (abs_le.mp (le_of_not_gt hle))
    have hyabs : |w.2| < P.hi + 2 := abs_lt.mpr hw
    have hdiff : P.hi < |w.2 - u| := by
      have htri : |u| - |w.2| ≤ |w.2 - u| := by
        have := abs_sub_abs_le_abs_sub u w.2
        rw [abs_sub_comm] at this; exact this
      dsimp only [R] at habs; linarith
    have hp0 : P.p (w.2 - u) = 0 := hp_zero (w.2 - u) (fun h => not_lt.mpr h.2.le hdiff)
    simp [hp0]
  refine h2d.contDiffOn.congr fun w hw => ?_
  ext
  · exact hEq w hw.2
  · rfl

/-- Flat velocity difference `CmLe2` bound for ANY `lam > 0` and `d ≥ d₀`. -/
lemma flatVel_diff_CmLe2 (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (m : ℕ) (hm : 7 ≤ m) :
    ∃ C d₀ : ℝ, 0 < C ∧ 0 < d₀ ∧ ∀ (d lam : ℝ), d₀ ≤ d → 0 < lam →
      CmLe2 P m (fun q =>
        graphVel ϱ (some d) P lam (fun _ => 0) q - graphVel ϱ none P lam (fun _ => 0) q) (C / d) := by
  obtain ⟨C₀, _, d₀, _, hCut⟩ := kernel_cut_vs_full ϱ P hP m hm 1 zero_lt_one
  refine ⟨max 1 C₀, max 1 d₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun d lam hd hlam => ?_⟩
  have hd_pos : 0 < d := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hd
  have hd0 : d₀ ≤ d := (le_max_right _ _).trans hd
  have hFlat := (hCut 1 d le_rfl hd0).1
  let F : ℝ × ℝ → ℝ × ℝ := fun w => Kd ϱ d (fun v => P.b v.2) w - (stripU P w.2, (0 : ℝ))
  let U : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Ioo (-(P.hi + 2)) (P.hi + 2)
  have hU_open : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hsub : (univ : Set ℝ) ×ˢ P.E ⊆ U := by
    intro q hq
    have habs : |q.2| ≤ P.hi := hq.2.2
    exact ⟨trivial, abs_lt.mp (by linarith)⟩
  have hF_cd : ContDiffOn ℝ (m : ℕ) F U :=
    (Kd_flat_contDiff ϱ hP hd_pos m).contDiffOn.sub (stripU_contDiffOn hP m)
  have hF_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E,
      graphVel ϱ (some d) P lam (fun _ => 0) q - graphVel ϱ none P lam (fun _ => 0) q = F q := by
    intro q hq
    rw [graphVel_zero_eq_flat ϱ hP d lam q, graphVel_none_zero_eq ϱ hP lam q,
      Kd_flat_indep_x ϱ d P.b (q.1 / lam) q.1 q.2]
  have hF_bd : ∀ i ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E,
      ‖iteratedFDerivWithin ℝ i F ((univ : Set ℝ) ×ˢ P.E) q‖ ≤ max 1 C₀ / d := by
    intro i hi q hq
    have hqU : q ∈ U := hsub hq
    have hcdAt : ContDiffAt ℝ (i : ℕ) F q :=
      (hF_cd.of_le (by exact_mod_cast hi)).contDiffAt (hU_open.mem_nhds hqU)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_univ_prod_E hP) hcdAt hq]
    have hle := hFlat i hi q (by linarith [hq.2.2])
    exact hle.trans (div_le_div_of_nonneg_right (le_max_right _ _) hd_pos.le)
  have hcmF1 : CmLe P m (fun q => (F q).1) (max 1 C₀ / d) := by
    refine ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp_contDiffOn (hF_cd.mono hsub), ?_⟩
    · intro i hi q hq
      have hcdAt : ContDiffAt ℝ (i : ℕ) F q :=
        (hF_cd.of_le (by exact_mod_cast hi)).contDiffAt (hU_open.mem_nhds (hsub hq))
      let fstL : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
      have hfst_le : ‖fstL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
        simp [fstL, Prod.norm_def, Real.norm_eq_abs]
      have h1 : iteratedFDerivWithin ℝ i (fun w => (F w).1) ((univ : Set ℝ) ×ˢ P.E) q =
          fstL.compContinuousMultilinearMap (iteratedFDeriv ℝ i F q) := by
        change iteratedFDerivWithin ℝ i (⇑fstL ∘ F) ((univ : Set ℝ) ×ˢ P.E) q = _
        rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_univ_prod_E hP)
          (fstL.contDiff.contDiffAt.comp q hcdAt) hq]
        exact fstL.iteratedFDeriv_comp_left hcdAt le_rfl
      rw [h1]
      calc ‖fstL.compContinuousMultilinearMap (iteratedFDeriv ℝ i F q)‖
          ≤ ‖fstL‖ * ‖iteratedFDeriv ℝ i F q‖ := fstL.norm_compContinuousMultilinearMap_le _
        _ ≤ 1 * (max 1 C₀ / d) := mul_le_mul hfst_le (by
            rw [← iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_univ_prod_E hP) hcdAt hq]
            exact hF_bd i hi q hq) (norm_nonneg _) zero_le_one
        _ = max 1 C₀ / d := one_mul _
  have hcmF2 : CmLe P m (fun q => (F q).2) (max 1 C₀ / d) := by
    refine ⟨(ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp_contDiffOn (hF_cd.mono hsub), ?_⟩
    intro i hi q hq
    have hcdAt : ContDiffAt ℝ (i : ℕ) F q :=
      (hF_cd.of_le (by exact_mod_cast hi)).contDiffAt (hU_open.mem_nhds (hsub hq))
    let sndL : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hsnd_le : ‖sndL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
      simp [sndL, Prod.norm_def, Real.norm_eq_abs]
    have h1 : iteratedFDerivWithin ℝ i (fun w => (F w).2) ((univ : Set ℝ) ×ˢ P.E) q =
        sndL.compContinuousMultilinearMap (iteratedFDeriv ℝ i F q) := by
      change iteratedFDerivWithin ℝ i (⇑sndL ∘ F) ((univ : Set ℝ) ×ˢ P.E) q = _
      rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_univ_prod_E hP)
        (sndL.contDiff.contDiffAt.comp q hcdAt) hq]
      exact sndL.iteratedFDeriv_comp_left hcdAt le_rfl
    rw [h1]
    calc ‖sndL.compContinuousMultilinearMap (iteratedFDeriv ℝ i F q)‖
        ≤ ‖sndL‖ * ‖iteratedFDeriv ℝ i F q‖ := sndL.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * (max 1 C₀ / d) := mul_le_mul hsnd_le (by
          rw [← iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_univ_prod_E hP) hcdAt hq]
          exact hF_bd i hi q hq) (norm_nonneg _) zero_le_one
      _ = max 1 C₀ / d := one_mul _
  exact ⟨CmLe_congr (fun q hq => by dsimp only; rw [hF_eq q hq]) hcmF1,
    CmLe_congr (fun q hq => by dsimp only; rw [hF_eq q hq]) hcmF2⟩

/-! ### 2. Rescaled velocity `CmLe` wrappers for arbitrary `lam > 0` -/

lemma graphVel_smoothV_lam (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (m : ℕ) (hm : 7 ≤ m) :
    ∃ C ε d₀ : ℝ, 0 < C ∧ 0 < ε ∧ 0 < d₀ ∧
      ∀ (N : ℝ) (k : Option ℝ) (lam : ℝ), 0 < N → KindOK d₀ k → 0 < lam →
        ∀ (Z : ℝ × ℝ → ℝ) (δ : ℝ), PerX N Z → 0 ≤ δ →
          (max 1 lam) ^ (m + 2) * δ ≤ ε → CmLe P (m + 2) Z δ →
          CmLe2 P (m + 1) (fun q => graphVel ϱ k P lam Z q - graphVel ϱ k P lam (fun _ => 0) q)
            (C * (max 1 (1 / lam)) ^ (m + 1) * (max 1 lam) ^ (m + 2) * δ) := by
  obtain ⟨C₀, ε, d₀, hε, hSm⟩ := kernel_smoothV ϱ P hP m hm 1 zero_lt_one
  refine ⟨max 1 C₀, ε, max 1 d₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), hε,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun N k lam hN hk hlam Z δ hper hδ0 hδle hZ => ?_⟩
  have hk0 : KindOK d₀ k := by
    cases k with
    | none => trivial
    | some d => exact (le_max_right 1 d₀).trans hk
  let K : ℕ := ⌈lam / N⌉₊ + 1
  have hKN_ge : 1 ≤ ((K : ℝ) * N) / lam := by
    have h1 : lam / N ≤ (K : ℝ) := by
      have := Nat.le_ceil (lam / N)
      have : (⌈lam / N⌉₊ : ℝ) ≤ (K : ℝ) := by dsimp only [K]; push_cast; linarith
      exact this.trans' (Nat.le_ceil _)
    rw [le_div_iff₀ hlam, one_mul]
    exact (div_le_iff₀ hN).1 h1
  let Zs : ℝ × ℝ → ℝ := fun a => Z (lam * a.1, a.2)
  have hZs_per : PerX (((K : ℝ) * N) / lam) Zs := PerX_scaleX hlam (PerX_scale_nat hper K)
  have hZs_cm : CmLe P (m + 2) Zs ((max 1 lam) ^ (m + 2) * δ) := by
    have := CmLe_scaleX hP (c := lam) hlam.ne' hZ
    simpa only [abs_of_pos hlam] using this
  have hV1 := hSm (((K : ℝ) * N) / lam) k hKN_ge hk0 Zs ((max 1 lam) ^ (m + 2) * δ)
    hZs_per hδle hZs_cm
  have hC0_le : C₀ * ((max 1 lam) ^ (m + 2) * δ) ≤ max 1 C₀ * ((max 1 lam) ^ (m + 2) * δ) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hV1' : CmLe2 P (m + 1) (fun q => graphVel ϱ k P 1 Zs q - graphVel ϱ k P 1 (fun _ => 0) q)
      (max 1 C₀ * ((max 1 lam) ^ (m + 2) * δ)) :=
    ⟨CmLe_mono_C hC0_le hV1.1, CmLe_mono_C hC0_le hV1.2⟩
  have hsc1 := CmLe_scaleX hP (c := 1 / lam) (by positivity) hV1'.1
  have hsc2 := CmLe_scaleX hP (c := 1 / lam) (by positivity) hV1'.2
  have habs : |1 / lam| = 1 / lam := abs_of_pos (by positivity)
  rw [habs] at hsc1 hsc2
  have hEq : ∀ q : ℝ × ℝ,
      graphVel ϱ k P lam Z q - graphVel ϱ k P lam (fun _ => 0) q =
        graphVel ϱ k P 1 Zs (1 / lam * q.1, q.2) - graphVel ϱ k P 1 (fun _ => 0) (1 / lam * q.1, q.2) := by
    intro q
    rw [graphVel_scaleX_eq ϱ k P hlam.ne' Z q, graphVel_scaleX_eq ϱ k P hlam.ne' (fun _ => 0) q, one_div_mul_eq_div]
  have hB_eq : (max 1 (1 / lam)) ^ (m + 1) * (max 1 C₀ * ((max 1 lam) ^ (m + 2) * δ)) =
      max 1 C₀ * (max 1 (1 / lam)) ^ (m + 1) * (max 1 lam) ^ (m + 2) * δ := by ring
  rw [hB_eq] at hsc1 hsc2
  exact ⟨CmLe_congr (fun q _ => by dsimp only; rw [hEq q]) hsc1,
    CmLe_congr (fun q _ => by dsimp only; rw [hEq q]) hsc2⟩

lemma graphVel_cut_vs_full_lam (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (m : ℕ) (hm : 7 ≤ m) :
    ∃ C ε d₀ : ℝ, 0 < C ∧ 0 < ε ∧ 0 < d₀ ∧
      ∀ (N d lam : ℝ), 0 < N → d₀ ≤ d → 0 < lam →
        ∀ (Z : ℝ × ℝ → ℝ) (δ : ℝ), PerX N Z → 0 ≤ δ →
          (max 1 lam) ^ (m + 2) * δ ≤ ε → CmLe P (m + 2) Z δ →
          CmLe2 P (m + 1) (fun q =>
            (graphVel ϱ (some d) P lam Z q - graphVel ϱ (some d) P lam (fun _ => 0) q) -
            (graphVel ϱ none P lam Z q - graphVel ϱ none P lam (fun _ => 0) q))
            (C * (max 1 (1 / lam)) ^ (m + 1) * (max 1 lam) ^ (m + 2) * δ / d) := by
  obtain ⟨C₀, ε, d₀, hε, hCut⟩ := kernel_cut_vs_full ϱ P hP m hm 1 zero_lt_one
  refine ⟨max 1 C₀, ε, max 1 d₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), hε,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun N d lam hN hd hlam Z δ hper hδ0 hδle hZ => ?_⟩
  have hd_pos : 0 < d := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hd
  have hd0 : d₀ ≤ d := (le_max_right _ _).trans hd
  let K : ℕ := ⌈lam / N⌉₊ + 1
  have hKN_ge : 1 ≤ ((K : ℝ) * N) / lam := by
    have h1 : lam / N ≤ (K : ℝ) := (Nat.le_ceil _).trans (by dsimp only [K]; push_cast; linarith)
    rw [le_div_iff₀ hlam, one_mul]; exact (div_le_iff₀ hN).1 h1
  let Zs : ℝ × ℝ → ℝ := fun a => Z (lam * a.1, a.2)
  have hZs_per : PerX (((K : ℝ) * N) / lam) Zs := PerX_scaleX hlam (PerX_scale_nat hper K)
  have hZs_cm : CmLe P (m + 2) Zs ((max 1 lam) ^ (m + 2) * δ) := by
    simpa only [abs_of_pos hlam] using CmLe_scaleX hP (c := lam) hlam.ne' hZ
  have hV1 := ((hCut (((K : ℝ) * N) / lam) d hKN_ge hd0).2 Zs ((max 1 lam) ^ (m + 2) * δ)
    hZs_per hδle hZs_cm).1
  have hC0_le : C₀ * ((max 1 lam) ^ (m + 2) * δ) / d ≤ max 1 C₀ * ((max 1 lam) ^ (m + 2) * δ) / d :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hd_pos.le
  have hV1' := And.intro (CmLe_mono_C hC0_le hV1.1) (CmLe_mono_C hC0_le hV1.2)
  have hsc1 := CmLe_scaleX hP (c := 1 / lam) (by positivity) hV1'.1
  have hsc2 := CmLe_scaleX hP (c := 1 / lam) (by positivity) hV1'.2
  rw [abs_of_pos (by positivity : 0 < 1 / lam)] at hsc1 hsc2
  have hEq : ∀ q : ℝ × ℝ,
      (graphVel ϱ (some d) P lam Z q - graphVel ϱ (some d) P lam (fun _ => 0) q) -
      (graphVel ϱ none P lam Z q - graphVel ϱ none P lam (fun _ => 0) q) =
        (graphVel ϱ (some d) P 1 Zs (1 / lam * q.1, q.2) - graphVel ϱ (some d) P 1 (fun _ => 0) (1 / lam * q.1, q.2)) -
        (graphVel ϱ none P 1 Zs (1 / lam * q.1, q.2) - graphVel ϱ none P 1 (fun _ => 0) (1 / lam * q.1, q.2)) := by
    intro q
    simp only [graphVel_scaleX_eq ϱ _ P hlam.ne', one_div_mul_eq_div, Zs]
  have hB_eq : (max 1 (1 / lam)) ^ (m + 1) * (max 1 C₀ * ((max 1 lam) ^ (m + 2) * δ) / d) =
      max 1 C₀ * (max 1 (1 / lam)) ^ (m + 1) * (max 1 lam) ^ (m + 2) * δ / d := by ring
  rw [hB_eq] at hsc1 hsc2
  exact ⟨CmLe_congr (fun q _ => by dsimp only; rw [hEq q]) hsc1,
    CmLe_congr (fun q _ => by dsimp only; rw [hEq q]) hsc2⟩

lemma graphVel_cross_lam (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (m : ℕ) (hm : 1 ≤ m) :
    ∃ C ε d₀ : ℝ, 0 < C ∧ 0 < ε ∧ 0 < d₀ ∧
      ∀ (d lam : ℝ), d₀ ≤ d → 0 < lam →
        ∀ (Zb Zp : ℝ × ℝ → ℝ) (δb δp : ℝ),
          0 ≤ δb → (max 1 lam) ^ (m + 2) * δb ≤ ε →
          0 ≤ δp → (max 1 lam) ^ (m + 2) * δp ≤ ε →
          CmLe P (m + 2) Zb δb → CmLe P (m + 2) Zp δp →
          CmLe2 P (m + 1) (fun q =>
            graphVel ϱ (some d) P lam (fun a => Zb a + Zp a) q -
            graphVel ϱ (some d) P lam Zb q -
            graphVel ϱ (some d) P lam Zp q +
            graphVel ϱ (some d) P lam (fun _ => 0) q)
            (C * (max 1 (1 / lam)) ^ (m + 1) * (max 1 lam) ^ (2 * (m + 2)) * δb * δp) := by
  obtain ⟨C₀, ε, d₀, hC₀, hε, hd₀, hCr⟩ := graphVel_cut_cross_cm ϱ hP m hm
  refine ⟨C₀, ε, d₀, hC₀, hε, hd₀, fun d lam hd hlam Zb Zp δb δp hδb0 hδble hδp0 hδple hZb hZp => ?_⟩
  let Zbs : ℝ × ℝ → ℝ := fun a => Zb (lam * a.1, a.2)
  let Zps : ℝ × ℝ → ℝ := fun a => Zp (lam * a.1, a.2)
  have hZbs : CmLe P (m + 2) Zbs ((max 1 lam) ^ (m + 2) * δb) := by
    simpa only [abs_of_pos hlam] using CmLe_scaleX hP (c := lam) hlam.ne' hZb
  have hZps : CmLe P (m + 2) Zps ((max 1 lam) ^ (m + 2) * δp) := by
    simpa only [abs_of_pos hlam] using CmLe_scaleX hP (c := lam) hlam.ne' hZp
  have hV1 := hCr d hd Zbs Zps ((max 1 lam) ^ (m + 2) * δb) ((max 1 lam) ^ (m + 2) * δp)
    (by positivity) hδble (by positivity) hδple hZbs hZps
  have hsc1 := CmLe_scaleX hP (c := 1 / lam) (by positivity) hV1.1
  have hsc2 := CmLe_scaleX hP (c := 1 / lam) (by positivity) hV1.2
  rw [abs_of_pos (by positivity : 0 < 1 / lam)] at hsc1 hsc2
  have hEq : ∀ q : ℝ × ℝ,
      graphVel ϱ (some d) P lam (fun a => Zb a + Zp a) q -
      graphVel ϱ (some d) P lam Zb q -
      graphVel ϱ (some d) P lam Zp q +
      graphVel ϱ (some d) P lam (fun _ => 0) q =
        graphVel ϱ (some d) P 1 (fun a => Zbs a + Zps a) (1 / lam * q.1, q.2) -
        graphVel ϱ (some d) P 1 Zbs (1 / lam * q.1, q.2) -
        graphVel ϱ (some d) P 1 Zps (1 / lam * q.1, q.2) +
        graphVel ϱ (some d) P 1 (fun _ => 0) (1 / lam * q.1, q.2) := by
    intro q
    simp only [graphVel_scaleX_eq ϱ _ P hlam.ne', one_div_mul_eq_div, Zbs, Zps]
  have hB_eq : (max 1 (1 / lam)) ^ (m + 1) * (C₀ * ((max 1 lam) ^ (m + 2) * δb) * ((max 1 lam) ^ (m + 2) * δp)) =
      C₀ * (max 1 (1 / lam)) ^ (m + 1) * (max 1 lam) ^ (2 * (m + 2)) * δb * δp := by
    rw [two_mul, pow_add]; ring
  rw [hB_eq] at hsc1 hsc2
  exact ⟨CmLe_congr (fun q _ => by dsimp only; rw [hEq q]) hsc1,
    CmLe_congr (fun q _ => by dsimp only; rw [hEq q]) hsc2⟩

/-! ### 3. Coefficient and `LevelOK` scale bounds -/

/-- Bounds on `cf.lam s` and `|cf.Bhat s|` on `[cf.s0, 0]` from `cf.OK cr Cr lv lamf`
(stated with `Real.rpow` exponents to avoid `npowRec` expansion of large natural exponents). -/
lemma coeffs_lam_Bhat_bounds {cf : Coeffs} {cr Cr : ℝ} {lv : Level} {lamf : ℝ}
    (hcr : 0 < cr) (hlamf : 0 < lamf) (hL : 1 ≤ lv.L) (hOK : LevelOK lv)
    (hcf : cf.OK cr Cr lv lamf) :
    cf.s0 < 0 ∧
    (∀ s ∈ Icc cf.s0 0, lamf ≤ cf.lam s ∧ cf.lam s ≤ lv.Q ^ (3000 : ℝ)) ∧
    (∀ s ∈ Icc cf.s0 0, |cf.Bhat s| ≤ max Cr 0 * lv.Q ^ (1500 : ℝ) + 1) := by
  have hLpos : 0 < lv.L := by linarith
  have hQ_ge1 : 1 ≤ lv.Q := by rw [hOK.Q_eq]; exact one_le_exp (sq_nonneg _)
  have hQ_pos : 0 < lv.Q := by linarith
  have hl_pos : 0 < lv.l := by rw [hOK.l_eq]; positivity
  have hs0_neg : cf.s0 < 0 := by
    have : 0 < cr * lv.Q * lv.l ^ 11 := by positivity
    linarith [hcf.s0_lower]
  have hQ3000_eq : lv.Q ^ (3000 : ℕ) = lv.Q ^ (3000 : ℝ) := by
    rw [← rpow_natCast lv.Q 3000]; rfl
  -- Define `φ(u) = cf.lam u * exp (∫ x in cf.s0..u, cf.eta x)`: continuous on `[s0, 0]` with `deriv = 0` on `(s0, 0)`.
  let φ : ℝ → ℝ := fun u => cf.lam u * exp (∫ x in cf.s0..u, cf.eta x)
  have hlam_cont : ContinuousOn cf.lam (Icc cf.s0 0) :=
    fun s hs => (hcf.lam_deriv s hs).continuousWithinAt
  have hint_cont : ContinuousOn (fun u => ∫ x in cf.s0..u, cf.eta x) (Icc cf.s0 0) := by
    have hint : IntervalIntegrable cf.eta volume cf.s0 0 := hcf.eta_cont.intervalIntegrable_of_Icc hs0_neg.le
    exact (intervalIntegral.continuousOn_primitive_interval' hint (left_mem_uIcc)).mono
      (by rw [uIcc_of_le hs0_neg.le])
  have hφ_cont : ContinuousOn φ (Icc cf.s0 0) :=
    hlam_cont.mul (Real.continuous_exp.comp_continuousOn hint_cont)
  have hφ_deriv : ∀ u ∈ Ioo cf.s0 0, HasDerivAt φ 0 u := by
    intro u hu
    have hIcc : Icc cf.s0 0 ∈ 𝓝 u := Icc_mem_nhds hu.1 hu.2
    have hlam_d : HasDerivAt cf.lam (-(cf.eta u * cf.lam u)) u :=
      (hcf.lam_deriv u (Ioo_subset_Icc_self hu)).hasDerivAt hIcc
    have hint_u : IntervalIntegrable cf.eta volume cf.s0 u :=
      (hcf.eta_cont.mono (Icc_subset_Icc le_rfl hu.2.le)).intervalIntegrable_of_Icc hu.1.le
    have hint_meas : StronglyMeasurableAtFilter cf.eta (𝓝 u) volume :=
      (hcf.eta_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu
    have hint_d : HasDerivAt (fun t => ∫ x in cf.s0..t, cf.eta x) (cf.eta u) u :=
      intervalIntegral.integral_hasDerivAt_right hint_u hint_meas (hcf.eta_cont.continuousAt hIcc)
    have hP := hlam_d.mul hint_d.exp
    convert hP using 1; ring
  have hφ_const : ∀ s ∈ Icc cf.s0 0, φ s = φ cf.s0 := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · rfl
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun _ => 0) hlt
        (hφ_cont.mono (Icc_subset_Icc le_rfl hs.2))
        (fun u hu => hφ_deriv u ⟨hu.1, hu.2.trans_le hs.2⟩)
      have hsub : s - cf.s0 ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have h0 : φ s - φ cf.s0 = 0 := by
        have := (div_eq_iff hsub).mp hslope.symm; linarith
      linarith
  have hlam_formula : ∀ s ∈ Icc cf.s0 0, cf.lam s = lamf * exp (∫ x in s..0, cf.eta x) := by
    intro s hs
    have h0 := hφ_const 0 (right_mem_Icc.mpr hs0_neg.le)
    have hs' := hφ_const s hs
    have h1' : IntervalIntegrable cf.eta volume cf.s0 s :=
      (hcf.eta_cont.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
    have h2' : IntervalIntegrable cf.eta volume s 0 :=
      (hcf.eta_cont.mono (Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc hs.2
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1' h2'
    have hφ0 : φ 0 = lamf * exp (∫ x in cf.s0..0, cf.eta x) := by simp [φ, hcf.lam_0]
    have h3 : cf.lam s * exp (∫ x in cf.s0..s, cf.eta x) =
        (lamf * exp (∫ x in s..0, cf.eta x)) * exp (∫ x in cf.s0..s, cf.eta x) := by
      have : φ s = φ 0 := hs'.trans h0.symm
      dsimp only [φ] at this
      rw [this, hcf.lam_0, ← hadd, exp_add]; ring
    exact mul_right_cancel₀ (exp_pos _).ne' h3
  have heta_nn : ∀ u ∈ Icc cf.s0 0, 0 ≤ cf.eta u := fun u hu => by
    have h1 := (hcf.eta_bd u hu).1
    have hnn : 0 ≤ cr * √(cf.lam u) / (lv.Q * lv.l ^ 11) := by positivity
    exact hnn.trans h1
  have hlam_bds : ∀ s ∈ Icc cf.s0 0, lamf ≤ cf.lam s ∧ cf.lam s ≤ lv.Q ^ (3000 : ℝ) := by
    intro s hs
    rw [hlam_formula s hs]
    have hint1 : 0 ≤ ∫ x in s..0, cf.eta x :=
      intervalIntegral.integral_nonneg hs.2 fun u hu => heta_nn u ⟨hs.1.trans hu.1, hu.2⟩
    have hint2 : 0 ≤ ∫ x in cf.s0..s, cf.eta x :=
      intervalIntegral.integral_nonneg hs.1 fun u hu => heta_nn u ⟨hu.1, hu.2.trans hs.2⟩
    have h1' : IntervalIntegrable cf.eta volume cf.s0 s :=
      (hcf.eta_cont.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
    have h2' : IntervalIntegrable cf.eta volume s 0 :=
      (hcf.eta_cont.mono (Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc hs.2
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1' h2'
    constructor
    · calc lamf = lamf * 1 := (mul_one _).symm
        _ ≤ lamf * exp (∫ x in s..0, cf.eta x) := mul_le_mul_of_nonneg_left (one_le_exp hint1) hlamf.le
    · have hs0_eq : lv.Q ^ (3000 : ℝ) = lamf * exp (∫ x in cf.s0..0, cf.eta x) := by
        rw [← hQ3000_eq, ← hcf.lam_s0]; exact hlam_formula cf.s0 (left_mem_Icc.mpr hs0_neg.le)
      rw [hs0_eq]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hlamf.le
  refine ⟨hs0_neg, hlam_bds, fun s hs => ?_⟩
  have hB := hcf.B_bd s hs
  have hBhat := hcf.Bhat_close s hs
  have hexp_le : exp (-(lv.l ^ (1 / 10 : ℝ)) / 2) ≤ 1 := by
    refine exp_le_one_iff.mpr ?_
    have : 0 ≤ lv.l ^ (1 / 10 : ℝ) := by positivity
    linarith
  have hB_abs : |cf.B s| ≤ max Cr 0 * lv.Q ^ (1500 : ℝ) := by
    have hB_nn : 0 ≤ cf.B s := le_trans (by positivity) hB.1
    rw [abs_of_nonneg hB_nn]
    have hsqrt : √(cf.lam s) ≤ lv.Q ^ (1500 : ℝ) := by
      have hsq : lv.Q ^ (3000 : ℝ) = (lv.Q ^ (1500 : ℝ)) ^ 2 := by
        rw [← rpow_natCast (lv.Q ^ (1500 : ℝ)) 2, ← rpow_mul hQ_pos.le]; norm_num
      calc √(cf.lam s) ≤ √(lv.Q ^ (3000 : ℝ)) := Real.sqrt_le_sqrt (hlam_bds s hs).2
        _ = √((lv.Q ^ (1500 : ℝ)) ^ 2) := by rw [hsq]
        _ = lv.Q ^ (1500 : ℝ) := Real.sqrt_sq (by positivity)
    calc cf.B s ≤ Cr * √(cf.lam s) / lv.Q := hB.2
      _ ≤ max Cr 0 * lv.Q ^ (1500 : ℝ) / 1 := by
          refine div_le_div₀ (by positivity) ?_ zero_lt_one hQ_ge1
          exact mul_le_mul (le_max_left _ _) hsqrt (Real.sqrt_nonneg _) (le_max_right _ _)
      _ = max Cr 0 * lv.Q ^ (1500 : ℝ) := div_one _
  calc |cf.Bhat s| = |(cf.Bhat s - cf.B s) + cf.B s| := by ring_nf
    _ ≤ |cf.Bhat s - cf.B s| + |cf.B s| := abs_add_le _ _
    _ ≤ 1 + max Cr 0 * lv.Q ^ (1500 : ℝ) := add_le_add (hBhat.trans hexp_le) hB_abs
    _ = max Cr 0 * lv.Q ^ (1500 : ℝ) + 1 := add_comm _ _

/-- Scale separation from `LevelOK lv`: `lv.Q ^ P ≤ ε * lv.D ^ η` for `L ≥ L₀`. -/
lemma levelOK_Q_le_D (P η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ lv : Level, L₀ ≤ lv.L → LevelOK lv → lv.Q ^ P ≤ ε * lv.D ^ η := by
  obtain ⟨x₀, hx₀, hx⟩ := Params.log_pow_le_sqrt (P * (25 / 16)) (log ε) (0.001 * η) (by positivity) 2
  refine ⟨max 1 (x₀ ^ (5 / 4 : ℝ)), le_max_left _ _, fun lv hL hOK => ?_⟩
  have hL1 : 1 ≤ lv.L := (le_max_left _ _).trans hL
  have hLpos : 0 < lv.L := by linarith
  have hx0_pos : 0 < x₀ := lt_of_lt_of_le zero_lt_one hx₀
  have hl_ge : x₀ ≤ lv.l := by
    rw [hOK.l_eq]
    calc x₀ = (x₀ ^ (5 / 4 : ℝ)) ^ (4 / 5 : ℝ) := by
          rw [← rpow_mul hx0_pos.le]; norm_num
      _ ≤ lv.L ^ (4 / 5 : ℝ) := rpow_le_rpow (by positivity) ((le_max_right _ _).trans hL) (by positivity)
  have hlog_eq : log lv.L = 5 / 4 * log lv.l := by
    rw [hOK.l_eq, log_rpow hLpos]; ring
  have hkey := hx lv.l hl_ge
  rw [hOK.Q_eq, Level.D, ← exp_mul, ← exp_mul, hlog_eq]
  calc exp ((5 / 4 * log lv.l) ^ 2 * P)
      ≤ exp (log ε + 0.001 * √lv.l * η) := exp_le_exp.mpr (by linarith)
    _ = ε * exp (0.001 * √lv.l * η) := by rw [exp_add, exp_log hε]

/-- Scale separation from `LevelOK lv`: `lv.Q ^ P * lv.D ^ β ≤ ε * exp (δ * lv.L)` for `δ > 0`, `L ≥ L₀`. -/
lemma levelOK_QD_le_expL (P β δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ lv : Level, L₀ ≤ lv.L → LevelOK lv →
      lv.Q ^ P * lv.D ^ β ≤ ε * exp (δ * lv.L) := by
  obtain ⟨L1, hL1, hQD⟩ := levelOK_Q_le_D P 1 1 zero_lt_one zero_lt_one
  -- So `Q^P * D^β ≤ D^(1 + |β|) = exp (0.001 * (1 + |β|) * L^(2/5))`
  let K : ℝ := 0.001 * (1 + |β|)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  -- Want `K * L^(2/5) ≤ log ε + δ * L`, i.e., `K * L^(2/5) + |log ε| ≤ δ * L`.
  -- For `L ≥ max 1 (max ((2 * K / δ) ^ (5 / 3)) (2 * |log ε| / δ))`:
  let L2 : ℝ := max (max 1 L1) (max ((2 * K / δ) ^ (5 / 3 : ℝ)) (2 * |log ε| / δ + 1))
  refine ⟨L2, le_trans (le_max_left _ _) (le_max_left _ _), fun lv hL hOK => ?_⟩
  have hL_ge1 : 1 ≤ lv.L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLpos : 0 < lv.L := by linarith
  have hL_geL1 : L1 ≤ lv.L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hQ_le : lv.Q ^ P ≤ lv.D := by simpa using hQD lv hL_geL1 hOK
  have hD_ge1 : 1 ≤ lv.D := one_le_exp (by positivity)
  have hD_pos : 0 < lv.D := exp_pos _
  have hsqrt_l : √lv.l = lv.L ^ (2 / 5 : ℝ) := by
    rw [hOK.l_eq, sqrt_eq_rpow, ← rpow_mul hLpos.le]; norm_num
  have hD_pow : lv.D * lv.D ^ β ≤ lv.D ^ (1 + |β|) := by
    rw [show lv.D * lv.D ^ β = lv.D ^ (1 + β) by rw [rpow_add hD_pos, rpow_one]]
    exact rpow_le_rpow_of_exponent_le hD_ge1 (by linarith [le_abs_self β])
  have hL_35 : 2 * K / δ ≤ lv.L ^ (3 / 5 : ℝ) := by
    have hle : (2 * K / δ) ^ (5 / 3 : ℝ) ≤ lv.L :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
    calc 2 * K / δ = ((2 * K / δ) ^ (5 / 3 : ℝ)) ^ (3 / 5 : ℝ) := by
          rw [← rpow_mul (by positivity)]; norm_num
      _ ≤ lv.L ^ (3 / 5 : ℝ) := rpow_le_rpow (by positivity) hle (by positivity)
  have h1 : K * lv.L ^ (2 / 5 : ℝ) ≤ (δ / 2) * lv.L := by
    have hmul : lv.L ^ (2 / 5 : ℝ) * lv.L ^ (3 / 5 : ℝ) = lv.L := by
      rw [← rpow_add hLpos]; norm_num
    have hK_le : K ≤ (δ / 2) * lv.L ^ (3 / 5 : ℝ) := by
      have := (div_le_iff₀ hδ).1 hL_35; linarith
    calc K * lv.L ^ (2 / 5 : ℝ) ≤ ((δ / 2) * lv.L ^ (3 / 5 : ℝ)) * lv.L ^ (2 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = (δ / 2) * (lv.L ^ (2 / 5 : ℝ) * lv.L ^ (3 / 5 : ℝ)) := by ring
      _ = (δ / 2) * lv.L := by rw [hmul]
  have h2 : |log ε| ≤ (δ / 2) * lv.L := by
    have hle : 2 * |log ε| / δ + 1 ≤ lv.L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
    have : 2 * |log ε| / δ ≤ lv.L := by linarith
    have := (div_le_iff₀ hδ).1 this; linarith
  have hexp_le : K * lv.L ^ (2 / 5 : ℝ) ≤ log ε + δ * lv.L := by
    linarith [neg_abs_le (log ε)]
  calc lv.Q ^ P * lv.D ^ β
      ≤ lv.D * lv.D ^ β := mul_le_mul_of_nonneg_right hQ_le (by positivity)
    _ ≤ lv.D ^ (1 + |β|) := hD_pow
    _ = exp (K * lv.L ^ (2 / 5 : ℝ)) := by
        rw [Level.D, ← exp_mul, hsqrt_l]; congr 1; dsimp only [K]; ring
    _ ≤ exp (log ε + δ * lv.L) := exp_le_exp.mpr hexp_le
    _ = ε * exp (δ * lv.L) := by rw [exp_add, exp_log hε]

/-- Scale separation from `LevelOK lv`: `exp (α₀ * lv.L) * lv.D ^ β * exp (-lv.calM') ≤ ε` for `L ≥ L₀`. -/
lemma levelOK_slow_exp_le (α₀ β ε : ℝ) (hε : 0 < ε) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ lv : Level, L₀ ≤ lv.L → LevelOK lv →
      exp (α₀ * lv.L) * lv.D ^ β * exp (-lv.calM') ≤ ε := by
  -- Since `D^β ≤ exp(max 1 |β| * L)` for `L ≥ 1`, and `L ≤ Q` for `L ≥ exp 2`,
  -- `calM' = Q^10001 ≥ Q * Q ≥ (|α₀| + max 1 |β| + |log ε| + 1) * L` for `L` large!
  let M : ℝ := |α₀| + max 1 |β| + |log ε| + 2
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  refine ⟨max 1 (exp (M + 2)), le_max_left _ _, fun lv hL hOK => ?_⟩
  have hL1 : 1 ≤ lv.L := (le_max_left _ _).trans hL
  have hLpos : 0 < lv.L := by linarith
  have hlogL : M + 2 ≤ log lv.L := by
    calc M + 2 = log (exp (M + 2)) := (log_exp _).symm
      _ ≤ log lv.L := log_le_log (exp_pos _) ((le_max_right _ _).trans hL)
  have hQ_ge_M : M * lv.L ≤ lv.Q := by
    rw [hOK.Q_eq]
    have hlogM : log M ≤ M := by linarith [Real.log_le_sub_one_of_pos hM_pos]
    have hlogL_nn : 0 ≤ log lv.L := by linarith
    have hexp_cmp : log M + log lv.L ≤ log lv.L ^ 2 := by nlinarith
    calc M * lv.L = exp (log M + log lv.L) := by rw [exp_add, exp_log hM_pos, exp_log hLpos]
      _ ≤ exp (log lv.L ^ 2) := exp_le_exp.mpr hexp_cmp
  have hQ_ge1 : 1 ≤ lv.Q := by rw [hOK.Q_eq]; exact one_le_exp (sq_nonneg _)
  have hQ_le_M' : lv.Q ≤ lv.calM' := by
    unfold Level.calM'
    exact le_self_pow₀ hQ_ge1 (by norm_num)
  have hD_le : lv.D ^ β ≤ exp (max 1 |β| * lv.L) := by
    rw [Level.D, ← exp_mul]
    apply exp_le_exp.mpr
    have hsqrt_le : √lv.l ≤ lv.L := by
      rw [hOK.l_eq, sqrt_eq_rpow, ← rpow_mul hLpos.le]
      calc lv.L ^ (4 / 5 * (1 / 2 : ℝ)) ≤ lv.L ^ (1 : ℝ) :=
            rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        _ = lv.L := rpow_one _
    have h1 : 0.001 * √lv.l * β ≤ 0.001 * √lv.l * |β| :=
      mul_le_mul_of_nonneg_left (le_abs_self β) (by positivity)
    have h2 : 0.001 * √lv.l * |β| ≤ 1 * lv.L * max 1 |β| := by
      have h001 : (0.001 : ℝ) * √lv.l ≤ 1 * lv.L := by linarith [Real.sqrt_nonneg lv.l]
      exact mul_le_mul h001 (le_max_right 1 |β|) (abs_nonneg β) (by positivity)
    linarith
  calc exp (α₀ * lv.L) * lv.D ^ β * exp (-lv.calM')
      ≤ exp (α₀ * lv.L) * exp (max 1 |β| * lv.L) * exp (-lv.calM') := by gcongr
    _ = exp (α₀ * lv.L + max 1 |β| * lv.L - lv.calM') := by
        rw [← exp_add, ← exp_add]; ring_nf
    _ ≤ exp (log ε) := by
        apply exp_le_exp.mpr
        have hαL : α₀ * lv.L ≤ |α₀| * lv.L := mul_le_mul_of_nonneg_right (le_abs_self α₀) hLpos.le
        have hε_le : -log ε ≤ |log ε| * lv.L := by
          have : -log ε ≤ |log ε| := neg_le_abs (log ε)
          nlinarith [abs_nonneg (log ε)]
        have hML : M * lv.L ≤ lv.calM' := hQ_ge_M.trans hQ_le_M'
        dsimp only [M] at hML
        linarith
    _ = ε := exp_log hε

/-- `√(⌈D^{6/5}⌉₊ : ℝ) ≤ 2 * D^{3/5}` whenever `1 ≤ D`. -/
lemma sqrt_N_le_two_D_35 {lv : Level} {N : ℕ} (hN : N = ⌈lv.D ^ (6 / 5 : ℝ)⌉₊) :
    √(N : ℝ) ≤ 2 * lv.D ^ (3 / 5 : ℝ) := by
  have hD_ge1 : 1 ≤ lv.D := one_le_exp (by positivity)
  have hD_pos : 0 < lv.D := exp_pos _
  have hD65_ge1 : 1 ≤ lv.D ^ (6 / 5 : ℝ) := one_le_rpow hD_ge1 (by norm_num)
  have hN_le : (N : ℝ) ≤ 2 * lv.D ^ (6 / 5 : ℝ) := by
    rw [hN]
    have hlt : (⌈lv.D ^ (6 / 5 : ℝ)⌉₊ : ℝ) < lv.D ^ (6 / 5 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  calc √(N : ℝ) ≤ √(4 * lv.D ^ (6 / 5 : ℝ)) := Real.sqrt_le_sqrt (by linarith)
    _ = √((2 * lv.D ^ (3 / 5 : ℝ)) ^ 2) := by
        congr 1; rw [mul_pow, ← rpow_natCast (lv.D ^ (3 / 5 : ℝ)) 2, ← rpow_mul hD_pos.le]; norm_num
    _ = 2 * lv.D ^ (3 / 5 : ℝ) := Real.sqrt_sq (by positivity)

/-- Isolated conversion of `lv.d = lv.D / (100 * lv.Q ^ 10000)` to `Real.rpow` form
so large `npow` exponents never enter downstream proof contexts. -/
private lemma level_d_bounds {lv : Level} {d_req : ℝ}
    (hd_req_ge1 : 1 ≤ d_req) (hQ_pos : 0 < lv.Q) (hD_ge1 : 1 ≤ lv.D)
    (h1 : lv.Q ^ (10000 : ℝ) ≤ 1 / (100 * d_req) * lv.D ^ (1 / 2 : ℝ)) :
    d_req ≤ lv.d ∧ 1 ≤ lv.d ∧ 1 / lv.d = 100 * lv.Q ^ (10000 : ℝ) / lv.D := by
  have hd_req_pos : 0 < d_req := by linarith
  have hQ10 : lv.Q ^ (10000 : ℕ) = lv.Q ^ (10000 : ℝ) := by rw [← rpow_natCast lv.Q 10000]; rfl
  have hd_eq : lv.d = lv.D / (100 * lv.Q ^ (10000 : ℝ)) := by
    unfold Level.d Level.calM; rw [hQ10]
  have hinv : 1 / lv.d = 100 * lv.Q ^ (10000 : ℝ) / lv.D := by rw [hd_eq, one_div_div]
  have hd_ge : d_req ≤ lv.d := by
    rw [hd_eq, le_div_iff₀ (by positivity)]
    have hD12 : lv.D ^ (1 / 2 : ℝ) ≤ lv.D :=
      (rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans (le_of_eq (rpow_one _))
    have h3 : 100 * d_req * lv.Q ^ (10000 : ℝ) ≤ 100 * d_req * (1 / (100 * d_req) * lv.D ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : 100 * d_req * (1 / (100 * d_req) * lv.D ^ (1 / 2 : ℝ)) = lv.D ^ (1 / 2 : ℝ) := by
      field_simp [hd_req_pos.ne']
    linarith
  exact ⟨hd_ge, hd_req_ge1.trans hd_ge, hinv⟩

/-! ### 4. Pointwise `CmLe` bound on `RefData.res` and `ref_residual_core` -/

/-- Pure real-number algebraic identity for splitting `RefData.res` into 6 pieces. -/
private lemma graphF_decomp_alg
    (lam Bhat y zb zp dxb dxp dtb
     ud_tot1 ud_tot2 ud_b1 ud_b2 ud_p1 ud_p2 ud_01 ud_02 uinf_p1 uinf_p2 uinf_01
     Phi_tot1 Phi_tot2 Phi_b1 Phi_b2 Psi_tot1 Psi_tot2 : ℝ) :
    ((ud_tot2 + (Phi_tot2 + Psi_tot2)) -
      lam * (ud_tot1 + Bhat * (y + zb + zp) + (Phi_tot1 + Psi_tot1)) * (dxb + dxp)) -
    (dtb + (uinf_p2 + 0 - lam * (uinf_p1 + Bhat * (y + zp) + 0) * dxp)) =
    (-(dtb - ((ud_b2 + Phi_b2) - lam * (ud_b1 + Bhat * (y + zb) + Phi_b1) * dxb))) +
    (Psi_tot2 - lam * Psi_tot1 * (dxb + dxp)) +
    ((Phi_tot2 - Phi_b2) - lam * (Phi_tot1 - Phi_b1) * dxb - lam * Phi_tot1 * dxp) +
    (-(lam * Bhat) * (zp * dxb + zb * dxp)) +
    ((ud_tot2 - ud_b2 - ud_p2 + ud_02) + ((ud_p2 - ud_02) - (uinf_p2 - 0))) +
    (-lam * (((ud_tot1 - ud_b1 - ud_p1 + ud_01) + (ud_p1 - ud_01)) * dxb +
      ((ud_tot1 - ud_b1 - ud_p1 + ud_01) + (ud_b1 - ud_01) +
        ((ud_p1 - ud_01) - (uinf_p1 - uinf_01)) + (ud_01 - uinf_01)) * dxp)) := by
  ring


/-- Step A: Uniform `C^{m+2}` bound and `(max 1 λ)^{m+2} δp ≤ ε_vel` on `Zp s` for all `s ∈ [s₀, 0]`,
handling `𝓘` (`s ≤ s_e`) via `WHmLe` + `re_superpoly_decay` and `𝒥` (`s > s_e`) via `Z1_bounds` + `Coeffs.freeze`. -/
private lemma ref_residual_zp_cm {S : Shear} (hP : S.P.IsStrip) (m : ℕ)
    {lv : Level} {lamf α₀ A C_sob C_z1 ε_vel lamJ_max : ℝ} {q Pv : ℝ → ℝ}
    {cf : Coeffs} {Zp : ℝ → ℝ × ℝ → ℝ}
    (hL1 : 1 ≤ lv.L) (hQ_ge1 : 1 ≤ lv.Q) (hα₀ : 0 < α₀) (hh_pos : 0 < lv.h lamf)
    (hC_sob_pos : 0 < C_sob) (hε_vel_pos : 0 < ε_vel) (hlamJ_ge1 : 1 ≤ lamJ_max)
    (hSob : ∀ (N : ℕ) (f : ℝ × ℝ → ℝ) (B : ℝ), 1 ≤ N → 0 ≤ B → PerX (N : ℝ) f →
      ContinuousOn f (univ ×ˢ S.P.E) → HmLe (N : ℝ) S.P (m + 2 + 2) f B → CmLe S.P (m + 2) f (C_sob * B))
    (hZ1_cm : CmLe S.P (m + 2) (Z1 S lamf (lv.L ^ 12)⁻¹ q Pv) (max 1 C_z1))
    (hQ_ge_Mp : (max 1 C_z1 + C_sob) / ε_vel ≤ lv.Q)
    (hre2_bd : lv.Q ^ (max A 0 + 3000 * ((m + 2 : ℕ) : ℝ) + 1) * lv.r lamf (lv.se lamf) ≤ 1)
    (hL_L22 : (max 1 C_z1 + C_sob) * lamJ_max ^ (m + 2) / ε_vel ≤ lv.L)
    (hlam_hi : ∀ s ∈ Icc cf.s0 0, cf.lam s ≤ lv.Q ^ (3000 : ℝ))
    (hlamJ : ∀ s ∈ Icc (lv.se lamf) 0, cf.lam s ≤ lamJ_max)
    (hZp_per : ∀ s ∈ Icc cf.s0 0, PerX 1 (Zp s))
    (hZp_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Zp a.1 a.2) (Icc cf.s0 0 ×ˢ (univ ×ˢ S.P.E)))
    (hZp_early : WHmLe 1 S.P (m + 4) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) Zp
      (lv.Q ^ A * lv.r lamf (lv.se lamf)))
    (hZp_late : ∀ s ∈ Icc (lv.se lamf) 0,
      HmLe 1 S.P (m + 4) (fun p => Zp s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
        (lv.r lamf s / lv.L ^ 10))
    {s : ℝ} (hs : s ∈ Icc cf.s0 0) :
    ∃ δp : ℝ, 0 ≤ δp ∧
      δp ≤ (max 1 C_z1 + C_sob) * lv.Q ^ (max A 0) * lv.r lamf (lv.se lamf) * lv.Wstar lamf α₀ s ∧
      CmLe S.P (m + 2) (Zp s) δp ∧
      (max 1 (cf.lam s)) ^ (m + 2) * δp ≤ ε_vel := by
  have hLpos : 0 < lv.L := by linarith
  have hQ_pos : 0 < lv.Q := by linarith
  let M_p0 : ℝ := max 1 C_z1 + C_sob
  have hCz1_nn : 0 ≤ max 1 C_z1 := le_trans zero_le_one (le_max_left _ _)
  have hMp0_pos : 0 < M_p0 := by dsimp only [M_p0]; linarith [hCz1_nn, hC_sob_pos]
  have hQA_le : lv.Q ^ A ≤ lv.Q ^ (max A 0) := rpow_le_rpow_of_exponent_le hQ_ge1 (le_max_left A 0)
  have hQA_ge1 : 1 ≤ lv.Q ^ (max A 0) := one_le_rpow hQ_ge1 (le_max_right A 0)
  have hre_pos : 0 < lv.r lamf (lv.se lamf) := by unfold Level.r; exact div_pos (exp_pos _) (pow_pos hLpos 22)
  have hW_pos : 0 < lv.Wstar lamf α₀ s := by
    unfold Level.Wstar; split_ifs <;> [unfold Level.omega; unfold Level.Omega] <;> exact exp_pos _
  have hZp_cont : ContinuousOn (Zp s) ((univ : Set ℝ) ×ˢ S.P.E) :=
    hZp_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hq => ⟨hs, hq⟩)
  by_cases hse : s ≤ lv.se lamf
  · -- Case `s ∈ 𝓘`
    refine ⟨M_p0 * lv.Q ^ (max A 0) * lv.r lamf (lv.se lamf) * lv.Wstar lamf α₀ s, by positivity, le_rfl, ?_, ?_⟩
    · have hW_eq : lv.Wstar lamf α₀ s = lv.omega lamf α₀ s := by unfold Level.Wstar; simp [hse]
      have hhm := hZp_early s ⟨hs.1, hse⟩
      have hcm0 := hSob 1 (Zp s) (lv.Q ^ A * lv.r lamf (lv.se lamf) * lv.omega lamf α₀ s)
        le_rfl (mul_nonneg (mul_nonneg (by positivity) hre_pos.le) (exp_pos _).le)
        (by simpa using hZp_per s hs) hZp_cont (by simpa using hhm)
      refine CmLe_mono_C ?_ hcm0
      rw [hW_eq]
      have hCs : C_sob ≤ M_p0 := by dsimp only [M_p0]; linarith
      have h1 : C_sob * lv.Q ^ A ≤ M_p0 * lv.Q ^ (max A 0) :=
        mul_le_mul hCs hQA_le (by positivity) hMp0_pos.le
      have hω_nn : 0 ≤ lv.omega lamf α₀ s := by unfold Level.omega; exact (exp_pos _).le
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hre_pos.le hω_nn)
      linarith
    · have hW_eq : lv.Wstar lamf α₀ s = lv.omega lamf α₀ s := by unfold Level.Wstar; simp [hse]
      have hω_le1 : lv.Wstar lamf α₀ s ≤ 1 := by
        rw [hW_eq]; exact (lv.omega_bounds lamf α₀ s hα₀.le hLpos.le hh_pos.le hse).2
      have hmax_lam_le : max 1 (cf.lam s) ≤ lv.Q ^ (3000 : ℝ) :=
        max_le (one_le_rpow hQ_ge1 (by norm_num)) (hlam_hi s hs)
      have hlam_pow : (max 1 (cf.lam s)) ^ (m + 2) ≤ lv.Q ^ (3000 * ((m + 2 : ℕ) : ℝ)) := by
        calc (max 1 (cf.lam s)) ^ (m + 2) ≤ (lv.Q ^ (3000 : ℝ)) ^ (m + 2) :=
              pow_le_pow_left₀ (by positivity) hmax_lam_le (m + 2)
          _ = lv.Q ^ (3000 * ((m + 2 : ℕ) : ℝ)) := by
              rw [← rpow_natCast (lv.Q ^ (3000 : ℝ)) (m + 2), ← rpow_mul hQ_pos.le]
      have hQ_comb : lv.Q ^ (3000 * ((m + 2 : ℕ) : ℝ)) * lv.Q ^ (max A 0) * lv.Q =
          lv.Q ^ (max A 0 + 3000 * ((m + 2 : ℕ) : ℝ) + 1) := by
        rw [← rpow_add hQ_pos, ← rpow_add_one hQ_pos.ne']
        congr 1; ring
      have hMp_le : M_p0 ≤ ε_vel * lv.Q := by
        have := (div_le_iff₀ hε_vel_pos).1 hQ_ge_Mp; dsimp only [M_p0]; linarith
      calc (max 1 (cf.lam s)) ^ (m + 2) * (M_p0 * lv.Q ^ (max A 0) * lv.r lamf (lv.se lamf) * lv.Wstar lamf α₀ s)
          ≤ lv.Q ^ (3000 * ((m + 2 : ℕ) : ℝ)) * (M_p0 * lv.Q ^ (max A 0) * lv.r lamf (lv.se lamf) * 1) :=
            mul_le_mul hlam_pow (mul_le_mul_of_nonneg_left hω_le1 (by positivity)) (by positivity) (by positivity)
        _ ≤ lv.Q ^ (3000 * ((m + 2 : ℕ) : ℝ)) * ((ε_vel * lv.Q) * lv.Q ^ (max A 0) * lv.r lamf (lv.se lamf)) := by
            rw [mul_one]; gcongr
        _ = ε_vel * (lv.Q ^ (max A 0 + 3000 * ((m + 2 : ℕ) : ℝ) + 1) * lv.r lamf (lv.se lamf)) := by
            rw [← hQ_comb]; ring
        _ ≤ ε_vel * 1 := mul_le_mul_of_nonneg_left hre2_bd hε_vel_pos.le
        _ = ε_vel := mul_one _
  · -- Case `s ∈ 𝒥`
    have hs_J : s ∈ Icc (lv.se lamf) 0 := ⟨le_of_not_ge hse, hs.2⟩
    have hW_eq : lv.Wstar lamf α₀ s = lv.Omega lamf (lv.se lamf) s := by unfold Level.Wstar; simp [hse]
    have hr_eq : lv.r lamf s = lv.r lamf (lv.se lamf) * lv.Wstar lamf α₀ s := by
      rw [hW_eq]; exact Nonlinear.r_eq_re_mul_Omega lv lamf s
    have hr_nn : 0 ≤ lv.r lamf s := by rw [hr_eq]; positivity
    refine ⟨M_p0 * lv.r lamf s, by positivity, ?_, ?_, ?_⟩
    · rw [hr_eq]
      have h1 : M_p0 ≤ M_p0 * lv.Q ^ (max A 0) := le_mul_of_one_le_right hMp0_pos.le hQA_ge1
      have := mul_le_mul_of_nonneg_right h1 (mul_nonneg hre_pos.le hW_pos.le)
      linarith
    · have hZ1_per : PerX 1 (Z1 S lamf (lv.L ^ 12)⁻¹ q Pv) := by
        intro p; unfold Z1; simp only [mul_one, cos_add_two_pi, sin_add_two_pi]
      have hdiff_per : PerX (1 : ℝ) (fun p => Zp s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p) :=
        PerX_sub (hZp_per s hs) (PerX_smul _ (by simpa using hZ1_per))
      have hdiff_cont : ContinuousOn (fun p => Zp s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
          ((univ : Set ℝ) ×ˢ S.P.E) :=
        hZp_cont.sub (continuousOn_const.mul hZ1_cm.1.continuousOn)
      have hcm_diff := hSob 1 (fun p => Zp s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
        (lv.r lamf s / lv.L ^ 10) le_rfl (by positivity) (by simpa using hdiff_per) hdiff_cont
        (by simpa using hZp_late s hs_J)
      have hcm_z1 : CmLe S.P (m + 2) (fun p => lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
          (lv.r lamf s * max 1 C_z1) := by
        have := CmLe_smul hP (c := lv.r lamf s) hZ1_cm
        rwa [abs_of_nonneg hr_nn] at this
      have hcm_sum := CmLe_add hP hcm_diff hcm_z1
      have hcm_Zp0 : CmLe S.P (m + 2) (Zp s) (C_sob * (lv.r lamf s / lv.L ^ 10) + lv.r lamf s * max 1 C_z1) :=
        CmLe_congr (fun p _ => by ring) hcm_sum
      refine CmLe_mono_C ?_ hcm_Zp0
      have h1 : lv.r lamf s / lv.L ^ 10 ≤ lv.r lamf s := div_le_self hr_nn (one_le_pow₀ hL1)
      dsimp only [M_p0]; nlinarith
    · have hr_le : lv.r lamf s ≤ 1 / lv.L ^ 22 := by
        unfold Level.r
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hh_pos.le hs.2)
      have hlam_s_J : max 1 (cf.lam s) ≤ lamJ_max := max_le hlamJ_ge1 (hlamJ s hs_J)
      have hL_le22 : lv.L ≤ lv.L ^ 22 := le_self_pow₀ hL1 (by norm_num)
      calc (max 1 (cf.lam s)) ^ (m + 2) * (M_p0 * lv.r lamf s)
          ≤ lamJ_max ^ (m + 2) * (M_p0 * (1 / lv.L ^ 22)) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hlam_s_J _)
              (mul_le_mul_of_nonneg_left hr_le hMp0_pos.le) (by positivity) (by positivity)
        _ = (M_p0 * lamJ_max ^ (m + 2)) / lv.L ^ 22 := by ring
        _ ≤ (M_p0 * lamJ_max ^ (m + 2)) / lv.L :=
            div_le_div_of_nonneg_left (by positivity) hLpos hL_le22
        _ ≤ ε_vel := (div_le_iff₀ hLpos).mpr (by have := (div_le_iff₀ hε_vel_pos).1 hL_L22; linarith)

/-- Step B: Pointwise `PerX o.N` and `CmLe S.P m` bound on `RefData.res` at a single time `s ∈ [s₀, 0]`.
All large-exponent `Level` scales are abstracted into clean scalar bounds so this compiles quickly and shallowly. -/
private lemma ref_residual_pointwise_cm (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (m : ℕ)
    {N : ℕ} {d s0 s lam Bhat δb δp B_slow B_psi_raw B_psi_tot Q_big
      C_cf C_cfs C_sm C_cvf C_cr C_fl K_inv C_B inv_d Q_lam Q_lam2 Q_B : ℝ}
    {cf : Coeffs} {Φ Ψ : ℝ → ℝ × ℝ → ℝ × ℝ} {Zb Zp : ℝ → ℝ × ℝ → ℝ}
    (hs0_neg : s0 < 0) (hs : s ∈ Icc s0 0) (hcf_s0 : cf.s0 = s0)
    (hlam_eq : cf.lam s = lam) (hBhat_eq : cf.Bhat s = Bhat)
    (hlam_pos : 0 < lam) (_hd_pos : 0 < d) (hinv_d_nn : 0 ≤ inv_d)
    (hδb_nn : 0 ≤ δb) (hδb_le1 : δb ≤ 1) (hδp_nn : 0 ≤ δp) (hδp_le1 : δp ≤ 1)
    (_hBslow_nn : 0 ≤ B_slow) (hBpsi_nn : 0 ≤ B_psi_raw) (_hQbig_nn : 0 ≤ Q_big)
    (hCcf : 0 < C_cf) (hCcfs : 0 < C_cfs) (hCsm : 0 < C_sm) (hCcvf : 0 < C_cvf)
    (hCcr : 0 < C_cr) (hCfl : 0 < C_fl) (hKinv : 0 < K_inv) (hCB : 0 < C_B)
    (hQlam_ge1 : 1 ≤ Q_lam) (hQlam2_nn : 0 ≤ Q_lam2) (_hQB_nn : 0 ≤ Q_B)
    (hlam_le : lam ≤ Q_lam) (hBhat_le : |Bhat| ≤ C_B * Q_B)
    (hBpsi_le : Q_lam * B_psi_raw ≤ B_psi_tot)
    -- Abstract dominance into `Q_big`:
    (hDom_bp : Q_lam * δb * δp ≤ Q_big)
    (hDom_Bbp : Q_lam * Q_B * δb * δp ≤ Q_big)
    (hDom_lam2_bp : Q_lam * Q_lam2 * δb * δp ≤ Q_big)
    (hDom_lam_invd : Q_lam * Q_lam2 * inv_d * δp ≤ Q_big)
    (hDom_invd : Q_lam * inv_d * δp ≤ Q_big)
    -- Periodicity & `C^1` regularity:
    (hZb_per_all : ∀ σ ∈ Icc s0 0, PerX (N : ℝ) (Zb σ))
    (hZp_per_all : ∀ σ ∈ Icc s0 0, PerX (N : ℝ) (Zp σ))
    (hΦ_per : PerX (N : ℝ) (Φ s)) (hΨ_per : PerX (N : ℝ) (Ψ s))
    (hZb_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Zb a.1 a.2) (Icc s0 0 ×ˢ (univ ×ˢ P.E)))
    (hZp_sol : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      HasDerivWithinAt (fun σ => Zp σ q) (graphF ϱ none P lam Bhat (fun _ => 0) (Zp s) q) (Icc s0 0) s)
    -- Input `CmLe` bounds:
    (hZb_cm : CmLe P (m + 2) (Zb s) δb)
    (hZp_cm : CmLe P (m + 2) (Zp s) δp)
    (hΦ_cm : FieldCmLe (m + 1) (Φ s) δb)
    (hΨ_cm : FieldCmLe m (Ψ s) B_psi_raw)
    (hSlow_late : CmLe P m (fun p => derivWithin (fun σ => Zb σ p) (Icc s0 0) s -
      graphF ϱ (some d) P lam Bhat (Φ s) (Zb s) p) B_slow)
    -- Composition & velocity bounds at this `s`:
    (hComp : ∀ (F : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → ℝ) (BF BZ : ℝ), 0 ≤ BF → 0 ≤ BZ →
      FieldCmLe m F BF → CmLe P m Z BZ → CmLe2 P m (fun q => F (q.1, q.2 + Z q)) (C_cf * BF * (1 + BZ) ^ m))
    (hCompSub : ∀ (F : ℝ × ℝ → ℝ × ℝ) (Z₁ Z₂ : ℝ × ℝ → ℝ) (BF B₁ B₂ : ℝ), 0 ≤ BF → 0 ≤ B₁ → 0 ≤ B₂ →
      FieldCmLe (m + 1) F BF → CmLe P m Z₁ B₁ → CmLe P m Z₂ B₂ →
      CmLe2 P m (fun q => F (q.1, q.2 + Z₁ q + Z₂ q) - F (q.1, q.2 + Z₁ q)) (C_cfs * BF * (1 + B₁ + B₂) ^ m * B₂))
    (hUcross_cm : CmLe2 P m (fun p =>
      graphVel ϱ (some d) P lam (fun a => Zb s a + Zp s a) p -
      graphVel ϱ (some d) P lam (Zb s) p -
      graphVel ϱ (some d) P lam (Zp s) p +
      graphVel ϱ (some d) P lam (fun _ => 0) p) (C_cr * K_inv * Q_lam2 * δb * δp))
    (hUcutp_cm : CmLe2 P m (fun p =>
      (graphVel ϱ (some d) P lam (Zp s) p - graphVel ϱ (some d) P lam (fun _ => 0) p) -
      (graphVel ϱ none P lam (Zp s) p - graphVel ϱ none P lam (fun _ => 0) p))
      (C_cvf * K_inv * Q_lam2 * δp * inv_d))
    (hUpd_cm : CmLe2 P m (fun p =>
      graphVel ϱ (some d) P lam (Zp s) p - graphVel ϱ (some d) P lam (fun _ => 0) p)
      (C_sm * K_inv * Q_lam2 * δp))
    (hUbd_cm : CmLe2 P m (fun p =>
      graphVel ϱ (some d) P lam (Zb s) p - graphVel ϱ (some d) P lam (fun _ => 0) p)
      (C_sm * K_inv * Q_lam2 * δb))
    (hUflat_cm : CmLe2 P m (fun p =>
      graphVel ϱ (some d) P lam (fun _ => 0) p - graphVel ϱ none P lam (fun _ => 0) p)
      (C_fl * inv_d)) :
    let K_mul : ℝ := (2 : ℝ) ^ m
    let K_psi : ℝ := C_cf * (3 : ℝ) ^ m + K_mul * C_cf * (3 : ℝ) ^ m
    let K_comb : ℝ :=
      C_cfs * (3 : ℝ) ^ m + K_mul * C_cfs * (3 : ℝ) ^ m + K_mul * C_cf * (3 : ℝ) ^ m +
      2 * K_mul * C_B + C_cr * K_inv + C_cvf * K_inv +
      K_mul * (C_cr * K_inv + C_sm * K_inv) +
      K_mul * (C_cr * K_inv + C_sm * K_inv + C_cvf * K_inv + C_fl)
    let Rfn : ℝ × ℝ → ℝ :=
      RefData.res ϱ (some d) P ⟨cf, fun σ p => Φ σ p + Ψ σ p, fun σ p => Zb σ p + Zp σ p⟩ s
    PerX (N : ℝ) Rfn ∧ CmLe P m Rfn (B_slow + 2 * K_psi * B_psi_tot + K_comb * Q_big) := by
  intro K_mul K_psi K_comb Rfn
  have hQlam_pos : 0 < Q_lam := by linarith
  have hBpsi_raw_le : B_psi_raw ≤ B_psi_tot :=
    (le_mul_of_one_le_left hBpsi_nn hQlam_ge1).trans hBpsi_le
  have hbp_le : δb * δp ≤ Q_big := by
    have h1 : δb * δp ≤ Q_lam * δb * δp := by
      have := mul_le_mul_of_nonneg_right hQlam_ge1 (mul_nonneg hδb_nn hδp_nn); linarith
    exact h1.trans hDom_bp
  have hlam2_bp_le : Q_lam2 * δb * δp ≤ Q_big := by
    have h1 : Q_lam2 * δb * δp ≤ Q_lam * Q_lam2 * δb * δp := by
      have := mul_le_mul_of_nonneg_right hQlam_ge1 (mul_nonneg (mul_nonneg hQlam2_nn hδb_nn) hδp_nn); linarith
    exact h1.trans hDom_lam2_bp
  have hlam2_invd_le : Q_lam2 * δp * inv_d ≤ Q_big := by
    have h1 : Q_lam2 * δp * inv_d ≤ Q_lam * Q_lam2 * inv_d * δp := by
      have := mul_le_mul_of_nonneg_right hQlam_ge1 (mul_nonneg (mul_nonneg hQlam2_nn hδp_nn) hinv_d_nn); linarith
    exact h1.trans hDom_lam_invd
  let Ztot : ℝ → ℝ × ℝ → ℝ := fun σ p => Zb σ p + Zp σ p
  let Φtot : ℝ → ℝ × ℝ → ℝ × ℝ := fun σ p => Φ σ p + Ψ σ p
  -- Periodicity of `Rfn`
  have hZtot_per : PerX (N : ℝ) (Ztot s) := PerX_add (hZb_per_all s hs) (hZp_per_all s hs)
  have hΦtot_per : PerX (N : ℝ) (Φtot s) := PerX_add_vec hΦ_per hΨ_per
  have hRfn_per : PerX (N : ℝ) Rfn := by
    intro q
    change graphF ϱ (some d) P (cf.lam s) (cf.Bhat s) (Φtot s) (Ztot s) (q.1 + 2 * π * N, q.2) -
        derivWithin (fun σ => Ztot σ (q.1 + 2 * π * N, q.2)) (Icc cf.s0 0) s =
      graphF ϱ (some d) P (cf.lam s) (cf.Bhat s) (Φtot s) (Ztot s) q -
        derivWithin (fun σ => Ztot σ q) (Icc cf.s0 0) s
    rw [hcf_s0, hlam_eq, hBhat_eq]
    congr 1
    · unfold graphF graphRHS graphC graphA
      have hv := PerX_graphVel (ϱ := ϱ) (k := some d) (P := P) hlam_pos hZtot_per q
      have hdx := PerX_dx hZtot_per q
      dsimp only [graphVel] at hv
      dsimp only [dx] at hdx
      dsimp only
      rw [hv, hZtot_per q, hΦtot_per (q.1, q.2 + Ztot s q), hdx]
    · exact derivWithin_congr (fun σ hσ => PerX_add (hZb_per_all σ hσ) (hZp_per_all σ hσ) q) (hZtot_per q)
  -- `CmLe` ingredients at order `m`
  have hZb_cm_m : CmLe P m (Zb s) δb := CmLe_mono_m (by omega) hZb_cm
  have hZp_cm_m : CmLe P m (Zp s) δp := CmLe_mono_m (by omega) hZp_cm
  have hZtot_cm_m : CmLe P m (Ztot s) (δb + δp) := CmLe_add hP hZb_cm_m hZp_cm_m
  have hdx_b : CmLe P m (fun q => deriv (fun x => Zb s (x, q.2)) q.1) δb :=
    CmLe_dx hP (CmLe_mono_m (by omega) hZb_cm)
  have hdx_p : CmLe P m (fun q => deriv (fun x => Zp s (x, q.2)) q.1) δp :=
    CmLe_dx hP (CmLe_mono_m (by omega) hZp_cm)
  have hdx_tot : CmLe P m (fun q => deriv (fun x => Ztot s (x, q.2)) q.1) (δb + δp) :=
    CmLe_dx hP (CmLe_add hP (CmLe_mono_m (by omega) hZb_cm) (CmLe_mono_m (by omega) hZp_cm))
  -- Define the 6 pieces
  let R1 : ℝ × ℝ → ℝ := fun p =>
    -(derivWithin (fun σ => Zb σ p) (Icc s0 0) s - graphF ϱ (some d) P lam Bhat (Φ s) (Zb s) p)
  let R2 : ℝ × ℝ → ℝ := fun p =>
    (Ψ s (p.1, p.2 + Ztot s p)).2 - lam * (Ψ s (p.1, p.2 + Ztot s p)).1 * deriv (fun x => Ztot s (x, p.2)) p.1
  let R3 : ℝ × ℝ → ℝ := fun p =>
    ((Φ s (p.1, p.2 + Zb s p + Zp s p)).2 - (Φ s (p.1, p.2 + Zb s p)).2) -
    lam * ((Φ s (p.1, p.2 + Zb s p + Zp s p)).1 - (Φ s (p.1, p.2 + Zb s p)).1) * deriv (fun x => Zb s (x, p.2)) p.1 -
    lam * (Φ s (p.1, p.2 + Ztot s p)).1 * deriv (fun x => Zp s (x, p.2)) p.1
  let R4 : ℝ × ℝ → ℝ := fun p =>
    -(lam * Bhat) * (Zp s p * deriv (fun x => Zb s (x, p.2)) p.1 + Zb s p * deriv (fun x => Zp s (x, p.2)) p.1)
  let Ucross : ℝ × ℝ → ℝ × ℝ := fun p =>
    graphVel ϱ (some d) P lam (fun a => Zb s a + Zp s a) p - graphVel ϱ (some d) P lam (Zb s) p -
    graphVel ϱ (some d) P lam (Zp s) p + graphVel ϱ (some d) P lam (fun _ => 0) p
  let Ucutp : ℝ × ℝ → ℝ × ℝ := fun p =>
    (graphVel ϱ (some d) P lam (Zp s) p - graphVel ϱ (some d) P lam (fun _ => 0) p) -
    (graphVel ϱ none P lam (Zp s) p - graphVel ϱ none P lam (fun _ => 0) p)
  let Upd : ℝ × ℝ → ℝ × ℝ := fun p =>
    graphVel ϱ (some d) P lam (Zp s) p - graphVel ϱ (some d) P lam (fun _ => 0) p
  let Ubd : ℝ × ℝ → ℝ × ℝ := fun p =>
    graphVel ϱ (some d) P lam (Zb s) p - graphVel ϱ (some d) P lam (fun _ => 0) p
  let Uflat : ℝ × ℝ → ℝ × ℝ := fun p =>
    graphVel ϱ (some d) P lam (fun _ => 0) p - graphVel ϱ none P lam (fun _ => 0) p
  let R5 : ℝ × ℝ → ℝ := fun p => (Ucross p).2 + (Ucutp p).2
  let R6 : ℝ × ℝ → ℝ := fun p =>
    -lam * (((Ucross p).1 + (Upd p).1) * deriv (fun x => Zb s (x, p.2)) p.1 +
      ((Ucross p).1 + (Ubd p).1 + (Ucutp p).1 + (Uflat p).1) * deriv (fun x => Zp s (x, p.2)) p.1)
  -- Pointwise decomposition
  have hRfn_decomp : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, Rfn p = R1 p + R2 p + R3 p + R4 p + R5 p + R6 p := by
    intro p hp
    have huniq : UniqueDiffWithinAt ℝ (Icc s0 0) s := uniqueDiffOn_Icc hs0_neg s hs
    have hZb_diff : DifferentiableWithinAt ℝ (fun σ => Zb σ p) (Icc s0 0) s := by
      have hcomp : ContDiffOn ℝ 1 (fun σ => Zb σ p) (Icc s0 0) :=
        hZb_c1.comp (contDiffOn_id.prodMk contDiffOn_const) (fun σ hσ => ⟨hσ, hp⟩)
      exact hcomp.differentiableOn (by simp) s hs
    have hZp_has := hZp_sol p hp.2
    have hdt : derivWithin (fun σ => Ztot σ p) (Icc s0 0) s =
        derivWithin (fun σ => Zb σ p) (Icc s0 0) s + graphF ϱ none P lam Bhat (fun _ => 0) (Zp s) p := by
      have hadd := derivWithin_add hZb_diff hZp_has.differentiableWithinAt
      change derivWithin ((fun σ => Zb σ p) + fun σ => Zp σ p) (Icc s0 0) s = _
      rw [hadd, hZp_has.derivWithin huniq]
    have hdx_b_diff : DifferentiableAt ℝ (fun x => Zb s (x, p.2)) p.1 := by
      have h1 : ContDiffOn ℝ 1 (fun x => Zb s (x, p.2)) univ :=
        (hZb_cm.1.of_le (by exact_mod_cast (show 1 ≤ m + 2 by omega))).comp
          (contDiffOn_id.prodMk contDiffOn_const) (fun _ _ => ⟨trivial, hp.2⟩)
      exact (h1.contDiffAt (by simp)).differentiableAt (by simp)
    have hdx_p_diff : DifferentiableAt ℝ (fun x => Zp s (x, p.2)) p.1 := by
      have h1 : ContDiffOn ℝ 1 (fun x => Zp s (x, p.2)) univ :=
        (hZp_cm.1.of_le (by exact_mod_cast (show 1 ≤ m + 2 by omega))).comp
          (contDiffOn_id.prodMk contDiffOn_const) (fun _ _ => ⟨trivial, hp.2⟩)
      exact (h1.contDiffAt (by simp)).differentiableAt (by simp)
    have hdx_add : deriv (fun x => Ztot s (x, p.2)) p.1 =
        deriv (fun x => Zb s (x, p.2)) p.1 + deriv (fun x => Zp s (x, p.2)) p.1 :=
      deriv_add hdx_b_diff hdx_p_diff
    have hu0_snd : (graphVel ϱ none P lam (fun _ => 0) p).2 = 0 := by
      rw [graphVel_none_zero_eq ϱ hP lam p]
    change graphF ϱ (some d) P (cf.lam s) (cf.Bhat s) (Φtot s) (Ztot s) p -
      derivWithin (fun σ => Ztot σ p) (Icc cf.s0 0) s = _
    rw [hcf_s0, hlam_eq, hBhat_eq, hdt]
    have hadd_assoc : p.2 + (Zb s p + Zp s p) = p.2 + Zb s p + Zp s p := by ring
    have hgf_tot : graphF ϱ (some d) P lam Bhat (Φtot s) (Ztot s) p =
        ((graphVel ϱ (some d) P lam (fun a => Zb s a + Zp s a) p).2 +
          ((Φ s (p.1, p.2 + Zb s p + Zp s p)).2 + (Ψ s (p.1, p.2 + Zb s p + Zp s p)).2)) -
        lam * ((graphVel ϱ (some d) P lam (fun a => Zb s a + Zp s a) p).1 +
          Bhat * (p.2 + Zb s p + Zp s p) +
          ((Φ s (p.1, p.2 + Zb s p + Zp s p)).1 + (Ψ s (p.1, p.2 + Zb s p + Zp s p)).1)) *
          (deriv (fun x => Zb s (x, p.2)) p.1 + deriv (fun x => Zp s (x, p.2)) p.1) := by
      dsimp only [graphF, graphRHS, graphC, graphA, Φtot, Ztot, graphVel]
      rw [← hdx_add, hadd_assoc]; rfl
    have hgf_b : graphF ϱ (some d) P lam Bhat (Φ s) (Zb s) p =
        ((graphVel ϱ (some d) P lam (Zb s) p).2 + (Φ s (p.1, p.2 + Zb s p)).2) -
        lam * ((graphVel ϱ (some d) P lam (Zb s) p).1 + Bhat * (p.2 + Zb s p) +
          (Φ s (p.1, p.2 + Zb s p)).1) * deriv (fun x => Zb s (x, p.2)) p.1 := rfl
    have hgf_p : graphF ϱ none P lam Bhat (fun _ => 0) (Zp s) p =
        ((graphVel ϱ none P lam (Zp s) p).2 + 0) -
        lam * ((graphVel ϱ none P lam (Zp s) p).1 + Bhat * (p.2 + Zp s p) + 0) *
          deriv (fun x => Zp s (x, p.2)) p.1 := rfl
    rw [hgf_tot, hgf_p]
    dsimp only [R1, R2, R3, R4, R5, R6, Ucross, Ucutp, Upd, Ubd, Uflat, Ztot]
    rw [hgf_b, hdx_add, hadd_assoc]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, hu0_snd]
    exact graphF_decomp_alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  -- Bound R1..R6
  have hR1_cm : CmLe P m R1 B_slow := CmLe_neg hP hSlow_late
  have h1bp_le3 : (1 + (δb + δp)) ^ m ≤ (3 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
  have hR2_cm : CmLe P m R2 (2 * K_psi * B_psi_tot) := by
    have hΨc := hComp (Ψ s) (Ztot s) B_psi_raw (δb + δp) hBpsi_nn (by positivity) hΨ_cm hZtot_cm_m
    have hle1 : C_cf * B_psi_raw * (1 + (δb + δp)) ^ m ≤ C_cf * (3 : ℝ) ^ m * B_psi_raw := by
      have := mul_le_mul_of_nonneg_left h1bp_le3 (mul_nonneg hCcf.le hBpsi_nn); linarith
    have hc1 := CmLe_mono_C hle1 hΨc.1
    have hc2 := CmLe_mono_C hle1 hΨc.2
    have hsub := CmLe_sub hP hc2 (CmLe_mul hP (CmLe_smul hP (c := lam) hc1)
      (CmLe_mono_C (by linarith : δb + δp ≤ 2) hdx_tot))
    refine CmLe_mono_C ?_ hsub
    rw [abs_of_pos hlam_pos]
    have ht1 : C_cf * (3 : ℝ) ^ m * B_psi_raw ≤ C_cf * (3 : ℝ) ^ m * B_psi_tot :=
      mul_le_mul_of_nonneg_left hBpsi_raw_le (by positivity)
    have ht2 : K_mul * (lam * (C_cf * (3 : ℝ) ^ m * B_psi_raw)) * 2 ≤
        2 * (K_mul * C_cf * (3 : ℝ) ^ m) * B_psi_tot := by
      have h1 : lam * B_psi_raw ≤ B_psi_tot := (mul_le_mul_of_nonneg_right hlam_le hBpsi_nn).trans hBpsi_le
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * K_mul * C_cf * (3 : ℝ) ^ m by positivity)
      dsimp only [K_mul] at h2 ⊢; linarith
    have hpos : 0 ≤ C_cf * (3 : ℝ) ^ m * B_psi_tot := mul_nonneg (by positivity) (hBpsi_nn.trans hBpsi_raw_le)
    dsimp only [K_psi, K_mul] at ht1 ht2 ⊢; linarith
  have hR3_cm : CmLe P m R3 ((C_cfs * (3 : ℝ) ^ m + K_mul * C_cfs * (3 : ℝ) ^ m + K_mul * C_cf * (3 : ℝ) ^ m) * Q_big) := by
    have hΦsub := hCompSub (Φ s) (Zb s) (Zp s) δb δb δp hδb_nn hδb_nn hδp_nn hΦ_cm hZb_cm_m hZp_cm_m
    have hle_sub : C_cfs * δb * (1 + δb + δp) ^ m * δp ≤ C_cfs * (3 : ℝ) ^ m * (δb * δp) := by
      have h3 : (1 + δb + δp) ^ m ≤ (3 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
      have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ C_cfs * δb * δp by positivity); linarith
    have hs1 := CmLe_mono_C hle_sub hΦsub.1
    have hs2 := CmLe_mono_C hle_sub hΦsub.2
    have hΦc := hComp (Φ s) (Ztot s) δb (δb + δp) hδb_nn (by positivity) (FieldCmLe_mono_m (by omega) hΦ_cm) hZtot_cm_m
    have hc1 : CmLe P m (fun p => (Φ s (p.1, p.2 + Ztot s p)).1) (C_cf * (3 : ℝ) ^ m * δb) := by
      refine CmLe_mono_C ?_ hΦc.1
      have := mul_le_mul_of_nonneg_left h1bp_le3 (mul_nonneg hCcf.le hδb_nn); linarith
    have ht1 : CmLe P m (fun p => (Φ s (p.1, p.2 + Zb s p + Zp s p)).2 - (Φ s (p.1, p.2 + Zb s p)).2)
        (C_cfs * (3 : ℝ) ^ m * Q_big) :=
      CmLe_mono_C (mul_le_mul_of_nonneg_left hbp_le (by positivity)) hs2
    have ht2 : CmLe P m (fun p => lam * ((Φ s (p.1, p.2 + Zb s p + Zp s p)).1 - (Φ s (p.1, p.2 + Zb s p)).1) *
        deriv (fun x => Zb s (x, p.2)) p.1) (K_mul * C_cfs * (3 : ℝ) ^ m * Q_big) := by
      refine CmLe_mono_C ?_ (CmLe_mul hP (CmLe_smul hP (c := lam) hs1) hdx_b)
      rw [abs_of_pos hlam_pos]
      have h1 : lam * (δb * δp) * δb ≤ Q_big := by
        calc lam * (δb * δp) * δb ≤ Q_lam * (δb * δp) * 1 := by gcongr
          _ = Q_lam * δb * δp := by ring
          _ ≤ Q_big := hDom_bp
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ K_mul * C_cfs * (3 : ℝ) ^ m by positivity)
      dsimp only [K_mul] at h2 ⊢; linarith
    have ht3 : CmLe P m (fun p => lam * (Φ s (p.1, p.2 + Ztot s p)).1 * deriv (fun x => Zp s (x, p.2)) p.1)
        (K_mul * C_cf * (3 : ℝ) ^ m * Q_big) := by
      refine CmLe_mono_C ?_ (CmLe_mul hP (CmLe_smul hP (c := lam) hc1) hdx_p)
      rw [abs_of_pos hlam_pos]
      have h1 : lam * δb * δp ≤ Q_big := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlam_le hδb_nn) hδp_nn).trans hDom_bp
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ K_mul * C_cf * (3 : ℝ) ^ m by positivity)
      dsimp only [K_mul] at h2 ⊢; linarith
    exact CmLe_mono_C (le_of_eq (by ring)) (CmLe_sub hP (CmLe_sub hP ht1 ht2) ht3)
  have hR4_cm : CmLe P m R4 ((2 * K_mul * C_B) * Q_big) := by
    have h0 := CmLe_smul hP (c := -(lam * Bhat)) (CmLe_add hP (CmLe_mul hP hZp_cm_m hdx_b) (CmLe_mul hP hZb_cm_m hdx_p))
    refine CmLe_mono_C ?_ h0
    rw [abs_neg, abs_mul, abs_of_pos hlam_pos]
    have h1 : lam * |Bhat| * δb * δp ≤ C_B * Q_big := by
      calc lam * |Bhat| * δb * δp ≤ Q_lam * (C_B * Q_B) * δb * δp := by gcongr
        _ = C_B * (Q_lam * Q_B * δb * δp) := by ring
        _ ≤ C_B * Q_big := mul_le_mul_of_nonneg_left hDom_Bbp hCB.le
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * K_mul by positivity)
    dsimp only [K_mul] at h2 ⊢; linarith
  have hR5_cm : CmLe P m R5 ((C_cr * K_inv + C_cvf * K_inv) * Q_big) := by
    have h1 : CmLe P m (fun p => (Ucross p).2) (C_cr * K_inv * Q_big) :=
      CmLe_mono_C (by have := mul_le_mul_of_nonneg_left hlam2_bp_le (mul_nonneg hCcr.le hKinv.le); linarith) hUcross_cm.2
    have h2 : CmLe P m (fun p => (Ucutp p).2) (C_cvf * K_inv * Q_big) :=
      CmLe_mono_C (by have := mul_le_mul_of_nonneg_left hlam2_invd_le (mul_nonneg hCcvf.le hKinv.le); linarith) hUcutp_cm.2
    exact CmLe_mono_C (le_of_eq (by ring)) (CmLe_add hP h1 h2)
  have hR6_cm : CmLe P m R6 ((K_mul * (C_cr * K_inv + C_sm * K_inv) +
      K_mul * (C_cr * K_inv + C_sm * K_inv + C_cvf * K_inv + C_fl)) * Q_big) := by
    have hs1 : CmLe P m (fun p => lam * (((Ucross p).1 + (Upd p).1) * deriv (fun x => Zb s (x, p.2)) p.1))
        (K_mul * (C_cr * K_inv + C_sm * K_inv) * Q_big) := by
      refine CmLe_mono_C ?_ (CmLe_smul hP (c := lam) (CmLe_mul hP (CmLe_add hP hUcross_cm.1 hUpd_cm.1) hdx_b))
      rw [abs_of_pos hlam_pos]
      have h1 : lam * (Q_lam2 * δb * δp) * δb ≤ Q_big :=
        (show lam * (Q_lam2 * δb * δp) * δb ≤ Q_lam * Q_lam2 * δb * δp * 1 by
          have : lam * (Q_lam2 * δb * δp) * δb ≤ Q_lam * (Q_lam2 * δb * δp) * 1 := by gcongr
          linarith).trans (by rw [mul_one]; exact hDom_lam2_bp)
      have h2 : lam * (Q_lam2 * δp) * δb ≤ Q_big :=
        (show lam * (Q_lam2 * δp) * δb ≤ Q_lam * Q_lam2 * δb * δp by
          have : lam * (Q_lam2 * δp) * δb ≤ Q_lam * (Q_lam2 * δp) * δb := by gcongr
          linarith).trans hDom_lam2_bp
      have h1' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ K_mul * (C_cr * K_inv) by positivity)
      have h2' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ K_mul * (C_sm * K_inv) by positivity)
      dsimp only [K_mul] at h1' h2' ⊢; linarith
    have hs2 : CmLe P m (fun p => lam * (((Ucross p).1 + (Ubd p).1 + (Ucutp p).1 + (Uflat p).1) *
        deriv (fun x => Zp s (x, p.2)) p.1))
        (K_mul * (C_cr * K_inv + C_sm * K_inv + C_cvf * K_inv + C_fl) * Q_big) := by
      refine CmLe_mono_C ?_ (CmLe_smul hP (c := lam)
        (CmLe_mul hP (CmLe_add hP (CmLe_add hP (CmLe_add hP hUcross_cm.1 hUbd_cm.1) hUcutp_cm.1) hUflat_cm.1) hdx_p))
      rw [abs_of_pos hlam_pos]
      have h1 : lam * (Q_lam2 * δb * δp) * δp ≤ Q_big :=
        (show lam * (Q_lam2 * δb * δp) * δp ≤ Q_lam * (Q_lam2 * δb * δp) * 1 by gcongr).trans
          (by rw [mul_one]; linarith)
      have h2 : lam * (Q_lam2 * δb) * δp ≤ Q_big :=
        (show lam * (Q_lam2 * δb) * δp ≤ Q_lam * (Q_lam2 * δb) * δp by gcongr).trans (by linarith)
      have h3 : lam * (Q_lam2 * δp * inv_d) * δp ≤ Q_big :=
        (show lam * (Q_lam2 * δp * inv_d) * δp ≤ Q_lam * (Q_lam2 * δp * inv_d) * 1 by gcongr).trans
          (by rw [mul_one]; linarith)
      have h4 : lam * inv_d * δp ≤ Q_big :=
        (show lam * inv_d * δp ≤ Q_lam * inv_d * δp by gcongr).trans hDom_invd
      have h1' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ K_mul * (C_cr * K_inv) by positivity)
      have h2' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ K_mul * (C_sm * K_inv) by positivity)
      have h3' := mul_le_mul_of_nonneg_left h3 (show 0 ≤ K_mul * (C_cvf * K_inv) by positivity)
      have h4' := mul_le_mul_of_nonneg_left h4 (show 0 ≤ K_mul * C_fl by positivity)
      dsimp only [K_mul] at h1' h2' h3' h4' ⊢; linarith
    refine CmLe_congr (fun p _ => by dsimp only [R6]; ring)
      (CmLe_mono_C (le_of_eq (by ring)) (CmLe_neg hP (CmLe_add hP hs1 hs2)))
  have hsum := CmLe_add hP (CmLe_add hP (CmLe_add hP (CmLe_add hP (CmLe_add hP hR1_cm hR2_cm) hR3_cm) hR4_cm) hR5_cm) hR6_cm
  refine ⟨hRfn_per, CmLe_congr (fun p hp => (hRfn_decomp p hp).symm) (CmLe_mono_C (le_of_eq ?_) hsum)⟩
  dsimp only [K_comb]; ring

/-- Step C: Combine the 3 pieces of `B_tot` via `HmLe_of_CmLe_N` into `HmLe o.N S.P m (Rfn s) (1 / D^{1/5} * W_*(s))`. -/
private lemma ref_residual_combine_hm {P : Profile} (hlo : 0 < P.lo) (hlt : P.lo < P.hi) (m : ℕ)
    {lv : Level} {lamf α₀ c₁ Apos K_hm K_psi K_comb M_p0 P_re s : ℝ} {N : ℕ} {f : ℝ × ℝ → ℝ}
    (hD_pos : 0 < lv.D) (hQ_ge1 : 1 ≤ lv.Q) (hW_pos : 0 < lv.Wstar lamf α₀ s)
    (hW_ge_exp : exp (-(α₀ * lv.L)) ≤ lv.Wstar lamf α₀ s)
    (hre_pos : 0 < lv.r lamf (lv.se lamf)) (hK_hm_pos : 0 < K_hm) (hK_psi_pos : 0 < K_psi)
    (hK_comb_pos : 0 < K_comb) (hMp0_pos : 0 < M_p0)
    (hN_eq : N = ⌈lv.D ^ (6 / 5 : ℝ)⌉₊) (hN_pos : (0 : ℝ) < (N : ℝ))
    (hKhm_eq : K_hm = ((m + 1 : ℝ) * √(4 * π * (P.hi - P.lo))) * 2)
    (hslow_bd : exp (α₀ * lv.L) * lv.D ^ (4 / 5 : ℝ) * exp (-lv.calM') ≤ 1 / (6 * K_hm))
    (hpsi_bd : lv.Q ^ (Apos + 3000) * lv.D ^ (4 / 5 : ℝ) ≤ 1 / (6 * K_hm * K_psi) * exp ((c₁ - α₀) * lv.L))
    (hD10_le : 6 * K_hm * K_comb * M_p0 * 100 ≤ lv.D ^ (1 / 10 : ℝ))
    (hre1_bd : lv.Q ^ (P_re + 1) * lv.r lamf (lv.se lamf) ≤ 1)
    (hper : PerX (N : ℝ) f)
    (hcm : CmLe P m f (exp (-lv.calM') + 2 * K_psi * (lv.Q ^ (Apos + 3000) * exp (-c₁ * lv.L)) +
      K_comb * (100 * lv.Q ^ P_re * (M_p0 * lv.r lamf (lv.se lamf) * lv.Wstar lamf α₀ s / lv.D ^ (9 / 10 : ℝ))))) :
    HmLe (N : ℝ) P m f (1 / lv.D ^ (1 / 5 : ℝ) * lv.Wstar lamf α₀ s) := by
  let Q_big : ℝ := 100 * lv.Q ^ P_re * (M_p0 * lv.r lamf (lv.se lamf) * lv.Wstar lamf α₀ s / lv.D ^ (9 / 10 : ℝ))
  let B_tot : ℝ := exp (-lv.calM') + 2 * K_psi * (lv.Q ^ (Apos + 3000) * exp (-c₁ * lv.L)) + K_comb * Q_big
  have hQ_pos : 0 < lv.Q := by linarith
  have hBtot_nn : 0 ≤ B_tot := by dsimp only [B_tot, Q_big]; positivity
  have hHm0 := HmLe_of_CmLe_N hlo hlt hN_pos hBtot_nn hper hcm
  have hVol_le : ((m + 1 : ℝ) * √(4 * π * (N : ℝ) * (P.hi - P.lo))) ≤ K_hm * lv.D ^ (3 / 5 : ℝ) := by
    have hsqrt_split : √(4 * π * (N : ℝ) * (P.hi - P.lo)) = √(4 * π * (P.hi - P.lo)) * √(N : ℝ) := by
      have hdiff : 0 < P.hi - P.lo := by linarith
      rw [show 4 * π * (N : ℝ) * (P.hi - P.lo) = (4 * π * (P.hi - P.lo)) * (N : ℝ) by ring,
        Real.sqrt_mul (mul_nonneg (by positivity) hdiff.le)]
    rw [hsqrt_split]
    have hmul := mul_le_mul_of_nonneg_left (sqrt_N_le_two_D_35 hN_eq)
      (show 0 ≤ (m + 1 : ℝ) * √(4 * π * (P.hi - P.lo)) by positivity)
    rw [hKhm_eq]; linarith
  have hD_prod : lv.D ^ (3 / 5 : ℝ) * lv.D ^ (1 / 5 : ℝ) = lv.D ^ (4 / 5 : ℝ) := by
    rw [← rpow_add hD_pos]; norm_num
  have hP1 : K_hm * lv.D ^ (3 / 5 : ℝ) * exp (-lv.calM') ≤ (1 / 6) * (1 / lv.D ^ (1 / 5 : ℝ)) * lv.Wstar lamf α₀ s := by
    have h2 : K_hm * lv.D ^ (4 / 5 : ℝ) * exp (α₀ * lv.L) * exp (-lv.calM') ≤ 1 / 6 := by
      have := mul_le_mul_of_nonneg_left hslow_bd hK_hm_pos.le
      have hcancel : K_hm * (1 / (6 * K_hm)) = 1 / 6 := by field_simp [hK_hm_pos.ne']
      rw [hcancel] at this; linarith
    rw [show (1 / 6 : ℝ) * (1 / lv.D ^ (1 / 5 : ℝ)) * lv.Wstar lamf α₀ s =
      (1 / 6 : ℝ) * lv.Wstar lamf α₀ s / lv.D ^ (1 / 5 : ℝ) by ring, le_div_iff₀ (by positivity)]
    calc K_hm * lv.D ^ (3 / 5 : ℝ) * exp (-lv.calM') * lv.D ^ (1 / 5 : ℝ)
        = (K_hm * lv.D ^ (4 / 5 : ℝ) * exp (-lv.calM')) * (exp (α₀ * lv.L) * exp (-(α₀ * lv.L))) := by
          rw [← exp_add, add_neg_cancel, exp_zero, mul_one, ← hD_prod]; ring
      _ ≤ (K_hm * lv.D ^ (4 / 5 : ℝ) * exp (-lv.calM')) * (exp (α₀ * lv.L) * lv.Wstar lamf α₀ s) := by gcongr
      _ = (K_hm * lv.D ^ (4 / 5 : ℝ) * exp (α₀ * lv.L) * exp (-lv.calM')) * lv.Wstar lamf α₀ s := by ring
      _ ≤ (1 / 6) * lv.Wstar lamf α₀ s := mul_le_mul_of_nonneg_right h2 hW_pos.le
  have hP2 : K_hm * lv.D ^ (3 / 5 : ℝ) * (2 * K_psi * (lv.Q ^ (Apos + 3000) * exp (-c₁ * lv.L))) ≤
      (1 / 3) * (1 / lv.D ^ (1 / 5 : ℝ)) * lv.Wstar lamf α₀ s := by
    have h2 : K_hm * (2 * K_psi) * (lv.Q ^ (Apos + 3000) * lv.D ^ (4 / 5 : ℝ)) ≤
        (1 / 3) * exp ((c₁ - α₀) * lv.L) := by
      calc K_hm * (2 * K_psi) * (lv.Q ^ (Apos + 3000) * lv.D ^ (4 / 5 : ℝ))
          ≤ K_hm * (2 * K_psi) * (1 / (6 * K_hm * K_psi) * exp ((c₁ - α₀) * lv.L)) :=
            mul_le_mul_of_nonneg_left hpsi_bd (by positivity)
        _ = (1 / 3) * exp ((c₁ - α₀) * lv.L) := by field_simp [hK_hm_pos.ne', hK_psi_pos.ne']; ring
    rw [show (1 / 3 : ℝ) * (1 / lv.D ^ (1 / 5 : ℝ)) * lv.Wstar lamf α₀ s =
      (1 / 3 : ℝ) * lv.Wstar lamf α₀ s / lv.D ^ (1 / 5 : ℝ) by ring, le_div_iff₀ (by positivity)]
    have hexp_split : exp ((c₁ - α₀) * lv.L) * exp (-c₁ * lv.L) = exp (-(α₀ * lv.L)) := by
      rw [← exp_add]; congr 1; ring
    calc K_hm * lv.D ^ (3 / 5 : ℝ) * (2 * K_psi * (lv.Q ^ (Apos + 3000) * exp (-c₁ * lv.L))) * lv.D ^ (1 / 5 : ℝ)
        = (K_hm * (2 * K_psi) * (lv.Q ^ (Apos + 3000) * lv.D ^ (4 / 5 : ℝ))) * exp (-c₁ * lv.L) := by
          rw [← hD_prod]; ring
      _ ≤ ((1 / 3) * exp ((c₁ - α₀) * lv.L)) * exp (-c₁ * lv.L) := mul_le_mul_of_nonneg_right h2 (exp_pos _).le
      _ = (1 / 3) * exp (-(α₀ * lv.L)) := by rw [mul_assoc, hexp_split]
      _ ≤ (1 / 3) * lv.Wstar lamf α₀ s := mul_le_mul_of_nonneg_left hW_ge_exp (by norm_num)
  have hP3 : K_hm * lv.D ^ (3 / 5 : ℝ) * (K_comb * Q_big) ≤
      (1 / 6) * (1 / lv.D ^ (1 / 5 : ℝ)) * lv.Wstar lamf α₀ s := by
    have hQPre_re : lv.Q ^ P_re * lv.r lamf (lv.se lamf) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith)) hre_pos.le).trans hre1_bd
    have hD_cancel : lv.D ^ (3 / 5 : ℝ) * lv.D ^ (1 / 5 : ℝ) * lv.D ^ (1 / 10 : ℝ) = lv.D ^ (9 / 10 : ℝ) := by
      rw [← rpow_add hD_pos, ← rpow_add hD_pos]; norm_num
    have hD_div : lv.D ^ (3 / 5 : ℝ) / lv.D ^ (9 / 10 : ℝ) = (1 / lv.D ^ (1 / 10 : ℝ)) * (1 / lv.D ^ (1 / 5 : ℝ)) := by
      rw [← hD_cancel]; field_simp [hD_pos.ne']
    have hcoeff : K_hm * K_comb * M_p0 * 100 / lv.D ^ (1 / 10 : ℝ) ≤ 1 / 6 := by
      rw [div_le_iff₀ (by positivity)]; linarith [hD10_le]
    have halg : K_hm * lv.D ^ (3 / 5 : ℝ) * (K_comb * Q_big) =
        (K_hm * K_comb * M_p0 * 100 / lv.D ^ (1 / 10 : ℝ)) * (lv.Q ^ P_re * lv.r lamf (lv.se lamf)) *
          ((1 / lv.D ^ (1 / 5 : ℝ)) * lv.Wstar lamf α₀ s) := by
      dsimp only [Q_big]
      have h1 : K_hm * lv.D ^ (3 / 5 : ℝ) * (K_comb * (100 * lv.Q ^ P_re * (M_p0 * lv.r lamf (lv.se lamf) * lv.Wstar lamf α₀ s / lv.D ^ (9 / 10 : ℝ)))) =
          (K_hm * K_comb * M_p0 * 100) * (lv.Q ^ P_re * lv.r lamf (lv.se lamf)) * (lv.D ^ (3 / 5 : ℝ) / lv.D ^ (9 / 10 : ℝ)) * lv.Wstar lamf α₀ s := by ring
      rw [h1, hD_div]; ring
    rw [halg]
    calc _ ≤ (1 / 6) * 1 * ((1 / lv.D ^ (1 / 5 : ℝ)) * lv.Wstar lamf α₀ s) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hcoeff hQPre_re (by positivity) (by norm_num)) (by positivity)
      _ = (1 / 6) * (1 / lv.D ^ (1 / 5 : ℝ)) * lv.Wstar lamf α₀ s := by ring
  have hHm_bd : (m + 1 : ℝ) * √(4 * π * (N : ℝ) * (P.hi - P.lo)) * B_tot ≤
      1 / lv.D ^ (1 / 5 : ℝ) * lv.Wstar lamf α₀ s := by
    calc _ ≤ (K_hm * lv.D ^ (3 / 5 : ℝ)) * B_tot := mul_le_mul_of_nonneg_right hVol_le hBtot_nn
      _ = K_hm * lv.D ^ (3 / 5 : ℝ) * exp (-lv.calM') +
          K_hm * lv.D ^ (3 / 5 : ℝ) * (2 * K_psi * (lv.Q ^ (Apos + 3000) * exp (-c₁ * lv.L))) +
          K_hm * lv.D ^ (3 / 5 : ℝ) * (K_comb * Q_big) := by dsimp only [B_tot]; ring
      _ ≤ (1 / 6) * (1 / lv.D ^ (1 / 5 : ℝ)) * lv.Wstar lamf α₀ s +
          (1 / 3) * (1 / lv.D ^ (1 / 5 : ℝ)) * lv.Wstar lamf α₀ s +
          (1 / 6) * (1 / lv.D ^ (1 / 5 : ℝ)) * lv.Wstar lamf α₀ s := add_le_add (add_le_add hP1 hP2) hP3
      _ ≤ 1 / lv.D ^ (1 / 5 : ℝ) * lv.Wstar lamf α₀ s := by
          have hnn : 0 ≤ (1 / lv.D ^ (1 / 5 : ℝ)) * lv.Wstar lamf α₀ s := by positivity
          linarith
  exact Nonlinear.HmLe_mono_C (by positivity) hHm_bd hHm0

/-- Step D: Per-time assembly at a fixed `s ∈ Icc cf.s0 0`, with `d : ℝ` and `Real.rpow` scales
abstracted so no large `npow` exponents appear in the context. -/
private lemma ref_residual_step_s (ϱ : GevreyBump) {S : Shear} (hP : S.P.IsStrip) (m : ℕ)
    {lv : Level} {d lamf α₀ c₁ A Cr C_sob C_z1 C_cf C_cfs C_sm C_cvf C_cr C_fl
      ε_sm ε_cvf ε_cr d_sm d_cvf d_cr d_fl K_inv K_hm M_p0 lamJ_max C_B K_psi K_comb P_re : ℝ}
    {q Pv : ℝ → ℝ} {cf : Coeffs} {o : SlowOut}
    {Ψ : ℝ → ℝ × ℝ → ℝ × ℝ} {Zp : ℝ → ℝ × ℝ → ℝ}
    (hL1 : 1 ≤ lv.L) (hQ_ge1 : 1 ≤ lv.Q) (hD_ge1 : 1 ≤ lv.D)
    (hα₀ : 0 < α₀) (hh_pos : 0 < lv.h lamf) (hlamC_pos : 0 < S.lamC)
    (hC_sob_pos : 0 < C_sob) (hC_cf_pos : 0 < C_cf) (hC_cfs_pos : 0 < C_cfs)
    (hC_sm_pos : 0 < C_sm) (hC_cvf_pos : 0 < C_cvf) (hC_cr_pos : 0 < C_cr) (hC_fl_pos : 0 < C_fl)
    (hε_sm_pos : 0 < ε_sm) (hε_cvf_pos : 0 < ε_cvf) (hε_cr_pos : 0 < ε_cr)
    (hK_inv_pos : 0 < K_inv) (hK_hm_pos : 0 < K_hm) (hMp0_pos : 0 < M_p0)
    (hlamJ_ge1 : 1 ≤ lamJ_max) (hCB_pos : 0 < C_B) (hK_psi_pos : 0 < K_psi) (hK_comb_pos : 0 < K_comb)
    (hK_inv_eq : K_inv = (max 1 (2 / S.lamC)) ^ (m + 1))
    (hK_hm_eq : K_hm = ((m + 1 : ℝ) * √(4 * π * (S.P.hi - S.P.lo))) * 2)
    (hMp0_eq : M_p0 = max 1 C_z1 + C_sob)
    (hCB_eq : C_B = max Cr 0 + 1)
    (hK_psi_eq : K_psi = C_cf * (3 : ℝ) ^ m + (2 : ℝ) ^ m * C_cf * (3 : ℝ) ^ m)
    (hK_comb_eq : K_comb = C_cfs * (3 : ℝ) ^ m + (2 : ℝ) ^ m * C_cfs * (3 : ℝ) ^ m +
      (2 : ℝ) ^ m * C_cf * (3 : ℝ) ^ m + 2 * (2 : ℝ) ^ m * C_B + C_cr * K_inv + C_cvf * K_inv +
      (2 : ℝ) ^ m * (C_cr * K_inv + C_sm * K_inv) +
      (2 : ℝ) ^ m * (C_cr * K_inv + C_sm * K_inv + C_cvf * K_inv + C_fl))
    (hPre_eq : P_re = 2 * max A 0 + 15000 + 9000 * ((m + 2 : ℕ) : ℝ))
    (hs0_neg : cf.s0 < 0) (hlamf_lo : S.lamC / 2 ≤ lamf)
    (hlam_bds : ∀ s ∈ Icc cf.s0 0, lamf ≤ cf.lam s ∧ cf.lam s ≤ lv.Q ^ (3000 : ℝ))
    (hBhat_bds : ∀ s ∈ Icc cf.s0 0, |cf.Bhat s| ≤ max Cr 0 * lv.Q ^ (1500 : ℝ) + 1)
    (hlamJ_bd : ∀ s ∈ Icc (lv.se lamf) 0, cf.lam s ≤ lamJ_max)
    (hd_ge1 : 1 ≤ d) (hinv_d_eq : 1 / d = 100 * lv.Q ^ (10000 : ℝ) / lv.D)
    (hd_parts : d_sm ≤ d ∧ d_cvf ≤ d ∧ d_cr ≤ d ∧ d_fl ≤ d)
    (hN_pos : (0 : ℝ) < (o.N : ℝ))
    (hdb_bd : lv.Q ^ (max A 0 + 3000 * ((m + 2 : ℕ) : ℝ)) ≤ min 1 (min ε_sm (min ε_cvf ε_cr)) * lv.D ^ (1 / 2 : ℝ))
    (hQ_ge_Mp : M_p0 / min 1 (min ε_sm (min ε_cvf ε_cr)) ≤ lv.Q)
    (hL_L22 : M_p0 * lamJ_max ^ (m + 2) / min 1 (min ε_sm (min ε_cvf ε_cr)) ≤ lv.L)
    (hre1_bd : lv.Q ^ (P_re + 1) * lv.r lamf (lv.se lamf) ≤ 1)
    (hre2_bd : lv.Q ^ (max A 0 + 3000 * ((m + 2 : ℕ) : ℝ) + 1) * lv.r lamf (lv.se lamf) ≤ 1)
    (hslow_bd : exp (α₀ * lv.L) * lv.D ^ (4 / 5 : ℝ) * exp (-lv.calM') ≤ 1 / (6 * K_hm))
    (hpsi_bd : lv.Q ^ (max A 0 + 3000) * lv.D ^ (4 / 5 : ℝ) ≤ 1 / (6 * K_hm * K_psi) * exp ((c₁ - α₀) * lv.L))
    (hD10_le : 6 * K_hm * K_comb * M_p0 * 100 ≤ lv.D ^ (1 / 10 : ℝ))
    (hSob : ∀ (N : ℕ) (f : ℝ × ℝ → ℝ) (B : ℝ), 1 ≤ N → 0 ≤ B → PerX (N : ℝ) f →
      ContinuousOn f (univ ×ˢ S.P.E) → HmLe (N : ℝ) S.P (m + 2 + 2) f B → CmLe S.P (m + 2) f (C_sob * B))
    (hZ1_cm : CmLe S.P (m + 2) (Z1 S lamf (lv.L ^ 12)⁻¹ q Pv) (max 1 C_z1))
    (hComp : ∀ (F : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → ℝ) (BF BZ : ℝ), 0 ≤ BF → 0 ≤ BZ →
      FieldCmLe m F BF → CmLe S.P m Z BZ → CmLe2 S.P m (fun q => F (q.1, q.2 + Z q)) (C_cf * BF * (1 + BZ) ^ m))
    (hCompSub : ∀ (F : ℝ × ℝ → ℝ × ℝ) (Z₁ Z₂ : ℝ × ℝ → ℝ) (BF B₁ B₂ : ℝ), 0 ≤ BF → 0 ≤ B₁ → 0 ≤ B₂ →
      FieldCmLe (m + 1) F BF → CmLe S.P m Z₁ B₁ → CmLe S.P m Z₂ B₂ →
      CmLe2 S.P m (fun q => F (q.1, q.2 + Z₁ q + Z₂ q) - F (q.1, q.2 + Z₁ q)) (C_cfs * BF * (1 + B₁ + B₂) ^ m * B₂))
    (hSmV : ∀ (N : ℝ) (k : Option ℝ) (lam : ℝ), 0 < N → KindOK d_sm k → 0 < lam →
      ∀ (Z : ℝ × ℝ → ℝ) (δ : ℝ), PerX N Z → 0 ≤ δ → (max 1 lam) ^ (m + 2) * δ ≤ ε_sm → CmLe S.P (m + 2) Z δ →
      CmLe2 S.P (m + 1) (fun q => graphVel ϱ k S.P lam Z q - graphVel ϱ k S.P lam (fun _ => 0) q)
        (C_sm * (max 1 (1 / lam)) ^ (m + 1) * (max 1 lam) ^ (m + 2) * δ))
    (hCvf : ∀ (N d' lam : ℝ), 0 < N → d_cvf ≤ d' → 0 < lam →
      ∀ (Z : ℝ × ℝ → ℝ) (δ : ℝ), PerX N Z → 0 ≤ δ → (max 1 lam) ^ (m + 2) * δ ≤ ε_cvf → CmLe S.P (m + 2) Z δ →
      CmLe2 S.P (m + 1) (fun q =>
        (graphVel ϱ (some d') S.P lam Z q - graphVel ϱ (some d') S.P lam (fun _ => 0) q) -
        (graphVel ϱ none S.P lam Z q - graphVel ϱ none S.P lam (fun _ => 0) q))
        (C_cvf * (max 1 (1 / lam)) ^ (m + 1) * (max 1 lam) ^ (m + 2) * δ / d'))
    (hCross : ∀ (d' lam : ℝ), d_cr ≤ d' → 0 < lam →
      ∀ (Zb Zp : ℝ × ℝ → ℝ) (δb δp : ℝ), 0 ≤ δb → (max 1 lam) ^ (m + 2) * δb ≤ ε_cr →
        0 ≤ δp → (max 1 lam) ^ (m + 2) * δp ≤ ε_cr → CmLe S.P (m + 2) Zb δb → CmLe S.P (m + 2) Zp δp →
        CmLe2 S.P (m + 1) (fun q =>
          graphVel ϱ (some d') S.P lam (fun a => Zb a + Zp a) q - graphVel ϱ (some d') S.P lam Zb q -
          graphVel ϱ (some d') S.P lam Zp q + graphVel ϱ (some d') S.P lam (fun _ => 0) q)
          (C_cr * (max 1 (1 / lam)) ^ (m + 1) * (max 1 lam) ^ (2 * (m + 2)) * δb * δp))
    (hFlat : ∀ (d' lam : ℝ), d_fl ≤ d' → 0 < lam →
      CmLe2 S.P m (fun q => graphVel ϱ (some d') S.P lam (fun _ => 0) q - graphVel ϱ none S.P lam (fun _ => 0) q) (C_fl / d'))
    (hSlow_N : o.N = ⌈lv.D ^ (6 / 5 : ℝ)⌉₊)
    (hSlow_Φ_per : ∀ s ∈ Icc cf.s0 0, PerX (o.N : ℝ) (o.Φ s))
    (hSlow_Φ_bd : ∀ s ∈ Icc cf.s0 0, FieldCmLe (m + 4) (o.Φ s) (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)))
    (hSlow_Zb_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => o.Zb a.1 a.2) (Icc cf.s0 0 ×ˢ (univ ×ˢ S.P.E)))
    (hSlow_Zb_per : ∀ s ∈ Icc cf.s0 0, PerX (o.N : ℝ) (o.Zb s))
    (hSlow_Zb_bd : ∀ s ∈ Icc cf.s0 0, CmLe S.P (m + 4) (o.Zb s) (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)))
    (hSlow_late : ∀ s ∈ Icc cf.s0 0, CmLe S.P (m + 4) (fun p => derivWithin (fun σ => o.Zb σ p) (Icc cf.s0 0) s -
      graphF ϱ (some d) S.P (cf.lam s) (cf.Bhat s) (o.Φ s) (o.Zb s) p) (exp (-lv.calM')))
    (hPsi_per : ∀ s ∈ Icc cf.s0 0, PerX o.N (Ψ s))
    (hPsi_bd : ∀ s ∈ Icc cf.s0 0, FieldCmLe (m + 4) (Ψ s) (lv.Q ^ A * exp (-c₁ * lv.L)))
    (hZp_per : ∀ s ∈ Icc cf.s0 0, PerX 1 (Zp s))
    (hZp_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Zp a.1 a.2) (Icc cf.s0 0 ×ˢ (univ ×ˢ S.P.E)))
    (hZp_sol : IsGraphSol ϱ none S.P (Icc cf.s0 0) cf.lam cf.Bhat (fun _ _ => 0) Zp)
    (hZp_early : WHmLe 1 S.P (m + 4) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) Zp (lv.Q ^ A * lv.r lamf (lv.se lamf)))
    (hZp_late : ∀ s ∈ Icc (lv.se lamf) 0,
      HmLe 1 S.P (m + 4) (fun p => Zp s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p) (lv.r lamf s / lv.L ^ 10))
    {s : ℝ} (hs : s ∈ Icc cf.s0 0) :
    let Rfn : ℝ × ℝ → ℝ :=
      RefData.res ϱ (some d) S.P ⟨cf, fun σ p => o.Φ σ p + Ψ σ p, fun σ p => o.Zb σ p + Zp σ p⟩ s
    PerX o.N Rfn ∧ (∃ B, CmLe S.P m Rfn B) ∧ HmLe o.N S.P m Rfn (1 / lv.D ^ (1 / 5 : ℝ) * lv.Wstar lamf α₀ s) := by
  intro Rfn
  have hd_pos : 0 < d := by linarith
  have hLpos : 0 < lv.L := by linarith
  have hQ_pos : 0 < lv.Q := by linarith
  have hD_pos : 0 < lv.D := by linarith
  have hre_pos : 0 < lv.r lamf (lv.se lamf) := by unfold Level.r; exact div_pos (exp_pos _) (pow_pos hLpos 22)
  let ε_vel : ℝ := min 1 (min ε_sm (min ε_cvf ε_cr))
  have hε_vel_pos : 0 < ε_vel := lt_min zero_lt_one (lt_min hε_sm_pos (lt_min hε_cvf_pos hε_cr_pos))
  let Apos : ℝ := max A 0
  have hQA_le : lv.Q ^ A ≤ lv.Q ^ Apos := rpow_le_rpow_of_exponent_le hQ_ge1 (le_max_left A 0)
  have hlam_s_lo : S.lamC / 2 ≤ cf.lam s := hlamf_lo.trans (hlam_bds s hs).1
  have hlam_s_pos : 0 < cf.lam s := lt_of_lt_of_le (by positivity) hlam_s_lo
  have hlam_s_hi : cf.lam s ≤ lv.Q ^ (3000 : ℝ) := (hlam_bds s hs).2
  have hmax_lam_le : max 1 (cf.lam s) ≤ lv.Q ^ (3000 : ℝ) :=
    max_le (one_le_rpow hQ_ge1 (by norm_num)) hlam_s_hi
  have hmax_inv_le : (max 1 (1 / cf.lam s)) ^ (m + 1) ≤ K_inv := by
    rw [hK_inv_eq]
    apply pow_le_pow_left₀ (by positivity)
    exact max_le (le_max_left _ _) (le_trans (one_div_le_one_div_of_le (by positivity) hlam_s_lo)
      (by rw [one_div_div]; exact le_max_right _ _))
  have hW_pos : 0 < lv.Wstar lamf α₀ s := by
    unfold Level.Wstar; split_ifs <;> [unfold Level.omega; unfold Level.Omega] <;> exact exp_pos _
  have hW_ge_exp : exp (-(α₀ * lv.L)) ≤ lv.Wstar lamf α₀ s := by
    unfold Level.Wstar
    split_ifs with hse
    · exact (lv.omega_bounds lamf α₀ s hα₀.le hLpos.le hh_pos.le hse).1
    · exact (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hα₀.le hLpos.le))).trans
        (by unfold Level.Omega; exact one_le_exp (mul_nonneg hh_pos.le (by linarith [lt_of_not_ge hse])))
  let δb : ℝ := lv.Q ^ Apos / lv.D ^ (9 / 10 : ℝ)
  have hδb_nn : 0 ≤ δb := by dsimp only [δb]; positivity
  have hZb_cm : CmLe S.P (m + 2) (o.Zb s) δb :=
    CmLe_mono_C (div_le_div_of_nonneg_right hQA_le (by positivity)) (CmLe_mono_m (by omega) (hSlow_Zb_bd s hs))
  have hΦ_cm : FieldCmLe (m + 1) (o.Φ s) δb :=
    FieldCmLe_mono_C (div_le_div_of_nonneg_right hQA_le (by positivity)) (FieldCmLe_mono_m (by omega) (hSlow_Φ_bd s hs))
  have hΨ_cm : FieldCmLe m (Ψ s) (lv.Q ^ Apos * exp (-c₁ * lv.L)) :=
    FieldCmLe_mono_C (mul_le_mul_of_nonneg_right hQA_le (exp_pos _).le) (FieldCmLe_mono_m (by omega) (hPsi_bd s hs))
  have hlam_k : ∀ k : ℕ, (max 1 (cf.lam s)) ^ k ≤ lv.Q ^ (3000 * (k : ℝ)) := fun k => by
    calc (max 1 (cf.lam s)) ^ k ≤ (lv.Q ^ (3000 : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) hmax_lam_le k
      _ = lv.Q ^ (3000 * (k : ℝ)) := by rw [← rpow_natCast (lv.Q ^ (3000 : ℝ)) k, ← rpow_mul hQ_pos.le]
  have hδb_lam_le : (max 1 (cf.lam s)) ^ (m + 2) * δb ≤ ε_vel := by
    have hQ_comb : lv.Q ^ (3000 * ((m + 2 : ℕ) : ℝ)) * lv.Q ^ Apos = lv.Q ^ (Apos + 3000 * ((m + 2 : ℕ) : ℝ)) := by
      rw [← rpow_add hQ_pos, add_comm]
    have hD_pow : lv.D ^ (1 / 2 : ℝ) ≤ lv.D ^ (9 / 10 : ℝ) := rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num)
    calc (max 1 (cf.lam s)) ^ (m + 2) * δb
        ≤ lv.Q ^ (3000 * ((m + 2 : ℕ) : ℝ)) * (lv.Q ^ Apos / lv.D ^ (9 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_right (hlam_k (m + 2)) hδb_nn
      _ = lv.Q ^ (Apos + 3000 * ((m + 2 : ℕ) : ℝ)) / lv.D ^ (9 / 10 : ℝ) := by rw [mul_div_assoc', hQ_comb]
      _ ≤ (ε_vel * lv.D ^ (1 / 2 : ℝ)) / lv.D ^ (9 / 10 : ℝ) := div_le_div_of_nonneg_right hdb_bd (by positivity)
      _ ≤ (ε_vel * lv.D ^ (9 / 10 : ℝ)) / lv.D ^ (9 / 10 : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD_pow hε_vel_pos.le) (by positivity)
      _ = ε_vel := mul_div_cancel_right₀ _ (by positivity)
  have hδb_le1 : δb ≤ 1 := by
    calc δb = 1 * δb := (one_mul _).symm
      _ ≤ (max 1 (cf.lam s)) ^ (m + 2) * δb := mul_le_mul_of_nonneg_right (one_le_pow₀ (le_max_left _ _)) hδb_nn
      _ ≤ ε_vel := hδb_lam_le
      _ ≤ 1 := min_le_left _ _
  obtain ⟨δp, hδp_nn, hδp_master, hZp_cm, hδp_lam_le⟩ :=
    ref_residual_zp_cm hP m hL1 hQ_ge1 hα₀ hh_pos hC_sob_pos hε_vel_pos hlamJ_ge1
      hSob hZ1_cm (by rwa [← hMp0_eq]) hre2_bd (by rwa [← hMp0_eq])
      (fun σ hσ => (hlam_bds σ hσ).2) hlamJ_bd hZp_per hZp_c1 hZp_early hZp_late hs
  rw [← hMp0_eq] at hδp_master
  have hδp_le1 : δp ≤ 1 := by
    calc δp = 1 * δp := (one_mul _).symm
      _ ≤ (max 1 (cf.lam s)) ^ (m + 2) * δp := mul_le_mul_of_nonneg_right (one_le_pow₀ (le_max_left _ _)) hδp_nn
      _ ≤ ε_vel := hδp_lam_le
      _ ≤ 1 := min_le_left _ _
  let Q_lam : ℝ := lv.Q ^ (3000 : ℝ)
  let Q_lam2 : ℝ := lv.Q ^ (6000 * ((m + 2 : ℕ) : ℝ))
  let Q_B : ℝ := lv.Q ^ (1500 : ℝ)
  let inv_d : ℝ := 100 * lv.Q ^ (10000 : ℝ) / lv.D
  let Q_big : ℝ := 100 * lv.Q ^ P_re * (M_p0 * lv.r lamf (lv.se lamf) * lv.Wstar lamf α₀ s / lv.D ^ (9 / 10 : ℝ))
  have hQlam_ge1 : 1 ≤ Q_lam := one_le_rpow hQ_ge1 (by norm_num)
  have hlam_p1_le : (max 1 (cf.lam s)) ^ (m + 2) ≤ Q_lam2 :=
    (hlam_k (m + 2)).trans (rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith [show (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) by positivity]))
  have hlam_p2_le : (max 1 (cf.lam s)) ^ (2 * (m + 2)) ≤ Q_lam2 := by
    have h1 := hlam_k (2 * (m + 2))
    rwa [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, show (3000 : ℝ) * 2 = 6000 by norm_num] at h1
  have hδb_eps : (max 1 (cf.lam s)) ^ (m + 2) * δb ≤ ε_sm ∧ (max 1 (cf.lam s)) ^ (m + 2) * δb ≤ ε_cr := by
    have h := hδb_lam_le; simp only [ε_vel, le_min_iff] at h; exact ⟨h.2.1, h.2.2.2⟩
  have hδp_eps : (max 1 (cf.lam s)) ^ (m + 2) * δp ≤ ε_sm ∧ (max 1 (cf.lam s)) ^ (m + 2) * δp ≤ ε_cvf ∧
      (max 1 (cf.lam s)) ^ (m + 2) * δp ≤ ε_cr := by
    have h := hδp_lam_le; simp only [ε_vel, le_min_iff] at h; exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  have hUcross_cm : CmLe2 S.P m (fun p =>
      graphVel ϱ (some d) S.P (cf.lam s) (fun a => o.Zb s a + Zp s a) p -
      graphVel ϱ (some d) S.P (cf.lam s) (o.Zb s) p -
      graphVel ϱ (some d) S.P (cf.lam s) (Zp s) p +
      graphVel ϱ (some d) S.P (cf.lam s) (fun _ => 0) p) (C_cr * K_inv * Q_lam2 * δb * δp) := by
    have h0 := hCross d (cf.lam s) hd_parts.2.2.1 hlam_s_pos (o.Zb s) (Zp s) δb δp hδb_nn hδb_eps.2 hδp_nn hδp_eps.2.2 hZb_cm hZp_cm
    have hle : C_cr * (max 1 (1 / cf.lam s)) ^ (m + 1) * (max 1 (cf.lam s)) ^ (2 * (m + 2)) * δb * δp ≤
        C_cr * K_inv * Q_lam2 * δb * δp := by gcongr
    exact ⟨CmLe_mono_C hle (CmLe_mono_m (by omega) h0.1), CmLe_mono_C hle (CmLe_mono_m (by omega) h0.2)⟩
  have hUcutp_cm : CmLe2 S.P m (fun p =>
      (graphVel ϱ (some d) S.P (cf.lam s) (Zp s) p - graphVel ϱ (some d) S.P (cf.lam s) (fun _ => 0) p) -
      (graphVel ϱ none S.P (cf.lam s) (Zp s) p - graphVel ϱ none S.P (cf.lam s) (fun _ => 0) p))
      (C_cvf * K_inv * Q_lam2 * δp * inv_d) := by
    have h0 := hCvf 1 d (cf.lam s) zero_lt_one hd_parts.2.1 hlam_s_pos (Zp s) δp (hZp_per s hs) hδp_nn hδp_eps.2.1 hZp_cm
    have hle : C_cvf * (max 1 (1 / cf.lam s)) ^ (m + 1) * (max 1 (cf.lam s)) ^ (m + 2) * δp / d ≤
        C_cvf * K_inv * Q_lam2 * δp * inv_d := by rw [div_eq_mul_one_div, hinv_d_eq]; gcongr
    exact ⟨CmLe_mono_C hle (CmLe_mono_m (by omega) h0.1), CmLe_mono_C hle (CmLe_mono_m (by omega) h0.2)⟩
  have hUpd_cm : CmLe2 S.P m (fun p =>
      graphVel ϱ (some d) S.P (cf.lam s) (Zp s) p - graphVel ϱ (some d) S.P (cf.lam s) (fun _ => 0) p)
      (C_sm * K_inv * Q_lam2 * δp) := by
    have h0 := hSmV 1 (some d) (cf.lam s) zero_lt_one hd_parts.1 hlam_s_pos (Zp s) δp (hZp_per s hs) hδp_nn hδp_eps.1 hZp_cm
    have hle : C_sm * (max 1 (1 / cf.lam s)) ^ (m + 1) * (max 1 (cf.lam s)) ^ (m + 2) * δp ≤
        C_sm * K_inv * Q_lam2 * δp := by gcongr
    exact ⟨CmLe_mono_C hle (CmLe_mono_m (by omega) h0.1), CmLe_mono_C hle (CmLe_mono_m (by omega) h0.2)⟩
  have hUbd_cm : CmLe2 S.P m (fun p =>
      graphVel ϱ (some d) S.P (cf.lam s) (o.Zb s) p - graphVel ϱ (some d) S.P (cf.lam s) (fun _ => 0) p)
      (C_sm * K_inv * Q_lam2 * δb) := by
    have h0 := hSmV (o.N : ℝ) (some d) (cf.lam s) hN_pos hd_parts.1 hlam_s_pos (o.Zb s) δb (hSlow_Zb_per s hs) hδb_nn hδb_eps.1 hZb_cm
    have hle : C_sm * (max 1 (1 / cf.lam s)) ^ (m + 1) * (max 1 (cf.lam s)) ^ (m + 2) * δb ≤
        C_sm * K_inv * Q_lam2 * δb := by gcongr
    exact ⟨CmLe_mono_C hle (CmLe_mono_m (by omega) h0.1), CmLe_mono_C hle (CmLe_mono_m (by omega) h0.2)⟩
  have hUflat_cm : CmLe2 S.P m (fun p => graphVel ϱ (some d) S.P (cf.lam s) (fun _ => 0) p -
      graphVel ϱ none S.P (cf.lam s) (fun _ => 0) p) (C_fl * inv_d) := by
    have h0 := hFlat d (cf.lam s) hd_parts.2.2.2 hlam_s_pos
    rwa [div_eq_mul_one_div, hinv_d_eq] at h0
  have hQ_db_dp : ∀ e : ℝ, e + 2 * Apos ≤ P_re → lv.Q ^ e * δb * δp ≤ Q_big := fun e he => by
    calc lv.Q ^ e * δb * δp
        ≤ lv.Q ^ e * (lv.Q ^ Apos / lv.D ^ (9 / 10 : ℝ)) *
            (M_p0 * lv.Q ^ Apos * lv.r lamf (lv.se lamf) * lv.Wstar lamf α₀ s) :=
          mul_le_mul_of_nonneg_left hδp_master (by positivity)
      _ = lv.Q ^ (e + 2 * Apos) * (M_p0 * lv.r lamf (lv.se lamf) * lv.Wstar lamf α₀ s / lv.D ^ (9 / 10 : ℝ)) := by
          rw [show lv.Q ^ (e + 2 * Apos) = lv.Q ^ e * lv.Q ^ Apos * lv.Q ^ Apos by
            rw [← rpow_add hQ_pos, ← rpow_add hQ_pos]; congr 1; ring]; ring
      _ ≤ 100 * lv.Q ^ P_re * (M_p0 * lv.r lamf (lv.se lamf) * lv.Wstar lamf α₀ s / lv.D ^ (9 / 10 : ℝ)) := by
          have h1 : lv.Q ^ (e + 2 * Apos) ≤ lv.Q ^ P_re := rpow_le_rpow_of_exponent_le hQ_ge1 he
          have h2 : lv.Q ^ P_re ≤ 100 * lv.Q ^ P_re := by linarith [rpow_pos_of_pos hQ_pos P_re]
          exact mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
  have hQ_dp_D : ∀ e : ℝ, e + Apos ≤ P_re → 100 * lv.Q ^ e * δp / lv.D ≤ Q_big := fun e he => by
    have hD910 : lv.D ^ (9 / 10 : ℝ) ≤ lv.D :=
      (rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num : (9 / 10 : ℝ) ≤ 1)).trans (le_of_eq (rpow_one _))
    calc 100 * lv.Q ^ e * δp / lv.D
        ≤ 100 * lv.Q ^ e * (M_p0 * lv.Q ^ Apos * lv.r lamf (lv.se lamf) * lv.Wstar lamf α₀ s) / lv.D ^ (9 / 10 : ℝ) := by
          refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδp_master (by positivity)) hD_pos.le).trans ?_
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hD910
      _ = 100 * lv.Q ^ (e + Apos) * (M_p0 * lv.r lamf (lv.se lamf) * lv.Wstar lamf α₀ s / lv.D ^ (9 / 10 : ℝ)) := by
          rw [rpow_add hQ_pos]; ring
      _ ≤ Q_big := by
          dsimp only [Q_big]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hQ_ge1 he) (by norm_num)) (by positivity)
  have hm2_nn : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by positivity
  have hApos_nn : 0 ≤ Apos := le_max_right A 0
  have hBhat_le_Q : |cf.Bhat s| ≤ C_B * Q_B := by
    have h1 := hBhat_bds s hs
    have hQ15_ge1 : 1 ≤ Q_B := one_le_rpow hQ_ge1 (by norm_num)
    rw [hCB_eq]; dsimp only [Q_B] at hQ15_ge1 ⊢; linarith
  have hBpsi_le : Q_lam * (lv.Q ^ Apos * exp (-c₁ * lv.L)) ≤ lv.Q ^ (Apos + 3000) * exp (-c₁ * lv.L) := by
    apply le_of_eq; dsimp only [Q_lam]; rw [← mul_assoc, ← rpow_add hQ_pos, add_comm]
  have ⟨hRfn_per, hRfn_cm⟩ := ref_residual_pointwise_cm ϱ hP m
    (N := o.N) (d := d) (s0 := cf.s0) (s := s) (lam := cf.lam s) (Bhat := cf.Bhat s)
    (δb := δb) (δp := δp) (B_slow := exp (-lv.calM')) (B_psi_raw := lv.Q ^ Apos * exp (-c₁ * lv.L))
    (B_psi_tot := lv.Q ^ (Apos + 3000) * exp (-c₁ * lv.L)) (Q_big := Q_big)
    (C_cf := C_cf) (C_cfs := C_cfs) (C_sm := C_sm) (C_cvf := C_cvf) (C_cr := C_cr) (C_fl := C_fl)
    (K_inv := K_inv) (C_B := C_B) (inv_d := inv_d) (Q_lam := Q_lam) (Q_lam2 := Q_lam2) (Q_B := Q_B)
    hs0_neg hs rfl rfl rfl hlam_s_pos hd_pos (by dsimp only [inv_d]; positivity)
    hδb_nn hδb_le1 hδp_nn hδp_le1 (exp_pos _).le (by positivity) (by dsimp only [Q_big]; positivity)
    hC_cf_pos hC_cfs_pos hC_sm_pos hC_cvf_pos hC_cr_pos hC_fl_pos hK_inv_pos hCB_pos
    hQlam_ge1 (by dsimp only [Q_lam2]; positivity) (by dsimp only [Q_B]; positivity)
    hlam_s_hi hBhat_le_Q hBpsi_le
    (hQ_db_dp 3000 (by rw [hPre_eq]; linarith))
    (by
      have heq : Q_lam * Q_B = lv.Q ^ (4500 : ℝ) := by dsimp only [Q_lam, Q_B]; rw [← rpow_add hQ_pos]; norm_num
      rw [heq]; exact hQ_db_dp 4500 (by rw [hPre_eq]; linarith))
    (by
      have heq : Q_lam * Q_lam2 = lv.Q ^ (3000 + 6000 * ((m + 2 : ℕ) : ℝ)) := by
        dsimp only [Q_lam, Q_lam2]; rw [← rpow_add hQ_pos]
      rw [heq]; exact hQ_db_dp _ (by rw [hPre_eq]; linarith))
    (by
      have heq : Q_lam * Q_lam2 * inv_d * δp = 100 * lv.Q ^ (13000 + 6000 * ((m + 2 : ℕ) : ℝ)) * δp / lv.D := by
        dsimp only [Q_lam, Q_lam2, inv_d]
        rw [show lv.Q ^ (13000 + 6000 * ((m + 2 : ℕ) : ℝ)) =
          lv.Q ^ (3000 : ℝ) * lv.Q ^ (6000 * ((m + 2 : ℕ) : ℝ)) * lv.Q ^ (10000 : ℝ) by
          rw [← rpow_add hQ_pos, ← rpow_add hQ_pos]; congr 1; ring]; ring
      rw [heq]; exact hQ_dp_D _ (by rw [hPre_eq]; linarith))
    (by
      have heq : Q_lam * inv_d * δp = 100 * lv.Q ^ (13000 : ℝ) * δp / lv.D := by
        dsimp only [Q_lam, inv_d]
        rw [show lv.Q ^ (13000 : ℝ) = lv.Q ^ (3000 : ℝ) * lv.Q ^ (10000 : ℝ) by
          rw [← rpow_add hQ_pos]; norm_num]; ring
      rw [heq]; exact hQ_dp_D 13000 (by rw [hPre_eq]; linarith))
    hSlow_Zb_per (fun σ hσ => PerX_one_to_nat (hZp_per σ hσ) o.N)
    (hSlow_Φ_per s hs) (hPsi_per s hs) hSlow_Zb_c1 (fun q hq => hZp_sol s hs q hq)
    hZb_cm hZp_cm hΦ_cm hΨ_cm (CmLe_mono_m (by omega) (hSlow_late s hs))
    hComp hCompSub hUcross_cm hUcutp_cm hUpd_cm hUbd_cm hUflat_cm
  rw [← hK_psi_eq, ← hK_comb_eq] at hRfn_cm
  exact ⟨hRfn_per, ⟨_, hRfn_cm⟩, ref_residual_combine_hm hP.lo_pos hP.lo_lt_hi m hD_pos hQ_ge1 hW_pos hW_ge_exp hre_pos
    hK_hm_pos hK_psi_pos hK_comb_pos hMp0_pos hSlow_N hN_pos hK_hm_eq
    hslow_bd hpsi_bd hD10_le hre1_bd hRfn_per hRfn_cm⟩

/-- Exact `C^m` + `H^m` + periodicity theorem for `RefData.res` (`(e:refresidual)`, `sqg.tex` l.2384–2404).
Returns both the weighted `H^m` bound (`≤ D^{-1/5}`) and `PerX o.N` + `CmLe S.P m` at every `s ∈ [s₀, 0]`
(so `FullGraph.lean` also obtains `Src.per` and `Src.cont` directly). -/
theorem ref_residual_full (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (τ cr Cr α₀ c₁ : ℝ) (hcr : 0 < cr) (hα₀ : 0 < α₀) (hαc : α₀ < c₁ / 4)
    (m : ℕ) (hm : 8 ≤ m) :
    ∃ m' : ℕ, ∀ A : ℝ, ∃ Lm : ℝ, ∀ (L1 : ℝ) (j : ℕ) (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ)
      (h : StripInput) (t0 : ℝ) (cf : Coeffs) (o : SlowOut) (Ψ : ℝ → ℝ × ℝ → ℝ × ℝ)
      (Zp : ℝ → ℝ × ℝ → ℝ),
      lv = level L1 j → 1 ≤ L1 → 2 ≤ j → Lm ≤ lv.L → Tuned S lv.L lamf q Pv →
      Joint lv lamf τ cr Cr h t0 cf → o.Good ϱ S.P lv h t0 cf m' A →
      -- Unpacked fields of `PsiOK lv h t0 cf o.N m' (lv.Q ^ A * exp (-c₁ * lv.L)) Ψ`:
      (∀ s ∈ Icc cf.s0 0, PerX o.N (Ψ s) ∧ ∀ p, Ψ s (-p) = -Ψ s p) →
      (∀ s ∈ Icc cf.s0 0, FieldCmLe m' (Ψ s) (lv.Q ^ A * exp (-c₁ * lv.L))) →
      (∀ i ≤ m', ContinuousOn
        (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ i (Ψ a.1) a.2) (Icc cf.s0 0 ×ˢ univ)) →
      (∀ t ∈ Icc t0 lv.T, ∀ p ∈ sqr (lv.Rb / 2),
        lv.nu h.F t • Ψ (lv.s h.F t) (cf.lam (lv.s h.F t) * p.1, p.2) = h.V1 t p) →
      -- Pure wave hypotheses at order `m'`:
      (∀ s ∈ Icc cf.s0 0, PerX 1 (Zp s) ∧ OddGraph (Zp s)) →
      ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Zp a.1 a.2) (Icc cf.s0 0 ×ˢ (univ ×ˢ S.P.E)) →
      IsGraphSol ϱ none S.P (Icc cf.s0 0) cf.lam cf.Bhat (fun _ _ => 0) Zp →
      WHmLe 1 S.P m' (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) Zp
        (lv.Q ^ A * lv.r lamf (lv.se lamf)) →
      (∀ s ∈ Icc (lv.se lamf) 0,
        HmLe 1 S.P m' (fun p => Zp s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
          (lv.r lamf s / lv.L ^ 10)) →
      (∀ s ∈ Icc cf.s0 0,
        PerX o.N (RefData.res ϱ (some lv.d) S.P
          ⟨cf, fun s p => o.Φ s p + Ψ s p, fun s p => o.Zb s p + Zp s p⟩ s) ∧
        ∃ B, CmLe S.P m (RefData.res ϱ (some lv.d) S.P
          ⟨cf, fun s p => o.Φ s p + Ψ s p, fun s p => o.Zb s p + Zp s p⟩ s) B) ∧
      WHmLe o.N S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀)
        (RefData.res ϱ (some lv.d) S.P
          ⟨cf, fun s p => o.Φ s p + Ψ s p, fun s p => o.Zb s p + Zp s p⟩)
        (1 / lv.D ^ (1 / 5 : ℝ)) := by
  have hP : S.P.IsStrip := hS.strip
  have hlo : 0 < S.P.lo := hP.lo_pos
  have hlt : S.P.lo < S.P.hi := hP.lo_lt_hi
  have hlamC_pos : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  refine ⟨m + 4, fun A => ?_⟩
  obtain ⟨C_sob, hC_sob_pos, hSob⟩ := CmLe_of_HmLe hP (m + 2)
  obtain ⟨C_z1, L_z1, hZ1⟩ := Z1_bounds hS (m + 2)
  obtain ⟨C_cf, hC_cf_pos, hComp⟩ := CmLe_comp_field hP m
  obtain ⟨C_cfs, hC_cfs_pos, hCompSub⟩ := CmLe_comp_field_sub hP m
  obtain ⟨C_sm, ε_sm, d_sm, hC_sm_pos, hε_sm_pos, _, hSmV⟩ := graphVel_smoothV_lam ϱ hP m (by omega)
  obtain ⟨C_cvf, ε_cvf, d_cvf, hC_cvf_pos, hε_cvf_pos, _, hCvf⟩ := graphVel_cut_vs_full_lam ϱ hP m (by omega)
  obtain ⟨C_cr, ε_cr, d_cr, hC_cr_pos, hε_cr_pos, _, hCross⟩ := graphVel_cross_lam ϱ hP m (by omega)
  obtain ⟨C_fl, d_fl, hC_fl_pos, _, hFlat⟩ := flatVel_diff_CmLe2 ϱ hP m (by omega)
  obtain ⟨C_fr, L_fr, hFreeze⟩ := Coeffs.freeze cr Cr (S.lamC / 2) (S.lamC + 1) hcr (by positivity) 13
  let ε_vel : ℝ := min 1 (min ε_sm (min ε_cvf ε_cr))
  have hε_vel_pos : 0 < ε_vel := lt_min zero_lt_one (lt_min hε_sm_pos (lt_min hε_cvf_pos hε_cr_pos))
  let d_req : ℝ := max 1 (max d_sm (max d_cvf (max d_cr d_fl)))
  have hd_req_pos : 0 < d_req := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K_inv : ℝ := (max 1 (2 / S.lamC)) ^ (m + 1)
  have hK_inv_pos : 0 < K_inv := by dsimp only [K_inv]; positivity
  let K_hm : ℝ := ((m + 1 : ℝ) * √(4 * π * (S.P.hi - S.P.lo))) * 2
  have hK_hm_pos : 0 < K_hm := by
    dsimp only [K_hm]
    have hdiff : 0 < S.P.hi - S.P.lo := by linarith
    exact mul_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))) zero_lt_two
  let K_mul : ℝ := (2 : ℝ) ^ m
  let Apos : ℝ := max A 0
  let M_p0 : ℝ := max 1 C_z1 + C_sob
  have hMp0_pos : 0 < M_p0 := by dsimp only [M_p0]; have : 0 ≤ max 1 C_z1 := le_trans zero_le_one (le_max_left _ _); positivity
  let lamJ_max : ℝ := max 1 (S.lamC + 2)
  have hlamJ_ge1 : 1 ≤ lamJ_max := le_max_left _ _
  let C_B : ℝ := max Cr 0 + 1
  have hCB_pos : 0 < C_B := lt_of_lt_of_le zero_lt_one (by dsimp only [C_B]; linarith [le_max_right Cr 0])
  let K_psi : ℝ := C_cf * (3 : ℝ) ^ m + K_mul * C_cf * (3 : ℝ) ^ m
  have hK_psi_pos : 0 < K_psi := by dsimp only [K_psi, K_mul]; positivity
  let K_comb : ℝ :=
    C_cfs * (3 : ℝ) ^ m + K_mul * C_cfs * (3 : ℝ) ^ m + K_mul * C_cf * (3 : ℝ) ^ m +
    2 * K_mul * C_B + C_cr * K_inv + C_cvf * K_inv +
    K_mul * (C_cr * K_inv + C_sm * K_inv) +
    K_mul * (C_cr * K_inv + C_sm * K_inv + C_cvf * K_inv + C_fl)
  have hK_comb_pos : 0 < K_comb := by
    dsimp only [K_comb, K_mul]
    have h1 : 0 < C_cfs * (3 : ℝ) ^ m := by positivity
    have h2 : 0 ≤ (2 : ℝ) ^ m * C_cfs * (3 : ℝ) ^ m + (2 : ℝ) ^ m * C_cf * (3 : ℝ) ^ m +
      2 * (2 : ℝ) ^ m * C_B + C_cr * K_inv + C_cvf * K_inv +
      (2 : ℝ) ^ m * (C_cr * K_inv + C_sm * K_inv) +
      (2 : ℝ) ^ m * (C_cr * K_inv + C_sm * K_inv + C_cvf * K_inv + C_fl) := by positivity
    linarith
  let P_re : ℝ := 2 * Apos + 15000 + 9000 * ((m + 2 : ℕ) : ℝ)
  obtain ⟨L_re1, _, hre1⟩ := Nonlinear.re_superpoly_decay (P_re + 1)
  obtain ⟨L_re2, _, hre2⟩ := Nonlinear.re_superpoly_decay (Apos + 3000 * ((m + 2 : ℕ) : ℝ) + 1)
  obtain ⟨L_d_ok, _, hd_ok⟩ := levelOK_Q_le_D 10000 (1 / 2 : ℝ) (1 / (100 * d_req)) (by norm_num) (by positivity)
  obtain ⟨L_db, _, hdb_ok⟩ := levelOK_Q_le_D (Apos + 3000 * ((m + 2 : ℕ) : ℝ)) (1 / 2 : ℝ) ε_vel (by norm_num) hε_vel_pos
  obtain ⟨L_slow, _, hslow_ok⟩ := levelOK_slow_exp_le α₀ (4 / 5 : ℝ) (1 / (6 * K_hm)) (by positivity)
  obtain ⟨L_psi, _, hpsi_ok⟩ := levelOK_QD_le_expL (Apos + 3000) (4 / 5 : ℝ) (c₁ - α₀)
    (1 / (6 * K_hm * K_psi)) (by linarith) (by positivity)
  obtain ⟨L_D10, _, hD10⟩ := levelOK_Q_le_D 0 (1 / 10 : ℝ)
    (1 / (6 * K_hm * K_comb * M_p0 * 100 + 1)) (by norm_num) (by positivity)
  let L_Q1 : ℝ := exp (√(max 1 (log (max 1 (M_p0 / ε_vel)) + 1)) + 1)
  let L_L22 : ℝ := max 1 (M_p0 * lamJ_max ^ (m + 2) / ε_vel + 1)
  let L_se : ℝ := max 1 ((8192 / S.lamC + 1) ^ 2)
  let L_frQ : ℝ := exp (max 1 (|C_fr| + 1) + 1)
  let Lm : ℝ :=
    max (max (max L_z1 L_fr) (max L_re1 L_re2))
      (max (max (max L_d_ok L_db) (max L_slow L_psi))
        (max (max L_D10 L_Q1) (max L_L22 (max L_se (max L_frQ 3)))))
  refine ⟨Lm, fun L1 j lv lamf q Pv h t0 cf o Ψ Zp hlv hL1 hj hLm hT hJ hSlow hPsi_per hPsi_bd _ _ hZp_per hZp_c1 hZp_sol hZp_early hZp_late => ?_⟩
  have hOK : LevelOK lv := by rw [hlv]; exact levelOK_level L1 j hL1 hj
  simp only [Lm, max_le_iff] at hLm
  obtain ⟨⟨⟨hL_z1, hL_fr⟩, ⟨hL_re1, hL_re2⟩⟩, ⟨⟨⟨hL_d_ok, hL_db⟩, ⟨hL_slow, hL_psi⟩⟩, ⟨⟨hL_D10, hL_Q1⟩, ⟨hL_L22, ⟨hL_se, ⟨hL_frQ, hL3⟩⟩⟩⟩⟩⟩ := hLm
  have hL1_lv : 1 ≤ lv.L := by linarith
  have hLpos : 0 < lv.L := by linarith
  have hl_pos : 0 < lv.l := by rw [hOK.l_eq]; positivity
  have hQ_ge1 : 1 ≤ lv.Q := by rw [hOK.Q_eq]; exact one_le_exp (sq_nonneg _)
  have hQ_pos : 0 < lv.Q := by linarith
  have hD_ge1 : 1 ≤ lv.D := one_le_exp (by positivity)
  have hD_pos : 0 < lv.D := exp_pos _
  have hlamf_lo : S.lamC / 2 ≤ lamf := hT.near
  have hlamf_pos : 0 < lamf := by linarith
  have hlamf_hi : lamf ≤ S.lamC + 1 := by linarith [hT.lt]
  have hh_pos : 0 < lv.h lamf := div_pos hlamf_pos (pow_pos hLpos 12)
  obtain ⟨hs0_neg, hlam_bds, hBhat_bds⟩ := coeffs_lam_Bhat_bounds hcr hlamf_pos hL1_lv hOK hJ.rates
  -- Freeze bound on `𝒥`: `cf.lam s ≤ lamJ_max`
  have hlamJ_bd : ∀ s ∈ Icc (lv.se lamf) 0, cf.lam s ≤ lamJ_max := by
    have hFr := hFreeze lv lamf cf hL_fr hOK hlamf_lo hlamf_hi hJ.rates
    have hse_ge : -(lv.L ^ (13 : ℝ)) ≤ lv.se lamf := by
      unfold Level.se Level.S Level.h
      rw [neg_le_neg_iff, div_div_eq_mul_div, div_le_iff₀ hlamf_pos, hOK.Q_eq, log_exp]
      have hlog_le : log lv.L ≤ 8 * lv.L ^ (1 / 8 : ℝ) := by
        have h1 : log (lv.L ^ (1 / 8 : ℝ)) ≤ lv.L ^ (1 / 8 : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos (rpow_pos_of_pos hLpos (1 / 8 : ℝ))]
        rw [log_rpow hLpos] at h1; linarith
      have hlog4 : (log lv.L ^ 2) ^ 2 ≤ 4096 * lv.L ^ (1 / 2 : ℝ) := by
        calc (log lv.L ^ 2) ^ 2 = (log lv.L) ^ 4 := by ring
          _ ≤ (8 * lv.L ^ (1 / 8 : ℝ)) ^ 4 := pow_le_pow_left₀ (log_nonneg hL1_lv) hlog_le 4
          _ = 4096 * (lv.L ^ (1 / 8 : ℝ)) ^ 4 := by ring
          _ = 4096 * lv.L ^ (1 / 2 : ℝ) := by rw [← rpow_natCast, ← rpow_mul hLpos.le]; norm_num
      have hsqrtL : 8192 / S.lamC ≤ lv.L ^ (1 / 2 : ℝ) := by
        have h1 : 8192 / S.lamC + 1 ≤ √lv.L := by
          calc _ = √((8192 / S.lamC + 1) ^ 2) := (Real.sqrt_sq (by positivity)).symm
            _ ≤ √lv.L := Real.sqrt_le_sqrt ((le_max_right _ _).trans hL_se)
        rw [sqrt_eq_rpow] at h1; linarith
      have h4096 : 4096 * lv.L ^ (1 / 2 : ℝ) ≤ lv.L * (S.lamC / 2) := by
        have h1 : 4096 ≤ (S.lamC / 2) * lv.L ^ (1 / 2 : ℝ) := by have := (div_le_iff₀ hlamC_pos).1 hsqrtL; linarith
        have hmul : lv.L ^ (1 / 2 : ℝ) * lv.L ^ (1 / 2 : ℝ) = lv.L := by rw [← rpow_add hLpos]; norm_num
        calc _ ≤ ((S.lamC / 2) * lv.L ^ (1 / 2 : ℝ)) * lv.L ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = lv.L * (S.lamC / 2) := by rw [mul_assoc, hmul]; ring
      have hL13 : lv.L ^ (13 : ℝ) = lv.L ^ 12 * lv.L := by
        rw [show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, rpow_natCast]; ring
      rw [hL13]
      calc (log lv.L ^ 2) ^ 2 * lv.L ^ 12 ≤ (lv.L * (S.lamC / 2)) * lv.L ^ 12 :=
            mul_le_mul_of_nonneg_right (hlog4.trans h4096) (by positivity)
        _ ≤ (lv.L * lamf) * lv.L ^ 12 := by gcongr
        _ = lv.L ^ 12 * lv.L * lamf := by ring
    have hLfr_le_Q : lv.L ^ C_fr / lv.Q ≤ 1 := by
      rw [div_le_one hQ_pos, hOK.Q_eq, rpow_def_of_pos hLpos]
      apply exp_le_exp.mpr
      have hlog : max 1 (|C_fr| + 1) + 1 ≤ log lv.L :=
        (log_exp _).symm.trans_le (log_le_log (exp_pos _) hL_frQ)
      have hCfr : C_fr ≤ log lv.L := le_trans (le_abs_self C_fr) (by linarith [le_max_right (1 : ℝ) (|C_fr| + 1)])
      nlinarith [log_nonneg hL1_lv]
    intro s hs
    have hs_in : s ∈ Icc cf.s0 0 := ⟨(hJ.s0_eq.symm ▸ hJ.s0_lt).le.trans hs.1, hs.2⟩
    have hfr_s := hFr.1 s hs_in (hse_ge.trans hs.1)
    have heta_nn : 0 ≤ cf.eta s * cf.lam s :=
      mul_nonneg (le_trans (by positivity) (hJ.rates.eta_bd s hs_in).1) (le_trans hlamf_pos.le (hlam_bds s hs_in).1)
    have h1 : |cf.lam s - lamf| ≤ 1 := by linarith [abs_nonneg (cf.Bhat s), abs_nonneg (cf.B s)]
    exact le_trans (by linarith [(abs_le.mp h1).2, hT.lt]) (le_max_right 1 (S.lamC + 2))
  -- Scale inequalities at `lv` (via `level_d_bounds` so `lv.Q ^ 10000` stays isolated!)
  obtain ⟨hd_ge_req, hd_ge1, hinv_d_eq⟩ := level_d_bounds (le_max_left 1 _) hQ_pos hD_ge1 (hd_ok lv hL_d_ok hOK)
  have hd_parts : d_sm ≤ lv.d ∧ d_cvf ≤ lv.d ∧ d_cr ≤ lv.d ∧ d_fl ≤ lv.d := by
    have h := hd_ge_req; simp only [max_le_iff] at h
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hN_pos : (0 : ℝ) < (o.N : ℝ) := by
    rw [hSlow.N_eq]; exact_mod_cast (Nat.ceil_pos.mpr (by positivity : (0 : ℝ) < lv.D ^ (6 / 5 : ℝ)))
  have hQ_ge_Mp : M_p0 / ε_vel ≤ lv.Q := by
    rw [hOK.Q_eq]
    have hlog : √(max 1 (log (max 1 (M_p0 / ε_vel)) + 1)) + 1 ≤ log lv.L :=
      (log_exp _).symm.trans_le (log_le_log (exp_pos _) hL_Q1)
    have hsq : max 1 (log (max 1 (M_p0 / ε_vel)) + 1) ≤ log lv.L ^ 2 := by
      have hnn : 0 ≤ max 1 (log (max 1 (M_p0 / ε_vel)) + 1) := le_trans zero_le_one (le_max_left _ _)
      calc max 1 (log (max 1 (M_p0 / ε_vel)) + 1)
          = √(max 1 (log (max 1 (M_p0 / ε_vel)) + 1)) ^ 2 := (Real.sq_sqrt hnn).symm
        _ ≤ log lv.L ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
    calc M_p0 / ε_vel ≤ max 1 (M_p0 / ε_vel) := le_max_right _ _
      _ = exp (log (max 1 (M_p0 / ε_vel))) := (exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).symm
      _ ≤ exp (log lv.L ^ 2) := exp_le_exp.mpr (by linarith [le_max_right (1 : ℝ) (log (max 1 (M_p0 / ε_vel)) + 1)])
  have hQA_le : lv.Q ^ A ≤ lv.Q ^ Apos := rpow_le_rpow_of_exponent_le hQ_ge1 (le_max_left A 0)
  have hre1_bd : lv.Q ^ (P_re + 1) * lv.r lamf (lv.se lamf) ≤ 1 := (hre1 lv lamf hL_re1 hOK hlamf_pos).1
  have hre2_bd : lv.Q ^ (Apos + 3000 * ((m + 2 : ℕ) : ℝ) + 1) * lv.r lamf (lv.se lamf) ≤ 1 :=
    (hre2 lv lamf hL_re2 hOK hlamf_pos).1
  have hre_pos : 0 < lv.r lamf (lv.se lamf) := by unfold Level.r; exact div_pos (exp_pos _) (pow_pos hLpos 22)
  have hD10_le : 6 * K_hm * K_comb * M_p0 * 100 ≤ lv.D ^ (1 / 10 : ℝ) := by
    have h1 := hD10 lv hL_D10 hOK
    rw [rpow_zero] at h1
    let den : ℝ := 6 * K_hm * K_comb * M_p0 * 100 + 1
    have hden_pos : 0 < den := by dsimp only [den]; positivity
    have h2 : den * 1 ≤ den * (1 / den * lv.D ^ (1 / 10 : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 hden_pos.le
    have h3 : den * (1 / den * lv.D ^ (1 / 10 : ℝ)) = lv.D ^ (1 / 10 : ℝ) := by field_simp [hden_pos.ne']
    dsimp only [den] at h2 h3; linarith
  have hZ1_cm : CmLe S.P (m + 2) (Z1 S lamf (lv.L ^ 12)⁻¹ q Pv) (max 1 C_z1) :=
    CmLe_mono_C (le_max_right 1 C_z1) (hZ1 lv.L lamf q Pv hL_z1 hT)
  -- Per-time bound via `ref_residual_step_s`!
  have hpt : ∀ s ∈ Icc cf.s0 0,
      PerX o.N (RefData.res ϱ (some lv.d) S.P
        ⟨cf, fun σ p => o.Φ σ p + Ψ σ p, fun σ p => o.Zb σ p + Zp σ p⟩ s) ∧
      (∃ B, CmLe S.P m (RefData.res ϱ (some lv.d) S.P
        ⟨cf, fun σ p => o.Φ σ p + Ψ σ p, fun σ p => o.Zb σ p + Zp σ p⟩ s) B) ∧
      HmLe o.N S.P m (RefData.res ϱ (some lv.d) S.P
        ⟨cf, fun σ p => o.Φ σ p + Ψ σ p, fun σ p => o.Zb σ p + Zp σ p⟩ s)
        (1 / lv.D ^ (1 / 5 : ℝ) * lv.Wstar lamf α₀ s) :=
    fun s hs => ref_residual_step_s ϱ hP m hL1_lv hQ_ge1 hD_ge1 hα₀ hh_pos hlamC_pos
      hC_sob_pos hC_cf_pos hC_cfs_pos hC_sm_pos hC_cvf_pos hC_cr_pos hC_fl_pos
      hε_sm_pos hε_cvf_pos hε_cr_pos hK_inv_pos hK_hm_pos hMp0_pos hlamJ_ge1 hCB_pos hK_psi_pos hK_comb_pos
      rfl rfl rfl rfl rfl rfl rfl hs0_neg hlamf_lo hlam_bds hBhat_bds hlamJ_bd
      hd_ge1 hinv_d_eq hd_parts hN_pos (hdb_ok lv hL_db hOK) hQ_ge_Mp
      (by linarith [(le_max_right _ _).trans hL_L22]) hre1_bd hre2_bd
      (hslow_ok lv hL_slow hOK) (hpsi_ok lv hL_psi hOK) hD10_le
      hSob hZ1_cm hComp hCompSub hSmV hCvf hCross hFlat hSlow.N_eq
      (fun σ hσ => (hSlow.Φ_smooth σ hσ).2.1) hSlow.Φ_bd hSlow.Zb_c1
      (fun σ hσ => (hSlow.Zb_bd σ hσ).1) (fun σ hσ => (hSlow.Zb_bd σ hσ).2.2) hSlow.slowlate
      (fun σ hσ => (hPsi_per σ hσ).1) hPsi_bd
      (fun σ hσ => (hZp_per σ hσ).1) hZp_c1 hZp_sol hZp_early hZp_late hs
  exact ⟨fun s hs => ⟨(hpt s hs).1, (hpt s hs).2.1⟩, fun s hs => (hpt s hs).2.2⟩

/-- **Unpacked core of `(e:refresidual)` (`sqg.tex` §13.1 l.2384–2404)** for direct wiring into
`Sqg/Strip/Finish.lean:ref_residual`. **100% unconditional (0 `sorry`, strictly standard axioms).** -/
theorem ref_residual_core (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (τ cr Cr α₀ c₁ : ℝ) (hcr : 0 < cr) (hα₀ : 0 < α₀) (hαc : α₀ < c₁ / 4)
    (m : ℕ) (hm : 8 ≤ m) :
    ∃ m' : ℕ, ∀ A : ℝ, ∃ Lm : ℝ, ∀ (L1 : ℝ) (j : ℕ) (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ)
      (h : StripInput) (t0 : ℝ) (cf : Coeffs) (o : SlowOut) (Ψ : ℝ → ℝ × ℝ → ℝ × ℝ)
      (Zp : ℝ → ℝ × ℝ → ℝ),
      lv = level L1 j → 1 ≤ L1 → 2 ≤ j → Lm ≤ lv.L → Tuned S lv.L lamf q Pv →
      Joint lv lamf τ cr Cr h t0 cf → o.Good ϱ S.P lv h t0 cf m' A →
      -- Unpacked fields of `PsiOK lv h t0 cf o.N m' (lv.Q ^ A * exp (-c₁ * lv.L)) Ψ`:
      (∀ s ∈ Icc cf.s0 0, PerX o.N (Ψ s) ∧ ∀ p, Ψ s (-p) = -Ψ s p) →
      (∀ s ∈ Icc cf.s0 0, FieldCmLe m' (Ψ s) (lv.Q ^ A * exp (-c₁ * lv.L))) →
      (∀ i ≤ m', ContinuousOn
        (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ i (Ψ a.1) a.2) (Icc cf.s0 0 ×ˢ univ)) →
      (∀ t ∈ Icc t0 lv.T, ∀ p ∈ sqr (lv.Rb / 2),
        lv.nu h.F t • Ψ (lv.s h.F t) (cf.lam (lv.s h.F t) * p.1, p.2) = h.V1 t p) →
      -- Pure wave hypotheses at order `m'`:
      (∀ s ∈ Icc cf.s0 0, PerX 1 (Zp s) ∧ OddGraph (Zp s)) →
      ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Zp a.1 a.2) (Icc cf.s0 0 ×ˢ (univ ×ˢ S.P.E)) →
      IsGraphSol ϱ none S.P (Icc cf.s0 0) cf.lam cf.Bhat (fun _ _ => 0) Zp →
      WHmLe 1 S.P m' (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) Zp
        (lv.Q ^ A * lv.r lamf (lv.se lamf)) →
      (∀ s ∈ Icc (lv.se lamf) 0,
        HmLe 1 S.P m' (fun p => Zp s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
          (lv.r lamf s / lv.L ^ 10)) →
      WHmLe o.N S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀)
        (RefData.res ϱ (some lv.d) S.P
          ⟨cf, fun s p => o.Φ s p + Ψ s p, fun s p => o.Zb s p + Zp s p⟩)
        (1 / lv.D ^ (1 / 5 : ℝ)) := by
  obtain ⟨m', H⟩ := ref_residual_full ϱ hS τ cr Cr α₀ c₁ hcr hα₀ hαc m hm
  exact ⟨m', fun A => let ⟨Lm, H'⟩ := H A; ⟨Lm, fun L1 j lv lamf q Pv h t0 cf o Ψ Zp
    hlv hL1 hj hLm hT hJ hSlow h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    (H' L1 j lv lamf q Pv h t0 cf o Ψ Zp hlv hL1 hj hLm hT hJ hSlow h1 h2 h3 h4 h5 h6 h7 h8 h9).2⟩⟩

end SQG.RefClose
