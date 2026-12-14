/-
Unconditional proof of all three fields of `SQG.Nonlinear.JoinB4` (`hm_c1`, `liftZ_cont`,
`lateRHS_lin`), closing the remaining regularity gap for Lemma `l:join` (`SQG.join`) with
strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]` and zero `sorry`s:
1. `hm_c1`: direct from `SQG.Cyl.cyl_hm_contDiffOn_one` (`H^4 ↪ C¹` on `ℝ × symE lo hi`).
2. `liftZ_cont`: finite sum of smooth vertical eigenfunction lifts from
   `PassageAux.waveF_smooth_bootstrap` (at `m = 0`).
3. `lateRHS_lin`: horizontal differentiability of `graphAZ` (from `SQG.kernel_smoothV` +
   translation invariance of flat `graphVel`), horizontal differentiability and linearity of
   `Tcut ϱ d` (from `TailDxT.Tcut_differentiableAt_x`), and pointwise Cauchy convergence as
   `d → ∞` for `k = none` (from `TailDxT.tailKernel_contDiff_and_bound` +
   `TailDxT.contDiffOn_ball_integral_of_dominated`).
-/
import Sqg.Strip.Cyl.Sobolev
import Sqg.Strip.Nonlinear.Join
import Sqg.Strip.Passage.LiftBootstrap
import Sqg.Strip.Graphs.TailDxT

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology Pointwise

noncomputable section

namespace SQG.Cyl

open SQG.PassageAux SQG.Nonlinear

/-! ### 1. `JoinB4.liftZ_cont` -/

/-- Continuity of the finite-mode lift `liftZ S lamf N Ap α β` on `univ ×ˢ S.P.E`. -/
theorem liftZ_continuousOn {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (N : ℕ) (Ap : Finset ℕ) (α β : ℕ → ℝ)
    (hL1 : 1 ≤ lv.L) (_hlv : LevelOK lv) (htuned : Tuned S lv.L lamf q Pv)
    (hN : 1 ≤ N) (hAp : ApOK S lv lamf N Ap) :
    ContinuousOn (liftZ S lamf N Ap α β) (univ ×ˢ S.P.E) := by
  have hlo : 0 < S.P.lo := hS.strip.lo_pos
  have hlt : S.P.lo < S.P.hi := hS.strip.lo_lt_hi
  have hLpos : 0 < lv.L := lt_of_lt_of_le zero_lt_one hL1
  have hlamC_pos : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hlamf_pos : 0 < lamf := by linarith [htuned.near]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hφ_supp : ∀ y, y ∉ symE S.P.lo S.P.hi → S.P.φ y = 0 := fun y hy => by
    rcases le_total 0 y with h0 | h0
    · apply hS.strip.φ_zero y h0
      intro hmem; exact hy ⟨by rw [abs_of_nonneg h0]; exact hmem.1.le, by rw [abs_of_nonneg h0]; exact hmem.2.le⟩
    · rw [← hS.strip.φ_even y]
      apply hS.strip.φ_zero (-y) (by linarith)
      intro hmem; exact hy ⟨by rw [abs_of_nonpos h0]; exact hmem.1.le, by rw [abs_of_nonpos h0]; exact hmem.2.le⟩
  have hU_cd : ContDiff ℝ ∞ S.U := by
    rw [hS.hU]; unfold stripU Profile.p
    exact stripU_contDiff_raw hlo hlt hS.strip.φ_smooth hφ_supp
  have hU_odd : ∀ y, S.U (-y) = -S.U y := fun y => by
    rw [hS.hU]; exact (flat_velocity_deriv S.P hS.strip).2.2 y
  have hcs : ∀ {s : Finset ℕ} {G : ℕ → ℝ × ℝ → ℝ}, (∀ n ∈ s, ContinuousOn (G n) (univ ×ˢ S.P.E)) →
      ContinuousOn (fun p => ∑ n ∈ s, G n p) (univ ×ˢ S.P.E) := by
    intro s G; induction s using Finset.cons_induction with
    | empty => intro _; simpa using continuousOn_const
    | cons a s ha ih =>
      intro hG
      have heq : (fun p => ∑ n ∈ Finset.cons a s ha, G n p) = fun p => G a p + ∑ n ∈ s, G n p :=
        funext fun p => Finset.sum_cons ha
      rw [heq]; exact (hG a (Finset.mem_cons_self a s)).add (ih fun n hn => hG n (Finset.mem_cons_of_mem hn))
  refine hcs fun n hn => ?_
  obtain ⟨hn1, hsig_le⟩ := hAp n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  set κ := lamf * n / N
  set z := S.zOf κ 0
  set qn := S.qOf κ 0
  set Pn := S.pOf κ 0
  have hκ_pos : 0 < κ := by positivity
  have hh_pos : 0 < lv.h lamf := by unfold Level.h; positivity
  have hsig_pos : 0 < S.sigma κ 0 := lt_of_lt_of_le hh_pos hsig_le
  have hex : ∃ z' q' P', S.IsCritical κ 0 z' q' P' := by
    by_contra hno
    have hz0 : S.zOf κ 0 = 0 := by unfold Shear.zOf; simp [hno]
    have hs0 : S.sigma κ 0 = 0 := by unfold Shear.sigma; rw [hz0, mul_zero]
    linarith
  have hcr : S.IsCritical κ 0 z qn Pn := S.isCritical_choice κ 0 hex
  have hz_pos : 0 < z := hcr.z_pos
  obtain ⟨_, _, hboot⟩ := waveF_smooth_bootstrap hlo hlt hS.c_pos (by positivity : 0 < z + 1)
    hS.strip.φ_smooth hS.strip.φ_even hφ_supp hU_cd hU_odd hS.U_lower 0
  have heqD' : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
      S.U y * qn y - S.P.φ y * GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * qn t) y = -z * Pn y := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hcr.eqD] with y hy hD
    have hUpos : 0 < S.U y := lt_of_lt_of_le hS.c_pos (hS.U_lower y hy)
    have hUB : |S.UB 0 y| = S.U y := by unfold Shear.UB; rw [zero_mul, add_zero, abs_of_pos hUpos]
    have hG : S.Gev κ (fun t => S.P.φ t * qn t) y = GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * qn t) y := by
      unfold Shear.Gev GevRaw; rw [hS.hg]; rfl
    unfold Shear.opD at hD; rw [hUB, hG] at hD; exact hD
  have heqK' : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
      S.U y * Pn y - S.P.φ y * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * Pn t) y = z * qn y := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hcr.eqK] with y hy hK
    have hUpos : 0 < S.U y := lt_of_lt_of_le hS.c_pos (hS.U_lower y hy)
    have hUB : |S.UB 0 y| = S.U y := by unfold Shear.UB; rw [zero_mul, add_zero, abs_of_pos hUpos]
    have hG : S.God κ (fun t => S.P.φ t * Pn t) y = GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * Pn t) y := by
      unfold Shear.God GodRaw; rw [hS.hg]; rfl
    unfold Shear.opK at hK; rw [hUB, hG] at hK; exact hK
  obtain ⟨F_re, F_im, hFre_cd, hFim_cd, hF_eq, _⟩ :=
    hboot κ z qn Pn hκ_pos hz_pos (by linarith) hcr.q_L2 hcr.P_L2 heqD' heqK'
  have hFre_cont : ContinuousOn (fun y => z⁻¹ * waveFre S κ z qn Pn y) S.P.E := by
    refine hFre_cd.continuous.continuousOn.congr fun y hy => ?_
    have h1 := (hF_eq y hy).1
    have hGev : S.Gev κ (fun t => S.P.φ t * qn t) |y| = GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * qn t) |y| := by
      unfold Shear.Gev GevRaw; rw [hS.hg]; rfl
    have hGod : S.God κ (fun t => S.P.φ t * Pn t) |y| = GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * Pn t) |y| := by
      unfold Shear.God GodRaw; rw [hS.hg]; rfl
    unfold waveFre; rw [hGev, hGod]; field_simp [hz_pos.ne'] at h1 ⊢; linarith
  have hFim_cont : ContinuousOn (fun y => z⁻¹ * waveFim S κ z qn Pn y) S.P.E := by
    refine hFim_cd.continuous.continuousOn.congr fun y hy => ?_
    have h2 := (hF_eq y hy).2
    have hGev : S.Gev κ (fun t => S.P.φ t * qn t) |y| = GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * qn t) |y| := by
      unfold Shear.Gev GevRaw; rw [hS.hg]; rfl
    have hGod : S.God κ (fun t => S.P.φ t * Pn t) |y| = GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * Pn t) |y| := by
      unfold Shear.God GodRaw; rw [hS.hg]; rfl
    unfold waveFim; rw [hGev, hGod]; field_simp [hz_pos.ne'] at h2 ⊢; linarith
  have hFre_2 : ContinuousOn (fun p : ℝ × ℝ => z⁻¹ * waveFre S κ z qn Pn p.2) (univ ×ˢ S.P.E) :=
    hFre_cont.comp continuous_snd.continuousOn fun p hp => hp.2
  have hFim_2 : ContinuousOn (fun p : ℝ × ℝ => z⁻¹ * waveFim S κ z qn Pn p.2) (univ ×ˢ S.P.E) :=
    hFim_cont.comp continuous_snd.continuousOn fun p hp => hp.2
  have hcos_2 : ContinuousOn (fun p : ℝ × ℝ => cos ((n : ℝ) * p.1 / (N : ℝ))) (univ ×ˢ S.P.E) :=
    (by fun_prop : Continuous _).continuousOn
  have hsin_2 : ContinuousOn (fun p : ℝ × ℝ => sin ((n : ℝ) * p.1 / (N : ℝ))) (univ ×ˢ S.P.E) :=
    (by fun_prop : Continuous _).continuousOn
  have hcont_comb : ContinuousOn (fun p : ℝ × ℝ =>
      (α n * (z⁻¹ * waveFre S κ z qn Pn p.2) - β n * (z⁻¹ * waveFim S κ z qn Pn p.2)) * cos ((n : ℝ) * p.1 / N) -
      (β n * (z⁻¹ * waveFre S κ z qn Pn p.2) + α n * (z⁻¹ * waveFim S κ z qn Pn p.2)) * sin ((n : ℝ) * p.1 / N))
      (univ ×ˢ S.P.E) :=
    (((continuousOn_const.mul hFre_2).sub (continuousOn_const.mul hFim_2)).mul hcos_2).sub
      (((continuousOn_const.mul hFre_2).add (continuousOn_const.mul hFim_2)).mul hsin_2)
  exact hcont_comb.congr fun p _ => by dsimp only [κ, z, qn, Pn]; ring

/-! ### 2. Rescaling & horizontal differentiability of `graphAZ` and `Tcut` -/

private lemma profile_E_eq_union {P : Profile} (hP : P.IsStrip) :
    P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi :=
  symE_eq_union hP.lo_pos

private lemma uniqueDiffOn_univ_prod_E {P : Profile} (hP : P.IsStrip) :
    UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
  rw [profile_E_eq_union hP]
  exact uniqueDiffOn_univ.prod (fun y hy => hy.elim
    (fun h => (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith [hP.lo_lt_hi]) y h).mono subset_union_left)
    (fun h => (uniqueDiffOn_Icc hP.lo_lt_hi y h).mono subset_union_right))

private lemma differentiableAt_x_of_contDiffOn_one {P : Profile} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (1 : ℕ) f (univ ×ˢ P.E)) {p : ℝ × ℝ} (hp : p.2 ∈ P.E) :
    DifferentiableAt ℝ (fun x => f (x, p.2)) p.1 := by
  have hcd : ContDiffOn ℝ (1 : ℕ) (fun x : ℝ => f (x, p.2)) univ :=
    hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x _ => ⟨mem_univ _, hp⟩
  exact (hcd.differentiableOn (by simp) p.1 (mem_univ _)).differentiableAt Filter.univ_mem

private lemma cmLe_rescaleX {P : Profile} (hP : P.IsStrip) {m : ℕ} {Z : ℝ × ℝ → ℝ} {δ lam : ℝ}
    (hlam : 0 < lam) (hδ : 0 ≤ δ) (hZ : CmLe P m Z δ) :
    CmLe P m (fun p => Z (lam * p.1, p.2)) (max lam 1 ^ m * δ) := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (lam • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL_apply : ∀ p : ℝ × ℝ, L p = (lam * p.1, p.2) := fun p => by ext <;> simp [L]
  have hL_norm : ‖L‖ ≤ max lam 1 := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => by
    rw [hL_apply, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hlam]
    refine max_le ?_ ?_
    · calc lam * |p.1| ≤ max lam 1 * |p.1| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
        _ ≤ max lam 1 * max |p.1| |p.2| := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
        _ = max lam 1 * max ‖p.1‖ ‖p.2‖ := by simp [Real.norm_eq_abs]
    · calc |p.2| = 1 * |p.2| := (one_mul _).symm
        _ ≤ max lam 1 * |p.2| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
        _ ≤ max lam 1 * max |p.1| |p.2| := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
        _ = max lam 1 * max ‖p.1‖ ‖p.2‖ := by simp [Real.norm_eq_abs]
  have hpre : L ⁻¹' ((univ : Set ℝ) ×ˢ P.E) = (univ : Set ℝ) ×ˢ P.E := by ext p; simp [hL_apply]
  have huE : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := uniqueDiffOn_univ_prod_E hP
  have hcd : ContDiffOn ℝ (m : ℕ) (fun p => Z (lam * p.1, p.2)) (univ ×ˢ P.E) :=
    hZ.1.comp L.contDiff.contDiffOn fun p hp => ⟨mem_univ _, hp.2⟩
  refine ⟨hcd, fun i hi p hp => ?_⟩
  have hcomp_fn : (fun q => Z (lam * q.1, q.2)) = Z ∘ ⇑L := funext fun q => by simp [hL_apply]
  rw [hcomp_fn]
  have hcomp := L.iteratedFDerivWithin_comp_right hZ.1 huE (by rwa [hpre])
    (by rw [hL_apply]; exact ⟨mem_univ _, hp.2⟩) (i := i) (by exact_mod_cast hi)
  rw [hpre] at hcomp
  rw [hcomp]
  have hprod : (∏ _ : Fin i, ‖L‖) ≤ max lam 1 ^ i := by
    rw [Finset.prod_const, Finset.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) hL_norm i
  have hpow_le : max lam 1 ^ i ≤ max lam 1 ^ m := pow_le_pow_right₀ (le_max_right _ _) hi
  calc ‖(iteratedFDerivWithin ℝ i Z (univ ×ˢ P.E) (L p)).compContinuousLinearMap (fun _ => L)‖
      ≤ ‖iteratedFDerivWithin ℝ i Z (univ ×ˢ P.E) (L p)‖ * ∏ _ : Fin i, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ δ * max lam 1 ^ i :=
        mul_le_mul (hZ.2 i hi (L p) (by rw [hL_apply]; exact ⟨mem_univ _, hp.2⟩)) hprod (by positivity) hδ
    _ ≤ δ * max lam 1 ^ m := mul_le_mul_of_nonneg_left hpow_le hδ
    _ = max lam 1 ^ m * δ := mul_comm _ _

/-- The flat velocity `graphVel ϱ k P 1 0 (x, y)` is independent of `x`. -/
private lemma graphVel_flat_const_x (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (x y : ℝ) :
    graphVel ϱ k P 1 (fun _ => 0) (x, y) = graphVel ϱ k P 1 (fun _ => 0) (0, y) := by
  have hθ_const : ∀ t : ℝ, ∀ z : ℝ × ℝ, physScalar P 1 (fun _ => 0) (z.1 + t, z.2) =
      physScalar P 1 (fun _ => 0) z := fun t z => by simp only [physScalar, graphScalar]
  have hKd_const : ∀ d t : ℝ, ∀ z : ℝ × ℝ, Kd ϱ d (physScalar P 1 (fun _ => 0)) (z.1 + t, z.2) =
      Kd ϱ d (physScalar P 1 (fun _ => 0)) z := fun d t z => by
    have hpot : (fun w : ℝ × ℝ => nearPotential ϱ d (physScalar P 1 (fun _ => 0)) (w + (t, (0 : ℝ)))) =
        nearPotential ϱ d (physScalar P 1 (fun _ => 0)) := by
      ext w; dsimp only [nearPotential]
      have hfn : (fun u : ℝ × ℝ => Gcut ϱ d (w + (t, 0) - u) * physScalar P 1 (fun _ => 0) u) =
          fun u => (fun v => Gcut ϱ d (w - v) * physScalar P 1 (fun _ => 0) v) (u - (t, 0)) := by
        ext u
        have harg : w + (t, (0 : ℝ)) - u = w - (u - (t, (0 : ℝ))) := by ext <;> simp; ring
        have hθ : physScalar P 1 (fun _ => 0) u = physScalar P 1 (fun _ => 0) (u - (t, (0 : ℝ))) := by
          have := hθ_const t (u.1 - t, u.2)
          have h1 : (u.1 - t + t, u.2) = u := by ext <;> simp
          have h2 : u - (t, (0 : ℝ)) = (u.1 - t, u.2) := by ext <;> simp
          rw [h1] at this; rw [h2]; exact this.symm
        rw [harg, hθ]
      rw [hfn]
      exact integral_sub_right_eq_self (fun v : ℝ × ℝ => Gcut ϱ d (w - v) * physScalar P 1 (fun _ => 0) v) (t, (0 : ℝ))
    dsimp only [Kd]
    have hfd := fderiv_comp_add_right (𝕜 := ℝ) (f := nearPotential ϱ d (physScalar P 1 (fun _ => 0))) (t, (0 : ℝ)) (x := z)
    rw [hpot] at hfd
    have hz : z + (t, (0 : ℝ)) = (z.1 + t, z.2) := by ext <;> simp
    rw [hz] at hfd; rw [← hfd]
  have hself_const : ∀ t : ℝ, ∀ z : ℝ × ℝ,
      selfVel ϱ k (physScalar P 1 (fun _ => 0)) (z.1 + t, z.2) =
      selfVel ϱ k (physScalar P 1 (fun _ => 0)) z := fun t z => by
    cases k with
    | some d => exact hKd_const d t z
    | none => dsimp only [selfVel, fullVel]; congr 1; funext d; exact hKd_const d t z
  dsimp only [graphVel]
  simpa using hself_const x (0, y)

private lemma graphVel_scaleX_cyl (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) {lam : ℝ}
    (hlam : lam ≠ 0) (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    graphVel ϱ k P lam Z q = graphVel ϱ k P 1 (fun a => Z (lam * a.1, a.2)) (q.1 / lam, q.2) := by
  have hθ : physScalar P lam Z = physScalar P 1 (fun a => Z (lam * a.1, a.2)) := by
    ext z; dsimp only [physScalar, graphScalar]
    have hiff : (∃ y ∈ P.E, y + Z (lam * z.1, y) ≤ z.2) ↔ (∃ y ∈ P.E, y + Z (lam * (1 * z.1), y) ≤ z.2) := by
      simp only [one_mul]
    by_cases h : ∃ y ∈ P.E, y + Z (lam * z.1, y) ≤ z.2
    · simp only [h, ↓reduceIte, one_mul]
    · have h' : ¬ ∃ y ∈ P.E, y + Z (lam * (1 * z.1), y) ≤ z.2 := fun hh => h (hiff.2 hh)
      simp only [h, h', ↓reduceIte]
  simp only [graphVel, hθ, div_one, mul_div_cancel₀ _ hlam]

private lemma Tcut_scaleX_cyl (ϱ : GevreyBump) (d : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (P : Profile) (Z q : ℝ × ℝ → ℝ) (a : ℝ × ℝ) :
    Tcut ϱ d lam P Z q a =
      ∫ u, ∫ y' in P.E,
        Gcut ϱ d (a.1 / lam - u, a.2 - y' + Z (lam * (a.1 / lam), a.2) - Z (lam * u, y')) *
        q (lam * u, y') := by
  unfold Tcut
  have h1 := Measure.integral_comp_mul_left (g := fun x' : ℝ =>
    ∫ y' in P.E, Gcut ϱ d ((a.1 - x') / lam, a.2 - y' + Z a - Z (x', y')) * q (x', y') / lam) lam
  rw [abs_of_pos (inv_pos.2 hlam), smul_eq_mul] at h1
  have h2 : (∫ x' : ℝ, ∫ y' in P.E,
      Gcut ϱ d ((a.1 - x') / lam, a.2 - y' + Z a - Z (x', y')) * q (x', y') / lam) =
      lam * ∫ u : ℝ, ∫ y' in P.E,
        Gcut ϱ d ((a.1 - lam * u) / lam, a.2 - y' + Z a - Z (lam * u, y')) * q (lam * u, y') / lam := by
    have hmul := congrArg (fun z => lam * z) h1
    field_simp [hlam.ne'] at hmul
    linarith
  rw [h2, ← integral_const_mul]
  congr 1; ext u
  rw [← integral_const_mul]
  congr 1; ext y'
  have hsub : (a.1 - lam * u) / lam = a.1 / lam - u := by field_simp [hlam.ne']
  rw [hsub, mul_div_cancel₀ _ hlam.ne']
  field_simp [hlam.ne']

/-- Pointwise linearity of `Tcut ϱ d 1 P Z q a` in `q` for `d > 0`, global Lipschitz `Ze`
(`‖∇Ze‖ ≤ 1/4`), and bounded continuous `q₁, q₂` on `univ ×ˢ P.E`. -/
private lemma Tcut_linear_q (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {P : Profile} (hP : P.IsStrip)
    {Ze : ℝ × ℝ → ℝ} (hZe_cd : ContDiff ℝ (2 : ℕ) Ze)
    (hZe_bd : ∀ i ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze p‖ ≤ 1 / 4)
    {q₁ q₂ : ℝ × ℝ → ℝ} {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hq₁_cont : ContinuousOn q₁ (univ ×ˢ P.E)) (hq₂_cont : ContinuousOn q₂ (univ ×ˢ P.E))
    (hq₁_bd : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, |q₁ p| ≤ M₁)
    (hq₂_bd : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, |q₂ p| ≤ M₂)
    (t : ℝ) (a : ℝ × ℝ) :
    (∫ u, ∫ y' in P.E, Gcut ϱ d (a.1 - u, a.2 - y' + Ze a - Ze (u, y')) * (q₁ (u, y') + t * q₂ (u, y'))) =
      (∫ u, ∫ y' in P.E, Gcut ϱ d (a.1 - u, a.2 - y' + Ze a - Ze (u, y')) * q₁ (u, y')) +
      t * (∫ u, ∫ y' in P.E, Gcut ϱ d (a.1 - u, a.2 - y' + Ze a - Ze (u, y')) * q₂ (u, y')) := by
  have hE_meas : MeasurableSet P.E := by rw [profile_E_eq_union hP]; exact measurableSet_Icc.union measurableSet_Icc
  -- Lipschitz bound on `Ze` from `‖fderiv ℝ Ze‖ ≤ 1/4`
  have hZe_lip : ∀ p : ℝ × ℝ, |Ze a - Ze p| ≤ (1 / 4) * (|a.1 - p.1| + |a.2 - p.2|) := fun p => by
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := Ze) (s := univ)
      (fun x _ => hZe_cd.differentiable (by simp) x)
      (fun x _ => by simpa [norm_iteratedFDeriv_one] using hZe_bd 1 (by omega) x)
      convex_univ (mem_univ p) (mem_univ a)
    rw [Real.norm_eq_abs, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub] at hmv
    have hmax : max |a.1 - p.1| |a.2 - p.2| ≤ |a.1 - p.1| + |a.2 - p.2| :=
      max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
    linarith
  have hint_rpow : ∀ R : ℝ, 0 < R →
      Integrable ((Icc (-R) R).indicator (fun s : ℝ => |s| ^ (-(1 / 2 : ℝ)))) volume := fun R hR => by
    rw [integrable_indicator_iff measurableSet_Icc]
    have h1 : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume 0 R :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hpos : IntegrableOn (fun s : ℝ => |s| ^ (-(1 / 2 : ℝ))) (Icc 0 R) volume := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).1 h1).congr_fun
        (fun s hs => by rw [abs_of_pos hs.1]) measurableSet_Ioc
    have hneg : IntegrableOn (fun s : ℝ => |s| ^ (-(1 / 2 : ℝ))) (Icc (-R) 0) volume := by
      have hc := hpos.comp_neg
      have hpre : -Icc (0 : ℝ) R = Icc (-R) 0 := by
        ext s; simp only [Set.mem_neg, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      rw [hpre] at hc; simpa only [abs_neg] using hc
    rw [(Icc_union_Icc_eq_Icc (by linarith) hR.le).symm]; exact hneg.union hpos
  have hint_prod : ∀ (q : ℝ × ℝ → ℝ) (M : ℝ), 0 ≤ M → ContinuousOn q (univ ×ˢ P.E) →
      (∀ p ∈ (univ : Set ℝ) ×ˢ P.E, |q p| ≤ M) →
      Integrable (fun p : ℝ × ℝ => Gcut ϱ d (a.1 - p.1, a.2 - p.2 + Ze a - Ze p) * q p)
        (volume.prod (volume.restrict P.E)) := fun q M hM hq_cont hq_bd => by
    set R := |a.2| + P.hi + 1
    have hR : 0 < R := by have := hP.lo_pos.trans hP.lo_lt_hi; positivity
    have h1u : Integrable (fun u : ℝ => (Icc (-d) d).indicator (fun s : ℝ => |s| ^ (-(1 / 2 : ℝ))) (a.1 - u)) volume :=
      (hint_rpow d hd).comp_sub_left a.1
    have h1v : Integrable (fun y' : ℝ => (Icc (-R) R).indicator (fun s : ℝ => |s| ^ (-(1 / 2 : ℝ))) (a.2 - y'))
        (volume.restrict P.E) := ((hint_rpow R hR).comp_sub_left a.2).integrableOn
    have hdom := (h1u.mul_prod h1v).const_mul (M / (2 * π * √(2 / 5)))
    have hmeas_G : Measurable (fun p : ℝ × ℝ => Gcut ϱ d (a.1 - p.1, a.2 - p.2 + Ze a - Ze p)) :=
      (NearPot.Gcut_measurable ϱ d).comp
        (((continuous_const.sub continuous_fst).prodMk
          (((continuous_const.sub continuous_snd).add continuous_const).sub hZe_cd.continuous)).measurable)
    have hmeas_q : AEStronglyMeasurable q (volume.prod (volume.restrict P.E)) := by
      have hmeq : (volume : Measure ℝ).prod (volume.restrict P.E) = volume.restrict ((univ : Set ℝ) ×ˢ P.E) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      rw [hmeq]
      exact hq_cont.aestronglyMeasurable (MeasurableSet.univ.prod hE_meas)
    refine hdom.mono' (hmeas_G.aestronglyMeasurable.mul hmeas_q) ?_
    have hae_u : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict P.E)), p.1 ≠ a.1 :=
      Measure.quasiMeasurePreserving_fst.ae (by
        rw [ae_iff, show {x : ℝ | ¬x ≠ a.1} = {a.1} by ext x; simp]; exact measure_singleton (μ := (volume : Measure ℝ)) a.1)
    have hae_v : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict P.E)), p.2 ≠ a.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae (by
        rw [ae_iff, show {y : ℝ | ¬y ≠ a.2} = {a.2} by ext y; simp]; exact measure_singleton (μ := (volume : Measure ℝ)) a.2))
    have hae_E : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict P.E)), p.2 ∈ P.E :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)
    filter_upwards [hae_u, hae_v, hae_E] with p hpu hpv hpE
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d _)]
    have hq_p : |q p| ≤ M := hq_bd p ⟨mem_univ _, hpE⟩
    by_cases hdu : d ≤ |a.1 - p.1|
    · rw [NearPot.Gcut_eq_zero_of_abs_ge ϱ hd (Or.inl hdu), zero_mul]
      have hi1 : 0 ≤ (Icc (-d) d).indicator (fun s : ℝ => |s| ^ (-(1 / 2 : ℝ))) (a.1 - p.1) :=
        indicator_nonneg (fun _ _ => by positivity) _
      have hi2 : 0 ≤ (Icc (-R) R).indicator (fun s : ℝ => |s| ^ (-(1 / 2 : ℝ))) (a.2 - p.2) :=
        indicator_nonneg (fun _ _ => by positivity) _
      positivity
    · push Not at hdu
      have hmem_u : a.1 - p.1 ∈ Icc (-d) d := abs_le.1 hdu.le
      have hmem_v : a.2 - p.2 ∈ Icc (-R) R := abs_le.1 <| by
        have h1 : |a.2 - p.2| ≤ |a.2| + |p.2| := abs_sub _ _
        have h2 : |p.2| ≤ P.hi := hpE.2
        dsimp only [R]; linarith
      rw [indicator_of_mem hmem_u, indicator_of_mem hmem_v]
      set u := a.1 - p.1; set v := a.2 - p.2; set δ := Ze a - Ze p
      have hu0 : 0 < |u| := abs_pos.2 (sub_ne_zero.2 hpu.symm)
      have hv0 : 0 < |v| := abs_pos.2 (sub_ne_zero.2 hpv.symm)
      have hδ_le : |δ| ≤ (1 / 4) * (|u| + |v|) := hZe_lip p
      have hrad_lb : (1 / 5) * (u ^ 2 + v ^ 2) ≤ u ^ 2 + (v + δ) ^ 2 := by
        rcases le_total |v| (2 * |u|) with h1 | h1
        · nlinarith [sq_nonneg (v + δ), sq_abs u, sq_abs v]
        · have hδ_v : |δ| ≤ (3 / 8) * |v| := by linarith
          have hvd : (5 / 8) * |v| ≤ |v + δ| := by
            have := abs_sub_abs_le_abs_sub v (-δ); rw [sub_neg_eq_add, abs_neg] at this; linarith
          have hsq1 : ((5 / 8) * |v|) ^ 2 ≤ (v + δ) ^ 2 := by
            rw [← sq_abs (v + δ)]; exact pow_le_pow_left₀ (by positivity) hvd 2
          nlinarith [sq_abs u, sq_abs v]
      have hamgm : 2 * |u| * |v| ≤ u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]
      have hsq_lb : (2 / 5) * (|u| * |v|) ≤ u ^ 2 + (v + δ) ^ 2 := by linarith
      have hsqrt_lb : √(2 / 5) * (|u| ^ (1 / 2 : ℝ) * |v| ^ (1 / 2 : ℝ)) ≤ √(u ^ 2 + (v + δ) ^ 2) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity),
          ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt hsq_lb
      have hnum : ϱ.toFun (u / d) * ϱ.toFun ((v + δ) / d) ≤ 1 := by
        have r1 := ϱ.range (u / d); have r2 := ϱ.range ((v + δ) / d); nlinarith
      have hG_le : Gcut ϱ d (u, v + δ) ≤ (2 * π * √(2 / 5))⁻¹ * (|u| ^ (-(1 / 2 : ℝ)) * |v| ^ (-(1 / 2 : ℝ))) := by
        unfold Gcut
        have hden_pos : 0 < 2 * π * (√(2 / 5) * (|u| ^ (1 / 2 : ℝ) * |v| ^ (1 / 2 : ℝ))) := by positivity
        have hden_le : 2 * π * (√(2 / 5) * (|u| ^ (1 / 2 : ℝ) * |v| ^ (1 / 2 : ℝ))) ≤ 2 * π * √(u ^ 2 + (v + δ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsqrt_lb (by positivity)
        calc ϱ.toFun (u / d) * ϱ.toFun ((v + δ) / d) / (2 * π * √(u ^ 2 + (v + δ) ^ 2))
            ≤ 1 / (2 * π * √(u ^ 2 + (v + δ) ^ 2)) := div_le_div_of_nonneg_right hnum (by positivity)
          _ ≤ 1 / (2 * π * (√(2 / 5) * (|u| ^ (1 / 2 : ℝ) * |v| ^ (1 / 2 : ℝ)))) :=
              one_div_le_one_div_of_le hden_pos hden_le
          _ = (2 * π * √(2 / 5))⁻¹ * (|u| ^ (-(1 / 2 : ℝ)) * |v| ^ (-(1 / 2 : ℝ))) := by
              rw [rpow_neg hu0.le, rpow_neg hv0.le]; field_simp
      have harg_eq : a.2 - p.2 + Ze a - Ze p = v + δ := by dsimp only [v, δ]; ring
      rw [harg_eq]
      calc Gcut ϱ d (u, v + δ) * |q p|
          ≤ ((2 * π * √(2 / 5))⁻¹ * (|u| ^ (-(1 / 2 : ℝ)) * |v| ^ (-(1 / 2 : ℝ)))) * M :=
            mul_le_mul hG_le hq_p (abs_nonneg _) (by positivity)
        _ = M / (2 * π * √(2 / 5)) * (|u| ^ (-(1 / 2 : ℝ)) * |v| ^ (-(1 / 2 : ℝ))) := by ring
  have h1 := hint_prod q₁ M₁ hM₁ hq₁_cont hq₁_bd
  have h2 := hint_prod q₂ M₂ hM₂ hq₂_cont hq₂_bd
  have h12 : Integrable (fun p : ℝ × ℝ => Gcut ϱ d (a.1 - p.1, a.2 - p.2 + Ze a - Ze p) * (q₁ p + t * q₂ p))
      (volume.prod (volume.restrict P.E)) :=
    (h1.add (h2.const_mul t)).congr (Eventually.of_forall fun p => by dsimp only [Pi.add_apply]; ring)
  rw [← integral_prod _ h12, ← integral_prod _ h1, ← integral_prod _ h2]
  have hfun : (fun p : ℝ × ℝ => Gcut ϱ d (a.1 - p.1, a.2 - p.2 + Ze a - Ze p) * (q₁ p + t * q₂ p)) =
      fun p => Gcut ϱ d (a.1 - p.1, a.2 - p.2 + Ze a - Ze p) * q₁ p +
        t * (Gcut ϱ d (a.1 - p.1, a.2 - p.2 + Ze a - Ze p) * q₂ p) := funext fun _ => by ring
  rw [hfun, integral_add h1 (h2.const_mul t), integral_const_mul]

/-- For `Ze` globally `C²` (`‖D^i Ze‖ ≤ 1/4`) and `qe` globally `C¹` (`‖D^i qe‖ ≤ Mq`),
the cut-off differentiated potentials `d' ↦ deriv (fun x => Tcut_1 d' (x, a.2)) a.1` converge
pointwise as `d' → ∞` for every `a` with `a.2 ∈ P.E`. -/
private lemma dxT_one_tendsto_atTop (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {Ze qe : ℝ × ℝ → ℝ} (hZe_cd : ContDiff ℝ (2 : ℕ) Ze)
    (hZe_bd : ∀ i ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze p‖ ≤ 1 / 4)
    (hqe_cd : ContDiff ℝ (1 : ℕ) qe) {Mq : ℝ} (hMq_nn : 0 ≤ Mq)
    (hqe_bd : ∀ i ≤ 1, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i qe p‖ ≤ Mq)
    {a : ℝ × ℝ} (haE : a.2 ∈ P.E) :
    let D : ℝ → ℝ := fun d' => deriv (fun x =>
      ∫ x', ∫ y' in P.E, Gcut ϱ d' (x - x', a.2 - y' + Ze (x, a.2) - Ze (x', y')) * qe (x', y')) a.1
    ∃ L : ℝ, Tendsto D atTop (𝓝 L) := by
  intro D
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hhi : 0 < P.hi := hlo.trans hlt
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc
  obtain ⟨C_ker, hC_ker_pos, hKer⟩ := TailDxT.tailKernel_contDiff_and_bound ϱ hhi 0
  obtain ⟨hγ_cd, hγ_eq, hγ_bd, _⟩ := TailDxT.clampY_props hhi
  set d₀ : ℝ := max (4 * (P.hi + 1)) 12
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 12) (le_max_right _ _)
  -- Cauchy bound `|D d₁ - D d₂| ≤ C_ker * Mq * (12 * P.hi) / d₁` for `d₀ ≤ d₁ ≤ d₂`!
  have hcauchy : ∀ d₁ d₂ : ℝ, d₀ ≤ d₁ → d₁ ≤ d₂ → |D d₁ - D d₂| ≤ C_ker * Mq * (12 * P.hi) / d₁ := by
    intro d₁ d₂ hd₁ hd12
    have hd₁_pos : 0 < d₁ := lt_of_lt_of_le hd₀_pos hd₁
    have hd₂_pos : 0 < d₂ := lt_of_lt_of_le hd₁_pos hd12
    have hd₁_hi : 4 * (P.hi + 1) ≤ d₁ := (le_max_left _ _).trans hd₁
    have hd₂_hi : 4 * (P.hi + 1) ≤ d₂ := hd₁_hi.trans hd12
    let Kker : ℝ × ℝ → ℝ × ℝ → ℝ := fun x q' =>
      (2 * π)⁻¹ * (ϱ.toFun ((x.1 - q'.1) / d₁) - ϱ.toFun ((x.1 - q'.1) / d₂)) *
        TailDxT.invRad (x.1 - q'.1, TailDxT.clampY P.hi hhi x.2 - q'.2 + Ze (x.1, TailDxT.clampY P.hi hhi x.2) - Ze q')
    let G : ℝ × ℝ → ℝ := fun x => ∫ q' in (univ : Set ℝ) ×ˢ P.E, Kker x q' * qe q'
    have hE_sub : P.E ⊆ Icc (-P.hi) P.hi := by
      rw [hE_eq]; exact union_subset (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) le_rfl)
    have hconstE : IntegrableOn (fun _ : ℝ => (1 : ℝ)) P.E volume :=
      integrableOn_const (hs := ((measure_mono hE_sub).trans_lt measure_Icc_lt_top).ne)
    let B₀ : ℝ × ℝ → ℝ := fun q' => if |a.1 - q'.1| ≤ d₂ + 2 then (2 * π)⁻¹ * 2 * Mq else 0
    let B₁ : ℝ × ℝ → ℝ := fun q' => C_ker * (if |a.1 - q'.1| ≤ d₁ / 3 then 0 else (|a.1 - q'.1| ^ 2)⁻¹) * Mq
    have hB₀_int : IntegrableOn B₀ ((univ : Set ℝ) ×ˢ P.E) volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      have h1d : Integrable (fun u : ℝ => if |a.1 - u| ≤ d₂ + 2 then (2 * π)⁻¹ * 2 * Mq else 0) volume := by
        have heq : (fun u : ℝ => if |a.1 - u| ≤ d₂ + 2 then (2 * π)⁻¹ * 2 * Mq else 0) =
            (Icc (a.1 - (d₂ + 2)) (a.1 + (d₂ + 2))).indicator (fun _ => (2 * π)⁻¹ * 2 * Mq) := by
          ext u; by_cases h : |a.1 - u| ≤ d₂ + 2
          · have hm : u ∈ Icc (a.1 - (d₂ + 2)) (a.1 + (d₂ + 2)) := by have := abs_le.1 h; exact ⟨by linarith, by linarith⟩
            simp only [h, ↓reduceIte, indicator_of_mem hm]
          · have hm : u ∉ Icc (a.1 - (d₂ + 2)) (a.1 + (d₂ + 2)) := fun hm =>
              h (abs_le.2 ⟨by linarith [hm.2], by linarith [hm.1]⟩)
            simp only [h, ↓reduceIte, indicator_of_notMem hm]
        rw [heq, integrable_indicator_iff measurableSet_Icc]
        exact integrableOn_const (hs := measure_Icc_lt_top.ne)
      exact (h1d.mul_prod hconstE).congr (Eventually.of_forall fun _ => by dsimp only [B₀]; split_ifs <;> ring)
    have htail := FlatCut.tail_inv_sq_integrable_and_eq (show 0 < d₁ / 3 by positivity)
    have hB₁_int : IntegrableOn B₁ ((univ : Set ℝ) ×ˢ P.E) volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      exact (((htail.1.comp_sub_left a.1).const_mul (C_ker * Mq)).mul_prod hconstE).congr
        (Eventually.of_forall fun _ => by dsimp only [B₁]; split_ifs <;> ring)
    have hF_cd : ∀ q' : ℝ × ℝ, ContDiffOn ℝ (1 : ℕ) (fun x => Kker x q' * qe q') (Metric.ball a 1) := fun q' => by
      -- Only needed a.e., or for all `q'` with `|q'.2| ≤ P.hi` via `hKer`!
      -- Wait: `contDiffOn_ball_integral_of_dominated` asks `∀ q'`, so multiply by `(P.E).indicator 1 q'.2`!
      -- Actually `Kker` is smooth on `ball a 1` for EVERY `q'`, let's check via `|x.1 - q'.1| < d₁ / 2` vs `≠ 0`!
      refine (ContDiff.contDiffOn ?_).mul contDiffOn_const
      rw [contDiff_iff_contDiffAt]; intro x
      by_cases hlt_h : |x.1 - q'.1| < d₁ / 2
      · have hopen : IsOpen {p : ℝ × ℝ | |p.1 - q'.1| < d₁ / 2} :=
          isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
        have hloc : (fun p => Kker p q') =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hlt_h] with p hp
          have h1 : |(p.1 - q'.1) / d₁| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hd₁_pos, div_le_iff₀ hd₁_pos]; linarith
          have h2 : |(p.1 - q'.1) / d₂| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hd₂_pos, div_le_iff₀ hd₂_pos]; linarith
          dsimp only [Kker]; rw [ϱ.one _ h1, ϱ.one _ h2, sub_self, mul_zero, zero_mul]
        exact contDiffAt_const.congr_of_eventuallyEq hloc
      · push Not at hlt_h
        have hne : x.1 - q'.1 ≠ 0 := by intro h0; rw [h0, abs_zero] at hlt_h; linarith
        have hw : ContDiffAt ℝ (1 : ℕ) (fun p : ℝ × ℝ =>
            (2 * π)⁻¹ * (ϱ.toFun ((p.1 - q'.1) / d₁) - ϱ.toFun ((p.1 - q'.1) / d₂))) x :=
          (contDiff_const.mul ((ϱ.smooth.comp ((contDiff_fst.sub contDiff_const).div_const d₁)).sub
            (ϱ.smooth.comp ((contDiff_fst.sub contDiff_const).div_const d₂)))).of_le
              (WithTop.coe_le_coe.2 le_top) |>.contDiffAt
        have hg : ContDiffAt ℝ (1 : ℕ) (fun p : ℝ × ℝ =>
            (p.1 - q'.1, TailDxT.clampY P.hi hhi p.2 - q'.2 + Ze (p.1, TailDxT.clampY P.hi hhi p.2) - Ze q')) x :=
          (((contDiff_fst.sub contDiff_const).of_le (WithTop.coe_le_coe.2 le_top)).prodMk
            ((((hγ_cd.comp contDiff_snd).of_le (WithTop.coe_le_coe.2 le_top)).sub contDiff_const).add
              ((hZe_cd.of_le (by norm_cast)).comp ((contDiff_fst.prodMk (hγ_cd.comp contDiff_snd)).of_le
                (WithTop.coe_le_coe.2 le_top))) |>.sub contDiff_const)).contDiffAt
        have hinv : ContDiffAt ℝ (1 : ℕ) TailDxT.invRad
            (x.1 - q'.1, TailDxT.clampY P.hi hhi x.2 - q'.2 + Ze (x.1, TailDxT.clampY P.hi hhi x.2) - Ze q') :=
          (TailDxT.contDiffOn_invRad.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
            ((isOpen_ne.preimage continuous_fst).mem_nhds hne)
        exact hw.mul (ContDiffAt.comp (g := TailDxT.invRad) x hinv hg)
    have hF_meas : ∀ j ≤ 1, ∀ x ∈ Metric.ball a 1,
        AEStronglyMeasurable (fun q' : ℝ × ℝ => iteratedFDeriv ℝ j (fun p => Kker p q' * qe q') x)
          (volume.restrict ((univ : Set ℝ) ×ˢ P.E)) := fun j hj x _ => by
      -- Joint `C¹` of `(p, q') ↦ Kker p q'` gives continuous `q' ↦ iteratedFDeriv ℝ j (Kker · q') x`!
      let H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun z => Kker z.1 z.2
      have hH_cd : ContDiff ℝ (1 : ℕ) H := by
        rw [contDiff_iff_contDiffAt]; intro z
        by_cases hlt_h : |z.1.1 - z.2.1| < d₁ / 2
        · have hopen : IsOpen {p : (ℝ × ℝ) × (ℝ × ℝ) | |p.1.1 - p.2.1| < d₁ / 2} :=
            isOpen_lt (continuous_abs.comp ((continuous_fst.comp continuous_fst).sub
              (continuous_fst.comp continuous_snd))) continuous_const
          have hloc : H =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
            filter_upwards [hopen.mem_nhds hlt_h] with p hp
            have h1 : |(p.1.1 - p.2.1) / d₁| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hd₁_pos, div_le_iff₀ hd₁_pos]; linarith
            have h2 : |(p.1.1 - p.2.1) / d₂| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hd₂_pos, div_le_iff₀ hd₂_pos]; linarith
            dsimp only [H, Kker]; rw [ϱ.one _ h1, ϱ.one _ h2, sub_self, mul_zero, zero_mul]
          exact contDiffAt_const.congr_of_eventuallyEq hloc
        · push Not at hlt_h
          have hne : z.1.1 - z.2.1 ≠ 0 := by intro h0; rw [h0, abs_zero] at hlt_h; linarith
          have hdiff : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1 - p.2.1) :=
            (contDiff_fst.comp contDiff_fst).sub (contDiff_fst.comp contDiff_snd)
          have hw : ContDiffAt ℝ (1 : ℕ) (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
              (2 * π)⁻¹ * (ϱ.toFun ((p.1.1 - p.2.1) / d₁) - ϱ.toFun ((p.1.1 - p.2.1) / d₂))) z :=
            (contDiff_const.mul ((ϱ.smooth.comp (hdiff.div_const d₁)).sub
              (ϱ.smooth.comp (hdiff.div_const d₂)))).of_le (WithTop.coe_le_coe.2 le_top) |>.contDiffAt
          have hg : ContDiffAt ℝ (1 : ℕ) (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
              (p.1.1 - p.2.1, TailDxT.clampY P.hi hhi p.1.2 - p.2.2 +
                Ze (p.1.1, TailDxT.clampY P.hi hhi p.1.2) - Ze p.2)) z :=
            ((hdiff.of_le (WithTop.coe_le_coe.2 le_top)).prodMk
              ((((hγ_cd.comp (contDiff_snd.comp contDiff_fst)).of_le (WithTop.coe_le_coe.2 le_top)).sub
                ((contDiff_snd.comp contDiff_snd).of_le (WithTop.coe_le_coe.2 le_top))).add
                ((hZe_cd.of_le (by norm_cast)).comp
                  (((contDiff_fst.comp contDiff_fst).prodMk (hγ_cd.comp (contDiff_snd.comp contDiff_fst))).of_le
                    (WithTop.coe_le_coe.2 le_top))) |>.sub
                ((hZe_cd.of_le (by norm_cast)).comp (contDiff_snd.of_le (WithTop.coe_le_coe.2 le_top))))).contDiffAt
          have hinv : ContDiffAt ℝ (1 : ℕ) TailDxT.invRad
              (z.1.1 - z.2.1, TailDxT.clampY P.hi hhi z.1.2 - z.2.2 +
                Ze (z.1.1, TailDxT.clampY P.hi hhi z.1.2) - Ze z.2) :=
            (TailDxT.contDiffOn_invRad.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
              ((isOpen_ne.preimage continuous_fst).mem_nhds hne)
          exact hw.mul (ContDiffAt.comp (g := TailDxT.invRad) z hinv hg)
      let inlL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) := ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)
      have hslice : ∀ q' : ℝ × ℝ, iteratedFDeriv ℝ j (fun p => Kker p q' * qe q') x =
          qe q' • ((iteratedFDeriv ℝ j H (x, q')).compContinuousLinearMap (fun _ => inlL)) := fun q' => by
        have hK_cd : ContDiff ℝ (1 : ℕ) (fun p : ℝ × ℝ => H (p, q')) :=
          hH_cd.comp (contDiff_id.prodMk contDiff_const)
        have hsm : (fun p : ℝ × ℝ => Kker p q' * qe q') = fun p => qe q' • H (p, q') :=
          funext fun p => by simp [H, smul_eq_mul, mul_comm]
        rw [hsm, iteratedFDeriv_const_smul_apply' ((hK_cd.of_le (by exact_mod_cast hj)).contDiffAt)]
        congr 1
        have heq : (fun p : ℝ × ℝ => H (p, q')) = (fun z => H (z + ((0 : ℝ × ℝ), q'))) ∘ ⇑inlL := by
          ext p; simp [inlL]
        rw [heq]
        have hcomp := inlL.iteratedFDeriv_comp_right
          (f := fun z => H (z + ((0 : ℝ × ℝ), q')))
          ((hH_cd.comp (contDiff_id.add (contDiff_const (c := ((0 : ℝ × ℝ), q'))))).of_le (by exact_mod_cast hj))
          (x := x) (i := j) le_rfl
        rw [hcomp, iteratedFDeriv_comp_add_right]
        have hpt : inlL x + ((0 : ℝ × ℝ), q') = (x, q') := by ext <;> simp [inlL]
        rw [hpt]
      have hH_cont : Continuous (fun q' : ℝ × ℝ =>
          (iteratedFDeriv ℝ j H (x, q')).compContinuousLinearMap (fun _ => inlL)) :=
        (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j => inlL)).continuous.comp
          ((hH_cd.continuous_iteratedFDeriv (by exact_mod_cast hj)).comp (continuous_const.prodMk continuous_id))
      simp_rw [hslice]
      exact (hqe_cd.continuous.smul hH_cont).aestronglyMeasurable
    have hF_bd0 : ∀ᵐ q' ∂(volume.restrict ((univ : Set ℝ) ×ˢ P.E)), ∀ x ∈ Metric.ball a 1,
        ‖Kker x q' * qe q'‖ ≤ B₀ q' := by
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hE_meas)] with q' hq' x hx
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := (hKer hd₁ hd12 hZe_cd hZe_bd q' hq'.2.2).2.1 a x hx
      have h2 : |qe q'| ≤ Mq := by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hqe_bd 0 (Nat.zero_le 1) q'
      exact (mul_le_mul h1 h2 (abs_nonneg _) (by split_ifs <;> positivity)).trans_eq (by dsimp only [B₀]; split_ifs <;> ring)
    have hF_bd1 : ∀ j, 1 ≤ j → j ≤ 1 → ∀ᵐ q' ∂(volume.restrict ((univ : Set ℝ) ×ˢ P.E)), ∀ x ∈ Metric.ball a 1,
        ‖iteratedFDeriv ℝ j (fun p => Kker p q' * qe q') x‖ ≤ B₁ q' := fun j hj1 hj2 => by
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hE_meas)] with q' hq' x hx
      have hK_cd := (hKer hd₁ hd12 hZe_cd hZe_bd q' hq'.2.2).1
      have hsm : (fun p : ℝ × ℝ => Kker p q' * qe q') = fun p => qe q' • Kker p q' :=
        funext fun p => by simp [smul_eq_mul, mul_comm]
      rw [hsm, iteratedFDeriv_const_smul_apply' ((hK_cd.of_le (by exact_mod_cast hj2)).contDiffAt), norm_smul, Real.norm_eq_abs]
      have h1 := (hKer hd₁ hd12 hZe_cd hZe_bd q' hq'.2.2).2.2 a x hx j hj1 hj2
      have h2 : |qe q'| ≤ Mq := by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hqe_bd 0 (Nat.zero_le 1) q'
      calc |qe q'| * ‖iteratedFDeriv ℝ j (fun p => Kker p q') x‖
          ≤ Mq * (C_ker * (if |a.1 - q'.1| ≤ d₁ / 3 then 0 else (|a.1 - q'.1| ^ 2)⁻¹)) :=
            mul_le_mul h2 h1 (norm_nonneg _) hMq_nn
        _ = B₁ q' := by dsimp only [B₁]; ring
    obtain ⟨hG_cd, _, hG_bd1⟩ := TailDxT.contDiffOn_ball_integral_of_dominated hB₀_int hB₁_int zero_lt_one 1
      (fun x q' => Kker x q' * qe q') hF_cd hF_meas hF_bd0 hF_bd1
    -- Identify `G (x, a.2) = T d₁ (x, a.2) - T d₂ (x, a.2)` for `|x - a.1| < 1`
    have hG_eq : ∀ x : ℝ, |x - a.1| < 1 →
        G (x, a.2) =
          (∫ x', ∫ y' in P.E, Gcut ϱ d₁ (x - x', a.2 - y' + Ze (x, a.2) - Ze (x', y')) * qe (x', y')) -
          (∫ x', ∫ y' in P.E, Gcut ϱ d₂ (x - x', a.2 - y' + Ze (x, a.2) - Ze (x', y')) * qe (x', y')) := by
      intro x hx
      have hcl : TailDxT.clampY P.hi hhi a.2 = a.2 := hγ_eq a.2 (by linarith [haE.2])
      have hG_sub : ∀ d' : ℝ, 4 * (P.hi + 1) ≤ d' →
          Integrable (fun p : ℝ × ℝ => Gcut ϱ d' (x - p.1, a.2 - p.2 + Ze (x, a.2) - Ze p) * qe p)
            (volume.prod (volume.restrict P.E)) := fun d' hd' => by
        have hd'_pos : 0 < d' := by linarith
        -- Use the exact integrability from `Tcut_linear_q` (via `t = 0` or direct bound)!
        -- Wait: we only need `Gcut_eq` on `P.E` and integrability of `Kker * qe` + `Gcut d' * qe`!
        have h1u : Integrable (fun u : ℝ => (Icc (-d') d').indicator (fun s : ℝ => |s| ^ (-(1 / 2 : ℝ))) (x - u)) volume := by
          have hint_r : Integrable ((Icc (-d') d').indicator (fun s : ℝ => |s| ^ (-(1 / 2 : ℝ)))) volume := by
            rw [integrable_indicator_iff measurableSet_Icc]
            have h1 : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume 0 d' :=
              intervalIntegral.intervalIntegrable_rpow' (by norm_num)
            have hpos : IntegrableOn (fun s : ℝ => |s| ^ (-(1 / 2 : ℝ))) (Icc 0 d') volume := by
              rw [integrableOn_Icc_iff_integrableOn_Ioc]
              exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hd'_pos.le).1 h1).congr_fun
                (fun s hs => by rw [abs_of_pos hs.1]) measurableSet_Ioc
            have hneg : IntegrableOn (fun s : ℝ => |s| ^ (-(1 / 2 : ℝ))) (Icc (-d') 0) volume := by
              have hc := hpos.comp_neg
              have hpre : -Icc (0 : ℝ) d' = Icc (-d') 0 := by
                ext s; simp only [Set.mem_neg, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
              rw [hpre] at hc; simpa only [abs_neg] using hc
            rw [(Icc_union_Icc_eq_Icc (by linarith) hd'_pos.le).symm]; exact hneg.union hpos
          exact hint_r.comp_sub_left x
        set R := |a.2| + P.hi + 1
        have hR : 0 < R := by positivity
        have h1v : Integrable (fun y' : ℝ => (Icc (-R) R).indicator (fun s : ℝ => |s| ^ (-(1 / 2 : ℝ))) (a.2 - y'))
            (volume.restrict P.E) := by
          have hint_r : Integrable ((Icc (-R) R).indicator (fun s : ℝ => |s| ^ (-(1 / 2 : ℝ)))) volume := by
            rw [integrable_indicator_iff measurableSet_Icc]
            have h1 : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume 0 R :=
              intervalIntegral.intervalIntegrable_rpow' (by norm_num)
            have hpos : IntegrableOn (fun s : ℝ => |s| ^ (-(1 / 2 : ℝ))) (Icc 0 R) volume := by
              rw [integrableOn_Icc_iff_integrableOn_Ioc]
              exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).1 h1).congr_fun
                (fun s hs => by rw [abs_of_pos hs.1]) measurableSet_Ioc
            have hneg : IntegrableOn (fun s : ℝ => |s| ^ (-(1 / 2 : ℝ))) (Icc (-R) 0) volume := by
              have hc := hpos.comp_neg
              have hpre : -Icc (0 : ℝ) R = Icc (-R) 0 := by
                ext s; simp only [Set.mem_neg, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
              rw [hpre] at hc; simpa only [abs_neg] using hc
            rw [(Icc_union_Icc_eq_Icc (by linarith) hR.le).symm]; exact hneg.union hpos
          exact (hint_r.comp_sub_left a.2).integrableOn
        have hmeas_G : Measurable (fun p : ℝ × ℝ => Gcut ϱ d' (x - p.1, a.2 - p.2 + Ze (x, a.2) - Ze p)) :=
          (NearPot.Gcut_measurable ϱ d').comp
            (((continuous_const.sub continuous_fst).prodMk
              (((continuous_const.sub continuous_snd).add continuous_const).sub hZe_cd.continuous)).measurable)
        refine ((h1u.mul_prod h1v).const_mul (Mq / (2 * π * √(2 / 5)))).mono'
          (hmeas_G.aestronglyMeasurable.mul hqe_cd.continuous.aestronglyMeasurable) ?_
        have hae_u : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict P.E)), p.1 ≠ x :=
          Measure.quasiMeasurePreserving_fst.ae (by
            rw [ae_iff, show {u : ℝ | ¬u ≠ x} = {x} by ext u; simp]; exact measure_singleton (μ := (volume : Measure ℝ)) x)
        have hae_v : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict P.E)), p.2 ≠ a.2 :=
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae (by
            rw [ae_iff, show {y : ℝ | ¬y ≠ a.2} = {a.2} by ext y; simp]; exact measure_singleton (μ := (volume : Measure ℝ)) a.2))
        have hae_E : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict P.E)), p.2 ∈ P.E :=
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)
        filter_upwards [hae_u, hae_v, hae_E] with p hpu hpv hpE
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d' _)]
        have hq_p : |qe p| ≤ Mq := by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hqe_bd 0 (Nat.zero_le 1) p
        by_cases hdu : d' ≤ |x - p.1|
        · rw [NearPot.Gcut_eq_zero_of_abs_ge ϱ hd'_pos (Or.inl hdu), zero_mul]
          have hi1 : 0 ≤ (Icc (-d') d').indicator (fun s : ℝ => |s| ^ (-(1 / 2 : ℝ))) (x - p.1) :=
            indicator_nonneg (fun _ _ => by positivity) _
          have hi2 : 0 ≤ (Icc (-R) R).indicator (fun s : ℝ => |s| ^ (-(1 / 2 : ℝ))) (a.2 - p.2) :=
            indicator_nonneg (fun _ _ => by positivity) _
          positivity
        · push Not at hdu
          have hmem_u : x - p.1 ∈ Icc (-d') d' := abs_le.1 hdu.le
          have hmem_v : a.2 - p.2 ∈ Icc (-R) R := abs_le.1 <| by
            have := abs_sub a.2 p.2; have := hpE.2; dsimp only [R]; linarith
          rw [indicator_of_mem hmem_u, indicator_of_mem hmem_v]
          set u := x - p.1; set v := a.2 - p.2; set δ := Ze (x, a.2) - Ze p
          have hu0 : 0 < |u| := abs_pos.2 (sub_ne_zero.2 hpu.symm)
          have hv0 : 0 < |v| := abs_pos.2 (sub_ne_zero.2 hpv.symm)
          have hδ_le : |δ| ≤ (1 / 4) * (|u| + |v|) := by
            have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := Ze) (s := univ)
              (fun z _ => hZe_cd.differentiable (by simp) z)
              (fun z _ => by simpa [norm_iteratedFDeriv_one] using hZe_bd 1 (by omega) z)
              convex_univ (mem_univ p) (mem_univ (x, a.2))
            rw [Real.norm_eq_abs, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub] at hmv
            have hmax : max |u| |v| ≤ |u| + |v| :=
              max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
            linarith
          have hrad_lb : (1 / 5) * (u ^ 2 + v ^ 2) ≤ u ^ 2 + (v + δ) ^ 2 := by
            rcases le_total |v| (2 * |u|) with h1 | h1
            · nlinarith [sq_nonneg (v + δ), sq_abs u, sq_abs v]
            · have hδ_v : |δ| ≤ (3 / 8) * |v| := by linarith
              have hvd : (5 / 8) * |v| ≤ |v + δ| := by
                have := abs_sub_abs_le_abs_sub v (-δ); rw [sub_neg_eq_add, abs_neg] at this; linarith
              have hsq1 : ((5 / 8) * |v|) ^ 2 ≤ (v + δ) ^ 2 := by
                rw [← sq_abs (v + δ)]; exact pow_le_pow_left₀ (by positivity) hvd 2
              nlinarith [sq_abs u, sq_abs v]
          have hsq_lb : (2 / 5) * (|u| * |v|) ≤ u ^ 2 + (v + δ) ^ 2 := by
            nlinarith [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]
          have hsqrt_lb : √(2 / 5) * (|u| ^ (1 / 2 : ℝ) * |v| ^ (1 / 2 : ℝ)) ≤ √(u ^ 2 + (v + δ) ^ 2) := by
            rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity),
              ← Real.sqrt_mul (by positivity)]
            exact Real.sqrt_le_sqrt hsq_lb
          have hnum : ϱ.toFun (u / d') * ϱ.toFun ((v + δ) / d') ≤ 1 := by
            have r1 := ϱ.range (u / d'); have r2 := ϱ.range ((v + δ) / d'); nlinarith
          have hG_le : Gcut ϱ d' (u, v + δ) ≤ (2 * π * √(2 / 5))⁻¹ * (|u| ^ (-(1 / 2 : ℝ)) * |v| ^ (-(1 / 2 : ℝ))) := by
            unfold Gcut
            have hden_pos : 0 < 2 * π * (√(2 / 5) * (|u| ^ (1 / 2 : ℝ) * |v| ^ (1 / 2 : ℝ))) := by positivity
            have hden_le : 2 * π * (√(2 / 5) * (|u| ^ (1 / 2 : ℝ) * |v| ^ (1 / 2 : ℝ))) ≤ 2 * π * √(u ^ 2 + (v + δ) ^ 2) :=
              mul_le_mul_of_nonneg_left hsqrt_lb (by positivity)
            calc ϱ.toFun (u / d') * ϱ.toFun ((v + δ) / d') / (2 * π * √(u ^ 2 + (v + δ) ^ 2))
                ≤ 1 / (2 * π * √(u ^ 2 + (v + δ) ^ 2)) := div_le_div_of_nonneg_right hnum (by positivity)
              _ ≤ 1 / (2 * π * (√(2 / 5) * (|u| ^ (1 / 2 : ℝ) * |v| ^ (1 / 2 : ℝ)))) :=
                  one_div_le_one_div_of_le hden_pos hden_le
              _ = (2 * π * √(2 / 5))⁻¹ * (|u| ^ (-(1 / 2 : ℝ)) * |v| ^ (-(1 / 2 : ℝ))) := by
                  rw [rpow_neg hu0.le, rpow_neg hv0.le]; field_simp
          have harg_eq : a.2 - p.2 + Ze (x, a.2) - Ze p = v + δ := by dsimp only [v, δ]; ring
          rw [harg_eq]
          calc Gcut ϱ d' (u, v + δ) * |qe p|
              ≤ ((2 * π * √(2 / 5))⁻¹ * (|u| ^ (-(1 / 2 : ℝ)) * |v| ^ (-(1 / 2 : ℝ)))) * Mq :=
                mul_le_mul hG_le hq_p (abs_nonneg _) (by positivity)
            _ = Mq / (2 * π * √(2 / 5)) * (|u| ^ (-(1 / 2 : ℝ)) * |v| ^ (-(1 / 2 : ℝ))) := by ring
      have hi1 := hG_sub d₁ hd₁_hi
      have hi2 := hG_sub d₂ hd₂_hi
      rw [← integral_prod _ hi1, ← integral_prod _ hi2, ← integral_sub hi1 hi2]
      dsimp only [G]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      refine integral_congr_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with q' hq'
      have harg_bd : |a.2 - q'.2 + Ze (x, a.2) - Ze q'| ≤ 2 * P.hi + 1 / 2 := by
        have hz1 : |Ze (x, a.2)| ≤ 1 / 4 := by
          simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hZe_bd 0 (Nat.zero_le 2) (x, a.2)
        have hz2 : |Ze q'| ≤ 1 / 4 := by
          simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hZe_bd 0 (Nat.zero_le 2) q'
        have ha2 : |a.2| ≤ P.hi := haE.2
        have hq2 : |q'.2| ≤ P.hi := hq'.2
        calc |a.2 - q'.2 + Ze (x, a.2) - Ze q'|
            ≤ |a.2 - q'.2| + |Ze (x, a.2) - Ze q'| := by
              rw [show a.2 - q'.2 + Ze (x, a.2) - Ze q' = (a.2 - q'.2) + (Ze (x, a.2) - Ze q') by ring]
              exact abs_add_le _ _
          _ ≤ (|a.2| + |q'.2|) + (|Ze (x, a.2)| + |Ze q'|) := add_le_add (abs_sub _ _) (abs_sub _ _)
          _ ≤ 2 * P.hi + 1 / 2 := by linarith
      have hϱ1 : ϱ.toFun ((a.2 - q'.2 + Ze (x, a.2) - Ze q') / d₁) = 1 :=
        ϱ.one _ (by rw [abs_div, abs_of_pos hd₁_pos, div_le_iff₀ hd₁_pos]; linarith)
      have hϱ2 : ϱ.toFun ((a.2 - q'.2 + Ze (x, a.2) - Ze q') / d₂) = 1 :=
        ϱ.one _ (by rw [abs_div, abs_of_pos hd₂_pos, div_le_iff₀ hd₂_pos]; linarith)
      dsimp only [Kker, Gcut]
      rw [hcl, hϱ1, hϱ2, TailDxT.invRad_eq_inv_sqrt]; ring
    have hdiff1 : DifferentiableAt ℝ (fun x =>
        ∫ x', ∫ y' in P.E, Gcut ϱ d₁ (x - x', a.2 - y' + Ze (x, a.2) - Ze (x', y')) * qe (x', y')) a.1 := by
      have h := TailDxT.Tcut_differentiableAt_x ϱ hlo hlt hd₁_hi hZe_cd hZe_bd hqe_cd hMq_nn hqe_bd haE.2
      rwa [← hE_eq] at h
    have hdiff2 : DifferentiableAt ℝ (fun x =>
        ∫ x', ∫ y' in P.E, Gcut ϱ d₂ (x - x', a.2 - y' + Ze (x, a.2) - Ze (x', y')) * qe (x', y')) a.1 := by
      have h := TailDxT.Tcut_differentiableAt_x ϱ hlo hlt hd₂_hi hZe_cd hZe_bd hqe_cd hMq_nn hqe_bd haE.2
      rwa [← hE_eq] at h
    have hG_deriv : deriv (fun x => G (x, a.2)) a.1 = D d₁ - D d₂ := by
      have hloc : (fun x => G (x, a.2)) =ᶠ[𝓝 a.1] fun x =>
          (∫ x', ∫ y' in P.E, Gcut ϱ d₁ (x - x', a.2 - y' + Ze (x, a.2) - Ze (x', y')) * qe (x', y')) -
          (∫ x', ∫ y' in P.E, Gcut ϱ d₂ (x - x', a.2 - y' + Ze (x, a.2) - Ze (x', y')) * qe (x', y')) := by
        filter_upwards [Metric.ball_mem_nhds a.1 zero_lt_one] with x hx
        rw [Metric.mem_ball, Real.dist_eq] at hx
        exact hG_eq x hx
      rw [hloc.deriv_eq, deriv_fun_sub hdiff1 hdiff2]
    have hG_fderiv : |deriv (fun x => G (x, a.2)) a.1| ≤ ‖iteratedFDeriv ℝ 1 G a‖ := by
      have hfd : HasFDerivAt G (fderiv ℝ G a) a :=
        ((hG_cd.differentiableOn (by simp) a (Metric.mem_ball_self zero_lt_one)).differentiableAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).hasFDerivAt
      have hl : HasDerivAt (fun x : ℝ => (x, a.2)) ((1 : ℝ), (0 : ℝ)) a.1 :=
        (hasDerivAt_id a.1).prodMk (hasDerivAt_const a.1 a.2)
      have hcomp : HasDerivAt (fun x => G (x, a.2)) (fderiv ℝ G a (1, 0)) a.1 := by
        simpa [Function.comp_def] using HasFDerivAt.comp_hasDerivAt a.1 hfd hl
      have hd : deriv (fun x => G (x, a.2)) a.1 = fderiv ℝ G a (1, 0) := hcomp.deriv
      rw [hd, norm_iteratedFDeriv_one, ← Real.norm_eq_abs]
      calc ‖fderiv ℝ G a (1, 0)‖ ≤ ‖fderiv ℝ G a‖ * ‖((1 : ℝ), (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ G a‖ := by simp [Prod.norm_def]
    have hB1_eval : (∫ q' in (univ : Set ℝ) ×ˢ P.E, B₁ q') ≤ C_ker * Mq * (12 * P.hi) / d₁ := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      have hrew : (fun q' : ℝ × ℝ => B₁ q') =
          fun q' => (C_ker * Mq * (if |a.1 - q'.1| ≤ d₁ / 3 then (0 : ℝ) else (|a.1 - q'.1| ^ 2)⁻¹)) * (1 : ℝ) :=
        funext fun _ => by dsimp only [B₁]; split_ifs <;> ring
      rw [hrew, integral_prod_mul (f := fun u : ℝ =>
        C_ker * Mq * (if |a.1 - u| ≤ d₁ / 3 then (0 : ℝ) else (|a.1 - u| ^ 2)⁻¹)) (g := fun _ : ℝ => (1 : ℝ)),
        integral_const_mul]
      have h1d_eq : (∫ u : ℝ, if |a.1 - u| ≤ d₁ / 3 then (0 : ℝ) else (|a.1 - u| ^ 2)⁻¹) = 2 / (d₁ / 3) := by
        rw [← htail.2]
        exact integral_sub_left_eq_self (fun u : ℝ => if |u| ≤ d₁ / 3 then (0 : ℝ) else (|u| ^ 2)⁻¹) volume a.1
      have hE_vol : (∫ _ in P.E, (1 : ℝ)) ≤ 2 * P.hi := by
        rw [setIntegral_const, smul_eq_mul, mul_one]
        have hsub : P.E ⊆ Icc (-P.hi) P.hi := by
          rw [hE_eq]; exact union_subset (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) le_rfl)
        have hle : volume.real P.E ≤ volume.real (Icc (-P.hi) P.hi) :=
          measureReal_mono hsub measure_Icc_lt_top.ne
        rw [Real.volume_real_Icc_of_le (by linarith)] at hle
        linarith
      rw [h1d_eq]
      calc C_ker * Mq * (2 / (d₁ / 3)) * (∫ _ in P.E, (1 : ℝ))
          ≤ C_ker * Mq * (2 / (d₁ / 3)) * (2 * P.hi) :=
            mul_le_mul_of_nonneg_left hE_vol (by positivity)
        _ = C_ker * Mq * (12 * P.hi) / d₁ := by field_simp; ring
    rw [← hG_deriv]
    exact hG_fderiv.trans ((hG_bd1 1 le_rfl le_rfl a (Metric.mem_ball_self zero_lt_one)).trans hB1_eval)
  -- Complete metric space `ℝ`: Cauchy filter `map D atTop` converges!
  have hmap_cauchy : Cauchy (Filter.map D atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
    set d₁ := max d₀ (C_ker * Mq * (12 * P.hi) / (ε / 2) + 1)
    have hd₁_ge : d₀ ≤ d₁ := le_max_left _ _
    have hd₁_pos : 0 < d₁ := lt_of_lt_of_le hd₀_pos hd₁_ge
    refine ⟨D '' Ici d₁, image_mem_map (mem_atTop d₁), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [Real.dist_eq]
    have h1 := hcauchy d₁ x hd₁_ge hx
    have h2 := hcauchy d₁ y hd₁_ge hy
    have hbd : C_ker * Mq * (12 * P.hi) / d₁ < ε / 2 := by
      rw [div_lt_iff₀ hd₁_pos]
      have hle : C_ker * Mq * (12 * P.hi) / (ε / 2) + 1 ≤ d₁ := le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_left hle (half_pos hε).le
      have hsimp : ε / 2 * (C_ker * Mq * (12 * P.hi) / (ε / 2) + 1) = C_ker * Mq * (12 * P.hi) + ε / 2 := by
        field_simp
      linarith
    calc |D x - D y| = |(D x - D d₁) + (D d₁ - D y)| := by ring_nf
      _ ≤ |D x - D d₁| + |D d₁ - D y| := abs_add_le _ _
      _ = |D d₁ - D x| + |D d₁ - D y| := by rw [abs_sub_comm (D x) (D d₁)]
      _ ≤ C_ker * Mq * (12 * P.hi) / d₁ + C_ker * Mq * (12 * P.hi) / d₁ := add_le_add h1 h2
      _ < ε := by linarith
  obtain ⟨L, hL⟩ := CompleteSpace.complete hmap_cauchy
  exact ⟨L, hL⟩

/-- Helper: global `C¹` bound for a `PerX N` `ContDiffOn ℝ 1` function on `univ ×ˢ P.E`. -/
private lemma c1_bdd_of_perX_contDiffOn {P : Profile} (hP : P.IsStrip) {N' : ℝ} (hN' : 0 < N')
    {q : ℝ × ℝ → ℝ} (hq_per : PerX N' q) (hq_cd : ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i ≤ 1, ∀ p ∈ (univ : Set ℝ) ×ˢ P.E,
      ‖iteratedFDerivWithin ℝ i q (univ ×ˢ P.E) p‖ ≤ M := by
  have hP_pos : 0 < 2 * π * N' := by positivity
  have hK : IsCompact (Icc (0 : ℝ) (2 * π * N') ×ˢ P.E) := isCompact_Icc.prod (isCompact_symE hP.lo_pos)
  have huE : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := uniqueDiffOn_univ_prod_E hP
  obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn
    ((hq_cd.continuousOn_iteratedFDerivWithin (m := 0) (by simp) huE).norm.mono
      (prod_mono (subset_univ _) subset_rfl))
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn
    ((hq_cd.continuousOn_iteratedFDerivWithin (m := 1) le_rfl huE).norm.mono
      (prod_mono (subset_univ _) subset_rfl))
  refine ⟨max 0 (max M0 M1), le_max_left _ _, fun i hi p hp => ?_⟩
  let k : ℤ := ⌊p.1 / (2 * π * N')⌋
  let r : ℝ := p.1 - k * (2 * π * N')
  have hr0 : 0 ≤ r := by
    have := (le_div_iff₀ hP_pos).1 (Int.floor_le (p.1 / (2 * π * N'))); dsimp only [r]; linarith
  have hrP : r ≤ 2 * π * N' := by
    have := (div_lt_iff₀ hP_pos).1 (Int.lt_floor_add_one (p.1 / (2 * π * N'))); dsimp only [r]; linarith
  have hper_shift : ∀ w : ℝ × ℝ, q (w + (k * (2 * π * N'), (0 : ℝ))) = q w := fun w => by
    have hp_per : Function.Periodic (fun x => q (x, w.2)) (2 * π * N') := fun x => hq_per (x, w.2)
    simpa [Prod.add_def, zsmul_eq_mul, add_comm] using hp_per.int_mul k w.1
  have hvadd_eq : ((k * (2 * π * N'), (0 : ℝ)) +ᵥ ((univ : Set ℝ) ×ˢ P.E)) = (univ : Set ℝ) ×ˢ P.E := by
    ext w; constructor
    · rintro ⟨v, ⟨_, hvE⟩, rfl⟩; exact ⟨trivial, by simpa using hvE⟩
    · rintro ⟨_, hwE⟩; exact ⟨(w.1 - k * (2 * π * N'), w.2), ⟨trivial, hwE⟩, by ext <;> simp⟩
  have hder_shift : iteratedFDerivWithin ℝ i q (univ ×ˢ P.E) p =
      iteratedFDerivWithin ℝ i q (univ ×ˢ P.E) (r, p.2) := by
    have hcomp := iteratedFDerivWithin_comp_add_right (𝕜 := ℝ) (n := i) (f := q)
      (s := (univ : Set ℝ) ×ˢ P.E) (a := (k * (2 * π * N'), (0 : ℝ))) (x := (r, p.2))
    rw [hvadd_eq] at hcomp
    have hfn : (fun w : ℝ × ℝ => q (w + (k * (2 * π * N'), (0 : ℝ)))) = q := funext hper_shift
    rw [hfn] at hcomp
    have hpt : (r, p.2) + (k * (2 * π * N'), (0 : ℝ)) = p := by ext <;> simp [r]
    rw [hpt] at hcomp; exact hcomp.symm
  rw [hder_shift]
  have hrp_K : (r, p.2) ∈ Icc (0 : ℝ) (2 * π * N') ×ˢ P.E := ⟨⟨hr0, hrP⟩, hp.2⟩
  interval_cases i
  · have h1 := hM0 (r, p.2) hrp_K
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
  · have h1 := hM1 (r, p.2) hrp_K
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))

/-! ### 3. Unconditional discharge of `JoinB4` -/

/-- Complete, unconditional proof of all three fields of `SQG.Nonlinear.JoinB4 ϱ S m` for `m ≥ 8`. -/
theorem joinB4_proved (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (m : ℕ) (hm : 8 ≤ m) : JoinB4 ϱ S m := by
  have hlo : 0 < S.P.lo := hS.strip.lo_pos
  have hlt : S.P.lo < S.P.hi := hS.strip.lo_lt_hi
  have hE_eq : S.P.E = Icc (-S.P.hi) (-S.P.lo) ∪ Icc S.P.lo S.P.hi := profile_E_eq_union hS.strip
  refine ⟨?_, ?_, ?_⟩
  · -- Field 1: `hm_c1` (`H^4 ↪ C¹` on `univ ×ˢ S.P.E`)
    intro N i f A hN hi4 hper hcont hhm
    exact cyl_hm_contDiffOn_one hlo hlt hN hi4 hper hcont hhm
  · -- Field 2: `liftZ_cont`
    intro lv lamf q Pv N Ap α β hL1 hlv htuned hN hAp
    exact liftZ_continuousOn hS lv lamf q Pv N Ap α β hL1 hlv htuned hN hAp
  · -- Field 3: `lateRHS_lin`
    intro C₀
    have hlamC_pos : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
    obtain ⟨_, ε_v, d₀_v, hε_v_pos, hsmoothV⟩ :=
      SQG.kernel_smoothV ϱ S.P hS.strip m (by omega) (1 / (2 * S.lamC)) (by positivity)
    obtain ⟨C_ext, hC_ext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt (m + 2)
    obtain ⟨C_ext1, hC_ext1_pos, hExt1⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt 1
    set Mlam : ℝ := max (2 * S.lamC) 1
    have hMlam_ge1 : 1 ≤ Mlam := le_max_right _ _
    set δ_tgt : ℝ := min ε_v (4 * C_ext)⁻¹
    have hδ_tgt_pos : 0 < δ_tgt := lt_min hε_v_pos (by positivity)
    set d_req : ℝ := max d₀_v (max (4 * (S.P.hi + 1)) 12)
    -- Pick `L₀ ≥ 1` so that for `L ≥ L₀`: `1 / L^28 ≤ S.lamC / 4`, `d_req ≤ L^28`, and
    -- `Mlam^(m+2) * (|C₀| + 1) / L^22 ≤ δ_tgt`!
    set L₀ : ℝ := max (max 1 (4 / S.lamC + 1))
      (max (max d_req 0 + 1) (Mlam ^ (m + 2) * (|C₀| + 1) / δ_tgt + 1))
    refine ⟨L₀, fun lv lamf ε q Pv N rf hL hlv htuned hN hrf s hs F₁ F₂ f₁ f₂ t hper₁ hper₂ hc1_1 hc1_2 _ _ p hp => ?_⟩
    have hL1 : 1 ≤ lv.L := le_trans (le_max_left _ _) ((le_max_left _ _).trans hL)
    have hL_pos : 0 < lv.L := by linarith
    have hL_lam : 4 / S.lamC + 1 ≤ lv.L := le_trans (le_max_right _ _) ((le_max_left _ _).trans hL)
    have hL_d : max d_req 0 + 1 ≤ lv.L := le_trans (le_max_left _ _) ((le_max_right _ _).trans hL)
    have hL_Z : Mlam ^ (m + 2) * (|C₀| + 1) / δ_tgt + 1 ≤ lv.L :=
      le_trans (le_max_right _ _) ((le_max_right _ _).trans hL)
    have hL28_ge_L : lv.L ≤ lv.L ^ 28 := le_self_pow₀ hL1 (by norm_num)
    have hL22_ge_L : lv.L ≤ lv.L ^ 22 := le_self_pow₀ hL1 (by norm_num)
    have hL28_ge_L22 : lv.L ^ 22 ≤ lv.L ^ 28 := pow_le_pow_right₀ hL1 (by norm_num)
    -- Bounds on `lam := rf.lam s`
    obtain ⟨_, bΦ, hΦ_cm, hcoef⟩ := hrf.coef s hs
    have hbΦ_nn : 0 ≤ bΦ := by
      have := hΦ_cm.2 0 (Nat.zero_le _) (0, 0); exact (norm_nonneg _).trans this
    have hinv28 : 1 / lv.L ^ 28 ≤ S.lamC / 4 := by
      have h1 : 4 / S.lamC ≤ lv.L ^ 28 := by linarith
      rw [div_le_iff₀ (by positivity : 0 < lv.L ^ 28)]
      have h2 := mul_le_mul_of_nonneg_left h1 hlamC_pos.le
      have h3 : S.lamC * (4 / S.lamC) = 4 := by field_simp
      linarith
    set lam := rf.lam s
    have hlam_diff : |lam - lamf| ≤ S.lamC / 4 := by
      have := (abs_nonneg (rf.Bhat s)); linarith [hcoef, hinv28]
    have hlam_lo : S.lamC / 4 ≤ lam := by linarith [(abs_le.1 hlam_diff).1, htuned.near]
    have hlam_hi : lam ≤ 2 * S.lamC := by linarith [(abs_le.1 hlam_diff).2, htuned.lt]
    have hlam_pos : 0 < lam := by linarith
    have hlam_le_M : max lam 1 ≤ Mlam := max_le_max hlam_hi le_rfl
    -- Bounds on `Z := rf.Z s` (split into `Z₁ + Z₂`)
    obtain ⟨Z₁, Z₂, hsplit⟩ := hrf.split
    obtain ⟨hZ_eq, ⟨aZ, bZ, hZ1_form⟩, hZ1_cm, hZ2_per, hZ2_cm⟩ := hsplit s hs
    -- Define `Zclean := Z₁ s + Z₂ s` (globally `PerX N`, agrees with `rf.Z s` on `univ ×ˢ S.P.E`!)
    let Zc : ℝ × ℝ → ℝ := fun w => Z₁ s w + Z₂ s w
    have hZc_per : PerX N Zc := fun w => by
      dsimp only [Zc]; rw [hZ2_per w, hZ1_form, hZ1_form]
      have harg : w.1 + 2 * π * (N : ℝ) = w.1 + (N : ℕ) * (2 * π) := by ring
      rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
    have hZc_eq : ∀ w : ℝ × ℝ, w.2 ∈ S.P.E → rf.Z s w = Zc w := hZ_eq
    have hZc_cm : CmLe S.P (m + 2) Zc ((|C₀| + 1) / lv.L ^ 22) := by
      refine ⟨hZ1_cm.1.add hZ2_cm.1, fun i hi w hw => ?_⟩
      have huE := uniqueDiffOn_univ_prod_E hS.strip
      have hadd := iteratedFDerivWithin_add_apply (hZ1_cm.1 w hw |>.of_le (by exact_mod_cast hi))
        (hZ2_cm.1 w hw |>.of_le (by exact_mod_cast hi)) huE hw
      have h1 : ‖iteratedFDerivWithin ℝ i (Z₁ s) (univ ×ˢ S.P.E) w‖ ≤ |C₀| / lv.L ^ 22 :=
        (hZ1_cm.2 i hi w hw).trans (div_le_div_of_nonneg_right (le_abs_self C₀) (by positivity))
      have h2 : ‖iteratedFDerivWithin ℝ i (Z₂ s) (univ ×ˢ S.P.E) w‖ ≤ 1 / lv.L ^ 22 :=
        (hZ2_cm.2 i hi w hw).trans (one_div_le_one_div_of_le (by positivity) hL28_ge_L22)
      have htri : ‖iteratedFDerivWithin ℝ i Zc (univ ×ˢ S.P.E) w‖ ≤
          ‖iteratedFDerivWithin ℝ i (Z₁ s) (univ ×ˢ S.P.E) w‖ +
          ‖iteratedFDerivWithin ℝ i (Z₂ s) (univ ×ˢ S.P.E) w‖ := by
        change ‖iteratedFDerivWithin ℝ i (Z₁ s + Z₂ s) (univ ×ˢ S.P.E) w‖ ≤ _
        rw [hadd]; exact norm_add_le _ _
      linarith [show |C₀| / lv.L ^ 22 + 1 / lv.L ^ 22 = (|C₀| + 1) / lv.L ^ 22 by ring]
    -- Rescaled `Z̃(u, y) := Zc (lam * u, y)` satisfies `PerX (N / lam) Z̃` and `CmLe (m+2) Z̃ δ_tgt`!
    let Ztil : ℝ × ℝ → ℝ := fun w => Zc (lam * w.1, w.2)
    have hZtil_per : PerX ((N : ℝ) / lam) Ztil := fun w => by
      dsimp only [Ztil]
      have harg : lam * (w.1 + 2 * π * ((N : ℝ) / lam)) = lam * w.1 + 2 * π * (N : ℝ) := by field_simp [hlam_pos.ne']
      rw [harg]; exact hZc_per (lam * w.1, w.2)
    have hZtil_cm_raw := cmLe_rescaleX hS.strip hlam_pos (by positivity) hZc_cm
    have hδ_le_tgt : max lam 1 ^ (m + 2) * ((|C₀| + 1) / lv.L ^ 22) ≤ δ_tgt := by
      have hpow : max lam 1 ^ (m + 2) ≤ Mlam ^ (m + 2) := pow_le_pow_left₀ (by positivity) hlam_le_M (m + 2)
      have h1 : Mlam ^ (m + 2) * ((|C₀| + 1) / lv.L ^ 22) ≤ Mlam ^ (m + 2) * ((|C₀| + 1) / lv.L) := by
        gcongr
      have h2 : Mlam ^ (m + 2) * ((|C₀| + 1) / lv.L) ≤ δ_tgt := by
        rw [show Mlam ^ (m + 2) * ((|C₀| + 1) / lv.L) = Mlam ^ (m + 2) * (|C₀| + 1) / lv.L by ring,
          div_le_iff₀ hL_pos]
        have hm := mul_le_mul_of_nonneg_left hL_Z hδ_tgt_pos.le
        have hs : δ_tgt * (Mlam ^ (m + 2) * (|C₀| + 1) / δ_tgt + 1) = Mlam ^ (m + 2) * (|C₀| + 1) + δ_tgt := by
          field_simp
        linarith
      exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans (h1.trans h2)
    have hZtil_cm : CmLe S.P (m + 2) Ztil δ_tgt :=
      ⟨hZtil_cm_raw.1, fun i hi w hw => (hZtil_cm_raw.2 i hi w hw).trans hδ_le_tgt⟩
    -- Note: `graphVel`, `graphAZ`, `Tcut`, `dxT`, `linF` only evaluate `Z` at points with `y ∈ S.P.E`,
    -- so we can freely replace `rf.Z s` with `Zc`!
    have hgraphVel_eq : ∀ w : ℝ × ℝ, w.2 ∈ S.P.E →
        graphVel ϱ rf.k S.P lam (rf.Z s) w = graphVel ϱ rf.k S.P lam Zc w := fun w hw => by
      have hθ : physScalar S.P lam (rf.Z s) = physScalar S.P lam Zc := by
        ext z; simp only [physScalar, graphScalar]
        have hcond : ∀ y ∈ S.P.E, y + rf.Z s (lam * z.1, y) = y + Zc (lam * z.1, y) :=
          fun y hy => by rw [hZc_eq _ hy]
        have hiff : (∃ y ∈ S.P.E, y + rf.Z s (lam * z.1, y) ≤ z.2) ↔
            (∃ y ∈ S.P.E, y + Zc (lam * z.1, y) ≤ z.2) :=
          ⟨fun ⟨y, hy, hle⟩ => ⟨y, hy, by rwa [← hcond y hy]⟩,
           fun ⟨y, hy, hle⟩ => ⟨y, hy, by rwa [hcond y hy]⟩⟩
        by_cases h : ∃ y ∈ S.P.E, y + rf.Z s (lam * z.1, y) ≤ z.2
        · have h' := hiff.1 h
          simp only [h, h', ↓reduceIte]
          congr 2; ext y; simp only [mem_ofPred_eq]
          constructor <;> rintro ⟨hy, hle⟩ <;> exact ⟨hy, by rw [hcond y hy] at *; exact hle⟩
        · have h' : ¬ ∃ y ∈ S.P.E, y + Zc (lam * z.1, y) ≤ z.2 := fun h' => h (hiff.2 h')
          simp only [h, h', ↓reduceIte]
      dsimp only [graphVel]; rw [hθ, hZc_eq w hw]
    -- Part A: Horizontal differentiability of `x ↦ graphAZ ... (x, p.2)` at `p.1`!
    have hNlam_ge : 1 / (2 * S.lamC) ≤ (N : ℝ) / lam := by
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      calc 1 / (2 * S.lamC) ≤ 1 / lam := one_div_le_one_div_of_le hlam_pos hlam_hi
        _ ≤ (N : ℝ) / lam := div_le_div_of_nonneg_right hN1 hlam_pos.le
    have hkind_v : KindOK d₀_v rf.k := by
      cases hk : rf.k with
      | none => trivial
      | some d =>
        have hd : lv.L ^ 28 ≤ d := by simpa [KindOK, hk] using hrf.kind
        have hd0 : d₀_v ≤ lv.L ^ 28 := ((le_max_left _ _).trans (le_max_left _ _)).trans
          (by linarith [hL_d, hL28_ge_L])
        simpa [KindOK] using hd0.trans hd
    have hVel_cm := hsmoothV ((N : ℝ) / lam) rf.k hNlam_ge hkind_v Ztil δ_tgt hZtil_per (min_le_left _ _) hZtil_cm
    have hAZ_diff : DifferentiableAt ℝ (fun x => graphAZ ϱ rf.k S.P lam (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2)) p.1 := by
      have hfun_eq : (fun x => graphAZ ϱ rf.k S.P lam (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2)) =
          fun x => ((graphVel ϱ rf.k S.P 1 Ztil (x / lam, p.2) -
              graphVel ϱ rf.k S.P 1 (fun _ => 0) (x / lam, p.2)).1 +
            (graphVel ϱ rf.k S.P 1 (fun _ => 0) (0, p.2)).1) +
            rf.Bhat s * (p.2 + Zc (x, p.2)) + (rf.Φ s (x, p.2 + Zc (x, p.2))).1 := by
        ext x
        change (graphVel ϱ rf.k S.P lam (rf.Z s) (x, p.2)).1 + rf.Bhat s * (p.2 + rf.Z s (x, p.2)) +
          (rf.Φ s (x, p.2 + rf.Z s (x, p.2))).1 = _
        rw [hgraphVel_eq (x, p.2) hp, graphVel_scaleX_cyl ϱ rf.k S.P hlam_pos.ne' Zc (x, p.2),
          hZc_eq (x, p.2) hp, Prod.fst_sub]
        have hfl := congrArg Prod.fst (graphVel_flat_const_x ϱ rf.k S.P (x / lam) p.2)
        dsimp only [Ztil]; linarith
      rw [hfun_eq]
      have hvel_d : DifferentiableAt ℝ (fun x =>
          (graphVel ϱ rf.k S.P 1 Ztil (x / lam, p.2) - graphVel ϱ rf.k S.P 1 (fun _ => 0) (x / lam, p.2)).1) p.1 := by
        have hcd1 : ContDiffOn ℝ (1 : ℕ) (fun q =>
            (graphVel ϱ rf.k S.P 1 Ztil q - graphVel ϱ rf.k S.P 1 (fun _ => 0) q).1) (univ ×ˢ S.P.E) :=
          hVel_cm.1.1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 1))
        have hdx := differentiableAt_x_of_contDiffOn_one hcd1 (p := (p.1 / lam, p.2)) hp
        exact DifferentiableAt.comp (g := fun u => (graphVel ϱ rf.k S.P 1 Ztil (u, p.2) -
          graphVel ϱ rf.k S.P 1 (fun _ => 0) (u, p.2)).1) (f := fun x : ℝ => x / lam) p.1 hdx
          (differentiableAt_id.div_const lam)
      have hZc_d : DifferentiableAt ℝ (fun x => Zc (x, p.2)) p.1 :=
        differentiableAt_x_of_contDiffOn_one (hZc_cm.1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2))) hp
      have hΦ_d : DifferentiableAt ℝ (fun x => (rf.Φ s (x, p.2 + Zc (x, p.2))).1) p.1 := by
        have hΦ1 : ContDiff ℝ (1 : ℕ) (fun z : ℝ × ℝ => (rf.Φ s z).1) :=
          contDiff_fst.comp (hΦ_cm.1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2)))
        exact (hΦ1.differentiable (by simp) _).comp p.1 (differentiableAt_id.prodMk ((differentiableAt_const p.2).add hZc_d))
      exact ((hvel_d.add (differentiableAt_const _)).add
        ((differentiableAt_const (rf.Bhat s)).mul ((differentiableAt_const p.2).add hZc_d))).add hΦ_d
    -- Part B: Horizontal differentiability of `f₁, f₂` and `dxT` linearity!
    have hf1_d : DifferentiableAt ℝ (fun x => f₁ (x, p.2)) p.1 := differentiableAt_x_of_contDiffOn_one hc1_1 hp
    have hf2_d : DifferentiableAt ℝ (fun x => f₂ (x, p.2)) p.1 := differentiableAt_x_of_contDiffOn_one hc1_2 hp
    have hAZ_lin : deriv (fun x => graphAZ ϱ rf.k S.P lam (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2) *
          (f₁ (x, p.2) + t * f₂ (x, p.2))) p.1 =
        deriv (fun x => graphAZ ϱ rf.k S.P lam (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2) * f₁ (x, p.2)) p.1 +
        t * deriv (fun x => graphAZ ϱ rf.k S.P lam (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2) * f₂ (x, p.2)) p.1 := by
      have heq : (fun x => graphAZ ϱ rf.k S.P lam (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2) *
          (f₁ (x, p.2) + t * f₂ (x, p.2))) =
          fun x => graphAZ ϱ rf.k S.P lam (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2) * f₁ (x, p.2) +
            t * (graphAZ ϱ rf.k S.P lam (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2) * f₂ (x, p.2)) :=
        funext fun _ => by ring
      rw [heq]
      exact (((hAZ_diff.mul hf1_d).hasDerivAt).add (((hAZ_diff.mul hf2_d).hasDerivAt).const_mul t)).deriv
    have hdx_lin : dx (fun q => f₁ q + t * f₂ q) p = dx f₁ p + t * dx f₂ p := by
      dsimp only [dx]; exact (hf1_d.hasDerivAt.add (hf2_d.hasDerivAt.const_mul t)).deriv
    -- Part C: Linearity of `dxT ϱ rf.k lam S.P (rf.Z s) (fun q => S.P.p q.2 * f q) p`!
    -- Extend `Ztil` globally via `StripExt.stripExtOp` (`‖D^i Ze‖ ≤ 1/4`)!
    let Ze : ℝ × ℝ → ℝ := StripExt.stripExtOp S.P.lo S.P.hi hlo hlt (m + 2) Ztil
    have hZe_res := hExt Ztil δ_tgt hδ_tgt_pos.le (by rw [← hE_eq]; exact hZtil_cm.1) (by rw [← hE_eq]; exact hZtil_cm.2)
    have hZe_cd2 : ContDiff ℝ (2 : ℕ) Ze := hZe_res.1.of_le (by exact_mod_cast (by omega : 2 ≤ m + 2))
    have hZe_bd2 : ∀ i ≤ 2, ∀ w : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze w‖ ≤ 1 / 4 := fun i hi w => by
      calc ‖iteratedFDeriv ℝ i Ze w‖ ≤ C_ext * δ_tgt := hZe_res.2 i (by omega) w
        _ ≤ C_ext * (4 * C_ext)⁻¹ := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_ext_pos.le
        _ = 1 / 4 := by field_simp [hC_ext_pos.ne']
    have hZe_eq : ∀ w : ℝ × ℝ, w.2 ∈ S.P.E → Ze w = Ztil w := fun w hw =>
      StripExt.stripExtOp_eq_of_mem hlo hlt (m + 2) Ztil (by rw [← hE_eq]; exact hw)
    -- Prepare rescaled `q₁(u, y) := S.P.p y * f₁ (lam * u, y)` and `q₂` + their global `C¹` extensions!
    have hp_cd : ContDiff ℝ ∞ S.P.p := by
      unfold Profile.p
      exact signed_contDiff_of_zero_near_zero hlo (hS.strip.φ_smooth.pow 2) fun y hy => by
        have hnot : y ∉ symE S.P.lo S.P.hi := fun h => not_lt_of_ge h.1 hy
        have hφ0 : S.P.φ y = 0 := by
          rcases le_total 0 y with h0 | h0
          · exact hS.strip.φ_zero y h0 fun hm => hnot ⟨by rw [abs_of_nonneg h0]; exact hm.1.le, by rw [abs_of_nonneg h0]; exact hm.2.le⟩
          · rw [← hS.strip.φ_even y]; exact hS.strip.φ_zero (-y) (by linarith) fun hm =>
              hnot ⟨by rw [abs_of_nonpos h0]; exact hm.1.le, by rw [abs_of_nonpos h0]; exact hm.2.le⟩
        rw [hφ0]; ring
    have hmk_q : ∀ (f : ℝ × ℝ → ℝ), PerX N f → ContDiffOn ℝ (1 : ℕ) f (univ ×ˢ S.P.E) →
        ∃ (qe : ℝ × ℝ → ℝ) (Mq : ℝ), 0 ≤ Mq ∧ ContDiff ℝ (1 : ℕ) qe ∧
          (∀ i ≤ 1, ∀ w : ℝ × ℝ, ‖iteratedFDeriv ℝ i qe w‖ ≤ Mq) ∧
          (∀ w : ℝ × ℝ, w.2 ∈ S.P.E → qe w = S.P.p w.2 * f (lam * w.1, w.2)) := by
      intro f hf_per hf_cd
      let qf : ℝ × ℝ → ℝ := fun w => S.P.p w.2 * f (lam * w.1, w.2)
      have hqf_per : PerX ((N : ℝ) / lam) qf := fun w => by
        dsimp only [qf]
        have harg : lam * (w.1 + 2 * π * ((N : ℝ) / lam)) = lam * w.1 + 2 * π * (N : ℝ) := by field_simp [hlam_pos.ne']
        rw [harg, hf_per (lam * w.1, w.2)]
      have hqf_cd : ContDiffOn ℝ (1 : ℕ) qf (univ ×ˢ S.P.E) := by
        have h1 : ContDiffOn ℝ (1 : ℕ) (fun w : ℝ × ℝ => S.P.p w.2) (univ ×ˢ S.P.E) :=
          ((hp_cd.comp contDiff_snd).of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn
        have h2 : ContDiffOn ℝ (1 : ℕ) (fun w : ℝ × ℝ => f (lam * w.1, w.2)) (univ ×ˢ S.P.E) :=
          hf_cd.comp (((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).of_le
            (WithTop.coe_le_coe.2 le_top)).contDiffOn fun w hw => ⟨mem_univ _, hw.2⟩
        exact h1.mul h2
      obtain ⟨M, hM_nn, hM⟩ := c1_bdd_of_perX_contDiffOn hS.strip (div_pos (Nat.cast_pos.2 (by omega)) hlam_pos)
        hqf_per hqf_cd
      let qe : ℝ × ℝ → ℝ := StripExt.stripExtOp S.P.lo S.P.hi hlo hlt 1 qf
      have hqe_res := hExt1 qf M hM_nn (by rw [← hE_eq]; exact hqf_cd) (by rw [← hE_eq]; exact hM)
      exact ⟨qe, C_ext1 * M, by positivity, hqe_res.1, hqe_res.2, fun w hw =>
        StripExt.stripExtOp_eq_of_mem hlo hlt 1 qf (by rw [← hE_eq]; exact hw)⟩
    obtain ⟨qe₁, M₁, hM₁_nn, hqe₁_cd, hqe₁_bd, hqe₁_eq⟩ := hmk_q f₁ hper₁ hc1_1
    obtain ⟨qe₂, M₂, hM₂_nn, hqe₂_cd, hqe₂_bd, hqe₂_eq⟩ := hmk_q f₂ hper₂ hc1_2
    -- Relate `Tcut ϱ d' lam S.P (rf.Z s) (P.p * f) (x, p.2)` to `T1 d' qe (x / lam, p.2)`!
    let T1 : ℝ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := fun d' qe w =>
      ∫ u, ∫ y' in S.P.E, Gcut ϱ d' (w.1 - u, w.2 - y' + Ze w - Ze (u, y')) * qe (u, y')
    have hT_eq : ∀ (d' : ℝ) (f qe : ℝ × ℝ → ℝ),
        (∀ w : ℝ × ℝ, w.2 ∈ S.P.E → qe w = S.P.p w.2 * f (lam * w.1, w.2)) →
        ∀ x : ℝ, Tcut ϱ d' lam S.P (rf.Z s) (fun w => S.P.p w.2 * f w) (x, p.2) = T1 d' qe (x / lam, p.2) := by
      intro d' f qe hqe_e x
      rw [Tcut_scaleX_cyl ϱ d' hlam_pos S.P (rf.Z s) (fun w => S.P.p w.2 * f w) (x, p.2)]
      dsimp only [T1]
      congr 1; ext u
      refine setIntegral_congr_fun (by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc) fun y' hy' => ?_
      rw [hZc_eq (lam * (x / lam), p.2) hp, hZc_eq (lam * u, y') hy', hZe_eq (x / lam, p.2) hp, hZe_eq (u, y') hy',
        hqe_e (u, y') hy']
    have hT1_diff : ∀ (d' : ℝ) (qe : ℝ × ℝ → ℝ) (Mq : ℝ), 4 * (S.P.hi + 1) ≤ d' → 0 ≤ Mq →
        ContDiff ℝ (1 : ℕ) qe → (∀ i ≤ 1, ∀ w : ℝ × ℝ, ‖iteratedFDeriv ℝ i qe w‖ ≤ Mq) →
        DifferentiableAt ℝ (fun x => T1 d' qe (x, p.2)) (p.1 / lam) := fun d' qe Mq hd' hMq hcd hbd => by
      have h := TailDxT.Tcut_differentiableAt_x ϱ hlo hlt hd' hZe_cd2 hZe_bd2 hcd hMq hbd (a := (p.1 / lam, p.2)) hp.2
      rwa [← hE_eq] at h
    have hD_lin_d : ∀ d' : ℝ, 4 * (S.P.hi + 1) ≤ d' →
        deriv (fun x => Tcut ϱ d' lam S.P (rf.Z s) (fun w => S.P.p w.2 * (f₁ w + t * f₂ w)) (x, p.2)) p.1 =
        deriv (fun x => Tcut ϱ d' lam S.P (rf.Z s) (fun w => S.P.p w.2 * f₁ w) (x, p.2)) p.1 +
        t * deriv (fun x => Tcut ϱ d' lam S.P (rf.Z s) (fun w => S.P.p w.2 * f₂ w) (x, p.2)) p.1 := by
      intro d' hd'
      have hd'_pos : 0 < d' := by linarith [hlo, hlt]
      have hlin_x : ∀ x : ℝ,
          Tcut ϱ d' lam S.P (rf.Z s) (fun w => S.P.p w.2 * (f₁ w + t * f₂ w)) (x, p.2) =
          Tcut ϱ d' lam S.P (rf.Z s) (fun w => S.P.p w.2 * f₁ w) (x, p.2) +
          t * Tcut ϱ d' lam S.P (rf.Z s) (fun w => S.P.p w.2 * f₂ w) (x, p.2) := fun x => by
        rw [hT_eq d' (fun w => f₁ w + t * f₂ w) (fun w => qe₁ w + t * qe₂ w)
              (fun w hw => by rw [hqe₁_eq w hw, hqe₂_eq w hw]; ring) x,
            hT_eq d' f₁ qe₁ hqe₁_eq x, hT_eq d' f₂ qe₂ hqe₂_eq x]
        exact Tcut_linear_q ϱ hd'_pos hS.strip hZe_cd2 hZe_bd2 hM₁_nn hM₂_nn
          hqe₁_cd.continuous.continuousOn hqe₂_cd.continuous.continuousOn
          (fun w _ => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hqe₁_bd 0 (Nat.zero_le 1) w)
          (fun w _ => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hqe₂_bd 0 (Nat.zero_le 1) w)
          t (x / lam, p.2)
      have hd1 : DifferentiableAt ℝ (fun x => Tcut ϱ d' lam S.P (rf.Z s) (fun w => S.P.p w.2 * f₁ w) (x, p.2)) p.1 := by
        have hfn1 : (fun x => Tcut ϱ d' lam S.P (rf.Z s) (fun w => S.P.p w.2 * f₁ w) (x, p.2)) =
            fun x => T1 d' qe₁ (x / lam, p.2) := funext (hT_eq d' f₁ qe₁ hqe₁_eq)
        rw [hfn1]
        exact DifferentiableAt.comp (g := fun u => T1 d' qe₁ (u, p.2)) (f := fun x => x / lam) p.1
          (hT1_diff d' qe₁ M₁ hd' hM₁_nn hqe₁_cd hqe₁_bd) (differentiableAt_id.div_const lam)
      have hd2 : DifferentiableAt ℝ (fun x => Tcut ϱ d' lam S.P (rf.Z s) (fun w => S.P.p w.2 * f₂ w) (x, p.2)) p.1 := by
        have hfn2 : (fun x => Tcut ϱ d' lam S.P (rf.Z s) (fun w => S.P.p w.2 * f₂ w) (x, p.2)) =
            fun x => T1 d' qe₂ (x / lam, p.2) := funext (hT_eq d' f₂ qe₂ hqe₂_eq)
        rw [hfn2]
        exact DifferentiableAt.comp (g := fun u => T1 d' qe₂ (u, p.2)) (f := fun x => x / lam) p.1
          (hT1_diff d' qe₂ M₂ hd' hM₂_nn hqe₂_cd hqe₂_bd) (differentiableAt_id.div_const lam)
      have hfn : (fun x => Tcut ϱ d' lam S.P (rf.Z s) (fun w => S.P.p w.2 * (f₁ w + t * f₂ w)) (x, p.2)) =
          fun x => Tcut ϱ d' lam S.P (rf.Z s) (fun w => S.P.p w.2 * f₁ w) (x, p.2) +
            t * Tcut ϱ d' lam S.P (rf.Z s) (fun w => S.P.p w.2 * f₂ w) (x, p.2) := funext hlin_x
      rw [hfn]
      exact (hd1.hasDerivAt.add (hd2.hasDerivAt.const_mul t)).deriv
    have hdxT_lin : dxT ϱ rf.k lam S.P (rf.Z s) (fun w => S.P.p w.2 * (f₁ w + t * f₂ w)) p =
        dxT ϱ rf.k lam S.P (rf.Z s) (fun w => S.P.p w.2 * f₁ w) p +
        t * dxT ϱ rf.k lam S.P (rf.Z s) (fun w => S.P.p w.2 * f₂ w) p := by
      cases hk : rf.k with
      | some d =>
        have hd : lv.L ^ 28 ≤ d := by simpa [KindOK, hk] using hrf.kind
        have hd_hi : 4 * (S.P.hi + 1) ≤ d :=
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans
            (by linarith [hL_d, hL28_ge_L])
        dsimp only [dxT]
        exact hD_lin_d d hd_hi
      | none =>
        dsimp only [dxT]
        -- Chain rule: `deriv (fun x => T1 d' qe (x / lam, p.2)) p.1 = lam⁻¹ * deriv (fun x => T1 d' qe (x, p.2)) (p.1 / lam)`
        have hchain : ∀ (f qe : ℝ × ℝ → ℝ) (Mq : ℝ), 0 ≤ Mq → ContDiff ℝ (1 : ℕ) qe →
            (∀ i ≤ 1, ∀ w : ℝ × ℝ, ‖iteratedFDeriv ℝ i qe w‖ ≤ Mq) →
            (∀ w : ℝ × ℝ, w.2 ∈ S.P.E → qe w = S.P.p w.2 * f (lam * w.1, w.2)) →
            ∃ L : ℝ, Tendsto (fun d' => deriv (fun x =>
              Tcut ϱ d' lam S.P (rf.Z s) (fun w => S.P.p w.2 * f w) (x, p.2)) p.1) atTop (𝓝 L) := by
          intro f qe Mq hMq hcd hbd heq
          obtain ⟨L₁, hL₁⟩ := dxT_one_tendsto_atTop ϱ hS.strip hZe_cd2 hZe_bd2 hcd hMq hbd (a := (p.1 / lam, p.2)) hp
          refine ⟨L₁ * lam⁻¹, ?_⟩
          refine (hL₁.mul_const lam⁻¹).congr' ?_
          filter_upwards [mem_atTop (4 * (S.P.hi + 1))] with d' hd'
          have hfn' : (fun x => Tcut ϱ d' lam S.P (rf.Z s) (fun w => S.P.p w.2 * f w) (x, p.2)) =
              fun x => T1 d' qe (x / lam, p.2) := funext (hT_eq d' f qe heq)
          rw [hfn']
          have h1 := (hT1_diff d' qe Mq hd' hMq hcd hbd).hasDerivAt
          have h2 : HasDerivAt (fun x : ℝ => x / lam) lam⁻¹ p.1 := by
            simpa using (hasDerivAt_id p.1).div_const lam
          exact (HasDerivAt.comp p.1 h1 h2).deriv.symm
        obtain ⟨L₁, hL₁⟩ := hchain f₁ qe₁ M₁ hM₁_nn hqe₁_cd hqe₁_bd hqe₁_eq
        obtain ⟨L₂, hL₂⟩ := hchain f₂ qe₂ M₂ hM₂_nn hqe₂_cd hqe₂_bd hqe₂_eq
        have hL12 : Tendsto (fun d' => deriv (fun x =>
            Tcut ϱ d' lam S.P (rf.Z s) (fun w => S.P.p w.2 * (f₁ w + t * f₂ w)) (x, p.2)) p.1)
            atTop (𝓝 (L₁ + t * L₂)) := by
          refine (hL₁.add (hL₂.const_mul t)).congr' ?_
          filter_upwards [mem_atTop (4 * (S.P.hi + 1))] with d' hd'
          exact (hD_lin_d d' hd').symm
        rw [hL12.limUnder_eq, hL₁.limUnder_eq, hL₂.limUnder_eq]
    -- Assemble `lateRHS`!
    dsimp only [lateRHS, linF]
    rw [hAZ_lin, hdxT_lin, hdx_lin]
    ring

end SQG.Cyl
