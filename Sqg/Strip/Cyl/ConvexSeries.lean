/-
Convex-domain smooth series (`contDiffOn_tsum_convex`), sharp 1D Sobolev embedding and `C^k`
regularity for `H1D` (`H1D_abs_derivRep_le_L2`, `H1D_contDiffOn_derivRep_branches`), density of
`IsTest1D` in `L2E`, and the period-uniform Riemann-sum weight bound `summable_and_tsum_inv_piN_one_add_sq`.

Pure leaf helper for `Sqg/Strip/Cyl/Sobolev.lean` (flat import: `Sqg.Strip.Passage.H1DSpace` only).
-/
import Sqg.Strip.Passage.H1DSpace

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace SQG.Cyl

open SQG.PassageAux

/-! ### 1. Termwise differentiation of series on convex sets -/

/-- Termwise Fréchet differentiation within a convex set `s` for a uniformly dominated series. -/
theorem hasFDerivWithinAt_tsum_convex {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} (hs : Convex ℝ s)
    {f : ι → E → F} {f' : ι → E → E →L[ℝ] F} {M : ι → ℝ}
    (hf : ∀ i, ∀ x ∈ s, HasFDerivWithinAt (f i) (f' i x) s x)
    (hM : ∀ i, ∀ x ∈ s, ‖f' i x‖ ≤ M i)
    (hM_sum : Summable M)
    (hf_sum : ∀ x ∈ s, Summable fun i => f i x)
    {x : E} (hx : x ∈ s) :
    HasFDerivWithinAt (fun y => ∑' i, f i y) (∑' i, f' i x) s x := by
  have hM_nn : ∀ i, 0 ≤ M i := fun i => (norm_nonneg _).trans (hM i x hx)
  have hf'_sum : Summable (fun i => f' i x) :=
    Summable.of_norm_bounded hM_sum fun i => hM i x hx
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hI_ex : ∃ I : Finset ι, (∑' i : {j : ι // j ∉ I}, M i.1) ≤ c / 4 := by
    have hlim : Tendsto (fun I : Finset ι => ∑ i ∈ I, M i) atTop (𝓝 (∑' i, M i)) := hM_sum.hasSum
    obtain ⟨I, hI⟩ := (Metric.tendsto_nhds.1 hlim (c / 4) (by positivity)).exists
    refine ⟨I, ?_⟩
    rw [Real.dist_eq] at hI
    have hle : ∑ i ∈ I, M i ≤ ∑' i, M i := hM_sum.sum_le_tsum I (fun i _ => hM_nn i)
    have hcomp : (∑' i : {j : ι // j ∉ I}, M i.1) = (∑' i, M i) - ∑ i ∈ I, M i := by
      have hsplit := hM_sum.sum_add_tsum_subtype_compl I
      linarith
    rw [hcomp]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)] at hI
    exact hI.le
  obtain ⟨I, hI_le⟩ := hI_ex
  have hfin_fd : HasFDerivWithinAt (fun y => ∑ i ∈ I, f i y) (∑ i ∈ I, f' i x) s x :=
    HasFDerivWithinAt.fun_sum fun i _ => hf i x hx
  have hfin_o := hasFDerivWithinAt_iff_isLittleO.1 hfin_fd
  rw [Asymptotics.isLittleO_iff] at hfin_o
  filter_upwards [hfin_o (show 0 < c / 2 by positivity), self_mem_nhdsWithin] with y hy_fin hy_s
  have hterm_lip : ∀ i : ι, ‖f i y - f i x - f' i x (y - x)‖ ≤ (2 * M i) * ‖y - x‖ := by
    intro i
    let g : E → F := fun z => f i z - f' i x z
    have hg_fd : ∀ z ∈ s, HasFDerivWithinAt g (f' i z - f' i x) s z := fun z hz =>
      (hf i z hz).sub (f' i x).hasFDerivWithinAt
    have hg_bd : ∀ z ∈ s, ‖f' i z - f' i x‖ ≤ 2 * M i := fun z hz =>
      (norm_sub_le _ _).trans (by linarith [hM i z hz, hM i x hx])
    have hmvt := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hg_fd hg_bd hx hy_s
    have hsub : g y - g x = f i y - f i x - f' i x (y - x) := by
      simp only [g, map_sub]; abel
    rwa [hsub] at hmvt
  have hf'_app_sum : Summable fun i => f' i x (y - x) :=
    (ContinuousLinearMap.apply ℝ F (y - x)).summable hf'_sum
  have hsum_diff : Summable fun i => f i y - f i x - f' i x (y - x) :=
    ((hf_sum y hy_s).sub (hf_sum x hx)).sub hf'_app_sum
  have htsum_eq : (∑' i, f i y) - (∑' i, f i x) - (∑' i, f' i x) (y - x) =
      ∑' i, (f i y - f i x - f' i x (y - x)) := by
    rw [← (hf_sum y hy_s).tsum_sub (hf_sum x hx)]
    have hclm : (∑' i, f' i x) (y - x) = ∑' i, f' i x (y - x) := by
      have h := (ContinuousLinearMap.apply ℝ F (y - x)).map_tsum hf'_sum
      simpa using h
    rw [hclm, ← ((hf_sum y hy_s).sub (hf_sum x hx)).tsum_sub hf'_app_sum]
  have hsplit := (hsum_diff.sum_add_tsum_subtype_compl I).symm
  rw [htsum_eq, hsplit]
  have hfin_eq : (∑ i ∈ I, (f i y - f i x - f' i x (y - x))) =
      (∑ i ∈ I, f i y) - (∑ i ∈ I, f i x) - (∑ i ∈ I, f' i x) (y - x) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    congr 1
    exact (map_sum (ContinuousLinearMap.apply ℝ F (y - x)) (fun i => f' i x) I).symm
  have htail_bd : ‖∑' i : {j : ι // j ∉ I}, (f i.1 y - f i.1 x - f' i.1 x (y - x))‖ ≤
      (c / 2) * ‖y - x‖ := by
    have hsum_M_sub : Summable fun i : {j : ι // j ∉ I} => M i.1 := hM_sum.subtype _
    have hsum_bd : Summable fun i : {j : ι // j ∉ I} => (2 * M i.1) * ‖y - x‖ := by
      simpa only [mul_assoc] using (hsum_M_sub.mul_right ‖y - x‖).mul_left 2
    have hnorm_sum : Summable fun i : {j : ι // j ∉ I} =>
        ‖f i.1 y - f i.1 x - f' i.1 x (y - x)‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hterm_lip i.1) hsum_bd
    calc ‖∑' i : {j : ι // j ∉ I}, (f i.1 y - f i.1 x - f' i.1 x (y - x))‖
        ≤ ∑' i : {j : ι // j ∉ I}, ‖f i.1 y - f i.1 x - f' i.1 x (y - x)‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' i : {j : ι // j ∉ I}, (2 * M i.1) * ‖y - x‖ :=
          hnorm_sum.tsum_le_tsum (fun i => hterm_lip i.1) hsum_bd
      _ = 2 * (∑' i : {j : ι // j ∉ I}, M i.1) * ‖y - x‖ := by
          simp_rw [mul_assoc]
          rw [tsum_mul_left, tsum_mul_right]
      _ ≤ 2 * (c / 4) * ‖y - x‖ := by gcongr
      _ = (c / 2) * ‖y - x‖ := by ring
  calc ‖(∑ i ∈ I, (f i y - f i x - f' i x (y - x))) +
        ∑' i : {j : ι // j ∉ I}, (f i.1 y - f i.1 x - f' i.1 x (y - x))‖
      ≤ ‖∑ i ∈ I, (f i y - f i x - f' i x (y - x))‖ +
        ‖∑' i : {j : ι // j ∉ I}, (f i.1 y - f i.1 x - f' i.1 x (y - x))‖ := norm_add_le _ _
    _ ≤ (c / 2) * ‖y - x‖ + (c / 2) * ‖y - x‖ := by
        rw [hfin_eq]; exact add_le_add hy_fin htail_bd
    _ = c * ‖y - x‖ := by ring

private lemma iteratedFDerivWithin_zero_tsum {E F ι : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} {f : ι → E → F} {x : E}
    (hf_sum : Summable fun i => f i x) :
    iteratedFDerivWithin ℝ 0 (fun y => ∑' i, f i y) s x =
      ∑' i, iteratedFDerivWithin ℝ 0 (f i) s x := by
  let e : F ≃L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) F :=
    (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv
  have hmap := e.toContinuousLinearMap.map_tsum hf_sum
  have h1 : ∀ g : E → F, iteratedFDerivWithin ℝ 0 g s x = e (g x) := fun g => by
    ext v; rfl
  simp only [h1]
  exact hmap

/-- Termwise `ContDiffOn ℝ n` for a uniformly dominated series on a convex `UniqueDiffOn` set `s`,
together with the exact `iteratedFDerivWithin` formula and norm bound. -/
theorem contDiffOn_tsum_convex {E ι : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) (hsu : UniqueDiffOn ℝ s) :
    ∀ (n : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {f : ι → E → F} {M : ℕ → ι → ℝ},
      (∀ i, ContDiffOn ℝ (n : ℕ) (f i) s) →
      (∀ r ≤ n, Summable (M r)) →
      (∀ r ≤ n, ∀ i, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ r (f i) s x‖ ≤ M r i) →
      ContDiffOn ℝ (n : ℕ) (fun x => ∑' i, f i x) s ∧
      ∀ r ≤ n, ∀ x ∈ s,
        iteratedFDerivWithin ℝ r (fun y => ∑' i, f i y) s x =
          ∑' i, iteratedFDerivWithin ℝ r (f i) s x ∧
        ‖iteratedFDerivWithin ℝ r (fun y => ∑' i, f i y) s x‖ ≤ ∑' i, M r i
  | 0, F, _, _, _, f, M, hf, hM_sum, hM_bd => by
      have hM0_bd : ∀ i, ∀ x ∈ s, ‖f i x‖ ≤ M 0 i := fun i x hx => by
        have h := hM_bd 0 le_rfl i x hx
        rwa [norm_iteratedFDerivWithin_zero] at h
      have hcont : ContinuousOn (fun x => ∑' i, f i x) s :=
        continuousOn_tsum (fun i => (hf i).continuousOn) (hM_sum 0 le_rfl) hM0_bd
      refine ⟨contDiffOn_zero.2 hcont, fun r hr x hx => ?_⟩
      obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr
      have hsum_norm : Summable fun i => ‖f i x‖ :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hM0_bd i x hx) (hM_sum 0 le_rfl)
      have hsum_f : Summable fun i => f i x := Summable.of_norm hsum_norm
      refine ⟨iteratedFDerivWithin_zero_tsum hsum_f, ?_⟩
      rw [norm_iteratedFDerivWithin_zero]
      exact (norm_tsum_le_tsum_norm hsum_norm).trans
        (hsum_norm.tsum_le_tsum (fun i => hM0_bd i x hx) (hM_sum 0 le_rfl))
  | n + 1, F, _, _, _, f, M, hf, hM_sum, hM_bd => by
      have hM0_bd : ∀ i, ∀ x ∈ s, ‖f i x‖ ≤ M 0 i := fun i x hx => by
        have h := hM_bd 0 (Nat.zero_le _) i x hx
        rwa [norm_iteratedFDerivWithin_zero] at h
      have hM1_bd : ∀ i, ∀ x ∈ s, ‖fderivWithin ℝ (f i) s x‖ ≤ M 1 i := fun i x hx => by
        have h := hM_bd 1 (by omega) i x hx
        rwa [norm_iteratedFDerivWithin_one (h := hsu x hx)] at h
      have hf_diff : ∀ i, ∀ x ∈ s, HasFDerivWithinAt (f i) (fderivWithin ℝ (f i) s x) s x :=
        fun i x hx => ((hf i).differentiableOn (by simp) x hx).hasFDerivWithinAt
      have hf_sum : ∀ x ∈ s, Summable fun i => f i x := fun x hx =>
        Summable.of_norm_bounded (hM_sum 0 (Nat.zero_le _)) fun i => hM0_bd i x hx
      have hfd_sum : ∀ x ∈ s, HasFDerivWithinAt (fun y => ∑' i, f i y)
          (∑' i, fderivWithin ℝ (f i) s x) s x := fun x hx =>
        hasFDerivWithinAt_tsum_convex hs hf_diff hM1_bd (hM_sum 1 (by omega)) hf_sum hx
      have hfd_eq : ∀ x ∈ s, fderivWithin ℝ (fun y => ∑' i, f i y) s x =
          ∑' i, fderivWithin ℝ (f i) s x := fun x hx =>
        (hfd_sum x hx).fderivWithin (hsu x hx)
      have hg_cd : ∀ i, ContDiffOn ℝ (n : ℕ) (fun x => fderivWithin ℝ (f i) s x) s := fun i =>
        ((contDiffOn_succ_iff_fderivWithin hsu (n := (n : ℕ))).1
          (by simpa [Nat.cast_add] using hf i)).2.2
      have hg_bd : ∀ r ≤ n, ∀ i, ∀ x ∈ s,
          ‖iteratedFDerivWithin ℝ r (fun y => fderivWithin ℝ (f i) s y) s x‖ ≤ M (r + 1) i := by
        intro r hr i x hx
        have hsucc := iteratedFDerivWithin_succ_eq_comp_right (𝕜 := ℝ) (f := f i) (n := r) hsu hx
        have hnorm : ‖iteratedFDerivWithin ℝ (r + 1) (f i) s x‖ =
            ‖iteratedFDerivWithin ℝ r (fun y => fderivWithin ℝ (f i) s y) s x‖ := by
          rw [hsucc, Function.comp_apply, LinearIsometryEquiv.norm_map]
        rw [← hnorm]
        exact hM_bd (r + 1) (by omega) i x hx
      obtain ⟨hg_sum_cd, hg_sum_iter⟩ := contDiffOn_tsum_convex hs hsu n
        (F := E →L[ℝ] F) (f := fun i x => fderivWithin ℝ (f i) s x) (M := fun r => M (r + 1))
        hg_cd (fun r hr => hM_sum (r + 1) (by omega)) hg_bd
      have hcd_succ : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun y => ∑' i, f i y) s := by
        rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hsu]
        refine ⟨fun x hx => (hfd_sum x hx).differentiableWithinAt, fun h => by simp at h, ?_⟩
        exact hg_sum_cd.congr hfd_eq
      refine ⟨hcd_succ, fun r hr x hx => ?_⟩
      cases r with
      | zero =>
        have hsum_norm : Summable fun i => ‖f i x‖ :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hM0_bd i x hx)
            (hM_sum 0 (Nat.zero_le _))
        refine ⟨iteratedFDerivWithin_zero_tsum (hf_sum x hx), ?_⟩
        rw [norm_iteratedFDerivWithin_zero]
        exact (norm_tsum_le_tsum_norm hsum_norm).trans
          (hsum_norm.tsum_le_tsum (fun i => hM0_bd i x hx) (hM_sum 0 (Nat.zero_le _)))
      | succ r =>
        have hr' : r ≤ n := by omega
        obtain ⟨hiter_eq, hiter_bd⟩ := hg_sum_iter r hr' x hx
        have hcongr_iter : iteratedFDerivWithin ℝ r (fderivWithin ℝ (fun y => ∑' i, f i y) s) s x =
            iteratedFDerivWithin ℝ r (fun y => ∑' i, fderivWithin ℝ (f i) s y) s x :=
          iteratedFDerivWithin_congr hfd_eq hx r
        have hsucc_sum := iteratedFDerivWithin_succ_eq_comp_right (𝕜 := ℝ)
          (f := fun y => ∑' i, f i y) (n := r) hsu hx
        have hsum_iter_i : Summable fun i =>
            iteratedFDerivWithin ℝ r (fun y => fderivWithin ℝ (f i) s y) s x :=
          Summable.of_norm_bounded (hM_sum (r + 1) (by omega)) fun i => hg_bd r hr' i x hx
        have hcurry := (continuousMultilinearCurryRightEquiv' ℝ r E F).symm.toContinuousLinearEquiv.toContinuousLinearMap.map_tsum hsum_iter_i
        have hmain_eq : iteratedFDerivWithin ℝ (r + 1) (fun y => ∑' i, f i y) s x =
            ∑' i, iteratedFDerivWithin ℝ (r + 1) (f i) s x := by
          rw [hsucc_sum, Function.comp_apply, hcongr_iter, hiter_eq]
          refine hcurry.trans (tsum_congr fun i => ?_)
          exact (iteratedFDerivWithin_succ_eq_comp_right (𝕜 := ℝ) (f := f i) (n := r) hsu hx).symm
        refine ⟨hmain_eq, ?_⟩
        rw [hsucc_sum, Function.comp_apply, LinearIsometryEquiv.norm_map, hcongr_iter]
        exact hiter_bd

/-! ### 2. Sharp 1D Sobolev bound & `ContDiffOn` for `H1D` on `symE lo hi` -/

/-- Exact 1D Sobolev `L^∞` bound for `H1D.derivRep`: uses ONLY orders `r` and `r + 1`. -/
theorem H1D_abs_derivRep_le_L2 {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j : ℕ)
    (u : H1D lo hi j) {r : ℕ} (hr : r < j) {y : ℝ} (hy : y ∈ symE lo hi) :
    |H1D.derivRep lo hi j u r y| ≤
      (hi - lo)⁻¹ * √(hi - lo) * ‖H1D.derivL2CLM hlo hlt j r u‖ +
      √(hi - lo) * ‖H1D.derivL2CLM hlo hlt j (r + 1) u‖ := by
  set L := hi - lo
  have hL : 0 < L := sub_pos.2 hlt
  set f := H1D.derivRep lo hi j u r
  set g := H1D.derivRep lo hi j u (r + 1)
  have hf_lp : MemLp f 2 (volume.restrict (symE lo hi)) := H1D.derivRep_memLp hlo hlt j u r (by omega)
  have hg_lp : MemLp g 2 (volume.restrict (symE lo hi)) := H1D.derivRep_memLp hlo hlt j u (r + 1) (by omega)
  have hf_int : IntegrableOn f (symE lo hi) volume := by
    have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
    exact hf_lp.integrable one_le_two
  have hg_int : IntegrableOn g (symE lo hi) volume := by
    have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
    exact hg_lp.integrable one_le_two
  have hf_eq : f = H1D.antiderivStep lo (u.2 ⟨r, hr⟩) g := H1D.derivRep_step lo hi j u hr
  have hf_norm : ‖hf_lp.toLp f‖ = ‖H1D.derivL2CLM hlo hlt j r u‖ := by
    congr 1; exact Lp.ext (hf_lp.coeFn_toLp.trans (H1D.derivL2CLM_coeFn hlo hlt j r (by omega) u).symm)
  have hg_norm : ‖hg_lp.toLp g‖ = ‖H1D.derivL2CLM hlo hlt j (r + 1) u‖ := by
    congr 1; exact Lp.ext (hg_lp.coeFn_toLp.trans (H1D.derivL2CLM_coeFn hlo hlt j (r + 1) (by omega) u).symm)
  have hcs_ab : ∀ {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ symE lo hi)
      {h : ℝ → ℝ} (hh_lp : MemLp h 2 (volume.restrict (symE lo hi))),
      |∫ t in a..b, h t| ≤ √(b - a) * ‖hh_lp.toLp h‖ := by
    intro a b hab hsub h hh_lp
    have h1 : |∫ t in a..b, h t| ≤ ∫ t in Ioc a b, |h t| := by
      rw [intervalIntegral.integral_of_le hab]
      exact abs_integral_le_integral_abs
    have hsub_ioc : Ioc a b ⊆ symE lo hi := Ioc_subset_Icc_self.trans hsub
    have hmeas_le : (volume.restrict (Ioc a b) : Measure ℝ) ≤ volume.restrict (symE lo hi) :=
      Measure.restrict_mono hsub_ioc (le_refl volume)
    have hlp_ioc : MemLp h 2 (volume.restrict (Ioc a b)) := hh_lp.mono_measure hmeas_le
    have h1_lp : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict (Ioc a b)) := memLp_const 1
    have hholder := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
      (μ := volume.restrict (Ioc a b)) Real.HolderConjugate.two_two h1_lp hlp_ioc
    have h1_eLp : (∫ _ in Ioc a b, ‖(1 : ℝ)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = √(b - a) := by
      simp only [norm_one, one_rpow, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hab)]
      rw [Real.sqrt_eq_rpow]
    have hh_eLp : (∫ t in Ioc a b, ‖h t‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ ‖hh_lp.toLp h‖ := by
      have hsq_eq : ‖hh_lp.toLp h‖ ^ 2 = ∫ t in symE lo hi, h t ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hh_lp.coeFn_toLp] with t ht
        rw [ht, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      have hmono_int : ∫ t in Ioc a b, ‖h t‖ ^ (2 : ℝ) ≤ ∫ t in symE lo hi, h t ^ 2 := by
        have hrew : ∫ t in Ioc a b, ‖h t‖ ^ (2 : ℝ) = ∫ t in Ioc a b, h t ^ 2 :=
          setIntegral_congr_fun measurableSet_Ioc fun t _ => by
            rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
        rw [hrew]
        exact setIntegral_mono_set hh_lp.integrable_sq
          (Eventually.of_forall fun _ => sq_nonneg _) (ae_le_set_of_subset hsub_ioc)
      rw [← hsq_eq] at hmono_int
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt hmono_int).trans (by rw [Real.sqrt_sq (norm_nonneg _)])
    have hmul' : ∫ t in Ioc a b, |h t| = ∫ t in Ioc a b, ‖(1 : ℝ)‖ * ‖h t‖ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ => by simp
    calc |∫ t in a..b, h t|
        ≤ ∫ t in Ioc a b, |h t| := h1
      _ = ∫ t in Ioc a b, ‖(1 : ℝ)‖ * ‖h t‖ := hmul'
      _ ≤ (∫ _ in Ioc a b, ‖(1 : ℝ)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∫ t in Ioc a b, ‖h t‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := hholder
      _ ≤ √(b - a) * ‖hh_lp.toLp h‖ := by
          rw [h1_eLp]; exact mul_le_mul_of_nonneg_left hh_eLp (sqrt_nonneg _)
  rw [symE_eq_union hlo] at hy
  rcases hy with hy_neg | hy_pos
  · have hsub_neg : Icc (-hi) (-lo) ⊆ symE lo hi := by
      rw [symE_eq_union hlo]; exact subset_union_left
    have hf_sub : ∀ t ∈ Icc (-hi) (-lo), f y - f t = ∫ s in t..y, g s := by
      intro t ht
      have hy0 : ¬ (0 ≤ y) := by linarith [hy_neg.2]
      have ht0 : ¬ (0 ≤ t) := by linarith [ht.2]
      rw [hf_eq]
      simp only [H1D.antiderivStep, hy0, ht0, ↓reduceIte]
      have h1 : IntervalIntegrable g volume (-lo) y :=
        (intervalIntegrable_of_integrableOn_symE hlo hg_int
          (by rw [symE_eq_union hlo]; exact Or.inl hy_neg)).2 (by linarith [hy_neg.2])
      have h2 : IntervalIntegrable g volume (-lo) t :=
        (intervalIntegrable_of_integrableOn_symE hlo hg_int
          (by rw [symE_eq_union hlo]; exact Or.inl ht)).2 (by linarith [ht.2])
      have h3 := intervalIntegral.integral_add_adjacent_intervals h2 (h2.symm.trans h1)
      linarith
    have hdiff_bd : ∀ t ∈ Icc (-hi) (-lo), |f y - f t| ≤ √L * ‖hg_lp.toLp g‖ := by
      intro t ht
      rw [hf_sub t ht]
      rcases le_total t y with hty | hyt
      · have hsub_ty : Icc t y ⊆ symE lo hi := (Icc_subset_Icc ht.1 hy_neg.2).trans hsub_neg
        have hlen : y - t ≤ L := by linarith [ht.1, hy_neg.2]
        exact (hcs_ab hty hsub_ty hg_lp).trans
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlen) (norm_nonneg _))
      · rw [intervalIntegral.integral_symm, abs_neg]
        have hsub_yt : Icc y t ⊆ symE lo hi := (Icc_subset_Icc hy_neg.1 ht.2).trans hsub_neg
        have hlen : t - y ≤ L := by linarith [hy_neg.1, ht.2]
        exact (hcs_ab hyt hsub_yt hg_lp).trans
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlen) (norm_nonneg _))
    have hf_ii : IntervalIntegrable f volume (-hi) (-lo) := by
      rw [intervalIntegrable_iff, uIoc_of_le (by linarith : -hi ≤ -lo)]
      exact hf_int.mono_set (Ioc_subset_Icc_self.trans hsub_neg)
    have havg : L * f y = (∫ t in (-hi)..(-lo), f t) + ∫ t in (-hi)..(-lo), (f y - f t) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hf_ii,
        intervalIntegral.integral_const, smul_eq_mul]
      have : -lo - -hi = L := by dsimp [L]; ring
      rw [this]; ring
    have hterm1 : |∫ t in (-hi)..(-lo), f t| ≤ √L * ‖hf_lp.toLp f‖ := by
      have h := hcs_ab (by linarith : -hi ≤ -lo) hsub_neg hf_lp
      rwa [show -lo - -hi = L by dsimp [L]; ring] at h
    have hterm2 : |∫ t in (-hi)..(-lo), (f y - f t)| ≤ L * (√L * ‖hg_lp.toLp g‖) := by
      have h := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (a := -hi) (b := -lo)
        (f := fun t => f y - f t) (by linarith)
      have hle : ∫ t in (-hi)..(-lo), |f y - f t| ≤ ∫ _ in (-hi)..(-lo), (√L * ‖hg_lp.toLp g‖) := by
        refine intervalIntegral.integral_mono_on (by linarith) ?_ intervalIntegrable_const
          (fun t ht => hdiff_bd t ht)
        exact (intervalIntegrable_const.sub hf_ii).abs
      rw [intervalIntegral.integral_const, smul_eq_mul, show -lo - -hi = L by dsimp [L]; ring] at hle
      exact h.trans hle
    have hcomb : L * |f y| ≤ √L * ‖hf_lp.toLp f‖ + L * (√L * ‖hg_lp.toLp g‖) := by
      calc L * |f y| = |L * f y| := by rw [abs_mul, abs_of_pos hL]
        _ = |(∫ t in (-hi)..(-lo), f t) + ∫ t in (-hi)..(-lo), (f y - f t)| := by rw [havg]
        _ ≤ |∫ t in (-hi)..(-lo), f t| + |∫ t in (-hi)..(-lo), (f y - f t)| := abs_add_le _ _
        _ ≤ √L * ‖hf_lp.toLp f‖ + L * (√L * ‖hg_lp.toLp g‖) := add_le_add hterm1 hterm2
    have hdiv := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.2 hL.le)
    rw [← hf_norm, ← hg_norm]
    have hlhs : L⁻¹ * (L * |f y|) = |f y| := by field_simp
    have hrhs : L⁻¹ * (√L * ‖hf_lp.toLp f‖ + L * (√L * ‖hg_lp.toLp g‖)) =
        L⁻¹ * √L * ‖hf_lp.toLp f‖ + √L * ‖hg_lp.toLp g‖ := by field_simp
    linarith
  · have hsub_pos : Icc lo hi ⊆ symE lo hi := by
      rw [symE_eq_union hlo]; exact subset_union_right
    have hf_sub : ∀ t ∈ Icc lo hi, f y - f t = ∫ s in t..y, g s := by
      intro t ht
      have hy0 : 0 ≤ y := le_trans hlo.le hy_pos.1
      have ht0 : 0 ≤ t := le_trans hlo.le ht.1
      rw [hf_eq]
      simp only [H1D.antiderivStep, hy0, ht0, ↓reduceIte]
      have h1 : IntervalIntegrable g volume lo y :=
        (intervalIntegrable_of_integrableOn_symE hlo hg_int
          (by rw [symE_eq_union hlo]; exact Or.inr hy_pos)).1 hy0
      have h2 : IntervalIntegrable g volume lo t :=
        (intervalIntegrable_of_integrableOn_symE hlo hg_int
          (by rw [symE_eq_union hlo]; exact Or.inr ht)).1 ht0
      have h3 := intervalIntegral.integral_add_adjacent_intervals h2 (h2.symm.trans h1)
      linarith
    have hdiff_bd : ∀ t ∈ Icc lo hi, |f y - f t| ≤ √L * ‖hg_lp.toLp g‖ := by
      intro t ht
      rw [hf_sub t ht]
      rcases le_total t y with hty | hyt
      · have hsub_ty : Icc t y ⊆ symE lo hi := (Icc_subset_Icc ht.1 hy_pos.2).trans hsub_pos
        have hlen : y - t ≤ L := by linarith [ht.1, hy_pos.2]
        exact (hcs_ab hty hsub_ty hg_lp).trans
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlen) (norm_nonneg _))
      · rw [intervalIntegral.integral_symm, abs_neg]
        have hsub_yt : Icc y t ⊆ symE lo hi := (Icc_subset_Icc hy_pos.1 ht.2).trans hsub_pos
        have hlen : t - y ≤ L := by linarith [hy_pos.1, ht.2]
        exact (hcs_ab hyt hsub_yt hg_lp).trans
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlen) (norm_nonneg _))
    have hf_ii : IntervalIntegrable f volume lo hi := by
      rw [intervalIntegrable_iff, uIoc_of_le hlt.le]
      exact hf_int.mono_set (Ioc_subset_Icc_self.trans hsub_pos)
    have havg : L * f y = (∫ t in lo..hi, f t) + ∫ t in lo..hi, (f y - f t) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hf_ii,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hterm1 : |∫ t in lo..hi, f t| ≤ √L * ‖hf_lp.toLp f‖ :=
      hcs_ab hlt.le hsub_pos hf_lp
    have hterm2 : |∫ t in lo..hi, (f y - f t)| ≤ L * (√L * ‖hg_lp.toLp g‖) := by
      have h := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (a := lo) (b := hi)
        (f := fun t => f y - f t) hlt.le
      have hle : ∫ t in lo..hi, |f y - f t| ≤ ∫ _ in lo..hi, (√L * ‖hg_lp.toLp g‖) := by
        refine intervalIntegral.integral_mono_on hlt.le ?_ intervalIntegrable_const
          (fun t ht => hdiff_bd t ht)
        exact (intervalIntegrable_const.sub hf_ii).abs
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      exact h.trans hle
    have hcomb : L * |f y| ≤ √L * ‖hf_lp.toLp f‖ + L * (√L * ‖hg_lp.toLp g‖) := by
      calc L * |f y| = |L * f y| := by rw [abs_mul, abs_of_pos hL]
        _ = |(∫ t in lo..hi, f t) + ∫ t in lo..hi, (f y - f t)| := by rw [havg]
        _ ≤ |∫ t in lo..hi, f t| + |∫ t in lo..hi, (f y - f t)| := abs_add_le _ _
        _ ≤ √L * ‖hf_lp.toLp f‖ + L * (√L * ‖hg_lp.toLp g‖) := add_le_add hterm1 hterm2
    have hdiv := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.2 hL.le)
    rw [← hf_norm, ← hg_norm]
    have hlhs : L⁻¹ * (L * |f y|) = |f y| := by field_simp
    have hrhs : L⁻¹ * (√L * ‖hf_lp.toLp f‖ + L * (√L * ‖hg_lp.toLp g‖)) =
        L⁻¹ * √L * ‖hf_lp.toLp f‖ + √L * ‖hg_lp.toLp g‖ := by field_simp
    linarith

/-- One-step `HasDerivWithinAt` of `H1D.antiderivStep` on `Icc lo hi` and `Icc (-hi) (-lo)` via
continuous clamping to `ℝ`. -/
lemma hasDerivWithinAt_antiderivStep_Icc {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (c : ℝ × ℝ) {g : ℝ → ℝ} (hg : ContinuousOn g (symE lo hi)) :
    (∀ y ∈ Icc lo hi, HasDerivWithinAt (H1D.antiderivStep lo c g) (g y) (Icc lo hi) y) ∧
    (∀ y ∈ Icc (-hi) (-lo), HasDerivWithinAt (H1D.antiderivStep lo c g) (g y) (Icc (-hi) (-lo)) y) := by
  have hsub_pos : Icc lo hi ⊆ symE lo hi := by rw [symE_eq_union hlo]; exact subset_union_right
  have hsub_neg : Icc (-hi) (-lo) ⊆ symE lo hi := by rw [symE_eq_union hlo]; exact subset_union_left
  constructor
  · intro y hy
    let gext : ℝ → ℝ := fun t => g (max lo (min hi t))
    have hgext_cont : Continuous gext := by
      refine (hg.mono hsub_pos).comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun t => ?_
      exact ⟨le_max_left _ _, max_le hlt.le (min_le_left _ _)⟩
    have hgext_eq : ∀ t ∈ Icc lo hi, gext t = g t := fun t ht => by
      dsimp [gext]; rw [min_eq_right ht.2, max_eq_right ht.1]
    have hftc : HasDerivAt (fun u => c.2 + ∫ t in lo..u, gext t) (gext y) y := by
      have h := intervalIntegral.integral_hasDerivAt_right
        (hgext_cont.intervalIntegrable lo y)
        (hgext_cont.stronglyMeasurableAtFilter volume (𝓝 y))
        hgext_cont.continuousAt
      exact h.const_add c.2
    rw [hgext_eq y hy] at hftc
    refine hftc.hasDerivWithinAt.congr (fun u hu => ?_) ?_
    · simp only [H1D.antiderivStep, le_trans hlo.le hu.1, ↓reduceIte]
      congr 1
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hu.1] at ht
      exact (hgext_eq t ⟨ht.1, ht.2.trans hu.2⟩).symm
    · simp only [H1D.antiderivStep, le_trans hlo.le hy.1, ↓reduceIte]
      congr 1
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hy.1] at ht
      exact (hgext_eq t ⟨ht.1, ht.2.trans hy.2⟩).symm
  · intro y hy
    let gext : ℝ → ℝ := fun t => g (max (-hi) (min (-lo) t))
    have hgext_cont : Continuous gext := by
      refine (hg.mono hsub_neg).comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun t => ?_
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hgext_eq : ∀ t ∈ Icc (-hi) (-lo), gext t = g t := fun t ht => by
      dsimp [gext]; rw [min_eq_right ht.2, max_eq_right ht.1]
    have hftc : HasDerivAt (fun u => c.1 + ∫ t in (-lo)..u, gext t) (gext y) y := by
      have h := intervalIntegral.integral_hasDerivAt_right
        (hgext_cont.intervalIntegrable (-lo) y)
        (hgext_cont.stronglyMeasurableAtFilter volume (𝓝 y))
        hgext_cont.continuousAt
      exact h.const_add c.1
    rw [hgext_eq y hy] at hftc
    refine hftc.hasDerivWithinAt.congr (fun u hu => ?_) ?_
    · have hu0 : ¬ (0 ≤ u) := by linarith [hu.2]
      simp only [H1D.antiderivStep, hu0, ↓reduceIte]
      congr 1
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_ge hu.2] at ht
      exact (hgext_eq t ⟨hu.1.trans ht.1, ht.2⟩).symm
    · have hy0 : ¬ (0 ≤ y) := by linarith [hy.2]
      simp only [H1D.antiderivStep, hy0, ↓reduceIte]
      congr 1
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_ge hy.2] at ht
      exact (hgext_eq t ⟨hy.1.trans ht.1, ht.2⟩).symm

/-- Higher-order `ContDiffOn` of `H1D.derivRep` on each branch `Icc lo hi` and `Icc (-hi) (-lo)`,
with `iteratedDerivWithin s (derivRep r) = derivRep (r + s)`. -/
theorem H1D_contDiffOn_derivRep_branches {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j : ℕ)
    (u : H1D lo hi j) :
    ∀ (k : ℕ) (r : ℕ), r + k < j →
      (ContDiffOn ℝ (k : ℕ) (H1D.derivRep lo hi j u r) (Icc lo hi) ∧
       ∀ s ≤ k, ∀ y ∈ Icc lo hi,
         iteratedDerivWithin s (H1D.derivRep lo hi j u r) (Icc lo hi) y =
           H1D.derivRep lo hi j u (r + s) y) ∧
      (ContDiffOn ℝ (k : ℕ) (H1D.derivRep lo hi j u r) (Icc (-hi) (-lo)) ∧
       ∀ s ≤ k, ∀ y ∈ Icc (-hi) (-lo),
         iteratedDerivWithin s (H1D.derivRep lo hi j u r) (Icc (-hi) (-lo)) y =
           H1D.derivRep lo hi j u (r + s) y)
  | 0, r, hr => by
      have hc := H1D.derivRep_continuousOn hlo hlt j u r hr
      have hsub_pos : Icc lo hi ⊆ symE lo hi := by rw [symE_eq_union hlo]; exact subset_union_right
      have hsub_neg : Icc (-hi) (-lo) ⊆ symE lo hi := by rw [symE_eq_union hlo]; exact subset_union_left
      refine ⟨⟨contDiffOn_zero.2 (hc.mono hsub_pos), fun s hs y _ => ?_⟩,
              ⟨contDiffOn_zero.2 (hc.mono hsub_neg), fun s hs y _ => ?_⟩⟩
      · obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hs; simp
      · obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hs; simp
  | k + 1, r, hr => by
      obtain ⟨⟨hcd_pos, hit_pos⟩, ⟨hcd_neg, hit_neg⟩⟩ :=
        H1D_contDiffOn_derivRep_branches hlo hlt j u k (r + 1) (by omega)
      have hc1 := H1D.derivRep_continuousOn hlo hlt j u (r + 1) (by omega)
      have hstep := H1D.derivRep_step lo hi j u (by omega : r < j)
      obtain ⟨hd_pos, hd_neg⟩ := hasDerivWithinAt_antiderivStep_Icc hlo hlt (u.2 ⟨r, by omega⟩) hc1
      rw [← hstep] at hd_pos hd_neg
      have hu_pos : UniqueDiffOn ℝ (Icc lo hi) := uniqueDiffOn_Icc hlt
      have hu_neg : UniqueDiffOn ℝ (Icc (-hi) (-lo)) := uniqueDiffOn_Icc (by linarith)
      have hder_pos : EqOn (derivWithin (H1D.derivRep lo hi j u r) (Icc lo hi))
          (H1D.derivRep lo hi j u (r + 1)) (Icc lo hi) := fun y hy =>
        (hd_pos y hy).derivWithin (hu_pos y hy)
      have hder_neg : EqOn (derivWithin (H1D.derivRep lo hi j u r) (Icc (-hi) (-lo)))
          (H1D.derivRep lo hi j u (r + 1)) (Icc (-hi) (-lo)) := fun y hy =>
        (hd_neg y hy).derivWithin (hu_neg y hy)
      constructor
      · refine ⟨?_, fun s hs y hy => ?_⟩
        · rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin hu_pos]
          exact ⟨fun y hy => (hd_pos y hy).differentiableWithinAt, fun h => by simp at h,
            hcd_pos.congr hder_pos⟩
        · cases s with
          | zero => simp
          | succ s =>
            rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hder_pos hy,
              hit_pos s (by omega) y hy, show r + 1 + s = r + (s + 1) by omega]
      · refine ⟨?_, fun s hs y hy => ?_⟩
        · rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin hu_neg]
          exact ⟨fun y hy => (hd_neg y hy).differentiableWithinAt, fun h => by simp at h,
            hcd_neg.congr hder_neg⟩
        · cases s with
          | zero => simp
          | succ s =>
            rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hder_neg hy,
              hit_neg s (by omega) y hy, show r + 1 + s = r + (s + 1) by omega]

/-! ### 3. Density of `IsTest1D` in `L2E` -/

/-- `IsTest1D lo hi` is dense in `L2E lo hi`: any `g : L2E lo hi` can be approximated in `L²` to
within any `ε > 0` by a test function `φ` satisfying `IsTest1D lo hi φ`. -/
theorem exists_isTest1D_L2_approx {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (g : L2E lo hi) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, IsTest1D lo hi φ ∧
      ∃ hφ_lp : MemLp φ 2 (volume.restrict (symE lo hi)),
        ‖g - hφ_lp.toLp φ‖ < ε := by
  let μ := volume.restrict (symE lo hi)
  have : IsFiniteMeasure μ := isFiniteMeasure_symE hlo
  let U := Ioo (-hi) (-lo) ∪ Ioo lo hi
  have hU_open : IsOpen U := isOpen_Ioo.union isOpen_Ioo
  have hμ_eq : μ = volume.restrict U := volume_restrict_symE_eq_open hlo
  have hmemLp_test : ∀ φ, IsTest1D lo hi φ → MemLp φ 2 μ := fun φ hφ => by
    obtain ⟨M, hM⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn hφ.1.continuous.continuousOn
    refine MemLp.of_bound hφ.1.continuous.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
    exact hM y hy
  let V : Submodule ℝ (L2E lo hi) :=
    { carrier := {v | ∃ φ : ℝ → ℝ, IsTest1D lo hi φ ∧ (v : ℝ → ℝ) =ᵐ[μ] φ}
      add_mem' := by
        rintro u v ⟨φ, hφ, hu⟩ ⟨ψ, hψ, hv⟩
        obtain ⟨δ₁, hδ₁, hs₁⟩ := hφ.2
        obtain ⟨δ₂, hδ₂, hs₂⟩ := hψ.2
        refine ⟨fun y => φ y + ψ y, ⟨hφ.1.add hψ.1, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy => ?_⟩, ?_⟩
        · have h1 : |y| ≤ lo + δ₁ ∨ hi - δ₁ ≤ |y| := by
            rcases hy with h | h
            · exact Or.inl (h.trans (by linarith [min_le_left δ₁ δ₂]))
            · exact Or.inr (le_trans (by linarith [min_le_left δ₁ δ₂]) h)
          have h2 : |y| ≤ lo + δ₂ ∨ hi - δ₂ ≤ |y| := by
            rcases hy with h | h
            · exact Or.inl (h.trans (by linarith [min_le_right δ₁ δ₂]))
            · exact Or.inr (le_trans (by linarith [min_le_right δ₁ δ₂]) h)
          simp only [hs₁ y h1, hs₂ y h2, add_zero]
        · filter_upwards [Lp.coeFn_add u v, hu, hv] with y hadd h1 h2
          rw [hadd, Pi.add_apply, h1, h2]
      zero_mem' := ⟨0, ⟨contDiff_const, 1, zero_lt_one, fun _ _ => rfl⟩, Lp.coeFn_zero _ _ _⟩
      smul_mem' := by
        rintro c u ⟨φ, hφ, hu⟩
        obtain ⟨δ, hδ, hs⟩ := hφ.2
        refine ⟨fun y => c * φ y, ⟨contDiff_const.mul hφ.1, δ, hδ, fun y hy => by simp [hs y hy]⟩, ?_⟩
        filter_upwards [Lp.coeFn_smul c u, hu] with y hsm h1
        rw [hsm, Pi.smul_apply, smul_eq_mul, h1] }
  have hV_dense : Dense (V : Set (L2E lo hi)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    intro h hh
    have hh_orth : ∀ v ∈ V, ⟪v, h⟫ = 0 := fun v hv =>
      (Submodule.mem_orthogonal _ _).mp hh v (Submodule.le_topologicalClosure V hv)
    let hfn : ℝ → ℝ := (h : ℝ → ℝ)
    have hh_intU : IntegrableOn hfn U volume := by
      have h1 : Integrable hfn μ := (Lp.memLp h).integrable one_le_two
      rwa [hμ_eq] at h1
    have hzero_U : ∀ᵐ y ∂volume, y ∈ U → hfn y = 0 := by
      refine hU_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero hh_intU.locallyIntegrableOn ?_
      intro φ hφ_cd hφ_comp hφ_sub
      have hφ_test : IsTest1D lo hi φ := isTest1D_of_compact_open hlo hlt hφ_cd hφ_comp hφ_sub
      let v : L2E lo hi := (hmemLp_test φ hφ_test).toLp φ
      have h0 : ⟪v, h⟫ = 0 := hh_orth v ⟨φ, hφ_test, MemLp.coeFn_toLp _⟩
      rw [L2.inner_def] at h0
      have h1 : (∫ y, φ y • hfn y) = ∫ y in U, φ y * hfn y := by
        rw [← integral_indicator hU_open.measurableSet]
        congr 1; ext y
        by_cases hy : y ∈ U
        · simp [hy]
        · have hφ0 : φ y = 0 := by by_contra hne; exact hy (hφ_sub (subset_tsupport φ hne))
          simp [hy, hφ0]
      rw [h1, ← hμ_eq]
      have h2 : (∫ y, φ y * hfn y ∂μ) = ∫ y, ⟪(v : ℝ → ℝ) y, hfn y⟫ ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [(hmemLp_test φ hφ_test).coeFn_toLp] with y hy
        rw [hy]; show φ y * hfn y = hfn y * φ y; ring
      rw [h2]; exact h0
    refine Lp.ext ?_
    have h1 : hfn =ᵐ[μ] (0 : ℝ → ℝ) := by
      rw [Filter.EventuallyEq, hμ_eq, ae_restrict_iff' hU_open.measurableSet]
      exact hzero_U
    exact h1.trans (Lp.coeFn_zero ℝ 2 μ).symm
  rw [Metric.dense_iff] at hV_dense
  obtain ⟨v, hv_dist, hv_mem⟩ := hV_dense g ε hε
  obtain ⟨φ, hφ_test, hv_eq⟩ := hv_mem
  have hφ_lp := hmemLp_test φ hφ_test
  have hv_toLp : v = hφ_lp.toLp φ := Lp.ext (hv_eq.trans hφ_lp.coeFn_toLp.symm)
  refine ⟨φ, hφ_test, hφ_lp, ?_⟩
  rw [← hv_toLp, ← dist_eq_norm, dist_comm]
  exact hv_dist

/-! ### 4. Period-uniform Riemann-sum weight bound -/

/-- Period-uniform Fourier weight summability:
`∑_{n ≥ 1} (π * N * (1 + (n / N)^2))⁻¹ ≤ 1 / 2` for every `N ≥ 1`. -/
theorem summable_and_tsum_inv_piN_one_add_sq {N : ℕ} (hN : 1 ≤ N) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (π * (N : ℝ) * (1 + ((n : ℝ) / N) ^ 2))⁻¹) ∧
    (∑' n : ℕ, if n = 0 then (0 : ℝ) else (π * (N : ℝ) * (1 + ((n : ℝ) / N) ^ 2))⁻¹) ≤ 1 / 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  let w : ℕ → ℝ := fun n => if n = 0 then 0 else (π * (N : ℝ) * (1 + ((n : ℝ) / N) ^ 2))⁻¹
  have hw_nn : ∀ n, 0 ≤ w n := fun n => by
    dsimp [w]; split_ifs <;> positivity
  have hfin : ∀ M : ℕ, ∑ n ∈ Finset.range M, w n ≤ 1 / 2 := by
    intro M
    have hstep : ∀ n : ℕ, 1 ≤ n →
        w n ≤ π⁻¹ * (Real.arctan ((n : ℝ) / N) - Real.arctan (((n - 1 : ℕ) : ℝ) / N)) := by
      intro n hn
      have hn0 : n ≠ 0 := by omega
      simp only [w, hn0, ↓reduceIte]
      set a : ℝ := ((n - 1 : ℕ) : ℝ) / N
      set b : ℝ := (n : ℝ) / N
      have hab : a < b := by
        dsimp [a, b]
        rw [div_lt_div_iff_of_pos_right hNpos]
        exact_mod_cast (show n - 1 < n by omega)
      have hba : b - a = (N : ℝ)⁻¹ := by
        dsimp [a, b]
        rw [← sub_div, Nat.cast_sub hn, Nat.cast_one, sub_sub_cancel, one_div]
      have hdiff : ∀ t ∈ Icc a b, HasDerivAt Real.arctan (1 / (1 + t ^ 2)) t := fun t _ =>
        Real.hasDerivAt_arctan t
      have hcont : ContinuousOn (fun t : ℝ => 1 / (1 + t ^ 2)) (Icc a b) :=
        continuousOn_const.div (continuous_const.add (continuous_pow 2)).continuousOn
          fun t _ => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hdiff t (by rwa [uIcc_of_le hab.le] at ht))
        (hcont.mono (by rw [uIcc_of_le hab.le])).intervalIntegrable
      have hmono : ∫ _ in a..b, (1 / (1 + b ^ 2)) ≤ ∫ t in a..b, (1 / (1 + t ^ 2)) := by
        refine intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
          (hcont.mono (by rw [uIcc_of_le hab.le])).intervalIntegrable fun t ht => ?_
        have ht0 : 0 ≤ t := le_trans (div_nonneg (Nat.cast_nonneg _) hNpos.le) ht.1
        have hsq : t ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ht0 ht.2 2
        exact one_div_le_one_div_of_le (by linarith [sq_nonneg t]) (by linarith)
      rw [intervalIntegral.integral_const, smul_eq_mul, hba, hftc] at hmono
      have hrew : (π * (N : ℝ) * (1 + b ^ 2))⁻¹ = π⁻¹ * ((N : ℝ)⁻¹ * (1 / (1 + b ^ 2))) := by
        rw [one_div, mul_inv, mul_inv]; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 pi_pos.le)
    have htele : ∀ K : ℕ, ∑ n ∈ Finset.range K, w n ≤
        π⁻¹ * Real.arctan ((((K - 1 : ℕ) : ℝ)) / N) := by
      intro K
      induction K with
      | zero => simp [Real.arctan_zero]
      | succ K ih =>
        rw [Finset.sum_range_succ]
        cases K with
        | zero => simp [w, Real.arctan_zero]
        | succ K =>
          have h1 := hstep (K + 1) (by omega)
          simp only [Nat.add_sub_cancel] at h1 ih ⊢
          linarith
    have harctan : Real.arctan (((M - 1 : ℕ) : ℝ) / N) ≤ π / 2 := (Real.arctan_lt_pi_div_two _).le
    calc ∑ n ∈ Finset.range M, w n
        ≤ π⁻¹ * Real.arctan (((M - 1 : ℕ) : ℝ) / N) := htele M
      _ ≤ π⁻¹ * (π / 2) := mul_le_mul_of_nonneg_left harctan (inv_nonneg.2 pi_pos.le)
      _ = 1 / 2 := by field_simp
  have hsum : Summable w := summable_of_sum_range_le hw_nn hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hfin⟩

end SQG.Cyl
