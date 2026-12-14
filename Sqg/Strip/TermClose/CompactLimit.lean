/-
`sqg.tex`, Section 10.2 (`p:terminal`, lines 1963–2064):
Compactness limit `K → ∞` (`SQG.TermClose.terminal_compact_limit`) taking any `K`-indexed
family of Galerkin solutions `U_seq K` (`K ≥ max (3 * N / 2) 1`) with uniform-in-`K`
`HmLe i` and `ranP` bounds, and extracting a smooth-in-space / continuous-in-`H^{i-1}` limit
`(f, α, β)` satisfying `IsTerminalSolData`, coefficient vanishing outside `Ap`, and exact
lower semicontinuity for `HmLe i (f s)`, `HmLe 0 (wtdFn S.P (f s))`, and `HmLe 0 (ranP ...)`.

Imports ONLY `Sqg.Strip.TermClose.HighL2` (strictly upstream of `Sqg/Strip/Terminal.lean`).
Zero `sorry`, zero `maxHeartbeats`, strictly standard Lean axioms.
-/
import Sqg.Strip.TermClose.HighL2

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal ENNReal BigOperators Classical

noncomputable section

namespace SQG.TermClose

open SQG SQG.Cyl SQG.PassageAux

/-! ### Part 1: Elementary `HmLe` utilities, lower semicontinuity, and `K`-uniform `fullGalProj` bound -/

/-- Convenience wrapper for adding two `HmLe` bounds on continuous functions. -/
private lemma hmLe_add_cont {P : Profile} (hP : P.IsStrip) {N : ℕ} {m : ℕ}
    {f g : ℝ × ℝ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf_c : ContinuousOn f (univ ×ˢ P.E)) (hg_c : ContinuousOn g (univ ×ˢ P.E))
    (hf : HmLe (N : ℝ) P m f A) (hg : HmLe (N : ℝ) P m g B) :
    HmLe (N : ℝ) P m (fun q => f q + g q) (((m + 1 : ℕ) : ℝ) * (A + B)) := by
  have hlo := hP.lo_pos
  have hint : ∀ {h : ℝ × ℝ → ℝ}, ContinuousOn h (univ ×ˢ P.E) →
      IntegrableOn h (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) volume := fun hc =>
    ((hc.mono (Set.prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE (hi := P.hi) hlo))).mono_set
      (Set.prod_mono Ioc_subset_Icc_self subset_rfl)
  exact hmLeRaw_add hlo hA hB (hint hf_c) (hint hg_c) hf hg

/-- Transfer `HmLe` across functions agreeing pointwise on `univ ×ˢ P.E`. -/
private lemma hmLe_congr_onE {P : Profile} (hP : P.IsStrip) {N : ℕ} {m : ℕ}
    {f g : ℝ × ℝ → ℝ} {A : ℝ}
    (heq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → f q = g q) (hf : HmLe (N : ℝ) P m f A) :
    HmLe (N : ℝ) P m g A := by
  have hlo := hP.lo_pos
  have hmeas : cylMeas (N : ℝ) P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hae : f =ᵐ[cylMeas (N : ℝ) P.lo P.hi] g := by
    rw [hmeas]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
    exact heq q hq.2
  refine ⟨hf.1.congr hae, ?_⟩
  change hmSqRaw (N : ℝ) P.lo P.hi m m g ≤ ENNReal.ofReal (A ^ 2)
  have hweak : ∀ i j : ℕ, weakL2Raw (N : ℝ) P.lo P.hi i j g = weakL2Raw (N : ℝ) P.lo P.hi i j f := fun i j => by
    unfold weakL2Raw
    refine iSup_congr fun ψ => congrArg ENNReal.ofReal (congrArg abs (integral_congr_ae ?_))
    filter_upwards [hae] with q hq; rw [hq]
  have hf2 : hmSqRaw (N : ℝ) P.lo P.hi m m f ≤ ENNReal.ofReal (A ^ 2) := hf.2
  unfold hmSqRaw at hf2 ⊢
  simp_rw [hweak]
  exact hf2

/-- Constant function `1` has `HmLe N P m (fun _ => 1) √(2πN · vol(P.E))` for any `m : ℕ`. -/
private lemma hmLe_const_one {P : Profile} (hP : P.IsStrip) {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    HmLe (N : ℝ) P m (fun _ => (1 : ℝ)) (√(2 * π * (N : ℝ) * (volume P.E).toReal)) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have h2πN : (0 : ℝ) < 2 * π * (N : ℝ) := by positivity
  have hmeas : cylMeas (N : ℝ) P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hE_fin : volume P.E < ⊤ := (isCompact_symE (hi := P.hi) hlo).measure_lt_top
  have hvol_eq : (cylMeas (N : ℝ) P.lo P.hi univ).toReal = 2 * π * (N : ℝ) * (volume P.E).toReal := by
    rw [hmeas, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal h2πN.le, profile_E_eq_symE P]
  have hfin_cyl : IsFiniteMeasure (cylMeas (N : ℝ) P.lo P.hi) :=
    ⟨by rw [hmeas, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_zero]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE_fin⟩
  have h1_int : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) (cylMeas (N : ℝ) P.lo P.hi) := integrable_const 1
  -- All weak derivatives of order `(i, j) ≠ (0, 0)` of `1` vanish by 1D FTC:
  have hweak_zero : ∀ i j : ℕ, 0 < i + j → weakL2Raw (N : ℝ) P.lo P.hi i j (fun _ => (1 : ℝ)) = 0 := by
    intro i j hij
    refine le_antisymm (iSup_le fun ⟨ψ, hψ_test, _⟩ => ?_) bot_le
    have hint0 : (∫ q, (1 : ℝ) * dxyRaw i j ψ q ∂(cylMeas (N : ℝ) P.lo P.hi)) = 0 := by
      simp only [one_mul]
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · -- `i = 0`, `j ≥ 1`: integrate in `y` first using compact support of `ψ` in `Ioo (-hi) (-lo) ∪ Ioo lo hi`
        have hj_pos : 1 ≤ j := by omega
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        have hψ_cd := contDiff_dxyRaw 0 j' hψ_test.1
        have hφ_test : IsCylTest (N : ℝ) P.lo P.hi (dxyRaw 0 j' ψ) := isCylTest_dxyRaw 0 j' hψ_test
        have hEq : ∀ q, dxyRaw 0 (j' + 1) ψ q = deriv (fun y => dxyRaw 0 j' ψ (q.1, y)) q.2 :=
          fun q => dxyRaw_eq_deriv_y 0 j' hψ_test.1 q
        simp_rw [hEq]
        rw [cylMeas, integral_prod _ (by
          have hc : Continuous (fun q : ℝ × ℝ => deriv (fun y => dxyRaw 0 j' ψ (q.1, y)) q.2) := by
            have := (contDiff_dxyRaw 0 (j' + 1) hψ_test.1).continuous
            exact this.congr fun q => hEq q
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
          exact ((hc.continuousOn.mono (subset_univ _)).integrableOn_compact
            (isCompact_Icc.prod (isCompact_symE (hi := P.hi) hlo))).mono_set
            (Set.prod_mono Ioc_subset_Icc_self subset_rfl))]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
        change (∫ y in symE P.lo P.hi, deriv (fun t => dxyRaw 0 j' ψ (x, t)) y) = 0
        have hE : symE P.lo P.hi = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := symE_eq_union hlo
        have hdisj : Disjoint (Icc (-P.hi) (-P.lo)) (Icc P.lo P.hi) :=
          Set.disjoint_left.2 fun y h1 h2 => by linarith [h1.2, h2.1, hlo]
        have hc_y : Continuous (fun y => deriv (fun t => dxyRaw 0 j' ψ (x, t)) y) := by
          have := ((contDiff_dxyRaw 0 (j' + 1) hψ_test.1).continuous.comp
            (continuous_const (y := x) |>.prodMk continuous_id))
          exact this.congr fun y => hEq (x, y)
        rw [hE, setIntegral_union hdisj measurableSet_Icc
          (hc_y.continuousOn.integrableOn_compact isCompact_Icc)
          (hc_y.continuousOn.integrableOn_compact isCompact_Icc)]
        have hftc : ∀ (a b : ℝ), a ≤ b →
            (∀ y ∈ Icc a b, HasDerivAt (fun t => dxyRaw 0 j' ψ (x, t)) (deriv (fun t => dxyRaw 0 j' ψ (x, t)) y) y) →
            dxyRaw 0 j' ψ (x, a) = 0 → dxyRaw 0 j' ψ (x, b) = 0 →
            (∫ y in Icc a b, deriv (fun t => dxyRaw 0 j' ψ (x, t)) y) = 0 := fun a b hab hd ha hb => by
          rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hab,
            intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => hd y (by rwa [uIcc_of_le hab] at hy))
              (hc_y.intervalIntegrable a b), ha, hb, sub_self]
        have hdiff_y : ∀ y : ℝ, HasDerivAt (fun t => dxyRaw 0 j' ψ (x, t)) (deriv (fun t => dxyRaw 0 j' ψ (x, t)) y) y :=
          fun y => ((hψ_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y).hasDerivAt
        obtain ⟨δ, hδ, hvan⟩ := hφ_test.2.2
        have hhi_pos : 0 < P.hi := lt_trans hlo hlt
        rw [hftc (-P.hi) (-P.lo) (by linarith) (fun y _ => hdiff_y y)
          (hvan (x, -P.hi) (Or.inr (by dsimp only; rw [abs_neg, abs_of_pos hhi_pos]; linarith)))
          (hvan (x, -P.lo) (Or.inl (by dsimp only; rw [abs_neg, abs_of_pos hlo]; linarith))),
          hftc P.lo P.hi hlt.le (fun y _ => hdiff_y y)
          (hvan (x, P.lo) (Or.inl (by dsimp only; rw [abs_of_pos hlo]; linarith)))
          (hvan (x, P.hi) (Or.inr (by dsimp only; rw [abs_of_pos hhi_pos]; linarith))), add_zero]
      · -- `i ≥ 1`: integrate in `x` first using `2πN`-periodicity of `ψ`
        obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        have hψ_cd := contDiff_dxyRaw i' j hψ_test.1
        have hφ_test : IsCylTest (N : ℝ) P.lo P.hi (dxyRaw i' j ψ) := isCylTest_dxyRaw i' j hψ_test
        have hEq : ∀ q, dxyRaw (i' + 1) j ψ q = deriv (fun x => dxyRaw i' j ψ (x, q.2)) q.1 :=
          fun q => dxyRaw_eq_deriv_x i' j hψ_test.1 q
        simp_rw [hEq]
        rw [cylMeas, integral_prod_symm _ (by
          have hc : Continuous (fun q : ℝ × ℝ => deriv (fun x => dxyRaw i' j ψ (x, q.2)) q.1) := by
            have := (contDiff_dxyRaw (i' + 1) j hψ_test.1).continuous
            exact this.congr fun q => hEq q
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
          exact ((hc.continuousOn.mono (subset_univ _)).integrableOn_compact
            (isCompact_Icc.prod (isCompact_symE (hi := P.hi) hlo))).mono_set
            (Set.prod_mono Ioc_subset_Icc_self subset_rfl))]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
        change (∫ x in Ioc (0 : ℝ) (2 * π * N), deriv (fun t => dxyRaw i' j ψ (t, y)) x) = 0
        rw [← intervalIntegral.integral_of_le h2πN.le]
        have hc_x : Continuous (fun x => deriv (fun t => dxyRaw i' j ψ (t, y)) x) := by
          have := ((contDiff_dxyRaw (i' + 1) j hψ_test.1).continuous.comp
            (continuous_id.prodMk (continuous_const (y := y))))
          exact this.congr fun x => hEq (x, y)
        have hdiff_x : ∀ x : ℝ, HasDerivAt (fun t => dxyRaw i' j ψ (t, y)) (deriv (fun t => dxyRaw i' j ψ (t, y)) x) x :=
          fun x => ((hψ_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x).hasDerivAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdiff_x x) (hc_x.intervalIntegrable _ _)]
        have hper := hφ_test.2.1 (0, y)
        dsimp only at hper; rw [zero_add] at hper
        linarith
    rw [hint0, abs_zero, ENNReal.ofReal_zero]
  -- At `(0, 0)`, Cauchy–Schwarz gives `weakL2Raw 0 0 1 ≤ √(2πN · vol(P.E))`:
  have hweak_00 : weakL2Raw (N : ℝ) P.lo P.hi 0 0 (fun _ => (1 : ℝ)) ≤
      ENNReal.ofReal (√(2 * π * (N : ℝ) * (volume P.E).toReal)) := by
    refine iSup_le fun ⟨ψ, hψ_test, hψ_L2⟩ => ENNReal.ofReal_le_ofReal ?_
    simp_rw [dxyRaw_zero_zero, one_mul]
    have hψ_lp : MemLp ψ 2 (cylMeas (N : ℝ) P.lo P.hi) := by
      obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc.prod (isCompact_symE (hi := P.hi) hlo)).exists_bound_of_continuousOn
        hψ_test.1.continuous.continuousOn
      have hfin_r : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi)) := by
        rw [← hmeas]; exact hfin_cyl
      rw [hmeas]
      refine MemLp.of_bound hψ_test.1.continuous.aestronglyMeasurable Mψ ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      exact hMψ q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩
    have h1_lp : MemLp (fun _ : ℝ × ℝ => (1 : ℝ)) 2 (cylMeas (N : ℝ) P.lo P.hi) := memLp_const 1
    have hcs := abs_real_inner_le_norm (h1_lp.toLp _) (hψ_lp.toLp ψ)
    have hinner : ⟪h1_lp.toLp (fun _ : ℝ × ℝ => (1 : ℝ)), hψ_lp.toLp ψ⟫ =
        ∫ q, ψ q ∂(cylMeas (N : ℝ) P.lo P.hi) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [h1_lp.coeFn_toLp, hψ_lp.coeFn_toLp] with q h1 h2
      simp only [RCLike.inner_apply, conj_trivial]; rw [h1, h2, mul_one]
    have hnorm1 : ‖h1_lp.toLp (fun _ : ℝ × ℝ => (1 : ℝ))‖ = √(2 * π * (N : ℝ) * (volume P.E).toReal) := by
      have hsq : ‖h1_lp.toLp (fun _ : ℝ × ℝ => (1 : ℝ))‖ ^ 2 = 2 * π * (N : ℝ) * (volume P.E).toReal := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq : (∫ q, ⟪h1_lp.toLp (fun _ : ℝ × ℝ => (1 : ℝ)) q,
            h1_lp.toLp (fun _ : ℝ × ℝ => (1 : ℝ)) q⟫ ∂(cylMeas (N : ℝ) P.lo P.hi)) =
            ∫ _ : ℝ × ℝ, (1 : ℝ) ∂(cylMeas (N : ℝ) P.lo P.hi) := by
          refine integral_congr_ae ?_
          filter_upwards [h1_lp.coeFn_toLp] with q hq
          simp only [RCLike.inner_apply, conj_trivial]; rw [hq, mul_one]
        rw [heq, integral_const, Measure.real, smul_eq_mul, mul_one, hvol_eq]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hnormψ : ‖hψ_lp.toLp ψ‖ ≤ 1 := by
      have hsq : ‖hψ_lp.toLp ψ‖ ^ 2 ≤ 1 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq : (∫ q, ⟪hψ_lp.toLp ψ q, hψ_lp.toLp ψ q⟫ ∂(cylMeas (N : ℝ) P.lo P.hi)) =
            ∫ q, ψ q ^ 2 ∂(cylMeas (N : ℝ) P.lo P.hi) := by
          refine integral_congr_ae ?_
          filter_upwards [hψ_lp.coeFn_toLp] with q hq
          simp only [RCLike.inner_apply, conj_trivial]; rw [hq, sq]
        rw [heq]; exact hψ_L2
      nlinarith [norm_nonneg (hψ_lp.toLp ψ)]
    rw [hinner, hnorm1] at hcs
    calc |∫ q, ψ q ∂(cylMeas (N : ℝ) P.lo P.hi)|
        ≤ √(2 * π * (N : ℝ) * (volume P.E).toReal) * ‖hψ_lp.toLp ψ‖ := hcs
      _ ≤ √(2 * π * (N : ℝ) * (volume P.E).toReal) * 1 :=
          mul_le_mul_of_nonneg_left hnormψ (Real.sqrt_nonneg _)
      _ = √(2 * π * (N : ℝ) * (volume P.E).toReal) := mul_one _
  refine ⟨h1_int, ?_⟩
  change hmSqRaw (N : ℝ) P.lo P.hi m m (fun _ => (1 : ℝ)) ≤ _
  unfold hmSqRaw
  have hsingle : ∀ a ∈ Finset.range (m + 1),
      (∑ b ∈ Finset.range (min m (m - a) + 1), weakL2Raw (N : ℝ) P.lo P.hi a b (fun _ => (1 : ℝ)) ^ 2) =
      if a = 0 then weakL2Raw (N : ℝ) P.lo P.hi 0 0 (fun _ => (1 : ℝ)) ^ 2 else 0 := fun a ha => by
    by_cases ha0 : a = 0
    · subst ha0; rw [ite_eq_left rfl, Nat.sub_zero, min_self, Finset.sum_eq_single 0]
      · intro b _ hb0; rw [hweak_zero 0 b (by omega), zero_pow (by norm_num)]
      · intro h0; exact absurd (Finset.mem_range.2 (by omega)) h0
    · rw [ite_eq_right ha0]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [hweak_zero a b (by omega), zero_pow (by norm_num)]
  rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' (Finset.range (m + 1)) 0,
    ite_eq_left (Finset.mem_range.2 (by omega))]
  calc weakL2Raw (N : ℝ) P.lo P.hi 0 0 (fun _ => (1 : ℝ)) ^ 2
      ≤ ENNReal.ofReal (√(2 * π * (N : ℝ) * (volume P.E).toReal)) ^ 2 :=
        pow_le_pow_left hweak_00 2
    _ = ENNReal.ofReal (√(2 * π * (N : ℝ) * (volume P.E).toReal) ^ 2) :=
        (ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2).symm

/-- `CmLe P m g M` + `PerX N g` implies `HmLe N P m g ((m + 1) * 2^m * M * √(2πN · vol(P.E)))`. -/
private lemma hmLe_of_cmLe_local {P : Profile} (hP : P.IsStrip) {N : ℕ} (hN : 1 ≤ N)
    {m : ℕ} {g : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg_per : PerX (N : ℝ) g) (hg_cm : CmLe P m g M) :
    HmLe (N : ℝ) P m g (((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m * M * √(2 * π * (N : ℝ) * (volume P.E).toReal)) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1_int : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) volume := by
    have hfin : volume (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top (isCompact_symE (hi := P.hi) hlo).measure_lt_top
    exact integrableOn_const hfin.ne
  have hres := hmLeRaw_mul_cm hN1 hlo hlt hM (Real.sqrt_nonneg _) hg_per hg_cm.1 hg_cm.2 h1_int
    (hmLe_const_one hP hN m)
  exact hmLe_congr_onE hP (fun q _ => by simp) hres

/-- Exact lower semicontinuity of `HmLe` under uniform convergence on `univ ×ˢ P.E` (zero constant loss). -/
private lemma hmLe_of_tendsto_uniform {P : Profile} (hP : P.IsStrip) {N : ℕ} (_hN : 1 ≤ N)
    {m : ℕ} {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hf_cont : ContinuousOn f (univ ×ˢ P.E))
    (hfn_hm : ∀ k, HmLe (N : ℝ) P m (fn k) C)
    (hunif : ∀ ε > 0, ∃ k₀, ∀ k ≥ k₀, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, |fn k q - f q| ≤ ε) :
    HmLe (N : ℝ) P m f C := by
  have hlo := hP.lo_pos
  have hmeas_eq : cylMeas (N : ℝ) P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hf_int : Integrable f (cylMeas (N : ℝ) P.lo P.hi) := by
    rw [hmeas_eq]
    exact ((hf_cont.mono (Set.prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE (hi := P.hi) hlo))).mono_set
      (Set.prod_mono Ioc_subset_Icc_self subset_rfl)
  have hμ_lt : cylMeas (N : ℝ) P.lo P.hi univ < ⊤ := by
    rw [hmeas_eq, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top (isCompact_symE (hi := P.hi) hlo).measure_lt_top
  have hmem_cyl : ∀ᵐ q ∂(cylMeas (N : ℝ) P.lo P.hi), q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi := by
    have h1 : ∀ᵐ q ∂(volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi)),
        q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi :=
      ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))
    rwa [← hmeas_eq] at h1
  -- For any test function `ψ`, `|∫ f · dxy ψ| ≤ liminf_k |∫ fn k · dxy ψ|`
  have hweak_le : ∀ (i j : ℕ), weakL2Raw (N : ℝ) P.lo P.hi i j f ≤
      liminf (fun k => weakL2Raw (N : ℝ) P.lo P.hi i j (fn k)) atTop := by
    intro i j
    refine iSup_le fun ⟨ψ, hψ_test, hψ_L2⟩ => ?_
    have hDψ_c : Continuous (dxyRaw i j ψ) := (contDiff_dxyRaw i j hψ_test.1).continuous
    obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π * N) |>.prod
      (isCompact_symE (hi := P.hi) hlo)).exists_bound_of_continuousOn hDψ_c.continuousOn
    set M0 : ℝ := max Mψ 0 + 1
    set V0 : ℝ := (cylMeas (N : ℝ) P.lo P.hi univ).toReal + 1
    have hlim_int : Tendsto (fun k => |∫ q, fn k q * dxyRaw i j ψ q ∂(cylMeas (N : ℝ) P.lo P.hi)|)
        atTop (𝓝 |∫ q, f q * dxyRaw i j ψ q ∂(cylMeas (N : ℝ) P.lo P.hi)|) := by
      refine Tendsto.abs ?_
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨k₀, hk₀⟩ := hunif (ε / (2 * M0 * V0)) (by positivity)
      refine ⟨k₀, fun k hk => ?_⟩
      rw [Real.dist_eq]
      have hmul_int : ∀ {g : ℝ × ℝ → ℝ}, Integrable g (cylMeas (N : ℝ) P.lo P.hi) →
          Integrable (fun q => g q * dxyRaw i j ψ q) (cylMeas (N : ℝ) P.lo P.hi) := fun {g} hg => by
        refine (hg.norm.const_mul M0).mono' (hg.aestronglyMeasurable.mul hDψ_c.aestronglyMeasurable) ?_
        filter_upwards [hmem_cyl] with q hq
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M0]
        have hb : |dxyRaw i j ψ q| ≤ M0 := by
          have := hMψ q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩
          rw [Real.norm_eq_abs] at this
          exact this.trans ((le_max_left Mψ 0).trans (by dsimp [M0]; linarith))
        exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      rw [← integral_sub (hmul_int (hfn_hm k).1) (hmul_int hf_int)]
      have hsub_bd : |∫ q, (fn k q * dxyRaw i j ψ q - f q * dxyRaw i j ψ q) ∂(cylMeas (N : ℝ) P.lo P.hi)| ≤
          (ε / (2 * M0 * V0) * M0) * (cylMeas (N : ℝ) P.lo P.hi univ).toReal := by
        have h1 := norm_integral_le_integral_norm
          (f := fun q => fn k q * dxyRaw i j ψ q - f q * dxyRaw i j ψ q) (μ := cylMeas (N : ℝ) P.lo P.hi)
        rw [Real.norm_eq_abs] at h1
        have hfin : IsFiniteMeasure (cylMeas (N : ℝ) P.lo P.hi) := ⟨hμ_lt⟩
        have h2 : (∫ q, ‖fn k q * dxyRaw i j ψ q - f q * dxyRaw i j ψ q‖ ∂(cylMeas (N : ℝ) P.lo P.hi)) ≤
            ∫ _ : ℝ × ℝ, (ε / (2 * M0 * V0) * M0) ∂(cylMeas (N : ℝ) P.lo P.hi) := by
          refine integral_mono_ae ((hmul_int (hfn_hm k).1).sub (hmul_int hf_int)).norm (integrable_const _) ?_
          filter_upwards [hmem_cyl] with q hq
          rw [Real.norm_eq_abs, show fn k q * dxyRaw i j ψ q - f q * dxyRaw i j ψ q =
            (fn k q - f q) * dxyRaw i j ψ q by ring, abs_mul]
          have hb : |dxyRaw i j ψ q| ≤ M0 := by
            have := hMψ q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩
            rw [Real.norm_eq_abs] at this
            exact this.trans ((le_max_left Mψ 0).trans (by dsimp [M0]; linarith))
          exact mul_le_mul (hk₀ k hk q ⟨trivial, hq.2⟩) hb (abs_nonneg _) (by positivity)
        rw [integral_const, Measure.real, smul_eq_mul, mul_comm] at h2
        exact h1.trans h2
      have hlt_ε : (ε / (2 * M0 * V0) * M0) * (cylMeas (N : ℝ) P.lo P.hi univ).toReal < ε := by
        have hM0 : 0 < M0 := by dsimp [M0]; positivity
        have hV0 : 0 < V0 := by dsimp [V0]; positivity
        have hVlt : (cylMeas (N : ℝ) P.lo P.hi univ).toReal < V0 := by dsimp [V0]; linarith
        have hsimp : ε / (2 * M0 * V0) * M0 = ε / (2 * V0) := by field_simp [hM0.ne', hV0.ne']
        rw [hsimp]
        calc ε / (2 * V0) * (cylMeas (N : ℝ) P.lo P.hi univ).toReal
            ≤ ε / (2 * V0) * V0 := mul_le_mul_of_nonneg_left hVlt.le (by positivity)
          _ = ε / 2 := by field_simp [hV0.ne']
          _ < ε := by linarith
      exact hsub_bd.trans_lt hlt_ε
    have hlim_enn : Tendsto (fun k => ENNReal.ofReal |∫ q, fn k q * dxyRaw i j ψ q ∂(cylMeas (N : ℝ) P.lo P.hi)|)
        atTop (𝓝 (ENNReal.ofReal |∫ q, f q * dxyRaw i j ψ q ∂(cylMeas (N : ℝ) P.lo P.hi)|)) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hlim_int
    rw [← hlim_enn.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun k =>
      le_iSup (fun ψ' : {ψ' : ℝ × ℝ → ℝ // IsCylTest (N : ℝ) P.lo P.hi ψ' ∧ ∫ q, ψ' q ^ 2 ∂(cylMeas (N : ℝ) P.lo P.hi) ≤ 1} =>
        ENNReal.ofReal |∫ q, fn k q * dxyRaw i j ψ'.1 q ∂(cylMeas (N : ℝ) P.lo P.hi)|) ⟨ψ, hψ_test, hψ_L2⟩)
  -- Sum squares via superadditivity of `liminf` on `ENNReal`:
  refine ⟨hf_int, ?_⟩
  change hmSqRaw (N : ℝ) P.lo P.hi m m f ≤ ENNReal.ofReal (C ^ 2)
  unfold hmSqRaw
  -- For any finite sum of nonneg `ENNReal` sequences, `∑ liminf ≤ liminf ∑`
  have hsum_liminf : ∀ {ι : Type} (s : Finset ι) (u : ι → ℕ → ℝ≥0∞),
      (∑ x ∈ s, liminf (u x) atTop) ≤ liminf (fun k => ∑ x ∈ s, u x k) atTop := by
    intro ι s u
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hfn : (fun k => ∑ x ∈ insert a s, u x k) = fun k => u a k + ∑ x ∈ s, u x k :=
        funext fun k => Finset.sum_insert ha
      rw [hfn]
      exact (add_le_add le_rfl ih).trans (ENNReal.le_liminf_add (u a) (fun k => ∑ x ∈ s, u x k))
  have hsq_liminf : ∀ (i j : ℕ), weakL2Raw (N : ℝ) P.lo P.hi i j f ^ 2 ≤
      liminf (fun k => weakL2Raw (N : ℝ) P.lo P.hi i j (fn k) ^ 2) atTop := fun i j => by
    have hmono : Monotone (fun x : ℝ≥0∞ => x ^ 2) := fun x y hxy => pow_le_pow_left hxy 2
    have hcont : Continuous (fun x : ℝ≥0∞ => x ^ 2) := ENNReal.continuous_pow 2
    have hle := hmono (hweak_le i j)
    have heq : (liminf (fun k => weakL2Raw (N : ℝ) P.lo P.hi i j (fn k)) atTop) ^ 2 ≤
        liminf (fun k => weakL2Raw (N : ℝ) P.lo P.hi i j (fn k) ^ 2) atTop :=
      (hmono.map_liminf_of_continuousAt (F := atTop) (fun k => weakL2Raw (N : ℝ) P.lo P.hi i j (fn k))
        hcont.continuousAt (by isBoundedDefault) (by isBoundedDefault)).le
    exact hle.trans heq
  calc ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (min m (m - a) + 1), weakL2Raw (N : ℝ) P.lo P.hi a b f ^ 2
      ≤ ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (min m (m - a) + 1),
          liminf (fun k => weakL2Raw (N : ℝ) P.lo P.hi a b (fn k) ^ 2) atTop :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hsq_liminf a b
    _ ≤ ∑ a ∈ Finset.range (m + 1),
          liminf (fun k => ∑ b ∈ Finset.range (min m (m - a) + 1), weakL2Raw (N : ℝ) P.lo P.hi a b (fn k) ^ 2) atTop :=
        Finset.sum_le_sum fun a _ => hsum_liminf _ _
    _ ≤ liminf (fun k => hmSqRaw (N : ℝ) P.lo P.hi m m (fn k)) atTop := hsum_liminf _ _
    _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal (C ^ 2)) atTop :=
        liminf_le_liminf (Eventually.of_forall fun k => (hfn_hm k).2)
    _ = ENNReal.ofReal (C ^ 2) := liminf_const _

/-- **`K`-uniform `HmLe` stability of `fullGalProj`** (constant `1`, independent of `K`!):
for any `1 ≤ N`, `1 ≤ K`, `1 ≤ r`, `r₀ ≤ r`, and continuous `g` with `HmLe N P r g A`,
`fullGalSynth N K r (fullGalProj P.lo P.hi N K r g)` has `HmLe N P r₀` with the SAME bound `A`! -/
private lemma hmLe_fullGalProj_le {P : Profile} (hP : P.IsStrip) {N K r r₀ : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (hr₀ : r₀ ≤ r) {g : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hg_c : ContinuousOn g (univ ×ˢ P.E)) (hg_hm : HmLe (N : ℝ) P r g A) :
    HmLe (N : ℝ) P r₀ (fullGalSynth N K r (fullGalProj P.lo P.hi N K r g)) A := by
  have hlo := hP.lo_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  obtain ⟨_, _, hExt⟩ := fullGalProj_props hP r hr
  obtain ⟨he0, hecs, _, _⟩ := hExt (K := K) hN hA hg_c hg_hm
  -- Identify `fullGalSynth (fullGalProj g) q = cylProj N (Finset.range (K + 1)) g q` for `q.2 ∈ P.E`!
  have hEq : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      cylProj N (Finset.range (K + 1) : Set ℕ) g q =
        fullGalSynth N K r (fullGalProj P.lo P.hi N K r g) q := fun q hq => by
    unfold cylProj
    rw [tsum_eq_sum (s := Finset.range (K + 1)) fun n hn => by
      have hn' : n ∉ (Finset.range (K + 1) : Set ℕ) := by simpa using hn
      exact ite_eq_right hn']
    have hsplit : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h0_mem : (0 : ℕ) ∈ ((insert 0 (Finset.Icc 1 K) : Finset ℕ) : Set ℕ) :=
      Finset.mem_coe.2 (Finset.mem_insert_self 0 _)
    rw [ite_eq_left h0_mem, ite_eq_left rfl]
    unfold fullGalSynth trigSumH1D
    have h0 : H1D.derivRep P.lo P.hi r (fullGalProj P.lo P.hi N K r g).1 0 q.2 = cylMode0 N g q.2 := by
      rw [he0 q.2 hq]; rfl
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_ins : n ∈ ((insert 0 (Finset.Icc 1 K) : Finset ℕ) : Set ℕ) :=
      Finset.mem_coe.2 (Finset.mem_insert_of_mem hn)
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
    have hc : H1D.derivRep P.lo P.hi r ((fullGalProj P.lo P.hi N K r g).2 ⟨n, hn⟩).1 0 q.2 = cylModeC N g n q.2 := by
      rw [(hecs ⟨n, hn⟩ q.2 hq).1]; rfl
    have hs : H1D.derivRep P.lo P.hi r ((fullGalProj P.lo P.hi N K r g).2 ⟨n, hn⟩).2 0 q.2 = cylModeS N g n q.2 := by
      rw [(hecs ⟨n, hn⟩ q.2 hq).2]; rfl
    rw [ite_eq_left hn_ins, ite_eq_right hn0]
    dsimp only
    rw [dite_eq_left hn, dite_eq_left hn, hc, hs]
  have hg_int : IntegrableOn g (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) volume :=
    ((hg_c.mono (Set.prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE (hi := P.hi) hlo))).mono_set
      (Set.prod_mono Ioc_subset_Icc_self subset_rfl)
  have hS_bd : ∀ n ∈ (Finset.range (K + 1) : Set ℕ), (n : ℝ) / N ≤ (K : ℝ) / N := fun n hn => by
    have hnK : n ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 hnK) hNpos.le
  -- `weakL2Raw a b (cylProj (range (K + 1)) g) ≤ weakL2Raw a b g` for EVERY `a + b ≤ r₀`!
  have hweak_le : ∀ (a b : ℕ), a + b ≤ r₀ →
      weakL2Raw (N : ℝ) P.lo P.hi a b (cylProj N (Finset.range (K + 1) : Set ℕ) g) ≤
        weakL2Raw (N : ℝ) P.lo P.hi a b g := fun a b hab => by
    have hfin : weakL2Raw (N : ℝ) P.lo P.hi a b g < ⊤ :=
      (weakL2Raw_le_of_hmLeRaw hA (by omega : a + b ≤ r) hg_hm).trans_lt ENNReal.ofReal_lt_top
    set w := (weakL2Raw (N : ℝ) P.lo P.hi a b g).toReal
    have hw_eq : weakL2Raw (N : ℝ) P.lo P.hi a b g = ENNReal.ofReal w := (ENNReal.ofReal_toReal hfin.ne).symm
    have h1 := weakL2Raw_cylProj_finite_bernstein hN hlo (R := (K : ℝ) / N) (A := w)
      (by positivity) ENNReal.toReal_nonneg hS_bd hg_int 0 (le_of_eq hw_eq)
    simpa [hw_eq] using h1
  have hcyl_int : Integrable (cylProj N (Finset.range (K + 1) : Set ℕ) g) (cylMeas (N : ℝ) P.lo P.hi) := by
    have hfs_c := fullGalSynth_continuousOn (N := N) hP hr (fullGalProj P.lo P.hi N K r g)
    have hfs_int : Integrable (fullGalSynth N K r (fullGalProj P.lo P.hi N K r g)) (cylMeas (N : ℝ) P.lo P.hi) := by
      rw [cylMeas, Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact ((hfs_c.mono (Set.prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE (hi := P.hi) hlo))).mono_set
        (Set.prod_mono Ioc_subset_Icc_self subset_rfl)
    refine hfs_int.congr ?_
    rw [cylMeas, Measure.prod_restrict, ← Measure.volume_eq_prod]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
    exact (hEq q hq.2).symm
  have hcyl_hm : HmLe (N : ℝ) P r₀ (cylProj N (Finset.range (K + 1) : Set ℕ) g) A := by
    refine ⟨hcyl_int, ?_⟩
    change hmSqRaw (N : ℝ) P.lo P.hi r₀ r₀ (cylProj N (Finset.range (K + 1) : Set ℕ) g) ≤ ENNReal.ofReal (A ^ 2)
    unfold hmSqRaw
    have h1 : (∑ a ∈ Finset.range (r₀ + 1), ∑ b ∈ Finset.range (min r₀ (r₀ - a) + 1),
          weakL2Raw (N : ℝ) P.lo P.hi a b (cylProj N (Finset.range (K + 1) : Set ℕ) g) ^ 2) ≤
        hmSqRaw (N : ℝ) P.lo P.hi r₀ r₀ g :=
      Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
        pow_le_pow_left (hweak_le a b (by have := Finset.mem_range.1 ha; have := Finset.mem_range.1 hb; omega)) 2
    exact h1.trans (hmLeRaw_mono_order hr₀ hg_hm).2
  exact hmLe_congr_onE hP hEq hcyl_hm

/-! ### Part 2: 1D Landau–Kolmogorov MVT & `C⁰ + H^6 → H^3` Interpolation -/

/-- Elementary 1D Landau–Kolmogorov inequality on a closed interval `[a, b]` (`a < b`)
via two applications of the Mean Value Theorem:
`|f'(t)| ≤ (4 / (b - a)) * M₀ + 3 * √(M₀ * (M₂ + 1))`. -/
private lemma landau_kolmogorov_1d {a b M₀ M₂ : ℝ} (hab : a < b) (hM₀ : 0 ≤ M₀) (hM₂ : 0 ≤ M₂)
    {f f' : ℝ → ℝ}
    (hf_c : ContinuousOn f (Icc a b))
    (_hf'_c : ContinuousOn f' (Icc a b))
    (hf_d : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hf'_lip : ∀ s t, s ∈ Icc a b → t ∈ Icc a b → |f' t - f' s| ≤ M₂ * |t - s|)
    (hf_bd : ∀ t ∈ Icc a b, |f t| ≤ M₀) :
    ∀ t ∈ Icc a b, |f' t| ≤ (4 / (b - a)) * M₀ + 3 * √(M₀ * (M₂ + 1)) := by
  have hba : 0 < b - a := sub_pos.2 hab
  intro t ht
  -- Step 1: for any `0 < h ≤ (b - a) / 2`, `|f' t| ≤ 2 * M₀ / h + M₂ * h`!
  have hstep : ∀ h : ℝ, 0 < h → h ≤ (b - a) / 2 → |f' t| ≤ 2 * M₀ / h + M₂ * h := by
    intro h hh hle
    by_cases hmid : t ≤ (a + b) / 2
    · -- Use `[t, t + h] ⊆ [a, b]`
      have hth_mem : t + h ∈ Icc a b := ⟨by linarith [ht.1], by linarith⟩
      have hsub : Icc t (t + h) ⊆ Icc a b := Icc_subset_Icc ht.1 hth_mem.2
      obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : t < t + h)
        (hf_c.mono hsub) (fun x hx => hf_d x ⟨lt_of_le_of_lt ht.1 hx.1, lt_of_lt_of_le hx.2 hth_mem.2⟩)
      have hcI : c ∈ Icc a b := hsub (Ioo_subset_Icc_self hc)
      have hslope_bd : |f' c| ≤ 2 * M₀ / h := by
        rw [hsl, show t + h - t = h by ring, abs_div, abs_of_pos hh]
        refine div_le_div_of_nonneg_right ?_ hh.le
        calc |f (t + h) - f t| ≤ |f (t + h)| + |f t| := abs_sub _ _
          _ ≤ M₀ + M₀ := add_le_add (hf_bd _ hth_mem) (hf_bd _ ht)
          _ = 2 * M₀ := by ring
      have hdiff_bd : |f' t - f' c| ≤ M₂ * h := by
        have h1 := hf'_lip c t hcI ht
        have hct : |t - c| ≤ h := by
          rw [abs_of_nonpos (by linarith [hc.1])]; linarith [hc.2]
        exact h1.trans (mul_le_mul_of_nonneg_left hct hM₂)
      calc |f' t| = |(f' t - f' c) + f' c| := by ring_nf
        _ ≤ |f' t - f' c| + |f' c| := abs_add_le _ _
        _ ≤ M₂ * h + 2 * M₀ / h := add_le_add hdiff_bd hslope_bd
        _ = 2 * M₀ / h + M₂ * h := by ring
    · -- Use `[t - h, t] ⊆ [a, b]`
      have hth_mem : t - h ∈ Icc a b := ⟨by linarith, by linarith [ht.2]⟩
      have hsub : Icc (t - h) t ⊆ Icc a b := Icc_subset_Icc hth_mem.1 ht.2
      obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : t - h < t)
        (hf_c.mono hsub) (fun x hx => hf_d x ⟨lt_of_le_of_lt hth_mem.1 hx.1, lt_of_lt_of_le hx.2 ht.2⟩)
      have hcI : c ∈ Icc a b := hsub (Ioo_subset_Icc_self hc)
      have hslope_bd : |f' c| ≤ 2 * M₀ / h := by
        rw [hsl, show t - (t - h) = h by ring, abs_div, abs_of_pos hh]
        refine div_le_div_of_nonneg_right ?_ hh.le
        calc |f t - f (t - h)| ≤ |f t| + |f (t - h)| := abs_sub _ _
          _ ≤ M₀ + M₀ := add_le_add (hf_bd _ ht) (hf_bd _ hth_mem)
          _ = 2 * M₀ := by ring
      have hdiff_bd : |f' t - f' c| ≤ M₂ * h := by
        have h1 := hf'_lip c t hcI ht
        have hct : |t - c| ≤ h := by
          rw [abs_of_nonneg (by linarith [hc.2])]; linarith [hc.1]
        exact h1.trans (mul_le_mul_of_nonneg_left hct hM₂)
      calc |f' t| = |(f' t - f' c) + f' c| := by ring_nf
        _ ≤ |f' t - f' c| + |f' c| := abs_add_le _ _
        _ ≤ M₂ * h + 2 * M₀ / h := add_le_add hdiff_bd hslope_bd
        _ = 2 * M₀ / h + M₂ * h := by ring
  -- Step 2: optimize `h`
  rcases eq_or_lt_of_le hM₀ with rfl | hM₀_pos
  · -- `M₀ = 0`: `|f' t| ≤ M₂ * h` for all small `h > 0`, hence `|f' t| = 0`
    have hle0 : |f' t| ≤ 0 := by
      by_contra hpos; push Not at hpos
      let h : ℝ := min ((b - a) / 2) (|f' t| / (2 * (M₂ + 1)))
      have hh : 0 < h := lt_min (by positivity) (by positivity)
      have h1 := hstep h hh (min_le_left _ _)
      rw [mul_zero, zero_div, zero_add] at h1
      have h2 : M₂ * h ≤ M₂ * (|f' t| / (2 * (M₂ + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM₂
      have h3 : M₂ * (|f' t| / (2 * (M₂ + 1))) < |f' t| := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith [hM₂, hpos]
      linarith
    have := le_antisymm hle0 (abs_nonneg _)
    simp [this]
  · let h_opt : ℝ := √(M₀ / (M₂ + 1))
    have hh_opt : 0 < h_opt := Real.sqrt_pos.2 (div_pos hM₀_pos (by linarith))
    by_cases hcmp : h_opt ≤ (b - a) / 2
    · have h1 := hstep h_opt hh_opt hcmp
      have hM2_le : M₂ ≤ M₂ + 1 := by linarith
      have h2 : 2 * M₀ / h_opt = 2 * √(M₀ * (M₂ + 1)) := by
        have hsq : √(M₀ / (M₂ + 1)) * √(M₀ * (M₂ + 1)) = M₀ := by
          rw [← Real.sqrt_mul (by positivity), show M₀ / (M₂ + 1) * (M₀ * (M₂ + 1)) = M₀ ^ 2 by field_simp [(by linarith : M₂ + 1 ≠ 0)],
            Real.sqrt_sq hM₀_pos.le]
        rw [div_eq_iff hh_opt.ne']
        dsimp only [h_opt]; linarith
      have h3 : M₂ * h_opt ≤ √(M₀ * (M₂ + 1)) := by
        have hsq : (M₂ + 1) * h_opt = √(M₀ * (M₂ + 1)) := by
          have hpos : 0 < M₂ + 1 := by linarith
          dsimp only [h_opt]
          rw [Real.sqrt_div hM₀_pos.le, Real.sqrt_mul hM₀_pos.le]
          have hne : √(M₂ + 1) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
          field_simp [hne]
          rw [Real.sq_sqrt hpos.le]
        calc M₂ * h_opt ≤ (M₂ + 1) * h_opt := mul_le_mul_of_nonneg_right hM2_le hh_opt.le
          _ = √(M₀ * (M₂ + 1)) := hsq
      have h4 : 0 ≤ (4 / (b - a)) * M₀ := by positivity
      linarith
    · push Not at hcmp
      have h1 := hstep ((b - a) / 2) (by positivity) le_rfl
      have h2 : 2 * M₀ / ((b - a) / 2) = (4 / (b - a)) * M₀ := by field_simp [hba.ne']; ring
      have h3 : M₂ * ((b - a) / 2) ≤ (M₂ + 1) * h_opt :=
        mul_le_mul (by linarith) hcmp.le (by positivity) (by linarith)
      have h4 : (M₂ + 1) * h_opt = √(M₀ * (M₂ + 1)) := by
        have hpos : 0 < M₂ + 1 := by linarith
        dsimp only [h_opt]
        rw [Real.sqrt_div hM₀_pos.le, Real.sqrt_mul hM₀_pos.le]
        have hne : √(M₂ + 1) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
        field_simp [hne]
        rw [Real.sq_sqrt hpos.le]
      linarith [Real.sqrt_nonneg (M₀ * (M₂ + 1))]

/-- Helper: `ContDiffOn ℝ (r + k) g s` implies `ContDiffOn ℝ r (iteratedFDerivWithin ℝ k g s) s`
on any `UniqueDiffOn ℝ s` set. -/
private lemma contDiffOn_iteratedFDerivWithin_local {s : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ s) :
    ∀ (k r : ℕ) {g : ℝ × ℝ → ℝ},
      ContDiffOn ℝ ((r + k : ℕ) : WithTop ℕ∞) g s →
      ContDiffOn ℝ (r : ℕ) (iteratedFDerivWithin ℝ k g s) s := by
  intro k
  induction k with
  | zero =>
    intro r g hg
    have heq : iteratedFDerivWithin ℝ 0 g s =
        fun x => (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) ℝ).symm (g x) := by
      funext x; ext v; simp
    rw [heq]
    exact (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) ℝ).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
      (by simpa using hg)
  | succ k ih =>
    intro r g hg
    have hg1 : ContDiffOn ℝ (((r + 1) + k : ℕ) : WithTop ℕ∞) g s := by
      have : (r + 1) + k = r + (k + 1) := by omega
      rwa [this]
    have hDk : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (iteratedFDerivWithin ℝ k g s) s := ih (r + 1) hg1
    have hDk' : ContDiffOn ℝ (((r : ℕ) : WithTop ℕ∞) + 1) (iteratedFDerivWithin ℝ k g s) s := by
      simpa [Nat.cast_add] using hDk
    have hfd : ContDiffOn ℝ (r : ℕ) (fderivWithin ℝ (iteratedFDerivWithin ℝ k g s) s) s :=
      ((contDiffOn_succ_iff_fderivWithin hs).1 hDk').2.2
    have heq : iteratedFDerivWithin ℝ (k + 1) g s =
        fun x => (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ × ℝ) ℝ).symm
          (fderivWithin ℝ (iteratedFDerivWithin ℝ k g s) s x) := by
      funext x; ext m
      simp only [continuousMultilinearCurryLeftEquiv_symm_apply]
      exact iteratedFDerivWithin_succ_apply_left (𝕜 := ℝ) (s := s) (f := g) (n := k) (x := x) m
    rw [heq]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ × ℝ) ℝ).symm.toContinuousLinearMap.contDiff.comp_contDiffOn hfd

/-- Stepping `C^{k+2}` + `C^k` smallness to `C^{k+1}` smallness on `univ ×ˢ P.E` via 1D Landau–Kolmogorov
applied along the two coordinate directions `e₁ = (1, 0)` and `e₂ = (0, 1)`. -/
private lemma cmLe_step_interp {P : Profile} (hP : P.IsStrip) {k : ℕ} {g : ℝ × ℝ → ℝ} {M₀ M₂ : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₂ : 0 ≤ M₂)
    (hg_cd : ContDiffOn ℝ ((k + 2 : ℕ) : WithTop ℕ∞) g (univ ×ˢ P.E))
    (hbd₀ : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ‖iteratedFDerivWithin ℝ k g (univ ×ˢ P.E) q‖ ≤ M₀)
    (hbd₂ : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ‖iteratedFDerivWithin ℝ (k + 2) g (univ ×ˢ P.E) q‖ ≤ M₂) :
    let L : ℝ := min 1 (P.hi - P.lo)
    ∀ q ∈ (univ : Set ℝ) ×ˢ P.E,
      ‖iteratedFDerivWithin ℝ (k + 1) g (univ ×ˢ P.E) q‖ ≤
        2 * ((4 / L) * M₀ + 3 * √(M₀ * (M₂ + 1))) := by
  intro L q hq
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hL_pos : 0 < L := lt_min zero_lt_one (sub_pos.2 hlt)
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hU : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := uniqueDiffOn_univ_prod_E hP
  -- Bound `‖iteratedFDerivWithin (k + 1) g q v‖ ≤ 2 * (...) * ∏ ‖v i‖` by splitting `v 0 = (v 0).1 • e₁ + (v 0).2 • e₂`!
  obtain ⟨B, hB_eq⟩ : ∃ B : ℝ, B = (4 / L) * M₀ + 3 * √(M₀ * (M₂ + 1)) := ⟨_, rfl⟩
  have hB_nn : 0 ≤ B := by rw [hB_eq]; positivity
  have hdir_bd : ∀ (w : Fin k → ℝ × ℝ), (∀ j, ‖w j‖ ≤ 1) →
      |iteratedFDerivWithin ℝ (k + 1) g (univ ×ˢ P.E) q (Fin.cons ((1 : ℝ), (0 : ℝ)) w)| ≤ B ∧
      |iteratedFDerivWithin ℝ (k + 1) g (univ ×ˢ P.E) q (Fin.cons ((0 : ℝ), (1 : ℝ)) w)| ≤ B := by
    intro w hw
    have hw_prod : ∏ j : Fin k, ‖w j‖ ≤ 1 := by
      have hgen : ∀ s : Finset (Fin k), ∏ j ∈ s, ‖w j‖ ≤ 1 := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have h1 := mul_le_mul (hw a) ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
          simpa using h1
      exact hgen Finset.univ
    let φ : ℝ × ℝ → ℝ := fun p => iteratedFDerivWithin ℝ k g (univ ×ˢ P.E) p w
    have hD_cd : ContDiffOn ℝ (2 : ℕ) (iteratedFDerivWithin ℝ k g (univ ×ˢ P.E)) (univ ×ˢ P.E) :=
      contDiffOn_iteratedFDerivWithin_local hU k 2 (by
        have : (2 + k : ℕ) = k + 2 := by omega
        rwa [this])
    have hD_diff1 : ContDiffOn ℝ (1 : ℕ) (fderivWithin ℝ (iteratedFDerivWithin ℝ k g (univ ×ˢ P.E)) (univ ×ˢ P.E)) (univ ×ˢ P.E) := by
      have h2eq : ((1 : ℕ) : WithTop ℕ∞) + 1 = ((2 : ℕ) : WithTop ℕ∞) := by norm_cast
      have h1 := (contDiffOn_succ_iff_fderivWithin hU).1 (h2eq ▸ hD_cd)
      exact h1.2.2
    have hfderiv_eq : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, ∀ u : ℝ × ℝ,
        fderivWithin ℝ (iteratedFDerivWithin ℝ k g (univ ×ˢ P.E)) (univ ×ˢ P.E) p u w =
          iteratedFDerivWithin ℝ (k + 1) g (univ ×ˢ P.E) p (Fin.cons u w) := fun p _ u => by
      have h1 := iteratedFDerivWithin_succ_apply_left (𝕜 := ℝ) (s := univ ×ˢ P.E) (f := g) (n := k) (x := p) (Fin.cons u w)
      simpa using h1.symm
    -- Evaluation CLM `L ↦ L w` on continuous multilinear maps:
    let evW : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × ℝ) ℝ w
    have hφ_eq : φ = fun p => evW (iteratedFDerivWithin ℝ k g (univ ×ˢ P.E) p) := rfl
    -- Bound on `|φ p|` for `p ∈ univ ×ˢ P.E`:
    have hφ_bd : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, |φ p| ≤ M₀ := fun p hp => by
      calc |φ p| = ‖iteratedFDerivWithin ℝ k g (univ ×ˢ P.E) p w‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖iteratedFDerivWithin ℝ k g (univ ×ˢ P.E) p‖ * ∏ j, ‖w j‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ M₀ * 1 := mul_le_mul (hbd₀ p hp) hw_prod (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM₀
        _ = M₀ := mul_one _
    -- Bound on `‖fderivWithin (fderivWithin (iteratedFDerivWithin k g)) p‖ ≤ M₂`:
    have hD2_bd : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E,
        ‖fderivWithin ℝ (fderivWithin ℝ (iteratedFDerivWithin ℝ k g (univ ×ˢ P.E)) (univ ×ˢ P.E)) (univ ×ˢ P.E) p‖ ≤ M₂ := fun p hp => by
      have h1 : ‖fderivWithin ℝ (fderivWithin ℝ (iteratedFDerivWithin ℝ k g (univ ×ˢ P.E)) (univ ×ˢ P.E)) (univ ×ˢ P.E) p‖ ≤
          ‖iteratedFDerivWithin ℝ (k + 2) g (univ ×ˢ P.E) p‖ := by
        -- Use `norm_iteratedFDerivWithin_succ_eq_norm_fderivWithin` twice:
        rw [ContinuousLinearMap.opNorm_le_iff (norm_nonneg _)]
        intro u
        rw [ContinuousLinearMap.opNorm_le_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        intro v
        rw [ContinuousMultilinearMap.opNorm_le_iff (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))]
        intro w'
        have hstep1 : iteratedFDerivWithin ℝ (k + 2) g (univ ×ˢ P.E) p (Fin.cons u (Fin.cons v w')) =
            (fderivWithin ℝ (fderivWithin ℝ (iteratedFDerivWithin ℝ k g (univ ×ˢ P.E)) (univ ×ˢ P.E))
              (univ ×ˢ P.E) p u) v w' := by
          have hiter1 := iteratedFDerivWithin_succ_apply_left (𝕜 := ℝ) (s := univ ×ˢ P.E) (f := g) (n := k + 1) (x := p)
            (Fin.cons u (Fin.cons v w'))
          simp only [Fin.cons_zero, Fin.tail_cons] at hiter1
          rw [hiter1]
          have heq_fn : EqOn (iteratedFDerivWithin ℝ (k + 1) g (univ ×ˢ P.E))
              (fun r => (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ × ℝ) ℝ).symm
                (fderivWithin ℝ (iteratedFDerivWithin ℝ k g (univ ×ˢ P.E)) (univ ×ˢ P.E) r))
              (univ ×ˢ P.E) := fun r _ => by
            ext m
            simp only [continuousMultilinearCurryLeftEquiv_symm_apply]
            exact iteratedFDerivWithin_succ_apply_left (𝕜 := ℝ) (s := univ ×ˢ P.E) (f := g) (n := k) (x := r) m
          have hhd := ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ × ℝ) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt p
            (hD_diff1.differentiableOn (by simp) p hp).hasFDerivWithinAt).congr heq_fn (heq_fn hp)
          rw [hhd.fderivWithin (hU p hp)]
          rfl
        rw [← hstep1]
        have hle := ContinuousMultilinearMap.le_opNorm (iteratedFDerivWithin ℝ (k + 2) g (univ ×ˢ P.E) p)
          (Fin.cons u (Fin.cons v w'))
        simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at hle
        exact hle.trans_eq (by ring)
      exact h1.trans (hbd₂ p hp)
    -- Apply `landau_kolmogorov_1d` along any segment `t ↦ p₀ + t • e` in `univ ×ˢ P.E` of length `≥ L` (`‖e‖ = 1`):
    have hseg : ∀ (e : ℝ × ℝ) (a b t₀ : ℝ), ‖e‖ = 1 → a < b → L ≤ b - a → t₀ ∈ Icc a b →
        (∀ t ∈ Icc a b, q + (t - t₀) • e ∈ (univ : Set ℝ) ×ˢ P.E) →
        |iteratedFDerivWithin ℝ (k + 1) g (univ ×ˢ P.E) q (Fin.cons e w)| ≤ B := fun e a b t₀ he hab hLle ht₀ hmem => by
      let γ : ℝ → ℝ × ℝ := fun t => q + (t - t₀) • e
      let f1 : ℝ → ℝ := fun t => φ (γ t)
      let f1' : ℝ → ℝ := fun t => iteratedFDerivWithin ℝ (k + 1) g (univ ×ˢ P.E) (γ t) (Fin.cons e w)
      have hγ_d : ∀ t : ℝ, HasDerivAt γ e t := fun t => by
        have h1 : HasDerivAt (fun s : ℝ => (s - t₀) • e) ((1 : ℝ) • e) t :=
          ((hasDerivAt_id t).sub_const t₀).smul_const e
        have h2 := h1.const_add q
        simpa only [one_smul] using h2
      have hγ_c : Continuous γ := continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
      have hf1_c : ContinuousOn f1 (Icc a b) :=
        (evW.continuous.comp_continuousOn hD_cd.continuousOn).comp hγ_c.continuousOn hmem
      have hf1'_eq : ∀ t ∈ Icc a b,
          f1' t = evW ((fderivWithin ℝ (iteratedFDerivWithin ℝ k g (univ ×ˢ P.E)) (univ ×ˢ P.E) (γ t)) e) := fun t ht => by
        dsimp only [f1', evW, ContinuousMultilinearMap.apply_apply]
        exact (hfderiv_eq (γ t) (hmem t ht) e).symm
      have hf1'_c : ContinuousOn f1' (Icc a b) := by
        have hc : ContinuousOn (fun t => evW ((fderivWithin ℝ (iteratedFDerivWithin ℝ k g (univ ×ˢ P.E)) (univ ×ˢ P.E) (γ t)) e)) (Icc a b) :=
          (evW.continuous.comp_continuousOn
            ((ContinuousLinearMap.apply ℝ _ e).continuous.comp_continuousOn hD_diff1.continuousOn)).comp
            hγ_c.continuousOn hmem
        exact hc.congr hf1'_eq
      have hf1_d : ∀ t ∈ Ioo a b, HasDerivAt f1 (f1' t) t := fun t ht => by
        have htI : t ∈ Icc a b := Ioo_subset_Icc_self ht
        have hD_at := (hD_cd.differentiableOn (by simp) (γ t) (hmem t htI)).hasFDerivWithinAt
        have hcomp : HasDerivWithinAt (fun s => iteratedFDerivWithin ℝ k g (univ ×ˢ P.E) (γ s))
            (fderivWithin ℝ (iteratedFDerivWithin ℝ k g (univ ×ˢ P.E)) (univ ×ˢ P.E) (γ t) e) (Icc a b) t :=
          hD_at.comp_hasDerivWithinAt t (hγ_d t).hasDerivWithinAt hmem
        have hcomp2 := (evW.hasFDerivAt.comp_hasDerivWithinAt t hcomp).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
        rw [hf1'_eq t htI]; exact hcomp2
      have hf1'_lip : ∀ s t, s ∈ Icc a b → t ∈ Icc a b → |f1' t - f1' s| ≤ M₂ * |t - s| := fun s t hs ht => by
        -- MVT along `[min s t, max s t] ⊆ [a, b]` on `f1'`!
        let u1 := min s t; let u2 := max s t
        have hu_sub : Icc u1 u2 ⊆ Icc a b := Icc_subset_Icc (le_min hs.1 ht.1) (max_le hs.2 ht.2)
        have hlip_deriv : ∀ r ∈ Ioo u1 u2,
            ‖deriv (fun τ => f1' τ) r‖ ≤ M₂ := fun r hr => by
          have hrI : r ∈ Icc a b := hu_sub (Ioo_subset_Icc_self hr)
          have hD1_at := (hD_diff1.differentiableOn (by simp) (γ r) (hmem r hrI)).hasFDerivWithinAt
          have h1 : HasDerivWithinAt (fun τ => fderivWithin ℝ (iteratedFDerivWithin ℝ k g (univ ×ˢ P.E)) (univ ×ˢ P.E) (γ τ))
              (fderivWithin ℝ (fderivWithin ℝ (iteratedFDerivWithin ℝ k g (univ ×ˢ P.E)) (univ ×ˢ P.E)) (univ ×ˢ P.E) (γ r) e)
              (Icc a b) r := hD1_at.comp_hasDerivWithinAt r (hγ_d r).hasDerivWithinAt hmem
          let L_e := evW.comp (ContinuousLinearMap.apply ℝ _ e)
          have h2 : HasDerivWithinAt (fun τ => L_e (fderivWithin ℝ (iteratedFDerivWithin ℝ k g (univ ×ˢ P.E)) (univ ×ˢ P.E) (γ τ)))
              (L_e (fderivWithin ℝ (fderivWithin ℝ (iteratedFDerivWithin ℝ k g (univ ×ˢ P.E)) (univ ×ˢ P.E)) (univ ×ˢ P.E) (γ r) e))
              (Icc a b) r := L_e.hasFDerivAt.comp_hasDerivWithinAt r h1
          have h3 : HasDerivAt f1'
              (L_e (fderivWithin ℝ (fderivWithin ℝ (iteratedFDerivWithin ℝ k g (univ ×ˢ P.E)) (univ ×ˢ P.E)) (univ ×ˢ P.E) (γ r) e)) r :=
            (h2.congr hf1'_eq (hf1'_eq r hrI)).hasDerivAt (Icc_mem_nhds (lt_of_le_of_lt (le_min hs.1 ht.1) hr.1) (lt_of_lt_of_le hr.2 (max_le hs.2 ht.2)))
          rw [h3.deriv]
          dsimp only [L_e, evW, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
            ContinuousMultilinearMap.apply_apply]
          calc ‖((fderivWithin ℝ (fderivWithin ℝ (iteratedFDerivWithin ℝ k g (univ ×ˢ P.E)) (univ ×ˢ P.E)) (univ ×ˢ P.E) (γ r) e) e) w‖
              ≤ ‖(fderivWithin ℝ (fderivWithin ℝ (iteratedFDerivWithin ℝ k g (univ ×ˢ P.E)) (univ ×ˢ P.E)) (univ ×ˢ P.E) (γ r) e) e‖ * ∏ j, ‖w j‖ :=
                ContinuousMultilinearMap.le_opNorm _ _
            _ ≤ (‖fderivWithin ℝ (fderivWithin ℝ (iteratedFDerivWithin ℝ k g (univ ×ˢ P.E)) (univ ×ˢ P.E)) (univ ×ˢ P.E) (γ r)‖ * ‖e‖ * ‖e‖) * 1 := by
                refine mul_le_mul ?_ hw_prod (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
                calc ‖(fderivWithin ℝ (fderivWithin ℝ (iteratedFDerivWithin ℝ k g (univ ×ˢ P.E)) (univ ×ˢ P.E)) (univ ×ˢ P.E) (γ r) e) e‖
                    ≤ ‖fderivWithin ℝ (fderivWithin ℝ (iteratedFDerivWithin ℝ k g (univ ×ˢ P.E)) (univ ×ˢ P.E)) (univ ×ˢ P.E) (γ r) e‖ * ‖e‖ :=
                      ContinuousLinearMap.le_opNorm _ _
                  _ ≤ (‖fderivWithin ℝ (fderivWithin ℝ (iteratedFDerivWithin ℝ k g (univ ×ˢ P.E)) (univ ×ˢ P.E)) (univ ×ˢ P.E) (γ r)‖ * ‖e‖) * ‖e‖ :=
                      mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ ≤ M₂ := by rw [he]; simp; exact hD2_bd (γ r) (hmem r hrI)
        rcases eq_or_ne s t with rfl | hne
        · simp
        · have hu_lt : u1 < u2 := by
            rcases lt_or_gt_of_ne hne with h | h
            · simp [u1, u2, min_eq_left h.le, max_eq_right h.le, h]
            · simp [u1, u2, min_eq_right h.le, max_eq_left h.le, h]
          have hdiff_on : ∀ r ∈ Ioo u1 u2, DifferentiableAt ℝ f1' r := fun r hr => by
            have hrI : r ∈ Icc a b := hu_sub (Ioo_subset_Icc_self hr)
            have hD1_at := (hD_diff1.differentiableOn (by simp) (γ r) (hmem r hrI)).hasFDerivWithinAt
            have h1 := hD1_at.comp_hasDerivWithinAt r (hγ_d r).hasDerivWithinAt hmem
            let L_e := evW.comp (ContinuousLinearMap.apply ℝ _ e)
            have h2 := L_e.hasFDerivAt.comp_hasDerivWithinAt r h1
            exact ((h2.congr hf1'_eq (hf1'_eq r hrI)).hasDerivAt
              (Icc_mem_nhds (lt_of_le_of_lt (le_min hs.1 ht.1) hr.1) (lt_of_lt_of_le hr.2 (max_le hs.2 ht.2)))).differentiableAt
          obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope f1' hu_lt (hf1'_c.mono hu_sub)
            (fun r hr => (hdiff_on r hr).differentiableWithinAt)
          have hbd := hlip_deriv c hc
          rw [hsl, Real.norm_eq_abs, abs_div, abs_of_pos (sub_pos.2 hu_lt), div_le_iff₀ (sub_pos.2 hu_lt)] at hbd
          have hdist : |f1' t - f1' s| = |f1' u2 - f1' u1| ∧ |t - s| = u2 - u1 := by
            rcases lt_or_gt_of_ne hne with h | h
            · simp [u1, u2, min_eq_left h.le, max_eq_right h.le, abs_of_pos (sub_pos.2 h)]
            · rw [abs_sub_comm (f1' t), abs_sub_comm t]
              simp [u1, u2, min_eq_right h.le, max_eq_left h.le, abs_of_pos (sub_pos.2 h)]
          rw [hdist.1, hdist.2]; exact hbd
      have hres := landau_kolmogorov_1d hab hM₀ hM₂ hf1_c hf1'_c hf1_d hf1'_lip
        (fun t ht => hφ_bd (γ t) (hmem t ht)) t₀ ht₀
      have hval : f1' t₀ = iteratedFDerivWithin ℝ (k + 1) g (univ ×ˢ P.E) q (Fin.cons e w) := by
        simp [f1', γ]
      rw [hval] at hres
      have hdiv : 4 / (b - a) ≤ 4 / L := div_le_div_of_nonneg_left (by norm_num) hL_pos hLle
      calc |iteratedFDerivWithin ℝ (k + 1) g (univ ×ˢ P.E) q (Fin.cons e w)|
          ≤ (4 / (b - a)) * M₀ + 3 * √(M₀ * (M₂ + 1)) := hres
        _ ≤ B := by rw [hB_eq]; gcongr
    constructor
    · -- Direction `e₁ = (1, 0)` on `[0, 1]` with `t₀ = 0`
      refine hseg ((1 : ℝ), (0 : ℝ)) 0 1 0 (by simp) zero_lt_one (by dsimp [L]; linarith [min_le_left (1 : ℝ) (P.hi - P.lo)])
        ⟨le_rfl, zero_le_one⟩ fun t _ => ⟨trivial, by simpa using hq.2⟩
    · -- Direction `e₂ = (0, 1)` on the branch of `P.E` containing `q.2`
      have hqE := hq.2; rw [hE] at hqE
      rcases hqE with hneg | hpos
      · refine hseg ((0 : ℝ), (1 : ℝ)) (-P.hi) (-P.lo) q.2 (by simp) (by linarith)
          (by dsimp [L]; linarith [min_le_right (1 : ℝ) (P.hi - P.lo)]) hneg fun t ht => ?_
        refine ⟨trivial, ?_⟩; rw [hE]; left; simpa using ht
      · refine hseg ((0 : ℝ), (1 : ℝ)) P.lo P.hi q.2 (by simp) hlt
          (by dsimp [L]; linarith [min_le_right (1 : ℝ) (P.hi - P.lo)]) hpos fun t ht => ?_
        refine ⟨trivial, ?_⟩; rw [hE]; right; simpa using ht
  -- Combine `e₁` and `e₂` for an arbitrary `v : Fin (k + 1) → ℝ × ℝ`!
  obtain ⟨Mmap, hMmap_eq⟩ : ∃ Mmap : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => ℝ × ℝ) ℝ,
      Mmap = iteratedFDerivWithin ℝ (k + 1) g (univ ×ˢ P.E) q := ⟨_, rfl⟩
  rw [← hMmap_eq, ← hB_eq]
  rw [ContinuousMultilinearMap.opNorm_le_iff (mul_nonneg (by norm_num) hB_nn)]
  intro v
  have hv_split : v 0 = (v 0).1 • ((1 : ℝ), (0 : ℝ)) + (v 0).2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hv1 : |(v 0).1| ≤ ‖v 0‖ := by simpa [Real.norm_eq_abs] using norm_fst_le (v 0)
  have hv2 : |(v 0).2| ≤ ‖v 0‖ := by simpa [Real.norm_eq_abs] using norm_snd_le (v 0)
  by_cases hzero : ∃ j : Fin k, v j.succ = 0
  · obtain ⟨j, hj⟩ := hzero
    rw [ContinuousMultilinearMap.map_coord_zero Mmap j.succ hj, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hB_nn) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  · push Not at hzero
    let w : Fin k → ℝ × ℝ := fun j => (‖v j.succ‖)⁻¹ • v j.succ
    have hw_norm : ∀ j, ‖w j‖ ≤ 1 := fun j => by
      dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (norm_pos_iff.2 (hzero j))),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hzero j))]
    have hv_eq : v = Fin.cons (v 0) (fun j => ‖v j.succ‖ • w j) := by
      funext j; refine Fin.cases rfl (fun i => ?_) j
      simp only [Fin.cons_succ, w, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hzero i)), one_smul]
    have hpull : ∀ (e : ℝ × ℝ),
        Mmap (Fin.cons e (fun j => ‖v j.succ‖ • w j)) =
          (∏ j : Fin k, ‖v j.succ‖) * Mmap (Fin.cons e w) := fun e => by
      have hfn : (Fin.cons e (fun j : Fin k => ‖v j.succ‖ • w j) : Fin (k + 1) → ℝ × ℝ) =
          fun j => (Fin.cons (α := fun _ => ℝ) (1 : ℝ) (fun i : Fin k => ‖v i.succ‖) j) •
            (Fin.cons (α := fun _ => ℝ × ℝ) e w j) := by
        funext j; refine Fin.cases (by simp) (fun i => by simp) j
      rw [hfn, Mmap.map_smul_univ]
      simp [Fin.prod_univ_succ]
    have heq_upd : ∀ u : ℝ × ℝ,
        Function.update (Fin.cons ((0 : ℝ), (0 : ℝ)) (fun j : Fin k => ‖v j.succ‖ • w j) : Fin (k + 1) → ℝ × ℝ) (0 : Fin (k + 1)) u =
        Fin.cons u (fun j : Fin k => ‖v j.succ‖ • w j) := fun u => by
      funext j; refine Fin.cases (by simp) (fun i => by simp [Fin.succ_ne_zero]) j
    have hlin : Mmap v =
        (v 0).1 * ((∏ j : Fin k, ‖v j.succ‖) * Mmap (Fin.cons ((1 : ℝ), (0 : ℝ)) w)) +
        (v 0).2 * ((∏ j : Fin k, ‖v j.succ‖) * Mmap (Fin.cons ((0 : ℝ), (1 : ℝ)) w)) := by
      conv_lhs => rw [hv_eq, hv_split]
      have hupd1 := Mmap.map_update_add
        (Fin.cons ((0 : ℝ), (0 : ℝ)) (fun j : Fin k => ‖v j.succ‖ • w j) : Fin (k + 1) → ℝ × ℝ) (0 : Fin (k + 1))
        ((v 0).1 • ((1 : ℝ), (0 : ℝ))) ((v 0).2 • ((0 : ℝ), (1 : ℝ)))
      simp only [heq_upd] at hupd1
      rw [hupd1]
      have hsm : ∀ (c : ℝ) (e : ℝ × ℝ),
          Mmap (Fin.cons (c • e) (fun j : Fin k => ‖v j.succ‖ • w j)) =
            c * Mmap (Fin.cons e (fun j : Fin k => ‖v j.succ‖ • w j)) := fun c e => by
        have h1 := Mmap.map_update_smul
          (Fin.cons ((0 : ℝ), (0 : ℝ)) (fun j : Fin k => ‖v j.succ‖ • w j) : Fin (k + 1) → ℝ × ℝ) (0 : Fin (k + 1)) c e
        simp only [heq_upd] at h1
        simpa [smul_eq_mul] using h1
      rw [hsm, hsm, hpull, hpull]
    obtain ⟨hb1, hb2⟩ := hdir_bd w hw_norm
    rw [← hMmap_eq] at hb1 hb2
    set Pv : ℝ := ∏ j : Fin k, ‖v j.succ‖
    have hprod_nn : 0 ≤ Pv := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hPB_nn : 0 ≤ Pv * B := mul_nonneg hprod_nn hB_nn
    rw [hlin, Real.norm_eq_abs]
    have hcalc : |(v 0).1 * (Pv * Mmap (Fin.cons (1, 0) w)) +
            (v 0).2 * (Pv * Mmap (Fin.cons (0, 1) w))| ≤ 2 * B * (‖v 0‖ * Pv) := by
      calc |(v 0).1 * (Pv * Mmap (Fin.cons (1, 0) w)) +
              (v 0).2 * (Pv * Mmap (Fin.cons (0, 1) w))|
          ≤ |(v 0).1| * (Pv * B) + |(v 0).2| * (Pv * B) := by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_mul, abs_of_nonneg hprod_nn]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb1 hprod_nn) (abs_nonneg _)
            · rw [abs_mul, abs_mul, abs_of_nonneg hprod_nn]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb2 hprod_nn) (abs_nonneg _)
        _ ≤ ‖v 0‖ * (Pv * B) + ‖v 0‖ * (Pv * B) :=
            add_le_add (mul_le_mul_of_nonneg_right hv1 hPB_nn) (mul_le_mul_of_nonneg_right hv2 hPB_nn)
        _ = 2 * B * (‖v 0‖ * Pv) := by ring
    exact hcalc.trans_eq (by rw [Fin.prod_univ_succ])

/-- **`C⁰ + H^6 → H^3` quantitative interpolation:**
if `g` is `PerX N`, `ContinuousOn`, bounded in `HmLe 6` by `M`, and `|g| ≤ ε` on `univ ×ˢ P.E`,
then `HmLe N P 3 g (η(ε))` where `η(ε) → 0` as `ε → 0` (at fixed `N, M`). -/
private lemma hmLe3_of_unif_and_hmLe6 {P : Profile} (hP : P.IsStrip) {N : ℕ} (hN : 1 ≤ N)
    {M : ℝ} (hM : 0 ≤ M) :
    ∀ δ > 0, ∃ ε > 0, ∀ {g : ℝ × ℝ → ℝ},
      PerX (N : ℝ) g → ContinuousOn g (univ ×ˢ P.E) →
      HmLe (N : ℝ) P 6 g M →
      (∀ q ∈ (univ : Set ℝ) ×ˢ P.E, |g q| ≤ ε) →
      HmLe (N : ℝ) P 3 g δ := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  obtain ⟨C₄, hC₄, hSob4⟩ := cyl_sobolev_Ck_embedding hlo hlt 4
  let L : ℝ := min 1 (P.hi - P.lo)
  have hL_pos : 0 < L := lt_min zero_lt_one (sub_pos.2 hlt)
  let V : ℝ := ((3 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 3 * √(2 * π * (N : ℝ) * (volume P.E).toReal)
  have hV_nn : 0 ≤ V := by dsimp only [V]; positivity
  let M4 : ℝ := C₄ * M
  have hM4_nn : 0 ≤ M4 := mul_nonneg hC₄.le hM
  -- Define continuous 1-step modulus `mod1(x) := 2 * ((4 / L) * x + 3 * √(x * (M4 + 1)))` with `mod1(0) = 0`:
  let mod1 : ℝ → ℝ := fun x => 2 * ((4 / L) * x + 3 * √(x * (M4 + 1)))
  have hmod_cont : Continuous mod1 := by
    dsimp only [mod1]; fun_prop
  have hmod0 : mod1 0 = 0 := by simp [mod1]
  let η : ℝ → ℝ := fun x => V * max (max x (mod1 x)) (max (mod1 (mod1 x)) (mod1 (mod1 (mod1 x))))
  have hη_cont : Continuous η := by
    dsimp only [η]
    exact continuous_const.mul
      ((continuous_id.max hmod_cont).max ((hmod_cont.comp hmod_cont).max (hmod_cont.comp (hmod_cont.comp hmod_cont))))
  have hη0 : η 0 = 0 := by simp [η, hmod0]
  intro δ hδ
  have htend : Tendsto η (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto η (𝓝 0) (𝓝 (η 0)) := hη_cont.continuousAt; rwa [hη0] at h1
  obtain ⟨ε, hε, hε_le⟩ := Metric.tendsto_nhds_nhds.1 htend δ hδ
  refine ⟨ε / 2, by positivity, fun {g} hg_per hg_c hg_hm6 hg_unif => ?_⟩
  have hε2_nn : 0 ≤ ε / 2 := by positivity
  obtain ⟨hg_cd4, hg_bd4⟩ := hSob4 N g M hN hM hg_per hg_c hg_hm6
  have hbd0 : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ‖iteratedFDerivWithin ℝ 0 g (univ ×ˢ P.E) q‖ ≤ ε / 2 := fun q hq => by
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs]; exact hg_unif q hq
  have hbd1 : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ‖iteratedFDerivWithin ℝ 1 g (univ ×ˢ P.E) q‖ ≤ mod1 (ε / 2) :=
    cmLe_step_interp hP (k := 0) hε2_nn hM4_nn (hg_cd4.of_le (by norm_cast)) hbd0
      (fun q hq => hg_bd4 2 (by omega) q hq)
  have hmod1_nn : 0 ≤ mod1 (ε / 2) := by dsimp only [mod1]; positivity
  have hbd2 : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ‖iteratedFDerivWithin ℝ 2 g (univ ×ˢ P.E) q‖ ≤ mod1 (mod1 (ε / 2)) :=
    cmLe_step_interp hP (k := 1) hmod1_nn hM4_nn (hg_cd4.of_le (by norm_cast)) hbd1
      (fun q hq => hg_bd4 3 (by omega) q hq)
  have hmod2_nn : 0 ≤ mod1 (mod1 (ε / 2)) := by dsimp only [mod1]; positivity
  have hbd3 : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ‖iteratedFDerivWithin ℝ 3 g (univ ×ˢ P.E) q‖ ≤ mod1 (mod1 (mod1 (ε / 2))) :=
    cmLe_step_interp hP (k := 2) hmod2_nn hM4_nn (hg_cd4.of_le (by norm_cast)) hbd2
      (fun q hq => hg_bd4 4 (by omega) q hq)
  let Bcm : ℝ := max (max (ε / 2) (mod1 (ε / 2))) (max (mod1 (mod1 (ε / 2))) (mod1 (mod1 (mod1 (ε / 2)))))
  have hBcm_nn : 0 ≤ Bcm := le_trans hε2_nn ((le_max_left _ _).trans (le_max_left _ _))
  have hg_cm3 : CmLe P 3 g Bcm := by
    refine ⟨hg_cd4.of_le (by norm_cast), fun r hr q hq => ?_⟩
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact (hbd0 q hq).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hbd1 q hq).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (hbd2 q hq).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hbd3 q hq).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hhm3 := hmLe_of_cmLe_local hP hN hBcm_nn hg_per hg_cm3
  have hη_le : η (ε / 2) ≤ δ := by
    have h1 := hε_le (show dist (ε / 2) 0 < ε by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hV_nn hBcm_nn)] at h1
    exact h1.le
  refine hmLeRaw_mono_bound (by positivity) ?_ hhm3
  calc ((3 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 3 * Bcm * √(2 * π * (N : ℝ) * (volume P.E).toReal)
      = η (ε / 2) := by dsimp only [η, V, Bcm]; ring
    _ ≤ δ := hη_le

/-! ### Part 3: `K`-Uniform `HmLe (i - 1)` Bound on `flatL` and the Full Late RHS -/

/-- For any smooth `a : ℝ → ℝ`, the cosine/sine Fourier modes of `(x, y) ↦ a y * fullGalSynth U (x, y)`
equal `H1D.mulSmoothCLM a` applied to the modes of `U`. -/
private lemma mulSmooth_fullGal_modes {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (U : FullGalH P.lo P.hi K r) :
    let f_a : ℝ × ℝ → ℝ := fun q => a q.2 * fullGalSynth N K r U q
    (∀ y ∈ P.E, fMode0Raw N f_a y = H1D.derivRep P.lo P.hi r (H1D.mulSmoothCLM hP.lo_pos hP.lo_lt_hi r a ha U.1) 0 y) ∧
    (∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, ∀ y ∈ P.E,
      fModeCosRaw N n.1 f_a y = H1D.derivRep P.lo P.hi r (H1D.mulSmoothCLM hP.lo_pos hP.lo_lt_hi r a ha (U.2 n).1) 0 y ∧
      fModeSinRaw N n.1 f_a y = H1D.derivRep P.lo P.hi r (H1D.mulSmoothCLM hP.lo_pos hP.lo_lt_hi r a ha (U.2 n).2) 0 y) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hmul_rep : ∀ (u : H1D P.lo P.hi r) {y : ℝ}, y ∈ P.E →
      H1D.derivRep P.lo P.hi r (H1D.mulSmoothCLM hlo hlt r a ha u) 0 y =
        a y * H1D.derivRep P.lo P.hi r u 0 y := fun u {y} hy => by
    have h1 := (H1D.mulSmoothCLM_derivRep hlo hlt r a ha u 0 (Nat.zero_le r)).2 hr y hy
    simpa only [Nat.zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, Nat.sub_self,
      iteratedDeriv_zero, one_mul] using h1
  -- Recover the Fourier modes of `fullGalSynth N K r U` itself via `fullGalProj_fullGalSynth` + `fullGalProj_props`:
  obtain ⟨C_syn, hCsyn, hSyn⟩ := exists_fullGalSynth_hmLe_bound hP (N := N) (K := K) (r := r) hN hr
  obtain ⟨_, _, hExt⟩ := fullGalProj_props hP r hr
  obtain ⟨h0U, hcsU, _, _⟩ := hExt (K := K) hN (by positivity) (fullGalSynth_continuousOn hP hr U) (hSyn U)
  have hproj_id : fullGalProj P.lo P.hi N K r (fullGalSynth N K r U) = U :=
    fullGalProj_fullGalSynth hP hN hr U
  rw [hproj_id] at h0U hcsU
  refine ⟨fun y hy => ?_, fun n y hy => ⟨?_, ?_⟩⟩
  · rw [hmul_rep U.1 hy, h0U y hy]
    unfold fMode0Raw
    dsimp only
    rw [intervalIntegral.integral_const_mul]; ring
  · rw [hmul_rep (U.2 n).1 hy, (hcsU n y hy).1]
    unfold fModeCosRaw
    have heq : (fun x => a y * fullGalSynth N K r U (x, y) * cos ((n.1 : ℝ) * x / N)) =
        fun x => a y * (fullGalSynth N K r U (x, y) * cos ((n.1 : ℝ) * x / N)) := by funext x; ring
    rw [heq, intervalIntegral.integral_const_mul]; ring
  · rw [hmul_rep (U.2 n).2 hy, (hcsU n y hy).2]
    unfold fModeSinRaw
    have heq : (fun x => a y * fullGalSynth N K r U (x, y) * sin ((n.1 : ℝ) * x / N)) =
        fun x => a y * (fullGalSynth N K r U (x, y) * sin ((n.1 : ℝ) * x / N)) := by funext x; ring
    rw [heq, intervalIntegral.integral_const_mul]; ring

/-- Helper: smooth function of `y` alone is `CmLe S.P r` on `univ ×ˢ S.P.E`. -/
private lemma cmLe_of_contDiff_y {P : Profile} (hP : P.IsStrip) (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (r : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ CmLe P r (fun q : ℝ × ℝ => a q.2) M := by
  have hlo := hP.lo_pos
  have hcd : ContDiff ℝ (r : ℕ) (fun q : ℝ × ℝ => a q.2) := (ha.comp contDiff_snd).of_le (by simp)
  have hbd_k : ∀ k : Fin (r + 1), ∃ Mk : ℝ, 0 ≤ Mk ∧
      ∀ q ∈ (univ : Set ℝ) ×ˢ P.E,
        ‖iteratedFDerivWithin ℝ k.1 (fun q : ℝ × ℝ => a q.2) (univ ×ˢ P.E) q‖ ≤ Mk := by
    intro k
    obtain ⟨Mk0, hMk0⟩ := (isCompact_symE (hi := P.hi) hlo).exists_bound_of_continuousOn
      ((hcd.continuous_iteratedFDeriv (by exact_mod_cast (Nat.lt_succ_iff.1 k.2))).norm.comp
        (continuous_const (y := (0 : ℝ)) |>.prodMk continuous_id)).continuousOn
    refine ⟨max Mk0 0, le_max_right _ _, fun q hq => ?_⟩
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_univ_prod_E hP)
      (hcd.contDiffAt.of_le (by exact_mod_cast (Nat.lt_succ_iff.1 k.2))) hq]
    have hsh : iteratedFDeriv ℝ k.1 (fun q : ℝ × ℝ => a q.2) q =
        iteratedFDeriv ℝ k.1 (fun q : ℝ × ℝ => a q.2) (0, q.2) := by
      have hc := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (n := k.1)
        (f := fun q : ℝ × ℝ => a q.2) (a := (q.1, (0 : ℝ))) (x := (0, q.2))
      simpa using hc.symm
    rw [hsh]
    have h1 := hMk0 q.2 hq.2; dsimp only [Function.comp] at h1
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  choose Mk hMk_nn hMk using hbd_k
  refine ⟨∑ k : Fin (r + 1), Mk k, Finset.sum_nonneg fun k _ => hMk_nn k, hcd.contDiffOn, fun k hk q hq => ?_⟩
  exact (hMk ⟨k, Nat.lt_succ_of_le hk⟩ q hq).trans
    (Finset.single_le_sum (fun j _ => hMk_nn j) (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (r + 1))))

/-- Low-mode (`1 ≤ n ≤ min K (3 * N / 2)`) piece of `hmLe_flatL_fullGalSynth_unif`. -/
private lemma hmLe_flatL_low_unif {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (i : ℕ) (hi : 2 ≤ i) :
    ∃ C_low : ℝ, 0 < C_low ∧
      ∀ {N K : ℕ} {lamf A : ℝ} (U : FullGalH S.P.lo S.P.hi K i)
        (hN : 1 ≤ N) (hlamf : 0 < lamf), lamf ≤ 2 * S.lamC → 0 ≤ A →
        HmLe (N : ℝ) S.P i (fullGalSynth N K i U) A →
        let W := fullGalFlatOp hS N K i hN hlamf 0 U
        let M := min K (3 * N / 2)
        let hincl : i - 1 ≤ i := Nat.sub_le i 1
        let aLow : ℕ → H1D S.P.lo S.P.hi (i - 1) := fun n =>
          if h : n ∈ Finset.Icc 1 K then H1D.inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi hincl (W.2 ⟨n, h⟩).1 else 0
        let bLow : ℕ → H1D S.P.lo S.P.hi (i - 1) := fun n =>
          if h : n ∈ Finset.Icc 1 K then H1D.inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi hincl (W.2 ⟨n, h⟩).2 else 0
        HmLe (N : ℝ) S.P (i - 1) (trigSumH1D N M (i - 1) 0 aLow bLow) (C_low * A) := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hp_cd := profileP_contDiff hP
  have hp_z := profileP_zero_outside hP
  have hU_cd := stripUB_contDiff hS 0
  have hσ : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨M_U, hMU_nn, hU_cm⟩ := cmLe_of_contDiff_y hP (S.UB 0) hU_cd i
  obtain ⟨M_p, hMp_nn, hp_cm⟩ := cmLe_of_contDiff_y hP S.P.p hp_cd i
  obtain ⟨C_syn, hCsyn_pos, hSynLow⟩ := hmLe_trigSum_H1D hP (i - 1) (by omega)
  obtain ⟨C_ext, hCext_pos, hExt_i⟩ := extractModes_of_hmLe hP i (by omega)
  obtain ⟨C_rev, hCrev_nn, hRev⟩ := H1D.norm_le_sum_derivL2 hlo hlt (i - 1)
  obtain ⟨cU, hcU_eq⟩ : ∃ x : ℝ, x = ((i + 1 : ℕ) : ℝ) * (2 : ℝ) ^ i * M_U := ⟨_, rfl⟩
  obtain ⟨cp, hcp_eq⟩ : ∃ x : ℝ, x = ((i + 1 : ℕ) : ℝ) * (2 : ℝ) ^ i * M_p := ⟨_, rfl⟩
  have hcU_nn : 0 ≤ cU := by rw [hcU_eq]; positivity
  have hcp_nn : 0 ≤ cp := by rw [hcp_eq]; positivity
  obtain ⟨κ_low_max, hκ_low_eq⟩ : ∃ x : ℝ, x = (3 / 2 : ℝ) * (2 * S.lamC) := ⟨_, rfl⟩
  have hκ_low_nn : 0 ≤ κ_low_max := by rw [hκ_low_eq]; positivity
  let S_op1 : ℝ := ∑ b : Fin (i - 1 + 1), ‖H1D.derivL2CLM hlo hlt i b.1‖
  let S_op2 : ℝ := ∑ b : Fin (i - 1 + 1), ‖H1D.derivL2CLM hlo hlt i (if b.1 = 0 then 0 else b.1 - 1)‖
  obtain ⟨K_low1, hKlow1_eq⟩ : ∃ x : ℝ, x = C_rev * κ_low_max * S_op1 := ⟨_, rfl⟩
  obtain ⟨K_low2, hKlow2_eq⟩ : ∃ x : ℝ, x = C_rev * max 1 κ_low_max * S_op2 := ⟨_, rfl⟩
  have hKlow1_nn : 0 ≤ K_low1 := by rw [hKlow1_eq]; dsimp only [S_op1]; positivity
  have hKlow2_nn : 0 ≤ K_low2 := by rw [hKlow2_eq]; dsimp only [S_op2]; positivity
  obtain ⟨C_low, hClow_eq⟩ : ∃ x : ℝ, x = C_syn * √2 * (K_low1 * √C_ext * cU + K_low2 * √C_ext * cp) + 1 := ⟨_, rfl⟩
  refine ⟨C_low, by rw [hClow_eq]; positivity, ?_⟩
  intro N K lamf A U hN hlamf hlamf_le hA hU_hm W M hincl aLow bLow
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hi1 : 1 ≤ i := by omega
  have hM_le : M ≤ 3 * N / 2 := min_le_right _ _
  have hM_leK : M ≤ K := min_le_left _ _
  have hU_c : ContinuousOn (fullGalSynth N K i U) (univ ×ˢ S.P.E) := fullGalSynth_continuousOn hP hi1 U
  have hU_int : IntegrableOn (fullGalSynth N K i U) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume :=
    ((hU_c.mono (Set.prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE (hi := S.P.hi) hlo))).mono_set
      (Set.prod_mono Ioc_subset_Icc_self subset_rfl)
  let f_U : ℝ × ℝ → ℝ := fun q => S.UB 0 q.2 * fullGalSynth N K i U q
  let f_p : ℝ × ℝ → ℝ := fun q => S.P.p q.2 * fullGalSynth N K i U q
  have hfU_c : ContinuousOn f_U (univ ×ˢ S.P.E) := (hU_cm.1.continuousOn).mul hU_c
  have hfp_c : ContinuousOn f_p (univ ×ˢ S.P.E) := (hp_cm.1.continuousOn).mul hU_c
  have hfU_hm : HmLe (N : ℝ) S.P i f_U (cU * A) := by
    have h1 := hmLeRaw_mul_cm hN1 hlo hlt hMU_nn hA (fun _ => rfl) hU_cm.1 hU_cm.2 hU_int hU_hm
    exact hmLeRaw_mono_bound (by positivity) (le_of_eq (by rw [hcU_eq])) h1
  have hfp_hm : HmLe (N : ℝ) S.P i f_p (cp * A) := by
    have h1 := hmLeRaw_mul_cm hN1 hlo hlt hMp_nn hA (fun _ => rfl) hp_cm.1 hp_cm.2 hU_int hU_hm
    exact hmLeRaw_mono_bound (by positivity) (le_of_eq (by rw [hcp_eq])) h1
  have hmodes_U := mulSmooth_fullGal_modes hP hN hi1 (S.UB 0) hU_cd U
  have hmodes_p := mulSmooth_fullGal_modes hP hN hi1 S.P.p hp_cd U
  obtain ⟨_, hcs_extU, hpars_extU⟩ := hExt_i (M := M) hN (mul_nonneg hcU_nn hA) hfU_c hfU_hm
  obtain ⟨_, hcs_extp, hpars_extp⟩ := hExt_i (M := M) hN (mul_nonneg hcp_nn hA) hfp_c hfp_hm
  have hU_eq_ext : ∀ (n : ℕ) (hnM : n ∈ Finset.Icc 1 M),
      have hnK : n ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hnM).1, (Finset.mem_Icc.1 hnM).2.trans hM_leK⟩
      H1D.mulSmoothCLM hlo hlt i (S.UB 0) hU_cd (U.2 ⟨n, hnK⟩).1 = extractH1D S.P.lo S.P.hi i (fModeCosRaw N n f_U) ∧
      H1D.mulSmoothCLM hlo hlt i (S.UB 0) hU_cd (U.2 ⟨n, hnK⟩).2 = extractH1D S.P.lo S.P.hi i (fModeSinRaw N n f_U) := fun n hnM => by
    have hnK : n ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hnM).1, (Finset.mem_Icc.1 hnM).2.trans hM_leK⟩
    exact ⟨H1D.eq_of_derivRep_zero_eq hlo hlt i fun y hy => by rw [(hcs_extU n hnM y hy).1, (hmodes_U.2 ⟨n, hnK⟩ y hy).1],
           H1D.eq_of_derivRep_zero_eq hlo hlt i fun y hy => by rw [(hcs_extU n hnM y hy).2, (hmodes_U.2 ⟨n, hnK⟩ y hy).2]⟩
  have hp_eq_ext : ∀ (n : ℕ) (hnM : n ∈ Finset.Icc 1 M),
      have hnK : n ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hnM).1, (Finset.mem_Icc.1 hnM).2.trans hM_leK⟩
      H1D.mulSmoothCLM hlo hlt i S.P.p hp_cd (U.2 ⟨n, hnK⟩).1 = extractH1D S.P.lo S.P.hi i (fModeCosRaw N n f_p) ∧
      H1D.mulSmoothCLM hlo hlt i S.P.p hp_cd (U.2 ⟨n, hnK⟩).2 = extractH1D S.P.lo S.P.hi i (fModeSinRaw N n f_p) := fun n hnM => by
    have hnK : n ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hnM).1, (Finset.mem_Icc.1 hnM).2.trans hM_leK⟩
    exact ⟨H1D.eq_of_derivRep_zero_eq hlo hlt i fun y hy => by rw [(hcs_extp n hnM y hy).1, (hmodes_p.2 ⟨n, hnK⟩ y hy).1],
           H1D.eq_of_derivRep_zero_eq hlo hlt i fun y hy => by rw [(hcs_extp n hnM y hy).2, (hmodes_p.2 ⟨n, hnK⟩ y hy).2]⟩
  have hlow_norm : ∀ (n : ℕ) (hnM : n ∈ Finset.Icc 1 M),
      ‖aLow n‖ ≤ K_low1 * ‖extractH1D S.P.lo S.P.hi i (fModeSinRaw N n f_U)‖ +
        K_low2 * ‖extractH1D S.P.lo S.P.hi i (fModeSinRaw N n f_p)‖ ∧
      ‖bLow n‖ ≤ K_low1 * ‖extractH1D S.P.lo S.P.hi i (fModeCosRaw N n f_U)‖ +
        K_low2 * ‖extractH1D S.P.lo S.P.hi i (fModeCosRaw N n f_p)‖ := fun n hnM => by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hnM).1
    have hnK : n ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨hn1, (Finset.mem_Icc.1 hnM).2.trans hM_leK⟩
    have hn_rat : (n : ℝ) / (N : ℝ) ≤ 3 / 2 := by
      have h1 : n ≤ 3 * N / 2 := (Finset.mem_Icc.1 hnM).2.trans hM_le
      have h2 : 2 * n ≤ 3 * N := by omega
      have h3 : (2 : ℝ) * (n : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast h2
      rw [div_le_iff₀ hNpos]; linarith
    have hκ_le : lamf * ((n : ℝ) / (N : ℝ)) ≤ κ_low_max := by
      rw [hκ_low_eq]
      calc lamf * ((n : ℝ) / (N : ℝ)) ≤ (2 * S.lamC) * (3 / 2) :=
            mul_le_mul hlamf_le hn_rat (by positivity) (by positivity)
        _ = (3 / 2) * (2 * S.lamC) := by ring
    have hκ : 0 < lamf * (n : ℝ) / (N : ℝ) := by positivity
    have hsingle_H1D : ∀ v : H1D S.P.lo S.P.hi i,
        ‖H1D.inclCLM hlo hlt hincl ((lamf * (n : ℝ) / (N : ℝ)) • graphOpSingle hS i hκ 0 v)‖ ≤
          K_low1 * ‖H1D.mulSmoothCLM hlo hlt i (S.UB 0) hU_cd v‖ +
          K_low2 * ‖H1D.mulSmoothCLM hlo hlt i S.P.p hp_cd v‖ := fun v => by
      refine (hRev _).trans ?_
      have hsum : ∑ b : Fin (i - 1 + 1),
            ‖H1D.derivL2CLM hlo hlt (i - 1) b.1 (H1D.inclCLM hlo hlt hincl ((lamf * (n : ℝ) / (N : ℝ)) • graphOpSingle hS i hκ 0 v))‖ ≤
          κ_low_max * S_op1 * ‖H1D.mulSmoothCLM hlo hlt i (S.UB 0) hU_cd v‖ +
          max 1 κ_low_max * S_op2 * ‖H1D.mulSmoothCLM hlo hlt i S.P.p hp_cd v‖ := by
        calc ∑ b : Fin (i - 1 + 1),
              ‖H1D.derivL2CLM hlo hlt (i - 1) b.1 (H1D.inclCLM hlo hlt hincl ((lamf * (n : ℝ) / (N : ℝ)) • graphOpSingle hS i hκ 0 v))‖
            ≤ ∑ b : Fin (i - 1 + 1),
                (κ_low_max * ‖H1D.derivL2CLM hlo hlt i b.1‖ * ‖H1D.mulSmoothCLM hlo hlt i (S.UB 0) hU_cd v‖ +
                 max 1 κ_low_max * ‖H1D.derivL2CLM hlo hlt i (if b.1 = 0 then 0 else b.1 - 1)‖ * ‖H1D.mulSmoothCLM hlo hlt i S.P.p hp_cd v‖) := by
              refine Finset.sum_le_sum fun b _ => ?_
              rw [H1D.derivL2CLM_inclCLM hlo hlt hincl b.1 (Nat.lt_succ_iff.1 b.2)]
              have hsplit : (lamf * (n : ℝ) / (N : ℝ)) • graphOpSingle hS i hκ 0 v =
                  (lamf * (n : ℝ) / (N : ℝ)) • H1D.mulSmoothCLM hlo hlt i (S.UB 0) hU_cd v -
                    (lamf * (n : ℝ) / (N : ℝ)) • gkerConvH1D hlo hlt i hκ S.P.p hp_cd v := by
                change (lamf * (n : ℝ) / (N : ℝ)) • (H1D.mulSmoothCLM hlo hlt i (S.UB 0) hU_cd v - gkerConvH1D hlo hlt i hκ S.P.p hp_cd v) = _
                exact smul_sub _ _ _
              rw [hsplit, map_sub]
              refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
              · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
                have hκ_eq : lamf * (n : ℝ) / (N : ℝ) = lamf * ((n : ℝ) / (N : ℝ)) := by ring
                rw [hκ_eq]
                calc lamf * ((n : ℝ) / (N : ℝ)) * ‖H1D.derivL2CLM hlo hlt i b.1 (H1D.mulSmoothCLM hlo hlt i (S.UB 0) hU_cd v)‖
                    ≤ κ_low_max * (‖H1D.derivL2CLM hlo hlt i b.1‖ * ‖H1D.mulSmoothCLM hlo hlt i (S.UB 0) hU_cd v‖) :=
                      mul_le_mul hκ_le (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) hκ_low_nn
                  _ = κ_low_max * ‖H1D.derivL2CLM hlo hlt i b.1‖ * ‖H1D.mulSmoothCLM hlo hlt i (S.UB 0) hU_cd v‖ := by ring
              · by_cases hb0 : b.1 = 0
                · simp only [hb0, ↓reduceIte]
                  rw [map_smul]
                  calc ‖(lamf * (n : ℝ) / (N : ℝ)) • H1D.derivL2CLM hlo hlt i 0 (gkerConvH1D hlo hlt i hκ S.P.p hp_cd v)‖
                      ≤ ‖H1D.derivL2CLM hlo hlt i 0 (H1D.mulSmoothCLM hlo hlt i S.P.p hp_cd v)‖ :=
                        gkerConvH1D_L2_zero_le hlo hlt i hκ S.P.p hp_cd hp_z v
                    _ ≤ ‖H1D.derivL2CLM hlo hlt i 0‖ * ‖H1D.mulSmoothCLM hlo hlt i S.P.p hp_cd v‖ :=
                        ContinuousLinearMap.le_opNorm _ _
                    _ ≤ max 1 κ_low_max * ‖H1D.derivL2CLM hlo hlt i 0‖ * ‖H1D.mulSmoothCLM hlo hlt i S.P.p hp_cd v‖ := by
                        rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
                · simp only [hb0, ↓reduceIte]
                  have htri := gkerConvH1D_triangular hlo hlt i hκ S.P.p hp_cd hp_z b.1 (by omega) (by omega) v
                  refine htri.trans ?_
                  have hκ_le' : lamf * (n : ℝ) / (N : ℝ) ≤ max 1 κ_low_max := by
                    rw [mul_div_assoc]; exact hκ_le.trans (le_max_right _ _)
                  calc lamf * (n : ℝ) / (N : ℝ) * ‖H1D.derivL2CLM hlo hlt i (b.1 - 1) (H1D.mulSmoothCLM hlo hlt i S.P.p hp_cd v)‖
                      ≤ max 1 κ_low_max * (‖H1D.derivL2CLM hlo hlt i (b.1 - 1)‖ * ‖H1D.mulSmoothCLM hlo hlt i S.P.p hp_cd v‖) :=
                        mul_le_mul hκ_le' (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (by positivity)
                    _ = max 1 κ_low_max * ‖H1D.derivL2CLM hlo hlt i (b.1 - 1)‖ * ‖H1D.mulSmoothCLM hlo hlt i S.P.p hp_cd v‖ := by ring
          _ = κ_low_max * S_op1 * ‖H1D.mulSmoothCLM hlo hlt i (S.UB 0) hU_cd v‖ +
              max 1 κ_low_max * S_op2 * ‖H1D.mulSmoothCLM hlo hlt i S.P.p hp_cd v‖ := by
              rw [Finset.sum_add_distrib]; dsimp only [S_op1, S_op2]
              rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      calc C_rev * ∑ b : Fin (i - 1 + 1), _
          ≤ C_rev * (κ_low_max * S_op1 * ‖H1D.mulSmoothCLM hlo hlt i (S.UB 0) hU_cd v‖ +
              max 1 κ_low_max * S_op2 * ‖H1D.mulSmoothCLM hlo hlt i S.P.p hp_cd v‖) :=
            mul_le_mul_of_nonneg_left hsum hCrev_nn
        _ = K_low1 * ‖H1D.mulSmoothCLM hlo hlt i (S.UB 0) hU_cd v‖ +
            K_low2 * ‖H1D.mulSmoothCLM hlo hlt i S.P.p hp_cd v‖ := by rw [hKlow1_eq, hKlow2_eq]; ring
    have hW_pair : W.2 ⟨n, hnK⟩ =
        (-((lamf * (n : ℝ) / (N : ℝ)) • graphOpSingle hS i hκ 0 (U.2 ⟨n, hnK⟩).2),
          (lamf * (n : ℝ) / (N : ℝ)) • graphOpSingle hS i hκ 0 (U.2 ⟨n, hnK⟩).1) := by
      dsimp only [W, fullGalFlatOp]; exact graphOpPair_apply hS i hκ 0 (U.2 ⟨n, hnK⟩)
    constructor
    · simp only [aLow, dite_eq_left hnK, hW_pair, map_neg, norm_neg]
      rw [← (hU_eq_ext n hnM).2, ← (hp_eq_ext n hnM).2]; exact hsingle_H1D (U.2 ⟨n, hnK⟩).2
    · simp only [bLow, dite_eq_left hnK, hW_pair]
      rw [← (hU_eq_ext n hnM).1, ← (hp_eq_ext n hnM).1]; exact hsingle_H1D (U.2 ⟨n, hnK⟩).1
  have h1 := hSynLow hN hM_le (0 : H1D S.P.lo S.P.hi (i - 1)) aLow bLow
  refine hmLeRaw_mono_bound (by positivity) ?_ h1
  rw [norm_zero, zero_pow (by norm_num), mul_zero, zero_add]
  set SU : ℝ := (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M,
    (‖extractH1D S.P.lo S.P.hi i (fModeCosRaw N n f_U)‖ ^ 2 + ‖extractH1D S.P.lo S.P.hi i (fModeSinRaw N n f_U)‖ ^ 2)
  set Sp : ℝ := (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M,
    (‖extractH1D S.P.lo S.P.hi i (fModeCosRaw N n f_p)‖ ^ 2 + ‖extractH1D S.P.lo S.P.hi i (fModeSinRaw N n f_p)‖ ^ 2)
  have hSU_le : SU ≤ C_ext * (cU * A) ^ 2 := by
    linarith [hpars_extU, show (0 : ℝ) ≤ 2 * π * (N : ℝ) * ‖extractH1D S.P.lo S.P.hi i (fMode0Raw N f_U)‖ ^ 2 by positivity]
  have hSp_le : Sp ≤ C_ext * (cp * A) ^ 2 := by
    linarith [hpars_extp, show (0 : ℝ) ≤ 2 * π * (N : ℝ) * ‖extractH1D S.P.lo S.P.hi i (fMode0Raw N f_p)‖ ^ 2 by positivity]
  have hsum_le : (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (‖aLow n‖ ^ 2 + ‖bLow n‖ ^ 2) ≤
      2 * K_low1 ^ 2 * SU + 2 * K_low2 ^ 2 * Sp := by
    have hterm : ∀ n ∈ Finset.Icc 1 M,
        ‖aLow n‖ ^ 2 + ‖bLow n‖ ^ 2 ≤
          2 * K_low1 ^ 2 * (‖extractH1D S.P.lo S.P.hi i (fModeCosRaw N n f_U)‖ ^ 2 +
            ‖extractH1D S.P.lo S.P.hi i (fModeSinRaw N n f_U)‖ ^ 2) +
          2 * K_low2 ^ 2 * (‖extractH1D S.P.lo S.P.hi i (fModeCosRaw N n f_p)‖ ^ 2 +
            ‖extractH1D S.P.lo S.P.hi i (fModeSinRaw N n f_p)‖ ^ 2) := fun n hn => by
      obtain ⟨ha, hb⟩ := hlow_norm n hn
      have hsq2 : ∀ x y z : ℝ, 0 ≤ x → x ≤ y + z → x ^ 2 ≤ 2 * y ^ 2 + 2 * z ^ 2 := fun x y z hx hle => by
        have h1 : x ^ 2 ≤ (y + z) ^ 2 := pow_le_pow_left₀ hx hle 2
        nlinarith [sq_nonneg (y - z)]
      have ha2 := hsq2 _ _ _ (norm_nonneg _) ha
      have hb2 := hsq2 _ _ _ (norm_nonneg _) hb
      set u1 := ‖extractH1D S.P.lo S.P.hi i (fModeCosRaw N n f_U)‖
      set u2 := ‖extractH1D S.P.lo S.P.hi i (fModeSinRaw N n f_U)‖
      set p1 := ‖extractH1D S.P.lo S.P.hi i (fModeCosRaw N n f_p)‖
      set p2 := ‖extractH1D S.P.lo S.P.hi i (fModeSinRaw N n f_p)‖
      rw [mul_pow, mul_pow] at ha2 hb2
      linarith
    calc (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (‖aLow n‖ ^ 2 + ‖bLow n‖ ^ 2)
        ≤ (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M,
            (2 * K_low1 ^ 2 * (‖extractH1D S.P.lo S.P.hi i (fModeCosRaw N n f_U)‖ ^ 2 +
              ‖extractH1D S.P.lo S.P.hi i (fModeSinRaw N n f_U)‖ ^ 2) +
             2 * K_low2 ^ 2 * (‖extractH1D S.P.lo S.P.hi i (fModeCosRaw N n f_p)‖ ^ 2 +
              ‖extractH1D S.P.lo S.P.hi i (fModeSinRaw N n f_p)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = 2 * K_low1 ^ 2 * SU + 2 * K_low2 ^ 2 * Sp := by
          dsimp only [SU, Sp]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have hsq_bound : (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (‖aLow n‖ ^ 2 + ‖bLow n‖ ^ 2) ≤
      (√2 * (K_low1 * √C_ext * cU + K_low2 * √C_ext * cp) * A) ^ 2 := by
    have hstep : 2 * K_low1 ^ 2 * SU + 2 * K_low2 ^ 2 * Sp ≤
        2 * K_low1 ^ 2 * (C_ext * (cU * A) ^ 2) + 2 * K_low2 ^ 2 * (C_ext * (cp * A) ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hSU_le (mul_nonneg (by norm_num) (sq_nonneg _)))
        (mul_le_mul_of_nonneg_left hSp_le (mul_nonneg (by norm_num) (sq_nonneg _)))
    have h2 : √C_ext ^ 2 = C_ext := Real.sq_sqrt hCext_pos.le
    have hsq_eq : (√2 * (K_low1 * √C_ext * cU + K_low2 * √C_ext * cp) * A) ^ 2 =
        2 * K_low1 ^ 2 * (C_ext * (cU * A) ^ 2) + 2 * K_low2 ^ 2 * (C_ext * (cp * A) ^ 2) +
        4 * (K_low1 * K_low2) * (cU * cp) * (C_ext * A ^ 2) := by
      have ha : (K_low1 * √C_ext * cU) ^ 2 = K_low1 ^ 2 * C_ext * cU ^ 2 := by rw [mul_pow, mul_pow, h2]
      have hb : (K_low2 * √C_ext * cp) ^ 2 = K_low2 ^ 2 * C_ext * cp ^ 2 := by rw [mul_pow, mul_pow, h2]
      have hab : 2 * (K_low1 * √C_ext * cU) * (K_low2 * √C_ext * cp) = 2 * K_low1 * K_low2 * C_ext * cU * cp := by
        calc _ = 2 * K_low1 * K_low2 * (√C_ext ^ 2) * cU * cp := by ring
          _ = _ := by rw [h2]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), add_sq, ha, hb, hab]; ring
    have hcross : 0 ≤ 4 * (K_low1 * K_low2) * (cU * cp) * (C_ext * A ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hKlow1_nn hKlow2_nn))
        (mul_nonneg hcU_nn hcp_nn)) (mul_nonneg hCext_pos.le (sq_nonneg _))
    linarith [hsum_le, hstep, hsq_eq, hcross]
  have hnn_in : 0 ≤ √2 * (K_low1 * √C_ext * cU + K_low2 * √C_ext * cp) * A :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg
      (mul_nonneg (mul_nonneg hKlow1_nn (Real.sqrt_nonneg _)) hcU_nn)
      (mul_nonneg (mul_nonneg hKlow2_nn (Real.sqrt_nonneg _)) hcp_nn))) hA
  calc C_syn * √((π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (‖aLow n‖ ^ 2 + ‖bLow n‖ ^ 2))
      ≤ C_syn * √((√2 * (K_low1 * √C_ext * cU + K_low2 * √C_ext * cp) * A) ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq_bound) hCsyn_pos.le
    _ = C_syn * (√2 * (K_low1 * √C_ext * cU + K_low2 * √C_ext * cp) * A) := by rw [Real.sqrt_sq hnn_in]
    _ ≤ C_low * A := by rw [hClow_eq]; nlinarith [hA]

/-- High-mode (`3 * N / 2 < n ≤ K`) piece of `hmLe_flatL_fullGalSynth_unif`. -/
private lemma hmLe_flatL_high_unif {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (i : ℕ) (hi : 2 ≤ i) :
    ∃ C_hi : ℝ, 0 < C_hi ∧
      ∀ {N K : ℕ} {lamf A : ℝ} (U : FullGalH S.P.lo S.P.hi K i)
        (hN : 1 ≤ N) (hlamf : 0 < lamf), lamf ≤ 2 * S.lamC → 0 ≤ A →
        HmLe (N : ℝ) S.P i (fullGalSynth N K i U) A →
        let W := fullGalFlatOp hS N K i hN hlamf 0 U
        let hincl : i - 1 ≤ i := Nat.sub_le i 1
        let Whi : GalH S.P.lo S.P.hi N K (i - 1) := fun n =>
          have hnK : n.1 ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨(highFinset_pos hN n.2).1, (highFinset_pos hN n.2).2.1⟩
          (H1D.inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi hincl (W.2 ⟨n.1, hnK⟩).1,
           H1D.inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi hincl (W.2 ⟨n.1, hnK⟩).2)
        HmLe (N : ℝ) S.P (i - 1) (galSynth N K (i - 1) Whi) (C_hi * A) := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hp_cd := profileP_contDiff hP
  have hp_z := profileP_zero_outside hP
  have hU_cd := stripUB_contDiff hS 0
  have hσ : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨M_U, hMU_nn, hU_cm⟩ := cmLe_of_contDiff_y hP (S.UB 0) hU_cd i
  obtain ⟨M_p, hMp_nn, hp_cm⟩ := cmLe_of_contDiff_y hP S.P.p hp_cd i
  obtain ⟨cU, hcU_eq⟩ : ∃ x : ℝ, x = ((i + 1 : ℕ) : ℝ) * (2 : ℝ) ^ i * M_U := ⟨_, rfl⟩
  obtain ⟨cp, hcp_eq⟩ : ∃ x : ℝ, x = ((i + 1 : ℕ) : ℝ) * (2 : ℝ) ^ i * M_p := ⟨_, rfl⟩
  have hcU_nn : 0 ≤ cU := by rw [hcU_eq]; positivity
  have hcp_nn : 0 ≤ cp := by rw [hcp_eq]; positivity
  obtain ⟨lam_max, hlam_max_eq⟩ : ∃ x : ℝ, x = 2 * S.lamC := ⟨_, rfl⟩
  have hlam_max_pos : 0 < lam_max := by rw [hlam_max_eq]; positivity
  obtain ⟨C_hi, hChi_eq⟩ : ∃ x : ℝ, x = ((i : ℕ) : ℝ) * (lam_max * cU + max 1 lam_max * cp) + 1 := ⟨_, rfl⟩
  refine ⟨C_hi, by rw [hChi_eq]; positivity, ?_⟩
  intro N K lamf A U hN hlamf hlamf_le hA hU_hm W hincl Whi
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hi1 : 1 ≤ i := by omega
  have hU_c : ContinuousOn (fullGalSynth N K i U) (univ ×ˢ S.P.E) := fullGalSynth_continuousOn hP hi1 U
  have hU_int : IntegrableOn (fullGalSynth N K i U) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume :=
    ((hU_c.mono (Set.prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE (hi := S.P.hi) hlo))).mono_set
      (Set.prod_mono Ioc_subset_Icc_self subset_rfl)
  let f_U : ℝ × ℝ → ℝ := fun q => S.UB 0 q.2 * fullGalSynth N K i U q
  let f_p : ℝ × ℝ → ℝ := fun q => S.P.p q.2 * fullGalSynth N K i U q
  have hfU_c : ContinuousOn f_U (univ ×ˢ S.P.E) := (hU_cm.1.continuousOn).mul hU_c
  have hfp_c : ContinuousOn f_p (univ ×ˢ S.P.E) := (hp_cm.1.continuousOn).mul hU_c
  have hfU_hm : HmLe (N : ℝ) S.P i f_U (cU * A) := by
    have h1 := hmLeRaw_mul_cm hN1 hlo hlt hMU_nn hA (fun _ => rfl) hU_cm.1 hU_cm.2 hU_int hU_hm
    exact hmLeRaw_mono_bound (by positivity) (le_of_eq (by rw [hcU_eq])) h1
  have hfp_hm : HmLe (N : ℝ) S.P i f_p (cp * A) := by
    have h1 := hmLeRaw_mul_cm hN1 hlo hlt hMp_nn hA (fun _ => rfl) hp_cm.1 hp_cm.2 hU_int hU_hm
    exact hmLeRaw_mono_bound (by positivity) (le_of_eq (by rw [hcp_eq])) h1
  have hmodes_U := mulSmooth_fullGal_modes hP hN hi1 (S.UB 0) hU_cd U
  have hmodes_p := mulSmooth_fullGal_modes hP hN hi1 S.P.p hp_cd U
  have hU_eq_gal : ∀ n : {n : ℕ // n ∈ highFinset N K},
      have hnK : n.1 ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨(highFinset_pos hN n.2).1, (highFinset_pos hN n.2).2.1⟩
      H1D.mulSmoothCLM hlo hlt i (S.UB 0) hU_cd (U.2 ⟨n.1, hnK⟩).1 = (galProj (lo := S.P.lo) (hi := S.P.hi) N K i f_U n).1 ∧
      H1D.mulSmoothCLM hlo hlt i (S.UB 0) hU_cd (U.2 ⟨n.1, hnK⟩).2 = (galProj (lo := S.P.lo) (hi := S.P.hi) N K i f_U n).2 := fun n => by
    have hnK : n.1 ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨(highFinset_pos hN n.2).1, (highFinset_pos hN n.2).2.1⟩
    exact ⟨H1D.eq_of_derivRep_zero_eq hlo hlt i fun y hy => by
            rw [(galProj_derivRep_zero hlo hlt hN hi1 (mul_nonneg hcU_nn hA) hfU_c hfU_hm n hy).1, ← (hmodes_U.2 ⟨n.1, hnK⟩ y hy).1]; rfl,
           H1D.eq_of_derivRep_zero_eq hlo hlt i fun y hy => by
            rw [(galProj_derivRep_zero hlo hlt hN hi1 (mul_nonneg hcU_nn hA) hfU_c hfU_hm n hy).2, ← (hmodes_U.2 ⟨n.1, hnK⟩ y hy).2]; rfl⟩
  have hp_eq_gal : ∀ n : {n : ℕ // n ∈ highFinset N K},
      have hnK : n.1 ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨(highFinset_pos hN n.2).1, (highFinset_pos hN n.2).2.1⟩
      H1D.mulSmoothCLM hlo hlt i S.P.p hp_cd (U.2 ⟨n.1, hnK⟩).1 = (galProj (lo := S.P.lo) (hi := S.P.hi) N K i f_p n).1 ∧
      H1D.mulSmoothCLM hlo hlt i S.P.p hp_cd (U.2 ⟨n.1, hnK⟩).2 = (galProj (lo := S.P.lo) (hi := S.P.hi) N K i f_p n).2 := fun n => by
    have hnK : n.1 ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨(highFinset_pos hN n.2).1, (highFinset_pos hN n.2).2.1⟩
    exact ⟨H1D.eq_of_derivRep_zero_eq hlo hlt i fun y hy => by
            rw [(galProj_derivRep_zero hlo hlt hN hi1 (mul_nonneg hcp_nn hA) hfp_c hfp_hm n hy).1, ← (hmodes_p.2 ⟨n.1, hnK⟩ y hy).1]; rfl,
           H1D.eq_of_derivRep_zero_eq hlo hlt i fun y hy => by
            rw [(galProj_derivRep_zero hlo hlt hN hi1 (mul_nonneg hcp_nn hA) hfp_c hfp_hm n hy).2, ← (hmodes_p.2 ⟨n.1, hnK⟩ y hy).2]; rfl⟩
  have hpiN_nn : (0 : ℝ) ≤ π * (N : ℝ) := by positivity
  have hhi_weak : ∀ (a b : ℕ), a + b ≤ i - 1 →
      weakL2Raw (N : ℝ) S.P.lo S.P.hi a b (galSynth N K (i - 1) Whi) ≤
        ENNReal.ofReal ((lam_max * cU + max 1 lam_max * cp) * A) := fun a b hab => by
    obtain ⟨W_ab, hW_weak, hW_sq⟩ := galSynth_hasWeakDxy_parseval hlo hlt hN (by omega) Whi a b (by omega)
    refine (weakL2Raw_le_of_hasWeakDxy hlo hW_weak).trans (ENNReal.ofReal_le_ofReal ?_)
    have hBhi_nn : 0 ≤ (lam_max * cU + max 1 lam_max * cp) * A :=
      mul_nonneg (add_nonneg (mul_nonneg hlam_max_pos.le hcU_nn) (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hcp_nn)) hA
    have hnorm_le : ‖W_ab‖ ^ 2 ≤ ((lam_max * cU + max 1 lam_max * cp) * A) ^ 2 := by
      rw [hW_sq]
      have hterm_le : ∀ (n : {n : ℕ // n ∈ highFinset N K}),
          ((n.1 : ℝ) / (N : ℝ)) ^ a * ‖H1D.derivL2CLM hlo hlt (i - 1) b (Whi n).1‖ ≤
            lam_max * (((n.1 : ℝ) / (N : ℝ)) ^ (a + 1) * ‖H1D.derivL2CLM hlo hlt i b (galProj (lo := S.P.lo) (hi := S.P.hi) N K i f_U n).2‖) +
            max 1 lam_max * ((if b = 0 then ((n.1 : ℝ) / (N : ℝ)) ^ a * ‖H1D.derivL2CLM hlo hlt i 0 (galProj (lo := S.P.lo) (hi := S.P.hi) N K i f_p n).2‖
              else ((n.1 : ℝ) / (N : ℝ)) ^ (a + 1) * ‖H1D.derivL2CLM hlo hlt i (b - 1) (galProj (lo := S.P.lo) (hi := S.P.hi) N K i f_p n).2‖)) ∧
          ((n.1 : ℝ) / (N : ℝ)) ^ a * ‖H1D.derivL2CLM hlo hlt (i - 1) b (Whi n).2‖ ≤
            lam_max * (((n.1 : ℝ) / (N : ℝ)) ^ (a + 1) * ‖H1D.derivL2CLM hlo hlt i b (galProj (lo := S.P.lo) (hi := S.P.hi) N K i f_U n).1‖) +
            max 1 lam_max * ((if b = 0 then ((n.1 : ℝ) / (N : ℝ)) ^ a * ‖H1D.derivL2CLM hlo hlt i 0 (galProj (lo := S.P.lo) (hi := S.P.hi) N K i f_p n).1‖
              else ((n.1 : ℝ) / (N : ℝ)) ^ (a + 1) * ‖H1D.derivL2CLM hlo hlt i (b - 1) (galProj (lo := S.P.lo) (hi := S.P.hi) N K i f_p n).1‖)) := fun n => by
        have hn1 : 1 ≤ n.1 := (highFinset_pos hN n.2).1
        have hnK : n.1 ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨hn1, (highFinset_pos hN n.2).2.1⟩
        have hκ : 0 < lamf * (n.1 : ℝ) / (N : ℝ) := by positivity
        have hW_pair : W.2 ⟨n.1, hnK⟩ =
            (-((lamf * (n.1 : ℝ) / (N : ℝ)) • graphOpSingle hS i hκ 0 (U.2 ⟨n.1, hnK⟩).2),
              (lamf * (n.1 : ℝ) / (N : ℝ)) • graphOpSingle hS i hκ 0 (U.2 ⟨n.1, hnK⟩).1) := by
          dsimp only [W, fullGalFlatOp]; exact graphOpPair_apply hS i hκ 0 (U.2 ⟨n.1, hnK⟩)
        have hsingle_n : ∀ v : H1D S.P.lo S.P.hi i,
            ((n.1 : ℝ) / (N : ℝ)) ^ a * ‖H1D.derivL2CLM hlo hlt i b ((lamf * (n.1 : ℝ) / (N : ℝ)) • graphOpSingle hS i hκ 0 v)‖ ≤
              lam_max * (((n.1 : ℝ) / (N : ℝ)) ^ (a + 1) * ‖H1D.derivL2CLM hlo hlt i b (H1D.mulSmoothCLM hlo hlt i (S.UB 0) hU_cd v)‖) +
              max 1 lam_max * (if b = 0 then ((n.1 : ℝ) / (N : ℝ)) ^ a * ‖H1D.derivL2CLM hlo hlt i 0 (H1D.mulSmoothCLM hlo hlt i S.P.p hp_cd v)‖
                else ((n.1 : ℝ) / (N : ℝ)) ^ (a + 1) * ‖H1D.derivL2CLM hlo hlt i (b - 1) (H1D.mulSmoothCLM hlo hlt i S.P.p hp_cd v)‖) := fun v => by
          have hsplit : (lamf * (n.1 : ℝ) / (N : ℝ)) • graphOpSingle hS i hκ 0 v =
              (lamf * (n.1 : ℝ) / (N : ℝ)) • H1D.mulSmoothCLM hlo hlt i (S.UB 0) hU_cd v -
                (lamf * (n.1 : ℝ) / (N : ℝ)) • gkerConvH1D hlo hlt i hκ S.P.p hp_cd v := by
            change (lamf * (n.1 : ℝ) / (N : ℝ)) • (H1D.mulSmoothCLM hlo hlt i (S.UB 0) hU_cd v - gkerConvH1D hlo hlt i hκ S.P.p hp_cd v) = _
            exact smul_sub _ _ _
          have hmb : ‖H1D.derivL2CLM hlo hlt i b ((lamf * (n.1 : ℝ) / (N : ℝ)) • graphOpSingle hS i hκ 0 v)‖ ≤
              lamf * ((n.1 : ℝ) / (N : ℝ)) * ‖H1D.derivL2CLM hlo hlt i b (H1D.mulSmoothCLM hlo hlt i (S.UB 0) hU_cd v)‖ +
              (if b = 0 then ‖H1D.derivL2CLM hlo hlt i 0 (H1D.mulSmoothCLM hlo hlt i S.P.p hp_cd v)‖
               else lamf * ((n.1 : ℝ) / (N : ℝ)) * ‖H1D.derivL2CLM hlo hlt i (b - 1) (H1D.mulSmoothCLM hlo hlt i S.P.p hp_cd v)‖) := by
            rw [hsplit, map_sub]
            refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
            · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hκ]; exact le_of_eq (by ring)
            · by_cases hb0 : b = 0
              · subst hb0; rw [ite_eq_left rfl, map_smul]; exact gkerConvH1D_L2_zero_le hlo hlt i hκ S.P.p hp_cd hp_z v
              · rw [ite_eq_right hb0]; exact (gkerConvH1D_triangular hlo hlt i hκ S.P.p hp_cd hp_z b (by omega) (by omega) v).trans_eq (by ring)
          have hpow : ((n.1 : ℝ) / (N : ℝ)) ^ a * ((n.1 : ℝ) / (N : ℝ)) = ((n.1 : ℝ) / (N : ℝ)) ^ (a + 1) := by rw [pow_succ]
          refine (mul_le_mul_of_nonneg_left hmb (by positivity)).trans ?_
          rw [mul_add]
          refine add_le_add ?_ ?_
          · calc ((n.1 : ℝ) / (N : ℝ)) ^ a * (lamf * ((n.1 : ℝ) / (N : ℝ)) * ‖H1D.derivL2CLM hlo hlt i b (H1D.mulSmoothCLM hlo hlt i (S.UB 0) hU_cd v)‖)
                = lamf * (((n.1 : ℝ) / (N : ℝ)) ^ (a + 1) * ‖H1D.derivL2CLM hlo hlt i b (H1D.mulSmoothCLM hlo hlt i (S.UB 0) hU_cd v)‖) := by rw [← hpow]; ring
              _ ≤ lam_max * (((n.1 : ℝ) / (N : ℝ)) ^ (a + 1) * ‖H1D.derivL2CLM hlo hlt i b (H1D.mulSmoothCLM hlo hlt i (S.UB 0) hU_cd v)‖) :=
                  mul_le_mul_of_nonneg_right (hlam_max_eq ▸ hlamf_le) (by positivity)
          · by_cases hb0 : b = 0
            · simp only [hb0, ↓reduceIte]; exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
            · simp only [hb0, ↓reduceIte]
              calc ((n.1 : ℝ) / (N : ℝ)) ^ a * (lamf * ((n.1 : ℝ) / (N : ℝ)) * ‖H1D.derivL2CLM hlo hlt i (b - 1) (H1D.mulSmoothCLM hlo hlt i S.P.p hp_cd v)‖)
                  = lamf * (((n.1 : ℝ) / (N : ℝ)) ^ (a + 1) * ‖H1D.derivL2CLM hlo hlt i (b - 1) (H1D.mulSmoothCLM hlo hlt i S.P.p hp_cd v)‖) := by rw [← hpow]; ring
                _ ≤ max 1 lam_max * (((n.1 : ℝ) / (N : ℝ)) ^ (a + 1) * ‖H1D.derivL2CLM hlo hlt i (b - 1) (H1D.mulSmoothCLM hlo hlt i S.P.p hp_cd v)‖) :=
                    mul_le_mul_of_nonneg_right ((hlam_max_eq ▸ hlamf_le).trans (le_max_right _ _)) (by positivity)
        constructor
        · dsimp only [Whi]
          rw [H1D.derivL2CLM_inclCLM hlo hlt hincl b (by omega), hW_pair, map_neg, norm_neg, ← (hU_eq_gal n).2, ← (hp_eq_gal n).2]
          exact hsingle_n (U.2 ⟨n.1, hnK⟩).2
        · dsimp only [Whi]
          rw [H1D.derivL2CLM_inclCLM hlo hlt hincl b (by omega), hW_pair, ← (hU_eq_gal n).1, ← (hp_eq_gal n).1]
          exact hsingle_n (U.2 ⟨n.1, hnK⟩).1
      let sIdx : Finset ({n : ℕ // n ∈ highFinset N K} × Bool) := Finset.univ
      let zF : {n : ℕ // n ∈ highFinset N K} × Bool → ℝ := fun p =>
        √(π * (N : ℝ)) * (((p.1.1 : ℝ) / (N : ℝ)) ^ a * ‖H1D.derivL2CLM hlo hlt (i - 1) b (if p.2 then (Whi p.1).1 else (Whi p.1).2)‖)
      let cF : {n : ℕ // n ∈ highFinset N K} × Bool → ℝ := fun p =>
        √(π * (N : ℝ)) * (lam_max * (((p.1.1 : ℝ) / (N : ℝ)) ^ (a + 1) *
          ‖H1D.derivL2CLM hlo hlt i b (if p.2 then (galProj (lo := S.P.lo) (hi := S.P.hi) N K i f_U p.1).2 else (galProj (lo := S.P.lo) (hi := S.P.hi) N K i f_U p.1).1)‖))
      let dF : {n : ℕ // n ∈ highFinset N K} × Bool → ℝ := fun p =>
        √(π * (N : ℝ)) * (max 1 lam_max * (if b = 0
          then ((p.1.1 : ℝ) / (N : ℝ)) ^ a * ‖H1D.derivL2CLM hlo hlt i 0 (if p.2 then (galProj (lo := S.P.lo) (hi := S.P.hi) N K i f_p p.1).2 else (galProj (lo := S.P.lo) (hi := S.P.hi) N K i f_p p.1).1)‖
          else ((p.1.1 : ℝ) / (N : ℝ)) ^ (a + 1) * ‖H1D.derivL2CLM hlo hlt i (b - 1) (if p.2 then (galProj (lo := S.P.lo) (hi := S.P.hi) N K i f_p p.1).2 else (galProj (lo := S.P.lo) (hi := S.P.hi) N K i f_p p.1).1)‖))
      have hmink := sqrt_sum_sq_le_add sIdx zF cF dF (fun _ _ => by dsimp [zF]; positivity)
        (fun _ _ => by dsimp [cF]; positivity) (fun _ _ => by dsimp [dF]; split_ifs <;> positivity)
        (fun p _ => by
          dsimp only [zF, cF, dF]; rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          cases p.2 with
          | true => simpa using (hterm_le p.1).1
          | false => simpa using (hterm_le p.1).2)
      have hz_eq : ∑ p ∈ sIdx, zF p ^ 2 =
          π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K}, ((n.1 : ℝ) / (N : ℝ)) ^ (2 * a) *
            (‖H1D.derivL2CLM hlo hlt (i - 1) b (Whi n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (i - 1) b (Whi n).2‖ ^ 2) := by
        dsimp only [sIdx]; rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Fintype.sum_bool]; dsimp only [zF]; simp only [↓reduceIte, Bool.false_eq_true]
        set r : ℝ := (n.1 : ℝ) / (N : ℝ)
        have hr2 : (r ^ a) ^ 2 = r ^ (2 * a) := by rw [← pow_mul, mul_comm]
        simp only [mul_pow, Real.sq_sqrt hpiN_nn, hr2]; ring
      have hc_le : ∑ p ∈ sIdx, cF p ^ 2 ≤ (lam_max * (cU * A)) ^ 2 := by
        have hpar := galProj_parseval_le hlo hlt hN hi1 (mul_nonneg hcU_nn hA) hfU_c hfU_hm (i := a + 1) (j := b) (by omega) (K := K)
        have heq : ∑ p ∈ sIdx, cF p ^ 2 =
            lam_max ^ 2 * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K}, ((n.1 : ℝ) / (N : ℝ)) ^ (2 * (a + 1)) *
              (‖H1D.derivL2CLM hlo hlt i b (galProj (lo := S.P.lo) (hi := S.P.hi) N K i f_U n).1‖ ^ 2 +
               ‖H1D.derivL2CLM hlo hlt i b (galProj (lo := S.P.lo) (hi := S.P.hi) N K i f_U n).2‖ ^ 2)) := by
          dsimp only [sIdx]; rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Fintype.sum_bool]; dsimp only [cF]; simp only [↓reduceIte, Bool.false_eq_true]
          set r : ℝ := (n.1 : ℝ) / (N : ℝ)
          have hr2 : (r ^ (a + 1)) ^ 2 = r ^ (2 * (a + 1)) := by rw [← pow_mul, mul_comm]
          simp only [mul_pow, Real.sq_sqrt hpiN_nn, hr2]; ring
        rw [heq, mul_pow]; exact mul_le_mul_of_nonneg_left hpar (sq_nonneg _)
      have hd_le : ∑ p ∈ sIdx, dF p ^ 2 ≤ (max 1 lam_max * (cp * A)) ^ 2 := by
        by_cases hb0 : b = 0
        · subst hb0
          have hpar := galProj_parseval_le hlo hlt hN hi1 (mul_nonneg hcp_nn hA) hfp_c hfp_hm (i := a) (j := 0) (by omega) (K := K)
          have heq : ∑ p ∈ sIdx, dF p ^ 2 =
              (max 1 lam_max) ^ 2 * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K}, ((n.1 : ℝ) / (N : ℝ)) ^ (2 * a) *
                (‖H1D.derivL2CLM hlo hlt i 0 (galProj (lo := S.P.lo) (hi := S.P.hi) N K i f_p n).1‖ ^ 2 +
                 ‖H1D.derivL2CLM hlo hlt i 0 (galProj (lo := S.P.lo) (hi := S.P.hi) N K i f_p n).2‖ ^ 2)) := by
            dsimp only [sIdx]; rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Fintype.sum_bool]; dsimp only [dF]; simp only [↓reduceIte, Bool.false_eq_true]
            set r : ℝ := (n.1 : ℝ) / (N : ℝ)
            have hr2 : (r ^ a) ^ 2 = r ^ (2 * a) := by rw [← pow_mul, mul_comm]
            simp only [mul_pow, Real.sq_sqrt hpiN_nn, hr2]; ring
          rw [heq, mul_pow]; exact mul_le_mul_of_nonneg_left hpar (sq_nonneg _)
        · have hpar := galProj_parseval_le hlo hlt hN hi1 (mul_nonneg hcp_nn hA) hfp_c hfp_hm (i := a + 1) (j := b - 1) (by omega) (K := K)
          have heq : ∑ p ∈ sIdx, dF p ^ 2 =
              (max 1 lam_max) ^ 2 * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K}, ((n.1 : ℝ) / (N : ℝ)) ^ (2 * (a + 1)) *
                (‖H1D.derivL2CLM hlo hlt i (b - 1) (galProj (lo := S.P.lo) (hi := S.P.hi) N K i f_p n).1‖ ^ 2 +
                 ‖H1D.derivL2CLM hlo hlt i (b - 1) (galProj (lo := S.P.lo) (hi := S.P.hi) N K i f_p n).2‖ ^ 2)) := by
            dsimp only [sIdx]; rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Fintype.sum_bool]; dsimp only [dF]; simp only [hb0, ↓reduceIte, Bool.false_eq_true]
            set r : ℝ := (n.1 : ℝ) / (N : ℝ)
            have hr2 : (r ^ (a + 1)) ^ 2 = r ^ (2 * (a + 1)) := by rw [← pow_mul, mul_comm]
            simp only [mul_pow, Real.sq_sqrt hpiN_nn, hr2]; ring
          rw [heq, mul_pow]; exact mul_le_mul_of_nonneg_left hpar (sq_nonneg _)
      rw [← hz_eq]
      have hsqrt_bd : √(∑ p ∈ sIdx, zF p ^ 2) ≤ (lam_max * cU + max 1 lam_max * cp) * A := by
        calc √(∑ p ∈ sIdx, zF p ^ 2)
            ≤ √(∑ p ∈ sIdx, cF p ^ 2) + √(∑ p ∈ sIdx, dF p ^ 2) := hmink
          _ ≤ √((lam_max * (cU * A)) ^ 2) + √((max 1 lam_max * (cp * A)) ^ 2) :=
              add_le_add (Real.sqrt_le_sqrt hc_le) (Real.sqrt_le_sqrt hd_le)
          _ = lam_max * (cU * A) + max 1 lam_max * (cp * A) := by
              rw [Real.sqrt_sq (mul_nonneg hlam_max_pos.le (mul_nonneg hcU_nn hA)),
                Real.sqrt_sq (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (mul_nonneg hcp_nn hA))]
          _ = (lam_max * cU + max 1 lam_max * cp) * A := by ring
      have hsq_nn : 0 ≤ ∑ p ∈ sIdx, zF p ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [← Real.sq_sqrt hsq_nn]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_bd 2
    exact (sq_le_sq₀ (norm_nonneg _) hBhi_nn).1 hnorm_le
  have hhi_c : ContinuousOn (galSynth N K (i - 1) Whi) (univ ×ˢ S.P.E) :=
    continuousOn_galSynth hlo hlt N K (by omega) Whi
  have hhi_int : Integrable (galSynth N K (i - 1) Whi) (cylMeas (N : ℝ) S.P.lo S.P.hi) := by
    rw [cylMeas, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((hhi_c.mono (Set.prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE (hi := S.P.hi) hlo))).mono_set
      (Set.prod_mono Ioc_subset_Icc_self subset_rfl)
  refine ⟨hhi_int, ?_⟩
  change hmSqRaw (N : ℝ) S.P.lo S.P.hi (i - 1) (i - 1) (galSynth N K (i - 1) Whi) ≤ ENNReal.ofReal ((C_hi * A) ^ 2)
  unfold hmSqRaw
  let Bhi : ℝ := (lam_max * cU + max 1 lam_max * cp) * A
  have hBhi_nn : 0 ≤ Bhi :=
    mul_nonneg (add_nonneg (mul_nonneg hlam_max_pos.le hcU_nn) (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hcp_nn)) hA
  have hsum_le : ∑ a ∈ Finset.range (i - 1 + 1), ∑ b ∈ Finset.range (min (i - 1) (i - 1 - a) + 1),
        weakL2Raw (N : ℝ) S.P.lo S.P.hi a b (galSynth N K (i - 1) Whi) ^ 2 ≤
      (((i : ℕ) * (i : ℕ) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Bhi ^ 2) := by
    have h1 : ∀ a ∈ Finset.range (i - 1 + 1),
        ∑ b ∈ Finset.range (min (i - 1) (i - 1 - a) + 1),
          weakL2Raw (N : ℝ) S.P.lo S.P.hi a b (galSynth N K (i - 1) Whi) ^ 2 ≤
        ((i : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Bhi ^ 2) := fun a ha => by
      calc ∑ b ∈ Finset.range (min (i - 1) (i - 1 - a) + 1), weakL2Raw (N : ℝ) S.P.lo S.P.hi a b (galSynth N K (i - 1) Whi) ^ 2
          ≤ ∑ _b ∈ Finset.range (min (i - 1) (i - 1 - a) + 1), ENNReal.ofReal (Bhi ^ 2) := by
            refine Finset.sum_le_sum fun b hb => ?_
            have hab : a + b ≤ i - 1 := by
              have := Finset.mem_range.1 ha; have := Finset.mem_range.1 hb; omega
            exact (pow_le_pow_left (hhi_weak a b hab) 2).trans_eq (ENNReal.ofReal_pow hBhi_nn 2).symm
        _ = ((min (i - 1) (i - 1 - a) + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Bhi ^ 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ((i : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Bhi ^ 2) := by
            gcongr; exact_mod_cast (show min (i - 1) (i - 1 - a) + 1 ≤ i by omega)
    calc ∑ a ∈ Finset.range (i - 1 + 1), ∑ b ∈ Finset.range (min (i - 1) (i - 1 - a) + 1),
            weakL2Raw (N : ℝ) S.P.lo S.P.hi a b (galSynth N K (i - 1) Whi) ^ 2
        ≤ ∑ _a ∈ Finset.range (i - 1 + 1), ((i : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Bhi ^ 2) := Finset.sum_le_sum h1
      _ = ((i - 1 + 1 : ℕ) : ℝ≥0∞) * (((i : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Bhi ^ 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (((i : ℕ) * (i : ℕ) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Bhi ^ 2) := by
          rw [show i - 1 + 1 = i by omega, Nat.cast_mul, mul_assoc]
  refine hsum_le.trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle_b : ((i : ℕ) : ℝ) * Bhi ≤ C_hi * A := by
    rw [hChi_eq]; dsimp only [Bhi]; nlinarith [hA]
  have hsq := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hBhi_nn) hle_b 2
  rw [Nat.cast_mul]
  calc ((i : ℕ) : ℝ) * ((i : ℕ) : ℝ) * Bhi ^ 2 = (((i : ℕ) : ℝ) * Bhi) ^ 2 := by ring
    _ ≤ (C_hi * A) ^ 2 := hsq

/-- **`K`-uniform `HmLe (i - 1)` bound on `flatL ϱ S.P lamf 0 (fullGalSynth N K i U)`**
combining `hmLe_flatL_low_unif` and `hmLe_flatL_high_unif`. -/
private lemma hmLe_flatL_fullGalSynth_unif (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (i : ℕ) (hi : 2 ≤ i) :
    ∃ C_fl : ℝ, 0 < C_fl ∧
      ∀ {N K : ℕ} {lamf A : ℝ} (U : FullGalH S.P.lo S.P.hi K i),
        1 ≤ N → 0 < lamf → lamf ≤ 2 * S.lamC → 0 ≤ A →
        HmLe (N : ℝ) S.P i (fullGalSynth N K i U) A →
        HmLe (N : ℝ) S.P (i - 1) (flatL ϱ S.P lamf 0 (fullGalSynth N K i U)) (C_fl * A) := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  obtain ⟨C_low, hClow_pos, hLow⟩ := hmLe_flatL_low_unif hS i hi
  obtain ⟨C_hi, hChi_pos, hHi⟩ := hmLe_flatL_high_unif hS i hi
  refine ⟨((i : ℕ) : ℝ) * (C_low + C_hi) + 1, by positivity, fun {N K lamf A} U hN hlamf hlamf_le hA hU_hm => ?_⟩
  have hi1 : 1 ≤ i := by omega
  let W := fullGalFlatOp hS N K i hN hlamf 0 U
  let M : ℕ := min K (3 * N / 2)
  have hM_le : M ≤ 3 * N / 2 := min_le_right _ _
  have hM_leK : M ≤ K := min_le_left _ _
  have hincl : i - 1 ≤ i := Nat.sub_le i 1
  let aLow : ℕ → H1D S.P.lo S.P.hi (i - 1) := fun n =>
    if h : n ∈ Finset.Icc 1 K then H1D.inclCLM hlo hlt hincl (W.2 ⟨n, h⟩).1 else 0
  let bLow : ℕ → H1D S.P.lo S.P.hi (i - 1) := fun n =>
    if h : n ∈ Finset.Icc 1 K then H1D.inclCLM hlo hlt hincl (W.2 ⟨n, h⟩).2 else 0
  let Whi : GalH S.P.lo S.P.hi N K (i - 1) := fun n =>
    have hnK : n.1 ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨(highFinset_pos hN n.2).1, (highFinset_pos hN n.2).2.1⟩
    (H1D.inclCLM hlo hlt hincl (W.2 ⟨n.1, hnK⟩).1, H1D.inclCLM hlo hlt hincl (W.2 ⟨n.1, hnK⟩).2)
  have hlow_hm := hLow U hN hlamf hlamf_le hA hU_hm
  have hhi_hm := hHi U hN hlamf hlamf_le hA hU_hm
  have hlow_c : ContinuousOn (trigSumH1D N M (i - 1) 0 aLow bLow) (univ ×ˢ S.P.E) := by
    have h1 : ∀ u : H1D S.P.lo S.P.hi (i - 1),
        ContinuousOn (fun q : ℝ × ℝ => H1D.derivRep S.P.lo S.P.hi (i - 1) u 0 q.2) (univ ×ˢ S.P.E) := fun u =>
      (H1D.derivRep_continuousOn hlo hlt (i - 1) u 0 (by omega)).comp continuous_snd.continuousOn fun q hq => hq.2
    unfold trigSumH1D
    refine (h1 0).add ?_
    have hsum_c : ∀ s : Finset ℕ, ContinuousOn (fun q : ℝ × ℝ => ∑ n ∈ s,
        (H1D.derivRep S.P.lo S.P.hi (i - 1) (aLow n) 0 q.2 * Real.cos ((n : ℝ) * q.1 / (N : ℝ)) +
         H1D.derivRep S.P.lo S.P.hi (i - 1) (bLow n) 0 q.2 * Real.sin ((n : ℝ) * q.1 / (N : ℝ))))
        (univ ×ˢ S.P.E) := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert a t ha ih =>
        have hstep : (fun q : ℝ × ℝ => ∑ n ∈ insert a t,
            (H1D.derivRep S.P.lo S.P.hi (i - 1) (aLow n) 0 q.2 * Real.cos ((n : ℝ) * q.1 / (N : ℝ)) +
             H1D.derivRep S.P.lo S.P.hi (i - 1) (bLow n) 0 q.2 * Real.sin ((n : ℝ) * q.1 / (N : ℝ)))) =
            fun q => (H1D.derivRep S.P.lo S.P.hi (i - 1) (aLow a) 0 q.2 * Real.cos ((a : ℝ) * q.1 / (N : ℝ)) +
             H1D.derivRep S.P.lo S.P.hi (i - 1) (bLow a) 0 q.2 * Real.sin ((a : ℝ) * q.1 / (N : ℝ))) +
             ∑ n ∈ t, (H1D.derivRep S.P.lo S.P.hi (i - 1) (aLow n) 0 q.2 * Real.cos ((n : ℝ) * q.1 / (N : ℝ)) +
             H1D.derivRep S.P.lo S.P.hi (i - 1) (bLow n) 0 q.2 * Real.sin ((n : ℝ) * q.1 / (N : ℝ))) :=
          funext fun q => Finset.sum_insert ha
        rw [hstep]
        exact (((h1 (aLow a)).mul (Real.continuous_cos.comp ((continuous_const.mul continuous_fst).div_const _)).continuousOn).add
          ((h1 (bLow a)).mul (Real.continuous_sin.comp ((continuous_const.mul continuous_fst).div_const _)).continuousOn)).add ih
    exact hsum_c (Finset.Icc 1 M)
  have hhi_c : ContinuousOn (galSynth N K (i - 1) Whi) (univ ×ˢ S.P.E) :=
    continuousOn_galSynth hlo hlt N K (by omega) Whi
  have hsum_hm := hmLe_add_cont hP (mul_nonneg hClow_pos.le hA) (mul_nonneg hChi_pos.le hA) hlow_c hhi_c hlow_hm hhi_hm
  have hEq : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
      trigSumH1D N M (i - 1) 0 aLow bLow q + galSynth N K (i - 1) Whi q =
        flatL ϱ S.P lamf 0 (fullGalSynth N K i U) q := fun q hq => by
    rw [flatL_fullGalSynth ϱ hS hN hi1 hlamf 0 U hq]
    change trigSumH1D N M (i - 1) 0 aLow bLow q + galSynth N K (i - 1) Whi q = fullGalSynth N K i W q
    unfold fullGalSynth trigSumH1D
    rw [galSynth_of_mem N K (i - 1) Whi hq]
    have h0_zero : H1D.derivRep S.P.lo S.P.hi i W.1 0 q.2 = 0 := by
      change H1D.derivRep S.P.lo S.P.hi i 0 0 q.2 = 0
      simpa using H1D.derivRep_smul_pt hlo i 0 (0 : H1D S.P.lo S.P.hi i) hi1 hq
    have h0_zero' : H1D.derivRep S.P.lo S.P.hi (i - 1) 0 0 q.2 = 0 := by
      simpa using H1D.derivRep_smul_pt hlo (i - 1) 0 (0 : H1D S.P.lo S.P.hi (i - 1)) (by omega) hq
    rw [h0_zero, h0_zero', zero_add, zero_add]
    have hdisj : Disjoint (Finset.Icc 1 M) (highFinset N K) := Finset.disjoint_left.2 fun n h1 h2 => by
      have hn1 : n ≤ 3 * N / 2 := (Finset.mem_Icc.1 h1).2.trans hM_le
      have hn2 : 3 * N < 2 * n := (mem_highFinset.1 h2).2
      omega
    have hunion : Finset.Icc 1 M ∪ highFinset N K = Finset.Icc 1 K := by
      ext n; simp only [Finset.mem_union, Finset.mem_Icc, mem_highFinset]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans hM_leK⟩
        · exact ⟨by omega, h1⟩
      · rintro ⟨h1, h2⟩
        by_cases h : 2 * n ≤ 3 * N
        · left; exact ⟨h1, le_min h2 (by omega)⟩
        · right; exact ⟨h2, by omega⟩
    have hsum_split : ∑ n ∈ Finset.Icc 1 K,
        (H1D.derivRep S.P.lo S.P.hi i ((fun n => if h : n ∈ Finset.Icc 1 K then (W.2 ⟨n, h⟩).1 else 0) n) 0 q.2 *
            Real.cos ((n : ℝ) * q.1 / (N : ℝ)) +
         H1D.derivRep S.P.lo S.P.hi i ((fun n => if h : n ∈ Finset.Icc 1 K then (W.2 ⟨n, h⟩).2 else 0) n) 0 q.2 *
            Real.sin ((n : ℝ) * q.1 / (N : ℝ))) =
      (∑ n ∈ Finset.Icc 1 M,
        (H1D.derivRep S.P.lo S.P.hi i ((fun n => if h : n ∈ Finset.Icc 1 K then (W.2 ⟨n, h⟩).1 else 0) n) 0 q.2 *
            Real.cos ((n : ℝ) * q.1 / (N : ℝ)) +
         H1D.derivRep S.P.lo S.P.hi i ((fun n => if h : n ∈ Finset.Icc 1 K then (W.2 ⟨n, h⟩).2 else 0) n) 0 q.2 *
            Real.sin ((n : ℝ) * q.1 / (N : ℝ)))) +
      (∑ n ∈ highFinset N K,
        (H1D.derivRep S.P.lo S.P.hi i ((fun n => if h : n ∈ Finset.Icc 1 K then (W.2 ⟨n, h⟩).1 else 0) n) 0 q.2 *
            Real.cos ((n : ℝ) * q.1 / (N : ℝ)) +
         H1D.derivRep S.P.lo S.P.hi i ((fun n => if h : n ∈ Finset.Icc 1 K then (W.2 ⟨n, h⟩).2 else 0) n) 0 q.2 *
            Real.sin ((n : ℝ) * q.1 / (N : ℝ)))) := by
      have h := Finset.sum_union hdisj (f := fun n =>
        H1D.derivRep S.P.lo S.P.hi i ((fun n => if h : n ∈ Finset.Icc 1 K then (W.2 ⟨n, h⟩).1 else 0) n) 0 q.2 *
            Real.cos ((n : ℝ) * q.1 / (N : ℝ)) +
        H1D.derivRep S.P.lo S.P.hi i ((fun n => if h : n ∈ Finset.Icc 1 K then (W.2 ⟨n, h⟩).2 else 0) n) 0 q.2 *
            Real.sin ((n : ℝ) * q.1 / (N : ℝ)))
      rwa [hunion] at h
    rw [hsum_split]
    congr 1
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hnK : n ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hn).1, (Finset.mem_Icc.1 hn).2.trans hM_leK⟩
      simp only [aLow, bLow, dite_eq_left hnK]
      rw [(H1D.inclCLM_derivRep hlo hlt hincl (W.2 ⟨n, hnK⟩).1 0 (Nat.zero_le _)).2 (by omega) q.2 hq,
          (H1D.inclCLM_derivRep hlo hlt hincl (W.2 ⟨n, hnK⟩).2 0 (Nat.zero_le _)).2 (by omega) q.2 hq]
    · rw [← Finset.sum_attach (highFinset N K)]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hnK : n.1 ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨(highFinset_pos hN n.2).1, (highFinset_pos hN n.2).2.1⟩
      simp only [Whi, dite_eq_left hnK]
      rw [(H1D.inclCLM_derivRep hlo hlt hincl (W.2 ⟨n.1, hnK⟩).1 0 (Nat.zero_le _)).2 (by omega) q.2 hq,
          (H1D.inclCLM_derivRep hlo hlt hincl (W.2 ⟨n.1, hnK⟩).2 0 (Nat.zero_le _)).2 (by omega) q.2 hq]
  have hcongr := hmLe_congr_onE hP hEq hsum_hm
  refine hmLeRaw_mono_bound (by positivity) ?_ hcongr
  rw [show i - 1 + 1 = i by omega]
  nlinarith [hA]

/-- Periodicity `PerX N` of `Z₁ + Z₂` when `Z₁(x, y) = a(y) cos x + b(y) sin x` and `PerX N Z₂`. -/
private lemma perX_harm_add_local {N : ℕ} {Z₁ Z₂ : ℝ × ℝ → ℝ} {a b : ℝ → ℝ}
    (hZ₁ : ∀ p : ℝ × ℝ, Z₁ p = a p.2 * cos p.1 + b p.2 * sin p.1) (hZ₂ : PerX (N : ℝ) Z₂) :
    PerX (N : ℝ) (fun p => Z₁ p + Z₂ p) := fun p => by
  dsimp only
  rw [hZ₁ (p.1 + 2 * π * (N : ℝ), p.2), hZ₁ p, hZ₂ p]
  have hc : cos (p.1 + 2 * π * (N : ℝ)) = cos p.1 := by
    rw [show 2 * π * (N : ℝ) = (N : ℕ) * (2 * π) by ring, Real.cos_add_nat_mul_two_pi]
  have hs : sin (p.1 + 2 * π * (N : ℝ)) = sin p.1 := by
    rw [show 2 * π * (N : ℝ) = (N : ℕ) * (2 * π) by ring, Real.sin_add_nat_mul_two_pi]
  rw [hc, hs]

/-- Periodicity on `S.P.E` of `linF - cr * dxFn`: for `p.2 ∈ S.P.E`,
`G (p.1 + 2πN, p.2) = G p`. -/
private lemma perX_onE_lateRHS (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) {N : ℕ}
    {k : Option ℝ} {lam Bhat : ℝ} (hlam : 0 < lam) {Φ : ℝ × ℝ → ℝ × ℝ} {Z Zs cr f : ℝ × ℝ → ℝ}
    (hZ_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → Z p = Zs p)
    (hZs_per : PerX (N : ℝ) Zs) (hΦ_per : PerX (N : ℝ) Φ)
    (hcr_per : PerX (N : ℝ) cr) (hf_per : PerX (N : ℝ) f) :
    ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      (linF ϱ k P lam Bhat Φ Z f (p.1 + 2 * π * (N : ℝ), p.2) -
        cr (p.1 + 2 * π * (N : ℝ), p.2) * dxFn f (p.1 + 2 * π * (N : ℝ), p.2)) =
      (linF ϱ k P lam Bhat Φ Z f p - cr p * dxFn f p) := by
  intro p hp
  have hdx_f : dxFn f (p.1 + 2 * π * (N : ℝ), p.2) = dxFn f p := by
    unfold dxFn
    have htr := deriv_comp_add_const (f := fun x => f (x, p.2)) (2 * π * (N : ℝ)) p.1
    have hfun : (fun x => f (x + 2 * π * (N : ℝ), p.2)) = fun x => f (x, p.2) := funext fun x => hf_per (x, p.2)
    rw [hfun] at htr; exact htr.symm
  have hAZ_congr : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      graphAZ ϱ k P lam Bhat Φ Z q = graphAZ ϱ k P lam Bhat Φ Zs q := fun q hq => by
    have hps : physScalar P lam Z = physScalar P lam Zs := by
      funext z
      unfold physScalar graphScalar
      have hex : (∃ y ∈ P.E, y + Z (lam * z.1, y) ≤ z.2) ↔ (∃ y ∈ P.E, y + Zs (lam * z.1, y) ≤ z.2) := by
        constructor <;> rintro ⟨y, hy, hle⟩ <;> refine ⟨y, hy, ?_⟩
        · rwa [← hZ_eq (lam * z.1, y) hy]
        · rwa [hZ_eq (lam * z.1, y) hy]
      have hset : {y | y ∈ P.E ∧ y + Z (lam * z.1, y) ≤ z.2} = {y | y ∈ P.E ∧ y + Zs (lam * z.1, y) ≤ z.2} := by
        ext y; simp only [Set.mem_ofPred_eq]
        constructor <;> rintro ⟨hy, hle⟩ <;> refine ⟨hy, ?_⟩
        · rwa [← hZ_eq (lam * z.1, y) hy]
        · rwa [hZ_eq (lam * z.1, y) hy]
      simp only [hex, hset]
    unfold graphAZ graphA
    rw [hps, hZ_eq q hq]
  have hAZ_per : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      graphAZ ϱ k P lam Bhat Φ Z (q.1 + 2 * π * (N : ℝ), q.2) = graphAZ ϱ k P lam Bhat Φ Z q := fun q hq => by
    rw [hAZ_congr (q.1 + 2 * π * (N : ℝ), q.2) hq, hAZ_congr q hq]
    unfold graphAZ graphA
    have hv := graphVel_perX ϱ k P (N : ℝ) hlam hZs_per q
    dsimp only [graphVel] at hv
    rw [hv, hZs_per q, hΦ_per (q.1, q.2 + Zs q)]
  have hdxT_per : dxT ϱ k lam P Z (fun r => P.p r.2 * f r) (p.1 + 2 * π * (N : ℝ), p.2) =
      dxT ϱ k lam P Z (fun r => P.p r.2 * f r) p := by
    have hcut_per : ∀ d : ℝ, ∀ x : ℝ,
        Tcut ϱ d lam P Z (fun r => P.p r.2 * f r) (x + 2 * π * (N : ℝ), p.2) =
          Tcut ϱ d lam P Z (fun r => P.p r.2 * f r) (x, p.2) := fun d x => by
      unfold Tcut
      rw [← integral_add_right_eq_self _ (2 * π * (N : ℝ))]
      refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
      refine setIntegral_congr_fun (measurableSet_symE hP.lo_pos) fun y' hy' => ?_
      dsimp only
      rw [hZ_eq (x + 2 * π * (N : ℝ), p.2) hp, hZ_eq (x, p.2) hp, hZs_per (x, p.2),
        hZ_eq (x' + 2 * π * (N : ℝ), y') hy', hZ_eq (x', y') hy', hZs_per (x', y'), hf_per (x', y')]
      have hsub : x + 2 * π * (N : ℝ) - (x' + 2 * π * (N : ℝ)) = x - x' := by ring
      rw [hsub]
    have hderiv_cut : ∀ d : ℝ,
        deriv (fun x => Tcut ϱ d lam P Z (fun r => P.p r.2 * f r) (x, p.2)) (p.1 + 2 * π * (N : ℝ)) =
          deriv (fun x => Tcut ϱ d lam P Z (fun r => P.p r.2 * f r) (x, p.2)) p.1 := fun d => by
      have htr := deriv_comp_add_const (f := fun x => Tcut ϱ d lam P Z (fun r => P.p r.2 * f r) (x, p.2)) (2 * π * (N : ℝ)) p.1
      have hfun : (fun x => Tcut ϱ d lam P Z (fun r => P.p r.2 * f r) (x + 2 * π * (N : ℝ), p.2)) =
          fun x => Tcut ϱ d lam P Z (fun r => P.p r.2 * f r) (x, p.2) := funext (hcut_per d)
      rw [hfun] at htr; exact htr.symm
    unfold dxT
    cases k with
    | some d => exact hderiv_cut d
    | none => exact congrArg (limUnder atTop) (funext hderiv_cut)
  have hdiv_per : divΦ lam Φ (p.1 + 2 * π * (N : ℝ), p.2 + Z (p.1 + 2 * π * (N : ℝ), p.2)) =
      divΦ lam Φ (p.1, p.2 + Z p) := by
    rw [hZ_eq (p.1 + 2 * π * (N : ℝ), p.2) hp, hZ_eq p hp, hZs_per p]
    unfold divΦ
    have hfd : fderiv ℝ (fun w : ℝ × ℝ => Φ (w + (2 * π * (N : ℝ), (0 : ℝ)))) (p.1, p.2 + Zs p) =
        fderiv ℝ Φ ((p.1, p.2 + Zs p) + (2 * π * (N : ℝ), (0 : ℝ))) :=
      fderiv_comp_add_right (2 * π * (N : ℝ), (0 : ℝ))
    have hfun : (fun w : ℝ × ℝ => Φ (w + (2 * π * (N : ℝ), (0 : ℝ)))) = Φ := funext fun w => by
      have hw : w + (2 * π * (N : ℝ), (0 : ℝ)) = (w.1 + 2 * π * (N : ℝ), w.2) := Prod.ext rfl (add_zero _)
      rw [hw, hΦ_per w]
    have hpt : (p.1, p.2 + Zs p) + (2 * π * (N : ℝ), (0 : ℝ)) = (p.1 + 2 * π * (N : ℝ), p.2 + Zs p) :=
      Prod.ext rfl (add_zero _)
    rw [hfun, hpt] at hfd; rw [← hfd]
  have hdx_azf : deriv (fun x => graphAZ ϱ k P lam Bhat Φ Z (x, p.2) * f (x, p.2)) (p.1 + 2 * π * (N : ℝ)) =
      deriv (fun x => graphAZ ϱ k P lam Bhat Φ Z (x, p.2) * f (x, p.2)) p.1 := by
    have htr := deriv_comp_add_const (f := fun x => graphAZ ϱ k P lam Bhat Φ Z (x, p.2) * f (x, p.2)) (2 * π * (N : ℝ)) p.1
    have hfun : (fun x => graphAZ ϱ k P lam Bhat Φ Z (x + 2 * π * (N : ℝ), p.2) * f (x + 2 * π * (N : ℝ), p.2)) =
        fun x => graphAZ ϱ k P lam Bhat Φ Z (x, p.2) * f (x, p.2) := funext fun x => by
      rw [hAZ_per (x, p.2) hp, hf_per (x, p.2)]
    rw [hfun] at htr; exact htr.symm
  unfold linF
  rw [hdx_azf, hdiv_per, hdxT_per, hcr_per p, hdx_f, hf_per p]

/-- **`K`-uniform `HmLe (i - 1)` bound on the homogeneous late RHS `linF ... - cr * dxFn`**
for any `FullGalH` element `U` with `HmLe N S.P i (fullGalSynth N K i U) A`. -/
private lemma hmLe_lateRHS_unif (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (m : ℕ) (hm : 8 ≤ m) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C_op L_op : ℝ, 0 < C_op ∧ 2 ≤ L_op ∧
      ∀ {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {N i : ℕ} {rf : LateRefData} {ε : ℝ},
        L_op ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv →
        1 ≤ N → (i = m - 1 ∨ i = m) → 0 ≤ ε → ε ≤ 1 / lv.L ^ 28 →
        rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ ε →
        ∀ {K : ℕ} (U : FullGalH S.P.lo S.P.hi K i) {A : ℝ}, 0 ≤ A →
          HmLe (N : ℝ) S.P i (fullGalSynth N K i U) A →
          ∀ τ ∈ Icc (lv.se lamf) 0,
            let G := fun p =>
              linF ϱ rf.k S.P (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (fullGalSynth N K i U) p -
                rf.cr τ p * dxFn (fullGalSynth N K i U) p
            ContinuousOn G (univ ×ˢ S.P.E) ∧
            (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → G (p.1 + 2 * π * (N : ℝ), p.2) = G p) ∧
            HmLe (N : ℝ) S.P (i - 1) G (C_op * A) ∧
            (∃ A_K : ℝ, 0 ≤ A_K ∧ HmLe (N : ℝ) S.P i G A_K) := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hσ : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨L_lam, hLam⟩ := tuned_lamf_ge_two_thirds hS
  obtain ⟨c₁, _, L_gap, hc₁, _, _, hGap⟩ := Terminal.tuned_gap hS
  obtain ⟨C_dec, ε_dec, d_dec, hC_dec, hε_dec, _, hDec⟩ :=
    cSmOp_and_mMultOp_shift_decomp_anyLam ϱ hP hσ m (by omega) 1 zero_lt_one
  obtain ⟨C_R0_1, ε_R0_1, d_R0_1, hCR0_1, hεR0_1, _, hR0_1⟩ :=
    R0Op_hmLeJ_bound_anyLam ϱ hP hσ (m - 1) (by omega) 1 zero_lt_one
  obtain ⟨C_R0_2, ε_R0_2, d_R0_2, hCR0_2, hεR0_2, _, hR0_2⟩ :=
    R0Op_hmLeJ_bound_anyLam ϱ hP hσ m (by omega) 1 zero_lt_one
  obtain ⟨ε_cR0, d_cR0, hε_cR0, _, hContR0⟩ :=
    R0Op_RvOp_continuousOn_anyLam ϱ hP hσ m (by omega) 1 zero_lt_one
  obtain ⟨C_hm1, hChm1_pos, hMulHm1⟩ := hmLeRaw_mul_hm hlo hlt (m := m - 2) (by omega)
  obtain ⟨C_hm2, hChm2_pos, hMulHm2⟩ := hmLeRaw_mul_hm hlo hlt (m := m - 1) (by omega)
  obtain ⟨C_hm3, hChm3_pos, hMulHm3⟩ := hmLeRaw_mul_hm hlo hlt (m := m) (by omega)
  obtain ⟨C_fl1, hCfl1_pos, hFl1⟩ := hmLe_flatL_fullGalSynth_unif ϱ hS (m - 1) (by omega)
  obtain ⟨C_fl2, hCfl2_pos, hFl2⟩ := hmLe_flatL_fullGalSynth_unif ϱ hS m (by omega)
  obtain ⟨ε_all, hε_all_eq⟩ : ∃ x : ℝ,
      x = min (min ε_dec (min ε_R0_1 ε_R0_2)) ε_cR0 := ⟨_, rfl⟩
  have hε_all : 0 < ε_all := by rw [hε_all_eq]; positivity
  obtain ⟨d_all, hd_all_eq⟩ : ∃ x : ℝ,
      x = max (max d_dec (max d_R0_1 d_R0_2)) (max d_cR0 (max (4 * (S.P.hi + 1)) 12)) := ⟨_, rfl⟩
  obtain ⟨L_op, hLop_eq⟩ : ∃ x : ℝ,
      x = max (max (max L_lam L_gap) 2)
        (max (max ((C₀ + 1) / ε_all + 1) (d_all + 1)) (6 / S.lamC + 1)) := ⟨_, rfl⟩
  obtain ⟨M_fac, hMfac_eq⟩ : ∃ x : ℝ, x = C₀ + (C₀ ^ 2 + 3) + 1 := ⟨_, rfl⟩
  have hMfac_pos : 0 < M_fac := by rw [hMfac_eq]; positivity
  obtain ⟨C_fl, hCfl_eq⟩ : ∃ x : ℝ, x = max C_fl1 C_fl2 := ⟨_, rfl⟩
  have hCfl_pos : 0 < C_fl := by rw [hCfl_eq]; positivity
  obtain ⟨C_R0, hCR0_eq⟩ : ∃ x : ℝ, x = max C_R0_1 C_R0_2 * M_fac := ⟨_, rfl⟩
  have hCR0_pos : 0 < C_R0 := by rw [hCR0_eq]; positivity
  obtain ⟨C_hm, hChm_eq⟩ : ∃ x : ℝ, x = max C_hm1 C_hm2 := ⟨_, rfl⟩
  have hChm_pos : 0 < C_hm := by rw [hChm_eq]; positivity
  obtain ⟨M_csm, hMcsm_eq⟩ : ∃ x : ℝ, x = C_dec * M_fac := ⟨_, rfl⟩
  have hMcsm_pos : 0 < M_csm := by rw [hMcsm_eq]; positivity
  obtain ⟨C_op, hCop_eq⟩ : ∃ x : ℝ,
      x = ((m : ℕ) : ℝ) ^ 3 * (C_fl + ((m : ℕ) : ℝ) * (2 : ℝ) ^ m * M_csm + C_hm + C_R0) + 1 := ⟨_, rfl⟩
  refine ⟨C_op, L_op, by rw [hCop_eq]; positivity,
    by rw [hLop_eq]; exact (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro lv lamf q Pv N i rf ε hL _hlv hT hN hi hε0 hε28 hrf K U A hA hU_hm τ hτ
  have hL2 : 2 ≤ lv.L := ((le_max_right _ _).trans (le_max_left _ _)).trans (hLop_eq ▸ hL)
  have hL1 : 1 ≤ lv.L := by linarith
  have hL_pos : 0 < lv.L := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hi2 : 2 ≤ i := by omega
  have hi1 : 1 ≤ i := by omega
  have hlamf_ge : 2 / 3 * S.lamC ≤ lamf := hLam.2
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _) |>.trans (hLop_eq ▸ hL)) hT
  have hgap := hGap lv.L lamf q Pv
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _) |>.trans (hLop_eq ▸ hL)) hT
  have hlamf_le : lamf ≤ S.lamC := by
    have : 0 ≤ c₁ * (lv.L ^ 12)⁻¹ ^ 2 := by positivity
    linarith [hgap.1]
  have hlamf_band : S.lamC / 2 ≤ lamf ∧ lamf ≤ 2 * S.lamC := ⟨by linarith, by linarith⟩
  have hlamf_pos : 0 < lamf := by linarith
  obtain ⟨Z₁, Z₂, hZsp⟩ := hrf.split
  have hL28_ge : max d_all (6 / S.lamC) ≤ lv.L ^ (28 : ℕ) := by
    have h1 : lv.L ≤ lv.L ^ (28 : ℕ) := by simpa using pow_le_pow_right₀ hL1 (show 1 ≤ 28 by omega)
    have h2 : d_all ≤ lv.L := by
      have := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans (hLop_eq ▸ hL)); linarith
    have h3 : 6 / S.lamC ≤ lv.L := by
      have := (le_max_right _ _).trans ((le_max_right _ _).trans (hLop_eq ▸ hL)); linarith
    exact (max_le h2 h3).trans h1
  have hkind_all : KindOK d_all rf.k := by
    cases hk : rf.k with
    | none => trivial
    | some d => have hd := hrf.kind; rw [hk] at hd; exact ((le_max_left _ _).trans hL28_ge).trans (by simpa [KindOK] using hd)
  have hL_pow22 : lv.L ≤ lv.L ^ (22 : ℕ) := by simpa using pow_le_pow_right₀ hL1 (show 1 ≤ 22 by omega)
  have hL_pow28 : lv.L ≤ lv.L ^ (28 : ℕ) := by simpa using pow_le_pow_right₀ hL1 (show 1 ≤ 28 by omega)
  have hδ1_nn : 0 ≤ C₀ / lv.L ^ 22 := by positivity
  have hδ2_nn : 0 ≤ 1 / lv.L ^ 28 := by positivity
  have hδ1_le : C₀ / lv.L ^ 22 ≤ C₀ := div_le_self hC₀ (by linarith)
  have hδ2_le : 1 / lv.L ^ 28 ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hδ_sum_le : C₀ / lv.L ^ 22 + 1 / lv.L ^ 28 ≤ ε_all := by
    have hL_ge_ratio : (C₀ + 1) / ε_all ≤ lv.L := by
      have := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans (hLop_eq ▸ hL)); linarith
    have h1 : C₀ / lv.L ^ 22 ≤ C₀ / lv.L := div_le_div_of_nonneg_left hC₀ hL_pos hL_pow22
    have h2 : 1 / lv.L ^ 28 ≤ 1 / lv.L := div_le_div_of_nonneg_left zero_le_one hL_pos hL_pow28
    have h3 : (C₀ + 1) / lv.L ≤ ε_all := by
      rw [div_le_iff₀ hL_pos]; have := (div_le_iff₀ hε_all).1 hL_ge_ratio; linarith
    have hadd : C₀ / lv.L + 1 / lv.L = (C₀ + 1) / lv.L := by ring
    linarith
  obtain ⟨hZeq, ⟨as, bs, hZ1⟩, hZ1c, hZ2p, hZ2c⟩ := hZsp τ hτ
  obtain ⟨hΦp, bΦ, hΦc, hb_le⟩ := hrf.coef τ hτ
  have hbΦ_nn : 0 ≤ bΦ := (norm_nonneg _).trans (hΦc.2 0 (Nat.zero_le _) (0, 0))
  have hlam_band_τ : S.lamC / 2 ≤ rf.lam τ ∧ rf.lam τ ≤ 2 * S.lamC := by
    have hdiff : |rf.lam τ - lamf| ≤ 1 / lv.L ^ 28 := by linarith [abs_nonneg (rf.Bhat τ)]
    have hinv_le : 1 / lv.L ^ 28 ≤ S.lamC / 6 := by
      have h6 : 6 / S.lamC ≤ lv.L ^ 28 := (le_max_right _ _).trans hL28_ge
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := (div_le_iff₀ hσ).1 h6; linarith
    have hab := abs_le.1 (hdiff.trans hinv_le)
    exact ⟨by linarith [hlamf_ge], by linarith [hlamf_le]⟩
  have hlam_pos : 0 < rf.lam τ := by linarith [hlam_band_τ.1]
  have hopt_le : (match rf.k with | some d => d⁻¹ | none => (0 : ℝ)) ≤ 1 / lv.L ^ 28 := by
    cases hk : rf.k with
    | none => positivity
    | some d => have hd := hrf.kind; rw [hk] at hd; rw [one_div]; exact inv_anti₀ (by positivity) hd
  have hopt_nn : 0 ≤ (match rf.k with | some d => d⁻¹ | none => (0 : ℝ)) := by
    cases hk : rf.k with
    | none => exact le_rfl
    | some d => have hd := hrf.kind; rw [hk] at hd; exact inv_nonneg.2 (lt_of_lt_of_le (by positivity) hd).le
  have hrem_le : C₀ / lv.L ^ 22 + ((C₀ / lv.L ^ 22) ^ 2 + 1 / lv.L ^ 28 +
      (match rf.k with | some d => d⁻¹ | none => (0 : ℝ)) + |rf.lam τ - lamf| + |rf.Bhat τ| + bΦ) ≤ M_fac := by
    have hsq : (C₀ / lv.L ^ 22) ^ 2 ≤ C₀ ^ 2 := pow_le_pow_left₀ hδ1_nn hδ1_le 2
    rw [hMfac_eq]; linarith
  have hk_dec : KindOK d_dec rf.k := by
    cases hk : rf.k with
    | none => trivial
    | some d => have hd := hkind_all; rw [hk, hd_all_eq] at hd; exact ((le_max_left _ _).trans (le_max_left _ _)).trans hd
  have hdec := hDec N rf.k lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (Z₁ τ) (Z₂ τ) as bs
    (C₀ / lv.L ^ 22) (1 / lv.L ^ 28) bΦ hN hN1 hk_dec hlamf_band hlam_band_τ
    hZeq hZ1 hZ1c hZ2p hZ2c hΦp hΦc hδ1_nn hδ2_nn hbΦ_nn
    (hδ_sum_le.trans (by rw [hε_all_eq]; exact (min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨hcongrZ, ⟨_, _, hcsm_per, _, hcsm_cm_raw, _, _⟩, _⟩ := hdec
  have hcsm_cmZ : CmLe S.P (m + 1) (cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ)) M_csm :=
    cmLe_mono hcsm_cm_raw (by rw [hMcsm_eq]; exact mul_le_mul_of_nonneg_left hrem_le hC_dec.le)
  have hcsm_cm_s : CmLe S.P (m + 1) (cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (fun q => Z₁ τ q + Z₂ τ q)) M_csm :=
    cmLe_congr (fun p hp => (hcongrZ p hp.2).1.symm) hcsm_cmZ
  have hAZ_diff : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      DifferentiableAt ℝ (fun x => graphAZ ϱ rf.k S.P (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (x, p.2)) p.1 := fun p hp => by
    have h1d : ContDiffOn ℝ (1 : ℕ) (fun x : ℝ => cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (x, p.2)) univ :=
      (hcsm_cmZ.1.of_le (by exact_mod_cast (show 1 ≤ m + 1 by omega))).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn fun x _ => ⟨trivial, hp⟩
    have hd := (h1d.differentiableOn (by simp) p.1 trivial).differentiableAt Filter.univ_mem
    have hfun : (fun x => graphAZ ϱ rf.k S.P (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (x, p.2)) =
        fun x => (rf.lam τ)⁻¹ * (cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (x, p.2) + lamf * stripU S.P p.2) := by
      funext x; unfold cSmOp; field_simp [hlam_pos.ne']; ring
    rw [hfun]; exact (hd.add (differentiableAt_const _)).const_mul _
  have hf_cd : ContDiffOn ℝ ((i - 1 : ℕ) : WithTop ℕ∞) (fullGalSynth N K i U) (univ ×ˢ S.P.E) :=
    fullGalSynth_contDiffOn hP hi2 U
  have hf_cd1 : ContDiffOn ℝ (1 : ℕ) (fullGalSynth N K i U) (univ ×ˢ S.P.E) :=
    hf_cd.of_le (by exact_mod_cast (show 1 ≤ i - 1 by omega))
  have hf_diff : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → DifferentiableAt ℝ (fun x => fullGalSynth N K i U (x, p.2)) p.1 := fun p hp =>
    ((hf_cd1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x _ => ⟨trivial, hp⟩).differentiableOn
      (by simp) p.1 trivial).differentiableAt Filter.univ_mem
  let G := fun p =>
    linF ϱ rf.k S.P (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (fullGalSynth N K i U) p -
      rf.cr τ p * dxFn (fullGalSynth N K i U) p
  let g_flat := flatL ϱ S.P lamf 0 (fullGalSynth N K i U)
  let g_dx := dxFn (fullGalSynth N K i U)
  let g_csm := fun p => -(cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (fun q => Z₁ τ q + Z₂ τ q) p * g_dx p)
  let g_cr := fun p => -(rf.cr τ p * g_dx p)
  let g_R0 := R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (fullGalSynth N K i U)
  have hG_eq : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → G p = g_flat p + g_csm p + g_cr p + g_R0 p := fun p hp => by
    have hdec_pt := lateRHSFn_decomp_unweighted ϱ hS rf.k lamf rf.lam rf.Bhat rf.Φ rf.Z rf.cr (fun _ _ => 0) τ
      (fullGalSynth N K i U) p (hAZ_diff p hp) (hf_diff p hp)
    have h1 : G p = lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr (fun _ _ => 0) τ (fullGalSynth N K i U) p := by
      dsimp only [G]; unfold lateRHSFn; ring
    rw [h1, hdec_pt, (hcongrZ p hp).1]
    dsimp only [g_flat, g_csm, g_cr, g_R0, g_dx]; ring
  have hg_flat_c : ContinuousOn g_flat (univ ×ˢ S.P.E) :=
    (fullGalSynth_continuousOn hP hi1 _).congr fun p hp => flatL_fullGalSynth ϱ hS hN hi1 hlamf_pos 0 U hp.2
  have hg_dx_c : ContinuousOn g_dx (univ ×ˢ S.P.E) :=
    (fullGalSynth_continuousOn hP hi1 _).congr fun p hp => dxFn_fullGalSynth hlo hi1 U hp.2
  have hg_csm_c : ContinuousOn g_csm (univ ×ˢ S.P.E) := (hcsm_cm_s.1.continuousOn.mul hg_dx_c).neg
  have hg_cr_c : ContinuousOn g_cr (univ ×ˢ S.P.E) := ((hrf.cr_bd τ hτ).c1.continuousOn.mul hg_dx_c).neg
  have hk_cR0 : KindOK d_cR0 rf.k := by
    cases hk : rf.k with
    | none => trivial
    | some d => have hd := hkind_all; rw [hk, hd_all_eq] at hd; exact ((le_max_left _ _).trans (le_max_right _ _)).trans hd
  have hg_R0_c : ContinuousOn g_R0 (univ ×ˢ S.P.E) :=
    (hContR0 hN hN1 hk_cR0 hlamf_band hlam_band_τ hZeq hZ1 hZ1c hZ2p hZ2c hΦp hΦc
      hδ1_nn hδ2_nn hbΦ_nn (hδ_sum_le.trans (by rw [hε_all_eq]; exact min_le_right _ _))
      (fullGalSynth_perX hN U) hf_cd1).1
  have hG_c : ContinuousOn G (univ ×ˢ S.P.E) :=
    (((hg_flat_c.add hg_csm_c).add hg_cr_c).add hg_R0_c).congr fun p hp => hG_eq p hp.2
  have hG_per : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → G (p.1 + 2 * π * (N : ℝ), p.2) = G p :=
    perX_onE_lateRHS ϱ hP hlam_pos hZeq (perX_harm_add_local hZ1 hZ2p) hΦp (hrf.cr_bd τ hτ).per (fullGalSynth_perX hN U)
  have hg_flat_hm : HmLe (N : ℝ) S.P (i - 1) g_flat (C_fl * A) := by
    rcases hi with rfl | rfl
    · exact hmLeRaw_mono_bound (by positivity) (mul_le_mul_of_nonneg_right (by rw [hCfl_eq]; exact le_max_left _ _) hA)
        (hFl1 U hN hlamf_pos hlamf_band.2 hA hU_hm)
    · exact hmLeRaw_mono_bound (by positivity) (mul_le_mul_of_nonneg_right (by rw [hCfl_eq]; exact le_max_right _ _) hA)
        (hFl2 U hN hlamf_pos hlamf_band.2 hA hU_hm)
  have hg_dx_hm : HmLe (N : ℝ) S.P (i - 1) g_dx A := by
    have hU_hm' : HmLeRaw (N : ℝ) S.P.lo S.P.hi (i - 1 + 1) (fullGalSynth N K i U) A := by
      have hEq : i - 1 + 1 = i := by omega
      rw [hEq]; exact hU_hm
    have h1 := hmLeRaw_dxRaw hNpos hlo hlt (m := i - 1) (fullGalSynth_perX hN U) hf_cd1 hU_hm'
    exact hmLe_congr_onE hP (fun _ _ => rfl) h1
  have hg_dx_int : IntegrableOn g_dx (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume :=
    ((hg_dx_c.mono (Set.prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE (hi := S.P.hi) hlo))).mono_set
      (Set.prod_mono Ioc_subset_Icc_self subset_rfl)
  have hg_csm_hm : HmLe (N : ℝ) S.P (i - 1) g_csm ((((m : ℕ) : ℝ) * (2 : ℝ) ^ m * M_csm) * A) := by
    have hcsm_i : CmLe S.P (i - 1) (cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (fun q => Z₁ τ q + Z₂ τ q)) M_csm :=
      cmLe_of_le (by omega) hcsm_cm_s
    have hmul := hmLeRaw_mul_cm hN1 hlo hlt hMcsm_pos.le hA hcsm_per hcsm_i.1 hcsm_i.2 hg_dx_int hg_dx_hm
    have hneg : HmLe (N : ℝ) S.P (i - 1) g_csm ((((i - 1) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (i - 1) * M_csm * A) := by
      have hsm := hmLeRaw_smul (-1 : ℝ) (by positivity) hmul
      rw [abs_neg, abs_one, one_mul] at hsm
      exact hmLe_congr_onE hP (fun q _ => by dsimp only [g_csm]; ring) hsm
    refine hmLeRaw_mono_bound (by positivity) ?_ hneg
    have hi_le_m : (((i - 1) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show i - 1 + 1 ≤ m by omega)
    have hpow_le : (2 : ℝ) ^ (i - 1) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : (((i - 1) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (i - 1) ≤ (m : ℝ) * (2 : ℝ) ^ m :=
      mul_le_mul hi_le_m hpow_le (by positivity) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hMcsm_pos.le) hA
  have hg_cr_hm : HmLe (N : ℝ) S.P (i - 1) g_cr (C_hm * A) := by
    have hcr_i : HmLe (N : ℝ) S.P (i - 1) (rf.cr τ) ε := hmLeRaw_mono_order (by omega) (hrf.cr_bd τ hτ).bound
    have hdx_per : PerX (N : ℝ) g_dx := fun r => by
      dsimp only [g_dx]; unfold dxFn
      have htr := deriv_comp_add_const (f := fun x => fullGalSynth N K i U (x, r.2)) (2 * π * (N : ℝ)) r.1
      have hfun : (fun x => fullGalSynth N K i U (x + 2 * π * (N : ℝ), r.2)) =
          fun x => fullGalSynth N K i U (x, r.2) := funext fun x => fullGalSynth_perX hN U (x, r.2)
      rw [hfun] at htr; exact htr.symm
    have hmul_raw : HmLe (N : ℝ) S.P (i - 1) (fun q => rf.cr τ q * g_dx q) (C_hm * ε * A) := by
      rcases hi with rfl | rfl
      · have h1 := hMulHm1 N hN (rf.cr τ) g_dx ε A hε0 hA
          (hrf.cr_bd τ hτ).per (hrf.cr_bd τ hτ).c1.continuousOn hcr_i hdx_per hg_dx_c hg_dx_hm
        exact hmLeRaw_mono_bound (by positivity) (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by rw [hChm_eq]; exact le_max_left _ _) hε0) hA) h1
      · have h1 := hMulHm2 N hN (rf.cr τ) g_dx ε A hε0 hA
          (hrf.cr_bd τ hτ).per (hrf.cr_bd τ hτ).c1.continuousOn hcr_i hdx_per hg_dx_c hg_dx_hm
        exact hmLeRaw_mono_bound (by positivity) (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by rw [hChm_eq]; exact le_max_right _ _) hε0) hA) h1
    have hneg : HmLe (N : ℝ) S.P (i - 1) g_cr (C_hm * ε * A) := by
      have hsm := hmLeRaw_smul (-1 : ℝ) (by positivity) hmul_raw
      rw [abs_neg, abs_one, one_mul] at hsm
      exact hmLe_congr_onE hP (fun q _ => by dsimp only [g_cr]; ring) hsm
    refine hmLeRaw_mono_bound (by positivity) ?_ hneg
    calc C_hm * ε * A ≤ C_hm * 1 * A :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hε28.trans hδ2_le) hChm_pos.le) hA
      _ = C_hm * A := by ring
  have hg_R0_hm : HmLe (N : ℝ) S.P (i - 1) g_R0 (C_R0 * A) := by
    have hZ1c' : CmLe S.P (i + 2) (Z₁ τ) (C₀ / lv.L ^ 22) := cmLe_of_le (by omega) hZ1c
    have hZ2c' : CmLe S.P (i + 2) (Z₂ τ) (1 / lv.L ^ 28) := cmLe_of_le (by omega) hZ2c
    have hΦc' : FieldCmLe (i + 2) (rf.Φ τ) bΦ :=
      ⟨hΦc.1.of_le (Nat.cast_le.2 (by omega)), fun j hj q => hΦc.2 j (by omega) q⟩
    have hR0_i : HmLe (N : ℝ) S.P i g_R0 (C_R0 * A) := by
      let dInv : ℝ := match rf.k with | some d => d⁻¹ | none => 0
      have hdInv_nn : 0 ≤ dInv := by
        dsimp only [dInv]; cases hk : rf.k with
        | none => exact le_rfl
        | some d =>
          have hd := hrf.kind; rw [hk] at hd
          have hL28_pos : 0 < lv.L ^ 28 := by positivity
          exact inv_nonneg.2 (le_trans hL28_pos.le hd)
      have hrem_nn : 0 ≤ C₀ / lv.L ^ 22 + ((C₀ / lv.L ^ 22) ^ 2 + 1 / lv.L ^ 28 + dInv +
          |rf.lam τ - lamf| + |rf.Bhat τ| + bΦ) := by
        have h1 : 0 ≤ C₀ / lv.L ^ 22 := by positivity
        have h2 : 0 ≤ (C₀ / lv.L ^ 22) ^ 2 := sq_nonneg _
        have h3 : 0 ≤ 1 / lv.L ^ 28 := by positivity
        linarith [abs_nonneg (rf.lam τ - lamf), abs_nonneg (rf.Bhat τ), hbΦ_nn, hdInv_nn]
      rcases hi with rfl | hi_m
      · have hk1 : KindOK d_R0_1 rf.k := by
          cases hk : rf.k with
          | none => trivial
          | some d => have hd := hkind_all; rw [hk, hd_all_eq] at hd; exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hd
        have h1 := hR0_1 (Bhat := rf.Bhat τ) (J := m - 1) hN hN1 hk1 hlamf_band hlam_band_τ hZeq hZ1 hZ1c' hZ2p hZ2c' hΦp hΦc'
          hδ1_nn hδ2_nn hbΦ_nn (hδ_sum_le.trans (by rw [hε_all_eq]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
          (fullGalSynth_perX hN U) hf_cd hA le_rfl hU_hm
        have h1_hm : HmLe (N : ℝ) S.P (m - 1) g_R0 (C_R0_1 * (C₀ / lv.L ^ 22 + ((C₀ / lv.L ^ 22) ^ 2 +
            1 / lv.L ^ 28 + dInv + |rf.lam τ - lamf| + |rf.Bhat τ| + bΦ)) * A) := h1
        refine hmLeRaw_mono_bound (mul_nonneg (mul_nonneg hCR0_1.le hrem_nn) hA) ?_ h1_hm
        rw [hCR0_eq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _) hrem_le hrem_nn (le_trans hCR0_1.le (le_max_left _ _))) hA
      · have hk2 : KindOK d_R0_2 rf.k := by
          cases hk : rf.k with
          | none => trivial
          | some d => have hd := hkind_all; rw [hk, hd_all_eq] at hd; exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hd
        have hf_cd_m : ContDiffOn ℝ ((m - 1 : ℕ) : WithTop ℕ∞) (fullGalSynth N K i U) (univ ×ˢ S.P.E) :=
          hf_cd.of_le (Nat.cast_le.2 (by omega))
        have hU_hm_m : HmLe (N : ℝ) S.P m (fullGalSynth N K i U) A :=
          hmLeRaw_mono_order hi_m.ge hU_hm
        have h1 := hR0_2 (Bhat := rf.Bhat τ) (J := m) hN hN1 hk2 hlamf_band hlam_band_τ hZeq hZ1 hZ1c hZ2p hZ2c hΦp hΦc
          hδ1_nn hδ2_nn hbΦ_nn (hδ_sum_le.trans (by rw [hε_all_eq]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
          (fullGalSynth_perX hN U) hf_cd_m hA le_rfl hU_hm_m
        have h1_hm : HmLe (N : ℝ) S.P m g_R0 (C_R0_2 * (C₀ / lv.L ^ 22 + ((C₀ / lv.L ^ 22) ^ 2 +
            1 / lv.L ^ 28 + dInv + |rf.lam τ - lamf| + |rf.Bhat τ| + bΦ)) * A) := h1
        have h1' := hmLeRaw_mono_order hi_m.le h1_hm
        refine hmLeRaw_mono_bound (mul_nonneg (mul_nonneg hCR0_2.le hrem_nn) hA) ?_ h1'
        rw [hCR0_eq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _) hrem_le hrem_nn (le_trans hCR0_2.le (le_max_right _ _))) hA
    exact hmLeRaw_mono_order (Nat.sub_le i 1) hR0_i
  have hsum1 := hmLe_add_cont hP (mul_nonneg hCfl_pos.le hA) (by positivity) hg_flat_c hg_csm_c hg_flat_hm hg_csm_hm
  have hsum2 := hmLe_add_cont hP (by positivity) (mul_nonneg hChm_pos.le hA) (hg_flat_c.add hg_csm_c) hg_cr_c hsum1 hg_cr_hm
  have hsum3 := hmLe_add_cont hP (by positivity) (mul_nonneg hCR0_pos.le hA) ((hg_flat_c.add hg_csm_c).add hg_cr_c) hg_R0_c hsum2 hg_R0_hm
  have hG_hm_raw := hmLe_congr_onE hP (fun p hp => (hG_eq p hp).symm) hsum3
  have hG_hm : HmLe (N : ℝ) S.P (i - 1) G (C_op * A) := by
    refine hmLeRaw_mono_bound (by positivity) ?_ hG_hm_raw
    have hi1_le : (((i - 1) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show i - 1 + 1 ≤ m by omega)
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hm_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm_ge1
    have hstep1 : (((i - 1) + 1 : ℕ) : ℝ) * (C_fl * A + (m : ℝ) * 2 ^ m * M_csm * A) ≤
        (m : ℝ) * (C_fl * A + (m : ℝ) * 2 ^ m * M_csm * A) :=
      mul_le_mul_of_nonneg_right hi1_le (by positivity)
    have hstep2 : (((i - 1) + 1 : ℕ) : ℝ) * ((((i - 1) + 1 : ℕ) : ℝ) *
          (C_fl * A + (m : ℝ) * 2 ^ m * M_csm * A) + C_hm * A) ≤
        (m : ℝ) * ((m : ℝ) * (C_fl * A + (m : ℝ) * 2 ^ m * M_csm * A) + (m : ℝ) * (C_hm * A)) :=
      mul_le_mul hi1_le (add_le_add hstep1 (le_mul_of_one_le_left (mul_nonneg hChm_pos.le hA) hm_ge1))
        (by positivity) (Nat.cast_nonneg _)
    have hstep3 : (((i - 1) + 1 : ℕ) : ℝ) * ((((i - 1) + 1 : ℕ) : ℝ) * ((((i - 1) + 1 : ℕ) : ℝ) *
          (C_fl * A + (m : ℝ) * 2 ^ m * M_csm * A) + C_hm * A) + C_R0 * A) ≤
        (m : ℝ) * ((m : ℝ) * ((m : ℝ) * (C_fl * A + (m : ℝ) * 2 ^ m * M_csm * A) + (m : ℝ) * (C_hm * A)) +
          (m : ℝ) ^ 2 * (C_R0 * A)) :=
      mul_le_mul hi1_le (add_le_add hstep2 (le_mul_of_one_le_left (mul_nonneg hCR0_pos.le hA) hm_sq))
        (by positivity) (Nat.cast_nonneg _)
    have h1 : (((i - 1) + 1 : ℕ) : ℝ) * ((((i - 1) + 1 : ℕ) : ℝ) * ((((i - 1) + 1 : ℕ) : ℝ) *
          (C_fl * A + (m : ℝ) * 2 ^ m * M_csm * A) + C_hm * A) + C_R0 * A) ≤
        (m : ℝ) ^ 3 * (C_fl + (m : ℝ) * 2 ^ m * M_csm + C_hm + C_R0) * A :=
      hstep3.trans_eq (by ring)
    exact h1.trans (mul_le_mul_of_nonneg_right (by rw [hCop_eq]; linarith) hA)
  -- Also `K`-dependent `HmLe i` bound (so `fullGalProj` at order `i` extracts the exact Fourier modes!):
  have hG_hm_i : ∃ A_K : ℝ, 0 ≤ A_K ∧ HmLe (N : ℝ) S.P i G A_K := by
    obtain ⟨C_synK, hCsynK_pos, hSynK⟩ := exists_fullGalSynth_hmLe_bound hP (N := N) (K := K) (r := i) hN hi1
    have hfl_i : HmLe (N : ℝ) S.P i g_flat (C_synK * ‖fullGalFlatOp hS N K i hN hlamf_pos 0 U‖) :=
      hmLe_congr_onE hP (fun q hq => (flatL_fullGalSynth ϱ hS hN hi1 hlamf_pos 0 U hq).symm)
        (hSynK (fullGalFlatOp hS N K i hN hlamf_pos 0 U))
    have hdx_i : HmLe (N : ℝ) S.P i g_dx (C_synK * ‖fullGalDxCLM N K i U‖) :=
      hmLe_congr_onE hP (fun q hq => (dxFn_fullGalSynth hlo hi1 U (by rwa [← profile_E_eq_symE S.P])).symm)
        (hSynK (fullGalDxCLM N K i U))
    have hcsm_i_cm : CmLe S.P i (cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (fun q => Z₁ τ q + Z₂ τ q)) M_csm :=
      cmLe_of_le (by omega) hcsm_cm_s
    have hcsm_i_raw := hmLeRaw_mul_cm hN1 hlo hlt hMcsm_pos.le (mul_nonneg hCsynK_pos.le (norm_nonneg _))
      hcsm_per hcsm_i_cm.1 hcsm_i_cm.2 hg_dx_int hdx_i
    have hcsm_i : HmLe (N : ℝ) S.P i g_csm (((i + 1 : ℕ) : ℝ) * (2 : ℝ) ^ i * M_csm * (C_synK * ‖fullGalDxCLM N K i U‖)) := by
      have hsm := hmLeRaw_smul (-1 : ℝ) (by positivity) hcsm_i_raw
      rw [abs_neg, abs_one, one_mul] at hsm
      exact hmLe_congr_onE hP (fun q _ => by dsimp only [g_csm]; ring) hsm
    have hcr_i_bd : HmLe (N : ℝ) S.P i (rf.cr τ) ε := hmLeRaw_mono_order (by omega) (hrf.cr_bd τ hτ).bound
    have hdx_per : PerX (N : ℝ) g_dx := fun r => by
      dsimp only [g_dx]; unfold dxFn
      have htr := deriv_comp_add_const (f := fun x => fullGalSynth N K i U (x, r.2)) (2 * π * (N : ℝ)) r.1
      have hfun : (fun x => fullGalSynth N K i U (x + 2 * π * (N : ℝ), r.2)) =
          fun x => fullGalSynth N K i U (x, r.2) := funext fun x => fullGalSynth_perX hN U (x, r.2)
      rw [hfun] at htr; exact htr.symm
    obtain ⟨B_cr, hBcr_nn, hcr_i⟩ : ∃ B_cr : ℝ, 0 ≤ B_cr ∧ HmLe (N : ℝ) S.P i g_cr B_cr := by
      rcases hi with rfl | hi_m
      · have hmul := hMulHm2 N hN (rf.cr τ) g_dx ε (C_synK * ‖fullGalDxCLM N K (m - 1) U‖) hε0 (by positivity)
          (hrf.cr_bd τ hτ).per (hrf.cr_bd τ hτ).c1.continuousOn hcr_i_bd hdx_per hg_dx_c hdx_i
        have hsm := hmLeRaw_smul (-1 : ℝ) (by positivity) hmul
        rw [abs_neg, abs_one, one_mul] at hsm
        exact ⟨_, by positivity, hmLe_congr_onE hP (fun q _ => by dsimp only [g_cr]; ring) hsm⟩
      · have hcr_m : HmLe (N : ℝ) S.P m (rf.cr τ) ε := (hrf.cr_bd τ hτ).bound
        have hdx_m : HmLe (N : ℝ) S.P m g_dx (C_synK * ‖fullGalDxCLM N K i U‖) := hmLeRaw_mono_order hi_m.ge hdx_i
        have hmul := hMulHm3 N hN (rf.cr τ) g_dx ε (C_synK * ‖fullGalDxCLM N K i U‖) hε0 (by positivity)
          (hrf.cr_bd τ hτ).per (hrf.cr_bd τ hτ).c1.continuousOn hcr_m hdx_per hg_dx_c hdx_m
        have hsm := hmLeRaw_smul (-1 : ℝ) (by positivity) (hmLeRaw_mono_order hi_m.le hmul)
        rw [abs_neg, abs_one, one_mul] at hsm
        exact ⟨_, by positivity, hmLe_congr_onE hP (fun q _ => by dsimp only [g_cr]; ring) hsm⟩
    have hR0_i_bd : HmLe (N : ℝ) S.P i g_R0 (C_R0 * A) := by
      -- Reuse `hR0_i`? Extract it cleanly via `hmLe_add_cont`:
      let dInv : ℝ := match rf.k with | some d => d⁻¹ | none => 0
      have hdInv_nn : 0 ≤ dInv := by
        dsimp only [dInv]; cases hk : rf.k with
        | none => exact le_rfl
        | some d =>
          have hd := hrf.kind; rw [hk] at hd
          exact inv_nonneg.2 (le_trans (by positivity : (0 : ℝ) ≤ lv.L ^ 28) hd)
      have hrem_nn : 0 ≤ C₀ / lv.L ^ 22 + ((C₀ / lv.L ^ 22) ^ 2 + 1 / lv.L ^ 28 + dInv +
          |rf.lam τ - lamf| + |rf.Bhat τ| + bΦ) := by
        have h1 : 0 ≤ C₀ / lv.L ^ 22 := by positivity
        have h2 : 0 ≤ (C₀ / lv.L ^ 22) ^ 2 := sq_nonneg _
        have h3 : 0 ≤ 1 / lv.L ^ 28 := by positivity
        linarith [abs_nonneg (rf.lam τ - lamf), abs_nonneg (rf.Bhat τ), hbΦ_nn, hdInv_nn]
      have hZ1c' : CmLe S.P (i + 2) (Z₁ τ) (C₀ / lv.L ^ 22) := cmLe_of_le (by omega) hZ1c
      have hZ2c' : CmLe S.P (i + 2) (Z₂ τ) (1 / lv.L ^ 28) := cmLe_of_le (by omega) hZ2c
      have hΦc' : FieldCmLe (i + 2) (rf.Φ τ) bΦ :=
        ⟨hΦc.1.of_le (Nat.cast_le.2 (by omega)), fun j hj q => hΦc.2 j (by omega) q⟩
      rcases hi with rfl | hi_m
      · have hk1 : KindOK d_R0_1 rf.k := by
          cases hk : rf.k with
          | none => trivial
          | some d => have hd := hkind_all; rw [hk, hd_all_eq] at hd; exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hd
        have h1 : HmLe (N : ℝ) S.P (m - 1) g_R0 (C_R0_1 * (C₀ / lv.L ^ 22 + ((C₀ / lv.L ^ 22) ^ 2 +
            1 / lv.L ^ 28 + dInv + |rf.lam τ - lamf| + |rf.Bhat τ| + bΦ)) * A) :=
          hR0_1 (Bhat := rf.Bhat τ) (J := m - 1) hN hN1 hk1 hlamf_band hlam_band_τ hZeq hZ1 hZ1c' hZ2p hZ2c' hΦp hΦc'
            hδ1_nn hδ2_nn hbΦ_nn (hδ_sum_le.trans (by rw [hε_all_eq]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
            (fullGalSynth_perX hN U) hf_cd hA le_rfl hU_hm
        refine hmLeRaw_mono_bound (mul_nonneg (mul_nonneg hCR0_1.le hrem_nn) hA) ?_ h1
        rw [hCR0_eq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _) hrem_le hrem_nn (le_trans hCR0_1.le (le_max_left _ _))) hA
      · have hk2 : KindOK d_R0_2 rf.k := by
          cases hk : rf.k with
          | none => trivial
          | some d => have hd := hkind_all; rw [hk, hd_all_eq] at hd; exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hd
        have h1 : HmLe (N : ℝ) S.P m g_R0 (C_R0_2 * (C₀ / lv.L ^ 22 + ((C₀ / lv.L ^ 22) ^ 2 +
            1 / lv.L ^ 28 + dInv + |rf.lam τ - lamf| + |rf.Bhat τ| + bΦ)) * A) :=
          hR0_2 (Bhat := rf.Bhat τ) (J := m) hN hN1 hk2 hlamf_band hlam_band_τ hZeq hZ1 hZ1c hZ2p hZ2c hΦp hΦc
            hδ1_nn hδ2_nn hbΦ_nn (hδ_sum_le.trans (by rw [hε_all_eq]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
            (fullGalSynth_perX hN U) (hf_cd.of_le (Nat.cast_le.2 (by omega))) hA le_rfl (hmLeRaw_mono_order hi_m.ge hU_hm)
        refine hmLeRaw_mono_bound (mul_nonneg (mul_nonneg hCR0_2.le hrem_nn) hA) ?_ (hmLeRaw_mono_order hi_m.le h1)
        rw [hCR0_eq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _) hrem_le hrem_nn (le_trans hCR0_2.le (le_max_right _ _))) hA
    have hs1 := hmLe_add_cont hP (by positivity) (by positivity) hg_flat_c hg_csm_c hfl_i hcsm_i
    have hs2 := hmLe_add_cont hP (by positivity) hBcr_nn (hg_flat_c.add hg_csm_c) hg_cr_c hs1 hcr_i
    have hs3 := hmLe_add_cont hP (by positivity) (mul_nonneg hCR0_pos.le hA) ((hg_flat_c.add hg_csm_c).add hg_cr_c) hg_R0_c hs2 hR0_i_bd
    exact ⟨_, by positivity, hmLe_congr_onE hP (fun p hp => (hG_eq p hp).symm) hs3⟩
  exact ⟨hG_c, hG_per, hG_hm, hG_hm_i⟩

/-- Exact pointwise linearity of `lateRHSFn` in `f` on `univ ×ˢ S.P.E`. -/
private lemma lateRHSFn_sub_eq (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (m : ℕ) (hm : 8 ≤ m) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ L_lin : ℝ, 2 ≤ L_lin ∧
      ∀ {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {N : ℕ} {rf : LateRefData} {ε : ℝ}
        {F : ℝ → ℝ × ℝ → ℝ} {f₁ f₂ : ℝ × ℝ → ℝ},
        L_lin ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv →
        1 ≤ N → 0 ≤ ε → ε ≤ 1 / lv.L ^ 28 →
        rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ ε →
        PerX (N : ℝ) f₁ → ContDiffOn ℝ (1 : ℕ) f₁ (univ ×ˢ S.P.E) →
        PerX (N : ℝ) f₂ → ContDiffOn ℝ (1 : ℕ) f₂ (univ ×ˢ S.P.E) →
        ∀ τ ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
          lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ f₁ p -
            lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ f₂ p =
          lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr (fun _ _ => 0) τ (fun r => f₁ r - f₂ r) p := by
  have hP := hS.strip
  have hσ : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨L_lam, hLam⟩ := tuned_lamf_ge_two_thirds hS
  obtain ⟨c₁, _, L_gap, hc₁, _, _, hGap⟩ := Terminal.tuned_gap hS
  obtain ⟨_, ε_dec, d_dec, _, hε_dec, _, hDec⟩ :=
    cSmOp_and_mMultOp_shift_decomp_anyLam ϱ hP hσ m (by omega) 1 zero_lt_one
  obtain ⟨ε_lin, hε_lin, hDxT_lin⟩ := dxT_add_smul_anyLam ϱ hP hσ
  have hp_cd : ContDiff ℝ ∞ S.P.p := profileP_contDiff hP
  let ε_all : ℝ := min ε_dec ε_lin
  have hε_all : 0 < ε_all := lt_min hε_dec hε_lin
  let d_all : ℝ := max d_dec (max (4 * (S.P.hi + 1)) 12)
  let L_lin : ℝ := max (max (max L_lam L_gap) 2)
    (max (max ((C₀ + 1) / ε_all + 1) (d_all + 1)) (6 / S.lamC + 1))
  refine ⟨L_lin, (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro lv lamf q Pv N rf ε F f₁ f₂ hL _hlv hT hN _hε0 _hε28 hrf hf1_per hf1_cd hf2_per hf2_cd τ hτ p hp
  have hL2 : 2 ≤ lv.L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL1 : 1 ≤ lv.L := by linarith
  have hL_pos : 0 < lv.L := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlamf_ge : 2 / 3 * S.lamC ≤ lamf := hLam.2
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _) |>.trans hL) hT
  have hgap := hGap lv.L lamf q Pv
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _) |>.trans hL) hT
  have hlamf_le : lamf ≤ S.lamC := by
    have hnn : 0 ≤ c₁ * (lv.L ^ 12)⁻¹ ^ 2 := by positivity
    linarith [hgap.1]
  have hlamf_band : S.lamC / 2 ≤ lamf ∧ lamf ≤ 2 * S.lamC := ⟨by linarith, by linarith⟩
  obtain ⟨Z₁, Z₂, hZsp⟩ := hrf.split
  obtain ⟨hZeq, ⟨as, bs, hZ1⟩, hZ1c, hZ2p, hZ2c⟩ := hZsp τ hτ
  obtain ⟨hΦp, bΦ, hΦc, hb_le⟩ := hrf.coef τ hτ
  have hbΦ_nn : 0 ≤ bΦ := (norm_nonneg _).trans (hΦc.2 0 (Nat.zero_le _) (0, 0))
  have hL28_ge : max d_all (6 / S.lamC) ≤ lv.L ^ (28 : ℕ) := by
    have h1 : lv.L ≤ lv.L ^ (28 : ℕ) := by simpa using pow_le_pow_right₀ hL1 (show 1 ≤ 28 by omega)
    have h2 : d_all ≤ lv.L := by
      have := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL); linarith
    have h3 : 6 / S.lamC ≤ lv.L := by
      have := (le_max_right _ _).trans ((le_max_right _ _).trans hL); linarith
    exact (max_le h2 h3).trans h1
  have hkind_all : KindOK d_all rf.k := by
    cases hk : rf.k with
    | none => trivial
    | some d => have hd := hrf.kind; rw [hk] at hd; exact ((le_max_left _ _).trans hL28_ge).trans (by simpa [KindOK] using hd)
  have hL_pow22 : lv.L ≤ lv.L ^ (22 : ℕ) := by simpa using pow_le_pow_right₀ hL1 (show 1 ≤ 22 by omega)
  have hL_pow28 : lv.L ≤ lv.L ^ (28 : ℕ) := by simpa using pow_le_pow_right₀ hL1 (show 1 ≤ 28 by omega)
  have hδ1_nn : 0 ≤ C₀ / lv.L ^ 22 := by positivity
  have hδ2_nn : 0 ≤ 1 / lv.L ^ 28 := by positivity
  have hδ_sum_le : C₀ / lv.L ^ 22 + 1 / lv.L ^ 28 ≤ ε_all := by
    have hL_ge_ratio : (C₀ + 1) / ε_all ≤ lv.L := by
      have := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL); linarith
    have h1 : C₀ / lv.L ^ 22 ≤ C₀ / lv.L := div_le_div_of_nonneg_left hC₀ hL_pos hL_pow22
    have h2 : 1 / lv.L ^ 28 ≤ 1 / lv.L := div_le_div_of_nonneg_left zero_le_one hL_pos hL_pow28
    have h3 : (C₀ + 1) / lv.L ≤ ε_all := by
      rw [div_le_iff₀ hL_pos]; have := (div_le_iff₀ hε_all).1 hL_ge_ratio; linarith
    have hadd : C₀ / lv.L + 1 / lv.L = (C₀ + 1) / lv.L := by ring
    linarith
  have hlam_band_τ : S.lamC / 2 ≤ rf.lam τ ∧ rf.lam τ ≤ 2 * S.lamC := by
    have hdiff : |rf.lam τ - lamf| ≤ 1 / lv.L ^ 28 := by linarith [abs_nonneg (rf.Bhat τ)]
    have hinv_le : 1 / lv.L ^ 28 ≤ S.lamC / 6 := by
      have h6 : 6 / S.lamC ≤ lv.L ^ 28 := (le_max_right _ _).trans hL28_ge
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := (div_le_iff₀ hσ).1 h6; linarith
    have hab := abs_le.1 (hdiff.trans hinv_le)
    exact ⟨by linarith [hlamf_ge], by linarith [hlamf_le]⟩
  have hlam_pos : 0 < rf.lam τ := by linarith [hlam_band_τ.1]
  have hZs_per : PerX (N : ℝ) (fun q => Z₁ τ q + Z₂ τ q) := perX_harm_add_local hZ1 hZ2p
  have hZs_cm2 : CmLe S.P 2 (fun q => Z₁ τ q + Z₂ τ q) (C₀ / lv.L ^ 22 + 1 / lv.L ^ 28) :=
    cmLe_of_le (by omega) (cmLe_add hP hZ1c hZ2c)
  have hk_lin : KindOK (max (4 * (S.P.hi + 1)) 12) rf.k := by
    cases hk : rf.k with
    | none => trivial
    | some d => have hd := hkind_all; rw [hk] at hd; exact (le_max_right _ _).trans hd
  have hlin_dxT := hDxT_lin (t := (-1 : ℝ)) (Zs := fun q => Z₁ τ q + Z₂ τ q)
    (q₁ := fun r => S.P.p r.2 * f₁ r) (q₂ := fun r => S.P.p r.2 * f₂ r)
    hN hk_lin hlam_band_τ hZeq hZs_per (add_nonneg hδ1_nn hδ2_nn) (hδ_sum_le.trans (min_le_right _ _))
    hZs_cm2 (fun r => by simp [hf1_per r]) (((hp_cd.of_le (by simp)).comp contDiff_snd).contDiffOn.mul hf1_cd)
    (fun r => by simp [hf2_per r]) (((hp_cd.of_le (by simp)).comp contDiff_snd).contDiffOn.mul hf2_cd) p hp
  have hsub_q : (fun r => S.P.p r.2 * f₁ r + (-1 : ℝ) * (S.P.p r.2 * f₂ r)) =
      fun r => S.P.p r.2 * (f₁ r - f₂ r) := funext fun r => by ring
  rw [hsub_q] at hlin_dxT
  have hk_dec : KindOK d_dec rf.k := by
    cases hk : rf.k with
    | none => trivial
    | some d => have hd := hkind_all; rw [hk] at hd; exact (le_max_left _ _).trans hd
  have hdec := hDec N rf.k lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (Z₁ τ) (Z₂ τ) as bs
    (C₀ / lv.L ^ 22) (1 / lv.L ^ 28) bΦ hN hN1 hk_dec hlamf_band hlam_band_τ
    hZeq hZ1 hZ1c hZ2p hZ2c hΦp hΦc hδ1_nn hδ2_nn hbΦ_nn (hδ_sum_le.trans (min_le_left _ _))
  obtain ⟨_, ⟨_, _, _, _, hcsm_cm_raw, _, _⟩, _⟩ := hdec
  have hAZ_diff : DifferentiableAt ℝ (fun x => graphAZ ϱ rf.k S.P (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (x, p.2)) p.1 := by
    have h1d : ContDiffOn ℝ (1 : ℕ) (fun x : ℝ => cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (x, p.2)) univ :=
      (hcsm_cm_raw.1.of_le (by exact_mod_cast (show 1 ≤ m + 1 by omega))).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn fun x _ => ⟨trivial, hp⟩
    have hd := (h1d.differentiableOn (by simp) p.1 trivial).differentiableAt Filter.univ_mem
    have hfun : (fun x => graphAZ ϱ rf.k S.P (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (x, p.2)) =
        fun x => (rf.lam τ)⁻¹ * (cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (x, p.2) + lamf * stripU S.P p.2) := by
      funext x; unfold cSmOp; field_simp [hlam_pos.ne']; ring
    rw [hfun]; exact (hd.add (differentiableAt_const _)).const_mul _
  have hf1_d : DifferentiableAt ℝ (fun x => f₁ (x, p.2)) p.1 :=
    ((hf1_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x _ => ⟨trivial, hp⟩).differentiableOn
      (by simp) p.1 trivial).differentiableAt Filter.univ_mem
  have hf2_d : DifferentiableAt ℝ (fun x => f₂ (x, p.2)) p.1 :=
    ((hf2_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x _ => ⟨trivial, hp⟩).differentiableOn
      (by simp) p.1 trivial).differentiableAt Filter.univ_mem
  unfold lateRHSFn linF divΦ dxFn
  dsimp only
  have hsub_az : (fun x => graphAZ ϱ rf.k S.P (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (x, p.2) * (f₁ (x, p.2) - f₂ (x, p.2))) =
      fun x => graphAZ ϱ rf.k S.P (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (x, p.2) * f₁ (x, p.2) -
        graphAZ ϱ rf.k S.P (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (x, p.2) * f₂ (x, p.2) := funext fun x => by ring
  rw [hsub_az, deriv_fun_sub (hAZ_diff.fun_mul hf1_d) (hAZ_diff.fun_mul hf2_d), deriv_fun_sub hf1_d hf2_d, hlin_dxT]
  ring

/-! ### Part 4: Self-Contained Arzelà–Ascoli and Finite-Dimensional `(α, β)` Compactness -/

/-- **Self-contained Arzelà–Ascoli subsequence theorem** on any nonempty compact subset `D` of a
separable metric space (here `ℝ × (ℝ × ℝ)`), via Tychonoff (`isCompact_univ_pi`) on a countable
dense subset of `D`: any uniformly bounded, uniformly `L`-Lipschitz sequence `g : ℕ → _ → ℝ`
has a strictly increasing subsequence converging uniformly on `D` to a continuous limit `g_lim`. -/
private lemma arzela_ascoli_lipschitz {D : Set (ℝ × (ℝ × ℝ))} (hD : IsCompact D) (hDne : D.Nonempty)
    {M L : ℝ} (_hM : 0 ≤ M) (hL : 0 ≤ L)
    (g : ℕ → (ℝ × (ℝ × ℝ)) → ℝ)
    (hbd : ∀ k, ∀ x ∈ D, |g k x| ≤ M)
    (hlip : ∀ k, ∀ x ∈ D, ∀ y ∈ D, |g k x - g k y| ≤ L * dist x y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g_lim : (ℝ × (ℝ × ℝ)) → ℝ,
      ContinuousOn g_lim D ∧
      (∀ x ∈ D, |g_lim x| ≤ M) ∧
      (∀ ε > 0, ∃ k₀, ∀ k ≥ k₀, ∀ x ∈ D, |g (φ k) x - g_lim x| ≤ ε) := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD
  have : Nonempty D := hDne.to_subtype
  -- Obtain a countable dense sequence `e : ℕ → D`:
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (D : Type)
  have hSne : S.Nonempty := hSd.nonempty
  obtain ⟨e, he_range⟩ := hSc.exists_eq_range hSne
  -- Tychonoff compactness of `ℕ → [-M, M]` gives a subsequence converging at every `e j`!
  let box : Set (ℕ → ℝ) := Set.pi univ fun _ : ℕ => Icc (-M) M
  have hbox_comp : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  let Φ : ℕ → ℕ → ℝ := fun k j => g k (e j).1
  have hΦ_mem : ∀ k, Φ k ∈ box := fun k j _ => abs_le.1 (hbd k (e j).1 (e j).2)
  obtain ⟨a, ha_mem, φ, hφ_mono, hφ_lim⟩ := hbox_comp.tendsto_subseq hΦ_mem
  have hpt_lim : ∀ j : ℕ, Tendsto (fun k => g (φ k) (e j).1) atTop (𝓝 (a j)) := fun j =>
    (continuous_apply j).continuousAt.tendsto.comp hφ_lim
  -- Show `fun k => g (φ k)` is UNIFORMLY CAUCHY on `D`!
  have hunif_cauchy : ∀ ε > 0, ∃ k₀, ∀ k₁ ≥ k₀, ∀ k₂ ≥ k₀, ∀ x ∈ D,
      |g (φ k₁) x - g (φ k₂) x| ≤ ε := by
    intro ε hε
    let r : ℝ := ε / (3 * (L + 1))
    have hr : 0 < r := by dsimp only [r]; positivity
    -- Cover compact `D` by open balls `Metric.ball (e j).1 r`:
    have hcov : D ⊆ ⋃ j : ℕ, Metric.ball (e j).1 r := by
      intro x hx
      have hne : (Metric.ball (⟨x, hx⟩ : D) r ∩ S).Nonempty :=
        hSd.inter_open_nonempty _ Metric.isOpen_ball ⟨⟨x, hx⟩, Metric.mem_ball_self hr⟩
      obtain ⟨z, hz_ball, hz_S⟩ := hne
      rw [he_range] at hz_S
      obtain ⟨j, rfl⟩ := hz_S
      refine Set.mem_iUnion.2 ⟨j, ?_⟩
      simpa [Metric.mem_ball, Subtype.dist_eq, dist_comm] using hz_ball
    obtain ⟨t, ht_cov⟩ := hD.elim_finite_subcover (fun j : ℕ => Metric.ball (e j).1 r)
      (fun _ => Metric.isOpen_ball) hcov
    -- For each `j ∈ t`, `g (φ k) (e j)` is Cauchy within `ε / 3`:
    have hcauchy_j : ∀ j : ℕ, ∃ N_j : ℕ, ∀ k₁ ≥ N_j, ∀ k₂ ≥ N_j,
        |g (φ k₁) (e j).1 - g (φ k₂) (e j).1| ≤ ε / 3 := fun j => by
      obtain ⟨N_j, hNj⟩ := Metric.tendsto_atTop.1 (hpt_lim j) (ε / 6) (by positivity)
      refine ⟨N_j, fun k₁ hk₁ k₂ hk₂ => ?_⟩
      have h1 := (Real.dist_eq _ _ ▸ hNj k₁ hk₁).le
      have h2 := (Real.dist_eq _ _ ▸ hNj k₂ hk₂).le
      calc |g (φ k₁) (e j).1 - g (φ k₂) (e j).1|
          = |(g (φ k₁) (e j).1 - a j) - (g (φ k₂) (e j).1 - a j)| := by ring_nf
        _ ≤ |g (φ k₁) (e j).1 - a j| + |g (φ k₂) (e j).1 - a j| := abs_sub _ _
        _ ≤ ε / 6 + ε / 6 := add_le_add h1 h2
        _ = ε / 3 := by ring
    choose N_j hNj using hcauchy_j
    let k₀ : ℕ := t.sup N_j
    refine ⟨k₀, fun k₁ hk₁ k₂ hk₂ x hx => ?_⟩
    obtain ⟨j, hj_t, hj_ball⟩ := Set.mem_iUnion₂.1 (ht_cov hx)
    have hNj_le : N_j j ≤ k₀ := Finset.le_sup hj_t
    have hdist : dist x (e j).1 < r := Metric.mem_ball.1 hj_ball
    have hlip1 : |g (φ k₁) x - g (φ k₁) (e j).1| ≤ ε / 3 := by
      calc |g (φ k₁) x - g (φ k₁) (e j).1| ≤ L * dist x (e j).1 := hlip (φ k₁) x hx (e j).1 (e j).2
        _ ≤ L * r := mul_le_mul_of_nonneg_left hdist.le hL
        _ ≤ (L + 1) * (ε / (3 * (L + 1))) := mul_le_mul_of_nonneg_right (by linarith) hr.le
        _ = ε / 3 := by field_simp [(by linarith : L + 1 ≠ 0)]
    have hlip2 : |g (φ k₂) (e j).1 - g (φ k₂) x| ≤ ε / 3 := by
      rw [abs_sub_comm]
      calc |g (φ k₂) x - g (φ k₂) (e j).1| ≤ L * dist x (e j).1 := hlip (φ k₂) x hx (e j).1 (e j).2
        _ ≤ L * r := mul_le_mul_of_nonneg_left hdist.le hL
        _ ≤ (L + 1) * (ε / (3 * (L + 1))) := mul_le_mul_of_nonneg_right (by linarith) hr.le
        _ = ε / 3 := by field_simp [(by linarith : L + 1 ≠ 0)]
    have hmid : |g (φ k₁) (e j).1 - g (φ k₂) (e j).1| ≤ ε / 3 :=
      hNj j k₁ (hNj_le.trans hk₁) k₂ (hNj_le.trans hk₂)
    have htri : |(g (φ k₁) x - g (φ k₁) (e j).1) + (g (φ k₁) (e j).1 - g (φ k₂) (e j).1) +
        (g (φ k₂) (e j).1 - g (φ k₂) x)| ≤
        |g (φ k₁) x - g (φ k₁) (e j).1| + |g (φ k₁) (e j).1 - g (φ k₂) (e j).1| +
        |g (φ k₂) (e j).1 - g (φ k₂) x| :=
      (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    calc |g (φ k₁) x - g (φ k₂) x|
        = |(g (φ k₁) x - g (φ k₁) (e j).1) + (g (φ k₁) (e j).1 - g (φ k₂) (e j).1) +
            (g (φ k₂) (e j).1 - g (φ k₂) x)| := by ring_nf
      _ ≤ |g (φ k₁) x - g (φ k₁) (e j).1| + |g (φ k₁) (e j).1 - g (φ k₂) (e j).1| +
            |g (φ k₂) (e j).1 - g (φ k₂) x| := htri
      _ ≤ ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  -- Pointwise completeness of `ℝ` yields `g_lim x` for every `x ∈ D`:
  have hlim_ex : ∀ x : ℝ × (ℝ × ℝ), x ∈ D → ∃ y : ℝ, Tendsto (fun k => g (φ k) x) atTop (𝓝 y) := fun x hx => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨k₀, hk₀⟩ := hunif_cauchy (ε / 2) (by positivity)
    exact ⟨k₀, fun m hm n hn => by rw [Real.dist_eq]; exact (hk₀ m hm n hn x hx).trans_lt (by linarith)⟩
  let g_lim : (ℝ × (ℝ × ℝ)) → ℝ := fun x => if hx : x ∈ D then (hlim_ex x hx).choose else 0
  have hglim_tend : ∀ x ∈ D, Tendsto (fun k => g (φ k) x) atTop (𝓝 (g_lim x)) := fun x hx => by
    dsimp only [g_lim]; rw [dite_eq_left hx]; exact (hlim_ex x hx).choose_spec
  have hunif_lim : ∀ ε > 0, ∃ k₀, ∀ k ≥ k₀, ∀ x ∈ D, |g (φ k) x - g_lim x| ≤ ε := fun ε hε => by
    obtain ⟨k₀, hk₀⟩ := hunif_cauchy ε hε
    refine ⟨k₀, fun k hk x hx => ?_⟩
    have ht : Tendsto (fun m => |g (φ k) x - g (φ m) x|) atTop (𝓝 |g (φ k) x - g_lim x|) :=
      ((tendsto_const_nhds.sub (hglim_tend x hx)).abs)
    exact le_of_tendsto ht (eventually_atTop.2 ⟨k₀, fun m hm => hk₀ k hk m hm x hx⟩)
  have hglim_bd : ∀ x ∈ D, |g_lim x| ≤ M := fun x hx =>
    le_of_tendsto (hglim_tend x hx).abs (Eventually.of_forall fun k => hbd (φ k) x hx)
  have hglim_lip : ∀ x ∈ D, ∀ y ∈ D, |g_lim x - g_lim y| ≤ L * dist x y := fun x hx y hy =>
    le_of_tendsto ((hglim_tend x hx).sub (hglim_tend y hy)).abs
      (Eventually.of_forall fun k => hlip (φ k) x hx y hy)
  have hglim_cont : ContinuousOn g_lim D := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (L + 1), by positivity, fun y hy hdist => ?_⟩
    rw [Real.dist_eq]
    calc |g_lim y - g_lim x| ≤ L * dist y x := hglim_lip y hy x hx
      _ < (L + 1) * (ε / (L + 1)) := by
          have h1 : L * dist y x ≤ (L + 1) * dist y x := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
          have h2 : (L + 1) * dist y x < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
          linarith
      _ = ε := by field_simp [(by linarith : L + 1 ≠ 0)]
  exact ⟨φ, hφ_mono, g_lim, hglim_cont, hglim_bd, hunif_lim⟩

/-- **Finite-dimensional compactness for `(α_seq, β_seq)`** supported on `Ap : Finset ℕ`:
from uniform `HmLe 0 (ranP ... (α_seq K) (β_seq K)) M_hi` and `lift_seq`, extract a strictly
increasing sequence `φ₀ : ℕ → ℕ` (`K_min ≤ φ₀ k`) and limits `α, β : ℕ → ℝ` vanishing outside `Ap`. -/
private lemma coeff_compact_subseq {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {lv : Level} {lamf : ℝ} {N i : ℕ} {Ap : Finset ℕ} {M_hi : ℝ}
    (hN : 1 ≤ N) (hi1 : 1 ≤ i) (hlamf : 0 < lamf) (hLpos : 0 < lv.L)
    (hlamf_ge : (2 / 3 : ℝ) * S.lamC ≤ lamf)
    (hμ0 : 0 < (lv.L ^ 12)⁻¹) (hμ : (lv.L ^ 12)⁻¹ < 1 / 4)
    (hAp : ApStrict S lv lamf N Ap) (hMhi : 0 ≤ M_hi)
    (α_seq β_seq : ∀ K : ℕ, max (3 * N / 2) 1 ≤ K → ℕ → ℝ)
    (lift_seq : ∀ K : ℕ, max (3 * N / 2) 1 ≤ K → (ℕ → ℝ) → (ℕ → ℝ) → FullGalH S.P.lo S.P.hi K i)
    (hlift_eq : ∀ K hK α β, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      fullGalSynth N K i (lift_seq K hK α β) p = liftZ S lamf N Ap α β p)
    (hlift_supp : ∀ K hK α β, (lift_seq K hK α β).1 = 0 ∧
      ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ Ap → (lift_seq K hK α β).2 n = 0)
    (hsupp : ∀ K hK n, n ∉ Ap → α_seq K hK n = 0 ∧ β_seq K hK n = 0)
    (hran_bd : ∀ K hK, HmLe (N : ℝ) S.P 0 (ranP S lamf N Ap (α_seq K hK) (β_seq K hK)) M_hi) :
    ∃ (φ₀ : ℕ → ℕ) (hφ₀_ge : ∀ k, max (3 * N / 2) 1 ≤ φ₀ k) (α β : ℕ → ℝ),
      StrictMono φ₀ ∧
      (∀ n, n ∉ Ap → α n = 0 ∧ β n = 0) ∧
      (∀ n : ℕ, Tendsto (fun k => α_seq (φ₀ k) (hφ₀_ge k) n) atTop (𝓝 (α n)) ∧
        Tendsto (fun k => β_seq (φ₀ k) (hφ₀_ge k) n) atTop (𝓝 (β n))) := by
  have hP := hS.strip
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hpiN : 0 < π * (N : ℝ) := by positivity
  let K₀ : ℕ := max (3 * N / 2) 1
  -- Uniform bound on `|α_seq K hK n|` and `|β_seq K hK n|` for each `n ∈ Ap`:
  have hcoeff_bd : ∀ n ∈ Ap, ∃ Bn : ℝ, 0 ≤ Bn ∧
      ∀ K (hK : K₀ ≤ K), |α_seq K hK n| ≤ Bn ∧ |β_seq K hK n| ≤ Bn := by
    intro n hn
    have hn1 : 1 ≤ n := ((hAp n).1 hn).1
    have hκ : 0 < lamf * (n : ℝ) / (N : ℝ) := by positivity
    have hh_pos : 0 < lv.h lamf := by unfold Level.h; positivity
    have hsig_pos : 0 < S.sigma (lamf * (n : ℝ) / (N : ℝ)) 0 := lt_trans hh_pos ((hAp n).1 hn).2
    have hcrit_ex : ∃ z' q' P', S.IsCritical (lamf * (n : ℝ) / (N : ℝ)) 0 z' q' P' := by
      by_contra hno
      have hz0 : S.zOf (lamf * (n : ℝ) / (N : ℝ)) 0 = 0 := by
        unfold Shear.zOf; exact dite_eq_right_iff.2 fun h => absurd h hno
      have hs0 : S.sigma (lamf * (n : ℝ) / (N : ℝ)) 0 = 0 := by unfold Shear.sigma; rw [hz0, mul_zero]
      linarith
    have hcr := S.isCritical_choice (lamf * (n : ℝ) / (N : ℝ)) 0 hcrit_ex
    have hgp := (proj_identities hS hκ hcr).1
    refine ⟨‖growCoordCLM hcr‖ * (‖toPair12CLM hP‖ * (M_hi / √(π * (N : ℝ)))), by positivity, fun K hK => ?_⟩
    have hK32 : 3 * N / 2 ≤ K := (le_max_left _ _).trans hK
    have hL2 := (L2_sq_of_hmLe0 hP hN hMhi (hran_bd K hK)).2
    have hran_eq := (ranP_L2_sq_and_hmLe0 hS hN hi1 hlamf hLpos hlamf_ge hμ0 hμ hK32 hAp
      (α_seq K hK) (β_seq K hK) (lift_seq K hK (α_seq K hK) (β_seq K hK))
      (hlift_eq K hK _ _) (hlift_supp K hK _ _)).1
    rw [hran_eq] at hL2
    let T := bandTFinset N (lv.L ^ 12)⁻¹
    let O := bandOposFinset N (lv.L ^ 12)⁻¹
    have hT_sub := bandTFinset_subset_Icc hN hμ0 hμ hK32
    have hO_sub := bandOposFinset_subset_Icc (μ := (lv.L ^ 12)⁻¹) hK32
    let U_l := lift_seq K hK (α_seq K hK) (β_seq K hK)
    have hnorm_T : ‖fullGalToModeVec hP K i T hT_sub U_l‖ ≤ M_hi / √(π * (N : ℝ)) := by
      have hsq : ‖fullGalToModeVec hP K i T hT_sub U_l‖ ^ 2 ≤ (M_hi / √(π * (N : ℝ))) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hpiN.le, le_div_iff₀ hpiN]
        nlinarith [sq_nonneg ‖fullGalToModeVec hP K i O hO_sub U_l‖]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
    have hnorm_O : ‖fullGalToModeVec hP K i O hO_sub U_l‖ ≤ M_hi / √(π * (N : ℝ)) := by
      have hsq : ‖fullGalToModeVec hP K i O hO_sub U_l‖ ^ 2 ≤ (M_hi / √(π * (N : ℝ))) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hpiN.le, le_div_iff₀ hpiN]
        nlinarith [sq_nonneg ‖fullGalToModeVec hP K i T hT_sub U_l‖]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
    have hfromB : ∀ (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K), n ∈ B →
        ‖fullGalToModeVec hP K i B hB U_l‖ ≤ M_hi / √(π * (N : ℝ)) →
        |α_seq K hK n| ≤ ‖growCoordCLM hcr‖ * (‖toPair12CLM hP‖ * (M_hi / √(π * (N : ℝ)))) ∧
        |β_seq K hK n| ≤ ‖growCoordCLM hcr‖ * (‖toPair12CLM hP‖ * (M_hi / √(π * (N : ℝ)))) := fun B hB hnB hVB => by
      have hlift := (liftZ_fullGalToModeVec_projPlus hS hN hi1 hlamf hB hAp (α_seq K hK) (β_seq K hK) U_l
        (hlift_eq K hK _ _)).2 ⟨n, hnB⟩ hn hcr
      set w := toPair12CLM hP ((fullGalToModeVec hP K i B hB U_l).ofLp ⟨n, hnB⟩)
      have hw_le : ‖w‖ ≤ ‖toPair12CLM hP‖ * (M_hi / √(π * (N : ℝ))) :=
        ((toPair12CLM hP).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le (fullGalToModeVec hP K i B hB U_l) ⟨n, hnB⟩).trans hVB) (norm_nonneg _))
      have hcomp_le : ‖w.ofLp.1‖ ≤ ‖w‖ ∧ ‖w.ofLp.2‖ ≤ ‖w‖ := by
        have hpair_sq : ‖w‖ ^ 2 = ‖w.ofLp.1‖ ^ 2 + ‖w.ofLp.2‖ ^ 2 := by
          have h := WithLp.prod_norm_eq_of_L2 w
          rw [h, Real.sq_sqrt (by positivity)]; rfl
        exact ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith [sq_nonneg ‖w.ofLp.2‖]),
               (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith [sq_nonneg ‖w.ofLp.1‖])⟩
      have hα_eq : α_seq K hK n = growCoordCLM hcr w.ofLp.2 := by
        rw [hlift.2.1, map_smul, smul_eq_mul, hgp, mul_one]
      have hβ_eq : -β_seq K hK n = growCoordCLM hcr w.ofLp.1 := by
        rw [hlift.1, map_smul, smul_eq_mul, hgp, mul_one]
      constructor
      · rw [hα_eq, ← Real.norm_eq_abs]
        exact ((growCoordCLM hcr).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hcomp_le.2.trans hw_le) (norm_nonneg _))
      · rw [← abs_neg, hβ_eq, ← Real.norm_eq_abs]
        exact ((growCoordCLM hcr).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hcomp_le.1.trans hw_le) (norm_nonneg _))
    have hAp_TO := (apStrict_subset_T_union_Opos hS hN hLpos hlamf_ge hμ0 hμ hK32 hAp).1
    rcases Finset.mem_union.1 (hAp_TO hn) with hnT | hnO
    · exact hfromB T hT_sub hnT hnorm_T
    · exact hfromB O hO_sub hnO hnorm_O
  -- Combine uniform bounds over `Ap` into a compact box in `Ap → ℝ × ℝ`:
  let Bfn : {n : ℕ // n ∈ Ap} → ℝ := fun n => (hcoeff_bd n.1 n.2).choose
  let box : Set ({n : ℕ // n ∈ Ap} → ℝ × ℝ) := Set.pi univ fun n => Icc (-Bfn n) (Bfn n) ×ˢ Icc (-Bfn n) (Bfn n)
  have hbox_comp : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc.prod isCompact_Icc
  let seq : ℕ → {n : ℕ // n ∈ Ap} → ℝ × ℝ := fun k n =>
    (α_seq (K₀ + k) (Nat.le_add_right K₀ k) n.1, β_seq (K₀ + k) (Nat.le_add_right K₀ k) n.1)
  have hseq_mem : ∀ k, seq k ∈ box := fun k n _ => by
    have hb := (hcoeff_bd n.1 n.2).choose_spec.2 (K₀ + k) (Nat.le_add_right K₀ k)
    exact ⟨abs_le.1 hb.1, abs_le.1 hb.2⟩
  obtain ⟨ab, _, ψ, hψ_mono, hψ_lim⟩ := hbox_comp.tendsto_subseq hseq_mem
  let φ₀ : ℕ → ℕ := fun k => K₀ + ψ k
  have hφ₀_ge : ∀ k, K₀ ≤ φ₀ k := fun k => Nat.le_add_right K₀ (ψ k)
  have hφ₀_mono : StrictMono φ₀ := fun a b hab => Nat.add_lt_add_left (hψ_mono hab) K₀
  let α : ℕ → ℝ := fun n => if h : n ∈ Ap then (ab ⟨n, h⟩).1 else 0
  let β : ℕ → ℝ := fun n => if h : n ∈ Ap then (ab ⟨n, h⟩).2 else 0
  refine ⟨φ₀, hφ₀_ge, α, β, hφ₀_mono, fun n hn => by simp [α, β, hn], fun n => ?_⟩
  by_cases hn : n ∈ Ap
  · have hlim_n : Tendsto (fun k => seq (ψ k) ⟨n, hn⟩) atTop (𝓝 (ab ⟨n, hn⟩)) :=
      (continuous_apply (⟨n, hn⟩ : {m : ℕ // m ∈ Ap})).continuousAt.tendsto.comp hψ_lim
    simp only [α, β, dite_eq_left hn]
    exact ⟨(continuous_fst.tendsto _).comp hlim_n, (continuous_snd.tendsto _).comp hlim_n⟩
  · simp only [α, β, dite_eq_right hn]
    exact ⟨tendsto_const_nhds.congr fun k => (hsupp (φ₀ k) (hφ₀_ge k) n hn).1.symm,
           tendsto_const_nhds.congr fun k => (hsupp (φ₀ k) (hφ₀_ge k) n hn).2.symm⟩

/-! ### Part 5: `K`-Uniform `HmLe (i - 1)` Time-Lipschitz & `ProjEq` Limit -/

/-- Continuity of `Real.sign` on `P.E`. -/
private lemma continuousOn_sign_E_local {P : Profile} (hP : P.IsStrip) :
    ContinuousOn Real.sign P.E := by
  have hlo := hP.lo_pos
  have hE := profile_E_eq_union hP
  intro y hy
  rw [hE] at hy
  rcases hy with hneg | hpos
  · have hy0 : y < 0 := by linarith [hneg.2, hlo]
    have h1 : ContinuousAt (fun _ : ℝ => (-1 : ℝ)) y := continuousAt_const
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [isOpen_Iio.mem_nhds hy0] with t ht
    exact (Real.sign_of_neg ht).symm
  · have hy0 : 0 < y := lt_of_lt_of_le hlo hpos.1
    have h1 : ContinuousAt (fun _ : ℝ => (1 : ℝ)) y := continuousAt_const
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [isOpen_Ioi.mem_nhds (show y ∈ Ioi (0 : ℝ) from hy0)] with t ht
    exact (Real.sign_of_pos (show (0 : ℝ) < t from ht)).symm

/-- Product-space `AEStronglyMeasurable` for `(τ, q) ↦ fullGalSynth N K i (V τ) q`. -/
private lemma aestronglyMeasurable_fullGalSynth_prod {P : Profile} (hP : P.IsStrip) {N K i : ℕ}
    (hi : 2 ≤ i) {s₁ s₂ : ℝ} {V : ℝ → FullGalH P.lo P.hi K i}
    (hV_t : AEStronglyMeasurable V (volume.restrict (uIoc s₁ s₂))) :
    AEStronglyMeasurable (fun p : ℝ × (ℝ × ℝ) => fullGalSynth N K i (V p.1) p.2)
      ((volume.restrict (uIoc s₁ s₂)).prod (cylMeas (N : ℝ) P.lo P.hi)) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hi1 : 1 ≤ i := by omega
  let μ_c := cylMeas (N : ℝ) P.lo P.hi
  have hμ_eq : μ_c = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
    dsimp only [μ_c]; rw [cylMeas, Measure.prod_restrict, ← Measure.volume_eq_prod]
  let μ_t := volume.restrict (uIoc s₁ s₂)
  have hfin_c : IsFiniteMeasure μ_c :=
    ⟨by rw [hμ_eq, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top measure_Ioc_lt_top (isCompact_symE (hi := P.hi) hlo).measure_lt_top⟩
  have hfin_t : IsFiniteMeasure μ_t := ⟨by dsimp only [μ_t]; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let f₀ : ℝ → FullGalH P.lo P.hi K i := hV_t.mk V
  have hf₀_sm : StronglyMeasurable f₀ := hV_t.stronglyMeasurable_mk
  have hf₀_ae : V =ᵐ[μ_t] f₀ := hV_t.ae_eq_mk
  obtain ⟨s_seq, hs_lim⟩ : ∃ s_seq : ℕ → SimpleFunc ℝ (FullGalH P.lo P.hi K i),
      ∀ τ : ℝ, Tendsto (fun j => s_seq j τ) atTop (𝓝 (f₀ τ)) :=
    ⟨hf₀_sm.approx, hf₀_sm.tendsto_approx⟩
  have h1_j : ∀ j : ℕ, AEStronglyMeasurable
      (fun p : ℝ × (ℝ × ℝ) => fullGalSynth N K i (s_seq j p.1) p.2) (μ_t.prod μ_c) := fun j => by
    classical
    have hdecomp : (fun p : ℝ × (ℝ × ℝ) => fullGalSynth N K i (s_seq j p.1) p.2) =
        fun p => ∑ val ∈ (s_seq j).range,
          ((s_seq j ⁻¹' {val}).indicator (fun _ => (1 : ℝ)) p.1) * fullGalSynth N K i val p.2 := by
      funext p
      rw [Finset.sum_eq_single (s_seq j p.1)]
      · simp [Set.indicator]
      · intro val _ hne
        have hnot : p.1 ∉ s_seq j ⁻¹' {val} := fun h => hne (Set.mem_singleton_iff.1 h).symm
        simp [Set.indicator_of_notMem hnot]
      · intro hnot; exact absurd ((s_seq j).mem_range_self p.1) hnot
    rw [hdecomp]
    refine Finset.aestronglyMeasurable_fun_sum _ fun val _ => ?_
    have hm1 : AEStronglyMeasurable (fun p : ℝ × (ℝ × ℝ) => (s_seq j ⁻¹' {val}).indicator (fun _ => (1 : ℝ)) p.1)
        (μ_t.prod μ_c) :=
      ((measurable_const.indicator ((s_seq j).measurableSet_fiber val)).aestronglyMeasurable).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    have hm2 : AEStronglyMeasurable (fun p : ℝ × (ℝ × ℝ) => fullGalSynth N K i val p.2) (μ_t.prod μ_c) := by
      have hq : AEStronglyMeasurable (fullGalSynth N K i val) μ_c := by
        rw [hμ_eq]
        exact ((fullGalSynth_continuousOn hP hi1 val).mono
          (Set.prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
          (measurableSet_Ioc.prod (measurableSet_symE hlo))
      exact hq.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact hm1.mul hm2
  refine aestronglyMeasurable_of_tendsto_ae atTop h1_j ?_
  have hq : ∀ᵐ q ∂μ_c, q.2 ∈ P.E := by
    rw [hμ_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
    exact hq.2
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf₀_ae, Measure.quasiMeasurePreserving_snd.ae hq] with p hpV hqE
  have hqE' : p.2.2 ∈ symE P.lo P.hi := by rwa [← profile_E_eq_symE P]
  have hL := (fullGalEvalCLM hlo hlt N K i hi1 p.2 hqE').continuous.tendsto (V p.1)
  have ht := hL.comp (hpV ▸ hs_lim p.1)
  simpa only [Function.comp_def, fullGalEvalCLM_apply hlo hlt N K i hi1 p.2 hqE'] using ht

/-- **`K`-uniform `HmLe (i - 1)` time-Lipschitz bound** for any Bochner integral
`Δ = ∫ τ in s₁..s₂, V τ` in `FullGalH S.P.lo S.P.hi K i` whose pointwise slices
`fullGalSynth N K i (V τ)` have uniform `HmLe (i - 1)` bound `M_G`! -/
private lemma hmLe_intervalIntegral_fullGal {P : Profile} (hP : P.IsStrip) {N K i : ℕ}
    (hN : 1 ≤ N) (hi : 2 ≤ i) {a b : ℝ} (_hab : a ≤ b)
    {V : ℝ → FullGalH P.lo P.hi K i} {M_V M_G : ℝ} (hMV : 0 ≤ M_V) (hMG : 0 ≤ M_G)
    (hV_m : AEStronglyMeasurable V (volume.restrict (Icc a b)))
    (hV_bd : ∀ τ ∈ Icc a b, ‖V τ‖ ≤ M_V)
    (hV_hm : ∀ τ ∈ Icc a b, HmLe (N : ℝ) P (i - 1) (fullGalSynth N K i (V τ)) M_G)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc a b) (hs₂ : s₂ ∈ Icc a b) :
    HmLe (N : ℝ) P (i - 1) (fullGalSynth N K i (∫ τ in s₁..s₂, V τ))
      (((i : ℕ) : ℝ) * M_G * |s₂ - s₁|) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hi1 : 1 ≤ i := by omega
  have hsub : uIcc s₁ s₂ ⊆ Icc a b := uIcc_subset_Icc hs₁ hs₂
  have hV_ii : IntervalIntegrable V volume s₁ s₂ := by
    have hint : IntegrableOn V (uIcc s₁ s₂) volume :=
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_V)).mono'
        (hV_m.mono_set hsub) (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
          exact hV_bd τ (hsub hτ))
    exact hint.intervalIntegrable
  let Δ_U : FullGalH P.lo P.hi K i := ∫ τ in s₁..s₂, V τ
  have hΔ_pt : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      fullGalSynth N K i Δ_U q = ∫ τ in s₁..s₂, fullGalSynth N K i (V τ) q := fun q hq => by
    have hq' : q.2 ∈ symE P.lo P.hi := by rwa [← profile_E_eq_symE P]
    have h1 := (fullGalEvalCLM hlo hlt N K i hi1 q hq').intervalIntegral_comp_comm hV_ii
    simpa only [fullGalEvalCLM_apply hlo hlt N K i hi1 q hq'] using h1.symm
  have hΔ_c : ContinuousOn (fullGalSynth N K i Δ_U) (univ ×ˢ P.E) := fullGalSynth_continuousOn hP hi1 Δ_U
  have hΔ_int : Integrable (fullGalSynth N K i Δ_U) (cylMeas (N : ℝ) P.lo P.hi) := by
    rw [cylMeas, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((hΔ_c.mono (Set.prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE (hi := P.hi) hlo))).mono_set
      (Set.prod_mono Ioc_subset_Icc_self subset_rfl)
  obtain ⟨C_synK, hCsynK_pos, hSynK⟩ := exists_fullGalSynth_hmLe_bound hP (N := N) (K := K) (r := i) hN hi1
  obtain ⟨C_sob0, hCsob0_pos, hSob0⟩ := cyl_sobolev_Ck_embedding hlo hlt 0
  have hV_pt_bd : ∀ τ ∈ Icc a b, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E,
      |fullGalSynth N K i (V τ) q| ≤ C_sob0 * (C_synK * M_V) := fun τ hτ q hq => by
    have hhm2 : HmLe (N : ℝ) P 2 (fullGalSynth N K i (V τ)) (C_synK * M_V) :=
      hmLeRaw_mono_order hi (hmLeRaw_mono_bound (by positivity)
        (mul_le_mul_of_nonneg_left (hV_bd τ hτ) hCsynK_pos.le) (hSynK (V τ)))
    have h1 := (hSob0 N _ _ hN (by positivity) (fullGalSynth_perX hN _)
      (fullGalSynth_continuousOn hP hi1 _) hhm2).2 0 le_rfl q hq
    rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1
  have hsynth_m := aestronglyMeasurable_fullGalSynth_prod hP (N := N) (K := K) hi
    (hV_m.mono_set (Ioc_subset_Icc_self.trans hsub))
  -- Bound `weakL2Raw a b (fullGalSynth Δ_U) ≤ M_G * |s₂ - s₁|` for every `a + b ≤ i - 1` via Fubini!
  have hweak_le : ∀ (a' b' : ℕ), a' + b' ≤ i - 1 →
      weakL2Raw (N : ℝ) P.lo P.hi a' b' (fullGalSynth N K i Δ_U) ≤ ENNReal.ofReal (M_G * |s₂ - s₁|) := by
    intro a' b' hab'
    refine iSup_le fun ⟨ψ, hψ_test, hψ_L2⟩ => ENNReal.ofReal_le_ofReal ?_
    have hDψ_c : Continuous (dxyRaw a' b' ψ) := (contDiff_dxyRaw a' b' hψ_test.1).continuous
    obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π * N) |>.prod
      (isCompact_symE (hi := P.hi) hlo)).exists_bound_of_continuousOn hDψ_c.continuousOn
    let μ_c := cylMeas (N : ℝ) P.lo P.hi
    have hμ_eq : μ_c = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
      dsimp only [μ_c]; rw [cylMeas, Measure.prod_restrict, ← Measure.volume_eq_prod]
    let μ_t := volume.restrict (uIoc s₁ s₂)
    have hfin_c : IsFiniteMeasure μ_c :=
      ⟨by rw [hμ_eq, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Ioc_lt_top (isCompact_symE (hi := P.hi) hlo).measure_lt_top⟩
    have hfin_t : IsFiniteMeasure μ_t := ⟨by dsimp only [μ_t]; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    let F_prod : ℝ → (ℝ × ℝ) → ℝ := fun τ q => fullGalSynth N K i (V τ) q * dxyRaw a' b' ψ q
    have hF_m : AEStronglyMeasurable (Function.uncurry F_prod) (μ_t.prod μ_c) :=
      hsynth_m.mul (hDψ_c.comp continuous_snd).aestronglyMeasurable
    have hF_int : Integrable (Function.uncurry F_prod) (μ_t.prod μ_c) := by
      refine (integrable_const ((C_sob0 * (C_synK * M_V)) * max Mψ 0)).mono' hF_m ?_
      have ht_ae : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂(μ_t.prod μ_c), p.1 ∈ uIoc s₁ s₂ :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
      have hc_ae : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂(μ_t.prod μ_c), p.2 ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi := by
        have hq : ∀ᵐ q ∂μ_c, q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi := by
          rw [hμ_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))
        exact Measure.quasiMeasurePreserving_snd.ae hq
      filter_upwards [ht_ae, hc_ae] with p hpt hpc
      rw [Real.norm_eq_abs, Function.uncurry_apply_pair, abs_mul]
      refine mul_le_mul (hV_pt_bd p.1 (hsub (Ioc_subset_Icc_self hpt)) p.2 ⟨trivial, hpc.2⟩) ?_ (abs_nonneg _) (by positivity)
      have := hMψ p.2 ⟨Ioc_subset_Icc_self hpc.1, hpc.2⟩
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    -- Apply `integral_integral_swap` on `μ_t.prod μ_c`:
    have hswap := integral_integral_swap hF_int
    have hLHS_eq : |∫ q, fullGalSynth N K i Δ_U q * dxyRaw a' b' ψ q ∂μ_c| =
        |∫ τ in uIoc s₁ s₂, ∫ q, fullGalSynth N K i (V τ) q * dxyRaw a' b' ψ q ∂μ_c| := by
      have hq_ae : ∀ᵐ q ∂μ_c, fullGalSynth N K i Δ_U q * dxyRaw a' b' ψ q =
          (if s₁ ≤ s₂ then (1 : ℝ) else -1) * ∫ τ in uIoc s₁ s₂, F_prod τ q := by
        have hq : ∀ᵐ q ∂μ_c, q.2 ∈ P.E := by
          rw [hμ_eq]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq; exact hq.2
        filter_upwards [hq] with q hqE
        rw [hΔ_pt q hqE, ← intervalIntegral.integral_mul_const]
        dsimp only [F_prod]
        split_ifs with hle
        · rw [one_mul, intervalIntegral.integral_of_le hle, uIoc_of_le hle]
        · push Not at hle
          rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hle.le, uIoc_of_ge hle.le]; ring
      rw [integral_congr_ae hq_ae, integral_const_mul, ← hswap, abs_mul]
      have habs1 : |(if s₁ ≤ s₂ then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
      rw [habs1, one_mul]
    rw [hLHS_eq]
    have hτ_bd : ∀ τ ∈ uIoc s₁ s₂, |∫ q, fullGalSynth N K i (V τ) q * dxyRaw a' b' ψ q ∂μ_c| ≤ M_G := fun τ hτ => by
      have hτI : τ ∈ Icc a b := hsub (Ioc_subset_Icc_self hτ)
      have hw := weakL2Raw_le_of_hmLeRaw hMG hab' (hV_hm τ hτI)
      have h1 : ENNReal.ofReal |∫ q, fullGalSynth N K i (V τ) q * dxyRaw a' b' ψ q ∂μ_c| ≤ ENNReal.ofReal M_G :=
        (le_iSup (fun ψ' : {ψ' : ℝ × ℝ → ℝ // IsCylTest (N : ℝ) P.lo P.hi ψ' ∧ ∫ q, ψ' q ^ 2 ∂μ_c ≤ 1} =>
          ENNReal.ofReal |∫ q, fullGalSynth N K i (V τ) q * dxyRaw a' b' ψ'.1 q ∂μ_c|) ⟨ψ, hψ_test, hψ_L2⟩).trans hw
      exact (ENNReal.ofReal_le_ofReal_iff hMG).1 h1
    have hnorm_le := norm_integral_le_integral_norm
      (f := fun τ => ∫ q, fullGalSynth N K i (V τ) q * dxyRaw a' b' ψ q ∂μ_c) (μ := μ_t)
    rw [Real.norm_eq_abs] at hnorm_le
    have hint_t : Integrable (fun τ => ∫ q, F_prod τ q ∂μ_c) μ_t := hF_int.integral_prod_left
    have h2 : (∫ τ in uIoc s₁ s₂, ‖∫ q, fullGalSynth N K i (V τ) q * dxyRaw a' b' ψ q ∂μ_c‖) ≤
        ∫ _ in uIoc s₁ s₂, M_G := by
      refine integral_mono_ae hint_t.norm (integrable_const _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      rw [Real.norm_eq_abs]; exact hτ_bd τ hτ
    rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_uIoc,
      ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, mul_comm] at h2
    simpa only [abs_sub_comm s₁ s₂] using hnorm_le.trans h2
  refine ⟨hΔ_int, ?_⟩
  change hmSqRaw (N : ℝ) P.lo P.hi (i - 1) (i - 1) (fullGalSynth N K i Δ_U) ≤
    ENNReal.ofReal ((((i : ℕ) : ℝ) * M_G * |s₂ - s₁|) ^ 2)
  unfold hmSqRaw
  let B := M_G * |s₂ - s₁|
  have hB_nn : 0 ≤ B := mul_nonneg hMG (abs_nonneg _)
  have hsum_le : ∑ a' ∈ Finset.range (i - 1 + 1), ∑ b' ∈ Finset.range (min (i - 1) (i - 1 - a') + 1),
        weakL2Raw (N : ℝ) P.lo P.hi a' b' (fullGalSynth N K i Δ_U) ^ 2 ≤
      (((i : ℕ) * (i : ℕ) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (B ^ 2) := by
    have h1 : ∀ a' ∈ Finset.range (i - 1 + 1),
        ∑ b' ∈ Finset.range (min (i - 1) (i - 1 - a') + 1),
          weakL2Raw (N : ℝ) P.lo P.hi a' b' (fullGalSynth N K i Δ_U) ^ 2 ≤
        ((i : ℕ) : ℝ≥0∞) * ENNReal.ofReal (B ^ 2) := fun a' ha' => by
      calc ∑ b' ∈ Finset.range (min (i - 1) (i - 1 - a') + 1),
              weakL2Raw (N : ℝ) P.lo P.hi a' b' (fullGalSynth N K i Δ_U) ^ 2
          ≤ ∑ _b' ∈ Finset.range (min (i - 1) (i - 1 - a') + 1), ENNReal.ofReal (B ^ 2) := by
            refine Finset.sum_le_sum fun b' hb' => ?_
            have hab' : a' + b' ≤ i - 1 := by
              have := Finset.mem_range.1 ha'; have := Finset.mem_range.1 hb'; omega
            exact (pow_le_pow_left (hweak_le a' b' hab') 2).trans_eq (ENNReal.ofReal_pow hB_nn 2).symm
        _ = ((min (i - 1) (i - 1 - a') + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (B ^ 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ((i : ℕ) : ℝ≥0∞) * ENNReal.ofReal (B ^ 2) := by
            gcongr; exact_mod_cast (show min (i - 1) (i - 1 - a') + 1 ≤ i by omega)
    calc ∑ a' ∈ Finset.range (i - 1 + 1), ∑ b' ∈ Finset.range (min (i - 1) (i - 1 - a') + 1),
            weakL2Raw (N : ℝ) P.lo P.hi a' b' (fullGalSynth N K i Δ_U) ^ 2
        ≤ ∑ _a' ∈ Finset.range (i - 1 + 1), ((i : ℕ) : ℝ≥0∞) * ENNReal.ofReal (B ^ 2) := Finset.sum_le_sum h1
      _ = ((i - 1 + 1 : ℕ) : ℝ≥0∞) * (((i : ℕ) : ℝ≥0∞) * ENNReal.ofReal (B ^ 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (((i : ℕ) * (i : ℕ) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (B ^ 2) := by
          rw [show i - 1 + 1 = i by omega, Nat.cast_mul, mul_assoc]
  refine hsum_le.trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Nat.cast_mul]; dsimp only [B]; ring_nf; exact le_rfl

/-- `ProjEq S lamf N Ap f 0 0` is preserved under uniform convergence on `univ ×ˢ S.P.E`. -/
private lemma projEq_zero_of_tendsto_uniform {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {lv : Level} {lamf : ℝ} {N : ℕ} {Ap : Finset ℕ}
    (hN : 1 ≤ N) (hlamf : 0 < lamf) (hLpos : 0 < lv.L) (hAp : ApStrict S lv lamf N Ap)
    {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hfn_c : ∀ k, ContinuousOn (fn k) (univ ×ˢ S.P.E))
    (hf_c : ContinuousOn f (univ ×ˢ S.P.E))
    (hproj : ∀ k, ProjEq S lamf N Ap (fn k) (fun _ => 0) (fun _ => 0))
    (hunif : ∀ ε > 0, ∃ k₀, ∀ k ≥ k₀, ∀ q ∈ (univ : Set ℝ) ×ˢ S.P.E, |fn k q - f q| ≤ ε) :
    ProjEq S lamf N Ap f (fun _ => 0) (fun _ => 0) := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have h2πN : (0 : ℝ) < 2 * π * (N : ℝ) := by positivity
  have hπN : (0 : ℝ) < π * (N : ℝ) := by positivity
  intro n hn
  set κ : ℝ := lamf * (n : ℝ) / (N : ℝ)
  have hn1 : 1 ≤ n := ((hAp n).1 hn).1
  have hκ : 0 < κ := by positivity
  have hcs_unif : ∀ ε > 0, ∃ k₀, ∀ k ≥ k₀, ∀ y ∈ S.P.E,
      |fcos N n (fn k) y - fcos N n f y| ≤ ε ∧ |fsin N n (fn k) y - fsin N n f y| ≤ ε := fun ε hε => by
    obtain ⟨k₀, hk₀⟩ := hunif (ε / 2) (by positivity)
    refine ⟨k₀, fun k hk y hy => ?_⟩
    have hTrig : ∀ (w : ℝ → ℝ), Continuous w → (∀ x, |w x| ≤ 1) →
        |(π * (N : ℝ))⁻¹ * (∫ x in (0 : ℝ)..(2 * π * N), fn k (x, y) * w x) -
          (π * (N : ℝ))⁻¹ * (∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * w x)| ≤ ε := fun w hw hw1 => by
      have hi1 : IntervalIntegrable (fun x => fn k (x, y) * w x) volume 0 (2 * π * N) :=
        (((hfn_c k).comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨trivial, hy⟩).mul
          hw.continuousOn).intervalIntegrable_of_Icc h2πN.le
      have hi2 : IntervalIntegrable (fun x => f (x, y) * w x) volume 0 (2 * π * N) :=
        ((hf_c.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨trivial, hy⟩).mul
          hw.continuousOn).intervalIntegrable_of_Icc h2πN.le
      rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hi2, abs_mul, abs_of_pos (inv_pos.2 hπN)]
      have hbd : |∫ x in (0 : ℝ)..(2 * π * N), (fn k (x, y) * w x - f (x, y) * w x)| ≤
          (ε / 2) * |2 * π * (N : ℝ) - 0| := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => ?_
        rw [Real.norm_eq_abs, show fn k (x, y) * w x - f (x, y) * w x = (fn k (x, y) - f (x, y)) * w x by ring,
          abs_mul]
        exact (mul_le_mul (hk₀ k hk (x, y) ⟨trivial, hy⟩) (hw1 x) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      rw [sub_zero, abs_of_pos h2πN] at hbd
      calc (π * (N : ℝ))⁻¹ * |∫ x in (0 : ℝ)..(2 * π * N), (fn k (x, y) * w x - f (x, y) * w x)|
          ≤ (π * (N : ℝ))⁻¹ * (ε / 2 * (2 * π * (N : ℝ))) := mul_le_mul_of_nonneg_left hbd (inv_nonneg.2 hπN.le)
        _ = ε := by field_simp [hπN.ne']
    exact ⟨hTrig _ (by fun_prop) (fun x => Real.abs_cos_le_one _),
           hTrig _ (by fun_prop) (fun x => Real.abs_sin_le_one _)⟩
  have hσ_pos : 0 < S.sigma κ 0 := lt_trans (div_pos hlamf (pow_pos hLpos 12)) ((hAp n).1 hn).2
  have hcrit_ex : ∃ z' q' P', S.IsCritical κ 0 z' q' P' := by
    by_contra hno
    have hz0 : S.zOf κ 0 = 0 := by unfold Shear.zOf; exact dite_eq_right_iff.2 fun h => absurd h hno
    have hs0 : S.sigma κ 0 = 0 := by unfold Shear.sigma; rw [hz0, mul_zero]
    linarith
  have hcr := S.isCritical_choice κ 0 hcrit_ex
  have hpair_lim : ∀ (ψ : ℝ → ℝ), IntegrableOn ψ S.P.E volume →
      ∀ (wn : ℕ → ℝ → ℝ) (w : ℝ → ℝ),
      (∀ k, ContinuousOn (wn k) S.P.E) → ContinuousOn w S.P.E →
      (∀ ε > 0, ∃ k₀, ∀ k ≥ k₀, ∀ y ∈ S.P.E, |wn k y - w y| ≤ ε) →
      Tendsto (fun k => ∫ y in S.P.E, ψ y * wn k y) atTop (𝓝 (∫ y in S.P.E, ψ y * w y)) := fun ψ hψ wn w hwn_c hw_c hwu => by
    have hmul_int : ∀ (u : ℝ → ℝ), ContinuousOn u S.P.E → IntegrableOn (fun y => ψ y * u y) S.P.E volume := fun u hu => by
      obtain ⟨Mu, hMu⟩ := (isCompact_symE (hi := S.P.hi) hlo).exists_bound_of_continuousOn hu
      refine (hψ.norm.const_mul (max Mu 0)).mono' (hψ.aestronglyMeasurable.mul (hu.aestronglyMeasurable (measurableSet_symE hlo))) ?_
      filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max Mu 0)]
      exact mul_le_mul_of_nonneg_left ((hMu y hy).trans (le_max_left _ _)) (abs_nonneg _)
    let Iψ : ℝ := (∫ y in S.P.E, |ψ y|) + 1
    have hIψ_pos : 0 < Iψ := by
      have : 0 ≤ ∫ y in S.P.E, |ψ y| := setIntegral_nonneg (measurableSet_symE hlo) fun _ _ => abs_nonneg _
      dsimp only [Iψ]; linarith
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k₀, hk₀⟩ := hwu (ε / (2 * Iψ)) (by positivity)
    refine ⟨k₀, fun k hk => ?_⟩
    rw [Real.dist_eq, ← integral_sub (hmul_int (wn k) (hwn_c k)) (hmul_int w hw_c)]
    have h1 := norm_integral_le_integral_norm (f := fun y => ψ y * wn k y - ψ y * w y) (μ := volume.restrict S.P.E)
    rw [Real.norm_eq_abs] at h1
    have h2 : (∫ y in S.P.E, ‖ψ y * wn k y - ψ y * w y‖) ≤ (ε / (2 * Iψ)) * ∫ y in S.P.E, |ψ y| := by
      rw [← integral_const_mul]
      refine integral_mono_ae ((hmul_int (wn k) (hwn_c k)).sub (hmul_int w hw_c)).norm
        (hψ.abs.const_mul _) ?_
      filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
      rw [Real.norm_eq_abs, show ψ y * wn k y - ψ y * w y = ψ y * (wn k y - w y) by ring, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hk₀ k hk y hy) (abs_nonneg _)
    have h3 : (ε / (2 * Iψ)) * (∫ y in S.P.E, |ψ y|) < ε := by
      have hlt' : (∫ y in S.P.E, |ψ y|) < Iψ := by dsimp only [Iψ]; linarith
      calc (ε / (2 * Iψ)) * (∫ y in S.P.E, |ψ y|) ≤ (ε / (2 * Iψ)) * Iψ :=
            mul_le_mul_of_nonneg_left hlt'.le (by positivity)
        _ = ε / 2 := by field_simp [hIψ_pos.ne']
        _ < ε := by linarith
    exact (h1.trans h2).trans_lt h3
  have hfin_Ep : IsFiniteMeasure (volume.restrict S.P.Eplus) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have hint_abs_E : ∀ (g : ℝ → ℝ), MemLp g 2 (volume.restrict S.P.Eplus) →
      IntegrableOn (fun y => g |y|) S.P.E volume := fun g hg => by
    have h1 : IntegrableOn g S.P.Eplus volume := hg.integrable one_le_two
    have hE := profile_E_eq_union hP
    rw [hE, integrableOn_union]
    refine ⟨?_, IntegrableOn.congr_fun h1 (fun y hy => by rw [abs_of_pos (lt_of_lt_of_le hlo hy.1)]) measurableSet_Icc⟩
    have hmp : MeasurePreserving Neg.neg (volume.restrict (Icc (-S.P.hi) (-S.P.lo))) (volume.restrict S.P.Eplus) := by
      have h1' := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding S.P.Eplus
      have hpre : Neg.neg ⁻¹' S.P.Eplus = Icc (-S.P.hi) (-S.P.lo) := by
        ext y; simp only [mem_preimage, Profile.Eplus, mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
      rwa [hpre] at h1'
    have h2 : IntegrableOn (fun y => g (-y)) (Icc (-S.P.hi) (-S.P.lo)) volume :=
      (hmp.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).2 h1
    exact IntegrableOn.congr_fun h2 (fun y hy => by rw [abs_of_neg (by linarith [hy.2, hlo])]) measurableSet_Icc
  have hmul_bdd_E : ∀ (g w : ℝ → ℝ), IntegrableOn g S.P.E volume → ContinuousOn w S.P.E →
      IntegrableOn (fun y => g y * w y) S.P.E volume := fun g w hg hw => by
    obtain ⟨Mw, hMw⟩ := (isCompact_symE (hi := S.P.hi) hlo).exists_bound_of_continuousOn hw
    refine (hg.norm.const_mul (max Mw 0)).mono' (hg.aestronglyMeasurable.mul (hw.aestronglyMeasurable (measurableSet_symE hlo))) ?_
    filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max Mw 0)]
    exact mul_le_mul_of_nonneg_left ((hMw y hy).trans (le_max_left _ _)) (abs_nonneg _)
  have hψP_int : IntegrableOn (fun y => S.pOf κ 0 |y| * Real.sign y * S.P.φ y) S.P.E volume := by
    have h1 := hmul_bdd_E (fun y => S.pOf κ 0 |y|) (fun y => Real.sign y * S.P.φ y)
      (hint_abs_E (S.pOf κ 0) hcr.P_L2) ((continuousOn_sign_E_local hP).mul hP.φ_smooth.continuous.continuousOn)
    exact h1.congr_fun (fun y _ => by ring) (measurableSet_symE hlo)
  have hψQ_int : IntegrableOn (fun y => S.qOf κ 0 |y| * S.P.φ y) S.P.E volume :=
    hmul_bdd_E (fun y => S.qOf κ 0 |y|) S.P.φ (hint_abs_E (S.qOf κ 0) hcr.q_L2) hP.φ_smooth.continuous.continuousOn
  have hfc_cont : ∀ {g : ℝ × ℝ → ℝ}, ContinuousOn g (univ ×ˢ S.P.E) →
      ContinuousOn (fcos N n g) S.P.E ∧ ContinuousOn (fsin N n g) S.P.E := fun {g} hg => by
    have h1 := continuousOn_fModeRaw hN hP hg
    exact ⟨h1.2.1 n, h1.2.2 n⟩
  have hlim_Pa := hpair_lim _ hψP_int (fun k => fcos N n (fn k)) (fcos N n f)
    (fun k => (hfc_cont (hfn_c k)).1) (hfc_cont hf_c).1 (fun ε hε => by obtain ⟨k₀, hk₀⟩ := hcs_unif ε hε; exact ⟨k₀, fun k hk y hy => (hk₀ k hk y hy).1⟩)
  have hlim_Pb := hpair_lim _ hψP_int (fun k => fsin N n (fn k)) (fsin N n f)
    (fun k => (hfc_cont (hfn_c k)).2) (hfc_cont hf_c).2 (fun ε hε => by obtain ⟨k₀, hk₀⟩ := hcs_unif ε hε; exact ⟨k₀, fun k hk y hy => (hk₀ k hk y hy).2⟩)
  have hlim_Qa := hpair_lim _ hψQ_int (fun k => fcos N n (fn k)) (fcos N n f)
    (fun k => (hfc_cont (hfn_c k)).1) (hfc_cont hf_c).1 (fun ε hε => by obtain ⟨k₀, hk₀⟩ := hcs_unif ε hε; exact ⟨k₀, fun k hk y hy => (hk₀ k hk y hy).1⟩)
  have hlim_Qb := hpair_lim _ hψQ_int (fun k => fsin N n (fn k)) (fsin N n f)
    (fun k => (hfc_cont (hfn_c k)).2) (hfc_cont hf_c).2 (fun ε hε => by obtain ⟨k₀, hk₀⟩ := hcs_unif ε hε; exact ⟨k₀, fun k hk y hy => (hk₀ k hk y hy).2⟩)
  have hlim_re : Tendsto (fun k => S.growRe κ (fcos N n (fn k)) (fsin N n (fn k))) atTop
      (𝓝 (S.growRe κ (fcos N n f) (fsin N n f))) := by
    unfold Shear.growRe Shear.pairP Shear.pairQ
    exact (hlim_Pa.sub hlim_Qb).const_mul _
  have hlim_im : Tendsto (fun k => S.growIm κ (fcos N n (fn k)) (fsin N n (fn k))) atTop
      (𝓝 (S.growIm κ (fcos N n f) (fsin N n f))) := by
    unfold Shear.growIm Shear.pairP Shear.pairQ
    exact (hlim_Pb.add hlim_Qa).const_mul _
  exact ⟨tendsto_nhds_unique hlim_re (tendsto_const_nhds.congr fun k => (hproj k n hn).1.symm),
         tendsto_nhds_unique hlim_im (tendsto_const_nhds.congr fun k => (hproj k n hn).2.symm)⟩

/-! ### Part 6: Helpers and Main Compactness Limit Theorem `terminal_compact_limit` -/

/-- When `g` is `ContinuousOn` and `HmLe r` (`r₁ ≤ r`, `1 ≤ r₁`), its `fullGalProj` synthesis
at order `r` agrees pointwise on `univ ×ˢ P.E` with its `fullGalProj` synthesis at order `r₁`. -/
private lemma fullGalSynth_fullGalProj_eq_lower {P : Profile} (hP : P.IsStrip) {N K r₁ r : ℕ}
    (hN : 1 ≤ N) (hr₁ : 1 ≤ r₁) (hle : r₁ ≤ r) {g : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hg_c : ContinuousOn g (univ ×ˢ P.E)) (hg_hm : HmLe (N : ℝ) P r g A)
    {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    fullGalSynth N K r (fullGalProj P.lo P.hi N K r g) q =
      fullGalSynth N K r₁ (fullGalProj P.lo P.hi N K r₁ g) q := by
  obtain ⟨_, _, hExt_r⟩ := fullGalProj_props hP r (le_trans hr₁ hle)
  obtain ⟨_, _, hExt_r1⟩ := fullGalProj_props hP r₁ hr₁
  obtain ⟨h0_r, hcs_r, _, _⟩ := hExt_r (K := K) hN hA hg_c hg_hm
  obtain ⟨h0_r1, hcs_r1, _, _⟩ := hExt_r1 (K := K) hN hA hg_c (hmLeRaw_mono_order hle hg_hm)
  unfold fullGalSynth trigSumH1D
  rw [h0_r q.2 hq, h0_r1 q.2 hq]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [dite_eq_left hn]
  rw [(hcs_r ⟨n, hn⟩ q.2 hq).1, (hcs_r ⟨n, hn⟩ q.2 hq).2,
      (hcs_r1 ⟨n, hn⟩ q.2 hq).1, (hcs_r1 ⟨n, hn⟩ q.2 hq).2]

/-- Spatial Lipschitz estimate on `univ ×ˢ P.E` for any `PerX N`, `ContinuousOn`, `HmLe 3` function. -/
private lemma spatial_lipschitz_of_hmLe3 {P : Profile} (hP : P.IsStrip) :
    ∃ L_sp : ℝ, 0 ≤ L_sp ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {g : ℝ × ℝ → ℝ} {A : ℝ}, 0 ≤ A →
        PerX (N : ℝ) g → ContinuousOn g (univ ×ˢ P.E) → HmLe (N : ℝ) P 3 g A →
        ∀ p₁ ∈ (univ : Set ℝ) ×ˢ P.E, ∀ p₂ ∈ (univ : Set ℝ) ×ˢ P.E,
          |g p₁ - g p₂| ≤ L_sp * A * dist p₁ p₂ := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  obtain ⟨C₀, hC0_pos, hSob0⟩ := cyl_sobolev_Ck_embedding hlo hlt 0
  obtain ⟨C₁, hC1_pos, hSob1⟩ := cyl_sobolev_Ck_embedding hlo hlt 1
  refine ⟨max C₁ (C₀ / P.lo), by positivity, fun {N} hN {g A} hA hg_per hg_c hg_hm p₁ hp₁ p₂ hp₂ => ?_⟩
  have h0_bd : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, |g q| ≤ C₀ * A := fun q hq => by
    have h1 := (hSob0 N g A hN hA hg_per hg_c (hmLeRaw_mono_order (by omega) hg_hm)).2 0 le_rfl q hq
    rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1
  have h1_sob := hSob1 N g A hN hA hg_per hg_c hg_hm
  have h1_cd : ContDiffOn ℝ (1 : ℕ) g (univ ×ˢ P.E) := h1_sob.1
  have h1_df : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ‖fderivWithin ℝ g (univ ×ˢ P.E) q‖ ≤ C₁ * A := fun q hq => by
    have h1 := h1_sob.2 1 le_rfl q hq
    have hud : UniqueDiffWithinAt ℝ (univ ×ˢ symE P.lo P.hi) q := by
      have hudE : UniqueDiffOn ℝ (symE P.lo P.hi) := by
        intro y hy
        rw [← profile_E_eq_symE P, profile_E_eq_union hP] at hy ⊢
        rcases hy with hneg | hpos
        · exact (uniqueDiffOn_Icc (by linarith) y hneg).mono subset_union_left
        · exact (uniqueDiffOn_Icc hlt y hpos).mono subset_union_right
      exact (uniqueDiffOn_univ.prod hudE) q hq
    have heq := norm_iteratedFDerivWithin_one (𝕜 := ℝ) (f := g) hud
    rw [heq] at h1
    exact h1
  have hE := profile_E_eq_union hP
  have hcomp : ∀ (a b : ℝ) (hab : a < b) (hsub : Icc a b ⊆ P.E),
      p₁.2 ∈ Icc a b → p₂.2 ∈ Icc a b → |g p₁ - g p₂| ≤ C₁ * A * dist p₁ p₂ := fun a b hab hsub h1 h2 => by
    let U : Set (ℝ × ℝ) := univ ×ˢ Icc a b
    have hU_sub : U ⊆ univ ×ˢ P.E := Set.prod_mono subset_rfl hsub
    have hU_conv : Convex ℝ U := convex_univ.prod (convex_Icc a b)
    have hU_ud : UniqueDiffOn ℝ U := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hab)
    have hU_diff : DifferentiableOn ℝ g U := (h1_cd.mono hU_sub).differentiableOn (by simp)
    have hU_df : ∀ q ∈ U, ‖fderivWithin ℝ g U q‖ ≤ C₁ * A := fun q hq => by
      have heq : fderivWithin ℝ g U q = fderivWithin ℝ g (univ ×ˢ P.E) q :=
        fderivWithin_subset hU_sub (hU_ud q hq) ((h1_cd.differentiableOn (by simp)) q (hU_sub hq))
      rw [heq]; exact h1_df q (hU_sub hq)
    have hmv := hU_conv.norm_image_sub_le_of_norm_fderivWithin_le hU_diff hU_df
      (x := p₂) (y := p₁) ⟨trivial, h2⟩ ⟨trivial, h1⟩
    rw [Real.norm_eq_abs, ← dist_eq_norm] at hmv
    exact hmv
  have h1E : p₁.2 ∈ Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := by rw [← hE]; exact hp₁.2
  have h2E : p₂.2 ∈ Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := by rw [← hE]; exact hp₂.2
  rcases h1E with h1neg | h1pos <;> rcases h2E with h2neg | h2pos
  · exact (hcomp (-P.hi) (-P.lo) (by linarith) (by rw [hE]; exact subset_union_left) h1neg h2neg).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hA) dist_nonneg)
  · have hdy : 2 * P.lo ≤ dist p₁ p₂ := by
      have h1 : 2 * P.lo ≤ |p₁.2 - p₂.2| := by
        rw [abs_of_nonpos (by linarith [h1neg.2, h2pos.1])]; linarith [h1neg.2, h2pos.1]
      exact h1.trans (by rw [← Real.dist_eq]; exact le_max_right _ _)
    calc |g p₁ - g p₂| ≤ |g p₁| + |g p₂| := abs_sub _ _
      _ ≤ C₀ * A + C₀ * A := add_le_add (h0_bd p₁ hp₁) (h0_bd p₂ hp₂)
      _ = (C₀ / P.lo) * A * (2 * P.lo) := by field_simp [hlo.ne']; ring
      _ ≤ (C₀ / P.lo) * A * dist p₁ p₂ := mul_le_mul_of_nonneg_left hdy (by positivity)
      _ ≤ max C₁ (C₀ / P.lo) * A * dist p₁ p₂ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hA) dist_nonneg
  · have hdy : 2 * P.lo ≤ dist p₁ p₂ := by
      have h1 : 2 * P.lo ≤ |p₁.2 - p₂.2| := by
        rw [abs_of_nonneg (by linarith [h1pos.1, h2neg.2])]; linarith [h1pos.1, h2neg.2]
      exact h1.trans (by rw [← Real.dist_eq]; exact le_max_right _ _)
    calc |g p₁ - g p₂| ≤ |g p₁| + |g p₂| := abs_sub _ _
      _ ≤ C₀ * A + C₀ * A := add_le_add (h0_bd p₁ hp₁) (h0_bd p₂ hp₂)
      _ = (C₀ / P.lo) * A * (2 * P.lo) := by field_simp [hlo.ne']; ring
      _ ≤ (C₀ / P.lo) * A * dist p₁ p₂ := mul_le_mul_of_nonneg_left hdy (by positivity)
      _ ≤ max C₁ (C₀ / P.lo) * A * dist p₁ p₂ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hA) dist_nonneg
  · exact (hcomp P.lo P.hi hlt (by rw [hE]; exact subset_union_right) h1pos h2pos).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hA) dist_nonneg)

/-- Wrap `x : ℝ` modulo `2 * π * N` into `[0, 2 * π * N]`. -/
private noncomputable def wrapX (N : ℕ) (x : ℝ) : ℝ :=
  x - (2 * π * (N : ℝ)) * (⌊x / (2 * π * (N : ℝ))⌋ : ℝ)

private lemma wrapX_mem {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    wrapX N x ∈ Icc (0 : ℝ) (2 * π * (N : ℝ)) := by
  have hT : (0 : ℝ) < 2 * π * (N : ℝ) := by positivity
  unfold wrapX
  constructor
  · have h1 := Int.floor_le (x / (2 * π * (N : ℝ)))
    have h2 := (le_div_iff₀ hT).1 h1
    linarith
  · have h1 := Int.lt_floor_add_one (x / (2 * π * (N : ℝ)))
    have h2 := (div_lt_iff₀ hT).1 h1
    linarith

private lemma wrapX_add_period {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    wrapX N (x + 2 * π * (N : ℝ)) = wrapX N x := by
  have hT : (0 : ℝ) < 2 * π * (N : ℝ) := by positivity
  unfold wrapX
  have hdiv : (x + 2 * π * (N : ℝ)) / (2 * π * (N : ℝ)) = x / (2 * π * (N : ℝ)) + 1 := by
    field_simp [hT.ne']
  rw [hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]
  ring

private lemma perX_wrapX {N : ℕ} {g : ℝ × ℝ → ℝ} (hg : PerX (N : ℝ) g) (p : ℝ × ℝ) :
    g (wrapX N p.1, p.2) = g p := by
  have hper : Function.Periodic (fun x => g (x, p.2)) (2 * π * (N : ℝ)) := fun x => hg (x, p.2)
  have hsub := hper.sub_int_mul_eq (x := p.1) (⌊p.1 / (2 * π * (N : ℝ))⌋)
  simpa [wrapX, mul_comm] using hsub

/-- Strong operator topology measurability: if `τ ↦ A τ V` is `AEStronglyMeasurable` for each `V`
and `U : C(Icc a b, E)` is continuous, then `τ ↦ A τ (U (projIcc τ))` is `AEStronglyMeasurable`. -/
private lemma aestronglyMeasurable_clm_comp_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {A : ℝ → E →L[ℝ] E}
    (hA_sot : ∀ V : E, AEStronglyMeasurable (fun τ => A τ V) (volume.restrict (Icc a b)))
    (U : C(Icc a b, E)) :
    AEStronglyMeasurable (fun τ => A τ (U (Set.projIcc a b hab τ))) (volume.restrict (Icc a b)) := by
  let u : ℝ → E := fun τ => U (Set.projIcc a b hab τ)
  have hu_sm : StronglyMeasurable u := (U.continuous.comp continuous_projIcc).stronglyMeasurable
  obtain ⟨s_seq, hs_lim⟩ : ∃ s_seq : ℕ → SimpleFunc ℝ E, ∀ τ, Tendsto (fun j => s_seq j τ) atTop (𝓝 (u τ)) :=
    ⟨hu_sm.approx, hu_sm.tendsto_approx⟩
  have hj_m : ∀ j : ℕ, AEStronglyMeasurable (fun τ => A τ (s_seq j τ)) (volume.restrict (Icc a b)) := fun j => by
    classical
    have hdec : (fun τ => A τ (s_seq j τ)) = fun τ => ∑ val ∈ (s_seq j).range,
        ((s_seq j ⁻¹' {val}).indicator (fun _ => (1 : ℝ)) τ) • A τ val := by
      funext τ
      rw [Finset.sum_eq_single (s_seq j τ)]
      · simp [Set.indicator]
      · intro val _ hne
        have hnot : τ ∉ s_seq j ⁻¹' {val} := fun h => hne (Set.mem_singleton_iff.1 h).symm
        simp [Set.indicator_of_notMem hnot]
      · intro hnot; exact absurd ((s_seq j).mem_range_self τ) hnot
    rw [hdec]
    exact Finset.aestronglyMeasurable_fun_sum _ fun val _ =>
      ((measurable_const.indicator ((s_seq j).measurableSet_fiber val)).aestronglyMeasurable).smul (hA_sot val)
  refine aestronglyMeasurable_of_tendsto_ae atTop hj_m ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ _
  exact ((A τ).continuous.tendsto (u τ)).comp (hs_lim τ)

/-- **Mild-solution limit step**: passes `k → ∞` in the Galerkin mild integral equation using
`fullGal_tail_abs_le` + `lateRHSFn_sub_eq` + `lateRHSFn_c_and_bd_of_hmLe` + `hmLe3_of_unif_and_hmLe6`
+ Dominated Convergence. -/
private lemma mildSol_of_galerkin_limit (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (m : ℕ) (_hm : 8 ≤ m) (C₀ : ℝ) (_hC₀ : 0 ≤ C₀)
    {C_rhs L_rhs L_lin : ℝ} (hCrhs : 0 < C_rhs)
    (hRhs : ∀ {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {N : ℕ} {rf : LateRefData} {ε B_f : ℝ}
      {g : ℝ → ℝ × ℝ → ℝ},
      L_rhs ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv →
      1 ≤ N → 0 ≤ ε → ε ≤ 1 / lv.L ^ 28 → 0 ≤ B_f →
      rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ ε →
      (∀ τ ∈ Icc (lv.se lamf) 0, PerX (N : ℝ) (g τ) ∧ ContinuousOn (g τ) (univ ×ˢ S.P.E) ∧
        HmLe (N : ℝ) S.P 3 (g τ) B_f) →
      ∀ τ ∈ Icc (lv.se lamf) 0,
        (∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
          DifferentiableAt ℝ (fun x => graphAZ ϱ rf.k S.P (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (x, p.2)) p.1) ∧
        ContinuousOn (lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr (fun _ _ => 0) τ (g τ)) (univ ×ˢ S.P.E) ∧
        ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
          |lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr (fun _ _ => 0) τ (g τ) p| ≤ C_rhs * B_f)
    (hLin : ∀ {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {N : ℕ} {rf : LateRefData} {ε : ℝ}
      {F : ℝ → ℝ × ℝ → ℝ} {f₁ f₂ : ℝ × ℝ → ℝ},
      L_lin ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv →
      1 ≤ N → 0 ≤ ε → ε ≤ 1 / lv.L ^ 28 →
      rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ ε →
      PerX (N : ℝ) f₁ → ContDiffOn ℝ (1 : ℕ) f₁ (univ ×ˢ S.P.E) →
      PerX (N : ℝ) f₂ → ContDiffOn ℝ (1 : ℕ) f₂ (univ ×ˢ S.P.E) →
      ∀ τ ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ f₁ p -
          lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ f₂ p =
        lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr (fun _ _ => 0) τ (fun r => f₁ r - f₂ r) p)
    {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {N i : ℕ} {rf : LateRefData}
    {ε B_hi M_G : ℝ} {F f : ℝ → ℝ × ℝ → ℝ}
    (hL_rhs : L_rhs ≤ lv.L) (hL_lin : L_lin ≤ lv.L) (hlv : LevelOK lv) (hT : Tuned S lv.L lamf q Pv)
    (hN : 1 ≤ N) (_hi : i = m - 1 ∨ i = m) (hε0 : 0 ≤ ε) (hε28 : ε ≤ 1 / lv.L ^ 28)
    (hrf : rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ ε)
    (hBhi : 0 ≤ B_hi) (hMG : 0 ≤ M_G)
    (φ : ℕ → ℕ) (hφ_mono : StrictMono φ) (hφ_pos : ∀ k, 1 ≤ φ k)
    (u_seq : ℕ → ℝ → ℝ × ℝ → ℝ) (projG_seq : ℕ → ℝ → ℝ × ℝ → ℝ)
    (hu_per : ∀ k, ∀ τ ∈ Icc (lv.se lamf) 0, PerX (N : ℝ) (u_seq k τ))
    (hu_c : ∀ k, ∀ τ ∈ Icc (lv.se lamf) 0, ContinuousOn (u_seq k τ) (univ ×ˢ S.P.E))
    (hu_hm6 : ∀ k, ∀ τ ∈ Icc (lv.se lamf) 0, HmLe (N : ℝ) S.P 6 (u_seq k τ) B_hi)
    (hf_per : ∀ τ ∈ Icc (lv.se lamf) 0, PerX (N : ℝ) (f τ))
    (hf_c : ∀ τ ∈ Icc (lv.se lamf) 0, ContinuousOn (f τ) (univ ×ˢ S.P.E))
    (hf_hm6 : ∀ τ ∈ Icc (lv.se lamf) 0, HmLe (N : ℝ) S.P 6 (f τ) B_hi)
    (hunif : ∀ δ > 0, ∃ k₀, ∀ k ≥ k₀, ∀ τ ∈ Icc (lv.se lamf) 0, ∀ p ∈ (univ : Set ℝ) ×ˢ S.P.E,
      |u_seq k τ p - f τ p| ≤ δ)
    (hG_props : ∀ k, ∀ τ ∈ Icc (lv.se lamf) 0,
      let G := lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ (u_seq k τ)
      ContinuousOn G (univ ×ˢ S.P.E) ∧
      (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → G (p.1 + 2 * π * (N : ℝ), p.2) = G p) ∧
      HmLe (N : ℝ) S.P 3 G M_G ∧
      (∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        projG_seq k τ p = fullGalSynth N (φ k) 2
          (fullGalProj S.P.lo S.P.hi N (φ k) 2 (fun r => if r.2 ∈ S.P.E then G r else 0)) p))
    (hprojG_m : ∀ k, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      AEStronglyMeasurable (fun τ => projG_seq k τ p) (volume.restrict (Icc (lv.se lamf) 0)))
    (hprojG_bd : ∀ k, ∀ τ ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      |projG_seq k τ p| ≤ M_G)
    (hgal_int : ∀ k, ∀ s₁ ∈ Icc (lv.se lamf) 0, ∀ s₂ ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      u_seq k s₂ p - u_seq k s₁ p = ∫ τ in s₁..s₂, projG_seq k τ p) :
    MildSol S.P (Icc (lv.se lamf) 0)
      (lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F) f := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  let J := Icc (lv.se lamf) 0
  obtain ⟨_, _, hSob1⟩ := cyl_sobolev_Ck_embedding hlo hlt 1
  let c1 : ℝ := (S.P.hi - S.P.lo)⁻¹ * √(S.P.hi - S.P.lo) + √(S.P.hi - S.P.lo)
  -- Key pointwise convergence: `projG_seq k τ p → lateRHSFn ... F τ (f τ) p` for EVERY `τ ∈ J`, `p.2 ∈ S.P.E`!
  have hrhs_tend : ∀ τ ∈ J, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      Tendsto (fun k => projG_seq k τ p) atTop
        (𝓝 (lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ (f τ) p)) := by
    intro τ hτ p hp
    rw [Metric.tendsto_atTop]
    intro η hη
    -- Term 1 (`|projG_k τ p - G_k τ p| ≤ 2√2 c₁ (N / φ k) M_G < η / 2`):
    have hK_tend : Tendsto (fun k => ((φ k : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
    have hK_ev : ∀ᶠ k in atTop, 2 * √2 * c1 * ((N : ℝ) / ((φ k : ℕ) : ℝ)) * M_G < η / 2 := by
      have h0 : Tendsto (fun k => 2 * √2 * c1 * ((N : ℝ) / ((φ k : ℕ) : ℝ)) * M_G) atTop (𝓝 0) := by
        have hinv : Tendsto (fun k => (N : ℝ) / ((φ k : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hK_tend
        simpa using ((hinv.const_mul (2 * √2 * c1)).mul_const M_G)
      exact (tendsto_order.1 h0).2 (η / 2) (by positivity)
    obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 hK_ev
    -- Term 2 (`|G_k τ p - G_lim τ p| ≤ C_rhs * δ_hm3 < η / 2` via `hmLe3_of_unif_and_hmLe6`):
    let δ_hm3 : ℝ := η / (2 * (C_rhs + 1))
    have hδhm3_pos : 0 < δ_hm3 := by dsimp only [δ_hm3]; positivity
    obtain ⟨δ, hδ_pos, hInterp3⟩ := hmLe3_of_unif_and_hmLe6 hP hN (by positivity : 0 ≤ 14 * B_hi) δ_hm3 hδhm3_pos
    obtain ⟨k₂, hk₂⟩ := hunif δ hδ_pos
    refine ⟨max k₁ k₂, fun k hk => ?_⟩
    have hgk1 : k₁ ≤ k := (le_max_left _ _).trans hk
    have hgk2 : k₂ ≤ k := (le_max_right _ _).trans hk
    rw [Real.dist_eq]
    obtain ⟨hGc, hGper, hGhm3, hGproj⟩ := hG_props k τ hτ
    -- Wrap `G` by `0` outside `S.P.E` so it is globally `PerX N`:
    let Gext : ℝ × ℝ → ℝ := fun r => if r.2 ∈ S.P.E then
      lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ (u_seq k τ) r else 0
    have hGext_per : PerX (N : ℝ) Gext := fun r => by
      dsimp only [Gext]; by_cases hr : r.2 ∈ S.P.E
      · simp only [hr, ↓reduceIte]; exact hGper r hr
      · simp [hr]
    have hGext_c : ContinuousOn Gext (univ ×ˢ S.P.E) :=
      hGc.congr fun r hr => by dsimp only [Gext]; rw [ite_eq_left_iff.2 fun h => absurd hr.2 h]
    have hGext_hm3 : HmLe (N : ℝ) S.P 3 Gext M_G :=
      hmLe_congr_onE hP (fun r hr => by dsimp only [Gext]; rw [ite_eq_left_iff.2 fun h => absurd hr h]) hGhm3
    have hterm1 : |projG_seq k τ p - lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ (u_seq k τ) p| < η / 2 := by
      rw [hGproj p hp, abs_sub_comm]
      have htail := fullGal_tail_abs_le hP hN (hφ_pos k) hMG hGext_per hGext_c hGext_hm3 p hp
      have hGext_p : Gext p = lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ (u_seq k τ) p := by
        dsimp only [Gext]; rw [ite_eq_left_iff.2 fun h => absurd hp h]
      rw [hGext_p] at htail
      exact htail.trans_lt (hk₁ k hgk1)
    -- Term 2 via `lateRHSFn_sub_eq` + `lateRHSFn_c_and_bd_of_hmLe` + `hmLe3_of_unif_and_hmLe6`:
    have hu_cd1 : ContDiffOn ℝ (1 : ℕ) (u_seq k τ) (univ ×ˢ S.P.E) :=
      (hSob1 N _ B_hi hN hBhi (hu_per k τ hτ) (hu_c k τ hτ) (hmLeRaw_mono_order (by omega) (hu_hm6 k τ hτ))).1
    have hf_cd1 : ContDiffOn ℝ (1 : ℕ) (f τ) (univ ×ˢ S.P.E) :=
      (hSob1 N _ B_hi hN hBhi (hf_per τ hτ) (hf_c τ hτ) (hmLeRaw_mono_order (by omega) (hf_hm6 τ hτ))).1
    have hdiff_sub := hLin (F := F) hL_lin hlv hT hN hε0 hε28 hrf (hu_per k τ hτ) hu_cd1 (hf_per τ hτ) hf_cd1 τ hτ p hp
    have hdiff_hm6 : ∀ τ' ∈ J, HmLe (N : ℝ) S.P 6 (fun r => u_seq k τ' r - f τ' r) (14 * B_hi) := fun τ' hτ' => by
      have hneg : HmLe (N : ℝ) S.P 6 (fun r => -f τ' r) B_hi := by
        have h := hmLeRaw_smul (-1 : ℝ) hBhi (hf_hm6 τ' hτ')
        rw [abs_neg, abs_one, one_mul] at h
        exact hmLe_congr_onE hP (fun r _ => by ring) h
      have hsum := hmLe_add_cont hP hBhi hBhi (hu_c k τ' hτ') (hf_c τ' hτ').neg (hu_hm6 k τ' hτ') hneg
      refine hmLe_congr_onE hP (fun r _ => by simp only [Pi.neg_apply]; ring)
        (hmLeRaw_mono_bound (by positivity) ?_ hsum)
      norm_num; linarith
    have hdiff_hm3 : ∀ τ' ∈ J, HmLe (N : ℝ) S.P 3 (fun r => u_seq k τ' r - f τ' r) δ_hm3 := fun τ' hτ' =>
      hInterp3 (fun r => by rw [hu_per k τ' hτ' r, hf_per τ' hτ' r])
        ((hu_c k τ' hτ').sub (hf_c τ' hτ')) (hdiff_hm6 τ' hτ') (fun r hr => hk₂ k hgk2 τ' hτ' r hr)
    have hterm2_bd := (hRhs hL_rhs hlv hT hN hε0 hε28 hδhm3_pos.le hrf (fun τ' hτ' =>
      ⟨fun r => by simp only [Pi.sub_apply]; rw [hu_per k τ' hτ' r, hf_per τ' hτ' r],
       (hu_c k τ' hτ').sub (hf_c τ' hτ'), hdiff_hm3 τ' hτ'⟩) τ hτ).2.2 p hp
    have hterm2 : |lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ (u_seq k τ) p -
        lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ (f τ) p| < η / 2 := by
      rw [hdiff_sub]
      refine hterm2_bd.trans_lt ?_
      calc C_rhs * δ_hm3 < (C_rhs + 1) * δ_hm3 := mul_lt_mul_of_pos_right (by linarith) hδhm3_pos
        _ = η / 2 := by dsimp only [δ_hm3]; field_simp [(by linarith : C_rhs + 1 ≠ 0)]
    have htri : |projG_seq k τ p - lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ (f τ) p| ≤
        |projG_seq k τ p - lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ (u_seq k τ) p| +
        |lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ (u_seq k τ) p -
          lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ (f τ) p| := by
      have h := abs_add_le
        (projG_seq k τ p - lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ (u_seq k τ) p)
        (lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ (u_seq k τ) p -
          lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ (f τ) p)
      simpa only [sub_add_sub_cancel] using h
    linarith
  -- Dominated Convergence for `MildSol`:
  intro s₁ hs₁ s₂ hs₂ p hp
  have hsub : uIcc s₁ s₂ ⊆ J := uIcc_subset_Icc hs₁ hs₂
  have hlim_m : AEStronglyMeasurable
      (fun τ => lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ (f τ) p)
      (volume.restrict (uIoc s₁ s₂)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun k => (hprojG_m k p hp).mono_set (Ioc_subset_Icc_self.trans hsub)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact hrhs_tend τ (hsub (Ioc_subset_Icc_self hτ)) p hp
  have hlim_bd : ∀ τ ∈ J, |lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ (f τ) p| ≤ M_G := fun τ hτ =>
    le_of_tendsto (hrhs_tend τ hτ p hp).abs (Eventually.of_forall fun k => hprojG_bd k τ hτ p hp)
  have hlim_ii : IntervalIntegrable
      (fun τ => lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ (f τ) p) volume s₁ s₂ := by
    refine ⟨?_, ?_⟩
    · refine ((integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M_G)).mono'
        (hlim_m.mono_set Ioc_subset_uIoc) ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      rw [Real.norm_eq_abs]; exact hlim_bd τ (hsub (Ioc_subset_Icc_self (Ioc_subset_uIoc hτ)))
    · refine ((integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M_G)).mono'
        (hlim_m.mono_set Ioc_subset_uIoc') ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      rw [Real.norm_eq_abs]; exact hlim_bd τ (hsub (Ioc_subset_Icc_self (Ioc_subset_uIoc' hτ)))
  have hint_lim : Tendsto (fun k => ∫ τ in s₁..s₂, projG_seq k τ p) atTop
      (𝓝 (∫ τ in s₁..s₂, lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ (f τ) p)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M_G)
      (Eventually.of_forall fun k => (hprojG_m k p hp).mono_set (Ioc_subset_Icc_self.trans hsub))
      (Eventually.of_forall fun k => Eventually.of_forall fun τ hτ => by
        rw [Real.norm_eq_abs]; exact hprojG_bd k τ (hsub (Ioc_subset_Icc_self hτ)) p hp)
      intervalIntegrable_const (Eventually.of_forall fun τ hτ =>
        hrhs_tend τ (hsub (Ioc_subset_Icc_self hτ)) p hp)
  have hlhs_lim : Tendsto (fun k => u_seq k s₂ p - u_seq k s₁ p) atTop (𝓝 (f s₂ p - f s₁ p)) := by
    have hpt : ∀ s ∈ J, Tendsto (fun k => u_seq k s p) atTop (𝓝 (f s p)) := fun s hs => by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨k₀, hk₀⟩ := hunif (ε / 2) (by positivity)
      exact ⟨k₀, fun k hk => by rw [Real.dist_eq]; exact (hk₀ k hk s hs p ⟨trivial, hp⟩).trans_lt (by linarith)⟩
    exact (hpt s₂ hs₂).sub (hpt s₁ hs₁)
  have hint_eq := tendsto_nhds_unique hlhs_lim
    (hint_lim.congr fun k => (hgal_int k s₁ hs₁ s₂ hs₂ p hp).symm)
  exact ⟨hlim_ii, hint_eq⟩

/-- Finite-sum `Tendsto` helper. -/
private lemma tendsto_finset_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k => ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    have h1 : (fun k => ∑ i ∈ insert x t, f i k) = fun k => f x k + ∑ i ∈ t, f i k :=
      funext fun k => Finset.sum_insert hx
    rw [h1, Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Two functions agreeing on `univ ×ˢ P.E` have identical `fullGalSynth (fullGalProj ·)` on `P.E`. -/
private lemma fullGalSynth_fullGalProj_congr {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) {G₁ G₂ : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hG₁_c : ContinuousOn G₁ (univ ×ˢ P.E)) (hG₁_hm : HmLe (N : ℝ) P r G₁ A)
    (hG₂_c : ContinuousOn G₂ (univ ×ˢ P.E)) (hG₂_hm : HmLe (N : ℝ) P r G₂ A)
    (heq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → G₁ p = G₂ p)
    {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    fullGalSynth N K r (fullGalProj P.lo P.hi N K r G₁) q =
      fullGalSynth N K r (fullGalProj P.lo P.hi N K r G₂) q := by
  obtain ⟨_, _, hExt⟩ := fullGalProj_props hP r hr
  obtain ⟨h0a, hcsa, _, _⟩ := hExt (K := K) hN hA hG₁_c hG₁_hm
  obtain ⟨h0b, hcsb, _, _⟩ := hExt (K := K) hN hA hG₂_c hG₂_hm
  have h0_eq : fMode0Raw N G₁ q.2 = fMode0Raw N G₂ q.2 := by
    unfold fMode0Raw; congr 1; exact intervalIntegral.integral_congr fun x _ => heq (x, q.2) hq
  have hc_eq : ∀ n, fModeCosRaw N n G₁ q.2 = fModeCosRaw N n G₂ q.2 := fun n => by
    unfold fModeCosRaw; congr 1
    exact intervalIntegral.integral_congr fun x _ => congrArg (· * Real.cos _) (heq (x, q.2) hq)
  have hs_eq : ∀ n, fModeSinRaw N n G₁ q.2 = fModeSinRaw N n G₂ q.2 := fun n => by
    unfold fModeSinRaw; congr 1
    exact intervalIntegral.integral_congr fun x _ => congrArg (· * Real.sin _) (heq (x, q.2) hq)
  unfold fullGalSynth trigSumH1D
  rw [h0a q.2 hq, h0b q.2 hq, h0_eq]
  congr 1; refine Finset.sum_congr rfl fun n hn => ?_
  simp only [dite_eq_left hn]
  rw [(hcsa ⟨n, hn⟩ q.2 hq).1, (hcsa ⟨n, hn⟩ q.2 hq).2,
      (hcsb ⟨n, hn⟩ q.2 hq).1, (hcsb ⟨n, hn⟩ q.2 hq).2, hc_eq n, hs_eq n]

/-- **Lower semicontinuity of `HmLe 0 (ranP S lamf N Ap α β) M`** under coefficient convergence
`(α_k n, β_k n) → (α n, β n)` for all `n`, proved directly from `ranP_L2_sq_and_hmLe0` at fixed `K₀`! -/
private lemma hmLe0_ranP_of_tendsto_coeffs {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {lv : Level} {lamf : ℝ} {N i : ℕ} {Ap : Finset ℕ} {M : ℝ}
    (hN : 1 ≤ N) (hi1 : 1 ≤ i) (hlamf : 0 < lamf) (hLpos : 0 < lv.L)
    (hlamf_ge : (2 / 3 : ℝ) * S.lamC ≤ lamf)
    (hμ0 : 0 < (lv.L ^ 12)⁻¹) (hμ : (lv.L ^ 12)⁻¹ < 1 / 4)
    (hAp : ApStrict S lv lamf N Ap) (hM : 0 ≤ M)
    (lift₀ : (ℕ → ℝ) → (ℕ → ℝ) → FullGalH S.P.lo S.P.hi (max (3 * N / 2) 1) i)
    (hlift_eq : ∀ a b, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      fullGalSynth N (max (3 * N / 2) 1) i (lift₀ a b) p = liftZ S lamf N Ap a b p)
    (hlift_supp : ∀ a b, (lift₀ a b).1 = 0 ∧
      ∀ n : {n : ℕ // n ∈ Finset.Icc 1 (max (3 * N / 2) 1)}, n.1 ∉ Ap → (lift₀ a b).2 n = 0)
    (αk βk : ℕ → ℕ → ℝ) (α β : ℕ → ℝ)
    (hlim : ∀ n : ℕ, Tendsto (fun k => αk k n) atTop (𝓝 (α n)) ∧ Tendsto (fun k => βk k n) atTop (𝓝 (β n)))
    (hbd : ∀ k, HmLe (N : ℝ) S.P 0 (ranP S lamf N Ap (αk k) (βk k)) M) :
    HmLe (N : ℝ) S.P 0 (ranP S lamf N Ap α β) M := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hle := hP.lo_lt_hi.le
  let K₀ : ℕ := max (3 * N / 2) 1
  have hK32 : 3 * N / 2 ≤ K₀ := le_max_left _ _
  have hprod_sq : ∀ {E F : Type} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
      (x : WithLp 2 (E × F)), ‖x‖ ^ 2 = ‖x.ofLp.1‖ ^ 2 + ‖x.ofLp.2‖ ^ 2 := fun x => by
    rw [WithLp.prod_norm_eq_of_L2, Real.sq_sqrt (by positivity)]; rfl
  have htoPair_sq : ∀ cs : ModeH S.P, ‖toPair12CLM hP cs‖ ^ 2 = ‖cs‖ ^ 2 := fun cs => by
    unfold toPair12CLM
    change ‖WithLp.toLp 2
      (WithLp.toLp 2 (evenPartCLM hlo hle cs.ofLp.2, oddPartCLM hlo hle cs.ofLp.1),
       WithLp.toLp 2 (evenPartCLM hlo hle cs.ofLp.1, -(oddPartCLM hlo hle cs.ofLp.2)))‖ ^ 2 = ‖cs‖ ^ 2
    rw [hprod_sq, hprod_sq, hprod_sq, hprod_sq]
    dsimp only [WithLp.ofLp_toLp]
    rw [norm_neg]
    have h1 := evenPart_oddPart_norm_sq_add hlo hle cs.ofLp.1
    have h2 := evenPart_oddPart_norm_sq_add hlo hle cs.ofLp.2
    linarith
  have hcrit_of : ∀ n ∈ Ap, ∃ z' q' P', S.IsCritical (lamf * (n : ℝ) / (N : ℝ)) 0 z' q' P' := fun n hn => by
    have hh_pos : 0 < lv.h lamf := by unfold Level.h; positivity
    have hsig_pos : 0 < S.sigma (lamf * (n : ℝ) / (N : ℝ)) 0 := lt_trans hh_pos ((hAp n).1 hn).2
    by_contra hno
    have hz0 : S.zOf (lamf * (n : ℝ) / (N : ℝ)) 0 = 0 := by
      unfold Shear.zOf; exact dite_eq_right_iff.2 fun h => absurd h hno
    have hs0 : S.sigma (lamf * (n : ℝ) / (N : ℝ)) 0 = 0 := by unfold Shear.sigma; rw [hz0, mul_zero]
    linarith
  have hB_norm_sq : ∀ (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K₀) (a b : ℕ → ℝ),
      ‖fullGalToModeVec hP K₀ i B hB (lift₀ a b)‖ ^ 2 =
        ∑ n : {n : ℕ // n ∈ B},
          if h : n.1 ∈ Ap then
            (a n.1 ^ 2 + b n.1 ^ 2) * ‖critVecPlus (S.isCritical_choice (lamf * (n.1 : ℝ) / (N : ℝ)) 0 (hcrit_of n.1 h))‖ ^ 2
          else 0 := fun B hB a b => by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hlift_p := liftZ_fullGalToModeVec_projPlus hS hN hi1 hlamf hB hAp a b (lift₀ a b) (hlift_eq a b)
    by_cases hn : n.1 ∈ Ap
    · simp only [dite_eq_left hn]
      rw [← htoPair_sq]
      set hcr := S.isCritical_choice (lamf * (n.1 : ℝ) / (N : ℝ)) 0 (hcrit_of n.1 hn)
      have hp := hlift_p.2 n hn hcr
      rw [hprod_sq, hp.1, hp.2.1, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_neg, mul_pow, mul_pow, sq_abs, sq_abs]
      ring
    · simp only [dite_eq_right hn]
      have h0 : (fullGalToModeVec hP K₀ i B hB (lift₀ a b)).ofLp n = 0 := by
        have h1 : (lift₀ a b).2 ⟨n.1, hB n.2⟩ = 0 := (hlift_supp a b).2 ⟨n.1, hB n.2⟩ hn
        unfold fullGalToModeVec
        change WithLp.toLp 2 (wtdH1DCLM hP i ((lift₀ a b).2 ⟨n.1, hB n.2⟩).1,
          wtdH1DCLM hP i ((lift₀ a b).2 ⟨n.1, hB n.2⟩).2) = 0
        rw [h1]; simp
      rw [h0, norm_zero, sq, mul_zero]
  let T := bandTFinset N (lv.L ^ 12)⁻¹
  let O := bandOposFinset N (lv.L ^ 12)⁻¹
  have hT_sub := bandTFinset_subset_Icc hN hμ0 hμ hK32
  have hO_sub := bandOposFinset_subset_Icc (μ := (lv.L ^ 12)⁻¹) hK32
  have hB_tend : ∀ (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K₀),
      Tendsto (fun k => ‖fullGalToModeVec hP K₀ i B hB (lift₀ (αk k) (βk k))‖ ^ 2) atTop
        (𝓝 (‖fullGalToModeVec hP K₀ i B hB (lift₀ α β)‖ ^ 2)) := fun B hB => by
    simp_rw [hB_norm_sq B hB]
    refine tendsto_finset_sum_local Finset.univ fun n _ => ?_
    by_cases hn : n.1 ∈ Ap
    · simp only [dite_eq_left hn]
      exact ((((hlim n.1).1.pow 2).add ((hlim n.1).2.pow 2))).mul_const _
    · simp only [dite_eq_right hn]; exact tendsto_const_nhds
  have hL2_tend : Tendsto (fun k => ∫ q, ranP S lamf N Ap (αk k) (βk k) q ^ 2 ∂(cylMeasure (N : ℝ) S.P)) atTop
      (𝓝 (∫ q, ranP S lamf N Ap α β q ^ 2 ∂(cylMeasure (N : ℝ) S.P))) := by
    have heq_k : ∀ k, (∫ q, ranP S lamf N Ap (αk k) (βk k) q ^ 2 ∂(cylMeasure (N : ℝ) S.P)) =
        (π * (N : ℝ)) * (‖fullGalToModeVec hP K₀ i T hT_sub (lift₀ (αk k) (βk k))‖ ^ 2 +
          ‖fullGalToModeVec hP K₀ i O hO_sub (lift₀ (αk k) (βk k))‖ ^ 2) := fun k =>
      (ranP_L2_sq_and_hmLe0 hS hN hi1 hlamf hLpos hlamf_ge hμ0 hμ hK32 hAp
        (αk k) (βk k) (lift₀ (αk k) (βk k)) (hlift_eq _ _) (hlift_supp _ _)).1
    have heq_lim : (∫ q, ranP S lamf N Ap α β q ^ 2 ∂(cylMeasure (N : ℝ) S.P)) =
        (π * (N : ℝ)) * (‖fullGalToModeVec hP K₀ i T hT_sub (lift₀ α β)‖ ^ 2 +
          ‖fullGalToModeVec hP K₀ i O hO_sub (lift₀ α β)‖ ^ 2) :=
      (ranP_L2_sq_and_hmLe0 hS hN hi1 hlamf hLpos hlamf_ge hμ0 hμ hK32 hAp
        α β (lift₀ α β) (hlift_eq _ _) (hlift_supp _ _)).1
    simp_rw [heq_k, heq_lim]
    exact ((hB_tend T hT_sub).add (hB_tend O hO_sub)).const_mul _
  have hL2_le : (∫ q, ranP S lamf N Ap α β q ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤ M ^ 2 :=
    le_of_tendsto hL2_tend (Eventually.of_forall fun k => (L2_sq_of_hmLe0 hP hN hM (hbd k)).2)
  have hran_hm := (ranP_L2_sq_and_hmLe0 hS hN hi1 hlamf hLpos hlamf_ge hμ0 hμ hK32 hAp
    α β (lift₀ α β) (hlift_eq _ _) (hlift_supp _ _)).2
  have hran_mem := (L2_sq_of_hmLe0 hP hN (by positivity) hran_hm).1
  exact hmLe0_of_L2_sq hP hN hM hran_mem hL2_le

/-- Per-`K` uniform RHS bounds and Galerkin difference identities for `terminal_compact_limit`. -/
private lemma galerkin_rhs_and_diff (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (m : ℕ) (hm : 8 ≤ m) (C₀ : ℝ) (_hC₀ : 0 ≤ C₀)
    {C_op L_op C_sob0 : ℝ} (hCop_pos : 0 < C_op) (_hCsob0_pos : 0 < C_sob0)
    (hOp : ∀ {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {N i : ℕ} {rf : LateRefData} {ε : ℝ},
      L_op ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv →
      1 ≤ N → (i = m - 1 ∨ i = m) → 0 ≤ ε → ε ≤ 1 / lv.L ^ 28 →
      rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ ε →
      ∀ {K : ℕ} (U : FullGalH S.P.lo S.P.hi K i) {A : ℝ}, 0 ≤ A →
        HmLe (N : ℝ) S.P i (fullGalSynth N K i U) A →
        ∀ τ ∈ Icc (lv.se lamf) 0,
          let G := fun p =>
            linF ϱ rf.k S.P (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (fullGalSynth N K i U) p -
              rf.cr τ p * dxFn (fullGalSynth N K i U) p
          ContinuousOn G (univ ×ˢ S.P.E) ∧
          (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → G (p.1 + 2 * π * (N : ℝ), p.2) = G p) ∧
          HmLe (N : ℝ) S.P (i - 1) G (C_op * A) ∧
          (∃ A_K : ℝ, 0 ≤ A_K ∧ HmLe (N : ℝ) S.P i G A_K))
    (hSob0 : ∀ (N : ℕ) (f : ℝ × ℝ → ℝ) (A : ℝ),
      1 ≤ N → 0 ≤ A → PerXRaw (N : ℝ) f → ContinuousOn f (univ ×ˢ symE S.P.lo S.P.hi) →
        HmLeRaw (N : ℝ) S.P.lo S.P.hi (0 + 2) f A →
        ContDiffOn ℝ (0 : ℕ) f (univ ×ˢ symE S.P.lo S.P.hi) ∧
          ∀ r ≤ 0, ∀ q ∈ univ ×ˢ symE S.P.lo S.P.hi,
            ‖iteratedFDerivWithin ℝ r f (univ ×ˢ symE S.P.lo S.P.hi) q‖ ≤ C_sob0 * A)
    {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {N K i : ℕ} {rf : LateRefData}
    {ε B_hi B_F : ℝ} {F : ℝ → ℝ × ℝ → ℝ}
    (hL_op : L_op ≤ lv.L) (hlv : LevelOK lv) (hT : Tuned S lv.L lamf q Pv)
    (hN : 1 ≤ N) (hi : i = m - 1 ∨ i = m) (hε0 : 0 ≤ ε) (hε28 : ε ≤ 1 / lv.L ^ 28)
    (hrf : rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ ε)
    (hBhi : 0 ≤ B_hi) (hBF : 0 ≤ B_F)
    (hF_per : ∀ τ ∈ Icc (lv.se lamf) 0, PerX (N : ℝ) (F τ))
    (hF_c : ∀ τ ∈ Icc (lv.se lamf) 0, ContinuousOn (F τ) (univ ×ˢ S.P.E))
    (hF_meas : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → AEStronglyMeasurable (fun τ => F τ p) (volume.restrict (Icc (lv.se lamf) 0)))
    (hF_hm : ∀ τ ∈ Icc (lv.se lamf) 0, HmLe (N : ℝ) S.P i (F τ) B_F)
    (hse : lv.se lamf ≤ 0)
    (U : C(Icc (lv.se lamf) 0, FullGalH S.P.lo S.P.hi K i))
    (Aop : ℝ → FullGalH S.P.lo S.P.hi K i →L[ℝ] FullGalH S.P.lo S.P.hi K i)
    (U_init : FullGalH S.P.lo S.P.hi K i)
    (hAop_m_bd : ∃ M_A : ℝ, 0 ≤ M_A ∧ (∀ τ ∈ Icc (lv.se lamf) 0, ‖Aop τ‖ ≤ M_A) ∧
      (∀ V, AEStronglyMeasurable (fun τ => Aop τ V) (volume.restrict (Icc (lv.se lamf) 0))))
    (hAop_eq : ∀ τ ∈ Icc (lv.se lamf) 0, ∀ V : FullGalH S.P.lo S.P.hi K i,
      Aop τ V = fullGalProj S.P.lo S.P.hi N K i
        (fun p => linF ϱ rf.k S.P (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (fullGalSynth N K i V) p -
          rf.cr τ p * dxFn (fullGalSynth N K i V) p))
    (hU_ode : ∀ s : Icc (lv.se lamf) 0,
      U s = U_init + ∫ τ in lv.se lamf..(s : ℝ),
        (Aop τ (U (Set.projIcc (lv.se lamf) 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ)))
    (hU_hm : ∀ τ ∈ Icc (lv.se lamf) 0, HmLe (N : ℝ) S.P i (fullGalSynth N K i (U (Set.projIcc (lv.se lamf) 0 hse τ))) B_hi) :
    let J := Icc (lv.se lamf) 0
    let M_G0 := ((i : ℕ) : ℝ) * (C_op * B_hi + B_F)
    let M_G := max M_G0 (C_sob0 * M_G0)
    let V := fun τ => Aop τ (U (Set.projIcc (lv.se lamf) 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ)
    (∃ M_V : ℝ, 0 ≤ M_V ∧ AEStronglyMeasurable V (volume.restrict J) ∧ ∀ τ ∈ J, ‖V τ‖ ≤ M_V) ∧
    (∀ τ ∈ J,
      let G := lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ
        (fullGalSynth N K i (U (Set.projIcc (lv.se lamf) 0 hse τ)))
      ContinuousOn G (univ ×ˢ S.P.E) ∧
      (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → G (p.1 + 2 * π * (N : ℝ), p.2) = G p) ∧
      HmLe (N : ℝ) S.P (i - 1) G M_G0 ∧
      (∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        fullGalSynth N K i (V τ) p =
          fullGalSynth N K 2 (fullGalProj S.P.lo S.P.hi N K 2 (fun r => if r.2 ∈ S.P.E then G r else 0)) p) ∧
      HmLe (N : ℝ) S.P (i - 1) (fullGalSynth N K i (V τ)) M_G0 ∧
      (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → |fullGalSynth N K i (V τ) p| ≤ M_G)) ∧
    (∀ s₁ ∈ J, ∀ s₂ ∈ J,
      U (Set.projIcc (lv.se lamf) 0 hse s₂) - U (Set.projIcc (lv.se lamf) 0 hse s₁) = ∫ τ in s₁..s₂, V τ) ∧
    (∀ s₁ ∈ J, ∀ s₂ ∈ J, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      fullGalSynth N K i (U (Set.projIcc (lv.se lamf) 0 hse s₂)) p -
        fullGalSynth N K i (U (Set.projIcc (lv.se lamf) 0 hse s₁)) p =
        ∫ τ in s₁..s₂, fullGalSynth N K i (V τ) p) := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hi7 : 7 ≤ i := by omega
  have hi2 : 2 ≤ i := by omega
  have hi1 : 1 ≤ i := by omega
  let J := Icc (lv.se lamf) 0
  let M_G0 := ((i : ℕ) : ℝ) * (C_op * B_hi + B_F)
  have hMG0_nn : 0 ≤ M_G0 := by dsimp only [M_G0]; positivity
  let M_G := max M_G0 (C_sob0 * M_G0)
  let V : ℝ → FullGalH S.P.lo S.P.hi K i := fun τ =>
    Aop τ (U (Set.projIcc (lv.se lamf) 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ)
  obtain ⟨M_A, hMA_nn, hMA_bd, hMA_sot⟩ := hAop_m_bd
  obtain ⟨C_exti, _, hExti⟩ := fullGalProj_props hP i hi1
  have hF_proj_m : AEStronglyMeasurable (fun τ => fullGalProj S.P.lo S.P.hi N K i (F τ)) (volume.restrict J) :=
    aestronglyMeasurable_fullGalProj hP hN hi1 measurableSet_Icc hBF hF_c hF_hm hF_meas
  have hAop_m : AEStronglyMeasurable (fun τ => Aop τ (U (Set.projIcc (lv.se lamf) 0 hse τ))) (volume.restrict J) :=
    aestronglyMeasurable_clm_comp_cont hse hMA_sot U
  obtain ⟨M_U, hMU⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (U.continuous.comp continuous_projIcc).continuousOn
  let M_V : ℝ := M_A * max M_U 0 + (√C_exti / √(π * (N : ℝ))) * B_F
  have hMV_nn : 0 ≤ M_V := by dsimp only [M_V]; positivity
  have hVm : AEStronglyMeasurable V (volume.restrict J) := hAop_m.add hF_proj_m
  have hVbd : ∀ τ ∈ J, ‖V τ‖ ≤ M_V := fun τ hτ => by
    have h1 : ‖Aop τ (U (Set.projIcc (lv.se lamf) 0 hse τ))‖ ≤ M_A * max M_U 0 :=
      ((Aop τ).le_opNorm _).trans
        (mul_le_mul (hMA_bd τ hτ) ((hMU τ hτ).trans (le_max_left _ _)) (norm_nonneg _) hMA_nn)
    have h2 : ‖fullGalProj S.P.lo S.P.hi N K i (F τ)‖ ≤ (√C_exti / √(π * (N : ℝ))) * B_F :=
      (hExti (K := K) hN hBF (hF_c τ hτ) (hF_hm τ hτ)).2.2.2
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hV_ii : ∀ a ∈ J, ∀ b ∈ J, IntervalIntegrable V volume a b := fun a ha b hb => by
    have hsub := uIcc_subset_Icc ha hb
    have hint : IntegrableOn V (uIcc a b) volume :=
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_V)).mono'
        (hVm.mono_set hsub) (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
          exact hVbd τ (hsub hτ))
    exact hint.intervalIntegrable
  have hdiff : ∀ s₁ ∈ J, ∀ s₂ ∈ J,
      U (Set.projIcc (lv.se lamf) 0 hse s₂) - U (Set.projIcc (lv.se lamf) 0 hse s₁) = ∫ τ in s₁..s₂, V τ := by
    intro s₁ hs₁ s₂ hs₂
    have h1 := hU_ode ⟨s₁, hs₁⟩
    have h2 := hU_ode ⟨s₂, hs₂⟩
    rw [Set.projIcc_of_mem hse hs₁, Set.projIcc_of_mem hse hs₂, h1, h2]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hV_ii (lv.se lamf) (left_mem_Icc.mpr hse) s₁ hs₁) (hV_ii s₁ hs₁ s₂ hs₂)
    dsimp only [V] at hadd ⊢
    rw [← hadd]; abel
  have hpt_diff : ∀ s₁ ∈ J, ∀ s₂ ∈ J, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      fullGalSynth N K i (U (Set.projIcc (lv.se lamf) 0 hse s₂)) p -
        fullGalSynth N K i (U (Set.projIcc (lv.se lamf) 0 hse s₁)) p =
        ∫ τ in s₁..s₂, fullGalSynth N K i (V τ) p := by
    intro s₁ hs₁ s₂ hs₂ p hp
    have hp' : p.2 ∈ symE S.P.lo S.P.hi := by rwa [← profile_E_eq_symE S.P]
    have h1 := (fullGalEvalCLM hlo hlt N K i hi1 p hp').intervalIntegral_comp_comm (hV_ii s₁ hs₁ s₂ hs₂)
    have h2 : fullGalEvalCLM hlo hlt N K i hi1 p hp'
        (U (Set.projIcc (lv.se lamf) 0 hse s₂) - U (Set.projIcc (lv.se lamf) 0 hse s₁)) =
        fullGalSynth N K i (U (Set.projIcc (lv.se lamf) 0 hse s₂)) p -
          fullGalSynth N K i (U (Set.projIcc (lv.se lamf) 0 hse s₁)) p := by
      rw [map_sub, fullGalEvalCLM_apply, fullGalEvalCLM_apply]
    rw [← h2, hdiff s₁ hs₁ s₂ hs₂, ← h1]
    exact intervalIntegral.integral_congr fun τ _ => fullGalEvalCLM_apply hlo hlt N K i hi1 p hp' _
  refine ⟨⟨M_V, hMV_nn, hVm, hVbd⟩, fun τ hτ => ?_, hdiff, hpt_diff⟩
  obtain ⟨hG0_c, hG0_per, hG0_hm, ⟨A_K, hAK_nn, hG0_hmi⟩⟩ :=
    hOp hL_op hlv hT hN hi hε0 hε28 hrf (U (Set.projIcc (lv.se lamf) 0 hse τ)) hBhi (hU_hm τ hτ) τ hτ
  set G0 := fun p =>
    linF ϱ rf.k S.P (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ)
      (fullGalSynth N K i (U (Set.projIcc (lv.se lamf) 0 hse τ))) p -
      rf.cr τ p * dxFn (fullGalSynth N K i (U (Set.projIcc (lv.se lamf) 0 hse τ))) p
  set G := lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ
    (fullGalSynth N K i (U (Set.projIcc (lv.se lamf) 0 hse τ)))
  have hG_add : G = fun p => G0 p + (1 : ℝ) * F τ p := funext fun p => by
    dsimp only [G, G0]; unfold lateRHSFn; ring
  have hG_c : ContinuousOn G (univ ×ˢ S.P.E) := by
    rw [hG_add]; exact hG0_c.add (continuousOn_const.mul (hF_c τ hτ))
  have hG_per : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → G (p.1 + 2 * π * (N : ℝ), p.2) = G p := fun p hp => by
    rw [hG_add]; dsimp only; rw [hG0_per p hp, hF_per τ hτ p]
  have hG_hm : HmLe (N : ℝ) S.P (i - 1) G M_G0 := by
    have hF_im1 : HmLe (N : ℝ) S.P (i - 1) (F τ) B_F := hmLeRaw_mono_order (Nat.sub_le i 1) (hF_hm τ hτ)
    have hsum := hmLe_add_cont hP (mul_nonneg hCop_pos.le hBhi) hBF hG0_c (hF_c τ hτ) hG0_hm hF_im1
    have hEq_i : (((i - 1) + 1 : ℕ) : ℝ) = (i : ℝ) := by exact_mod_cast (show i - 1 + 1 = i by omega)
    rw [hEq_i] at hsum
    exact hmLe_congr_onE hP (fun p _ => by rw [hG_add]; ring) hsum
  have hG_hmi : HmLe (N : ℝ) S.P i G (((i + 1 : ℕ) : ℝ) * (A_K + B_F)) := by
    have hsum := hmLe_add_cont hP hAK_nn hBF hG0_c (hF_c τ hτ) hG0_hmi (hF_hm τ hτ)
    exact hmLe_congr_onE hP (fun p _ => by rw [hG_add]; ring) hsum
  have hV_eq_proj : V τ = fullGalProj S.P.lo S.P.hi N K i G := by
    dsimp only [V]
    rw [hAop_eq τ hτ _, hG_add,
      fullGalProj_add_smul hP hN hi1 hAK_nn hBF hG0_c (hF_c τ hτ) hG0_hmi (hF_hm τ hτ) (1 : ℝ),
      one_smul]
  have hGext_eq : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
      fullGalSynth N K i (V τ) q =
        fullGalSynth N K 2 (fullGalProj S.P.lo S.P.hi N K 2 (fun r => if r.2 ∈ S.P.E then G r else 0)) q :=
    fun q hq => by
      have hGext_c : ContinuousOn (fun r => if r.2 ∈ S.P.E then G r else 0) (univ ×ˢ S.P.E) :=
        hG_c.congr fun r hr => by rw [ite_eq_left_iff.2 fun h => absurd hr.2 h]
      have hGext_hm2 : HmLe (N : ℝ) S.P 2 (fun r => if r.2 ∈ S.P.E then G r else 0) M_G0 :=
        hmLe_congr_onE hP (fun r hr => by rw [ite_eq_left_iff.2 fun h => absurd hr h])
          (hmLeRaw_mono_order (by omega) hG_hm)
      rw [hV_eq_proj, fullGalSynth_fullGalProj_eq_lower hP hN (by omega : 1 ≤ 2) hi2 (by positivity) hG_c hG_hmi hq,
        fullGalSynth_fullGalProj_congr hP hN (by omega : 1 ≤ 2) hMG0_nn hG_c (hmLeRaw_mono_order (by omega) hG_hm)
          hGext_c hGext_hm2 (fun r hr => (ite_eq_left_iff.2 fun h => absurd hr h).symm) hq]
  have hproj_hm : HmLe (N : ℝ) S.P (i - 1) (fullGalSynth N K i (V τ)) M_G0 := by
    have h1 := hmLe_fullGalProj_le hP hN (by omega : 1 ≤ i - 1) le_rfl hMG0_nn hG_c hG_hm (K := K)
    refine hmLe_congr_onE hP (fun q hq => ?_) h1
    rw [hV_eq_proj, fullGalSynth_fullGalProj_eq_lower hP hN (by omega : 1 ≤ i - 1) (Nat.sub_le i 1)
      (by positivity) hG_c hG_hmi hq]
  have hproj_pt : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → |fullGalSynth N K i (V τ) p| ≤ M_G := fun p hp => by
    have h1 := (hSob0 N _ M_G0 hN hMG0_nn (fullGalSynth_perX hN _) (fullGalSynth_continuousOn hP hi1 _)
      (hmLeRaw_mono_order (by omega) hproj_hm)).2 0 le_rfl p ⟨trivial, hp⟩
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1
    exact h1.trans (le_max_right _ _)
  exact ⟨hG_c, hG_per, hG_hm, hGext_eq, hproj_hm, hproj_pt⟩

/-- Periodic Arzelà–Ascoli subsequence extraction on `Icc a b ×ˢ (univ ×ˢ P.E)`. -/
private lemma extract_periodic_limit {P : Profile} (hP : P.IsStrip) {N : ℕ} (hN : 1 ≤ N)
    {a b M L : ℝ} (hab : a ≤ b) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (u : ℕ → ℝ → ℝ × ℝ → ℝ)
    (hu_per : ∀ k, ∀ s ∈ Icc a b, PerX (N : ℝ) (u k s))
    (hu_bd : ∀ k, ∀ s ∈ Icc a b, ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, |u k s p| ≤ M)
    (hu_lip : ∀ k, ∀ x ∈ Icc a b ×ˢ ((univ : Set ℝ) ×ˢ P.E),
      ∀ y ∈ Icc a b ×ˢ ((univ : Set ℝ) ×ˢ P.E), |u k x.1 x.2 - u k y.1 y.2| ≤ L * dist x y) :
    ∃ (ψ : ℕ → ℕ) (f : ℝ → ℝ × ℝ → ℝ),
      StrictMono ψ ∧
      (∀ s, PerX (N : ℝ) (f s)) ∧
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => f q.1 q.2) (Icc a b ×ˢ ((univ : Set ℝ) ×ˢ P.E)) ∧
      (∀ δ > 0, ∃ k₀, ∀ k ≥ k₀, ∀ s ∈ Icc a b, ∀ p ∈ (univ : Set ℝ) ×ˢ P.E,
        |u (ψ k) s p - f s p| ≤ δ) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  let D : Set (ℝ × (ℝ × ℝ)) := Icc a b ×ˢ (Icc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ P.E)
  have hD_comp : IsCompact D := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_symE (hi := P.hi) hlo))
  have hD_ne : D.Nonempty := ⟨(b, (0, P.lo)), right_mem_Icc.mpr hab,
    ⟨le_rfl, by positivity⟩, by rw [profile_E_eq_union hP]; right; exact ⟨le_rfl, hlt.le⟩⟩
  obtain ⟨ψ, hψ_mono, g_lim, _hg_cont, _hg_bd, hg_unif⟩ := arzela_ascoli_lipschitz hD_comp hD_ne hM hL
    (fun k q => u k q.1 q.2)
    (fun k q hq => hu_bd k q.1 hq.1 q.2 ⟨trivial, hq.2.2⟩)
    (fun k x hx y hy => hu_lip k x ⟨hx.1, trivial, hx.2.2⟩ y ⟨hy.1, trivial, hy.2.2⟩)
  let f : ℝ → ℝ × ℝ → ℝ := fun s p => g_lim (Set.projIcc a b hab s, (wrapX N p.1, p.2))
  have hf_per : ∀ s, PerX (N : ℝ) (f s) := fun s p => by dsimp only [f]; rw [wrapX_add_period hN p.1]
  have hf_unif : ∀ δ > 0, ∃ k₀, ∀ k ≥ k₀, ∀ s ∈ Icc a b, ∀ p ∈ (univ : Set ℝ) ×ˢ P.E,
      |u (ψ k) s p - f s p| ≤ δ := fun δ hδ => by
    obtain ⟨k₀, hk₀⟩ := hg_unif δ hδ
    refine ⟨k₀, fun k hk s hs p hp => ?_⟩
    have hmem : (s, (wrapX N p.1, p.2)) ∈ D := ⟨hs, wrapX_mem hN p.1, hp.2⟩
    have h1 := hk₀ k hk (s, (wrapX N p.1, p.2)) hmem
    have hper_u : u (ψ k) s (wrapX N p.1, p.2) = u (ψ k) s p := perX_wrapX (hu_per (ψ k) s hs) p
    have hproj_s : (Set.projIcc a b hab s : ℝ) = s := congrArg Subtype.val (Set.projIcc_of_mem hab hs)
    dsimp only [f]; rw [hproj_s, ← hper_u]; exact h1
  have hf_joint_lip : ∀ x ∈ Icc a b ×ˢ ((univ : Set ℝ) ×ˢ P.E),
      ∀ y ∈ Icc a b ×ˢ ((univ : Set ℝ) ×ˢ P.E), |f x.1 x.2 - f y.1 y.2| ≤ L * dist x y := by
    intro x hx y hy
    have hpt : ∀ z ∈ Icc a b ×ˢ ((univ : Set ℝ) ×ˢ P.E),
        Tendsto (fun k => u (ψ k) z.1 z.2) atTop (𝓝 (f z.1 z.2)) := fun z hz => by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨k₀, hk₀⟩ := hf_unif (ε / 2) (by positivity)
      exact ⟨k₀, fun k hk => by rw [Real.dist_eq]; exact (hk₀ k hk z.1 hz.1 z.2 hz.2).trans_lt (by linarith)⟩
    exact le_of_tendsto ((hpt x hx).sub (hpt y hy)).abs (Eventually.of_forall fun k => hu_lip (ψ k) x hx y hy)
  have hf_joint_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => f q.1 q.2) (Icc a b ×ˢ ((univ : Set ℝ) ×ˢ P.E)) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (L + 1), by positivity, fun y hy hdist => ?_⟩
    rw [Real.dist_eq]
    calc |f y.1 y.2 - f x.1 x.2| ≤ L * dist y x := hf_joint_lip y hy x hx
      _ ≤ (L + 1) * dist y x := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε := by field_simp [(by positivity : L + 1 ≠ 0)]
  exact ⟨ψ, f, hψ_mono, hf_per, hf_joint_c, hf_unif⟩

/-- **Main compactness limit theorem for Proposition 10.2 (`SQG.terminal`)**:
extracts a subsequential `K → ∞` limit `(f, α, β)` from the Galerkin terminal solutions
`(U_seq K, α_seq K, β_seq K)` with `IsTerminalSolData`, support of `(α, β)` inside `Ap`,
and exact lower semicontinuity of all three norm bounds (`H^i`, weighted `L²`, and `ranP` `L²`)! -/
theorem terminal_compact_limit (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (m : ℕ) (hm : 8 ≤ m) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ L_lim : ℝ, 2 ≤ L_lim ∧
      ∀ {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {N i : ℕ} {Ap : Finset ℕ} {rf : LateRefData}
        {ε AI M_hi : ℝ} {fI : ℝ × ℝ → ℝ} {F : ℝ → ℝ × ℝ → ℝ},
        L_lim ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv →
        1 ≤ N → (i = m - 1 ∨ i = m) → ApStrict S lv lamf N Ap →
        0 ≤ ε → ε ≤ 1 / lv.L ^ 28 →
        rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ ε →
        0 ≤ AI → HmGraph (N : ℝ) S.P i fI AI →
        ProjEq S lamf N Ap fI (fun _ => 0) (fun _ => 0) →
        Src N S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F →
        0 ≤ M_hi →
        (hse : lv.se lamf ≤ 0) →
        ∀ (U_seq : ∀ K : ℕ, max (3 * N / 2) 1 ≤ K →
            C(Icc (lv.se lamf) 0, FullGalH S.P.lo S.P.hi K i))
          (α_seq β_seq : ∀ K : ℕ, max (3 * N / 2) 1 ≤ K → ℕ → ℝ)
          (Aop_seq : ∀ K : ℕ, max (3 * N / 2) 1 ≤ K →
            ℝ → FullGalH S.P.lo S.P.hi K i →L[ℝ] FullGalH S.P.lo S.P.hi K i)
          (lift_seq : ∀ K : ℕ, max (3 * N / 2) 1 ≤ K →
            (ℕ → ℝ) → (ℕ → ℝ) → FullGalH S.P.lo S.P.hi K i),
          (∀ K (hK : max (3 * N / 2) 1 ≤ K),
            (∃ M_A : ℝ, 0 ≤ M_A ∧
              (∀ τ ∈ Icc (lv.se lamf) 0, ‖Aop_seq K hK τ‖ ≤ M_A) ∧
              (∀ V, AEStronglyMeasurable (fun τ => Aop_seq K hK τ V) (volume.restrict (Icc (lv.se lamf) 0)))) ∧
            (∀ τ ∈ Icc (lv.se lamf) 0, ∀ V : FullGalH S.P.lo S.P.hi K i,
              Aop_seq K hK τ V = fullGalProj S.P.lo S.P.hi N K i
                (fun p => linF ϱ rf.k S.P (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (fullGalSynth N K i V) p -
                  rf.cr τ p * dxFn (fullGalSynth N K i V) p)) ∧
            (∀ α β, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
              fullGalSynth N K i (lift_seq K hK α β) p = liftZ S lamf N Ap α β p) ∧
            (∀ α β, (lift_seq K hK α β).1 = 0 ∧
              ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ Ap → (lift_seq K hK α β).2 n = 0) ∧
            (∀ n, n ∉ Ap → α_seq K hK n = 0 ∧ β_seq K hK n = 0) ∧
            (∀ s : Icc (lv.se lamf) 0,
              U_seq K hK s = (fullGalProj S.P.lo S.P.hi N K i fI +
                lift_seq K hK (α_seq K hK) (β_seq K hK)) +
                ∫ τ in lv.se lamf..(s : ℝ),
                  (Aop_seq K hK τ (U_seq K hK (Set.projIcc (lv.se lamf) 0 hse τ)) +
                    fullGalProj S.P.lo S.P.hi N K i (F τ))) ∧
            ProjEq S lamf N Ap (fullGalSynth N K i (U_seq K hK ⟨0, right_mem_Icc.mpr hse⟩))
              (fun _ => 0) (fun _ => 0) ∧
            (∀ s : Icc (lv.se lamf) 0,
              HmLe (N : ℝ) S.P i (fullGalSynth N K i (U_seq K hK s))
                (M_hi * lv.Omega lamf (lv.se lamf) (s : ℝ))) ∧
            HmLe (N : ℝ) S.P 0 (ranP S lamf N Ap (α_seq K hK) (β_seq K hK)) M_hi) →
          ∃ (f : ℝ → ℝ × ℝ → ℝ) (α β : ℕ → ℝ),
            IsTerminalSolData ϱ S lv lamf N Ap rf i fI F f α β ∧
            (∀ n, n ∉ Ap → α n = 0 ∧ β n = 0) ∧
            (∀ (M : ℝ), 0 ≤ M →
              (∀ K (hK : max (3 * N / 2) 1 ≤ K), ∀ s : Icc (lv.se lamf) 0,
                HmLe (N : ℝ) S.P i (fullGalSynth N K i (U_seq K hK s))
                  (M * lv.Omega lamf (lv.se lamf) (s : ℝ))) →
              ∀ s ∈ Icc (lv.se lamf) 0, HmLe (N : ℝ) S.P i (f s)
                (M * lv.Omega lamf (lv.se lamf) s)) ∧
            (∀ (M : ℝ), 0 ≤ M →
              (∀ K (hK : max (3 * N / 2) 1 ≤ K), ∀ s : Icc (lv.se lamf) 0,
                HmLe (N : ℝ) S.P 0 (wtdFn S.P (fullGalSynth N K i (U_seq K hK s)))
                  (M * lv.Omega lamf (lv.se lamf) (s : ℝ))) →
              ∀ s ∈ Icc (lv.se lamf) 0, HmLe (N : ℝ) S.P 0 (wtdFn S.P (f s))
                (M * lv.Omega lamf (lv.se lamf) s)) ∧
            (∀ (M : ℝ), 0 ≤ M →
              (∀ K (hK : max (3 * N / 2) 1 ≤ K),
                HmLe (N : ℝ) S.P 0 (ranP S lamf N Ap (α_seq K hK) (β_seq K hK)) M) →
              HmLe (N : ℝ) S.P 0 (ranP S lamf N Ap α β) M) := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hσ : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨L_lam, hLam⟩ := tuned_lamf_ge_two_thirds hS
  obtain ⟨C_op, L_op, hCop_pos, hLop2, hOp⟩ := hmLe_lateRHS_unif ϱ hS m hm C₀ hC₀
  obtain ⟨L_lin, hLlin2, hLin⟩ := lateRHSFn_sub_eq ϱ hS m hm C₀ hC₀
  obtain ⟨C_rhs, L_rhs, hCrhs_pos, hLrhs2, hRhs⟩ := lateRHSFn_c_and_bd_of_hmLe ϱ hS m hm C₀ hC₀
  obtain ⟨C_sob0, hCsob0_pos, hSob0⟩ := cyl_sobolev_Ck_embedding hlo hlt 0
  obtain ⟨L_sp, hLsp_nn, hSpLip⟩ := spatial_lipschitz_of_hmLe3 hP
  let L_lim : ℝ := max (max L_op L_lin) (max (max L_rhs L_lam) 2)
  refine ⟨L_lim, (le_max_right _ _).trans (le_max_right _ _), ?_⟩
  intro lv lamf q Pv N i Ap rf ε AI M_hi fI F hL hlv hT hN hi hAp hε0 hε28 hrf
    hAI hfI_gr _hfI_proj hF_src hMhi hse U_seq α_seq β_seq Aop_seq lift_seq hGal
  have hL2 : 2 ≤ lv.L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hLpos : 0 < lv.L := by linarith
  have hL_op : L_op ≤ lv.L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL_lin : L_lin ≤ lv.L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL_rhs : L_rhs ≤ lv.L := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL
  have hL_lam : L_lam ≤ lv.L := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL
  have hlamf_ge : 2 / 3 * S.lamC ≤ lamf := hLam.2 hL_lam hT
  have hlamf_pos : 0 < lamf := by linarith
  have hi7 : 7 ≤ i := by omega
  have hi2 : 2 ≤ i := by omega
  have hi1 : 1 ≤ i := by omega
  have hμ0 : 0 < (lv.L ^ 12)⁻¹ := by positivity
  have hμ : (lv.L ^ 12)⁻¹ < 1 / 4 := by
    have hpow : (4 : ℝ) < lv.L ^ 12 := by
      calc (4 : ℝ) < (2 : ℝ) ^ 12 := by norm_num
        _ ≤ lv.L ^ 12 := pow_le_pow_left₀ (by norm_num) hL2 12
    rw [inv_lt_comm₀ (by positivity) (by positivity)]
    linarith
  let J : Set ℝ := Icc (lv.se lamf) 0
  have hΩ_pos : ∀ s : ℝ, 0 < lv.Omega lamf (lv.se lamf) s := fun s => by unfold Level.Omega; positivity
  have hh_pos : 0 < lv.h lamf := by unfold Level.h; positivity
  let Ω_max : ℝ := lv.Omega lamf (lv.se lamf) 0
  have hΩmax_pos : 0 < Ω_max := hΩ_pos 0
  have hΩ_le : ∀ s ∈ J, lv.Omega lamf (lv.se lamf) s ≤ Ω_max := fun s hs => by
    unfold Level.Omega; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hh_pos.le)
  -- Step 1: Extract subsequence `φ₀` converging on `(α, β)` via `coeff_compact_subseq`:
  obtain ⟨φ₀, hφ₀_ge, α, β, hφ₀_mono, hαβ_supp, hαβ_lim⟩ :=
    coeff_compact_subseq hS hN hi1 hlamf_pos hLpos hlamf_ge hμ0 hμ hAp hMhi α_seq β_seq lift_seq
      (fun K hK => (hGal K hK).2.2.1) (fun K hK => (hGal K hK).2.2.2.1)
      (fun K hK => (hGal K hK).2.2.2.2.1) (fun K hK => (hGal K hK).2.2.2.2.2.2.2.2)
  -- Step 2: Uniform `HmLe i` bound `B_hi` on `u_K` and uniform `HmLe (i - 1)` bound `M_G` on `G_K` and `projG_K`:
  let B_hi : ℝ := M_hi * Ω_max
  have hBhi_nn : 0 ≤ B_hi := mul_nonneg hMhi hΩmax_pos.le
  obtain ⟨A_F, hAF_whm⟩ := hF_src.bdd
  let B_F : ℝ := max |A_F| 0 * Ω_max
  have hBF_nn : 0 ≤ B_F := by dsimp only [B_F]; positivity
  have hF_hm : ∀ τ ∈ J, HmLe (N : ℝ) S.P i (F τ) B_F := fun τ hτ => by
    have h1 := hAF_whm τ hτ
    have hsq : |A_F * lv.Omega lamf (lv.se lamf) τ| ^ 2 = (A_F * lv.Omega lamf (lv.se lamf) τ) ^ 2 := sq_abs _
    have h1' : HmLe (N : ℝ) S.P i (F τ) |A_F * lv.Omega lamf (lv.se lamf) τ| := ⟨h1.1, by rw [hsq]; exact h1.2⟩
    refine hmLeRaw_mono_bound (abs_nonneg _) ?_ h1'
    rw [abs_mul, abs_of_pos (hΩ_pos τ)]
    exact mul_le_mul (le_max_left _ _) (hΩ_le τ hτ) (hΩ_pos τ).le (le_max_right _ _)
  let M_G0 : ℝ := ((i : ℕ) : ℝ) * (C_op * B_hi + B_F)
  have hMG0_nn : 0 ≤ M_G0 := by dsimp only [M_G0]; positivity
  let M_G : ℝ := max M_G0 (C_sob0 * M_G0)
  have hMG_nn : 0 ≤ M_G := by dsimp only [M_G]; positivity
  let uOf : ∀ K (hK : max (3 * N / 2) 1 ≤ K), ℝ → ℝ × ℝ → ℝ := fun K hK s =>
    fullGalSynth N K i (U_seq K hK (Set.projIcc (lv.se lamf) 0 hse s))
  let VOf : ∀ K (hK : max (3 * N / 2) 1 ≤ K), ℝ → FullGalH S.P.lo S.P.hi K i := fun K hK τ =>
    Aop_seq K hK τ (U_seq K hK (Set.projIcc (lv.se lamf) 0 hse τ)) +
      fullGalProj S.P.lo S.P.hi N K i (F τ)
  have huOf_hm : ∀ K (hK : max (3 * N / 2) 1 ≤ K), ∀ s ∈ J,
      HmLe (N : ℝ) S.P i (uOf K hK s) B_hi := fun K hK s hs => by
    have h1 := (hGal K hK).2.2.2.2.2.2.2.1 ⟨s, hs⟩
    have hproj_eq : Set.projIcc (lv.se lamf) 0 hse s = ⟨s, hs⟩ := Set.projIcc_of_mem hse hs
    dsimp only [uOf]; rw [hproj_eq]
    exact hmLeRaw_mono_bound (mul_nonneg hMhi (hΩ_pos s).le)
      (mul_le_mul_of_nonneg_left (hΩ_le s hs) hMhi) h1
  -- Properties of `G_K τ = lateRHSFn ... F τ (u_K τ)` and Galerkin differences via `galerkin_rhs_and_diff`:
  have hAll_K : ∀ K (hK : max (3 * N / 2) 1 ≤ K),
      (∃ M_V : ℝ, 0 ≤ M_V ∧ AEStronglyMeasurable (VOf K hK) (volume.restrict J) ∧
        ∀ τ ∈ J, ‖VOf K hK τ‖ ≤ M_V) ∧
      (∀ τ ∈ J,
        let G := lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ (uOf K hK τ)
        ContinuousOn G (univ ×ˢ S.P.E) ∧
        (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → G (p.1 + 2 * π * (N : ℝ), p.2) = G p) ∧
        HmLe (N : ℝ) S.P (i - 1) G M_G0 ∧
        (∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
          fullGalSynth N K i (VOf K hK τ) p =
            fullGalSynth N K 2 (fullGalProj S.P.lo S.P.hi N K 2 (fun r => if r.2 ∈ S.P.E then G r else 0)) p) ∧
        HmLe (N : ℝ) S.P (i - 1) (fullGalSynth N K i (VOf K hK τ)) M_G0 ∧
        (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → |fullGalSynth N K i (VOf K hK τ) p| ≤ M_G)) ∧
      (∀ s₁ ∈ J, ∀ s₂ ∈ J,
        U_seq K hK (Set.projIcc (lv.se lamf) 0 hse s₂) - U_seq K hK (Set.projIcc (lv.se lamf) 0 hse s₁) =
          ∫ τ in s₁..s₂, VOf K hK τ) ∧
      (∀ s₁ ∈ J, ∀ s₂ ∈ J, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        uOf K hK s₂ p - uOf K hK s₁ p = ∫ τ in s₁..s₂, fullGalSynth N K i (VOf K hK τ) p) := fun K hK =>
    galerkin_rhs_and_diff ϱ hS m hm C₀ hC₀ hCop_pos hCsob0_pos hOp hSob0
      hL_op hlv hT hN hi hε0 hε28 hrf hBhi_nn hBF_nn
      (fun τ hτ => hF_src.per τ hτ) (fun τ hτ => hF_src.cont τ hτ) (fun p hp => hF_src.meas p hp) hF_hm hse
      (U_seq K hK) (Aop_seq K hK)
      (fullGalProj S.P.lo S.P.hi N K i fI + lift_seq K hK (α_seq K hK) (β_seq K hK))
      (hGal K hK).1 (hGal K hK).2.1 (hGal K hK).2.2.2.2.2.1 (huOf_hm K hK)
  have hVOf_props := fun K hK => And.intro (hAll_K K hK).1 (hAll_K K hK).2.1
  have hgal_diff := fun K hK => (hAll_K K hK).2.2.1
  have hgal_pt_diff := fun K hK => (hAll_K K hK).2.2.2
  have hu_unif_bd : ∀ K (hK : max (3 * N / 2) 1 ≤ K), ∀ s ∈ J, ∀ p ∈ (univ : Set ℝ) ×ˢ S.P.E,
      |uOf K hK s p| ≤ C_sob0 * B_hi := fun K hK s hs p hp => by
    have h1 := (hSob0 N _ B_hi hN hBhi_nn (fullGalSynth_perX hN _) (fullGalSynth_continuousOn hP hi1 _)
      (hmLeRaw_mono_order hi2 (huOf_hm K hK s hs))).2 0 le_rfl p hp
    rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1
  have hu_joint_lip : ∀ K (hK : max (3 * N / 2) 1 ≤ K),
      ∀ x ∈ J ×ˢ ((univ : Set ℝ) ×ˢ S.P.E), ∀ y ∈ J ×ˢ ((univ : Set ℝ) ×ˢ S.P.E),
        |uOf K hK x.1 x.2 - uOf K hK y.1 y.2| ≤ (M_G + L_sp * B_hi) * dist x y := by
    intro K hK ⟨s₁, p₁⟩ ⟨hs₁, hp₁⟩ ⟨s₂, p₂⟩ ⟨hs₂, hp₂⟩
    have ht_lip : |uOf K hK s₁ p₁ - uOf K hK s₂ p₁| ≤ M_G * |s₁ - s₂| := by
      rw [abs_sub_comm, hgal_pt_diff K hK s₁ hs₁ s₂ hs₂ p₁ hp₁.2, ← Real.norm_eq_abs]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := s₁) (b := s₂)
        (f := fun τ => fullGalSynth N K i (VOf K hK τ) p₁) (C := M_G) fun τ hτ => by
          rw [Real.norm_eq_abs]
          exact ((hVOf_props K hK).2 τ (uIcc_subset_Icc hs₁ hs₂ (Ioc_subset_Icc_self hτ))).2.2.2.2.2 p₁ hp₁.2
      simpa only [abs_sub_comm s₂ s₁] using h1
    have hx_lip : |uOf K hK s₂ p₁ - uOf K hK s₂ p₂| ≤ L_sp * B_hi * dist p₁ p₂ :=
      hSpLip hN hBhi_nn (fullGalSynth_perX hN _) (fullGalSynth_continuousOn hP hi1 _)
        (hmLeRaw_mono_order (by omega) (huOf_hm K hK s₂ hs₂)) p₁ hp₁ p₂ hp₂
    have hds : |s₁ - s₂| ≤ dist (s₁, p₁) (s₂, p₂) := by rw [← Real.dist_eq]; exact le_max_left _ _
    have hdp : dist p₁ p₂ ≤ dist (s₁, p₁) (s₂, p₂) := le_max_right _ _
    calc |uOf K hK s₁ p₁ - uOf K hK s₂ p₂|
        = |(uOf K hK s₁ p₁ - uOf K hK s₂ p₁) + (uOf K hK s₂ p₁ - uOf K hK s₂ p₂)| := by ring_nf
      _ ≤ |uOf K hK s₁ p₁ - uOf K hK s₂ p₁| + |uOf K hK s₂ p₁ - uOf K hK s₂ p₂| := abs_add_le _ _
      _ ≤ M_G * |s₁ - s₂| + L_sp * B_hi * dist p₁ p₂ := add_le_add ht_lip hx_lip
      _ ≤ M_G * dist (s₁, p₁) (s₂, p₂) + L_sp * B_hi * dist (s₁, p₁) (s₂, p₂) :=
          add_le_add (mul_le_mul_of_nonneg_left hds hMG_nn) (mul_le_mul_of_nonneg_left hdp (by positivity))
      _ = (M_G + L_sp * B_hi) * dist (s₁, p₁) (s₂, p₂) := by ring
  -- Step 4: Periodic Arzelà–Ascoli subsequence extraction via `extract_periodic_limit`:
  obtain ⟨φ₁, f, hφ₁_mono, hf_per, hf_joint_c, hf_unif_raw⟩ :=
    extract_periodic_limit hP hN hse (mul_nonneg hCsob0_pos.le hBhi_nn) (by positivity : 0 ≤ M_G + L_sp * B_hi)
      (fun k => uOf (φ₀ k) (hφ₀_ge k))
      (fun k _ _ => fullGalSynth_perX hN _)
      (fun k s hs p hp => hu_unif_bd (φ₀ k) (hφ₀_ge k) s hs p hp)
      (fun k x hx y hy => hu_joint_lip (φ₀ k) (hφ₀_ge k) x hx y hy)
  let φ : ℕ → ℕ := φ₀ ∘ φ₁
  have hφ_ge : ∀ k, max (3 * N / 2) 1 ≤ φ k := fun k => hφ₀_ge (φ₁ k)
  have hφ_pos : ∀ k, 1 ≤ φ k := fun k => (le_max_right _ _).trans (hφ_ge k)
  have hφ_mono : StrictMono φ := hφ₀_mono.comp hφ₁_mono
  have hf_unif : ∀ δ > 0, ∃ k₀, ∀ k ≥ k₀, ∀ s ∈ J, ∀ p ∈ (univ : Set ℝ) ×ˢ S.P.E,
      |uOf (φ k) (hφ_ge k) s p - f s p| ≤ δ := hf_unif_raw
  have hf_c : ∀ s ∈ J, ContinuousOn (f s) (univ ×ˢ S.P.E) := fun s hs =>
    hf_joint_c.comp (continuous_const.prodMk continuous_id).continuousOn fun p hp => ⟨hs, hp⟩
  -- Step 5: Lower semicontinuity clauses C, D, E:
  have hLSC_hi : ∀ (M : ℝ), 0 ≤ M →
      (∀ K (hK : max (3 * N / 2) 1 ≤ K), ∀ s : Icc (lv.se lamf) 0,
        HmLe (N : ℝ) S.P i (fullGalSynth N K i (U_seq K hK s)) (M * lv.Omega lamf (lv.se lamf) (s : ℝ))) →
      ∀ s ∈ J, HmLe (N : ℝ) S.P i (f s) (M * lv.Omega lamf (lv.se lamf) s) := by
    intro M hM hbd s hs
    refine hmLe_of_tendsto_uniform hP hN (fn := fun k => uOf (φ k) (hφ_ge k) s)
      (mul_nonneg hM (hΩ_pos s).le) (hf_c s hs)
      (fun k => by
        have h1 := hbd (φ k) (hφ_ge k) ⟨s, hs⟩
        dsimp only [uOf]; rwa [Set.projIcc_of_mem hse hs])
      (fun δ hδ => by
        obtain ⟨k₀, hk₀⟩ := hf_unif δ hδ
        exact ⟨k₀, fun k hk p hp => hk₀ k hk s hs p hp⟩)
  have hLSC_wtd : ∀ (M : ℝ), 0 ≤ M →
      (∀ K (hK : max (3 * N / 2) 1 ≤ K), ∀ s : Icc (lv.se lamf) 0,
        HmLe (N : ℝ) S.P 0 (wtdFn S.P (fullGalSynth N K i (U_seq K hK s))) (M * lv.Omega lamf (lv.se lamf) (s : ℝ))) →
      ∀ s ∈ J, HmLe (N : ℝ) S.P 0 (wtdFn S.P (f s)) (M * lv.Omega lamf (lv.se lamf) s) := by
    intro M hM hbd s hs
    obtain ⟨Mφ, hMφ⟩ := (isCompact_symE (hi := S.P.hi) hlo).exists_bound_of_continuousOn hP.φ_smooth.continuous.continuousOn
    have hφ_c : ContinuousOn (fun p : ℝ × ℝ => S.P.φ p.2) (univ ×ˢ S.P.E) :=
      (hP.φ_smooth.continuous.comp continuous_snd).continuousOn
    have hsgn_c : ContinuousOn (fun p : ℝ × ℝ => Real.sign p.2) (univ ×ˢ S.P.E) :=
      (continuousOn_sign_E_local hP).comp continuous_snd.continuousOn fun p hp => hp.2
    have hw_c : ContinuousOn (fun p : ℝ × ℝ => Real.sign p.2 * S.P.φ p.2) (univ ×ˢ S.P.E) :=
      hsgn_c.mul hφ_c
    refine hmLe_of_tendsto_uniform hP hN (fn := fun k => wtdFn S.P (uOf (φ k) (hφ_ge k) s))
      (mul_nonneg hM (hΩ_pos s).le) (hw_c.mul (hf_c s hs))
      (fun k => by
        have h1 := hbd (φ k) (hφ_ge k) ⟨s, hs⟩
        dsimp only [uOf]; rwa [Set.projIcc_of_mem hse hs])
      (fun δ hδ => by
        obtain ⟨k₀, hk₀⟩ := hf_unif (δ / (max Mφ 0 + 1)) (by positivity)
        refine ⟨k₀, fun k hk p hp => ?_⟩
        unfold wtdFn
        rw [show Real.sign p.2 * S.P.φ p.2 * uOf (φ k) (hφ_ge k) s p -
              Real.sign p.2 * S.P.φ p.2 * f s p =
            (Real.sign p.2 * S.P.φ p.2) * (uOf (φ k) (hφ_ge k) s p - f s p) by ring, abs_mul, abs_mul]
        have hsgn : |Real.sign p.2| ≤ 1 := by
          rcases lt_trichotomy p.2 0 with h | h | h
          · rw [Real.sign_of_neg h]; norm_num
          · rw [h, Real.sign_zero]; norm_num
          · rw [Real.sign_of_pos h]; norm_num
        have hφp : |S.P.φ p.2| ≤ max Mφ 0 + 1 := by
          have := hMφ p.2 hp.2; rw [Real.norm_eq_abs] at this; linarith [le_max_left Mφ 0]
        have hw_bd : |Real.sign p.2| * |S.P.φ p.2| ≤ max Mφ 0 + 1 :=
          (mul_le_mul hsgn hφp (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        calc |Real.sign p.2| * |S.P.φ p.2| * |uOf (φ k) (hφ_ge k) s p - f s p|
            ≤ (max Mφ 0 + 1) * (δ / (max Mφ 0 + 1)) :=
              mul_le_mul hw_bd (hk₀ k hk s hs p hp) (abs_nonneg _) (by positivity)
          _ = δ := by field_simp [(by positivity : max Mφ 0 + 1 ≠ 0)])
  have hLSC_ran : ∀ (M : ℝ), 0 ≤ M →
      (∀ K (hK : max (3 * N / 2) 1 ≤ K), HmLe (N : ℝ) S.P 0 (ranP S lamf N Ap (α_seq K hK) (β_seq K hK)) M) →
      HmLe (N : ℝ) S.P 0 (ranP S lamf N Ap α β) M := fun M hM hbd =>
    hmLe0_ranP_of_tendsto_coeffs hS hN hi1 hlamf_pos hLpos hlamf_ge hμ0 hμ hAp hM
      (lift_seq (max (3 * N / 2) 1) le_rfl)
      (hGal (max (3 * N / 2) 1) le_rfl).2.2.1
      (hGal (max (3 * N / 2) 1) le_rfl).2.2.2.1
      (fun k => α_seq (φ k) (hφ_ge k)) (fun k => β_seq (φ k) (hφ_ge k)) α β
      (fun n => ⟨(hαβ_lim n).1.comp hφ₁_mono.tendsto_atTop, (hαβ_lim n).2.comp hφ₁_mono.tendsto_atTop⟩)
      (fun k => hbd (φ k) (hφ_ge k))
  -- Step 6: Assemble `IsTerminalSolData`:
  have hsrc : Src N S.P i J (lv.Omega lamf (lv.se lamf)) f :=
    { per := fun s _ => hf_per s
      cont := hf_c
      meas := fun p hp =>
        (hf_joint_c.comp (continuous_id.prodMk continuous_const).continuousOn
          fun s hs => ⟨hs, trivial, hp⟩).aestronglyMeasurable measurableSet_Icc
      bdd := ⟨M_hi, hLSC_hi M_hi hMhi (fun K hK => (hGal K hK).2.2.2.2.2.2.2.1)⟩ }
  have hcont : HmContOnData (N : ℝ) S.P (i - 1) J f := by
    intro s₁ hs₁ ε' hε'
    refine ⟨ε' / (((i : ℕ) : ℝ) * M_G0 + 1), by positivity, fun s hs hdist => ?_⟩
    have hdiff_hm : HmLe (N : ℝ) S.P (i - 1) (fun p => f s p - f s₁ p) (((i : ℕ) : ℝ) * M_G0 * |s - s₁|) := by
      refine hmLe_of_tendsto_uniform hP hN (fn := fun k p => uOf (φ k) (hφ_ge k) s p - uOf (φ k) (hφ_ge k) s₁ p)
        (by positivity) ((hf_c s hs).sub (hf_c s₁ hs₁)) (fun k => ?_) (fun δ hδ => by
          obtain ⟨k₀, hk₀⟩ := hf_unif (δ / 2) (by positivity)
          refine ⟨k₀, fun k hk p hp => ?_⟩
          calc |(uOf (φ k) (hφ_ge k) s p - uOf (φ k) (hφ_ge k) s₁ p) - (f s p - f s₁ p)|
              = |(uOf (φ k) (hφ_ge k) s p - f s p) - (uOf (φ k) (hφ_ge k) s₁ p - f s₁ p)| := by ring_nf
            _ ≤ |uOf (φ k) (hφ_ge k) s p - f s p| + |uOf (φ k) (hφ_ge k) s₁ p - f s₁ p| := abs_sub _ _
            _ ≤ δ / 2 + δ / 2 := add_le_add (hk₀ k hk s hs p hp) (hk₀ k hk s₁ hs₁ p hp)
            _ = δ := by ring)
      obtain ⟨⟨M_V, hMV_nn, hVm, hVbd⟩, hV_pt⟩ := hVOf_props (φ k) (hφ_ge k)
      have h1 := hmLe_intervalIntegral_fullGal hP hN hi2 hse hMV_nn hMG0_nn hVm hVbd
        (fun τ hτ => (hV_pt τ hτ).2.2.2.2.1) hs₁ hs
      refine hmLe_congr_onE hP (fun p hp => ?_) h1
      rw [← hgal_diff (φ k) (hφ_ge k) s₁ hs₁ s hs]
      have hp' : p.2 ∈ symE S.P.lo S.P.hi := by rwa [← profile_E_eq_symE S.P]
      have hlin := map_sub (fullGalEvalCLM hlo hlt N (φ k) i hi1 p hp')
        (U_seq (φ k) (hφ_ge k) (Set.projIcc (lv.se lamf) 0 hse s))
        (U_seq (φ k) (hφ_ge k) (Set.projIcc (lv.se lamf) 0 hse s₁))
      simpa only [fullGalEvalCLM_apply hlo hlt N (φ k) i hi1 p hp'] using hlin
    refine hmLeRaw_mono_bound (by positivity) ?_ hdiff_hm
    calc (((i : ℕ) : ℝ) * M_G0) * |s - s₁|
        ≤ (((i : ℕ) : ℝ) * M_G0 + 1) * |s - s₁| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ (((i : ℕ) : ℝ) * M_G0 + 1) * (ε' / (((i : ℕ) : ℝ) * M_G0 + 1)) :=
          mul_le_mul_of_nonneg_left hdist.le (by positivity)
      _ = ε' := by field_simp [(by positivity : ((i : ℕ) : ℝ) * M_G0 + 1 ≠ 0)]
  have heqn : MildSol S.P J (lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F) f := by
    refine mildSol_of_galerkin_limit ϱ hS m hm C₀ hC₀ hCrhs_pos hRhs hLin
      hL_rhs hL_lin hlv hT hN hi hε0 hε28 hrf hBhi_nn hMG_nn φ hφ_mono hφ_pos
      (fun k => uOf (φ k) (hφ_ge k)) (fun k τ => fullGalSynth N (φ k) i (VOf (φ k) (hφ_ge k) τ))
      (fun k _ _ => fullGalSynth_perX hN _)
      (fun k _ _ => fullGalSynth_continuousOn hP hi1 _)
      (fun k τ hτ => hmLeRaw_mono_order (by omega) (huOf_hm (φ k) (hφ_ge k) τ hτ))
      (fun τ _ => hf_per τ) hf_c
      (fun τ hτ => hmLeRaw_mono_order (by omega)
        (hmLeRaw_mono_bound (mul_nonneg hMhi (hΩ_pos τ).le) (mul_le_mul_of_nonneg_left (hΩ_le τ hτ) hMhi)
          (hLSC_hi M_hi hMhi (fun K hK => (hGal K hK).2.2.2.2.2.2.2.1) τ hτ)))
      hf_unif
      (fun k τ hτ => by
        obtain ⟨hGc, hGper, hGhm, hGext, _, _⟩ := (hVOf_props (φ k) (hφ_ge k)).2 τ hτ
        exact ⟨hGc, hGper, hmLeRaw_mono_bound hMG0_nn (le_max_left _ _) (hmLeRaw_mono_order (by omega) hGhm), hGext⟩)
      (fun k p hp => by
        obtain ⟨⟨_, _, hVm, _⟩, _⟩ := hVOf_props (φ k) (hφ_ge k)
        have hp' : p.2 ∈ symE S.P.lo S.P.hi := by rwa [← profile_E_eq_symE S.P]
        have hcomp := (fullGalEvalCLM hlo hlt N (φ k) i hi1 p hp').continuous.comp_aestronglyMeasurable hVm
        exact hcomp.congr (Eventually.of_forall fun τ => fullGalEvalCLM_apply hlo hlt N (φ k) i hi1 p hp' _))
      (fun k τ hτ p hp => ((hVOf_props (φ k) (hφ_ge k)).2 τ hτ).2.2.2.2.2 p hp)
      (fun k s₁ hs₁ s₂ hs₂ p hp => hgal_pt_diff (φ k) (hφ_ge k) s₁ hs₁ s₂ hs₂ p hp)
  have hinit : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → f (lv.se lamf) p = fI p + liftZ S lamf N Ap α β p := by
    intro p hp
    have hlhs : Tendsto (fun k => uOf (φ k) (hφ_ge k) (lv.se lamf) p) atTop (𝓝 (f (lv.se lamf) p)) := by
      rw [Metric.tendsto_atTop]; intro ε' hε'
      obtain ⟨k₀, hk₀⟩ := hf_unif (ε' / 2) (by positivity)
      exact ⟨k₀, fun k hk => by
        rw [Real.dist_eq]
        exact (hk₀ k hk (lv.se lamf) (left_mem_Icc.mpr hse) p ⟨trivial, hp⟩).trans_lt (by linarith)⟩
    have hval_k : ∀ k, uOf (φ k) (hφ_ge k) (lv.se lamf) p =
        fullGalSynth N (φ k) 2 (fullGalProj S.P.lo S.P.hi N (φ k) 2 fI) p +
          liftZ S lamf N Ap (α_seq (φ k) (hφ_ge k)) (β_seq (φ k) (hφ_ge k)) p := fun k => by
      have h1 := (hGal (φ k) (hφ_ge k)).2.2.2.2.2.1 ⟨lv.se lamf, left_mem_Icc.mpr hse⟩
      rw [intervalIntegral.integral_same, add_zero] at h1
      dsimp only [uOf]
      rw [Set.projIcc_of_mem hse (left_mem_Icc.mpr hse), h1]
      have hp' : p.2 ∈ symE S.P.lo S.P.hi := by rwa [← profile_E_eq_symE S.P]
      have hadd := map_add (fullGalEvalCLM hlo hlt N (φ k) i hi1 p hp')
        (fullGalProj S.P.lo S.P.hi N (φ k) i fI)
        (lift_seq (φ k) (hφ_ge k) (α_seq (φ k) (hφ_ge k)) (β_seq (φ k) (hφ_ge k)))
      simp only [fullGalEvalCLM_apply hlo hlt N (φ k) i hi1 p hp'] at hadd
      rw [hadd, (hGal (φ k) (hφ_ge k)).2.2.1 _ _ p hp,
        fullGalSynth_fullGalProj_eq_lower hP hN (by omega : 1 ≤ 2) hi2 hAI hfI_gr.c1.continuousOn hfI_gr.bound hp]
    have hfI_lim : Tendsto (fun k => fullGalSynth N (φ k) 2 (fullGalProj S.P.lo S.P.hi N (φ k) 2 fI) p)
        atTop (𝓝 (fI p)) := by
      rw [Metric.tendsto_atTop]; intro ε' hε'
      let c1 : ℝ := (S.P.hi - S.P.lo)⁻¹ * √(S.P.hi - S.P.lo) + √(S.P.hi - S.P.lo)
      have h0 : Tendsto (fun k => 2 * √2 * c1 * ((N : ℝ) / ((φ k : ℕ) : ℝ)) * AI) atTop (𝓝 0) := by
        have hinv : Tendsto (fun k => (N : ℝ) / ((φ k : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
        simpa using ((hinv.const_mul (2 * √2 * c1)).mul_const AI)
      obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((tendsto_order.1 h0).2 ε' hε')
      refine ⟨k₀, fun k hk => ?_⟩
      rw [Real.dist_eq, abs_sub_comm]
      exact (fullGal_tail_abs_le hP hN (hφ_pos k) hAI hfI_gr.per hfI_gr.c1.continuousOn
        (hmLeRaw_mono_order (by omega) hfI_gr.bound) p hp).trans_lt (hk₀ k hk)
    have hlift_lim : Tendsto (fun k => liftZ S lamf N Ap (α_seq (φ k) (hφ_ge k)) (β_seq (φ k) (hφ_ge k)) p)
        atTop (𝓝 (liftZ S lamf N Ap α β p)) := by
      unfold liftZ
      refine tendsto_finset_sum_local Ap fun n _ => ?_
      have hα_t := (hαβ_lim n).1.comp hφ₁_mono.tendsto_atTop
      have hβ_t := (hαβ_lim n).2.comp hφ₁_mono.tendsto_atTop
      exact ((((hα_t.mul_const _).sub (hβ_t.mul_const _)).mul_const _).sub
        (((hβ_t.mul_const _).add (hα_t.mul_const _)).mul_const _)).const_mul _
    exact tendsto_nhds_unique hlhs ((hfI_lim.add hlift_lim).congr fun k => (hval_k k).symm)
  have hfinal : ProjEq S lamf N Ap (f 0) (fun _ => 0) (fun _ => 0) := by
    refine projEq_zero_of_tendsto_uniform hS hN hlamf_pos hLpos hAp
      (fn := fun k => uOf (φ k) (hφ_ge k) 0)
      (fun k => fullGalSynth_continuousOn hP hi1 _) (hf_c 0 (right_mem_Icc.mpr hse))
      (fun k => by
        have h1 := (hGal (φ k) (hφ_ge k)).2.2.2.2.2.2.1
        dsimp only [uOf]; rwa [Set.projIcc_of_mem hse (right_mem_Icc.mpr hse)])
      (fun δ hδ => by
        obtain ⟨k₀, hk₀⟩ := hf_unif δ hδ
        exact ⟨k₀, fun k hk p hp => hk₀ k hk 0 (right_mem_Icc.mpr hse) p hp⟩)
  exact ⟨f, α, β, ⟨hsrc, hcont, heqn, hinit, hfinal⟩, hαβ_supp, hLSC_hi, hLSC_wtd, hLSC_ran⟩

end SQG.TermClose
