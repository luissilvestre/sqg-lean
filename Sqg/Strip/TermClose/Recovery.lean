/-
`sqg.tex`, Section 10.2 (`p:terminal`, lines 2065–2105):
Higher-order `H^i` recovery (`i = m - 1, m`, `8 ≤ m`) for the Galerkin terminal solutions
constructed in `Sqg/Strip/TermClose/HighL2.lean`:

- Section 1: Global smoothness of `w_φ(y) = sign(y) φ(y)`, `wtdFullGalCLM`, `fullGalDxInvCLM`,
  exact Bessel bound `modeVecH_sub_norm_le_L2`, and weak-derivative / commutator wrappers
  (`smooth_comm_wtd_horiz_le`, `smooth_comm_mixed_le`, `rough_comm_mixed_and_wtd_le`).
- Section 2: Uniform reference-data bounds `rec_rf_bounds` for `cSmOp`, `rf.cr`, `RvOp`, `R0Op`.
- Section 3: Horizontal weighted energy bound `(e:vhigh)` (`galerkin_vhigh_bound`).
- Section 4: Vertical derivative recovery induction `(e:rawrecover)` (`galerkin_vertical_recovery`)
  via `SQG.Terminal.vertical_recovery_induction`.
- Section 5: Master export `SQG.TermClose.galerkin_terminal_high_bound`.

Strictly upstream of `Sqg/Strip/Terminal.lean` (imports ONLY `Sqg.Strip.TermClose.RecoveryAux`
and `Sqg.Strip.Terminal.Recovery`). Zero `sorry`, zero `maxHeartbeats`, standard Lean axioms only.
-/
import Sqg.Strip.TermClose.RecoveryAux
import Sqg.Strip.Terminal.Recovery

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal ENNReal BigOperators Classical

noncomputable section

namespace SQG.TermClose

open SQG SQG.Cyl SQG.PassageAux

/-! ### Section 1: Smoothness of `sign · φ`, `wtdFullGalCLM`, `modeVecH_sub_norm_le_L2`, and commutator wrappers -/

private lemma uniqueDiffOn_univ_prod_symE_rec {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) :
    UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ symE lo hi) := by
  have h1 : UniqueDiffOn ℝ (symE lo hi) := by
    intro y hy
    rw [symE_eq_union hlo] at hy ⊢
    rcases hy with hy | hy
    · exact (uniqueDiffOn_Icc (a := -hi) (b := -lo) (by linarith) y hy).mono subset_union_left
    · exact (uniqueDiffOn_Icc hlt y hy).mono subset_union_right
  exact uniqueDiffOn_univ.prod h1

private lemma isFiniteMeasure_cylMeas_rec {N : ℕ} {lo hi : ℝ} (_hN : 1 ≤ N) (hlo : 0 < lo) :
    IsFiniteMeasure (cylMeas (N : ℝ) lo hi) := by
  have hcyl : cylMeas (N : ℝ) lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  rw [hcyl]
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Ioc_lt_top (isCompact_symE (hi := hi) hlo).measure_lt_top

private lemma sum_choose_prod_rec (a b : ℕ) :
    (∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1), (a.choose c * b.choose d : ℝ)) =
      (2 : ℝ) ^ (a + b) := by
  have h1 : ∀ c, (∑ d ∈ Finset.range (b + 1), (a.choose c * b.choose d : ℝ)) =
      (a.choose c : ℝ) * (2 : ℝ) ^ b := fun c => by
    rw [← Finset.mul_sum]
    congr 1; exact_mod_cast Nat.sum_range_choose b
  simp_rw [h1, ← Finset.sum_mul]
  rw [show (∑ c ∈ Finset.range (a + 1), (a.choose c : ℝ)) = (2 : ℝ) ^ a by exact_mod_cast Nat.sum_range_choose a,
    pow_add]

/-- The weighted profile `w_φ(y) = Real.sign y * P.φ y` is globally `C^∞` on `ℝ`
(since `P.φ` vanishes identically on `Ioo (-P.lo) P.lo`). -/
lemma sign_mul_phi_contDiff {P : Profile} (hP : P.IsStrip) :
    ContDiff ℝ ∞ (fun y : ℝ => Real.sign y * P.φ y) := by
  rw [contDiff_iff_contDiffAt]
  intro y₀
  rcases lt_trichotomy y₀ 0 with hy | rfl | hy
  · refine (hP.φ_smooth.neg.contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds (mem_Iio.2 hy)] with y hy'
    rw [Real.sign_of_neg hy']; ring
  · refine (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-P.lo) P.lo from ⟨by linarith [hP.lo_pos], hP.lo_pos⟩)]
      with y hy'
    have hφ0 : P.φ y = 0 := by
      rcases le_total 0 y with h0 | h0
      · exact hP.φ_zero y h0 (fun h => by linarith [h.1, hy'.2])
      · rw [← hP.φ_even]; exact hP.φ_zero (-y) (by linarith) (fun h => by linarith [h.1, hy'.1])
    simp [hφ0]
  · refine hP.φ_smooth.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.2 hy)] with y hy'
    rw [Real.sign_of_pos hy', one_mul]

/-- Exact algebraic identity `wtdFn P (R0Op ... f) = RvOp ... (wtdFn P f)`. -/
lemma wtdFn_R0Op_eq_RvOp_rec (ϱ : GevreyBump) (k : Option ℝ) (P : Profile)
    (lamf lam Bhat : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (Z f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wtdFn P (R0Op ϱ k P lamf lam Bhat Φ Z f) p =
      RvOp ϱ k P lamf lam Bhat Φ Z (wtdFn P f) p := by
  have hp_eq : (fun q : ℝ × ℝ => P.p q.2 * f q) = fun q : ℝ × ℝ => P.φ q.2 ^ 2 * Real.sign q.2 * f q := by
    funext q; unfold Profile.p; ring
  have hp_eq' : (fun q : ℝ × ℝ => P.φ q.2 * (Real.sign q.2 * P.φ q.2 * f q)) =
      fun q : ℝ × ℝ => P.φ q.2 ^ 2 * Real.sign q.2 * f q := by
    funext q; ring
  dsimp only [wtdFn, R0Op, RvOp]
  rw [hp_eq, hp_eq']; ring

/-- Modewise multiplication by `w_φ(y) = Real.sign y * P.φ y` as a CLM on `FullGalH`. -/
def wtdFullGalCLM {P : Profile} (hP : P.IsStrip) (K r : ℕ) :
    FullGalH P.lo P.hi K r →L[ℝ] FullGalH P.lo P.hi K r :=
  let M := H1D.mulSmoothCLM hP.lo_pos hP.lo_lt_hi r (fun y => Real.sign y * P.φ y) (sign_mul_phi_contDiff hP)
  (M.comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((ContinuousLinearMap.pi fun n : {n : ℕ // n ∈ Finset.Icc 1 K} =>
      ((M.comp (ContinuousLinearMap.fst ℝ _ _)).prod (M.comp (ContinuousLinearMap.snd ℝ _ _))).comp
        (ContinuousLinearMap.proj n)).comp (ContinuousLinearMap.snd ℝ _ _))

/-- Inverse of `fullGalDxCLM` on mean-zero modes `n ∈ Icc 1 K`. -/
def fullGalDxInvCLM {lo hi : ℝ} (N K r : ℕ) :
    FullGalH lo hi K r →L[ℝ] FullGalH lo hi K r :=
  (0 : FullGalH lo hi K r →L[ℝ] H1D lo hi r).prod
    ((ContinuousLinearMap.pi fun n : {n : ℕ // n ∈ Finset.Icc 1 K} =>
      let wi : ℝ := (N : ℝ) / (n.1 : ℝ)
      (((-wi) • ContinuousLinearMap.snd ℝ (H1D lo hi r) (H1D lo hi r)).prod
        (wi • ContinuousLinearMap.fst ℝ (H1D lo hi r) (H1D lo hi r))).comp
        (ContinuousLinearMap.proj n)).comp (ContinuousLinearMap.snd ℝ _ _))

/-- Iterated `a`-fold application of `fullGalDxInvCLM`. -/
def fullGalDxInvPowCLM {lo hi : ℝ} (N K r : ℕ) :
    ℕ → (FullGalH lo hi K r →L[ℝ] FullGalH lo hi K r)
  | 0 => ContinuousLinearMap.id ℝ _
  | a + 1 => (fullGalDxInvCLM N K r).comp (fullGalDxInvPowCLM N K r a)

lemma fullGalDxCLM_comp_dxInv {lo hi : ℝ} {N K r : ℕ} (hN : 1 ≤ N)
    (U : FullGalH lo hi K r) (hU0 : U.1 = 0) :
    fullGalDxCLM N K r (fullGalDxInvCLM N K r U) = U := by
  apply Prod.ext
  · change (0 : H1D lo hi r) = U.1; exact hU0.symm
  · funext n
    have hn1 : 1 ≤ n.1 := (Finset.mem_Icc.1 n.2).1
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    have hnpos : (0 : ℝ) < n.1 := Nat.cast_pos.2 (by omega)
    have hmul : ((n.1 : ℝ) / (N : ℝ)) * ((N : ℝ) / (n.1 : ℝ)) = 1 := by field_simp [hNpos.ne', hnpos.ne']
    apply Prod.ext
    · change ((n.1 : ℝ) / (N : ℝ)) • (((N : ℝ) / (n.1 : ℝ)) • (U.2 n).1) = (U.2 n).1
      rw [smul_smul, hmul, one_smul]
    · change (-((n.1 : ℝ) / (N : ℝ))) • ((-((N : ℝ) / (n.1 : ℝ))) • (U.2 n).2) = (U.2 n).2
      rw [smul_smul, neg_mul_neg, hmul, one_smul]

lemma fullGalDxPowCLM_comp_dxInvPow {lo hi : ℝ} {N K r : ℕ} (hN : 1 ≤ N)
    (a : ℕ) (U : FullGalH lo hi K r) (hU0 : U.1 = 0) :
    fullGalDxPowCLM N K r a (fullGalDxInvPowCLM N K r a U) = U := by
  induction a generalizing U with
  | zero => rfl
  | succ a ih =>
    have hinv0 : (fullGalDxInvCLM N K r U).1 = 0 := rfl
    have hstep : fullGalDxPowCLM N K r (a + 1) (fullGalDxInvPowCLM N K r (a + 1) U) =
        fullGalDxCLM N K r (fullGalDxPowCLM N K r a (fullGalDxInvPowCLM N K r a (fullGalDxInvCLM N K r U))) := by
      rw [fullGalDxPowCLM_succ]
      have hcomm : ∀ k (V : FullGalH lo hi K r),
          fullGalDxInvPowCLM N K r (k + 1) V = fullGalDxInvPowCLM N K r k (fullGalDxInvCLM N K r V) := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro V; change fullGalDxInvCLM N K r (fullGalDxInvPowCLM N K r (k + 1) V) =
            fullGalDxInvCLM N K r (fullGalDxInvPowCLM N K r k (fullGalDxInvCLM N K r V))
          rw [ihk V]
      rw [hcomm a U]
    rw [hstep, ih (fullGalDxInvCLM N K r U) hinv0, fullGalDxCLM_comp_dxInv hN U hU0]

lemma wtdFullGalCLM_dx_comm {P : Profile} (hP : P.IsStrip) (N K r : ℕ)
    (U : FullGalH P.lo P.hi K r) :
    wtdFullGalCLM hP K r (fullGalDxCLM N K r U) = fullGalDxCLM N K r (wtdFullGalCLM hP K r U) := by
  have hw := sign_mul_phi_contDiff hP
  apply Prod.ext
  · change H1D.mulSmoothCLM hP.lo_pos hP.lo_lt_hi r (fun y => Real.sign y * P.φ y) hw 0 = 0
    exact map_zero _
  · funext n; apply Prod.ext
    · change H1D.mulSmoothCLM hP.lo_pos hP.lo_lt_hi r (fun y => Real.sign y * P.φ y) hw
          (((n.1 : ℝ) / (N : ℝ)) • (U.2 n).2) =
        ((n.1 : ℝ) / (N : ℝ)) • H1D.mulSmoothCLM hP.lo_pos hP.lo_lt_hi r (fun y => Real.sign y * P.φ y) hw (U.2 n).2
      exact map_smul _ _ _
    · change H1D.mulSmoothCLM hP.lo_pos hP.lo_lt_hi r (fun y => Real.sign y * P.φ y) hw
          ((-((n.1 : ℝ) / (N : ℝ))) • (U.2 n).1) =
        (-((n.1 : ℝ) / (N : ℝ))) • H1D.mulSmoothCLM hP.lo_pos hP.lo_lt_hi r (fun y => Real.sign y * P.φ y) hw (U.2 n).1
      exact map_smul _ _ _

lemma wtdFullGalCLM_dxPow_comm {P : Profile} (hP : P.IsStrip) (N K r a : ℕ)
    (U : FullGalH P.lo P.hi K r) :
    wtdFullGalCLM hP K r (fullGalDxPowCLM N K r a U) =
      fullGalDxPowCLM N K r a (wtdFullGalCLM hP K r U) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [fullGalDxPowCLM_succ, fullGalDxPowCLM_succ, wtdFullGalCLM_dx_comm, ih]

lemma derivL2CLM_zero_mulSmooth_wφ {P : Profile} (hP : P.IsStrip) (r : ℕ) (u : H1D P.lo P.hi r) :
    H1D.derivL2CLM hP.lo_pos hP.lo_lt_hi r 0
        (H1D.mulSmoothCLM hP.lo_pos hP.lo_lt_hi r (fun y => Real.sign y * P.φ y) (sign_mul_phi_contDiff hP) u) =
      wtdH1DCLM hP r u := by
  apply Lp.ext
  filter_upwards [H1D.derivL2CLM_coeFn hP.lo_pos hP.lo_lt_hi r 0 (Nat.zero_le r) _,
    (H1D.mulSmoothCLM_derivRep hP.lo_pos hP.lo_lt_hi r (fun y => Real.sign y * P.φ y)
      (sign_mul_phi_contDiff hP) u 0 (Nat.zero_le r)).1,
    wtdH1DCLM_coeFn hP r u] with y h1 hm hw
  rw [h1, hm, hw]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.sub_self,
    iteratedDeriv_zero, Nat.cast_one, one_mul]

/-- `wtdFn P g` preserves `HmLe r` with a profile-only constant `C_wtd`. -/
lemma exists_wtdFn_hmLe_const {P : Profile} (hP : P.IsStrip) (r : ℕ) :
    ∃ C_wtd : ℝ, 0 < C_wtd ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {g : ℝ × ℝ → ℝ} {A : ℝ}, 0 ≤ A →
        ContinuousOn g (univ ×ˢ P.E) → HmLe (N : ℝ) P r g A →
        ContinuousOn (wtdFn P g) (univ ×ˢ P.E) ∧ HmLe (N : ℝ) P r (wtdFn P g) (C_wtd * A) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hw_cd := sign_mul_phi_contDiff hP
  have hcd2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => Real.sign q.2 * P.φ q.2) := hw_cd.comp contDiff_snd
  have hstep : ∀ d : ℕ, ∃ Md : ℝ, 0 < Md ∧ ∀ y ∈ P.E,
      ‖iteratedFDeriv ℝ d (fun q : ℝ × ℝ => Real.sign q.2 * P.φ q.2) (0, y)‖ ≤ Md := fun d => by
    obtain ⟨M, hM⟩ := (isCompact_symE hlo (hi := P.hi)).exists_bound_of_continuousOn
      (((hcd2.continuous_iteratedFDeriv (m := d) (WithTop.coe_le_coe.2 le_top)).comp
        ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)).continuousOn)
    exact ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun y hy =>
      (hM y hy).trans (le_max_left _ _)⟩
  let Mf : ℕ → ℝ := fun d => (hstep d).choose
  set Mw : ℝ := (∑ d ∈ Finset.range (r + 1), Mf d) + 1
  have hMw_pos : 0 < Mw := by
    have : 0 ≤ ∑ d ∈ Finset.range (r + 1), Mf d := Finset.sum_nonneg fun d _ => (hstep d).choose_spec.1.le
    linarith
  have hMw_cm : CmLe P r (fun q : ℝ × ℝ => Real.sign q.2 * P.φ q.2) Mw := by
    refine ⟨hcd2.contDiffOn.of_le (WithTop.coe_le_coe.2 le_top), fun d hd q hq => ?_⟩
    have hshift : iteratedFDerivWithin ℝ d (fun p : ℝ × ℝ => Real.sign p.2 * P.φ p.2) (univ ×ˢ P.E) q =
        iteratedFDeriv ℝ d (fun p : ℝ × ℝ => Real.sign p.2 * P.φ p.2) (0, q.2) := by
      have hu : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
        rw [profile_E_eq_symE P]; exact uniqueDiffOn_univ_prod_symE_rec hlo hlt
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hu (hcd2.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) hq]
      let g : ℝ × ℝ → ℝ := fun z => Real.sign z.2 * P.φ z.2
      have htr : iteratedFDeriv ℝ d g q = iteratedFDeriv ℝ d (fun p => g (p + (-q.1, 0))) q :=
        congrArg (fun F => iteratedFDeriv ℝ d F q) (funext fun ⟨_, _⟩ => by simp [g])
      change iteratedFDeriv ℝ d g q = iteratedFDeriv ℝ d g (0, q.2)
      rw [htr, iteratedFDeriv_comp_add_right]
      congr 1; ext <;> simp
    rw [hshift]
    have h1 := (hstep d).choose_spec.2 q.2 hq.2
    have h2 : Mf d ≤ ∑ k ∈ Finset.range (r + 1), Mf k :=
      Finset.single_le_sum (fun k _ => (hstep k).choose_spec.1.le) (Finset.mem_range.2 (Nat.lt_succ_of_le hd))
    linarith
  refine ⟨((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * Mw, by positivity, fun {N} hN {g A} hA hg_c hg_hm => ?_⟩
  have hg_int : IntegrableOn g (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) volume :=
    ((hg_c.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE (hi := P.hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact ⟨(hcd2.continuous.continuousOn).mul hg_c,
    hmLeRaw_mul_cm hN1 hlo hlt hMw_pos.le hA (fun _ => rfl) hMw_cm.1 hMw_cm.2 hg_int hg_hm⟩

lemma fullGalProj_wtdFn_eq {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) {g : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hg_c : ContinuousOn g (univ ×ˢ P.E)) (hg_hm : HmLe (N : ℝ) P r g A) :
    fullGalProj P.lo P.hi N K r (wtdFn P g) = wtdFullGalCLM hP K r (fullGalProj P.lo P.hi N K r g) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  obtain ⟨_, _, hExt⟩ := fullGalProj_props hP r hr
  obtain ⟨h0, hcs, _, _⟩ := hExt (K := K) hN hA hg_c hg_hm
  obtain ⟨C_wtd, hCwtd_pos, hWtd⟩ := exists_wtdFn_hmLe_const hP r
  obtain ⟨hwg_c, hwg_hm⟩ := hWtd hN hA hg_c hg_hm
  obtain ⟨hw0, hwcs, _, _⟩ := hExt (K := K) hN (by positivity) hwg_c hwg_hm
  have hw_cd := sign_mul_phi_contDiff hP
  have hmul_pt : ∀ (u : H1D P.lo P.hi r) (y : ℝ), y ∈ P.E →
      H1D.derivRep P.lo P.hi r (H1D.mulSmoothCLM hlo hlt r (fun t => Real.sign t * P.φ t) hw_cd u) 0 y =
        Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r u 0 y := fun u y hy => by
    have h1 := (H1D.mulSmoothCLM_derivRep hlo hlt r (fun t => Real.sign t * P.φ t) hw_cd u 0 (Nat.zero_le r)).2 hr y hy
    simpa [Finset.range_one, iteratedDeriv_zero] using h1
  apply Prod.ext
  · exact extractH1D_eq_unique hlo hlt fun y hy => by
      change H1D.derivRep P.lo P.hi r (H1D.mulSmoothCLM hlo hlt r (fun t => Real.sign t * P.φ t) hw_cd
          (fullGalProj P.lo P.hi N K r g).1) 0 y = fMode0Raw N (wtdFn P g) y
      rw [hmul_pt _ y hy, h0 y hy]
      unfold fMode0Raw wtdFn
      have hpull : (∫ x in (0 : ℝ)..(2 * π * N), Real.sign y * P.φ y * g (x, y)) =
          Real.sign y * P.φ y * ∫ x in (0 : ℝ)..(2 * π * N), g (x, y) := intervalIntegral.integral_const_mul _ _
      rw [hpull]; ring
  · funext n; apply Prod.ext
    · exact extractH1D_eq_unique hlo hlt fun y hy => by
        change H1D.derivRep P.lo P.hi r (H1D.mulSmoothCLM hlo hlt r (fun t => Real.sign t * P.φ t) hw_cd
            ((fullGalProj P.lo P.hi N K r g).2 n).1) 0 y = fModeCosRaw N n.1 (wtdFn P g) y
        rw [hmul_pt _ y hy, (hcs n y hy).1]
        unfold fModeCosRaw wtdFn
        have hrew : (fun x => Real.sign y * P.φ y * g (x, y) * cos ((n.1 : ℝ) * x / (N : ℝ))) =
            fun x => (Real.sign y * P.φ y) * (g (x, y) * cos ((n.1 : ℝ) * x / (N : ℝ))) := funext fun _ => by ring
        rw [hrew, intervalIntegral.integral_const_mul]; ring
    · exact extractH1D_eq_unique hlo hlt fun y hy => by
        change H1D.derivRep P.lo P.hi r (H1D.mulSmoothCLM hlo hlt r (fun t => Real.sign t * P.φ t) hw_cd
            ((fullGalProj P.lo P.hi N K r g).2 n).2) 0 y = fModeSinRaw N n.1 (wtdFn P g) y
        rw [hmul_pt _ y hy, (hcs n y hy).2]
        unfold fModeSinRaw wtdFn
        have hrew : (fun x => Real.sign y * P.φ y * g (x, y) * sin ((n.1 : ℝ) * x / (N : ℝ))) =
            fun x => (Real.sign y * P.φ y) * (g (x, y) * sin ((n.1 : ℝ) * x / (N : ℝ))) := funext fun _ => by ring
        rw [hrew, intervalIntegral.integral_const_mul]; ring

/-- **Exact Bessel bound for difference of `H`-band projections at horizontal orders `a` and `0`:**
`√(π N) * ‖fullGalToModeVec H (dxPow a (proj g₁)) - fullGalToModeVec H (proj g₂)‖ ≤ ‖W₁ - W₂‖`! -/
theorem modeVecH_sub_norm_le_L2 {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) {B : Finset ℕ} (hB : B ⊆ Finset.Icc 1 K) (a : ℕ)
    {g₁ g₂ : ℝ × ℝ → ℝ} {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hg₁_c : ContinuousOn g₁ (univ ×ˢ P.E)) (hg₁_hm : HmLe (N : ℝ) P r g₁ A₁)
    (hg₂_c : ContinuousOn g₂ (univ ×ˢ P.E)) (hg₂_hm : HmLe (N : ℝ) P r g₂ A₂)
    {W₁ W₂ : Lp ℝ 2 (cylMeas (N : ℝ) P.lo P.hi)}
    (hW₁ : HasWeakDxy (N : ℝ) P.lo P.hi a 0 (wtdFn P g₁) W₁)
    (hW₂ : HasWeakDxy (N : ℝ) P.lo P.hi 0 0 (wtdFn P g₂) W₂) :
    √(π * (N : ℝ)) *
      ‖fullGalToModeVec hP K r B hB (fullGalDxPowCLM N K r a (fullGalProj P.lo P.hi N K r g₁)) -
        fullGalToModeVec hP K r B hB (fullGalProj P.lo P.hi N K r g₂)‖ ≤
      ‖W₁ - W₂‖ := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hw := sign_mul_phi_contDiff hP
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hpiN_pos : 0 < π * (N : ℝ) := by positivity
  obtain ⟨C_wtd, hCwtd_pos, hWtd⟩ := exists_wtdFn_hmLe_const hP r
  obtain ⟨hwg₁_c, hwg₁_hm⟩ := hWtd hN hA₁ hg₁_c hg₁_hm
  obtain ⟨hwg₂_c, hwg₂_hm⟩ := hWtd hN hA₂ hg₂_c hg₂_hm
  let P₁ := fullGalDxPowCLM N K r a (fullGalProj P.lo P.hi N K r g₁)
  let P₂ := fullGalProj P.lo P.hi N K r g₂
  let V := fullGalBandRestrict B (P₁ - P₂)
  let U_w := wtdFullGalCLM hP K r V
  have hUw0 : U_w.1 = 0 := by
    change H1D.mulSmoothCLM hlo hlt r (fun y => Real.sign y * P.φ y) hw (fullGalBandRestrict B (P₁ - P₂)).1 = 0
    have hV0 : V.1 = 0 := rfl
    rw [hV0, map_zero]
  let U_anti := fullGalDxInvPowCLM N K r a U_w
  have hanti_eq : fullGalDxPowCLM N K r a U_anti = U_w :=
    fullGalDxPowCLM_comp_dxInvPow hN a U_w hUw0
  have hU_mode_wtd : ∀ (X : FullGalH P.lo P.hi K r) (n : {n : ℕ // n ∈ Finset.Icc 1 K}),
      H1D.derivL2CLM hlo hlt r 0 ((wtdFullGalCLM hP K r X).2 n).1 = wtdH1DCLM hP r (X.2 n).1 ∧
      H1D.derivL2CLM hlo hlt r 0 ((wtdFullGalCLM hP K r X).2 n).2 = wtdH1DCLM hP r (X.2 n).2 := fun X n =>
    ⟨derivL2CLM_zero_mulSmooth_wφ hP r (X.2 n).1, derivL2CLM_zero_mulSmooth_wφ hP r (X.2 n).2⟩
  have hI1 := fullGalDerivToL2CLM_inner_proj_eq hP hN hr (by positivity) hwg₁_c hwg₁_hm U_anti a 0 (Nat.zero_le r) hW₁
  have hI2 := fullGalDerivToL2CLM_inner_proj_eq hP hN hr (by positivity) hwg₂_c hwg₂_hm U_w 0 0 (Nat.zero_le r) hW₂
  have hWFun_eq : fullGalWFun N K r U_anti a 0 = fullGalWFun N K r U_w 0 0 := by
    unfold fullGalWFun; rw [hanti_eq, fullGalDxPowCLM_zero]
  rw [hWFun_eq] at hI1
  have hsub_int : ⟪fullGalDerivToL2CLM hP N K r a 0 (fullGalProj P.lo P.hi N K r (wtdFn P g₁)),
        fullL2ParsevalM P N K (fullGalDerivToL2CLM hP N K r a 0 U_anti)⟫ -
      ⟪fullGalDerivToL2CLM hP N K r 0 0 (fullGalProj P.lo P.hi N K r (wtdFn P g₂)),
        fullL2ParsevalM P N K (fullGalDerivToL2CLM hP N K r 0 0 U_w)⟫ =
      ∫ q, ((W₁ - W₂ : Lp ℝ 2 (cylMeas (N : ℝ) P.lo P.hi)) : ℝ × ℝ → ℝ) q *
        fullGalWFun N K r U_w 0 0 q ∂(cylMeas (N : ℝ) P.lo P.hi) := by
    rw [hI1, hI2]
    have hUw_lp := fullGalWFun_memLp hlo hlt N U_w 0 0 (Nat.zero_le r)
    have hsub := integral_sub ((Lp.memLp W₁).integrable_mul hUw_lp) ((Lp.memLp W₂).integrable_mul hUw_lp)
    change (∫ q, ((W₁ : ℝ × ℝ → ℝ) * fullGalWFun N K r U_w 0 0) q ∂(cylMeas (N : ℝ) P.lo P.hi)) -
        (∫ q, ((W₂ : ℝ × ℝ → ℝ) * fullGalWFun N K r U_w 0 0) q ∂(cylMeas (N : ℝ) P.lo P.hi)) = _
    rw [← hsub]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub W₁ W₂] with q hq
    rw [hq, Pi.sub_apply]; simp only [Pi.mul_apply]; ring
  have hsum_B_eq : (∑ n : {n : ℕ // n ∈ B}, ‖(fullGalToModeVec hP K r B hB P₁ - fullGalToModeVec hP K r B hB P₂) n‖ ^ 2) =
      ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
        if n.1 ∈ B then ‖wtdH1DCLM hP r (P₁.2 n).1 - wtdH1DCLM hP r (P₂.2 n).1‖ ^ 2 +
          ‖wtdH1DCLM hP r (P₁.2 n).2 - wtdH1DCLM hP r (P₂.2 n).2‖ ^ 2 else 0 := by
    let F : ℕ → ℝ := fun n =>
      if h : n ∈ Finset.Icc 1 K then
        ‖wtdH1DCLM hP r (P₁.2 ⟨n, h⟩).1 - wtdH1DCLM hP r (P₂.2 ⟨n, h⟩).1‖ ^ 2 +
        ‖wtdH1DCLM hP r (P₁.2 ⟨n, h⟩).2 - wtdH1DCLM hP r (P₂.2 ⟨n, h⟩).2‖ ^ 2
      else 0
    have h1 : (∑ n : {n : ℕ // n ∈ B}, ‖(fullGalToModeVec hP K r B hB P₁ - fullGalToModeVec hP K r B hB P₂) n‖ ^ 2) =
        ∑ n ∈ B, if n ∈ B then F n else 0 := by
      rw [Finset.univ_eq_attach, ← Finset.sum_attach B]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [ite_eq_left n.2]; dsimp only [F]; rw [dite_eq_left (hB n.2), WithLp.prod_norm_sq_eq_of_L2]; rfl
    have h2 : (∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
          if n.1 ∈ B then ‖wtdH1DCLM hP r (P₁.2 n).1 - wtdH1DCLM hP r (P₂.2 n).1‖ ^ 2 +
            ‖wtdH1DCLM hP r (P₁.2 n).2 - wtdH1DCLM hP r (P₂.2 n).2‖ ^ 2 else 0) =
        ∑ n ∈ Finset.Icc 1 K, if n ∈ B then F n else 0 := by
      rw [Finset.univ_eq_attach, ← Finset.sum_attach (Finset.Icc 1 K)]
      refine Finset.sum_congr rfl fun n _ => by
        by_cases h : n.1 ∈ B
        · rw [ite_eq_left h, ite_eq_left h]; dsimp only [F]; rw [dite_eq_left n.2]
        · rw [ite_eq_right h, ite_eq_right h]
    rw [h1, h2]
    exact Finset.sum_subset hB fun n _ hnot => ite_eq_right hnot
  have hUanti0 : U_anti.1 = 0 := by
    cases a with
    | zero => exact hUw0
    | succ a' => rfl
  have hLHS_eq : ⟪fullGalDerivToL2CLM hP N K r a 0 (fullGalProj P.lo P.hi N K r (wtdFn P g₁)),
        fullL2ParsevalM P N K (fullGalDerivToL2CLM hP N K r a 0 U_anti)⟫ -
      ⟪fullGalDerivToL2CLM hP N K r 0 0 (fullGalProj P.lo P.hi N K r (wtdFn P g₂)),
        fullL2ParsevalM P N K (fullGalDerivToL2CLM hP N K r 0 0 U_w)⟫ =
      π * (N : ℝ) * ‖fullGalToModeVec hP K r B hB P₁ - fullGalToModeVec hP K r B hB P₂‖ ^ 2 := by
    rw [fullGalProj_wtdFn_eq hP hN hr hA₁ hg₁_c hg₁_hm,
      fullGalProj_wtdFn_eq hP hN hr hA₂ hg₂_c hg₂_hm,
      fullGalDerivToL2CLM_inner_eq, fullGalDerivToL2CLM_inner_eq,
      hanti_eq, fullGalDxPowCLM_zero, fullGalDxPowCLM_zero,
      ← wtdFullGalCLM_dxPow_comm hP N K r a, hUw0, hUanti0]
    simp only [map_zero, inner_zero_right, mul_zero, ite_self, zero_add]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg (fun z : ℝ => π * (N : ℝ) * z) ?_
    rw [PiLp.norm_sq_eq_of_L2, hsum_B_eq]
    refine Finset.sum_congr rfl fun n _ => ?_
    change (⟪H1D.derivL2CLM hlo hlt r 0 ((wtdFullGalCLM hP K r P₁).2 n).1,
          H1D.derivL2CLM hlo hlt r 0 ((wtdFullGalCLM hP K r V).2 n).1⟫ +
        ⟪H1D.derivL2CLM hlo hlt r 0 ((wtdFullGalCLM hP K r P₁).2 n).2,
          H1D.derivL2CLM hlo hlt r 0 ((wtdFullGalCLM hP K r V).2 n).2⟫) -
      (⟪H1D.derivL2CLM hlo hlt r 0 ((wtdFullGalCLM hP K r P₂).2 n).1,
          H1D.derivL2CLM hlo hlt r 0 ((wtdFullGalCLM hP K r V).2 n).1⟫ +
        ⟪H1D.derivL2CLM hlo hlt r 0 ((wtdFullGalCLM hP K r P₂).2 n).2,
          H1D.derivL2CLM hlo hlt r 0 ((wtdFullGalCLM hP K r V).2 n).2⟫) = _
    rw [(hU_mode_wtd P₁ n).1, (hU_mode_wtd P₁ n).2, (hU_mode_wtd P₂ n).1, (hU_mode_wtd P₂ n).2,
      (hU_mode_wtd V n).1, (hU_mode_wtd V n).2]
    by_cases hnB : n.1 ∈ B
    · have hVn : V.2 n = ((P₁.2 n).1 - (P₂.2 n).1, (P₁.2 n).2 - (P₂.2 n).2) := by
        dsimp only [V]; unfold fullGalBandRestrict; simp [hnB]; rfl
      rw [ite_eq_left hnB, hVn, map_sub, map_sub,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_left]
      ring
    · have hVn : V.2 n = 0 := by dsimp only [V]; unfold fullGalBandRestrict; simp [hnB]
      rw [ite_eq_right hnB, hVn, Prod.fst_zero, Prod.snd_zero, map_zero,
        inner_zero_right, inner_zero_right, inner_zero_right, inner_zero_right]
      ring
  have hUw_norm_sq : ‖(fullGalWFun_memLp hlo hlt N U_w 0 0 (Nat.zero_le r)).toLp (fullGalWFun N K r U_w 0 0)‖ ^ 2 =
      π * (N : ℝ) * ‖fullGalToModeVec hP K r B hB P₁ - fullGalToModeVec hP K r B hB P₂‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have heq : (∫ q, ⟪((fullGalWFun_memLp hlo hlt N U_w 0 0 (Nat.zero_le r)).toLp (fullGalWFun N K r U_w 0 0) : ℝ × ℝ → ℝ) q,
          ((fullGalWFun_memLp hlo hlt N U_w 0 0 (Nat.zero_le r)).toLp (fullGalWFun N K r U_w 0 0) : ℝ × ℝ → ℝ) q⟫
          ∂(cylMeas (N : ℝ) P.lo P.hi)) =
        ∫ q, fullGalWFun N K r U_w 0 0 q * fullGalWFun N K r U_w 0 0 q ∂(cylMeas (N : ℝ) P.lo P.hi) := by
      refine integral_congr_ae ?_
      filter_upwards [(fullGalWFun_memLp hlo hlt N U_w 0 0 (Nat.zero_le r)).coeFn_toLp] with q hq
      simp only [RCLike.inner_apply, conj_trivial]; rw [hq]
    rw [heq, fullGalWFun_inner_eq hP hN U_w U_w 0 0 (Nat.zero_le r), fullGalDerivToL2CLM_inner_eq,
      fullGalDxPowCLM_zero, hUw0, map_zero, inner_zero_left, mul_zero, ite_self, zero_add]
    refine congrArg (fun z : ℝ => π * (N : ℝ) * z) ?_
    rw [PiLp.norm_sq_eq_of_L2, hsum_B_eq]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [(hU_mode_wtd V n).1, (hU_mode_wtd V n).2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    by_cases hnB : n.1 ∈ B
    · have hVn : V.2 n = ((P₁.2 n).1 - (P₂.2 n).1, (P₁.2 n).2 - (P₂.2 n).2) := by
        dsimp only [V]; unfold fullGalBandRestrict; simp [hnB]; rfl
      rw [ite_eq_left hnB, hVn, map_sub, map_sub]
    · have hVn : V.2 n = 0 := by dsimp only [V]; unfold fullGalBandRestrict; simp [hnB]
      rw [ite_eq_right hnB, hVn, Prod.fst_zero, Prod.snd_zero, map_zero, norm_zero, zero_pow two_ne_zero, add_zero]
  set D : ℝ := √(π * (N : ℝ)) * ‖fullGalToModeVec hP K r B hB P₁ - fullGalToModeVec hP K r B hB P₂‖
  have hD_nn : 0 ≤ D := by positivity
  have hD_sq : D ^ 2 = π * (N : ℝ) * ‖fullGalToModeVec hP K r B hB P₁ - fullGalToModeVec hP K r B hB P₂‖ ^ 2 := by
    dsimp only [D]; rw [mul_pow, Real.sq_sqrt hpiN_pos.le]
  have hUw_norm : ‖(fullGalWFun_memLp hlo hlt N U_w 0 0 (Nat.zero_le r)).toLp (fullGalWFun N K r U_w 0 0)‖ = D := by
    have h1 : ‖(fullGalWFun_memLp hlo hlt N U_w 0 0 (Nat.zero_le r)).toLp (fullGalWFun N K r U_w 0 0)‖ ^ 2 = D ^ 2 := by
      rw [hUw_norm_sq, hD_sq]
    nlinarith only [h1, hD_nn, norm_nonneg ((fullGalWFun_memLp hlo hlt N U_w 0 0 (Nat.zero_le r)).toLp (fullGalWFun N K r U_w 0 0))]
  have hCS : D ^ 2 ≤ ‖W₁ - W₂‖ * D := by
    rw [hD_sq, ← hLHS_eq, hsub_int]
    have hinner : (∫ q, ((W₁ - W₂ : Lp ℝ 2 (cylMeas (N : ℝ) P.lo P.hi)) : ℝ × ℝ → ℝ) q *
          fullGalWFun N K r U_w 0 0 q ∂(cylMeas (N : ℝ) P.lo P.hi)) =
        ⟪W₁ - W₂, (fullGalWFun_memLp hlo hlt N U_w 0 0 (Nat.zero_le r)).toLp (fullGalWFun N K r U_w 0 0)⟫ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(fullGalWFun_memLp hlo hlt N U_w 0 0 (Nat.zero_le r)).coeFn_toLp] with q hq
      simp only [RCLike.inner_apply, conj_trivial]; rw [hq, mul_comm]
    rw [hinner, ← hUw_norm]
    exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  by_cases hD0 : D = 0
  · rw [hD0]; exact norm_nonneg _
  · have hDpos : 0 < D := lt_of_le_of_ne hD_nn (Ne.symm hD0)
    nlinarith only [hCS, hDpos]

/-- From `CmLe P 1 c M`, obtain `cx` continuous on `univ ×ˢ P.E` with `|cx| ≤ M`
and `HasDerivAt (fun t => c (t, y)) (cx (x, y)) x`. -/
lemma hasDerivAt_x_of_cmLe1 {P : Profile} (hP : P.IsStrip) {c : ℝ × ℝ → ℝ} {M : ℝ}
    (hc : CmLe P 1 c M) :
    ∃ cx : ℝ × ℝ → ℝ, ContinuousOn cx (univ ×ˢ P.E) ∧
      (∀ y ∈ P.E, ∀ x : ℝ, HasDerivAt (fun t => c (t, y)) (cx (x, y)) x) ∧
      (∀ q ∈ (univ : Set ℝ) ×ˢ P.E, |cx q| ≤ M) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hu : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
    rw [profile_E_eq_symE P]; exact uniqueDiffOn_univ_prod_symE_rec hlo hlt
  let cx : ℝ × ℝ → ℝ := fun q => fderivWithin ℝ c (univ ×ˢ P.E) q (1, 0)
  have hcd1 : ContDiffOn ℝ (1 : ℕ) c (univ ×ˢ P.E) := hc.1
  have hfd_c : ContinuousOn (fderivWithin ℝ c (univ ×ˢ P.E)) (univ ×ˢ P.E) :=
    hcd1.continuousOn_fderivWithin hu le_rfl
  refine ⟨cx, hfd_c.clm_apply continuousOn_const, fun y hy x => ?_, fun q hq => ?_⟩
  · have hmem : (x, y) ∈ (univ : Set ℝ) ×ˢ P.E := ⟨trivial, hy⟩
    have hf1 : HasFDerivWithinAt c (fderivWithin ℝ c (univ ×ˢ P.E) (x, y)) (univ ×ˢ P.E) (x, y) :=
      (hcd1.differentiableOn (by simp) (x, y) hmem).hasFDerivWithinAt
    have hmap : MapsTo (fun t : ℝ => (t, y)) univ ((univ : Set ℝ) ×ˢ P.E) := fun _ _ => ⟨trivial, hy⟩
    have hg : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    have hcomp := hf1.comp_hasDerivWithinAt x hg.hasDerivWithinAt hmap
    exact hcomp.hasDerivAt Filter.univ_mem
  · have h1 : ‖cx q‖ ≤ ‖fderivWithin ℝ c (univ ×ˢ P.E) q‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
      (fderivWithin ℝ c (univ ×ˢ P.E) q).le_opNorm ((1 : ℝ), (0 : ℝ))
    have hnorm1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    rw [Real.norm_eq_abs, hnorm1, mul_one,
      ← norm_iteratedFDerivWithin_one (f := c) (s := univ ×ˢ P.E) (x := q) (hu q hq)] at h1
    exact h1.trans (hc.2 1 le_rfl q hq)

/-- **Smooth horizontal weighted commutator (`c_sm` in `C^{m+1}`):**
for `a ≤ i ≤ r`, `∃ W` with `HasWeakDxy a 0 (-c_sm * wtdFn (fullGalWFun U 1 0)) W` and
`‖W - toLp (-c_sm * wtdFn (fullGalWFun U (a+1) 0))‖ ≤ 2^i * M * √(fullGalWtdHorizSq i U)`. -/
lemma smooth_comm_wtd_horiz_le {P : Profile} (hP : P.IsStrip) {N K r i : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (_hi : i ≤ r) {c_sm : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hc_per : PerX (N : ℝ) c_sm) (hc_cm : CmLe P i c_sm M)
    (U : FullGalH P.lo P.hi K r) (a : ℕ) (ha : a ≤ i) :
    ∃ (W : Lp ℝ 2 (cylMeas (N : ℝ) P.lo P.hi))
      (htop : MemLp (fun q => -c_sm q * wtdFn P (fullGalWFun N K r U (a + 1) 0) q) 2 (cylMeas (N : ℝ) P.lo P.hi)),
      HasWeakDxy (N : ℝ) P.lo P.hi a 0 (fun q => -c_sm q * wtdFn P (fullGalWFun N K r U 1 0) q) W ∧
      ‖W - htop.toLp (fun q => -c_sm q * wtdFn P (fullGalWFun N K r U (a + 1) 0) q)‖ ≤
        (2 : ℝ) ^ i * M * √(fullGalWtdHorizSq hP N K r i U) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have : IsFiniteMeasure (cylMeas (N : ℝ) P.lo P.hi) := isFiniteMeasure_cylMeas_rec hN hlo
  have hcm_neg : CmLe P i (fun q => -c_sm q) M := by
    have h1 := cmLe_const_mul hP (-1 : ℝ) hc_cm
    refine cmLe_mono (cmLe_congr (fun p _ => by simp) h1) (by rw [abs_neg, abs_one, one_mul])
  have hper_neg : PerXRaw (N : ℝ) (fun q => -c_sm q) := fun p => by dsimp only; rw [hc_per p]
  have hwg_ex : ∀ c d : ℕ, ∃ w : Lp ℝ 2 (cylMeas (N : ℝ) P.lo P.hi),
      (c + d ≤ i → HasWeakDxy (N : ℝ) P.lo P.hi c d (fun q => -c_sm q) w ∧
        ∀ᵐ q ∂(cylMeas (N : ℝ) P.lo P.hi), (w : ℝ × ℝ → ℝ) q = dxyWithinRaw P.lo P.hi c d (fun q => -c_sm q) q) :=
    fun c d => by
      by_cases h : c + d ≤ i
      · have hcd : ContDiffOn ℝ (c + d : ℕ) (fun q => -c_sm q) (univ ×ˢ symE P.lo P.hi) := by
          rw [← profile_E_eq_symE P]; exact hcm_neg.1.of_le (by exact_mod_cast h)
        obtain ⟨hmem, hw⟩ := hasWeakDxy_of_contDiffOn hNpos hlo hlt hper_neg c d hcd
        exact ⟨hmem.toLp _, fun _ => ⟨hw, hmem.coeFn_toLp⟩⟩
      · exact ⟨0, fun h' => (h h').elim⟩
  choose wg hwg_spec using hwg_ex
  let U1 := fullGalDxCLM N K r U
  have hU1_pow : ∀ k : ℕ, fullGalDxPowCLM N K r k U1 = fullGalDxPowCLM N K r (k + 1) U := fun k => by
    dsimp only [U1]
    induction k with
    | zero => rfl
    | succ k ihk => rw [fullGalDxPowCLM_succ, fullGalDxPowCLM_succ, ihk]
  let wf : ℕ → ℕ → Lp ℝ 2 (cylMeas (N : ℝ) P.lo P.hi) := fun c _ =>
    (wtdFn_fullGalWFun_memLp_and_norm_sq hP hN hr U1 c).1.toLp (fun q => wtdFn P (fullGalWFun N K r U1 c 0) q)
  have hf_int : IntegrableOn (wtdFn P (fullGalSynth N K r U1)) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) volume := by
    have hcyl : cylMeas (N : ℝ) P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
      rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
    have h1 := (wtdFn_fullGalWFun_memLp_and_norm_sq hP hN hr U1 0).1.integrable one_le_two
    rw [hcyl] at h1
    exact h1
  have hwf_ok : ∀ c ≤ a, ∀ d ≤ 0, HasWeakDxy (N : ℝ) P.lo P.hi c d (wtdFn P (fullGalSynth N K r U1)) (wf c d) := by
    intro c _ d hd
    have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd; subst hd0
    exact wtdFn_fullGalSynth_hasWeakDx hP hN hr U1 c
  have hwf_norm : ∀ c : ℕ, 1 ≤ c → c ≤ a → ‖wf (a - c) 0‖ ≤ √(fullGalWtdHorizSq hP N K r i U) := fun c hc1 hca => by
    have hsq : ‖wf (a - c) 0‖ ^ 2 = fullGalWtdDxSq hP N K r (a - c + 1) U := by
      have h1 := (wtdFn_fullGalWFun_memLp_and_norm_sq hP hN hr U1 (a - c)).2
      have h2 : fullGalWtdDxSq hP N K r (a - c) U1 = fullGalWtdDxSq hP N K r (a - c + 1) U := by
        rw [fullGalWtdDxSq_eq_L2_sq hP hN hr (a - c) U1, fullGalWtdDxSq_eq_L2_sq hP hN hr (a - c + 1) U, hU1_pow]
      rw [h1, h2]
    have hmem : a - c + 1 ∈ Finset.range (i + 1) := Finset.mem_range.2 (by omega)
    have hle : fullGalWtdDxSq hP N K r (a - c + 1) U ≤ fullGalWtdHorizSq hP N K r i U :=
      Finset.single_le_sum (fun k _ => fullGalWtdDxSq_nonneg hP N K r k U) hmem
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    exact Real.sqrt_le_sqrt hle
  have hg0_ae : ∀ᵐ q ∂(cylMeas (N : ℝ) P.lo P.hi), (wg 0 0 : ℝ × ℝ → ℝ) q = -c_sm q := by
    filter_upwards [(hwg_spec 0 0 (by omega)).2] with q hq
    rw [hq]; simp [dxyWithinRaw]
  have hMg0 : ∀ q ∈ (univ : Set ℝ) ×ˢ symE P.lo P.hi, |-c_sm q| ≤ M := fun q hq => by
    have h1 := hcm_neg.2 0 (Nat.zero_le i) q hq
    rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1
  have hres := exists_hasWeakDxy_mul_leibniz_comm hN1 hlo hlt (i := a) (j := 0)
    (f := wtdFn P (fullGalSynth N K r U1)) (g := fun q => -c_sm q) (wf := wf) (wg := wg)
    hf_int hper_neg hcm_neg.1.continuousOn hg0_ae hM hMg0 hwf_ok
    (fun c hc d hd => (hwg_spec c d (by omega)).1)
    (fun _ _ => M * √(fullGalWtdHorizSq hP N K r i U))
    (fun _ _ => by positivity)
    (fun c hc d hd hne => by
      have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd; subst hd0
      have hc1 : 1 ≤ c := by omega
      left
      refine ⟨dxyWithinRaw P.lo P.hi c 0 (fun q => -c_sm q), dxyWithinRaw_perX hper_neg,
        continuousOn_dxyWithinRaw hlo hlt (by rw [← profile_E_eq_symE P]; exact hcm_neg.1.of_le (by exact_mod_cast (by omega : c + 0 ≤ i))),
        (hwg_spec c 0 (by omega)).2, M, hM,
        fun q hq => (abs_dxyWithinRaw_le_norm_iteratedFDerivWithin P.lo P.hi c 0 (fun q => -c_sm q) q).trans
          (hcm_neg.2 (c + 0) (by omega) q hq),
        mul_le_mul_of_nonneg_left (hwf_norm c hc1 hc) hM⟩)
  obtain ⟨W, htop0, hW_weak, hW_bd⟩ := hres
  have hU1_eq : fullGalWFun N K r U1 a 0 = fullGalWFun N K r U (a + 1) 0 := by
    unfold fullGalWFun; rw [hU1_pow]
  have hU1_0 : fullGalSynth N K r U1 = fullGalWFun N K r U 1 0 := by
    funext q; unfold fullGalWFun; rw [fullGalDxPowCLM_succ, fullGalDxPowCLM_zero]; rfl
  have htop_ae : (fun q => -c_sm q * (wf a 0 : ℝ × ℝ → ℝ) q) =ᵐ[cylMeas (N : ℝ) P.lo P.hi]
      fun q => -c_sm q * wtdFn P (fullGalWFun N K r U (a + 1) 0) q := by
    filter_upwards [(wtdFn_fullGalWFun_memLp_and_norm_sq hP hN hr U1 a).1.coeFn_toLp] with q hq
    rw [hq, hU1_eq]
  have htop : MemLp (fun q => -c_sm q * wtdFn P (fullGalWFun N K r U (a + 1) 0) q) 2 (cylMeas (N : ℝ) P.lo P.hi) :=
    htop0.ae_eq htop_ae
  have htoLp_eq : htop0.toLp (fun q => -c_sm q * (wf a 0 : ℝ × ℝ → ℝ) q) =
      htop.toLp (fun q => -c_sm q * wtdFn P (fullGalWFun N K r U (a + 1) 0) q) := by
    apply Lp.ext
    filter_upwards [htop0.coeFn_toLp, htop.coeFn_toLp, htop_ae] with q h1 h2 h3
    rw [h1, h2, h3]
  refine ⟨W, htop, ?_, ?_⟩
  · rw [← hU1_0]; exact hW_weak
  · rw [← htoLp_eq]
    refine hW_bd.trans ?_
    calc (∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (0 + 1),
            if c = 0 ∧ d = 0 then (0 : ℝ) else (a.choose c * (0 : ℕ).choose d : ℝ) * (M * √(fullGalWtdHorizSq hP N K r i U)))
        ≤ ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (0 + 1),
            (a.choose c * (0 : ℕ).choose d : ℝ) * (M * √(fullGalWtdHorizSq hP N K r i U)) :=
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => by split_ifs <;> [positivity; exact le_rfl]
      _ = (∑ c ∈ Finset.range (a + 1), (a.choose c : ℝ)) * (M * √(fullGalWtdHorizSq hP N K r i U)) := by
          simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, mul_one, Finset.sum_mul]
      _ = (2 : ℝ) ^ a * (M * √(fullGalWtdHorizSq hP N K r i U)) := by
          rw [show (∑ c ∈ Finset.range (a + 1), (a.choose c : ℝ)) = (2 : ℝ) ^ a by exact_mod_cast Nat.sum_range_choose a]
      _ ≤ (2 : ℝ) ^ i * M * √(fullGalWtdHorizSq hP N K r i U) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ha) (by positivity)

/-- **Smooth mixed commutator (`c_sm` in `C^{m+1}`):**
for `a + b ≤ i`, `b ≤ j`, `∃ W` with `HasWeakDxy a b (-c_sm * fullGalWFun U 1 0) W` and
`‖W - toLp (-c_sm * fullGalWFun U (a+1) b)‖ ≤ 2^i * M * √(fullGalHmJSq i j U)`. -/
lemma smooth_comm_mixed_le {P : Profile} (hP : P.IsStrip) {N K r i j : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (hi : i ≤ r) {c_sm : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hc_per : PerX (N : ℝ) c_sm) (hc_cm : CmLe P i c_sm M)
    (U : FullGalH P.lo P.hi K r) (a b : ℕ) (hab : a + b ≤ i) (hbj : b ≤ j) :
    ∃ (W : Lp ℝ 2 (cylMeas (N : ℝ) P.lo P.hi))
      (htop : MemLp (fun q => -c_sm q * fullGalWFun N K r U (a + 1) b q) 2 (cylMeas (N : ℝ) P.lo P.hi)),
      HasWeakDxy (N : ℝ) P.lo P.hi a b (fun q => -c_sm q * fullGalWFun N K r U 1 0 q) W ∧
      ‖W - htop.toLp (fun q => -c_sm q * fullGalWFun N K r U (a + 1) b q)‖ ≤
        (2 : ℝ) ^ i * M * √(fullGalHmJSq hP.lo_pos hP.lo_lt_hi N K r i j U) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have : IsFiniteMeasure (cylMeas (N : ℝ) P.lo P.hi) := isFiniteMeasure_cylMeas_rec hN hlo
  have hcm_neg : CmLe P i (fun q => -c_sm q) M := by
    have h1 := cmLe_const_mul hP (-1 : ℝ) hc_cm
    refine cmLe_mono (cmLe_congr (fun p _ => by simp) h1) (by rw [abs_neg, abs_one, one_mul])
  have hper_neg : PerXRaw (N : ℝ) (fun q => -c_sm q) := fun p => by dsimp only; rw [hc_per p]
  have hwg_ex : ∀ c d : ℕ, ∃ w : Lp ℝ 2 (cylMeas (N : ℝ) P.lo P.hi),
      (c + d ≤ i → HasWeakDxy (N : ℝ) P.lo P.hi c d (fun q => -c_sm q) w ∧
        ∀ᵐ q ∂(cylMeas (N : ℝ) P.lo P.hi), (w : ℝ × ℝ → ℝ) q = dxyWithinRaw P.lo P.hi c d (fun q => -c_sm q) q) :=
    fun c d => by
      by_cases h : c + d ≤ i
      · have hcd : ContDiffOn ℝ (c + d : ℕ) (fun q => -c_sm q) (univ ×ˢ symE P.lo P.hi) := by
          rw [← profile_E_eq_symE P]; exact hcm_neg.1.of_le (by exact_mod_cast h)
        obtain ⟨hmem, hw⟩ := hasWeakDxy_of_contDiffOn hNpos hlo hlt hper_neg c d hcd
        exact ⟨hmem.toLp _, fun _ => ⟨hw, hmem.coeFn_toLp⟩⟩
      · exact ⟨0, fun h' => (h h').elim⟩
  choose wg hwg_spec using hwg_ex
  let U1 := fullGalDxCLM N K r U
  have hU1_pow : ∀ k : ℕ, fullGalDxPowCLM N K r k U1 = fullGalDxPowCLM N K r (k + 1) U := fun k => by
    dsimp only [U1]
    induction k with
    | zero => rfl
    | succ k ihk => rw [fullGalDxPowCLM_succ, fullGalDxPowCLM_succ, ihk]
  let wf : ℕ → ℕ → Lp ℝ 2 (cylMeas (N : ℝ) P.lo P.hi) := fun c d =>
    if hd : d ≤ r then (fullGalWFun_memLp hlo hlt N U1 c d hd).toLp (fullGalWFun N K r U1 c d) else 0
  have hf_int : IntegrableOn (fullGalSynth N K r U1) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) volume := by
    have hcyl : cylMeas (N : ℝ) P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
      rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
    have h1 := (fullGalWFun_memLp hlo hlt N U1 0 0 (Nat.zero_le r)).integrable one_le_two
    rw [hcyl] at h1
    exact h1
  have hwf_ok : ∀ c ≤ a, ∀ d ≤ b, HasWeakDxy (N : ℝ) P.lo P.hi c d (fullGalSynth N K r U1) (wf c d) := fun c _ d hd => by
    have hdr : d ≤ r := by omega
    dsimp only [wf]; rw [dite_eq_left hdr]
    exact (fullGalSynth_hasWeakDxy_parseval hP hN hr U1 c d hdr).1
  have hwf_norm : ∀ c ≤ a, ∀ d ≤ b, ¬ (c = 0 ∧ d = 0) →
      ‖wf (a - c) (b - d)‖ ≤ √(fullGalHmJSq hlo hlt N K r i j U) := fun c hc d hd hne => by
    have hbr : b - d ≤ r := by omega
    dsimp only [wf]; rw [dite_eq_left hbr]
    have hsq := (fullGalSynth_hasWeakDxy_parseval hP hN hr U1 (a - c) (b - d) hbr).2
    have hEq : fullGalDxySq hlo hlt N K r (a - c) (b - d) U1 =
        fullGalDxySq hlo hlt N K r (a - c + 1) (b - d) U := by
      have h1 := fullGalWFun_inner_eq hP hN U1 U1 (a - c) (b - d) hbr
      have h2 := fullGalWFun_inner_eq hP hN U U (a - c + 1) (b - d) hbr
      rw [fullGalDerivToL2CLM_inner_self] at h1 h2
      have hwf_eq : fullGalWFun N K r U1 (a - c) (b - d) = fullGalWFun N K r U (a - c + 1) (b - d) := by
        unfold fullGalWFun; rw [hU1_pow]
      rw [← h1, hwf_eq, h2]
    rw [hEq] at hsq
    have hle := fullGalDxySq_le_hmJSq hlo hlt (N := N) (K := K) (r := r) (i := i) (j := j)
      (a := a - c + 1) (b := b - d) (by omega) (by omega) U
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    exact Real.sqrt_le_sqrt hle
  have hg0_ae : ∀ᵐ q ∂(cylMeas (N : ℝ) P.lo P.hi), (wg 0 0 : ℝ × ℝ → ℝ) q = -c_sm q := by
    filter_upwards [(hwg_spec 0 0 (by omega)).2] with q hq
    rw [hq]; simp [dxyWithinRaw]
  have hMg0 : ∀ q ∈ (univ : Set ℝ) ×ˢ symE P.lo P.hi, |-c_sm q| ≤ M := fun q hq => by
    have h1 := hcm_neg.2 0 (Nat.zero_le i) q hq
    rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1
  have hres := exists_hasWeakDxy_mul_leibniz_comm hN1 hlo hlt (i := a) (j := b)
    (f := fullGalSynth N K r U1) (g := fun q => -c_sm q) (wf := wf) (wg := wg)
    hf_int hper_neg hcm_neg.1.continuousOn hg0_ae hM hMg0 hwf_ok
    (fun c hc d hd => (hwg_spec c d (by omega)).1)
    (fun _ _ => M * √(fullGalHmJSq hlo hlt N K r i j U))
    (fun _ _ => by positivity)
    (fun c hc d hd hne => by
      left
      refine ⟨dxyWithinRaw P.lo P.hi c d (fun q => -c_sm q), dxyWithinRaw_perX hper_neg,
        continuousOn_dxyWithinRaw hlo hlt (by rw [← profile_E_eq_symE P]; exact hcm_neg.1.of_le (by exact_mod_cast (by omega : c + d ≤ i))),
        (hwg_spec c d (by omega)).2, M, hM,
        fun q hq => (abs_dxyWithinRaw_le_norm_iteratedFDerivWithin P.lo P.hi c d (fun q => -c_sm q) q).trans
          (hcm_neg.2 (c + d) (by omega) q hq),
        mul_le_mul_of_nonneg_left (hwf_norm c hc d hd hne) hM⟩)
  obtain ⟨W, htop0, hW_weak, hW_bd⟩ := hres
  have hbr : b ≤ r := by omega
  have hU1_ab : fullGalWFun N K r U1 a b = fullGalWFun N K r U (a + 1) b := by
    unfold fullGalWFun; rw [hU1_pow]
  have hU1_0 : fullGalSynth N K r U1 = fullGalWFun N K r U 1 0 := by
    funext q; unfold fullGalWFun; rw [fullGalDxPowCLM_succ, fullGalDxPowCLM_zero]; rfl
  have htop_ae : (fun q => -c_sm q * (wf a b : ℝ × ℝ → ℝ) q) =ᵐ[cylMeas (N : ℝ) P.lo P.hi]
      fun q => -c_sm q * fullGalWFun N K r U (a + 1) b q := by
    dsimp only [wf]; rw [dite_eq_left hbr]
    filter_upwards [(fullGalWFun_memLp hlo hlt N U1 a b hbr).coeFn_toLp] with q hq
    rw [hq, hU1_ab]
  have htop : MemLp (fun q => -c_sm q * fullGalWFun N K r U (a + 1) b q) 2 (cylMeas (N : ℝ) P.lo P.hi) :=
    htop0.ae_eq htop_ae
  have htoLp_eq : htop0.toLp (fun q => -c_sm q * (wf a b : ℝ × ℝ → ℝ) q) =
      htop.toLp (fun q => -c_sm q * fullGalWFun N K r U (a + 1) b q) := by
    apply Lp.ext
    filter_upwards [htop0.coeFn_toLp, htop.coeFn_toLp, htop_ae] with q h1 h2 h3
    rw [h1, h2, h3]
  refine ⟨W, htop, by rw [← hU1_0]; exact hW_weak, ?_⟩
  rw [← htoLp_eq]
  refine hW_bd.trans ?_
  calc (∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
          if c = 0 ∧ d = 0 then (0 : ℝ) else (a.choose c * b.choose d : ℝ) * (M * √(fullGalHmJSq hlo hlt N K r i j U)))
      ≤ ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
          (a.choose c * b.choose d : ℝ) * (M * √(fullGalHmJSq hlo hlt N K r i j U)) :=
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => by split_ifs <;> [positivity; exact le_rfl]
    _ = (∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1), (a.choose c * b.choose d : ℝ)) *
          (M * √(fullGalHmJSq hlo hlt N K r i j U)) := by
        have h1 : ∀ c, (∑ d ∈ Finset.range (b + 1), (a.choose c * b.choose d : ℝ) *
              (M * √(fullGalHmJSq hlo hlt N K r i j U))) =
            (∑ d ∈ Finset.range (b + 1), (a.choose c * b.choose d : ℝ)) *
              (M * √(fullGalHmJSq hlo hlt N K r i j U)) := fun c => (Finset.sum_mul _ _ _).symm
        simp_rw [h1, ← Finset.sum_mul]
    _ = (2 : ℝ) ^ (a + b) * (M * √(fullGalHmJSq hlo hlt N K r i j U)) := by rw [sum_choose_prod_rec]
    _ ≤ (2 : ℝ) ^ i * M * √(fullGalHmJSq hlo hlt N K r i j U) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hab) (by positivity)

/-- **Rough commutator (`c_r` in `H^m`, `8 ≤ m`, `i ∈ {m - 1, m}`)** for BOTH unweighted `(a, b)`
and weighted horizontal `(a, 0)`! -/
lemma rough_comm_mixed_and_wtd_le {P : Profile} (hP : P.IsStrip) (m : ℕ) (hm : 8 ≤ m) :
    ∃ C_cr : ℝ, 0 < C_cr ∧
      ∀ {N K i : ℕ}, 1 ≤ N → (i = m - 1 ∨ i = m) →
        ∀ {c_r : ℝ × ℝ → ℝ} {ε : ℝ}, 0 ≤ ε → HmGraph N P m c_r ε →
          ∀ (U : FullGalH P.lo P.hi K i),
            (∀ a b : ℕ, a + b ≤ i →
              ∃ (W : Lp ℝ 2 (cylMeas (N : ℝ) P.lo P.hi))
                (htop : MemLp (fun q => -c_r q * fullGalWFun N K i U (a + 1) b q) 2 (cylMeas (N : ℝ) P.lo P.hi)),
                HasWeakDxy (N : ℝ) P.lo P.hi a b (fun q => -c_r q * fullGalWFun N K i U 1 0 q) W ∧
                ‖W - htop.toLp (fun q => -c_r q * fullGalWFun N K i U (a + 1) b q)‖ ≤
                  C_cr * ε * √(fullGalHmJSq hP.lo_pos hP.lo_lt_hi N K i i i U)) ∧
            (∀ a : ℕ, a ≤ i →
              ∃ (W : Lp ℝ 2 (cylMeas (N : ℝ) P.lo P.hi))
                (htop : MemLp (fun q => -c_r q * wtdFn P (fullGalWFun N K i U (a + 1) 0) q) 2 (cylMeas (N : ℝ) P.lo P.hi)),
                HasWeakDxy (N : ℝ) P.lo P.hi a 0 (fun q => -c_r q * wtdFn P (fullGalWFun N K i U 1 0) q) W ∧
                ‖W - htop.toLp (fun q => -c_r q * wtdFn P (fullGalWFun N K i U (a + 1) 0) q)‖ ≤
                  C_cr * ε * √(fullGalHmJSq hP.lo_pos hP.lo_lt_hi N K i i i U)) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  obtain ⟨C_sm2, hCsm2_pos, hSob_m2⟩ := cyl_sobolev_Ck_embedding hlo hlt (m - 2)
  obtain ⟨C_s2, hCs2_pos, hSob_2⟩ := cyl_sobolev_Ck_embedding hlo hlt 2
  obtain ⟨C_wtd1, hCwtd1_pos, hWtd1⟩ := exists_wtdFn_hmLe_const hP (m - 1)
  obtain ⟨C_wtd2, hCwtd2_pos, hWtd2⟩ := exists_wtdFn_hmLe_const hP m
  obtain ⟨C_wtd4, hCwtd4_pos, hWtd4⟩ := exists_wtdFn_hmLe_const hP 4
  obtain ⟨C_cr, hCcr_eq⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ m * (max C_sm2 (C_s2 * max 1 C_wtd4)) * max 1 (max C_wtd1 C_wtd2) + 1 := ⟨_, rfl⟩
  have hCcr_pos : 0 < C_cr := by rw [hCcr_eq]; positivity
  refine ⟨C_cr, hCcr_pos, fun {N K i} hN hi {c_r ε} hε hcr U => ?_⟩
  have hi1 : 1 ≤ i := by omega
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have : IsFiniteMeasure (cylMeas (N : ℝ) P.lo P.hi) := isFiniteMeasure_cylMeas_rec hN hlo
  let g : ℝ × ℝ → ℝ := fun q => -c_r q
  have hg_per : PerXRaw (N : ℝ) g := fun p => by dsimp only [g]; rw [hcr.per p]
  have hg_c : ContinuousOn g (univ ×ˢ symE P.lo P.hi) := hcr.c1.continuousOn.neg
  have hg_hm : HmLe (N : ℝ) P m g ε := by
    have h := hmLeRaw_smul (-1 : ℝ) hε hcr.bound
    have h' : HmLeRaw (N : ℝ) P.lo P.hi m g ε := by simpa only [g, abs_neg, abs_one, one_mul, neg_one_mul] using h
    exact h'
  have hg_int : IntegrableOn g (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) volume :=
    ((hg_c.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE (hi := P.hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  obtain ⟨hg_cd, hg_sob_bd⟩ := hSob_m2 N g ε hN hε hg_per hg_c (by
    have hmeq : m - 2 + 2 = m := by omega
    rwa [hmeq])
  have hMg0 : ∀ q ∈ (univ : Set ℝ) ×ˢ symE P.lo P.hi, |g q| ≤ C_sm2 * ε := fun q hq => by
    have h1 := hg_sob_bd 0 (Nat.zero_le _) q hq
    rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1
  have hwg_ex : ∀ c d : ℕ, ∃ w : Lp ℝ 2 (cylMeas (N : ℝ) P.lo P.hi),
      (c + d ≤ m → ‖w‖ ≤ ε ∧ HasWeakDxy (N : ℝ) P.lo P.hi c d g w) ∧
      (c + d ≤ m - 2 → ∀ᵐ q ∂(cylMeas (N : ℝ) P.lo P.hi), (w : ℝ × ℝ → ℝ) q = dxyWithinRaw P.lo P.hi c d g q) := fun c d => by
    by_cases hlow : c + d ≤ m - 2
    · have hcd : ContDiffOn ℝ (c + d : ℕ) g (univ ×ˢ symE P.lo P.hi) := hg_cd.of_le (by exact_mod_cast hlow)
      obtain ⟨hmem, hw⟩ := hasWeakDxy_of_contDiffOn hNpos hlo hlt hg_per c d hcd
      have hwn := norm_toLp_le_of_hasWeakDxy_continuousOn hNpos hlo hlt hε
        (dxyWithinRaw_perX hg_per) (continuousOn_dxyWithinRaw hlo hlt hcd) hmem hw
        (weakL2Raw_le_of_hmLeRaw hε (by omega) hg_hm)
      exact ⟨hmem.toLp _, fun _ => ⟨hwn, hw⟩, fun _ => hmem.coeFn_toLp⟩
    · by_cases hhi : c + d ≤ m
      · obtain ⟨w, hwn, hw⟩ := exists_hasWeakDxy_of_weakL2Raw hlo hε hg_int (weakL2Raw_le_of_hmLeRaw hε hhi hg_hm)
        exact ⟨w, fun _ => ⟨hwn, hw⟩, fun h => (hlow h).elim⟩
      · exact ⟨0, fun h => (hhi h).elim, fun h => (hlow h).elim⟩
  choose wg hwg_hm hwg_ae using hwg_ex
  have hg0_ae : ∀ᵐ q ∂(cylMeas (N : ℝ) P.lo P.hi), (wg 0 0 : ℝ × ℝ → ℝ) q = g q := by
    filter_upwards [hwg_ae 0 0 (by omega)] with q hq
    rw [hq]; simp [dxyWithinRaw]
  set A_U : ℝ := √(fullGalHmJSq hlo hlt N K i i i U)
  have hAU_nn : 0 ≤ A_U := Real.sqrt_nonneg _
  have hU_hm : HmLe (N : ℝ) P i (fullGalSynth N K i U) A_U :=
    (fullGalHmJSq_iff_hmLeJ hP hN hi1 le_rfl U hAU_nn).2 (by rw [Real.sq_sqrt (fullGalHmJSq_nonneg hlo hlt N K i i i U)])
  let U1 := fullGalDxCLM N K i U
  have hU1_pow : ∀ k : ℕ, fullGalDxPowCLM N K i k U1 = fullGalDxPowCLM N K i (k + 1) U := fun k => by
    dsimp only [U1]
    induction k with
    | zero => rfl
    | succ k ihk => rw [fullGalDxPowCLM_succ, fullGalDxPowCLM_succ, ihk]
  have hU1_hm4 : HmLe (N : ℝ) P 4 (fullGalSynth N K i U1) A_U := by
    have h4 : 4 ≤ i := by omega
    change HmLeJ (N : ℝ) P 4 4 (fullGalSynth N K i U1) A_U
    rw [fullGalHmJSq_iff_hmLeJ hP hN hi1 h4 U1 hAU_nn, Real.sq_sqrt (fullGalHmJSq_nonneg hlo hlt N K i i i U)]
    unfold fullGalHmJSq
    have hstep : ∀ a' ∈ Finset.range (4 + 1),
        (∑ b' ∈ Finset.range (min 4 (4 - a') + 1), fullGalDxySq hlo hlt N K i a' b' U1) ≤
          ∑ b' ∈ Finset.range (min i (i - (a' + 1)) + 1), fullGalDxySq hlo hlt N K i (a' + 1) b' U := by
      intro a' ha'
      have ha'_lt : a' < 5 := Finset.mem_range.1 ha'
      have hsub : Finset.range (min 4 (4 - a') + 1) ⊆ Finset.range (min i (i - (a' + 1)) + 1) :=
        Finset.range_mono (by omega)
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => fullGalDxySq_nonneg hlo hlt N K i _ _ U)).trans' ?_
      refine Finset.sum_le_sum fun b' hb' => le_of_eq ?_
      have hbr : b' ≤ i := by rw [Finset.mem_range] at hb'; omega
      have h1 := fullGalWFun_inner_eq hP hN U1 U1 a' b' hbr
      have h2 := fullGalWFun_inner_eq hP hN U U (a' + 1) b' hbr
      rw [fullGalDerivToL2CLM_inner_self] at h1 h2
      have heq : fullGalWFun N K i U1 a' b' = fullGalWFun N K i U (a' + 1) b' := by unfold fullGalWFun; rw [hU1_pow]
      rw [← h1, heq, h2]
    refine (Finset.sum_le_sum hstep).trans ?_
    have himg : (Finset.range (4 + 1)).image (· + 1) ⊆ Finset.range (i + 1) := by
      intro x hx; rw [Finset.mem_image] at hx; rcases hx with ⟨a', ha', rfl⟩
      rw [Finset.mem_range] at ha' ⊢; omega
    rw [← Finset.sum_image (f := fun a' => ∑ b' ∈ Finset.range (min i (i - a') + 1), fullGalDxySq hlo hlt N K i a' b' U)
      (fun _ _ _ _ h => Nat.succ.inj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => Finset.sum_nonneg fun _ _ => fullGalDxySq_nonneg hlo hlt N K i _ _ U)
  obtain ⟨hU1_cd2, hU1_sob2⟩ := hSob_2 N (fullGalSynth N K i U1) A_U hN hAU_nn
    (fullGalSynth_perX hN U1) (fullGalSynth_continuousOn hP hi1 U1) hU1_hm4
  have hU1_wtd4 := hWtd4 hN hAU_nn (fullGalSynth_continuousOn hP hi1 U1) hU1_hm4
  obtain ⟨hU1w_cd2, hU1w_sob2⟩ := hSob_2 N (wtdFn P (fullGalSynth N K i U1)) (C_wtd4 * A_U) hN (by positivity)
    (fun p => by dsimp only [wtdFn]; rw [fullGalSynth_perX hN U1 p]) hU1_wtd4.1 hU1_wtd4.2
  have hU1_0 : fullGalSynth N K i U1 = fullGalWFun N K i U 1 0 := by
    funext q; unfold fullGalWFun; rw [fullGalDxPowCLM_succ, fullGalDxPowCLM_zero]; rfl
  constructor
  · intro a b hab
    let wf : ℕ → ℕ → Lp ℝ 2 (cylMeas (N : ℝ) P.lo P.hi) := fun c d =>
      if hd : d ≤ i then (fullGalWFun_memLp hlo hlt N U1 c d hd).toLp (fullGalWFun N K i U1 c d) else 0
    have hf_int : IntegrableOn (fullGalSynth N K i U1) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) volume := by
      have hcyl : cylMeas (N : ℝ) P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
        rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
      have h1 := (fullGalWFun_memLp hlo hlt N U1 0 0 (Nat.zero_le i)).integrable one_le_two
      rwa [hcyl] at h1
    have hwf_ok : ∀ c ≤ a, ∀ d ≤ b, HasWeakDxy (N : ℝ) P.lo P.hi c d (fullGalSynth N K i U1) (wf c d) := fun c _ d hd => by
      have hdi : d ≤ i := by omega
      dsimp only [wf]; rw [dite_eq_left hdi]
      exact (fullGalSynth_hasWeakDxy_parseval hP hN hi1 U1 c d hdi).1
    have hres := exists_hasWeakDxy_mul_leibniz_comm hN1 hlo hlt (i := a) (j := b)
      (f := fullGalSynth N K i U1) (g := g) (wf := wf) (wg := wg)
      hf_int hg_per hg_c hg0_ae (by positivity) hMg0 hwf_ok
      (fun c hc d hd => (hwg_hm c d (by omega)).2)
      (fun _ _ => max C_sm2 (C_s2 * max 1 C_wtd4) * ε * A_U)
      (fun _ _ => by positivity)
      (fun c hc d hd hne => by
        by_cases hlow : c + d ≤ m - 2
        · left
          have hdi : b - d ≤ i := by omega
          have hwf_bd : ‖wf (a - c) (b - d)‖ ≤ A_U := by
            dsimp only [wf]; rw [dite_eq_left hdi]
            have hsq := (fullGalSynth_hasWeakDxy_parseval hP hN hi1 U1 (a - c) (b - d) hdi).2
            have hEq : fullGalDxySq hlo hlt N K i (a - c) (b - d) U1 =
                fullGalDxySq hlo hlt N K i (a - c + 1) (b - d) U := by
              have h1 := fullGalWFun_inner_eq hP hN U1 U1 (a - c) (b - d) hdi
              have h2 := fullGalWFun_inner_eq hP hN U U (a - c + 1) (b - d) hdi
              rw [fullGalDerivToL2CLM_inner_self] at h1 h2
              have heq : fullGalWFun N K i U1 (a - c) (b - d) = fullGalWFun N K i U (a - c + 1) (b - d) := by
                unfold fullGalWFun; rw [hU1_pow]
              rw [← h1, heq, h2]
            rw [hEq] at hsq
            rw [← Real.sqrt_sq (norm_nonneg _), hsq]
            exact Real.sqrt_le_sqrt (fullGalDxySq_le_hmJSq hlo hlt (by omega) (by omega) U)
          refine ⟨dxyWithinRaw P.lo P.hi c d g, dxyWithinRaw_perX hg_per,
            continuousOn_dxyWithinRaw hlo hlt (hg_cd.of_le (by exact_mod_cast hlow)),
            hwg_ae c d hlow, C_sm2 * ε, by positivity,
            fun q hq => (abs_dxyWithinRaw_le_norm_iteratedFDerivWithin P.lo P.hi c d g q).trans (hg_sob_bd (c + d) hlow q hq),
            ?_⟩
          calc C_sm2 * ε * ‖wf (a - c) (b - d)‖ ≤ C_sm2 * ε * A_U := mul_le_mul_of_nonneg_left hwf_bd (by positivity)
            _ ≤ max C_sm2 (C_s2 * max 1 C_wtd4) * ε * A_U :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hε) hAU_nn
        · right
          have hrem2 : (a - c) + (b - d) ≤ 2 := by omega
          have hcd_f : ContDiffOn ℝ ((a - c) + (b - d) : ℕ) (fullGalSynth N K i U1) (univ ×ˢ symE P.lo P.hi) :=
            hU1_cd2.of_le (by exact_mod_cast hrem2)
          obtain ⟨hmem_f, hw_f⟩ := hasWeakDxy_of_contDiffOn hNpos hlo hlt (fullGalSynth_perX hN U1) (a - c) (b - d) hcd_f
          have hae_f : ∀ᵐ q ∂(cylMeas (N : ℝ) P.lo P.hi),
              (wf (a - c) (b - d) : ℝ × ℝ → ℝ) q = dxyWithinRaw P.lo P.hi (a - c) (b - d) (fullGalSynth N K i U1) q := by
            have heq_lp : wf (a - c) (b - d) = hmem_f.toLp (dxyWithinRaw P.lo P.hi (a - c) (b - d) (fullGalSynth N K i U1)) :=
              hasWeakDxy_unique hNpos hlo hlt (hwf_ok (a - c) (Nat.sub_le a c) (b - d) (Nat.sub_le b d)) hw_f
            rw [heq_lp]; exact hmem_f.coeFn_toLp
          refine ⟨dxyWithinRaw P.lo P.hi (a - c) (b - d) (fullGalSynth N K i U1),
            dxyWithinRaw_perX (fullGalSynth_perX hN U1),
            continuousOn_dxyWithinRaw hlo hlt hcd_f, hae_f, C_s2 * A_U, by positivity,
            fun q hq => (abs_dxyWithinRaw_le_norm_iteratedFDerivWithin P.lo P.hi (a - c) (b - d) (fullGalSynth N K i U1) q).trans
              (hU1_sob2 ((a - c) + (b - d)) hrem2 q hq), ?_⟩
          have hwg_n := (hwg_hm c d (by omega)).1
          calc ‖wg c d‖ * (C_s2 * A_U) ≤ ε * (C_s2 * A_U) := mul_le_mul_of_nonneg_right hwg_n (by positivity)
            _ = (C_s2 * 1) * ε * A_U := by ring
            _ ≤ (C_s2 * max 1 C_wtd4) * ε * A_U :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (le_max_left _ _) hCs2_pos.le) hε) hAU_nn
            _ ≤ max C_sm2 (C_s2 * max 1 C_wtd4) * ε * A_U :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hε) hAU_nn)
    obtain ⟨W, htop0, hW_weak, hW_bd⟩ := hres
    have hbi : b ≤ i := by omega
    have hU1_ab : fullGalWFun N K i U1 a b = fullGalWFun N K i U (a + 1) b := by unfold fullGalWFun; rw [hU1_pow]
    have htop_ae : (fun q => g q * (wf a b : ℝ × ℝ → ℝ) q) =ᵐ[cylMeas (N : ℝ) P.lo P.hi]
        fun q => -c_r q * fullGalWFun N K i U (a + 1) b q := by
      dsimp only [wf]; rw [dite_eq_left hbi]
      filter_upwards [(fullGalWFun_memLp hlo hlt N U1 a b hbi).coeFn_toLp] with q hq
      rw [hq, hU1_ab]
    have htop : MemLp (fun q => -c_r q * fullGalWFun N K i U (a + 1) b q) 2 (cylMeas (N : ℝ) P.lo P.hi) :=
      htop0.ae_eq htop_ae
    have htoLp_eq : htop0.toLp (fun q => g q * (wf a b : ℝ × ℝ → ℝ) q) =
        htop.toLp (fun q => -c_r q * fullGalWFun N K i U (a + 1) b q) := by
      apply Lp.ext
      filter_upwards [htop0.coeFn_toLp, htop.coeFn_toLp, htop_ae] with q h1 h2 h3
      rw [h1, h2, h3]
    refine ⟨W, htop, by rw [← hU1_0]; exact hW_weak, ?_⟩
    rw [← htoLp_eq]
    refine hW_bd.trans ?_
    set K0 : ℝ := max C_sm2 (C_s2 * max 1 C_wtd4) * ε * A_U
    have hK0_nn : 0 ≤ K0 := by positivity
    calc (∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
            if c = 0 ∧ d = 0 then (0 : ℝ) else (a.choose c * b.choose d : ℝ) * K0)
        ≤ ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1), (a.choose c * b.choose d : ℝ) * K0 :=
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => by split_ifs <;> [exact mul_nonneg (by positivity) hK0_nn; exact le_rfl]
      _ = (2 : ℝ) ^ (a + b) * K0 := by
          have h1 : ∀ c, (∑ d ∈ Finset.range (b + 1), (a.choose c * b.choose d : ℝ) * K0) =
              (∑ d ∈ Finset.range (b + 1), (a.choose c * b.choose d : ℝ)) * K0 := fun c => (Finset.sum_mul _ _ _).symm
          simp_rw [h1, ← Finset.sum_mul]
          rw [sum_choose_prod_rec]
      _ ≤ C_cr * ε * A_U := by
          have hpow : (2 : ℝ) ^ (a + b) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
          have h1 : (2 : ℝ) ^ (a + b) * max C_sm2 (C_s2 * max 1 C_wtd4) ≤ C_cr := by
            rw [hCcr_eq]
            have hge1 : (1 : ℝ) ≤ max 1 (max C_wtd1 C_wtd2) := le_max_left _ _
            have hnn : 0 ≤ (2 : ℝ) ^ m * max C_sm2 (C_s2 * max 1 C_wtd4) := by positivity
            nlinarith [mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ max C_sm2 (C_s2 * max 1 C_wtd4))]
          dsimp only [K0]
          rw [← mul_assoc, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hε) hAU_nn
  · intro a ha
    let wf : ℕ → ℕ → Lp ℝ 2 (cylMeas (N : ℝ) P.lo P.hi) := fun c _ =>
      (wtdFn_fullGalWFun_memLp_and_norm_sq hP hN hi1 U1 c).1.toLp (fun q => wtdFn P (fullGalWFun N K i U1 c 0) q)
    have hf_int : IntegrableOn (wtdFn P (fullGalSynth N K i U1)) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) volume := by
      have hcyl : cylMeas (N : ℝ) P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
        rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
      have h1 := (wtdFn_fullGalWFun_memLp_and_norm_sq hP hN hi1 U1 0).1.integrable one_le_two
      rwa [hcyl] at h1
    have hwf_ok : ∀ c ≤ a, ∀ d ≤ 0, HasWeakDxy (N : ℝ) P.lo P.hi c d (wtdFn P (fullGalSynth N K i U1)) (wf c d) := by
      intro c _ d hd
      have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd; subst hd0
      exact wtdFn_fullGalSynth_hasWeakDx hP hN hi1 U1 c
    have hU_wtd_hm : HmLe (N : ℝ) P i (wtdFn P (fullGalSynth N K i U)) (max 1 (max C_wtd1 C_wtd2) * A_U) := by
      rcases hi with rfl | rfl
      · exact hmLeRaw_mono_bound (by positivity)
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hAU_nn)
          (hWtd1 hN hAU_nn (fullGalSynth_continuousOn hP hi1 U) hU_hm).2
      · exact hmLeRaw_mono_bound (by positivity)
          (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hAU_nn)
          (hWtd2 hN hAU_nn (fullGalSynth_continuousOn hP hi1 U) hU_hm).2
    have hwf_norm : ∀ c : ℕ, 1 ≤ c → c ≤ a → ‖wf (a - c) 0‖ ≤ max 1 (max C_wtd1 C_wtd2) * A_U := fun c hc1 hca => by
      have hU_int_w : IntegrableOn (wtdFn P (fullGalSynth N K i U)) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) volume := by
        have hcyl : cylMeas (N : ℝ) P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
          rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
        have h1 := (wtdFn_fullGalWFun_memLp_and_norm_sq hP hN hi1 U 0).1.integrable one_le_two
        rwa [hcyl] at h1
      have hweak_U := wtdFn_fullGalSynth_hasWeakDx hP hN hi1 U (a - c + 1)
      have hsame : wf (a - c) 0 =
          (wtdFn_fullGalWFun_memLp_and_norm_sq hP hN hi1 U (a - c + 1)).1.toLp
            (fun q => wtdFn P (fullGalWFun N K i U (a - c + 1) 0) q) := by
        apply Lp.ext
        filter_upwards [(wtdFn_fullGalWFun_memLp_and_norm_sq hP hN hi1 U1 (a - c)).1.coeFn_toLp,
          (wtdFn_fullGalWFun_memLp_and_norm_sq hP hN hi1 U (a - c + 1)).1.coeFn_toLp] with q h1 h2
        have hEq : fullGalWFun N K i U1 (a - c) 0 = fullGalWFun N K i U (a - c + 1) 0 := by
          unfold fullGalWFun; rw [hU1_pow]
        rw [h1, h2, hEq]
      rw [hsame]
      exact norm_le_of_hasWeakDxy_weakL2Raw hNpos hlo hlt (by positivity) hU_int_w hweak_U
        (weakL2Raw_le_of_hmLeRaw (by positivity) (by omega) hU_wtd_hm)
    have hres := exists_hasWeakDxy_mul_leibniz_comm hN1 hlo hlt (i := a) (j := 0)
      (f := wtdFn P (fullGalSynth N K i U1)) (g := g) (wf := wf) (wg := wg)
      hf_int hg_per hg_c hg0_ae (by positivity) hMg0 hwf_ok
      (fun c hc d hd => (hwg_hm c d (by omega)).2)
      (fun _ _ => max C_sm2 (C_s2 * max 1 C_wtd4) * max 1 (max C_wtd1 C_wtd2) * ε * A_U)
      (fun _ _ => by positivity)
      (fun c hc d hd hne => by
        have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd; subst hd0
        have hc1 : 1 ≤ c := by omega
        by_cases hlow : c + 0 ≤ m - 2
        · left
          refine ⟨dxyWithinRaw P.lo P.hi c 0 g, dxyWithinRaw_perX hg_per,
            continuousOn_dxyWithinRaw hlo hlt (hg_cd.of_le (by exact_mod_cast hlow)),
            hwg_ae c 0 hlow, C_sm2 * ε, by positivity,
            fun q hq => (abs_dxyWithinRaw_le_norm_iteratedFDerivWithin P.lo P.hi c 0 g q).trans (hg_sob_bd (c + 0) hlow q hq),
            ?_⟩
          calc C_sm2 * ε * ‖wf (a - c) 0‖ ≤ C_sm2 * ε * (max 1 (max C_wtd1 C_wtd2) * A_U) :=
                mul_le_mul_of_nonneg_left (hwf_norm c hc1 hc) (by positivity)
            _ = C_sm2 * max 1 (max C_wtd1 C_wtd2) * ε * A_U := by ring
            _ ≤ max C_sm2 (C_s2 * max 1 C_wtd4) * max 1 (max C_wtd1 C_wtd2) * ε * A_U := by
                have : 0 ≤ max 1 (max C_wtd1 C_wtd2) * ε * A_U := by positivity
                nlinarith [le_max_left C_sm2 (C_s2 * max 1 C_wtd4)]
        · right
          have hrem2 : (a - c) + 0 ≤ 2 := by omega
          have hcd_f : ContDiffOn ℝ ((a - c) + 0 : ℕ) (wtdFn P (fullGalSynth N K i U1)) (univ ×ˢ symE P.lo P.hi) :=
            hU1w_cd2.of_le (by exact_mod_cast hrem2)
          have hw_per : PerXRaw (N : ℝ) (wtdFn P (fullGalSynth N K i U1)) := fun p => by
            dsimp only [wtdFn]; rw [fullGalSynth_perX hN U1 p]
          obtain ⟨hmem_f, hw_f⟩ := hasWeakDxy_of_contDiffOn hNpos hlo hlt hw_per (a - c) 0 hcd_f
          have hae_f : ∀ᵐ q ∂(cylMeas (N : ℝ) P.lo P.hi),
              (wf (a - c) 0 : ℝ × ℝ → ℝ) q = dxyWithinRaw P.lo P.hi (a - c) 0 (wtdFn P (fullGalSynth N K i U1)) q := by
            have heq_lp : wf (a - c) 0 = hmem_f.toLp (dxyWithinRaw P.lo P.hi (a - c) 0 (wtdFn P (fullGalSynth N K i U1))) :=
              hasWeakDxy_unique hNpos hlo hlt (hwf_ok (a - c) (Nat.sub_le a c) 0 le_rfl) hw_f
            rw [heq_lp]; exact hmem_f.coeFn_toLp
          refine ⟨dxyWithinRaw P.lo P.hi (a - c) 0 (wtdFn P (fullGalSynth N K i U1)),
            dxyWithinRaw_perX hw_per, continuousOn_dxyWithinRaw hlo hlt hcd_f, hae_f,
            C_s2 * (C_wtd4 * A_U), by positivity,
            fun q hq => (abs_dxyWithinRaw_le_norm_iteratedFDerivWithin P.lo P.hi (a - c) 0 (wtdFn P (fullGalSynth N K i U1)) q).trans
              (hU1w_sob2 ((a - c) + 0) hrem2 q hq), ?_⟩
          have hwg_n := (hwg_hm c 0 (by omega)).1
          have hge1 : (1 : ℝ) ≤ max 1 (max C_wtd1 C_wtd2) := le_max_left _ _
          have hle_w : C_s2 * C_wtd4 ≤ max C_sm2 (C_s2 * max 1 C_wtd4) :=
            (mul_le_mul_of_nonneg_left (le_max_right 1 C_wtd4) hCs2_pos.le).trans (le_max_right _ _)
          calc ‖wg c 0‖ * (C_s2 * (C_wtd4 * A_U)) ≤ ε * (C_s2 * (C_wtd4 * A_U)) :=
                mul_le_mul_of_nonneg_right hwg_n (by positivity)
            _ = (C_s2 * C_wtd4) * 1 * ε * A_U := by ring
            _ ≤ max C_sm2 (C_s2 * max 1 C_wtd4) * max 1 (max C_wtd1 C_wtd2) * ε * A_U := by
                have h1 := mul_le_mul hle_w hge1 zero_le_one (by positivity)
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hε) hAU_nn)
    obtain ⟨W, htop0, hW_weak, hW_bd⟩ := hres
    have hU1_a : fullGalWFun N K i U1 a 0 = fullGalWFun N K i U (a + 1) 0 := by unfold fullGalWFun; rw [hU1_pow]
    have htop_ae : (fun q => g q * (wf a 0 : ℝ × ℝ → ℝ) q) =ᵐ[cylMeas (N : ℝ) P.lo P.hi]
        fun q => -c_r q * wtdFn P (fullGalWFun N K i U (a + 1) 0) q := by
      filter_upwards [(wtdFn_fullGalWFun_memLp_and_norm_sq hP hN hi1 U1 a).1.coeFn_toLp] with q hq
      rw [hq, hU1_a]
    have htop : MemLp (fun q => -c_r q * wtdFn P (fullGalWFun N K i U (a + 1) 0) q) 2 (cylMeas (N : ℝ) P.lo P.hi) :=
      htop0.ae_eq htop_ae
    have htoLp_eq : htop0.toLp (fun q => g q * (wf a 0 : ℝ × ℝ → ℝ) q) =
        htop.toLp (fun q => -c_r q * wtdFn P (fullGalWFun N K i U (a + 1) 0) q) := by
      apply Lp.ext
      filter_upwards [htop0.coeFn_toLp, htop.coeFn_toLp, htop_ae] with q h1 h2 h3
      rw [h1, h2, h3]
    refine ⟨W, htop, by rw [← hU1_0]; exact hW_weak, ?_⟩
    rw [← htoLp_eq]
    refine hW_bd.trans ?_
    set K0 : ℝ := max C_sm2 (C_s2 * max 1 C_wtd4) * max 1 (max C_wtd1 C_wtd2) * ε * A_U
    have hK0_nn : 0 ≤ K0 := by positivity
    calc (∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (0 + 1),
            if c = 0 ∧ d = 0 then (0 : ℝ) else (a.choose c * (0 : ℕ).choose d : ℝ) * K0)
        ≤ ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (0 + 1), (a.choose c * (0 : ℕ).choose d : ℝ) * K0 :=
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => by split_ifs <;> [exact mul_nonneg (by positivity) hK0_nn; exact le_rfl]
      _ = (2 : ℝ) ^ a * K0 := by
          simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, mul_one, ← Finset.sum_mul]
          rw [show (∑ c ∈ Finset.range (a + 1), (a.choose c : ℝ)) = (2 : ℝ) ^ a by exact_mod_cast Nat.sum_range_choose a]
      _ ≤ C_cr * ε * A_U := by
          have hpow : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
          dsimp only [K0]
          rw [← mul_assoc, ← mul_assoc, hCcr_eq]
          have h1 : (2 : ℝ) ^ a * (max C_sm2 (C_s2 * max 1 C_wtd4) * max 1 (max C_wtd1 C_wtd2)) ≤
              (2 : ℝ) ^ m * max C_sm2 (C_s2 * max 1 C_wtd4) * max 1 (max C_wtd1 C_wtd2) + 1 := by
            have := mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ max C_sm2 (C_s2 * max 1 C_wtd4) * max 1 (max C_wtd1 C_wtd2))
            linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hε) hAU_nn

/-! ### Section 2: Uniform reference-data parameter bounds (`rec_rf_bounds`) -/

/-- Pointwise-in-`s` reference-data bounds for `cSmOp`, `c_tot`, `RvOp`, and `R0Op` on `rf.OK`,
yielding `O(L^{-22})` bounds uniform in `N, K, s` for both `i = m - 1` and `i = m`. -/
lemma rec_rf_bounds (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (m : ℕ) (hm : 8 ≤ m) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ (C_rf L_rf : ℝ), 1 ≤ C_rf ∧ 2 ≤ L_rf ∧
      ∀ {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {N K i : ℕ} {rf : LateRefData} {ε : ℝ},
        L_rf ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv →
        1 ≤ N → (i = m - 1 ∨ i = m) → 0 ≤ ε → ε ≤ 1 / lv.L ^ 28 →
        rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ ε →
        ∀ s ∈ Icc (lv.se lamf) 0,
          (∃ c_sm_Zs : ℝ × ℝ → ℝ,
            (∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
              cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) p = c_sm_Zs p) ∧
            PerX (N : ℝ) c_sm_Zs ∧
            CmLe S.P (m + 1) c_sm_Zs (C_rf * lv.L ^ (-22 : ℝ)) ∧
            PerX (N : ℝ) (fun p => c_sm_Zs p + rf.cr s p) ∧
            CmLe S.P 2 (fun p => c_sm_Zs p + rf.cr s p) (C_rf * lv.L ^ (-22 : ℝ))) ∧
          (∀ (U : FullGalH S.P.lo S.P.hi K i),
            (∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
              DifferentiableAt ℝ (fun x => graphAZ ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2)) p.1) ∧
            (∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
              DifferentiableAt ℝ (fun x => fullGalSynth N K i U (x, p.2)) p.1) ∧
            ContinuousOn (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K i U))
              (univ ×ˢ S.P.E) ∧
            HmLeJ (N : ℝ) S.P i 0
              (wtdFn S.P (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K i U)))
              (C_rf * lv.L ^ (-22 : ℝ) * √(fullGalWtdHorizSq hS.strip N K i i U)) ∧
            (∀ j ≤ i,
              HmLeJ (N : ℝ) S.P i j
                (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K i U))
                (C_rf * lv.L ^ (-22 : ℝ) * √(fullGalHmJSq hS.strip.lo_pos hS.strip.lo_lt_hi N K i i j U)))) := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hσ : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨L_lam, hLam⟩ := tuned_lamf_ge_two_thirds hS
  obtain ⟨C_dec, ε_dec, d_dec, hC_dec, hε_dec, _, hDec⟩ :=
    cSmOp_and_mMultOp_shift_decomp_anyLam ϱ hP hσ m (by omega) 1 zero_lt_one
  obtain ⟨C_Rv, ε_Rv, d_Rv, hC_Rv, hε_Rv, _, hRv⟩ :=
    RvOp_hmLe_horiz_bound_anyLam ϱ hP hσ m (by omega) 1 zero_lt_one
  obtain ⟨C_R01, ε_R01, d_R01, hC_R01, hε_R01, _, hR01⟩ :=
    R0Op_hmLeJ_bound_anyLam ϱ hP hσ (m - 1) (by omega) 1 zero_lt_one
  obtain ⟨C_R02, ε_R02, d_R02, hC_R02, hε_R02, _, hR02⟩ :=
    R0Op_hmLeJ_bound_anyLam ϱ hP hσ m (by omega) 1 zero_lt_one
  obtain ⟨ε_r0C, d_r0C, hε_r0C, _, hR0C⟩ :=
    R0Op_RvOp_continuousOn_anyLam ϱ hP hσ m (by omega) 1 zero_lt_one
  obtain ⟨C_sob2, hCsob2, hSob2⟩ := cyl_sobolev_Ck_embedding hlo hlt 2
  obtain ⟨ε_min, hεmin_eq⟩ : ∃ x : ℝ, x = min (min ε_dec ε_Rv) (min (min ε_R01 ε_R02) ε_r0C) := ⟨_, rfl⟩
  have hεmin_pos : 0 < ε_min := by rw [hεmin_eq]; positivity
  obtain ⟨d_max, hdmax_eq⟩ : ∃ x : ℝ, x = max (max d_dec d_Rv) (max (max d_R01 d_R02) d_r0C) := ⟨_, rfl⟩
  obtain ⟨K_tot, hKtot_eq⟩ : ∃ x : ℝ, x = C₀ + (C₀ ^ 2 + 3) := ⟨_, rfl⟩
  have hKtot_nn : 0 ≤ K_tot := by rw [hKtot_eq]; positivity
  obtain ⟨C_rf, hCrf_eq⟩ : ∃ x : ℝ, x = max 1 (max ((C_dec + C_Rv + C_R01 + C_R02) * K_tot + C_sob2) 1) := ⟨_, rfl⟩
  have hCrf1 : 1 ≤ C_rf := by rw [hCrf_eq]; exact le_max_left _ _
  obtain ⟨L_rf, hLrf_eq⟩ : ∃ x : ℝ, x = max (max L_lam 2)
      (max (max (d_max + 1) ((C₀ + 1) / ε_min + 1)) (6 / S.lamC + 1)) := ⟨_, rfl⟩
  have hLrf2 : 2 ≤ L_rf := by rw [hLrf_eq]; exact (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨C_rf, L_rf, hCrf1, hLrf2, ?_⟩
  intro lv lamf q Pv N K i rf ε hL _hLv hT hN hi hε0 hε28 hOK s hs
  have hL2 : 2 ≤ lv.L := hLrf2.trans hL
  have hL1 : 1 ≤ lv.L := by linarith
  have hLpos : 0 < lv.L := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hi1 : 1 ≤ i := by omega
  have hi2 : 2 ≤ i := by omega
  have hlamf_ge23 : 2 / 3 * S.lamC ≤ lamf :=
    hLam.2 (((le_max_left L_lam 2).trans (le_max_left _ _)).trans (by rw [← hLrf_eq]; exact hL)) hT
  have hlamf_rng : S.lamC / 2 ≤ lamf ∧ lamf ≤ 2 * S.lamC := ⟨by linarith, by linarith [hT.lt]⟩
  obtain ⟨hΦ_per, bΦ, hΦ_cm, hcoef_bd⟩ := hOK.coef s hs
  have hbΦ_nn : 0 ≤ bΦ := (norm_nonneg _).trans (hΦ_cm.2 0 (Nat.zero_le _) (0, S.P.lo))
  have hL_pow28 : (1 / lv.L ^ 28 : ℝ) = lv.L ^ (-28 : ℝ) := by
    rw [one_div, show (-28 : ℝ) = -((28 : ℕ) : ℝ) by norm_num, Real.rpow_neg hLpos.le, Real.rpow_natCast]
  have hL_pow22 : (1 / lv.L ^ 22 : ℝ) = lv.L ^ (-22 : ℝ) := by
    rw [one_div, show (-22 : ℝ) = -((22 : ℕ) : ℝ) by norm_num, Real.rpow_neg hLpos.le, Real.rpow_natCast]
  have hL28_le_22 : lv.L ^ (-28 : ℝ) ≤ lv.L ^ (-22 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hL44_le_22 : lv.L ^ (-44 : ℝ) ≤ lv.L ^ (-22 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hlam_diff : |rf.lam s - lamf| ≤ 1 / lv.L ^ 28 := by linarith [abs_nonneg (rf.Bhat s), hbΦ_nn]
  have hL_6 : 6 / S.lamC ≤ lv.L := by
    have : 6 / S.lamC + 1 ≤ lv.L := ((le_max_right _ _).trans (le_max_right _ _)).trans (by rw [← hLrf_eq]; exact hL)
    linarith
  have hinv28_small : 1 / lv.L ^ 28 ≤ S.lamC / 6 := by
    have hL28 : lv.L ≤ lv.L ^ 28 := le_self_pow₀ hL1 (by norm_num)
    rw [div_le_div_iff₀ (pow_pos hLpos 28) (by norm_num)]
    have := (div_le_iff₀ hσ).1 hL_6
    nlinarith
  have hlam_rng : S.lamC / 2 ≤ rf.lam s ∧ rf.lam s ≤ 2 * S.lamC := by
    have h1 := abs_le.1 (hlam_diff.trans hinv28_small)
    exact ⟨by linarith [hlamf_ge23], by linarith [hT.lt]⟩
  have hL28_ge : lv.L ≤ lv.L ^ 28 := le_self_pow₀ hL1 (by norm_num)
  have hd_le_L28 : d_max ≤ lv.L ^ 28 := by
    have hd1 : d_max + 1 ≤ lv.L := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans
      (by rw [← hLrf_eq]; exact hL)
    linarith
  have hk_ok_of : ∀ {d' : ℝ}, d' ≤ d_max → KindOK d' rf.k := fun {d'} hd' => by
    cases hk_eq : rf.k with
    | none => trivial
    | some d =>
      have hk := hOK.kind; rw [hk_eq] at hk
      exact (hd'.trans hd_le_L28).trans hk
  obtain ⟨Z₁, Z₂, hsplit⟩ := hOK.split
  obtain ⟨hZ_eq, ⟨aZ, bZ, hZ₁⟩, hZ₁_cm, hZ₂_per, hZ₂_cm⟩ := hsplit s hs
  let δ₁ : ℝ := C₀ / lv.L ^ 22
  let δ₂ : ℝ := 1 / lv.L ^ 28
  have hδ₁_nn : 0 ≤ δ₁ := by positivity
  have hδ₂_nn : 0 ≤ δ₂ := by positivity
  have hδ_sum : δ₁ + δ₂ ≤ ε_min := by
    have hL22_ge : lv.L ≤ lv.L ^ 22 := le_self_pow₀ hL1 (by norm_num)
    have h1 : δ₁ + δ₂ ≤ (C₀ + 1) / lv.L := by
      have ha : δ₁ ≤ C₀ / lv.L := div_le_div_of_nonneg_left hC₀ hLpos hL22_ge
      have hb : δ₂ ≤ 1 / lv.L := div_le_div_of_nonneg_left zero_le_one hLpos hL28_ge
      linarith [show C₀ / lv.L + 1 / lv.L = (C₀ + 1) / lv.L by ring]
    have h2 : (C₀ + 1) / ε_min ≤ lv.L := by
      have : (C₀ + 1) / ε_min + 1 ≤ lv.L :=
        (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (by rw [← hLrf_eq]; exact hL)
      linarith
    have h3 : (C₀ + 1) / lv.L ≤ ε_min := by
      rw [div_le_iff₀ hLpos]
      have := (div_le_iff₀ hεmin_pos).1 h2
      linarith
    exact h1.trans h3
  let dInv : ℝ := match rf.k with | some d => d⁻¹ | none => 0
  have hdInv_le : dInv ≤ lv.L ^ (-28 : ℝ) := by
    cases hk_eq : rf.k with
    | none => dsimp only [dInv]; rw [hk_eq]; positivity
    | some d =>
      dsimp only [dInv]; rw [hk_eq, ← hL_pow28, one_div]
      have hk := hOK.kind; rw [hk_eq] at hk
      exact inv_anti₀ (pow_pos hLpos 28) hk
  let rem : ℝ := δ₁ ^ 2 + δ₂ + dInv + |rf.lam s - lamf| + |rf.Bhat s| + bΦ
  have hδ₁_rem_le : δ₁ + rem ≤ K_tot * lv.L ^ (-22 : ℝ) := by
    have hδ₁_eq : δ₁ = C₀ * lv.L ^ (-22 : ℝ) := by dsimp only [δ₁]; rw [div_eq_mul_inv, ← one_div, hL_pow22]
    have hδ₁_sq : δ₁ ^ 2 ≤ C₀ ^ 2 * lv.L ^ (-22 : ℝ) := by
      rw [hδ₁_eq, mul_pow, show (lv.L ^ (-22 : ℝ)) ^ 2 = lv.L ^ (-44 : ℝ) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num]
      exact mul_le_mul_of_nonneg_left hL44_le_22 (sq_nonneg C₀)
    have hδ₂_le : δ₂ ≤ lv.L ^ (-22 : ℝ) := by dsimp only [δ₂]; rw [hL_pow28]; exact hL28_le_22
    have hcoef22 : |rf.lam s - lamf| + |rf.Bhat s| + bΦ ≤ lv.L ^ (-22 : ℝ) := by
      rw [hL_pow28] at hcoef_bd; exact hcoef_bd.trans hL28_le_22
    rw [hKtot_eq]
    have hdInv22 : dInv ≤ lv.L ^ (-22 : ℝ) := hdInv_le.trans hL28_le_22
    dsimp only [rem]; linarith
  have hDec_res := hDec N rf.k lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (Z₁ s) (Z₂ s) aZ bZ δ₁ δ₂ bΦ
    hN hN1 (hk_ok_of (by rw [hdmax_eq]; exact (le_max_left _ _).trans (le_max_left _ _)))
    hlamf_rng hlam_rng hZ_eq hZ₁ hZ₁_cm hZ₂_per hZ₂_cm hΦ_per hΦ_cm hδ₁_nn hδ₂_nn hbΦ_nn
    (hδ_sum.trans (by rw [hεmin_eq]; exact (min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨hc_eq_Zs, ⟨_, _, hcSm_per_Zs, _, hcSm_cm, _, _⟩, _⟩ := hDec_res
  let Zs : ℝ × ℝ → ℝ := fun q => Z₁ s q + Z₂ s q
  let c_sm_Zs : ℝ × ℝ → ℝ := cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) Zs
  have hcSm_cm_Zs : CmLe S.P (m + 1) c_sm_Zs (C_dec * (δ₁ + rem)) :=
    cmLe_congr (fun p hp => (hc_eq_Zs p hp.2).1.symm) hcSm_cm
  have hCdec_le : C_dec * K_tot ≤ C_rf := by
    rw [hCrf_eq]
    have h1 : C_dec * K_tot ≤ (C_dec + C_Rv + C_R01 + C_R02) * K_tot + C_sob2 := by
      have : 0 ≤ (C_Rv + C_R01 + C_R02) * K_tot + C_sob2 := by positivity
      linarith
    exact (h1.trans (le_max_left _ _)).trans (le_max_right _ _)
  have hcSm_cm_rf : CmLe S.P (m + 1) c_sm_Zs (C_rf * lv.L ^ (-22 : ℝ)) :=
    cmLe_mono hcSm_cm_Zs (calc C_dec * (δ₁ + rem) ≤ C_dec * (K_tot * lv.L ^ (-22 : ℝ)) :=
        mul_le_mul_of_nonneg_left hδ₁_rem_le hC_dec.le
      _ = (C_dec * K_tot) * lv.L ^ (-22 : ℝ) := by ring
      _ ≤ C_rf * lv.L ^ (-22 : ℝ) := mul_le_mul_of_nonneg_right hCdec_le (by positivity))
  have hcr_ok := hOK.cr_bd s hs
  obtain ⟨hcr_cd2, hcr_bd2⟩ := hSob2 N (rf.cr s) ε hN hε0 hcr_ok.per hcr_ok.c1.continuousOn
    (hmLeRaw_mono_order (by omega) hcr_ok.bound)
  have hcr_cm2 : CmLe S.P 2 (rf.cr s) (C_sob2 * ε) := ⟨hcr_cd2, hcr_bd2⟩
  have hcSm_cm2 : CmLe S.P 2 c_sm_Zs (C_dec * (δ₁ + rem)) :=
    ⟨hcSm_cm_Zs.1.of_le (Nat.cast_le.2 (by omega)), fun d hd p hp => hcSm_cm_Zs.2 d (by omega) p hp⟩
  have hctot_cm2 : CmLe S.P 2 (fun p => c_sm_Zs p + rf.cr s p) (C_rf * lv.L ^ (-22 : ℝ)) := by
    refine cmLe_mono (cmLe_add hP hcSm_cm2 hcr_cm2) ?_
    have h1 : C_dec * (δ₁ + rem) ≤ C_dec * K_tot * lv.L ^ (-22 : ℝ) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hδ₁_rem_le hC_dec.le
    have h2 : C_sob2 * ε ≤ C_sob2 * lv.L ^ (-22 : ℝ) :=
      mul_le_mul_of_nonneg_left ((hε28.trans hL_pow28.le).trans hL28_le_22) hCsob2.le
    have h3 : C_dec * K_tot + C_sob2 ≤ C_rf := by
      rw [hCrf_eq]
      have : 0 ≤ (C_Rv + C_R01 + C_R02) * K_tot := by positivity
      exact (show C_dec * K_tot + C_sob2 ≤ (C_dec + C_Rv + C_R01 + C_R02) * K_tot + C_sob2 by linarith).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ lv.L ^ (-22 : ℝ))
    linarith
  constructor
  · exact ⟨c_sm_Zs, fun p hp => (hc_eq_Zs p hp).1, hcSm_per_Zs, hcSm_cm_rf,
      fun p => by dsimp only [c_sm_Zs, Zs]; rw [hcSm_per_Zs p, hcr_ok.per p], hctot_cm2⟩
  · intro U
    have hU_cd_im1 : ContDiffOn ℝ ((i - 1 : ℕ) : WithTop ℕ∞) (fullGalSynth N K i U) (univ ×ˢ S.P.E) :=
      fullGalSynth_contDiffOn hP hi2 U
    have hU_cd1 : ContDiffOn ℝ (1 : ℕ) (fullGalSynth N K i U) (univ ×ˢ S.P.E) :=
      hU_cd_im1.of_le (Nat.cast_le.2 (by omega))
    have hAZ_diff : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        DifferentiableAt ℝ (fun x => graphAZ ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2)) p.1 := by
      intro p hp
      have hlam_pos : 0 < rf.lam s := by linarith [hlam_rng.1]
      have h1d : ContDiffOn ℝ (1 : ℕ) (fun x : ℝ => cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2)) univ :=
        (hcSm_cm.1.of_le (Nat.cast_le.2 (by omega))).comp (contDiff_id.prodMk contDiff_const).contDiffOn
          (fun _ _ => ⟨trivial, hp⟩)
      have hgraph_eq : (fun x : ℝ => graphAZ ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2)) =
          fun x => (rf.lam s)⁻¹ * (cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2) + lamf * stripU S.P p.2) := by
        funext x; unfold cSmOp; field_simp [hlam_pos.ne']; ring
      rw [hgraph_eq]
      exact ((h1d.differentiableOn (by simp) p.1 trivial).differentiableAt Filter.univ_mem |>.add_const _).const_mul _
    have hf_diff : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        DifferentiableAt ℝ (fun x => fullGalSynth N K i U (x, p.2)) p.1 := fun p hp => by
      have h1d : ContDiffOn ℝ (1 : ℕ) (fun x : ℝ => fullGalSynth N K i U (x, p.2)) univ :=
        hU_cd1.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ => ⟨trivial, hp⟩)
      exact (h1d.differentiableOn (by simp) p.1 trivial).differentiableAt Filter.univ_mem
    have hR0_c : ContinuousOn (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K i U))
        (univ ×ˢ S.P.E) :=
      (hR0C hN hN1 (hk_ok_of (by rw [hdmax_eq]; exact (le_max_right _ _).trans (le_max_right _ _)))
        hlamf_rng hlam_rng hZ_eq hZ₁ hZ₁_cm hZ₂_per hZ₂_cm hΦ_per hΦ_cm hδ₁_nn hδ₂_nn hbΦ_nn
        (hδ_sum.trans (by rw [hεmin_eq]; exact (min_le_right _ _).trans (min_le_right _ _)))
        (fullGalSynth_perX hN U) hU_cd1).1
    have hRv_hm : HmLeJ (N : ℝ) S.P i 0
        (wtdFn S.P (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K i U)))
        (C_rf * lv.L ^ (-22 : ℝ) * √(fullGalWtdHorizSq hP N K i i U)) := by
      have hvw_cd1 : ContDiffOn ℝ (1 : ℕ) (wtdFn S.P (fullGalSynth N K i U)) (univ ×ˢ S.P.E) :=
        (((sign_mul_phi_contDiff hP).comp contDiff_snd).contDiffOn.of_le (WithTop.coe_le_coe.2 le_top)).mul hU_cd1
      have hvw_per : PerX (N : ℝ) (wtdFn S.P (fullGalSynth N K i U)) := fun p => by
        dsimp only [wtdFn]; rw [fullGalSynth_perX hN U p]
      have hvw_hm0 : HmLeJ (N : ℝ) S.P i 0 (wtdFn S.P (fullGalSynth N K i U)) (√(fullGalWtdHorizSq hP N K i i U)) := by
        let Uw := wtdFullGalCLM hP K i U
        have hEq_pt : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → wtdFn S.P (fullGalSynth N K i U) q = fullGalSynth N K i Uw q := fun q hq => by
          have hpt_m : ∀ (u : H1D S.P.lo S.P.hi i),
              H1D.derivRep S.P.lo S.P.hi i
                (H1D.mulSmoothCLM hlo hlt i (fun y => Real.sign y * S.P.φ y) (sign_mul_phi_contDiff hP) u) 0 q.2 =
              Real.sign q.2 * S.P.φ q.2 * H1D.derivRep S.P.lo S.P.hi i u 0 q.2 := fun u => by
            simpa [Finset.range_one, iteratedDeriv_zero] using
              (H1D.mulSmoothCLM_derivRep hlo hlt i (fun y => Real.sign y * S.P.φ y)
                (sign_mul_phi_contDiff hP) u 0 (Nat.zero_le i)).2 hi1 q.2 hq
          unfold fullGalSynth trigSumH1D wtdFn
          dsimp only [Uw]
          change Real.sign q.2 * S.P.φ q.2 * (H1D.derivRep S.P.lo S.P.hi i U.1 0 q.2 +
              ∑ n ∈ Finset.Icc 1 K, _) =
            H1D.derivRep S.P.lo S.P.hi i (H1D.mulSmoothCLM hlo hlt i (fun y => Real.sign y * S.P.φ y)
              (sign_mul_phi_contDiff hP) U.1) 0 q.2 + ∑ n ∈ Finset.Icc 1 K, _
          rw [hpt_m U.1, mul_add, Finset.mul_sum]
          refine congrArg (fun z : ℝ => Real.sign q.2 * S.P.φ q.2 * H1D.derivRep S.P.lo S.P.hi i U.1 0 q.2 + z)
            (Finset.sum_congr rfl fun n hn => ?_)
          simp only [dite_eq_left hn]
          change Real.sign q.2 * S.P.φ q.2 * (H1D.derivRep S.P.lo S.P.hi i (U.2 ⟨n, hn⟩).1 0 q.2 * cos _ +
              H1D.derivRep S.P.lo S.P.hi i (U.2 ⟨n, hn⟩).2 0 q.2 * sin _) =
            H1D.derivRep S.P.lo S.P.hi i (H1D.mulSmoothCLM hlo hlt i (fun y => Real.sign y * S.P.φ y)
              (sign_mul_phi_contDiff hP) (U.2 ⟨n, hn⟩).1) 0 q.2 * cos _ +
            H1D.derivRep S.P.lo S.P.hi i (H1D.mulSmoothCLM hlo hlt i (fun y => Real.sign y * S.P.φ y)
              (sign_mul_phi_contDiff hP) (U.2 ⟨n, hn⟩).2) 0 q.2 * sin _
          rw [hpt_m, hpt_m]; ring
        have hsq_eq : fullGalHmJSq hlo hlt N K i i 0 Uw = fullGalWtdHorizSq hP N K i i U := by
          unfold fullGalHmJSq fullGalWtdHorizSq
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Nat.zero_min, zero_add, Finset.range_one, Finset.sum_singleton]
          unfold fullGalDxySq fullGalWtdDxSq
          have h0 : H1D.derivL2CLM hlo hlt i 0 Uw.1 = wtdH1DCLM hP i U.1 := derivL2CLM_zero_mulSmooth_wφ hP i U.1
          rw [h0]
          refine congrArg (fun z : ℝ => (if a = 0 then 2 * π * (N : ℝ) * ‖wtdH1DCLM hP i U.1‖ ^ 2 else 0) + π * (N : ℝ) * z)
            (Finset.sum_congr rfl fun n _ => ?_)
          have h1 : H1D.derivL2CLM hlo hlt i 0 (Uw.2 n).1 = wtdH1DCLM hP i (U.2 n).1 := derivL2CLM_zero_mulSmooth_wφ hP i (U.2 n).1
          have h2 : H1D.derivL2CLM hlo hlt i 0 (Uw.2 n).2 = wtdH1DCLM hP i (U.2 n).2 := derivL2CLM_zero_mulSmooth_wφ hP i (U.2 n).2
          rw [h1, h2]
        have hUw_hm : HmLeJ (N : ℝ) S.P i 0 (fullGalSynth N K i Uw) (√(fullGalWtdHorizSq hP N K i i U)) := by
          rw [fullGalHmJSq_iff_hmLeJ hP hN hi1 le_rfl Uw (Real.sqrt_nonneg _), hsq_eq,
            Real.sq_sqrt (fullGalWtdHorizSq_nonneg hP N K i i U)]
        have hcyl : cylMeas (N : ℝ) S.P.lo S.P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
          rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
        have hae : wtdFn S.P (fullGalSynth N K i U) =ᵐ[cylMeas (N : ℝ) S.P.lo S.P.hi] fullGalSynth N K i Uw := by
          rw [hcyl]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
          exact hEq_pt q hq.2
        refine ⟨hUw_hm.1.congr hae.symm, ?_⟩
        change hmSqRaw (N : ℝ) S.P.lo S.P.hi i 0 _ ≤ _
        have hw_eq : ∀ a' b', weakL2Raw (N : ℝ) S.P.lo S.P.hi a' b' (wtdFn S.P (fullGalSynth N K i U)) =
            weakL2Raw (N : ℝ) S.P.lo S.P.hi a' b' (fullGalSynth N K i Uw) := fun a' b' => by
          unfold weakL2Raw
          refine iSup_congr fun ψ => congrArg ENNReal.ofReal (congrArg abs (integral_congr_ae ?_))
          filter_upwards [hae] with q hq; rw [hq]
        have h2 : hmSqRaw (N : ℝ) S.P.lo S.P.hi i 0 (fullGalSynth N K i Uw) ≤ _ := hUw_hm.2
        unfold hmSqRaw at h2 ⊢; simp_rw [hw_eq]; exact h2
      have hres := hRv (Bhat := rf.Bhat s) hN hN1
        (hk_ok_of (by rw [hdmax_eq]; exact (le_max_right _ _).trans (le_max_left _ _)))
        hlamf_rng hlam_rng hZ_eq hZ₁ hZ₁_cm hZ₂_per hZ₂_cm hΦ_per hΦ_cm hδ₁_nn hδ₂_nn hbΦ_nn
        (hδ_sum.trans (by rw [hεmin_eq]; exact (min_le_left _ _).trans (min_le_right _ _)))
        hvw_per hvw_cd1 (Real.sqrt_nonneg _) (by omega) hvw_hm0
      have hC_le : C_Rv * (δ₁ + rem) ≤ C_rf * lv.L ^ (-22 : ℝ) := by
        have hCRv_le : C_Rv * K_tot ≤ C_rf := by
          rw [hCrf_eq]
          have : 0 ≤ (C_dec + C_R01 + C_R02) * K_tot + C_sob2 := by positivity
          exact (show C_Rv * K_tot ≤ (C_dec + C_Rv + C_R01 + C_R02) * K_tot + C_sob2 by linarith).trans
            ((le_max_left _ _).trans (le_max_right _ _))
        calc C_Rv * (δ₁ + rem) ≤ C_Rv * (K_tot * lv.L ^ (-22 : ℝ)) := mul_le_mul_of_nonneg_left hδ₁_rem_le hC_Rv.le
          _ = (C_Rv * K_tot) * lv.L ^ (-22 : ℝ) := by ring
          _ ≤ C_rf * lv.L ^ (-22 : ℝ) := mul_le_mul_of_nonneg_right hCRv_le (by positivity)
      have heq_fn : wtdFn S.P (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K i U)) =
          RvOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (wtdFn S.P (fullGalSynth N K i U)) :=
        funext fun p => wtdFn_R0Op_eq_RvOp_rec ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) _ p
      rw [heq_fn]
      have hrem_nn : 0 ≤ rem := by
        dsimp only [rem, dInv]
        cases hk_eq : rf.k with
        | none => positivity
        | some d =>
          have hd_pos : 0 < d := lt_of_lt_of_le (pow_pos hLpos 28) (by have hk := hOK.kind; rwa [hk_eq] at hk)
          positivity
      refine ⟨hres.1, hres.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg hC_Rv.le (add_nonneg hδ₁_nn hrem_nn)) (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_right hC_le (Real.sqrt_nonneg _)) 2
    have hR0_hm : ∀ j ≤ i,
        HmLeJ (N : ℝ) S.P i j
          (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K i U))
          (C_rf * lv.L ^ (-22 : ℝ) * √(fullGalHmJSq hlo hlt N K i i j U)) := by
      intro j hj
      have hU_hmj : HmLeJ (N : ℝ) S.P i j (fullGalSynth N K i U) (√(fullGalHmJSq hlo hlt N K i i j U)) :=
        (fullGalHmJSq_iff_hmLeJ hP hN hi1 le_rfl U (Real.sqrt_nonneg _)).2
          (by rw [Real.sq_sqrt (fullGalHmJSq_nonneg hlo hlt N K i i j U)])
      have hrem_nn : 0 ≤ rem := by
        dsimp only [rem, dInv]
        cases hk_eq : rf.k with
        | none => positivity
        | some d =>
          have hd_pos : 0 < d := lt_of_lt_of_le (pow_pos hLpos 28) (by have hk := hOK.kind; rwa [hk_eq] at hk)
          positivity
      rcases hi with rfl | rfl
      · have hZ₁_cm' : CmLe S.P (m - 1 + 2) (Z₁ s) δ₁ :=
          ⟨hZ₁_cm.1.of_le (Nat.cast_le.2 (by omega)), fun d hd p hp => hZ₁_cm.2 d (by omega) p hp⟩
        have hZ₂_cm' : CmLe S.P (m - 1 + 2) (Z₂ s) δ₂ :=
          ⟨hZ₂_cm.1.of_le (Nat.cast_le.2 (by omega)), fun d hd p hp => hZ₂_cm.2 d (by omega) p hp⟩
        have hΦ_cm' : FieldCmLe (m - 1 + 2) (rf.Φ s) bΦ :=
          ⟨hΦ_cm.1.of_le (Nat.cast_le.2 (by omega)), fun d hd p => hΦ_cm.2 d (by omega) p⟩
        have hres := hR01 (Bhat := rf.Bhat s) hN hN1
          (hk_ok_of (by rw [hdmax_eq]; exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)))
          hlamf_rng hlam_rng hZ_eq hZ₁ hZ₁_cm' hZ₂_per hZ₂_cm' hΦ_per hΦ_cm' hδ₁_nn hδ₂_nn hbΦ_nn
          (hδ_sum.trans (by rw [hεmin_eq]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
          (fullGalSynth_perX hN U) hU_cd_im1 (Real.sqrt_nonneg _) hj hU_hmj
        have hC_le : C_R01 * (δ₁ + rem) ≤ C_rf * lv.L ^ (-22 : ℝ) := by
          have hCR_le : C_R01 * K_tot ≤ C_rf := by
            rw [hCrf_eq]
            have : 0 ≤ (C_dec + C_Rv + C_R02) * K_tot + C_sob2 := by positivity
            exact (show C_R01 * K_tot ≤ (C_dec + C_Rv + C_R01 + C_R02) * K_tot + C_sob2 by linarith).trans
              ((le_max_left _ _).trans (le_max_right _ _))
          calc C_R01 * (δ₁ + rem) ≤ C_R01 * (K_tot * lv.L ^ (-22 : ℝ)) := mul_le_mul_of_nonneg_left hδ₁_rem_le hC_R01.le
            _ = (C_R01 * K_tot) * lv.L ^ (-22 : ℝ) := by ring
            _ ≤ C_rf * lv.L ^ (-22 : ℝ) := mul_le_mul_of_nonneg_right hCR_le (by positivity)
        exact ⟨hres.1, hres.2.trans (ENNReal.ofReal_le_ofReal
          (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hC_R01.le (add_nonneg hδ₁_nn hrem_nn)) (Real.sqrt_nonneg _))
            (mul_le_mul_of_nonneg_right hC_le (Real.sqrt_nonneg _)) 2))⟩
      · have hres := hR02 (Bhat := rf.Bhat s) hN hN1
          (hk_ok_of (by rw [hdmax_eq]; exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)))
          hlamf_rng hlam_rng hZ_eq hZ₁ hZ₁_cm hZ₂_per hZ₂_cm hΦ_per hΦ_cm hδ₁_nn hδ₂_nn hbΦ_nn
          (hδ_sum.trans (by rw [hεmin_eq]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
          (fullGalSynth_perX hN U) hU_cd_im1 (Real.sqrt_nonneg _) hj hU_hmj
        have hC_le : C_R02 * (δ₁ + rem) ≤ C_rf * lv.L ^ (-22 : ℝ) := by
          have hCR_le : C_R02 * K_tot ≤ C_rf := by
            rw [hCrf_eq]
            have : 0 ≤ (C_dec + C_Rv + C_R01) * K_tot + C_sob2 := by positivity
            exact (show C_R02 * K_tot ≤ (C_dec + C_Rv + C_R01 + C_R02) * K_tot + C_sob2 by linarith).trans
              ((le_max_left _ _).trans (le_max_right _ _))
          calc C_R02 * (δ₁ + rem) ≤ C_R02 * (K_tot * lv.L ^ (-22 : ℝ)) := mul_le_mul_of_nonneg_left hδ₁_rem_le hC_R02.le
            _ = (C_R02 * K_tot) * lv.L ^ (-22 : ℝ) := by ring
            _ ≤ C_rf * lv.L ^ (-22 : ℝ) := mul_le_mul_of_nonneg_right hCR_le (by positivity)
        exact ⟨hres.1, hres.2.trans (ENNReal.ofReal_le_ofReal
          (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hC_R02.le (add_nonneg hδ₁_nn hrem_nn)) (Real.sqrt_nonneg _))
            (mul_le_mul_of_nonneg_right hC_le (Real.sqrt_nonneg _)) 2))⟩
    exact ⟨hAZ_diff, hf_diff, hR0_c, hRv_hm, hR0_hm⟩

/-! ### Section 3: Horizontal weighted energy estimate `(e:vhigh)` (`galerkin_vhigh_bound`) -/

/-- Helper: `fullGalWtdDxSq` splits into low modes (`≤ 3N/2`, controlled by `(3/2)^{2a} * L2_wtd`)
plus `π * N * ‖fullGalToModeVec (bandHFinset N K) (fullGalDxPowCLM a U)‖^2`. -/
private lemma fullGalWtdDxSq_split_low_high {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (a : ℕ) (U : FullGalH P.lo P.hi K r) :
    fullGalWtdDxSq hP N K r a U ≤
      (3 / 2 : ℝ) ^ (2 * a) * fullGalWtdDxSq hP N K r 0 U +
        π * (N : ℝ) * ‖fullGalToModeVec hP K r (bandHFinset N K) (bandHFinset_subset_Icc N K)
          (fullGalDxPowCLM N K r a U)‖ ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hpiN_nn : 0 ≤ π * (N : ℝ) := by positivity
  set H := bandHFinset N K
  have hH_sub := bandHFinset_subset_Icc N K
  have hnorm_H : ‖fullGalToModeVec hP K r H hH_sub (fullGalDxPowCLM N K r a U)‖ ^ 2 =
      ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
        if n.1 ∈ H then ((n.1 : ℝ) / (N : ℝ)) ^ (2 * a) *
          (‖wtdH1DCLM hP r (U.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP r (U.2 n).2‖ ^ 2) else 0 := by
    let F : ℕ → ℝ := fun n =>
      if h : n ∈ Finset.Icc 1 K then
        ((n : ℝ) / (N : ℝ)) ^ (2 * a) * (‖wtdH1DCLM hP r (U.2 ⟨n, h⟩).1‖ ^ 2 + ‖wtdH1DCLM hP r (U.2 ⟨n, h⟩).2‖ ^ 2)
      else 0
    have h1 : ‖fullGalToModeVec hP K r H hH_sub (fullGalDxPowCLM N K r a U)‖ ^ 2 = ∑ n ∈ H, if n ∈ H then F n else 0 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.univ_eq_attach, ← Finset.sum_attach H]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [ite_eq_left n.2, WithLp.prod_norm_sq_eq_of_L2]
      dsimp only [F]; rw [dite_eq_left (hH_sub n.2)]
      exact fullGalDxPowCLM_mode_wtd_norm_sq hP N K r a U ⟨n.1, hH_sub n.2⟩
    have h2 : (∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
          if n.1 ∈ H then ((n.1 : ℝ) / (N : ℝ)) ^ (2 * a) *
            (‖wtdH1DCLM hP r (U.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP r (U.2 n).2‖ ^ 2) else 0) =
        ∑ n ∈ Finset.Icc 1 K, if n ∈ H then F n else 0 := by
      rw [Finset.univ_eq_attach, ← Finset.sum_attach (Finset.Icc 1 K)]
      refine Finset.sum_congr rfl fun n _ => by
        by_cases h : n.1 ∈ H
        · rw [ite_eq_left h, ite_eq_left h]; dsimp only [F]; rw [dite_eq_left n.2]
        · rw [ite_eq_right h, ite_eq_right h]
    rw [h1, h2]
    exact Finset.sum_subset hH_sub fun n _ hnot => ite_eq_right hnot
  rw [hnorm_H]
  unfold fullGalWtdDxSq
  simp only [mul_zero, pow_zero, one_mul, ↓reduceIte]
  have hpow_ge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (2 * a) := one_le_pow₀ (by norm_num)
  have h0_le : (if a = 0 then 2 * π * (N : ℝ) * ‖wtdH1DCLM hP r U.1‖ ^ 2 else 0) ≤
      (3 / 2 : ℝ) ^ (2 * a) * (2 * π * (N : ℝ) * ‖wtdH1DCLM hP r U.1‖ ^ 2) := by
    split_ifs
    · have : 0 ≤ 2 * π * (N : ℝ) * ‖wtdH1DCLM hP r U.1‖ ^ 2 := by positivity
      nlinarith
    · positivity
  have hsum_le : ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
        ((n.1 : ℝ) / (N : ℝ)) ^ (2 * a) * (‖wtdH1DCLM hP r (U.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP r (U.2 n).2‖ ^ 2) ≤
      (3 / 2 : ℝ) ^ (2 * a) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
        (‖wtdH1DCLM hP r (U.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP r (U.2 n).2‖ ^ 2) +
      ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
        if n.1 ∈ H then ((n.1 : ℝ) / (N : ℝ)) ^ (2 * a) *
          (‖wtdH1DCLM hP r (U.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP r (U.2 n).2‖ ^ 2) else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ => ?_
    by_cases hnH : n.1 ∈ H
    · rw [ite_eq_left hnH]
      have : 0 ≤ (3 / 2 : ℝ) ^ (2 * a) * (‖wtdH1DCLM hP r (U.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP r (U.2 n).2‖ ^ 2) := by positivity
      linarith
    · rw [ite_eq_right hnH, add_zero]
      have hle_32 : (n.1 : ℝ) / (N : ℝ) ≤ 3 / 2 := by
        have hnotgt : ¬ (3 * N < 2 * n.1) := fun hgt => hnH (Finset.mem_filter.2 ⟨n.2, hgt⟩)
        have h2n : 2 * n.1 ≤ 3 * N := by omega
        rw [div_le_iff₀ hNpos]
        have h2nR : (2 : ℝ) * (n.1 : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast h2n
        linarith
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle_32 _) (by positivity)
  have hpi_sum := mul_le_mul_of_nonneg_left hsum_le hpiN_nn
  linarith

private lemma sqrt_add_le_rec {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x + y) ≤ √x + √y := by
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]

private lemma hmLe_add_fg {N : ℝ} {P : Profile} (hP : P.IsStrip) {m : ℕ}
    {f g : ℝ × ℝ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : HmLe N P m f A) (hg : HmLe N P m g B) :
    HmLe N P m (fun q => f q + g q) (((m + 1 : ℕ) : ℝ) * (A + B)) := by
  have hcyl : cylMeasure N P = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
    unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; rfl
  have hfi : IntegrableOn f (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) volume := by
    rw [IntegrableOn, ← hcyl]; exact hf.1
  have hgi : IntegrableOn g (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) volume := by
    rw [IntegrableOn, ← hcyl]; exact hg.1
  exact hmLeRaw_add hP.lo_pos hA hB hfi hgi hf hg

/-- Helper: pointwise-in-`τ` decomposition of the `a`-th horizontal derivative of `rem τ`
on `bandHFinset N K` into `G_self` (controlled by `high_self_transport_inner_le`) plus
`G_ext` (controlled in `L²` via `modeVecH_sub_norm_le_L2` + smooth/rough commutators + `RvOp` + `F`). -/
private lemma vhigh_mode_split_at (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N K i : ℕ} (hN : 1 ≤ N) (hi2 : 2 ≤ i) {lv : Level} {lamf : ℝ} {rf : LateRefData}
    {ε C_rf C_cr C_U C_nl Mφ : ℝ} (hLpos : 0 < lv.L) (hlamf : 0 < lamf)
    (hε : 0 ≤ ε) (hCrf : 1 ≤ C_rf) (_hCcr : 0 < C_cr) (_hCU : 0 < C_U) (_hCnl : 0 < C_nl) (hMφ : 0 < Mφ)
    (hφ_bd : ∀ y ∈ S.P.E, |S.P.φ y| ≤ Mφ)
    (hSelf : ∀ {N' K' r' : ℕ} (hN' : 1 ≤ N'), 2 ≤ r' → ∀ {lamf' : ℝ} (hlamf' : 0 < lamf')
        {c_tr : ℝ × ℝ → ℝ} {M_c Ag : ℝ}, 0 ≤ M_c → 0 ≤ Ag →
        PerX (N' : ℝ) c_tr → ContDiffOn ℝ (1 : ℕ) c_tr (univ ×ˢ S.P.E) →
        (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → |c_tr p| ≤ M_c ∧ |dxFn c_tr p| ≤ M_c) →
        ∀ (U_H : FullGalH S.P.lo S.P.hi K' r'),
        (U_H.1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K'}, n.1 ∉ bandHFinset N' K' → U_H.2 n = 0) →
        HmLe (N' : ℝ) S.P r' (fun p => -c_tr p * dxFn (fullGalSynth N' K' r' U_H) p) Ag →
        |⟪fullGalToModeVec hS.strip K' r' (bandHFinset N' K') (bandHFinset_subset_Icc N' K')
            (fullGalProj S.P.lo S.P.hi N' K' r' (fun p => -c_tr p * dxFn (fullGalSynth N' K' r' U_H) p)),
          bandCoercOpH hS (K := K') hN' hlamf'
            (fullGalToModeVec hS.strip K' r' (bandHFinset N' K') (bandHFinset_subset_Icc N' K') U_H)⟫| ≤
          (C_U + C_nl / lamf') * M_c *
            ‖fullGalToModeVec hS.strip K' r' (bandHFinset N' K') (bandHFinset_subset_Icc N' K') U_H‖ ^ 2)
    (hMulHm : ∃ C_hm > 0, ∀ (N' : ℕ), 1 ≤ N' → ∀ (g f : ℝ × ℝ → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
        PerXRaw (N' : ℝ) g → ContinuousOn g (univ ×ˢ symE S.P.lo S.P.hi) → HmLeRaw (N' : ℝ) S.P.lo S.P.hi i g A →
        PerXRaw (N' : ℝ) f → ContinuousOn f (univ ×ˢ symE S.P.lo S.P.hi) → HmLeRaw (N' : ℝ) S.P.lo S.P.hi i f B →
        HmLeRaw (N' : ℝ) S.P.lo S.P.hi i (fun q => g q * f q) (C_hm * A * B))
    {s : ℝ} {c_sm_Zs : ℝ × ℝ → ℝ}
    (hc_eq : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) p = c_sm_Zs p)
    (hc_per : PerX (N : ℝ) c_sm_Zs)
    (hc_cm : CmLe S.P i c_sm_Zs (C_rf * lv.L ^ (-22 : ℝ)))
    (hctot_per : PerX (N : ℝ) (fun p => c_sm_Zs p + rf.cr s p))
    (hctot_cm2 : CmLe S.P 2 (fun p => c_sm_Zs p + rf.cr s p) (C_rf * lv.L ^ (-22 : ℝ)))
    (hcr_gr : HmGraph (N : ℝ) S.P i (rf.cr s) ε)
    (U : FullGalH S.P.lo S.P.hi K i)
    (hR0_c : ContinuousOn (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K i U)) (univ ×ˢ S.P.E))
    (hRv_hm : HmLeJ (N : ℝ) S.P i 0
      (wtdFn S.P (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K i U)))
      (C_rf * lv.L ^ (-22 : ℝ) * √(fullGalWtdHorizSq hS.strip N K i i U)))
    {A_r0 : ℝ} (hAr0 : 0 ≤ A_r0)
    (hR0_hm : HmLe (N : ℝ) S.P i (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K i U)) A_r0)
    {Fs : ℝ × ℝ → ℝ} {A_F : ℝ} (hAF : 0 ≤ A_F)
    (hFs_c : ContinuousOn Fs (univ ×ˢ S.P.E)) (hFs_hm : HmLe (N : ℝ) S.P i Fs A_F)
    (a : ℕ) (ha : a ≤ i)
    (hRough : ∃ (W : Lp ℝ 2 (cylMeas (N : ℝ) S.P.lo S.P.hi))
      (htop : MemLp (fun q => -rf.cr s q * wtdFn S.P (fullGalWFun N K i U (a + 1) 0) q) 2 (cylMeas (N : ℝ) S.P.lo S.P.hi)),
      HasWeakDxy (N : ℝ) S.P.lo S.P.hi a 0 (fun q => -rf.cr s q * wtdFn S.P (fullGalWFun N K i U 1 0) q) W ∧
      ‖W - htop.toLp (fun q => -rf.cr s q * wtdFn S.P (fullGalWFun N K i U (a + 1) 0) q)‖ ≤
        C_cr * ε * √(fullGalHmJSq hS.strip.lo_pos hS.strip.lo_lt_hi N K i i i U)) :
    let H := bandHFinset N K
    let hH := bandHFinset_subset_Icc N K
    let f := fullGalSynth N K i U
    let rem : ℝ × ℝ → ℝ := fun p =>
      -(cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) p + rf.cr s p) * dxFn f p +
        R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) f p + Fs p
    ∃ (Gs Ge : ModeVec S.P H),
      fullGalToModeVec hS.strip K i H hH (fullGalDxPowCLM N K i a (fullGalProj S.P.lo S.P.hi N K i rem)) = Gs + Ge ∧
      |⟪Gs, bandCoercOpH hS (K := K) hN hlamf
          (fullGalToModeVec hS.strip K i H hH (fullGalDxPowCLM N K i a U))⟫| ≤
        (C_U + C_nl / lamf) * (C_rf * lv.L ^ (-22 : ℝ)) *
          ‖fullGalToModeVec hS.strip K i H hH (fullGalDxPowCLM N K i a U)‖ ^ 2 ∧
      √(π * (N : ℝ)) * ‖Ge‖ ≤
        ((3 / 2 : ℝ) * C_rf + (2 : ℝ) ^ i * C_rf + C_rf) * lv.L ^ (-22 : ℝ) *
          √(fullGalWtdHorizSq hS.strip N K i i U) +
        C_cr * ε * √(fullGalHmJSq hS.strip.lo_pos hS.strip.lo_lt_hi N K i i i U) +
        Mφ * A_F := by
  intro H hH f rem
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hi1 : 1 ≤ i := by omega
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have : IsFiniteMeasure (cylMeas (N : ℝ) S.P.lo S.P.hi) := isFiniteMeasure_cylMeas_rec hN hlo
  let c_tot : ℝ × ℝ → ℝ := fun p => c_sm_Zs p + rf.cr s p
  set M_c : ℝ := C_rf * lv.L ^ (-22 : ℝ)
  have hMc_nn : 0 ≤ M_c := by positivity
  -- Pointwise `|c_tot| ≤ M_c` and `|dxFn c_tot| ≤ M_c` from `CmLe 2 c_tot M_c`
  have hctot_cd1 : ContDiffOn ℝ (1 : ℕ) c_tot (univ ×ˢ S.P.E) :=
    hctot_cm2.1.of_le (Nat.cast_le.2 (by omega))
  obtain ⟨cx, _, hcx_d, hcx_bd⟩ := hasDerivAt_x_of_cmLe1 hP
    ⟨hctot_cd1, fun d hd p hp => hctot_cm2.2 d (by omega) p hp⟩
  have hctot_bd : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → |c_tot p| ≤ M_c ∧ |dxFn c_tot p| ≤ M_c := fun p hp => by
    constructor
    · have h0 := hctot_cm2.2 0 (by omega) p ⟨trivial, hp⟩
      rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h0
    · have hdx : dxFn c_tot p = cx p := (hcx_d p.2 hp p.1).deriv
      rw [hdx]; exact hcx_bd p ⟨trivial, hp⟩
  -- Split `U_a := dxPow a U` into `U_aH` (high band `H`) and `U_aL := U_a - U_aH` (low modes `≤ 3N/2`)
  let U_a := fullGalDxPowCLM N K i a U
  let U_aH := fullGalBandRestrict H U_a
  let U_aL := U_a - U_aH
  have hUaH_supp : U_aH.1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ H → U_aH.2 n = 0 :=
    ⟨rfl, fun n hn => by dsimp only [U_aH]; unfold fullGalBandRestrict; simp [hn]⟩
  have hUaH_vec : fullGalToModeVec hP K i H hH U_aH = fullGalToModeVec hP K i H hH U_a := by
    apply WithLp.ofLp_injective; funext n
    apply WithLp.ofLp_injective; apply Prod.ext
    · change wtdH1DCLM hP i ((fullGalBandRestrict H U_a).2 ⟨n.1, hH n.2⟩).1 = _
      simp only [fullGalBandRestrict, n.2, ↓reduceIte]; rfl
    · change wtdH1DCLM hP i ((fullGalBandRestrict H U_a).2 ⟨n.1, hH n.2⟩).2 = _
      simp only [fullGalBandRestrict, n.2, ↓reduceIte]; rfl
  let g_self : ℝ × ℝ → ℝ := fun p => -c_tot p * dxFn (fullGalSynth N K i U_aH) p
  -- Establish `HmLe i` for `g_self` and `rem` (qualitative, `K`-dependent bound is fine for `high_self_transport_inner_le` and `modeVecH_sub_norm_le_L2`!)
  obtain ⟨C_hm, hChm_pos, hMul⟩ := hMulHm
  have hdx_eq_all : ∀ (V : FullGalH S.P.lo S.P.hi K i) (p : ℝ × ℝ), p.2 ∈ S.P.E →
      dxFn (fullGalSynth N K i V) p = fullGalSynth N K i (fullGalDxCLM N K i V) p := fun V p hp =>
    dxFn_fullGalSynth hlo hi1 V hp
  have hhm_mul_ctot : ∀ (V : FullGalH S.P.lo S.P.hi K i),
      ContinuousOn (fun p => -c_tot p * dxFn (fullGalSynth N K i V) p) (univ ×ˢ S.P.E) ∧
      ∃ A_g : ℝ, 0 ≤ A_g ∧ HmLe (N : ℝ) S.P i (fun p => -c_tot p * dxFn (fullGalSynth N K i V) p) A_g := by
    intro V
    let V1 := fullGalDxCLM N K i V
    set A_V1 : ℝ := √(fullGalHmJSq hlo hlt N K i i i V1)
    have hAV1_nn : 0 ≤ A_V1 := Real.sqrt_nonneg _
    have hV1_hm : HmLe (N : ℝ) S.P i (fullGalSynth N K i V1) A_V1 :=
      (fullGalHmJSq_iff_hmLeJ hP hN hi1 le_rfl V1 hAV1_nn).2
        (by rw [Real.sq_sqrt (fullGalHmJSq_nonneg hlo hlt N K i i i V1)])
    have hV1_c : ContinuousOn (fullGalSynth N K i V1) (univ ×ˢ S.P.E) := fullGalSynth_continuousOn hP hi1 V1
    have hV1_int : IntegrableOn (fullGalSynth N K i V1) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume :=
      ((hV1_c.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE (hi := S.P.hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    have hcsm_neg_cm : CmLe S.P i (fun p => -c_sm_Zs p) M_c := by
      have h1 := cmLe_const_mul hP (-1 : ℝ) hc_cm
      exact cmLe_mono (cmLe_congr (fun p _ => by simp) h1) (by rw [abs_neg, abs_one, one_mul])
    have h1_hm : HmLe (N : ℝ) S.P i (fun p => -c_sm_Zs p * fullGalSynth N K i V1 p)
        (((i + 1 : ℕ) : ℝ) * (2 : ℝ) ^ i * M_c * A_V1) :=
      hmLeRaw_mul_cm hN1 hlo hlt hMc_nn hAV1_nn (fun p => by rw [hc_per p])
        hcsm_neg_cm.1 hcsm_neg_cm.2 hV1_int hV1_hm
    have hcr_neg_hm : HmLe (N : ℝ) S.P i (fun p => -rf.cr s p) ε := by
      have h := hmLeRaw_smul (-1 : ℝ) hε hcr_gr.bound
      have h' : HmLeRaw (N : ℝ) S.P.lo S.P.hi i (fun p => -rf.cr s p) ε := by
        simpa only [abs_neg, abs_one, one_mul, neg_one_mul] using h
      exact h'
    have h2_hm : HmLe (N : ℝ) S.P i (fun p => -rf.cr s p * fullGalSynth N K i V1 p) (C_hm * ε * A_V1) :=
      hMul N hN _ _ ε A_V1 hε hAV1_nn (fun p => by rw [hcr_gr.per p])
        hcr_gr.c1.continuousOn.neg hcr_neg_hm (fullGalSynth_perX hN V1) hV1_c hV1_hm
    have hsum_hm := hmLe_add_fg hP (by positivity) (by positivity) h1_hm h2_hm
    have hcongr_pt : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        (-c_sm_Zs p * fullGalSynth N K i V1 p + -rf.cr s p * fullGalSynth N K i V1 p) =
          -c_tot p * dxFn (fullGalSynth N K i V) p := fun p hp => by
      dsimp only [c_tot]; rw [hdx_eq_all V p hp]; ring
    have hc_prod : ContinuousOn (fun p => -c_tot p * dxFn (fullGalSynth N K i V) p) (univ ×ˢ S.P.E) :=
      ((hctot_cd1.continuousOn.neg).mul hV1_c).congr fun p hp => by
        simp only [Pi.mul_apply, Pi.neg_apply, hdx_eq_all V p hp.2]; rfl
    refine ⟨hc_prod, ((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) * (2 : ℝ) ^ i * M_c * A_V1 + C_hm * ε * A_V1), by positivity, ?_⟩
    have hcyl : cylMeas (N : ℝ) S.P.lo S.P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
      rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
    have hae : (fun p => -c_sm_Zs p * fullGalSynth N K i V1 p + -rf.cr s p * fullGalSynth N K i V1 p) =ᵐ[cylMeas (N : ℝ) S.P.lo S.P.hi]
        fun p => -c_tot p * dxFn (fullGalSynth N K i V) p := by
      rw [hcyl]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with p hp
      exact hcongr_pt p hp.2
    refine ⟨hsum_hm.1.congr hae, ?_⟩
    change hmSqRaw (N : ℝ) S.P.lo S.P.hi i i _ ≤ _
    have hwk : ∀ a' b', weakL2Raw (N : ℝ) S.P.lo S.P.hi a' b' (fun p => -c_tot p * dxFn (fullGalSynth N K i V) p) =
        weakL2Raw (N : ℝ) S.P.lo S.P.hi a' b' (fun p => -c_sm_Zs p * fullGalSynth N K i V1 p + -rf.cr s p * fullGalSynth N K i V1 p) :=
      fun a' b' => by
        unfold weakL2Raw
        refine iSup_congr fun ψ => congrArg ENNReal.ofReal (congrArg abs (integral_congr_ae ?_))
        filter_upwards [hae] with q hq; rw [hq]
    have h2 : hmSqRaw (N : ℝ) S.P.lo S.P.hi i i _ ≤ _ := hsum_hm.2
    unfold hmSqRaw at h2 ⊢; simp_rw [hwk]; exact h2
  obtain ⟨hself_c, A_self, hAself_nn, hself_hm⟩ := hhm_mul_ctot U_aH
  obtain ⟨htr_c, A_tr, hAtr_nn, htr_hm⟩ := hhm_mul_ctot U
  have hrem_eq_tot : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      rem p = -c_tot p * dxFn f p + R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) f p + Fs p := fun p hp => by
    dsimp only [rem, c_tot, f]; rw [hc_eq p hp]
  have hrem_c : ContinuousOn rem (univ ×ˢ S.P.E) :=
    ((htr_c.add hR0_c).add hFs_c).congr fun p hp => hrem_eq_tot p hp.2
  have hrem_hm : HmLe (N : ℝ) S.P i rem (((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) * (A_tr + A_r0) + A_F)) := by
    have h1 := hmLe_add_fg hP (by positivity) hAF (hmLe_add_fg hP hAtr_nn hAr0 htr_hm hR0_hm) hFs_hm
    have hcyl : cylMeas (N : ℝ) S.P.lo S.P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
      rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
    have hae : (fun p => (-c_tot p * dxFn f p + R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) f p) + Fs p)
        =ᵐ[cylMeas (N : ℝ) S.P.lo S.P.hi] rem := by
      rw [hcyl]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with p hp
      exact (hrem_eq_tot p hp.2).symm
    refine ⟨h1.1.congr hae, ?_⟩
    change hmSqRaw (N : ℝ) S.P.lo S.P.hi i i _ ≤ _
    have hwk : ∀ a' b', weakL2Raw (N : ℝ) S.P.lo S.P.hi a' b' rem =
        weakL2Raw (N : ℝ) S.P.lo S.P.hi a' b'
          (fun p => (-c_tot p * dxFn f p + R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) f p) + Fs p) :=
      fun a' b' => by
        unfold weakL2Raw
        refine iSup_congr fun ψ => congrArg ENNReal.ofReal (congrArg abs (integral_congr_ae ?_))
        filter_upwards [hae] with q hq; rw [hq]
    have h2 : hmSqRaw (N : ℝ) S.P.lo S.P.hi i i _ ≤ _ := h1.2
    unfold hmSqRaw at h2 ⊢; simp_rw [hwk]; exact h2
  -- Define `Gs` and `Ge`:
  let Gs : ModeVec S.P H := fullGalToModeVec hP K i H hH (fullGalProj S.P.lo S.P.hi N K i g_self)
  let Ge : ModeVec S.P H :=
    fullGalToModeVec hP K i H hH (fullGalDxPowCLM N K i a (fullGalProj S.P.lo S.P.hi N K i rem)) - Gs
  refine ⟨Gs, Ge, by dsimp only [Ge]; abel, ?_, ?_⟩
  · -- Self-transport bound via `high_self_transport_inner_le`!
    rw [← hUaH_vec]
    exact hSelf hN hi2 hlamf hMc_nn hAself_nn hctot_per hctot_cd1 hctot_bd U_aH hUaH_supp hself_hm
  · -- External remainder bound via `modeVecH_sub_norm_le_L2`!
    -- Build weak `(a, 0)` derivative `W₁` of `wtdFn (rem)` as sum of 4 pieces:
    obtain ⟨W_sm, htop_sm, hWsm_w, hWsm_bd⟩ := smooth_comm_wtd_horiz_le hP hN hi1 le_rfl hMc_nn hc_per hc_cm U a ha
    obtain ⟨W_cr, htop_cr, hWcr_w, hWcr_bd⟩ := hRough
    have hRv_int : IntegrableOn (wtdFn S.P (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) f))
        (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume := by
      have hcyl : cylMeas (N : ℝ) S.P.lo S.P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
        rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
      have h1 := hRv_hm.1; rw [show cylMeasure (N : ℝ) S.P = cylMeas (N : ℝ) S.P.lo S.P.hi from rfl, hcyl] at h1
      exact h1
    have hRv_wk : weakL2Raw (N : ℝ) S.P.lo S.P.hi a 0
        (wtdFn S.P (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) f)) ≤
        ENNReal.ofReal (M_c * √(fullGalWtdHorizSq hP N K i i U)) := by
      have hsq : weakL2Raw (N : ℝ) S.P.lo S.P.hi a 0
          (wtdFn S.P (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) f)) ^ 2 ≤
          ENNReal.ofReal ((M_c * √(fullGalWtdHorizSq hP N K i i U)) ^ 2) := by
        have h1 : hmSqRaw (N : ℝ) S.P.lo S.P.hi i 0 _ ≤ _ := hRv_hm.2
        refine le_trans ?_ h1
        unfold hmSqRaw
        have ha_mem : a ∈ Finset.range (i + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le ha)
        have h0_mem : 0 ∈ Finset.range (min 0 (i - a) + 1) := Finset.mem_range.2 (by omega)
        exact le_trans
          (Finset.single_le_sum (f := fun b => weakL2Raw (N : ℝ) S.P.lo S.P.hi a b
            (wtdFn S.P (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) f)) ^ 2)
            (fun _ _ => bot_le) h0_mem)
          (Finset.single_le_sum (f := fun a' => ∑ b ∈ Finset.range (min 0 (i - a') + 1),
            weakL2Raw (N : ℝ) S.P.lo S.P.hi a' b
              (wtdFn S.P (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) f)) ^ 2)
            (fun _ _ => bot_le) ha_mem)
      rw [ENNReal.ofReal_pow (by positivity)] at hsq
      by_contra hlt'
      have hgt : ENNReal.ofReal (M_c * √(fullGalWtdHorizSq hP N K i i U)) <
          weakL2Raw (N : ℝ) S.P.lo S.P.hi a 0 (wtdFn S.P (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) f)) :=
        lt_of_not_ge hlt'
      have hlt2 := ENNReal.pow_lt_pow_left two_ne_zero hgt
      exact not_lt_of_ge hsq hlt2
    obtain ⟨W_Rv, hWRv_n, hWRv_w⟩ := exists_hasWeakDxy_of_weakL2Raw hlo (by positivity) hRv_int hRv_wk
    -- Weak `(a, 0)` derivative `W_F` of `wtdFn Fs` with `‖W_F‖ ≤ Mφ * A_F`:
    have hFs_int : IntegrableOn Fs (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume :=
      ((hFs_c.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE (hi := S.P.hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    obtain ⟨W_F0, hWF0_n, hWF0_w⟩ := exists_hasWeakDxy_of_weakL2Raw hlo hAF hFs_int
      (weakL2Raw_le_of_hmLeRaw hAF (by omega : a + 0 ≤ i) hFs_hm)
    have hwF_lp : MemLp (fun q => Real.sign q.2 * S.P.φ q.2 * (W_F0 : ℝ × ℝ → ℝ) q) 2 (cylMeas (N : ℝ) S.P.lo S.P.hi) := by
      have hcyl : cylMeas (N : ℝ) S.P.lo S.P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
        rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
      have hae_cyl : ∀ᵐ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi), q.2 ∈ S.P.E := by
        rw [hcyl]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq; exact hq.2
      refine MemLp.mono' ((Lp.memLp W_F0).norm.const_mul Mφ)
        ((((sign_mul_phi_contDiff hP).continuous.comp continuous_snd).aestronglyMeasurable).mul (Lp.aestronglyMeasurable W_F0)) ?_
      filter_upwards [hae_cyl] with q hq
      simp only [Real.norm_eq_abs, abs_mul]
      have hs1 : |Real.sign q.2| ≤ 1 := by
        rcases lt_trichotomy q.2 0 with h | h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
      have hφ1 : |S.P.φ q.2| ≤ Mφ := hφ_bd q.2 hq
      calc |Real.sign q.2| * |S.P.φ q.2| * |(W_F0 : ℝ × ℝ → ℝ) q|
          ≤ 1 * Mφ * |(W_F0 : ℝ × ℝ → ℝ) q| :=
            mul_le_mul_of_nonneg_right (mul_le_mul hs1 hφ1 (abs_nonneg _) zero_le_one) (abs_nonneg _)
        _ = Mφ * |(W_F0 : ℝ × ℝ → ℝ) q| := by ring
    let W_F := hwF_lp.toLp (fun q => Real.sign q.2 * S.P.φ q.2 * (W_F0 : ℝ × ℝ → ℝ) q)
    have hWF_w : HasWeakDxy (N : ℝ) S.P.lo S.P.hi a 0 (wtdFn S.P Fs) W_F := by
      intro ψ hψ
      have hψ_w : IsCylTest (N : ℝ) S.P.lo S.P.hi (fun q => Real.sign q.2 * S.P.φ q.2 * ψ q) := by
        refine ⟨((sign_mul_phi_contDiff hP).comp contDiff_snd).mul hψ.1,
          fun p => by dsimp only; rw [hψ.2.1 p], ?_⟩
        obtain ⟨δ, hδ, hvan⟩ := hψ.2.2
        exact ⟨δ, hδ, fun q hq => by simp [hvan q hq]⟩
      have hdxy_comm : ∀ (k : ℕ) (q : ℝ × ℝ), dxyRaw k 0 (fun p => Real.sign p.2 * S.P.φ p.2 * ψ p) q =
          Real.sign q.2 * S.P.φ q.2 * dxyRaw k 0 ψ q := by
        intro k
        induction k with
        | zero => intro q; simp only [dxyRaw_zero_zero]
        | succ k ih =>
          intro q
          rw [dxyRaw_eq_deriv_x k 0 hψ_w.1 q, dxyRaw_eq_deriv_x k 0 hψ.1 q]
          have hfun : (fun x => dxyRaw k 0 (fun p => Real.sign p.2 * S.P.φ p.2 * ψ p) (x, q.2)) =
              fun x => (Real.sign q.2 * S.P.φ q.2) * dxyRaw k 0 ψ (x, q.2) := funext fun x => ih (x, q.2)
          rw [hfun, deriv_const_mul_field]
      have h1 := hWF0_w _ hψ_w
      have hLHS : (∫ q, (W_F : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) =
          ∫ q, (W_F0 : ℝ × ℝ → ℝ) q * (Real.sign q.2 * S.P.φ q.2 * ψ q) ∂(cylMeas (N : ℝ) S.P.lo S.P.hi) := by
        refine integral_congr_ae ?_
        filter_upwards [hwF_lp.coeFn_toLp] with q hq
        rw [hq]; ring
      have hRHS : (∫ q, Fs q * dxyRaw a 0 (fun p => Real.sign p.2 * S.P.φ p.2 * ψ p) q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) =
          ∫ q, wtdFn S.P Fs q * dxyRaw a 0 ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi) := by
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        dsimp only; rw [hdxy_comm a q]; unfold wtdFn; ring
      rw [hLHS, ← h1, hRHS]
    have hWF_n : ‖W_F‖ ≤ Mφ * A_F := by
      have hsq : ‖W_F‖ ^ 2 ≤ (Mφ * ‖W_F0‖) ^ 2 := by
        rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def,
          ← integral_const_mul]
        have hcyl : cylMeas (N : ℝ) S.P.lo S.P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
          rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
        refine integral_mono_ae ((Lp.memLp W_F).integrable_sq.congr (Eventually.of_forall fun _ => by simp [sq]))
          (((Lp.memLp W_F0).integrable_sq.congr (Eventually.of_forall fun _ => by simp [sq])).const_mul _) ?_
        have hae_cyl : ∀ᵐ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi), q.2 ∈ S.P.E := by
          rw [hcyl]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq; exact hq.2
        filter_upwards [hae_cyl, hwF_lp.coeFn_toLp] with q hq hwf
        simp only [RCLike.inner_apply, conj_trivial]
        rw [hwf]
        have hs1 : |Real.sign q.2| ≤ 1 := by
          rcases lt_trichotomy q.2 0 with h | h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
        have hφ2 : (Real.sign q.2 * S.P.φ q.2) ^ 2 ≤ Mφ ^ 2 := by
          rw [← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          rw [abs_mul]; exact (mul_le_mul hs1 (hφ_bd q.2 hq) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        calc Real.sign q.2 * S.P.φ q.2 * (W_F0 : ℝ × ℝ → ℝ) q * (Real.sign q.2 * S.P.φ q.2 * (W_F0 : ℝ × ℝ → ℝ) q)
            = (Real.sign q.2 * S.P.φ q.2) ^ 2 * ((W_F0 : ℝ × ℝ → ℝ) q * (W_F0 : ℝ × ℝ → ℝ) q) := by ring
          _ ≤ Mφ ^ 2 * ((W_F0 : ℝ × ℝ → ℝ) q * (W_F0 : ℝ × ℝ → ℝ) q) :=
              mul_le_mul_of_nonneg_right hφ2 (mul_self_nonneg _)
      have h1 : ‖W_F‖ ≤ Mφ * ‖W_F0‖ := by nlinarith only [hsq, norm_nonneg W_F, mul_nonneg hMφ.le (norm_nonneg W_F0)]
      exact h1.trans (mul_le_mul_of_nonneg_left hWF0_n hMφ.le)
    -- Total weak `(a, 0)` derivative `W₁ := W_sm + W_cr + W_Rv + W_F` of `wtdFn rem`:
    let W₁ : Lp ℝ 2 (cylMeas (N : ℝ) S.P.lo S.P.hi) := W_sm + W_cr + W_Rv + W_F
    have hW₁_w : HasWeakDxy (N : ℝ) S.P.lo S.P.hi a 0 (wtdFn S.P rem) W₁ := by
      intro ψ hψ
      have hψ_lp : MemLp ψ 2 (cylMeas (N : ℝ) S.P.lo S.P.hi) := by
        obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc.prod (isCompact_symE (hi := S.P.hi) hlo)).exists_bound_of_continuousOn
          hψ.1.continuous.continuousOn
        have hcyl : cylMeas (N : ℝ) S.P.lo S.P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
          rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
        refine MemLp.of_bound hψ.1.continuous.aestronglyMeasurable Mψ ?_
        rw [hcyl]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
        exact hMψ q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩
      have hLHS : (∫ q, (W₁ : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) =
          (∫ q, (W_sm : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) +
          (∫ q, (W_cr : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) +
          (∫ q, (W_Rv : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) +
          (∫ q, (W_F : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) := by
        have h12 : Integrable (fun q => ((W_sm + W_cr : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q * ψ q) (cylMeas (N : ℝ) S.P.lo S.P.hi) :=
          (Lp.memLp (W_sm + W_cr)).integrable_mul hψ_lp
        have h123 : Integrable (fun q => ((W_sm + W_cr + W_Rv : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q * ψ q) (cylMeas (N : ℝ) S.P.lo S.P.hi) :=
          (Lp.memLp (W_sm + W_cr + W_Rv)).integrable_mul hψ_lp
        have hsm_i : Integrable (fun q => (W_sm : ℝ × ℝ → ℝ) q * ψ q) (cylMeas (N : ℝ) S.P.lo S.P.hi) :=
          (Lp.memLp W_sm).integrable_mul hψ_lp
        have hcr_i : Integrable (fun q => (W_cr : ℝ × ℝ → ℝ) q * ψ q) (cylMeas (N : ℝ) S.P.lo S.P.hi) :=
          (Lp.memLp W_cr).integrable_mul hψ_lp
        have hRv_i : Integrable (fun q => (W_Rv : ℝ × ℝ → ℝ) q * ψ q) (cylMeas (N : ℝ) S.P.lo S.P.hi) :=
          (Lp.memLp W_Rv).integrable_mul hψ_lp
        have hF_i : Integrable (fun q => (W_F : ℝ × ℝ → ℝ) q * ψ q) (cylMeas (N : ℝ) S.P.lo S.P.hi) :=
          (Lp.memLp W_F).integrable_mul hψ_lp
        have ha1 : (∫ q, (W₁ : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) =
            (∫ q, ((W_sm + W_cr + W_Rv : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) +
            ∫ q, (W_F : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi) := by
          rw [← integral_add h123 hF_i]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add (W_sm + W_cr + W_Rv) W_F] with q hq; rw [hq, Pi.add_apply]; ring
        have ha2 : (∫ q, ((W_sm + W_cr + W_Rv : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) =
            (∫ q, ((W_sm + W_cr : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) +
            ∫ q, (W_Rv : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi) := by
          rw [← integral_add h12 hRv_i]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add (W_sm + W_cr) W_Rv] with q hq; rw [hq, Pi.add_apply]; ring
        have ha3 : (∫ q, ((W_sm + W_cr : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) =
            (∫ q, (W_sm : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) +
            ∫ q, (W_cr : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi) := by
          rw [← integral_add hsm_i hcr_i]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add W_sm W_cr] with q hq; rw [hq, Pi.add_apply]; ring
        rw [ha1, ha2, ha3]
      rw [hLHS, mul_add, mul_add, mul_add, ← hWsm_w ψ hψ, ← hWcr_w ψ hψ, ← hWRv_w ψ hψ, ← hWF_w ψ hψ]
      have hψa_bd : ∃ M : ℝ, ∀ q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi, |dxyRaw a 0 ψ q| ≤ M := by
        obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_symE (hi := S.P.hi) hlo)).exists_bound_of_continuousOn
          (contDiff_dxyRaw a 0 hψ.1).continuous.continuousOn
        exact ⟨M, fun q hq => by simpa [Real.norm_eq_abs] using hM q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩⟩
      obtain ⟨Md, hMd⟩ := hψa_bd
      have hcyl : cylMeas (N : ℝ) S.P.lo S.P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
        rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
      have hint_mul_d : ∀ {h : ℝ × ℝ → ℝ}, Integrable h (cylMeas (N : ℝ) S.P.lo S.P.hi) →
          Integrable (fun q => h q * dxyRaw a 0 ψ q) (cylMeas (N : ℝ) S.P.lo S.P.hi) := fun {h} hh => by
        refine (hh.norm.const_mul (max Md 0)).mono'
          (hh.aestronglyMeasurable.mul (contDiff_dxyRaw a 0 hψ.1).continuous.aestronglyMeasurable) ?_
        rw [hcyl]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
        simp only [Real.norm_eq_abs, abs_mul]
        calc |h q| * |dxyRaw a 0 ψ q| ≤ |h q| * max Md 0 :=
              mul_le_mul_of_nonneg_left ((hMd q hq).trans (le_max_left _ _)) (abs_nonneg _)
          _ = max Md 0 * |h q| := mul_comm _ _
      have hint_sm : Integrable (fun q => -c_sm_Zs q * wtdFn S.P (fullGalWFun N K i U 1 0) q) (cylMeas (N : ℝ) S.P.lo S.P.hi) := by
        have hc_s : ContinuousOn (fun q => -c_sm_Zs q * wtdFn S.P (fullGalWFun N K i U 1 0) q) (univ ×ˢ S.P.E) :=
          (hc_cm.1.continuousOn.neg).mul (((sign_mul_phi_contDiff hP).continuous.comp continuous_snd).continuousOn.mul
            (fullGalSynth_continuousOn hP hi1 (fullGalDxPowCLM N K i 1 U)))
        rw [hcyl]
        exact ((hc_s.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
          (isCompact_Icc.prod (isCompact_symE (hi := S.P.hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
      have hint_cr : Integrable (fun q => -rf.cr s q * wtdFn S.P (fullGalWFun N K i U 1 0) q) (cylMeas (N : ℝ) S.P.lo S.P.hi) := by
        have hc_r : ContinuousOn (fun q => -rf.cr s q * wtdFn S.P (fullGalWFun N K i U 1 0) q) (univ ×ˢ S.P.E) :=
          (hcr_gr.c1.continuousOn.neg).mul (((sign_mul_phi_contDiff hP).continuous.comp continuous_snd).continuousOn.mul
            (fullGalSynth_continuousOn hP hi1 (fullGalDxPowCLM N K i 1 U)))
        rw [hcyl]
        exact ((hc_r.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
          (isCompact_Icc.prod (isCompact_symE (hi := S.P.hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
      have hint_Rv : Integrable (wtdFn S.P (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) f)) (cylMeas (N : ℝ) S.P.lo S.P.hi) :=
        hRv_hm.1
      have hint_F : Integrable (wtdFn S.P Fs) (cylMeas (N : ℝ) S.P.lo S.P.hi) := by
        rw [hcyl]
        exact ((((sign_mul_phi_contDiff hP).continuous.comp continuous_snd).continuousOn.mul hFs_c).mono
          (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
          (isCompact_Icc.prod (isCompact_symE (hi := S.P.hi) hlo)) |>.mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
      have h12_d : Integrable (fun q => (-c_sm_Zs q * wtdFn S.P (fullGalWFun N K i U 1 0) q) * dxyRaw a 0 ψ q +
            (-rf.cr s q * wtdFn S.P (fullGalWFun N K i U 1 0) q) * dxyRaw a 0 ψ q) (cylMeas (N : ℝ) S.P.lo S.P.hi) :=
        (hint_mul_d hint_sm).add (hint_mul_d hint_cr)
      have h123_d : Integrable (fun q => ((-c_sm_Zs q * wtdFn S.P (fullGalWFun N K i U 1 0) q) * dxyRaw a 0 ψ q +
            (-rf.cr s q * wtdFn S.P (fullGalWFun N K i U 1 0) q) * dxyRaw a 0 ψ q) +
            wtdFn S.P (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) f) q * dxyRaw a 0 ψ q)
            (cylMeas (N : ℝ) S.P.lo S.P.hi) :=
        h12_d.add (hint_mul_d hint_Rv)
      rw [← integral_add (hint_mul_d hint_sm) (hint_mul_d hint_cr),
        ← integral_add h12_d (hint_mul_d hint_Rv),
        ← integral_add h123_d (hint_mul_d hint_F)]
      refine integral_congr_ae ?_
      rw [hcyl]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      have hdx1 : dxFn f q = fullGalWFun N K i U 1 0 q := by
        dsimp only [f]; rw [dxFn_fullGalSynth hlo hi1 U hq.2]; unfold fullGalWFun; rw [fullGalDxPowCLM_succ, fullGalDxPowCLM_zero]; rfl
      unfold wtdFn; rw [hrem_eq_tot q hq.2, hdx1]
      dsimp only [c_tot]; ring
    -- Weak `(0, 0)` derivative `W₂` of `wtdFn g_self`:
    have hself_lp : MemLp (wtdFn S.P g_self) 2 (cylMeas (N : ℝ) S.P.lo S.P.hi) := by
      have hc : ContinuousOn (wtdFn S.P g_self) (univ ×ˢ S.P.E) :=
        ((sign_mul_phi_contDiff hP).continuous.comp continuous_snd).continuousOn.mul hself_c
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_symE (hi := S.P.hi) hlo)).exists_bound_of_continuousOn
        (hc.mono (prod_mono (subset_univ _) subset_rfl))
      have hcyl : cylMeas (N : ℝ) S.P.lo S.P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
        rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
      refine MemLp.of_bound (hc.aestronglyMeasurable (μ := volume) (MeasurableSet.univ.prod (measurableSet_symE hlo)) |>.mono_measure ?_) M ?_
      · rw [hcyl]; exact Measure.restrict_mono (prod_mono (subset_univ _) subset_rfl) le_rfl
      · rw [hcyl]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
        exact hM q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩
    let W₂ := hself_lp.toLp (wtdFn S.P g_self)
    have hW₂_w : HasWeakDxy (N : ℝ) S.P.lo S.P.hi 0 0 (wtdFn S.P g_self) W₂ := fun ψ _ => by
      simp only [add_zero, pow_zero, one_mul, dxyRaw_zero_zero]
      refine integral_congr_ae ?_
      filter_upwards [hself_lp.coeFn_toLp] with q hq; rw [hq]
    -- Apply `modeVecH_sub_norm_le_L2`!
    have hBes := modeVecH_sub_norm_le_L2 hP hN hi1 hH a (by positivity) hAself_nn hrem_c hrem_hm hself_c hself_hm hW₁_w hW₂_w
    refine hBes.trans ?_
    -- Split `W₁ - W₂ = (W_sm - toLp_sm) + (W_cr - toLp_cr) + (toLp_sm + toLp_cr - W₂) + W_Rv + W_F`!
    let T_sm := htop_sm.toLp (fun q => -c_sm_Zs q * wtdFn S.P (fullGalWFun N K i U (a + 1) 0) q)
    let T_cr := htop_cr.toLp (fun q => -rf.cr s q * wtdFn S.P (fullGalWFun N K i U (a + 1) 0) q)
    have hLow_bd : ‖T_sm + T_cr - W₂‖ ≤ (3 / 2 : ℝ) * M_c * √(fullGalWtdHorizSq hP N K i i U) := by
      -- Pointwise a.e., `(T_sm + T_cr - W₂) q = -c_tot q * wtdFn (fullGalSynth (fullGalDxCLM U_aL)) q`!
      have hU_aL_eq : fullGalDxCLM N K i U_a = fullGalDxCLM N K i U_aH + fullGalDxCLM N K i U_aL := by
        dsimp only [U_aL]
        rw [map_sub (fullGalDxCLM N K i), add_comm, sub_add_cancel]
      have hlp_L := (wtdFn_fullGalWFun_memLp_and_norm_sq hP hN hi1 (fullGalDxCLM N K i U_aL) 0).1
      have hsq_le : ‖T_sm + T_cr - W₂‖ ^ 2 ≤ (M_c * √(fullGalWtdDxSq hP N K i 0 (fullGalDxCLM N K i U_aL))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (fullGalWtdDxSq_nonneg hP N K i 0 _),
          ← (wtdFn_fullGalWFun_memLp_and_norm_sq hP hN hi1 (fullGalDxCLM N K i U_aL) 0).2,
          ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul]
        have hcyl : cylMeas (N : ℝ) S.P.lo S.P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
          rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
        refine integral_mono_ae
          ((Lp.memLp (T_sm + T_cr - W₂)).integrable_sq.congr (Eventually.of_forall fun _ => by simp [sq]))
          (((Lp.memLp (hlp_L.toLp _)).integrable_sq.congr (Eventually.of_forall fun _ => by simp [sq])).const_mul _) ?_
        have hae_cyl : ∀ᵐ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi), q.2 ∈ S.P.E := by
          rw [hcyl]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq; exact hq.2
        filter_upwards [hae_cyl, Lp.coeFn_sub (T_sm + T_cr) W₂, Lp.coeFn_add T_sm T_cr,
          htop_sm.coeFn_toLp, htop_cr.coeFn_toLp, hself_lp.coeFn_toLp, hlp_L.coeFn_toLp]
          with q hq hsub hadd hsm hcr hs2 hL0
        simp only [RCLike.inner_apply, conj_trivial]
        rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hsm, hcr, hs2, hL0]
        have hUa1_eq : fullGalWFun N K i U (a + 1) 0 q =
            fullGalSynth N K i (fullGalDxCLM N K i U_aH) q + fullGalSynth N K i (fullGalDxCLM N K i U_aL) q := by
          have h1 : fullGalWFun N K i U (a + 1) 0 q = fullGalSynth N K i (fullGalDxCLM N K i U_a) q := by
            unfold fullGalWFun; rw [fullGalDxPowCLM_succ]; rfl
          rw [h1, hU_aL_eq]
          have hp' : q.2 ∈ symE S.P.lo S.P.hi := hq
          simpa only [fullGalEvalCLM_apply hlo hlt N K i hi1 q hp'] using
            map_add (fullGalEvalCLM hlo hlt N K i hi1 q hp') (fullGalDxCLM N K i U_aH) (fullGalDxCLM N K i U_aL)
        have hL0_eq : fullGalWFun N K i (fullGalDxCLM N K i U_aL) 0 0 q =
            fullGalSynth N K i (fullGalDxCLM N K i U_aL) q := by
          unfold fullGalWFun; rw [fullGalDxPowCLM_zero]; rfl
        have hg_self_eq : wtdFn S.P g_self q = -c_tot q * wtdFn S.P (fullGalSynth N K i (fullGalDxCLM N K i U_aH)) q := by
          unfold wtdFn; dsimp only [g_self]; rw [dxFn_fullGalSynth hlo hi1 U_aH hq]; ring
        have hdiff_eq : -c_sm_Zs q * wtdFn S.P (fullGalWFun N K i U (a + 1) 0) q +
              -rf.cr s q * wtdFn S.P (fullGalWFun N K i U (a + 1) 0) q - wtdFn S.P g_self q =
            -c_tot q * wtdFn S.P (fullGalSynth N K i (fullGalDxCLM N K i U_aL)) q := by
          rw [hg_self_eq]; unfold wtdFn; rw [hUa1_eq]; dsimp only [c_tot]; ring
        rw [hdiff_eq]
        have hL0_w : wtdFn S.P (fullGalWFun N K i (fullGalDxCLM N K i U_aL) 0 0) q =
            wtdFn S.P (fullGalSynth N K i (fullGalDxCLM N K i U_aL)) q := by
          unfold wtdFn; rw [hL0_eq]
        rw [hL0_w]
        have hct2 : (-c_tot q) ^ 2 ≤ M_c ^ 2 := by
          rw [neg_sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hctot_bd q hq).1 2
        calc (-c_tot q * wtdFn S.P (fullGalSynth N K i (fullGalDxCLM N K i U_aL)) q) *
              (-c_tot q * wtdFn S.P (fullGalSynth N K i (fullGalDxCLM N K i U_aL)) q)
            = (-c_tot q) ^ 2 * (wtdFn S.P (fullGalSynth N K i (fullGalDxCLM N K i U_aL)) q *
                wtdFn S.P (fullGalSynth N K i (fullGalDxCLM N K i U_aL)) q) := by ring
          _ ≤ M_c ^ 2 * (wtdFn S.P (fullGalSynth N K i (fullGalDxCLM N K i U_aL)) q *
                wtdFn S.P (fullGalSynth N K i (fullGalDxCLM N K i U_aL)) q) :=
              mul_le_mul_of_nonneg_right hct2 (mul_self_nonneg _)
      have hdxL_le : fullGalWtdDxSq hP N K i 0 (fullGalDxCLM N K i U_aL) ≤
          (3 / 2 : ℝ) ^ 2 * fullGalWtdHorizSq hP N K i i U := by
        have hle_a : fullGalWtdDxSq hP N K i 0 (fullGalDxCLM N K i U_aL) ≤
            (3 / 2 : ℝ) ^ 2 * fullGalWtdDxSq hP N K i a U := by
          unfold fullGalWtdDxSq
          simp only [mul_zero, pow_zero, one_mul, ↓reduceIte]
          have h0_zero : (fullGalDxCLM N K i U_aL).1 = 0 := rfl
          rw [h0_zero, map_zero, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add]
          have h0_nn : 0 ≤ (3 / 2 : ℝ) ^ 2 * (if a = 0 then 2 * π * (N : ℝ) * ‖wtdH1DCLM hP i U.1‖ ^ 2 else 0) := by
            split_ifs <;> positivity
          rw [mul_add]
          refine le_trans ?_ (le_add_of_nonneg_left h0_nn)
          have hsum_le_n : ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
                (‖wtdH1DCLM hP i ((fullGalDxCLM N K i U_aL).2 n).1‖ ^ 2 +
                  ‖wtdH1DCLM hP i ((fullGalDxCLM N K i U_aL).2 n).2‖ ^ 2) ≤
              ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
                (3 / 2 : ℝ) ^ 2 * (((n.1 : ℝ) / (N : ℝ)) ^ (2 * a) *
                  (‖wtdH1DCLM hP i (U.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP i (U.2 n).2‖ ^ 2)) := by
            refine Finset.sum_le_sum fun n _ => ?_
            have hmode1 := fullGalDxPowCLM_mode_wtd_norm_sq hP N K i 1 U_aL n
            rw [fullGalDxPowCLM_succ, fullGalDxPowCLM_zero] at hmode1
            change ‖wtdH1DCLM hP i ((fullGalDxCLM N K i U_aL).2 n).1‖ ^ 2 +
                ‖wtdH1DCLM hP i ((fullGalDxCLM N K i U_aL).2 n).2‖ ^ 2 ≤ _
            rw [hmode1, mul_one]
            by_cases hnH : n.1 ∈ H
            · have hzero : U_aL.2 n = 0 := by
                dsimp only [U_aL, U_aH]; unfold fullGalBandRestrict; simp [hnH]
              rw [hzero, Prod.fst_zero, Prod.snd_zero, map_zero, norm_zero, zero_pow two_ne_zero, add_zero, mul_zero]
              positivity
            · have hEq_L : U_aL.2 n = U_a.2 n := by
                dsimp only [U_aL, U_aH]; unfold fullGalBandRestrict; simp [hnH]
              rw [hEq_L, fullGalDxPowCLM_mode_wtd_norm_sq hP N K i a U n]
              have hle_32 : (n.1 : ℝ) / (N : ℝ) ≤ 3 / 2 := by
                have hnotgt : ¬ (3 * N < 2 * n.1) := fun hgt => hnH (Finset.mem_filter.2 ⟨n.2, hgt⟩)
                have h2n : 2 * n.1 ≤ 3 * N := by omega
                rw [div_le_iff₀ hNpos]
                have h2nR : (2 : ℝ) * (n.1 : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast h2n
                linarith
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle_32 2) (by positivity)
          calc π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
                  (‖wtdH1DCLM hP i ((fullGalDxCLM N K i U_aL).2 n).1‖ ^ 2 +
                    ‖wtdH1DCLM hP i ((fullGalDxCLM N K i U_aL).2 n).2‖ ^ 2)
              ≤ π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
                  (3 / 2 : ℝ) ^ 2 * (((n.1 : ℝ) / (N : ℝ)) ^ (2 * a) *
                    (‖wtdH1DCLM hP i (U.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP i (U.2 n).2‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left hsum_le_n (by positivity)
            _ = (3 / 2 : ℝ) ^ 2 * (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
                  ((n.1 : ℝ) / (N : ℝ)) ^ (2 * a) *
                    (‖wtdH1DCLM hP i (U.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP i (U.2 n).2‖ ^ 2)) := by
                rw [← Finset.mul_sum]; ring
        have hmem_a : a ∈ Finset.range (i + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le ha)
        have hle_tot : fullGalWtdDxSq hP N K i a U ≤ fullGalWtdHorizSq hP N K i i U :=
          Finset.single_le_sum (fun k _ => fullGalWtdDxSq_nonneg hP N K i k U) hmem_a
        exact hle_a.trans (mul_le_mul_of_nonneg_left hle_tot (by positivity))
      have h1 : ‖T_sm + T_cr - W₂‖ ≤ M_c * √(fullGalWtdDxSq hP N K i 0 (fullGalDxCLM N K i U_aL)) := by
        nlinarith only [hsq_le, norm_nonneg (T_sm + T_cr - W₂),
          mul_nonneg hMc_nn (Real.sqrt_nonneg (fullGalWtdDxSq hP N K i 0 (fullGalDxCLM N K i U_aL)))]
      calc ‖T_sm + T_cr - W₂‖ ≤ M_c * √((3 / 2 : ℝ) ^ 2 * fullGalWtdHorizSq hP N K i i U) :=
            h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdxL_le) hMc_nn)
        _ = (3 / 2 : ℝ) * M_c * √(fullGalWtdHorizSq hP N K i i U) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]; ring
    have hsplit_W : W₁ - W₂ = (W_sm - T_sm) + (W_cr - T_cr) + (T_sm + T_cr - W₂) + W_Rv + W_F := by
      dsimp only [W₁]; abel
    rw [hsplit_W]
    calc ‖(W_sm - T_sm) + (W_cr - T_cr) + (T_sm + T_cr - W₂) + W_Rv + W_F‖
        ≤ ‖W_sm - T_sm‖ + ‖W_cr - T_cr‖ + ‖T_sm + T_cr - W₂‖ + ‖W_Rv‖ + ‖W_F‖ := by
          have h1 := norm_add_le ((W_sm - T_sm) + (W_cr - T_cr) + (T_sm + T_cr - W₂) + W_Rv) W_F
          have h2 := norm_add_le ((W_sm - T_sm) + (W_cr - T_cr) + (T_sm + T_cr - W₂)) W_Rv
          have h3 := norm_add_le ((W_sm - T_sm) + (W_cr - T_cr)) (T_sm + T_cr - W₂)
          have h4 := norm_add_le (W_sm - T_sm) (W_cr - T_cr)
          linarith
      _ ≤ (2 : ℝ) ^ i * M_c * √(fullGalWtdHorizSq hP N K i i U) +
          C_cr * ε * √(fullGalHmJSq hlo hlt N K i i i U) +
          (3 / 2 : ℝ) * M_c * √(fullGalWtdHorizSq hP N K i i U) +
          M_c * √(fullGalWtdHorizSq hP N K i i U) +
          Mφ * A_F := by linarith [hWsm_bd, hWcr_bd, hLow_bd, hWRv_n, hWF_n]
      _ = ((3 / 2 : ℝ) * C_rf + (2 : ℝ) ^ i * C_rf + C_rf) * lv.L ^ (-22 : ℝ) *
            √(fullGalWtdHorizSq hP N K i i U) +
          C_cr * ε * √(fullGalHmJSq hlo hlt N K i i i U) + Mφ * A_F := by dsimp only [M_c]; ring

/-- Helper for `galerkin_vhigh_bound`: single-order `a ≤ i` `H`-band weighted energy bound via
`vhigh_mode_split_at` + `bandH_weighted_energy_bound`. Extracted to keep heartbeat budget small. -/
private lemma galerkin_vhigh_bandH_a (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {m N K i a : ℕ} (hm : 8 ≤ m) (hN : 1 ≤ N) (hi : i = m - 1 ∨ i = m) (ha : a ≤ i)
    {lv : Level} {lamf : ℝ} {Ap : Finset ℕ} {rf : LateRefData}
    {C₀ ε c₀ C₀_c C_U C_nl C_rf C_cr Mφ K_γ K_ext_v K_h A₁ A₂ V_max Y_i M_RHS : ℝ}
    (hL1 : 1 ≤ lv.L) (hLpos : 0 < lv.L) (hlamf_ge23 : 2 / 3 * S.lamC ≤ lamf)
    (hlamf_pos : 0 < lamf) (hh_pos : 0 < lv.h lamf)
    (hc₀_pos : 0 < c₀) (hC₀c_pos : 0 < C₀_c) (hCU_pos : 0 < C_U) (hCnl_pos : 0 < C_nl)
    (hCrf1 : 1 ≤ C_rf) (hCcr_pos : 0 < C_cr) (hMφ_pos : 0 < Mφ)
    (hφ_bd : ∀ y ∈ S.P.E, |S.P.φ y| ≤ Mφ)
    (hKγ_eq : K_γ = (C_U + C_nl / ((2 / 3 : ℝ) * S.lamC)) * C_rf)
    (hKextv_eq : K_ext_v = ((3 / 2 : ℝ) * C_rf + (2 : ℝ) ^ m * C_rf + C_rf))
    (hKh_eq : K_h = (2 * C₀_c / c₀) * (3 / (2 * S.lamC)))
    (hL_γ : 3 * K_γ / (c₀ * S.lamC) ≤ lv.L)
    (hh_inv_le : (lv.h lamf)⁻¹ ≤ (3 / (2 * S.lamC)) * lv.L ^ (12 : ℝ))
    (hε0 : 0 ≤ ε) (hA1 : 0 ≤ A₁) (hA2 : 0 ≤ A₂) (hVmax : 0 ≤ V_max) (hYi : 0 ≤ Y_i) (hMRHS : 0 ≤ M_RHS)
    (hOK : rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ ε)
    (hse : lv.se lamf ≤ 0)
    (hcoerc : ∀ V : ModeVec S.P (bandHFinset N K),
      c₀ * ‖V‖ ^ 2 ≤ ⟪V, bandCoercOpH hS (K := K) hN hlamf_pos V⟫ ∧
      ⟪V, bandCoercOpH hS (K := K) hN hlamf_pos V⟫ ≤ C₀_c * ‖V‖ ^ 2)
    (hAp_notH : ∀ n ∈ Ap, n ∉ bandHFinset N K)
    (hSelf : ∀ {N' K' r' : ℕ} (hN' : 1 ≤ N'), 2 ≤ r' → ∀ {lamf' : ℝ} (hlamf' : 0 < lamf')
        {c_tr : ℝ × ℝ → ℝ} {M_c Ag : ℝ}, 0 ≤ M_c → 0 ≤ Ag →
        PerX (N' : ℝ) c_tr → ContDiffOn ℝ (1 : ℕ) c_tr (univ ×ˢ S.P.E) →
        (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → |c_tr p| ≤ M_c ∧ |dxFn c_tr p| ≤ M_c) →
        ∀ (U_H : FullGalH S.P.lo S.P.hi K' r'),
        (U_H.1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K'}, n.1 ∉ bandHFinset N' K' → U_H.2 n = 0) →
        HmLe (N' : ℝ) S.P r' (fun p => -c_tr p * dxFn (fullGalSynth N' K' r' U_H) p) Ag →
        |⟪fullGalToModeVec hS.strip K' r' (bandHFinset N' K') (bandHFinset_subset_Icc N' K')
            (fullGalProj S.P.lo S.P.hi N' K' r' (fun p => -c_tr p * dxFn (fullGalSynth N' K' r' U_H) p)),
          bandCoercOpH hS (K := K') hN' hlamf'
            (fullGalToModeVec hS.strip K' r' (bandHFinset N' K') (bandHFinset_subset_Icc N' K') U_H)⟫| ≤
          (C_U + C_nl / lamf') * M_c *
            ‖fullGalToModeVec hS.strip K' r' (bandHFinset N' K') (bandHFinset_subset_Icc N' K') U_H‖ ^ 2)
    (hMulI : ∃ C_hm > 0, ∀ (N' : ℕ), 1 ≤ N' → ∀ (g f : ℝ × ℝ → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
        PerXRaw (N' : ℝ) g → ContinuousOn g (univ ×ˢ symE S.P.lo S.P.hi) → HmLeRaw (N' : ℝ) S.P.lo S.P.hi i g A →
        PerXRaw (N' : ℝ) f → ContinuousOn f (univ ×ˢ symE S.P.lo S.P.hi) → HmLeRaw (N' : ℝ) S.P.lo S.P.hi i f B →
        HmLeRaw (N' : ℝ) S.P.lo S.P.hi i (fun q => g q * f q) (C_hm * A * B))
    (Aop : ℝ → FullGalH S.P.lo S.P.hi K i →L[ℝ] FullGalH S.P.lo S.P.hi K i)
    (U_I U_lift : FullGalH S.P.lo S.P.hi K i) (F : ℝ → ℝ × ℝ → ℝ)
    (U : C(Icc (lv.se lamf) 0, FullGalH S.P.lo S.P.hi K i))
    (hAop_eq : ∀ s ∈ Icc (lv.se lamf) 0, ∀ V : FullGalH S.P.lo S.P.hi K i,
      Aop s V = fullGalProj S.P.lo S.P.hi N K i
        (fun p => linF ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K i V) p -
          rf.cr s p * dxFn (fullGalSynth N K i V) p))
    (hUlift_supp : U_lift.1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ Ap → U_lift.2 n = 0)
    (hF_src : Src N S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F)
    (hU_mild : ∀ s : Icc (lv.se lamf) 0, U s = (U_I + U_lift) + ∫ τ in (lv.se lamf)..(s : ℝ),
      (Aop τ (U (Set.projIcc (lv.se lamf) 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ)))
    (hUI_hm : HmLe (N : ℝ) S.P i (fullGalSynth N K i U_I) A₁)
    (hF_hm : ∀ s ∈ Icc (lv.se lamf) 0, HmLe (N : ℝ) S.P i (F s) (A₂ * lv.Omega lamf (lv.se lamf) s))
    (hVmax_bd : ∀ s : Icc (lv.se lamf) 0,
      exp (-lv.h lamf * ((s : ℝ) - lv.se lamf)) * √(fullGalWtdHorizSq hS.strip N K i i (U s)) ≤ V_max)
    (hYi_bd : ∀ s : Icc (lv.se lamf) 0,
      exp (-lv.h lamf * ((s : ℝ) - lv.se lamf)) * √(fullGalHmJSq hS.strip.lo_pos hS.strip.lo_lt_hi N K i i i (U s)) ≤ Y_i)
    (hRHS_m : AEStronglyMeasurable
      (fun τ => Aop τ (U (Set.projIcc (lv.se lamf) 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ))
      (volume.restrict (Icc (lv.se lamf) 0)))
    (hRHS_bd : ∀ τ ∈ Icc (lv.se lamf) 0,
      ‖Aop τ (U (Set.projIcc (lv.se lamf) 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ)‖ ≤ M_RHS)
    (hRHS_int : IntegrableOn (fun τ => Aop τ (U (Set.projIcc (lv.se lamf) 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ))
      (Icc (lv.se lamf) 0) volume)
    (hRf_at : ∀ τ ∈ Icc (lv.se lamf) 0,
      (∃ c_sm_Zs : ℝ × ℝ → ℝ,
        (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) p = c_sm_Zs p) ∧
        PerX (N : ℝ) c_sm_Zs ∧
        CmLe S.P (m + 1) c_sm_Zs (C_rf * lv.L ^ (-22 : ℝ)) ∧
        PerX (N : ℝ) (fun p => c_sm_Zs p + rf.cr τ p) ∧
        CmLe S.P 2 (fun p => c_sm_Zs p + rf.cr τ p) (C_rf * lv.L ^ (-22 : ℝ))) ∧
      ∀ (V : FullGalH S.P.lo S.P.hi K i),
        (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → DifferentiableAt ℝ (fun x => graphAZ ϱ rf.k S.P (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (x, p.2)) p.1) ∧
        (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → DifferentiableAt ℝ (fun x => fullGalSynth N K i V (x, p.2)) p.1) ∧
        ContinuousOn (R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (fullGalSynth N K i V)) (univ ×ˢ S.P.E) ∧
        HmLeJ (N : ℝ) S.P i 0
          (wtdFn S.P (R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (fullGalSynth N K i V)))
          (C_rf * lv.L ^ (-22 : ℝ) * √(fullGalWtdHorizSq hS.strip N K i i V)) ∧
        ∀ j' ≤ i, HmLeJ (N : ℝ) S.P i j'
          (R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (fullGalSynth N K i V))
          (C_rf * lv.L ^ (-22 : ℝ) * √(fullGalHmJSq hS.strip.lo_pos hS.strip.lo_lt_hi N K i i j' V)))
    (hCr_at : ∀ τ ∈ Icc (lv.se lamf) 0, ∀ V : FullGalH S.P.lo S.P.hi K i,
      ∃ (W : Lp ℝ 2 (cylMeas (N : ℝ) S.P.lo S.P.hi))
        (htop : MemLp (fun q => -rf.cr τ q * wtdFn S.P (fullGalWFun N K i V (a + 1) 0) q) 2 (cylMeas (N : ℝ) S.P.lo S.P.hi)),
        HasWeakDxy (N : ℝ) S.P.lo S.P.hi a 0 (fun q => -rf.cr τ q * wtdFn S.P (fullGalWFun N K i V 1 0) q) W ∧
        ‖W - htop.toLp (fun q => -rf.cr τ q * wtdFn S.P (fullGalWFun N K i V (a + 1) 0) q)‖ ≤
          C_cr * ε * √(fullGalHmJSq hS.strip.lo_pos hS.strip.lo_lt_hi N K i i i V))
    (s : Icc (lv.se lamf) 0) :
    exp (-lv.h lamf * ((s : ℝ) - lv.se lamf)) *
      (√(π * (N : ℝ)) * ‖fullGalToModeVec hS.strip K i (bandHFinset N K) (bandHFinset_subset_Icc N K) (fullGalDxPowCLM N K i a (U s))‖) ≤
      √(C₀_c / c₀) * Mφ * A₁ +
      K_h * lv.L ^ (12 : ℝ) * (K_ext_v * lv.L ^ (-22 : ℝ) * V_max + C_cr * ε * Y_i + Mφ * A₂) := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hσ : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hi1 : 1 ≤ i := by omega
  have hi2 : 2 ≤ i := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hsq_pos : 0 < √(π * (N : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hKγ_pos : 0 < K_γ := by rw [hKγ_eq]; positivity
  have hKextv_pos : 0 < K_ext_v := by rw [hKextv_eq]; positivity
  have hKh_pos : 0 < K_h := by rw [hKh_eq]; positivity
  let se := lv.se lamf
  have hΩ_pos : ∀ τ : ℝ, 0 < lv.Omega lamf se τ := fun _ => by unfold Level.Omega; positivity
  set H := bandHFinset N K
  have hH_sub := bandHFinset_subset_Icc N K
  let L_a : FullGalH S.P.lo S.P.hi K i →L[ℝ] ModeVec S.P H :=
    (fullGalToModeVec hP K i H hH_sub).comp (fullGalDxPowCLM N K i a)
  let W_a : C(Icc se 0, ModeVec S.P H) := ⟨fun t => L_a (U t), L_a.continuous.comp U.continuous⟩
  let gH_a : ℝ → ModeVec S.P H := fun τ =>
    L_a (Aop τ (U (Set.projIcc se 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ)) -
      bandFlatOpCLM hS hN hlamf_pos H hH_sub (W_a (Set.projIcc se 0 hse τ))
  have hsplit_τ : ∀ τ ∈ Icc se 0,
      ∃ Gs Ge : ModeVec S.P H,
        gH_a τ = Gs + Ge ∧
        |⟪Gs, bandCoercOpH hS (K := K) hN hlamf_pos (W_a (Set.projIcc se 0 hse τ))⟫| ≤
          (K_γ * lv.L ^ (-22 : ℝ)) * ‖W_a (Set.projIcc se 0 hse τ)‖ ^ 2 ∧
        ‖Ge‖ ≤ ((K_ext_v * lv.L ^ (-22 : ℝ) * V_max + C_cr * ε * Y_i + Mφ * A₂) / √(π * (N : ℝ))) *
          exp (lv.h lamf * (τ - se)) := by
    intro τ hτ
    let sτ : Icc se 0 := Set.projIcc se 0 hse τ
    have hsτ_val : (sτ : ℝ) = τ := congrArg Subtype.val (Set.projIcc_of_mem hse hτ)
    obtain ⟨⟨c_sm_Zs, hc_eq, hc_per, hc_cm, hctot_per, hctot_cm2⟩, hU_rf⟩ := hRf_at τ hτ
    obtain ⟨hAZ_diff, hf_diff, hR0_c, hRv_hm, hR0_hm⟩ := hU_rf (U sτ)
    have hc_cm_i : CmLe S.P i c_sm_Zs (C_rf * lv.L ^ (-22 : ℝ)) :=
      ⟨hc_cm.1.of_le (Nat.cast_le.2 (by omega)), fun d hd p hp => hc_cm.2 d (by omega) p hp⟩
    have hcr_gr_i : HmGraph (N : ℝ) S.P i (rf.cr τ) ε :=
      ⟨(hOK.cr_bd τ hτ).per, (hOK.cr_bd τ hτ).c1, hmLeRaw_mono_order (by omega) (hOK.cr_bd τ hτ).bound⟩
    have hRough := hCr_at τ hτ (U sτ)
    obtain ⟨Gs, Ge, hEq_sum, hGs_bd, hGe_bd⟩ := vhigh_mode_split_at ϱ hS hN hi2 hLpos hlamf_pos hε0 hCrf1 hCcr_pos
      hCU_pos hCnl_pos hMφ_pos hφ_bd hSelf hMulI hc_eq hc_per hc_cm_i hctot_per hctot_cm2 hcr_gr_i (U sτ)
      hR0_c hRv_hm (by positivity) (hR0_hm i le_rfl) (mul_nonneg hA2 (hΩ_pos τ).le)
      (hF_src.cont τ hτ) (hF_hm τ hτ) a ha hRough
    have hgH_eq : gH_a τ = fullGalToModeVec hP K i H hH_sub (fullGalDxPowCLM N K i a
        (fullGalProj S.P.lo S.P.hi N K i (fun p =>
          -(cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) p + rf.cr τ p) * dxFn (fullGalSynth N K i (U sτ)) p +
            R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (fullGalSynth N K i (U sτ)) p + F τ p))) := by
      let fτ := fullGalSynth N K i (U sτ)
      let rem₀ : ℝ × ℝ → ℝ := fun p =>
        -(cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) p + rf.cr τ p) * dxFn fτ p +
          R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) fτ p
      obtain ⟨C_hm, _, hMul⟩ := hMulI
      let U1 := fullGalDxCLM N K i (U sτ)
      set A_U1 : ℝ := √(fullGalHmJSq hlo hlt N K i i i U1)
      have hU1_hm : HmLe (N : ℝ) S.P i (fullGalSynth N K i U1) A_U1 :=
        (fullGalHmJSq_iff_hmLeJ hP hN hi1 le_rfl U1 (Real.sqrt_nonneg _)).2
          (by rw [Real.sq_sqrt (fullGalHmJSq_nonneg hlo hlt N K i i i U1)])
      have hU1_c := fullGalSynth_continuousOn (N := N) hP hi1 U1
      have hU1_int : IntegrableOn (fullGalSynth N K i U1) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume :=
        ((hU1_c.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
          (isCompact_Icc.prod (isCompact_symE (hi := S.P.hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
      have htr_hm : HmLe (N : ℝ) S.P i (fun p => -(c_sm_Zs p + rf.cr τ p) * fullGalSynth N K i U1 p)
          (((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) * (2 : ℝ) ^ i * (C_rf * lv.L ^ (-22 : ℝ)) * A_U1 + C_hm * ε * A_U1)) := by
        have hcsm_neg : CmLe S.P i (fun p => -c_sm_Zs p) (C_rf * lv.L ^ (-22 : ℝ)) :=
          cmLe_mono (cmLe_congr (fun p _ => by simp) (cmLe_const_mul hP (-1 : ℝ) hc_cm_i)) (by rw [abs_neg, abs_one, one_mul])
        have h1 := hmLeRaw_mul_cm (N := (N : ℝ)) (by exact_mod_cast hN) hlo hlt (by positivity) (Real.sqrt_nonneg _)
          (fun p => by rw [hc_per p]) hcsm_neg.1 hcsm_neg.2 hU1_int hU1_hm
        have hcr_neg : HmLe (N : ℝ) S.P i (fun p => -rf.cr τ p) ε := by
          have h := hmLeRaw_smul (-1 : ℝ) hε0 hcr_gr_i.bound
          have h' : HmLeRaw (N : ℝ) S.P.lo S.P.hi i (fun p => -rf.cr τ p) ε := by
            simpa only [abs_neg, abs_one, one_mul, neg_one_mul] using h
          exact h'
        have h2 := hMul N hN (fun p => -rf.cr τ p) (fullGalSynth N K i U1) ε A_U1 hε0 (Real.sqrt_nonneg _)
          (fun p => by dsimp only; rw [hcr_gr_i.per p])
          hcr_gr_i.c1.continuousOn.neg hcr_neg (fullGalSynth_perX hN U1) hU1_c hU1_hm
        have hsum := hmLe_add_fg hP (by positivity) (by positivity) h1 h2
        have heq : (fun p => -c_sm_Zs p * fullGalSynth N K i U1 p + -rf.cr τ p * fullGalSynth N K i U1 p) =
            fun p => -(c_sm_Zs p + rf.cr τ p) * fullGalSynth N K i U1 p := funext fun _ => by ring
        rwa [heq] at hsum
      have hrem0_c : ContinuousOn rem₀ (univ ×ˢ S.P.E) := by
        have h1 : ContinuousOn (fun p => -(c_sm_Zs p + rf.cr τ p) * fullGalSynth N K i U1 p +
            R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) fτ p) (univ ×ˢ S.P.E) :=
          ((hctot_cm2.1.continuousOn.neg).mul hU1_c).add hR0_c
        exact h1.congr fun p hp => by
          dsimp only [rem₀, fτ, U1]; rw [hc_eq p hp.2, dxFn_fullGalSynth hlo hi1 (U sτ) hp.2]
      have hrem0_hm : HmLe (N : ℝ) S.P i rem₀
          (((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) * (2 : ℝ) ^ i * (C_rf * lv.L ^ (-22 : ℝ)) * A_U1 + C_hm * ε * A_U1) +
            C_rf * lv.L ^ (-22 : ℝ) * √(fullGalHmJSq hlo hlt N K i i i (U sτ)))) := by
        have hsum := hmLe_add_fg hP (by positivity) (by positivity) htr_hm (hR0_hm i le_rfl)
        have hcyl : cylMeas (N : ℝ) S.P.lo S.P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
          rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
        have hae : (fun p => -(c_sm_Zs p + rf.cr τ p) * fullGalSynth N K i U1 p +
              R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) fτ p) =ᵐ[cylMeas (N : ℝ) S.P.lo S.P.hi] rem₀ := by
          rw [hcyl]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with p hp
          dsimp only [rem₀, fτ, U1]; rw [hc_eq p hp.2, dxFn_fullGalSynth hlo hi1 (U sτ) hp.2]
        refine ⟨hsum.1.congr hae, ?_⟩
        change hmSqRaw (N : ℝ) S.P.lo S.P.hi i i _ ≤ _
        have hwk : ∀ a' b', weakL2Raw (N : ℝ) S.P.lo S.P.hi a' b' rem₀ =
            weakL2Raw (N : ℝ) S.P.lo S.P.hi a' b' (fun p => -(c_sm_Zs p + rf.cr τ p) * fullGalSynth N K i U1 p +
              R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) fτ p) := fun a' b' => by
          unfold weakL2Raw
          refine iSup_congr fun ψ => congrArg ENNReal.ofReal (congrArg abs (integral_congr_ae ?_))
          filter_upwards [hae] with q hq; rw [hq]
        have h2 : hmSqRaw (N : ℝ) S.P.lo S.P.hi i i _ ≤ _ := hsum.2
        unfold hmSqRaw at h2 ⊢; simp_rw [hwk]; exact h2
      have hsplit0 := fullGalProj_lateRHS_split ϱ hS hN hi1 rf.k hlamf_pos rf.lam rf.Bhat rf.Φ rf.Z rf.cr τ (U sτ)
        hAZ_diff hf_diff (by positivity) hrem0_c hrem0_hm
      have hadd_F := fullGalProj_add_smul hP (K := K) hN hi1 (by positivity) (mul_nonneg hA2 (hΩ_pos τ).le)
        hrem0_c (hF_src.cont τ hτ) hrem0_hm (hF_hm τ hτ) 1
      simp only [one_smul, one_mul] at hadd_F
      dsimp only [gH_a, W_a, L_a, ContinuousLinearMap.comp_apply, ContinuousMap.coe_mk]
      rw [hAop_eq τ hτ (U sτ), hsplit0, add_assoc, ← hadd_F,
        (fullGalDxPowCLM N K i a).map_add, (fullGalToModeVec hP K i H hH_sub).map_add,
        ← fullGalFlatOp_dxPow_comm hS hN hlamf_pos 0 a (U sτ),
        fullGalToModeVec_comp_flatOp hS hN hlamf_pos H hH_sub]
      dsimp only [sτ, rem₀, fτ]
      exact add_sub_cancel_left _ _
    refine ⟨Gs, Ge, by rw [hgH_eq]; exact hEq_sum, ?_, ?_⟩
    · refine hGs_bd.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      rw [hKγ_eq]
      have hinv : C_nl / lamf ≤ C_nl / ((2 / 3 : ℝ) * S.lamC) :=
        div_le_div_of_nonneg_left hCnl_pos.le (by positivity) hlamf_ge23
      have h1 : C_U + C_nl / lamf ≤ C_U + C_nl / ((2 / 3 : ℝ) * S.lamC) := add_le_add le_rfl hinv
      calc (C_U + C_nl / lamf) * (C_rf * lv.L ^ (-22 : ℝ))
          ≤ (C_U + C_nl / ((2 / 3 : ℝ) * S.lamC)) * (C_rf * lv.L ^ (-22 : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (C_U + C_nl / ((2 / 3 : ℝ) * S.lamC)) * C_rf * lv.L ^ (-22 : ℝ) := by ring
    · have hVτ : √(fullGalWtdHorizSq hP N K i i (U sτ)) ≤ V_max * exp (lv.h lamf * (τ - se)) := by
        have h1 := hVmax_bd sτ
        rw [hsτ_val] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 (exp_pos (lv.h lamf * (τ - se))).le
        have hcan : exp (lv.h lamf * (τ - se)) * (exp (-lv.h lamf * (τ - se)) * √(fullGalWtdHorizSq hP N K i i (U sτ))) =
            √(fullGalWtdHorizSq hP N K i i (U sτ)) := by
          rw [← mul_assoc, ← exp_add]; simp
        linarith
      have hYτ : √(fullGalHmJSq hlo hlt N K i i i (U sτ)) ≤ Y_i * exp (lv.h lamf * (τ - se)) := by
        have h1 := hYi_bd sτ
        rw [hsτ_val] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 (exp_pos (lv.h lamf * (τ - se))).le
        have hcan : exp (lv.h lamf * (τ - se)) * (exp (-lv.h lamf * (τ - se)) * √(fullGalHmJSq hlo hlt N K i i i (U sτ))) =
            √(fullGalHmJSq hlo hlt N K i i i (U sτ)) := by
          rw [← mul_assoc, ← exp_add]; simp
        linarith
      have h2i_le : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      have hcoef_le : ((3 / 2 : ℝ) * C_rf + (2 : ℝ) ^ i * C_rf + C_rf) ≤ K_ext_v := by
        rw [hKextv_eq]; nlinarith only [h2i_le, hCrf1]
      have hΩ_eq : lv.Omega lamf se τ = exp (lv.h lamf * (τ - se)) := rfl
      rw [div_mul_eq_mul_div, le_div_iff₀' hsq_pos]
      calc √(π * (N : ℝ)) * ‖Ge‖
          ≤ ((3 / 2 : ℝ) * C_rf + (2 : ℝ) ^ i * C_rf + C_rf) * lv.L ^ (-22 : ℝ) *
              √(fullGalWtdHorizSq hP N K i i (U sτ)) +
            C_cr * ε * √(fullGalHmJSq hlo hlt N K i i i (U sτ)) +
            Mφ * (A₂ * lv.Omega lamf se τ) := hGe_bd
        _ ≤ K_ext_v * lv.L ^ (-22 : ℝ) * (V_max * exp (lv.h lamf * (τ - se))) +
            C_cr * ε * (Y_i * exp (lv.h lamf * (τ - se))) +
            Mφ * (A₂ * exp (lv.h lamf * (τ - se))) := by
            rw [hΩ_eq]
            have ha1 : ((3 / 2 : ℝ) * C_rf + (2 : ℝ) ^ i * C_rf + C_rf) * lv.L ^ (-22 : ℝ) *
                  √(fullGalWtdHorizSq hP N K i i (U sτ)) ≤
                K_ext_v * lv.L ^ (-22 : ℝ) * (V_max * exp (lv.h lamf * (τ - se))) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hcoef_le (by positivity)) hVτ (Real.sqrt_nonneg _) (by positivity)
            have ha2 : C_cr * ε * √(fullGalHmJSq hlo hlt N K i i i (U sτ)) ≤
                C_cr * ε * (Y_i * exp (lv.h lamf * (τ - se))) :=
              mul_le_mul_of_nonneg_left hYτ (by positivity)
            linarith
        _ = (K_ext_v * lv.L ^ (-22 : ℝ) * V_max + C_cr * ε * Y_i + Mφ * A₂) * exp (lv.h lamf * (τ - se)) := by ring
  let G_self : ℝ → ModeVec S.P H := fun τ => if hτ : τ ∈ Icc se 0 then (hsplit_τ τ hτ).choose else 0
  let G_ext : ℝ → ModeVec S.P H := fun τ => if hτ : τ ∈ Icc se 0 then (hsplit_τ τ hτ).choose_spec.choose else 0
  have hG_spec : ∀ τ ∈ Icc se 0,
      gH_a τ = G_self τ + G_ext τ ∧
      |⟪G_self τ, bandCoercOpH hS (K := K) hN hlamf_pos (W_a (Set.projIcc se 0 hse τ))⟫| ≤
        (K_γ * lv.L ^ (-22 : ℝ)) * ‖W_a (Set.projIcc se 0 hse τ)‖ ^ 2 ∧
      ‖G_ext τ‖ ≤ ((K_ext_v * lv.L ^ (-22 : ℝ) * V_max + C_cr * ε * Y_i + Mφ * A₂) / √(π * (N : ℝ))) *
        exp (lv.h lamf * (τ - se)) := fun τ hτ => by
    dsimp only [G_self, G_ext]; rw [dite_eq_left hτ, dite_eq_left hτ]
    exact (hsplit_τ τ hτ).choose_spec.choose_spec
  have hsum_eq : ∀ τ ∈ Icc se 0,
      bandFlatOpCLM hS hN hlamf_pos H hH_sub (W_a (Set.projIcc se 0 hse τ)) + G_self τ + G_ext τ =
        L_a (Aop τ (U (Set.projIcc se 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ)) := fun τ hτ => by
    rw [add_assoc, ← (hG_spec τ hτ).1]; dsimp only [gH_a]; abel
  have hG_m : AEStronglyMeasurable
      (fun τ => bandFlatOpCLM hS hN hlamf_pos H hH_sub (W_a (Set.projIcc se 0 hse τ)) + G_self τ + G_ext τ)
      (volume.restrict (Icc se 0)) := by
    refine (L_a.continuous.comp_aestronglyMeasurable hRHS_m).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact (hsum_eq τ hτ).symm
  have hG_bd : ∀ τ ∈ Icc se 0,
      ‖bandFlatOpCLM hS hN hlamf_pos H hH_sub (W_a (Set.projIcc se 0 hse τ)) + G_self τ + G_ext τ‖ ≤ ‖L_a‖ * M_RHS := fun τ hτ => by
    rw [hsum_eq τ hτ]; exact (L_a.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hRHS_bd τ hτ) (norm_nonneg _))
  have hW_mild : ∀ s₁' s₂' : Icc se 0, W_a s₂' - W_a s₁' = ∫ τ in (s₁' : ℝ)..(s₂' : ℝ),
      (bandFlatOpCLM hS hN hlamf_pos H hH_sub (W_a (Set.projIcc se 0 hse τ)) + G_self τ + G_ext τ) := fun s₁' s₂' => by
    have hii1 : IntervalIntegrable (fun τ => Aop τ (U (Set.projIcc se 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ))
        volume se (s₁' : ℝ) := (hRHS_int.mono_set (uIcc_subset_Icc (left_mem_Icc.mpr hse) s₁'.2)).intervalIntegrable
    have hii12 : IntervalIntegrable (fun τ => Aop τ (U (Set.projIcc se 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ))
        volume (s₁' : ℝ) (s₂' : ℝ) := (hRHS_int.mono_set (uIcc_subset_Icc s₁'.2 s₂'.2)).intervalIntegrable
    have hU_diff : U s₂' - U s₁' = ∫ τ in (s₁' : ℝ)..(s₂' : ℝ),
        (Aop τ (U (Set.projIcc se 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ)) := by
      rw [hU_mild s₂', hU_mild s₁', add_sub_add_left_eq_sub, sub_eq_iff_eq_add']
      exact (intervalIntegral.integral_add_adjacent_intervals hii1 hii12).symm
    change L_a (U s₂') - L_a (U s₁') = _
    rw [← map_sub, hU_diff, ← L_a.intervalIntegral_comp_comm hii12]
    exact intervalIntegral.integral_congr fun τ hτ => (hsum_eq τ (uIcc_subset_Icc s₁'.2 s₂'.2 hτ)).symm
  have hγ_small : 2 * (K_γ * lv.L ^ (-22 : ℝ)) / c₀ ≤ lv.h lamf := by
    have hL10 : lv.L ≤ lv.L ^ (10 : ℕ) := le_self_pow₀ hL1 (by norm_num)
    have h22_12 : lv.L ^ (-22 : ℝ) * lv.L ^ (12 : ℕ) = (lv.L ^ (10 : ℕ))⁻¹ := by
      rw [← Real.rpow_natCast lv.L 12, ← Real.rpow_add hLpos,
        show (-22 : ℝ) + ((12 : ℕ) : ℝ) = -((10 : ℕ) : ℝ) by norm_num, Real.rpow_neg hLpos.le, Real.rpow_natCast]
    have hprod : 3 * K_γ ≤ lv.L ^ (10 : ℕ) * (c₀ * S.lamC) :=
      ((div_le_iff₀ (by positivity)).1 hL_γ).trans (mul_le_mul_of_nonneg_right hL10 (by positivity))
    change 2 * (K_γ * lv.L ^ (-22 : ℝ)) / c₀ ≤ lamf / lv.L ^ (12 : ℕ)
    rw [div_le_div_iff₀ hc₀_pos (pow_pos hLpos 12)]
    calc 2 * (K_γ * lv.L ^ (-22 : ℝ)) * lv.L ^ (12 : ℕ)
        = 2 * K_γ * (lv.L ^ (-22 : ℝ) * lv.L ^ (12 : ℕ)) := by ring
      _ = 2 * K_γ / lv.L ^ (10 : ℕ) := by rw [h22_12, div_eq_mul_inv]
      _ ≤ (2 / 3 : ℝ) * S.lamC * c₀ := by rw [div_le_iff₀ (pow_pos hLpos 10)]; linarith
      _ ≤ lamf * c₀ := mul_le_mul_of_nonneg_right hlamf_ge23 hc₀_pos.le
  have hEn := bandH_weighted_energy_bound hS hN hlamf_pos hh_pos hse hc₀_pos hC₀c_pos
    (by positivity) (by positivity) (mul_nonneg (norm_nonneg _) hMRHS)
    hcoerc hγ_small W_a G_self G_ext hG_m hG_bd hW_mild
    (fun τ hτ => (hG_spec τ hτ).2.1) (fun τ hτ => (hG_spec τ hτ).2.2) s
  have hWa_se : W_a ⟨se, left_mem_Icc.mpr hse⟩ = L_a U_I := by
    have hUlift_H : L_a U_lift = 0 := by
      apply WithLp.ofLp_injective; funext n
      have hnotAp : n.1 ∉ Ap := fun hmem => hAp_notH n.1 hmem n.2
      have hz := hUlift_supp.2 ⟨n.1, hH_sub n.2⟩ hnotAp
      have hdxz : ∀ k : ℕ, (fullGalDxPowCLM N K i k U_lift).2 ⟨n.1, hH_sub n.2⟩ = 0 := by
        intro k
        induction k with
        | zero => exact hz
        | succ k ih =>
          rw [fullGalDxPowCLM_succ]
          change (((n.1 : ℝ) / (N : ℝ)) • ((fullGalDxPowCLM N K i k U_lift).2 ⟨n.1, hH_sub n.2⟩).2,
            (-((n.1 : ℝ) / (N : ℝ))) • ((fullGalDxPowCLM N K i k U_lift).2 ⟨n.1, hH_sub n.2⟩).1) = 0
          rw [ih, Prod.fst_zero, Prod.snd_zero, smul_zero, smul_zero]; rfl
      apply WithLp.ofLp_injective; apply Prod.ext
      · change wtdH1DCLM hP i ((fullGalDxPowCLM N K i a U_lift).2 ⟨n.1, hH_sub n.2⟩).1 = 0
        rw [hdxz a, Prod.fst_zero, map_zero]
      · change wtdH1DCLM hP i ((fullGalDxPowCLM N K i a U_lift).2 ⟨n.1, hH_sub n.2⟩).2 = 0
        rw [hdxz a, Prod.snd_zero, map_zero]
    change L_a (U ⟨se, left_mem_Icc.mpr hse⟩) = L_a U_I
    rw [hU_mild ⟨se, left_mem_Icc.mpr hse⟩, intervalIntegral.integral_same, add_zero, map_add, hUlift_H, add_zero]
  have hInit_bd : √(π * (N : ℝ)) * ‖L_a U_I‖ ≤ Mφ * A₁ := by
    have hsq : π * (N : ℝ) * ‖L_a U_I‖ ^ 2 ≤ (Mφ * A₁) ^ 2 := by
      have h1 : π * (N : ℝ) * ‖L_a U_I‖ ^ 2 ≤ fullGalWtdDxSq hP N K i a U_I := by
        unfold fullGalWtdDxSq
        have h0_nn : 0 ≤ if a = 0 then 2 * π * (N : ℝ) * ‖wtdH1DCLM hP i U_I.1‖ ^ 2 else 0 := by split_ifs <;> positivity
        refine le_trans ?_ (le_add_of_nonneg_left h0_nn)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [PiLp.norm_sq_eq_of_L2]
        let F' : ℕ → ℝ := fun n =>
          if h : n ∈ Finset.Icc 1 K then
            ((n : ℝ) / (N : ℝ)) ^ (2 * a) * (‖wtdH1DCLM hP i (U_I.2 ⟨n, h⟩).1‖ ^ 2 + ‖wtdH1DCLM hP i (U_I.2 ⟨n, h⟩).2‖ ^ 2)
          else 0
        have hL1' : (∑ n : {n : ℕ // n ∈ H}, ‖L_a U_I n‖ ^ 2) = ∑ n ∈ H, F' n := by
          rw [Finset.univ_eq_attach, ← Finset.sum_attach H]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [WithLp.prod_norm_sq_eq_of_L2]; dsimp only [F']; rw [dite_eq_left (hH_sub n.2)]
          exact fullGalDxPowCLM_mode_wtd_norm_sq hP N K i a U_I ⟨n.1, hH_sub n.2⟩
        have hR1' : (∑ n : {n : ℕ // n ∈ Finset.Icc 1 K},
              ((n.1 : ℝ) / (N : ℝ)) ^ (2 * a) * (‖wtdH1DCLM hP i (U_I.2 n).1‖ ^ 2 + ‖wtdH1DCLM hP i (U_I.2 n).2‖ ^ 2)) =
            ∑ n ∈ Finset.Icc 1 K, F' n := by
          rw [Finset.univ_eq_attach, ← Finset.sum_attach (Finset.Icc 1 K)]
          refine Finset.sum_congr rfl fun n _ => by dsimp only [F']; rw [dite_eq_left n.2]
        rw [hL1', hR1']
        exact Finset.sum_le_sum_of_subset_of_nonneg hH_sub fun n hn _ => by dsimp only [F']; rw [dite_eq_left hn]; positivity
      have h2 : fullGalWtdDxSq hP N K i a U_I ≤ Mφ ^ 2 * fullGalDxySq hlo hlt N K i a 0 U_I := by
        rw [fullGalWtdDxSq_eq_L2_sq hP hN hi1 a U_I]
        have h3 := fullGalWFun_inner_eq hP hN U_I U_I a 0 (Nat.zero_le i)
        rw [fullGalDerivToL2CLM_inner_self] at h3
        rw [← h3, show cylMeasure (N : ℝ) S.P = cylMeas (N : ℝ) S.P.lo S.P.hi from rfl, ← integral_const_mul]
        have hcyl : cylMeas (N : ℝ) S.P.lo S.P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
          rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
        refine integral_mono_ae
          ((wtdFn_fullGalWFun_memLp_and_norm_sq hP hN hi1 U_I a).1.integrable_sq.congr
            (Eventually.of_forall fun _ => by unfold fullGalWFun; rfl))
          (((fullGalWFun_memLp hlo hlt N U_I a 0 (Nat.zero_le i)).integrable_sq.congr
            (Eventually.of_forall fun _ => by ring)).const_mul _) ?_
        rw [hcyl]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
        unfold wtdFn fullGalWFun
        have hs1 : |Real.sign q.2| ≤ 1 := by
          rcases lt_trichotomy q.2 0 with h | h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
        have hφ2 : (Real.sign q.2 * S.P.φ q.2) ^ 2 ≤ Mφ ^ 2 := by
          rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          rw [abs_mul]; exact (mul_le_mul hs1 (hφ_bd q.2 hq.2) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        calc (Real.sign q.2 * S.P.φ q.2 * fullGalSynth N K i (fullGalDxPowCLM N K i a U_I) q) ^ 2
            = (Real.sign q.2 * S.P.φ q.2) ^ 2 *
                (fullGalSynth N K i (fullGalDxPowCLM N K i a U_I) q * fullGalSynth N K i (fullGalDxPowCLM N K i a U_I) q) := by ring
          _ ≤ Mφ ^ 2 * (fullGalSynth N K i (fullGalDxPowCLM N K i a U_I) q * fullGalSynth N K i (fullGalDxPowCLM N K i a U_I) q) :=
              mul_le_mul_of_nonneg_right hφ2 (mul_self_nonneg _)
      have h3 : fullGalDxySq hlo hlt N K i a 0 U_I ≤ A₁ ^ 2 :=
        (fullGalDxySq_le_hmJSq hlo hlt (by omega) (Nat.zero_le i) U_I).trans
          ((fullGalHmJSq_iff_hmLeJ hP hN hi1 le_rfl U_I hA1).1 hUI_hm)
      calc π * (N : ℝ) * ‖L_a U_I‖ ^ 2 ≤ Mφ ^ 2 * fullGalDxySq hlo hlt N K i a 0 U_I := h1.trans h2
        _ ≤ Mφ ^ 2 * A₁ ^ 2 := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
        _ = (Mφ * A₁) ^ 2 := by ring
    have hsq' : (√(π * (N : ℝ)) * ‖L_a U_I‖) ^ 2 ≤ (Mφ * A₁) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hsq
    nlinarith only [hsq', mul_nonneg hsq_pos.le (norm_nonneg (L_a U_I)), mul_nonneg hMφ_pos.le hA1]
  rw [hWa_se] at hEn
  have hmul := mul_le_mul_of_nonneg_left hEn hsq_pos.le
  have hsimp : √(π * (N : ℝ)) * (2 * C₀_c / (c₀ * lv.h lamf) *
        ((K_ext_v * lv.L ^ (-22 : ℝ) * V_max + C_cr * ε * Y_i + Mφ * A₂) / √(π * (N : ℝ)))) =
      (2 * C₀_c / c₀) * (lv.h lamf)⁻¹ * (K_ext_v * lv.L ^ (-22 : ℝ) * V_max + C_cr * ε * Y_i + Mφ * A₂) := by
    calc √(π * (N : ℝ)) * (2 * C₀_c / (c₀ * lv.h lamf) *
            ((K_ext_v * lv.L ^ (-22 : ℝ) * V_max + C_cr * ε * Y_i + Mφ * A₂) / √(π * (N : ℝ))))
        = (2 * C₀_c / c₀) * (lv.h lamf)⁻¹ * (K_ext_v * lv.L ^ (-22 : ℝ) * V_max + C_cr * ε * Y_i + Mφ * A₂) *
            (√(π * (N : ℝ)) / √(π * (N : ℝ))) := by
          rw [div_mul_eq_div_div, div_eq_mul_inv (2 * C₀_c / c₀)]; ring
      _ = (2 * C₀_c / c₀) * (lv.h lamf)⁻¹ * (K_ext_v * lv.L ^ (-22 : ℝ) * V_max + C_cr * ε * Y_i + Mφ * A₂) := by
          rw [div_self hsq_pos.ne', mul_one]
  have hord : exp (-lv.h lamf * ((s : ℝ) - se)) * (√(π * (N : ℝ)) * ‖W_a s‖) =
      √(π * (N : ℝ)) * (exp (-lv.h lamf * ((s : ℝ) - se)) * ‖W_a s‖) := by ring
  have hcoef_h : (2 * C₀_c / c₀) * (lv.h lamf)⁻¹ ≤ K_h * lv.L ^ (12 : ℝ) := by
    rw [hKh_eq, mul_assoc]; exact mul_le_mul_of_nonneg_left hh_inv_le (by positivity)
  have hRHS_pos : 0 ≤ K_ext_v * lv.L ^ (-22 : ℝ) * V_max + C_cr * ε * Y_i + Mφ * A₂ := by positivity
  calc exp (-lv.h lamf * ((s : ℝ) - se)) * (√(π * (N : ℝ)) * ‖L_a (U s)‖)
      ≤ √(C₀_c / c₀) * (√(π * (N : ℝ)) * ‖L_a U_I‖) +
          (2 * C₀_c / c₀) * (lv.h lamf)⁻¹ * (K_ext_v * lv.L ^ (-22 : ℝ) * V_max + C_cr * ε * Y_i + Mφ * A₂) := by
        change exp (-lv.h lamf * ((s : ℝ) - se)) * (√(π * (N : ℝ)) * ‖W_a s‖) ≤ _; linarith
    _ ≤ √(C₀_c / c₀) * (Mφ * A₁) +
          K_h * lv.L ^ (12 : ℝ) * (K_ext_v * lv.L ^ (-22 : ℝ) * V_max + C_cr * ε * Y_i + Mφ * A₂) :=
        add_le_add (mul_le_mul_of_nonneg_left hInit_bd (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_right hcoef_h hRHS_pos)
    _ = _ := by ring

/-- **Step 4A (`(e:vhigh)`):** Uniform-in-`K` horizontal weighted energy bound on `U`!
For `V_max = max_{s ∈ J} exp(-h(s-se)) √(fullGalWtdHorizSq i (U s))` and
`Y_i = max_{s ∈ J} exp(-h(s-se)) √(fullGalHmJSq i i (U s))`,
`V_max ≤ C_vh * (lv.L ^ (24.5 : ℝ) * (A₁ + A₂) + lv.L ^ (12 : ℝ) * ε * Y_i)`. -/
lemma galerkin_vhigh_bound (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (m : ℕ) (hm : 8 ≤ m) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (C_gal : ℝ) (hCgal : 1 ≤ C_gal) :
    ∃ (C_vh L_vh : ℝ), 1 ≤ C_vh ∧ 2 ≤ L_vh ∧
      ∀ {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {N K i : ℕ} {Ap : Finset ℕ} {rf : LateRefData} {ε : ℝ},
        L_vh ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv →
        1 ≤ N → 3 * N / 2 ≤ K → (i = m - 1 ∨ i = m) → ApStrict S lv lamf N Ap →
        0 ≤ ε → ε ≤ 1 / lv.L ^ 28 →
        rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ ε →
        ∀ (hse : lv.se lamf ≤ 0)
          (Aop : ℝ → FullGalH S.P.lo S.P.hi K i →L[ℝ] FullGalH S.P.lo S.P.hi K i)
          (M_A : ℝ) (U_I U_lift : FullGalH S.P.lo S.P.hi K i) (F : ℝ → ℝ × ℝ → ℝ)
          (U : C(Icc (lv.se lamf) 0, FullGalH S.P.lo S.P.hi K i))
          (A₁ A₂ V_max Y_i : ℝ),
          0 ≤ M_A → 0 ≤ A₁ → 0 ≤ A₂ → 0 ≤ V_max → 0 ≤ Y_i →
          (∀ s ∈ Icc (lv.se lamf) 0, ‖Aop s‖ ≤ M_A) →
          (∀ V : FullGalH S.P.lo S.P.hi K i,
            AEStronglyMeasurable (fun s => Aop s V) (volume.restrict (Icc (lv.se lamf) 0))) →
          (∀ s ∈ Icc (lv.se lamf) 0, ∀ V : FullGalH S.P.lo S.P.hi K i,
            Aop s V = fullGalProj S.P.lo S.P.hi N K i
              (fun p => linF ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K i V) p -
                rf.cr s p * dxFn (fullGalSynth N K i V) p)) →
          (U_lift.1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ Ap → U_lift.2 n = 0) →
          Src N S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F →
          (∀ s : Icc (lv.se lamf) 0, U s = (U_I + U_lift) + ∫ τ in (lv.se lamf)..(s : ℝ),
            (Aop τ (U (Set.projIcc (lv.se lamf) 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ))) →
          HmLe (N : ℝ) S.P i (fullGalSynth N K i U_I) A₁ →
          (∀ s ∈ Icc (lv.se lamf) 0, HmLe (N : ℝ) S.P i (F s) (A₂ * lv.Omega lamf (lv.se lamf) s)) →
          (∀ s : Icc (lv.se lamf) 0,
            HmLe (N : ℝ) S.P 0 (wtdFn S.P (fullGalSynth N K i (U s)))
              (C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂) * lv.Omega lamf (lv.se lamf) s)) →
          (∀ s : Icc (lv.se lamf) 0,
            exp (-lv.h lamf * ((s : ℝ) - lv.se lamf)) * √(fullGalWtdHorizSq hS.strip N K i i (U s)) ≤ V_max) →
          (∀ s : Icc (lv.se lamf) 0,
            exp (-lv.h lamf * ((s : ℝ) - lv.se lamf)) * √(fullGalHmJSq hS.strip.lo_pos hS.strip.lo_lt_hi N K i i i (U s)) ≤ Y_i) →
          (∀ s : Icc (lv.se lamf) 0,
            exp (-lv.h lamf * ((s : ℝ) - lv.se lamf)) * √(fullGalWtdHorizSq hS.strip N K i i (U s)) ≤
              C_vh * (lv.L ^ (24.5 : ℝ) * (A₁ + A₂) + lv.L ^ (12 : ℝ) * ε * Y_i) + (1 / 2 : ℝ) * V_max) := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hσ : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨L_lam, hLam⟩ := tuned_lamf_ge_two_thirds hS
  obtain ⟨_, C₁_gap, L_gap, _, _, _, hGap⟩ := Terminal.tuned_gap hS
  obtain ⟨c₀, C₀_c, hc₀_pos, hC₀c_pos, hCoerc⟩ := bandCoercOpH_coercive hS
  obtain ⟨C_U, C_nl, hCU_pos, hCnl_pos, hSelf⟩ := high_self_transport_inner_le hS
  obtain ⟨C_rf, L_rf, hCrf1, hLrf2, hRf⟩ := rec_rf_bounds ϱ hS m hm C₀ hC₀
  obtain ⟨C_cr, hCcr_pos, hCr⟩ := rough_comm_mixed_and_wtd_le hP m hm
  have hMul1 := hmLeRaw_mul_hm hlo hlt (m := m - 1) (by omega)
  have hMul2 := hmLeRaw_mul_hm hlo hlt (m := m) (by omega)
  obtain ⟨Mφ0, hMφ0⟩ := (isCompact_symE hlo (hi := S.P.hi)).exists_bound_of_continuousOn hP.φ_smooth.continuous.continuousOn
  obtain ⟨Mφ, hMφ_eq⟩ : ∃ x : ℝ, x = max Mφ0 1 := ⟨_, rfl⟩
  have hMφ_pos : 0 < Mφ := by rw [hMφ_eq]; exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ_bd : ∀ y ∈ S.P.E, |S.P.φ y| ≤ Mφ := fun y hy => by
    rw [hMφ_eq]; exact (show |S.P.φ y| ≤ Mφ0 by simpa [Real.norm_eq_abs] using hMφ0 y hy).trans (le_max_left _ _)
  obtain ⟨K_γ, hKγ_eq⟩ : ∃ x : ℝ, x = (C_U + C_nl / ((2 / 3 : ℝ) * S.lamC)) * C_rf := ⟨_, rfl⟩
  have hKγ_pos : 0 < K_γ := by rw [hKγ_eq]; positivity
  obtain ⟨K_ext_v, hKextv_eq⟩ : ∃ x : ℝ, x = ((3 / 2 : ℝ) * C_rf + (2 : ℝ) ^ m * C_rf + C_rf) := ⟨_, rfl⟩
  have hKextv_pos : 0 < K_ext_v := by rw [hKextv_eq]; positivity
  obtain ⟨K_h, hKh_eq⟩ : ∃ x : ℝ, x = (2 * C₀_c / c₀) * (3 / (2 * S.lamC)) := ⟨_, rfl⟩
  have hKh_pos : 0 < K_h := by rw [hKh_eq]; positivity
  obtain ⟨K_abs, hKabs_eq⟩ : ∃ x : ℝ, x = ((m + 1 : ℕ) : ℝ) * K_h * K_ext_v := ⟨_, rfl⟩
  have hKabs_pos : 0 < K_abs := by rw [hKabs_eq]; positivity
  obtain ⟨C_vh, hCvh_eq⟩ : ∃ x : ℝ, x = max 1 (((m + 1 : ℕ) : ℝ) *
      ((3 / 2 : ℝ) ^ m * C_gal + √(C₀_c / c₀) * Mφ + K_h * (Mφ + C_cr))) := ⟨_, rfl⟩
  have hCvh1 : 1 ≤ C_vh := by rw [hCvh_eq]; exact le_max_left _ _
  obtain ⟨L_vh, hLvh_eq⟩ : ∃ x : ℝ, x = max (max (max L_lam L_gap) (max L_rf 2))
      (max (max (6 * C₁_gap / S.lamC + 1) (3 * K_γ / (c₀ * S.lamC) + 1)) (2 * K_abs + 1)) := ⟨_, rfl⟩
  have hLvh2 : 2 ≤ L_vh := by rw [hLvh_eq]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  refine ⟨C_vh, L_vh, hCvh1, hLvh2, ?_⟩
  intro lv lamf q Pv N K i Ap rf ε hL hLv hT hN hK hi hAp hε0 hε28 hOK hse Aop M_A U_I U_lift F U A₁ A₂ V_max Y_i
    hMA hA1 hA2 hVmax hYi hAop_bd hAop_sot hAop_eq hUlift_supp hF_src hU_mild hUI_hm hF_hm hU_wtd0 hVmax_bd hYi_bd s
  have hi1 : 1 ≤ i := by omega
  have hi2 : 2 ≤ i := by omega
  have hL2 : 2 ≤ lv.L := hLvh2.trans hL
  have hL1 : 1 ≤ lv.L := by linarith
  have hLpos : 0 < lv.L := by linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hsq_pos : 0 < √(π * (N : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hlamf_ge23 : 2 / 3 * S.lamC ≤ lamf :=
    hLam.2 ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (by rw [← hLvh_eq]; exact hL)) hT
  have hlamf_pos : 0 < lamf := by linarith
  have hlamf_54 : (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lamf :=
    (hGap lv.L lamf q Pv ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans
      (by rw [← hLvh_eq]; exact hL)) hT).2.2.2
  have hh_pos : 0 < lv.h lamf := by unfold Level.h; positivity
  have hh_inv_le : (lv.h lamf)⁻¹ ≤ (3 / (2 * S.lamC)) * lv.L ^ (12 : ℝ) := by
    unfold Level.h
    rw [inv_div, div_le_iff₀ hlamf_pos, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h1 : (3 / (2 * S.lamC)) * ((2 / 3 : ℝ) * S.lamC) = 1 := by field_simp [hσ.ne']
    have h2 : 1 ≤ (3 / (2 * S.lamC)) * lamf := by nlinarith [h1, hlamf_ge23]
    calc lv.L ^ 12 = 1 * lv.L ^ 12 := (one_mul _).symm
      _ ≤ ((3 / (2 * S.lamC)) * lamf) * lv.L ^ 12 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (3 / (2 * S.lamC)) * lv.L ^ 12 * lamf := by ring
  let se := lv.se lamf
  set H := bandHFinset N K
  have hH_sub := bandHFinset_subset_Icc N K
  have hcoerc := hCoerc (K := K) hN hlamf_pos hlamf_54
  -- Bound the `H`-band norm of `fullGalDxPowCLM a (U s)` for each `a ≤ i` via `bandH_weighted_energy_bound`!
  have hLrf_le : L_rf ≤ lv.L := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans
    (by rw [← hLvh_eq]; exact hL)
  have hμ0 : 0 < (lv.L ^ 12)⁻¹ := by positivity
  have hμ : (lv.L ^ 12)⁻¹ < 1 / 4 := by
    have h4 : (4 : ℝ) < lv.L ^ 12 := by
      have : (2 : ℝ) ^ 12 ≤ lv.L ^ 12 := pow_le_pow_left₀ (by norm_num) hL2 12
      norm_num at this; linarith
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)]; linarith
  have hAp_notH : ∀ n ∈ Ap, n ∉ H := (apStrict_subset_T_union_Opos hS hN hLpos hlamf_ge23 hμ0 hμ hK hAp).2.1
  -- Set up measurability & uniform norm bound for `τ ↦ Aop τ (U (projIcc τ)) + fullGalProj (F τ)`
  have hΩ_pos : ∀ τ : ℝ, 0 < lv.Omega lamf se τ := fun _ => by unfold Level.Omega; positivity
  let Ω_max : ℝ := lv.Omega lamf se 0
  have hΩ_le : ∀ τ ∈ Icc se 0, lv.Omega lamf se τ ≤ Ω_max := fun τ hτ => by
    unfold Level.Omega; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hh_pos.le)
  have hF_proj_m : AEStronglyMeasurable (fun τ => fullGalProj S.P.lo S.P.hi N K i (F τ)) (volume.restrict (Icc se 0)) :=
    aestronglyMeasurable_fullGalProj hP hN hi1 measurableSet_Icc (mul_nonneg hA2 (hΩ_pos 0).le)
      (fun τ hτ => hF_src.cont τ hτ)
      (fun τ hτ => hmLeRaw_mono_bound (mul_nonneg hA2 (hΩ_pos τ).le) (mul_le_mul_of_nonneg_left (hΩ_le τ hτ) hA2) (hF_hm τ hτ))
      (fun p hp => hF_src.meas p hp)
  have hA_m := aestronglyMeasurable_sot_apply hse hMA Aop hAop_sot hAop_bd U
  obtain ⟨MU, hMU⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc se 0)
    (f := fun τ => U (Set.projIcc se 0 hse τ)) (U.continuous.comp continuous_projIcc).continuousOn
  obtain ⟨C_pr, hCpr_pos, hPr⟩ := fullGalProj_props hP i hi1
  have hF_proj_bd : ∀ τ ∈ Icc se 0, ‖fullGalProj S.P.lo S.P.hi N K i (F τ)‖ ≤ √C_pr / √(π * (N : ℝ)) * (A₂ * Ω_max) :=
    fun τ hτ => (hPr hN (mul_nonneg hA2 (hΩ_pos 0).le) (hF_src.cont τ hτ)
      (hmLeRaw_mono_bound (mul_nonneg hA2 (hΩ_pos τ).le) (mul_le_mul_of_nonneg_left (hΩ_le τ hτ) hA2) (hF_hm τ hτ))).2.2.2
  have hRHS_m : AEStronglyMeasurable
      (fun τ => Aop τ (U (Set.projIcc se 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ))
      (volume.restrict (Icc se 0)) := hA_m.add hF_proj_m
  set M_RHS : ℝ := M_A * max MU 0 + √C_pr / √(π * (N : ℝ)) * (A₂ * Ω_max)
  have hRHS_bd : ∀ τ ∈ Icc se 0,
      ‖Aop τ (U (Set.projIcc se 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ)‖ ≤ M_RHS := fun τ hτ => by
    calc _ ≤ ‖Aop τ (U (Set.projIcc se 0 hse τ))‖ + ‖fullGalProj S.P.lo S.P.hi N K i (F τ)‖ := norm_add_le _ _
      _ ≤ M_A * max MU 0 + √C_pr / √(π * (N : ℝ)) * (A₂ * Ω_max) :=
          add_le_add (((Aop τ).le_opNorm _).trans (mul_le_mul (hAop_bd τ hτ)
            ((hMU τ hτ).trans (le_max_left _ _)) (norm_nonneg _) hMA)) (hF_proj_bd τ hτ)
  have hRHS_int : IntegrableOn (fun τ => Aop τ (U (Set.projIcc se 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ))
      (Icc se 0) volume := by
    refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_RHS)).mono' hRHS_m ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact hRHS_bd τ hτ
  -- Mode-by-mode `H`-band bound for each `a ≤ i` via `galerkin_vhigh_bandH_a`:
  have hΩmax_nn : 0 ≤ Ω_max := (hΩ_pos 0).le
  have hMRHS_nn : 0 ≤ M_RHS := by dsimp only [M_RHS]; positivity
  have hL_γ : 3 * K_γ / (c₀ * S.lamC) ≤ lv.L := by
    have : 3 * K_γ / (c₀ * S.lamC) + 1 ≤ lv.L :=
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (by rw [← hLvh_eq]; exact hL)
    linarith
  have hMulI : ∃ C_hm > 0, ∀ (N' : ℕ), 1 ≤ N' → ∀ (g f : ℝ × ℝ → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      PerXRaw (N' : ℝ) g → ContinuousOn g (univ ×ˢ symE S.P.lo S.P.hi) → HmLeRaw (N' : ℝ) S.P.lo S.P.hi i g A →
      PerXRaw (N' : ℝ) f → ContinuousOn f (univ ×ˢ symE S.P.lo S.P.hi) → HmLeRaw (N' : ℝ) S.P.lo S.P.hi i f B →
      HmLeRaw (N' : ℝ) S.P.lo S.P.hi i (fun q => g q * f q) (C_hm * A * B) := by
    rcases hi with rfl | rfl; exact hMul1; exact hMul2
  have hBandH_a : ∀ a ≤ i,
      exp (-lv.h lamf * ((s : ℝ) - se)) *
        (√(π * (N : ℝ)) * ‖fullGalToModeVec hP K i H hH_sub (fullGalDxPowCLM N K i a (U s))‖) ≤
        √(C₀_c / c₀) * Mφ * A₁ +
        K_h * lv.L ^ (12 : ℝ) * (K_ext_v * lv.L ^ (-22 : ℝ) * V_max + C_cr * ε * Y_i + Mφ * A₂) :=
    fun a ha => galerkin_vhigh_bandH_a ϱ hS hm hN hi ha hL1 hLpos hlamf_ge23 hlamf_pos hh_pos
      hc₀_pos hC₀c_pos hCU_pos hCnl_pos hCrf1 hCcr_pos hMφ_pos hφ_bd hKγ_eq hKextv_eq hKh_eq
      hL_γ hh_inv_le hε0 hA1 hA2 hVmax hYi hMRHS_nn hOK hse hcoerc hAp_notH hSelf hMulI
      Aop U_I U_lift F U hAop_eq hUlift_supp hF_src hU_mild hUI_hm hF_hm hVmax_bd hYi_bd
      hRHS_m hRHS_bd hRHS_int
      (fun τ hτ => hRf hLrf_le hLv hT hN hi hε0 hε28 hOK τ hτ)
      (fun τ hτ V => (hCr hN hi hε0 (hOK.cr_bd τ hτ) V).2 a ha) s
  -- Low-mode `L²` bound from `(e:terminallow)` (`hU_wtd0`):
  have hwtd0_le : exp (-lv.h lamf * ((s : ℝ) - se)) * √(fullGalWtdDxSq hP N K i 0 (U s)) ≤
      C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂) := by
    have h1 := hU_wtd0 s
    have hsq : fullGalWtdDxSq hP N K i 0 (U s) ≤ (C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂) * lv.Omega lamf se s) ^ 2 := by
      rw [fullGalWtdDxSq_eq_L2_sq hP hN hi1 0 (U s), fullGalDxPowCLM_zero]
      have hΩs_nn : 0 ≤ lv.Omega lamf se s := (hΩ_pos s).le
      exact (L2_sq_of_hmLe0 hP hN (by positivity) h1).2
    have hΩs_nn : 0 ≤ lv.Omega lamf se s := (hΩ_pos s).le
    have hrt : √(fullGalWtdDxSq hP N K i 0 (U s)) ≤ C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂) * lv.Omega lamf se s := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂) * lv.Omega lamf se s)]
      exact Real.sqrt_le_sqrt hsq
    have hmul := mul_le_mul_of_nonneg_left hrt (exp_pos (-lv.h lamf * ((s : ℝ) - se))).le
    have hcan : exp (-lv.h lamf * ((s : ℝ) - se)) * (C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂) * lv.Omega lamf se s) =
        C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂) := by
      unfold Level.Omega; rw [← mul_assoc, mul_comm (exp (-lv.h lamf * ((s : ℝ) - se))), mul_assoc, ← exp_add]; simp
    linarith
  -- Sum over `a ∈ range (i + 1)` using `√(∑ x_a) ≤ ∑ √(x_a)`!
  have hsqrt_sum : ∀ (S' : Finset ℕ) (f : ℕ → ℝ), (∀ x ∈ S', 0 ≤ f x) → √(∑ x ∈ S', f x) ≤ ∑ x ∈ S', √(f x) := by
    intro S' f hf
    induction S' using Finset.induction_on with
    | empty => simp
    | @insert a S' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h1 : √(f a + ∑ x ∈ S', f x) ≤ √(f a) + √(∑ x ∈ S', f x) :=
        sqrt_add_le_rec (hf a (Finset.mem_insert_self a S')) (Finset.sum_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx))
      exact h1.trans (add_le_add le_rfl (ih fun x hx => hf x (Finset.mem_insert_of_mem hx)))
  have hterm_a : ∀ a ∈ Finset.range (i + 1),
      exp (-lv.h lamf * ((s : ℝ) - se)) * √(fullGalWtdDxSq hP N K i a (U s)) ≤
        ((3 / 2 : ℝ) ^ m * C_gal + √(C₀_c / c₀) * Mφ + K_h * Mφ) * lv.L ^ (24.5 : ℝ) * (A₁ + A₂) +
        K_h * C_cr * lv.L ^ (12 : ℝ) * ε * Y_i +
        K_h * K_ext_v * lv.L ^ (-10 : ℝ) * V_max := by
    intro a ha
    have ha_le : a ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have hsplit := fullGalWtdDxSq_split_low_high hP hN a (U s)
    have hrt : √(fullGalWtdDxSq hP N K i a (U s)) ≤
        (3 / 2 : ℝ) ^ a * √(fullGalWtdDxSq hP N K i 0 (U s)) +
        √(π * (N : ℝ)) * ‖fullGalToModeVec hP K i H hH_sub (fullGalDxPowCLM N K i a (U s))‖ := by
      calc √(fullGalWtdDxSq hP N K i a (U s))
          ≤ √((3 / 2 : ℝ) ^ (2 * a) * fullGalWtdDxSq hP N K i 0 (U s) +
              π * (N : ℝ) * ‖fullGalToModeVec hP K i H hH_sub (fullGalDxPowCLM N K i a (U s))‖ ^ 2) :=
            Real.sqrt_le_sqrt hsplit
        _ ≤ √((3 / 2 : ℝ) ^ (2 * a) * fullGalWtdDxSq hP N K i 0 (U s)) +
            √(π * (N : ℝ) * ‖fullGalToModeVec hP K i H hH_sub (fullGalDxPowCLM N K i a (U s))‖ ^ 2) :=
            sqrt_add_le_rec (mul_nonneg (by positivity) (fullGalWtdDxSq_nonneg hP N K i 0 _)) (by positivity)
        _ = (3 / 2 : ℝ) ^ a * √(fullGalWtdDxSq hP N K i 0 (U s)) +
            √(π * (N : ℝ)) * ‖fullGalToModeVec hP K i H hH_sub (fullGalDxPowCLM N K i a (U s))‖ := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              show (3 / 2 : ℝ) ^ (2 * a) = ((3 / 2 : ℝ) ^ a) ^ 2 by rw [← pow_mul, mul_comm],
              Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg _)]
    have hmul := mul_le_mul_of_nonneg_left hrt (exp_pos (-lv.h lamf * ((s : ℝ) - se))).le
    have hpow_32 : (3 / 2 : ℝ) ^ a ≤ (3 / 2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
    have h1_le_L245 : (1 : ℝ) ≤ lv.L ^ (24.5 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    have hL12_le_L245 : lv.L ^ (12 : ℝ) ≤ lv.L ^ (24.5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hL12_m22 : lv.L ^ (12 : ℝ) * lv.L ^ (-22 : ℝ) = lv.L ^ (-10 : ℝ) := by
      rw [← Real.rpow_add hLpos]; norm_num
    have hbH := hBandH_a a ha_le
    have hlow_term : (3 / 2 : ℝ) ^ a * (exp (-lv.h lamf * ((s : ℝ) - se)) * √(fullGalWtdDxSq hP N K i 0 (U s))) ≤
        (3 / 2 : ℝ) ^ m * C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂) := by
      calc _ ≤ (3 / 2 : ℝ) ^ m * (C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂)) :=
            mul_le_mul hpow_32 hwtd0_le (by positivity) (by positivity)
        _ = _ := by ring
    have hA1_term : √(C₀_c / c₀) * Mφ * A₁ ≤ √(C₀_c / c₀) * Mφ * lv.L ^ (24.5 : ℝ) * (A₁ + A₂) := by
      have h1 : A₁ ≤ lv.L ^ (24.5 : ℝ) * (A₁ + A₂) := by
        simpa using mul_le_mul h1_le_L245 (le_add_of_nonneg_right hA2) hA1 (by positivity)
      exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ √(C₀_c / c₀) * Mφ)).trans_eq (by ring)
    have hA2_term : K_h * lv.L ^ (12 : ℝ) * (Mφ * A₂) ≤ K_h * Mφ * lv.L ^ (24.5 : ℝ) * (A₁ + A₂) := by
      have h1 : lv.L ^ (12 : ℝ) * A₂ ≤ lv.L ^ (24.5 : ℝ) * (A₁ + A₂) :=
        mul_le_mul hL12_le_L245 (le_add_of_nonneg_left hA1) hA2 (by positivity)
      calc K_h * lv.L ^ (12 : ℝ) * (Mφ * A₂) = (K_h * Mφ) * (lv.L ^ (12 : ℝ) * A₂) := by ring
        _ ≤ (K_h * Mφ) * (lv.L ^ (24.5 : ℝ) * (A₁ + A₂)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = K_h * Mφ * lv.L ^ (24.5 : ℝ) * (A₁ + A₂) := by ring
    have hV_term : K_h * lv.L ^ (12 : ℝ) * (K_ext_v * lv.L ^ (-22 : ℝ) * V_max) =
        K_h * K_ext_v * lv.L ^ (-10 : ℝ) * V_max := by
      calc _ = K_h * K_ext_v * (lv.L ^ (12 : ℝ) * lv.L ^ (-22 : ℝ)) * V_max := by ring
        _ = _ := by rw [hL12_m22]
    linarith
  have hsum_all : exp (-lv.h lamf * ((s : ℝ) - se)) * √(fullGalWtdHorizSq hP N K i i (U s)) ≤
      ((m + 1 : ℕ) : ℝ) *
        (((3 / 2 : ℝ) ^ m * C_gal + √(C₀_c / c₀) * Mφ + K_h * Mφ) * lv.L ^ (24.5 : ℝ) * (A₁ + A₂) +
          K_h * C_cr * lv.L ^ (12 : ℝ) * ε * Y_i +
          K_h * K_ext_v * lv.L ^ (-10 : ℝ) * V_max) := by
    have h1 : √(fullGalWtdHorizSq hP N K i i (U s)) ≤ ∑ a ∈ Finset.range (i + 1), √(fullGalWtdDxSq hP N K i a (U s)) :=
      hsqrt_sum (Finset.range (i + 1)) (fun a => fullGalWtdDxSq hP N K i a (U s))
        (fun a _ => fullGalWtdDxSq_nonneg hP N K i a (U s))
    have h2 : exp (-lv.h lamf * ((s : ℝ) - se)) * √(fullGalWtdHorizSq hP N K i i (U s)) ≤
        ∑ a ∈ Finset.range (i + 1), exp (-lv.h lamf * ((s : ℝ) - se)) * √(fullGalWtdDxSq hP N K i a (U s)) := by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    refine h2.trans ((Finset.sum_le_sum hterm_a).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (by omega : i + 1 ≤ m + 1)
  refine hsum_all.trans ?_
  have hKabs_small : ((m + 1 : ℕ) : ℝ) * (K_h * K_ext_v * lv.L ^ (-10 : ℝ)) ≤ 1 / 2 := by
    have h1 : 2 * K_abs ≤ lv.L := by
      have : 2 * K_abs + 1 ≤ lv.L := ((le_max_right _ _).trans (le_max_right _ _)).trans (by rw [← hLvh_eq]; exact hL)
      linarith
    have h2 : lv.L ^ (-10 : ℝ) ≤ lv.L ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    calc ((m + 1 : ℕ) : ℝ) * (K_h * K_ext_v * lv.L ^ (-10 : ℝ))
        = K_abs * lv.L ^ (-10 : ℝ) := by rw [hKabs_eq]; ring
      _ ≤ K_abs * lv.L ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left h2 hKabs_pos.le
      _ = K_abs / lv.L := by rw [Real.rpow_neg_one, div_eq_mul_inv]
      _ ≤ 1 / 2 := by rw [div_le_iff₀ hLpos]; linarith
  have hC1_le : ((m + 1 : ℕ) : ℝ) * ((3 / 2 : ℝ) ^ m * C_gal + √(C₀_c / c₀) * Mφ + K_h * Mφ) ≤ C_vh := by
    rw [hCvh_eq]
    have : 0 ≤ ((m + 1 : ℕ) : ℝ) * (K_h * C_cr) := by positivity
    exact (show ((m + 1 : ℕ) : ℝ) * ((3 / 2 : ℝ) ^ m * C_gal + √(C₀_c / c₀) * Mφ + K_h * Mφ) ≤
      ((m + 1 : ℕ) : ℝ) * ((3 / 2 : ℝ) ^ m * C_gal + √(C₀_c / c₀) * Mφ + K_h * (Mφ + C_cr)) by linarith).trans
      (le_max_right _ _)
  have hC2_le : ((m + 1 : ℕ) : ℝ) * (K_h * C_cr) ≤ C_vh := by
    rw [hCvh_eq]
    have : 0 ≤ ((m + 1 : ℕ) : ℝ) * ((3 / 2 : ℝ) ^ m * C_gal + √(C₀_c / c₀) * Mφ + K_h * Mφ) := by positivity
    exact (show ((m + 1 : ℕ) : ℝ) * (K_h * C_cr) ≤
      ((m + 1 : ℕ) : ℝ) * ((3 / 2 : ℝ) ^ m * C_gal + √(C₀_c / c₀) * Mφ + K_h * (Mφ + C_cr)) by linarith).trans
      (le_max_right _ _)
  have hV_abs := mul_le_mul_of_nonneg_right hKabs_small hVmax
  have hT1 := mul_le_mul_of_nonneg_right hC1_le (by positivity : 0 ≤ lv.L ^ (24.5 : ℝ) * (A₁ + A₂))
  have hT2 := mul_le_mul_of_nonneg_right hC2_le (by positivity : 0 ≤ lv.L ^ (12 : ℝ) * ε * Y_i)
  linarith

/-! ### Section 4: Vertical derivative recovery induction `(e:rawrecover)` (`galerkin_vertical_recovery`) -/

/-- Helper: single `(a, b)` weighted energy decay bound on `J = [se, 0]` via
`hilbert_mild_energy_eq` + `mild_energy_decay_bound`. -/
private lemma dxy_mild_energy_bound {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    {se h B M_RHS : ℝ} (hse : se ≤ 0) (hh : 0 < h) (hB : 0 ≤ B) (hMRHS : 0 ≤ M_RHS)
    (a b : ℕ)
    (U : C(Icc se 0, FullGalH P.lo P.hi K r))
    (V' : ℝ → FullGalH P.lo P.hi K r)
    (hV'_m : AEStronglyMeasurable V' (volume.restrict (Icc se 0)))
    (hV'_bd : ∀ τ ∈ Icc se 0, ‖V' τ‖ ≤ M_RHS)
    (hmild : ∀ s₁ s₂ : Icc se 0, U s₂ - U s₁ = ∫ τ in (s₁ : ℝ)..(s₂ : ℝ), V' τ)
    (hinner_bd : ∀ τ ∈ Icc se 0,
      let Uτ := U (Set.projIcc se 0 hse τ)
      ⟪fullGalDerivToL2CLM hP N K r a b (V' τ),
        fullL2ParsevalM P N K (fullGalDerivToL2CLM hP N K r a b Uτ)⟫ ≤
        B * exp (h * (τ - se)) * √(fullGalDxySq hP.lo_pos hP.lo_lt_hi N K r a b Uτ)) :
    ∀ s : Icc se 0,
      exp (-h * ((s : ℝ) - se)) * √(fullGalDxySq hP.lo_pos hP.lo_lt_hi N K r a b (U s)) ≤
        √(fullGalDxySq hP.lo_pos hP.lo_lt_hi N K r a b (U ⟨se, left_mem_Icc.mpr hse⟩)) + (2 / h) * B := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  let D := fullGalDerivToL2CLM hP N K r a b
  let M := fullL2ParsevalM P N K
  let W : C(Icc se 0, FullL2H P K) := ⟨fun t => D (U t), D.continuous.comp U.continuous⟩
  let W' : ℝ → FullL2H P K := fun τ => D (V' τ)
  have hW'_m : AEStronglyMeasurable W' (volume.restrict (Icc se 0)) := D.continuous.comp_aestronglyMeasurable hV'_m
  have hW'_bd : ∀ τ ∈ Icc se 0, ‖W' τ‖ ≤ ‖D‖ * M_RHS := fun τ hτ =>
    (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hV'_bd τ hτ) (norm_nonneg _))
  have hW_mild : ∀ s₁ s₂ : Icc se 0, W s₂ - W s₁ = ∫ τ in (s₁ : ℝ)..(s₂ : ℝ), W' τ := fun s₁ s₂ => by
    change D (U s₂) - D (U s₁) = _
    rw [← map_sub, hmild s₁ s₂]
    have hint : IntegrableOn V' (Icc se 0) volume := by
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_RHS)).mono' hV'_m ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact hV'_bd τ hτ
    exact (D.intervalIntegral_comp_comm ((hint.mono_set (uIcc_subset_Icc s₁.2 s₂.2)).intervalIntegrable)).symm
  let w : C(Icc se 0, FullL2H P K) :=
    ⟨fun t => exp (-h * ((t : ℝ) - se)) • W t,
      (continuous_exp.comp (continuous_const.mul (continuous_subtypeVal.sub continuous_const))).smul W.continuous⟩
  let w' : ℝ → FullL2H P K := fun τ => -h • w (Set.projIcc se 0 hse τ) + exp (-h * (τ - se)) • W' τ
  have hrule := banach_exp_mild_rule (h := h) hse (mul_nonneg (norm_nonneg D) hMRHS) W W' hW'_m hW'_bd hW_mild
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc se 0)
    (f := fun τ => w (Set.projIcc se 0 hse τ)) (w.continuous.comp continuous_projIcc).continuousOn
  obtain ⟨Me, hMe⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc se 0)
    (f := fun τ => exp (-h * (τ - se))) (by fun_prop : Continuous fun τ => exp (-h * (τ - se))).continuousOn
  have hw'_m : AEStronglyMeasurable w' (volume.restrict (Icc se 0)) :=
    ((w.continuous.comp continuous_projIcc).const_smul (-h)).aestronglyMeasurable.add
      ((by fun_prop : Continuous fun τ => exp (-h * (τ - se))).aestronglyMeasurable.smul hW'_m)
  set Cw' : ℝ := h * max Mw 0 + max Me 0 * (‖D‖ * M_RHS)
  have hw'_bd : ∀ τ ∈ Icc se 0, ‖w' τ‖ ≤ Cw' := fun τ hτ => by
    calc ‖w' τ‖ ≤ ‖-h • w (Set.projIcc se 0 hse τ)‖ + ‖exp (-h * (τ - se)) • W' τ‖ := norm_add_le _ _
      _ = h * ‖w (Set.projIcc se 0 hse τ)‖ + |exp (-h * (τ - se))| * ‖W' τ‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hh, Real.norm_eq_abs]
      _ ≤ h * max Mw 0 + max Me 0 * (‖D‖ * M_RHS) :=
          add_le_add (mul_le_mul_of_nonneg_left ((hMw τ hτ).trans (le_max_left _ _)) hh.le)
            (mul_le_mul ((by simpa [Real.norm_eq_abs] using hMe τ hτ : |exp (-h * (τ - se))| ≤ Me).trans (le_max_left _ _))
              (hW'_bd τ hτ) (norm_nonneg _) (le_max_right _ _))
  let E : ℝ → ℝ := fun τ => ⟪w (Set.projIcc se 0 hse τ), M (w (Set.projIcc se 0 hse τ))⟫
  have hE_eq : ∀ t : Icc se 0,
      E (t : ℝ) = (exp (-h * ((t : ℝ) - se)) * √(fullGalDxySq hlo hlt N K r a b (U t))) ^ 2 := fun t => by
    dsimp only [E, w, W, D, M, ContinuousMap.coe_mk]
    rw [Set.projIcc_of_mem hse t.2, map_smul, inner_smul_left, inner_smul_right, conj_trivial,
      fullGalDerivToL2CLM_inner_self, mul_pow, Real.sq_sqrt (fullGalDxySq_nonneg hlo hlt N K r a b (U t))]
    ring
  have hE_cont : ContinuousOn E (Icc se 0) :=
    ((w.continuous.comp continuous_projIcc).inner (M.continuous.comp (w.continuous.comp continuous_projIcc))).continuousOn
  have hE_nn : ∀ τ ∈ Icc se 0, 0 ≤ E τ := fun τ hτ => by
    have h1 := hE_eq ⟨τ, hτ⟩; dsimp only at h1; rw [h1]; positivity
  have hrule_all : ∀ s₁ s₂ : Icc se 0, w s₂ - w s₁ = ∫ τ in (s₁ : ℝ)..(s₂ : ℝ), w' τ := fun s₁ s₂ => by
    rcases le_total (s₁ : ℝ) (s₂ : ℝ) with hle' | hle'
    · exact hrule s₁ s₂ hle'
    · rw [intervalIntegral.integral_symm, ← hrule s₂ s₁ hle', neg_sub]
  have hineq : ∀ s₁ ∈ Icc se 0, ∀ s₂ ∈ Icc se 0, s₁ ≤ s₂ →
      E s₂ - E s₁ ≤ ∫ τ in s₁..s₂, (-h * E τ + 2 * B * √(E τ)) := by
    intro s₁ hs₁ s₂ hs₂ hle
    have hE1 : E s₁ = ⟪w ⟨s₁, hs₁⟩, M (w ⟨s₁, hs₁⟩)⟫ := by dsimp only [E]; rw [Set.projIcc_of_mem hse hs₁]
    have hE2 : E s₂ = ⟪w ⟨s₂, hs₂⟩, M (w ⟨s₂, hs₂⟩)⟫ := by dsimp only [E]; rw [Set.projIcc_of_mem hse hs₂]
    rw [hE1, hE2, hilbert_mild_energy_eq hse M (fullL2ParsevalM_symm P N K) w w' Cw' (by positivity) hw'_m hw'_bd hrule_all hle]
    rw [← intervalIntegral.integral_const_mul]
    have hintL : IntervalIntegrable (fun τ => 2 * ⟪w' τ, M (w (Set.projIcc se 0 hse τ))⟫) volume s₁ s₂ := by
      have hm : AEStronglyMeasurable (fun τ => 2 * ⟪w' τ, M (w (Set.projIcc se 0 hse τ))⟫) (volume.restrict (Icc se 0)) :=
        (hw'_m.inner (M.continuous.comp (w.continuous.comp continuous_projIcc)).aestronglyMeasurable).const_mul 2
      have hInt : IntegrableOn (fun τ => 2 * ⟪w' τ, M (w (Set.projIcc se 0 hse τ))⟫) (Icc se 0) volume := by
        refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := 2 * Cw' * (‖M‖ * max Mw 0))).mono' hm ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc 2 * |⟪w' τ, M (w (Set.projIcc se 0 hse τ))⟫|
            ≤ 2 * (‖w' τ‖ * ‖M (w (Set.projIcc se 0 hse τ))‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
          _ ≤ 2 * (Cw' * (‖M‖ * max Mw 0)) := mul_le_mul_of_nonneg_left
              (mul_le_mul (hw'_bd τ hτ) ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_left
                ((hMw τ hτ).trans (le_max_left _ _)) (norm_nonneg _))) (norm_nonneg _) (by positivity)) (by norm_num)
          _ = 2 * Cw' * (‖M‖ * max Mw 0) := by ring
      exact (hInt.mono_set (uIcc_subset_Icc hs₁ hs₂)).intervalIntegrable
    have hintR : IntervalIntegrable (fun τ => -h * E τ + 2 * B * √(E τ)) volume s₁ s₂ :=
      (((continuousOn_const.mul hE_cont).add (continuousOn_const.mul hE_cont.sqrt)).mono
        (uIcc_subset_Icc hs₁ hs₂)).intervalIntegrable
    refine intervalIntegral.integral_mono_on hle hintL hintR fun τ hτ => ?_
    have hτJ : τ ∈ Icc se 0 := Icc_subset_Icc hs₁.1 hs₂.2 hτ
    have hsτ_val : ((Set.projIcc se 0 hse τ : Icc se 0) : ℝ) = τ := congrArg Subtype.val (Set.projIcc_of_mem hse hτJ)
    have hEτ_rt : √(E τ) = exp (-h * (τ - se)) * √(fullGalDxySq hlo hlt N K r a b (U (Set.projIcc se 0 hse τ))) := by
      have h1 := hE_eq (Set.projIcc se 0 hse τ)
      rw [hsτ_val] at h1
      rw [h1, Real.sqrt_sq (by positivity)]
    have h_inner : ⟪w' τ, M (w (Set.projIcc se 0 hse τ))⟫ =
        -h * E τ + exp (-2 * h * (τ - se)) * ⟪W' τ, M (W (Set.projIcc se 0 hse τ))⟫ := by
      dsimp only [w', E]
      rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
      have hw_at : w (Set.projIcc se 0 hse τ) = exp (-h * (τ - se)) • W (Set.projIcc se 0 hse τ) := by
        dsimp only [w, ContinuousMap.coe_mk]; rw [hsτ_val]
      conv_lhs => arg 2; arg 2; rw [hw_at, map_smul]
      rw [inner_smul_right, ← mul_assoc, ← exp_add]
      congr 1; congr 1; congr 1; ring
    have hbd := hinner_bd τ hτJ
    have hexp_can : exp (-2 * h * (τ - se)) * (B * exp (h * (τ - se)) *
          √(fullGalDxySq hlo hlt N K r a b (U (Set.projIcc se 0 hse τ)))) = B * √(E τ) := by
      rw [hEτ_rt]
      have h1 : exp (-2 * h * (τ - se)) * exp (h * (τ - se)) = exp (-h * (τ - se)) := by
        rw [← exp_add]; congr 1; ring
      calc _ = B * (exp (-2 * h * (τ - se)) * exp (h * (τ - se))) *
            √(fullGalDxySq hlo hlt N K r a b (U (Set.projIcc se 0 hse τ))) := by ring
        _ = B * (exp (-h * (τ - se)) * √(fullGalDxySq hlo hlt N K r a b (U (Set.projIcc se 0 hse τ)))) := by rw [h1]; ring
    have hstep : ⟪w' τ, M (w (Set.projIcc se 0 hse τ))⟫ ≤ -h * E τ + B * √(E τ) := by
      rw [h_inner]
      dsimp only [W', W, D, M, ContinuousMap.coe_mk]
      have h2 := mul_le_mul_of_nonneg_left hbd (exp_pos (-2 * h * (τ - se))).le
      linarith
    have hE_nonneg := hE_nn τ hτJ
    nlinarith
  intro s
  have hdec := mild_energy_decay_bound hse hh hB hE_cont hE_nn hineq (s : ℝ) s.2
  have hs_eq : √(E (s : ℝ)) = exp (-h * ((s : ℝ) - se)) * √(fullGalDxySq hlo hlt N K r a b (U s)) := by
    rw [hE_eq s, Real.sqrt_sq (by positivity)]
  have hse_eq : √(E se) = √(fullGalDxySq hlo hlt N K r a b (U ⟨se, left_mem_Icc.mpr hse⟩)) := by
    have h1 := hE_eq ⟨se, left_mem_Icc.mpr hse⟩
    simp only [sub_self, mul_zero, exp_zero, one_mul] at h1
    rw [h1, Real.sqrt_sq (Real.sqrt_nonneg _)]
  rw [hs_eq, hse_eq] at hdec
  exact hdec

/-- Helper for `galerkin_vertical_recovery`: single `(a, b)` weighted decay bound on `J = [se, 0]`
splitting `V' τ` into `fullGalFlatOp 0 Uτ` + `fullGalProj rem` and applying smooth/rough commutators
and `transport_top_ibp_le`. Extracted to keep heartbeat budget small. -/
private lemma galerkin_dxy_step_ab (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {m N K i j a b : ℕ} (hm : 8 ≤ m) (hN : 1 ≤ N) (hi : i = m - 1 ∨ i = m)
    (hji : j ≤ i) (hab : a + b ≤ i) (hbj : b ≤ j)
    {lv : Level} {lamf : ℝ} {rf : LateRefData} {C₀ ε C_rf C_cr C_h C_sm_tot I_m A₂ Y_j Y_i B_flat : ℝ}
    (hLpos : 0 < lv.L) (hlamf_pos : 0 < lamf) (hh_pos : 0 < lv.h lamf)
    (hε0 : 0 ≤ ε) (hCrf1 : 1 ≤ C_rf) (hCcr_pos : 0 < C_cr)
    (hCsmtot_eq : C_sm_tot = (1 / 2 + (2 : ℝ) ^ m + 1) * C_rf)
    (h2_div_h : 2 / lv.h lamf ≤ C_h * lv.L ^ (12 : ℝ))
    (hA2 : 0 ≤ A₂) (hYj_nn : 0 ≤ Y_j) (hYi_nn : 0 ≤ Y_i) (hBflat : 0 ≤ B_flat)
    (hOK : rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ ε)
    (hse : lv.se lamf ≤ 0)
    (Aop : ℝ → FullGalH S.P.lo S.P.hi K i →L[ℝ] FullGalH S.P.lo S.P.hi K i)
    (F : ℝ → ℝ × ℝ → ℝ)
    (U : C(Icc (lv.se lamf) 0, FullGalH S.P.lo S.P.hi K i))
    (V' : ℝ → FullGalH S.P.lo S.P.hi K i) (M_RHS : ℝ)
    (hMRHS : 0 ≤ M_RHS)
    (hV'_eq : ∀ τ, V' τ = Aop τ (U (Set.projIcc (lv.se lamf) 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ))
    (hV'_m : AEStronglyMeasurable V' (volume.restrict (Icc (lv.se lamf) 0)))
    (hV'_bd : ∀ τ ∈ Icc (lv.se lamf) 0, ‖V' τ‖ ≤ M_RHS)
    (hU_diff : ∀ s₁ s₂ : Icc (lv.se lamf) 0, U s₂ - U s₁ = ∫ τ in (s₁ : ℝ)..(s₂ : ℝ), V' τ)
    (hAop_eq : ∀ s ∈ Icc (lv.se lamf) 0, ∀ V : FullGalH S.P.lo S.P.hi K i,
      Aop s V = fullGalProj S.P.lo S.P.hi N K i
        (fun p => linF ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K i V) p -
          rf.cr s p * dxFn (fullGalSynth N K i V) p))
    (hF_src : Src N S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F)
    (hF_hm : ∀ s ∈ Icc (lv.se lamf) 0, HmLe (N : ℝ) S.P i (F s) (A₂ * lv.Omega lamf (lv.se lamf) s))
    (hRf_at : ∀ τ ∈ Icc (lv.se lamf) 0,
      (∃ c_sm_Zs : ℝ × ℝ → ℝ,
        (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) p = c_sm_Zs p) ∧
        PerX (N : ℝ) c_sm_Zs ∧
        CmLe S.P (m + 1) c_sm_Zs (C_rf * lv.L ^ (-22 : ℝ)) ∧
        PerX (N : ℝ) (fun p => c_sm_Zs p + rf.cr τ p) ∧
        CmLe S.P 2 (fun p => c_sm_Zs p + rf.cr τ p) (C_rf * lv.L ^ (-22 : ℝ))) ∧
      ∀ (V : FullGalH S.P.lo S.P.hi K i),
        (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → DifferentiableAt ℝ (fun x => graphAZ ϱ rf.k S.P (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (x, p.2)) p.1) ∧
        (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → DifferentiableAt ℝ (fun x => fullGalSynth N K i V (x, p.2)) p.1) ∧
        ContinuousOn (R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (fullGalSynth N K i V)) (univ ×ˢ S.P.E) ∧
        HmLeJ (N : ℝ) S.P i 0
          (wtdFn S.P (R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (fullGalSynth N K i V)))
          (C_rf * lv.L ^ (-22 : ℝ) * √(fullGalWtdHorizSq hS.strip N K i i V)) ∧
        ∀ j' ≤ i, HmLeJ (N : ℝ) S.P i j'
          (R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (fullGalSynth N K i V))
          (C_rf * lv.L ^ (-22 : ℝ) * √(fullGalHmJSq hS.strip.lo_pos hS.strip.lo_lt_hi N K i i j' V)))
    (hCr_at : ∀ τ ∈ Icc (lv.se lamf) 0, ∀ (V : FullGalH S.P.lo S.P.hi K i),
      ∃ (W : Lp ℝ 2 (cylMeas (N : ℝ) S.P.lo S.P.hi))
        (htop : MemLp (fun q => -rf.cr τ q * fullGalWFun N K i V (a + 1) b q) 2 (cylMeas (N : ℝ) S.P.lo S.P.hi)),
        HasWeakDxy (N : ℝ) S.P.lo S.P.hi a b (fun q => -rf.cr τ q * fullGalWFun N K i V 1 0 q) W ∧
        ‖W - htop.toLp (fun q => -rf.cr τ q * fullGalWFun N K i V (a + 1) b q)‖ ≤
          C_cr * ε * √(fullGalHmJSq hS.strip.lo_pos hS.strip.lo_lt_hi N K i i i V))
    (hMulI : ∃ C_hm > 0, ∀ (N' : ℕ), 1 ≤ N' → ∀ (g f : ℝ × ℝ → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      PerXRaw (N' : ℝ) g → ContinuousOn g (univ ×ˢ symE S.P.lo S.P.hi) → HmLeRaw (N' : ℝ) S.P.lo S.P.hi i g A →
      PerXRaw (N' : ℝ) f → ContinuousOn f (univ ×ˢ symE S.P.lo S.P.hi) → HmLeRaw (N' : ℝ) S.P.lo S.P.hi i f B →
      HmLeRaw (N' : ℝ) S.P.lo S.P.hi i (fun q => g q * f q) (C_hm * A * B))
    (hInit_ab : √(fullGalDxySq hS.strip.lo_pos hS.strip.lo_lt_hi N K i a b (U ⟨lv.se lamf, left_mem_Icc.mpr hse⟩)) ≤ I_m)
    (hYj_bd : ∀ t : Icc (lv.se lamf) 0,
      exp (-lv.h lamf * ((t : ℝ) - lv.se lamf)) * √(fullGalHmJSq hS.strip.lo_pos hS.strip.lo_lt_hi N K i i j (U t)) ≤ Y_j)
    (hYi_bd : ∀ t : Icc (lv.se lamf) 0,
      exp (-lv.h lamf * ((t : ℝ) - lv.se lamf)) * √(fullGalHmJSq hS.strip.lo_pos hS.strip.lo_lt_hi N K i i i (U t)) ≤ Y_i)
    (hFlat_at : ∀ τ ∈ Icc (lv.se lamf) 0,
      let Uτ := U (Set.projIcc (lv.se lamf) 0 hse τ)
      |⟪fullGalDerivToL2CLM hS.strip N K i a b (fullGalFlatOp hS N K i hN hlamf_pos 0 Uτ),
          fullL2ParsevalM S.P N K (fullGalDerivToL2CLM hS.strip N K i a b Uτ)⟫| ≤
        B_flat * exp (lv.h lamf * (τ - lv.se lamf)) * √(fullGalDxySq hS.strip.lo_pos hS.strip.lo_lt_hi N K i a b Uτ)) :
    ∀ s : Icc (lv.se lamf) 0,
      exp (-lv.h lamf * ((s : ℝ) - lv.se lamf)) * √(fullGalDxySq hS.strip.lo_pos hS.strip.lo_lt_hi N K i a b (U s)) ≤
        I_m + C_h * lv.L ^ (12 : ℝ) * (B_flat + C_sm_tot * lv.L ^ (-22 : ℝ) * Y_j + C_cr * ε * Y_i + A₂) := by
  intro s
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hi1 : 1 ≤ i := by omega
  let se := lv.se lamf
  have hΩ_pos : ∀ τ : ℝ, 0 < lv.Omega lamf se τ := fun _ => by unfold Level.Omega; positivity
  have hCsmtot_pos : 0 < C_sm_tot := by rw [hCsmtot_eq]; positivity
  set B_tot : ℝ := B_flat + C_sm_tot * lv.L ^ (-22 : ℝ) * Y_j + C_cr * ε * Y_i + A₂
  have hBtot_nn : 0 ≤ B_tot := by dsimp only [B_tot]; positivity
  obtain ⟨C_hm, _, hMul⟩ := hMulI
  have hinner : ∀ τ ∈ Icc se 0,
      let Uτ := U (Set.projIcc se 0 hse τ)
      ⟪fullGalDerivToL2CLM hP N K i a b (V' τ),
        fullL2ParsevalM S.P N K (fullGalDerivToL2CLM hP N K i a b Uτ)⟫ ≤
        B_tot * exp (lv.h lamf * (τ - se)) * √(fullGalDxySq hlo hlt N K i a b Uτ) := by
    intro τ hτ Uτ
    have hsτ_val : ((Set.projIcc se 0 hse τ : Icc se 0) : ℝ) = τ := congrArg Subtype.val (Set.projIcc_of_mem hse hτ)
    have hYj_τ : √(fullGalHmJSq hlo hlt N K i i j Uτ) ≤ Y_j * exp (lv.h lamf * (τ - se)) := by
      have h1 := hYj_bd (Set.projIcc se 0 hse τ); rw [hsτ_val] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (exp_pos (lv.h lamf * (τ - se))).le
      have hcan : exp (lv.h lamf * (τ - se)) * (exp (-lv.h lamf * (τ - se)) * √(fullGalHmJSq hlo hlt N K i i j Uτ)) =
          √(fullGalHmJSq hlo hlt N K i i j Uτ) := by rw [← mul_assoc, ← exp_add]; simp
      linarith
    have hYi_τ : √(fullGalHmJSq hlo hlt N K i i i Uτ) ≤ Y_i * exp (lv.h lamf * (τ - se)) := by
      have h1 := hYi_bd (Set.projIcc se 0 hse τ); rw [hsτ_val] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (exp_pos (lv.h lamf * (τ - se))).le
      have hcan : exp (lv.h lamf * (τ - se)) * (exp (-lv.h lamf * (τ - se)) * √(fullGalHmJSq hlo hlt N K i i i Uτ)) =
          √(fullGalHmJSq hlo hlt N K i i i Uτ) := by rw [← mul_assoc, ← exp_add]; simp
      linarith
    have hdab_le_j : √(fullGalDxySq hlo hlt N K i a b Uτ) ≤ √(fullGalHmJSq hlo hlt N K i i j Uτ) :=
      Real.sqrt_le_sqrt (fullGalDxySq_le_hmJSq hlo hlt hab hbj Uτ)
    obtain ⟨⟨c_sm_Zs, hc_eq, hc_per, hc_cm, hctot_per, hctot_cm2⟩, hU_rf⟩ := hRf_at τ hτ
    obtain ⟨hAZ_diff, hf_diff, hR0_c, _, hR0_hm⟩ := hU_rf Uτ
    have hc_cm_i : CmLe S.P i c_sm_Zs (C_rf * lv.L ^ (-22 : ℝ)) :=
      ⟨hc_cm.1.of_le (Nat.cast_le.2 (by omega)), fun d hd p hp => hc_cm.2 d (by omega) p hp⟩
    have hcr_gr_i : HmGraph (N : ℝ) S.P i (rf.cr τ) ε :=
      ⟨(hOK.cr_bd τ hτ).per, (hOK.cr_bd τ hτ).c1, hmLeRaw_mono_order (by omega) (hOK.cr_bd τ hτ).bound⟩
    let fτ := fullGalSynth N K i Uτ
    let c_tot : ℝ × ℝ → ℝ := fun p => c_sm_Zs p + rf.cr τ p
    let rem : ℝ × ℝ → ℝ := fun p =>
      -(cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) p + rf.cr τ p) * dxFn fτ p +
        R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) fτ p + F τ p
    let rem₀ : ℝ × ℝ → ℝ := fun p =>
      -(cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) p + rf.cr τ p) * dxFn fτ p +
        R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) fτ p
    let U1 := fullGalDxCLM N K i Uτ
    set A_U1 : ℝ := √(fullGalHmJSq hlo hlt N K i i i U1)
    have hU1_hm : HmLe (N : ℝ) S.P i (fullGalSynth N K i U1) A_U1 :=
      (fullGalHmJSq_iff_hmLeJ hP hN hi1 le_rfl U1 (Real.sqrt_nonneg _)).2
        (by rw [Real.sq_sqrt (fullGalHmJSq_nonneg hlo hlt N K i i i U1)])
    have hU1_c := fullGalSynth_continuousOn (N := N) hP hi1 U1
    have hU1_int : IntegrableOn (fullGalSynth N K i U1) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume :=
      ((hU1_c.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE (hi := S.P.hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    have htr_hm : HmLe (N : ℝ) S.P i (fun p => -c_tot p * fullGalSynth N K i U1 p)
        (((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) * (2 : ℝ) ^ i * (C_rf * lv.L ^ (-22 : ℝ)) * A_U1 + C_hm * ε * A_U1)) := by
      have hcsm_neg : CmLe S.P i (fun p => -c_sm_Zs p) (C_rf * lv.L ^ (-22 : ℝ)) :=
        cmLe_mono (cmLe_congr (fun p _ => by simp) (cmLe_const_mul hP (-1 : ℝ) hc_cm_i)) (by rw [abs_neg, abs_one, one_mul])
      have h1 := hmLeRaw_mul_cm (N := (N : ℝ)) (by exact_mod_cast hN) hlo hlt (by positivity) (Real.sqrt_nonneg _)
        (fun p => by rw [hc_per p]) hcsm_neg.1 hcsm_neg.2 hU1_int hU1_hm
      have hcr_neg : HmLe (N : ℝ) S.P i (fun p => -rf.cr τ p) ε := by
        have h := hmLeRaw_smul (-1 : ℝ) hε0 hcr_gr_i.bound
        have h' : HmLeRaw (N : ℝ) S.P.lo S.P.hi i (fun p => -rf.cr τ p) ε := by
          simpa only [abs_neg, abs_one, one_mul, neg_one_mul] using h
        exact h'
      have h2 := hMul N hN (fun p => -rf.cr τ p) (fullGalSynth N K i U1) ε A_U1 hε0 (Real.sqrt_nonneg _)
        (fun p => by dsimp only; rw [hcr_gr_i.per p])
        hcr_gr_i.c1.continuousOn.neg hcr_neg (fullGalSynth_perX hN U1) hU1_c hU1_hm
      have hsum := hmLe_add_fg hP (by positivity) (by positivity) h1 h2
      have heq : (fun p => -c_sm_Zs p * fullGalSynth N K i U1 p + -rf.cr τ p * fullGalSynth N K i U1 p) =
          fun p => -c_tot p * fullGalSynth N K i U1 p := funext fun _ => by dsimp only [c_tot]; ring
      rwa [heq] at hsum
    have hrem0_c : ContinuousOn rem₀ (univ ×ˢ S.P.E) :=
      (((hctot_cm2.1.continuousOn.neg).mul hU1_c).add hR0_c).congr fun p hp => by
        simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply]
        dsimp only [rem₀, c_tot, fτ, U1]; rw [hc_eq p hp.2, dxFn_fullGalSynth hlo hi1 Uτ hp.2]
    set A_r0_tot : ℝ := ((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) * (2 : ℝ) ^ i *
      (C_rf * lv.L ^ (-22 : ℝ)) * A_U1 + C_hm * ε * A_U1) +
      C_rf * lv.L ^ (-22 : ℝ) * √(fullGalHmJSq hlo hlt N K i i i Uτ))
    have hrem0_hm : HmLe (N : ℝ) S.P i rem₀ A_r0_tot := by
      have hsum := hmLe_add_fg hP (by positivity) (by positivity) htr_hm (hR0_hm i le_rfl)
      have hcyl : cylMeas (N : ℝ) S.P.lo S.P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
        rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
      have hae : (fun p => -c_tot p * fullGalSynth N K i U1 p +
            R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) fτ p) =ᵐ[cylMeas (N : ℝ) S.P.lo S.P.hi] rem₀ := by
        rw [hcyl]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with p hp
        dsimp only [rem₀, c_tot, fτ, U1]; rw [hc_eq p hp.2, dxFn_fullGalSynth hlo hi1 Uτ hp.2]
      refine ⟨hsum.1.congr hae, ?_⟩
      change hmSqRaw (N : ℝ) S.P.lo S.P.hi i i _ ≤ _
      have hwk : ∀ a' b', weakL2Raw (N : ℝ) S.P.lo S.P.hi a' b' rem₀ =
          weakL2Raw (N : ℝ) S.P.lo S.P.hi a' b' (fun p => -c_tot p * fullGalSynth N K i U1 p +
            R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) fτ p) := fun a' b' => by
        unfold weakL2Raw
        refine iSup_congr fun ψ => congrArg ENNReal.ofReal (congrArg abs (integral_congr_ae ?_))
        filter_upwards [hae] with q hq; rw [hq]
      have h2 : hmSqRaw (N : ℝ) S.P.lo S.P.hi i i _ ≤ _ := hsum.2
      unfold hmSqRaw at h2 ⊢; simp_rw [hwk]; exact h2
    have hrem_c : ContinuousOn rem (univ ×ˢ S.P.E) := hrem0_c.add (hF_src.cont τ hτ)
    have hrem_hm : HmLe (N : ℝ) S.P i rem (((i + 1 : ℕ) : ℝ) * (A_r0_tot + A₂ * lv.Omega lamf se τ)) :=
      hmLe_add_fg hP (by positivity) (mul_nonneg hA2 (hΩ_pos τ).le) hrem0_hm (hF_hm τ hτ)
    have hV'_split : V' τ = fullGalFlatOp hS N K i hN hlamf_pos 0 Uτ + fullGalProj S.P.lo S.P.hi N K i rem := by
      rw [hV'_eq τ, hAop_eq τ hτ Uτ,
        fullGalProj_lateRHS_split ϱ hS hN hi1 rf.k hlamf_pos rf.lam rf.Bhat rf.Φ rf.Z rf.cr τ Uτ
          hAZ_diff hf_diff (by positivity) hrem0_c hrem0_hm,
        add_assoc]
      have hadd := fullGalProj_add_smul hP (K := K) hN hi1 (by positivity) (mul_nonneg hA2 (hΩ_pos τ).le)
        hrem0_c (hF_src.cont τ hτ) hrem0_hm (hF_hm τ hτ) 1
      simp only [one_smul, one_mul] at hadd
      rw [← hadd]
    obtain ⟨W_sm, htop_sm, hWsm_w, hWsm_bd⟩ :=
      smooth_comm_mixed_le hP hN hi1 le_rfl (by positivity) hc_per hc_cm_i Uτ a b hab hbj
    obtain ⟨W_cr, htop_cr, hWcr_w, hWcr_bd⟩ := hCr_at τ hτ Uτ
    have hR0_int : IntegrableOn (R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) fτ)
        (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume :=
      ((hR0_c.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE (hi := S.P.hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    have hR0_wk : weakL2Raw (N : ℝ) S.P.lo S.P.hi a b
        (R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) fτ) ≤
        ENNReal.ofReal (C_rf * lv.L ^ (-22 : ℝ) * √(fullGalHmJSq hlo hlt N K i i j Uτ)) := by
      have hsq : weakL2Raw (N : ℝ) S.P.lo S.P.hi a b
            (R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) fτ) ^ 2 ≤
          ENNReal.ofReal ((C_rf * lv.L ^ (-22 : ℝ) * √(fullGalHmJSq hlo hlt N K i i j Uτ)) ^ 2) := by
        have h1 : hmSqRaw (N : ℝ) S.P.lo S.P.hi i j _ ≤ _ := (hR0_hm j hji).2
        refine le_trans ?_ h1
        unfold hmSqRaw
        have ha_mem : a ∈ Finset.range (i + 1) := Finset.mem_range.2 (by omega)
        have hb_mem : b ∈ Finset.range (min j (i - a) + 1) := Finset.mem_range.2 (by omega)
        exact le_trans
          (Finset.single_le_sum (f := fun b' => weakL2Raw (N : ℝ) S.P.lo S.P.hi a b'
            (R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) fτ) ^ 2)
            (fun _ _ => bot_le) hb_mem)
          (Finset.single_le_sum (f := fun a' => ∑ b' ∈ Finset.range (min j (i - a') + 1),
            weakL2Raw (N : ℝ) S.P.lo S.P.hi a' b'
              (R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) fτ) ^ 2)
            (fun _ _ => bot_le) ha_mem)
      rw [ENNReal.ofReal_pow (by positivity)] at hsq
      by_contra hlt'
      exact not_lt_of_ge hsq (ENNReal.pow_lt_pow_left two_ne_zero (lt_of_not_ge hlt'))
    obtain ⟨W_R0, hWR0_n, hWR0_w⟩ := exists_hasWeakDxy_of_weakL2Raw hlo (by positivity) hR0_int hR0_wk
    have hF_int : IntegrableOn (F τ) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume :=
      (((hF_src.cont τ hτ).mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE (hi := S.P.hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    obtain ⟨W_F, hWF_n, hWF_w⟩ := exists_hasWeakDxy_of_weakL2Raw hlo (mul_nonneg hA2 (hΩ_pos τ).le) hF_int
      (weakL2Raw_le_of_hmLeRaw (mul_nonneg hA2 (hΩ_pos τ).le) hab (hF_hm τ hτ))
    let W_rem : Lp ℝ 2 (cylMeas (N : ℝ) S.P.lo S.P.hi) := W_sm + W_cr + W_R0 + W_F
    have hWrem_w : HasWeakDxy (N : ℝ) S.P.lo S.P.hi a b rem W_rem := by
      intro ψ hψ
      have : IsFiniteMeasure (cylMeas (N : ℝ) S.P.lo S.P.hi) := isFiniteMeasure_cylMeas_rec hN hlo
      have hcyl : cylMeas (N : ℝ) S.P.lo S.P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
        rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
      have hψ_lp : MemLp ψ 2 (cylMeas (N : ℝ) S.P.lo S.P.hi) := by
        obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc.prod (isCompact_symE (hi := S.P.hi) hlo)).exists_bound_of_continuousOn
          hψ.1.continuous.continuousOn
        refine MemLp.of_bound hψ.1.continuous.aestronglyMeasurable Mψ ?_
        rw [hcyl]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
        exact hMψ q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩
      have hLHS : (∫ q, (W_rem : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) =
          (∫ q, (W_sm : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) +
          (∫ q, (W_cr : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) +
          (∫ q, (W_R0 : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) +
          (∫ q, (W_F : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) := by
        have h123_i : Integrable (fun q => ((W_sm + W_cr + W_R0 : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q * ψ q) (cylMeas (N : ℝ) S.P.lo S.P.hi) :=
          (Lp.memLp (W_sm + W_cr + W_R0)).integrable_mul hψ_lp
        have h12_i : Integrable (fun q => ((W_sm + W_cr : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q * ψ q) (cylMeas (N : ℝ) S.P.lo S.P.hi) :=
          (Lp.memLp (W_sm + W_cr)).integrable_mul hψ_lp
        have hsm_i : Integrable (fun q => (W_sm : ℝ × ℝ → ℝ) q * ψ q) (cylMeas (N : ℝ) S.P.lo S.P.hi) :=
          (Lp.memLp W_sm).integrable_mul hψ_lp
        have hcr_i : Integrable (fun q => (W_cr : ℝ × ℝ → ℝ) q * ψ q) (cylMeas (N : ℝ) S.P.lo S.P.hi) :=
          (Lp.memLp W_cr).integrable_mul hψ_lp
        have hR0_i : Integrable (fun q => (W_R0 : ℝ × ℝ → ℝ) q * ψ q) (cylMeas (N : ℝ) S.P.lo S.P.hi) :=
          (Lp.memLp W_R0).integrable_mul hψ_lp
        have hF_i : Integrable (fun q => (W_F : ℝ × ℝ → ℝ) q * ψ q) (cylMeas (N : ℝ) S.P.lo S.P.hi) :=
          (Lp.memLp W_F).integrable_mul hψ_lp
        have ha1 : (∫ q, (W_rem : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) =
            (∫ q, ((W_sm + W_cr + W_R0 : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) +
            ∫ q, (W_F : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi) := by
          rw [← integral_add h123_i hF_i]
          refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_add (W_sm + W_cr + W_R0) W_F] with q hq
          rw [hq, Pi.add_apply]; ring
        have ha2 : (∫ q, ((W_sm + W_cr + W_R0 : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) =
            (∫ q, ((W_sm + W_cr : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) +
            ∫ q, (W_R0 : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi) := by
          rw [← integral_add h12_i hR0_i]
          refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_add (W_sm + W_cr) W_R0] with q hq
          rw [hq, Pi.add_apply]; ring
        have ha3 : (∫ q, ((W_sm + W_cr : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) =
            (∫ q, (W_sm : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) +
            ∫ q, (W_cr : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi) := by
          rw [← integral_add hsm_i hcr_i]
          refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_add W_sm W_cr] with q hq
          rw [hq, Pi.add_apply]; ring
        rw [ha1, ha2, ha3]
      rw [hLHS, mul_add, mul_add, mul_add, ← hWsm_w ψ hψ, ← hWcr_w ψ hψ, ← hWR0_w ψ hψ, ← hWF_w ψ hψ]
      obtain ⟨Md, hMd⟩ := (isCompact_Icc.prod (isCompact_symE (hi := S.P.hi) hlo)).exists_bound_of_continuousOn
        (contDiff_dxyRaw a b hψ.1).continuous.continuousOn
      have hint_d : ∀ {h : ℝ × ℝ → ℝ}, Integrable h (cylMeas (N : ℝ) S.P.lo S.P.hi) →
          Integrable (fun q => h q * dxyRaw a b ψ q) (cylMeas (N : ℝ) S.P.lo S.P.hi) := fun {h} hh => by
        refine (hh.norm.const_mul (max Md 0)).mono'
          (hh.aestronglyMeasurable.mul (contDiff_dxyRaw a b hψ.1).continuous.aestronglyMeasurable) ?_
        rw [hcyl]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
        simp only [Real.norm_eq_abs, abs_mul]
        have h1 : |dxyRaw a b ψ q| ≤ max Md 0 := by
          have := hMd q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
        calc |h q| * |dxyRaw a b ψ q| ≤ |h q| * max Md 0 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ = max Md 0 * |h q| := mul_comm _ _
      have hint_sm : Integrable (fun q => -c_sm_Zs q * fullGalWFun N K i Uτ 1 0 q) (cylMeas (N : ℝ) S.P.lo S.P.hi) := by
        rw [hcyl]
        exact (((hc_cm_i.1.continuousOn.neg).mul (fullGalSynth_continuousOn hP hi1 (fullGalDxPowCLM N K i 1 Uτ))).mono
          (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
          (isCompact_Icc.prod (isCompact_symE (hi := S.P.hi) hlo)) |>.mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
      have hint_cr : Integrable (fun q => -rf.cr τ q * fullGalWFun N K i Uτ 1 0 q) (cylMeas (N : ℝ) S.P.lo S.P.hi) := by
        rw [hcyl]
        exact (((hcr_gr_i.c1.continuousOn.neg).mul (fullGalSynth_continuousOn hP hi1 (fullGalDxPowCLM N K i 1 Uτ))).mono
          (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
          (isCompact_Icc.prod (isCompact_symE (hi := S.P.hi) hlo)) |>.mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
      have hint_R0 : Integrable (R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) fτ) (cylMeas (N : ℝ) S.P.lo S.P.hi) := by
        rw [hcyl]; exact hR0_int
      have hint_F : Integrable (F τ) (cylMeas (N : ℝ) S.P.lo S.P.hi) := by rw [hcyl]; exact hF_int
      have h12_d : Integrable (fun q => (-c_sm_Zs q * fullGalWFun N K i Uτ 1 0 q) * dxyRaw a b ψ q +
            (-rf.cr τ q * fullGalWFun N K i Uτ 1 0 q) * dxyRaw a b ψ q) (cylMeas (N : ℝ) S.P.lo S.P.hi) :=
        (hint_d hint_sm).add (hint_d hint_cr)
      have h123_d : Integrable (fun q => ((-c_sm_Zs q * fullGalWFun N K i Uτ 1 0 q) * dxyRaw a b ψ q +
            (-rf.cr τ q * fullGalWFun N K i Uτ 1 0 q) * dxyRaw a b ψ q) +
            R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) fτ q * dxyRaw a b ψ q)
            (cylMeas (N : ℝ) S.P.lo S.P.hi) :=
        h12_d.add (hint_d hint_R0)
      rw [← integral_add (hint_d hint_sm) (hint_d hint_cr),
        ← integral_add h12_d (hint_d hint_R0),
        ← integral_add h123_d (hint_d hint_F)]
      refine integral_congr_ae ?_
      rw [hcyl]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      have hdx1 : dxFn fτ q = fullGalWFun N K i Uτ 1 0 q := by
        dsimp only [fτ]; rw [dxFn_fullGalSynth hlo hi1 Uτ hq.2]; unfold fullGalWFun; rw [fullGalDxPowCLM_succ, fullGalDxPowCLM_zero]; rfl
      dsimp only [rem]; rw [hc_eq q hq.2, hdx1]; ring
    have hΩτ_nn : 0 ≤ lv.Omega lamf se τ := (hΩ_pos τ).le
    rw [hV'_split, map_add, inner_add_left,
      fullGalDerivToL2CLM_inner_proj_eq hP hN hi1 (by positivity) hrem_c hrem_hm Uτ a b (by omega) hWrem_w]
    have hFlat_le := (le_abs_self _).trans (hFlat_at τ hτ)
    let T_sm := htop_sm.toLp (fun q => -c_sm_Zs q * fullGalWFun N K i Uτ (a + 1) b q)
    let T_cr := htop_cr.toLp (fun q => -rf.cr τ q * fullGalWFun N K i Uτ (a + 1) b q)
    let R_rem := (W_sm - T_sm) + (W_cr - T_cr) + W_R0 + W_F
    have hW_eq_split : W_rem = (T_sm + T_cr) + R_rem := by dsimp only [W_rem, R_rem]; abel
    have hUab_lp := fullGalWFun_memLp hlo hlt N Uτ a b (by omega)
    have hUab_norm : ‖hUab_lp.toLp (fullGalWFun N K i Uτ a b)‖ = √(fullGalDxySq hlo hlt N K i a b Uτ) := by
      rw [← Real.sqrt_sq (norm_nonneg _), (fullGalSynth_hasWeakDxy_parseval hP hN hi1 Uτ a b (by omega)).2]
    have hInt_split : (∫ q, (W_rem : ℝ × ℝ → ℝ) q * fullGalWFun N K i Uτ a b q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) =
        (∫ q, (-c_tot q * fullGalWFun N K i Uτ (a + 1) b q) * fullGalWFun N K i Uτ a b q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) +
        ⟪R_rem, hUab_lp.toLp (fullGalWFun N K i Uτ a b)⟫ := by
      have hT_i : Integrable (fun q => ((T_sm + T_cr : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q * fullGalWFun N K i Uτ a b q)
          (cylMeas (N : ℝ) S.P.lo S.P.hi) := (Lp.memLp (T_sm + T_cr)).integrable_mul hUab_lp
      have hR_i : Integrable (fun q => (R_rem : ℝ × ℝ → ℝ) q * fullGalWFun N K i Uτ a b q)
          (cylMeas (N : ℝ) S.P.lo S.P.hi) := (Lp.memLp R_rem).integrable_mul hUab_lp
      have h1 : (∫ q, (W_rem : ℝ × ℝ → ℝ) q * fullGalWFun N K i Uτ a b q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) =
          (∫ q, ((T_sm + T_cr : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q * fullGalWFun N K i Uτ a b q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) +
          (∫ q, (R_rem : ℝ × ℝ → ℝ) q * fullGalWFun N K i Uτ a b q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) := by
        rw [← integral_add hT_i hR_i]
        refine integral_congr_ae ?_
        rw [hW_eq_split]
        filter_upwards [Lp.coeFn_add (T_sm + T_cr) R_rem] with q hq; rw [hq, Pi.add_apply]; ring
      rw [h1]
      congr 1
      · refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add T_sm T_cr, htop_sm.coeFn_toLp, htop_cr.coeFn_toLp] with q hadd hsm hcr
        rw [hadd, Pi.add_apply, hsm, hcr]; dsimp only [c_tot]; ring
      · rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hUab_lp.coeFn_toLp] with q hq
        simp only [RCLike.inner_apply, conj_trivial]; rw [hq, mul_comm]
    obtain ⟨cx, hcx_c, hcx_d, hcx_bd⟩ := hasDerivAt_x_of_cmLe1 hP
      ⟨hctot_cm2.1.of_le (Nat.cast_le.2 (by omega)), fun d hd p hp => hctot_cm2.2 d (by omega) p hp⟩
    have hTop_ibp : (∫ q, (-c_tot q * fullGalWFun N K i Uτ (a + 1) b q) * fullGalWFun N K i Uτ a b q
          ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) ≤
        ((1 / 2 : ℝ) * C_rf * lv.L ^ (-22 : ℝ) * Y_j) * exp (lv.h lamf * (τ - se)) * √(fullGalDxySq hlo hlt N K i a b Uτ) := by
      have h1 := (le_abs_self _).trans (transport_top_ibp_le hP hN Uτ a b (by omega) (fun p => hctot_per p)
        hctot_cm2.1.continuousOn hcx_c hcx_d (by positivity) hcx_bd)
      have hsq : fullGalDxySq hlo hlt N K i a b Uτ =
          √(fullGalDxySq hlo hlt N K i a b Uτ) * √(fullGalDxySq hlo hlt N K i a b Uτ) :=
        (Real.mul_self_sqrt (fullGalDxySq_nonneg hlo hlt N K i a b Uτ)).symm
      calc _ ≤ (C_rf * lv.L ^ (-22 : ℝ) / 2) * (√(fullGalDxySq hlo hlt N K i a b Uτ) * √(fullGalDxySq hlo hlt N K i a b Uτ)) := by
            rw [← hsq]; exact h1
        _ ≤ (C_rf * lv.L ^ (-22 : ℝ) / 2) * ((Y_j * exp (lv.h lamf * (τ - se))) * √(fullGalDxySq hlo hlt N K i a b Uτ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hdab_le_j.trans hYj_τ) (Real.sqrt_nonneg _)) (by positivity)
        _ = _ := by ring
    have hRrem_norm : ‖R_rem‖ ≤
        (((2 : ℝ) ^ m + 1) * C_rf * lv.L ^ (-22 : ℝ) * Y_j + C_cr * ε * Y_i + A₂) * exp (lv.h lamf * (τ - se)) := by
      have h2i_le : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      have hΩ_eq : lv.Omega lamf se τ = exp (lv.h lamf * (τ - se)) := rfl
      have h1 := norm_add_le ((W_sm - T_sm) + (W_cr - T_cr) + W_R0) W_F
      have h2 := norm_add_le ((W_sm - T_sm) + (W_cr - T_cr)) W_R0
      have h3 := norm_add_le (W_sm - T_sm) (W_cr - T_cr)
      have hsm_le : ‖W_sm - T_sm‖ ≤ (2 : ℝ) ^ m * C_rf * lv.L ^ (-22 : ℝ) * (Y_j * exp (lv.h lamf * (τ - se))) := by
        refine hWsm_bd.trans ?_
        calc (2 : ℝ) ^ i * (C_rf * lv.L ^ (-22 : ℝ)) * √(fullGalHmJSq hlo hlt N K i i j Uτ)
            ≤ (2 : ℝ) ^ m * (C_rf * lv.L ^ (-22 : ℝ)) * (Y_j * exp (lv.h lamf * (τ - se))) :=
              mul_le_mul (mul_le_mul_of_nonneg_right h2i_le (by positivity)) hYj_τ (Real.sqrt_nonneg _) (by positivity)
          _ = _ := by ring
      have hcr_le : ‖W_cr - T_cr‖ ≤ C_cr * ε * (Y_i * exp (lv.h lamf * (τ - se))) :=
        hWcr_bd.trans (mul_le_mul_of_nonneg_left hYi_τ (by positivity))
      have hR0_le : ‖W_R0‖ ≤ C_rf * lv.L ^ (-22 : ℝ) * (Y_j * exp (lv.h lamf * (τ - se))) :=
        hWR0_n.trans (mul_le_mul_of_nonneg_left hYj_τ (by positivity))
      have hF_le : ‖W_F‖ ≤ A₂ * exp (lv.h lamf * (τ - se)) := by rw [← hΩ_eq]; exact hWF_n
      linarith
    have hRrem_in : ⟪R_rem, hUab_lp.toLp (fullGalWFun N K i Uτ a b)⟫ ≤
        (((2 : ℝ) ^ m + 1) * C_rf * lv.L ^ (-22 : ℝ) * Y_j + C_cr * ε * Y_i + A₂) *
          exp (lv.h lamf * (τ - se)) * √(fullGalDxySq hlo hlt N K i a b Uτ) := by
      calc _ ≤ ‖R_rem‖ * ‖hUab_lp.toLp (fullGalWFun N K i Uτ a b)‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        _ = ‖R_rem‖ * √(fullGalDxySq hlo hlt N K i a b Uτ) := by rw [hUab_norm]
        _ ≤ _ := mul_le_mul_of_nonneg_right hRrem_norm (Real.sqrt_nonneg _)
    rw [hInt_split]
    have hCsm_eq : (1 / 2 : ℝ) * C_rf + ((2 : ℝ) ^ m + 1) * C_rf = C_sm_tot := by rw [hCsmtot_eq]; ring
    dsimp only [B_tot]
    have hsum_coef : B_flat * exp (lv.h lamf * (τ - se)) * √(fullGalDxySq hlo hlt N K i a b Uτ) +
        (((1 / 2 : ℝ) * C_rf * lv.L ^ (-22 : ℝ) * Y_j) * exp (lv.h lamf * (τ - se)) * √(fullGalDxySq hlo hlt N K i a b Uτ) +
        (((2 : ℝ) ^ m + 1) * C_rf * lv.L ^ (-22 : ℝ) * Y_j + C_cr * ε * Y_i + A₂) *
          exp (lv.h lamf * (τ - se)) * √(fullGalDxySq hlo hlt N K i a b Uτ)) =
        (B_flat + C_sm_tot * lv.L ^ (-22 : ℝ) * Y_j + C_cr * ε * Y_i + A₂) *
          exp (lv.h lamf * (τ - se)) * √(fullGalDxySq hlo hlt N K i a b Uτ) := by
      rw [← hCsm_eq]; ring
    linarith
  have hdec := dxy_mild_energy_bound hP hse hh_pos hBtot_nn hMRHS a b U V' hV'_m hV'_bd hU_diff hinner s
  calc exp (-lv.h lamf * ((s : ℝ) - se)) * √(fullGalDxySq hlo hlt N K i a b (U s))
      ≤ √(fullGalDxySq hlo hlt N K i a b (U ⟨se, left_mem_Icc.mpr hse⟩)) + (2 / lv.h lamf) * B_tot := hdec
    _ ≤ I_m + C_h * lv.L ^ (12 : ℝ) * B_tot :=
        add_le_add hInit_ab (mul_le_mul_of_nonneg_right h2_div_h hBtot_nn)

/-- Helper for `galerkin_vertical_recovery`: initial-datum `fullGalDxySq` bound for `U_I + U_lift`.
Extracted to keep heartbeat budget small. -/
private lemma galerkin_init_dxy_bound {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {lv : Level} {lamf : ℝ} {N K i a b : ℕ} {Ap : Finset ℕ}
    {C_gal C_lift C_init_exp A₁ A₂ : ℝ}
    (hL1 : 1 ≤ lv.L) (hLpos : 0 < lv.L)
    (hN : 1 ≤ N) (hi1 : 1 ≤ i) (hab : a + b ≤ i)
    (hCgal : 1 ≤ C_gal) (hClift_nn : 0 ≤ C_lift) (hCinit_eq : C_init_exp = C_lift + 26)
    (hL_Cgal : C_gal + 2 ≤ lv.L) (hA1 : 0 ≤ A₁) (hA2 : 0 ≤ A₂)
    (U_I U_lift : FullGalH S.P.lo S.P.hi K i) (α β : ℕ → ℝ)
    (hUI_hm : HmLe (N : ℝ) S.P i (fullGalSynth N K i U_I) A₁)
    (hran_hm : HmLe (N : ℝ) S.P 0 (ranP S lamf N Ap α β) (C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂)))
    (hLift_sq : fullGalHmJSq hS.strip.lo_pos hS.strip.lo_lt_hi N K i i i U_lift ≤
      (lv.L ^ C_lift) ^ 2 * ∫ p, ranP S lamf N Ap α β p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) :
    √(fullGalDxySq hS.strip.lo_pos hS.strip.lo_lt_hi N K i a b (U_I + U_lift)) ≤
      lv.L ^ C_init_exp * (A₁ + A₂) := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have htri : √(fullGalDxySq hlo hlt N K i a b (U_I + U_lift)) ≤
      √(fullGalDxySq hlo hlt N K i a b U_I) + √(fullGalDxySq hlo hlt N K i a b U_lift) := by
    let D := fullGalDerivToL2CLM hP N K i a b
    let M := fullL2ParsevalM S.P N K
    have h1 : fullGalDxySq hlo hlt N K i a b (U_I + U_lift) =
        fullGalDxySq hlo hlt N K i a b U_I + 2 * ⟪D U_I, M (D U_lift)⟫ +
          fullGalDxySq hlo hlt N K i a b U_lift := by
      rw [← fullGalDerivToL2CLM_inner_self (hP := hP), ← fullGalDerivToL2CLM_inner_self (hP := hP),
        ← fullGalDerivToL2CLM_inner_self (hP := hP)]
      change ⟪D (U_I + U_lift), M (D (U_I + U_lift))⟫ = ⟪D U_I, M (D U_I)⟫ + 2 * ⟪D U_I, M (D U_lift)⟫ + ⟪D U_lift, M (D U_lift)⟫
      rw [map_add, map_add, inner_add_left, inner_add_right, inner_add_right,
        fullL2ParsevalM_symm S.P N K (D U_lift) (D U_I), real_inner_comm (M (D U_lift)) (D U_I)]
      ring
    have hcs : ⟪D U_I, M (D U_lift)⟫ ≤
        √(fullGalDxySq hlo hlt N K i a b U_I) * √(fullGalDxySq hlo hlt N K i a b U_lift) := by
      have hI := fullGalWFun_inner_eq hP hN U_I U_lift a b (by omega)
      have hlp1 := fullGalWFun_memLp hlo hlt N U_I a b (by omega)
      have hlp2 := fullGalWFun_memLp hlo hlt N U_lift a b (by omega)
      have hL2 : ⟪hlp1.toLp (fullGalWFun N K i U_I a b), hlp2.toLp (fullGalWFun N K i U_lift a b)⟫ =
          ⟪D U_I, M (D U_lift)⟫ := by
        rw [L2.inner_def, ← hI]
        refine integral_congr_ae ?_
        filter_upwards [hlp1.coeFn_toLp, hlp2.coeFn_toLp] with q h1' h2'
        simp only [RCLike.inner_apply, conj_trivial]; rw [h1', h2', mul_comm]
      have hsq1 := (fullGalSynth_hasWeakDxy_parseval hP hN hi1 U_I a b (by omega)).2
      have hsq2 := (fullGalSynth_hasWeakDxy_parseval hP hN hi1 U_lift a b (by omega)).2
      have hn1 : ‖hlp1.toLp (fullGalWFun N K i U_I a b)‖ = √(fullGalDxySq hlo hlt N K i a b U_I) := by
        rw [← Real.sqrt_sq (norm_nonneg _), hsq1]
      have hn2 : ‖hlp2.toLp (fullGalWFun N K i U_lift a b)‖ = √(fullGalDxySq hlo hlt N K i a b U_lift) := by
        rw [← Real.sqrt_sq (norm_nonneg _), hsq2]
      rw [← hL2, ← hn1, ← hn2]
      exact real_inner_le_norm _ _
    have hsq : fullGalDxySq hlo hlt N K i a b (U_I + U_lift) ≤
        (√(fullGalDxySq hlo hlt N K i a b U_I) + √(fullGalDxySq hlo hlt N K i a b U_lift)) ^ 2 := by
      rw [h1, add_sq, Real.sq_sqrt (fullGalDxySq_nonneg hlo hlt N K i a b U_I),
        Real.sq_sqrt (fullGalDxySq_nonneg hlo hlt N K i a b U_lift)]
      linarith
    rw [← Real.sqrt_sq (by positivity : 0 ≤ √(fullGalDxySq hlo hlt N K i a b U_I) + √(fullGalDxySq hlo hlt N K i a b U_lift))]
    exact Real.sqrt_le_sqrt hsq
  have hUI_le : √(fullGalDxySq hlo hlt N K i a b U_I) ≤ A₁ := by
    rw [← Real.sqrt_sq hA1]
    exact Real.sqrt_le_sqrt ((fullGalDxySq_le_hmJSq hlo hlt hab (by omega) U_I).trans
      ((fullGalHmJSq_iff_hmLeJ hP hN hi1 le_rfl U_I hA1).1 hUI_hm))
  have hUlift_le : √(fullGalDxySq hlo hlt N K i a b U_lift) ≤
      lv.L ^ C_lift * (C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂)) := by
    have hran_sq : (∫ p, ranP S lamf N Ap α β p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤
        (C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂)) ^ 2 :=
      (L2_sq_of_hmLe0 hP hN (by positivity) hran_hm).2
    have hsq_lift : fullGalHmJSq hlo hlt N K i i i U_lift ≤
        (lv.L ^ C_lift * (C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂))) ^ 2 := by
      rw [mul_pow]
      exact hLift_sq.trans (mul_le_mul_of_nonneg_left hran_sq (sq_nonneg _))
    rw [← Real.sqrt_sq (by positivity : 0 ≤ lv.L ^ C_lift * (C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂)))]
    exact Real.sqrt_le_sqrt ((fullGalDxySq_le_hmJSq hlo hlt hab (by omega) U_lift).trans hsq_lift)
  have hCgal_L : C_gal + 1 ≤ lv.L ^ (1.5 : ℝ) := by
    have h2 : lv.L ≤ lv.L ^ (1.5 : ℝ) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (1 : ℝ) ≤ 1.5)
    linarith
  have hpow_comb : lv.L ^ C_lift * lv.L ^ (24.5 : ℝ) * lv.L ^ (1.5 : ℝ) = lv.L ^ C_init_exp := by
    rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, hCinit_eq]; congr 1; ring
  have h1_le : (1 : ℝ) ≤ lv.L ^ C_lift * lv.L ^ (24.5 : ℝ) := by
    simpa using mul_le_mul (Real.one_le_rpow hL1 hClift_nn)
      (Real.one_le_rpow hL1 (by norm_num)) zero_le_one (by positivity)
  calc √(fullGalDxySq hlo hlt N K i a b (U_I + U_lift))
      ≤ A₁ + lv.L ^ C_lift * (C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂)) := htri.trans (add_le_add hUI_le hUlift_le)
    _ ≤ lv.L ^ C_lift * lv.L ^ (24.5 : ℝ) * (A₁ + A₂) +
          lv.L ^ C_lift * (C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂)) := by
        have h1 : A₁ ≤ lv.L ^ C_lift * lv.L ^ (24.5 : ℝ) * (A₁ + A₂) := by
          simpa using mul_le_mul h1_le (le_add_of_nonneg_right hA2) hA1 (by positivity)
        linarith
    _ = (lv.L ^ C_lift * lv.L ^ (24.5 : ℝ)) * (C_gal + 1) * (A₁ + A₂) := by ring
    _ ≤ (lv.L ^ C_lift * lv.L ^ (24.5 : ℝ)) * lv.L ^ (1.5 : ℝ) * (A₁ + A₂) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCgal_L (by positivity)) (by positivity)
    _ = lv.L ^ C_init_exp * (A₁ + A₂) := by rw [hpow_comb]

private lemma sum4_factor_le {a1 a2 a3 a4 x1 x2 x3 x4 C_tot : ℝ}
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hx4 : 0 ≤ x4)
    (ha1 : a1 ≤ C_tot) (ha2 : a2 ≤ C_tot) (ha3 : a3 ≤ C_tot) (ha4 : a4 ≤ C_tot) :
    a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4 ≤ C_tot * (x1 + x2 + x3 + x4) := by
  calc a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4
      ≤ C_tot * x1 + C_tot * x2 + C_tot * x3 + C_tot * x4 :=
        add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha1 hx1)
          (mul_le_mul_of_nonneg_right ha2 hx2)) (mul_le_mul_of_nonneg_right ha3 hx3))
          (mul_le_mul_of_nonneg_right ha4 hx4)
    _ = C_tot * (x1 + x2 + x3 + x4) := by ring

/-- **Step 4B (`(e:rawrecover)`):** Uniform-in-`K` `H^i` recovery via vertical derivative induction
`SQG.Terminal.vertical_recovery_induction`, yielding `HmLe i (fullGalSynth (U s)) (lv.L ^ Cm * (A₁ + A₂) * Ω s)`. -/
lemma galerkin_vertical_recovery (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (m : ℕ) (hm : 8 ≤ m) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (C_gal : ℝ) (hCgal : 1 ≤ C_gal) :
    ∃ (Pm Cm L_rec : ℝ), 28 ≤ Pm ∧ 0 ≤ Cm ∧ 2 ≤ L_rec ∧
      ∀ {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {N K i : ℕ} {Ap : Finset ℕ} {rf : LateRefData} {ε : ℝ},
        L_rec ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv →
        1 ≤ N → 3 * N / 2 ≤ K → (i = m - 1 ∨ i = m) → ApStrict S lv lamf N Ap →
        0 ≤ ε → ε ≤ lv.L ^ (-Pm) →
        rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ ε →
        ∀ (hse : lv.se lamf ≤ 0)
          (Aop : ℝ → FullGalH S.P.lo S.P.hi K i →L[ℝ] FullGalH S.P.lo S.P.hi K i)
          (M_A : ℝ) (U_I U_lift : FullGalH S.P.lo S.P.hi K i) (α β : ℕ → ℝ) (F : ℝ → ℝ × ℝ → ℝ)
          (U : C(Icc (lv.se lamf) 0, FullGalH S.P.lo S.P.hi K i))
          (A₁ A₂ : ℝ),
          0 ≤ M_A → 0 ≤ A₁ → 0 ≤ A₂ →
          (∀ s ∈ Icc (lv.se lamf) 0, ‖Aop s‖ ≤ M_A) →
          (∀ V : FullGalH S.P.lo S.P.hi K i,
            AEStronglyMeasurable (fun s => Aop s V) (volume.restrict (Icc (lv.se lamf) 0))) →
          (∀ s ∈ Icc (lv.se lamf) 0, ∀ V : FullGalH S.P.lo S.P.hi K i,
            Aop s V = fullGalProj S.P.lo S.P.hi N K i
              (fun p => linF ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K i V) p -
                rf.cr s p * dxFn (fullGalSynth N K i V) p)) →
          (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → fullGalSynth N K i U_lift p = liftZ S lamf N Ap α β p) →
          (U_lift.1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ Ap → U_lift.2 n = 0) →
          Src N S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F →
          (∀ s : Icc (lv.se lamf) 0, U s = (U_I + U_lift) + ∫ τ in (lv.se lamf)..(s : ℝ),
            (Aop τ (U (Set.projIcc (lv.se lamf) 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ))) →
          HmLe (N : ℝ) S.P i (fullGalSynth N K i U_I) A₁ →
          (∀ s ∈ Icc (lv.se lamf) 0, HmLe (N : ℝ) S.P i (F s) (A₂ * lv.Omega lamf (lv.se lamf) s)) →
          (∀ s : Icc (lv.se lamf) 0,
            HmLe (N : ℝ) S.P 0 (wtdFn S.P (fullGalSynth N K i (U s)))
              (C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂) * lv.Omega lamf (lv.se lamf) s)) →
          HmLe (N : ℝ) S.P 0 (ranP S lamf N Ap α β) (C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂)) →
          ∀ s : Icc (lv.se lamf) 0,
            HmLe (N : ℝ) S.P i (fullGalSynth N K i (U s))
              (lv.L ^ Cm * (A₁ + A₂) * lv.Omega lamf (lv.se lamf) s) := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hσ : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨L_lam, hLam⟩ := tuned_lamf_ge_two_thirds hS
  obtain ⟨C_rf, L_rf, hCrf1, hLrf2, hRf⟩ := rec_rf_bounds ϱ hS m hm C₀ hC₀
  obtain ⟨C_cr, hCcr_pos, hCr⟩ := rough_comm_mixed_and_wtd_le hP m hm
  obtain ⟨C_vh, L_vh, hCvh1, hLvh2, hVh⟩ := galerkin_vhigh_bound ϱ hS m hm C₀ hC₀ C_gal hCgal
  obtain ⟨M_φ, hMφ_pos, hFlat0⟩ := fullGalFlatOp_inner_b0_le hS
  obtain ⟨C_fl1, hCfl1_pos, hFlat1⟩ := fullGalFlatOp_inner_triangular_le hS (m - 1)
  obtain ⟨C_fl2, hCfl2_pos, hFlat2⟩ := fullGalFlatOp_inner_triangular_le hS m
  obtain ⟨C_l1, L_l1, hCl1_nn, hLl1_2, hLift1⟩ := liftZGal_hmJSq_le hS (m - 1) (by omega)
  obtain ⟨C_l2, L_l2, hCl2_nn, hLl2_2, hLift2⟩ := liftZGal_hmJSq_le hS m (by omega)
  have hMul1 := hmLeRaw_mul_hm hlo hlt (m := m - 1) (by omega)
  have hMul2 := hmLeRaw_mul_hm hlo hlt (m := m) (by omega)
  -- Opaque combined constants for `Terminal.vertical_recovery_induction`:
  obtain ⟨C_init_exp, hCinit_eq⟩ : ∃ x : ℝ, x = max C_l1 C_l2 + 26 := ⟨_, rfl⟩
  have hCinit_nn : 0 ≤ C_init_exp := by rw [hCinit_eq]; positivity
  obtain ⟨C_h, hCh_eq⟩ : ∃ x : ℝ, x = 3 / S.lamC := ⟨_, rfl⟩
  have hCh_pos : 0 < C_h := by rw [hCh_eq]; positivity
  obtain ⟨C_flat, hCflat_eq⟩ : ∃ x : ℝ, x = max C_fl1 C_fl2 * S.lamC := ⟨_, rfl⟩
  have hCflat_pos : 0 < C_flat := by rw [hCflat_eq]; positivity
  obtain ⟨C_sm_tot, hCsmtot_eq⟩ : ∃ x : ℝ, x = (1 / 2 + (2 : ℝ) ^ m + 1) * C_rf := ⟨_, rfl⟩
  have hCsmtot_pos : 0 < C_sm_tot := by rw [hCsmtot_eq]; positivity
  obtain ⟨C_step, hCstep_eq⟩ : ∃ x : ℝ, x = max 1 (((m + 1 : ℕ) : ℝ) ^ 2 *
      (1 + C_h * (M_φ * (2 * C_vh) + C_flat + C_sm_tot + C_cr + 1))) := ⟨_, rfl⟩
  have hCstep1 : 1 ≤ C_step := by rw [hCstep_eq]; exact le_max_left _ _
  -- Apply `Terminal.vertical_recovery_induction` for BOTH `m - 1` and `m` (with `C_v = 24`)!
  obtain ⟨C_ind1, L_ind1, hCind1_nn, hLind1_2, hInd1⟩ := Terminal.vertical_recovery_induction (m - 1) C_step 24 hCstep1 (by norm_num)
  obtain ⟨C_ind2, L_ind2, hCind2_nn, hLind2_2, hInd2⟩ := Terminal.vertical_recovery_induction m C_step 24 hCstep1 (by norm_num)
  set C_ind : ℝ := max C_ind1 C_ind2
  set Pm : ℝ := max 28 (C_ind + 1)
  set Cm : ℝ := C_ind + 1 + C_init_exp
  obtain ⟨L_rec, hLrec_eq⟩ : ∃ x : ℝ, x = max (max (max L_lam L_rf) (max L_vh (max L_l1 L_l2)))
      (max (max L_ind1 L_ind2) (max (C_gal + 2) 2)) := ⟨_, rfl⟩
  have hLrec2 : 2 ≤ L_rec := by rw [hLrec_eq]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨Pm, Cm, L_rec, le_max_left _ _, by positivity, hLrec2, ?_⟩
  intro lv lamf q Pv N K i Ap rf ε hL hLv hT hN hK hi hAp hε0 hεPm hOK hse Aop M_A U_I U_lift α β F U A₁ A₂
    hMA hA1 hA2 hAop_bd hAop_sot hAop_eq hUlift_eq hUlift_supp hF_src hU_mild hUI_hm hF_hm hU_wtd0 hran_hm
  have hi1 : 1 ≤ i := by omega
  have hi2 : 2 ≤ i := by omega
  have hL2 : 2 ≤ lv.L := hLrec2.trans hL
  have hL1 : 1 ≤ lv.L := by linarith
  have hLpos : 0 < lv.L := by linarith
  have hPm_ge28 : (28 : ℝ) ≤ Pm := le_max_left _ _
  have hε28 : ε ≤ 1 / lv.L ^ 28 := by
    refine hεPm.trans ?_
    rw [one_div, ← Real.rpow_natCast lv.L 28, ← Real.rpow_neg hLpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num; linarith)
  have hlamf_ge23 : 2 / 3 * S.lamC ≤ lamf :=
    hLam.2 ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (by rw [← hLrec_eq]; exact hL)) hT
  have hlamf_pos : 0 < lamf := by linarith
  have hlamf_lt : lamf < S.lamC := hT.lt
  have hh_pos : 0 < lv.h lamf := by unfold Level.h; positivity
  have h2_div_h : 2 / lv.h lamf ≤ C_h * lv.L ^ (12 : ℝ) := by
    unfold Level.h
    rw [div_div_eq_mul_div, div_le_iff₀ hlamf_pos, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hCh_eq]
    have h1 : (3 / S.lamC) * ((2 / 3 : ℝ) * S.lamC) = 2 := by field_simp [hσ.ne']
    have h2 : 2 ≤ (3 / S.lamC) * lamf := by nlinarith [h1, hlamf_ge23]
    calc 2 * lv.L ^ 12 ≤ ((3 / S.lamC) * lamf) * lv.L ^ 12 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 3 / S.lamC * lv.L ^ 12 * lamf := by ring
  let se := lv.se lamf
  have hJ_ne : (Icc se 0).Nonempty := ⟨se, left_mem_Icc.mpr hse⟩
  -- Define compact-maximum quantities `V_max` and `Y j` on `Icc se 0`:
  have hV_cont : ContinuousOn (fun τ => exp (-lv.h lamf * (τ - se)) *
      √(fullGalWtdHorizSq hP N K i i (U (Set.projIcc se 0 hse τ)))) (Icc se 0) :=
    ((by fun_prop : Continuous fun τ => exp (-lv.h lamf * (τ - se))).mul
      ((continuous_fullGalWtdHorizSq hP N K i i).comp (U.continuous.comp continuous_projIcc)).sqrt).continuousOn
  obtain ⟨sV, hsV, hVmax_isMax⟩ := isCompact_Icc.exists_isMaxOn hJ_ne hV_cont
  set V_max : ℝ := exp (-lv.h lamf * (sV - se)) * √(fullGalWtdHorizSq hP N K i i (U (Set.projIcc se 0 hse sV)))
  have hVmax_nn : 0 ≤ V_max := by positivity
  have hVmax_bd : ∀ t : Icc se 0,
      exp (-lv.h lamf * ((t : ℝ) - se)) * √(fullGalWtdHorizSq hP N K i i (U t)) ≤ V_max := fun t => by
    have h1 : exp (-lv.h lamf * ((t : ℝ) - se)) * √(fullGalWtdHorizSq hP N K i i (U (Set.projIcc se 0 hse (t : ℝ)))) ≤ V_max :=
      hVmax_isMax t.2
    rwa [Set.projIcc_of_mem hse t.2] at h1
  have hY_ex : ∀ j : ℕ, ∃ sj ∈ Icc se 0, IsMaxOn
      (fun τ => exp (-lv.h lamf * (τ - se)) * √(fullGalHmJSq hlo hlt N K i i j (U (Set.projIcc se 0 hse τ))))
      (Icc se 0) sj := fun j =>
    isCompact_Icc.exists_isMaxOn hJ_ne
      (((by fun_prop : Continuous fun τ => exp (-lv.h lamf * (τ - se))).mul
        ((continuous_fullGalHmJSq hlo hlt N K i i j).comp (U.continuous.comp continuous_projIcc)).sqrt).continuousOn)
  let Y : ℕ → ℝ := fun j =>
    exp (-lv.h lamf * ((hY_ex j).choose - se)) *
      √(fullGalHmJSq hlo hlt N K i i j (U (Set.projIcc se 0 hse (hY_ex j).choose)))
  have hY_nn : ∀ j, 0 ≤ Y j := fun _ => by dsimp only [Y]; positivity
  have hY_bd : ∀ j (t : Icc se 0),
      exp (-lv.h lamf * ((t : ℝ) - se)) * √(fullGalHmJSq hlo hlt N K i i j (U t)) ≤ Y j := fun j t => by
    have h1 : exp (-lv.h lamf * ((t : ℝ) - se)) * √(fullGalHmJSq hlo hlt N K i i j (U (Set.projIcc se 0 hse (t : ℝ)))) ≤ Y j :=
      (hY_ex j).choose_spec.2 t.2
    rwa [Set.projIcc_of_mem hse t.2] at h1
  -- Step 1: Obtain `V_max ≤ 2 * C_vh * (lv.L ^ 24.5 * (A₁ + A₂) + lv.L ^ 12 * ε * Y i)` from `galerkin_vhigh_bound`!
  have hLvh_le : L_vh ≤ lv.L := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans
    (by rw [← hLrec_eq]; exact hL)
  have hVmax_le : V_max ≤ 2 * C_vh * (lv.L ^ (24.5 : ℝ) * (A₁ + A₂) + lv.L ^ (12 : ℝ) * ε * Y i) := by
    have h1 := hVh hLvh_le hLv hT hN hK hi hAp hε0 hε28 hOK hse Aop M_A U_I U_lift F U A₁ A₂ V_max (Y i)
      hMA hA1 hA2 hVmax_nn (hY_nn i) hAop_bd hAop_sot hAop_eq hUlift_supp hF_src hU_mild hUI_hm hF_hm hU_wtd0
      hVmax_bd (hY_bd i) ⟨sV, hsV⟩
    have hproj : Set.projIcc se 0 hse sV = ⟨sV, hsV⟩ := Set.projIcc_of_mem hse hsV
    have hVeq : exp (-lv.h lamf * ((⟨sV, hsV⟩ : Icc se 0) - se)) * √(fullGalWtdHorizSq hP N K i i (U ⟨sV, hsV⟩)) = V_max := by
      dsimp only [V_max]; rw [hproj]
    rw [hVeq] at h1; linarith
  -- Step 2: Initial datum bound `√(fullGalHmJSq i i (U_I + U_lift)) ≤ I_m` with `I_m := lv.L ^ C_init_exp * (A₁ + A₂)`!
  set I_m : ℝ := lv.L ^ C_init_exp * (A₁ + A₂)
  have hIm_nn : 0 ≤ I_m := by positivity
  have hInit_all : ∀ a b : ℕ, a + b ≤ i →
      √(fullGalDxySq hlo hlt N K i a b (U ⟨se, left_mem_Icc.mpr hse⟩)) ≤ I_m := by
    intro a b hab
    have hUse : U ⟨se, left_mem_Icc.mpr hse⟩ = U_I + U_lift := by
      rw [hU_mild ⟨se, left_mem_Icc.mpr hse⟩, intervalIntegral.integral_same, add_zero]
    rw [hUse]
    have hL_Cgal : C_gal + 2 ≤ lv.L :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (by rw [← hLrec_eq]; exact hL)
    have hLift_sq : fullGalHmJSq hlo hlt N K i i i U_lift ≤
        (lv.L ^ (max C_l1 C_l2)) ^ 2 * ∫ p, ranP S lamf N Ap α β p ^ 2 ∂(cylMeasure (N : ℝ) S.P) := by
      rcases hi with rfl | rfl
      · have h1 := hLift1 α β U_lift
          (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans
            (by rw [← hLrec_eq]; exact hL)) hLv hT hN hK hAp hUlift_eq hUlift_supp
        have hpow : lv.L ^ C_l1 ≤ lv.L ^ (max C_l1 C_l2) := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
        exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hpow 2) (integral_nonneg fun _ => sq_nonneg _))
      · have h1 := hLift2 α β U_lift
          (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)).trans
            (by rw [← hLrec_eq]; exact hL)) hLv hT hN hK hAp hUlift_eq hUlift_supp
        have hpow : lv.L ^ C_l2 ≤ lv.L ^ (max C_l1 C_l2) := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)
        exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hpow 2) (integral_nonneg fun _ => sq_nonneg _))
    exact galerkin_init_dxy_bound hS hL1 hLpos hN hi1 hab hCgal
      (le_trans hCl1_nn (le_max_left C_l1 C_l2)) hCinit_eq hL_Cgal hA1 hA2 U_I U_lift α β hUI_hm hran_hm hLift_sq
  -- Step 3: Set up `V' τ := Aop τ (U (projIcc τ)) + fullGalProj (F τ)` for `dxy_mild_energy_bound`:
  have hΩ_pos : ∀ τ : ℝ, 0 < lv.Omega lamf se τ := fun _ => by unfold Level.Omega; positivity
  let Ω_max : ℝ := lv.Omega lamf se 0
  have hΩ_le : ∀ τ ∈ Icc se 0, lv.Omega lamf se τ ≤ Ω_max := fun τ hτ => by
    unfold Level.Omega; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hh_pos.le)
  let V' : ℝ → FullGalH S.P.lo S.P.hi K i := fun τ =>
    Aop τ (U (Set.projIcc se 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ)
  have hF_proj_m : AEStronglyMeasurable (fun τ => fullGalProj S.P.lo S.P.hi N K i (F τ)) (volume.restrict (Icc se 0)) :=
    aestronglyMeasurable_fullGalProj hP hN hi1 measurableSet_Icc (mul_nonneg hA2 (hΩ_pos 0).le)
      (fun τ hτ => hF_src.cont τ hτ)
      (fun τ hτ => hmLeRaw_mono_bound (mul_nonneg hA2 (hΩ_pos τ).le) (mul_le_mul_of_nonneg_left (hΩ_le τ hτ) hA2) (hF_hm τ hτ))
      (fun p hp => hF_src.meas p hp)
  have hV'_m : AEStronglyMeasurable V' (volume.restrict (Icc se 0)) :=
    (aestronglyMeasurable_sot_apply hse hMA Aop hAop_sot hAop_bd U).add hF_proj_m
  obtain ⟨MU, hMU⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc se 0)
    (f := fun τ => U (Set.projIcc se 0 hse τ)) (U.continuous.comp continuous_projIcc).continuousOn
  obtain ⟨C_pr, hCpr_pos, hPr⟩ := fullGalProj_props hP i hi1
  set M_RHS : ℝ := M_A * max MU 0 + √C_pr / √(π * (N : ℝ)) * (A₂ * Ω_max)
  have hV'_bd : ∀ τ ∈ Icc se 0, ‖V' τ‖ ≤ M_RHS := fun τ hτ => by
    have hF_bd := (hPr (K := K) hN (mul_nonneg hA2 (hΩ_pos 0).le) (hF_src.cont τ hτ)
      (hmLeRaw_mono_bound (mul_nonneg hA2 (hΩ_pos τ).le) (mul_le_mul_of_nonneg_left (hΩ_le τ hτ) hA2) (hF_hm τ hτ))).2.2.2
    dsimp only [V', M_RHS]
    exact (norm_add_le _ _).trans (add_le_add (((Aop τ).le_opNorm _).trans
      (mul_le_mul (hAop_bd τ hτ) ((hMU τ hτ).trans (le_max_left _ _)) (norm_nonneg _) hMA)) hF_bd)
  have hU_diff : ∀ s₁ s₂ : Icc se 0, U s₂ - U s₁ = ∫ τ in (s₁ : ℝ)..(s₂ : ℝ), V' τ := fun s₁ s₂ => by
    have hInt : IntegrableOn V' (Icc se 0) volume := by
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_RHS)).mono' hV'_m ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact hV'_bd τ hτ
    have hii1 := (hInt.mono_set (uIcc_subset_Icc (left_mem_Icc.mpr hse) s₁.2)).intervalIntegrable
    have hii12 := (hInt.mono_set (uIcc_subset_Icc s₁.2 s₂.2)).intervalIntegrable
    rw [hU_mild s₂, hU_mild s₁, add_sub_add_left_eq_sub, sub_eq_iff_eq_add']
    exact (intervalIntegral.integral_add_adjacent_intervals hii1 hii12).symm
  -- Step 4: Pointwise-in-`τ` inner-product bound for any `(a, b)` with `a + b ≤ i, b ≤ j` via `galerkin_dxy_step_ab`:
  have hLrf_le : L_rf ≤ lv.L := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans
    (by rw [← hLrec_eq]; exact hL)
  have hΩmax_nn : 0 ≤ Ω_max := (hΩ_pos 0).le
  have hMRHS_nn : 0 ≤ M_RHS := by dsimp only [M_RHS]; positivity
  have hMulI : ∃ C_hm > 0, ∀ (N' : ℕ), 1 ≤ N' → ∀ (g f : ℝ × ℝ → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      PerXRaw (N' : ℝ) g → ContinuousOn g (univ ×ˢ symE S.P.lo S.P.hi) → HmLeRaw (N' : ℝ) S.P.lo S.P.hi i g A →
      PerXRaw (N' : ℝ) f → ContinuousOn f (univ ×ˢ symE S.P.lo S.P.hi) → HmLeRaw (N' : ℝ) S.P.lo S.P.hi i f B →
      HmLeRaw (N' : ℝ) S.P.lo S.P.hi i (fun q => g q * f q) (C_hm * A * B) := by
    rcases hi with rfl | rfl; exact hMul1; exact hMul2
  have hstep_ab : ∀ (j a b : ℕ), j ≤ i → a + b ≤ i → b ≤ j →
      ∀ (B_flat : ℝ), 0 ≤ B_flat →
        (∀ τ ∈ Icc se 0,
          let Uτ := U (Set.projIcc se 0 hse τ)
          |⟪fullGalDerivToL2CLM hP N K i a b (fullGalFlatOp hS N K i hN hlamf_pos 0 Uτ),
              fullL2ParsevalM S.P N K (fullGalDerivToL2CLM hP N K i a b Uτ)⟫| ≤
            B_flat * exp (lv.h lamf * (τ - se)) * √(fullGalDxySq hlo hlt N K i a b Uτ)) →
        ∀ s : Icc se 0,
          exp (-lv.h lamf * ((s : ℝ) - se)) * √(fullGalDxySq hlo hlt N K i a b (U s)) ≤
            I_m + C_h * lv.L ^ (12 : ℝ) * (B_flat + C_sm_tot * lv.L ^ (-22 : ℝ) * Y j + C_cr * ε * Y i + A₂) :=
    fun j a b hji hab hbj B_flat hBflat hFlat_at =>
      galerkin_dxy_step_ab ϱ hS hm hN hi hji hab hbj hLpos hlamf_pos hh_pos hε0 hCrf1 hCcr_pos
        hCsmtot_eq h2_div_h hA2 (hY_nn j) (hY_nn i) hBflat hOK hse Aop F U V' M_RHS hMRHS_nn
        (fun _ => rfl) hV'_m hV'_bd hU_diff hAop_eq hF_src hF_hm
        (fun τ hτ => hRf hLrf_le hLv hT hN hi hε0 hε28 hOK τ hτ)
        (fun τ hτ V => (hCr hN hi hε0 (hOK.cr_bd τ hτ) V).1 a b hab)
        hMulI (hInit_all a b hab) (hY_bd j) (hY_bd i) hFlat_at
  -- Helper to sum `√(fullGalDxySq a b)` over `(a, b)` with `a + b ≤ i, b ≤ j` into `Y j`:
  have hY_of_ab : ∀ (j : ℕ) (B_j : ℝ), 0 ≤ B_j →
      (∀ a b : ℕ, a + b ≤ i → b ≤ j → ∀ s : Icc se 0,
        exp (-lv.h lamf * ((s : ℝ) - se)) * √(fullGalDxySq hlo hlt N K i a b (U s)) ≤ B_j) →
      Y j ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * B_j := by
    intro j Bj hBj hab_bd
    set sj := (hY_ex j).choose
    have hsj : sj ∈ Icc se 0 := (hY_ex j).choose_spec.1
    have hproj : Set.projIcc se 0 hse sj = ⟨sj, hsj⟩ := Set.projIcc_of_mem hse hsj
    have hsqrt_sum : ∀ (S' : Finset ℕ) (f : ℕ → ℝ), (∀ x ∈ S', 0 ≤ f x) → √(∑ x ∈ S', f x) ≤ ∑ x ∈ S', √(f x) := by
      intro S' f hf
      induction S' using Finset.induction_on with
      | empty => simp
      | @insert a S' ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (sqrt_add_le_rec (hf a (Finset.mem_insert_self a S'))
          (Finset.sum_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx))).trans
          (add_le_add le_rfl (ih fun x hx => hf x (Finset.mem_insert_of_mem hx)))
    dsimp only [Y]; rw [hproj]
    have h1 : √(fullGalHmJSq hlo hlt N K i i j (U ⟨sj, hsj⟩)) ≤
        ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (min j (i - a) + 1),
          √(fullGalDxySq hlo hlt N K i a b (U ⟨sj, hsj⟩)) := by
      unfold fullGalHmJSq
      refine (hsqrt_sum _ _ fun a _ => Finset.sum_nonneg fun b _ => fullGalDxySq_nonneg hlo hlt N K i a b _).trans ?_
      exact Finset.sum_le_sum fun a _ => hsqrt_sum _ _ fun b _ => fullGalDxySq_nonneg hlo hlt N K i a b _
    have h2 : exp (-lv.h lamf * (sj - se)) * √(fullGalHmJSq hlo hlt N K i i j (U ⟨sj, hsj⟩)) ≤
        ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (min j (i - a) + 1),
          exp (-lv.h lamf * (sj - se)) * √(fullGalDxySq hlo hlt N K i a b (U ⟨sj, hsj⟩)) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (exp_pos (-lv.h lamf * (sj - se))).le
      simp_rw [Finset.mul_sum] at hmul ⊢; exact hmul
    refine h2.trans ?_
    calc ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (min j (i - a) + 1),
            exp (-lv.h lamf * (sj - se)) * √(fullGalDxySq hlo hlt N K i a b (U ⟨sj, hsj⟩))
        ≤ ∑ a ∈ Finset.range (i + 1), ∑ _b ∈ Finset.range (min j (i - a) + 1), Bj :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
            hab_bd a b (by rw [Finset.mem_range] at ha hb; omega) (by rw [Finset.mem_range] at hb; omega) ⟨sj, hsj⟩
      _ ≤ ∑ _a ∈ Finset.range (i + 1), (((m + 1 : ℕ) : ℝ) * Bj) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ hBj
          exact_mod_cast (by omega : min j (i - a) + 1 ≤ m + 1)
      _ ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * Bj := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, sq]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) hBj
          exact_mod_cast (by omega : i + 1 ≤ m + 1)
  -- Step 5: Verify base (`j = 0`) and induction step (`j → j + 1`) for `Terminal.vertical_recovery_induction`!
  have hL12_m22 : lv.L ^ (12 : ℝ) * lv.L ^ (-22 : ℝ) = lv.L ^ (-10 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num
  have hL12_mPm : lv.L ^ (12 : ℝ) * lv.L ^ (-Pm) = lv.L ^ (12 - Pm) := by
    rw [← Real.rpow_add hLpos, ← sub_eq_add_neg]
  have hA2_le_Im : lv.L ^ (12 : ℝ) * A₂ ≤ I_m := by
    have h1 : (12 : ℝ) ≤ C_init_exp := by rw [hCinit_eq]; linarith [le_trans hCl1_nn (le_max_left C_l1 C_l2)]
    have h2 : lv.L ^ (12 : ℝ) ≤ lv.L ^ C_init_exp := Real.rpow_le_rpow_of_exponent_le hL1 h1
    dsimp only [I_m]; exact mul_le_mul h2 (le_add_of_nonneg_left hA1) hA2 (by positivity)
  have hL245_le_Im : lv.L ^ (24.5 : ℝ) * (A₁ + A₂) ≤ I_m := by
    have h1 : (24.5 : ℝ) ≤ C_init_exp := by rw [hCinit_eq]; linarith [le_trans hCl1_nn (le_max_left C_l1 C_l2)]
    have h2 : lv.L ^ (24.5 : ℝ) ≤ lv.L ^ C_init_exp := Real.rpow_le_rpow_of_exponent_le hL1 h1
    dsimp only [I_m]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hbase : Y 0 ≤ C_step * (I_m + lv.L ^ (24 : ℝ) * (I_m + lv.L ^ (-Pm) * Y i) +
      lv.L ^ (-10 : ℝ) * Y 0 + lv.L ^ (12 - Pm) * Y i) := by
    have hab0 : ∀ a b : ℕ, a + b ≤ i → b ≤ 0 → ∀ s : Icc se 0,
        exp (-lv.h lamf * ((s : ℝ) - se)) * √(fullGalDxySq hlo hlt N K i a b (U s)) ≤
          I_m + C_h * lv.L ^ (12 : ℝ) * (M_φ * V_max + C_sm_tot * lv.L ^ (-22 : ℝ) * Y 0 + C_cr * ε * Y i + A₂) := by
      intro a b hab hb0 s
      have hb_eq : b = 0 := Nat.eq_zero_of_le_zero hb0; subst hb_eq
      refine hstep_ab 0 a 0 (Nat.zero_le i) hab le_rfl (M_φ * V_max) (by positivity) ?_ s
      intro τ hτ Uτ
      have hsτ_val : ((Set.projIcc se 0 hse τ : Icc se 0) : ℝ) = τ := congrArg Subtype.val (Set.projIcc_of_mem hse hτ)
      have hVτ : √(fullGalWtdDxSq hP N K i a Uτ) ≤ V_max * exp (lv.h lamf * (τ - se)) := by
        have h1 : √(fullGalWtdDxSq hP N K i a Uτ) ≤ √(fullGalWtdHorizSq hP N K i i Uτ) :=
          Real.sqrt_le_sqrt (Finset.single_le_sum (fun k _ => fullGalWtdDxSq_nonneg hP N K i k Uτ)
            (Finset.mem_range.2 (by omega)))
        have h2 := hVmax_bd (Set.projIcc se 0 hse τ); rw [hsτ_val] at h2
        have hmul := mul_le_mul_of_nonneg_left h2 (exp_pos (lv.h lamf * (τ - se))).le
        have hcan : exp (lv.h lamf * (τ - se)) * (exp (-lv.h lamf * (τ - se)) * √(fullGalWtdHorizSq hP N K i i Uτ)) =
            √(fullGalWtdHorizSq hP N K i i Uτ) := by rw [← mul_assoc, ← exp_add]; simp
        linarith
      exact (hFlat0 hN hlamf_pos 0 a Uτ).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVτ hMφ_pos.le) (Real.sqrt_nonneg _)).trans_eq (by ring))
    have hY0 := hY_of_ab 0 _ (by positivity) hab0
    have hV_sub : lv.L ^ (12 : ℝ) * V_max ≤ 2 * C_vh * lv.L ^ (24 : ℝ) * (I_m + lv.L ^ (-Pm) * Y i) := by
      have h12_12 : lv.L ^ (12 : ℝ) * lv.L ^ (12 : ℝ) = lv.L ^ (24 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num
      have hL12_le24 : lv.L ^ (12 : ℝ) ≤ lv.L ^ (24 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      calc lv.L ^ (12 : ℝ) * V_max
          ≤ lv.L ^ (12 : ℝ) * (2 * C_vh * (lv.L ^ (24.5 : ℝ) * (A₁ + A₂) + lv.L ^ (12 : ℝ) * ε * Y i)) :=
            mul_le_mul_of_nonneg_left hVmax_le (by positivity)
        _ ≤ lv.L ^ (12 : ℝ) * (2 * C_vh * (I_m + lv.L ^ (12 : ℝ) * lv.L ^ (-Pm) * Y i)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hL245_le_Im ?_) (by positivity)) (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεPm (by positivity)) (hY_nn i)
        _ = 2 * C_vh * (lv.L ^ (12 : ℝ) * I_m + (lv.L ^ (12 : ℝ) * lv.L ^ (12 : ℝ)) * (lv.L ^ (-Pm) * Y i)) := by ring
        _ ≤ 2 * C_vh * (lv.L ^ (24 : ℝ) * I_m + lv.L ^ (24 : ℝ) * (lv.L ^ (-Pm) * Y i)) := by
            rw [h12_12]
            exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hL12_le24 hIm_nn) le_rfl) (by positivity)
        _ = 2 * C_vh * lv.L ^ (24 : ℝ) * (I_m + lv.L ^ (-Pm) * Y i) := by ring
    have hinner_le : I_m + C_h * lv.L ^ (12 : ℝ) * (M_φ * V_max + C_sm_tot * lv.L ^ (-22 : ℝ) * Y 0 + C_cr * ε * Y i + A₂) ≤
        (1 + C_h * (M_φ * (2 * C_vh) + C_flat + C_sm_tot + C_cr + 1)) *
          (I_m + lv.L ^ (24 : ℝ) * (I_m + lv.L ^ (-Pm) * Y i) + lv.L ^ (-10 : ℝ) * Y 0 + lv.L ^ (12 - Pm) * Y i) := by
      have ht1 : C_h * lv.L ^ (12 : ℝ) * (M_φ * V_max) ≤
          (C_h * (M_φ * (2 * C_vh))) * (lv.L ^ (24 : ℝ) * (I_m + lv.L ^ (-Pm) * Y i)) := by
        have := mul_le_mul_of_nonneg_left hV_sub (by positivity : 0 ≤ C_h * M_φ)
        linarith
      have ht2 : C_h * lv.L ^ (12 : ℝ) * (C_sm_tot * lv.L ^ (-22 : ℝ) * Y 0) =
          (C_h * C_sm_tot) * (lv.L ^ (-10 : ℝ) * Y 0) := by
        calc _ = C_h * C_sm_tot * (lv.L ^ (12 : ℝ) * lv.L ^ (-22 : ℝ)) * Y 0 := by ring
          _ = _ := by rw [hL12_m22]; ring
      have ht3 : C_h * lv.L ^ (12 : ℝ) * (C_cr * ε * Y i) ≤ (C_h * C_cr) * (lv.L ^ (12 - Pm) * Y i) := by
        calc C_h * lv.L ^ (12 : ℝ) * (C_cr * ε * Y i)
            ≤ C_h * lv.L ^ (12 : ℝ) * (C_cr * lv.L ^ (-Pm) * Y i) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεPm hCcr_pos.le) (hY_nn i)) (by positivity)
          _ = C_h * C_cr * ((lv.L ^ (12 : ℝ) * lv.L ^ (-Pm)) * Y i) := by ring
          _ = _ := by rw [hL12_mPm]
      have ht4 : C_h * lv.L ^ (12 : ℝ) * A₂ ≤ (C_h * 1) * I_m := by
        have := mul_le_mul_of_nonneg_left hA2_le_Im hCh_pos.le; linarith
      have hnn1 : 0 ≤ I_m := hIm_nn
      have hnn2 : 0 ≤ lv.L ^ (24 : ℝ) * (I_m + lv.L ^ (-Pm) * Y i) := by positivity
      have hnn3 : 0 ≤ lv.L ^ (-10 : ℝ) * Y 0 := mul_nonneg (by positivity) (hY_nn 0)
      have hnn4 : 0 ≤ lv.L ^ (12 - Pm) * Y i := mul_nonneg (by positivity) (hY_nn i)
      have hp1 : 0 ≤ C_h * (M_φ * (2 * C_vh)) := by positivity
      have hp2 : 0 ≤ C_h * C_flat := by positivity
      have hp3 : 0 ≤ C_h * C_sm_tot := by positivity
      have hp4 : 0 ≤ C_h * C_cr := by positivity
      have hexp : I_m + C_h * lv.L ^ (12 : ℝ) * (M_φ * V_max + C_sm_tot * lv.L ^ (-22 : ℝ) * Y 0 + C_cr * ε * Y i + A₂) ≤
          (1 + C_h) * I_m + (C_h * (M_φ * (2 * C_vh))) * (lv.L ^ (24 : ℝ) * (I_m + lv.L ^ (-Pm) * Y i)) +
          (C_h * C_sm_tot) * (lv.L ^ (-10 : ℝ) * Y 0) + (C_h * C_cr) * (lv.L ^ (12 - Pm) * Y i) := by
        linarith only [ht1, ht2, ht3, ht4]
      refine hexp.trans (sum4_factor_le hnn1 hnn2 hnn3 hnn4 ?_ ?_ ?_ ?_)
      · linarith only [hp1, hp2, hp3, hp4, hCh_pos]
      · linarith only [hp1, hp2, hp3, hp4, hCh_pos]
      · linarith only [hp1, hp2, hp3, hp4, hCh_pos]
      · linarith only [hp1, hp2, hp3, hp4, hCh_pos]
    have hCstep_ge : ((m + 1 : ℕ) : ℝ) ^ 2 * (1 + C_h * (M_φ * (2 * C_vh) + C_flat + C_sm_tot + C_cr + 1)) ≤ C_step := by
      rw [hCstep_eq]; exact le_max_right _ _
    exact hY0.trans ((mul_le_mul_of_nonneg_left hinner_le (sq_nonneg _)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hCstep_ge (by positivity)))
  have hstep_ind : ∀ j < i, Y (j + 1) ≤ C_step * (I_m + lv.L ^ (12 : ℝ) * Y j +
      lv.L ^ (-10 : ℝ) * Y (j + 1) + lv.L ^ (12 - Pm) * Y i) := by
    intro j hj
    have hY_mono : Y 0 ≤ Y j := by
      set s0 := (hY_ex 0).choose
      have hs0 : s0 ∈ Icc se 0 := (hY_ex 0).choose_spec.1
      have hproj : Set.projIcc se 0 hse s0 = ⟨s0, hs0⟩ := Set.projIcc_of_mem hse hs0
      dsimp only [Y]; rw [hproj]
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (fullGalHmJSq_mono_j hlo hlt (Nat.zero_le j) _)) (exp_pos _).le).trans
        (hY_bd j ⟨s0, hs0⟩)
    -- Wait: for `b = 0` we don't even need `Y 0` — we ALREADY know `b = 0` satisfies the `j = 0` bound ≤ `Y 0` ≤ `Y j`!
    -- Even better: for `a + b ≤ i, b ≤ j + 1`:
    -- - if `b = 0`: `exp(-h(s-se)) * √(fullGalDxySq a 0 (U s)) ≤ Y 0 ≤ Y j ≤ lv.L^12 * Y j`!!
    -- - if `1 ≤ b`: `fullGalFlatOp_inner_triangular_le` gives `C_flat * Y (b - 1) ≤ C_flat * Y j`!
    have hab_j1 : ∀ a b : ℕ, a + b ≤ i → b ≤ j + 1 → ∀ s : Icc se 0,
        exp (-lv.h lamf * ((s : ℝ) - se)) * √(fullGalDxySq hlo hlt N K i a b (U s)) ≤
          I_m + C_h * lv.L ^ (12 : ℝ) * (C_flat * Y j + C_sm_tot * lv.L ^ (-22 : ℝ) * Y (j + 1) + C_cr * ε * Y i + A₂) +
          lv.L ^ (12 : ℝ) * Y j := by
      intro a b hab hbj1 s
      rcases Nat.eq_zero_or_pos b with rfl | hb1
      · have hle_Y0 : exp (-lv.h lamf * ((s : ℝ) - se)) * √(fullGalDxySq hlo hlt N K i a 0 (U s)) ≤ Y 0 :=
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (fullGalDxySq_le_hmJSq hlo hlt hab le_rfl (U s))) (exp_pos _).le).trans
            (hY_bd 0 s)
        have h1_le_L12 : (1 : ℝ) ≤ lv.L ^ (12 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
        have hle_L12 : Y j ≤ lv.L ^ (12 : ℝ) * Y j := by
          simpa using mul_le_mul_of_nonneg_right h1_le_L12 (hY_nn j)
        have hnn_other : 0 ≤ I_m + C_h * lv.L ^ (12 : ℝ) *
            (C_flat * Y j + C_sm_tot * lv.L ^ (-22 : ℝ) * Y (j + 1) + C_cr * ε * Y i + A₂) := by
          have := hY_nn j; have := hY_nn (j + 1); have := hY_nn i; positivity
        linarith
      · have hdec := hstep_ab (j + 1) a b (by omega) hab hbj1 (C_flat * Y j) (mul_nonneg hCflat_pos.le (hY_nn j)) (by
          intro τ hτ Uτ
          have hsτ_val : ((Set.projIcc se 0 hse τ : Icc se 0) : ℝ) = τ := congrArg Subtype.val (Set.projIcc_of_mem hse hτ)
          have hYbm1_le : √(fullGalHmJSq hlo hlt N K i i (b - 1) Uτ) ≤ Y j * exp (lv.h lamf * (τ - se)) := by
            have h1 : √(fullGalHmJSq hlo hlt N K i i (b - 1) Uτ) ≤ √(fullGalHmJSq hlo hlt N K i i j Uτ) :=
              Real.sqrt_le_sqrt (fullGalHmJSq_mono_j hlo hlt (by omega) Uτ)
            have h2 := hY_bd j (Set.projIcc se 0 hse τ); rw [hsτ_val] at h2
            have hmul := mul_le_mul_of_nonneg_left h2 (exp_pos (lv.h lamf * (τ - se))).le
            have hcan : exp (lv.h lamf * (τ - se)) * (exp (-lv.h lamf * (τ - se)) * √(fullGalHmJSq hlo hlt N K i i j Uτ)) =
                √(fullGalHmJSq hlo hlt N K i i j Uτ) := by rw [← mul_assoc, ← exp_add]; simp
            linarith
          have hfl_at : |⟪fullGalDerivToL2CLM hP N K i a b (fullGalFlatOp hS N K i hN hlamf_pos 0 Uτ),
                fullL2ParsevalM S.P N K (fullGalDerivToL2CLM hP N K i a b Uτ)⟫| ≤
              C_flat * √(fullGalHmJSq hlo hlt N K i i (b - 1) Uτ) * √(fullGalDxySq hlo hlt N K i a b Uτ) := by
            rcases hi with rfl | rfl
            · have h1 := hFlat1 hN le_rfl hlamf_pos 0 a b hb1 hab Uτ
              simp only [abs_zero, add_zero, mul_one] at h1
              refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
              rw [hCflat_eq]
              exact mul_le_mul (le_max_left _ _) hlamf_lt.le hlamf_pos.le (le_trans hCfl1_pos.le (le_max_left C_fl1 C_fl2))
            · have h1 := hFlat2 hN le_rfl hlamf_pos 0 a b hb1 hab Uτ
              simp only [abs_zero, add_zero, mul_one] at h1
              refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
              rw [hCflat_eq]
              exact mul_le_mul (le_max_right _ _) hlamf_lt.le hlamf_pos.le (le_trans hCfl1_pos.le (le_max_left C_fl1 C_fl2))
          refine hfl_at.trans ?_
          have h2 := mul_le_mul_of_nonneg_left hYbm1_le hCflat_pos.le
          have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (fullGalDxySq hlo hlt N K i a b Uτ))
          linarith) s
        have hnn : 0 ≤ lv.L ^ (12 : ℝ) * Y j := mul_nonneg (by positivity) (hY_nn j)
        linarith
    have hYj1 := hY_of_ab (j + 1) _ (by have := hY_nn j; have := hY_nn (j + 1); have := hY_nn i; positivity) hab_j1
    have hinner_le : I_m + C_h * lv.L ^ (12 : ℝ) *
          (C_flat * Y j + C_sm_tot * lv.L ^ (-22 : ℝ) * Y (j + 1) + C_cr * ε * Y i + A₂) + lv.L ^ (12 : ℝ) * Y j ≤
        (1 + C_h * (M_φ * (2 * C_vh) + C_flat + C_sm_tot + C_cr + 1)) *
          (I_m + lv.L ^ (12 : ℝ) * Y j + lv.L ^ (-10 : ℝ) * Y (j + 1) + lv.L ^ (12 - Pm) * Y i) := by
      have ht2 : C_h * lv.L ^ (12 : ℝ) * (C_sm_tot * lv.L ^ (-22 : ℝ) * Y (j + 1)) =
          (C_h * C_sm_tot) * (lv.L ^ (-10 : ℝ) * Y (j + 1)) := by
        calc _ = C_h * C_sm_tot * (lv.L ^ (12 : ℝ) * lv.L ^ (-22 : ℝ)) * Y (j + 1) := by ring
          _ = _ := by rw [hL12_m22]; ring
      have ht3 : C_h * lv.L ^ (12 : ℝ) * (C_cr * ε * Y i) ≤ (C_h * C_cr) * (lv.L ^ (12 - Pm) * Y i) := by
        calc C_h * lv.L ^ (12 : ℝ) * (C_cr * ε * Y i)
            ≤ C_h * lv.L ^ (12 : ℝ) * (C_cr * lv.L ^ (-Pm) * Y i) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεPm hCcr_pos.le) (hY_nn i)) (by positivity)
          _ = C_h * C_cr * ((lv.L ^ (12 : ℝ) * lv.L ^ (-Pm)) * Y i) := by ring
          _ = _ := by rw [hL12_mPm]
      have ht4 : C_h * lv.L ^ (12 : ℝ) * A₂ ≤ (C_h * 1) * I_m := by
        have := mul_le_mul_of_nonneg_left hA2_le_Im hCh_pos.le; linarith
      have hnn1 : 0 ≤ I_m := hIm_nn
      have hnn2 : 0 ≤ lv.L ^ (12 : ℝ) * Y j := mul_nonneg (by positivity) (hY_nn j)
      have hnn3 : 0 ≤ lv.L ^ (-10 : ℝ) * Y (j + 1) := mul_nonneg (by positivity) (hY_nn (j + 1))
      have hnn4 : 0 ≤ lv.L ^ (12 - Pm) * Y i := mul_nonneg (by positivity) (hY_nn i)
      have hp1 : 0 ≤ C_h * (M_φ * (2 * C_vh)) := by positivity
      have hp2 : 0 ≤ C_h * C_flat := by positivity
      have hp3 : 0 ≤ C_h * C_sm_tot := by positivity
      have hp4 : 0 ≤ C_h * C_cr := by positivity
      have hexp : I_m + C_h * lv.L ^ (12 : ℝ) *
            (C_flat * Y j + C_sm_tot * lv.L ^ (-22 : ℝ) * Y (j + 1) + C_cr * ε * Y i + A₂) + lv.L ^ (12 : ℝ) * Y j ≤
          (1 + C_h) * I_m + (1 + C_h * C_flat) * (lv.L ^ (12 : ℝ) * Y j) +
          (C_h * C_sm_tot) * (lv.L ^ (-10 : ℝ) * Y (j + 1)) + (C_h * C_cr) * (lv.L ^ (12 - Pm) * Y i) := by
        linarith only [ht2, ht3, ht4]
      refine hexp.trans (sum4_factor_le hnn1 hnn2 hnn3 hnn4 ?_ ?_ ?_ ?_)
      · linarith only [hp1, hp2, hp3, hp4, hCh_pos]
      · linarith only [hp1, hp2, hp3, hp4, hCh_pos]
      · linarith only [hp1, hp2, hp3, hp4, hCh_pos]
      · linarith only [hp1, hp2, hp3, hp4, hCh_pos]
    have hCstep_ge : ((m + 1 : ℕ) : ℝ) ^ 2 * (1 + C_h * (M_φ * (2 * C_vh) + C_flat + C_sm_tot + C_cr + 1)) ≤ C_step := by
      rw [hCstep_eq]; exact le_max_right _ _
    exact hYj1.trans ((mul_le_mul_of_nonneg_left hinner_le (sq_nonneg _)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hCstep_ge (by positivity)))
  -- Step 6: Apply `Terminal.vertical_recovery_induction`!
  have hYi_final : Y i ≤ lv.L ^ Cm * (A₁ + A₂) := by
    have hPm_nn : 0 ≤ Pm := by linarith [hPm_ge28]
    have h1 : Y i ≤ lv.L ^ (C_ind + 1) * I_m := by
      rcases hi with rfl | rfl
      · have hLind : L_ind1 ≤ lv.L :=
          ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _) |>.trans (by rw [← hLrec_eq]; exact hL)
        have hres := (hInd1 lv.L Pm I_m Y hLind hPm_nn hIm_nn (fun j _ => hY_nn j) hbase hstep_ind).2
          ((show C_ind1 + 1 ≤ C_ind + 1 by linarith [le_max_left C_ind1 C_ind2]).trans (le_max_right (28 : ℝ) (C_ind + 1)))
        exact hres.trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [le_max_left C_ind1 C_ind2])) hIm_nn)
      · have hLind : L_ind2 ≤ lv.L :=
          ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _) |>.trans (by rw [← hLrec_eq]; exact hL)
        have hres := (hInd2 lv.L Pm I_m Y hLind hPm_nn hIm_nn (fun j _ => hY_nn j) hbase hstep_ind).2
          ((show C_ind2 + 1 ≤ C_ind + 1 by linarith [le_max_right C_ind1 C_ind2]).trans (le_max_right (28 : ℝ) (C_ind + 1)))
        exact hres.trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [le_max_right C_ind1 C_ind2])) hIm_nn)
    refine h1.trans (le_of_eq ?_)
    dsimp only [I_m, Cm]; rw [← mul_assoc, ← Real.rpow_add hLpos]
  -- Convert `Y i ≤ lv.L ^ Cm * (A₁ + A₂)` back to `HmLe i` at every `s ∈ Icc se 0`!
  intro s
  have h1 := (hY_bd i s).trans hYi_final
  have hrt : √(fullGalHmJSq hlo hlt N K i i i (U s)) ≤ lv.L ^ Cm * (A₁ + A₂) * lv.Omega lamf se s := by
    have hmul := mul_le_mul_of_nonneg_left h1 (exp_pos (lv.h lamf * ((s : ℝ) - se))).le
    have hcan : exp (lv.h lamf * ((s : ℝ) - se)) *
          (exp (-lv.h lamf * ((s : ℝ) - se)) * √(fullGalHmJSq hlo hlt N K i i i (U s))) =
        √(fullGalHmJSq hlo hlt N K i i i (U s)) := by rw [← mul_assoc, ← exp_add]; simp
    unfold Level.Omega; linarith
  have hΩs_nn : 0 ≤ lv.Omega lamf se s := (hΩ_pos s).le
  change HmLeJ (N : ℝ) S.P i i (fullGalSynth N K i (U s)) (lv.L ^ Cm * (A₁ + A₂) * lv.Omega lamf se s)
  rw [fullGalHmJSq_iff_hmLeJ hP hN hi1 le_rfl (U s) (by positivity)]
  rw [← Real.sq_sqrt (fullGalHmJSq_nonneg hlo hlt N K i i i (U s))]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2

/-! ### Section 5: Master export `SQG.TermClose.galerkin_terminal_high_bound` -/

/-- **Master uniform-in-`K` Galerkin terminal theorem (`(e:terminallow)` + `(e:terminalhigh)`):**
combines `galerkin_terminal_exists_unique` with `galerkin_vertical_recovery` to produce Galerkin
terminal solutions `(U, α, β)` at BOTH orders `i = m - 1, m` (`8 ≤ m`) with uniform-in-`K`
`HmLe 0 (wtdFn ...)`, `HmLe 0 (ranP ...)`, and `HmLe i` bounds! -/
theorem galerkin_terminal_high_bound (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (m : ℕ) (hm : 8 ≤ m) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ Pm Cm C_gal L_rec : ℝ, 28 ≤ Pm ∧ 0 ≤ Cm ∧ 1 ≤ C_gal ∧ 2 ≤ L_rec ∧
      ∀ {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {N K i : ℕ} {Ap : Finset ℕ} {rf : LateRefData} {ε : ℝ},
        L_rec ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv →
        1 ≤ N → 3 * N / 2 ≤ K → (i = m - 1 ∨ i = m) → ApStrict S lv lamf N Ap →
        0 ≤ ε → ε ≤ lv.L ^ (-Pm) →
        rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ ε →
        ∃ (hse : lv.se lamf ≤ 0)
          (Aop : ℝ → FullGalH S.P.lo S.P.hi K i →L[ℝ] FullGalH S.P.lo S.P.hi K i)
          (M_A : ℝ)
          (liftMap : (ℕ → ℝ) → (ℕ → ℝ) → FullGalH S.P.lo S.P.hi K i),
          0 ≤ M_A ∧
          (∀ s ∈ Icc (lv.se lamf) 0, ‖Aop s‖ ≤ M_A) ∧
          (∀ V : FullGalH S.P.lo S.P.hi K i,
            AEStronglyMeasurable (fun s => Aop s V) (volume.restrict (Icc (lv.se lamf) 0))) ∧
          (∀ s ∈ Icc (lv.se lamf) 0, ∀ V : FullGalH S.P.lo S.P.hi K i,
            Aop s V = fullGalProj S.P.lo S.P.hi N K i
              (fun p => linF ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K i V) p -
                rf.cr s p * dxFn (fullGalSynth N K i V) p)) ∧
          (∀ α β α' β' t,
            liftMap (fun n => α n + t * α' n) (fun n => β n + t * β' n) = liftMap α β + t • liftMap α' β') ∧
          (∀ α β, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → fullGalSynth N K i (liftMap α β) p = liftZ S lamf N Ap α β p) ∧
          (∀ α β, (liftMap α β).1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ Ap → (liftMap α β).2 n = 0) ∧
          ∀ (U_I : FullGalH S.P.lo S.P.hi K i) (F : ℝ → ℝ × ℝ → ℝ),
            ProjEq S lamf N Ap (fullGalSynth N K i U_I) (fun _ => 0) (fun _ => 0) →
            Src N S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F →
            ∃ (U : C(Icc (lv.se lamf) 0, FullGalH S.P.lo S.P.hi K i)) (α β : ℕ → ℝ),
              (∀ n ∉ Ap, α n = 0 ∧ β n = 0) ∧
              (∀ s : Icc (lv.se lamf) 0, U s = (U_I + liftMap α β) + ∫ τ in (lv.se lamf)..(s : ℝ),
                (Aop τ (U (Set.projIcc (lv.se lamf) 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ))) ∧
              ProjEq S lamf N Ap (fullGalSynth N K i (U ⟨0, right_mem_Icc.mpr hse⟩)) (fun _ => 0) (fun _ => 0) ∧
              (∀ A₁ A₂ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ →
                HmLe (N : ℝ) S.P 0 (fullGalSynth N K i U_I) A₁ →
                (∀ s ∈ Icc (lv.se lamf) 0, HmLe (N : ℝ) S.P 0 (F s) (A₂ * lv.Omega lamf (lv.se lamf) s)) →
                (∀ s : Icc (lv.se lamf) 0,
                  HmLe (N : ℝ) S.P 0 (wtdFn S.P (fullGalSynth N K i (U s)))
                    (C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂) * lv.Omega lamf (lv.se lamf) s)) ∧
                HmLe (N : ℝ) S.P 0 (ranP S lamf N Ap α β) (C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂))) ∧
              (∀ A₁ A₂ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ →
                HmLe (N : ℝ) S.P i (fullGalSynth N K i U_I) A₁ →
                (∀ s ∈ Icc (lv.se lamf) 0, HmLe (N : ℝ) S.P i (F s) (A₂ * lv.Omega lamf (lv.se lamf) s)) →
                ∀ s : Icc (lv.se lamf) 0,
                  HmLe (N : ℝ) S.P i (fullGalSynth N K i (U s))
                    (lv.L ^ Cm * (A₁ + A₂) * lv.Omega lamf (lv.se lamf) s)) := by
  obtain ⟨C_gal, L_gal, hCgal1, hLgal2, hGal⟩ := galerkin_terminal_exists_unique ϱ hS m hm C₀ hC₀
  obtain ⟨Pm, Cm, L_vrec, hPm28, hCm0, hLvrec2, hVrec⟩ := galerkin_vertical_recovery ϱ hS m hm C₀ hC₀ C_gal hCgal1
  refine ⟨Pm, Cm, C_gal, max L_gal L_vrec, hPm28, hCm0, hCgal1, hLgal2.trans (le_max_left _ _), ?_⟩
  intro lv lamf q Pv N K i Ap rf ε hL hLv hT hN hK hi hAp hε0 hεPm hOK
  have hL2 : 2 ≤ lv.L := (hLgal2.trans (le_max_left _ _)).trans hL
  have hL1 : 1 ≤ lv.L := by linarith
  have hLpos : 0 < lv.L := by linarith
  have hε28 : ε ≤ 1 / lv.L ^ 28 := by
    refine hεPm.trans ?_
    rw [one_div, ← Real.rpow_natCast lv.L 28, ← Real.rpow_neg hLpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num; linarith)
  obtain ⟨hse, Aop, M_A, liftMap, hMA, hAop_bd, hAop_sot, hAop_eq, hlift_lin, hlift_eq, hlift_supp, hSolve⟩ :=
    hGal ((le_max_left _ _).trans hL) hLv hT hN hK hi hAp hε0 hε28 hOK
  refine ⟨hse, Aop, M_A, liftMap, hMA, hAop_bd, hAop_sot, hAop_eq, hlift_lin, hlift_eq, hlift_supp, ?_⟩
  intro U_I F hUI_proj hF_src
  obtain ⟨U, α, β, hαβ_supp, hU_mild, hU_term, hLow⟩ := hSolve U_I F hUI_proj hF_src
  refine ⟨U, α, β, hαβ_supp, hU_mild, hU_term, hLow, ?_⟩
  intro A₁ A₂ hA1 hA2 hUI_hm hF_hm
  have hUI_0 : HmLe (N : ℝ) S.P 0 (fullGalSynth N K i U_I) A₁ := hmLeRaw_mono_order (Nat.zero_le i) hUI_hm
  have hF_0 : ∀ s ∈ Icc (lv.se lamf) 0, HmLe (N : ℝ) S.P 0 (F s) (A₂ * lv.Omega lamf (lv.se lamf) s) :=
    fun s hs => hmLeRaw_mono_order (Nat.zero_le i) (hF_hm s hs)
  obtain ⟨hU_wtd0, hran_hm⟩ := hLow A₁ A₂ hA1 hA2 hUI_0 hF_0
  exact hVrec ((le_max_right _ _).trans hL) hLv hT hN hK hi hAp hε0 hεPm hOK hse Aop M_A U_I (liftMap α β) α β F U
    A₁ A₂ hMA hA1 hA2 hAop_bd hAop_sot hAop_eq (hlift_eq α β) (hlift_supp α β) hF_src hU_mild hUI_hm hF_hm hU_wtd0 hran_hm

end SQG.TermClose
