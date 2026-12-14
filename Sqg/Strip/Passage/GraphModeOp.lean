/-
Per-mode graph operator `graphOpPair` on `H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j`,
exact intertwining with `(opDCLM, opKCLM)` on `L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi`,
vertical `H^j(E)` recovery (`(e:triangular)`, `sqg.tex` §9.5), and uniform `H^j(E)` eigenfunction
lift `liftH1D` for arbitrary `(κ, B, z)` (`sqg.tex` §§9.5–9.6).
-/
import Sqg.Strip.Passage.ModeOperators
import Sqg.Strip.Passage.WeightAlign
import Sqg.Strip.Passage.ModeODE
import Sqg.Strip.Passage.LiftBootstrap

open Real Set MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace SQG.PassageAux

/-! ### Part 1: Smooth profile coefficients & `graphOpSingle`, `graphOpPair` on `H1D` -/

lemma stripU_odd_good {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (y : ℝ) :
    S.U (-y) = -S.U y := by
  rw [hS.hU]; unfold stripU
  have hp_odd : ∀ z : ℝ, S.P.p (-z) = -S.P.p z := fun z => by
    unfold Profile.p; rw [Real.sign_neg, hS.strip.φ_even]; ring
  have h1 := Measure.integral_comp_mul_left (fun z : ℝ => log |-y - z| * S.P.p z) (-1)
  simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at h1
  have h2 : (fun z : ℝ => log |-y - -z| * S.P.p (-z)) = fun z => -(log |y - z| * S.P.p z) := by
    ext z; rw [show -y - -z = -(y - z) by ring, abs_neg, hp_odd]; ring
  rw [h2, integral_neg] at h1
  rw [← h1]; ring

lemma stripUB_contDiff {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (B : ℝ) :
    ContDiff ℝ ∞ (S.UB B) := by
  have hU : ContDiff ℝ ∞ S.U := by rw [hS.hU]; exact stripU_contDiff hS.strip
  exact hU.add (contDiff_const.mul contDiff_id)

lemma stripUB_odd {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (B y : ℝ) :
    S.UB B (-y) = -S.UB B y := by
  unfold Shear.UB; rw [stripU_odd_good hS y]; ring

lemma stripUB_deriv_bound {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (B : ℝ) (r : ℕ), r ≤ j → ∀ y ∈ symE S.P.lo S.P.hi,
      |iteratedDeriv r (S.UB B) y| ≤ M * (1 + |B|) := by
  have hU : ContDiff ℝ ∞ S.U := by rw [hS.hU]; exact stripU_contDiff hS.strip
  have hcomp : IsCompact (symE S.P.lo S.P.hi) := isCompact_symE hS.strip.lo_pos
  have hU_bd : ∀ r : Fin (j + 1), ∃ M_r : ℝ, 0 ≤ M_r ∧ ∀ y ∈ symE S.P.lo S.P.hi,
      |iteratedDeriv r.1 S.U y| ≤ M_r := fun r => by
    obtain ⟨Mr, hMr⟩ := hcomp.exists_bound_of_continuousOn
      (contDiff_infty_iteratedDeriv_1d hU r.1).continuous.continuousOn
    exact ⟨max Mr 0, le_max_right _ _, fun y hy =>
      (show |iteratedDeriv r.1 S.U y| ≤ Mr by simpa [Real.norm_eq_abs] using hMr y hy).trans (le_max_left _ _)⟩
  choose Mr hMr_nn hMr using hU_bd
  set M_U : ℝ := ∑ r : Fin (j + 1), Mr r
  set M : ℝ := M_U + S.P.hi + 1
  have hhi_pos : 0 < S.P.hi := lt_trans hS.strip.lo_pos hS.strip.lo_lt_hi
  have hMU_nn : 0 ≤ M_U := Finset.sum_nonneg fun r _ => hMr_nn r
  refine ⟨M, by positivity, fun B r hr y hy => ?_⟩
  have hadd : iteratedDeriv r (S.UB B) y =
      iteratedDeriv r S.U y + iteratedDeriv r (fun t => B * t) y := by
    change iteratedDeriv r (S.U + fun t => B * t) y = _
    exact iteratedDeriv_add (hU.contDiffAt.of_le (by exact_mod_cast le_top))
      ((contDiff_const.mul contDiff_id).contDiffAt.of_le (by exact_mod_cast le_top))
  rw [hadd]
  have hU_le : |iteratedDeriv r S.U y| ≤ M_U :=
    (hMr ⟨r, Nat.lt_succ_of_le hr⟩ y hy).trans
      (Finset.single_le_sum (fun k _ => hMr_nn k) (Finset.mem_univ (⟨r, Nat.lt_succ_of_le hr⟩ : Fin (j + 1))))
  have hlin_le : |iteratedDeriv r (fun t => B * t) y| ≤ (S.P.hi + 1) * |B| := by
    match r with
    | 0 =>
      rw [iteratedDeriv_zero, abs_mul]
      calc |B| * |y| ≤ |B| * S.P.hi := mul_le_mul_of_nonneg_left hy.2 (abs_nonneg _)
        _ ≤ (S.P.hi + 1) * |B| := by nlinarith [abs_nonneg B]
    | 1 =>
      rw [iteratedDeriv_one]
      have hd : deriv (fun t : ℝ => B * t) y = B := by simp
      rw [hd]; nlinarith [abs_nonneg B, hhi_pos]
    | k + 2 =>
      have h1 : deriv (fun t : ℝ => B * t) = fun _ => B := by ext t; simp
      have h2 : deriv (deriv (fun t : ℝ => B * t)) = fun _ => (0 : ℝ) := by
        rw [h1]; ext t; exact deriv_const t B
      have hzero : iteratedDeriv (k + 2) (fun t : ℝ => B * t) y = 0 := by
        rw [iteratedDeriv_succ', iteratedDeriv_succ', h2]
        have : iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
          clear h1 h2 hadd hU_le hr
          induction k with
          | zero => ext t; simp
          | succ n ih => ext t; rw [iteratedDeriv_succ, ih]; exact deriv_const t 0
        rw [this]
      rw [hzero, abs_zero]; positivity
  calc |iteratedDeriv r S.U y + iteratedDeriv r (fun t => B * t) y|
      ≤ |iteratedDeriv r S.U y| + |iteratedDeriv r (fun t => B * t) y| := abs_add_le _ _
    _ ≤ M_U + (S.P.hi + 1) * |B| := add_le_add hU_le hlin_le
    _ ≤ (M_U + S.P.hi + 1) * (1 + |B|) := by nlinarith [abs_nonneg B, hMU_nn, hhi_pos]

lemma profileP_zero_outside {P : Profile} (hP : P.IsStrip) :
    ∀ y : ℝ, y ∉ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi → P.p y = 0 := by
  intro y hy
  unfold Profile.p
  rcases le_total 0 y with h0 | h0
  · have hnot : y ∉ Ioo P.lo P.hi := fun h => hy (Or.inr h)
    rw [hP.φ_zero y h0 hnot]; ring
  · have hnot : -y ∉ Ioo P.lo P.hi := fun h => hy (Or.inl ⟨by linarith [h.2], by linarith [h.1]⟩)
    rw [show P.φ y = P.φ (-y) from (hP.φ_even y).symm, hP.φ_zero (-y) (by linarith) hnot]; ring

lemma profileP_contDiff {P : Profile} (hP : P.IsStrip) : ContDiff ℝ ∞ P.p := by
  unfold Profile.p
  exact signed_contDiff_of_zero_near_zero hP.lo_pos (hP.φ_smooth.pow 2) fun y hy => by
    have hnot : y ∉ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi := by
      rintro (h | h)
      · linarith [abs_lt.1 hy, h.2]
      · linarith [abs_lt.1 hy, h.1]
    have h0 := profileP_zero_outside hP y hnot
    unfold Profile.p at h0
    rcases lt_trichotomy y 0 with hlt | rfl | hgt
    · rw [Real.sign_of_neg hlt] at h0; linarith
    · have : P.φ 0 = 0 := hP.φ_zero 0 le_rfl (fun h => by linarith [h.1, hP.lo_pos])
      rw [this]; ring
    · rw [Real.sign_of_pos hgt] at h0; linarith

lemma profileP_odd {P : Profile} (hP : P.IsStrip) (y : ℝ) : P.p (-y) = -P.p y := by
  unfold Profile.p; rw [Real.sign_neg, hP.φ_even]; ring

lemma profileE_eq_symE (P : Profile) : P.E = symE P.lo P.hi := rfl

/-- Single-component graph operator `u ↦ U_B * u - G_κ(p * u)` on `H1D S.P.lo S.P.hi j`. -/
def graphOpSingle {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (j : ℕ)
    {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    H1D S.P.lo S.P.hi j →L[ℝ] H1D S.P.lo S.P.hi j :=
  H1D.mulSmoothCLM hS.strip.lo_pos hS.strip.lo_lt_hi j (S.UB B) (stripUB_contDiff hS B) -
    gkerConvH1D hS.strip.lo_pos hS.strip.lo_lt_hi j hκ S.P.p (profileP_contDiff hS.strip)

/-- Pair graph operator on `H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j` matching `flatL_finset_trigSum`:
`(a, b) ↦ (-(κ • M b), κ • M a)`, where `M = graphOpSingle hS j hκ B`. -/
def graphOpPair {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (j : ℕ)
    {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    (H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) →L[ℝ]
      (H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) :=
  let M := graphOpSingle hS j hκ B
  (((-κ) • M).comp (ContinuousLinearMap.snd ℝ _ _)).prod
    ((κ • M).comp (ContinuousLinearMap.fst ℝ _ _))

@[simp]
lemma graphOpPair_apply {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (j : ℕ)
    {κ : ℝ} (hκ : 0 < κ) (B : ℝ) (ab : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) :
    graphOpPair hS j hκ B ab =
      (-(κ • graphOpSingle hS j hκ B ab.2), κ • graphOpSingle hS j hκ B ab.1) := by
  simp [graphOpPair]

lemma graphOpSingle_derivRep_zero {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (j : ℕ)
    {κ : ℝ} (hκ : 0 < κ) (B : ℝ) (u : H1D S.P.lo S.P.hi j) :
    ((H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 (graphOpSingle hS j hκ B u) :
        L2E S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE S.P.lo S.P.hi)]
      fun y => S.UB B y * H1D.derivRep S.P.lo S.P.hi j u 0 y -
        ∫ t in symE S.P.lo S.P.hi, gkerRaw κ (y - t) * (S.P.p t * H1D.derivRep S.P.lo S.P.hi j u 0 t) := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  have hp_cd := profileP_contDiff hS.strip
  have hp_z := profileP_zero_outside hS.strip
  have hsub : H1D.derivL2CLM hlo hlt j 0 (graphOpSingle hS j hκ B u) =
      H1D.derivL2CLM hlo hlt j 0 (H1D.mulSmoothCLM hlo hlt j (S.UB B) (stripUB_contDiff hS B) u) -
      H1D.derivL2CLM hlo hlt j 0 (gkerConvH1D hlo hlt j hκ S.P.p hp_cd u) := by
    rw [show graphOpSingle hS j hκ B u =
      H1D.mulSmoothCLM hlo hlt j (S.UB B) (stripUB_contDiff hS B) u -
      gkerConvH1D hlo hlt j hκ S.P.p hp_cd u from rfl, map_sub]
  rw [hsub]
  have hp_rep := (H1D.mulSmoothCLM_derivRep hlo hlt j S.P.p hp_cd u 0 (Nat.zero_le j)).1
  filter_upwards [Lp.coeFn_sub
      (H1D.derivL2CLM hlo hlt j 0 (H1D.mulSmoothCLM hlo hlt j (S.UB B) (stripUB_contDiff hS B) u))
      (H1D.derivL2CLM hlo hlt j 0 (gkerConvH1D hlo hlt j hκ S.P.p hp_cd u)),
    H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) _,
    H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) _,
    (H1D.mulSmoothCLM_derivRep hlo hlt j (S.UB B) (stripUB_contDiff hS B) u 0 (Nat.zero_le j)).1,
    (gkerConvH1D_derivRep hlo hlt j hκ S.P.p hp_cd hp_z u 0 (Nat.zero_le j)).1] with y h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, h3, h4, h5]
  simp only [Nat.zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, Nat.sub_self,
    iteratedDeriv_zero, one_mul]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hp_rep] with t ht
  rw [ht]
  simp only [Nat.zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, Nat.sub_self,
    iteratedDeriv_zero, one_mul]

/-- Exact consistency of `graphOpSingle` with `H1D.inclCLM` across orders `i ≤ j`. -/
lemma graphOpSingle_inclCLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {i j : ℕ} (hij : i ≤ j)
    {κ : ℝ} (hκ : 0 < κ) (B : ℝ) (u : H1D S.P.lo S.P.hi j) :
    H1D.inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi hij (graphOpSingle hS j hκ B u) =
      graphOpSingle hS i hκ B (H1D.inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi hij u) := by
  rw [show graphOpSingle hS j hκ B u =
      H1D.mulSmoothCLM hS.strip.lo_pos hS.strip.lo_lt_hi j (S.UB B) (stripUB_contDiff hS B) u -
      gkerConvH1D hS.strip.lo_pos hS.strip.lo_lt_hi j hκ S.P.p (profileP_contDiff hS.strip) u from rfl,
    show graphOpSingle hS i hκ B (H1D.inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi hij u) =
      H1D.mulSmoothCLM hS.strip.lo_pos hS.strip.lo_lt_hi i (S.UB B) (stripUB_contDiff hS B)
        (H1D.inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi hij u) -
      gkerConvH1D hS.strip.lo_pos hS.strip.lo_lt_hi i hκ S.P.p (profileP_contDiff hS.strip)
        (H1D.inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi hij u) from rfl,
    map_sub, H1D.inclCLM_mulSmoothCLM,
    gkerConvH1D_inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi hij hκ S.P.p
      (profileP_contDiff hS.strip) (profileP_zero_outside hS.strip)]

/-- Exact consistency of `graphOpPair` with `H1D.inclCLM` across orders `i ≤ j`. -/
lemma graphOpPair_inclCLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {i j : ℕ} (hij : i ≤ j)
    {κ : ℝ} (hκ : 0 < κ) (B : ℝ) (ab : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) :
    (H1D.inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi hij (graphOpPair hS j hκ B ab).1,
     H1D.inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi hij (graphOpPair hS j hκ B ab).2) =
      graphOpPair hS i hκ B
        (H1D.inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi hij ab.1,
         H1D.inclCLM hS.strip.lo_pos hS.strip.lo_lt_hi hij ab.2) := by
  simp only [graphOpPair_apply, map_neg, map_smul, graphOpSingle_inclCLM]

/-- Operator-norm bound for `gkerConvH1D`: `‖gkerConvH1D κ p‖ ≤ C_j * κ⁻¹`. -/
lemma gkerConvH1D_opNorm_le {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j : ℕ)
    (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    (hp_zero : ∀ y, y ∉ Ioo (-hi) (-lo) ∪ Ioo lo hi → p y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {κ : ℝ} (hκ : 0 < κ),
      ‖gkerConvH1D hlo hlt j hκ p hp‖ ≤ C * κ⁻¹ := by
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
  obtain ⟨C_rev, hC_rev_nn, hC_rev⟩ := H1D.norm_le_sum_derivL2 hlo hlt j
  set M_p := H1D.mulSmoothCLM hlo hlt j p hp
  set S_op : ℝ := ∑ r : Fin (j + 1), ‖(H1D.derivL2CLM hlo hlt j r.1).comp M_p‖
  refine ⟨C_rev * S_op, by positivity, fun {κ} hκ => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have h1 := hC_rev (gkerConvH1D hlo hlt j hκ p hp u)
  have hterm : ∀ r : Fin (j + 1),
      ‖H1D.derivL2CLM hlo hlt j r.1 (gkerConvH1D hlo hlt j hκ p hp u)‖ ≤
        κ⁻¹ * ‖((H1D.derivL2CLM hlo hlt j r.1).comp M_p) u‖ := by
    intro r
    have hr_le : r.1 ≤ j := Nat.lt_succ_iff.1 r.2
    have heq : H1D.derivL2CLM hlo hlt j r.1 (gkerConvH1D hlo hlt j hκ p hp u) =
        gkerConvL2CLM hlo hκ (((H1D.derivL2CLM hlo hlt j r.1).comp M_p) u) := by
      refine Lp.ext ?_
      filter_upwards [H1D.derivL2CLM_coeFn hlo hlt j r.1 hr_le _,
        (gkerConvH1D_derivRep hlo hlt j hκ p hp hp_zero u r.1 hr_le).1,
        gkerConvL2CLM_coeFn hlo hκ _] with y ha hb hc
      rw [ha, hb, hc]
      refine integral_congr_ae ?_
      filter_upwards [H1D.derivL2CLM_coeFn hlo hlt j r.1 hr_le (M_p u)] with t ht
      rw [ContinuousLinearMap.comp_apply, ht]
    rw [heq]
    exact ((gkerConvL2CLM hlo hκ).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (gkerConvL2CLM_opNorm_le hlo hκ) (norm_nonneg _))
  have hsum : (∑ r : Fin (j + 1), ‖H1D.derivL2CLM hlo hlt j r.1 (gkerConvH1D hlo hlt j hκ p hp u)‖) ≤
      S_op * κ⁻¹ * ‖u‖ := by
    calc ∑ r : Fin (j + 1), ‖H1D.derivL2CLM hlo hlt j r.1 (gkerConvH1D hlo hlt j hκ p hp u)‖
        ≤ ∑ r : Fin (j + 1), κ⁻¹ * ‖((H1D.derivL2CLM hlo hlt j r.1).comp M_p) u‖ :=
          Finset.sum_le_sum fun r _ => hterm r
      _ ≤ ∑ r : Fin (j + 1), κ⁻¹ * (‖(H1D.derivL2CLM hlo hlt j r.1).comp M_p‖ * ‖u‖) :=
          Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (((H1D.derivL2CLM hlo hlt j r.1).comp M_p).le_opNorm u) (by positivity)
      _ = S_op * κ⁻¹ * ‖u‖ := by
          dsimp only [S_op]; rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by ring
  calc ‖gkerConvH1D hlo hlt j hκ p hp u‖
      ≤ C_rev * (S_op * κ⁻¹ * ‖u‖) := h1.trans (mul_le_mul_of_nonneg_left hsum hC_rev_nn)
    _ = C_rev * S_op * κ⁻¹ * ‖u‖ := by ring

/-- Operator-norm bound for `graphOpPair`: `‖graphOpPair κ B‖ ≤ C_j * (κ * (1 + |B|) + 1)`. -/
theorem graphOpPair_opNorm_le {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (j : ℕ) :
    ∃ C_op : ℝ, 0 ≤ C_op ∧ ∀ {κ : ℝ} (hκ : 0 < κ) (B : ℝ),
      ‖graphOpPair hS j hκ B‖ ≤ C_op * (κ * (1 + |B|) + 1) := by
  obtain ⟨C_mul, hC_mul_nn, hC_mul⟩ := H1D.mulSmoothCLM_opNorm_le hS.strip.lo_pos hS.strip.lo_lt_hi j
  obtain ⟨M_U, hMU_nn, hMU⟩ := stripUB_deriv_bound hS j
  obtain ⟨C_g, hCg_nn, hCg⟩ := gkerConvH1D_opNorm_le hS.strip.lo_pos hS.strip.lo_lt_hi j
    S.P.p (profileP_contDiff hS.strip) (profileP_zero_outside hS.strip)
  set C_op : ℝ := max (C_mul * M_U) C_g
  refine ⟨C_op, by positivity, fun {κ} hκ B => ?_⟩
  have hM_le : ‖graphOpSingle hS j hκ B‖ ≤ C_mul * M_U * (1 + |B|) + C_g * κ⁻¹ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hCg hκ))
    have h1 := hC_mul (S.UB B) (stripUB_contDiff hS B) (M_U * (1 + |B|)) (by positivity)
      (fun r hr y hy => hMU B r hr y hy)
    calc _ ≤ C_mul * (M_U * (1 + |B|)) := h1
      _ = C_mul * M_U * (1 + |B|) := by ring
  have hκM : κ * ‖graphOpSingle hS j hκ B‖ ≤ C_op * (κ * (1 + |B|) + 1) := by
    calc κ * ‖graphOpSingle hS j hκ B‖
        ≤ κ * (C_mul * M_U * (1 + |B|) + C_g * κ⁻¹) := mul_le_mul_of_nonneg_left hM_le hκ.le
      _ = (C_mul * M_U) * (κ * (1 + |B|)) + C_g := by field_simp [hκ.ne']
      _ ≤ C_op * (κ * (1 + |B|)) + C_op := add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (le_max_right _ _)
      _ = C_op * (κ * (1 + |B|) + 1) := by ring
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ab => ?_
  rw [graphOpPair_apply, Prod.norm_def, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
  refine max_le ?_ ?_
  · calc κ * ‖graphOpSingle hS j hκ B ab.2‖
        ≤ κ * (‖graphOpSingle hS j hκ B‖ * ‖ab.2‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hκ.le
      _ = (κ * ‖graphOpSingle hS j hκ B‖) * ‖ab.2‖ := by ring
      _ ≤ C_op * (κ * (1 + |B|) + 1) * ‖ab‖ :=
          mul_le_mul hκM (norm_snd_le ab) (norm_nonneg _) (by positivity)
  · calc κ * ‖graphOpSingle hS j hκ B ab.1‖
        ≤ κ * (‖graphOpSingle hS j hκ B‖ * ‖ab.1‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hκ.le
      _ = (κ * ‖graphOpSingle hS j hκ B‖) * ‖ab.1‖ := by ring
      _ ≤ C_op * (κ * (1 + |B|) + 1) * ‖ab‖ :=
          mul_le_mul hκM (norm_fst_le ab) (norm_nonneg _) (by positivity)

/-- Quantitative operator-norm difference bound for `graphOpPair` in `(κ, B)`:
`‖graphOpPair κ B - graphOpPair κ' B'‖ ≤ C_j * (|κ - κ'| * (1 + |B| + 1 / min κ κ') + κ' * |B - B'| + max κ κ' * log (max κ κ' / min κ κ'))`. -/
theorem graphOpPair_sub_opNorm_le {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (j : ℕ) :
    ∃ C_lip : ℝ, 0 ≤ C_lip ∧ ∀ {κ' κ : ℝ} (hκ' : 0 < κ') (hκ : 0 < κ) (B' B : ℝ),
      ‖graphOpPair hS j hκ B - graphOpPair hS j hκ' B'‖ ≤
        C_lip * (|κ - κ'| * (1 + |B| + (min κ' κ)⁻¹) + κ' * |B - B'| +
          max κ' κ * log (max κ' κ / min κ' κ)) := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  obtain ⟨C_mul, hC_mul_nn, hC_mul⟩ := H1D.mulSmoothCLM_opNorm_le hlo hlt j
  obtain ⟨M_U, hMU_nn, hMU⟩ := stripUB_deriv_bound hS j
  obtain ⟨C_g, hCg_nn, hCg⟩ := gkerConvH1D_opNorm_le hlo hlt j
    S.P.p (profileP_contDiff hS.strip) (profileP_zero_outside hS.strip)
  obtain ⟨C_gd, hCgd_nn, hCgd⟩ := gkerConvH1D_sub_opNorm_le hlo hlt j
    S.P.p (profileP_contDiff hS.strip) (profileP_zero_outside hS.strip)
  let M_y : H1D S.P.lo S.P.hi j →L[ℝ] H1D S.P.lo S.P.hi j :=
    H1D.mulSmoothCLM hlo hlt j id contDiff_id
  set C_lip : ℝ := C_mul * M_U + C_g + ‖M_y‖ + C_gd + 1
  refine ⟨C_lip, by positivity, fun {κ' κ} hκ' hκ B' B => ?_⟩
  have hmin_pos : 0 < min κ' κ := lt_min hκ' hκ
  have hmax_pos : 0 < max κ' κ := lt_max_of_lt_left hκ'
  have hlog_nn : 0 ≤ log (max κ' κ / min κ' κ) :=
    log_nonneg ((one_le_div hmin_pos).2 (le_trans (min_le_left _ _) (le_max_left _ _)))
  -- Bound `‖κ • M(κ, B) - κ' • M(κ', B')‖`
  have hdiff_single :
      ‖κ • graphOpSingle hS j hκ B - κ' • graphOpSingle hS j hκ' B'‖ ≤
        C_lip * (|κ - κ'| * (1 + |B| + (min κ' κ)⁻¹) + κ' * |B - B'| +
          max κ' κ * log (max κ' κ / min κ' κ)) := by
    have hsplit : κ • graphOpSingle hS j hκ B - κ' • graphOpSingle hS j hκ' B' =
        (κ - κ') • graphOpSingle hS j hκ B +
        κ' • (graphOpSingle hS j hκ B - graphOpSingle hS j hκ' B') := by module
    rw [hsplit]
    have hM_κ : ‖graphOpSingle hS j hκ B‖ ≤ C_mul * M_U * (1 + |B|) + C_g * κ⁻¹ := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ (hCg hκ))
      calc _ ≤ C_mul * (M_U * (1 + |B|)) :=
            hC_mul (S.UB B) (stripUB_contDiff hS B) (M_U * (1 + |B|)) (by positivity)
              (fun r hr y hy => hMU B r hr y hy)
        _ = C_mul * M_U * (1 + |B|) := by ring
    have hT1 : ‖(κ - κ') • graphOpSingle hS j hκ B‖ ≤
        (C_mul * M_U + C_g) * (|κ - κ'| * (1 + |B| + (min κ' κ)⁻¹)) := by
      rw [norm_smul, Real.norm_eq_abs]
      have hκ_inv : κ⁻¹ ≤ (min κ' κ)⁻¹ := inv_anti₀ hmin_pos (min_le_right _ _)
      have hcm_nn : 0 ≤ C_mul * M_U := mul_nonneg hC_mul_nn hMU_nn
      calc |κ - κ'| * ‖graphOpSingle hS j hκ B‖
          ≤ |κ - κ'| * (C_mul * M_U * (1 + |B|) + C_g * (min κ' κ)⁻¹) :=
            mul_le_mul_of_nonneg_left (hM_κ.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hκ_inv hCg_nn))) (abs_nonneg _)
        _ ≤ |κ - κ'| * ((C_mul * M_U + C_g) * (1 + |B| + (min κ' κ)⁻¹)) :=
            mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg B, inv_pos.2 hmin_pos, hcm_nn, hCg_nn]) (abs_nonneg _)
        _ = (C_mul * M_U + C_g) * (|κ - κ'| * (1 + |B| + (min κ' κ)⁻¹)) := by ring
    have hsub_UB : H1D.mulSmoothCLM hlo hlt j (S.UB B) (stripUB_contDiff hS B) -
        H1D.mulSmoothCLM hlo hlt j (S.UB B') (stripUB_contDiff hS B') = (B - B') • M_y := by
      refine ContinuousLinearMap.ext fun u => H1D.ext_of_derivL2_zero hlo hlt j ?_
      rw [show (H1D.mulSmoothCLM hlo hlt j (S.UB B) (stripUB_contDiff hS B) -
          H1D.mulSmoothCLM hlo hlt j (S.UB B') (stripUB_contDiff hS B')) u =
        H1D.mulSmoothCLM hlo hlt j (S.UB B) (stripUB_contDiff hS B) u -
        H1D.mulSmoothCLM hlo hlt j (S.UB B') (stripUB_contDiff hS B') u from rfl,
        show ((B - B') • M_y) u = (B - B') • M_y u from rfl, map_sub, map_smul]; refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub
          (H1D.derivL2CLM hlo hlt j 0 (H1D.mulSmoothCLM hlo hlt j (S.UB B) (stripUB_contDiff hS B) u))
          (H1D.derivL2CLM hlo hlt j 0 (H1D.mulSmoothCLM hlo hlt j (S.UB B') (stripUB_contDiff hS B') u)),
        Lp.coeFn_smul (B - B') (H1D.derivL2CLM hlo hlt j 0 (M_y u)),
        H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) _,
        H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) _,
        H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) _,
        (H1D.mulSmoothCLM_derivRep hlo hlt j (S.UB B) (stripUB_contDiff hS B) u 0 (Nat.zero_le j)).1,
        (H1D.mulSmoothCLM_derivRep hlo hlt j (S.UB B') (stripUB_contDiff hS B') u 0 (Nat.zero_le j)).1,
        (H1D.mulSmoothCLM_derivRep hlo hlt j id contDiff_id u 0 (Nat.zero_le j)).1] with y h1 h2 h3 h4 h5 h6 h7 h8
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, h5, h6, h7, h8]
      simp only [Nat.zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, Nat.sub_self,
        iteratedDeriv_zero, one_mul, id, Shear.UB]
      ring
    have hsub_g : ‖gkerConvH1D hlo hlt j hκ S.P.p (profileP_contDiff hS.strip) -
        gkerConvH1D hlo hlt j hκ' S.P.p (profileP_contDiff hS.strip)‖ ≤
        C_gd * (((min κ' κ)⁻¹ - (max κ' κ)⁻¹) + log (max κ' κ / min κ' κ)) := by
      rcases le_total κ' κ with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]; exact hCgd hκ' hκ hle
      · rw [norm_sub_rev, min_eq_right hle, max_eq_left hle]; exact hCgd hκ hκ' hle
    have hdiff_inv : κ' * ((min κ' κ)⁻¹ - (max κ' κ)⁻¹) ≤ |κ - κ'| * (min κ' κ)⁻¹ := by
      have hκ'_le : κ' ≤ max κ' κ := le_max_left _ _
      have hdiff_eq : (min κ' κ)⁻¹ - (max κ' κ)⁻¹ = |κ - κ'| / (min κ' κ * max κ' κ) := by
        rcases le_total κ' κ with hle | hle
        · rw [min_eq_left hle, max_eq_right hle, abs_of_nonneg (sub_nonneg.2 hle)]
          field_simp [hκ'.ne', hκ.ne']
        · rw [min_eq_right hle, max_eq_left hle, abs_of_nonpos (sub_nonpos.2 hle)]
          field_simp [hκ'.ne', hκ.ne']; ring
      rw [hdiff_eq]
      calc κ' * (|κ - κ'| / (min κ' κ * max κ' κ))
          = (κ' / max κ' κ) * (|κ - κ'| * (min κ' κ)⁻¹) := by field_simp [hmin_pos.ne', hmax_pos.ne']
        _ ≤ 1 * (|κ - κ'| * (min κ' κ)⁻¹) :=
            mul_le_mul_of_nonneg_right ((div_le_one hmax_pos).2 hκ'_le) (by positivity)
        _ = |κ - κ'| * (min κ' κ)⁻¹ := one_mul _
    have hT2 : ‖κ' • (graphOpSingle hS j hκ B - graphOpSingle hS j hκ' B')‖ ≤
        ‖M_y‖ * (κ' * |B - B'|) + C_gd * (|κ - κ'| * (min κ' κ)⁻¹ + max κ' κ * log (max κ' κ / min κ' κ)) := by
      have hre : graphOpSingle hS j hκ B - graphOpSingle hS j hκ' B' =
          (B - B') • M_y -
            (gkerConvH1D hlo hlt j hκ S.P.p (profileP_contDiff hS.strip) -
             gkerConvH1D hlo hlt j hκ' S.P.p (profileP_contDiff hS.strip)) := by
        unfold graphOpSingle; rw [← hsub_UB]; abel
      rw [hre, norm_smul, Real.norm_eq_abs, abs_of_pos hκ']
      have hbd1 : ‖(B - B') • M_y -
          (gkerConvH1D hlo hlt j hκ S.P.p (profileP_contDiff hS.strip) -
           gkerConvH1D hlo hlt j hκ' S.P.p (profileP_contDiff hS.strip))‖ ≤
          |B - B'| * ‖M_y‖ + C_gd * (((min κ' κ)⁻¹ - (max κ' κ)⁻¹) + log (max κ' κ / min κ' κ)) := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ hsub_g)
        rw [norm_smul, Real.norm_eq_abs]
      calc κ' * ‖(B - B') • M_y - _‖
          ≤ κ' * (|B - B'| * ‖M_y‖ + C_gd * (((min κ' κ)⁻¹ - (max κ' κ)⁻¹) + log (max κ' κ / min κ' κ))) :=
            mul_le_mul_of_nonneg_left hbd1 hκ'.le
        _ = ‖M_y‖ * (κ' * |B - B'|) + C_gd * (κ' * ((min κ' κ)⁻¹ - (max κ' κ)⁻¹) + κ' * log (max κ' κ / min κ' κ)) := by ring
        _ ≤ ‖M_y‖ * (κ' * |B - B'|) + C_gd * (|κ - κ'| * (min κ' κ)⁻¹ + max κ' κ * log (max κ' κ / min κ' κ)) := by
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hdiff_inv ?_) hCgd_nn)
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nn
    refine (norm_add_le _ _).trans ((add_le_add hT1 hT2).trans ?_)
    have h1 : |κ - κ'| * (min κ' κ)⁻¹ ≤ |κ - κ'| * (1 + |B| + (min κ' κ)⁻¹) :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg B]) (abs_nonneg _)
    set X1 : ℝ := |κ - κ'| * (1 + |B| + (min κ' κ)⁻¹)
    set X2 : ℝ := κ' * |B - B'|
    set X3 : ℝ := max κ' κ * log (max κ' κ / min κ' κ)
    have hX1 : 0 ≤ X1 := by dsimp [X1]; positivity
    have hX2 : 0 ≤ X2 := by dsimp [X2]; positivity
    have hX3 : 0 ≤ X3 := by dsimp [X3]; positivity
    have hcm_nn : 0 ≤ C_mul * M_U := mul_nonneg hC_mul_nn hMU_nn
    have hC1 : C_mul * M_U + C_g + C_gd ≤ C_lip := by dsimp [C_lip]; linarith [norm_nonneg M_y]
    have hC2 : ‖M_y‖ ≤ C_lip := by dsimp [C_lip]; linarith
    have hC3 : C_gd ≤ C_lip := by dsimp [C_lip]; linarith [norm_nonneg M_y]
    calc (C_mul * M_U + C_g) * X1 + (‖M_y‖ * X2 + C_gd * (|κ - κ'| * (min κ' κ)⁻¹ + X3))
        ≤ (C_mul * M_U + C_g) * X1 + (‖M_y‖ * X2 + C_gd * (X1 + X3)) := by
          gcongr
      _ = (C_mul * M_U + C_g + C_gd) * X1 + ‖M_y‖ * X2 + C_gd * X3 := by ring
      _ ≤ C_lip * X1 + C_lip * X2 + C_lip * X3 := by gcongr
      _ = C_lip * (X1 + X2 + X3) := by ring
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ab => ?_
  change ‖(graphOpPair hS j hκ B ab - graphOpPair hS j hκ' B' ab)‖ ≤ _
  rw [graphOpPair_apply, graphOpPair_apply, Prod.mk_sub_mk, Prod.norm_def]
  refine max_le ?_ ?_
  · have heq : -(κ • graphOpSingle hS j hκ B ab.2) - -(κ' • graphOpSingle hS j hκ' B' ab.2) =
        -((κ • graphOpSingle hS j hκ B - κ' • graphOpSingle hS j hκ' B') ab.2) := by
      change _ = -(κ • graphOpSingle hS j hκ B ab.2 - κ' • graphOpSingle hS j hκ' B' ab.2); abel
    rw [heq, norm_neg]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hdiff_single (norm_snd_le ab) (norm_nonneg _) (by positivity))
  · have heq : κ • graphOpSingle hS j hκ B ab.1 - κ' • graphOpSingle hS j hκ' B' ab.1 =
        (κ • graphOpSingle hS j hκ B - κ' • graphOpSingle hS j hκ' B') ab.1 := rfl
    rw [heq]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hdiff_single (norm_fst_le ab) (norm_nonneg _) (by positivity))

/-! ### Part 2: Exact intertwining CLMs `evenSignL2CLM`, `oddSignL2CLM`, `toPair1CLM`, `toPair2CLM` -/

private lemma measurePreserving_neg_symE {lo hi : ℝ} :
    MeasurePreserving (fun y : ℝ => -y) (volume.restrict (symE lo hi)) (volume.restrict (symE lo hi)) := by
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' symE lo hi = symE lo hi := by
    ext y; simp [symE]
  have h := (Measure.measurePreserving_neg volume).restrict_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding (symE lo hi)
  rwa [hpre] at h

private lemma setIntegral_symE_eq_add {lo hi : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi) {g : ℝ → ℝ}
    (hg : IntegrableOn g (symE lo hi) volume) :
    (∫ y in symE lo hi, g y) = (∫ y in Icc lo hi, g y) + (∫ y in Icc lo hi, g (-y)) := by
  rw [symE_eq_union hlo,
    setIntegral_union (Set.disjoint_left.2 fun y h1 h2 => by linarith [h1.2, h2.1, hlo])
      measurableSet_Icc
      (hg.mono_set (by rw [symE_eq_union hlo]; exact subset_union_left))
      (hg.mono_set (by rw [symE_eq_union hlo]; exact subset_union_right)),
    add_comm]
  congr 1
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by linarith : -hi ≤ -lo),
    ← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_comp_neg]

private lemma l2E_neg_memLp {lo hi : ℝ} (hlo : 0 < lo) (u : L2E lo hi) :
    MemLp (fun y => (u : ℝ → ℝ) (-y)) 2 (volume.restrict (Icc lo hi)) := by
  have h1 : MemLp (fun y => (u : ℝ → ℝ) (-y)) 2 (volume.restrict (symE lo hi)) :=
    (Lp.memLp u).comp_measurePreserving measurePreserving_neg_symE
  refine h1.mono_measure (Measure.restrict_mono ?_ le_rfl)
  rw [symE_eq_union hlo]; exact subset_union_right

private lemma l2E_pos_memLp {lo hi : ℝ} (hlo : 0 < lo) (u : L2E lo hi) :
    MemLp (u : ℝ → ℝ) 2 (volume.restrict (Icc lo hi)) := by
  refine (Lp.memLp u).mono_measure (Measure.restrict_mono ?_ le_rfl)
  rw [symE_eq_union hlo]; exact subset_union_right

/-- Signed-even/odd projection `(1/2) * φ(y) * (u(y) + sgn * u(-y))` from `L2E lo hi` to `L2Eplus lo hi`. -/
def signProjL2CLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (sgn : ℝ) :
    L2E S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi :=
  have hlo := hS.strip.lo_pos
  have hcomp : IsCompact (Icc S.P.lo S.P.hi) := isCompact_Icc
  let Mφ : ℝ := max (Classical.choose (hcomp.exists_bound_of_continuousOn hS.strip.φ_smooth.continuous.continuousOn)) 0
  have hMφ : ∀ y ∈ Icc S.P.lo S.P.hi, |S.P.φ y| ≤ Mφ := fun y hy =>
    (show |S.P.φ y| ≤ _ by
      simpa [Real.norm_eq_abs] using (Classical.choose_spec
        (hcomp.exists_bound_of_continuousOn hS.strip.φ_smooth.continuous.continuousOn)) y hy).trans
      (le_max_left _ _)
  have hMφ_nn : 0 ≤ Mφ := le_max_right _ _
  have hmem : ∀ u : L2E S.P.lo S.P.hi,
      MemLp (fun y => (1 / 2 : ℝ) * S.P.φ y * ((u : ℝ → ℝ) y + sgn * (u : ℝ → ℝ) (-y))) 2
        (μEplus S.P.lo S.P.hi) := fun u => by
    rw [memLp_μEplus_iff]
    have hsum : MemLp (fun y => (u : ℝ → ℝ) y + sgn * (u : ℝ → ℝ) (-y)) 2
        (volume.restrict (Icc S.P.lo S.P.hi)) :=
      (l2E_pos_memLp hlo u).add ((l2E_neg_memLp hlo u).const_mul sgn)
    refine (hsum.norm.const_mul ((1 / 2 : ℝ) * Mφ)).mono'
      ((continuous_const.mul hS.strip.φ_smooth.continuous).aestronglyMeasurable.mul hsum.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hMφ y hy) (by norm_num)) (abs_nonneg _)
  LinearMap.mkContinuous
    { toFun := fun u => (hmem u).toLp _
      map_add' := fun u v => by
        refine L2Eplus.ext ?_
        have hpos_add : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
            ((u + v : L2E S.P.lo S.P.hi) : ℝ → ℝ) y = (u : ℝ → ℝ) y + (v : ℝ → ℝ) y := by
          have h := Lp.coeFn_add u v
          have hsub : Icc S.P.lo S.P.hi ⊆ symE S.P.lo S.P.hi := by
            rw [symE_eq_union hlo]; exact subset_union_right
          exact ae_mono (Measure.restrict_mono hsub le_rfl) h
        have hneg_add : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
            ((u + v : L2E S.P.lo S.P.hi) : ℝ → ℝ) (-y) = (u : ℝ → ℝ) (-y) + (v : ℝ → ℝ) (-y) := by
          have h := measurePreserving_neg_symE.quasiMeasurePreserving.ae (Lp.coeFn_add u v)
          have hsub : Icc S.P.lo S.P.hi ⊆ symE S.P.lo S.P.hi := by
            rw [symE_eq_union hlo]; exact subset_union_right
          exact ae_mono (Measure.restrict_mono hsub le_rfl) h
        filter_upwards [ae_μEplus_iff.1 (MemLp.coeFn_toLp (hmem (u + v))),
          ae_μEplus_iff.1 (Lp.coeFn_add ((hmem u).toLp _) ((hmem v).toLp _)),
          ae_μEplus_iff.1 (MemLp.coeFn_toLp (hmem u)),
          ae_μEplus_iff.1 (MemLp.coeFn_toLp (hmem v)), hpos_add, hneg_add] with y h1 h2 h3 h4 hp hn
        rw [h1, h2, Pi.add_apply, h3, h4, hp, hn]; ring
      map_smul' := fun r u => by
        refine L2Eplus.ext ?_
        have hsub : Icc S.P.lo S.P.hi ⊆ symE S.P.lo S.P.hi := by
          rw [symE_eq_union hlo]; exact subset_union_right
        have hpos_sm := ae_mono (Measure.restrict_mono hsub le_rfl) (Lp.coeFn_smul r u)
        have hneg_sm := ae_mono (Measure.restrict_mono hsub le_rfl)
          (measurePreserving_neg_symE.quasiMeasurePreserving.ae (Lp.coeFn_smul r u))
        filter_upwards [ae_μEplus_iff.1 (MemLp.coeFn_toLp (hmem (r • u))),
          ae_μEplus_iff.1 (Lp.coeFn_smul r ((hmem u).toLp _)),
          ae_μEplus_iff.1 (MemLp.coeFn_toLp (hmem u)), hpos_sm, hneg_sm] with y h1 h2 h3 hp hn
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, smul_eq_mul, h3]
        simp only [Pi.smul_apply, smul_eq_mul] at hp hn
        rw [hp, hn]; ring }
    (Mφ * (1 + |sgn|))
    (fun u => by
      have hle := hS.strip.lo_lt_hi.le
      have hsq_u : ‖u‖ ^ 2 = (∫ y in Icc S.P.lo S.P.hi, (u : ℝ → ℝ) y ^ 2) +
          (∫ y in Icc S.P.lo S.P.hi, (u : ℝ → ℝ) (-y) ^ 2) := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq_sq : (∫ y in symE S.P.lo S.P.hi, @inner ℝ _ _ ((u : ℝ → ℝ) y) ((u : ℝ → ℝ) y)) =
            ∫ y in symE S.P.lo S.P.hi, (u : ℝ → ℝ) y ^ 2 := by
          refine setIntegral_congr_fun (measurableSet_symE hlo) fun y _ => by
            simp only [RCLike.inner_apply, conj_trivial, sq]
        rw [heq_sq]
        exact setIntegral_symE_eq_add hlo hle (Lp.memLp u).integrable_sq
      have hsq_lhs : ‖(hmem u).toLp _‖ ^ 2 =
          2 * ∫ y in Icc S.P.lo S.P.hi, ((1 / 2 : ℝ) * S.P.φ y * ((u : ℝ → ℝ) y + sgn * (u : ℝ → ℝ) (-y))) ^ 2 := by
        rw [L2Eplus_norm_sq_eq hle, intervalIntegral.integral_of_le hle,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [ae_μEplus_iff.1 (MemLp.coeFn_toLp (hmem u))] with y hy; rw [hy]
      have hbound_sq : ‖(hmem u).toLp _‖ ^ 2 ≤ (Mφ * (1 + |sgn|) * ‖u‖) ^ 2 := by
        rw [hsq_lhs, mul_pow, hsq_u]
        have hint_lhs : IntegrableOn (fun y => ((1 / 2 : ℝ) * S.P.φ y * ((u : ℝ → ℝ) y + sgn * (u : ℝ → ℝ) (-y))) ^ 2)
            (Icc S.P.lo S.P.hi) volume := (memLp_μEplus_iff.1 (hmem u)).integrable_sq
        have hint_pos : IntegrableOn (fun y => (u : ℝ → ℝ) y ^ 2) (Icc S.P.lo S.P.hi) volume :=
          (l2E_pos_memLp hlo u).integrable_sq
        have hint_neg : IntegrableOn (fun y => (u : ℝ → ℝ) (-y) ^ 2) (Icc S.P.lo S.P.hi) volume :=
          (l2E_neg_memLp hlo u).integrable_sq
        have hint_sum : IntegrableOn (fun y => (u : ℝ → ℝ) y ^ 2 + (u : ℝ → ℝ) (-y) ^ 2) (Icc S.P.lo S.P.hi) volume :=
          hint_pos.add hint_neg
        have hpt : ∀ y ∈ Icc S.P.lo S.P.hi,
            2 * ((1 / 2 : ℝ) * S.P.φ y * ((u : ℝ → ℝ) y + sgn * (u : ℝ → ℝ) (-y))) ^ 2 ≤
              (Mφ * (1 + |sgn|)) ^ 2 * ((u : ℝ → ℝ) y ^ 2 + (u : ℝ → ℝ) (-y) ^ 2) := by
          intro y hy
          have hφ := hMφ y hy
          have hsqφ : S.P.φ y ^ 2 ≤ Mφ ^ 2 := by nlinarith [abs_le.1 hφ, hMφ_nn]
          have hcs : ((u : ℝ → ℝ) y + sgn * (u : ℝ → ℝ) (-y)) ^ 2 ≤
              2 * (1 + |sgn|) ^ 2 * ((u : ℝ → ℝ) y ^ 2 + (u : ℝ → ℝ) (-y) ^ 2) := by
            have h1 : ((u : ℝ → ℝ) y + sgn * (u : ℝ → ℝ) (-y)) ^ 2 ≤
                2 * (u : ℝ → ℝ) y ^ 2 + 2 * (sgn * (u : ℝ → ℝ) (-y)) ^ 2 := by
              nlinarith [sq_nonneg ((u : ℝ → ℝ) y - sgn * (u : ℝ → ℝ) (-y))]
            have h2 : sgn ^ 2 ≤ (1 + |sgn|) ^ 2 := by nlinarith [sq_abs sgn, abs_nonneg sgn]
            have h3 : 1 ≤ (1 + |sgn|) ^ 2 := by nlinarith [abs_nonneg sgn]
            nlinarith [sq_nonneg ((u : ℝ → ℝ) y), sq_nonneg ((u : ℝ → ℝ) (-y))]
          calc 2 * ((1 / 2 : ℝ) * S.P.φ y * ((u : ℝ → ℝ) y + sgn * (u : ℝ → ℝ) (-y))) ^ 2
              = (1 / 2 : ℝ) * S.P.φ y ^ 2 * ((u : ℝ → ℝ) y + sgn * (u : ℝ → ℝ) (-y)) ^ 2 := by ring
            _ ≤ (1 / 2 : ℝ) * Mφ ^ 2 * (2 * (1 + |sgn|) ^ 2 * ((u : ℝ → ℝ) y ^ 2 + (u : ℝ → ℝ) (-y) ^ 2)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hsqφ (by norm_num)) hcs (sq_nonneg _) (by positivity)
            _ = (Mφ * (1 + |sgn|)) ^ 2 * ((u : ℝ → ℝ) y ^ 2 + (u : ℝ → ℝ) (-y) ^ 2) := by ring
        calc 2 * ∫ y in Icc S.P.lo S.P.hi, ((1 / 2 : ℝ) * S.P.φ y * ((u : ℝ → ℝ) y + sgn * (u : ℝ → ℝ) (-y))) ^ 2
            = ∫ y in Icc S.P.lo S.P.hi, 2 * ((1 / 2 : ℝ) * S.P.φ y * ((u : ℝ → ℝ) y + sgn * (u : ℝ → ℝ) (-y))) ^ 2 :=
              (integral_const_mul _ _).symm
          _ ≤ ∫ y in Icc S.P.lo S.P.hi, (Mφ * (1 + |sgn|)) ^ 2 * ((u : ℝ → ℝ) y ^ 2 + (u : ℝ → ℝ) (-y) ^ 2) :=
              setIntegral_mono_on (hint_lhs.const_mul 2) (hint_sum.const_mul _) measurableSet_Icc hpt
          _ = (Mφ * (1 + |sgn|)) ^ 2 * ((∫ y in Icc S.P.lo S.P.hi, (u : ℝ → ℝ) y ^ 2) +
                ∫ y in Icc S.P.lo S.P.hi, (u : ℝ → ℝ) (-y) ^ 2) := by
              rw [integral_const_mul, integral_add hint_pos hint_neg]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hbound_sq)

lemma signProjL2CLM_coeFn {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (sgn : ℝ)
    (u : L2E S.P.lo S.P.hi) :
    ((signProjL2CLM hS sgn u : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict (Icc S.P.lo S.P.hi)]
      fun y => (1 / 2 : ℝ) * S.P.φ y * ((u : ℝ → ℝ) y + sgn * (u : ℝ → ℝ) (-y)) := by
  dsimp only [signProjL2CLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact ae_μEplus_iff.1 (MemLp.coeFn_toLp _)

/-- `evenSignL2CLM u (y) = (1/2) * φ(y) * (u(y) - u(-y))` (even part of `sg * φ * u` on `E₊`). -/
def evenSignL2CLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    L2E S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi :=
  signProjL2CLM hS (-1)

/-- `oddSignL2CLM u (y) = (1/2) * φ(y) * (u(y) + u(-y))` (odd part of `sg * φ * u` on `E₊`). -/
def oddSignL2CLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    L2E S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi :=
  signProjL2CLM hS 1

lemma evenSignL2CLM_coeFn {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (u : L2E S.P.lo S.P.hi) :
    ((evenSignL2CLM hS u : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict (Icc S.P.lo S.P.hi)]
      fun y => (1 / 2 : ℝ) * S.P.φ y * ((u : ℝ → ℝ) y - (u : ℝ → ℝ) (-y)) := by
  unfold evenSignL2CLM
  filter_upwards [signProjL2CLM_coeFn hS (-1) u] with y hy; rw [hy]; ring

lemma oddSignL2CLM_coeFn {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (u : L2E S.P.lo S.P.hi) :
    ((oddSignL2CLM hS u : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict (Icc S.P.lo S.P.hi)]
      fun y => (1 / 2 : ℝ) * S.P.φ y * ((u : ℝ → ℝ) y + (u : ℝ → ℝ) (-y)) := by
  unfold oddSignL2CLM
  filter_upwards [signProjL2CLM_coeFn hS 1 u] with y hy; rw [hy]; ring

/-- Exact Pythagorean identity: `‖evenSign u‖² + ‖oddSign u‖² = ∫_{symE} (φ y * u y)²`. -/
theorem evenSign_oddSign_norm_sq_add {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (u : L2E S.P.lo S.P.hi) :
    ‖evenSignL2CLM hS u‖ ^ 2 + ‖oddSignL2CLM hS u‖ ^ 2 =
      ∫ y in symE S.P.lo S.P.hi, (S.P.φ y * (u : ℝ → ℝ) y) ^ 2 := by
  have hlo := hS.strip.lo_pos
  have hle := hS.strip.lo_lt_hi.le
  rw [L2Eplus_norm_sq_eq hle, L2Eplus_norm_sq_eq hle, ← mul_add,
    intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
  have hint_e : IntegrableOn (fun y => ((evenSignL2CLM hS u : ℝ → ℝ) y) ^ 2) (Icc S.P.lo S.P.hi) volume :=
    (L2Eplus_is_L2 _).integrable_sq
  have hint_o : IntegrableOn (fun y => ((oddSignL2CLM hS u : ℝ → ℝ) y) ^ 2) (Icc S.P.lo S.P.hi) volume :=
    (L2Eplus_is_L2 _).integrable_sq
  rw [← integral_add hint_e hint_o, ← integral_const_mul]
  have hL : (∫ y in Icc S.P.lo S.P.hi,
        2 * (((evenSignL2CLM hS u : ℝ → ℝ) y) ^ 2 + ((oddSignL2CLM hS u : ℝ → ℝ) y) ^ 2)) =
      (∫ y in Icc S.P.lo S.P.hi, (S.P.φ y * (u : ℝ → ℝ) y) ^ 2) +
      (∫ y in Icc S.P.lo S.P.hi, (S.P.φ y * (u : ℝ → ℝ) (-y)) ^ 2) := by
    have hφu_pos : IntegrableOn (fun y => (S.P.φ y * (u : ℝ → ℝ) y) ^ 2) (Icc S.P.lo S.P.hi) volume := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hS.strip.φ_smooth.continuous.continuousOn
      refine ((l2E_pos_memLp hlo u).integrable_sq.const_mul (max M 0 ^ 2)).mono'
        ((hS.strip.φ_smooth.continuous.aestronglyMeasurable.mul (l2E_pos_memLp hlo u).aestronglyMeasurable).pow 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
      have h1 : |S.P.φ y| ≤ max M 0 :=
        (show |S.P.φ y| ≤ M by simpa [Real.norm_eq_abs] using hM y hy).trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right (by nlinarith [abs_le.1 h1, le_max_right M 0]) (sq_nonneg _)
    have hφu_neg : IntegrableOn (fun y => (S.P.φ y * (u : ℝ → ℝ) (-y)) ^ 2) (Icc S.P.lo S.P.hi) volume := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hS.strip.φ_smooth.continuous.continuousOn
      refine ((l2E_neg_memLp hlo u).integrable_sq.const_mul (max M 0 ^ 2)).mono'
        ((hS.strip.φ_smooth.continuous.aestronglyMeasurable.mul (l2E_neg_memLp hlo u).aestronglyMeasurable).pow 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
      have h1 : |S.P.φ y| ≤ max M 0 :=
        (show |S.P.φ y| ≤ M by simpa [Real.norm_eq_abs] using hM y hy).trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right (by nlinarith [abs_le.1 h1, le_max_right M 0]) (sq_nonneg _)
    rw [← integral_add hφu_pos hφu_neg]
    refine integral_congr_ae ?_
    filter_upwards [evenSignL2CLM_coeFn hS u, oddSignL2CLM_coeFn hS u] with y he ho
    rw [he, ho]; ring
  rw [hL]
  have hφu_E : IntegrableOn (fun y => (S.P.φ y * (u : ℝ → ℝ) y) ^ 2) (symE S.P.lo S.P.hi) volume := by
    obtain ⟨M, hM⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn hS.strip.φ_smooth.continuous.continuousOn
    refine ((Lp.memLp u).integrable_sq.const_mul (max M 0 ^ 2)).mono'
      ((hS.strip.φ_smooth.continuous.aestronglyMeasurable.mul (Lp.memLp u).aestronglyMeasurable).pow 2) ?_
    filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
    have h1 : |S.P.φ y| ≤ max M 0 :=
      (show |S.P.φ y| ≤ M by simpa [Real.norm_eq_abs] using hM y hy).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right (by nlinarith [abs_le.1 h1, le_max_right M 0]) (sq_nonneg _)
  rw [setIntegral_symE_eq_add hlo hle hφu_E]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun y _ => by rw [hS.strip.φ_even]

/-- Helper splitting `∫_{symE} K (y - t) * (p t * f t) dt` into `Icc lo hi` integrals for an even kernel `K`. -/
private lemma even_conv_symE_split {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {K : ℝ → ℝ} (hK_even : ∀ v, K (-v) = K v) {f : ℝ → ℝ} (y : ℝ)
    (hp : IntegrableOn (fun t => K (y - t) * (S.P.p t * f t)) (symE S.P.lo S.P.hi) volume)
    (hn : IntegrableOn (fun t => K (-y - t) * (S.P.p t * f t)) (symE S.P.lo S.P.hi) volume) :
    (∫ t in symE S.P.lo S.P.hi, K (y - t) * (S.P.p t * f t)) =
      (∫ t in S.P.lo..S.P.hi, K (y - t) * (S.P.φ t ^ 2 * f t)) -
      (∫ t in S.P.lo..S.P.hi, K (y + t) * (S.P.φ t ^ 2 * f (-t))) ∧
    (∫ t in symE S.P.lo S.P.hi, K (-y - t) * (S.P.p t * f t)) =
      (∫ t in S.P.lo..S.P.hi, K (y + t) * (S.P.φ t ^ 2 * f t)) -
      (∫ t in S.P.lo..S.P.hi, K (y - t) * (S.P.φ t ^ 2 * f (-t))) := by
  have hlo := hS.strip.lo_pos
  have hle := hS.strip.lo_lt_hi.le
  have hsplit_one : ∀ (z : ℝ),
      IntegrableOn (fun t => K (z - t) * (S.P.p t * f t)) (symE S.P.lo S.P.hi) volume →
      (∫ t in symE S.P.lo S.P.hi, K (z - t) * (S.P.p t * f t)) =
        (∫ t in S.P.lo..S.P.hi, K (z - t) * (S.P.φ t ^ 2 * f t)) -
        (∫ t in S.P.lo..S.P.hi, K (z + t) * (S.P.φ t ^ 2 * f (-t))) := by
    intro z hz_int
    rw [setIntegral_symE_eq_add hlo hle hz_int,
      ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_of_le hle]
    have hp_pos : (∫ t in S.P.lo..S.P.hi, K (z - t) * (S.P.p t * f t)) =
        ∫ t in S.P.lo..S.P.hi, K (z - t) * (S.P.φ t ^ 2 * f t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hle] at ht
      unfold Profile.p; rw [Real.sign_of_pos (lt_of_lt_of_le hlo ht.1), one_mul]
    have hp_neg : (∫ t in S.P.lo..S.P.hi, K (z - -t) * (S.P.p (-t) * f (-t))) =
        -(∫ t in S.P.lo..S.P.hi, K (z + t) * (S.P.φ t ^ 2 * f (-t))) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hle] at ht
      rw [sub_neg_eq_add, profileP_odd hS.strip t]
      unfold Profile.p; rw [Real.sign_of_pos (lt_of_lt_of_le hlo ht.1)]; ring
    rw [hp_pos, hp_neg, sub_eq_add_neg]
  refine ⟨hsplit_one y hp, ?_⟩
  rw [hsplit_one (-y) hn]
  have h1 : (∫ t in S.P.lo..S.P.hi, K (-y - t) * (S.P.φ t ^ 2 * f t)) =
      ∫ t in S.P.lo..S.P.hi, K (y + t) * (S.P.φ t ^ 2 * f t) :=
    intervalIntegral.integral_congr fun t _ => by rw [show -y - t = -(y + t) by ring, hK_even]
  have h2 : (∫ t in S.P.lo..S.P.hi, K (-y + t) * (S.P.φ t ^ 2 * f (-t))) =
      ∫ t in S.P.lo..S.P.hi, K (y - t) * (S.P.φ t ^ 2 * f (-t)) :=
    intervalIntegral.integral_congr fun t _ => by rw [show -y + t = -(y - t) by ring, hK_even]
  rw [h1, h2]

private lemma gker_conv_symE_split {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {κ : ℝ} (hκ : 0 < κ) {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (symE S.P.lo S.P.hi))) :
    ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
      (∫ t in symE S.P.lo S.P.hi, gkerRaw κ (y - t) * (S.P.p t * f t)) =
        (∫ t in S.P.lo..S.P.hi, gkerRaw κ (y - t) * (S.P.φ t ^ 2 * f t)) -
        (∫ t in S.P.lo..S.P.hi, gkerRaw κ (y + t) * (S.P.φ t ^ 2 * f (-t))) ∧
      (∫ t in symE S.P.lo S.P.hi, gkerRaw κ (-y - t) * (S.P.p t * f t)) =
        (∫ t in S.P.lo..S.P.hi, gkerRaw κ (y + t) * (S.P.φ t ^ 2 * f t)) -
        (∫ t in S.P.lo..S.P.hi, gkerRaw κ (y - t) * (S.P.φ t ^ 2 * f (-t))) := by
  have hlo := hS.strip.lo_pos
  have hpf_L2 : MemLp (fun t => S.P.p t * f t) 2 (volume.restrict (symE S.P.lo S.P.hi)) := by
    obtain ⟨M, hM⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn
      (profileP_contDiff hS.strip).continuous.continuousOn
    refine (hf.norm.const_mul (max M 0)).mono'
      ((profileP_contDiff hS.strip).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((show |S.P.p t| ≤ M by simpa [Real.norm_eq_abs] using hM t ht).trans (le_max_left _ _)) (abs_nonneg _)
  have hconv_ae := (l2_conv_bound (measurableSet_symE hlo) (gkerRaw_L1_integral hκ).1 hpf_L2).1
  have hconv_pos : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
      IntegrableOn (fun t => gkerRaw κ (y - t) * (S.P.p t * f t)) (symE S.P.lo S.P.hi) volume :=
    ae_restrict_of_ae hconv_ae
  have hconv_neg : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
      IntegrableOn (fun t => gkerRaw κ (-y - t) * (S.P.p t * f t)) (symE S.P.lo S.P.hi) volume :=
    ae_restrict_of_ae ((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hconv_ae)
  filter_upwards [hconv_pos, hconv_neg] with y hp hn
  exact even_conv_symE_split hS (gkerRaw_neg κ) y hp hn

/-- Exact intertwining: `evenSign (M u) = opKCLM (oddSign u)` and `oddSign (M u) = opDCLM (evenSign u)`! -/
theorem signProj_graphOpSingle {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (j : ℕ)
    {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) (u : H1D S.P.lo S.P.hi j) :
    evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 (graphOpSingle hS j hκ B u)) =
      opKCLM hS hκ hB (oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 u)) ∧
    oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 (graphOpSingle hS j hκ B u)) =
      opDCLM hS hκ hB (evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 u)) := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  have hle := hlt.le
  set u0 : L2E S.P.lo S.P.hi := H1D.derivL2CLM hlo hlt j 0 u
  set Mu0 : L2E S.P.lo S.P.hi := H1D.derivL2CLM hlo hlt j 0 (graphOpSingle hS j hκ B u)
  have hsub : Icc S.P.lo S.P.hi ⊆ symE S.P.lo S.P.hi := by rw [symE_eq_union hlo]; exact subset_union_right
  have hMu_eq := graphOpSingle_derivRep_zero hS j hκ B u
  have hu0_eq := H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) u
  have hMu_pos := ae_mono (Measure.restrict_mono hsub le_rfl) hMu_eq
  have hMu_neg := ae_mono (Measure.restrict_mono hsub le_rfl)
    (measurePreserving_neg_symE.quasiMeasurePreserving.ae hMu_eq)
  have hsplit := gker_conv_symE_split hS hκ (H1D.derivRep_memLp hlo hlt j u 0 (Nat.zero_le j))
  have hrep_pos : ∀ᵐ t ∂(volume.restrict (Icc S.P.lo S.P.hi)),
      H1D.derivRep S.P.lo S.P.hi j u 0 t = (u0 : ℝ → ℝ) t :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hu0_eq.symm
  have hrep_neg : ∀ᵐ t ∂(volume.restrict (Icc S.P.lo S.P.hi)),
      H1D.derivRep S.P.lo S.P.hi j u 0 (-t) = (u0 : ℝ → ℝ) (-t) :=
    ae_mono (Measure.restrict_mono hsub le_rfl) (measurePreserving_neg_symE.quasiMeasurePreserving.ae hu0_eq.symm)
  have hUB_pos : ∀ y ∈ Icc S.P.lo S.P.hi, |S.UB B y| = S.UB B y := fun y hy =>
    abs_of_pos (lt_of_lt_of_le hS.c_pos (by
      unfold Shear.UB; linarith [hS.U_lower y hy, mul_nonneg hB (hlo.le.trans hy.1)]))
  have hgker_eq : ∀ v, gker κ v = gkerRaw κ v := fun _ => rfl
  -- Integrability of `gkerRaw κ (y ± t) * (φ t ^ 2 * u0 (±t))` on `Icc lo hi` for a.e. `y`
  have hL2_φ2_pos : MemLp (fun t => S.P.φ t ^ 2 * H1D.derivRep S.P.lo S.P.hi j u 0 t) 2
      (volume.restrict (Icc S.P.lo S.P.hi)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hS.strip.φ_smooth.continuous.continuousOn
    have hu_L2 : MemLp (H1D.derivRep S.P.lo S.P.hi j u 0) 2 (volume.restrict (Icc S.P.lo S.P.hi)) :=
      (H1D.derivRep_memLp hlo hlt j u 0 (Nat.zero_le j)).mono_measure (Measure.restrict_mono hsub le_rfl)
    refine (hu_L2.norm.const_mul (max M 0 ^ 2)).mono'
      ((hS.strip.φ_smooth.continuous.pow 2).aestronglyMeasurable.mul hu_L2.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h1 : |S.P.φ t| ≤ max M 0 := (show |S.P.φ t| ≤ M by simpa [Real.norm_eq_abs] using hM t ht).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right (by nlinarith [abs_le.1 h1, le_max_right M 0]) (abs_nonneg _)
  have hL2_φ2_neg : MemLp (fun t => S.P.φ t ^ 2 * H1D.derivRep S.P.lo S.P.hi j u 0 (-t)) 2
      (volume.restrict (Icc S.P.lo S.P.hi)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hS.strip.φ_smooth.continuous.continuousOn
    have hu_L2 : MemLp (fun t => H1D.derivRep S.P.lo S.P.hi j u 0 (-t)) 2 (volume.restrict (Icc S.P.lo S.P.hi)) :=
      ((H1D.derivRep_memLp hlo hlt j u 0 (Nat.zero_le j)).comp_measurePreserving measurePreserving_neg_symE).mono_measure
        (Measure.restrict_mono hsub le_rfl)
    refine (hu_L2.norm.const_mul (max M 0 ^ 2)).mono'
      ((hS.strip.φ_smooth.continuous.pow 2).aestronglyMeasurable.mul hu_L2.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h1 : |S.P.φ t| ≤ max M 0 := (show |S.P.φ t| ≤ M by simpa [Real.norm_eq_abs] using hM t ht).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right (by nlinarith [abs_le.1 h1, le_max_right M 0]) (abs_nonneg _)
  have hint_conv : ∀ {F : ℝ → ℝ}, MemLp F 2 (volume.restrict (Icc S.P.lo S.P.hi)) →
      ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
        IntervalIntegrable (fun t => gkerRaw κ (y - t) * F t) volume S.P.lo S.P.hi ∧
        IntervalIntegrable (fun t => gkerRaw κ (y + t) * F t) volume S.P.lo S.P.hi := fun {F} hF => by
    have h1 := ae_restrict_of_ae (s := Icc S.P.lo S.P.hi)
      (l2_conv_bound measurableSet_Icc (gkerRaw_L1_integral hκ).1 hF).1
    have h2 : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
        IntegrableOn (fun t => gkerRaw κ (y + t) * F t) (Icc S.P.lo S.P.hi) volume := by
      filter_upwards [ae_restrict_of_ae (s := Icc S.P.lo S.P.hi)
        ((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
          (l2_conv_bound measurableSet_Icc (gkerRaw_L1_integral hκ).1 hF).1)] with y hy
      exact hy.congr_fun (fun t _ => by dsimp only; rw [show -y - t = -(y + t) by ring, gkerRaw_neg]) measurableSet_Icc
    filter_upwards [h1, h2] with y ha hb
    exact ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hle).2 ha,
      (intervalIntegrable_iff_integrableOn_Icc_of_le hle).2 hb⟩
  have hI_p := hint_conv hL2_φ2_pos
  have hI_n := hint_conv hL2_φ2_neg
  constructor
  · -- `evenSign (M u) = opKCLM (oddSign u)`
    refine L2Eplus.ext ?_
    filter_upwards [evenSignL2CLM_coeFn hS Mu0, opKCLM_coeFn hS hκ hB (oddSignL2CLM hS u0),
      hMu_pos, hMu_neg, hsplit, hrep_pos, hrep_neg, oddSignL2CLM_coeFn hS u0, hI_p, hI_n,
      ae_restrict_mem measurableSet_Icc] with y hev hop hmp hmn hsp hrp hrn hodd_y hIp hIn hy
    rw [hev, hop, hmp, hmn, hsp.1, hsp.2, stripUB_odd hS B y]
    unfold Shear.opK Shear.God
    rw [hUB_pos y hy, hS.hg]; dsimp only
    have hG_eq : (∫ t in S.P.lo..S.P.hi,
          (gker κ (y - t) - gker κ (y + t)) * (S.P.φ t * ((oddSignL2CLM hS u0 : ℝ → ℝ) t))) =
        (1 / 2 : ℝ) * (((∫ t in S.P.lo..S.P.hi, gkerRaw κ (y - t) * (S.P.φ t ^ 2 * H1D.derivRep S.P.lo S.P.hi j u 0 t)) -
          (∫ t in S.P.lo..S.P.hi, gkerRaw κ (y + t) * (S.P.φ t ^ 2 * H1D.derivRep S.P.lo S.P.hi j u 0 (-t)))) -
          ((∫ t in S.P.lo..S.P.hi, gkerRaw κ (y + t) * (S.P.φ t ^ 2 * H1D.derivRep S.P.lo S.P.hi j u 0 t)) -
          (∫ t in S.P.lo..S.P.hi, gkerRaw κ (y - t) * (S.P.φ t ^ 2 * H1D.derivRep S.P.lo S.P.hi j u 0 (-t))))) := by
      rw [← intervalIntegral.integral_sub hIp.1 hIn.2, ← intervalIntegral.integral_sub hIp.2 hIn.1,
        ← intervalIntegral.integral_sub (hIp.1.sub hIn.2) (hIp.2.sub hIn.1),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      have hae_odd : ∀ᵐ t ∂volume, t ∈ uIoc S.P.lo S.P.hi →
          (oddSignL2CLM hS u0 : ℝ → ℝ) t =
            (1 / 2 : ℝ) * S.P.φ t * (H1D.derivRep S.P.lo S.P.hi j u 0 t + H1D.derivRep S.P.lo S.P.hi j u 0 (-t)) := by
        rw [uIoc_of_le hle, ← MeasureTheory.ae_restrict_iff' measurableSet_Ioc, Measure.restrict_congr_set Ioc_ae_eq_Icc]
        filter_upwards [oddSignL2CLM_coeFn hS u0, hrep_pos, hrep_neg] with t h1 h2 h3
        rw [h1, h2, h3]
      filter_upwards [hae_odd] with t ht hmem
      rw [ht hmem, hgker_eq, hgker_eq]; ring
    rw [hG_eq, hodd_y, ← hrp, ← hrn]; ring
  · -- `oddSign (M u) = opDCLM (evenSign u)`
    refine L2Eplus.ext ?_
    filter_upwards [oddSignL2CLM_coeFn hS Mu0, opDCLM_coeFn hS hκ hB (evenSignL2CLM hS u0),
      hMu_pos, hMu_neg, hsplit, hrep_pos, hrep_neg, evenSignL2CLM_coeFn hS u0, hI_p, hI_n,
      ae_restrict_mem measurableSet_Icc] with y hod hop hmp hmn hsp hrp hrn hev_y hIp hIn hy
    rw [hod, hop, hmp, hmn, hsp.1, hsp.2, stripUB_odd hS B y]
    unfold Shear.opD Shear.Gev
    rw [hUB_pos y hy, hS.hg]; dsimp only
    have hG_eq : (∫ t in S.P.lo..S.P.hi,
          (gker κ (y - t) + gker κ (y + t)) * (S.P.φ t * ((evenSignL2CLM hS u0 : ℝ → ℝ) t))) =
        (1 / 2 : ℝ) * (((∫ t in S.P.lo..S.P.hi, gkerRaw κ (y - t) * (S.P.φ t ^ 2 * H1D.derivRep S.P.lo S.P.hi j u 0 t)) -
          (∫ t in S.P.lo..S.P.hi, gkerRaw κ (y + t) * (S.P.φ t ^ 2 * H1D.derivRep S.P.lo S.P.hi j u 0 (-t)))) +
          ((∫ t in S.P.lo..S.P.hi, gkerRaw κ (y + t) * (S.P.φ t ^ 2 * H1D.derivRep S.P.lo S.P.hi j u 0 t)) -
          (∫ t in S.P.lo..S.P.hi, gkerRaw κ (y - t) * (S.P.φ t ^ 2 * H1D.derivRep S.P.lo S.P.hi j u 0 (-t))))) := by
      rw [← intervalIntegral.integral_sub hIp.1 hIn.2, ← intervalIntegral.integral_sub hIp.2 hIn.1,
        ← intervalIntegral.integral_add (hIp.1.sub hIn.2) (hIp.2.sub hIn.1),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      have hae_ev : ∀ᵐ t ∂volume, t ∈ uIoc S.P.lo S.P.hi →
          (evenSignL2CLM hS u0 : ℝ → ℝ) t =
            (1 / 2 : ℝ) * S.P.φ t * (H1D.derivRep S.P.lo S.P.hi j u 0 t - H1D.derivRep S.P.lo S.P.hi j u 0 (-t)) := by
        rw [uIoc_of_le hle, ← MeasureTheory.ae_restrict_iff' measurableSet_Ioc, Measure.restrict_congr_set Ioc_ae_eq_Icc]
        filter_upwards [evenSignL2CLM_coeFn hS u0, hrep_pos, hrep_neg] with t h1 h2 h3
        rw [h1, h2, h3]
      filter_upwards [hae_ev] with t ht hmem
      rw [ht hmem, hgker_eq, hgker_eq]; ring
    rw [hG_eq, hev_y, ← hrp, ← hrn]; ring

/-- First weighted pair projection `toPair1CLM (a, b) = (evenSign b, oddSign a)`
(whose growing mode coordinate is `-growIm`). -/
def toPair1CLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (j : ℕ) :
    (H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) →L[ℝ]
      (L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) :=
  (((evenSignL2CLM hS).comp (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0)).comp
      (ContinuousLinearMap.snd ℝ _ _)).prod
    (((oddSignL2CLM hS).comp (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0)).comp
      (ContinuousLinearMap.fst ℝ _ _))

/-- Second weighted pair projection `toPair2CLM (a, b) = (evenSign a, -(oddSign b))`
(whose growing mode coordinate is `+growRe`). -/
def toPair2CLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (j : ℕ) :
    (H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) →L[ℝ]
      (L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi) :=
  (((evenSignL2CLM hS).comp (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0)).comp
      (ContinuousLinearMap.fst ℝ _ _)).prod
    ((-((oddSignL2CLM hS).comp (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0))).comp
      (ContinuousLinearMap.snd ℝ _ _))

@[simp]
lemma toPair1CLM_apply {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (j : ℕ)
    (ab : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) :
    toPair1CLM hS j ab =
      (evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 ab.2),
       oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 ab.1)) := rfl

@[simp]
lemma toPair2CLM_apply {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (j : ℕ)
    (ab : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) :
    toPair2CLM hS j ab =
      (evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 ab.1),
       -(oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 ab.2))) := rfl

/-- Exact intertwining for Pair 1: `toPair1CLM (graphOpPair (a, b)) = pairOp κ opDCLM opKCLM (toPair1CLM (a, b))`. -/
theorem toPair1CLM_graphOpPair {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (j : ℕ)
    {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) (ab : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) :
    toPair1CLM hS j (graphOpPair hS j hκ B ab) =
      pairOp κ (opDCLM hS hκ hB) (opKCLM hS hκ hB) (toPair1CLM hS j ab) := by
  have h1 := (signProj_graphOpSingle hS j hκ hB ab.1).1
  have h2 := (signProj_graphOpSingle hS j hκ hB ab.2).2
  apply Prod.ext
  · simp only [toPair1CLM_apply, graphOpPair_apply, pairOp_apply, map_smul, h1]
  · simp only [toPair1CLM_apply, graphOpPair_apply, pairOp_apply, map_neg, map_smul, h2, neg_smul]

/-- Exact intertwining for Pair 2: `toPair2CLM (graphOpPair (a, b)) = pairOp κ opDCLM opKCLM (toPair2CLM (a, b))`. -/
theorem toPair2CLM_graphOpPair {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (j : ℕ)
    {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) (ab : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) :
    toPair2CLM hS j (graphOpPair hS j hκ B ab) =
      pairOp κ (opDCLM hS hκ hB) (opKCLM hS hκ hB) (toPair2CLM hS j ab) := by
  have h1 := (signProj_graphOpSingle hS j hκ hB ab.2).1
  have h2 := (signProj_graphOpSingle hS j hκ hB ab.1).2
  apply Prod.ext
  · simp only [toPair2CLM_apply, graphOpPair_apply, pairOp_apply, map_neg, map_smul, h1, smul_neg]
  · simp only [toPair2CLM_apply, graphOpPair_apply, pairOp_apply, map_smul, h2, neg_smul]

/-- Exact norm recovery of `‖φ a‖² + ‖φ b‖²` from `toPair1CLM` and `toPair2CLM`. -/
theorem toPair_norm_sq_sum {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (j : ℕ)
    (ab : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) :
    ‖(toPair1CLM hS j ab).1‖ ^ 2 + ‖(toPair1CLM hS j ab).2‖ ^ 2 +
      ‖(toPair2CLM hS j ab).1‖ ^ 2 + ‖(toPair2CLM hS j ab).2‖ ^ 2 =
      (∫ y in symE S.P.lo S.P.hi,
        (S.P.φ y * ((H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 ab.1 : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2) +
      (∫ y in symE S.P.lo S.P.hi,
        (S.P.φ y * ((H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 ab.2 : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2) := by
  have h1 := evenSign_oddSign_norm_sq_add hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 ab.1)
  have h2 := evenSign_oddSign_norm_sq_add hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 ab.2)
  simp only [toPair1CLM_apply, toPair2CLM_apply, norm_neg]
  linarith

/-- Exact projection pairing identities matching `Shear.pairP` and `Shear.pairQ` to `L2Eplus` inner products. -/
theorem pairP_pairQ_eq_inner {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (v : L2Eplus S.P.lo S.P.hi) (u : L2E S.P.lo S.P.hi) :
    (∫ y in S.P.E, (v : ℝ → ℝ) |y| * Real.sign y * S.P.φ y * (u : ℝ → ℝ) y) = ⟪v, evenSignL2CLM hS u⟫ ∧
    (∫ y in S.P.E, (v : ℝ → ℝ) |y| * S.P.φ y * (u : ℝ → ℝ) y) = ⟪v, oddSignL2CLM hS u⟫ := by
  have hlo := hS.strip.lo_pos
  have hle := hS.strip.lo_lt_hi.le
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hS.strip.φ_smooth.continuous.continuousOn
  have hv_L2 : MemLp (v : ℝ → ℝ) 2 (volume.restrict (Icc S.P.lo S.P.hi)) := L2Eplus_is_L2 v
  have hφu_p : MemLp (fun y => S.P.φ y * (u : ℝ → ℝ) y) 2 (volume.restrict (Icc S.P.lo S.P.hi)) := by
    refine ((l2E_pos_memLp hlo u).norm.const_mul (max Mφ 0)).mono'
      (hS.strip.φ_smooth.continuous.aestronglyMeasurable.mul (l2E_pos_memLp hlo u).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((show |S.P.φ y| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ y hy).trans (le_max_left _ _)) (abs_nonneg _)
  have hφu_n : MemLp (fun y => S.P.φ y * (u : ℝ → ℝ) (-y)) 2 (volume.restrict (Icc S.P.lo S.P.hi)) := by
    refine ((l2E_neg_memLp hlo u).norm.const_mul (max Mφ 0)).mono'
      (hS.strip.φ_smooth.continuous.aestronglyMeasurable.mul (l2E_neg_memLp hlo u).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((show |S.P.φ y| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ y hy).trans (le_max_left _ _)) (abs_nonneg _)
  have hint_pos : IntegrableOn (fun y => (v : ℝ → ℝ) y * (S.P.φ y * (u : ℝ → ℝ) y)) (Icc S.P.lo S.P.hi) volume :=
    hv_L2.integrable_mul hφu_p
  have hint_neg : IntegrableOn (fun y => (v : ℝ → ℝ) y * (S.P.φ y * (u : ℝ → ℝ) (-y))) (Icc S.P.lo S.P.hi) volume :=
    hv_L2.integrable_mul hφu_n
  have hsplit_E : ∀ (g : ℝ → ℝ),
      IntegrableOn g (Icc S.P.lo S.P.hi) volume →
      IntegrableOn (fun y => g (-y)) (Icc S.P.lo S.P.hi) volume →
      (∫ y in S.P.E, g y) = (∫ y in Icc S.P.lo S.P.hi, g y) + (∫ y in Icc S.P.lo S.P.hi, g (-y)) := by
    intro g hg_p hg_n
    have hg_nIcc : IntegrableOn g (Icc (-S.P.hi) (-S.P.lo)) volume := by
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Icc (-S.P.hi) (-S.P.lo) = Icc S.P.lo S.P.hi := by
        ext y; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
      have hmp := (Measure.measurePreserving_neg volume).restrict_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding (Icc (-S.P.hi) (-S.P.lo))
      rw [hpre] at hmp
      exact (hmp.integrable_comp_emb (Homeomorph.neg ℝ).measurableEmbedding).1 hg_n
    have hg_E : IntegrableOn g (symE S.P.lo S.P.hi) volume := by
      rw [symE_eq_union hlo]; exact hg_nIcc.union hg_p
    exact setIntegral_symE_eq_add hlo hle hg_E
  constructor
  · rw [L2Eplus_inner_eq hle, intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_Icc_eq_integral_Ioo]
    have hP_pos : IntegrableOn (fun y => (v : ℝ → ℝ) |y| * Real.sign y * S.P.φ y * (u : ℝ → ℝ) y)
        (Icc S.P.lo S.P.hi) volume :=
      hint_pos.congr_fun (fun y hy => by
        rw [abs_of_pos (lt_of_lt_of_le hlo hy.1), Real.sign_of_pos (lt_of_lt_of_le hlo hy.1)]; ring) measurableSet_Icc
    have hP_neg : IntegrableOn (fun y => (v : ℝ → ℝ) |-y| * Real.sign (-y) * S.P.φ (-y) * (u : ℝ → ℝ) (-y))
        (Icc S.P.lo S.P.hi) volume :=
      hint_neg.neg.congr_fun (fun y hy => by
        rw [abs_neg, abs_of_pos (lt_of_lt_of_le hlo hy.1), Real.sign_neg,
          Real.sign_of_pos (lt_of_lt_of_le hlo hy.1), hS.strip.φ_even]; simp only [Pi.neg_apply]; ring) measurableSet_Icc
    rw [hsplit_E _ hP_pos hP_neg, ← integral_add hP_pos hP_neg, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, evenSignL2CLM_coeFn hS u] with y hy hev
    rw [hev, abs_neg, abs_of_pos (lt_of_lt_of_le hlo hy.1), Real.sign_neg,
      Real.sign_of_pos (lt_of_lt_of_le hlo hy.1), hS.strip.φ_even]
    ring
  · rw [L2Eplus_inner_eq hle, intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_Icc_eq_integral_Ioo]
    have hQ_pos : IntegrableOn (fun y => (v : ℝ → ℝ) |y| * S.P.φ y * (u : ℝ → ℝ) y)
        (Icc S.P.lo S.P.hi) volume :=
      hint_pos.congr_fun (fun y hy => by rw [abs_of_pos (lt_of_lt_of_le hlo hy.1)]; ring) measurableSet_Icc
    have hQ_neg : IntegrableOn (fun y => (v : ℝ → ℝ) |-y| * S.P.φ (-y) * (u : ℝ → ℝ) (-y))
        (Icc S.P.lo S.P.hi) volume :=
      hint_neg.congr_fun (fun y hy => by
        rw [abs_neg, abs_of_pos (lt_of_lt_of_le hlo hy.1), hS.strip.φ_even]; ring) measurableSet_Icc
    rw [hsplit_E _ hQ_pos hQ_neg, ← integral_add hQ_pos hQ_neg, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, oddSignL2CLM_coeFn hS u] with y hy hod
    rw [hod, abs_neg, abs_of_pos (lt_of_lt_of_le hlo hy.1), hS.strip.φ_even]
    ring

/-! ### Part 3: Vertical `H^j(E)` recovery (`(e:triangular)`, `sqg.tex` §9.5) -/

private lemma mulL2CLM_isSymmetric {lo hi : ℝ} (hlo : 0 < lo) (a : ℝ → ℝ)
    (ha : ContinuousOn a (symE lo hi)) (x y : L2E lo hi) :
    ⟪mulL2CLM hlo a ha x, y⟫ = ⟪x, mulL2CLM hlo a ha y⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulL2CLM_coeFn hlo a ha x, mulL2CLM_coeFn hlo a ha y] with t hx hy
  rw [hx, hy]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma derivL2_mulSmooth_split {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j : ℕ)
    (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (r : ℕ) (hr : r ≤ j) (u : H1D lo hi j) :
    H1D.derivL2CLM hlo hlt j r (H1D.mulSmoothCLM hlo hlt j a ha u) =
      mulL2CLM hlo a ha.continuous.continuousOn (H1D.derivL2CLM hlo hlt j r u) +
      ∑ k ∈ Finset.range r, (r.choose k : ℝ) •
        mulL2CLM hlo (iteratedDeriv (r - k) a) (contDiff_infty_iteratedDeriv_1d ha _).continuous.continuousOn
          (H1D.derivL2CLM hlo hlt j k u) := by
  have hsum_ae : ∀ (s : Finset ℕ) (f : ℕ → L2E lo hi),
      ((∑ k ∈ s, f k : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
        fun y => ∑ k ∈ s, (f k : ℝ → ℝ) y := by
    intro s f
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (symE lo hi))] with y hy; simpa using hy
    | insert k s hk ih =>
      rw [Finset.sum_insert hk]
      filter_upwards [Lp.coeFn_add (f k) (∑ i ∈ s, f i), ih] with y h1 h2
      rw [h1, Pi.add_apply, h2, Finset.sum_insert hk]
  refine Lp.ext ?_
  have hall : ∀ᵐ y ∂(volume.restrict (symE lo hi)), ∀ k ∈ (Finset.range r : Set ℕ),
      (((r.choose k : ℝ) • mulL2CLM hlo (iteratedDeriv (r - k) a)
          (contDiff_infty_iteratedDeriv_1d ha _).continuous.continuousOn
          (H1D.derivL2CLM hlo hlt j k u) : L2E lo hi) : ℝ → ℝ) y =
      (r.choose k : ℝ) * iteratedDeriv (r - k) a y * H1D.derivRep lo hi j u k y := by
    rw [ae_ball_iff (Finset.countable_toSet _)]
    intro k hk
    have hk_le : k ≤ j := by have := Finset.mem_range.1 hk; omega
    filter_upwards [Lp.coeFn_smul (r.choose k : ℝ)
        (mulL2CLM hlo (iteratedDeriv (r - k) a)
          (contDiff_infty_iteratedDeriv_1d ha _).continuous.continuousOn
          (H1D.derivL2CLM hlo hlt j k u)),
      mulL2CLM_coeFn hlo _ _ _,
      H1D.derivL2CLM_coeFn hlo hlt j k hk_le u] with y h1 h2 h3
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]; ring
  filter_upwards [H1D.derivL2CLM_coeFn hlo hlt j r hr _,
    (H1D.mulSmoothCLM_derivRep hlo hlt j a ha u r hr).1,
    Lp.coeFn_add (mulL2CLM hlo a ha.continuous.continuousOn (H1D.derivL2CLM hlo hlt j r u)) _,
    mulL2CLM_coeFn hlo a ha.continuous.continuousOn (H1D.derivL2CLM hlo hlt j r u),
    H1D.derivL2CLM_coeFn hlo hlt j r hr u,
    hsum_ae (Finset.range r) _, hall] with y h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, h3, Pi.add_apply, h4, h5, h6, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one,
    Nat.sub_self, iteratedDeriv_zero, one_mul, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun k hk => (h7 k hk).symm

/-- Continuity of `t ↦ graphOpPair hS j (κ t) (B t)` on `Icc s_a s_b` for continuous `κ > 0, B`. -/
lemma continuousOn_graphOpPair {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (j : ℕ)
    {s_a s_b : ℝ} {κ B : ℝ → ℝ}
    (hκ_cont : ContinuousOn κ (Icc s_a s_b)) (hB_cont : ContinuousOn B (Icc s_a s_b))
    (hκ_pos : ∀ t ∈ Icc s_a s_b, 0 < κ t) :
    ContinuousOn
      (fun t => if h : 0 < κ t then graphOpPair hS j h (B t) else 0) (Icc s_a s_b) := by
  obtain ⟨C_lip, hClip_nn, hClip⟩ := graphOpPair_sub_opNorm_le hS j
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  have hκ0 : 0 < κ t₀ := hκ_pos t₀ ht₀
  -- Choose `δ` so `|κ t - κ t₀| < κ t₀ / 2` and the Lipschitz RHS `< ε`
  set M_κ : ℝ := 2 * κ t₀ + 1
  set M_B : ℝ := |B t₀| + 1
  set K_sc : ℝ := (C_lip + 1) * (M_B + 2 / κ t₀ + 1 + 2 * M_κ / κ t₀)
  have hKsc_pos : 0 < K_sc := by dsimp [K_sc, M_κ, M_B]; positivity
  have hκ_c := Metric.continuousOn_iff.1 hκ_cont t₀ ht₀ (min (κ t₀ / 2) (ε / (2 * K_sc))) (by positivity)
  have hB_c := Metric.continuousOn_iff.1 hB_cont t₀ ht₀ (min 1 (ε / (2 * (C_lip + 1) * (κ t₀ + 1)))) (by positivity)
  obtain ⟨δ₁, hδ₁, h1⟩ := hκ_c
  obtain ⟨δ₂, hδ₂, h2⟩ := hB_c
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hd => ?_⟩
  have hκt : 0 < κ t := hκ_pos t ht
  rw [dist_eq_norm]
  simp only [hκt, hκ0, ↓reduceDIte]
  have hdκ : |κ t - κ t₀| < min (κ t₀ / 2) (ε / (2 * K_sc)) := by
    simpa [Real.dist_eq] using h1 t ht (lt_of_lt_of_le hd (min_le_left _ _))
  have hdB : |B t - B t₀| < min 1 (ε / (2 * (C_lip + 1) * (κ t₀ + 1))) := by
    simpa [Real.dist_eq] using h2 t ht (lt_of_lt_of_le hd (min_le_right _ _))
  have hdκ1 : |κ t - κ t₀| < κ t₀ / 2 := lt_of_lt_of_le hdκ (min_le_left _ _)
  have hdκ2 : |κ t - κ t₀| < ε / (2 * K_sc) := lt_of_lt_of_le hdκ (min_le_right _ _)
  have hdB1 : |B t - B t₀| < 1 := lt_of_lt_of_le hdB (min_le_left _ _)
  have hdB2 : |B t - B t₀| < ε / (2 * (C_lip + 1) * (κ t₀ + 1)) := lt_of_lt_of_le hdB (min_le_right _ _)
  have hκt_lo : κ t₀ / 2 ≤ κ t := by linarith [(abs_lt.1 hdκ1).1]
  have hκt_hi : κ t ≤ 2 * κ t₀ := by linarith [(abs_lt.1 hdκ1).2]
  have hmin_ge : κ t₀ / 2 ≤ min (κ t₀) (κ t) := le_min (by linarith) hκt_lo
  have hmax_le : max (κ t₀) (κ t) ≤ 2 * κ t₀ := max_le (by linarith) hκt_hi
  have hBt_le : |B t| ≤ M_B := by
    have := abs_sub_abs_le_abs_sub (B t) (B t₀); dsimp [M_B]; linarith
  have hinv_le : (min (κ t₀) (κ t))⁻¹ ≤ 2 / κ t₀ := by
    calc (min (κ t₀) (κ t))⁻¹ ≤ (κ t₀ / 2)⁻¹ := inv_anti₀ (half_pos hκ0) hmin_ge
      _ = 2 / κ t₀ := by rw [inv_div]
  have hlog_le : max (κ t₀) (κ t) * log (max (κ t₀) (κ t) / min (κ t₀) (κ t)) ≤
      (2 * M_κ / κ t₀) * |κ t - κ t₀| := by
    have hmin_p : 0 < min (κ t₀) (κ t) := lt_min hκ0 hκt
    have hlog1 : log (max (κ t₀) (κ t) / min (κ t₀) (κ t)) ≤
        max (κ t₀) (κ t) / min (κ t₀) (κ t) - 1 := Real.log_le_sub_one_of_pos (div_pos (lt_max_of_lt_left hκ0) hmin_p)
    have hsub : max (κ t₀) (κ t) / min (κ t₀) (κ t) - 1 = |κ t - κ t₀| / min (κ t₀) (κ t) := by
      rcases le_total (κ t₀) (κ t) with hle | hle
      · rw [max_eq_right hle, min_eq_left hle, abs_of_nonneg (sub_nonneg.2 hle)]
        field_simp [hκ0.ne']
      · rw [max_eq_left hle, min_eq_right hle, abs_of_nonpos (sub_nonpos.2 hle)]
        field_simp [hκt.ne']; ring
    rw [hsub] at hlog1
    calc max (κ t₀) (κ t) * log (max (κ t₀) (κ t) / min (κ t₀) (κ t))
        ≤ max (κ t₀) (κ t) * (|κ t - κ t₀| / min (κ t₀) (κ t)) :=
          mul_le_mul_of_nonneg_left hlog1 (lt_max_of_lt_left hκ0).le
      _ ≤ M_κ * ((2 / κ t₀) * |κ t - κ t₀|) := by
          refine mul_le_mul (by dsimp [M_κ]; linarith) ?_ (div_nonneg (abs_nonneg _) hmin_p.le) (by dsimp [M_κ]; positivity)
          rw [div_eq_mul_inv, mul_comm]
          exact mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
      _ = (2 * M_κ / κ t₀) * |κ t - κ t₀| := by ring
  have hmain := hClip hκ0 hκt (B t₀) (B t)
  have hT1 : C_lip * (|κ t - κ t₀| * (1 + |B t| + (min (κ t₀) (κ t))⁻¹) +
      max (κ t₀) (κ t) * log (max (κ t₀) (κ t) / min (κ t₀) (κ t))) < ε / 2 := by
    have h1_le : C_lip * (|κ t - κ t₀| * (1 + |B t| + (min (κ t₀) (κ t))⁻¹) +
        max (κ t₀) (κ t) * log (max (κ t₀) (κ t) / min (κ t₀) (κ t))) ≤ K_sc * |κ t - κ t₀| := by
      calc _ ≤ (C_lip + 1) * (|κ t - κ t₀| * (1 + M_B + 2 / κ t₀) + (2 * M_κ / κ t₀) * |κ t - κ t₀|) := by
            refine mul_le_mul (by linarith) (add_le_add (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)) hlog_le)
              (add_nonneg (by positivity) (mul_nonneg (lt_max_of_lt_left hκ0).le
                (log_nonneg ((one_le_div (lt_min hκ0 hκt)).2 (le_trans (min_le_left _ _) (le_max_left _ _))))))
              (by positivity)
        _ = K_sc * |κ t - κ t₀| := by dsimp [K_sc]; ring
    calc _ ≤ K_sc * |κ t - κ t₀| := h1_le
      _ < K_sc * (ε / (2 * K_sc)) := mul_lt_mul_of_pos_left hdκ2 hKsc_pos
      _ = ε / 2 := by field_simp [hKsc_pos.ne']
  have hT2 : C_lip * (κ t₀ * |B t - B t₀|) < ε / 2 := by
    have h1_le : C_lip * (κ t₀ * |B t - B t₀|) ≤ ((C_lip + 1) * (κ t₀ + 1)) * |B t - B t₀| := by
      have : C_lip * κ t₀ ≤ (C_lip + 1) * (κ t₀ + 1) := by nlinarith
      calc C_lip * (κ t₀ * |B t - B t₀|) = (C_lip * κ t₀) * |B t - B t₀| := by ring
        _ ≤ ((C_lip + 1) * (κ t₀ + 1)) * |B t - B t₀| := mul_le_mul_of_nonneg_right this (abs_nonneg _)
    calc _ ≤ ((C_lip + 1) * (κ t₀ + 1)) * |B t - B t₀| := h1_le
      _ < ((C_lip + 1) * (κ t₀ + 1)) * (ε / (2 * (C_lip + 1) * (κ t₀ + 1))) :=
          mul_lt_mul_of_pos_left hdB2 (by positivity)
      _ = ε / 2 := by
          have hne1 : C_lip + 1 ≠ 0 := by positivity
          have hne2 : κ t₀ + 1 ≠ 0 := by positivity
          field_simp [hne1, hne2]
  calc ‖graphOpPair hS j hκt (B t) - graphOpPair hS j hκ0 (B t₀)‖
      ≤ C_lip * (|κ t - κ t₀| * (1 + |B t| + (min (κ t₀) (κ t))⁻¹) + κ t₀ * |B t - B t₀| +
          max (κ t₀) (κ t) * log (max (κ t₀) (κ t) / min (κ t₀) (κ t))) := hmain
    _ = C_lip * (|κ t - κ t₀| * (1 + |B t| + (min (κ t₀) (κ t))⁻¹) +
          max (κ t₀) (κ t) * log (max (κ t₀) (κ t) / min (κ t₀) (κ t))) +
        C_lip * (κ t₀ * |B t - B t₀|) := by ring
    _ < ε / 2 + ε / 2 := add_lt_add hT1 hT2
    _ = ε := add_halves ε

/-- Pointwise skew-symmetric principal-term cancellation and remainder estimate for
`graphOpPair hS j hκ B ab + f` at derivative order `r ≤ j`. -/
private lemma graph_derivL2_skew_cancel {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (j : ℕ)
    {M_U M_p Mφ0 C_fwd : ℝ} (hMU_nn : 0 ≤ M_U) (hMp_nn : 0 ≤ M_p) (hMφ0_nn : 0 ≤ Mφ0)
    (hCfwd_nn : 0 ≤ C_fwd)
    (hMU : ∀ B : ℝ, ∀ k ≤ j, ∀ y ∈ symE S.P.lo S.P.hi,
      |iteratedDeriv k (S.UB B) y| ≤ M_U * (1 + |B|))
    (hMp : ∀ k ≤ j, ∀ y ∈ symE S.P.lo S.P.hi, |iteratedDeriv k S.P.p y| ≤ M_p)
    (hMφ_bd : ∀ y ∈ symE S.P.lo S.P.hi, |S.P.φ y| ≤ Mφ0)
    (hCfwd_le : ∀ r ≤ j, ∀ u : H1D S.P.lo S.P.hi j,
      ‖H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j r u‖ ≤ C_fwd * ‖u‖)
    {κ B : ℝ} (hκt : 0 < κ) (hBt : 0 ≤ B)
    (ab f : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) {r : ℕ} (hr : r ≤ j) :
    ∃ R_a R_b : L2E S.P.lo S.P.hi,
      2 * ⟪H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j r ab.1,
            H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j r (graphOpPair hS j hκt B ab + f).1⟫ +
      2 * ⟪H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j r ab.2,
            H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j r (graphOpPair hS j hκt B ab + f).2⟫ =
        2 * ⟪H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j r ab.1, R_a⟫ +
        2 * ⟪H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j r ab.2, R_b⟫ ∧
      (r = 0 → ‖R_a‖ + ‖R_b‖ ≤
        2 * Mφ0 * (‖toPair1CLM hS j ab‖ + ‖toPair2CLM hS j ab‖) + 2 * C_fwd * ‖f‖) ∧
      (1 ≤ r → ‖R_a‖ + ‖R_b‖ ≤
        2 * (2 : ℝ) ^ j * (M_U + M_p) * (κ * (1 + B)) *
          (∑ k ∈ Finset.range r,
            √(‖H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j k ab.1‖ ^ 2 +
              ‖H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j k ab.2‖ ^ 2)) +
          2 * C_fwd * ‖f‖) := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  have hp_cd := profileP_contDiff hS.strip
  have hp_z := profileP_zero_outside hS.strip
  set C_bin : ℝ := (2 : ℝ) ^ j
  set a_t := ab.1
  set b_t := ab.2
  let U_op : L2E S.P.lo S.P.hi →L[ℝ] L2E S.P.lo S.P.hi :=
    mulL2CLM hlo (S.UB B) (stripUB_contDiff hS B).continuous.continuousOn
  let L_sum : H1D S.P.lo S.P.hi j → L2E S.P.lo S.P.hi := fun u =>
    ∑ k ∈ Finset.range r, (r.choose k : ℝ) •
      mulL2CLM hlo (iteratedDeriv (r - k) (S.UB B))
        (contDiff_infty_iteratedDeriv_1d (stripUB_contDiff hS B) _).continuous.continuousOn
        (H1D.derivL2CLM hlo hlt j k u)
  let G_op : H1D S.P.lo S.P.hi j → L2E S.P.lo S.P.hi := fun u =>
    H1D.derivL2CLM hlo hlt j r (κ • gkerConvH1D hlo hlt j hκt S.P.p hp_cd u)
  set R_a : L2E S.P.lo S.P.hi := -(κ • L_sum b_t) + G_op b_t + H1D.derivL2CLM hlo hlt j r f.1
  set R_b : L2E S.P.lo S.P.hi := κ • L_sum a_t - G_op a_t + H1D.derivL2CLM hlo hlt j r f.2
  have hsplit_u : ∀ u : H1D S.P.lo S.P.hi j,
      H1D.derivL2CLM hlo hlt j r (κ • graphOpSingle hS j hκt B u) =
        κ • U_op (H1D.derivL2CLM hlo hlt j r u) + κ • L_sum u - G_op u := by
    intro u
    have h1 : κ • graphOpSingle hS j hκt B u =
        κ • H1D.mulSmoothCLM hlo hlt j (S.UB B) (stripUB_contDiff hS B) u -
        κ • gkerConvH1D hlo hlt j hκt S.P.p hp_cd u := by
      rw [show graphOpSingle hS j hκt B u =
        H1D.mulSmoothCLM hlo hlt j (S.UB B) (stripUB_contDiff hS B) u -
        gkerConvH1D hlo hlt j hκt S.P.p hp_cd u from rfl, smul_sub]
    rw [h1, map_sub, map_smul, derivL2_mulSmooth_split hlo hlt j (S.UB B) (stripUB_contDiff hS B) r hr u,
      smul_add]
  have hcomp1 : H1D.derivL2CLM hlo hlt j r (graphOpPair hS j hκt B ab + f).1 =
      (-κ) • U_op (H1D.derivL2CLM hlo hlt j r b_t) + R_a := by
    rw [Prod.fst_add, graphOpPair_apply, map_add, map_neg, hsplit_u b_t]
    dsimp only [R_a, b_t]; rw [neg_smul]; abel
  have hcomp2 : H1D.derivL2CLM hlo hlt j r (graphOpPair hS j hκt B ab + f).2 =
      -((-κ) • U_op (H1D.derivL2CLM hlo hlt j r a_t)) + R_b := by
    rw [Prod.snd_add, graphOpPair_apply, map_add, hsplit_u a_t]
    dsimp only [R_b, a_t]; rw [neg_smul, neg_neg]; abel
  refine ⟨R_a, R_b, ?_, ?_, ?_⟩
  · rw [hcomp1, hcomp2]
    exact skew_pair_energy_cancel U_op (mulL2CLM_isSymmetric hlo _ _) (-κ)
      (H1D.derivL2CLM hlo hlt j r a_t) (H1D.derivL2CLM hlo hlt j r b_t) R_a R_b
  · intro hr0; subst hr0
    have hL0 : ∀ u, L_sum u = 0 := fun u => by simp [L_sum]
    have hG0 : ∀ u : H1D S.P.lo S.P.hi j,
        ‖G_op u‖ ≤ Mφ0 * √(∫ y in symE S.P.lo S.P.hi,
          (S.P.φ y * ((H1D.derivL2CLM hlo hlt j 0 u : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2) := by
      intro u
      have h1 : ‖G_op u‖ ≤ ‖H1D.derivL2CLM hlo hlt j 0 (H1D.mulSmoothCLM hlo hlt j S.P.p hp_cd u)‖ := by
        dsimp only [G_op]; rw [map_smul]
        exact gkerConvH1D_L2_zero_le hlo hlt j hκt S.P.p hp_cd hp_z u
      have hsq : ‖H1D.derivL2CLM hlo hlt j 0 (H1D.mulSmoothCLM hlo hlt j S.P.p hp_cd u)‖ ^ 2 ≤
          (Mφ0 * √(∫ y in symE S.P.lo S.P.hi,
            (S.P.φ y * ((H1D.derivL2CLM hlo hlt j 0 u : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2)) ^ 2 := by
        rw [mul_pow, sq_sqrt (integral_nonneg fun _ => sq_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def,
          ← integral_const_mul]
        have hL_eq : (∫ y in symE S.P.lo S.P.hi,
              @inner ℝ _ _
                (((H1D.derivL2CLM hlo hlt j 0 (H1D.mulSmoothCLM hlo hlt j S.P.p hp_cd u) : L2E S.P.lo S.P.hi) : ℝ → ℝ) y)
                (((H1D.derivL2CLM hlo hlt j 0 (H1D.mulSmoothCLM hlo hlt j S.P.p hp_cd u) : L2E S.P.lo S.P.hi) : ℝ → ℝ) y)) =
            ∫ y in symE S.P.lo S.P.hi,
              (S.P.p y * ((H1D.derivL2CLM hlo hlt j 0 u : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) _,
            (H1D.mulSmoothCLM_derivRep hlo hlt j S.P.p hp_cd u 0 (Nat.zero_le j)).1,
            H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) u] with y h1 h2 h3
          rw [h1, h2]
          simp only [Nat.zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, Nat.sub_self,
            iteratedDeriv_zero, one_mul, RCLike.inner_apply, conj_trivial, sq]
          rw [h3]
        rw [hL_eq]
        have hint_pu : IntegrableOn (fun y => (S.P.p y * ((H1D.derivL2CLM hlo hlt j 0 u : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2)
            (symE S.P.lo S.P.hi) volume := by
          refine ((Lp.memLp (H1D.derivL2CLM hlo hlt j 0 u)).integrable_sq.const_mul (M_p ^ 2)).mono'
            ((hp_cd.continuous.aestronglyMeasurable.mul (Lp.memLp _).aestronglyMeasurable).pow 2) ?_
          filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
          have hpy : |S.P.p y| ≤ M_p := by simpa [iteratedDeriv_zero] using hMp 0 (Nat.zero_le j) y hy
          exact mul_le_mul_of_nonneg_right (by nlinarith [abs_le.1 hpy, hMp_nn]) (sq_nonneg _)
        have hint_φu : IntegrableOn (fun y => (S.P.φ y * ((H1D.derivL2CLM hlo hlt j 0 u : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2)
            (symE S.P.lo S.P.hi) volume := by
          refine ((Lp.memLp (H1D.derivL2CLM hlo hlt j 0 u)).integrable_sq.const_mul (Mφ0 ^ 2)).mono'
            ((hS.strip.φ_smooth.continuous.aestronglyMeasurable.mul (Lp.memLp _).aestronglyMeasurable).pow 2) ?_
          filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
          exact mul_le_mul_of_nonneg_right (by nlinarith [abs_le.1 (hMφ_bd y hy), hMφ0_nn]) (sq_nonneg _)
        refine setIntegral_mono_on hint_pu (hint_φu.const_mul _) (measurableSet_symE hlo) fun y hy => ?_
        unfold Profile.p
        have hsg2 : Real.sign y ^ 2 ≤ 1 := by
          rcases lt_trichotomy y 0 with h | rfl | h
          · rw [Real.sign_of_neg h]; norm_num
          · rw [Real.sign_zero]; norm_num
          · rw [Real.sign_of_pos h]; norm_num
        have hφ2 : S.P.φ y ^ 2 ≤ Mφ0 ^ 2 := by nlinarith [abs_le.1 (hMφ_bd y hy), hMφ0_nn]
        calc (Real.sign y * S.P.φ y ^ 2 * ((H1D.derivL2CLM hlo hlt j 0 u : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2
            = Real.sign y ^ 2 * (S.P.φ y ^ 2 * (S.P.φ y * ((H1D.derivL2CLM hlo hlt j 0 u : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2) := by ring
          _ ≤ 1 * (Mφ0 ^ 2 * (S.P.φ y * ((H1D.derivL2CLM hlo hlt j 0 u : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2) :=
              mul_le_mul hsg2 (mul_le_mul_of_nonneg_right hφ2 (sq_nonneg _)) (by positivity) zero_le_one
          _ = Mφ0 ^ 2 * (S.P.φ y * ((H1D.derivL2CLM hlo hlt j 0 u : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2 := one_mul _
      exact h1.trans ((sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq)
    have hpair_sq := toPair_norm_sq_sum hS j ab
    have hsq_sum : √(∫ y in symE S.P.lo S.P.hi,
          (S.P.φ y * ((H1D.derivL2CLM hlo hlt j 0 a_t : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2) +
        √(∫ y in symE S.P.lo S.P.hi,
          (S.P.φ y * ((H1D.derivL2CLM hlo hlt j 0 b_t : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2) ≤
        2 * (‖toPair1CLM hS j ab‖ + ‖toPair2CLM hS j ab‖) := by
      set x1 := ‖toPair1CLM hS j ab‖
      set x2 := ‖toPair2CLM hS j ab‖
      have htot : (∫ y in symE S.P.lo S.P.hi,
            (S.P.φ y * ((H1D.derivL2CLM hlo hlt j 0 a_t : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2) +
          (∫ y in symE S.P.lo S.P.hi,
            (S.P.φ y * ((H1D.derivL2CLM hlo hlt j 0 b_t : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2) ≤
          2 * (x1 + x2) ^ 2 := by
        rw [← hpair_sq]
        have ha : ‖(toPair1CLM hS j ab).1‖ ^ 2 ≤ x1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le _) 2
        have hb : ‖(toPair1CLM hS j ab).2‖ ^ 2 ≤ x1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le _) 2
        have hc : ‖(toPair2CLM hS j ab).1‖ ^ 2 ≤ x2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le _) 2
        have hd : ‖(toPair2CLM hS j ab).2‖ ^ 2 ≤ x2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le _) 2
        nlinarith [norm_nonneg (toPair1CLM hS j ab), norm_nonneg (toPair2CLM hS j ab)]
      set Ia : ℝ := ∫ y in symE S.P.lo S.P.hi,
          (S.P.φ y * ((H1D.derivL2CLM hlo hlt j 0 a_t : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2
      set Ib : ℝ := ∫ y in symE S.P.lo S.P.hi,
          (S.P.φ y * ((H1D.derivL2CLM hlo hlt j 0 b_t : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2
      have hnn_a : 0 ≤ Ia := integral_nonneg fun _ => sq_nonneg _
      have hnn_b : 0 ≤ Ib := integral_nonneg fun _ => sq_nonneg _
      have hcs : (√Ia + √Ib) ^ 2 ≤ (2 * (x1 + x2)) ^ 2 := by
        have h2ab : (√Ia + √Ib) ^ 2 ≤ 2 * (Ia + Ib) := by
          nlinarith [sq_nonneg (√Ia - √Ib), sq_sqrt hnn_a, sq_sqrt hnn_b]
        nlinarith
      exact (sq_le_sq₀ (by positivity) (by positivity)).1 hcs
    have hRa : ‖R_a‖ ≤ ‖G_op b_t‖ + C_fwd * ‖f‖ := by
      dsimp only [R_a]; rw [hL0 b_t, smul_zero, neg_zero, zero_add]
      exact (norm_add_le _ _).trans (add_le_add le_rfl
        ((hCfwd_le 0 (Nat.zero_le j) f.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le f) hCfwd_nn)))
    have hRb : ‖R_b‖ ≤ ‖G_op a_t‖ + C_fwd * ‖f‖ := by
      dsimp only [R_b]; rw [hL0 a_t, smul_zero, zero_sub]
      refine (norm_add_le _ _).trans (add_le_add ?_
        ((hCfwd_le 0 (Nat.zero_le j) f.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le f) hCfwd_nn)))
      rw [norm_neg]
    have hGa := hG0 a_t
    have hGb := hG0 b_t
    calc ‖R_a‖ + ‖R_b‖ ≤ (‖G_op b_t‖ + C_fwd * ‖f‖) + (‖G_op a_t‖ + C_fwd * ‖f‖) := add_le_add hRa hRb
      _ ≤ Mφ0 * (√(∫ y in symE S.P.lo S.P.hi,
            (S.P.φ y * ((H1D.derivL2CLM hlo hlt j 0 a_t : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2) +
          √(∫ y in symE S.P.lo S.P.hi,
            (S.P.φ y * ((H1D.derivL2CLM hlo hlt j 0 b_t : L2E S.P.lo S.P.hi) : ℝ → ℝ) y) ^ 2)) +
          2 * C_fwd * ‖f‖ := by linarith
      _ ≤ Mφ0 * (2 * (‖toPair1CLM hS j ab‖ + ‖toPair2CLM hS j ab‖)) +
          2 * C_fwd * ‖f‖ := add_le_add (mul_le_mul_of_nonneg_left hsq_sum hMφ0_nn) le_rfl
      _ = 2 * Mφ0 * (‖toPair1CLM hS j ab‖ + ‖toPair2CLM hS j ab‖) + 2 * C_fwd * ‖f‖ := by ring
  · intro hr1
    have hL_bd : ∀ u : H1D S.P.lo S.P.hi j,
        ‖κ • L_sum u‖ ≤ C_bin * M_U * (κ * (1 + B)) *
          ∑ k ∈ Finset.range r, ‖H1D.derivL2CLM hlo hlt j k u‖ := by
      intro u
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκt]
      have hsum_le : ‖L_sum u‖ ≤ C_bin * M_U * (1 + B) *
          ∑ k ∈ Finset.range r, ‖H1D.derivL2CLM hlo hlt j k u‖ := by
        dsimp only [L_sum]
        calc ‖∑ k ∈ Finset.range r, _‖
            ≤ ∑ k ∈ Finset.range r, ‖(r.choose k : ℝ) • mulL2CLM hlo (iteratedDeriv (r - k) (S.UB B)) _
                (H1D.derivL2CLM hlo hlt j k u)‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.range r, (C_bin * M_U * (1 + B)) * ‖H1D.derivL2CLM hlo hlt j k u‖ := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hkr : r - k ≤ j := by have := Finset.mem_range.1 hk; omega
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
              have hch : (r.choose k : ℝ) ≤ C_bin := by
                have h1 : r.choose k ≤ 2 ^ r := Nat.choose_le_two_pow r k
                have h2 : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hr
                exact le_trans (by exact_mod_cast h1) h2
              have hm := mulL2CLM_norm_le hlo (a := iteratedDeriv (r - k) (S.UB B))
                (contDiff_infty_iteratedDeriv_1d (stripUB_contDiff hS B) _).continuous.continuousOn
                (M := M_U * (1 + B)) (by positivity)
                (fun y hy => by simpa [abs_of_nonneg hBt] using hMU B (r - k) hkr y hy)
                (H1D.derivL2CLM hlo hlt j k u)
              calc (r.choose k : ℝ) * ‖mulL2CLM hlo _ _ _‖
                  ≤ C_bin * (M_U * (1 + B) * ‖H1D.derivL2CLM hlo hlt j k u‖) :=
                    mul_le_mul hch hm (norm_nonneg _) (by dsimp [C_bin]; positivity)
                _ = (C_bin * M_U * (1 + B)) * ‖H1D.derivL2CLM hlo hlt j k u‖ := by ring
          _ = C_bin * M_U * (1 + B) * ∑ k ∈ Finset.range r, ‖H1D.derivL2CLM hlo hlt j k u‖ :=
              (Finset.mul_sum _ _ _).symm
      calc κ * ‖L_sum u‖ ≤ κ * (C_bin * M_U * (1 + B) * ∑ k ∈ Finset.range r, ‖H1D.derivL2CLM hlo hlt j k u‖) :=
            mul_le_mul_of_nonneg_left hsum_le hκt.le
        _ = C_bin * M_U * (κ * (1 + B)) * ∑ k ∈ Finset.range r, ‖H1D.derivL2CLM hlo hlt j k u‖ := by ring
    have hG_bd : ∀ u : H1D S.P.lo S.P.hi j,
        ‖G_op u‖ ≤ C_bin * M_p * (κ * (1 + B)) *
          ∑ k ∈ Finset.range r, ‖H1D.derivL2CLM hlo hlt j k u‖ := by
      intro u
      have htri := gkerConvH1D_triangular hlo hlt j hκt S.P.p hp_cd hp_z r hr1 hr u
      have hmul := H1D.mulSmoothCLM_derivL2_norm_le hlo hlt j S.P.p hp_cd (r - 1) (by omega)
        (M := fun _ => M_p) (fun _ => hMp_nn) (fun k hk y hy => hMp k (by omega) y hy) u
      have hr_eq : r - 1 + 1 = r := by omega
      rw [hr_eq] at hmul
      have hsum_le : (∑ k ∈ Finset.range r, ((r - 1).choose k : ℝ) * M_p * ‖H1D.derivL2CLM hlo hlt j k u‖) ≤
          C_bin * M_p * ∑ k ∈ Finset.range r, ‖H1D.derivL2CLM hlo hlt j k u‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        have hch : ((r - 1).choose k : ℝ) ≤ C_bin := by
          have h1 : (r - 1).choose k ≤ 2 ^ (r - 1) := Nat.choose_le_two_pow (r - 1) k
          have h2 : (2 : ℝ) ^ (r - 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
          exact le_trans (by exact_mod_cast h1) h2
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hch hMp_nn) (norm_nonneg _)
      have h1B : 1 ≤ 1 + B := by linarith
      calc ‖G_op u‖ ≤ κ * ‖H1D.derivL2CLM hlo hlt j (r - 1) (H1D.mulSmoothCLM hlo hlt j S.P.p hp_cd u)‖ := htri
        _ ≤ κ * (C_bin * M_p * ∑ k ∈ Finset.range r, ‖H1D.derivL2CLM hlo hlt j k u‖) :=
            mul_le_mul_of_nonneg_left (hmul.trans hsum_le) hκt.le
        _ ≤ (κ * (1 + B)) * (C_bin * M_p * ∑ k ∈ Finset.range r, ‖H1D.derivL2CLM hlo hlt j k u‖) :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hκt.le h1B)
              (mul_nonneg (by dsimp [C_bin]; positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
        _ = C_bin * M_p * (κ * (1 + B)) * ∑ k ∈ Finset.range r, ‖H1D.derivL2CLM hlo hlt j k u‖ := by ring
    have hRa : ‖R_a‖ ≤ ‖κ • L_sum b_t‖ + ‖G_op b_t‖ + C_fwd * ‖f‖ := by
      dsimp only [R_a]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (by rw [norm_neg]) le_rfl))
        ((hCfwd_le r hr f.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le f) hCfwd_nn)))
    have hRb : ‖R_b‖ ≤ ‖κ • L_sum a_t‖ + ‖G_op a_t‖ + C_fwd * ‖f‖ := by
      dsimp only [R_b]
      refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _)
        ((hCfwd_le r hr f.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le f) hCfwd_nn)))
    have hsum_ab : (∑ k ∈ Finset.range r, ‖H1D.derivL2CLM hlo hlt j k a_t‖) +
        (∑ k ∈ Finset.range r, ‖H1D.derivL2CLM hlo hlt j k b_t‖) ≤
        2 * ∑ k ∈ Finset.range r,
          √(‖H1D.derivL2CLM hlo hlt j k a_t‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt j k b_t‖ ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have ha_le : ‖H1D.derivL2CLM hlo hlt j k a_t‖ ≤
          √(‖H1D.derivL2CLM hlo hlt j k a_t‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt j k b_t‖ ^ 2) := by
        nth_rw 1 [← sqrt_sq (norm_nonneg _)]
        exact sqrt_le_sqrt (by linarith [sq_nonneg ‖H1D.derivL2CLM hlo hlt j k b_t‖])
      have hb_le : ‖H1D.derivL2CLM hlo hlt j k b_t‖ ≤
          √(‖H1D.derivL2CLM hlo hlt j k a_t‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt j k b_t‖ ^ 2) := by
        nth_rw 1 [← sqrt_sq (norm_nonneg _)]
        exact sqrt_le_sqrt (by linarith [sq_nonneg ‖H1D.derivL2CLM hlo hlt j k a_t‖])
      linarith
    have hcoef_nn : 0 ≤ C_bin * (M_U + M_p) * (κ * (1 + B)) := by dsimp [C_bin]; positivity
    calc ‖R_a‖ + ‖R_b‖
        ≤ (‖κ • L_sum b_t‖ + ‖G_op b_t‖ + C_fwd * ‖f‖) +
          (‖κ • L_sum a_t‖ + ‖G_op a_t‖ + C_fwd * ‖f‖) := add_le_add hRa hRb
      _ ≤ C_bin * (M_U + M_p) * (κ * (1 + B)) *
            ((∑ k ∈ Finset.range r, ‖H1D.derivL2CLM hlo hlt j k a_t‖) +
             (∑ k ∈ Finset.range r, ‖H1D.derivL2CLM hlo hlt j k b_t‖)) +
          2 * C_fwd * ‖f‖ := by
          have := hL_bd a_t; have := hL_bd b_t; have := hG_bd a_t; have := hG_bd b_t
          linarith
      _ ≤ C_bin * (M_U + M_p) * (κ * (1 + B)) *
            (2 * ∑ k ∈ Finset.range r,
              √(‖H1D.derivL2CLM hlo hlt j k a_t‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt j k b_t‖ ^ 2)) +
          2 * C_fwd * ‖f‖ := add_le_add (mul_le_mul_of_nonneg_left hsum_ab hcoef_nn) le_rfl
      _ = 2 * C_bin * (M_U + M_p) * (κ * (1 + B)) *
            (∑ k ∈ Finset.range r,
              √(‖H1D.derivL2CLM hlo hlt j k a_t‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt j k b_t‖ ^ 2)) +
          2 * C_fwd * ‖f‖ := by ring

/-- **Weighted & two-sided vertical `H^j(E)` recovery (`sqg.tex` §9.5, `(e:triangular)` & l.1855):**
for every order `j`, there exists `K_j > 0` (depending only on `S, c, C, j`) such that for any
`s_a ≤ s_b`, any anchor `s_star ∈ Icc s_a s_b`, any continuous `κ > 0, B ≥ 0`, continuous forcing
`F : ℝ → H1D lo hi j × H1D lo hi j`, any continuous positive nondecreasing weight `ω` that is
**constant on `[s_a, s_star]`** (taking `ω ≡ 1` gives unweighted two-sided recovery; taking
`s_star = s_a` gives weighted forward recovery; taking `s_star = s_- ≤ s_b` gives `sqg.tex` l.1855!),
and any mild solution `ab ∈ C(Icc s_a s_b, H1D lo hi j × H1D lo hi j)` of `ab' = graphOpPair κ B ab + F`,
we have for ALL `s ∈ Icc s_a s_b`:
`‖ab s‖ / ω s ≤ K_j * (1 + ∫ t in s_a..s_b, κ t * (1 + B t)) ^ j * (‖ab ⟨s_star, _⟩‖ / ω s_star + ∫ t in s_a..s_b, (‖toPair1 (ab t)‖ + ‖toPair2 (ab t)‖ + ‖F t‖) / ω t)`. -/
theorem graph_vertical_recovery_bound {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (j : ℕ) :
    ∃ K_j : ℝ, 0 < K_j ∧ ∀ {s_a s_b s_star : ℝ} (hsab : s_a ≤ s_b) (hss : s_star ∈ Icc s_a s_b)
      {κ B wt : ℝ → ℝ},
      ContinuousOn κ (Icc s_a s_b) → ContinuousOn B (Icc s_a s_b) →
      (∀ t ∈ Icc s_a s_b, 0 < κ t) → (∀ t ∈ Icc s_a s_b, 0 ≤ B t) →
      ContinuousOn wt (Icc s_a s_b) → (∀ t ∈ Icc s_a s_b, 0 < wt t) →
      MonotoneOn wt (Icc s_a s_b) →
      (∀ t ∈ Icc s_a s_star, wt t = wt s_star) →
      ∀ {F : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j},
      ContinuousOn F (Icc s_a s_b) →
      ∀ (ab : C(Icc s_a s_b, H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j)),
      (∀ t : Icc s_a s_b,
        ab t = ab ⟨s_star, hss⟩ + ∫ τ in s_star..(t : ℝ),
          ((if h : 0 < κ τ then graphOpPair hS j h (B τ) else 0) (ab (Set.projIcc s_a s_b hsab τ)) + F τ)) →
      ∀ s : Icc s_a s_b,
        ‖ab s‖ / wt s ≤ K_j * (1 + ∫ t in s_a..s_b, κ t * (1 + B t)) ^ j *
          (‖ab ⟨s_star, hss⟩‖ / wt s_star +
            ∫ t in s_a..s_b,
              (‖toPair1CLM hS j (ab (Set.projIcc s_a s_b hsab t))‖ +
               ‖toPair2CLM hS j (ab (Set.projIcc s_a s_b hsab t))‖ +
               ‖F t‖) / wt t) := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  obtain ⟨C_rev, hC_rev_nn, hC_rev⟩ := H1D.norm_le_sum_derivL2 hlo hlt j
  obtain ⟨M_U, hMU_nn, hMU⟩ := stripUB_deriv_bound hS j
  obtain ⟨Mφ, hMφ⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn hS.strip.φ_smooth.continuous.continuousOn
  set Mφ0 : ℝ := max Mφ 0
  have hMφ_bd : ∀ y ∈ symE S.P.lo S.P.hi, |S.P.φ y| ≤ Mφ0 := fun y hy =>
    (show |S.P.φ y| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ y hy).trans (le_max_left _ _)
  -- Smooth `C^j` bound on `S.P.p` on `symE`
  have hp_cd := profileP_contDiff hS.strip
  have hp_z := profileP_zero_outside hS.strip
  have hp_bd_ex : ∃ M_p : ℝ, 0 ≤ M_p ∧ ∀ r ≤ j, ∀ y ∈ symE S.P.lo S.P.hi,
      |iteratedDeriv r S.P.p y| ≤ M_p := by
    have h1 : ∀ r : Fin (j + 1), ∃ Mr : ℝ, 0 ≤ Mr ∧ ∀ y ∈ symE S.P.lo S.P.hi,
        |iteratedDeriv r.1 S.P.p y| ≤ Mr := fun r => by
      obtain ⟨Mr, hMr⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn
        (contDiff_infty_iteratedDeriv_1d hp_cd r.1).continuous.continuousOn
      exact ⟨max Mr 0, le_max_right _ _, fun y hy =>
        (show |iteratedDeriv r.1 S.P.p y| ≤ Mr by simpa [Real.norm_eq_abs] using hMr y hy).trans (le_max_left _ _)⟩
    choose Mr hMr_nn hMr using h1
    refine ⟨∑ r : Fin (j + 1), Mr r, Finset.sum_nonneg fun r _ => hMr_nn r, fun r hr y hy =>
      (hMr ⟨r, Nat.lt_succ_of_le hr⟩ y hy).trans
        (Finset.single_le_sum (fun k _ => hMr_nn k) (Finset.mem_univ (⟨r, Nat.lt_succ_of_le hr⟩ : Fin (j + 1))))⟩
  obtain ⟨M_p, hMp_nn, hMp⟩ := hp_bd_ex
  -- Uniform bound on `‖H1D.derivL2CLM r‖` for `r ≤ j`
  set C_fwd : ℝ := (∑ r : Fin (j + 1), ‖H1D.derivL2CLM hlo hlt j r.1‖) + 1
  have hCfwd_le : ∀ r ≤ j, ∀ u : H1D S.P.lo S.P.hi j, ‖H1D.derivL2CLM hlo hlt j r u‖ ≤ C_fwd * ‖u‖ := by
    intro r hr u
    have h1 := (H1D.derivL2CLM hlo hlt j r).le_opNorm u
    have h2 : ‖H1D.derivL2CLM hlo hlt j r‖ ≤ C_fwd := by
      have hle' := Finset.single_le_sum (f := fun k : Fin (j + 1) => ‖H1D.derivL2CLM hlo hlt j k.1‖)
        (fun k _ => norm_nonneg _) (Finset.mem_univ (⟨r, Nat.lt_succ_of_le hr⟩ : Fin (j + 1)))
      dsimp only [C_fwd]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  -- Constants for `vertical_recovery_induction`
  set C_bin : ℝ := (2 : ℝ) ^ j
  set C_0 : ℝ := 4 * Mφ0 + 2 * C_fwd + 1
  set C_step : ℝ := 2 * C_bin * (M_U + M_p) + 2 * C_fwd + 1
  set K_j : ℝ := (C_rev + 1) * ((j : ℝ) + 1) * (3 * C_step) ^ j * C_0 * ((j : ℝ) + 1) + 1
  refine ⟨K_j, by dsimp [K_j, C_step, C_0, C_bin, C_fwd]; positivity, ?_⟩
  intro s_a s_b s_star hsab hss κ B wt hκ_cont hB_cont hκ_pos hB_nn hω_cont hω_pos hω_mono hω_const
    F hF_cont ab hmild s_eval
  let proj : ℝ → Icc s_a s_b := Set.projIcc s_a s_b hsab
  let Aop : ℝ → (H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) →L[ℝ]
      (H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) :=
    fun t => if h : 0 < κ t then graphOpPair hS j h (B t) else 0
  have hAop_cont : ContinuousOn Aop (Icc s_a s_b) := continuousOn_graphOpPair hS j hκ_cont hB_cont hκ_pos
  have hRHS_cont : ContinuousOn (fun τ => Aop τ (ab (proj τ)) + F τ) (Icc s_a s_b) :=
    (hAop_cont.clm_apply (ab.continuous.comp continuous_projIcc).continuousOn).add hF_cont
  -- For each `r ≤ j`, define `E_r(t) = ‖D_r(a t)‖² + ‖D_r(b t)‖²` and `n_r(t) = √(E_r t)` on `Icc s_a s_b`
  let Da : ℕ → ℝ → L2E S.P.lo S.P.hi := fun r t => H1D.derivL2CLM hlo hlt j r (ab (proj t)).1
  let Db : ℕ → ℝ → L2E S.P.lo S.P.hi := fun r t => H1D.derivL2CLM hlo hlt j r (ab (proj t)).2
  let En : ℕ → ℝ → ℝ := fun r t => ‖Da r t‖ ^ 2 + ‖Db r t‖ ^ 2
  have hDa_cont : ∀ r, ContinuousOn (Da r) (Icc s_a s_b) := fun r =>
    ((H1D.derivL2CLM hlo hlt j r).continuous.comp (continuous_fst.comp (ab.continuous.comp continuous_projIcc))).continuousOn
  have hDb_cont : ∀ r, ContinuousOn (Db r) (Icc s_a s_b) := fun r =>
    ((H1D.derivL2CLM hlo hlt j r).continuous.comp (continuous_snd.comp (ab.continuous.comp continuous_projIcc))).continuousOn
  have hEn_cont : ∀ r, ContinuousOn (En r) (Icc s_a s_b) := fun r =>
    ((hDa_cont r).norm.pow 2).add ((hDb_cont r).norm.pow 2)
  have hEn_nn : ∀ r t, 0 ≤ En r t := fun r t => by dsimp [En]; positivity
  -- Derivative of `Da r`, `Db r`, and `En r` on `Icc s_a s_b` via `linear_banach_ode_hasDerivWithinAt`
  have hDab_deriv : ∀ r, ∀ t ∈ Icc s_a s_b,
      HasDerivWithinAt (Da r) (H1D.derivL2CLM hlo hlt j r (Aop t (ab (proj t)) + F t).1) (Icc s_a s_b) t ∧
      HasDerivWithinAt (Db r) (H1D.derivL2CLM hlo hlt j r (Aop t (ab (proj t)) + F t).2) (Icc s_a s_b) t := by
    intro r t ht
    have hab_d := linear_banach_ode_hasDerivWithinAt hsab hss Aop F hAop_cont hF_cont ab hmild t ht
    let L1 : (H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) →L[ℝ] L2E S.P.lo S.P.hi :=
      (H1D.derivL2CLM hlo hlt j r).comp (ContinuousLinearMap.fst ℝ _ _)
    let L2 : (H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) →L[ℝ] L2E S.P.lo S.P.hi :=
      (H1D.derivL2CLM hlo hlt j r).comp (ContinuousLinearMap.snd ℝ _ _)
    exact ⟨L1.hasFDerivAt.comp_hasDerivWithinAt t hab_d, L2.hasFDerivAt.comp_hasDerivWithinAt t hab_d⟩
  let I : Set ℝ := Icc s_a s_b
  -- For each `r ≤ j`, construct the continuous RHS bounding `|En_r'(t)| ≤ 2 √(En_r t) * rhs_r(t)`
  have hEn_two_sided : ∀ r, r ≤ j →
      ∀ (rhs : ℝ → ℝ), ContinuousOn rhs I → (∀ t ∈ I, 0 ≤ rhs t) →
      (∀ t ∈ I,
        |2 * ⟪Da r t, H1D.derivL2CLM hlo hlt j r (Aop t (ab (proj t)) + F t).1⟫ +
         2 * ⟪Db r t, H1D.derivL2CLM hlo hlt j r (Aop t (ab (proj t)) + F t).2⟫| ≤
          2 * √(En r t) * rhs t) →
      ∀ s ∈ I, √(En r s) / wt s ≤ √(En r s_star) / wt s_star + ∫ t in s_a..s_b, rhs t / wt t := by
    intro r _ rhs hrhs_cont hrhs_nn hbd s hs
    let E' : ℝ → ℝ := fun t =>
      2 * ⟪Da r t, H1D.derivL2CLM hlo hlt j r (Aop t (ab (proj t)) + F t).1⟫ +
      2 * ⟪Db r t, H1D.derivL2CLM hlo hlt j r (Aop t (ab (proj t)) + F t).2⟫
    have hE_d : ∀ t ∈ I, HasDerivWithinAt (En r) (E' t) I t := fun t ht => by
      have hd1 := ((hDab_deriv r t ht).1).inner ℝ ((hDab_deriv r t ht).1)
      have hd2 := ((hDab_deriv r t ht).2).inner ℝ ((hDab_deriv r t ht).2)
      have hsum := hd1.add hd2
      have heq_fn : ((fun τ => ⟪Da r τ, Da r τ⟫) + (fun τ => ⟪Db r τ, Db r τ⟫)) = En r := by
        ext τ; simp only [Pi.add_apply, En, real_inner_self_eq_norm_sq]
      rw [heq_fn] at hsum
      convert hsum using 1
      dsimp only [E']
      rw [real_inner_comm (H1D.derivL2CLM hlo hlt j r (Aop t (ab (proj t)) + F t).1) (Da r t),
        real_inner_comm (H1D.derivL2CLM hlo hlt j r (Aop t (ab (proj t)) + F t).2) (Db r t)]
      ring
    have hE'_cont : ContinuousOn E' I := by
      have h1 : ContinuousOn (fun t => H1D.derivL2CLM hlo hlt j r (Aop t (ab (proj t)) + F t).1) I :=
        ((H1D.derivL2CLM hlo hlt j r).continuous.comp continuous_fst).comp_continuousOn hRHS_cont
      have h2 : ContinuousOn (fun t => H1D.derivL2CLM hlo hlt j r (Aop t (ab (proj t)) + F t).2) I :=
        ((H1D.derivL2CLM hlo hlt j r).continuous.comp continuous_snd).comp_continuousOn hRHS_cont
      exact (continuousOn_const.mul ((hDa_cont r).inner h1)).add (continuousOn_const.mul ((hDb_cont r).inner h2))
    have h2s := sqrt_energy_two_sided_bound hsab (fun t _ => hEn_nn r t) hE_d hE'_cont hrhs_cont hrhs_nn hbd hs hss
    have hdiv_cont : ContinuousOn (fun t => rhs t / wt t) I :=
      hrhs_cont.div hω_cont fun t ht => (hω_pos t ht).ne'
    have hdiv_nn : ∀ t ∈ I, 0 ≤ rhs t / wt t := fun t ht => div_nonneg (hrhs_nn t ht) (hω_pos t ht).le
    rcases le_total s_star s with hle | hle
    · have hnn_int : 0 ≤ ∫ w in s_star..s, rhs w :=
        intervalIntegral.integral_nonneg hle fun w hw => hrhs_nn w ⟨hss.1.trans hw.1, hw.2.trans hs.2⟩
      rw [abs_of_nonneg hnn_int] at h2s
      have hsub : Icc s_star s ⊆ I := Icc_subset_Icc hss.1 hs.2
      have hwf := weight_forward_preservation hle zero_le_one (sqrt_nonneg _)
        (fun w hw => hω_pos w (hsub hw)) (hω_mono.mono hsub) (hrhs_cont.mono hsub) (hω_cont.mono hsub)
        (fun w hw => hrhs_nn w (hsub hw)) (by simpa [one_mul] using h2s)
      simp only [one_mul] at hwf
      have hmono_int : (∫ w in s_star..s, rhs w / wt w) ≤ ∫ w in s_a..s_b, rhs w / wt w := by
        have h1 : (∫ w in s_a..s_b, rhs w / wt w) =
            (∫ w in s_a..s_star, rhs w / wt w) + (∫ w in s_star..s, rhs w / wt w) + (∫ w in s..s_b, rhs w / wt w) := by
          have ha1 := intervalIntegral.integral_add_adjacent_intervals
            ((hdiv_cont.mono (Icc_subset_Icc le_rfl hss.2)).intervalIntegrable_of_Icc (μ := volume) hss.1)
            ((hdiv_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) hle)
          have ha2 := intervalIntegral.integral_add_adjacent_intervals
            ((hdiv_cont.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc (μ := volume) hs.1)
            ((hdiv_cont.mono (Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) hs.2)
          linarith
        have hnn1 : 0 ≤ ∫ w in s_a..s_star, rhs w / wt w :=
          intervalIntegral.integral_nonneg hss.1 fun w hw => hdiv_nn w ⟨hw.1, hw.2.trans hss.2⟩
        have hnn2 : 0 ≤ ∫ w in s..s_b, rhs w / wt w :=
          intervalIntegral.integral_nonneg hs.2 fun w hw => hdiv_nn w ⟨hs.1.trans hw.1, hw.2⟩
        linarith
      linarith
    · -- `s ≤ s_star`: `wt` is constant on `[s_a, s_star]`, so `wt w = wt s_star = wt s` for all `w ∈ [s, s_star]`!
      have hωs_eq : wt s = wt s_star := hω_const s ⟨hs.1, hle⟩
      have hnn_int : 0 ≤ ∫ w in s..s_star, rhs w :=
        intervalIntegral.integral_nonneg hle fun w hw => hrhs_nn w ⟨hs.1.trans hw.1, hw.2.trans hss.2⟩
      rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonneg hnn_int] at h2s
      have hdiv := div_le_div_of_nonneg_right h2s (hω_pos s_star hss).le
      rw [← hωs_eq] at hdiv
      have hdiv_eq : (√(En r s_star) + ∫ w in s..s_star, rhs w) / wt s =
          √(En r s_star) / wt s_star + ∫ w in s..s_star, rhs w / wt w := by
        rw [hωs_eq, add_div, ← intervalIntegral.integral_div]
        congr 1
        refine intervalIntegral.integral_congr fun w hw => ?_
        rw [uIcc_of_le hle] at hw
        rw [hω_const w ⟨hs.1.trans hw.1, hw.2⟩]
      rw [hdiv_eq] at hdiv
      have hmono_int : (∫ w in s..s_star, rhs w / wt w) ≤ ∫ w in s_a..s_b, rhs w / wt w := by
        have hsub : Icc s s_star ⊆ I := Icc_subset_Icc hs.1 hss.2
        have h1 : (∫ w in s_a..s_b, rhs w / wt w) =
            (∫ w in s_a..s, rhs w / wt w) + (∫ w in s..s_star, rhs w / wt w) + (∫ w in s_star..s_b, rhs w / wt w) := by
          have ha1 := intervalIntegral.integral_add_adjacent_intervals
            ((hdiv_cont.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc (μ := volume) hs.1)
            ((hdiv_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) hle)
          have ha2 := intervalIntegral.integral_add_adjacent_intervals
            ((hdiv_cont.mono (Icc_subset_Icc le_rfl hss.2)).intervalIntegrable_of_Icc (μ := volume) hss.1)
            ((hdiv_cont.mono (Icc_subset_Icc hss.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) hss.2)
          linarith
        have hnn1 : 0 ≤ ∫ w in s_a..s, rhs w / wt w :=
          intervalIntegral.integral_nonneg hs.1 fun w hw => hdiv_nn w ⟨hw.1, hw.2.trans hs.2⟩
        have hnn2 : 0 ≤ ∫ w in s_star..s_b, rhs w / wt w :=
          intervalIntegral.integral_nonneg hss.2 fun w hw => hdiv_nn w ⟨hss.1.trans hw.1, hw.2⟩
        linarith
      linarith
  -- Skew cancellation bound on `|E'_r(t)|` for every `r ≤ j` via `graph_derivL2_skew_cancel`!
  have hE'_cancel : ∀ r, r ≤ j → ∀ t ∈ I,
      ∃ R_a R_b : L2E S.P.lo S.P.hi,
        2 * ⟪Da r t, H1D.derivL2CLM hlo hlt j r (Aop t (ab (proj t)) + F t).1⟫ +
        2 * ⟪Db r t, H1D.derivL2CLM hlo hlt j r (Aop t (ab (proj t)) + F t).2⟫ =
          2 * ⟪Da r t, R_a⟫ + 2 * ⟪Db r t, R_b⟫ ∧
        (r = 0 → ‖R_a‖ + ‖R_b‖ ≤
          2 * Mφ0 * (‖toPair1CLM hS j (ab (proj t))‖ + ‖toPair2CLM hS j (ab (proj t))‖) +
            2 * C_fwd * ‖F t‖) ∧
        (1 ≤ r → ‖R_a‖ + ‖R_b‖ ≤
          2 * C_bin * (M_U + M_p) * (κ t * (1 + B t)) * (∑ k ∈ Finset.range r, √(En k t)) +
            2 * C_fwd * ‖F t‖) := by
    intro r hr t ht
    have hκt : 0 < κ t := hκ_pos t ht
    have hAt : Aop t = graphOpPair hS j hκt (B t) := by simp only [Aop, hκt, ↓reduceDIte]
    rw [hAt]
    exact graph_derivL2_skew_cancel hS j hMU_nn hMp_nn (le_max_right Mφ 0)
      (by dsimp [C_fwd]; positivity) hMU hMp hMφ_bd hCfwd_le hκt (hB_nn t ht) (ab (proj t)) (F t) hr
  -- Define `u r := sup_{t ∈ I} √(En r t) / wt t` (for `r ≤ j`, `0` otherwise)
  have hI_ne : I.Nonempty := ⟨s_a, left_mem_Icc.2 hsab⟩
  have hu_ex : ∀ r : ℕ, ∃ m : ℝ, (∀ t ∈ I, √(En r t) / wt t ≤ m) ∧
      (0 ≤ m) ∧ (r ≤ j → ∃ t ∈ I, √(En r t) / wt t = m) := fun r => by
    have hc : ContinuousOn (fun t => √(En r t) / wt t) I :=
      (continuous_sqrt.comp_continuousOn (hEn_cont r)).div hω_cont fun t ht => (hω_pos t ht).ne'
    obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hI_ne hc
    exact ⟨√(En r t₀) / wt t₀, fun t ht => hmax ht, div_nonneg (sqrt_nonneg _) (hω_pos t₀ ht₀).le, fun _ => ⟨t₀, ht₀, rfl⟩⟩
  choose u hu_le hu_nn hu_att using hu_ex
  -- Prepare `vertical_recovery_induction` quantities
  set J_int : ℝ := ∫ t in s_a..s_b, κ t * (1 + B t)
  have hJ_nn : 0 ≤ J_int := intervalIntegral.integral_nonneg hsab fun t ht =>
    mul_nonneg (hκ_pos t ht).le (by linarith [hB_nn t ht])
  set B_init : ℝ := ‖ab ⟨s_star, hss⟩‖ / wt s_star
  set S_tot : ℝ := ∫ t in s_a..s_b,
    (‖toPair1CLM hS j (ab (proj t))‖ + ‖toPair2CLM hS j (ab (proj t))‖ + ‖F t‖) / wt t
  have hBinit_nn : 0 ≤ B_init := div_nonneg (norm_nonneg _) (hω_pos s_star hss).le
  have hStot_nn : 0 ≤ S_tot := intervalIntegral.integral_nonneg hsab fun t ht =>
    div_nonneg (by positivity) (hω_pos t ht).le
  have hinit_r : ∀ r ≤ j, √(En r s_star) / wt s_star ≤ 2 * C_fwd * B_init := by
    intro r hr
    have hp : proj s_star = ⟨s_star, hss⟩ := Set.projIcc_of_mem hsab hss
    have h1 : ‖Da r s_star‖ ≤ C_fwd * ‖ab ⟨s_star, hss⟩‖ := by
      dsimp only [Da]; rw [hp]
      exact (hCfwd_le r hr (ab ⟨s_star, hss⟩).1).trans (mul_le_mul_of_nonneg_left (norm_fst_le _) (by positivity))
    have h2 : ‖Db r s_star‖ ≤ C_fwd * ‖ab ⟨s_star, hss⟩‖ := by
      dsimp only [Db]; rw [hp]
      exact (hCfwd_le r hr (ab ⟨s_star, hss⟩).2).trans (mul_le_mul_of_nonneg_left (norm_snd_le _) (by positivity))
    have hsq : √(En r s_star) ≤ 2 * C_fwd * ‖ab ⟨s_star, hss⟩‖ := by
      refine (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).1 ?_
      rw [sq_sqrt (hEn_nn r s_star)]; dsimp only [En]
      have ha : ‖Da r s_star‖ ^ 2 ≤ (C_fwd * ‖ab ⟨s_star, hss⟩‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hb : ‖Db r s_star‖ ^ 2 ≤ (C_fwd * ‖ab ⟨s_star, hss⟩‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith
    calc √(En r s_star) / wt s_star ≤ (2 * C_fwd * ‖ab ⟨s_star, hss⟩‖) / wt s_star :=
          div_le_div_of_nonneg_right hsq (hω_pos s_star hss).le
      _ = 2 * C_fwd * B_init := by dsimp [B_init]; ring
  -- Cauchy-Schwarz helper for `|2 ⟪a, Ra⟫ + 2 ⟪b, Rb⟫| ≤ 2 √(‖a‖² + ‖b‖²) * (‖Ra‖ + ‖Rb‖)`
  have hcs2 : ∀ (x y rx ry : L2E S.P.lo S.P.hi),
      |2 * ⟪x, rx⟫ + 2 * ⟪y, ry⟫| ≤ 2 * √(‖x‖ ^ 2 + ‖y‖ ^ 2) * (‖rx‖ + ‖ry‖) := fun x y rx ry => by
    have hx : ‖x‖ ≤ √(‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      nth_rw 1 [← sqrt_sq (norm_nonneg x)]; exact sqrt_le_sqrt (by linarith [sq_nonneg ‖y‖])
    have hy : ‖y‖ ≤ √(‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      nth_rw 1 [← sqrt_sq (norm_nonneg y)]; exact sqrt_le_sqrt (by linarith [sq_nonneg ‖x‖])
    calc |2 * ⟪x, rx⟫ + 2 * ⟪y, ry⟫|
        ≤ |2 * ⟪x, rx⟫| + |2 * ⟪y, ry⟫| := abs_add_le _ _
      _ = 2 * |⟪x, rx⟫| + 2 * |⟪y, ry⟫| := by rw [abs_mul, abs_mul, abs_of_pos two_pos]
      _ ≤ 2 * (‖x‖ * ‖rx‖) + 2 * (‖y‖ * ‖ry‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) two_pos.le)
            (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) two_pos.le)
      _ ≤ 2 * (√(‖x‖ ^ 2 + ‖y‖ ^ 2) * ‖rx‖) + 2 * (√(‖x‖ ^ 2 + ‖y‖ ^ 2) * ‖ry‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (norm_nonneg _)) two_pos.le)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy (norm_nonneg _)) two_pos.le)
      _ = 2 * √(‖x‖ ^ 2 + ‖y‖ ^ 2) * (‖rx‖ + ‖ry‖) := by ring
  -- Base case `r = 0`: `u 0 ≤ C_0 * (B_init + S_tot)`
  have hbase : u 0 ≤ C_0 * (B_init + S_tot) := by
    obtain ⟨t0, ht0, htu0⟩ := hu_att 0 (Nat.zero_le j)
    rw [← htu0]
    let rhs0 : ℝ → ℝ := fun t =>
      2 * Mφ0 * (‖toPair1CLM hS j (ab (proj t))‖ + ‖toPair2CLM hS j (ab (proj t))‖) + 2 * C_fwd * ‖F t‖
    have hrhs0_cont : ContinuousOn rhs0 I :=
      (continuousOn_const.mul
        ((((toPair1CLM hS j).continuous.comp (ab.continuous.comp continuous_projIcc)).norm).add
         (((toPair2CLM hS j).continuous.comp (ab.continuous.comp continuous_projIcc)).norm)).continuousOn).add
      (continuousOn_const.mul hF_cont.norm)
    have h1 := hEn_two_sided 0 (Nat.zero_le j) rhs0 hrhs0_cont (fun t _ => by dsimp [rhs0]; positivity)
      (fun t ht => by
        obtain ⟨Ra, Rb, heq, hbd0, _⟩ := hE'_cancel 0 (Nat.zero_le j) t ht
        rw [heq]
        exact (hcs2 (Da 0 t) (Db 0 t) Ra Rb).trans
          (mul_le_mul_of_nonneg_left (hbd0 rfl) (by positivity))) t0 ht0
    have hint_le : (∫ t in s_a..s_b, rhs0 t / wt t) ≤ C_0 * S_tot := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hsab
        ((hrhs0_cont.div hω_cont fun t ht => (hω_pos t ht).ne').intervalIntegrable_of_Icc (μ := volume) hsab)
        ((continuousOn_const.mul ((((toPair1CLM hS j).continuous.comp (ab.continuous.comp continuous_projIcc)).norm.continuousOn.add
          ((toPair2CLM hS j).continuous.comp (ab.continuous.comp continuous_projIcc)).norm.continuousOn).add
          hF_cont.norm |>.div hω_cont fun t ht => (hω_pos t ht).ne')).intervalIntegrable_of_Icc (μ := volume) hsab)
        fun t ht => ?_
      rw [mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (hω_pos t ht).le
      have hC0_1 : 2 * Mφ0 ≤ C_0 := by
        have hCf_nn : 0 ≤ C_fwd := by dsimp [C_fwd]; positivity
        dsimp [C_0]; linarith [le_max_right Mφ 0]
      have hC0_2 : 2 * C_fwd ≤ C_0 := by dsimp [C_0]; linarith [le_max_right Mφ 0]
      set p1 := ‖toPair1CLM hS j (ab (proj t))‖
      set p2 := ‖toPair2CLM hS j (ab (proj t))‖
      set pf := ‖F t‖
      calc 2 * Mφ0 * (p1 + p2) + 2 * C_fwd * pf
          ≤ C_0 * (p1 + p2) + C_0 * pf := add_le_add
            (mul_le_mul_of_nonneg_right hC0_1 (by positivity))
            (mul_le_mul_of_nonneg_right hC0_2 (by positivity))
        _ = C_0 * (p1 + p2 + pf) := by ring
    have h0_init := hinit_r 0 (Nat.zero_le j)
    have h2Cf : 2 * C_fwd ≤ C_0 := by dsimp [C_0]; linarith [le_max_right Mφ 0]
    calc √(En 0 t0) / wt t0 ≤ √(En 0 s_star) / wt s_star + ∫ t in s_a..s_b, rhs0 t / wt t := h1
      _ ≤ 2 * C_fwd * B_init + C_0 * S_tot := add_le_add h0_init hint_le
      _ ≤ C_0 * B_init + C_0 * S_tot := add_le_add (mul_le_mul_of_nonneg_right h2Cf hBinit_nn) le_rfl
      _ = C_0 * (B_init + S_tot) := by ring
  -- Step `1 ≤ r ≤ j`: `u r ≤ (C_step * (1 + J_int)) * (B_init + S_tot + ∑ k < r, u k)`
  let uTrunc : ℕ → ℝ := fun r => if r ≤ j then u r else 0
  have hstep : ∀ r, 1 ≤ r →
      uTrunc r ≤ (C_step * (1 + J_int)) * (B_init + S_tot + ∑ k ∈ Finset.range r, uTrunc k) := by
    intro r hr1
    by_cases hrj : r ≤ j
    · simp only [uTrunc, hrj, ↓reduceIte]
      obtain ⟨tr, htr, htur⟩ := hu_att r hrj
      rw [← htur]
      let rhsR : ℝ → ℝ := fun t =>
        2 * C_bin * (M_U + M_p) * (κ t * (1 + B t)) * (∑ k ∈ Finset.range r, √(En k t)) + 2 * C_fwd * ‖F t‖
      have hrhsR_cont : ContinuousOn rhsR I := by
        have hsum_cont : ContinuousOn (fun t => ∑ k ∈ Finset.range r, √(En k t)) I := by
          induction Finset.range r using Finset.induction with
          | empty => simpa using continuousOn_const
          | insert a s ha ih =>
              simp only [Finset.sum_insert ha]
              exact (continuous_sqrt.comp_continuousOn (hEn_cont a)).add ih
        exact ((continuousOn_const.mul (hκ_cont.mul (continuousOn_const.add hB_cont))).mul
          hsum_cont).add (continuousOn_const.mul hF_cont.norm)
      have h1 := hEn_two_sided r hrj rhsR hrhsR_cont (fun t ht => by
        dsimp [rhsR]
        exact add_nonneg (mul_nonneg (mul_nonneg (by dsimp [C_bin]; positivity)
          (mul_nonneg (hκ_pos t ht).le (by linarith [hB_nn t ht])))
          (Finset.sum_nonneg fun _ _ => sqrt_nonneg _)) (by positivity))
        (fun t ht => by
          obtain ⟨Ra, Rb, heq, _, hbdR⟩ := hE'_cancel r hrj t ht
          rw [heq]
          exact (hcs2 (Da r t) (Db r t) Ra Rb).trans
            (mul_le_mul_of_nonneg_left (hbdR hr1) (by positivity))) tr htr
      have hint_le : (∫ t in s_a..s_b, rhsR t / wt t) ≤
          2 * C_bin * (M_U + M_p) * J_int * (∑ k ∈ Finset.range r, uTrunc k) + 2 * C_fwd * S_tot := by
        have hdom_cont : ContinuousOn (fun t =>
            (2 * C_bin * (M_U + M_p) * (∑ k ∈ Finset.range r, uTrunc k)) * (κ t * (1 + B t)) +
            (2 * C_fwd) * ((‖toPair1CLM hS j (ab (proj t))‖ + ‖toPair2CLM hS j (ab (proj t))‖ + ‖F t‖) / wt t)) I :=
          (continuousOn_const.mul (hκ_cont.mul (continuousOn_const.add hB_cont))).add
            (continuousOn_const.mul ((((toPair1CLM hS j).continuous.comp (ab.continuous.comp continuous_projIcc)).norm.continuousOn.add
              ((toPair2CLM hS j).continuous.comp (ab.continuous.comp continuous_projIcc)).norm.continuousOn).add
              hF_cont.norm |>.div hω_cont fun t ht => (hω_pos t ht).ne'))
        have hpt_le : ∀ t ∈ I, rhsR t / wt t ≤
            (2 * C_bin * (M_U + M_p) * (∑ k ∈ Finset.range r, uTrunc k)) * (κ t * (1 + B t)) +
            (2 * C_fwd) * ((‖toPair1CLM hS j (ab (proj t))‖ + ‖toPair2CLM hS j (ab (proj t))‖ + ‖F t‖) / wt t) := by
          intro t ht
          have hsum_u : (∑ k ∈ Finset.range r, √(En k t)) / wt t ≤ ∑ k ∈ Finset.range r, uTrunc k := by
            rw [Finset.sum_div]
            refine Finset.sum_le_sum fun k hk => ?_
            have hkj : k ≤ j := by have := Finset.mem_range.1 hk; omega
            simp only [uTrunc, hkj, ↓reduceIte]
            exact hu_le k t ht
          have hωt := hω_pos t ht
          have hκB_nn : 0 ≤ κ t * (1 + B t) := mul_nonneg (hκ_pos t ht).le (by linarith [hB_nn t ht])
          dsimp only [rhsR]
          rw [add_div]
          refine add_le_add ?_ ?_
          · calc 2 * C_bin * (M_U + M_p) * (κ t * (1 + B t)) * (∑ k ∈ Finset.range r, √(En k t)) / wt t
                = 2 * C_bin * (M_U + M_p) * (κ t * (1 + B t)) * ((∑ k ∈ Finset.range r, √(En k t)) / wt t) := by ring
              _ ≤ 2 * C_bin * (M_U + M_p) * (κ t * (1 + B t)) * (∑ k ∈ Finset.range r, uTrunc k) :=
                  mul_le_mul_of_nonneg_left hsum_u (by dsimp [C_bin]; positivity)
              _ = (2 * C_bin * (M_U + M_p) * (∑ k ∈ Finset.range r, uTrunc k)) * (κ t * (1 + B t)) := by ring
          · rw [mul_div_assoc]
            refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hωt.le) (by positivity)
            linarith [norm_nonneg (toPair1CLM hS j (ab (proj t))), norm_nonneg (toPair2CLM hS j (ab (proj t)))]
        have hint_mono := intervalIntegral.integral_mono_on hsab
          ((hrhsR_cont.div hω_cont fun t ht => (hω_pos t ht).ne').intervalIntegrable_of_Icc (μ := volume) hsab)
          (hdom_cont.intervalIntegrable_of_Icc (μ := volume) hsab) hpt_le
        have hdom_eval : (∫ t in s_a..s_b,
              ((2 * C_bin * (M_U + M_p) * (∑ k ∈ Finset.range r, uTrunc k)) * (κ t * (1 + B t)) +
               (2 * C_fwd) * ((‖toPair1CLM hS j (ab (proj t))‖ + ‖toPair2CLM hS j (ab (proj t))‖ + ‖F t‖) / wt t))) =
            2 * C_bin * (M_U + M_p) * J_int * (∑ k ∈ Finset.range r, uTrunc k) + 2 * C_fwd * S_tot := by
          have hf1 : IntervalIntegrable
              (fun t => (2 * C_bin * (M_U + M_p) * (∑ k ∈ Finset.range r, uTrunc k)) * (κ t * (1 + B t)))
              volume s_a s_b :=
            (continuousOn_const.mul (hκ_cont.mul (continuousOn_const.add hB_cont))).intervalIntegrable_of_Icc (μ := volume) hsab
          have hf2 : IntervalIntegrable
              (fun t => (2 * C_fwd) *
                ((‖toPair1CLM hS j (ab (proj t))‖ + ‖toPair2CLM hS j (ab (proj t))‖ + ‖F t‖) / wt t))
              volume s_a s_b :=
            (continuousOn_const.mul ((((toPair1CLM hS j).continuous.comp (ab.continuous.comp continuous_projIcc)).norm.continuousOn.add
              ((toPair2CLM hS j).continuous.comp (ab.continuous.comp continuous_projIcc)).norm.continuousOn).add
              hF_cont.norm |>.div hω_cont fun t ht => (hω_pos t ht).ne')).intervalIntegrable_of_Icc (μ := volume) hsab
          rw [intervalIntegral.integral_add hf1 hf2,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          dsimp only [J_int, S_tot]; ring
        exact hint_mono.trans_eq hdom_eval
      have hr_init := hinit_r r hrj
      have hsu_nn : 0 ≤ ∑ k ∈ Finset.range r, uTrunc k :=
        Finset.sum_nonneg fun k _ => by dsimp [uTrunc]; split_ifs <;> [exact hu_nn k; exact le_rfl]
      have hMpU_nn : 0 ≤ 2 * C_bin * (M_U + M_p) := by dsimp [C_bin]; positivity
      have hCf_nn : 0 ≤ C_fwd := by dsimp [C_fwd]; positivity
      have hC1 : 2 * C_fwd ≤ C_step * (1 + J_int) := by
        dsimp [C_step]; nlinarith [hJ_nn, hMpU_nn, hCf_nn]
      have hC2 : 2 * C_bin * (M_U + M_p) * J_int ≤ C_step * (1 + J_int) := by
        dsimp [C_step]; nlinarith [hJ_nn, hMpU_nn, hCf_nn]
      calc √(En r tr) / wt tr ≤ √(En r s_star) / wt s_star + ∫ t in s_a..s_b, rhsR t / wt t := h1
        _ ≤ 2 * C_fwd * B_init + (2 * C_bin * (M_U + M_p) * J_int * (∑ k ∈ Finset.range r, uTrunc k) + 2 * C_fwd * S_tot) :=
            add_le_add hr_init hint_le
        _ ≤ (C_step * (1 + J_int)) * B_init + (C_step * (1 + J_int)) * S_tot +
            (C_step * (1 + J_int)) * (∑ k ∈ Finset.range r, uTrunc k) := by
            have ha := mul_le_mul_of_nonneg_right hC1 hBinit_nn
            have hb := mul_le_mul_of_nonneg_right hC1 hStot_nn
            have hc := mul_le_mul_of_nonneg_right hC2 hsu_nn
            linarith
        _ = (C_step * (1 + J_int)) * (B_init + S_tot + ∑ k ∈ Finset.range r, uTrunc k) := by ring
    · simp only [uTrunc, hrj, ↓reduceIte]
      have hsu_nn : 0 ≤ ∑ k ∈ Finset.range r, uTrunc k :=
        Finset.sum_nonneg fun k _ => by dsimp [uTrunc]; split_ifs <;> [exact hu_nn k; exact le_rfl]
      exact mul_nonneg (by dsimp [C_step, C_bin]; positivity) (by linarith)
  -- Apply `WeightAlign.vertical_recovery_induction`!
  have hind := vertical_recovery_induction (u := uTrunc) (S := fun _ => S_tot)
    (A₀ := C_0) (A_step := C_step * (1 + J_int)) (B := B_init)
    (by dsimp [C_0]; linarith [le_max_right Mφ 0, show (0 : ℝ) ≤ C_fwd by dsimp [C_fwd]; positivity])
    (by
      have hMpU_nn : 0 ≤ 2 * C_bin * (M_U + M_p) := by dsimp [C_bin]; positivity
      have hCf_nn : 0 ≤ C_fwd := by dsimp [C_fwd]; positivity
      dsimp [C_step]; nlinarith [hJ_nn, hMpU_nn, hCf_nn])
    hBinit_nn
    (fun r => by dsimp [uTrunc]; split_ifs <;> [exact hu_nn r; exact le_rfl])
    (fun _ => hStot_nn)
    (by simpa [uTrunc, Nat.zero_le] using hbase)
    hstep
  -- Assemble `‖ab s_eval‖ / wt s_eval` via `H1D.norm_le_sum_derivL2`!
  have hpow_le : ∀ r ≤ j, (3 * (C_step * (1 + J_int))) ^ r ≤ (3 * C_step) ^ j * (1 + J_int) ^ j := by
    intro r hr
    rw [← mul_assoc, mul_pow]
    have hMpU_nn : 0 ≤ 2 * C_bin * (M_U + M_p) := by dsimp [C_bin]; positivity
    have hCf_nn : 0 ≤ C_fwd := by dsimp [C_fwd]; positivity
    have h3C : 1 ≤ 3 * C_step := by dsimp [C_step]; nlinarith [hMpU_nn, hCf_nn]
    have h1J : 1 ≤ 1 + J_int := by linarith
    exact mul_le_mul (pow_le_pow_right₀ h3C hr) (pow_le_pow_right₀ h1J hr) (by positivity) (by positivity)
  have hcomp_bd : ∀ (u_comp : H1D S.P.lo S.P.hi j),
      (∀ r : Fin (j + 1), ‖H1D.derivL2CLM hlo hlt j r.1 u_comp‖ ≤ √(En r.1 s_eval)) →
      ‖u_comp‖ / wt s_eval ≤ K_j * (1 + J_int) ^ j * (B_init + S_tot) := by
    intro u_comp hcomp
    have hωs := hω_pos s_eval s_eval.2
    have h1 := hC_rev u_comp
    have hsum : (∑ r : Fin (j + 1), ‖H1D.derivL2CLM hlo hlt j r.1 u_comp‖) / wt s_eval ≤
        ((j : ℝ) + 1) * ((3 * C_step) ^ j * (1 + J_int) ^ j * C_0 * (((j : ℝ) + 1) * (B_init + S_tot))) := by
      rw [Finset.sum_div]
      calc ∑ r : Fin (j + 1), ‖H1D.derivL2CLM hlo hlt j r.1 u_comp‖ / wt s_eval
          ≤ ∑ r : Fin (j + 1), uTrunc r.1 := Finset.sum_le_sum fun r _ => by
            have hrj : r.1 ≤ j := Nat.lt_succ_iff.1 r.2
            simp only [uTrunc, hrj, ↓reduceIte]
            exact (div_le_div_of_nonneg_right (hcomp r) hωs.le).trans (hu_le r.1 s_eval s_eval.2)
        _ ≤ ∑ r : Fin (j + 1), ((3 * C_step) ^ j * (1 + J_int) ^ j * C_0 * (((j : ℝ) + 1) * (B_init + S_tot))) := by
            refine Finset.sum_le_sum fun r _ => ?_
            have hrj : r.1 ≤ j := Nat.lt_succ_iff.1 r.2
            have hr_ind := hind r.1
            have hsumS : (∑ _ ∈ Finset.range (r.1 + 1), S_tot) ≤ ((j : ℝ) + 1) * S_tot := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r.1 + 1 ≤ j + 1)) hStot_nn
            have hBS : B_init + ∑ _ ∈ Finset.range (r.1 + 1), S_tot ≤ ((j : ℝ) + 1) * (B_init + S_tot) := by
              have h1j : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
              nlinarith
            calc uTrunc r.1 ≤ (3 * (C_step * (1 + J_int))) ^ r.1 * C_0 * (B_init + ∑ _ ∈ Finset.range (r.1 + 1), S_tot) := hr_ind
              _ ≤ ((3 * C_step) ^ j * (1 + J_int) ^ j) * C_0 * (((j : ℝ) + 1) * (B_init + S_tot)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (hpow_le r.1 hrj) (by dsimp [C_0]; positivity))
                    hBS (by positivity) (by dsimp [C_step, C_0, C_bin, C_fwd]; positivity)
        _ = ((j : ℝ) + 1) * ((3 * C_step) ^ j * (1 + J_int) ^ j * C_0 * (((j : ℝ) + 1) * (B_init + S_tot))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have hK_ge : C_rev * (((j : ℝ) + 1) * (3 * C_step) ^ j * C_0 * ((j : ℝ) + 1)) ≤ K_j := by
      dsimp only [K_j]
      have hpos_rest : 0 ≤ ((j : ℝ) + 1) * (3 * C_step) ^ j * C_0 * ((j : ℝ) + 1) := by
        dsimp [C_step, C_0, C_bin, C_fwd]; positivity
      nlinarith
    calc ‖u_comp‖ / wt s_eval
        ≤ (C_rev * ∑ r : Fin (j + 1), ‖H1D.derivL2CLM hlo hlt j r.1 u_comp‖) / wt s_eval :=
          div_le_div_of_nonneg_right h1 hωs.le
      _ = C_rev * ((∑ r : Fin (j + 1), ‖H1D.derivL2CLM hlo hlt j r.1 u_comp‖) / wt s_eval) := by ring
      _ ≤ C_rev * (((j : ℝ) + 1) * ((3 * C_step) ^ j * (1 + J_int) ^ j * C_0 * (((j : ℝ) + 1) * (B_init + S_tot)))) :=
          mul_le_mul_of_nonneg_left hsum hC_rev_nn
      _ = (C_rev * (((j : ℝ) + 1) * (3 * C_step) ^ j * C_0 * ((j : ℝ) + 1))) * ((1 + J_int) ^ j * (B_init + S_tot)) := by ring
      _ ≤ K_j * ((1 + J_int) ^ j * (B_init + S_tot)) :=
          mul_le_mul_of_nonneg_right hK_ge (by positivity)
      _ = K_j * (1 + J_int) ^ j * (B_init + S_tot) := by ring
  have hp_eval : proj s_eval = s_eval := Set.projIcc_of_mem hsab s_eval.2
  rw [Prod.norm_def, div_le_iff₀ (hω_pos s_eval s_eval.2)]
  refine max_le ?_ ?_
  · rw [← div_le_iff₀ (hω_pos s_eval s_eval.2)]
    refine hcomp_bd (ab s_eval).1 fun r => ?_
    nth_rw 1 [← sqrt_sq (norm_nonneg _)]; apply sqrt_le_sqrt
    dsimp only [En, Da]; rw [hp_eval]; linarith [sq_nonneg ‖Db r.1 s_eval‖]
  · rw [← div_le_iff₀ (hω_pos s_eval s_eval.2)]
    refine hcomp_bd (ab s_eval).2 fun r => ?_
    nth_rw 1 [← sqrt_sq (norm_nonneg _)]; apply sqrt_le_sqrt
    dsimp only [En, Db]; rw [hp_eval]; linarith [sq_nonneg ‖Da r.1 s_eval‖]

/-! ### Part 4: 1-derivative gain for `gkerConvH1D` and uniform `H^j(E)` eigenfunction lift (`sqg.tex` l.1827, `(e:lift)`) -/

/-- Auxiliary `MemLp` on `symE lo hi` from `ContinuousOn`. -/
private lemma memLp_two_of_continuousOn_symE {lo hi : ℝ} (hlo : 0 < lo) {f : ℝ → ℝ}
    (hf : ContinuousOn f (symE lo hi)) :
    MemLp f 2 (volume.restrict (symE lo hi)) := by
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
  obtain ⟨M, hM⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn hf
  refine MemLp.of_bound (hf.aestronglyMeasurable (measurableSet_symE hlo)) M ?_
  filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
  exact hM y hy

/-- Continuity on `symE lo hi` of the convolution `y ↦ ∫ t in symE lo hi, gkerRaw κ (y - t) * h t`
for any `h ∈ L2E lo hi` (via `GkerReg.gkerConv_sup_and_holder`). -/
private lemma gkerConv_L2E_continuousOn {lo hi κ : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hκ : 0 < κ)
    (h : L2E lo hi) :
    ContinuousOn (fun y => ∫ t in symE lo hi, gkerRaw κ (y - t) * (h : ℝ → ℝ) t) (symE lo hi) := by
  have hhi : 0 < hi := lt_trans hlo hlt
  obtain ⟨C_R, hCR_pos, hCR⟩ := gkerConv_sup_and_holder hhi
  set g : ℝ → ℝ := (symE lo hi).indicator (h : ℝ → ℝ)
  have hsub : symE lo hi ⊆ Icc (-hi) hi := fun y hy => abs_le.1 hy.2
  have hg_supp : ∀ y, y ∉ Icc (-hi) hi → g y = 0 := fun y hy =>
    Set.indicator_of_notMem (fun hmem => hy (hsub hmem)) _
  have hg_memLp : MemLp g 2 (volume.restrict (Icc (-hi) hi)) := by
    have h1 : MemLp g 2 volume :=
      (memLp_indicator_iff_restrict (measurableSet_symE hlo).nullMeasurableSet).2 (Lp.memLp h)
    exact h1.restrict (Icc (-hi) hi)
  have hhol := (hCR κ g hκ hg_supp hg_memLp).2
  have heq_conv : ∀ y : ℝ, gkerConv κ g y = ∫ t in symE lo hi, gkerRaw κ (y - t) * (h : ℝ → ℝ) t := by
    intro y
    unfold gkerConv
    rw [← integral_indicator (measurableSet_symE hlo)]
    congr 1; ext t
    dsimp only [g]; by_cases ht : t ∈ symE lo hi <;> simp [ht]
  set M : ℝ := C_R * (1 + κ ^ (-(1 / 8 : ℝ))) * √(∫ y in Icc (-hi) hi, g y ^ 2)
  have hM_nn : 0 ≤ M := by positivity
  rw [Metric.continuousOn_iff]
  intro y₀ hy₀ ε hε
  set δ : ℝ := (ε / (M + 1)) ^ (8 / 3 : ℝ)
  have hδ : 0 < δ := rpow_pos_of_pos (div_pos hε (by linarith)) _
  refine ⟨δ, hδ, fun y hy hdist => ?_⟩
  rw [Real.dist_eq, ← heq_conv y, ← heq_conv y₀]
  have h1 := hhol y (hsub hy) y₀ (hsub hy₀)
  have hdist' : |y - y₀| < δ := by rwa [Real.dist_eq] at hdist
  have hpow : |y - y₀| ^ (3 / 8 : ℝ) < ε / (M + 1) := by
    calc |y - y₀| ^ (3 / 8 : ℝ) < δ ^ (3 / 8 : ℝ) :=
          rpow_lt_rpow (abs_nonneg _) hdist' (by norm_num)
      _ = (ε / (M + 1)) ^ ((8 / 3 : ℝ) * (3 / 8 : ℝ)) := by
          dsimp only [δ]; rw [← rpow_mul (div_nonneg hε.le (by linarith))]
      _ = ε / (M + 1) := by norm_num
  calc |gkerConv κ g y - gkerConv κ g y₀|
      ≤ M * |y - y₀| ^ (3 / 8 : ℝ) := h1
    _ ≤ (M + 1) * |y - y₀| ^ (3 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (rpow_nonneg (abs_nonneg _) _)
    _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hpow (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Integration-by-parts duality bound for `G_κ h` against `deriv φ` (`φ : IsTest1D lo hi`):
`|∫_{symE} (G_κ h)(y) * φ'(y) dy| ≤ ‖h‖_{L²(symE)} * √(∫_{symE} φ(y)² dy)` — **independent of `κ > 0`**!
Proved directly from `gkerConv_deriv_L2_le` (`GkerTriangular.lean`) + Fubini + Cauchy–Schwarz. -/
private lemma gkerConv_L2E_ibp_deriv_bound {lo hi κ : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hκ : 0 < κ)
    (h : L2E lo hi) {φ : ℝ → ℝ} (hφ : IsTest1D lo hi φ) :
    |∫ y in symE lo hi, (∫ t in symE lo hi, gkerRaw κ (y - t) * (h : ℝ → ℝ) t) * deriv φ y| ≤
      ‖h‖ * √(∫ y in symE lo hi, φ y ^ 2) := by
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
  have hφ_cd := hφ.1
  have hφ_d_cd : ContDiff ℝ ∞ (deriv φ) := hφ.deriv.1
  have hφ_z : ∀ y, y ∉ symE lo hi → φ y = 0 := by
    obtain ⟨_, δ, hδ, hsupp⟩ := hφ
    intro y hy
    apply hsupp y
    by_cases h1 : |y| < lo
    · exact Or.inl (by linarith)
    · push Not at h1
      have h2 : hi < |y| := by
        by_contra hle; push Not at hle; exact hy ⟨h1, hle⟩
      exact Or.inr (by linarith)
  have hφ_d_z : ∀ y, y ∉ symE lo hi → deriv φ y = 0 := by
    obtain ⟨_, δ, hδ, hsupp⟩ := hφ.deriv
    intro y hy
    apply hsupp y
    by_cases h1 : |y| < lo
    · exact Or.inl (by linarith)
    · push Not at h1
      have h2 : hi < |y| := by
        by_contra hle; push Not at hle; exact hy ⟨h1, hle⟩
      exact Or.inr (by linarith)
  have hφ_int : ∀ y : ℝ, φ y = ∫ t in (-hi)..y, (symE lo hi).indicator (deriv φ) t := by
    intro y
    have hcongr : (∫ t in (-hi)..y, (symE lo hi).indicator (deriv φ) t) = ∫ t in (-hi)..y, deriv φ t := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      by_cases ht : t ∈ symE lo hi
      · simp [ht]
      · simp [ht, hφ_d_z t ht]
    rw [hcongr, intervalIntegral.integral_deriv_eq_sub (fun x _ => (hφ_cd.differentiable (by simp)).differentiableAt)
      (hφ_d_cd.continuous.intervalIntegrable _ _)]
    have hnhi : φ (-hi) = 0 := by
      obtain ⟨_, δ, hδ, hsupp⟩ := hφ
      exact hsupp (-hi) (Or.inr (by rw [abs_neg, abs_of_pos (lt_trans hlo hlt)]; linarith))
    rw [hnhi, sub_zero]
  have hφ_d_memLp : MemLp (deriv φ) 2 (volume.restrict (symE lo hi)) :=
    memLp_two_of_continuousOn_symE hlo hφ_d_cd.continuous.continuousOn
  have hL2_phi := gkerConv_deriv_L2_le hlo hlt hκ hφ_d_memLp hφ_cd.continuous hφ_z hφ_int
  have hg_meas : Measurable (gkerRaw κ) := by
    have heq : gkerRaw κ = fun v => (2 * π)⁻¹ * SQG.KernelAux.gkerRaw κ v := rfl
    rw [heq]; exact (SQG.gkerRaw_measurable κ).const_mul (2 * π)⁻¹
  -- Fubini swap: `∫ y in symE, (∫ t in symE, gkerRaw κ (y - t) * h t) * φ' y = ∫ t in symE, h t * (∫ y in symE, gkerRaw κ (t - y) * φ' y)`
  obtain ⟨Mφ', hMφ'⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn hφ_d_cd.continuous.continuousOn
  set M0 : ℝ := max Mφ' 0
  have hM0_bd : ∀ y ∈ symE lo hi, |deriv φ y| ≤ M0 := fun y hy =>
    (show |deriv φ y| ≤ Mφ' by simpa [Real.norm_eq_abs] using hMφ' y hy).trans (le_max_left _ _)
  have hprod_int : Integrable (fun p : ℝ × ℝ => gkerRaw κ (p.1 - p.2) * (h : ℝ → ℝ) p.2 * deriv φ p.1)
      ((volume.restrict (symE lo hi)).prod (volume.restrict (symE lo hi))) := by
    rw [MeasureTheory.integrable_prod_iff']
    · constructor
      · filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with t _
        have hg_int_y : IntegrableOn (fun y => gkerRaw κ (y - t)) (symE lo hi) volume :=
          ((gkerRaw_L1_integral hκ).1.comp_sub_right t).integrableOn
        refine (hg_int_y.const_mul (M0 * |(h : ℝ → ℝ) t|)).mono'
          (((hg_meas.comp (measurable_id.sub measurable_const)).aestronglyMeasurable.mul
            aestronglyMeasurable_const).mul hφ_d_cd.continuous.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gkerRaw_nonneg κ _)]
        have hle := hM0_bd y hy
        have hgn := gkerRaw_nonneg κ (y - t)
        have h1 : gkerRaw κ (y - t) * |(h : ℝ → ℝ) t| * |deriv φ y| ≤
            gkerRaw κ (y - t) * |(h : ℝ → ℝ) t| * M0 :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg hgn (abs_nonneg _))
        linarith
      · have hL1 := (gkerRaw_L1_integral hκ).1
        have hdom_t : ∀ t ∈ symE lo hi, (∫ y in symE lo hi, ‖gkerRaw κ (y - t) * (h : ℝ → ℝ) t * deriv φ y‖) ≤
            (M0 * κ⁻¹) * |(h : ℝ → ℝ) t| := by
          intro t _
          have h1 : ∀ y ∈ symE lo hi, ‖gkerRaw κ (y - t) * (h : ℝ → ℝ) t * deriv φ y‖ ≤
              (M0 * |(h : ℝ → ℝ) t|) * gkerRaw κ (y - t) := fun y hy => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gkerRaw_nonneg κ _)]
            have hle := hM0_bd y hy
            have hgn := gkerRaw_nonneg κ (y - t)
            have hle2 : gkerRaw κ (y - t) * |(h : ℝ → ℝ) t| * |deriv φ y| ≤
                gkerRaw κ (y - t) * |(h : ℝ → ℝ) t| * M0 :=
              mul_le_mul_of_nonneg_left hle (mul_nonneg hgn (abs_nonneg _))
            linarith
          have hg_int_y : IntegrableOn (fun y => gkerRaw κ (y - t)) (symE lo hi) volume :=
            (hL1.comp_sub_right t).integrableOn
          have hnorm_int : IntegrableOn (fun y => ‖gkerRaw κ (y - t) * (h : ℝ → ℝ) t * deriv φ y‖) (symE lo hi) volume :=
            (hg_int_y.const_mul (M0 * |(h : ℝ → ℝ) t|)).mono'
              (((hg_meas.comp (measurable_id.sub measurable_const)).aestronglyMeasurable.mul
                aestronglyMeasurable_const |>.mul hφ_d_cd.continuous.aestronglyMeasurable).norm)
              (by filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
                  rw [norm_norm]; exact h1 y hy)
          calc (∫ y in symE lo hi, ‖gkerRaw κ (y - t) * (h : ℝ → ℝ) t * deriv φ y‖)
              ≤ ∫ y in symE lo hi, (M0 * |(h : ℝ → ℝ) t|) * gkerRaw κ (y - t) :=
                setIntegral_mono_on hnorm_int (hg_int_y.const_mul _) (measurableSet_symE hlo) h1
            _ = (M0 * |(h : ℝ → ℝ) t|) * ∫ y in symE lo hi, gkerRaw κ (y - t) := integral_const_mul _ _
            _ ≤ (M0 * |(h : ℝ → ℝ) t|) * ∫ y : ℝ, gkerRaw κ (y - t) :=
                mul_le_mul_of_nonneg_left
                  (setIntegral_le_integral (hL1.comp_sub_right t) (Eventually.of_forall fun _ => gkerRaw_nonneg κ _))
                  (by positivity)
            _ = (M0 * |(h : ℝ → ℝ) t|) * κ⁻¹ := by
                rw [integral_sub_right_eq_self (gkerRaw κ) t, (gkerRaw_L1_integral hκ).2]
            _ = (M0 * κ⁻¹) * |(h : ℝ → ℝ) t| := by ring
        have hh_int : IntegrableOn (fun t => |(h : ℝ → ℝ) t|) (symE lo hi) volume :=
          ((Lp.memLp h).integrable one_le_two).norm
        refine (hh_int.const_mul (M0 * κ⁻¹)).mono' ?_ ?_
        · have hmeas_norm : AEStronglyMeasurable
              (fun p : ℝ × ℝ => ‖gkerRaw κ (p.2 - p.1) * (h : ℝ → ℝ) p.1 * deriv φ p.2‖)
              ((volume.restrict (symE lo hi)).prod (volume.restrict (symE lo hi))) :=
            ((((hg_meas.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable.mul
              ((Lp.memLp h).aestronglyMeasurable.comp_fst)).mul
              (hφ_d_cd.continuous.aestronglyMeasurable.comp_snd)).norm)
          exact hmeas_norm.integral_prod_right'
        · filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with t ht
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          exact hdom_t t ht
    · exact (((hg_meas.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
        ((Lp.memLp h).aestronglyMeasurable.comp_snd)).mul
        (hφ_d_cd.continuous.aestronglyMeasurable.comp_fst))
  have hswap : (∫ y in symE lo hi, (∫ t in symE lo hi, gkerRaw κ (y - t) * (h : ℝ → ℝ) t) * deriv φ y) =
      ∫ t in symE lo hi, (h : ℝ → ℝ) t * (∫ y in symE lo hi, gkerRaw κ (t - y) * deriv φ y) := by
    have h1 : (∫ y in symE lo hi, (∫ t in symE lo hi, gkerRaw κ (y - t) * (h : ℝ → ℝ) t) * deriv φ y) =
        ∫ y in symE lo hi, ∫ t in symE lo hi, gkerRaw κ (y - t) * (h : ℝ → ℝ) t * deriv φ y := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only; rw [← integral_mul_const]
    rw [h1, MeasureTheory.integral_integral_swap hprod_int]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only; rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    have hsym : gkerRaw κ (y - t) = gkerRaw κ (t - y) := by
      rw [← gkerRaw_neg]; congr 1; ring
    rw [hsym]; ring
  rw [hswap]
  set Gφ' : ℝ → ℝ := fun t => ∫ y in symE lo hi, gkerRaw κ (t - y) * deriv φ y
  have hGφ'_mem_all : MemLp Gφ' 2 volume :=
    (l2_conv_bound (measurableSet_symE hlo) (gkerRaw_L1_integral hκ).1 hφ_d_memLp).2.1
  have hGφ'_mem : MemLp Gφ' 2 (volume.restrict (symE lo hi)) := hGφ'_mem_all.restrict (symE lo hi)
  have hinner : (∫ t in symE lo hi, (h : ℝ → ℝ) t * Gφ' t) = ⟪h, hGφ'_mem.toLp Gφ'⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hGφ'_mem.coeFn_toLp] with t ht
    rw [ht, RCLike.inner_apply, conj_trivial]; ring
  rw [hinner]
  have hnorm_G : ‖hGφ'_mem.toLp Gφ'‖ ≤ √(∫ y in symE lo hi, φ y ^ 2) := by
    refine (sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _)).1 ?_
    rw [sq_sqrt (integral_nonneg fun _ => sq_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
    have hsq_eq : (∫ t in symE lo hi, @inner ℝ _ _ ((hGφ'_mem.toLp Gφ' : ℝ → ℝ) t) ((hGφ'_mem.toLp Gφ' : ℝ → ℝ) t)) =
        ∫ t in symE lo hi, Gφ' t ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hGφ'_mem.coeFn_toLp] with t ht
      rw [ht, RCLike.inner_apply, conj_trivial, sq]
    rw [hsq_eq]
    calc (∫ t in symE lo hi, Gφ' t ^ 2)
        ≤ ∫ t : ℝ, Gφ' t ^ 2 :=
          setIntegral_le_integral hGφ'_mem_all.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)
      _ ≤ ∫ y in symE lo hi, φ y ^ 2 := hL2_phi
  exact (abs_real_inner_le_norm h (hGφ'_mem.toLp Gφ')).trans
    (mul_le_mul_of_nonneg_left hnorm_G (norm_nonneg h))

/-- **1-derivative gain for `gkerConvH1D`:** for any `r : ℕ`, `p ∈ C^∞(ℝ)` vanishing outside
`Ioo (-hi) (-lo) ∪ Ioo lo hi`, `κ > 0`, and `u : H1D lo hi r`, the convolution `G_κ(p u)` lifts
to `w : H1D lo hi (r + 1)` agreeing with `gkerConvH1D r u` under `H1D.inclCLM`, with
`‖w‖_{H1D (r+1)} ≤ C_gain * (1 + κ⁻¹) * ‖u‖_{H1D r}`! -/
theorem gkerConvH1D_gain {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (r : ℕ)
    {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hp_zero : ∀ y, y ∉ Ioo (-hi) (-lo) ∪ Ioo lo hi → p y = 0) :
    ∃ C_gain : ℝ, 0 < C_gain ∧ ∀ {κ : ℝ} (hκ : 0 < κ) (u : H1D lo hi r),
      ∃ w : H1D lo hi (r + 1),
        H1D.inclCLM hlo hlt (Nat.le_succ r) w = gkerConvH1D hlo hlt r hκ p hp u ∧
        (∀ y ∈ symE lo hi,
          H1D.derivRep lo hi (r + 1) w 0 y =
            ∫ t in symE lo hi, gkerRaw κ (y - t) * (p t * H1D.derivRep lo hi r u 0 t)) ∧
        ‖w‖ ≤ C_gain * (1 + κ⁻¹) * ‖u‖ := by
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
  obtain ⟨C_rev, hCrev_nn, hCrev⟩ := H1D.norm_le_sum_derivL2 hlo hlt (r + 1)
  obtain ⟨C_g, hCg_nn, hCg⟩ := gkerConvH1D_opNorm_le hlo hlt r p hp hp_zero
  set C_fwd : ℝ := ∑ k : Fin (r + 1), ‖H1D.derivL2CLM hlo hlt r k.1‖
  have hCfwd_nn : 0 ≤ C_fwd := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set C_top : ℝ := ‖H1D.derivL2CLM hlo hlt r r‖ * ‖H1D.mulSmoothCLM hlo hlt r p hp‖
  have hCtop_nn : 0 ≤ C_top := by positivity
  set C_gain : ℝ := C_rev * (((r : ℝ) + 1) * (C_fwd * C_g) + C_top) + 1
  refine ⟨C_gain, by dsimp [C_gain]; positivity, fun {κ} hκ u => ?_⟩
  set v := gkerConvH1D hlo hlt r hκ p hp u
  set pu := H1D.mulSmoothCLM hlo hlt r p hp u
  set h0 : L2E lo hi := H1D.derivL2CLM hlo hlt r 0 pu
  set hr_L2 : L2E lo hi := H1D.derivL2CLM hlo hlt r r pu
  set f : ℝ → ℝ := fun y => ∫ t in symE lo hi, gkerRaw κ (y - t) * (h0 : ℝ → ℝ) t
  have hf_eq : ∀ y : ℝ, f y = ∫ t in symE lo hi, gkerRaw κ (y - t) * (p t * H1D.derivRep lo hi r u 0 t) := by
    intro y
    refine integral_congr_ae ?_
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le r) pu,
      (H1D.mulSmoothCLM_derivRep hlo hlt r p hp u 0 (Nat.zero_le r)).1] with t ht1 ht2
    rw [ht1, ht2]
    simp [iteratedDeriv_zero]
  have hf_cont : ContinuousOn f (symE lo hi) := gkerConv_L2E_continuousOn hlo hlt hκ h0
  have hv0_ae : H1D.derivRep lo hi r v 0 =ᵐ[volume.restrict (symE lo hi)] f := by
    filter_upwards [(gkerConvH1D_derivRep hlo hlt r hκ p hp hp_zero u 0 (Nat.zero_le r)).1] with y hy
    rw [hy]
    refine integral_congr_ae ?_
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le r) pu] with t ht
    rw [ht]
  have hvr_ae : H1D.derivRep lo hi r v r =ᵐ[volume.restrict (symE lo hi)]
      fun y => ∫ t in symE lo hi, gkerRaw κ (y - t) * (hr_L2 : ℝ → ℝ) t := by
    filter_upwards [(gkerConvH1D_derivRep hlo hlt r hκ p hp hp_zero u r le_rfl).1] with y hy
    rw [hy]
    refine integral_congr_ae ?_
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r r le_rfl pu] with t ht
    rw [ht]
  -- Weak derivative bounds `A : Fin (r + 2) → ℝ`
  let A : Fin (r + 2) → ℝ := fun k =>
    if k.1 ≤ r then ‖H1D.derivL2CLM hlo hlt r k.1 v‖ else ‖hr_L2‖
  have hA_nn : ∀ k, 0 ≤ A k := fun k => by dsimp [A]; split_ifs <;> exact norm_nonneg _
  have hweak : ∀ (k : Fin (r + 2)) (φ : ℝ → ℝ), IsTest1D lo hi φ →
      |∫ y in symE lo hi, f y * iteratedDeriv k.1 φ y| ≤ A k * √(∫ y in symE lo hi, φ y ^ 2) := by
    intro k φ hφ
    have hcongr_f : (∫ y in symE lo hi, f y * iteratedDeriv k.1 φ y) =
        ∫ y in symE lo hi, H1D.derivRep lo hi r v 0 y * iteratedDeriv k.1 φ y := by
      refine integral_congr_ae ?_
      filter_upwards [hv0_ae] with y hy; rw [hy]
    rw [hcongr_f]
    by_cases hkr : k.1 ≤ r
    · simp only [A, hkr, ↓reduceIte]
      rw [H1D.ibp hlo hlt r v k.1 hkr hφ, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hφ_mem : MemLp φ 2 (volume.restrict (symE lo hi)) :=
        memLp_two_of_continuousOn_symE hlo hφ.1.continuous.continuousOn
      have hinner : (∫ y in symE lo hi, H1D.derivRep lo hi r v k.1 y * φ y) =
          ⟪H1D.derivL2CLM hlo hlt r k.1 v, hφ_mem.toLp φ⟫ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r k.1 hkr v, hφ_mem.coeFn_toLp] with y h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial]; ring
      rw [hinner]
      have hnorm_φ : ‖hφ_mem.toLp φ‖ = √(∫ y in symE lo hi, φ y ^ 2) := by
        refine (sq_eq_sq₀ (norm_nonneg _) (sqrt_nonneg _)).1 ?_
        rw [sq_sqrt (integral_nonneg fun _ => sq_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hφ_mem.coeFn_toLp] with y hy
        rw [hy, RCLike.inner_apply, conj_trivial, sq]
      rw [← hnorm_φ]
      exact abs_real_inner_le_norm _ _
    · have hk_eq : k.1 = r + 1 := by omega
      simp only [A, hkr, ↓reduceIte]
      rw [hk_eq, iteratedDeriv_succ', H1D.ibp hlo hlt r v r le_rfl hφ.deriv,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hcongr_r : (∫ y in symE lo hi, H1D.derivRep lo hi r v r y * deriv φ y) =
          ∫ y in symE lo hi, (∫ t in symE lo hi, gkerRaw κ (y - t) * (hr_L2 : ℝ → ℝ) t) * deriv φ y := by
        refine integral_congr_ae ?_
        filter_upwards [hvr_ae] with y hy; rw [hy]
      rw [hcongr_r]
      exact gkerConv_L2E_ibp_deriv_bound hlo hlt hκ hr_L2 hφ
  obtain ⟨w, hw0_ae, hw0_pt, hw_bd⟩ := H1D.exists_of_weak_bounds hlo hlt (r + 1) hf_cont hA_nn hweak
  refine ⟨w, ?_, fun y hy => (hw0_pt (Nat.succ_pos r) y hy).trans (hf_eq y), ?_⟩
  · refine H1D.ext_of_derivL2_zero hlo hlt r ?_
    rw [H1D.derivL2CLM_inclCLM hlo hlt (Nat.le_succ r) 0 (Nat.zero_le r)]
    ext1
    filter_upwards [hw0_ae, H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le r) v, hv0_ae] with y h1 h2 h3
    rw [h1, h2, h3]
  · have hv_norm : ‖v‖ ≤ C_g * (1 + κ⁻¹) * ‖u‖ := by
      have h1 : ‖v‖ ≤ C_g * κ⁻¹ * ‖u‖ :=
        (gkerConvH1D hlo hlt r hκ p hp).le_opNorm u |>.trans (mul_le_mul_of_nonneg_right (hCg hκ) (norm_nonneg u))
      have h2 : κ⁻¹ ≤ 1 + κ⁻¹ := by linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hCg_nn) (norm_nonneg u))
    have hhr_norm : ‖hr_L2‖ ≤ C_top * ‖u‖ := by
      calc ‖hr_L2‖ ≤ ‖H1D.derivL2CLM hlo hlt r r‖ * ‖pu‖ := (H1D.derivL2CLM hlo hlt r r).le_opNorm pu
        _ ≤ ‖H1D.derivL2CLM hlo hlt r r‖ * (‖H1D.mulSmoothCLM hlo hlt r p hp‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left ((H1D.mulSmoothCLM hlo hlt r p hp).le_opNorm u) (norm_nonneg _)
        _ = C_top * ‖u‖ := by dsimp [C_top]; ring
    have hsum_A : (∑ k : Fin (r + 2), A k) ≤ (((r : ℝ) + 1) * (C_fwd * C_g) + C_top) * (1 + κ⁻¹) * ‖u‖ := by
      rw [Fin.sum_univ_castSucc]
      have hlast : A (Fin.last (r + 1)) = ‖hr_L2‖ := by
        dsimp [A]; simp
      have hinit : (∑ k : Fin (r + 1), A k.castSucc) ≤ ((r : ℝ) + 1) * (C_fwd * C_g) * (1 + κ⁻¹) * ‖u‖ := by
        calc (∑ k : Fin (r + 1), A k.castSucc)
            ≤ ∑ _k : Fin (r + 1), (C_fwd * ‖v‖) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hk_le : k.castSucc.1 ≤ r := Nat.lt_succ_iff.1 k.2
              simp only [A, hk_le, ↓reduceIte]
              have hle_sum : ‖H1D.derivL2CLM hlo hlt r k.1‖ ≤ C_fwd :=
                Finset.single_le_sum (f := fun i : Fin (r + 1) => ‖H1D.derivL2CLM hlo hlt r i.1‖)
                  (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
              exact ((H1D.derivL2CLM hlo hlt r k.1).le_opNorm v).trans
                (mul_le_mul_of_nonneg_right hle_sum (norm_nonneg v))
          _ = ((r : ℝ) + 1) * (C_fwd * ‖v‖) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
          _ ≤ ((r : ℝ) + 1) * (C_fwd * (C_g * (1 + κ⁻¹) * ‖u‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_norm hCfwd_nn) (by positivity)
          _ = ((r : ℝ) + 1) * (C_fwd * C_g) * (1 + κ⁻¹) * ‖u‖ := by ring
      rw [hlast]
      have hhr' : ‖hr_L2‖ ≤ C_top * (1 + κ⁻¹) * ‖u‖ :=
        hhr_norm.trans (by
          have hk_nn : 0 ≤ κ⁻¹ := (inv_pos.2 hκ).le
          have hCu_nn : 0 ≤ C_top * ‖u‖ := mul_nonneg hCtop_nn (norm_nonneg u)
          nlinarith)
      linarith
    calc ‖w‖ ≤ C_rev * ∑ k : Fin (r + 2), ‖H1D.derivL2CLM hlo hlt (r + 1) k.1 w‖ := hCrev w
      _ ≤ C_rev * ∑ k : Fin (r + 2), A k :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hw_bd k) hCrev_nn
      _ ≤ C_rev * ((((r : ℝ) + 1) * (C_fwd * C_g) + C_top) * (1 + κ⁻¹) * ‖u‖) :=
          mul_le_mul_of_nonneg_left hsum_A hCrev_nn
      _ ≤ C_gain * (1 + κ⁻¹) * ‖u‖ := by
          have hle : C_rev * (((r : ℝ) + 1) * (C_fwd * C_g) + C_top) ≤ C_gain := by dsimp [C_gain]; linarith
          have : 0 ≤ (1 + κ⁻¹) * ‖u‖ := by positivity
          nlinarith

/-- Helper: `iteratedDeriv (n + 1)` of a constant function is `0`. -/
private lemma iteratedDeriv_const_succ (n : ℕ) (a x : ℝ) :
    iteratedDeriv (n + 1) (fun _ : ℝ => a) x = 0 := by
  rw [iteratedDeriv_succ']
  have h1 : deriv (fun _ : ℝ => a) = fun _ => (0 : ℝ) := by ext t; exact deriv_const t a
  rw [h1]
  clear h1
  induction n generalizing x with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ]; simp [show iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 from funext ih]

/-- Recursive positive monotone constants for `iteratedDeriv_inv_bound`. -/
private def invDerivConst : ℕ → ℝ
  | 0 => 1
  | k + 1 => (2 : ℝ) ^ (k + 1) * invDerivConst k

private lemma invDerivConst_pos : ∀ k : ℕ, 0 < invDerivConst k
  | 0 => zero_lt_one
  | k + 1 => mul_pos (by positivity) (invDerivConst_pos k)

private lemma invDerivConst_mono : ∀ {a b : ℕ}, a ≤ b → invDerivConst a ≤ invDerivConst b := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    change invDerivConst m ≤ (2 : ℝ) ^ (m + 1) * invDerivConst m
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
    exact le_mul_of_one_le_left (invDerivConst_pos m).le h2

/-- Elementary implicit-Leibniz bound for `iteratedDeriv k (fun t => (f t)⁻¹)` on `symE lo hi`:
if `f ∈ C^∞(ℝ)` never vanishes on `ℝ`, `0 < m ≤ f y` and `|f^(r) y| ≤ M` on `symE` (`m ≤ M`),
then `|(f⁻¹)^(k) y| ≤ invDerivConst k * m⁻¹ * (M / m) ^ k`! -/
private lemma iteratedDeriv_inv_bound {lo hi : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf_ne : ∀ y : ℝ, f y ≠ 0) {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) (j : ℕ)
    (hf_lo : ∀ y ∈ symE lo hi, m ≤ f y)
    (hf_bd : ∀ r ≤ j, ∀ y ∈ symE lo hi, |iteratedDeriv r f y| ≤ M) :
    ∀ k ≤ j, ∀ y ∈ symE lo hi,
      |iteratedDeriv k (fun t => (f t)⁻¹) y| ≤ invDerivConst k * m⁻¹ * (M / m) ^ k := by
  have hinv_cd : ContDiff ℝ ∞ (fun t => (f t)⁻¹) := hf.inv hf_ne
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk y hy
    cases k with
    | zero =>
      simp only [iteratedDeriv_zero, invDerivConst, pow_zero, one_mul, mul_one]
      have hfy : 0 < f y := lt_of_lt_of_le hm (hf_lo y hy)
      rw [abs_of_pos (inv_pos.2 hfy)]
      exact inv_anti₀ hm (hf_lo y hy)
    | succ n =>
      have hprod : (fun t => f t * (f t)⁻¹) = fun _ => (1 : ℝ) := by
        ext t; exact mul_inv_cancel₀ (hf_ne t)
      have hleib : iteratedDeriv (n + 1) (fun t => f t * (f t)⁻¹) y =
          ∑ i ∈ Finset.range (n + 2), ((n + 1).choose i : ℝ) *
            iteratedDeriv (n + 1 - i) f y * iteratedDeriv i (fun t => (f t)⁻¹) y := by
        have h := iteratedDeriv_mul (n := n + 1) (f := f) (g := fun t => (f t)⁻¹) (x := y)
          (hf.contDiffAt.of_le (by exact_mod_cast le_top))
          (hinv_cd.contDiffAt.of_le (by exact_mod_cast le_top))
        rw [show (f * fun t => (f t)⁻¹) = fun t => f t * (f t)⁻¹ from rfl] at h
        rw [h, ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ n + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        simp only [Nat.add_sub_cancel]
        rw [Nat.sub_sub_self hi', Nat.choose_symm hi']
      have hzero : iteratedDeriv (n + 1) (fun t => f t * (f t)⁻¹) y = 0 := by
        rw [hprod]; exact iteratedDeriv_const_succ n 1 y
      rw [Finset.sum_range_succ, Nat.sub_self, Nat.choose_self, Nat.cast_one, one_mul, iteratedDeriv_zero] at hleib
      have hsolve : f y * iteratedDeriv (n + 1) (fun t => (f t)⁻¹) y =
          -(∑ i ∈ Finset.range (n + 1), ((n + 1).choose i : ℝ) *
            iteratedDeriv (n + 1 - i) f y * iteratedDeriv i (fun t => (f t)⁻¹) y) := by
        linarith
      have hfy_pos : 0 < f y := lt_of_lt_of_le hm (hf_lo y hy)
      have h1Mm : 1 ≤ M / m := (one_le_div hm).2 hmM
      have hM_nn : 0 ≤ M := le_trans hm.le hmM
      have hbd_sum : |f y * iteratedDeriv (n + 1) (fun t => (f t)⁻¹) y| ≤
          invDerivConst (n + 1) * (M / m) ^ (n + 1) := by
        rw [hsolve, abs_neg]
        calc |∑ i ∈ Finset.range (n + 1), _|
            ≤ ∑ i ∈ Finset.range (n + 1),
                |((n + 1).choose i : ℝ) * iteratedDeriv (n + 1 - i) f y *
                  iteratedDeriv i (fun t => (f t)⁻¹) y| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.range (n + 1),
                ((n + 1).choose i : ℝ) * invDerivConst n * (M / m) ^ (n + 1) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hi_lt : i < n + 1 := Finset.mem_range.1 hi
              have hi_j : i ≤ j := by omega
              have hni_j : n + 1 - i ≤ j := by omega
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              have hfi := hf_bd (n + 1 - i) hni_j y hy
              have hgi := ih i hi_lt hi_j y hy
              have hpow : (M / m) ^ i ≤ (M / m) ^ n := pow_le_pow_right₀ h1Mm (by omega)
              have hDi : invDerivConst i ≤ invDerivConst n := invDerivConst_mono (by omega)
              calc ((n + 1).choose i : ℝ) * |iteratedDeriv (n + 1 - i) f y| * |iteratedDeriv i (fun t => (f t)⁻¹) y|
                  ≤ ((n + 1).choose i : ℝ) * M * (invDerivConst i * m⁻¹ * (M / m) ^ i) := by
                    refine mul_le_mul (mul_le_mul_of_nonneg_left hfi (Nat.cast_nonneg _)) hgi (abs_nonneg _)
                      (mul_nonneg (Nat.cast_nonneg _) hM_nn)
                _ = ((n + 1).choose i : ℝ) * invDerivConst i * ((M / m) ^ i * (M / m)) := by
                    rw [div_eq_mul_inv]; ring
                _ ≤ ((n + 1).choose i : ℝ) * invDerivConst n * ((M / m) ^ n * (M / m)) := by
                    refine mul_le_mul (mul_le_mul_of_nonneg_left hDi (Nat.cast_nonneg _))
                      (mul_le_mul_of_nonneg_right hpow (by positivity))
                      (by positivity) (mul_nonneg (Nat.cast_nonneg _) (invDerivConst_pos n).le)
                _ = ((n + 1).choose i : ℝ) * invDerivConst n * (M / m) ^ (n + 1) := by rw [pow_succ]
          _ = (∑ i ∈ Finset.range (n + 1), ((n + 1).choose i : ℝ)) * (invDerivConst n * (M / m) ^ (n + 1)) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ (2 : ℝ) ^ (n + 1) * (invDerivConst n * (M / m) ^ (n + 1)) := by
              have hsum_ch : (∑ i ∈ Finset.range (n + 1), ((n + 1).choose i : ℝ)) ≤ (2 : ℝ) ^ (n + 1) := by
                have hfull : (∑ i ∈ Finset.range (n + 2), ((n + 1).choose i : ℝ)) = (2 : ℝ) ^ (n + 1) := by
                  norm_cast; exact Nat.sum_range_choose (n + 1)
                rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one] at hfull
                linarith
              exact mul_le_mul_of_nonneg_right hsum_ch (mul_nonneg (invDerivConst_pos n).le (by positivity))
          _ = invDerivConst (n + 1) * (M / m) ^ (n + 1) := by
              change (2 : ℝ) ^ (n + 1) * (invDerivConst n * (M / m) ^ (n + 1)) =
                ((2 : ℝ) ^ (n + 1) * invDerivConst n) * (M / m) ^ (n + 1)
              ring
      rw [abs_mul, abs_of_pos hfy_pos] at hbd_sum
      have hdiv : |iteratedDeriv (n + 1) (fun t => (f t)⁻¹) y| ≤
          (f y)⁻¹ * (invDerivConst (n + 1) * (M / m) ^ (n + 1)) := by
        have := mul_le_mul_of_nonneg_left hbd_sum (inv_pos.2 hfy_pos).le
        rwa [← mul_assoc, inv_mul_cancel₀ hfy_pos.ne', one_mul] at this
      calc |iteratedDeriv (n + 1) (fun t => (f t)⁻¹) y|
          ≤ (f y)⁻¹ * (invDerivConst (n + 1) * (M / m) ^ (n + 1)) := hdiv
        _ ≤ m⁻¹ * (invDerivConst (n + 1) * (M / m) ^ (n + 1)) :=
            mul_le_mul_of_nonneg_right (inv_anti₀ hm (hf_lo y hy))
              (mul_nonneg (invDerivConst_pos _).le (by positivity))
        _ = invDerivConst (n + 1) * m⁻¹ * (M / m) ^ (n + 1) := by ring

/-- Uniform polynomial-in-`(1 + B + z)` smoothness and `C^j(symE)` bounds for the lift multipliers
`Q₁(y) = U_B(y) / (U_B(y)² + z²)` and `Q₂(y) = z / (U_B(y)² + z²)` for ALL `B ≥ 0, z > 0`. -/
theorem eigenLift_coeff_bounds {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (j : ℕ) :
    ∃ C_q : ℝ, 0 < C_q ∧ ∀ {B z : ℝ}, 0 ≤ B → 0 < z →
      ContDiff ℝ ∞ (fun y => S.UB B y / (S.UB B y ^ 2 + z ^ 2)) ∧
      ContDiff ℝ ∞ (fun y => z / (S.UB B y ^ 2 + z ^ 2)) ∧
      ∀ k ≤ j, ∀ y ∈ symE S.P.lo S.P.hi,
        |iteratedDeriv k (fun t => S.UB B t / (S.UB B t ^ 2 + z ^ 2)) y| ≤
          C_q * (1 + B + z) ^ (2 * j + 1) ∧
        |iteratedDeriv k (fun t => z / (S.UB B t ^ 2 + z ^ 2)) y| ≤
          C_q * (1 + B + z) ^ (2 * j + 1) := by
  have hc : 0 < c := hS.c_pos
  obtain ⟨M_U, hMU_nn, hMU⟩ := stripUB_deriv_bound hS j
  set D_max : ℝ := ∑ k : Fin (j + 1), invDerivConst k.1
  have hDmax_pos : 0 < D_max := by
    have h0 := Finset.single_le_sum (f := fun k : Fin (j + 1) => invDerivConst k.1)
      (fun k _ => (invDerivConst_pos k.1).le) (Finset.mem_univ (⟨0, Nat.succ_pos j⟩ : Fin (j + 1)))
    exact lt_of_lt_of_le (invDerivConst_pos 0) h0
  set K_f : ℝ := (2 : ℝ) ^ j * (M_U + 1) ^ 2 + c ^ 2 + 1
  have hKf_pos : 0 < K_f := by positivity
  set K_inv : ℝ := D_max * (c ^ 2)⁻¹ * (K_f / c ^ 2) ^ j
  have hKinv_pos : 0 < K_inv := by positivity
  set C_q : ℝ := (2 : ℝ) ^ j * (M_U + 1) * K_inv + 1
  refine ⟨C_q, by positivity, fun {B z} hB hz => ?_⟩
  have hU_cd : ContDiff ℝ ∞ (S.UB B) := stripUB_contDiff hS B
  set f : ℝ → ℝ := fun y => S.UB B y ^ 2 + z ^ 2
  have hf_cd : ContDiff ℝ ∞ f := (hU_cd.pow 2).add contDiff_const
  have hf_ne : ∀ y : ℝ, f y ≠ 0 := fun y => ne_of_gt (by dsimp [f]; positivity)
  have hQ1_cd : ContDiff ℝ ∞ (fun y => S.UB B y / f y) := hU_cd.div hf_cd hf_ne
  have hQ2_cd : ContDiff ℝ ∞ (fun y => z / f y) := contDiff_const.div hf_cd hf_ne
  refine ⟨hQ1_cd, hQ2_cd, ?_⟩
  have hf_lo : ∀ y ∈ symE S.P.lo S.P.hi, c ^ 2 ≤ f y := by
    intro y hy
    have habs : c ≤ |S.UB B y| := by
      have hpos : ∀ t ∈ Icc S.P.lo S.P.hi, c ≤ S.UB B t := fun t ht => by
        unfold Shear.UB
        have hUt := hS.U_lower t ht
        have hBt : 0 ≤ B * t := mul_nonneg hB (le_trans hS.strip.lo_pos.le ht.1)
        linarith
      by_cases hy0 : 0 ≤ y
      · have hy' : y ∈ Icc S.P.lo S.P.hi := ⟨by rw [← abs_of_nonneg hy0]; exact hy.1, by rw [← abs_of_nonneg hy0]; exact hy.2⟩
        have := hpos y hy'
        rw [abs_of_nonneg (le_trans hc.le this)]; exact this
      · have hy_neg : y < 0 := lt_of_not_ge hy0
        have hny : -y ∈ Icc S.P.lo S.P.hi := ⟨by rw [← abs_of_neg hy_neg]; exact hy.1, by rw [← abs_of_neg hy_neg]; exact hy.2⟩
        have := hpos (-y) hny
        have hodd := stripUB_odd hS B y
        rw [← abs_neg, ← hodd, abs_of_nonneg (le_trans hc.le this)]; exact this
    have hsq : c ^ 2 ≤ S.UB B y ^ 2 := by
      rw [← sq_abs (S.UB B y)]; exact pow_le_pow_left₀ hc.le habs 2
    dsimp only [f]; linarith [sq_nonneg z]
  set S_par : ℝ := 1 + B + z
  have hSpar_ge1 : 1 ≤ S_par := by dsimp [S_par]; linarith
  set M_f : ℝ := K_f * S_par ^ 2
  have hc2_le_Mf : c ^ 2 ≤ M_f := by
    have h1 : 1 ≤ S_par ^ 2 := one_le_pow₀ hSpar_ge1
    have hterm_nn : 0 ≤ (2 : ℝ) ^ j * (M_U + 1) ^ 2 := by positivity
    have h2 : c ^ 2 ≤ K_f := by dsimp [K_f]; linarith
    nlinarith
  have hU_bd_S : ∀ r ≤ j, ∀ y ∈ symE S.P.lo S.P.hi, |iteratedDeriv r (S.UB B) y| ≤ (M_U + 1) * S_par := by
    intro r hr y hy
    have h1 := hMU B r hr y hy
    rw [abs_of_nonneg hB] at h1
    have h2 : 1 + B ≤ S_par := by dsimp [S_par]; linarith
    nlinarith
  have hf_bd : ∀ r ≤ j, ∀ y ∈ symE S.P.lo S.P.hi, |iteratedDeriv r f y| ≤ M_f := by
    intro r hr y hy
    have hsq_eq : (fun t => S.UB B t ^ 2) = fun t => S.UB B t * S.UB B t := by ext t; ring
    have hsq_bd : |iteratedDeriv r (fun t => S.UB B t ^ 2) y| ≤ (2 : ℝ) ^ j * (M_U + 1) ^ 2 * S_par ^ 2 := by
      rw [hsq_eq]
      have hleib := iteratedDeriv_mul (n := r) (f := S.UB B) (g := S.UB B) (x := y)
        (hU_cd.contDiffAt.of_le (by exact_mod_cast le_top))
        (hU_cd.contDiffAt.of_le (by exact_mod_cast le_top))
      rw [show (S.UB B * S.UB B) = fun t => S.UB B t * S.UB B t from rfl] at hleib
      rw [hleib]
      calc |∑ i ∈ Finset.range (r + 1), _|
          ≤ ∑ i ∈ Finset.range (r + 1),
              |(r.choose i : ℝ) * iteratedDeriv i (S.UB B) y * iteratedDeriv (r - i) (S.UB B) y| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * ((M_U + 1) * S_par) ^ 2 := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc, sq]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (hU_bd_S i (by omega) y hy) (hU_bd_S (r - i) (by omega) y hy)
                (abs_nonneg _) (by positivity)) (Nat.cast_nonneg _)
        _ = (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) * ((M_U + 1) * S_par) ^ 2 := (Finset.sum_mul _ _ _).symm
        _ = (2 : ℝ) ^ r * ((M_U + 1) * S_par) ^ 2 := by
            congr 1; norm_cast; exact Nat.sum_range_choose r
        _ ≤ (2 : ℝ) ^ j * ((M_U + 1) * S_par) ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr) (by positivity)
        _ = (2 : ℝ) ^ j * (M_U + 1) ^ 2 * S_par ^ 2 := by ring
    have hadd : iteratedDeriv r f y =
        iteratedDeriv r (fun t => S.UB B t ^ 2) y + iteratedDeriv r (fun _ => z ^ 2) y :=
      iteratedDeriv_add ((hU_cd.pow 2).contDiffAt.of_le (by exact_mod_cast le_top))
        (contDiff_const.contDiffAt.of_le (by exact_mod_cast le_top))
    rw [hadd]
    cases r with
    | zero =>
      simp only [iteratedDeriv_zero] at hsq_bd ⊢
      have hz2 : |z ^ 2| ≤ S_par ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg z)]
        exact pow_le_pow_left₀ hz.le (by dsimp [S_par]; linarith) 2
      have hc2_nn : 0 ≤ c ^ 2 := sq_nonneg c
      have hSp2_nn : 0 ≤ S_par ^ 2 := sq_nonneg S_par
      have h1 := abs_add_le (S.UB B y ^ 2) (z ^ 2)
      dsimp only [M_f, K_f]; nlinarith
    | succ r' =>
      rw [iteratedDeriv_const_succ r' (z ^ 2) y, add_zero]
      have hSp2_nn : 0 ≤ S_par ^ 2 := sq_nonneg S_par
      have hc2_nn : 0 ≤ c ^ 2 := sq_nonneg c
      dsimp only [M_f, K_f]; nlinarith
  have hinv_bd : ∀ k ≤ j, ∀ y ∈ symE S.P.lo S.P.hi,
      |iteratedDeriv k (fun t => (f t)⁻¹) y| ≤ K_inv * S_par ^ (2 * j) := by
    intro k hk y hy
    have h1 := iteratedDeriv_inv_bound hf_cd hf_ne (sq_pos_of_pos hc) hc2_le_Mf j hf_lo hf_bd k hk y hy
    have hDk : invDerivConst k ≤ D_max :=
      Finset.single_le_sum (f := fun i : Fin (j + 1) => invDerivConst i.1)
        (fun i _ => (invDerivConst_pos i.1).le) (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (j + 1)))
    have hKf_ge : 1 ≤ K_f / c ^ 2 := by
      refine (one_le_div (sq_pos_of_pos hc)).2 ?_
      have hterm_nn : 0 ≤ (2 : ℝ) ^ j * (M_U + 1) ^ 2 := by positivity
      dsimp [K_f]; linarith
    have hpow_Kf : (K_f / c ^ 2) ^ k ≤ (K_f / c ^ 2) ^ j := pow_le_pow_right₀ hKf_ge hk
    have hpow_S : (S_par ^ 2) ^ k ≤ S_par ^ (2 * j) := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hSpar_ge1 (by omega)
    have hfrac : (M_f / c ^ 2) ^ k = (K_f / c ^ 2) ^ k * (S_par ^ 2) ^ k := by
      dsimp only [M_f]; rw [mul_div_right_comm, mul_pow]
    rw [hfrac] at h1
    calc |iteratedDeriv k (fun t => (f t)⁻¹) y|
        ≤ invDerivConst k * (c ^ 2)⁻¹ * ((K_f / c ^ 2) ^ k * (S_par ^ 2) ^ k) := h1
      _ ≤ D_max * (c ^ 2)⁻¹ * ((K_f / c ^ 2) ^ j * S_par ^ (2 * j)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hDk (by positivity))
            (mul_le_mul hpow_Kf hpow_S (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = K_inv * S_par ^ (2 * j) := by dsimp [K_inv]; ring
  intro k hk y hy
  constructor
  · have hdiv_eq : (fun t => S.UB B t / f t) = fun t => S.UB B t * (f t)⁻¹ := by ext t; rw [div_eq_mul_inv]
    rw [hdiv_eq]
    have hleib := iteratedDeriv_mul (n := k) (f := S.UB B) (g := fun t => (f t)⁻¹) (x := y)
      (hU_cd.contDiffAt.of_le (by exact_mod_cast le_top))
      ((hf_cd.inv hf_ne).contDiffAt.of_le (by exact_mod_cast le_top))
    rw [show (S.UB B * fun t => (f t)⁻¹) = fun t => S.UB B t * (f t)⁻¹ from rfl] at hleib
    rw [hleib]
    calc |∑ i ∈ Finset.range (k + 1), _|
        ≤ ∑ i ∈ Finset.range (k + 1),
            |(k.choose i : ℝ) * iteratedDeriv i (S.UB B) y * iteratedDeriv (k - i) (fun t => (f t)⁻¹) y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (((M_U + 1) * S_par) * (K_inv * S_par ^ (2 * j))) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hU_bd_S i (by omega) y hy) (hinv_bd (k - i) (by omega) y hy)
              (abs_nonneg _) (by positivity)) (Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ k * ((M_U + 1) * K_inv * S_par ^ (2 * j + 1)) := by
          rw [← Finset.sum_mul, show (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k by
            norm_cast; exact Nat.sum_range_choose k, pow_succ]; ring
      _ ≤ (2 : ℝ) ^ j * ((M_U + 1) * K_inv * S_par ^ (2 * j + 1)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
      _ ≤ C_q * S_par ^ (2 * j + 1) := by
          have hle : (2 : ℝ) ^ j * (M_U + 1) * K_inv ≤ C_q := by dsimp [C_q]; linarith
          have : 0 ≤ S_par ^ (2 * j + 1) := by positivity
          nlinarith
  · have hdiv_eq : (fun t => z / f t) = fun t => z * (f t)⁻¹ := by ext t; rw [div_eq_mul_inv]
    rw [hdiv_eq, iteratedDeriv_const_mul_field, abs_mul, abs_of_pos hz]
    have hz_le : z ≤ S_par := by dsimp [S_par]; linarith
    have hC1 : K_inv ≤ C_q := by
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hM1 : 1 ≤ M_U + 1 := by linarith
      have hprod1 : 1 ≤ (2 : ℝ) ^ j * (M_U + 1) := by nlinarith
      dsimp [C_q]; nlinarith
    calc z * |iteratedDeriv k (fun t => (f t)⁻¹) y|
        ≤ S_par * (K_inv * S_par ^ (2 * j)) :=
          mul_le_mul hz_le (hinv_bd k hk y hy) (abs_nonneg _) (by positivity)
      _ = K_inv * S_par ^ (2 * j + 1) := by rw [pow_succ]; ring
      _ ≤ C_q * S_par ^ (2 * j + 1) := mul_le_mul_of_nonneg_right hC1 (by positivity)

private lemma measurePreserving_neg_Icc_to_pos {lo hi : ℝ} :
    MeasurePreserving (fun y : ℝ => -y) (volume.restrict (Icc (-hi) (-lo))) (volume.restrict (Icc lo hi)) := by
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Icc lo hi = Icc (-hi) (-lo) := by
    ext t; simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
  have h := (Measure.measurePreserving_neg volume).restrict_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding (Icc lo hi)
  rwa [hpre] at h

private lemma measurePreserving_neg_pos_to_Icc {lo hi : ℝ} :
    MeasurePreserving (fun y : ℝ => -y) (volume.restrict (Icc lo hi)) (volume.restrict (Icc (-hi) (-lo))) := by
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Icc (-hi) (-lo) = Icc lo hi := by
    ext t; simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
  have h := (Measure.measurePreserving_neg volume).restrict_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding (Icc (-hi) (-lo))
  rwa [hpre] at h

/-- Even/odd `φ`-weighted extension of `(q, P) : L2Eplus × L2Eplus` to `L2E × L2E` and exact
identification of their `gkerRaw κ` convolutions with `GevRaw` and `Real.sign * GodRaw`. -/
private lemma eigenLift_ext_conv {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {Mφ0 : ℝ} (hMφ0_nn : 0 ≤ Mφ0) (hMφ_bd : ∀ y ∈ symE S.P.lo S.P.hi, |S.P.φ y| ≤ Mφ0)
    {κ : ℝ} (hκ : 0 < κ) (q P : L2Eplus S.P.lo S.P.hi) :
    ∃ qExt PExt : L2E S.P.lo S.P.hi,
      ((qExt : ℝ → ℝ) =ᵐ[volume.restrict (symE S.P.lo S.P.hi)]
        fun t => (if 0 ≤ t then (1 : ℝ) else 1) * S.P.φ t * (q : ℝ → ℝ) |t|) ∧
      ((PExt : ℝ → ℝ) =ᵐ[volume.restrict (symE S.P.lo S.P.hi)]
        fun t => (if 0 ≤ t then (1 : ℝ) else -1) * S.P.φ t * (P : ℝ → ℝ) |t|) ∧
      ‖qExt‖ ≤ Mφ0 * ‖q‖ ∧ ‖PExt‖ ≤ Mφ0 * ‖P‖ ∧
      (∀ y : ℝ, (∫ t in symE S.P.lo S.P.hi, gkerRaw κ (y - t) * (qExt : ℝ → ℝ) t) =
        GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) |y|) ∧
      (∀ y : ℝ, (∫ t in symE S.P.lo S.P.hi, gkerRaw κ (y - t) * (PExt : ℝ → ℝ) t) =
        Real.sign y * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) |y|) := by
  have hlo := hS.strip.lo_pos
  have hle := hS.strip.lo_lt_hi.le
  have hExt_ex : ∀ (u : L2Eplus S.P.lo S.P.hi) (sgn : ℝ), |sgn| = 1 →
      ∃ Uext : L2E S.P.lo S.P.hi,
        ((Uext : ℝ → ℝ) =ᵐ[volume.restrict (symE S.P.lo S.P.hi)]
          fun t => (if 0 ≤ t then (1 : ℝ) else sgn) * S.P.φ t * (u : ℝ → ℝ) |t|) ∧
        ‖Uext‖ ≤ Mφ0 * ‖u‖ := by
    intro u sgn hsgn
    set fn : ℝ → ℝ := fun t => (if 0 ≤ t then (1 : ℝ) else sgn) * S.P.φ t * (u : ℝ → ℝ) |t|
    have hsub : Icc S.P.lo S.P.hi ⊆ symE S.P.lo S.P.hi := by rw [symE_eq_union hlo]; exact subset_union_right
    have hu_L2 : MemLp (u : ℝ → ℝ) 2 (volume.restrict (Icc S.P.lo S.P.hi)) := L2Eplus_is_L2 u
    have hfn_pos : MemLp fn 2 (volume.restrict (Icc S.P.lo S.P.hi)) := by
      have h1 : MemLp (fun t => S.P.φ t * (u : ℝ → ℝ) t) 2 (volume.restrict (Icc S.P.lo S.P.hi)) := by
        refine (hu_L2.norm.const_mul Mφ0).mono'
          (hS.strip.φ_smooth.continuous.aestronglyMeasurable.mul hu_L2.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hMφ_bd t (hsub ht)) (abs_nonneg _)
      refine h1.ae_eq ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have ht0 : 0 ≤ t := le_trans hlo.le ht.1
      simp only [fn, ht0, ↓reduceIte, one_mul, abs_of_nonneg ht0]
    have hfn_neg : MemLp fn 2 (volume.restrict (Icc (-S.P.hi) (-S.P.lo))) := by
      have hcomp := hu_L2.comp_measurePreserving measurePreserving_neg_Icc_to_pos
      have h1 : MemLp (fun t => sgn * S.P.φ t * (u : ℝ → ℝ) (-t)) 2
          (volume.restrict (Icc (-S.P.hi) (-S.P.lo))) := by
        refine (hcomp.norm.const_mul Mφ0).mono'
          ((aestronglyMeasurable_const.mul hS.strip.φ_smooth.continuous.aestronglyMeasurable).mul
            hcomp.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have ht_sym : t ∈ symE S.P.lo S.P.hi := by rw [symE_eq_union hlo]; exact Or.inl ht
        rw [Real.norm_eq_abs, abs_mul, abs_mul, hsgn, one_mul]
        exact mul_le_mul_of_nonneg_right (hMφ_bd t ht_sym) (abs_nonneg _)
      refine h1.ae_eq ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have ht0 : t < 0 := lt_of_le_of_lt ht.2 (neg_lt_zero.2 hlo)
      simp only [fn, not_le.2 ht0, ↓reduceIte, abs_of_neg ht0]
    have hfn_mem : MemLp fn 2 (volume.restrict (symE S.P.lo S.P.hi)) := by
      rw [symE_eq_union hlo, Measure.restrict_union
        (Set.disjoint_left.2 fun t h1 h2 => by linarith [h1.2, h2.1]) measurableSet_Icc]
      exact hfn_neg.add_measure hfn_pos
    refine ⟨hfn_mem.toLp fn, hfn_mem.coeFn_toLp, ?_⟩
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hMφ0_nn (norm_nonneg u))).1 ?_
    rw [mul_pow, ← real_inner_self_eq_norm_sq, L2.inner_def, L2Eplus_norm_sq_eq hle,
      intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_Icc_eq_integral_Ioo]
    have hL : (∫ y in symE S.P.lo S.P.hi, @inner ℝ _ _ ((hfn_mem.toLp fn : ℝ → ℝ) y) ((hfn_mem.toLp fn : ℝ → ℝ) y)) =
        ∫ y in symE S.P.lo S.P.hi, fn y ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hfn_mem.coeFn_toLp] with y hy
      rw [hy, RCLike.inner_apply, conj_trivial, sq]
    rw [hL, setIntegral_symE_eq_add hlo hle hfn_mem.integrable_sq]
    have hpt_le : ∀ t ∈ Icc S.P.lo S.P.hi, fn t ^ 2 ≤ Mφ0 ^ 2 * (u : ℝ → ℝ) t ^ 2 ∧
        fn (-t) ^ 2 ≤ Mφ0 ^ 2 * (u : ℝ → ℝ) t ^ 2 := fun t ht => by
      have ht0 : 0 < t := lt_of_lt_of_le hlo ht.1
      have hφt : S.P.φ t ^ 2 ≤ Mφ0 ^ 2 := by
        have := hMφ_bd t (hsub ht); nlinarith [abs_le.1 this, hMφ0_nn]
      constructor
      · simp only [fn, ht0.le, ↓reduceIte, one_mul, abs_of_pos ht0, mul_pow]
        exact mul_le_mul_of_nonneg_right hφt (sq_nonneg _)
      · simp only [fn, not_le.2 (neg_lt_zero.2 ht0), ↓reduceIte, abs_neg, abs_of_pos ht0, hS.strip.φ_even, mul_pow]
        have hs2 : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn, one_pow]
        rw [hs2, one_mul]; exact mul_le_mul_of_nonneg_right hφt (sq_nonneg _)
    have h1 : (∫ t in Icc S.P.lo S.P.hi, fn t ^ 2) ≤ Mφ0 ^ 2 * ∫ t in Icc S.P.lo S.P.hi, (u : ℝ → ℝ) t ^ 2 := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hfn_pos.integrable_sq (hu_L2.integrable_sq.const_mul _)
        measurableSet_Icc fun t ht => (hpt_le t ht).1
    have h2 : (∫ t in Icc S.P.lo S.P.hi, fn (-t) ^ 2) ≤ Mφ0 ^ 2 * ∫ t in Icc S.P.lo S.P.hi, (u : ℝ → ℝ) t ^ 2 := by
      rw [← integral_const_mul]
      have hneg_sq : IntegrableOn (fun t => fn (-t) ^ 2) (Icc S.P.lo S.P.hi) volume :=
        measurePreserving_neg_pos_to_Icc.integrable_comp_of_integrable hfn_neg.integrable_sq
      exact setIntegral_mono_on hneg_sq (hu_L2.integrable_sq.const_mul _)
        measurableSet_Icc fun t ht => (hpt_le t ht).2
    linarith
  obtain ⟨qExt, hqExt_ae, hqExt_norm⟩ := hExt_ex q 1 (by norm_num)
  obtain ⟨PExt, hPExt_ae, hPExt_norm⟩ := hExt_ex P (-1) (by norm_num)
  refine ⟨qExt, PExt, hqExt_ae, hPExt_ae, hqExt_norm, hPExt_norm, ?_, ?_⟩
  · intro y
    have hcongr : (∫ t in symE S.P.lo S.P.hi, gkerRaw κ (y - t) * (qExt : ℝ → ℝ) t) =
        ∫ t in symE S.P.lo S.P.hi, gkerRaw κ (y - t) * (S.P.φ t * (q : ℝ → ℝ) |t|) := by
      refine integral_congr_ae ?_
      filter_upwards [hqExt_ae] with t ht
      rw [ht]; split_ifs <;> ring
    rw [hcongr]
    have hmem_k := gkerRaw_memLp_two_eval (hi := S.P.hi) hlo hκ y
    have hint_E : IntegrableOn (fun t => gkerRaw κ (y - t) * (S.P.φ t * (q : ℝ → ℝ) |t|))
        (symE S.P.lo S.P.hi) volume := by
      refine (hmem_k.integrable_mul (Lp.memLp qExt)).congr ?_
      filter_upwards [hqExt_ae] with t ht; simp only [Pi.mul_apply]; rw [ht]; split_ifs <;> ring
    rw [setIntegral_symE_eq_add hlo hle hint_E, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_of_le hle]
    have hint_p : IntervalIntegrable (fun t => gkerRaw κ (y - t) * (S.P.φ t * (q : ℝ → ℝ) |t|)) volume S.P.lo S.P.hi :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hle).2
        (hint_E.mono_set (s := Icc S.P.lo S.P.hi) (by rw [symE_eq_union hlo]; exact subset_union_right))
    have hint_n : IntervalIntegrable (fun t => gkerRaw κ (y - -t) * (S.P.φ (-t) * (q : ℝ → ℝ) |-t|)) volume S.P.lo S.P.hi := by
      have hneg := hint_E.mono_set (s := Icc (-S.P.hi) (-S.P.lo)) (by rw [symE_eq_union hlo]; exact subset_union_left)
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle).2
        (measurePreserving_neg_pos_to_Icc.integrable_comp_of_integrable hneg)
    rw [← intervalIntegral.integral_add hint_p hint_n]
    unfold GevRaw
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hle] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hlo ht.1
    rw [sub_neg_eq_add, abs_neg, abs_of_pos ht0, hS.strip.φ_even]
    by_cases hy0 : 0 ≤ y
    · rw [abs_of_nonneg hy0]; ring
    · rw [abs_of_neg (lt_of_not_ge hy0), show -y - t = -(y + t) by ring, show -y + t = -(y - t) by ring,
        gkerRaw_neg, gkerRaw_neg]; ring
  · intro y
    have hcongr : (∫ t in symE S.P.lo S.P.hi, gkerRaw κ (y - t) * (PExt : ℝ → ℝ) t) =
        ∫ t in symE S.P.lo S.P.hi, gkerRaw κ (y - t) * (Real.sign t * S.P.φ t * (P : ℝ → ℝ) |t|) := by
      refine integral_congr_ae ?_
      filter_upwards [hPExt_ae, ae_restrict_mem (measurableSet_symE hlo)] with t ht htE
      rw [ht]
      by_cases h0 : 0 ≤ t
      · have htp : 0 < t := lt_of_lt_of_le hlo (by rw [← abs_of_nonneg h0]; exact htE.1)
        simp [h0, Real.sign_of_pos htp]
      · have htn : t < 0 := lt_of_not_ge h0
        simp [h0, Real.sign_of_neg htn]
    rw [hcongr]
    have hmem_k := gkerRaw_memLp_two_eval (hi := S.P.hi) hlo hκ y
    have hint_E : IntegrableOn (fun t => gkerRaw κ (y - t) * (Real.sign t * S.P.φ t * (P : ℝ → ℝ) |t|))
        (symE S.P.lo S.P.hi) volume := by
      refine (hmem_k.integrable_mul (Lp.memLp PExt)).congr ?_
      filter_upwards [hPExt_ae, ae_restrict_mem (measurableSet_symE hlo)] with t ht htE
      simp only [Pi.mul_apply]; rw [ht]
      by_cases h0 : 0 ≤ t
      · have htp : 0 < t := lt_of_lt_of_le hlo (by rw [← abs_of_nonneg h0]; exact htE.1)
        simp [h0, Real.sign_of_pos htp]
      · have htn : t < 0 := lt_of_not_ge h0
        simp [h0, Real.sign_of_neg htn]
    rw [setIntegral_symE_eq_add hlo hle hint_E, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_of_le hle]
    have hint_p : IntervalIntegrable (fun t => gkerRaw κ (y - t) * (Real.sign t * S.P.φ t * (P : ℝ → ℝ) |t|)) volume S.P.lo S.P.hi :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hle).2
        (hint_E.mono_set (s := Icc S.P.lo S.P.hi) (by rw [symE_eq_union hlo]; exact subset_union_right))
    have hint_n : IntervalIntegrable (fun t => gkerRaw κ (y - -t) * (Real.sign (-t) * S.P.φ (-t) * (P : ℝ → ℝ) |-t|)) volume S.P.lo S.P.hi := by
      have hneg := hint_E.mono_set (s := Icc (-S.P.hi) (-S.P.lo)) (by rw [symE_eq_union hlo]; exact subset_union_left)
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle).2
        (measurePreserving_neg_pos_to_Icc.integrable_comp_of_integrable hneg)
    rw [← intervalIntegral.integral_add hint_p hint_n]
    unfold GodRaw
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hle] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hlo ht.1
    rw [sub_neg_eq_add, abs_neg, abs_of_pos ht0, Real.sign_of_pos ht0, Real.sign_neg, Real.sign_of_pos ht0,
      hS.strip.φ_even]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [Real.sign_of_neg hy, abs_of_neg hy, show -y - t = -(y + t) by ring, show -y + t = -(y - t) by ring,
        gkerRaw_neg, gkerRaw_neg]; ring
    · rw [Real.sign_zero, abs_zero, zero_sub, zero_add, gkerRaw_neg]; ring
    · rw [Real.sign_of_pos hy, abs_of_pos hy]; ring

/-- `L²(symE)` base step for the uniform `H^j(E)` eigenfunction lift: given any critical pair
`(q, P)` with `opDCLM q = -z • P` and `opKCLM P = z • q` (`κ > 0, B ≥ 0, z > 0`), constructs
`W_re0, W_im0 : L2E S.P.lo S.P.hi` satisfying the exact formulas, self-consistent convolution
identities, sign-projection identities, and `L²` bound `C₀ * κ⁻¹ * (‖q‖ + ‖P‖)`! -/
private lemma eigenLift_L2_base {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {κ B z : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B), 0 < z →
      ∀ {q P : L2Eplus S.P.lo S.P.hi},
      opDCLM hS hκ hB q = (-z) • P → opKCLM hS hκ hB P = z • q →
      ∃ W_re0 W_im0 : L2E S.P.lo S.P.hi,
        ((W_re0 : ℝ → ℝ) =ᵐ[volume.restrict (symE S.P.lo S.P.hi)]
          fun y => (S.UB B y * GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) |y| -
            z * (Real.sign y * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) |y|)) /
            (S.UB B y ^ 2 + z ^ 2)) ∧
        ((W_im0 : ℝ → ℝ) =ᵐ[volume.restrict (symE S.P.lo S.P.hi)]
          fun y => (S.UB B y * (Real.sign y * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) |y|) +
            z * GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) |y|) /
            (S.UB B y ^ 2 + z ^ 2)) ∧
        (∀ y : ℝ,
          (∫ t in symE S.P.lo S.P.hi, gkerRaw κ (y - t) * (S.P.p t * (W_re0 : ℝ → ℝ) t)) =
            GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) |y| ∧
          (∫ t in symE S.P.lo S.P.hi, gkerRaw κ (y - t) * (S.P.p t * (W_im0 : ℝ → ℝ) t)) =
            Real.sign y * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) |y|) ∧
        evenSignL2CLM hS W_re0 = q ∧ oddSignL2CLM hS W_re0 = 0 ∧
        evenSignL2CLM hS W_im0 = 0 ∧ oddSignL2CLM hS W_im0 = P ∧
        ‖W_re0‖ + ‖W_im0‖ ≤ C₀ * κ⁻¹ * (‖q‖ + ‖P‖) := by
  have hlo := hS.strip.lo_pos
  have hc := hS.c_pos
  obtain ⟨Mφ, hMφ⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn hS.strip.φ_smooth.continuous.continuousOn
  set Mφ0 : ℝ := max Mφ 0
  have hMφ_bd : ∀ y ∈ symE S.P.lo S.P.hi, |S.P.φ y| ≤ Mφ0 := fun y hy =>
    (show |S.P.φ y| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ y hy).trans (le_max_left _ _)
  set C₀ : ℝ := 2 * c⁻¹ * Mφ0 + 1
  refine ⟨C₀, by positivity, fun {κ B z} hκ hB hz {q P} hqD hPK => ?_⟩
  set Gevq : ℝ → ℝ := fun y => GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) |y|
  set GodP : ℝ → ℝ := fun y => Real.sign y * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) |y|
  set w_re : ℝ → ℝ := fun y => (S.UB B y * Gevq y - z * GodP y) / (S.UB B y ^ 2 + z ^ 2)
  set w_im : ℝ → ℝ := fun y => (S.UB B y * GodP y + z * Gevq y) / (S.UB B y ^ 2 + z ^ 2)
  obtain ⟨qExt, PExt, hqExt_ae, hPExt_ae, hqExt_norm, hPExt_norm, hconv_q, hconv_P⟩ :=
    eigenLift_ext_conv hS (le_max_right Mφ 0) hMφ_bd hκ q P
  set GqL2 : L2E S.P.lo S.P.hi := gkerConvL2CLM hlo hκ qExt
  set GPL2 : L2E S.P.lo S.P.hi := gkerConvL2CLM hlo hκ PExt
  have hGq_ae : ((GqL2 : ℝ → ℝ)) =ᵐ[volume.restrict (symE S.P.lo S.P.hi)] Gevq := by
    filter_upwards [gkerConvL2CLM_coeFn hlo hκ qExt] with y hy; rw [hy, hconv_q y]
  have hGP_ae : ((GPL2 : ℝ → ℝ)) =ᵐ[volume.restrict (symE S.P.lo S.P.hi)] GodP := by
    filter_upwards [gkerConvL2CLM_coeFn hlo hκ PExt] with y hy; rw [hy, hconv_P y]
  -- Smooth multipliers `Q1, Q2` bounded pointwise by `c⁻¹` on `symE`!
  set Q1 : ℝ → ℝ := fun y => S.UB B y / (S.UB B y ^ 2 + z ^ 2)
  set Q2 : ℝ → ℝ := fun y => z / (S.UB B y ^ 2 + z ^ 2)
  have hUB_lo : ∀ y ∈ symE S.P.lo S.P.hi, c ≤ |S.UB B y| := by
    intro y hy
    have hpos : ∀ t ∈ Icc S.P.lo S.P.hi, c ≤ S.UB B t := fun t ht => by
      unfold Shear.UB; linarith [hS.U_lower t ht, mul_nonneg hB (le_trans hlo.le ht.1)]
    by_cases hy0 : 0 ≤ y
    · have hy' : y ∈ Icc S.P.lo S.P.hi := ⟨by rw [← abs_of_nonneg hy0]; exact hy.1, by rw [← abs_of_nonneg hy0]; exact hy.2⟩
      have := hpos y hy'; rw [abs_of_nonneg (le_trans hc.le this)]; exact this
    · have hy_neg : y < 0 := lt_of_not_ge hy0
      have hny : -y ∈ Icc S.P.lo S.P.hi := ⟨by rw [← abs_of_neg hy_neg]; exact hy.1, by rw [← abs_of_neg hy_neg]; exact hy.2⟩
      have := hpos (-y) hny
      rw [← abs_neg, ← stripUB_odd hS B y, abs_of_nonneg (le_trans hc.le this)]; exact this
  have hQ1_bd : ∀ y ∈ symE S.P.lo S.P.hi, |Q1 y| ≤ c⁻¹ := fun y hy => by
    dsimp only [Q1]
    have hU := hUB_lo y hy
    have hU_pos : 0 < |S.UB B y| := lt_of_lt_of_le hc hU
    rw [abs_div, abs_of_pos (by positivity : 0 < S.UB B y ^ 2 + z ^ 2), div_le_iff₀ (by positivity)]
    have h1 : |S.UB B y| ≤ c⁻¹ * |S.UB B y| ^ 2 := by
      have := mul_le_mul_of_nonneg_left hU (inv_pos.2 hc).le
      rw [inv_mul_cancel₀ hc.ne'] at this
      have := mul_le_mul_of_nonneg_right this hU_pos.le
      nlinarith
    rw [sq_abs] at h1
    nlinarith [sq_nonneg z, inv_pos.2 hc]
  have hQ2_bd : ∀ y ∈ symE S.P.lo S.P.hi, |Q2 y| ≤ c⁻¹ := fun y hy => by
    dsimp only [Q2]
    have hU := hUB_lo y hy
    rw [abs_div, abs_of_pos hz, abs_of_pos (by positivity : 0 < S.UB B y ^ 2 + z ^ 2),
      div_le_iff₀ (by positivity)]
    have h1 : 2 * c * z ≤ S.UB B y ^ 2 + z ^ 2 := by
      have hsq : c ^ 2 ≤ S.UB B y ^ 2 := by rw [← sq_abs (S.UB B y)]; exact pow_le_pow_left₀ hc.le hU 2
      nlinarith [sq_nonneg (c - z)]
    have := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hc).le
    have hcz : c⁻¹ * (2 * c * z) = 2 * z := by field_simp [hc.ne']
    linarith
  have hQ1_cont : ContinuousOn Q1 (symE S.P.lo S.P.hi) :=
    ((stripUB_contDiff hS B).continuous.div
      (((stripUB_contDiff hS B).continuous.pow 2).add continuous_const)
      fun y => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hz))).continuousOn
  have hQ2_cont : ContinuousOn Q2 (symE S.P.lo S.P.hi) :=
    (continuous_const.div
      (((stripUB_contDiff hS B).continuous.pow 2).add continuous_const)
      fun y => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hz))).continuousOn
  set W_re0 : L2E S.P.lo S.P.hi := mulL2CLM hlo Q1 hQ1_cont GqL2 - mulL2CLM hlo Q2 hQ2_cont GPL2
  set W_im0 : L2E S.P.lo S.P.hi := mulL2CLM hlo Q1 hQ1_cont GPL2 + mulL2CLM hlo Q2 hQ2_cont GqL2
  have hWre_ae : (W_re0 : ℝ → ℝ) =ᵐ[volume.restrict (symE S.P.lo S.P.hi)] w_re := by
    filter_upwards [Lp.coeFn_sub (mulL2CLM hlo Q1 hQ1_cont GqL2) (mulL2CLM hlo Q2 hQ2_cont GPL2),
      mulL2CLM_coeFn hlo Q1 hQ1_cont GqL2, mulL2CLM_coeFn hlo Q2 hQ2_cont GPL2, hGq_ae, hGP_ae] with y h1 h2 h3 h4 h5
    rw [h1]; simp only [Pi.sub_apply]; rw [h2, h3, h4, h5]; dsimp only [Q1, Q2, w_re]; ring
  have hWim_ae : (W_im0 : ℝ → ℝ) =ᵐ[volume.restrict (symE S.P.lo S.P.hi)] w_im := by
    filter_upwards [Lp.coeFn_add (mulL2CLM hlo Q1 hQ1_cont GPL2) (mulL2CLM hlo Q2 hQ2_cont GqL2),
      mulL2CLM_coeFn hlo Q1 hQ1_cont GPL2, mulL2CLM_coeFn hlo Q2 hQ2_cont GqL2, hGq_ae, hGP_ae] with y h1 h2 h3 h4 h5
    rw [h1]; simp only [Pi.add_apply]; rw [h2, h3, h4, h5]; dsimp only [Q1, Q2, w_im]; ring
  -- Algebraic eigenfunction identities on `Icc lo hi` from `hqD` and `hPK`!
  have hD_ae_pos : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
      S.P.φ y * GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) y =
        S.UB B y * (q : ℝ → ℝ) y + z * (P : ℝ → ℝ) y := by
    have h1 := opDCLM_coeFn hS hκ hB q
    rw [hqD] at h1
    filter_upwards [h1, ae_μEplus_iff.1 (Lp.coeFn_smul (-z) P), ae_restrict_mem measurableSet_Icc] with y hy1 hy2 hy
    have hsm : ((-z • P : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) y = -z * (P : ℝ → ℝ) y := by
      simpa [smul_eq_mul] using hy2
    rw [hsm] at hy1
    unfold Shear.opD Shear.Gev at hy1
    have hUB_abs : |S.UB B y| = S.UB B y := abs_of_pos (lt_of_lt_of_le hc (by
      unfold Shear.UB; linarith [hS.U_lower y hy, mul_nonneg hB (le_trans hlo.le hy.1)]))
    rw [hUB_abs, hS.hg] at hy1
    have heq_G : (∫ y' in S.P.lo..S.P.hi, (gker κ (y - y') + gker κ (y + y')) * (S.P.φ y' * (q : ℝ → ℝ) y')) =
        GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) y := rfl
    rw [heq_G] at hy1; linarith
  have hK_ae_pos : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
      S.P.φ y * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) y =
        S.UB B y * (P : ℝ → ℝ) y - z * (q : ℝ → ℝ) y := by
    have h1 := opKCLM_coeFn hS hκ hB P
    rw [hPK] at h1
    filter_upwards [h1, ae_μEplus_iff.1 (Lp.coeFn_smul z q), ae_restrict_mem measurableSet_Icc] with y hy1 hy2 hy
    have hsm : ((z • q : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) y = z * (q : ℝ → ℝ) y := by
      simpa [smul_eq_mul] using hy2
    rw [hsm] at hy1
    unfold Shear.opK Shear.God at hy1
    have hUB_abs : |S.UB B y| = S.UB B y := abs_of_pos (lt_of_lt_of_le hc (by
      unfold Shear.UB; linarith [hS.U_lower y hy, mul_nonneg hB (le_trans hlo.le hy.1)]))
    rw [hUB_abs, hS.hg] at hy1
    have heq_G : (∫ y' in S.P.lo..S.P.hi, (gker κ (y - y') - gker κ (y + y')) * (S.P.φ y' * (P : ℝ → ℝ) y')) =
        GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) y := rfl
    rw [heq_G] at hy1; linarith
  -- Pointwise algebraic consequence on `Icc lo hi`: `φ(y) w_re(y) = q(y)`, `φ(y) w_re(-y) = -q(y)`,
  -- `φ(y) w_im(y) = P(y)`, `φ(y) w_im(-y) = P(y)` a.e.!
  have hφw_pos : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
      S.P.φ y * w_re y = (q : ℝ → ℝ) y ∧ S.P.φ y * w_re (-y) = -((q : ℝ → ℝ) y) ∧
      S.P.φ y * w_im y = (P : ℝ → ℝ) y ∧ S.P.φ y * w_im (-y) = (P : ℝ → ℝ) y := by
    filter_upwards [hD_ae_pos, hK_ae_pos, ae_restrict_mem measurableSet_Icc] with y hD hK hy
    have hy_pos : 0 < y := lt_of_lt_of_le hlo hy.1
    have hden_ne : S.UB B y ^ 2 + z ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have hGev_p : Gevq y = GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) y := by
      dsimp [Gevq]; rw [abs_of_pos hy_pos]
    have hGev_n : Gevq (-y) = GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) y := by
      dsimp [Gevq]; rw [abs_neg, abs_of_pos hy_pos]
    have hGod_p : GodP y = GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) y := by
      dsimp [GodP]; rw [Real.sign_of_pos hy_pos, one_mul, abs_of_pos hy_pos]
    have hGod_n : GodP (-y) = -GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) y := by
      dsimp [GodP]; rw [Real.sign_of_neg (neg_lt_zero.2 hy_pos), abs_neg, abs_of_pos hy_pos]; ring
    have hodd_U : S.UB B (-y) = -S.UB B y := stripUB_odd hS B y
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [w_re]; rw [hGev_p, hGod_p, mul_div_assoc', div_eq_iff hden_ne]
      have : S.P.φ y * (S.UB B y * GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) y -
          z * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) y) =
          S.UB B y * (S.P.φ y * GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) y) -
          z * (S.P.φ y * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) y) := by ring
      rw [this, hD, hK]; ring
    · dsimp only [w_re]; rw [hGev_n, hGod_n, hodd_U, mul_div_assoc', neg_sq, div_eq_iff hden_ne]
      have : S.P.φ y * (-S.UB B y * GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) y -
          z * -GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) y) =
          -(S.UB B y * (S.P.φ y * GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) y) -
          z * (S.P.φ y * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) y)) := by ring
      rw [this, hD, hK]; ring
    · dsimp only [w_im]; rw [hGev_p, hGod_p, mul_div_assoc', div_eq_iff hden_ne]
      have : S.P.φ y * (S.UB B y * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) y +
          z * GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) y) =
          S.UB B y * (S.P.φ y * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) y) +
          z * (S.P.φ y * GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) y) := by ring
      rw [this, hD, hK]; ring
    · dsimp only [w_im]; rw [hGev_n, hGod_n, hodd_U, mul_div_assoc', neg_sq, div_eq_iff hden_ne]
      have : S.P.φ y * (-S.UB B y * -GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) y +
          z * GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) y) =
          S.UB B y * (S.P.φ y * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) y) +
          z * (S.P.φ y * GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) y) := by ring
      rw [this, hD, hK]; ring
  -- Deduce `p * W_re0 =ᵐ qExt` and `p * W_im0 =ᵐ PExt` on `symE`!
  have hpW_ae : (∀ᵐ t ∂(volume.restrict (symE S.P.lo S.P.hi)),
      S.P.p t * (W_re0 : ℝ → ℝ) t = (qExt : ℝ → ℝ) t) ∧
      (∀ᵐ t ∂(volume.restrict (symE S.P.lo S.P.hi)),
      S.P.p t * (W_im0 : ℝ → ℝ) t = (PExt : ℝ → ℝ) t) := by
    have hboth : ∀ᵐ t ∂(volume.restrict (symE S.P.lo S.P.hi)),
        S.P.p t * w_re t = (if 0 ≤ t then (1 : ℝ) else 1) * S.P.φ t * (q : ℝ → ℝ) |t| ∧
        S.P.p t * w_im t = (if 0 ≤ t then (1 : ℝ) else -1) * S.P.φ t * (P : ℝ → ℝ) |t| := by
      rw [symE_eq_union hlo, ae_restrict_union_iff]
      constructor
      · have hneg_φw : ∀ᵐ t ∂(volume.restrict (Icc (-S.P.hi) (-S.P.lo))),
            S.P.φ (-t) * w_re t = -((q : ℝ → ℝ) (-t)) ∧ S.P.φ (-t) * w_im t = (P : ℝ → ℝ) (-t) := by
          filter_upwards [measurePreserving_neg_Icc_to_pos.quasiMeasurePreserving.ae hφw_pos] with t ht
          have h1 := ht.2.1; have h2 := ht.2.2.2
          rw [neg_neg] at h1 h2
          exact ⟨h1, h2⟩
        filter_upwards [hneg_φw, ae_restrict_mem measurableSet_Icc] with t ht htI
        have ht_neg : t < 0 := lt_of_le_of_lt htI.2 (neg_lt_zero.2 hlo)
        have hφ_ev : S.P.φ (-t) = S.P.φ t := hS.strip.φ_even t
        rw [hφ_ev] at ht
        unfold Profile.p
        simp only [Real.sign_of_neg ht_neg, not_le.2 ht_neg, ↓reduceIte, abs_of_neg ht_neg]
        constructor
        · calc -1 * S.P.φ t ^ 2 * w_re t = -(S.P.φ t * (S.P.φ t * w_re t)) := by ring
            _ = -(S.P.φ t * -(q : ℝ → ℝ) (-t)) := by rw [ht.1]
            _ = 1 * S.P.φ t * (q : ℝ → ℝ) (-t) := by ring
        · calc -1 * S.P.φ t ^ 2 * w_im t = -(S.P.φ t * (S.P.φ t * w_im t)) := by ring
            _ = -(S.P.φ t * (P : ℝ → ℝ) (-t)) := by rw [ht.2]
            _ = -1 * S.P.φ t * (P : ℝ → ℝ) (-t) := by ring
      · filter_upwards [hφw_pos, ae_restrict_mem measurableSet_Icc] with t ht htI
        have ht_pos : 0 < t := lt_of_lt_of_le hlo htI.1
        unfold Profile.p
        simp only [Real.sign_of_pos ht_pos, ht_pos.le, ↓reduceIte, abs_of_pos ht_pos]
        constructor
        · calc 1 * S.P.φ t ^ 2 * w_re t = S.P.φ t * (S.P.φ t * w_re t) := by ring
            _ = 1 * S.P.φ t * (q : ℝ → ℝ) t := by rw [ht.1]; ring
        · calc 1 * S.P.φ t ^ 2 * w_im t = S.P.φ t * (S.P.φ t * w_im t) := by ring
            _ = 1 * S.P.φ t * (P : ℝ → ℝ) t := by rw [ht.2.2.1]; ring
    constructor
    · filter_upwards [hWre_ae, hqExt_ae, hboth] with t h1 h2 h3; rw [h1, h2, h3.1]
    · filter_upwards [hWim_ae, hPExt_ae, hboth] with t h1 h2 h3; rw [h1, h2, h3.2]
  have hsub : Icc S.P.lo S.P.hi ⊆ symE S.P.lo S.P.hi := by rw [symE_eq_union hlo]; exact subset_union_right
  have hWre_pos : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)), (W_re0 : ℝ → ℝ) y = w_re y :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hWre_ae
  have hWre_neg : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)), (W_re0 : ℝ → ℝ) (-y) = w_re (-y) :=
    ae_mono (Measure.restrict_mono hsub le_rfl) (measurePreserving_neg_symE.quasiMeasurePreserving.ae hWre_ae)
  have hWim_pos : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)), (W_im0 : ℝ → ℝ) y = w_im y :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hWim_ae
  have hWim_neg : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)), (W_im0 : ℝ → ℝ) (-y) = w_im (-y) :=
    ae_mono (Measure.restrict_mono hsub le_rfl) (measurePreserving_neg_symE.quasiMeasurePreserving.ae hWim_ae)
  refine ⟨W_re0, W_im0, hWre_ae, hWim_ae, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    constructor
    · rw [← hconv_q y]; refine integral_congr_ae ?_
      filter_upwards [hpW_ae.1] with t ht; rw [ht]
    · rw [← hconv_P y]; refine integral_congr_ae ?_
      filter_upwards [hpW_ae.2] with t ht; rw [ht]
  · refine L2Eplus.ext ?_
    filter_upwards [evenSignL2CLM_coeFn hS W_re0, hWre_pos, hWre_neg, hφw_pos] with y hev hp hn hφw
    rw [hev, hp, hn]
    have : (1 / 2 : ℝ) * S.P.φ y * (w_re y - w_re (-y)) =
        (1 / 2 : ℝ) * (S.P.φ y * w_re y - S.P.φ y * w_re (-y)) := by ring
    rw [this, hφw.1, hφw.2.1]; ring
  · refine L2Eplus.ext ?_
    filter_upwards [oddSignL2CLM_coeFn hS W_re0, ae_μEplus_iff.1 (Lp.coeFn_zero ℝ 2 (μEplus S.P.lo S.P.hi)),
      hWre_pos, hWre_neg, hφw_pos] with y hodd hz0 hp hn hφw
    rw [hodd, hz0, hp, hn]
    have : (1 / 2 : ℝ) * S.P.φ y * (w_re y + w_re (-y)) =
        (1 / 2 : ℝ) * (S.P.φ y * w_re y + S.P.φ y * w_re (-y)) := by ring
    rw [this, hφw.1, hφw.2.1]; simp
  · refine L2Eplus.ext ?_
    filter_upwards [evenSignL2CLM_coeFn hS W_im0, ae_μEplus_iff.1 (Lp.coeFn_zero ℝ 2 (μEplus S.P.lo S.P.hi)),
      hWim_pos, hWim_neg, hφw_pos] with y hev hz0 hp hn hφw
    rw [hev, hz0, hp, hn]
    have : (1 / 2 : ℝ) * S.P.φ y * (w_im y - w_im (-y)) =
        (1 / 2 : ℝ) * (S.P.φ y * w_im y - S.P.φ y * w_im (-y)) := by ring
    rw [this, hφw.2.2.1, hφw.2.2.2]; simp
  · refine L2Eplus.ext ?_
    filter_upwards [oddSignL2CLM_coeFn hS W_im0, hWim_pos, hWim_neg, hφw_pos] with y hodd hp hn hφw
    rw [hodd, hp, hn]
    have : (1 / 2 : ℝ) * S.P.φ y * (w_im y + w_im (-y)) =
        (1 / 2 : ℝ) * (S.P.φ y * w_im y + S.P.φ y * w_im (-y)) := by ring
    rw [this, hφw.2.2.1, hφw.2.2.2]; ring
  · have hGq_n : ‖GqL2‖ ≤ κ⁻¹ * (Mφ0 * ‖q‖) :=
      ((gkerConvL2CLM hlo hκ).le_opNorm qExt).trans
        (mul_le_mul (gkerConvL2CLM_opNorm_le hlo hκ) hqExt_norm (norm_nonneg _) (inv_pos.2 hκ).le)
    have hGP_n : ‖GPL2‖ ≤ κ⁻¹ * (Mφ0 * ‖P‖) :=
      ((gkerConvL2CLM hlo hκ).le_opNorm PExt).trans
        (mul_le_mul (gkerConvL2CLM_opNorm_le hlo hκ) hPExt_norm (norm_nonneg _) (inv_pos.2 hκ).le)
    have hre_n : ‖W_re0‖ ≤ c⁻¹ * ‖GqL2‖ + c⁻¹ * ‖GPL2‖ :=
      (norm_sub_le _ _).trans (add_le_add (mulL2CLM_norm_le hlo hQ1_cont (inv_pos.2 hc).le hQ1_bd GqL2)
        (mulL2CLM_norm_le hlo hQ2_cont (inv_pos.2 hc).le hQ2_bd GPL2))
    have him_n : ‖W_im0‖ ≤ c⁻¹ * ‖GPL2‖ + c⁻¹ * ‖GqL2‖ :=
      (norm_add_le _ _).trans (add_le_add (mulL2CLM_norm_le hlo hQ1_cont (inv_pos.2 hc).le hQ1_bd GPL2)
        (mulL2CLM_norm_le hlo hQ2_cont (inv_pos.2 hc).le hQ2_bd GqL2))
    have h1 : ‖W_re0‖ + ‖W_im0‖ ≤ 2 * c⁻¹ * Mφ0 * κ⁻¹ * (‖q‖ + ‖P‖) := by
      have hc_inv : 0 ≤ c⁻¹ := (inv_pos.2 hc).le
      have := mul_le_mul_of_nonneg_left hGq_n hc_inv
      have := mul_le_mul_of_nonneg_left hGP_n hc_inv
      linarith
    have hC0_ge : 2 * c⁻¹ * Mφ0 ≤ C₀ := by dsimp [C₀]; linarith
    have hnn : 0 ≤ κ⁻¹ * (‖q‖ + ‖P‖) := mul_nonneg (inv_pos.2 hκ).le (add_nonneg (norm_nonneg _) (norm_nonneg _))
    calc ‖W_re0‖ + ‖W_im0‖ ≤ (2 * c⁻¹ * Mφ0) * (κ⁻¹ * (‖q‖ + ‖P‖)) := by linarith
      _ ≤ C₀ * (κ⁻¹ * (‖q‖ + ‖P‖)) := mul_le_mul_of_nonneg_right hC0_ge hnn
      _ = C₀ * κ⁻¹ * (‖q‖ + ‖P‖) := by ring

/-- **Uniform `H^j(E)` eigenfunction lift (`sqg.tex` l.1827 & `(e:lift)`):**
for every order `j : ℕ`, there exists `C_lift > 0` (depending only on `S, c, C, j`) such that
for ANY `κ > 0`, `B ≥ 0`, `z > 0`, and any critical eigenpair `(q, P)` with
`opDCLM hS hκ hB q = (-z) • P` and `opKCLM hS hκ hB P = z • q`, there exist
`W_re, W_im : H1D S.P.lo S.P.hi j` satisfying:
1. Exact `0`-th derivative equal to `(U_B Gev(φ q) - z sg God(φ P)) / (U_B² + z²)` and
   `(U_B sg God(φ P) + z Gev(φ q)) / (U_B² + z²)` (a.e. for all `j`, pointwise on `symE` for `1 ≤ j`);
2. Exact eigenfunction equations `graphOpSingle W_re = (-z) • W_im` and `graphOpSingle W_im = z • W_re`;
3. Exact sign-projection identities `evenSign W_re = q, oddSign W_re = 0, evenSign W_im = 0, oddSign W_im = P`;
4. Uniform polynomial bound `‖W_re‖ + ‖W_im‖ ≤ C_lift * (1 + B + z) ^ ((2 * j + 1) * j) * (1 + κ⁻¹) ^ (j + 1) * (‖q‖ + ‖P‖)`. -/
theorem exists_eigenLiftH1D {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (j : ℕ) :
    ∃ C_lift : ℝ, 0 < C_lift ∧ ∀ {κ B z : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B), 0 < z →
      ∀ {q P : L2Eplus S.P.lo S.P.hi},
      opDCLM hS hκ hB q = (-z) • P → opKCLM hS hκ hB P = z • q →
      ∃ W_re W_im : H1D S.P.lo S.P.hi j,
        (H1D.derivRep S.P.lo S.P.hi j W_re 0 =ᵐ[volume.restrict (symE S.P.lo S.P.hi)]
          fun y => (S.UB B y * GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) |y| -
            z * (Real.sign y * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) |y|)) /
            (S.UB B y ^ 2 + z ^ 2)) ∧
        (H1D.derivRep S.P.lo S.P.hi j W_im 0 =ᵐ[volume.restrict (symE S.P.lo S.P.hi)]
          fun y => (S.UB B y * (Real.sign y * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) |y|) +
            z * GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) |y|) /
            (S.UB B y ^ 2 + z ^ 2)) ∧
        (1 ≤ j → ∀ y ∈ symE S.P.lo S.P.hi,
          H1D.derivRep S.P.lo S.P.hi j W_re 0 y =
            (S.UB B y * GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) |y| -
              z * (Real.sign y * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) |y|)) /
              (S.UB B y ^ 2 + z ^ 2) ∧
          H1D.derivRep S.P.lo S.P.hi j W_im 0 y =
            (S.UB B y * (Real.sign y * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) |y|) +
              z * GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) |y|) /
              (S.UB B y ^ 2 + z ^ 2)) ∧
        graphOpSingle hS j hκ B W_re = (-z) • W_im ∧
        graphOpSingle hS j hκ B W_im = z • W_re ∧
        evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_re) = q ∧
        oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_re) = 0 ∧
        evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_im) = 0 ∧
        oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_im) = P ∧
        ‖W_re‖ + ‖W_im‖ ≤
          C_lift * (1 + B + z) ^ ((2 * j + 1) * j) * (1 + κ⁻¹) ^ (j + 1) * (‖q‖ + ‖P‖) := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  have hp_cd := profileP_contDiff hS.strip
  have hp_z := profileP_zero_outside hS.strip
  -- Step 1: Inductive bootstrap producing `(W_re, W_im) : H1D lo hi r × H1D lo hi r` for every `r`
  have hboot : ∀ r : ℕ, ∃ C_r : ℝ, 0 < C_r ∧ ∀ {κ B z : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B), 0 < z →
      ∀ {q P : L2Eplus S.P.lo S.P.hi},
      opDCLM hS hκ hB q = (-z) • P → opKCLM hS hκ hB P = z • q →
      ∃ W_re W_im : H1D S.P.lo S.P.hi r,
        (H1D.derivRep S.P.lo S.P.hi r W_re 0 =ᵐ[volume.restrict (symE S.P.lo S.P.hi)]
          fun y => (S.UB B y * GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) |y| -
            z * (Real.sign y * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) |y|)) /
            (S.UB B y ^ 2 + z ^ 2)) ∧
        (H1D.derivRep S.P.lo S.P.hi r W_im 0 =ᵐ[volume.restrict (symE S.P.lo S.P.hi)]
          fun y => (S.UB B y * (Real.sign y * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) |y|) +
            z * GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) |y|) /
            (S.UB B y ^ 2 + z ^ 2)) ∧
        (1 ≤ r → ∀ y ∈ symE S.P.lo S.P.hi,
          H1D.derivRep S.P.lo S.P.hi r W_re 0 y =
            (S.UB B y * GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) |y| -
              z * (Real.sign y * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) |y|)) /
              (S.UB B y ^ 2 + z ^ 2) ∧
          H1D.derivRep S.P.lo S.P.hi r W_im 0 y =
            (S.UB B y * (Real.sign y * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) |y|) +
              z * GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) |y|) /
              (S.UB B y ^ 2 + z ^ 2)) ∧
        ‖W_re‖ + ‖W_im‖ ≤
          C_r * (1 + B + z) ^ ((2 * r + 1) * r) * (1 + κ⁻¹) ^ (r + 1) * (‖q‖ + ‖P‖) := by
    intro r
    induction r with
    | zero =>
      obtain ⟨C₀, hC0_pos, hC0⟩ := eigenLift_L2_base hS
      refine ⟨C₀, hC0_pos, fun {κ B z} hκ hB hz {q P} hqD hPK => ?_⟩
      obtain ⟨W_re0, W_im0, hre_ae, him_ae, _, _, _, _, _, hnorm⟩ := hC0 hκ hB hz hqD hPK
      refine ⟨(W_re0, Fin.elim0), (W_im0, Fin.elim0), hre_ae, him_ae, fun h => by omega, ?_⟩
      have hnr : ‖((W_re0, Fin.elim0) : H1D S.P.lo S.P.hi 0)‖ = ‖W_re0‖ := by
        rw [Prod.norm_def, show ‖(Fin.elim0 : Fin 0 → ℝ × ℝ)‖ = 0 by simp [Pi.norm_def], max_eq_left (norm_nonneg _)]
      have hni : ‖((W_im0, Fin.elim0) : H1D S.P.lo S.P.hi 0)‖ = ‖W_im0‖ := by
        rw [Prod.norm_def, show ‖(Fin.elim0 : Fin 0 → ℝ × ℝ)‖ = 0 by simp [Pi.norm_def], max_eq_left (norm_nonneg _)]
      rw [hnr, hni, mul_zero, pow_zero, mul_one, zero_add, pow_one]
      have hk_le : κ⁻¹ ≤ 1 + κ⁻¹ := by linarith
      exact hnorm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le hC0_pos.le)
        (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    | succ r ih =>
      obtain ⟨C_r, hCr_pos, hCr⟩ := ih
      obtain ⟨C_gain, hCg_pos, hCg⟩ := gkerConvH1D_gain hlo hlt r hp_cd hp_z
      obtain ⟨C_op, hCop_nn, hCop⟩ := H1D.mulSmoothCLM_opNorm_le hlo hlt (r + 1)
      obtain ⟨C_q, hCq_pos, hCq⟩ := eigenLift_coeff_bounds hS (r + 1)
      obtain ⟨C₀, _, hbase⟩ := eigenLift_L2_base hS
      set C_next : ℝ := (2 * C_op * C_q * C_gain + 1) * C_r
      refine ⟨C_next, by positivity, fun {κ B z} hκ hB hz {q P} hqD hPK => ?_⟩
      obtain ⟨W_re_r, W_im_r, hre_ae_r, him_ae_r, _, hnorm_r⟩ := hCr hκ hB hz hqD hPK
      obtain ⟨W_re0, W_im0, hre0_ae, him0_ae, hconv0, _, _, _, _, _⟩ := hbase hκ hB hz hqD hPK
      obtain ⟨G_re, _, hGre_pt, hGre_norm⟩ := hCg hκ W_re_r
      obtain ⟨G_im, _, hGim_pt, hGim_norm⟩ := hCg hκ W_im_r
      obtain ⟨hQ1_cd, hQ2_cd, hQ_bd⟩ := hCq hB hz
      set Q1 : ℝ → ℝ := fun y => S.UB B y / (S.UB B y ^ 2 + z ^ 2)
      set Q2 : ℝ → ℝ := fun y => z / (S.UB B y ^ 2 + z ^ 2)
      set W_re := H1D.mulSmoothCLM hlo hlt (r + 1) Q1 hQ1_cd G_re - H1D.mulSmoothCLM hlo hlt (r + 1) Q2 hQ2_cd G_im
      set W_im := H1D.mulSmoothCLM hlo hlt (r + 1) Q1 hQ1_cd G_im + H1D.mulSmoothCLM hlo hlt (r + 1) Q2 hQ2_cd G_re
      have hGre_eq : ∀ y ∈ symE S.P.lo S.P.hi,
          H1D.derivRep S.P.lo S.P.hi (r + 1) G_re 0 y =
            GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) |y| := fun y hy => by
        rw [hGre_pt y hy, ← (hconv0 y).1]
        refine integral_congr_ae ?_
        filter_upwards [hre_ae_r, hre0_ae] with t h1 h2; rw [h1, h2]
      have hGim_eq : ∀ y ∈ symE S.P.lo S.P.hi,
          H1D.derivRep S.P.lo S.P.hi (r + 1) G_im 0 y =
            Real.sign y * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) |y| := fun y hy => by
        rw [hGim_pt y hy, ← (hconv0 y).2]
        refine integral_congr_ae ?_
        filter_upwards [him_ae_r, him0_ae] with t h1 h2; rw [h1, h2]
      have hpt : ∀ y ∈ symE S.P.lo S.P.hi,
          H1D.derivRep S.P.lo S.P.hi (r + 1) W_re 0 y =
            (S.UB B y * GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) |y| -
              z * (Real.sign y * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) |y|)) /
              (S.UB B y ^ 2 + z ^ 2) ∧
          H1D.derivRep S.P.lo S.P.hi (r + 1) W_im 0 y =
            (S.UB B y * (Real.sign y * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) |y|) +
              z * GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) |y|) /
              (S.UB B y ^ 2 + z ^ 2) := fun y hy => by
        have hsub_pt : ∀ u v : H1D S.P.lo S.P.hi (r + 1),
            H1D.derivRep S.P.lo S.P.hi (r + 1) (u - v) 0 y =
              H1D.derivRep S.P.lo S.P.hi (r + 1) u 0 y - H1D.derivRep S.P.lo S.P.hi (r + 1) v 0 y := fun u v => by
          rw [sub_eq_add_neg, H1D.derivRep_add_pt hlo hlt (r + 1) u (-v) (Nat.succ_pos r) hy,
            show -v = (-1 : ℝ) • v by simp, H1D.derivRep_smul_pt hlo (r + 1) (-1) v (Nat.succ_pos r) hy]; ring
        have hm1 := (H1D.mulSmoothCLM_derivRep hlo hlt (r + 1) Q1 hQ1_cd G_re 0 (Nat.zero_le _)).2 (Nat.succ_pos r) y hy
        have hm2 := (H1D.mulSmoothCLM_derivRep hlo hlt (r + 1) Q2 hQ2_cd G_im 0 (Nat.zero_le _)).2 (Nat.succ_pos r) y hy
        have hm3 := (H1D.mulSmoothCLM_derivRep hlo hlt (r + 1) Q1 hQ1_cd G_im 0 (Nat.zero_le _)).2 (Nat.succ_pos r) y hy
        have hm4 := (H1D.mulSmoothCLM_derivRep hlo hlt (r + 1) Q2 hQ2_cd G_re 0 (Nat.zero_le _)).2 (Nat.succ_pos r) y hy
        simp only [Nat.zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, Nat.sub_self,
          iteratedDeriv_zero, one_mul] at hm1 hm2 hm3 hm4
        constructor
        · rw [hsub_pt, hm1, hm2, hGre_eq y hy, hGim_eq y hy]; dsimp only [Q1, Q2]; ring
        · rw [H1D.derivRep_add_pt hlo hlt (r + 1) _ _ (Nat.succ_pos r) hy, hm3, hm4, hGim_eq y hy, hGre_eq y hy]
          dsimp only [Q1, Q2]; ring
      refine ⟨W_re, W_im, ?_, ?_, fun _ => hpt, ?_⟩
      · filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy; exact (hpt y hy).1
      · filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy; exact (hpt y hy).2
      · set M_q : ℝ := C_q * (1 + B + z) ^ (2 * (r + 1) + 1)
        have hMq_nn : 0 ≤ M_q := by positivity
        have hQ1_op := hCop Q1 hQ1_cd M_q hMq_nn fun k hk y hy => (hQ_bd k hk y hy).1
        have hQ2_op := hCop Q2 hQ2_cd M_q hMq_nn fun k hk y hy => (hQ_bd k hk y hy).2
        have hre_le : ‖W_re‖ ≤ C_op * M_q * ‖G_re‖ + C_op * M_q * ‖G_im‖ :=
          (norm_sub_le _ _).trans (add_le_add
            (((H1D.mulSmoothCLM hlo hlt (r + 1) Q1 hQ1_cd).le_opNorm G_re).trans
              (mul_le_mul_of_nonneg_right hQ1_op (norm_nonneg _)))
            (((H1D.mulSmoothCLM hlo hlt (r + 1) Q2 hQ2_cd).le_opNorm G_im).trans
              (mul_le_mul_of_nonneg_right hQ2_op (norm_nonneg _))))
        have him_le : ‖W_im‖ ≤ C_op * M_q * ‖G_im‖ + C_op * M_q * ‖G_re‖ :=
          (norm_add_le _ _).trans (add_le_add
            (((H1D.mulSmoothCLM hlo hlt (r + 1) Q1 hQ1_cd).le_opNorm G_im).trans
              (mul_le_mul_of_nonneg_right hQ1_op (norm_nonneg _)))
            (((H1D.mulSmoothCLM hlo hlt (r + 1) Q2 hQ2_cd).le_opNorm G_re).trans
              (mul_le_mul_of_nonneg_right hQ2_op (norm_nonneg _))))
        have hsum_G : ‖G_re‖ + ‖G_im‖ ≤ C_gain * (1 + κ⁻¹) * (‖W_re_r‖ + ‖W_im_r‖) := by linarith
        have h1Bz : 1 ≤ 1 + B + z := by linarith
        have hexp_le : (2 * (r + 1) + 1) + (2 * r + 1) * r ≤ (2 * (r + 1) + 1) * (r + 1) := by nlinarith
        have hpow_Bz : (1 + B + z) ^ (2 * (r + 1) + 1) * (1 + B + z) ^ ((2 * r + 1) * r) ≤
            (1 + B + z) ^ ((2 * (r + 1) + 1) * (r + 1)) := by
          rw [← pow_add]; exact pow_le_pow_right₀ h1Bz hexp_le
        have hpow_k : (1 + κ⁻¹) * (1 + κ⁻¹) ^ (r + 1) = (1 + κ⁻¹) ^ (r + 1 + 1) := by ring
        have hC_le : 2 * C_op * C_q * C_gain * C_r ≤ C_next := by dsimp [C_next]; nlinarith
        calc ‖W_re‖ + ‖W_im‖
            ≤ 2 * C_op * M_q * (‖G_re‖ + ‖G_im‖) := by linarith
          _ ≤ 2 * C_op * M_q * (C_gain * (1 + κ⁻¹) * (‖W_re_r‖ + ‖W_im_r‖)) :=
              mul_le_mul_of_nonneg_left hsum_G (by positivity)
          _ ≤ 2 * C_op * M_q * (C_gain * (1 + κ⁻¹) *
                (C_r * (1 + B + z) ^ ((2 * r + 1) * r) * (1 + κ⁻¹) ^ (r + 1) * (‖q‖ + ‖P‖))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_r (by positivity)) (by positivity)
          _ = (2 * C_op * C_q * C_gain * C_r) *
                ((1 + B + z) ^ (2 * (r + 1) + 1) * (1 + B + z) ^ ((2 * r + 1) * r)) *
                ((1 + κ⁻¹) * (1 + κ⁻¹) ^ (r + 1)) * (‖q‖ + ‖P‖) := by dsimp [M_q]; ring
          _ ≤ C_next * (1 + B + z) ^ ((2 * (r + 1) + 1) * (r + 1)) * (1 + κ⁻¹) ^ (r + 1 + 1) * (‖q‖ + ‖P‖) := by
              rw [hpow_k]
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul hC_le hpow_Bz (by positivity) (by positivity)) (by positivity))
                (add_nonneg (norm_nonneg _) (norm_nonneg _))
  -- Step 2: Combine with `eigenLift_L2_base` to verify eigenfunction & sign-projection identities!
  obtain ⟨C_lift, hClift_pos, hClift⟩ := hboot j
  obtain ⟨_, _, hbase⟩ := eigenLift_L2_base hS
  refine ⟨C_lift, hClift_pos, fun {κ B z} hκ hB hz {q P} hqD hPK => ?_⟩
  obtain ⟨W_re, W_im, hre_ae, him_ae, hpt, hnorm⟩ := hClift hκ hB hz hqD hPK
  obtain ⟨W_re0, W_im0, hre0_ae, him0_ae, hconv0, hev_re, hodd_re, hev_im, hodd_im, _⟩ := hbase hκ hB hz hqD hPK
  have hL2_re : H1D.derivL2CLM hlo hlt j 0 W_re = W_re0 := by
    ext1
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) W_re, hre_ae, hre0_ae] with y h1 h2 h3
    rw [h1, h2, h3]
  have hL2_im : H1D.derivL2CLM hlo hlt j 0 W_im = W_im0 := by
    ext1
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) W_im, him_ae, him0_ae] with y h1 h2 h3
    rw [h1, h2, h3]
  refine ⟨W_re, W_im, hre_ae, him_ae, hpt, ?_, ?_, ?_, ?_, ?_, ?_, hnorm⟩
  · -- `graphOpSingle W_re = (-z) • W_im` via `H1D.ext_of_derivL2_zero`
    refine H1D.ext_of_derivL2_zero hlo hlt j ?_
    rw [map_smul]
    ext1
    filter_upwards [graphOpSingle_derivRep_zero hS j hκ B W_re,
      Lp.coeFn_smul (-z) (H1D.derivL2CLM hlo hlt j 0 W_im),
      H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) W_im, hre_ae, him_ae] with y hM hsm hL2 hre_y him_y
    rw [hM, hsm]; simp only [Pi.smul_apply, smul_eq_mul]; rw [hL2, hre_y, him_y]
    have hconv_eq : (∫ t in symE S.P.lo S.P.hi, gkerRaw κ (y - t) * (S.P.p t * H1D.derivRep S.P.lo S.P.hi j W_re 0 t)) =
        GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (q : ℝ → ℝ) t) |y| := by
      rw [← (hconv0 y).1]; refine integral_congr_ae ?_
      filter_upwards [hre_ae, hre0_ae] with t h1 h2; rw [h1, h2]
    rw [hconv_eq]
    have hden_ne : S.UB B y ^ 2 + z ^ 2 ≠ 0 := ne_of_gt (by positivity)
    field_simp [hden_ne]; ring
  · -- `graphOpSingle W_im = z • W_re` via `H1D.ext_of_derivL2_zero`
    refine H1D.ext_of_derivL2_zero hlo hlt j ?_
    rw [map_smul]
    ext1
    filter_upwards [graphOpSingle_derivRep_zero hS j hκ B W_im,
      Lp.coeFn_smul z (H1D.derivL2CLM hlo hlt j 0 W_re),
      H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) W_re, hre_ae, him_ae] with y hM hsm hL2 hre_y him_y
    rw [hM, hsm]; simp only [Pi.smul_apply, smul_eq_mul]; rw [hL2, hre_y, him_y]
    have hconv_eq : (∫ t in symE S.P.lo S.P.hi, gkerRaw κ (y - t) * (S.P.p t * H1D.derivRep S.P.lo S.P.hi j W_im 0 t)) =
        Real.sign y * GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * (P : ℝ → ℝ) t) |y| := by
      rw [← (hconv0 y).2]; refine integral_congr_ae ?_
      filter_upwards [him_ae, him0_ae] with t h1 h2; rw [h1, h2]
    rw [hconv_eq]
    have hden_ne : S.UB B y ^ 2 + z ^ 2 ≠ 0 := ne_of_gt (by positivity)
    field_simp [hden_ne]; ring
  · rwa [hL2_re]
  · rwa [hL2_re]
  · rwa [hL2_im]
  · rwa [hL2_im]

/-- Exact eigenvector and pair-projection properties of the lifted pair
`Z_αβ = (α • W_re - β • W_im, -(β • W_re + α • W_im))` matching `Passage.lean`'s `liftZ`! -/
theorem eigenLiftPair_props {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (j : ℕ)
    {κ B z : ℝ} (hκ : 0 < κ) (q P : L2Eplus S.P.lo S.P.hi)
    {W_re W_im : H1D S.P.lo S.P.hi j}
    (hM_re : graphOpSingle hS j hκ B W_re = (-z) • W_im)
    (hM_im : graphOpSingle hS j hκ B W_im = z • W_re)
    (hev_re : evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_re) = q)
    (hodd_re : oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_re) = 0)
    (hev_im : evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_im) = 0)
    (hodd_im : oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_im) = P)
    (α β : ℝ) :
    let Z : H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j :=
      (α • W_re - β • W_im, -(β • W_re + α • W_im))
    graphOpPair hS j hκ B Z = (κ * z) • Z ∧
    toPair2CLM hS j Z = α • (q, P) ∧
    toPair1CLM hS j Z = (-β) • (q, P) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply Prod.ext
    · simp only [graphOpPair_apply, Prod.smul_fst, map_neg, map_add, map_smul, hM_re, hM_im]
      module
    · simp only [graphOpPair_apply, Prod.smul_snd, map_sub, map_smul, hM_re, hM_im]
      module
  · apply Prod.ext
    · simp only [toPair2CLM_apply, Prod.smul_fst, map_sub, map_smul, hev_re, hev_im, smul_zero, sub_zero]
    · simp only [toPair2CLM_apply, Prod.smul_snd, map_neg, map_add, map_smul, hodd_re, hodd_im, smul_zero,
        zero_add, neg_neg]
  · apply Prod.ext
    · simp only [toPair1CLM_apply, Prod.smul_fst, map_neg, map_add, map_smul, hev_re, hev_im, smul_zero,
        add_zero]
      rw [neg_smul]
    · simp only [toPair1CLM_apply, Prod.smul_snd, map_sub, map_smul, hodd_re, hodd_im, smul_zero,
        zero_sub]
      rw [neg_smul]

end SQG.PassageAux
