/-
`sqg.tex`, Section 10.2 (`p:terminal`, lines 1963–2064):
Two-band `L²` a priori bound `(e:terminallow)`, finite-dimensional Galerkin shooting existence
and uniqueness for `K ≥ 3N/2`, and full continuous uniqueness for `IsTerminalSolData`.

1. **High-frequency coercive form `bandCoercOpH` & zero-loss self-transport IBP:**
   `pairCoercCLM`, `modeCoercCLM`, `bandCoercOpH` on `ModeVec S.P (bandHFinset N K)`,
   exact symmetry & antisymmetry with `bandFlatOpCLM`, uniform coercivity for `κ ≥ (5/4) λ_c`,
   `multU - O(κ⁻¹)` decomposition, zero-loss self-transport IBP `high_self_transport_inner_le`,
   and sharp `O(1/h)` weighted energy bound `bandH_weighted_energy_bound`.
2. **Band representations & `ProjEq` ↔ `growCoordCLM` equivalence:**
   exact correspondence between `ProjEq` / `liftZGal` / `ranP` and `growCoordCLM` / `projPlusCLM`,
   exact mild representation on `𝒯` and `𝒪₊` via `FrozenBands.bandSolveWeighted` & `bandSolveAdj`,
   and mode-`0` weighted `L²` bound.
3. **Uniform-in-`K` two-band a priori bound `galerkin_apriori_L2`:**
   9-block frequency coupling via `OpScaled.{cSmOp_dx_projT_L2_bound_anyLam, RvOp_projT_L2_bound_anyLam,
   RvOp_hmLe_horiz_bound_anyLam}` + `Terminal.twoBand_apriori`, yielding `(e:terminallow)` with
   sharp `C' * L^{24.5} * (A₁ + A₂)` bound for both `wtdFn (fullGalSynth U)` and `ranP α β`.
4. **Finite-dimensional shooting & continuous uniqueness:**
   `galerkin_terminal_exists_unique` (for every `K ≥ 3N/2`) and `isTerminalSol_unique`.

Strictly upstream of `Sqg/Strip/Terminal.lean`; zero local `sorry`s.
-/
import Sqg.Strip.TermClose.FullGalerkin

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal ENNReal BigOperators Classical

noncomputable section

namespace SQG.TermClose

open SQG SQG.Cyl SQG.PassageAux

/-! ### Elementary helpers -/

private lemma withLp_prod_norm_sq {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (x : WithLp 2 (E × F)) : ‖x‖ ^ 2 = ‖x.ofLp.1‖ ^ 2 + ‖x.ofLp.2‖ ^ 2 := by
  have h := WithLp.prod_norm_eq_of_L2 x
  rw [h, Real.sq_sqrt (by positivity)]; rfl

private lemma measurePreserving_neg_Icc_pos {lo hi : ℝ} :
    MeasurePreserving Neg.neg (volume.restrict (Icc lo hi)) (volume.restrict (Icc (-hi) (-lo))) := by
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Icc (-hi) (-lo) = Icc lo hi := by
    ext y; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage (s := Icc (-hi) (-lo)) measurableSet_Icc
  rwa [hpre] at h

private lemma measurePreserving_neg_Icc_neg {lo hi : ℝ} :
    MeasurePreserving Neg.neg (volume.restrict (Icc (-hi) (-lo))) (volume.restrict (Icc lo hi)) := by
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Icc lo hi = Icc (-hi) (-lo) := by
    ext y; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage (s := Icc lo hi) measurableSet_Icc
  rwa [hpre] at h

private lemma continuousOn_memLp_symE {lo hi : ℝ} (hlo : 0 < lo) {f : ℝ → ℝ}
    (hf : ContinuousOn f (symE lo hi)) : MemLp f 2 (volume.restrict (symE lo hi)) := by
  obtain ⟨M, hM⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn hf
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_symE hlo).measure_lt_top⟩
  refine MemLp.of_bound (hf.aestronglyMeasurable (measurableSet_symE hlo)) (max M 0) ?_
  filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
  exact (hM y hy).trans (le_max_left _ _)

private lemma memLp_symE_of_branches {lo hi : ℝ} (hlo : 0 < lo) {f : ℝ → ℝ}
    (hneg : MemLp f 2 (volume.restrict (Icc (-hi) (-lo))))
    (hpos : MemLp f 2 (volume.restrict (Icc lo hi))) :
    MemLp f 2 (volume.restrict (symE lo hi)) := by
  rw [symE_eq_union hlo, Measure.restrict_union
    (Set.disjoint_left.2 fun y h1 h2 => by linarith [h1.2, h2.1, hlo]) measurableSet_Icc]
  exact hneg.add_measure hpos

private lemma shear_U_contDiff {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ContDiff ℝ ∞ S.U := by
  rw [hS.hU]; exact stripU_contDiff hS.strip

private lemma H1D_derivRep_continuousOn {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (r : ℕ) (hr : 1 ≤ r)
    (u : H1D lo hi r) : ContinuousOn (H1D.derivRep lo hi r u 0) (symE lo hi) := by
  obtain ⟨⟨hpos, _⟩, ⟨hneg, _⟩⟩ := H1D_contDiffOn_derivRep_branches hlo hlt r u 0 0 (by omega)
  rw [symE_eq_union hlo]
  exact hneg.continuousOn.union_of_isClosed hpos.continuousOn isClosed_Icc isClosed_Icc

private lemma setIntegral_neg_Icc {lo hi : ℝ} (g : ℝ → ℝ) :
    (∫ y in Icc (-hi) (-lo), g y) = ∫ y in Icc lo hi, g (-y) := by
  have hpre : (MeasurableEquiv.neg ℝ : ℝ → ℝ) ⁻¹' Icc (-hi) (-lo) = Icc lo hi := by
    ext y; simp only [mem_preimage, MeasurableEquiv.neg_apply, mem_Icc]
    constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
  have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) (volume : Measure ℝ) (volume : Measure ℝ) :=
    Measure.measurePreserving_neg volume
  have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding g (Icc (-hi) (-lo))
  rw [hpre] at h1
  exact h1.symm

private lemma integrableOn_neg_Icc {lo hi : ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Icc (-hi) (-lo)) volume) :
    IntegrableOn (fun y => g (-y)) (Icc lo hi) volume := by
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Icc (-hi) (-lo) = Icc lo hi := by
    ext y; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage measurableSet_Icc (s := Icc (-hi) (-lo))
  rw [hpre] at hmp
  exact hmp.integrable_comp_of_integrable hg

/-! ### Part 1: Coercive high-frequency form `bandCoercOpH`, `multU - O(κ⁻¹)` split, and IBP -/

section CoerciveHigh

/-- Diagonal coercive operator `(e, f) ↦ (𝒟(κ, 0) e, 𝒦(κ, 0) f)` on `PairH S.P`. -/
def pairCoercCLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ : ℝ} (hκ : 0 < κ) :
    PairH S.P →L[ℝ] PairH S.P :=
  let D := opDCLM hS hκ le_rfl
  let K := opKCLM hS hκ le_rfl
  let M : ℝ := max ‖D‖ ‖K‖
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg D) (le_max_left _ _)
  LinearMap.mkContinuous
    { toFun := fun p => WithLp.toLp 2 (D p.ofLp.1, K p.ofLp.2)
      map_add' := fun x y => by
        apply WithLp.ofLp_injective; apply Prod.ext
        · exact map_add D x.ofLp.1 y.ofLp.1
        · exact map_add K x.ofLp.2 y.ofLp.2
      map_smul' := fun r x => by
        apply WithLp.ofLp_injective; apply Prod.ext
        · exact map_smul D r x.ofLp.1
        · exact map_smul K r x.ofLp.2 }
    M
    (fun p => by
      have hsq : ‖WithLp.toLp 2 (D p.ofLp.1, K p.ofLp.2)‖ ^ 2 ≤ (M * ‖p‖) ^ 2 := by
        rw [withLp_prod_norm_sq, mul_pow, withLp_prod_norm_sq p]
        dsimp only [WithLp.ofLp_toLp]
        have h1 : ‖D p.ofLp.1‖ ≤ M * ‖p.ofLp.1‖ :=
          (D.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        have h2 : ‖K p.ofLp.2‖ ≤ M * ‖p.ofLp.2‖ :=
          (K.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
        have h1sq : ‖D p.ofLp.1‖ ^ 2 ≤ M ^ 2 * ‖p.ofLp.1‖ ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        have h2sq : ‖K p.ofLp.2‖ ^ 2 ≤ M ^ 2 * ‖p.ofLp.2‖ ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h2 2
        linarith
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM_nn (norm_nonneg p))).1 hsq)

lemma pairCoercCLM_apply {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ : ℝ} (hκ : 0 < κ)
    (p : PairH S.P) :
    pairCoercCLM hS hκ p = WithLp.toLp 2 (opDCLM hS hκ le_rfl p.ofLp.1, opKCLM hS hκ le_rfl p.ofLp.2) := rfl

lemma pairCoercCLM_inner {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ : ℝ} (hκ : 0 < κ)
    (p q : PairH S.P) :
    ⟪p, pairCoercCLM hS hκ q⟫ =
      ⟪p.ofLp.1, opDCLM hS hκ le_rfl q.ofLp.1⟫ + ⟪p.ofLp.2, opKCLM hS hκ le_rfl q.ofLp.2⟫ := by
  rw [WithLp.prod_inner_apply, pairCoercCLM_apply]

lemma pairCoercCLM_symm {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ : ℝ} (hκ : 0 < κ)
    (p q : PairH S.P) :
    ⟪p, pairCoercCLM hS hκ q⟫ = ⟪pairCoercCLM hS hκ p, q⟫ := by
  rw [pairCoercCLM_inner, WithLp.prod_inner_apply, pairCoercCLM_apply]
  dsimp only [WithLp.ofLp_toLp]
  exact congrArg₂ (· + ·)
    (opDCLM_isSymmetric hS hκ le_rfl p.ofLp.1 q.ofLp.1).symm
    (opKCLM_isSymmetric hS hκ le_rfl p.ofLp.2 q.ofLp.2).symm

/-- Exact skew-symmetry of `pairOpW` with respect to `pairCoercCLM`:
`⟪pairOpW p, pairCoercCLM p⟫ = 0`. -/
lemma pairCoercCLM_pairOpW_zero {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ : ℝ} (hκ : 0 < κ)
    (p : PairH S.P) :
    ⟪pairOpW hS hκ p, pairCoercCLM hS hκ p⟫ = 0 := by
  rw [pairCoercCLM_inner, pairOpW_apply]
  dsimp only [WithLp.ofLp_toLp]
  rw [inner_neg_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  rw [real_inner_comm (opKCLM hS hκ le_rfl p.ofLp.2) (opDCLM hS hκ le_rfl p.ofLp.1)]
  ring

/-- Uniform high-frequency coercivity of `pairCoercCLM` for `κ ≥ (5/4) * S.lamC`. -/
lemma pairCoercCLM_coercive {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ {κ : ℝ} (hκ : 0 < κ),
      (5 / 4 : ℝ) * S.lamC ≤ κ →
      ∀ p : PairH S.P,
        c₀ * ‖p‖ ^ 2 ≤ ⟪p, pairCoercCLM hS hκ p⟫ ∧
        ⟪p, pairCoercCLM hS hκ p⟫ ≤ C₀ * ‖p‖ ^ 2 := by
  obtain ⟨cD, CD, hcD, hCD, hDbd⟩ := Terminal.high_freq_D_coercive hS
  obtain ⟨cK, CK, hcK, hCK, hKbd⟩ := Terminal.high_freq_K_coercive hS
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  refine ⟨min cD cK, max CD CK, lt_min hcD hcK, lt_of_lt_of_le hCD (le_max_left _ _), ?_⟩
  intro κ hκ hκ_ge p
  have hκ0 : 0 < (5 / 4 : ℝ) * S.lamC := by positivity
  have hmono := (forms_monotone hS κ ((5 / 4 : ℝ) * S.lamC) 0 0 hκ0 hκ_ge le_rfl le_rfl
    (p.ofLp.1 : ℝ → ℝ) (L2Eplus_is_L2 p.ofLp.1)).1
  have hD := hDbd κ 0 (p.ofLp.1 : ℝ → ℝ) hκ_ge le_rfl (L2Eplus_is_L2 p.ofLp.1) hmono
  have hK := hKbd κ 0 (p.ofLp.2 : ℝ → ℝ) hκ_ge le_rfl (L2Eplus_is_L2 p.ofLp.2)
  have hp1_ip : S.ip (p.ofLp.1 : ℝ → ℝ) (p.ofLp.1 : ℝ → ℝ) = ‖p.ofLp.1‖ ^ 2 := by
    rw [← L2Eplus_inner_eq_ip hS, real_inner_self_eq_norm_sq]
  have hp2_ip : S.ip (p.ofLp.2 : ℝ → ℝ) (p.ofLp.2 : ℝ → ℝ) = ‖p.ofLp.2‖ ^ 2 := by
    rw [← L2Eplus_inner_eq_ip hS, real_inner_self_eq_norm_sq]
  rw [pairCoercCLM_inner, opDCLM_inner, opKCLM_inner, withLp_prod_norm_sq p]
  rw [add_zero, mul_one, hp1_ip] at hD
  rw [add_zero, mul_one, hp2_ip] at hK
  have hc1 : min cD cK ≤ cD := min_le_left _ _
  have hc2 : min cD cK ≤ cK := min_le_right _ _
  have hC1 : CD ≤ max CD CK := le_max_left _ _
  have hC2 : CK ≤ max CD CK := le_max_right _ _
  constructor
  · nlinarith [sq_nonneg ‖p.ofLp.1‖, sq_nonneg ‖p.ofLp.2‖]
  · nlinarith [sq_nonneg ‖p.ofLp.1‖, sq_nonneg ‖p.ofLp.2‖]

/-- Coercive operator on `ModeH S.P` transported through the isometry `toPair12CLM` / `ofPair12CLM`. -/
def modeCoercCLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ : ℝ} (hκ : 0 < κ) :
    ModeH S.P →L[ℝ] ModeH S.P :=
  let B := pairCoercCLM hS hκ
  let diag : WithLp 2 (PairH S.P × PairH S.P) →L[ℝ] WithLp 2 (PairH S.P × PairH S.P) :=
    LinearMap.mkContinuous
      { toFun := fun pp => WithLp.toLp 2 (B pp.ofLp.1, B pp.ofLp.2)
        map_add' := fun x y => by
          apply WithLp.ofLp_injective; apply Prod.ext <;> exact map_add B _ _
        map_smul' := fun r x => by
          apply WithLp.ofLp_injective; apply Prod.ext <;> exact map_smul B r _ }
      ‖B‖
      (fun pp => by
        have hsq : ‖WithLp.toLp 2 (B pp.ofLp.1, B pp.ofLp.2)‖ ^ 2 ≤ (‖B‖ * ‖pp‖) ^ 2 := by
          rw [withLp_prod_norm_sq, mul_pow, withLp_prod_norm_sq pp]
          dsimp only [WithLp.ofLp_toLp]
          have h1 : ‖B pp.ofLp.1‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖pp.ofLp.1‖ ^ 2 := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm _) 2
          have h2 : ‖B pp.ofLp.2‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖pp.ofLp.2‖ ^ 2 := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm _) 2
          linarith
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg B) (norm_nonneg pp))).1 hsq)
  (ofPair12CLM hS.strip).comp (diag.comp (toPair12CLM hS.strip))

lemma toPair12_inner_eq {P : Profile} (hP : P.IsStrip) (x y : ModeH P) :
    ⟪toPair12CLM hP x, toPair12CLM hP y⟫ = ⟪x, y⟫ := by
  have h1 := toPair12_norm_eq hP (x + y)
  have h2 := toPair12_norm_eq hP (x - y)
  rw [map_add] at h1
  rw [map_sub] at h2
  have hsq1 : ‖toPair12CLM hP x + toPair12CLM hP y‖ ^ 2 = ‖x + y‖ ^ 2 := by rw [h1]
  have hsq2 : ‖toPair12CLM hP x - toPair12CLM hP y‖ ^ 2 = ‖x - y‖ ^ 2 := by rw [h2]
  rw [norm_add_sq_real, norm_add_sq_real] at hsq1
  rw [norm_sub_sq_real, norm_sub_sq_real] at hsq2
  linarith

lemma toPair12_modeCoercCLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ : ℝ} (hκ : 0 < κ)
    (v : ModeH S.P) :
    toPair12CLM hS.strip (modeCoercCLM hS hκ v) =
      WithLp.toLp 2 (pairCoercCLM hS hκ (toPair12CLM hS.strip v).ofLp.1,
        pairCoercCLM hS hκ (toPair12CLM hS.strip v).ofLp.2) := by
  unfold modeCoercCLM
  simp only [ContinuousLinearMap.comp_apply]
  exact toPair12_ofPair12 hS.strip _

lemma modeCoercCLM_inner {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ : ℝ} (hκ : 0 < κ)
    (x y : ModeH S.P) :
    ⟪x, modeCoercCLM hS hκ y⟫ =
      ⟪(toPair12CLM hS.strip x).ofLp.1, pairCoercCLM hS hκ (toPair12CLM hS.strip y).ofLp.1⟫ +
      ⟪(toPair12CLM hS.strip x).ofLp.2, pairCoercCLM hS hκ (toPair12CLM hS.strip y).ofLp.2⟫ := by
  rw [← toPair12_inner_eq hS.strip x (modeCoercCLM hS hκ y), toPair12_modeCoercCLM,
    WithLp.prod_inner_apply]

lemma modeCoercCLM_symm {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ : ℝ} (hκ : 0 < κ)
    (x y : ModeH S.P) :
    ⟪x, modeCoercCLM hS hκ y⟫ = ⟪modeCoercCLM hS hκ x, y⟫ := by
  have hcomm : ⟪modeCoercCLM hS hκ x, y⟫ = ⟪y, modeCoercCLM hS hκ x⟫ := real_inner_comm _ _
  rw [modeCoercCLM_inner, hcomm, modeCoercCLM_inner]
  rw [pairCoercCLM_symm hS hκ (toPair12CLM hS.strip x).ofLp.1,
    pairCoercCLM_symm hS hκ (toPair12CLM hS.strip x).ofLp.2,
    real_inner_comm (pairCoercCLM hS hκ (toPair12CLM hS.strip x).ofLp.1),
    real_inner_comm (pairCoercCLM hS hκ (toPair12CLM hS.strip x).ofLp.2)]

lemma modeCoercCLM_flatModeOp_zero {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ : ℝ} (hκ : 0 < κ)
    (v : ModeH S.P) :
    ⟪flatModeOpCLM hS hκ v, modeCoercCLM hS hκ v⟫ = 0 := by
  rw [modeCoercCLM_inner, toPair12_flatModeOpCLM]
  dsimp only [WithLp.ofLp_toLp]
  rw [pairCoercCLM_pairOpW_zero, pairCoercCLM_pairOpW_zero, add_zero]

lemma modeCoercCLM_coercive {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ {κ : ℝ} (hκ : 0 < κ),
      (5 / 4 : ℝ) * S.lamC ≤ κ →
      ∀ v : ModeH S.P,
        c₀ * ‖v‖ ^ 2 ≤ ⟪v, modeCoercCLM hS hκ v⟫ ∧
        ⟪v, modeCoercCLM hS hκ v⟫ ≤ C₀ * ‖v‖ ^ 2 := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hbd⟩ := pairCoercCLM_coercive hS
  refine ⟨c₀, C₀, hc₀, hC₀, fun hκ hκ_ge v => ?_⟩
  have h1 := hbd hκ hκ_ge (toPair12CLM hS.strip v).ofLp.1
  have h2 := hbd hκ hκ_ge (toPair12CLM hS.strip v).ofLp.2
  have hnorm : ‖v‖ ^ 2 = ‖(toPair12CLM hS.strip v).ofLp.1‖ ^ 2 + ‖(toPair12CLM hS.strip v).ofLp.2‖ ^ 2 := by
    rw [← toPair12_norm_eq hS.strip v, withLp_prod_norm_sq]
  rw [modeCoercCLM_inner, hnorm]
  constructor <;> linarith

/-! #### `multU - O(κ⁻¹)` decomposition of `modeCoercCLM` -/

private lemma multU_L2E_memLp {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (w : L2E S.P.lo S.P.hi) :
    MemLp (fun y => S.U |y| * (w : ℝ → ℝ) y) 2 (volume.restrict (symE S.P.lo S.P.hi)) := by
  have hlo := hS.strip.lo_pos
  have hU_cont : ContinuousOn (fun y : ℝ => S.U |y|) (symE S.P.lo S.P.hi) :=
    ((shear_U_contDiff hS).continuous.comp continuous_abs).continuousOn
  obtain ⟨M, hM⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn hU_cont
  refine ((Lp.memLp w).norm.const_mul (max M 0)).mono'
    ((hU_cont.aestronglyMeasurable (measurableSet_symE hlo)).mul (Lp.memLp w).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((show abs (S.U |y|) ≤ M by simpa [Real.norm_eq_abs] using hM y hy).trans (le_max_left _ _)) (abs_nonneg _)

/-- Pointwise multiplication by `S.U |y|` on `L2E S.P.lo S.P.hi`. -/
def multU_L2E {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    L2E S.P.lo S.P.hi →L[ℝ] L2E S.P.lo S.P.hi :=
  have hlo := hS.strip.lo_pos
  have hU_cont : ContinuousOn (fun y : ℝ => S.U |y|) (symE S.P.lo S.P.hi) :=
    ((shear_U_contDiff hS).continuous.comp continuous_abs).continuousOn
  let M_U : ℝ := max ((isCompact_symE hlo).exists_bound_of_continuousOn hU_cont).choose 0
  have hMU_nn : 0 ≤ M_U := le_max_right _ _
  have hMU_bd : ∀ y ∈ symE S.P.lo S.P.hi, abs (S.U |y|) ≤ M_U := fun y hy =>
    (show abs (S.U |y|) ≤ _ by simpa [Real.norm_eq_abs] using
      ((isCompact_symE hlo).exists_bound_of_continuousOn hU_cont).choose_spec y hy).trans (le_max_left _ _)
  LinearMap.mkContinuous
    { toFun := fun w => (multU_L2E_memLp hS w).toLp (fun y => S.U |y| * (w : ℝ → ℝ) y)
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(multU_L2E_memLp hS (u + v)).coeFn_toLp, Lp.coeFn_add u v,
          Lp.coeFn_add ((multU_L2E_memLp hS u).toLp _) ((multU_L2E_memLp hS v).toLp _),
          (multU_L2E_memLp hS u).coeFn_toLp, (multU_L2E_memLp hS v).coeFn_toLp] with y h1 h2 h3 h4 h5
        rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5]; ring
      map_smul' := fun r u => by
        apply Lp.ext
        filter_upwards [(multU_L2E_memLp hS (r • u)).coeFn_toLp, Lp.coeFn_smul r u,
          Lp.coeFn_smul r ((multU_L2E_memLp hS u).toLp _), (multU_L2E_memLp hS u).coeFn_toLp] with y h1 h2 h3 h4
        rw [h1, h2, RingHom.id_apply, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h4]; ring }
    M_U
    (fun w => by
      have hsq : ‖(multU_L2E_memLp hS w).toLp (fun y => S.U |y| * (w : ℝ → ℝ) y)‖ ^ 2 ≤ (M_U * ‖w‖) ^ 2 := by
        rw [L2E_norm_sq_eq_symE hlo, mul_pow, L2E_norm_sq_eq_symE hlo, ← integral_const_mul]
        have h1 : (∫ y in symE S.P.lo S.P.hi, ((multU_L2E_memLp hS w).toLp (fun y => S.U |y| * (w : ℝ → ℝ) y) : ℝ → ℝ) y ^ 2) =
            ∫ y in symE S.P.lo S.P.hi, (S.U |y| * (w : ℝ → ℝ) y) ^ 2 :=
          integral_congr_ae (by filter_upwards [(multU_L2E_memLp hS w).coeFn_toLp] with y hy; rw [hy])
        rw [h1]
        refine integral_mono_ae (multU_L2E_memLp hS w).integrable_sq ((Lp.memLp w).integrable_sq.const_mul _) ?_
        filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
        rw [mul_pow]
        have hU2 : S.U |y| ^ 2 ≤ M_U ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) (hMU_bd y hy) 2
          rwa [sq_abs] at this
        exact mul_le_mul_of_nonneg_right hU2 (sq_nonneg _)
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hMU_nn (norm_nonneg w))).1 hsq)

lemma multU_L2E_coeFn {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (w : L2E S.P.lo S.P.hi) :
    ((multU_L2E hS w : L2E S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict S.P.E]
      fun y => S.U |y| * (w : ℝ → ℝ) y :=
  (multU_L2E_memLp hS w).coeFn_toLp

private lemma multU_Eplus_memLp {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (e : L2Eplus S.P.lo S.P.hi) :
    MemLp (fun y => S.U y * (e : ℝ → ℝ) y) 2 (μEplus S.P.lo S.P.hi) := by
  have hU_cont : ContinuousOn S.U S.P.Eplus := (shear_U_contDiff hS).continuous.continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hU_cont
  refine memLp_μEplus_iff.2 <| ((L2Eplus_is_L2 e).norm.const_mul (max M 0)).mono'
    ((hU_cont.aestronglyMeasurable measurableSet_Icc).mul (L2Eplus_is_L2 e).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((show |S.U y| ≤ M by simpa [Real.norm_eq_abs] using hM y hy).trans (le_max_left _ _)) (abs_nonneg _)

/-- Pointwise multiplication by `S.U y` on `L2Eplus S.P.lo S.P.hi`. -/
def multU_Eplus {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi :=
  have hle := hS.strip.lo_lt_hi.le
  have hU_cont : ContinuousOn S.U S.P.Eplus := (shear_U_contDiff hS).continuous.continuousOn
  let M_U : ℝ := max (isCompact_Icc.exists_bound_of_continuousOn hU_cont).choose 0
  have hMU_nn : 0 ≤ M_U := le_max_right _ _
  have hMU_bd : ∀ y ∈ S.P.Eplus, |S.U y| ≤ M_U := fun y hy =>
    (show |S.U y| ≤ _ by simpa [Real.norm_eq_abs] using
      (isCompact_Icc.exists_bound_of_continuousOn hU_cont).choose_spec y hy).trans (le_max_left _ _)
  LinearMap.mkContinuous
    { toFun := fun e => (multU_Eplus_memLp hS e).toLp (fun y => S.U y * (e : ℝ → ℝ) y)
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(multU_Eplus_memLp hS (u + v)).coeFn_toLp, Lp.coeFn_add u v,
          Lp.coeFn_add ((multU_Eplus_memLp hS u).toLp _) ((multU_Eplus_memLp hS v).toLp _),
          (multU_Eplus_memLp hS u).coeFn_toLp, (multU_Eplus_memLp hS v).coeFn_toLp] with y h1 h2 h3 h4 h5
        rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5]; ring
      map_smul' := fun r u => by
        apply Lp.ext
        filter_upwards [(multU_Eplus_memLp hS (r • u)).coeFn_toLp, Lp.coeFn_smul r u,
          Lp.coeFn_smul r ((multU_Eplus_memLp hS u).toLp _), (multU_Eplus_memLp hS u).coeFn_toLp] with y h1 h2 h3 h4
        rw [h1, h2, RingHom.id_apply, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h4]; ring }
    M_U
    (fun e => by
      have hsq : ‖(multU_Eplus_memLp hS e).toLp (fun y => S.U y * (e : ℝ → ℝ) y)‖ ^ 2 ≤ (M_U * ‖e‖) ^ 2 := by
        rw [L2Eplus_norm_sq_eq hle, mul_pow, L2Eplus_norm_sq_eq hle,
          intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
        have h1 : (∫ y in Icc S.P.lo S.P.hi, ((multU_Eplus_memLp hS e).toLp (fun y => S.U y * (e : ℝ → ℝ) y) : ℝ → ℝ) y ^ 2) =
            ∫ y in Icc S.P.lo S.P.hi, (S.U y * (e : ℝ → ℝ) y) ^ 2 :=
          integral_congr_ae (by filter_upwards [ae_μEplus_iff.1 (multU_Eplus_memLp hS e).coeFn_toLp] with y hy; rw [hy])
        rw [h1, mul_left_comm, ← integral_const_mul (M_U ^ 2)]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)
        refine integral_mono_ae (memLp_μEplus_iff.1 (multU_Eplus_memLp hS e)).integrable_sq
          ((L2Eplus_is_L2 e).integrable_sq.const_mul _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        rw [mul_pow]
        have hU2 : S.U y ^ 2 ≤ M_U ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) (hMU_bd y hy) 2
          rwa [sq_abs] at this
        exact mul_le_mul_of_nonneg_right hU2 (sq_nonneg _)
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hMU_nn (norm_nonneg e))).1 hsq)

lemma multU_Eplus_coeFn {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (e : L2Eplus S.P.lo S.P.hi) :
    ((multU_Eplus hS e : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus]
      fun y => S.U y * (e : ℝ → ℝ) y :=
  ae_μEplus_iff.1 (multU_Eplus_memLp hS e).coeFn_toLp

/-- Multiplication by `S.U |y|` on `ModeH S.P`: `(c, s) ↦ (S.U |·| * c, S.U |·| * s)`. -/
def multUModeCLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ModeH S.P →L[ℝ] ModeH S.P :=
  let U := multU_L2E hS
  LinearMap.mkContinuous
    { toFun := fun v => WithLp.toLp 2 (U v.ofLp.1, U v.ofLp.2)
      map_add' := fun x y => by
        apply WithLp.ofLp_injective; apply Prod.ext
        · exact map_add U x.ofLp.1 y.ofLp.1
        · exact map_add U x.ofLp.2 y.ofLp.2
      map_smul' := fun r x => by
        apply WithLp.ofLp_injective; apply Prod.ext
        · exact map_smul U r x.ofLp.1
        · exact map_smul U r x.ofLp.2 }
    ‖U‖
    (fun v => by
      have hsq : ‖WithLp.toLp 2 (U v.ofLp.1, U v.ofLp.2)‖ ^ 2 ≤ (‖U‖ * ‖v‖) ^ 2 := by
        rw [withLp_prod_norm_sq, mul_pow, withLp_prod_norm_sq v]
        dsimp only [WithLp.ofLp_toLp]
        have h1 : ‖U v.ofLp.1‖ ^ 2 ≤ ‖U‖ ^ 2 * ‖v.ofLp.1‖ ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (U.le_opNorm _) 2
        have h2 : ‖U v.ofLp.2‖ ^ 2 ≤ ‖U‖ ^ 2 * ‖v.ofLp.2‖ ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (U.le_opNorm _) 2
        linarith
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg U) (norm_nonneg v))).1 hsq)

/-- Nonlocal part `nonlocModeCLM := multUModeCLM - modeCoercCLM`, with operator norm `O(κ⁻¹)`. -/
def nonlocModeCLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {κ : ℝ} (hκ : 0 < κ) :
    ModeH S.P →L[ℝ] ModeH S.P :=
  multUModeCLM hS - modeCoercCLM hS hκ

lemma modeCoercCLM_eq_multU_sub_nonloc {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {κ : ℝ} (hκ : 0 < κ) (v : ModeH S.P) :
    modeCoercCLM hS hκ v = multUModeCLM hS v - nonlocModeCLM hS hκ v := by
  change modeCoercCLM hS hκ v = multUModeCLM hS v - (multUModeCLM hS v - modeCoercCLM hS hκ v)
  abel

/-- Intertwining `evenPartCLM (multU_L2E w) = multU_Eplus (evenPartCLM w)` and
`oddPartCLM (multU_L2E w) = multU_Eplus (oddPartCLM w)`. -/
private lemma even_odd_multU_L2E {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (w : L2E S.P.lo S.P.hi) :
    evenPartCLM hS.strip.lo_pos hS.strip.lo_lt_hi.le (multU_L2E hS w) =
      multU_Eplus hS (evenPartCLM hS.strip.lo_pos hS.strip.lo_lt_hi.le w) ∧
    oddPartCLM hS.strip.lo_pos hS.strip.lo_lt_hi.le (multU_L2E hS w) =
      multU_Eplus hS (oddPartCLM hS.strip.lo_pos hS.strip.lo_lt_hi.le w) := by
  have hlo := hS.strip.lo_pos
  have hle := hS.strip.lo_lt_hi.le
  have hE_pos : Icc S.P.lo S.P.hi ⊆ S.P.E := fun y hy => by
    rw [profile_E_eq_union hS.strip]; exact Or.inr hy
  have hae_pos : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
      ((multU_L2E hS w : L2E S.P.lo S.P.hi) : ℝ → ℝ) y = S.U y * (w : ℝ → ℝ) y := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hE_pos (multU_L2E_coeFn hS w),
      ae_restrict_mem measurableSet_Icc] with y hy hyI
    rw [hy, abs_of_pos (lt_of_lt_of_le hlo hyI.1)]
  have hae_neg : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
      ((multU_L2E hS w : L2E S.P.lo S.P.hi) : ℝ → ℝ) (-y) = S.U y * (w : ℝ → ℝ) (-y) := by
    have hE_neg : Icc (-S.P.hi) (-S.P.lo) ⊆ S.P.E := fun y hy => by
      rw [profile_E_eq_union hS.strip]; exact Or.inl hy
    have h1 := ae_restrict_of_ae_restrict_of_subset hE_neg (multU_L2E_coeFn hS w)
    filter_upwards [measurePreserving_neg_Icc_pos.quasiMeasurePreserving.ae h1,
      ae_restrict_mem measurableSet_Icc] with y hy hyI
    rw [hy, abs_neg, abs_of_pos (lt_of_lt_of_le hlo hyI.1)]
  constructor
  · apply Lp.ext; apply ae_μEplus_iff.2
    filter_upwards [evenPartCLM_coeFn hlo hle (multU_L2E hS w),
      multU_Eplus_coeFn hS (evenPartCLM hlo hle w),
      evenPartCLM_coeFn hlo hle w, hae_pos, hae_neg] with y h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]; ring
  · apply Lp.ext; apply ae_μEplus_iff.2
    filter_upwards [oddPartCLM_coeFn hlo hle (multU_L2E hS w),
      multU_Eplus_coeFn hS (oddPartCLM hlo hle w),
      oddPartCLM_coeFn hlo hle w, hae_pos, hae_neg] with y h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]; ring

/-- Uniform `O(κ⁻¹)` operator-norm bound on `multU_Eplus - opDCLM` and `multU_Eplus - opKCLM`,
hence on `nonlocModeCLM hS hκ`. -/
theorem nonlocModeCLM_opNorm_le {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ C_nl : ℝ, 0 < C_nl ∧ ∀ {κ : ℝ} (hκ : 0 < κ),
      ‖nonlocModeCLM hS hκ‖ ≤ C_nl / κ := by
  have hlo := hS.strip.lo_pos
  have hle := hS.strip.lo_lt_hi.le
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc S.P.lo S.P.hi)
    hS.strip.φ_smooth.continuous.continuousOn
  set M0 : ℝ := max Mφ 0
  have hM0_nn : 0 ≤ M0 := le_max_right _ _
  have h2hi : 0 < 2 * S.P.hi := by linarith [hS.strip.lo_pos, hS.strip.lo_lt_hi]
  refine ⟨2 * M0 ^ 2 + 1, by positivity, fun {κ} hκ => ?_⟩
  have hDK_bound : ∀ (sgn : ℝ), |sgn| = 1 →
      ∀ (e : L2Eplus S.P.lo S.P.hi) (Te : L2Eplus S.P.lo S.P.hi),
      (∀ᵐ y ∂(volume.restrict S.P.Eplus),
        (Te : ℝ → ℝ) y = S.P.φ y * ∫ y' in S.P.lo..S.P.hi,
          (S.g κ (y - y') + sgn * S.g κ (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y')) →
      ‖Te‖ ≤ (2 * M0 ^ 2) / κ * ‖e‖ := by
    intro sgn hsgn e Te hTe_ae
    let F : ℝ → ℝ := fun y => S.P.φ y * (e : ℝ → ℝ) y
    have hF_L2 : MemLp F 2 (volume.restrict (Icc S.P.lo S.P.hi)) := by
      refine ((L2Eplus_is_L2 e).norm.const_mul M0).mono'
        (hS.strip.φ_smooth.continuous.aestronglyMeasurable.mul (L2Eplus_is_L2 e).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        ((show |S.P.φ y| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ y hy).trans (le_max_left _ _)) (abs_nonneg _)
    let K : ℝ → ℝ := (Icc (-(2 * S.P.hi)) (2 * S.P.hi)).indicator (gkerRaw κ)
    have hK_int : Integrable K volume :=
      (integrable_indicator_iff measurableSet_Icc).2 (gkerRaw_L1_integral hκ).1.integrableOn
    have hK_L1 : (∫ v : ℝ, |K v|) ≤ κ⁻¹ := by
      have h1 : (fun v => |K v|) = K := by
        ext v; dsimp [K]; by_cases hv : v ∈ Icc (-(2 * S.P.hi)) (2 * S.P.hi)
        · rw [indicator_of_mem hv, abs_of_nonneg (gkerRaw_nonneg _ _)]
        · rw [indicator_of_notMem hv, abs_zero]
      rw [h1, integral_indicator measurableSet_Icc]
      calc (∫ v in Icc (-(2 * S.P.hi)) (2 * S.P.hi), gkerRaw κ v)
          ≤ ∫ v : ℝ, gkerRaw κ v :=
            setIntegral_le_integral (gkerRaw_L1_integral hκ).1 (Eventually.of_forall fun v => gkerRaw_nonneg κ v)
        _ = κ⁻¹ := (gkerRaw_L1_integral hκ).2
    have hb := l2_conv_bound measurableSet_Icc hK_int hF_L2
    have hneg_slice : ∀ᵐ y ∂volume, IntegrableOn (fun y' => K (-y - y') * F y') (Icc S.P.lo S.P.hi) volume :=
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hb.1
    have hF_sq : (∫ y in Icc S.P.lo S.P.hi, F y ^ 2) ≤ (M0 ^ 2 / 2) * ‖e‖ ^ 2 := by
      rw [L2Eplus_norm_sq_eq hle, intervalIntegral.integral_of_le hle,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo,
        show (M0 ^ 2 / 2) * (2 * ∫ y in Icc S.P.lo S.P.hi, (e : ℝ → ℝ) y ^ 2) =
          M0 ^ 2 * ∫ y in Icc S.P.lo S.P.hi, (e : ℝ → ℝ) y ^ 2 by ring, ← integral_const_mul]
      refine setIntegral_mono_on hF_L2.integrable_sq ((L2Eplus_is_L2 e).integrable_sq.const_mul _)
        measurableSet_Icc fun y hy => ?_
      dsimp [F]; rw [mul_pow]
      have h1 : S.P.φ y ^ 2 ≤ M0 ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _)
          ((show |S.P.φ y| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ y hy).trans (le_max_left Mφ 0)) 2
        rwa [sq_abs] at this
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    let C1 : ℝ → ℝ := fun y => ∫ y' in Icc S.P.lo S.P.hi, K (y - y') * F y'
    let C2 : ℝ → ℝ := fun y => ∫ y' in Icc S.P.lo S.P.hi, K (-y - y') * F y'
    have hC1_int : Integrable (fun y => C1 y ^ 2) volume := hb.2.1.integrable_sq
    have hC2_int : Integrable (fun y => C2 y ^ 2) volume :=
      hC1_int.comp_neg.congr (Eventually.of_forall fun _ => rfl)
    have hC1_le : (∫ y : ℝ, C1 y ^ 2) ≤ κ⁻¹ ^ 2 * ((M0 ^ 2 / 2) * ‖e‖ ^ 2) := by
      have hL1_nn : 0 ≤ ∫ v : ℝ, |K v| := integral_nonneg fun _ => abs_nonneg _
      have hF_nn : 0 ≤ ∫ y' in Icc S.P.lo S.P.hi, F y' ^ 2 := integral_nonneg fun _ => sq_nonneg _
      exact hb.2.2.trans (mul_le_mul (pow_le_pow_left₀ hL1_nn hK_L1 2) hF_sq hF_nn (by positivity))
    have hC2_le : (∫ y : ℝ, C2 y ^ 2) ≤ κ⁻¹ ^ 2 * ((M0 ^ 2 / 2) * ‖e‖ ^ 2) := by
      have heq : (∫ y : ℝ, C2 y ^ 2) = ∫ y : ℝ, C1 y ^ 2 := by
        have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) (volume : Measure ℝ) (volume : Measure ℝ) :=
          Measure.measurePreserving_neg volume
        exact hmp.integral_comp' (g := fun y => C1 y ^ 2)
      rw [heq]; exact hC1_le
    have hTe_sq_ae : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
        (Te : ℝ → ℝ) y ^ 2 ≤ 2 * M0 ^ 2 * (C1 y ^ 2 + C2 y ^ 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hTe_ae, ae_restrict_of_ae hb.1,
        ae_restrict_of_ae hneg_slice] with y hy hTe hy1 hy2
      have hφy : |S.P.φ y| ≤ M0 :=
        (show |S.P.φ y| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ y hy).trans (le_max_left _ _)
      have hInt_eq : (∫ y' in S.P.lo..S.P.hi, (S.g κ (y - y') + sgn * S.g κ (y + y')) * F y') =
          C1 y + sgn * C2 y := by
        have hg_eq : ∀ v, S.g κ v = gkerRaw κ v := fun v => by rw [hS.hg]; rfl
        simp_rw [hg_eq]
        rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← integral_const_mul,
          ← integral_add hy1 (hy2.const_mul sgn)]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
        have hm1 : y - y' ∈ Icc (-(2 * S.P.hi)) (2 * S.P.hi) :=
          ⟨by linarith [hy.1, hy'.2, hlo], by linarith [hy.2, hy'.1, hlo]⟩
        have hm2 : -y - y' ∈ Icc (-(2 * S.P.hi)) (2 * S.P.hi) :=
          ⟨by linarith [hy.2, hy'.2, hlo], by linarith [hy.1, hy'.1, hlo]⟩
        dsimp only [K]
        rw [indicator_of_mem hm1, indicator_of_mem hm2,
          show -y - y' = -(y + y') by ring, gkerRaw_neg]
        ring
      rw [hTe, hInt_eq, mul_pow]
      have hφ2 : S.P.φ y ^ 2 ≤ M0 ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hφy 2; rwa [sq_abs] at this
      have hsgn2 : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn, one_pow]
      have hsum2 : (C1 y + sgn * C2 y) ^ 2 ≤ 2 * (C1 y ^ 2 + C2 y ^ 2) := by
        have : (C1 y - sgn * C2 y) ^ 2 ≥ 0 := sq_nonneg _
        nlinarith [hsgn2]
      calc S.P.φ y ^ 2 * (C1 y + sgn * C2 y) ^ 2
          ≤ M0 ^ 2 * (2 * (C1 y ^ 2 + C2 y ^ 2)) :=
            mul_le_mul hφ2 hsum2 (sq_nonneg _) (sq_nonneg M0)
        _ = 2 * M0 ^ 2 * (C1 y ^ 2 + C2 y ^ 2) := by ring
    have hnorm_sq : ‖Te‖ ^ 2 ≤ ((2 * M0 ^ 2) / κ * ‖e‖) ^ 2 := by
      rw [L2Eplus_norm_sq_eq hle, intervalIntegral.integral_of_le hle,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
      have hmono := integral_mono_ae (L2Eplus_is_L2 Te).integrable_sq
        ((hC1_int.integrableOn.add hC2_int.integrableOn).const_mul (2 * M0 ^ 2)) hTe_sq_ae
      have hsub_le : (∫ y in Icc S.P.lo S.P.hi, 2 * M0 ^ 2 * (C1 y ^ 2 + C2 y ^ 2)) ≤
          2 * M0 ^ 2 * ((∫ y : ℝ, C1 y ^ 2) + ∫ y : ℝ, C2 y ^ 2) := by
        rw [integral_const_mul, integral_add hC1_int.integrableOn hC2_int.integrableOn]
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact setIntegral_le_integral hC1_int (Eventually.of_forall fun _ => sq_nonneg _)
        · exact setIntegral_le_integral hC2_int (Eventually.of_forall fun _ => sq_nonneg _)
      calc 2 * ∫ y in Icc S.P.lo S.P.hi, (Te : ℝ → ℝ) y ^ 2
          ≤ 2 * (2 * M0 ^ 2 * ((∫ y : ℝ, C1 y ^ 2) + ∫ y : ℝ, C2 y ^ 2)) :=
            mul_le_mul_of_nonneg_left (hmono.trans hsub_le) (by norm_num)
        _ ≤ 2 * (2 * M0 ^ 2 * (κ⁻¹ ^ 2 * ((M0 ^ 2 / 2) * ‖e‖ ^ 2) +
              κ⁻¹ ^ 2 * ((M0 ^ 2 / 2) * ‖e‖ ^ 2))) := by
            gcongr
        _ = ((2 * M0 ^ 2) / κ * ‖e‖) ^ 2 := by field_simp [hκ.ne']; ring
    exact (sq_le_sq₀ (norm_nonneg Te) (by positivity)).1 hnorm_sq
  have hD_sub : ∀ e : L2Eplus S.P.lo S.P.hi,
      ‖(multU_Eplus hS - opDCLM hS hκ le_rfl) e‖ ≤ (2 * M0 ^ 2) / κ * ‖e‖ := fun e => by
    refine hDK_bound 1 (by norm_num) e _ ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_μEplus_iff.1 (Lp.coeFn_sub (multU_Eplus hS e) (opDCLM hS hκ le_rfl e)),
      multU_Eplus_coeFn hS e, opDCLM_coeFn hS hκ le_rfl e] with y hy hsub hU hD
    have hUpos : 0 < S.U y := lt_of_lt_of_le hS.c_pos (hS.U_lower y hy)
    have hUB : |S.UB 0 y| = S.U y := by unfold Shear.UB; rw [zero_mul, add_zero, abs_of_pos hUpos]
    change ((multU_Eplus hS e - opDCLM hS hκ le_rfl e : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) y = _
    rw [hsub, Pi.sub_apply, hU, hD]; unfold Shear.opD Shear.Gev; rw [hUB]; simp only [one_mul]; ring
  have hK_sub : ∀ e : L2Eplus S.P.lo S.P.hi,
      ‖(multU_Eplus hS - opKCLM hS hκ le_rfl) e‖ ≤ (2 * M0 ^ 2) / κ * ‖e‖ := fun e => by
    refine hDK_bound (-1) (by norm_num) e _ ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_μEplus_iff.1 (Lp.coeFn_sub (multU_Eplus hS e) (opKCLM hS hκ le_rfl e)),
      multU_Eplus_coeFn hS e, opKCLM_coeFn hS hκ le_rfl e] with y hy hsub hU hK
    have hUpos : 0 < S.U y := lt_of_lt_of_le hS.c_pos (hS.U_lower y hy)
    have hUB : |S.UB 0 y| = S.U y := by unfold Shear.UB; rw [zero_mul, add_zero, abs_of_pos hUpos]
    change ((multU_Eplus hS e - opKCLM hS hκ le_rfl e : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) y = _
    rw [hsub, Pi.sub_apply, hU, hK]; unfold Shear.opK Shear.God; rw [hUB]
    have hcongr : (∫ y' in S.P.lo..S.P.hi, (S.g κ (y - y') - S.g κ (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y')) =
        ∫ y' in S.P.lo..S.P.hi, (S.g κ (y - y') + -1 * S.g κ (y + y')) * (S.P.φ y' * (e : ℝ → ℝ) y') :=
      intervalIntegral.integral_congr fun y' _ => by ring
    rw [hcongr]; ring
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h12_multU : toPair12CLM hS.strip (multUModeCLM hS v) =
      WithLp.toLp 2
        (WithLp.toLp 2 (multU_Eplus hS (toPair12CLM hS.strip v).ofLp.1.ofLp.1,
          multU_Eplus hS (toPair12CLM hS.strip v).ofLp.1.ofLp.2),
         WithLp.toLp 2 (multU_Eplus hS (toPair12CLM hS.strip v).ofLp.2.ofLp.1,
          multU_Eplus hS (toPair12CLM hS.strip v).ofLp.2.ofLp.2)) := by
    apply WithLp.ofLp_injective; apply Prod.ext
    · apply WithLp.ofLp_injective; apply Prod.ext
      · exact (even_odd_multU_L2E hS v.ofLp.2).1
      · exact (even_odd_multU_L2E hS v.ofLp.1).2
    · apply WithLp.ofLp_injective; apply Prod.ext
      · exact (even_odd_multU_L2E hS v.ofLp.1).1
      · change -(oddPartCLM hlo hle (multU_L2E hS v.ofLp.2)) = multU_Eplus hS (-(oddPartCLM hlo hle v.ofLp.2))
        rw [(even_odd_multU_L2E hS v.ofLp.2).2, map_neg]
  have hsq : ‖nonlocModeCLM hS hκ v‖ ^ 2 ≤ ((2 * M0 ^ 2) / κ * ‖v‖) ^ 2 := by
    rw [← toPair12_norm_eq hS.strip (nonlocModeCLM hS hκ v), ← toPair12_norm_eq hS.strip v]
    have hsub_app : nonlocModeCLM hS hκ v = multUModeCLM hS v - modeCoercCLM hS hκ v := rfl
    rw [hsub_app, map_sub, h12_multU, toPair12_modeCoercCLM]
    set p1 := (toPair12CLM hS.strip v).ofLp.1
    set p2 := (toPair12CLM hS.strip v).ofLp.2
    rw [withLp_prod_norm_sq, withLp_prod_norm_sq, withLp_prod_norm_sq, mul_pow,
      withLp_prod_norm_sq (toPair12CLM hS.strip v), withLp_prod_norm_sq p1, withLp_prod_norm_sq p2]
    change ‖(multU_Eplus hS - opDCLM hS hκ le_rfl) p1.ofLp.1‖ ^ 2 +
        ‖(multU_Eplus hS - opKCLM hS hκ le_rfl) p1.ofLp.2‖ ^ 2 +
      (‖(multU_Eplus hS - opDCLM hS hκ le_rfl) p2.ofLp.1‖ ^ 2 +
        ‖(multU_Eplus hS - opKCLM hS hκ le_rfl) p2.ofLp.2‖ ^ 2) ≤ _
    have ha := pow_le_pow_left₀ (norm_nonneg _) (hD_sub p1.ofLp.1) 2
    have hb := pow_le_pow_left₀ (norm_nonneg _) (hK_sub p1.ofLp.2) 2
    have hc := pow_le_pow_left₀ (norm_nonneg _) (hD_sub p2.ofLp.1) 2
    have hd := pow_le_pow_left₀ (norm_nonneg _) (hK_sub p2.ofLp.2) 2
    rw [mul_pow] at ha hb hc hd
    linarith
  have hle1 : ‖nonlocModeCLM hS hκ v‖ ≤ (2 * M0 ^ 2) / κ * ‖v‖ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  exact hle1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hκ.le) (norm_nonneg v))

/-! #### Diagonal `bandCoercOpH` on `bandHFinset N K` -/

lemma bandHFinset_subset_Icc (N K : ℕ) : bandHFinset N K ⊆ Finset.Icc 1 K :=
  Finset.filter_subset _ _

private lemma bandDiag_norm_le {P : Profile} {B : Finset ℕ}
    (T : ∀ _n : B, ModeH P →L[ℝ] ModeH P) (V : ModeVec P B) :
    ‖WithLp.toLp 2 (fun n : B => T n (V n))‖ ≤ (∑ n : B, ‖T n‖) * ‖V‖ := by
  set M : ℝ := ∑ n : B, ‖T n‖
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsq : ‖WithLp.toLp 2 (fun n : B => T n (V n))‖ ^ 2 ≤ (M * ‖V‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow]
    calc ∑ n : B, ‖T n (V n)‖ ^ 2
        ≤ ∑ n : B, (‖T n‖ ^ 2 * ‖V‖ ^ 2) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have h1 : ‖T n (V n)‖ ≤ ‖T n‖ * ‖V‖ :=
            ((T n).le_opNorm (V n)).trans
              (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le V n) (norm_nonneg _))
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (∑ n : B, ‖T n‖ ^ 2) * ‖V‖ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ M ^ 2 * ‖V‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          calc ∑ n : B, ‖T n‖ ^ 2
              ≤ ∑ n : B, (‖T n‖ * M) := Finset.sum_le_sum fun n _ => by
                rw [sq]
                exact mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum (f := fun k : B => ‖T k‖)
                    (fun _ _ => norm_nonneg _) (Finset.mem_univ n)) (norm_nonneg _)
            _ = M ^ 2 := by rw [← Finset.sum_mul, sq]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM_nn (norm_nonneg V))).1 hsq

/-- Diagonal coercive operator `bandCoercOpH` on `ModeVec S.P (bandHFinset N K)`. -/
def bandCoercOpH {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N K : ℕ} (hN : 1 ≤ N) {lamf : ℝ} (hlamf : 0 < lamf) :
    ModeVec S.P (bandHFinset N K) →L[ℝ] ModeVec S.P (bandHFinset N K) :=
  let B := bandHFinset N K
  let hκ : ∀ n : B, 0 < lamf * (n.1 : ℝ) / N := fun n => by
    have hn1 : 1 ≤ n.1 := (Finset.mem_Icc.1 (bandHFinset_subset_Icc N K n.2)).1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
    positivity
  LinearMap.mkContinuous
    { toFun := fun V => WithLp.toLp 2 (fun n : B => modeCoercCLM hS (hκ n) (V n))
      map_add' := fun V W => by
        apply WithLp.ofLp_injective; funext n; exact map_add (modeCoercCLM hS (hκ n)) (V n) (W n)
      map_smul' := fun t V => by
        apply WithLp.ofLp_injective; funext n; exact map_smul (modeCoercCLM hS (hκ n)) t (V n) }
    (∑ n : B, ‖modeCoercCLM hS (hκ n)‖)
    (fun V => bandDiag_norm_le (fun n : B => modeCoercCLM hS (hκ n)) V)

lemma bandCoercOpH_apply {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N K : ℕ} (hN : 1 ≤ N) {lamf : ℝ} (hlamf : 0 < lamf)
    (V : ModeVec S.P (bandHFinset N K)) (n : bandHFinset N K) :
    bandCoercOpH hS (K := K) hN hlamf V n =
      modeCoercCLM hS (show 0 < lamf * (n.1 : ℝ) / N by
        have := (Finset.mem_Icc.1 (bandHFinset_subset_Icc N K n.2)).1; positivity) (V n) := rfl

lemma bandCoercOpH_symm {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N K : ℕ} (hN : 1 ≤ N) {lamf : ℝ} (hlamf : 0 < lamf)
    (V W : ModeVec S.P (bandHFinset N K)) :
    ⟪V, bandCoercOpH hS (K := K) hN hlamf W⟫ = ⟪bandCoercOpH hS (K := K) hN hlamf V, W⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  change ⟪V n, bandCoercOpH hS (K := K) hN hlamf W n⟫ = ⟪bandCoercOpH hS (K := K) hN hlamf V n, W n⟫
  rw [bandCoercOpH_apply, bandCoercOpH_apply, modeCoercCLM_symm]

lemma bandCoercOpH_flat_zero {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N K : ℕ} (hN : 1 ≤ N) {lamf : ℝ} (hlamf : 0 < lamf)
    (V : ModeVec S.P (bandHFinset N K)) :
    ⟪bandFlatOpCLM hS hN hlamf (bandHFinset N K) (bandHFinset_subset_Icc N K) V,
      bandCoercOpH hS (K := K) hN hlamf V⟫ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun n _ => ?_
  change ⟪bandFlatOpCLM hS hN hlamf (bandHFinset N K) (bandHFinset_subset_Icc N K) V n,
    bandCoercOpH hS (K := K) hN hlamf V n⟫ = 0
  rw [bandFlatOpCLM_apply, bandCoercOpH_apply]
  exact modeCoercCLM_flatModeOp_zero hS _ (V n)

theorem bandCoercOpH_coercive {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧
      ∀ {N K : ℕ} (hN : 1 ≤ N) {lamf : ℝ} (hlamf : 0 < lamf),
        (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lamf →
        ∀ V : ModeVec S.P (bandHFinset N K),
          c₀ * ‖V‖ ^ 2 ≤ ⟪V, bandCoercOpH hS (K := K) hN hlamf V⟫ ∧
          ⟪V, bandCoercOpH hS (K := K) hN hlamf V⟫ ≤ C₀ * ‖V‖ ^ 2 := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hbd⟩ := modeCoercCLM_coercive hS
  refine ⟨c₀, C₀, hc₀, hC₀, fun {N K} hN {lamf} hlamf hlam_ge V => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hterm : ∀ n : bandHFinset N K,
      c₀ * ‖V n‖ ^ 2 ≤ ⟪V n, bandCoercOpH hS (K := K) hN hlamf V n⟫ ∧
      ⟪V n, bandCoercOpH hS (K := K) hN hlamf V n⟫ ≤ C₀ * ‖V n‖ ^ 2 := fun n => by
    have hgt : 3 * N < 2 * n.1 := (Finset.mem_filter.1 n.2).2
    have hgt' : (3 : ℝ) * (N : ℝ) < 2 * (n.1 : ℝ) := by exact_mod_cast hgt
    have hrat : (3 / 2 : ℝ) < (n.1 : ℝ) / (N : ℝ) := by
      rw [lt_div_iff₀ hNpos]; linarith
    have hκ_ge : (5 / 4 : ℝ) * S.lamC ≤ lamf * (n.1 : ℝ) / (N : ℝ) := by
      have : (3 / 2 : ℝ) * lamf ≤ lamf * ((n.1 : ℝ) / (N : ℝ)) := by nlinarith
      linarith [show lamf * ((n.1 : ℝ) / (N : ℝ)) = lamf * (n.1 : ℝ) / (N : ℝ) by ring]
    rw [bandCoercOpH_apply]
    exact hbd _ hκ_ge (V n)
  rw [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun n _ => (hterm n).1
  · refine Finset.sum_le_sum fun n _ => (hterm n).2

/-- **Operator-norm bound on `bandCoercOpH`** (independent of `N, K`): from symmetry + coercivity,
`‖bandCoercOpH V‖ ≤ C₀ * ‖V‖`! -/
lemma bandCoercOpH_opNorm_le {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {C₀ : ℝ} (hC₀ : 0 < C₀) {N K : ℕ} (hN : 1 ≤ N) {lamf : ℝ} (hlamf : 0 < lamf)
    (hcoerc : ∀ V : ModeVec S.P (bandHFinset N K),
      0 ≤ ⟪V, bandCoercOpH hS (K := K) hN hlamf V⟫ ∧
      ⟪V, bandCoercOpH hS (K := K) hN hlamf V⟫ ≤ C₀ * ‖V‖ ^ 2)
    (V : ModeVec S.P (bandHFinset N K)) :
    ‖bandCoercOpH hS (K := K) hN hlamf V‖ ≤ C₀ * ‖V‖ := by
  let B := bandCoercOpH hS (K := K) hN hlamf
  have hsym := bandCoercOpH_symm hS (K := K) hN hlamf
  have hcs : ∀ x y : ModeVec S.P (bandHFinset N K),
      ⟪x, B y⟫ ^ 2 ≤ ⟪x, B x⟫ * ⟪y, B y⟫ := fun x y => by
    have hq : ∀ t : ℝ, 0 ≤ ⟪x + t • y, B (x + t • y)⟫ := fun t => (hcoerc (x + t • y)).1
    have hexp : ∀ t : ℝ, ⟪x + t • y, B (x + t • y)⟫ =
        ⟪x, B x⟫ + 2 * t * ⟪x, B y⟫ + t ^ 2 * ⟪y, B y⟫ := fun t => by
      simp only [map_add, map_smul, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, conj_trivial]
      have hsym_xy : ⟪y, B x⟫ = ⟪x, B y⟫ := by
        dsimp only [B]; rw [hsym y x, real_inner_comm]
      rw [hsym_xy]; ring
    by_cases hy0 : ⟪y, B y⟫ = 0
    · have hlin : ∀ t : ℝ, 0 ≤ ⟪x, B x⟫ + 2 * t * ⟪x, B y⟫ := fun t => by
        have := hq t; rw [hexp t, hy0, mul_zero, add_zero] at this; exact this
      have hxy0 : ⟪x, B y⟫ = 0 := by
        by_contra hne
        have := hlin (-(⟪x, B x⟫ + 1) / (2 * ⟪x, B y⟫))
        have hc : 2 * (-(⟪x, B x⟫ + 1) / (2 * ⟪x, B y⟫)) * ⟪x, B y⟫ = -(⟪x, B x⟫ + 1) := by field_simp
        linarith
      rw [hxy0, hy0]; norm_num
    · have hy_pos : 0 < ⟪y, B y⟫ := lt_of_le_of_ne (hcoerc y).1 (Ne.symm hy0)
      have hmin := hq (-⟪x, B y⟫ / ⟪y, B y⟫)
      rw [hexp] at hmin
      have hc : ⟪x, B x⟫ + 2 * (-⟪x, B y⟫ / ⟪y, B y⟫) * ⟪x, B y⟫ +
          (-⟪x, B y⟫ / ⟪y, B y⟫) ^ 2 * ⟪y, B y⟫ = ⟪x, B x⟫ - ⟪x, B y⟫ ^ 2 / ⟪y, B y⟫ := by
        field_simp [hy_pos.ne']; ring
      rw [hc] at hmin
      exact (div_le_iff₀ hy_pos).1 (by linarith)
  by_cases hBV : ‖B V‖ = 0
  · rw [hBV]; exact mul_nonneg hC₀.le (norm_nonneg V)
  · have hBV_pos : 0 < ‖B V‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hBV)
    have h1 := hcs (B V) V
    rw [real_inner_self_eq_norm_sq] at h1
    have h2 : ‖B V‖ ^ 4 ≤ (C₀ * ‖B V‖ ^ 2) * (C₀ * ‖V‖ ^ 2) := by
      calc ‖B V‖ ^ 4 = (‖B V‖ ^ 2) ^ 2 := by ring
        _ ≤ ⟪B V, B (B V)⟫ * ⟪V, B V⟫ := h1
        _ ≤ (C₀ * ‖B V‖ ^ 2) * (C₀ * ‖V‖ ^ 2) :=
            mul_le_mul (hcoerc (B V)).2 (hcoerc V).2 (hcoerc V).1 (by positivity)
    have h3 : ‖B V‖ ^ 2 ≤ C₀ ^ 2 * ‖V‖ ^ 2 := by nlinarith [sq_pos_of_pos hBV_pos]
    rw [← mul_pow] at h3
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC₀.le (norm_nonneg V))).1 h3

/-! #### 1D periodic IBP and zero-loss self-transport IBP on `bandHFinset N K` -/

/-- 1D periodic IBP for Fourier cosine/sine modes of `dxFn h`:
`fModeCosRaw N n (dxFn h) y = (n / N) * fModeSinRaw N n h y` and
`fModeSinRaw N n (dxFn h) y = -(n / N) * fModeCosRaw N n h y` (and `fMode0Raw N (dxFn h) y = 0`). -/
lemma fMode_dxFn_periodic {N : ℕ} (hN : 1 ≤ N) {h : ℝ × ℝ → ℝ}
    (hper : PerX (N : ℝ) h) {y : ℝ}
    (hcd : ContDiff ℝ (1 : ℕ) (fun x => h (x, y))) :
    fMode0Raw N (dxFn h) y = 0 ∧
    ∀ n : ℕ,
      fModeCosRaw N n (dxFn h) y = ((n : ℝ) / (N : ℝ)) * fModeSinRaw N n h y ∧
      fModeSinRaw N n (dxFn h) y = -((n : ℝ) / (N : ℝ)) * fModeCosRaw N n h y := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hdiff : ∀ x, DifferentiableAt ℝ (fun t => h (t, y)) x := fun x =>
    hcd.differentiable (by norm_num) x
  have hd_cont : Continuous (fun x => dxFn h (x, y)) :=
    hcd.continuous_deriv (by norm_num)
  have hper_y : h (2 * π * (N : ℝ), y) = h (0, y) := by
    have := hper (0, y); simpa using this
  constructor
  · unfold fMode0Raw
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => h (x, y)) (f' := fun x => dxFn h (x, y)) (a := 0) (b := 2 * π * (N : ℝ))
      (fun x _ => (hdiff x).hasDerivAt) (hd_cont.intervalIntegrable _ _)
    rw [hftc, hper_y, sub_self, mul_zero]
  · intro n
    let k : ℝ := (n : ℝ) / (N : ℝ)
    have hk_arg : ∀ x : ℝ, (n : ℝ) * x / (N : ℝ) = k * x := fun x => by dsimp only [k]; ring
    have hcos_end : cos (k * (2 * π * (N : ℝ))) = 1 := by
      rw [show k * (2 * π * (N : ℝ)) = 0 + (n : ℕ) * (2 * π) by dsimp only [k]; field_simp [hNpos.ne']; ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_zero]
    have hsin_end : sin (k * (2 * π * (N : ℝ))) = 0 := by
      rw [show k * (2 * π * (N : ℝ)) = 0 + (n : ℕ) * (2 * π) by dsimp only [k]; field_simp [hNpos.ne']; ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_zero]
    constructor
    · unfold fModeCosRaw fModeSinRaw
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := fun x => h (x, y)) (u' := fun x => dxFn h (x, y))
        (v := fun x => cos (k * x)) (v' := fun x => -k * sin (k * x))
        (a := 0) (b := 2 * π * (N : ℝ))
        (fun x _ => (hdiff x).hasDerivAt)
        (fun x _ => by
          have h1 := (Real.hasDerivAt_cos (k * x)).comp x ((hasDerivAt_id x).const_mul k)
          have h2 : -(sin (k * x)) * (k * 1) = -k * sin (k * x) := by ring
          rw [h2] at h1; exact h1)
        (hd_cont.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x => -k * sin (k * x)).intervalIntegrable _ _)
      have hbdry : h (2 * π * (N : ℝ), y) * cos (k * (2 * π * (N : ℝ))) - h (0, y) * cos (k * 0) = 0 := by
        rw [hper_y, hcos_end, mul_zero, Real.cos_zero, mul_one, sub_self]
      rw [hbdry, zero_sub] at hibp
      have hl : (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), h (x, y) * (-k * sin (k * x))) =
          -k * ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), h (x, y) * sin ((n : ℝ) * x / (N : ℝ)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ => by rw [hk_arg x]; ring
      have hr : (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), dxFn h (x, y) * cos (k * x)) =
          ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), dxFn h (x, y) * cos ((n : ℝ) * x / (N : ℝ)) :=
        intervalIntegral.integral_congr fun x _ => by rw [hk_arg x]
      rw [hl, hr] at hibp
      have hint_eq : (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), dxFn h (x, y) * cos ((n : ℝ) * x / (N : ℝ))) =
          k * ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), h (x, y) * sin ((n : ℝ) * x / (N : ℝ)) := by linarith
      rw [hint_eq]; dsimp only [k]; ring
    · unfold fModeCosRaw fModeSinRaw
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := fun x => h (x, y)) (u' := fun x => dxFn h (x, y))
        (v := fun x => sin (k * x)) (v' := fun x => k * cos (k * x))
        (a := 0) (b := 2 * π * (N : ℝ))
        (fun x _ => (hdiff x).hasDerivAt)
        (fun x _ => by
          have h1 := (Real.hasDerivAt_sin (k * x)).comp x ((hasDerivAt_id x).const_mul k)
          have h2 : cos (k * x) * (k * 1) = k * cos (k * x) := by ring
          rw [h2] at h1; exact h1)
        (hd_cont.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x => k * cos (k * x)).intervalIntegrable _ _)
      have hbdry : h (2 * π * (N : ℝ), y) * sin (k * (2 * π * (N : ℝ))) - h (0, y) * sin (k * 0) = 0 := by
        rw [hsin_end, mul_zero, mul_zero, Real.sin_zero, mul_zero, sub_self]
      rw [hbdry, zero_sub] at hibp
      have hl : (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), h (x, y) * (k * cos (k * x))) =
          k * ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), h (x, y) * cos ((n : ℝ) * x / (N : ℝ)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ => by rw [hk_arg x]; ring
      have hr : (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), dxFn h (x, y) * sin (k * x)) =
          ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), dxFn h (x, y) * sin ((n : ℝ) * x / (N : ℝ)) :=
        intervalIntegral.integral_congr fun x _ => by rw [hk_arg x]
      rw [hl, hr] at hibp
      have hint_eq : (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), dxFn h (x, y) * sin ((n : ℝ) * x / (N : ℝ))) =
          -k * ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), h (x, y) * cos ((n : ℝ) * x / (N : ℝ)) := by linarith
      rw [hint_eq]; dsimp only [k]; ring

/-- 1D periodic transport integration by parts: for `P`-periodic `C¹` functions `c, w : ℝ → ℝ`,
`∫_0^P (-c(x) w'(x)) w(x) dx = (1/2) ∫_0^P c'(x) w(x)² dx`. -/
lemma periodic_transport_ibp_1d {P : ℝ} (_hP : 0 < P) {c w : ℝ → ℝ}
    (hc_per : Function.Periodic c P) (hw_per : Function.Periodic w P)
    (hc_cd : ContDiff ℝ (1 : ℕ) c) (hw_cd : ContDiff ℝ (1 : ℕ) w) :
    (∫ x in (0 : ℝ)..P, -(c x * deriv w x) * w x) =
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..P, deriv c x * w x ^ 2 := by
  have hc_d : ∀ x, HasDerivAt c (deriv c x) x := fun x => (hc_cd.differentiable (by norm_num) x).hasDerivAt
  have hw_d : ∀ x, HasDerivAt w (deriv w x) x := fun x => (hw_cd.differentiable (by norm_num) x).hasDerivAt
  have hprod_d : ∀ x, HasDerivAt (fun t => c t * w t ^ 2)
      (deriv c x * w x ^ 2 + 2 * (c x * deriv w x * w x)) x := fun x => by
    have hw2 : HasDerivAt (fun t => w t ^ 2) (2 * w x ^ 1 * deriv w x) x := (hw_d x).pow 2
    have h1 := (hc_d x).mul hw2
    convert h1 using 1; ring
  have hcont_c' : Continuous (deriv c) := hc_cd.continuous_deriv (by norm_num)
  have hcont_w' : Continuous (deriv w) := hw_cd.continuous_deriv (by norm_num)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => c t * w t ^ 2) (a := 0) (b := P)
    (fun x _ => hprod_d x)
    (((hcont_c'.mul (hw_cd.continuous.pow 2)).add
      (((hc_cd.continuous.mul hcont_w').mul hw_cd.continuous).const_mul 2)).intervalIntegrable 0 P)
  have hper0 : c P * w P ^ 2 - c 0 * w 0 ^ 2 = 0 := by
    have h1 : c P = c 0 := by simpa using hc_per 0
    have h2 : w P = w 0 := by simpa using hw_per 0
    rw [h1, h2, sub_self]
  rw [hper0] at hftc
  have hi1 : IntervalIntegrable (fun x => deriv c x * w x ^ 2) volume 0 P :=
    (hcont_c'.mul (hw_cd.continuous.pow 2)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => 2 * (c x * deriv w x * w x)) volume 0 P :=
    (((hc_cd.continuous.mul hcont_w').mul hw_cd.continuous).const_mul 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul] at hftc
  have hneg : (∫ x in (0 : ℝ)..P, -(c x * deriv w x) * w x) =
      -(∫ x in (0 : ℝ)..P, c x * deriv w x * w x) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => by ring
  rw [hneg]; linarith

private lemma integrable_and_integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ ∧
      (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s')
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    exact ⟨hfa.add ih'.1, by rw [integral_add hfa ih'.1, ih'.2]⟩

private lemma intervalIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s' hx ih =>
    have hfx := hf x (Finset.mem_insert_self x s')
    have hfs : IntervalIntegrable (fun t => ∑ i ∈ s', f i t) volume a b := by
      have h1 : ∀ t, (∑ i ∈ s', f i t) = (∑ i ∈ s', f i) t := fun _ => by simp
      simp_rw [h1]
      exact IntervalIntegrable.sum s' fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add hfx hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Helper: exact Parseval identity for `FullGalH` inner product on a band `B ⊆ Icc 1 K`. -/
lemma band_proj_inner_eq_cylIntegral {P : Profile} (hP : P.IsStrip)
    {N K r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K)
    {g : ℝ × ℝ → ℝ} {Ag : ℝ} (hAg : 0 ≤ Ag)
    (hg_c : ContinuousOn g (univ ×ˢ P.E)) (hg_hm : HmLe (N : ℝ) P r g Ag)
    (U : FullGalH P.lo P.hi K r)
    (hU_supp : U.1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ B → U.2 n = 0)
    (M_y : ℝ → ℝ) (hM_c : ContinuousOn M_y P.E)
    (hM_clm : ModeVec P B →L[ℝ] ModeVec P B)
    (hM_ae : ∀ n : B,
      (((hM_clm (fullGalToModeVec hP K r B hB U) n).ofLp.1 : L2E P.lo P.hi) : ℝ → ℝ) =ᵐ[volume.restrict P.E]
        (fun y => M_y y * ((fullGalToModeVec hP K r B hB U n).ofLp.1 : ℝ → ℝ) y) ∧
      (((hM_clm (fullGalToModeVec hP K r B hB U) n).ofLp.2 : L2E P.lo P.hi) : ℝ → ℝ) =ᵐ[volume.restrict P.E]
        (fun y => M_y y * ((fullGalToModeVec hP K r B hB U n).ofLp.2 : ℝ → ℝ) y)) :
    (π * (N : ℝ)) *
      ⟪fullGalToModeVec hP K r B hB (fullGalProj P.lo P.hi N K r g),
        hM_clm (fullGalToModeVec hP K r B hB U)⟫ =
    ∫ q, wtdFn P g q * (M_y q.2 * wtdFn P (fullGalSynth N K r U) q) ∂(cylMeasure (N : ℝ) P) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hpiN : (0 : ℝ) < π * (N : ℝ) := by positivity
  let wg := wtdFn P g
  let wU := wtdFn P (fullGalSynth N K r U)
  have hsg_c : ContinuousOn (fun q : ℝ × ℝ => Real.sign q.2) (univ ×ˢ P.E) := by
    intro p hp
    have hne : p.2 ≠ 0 := by intro h0; have := hp.2.1; rw [h0, abs_zero] at this; linarith
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact (continuousAt_const.congr (by
        filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds h1] with q hq
        exact (Real.sign_of_neg hq).symm)).continuousWithinAt
    · exact (continuousAt_const.congr (by
        filter_upwards [((isOpen_Ioi (a := (0 : ℝ))).preimage continuous_snd).mem_nhds h2] with q hq
        exact (Real.sign_of_pos hq).symm)).continuousWithinAt
  have hwg_c : ContinuousOn wg (univ ×ˢ P.E) :=
    (hsg_c.mul (hP.φ_smooth.continuous.comp continuous_snd).continuousOn).mul hg_c
  have hwU_c : ContinuousOn wU (univ ×ˢ P.E) :=
    (hsg_c.mul (hP.φ_smooth.continuous.comp continuous_snd).continuousOn).mul
      (fullGalSynth_continuousOn hP hr U)
  have hM2_c : ContinuousOn (fun q : ℝ × ℝ => M_y q.2) (univ ×ˢ P.E) :=
    hM_c.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have hprod_c : ContinuousOn (fun q => wg q * (M_y q.2 * wU q)) (univ ×ˢ P.E) :=
    hwg_c.mul (hM2_c.mul hwU_c)
  have hprod_int : Integrable (fun q => wg q * (M_y q.2 * wU q)) (cylMeasure (N : ℝ) P) := by
    have hK : IsCompact (Icc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ P.E) :=
      isCompact_Icc.prod (isCompact_symE hlo)
    obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn
      (hprod_c.mono (Set.prod_mono (subset_univ _) subset_rfl))
    have hcyl : cylMeasure (N : ℝ) P = volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ P.E) := by
      unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [hcyl]
    refine (integrableOn_const (hs := by
      have : volume (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ P.E) < ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top measure_Ioc_lt_top (isCompact_symE hlo).measure_lt_top
      exact this.ne) (C := max M0 0)).mono'
      ((hprod_c.mono (Set.prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
        (measurableSet_Ioc.prod (measurableSet_symE hlo))) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
    exact (hM0 q ⟨⟨hq.1.1.le, hq.1.2⟩, hq.2⟩).trans (le_max_left _ _)
  have hwU_sum : ∀ y ∈ P.E, ∀ x : ℝ,
      wU (x, y) = ∑ n : B,
        ((Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (U.2 ⟨n.1, hB n.2⟩).1 0 y) * cos ((n.1 : ℝ) * x / (N : ℝ)) +
         (Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (U.2 ⟨n.1, hB n.2⟩).2 0 y) * sin ((n.1 : ℝ) * x / (N : ℝ))) := by
    intro y hy x
    dsimp only [wU, wtdFn, fullGalSynth, trigSumH1D]
    have h0z : H1D.derivRep P.lo P.hi r U.1 0 y = 0 := by
      rw [hU_supp.1]; simpa using H1D.derivRep_smul_pt hlo r 0 (0 : H1D P.lo P.hi r) hr hy
    rw [h0z, zero_add, ← Finset.sum_subset hB (fun n hn hnot => by
      simp only [dite_eq_left hn]
      rw [hU_supp.2 ⟨n, hn⟩ hnot]
      have hz : H1D.derivRep P.lo P.hi r (0 : H1D P.lo P.hi r) 0 y = 0 := by
        simpa using H1D.derivRep_smul_pt hlo r 0 (0 : H1D P.lo P.hi r) hr hy
      simp [hz]), ← Finset.sum_attach B, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [dite_eq_left (hB n.2)]; ring
  have hrhs : (∫ q, wg q * (M_y q.2 * wU q) ∂(cylMeasure (N : ℝ) P)) =
      (π * (N : ℝ)) * ∑ n : B,
        ∫ y in P.E,
          (fModeCosRaw N n.1 wg y * (M_y y * (Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (U.2 ⟨n.1, hB n.2⟩).1 0 y)) +
           fModeSinRaw N n.1 wg y * (M_y y * (Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (U.2 ⟨n.1, hB n.2⟩).2 0 y))) := by
    unfold cylMeasure
    rw [integral_prod_symm _ hprod_int]
    have hslice : ∀ y ∈ P.E,
        (∫ x in Ioc (0 : ℝ) (2 * π * (N : ℝ)), wg (x, y) * (M_y y * wU (x, y))) =
          (π * (N : ℝ)) * ∑ n : B,
            (fModeCosRaw N n.1 wg y * (M_y y * (Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (U.2 ⟨n.1, hB n.2⟩).1 0 y)) +
             fModeSinRaw N n.1 wg y * (M_y y * (Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (U.2 ⟨n.1, hB n.2⟩).2 0 y))) := by
      intro y hy
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * (N : ℝ))]
      have hwg_x : Continuous (fun x => wg (x, y)) :=
        hwg_c.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => ⟨trivial, hy⟩)
      have hcongr : (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), wg (x, y) * (M_y y * wU (x, y))) =
          ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), ∑ n : B,
            ((M_y y * (Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (U.2 ⟨n.1, hB n.2⟩).1 0 y)) *
                (wg (x, y) * cos ((n.1 : ℝ) * x / (N : ℝ))) +
             (M_y y * (Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (U.2 ⟨n.1, hB n.2⟩).2 0 y)) *
                (wg (x, y) * sin ((n.1 : ℝ) * x / (N : ℝ)))) :=
        intervalIntegral.integral_congr fun x _ => by
          rw [hwU_sum y hy x, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => by ring
      rw [hcongr]
      have hsum_ii : ∀ (s : Finset {n : ℕ // n ∈ B}) (f : {n : ℕ // n ∈ B} → ℝ → ℝ),
          (∀ n ∈ s, IntervalIntegrable (f n) volume 0 (2 * π * (N : ℝ))) →
          IntervalIntegrable (fun x => ∑ n ∈ s, f n x) volume 0 (2 * π * (N : ℝ)) ∧
          (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), ∑ n ∈ s, f n x) =
            ∑ n ∈ s, ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), f n x := by
        intro s f hf
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s' ha ih =>
          have hfa := hf a (Finset.mem_insert_self a s')
          have ih' := ih (fun n hn => hf n (Finset.mem_insert_of_mem hn))
          simp only [Finset.sum_insert ha]
          exact ⟨hfa.add ih'.1, by rw [intervalIntegral.integral_add hfa ih'.1, ih'.2]⟩
      let fc : B → ℝ → ℝ := fun n x =>
        (M_y y * (Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (U.2 ⟨n.1, hB n.2⟩).1 0 y)) *
          (wg (x, y) * cos ((n.1 : ℝ) * x / (N : ℝ)))
      let fs : B → ℝ → ℝ := fun n x =>
        (M_y y * (Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (U.2 ⟨n.1, hB n.2⟩).2 0 y)) *
          (wg (x, y) * sin ((n.1 : ℝ) * x / (N : ℝ)))
      have hfc_ii : ∀ n : B, IntervalIntegrable (fc n) volume 0 (2 * π * (N : ℝ)) := fun n =>
        ((hwg_x.mul (by fun_prop : Continuous fun x => cos ((n.1 : ℝ) * x / (N : ℝ)))).const_mul _).intervalIntegrable _ _
      have hfs_ii : ∀ n : B, IntervalIntegrable (fs n) volume 0 (2 * π * (N : ℝ)) := fun n =>
        ((hwg_x.mul (by fun_prop : Continuous fun x => sin ((n.1 : ℝ) * x / (N : ℝ)))).const_mul _).intervalIntegrable _ _
      rw [(hsum_ii Finset.univ (fun n x => fc n x + fs n x) (fun n _ => (hfc_ii n).add (hfs_ii n))).2]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [intervalIntegral.integral_add (hfc_ii n) (hfs_ii n)]
      dsimp only [fc, fs]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      unfold fModeCosRaw fModeSinRaw
      have hne : π * (N : ℝ) ≠ 0 := hpiN.ne'
      field_simp [hne]
    have hE_eq : P.E = symE P.lo P.hi := rfl
    dsimp only
    rw [hE_eq, setIntegral_congr_fun (measurableSet_symE hlo) hslice, integral_const_mul]
    congr 1
    have hint_n : ∀ n : B, Integrable (fun y =>
        fModeCosRaw N n.1 wg y * (M_y y * (Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (U.2 ⟨n.1, hB n.2⟩).1 0 y)) +
        fModeSinRaw N n.1 wg y * (M_y y * (Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (U.2 ⟨n.1, hB n.2⟩).2 0 y)))
        (volume.restrict P.E) := fun n => by
      have hc1 := (continuousOn_fModeRaw hN hP hwg_c).2.1 n.1
      have hs1 := (continuousOn_fModeRaw hN hP hwg_c).2.2 n.1
      have hsg1 : ContinuousOn (fun y : ℝ => Real.sign y * P.φ y) P.E := by
        have hcomp : ContinuousOn (fun y : ℝ => Real.sign y) P.E :=
          hsg_c.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id).continuousOn
            (fun y hy => ⟨trivial, hy⟩)
        exact hcomp.mul hP.φ_smooth.continuous.continuousOn
      have hu1 := H1D_derivRep_continuousOn hlo hlt r hr (U.2 ⟨n.1, hB n.2⟩).1
      have hu2 := H1D_derivRep_continuousOn hlo hlt r hr (U.2 ⟨n.1, hB n.2⟩).2
      exact ((hc1.mul (hM_c.mul (hsg1.mul hu1))).add
        (hs1.mul (hM_c.mul (hsg1.mul hu2)))).integrableOn_compact (isCompact_symE hlo)
    exact (integrable_and_integral_finset_sum_aux Finset.univ _ (fun n _ => hint_n n)).2
  rw [hrhs, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [WithLp.prod_inner_apply, L2.inner_def, L2.inner_def]
  obtain ⟨hpg_c, hpg_s⟩ := fullGalToModeVec_fullGalProj_coeFn hP hN hr B hB hAg hg_c hg_hm n
  obtain ⟨hMc, hMs⟩ := hM_ae n
  have hUc := wtdH1DCLM_coeFn hP r (U.2 ⟨n.1, hB n.2⟩).1
  have hUs := wtdH1DCLM_coeFn hP r (U.2 ⟨n.1, hB n.2⟩).2
  have hc1 := (continuousOn_fModeRaw hN hP hwg_c).2.1 n.1
  have hs1 := (continuousOn_fModeRaw hN hP hwg_c).2.2 n.1
  have hsg1 : ContinuousOn (fun y : ℝ => Real.sign y * P.φ y) P.E := by
    have hcomp : ContinuousOn (fun y : ℝ => Real.sign y) P.E :=
      hsg_c.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id).continuousOn
        (fun y hy => ⟨trivial, hy⟩)
    exact hcomp.mul hP.φ_smooth.continuous.continuousOn
  have hu1 := H1D_derivRep_continuousOn hlo hlt r hr (U.2 ⟨n.1, hB n.2⟩).1
  have hu2 := H1D_derivRep_continuousOn hlo hlt r hr (U.2 ⟨n.1, hB n.2⟩).2
  have hint_c : Integrable (fun y =>
      fModeCosRaw N n.1 wg y * (M_y y * (Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (U.2 ⟨n.1, hB n.2⟩).1 0 y)))
      (volume.restrict P.E) :=
    (hc1.mul (hM_c.mul (hsg1.mul hu1))).integrableOn_compact (isCompact_symE hlo)
  have hint_s : Integrable (fun y =>
      fModeSinRaw N n.1 wg y * (M_y y * (Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (U.2 ⟨n.1, hB n.2⟩).2 0 y)))
      (volume.restrict P.E) :=
    (hs1.mul (hM_c.mul (hsg1.mul hu2))).integrableOn_compact (isCompact_symE hlo)
  rw [integral_add hint_c hint_s]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [hpg_c, hMc, hUc] with y h1 h2 h3
    change ((hM_clm (fullGalToModeVec hP K r B hB U) n).ofLp.1 : ℝ → ℝ) y *
        ((fullGalToModeVec hP K r B hB (fullGalProj P.lo P.hi N K r g) n).ofLp.1 : ℝ → ℝ) y = _
    rw [h1, h2]; change M_y y * ((wtdH1DCLM hP r (U.2 ⟨n.1, hB n.2⟩).1 : L2E P.lo P.hi) : ℝ → ℝ) y * _ = _
    rw [h3]; ring
  · refine integral_congr_ae ?_
    filter_upwards [hpg_s, hMs, hUs] with y h1 h2 h3
    change ((hM_clm (fullGalToModeVec hP K r B hB U) n).ofLp.2 : ℝ → ℝ) y *
        ((fullGalToModeVec hP K r B hB (fullGalProj P.lo P.hi N K r g) n).ofLp.2 : ℝ → ℝ) y = _
    rw [h1, h2]; change M_y y * ((wtdH1DCLM hP r (U.2 ⟨n.1, hB n.2⟩).2 : L2E P.lo P.hi) : ℝ → ℝ) y * _ = _
    rw [h3]; ring

private lemma band_wtdFn_L2_sq_of_supp {P : Profile} (hP : P.IsStrip)
    {N K r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K)
    (U : FullGalH P.lo P.hi K r)
    (hU_supp : U.1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ B → U.2 n = 0) :
    (∫ q, wtdFn P (fullGalSynth N K r U) q ^ 2 ∂(cylMeasure (N : ℝ) P)) =
      (π * (N : ℝ)) * ‖fullGalToModeVec hP K r B hB U‖ ^ 2 := by
  have htot := wtdFn_fullGalSynth_L2_sq hP hN hr U
  have h0 : ‖wtdH1DCLM hP r U.1‖ = 0 := by rw [hU_supp.1, map_zero, norm_zero]
  rw [h0, zero_pow two_ne_zero, mul_zero, zero_add] at htot
  rw [htot]
  congr 1
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  let fn : ℕ → ℝ := fun n => if hn : n ∈ Finset.Icc 1 K then
      ‖wtdH1DCLM hP r (U.2 ⟨n, hn⟩).1‖ ^ 2 + ‖wtdH1DCLM hP r (U.2 ⟨n, hn⟩).2‖ ^ 2
    else 0
  have h1 : (∑ i : Finset.Icc 1 K, ‖fullGalToModeVec hP K r (Finset.Icc 1 K) Subset.rfl U i‖ ^ 2) =
      ∑ n ∈ Finset.Icc 1 K, fn n := by
    rw [← Finset.sum_attach (Finset.Icc 1 K) fn]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [fn]; rw [dite_eq_left n.2, withLp_prod_norm_sq]; rfl
  have h2 : (∑ n ∈ Finset.Icc 1 K, fn n) = ∑ n ∈ B, fn n :=
    (Finset.sum_subset hB fun n hn hnot => by
      dsimp only [fn]; rw [dite_eq_left hn]
      have hz : U.2 ⟨n, hn⟩ = 0 := hU_supp.2 ⟨n, hn⟩ hnot
      have h1' : wtdH1DCLM hP r (U.2 ⟨n, hn⟩).1 = 0 := by rw [hz, Prod.fst_zero, map_zero]
      have h2' : wtdH1DCLM hP r (U.2 ⟨n, hn⟩).2 = 0 := by rw [hz, Prod.snd_zero, map_zero]
      simp [h1', h2']).symm
  have h3 : (∑ n ∈ B, fn n) = ∑ n : B, ‖fullGalToModeVec hP K r B hB U n‖ ^ 2 := by
    rw [← Finset.sum_attach B fn]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [fn]; rw [dite_eq_left (hB n.2), withLp_prod_norm_sq]; rfl
  rw [h1, h2, h3]

private def bandMultUCLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (B : Finset ℕ) :
    ModeVec S.P B →L[ℝ] ModeVec S.P B :=
  LinearMap.mkContinuous
    { toFun := fun V => WithLp.toLp 2 (fun n : B => multUModeCLM hS (V n))
      map_add' := fun V W => by apply WithLp.ofLp_injective; funext n; exact map_add (multUModeCLM hS) (V n) (W n)
      map_smul' := fun t V => by apply WithLp.ofLp_injective; funext n; exact map_smul (multUModeCLM hS) t (V n) }
    ‖multUModeCLM hS‖
    (fun V => by
      have hsq : ‖WithLp.toLp 2 (fun n : B => multUModeCLM hS (V n))‖ ^ 2 ≤
          (‖multUModeCLM hS‖ * ‖V‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ => ?_
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((multUModeCLM hS).le_opNorm _) 2
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg V))).1 hsq)

private lemma continuousOn_sign_snd {P : Profile} (hP : P.IsStrip) :
    ContinuousOn (fun q : ℝ × ℝ => Real.sign q.2) (univ ×ˢ P.E) := by
  intro p hp
  have hne : p.2 ≠ 0 := by intro h0; have := hp.2.1; rw [h0, abs_zero] at this; linarith [hP.lo_pos]
  rcases lt_or_gt_of_ne hne with h1 | h2
  · exact (continuousAt_const.congr (by
      filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds h1] with q hq
      exact (Real.sign_of_neg hq).symm)).continuousWithinAt
  · exact (continuousAt_const.congr (by
      filter_upwards [((isOpen_Ioi (a := (0 : ℝ))).preimage continuous_snd).mem_nhds h2] with q hq
      exact (Real.sign_of_pos hq).symm)).continuousWithinAt

private lemma integrable_cylMeasure_of_continuousOn {P : Profile} (hP : P.IsStrip)
    {N : ℕ} (_hN : 1 ≤ N) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (univ ×ˢ P.E)) :
    Integrable f (cylMeasure (N : ℝ) P) := by
  have hlo := hP.lo_pos
  have hK : IsCompact (Icc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ P.E) := isCompact_Icc.prod (isCompact_symE hlo)
  obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn (hf.mono (Set.prod_mono (subset_univ _) subset_rfl))
  have hcyl : cylMeasure (N : ℝ) P = volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ P.E) := by
    unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [hcyl]
  refine (integrableOn_const (hs := by
    have : volume (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ P.E) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top (isCompact_symE hlo).measure_lt_top
    exact this.ne) (C := max M0 0)).mono'
    ((hf.mono (Set.prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
      (measurableSet_Ioc.prod (measurableSet_symE hlo))) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
  exact (hM0 q ⟨⟨hq.1.1.le, hq.1.2⟩, hq.2⟩).trans (le_max_left _ _)

private lemma high_self_transport_multU_le {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {M_U : ℝ} (hMU_pos : 0 < M_U) (hMU_bd : ∀ y ∈ S.P.E, abs (S.U |y|) ≤ M_U)
    {N K r : ℕ} (hN : 1 ≤ N) (hr : 2 ≤ r)
    {c_tr : ℝ × ℝ → ℝ} {M_c Ag : ℝ} (_hMc : 0 ≤ M_c) (hAg : 0 ≤ Ag)
    (hc_per : PerX (N : ℝ) c_tr) (hc_cd : ContDiffOn ℝ (1 : ℕ) c_tr (univ ×ˢ S.P.E))
    (hc_bd : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → |c_tr p| ≤ M_c ∧ |dxFn c_tr p| ≤ M_c)
    (U_H : FullGalH S.P.lo S.P.hi K r)
    (hU_supp : U_H.1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ bandHFinset N K → U_H.2 n = 0)
    (hg_hm : HmLe (N : ℝ) S.P r (fun p => -c_tr p * dxFn (fullGalSynth N K r U_H) p) Ag) :
    let B := bandHFinset N K
    let hB := bandHFinset_subset_Icc N K
    let V_H := fullGalToModeVec hS.strip K r B hB U_H
    let G_H := fullGalToModeVec hS.strip K r B hB
      (fullGalProj S.P.lo S.P.hi N K r (fun p => -c_tr p * dxFn (fullGalSynth N K r U_H) p))
    |⟪G_H, bandMultUCLM hS B V_H⟫| ≤ (M_U / 2) * M_c * ‖V_H‖ ^ 2 := by
  intro B hB V_H G_H
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hr1 : 1 ≤ r := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hpiN : (0 : ℝ) < π * (N : ℝ) := by positivity
  let fH := fullGalSynth N K r U_H
  let wH := wtdFn S.P fH
  let g := fun p => -c_tr p * dxFn fH p
  have hU_cont : ContinuousOn (fun y : ℝ => S.U |y|) S.P.E :=
    ((shear_U_contDiff hS).continuous.comp continuous_abs).continuousOn
  have hfH_cd : ContDiffOn ℝ (1 : ℕ) fH (univ ×ˢ S.P.E) :=
    (fullGalSynth_contDiffOn hP (N := N) (K := K) (r := r) hr U_H).of_le
      (by exact_mod_cast (show 1 ≤ r - 1 by omega))
  have hfH_dx_c : ContinuousOn (dxFn fH) (univ ×ˢ S.P.E) :=
    (fullGalSynth_continuousOn hP hr1 _).congr fun p hp => dxFn_fullGalSynth hlo hr1 U_H hp.2
  have hg_c : ContinuousOn g (univ ×ˢ S.P.E) := (hc_cd.continuousOn.neg).mul hfH_dx_c
  have hwH_L2_eq : (∫ q, wH q ^ 2 ∂(cylMeasure (N : ℝ) S.P)) = (π * (N : ℝ)) * ‖V_H‖ ^ 2 :=
    band_wtdFn_L2_sq_of_supp hP hN hr1 B hB U_H hU_supp
  have hpar := band_proj_inner_eq_cylIntegral hP hN hr1 B hB hAg hg_c hg_hm U_H hU_supp
    (fun y => S.U |y|) hU_cont (bandMultUCLM hS B) (fun n => ⟨multU_L2E_coeFn hS _, multU_L2E_coeFn hS _⟩)
  have hwg_eq : ∀ y ∈ S.P.E, ∀ x : ℝ,
      wtdFn S.P g (x, y) = -(c_tr (x, y) * deriv (fun t => wH (t, y)) x) := fun y _ x => by
    dsimp only [wtdFn, g, wH, dxFn]
    have hderiv : deriv (fun t => Real.sign y * S.P.φ y * fH (t, y)) x =
        Real.sign y * S.P.φ y * deriv (fun t => fH (t, y)) x := deriv_const_mul_field _
    rw [hderiv]; ring
  have hfH_per : PerX (N : ℝ) fH := fullGalSynth_perX hN U_H
  have hsg_c := continuousOn_sign_snd hP
  have hwH_c : ContinuousOn wH (univ ×ˢ S.P.E) :=
    (hsg_c.mul (hP.φ_smooth.continuous.comp continuous_snd).continuousOn).mul
      (fullGalSynth_continuousOn hP hr1 U_H)
  have hU_snd_c : ContinuousOn (fun q : ℝ × ℝ => S.U |q.2|) (univ ×ˢ S.P.E) :=
    hU_cont.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have hint_lhs : Integrable (fun q => wtdFn S.P g q * (S.U |q.2| * wH q)) (cylMeasure (N : ℝ) S.P) :=
    integrable_cylMeasure_of_continuousOn hP hN
      (((hsg_c.mul (hP.φ_smooth.continuous.comp continuous_snd).continuousOn).mul hg_c).mul (hU_snd_c.mul hwH_c))
  have hint_wH2 : Integrable (fun q => wH q ^ 2) (cylMeasure (N : ℝ) S.P) :=
    integrable_cylMeasure_of_continuousOn hP hN (hwH_c.pow 2)
  have hbd_cyl : |(π * (N : ℝ)) * ⟪G_H, bandMultUCLM hS B V_H⟫| ≤
      (M_U / 2) * M_c * ((π * (N : ℝ)) * ‖V_H‖ ^ 2) := by
    rw [hpar, ← hwH_L2_eq]
    unfold cylMeasure
    rw [integral_prod_symm _ hint_lhs, integral_prod_symm _ hint_wH2]
    have hslice_abs : ∀ y ∈ S.P.E,
        |∫ x in Ioc (0 : ℝ) (2 * π * (N : ℝ)), wtdFn S.P g (x, y) * (S.U |y| * wH (x, y))| ≤
          (M_U / 2) * M_c * ∫ x in Ioc (0 : ℝ) (2 * π * (N : ℝ)), wH (x, y) ^ 2 := by
      intro y hy
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * (N : ℝ)),
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * (N : ℝ))]
      have hrew : (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), wtdFn S.P g (x, y) * (S.U |y| * wH (x, y))) =
          S.U |y| * ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)),
            -(c_tr (x, y) * deriv (fun t => wH (t, y)) x) * wH (x, y) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ => by rw [hwg_eq y hy x]; ring
      have hc_y_cd : ContDiff ℝ (1 : ℕ) (fun x => c_tr (x, y)) := by
        rw [← contDiffOn_univ]
        exact hc_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ => ⟨trivial, hy⟩)
      have hw_y_cd : ContDiff ℝ (1 : ℕ) (fun x => wH (x, y)) := by
        rw [← contDiffOn_univ]
        exact (contDiffOn_const (c := Real.sign y * S.P.φ y)).mul
          (hfH_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ => ⟨trivial, hy⟩))
      have hibp := periodic_transport_ibp_1d (by positivity : (0 : ℝ) < 2 * π * (N : ℝ))
        (fun x => hc_per (x, y))
        (fun x => by dsimp only [wH, wtdFn]; rw [hfH_per (x, y)])
        hc_y_cd hw_y_cd
      rw [hrew, hibp, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hderiv_c_cont : Continuous (fun x => deriv (fun t => c_tr (t, y)) x) :=
        hc_y_cd.continuous_deriv (by norm_num)
      have hinner_abs : |∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), deriv (fun t => c_tr (t, y)) x * wH (x, y) ^ 2| ≤
          M_c * ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), wH (x, y) ^ 2 := by
        have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (a := 0) (b := 2 * π * (N : ℝ)) (by positivity)
          (f := fun x => deriv (fun t => c_tr (t, y)) x * wH (x, y) ^ 2)
        have h2 : (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), |deriv (fun t => c_tr (t, y)) x * wH (x, y) ^ 2|) ≤
            ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), M_c * wH (x, y) ^ 2 := by
          refine intervalIntegral.integral_mono_on (by positivity)
            ((hderiv_c_cont.mul (hw_y_cd.continuous.pow 2)).abs.intervalIntegrable _ _)
            (((hw_y_cd.continuous.pow 2).const_mul M_c).intervalIntegrable _ _)
            fun x _ => ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg (wH (x, y)))]
          exact mul_le_mul_of_nonneg_right (hc_bd (x, y) hy).2 (sq_nonneg _)
        rw [intervalIntegral.integral_const_mul] at h2
        exact h1.trans h2
      calc abs (S.U |y|) * ((1 / 2) * |∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), deriv (fun t => c_tr (t, y)) x * wH (x, y) ^ 2|)
          ≤ M_U * ((1 / 2) * (M_c * ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), wH (x, y) ^ 2)) :=
            mul_le_mul (hMU_bd y hy)
              (mul_le_mul_of_nonneg_left hinner_abs (by norm_num)) (by positivity) hMU_pos.le
        _ = (M_U / 2) * M_c * ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), wH (x, y) ^ 2 := by ring
    calc |∫ y in S.P.E, ∫ x in Ioc (0 : ℝ) (2 * π * (N : ℝ)), wtdFn S.P g (x, y) * (S.U |y| * wH (x, y))|
        ≤ ∫ y in S.P.E, |∫ x in Ioc (0 : ℝ) (2 * π * (N : ℝ)), wtdFn S.P g (x, y) * (S.U |y| * wH (x, y))| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y in S.P.E, (M_U / 2) * M_c * ∫ x in Ioc (0 : ℝ) (2 * π * (N : ℝ)), wH (x, y) ^ 2 :=
          setIntegral_mono_on hint_lhs.integral_prod_right.abs
            (hint_wH2.integral_prod_right.const_mul _) (measurableSet_symE hlo) hslice_abs
      _ = (M_U / 2) * M_c * ∫ y in S.P.E, ∫ x in Ioc (0 : ℝ) (2 * π * (N : ℝ)), wH (x, y) ^ 2 :=
          integral_const_mul _ _
  rw [abs_mul, abs_of_pos hpiN] at hbd_cyl
  exact le_of_mul_le_mul_left (by linarith) hpiN

private lemma band_bessel_L2_le {P : Profile} (hP : P.IsStrip)
    {N K : ℕ} (hN : 1 ≤ N) (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K)
    {h : ℝ × ℝ → ℝ} (hh_c : ContinuousOn h (univ ×ˢ P.E)) :
    (π * (N : ℝ)) * (∑ n : B, ∫ y in P.E, (fModeCosRaw N n.1 h y ^ 2 + fModeSinRaw N n.1 h y ^ 2)) ≤
      ∫ q, h q ^ 2 ∂(cylMeasure (N : ℝ) P) := by
  have hlo := hP.lo_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hpiN : (0 : ℝ) < π * (N : ℝ) := by positivity
  have hpt : ∀ y ∈ P.E,
      (π * (N : ℝ)) * ∑ n : B, (fModeCosRaw N n.1 h y ^ 2 + fModeSinRaw N n.1 h y ^ 2) ≤
        ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), h (x, y) ^ 2 := by
    intro y hy
    have hh_x : Continuous (fun x => h (x, y)) :=
      hh_c.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => ⟨trivial, hy⟩)
    let Sx : ℝ → ℝ := fun x => ∑ n : B,
      (fModeCosRaw N n.1 h y * cos ((n.1 : ℝ) * x / (N : ℝ)) +
       fModeSinRaw N n.1 h y * sin ((n.1 : ℝ) * x / (N : ℝ)))
    have hSx_c : Continuous Sx := by dsimp only [Sx]; fun_prop
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), (h (x, y) - Sx x) ^ 2 :=
      intervalIntegral.integral_nonneg (by positivity) fun x _ => sq_nonneg _
    have hcross : (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), h (x, y) * Sx x) =
        (π * (N : ℝ)) * ∑ n : B, (fModeCosRaw N n.1 h y ^ 2 + fModeSinRaw N n.1 h y ^ 2) := by
      have h1 : (fun x => h (x, y) * Sx x) = fun x => ∑ n : B,
          (fModeCosRaw N n.1 h y * (h (x, y) * cos ((n.1 : ℝ) * x / (N : ℝ))) +
           fModeSinRaw N n.1 h y * (h (x, y) * sin ((n.1 : ℝ) * x / (N : ℝ)))) := by
        funext x; dsimp only [Sx]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
      rw [h1, intervalIntegral_finset_sum_aux Finset.univ _ (fun n _ =>
        (((hh_x.mul (by fun_prop : Continuous fun x => cos ((n.1 : ℝ) * x / (N : ℝ)))).const_mul _).add
         ((hh_x.mul (by fun_prop : Continuous fun x => sin ((n.1 : ℝ) * x / (N : ℝ)))).const_mul _)).intervalIntegrable _ _),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hi1 : IntervalIntegrable (fun x => fModeCosRaw N n.1 h y * (h (x, y) * cos ((n.1 : ℝ) * x / (N : ℝ))))
          volume 0 (2 * π * (N : ℝ)) :=
        ((hh_x.mul (by fun_prop : Continuous fun x => cos ((n.1 : ℝ) * x / (N : ℝ)))).const_mul _).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x => fModeSinRaw N n.1 h y * (h (x, y) * sin ((n.1 : ℝ) * x / (N : ℝ))))
          volume 0 (2 * π * (N : ℝ)) :=
        ((hh_x.mul (by fun_prop : Continuous fun x => sin ((n.1 : ℝ) * x / (N : ℝ)))).const_mul _).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      unfold fModeCosRaw fModeSinRaw; field_simp [hpiN.ne']
    have hSsq : (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), Sx x ^ 2) =
        (π * (N : ℝ)) * ∑ n : B, (fModeCosRaw N n.1 h y ^ 2 + fModeSinRaw N n.1 h y ^ 2) := by
      have h1 : (fun x => Sx x ^ 2) = fun x => ∑ n : B,
          (fModeCosRaw N n.1 h y * (Sx x * cos ((n.1 : ℝ) * x / (N : ℝ))) +
           fModeSinRaw N n.1 h y * (Sx x * sin ((n.1 : ℝ) * x / (N : ℝ)))) := by
        funext x; rw [sq]; conv_lhs => rw [show Sx x = ∑ n : B,
          (fModeCosRaw N n.1 h y * cos ((n.1 : ℝ) * x / (N : ℝ)) +
           fModeSinRaw N n.1 h y * sin ((n.1 : ℝ) * x / (N : ℝ))) from rfl]
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ => by ring
      rw [h1, intervalIntegral_finset_sum_aux Finset.univ _ (fun n _ =>
        (((hSx_c.mul (by fun_prop : Continuous fun x => cos ((n.1 : ℝ) * x / (N : ℝ)))).const_mul _).add
         ((hSx_c.mul (by fun_prop : Continuous fun x => sin ((n.1 : ℝ) * x / (N : ℝ)))).const_mul _)).intervalIntegrable _ _),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hn1 : 1 ≤ n.1 := (Finset.mem_Icc.1 (hB n.2)).1
      have hSc : (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), Sx x * cos ((n.1 : ℝ) * x / (N : ℝ))) =
          (π * (N : ℝ)) * fModeCosRaw N n.1 h y := by
        have heq : (fun x => Sx x * cos ((n.1 : ℝ) * x / (N : ℝ))) = fun x => ∑ k : B,
            (fModeCosRaw N k.1 h y * (cos ((k.1 : ℝ) * x / (N : ℝ)) * cos ((n.1 : ℝ) * x / (N : ℝ))) +
             fModeSinRaw N k.1 h y * (sin ((k.1 : ℝ) * x / (N : ℝ)) * cos ((n.1 : ℝ) * x / (N : ℝ)))) := by
          funext x; dsimp only [Sx]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
        rw [heq, intervalIntegral_finset_sum_aux Finset.univ _ (fun k _ =>
          ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _)), Finset.sum_eq_single n]
        · rw [intervalIntegral.integral_add
            ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _)
            ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            integral_cos_mul_cos N hN n.1 n.1 hn1 hn1, ite_eq_left rfl,
            show (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), sin ((n.1 : ℝ) * x / (N : ℝ)) * cos ((n.1 : ℝ) * x / (N : ℝ))) =
              ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), cos ((n.1 : ℝ) * x / (N : ℝ)) * sin ((n.1 : ℝ) * x / (N : ℝ)) from
              intervalIntegral.integral_congr fun _ _ => mul_comm _ _,
            integral_cos_mul_sin N hN n.1 n.1]
          ring
        · intro k _ hne
          have hne1 : k.1 ≠ n.1 := fun h' => hne (Subtype.ext h')
          have hk1 : 1 ≤ k.1 := (Finset.mem_Icc.1 (hB k.2)).1
          rw [intervalIntegral.integral_add
            ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _)
            ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            integral_cos_mul_cos N hN k.1 n.1 hk1 hn1, ite_eq_right hne1,
            show (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), sin ((k.1 : ℝ) * x / (N : ℝ)) * cos ((n.1 : ℝ) * x / (N : ℝ))) =
              ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), cos ((n.1 : ℝ) * x / (N : ℝ)) * sin ((k.1 : ℝ) * x / (N : ℝ)) from
              intervalIntegral.integral_congr fun _ _ => mul_comm _ _,
            integral_cos_mul_sin N hN n.1 k.1]
          ring
        · intro hnot; exact absurd (Finset.mem_univ n) hnot
      have hSs : (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), Sx x * sin ((n.1 : ℝ) * x / (N : ℝ))) =
          (π * (N : ℝ)) * fModeSinRaw N n.1 h y := by
        have heq : (fun x => Sx x * sin ((n.1 : ℝ) * x / (N : ℝ))) = fun x => ∑ k : B,
            (fModeCosRaw N k.1 h y * (cos ((k.1 : ℝ) * x / (N : ℝ)) * sin ((n.1 : ℝ) * x / (N : ℝ))) +
             fModeSinRaw N k.1 h y * (sin ((k.1 : ℝ) * x / (N : ℝ)) * sin ((n.1 : ℝ) * x / (N : ℝ)))) := by
          funext x; dsimp only [Sx]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
        rw [heq, intervalIntegral_finset_sum_aux Finset.univ _ (fun k _ =>
          ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _)), Finset.sum_eq_single n]
        · rw [intervalIntegral.integral_add
            ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _)
            ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            integral_cos_mul_sin N hN n.1 n.1,
            integral_sin_mul_sin N hN n.1 n.1 hn1 hn1, ite_eq_left rfl]
          ring
        · intro k _ hne
          have hne1 : k.1 ≠ n.1 := fun h' => hne (Subtype.ext h')
          have hk1 : 1 ≤ k.1 := (Finset.mem_Icc.1 (hB k.2)).1
          rw [intervalIntegral.integral_add
            ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _)
            ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            integral_cos_mul_sin N hN k.1 n.1,
            integral_sin_mul_sin N hN k.1 n.1 hk1 hn1, ite_eq_right hne1]
          ring
        · intro hnot; exact absurd (Finset.mem_univ n) hnot
      have hi1 : IntervalIntegrable (fun x => fModeCosRaw N n.1 h y * (Sx x * cos ((n.1 : ℝ) * x / (N : ℝ))))
          volume 0 (2 * π * (N : ℝ)) :=
        ((hSx_c.mul (by fun_prop : Continuous fun x => cos ((n.1 : ℝ) * x / (N : ℝ)))).const_mul _).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x => fModeSinRaw N n.1 h y * (Sx x * sin ((n.1 : ℝ) * x / (N : ℝ))))
          volume 0 (2 * π * (N : ℝ)) :=
        ((hSx_c.mul (by fun_prop : Continuous fun x => sin ((n.1 : ℝ) * x / (N : ℝ)))).const_mul _).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hSc, hSs]
      ring
    have hexp : (fun x => (h (x, y) - Sx x) ^ 2) =
        fun x => (h (x, y) ^ 2 - 2 * (h (x, y) * Sx x)) + Sx x ^ 2 := by funext x; ring
    have hi_h2 : IntervalIntegrable (fun x => h (x, y) ^ 2) volume 0 (2 * π * (N : ℝ)) :=
      (hh_x.pow 2).intervalIntegrable _ _
    have hi_2hS : IntervalIntegrable (fun x => 2 * (h (x, y) * Sx x)) volume 0 (2 * π * (N : ℝ)) :=
      ((hh_x.mul hSx_c).const_mul 2).intervalIntegrable _ _
    have hi_S2 : IntervalIntegrable (fun x => Sx x ^ 2) volume 0 (2 * π * (N : ℝ)) :=
      (hSx_c.pow 2).intervalIntegrable _ _
    rw [hexp, intervalIntegral.integral_add (hi_h2.sub hi_2hS) hi_S2,
      intervalIntegral.integral_sub hi_h2 hi_2hS, intervalIntegral.integral_const_mul, hcross, hSsq] at hnn
    linarith
  have hint_h2 : Integrable (fun q => h q ^ 2) (cylMeasure (N : ℝ) P) :=
    integrable_cylMeasure_of_continuousOn hP hN (hh_c.pow 2)
  have hterm_int : ∀ n : B, Integrable (fun y => fModeCosRaw N n.1 h y ^ 2 + fModeSinRaw N n.1 h y ^ 2)
      (volume.restrict P.E) := fun n =>
    (((continuousOn_fModeRaw hN hP hh_c).2.1 n.1).pow 2 |>.add
      (((continuousOn_fModeRaw hN hP hh_c).2.2 n.1).pow 2)).integrableOn_compact (isCompact_symE hlo)
  have hint_sum := integrable_and_integral_finset_sum_aux Finset.univ _ (fun n _ => hterm_int n)
  have hint_lhs : IntegrableOn (fun y => (π * (N : ℝ)) * ∑ n : B,
      (fModeCosRaw N n.1 h y ^ 2 + fModeSinRaw N n.1 h y ^ 2)) P.E volume :=
    hint_sum.1.const_mul _
  have hint_rhs : IntegrableOn (fun y => ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), h (x, y) ^ 2) P.E volume :=
    hint_h2.integral_prod_right.congr (Eventually.of_forall fun _ =>
      (intervalIntegral.integral_of_le (by positivity)).symm)
  have hmono := setIntegral_mono_on hint_lhs hint_rhs (measurableSet_symE hlo) hpt
  rw [integral_const_mul, hint_sum.2] at hmono
  have hrhs_eq : (∫ y in P.E, ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), h (x, y) ^ 2) =
      ∫ q, h q ^ 2 ∂(cylMeasure (N : ℝ) P) := by
    unfold cylMeasure; rw [integral_prod_symm _ hint_h2]
    exact setIntegral_congr_fun (measurableSet_symE hlo) fun _ _ =>
      intervalIntegral.integral_of_le (by positivity)
  rwa [hrhs_eq] at hmono

private lemma high_self_transport_nonloc_le {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {C_nl0 : ℝ} (hCnl0_pos : 0 < C_nl0)
    (hNl : ∀ {κ : ℝ} (hκ : 0 < κ), ‖nonlocModeCLM hS hκ‖ ≤ C_nl0 / κ)
    {N K r : ℕ} (hN : 1 ≤ N) (hr : 2 ≤ r) {lamf : ℝ} (hlamf : 0 < lamf)
    {c_tr : ℝ × ℝ → ℝ} {M_c Ag : ℝ} (hMc : 0 ≤ M_c) (hAg : 0 ≤ Ag)
    (hc_per : PerX (N : ℝ) c_tr) (hc_cd : ContDiffOn ℝ (1 : ℕ) c_tr (univ ×ˢ S.P.E))
    (hc_bd : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → |c_tr p| ≤ M_c ∧ |dxFn c_tr p| ≤ M_c)
    (U_H : FullGalH S.P.lo S.P.hi K r)
    (hU_supp : U_H.1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ bandHFinset N K → U_H.2 n = 0)
    (hg_hm : HmLe (N : ℝ) S.P r (fun p => -c_tr p * dxFn (fullGalSynth N K r U_H) p) Ag) :
    let B := bandHFinset N K
    let hB := bandHFinset_subset_Icc N K
    let V_H := fullGalToModeVec hS.strip K r B hB U_H
    let G_H := fullGalToModeVec hS.strip K r B hB
      (fullGalProj S.P.lo S.P.hi N K r (fun p => -c_tr p * dxFn (fullGalSynth N K r U_H) p))
    |⟪G_H, (bandMultUCLM hS B - bandCoercOpH hS (K := K) hN hlamf) V_H⟫| ≤
      (2 * C_nl0 / lamf) * M_c * ‖V_H‖ ^ 2 := by
  intro B hB V_H G_H
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hr1 : 1 ≤ r := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hpiN : (0 : ℝ) < π * (N : ℝ) := by positivity
  let fH := fullGalSynth N K r U_H
  let wH := wtdFn S.P fH
  let g := fun p => -c_tr p * dxFn fH p
  let h1 : ℝ × ℝ → ℝ := fun p => c_tr p * wH p
  let h2 : ℝ × ℝ → ℝ := fun p => dxFn c_tr p * wH p
  have hfH_cd : ContDiffOn ℝ (1 : ℕ) fH (univ ×ˢ S.P.E) :=
    (fullGalSynth_contDiffOn hP (N := N) (K := K) (r := r) hr U_H).of_le
      (by exact_mod_cast (show 1 ≤ r - 1 by omega))
  have hfH_dx_c : ContinuousOn (dxFn fH) (univ ×ˢ S.P.E) :=
    (fullGalSynth_continuousOn hP hr1 _).congr fun p hp => dxFn_fullGalSynth hlo hr1 U_H hp.2
  have hg_c : ContinuousOn g (univ ×ˢ S.P.E) := (hc_cd.continuousOn.neg).mul hfH_dx_c
  have hsg_c := continuousOn_sign_snd hP
  have hwH_c : ContinuousOn wH (univ ×ˢ S.P.E) :=
    (hsg_c.mul (hP.φ_smooth.continuous.comp continuous_snd).continuousOn).mul
      (fullGalSynth_continuousOn hP hr1 U_H)
  have hh1_c : ContinuousOn h1 (univ ×ˢ S.P.E) := hc_cd.continuousOn.mul hwH_c
  have hdx_c_cont : ContinuousOn (dxFn c_tr) (univ ×ˢ S.P.E) := by
    have hf1 : ContinuousOn (fun p => fderivWithin ℝ c_tr (univ ×ˢ S.P.E) p (1, 0)) (univ ×ˢ S.P.E) :=
      ((hc_cd.continuousOn_fderivWithin (uniqueDiffOn_univ_prod_E hP) (by norm_num)).clm_apply continuousOn_const)
    refine hf1.congr fun p hp => ?_
    have hline : HasDerivAt (fun x : ℝ => c_tr (x, p.2))
        (fderivWithin ℝ c_tr (univ ×ˢ S.P.E) p (1, 0)) p.1 := by
      have hfd := (hc_cd.differentiableOn (by norm_num) p hp).hasFDerivWithinAt
      have hmap : Set.MapsTo (fun x : ℝ => (x, p.2)) univ (univ ×ˢ S.P.E) := fun _ _ => ⟨trivial, hp.2⟩
      have hcomp := hfd.comp p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)).hasFDerivAt.hasFDerivWithinAt hmap
      simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using (hcomp.hasFDerivAt Filter.univ_mem).hasDerivAt
    exact hline.deriv
  have hh2_c : ContinuousOn h2 (univ ×ˢ S.P.E) := hdx_c_cont.mul hwH_c
  have hfH_per : PerX (N : ℝ) fH := fullGalSynth_perX hN U_H
  have hh1_per : PerX (N : ℝ) h1 := fun p => by dsimp only [h1, wH, wtdFn]; rw [hc_per p, hfH_per p]
  have hwg_prod_rule : ∀ y ∈ S.P.E, ∀ x : ℝ,
      wtdFn S.P g (x, y) = -dxFn h1 (x, y) + h2 (x, y) := fun y hy x => by
    have hc_y : HasDerivAt (fun t => c_tr (t, y)) (dxFn c_tr (x, y)) x := by
      have hcd_y : ContDiff ℝ (1 : ℕ) (fun t => c_tr (t, y)) := by
        rw [← contDiffOn_univ]
        exact hc_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ => ⟨trivial, hy⟩)
      exact (hcd_y.differentiable (by norm_num) x).hasDerivAt
    have hw_y : HasDerivAt (fun t => wH (t, y)) (Real.sign y * S.P.φ y * dxFn fH (x, y)) x := by
      have hcd_y : ContDiff ℝ (1 : ℕ) (fun t => fH (t, y)) := by
        rw [← contDiffOn_univ]
        exact hfH_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ => ⟨trivial, hy⟩)
      exact ((hcd_y.differentiable (by norm_num) x).hasDerivAt).const_mul (Real.sign y * S.P.φ y)
    have hmul_d : dxFn h1 (x, y) = dxFn c_tr (x, y) * wH (x, y) +
        c_tr (x, y) * (Real.sign y * S.P.φ y * dxFn fH (x, y)) := (hc_y.mul hw_y).deriv
    dsimp only [wtdFn, g, h2]; rw [hmul_d]; ring
  let a1 : B → ℝ := fun n =>
    √(∫ y in S.P.E, (fModeCosRaw N n.1 h1 y ^ 2 + fModeSinRaw N n.1 h1 y ^ 2))
  let a2 : B → ℝ := fun n =>
    √(∫ y in S.P.E, (fModeCosRaw N n.1 h2 y ^ 2 + fModeSinRaw N n.1 h2 y ^ 2))
  have hmode_le : ∀ n : B, ‖G_H n‖ ≤ ((n.1 : ℝ) / (N : ℝ)) * a1 n + a2 n := fun n => by
    obtain ⟨hgc, hgs⟩ := fullGalToModeVec_fullGalProj_coeFn hP hN hr1 B hB hAg hg_c hg_hm n
    have hc_id : ∀ y ∈ S.P.E,
        fModeCosRaw N n.1 (wtdFn S.P g) y =
          -((n.1 : ℝ) / (N : ℝ)) * fModeSinRaw N n.1 h1 y + fModeCosRaw N n.1 h2 y := fun y hy => by
      have hh1_y : ContDiff ℝ (1 : ℕ) (fun x => h1 (x, y)) := by
        rw [← contDiffOn_univ]
        exact (hc_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ => ⟨trivial, hy⟩)).mul
          ((contDiffOn_const (c := Real.sign y * S.P.φ y)).mul
            (hfH_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ => ⟨trivial, hy⟩)))
      have hibp := (fMode_dxFn_periodic hN hh1_per hh1_y).2 n.1
      have hdx_c : Continuous (fun x => dxFn h1 (x, y)) := hh1_y.continuous_deriv (by norm_num)
      have hh2_x : Continuous (fun x => h2 (x, y)) :=
        hh2_c.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => ⟨trivial, hy⟩)
      have hcos_c : Continuous (fun x => cos ((n.1 : ℝ) * x / (N : ℝ))) := by fun_prop
      have hi1 : IntervalIntegrable (fun x => -(dxFn h1 (x, y) * cos ((n.1 : ℝ) * x / (N : ℝ))))
          volume 0 (2 * π * (N : ℝ)) := (hdx_c.mul hcos_c).neg.intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x => h2 (x, y) * cos ((n.1 : ℝ) * x / (N : ℝ)))
          volume 0 (2 * π * (N : ℝ)) := (hh2_x.mul hcos_c).intervalIntegrable _ _
      have hlin : fModeCosRaw N n.1 (wtdFn S.P g) y =
          -fModeCosRaw N n.1 (dxFn h1) y + fModeCosRaw N n.1 h2 y := by
        unfold fModeCosRaw
        have hcongr : (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), wtdFn S.P g (x, y) * cos ((n.1 : ℝ) * x / (N : ℝ))) =
            ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)),
              (-(dxFn h1 (x, y) * cos ((n.1 : ℝ) * x / (N : ℝ))) + h2 (x, y) * cos ((n.1 : ℝ) * x / (N : ℝ))) :=
          intervalIntegral.integral_congr fun x _ => by rw [hwg_prod_rule y hy x]; ring
        rw [hcongr, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_neg]; ring
      rw [hlin, hibp.1]; ring
    have hs_id : ∀ y ∈ S.P.E,
        fModeSinRaw N n.1 (wtdFn S.P g) y =
          ((n.1 : ℝ) / (N : ℝ)) * fModeCosRaw N n.1 h1 y + fModeSinRaw N n.1 h2 y := fun y hy => by
      have hh1_y : ContDiff ℝ (1 : ℕ) (fun x => h1 (x, y)) := by
        rw [← contDiffOn_univ]
        exact (hc_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ => ⟨trivial, hy⟩)).mul
          ((contDiffOn_const (c := Real.sign y * S.P.φ y)).mul
            (hfH_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ => ⟨trivial, hy⟩)))
      have hibp := (fMode_dxFn_periodic hN hh1_per hh1_y).2 n.1
      have hdx_c : Continuous (fun x => dxFn h1 (x, y)) := hh1_y.continuous_deriv (by norm_num)
      have hh2_x : Continuous (fun x => h2 (x, y)) :=
        hh2_c.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => ⟨trivial, hy⟩)
      have hsin_c : Continuous (fun x => sin ((n.1 : ℝ) * x / (N : ℝ))) := by fun_prop
      have hi1 : IntervalIntegrable (fun x => -(dxFn h1 (x, y) * sin ((n.1 : ℝ) * x / (N : ℝ))))
          volume 0 (2 * π * (N : ℝ)) := (hdx_c.mul hsin_c).neg.intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x => h2 (x, y) * sin ((n.1 : ℝ) * x / (N : ℝ)))
          volume 0 (2 * π * (N : ℝ)) := (hh2_x.mul hsin_c).intervalIntegrable _ _
      have hlin : fModeSinRaw N n.1 (wtdFn S.P g) y =
          -fModeSinRaw N n.1 (dxFn h1) y + fModeSinRaw N n.1 h2 y := by
        unfold fModeSinRaw
        have hcongr : (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), wtdFn S.P g (x, y) * sin ((n.1 : ℝ) * x / (N : ℝ))) =
            ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)),
              (-(dxFn h1 (x, y) * sin ((n.1 : ℝ) * x / (N : ℝ))) + h2 (x, y) * sin ((n.1 : ℝ) * x / (N : ℝ))) :=
          intervalIntegral.integral_congr fun x _ => by rw [hwg_prod_rule y hy x]; ring
        rw [hcongr, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_neg]; ring
      rw [hlin, hibp.2]; ring
    have h1c_m : MemLp (fModeCosRaw N n.1 h1) 2 (volume.restrict (symE S.P.lo S.P.hi)) :=
      continuousOn_memLp_symE hlo ((continuousOn_fModeRaw hN hP hh1_c).2.1 n.1)
    have h1s_m : MemLp (fModeSinRaw N n.1 h1) 2 (volume.restrict (symE S.P.lo S.P.hi)) :=
      continuousOn_memLp_symE hlo ((continuousOn_fModeRaw hN hP hh1_c).2.2 n.1)
    have h2c_m : MemLp (fModeCosRaw N n.1 h2) 2 (volume.restrict (symE S.P.lo S.P.hi)) :=
      continuousOn_memLp_symE hlo ((continuousOn_fModeRaw hN hP hh2_c).2.1 n.1)
    have h2s_m : MemLp (fModeSinRaw N n.1 h2) 2 (volume.restrict (symE S.P.lo S.P.hi)) :=
      continuousOn_memLp_symE hlo ((continuousOn_fModeRaw hN hP hh2_c).2.2 n.1)
    let v1 : ModeH S.P := WithLp.toLp 2 (-(h1s_m.toLp _), h1c_m.toLp _)
    let v2 : ModeH S.P := WithLp.toLp 2 (h2c_m.toLp _, h2s_m.toLp _)
    have hG_eq : G_H n = ((n.1 : ℝ) / (N : ℝ)) • v1 + v2 := by
      apply WithLp.ofLp_injective; apply Prod.ext
      · apply Lp.ext
        filter_upwards [ae_restrict_mem (measurableSet_symE hlo), hgc,
          Lp.coeFn_add (((n.1 : ℝ) / (N : ℝ)) • (-(h1s_m.toLp _))) (h2c_m.toLp _),
          Lp.coeFn_smul ((n.1 : ℝ) / (N : ℝ)) (-(h1s_m.toLp _)),
          Lp.coeFn_neg (h1s_m.toLp _), h1s_m.coeFn_toLp, h2c_m.coeFn_toLp] with y hy h1' h2' h3' h4' h5' h6'
        rw [h1', hc_id y hy]
        change _ = (((n.1 : ℝ) / (N : ℝ)) • (-(h1s_m.toLp _)) + h2c_m.toLp _ : L2E S.P.lo S.P.hi) y
        rw [h2', Pi.add_apply, h3', Pi.smul_apply, smul_eq_mul, h4', Pi.neg_apply, h5', h6']; ring
      · apply Lp.ext
        filter_upwards [ae_restrict_mem (measurableSet_symE hlo), hgs,
          Lp.coeFn_add (((n.1 : ℝ) / (N : ℝ)) • (h1c_m.toLp _)) (h2s_m.toLp _),
          Lp.coeFn_smul ((n.1 : ℝ) / (N : ℝ)) (h1c_m.toLp _),
          h1c_m.coeFn_toLp, h2s_m.coeFn_toLp] with y hy h1' h2' h3' h4' h5'
        rw [h1', hs_id y hy]
        change _ = (((n.1 : ℝ) / (N : ℝ)) • (h1c_m.toLp _) + h2s_m.toLp _ : L2E S.P.lo S.P.hi) y
        rw [h2', Pi.add_apply, h3', Pi.smul_apply, smul_eq_mul, h4', h5']
    have hv1_norm : ‖v1‖ = a1 n := by
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 ?_
      rw [withLp_prod_norm_sq, Real.sq_sqrt (integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))]
      dsimp only [v1, WithLp.ofLp_toLp]
      rw [norm_neg, L2E_norm_sq_eq_symE hlo, L2E_norm_sq_eq_symE hlo]
      change (∫ y in symE S.P.lo S.P.hi, ((h1s_m.toLp _ : L2E S.P.lo S.P.hi) y) ^ 2) +
          (∫ y in symE S.P.lo S.P.hi, ((h1c_m.toLp _ : L2E S.P.lo S.P.hi) y) ^ 2) =
          ∫ y in symE S.P.lo S.P.hi, (fModeCosRaw N n.1 h1 y ^ 2 + fModeSinRaw N n.1 h1 y ^ 2)
      rw [integral_add h1c_m.integrable_sq h1s_m.integrable_sq, add_comm]
      congr 1
      · exact integral_congr_ae (by filter_upwards [h1c_m.coeFn_toLp] with y hy; rw [hy])
      · exact integral_congr_ae (by filter_upwards [h1s_m.coeFn_toLp] with y hy; rw [hy])
    have hv2_norm : ‖v2‖ = a2 n := by
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 ?_
      rw [withLp_prod_norm_sq, Real.sq_sqrt (integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))]
      dsimp only [v2, WithLp.ofLp_toLp]
      rw [L2E_norm_sq_eq_symE hlo, L2E_norm_sq_eq_symE hlo]
      change (∫ y in symE S.P.lo S.P.hi, ((h2c_m.toLp _ : L2E S.P.lo S.P.hi) y) ^ 2) +
          (∫ y in symE S.P.lo S.P.hi, ((h2s_m.toLp _ : L2E S.P.lo S.P.hi) y) ^ 2) =
          ∫ y in symE S.P.lo S.P.hi, (fModeCosRaw N n.1 h2 y ^ 2 + fModeSinRaw N n.1 h2 y ^ 2)
      rw [integral_add h2c_m.integrable_sq h2s_m.integrable_sq]
      congr 1
      · exact integral_congr_ae (by filter_upwards [h2c_m.coeFn_toLp] with y hy; rw [hy])
      · exact integral_congr_ae (by filter_upwards [h2s_m.coeFn_toLp] with y hy; rw [hy])
    rw [hG_eq]
    calc ‖((n.1 : ℝ) / (N : ℝ)) • v1 + v2‖ ≤ ‖((n.1 : ℝ) / (N : ℝ)) • v1‖ + ‖v2‖ := norm_add_le _ _
      _ = ((n.1 : ℝ) / (N : ℝ)) * a1 n + a2 n := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hv1_norm, hv2_norm]
  have hwH_L2_eq : (∫ q, wH q ^ 2 ∂(cylMeasure (N : ℝ) S.P)) = (π * (N : ℝ)) * ‖V_H‖ ^ 2 :=
    band_wtdFn_L2_sq_of_supp hP hN hr1 B hB U_H hU_supp
  have hbessel : ∀ (h : ℝ × ℝ → ℝ), ContinuousOn h (univ ×ˢ S.P.E) →
      (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → |h p| ≤ M_c * |wH p|) →
      (∑ n : B, ∫ y in S.P.E, (fModeCosRaw N n.1 h y ^ 2 + fModeSinRaw N n.1 h y ^ 2)) ≤
        M_c ^ 2 * ‖V_H‖ ^ 2 := fun h hh_c hh_bd => by
    have hL2_h : (∫ q, h q ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤ M_c ^ 2 * ((π * (N : ℝ)) * ‖V_H‖ ^ 2) := by
      rw [← hwH_L2_eq, ← integral_const_mul]
      refine integral_mono_ae (integrable_cylMeasure_of_continuousOn hP hN (hh_c.pow 2))
        ((integrable_cylMeasure_of_continuousOn hP hN (hwH_c.pow 2)).const_mul _) ?_
      have hcyl : cylMeasure (N : ℝ) S.P = volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ S.P.E) := by
        unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      rw [hcyl]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      have h1' := pow_le_pow_left₀ (abs_nonneg _) (hh_bd q hq.2) 2
      simpa [sq_abs, mul_pow] using h1'
    have htot := (band_bessel_L2_le hP hN B hB hh_c).trans hL2_h
    exact le_of_mul_le_mul_left (by linarith) hpiN
  have ha1_sq : (∑ n : B, a1 n ^ 2) ≤ M_c ^ 2 * ‖V_H‖ ^ 2 := by
    have heq : (∑ n : B, a1 n ^ 2) = ∑ n : B, ∫ y in S.P.E, (fModeCosRaw N n.1 h1 y ^ 2 + fModeSinRaw N n.1 h1 y ^ 2) :=
      Finset.sum_congr rfl fun n _ => Real.sq_sqrt (integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [heq]
    exact hbessel h1 hh1_c fun p hp => by
      dsimp only [h1]; rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hc_bd p hp).1 (abs_nonneg _)
  have ha2_sq : (∑ n : B, a2 n ^ 2) ≤ M_c ^ 2 * ‖V_H‖ ^ 2 := by
    have heq : (∑ n : B, a2 n ^ 2) = ∑ n : B, ∫ y in S.P.E, (fModeCosRaw N n.1 h2 y ^ 2 + fModeSinRaw N n.1 h2 y ^ 2) :=
      Finset.sum_congr rfl fun n _ => Real.sq_sqrt (integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [heq]
    exact hbessel h2 hh2_c fun p hp => by
      dsimp only [h2]; rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hc_bd p hp).2 (abs_nonneg _)
  have hcs_sum : ∀ f : B → ℝ, (∀ n : B, 0 ≤ f n) → (∑ n : B, f n ^ 2) ≤ M_c ^ 2 * ‖V_H‖ ^ 2 →
      (∑ n : B, f n * ‖V_H n‖) ≤ M_c * ‖V_H‖ ^ 2 := fun f hf hfsq => by
    have hsq : (∑ n : B, f n * ‖V_H n‖) ^ 2 ≤ (M_c * ‖V_H‖ ^ 2) ^ 2 := by
      calc (∑ n : B, f n * ‖V_H n‖) ^ 2
          ≤ (∑ n : B, f n ^ 2) * (∑ n : B, ‖V_H n‖ ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun n => ‖V_H n‖)
        _ ≤ (M_c ^ 2 * ‖V_H‖ ^ 2) * ‖V_H‖ ^ 2 := by
            rw [← PiLp.norm_sq_eq_of_L2]; exact mul_le_mul_of_nonneg_right hfsq (sq_nonneg _)
        _ = (M_c * ‖V_H‖ ^ 2) ^ 2 := by ring
    exact (sq_le_sq₀ (Finset.sum_nonneg fun n _ => mul_nonneg (hf n) (norm_nonneg _)) (by positivity)).1 hsq
  let bandNonloc : ModeVec S.P B →L[ℝ] ModeVec S.P B := bandMultUCLM hS B - bandCoercOpH hS (K := K) hN hlamf
  rw [PiLp.inner_apply]
  calc |∑ n : B, ⟪G_H n, (bandNonloc V_H) n⟫|
      ≤ ∑ n : B, |⟪G_H n, (bandNonloc V_H) n⟫| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n : B, ((C_nl0 / lamf) * (a1 n * ‖V_H n‖) + (C_nl0 / lamf) * (a2 n * ‖V_H n‖)) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have hn1 : 1 ≤ n.1 := (Finset.mem_Icc.1 (bandHFinset_subset_Icc N K n.2)).1
        have hκ : 0 < lamf * (n.1 : ℝ) / (N : ℝ) := by positivity
        have hgt : 3 * N < 2 * n.1 := (Finset.mem_filter.1 n.2).2
        have hgt' : (3 : ℝ) * (N : ℝ) < 2 * (n.1 : ℝ) := by exact_mod_cast hgt
        have hrat1 : (1 : ℝ) ≤ (n.1 : ℝ) / (N : ℝ) := by rw [one_le_div hNpos]; linarith
        have hnonloc_n : (bandNonloc V_H) n = nonlocModeCLM hS hκ (V_H n) := rfl
        rw [hnonloc_n]
        have hnl_bd : ‖nonlocModeCLM hS hκ (V_H n)‖ ≤ (C_nl0 / (lamf * (n.1 : ℝ) / (N : ℝ))) * ‖V_H n‖ :=
          ((nonlocModeCLM hS hκ).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hNl hκ) (norm_nonneg _))
        have hcancel1 : (C_nl0 / (lamf * (n.1 : ℝ) / (N : ℝ))) * ((n.1 : ℝ) / (N : ℝ)) = C_nl0 / lamf := by
          have hn_ne : (n.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          field_simp [hlamf.ne', hNpos.ne', hn_ne]
        have hcancel2 : C_nl0 / (lamf * (n.1 : ℝ) / (N : ℝ)) ≤ C_nl0 / lamf := by
          have hge : lamf ≤ lamf * (n.1 : ℝ) / (N : ℝ) := by
            have : lamf * 1 ≤ lamf * ((n.1 : ℝ) / (N : ℝ)) := mul_le_mul_of_nonneg_left hrat1 hlamf.le
            linarith [show lamf * ((n.1 : ℝ) / (N : ℝ)) = lamf * (n.1 : ℝ) / (N : ℝ) by ring]
          exact div_le_div_of_nonneg_left hCnl0_pos.le hlamf hge
        calc |⟪G_H n, nonlocModeCLM hS hκ (V_H n)⟫|
            ≤ ‖G_H n‖ * ‖nonlocModeCLM hS hκ (V_H n)‖ := abs_real_inner_le_norm _ _
          _ ≤ (((n.1 : ℝ) / (N : ℝ)) * a1 n + a2 n) * ((C_nl0 / (lamf * (n.1 : ℝ) / (N : ℝ))) * ‖V_H n‖) :=
              mul_le_mul (hmode_le n) hnl_bd (norm_nonneg _) (by positivity)
          _ = ((C_nl0 / (lamf * (n.1 : ℝ) / (N : ℝ))) * ((n.1 : ℝ) / (N : ℝ))) * (a1 n * ‖V_H n‖) +
              (C_nl0 / (lamf * (n.1 : ℝ) / (N : ℝ))) * (a2 n * ‖V_H n‖) := by ring
          _ ≤ (C_nl0 / lamf) * (a1 n * ‖V_H n‖) + (C_nl0 / lamf) * (a2 n * ‖V_H n‖) := by
              rw [hcancel1]
              exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcancel2 (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
    _ = (C_nl0 / lamf) * (∑ n : B, a1 n * ‖V_H n‖) + (C_nl0 / lamf) * (∑ n : B, a2 n * ‖V_H n‖) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (C_nl0 / lamf) * (M_c * ‖V_H‖ ^ 2) + (C_nl0 / lamf) * (M_c * ‖V_H‖ ^ 2) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (hcs_sum a1 (fun _ => Real.sqrt_nonneg _) ha1_sq) (by positivity))
          (mul_le_mul_of_nonneg_left (hcs_sum a2 (fun _ => Real.sqrt_nonneg _) ha2_sq) (by positivity))
    _ = (2 * C_nl0 / lamf) * M_c * ‖V_H‖ ^ 2 := by ring

/-- **Zero-loss high-frequency self-transport IBP bound:**
for any `2πN`-periodic `C¹` transport coefficient `c_tr` with `|c_tr| ≤ M_c` and `|∂_x c_tr| ≤ M_c`,
and any `U_H : FullGalH` (`r ≥ 2`) supported on `bandHFinset N K`,
`|⟪P_H (-c_tr * ∂_x f_H), bandCoercOpH V_H⟫| ≤ (C_U + C_nl / lamf) * M_c * ‖V_H‖²`,
with ZERO loss of derivatives and ZERO dependence on `N` or `K`! -/
theorem high_self_transport_inner_le {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ C_U C_nl : ℝ, 0 < C_U ∧ 0 < C_nl ∧
      ∀ {N K r : ℕ} (hN : 1 ≤ N), 2 ≤ r → ∀ {lamf : ℝ} (hlamf : 0 < lamf)
        {c_tr : ℝ × ℝ → ℝ} {M_c Ag : ℝ}, 0 ≤ M_c → 0 ≤ Ag →
        PerX (N : ℝ) c_tr → ContDiffOn ℝ (1 : ℕ) c_tr (univ ×ˢ S.P.E) →
        (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → |c_tr p| ≤ M_c ∧ |dxFn c_tr p| ≤ M_c) →
        ∀ (U_H : FullGalH S.P.lo S.P.hi K r),
        (U_H.1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ bandHFinset N K → U_H.2 n = 0) →
        HmLe (N : ℝ) S.P r (fun p => -c_tr p * dxFn (fullGalSynth N K r U_H) p) Ag →
        let B := bandHFinset N K
        let hB := bandHFinset_subset_Icc N K
        let V_H := fullGalToModeVec hS.strip K r B hB U_H
        let G_H := fullGalToModeVec hS.strip K r B hB
          (fullGalProj S.P.lo S.P.hi N K r (fun p => -c_tr p * dxFn (fullGalSynth N K r U_H) p))
        |⟪G_H, bandCoercOpH hS (K := K) hN hlamf V_H⟫| ≤ (C_U + C_nl / lamf) * M_c * ‖V_H‖ ^ 2 := by
  have hlo := hS.strip.lo_pos
  obtain ⟨C_nl0, hCnl0_pos, hNl⟩ := nonlocModeCLM_opNorm_le hS
  have hU_cont : ContinuousOn (fun y : ℝ => S.U |y|) S.P.E :=
    ((shear_U_contDiff hS).continuous.comp continuous_abs).continuousOn
  obtain ⟨M_U0, hMU0⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn hU_cont
  let M_U : ℝ := max M_U0 1
  have hMU_pos : 0 < M_U := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMU_bd : ∀ y ∈ S.P.E, abs (S.U |y|) ≤ M_U := fun y hy =>
    (show abs (S.U |y|) ≤ M_U0 by simpa [Real.norm_eq_abs] using hMU0 y hy).trans (le_max_left _ _)
  refine ⟨M_U / 2 + 1, 2 * C_nl0, by positivity, by positivity, ?_⟩
  intro N K r hN hr lamf hlamf c_tr M_c Ag hMc hAg hc_per hc_cd hc_bd U_H hU_supp hg_hm B hB V_H G_H
  have h1 := high_self_transport_multU_le hS hMU_pos hMU_bd hN hr hMc hAg hc_per hc_cd hc_bd U_H hU_supp hg_hm
  have h2 := high_self_transport_nonloc_le hS hCnl0_pos hNl hN hr hlamf hMc hAg hc_per hc_cd hc_bd U_H hU_supp hg_hm
  have hsplit : ⟪G_H, bandCoercOpH hS (K := K) hN hlamf V_H⟫ =
      ⟪G_H, bandMultUCLM hS B V_H⟫ - ⟪G_H, (bandMultUCLM hS B - bandCoercOpH hS (K := K) hN hlamf) V_H⟫ := by
    have hEq : bandCoercOpH hS (K := K) hN hlamf V_H =
        bandMultUCLM hS B V_H - (bandMultUCLM hS B - bandCoercOpH hS (K := K) hN hlamf) V_H := by
      change bandCoercOpH hS (K := K) hN hlamf V_H =
        bandMultUCLM hS B V_H - (bandMultUCLM hS B V_H - bandCoercOpH hS (K := K) hN hlamf V_H)
      abel
    rw [hEq, inner_sub_right]
  rw [hsplit]
  calc |⟪G_H, bandMultUCLM hS B V_H⟫ - ⟪G_H, (bandMultUCLM hS B - bandCoercOpH hS (K := K) hN hlamf) V_H⟫|
      ≤ |⟪G_H, bandMultUCLM hS B V_H⟫| + |⟪G_H, (bandMultUCLM hS B - bandCoercOpH hS (K := K) hN hlamf) V_H⟫| :=
        abs_sub _ _
    _ ≤ (M_U / 2) * M_c * ‖V_H‖ ^ 2 + (2 * C_nl0 / lamf) * M_c * ‖V_H‖ ^ 2 := add_le_add h1 h2
    _ ≤ (M_U / 2 + 1 + 2 * C_nl0 / lamf) * M_c * ‖V_H‖ ^ 2 := by nlinarith [mul_nonneg hMc (sq_nonneg ‖V_H‖)]

/-! #### Exponential mild product rule and `bandH_weighted_energy_bound` -/

/-- Elementary mild product rule in a Banach space. -/
theorem banach_exp_mild_rule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b h C' : ℝ} (hab : a ≤ b) (_hC' : 0 ≤ C')
    (W : C(Icc a b, E)) (W' : ℝ → E)
    (hW'_m : AEStronglyMeasurable W' (volume.restrict (Icc a b)))
    (hW'_bd : ∀ τ ∈ Icc a b, ‖W' τ‖ ≤ C')
    (hmild : ∀ s₁ s₂ : Icc a b, W s₂ - W s₁ = ∫ τ in (s₁ : ℝ)..(s₂ : ℝ), W' τ) :
    let w : C(Icc a b, E) :=
      ⟨fun s => exp (-h * ((s : ℝ) - a)) • W s,
        ((continuous_exp.comp (continuous_const.mul (continuous_subtypeVal.sub continuous_const))).smul W.continuous)⟩
    ∀ s₁ s₂ : Icc a b, (s₁ : ℝ) ≤ (s₂ : ℝ) →
      w s₂ - w s₁ = ∫ τ in (s₁ : ℝ)..(s₂ : ℝ),
        (-h • w (Set.projIcc a b hab τ) + exp (-h * (τ - a)) • W' τ) := by
  intro w s₁ s₂ hle
  have hsub : Icc (s₁ : ℝ) (s₂ : ℝ) ⊆ Icc a b := Icc_subset_Icc s₁.2.1 s₂.2.2
  let φ : ℝ → ℝ := fun t => exp (-h * (t - a))
  have hφ_c : Continuous φ := continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hφ_d : ∀ t, HasDerivAt φ (-h * φ t) t := fun t => by
    have h1 := ((hasDerivAt_id t).sub_const a).const_mul (-h)
    have h2 := h1.exp
    simpa [φ, mul_one, mul_comm, mul_left_comm, mul_assoc] using h2
  have hW'_int : IntegrableOn W' (Icc (s₁ : ℝ) (s₂ : ℝ)) volume := by
    refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := C')).mono'
      (hW'_m.mono_set hsub) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact hW'_bd τ (hsub hτ)
  have hW'_ii : IntervalIntegrable W' volume (s₁ : ℝ) (s₂ : ℝ) :=
    (hW'_int.mono_set (by rw [uIcc_of_le hle])).intervalIntegrable
  have hstep1 : w s₂ - w s₁ = (φ s₂ - φ s₁) • W s₁ + φ s₂ • (∫ τ in (s₁ : ℝ)..(s₂ : ℝ), W' τ) := by
    have hΔ := hmild s₁ s₂
    have hW2 : W s₂ = W s₁ + ∫ τ in (s₁ : ℝ)..(s₂ : ℝ), W' τ := by rw [← hΔ]; abel
    change φ s₂ • W s₂ - φ s₁ • W s₁ = _
    rw [hW2, smul_add, sub_smul]; abel
  have hstep2 : (φ s₂ - φ s₁) • W s₁ = ∫ τ in (s₁ : ℝ)..(s₂ : ℝ), (-h * φ τ) • W s₁ := by
    have hftc : φ s₂ - φ s₁ = ∫ τ in (s₁ : ℝ)..(s₂ : ℝ), (-h * φ τ) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hφ_d τ)
        ((hφ_c.const_mul (-h)).intervalIntegrable _ _)).symm
    rw [hftc, ← intervalIntegral.integral_smul_const]
  let S : Set ℝ := Icc (s₁ : ℝ) (s₂ : ℝ)
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  have hT_m : MeasurableSet T := measurableSet_le measurable_fst measurable_snd
  let G : ℝ × ℝ → E := fun p => (-h * φ p.2) • W' p.1
  have hG_m : AEStronglyMeasurable G ((volume.restrict S).prod (volume.restrict S)) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => -h * φ p.2) ((volume.restrict S).prod (volume.restrict S)) :=
      ((hφ_c.const_mul (-h)).comp continuous_snd).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => W' p.1) ((volume.restrict S).prod (volume.restrict S)) :=
      (hW'_m.mono_set hsub).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact h1.smul h2
  obtain ⟨Mφ, hMφ⟩ := (isCompact_Icc (a := (s₁ : ℝ)) (b := (s₂ : ℝ))).exists_bound_of_continuousOn hφ_c.continuousOn
  have hG_int : Integrable G ((volume.restrict S).prod (volume.restrict S)) := by
    have hfin : IsFiniteMeasure ((volume.restrict S).prod (volume.restrict S)) :=
      @Measure.prod.instIsFiniteMeasure _ _ _ _ _ _ ⟨by simp [S, Real.volume_Icc]⟩ ⟨by simp [S, Real.volume_Icc]⟩
    refine (integrable_const ((|h| * max Mφ 0) * C')).mono' hG_m ?_
    have hmem1 : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict S).prod (volume.restrict S)), p.1 ∈ S :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    have hmem2 : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict S).prod (volume.restrict S)), p.2 ∈ S :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hmem1, hmem2] with p hp1 hp2
    dsimp only [G]; rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((hMφ p.2 hp2).trans (le_max_left _ _)) (abs_nonneg _))
      (hW'_bd p.1 (hsub hp1)) (norm_nonneg _) (by positivity)
  have hIcc_eq_ii : ∀ {p q : ℝ} (hpq : p ≤ q) (f : ℝ → E),
      (∫ t in Icc p q, f t) = ∫ t in p..q, f t := fun hpq f => by
    rw [intervalIntegral.integral_of_le hpq, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hfub : (∫ τ in (s₁ : ℝ)..(s₂ : ℝ), (φ s₂ - φ τ) • W' τ) =
      ∫ u in (s₁ : ℝ)..(s₂ : ℝ), (-h * φ u) • (W (Set.projIcc a b hab u) - W s₁) := by
    have hlhs : (∫ p in T, G p ∂((volume.restrict S).prod (volume.restrict S))) =
        ∫ τ in (s₁ : ℝ)..(s₂ : ℝ), (φ s₂ - φ τ) • W' τ := by
      rw [← integral_indicator hT_m, integral_prod _ (hG_int.indicator hT_m), hIcc_eq_ii hle]
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le hle] at hτ
      have hind : (fun u => T.indicator G (τ, u)) = (Ici τ).indicator (fun u => (-h * φ u) • W' τ) := by
        ext u; by_cases h : τ ≤ u <;> simp [T, G, h]
      rw [hind, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
        show Ici τ ∩ S = Icc τ (s₂ : ℝ) from by
          ext u; simp only [mem_inter_iff, mem_Ici, S, mem_Icc]
          exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨h1, hτ.1.trans h1, h2⟩⟩,
        hIcc_eq_ii hτ.2, intervalIntegral.integral_smul_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hφ_d u)
          ((hφ_c.const_mul (-h)).intervalIntegrable _ _)]
    have hrhs : (∫ p in T, G p ∂((volume.restrict S).prod (volume.restrict S))) =
        ∫ u in (s₁ : ℝ)..(s₂ : ℝ), (-h * φ u) • (W (Set.projIcc a b hab u) - W s₁) := by
      rw [← integral_indicator hT_m, integral_prod_symm _ (hG_int.indicator hT_m), hIcc_eq_ii hle]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le hle] at hu
      have hind : (fun τ => T.indicator G (τ, u)) = (Iic u).indicator (fun τ => (-h * φ u) • W' τ) := by
        ext τ; by_cases h : τ ≤ u <;> simp [T, G, h]
      rw [hind, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        show Iic u ∩ S = Icc (s₁ : ℝ) u from by
          ext τ; simp only [mem_inter_iff, mem_Iic, S, mem_Icc]
          exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hu.2⟩⟩,
        hIcc_eq_ii hu.1, intervalIntegral.integral_smul]
      have hproj : (Set.projIcc a b hab u : ℝ) = u := by simp [Set.projIcc_of_mem hab (hsub hu)]
      have hm := hmild s₁ (Set.projIcc a b hab u)
      rw [hproj] at hm
      rw [← hm]
    rw [← hlhs, hrhs]
  have hii_φW' : IntervalIntegrable (fun τ => φ τ • W' τ) volume (s₁ : ℝ) (s₂ : ℝ) := by
    have h1 : IntegrableOn (fun τ => φ τ • W' τ) S volume := by
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := max Mφ 0 * C')).mono'
        (hφ_c.aestronglyMeasurable.smul (hW'_m.mono_set hsub)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      rw [norm_smul]
      exact mul_le_mul ((hMφ τ hτ).trans (le_max_left _ _)) (hW'_bd τ (hsub hτ)) (norm_nonneg _) (le_max_right _ _)
    exact (h1.mono_set (by rw [uIcc_of_le hle])).intervalIntegrable
  have hstep3 : φ s₂ • (∫ τ in (s₁ : ℝ)..(s₂ : ℝ), W' τ) =
      (∫ τ in (s₁ : ℝ)..(s₂ : ℝ), φ τ • W' τ) +
      ∫ u in (s₁ : ℝ)..(s₂ : ℝ), (-h * φ u) • (W (Set.projIcc a b hab u) - W s₁) := by
    rw [← intervalIntegral.integral_smul, ← hfub]
    have h1 : (∫ τ in (s₁ : ℝ)..(s₂ : ℝ), (φ s₂ - φ τ) • W' τ) =
        (∫ τ in (s₁ : ℝ)..(s₂ : ℝ), φ s₂ • W' τ) - ∫ τ in (s₁ : ℝ)..(s₂ : ℝ), φ τ • W' τ := by
      have heq : (fun τ => (φ s₂ - φ τ) • W' τ) = fun τ => φ s₂ • W' τ - φ τ • W' τ := by
        funext τ; exact sub_smul _ _ _
      have hsub_ii : IntervalIntegrable (fun τ => φ s₂ • W' τ) volume (s₁ : ℝ) (s₂ : ℝ) :=
        IntervalIntegrable.smul hW'_ii (φ s₂)
      rw [heq, intervalIntegral.integral_sub hsub_ii hii_φW']
    rw [h1]; abel
  have hii1 : IntervalIntegrable (fun τ => (-h * φ τ) • W s₁) volume (s₁ : ℝ) (s₂ : ℝ) :=
    ((hφ_c.const_mul (-h)).smul continuous_const).intervalIntegrable _ _
  have hii2 : IntervalIntegrable (fun τ => (-h * φ τ) • (W (Set.projIcc a b hab τ) - W s₁)) volume (s₁ : ℝ) (s₂ : ℝ) :=
    ((hφ_c.const_mul (-h)).smul ((W.continuous.comp continuous_projIcc).sub continuous_const)).intervalIntegrable _ _
  rw [hstep1, hstep2, hstep3]
  have hcomb : (∫ τ in (s₁ : ℝ)..(s₂ : ℝ), (-h * φ τ) • W s₁) +
      ((∫ τ in (s₁ : ℝ)..(s₂ : ℝ), φ τ • W' τ) +
        ∫ τ in (s₁ : ℝ)..(s₂ : ℝ), (-h * φ τ) • (W (Set.projIcc a b hab τ) - W s₁)) =
      (∫ τ in (s₁ : ℝ)..(s₂ : ℝ), ((-h * φ τ) • W s₁ + (-h * φ τ) • (W (Set.projIcc a b hab τ) - W s₁))) +
        ∫ τ in (s₁ : ℝ)..(s₂ : ℝ), φ τ • W' τ := by
    rw [intervalIntegral.integral_add hii1 hii2]; abel
  rw [hcomb, ← intervalIntegral.integral_add (hii1.add hii2) hii_φW']
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le hle] at hτ
  have hproj : (Set.projIcc a b hab τ : ℝ) = τ := by simp [Set.projIcc_of_mem hab (hsub hτ)]
  dsimp only [w, ContinuousMap.coe_mk]
  rw [hproj, ← smul_add, add_sub_cancel, mul_smul]

/-- **Sharp `O(1/h)` weighted energy bound on `bandHFinset N K`** (NO Grönwall, NO `S` loss). -/
theorem bandH_weighted_energy_bound {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N K : ℕ} (hN : 1 ≤ N) {lamf h se c₀ C₀ γ M_ext C_rhs : ℝ}
    (hlamf : 0 < lamf) (hh : 0 < h) (hse : se ≤ 0)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (_hγ : 0 ≤ γ) (hMext : 0 ≤ M_ext) (hCrhs : 0 ≤ C_rhs)
    (hcoerc : ∀ V : ModeVec S.P (bandHFinset N K),
      c₀ * ‖V‖ ^ 2 ≤ ⟪V, bandCoercOpH hS (K := K) hN hlamf V⟫ ∧
      ⟪V, bandCoercOpH hS (K := K) hN hlamf V⟫ ≤ C₀ * ‖V‖ ^ 2)
    (hγ_small : 2 * γ / c₀ ≤ h)
    (W_H : C(Icc se 0, ModeVec S.P (bandHFinset N K)))
    (G_self G_ext : ℝ → ModeVec S.P (bandHFinset N K))
    (hG_m : AEStronglyMeasurable (fun τ =>
      bandFlatOpCLM hS hN hlamf (bandHFinset N K) (bandHFinset_subset_Icc N K) (W_H (Set.projIcc se 0 hse τ)) +
        G_self τ + G_ext τ) (volume.restrict (Icc se 0)))
    (hG_bd : ∀ τ ∈ Icc se 0,
      ‖bandFlatOpCLM hS hN hlamf (bandHFinset N K) (bandHFinset_subset_Icc N K) (W_H (Set.projIcc se 0 hse τ)) +
        G_self τ + G_ext τ‖ ≤ C_rhs)
    (hmild : ∀ s₁ s₂ : Icc se 0,
      W_H s₂ - W_H s₁ = ∫ τ in (s₁ : ℝ)..(s₂ : ℝ),
        (bandFlatOpCLM hS hN hlamf (bandHFinset N K) (bandHFinset_subset_Icc N K) (W_H (Set.projIcc se 0 hse τ)) +
          G_self τ + G_ext τ))
    (hself : ∀ τ ∈ Icc se 0,
      |⟪G_self τ, bandCoercOpH hS (K := K) hN hlamf (W_H (Set.projIcc se 0 hse τ))⟫| ≤
        γ * ‖W_H (Set.projIcc se 0 hse τ)‖ ^ 2)
    (hext : ∀ τ ∈ Icc se 0, ‖G_ext τ‖ ≤ M_ext * exp (h * (τ - se))) :
    ∀ s : Icc se 0,
      exp (-h * ((s : ℝ) - se)) * ‖W_H s‖ ≤
        √(C₀ / c₀) * ‖W_H ⟨se, left_mem_Icc.mpr hse⟩‖ + (2 * C₀ / (c₀ * h)) * M_ext := by
  let Bop := bandCoercOpH hS (K := K) hN hlamf
  let Fop := bandFlatOpCLM hS hN hlamf (bandHFinset N K) (bandHFinset_subset_Icc N K)
  let W' : ℝ → ModeVec S.P (bandHFinset N K) := fun τ =>
    Fop (W_H (Set.projIcc se 0 hse τ)) + G_self τ + G_ext τ
  let w : C(Icc se 0, ModeVec S.P (bandHFinset N K)) :=
    ⟨fun s => exp (-h * ((s : ℝ) - se)) • W_H s,
      (continuous_exp.comp (continuous_const.mul (continuous_subtypeVal.sub continuous_const))).smul W_H.continuous⟩
  let w' : ℝ → ModeVec S.P (bandHFinset N K) := fun τ =>
    -h • w (Set.projIcc se 0 hse τ) + exp (-h * (τ - se)) • W' τ
  have hrule := banach_exp_mild_rule (h := h) hse hCrhs W_H W' hG_m hG_bd hmild
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc se 0)
    (f := fun τ => w (Set.projIcc se 0 hse τ)) (w.continuous.comp continuous_projIcc).continuousOn
  obtain ⟨Me, hMe⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc se 0)
    (f := fun τ => exp (-h * (τ - se))) (by fun_prop : Continuous fun τ => exp (-h * (τ - se))).continuousOn
  have : SecondCountableTopologyEither ℝ (ModeVec S.P (bandHFinset N K)) := ⟨Or.inl inferInstance⟩
  have hw'_m : AEStronglyMeasurable w' (volume.restrict (Icc se 0)) :=
    ((w.continuous.comp continuous_projIcc).const_smul (-h)).aestronglyMeasurable.add
      ((by fun_prop : Continuous fun τ => exp (-h * (τ - se))).aestronglyMeasurable.smul hG_m)
  let Cw' : ℝ := h * max Mw 0 + max Me 0 * C_rhs
  have hw'_bd : ∀ τ ∈ Icc se 0, ‖w' τ‖ ≤ Cw' := fun τ hτ => by
    dsimp only [w', Cw']
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hh]
      exact mul_le_mul_of_nonneg_left ((hMw τ hτ).trans (le_max_left _ _)) hh.le
    · rw [norm_smul]
      exact mul_le_mul ((hMe τ hτ).trans (le_max_left _ _)) (hG_bd τ hτ) (norm_nonneg _) (le_max_right _ _)
  have hw_mild : ∀ s₁ s₂ : Icc se 0, w s₂ - w s₁ = ∫ τ in (s₁ : ℝ)..(s₂ : ℝ), w' τ := fun s₁ s₂ => by
    rcases le_total (s₁ : ℝ) (s₂ : ℝ) with hle | hle
    · exact hrule s₁ s₂ hle
    · rw [intervalIntegral.integral_symm, ← hrule s₂ s₁ hle]; abel
  let E : ℝ → ℝ := fun τ => ⟪w (Set.projIcc se 0 hse τ), Bop (w (Set.projIcc se 0 hse τ))⟫
  have hE_cont : ContinuousOn E (Icc se 0) :=
    ((w.continuous.comp continuous_projIcc).inner
      (Bop.continuous.comp (w.continuous.comp continuous_projIcc))).continuousOn
  have hE_nn : ∀ τ ∈ Icc se 0, 0 ≤ E τ := fun τ _ =>
    le_trans (mul_nonneg hc₀.le (sq_nonneg _)) (hcoerc _).1
  let B_dec : ℝ := (C₀ / √c₀) * M_ext
  have hBdec_nn : 0 ≤ B_dec := by positivity
  have hBop_le : ∀ V, ‖Bop V‖ ≤ C₀ * ‖V‖ :=
    bandCoercOpH_opNorm_le hS (K := K) hC₀ hN hlamf fun V => ⟨le_trans (by positivity) (hcoerc V).1, (hcoerc V).2⟩
  have hineq : ∀ s₁ ∈ Icc se 0, ∀ s₂ ∈ Icc se 0, s₁ ≤ s₂ →
      E s₂ - E s₁ ≤ ∫ τ in s₁..s₂, (-h * E τ + 2 * B_dec * √(E τ)) := by
    intro s₁ hs₁ s₂ hs₂ hle
    have hE_eq : E s₂ - E s₁ = 2 * ∫ τ in s₁..s₂, ⟪w' τ, Bop (w (Set.projIcc se 0 hse τ))⟫ := by
      have he := hilbert_mild_energy_eq hse Bop (bandCoercOpH_symm hS (K := K) hN hlamf)
        w w' Cw' (by positivity) hw'_m hw'_bd hw_mild (s₁ := ⟨s₁, hs₁⟩) (s₂ := ⟨s₂, hs₂⟩) hle
      simpa [E, Set.projIcc_of_mem hse hs₁, Set.projIcc_of_mem hse hs₂] using he
    rw [hE_eq, ← intervalIntegral.integral_const_mul]
    have hsub : Icc s₁ s₂ ⊆ Icc se 0 := Icc_subset_Icc hs₁.1 hs₂.2
    have hi_lhs : IntervalIntegrable (fun τ => 2 * ⟪w' τ, Bop (w (Set.projIcc se 0 hse τ))⟫) volume s₁ s₂ := by
      have hm1 : AEStronglyMeasurable (fun τ => ⟪w' τ, Bop (w (Set.projIcc se 0 hse τ))⟫)
          (volume.restrict (Icc s₁ s₂)) :=
        (hw'_m.mono_set hsub).inner
          (Bop.continuous.comp (w.continuous.comp continuous_projIcc)).aestronglyMeasurable
      have hm : AEStronglyMeasurable (fun τ => 2 * ⟪w' τ, Bop (w (Set.projIcc se 0 hse τ))⟫)
          (volume.restrict (Icc s₁ s₂)) := hm1.const_mul 2
      have ho : IntegrableOn (fun τ => 2 * ⟪w' τ, Bop (w (Set.projIcc se 0 hse τ))⟫) (Icc s₁ s₂) volume := by
        refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := 2 * (Cw' * (C₀ * max Mw 0)))).mono' hm ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
        refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) two_pos.le
        exact mul_le_mul (hw'_bd τ (hsub hτ))
          ((hBop_le _).trans (mul_le_mul_of_nonneg_left ((hMw τ (hsub hτ)).trans (le_max_left _ _)) hC₀.le))
          (norm_nonneg _) (by positivity)
      exact (ho.mono_set (by rw [uIcc_of_le hle])).intervalIntegrable
    have hi_rhs : IntervalIntegrable (fun τ => -h * E τ + 2 * B_dec * √(E τ)) volume s₁ s₂ :=
      (((hE_cont.mono hsub).const_mul (-h)).add
        (((hE_cont.mono hsub).sqrt).const_mul (2 * B_dec))).intervalIntegrable_of_Icc hle
    refine intervalIntegral.integral_mono_on hle hi_lhs hi_rhs fun τ hτ => ?_
    have hτ0 : τ ∈ Icc se 0 := hsub hτ
    set u := w (Set.projIcc se 0 hse τ)
    set U := W_H (Set.projIcc se 0 hse τ)
    set eτ := exp (-h * (τ - se))
    have heτ_pos : 0 < eτ := exp_pos _
    have hu_eq : u = eτ • U := by
      dsimp only [u, w, ContinuousMap.coe_mk, eτ, U]
      rw [show (Set.projIcc se 0 hse τ : ℝ) = τ by simp [Set.projIcc_of_mem hse hτ0]]
    have hexp : ⟪w' τ, Bop u⟫ =
        -h * E τ + eτ ^ 2 * ⟪G_self τ, Bop U⟫ + eτ * ⟪G_ext τ, Bop u⟫ := by
      dsimp only [w', W', E]
      rw [inner_add_left, inner_smul_left, inner_smul_left, inner_add_left, inner_add_left]
      simp only [conj_trivial]
      have hflat0 : ⟪Fop U, Bop u⟫ = 0 := by
        rw [hu_eq, map_smul, inner_smul_right, bandCoercOpH_flat_zero hS (K := K) hN hlamf U, mul_zero]
      rw [hflat0, zero_add]
      have hself_eq : ⟪G_self τ, Bop u⟫ = eτ * ⟪G_self τ, Bop U⟫ := by
        rw [hu_eq, map_smul, inner_smul_right]
      rw [hself_eq]; ring
    have hu_sq : c₀ * ‖u‖ ^ 2 ≤ E τ := (hcoerc u).1
    have hu_norm : ‖u‖ ≤ √(E τ) / √c₀ := by
      rw [le_div_iff₀ (Real.sqrt_pos.2 hc₀)]
      have hsq : (‖u‖ * √c₀) ^ 2 ≤ (√(E τ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hc₀.le, Real.sq_sqrt (hE_nn τ hτ0)]; linarith
      exact (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).1 hsq
    have hself_bd : 2 * (eτ ^ 2 * ⟪G_self τ, Bop U⟫) ≤ h * E τ := by
      have h1 : ⟪G_self τ, Bop U⟫ ≤ γ * ‖U‖ ^ 2 := (le_abs_self _).trans (hself τ hτ0)
      have h2 : eτ ^ 2 * ‖U‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [hu_eq, norm_smul, Real.norm_eq_abs, abs_of_pos heτ_pos, mul_pow]
      have h3 : 2 * γ * ‖u‖ ^ 2 ≤ h * E τ := by
        have hγc : 2 * γ ≤ h * c₀ := (div_le_iff₀ hc₀).1 hγ_small
        calc 2 * γ * ‖u‖ ^ 2 ≤ (h * c₀) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hγc (sq_nonneg _)
          _ = h * (c₀ * ‖u‖ ^ 2) := by ring
          _ ≤ h * E τ := mul_le_mul_of_nonneg_left hu_sq hh.le
      calc 2 * (eτ ^ 2 * ⟪G_self τ, Bop U⟫) ≤ 2 * (eτ ^ 2 * (γ * ‖U‖ ^ 2)) := by gcongr
        _ = 2 * γ * (eτ ^ 2 * ‖U‖ ^ 2) := by ring
        _ = 2 * γ * ‖u‖ ^ 2 := by rw [h2]
        _ ≤ h * E τ := h3
    have hext_bd : eτ * ⟪G_ext τ, Bop u⟫ ≤ B_dec * √(E τ) := by
      have h1 : eτ * ‖G_ext τ‖ ≤ M_ext := by
        calc eτ * ‖G_ext τ‖ ≤ eτ * (M_ext * exp (h * (τ - se))) :=
              mul_le_mul_of_nonneg_left (hext τ hτ0) heτ_pos.le
          _ = M_ext * (exp (-h * (τ - se)) * exp (h * (τ - se))) := by dsimp only [eτ]; ring
          _ = M_ext := by rw [← exp_add, show -h * (τ - se) + h * (τ - se) = 0 by ring, exp_zero, mul_one]
      calc eτ * ⟪G_ext τ, Bop u⟫ ≤ eτ * (‖G_ext τ‖ * ‖Bop u‖) :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm _ _)) heτ_pos.le
        _ = (eτ * ‖G_ext τ‖) * ‖Bop u‖ := by ring
        _ ≤ M_ext * (C₀ * (√(E τ) / √c₀)) :=
            mul_le_mul h1 ((hBop_le u).trans (mul_le_mul_of_nonneg_left hu_norm hC₀.le)) (norm_nonneg _) hMext
        _ = B_dec * √(E τ) := by dsimp only [B_dec]; ring
    rw [hexp]; linarith
  have hdec := mild_energy_decay_bound hse hh hBdec_nn hE_cont hE_nn hineq
  intro s
  have h1 := hdec s s.2
  have hs_proj : Set.projIcc se 0 hse s = s := Set.projIcc_of_mem hse s.2
  have hse_proj : Set.projIcc se 0 hse se = ⟨se, left_mem_Icc.mpr hse⟩ := Set.projIcc_of_mem hse (left_mem_Icc.mpr hse)
  have hlo_s : √c₀ * (exp (-h * ((s : ℝ) - se)) * ‖W_H s‖) ≤ √(E s) := by
    have hsq : (√c₀ * (exp (-h * ((s : ℝ) - se)) * ‖W_H s‖)) ^ 2 ≤ E s := by
      dsimp only [E]; rw [hs_proj]
      have hw_norm : ‖w s‖ = exp (-h * ((s : ℝ) - se)) * ‖W_H s‖ := by
        dsimp only [w, ContinuousMap.coe_mk]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      rw [mul_pow, Real.sq_sqrt hc₀.le, ← hw_norm]; exact (hcoerc (w s)).1
    exact (Real.le_sqrt (by positivity) (hE_nn s s.2)).2 hsq
  have hhi_se : √(E se) ≤ √C₀ * ‖W_H ⟨se, left_mem_Icc.mpr hse⟩‖ := by
    have hsq : E se ≤ (√C₀ * ‖W_H ⟨se, left_mem_Icc.mpr hse⟩‖) ^ 2 := by
      dsimp only [E]; rw [hse_proj]
      have hw0 : w ⟨se, left_mem_Icc.mpr hse⟩ = W_H ⟨se, left_mem_Icc.mpr hse⟩ := by
        dsimp only [w, ContinuousMap.coe_mk]; simp
      rw [hw0, mul_pow, Real.sq_sqrt hC₀.le]; exact (hcoerc _).2
    exact (Real.sqrt_le_iff).2 ⟨by positivity, hsq⟩
  have hcomb : √c₀ * (exp (-h * ((s : ℝ) - se)) * ‖W_H s‖) ≤
      √C₀ * ‖W_H ⟨se, left_mem_Icc.mpr hse⟩‖ + (2 / h) * B_dec := (hlo_s.trans h1).trans (by linarith)
  have hdiv := (le_div_iff₀' (Real.sqrt_pos.2 hc₀)).2 hcomb
  refine hdiv.trans (le_of_eq ?_)
  dsimp only [B_dec]
  have hsqrt_div : √C₀ / √c₀ = √(C₀ / c₀) := (Real.sqrt_div hC₀.le c₀).symm
  have hsqrt_sq : √c₀ * √c₀ = c₀ := Real.mul_self_sqrt hc₀.le
  have hc0_ne : √c₀ ≠ 0 := (Real.sqrt_pos.2 hc₀).ne'
  rw [add_div, mul_div_right_comm, hsqrt_div]
  congr 1
  field_simp [hh.ne', hc₀.ne', hc0_ne]
  nlinarith [hsqrt_sq]

end CoerciveHigh

/-! ### Part 2: `ProjEq` ↔ `growCoordCLM`, `liftZGal` ↔ `ranP`, Band `T`/`O` mild representation, and Mode-`0` bound -/

section BandRepresentations

/-- Exact bridge between `L2Eplus` inner product with `evenPartCLM` / `oddPartCLM` and `Shear.pairP` / `Shear.pairQ`. -/
lemma crit_inner_even_odd_eq_pair {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {κ z : ℝ} {qk Pk : ℝ → ℝ} (hcr : S.IsCritical κ 0 z qk Pk)
    {r : ℕ} (hr : 1 ≤ r) (u : H1D S.P.lo S.P.hi r) :
    let w := wtdH1DCLM hS.strip r u
    let f := H1D.derivRep S.P.lo S.P.hi r u 0
    ⟪critP hcr, evenPartCLM hS.strip.lo_pos hS.strip.lo_lt_hi.le w⟫ = S.pairP Pk f ∧
    ⟪critQ hcr, oddPartCLM hS.strip.lo_pos hS.strip.lo_lt_hi.le w⟫ = S.pairQ qk f := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hle := hlt.le
  intro w f
  have hE_split : ∀ g : ℝ → ℝ, IntegrableOn g S.P.E volume →
      (∫ y in S.P.E, g y) = ∫ y in Icc S.P.lo S.P.hi, (g y + g (-y)) := fun g hg => by
    have hE : S.P.E = Icc (-S.P.hi) (-S.P.lo) ∪ Icc S.P.lo S.P.hi := profile_E_eq_union hP
    have hdisj : Disjoint (Icc (-S.P.hi) (-S.P.lo)) (Icc S.P.lo S.P.hi) :=
      Set.disjoint_left.2 fun y h1 h2 => by linarith [h1.2, h2.1, hlo]
    rw [hE] at hg ⊢
    have h1 : IntegrableOn g (Icc (-S.P.hi) (-S.P.lo)) volume := hg.mono_set subset_union_left
    have h2 : IntegrableOn g (Icc S.P.lo S.P.hi) volume := hg.mono_set subset_union_right
    rw [setIntegral_union hdisj measurableSet_Icc h1 h2, setIntegral_neg_Icc g, add_comm,
      integral_add h2 (integrableOn_neg_Icc h1)]
  have hf_c : ContinuousOn f S.P.E := H1D_derivRep_continuousOn hlo hlt r hr u
  have hw_ae := wtdH1DCLM_coeFn hP r u
  have hE_pos : Icc S.P.lo S.P.hi ⊆ S.P.E := fun y hy => by rw [profile_E_eq_union hP]; exact Or.inr hy
  have hE_neg : Icc (-S.P.hi) (-S.P.lo) ⊆ S.P.E := fun y hy => by rw [profile_E_eq_union hP]; exact Or.inl hy
  have hw_pos : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
      (w : ℝ → ℝ) y = S.P.φ y * f y := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hE_pos hw_ae,
      ae_restrict_mem measurableSet_Icc] with y hy hyI
    rw [hy, Real.sign_of_pos (lt_of_lt_of_le hlo hyI.1), one_mul]
  have hw_neg : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
      (w : ℝ → ℝ) (-y) = -(S.P.φ y * f (-y)) := by
    filter_upwards [measurePreserving_neg_Icc_pos.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset hE_neg hw_ae),
      ae_restrict_mem measurableSet_Icc] with y hy hyI
    rw [hy, Real.sign_of_neg (by linarith [hlo, hyI.1]), hP.φ_even y]; ring
  constructor
  · rw [L2Eplus_inner_eq_ip hS]; unfold Shear.ip Shear.pairP
    rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_Icc_eq_integral_Ioo]
    have hP_int : IntegrableOn (fun y => Pk |y| * Real.sign y * S.P.φ y * f y) S.P.E volume := by
      have hP_L2_E : MemLp (fun y => Pk |y|) 2 (volume.restrict S.P.E) := by
        have hpos : MemLp (fun y => Pk |y|) 2 (volume.restrict (Icc S.P.lo S.P.hi)) :=
          hcr.P_L2.ae_eq (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
            rw [abs_of_pos (lt_of_lt_of_le hlo hy.1)])
        have hneg : MemLp (fun y => Pk |y|) 2 (volume.restrict (Icc (-S.P.hi) (-S.P.lo))) :=
          (hcr.P_L2.comp_measurePreserving measurePreserving_neg_Icc_neg).ae_eq (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
            dsimp only [Function.comp_def]; rw [abs_of_neg (by linarith [hlo, hy.2])])
        exact memLp_symE_of_branches hlo hneg hpos
      have hsf_L2 : MemLp (fun y => Real.sign y * S.P.φ y * f y) 2 (volume.restrict S.P.E) :=
        (Lp.memLp w).ae_eq hw_ae
      have hprod := hP_L2_E.integrable_mul hsf_L2
      exact hprod.congr (Eventually.of_forall fun y => by dsimp only [Pi.mul_apply]; ring)
    rw [hE_split _ hP_int]
    change 2 * ∫ y in Icc S.P.lo S.P.hi, _ = _
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, L2Eplus.coeFn_ofL2 hcr.P_L2,
      evenPartCLM_coeFn hlo hle w, hw_pos, hw_neg] with y hy hPy hev hwp hwn
    have hy_pos : 0 < y := lt_of_lt_of_le hlo hy.1
    change 2 * ((L2Eplus.ofL2 hcr.P_L2 : ℝ → ℝ) y * ((evenPartCLM hlo hle w : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) y) = _
    rw [hPy, hev, hwp, hwn, abs_of_pos hy_pos, abs_neg, abs_of_pos hy_pos,
      Real.sign_of_pos hy_pos, Real.sign_of_neg (neg_lt_zero.2 hy_pos), hP.φ_even y]
    ring
  · rw [L2Eplus_inner_eq_ip hS]; unfold Shear.ip Shear.pairQ
    rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_Icc_eq_integral_Ioo]
    have hQ_int : IntegrableOn (fun y => qk |y| * S.P.φ y * f y) S.P.E volume := by
      have hQ_L2_E : MemLp (fun y => qk |y|) 2 (volume.restrict S.P.E) := by
        have hpos : MemLp (fun y => qk |y|) 2 (volume.restrict (Icc S.P.lo S.P.hi)) :=
          hcr.q_L2.ae_eq (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
            rw [abs_of_pos (lt_of_lt_of_le hlo hy.1)])
        have hneg : MemLp (fun y => qk |y|) 2 (volume.restrict (Icc (-S.P.hi) (-S.P.lo))) :=
          (hcr.q_L2.comp_measurePreserving measurePreserving_neg_Icc_neg).ae_eq (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
            dsimp only [Function.comp_def]; rw [abs_of_neg (by linarith [hlo, hy.2])])
        exact memLp_symE_of_branches hlo hneg hpos
      have hφf_L2 : MemLp (fun y => S.P.φ y * f y) 2 (volume.restrict S.P.E) :=
        continuousOn_memLp_symE hlo (hP.φ_smooth.continuous.continuousOn.mul hf_c)
      have hprod := hQ_L2_E.integrable_mul hφf_L2
      exact hprod.congr (Eventually.of_forall fun y => by dsimp only [Pi.mul_apply]; ring)
    rw [hE_split _ hQ_int]
    change 2 * ∫ y in Icc S.P.lo S.P.hi, _ = _
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, L2Eplus.coeFn_ofL2 hcr.q_L2,
      oddPartCLM_coeFn hlo hle w, hw_pos, hw_neg] with y hy hqy hod hwp hwn
    have hy_pos : 0 < y := lt_of_lt_of_le hlo hy.1
    change 2 * ((L2Eplus.ofL2 hcr.q_L2 : ℝ → ℝ) y * ((oddPartCLM hlo hle w : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) y) = _
    rw [hqy, hod, hwp, hwn, abs_of_pos hy_pos, abs_neg, abs_of_pos hy_pos, hP.φ_even y]
    ring

/-- **Exact correspondence between `growCoordCLM` and `(growRe, growIm)`:**
for `U : FullGalH S.P.lo S.P.hi K r` and ANY critical mode `n ∈ B ⊆ Icc 1 K`,
- `growCoordCLM hcr (toPair12 (V n)).1 = -S.growIm κ (fcos N n f) (fsin N n f)`,
- `growCoordCLM hcr (toPair12 (V n)).2 = S.growRe κ (fcos N n f) (fsin N n f)`. -/
theorem growCoordCLM_fullGalToModeVec_eq_growReIm {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N K r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K)
    (U : FullGalH S.P.lo S.P.hi K r) (n : B) {lamf : ℝ} (hlamf : 0 < lamf)
    {z : ℝ} {qk Pk : ℝ → ℝ} (hcr : S.IsCritical (lamf * (n.1 : ℝ) / (N : ℝ)) 0 z qk Pk) :
    let Vn := fullGalToModeVec hS.strip K r B hB U n
    let f := fullGalSynth N K r U
    let κ := lamf * (n.1 : ℝ) / (N : ℝ)
    growCoordCLM hcr (toPair12CLM hS.strip Vn).ofLp.1 = -S.growIm κ (fcos N n.1 f) (fsin N n.1 f) ∧
    growCoordCLM hcr (toPair12CLM hS.strip Vn).ofLp.2 = S.growRe κ (fcos N n.1 f) (fsin N n.1 f) := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hn1 : 1 ≤ n.1 := (Finset.mem_Icc.1 (hB n.2)).1
  have hκ : 0 < lamf * (n.1 : ℝ) / (N : ℝ) := by positivity
  intro Vn f κ
  have hfcs : ∀ y ∈ S.P.E,
      fcos N n.1 f y = H1D.derivRep S.P.lo S.P.hi r (U.2 ⟨n.1, hB n.2⟩).1 0 y ∧
      fsin N n.1 f y = H1D.derivRep S.P.lo S.P.hi r (U.2 ⟨n.1, hB n.2⟩).2 0 y := by
    intro y hy
    have hproj := fullGalProj_fullGalSynth hP (N := N) (K := K) (r := r) hN hr U
    obtain ⟨C_syn, hCsyn, hSyn⟩ := exists_fullGalSynth_hmLe_bound hP (N := N) (K := K) (r := r) hN hr
    obtain ⟨_, _, hExt⟩ := fullGalProj_props hP r hr
    obtain ⟨_, hcs, _, _⟩ := hExt (K := K) hN (mul_nonneg hCsyn.le (norm_nonneg U))
      (fullGalSynth_continuousOn hP hr U) (hSyn U)
    have h1 := hcs ⟨n.1, hB n.2⟩ y hy
    rw [hproj] at h1
    exact ⟨h1.1.symm, h1.2.symm⟩
  have hcr_choice : S.IsCritical κ 0 (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) :=
    S.isCritical_choice κ 0 ⟨z, qk, Pk, hcr⟩
  obtain ⟨hz_eq, hq_ae, hP_ae⟩ := critical_unique hS κ 0 hκ le_rfl hcr hcr_choice
  have hae_abs : ∀ {g₁ g₂ : ℝ → ℝ}, (∀ᵐ y ∂(volume.restrict S.P.Eplus), g₁ y = g₂ y) →
      ∀ᵐ y ∂(volume.restrict S.P.E), g₁ |y| = g₂ |y| := fun {g₁ g₂} h => by
    have hE : S.P.E = Icc (-S.P.hi) (-S.P.lo) ∪ Icc S.P.lo S.P.hi := profile_E_eq_union hP
    rw [hE, Measure.restrict_union (Set.disjoint_left.2 fun y h1 h2 => by linarith [h1.2, h2.1, hlo]) measurableSet_Icc]
    refine ae_add_measure_iff.2 ⟨?_, ?_⟩
    · filter_upwards [measurePreserving_neg_Icc_neg.quasiMeasurePreserving.ae h,
        ae_restrict_mem measurableSet_Icc] with y hy hyI
      rw [abs_of_neg (by linarith [hlo, hyI.2])]; exact hy
    · filter_upwards [h, ae_restrict_mem measurableSet_Icc] with y hy hyI
      rw [abs_of_pos (lt_of_lt_of_le hlo hyI.1)]; exact hy
  have hP_aeE := hae_abs hP_ae
  have hq_aeE := hae_abs hq_ae
  have hpair_congr_P1 : S.pairP Pk (H1D.derivRep S.P.lo S.P.hi r (U.2 ⟨n.1, hB n.2⟩).1 0) =
      S.pairP (S.pOf κ 0) (fcos N n.1 f) := by
    unfold Shear.pairP
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_symE hlo), hP_aeE] with y hy hPy
    rw [hPy, (hfcs y hy).1]
  have hpair_congr_P2 : S.pairP Pk (H1D.derivRep S.P.lo S.P.hi r (U.2 ⟨n.1, hB n.2⟩).2 0) =
      S.pairP (S.pOf κ 0) (fsin N n.1 f) := by
    unfold Shear.pairP
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_symE hlo), hP_aeE] with y hy hPy
    rw [hPy, (hfcs y hy).2]
  have hpair_congr_Q1 : S.pairQ qk (H1D.derivRep S.P.lo S.P.hi r (U.2 ⟨n.1, hB n.2⟩).1 0) =
      S.pairQ (S.qOf κ 0) (fcos N n.1 f) := by
    unfold Shear.pairQ
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_symE hlo), hq_aeE] with y hy hqy
    rw [hqy, (hfcs y hy).1]
  have hpair_congr_Q2 : S.pairQ qk (H1D.derivRep S.P.lo S.P.hi r (U.2 ⟨n.1, hB n.2⟩).2 0) =
      S.pairQ (S.qOf κ 0) (fsin N n.1 f) := by
    unfold Shear.pairQ
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_symE hlo), hq_aeE] with y hy hqy
    rw [hqy, (hfcs y hy).2]
  have hc1 := crit_inner_even_odd_eq_pair hS hcr hr (U.2 ⟨n.1, hB n.2⟩).1
  have hc2 := crit_inner_even_odd_eq_pair hS hcr hr (U.2 ⟨n.1, hB n.2⟩).2
  constructor
  · change (z / 2) * (⟪critP hcr, evenPartCLM hlo hlt.le (wtdH1DCLM hP r (U.2 ⟨n.1, hB n.2⟩).2)⟫ +
        ⟪critQ hcr, oddPartCLM hlo hlt.le (wtdH1DCLM hP r (U.2 ⟨n.1, hB n.2⟩).1)⟫) = _
    rw [hc2.1, hc1.2, hpair_congr_P2, hpair_congr_Q1, hz_eq]
    unfold Shear.growIm; ring
  · change (z / 2) * (⟪critP hcr, evenPartCLM hlo hlt.le (wtdH1DCLM hP r (U.2 ⟨n.1, hB n.2⟩).1)⟫ +
        ⟪critQ hcr, -(oddPartCLM hlo hlt.le (wtdH1DCLM hP r (U.2 ⟨n.1, hB n.2⟩).2))⟫) = _
    rw [inner_neg_right, hc1.1, hc2.2, hpair_congr_P1, hpair_congr_Q2, hz_eq]
    unfold Shear.growRe; ring

/-- Exact `toPair12CLM` computation for `liftZ` modes: if `U : FullGalH` has
`fullGalSynth N K r U = liftZ S lamf N Ap α β` on `S.P.E`, then for every `n ∈ B ⊆ Icc 1 K`:
- if `n ∈ Ap` (with `hcr : S.IsCritical κ 0 z qk Pk`), then
  `(toPair12 (V n)).1 = (-β n) • critVecPlus hcr` and `(toPair12 (V n)).2 = (α n) • critVecPlus hcr`
  (hence BOTH lie in `Ran(projPlusCLM hcr)`!),
- if `n ∉ Ap`, then `V n = 0`! -/
theorem liftZ_fullGalToModeVec_projPlus {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {lv : Level} {lamf : ℝ} {N K r : ℕ} {Ap B : Finset ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (hlamf : 0 < lamf) (hB : B ⊆ Finset.Icc 1 K)
    (hAp : ApStrict S lv lamf N Ap)
    (α β : ℕ → ℝ) (U : FullGalH S.P.lo S.P.hi K r)
    (hU_eq : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → fullGalSynth N K r U p = liftZ S lamf N Ap α β p) :
    let V := fullGalToModeVec hS.strip K r B hB U
    (∀ n : B, n.1 ∉ Ap → V n = 0) ∧
    (∀ (n : B) (_hn : n.1 ∈ Ap) {z : ℝ} {qk Pk : ℝ → ℝ}
      (hcr : S.IsCritical (lamf * (n.1 : ℝ) / (N : ℝ)) 0 z qk Pk),
      (toPair12CLM hS.strip (V n)).ofLp.1 = (-β n.1) • critVecPlus hcr ∧
      (toPair12CLM hS.strip (V n)).ofLp.2 = (α n.1) • critVecPlus hcr ∧
      projPlusCLM hcr (toPair12CLM hS.strip (V n)).ofLp.1 = (toPair12CLM hS.strip (V n)).ofLp.1 ∧
      projPlusCLM hcr (toPair12CLM hS.strip (V n)).ofLp.2 = (toPair12CLM hS.strip (V n)).ofLp.2) := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hle := hlt.le
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hpiN : (0 : ℝ) < π * (N : ℝ) := by positivity
  intro V
  -- Extract exact pointwise cosine/sine modes of `U` by orthogonality of `liftZ`:
  have hfcs_U : ∀ n : B, ∀ y ∈ S.P.E,
      H1D.derivRep S.P.lo S.P.hi r (U.2 ⟨n.1, hB n.2⟩).1 0 y = fcos N n.1 (liftZ S lamf N Ap α β) y ∧
      H1D.derivRep S.P.lo S.P.hi r (U.2 ⟨n.1, hB n.2⟩).2 0 y = fsin N n.1 (liftZ S lamf N Ap α β) y := by
    intro n y hy
    have hproj := fullGalProj_fullGalSynth hP (N := N) (K := K) (r := r) hN hr U
    obtain ⟨C_syn, hCsyn, hSyn⟩ := exists_fullGalSynth_hmLe_bound hP (N := N) (K := K) (r := r) hN hr
    obtain ⟨_, _, hExt⟩ := fullGalProj_props hP r hr
    obtain ⟨_, hcs, _, _⟩ := hExt (K := K) hN (mul_nonneg hCsyn.le (norm_nonneg U))
      (fullGalSynth_continuousOn hP hr U) (hSyn U)
    have h1 := hcs ⟨n.1, hB n.2⟩ y hy
    rw [hproj] at h1
    constructor
    · rw [h1.1]; unfold fModeCosRaw fcos; congr 1
      exact intervalIntegral.integral_congr fun x _ => by rw [hU_eq (x, y) hy]
    · rw [h1.2]; unfold fModeSinRaw fsin; congr 1
      exact intervalIntegral.integral_congr fun x _ => by rw [hU_eq (x, y) hy]
  -- Evaluate `fcos N n (liftZ ...)` and `fsin N n (liftZ ...)` explicitly by trig orthogonality:
  have hlift_modes : ∀ n : B, ∀ y ∈ S.P.E,
      fcos N n.1 (liftZ S lamf N Ap α β) y =
        (if n.1 ∈ Ap then
          (S.zOf (lamf * n.1 / N) 0)⁻¹ *
            (α n.1 * waveFre S (lamf * n.1 / N) (S.zOf (lamf * n.1 / N) 0) (S.qOf (lamf * n.1 / N) 0)
              (S.pOf (lamf * n.1 / N) 0) y -
             β n.1 * waveFim S (lamf * n.1 / N) (S.zOf (lamf * n.1 / N) 0) (S.qOf (lamf * n.1 / N) 0)
              (S.pOf (lamf * n.1 / N) 0) y)
        else 0) ∧
      fsin N n.1 (liftZ S lamf N Ap α β) y =
        (if n.1 ∈ Ap then
          -(S.zOf (lamf * n.1 / N) 0)⁻¹ *
            (β n.1 * waveFre S (lamf * n.1 / N) (S.zOf (lamf * n.1 / N) 0) (S.qOf (lamf * n.1 / N) 0)
              (S.pOf (lamf * n.1 / N) 0) y +
             α n.1 * waveFim S (lamf * n.1 / N) (S.zOf (lamf * n.1 / N) 0) (S.qOf (lamf * n.1 / N) 0)
              (S.pOf (lamf * n.1 / N) 0) y)
        else 0) := by
    intro n y _
    have hn1 : 1 ≤ n.1 := (Finset.mem_Icc.1 (hB n.2)).1
    have hsum_ii : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℝ),
        (∀ m ∈ s, IntervalIntegrable (f m) volume 0 (2 * π * (N : ℝ))) →
        IntervalIntegrable (fun x => ∑ m ∈ s, f m x) volume 0 (2 * π * (N : ℝ)) ∧
        (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), ∑ m ∈ s, f m x) =
          ∑ m ∈ s, ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), f m x := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s' ha ih =>
        have hfa := hf a (Finset.mem_insert_self a s')
        have ih' := ih (fun m hm => hf m (Finset.mem_insert_of_mem hm))
        simp only [Finset.sum_insert ha]
        exact ⟨hfa.add ih'.1, by rw [intervalIntegral.integral_add hfa ih'.1, ih'.2]⟩
    constructor
    · unfold fcos liftZ
      have heq : (fun x => (∑ m ∈ Ap, (S.zOf (lamf * ↑m / ↑N) 0)⁻¹ *
          ((α m * waveFre S (lamf * ↑m / ↑N) (S.zOf (lamf * ↑m / ↑N) 0) (S.qOf (lamf * ↑m / ↑N) 0)
              (S.pOf (lamf * ↑m / ↑N) 0) y -
            β m * waveFim S (lamf * ↑m / ↑N) (S.zOf (lamf * ↑m / ↑N) 0) (S.qOf (lamf * ↑m / ↑N) 0)
              (S.pOf (lamf * ↑m / ↑N) 0) y) * cos (↑m * x / ↑N) -
           (β m * waveFre S (lamf * ↑m / ↑N) (S.zOf (lamf * ↑m / ↑N) 0) (S.qOf (lamf * ↑m / ↑N) 0)
              (S.pOf (lamf * ↑m / ↑N) 0) y +
            α m * waveFim S (lamf * ↑m / ↑N) (S.zOf (lamf * ↑m / ↑N) 0) (S.qOf (lamf * ↑m / ↑N) 0)
              (S.pOf (lamf * ↑m / ↑N) 0) y) * sin (↑m * x / ↑N))) * cos (↑n.1 * x / ↑N)) =
          fun x => ∑ m ∈ Ap,
            (((S.zOf (lamf * ↑m / ↑N) 0)⁻¹ *
              (α m * waveFre S (lamf * ↑m / ↑N) (S.zOf (lamf * ↑m / ↑N) 0) (S.qOf (lamf * ↑m / ↑N) 0)
                  (S.pOf (lamf * ↑m / ↑N) 0) y -
                β m * waveFim S (lamf * ↑m / ↑N) (S.zOf (lamf * ↑m / ↑N) 0) (S.qOf (lamf * ↑m / ↑N) 0)
                  (S.pOf (lamf * ↑m / ↑N) 0) y)) * (cos (↑m * x / ↑N) * cos (↑n.1 * x / ↑N)) -
             ((S.zOf (lamf * ↑m / ↑N) 0)⁻¹ *
              (β m * waveFre S (lamf * ↑m / ↑N) (S.zOf (lamf * ↑m / ↑N) 0) (S.qOf (lamf * ↑m / ↑N) 0)
                  (S.pOf (lamf * ↑m / ↑N) 0) y +
                α m * waveFim S (lamf * ↑m / ↑N) (S.zOf (lamf * ↑m / ↑N) 0) (S.qOf (lamf * ↑m / ↑N) 0)
                  (S.pOf (lamf * ↑m / ↑N) 0) y)) * (sin (↑m * x / ↑N) * cos (↑n.1 * x / ↑N))) := by
        funext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
      rw [heq, (hsum_ii Ap _ (fun m _ => ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _))).2]
      have hterm : ∀ m ∈ Ap,
          (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)),
            (((S.zOf (lamf * ↑m / ↑N) 0)⁻¹ *
              (α m * waveFre S (lamf * ↑m / ↑N) (S.zOf (lamf * ↑m / ↑N) 0) (S.qOf (lamf * ↑m / ↑N) 0)
                  (S.pOf (lamf * ↑m / ↑N) 0) y -
                β m * waveFim S (lamf * ↑m / ↑N) (S.zOf (lamf * ↑m / ↑N) 0) (S.qOf (lamf * ↑m / ↑N) 0)
                  (S.pOf (lamf * ↑m / ↑N) 0) y)) * (cos (↑m * x / ↑N) * cos (↑n.1 * x / ↑N)) -
             ((S.zOf (lamf * ↑m / ↑N) 0)⁻¹ *
              (β m * waveFre S (lamf * ↑m / ↑N) (S.zOf (lamf * ↑m / ↑N) 0) (S.qOf (lamf * ↑m / ↑N) 0)
                  (S.pOf (lamf * ↑m / ↑N) 0) y +
                α m * waveFim S (lamf * ↑m / ↑N) (S.zOf (lamf * ↑m / ↑N) 0) (S.qOf (lamf * ↑m / ↑N) 0)
                  (S.pOf (lamf * ↑m / ↑N) 0) y)) * (sin (↑m * x / ↑N) * cos (↑n.1 * x / ↑N)))) =
          if m = n.1 then (π * (N : ℝ)) * ((S.zOf (lamf * ↑n.1 / ↑N) 0)⁻¹ *
            (α n.1 * waveFre S (lamf * ↑n.1 / ↑N) (S.zOf (lamf * ↑n.1 / ↑N) 0) (S.qOf (lamf * ↑n.1 / ↑N) 0)
                (S.pOf (lamf * ↑n.1 / ↑N) 0) y -
              β n.1 * waveFim S (lamf * ↑n.1 / ↑N) (S.zOf (lamf * ↑n.1 / ↑N) 0) (S.qOf (lamf * ↑n.1 / ↑N) 0)
                (S.pOf (lamf * ↑n.1 / ↑N) 0) y)) else 0 := fun m hm => by
        have hm1 : 1 ≤ m := ((hAp m).1 hm).1
        rw [intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_cos_mul_cos N hN m n.1 hm1 hn1,
          show (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), sin (↑m * x / ↑N) * cos (↑n.1 * x / ↑N)) =
            ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), cos (↑n.1 * x / ↑N) * sin (↑m * x / ↑N) from
            intervalIntegral.integral_congr fun _ _ => mul_comm _ _,
          integral_cos_mul_sin N hN n.1 m]
        split_ifs with hmn
        · subst hmn; ring
        · ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Ap n.1]
      split_ifs with hmem
      · field_simp [hpiN.ne']
      · simp
    · unfold fsin liftZ
      have heq : (fun x => (∑ m ∈ Ap, (S.zOf (lamf * ↑m / ↑N) 0)⁻¹ *
          ((α m * waveFre S (lamf * ↑m / ↑N) (S.zOf (lamf * ↑m / ↑N) 0) (S.qOf (lamf * ↑m / ↑N) 0)
              (S.pOf (lamf * ↑m / ↑N) 0) y -
            β m * waveFim S (lamf * ↑m / ↑N) (S.zOf (lamf * ↑m / ↑N) 0) (S.qOf (lamf * ↑m / ↑N) 0)
              (S.pOf (lamf * ↑m / ↑N) 0) y) * cos (↑m * x / ↑N) -
           (β m * waveFre S (lamf * ↑m / ↑N) (S.zOf (lamf * ↑m / ↑N) 0) (S.qOf (lamf * ↑m / ↑N) 0)
              (S.pOf (lamf * ↑m / ↑N) 0) y +
            α m * waveFim S (lamf * ↑m / ↑N) (S.zOf (lamf * ↑m / ↑N) 0) (S.qOf (lamf * ↑m / ↑N) 0)
              (S.pOf (lamf * ↑m / ↑N) 0) y) * sin (↑m * x / ↑N))) * sin (↑n.1 * x / ↑N)) =
          fun x => ∑ m ∈ Ap,
            (((S.zOf (lamf * ↑m / ↑N) 0)⁻¹ *
              (α m * waveFre S (lamf * ↑m / ↑N) (S.zOf (lamf * ↑m / ↑N) 0) (S.qOf (lamf * ↑m / ↑N) 0)
                  (S.pOf (lamf * ↑m / ↑N) 0) y -
                β m * waveFim S (lamf * ↑m / ↑N) (S.zOf (lamf * ↑m / ↑N) 0) (S.qOf (lamf * ↑m / ↑N) 0)
                  (S.pOf (lamf * ↑m / ↑N) 0) y)) * (cos (↑m * x / ↑N) * sin (↑n.1 * x / ↑N)) -
             ((S.zOf (lamf * ↑m / ↑N) 0)⁻¹ *
              (β m * waveFre S (lamf * ↑m / ↑N) (S.zOf (lamf * ↑m / ↑N) 0) (S.qOf (lamf * ↑m / ↑N) 0)
                  (S.pOf (lamf * ↑m / ↑N) 0) y +
                α m * waveFim S (lamf * ↑m / ↑N) (S.zOf (lamf * ↑m / ↑N) 0) (S.qOf (lamf * ↑m / ↑N) 0)
                  (S.pOf (lamf * ↑m / ↑N) 0) y)) * (sin (↑m * x / ↑N) * sin (↑n.1 * x / ↑N))) := by
        funext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
      rw [heq, (hsum_ii Ap _ (fun m _ => ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _))).2]
      have hterm : ∀ m ∈ Ap,
          (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)),
            (((S.zOf (lamf * ↑m / ↑N) 0)⁻¹ *
              (α m * waveFre S (lamf * ↑m / ↑N) (S.zOf (lamf * ↑m / ↑N) 0) (S.qOf (lamf * ↑m / ↑N) 0)
                  (S.pOf (lamf * ↑m / ↑N) 0) y -
                β m * waveFim S (lamf * ↑m / ↑N) (S.zOf (lamf * ↑m / ↑N) 0) (S.qOf (lamf * ↑m / ↑N) 0)
                  (S.pOf (lamf * ↑m / ↑N) 0) y)) * (cos (↑m * x / ↑N) * sin (↑n.1 * x / ↑N)) -
             ((S.zOf (lamf * ↑m / ↑N) 0)⁻¹ *
              (β m * waveFre S (lamf * ↑m / ↑N) (S.zOf (lamf * ↑m / ↑N) 0) (S.qOf (lamf * ↑m / ↑N) 0)
                  (S.pOf (lamf * ↑m / ↑N) 0) y +
                α m * waveFim S (lamf * ↑m / ↑N) (S.zOf (lamf * ↑m / ↑N) 0) (S.qOf (lamf * ↑m / ↑N) 0)
                  (S.pOf (lamf * ↑m / ↑N) 0) y)) * (sin (↑m * x / ↑N) * sin (↑n.1 * x / ↑N)))) =
          if m = n.1 then -(π * (N : ℝ)) * ((S.zOf (lamf * ↑n.1 / ↑N) 0)⁻¹ *
            (β n.1 * waveFre S (lamf * ↑n.1 / ↑N) (S.zOf (lamf * ↑n.1 / ↑N) 0) (S.qOf (lamf * ↑n.1 / ↑N) 0)
                (S.pOf (lamf * ↑n.1 / ↑N) 0) y +
              α n.1 * waveFim S (lamf * ↑n.1 / ↑N) (S.zOf (lamf * ↑n.1 / ↑N) 0) (S.qOf (lamf * ↑n.1 / ↑N) 0)
                (S.pOf (lamf * ↑n.1 / ↑N) 0) y)) else 0 := fun m hm => by
        have hm1 : 1 ≤ m := ((hAp m).1 hm).1
        rw [intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_cos_mul_sin N hN m n.1,
          integral_sin_mul_sin N hN m n.1 hm1 hn1]
        split_ifs with hmn
        · subst hmn; ring
        · ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Ap n.1]
      split_ifs with hmem
      · field_simp [hpiN.ne']
      · simp
  constructor
  · intro n hn_not
    apply WithLp.ofLp_injective; apply Prod.ext
    · apply Lp.ext
      filter_upwards [ae_restrict_mem (measurableSet_symE hlo),
        wtdH1DCLM_coeFn hP r (U.2 ⟨n.1, hB n.2⟩).1, Lp.coeFn_zero ℝ 2 (volume.restrict (symE S.P.lo S.P.hi))] with y hy h1 h0
      change ((wtdH1DCLM hP r (U.2 ⟨n.1, hB n.2⟩).1 : L2E S.P.lo S.P.hi) : ℝ → ℝ) y =
        ((0 : L2E S.P.lo S.P.hi) : ℝ → ℝ) y
      rw [h1, h0, (hfcs_U n y hy).1, (hlift_modes n y hy).1, ite_eq_right_iff.2 (fun h => absurd h hn_not)]
      simp
    · apply Lp.ext
      filter_upwards [ae_restrict_mem (measurableSet_symE hlo),
        wtdH1DCLM_coeFn hP r (U.2 ⟨n.1, hB n.2⟩).2, Lp.coeFn_zero ℝ 2 (volume.restrict (symE S.P.lo S.P.hi))] with y hy h1 h0
      change ((wtdH1DCLM hP r (U.2 ⟨n.1, hB n.2⟩).2 : L2E S.P.lo S.P.hi) : ℝ → ℝ) y =
        ((0 : L2E S.P.lo S.P.hi) : ℝ → ℝ) y
      rw [h1, h0, (hfcs_U n y hy).2, (hlift_modes n y hy).2, ite_eq_right_iff.2 (fun h => absurd h hn_not)]
      simp
  · intro n hn z qk Pk hcr
    set κ : ℝ := lamf * (n.1 : ℝ) / (N : ℝ)
    have hn1 : 1 ≤ n.1 := ((hAp n.1).1 hn).1
    have hκ : 0 < κ := by positivity
    have hcr_choice : S.IsCritical κ 0 (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) :=
      S.isCritical_choice κ 0 ⟨z, qk, Pk, hcr⟩
    obtain ⟨hz_eq, hq_ae, hP_ae⟩ := critical_unique hS κ 0 hκ le_rfl hcr hcr_choice
    -- Algebraic cancellation on `E₊`: `φ y * waveFre y = z * qk y` and `φ y * waveFim y = z * Pk y` a.e.:
    have hcancel_pos : ∀ᵐ y ∂(volume.restrict S.P.Eplus),
        S.P.φ y * waveFre S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y = (S.zOf κ 0) * qk y ∧
        S.P.φ y * waveFim S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y = (S.zOf κ 0) * Pk y := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hcr_choice.eqD, hcr_choice.eqK, hq_ae, hP_ae]
        with y hy hD hK hqy hPy
      have hy_pos : 0 < y := lt_of_lt_of_le hlo hy.1
      have hU_pos : 0 < S.U y := lt_of_lt_of_le hS.c_pos (hS.U_lower y hy)
      have hUB : |S.UB 0 y| = S.U y := by unfold Shear.UB; rw [zero_mul, add_zero, abs_of_pos hU_pos]
      simp only [Shear.opD, Shear.opK, hUB] at hD hK
      have hGev : S.P.φ y * S.Gev κ (fun t => S.P.φ t * S.qOf κ 0 t) y =
          S.U y * S.qOf κ 0 y + S.zOf κ 0 * S.pOf κ 0 y := by linarith
      have hGod : S.P.φ y * S.God κ (fun t => S.P.φ t * S.pOf κ 0 t) y =
          S.U y * S.pOf κ 0 y - S.zOf κ 0 * S.qOf κ 0 y := by linarith
      have hden : S.U y ^ 2 + S.zOf κ 0 ^ 2 ≠ 0 := by
        have hU2 : 0 < S.U y ^ 2 := sq_pos_of_pos hU_pos
        linarith [sq_nonneg (S.zOf κ 0)]
      unfold waveFre waveFim
      rw [abs_of_pos hy_pos, Real.sign_of_pos hy_pos, one_mul, hqy, hPy]
      constructor
      · have hnum : S.P.φ y * (S.zOf κ 0 * (S.Gev κ (fun t => S.P.φ t * S.qOf κ 0 t) y * S.U y -
              S.zOf κ 0 * S.God κ (fun t => S.P.φ t * S.pOf κ 0 t) y)) =
            S.zOf κ 0 * (S.U y ^ 2 + S.zOf κ 0 ^ 2) * S.qOf κ 0 y := by
          calc _ = S.zOf κ 0 * ((S.P.φ y * S.Gev κ (fun t => S.P.φ t * S.qOf κ 0 t) y) * S.U y -
                    S.zOf κ 0 * (S.P.φ y * S.God κ (fun t => S.P.φ t * S.pOf κ 0 t) y)) := by ring
            _ = S.zOf κ 0 * ((S.U y * S.qOf κ 0 y + S.zOf κ 0 * S.pOf κ 0 y) * S.U y -
                    S.zOf κ 0 * (S.U y * S.pOf κ 0 y - S.zOf κ 0 * S.qOf κ 0 y)) := by rw [hGev, hGod]
            _ = _ := by ring
        rw [← mul_div_assoc, hnum]; field_simp [hden]
      · have hnum : S.P.φ y * (S.zOf κ 0 * (S.God κ (fun t => S.P.φ t * S.pOf κ 0 t) y * S.U y +
              S.zOf κ 0 * S.Gev κ (fun t => S.P.φ t * S.qOf κ 0 t) y)) =
            S.zOf κ 0 * (S.U y ^ 2 + S.zOf κ 0 ^ 2) * S.pOf κ 0 y := by
          calc _ = S.zOf κ 0 * ((S.P.φ y * S.God κ (fun t => S.P.φ t * S.pOf κ 0 t) y) * S.U y +
                    S.zOf κ 0 * (S.P.φ y * S.Gev κ (fun t => S.P.φ t * S.qOf κ 0 t) y)) := by ring
            _ = S.zOf κ 0 * ((S.U y * S.pOf κ 0 y - S.zOf κ 0 * S.qOf κ 0 y) * S.U y +
                    S.zOf κ 0 * (S.U y * S.qOf κ 0 y + S.zOf κ 0 * S.pOf κ 0 y)) := by rw [hGev, hGod]
            _ = _ := by ring
        rw [← mul_div_assoc, hnum]; field_simp [hden]
    -- Parity of `waveFre` (odd in `y`) and `waveFim` (even in `y`):
    have hU_odd : ∀ y, S.U (-y) = -S.U y := fun y => by
      rw [hS.hU]; exact (flat_velocity_deriv S.P hS.strip).2.2 y
    have hwave_neg : ∀ y : ℝ, 0 < y →
        waveFre S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) (-y) =
          -waveFre S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y ∧
        waveFim S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) (-y) =
          waveFim S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y := fun y _ =>
      waveF_parity S hU_odd κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y
    have hz_ne : S.zOf κ 0 ≠ 0 := by rw [← hz_eq]; exact hcr.z_pos.ne'
    have hE_pos : Icc S.P.lo S.P.hi ⊆ S.P.E := fun y hy => by rw [profile_E_eq_union hP]; exact Or.inr hy
    have hE_neg : Icc (-S.P.hi) (-S.P.lo) ⊆ S.P.E := fun y hy => by rw [profile_E_eq_union hP]; exact Or.inl hy
    have hmp_neg : MeasurePreserving Neg.neg (volume.restrict (Icc S.P.lo S.P.hi))
        (volume.restrict (Icc (-S.P.hi) (-S.P.lo))) := measurePreserving_neg_Icc_pos
    -- Compute `w_c(±y)` and `w_s(±y)` a.e. on `E₊`:
    have hwc_pos : ∀ᵐ y ∂(volume.restrict S.P.Eplus),
        ((V n).ofLp.1 : ℝ → ℝ) y = α n.1 * qk y - β n.1 * Pk y := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae_restrict_of_subset hE_pos (wtdH1DCLM_coeFn hP r (U.2 ⟨n.1, hB n.2⟩).1),
        hcancel_pos] with y hy hw hcan
      have hy_pos : 0 < y := lt_of_lt_of_le hlo hy.1
      change ((wtdH1DCLM hP r (U.2 ⟨n.1, hB n.2⟩).1 : L2E S.P.lo S.P.hi) : ℝ → ℝ) y = _
      rw [hw, Real.sign_of_pos hy_pos, one_mul, (hfcs_U n y (hE_pos hy)).1,
        (hlift_modes n y (hE_pos hy)).1, ite_eq_left_iff.2 (fun h => absurd hn h)]
      have h1 : S.P.φ y * ((S.zOf κ 0)⁻¹ * (α n.1 * waveFre S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y -
          β n.1 * waveFim S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y)) =
          (S.zOf κ 0)⁻¹ * (α n.1 * (S.P.φ y * waveFre S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y) -
            β n.1 * (S.P.φ y * waveFim S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y)) := by ring
      rw [h1, hcan.1, hcan.2]; field_simp [hz_ne]
    have hwc_neg : ∀ᵐ y ∂(volume.restrict S.P.Eplus),
        ((V n).ofLp.1 : ℝ → ℝ) (-y) = α n.1 * qk y + β n.1 * Pk y := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        hmp_neg.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset hE_neg (wtdH1DCLM_coeFn hP r (U.2 ⟨n.1, hB n.2⟩).1)),
        hcancel_pos] with y hy hw hcan
      have hy_pos : 0 < y := lt_of_lt_of_le hlo hy.1
      have hny : -y ∈ S.P.E := hE_neg ⟨by linarith [hy.2], by linarith [hy.1]⟩
      change ((wtdH1DCLM hP r (U.2 ⟨n.1, hB n.2⟩).1 : L2E S.P.lo S.P.hi) : ℝ → ℝ) (-y) = _
      rw [hw, Real.sign_of_neg (neg_lt_zero.2 hy_pos), hP.φ_even y, (hfcs_U n (-y) hny).1,
        (hlift_modes n (-y) hny).1, ite_eq_left_iff.2 (fun h => absurd hn h),
        (hwave_neg y hy_pos).1, (hwave_neg y hy_pos).2]
      have h1 : -1 * S.P.φ y * ((S.zOf κ 0)⁻¹ * (α n.1 * -waveFre S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y -
          β n.1 * waveFim S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y)) =
          (S.zOf κ 0)⁻¹ * (α n.1 * (S.P.φ y * waveFre S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y) +
            β n.1 * (S.P.φ y * waveFim S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y)) := by ring
      rw [h1, hcan.1, hcan.2]; field_simp [hz_ne]
    have hws_pos : ∀ᵐ y ∂(volume.restrict S.P.Eplus),
        ((V n).ofLp.2 : ℝ → ℝ) y = -(β n.1 * qk y + α n.1 * Pk y) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae_restrict_of_subset hE_pos (wtdH1DCLM_coeFn hP r (U.2 ⟨n.1, hB n.2⟩).2),
        hcancel_pos] with y hy hw hcan
      have hy_pos : 0 < y := lt_of_lt_of_le hlo hy.1
      change ((wtdH1DCLM hP r (U.2 ⟨n.1, hB n.2⟩).2 : L2E S.P.lo S.P.hi) : ℝ → ℝ) y = _
      rw [hw, Real.sign_of_pos hy_pos, one_mul, (hfcs_U n y (hE_pos hy)).2,
        (hlift_modes n y (hE_pos hy)).2, ite_eq_left_iff.2 (fun h => absurd hn h)]
      have h1 : S.P.φ y * (-(S.zOf κ 0)⁻¹ * (β n.1 * waveFre S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y +
          α n.1 * waveFim S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y)) =
          -(S.zOf κ 0)⁻¹ * (β n.1 * (S.P.φ y * waveFre S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y) +
            α n.1 * (S.P.φ y * waveFim S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y)) := by ring
      rw [h1, hcan.1, hcan.2]; field_simp [hz_ne]
    have hws_neg : ∀ᵐ y ∂(volume.restrict S.P.Eplus),
        ((V n).ofLp.2 : ℝ → ℝ) (-y) = -(β n.1 * qk y - α n.1 * Pk y) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        hmp_neg.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset hE_neg (wtdH1DCLM_coeFn hP r (U.2 ⟨n.1, hB n.2⟩).2)),
        hcancel_pos] with y hy hw hcan
      have hy_pos : 0 < y := lt_of_lt_of_le hlo hy.1
      have hny : -y ∈ S.P.E := hE_neg ⟨by linarith [hy.2], by linarith [hy.1]⟩
      change ((wtdH1DCLM hP r (U.2 ⟨n.1, hB n.2⟩).2 : L2E S.P.lo S.P.hi) : ℝ → ℝ) (-y) = _
      rw [hw, Real.sign_of_neg (neg_lt_zero.2 hy_pos), hP.φ_even y, (hfcs_U n (-y) hny).2,
        (hlift_modes n (-y) hny).2, ite_eq_left_iff.2 (fun h => absurd hn h),
        (hwave_neg y hy_pos).1, (hwave_neg y hy_pos).2]
      have h1 : -1 * S.P.φ y * (-(S.zOf κ 0)⁻¹ * (β n.1 * -waveFre S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y +
          α n.1 * waveFim S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y)) =
          -(S.zOf κ 0)⁻¹ * (β n.1 * (S.P.φ y * waveFre S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y) -
            α n.1 * (S.P.φ y * waveFim S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y)) := by ring
      rw [h1, hcan.1, hcan.2]; field_simp [hz_ne]
    -- Now verify `(toPair12 (V n)).1 = (-β n) • critVecPlus hcr` and `.2 = (α n) • critVecPlus hcr`:
    have hp1 : (toPair12CLM hP (V n)).ofLp.1 = (-β n.1) • critVecPlus hcr := by
      apply WithLp.ofLp_injective; apply Prod.ext
      · apply Lp.ext; apply ae_μEplus_iff.2
        filter_upwards [evenPartCLM_coeFn hlo hle (V n).ofLp.2,
          ae_μEplus_iff.1 (Lp.coeFn_smul (-β n.1) (critQ hcr)),
          L2Eplus.coeFn_ofL2 hcr.q_L2, hws_pos, hws_neg] with y hev hsm hq h1 h2
        change ((evenPartCLM hlo hle (V n).ofLp.2 : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) y = _
        rw [hev, h1, h2]; change _ = ((-β n.1 • critQ hcr : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) y
        rw [hsm, Pi.smul_apply, smul_eq_mul]; dsimp only [critQ]; rw [hq]; ring
      · apply Lp.ext; apply ae_μEplus_iff.2
        filter_upwards [oddPartCLM_coeFn hlo hle (V n).ofLp.1,
          ae_μEplus_iff.1 (Lp.coeFn_smul (-β n.1) (critP hcr)),
          L2Eplus.coeFn_ofL2 hcr.P_L2, hwc_pos, hwc_neg] with y hod hsm hP' h1 h2
        change ((oddPartCLM hlo hle (V n).ofLp.1 : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) y = _
        rw [hod, h1, h2]; change _ = ((-β n.1 • critP hcr : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) y
        rw [hsm, Pi.smul_apply, smul_eq_mul]; dsimp only [critP]; rw [hP']; ring
    have hp2 : (toPair12CLM hP (V n)).ofLp.2 = (α n.1) • critVecPlus hcr := by
      apply WithLp.ofLp_injective; apply Prod.ext
      · apply Lp.ext; apply ae_μEplus_iff.2
        filter_upwards [evenPartCLM_coeFn hlo hle (V n).ofLp.1,
          ae_μEplus_iff.1 (Lp.coeFn_smul (α n.1) (critQ hcr)),
          L2Eplus.coeFn_ofL2 hcr.q_L2, hwc_pos, hwc_neg] with y hev hsm hq h1 h2
        change ((evenPartCLM hlo hle (V n).ofLp.1 : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) y = _
        rw [hev, h1, h2]; change _ = ((α n.1 • critQ hcr : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) y
        rw [hsm, Pi.smul_apply, smul_eq_mul]; dsimp only [critQ]; rw [hq]; ring
      · apply Lp.ext; apply ae_μEplus_iff.2
        filter_upwards [ae_μEplus_iff.1 (Lp.coeFn_neg (oddPartCLM hlo hle (V n).ofLp.2)),
          oddPartCLM_coeFn hlo hle (V n).ofLp.2,
          ae_μEplus_iff.1 (Lp.coeFn_smul (α n.1) (critP hcr)),
          L2Eplus.coeFn_ofL2 hcr.P_L2, hws_pos, hws_neg] with y hneg hod hsm hP' h1 h2
        change ((-(oddPartCLM hlo hle (V n).ofLp.2) : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) y = _
        rw [hneg, Pi.neg_apply, hod, h1, h2]
        change _ = ((α n.1 • critP hcr : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) y
        rw [hsm, Pi.smul_apply, smul_eq_mul]; dsimp only [critP]; rw [hP']; ring
    have hgc_one : growCoordCLM hcr (critVecPlus hcr) = 1 := (proj_identities hS hκ hcr).1
    have hproj_self : projPlusCLM hcr (critVecPlus hcr) = critVecPlus hcr := by
      change growCoordCLM hcr (critVecPlus hcr) • critVecPlus hcr = critVecPlus hcr
      rw [hgc_one, one_smul]
    refine ⟨hp1, hp2, ?_, ?_⟩
    · rw [hp1, map_smul, hproj_self]
    · rw [hp2, map_smul, hproj_self]

/-- **Band mild ODE representation on `B ⊆ Icc 1 K` (`0 ∉ B`):**
if `W : C(Icc se 0, ModeVec S.P B)` solves `W s = (V₀ + V_lift) + ∫_{se}^s (bandFlatOpCLM W + g)`
where `V₀` is orthogonal to `growCoordCLM` on growing modes (`h < σ`), `V_lift` lies in
`Ran(projPlusCLM)` on growing modes and vanishes on non-growing modes, and `growCoordCLM (W 0) = 0`
on growing modes, then for all `s ∈ Icc se 0`:
1. `exp(-h * (s - se)) • W s = bandSolveWeighted ... V₀ gw s`, AND
2. `V_lift = bandSolveAdj ... gw`,
where `gw τ = exp(-h * (τ - se)) • g τ`! -/
theorem band_mild_eq_bandSolveWeighted {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N K : ℕ} (hN : 1 ≤ N) {lamf h se M_g : ℝ} (hlamf : 0 < lamf) (hh : 0 ≤ h) (hse : se ≤ 0)
    (hMg : 0 ≤ M_g) (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K)
    (W : C(Icc se 0, ModeVec S.P B)) (V₀ V_lift : ModeVec S.P B) (g : ℝ → ModeVec S.P B)
    (hg_m : AEStronglyMeasurable g (volume.restrict (Icc se 0)))
    (hg_bd : ∀ τ ∈ Icc se 0, ‖exp (-h * (τ - se)) • g τ‖ ≤ M_g)
    (hmild : ∀ s : Icc se 0, W s = (V₀ + V_lift) + ∫ τ in se..(s : ℝ),
      (bandFlatOpCLM hS hN hlamf B hB (W (Set.projIcc se 0 hse τ)) + g τ))
    (hV₀_orth : ∀ (n : B) {z qk Pk} (hcr : S.IsCritical (lamf * (n.1 : ℝ) / (N : ℝ)) 0 z qk Pk),
      h < S.sigma (lamf * (n.1 : ℝ) / (N : ℝ)) 0 →
      growCoordCLM hcr (toPair12CLM hS.strip (V₀ n)).ofLp.1 = 0 ∧
      growCoordCLM hcr (toPair12CLM hS.strip (V₀ n)).ofLp.2 = 0)
    (hVlift_sub : ∀ (n : B), S.sigma (lamf * (n.1 : ℝ) / (N : ℝ)) 0 ≤ h → V_lift n = 0)
    (hVlift_grow : ∀ (n : B) {z qk Pk} (hcr : S.IsCritical (lamf * (n.1 : ℝ) / (N : ℝ)) 0 z qk Pk),
      h < S.sigma (lamf * (n.1 : ℝ) / (N : ℝ)) 0 →
      projPlusCLM hcr (toPair12CLM hS.strip (V_lift n)).ofLp.1 = (toPair12CLM hS.strip (V_lift n)).ofLp.1 ∧
      projPlusCLM hcr (toPair12CLM hS.strip (V_lift n)).ofLp.2 = (toPair12CLM hS.strip (V_lift n)).ofLp.2)
    (hW0_orth : ∀ (n : B) {z qk Pk} (hcr : S.IsCritical (lamf * (n.1 : ℝ) / (N : ℝ)) 0 z qk Pk),
      h < S.sigma (lamf * (n.1 : ℝ) / (N : ℝ)) 0 →
      growCoordCLM hcr (toPair12CLM hS.strip (W ⟨0, right_mem_Icc.mpr hse⟩ n)).ofLp.1 = 0 ∧
      growCoordCLM hcr (toPair12CLM hS.strip (W ⟨0, right_mem_Icc.mpr hse⟩ n)).ofLp.2 = 0) :
    let gw : ℝ → ModeVec S.P B := fun τ => exp (-h * (τ - se)) • g τ
    (∀ s : Icc se 0,
      exp (-h * ((s : ℝ) - se)) • W s = bandSolveWeighted hS hlamf hN h se B V₀ gw s) ∧
    V_lift = bandSolveAdj hS hlamf hN h se B gw := by
  intro gw
  have hgw_m : AEStronglyMeasurable gw (volume.restrict (Icc se 0)) :=
    (by fun_prop : Continuous fun τ : ℝ => exp (-h * (τ - se))).aestronglyMeasurable.smul hg_m
  have hgw_bd : ∀ᵐ τ ∂(volume.restrict (Icc se 0)), ‖gw τ‖ ≤ M_g := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact hg_bd τ hτ
  -- Coordinatewise via `bandSolveWeighted_coord`, `pairSolveWeighted_props`, and `pairSolveWeighted_unique`!
  have hcoord_eq : ∀ n : B,
      V_lift n = (bandSolveAdj hS hlamf hN h se B gw) n ∧
      ∀ s : Icc se 0, exp (-h * ((s : ℝ) - se)) • W s n = (bandSolveWeighted hS hlamf hN h se B V₀ gw s) n := by
    intro n
    have hn1 : 1 ≤ n.1 := (Finset.mem_Icc.1 (hB n.2)).1
    have hn0 : n.1 ≠ 0 := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
    have hκ : 0 < lamf * (n.1 : ℝ) / (N : ℝ) := by positivity
    let evalN : ModeVec S.P B →L[ℝ] ModeH S.P := PiLp.proj 2 (fun _ : B => ModeH S.P) n
    let proj1 : WithLp 2 (PairH S.P × PairH S.P) →L[ℝ] PairH S.P :=
      LinearMap.mkContinuous { toFun := fun pp => pp.ofLp.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
        fun pp => by
          rw [one_mul]; change ‖pp.ofLp.1‖ ≤ ‖pp‖; have hsq := withLp_prod_norm_sq pp
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖pp.ofLp.2‖])
    let proj2 : WithLp 2 (PairH S.P × PairH S.P) →L[ℝ] PairH S.P :=
      LinearMap.mkContinuous { toFun := fun pp => pp.ofLp.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
        fun pp => by
          rw [one_mul]; change ‖pp.ofLp.2‖ ≤ ‖pp‖; have hsq := withLp_prod_norm_sq pp
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖pp.ofLp.1‖])
    let L1 : ModeVec S.P B →L[ℝ] PairH S.P := proj1.comp ((toPair12CLM hS.strip).comp evalN)
    let L2 : ModeVec S.P B →L[ℝ] PairH S.P := proj2.comp ((toPair12CLM hS.strip).comp evalN)
    -- Apply `pairSolveWeighted_props` + `pairSolveWeighted_unique` to both `L1` and `L2`:
    have hL_solve : ∀ (L : ModeVec S.P B →L[ℝ] PairH S.P),
        (∀ V, L (bandFlatOpCLM hS hN hlamf B hB V) = pairOpW hS hκ (L V)) →
        (∀ {z qk Pk} (hcr : S.IsCritical (lamf * (n.1 : ℝ) / (N : ℝ)) 0 z qk Pk),
          h < S.sigma (lamf * (n.1 : ℝ) / (N : ℝ)) 0 →
          growCoordCLM hcr (L V₀) = 0 ∧
          projPlusCLM hcr (L V_lift) = L V_lift ∧
          growCoordCLM hcr (L (W ⟨0, right_mem_Icc.mpr hse⟩)) = 0) →
        (S.sigma (lamf * (n.1 : ℝ) / (N : ℝ)) 0 ≤ h → L V_lift = 0) →
        (∀ s : Icc se 0,
          L (bandSolveWeighted hS hlamf hN h se B V₀ gw s) =
            pairSolveWeighted hS hκ h se (L V₀) (fun τ => L (gw τ)) s) →
        L (bandSolveAdj hS hlamf hN h se B gw) = pairSolveAdj hS hκ h se (fun τ => L (gw τ)) →
        L V_lift = L (bandSolveAdj hS hlamf hN h se B gw) ∧
        ∀ s : Icc se 0, exp (-h * ((s : ℝ) - se)) • L (W s) =
          L (bandSolveWeighted hS hlamf hN h se B V₀ gw s) := by
      intro L hL_flat hL_grow hL_sub hL_sw hL_sa
      have hLg_m : AEStronglyMeasurable (fun τ => L (gw τ)) (volume.restrict (Icc se 0)) :=
        L.continuous.comp_aestronglyMeasurable hgw_m
      have hLg_bd : ∀ᵐ τ ∂(volume.restrict (Icc se 0)), ‖L (gw τ)‖ ≤ ‖L‖ * M_g := by
        filter_upwards [hgw_bd] with τ hτ
        exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hτ (norm_nonneg L))
      have hprops := pairSolveWeighted_props hS hκ hse (mul_nonneg (norm_nonneg L) hMg)
        (L V₀) (fun τ => L (gw τ)) hLg_m hLg_bd (fun hcr hgt => (hL_grow hcr hgt).1)
      let v : ℝ → PairH S.P := fun s => exp (h * (s - se)) • pairSolveWeighted hS hκ h se (L V₀) (fun τ => L (gw τ)) s
      let a : PairH S.P := pairSolveAdj hS hκ h se (fun τ => L (gw τ))
      let u : ℝ → PairH S.P := fun s => L (W (Set.projIcc se 0 hse s)) - v s
      have hu_cont : ContinuousOn u (Icc se 0) :=
        (L.continuous.comp (W.continuous.comp continuous_projIcc)).continuousOn.sub
          ((by fun_prop : Continuous fun s : ℝ => exp (h * (s - se))).continuousOn.smul hprops.1)
      -- Integrability of `bandFlatOpCLM W + g` on `Icc se 0`:
      have hInt_all : ∀ s : Icc se 0, IntervalIntegrable
          (fun τ => bandFlatOpCLM hS hN hlamf B hB (W (Set.projIcc se 0 hse τ)) + g τ) volume se (s : ℝ) := fun s => by
        obtain ⟨Me, hMe⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc se 0)
          (f := fun τ => exp (h * (τ - se))) (by fun_prop : Continuous fun τ => exp (h * (τ - se))).continuousOn
        have hg_int : IntegrableOn g (Icc se 0) volume := by
          refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := max Me 0 * M_g)).mono' hg_m ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
          have h1 : g τ = exp (h * (τ - se)) • gw τ := by
            dsimp only [gw]; rw [smul_smul, ← exp_add, show h * (τ - se) + -h * (τ - se) = 0 by ring, exp_zero, one_smul]
          rw [h1, norm_smul]
          exact mul_le_mul ((hMe τ hτ).trans (le_max_left _ _)) (hg_bd τ hτ) (norm_nonneg _) (le_max_right _ _)
        have hW_ii : IntervalIntegrable (fun τ => bandFlatOpCLM hS hN hlamf B hB (W (Set.projIcc se 0 hse τ))) volume se (s : ℝ) :=
          ((bandFlatOpCLM hS hN hlamf B hB).continuous.comp (W.continuous.comp continuous_projIcc)).intervalIntegrable _ _
        have hg_ii : IntervalIntegrable g volume se (s : ℝ) :=
          (hg_int.mono_set (by rw [uIcc_of_le s.2.1]; exact Icc_subset_Icc le_rfl s.2.2)).intervalIntegrable
        exact hW_ii.add hg_ii
      have hu_ode : ∀ s ∈ Icc se 0, u s = (L V_lift - a) + ∫ τ in se..s, pairOpW hS hκ (u τ) := by
        intro s hs
        have hLW : L (W ⟨s, hs⟩) = (L V₀ + L V_lift) +
            ∫ τ in se..s, (pairOpW hS hκ (L (W (Set.projIcc se 0 hse τ))) + L (g τ)) := by
          rw [hmild ⟨s, hs⟩, map_add, map_add, ← L.intervalIntegral_comp_comm (hInt_all ⟨s, hs⟩)]
          congr 1; refine intervalIntegral.integral_congr fun τ _ => by rw [map_add, hL_flat]
        have hv_eq : v s = (L V₀ + a) + ∫ τ in se..s, (pairOpW hS hκ (v τ) + exp (h * (τ - se)) • L (gw τ)) :=
          (hprops.2.1 s hs).2
        have hLg_eq : ∀ τ, exp (h * (τ - se)) • L (gw τ) = L (g τ) := fun τ => by
          dsimp only [gw]; rw [map_smul, smul_smul, ← exp_add,
            show h * (τ - se) + -h * (τ - se) = 0 by ring, exp_zero, one_smul]
        have hii1 : IntervalIntegrable (fun τ => pairOpW hS hκ (L (W (Set.projIcc se 0 hse τ))) + L (g τ)) volume se s := by
          have h1 : IntervalIntegrable (fun τ => pairOpW hS hκ (L (W (Set.projIcc se 0 hse τ)))) volume se s :=
            ((pairOpW hS hκ).continuous.comp (L.continuous.comp (W.continuous.comp continuous_projIcc))).intervalIntegrable _ _
          have h2 : IntervalIntegrable (fun τ => L (g τ)) volume se s := by
            have hLg_int : IntegrableOn (fun τ => L (g τ)) (Icc se 0) volume := by
              obtain ⟨Me, hMe⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc se 0)
                (f := fun τ => exp (h * (τ - se))) (by fun_prop : Continuous fun τ => exp (h * (τ - se))).continuousOn
              refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := ‖L‖ * (max Me 0 * M_g))).mono'
                (L.continuous.comp_aestronglyMeasurable hg_m) ?_
              filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
              have h1' : g τ = exp (h * (τ - se)) • gw τ := by
                dsimp only [gw]; rw [smul_smul, ← exp_add, show h * (τ - se) + -h * (τ - se) = 0 by ring, exp_zero, one_smul]
              refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
              rw [h1', norm_smul]
              exact mul_le_mul ((hMe τ hτ).trans (le_max_left _ _)) (hg_bd τ hτ) (norm_nonneg _) (le_max_right _ _)
            exact (hLg_int.mono_set (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc le_rfl hs.2)).intervalIntegrable
          exact h1.add h2
        have hii2 : IntervalIntegrable (fun τ => pairOpW hS hκ (v τ) + L (g τ)) volume se s := by
          have h0 : IntervalIntegrable (fun τ => pairOpW hS hκ (v τ) + exp (h * (τ - se)) • L (gw τ)) volume se s :=
            (hprops.2.1 s hs).1
          exact ⟨h0.1.congr_fun (fun τ _ => by dsimp only; rw [hLg_eq τ]) measurableSet_Ioc,
            h0.2.congr_fun (fun τ _ => by dsimp only; rw [hLg_eq τ]) measurableSet_Ioc⟩
        dsimp only [u]
        rw [Set.projIcc_of_mem hse hs, hLW, hv_eq]
        have hsub_int : (∫ τ in se..s, (pairOpW hS hκ (L (W (Set.projIcc se 0 hse τ))) + L (g τ))) -
            (∫ τ in se..s, (pairOpW hS hκ (v τ) + exp (h * (τ - se)) • L (gw τ))) =
            ∫ τ in se..s, pairOpW hS hκ (L (W (Set.projIcc se 0 hse τ)) - v τ) := by
          simp_rw [hLg_eq]
          rw [← intervalIntegral.integral_sub hii1 hii2]
          refine intervalIntegral.integral_congr fun τ _ => by rw [map_sub]; abel
        calc (L V₀ + L V_lift + ∫ τ in se..s, (pairOpW hS hκ (L (W (Set.projIcc se 0 hse τ))) + L (g τ))) -
              (L V₀ + a + ∫ τ in se..s, (pairOpW hS hκ (v τ) + exp (h * (τ - se)) • L (gw τ)))
            = (L V_lift - a) + ((∫ τ in se..s, (pairOpW hS hκ (L (W (Set.projIcc se 0 hse τ))) + L (g τ))) -
                (∫ τ in se..s, (pairOpW hS hκ (v τ) + exp (h * (τ - se)) • L (gw τ)))) := by abel
          _ = (L V_lift - a) + ∫ τ in se..s, pairOpW hS hκ (L (W (Set.projIcc se 0 hse τ)) - v τ) := by rw [hsub_int]
      have ha_sub : S.sigma (lamf * (n.1 : ℝ) / (N : ℝ)) 0 ≤ h → L V_lift - a = 0 := fun hle_σ => by
        rw [hL_sub hle_σ, zero_sub, neg_eq_zero]
        dsimp only [a, pairSolveAdj, pairKernelBwd]
        have hnot : ¬ (h < S.sigma (lamf * (n.1 : ℝ) / (N : ℝ)) 0 ∧ ∃ z qk Pk, S.IsCritical (lamf * (n.1 : ℝ) / (N : ℝ)) 0 z qk Pk) :=
          fun hc => not_lt_of_ge hle_σ hc.1
        simp [hnot]
      have ha_grow : ∀ {z qk Pk} (hcr : S.IsCritical (lamf * (n.1 : ℝ) / (N : ℝ)) 0 z qk Pk),
          h < S.sigma (lamf * (n.1 : ℝ) / (N : ℝ)) 0 →
          projPlusCLM hcr (L V_lift - a) = L V_lift - a ∧ growCoordCLM hcr (u 0) = 0 := fun hcr hgt => by
        have hpg := hprops.2.2.2 hcr hgt
        constructor
        · rw [map_sub, (hL_grow hcr hgt).2.1, hpg.2]
        · dsimp only [u]
          rw [Set.projIcc_of_mem hse (right_mem_Icc.mpr hse), map_sub, (hL_grow hcr hgt).2.2, hpg.1, sub_self]
      obtain ⟨ha0, hu0⟩ := pairSolveWeighted_unique hS hκ hh hse u (L V_lift - a) hu_cont hu_ode ha_sub ha_grow
      constructor
      · rw [hL_sa]; exact sub_eq_zero.1 ha0
      · intro s
        have hus : L (W s) = v s := by
          have h0 := hu0 s s.2
          dsimp only [u] at h0; rw [Set.projIcc_of_mem hse s.2] at h0
          exact sub_eq_zero.1 h0
        rw [hus, hL_sw s]
        dsimp only [v]
        rw [smul_smul, ← exp_add, show -h * ((s : ℝ) - se) + h * ((s : ℝ) - se) = 0 by ring, exp_zero, one_smul]
    have h1 := hL_solve L1
      (fun V => by
        change (toPair12CLM hS.strip (flatModeOpCLM hS hκ (V n))).ofLp.1 = _
        rw [toPair12_flatModeOpCLM]; rfl)
      (fun hcr hgt => ⟨(hV₀_orth n hcr hgt).1, (hVlift_grow n hcr hgt).1, (hW0_orth n hcr hgt).1⟩)
      (fun hle => by change (toPair12CLM hS.strip (V_lift n)).ofLp.1 = 0; rw [hVlift_sub n hle, map_zero]; rfl)
      (fun s => ((bandSolveWeighted_coord hS hlamf hN hse hMg B V₀ gw hgw_m hgw_bd s s.2 n).1 hn0).1)
      (((bandSolveWeighted_coord hS hlamf hN hse hMg B V₀ gw hgw_m hgw_bd se (left_mem_Icc.mpr hse) n).1 hn0).2.2.1)
    have h2 := hL_solve L2
      (fun V => by
        change (toPair12CLM hS.strip (flatModeOpCLM hS hκ (V n))).ofLp.2 = _
        rw [toPair12_flatModeOpCLM]; rfl)
      (fun hcr hgt => ⟨(hV₀_orth n hcr hgt).2, (hVlift_grow n hcr hgt).2, (hW0_orth n hcr hgt).2⟩)
      (fun hle => by change (toPair12CLM hS.strip (V_lift n)).ofLp.2 = 0; rw [hVlift_sub n hle, map_zero]; rfl)
      (fun s => ((bandSolveWeighted_coord hS hlamf hN hse hMg B V₀ gw hgw_m hgw_bd s s.2 n).1 hn0).2.1)
      (((bandSolveWeighted_coord hS hlamf hN hse hMg B V₀ gw hgw_m hgw_bd se (left_mem_Icc.mpr hse) n).1 hn0).2.2.2)
    constructor
    · rw [← ofPair12_toPair12 hS.strip (V_lift n), ← ofPair12_toPair12 hS.strip ((bandSolveAdj hS hlamf hN h se B gw) n)]
      congr 1; apply WithLp.ofLp_injective; exact Prod.ext h1.1 h2.1
    · intro s
      rw [← ofPair12_toPair12 hS.strip (exp (-h * ((s : ℝ) - se)) • W s n),
        ← ofPair12_toPair12 hS.strip ((bandSolveWeighted hS hlamf hN h se B V₀ gw s) n)]
      congr 1; apply WithLp.ofLp_injective; rw [map_smul]
      exact Prod.ext (h1.2 s) (h2.2 s)
  constructor
  · intro s; apply WithLp.ofLp_injective; funext n; exact (hcoord_eq n).2 s
  · apply WithLp.ofLp_injective; funext n; exact (hcoord_eq n).1

/-- **Mode-`0` weighted `L²` bound:** if `w₀ : C(Icc se 0, L2E S.P.lo S.P.hi)` solves
`w₀ s = w₀(se) + ∫_{se}^s g₀ τ` with `‖g₀ τ‖ ≤ M₀ * exp(h * (τ - se))`, then for all `s ∈ Icc se 0`:
`exp(-h * (s - se)) * ‖w₀ s‖ ≤ ‖w₀(se)‖ + (1 / h) * M₀`. -/
theorem mode0_weighted_L2_bound {lo hi h se M₀ : ℝ} (hh : 0 < h) (hse : se ≤ 0) (hM₀ : 0 ≤ M₀)
    (w₀ : C(Icc se 0, L2E lo hi)) (g₀ : ℝ → L2E lo hi)
    (hg₀_m : AEStronglyMeasurable g₀ (volume.restrict (Icc se 0)))
    (hg₀_bd : ∀ τ ∈ Icc se 0, ‖g₀ τ‖ ≤ M₀ * exp (h * (τ - se)))
    (hmild : ∀ s : Icc se 0, w₀ s = w₀ ⟨se, left_mem_Icc.mpr hse⟩ + ∫ τ in se..(s : ℝ), g₀ τ) :
    ∀ s : Icc se 0,
      exp (-h * ((s : ℝ) - se)) * ‖w₀ s‖ ≤ ‖w₀ ⟨se, left_mem_Icc.mpr hse⟩‖ + (1 / h) * M₀ := by
  intro s
  have hle : se ≤ (s : ℝ) := s.2.1
  have hsub : Icc se (s : ℝ) ⊆ Icc se 0 := Icc_subset_Icc le_rfl s.2.2
  have hg₀_ii : IntervalIntegrable g₀ volume se (s : ℝ) := by
    obtain ⟨Me, hMe⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc se 0)
      (f := fun τ => exp (h * (τ - se))) (by fun_prop : Continuous fun τ => exp (h * (τ - se))).continuousOn
    have hint : IntegrableOn g₀ (Icc se 0) volume := by
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M₀ * max Me 0)).mono' hg₀_m ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      exact (hg₀_bd τ hτ).trans (mul_le_mul_of_nonneg_left
        ((show exp (h * (τ - se)) ≤ Me by
          have h := hMe τ hτ; rwa [Real.norm_eq_abs, abs_of_pos (exp_pos _)] at h).trans (le_max_left _ _)) hM₀)
    exact (hint.mono_set (by rw [uIcc_of_le hle]; exact hsub)).intervalIntegrable
  have hint_bd : ‖∫ τ in se..(s : ℝ), g₀ τ‖ ≤ M₀ / h * (exp (h * ((s : ℝ) - se)) - 1) := by
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hle (f := g₀)
    have hmono : (∫ τ in se..(s : ℝ), ‖g₀ τ‖) ≤ ∫ τ in se..(s : ℝ), M₀ * exp (h * (τ - se)) := by
      refine intervalIntegral.integral_mono_on hle hg₀_ii.norm
        ((by fun_prop : Continuous fun τ => M₀ * exp (h * (τ - se))).intervalIntegrable _ _) fun τ hτ => ?_
      exact hg₀_bd τ (hsub hτ)
    have heval : (∫ τ in se..(s : ℝ), M₀ * exp (h * (τ - se))) = M₀ / h * (exp (h * ((s : ℝ) - se)) - 1) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun τ => (M₀ / h) * exp (h * (τ - se)))
        (f' := fun τ => M₀ * exp (h * (τ - se))) (a := se) (b := (s : ℝ))
        (fun τ _ => by
          have hd := (((hasDerivAt_id τ).sub_const se).const_mul h).exp.const_mul (M₀ / h)
          refine hd.congr_deriv ?_; dsimp only [id]; rw [mul_one]; field_simp [hh.ne'])
        ((by fun_prop : Continuous fun τ => M₀ * exp (h * (τ - se))).intervalIntegrable _ _)
      rw [hftc]; simp; ring
    exact (hnorm.trans hmono).trans_eq heval
  have he_le1 : exp (-h * ((s : ℝ) - se)) ≤ 1 := by
    rw [← exp_zero]; exact exp_le_exp.2 (by nlinarith [hh, hle])
  have hw_le : ‖w₀ s‖ ≤ ‖w₀ ⟨se, left_mem_Icc.mpr hse⟩‖ + M₀ / h * (exp (h * ((s : ℝ) - se)) - 1) := by
    rw [hmild s]; exact (norm_add_le _ _).trans (add_le_add le_rfl hint_bd)
  calc exp (-h * ((s : ℝ) - se)) * ‖w₀ s‖
      ≤ exp (-h * ((s : ℝ) - se)) * (‖w₀ ⟨se, left_mem_Icc.mpr hse⟩‖ + M₀ / h * (exp (h * ((s : ℝ) - se)) - 1)) :=
        mul_le_mul_of_nonneg_left hw_le (exp_pos _).le
    _ = exp (-h * ((s : ℝ) - se)) * ‖w₀ ⟨se, left_mem_Icc.mpr hse⟩‖ +
        (M₀ / h) * (exp (-h * ((s : ℝ) - se)) * exp (h * ((s : ℝ) - se)) - exp (-h * ((s : ℝ) - se))) := by ring
    _ = exp (-h * ((s : ℝ) - se)) * ‖w₀ ⟨se, left_mem_Icc.mpr hse⟩‖ +
        (M₀ / h) * (1 - exp (-h * ((s : ℝ) - se))) := by
        rw [← exp_add, show -h * ((s : ℝ) - se) + h * ((s : ℝ) - se) = 0 by ring, exp_zero]
    _ ≤ 1 * ‖w₀ ⟨se, left_mem_Icc.mpr hse⟩‖ + (M₀ / h) * 1 := by
        refine add_le_add (mul_le_mul_of_nonneg_right he_le1 (norm_nonneg _)) ?_
        exact mul_le_mul_of_nonneg_left (by linarith [exp_pos (-h * ((s : ℝ) - se))]) (by positivity)
    _ = ‖w₀ ⟨se, left_mem_Icc.mpr hse⟩‖ + (1 / h) * M₀ := by ring

end BandRepresentations

/-! ### Part 3: Band partition, `L²` mode projections, and uniform-in-`K` two-band `L²` a priori bound -/

section BandDecomp

/-- Positive-frequency remaining bounded band `𝒪₊ = bandOFinset N μ \ {0}`. -/
def bandOposFinset (N : ℕ) (μ : ℝ) : Finset ℕ := (bandOFinset N μ).erase 0

lemma bandTFinset_subset_Icc {N K : ℕ} {μ : ℝ} (hN : 1 ≤ N) (_hμ0 : 0 < μ) (hμ : μ < 1 / 4)
    (hK : 3 * N / 2 ≤ K) : bandTFinset N μ ⊆ Finset.Icc 1 K := by
  intro n hn
  have hmem := Finset.mem_filter.1 hn
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hn1 : 1 ≤ n := hmem.2.1
  have h2 := (abs_le.1 hmem.2.2).2
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) / (N : ℝ))] at h2
  have hle32 : 2 * n ≤ 3 * N := by
    have hle : (n : ℝ) / (N : ℝ) ≤ 3 / 2 := by linarith
    have hmul : (n : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ) := (div_le_iff₀ hNpos).1 hle
    exact_mod_cast (by linarith : (2 * (n : ℝ)) ≤ 3 * (N : ℝ))
  exact Finset.mem_Icc.2 ⟨hn1, by omega⟩

lemma bandOposFinset_subset_Icc {N K : ℕ} {μ : ℝ} (hK : 3 * N / 2 ≤ K) :
    bandOposFinset N μ ⊆ Finset.Icc 1 K := by
  intro n hn
  have her := Finset.mem_erase.1 hn
  have hmem := Finset.mem_filter.1 her.2
  have hle : n ≤ 3 * N / 2 := (Finset.mem_range.1 hmem.1) |> fun h => by omega
  exact Finset.mem_Icc.2 ⟨by omega, hle.trans hK⟩

lemma bandT_rat_le {N : ℕ} {μ : ℝ} (hμ : μ < 1 / 4) {n : ℕ} (hn : n ∈ bandTFinset N μ) :
    (n : ℝ) / (N : ℝ) ≤ 3 / 2 := by
  have h2 := (abs_le.1 (Finset.mem_filter.1 hn).2.2).2
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) / (N : ℝ))] at h2
  linarith

lemma bandOpos_rat_le {N : ℕ} {μ : ℝ} (hN : 1 ≤ N) {n : ℕ} (hn : n ∈ bandOposFinset N μ) :
    (n : ℝ) / (N : ℝ) ≤ 3 / 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have h2n : (2 : ℝ) * (n : ℝ) ≤ 3 * (N : ℝ) := by
    exact_mod_cast (Finset.mem_filter.1 (Finset.mem_erase.1 hn).2).2.1
  rw [div_le_iff₀ hNpos]; linarith

lemma band_partition_Icc {N K : ℕ} {μ : ℝ} (hN : 1 ≤ N) (hμ0 : 0 < μ) (hμ : μ < 1 / 4)
    (hK : 3 * N / 2 ≤ K) :
    let T := bandTFinset N μ
    let O := bandOposFinset N μ
    let H := bandHFinset N K
    Disjoint T O ∧ Disjoint T H ∧ Disjoint O H ∧ T ∪ O ∪ H = Finset.Icc 1 K := by
  intro T O H
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hTO : Disjoint T O := Finset.disjoint_left.2 fun n hnT hnO =>
    (Finset.mem_filter.1 (Finset.mem_erase.1 hnO).2).2.2 (Finset.mem_filter.1 hnT).2.2
  have hTH : Disjoint T H := Finset.disjoint_left.2 fun n hnT hnH => by
    have hle := bandT_rat_le hμ hnT
    have hgt : 3 * N < 2 * n := (Finset.mem_filter.1 hnH).2
    have hgt' : (3 : ℝ) * (N : ℝ) < 2 * (n : ℝ) := by exact_mod_cast hgt
    have := (div_le_iff₀ hNpos).1 hle
    linarith
  have hOH : Disjoint O H := Finset.disjoint_left.2 fun n hnO hnH => by
    have hle := bandOpos_rat_le hN hnO
    have hgt : 3 * N < 2 * n := (Finset.mem_filter.1 hnH).2
    have hgt' : (3 : ℝ) * (N : ℝ) < 2 * (n : ℝ) := by exact_mod_cast hgt
    have := (div_le_iff₀ hNpos).1 hle
    linarith
  refine ⟨hTO, hTH, hOH, ?_⟩
  ext n
  simp only [Finset.mem_union]
  constructor
  · rintro ((hn | hn) | hn)
    · exact bandTFinset_subset_Icc hN hμ0 hμ hK hn
    · exact bandOposFinset_subset_Icc hK hn
    · exact bandHFinset_subset_Icc N K hn
  · intro hn
    have h1 := (Finset.mem_Icc.1 hn).1
    have h2 := (Finset.mem_Icc.1 hn).2
    by_cases hgt : 3 * N < 2 * n
    · exact Or.inr (Finset.mem_filter.2 ⟨hn, hgt⟩)
    · push Not at hgt
      have hle_div : n ≤ 3 * N / 2 := by omega
      by_cases hT : Terminal.inBandT μ ((n : ℝ) / (N : ℝ))
      · exact Or.inl (Or.inl (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ⟨h1, hT⟩⟩))
      · exact Or.inl (Or.inr (Finset.mem_erase.2 ⟨by omega,
          Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ⟨hgt, hT⟩⟩⟩))

lemma apStrict_subset_T_union_Opos {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {lv : Level} {lamf : ℝ} {N K : ℕ} {Ap : Finset ℕ} {μ : ℝ}
    (hN : 1 ≤ N) (hL_pos : 0 < lv.L) (hlamf_ge : (2 / 3 : ℝ) * S.lamC ≤ lamf)
    (hμ0 : 0 < μ) (hμ : μ < 1 / 4) (hK : 3 * N / 2 ≤ K)
    (hAp : ApStrict S lv lamf N Ap) :
    Ap ⊆ bandTFinset N μ ∪ bandOposFinset N μ ∧
    (∀ n ∈ Ap, n ∉ bandHFinset N K) ∧ Ap ⊆ Finset.Icc 1 K := by
  have hsub_TO : Ap ⊆ bandTFinset N μ ∪ bandOposFinset N μ := fun n hn => by
    have hn1 : 1 ≤ n := ((hAp n).1 hn).1
    have h2n : 2 * n ≤ 3 * N := apOK_le_three_halves hS hN hL_pos hlamf_ge hn1 ((hAp n).1 hn).2.le
    have hmem_Icc : n ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨hn1, by omega⟩
    have hpart := (band_partition_Icc hN hμ0 hμ hK).2.2.2
    rw [← hpart] at hmem_Icc
    rcases Finset.mem_union.1 hmem_Icc with hTO | hH
    · exact hTO
    · have hgt : 3 * N < 2 * n := (Finset.mem_filter.1 hH).2
      omega
  refine ⟨hsub_TO, ?_, fun n hn => ?_⟩
  · intro n hn hnH
    have hpart := band_partition_Icc (K := K) hN hμ0 hμ hK
    rcases Finset.mem_union.1 (hsub_TO hn) with hT | hO
    · exact Finset.disjoint_left.1 hpart.2.1 hT hnH
    · exact Finset.disjoint_left.1 hpart.2.2.1 hO hnH
  · rcases Finset.mem_union.1 (hsub_TO hn) with hT | hO
    · exact bandTFinset_subset_Icc hN hμ0 hμ hK hT
    · exact bandOposFinset_subset_Icc hK hO

/-- Restrict `U : FullGalH lo hi K r` to a band `B ⊆ Icc 1 K` (mode `0` and modes outside `B` zeroed). -/
def fullGalBandRestrict {lo hi : ℝ} {K r : ℕ} (B : Finset ℕ) (U : FullGalH lo hi K r) :
    FullGalH lo hi K r :=
  (0, fun n => if n.1 ∈ B then U.2 n else 0)

/-- Restrict `U : FullGalH lo hi K r` to mode `0` (`(U.1, 0)`). -/
def fullGalMode0Restrict {lo hi : ℝ} {K r : ℕ} (U : FullGalH lo hi K r) :
    FullGalH lo hi K r :=
  (U.1, 0)

lemma fullGalBandRestrict_supp {lo hi : ℝ} {K r : ℕ} (B : Finset ℕ) (U : FullGalH lo hi K r) :
    (fullGalBandRestrict B U).1 = 0 ∧
    ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ B → (fullGalBandRestrict B U).2 n = 0 :=
  ⟨rfl, fun _ hn => ite_eq_right_iff.2 (fun h => absurd h hn)⟩

lemma fullGalToModeVec_bandRestrict_self {P : Profile} (hP : P.IsStrip) {K r : ℕ}
    (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K) (U : FullGalH P.lo P.hi K r) :
    fullGalToModeVec hP K r B hB (fullGalBandRestrict B U) = fullGalToModeVec hP K r B hB U := by
  apply WithLp.ofLp_injective; funext n
  change WithLp.toLp 2 (wtdH1DCLM hP r (if n.1 ∈ B then U.2 ⟨n.1, hB n.2⟩ else 0).1,
      wtdH1DCLM hP r (if n.1 ∈ B then U.2 ⟨n.1, hB n.2⟩ else 0).2) =
    WithLp.toLp 2 (wtdH1DCLM hP r (U.2 ⟨n.1, hB n.2⟩).1, wtdH1DCLM hP r (U.2 ⟨n.1, hB n.2⟩).2)
  rw [ite_eq_left_iff.2 (fun h => absurd n.2 h)]

lemma fullGal_band_decomp {lo hi : ℝ} {N K r : ℕ} {μ : ℝ}
    (hN : 1 ≤ N) (hμ0 : 0 < μ) (hμ : μ < 1 / 4) (hK : 3 * N / 2 ≤ K) (U : FullGalH lo hi K r) :
    U = fullGalMode0Restrict U + fullGalBandRestrict (bandTFinset N μ) U +
      fullGalBandRestrict (bandOposFinset N μ) U + fullGalBandRestrict (bandHFinset N K) U := by
  have hpart := band_partition_Icc (K := K) hN hμ0 hμ hK
  apply Prod.ext
  · simp [fullGalMode0Restrict, fullGalBandRestrict]
  · funext n
    have hmem : n.1 ∈ bandTFinset N μ ∪ bandOposFinset N μ ∪ bandHFinset N K := by
      rw [hpart.2.2.2]; exact n.2
    simp only [Prod.snd_add, Pi.add_apply, fullGalMode0Restrict, fullGalBandRestrict, zero_add]
    rcases Finset.mem_union.1 hmem with hTO | hH
    · rcases Finset.mem_union.1 hTO with hT | hO
      · have hnotO : n.1 ∉ bandOposFinset N μ := Finset.disjoint_left.1 hpart.1 hT
        have hnotH : n.1 ∉ bandHFinset N K := Finset.disjoint_left.1 hpart.2.1 hT
        simp [hT, hnotO, hnotH]
      · have hnotT : n.1 ∉ bandTFinset N μ := Finset.disjoint_right.1 hpart.1 hO
        have hnotH : n.1 ∉ bandHFinset N K := Finset.disjoint_left.1 hpart.2.2.1 hO
        simp [hnotT, hO, hnotH]
    · have hnotT : n.1 ∉ bandTFinset N μ := Finset.disjoint_right.1 hpart.2.1 hH
      have hnotO : n.1 ∉ bandOposFinset N μ := Finset.disjoint_right.1 hpart.2.2.1 hH
      simp [hnotT, hnotO, hH]

lemma cylL2_eq_band_sq_sum {P : Profile} (hP : P.IsStrip) {N K r : ℕ} {μ : ℝ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (hμ0 : 0 < μ) (hμ : μ < 1 / 4) (hK : 3 * N / 2 ≤ K)
    (U : FullGalH P.lo P.hi K r) :
    (∫ q, wtdFn P (fullGalSynth N K r U) q ^ 2 ∂(cylMeasure (N : ℝ) P)) =
      (2 * π * (N : ℝ)) * ‖wtdH1DCLM hP r U.1‖ ^ 2 +
      (π * (N : ℝ)) * (‖fullGalToModeVec hP K r (bandTFinset N μ) (bandTFinset_subset_Icc hN hμ0 hμ hK) U‖ ^ 2 +
        ‖fullGalToModeVec hP K r (bandOposFinset N μ) (bandOposFinset_subset_Icc hK) U‖ ^ 2 +
        ‖fullGalToModeVec hP K r (bandHFinset N K) (bandHFinset_subset_Icc N K) U‖ ^ 2) := by
  have hpart := band_partition_Icc (K := K) hN hμ0 hμ hK
  have htot := wtdFn_fullGalSynth_L2_sq hP hN hr U
  rw [htot]; congr 2
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  let fn : ℕ → ℝ := fun n => if hn : n ∈ Finset.Icc 1 K then
      ‖wtdH1DCLM hP r (U.2 ⟨n, hn⟩).1‖ ^ 2 + ‖wtdH1DCLM hP r (U.2 ⟨n, hn⟩).2‖ ^ 2
    else 0
  have hsum_B : ∀ (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K),
      (∑ n : B, ‖fullGalToModeVec hP K r B hB U n‖ ^ 2) = ∑ n ∈ B, fn n := fun B hB => by
    rw [← Finset.sum_attach B fn]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [fn]; rw [dite_eq_left (hB n.2), withLp_prod_norm_sq]; rfl
  rw [hsum_B (Finset.Icc 1 K) Subset.rfl, hsum_B _ (bandTFinset_subset_Icc hN hμ0 hμ hK),
    hsum_B _ (bandOposFinset_subset_Icc hK), hsum_B _ (bandHFinset_subset_Icc N K),
    ← hpart.2.2.2, Finset.sum_union (Finset.disjoint_union_left.2 ⟨hpart.2.1, hpart.2.2.1⟩),
    Finset.sum_union hpart.1]

/-! #### `HmLe 0 ↔ L²(cylMeasure)` bridge -/

lemma L2_sq_of_hmLe0 {P : Profile} (hP : P.IsStrip) {N : ℕ} (hN : 1 ≤ N)
    {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hfm : HmLe (N : ℝ) P 0 f A) :
    MemLp f 2 (cylMeasure (N : ℝ) P) ∧ (∫ q, f q ^ 2 ∂(cylMeasure (N : ℝ) P)) ≤ A ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  refine L2_le_of_weakL2_raw hNpos hP.lo_pos hP.lo_lt_hi hA hfm.1 fun ψ hψ hψ2 => ?_
  have hw_le : weakL2 (N : ℝ) P 0 0 f ≤ ENNReal.ofReal A := by
    have hsq : weakL2 (N : ℝ) P 0 0 f ^ 2 ≤ ENNReal.ofReal (A ^ 2) := by
      have h1 := hfm.2
      unfold hmSq at h1; simpa using h1
    rw [ENNReal.ofReal_pow hA] at hsq
    rcases eq_or_lt_of_le hA with rfl | hApos
    · simp only [ENNReal.ofReal_zero, zero_pow two_ne_zero, nonpos_iff_eq_zero, sq_eq_zero_iff] at hsq
      rw [hsq]; exact bot_le
    · by_contra hgt; push Not at hgt
      have h1 : ENNReal.ofReal A * ENNReal.ofReal A < weakL2 (N : ℝ) P 0 0 f * ENNReal.ofReal A :=
        ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 hApos).ne' ENNReal.ofReal_ne_top hgt
      have h2 : weakL2 (N : ℝ) P 0 0 f * ENNReal.ofReal A ≤ weakL2 (N : ℝ) P 0 0 f * weakL2 (N : ℝ) P 0 0 f :=
        mul_le_mul_of_nonneg_left hgt.le bot_le
      rw [sq, sq] at hsq
      exact not_lt_of_ge hsq (lt_of_lt_of_le h1 h2)
  have hpair : ENNReal.ofReal |∫ q, f q * ψ q ∂(cylMeasure (N : ℝ) P)| ≤ weakL2 (N : ℝ) P 0 0 f := by
    have hψ_test : IsTest (N : ℝ) P ψ := hψ
    have h1 := le_iSup (fun φ : {φ : ℝ × ℝ → ℝ // IsTest (N : ℝ) P φ ∧ ∫ q, φ q ^ 2 ∂(cylMeasure (N : ℝ) P) ≤ 1} =>
      ENNReal.ofReal |∫ q, f q * dxy 0 0 φ.1 q ∂(cylMeasure (N : ℝ) P)|) ⟨ψ, hψ_test, hψ2⟩
    have hdxy : (fun q => f q * dxy 0 0 ψ q) = fun q => f q * ψ q :=
      funext fun q => by rw [show dxy 0 0 ψ q = ψ q from dxyRaw_zero_zero ψ q]
    rw [hdxy] at h1; exact h1
  exact (ENNReal.ofReal_le_ofReal_iff hA).1 (hpair.trans hw_le)

lemma hmLe0_of_L2_sq {P : Profile} (hP : P.IsStrip) {N : ℕ} (_hN : 1 ≤ N)
    {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf_m : MemLp f 2 (cylMeasure (N : ℝ) P))
    (hf_sq : (∫ q, f q ^ 2 ∂(cylMeasure (N : ℝ) P)) ≤ A ^ 2) :
    HmLe (N : ℝ) P 0 f A := by
  have : IsFiniteMeasure (cylMeasure (N : ℝ) P) := isFiniteMeasure_cylMeas hP.lo_pos
  refine ⟨hf_m.integrable one_le_two, ?_⟩
  unfold hmSq
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, min_self]
  rw [ENNReal.ofReal_pow hA]
  have hw : weakL2 (N : ℝ) P 0 0 f ≤ ENNReal.ofReal A := by
    refine iSup_le fun ψ => ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hψ_m : MemLp ψ.1 2 (cylMeasure (N : ℝ) P) := by
      let φ : ℝ × ℝ → ℝ := ψ.1
      change MemLp φ 2 (cylMeasure (N : ℝ) P)
      have hψ_c : ContinuousOn φ (univ ×ˢ P.E) := ψ.2.1.1.continuous.continuousOn
      have hK : IsCompact (Icc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ P.E) := isCompact_Icc.prod (isCompact_symE hP.lo_pos)
      obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn (hψ_c.mono (Set.prod_mono (subset_univ _) subset_rfl))
      have hcyl : cylMeasure (N : ℝ) P = volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ P.E) := by
        unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ P.E)) := by
        rw [← hcyl]; exact isFiniteMeasure_cylMeas hP.lo_pos
      rw [hcyl]
      refine MemLp.of_bound
        ((hψ_c.mono (Set.prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
          (measurableSet_Ioc.prod (measurableSet_symE hP.lo_pos))) (max M0 0) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hP.lo_pos))] with q hq
      exact (hM0 q ⟨⟨hq.1.1.le, hq.1.2⟩, hq.2⟩).trans (le_max_left _ _)
    have hcs : |∫ q, f q * ψ.1 q ∂(cylMeasure (N : ℝ) P)| ≤
        √(∫ q, f q ^ 2 ∂(cylMeasure (N : ℝ) P)) * √(∫ q, ψ.1 q ^ 2 ∂(cylMeasure (N : ℝ) P)) := by
      have hinner := abs_real_inner_le_norm (hf_m.toLp f) (hψ_m.toLp ψ.1)
      have hL : ⟪hf_m.toLp f, hψ_m.toLp ψ.1⟫ = ∫ q, f q * ψ.1 q ∂(cylMeasure (N : ℝ) P) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hf_m.coeFn_toLp, hψ_m.coeFn_toLp] with q h1 h2
        rw [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
      have hnf : ‖hf_m.toLp f‖ = √(∫ q, f q ^ 2 ∂(cylMeasure (N : ℝ) P)) := by
        refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 ?_
        rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hf_m.coeFn_toLp] with q h1
        rw [RCLike.inner_apply, conj_trivial, h1, sq]
      have hnψ : ‖hψ_m.toLp ψ.1‖ = √(∫ q, ψ.1 q ^ 2 ∂(cylMeasure (N : ℝ) P)) := by
        refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 ?_
        rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hψ_m.coeFn_toLp] with q h1
        rw [RCLike.inner_apply, conj_trivial, h1, sq]
      rwa [hL, hnf, hnψ] at hinner
    have hdxy : ∀ q, dxy 0 0 ψ.1 q = ψ.1 q := dxyRaw_zero_zero ψ.1
    simp_rw [hdxy]
    calc |∫ q, f q * ψ.1 q ∂(cylMeasure (N : ℝ) P)|
        ≤ √(∫ q, f q ^ 2 ∂(cylMeasure (N : ℝ) P)) * √(∫ q, ψ.1 q ^ 2 ∂(cylMeasure (N : ℝ) P)) := hcs
      _ ≤ √(A ^ 2) * √1 := mul_le_mul (Real.sqrt_le_sqrt hf_sq) (Real.sqrt_le_sqrt ψ.2.2)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = A := by rw [Real.sqrt_sq hA, Real.sqrt_one, mul_one]
  exact pow_le_pow_left hw 2

lemma wtdFn_L2_sq_le {P : Profile} (hP : P.IsStrip) {N : ℕ} {Mφ : ℝ} (_hMφ : 0 ≤ Mφ)
    (hφ_bd : ∀ y ∈ P.E, |P.φ y| ≤ Mφ) {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (cylMeasure (N : ℝ) P)) :
    (∫ q, wtdFn P f q ^ 2 ∂(cylMeasure (N : ℝ) P)) ≤ Mφ ^ 2 * ∫ q, f q ^ 2 ∂(cylMeasure (N : ℝ) P) := by
  have hlo := hP.lo_pos
  have hcyl : cylMeasure (N : ℝ) P = volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ P.E) := by
    unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hmeas_sgφ : AEStronglyMeasurable (fun q : ℝ × ℝ => Real.sign q.2 * P.φ q.2) (cylMeasure (N : ℝ) P) := by
    rw [hcyl]
    exact (((continuousOn_sign_snd hP).mul (hP.φ_smooth.continuous.comp continuous_snd).continuousOn).mono
      (Set.prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
      (measurableSet_Ioc.prod (measurableSet_symE hlo))
  have hw_mem : MemLp (wtdFn P f) 2 (cylMeasure (N : ℝ) P) := by
    refine MemLp.mono' (hf.norm.const_mul Mφ) (hmeas_sgφ.mul hf.aestronglyMeasurable) ?_
    rw [hcyl]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
    dsimp only [wtdFn]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    have hsg : |Real.sign q.2| ≤ 1 := by
      rcases lt_trichotomy q.2 0 with h | h | h
      · rw [Real.sign_of_neg h]; norm_num
      · rw [h, Real.sign_zero]; norm_num
      · rw [Real.sign_of_pos h]; norm_num
    have h1 : |Real.sign q.2| * |P.φ q.2| ≤ Mφ := by nlinarith [hφ_bd q.2 hq.2, abs_nonneg (P.φ q.2)]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg (f q))
  rw [← integral_const_mul]
  refine integral_mono_ae hw_mem.integrable_sq (hf.integrable_sq.const_mul _) ?_
  rw [hcyl]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
  dsimp only [wtdFn]
  have hsg2 : Real.sign q.2 ^ 2 ≤ 1 := by
    rcases lt_trichotomy q.2 0 with h | h | h
    · rw [Real.sign_of_neg h]; norm_num
    · rw [h, Real.sign_zero]; norm_num
    · rw [Real.sign_of_pos h]; norm_num
  have hφ2 : P.φ q.2 ^ 2 ≤ Mφ ^ 2 := by
    rw [← sq_abs (P.φ q.2)]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bd q.2 hq.2) 2
  have hmul : (Real.sign q.2 * P.φ q.2 * f q) ^ 2 = (Real.sign q.2 ^ 2 * P.φ q.2 ^ 2) * f q ^ 2 := by ring
  rw [hmul]; exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (P.φ q.2)]) (sq_nonneg _)

/-! #### Pure `L²` Fourier mode projections `modeProj0` and `modeProjB` -/

/-- Mode-`0` `L²(E)` Fourier projection of `wtdFn P g` for any continuous `g`. -/
def modeProj0 {P : Profile} (hP : P.IsStrip) {N : ℕ} (hN : 1 ≤ N)
    {g : ℝ × ℝ → ℝ} (hg_c : ContinuousOn g (univ ×ˢ P.E)) : L2E P.lo P.hi :=
  have hwg_c : ContinuousOn (wtdFn P g) (univ ×ˢ P.E) :=
    ((continuousOn_sign_snd hP).mul (hP.φ_smooth.continuous.comp continuous_snd).continuousOn).mul hg_c
  (continuousOn_memLp_symE hP.lo_pos (continuousOn_fModeRaw hN hP hwg_c).1).toLp _

/-- Band-`B` `ModeVec P B` Fourier projection of `wtdFn P g` for any continuous `g`. -/
def modeProjB {P : Profile} (hP : P.IsStrip) {N : ℕ} (hN : 1 ≤ N) (B : Finset ℕ)
    {g : ℝ × ℝ → ℝ} (hg_c : ContinuousOn g (univ ×ˢ P.E)) : ModeVec P B :=
  have hwg_c : ContinuousOn (wtdFn P g) (univ ×ˢ P.E) :=
    ((continuousOn_sign_snd hP).mul (hP.φ_smooth.continuous.comp continuous_snd).continuousOn).mul hg_c
  WithLp.toLp 2 fun n : B => WithLp.toLp 2
    ((continuousOn_memLp_symE hP.lo_pos ((continuousOn_fModeRaw hN hP hwg_c).2.1 n.1)).toLp _,
     (continuousOn_memLp_symE hP.lo_pos ((continuousOn_fModeRaw hN hP hwg_c).2.2 n.1)).toLp _)

lemma modeProj0_coeFn {P : Profile} (hP : P.IsStrip) {N : ℕ} (hN : 1 ≤ N)
    {g : ℝ × ℝ → ℝ} (hg_c : ContinuousOn g (univ ×ˢ P.E)) :
    ((modeProj0 hP hN hg_c : L2E P.lo P.hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE P.lo P.hi)]
      fMode0Raw N (wtdFn P g) :=
  let hwg_c : ContinuousOn (wtdFn P g) (univ ×ˢ P.E) :=
    ((continuousOn_sign_snd hP).mul (hP.φ_smooth.continuous.comp continuous_snd).continuousOn).mul hg_c
  (continuousOn_memLp_symE hP.lo_pos (continuousOn_fModeRaw hN hP hwg_c).1).coeFn_toLp

lemma modeProjB_coeFn {P : Profile} (hP : P.IsStrip) {N : ℕ} (hN : 1 ≤ N) (B : Finset ℕ)
    {g : ℝ × ℝ → ℝ} (hg_c : ContinuousOn g (univ ×ˢ P.E)) (n : B) :
    (((modeProjB hP hN B hg_c n).ofLp.1 : L2E P.lo P.hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE P.lo P.hi)]
      fModeCosRaw N n.1 (wtdFn P g) ∧
    (((modeProjB hP hN B hg_c n).ofLp.2 : L2E P.lo P.hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE P.lo P.hi)]
      fModeSinRaw N n.1 (wtdFn P g) :=
  let hwg_c : ContinuousOn (wtdFn P g) (univ ×ˢ P.E) :=
    ((continuousOn_sign_snd hP).mul (hP.φ_smooth.continuous.comp continuous_snd).continuousOn).mul hg_c
  ⟨(continuousOn_memLp_symE hP.lo_pos ((continuousOn_fModeRaw hN hP hwg_c).2.1 n.1)).coeFn_toLp,
   (continuousOn_memLp_symE hP.lo_pos ((continuousOn_fModeRaw hN hP hwg_c).2.2 n.1)).coeFn_toLp⟩

lemma modeProj0_eq_fullGalProj {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) {g : ℝ × ℝ → ℝ} {Ag : ℝ} (hAg : 0 ≤ Ag)
    (hg_c : ContinuousOn g (univ ×ˢ P.E)) (hg_hm : HmLe (N : ℝ) P r g Ag) :
    modeProj0 hP hN hg_c = wtdH1DCLM hP r (fullGalProj P.lo P.hi N K r g).1 := by
  obtain ⟨_, _, hExt⟩ := fullGalProj_props hP r hr
  obtain ⟨h0, _, _, _⟩ := hExt (K := K) hN hAg hg_c hg_hm
  apply Lp.ext
  filter_upwards [ae_restrict_mem (measurableSet_symE hP.lo_pos), modeProj0_coeFn hP hN hg_c,
    wtdH1DCLM_coeFn hP r (fullGalProj P.lo P.hi N K r g).1] with y hy h1 h2
  rw [h1, h2, h0 y hy]
  unfold fMode0Raw wtdFn; dsimp only
  rw [intervalIntegral.integral_const_mul]; ring

lemma modeProjB_eq_fullGalProj {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K)
    {g : ℝ × ℝ → ℝ} {Ag : ℝ} (hAg : 0 ≤ Ag)
    (hg_c : ContinuousOn g (univ ×ˢ P.E)) (hg_hm : HmLe (N : ℝ) P r g Ag) :
    modeProjB hP hN B hg_c = fullGalToModeVec hP K r B hB (fullGalProj P.lo P.hi N K r g) := by
  apply WithLp.ofLp_injective; funext n; apply WithLp.ofLp_injective; apply Prod.ext
  · apply Lp.ext
    filter_upwards [(modeProjB_coeFn hP hN B hg_c n).1,
      (fullGalToModeVec_fullGalProj_coeFn hP hN hr B hB hAg hg_c hg_hm n).1] with y h1 h2
    rw [h1, h2]
  · apply Lp.ext
    filter_upwards [(modeProjB_coeFn hP hN B hg_c n).2,
      (fullGalToModeVec_fullGalProj_coeFn hP hN hr B hB hAg hg_c hg_hm n).2] with y h1 h2
    rw [h1, h2]

lemma modeProj0_congr {P : Profile} (hP : P.IsStrip) {N : ℕ} (hN : 1 ≤ N)
    {g₁ g₂ : ℝ × ℝ → ℝ} (hg₁ : ContinuousOn g₁ (univ ×ˢ P.E)) (hg₂ : ContinuousOn g₂ (univ ×ˢ P.E))
    (heq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → g₁ p = g₂ p) :
    modeProj0 hP hN hg₁ = modeProj0 hP hN hg₂ := by
  apply Lp.ext
  filter_upwards [ae_restrict_mem (measurableSet_symE hP.lo_pos),
    modeProj0_coeFn hP hN hg₁, modeProj0_coeFn hP hN hg₂] with y hy h1 h2
  rw [h1, h2]; unfold fMode0Raw wtdFn; congr 1
  exact intervalIntegral.integral_congr fun x _ => by rw [heq (x, y) hy]

lemma modeProjB_congr {P : Profile} (hP : P.IsStrip) {N : ℕ} (hN : 1 ≤ N) (B : Finset ℕ)
    {g₁ g₂ : ℝ × ℝ → ℝ} (hg₁ : ContinuousOn g₁ (univ ×ˢ P.E)) (hg₂ : ContinuousOn g₂ (univ ×ˢ P.E))
    (heq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → g₁ p = g₂ p) :
    modeProjB hP hN B hg₁ = modeProjB hP hN B hg₂ := by
  apply WithLp.ofLp_injective; funext n; apply WithLp.ofLp_injective; apply Prod.ext
  · apply Lp.ext
    filter_upwards [ae_restrict_mem (measurableSet_symE hP.lo_pos),
      (modeProjB_coeFn hP hN B hg₁ n).1, (modeProjB_coeFn hP hN B hg₂ n).1] with y hy h1 h2
    rw [h1, h2]; unfold fModeCosRaw wtdFn; congr 1
    exact intervalIntegral.integral_congr fun x _ => by rw [heq (x, y) hy]
  · apply Lp.ext
    filter_upwards [ae_restrict_mem (measurableSet_symE hP.lo_pos),
      (modeProjB_coeFn hP hN B hg₁ n).2, (modeProjB_coeFn hP hN B hg₂ n).2] with y hy h1 h2
    rw [h1, h2]; unfold fModeSinRaw wtdFn; congr 1
    exact intervalIntegral.integral_congr fun x _ => by rw [heq (x, y) hy]

lemma modeProj0_add {P : Profile} (hP : P.IsStrip) {N : ℕ} (hN : 1 ≤ N)
    {g₁ g₂ : ℝ × ℝ → ℝ} (hg₁ : ContinuousOn g₁ (univ ×ˢ P.E)) (hg₂ : ContinuousOn g₂ (univ ×ˢ P.E)) :
    modeProj0 hP hN (hg₁.add hg₂) = modeProj0 hP hN hg₁ + modeProj0 hP hN hg₂ := by
  apply Lp.ext
  filter_upwards [ae_restrict_mem (measurableSet_symE hP.lo_pos),
    modeProj0_coeFn hP hN (hg₁.add hg₂), modeProj0_coeFn hP hN hg₁, modeProj0_coeFn hP hN hg₂,
    Lp.coeFn_add (modeProj0 hP hN hg₁) (modeProj0 hP hN hg₂)] with y hy h12 h1 h2 hadd
  rw [h12, hadd, Pi.add_apply, h1, h2]
  have hwg₁ : Continuous (fun x => wtdFn P g₁ (x, y)) :=
    (continuous_const (y := Real.sign y * P.φ y)).mul
      (hg₁.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hy⟩)
  have hwg₂ : Continuous (fun x => wtdFn P g₂ (x, y)) :=
    (continuous_const (y := Real.sign y * P.φ y)).mul
      (hg₂.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hy⟩)
  unfold fMode0Raw
  have hcongr : (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), wtdFn P (fun p => g₁ p + g₂ p) (x, y)) =
      ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), (wtdFn P g₁ (x, y) + wtdFn P g₂ (x, y)) :=
    intervalIntegral.integral_congr fun x _ => by dsimp only [wtdFn]; ring
  rw [show (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), wtdFn P (g₁ + g₂) (x, y)) =
      ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), (wtdFn P g₁ (x, y) + wtdFn P g₂ (x, y)) from hcongr,
    intervalIntegral.integral_add (hwg₁.intervalIntegrable _ _) (hwg₂.intervalIntegrable _ _)]; ring

lemma modeProjB_add {P : Profile} (hP : P.IsStrip) {N : ℕ} (hN : 1 ≤ N) (B : Finset ℕ)
    {g₁ g₂ : ℝ × ℝ → ℝ} (hg₁ : ContinuousOn g₁ (univ ×ˢ P.E)) (hg₂ : ContinuousOn g₂ (univ ×ˢ P.E)) :
    modeProjB hP hN B (hg₁.add hg₂) = modeProjB hP hN B hg₁ + modeProjB hP hN B hg₂ := by
  apply WithLp.ofLp_injective; funext n; apply WithLp.ofLp_injective; apply Prod.ext
  · apply Lp.ext
    filter_upwards [ae_restrict_mem (measurableSet_symE hP.lo_pos),
      (modeProjB_coeFn hP hN B (hg₁.add hg₂) n).1,
      (modeProjB_coeFn hP hN B hg₁ n).1, (modeProjB_coeFn hP hN B hg₂ n).1,
      Lp.coeFn_add (modeProjB hP hN B hg₁ n).ofLp.1 (modeProjB hP hN B hg₂ n).ofLp.1] with y hy h12 h1 h2 hadd
    change ((modeProjB hP hN B (hg₁.add hg₂) n).ofLp.1 : ℝ → ℝ) y =
      ((modeProjB hP hN B hg₁ n).ofLp.1 + (modeProjB hP hN B hg₂ n).ofLp.1 : L2E P.lo P.hi) y
    rw [h12, hadd, Pi.add_apply, h1, h2]
    have hwg₁ : Continuous (fun x => wtdFn P g₁ (x, y)) :=
      (continuous_const (y := Real.sign y * P.φ y)).mul
        (hg₁.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hy⟩)
    have hwg₂ : Continuous (fun x => wtdFn P g₂ (x, y)) :=
      (continuous_const (y := Real.sign y * P.φ y)).mul
        (hg₂.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hy⟩)
    have hc : Continuous (fun x => cos ((n.1 : ℝ) * x / (N : ℝ))) := by fun_prop
    unfold fModeCosRaw
    have hcongr : (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), wtdFn P (g₁ + g₂) (x, y) * cos ((n.1 : ℝ) * x / (N : ℝ))) =
        ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)),
          (wtdFn P g₁ (x, y) * cos ((n.1 : ℝ) * x / (N : ℝ)) + wtdFn P g₂ (x, y) * cos ((n.1 : ℝ) * x / (N : ℝ))) :=
      intervalIntegral.integral_congr fun x _ => by dsimp only [wtdFn, Pi.add_apply]; ring
    have hi1 : IntervalIntegrable (fun x => wtdFn P g₁ (x, y) * cos ((n.1 : ℝ) * x / (N : ℝ)))
        volume 0 (2 * π * (N : ℝ)) := (hwg₁.mul hc).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x => wtdFn P g₂ (x, y) * cos ((n.1 : ℝ) * x / (N : ℝ)))
        volume 0 (2 * π * (N : ℝ)) := (hwg₂.mul hc).intervalIntegrable _ _
    rw [hcongr, intervalIntegral.integral_add hi1 hi2]
    ring
  · apply Lp.ext
    filter_upwards [ae_restrict_mem (measurableSet_symE hP.lo_pos),
      (modeProjB_coeFn hP hN B (hg₁.add hg₂) n).2,
      (modeProjB_coeFn hP hN B hg₁ n).2, (modeProjB_coeFn hP hN B hg₂ n).2,
      Lp.coeFn_add (modeProjB hP hN B hg₁ n).ofLp.2 (modeProjB hP hN B hg₂ n).ofLp.2] with y hy h12 h1 h2 hadd
    change ((modeProjB hP hN B (hg₁.add hg₂) n).ofLp.2 : ℝ → ℝ) y =
      ((modeProjB hP hN B hg₁ n).ofLp.2 + (modeProjB hP hN B hg₂ n).ofLp.2 : L2E P.lo P.hi) y
    rw [h12, hadd, Pi.add_apply, h1, h2]
    have hwg₁ : Continuous (fun x => wtdFn P g₁ (x, y)) :=
      (continuous_const (y := Real.sign y * P.φ y)).mul
        (hg₁.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hy⟩)
    have hwg₂ : Continuous (fun x => wtdFn P g₂ (x, y)) :=
      (continuous_const (y := Real.sign y * P.φ y)).mul
        (hg₂.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hy⟩)
    have hs : Continuous (fun x => sin ((n.1 : ℝ) * x / (N : ℝ))) := by fun_prop
    unfold fModeSinRaw
    have hcongr : (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), wtdFn P (g₁ + g₂) (x, y) * sin ((n.1 : ℝ) * x / (N : ℝ))) =
        ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)),
          (wtdFn P g₁ (x, y) * sin ((n.1 : ℝ) * x / (N : ℝ)) + wtdFn P g₂ (x, y) * sin ((n.1 : ℝ) * x / (N : ℝ))) :=
      intervalIntegral.integral_congr fun x _ => by dsimp only [wtdFn, Pi.add_apply]; ring
    have hi1 : IntervalIntegrable (fun x => wtdFn P g₁ (x, y) * sin ((n.1 : ℝ) * x / (N : ℝ)))
        volume 0 (2 * π * (N : ℝ)) := (hwg₁.mul hs).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x => wtdFn P g₂ (x, y) * sin ((n.1 : ℝ) * x / (N : ℝ)))
        volume 0 (2 * π * (N : ℝ)) := (hwg₂.mul hs).intervalIntegrable _ _
    rw [hcongr, intervalIntegral.integral_add hi1 hi2]
    ring

lemma modeProj0_norm_le_L2 {P : Profile} (hP : P.IsStrip) {N : ℕ} (hN : 1 ≤ N)
    {g : ℝ × ℝ → ℝ} (hg_c : ContinuousOn g (univ ×ˢ P.E)) :
    (2 * π * (N : ℝ)) * ‖modeProj0 hP hN hg_c‖ ^ 2 ≤
      ∫ q, wtdFn P g q ^ 2 ∂(cylMeasure (N : ℝ) P) := by
  have hlo := hP.lo_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have h2piN : (0 : ℝ) < 2 * π * (N : ℝ) := by positivity
  have hwg_c : ContinuousOn (wtdFn P g) (univ ×ˢ P.E) :=
    ((continuousOn_sign_snd hP).mul (hP.φ_smooth.continuous.comp continuous_snd).continuousOn).mul hg_c
  have hint_w2 : Integrable (fun q => wtdFn P g q ^ 2) (cylMeasure (N : ℝ) P) :=
    integrable_cylMeasure_of_continuousOn hP hN (hwg_c.pow 2)
  have hpt : ∀ y ∈ P.E,
      (2 * π * (N : ℝ)) * fMode0Raw N (wtdFn P g) y ^ 2 ≤
        ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), wtdFn P g (x, y) ^ 2 := by
    intro y hy
    have hw_x : Continuous (fun x => wtdFn P g (x, y)) :=
      hwg_c.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => ⟨trivial, hy⟩)
    set c0 := fMode0Raw N (wtdFn P g) y
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), (wtdFn P g (x, y) - c0) ^ 2 :=
      intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _
    have hexp : (fun x => (wtdFn P g (x, y) - c0) ^ 2) =
        fun x => (wtdFn P g (x, y) ^ 2 - 2 * c0 * wtdFn P g (x, y)) + c0 ^ 2 := by funext x; ring
    have hi1 : IntervalIntegrable (fun x => wtdFn P g (x, y) ^ 2) volume 0 (2 * π * (N : ℝ)) :=
      (hw_x.pow 2).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x => 2 * c0 * wtdFn P g (x, y)) volume 0 (2 * π * (N : ℝ)) :=
      (hw_x.const_mul _).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun _ => c0 ^ 2) volume 0 (2 * π * (N : ℝ)) :=
      continuous_const.intervalIntegrable _ _
    have hint_w : (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), wtdFn P g (x, y)) = (2 * π * (N : ℝ)) * c0 := by
      dsimp only [c0, fMode0Raw]; field_simp [h2piN.ne']
    rw [hexp, intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, hint_w, intervalIntegral.integral_const] at hnn
    simp only [sub_zero, smul_eq_mul] at hnn
    linarith
  rw [L2E_norm_sq_eq_symE hlo]
  have heq : (∫ y in symE P.lo P.hi, ((modeProj0 hP hN hg_c : L2E P.lo P.hi) y) ^ 2) =
      ∫ y in P.E, fMode0Raw N (wtdFn P g) y ^ 2 :=
    integral_congr_ae (by filter_upwards [modeProj0_coeFn hP hN hg_c] with y hy; rw [hy])
  rw [heq, ← integral_const_mul]
  have hint_l : IntegrableOn (fun y => (2 * π * (N : ℝ)) * fMode0Raw N (wtdFn P g) y ^ 2) P.E volume :=
    ((((continuousOn_fModeRaw hN hP hwg_c).1).pow 2).const_mul _).integrableOn_compact (isCompact_symE hlo)
  have hint_r : IntegrableOn (fun y => ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), wtdFn P g (x, y) ^ 2) P.E volume :=
    hint_w2.integral_prod_right.congr (Eventually.of_forall fun _ =>
      (intervalIntegral.integral_of_le (by positivity)).symm)
  have hmono := setIntegral_mono_on hint_l hint_r (measurableSet_symE hlo) hpt
  have hrhs : (∫ y in P.E, ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), wtdFn P g (x, y) ^ 2) =
      ∫ q, wtdFn P g q ^ 2 ∂(cylMeasure (N : ℝ) P) := by
    unfold cylMeasure; rw [integral_prod_symm _ hint_w2]
    exact setIntegral_congr_fun (measurableSet_symE hlo) fun _ _ =>
      intervalIntegral.integral_of_le (by positivity)
  rwa [hrhs] at hmono

lemma modeProjB_norm_le_L2 {P : Profile} (hP : P.IsStrip) {N K : ℕ} (hN : 1 ≤ N)
    (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K)
    {g : ℝ × ℝ → ℝ} (hg_c : ContinuousOn g (univ ×ˢ P.E)) :
    (π * (N : ℝ)) * ‖modeProjB hP hN B hg_c‖ ^ 2 ≤
      ∫ q, wtdFn P g q ^ 2 ∂(cylMeasure (N : ℝ) P) := by
  have hlo := hP.lo_pos
  have hwg_c : ContinuousOn (wtdFn P g) (univ ×ˢ P.E) :=
    ((continuousOn_sign_snd hP).mul (hP.φ_smooth.continuous.comp continuous_snd).continuousOn).mul hg_c
  have hnorm_eq : ‖modeProjB hP hN B hg_c‖ ^ 2 =
      ∑ n : B, ∫ y in P.E, (fModeCosRaw N n.1 (wtdFn P g) y ^ 2 + fModeSinRaw N n.1 (wtdFn P g) y ^ 2) := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [withLp_prod_norm_sq, L2E_norm_sq_eq_symE hlo, L2E_norm_sq_eq_symE hlo]
    have hc_m : MemLp (fModeCosRaw N n.1 (wtdFn P g)) 2 (volume.restrict (symE P.lo P.hi)) :=
      continuousOn_memLp_symE hlo ((continuousOn_fModeRaw hN hP hwg_c).2.1 n.1)
    have hs_m : MemLp (fModeSinRaw N n.1 (wtdFn P g)) 2 (volume.restrict (symE P.lo P.hi)) :=
      continuousOn_memLp_symE hlo ((continuousOn_fModeRaw hN hP hwg_c).2.2 n.1)
    change (∫ y in symE P.lo P.hi, ((modeProjB hP hN B hg_c n).ofLp.1 y) ^ 2) +
        (∫ y in symE P.lo P.hi, ((modeProjB hP hN B hg_c n).ofLp.2 y) ^ 2) =
        ∫ y in symE P.lo P.hi, (fModeCosRaw N n.1 (wtdFn P g) y ^ 2 + fModeSinRaw N n.1 (wtdFn P g) y ^ 2)
    rw [integral_add hc_m.integrable_sq hs_m.integrable_sq]
    congr 1
    · exact integral_congr_ae (by filter_upwards [(modeProjB_coeFn hP hN B hg_c n).1] with y hy; rw [hy])
    · exact integral_congr_ae (by filter_upwards [(modeProjB_coeFn hP hN B hg_c n).2] with y hy; rw [hy])
  rw [hnorm_eq]
  exact band_bessel_L2_le hP hN B hB hwg_c

/-- Exact Parseval identity on a band `B ⊆ Icc 1 K`:
`(π * N) * ‖modeProjB B g‖² = ∫ (cylProj N B (wtdFn P g))² ∂cylMeasure`. -/
lemma modeProjB_norm_sq_eq_cylProj {P : Profile} (hP : P.IsStrip) {N K : ℕ} (hN : 1 ≤ N)
    (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K)
    {g : ℝ × ℝ → ℝ} (hg_c : ContinuousOn g (univ ×ˢ P.E)) :
    (π * (N : ℝ)) * ‖modeProjB hP hN B hg_c‖ ^ 2 =
      ∫ q, (cylProj N (B : Set ℕ) (wtdFn P g) q) ^ 2 ∂(cylMeasure (N : ℝ) P) := by
  have hlo := hP.lo_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hpiN : (0 : ℝ) < π * (N : ℝ) := by positivity
  have hwg_c : ContinuousOn (wtdFn P g) (univ ×ˢ P.E) :=
    ((continuousOn_sign_snd hP).mul (hP.φ_smooth.continuous.comp continuous_snd).continuousOn).mul hg_c
  -- On `B ⊆ Icc 1 K`, `0 ∉ B`, so `cylProj N B (wtdFn P g)` is a finite trig sum over `B`!
  have hcyl_eq : ∀ q : ℝ × ℝ,
      cylProj N (B : Set ℕ) (wtdFn P g) q =
        ∑ n ∈ B, (fModeCosRaw N n (wtdFn P g) q.2 * cos ((n : ℝ) * q.1 / (N : ℝ)) +
          fModeSinRaw N n (wtdFn P g) q.2 * sin ((n : ℝ) * q.1 / (N : ℝ))) := fun q => by
    unfold cylProj
    rw [tsum_eq_sum (s := B) (fun n hn => by
      have hnot : n ∉ (B : Set ℕ) := hn
      simp [hnot])]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 (hB hn)).1; omega
    have hmem : n ∈ (B : Set ℕ) := hn
    simp only [hmem, ↓reduceIte, hn0]
    unfold cylModeC cylModeS fModeCosRaw fModeSinRaw; rfl
  have hS_c : ContinuousOn (cylProj N (B : Set ℕ) (wtdFn P g)) (univ ×ˢ P.E) := by
    have hterm_c : ∀ n : ℕ, ContinuousOn (fun q : ℝ × ℝ =>
        fModeCosRaw N n (wtdFn P g) q.2 * cos ((n : ℝ) * q.1 / (N : ℝ)) +
        fModeSinRaw N n (wtdFn P g) q.2 * sin ((n : ℝ) * q.1 / (N : ℝ))) (univ ×ˢ P.E) := fun n =>
      (((continuousOn_fModeRaw hN hP hwg_c).2.1 n).comp continuous_snd.continuousOn
        (fun (p : ℝ × ℝ) (hp : p ∈ (univ : Set ℝ) ×ˢ P.E) => hp.2) |>.mul
        (by fun_prop : Continuous fun q : ℝ × ℝ => cos ((n : ℝ) * q.1 / (N : ℝ))).continuousOn).add
        (((continuousOn_fModeRaw hN hP hwg_c).2.2 n).comp continuous_snd.continuousOn
          (fun (p : ℝ × ℝ) (hp : p ∈ (univ : Set ℝ) ×ˢ P.E) => hp.2) |>.mul
        (by fun_prop : Continuous fun q : ℝ × ℝ => sin ((n : ℝ) * q.1 / (N : ℝ))).continuousOn)
    have hsum_c : ∀ s : Finset ℕ, ContinuousOn (fun q : ℝ × ℝ => ∑ n ∈ s,
        (fModeCosRaw N n (wtdFn P g) q.2 * cos ((n : ℝ) * q.1 / (N : ℝ)) +
         fModeSinRaw N n (wtdFn P g) q.2 * sin ((n : ℝ) * q.1 / (N : ℝ)))) (univ ×ˢ P.E) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert a s' ha ih =>
        simp_rw [Finset.sum_insert ha]; exact (hterm_c a).add ih
    exact (hsum_c B).congr fun q _ => hcyl_eq q
  have hint_S2 : Integrable (fun q => (cylProj N (B : Set ℕ) (wtdFn P g) q) ^ 2) (cylMeasure (N : ℝ) P) :=
    integrable_cylMeasure_of_continuousOn hP hN (hS_c.pow 2)
  have hslice : ∀ y ∈ P.E,
      (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), (cylProj N (B : Set ℕ) (wtdFn P g) (x, y)) ^ 2) =
        (π * (N : ℝ)) * ∑ n : B, (fModeCosRaw N n.1 (wtdFn P g) y ^ 2 + fModeSinRaw N n.1 (wtdFn P g) y ^ 2) := by
    intro y _
    let Sx : ℝ → ℝ := fun x => ∑ n : B,
      (fModeCosRaw N n.1 (wtdFn P g) y * cos ((n.1 : ℝ) * x / (N : ℝ)) +
       fModeSinRaw N n.1 (wtdFn P g) y * sin ((n.1 : ℝ) * x / (N : ℝ)))
    have hSx_eq : ∀ x, cylProj N (B : Set ℕ) (wtdFn P g) (x, y) = Sx x := fun x => by
      rw [hcyl_eq]; exact (Finset.sum_attach B _).symm
    have hSx_c : Continuous Sx := by dsimp only [Sx]; fun_prop
    have h1 : (fun x => (cylProj N (B : Set ℕ) (wtdFn P g) (x, y)) ^ 2) = fun x => ∑ n : B,
        (fModeCosRaw N n.1 (wtdFn P g) y * (Sx x * cos ((n.1 : ℝ) * x / (N : ℝ))) +
         fModeSinRaw N n.1 (wtdFn P g) y * (Sx x * sin ((n.1 : ℝ) * x / (N : ℝ)))) := by
      funext x; rw [hSx_eq, sq]
      conv_lhs => rw [show Sx x = ∑ n : B,
        (fModeCosRaw N n.1 (wtdFn P g) y * cos ((n.1 : ℝ) * x / (N : ℝ)) +
         fModeSinRaw N n.1 (wtdFn P g) y * sin ((n.1 : ℝ) * x / (N : ℝ))) from rfl]
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ => by ring
    rw [h1, intervalIntegral_finset_sum_aux Finset.univ _ (fun n _ =>
      (((hSx_c.mul (by fun_prop : Continuous fun x => cos ((n.1 : ℝ) * x / (N : ℝ)))).const_mul _).add
       ((hSx_c.mul (by fun_prop : Continuous fun x => sin ((n.1 : ℝ) * x / (N : ℝ)))).const_mul _)).intervalIntegrable _ _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hn1 : 1 ≤ n.1 := (Finset.mem_Icc.1 (hB n.2)).1
    have hSc : (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), Sx x * cos ((n.1 : ℝ) * x / (N : ℝ))) =
        (π * (N : ℝ)) * fModeCosRaw N n.1 (wtdFn P g) y := by
      have heq : (fun x => Sx x * cos ((n.1 : ℝ) * x / (N : ℝ))) = fun x => ∑ k : B,
          (fModeCosRaw N k.1 (wtdFn P g) y * (cos ((k.1 : ℝ) * x / (N : ℝ)) * cos ((n.1 : ℝ) * x / (N : ℝ))) +
           fModeSinRaw N k.1 (wtdFn P g) y * (sin ((k.1 : ℝ) * x / (N : ℝ)) * cos ((n.1 : ℝ) * x / (N : ℝ)))) := by
        funext x; dsimp only [Sx]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [heq, intervalIntegral_finset_sum_aux Finset.univ _ (fun k _ =>
        ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _)), Finset.sum_eq_single n]
      · rw [intervalIntegral.integral_add
          ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_cos_mul_cos N hN n.1 n.1 hn1 hn1, ite_eq_left rfl,
          show (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), sin ((n.1 : ℝ) * x / (N : ℝ)) * cos ((n.1 : ℝ) * x / (N : ℝ))) =
            ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), cos ((n.1 : ℝ) * x / (N : ℝ)) * sin ((n.1 : ℝ) * x / (N : ℝ)) from
            intervalIntegral.integral_congr fun _ _ => mul_comm _ _,
          integral_cos_mul_sin N hN n.1 n.1]
        ring
      · intro k _ hne
        have hne1 : k.1 ≠ n.1 := fun h' => hne (Subtype.ext h')
        have hk1 : 1 ≤ k.1 := (Finset.mem_Icc.1 (hB k.2)).1
        rw [intervalIntegral.integral_add
          ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_cos_mul_cos N hN k.1 n.1 hk1 hn1, ite_eq_right hne1,
          show (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), sin ((k.1 : ℝ) * x / (N : ℝ)) * cos ((n.1 : ℝ) * x / (N : ℝ))) =
            ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), cos ((n.1 : ℝ) * x / (N : ℝ)) * sin ((k.1 : ℝ) * x / (N : ℝ)) from
            intervalIntegral.integral_congr fun _ _ => mul_comm _ _,
          integral_cos_mul_sin N hN n.1 k.1]
        ring
      · intro hnot; exact absurd (Finset.mem_univ n) hnot
    have hSs : (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), Sx x * sin ((n.1 : ℝ) * x / (N : ℝ))) =
        (π * (N : ℝ)) * fModeSinRaw N n.1 (wtdFn P g) y := by
      have heq : (fun x => Sx x * sin ((n.1 : ℝ) * x / (N : ℝ))) = fun x => ∑ k : B,
          (fModeCosRaw N k.1 (wtdFn P g) y * (cos ((k.1 : ℝ) * x / (N : ℝ)) * sin ((n.1 : ℝ) * x / (N : ℝ))) +
           fModeSinRaw N k.1 (wtdFn P g) y * (sin ((k.1 : ℝ) * x / (N : ℝ)) * sin ((n.1 : ℝ) * x / (N : ℝ)))) := by
        funext x; dsimp only [Sx]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [heq, intervalIntegral_finset_sum_aux Finset.univ _ (fun k _ =>
        ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _)), Finset.sum_eq_single n]
      · rw [intervalIntegral.integral_add
          ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_cos_mul_sin N hN n.1 n.1,
          integral_sin_mul_sin N hN n.1 n.1 hn1 hn1, ite_eq_left rfl]
        ring
      · intro k _ hne
        have hne1 : k.1 ≠ n.1 := fun h' => hne (Subtype.ext h')
        have hk1 : 1 ≤ k.1 := (Finset.mem_Icc.1 (hB k.2)).1
        rw [intervalIntegral.integral_add
          ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun x => _).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_cos_mul_sin N hN k.1 n.1,
          integral_sin_mul_sin N hN k.1 n.1 hk1 hn1, ite_eq_right hne1]
        ring
      · intro hnot; exact absurd (Finset.mem_univ n) hnot
    have hi1 : IntervalIntegrable (fun x => fModeCosRaw N n.1 (wtdFn P g) y * (Sx x * cos ((n.1 : ℝ) * x / (N : ℝ))))
        volume 0 (2 * π * (N : ℝ)) :=
      ((hSx_c.mul (by fun_prop : Continuous fun x => cos ((n.1 : ℝ) * x / (N : ℝ)))).const_mul _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x => fModeSinRaw N n.1 (wtdFn P g) y * (Sx x * sin ((n.1 : ℝ) * x / (N : ℝ))))
        volume 0 (2 * π * (N : ℝ)) :=
      ((hSx_c.mul (by fun_prop : Continuous fun x => sin ((n.1 : ℝ) * x / (N : ℝ)))).const_mul _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hSc, hSs]
    ring
  have hnorm_eq : ‖modeProjB hP hN B hg_c‖ ^ 2 =
      ∑ n : B, ∫ y in P.E, (fModeCosRaw N n.1 (wtdFn P g) y ^ 2 + fModeSinRaw N n.1 (wtdFn P g) y ^ 2) := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [withLp_prod_norm_sq, L2E_norm_sq_eq_symE hlo, L2E_norm_sq_eq_symE hlo]
    have hc_m : MemLp (fModeCosRaw N n.1 (wtdFn P g)) 2 (volume.restrict (symE P.lo P.hi)) :=
      continuousOn_memLp_symE hlo ((continuousOn_fModeRaw hN hP hwg_c).2.1 n.1)
    have hs_m : MemLp (fModeSinRaw N n.1 (wtdFn P g)) 2 (volume.restrict (symE P.lo P.hi)) :=
      continuousOn_memLp_symE hlo ((continuousOn_fModeRaw hN hP hwg_c).2.2 n.1)
    change (∫ y in symE P.lo P.hi, ((modeProjB hP hN B hg_c n).ofLp.1 y) ^ 2) +
        (∫ y in symE P.lo P.hi, ((modeProjB hP hN B hg_c n).ofLp.2 y) ^ 2) =
        ∫ y in symE P.lo P.hi, (fModeCosRaw N n.1 (wtdFn P g) y ^ 2 + fModeSinRaw N n.1 (wtdFn P g) y ^ 2)
    rw [integral_add hc_m.integrable_sq hs_m.integrable_sq]
    congr 1
    · exact integral_congr_ae (by filter_upwards [(modeProjB_coeFn hP hN B hg_c n).1] with y hy; rw [hy])
    · exact integral_congr_ae (by filter_upwards [(modeProjB_coeFn hP hN B hg_c n).2] with y hy; rw [hy])
  have hterm_int : ∀ n : B, Integrable (fun y => fModeCosRaw N n.1 (wtdFn P g) y ^ 2 + fModeSinRaw N n.1 (wtdFn P g) y ^ 2)
      (volume.restrict P.E) := fun n =>
    (((continuousOn_fModeRaw hN hP hwg_c).2.1 n.1).pow 2 |>.add
      (((continuousOn_fModeRaw hN hP hwg_c).2.2 n.1).pow 2)).integrableOn_compact (isCompact_symE hlo)
  have hsum_int := integrable_and_integral_finset_sum_aux Finset.univ _ (fun n _ => hterm_int n)
  rw [hnorm_eq, ← hsum_int.2, ← integral_const_mul]
  unfold cylMeasure; rw [integral_prod_symm _ hint_S2]
  refine setIntegral_congr_fun (measurableSet_symE hlo) fun y hy => ?_
  rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * (N : ℝ)), hslice y hy]

/-- **Product-rule zero-loss bound on low bands `B` (`n/N ≤ 3/2`) and mode `0`:**
for `U_H` supported on `bandHFinset N K`,
`√(π * N) * ‖modeProjB B (-c_tr * dxFn f_H)‖ ≤ (5/2) * M_c * (√(π * N) * ‖V_H‖)` and
`√(2 * π * N) * ‖modeProj0 (-c_tr * dxFn f_H)‖ ≤ M_c * (√(π * N) * ‖V_H‖)`! -/
lemma modeProj_low_of_high_transport_le {P : Profile} (hP : P.IsStrip)
    {N K r : ℕ} (hN : 1 ≤ N) (hr : 2 ≤ r)
    (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K) (hB_rat : ∀ n ∈ B, (n : ℝ) / (N : ℝ) ≤ 3 / 2)
    {c_tr : ℝ × ℝ → ℝ} {M_c : ℝ} (hMc : 0 ≤ M_c)
    (hc_per : PerX (N : ℝ) c_tr) (hc_cd : ContDiffOn ℝ (1 : ℕ) c_tr (univ ×ˢ P.E))
    (hc_bd : ∀ p : ℝ × ℝ, p.2 ∈ P.E → |c_tr p| ≤ M_c ∧ |dxFn c_tr p| ≤ M_c)
    (U_H : FullGalH P.lo P.hi K r)
    (hU_supp : U_H.1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ bandHFinset N K → U_H.2 n = 0)
    (hg_c : ContinuousOn (fun p => -c_tr p * dxFn (fullGalSynth N K r U_H) p) (univ ×ˢ P.E)) :
    let V_H := fullGalToModeVec hP K r (bandHFinset N K) (bandHFinset_subset_Icc N K) U_H
    √(π * (N : ℝ)) * ‖modeProjB hP hN B hg_c‖ ≤ (5 / 2 : ℝ) * M_c * (√(π * (N : ℝ)) * ‖V_H‖) ∧
    √(2 * π * (N : ℝ)) * ‖modeProj0 hP hN hg_c‖ ≤ M_c * (√(π * (N : ℝ)) * ‖V_H‖) := by
  intro V_H
  have hlo := hP.lo_pos
  have hr1 : 1 ≤ r := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hpiN : (0 : ℝ) < π * (N : ℝ) := by positivity
  let fH := fullGalSynth N K r U_H
  let wH := wtdFn P fH
  let g := fun p => -c_tr p * dxFn fH p
  let h1 : ℝ × ℝ → ℝ := fun p => c_tr p * wH p
  let h2 : ℝ × ℝ → ℝ := fun p => dxFn c_tr p * wH p
  have hfH_cd : ContDiffOn ℝ (1 : ℕ) fH (univ ×ˢ P.E) :=
    (fullGalSynth_contDiffOn hP (N := N) (K := K) (r := r) hr U_H).of_le
      (by exact_mod_cast (show 1 ≤ r - 1 by omega))
  have hwH_c : ContinuousOn wH (univ ×ˢ P.E) :=
    ((continuousOn_sign_snd hP).mul (hP.φ_smooth.continuous.comp continuous_snd).continuousOn).mul
      (fullGalSynth_continuousOn hP hr1 U_H)
  have hh1_c : ContinuousOn h1 (univ ×ˢ P.E) := hc_cd.continuousOn.mul hwH_c
  have hdx_c_cont : ContinuousOn (dxFn c_tr) (univ ×ˢ P.E) := by
    have hf1 : ContinuousOn (fun p => fderivWithin ℝ c_tr (univ ×ˢ P.E) p (1, 0)) (univ ×ˢ P.E) :=
      ((hc_cd.continuousOn_fderivWithin (uniqueDiffOn_univ_prod_E hP) (by norm_num)).clm_apply continuousOn_const)
    refine hf1.congr fun p hp => ?_
    have hfd := (hc_cd.differentiableOn (by norm_num) p hp).hasFDerivWithinAt
    have hmap : Set.MapsTo (fun x : ℝ => (x, p.2)) univ (univ ×ˢ P.E) := fun _ _ => ⟨trivial, hp.2⟩
    have hcomp := hfd.comp p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)).hasFDerivAt.hasFDerivWithinAt hmap
    have hline : HasDerivAt (fun x : ℝ => c_tr (x, p.2))
        (fderivWithin ℝ c_tr (univ ×ˢ P.E) p (1, 0)) p.1 := by
      simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using (hcomp.hasFDerivAt Filter.univ_mem).hasDerivAt
    exact hline.deriv
  have hh2_c : ContinuousOn h2 (univ ×ˢ P.E) := hdx_c_cont.mul hwH_c
  have hh1_per : PerX (N : ℝ) h1 := fun p => by
    dsimp only [h1, wH, wtdFn]; rw [hc_per p]
    exact congrArg (c_tr p * ·) (congrArg (Real.sign p.2 * P.φ p.2 * ·) (fullGalSynth_perX hN U_H p))
  have hwg_prod_rule : ∀ y ∈ P.E, ∀ x : ℝ, wtdFn P g (x, y) = -dxFn h1 (x, y) + h2 (x, y) := fun y hy x => by
    have hc_y : HasDerivAt (fun t => c_tr (t, y)) (dxFn c_tr (x, y)) x := by
      have hcd_y : ContDiff ℝ (1 : ℕ) (fun t => c_tr (t, y)) := by
        rw [← contDiffOn_univ]
        exact hc_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ => ⟨trivial, hy⟩)
      exact (hcd_y.differentiable (by norm_num) x).hasDerivAt
    have hw_y : HasDerivAt (fun t => wH (t, y)) (Real.sign y * P.φ y * dxFn fH (x, y)) x := by
      have hcd_y : ContDiff ℝ (1 : ℕ) (fun t => fH (t, y)) := by
        rw [← contDiffOn_univ]
        exact hfH_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ => ⟨trivial, hy⟩)
      exact ((hcd_y.differentiable (by norm_num) x).hasDerivAt).const_mul (Real.sign y * P.φ y)
    have hmul_d : dxFn h1 (x, y) = dxFn c_tr (x, y) * wH (x, y) +
        c_tr (x, y) * (Real.sign y * P.φ y * dxFn fH (x, y)) := (hc_y.mul hw_y).deriv
    dsimp only [wtdFn, g, h2]; rw [hmul_d]; ring
  have hwH_L2_eq : (∫ q, wH q ^ 2 ∂(cylMeasure (N : ℝ) P)) = (π * (N : ℝ)) * ‖V_H‖ ^ 2 :=
    band_wtdFn_L2_sq_of_supp hP hN hr1 (bandHFinset N K) (bandHFinset_subset_Icc N K) U_H hU_supp
  have hL2_h : ∀ (h : ℝ × ℝ → ℝ), ContinuousOn h (univ ×ˢ P.E) →
      (∀ p : ℝ × ℝ, p.2 ∈ P.E → |h p| ≤ M_c * |wH p|) →
      (∫ q, h q ^ 2 ∂(cylMeasure (N : ℝ) P)) ≤ M_c ^ 2 * ((π * (N : ℝ)) * ‖V_H‖ ^ 2) := fun h hh_c hh_bd => by
    rw [← hwH_L2_eq, ← integral_const_mul]
    refine integral_mono_ae (integrable_cylMeasure_of_continuousOn hP hN (hh_c.pow 2))
      ((integrable_cylMeasure_of_continuousOn hP hN (hwH_c.pow 2)).const_mul _) ?_
    have hcyl : cylMeasure (N : ℝ) P = volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ P.E) := by
      unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [hcyl]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
    simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hh_bd q hq.2) 2
  have hh1_y_cd : ∀ y ∈ P.E, ContDiff ℝ (1 : ℕ) (fun x => h1 (x, y)) := fun y hy => by
    rw [← contDiffOn_univ]
    exact (hc_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ => ⟨trivial, hy⟩)).mul
      ((contDiffOn_const (c := Real.sign y * P.φ y)).mul
        (hfH_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ => ⟨trivial, hy⟩)))
  constructor
  · -- Band `B`: `‖modeProjB B g‖ ≤ (3/2) * ‖V1‖ + ‖V2‖`!
    let V1 : ModeVec P B := WithLp.toLp 2 fun n : B => WithLp.toLp 2
      (-((continuousOn_memLp_symE hlo ((continuousOn_fModeRaw hN hP hh1_c).2.2 n.1)).toLp _),
        (continuousOn_memLp_symE hlo ((continuousOn_fModeRaw hN hP hh1_c).2.1 n.1)).toLp _)
    let V2 : ModeVec P B := WithLp.toLp 2 fun n : B => WithLp.toLp 2
      ((continuousOn_memLp_symE hlo ((continuousOn_fModeRaw hN hP hh2_c).2.1 n.1)).toLp _,
       (continuousOn_memLp_symE hlo ((continuousOn_fModeRaw hN hP hh2_c).2.2 n.1)).toLp _)
    have hV_split : ∀ n : B, modeProjB hP hN B hg_c n = ((n.1 : ℝ) / (N : ℝ)) • V1 n + V2 n := fun n => by
      have hc_id : ∀ y ∈ P.E,
          fModeCosRaw N n.1 (wtdFn P g) y =
            -((n.1 : ℝ) / (N : ℝ)) * fModeSinRaw N n.1 h1 y + fModeCosRaw N n.1 h2 y := fun y hy => by
        have hibp := (fMode_dxFn_periodic hN hh1_per (hh1_y_cd y hy)).2 n.1
        have hdx_c : Continuous (fun x => dxFn h1 (x, y)) := (hh1_y_cd y hy).continuous_deriv (by norm_num)
        have hh2_x : Continuous (fun x => h2 (x, y)) :=
          hh2_c.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => ⟨trivial, hy⟩)
        have hcos_c : Continuous (fun x => cos ((n.1 : ℝ) * x / (N : ℝ))) := by fun_prop
        have hi1 : IntervalIntegrable (fun x => -(dxFn h1 (x, y) * cos ((n.1 : ℝ) * x / (N : ℝ))))
            volume 0 (2 * π * (N : ℝ)) := (hdx_c.mul hcos_c).neg.intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun x => h2 (x, y) * cos ((n.1 : ℝ) * x / (N : ℝ)))
            volume 0 (2 * π * (N : ℝ)) := (hh2_x.mul hcos_c).intervalIntegrable _ _
        unfold fModeCosRaw
        have hcongr : (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), wtdFn P g (x, y) * cos ((n.1 : ℝ) * x / (N : ℝ))) =
            ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)),
              (-(dxFn h1 (x, y) * cos ((n.1 : ℝ) * x / (N : ℝ))) + h2 (x, y) * cos ((n.1 : ℝ) * x / (N : ℝ))) :=
          intervalIntegral.integral_congr fun x _ => by rw [hwg_prod_rule y hy x]; ring
        rw [hcongr, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_neg]
        have h1' : (π * (N : ℝ))⁻¹ * (-(∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), dxFn h1 (x, y) * cos ((n.1 : ℝ) * x / (N : ℝ))) +
            ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), h2 (x, y) * cos ((n.1 : ℝ) * x / (N : ℝ))) =
            -fModeCosRaw N n.1 (dxFn h1) y + fModeCosRaw N n.1 h2 y := by unfold fModeCosRaw; ring
        rw [h1', hibp.1]; unfold fModeSinRaw fModeCosRaw; ring
      have hs_id : ∀ y ∈ P.E,
          fModeSinRaw N n.1 (wtdFn P g) y =
            ((n.1 : ℝ) / (N : ℝ)) * fModeCosRaw N n.1 h1 y + fModeSinRaw N n.1 h2 y := fun y hy => by
        have hibp := (fMode_dxFn_periodic hN hh1_per (hh1_y_cd y hy)).2 n.1
        have hdx_c : Continuous (fun x => dxFn h1 (x, y)) := (hh1_y_cd y hy).continuous_deriv (by norm_num)
        have hh2_x : Continuous (fun x => h2 (x, y)) :=
          hh2_c.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => ⟨trivial, hy⟩)
        have hsin_c : Continuous (fun x => sin ((n.1 : ℝ) * x / (N : ℝ))) := by fun_prop
        have hi1 : IntervalIntegrable (fun x => -(dxFn h1 (x, y) * sin ((n.1 : ℝ) * x / (N : ℝ))))
            volume 0 (2 * π * (N : ℝ)) := (hdx_c.mul hsin_c).neg.intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun x => h2 (x, y) * sin ((n.1 : ℝ) * x / (N : ℝ)))
            volume 0 (2 * π * (N : ℝ)) := (hh2_x.mul hsin_c).intervalIntegrable _ _
        unfold fModeSinRaw
        have hcongr : (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), wtdFn P g (x, y) * sin ((n.1 : ℝ) * x / (N : ℝ))) =
            ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)),
              (-(dxFn h1 (x, y) * sin ((n.1 : ℝ) * x / (N : ℝ))) + h2 (x, y) * sin ((n.1 : ℝ) * x / (N : ℝ))) :=
          intervalIntegral.integral_congr fun x _ => by rw [hwg_prod_rule y hy x]; ring
        rw [hcongr, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_neg]
        have h1' : (π * (N : ℝ))⁻¹ * (-(∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), dxFn h1 (x, y) * sin ((n.1 : ℝ) * x / (N : ℝ))) +
            ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), h2 (x, y) * sin ((n.1 : ℝ) * x / (N : ℝ))) =
            -fModeSinRaw N n.1 (dxFn h1) y + fModeSinRaw N n.1 h2 y := by unfold fModeSinRaw; ring
        rw [h1', hibp.2]; unfold fModeCosRaw fModeSinRaw; ring
      apply WithLp.ofLp_injective; apply Prod.ext
      · apply Lp.ext
        filter_upwards [ae_restrict_mem (measurableSet_symE hlo), (modeProjB_coeFn hP hN B hg_c n).1,
          Lp.coeFn_add (((n.1 : ℝ) / (N : ℝ)) • (V1 n).ofLp.1) (V2 n).ofLp.1,
          Lp.coeFn_smul ((n.1 : ℝ) / (N : ℝ)) (V1 n).ofLp.1,
          Lp.coeFn_neg ((continuousOn_memLp_symE hlo ((continuousOn_fModeRaw hN hP hh1_c).2.2 n.1)).toLp _),
          MemLp.coeFn_toLp (continuousOn_memLp_symE hlo ((continuousOn_fModeRaw hN hP hh1_c).2.2 n.1)),
          MemLp.coeFn_toLp (continuousOn_memLp_symE hlo ((continuousOn_fModeRaw hN hP hh2_c).2.1 n.1))]
          with y hy hgc hadd hsm hneg h1s h2c
        change ((modeProjB hP hN B hg_c n).ofLp.1 : ℝ → ℝ) y =
          ((((n.1 : ℝ) / (N : ℝ)) • (V1 n).ofLp.1 + (V2 n).ofLp.1 : L2E P.lo P.hi) : ℝ → ℝ) y
        rw [hgc, hc_id y hy, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul]
        dsimp only [V1, V2, WithLp.ofLp_toLp]
        rw [hneg, Pi.neg_apply, h1s, h2c]; ring
      · apply Lp.ext
        filter_upwards [ae_restrict_mem (measurableSet_symE hlo), (modeProjB_coeFn hP hN B hg_c n).2,
          Lp.coeFn_add (((n.1 : ℝ) / (N : ℝ)) • (V1 n).ofLp.2) (V2 n).ofLp.2,
          Lp.coeFn_smul ((n.1 : ℝ) / (N : ℝ)) (V1 n).ofLp.2,
          MemLp.coeFn_toLp (continuousOn_memLp_symE hlo ((continuousOn_fModeRaw hN hP hh1_c).2.1 n.1)),
          MemLp.coeFn_toLp (continuousOn_memLp_symE hlo ((continuousOn_fModeRaw hN hP hh2_c).2.2 n.1))]
          with y hy hgs hadd hsm h1c h2s
        change ((modeProjB hP hN B hg_c n).ofLp.2 : ℝ → ℝ) y =
          ((((n.1 : ℝ) / (N : ℝ)) • (V1 n).ofLp.2 + (V2 n).ofLp.2 : L2E P.lo P.hi) : ℝ → ℝ) y
        rw [hgs, hs_id y hy, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul]
        dsimp only [V1, V2, WithLp.ofLp_toLp]
        rw [h1c, h2s]
    let V1_sc : ModeVec P B := WithLp.toLp 2 fun n : B => ((n.1 : ℝ) / (N : ℝ)) • V1 n
    have hG_eq : modeProjB hP hN B hg_c = V1_sc + V2 := by
      apply WithLp.ofLp_injective; funext n; exact hV_split n
    have hV1sc_le : ‖V1_sc‖ ≤ (3 / 2 : ℝ) * ‖V1‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      dsimp only [V1_sc, WithLp.ofLp_toLp]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hB_rat n.1 n.2) 2) (sq_nonneg _)
    have hV1_le : (π * (N : ℝ)) * ‖V1‖ ^ 2 ≤ M_c ^ 2 * ((π * (N : ℝ)) * ‖V_H‖ ^ 2) := by
      have hV1_sq : ‖V1‖ ^ 2 = ∑ n : B, ∫ y in P.E, (fModeCosRaw N n.1 h1 y ^ 2 + fModeSinRaw N n.1 h1 y ^ 2) := by
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [withLp_prod_norm_sq]; dsimp only [V1, WithLp.ofLp_toLp]
        rw [norm_neg, L2E_norm_sq_eq_symE hlo, L2E_norm_sq_eq_symE hlo]
        have h1c_m := continuousOn_memLp_symE hlo ((continuousOn_fModeRaw hN hP hh1_c).2.1 n.1)
        have h1s_m := continuousOn_memLp_symE hlo ((continuousOn_fModeRaw hN hP hh1_c).2.2 n.1)
        change (∫ y in symE P.lo P.hi, ((h1s_m.toLp _ : L2E P.lo P.hi) y) ^ 2) +
            (∫ y in symE P.lo P.hi, ((h1c_m.toLp _ : L2E P.lo P.hi) y) ^ 2) =
            ∫ y in symE P.lo P.hi, (fModeCosRaw N n.1 h1 y ^ 2 + fModeSinRaw N n.1 h1 y ^ 2)
        rw [integral_add h1c_m.integrable_sq h1s_m.integrable_sq, add_comm]
        congr 1
        · exact integral_congr_ae (by filter_upwards [h1c_m.coeFn_toLp] with y hy; rw [hy])
        · exact integral_congr_ae (by filter_upwards [h1s_m.coeFn_toLp] with y hy; rw [hy])
      rw [hV1_sq]
      exact (band_bessel_L2_le hP hN B hB hh1_c).trans (hL2_h h1 hh1_c fun p hp => by
        dsimp only [h1]; rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hc_bd p hp).1 (abs_nonneg _))
    have hV2_le : (π * (N : ℝ)) * ‖V2‖ ^ 2 ≤ M_c ^ 2 * ((π * (N : ℝ)) * ‖V_H‖ ^ 2) := by
      have hV2_sq : ‖V2‖ ^ 2 = ∑ n : B, ∫ y in P.E, (fModeCosRaw N n.1 h2 y ^ 2 + fModeSinRaw N n.1 h2 y ^ 2) := by
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [withLp_prod_norm_sq]; dsimp only [V2, WithLp.ofLp_toLp]
        rw [L2E_norm_sq_eq_symE hlo, L2E_norm_sq_eq_symE hlo]
        have h2c_m := continuousOn_memLp_symE hlo ((continuousOn_fModeRaw hN hP hh2_c).2.1 n.1)
        have h2s_m := continuousOn_memLp_symE hlo ((continuousOn_fModeRaw hN hP hh2_c).2.2 n.1)
        change (∫ y in symE P.lo P.hi, ((h2c_m.toLp _ : L2E P.lo P.hi) y) ^ 2) +
            (∫ y in symE P.lo P.hi, ((h2s_m.toLp _ : L2E P.lo P.hi) y) ^ 2) =
            ∫ y in symE P.lo P.hi, (fModeCosRaw N n.1 h2 y ^ 2 + fModeSinRaw N n.1 h2 y ^ 2)
        rw [integral_add h2c_m.integrable_sq h2s_m.integrable_sq]
        congr 1
        · exact integral_congr_ae (by filter_upwards [h2c_m.coeFn_toLp] with y hy; rw [hy])
        · exact integral_congr_ae (by filter_upwards [h2s_m.coeFn_toLp] with y hy; rw [hy])
      rw [hV2_sq]
      exact (band_bessel_L2_le hP hN B hB hh2_c).trans (hL2_h h2 hh2_c fun p hp => by
        dsimp only [h2]; rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hc_bd p hp).2 (abs_nonneg _))
    have hV1_n : ‖V1‖ ≤ M_c * ‖V_H‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [mul_pow]; exact le_of_mul_le_mul_left (by linarith) hpiN
    have hV2_n : ‖V2‖ ≤ M_c * ‖V_H‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [mul_pow]; exact le_of_mul_le_mul_left (by linarith) hpiN
    have htot_n : ‖modeProjB hP hN B hg_c‖ ≤ (5 / 2 : ℝ) * M_c * ‖V_H‖ := by
      rw [hG_eq]
      calc ‖V1_sc + V2‖ ≤ ‖V1_sc‖ + ‖V2‖ := norm_add_le _ _
        _ ≤ (3 / 2 : ℝ) * ‖V1‖ + ‖V2‖ := add_le_add hV1sc_le le_rfl
        _ ≤ (3 / 2 : ℝ) * (M_c * ‖V_H‖) + M_c * ‖V_H‖ := by linarith
        _ = (5 / 2 : ℝ) * M_c * ‖V_H‖ := by ring
    calc √(π * (N : ℝ)) * ‖modeProjB hP hN B hg_c‖
        ≤ √(π * (N : ℝ)) * ((5 / 2 : ℝ) * M_c * ‖V_H‖) := mul_le_mul_of_nonneg_left htot_n (Real.sqrt_nonneg _)
      _ = (5 / 2 : ℝ) * M_c * (√(π * (N : ℝ)) * ‖V_H‖) := by ring
  · -- Mode `0`: `fMode0Raw N (dxFn h1) = 0`, so `modeProj0 g = modeProj0 (h2)`!
    have h0_eq : ∀ y ∈ P.E, fMode0Raw N (wtdFn P g) y = fMode0Raw N h2 y := fun y hy => by
      have hdx0 : fMode0Raw N (dxFn h1) y = 0 := (fMode_dxFn_periodic hN hh1_per (hh1_y_cd y hy)).1
      have hdx_c : Continuous (fun x => dxFn h1 (x, y)) := (hh1_y_cd y hy).continuous_deriv (by norm_num)
      have hh2_x : Continuous (fun x => h2 (x, y)) :=
        hh2_c.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => ⟨trivial, hy⟩)
      unfold fMode0Raw
      have hcongr : (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), wtdFn P g (x, y)) =
          ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), (-dxFn h1 (x, y) + h2 (x, y)) :=
        intervalIntegral.integral_congr fun x _ => hwg_prod_rule y hy x
      have hi1 : IntervalIntegrable (fun x => -dxFn h1 (x, y)) volume 0 (2 * π * (N : ℝ)) :=
        hdx_c.neg.intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x => h2 (x, y)) volume 0 (2 * π * (N : ℝ)) :=
        hh2_x.intervalIntegrable _ _
      rw [hcongr, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_neg]
      have h1' : (2 * π * (N : ℝ))⁻¹ * (-(∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), dxFn h1 (x, y)) +
          ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), h2 (x, y)) = -fMode0Raw N (dxFn h1) y + fMode0Raw N h2 y := by
        unfold fMode0Raw; ring
      rw [h1', hdx0]; unfold fMode0Raw; ring
    have hsq : (2 * π * (N : ℝ)) * ‖modeProj0 hP hN hg_c‖ ^ 2 ≤ M_c ^ 2 * ((π * (N : ℝ)) * ‖V_H‖ ^ 2) := by
      -- Bound `(2πN) * ∫ (fMode0Raw N h2)² ≤ ∫ h2²` directly by Cauchy-Schwarz (same as `modeProj0_norm_le_L2`):
      have h2piN : (0 : ℝ) < 2 * π * (N : ℝ) := by positivity
      have hint_h2 : Integrable (fun q => h2 q ^ 2) (cylMeasure (N : ℝ) P) :=
        integrable_cylMeasure_of_continuousOn hP hN (hh2_c.pow 2)
      have hpt : ∀ y ∈ P.E, (2 * π * (N : ℝ)) * fMode0Raw N h2 y ^ 2 ≤
          ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), h2 (x, y) ^ 2 := fun y hy => by
        have hx : Continuous (fun x => h2 (x, y)) :=
          hh2_c.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => ⟨trivial, hy⟩)
        set c0 := fMode0Raw N h2 y
        have hnn : 0 ≤ ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), (h2 (x, y) - c0) ^ 2 :=
          intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _
        have hexp : (fun x => (h2 (x, y) - c0) ^ 2) = fun x => (h2 (x, y) ^ 2 - 2 * c0 * h2 (x, y)) + c0 ^ 2 := by
          funext x; ring
        have hi1 : IntervalIntegrable (fun x => h2 (x, y) ^ 2) volume 0 (2 * π * (N : ℝ)) := (hx.pow 2).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun x => 2 * c0 * h2 (x, y)) volume 0 (2 * π * (N : ℝ)) := (hx.const_mul _).intervalIntegrable _ _
        have hi3 : IntervalIntegrable (fun _ => c0 ^ 2) volume 0 (2 * π * (N : ℝ)) := continuous_const.intervalIntegrable _ _
        have hint_w : (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), h2 (x, y)) = (2 * π * (N : ℝ)) * c0 := by
          dsimp only [c0, fMode0Raw]; field_simp [h2piN.ne']
        rw [hexp, intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
          intervalIntegral.integral_const_mul, hint_w, intervalIntegral.integral_const] at hnn
        simp only [sub_zero, smul_eq_mul] at hnn; linarith
      rw [L2E_norm_sq_eq_symE hlo]
      have heq : (∫ y in symE P.lo P.hi, ((modeProj0 hP hN hg_c : L2E P.lo P.hi) y) ^ 2) =
          ∫ y in P.E, fMode0Raw N h2 y ^ 2 :=
        integral_congr_ae (by
          filter_upwards [ae_restrict_mem (measurableSet_symE hlo), modeProj0_coeFn hP hN hg_c] with y hy h1'
          rw [h1', h0_eq y hy])
      rw [heq, ← integral_const_mul]
      have hint_l : IntegrableOn (fun y => (2 * π * (N : ℝ)) * fMode0Raw N h2 y ^ 2) P.E volume :=
        ((((continuousOn_fModeRaw hN hP hh2_c).1).pow 2).const_mul _).integrableOn_compact (isCompact_symE hlo)
      have hint_r : IntegrableOn (fun y => ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), h2 (x, y) ^ 2) P.E volume :=
        hint_h2.integral_prod_right.congr (Eventually.of_forall fun _ =>
          (intervalIntegral.integral_of_le (by positivity)).symm)
      have hmono := setIntegral_mono_on hint_l hint_r (measurableSet_symE hlo) hpt
      have hrhs : (∫ y in P.E, ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), h2 (x, y) ^ 2) =
          ∫ q, h2 q ^ 2 ∂(cylMeasure (N : ℝ) P) := by
        unfold cylMeasure; rw [integral_prod_symm _ hint_h2]
        exact setIntegral_congr_fun (measurableSet_symE hlo) fun _ _ => intervalIntegral.integral_of_le (by positivity)
      rw [hrhs] at hmono
      exact hmono.trans (hL2_h h2 hh2_c fun p hp => by
        dsimp only [h2]; rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hc_bd p hp).2 (abs_nonneg _))
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hpiN.le]
    linarith

/-- Low-band Bernstein bound: for `U_B` supported on `B ⊆ Icc 1 K` with `n / N ≤ 3/2`,
`∫ (dxFn (wtdFn P (fullGalSynth U_B)))² ≤ (3/2)² * (π * N) * ‖V_B‖²`. -/
lemma band_low_dx_wtdFn_L2_le {P : Profile} (hP : P.IsStrip)
    {N K r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K) (hB_rat : ∀ n ∈ B, (n : ℝ) / (N : ℝ) ≤ 3 / 2)
    (U_B : FullGalH P.lo P.hi K r)
    (hU_supp : U_B.1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ B → U_B.2 n = 0) :
    (∫ q, dxFn (wtdFn P (fullGalSynth N K r U_B)) q ^ 2 ∂(cylMeasure (N : ℝ) P)) ≤
      (3 / 2 : ℝ) ^ 2 * ((π * (N : ℝ)) * ‖fullGalToModeVec hP K r B hB U_B‖ ^ 2) := by
  have hlo := hP.lo_pos
  have hpiN : (0 : ℝ) < π * (N : ℝ) := by positivity
  let U_dx := fullGalDxCLM N K r U_B
  have hdx_supp : U_dx.1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ B → U_dx.2 n = 0 := by
    refine ⟨rfl, fun n hn => ?_⟩
    have hz := hU_supp.2 n hn
    change (((n.1 : ℝ) / (N : ℝ)) • (U_B.2 n).2, (-((n.1 : ℝ) / (N : ℝ))) • (U_B.2 n).1) = 0
    rw [hz]; simp
  have hpt : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      dxFn (wtdFn P (fullGalSynth N K r U_B)) q = wtdFn P (fullGalSynth N K r U_dx) q := fun q hq => by
    dsimp only [dxFn, wtdFn]
    rw [deriv_const_mul_field (Real.sign q.2 * P.φ q.2)]
    exact congrArg (Real.sign q.2 * P.φ q.2 * ·) (dxFn_fullGalSynth hlo hr U_B hq)
  have hcyl : cylMeasure (N : ℝ) P = volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ P.E) := by
    unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hint_eq : (∫ q, dxFn (wtdFn P (fullGalSynth N K r U_B)) q ^ 2 ∂(cylMeasure (N : ℝ) P)) =
      ∫ q, wtdFn P (fullGalSynth N K r U_dx) q ^ 2 ∂(cylMeasure (N : ℝ) P) := by
    refine integral_congr_ae ?_
    rw [hcyl]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
    rw [hpt q hq.2]
  rw [hint_eq, band_wtdFn_L2_sq_of_supp hP hN hr B hB U_dx hdx_supp]
  have hnorm_le : ‖fullGalToModeVec hP K r B hB U_dx‖ ^ 2 ≤
      (3 / 2 : ℝ) ^ 2 * ‖fullGalToModeVec hP K r B hB U_B‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [withLp_prod_norm_sq, withLp_prod_norm_sq]
    have h1 : ‖(fullGalToModeVec hP K r B hB U_dx n).ofLp.1‖ =
        ((n.1 : ℝ) / (N : ℝ)) * ‖wtdH1DCLM hP r (U_B.2 ⟨n.1, hB n.2⟩).2‖ := by
      change ‖wtdH1DCLM hP r (((n.1 : ℝ) / (N : ℝ)) • (U_B.2 ⟨n.1, hB n.2⟩).2)‖ = _
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h2 : ‖(fullGalToModeVec hP K r B hB U_dx n).ofLp.2‖ =
        ((n.1 : ℝ) / (N : ℝ)) * ‖wtdH1DCLM hP r (U_B.2 ⟨n.1, hB n.2⟩).1‖ := by
      change ‖wtdH1DCLM hP r ((-((n.1 : ℝ) / (N : ℝ))) • (U_B.2 ⟨n.1, hB n.2⟩).1)‖ = _
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    rw [h1, h2, mul_pow, mul_pow]
    have hsq : ((n.1 : ℝ) / (N : ℝ)) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hB_rat n.1 n.2) 2
    change _ ≤ (3 / 2 : ℝ) ^ 2 * (‖wtdH1DCLM hP r (U_B.2 ⟨n.1, hB n.2⟩).1‖ ^ 2 +
      ‖wtdH1DCLM hP r (U_B.2 ⟨n.1, hB n.2⟩).2‖ ^ 2)
    nlinarith [sq_nonneg ‖wtdH1DCLM hP r (U_B.2 ⟨n.1, hB n.2⟩).1‖,
      sq_nonneg ‖wtdH1DCLM hP r (U_B.2 ⟨n.1, hB n.2⟩).2‖]
  nlinarith

/-- Self-transport bound on `modeProjB (bandHFinset N K)` requiring ONLY `CmLe S.P 2 c_tr M_c2`
(drops `hg_hm` via `fullGalInclCLM` to `r = 2` + `hmLeRaw_mul_cm`!). -/
lemma high_self_transport_modeProjB_le {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ C_U C_nl : ℝ, 0 < C_U ∧ 0 < C_nl ∧
      ∀ {N K r : ℕ} (hN : 1 ≤ N), 2 ≤ r → ∀ {lamf : ℝ} (hlamf : 0 < lamf)
        {c_tr : ℝ × ℝ → ℝ} {M_c M_c2 : ℝ}, 0 ≤ M_c → 0 ≤ M_c2 →
        PerX (N : ℝ) c_tr → CmLe S.P 2 c_tr M_c2 →
        (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → |c_tr p| ≤ M_c ∧ |dxFn c_tr p| ≤ M_c) →
        ∀ (U_H : FullGalH S.P.lo S.P.hi K r),
        (U_H.1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ bandHFinset N K → U_H.2 n = 0) →
        ∀ (hg_c : ContinuousOn (fun p => -c_tr p * dxFn (fullGalSynth N K r U_H) p) (univ ×ˢ S.P.E)),
        let B := bandHFinset N K
        let hB := bandHFinset_subset_Icc N K
        let V_H := fullGalToModeVec hS.strip K r B hB U_H
        |⟪modeProjB hS.strip hN B hg_c, bandCoercOpH hS (K := K) hN hlamf V_H⟫| ≤
          (C_U + C_nl / lamf) * M_c * ‖V_H‖ ^ 2 := by
  obtain ⟨C_U, C_nl, hCU, hCnl, hCore⟩ := high_self_transport_inner_le hS
  refine ⟨C_U, C_nl, hCU, hCnl, ?_⟩
  intro N K r hN hr lamf hlamf c_tr M_c M_c2 hMc hMc2 hc_per hc_cm2 hc_bd U_H hU_supp hg_c B hB V_H
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  let U_H2 : FullGalH S.P.lo S.P.hi K 2 := fullGalInclCLM hlo hlt K hr U_H
  have hsyn_eq : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → fullGalSynth N K 2 U_H2 q = fullGalSynth N K r U_H q :=
    fun q hq => fullGalSynth_inclCLM hlo hlt (show 1 ≤ 2 by omega) hr U_H hq
  have hdx_eq : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
      dxFn (fullGalSynth N K 2 U_H2) q = dxFn (fullGalSynth N K r U_H) q := fun q hq => by
    rw [dxFn_fullGalSynth hlo (show 1 ≤ 2 by omega) U_H2 hq, dxFn_fullGalSynth hlo (by omega) U_H hq]
    have hcomm : fullGalDxCLM N K 2 U_H2 = fullGalInclCLM hlo hlt K hr (fullGalDxCLM N K r U_H) := by
      apply Prod.ext
      · change 0 = H1D.inclCLM hlo hlt hr 0; simp
      · funext n; apply Prod.ext
        · change ((n.1 : ℝ) / (N : ℝ)) • H1D.inclCLM hlo hlt hr (U_H.2 n).2 =
            H1D.inclCLM hlo hlt hr (((n.1 : ℝ) / (N : ℝ)) • (U_H.2 n).2)
          exact (map_smul _ _ _).symm
        · change (-((n.1 : ℝ) / (N : ℝ))) • H1D.inclCLM hlo hlt hr (U_H.2 n).1 =
            H1D.inclCLM hlo hlt hr ((-((n.1 : ℝ) / (N : ℝ))) • (U_H.2 n).1)
          exact (map_smul _ _ _).symm
    rw [hcomm]
    exact fullGalSynth_inclCLM hlo hlt (N := N) (show 1 ≤ 2 by omega) hr (fullGalDxCLM N K r U_H) hq
  have hV_eq : fullGalToModeVec hP K 2 B hB U_H2 = V_H := by
    apply WithLp.ofLp_injective; funext n; apply WithLp.ofLp_injective; apply Prod.ext
    · apply Lp.ext
      filter_upwards [ae_restrict_mem (measurableSet_symE hlo),
        wtdH1DCLM_coeFn hP 2 (U_H2.2 ⟨n.1, hB n.2⟩).1,
        wtdH1DCLM_coeFn hP r (U_H.2 ⟨n.1, hB n.2⟩).1] with y hy h1 h2
      change ((wtdH1DCLM hP 2 (U_H2.2 ⟨n.1, hB n.2⟩).1 : L2E S.P.lo S.P.hi) : ℝ → ℝ) y =
        ((wtdH1DCLM hP r (U_H.2 ⟨n.1, hB n.2⟩).1 : L2E S.P.lo S.P.hi) : ℝ → ℝ) y
      rw [h1, h2]; congr 1
      exact (H1D.inclCLM_derivRep hlo hlt hr (U_H.2 ⟨n.1, hB n.2⟩).1 0 (Nat.zero_le 2)).2 (by omega) y hy
    · apply Lp.ext
      filter_upwards [ae_restrict_mem (measurableSet_symE hlo),
        wtdH1DCLM_coeFn hP 2 (U_H2.2 ⟨n.1, hB n.2⟩).2,
        wtdH1DCLM_coeFn hP r (U_H.2 ⟨n.1, hB n.2⟩).2] with y hy h1 h2
      change ((wtdH1DCLM hP 2 (U_H2.2 ⟨n.1, hB n.2⟩).2 : L2E S.P.lo S.P.hi) : ℝ → ℝ) y =
        ((wtdH1DCLM hP r (U_H.2 ⟨n.1, hB n.2⟩).2 : L2E S.P.lo S.P.hi) : ℝ → ℝ) y
      rw [h1, h2]; congr 1
      exact (H1D.inclCLM_derivRep hlo hlt hr (U_H.2 ⟨n.1, hB n.2⟩).2 0 (Nat.zero_le 2)).2 (by omega) y hy
  have hU2_supp : U_H2.1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ B → U_H2.2 n = 0 := by
    refine ⟨by change H1D.inclCLM hlo hlt hr U_H.1 = 0; rw [hU_supp.1, map_zero], fun n hn => ?_⟩
    have hz := hU_supp.2 n hn
    change (H1D.inclCLM hlo hlt hr (U_H.2 n).1, H1D.inclCLM hlo hlt hr (U_H.2 n).2) = 0
    rw [hz]; simp
  obtain ⟨C_syn, hCsyn, hSyn⟩ := exists_fullGalSynth_hmLe_bound hP (N := N) (K := K) (r := 2) hN (by omega)
  have hdx_hm : HmLe (N : ℝ) S.P 2 (dxFn (fullGalSynth N K 2 U_H2)) (C_syn * ‖fullGalDxCLM N K 2 U_H2‖) := by
    have h0 := hSyn (fullGalDxCLM N K 2 U_H2)
    have hcyl : cylMeasure (N : ℝ) S.P = volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ S.P.E) := by
      unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hae : dxFn (fullGalSynth N K 2 U_H2) =ᵐ[cylMeasure (N : ℝ) S.P]
        fullGalSynth N K 2 (fullGalDxCLM N K 2 U_H2) := by
      rw [hcyl]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      exact dxFn_fullGalSynth hlo (by omega) U_H2 hq.2
    refine ⟨h0.1.congr hae.symm, ?_⟩
    have hweak : ∀ i j, weakL2 (N : ℝ) S.P i j (dxFn (fullGalSynth N K 2 U_H2)) =
        weakL2 (N : ℝ) S.P i j (fullGalSynth N K 2 (fullGalDxCLM N K 2 U_H2)) := fun i j => by
      unfold weakL2; refine iSup_congr fun ψ => congrArg ENNReal.ofReal (congrArg abs (integral_congr_ae ?_))
      filter_upwards [hae] with q hq; rw [hq]
    unfold hmSq; simp_rw [hweak]; exact h0.2
  have hmul_hm : HmLe (N : ℝ) S.P 2 (fun p => -c_tr p * dxFn (fullGalSynth N K 2 U_H2) p)
      (((2 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 2 * M_c2 * (C_syn * ‖fullGalDxCLM N K 2 U_H2‖)) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hneg_per : PerXRaw (N : ℝ) (fun p => -c_tr p) := fun p => by dsimp only; rw [hc_per p]
    have hneg_cm : CmLe S.P 2 (fun p => -c_tr p) M_c2 := by
      have h1 := cmLe_const_mul hP (-1 : ℝ) hc_cm2
      have h2 := cmLe_congr (f := fun p => -c_tr p) (g := fun p => (-1 : ℝ) * c_tr p) (fun p _ => by ring) h1
      simpa only [abs_neg, abs_one, one_mul] using h2
    have hdx_int : IntegrableOn (dxFn (fullGalSynth N K 2 U_H2)) (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ symE S.P.lo S.P.hi) volume := by
      have hcyl : cylMeasure (N : ℝ) S.P = volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ S.P.E) := by
        unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have h1 := hdx_hm.1; rwa [hcyl] at h1
    exact hmLeRaw_mul_cm hN1 hlo hlt hMc2 (mul_nonneg hCsyn.le (norm_nonneg _))
      hneg_per hneg_cm.1 hneg_cm.2 hdx_int hdx_hm
  have hg2_c : ContinuousOn (fun p => -c_tr p * dxFn (fullGalSynth N K 2 U_H2) p) (univ ×ˢ S.P.E) :=
    hg_c.congr fun q hq => by rw [hdx_eq q hq.2]
  have hproj_eq : modeProjB hP hN B hg_c =
      fullGalToModeVec hP K 2 B hB
        (fullGalProj S.P.lo S.P.hi N K 2 (fun p => -c_tr p * dxFn (fullGalSynth N K 2 U_H2) p)) := by
    rw [modeProjB_congr hP hN B hg_c hg2_c (fun q hq => by rw [hdx_eq q hq]),
      modeProjB_eq_fullGalProj hP hN (by omega) B hB (by positivity) hg2_c hmul_hm]
  have hres := hCore hN le_rfl hlamf hMc (by positivity) hc_per (hc_cm2.1.of_le (by norm_num))
    hc_bd U_H2 hU2_supp hmul_hm
  dsimp only at hres
  rwa [← hproj_eq, hV_eq] at hres

/-- **Exact `ranP` `L²` norm identity in terms of `V_lift` on `T` and `Opos`:**
if `U_lift` synthesizes `liftZ S lamf N Ap α β` with `Ap ⊆ T ∪ Opos`, then
`∫ (ranP S lamf N Ap α β)² ∂cylMeasure = (π * N) * (‖V_lift_T‖² + ‖V_lift_O‖²)` and
`HmLe N S.P 0 (ranP S lamf N Ap α β) (√(π * N) * (‖V_lift_T‖ + ‖V_lift_O‖))`! -/
lemma ranP_L2_sq_and_hmLe0 {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {lv : Level} {lamf : ℝ} {N K r : ℕ} {Ap : Finset ℕ} {μ : ℝ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (hlamf : 0 < lamf)
    (hL_pos : 0 < lv.L) (hlamf_ge : (2 / 3 : ℝ) * S.lamC ≤ lamf)
    (hμ0 : 0 < μ) (hμ : μ < 1 / 4) (hK : 3 * N / 2 ≤ K)
    (hAp : ApStrict S lv lamf N Ap) (α β : ℕ → ℝ)
    (U_lift : FullGalH S.P.lo S.P.hi K r)
    (hU_eq : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → fullGalSynth N K r U_lift p = liftZ S lamf N Ap α β p)
    (hU_supp : U_lift.1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ Ap → U_lift.2 n = 0) :
    let T := bandTFinset N μ
    let O := bandOposFinset N μ
    let V_T := fullGalToModeVec hS.strip K r T (bandTFinset_subset_Icc hN hμ0 hμ hK) U_lift
    let V_O := fullGalToModeVec hS.strip K r O (bandOposFinset_subset_Icc hK) U_lift
    (∫ q, ranP S lamf N Ap α β q ^ 2 ∂(cylMeasure (N : ℝ) S.P)) =
      (π * (N : ℝ)) * (‖V_T‖ ^ 2 + ‖V_O‖ ^ 2) ∧
    HmLe (N : ℝ) S.P 0 (ranP S lamf N Ap α β) (√(π * (N : ℝ)) * (‖V_T‖ + ‖V_O‖)) := by
  intro T O V_T V_O
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hpiN : (0 : ℝ) < π * (N : ℝ) := by positivity
  obtain ⟨hAp_TO, hAp_notH, hAp_Icc⟩ := apStrict_subset_T_union_Opos hS hN hL_pos hlamf_ge hμ0 hμ hK hAp
  -- Show `wtdFn S.P (liftZ S lamf N Ap α β) =ᵐ[cylMeasure] ranP S lamf N Ap α β`!
  have hcancel_n : ∀ n ∈ Ap, ∀ᵐ y ∂(volume.restrict S.P.E),
      Real.sign y * S.P.φ y * ((S.zOf (lamf * n / N) 0)⁻¹ *
        waveFre S (lamf * n / N) (S.zOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0) y) =
        S.qOf (lamf * n / N) 0 |y| ∧
      Real.sign y * S.P.φ y * ((S.zOf (lamf * n / N) 0)⁻¹ *
        waveFim S (lamf * n / N) (S.zOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0) y) =
        Real.sign y * S.pOf (lamf * n / N) 0 |y| := by
    intro n hn
    set κ : ℝ := lamf * (n : ℝ) / (N : ℝ)
    have hn1 : 1 ≤ n := ((hAp n).1 hn).1
    have hκ : 0 < κ := by positivity
    have hσ_pos : 0 < S.sigma κ 0 := lt_of_le_of_lt (by
      have h1 : 0 < lv.h lamf := div_pos hlamf (pow_pos hL_pos 12)
      exact h1.le) ((hAp n).1 hn).2
    have hcrit_ex : ∃ z' q' P', S.IsCritical κ 0 z' q' P' := by
      by_contra hno
      have hz0 : S.zOf κ 0 = 0 := by unfold Shear.zOf; exact dite_eq_right_iff.2 fun h => absurd h hno
      have hs0 : S.sigma κ 0 = 0 := by unfold Shear.sigma; rw [hz0, mul_zero]
      linarith
    have hcr : S.IsCritical κ 0 (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) :=
      S.isCritical_choice κ 0 hcrit_ex
    have hz_ne : S.zOf κ 0 ≠ 0 := hcr.z_pos.ne'
    have hpos : ∀ᵐ y ∂(volume.restrict S.P.Eplus),
        S.P.φ y * waveFre S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y = S.zOf κ 0 * S.qOf κ 0 y ∧
        S.P.φ y * waveFim S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y = S.zOf κ 0 * S.pOf κ 0 y := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hcr.eqD, hcr.eqK] with y hy hD hK'
      have hy_pos : 0 < y := lt_of_lt_of_le hlo hy.1
      have hU_pos : 0 < S.U y := lt_of_lt_of_le hS.c_pos (hS.U_lower y hy)
      have hUB : |S.UB 0 y| = S.U y := by unfold Shear.UB; rw [zero_mul, add_zero, abs_of_pos hU_pos]
      simp only [Shear.opD, Shear.opK, hUB] at hD hK'
      have hGev : S.P.φ y * S.Gev κ (fun t => S.P.φ t * S.qOf κ 0 t) y =
          S.U y * S.qOf κ 0 y + S.zOf κ 0 * S.pOf κ 0 y := by linarith
      have hGod : S.P.φ y * S.God κ (fun t => S.P.φ t * S.pOf κ 0 t) y =
          S.U y * S.pOf κ 0 y - S.zOf κ 0 * S.qOf κ 0 y := by linarith
      have hden : S.U y ^ 2 + S.zOf κ 0 ^ 2 ≠ 0 := by linarith [sq_pos_of_pos hU_pos, sq_nonneg (S.zOf κ 0)]
      unfold waveFre waveFim; rw [abs_of_pos hy_pos, Real.sign_of_pos hy_pos, one_mul]
      constructor
      · have hnum : S.P.φ y * (S.zOf κ 0 * (S.Gev κ (fun t => S.P.φ t * S.qOf κ 0 t) y * S.U y -
              S.zOf κ 0 * S.God κ (fun t => S.P.φ t * S.pOf κ 0 t) y)) =
            S.zOf κ 0 * (S.U y ^ 2 + S.zOf κ 0 ^ 2) * S.qOf κ 0 y := by
          calc _ = S.zOf κ 0 * ((S.P.φ y * S.Gev κ (fun t => S.P.φ t * S.qOf κ 0 t) y) * S.U y -
                    S.zOf κ 0 * (S.P.φ y * S.God κ (fun t => S.P.φ t * S.pOf κ 0 t) y)) := by ring
            _ = S.zOf κ 0 * ((S.U y * S.qOf κ 0 y + S.zOf κ 0 * S.pOf κ 0 y) * S.U y -
                    S.zOf κ 0 * (S.U y * S.pOf κ 0 y - S.zOf κ 0 * S.qOf κ 0 y)) := by rw [hGev, hGod]
            _ = _ := by ring
        rw [← mul_div_assoc, hnum]; field_simp [hden]
      · have hnum : S.P.φ y * (S.zOf κ 0 * (S.God κ (fun t => S.P.φ t * S.pOf κ 0 t) y * S.U y +
              S.zOf κ 0 * S.Gev κ (fun t => S.P.φ t * S.qOf κ 0 t) y)) =
            S.zOf κ 0 * (S.U y ^ 2 + S.zOf κ 0 ^ 2) * S.pOf κ 0 y := by
          calc _ = S.zOf κ 0 * ((S.P.φ y * S.God κ (fun t => S.P.φ t * S.pOf κ 0 t) y) * S.U y +
                    S.zOf κ 0 * (S.P.φ y * S.Gev κ (fun t => S.P.φ t * S.qOf κ 0 t) y)) := by ring
            _ = S.zOf κ 0 * ((S.U y * S.pOf κ 0 y - S.zOf κ 0 * S.qOf κ 0 y) * S.U y +
                    S.zOf κ 0 * (S.U y * S.qOf κ 0 y + S.zOf κ 0 * S.pOf κ 0 y)) := by rw [hGev, hGod]
            _ = _ := by ring
        rw [← mul_div_assoc, hnum]; field_simp [hden]
    have hU_odd : ∀ y, S.U (-y) = -S.U y := fun y => by rw [hS.hU]; exact (flat_velocity_deriv S.P hS.strip).2.2 y
    rw [profile_E_eq_union hP, Measure.restrict_union
      (Set.disjoint_left.2 fun y h1 h2 => by linarith [h1.2, h2.1, hlo]) measurableSet_Icc]
    refine ae_add_measure_iff.2 ⟨?_, ?_⟩
    · filter_upwards [measurePreserving_neg_Icc_neg.quasiMeasurePreserving.ae hpos,
        ae_restrict_mem measurableSet_Icc] with y hcan hy
      have hyn : y < 0 := by linarith [hlo, hy.2]
      have hpar := waveF_parity S hU_odd κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) (-y)
      have hfre : waveFre S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y =
          -waveFre S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) (-y) := by simpa using hpar.1
      have hfim : waveFim S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y =
          waveFim S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) (-y) := by simpa using hpar.2
      rw [Real.sign_of_neg hyn, abs_of_neg hyn, ← hP.φ_even y, hfre, hfim]
      constructor
      · have h1 : -1 * S.P.φ (-y) * ((S.zOf κ 0)⁻¹ * -waveFre S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) (-y)) =
            (S.zOf κ 0)⁻¹ * (S.P.φ (-y) * waveFre S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) (-y)) := by ring
        rw [h1, hcan.1]; field_simp [hz_ne]
      · have h1 : -1 * S.P.φ (-y) * ((S.zOf κ 0)⁻¹ * waveFim S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) (-y)) =
            -(S.zOf κ 0)⁻¹ * (S.P.φ (-y) * waveFim S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) (-y)) := by ring
        rw [h1, hcan.2]; field_simp [hz_ne]
    · filter_upwards [hpos, ae_restrict_mem measurableSet_Icc] with y hcan hy
      have hyp : 0 < y := lt_of_lt_of_le hlo hy.1
      rw [Real.sign_of_pos hyp, abs_of_pos hyp, one_mul, one_mul]
      constructor
      · have h1 : S.P.φ y * ((S.zOf κ 0)⁻¹ * waveFre S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y) =
            (S.zOf κ 0)⁻¹ * (S.P.φ y * waveFre S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y) := by ring
        rw [h1, hcan.1]; field_simp [hz_ne]
      · have h1 : S.P.φ y * ((S.zOf κ 0)⁻¹ * waveFim S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y) =
            (S.zOf κ 0)⁻¹ * (S.P.φ y * waveFim S κ (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) y) := by ring
        rw [h1, hcan.2]; field_simp [hz_ne]
  have hae_y : ∀ᵐ y ∂(volume.restrict S.P.E), ∀ n ∈ Ap,
      Real.sign y * S.P.φ y * ((S.zOf (lamf * n / N) 0)⁻¹ *
        waveFre S (lamf * n / N) (S.zOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0) y) =
        S.qOf (lamf * n / N) 0 |y| ∧
      Real.sign y * S.P.φ y * ((S.zOf (lamf * n / N) 0)⁻¹ *
        waveFim S (lamf * n / N) (S.zOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0) y) =
        Real.sign y * S.pOf (lamf * n / N) 0 |y| :=
    (ae_ball_iff (Finset.countable_toSet Ap)).2 hcancel_n
  have hae_cyl : wtdFn S.P (fullGalSynth N K r U_lift) =ᵐ[cylMeasure (N : ℝ) S.P] ranP S lamf N Ap α β := by
    have hqmp : MeasureTheory.QuasiMeasurePreserving Prod.snd (cylMeasure (N : ℝ) S.P) (volume.restrict S.P.E) :=
      Measure.quasiMeasurePreserving_snd
    have hcyl : cylMeasure (N : ℝ) S.P = volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ S.P.E) := by
      unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hae_E : ∀ᵐ q ∂(cylMeasure (N : ℝ) S.P), q.2 ∈ S.P.E := by
      rw [hcyl]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq; exact hq.2
    filter_upwards [hqmp.ae hae_y, hae_E] with q hq hqE
    dsimp only [wtdFn]; rw [hU_eq q hqE]; unfold liftZ ranP
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨h1, h2⟩ := hq n hn
    calc Real.sign q.2 * S.P.φ q.2 * ((S.zOf (lamf * ↑n / ↑N) 0)⁻¹ *
          ((α n * waveFre S (lamf * ↑n / ↑N) (S.zOf (lamf * ↑n / ↑N) 0) (S.qOf (lamf * ↑n / ↑N) 0) (S.pOf (lamf * ↑n / ↑N) 0) q.2 -
            β n * waveFim S (lamf * ↑n / ↑N) (S.zOf (lamf * ↑n / ↑N) 0) (S.qOf (lamf * ↑n / ↑N) 0) (S.pOf (lamf * ↑n / ↑N) 0) q.2) *
              cos (↑n * q.1 / ↑N) -
           (β n * waveFre S (lamf * ↑n / ↑N) (S.zOf (lamf * ↑n / ↑N) 0) (S.qOf (lamf * ↑n / ↑N) 0) (S.pOf (lamf * ↑n / ↑N) 0) q.2 +
            α n * waveFim S (lamf * ↑n / ↑N) (S.zOf (lamf * ↑n / ↑N) 0) (S.qOf (lamf * ↑n / ↑N) 0) (S.pOf (lamf * ↑n / ↑N) 0) q.2) *
              sin (↑n * q.1 / ↑N)))
        = (α n * (Real.sign q.2 * S.P.φ q.2 * ((S.zOf (lamf * ↑n / ↑N) 0)⁻¹ *
              waveFre S (lamf * ↑n / ↑N) (S.zOf (lamf * ↑n / ↑N) 0) (S.qOf (lamf * ↑n / ↑N) 0) (S.pOf (lamf * ↑n / ↑N) 0) q.2)) -
           β n * (Real.sign q.2 * S.P.φ q.2 * ((S.zOf (lamf * ↑n / ↑N) 0)⁻¹ *
              waveFim S (lamf * ↑n / ↑N) (S.zOf (lamf * ↑n / ↑N) 0) (S.qOf (lamf * ↑n / ↑N) 0) (S.pOf (lamf * ↑n / ↑N) 0) q.2))) *
            cos (↑n * q.1 / ↑N) -
          (β n * (Real.sign q.2 * S.P.φ q.2 * ((S.zOf (lamf * ↑n / ↑N) 0)⁻¹ *
              waveFre S (lamf * ↑n / ↑N) (S.zOf (lamf * ↑n / ↑N) 0) (S.qOf (lamf * ↑n / ↑N) 0) (S.pOf (lamf * ↑n / ↑N) 0) q.2)) +
           α n * (Real.sign q.2 * S.P.φ q.2 * ((S.zOf (lamf * ↑n / ↑N) 0)⁻¹ *
              waveFim S (lamf * ↑n / ↑N) (S.zOf (lamf * ↑n / ↑N) 0) (S.qOf (lamf * ↑n / ↑N) 0) (S.pOf (lamf * ↑n / ↑N) 0) q.2))) *
            sin (↑n * q.1 / ↑N) := by ring
      _ = _ := by rw [h1, h2]
  have hVH0 : fullGalToModeVec hP K r (bandHFinset N K) (bandHFinset_subset_Icc N K) U_lift = 0 := by
    apply WithLp.ofLp_injective; funext n
    have hnot : n.1 ∉ Ap := fun h => hAp_notH n.1 h n.2
    have hz := hU_supp.2 ⟨n.1, bandHFinset_subset_Icc N K n.2⟩ hnot
    apply WithLp.ofLp_injective; apply Prod.ext
    · change wtdH1DCLM hP r (U_lift.2 ⟨n.1, bandHFinset_subset_Icc N K n.2⟩).1 = 0
      rw [hz, Prod.fst_zero, map_zero]
    · change wtdH1DCLM hP r (U_lift.2 ⟨n.1, bandHFinset_subset_Icc N K n.2⟩).2 = 0
      rw [hz, Prod.snd_zero, map_zero]
  have hL2_eq : (∫ q, ranP S lamf N Ap α β q ^ 2 ∂(cylMeasure (N : ℝ) S.P)) =
      (π * (N : ℝ)) * (‖V_T‖ ^ 2 + ‖V_O‖ ^ 2) := by
    have h1 := cylL2_eq_band_sq_sum hP hN hr hμ0 hμ hK U_lift
    have h0 : ‖wtdH1DCLM hP r U_lift.1‖ = 0 := by rw [hU_supp.1, map_zero, norm_zero]
    rw [h0, hVH0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add, add_zero] at h1
    rw [← h1]
    exact integral_congr_ae (by filter_upwards [hae_cyl] with q hq; rw [hq])
  refine ⟨hL2_eq, ?_⟩
  have hw_c : ContinuousOn (wtdFn S.P (fullGalSynth N K r U_lift)) (univ ×ˢ S.P.E) :=
    ((continuousOn_sign_snd hP).mul (hP.φ_smooth.continuous.comp continuous_snd).continuousOn).mul
      (fullGalSynth_continuousOn hP hr U_lift)
  have hw_m : MemLp (wtdFn S.P (fullGalSynth N K r U_lift)) 2 (cylMeasure (N : ℝ) S.P) := by
    have hK' : IsCompact (Icc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ S.P.E) := isCompact_Icc.prod (isCompact_symE hlo)
    obtain ⟨M0, hM0⟩ := hK'.exists_bound_of_continuousOn (hw_c.mono (Set.prod_mono (subset_univ _) subset_rfl))
    have hcyl : cylMeasure (N : ℝ) S.P = volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ S.P.E) := by
      unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ S.P.E)) := by
      rw [← hcyl]; exact isFiniteMeasure_cylMeas hlo
    rw [hcyl]
    refine MemLp.of_bound
      ((hw_c.mono (Set.prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
        (measurableSet_Ioc.prod (measurableSet_symE hlo))) (max M0 0) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
    exact (hM0 q ⟨⟨hq.1.1.le, hq.1.2⟩, hq.2⟩).trans (le_max_left _ _)
  refine hmLe0_of_L2_sq hP hN (by positivity) (hw_m.ae_eq hae_cyl) ?_
  rw [hL2_eq, mul_pow, Real.sq_sqrt hpiN.le]
  nlinarith [mul_nonneg (norm_nonneg V_T) (norm_nonneg V_O)]

end BandDecomp

/-! ### Part 3B: Pointwise 9-block coupling bounds (`late_rem_band_bounds`) and uniform-in-`K` two-band `L²` a priori bound (`mode_apriori_L2`, `galerkin_apriori_L2`) -/

section GalerkinApriori

private lemma inv_L12_bounds {L : ℝ} (hL2 : 2 ≤ L) :
    0 < (L ^ 12)⁻¹ ∧ (L ^ 12)⁻¹ < 1 / 4 := by
  have hLpos : 0 < L := by linarith
  have h16 : (4 : ℝ) < L ^ 12 := by
    calc (4 : ℝ) < 2 ^ 12 := by norm_num
      _ ≤ L ^ 12 := pow_le_pow_left₀ (by norm_num) hL2 12
  exact ⟨by positivity, (inv_lt_iff_one_lt_mul₀ (by positivity)).2 (by linarith)⟩

private lemma profile_φ_zero_of_not_mem_E {P : Profile} (hP : P.IsStrip) {y : ℝ} (hy : y ∉ P.E) :
    P.φ y = 0 := by
  rcases le_or_gt 0 y with hge | hlt0
  · exact hP.φ_zero y hge fun hmem => hy ⟨by rw [abs_of_nonneg hge]; exact hmem.1.le,
      by rw [abs_of_nonneg hge]; exact hmem.2.le⟩
  · rw [← hP.φ_even y]
    exact hP.φ_zero (-y) (by linarith) fun hmem => hy ⟨by rw [abs_of_neg hlt0]; exact hmem.1.le,
      by rw [abs_of_neg hlt0]; exact hmem.2.le⟩

private lemma abs_and_abs_dxFn_le_of_cmLe {P : Profile} (hP : P.IsStrip) {m : ℕ} (hm : 1 ≤ m)
    {g : ℝ × ℝ → ℝ} {M : ℝ} (hcm : CmLe P m g M) :
    ∀ p : ℝ × ℝ, p.2 ∈ P.E → |g p| ≤ M ∧ |dxFn g p| ≤ M := fun p hp => by
  have hpU : p ∈ (univ : Set ℝ) ×ˢ P.E := ⟨trivial, hp⟩
  constructor
  · have h0 := hcm.2 0 (Nat.zero_le m) p hpU
    rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h0
  · have h1 := hcm.2 1 hm p hpU
    have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
    have hud : UniqueDiffWithinAt ℝ ((univ : Set ℝ) ×ˢ P.E) p :=
      uniqueDiffOn_univ.prod (fun y hy => by
        rw [hE] at hy; rcases hy with h | h
        · exact (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith [hP.lo_lt_hi]) y h).mono (by rw [hE]; exact subset_union_left)
        · exact (uniqueDiffOn_Icc hP.lo_lt_hi y h).mono (by rw [hE]; exact subset_union_right)) p hpU
    rw [norm_iteratedFDerivWithin_one (f := g) hud] at h1
    have h1le : (1 : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast hm
    have hfd := ((hcm.1.of_le h1le).differentiableOn (by decide) p hpU).hasFDerivWithinAt
    have hmap : Set.MapsTo (fun x : ℝ => (x, p.2)) univ (univ ×ˢ P.E) := fun _ _ => ⟨trivial, hp⟩
    have hcomp := hfd.comp p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)).hasFDerivAt.hasFDerivWithinAt hmap
    have hline : HasDerivAt (fun x : ℝ => g (x, p.2))
        (fderivWithin ℝ g (univ ×ˢ P.E) p (1, 0)) p.1 := by
      simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using (hcomp.hasFDerivAt Filter.univ_mem).hasDerivAt
    have hdx : dxFn g p = fderivWithin ℝ g (univ ×ˢ P.E) p (1, 0) := hline.deriv
    rw [hdx, ← Real.norm_eq_abs]
    have hn10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    calc ‖fderivWithin ℝ g (univ ×ˢ P.E) p (1, 0)‖
        ≤ ‖fderivWithin ℝ g (univ ×ˢ P.E) p‖ * ‖((1 : ℝ), (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderivWithin ℝ g (univ ×ˢ P.E) p‖ := by rw [hn10, mul_one]
      _ ≤ M := h1

private lemma wtdFn_R0Op_eq_RvOp (ϱ : GevreyBump) (k : Option ℝ) (P : Profile)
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

private lemma twoBand_apriori_with_rem (C : ℝ) (hC : 0 < C) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ (L T₁ T₂ I : ℝ), L₀ ≤ L → 0 ≤ T₁ → 0 ≤ T₂ → 0 ≤ I →
        T₁ ≤ C * L ^ (24.5 : ℝ) * (I + L ^ (-28 : ℝ) * T₁ + L ^ (-22 : ℝ) * T₂) →
        T₂ ≤ C * L ^ (18.5 : ℝ) * (I + L ^ (-22 : ℝ) * T₁ + L ^ (-22 : ℝ) * T₂) →
        T₁ + T₂ ≤ (4 * C + 2) * L ^ (24.5 : ℝ) * I ∧
        L ^ (-28 : ℝ) * T₁ ≤ I ∧ L ^ (-22 : ℝ) * T₂ ≤ I := by
  obtain ⟨L_tb, hLtb, hTB⟩ := Terminal.twoBand_apriori C hC
  let L₀ : ℝ := max (max L_tb 2) (16 * C ^ 2 + 8 * C + 2)
  refine ⟨L₀, (le_max_right L_tb 2).trans (le_max_left _ _), fun L T₁ T₂ I hL hT₁ hT₂ hI h1 h2 => ?_⟩
  have hL_tb : L_tb ≤ L := ((le_max_left L_tb 2).trans (le_max_left _ _)).trans hL
  have hL2 : 2 ≤ L := ((le_max_right L_tb 2).trans (le_max_left _ _)).trans hL
  have hL_big : 16 * C ^ 2 + 8 * C + 2 ≤ L := (le_max_right _ _).trans hL
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hsum := hTB L T₁ T₂ I hL_tb hT₁ hT₂ hI h1 h2
  have hexp := Terminal.balance_exponents hLpos
  have hL_neg35 : L ^ (-3.5 : ℝ) ≤ L⁻¹ := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hsmall2 : C * L ^ (18.5 : ℝ) * L ^ (-22 : ℝ) ≤ 1 / 2 := by
    calc C * L ^ (18.5 : ℝ) * L ^ (-22 : ℝ) = C * (L ^ (18.5 : ℝ) * L ^ (-22 : ℝ)) := by ring
      _ = C * L ^ (-3.5 : ℝ) := by rw [hexp.2.1]
      _ ≤ C * L⁻¹ := mul_le_mul_of_nonneg_left hL_neg35 hC.le
      _ ≤ 1 / 2 := by rw [← div_eq_mul_inv, div_le_iff₀ hLpos]; nlinarith
  have hT₂_step : T₂ ≤ 2 * C * L ^ (18.5 : ℝ) * (I + L ^ (-22 : ℝ) * T₁) := by
    have h2' : (C * L ^ (18.5 : ℝ) * L ^ (-22 : ℝ)) * T₂ ≤ (1 / 2) * T₂ :=
      mul_le_mul_of_nonneg_right hsmall2 hT₂
    linarith
  have hT₁_le : T₁ ≤ (4 * C + 2) * L ^ (24.5 : ℝ) * I := by linarith
  have hrem1 : L ^ (-28 : ℝ) * T₁ ≤ I := by
    have hcoef : (4 * C + 2) * (L ^ (24.5 : ℝ) * L ^ (-28 : ℝ)) ≤ 1 := by
      rw [hexp.1]
      calc (4 * C + 2) * L ^ (-3.5 : ℝ) ≤ (4 * C + 2) * L⁻¹ :=
            mul_le_mul_of_nonneg_left hL_neg35 (by positivity)
        _ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hLpos]; nlinarith
    calc L ^ (-28 : ℝ) * T₁ ≤ L ^ (-28 : ℝ) * ((4 * C + 2) * L ^ (24.5 : ℝ) * I) :=
          mul_le_mul_of_nonneg_left hT₁_le (Real.rpow_pos_of_pos hLpos _).le
      _ = ((4 * C + 2) * (L ^ (24.5 : ℝ) * L ^ (-28 : ℝ))) * I := by ring
      _ ≤ 1 * I := mul_le_mul_of_nonneg_right hcoef hI
      _ = I := one_mul I
  have hrem2 : L ^ (-22 : ℝ) * T₂ ≤ I := by
    have hc1 : 2 * C * (L ^ (18.5 : ℝ) * L ^ (-22 : ℝ)) ≤ 1 / 2 := by
      rw [hexp.2.1]
      calc 2 * C * L ^ (-3.5 : ℝ) ≤ 2 * C * L⁻¹ := mul_le_mul_of_nonneg_left hL_neg35 (by positivity)
        _ ≤ 1 / 2 := by rw [← div_eq_mul_inv, div_le_iff₀ hLpos]; nlinarith
    have hc2 : 2 * C * (4 * C + 2) * (L ^ (24.5 : ℝ) * L ^ (18.5 : ℝ) * (L ^ (-22 : ℝ)) ^ 2) ≤ 1 / 2 := by
      rw [hexp.2.2, Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hLpos]
      nlinarith
    calc L ^ (-22 : ℝ) * T₂
        ≤ L ^ (-22 : ℝ) * (2 * C * L ^ (18.5 : ℝ) * (I + L ^ (-22 : ℝ) * T₁)) :=
          mul_le_mul_of_nonneg_left hT₂_step (Real.rpow_pos_of_pos hLpos _).le
      _ = (2 * C * (L ^ (18.5 : ℝ) * L ^ (-22 : ℝ))) * I +
          (2 * C * L ^ (18.5 : ℝ) * (L ^ (-22 : ℝ)) ^ 2) * T₁ := by ring
      _ ≤ (1 / 2) * I + (2 * C * L ^ (18.5 : ℝ) * (L ^ (-22 : ℝ)) ^ 2) * ((4 * C + 2) * L ^ (24.5 : ℝ) * I) :=
          add_le_add (mul_le_mul_of_nonneg_right hc1 hI)
            (mul_le_mul_of_nonneg_left hT₁_le (by positivity))
      _ = (1 / 2) * I + (2 * C * (4 * C + 2) * (L ^ (24.5 : ℝ) * L ^ (18.5 : ℝ) * (L ^ (-22 : ℝ)) ^ 2)) * I := by ring
      _ ≤ (1 / 2) * I + (1 / 2) * I := add_le_add le_rfl (mul_le_mul_of_nonneg_right hc2 hI)
      _ = I := by ring
  exact ⟨hsum, hrem1, hrem2⟩

private lemma fullGal_band_L2_sq_bounds {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (hr1 : 1 ≤ r) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ < 1 / 4) (hK : 3 * N / 2 ≤ K)
    (U : FullGalH P.lo P.hi K r) :
    let T := bandTFinset N μ
    let O := bandOposFinset N μ
    let H := bandHFinset N K
    let U₀ := fullGalMode0Restrict U
    let U_T := fullGalBandRestrict T U
    let U_O := fullGalBandRestrict O U
    let U_H := fullGalBandRestrict H U
    let V_T := fullGalToModeVec hP K r T (bandTFinset_subset_Icc hN hμ0 hμ hK) U
    let V_O := fullGalToModeVec hP K r O (bandOposFinset_subset_Icc hK) U
    let V_H := fullGalToModeVec hP K r H (bandHFinset_subset_Icc N K) U
    let X₁ : ℝ := √(π * (N : ℝ)) * ‖V_T‖
    let X₂ : ℝ := √(2 * π * (N : ℝ)) * ‖wtdH1DCLM hP r U.1‖ +
      √(π * (N : ℝ)) * ‖V_O‖ + √(π * (N : ℝ)) * ‖V_H‖
    (∫ p, wtdFn P (fullGalSynth N K r U_T) p ^ 2 ∂(cylMeasure (N : ℝ) P)) = X₁ ^ 2 ∧
    (∫ p, wtdFn P (fullGalSynth N K r (U₀ + U_O + U_H)) p ^ 2 ∂(cylMeasure (N : ℝ) P)) ≤ X₂ ^ 2 ∧
    (∫ p, wtdFn P (fullGalSynth N K r U) p ^ 2 ∂(cylMeasure (N : ℝ) P)) ≤ (X₁ + X₂) ^ 2 ∧
    (∀ p : ℝ × ℝ, p.2 ∈ P.E → dxFn (fullGalSynth N K r U₀) p = 0) := by
  intro T O H U₀ U_T U_O U_H V_T V_O V_H X₁ X₂
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hpiN : (0 : ℝ) < π * (N : ℝ) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [band_wtdFn_L2_sq_of_supp hP hN hr1 T (bandTFinset_subset_Icc hN hμ0 hμ hK) U_T
      (fullGalBandRestrict_supp T U), fullGalToModeVec_bandRestrict_self]
    dsimp only [X₁]; rw [mul_pow, Real.sq_sqrt hpiN.le]
  · have h := cylL2_eq_band_sq_sum hP hN hr1 hμ0 hμ hK (U₀ + U_O + U_H)
    have hpart := band_partition_Icc (K := K) hN hμ0 hμ hK
    have hT0 : fullGalToModeVec hP K r T (bandTFinset_subset_Icc hN hμ0 hμ hK) (U₀ + U_O + U_H) = 0 := by
      apply WithLp.ofLp_injective; funext n
      have hnotO : n.1 ∉ O := Finset.disjoint_left.1 hpart.1 n.2
      have hnotH : n.1 ∉ H := Finset.disjoint_left.1 hpart.2.1 n.2
      have hz : ((U₀ + U_O + U_H).2 ⟨n.1, bandTFinset_subset_Icc hN hμ0 hμ hK n.2⟩) = 0 := by
        simp [U₀, U_O, U_H, fullGalMode0Restrict, fullGalBandRestrict, hnotO, hnotH]
      apply WithLp.ofLp_injective; apply Prod.ext
      · change wtdH1DCLM hP r ((U₀ + U_O + U_H).2 ⟨n.1, _⟩).1 = 0; rw [hz, Prod.fst_zero, map_zero]
      · change wtdH1DCLM hP r ((U₀ + U_O + U_H).2 ⟨n.1, _⟩).2 = 0; rw [hz, Prod.snd_zero, map_zero]
    have hO_eq : fullGalToModeVec hP K r O (bandOposFinset_subset_Icc hK) (U₀ + U_O + U_H) = V_O := by
      apply WithLp.ofLp_injective; funext n
      have hnotH : n.1 ∉ H := Finset.disjoint_left.1 hpart.2.2.1 n.2
      have hval : ((U₀ + U_O + U_H).2 ⟨n.1, bandOposFinset_subset_Icc hK n.2⟩) =
          U.2 ⟨n.1, bandOposFinset_subset_Icc hK n.2⟩ := by
        simp [U₀, U_O, U_H, fullGalMode0Restrict, fullGalBandRestrict, n.2, hnotH]
      apply WithLp.ofLp_injective; apply Prod.ext
      · change wtdH1DCLM hP r ((U₀ + U_O + U_H).2 ⟨n.1, _⟩).1 = _; rw [hval]; rfl
      · change wtdH1DCLM hP r ((U₀ + U_O + U_H).2 ⟨n.1, _⟩).2 = _; rw [hval]; rfl
    have hH_eq : fullGalToModeVec hP K r H (bandHFinset_subset_Icc N K) (U₀ + U_O + U_H) = V_H := by
      apply WithLp.ofLp_injective; funext n
      have hnotO : n.1 ∉ O := Finset.disjoint_right.1 hpart.2.2.1 n.2
      have hval : ((U₀ + U_O + U_H).2 ⟨n.1, bandHFinset_subset_Icc N K n.2⟩) =
          U.2 ⟨n.1, bandHFinset_subset_Icc N K n.2⟩ := by
        simp [U₀, U_O, U_H, fullGalMode0Restrict, fullGalBandRestrict, n.2, hnotO]
      apply WithLp.ofLp_injective; apply Prod.ext
      · change wtdH1DCLM hP r ((U₀ + U_O + U_H).2 ⟨n.1, _⟩).1 = _; rw [hval]; rfl
      · change wtdH1DCLM hP r ((U₀ + U_O + U_H).2 ⟨n.1, _⟩).2 = _; rw [hval]; rfl
    have h0_eq : (U₀ + U_O + U_H).1 = U.1 := by simp [U₀, U_O, U_H, fullGalMode0Restrict, fullGalBandRestrict]
    rw [h0_eq, hT0, hO_eq, hH_eq, norm_zero, zero_pow two_ne_zero, zero_add] at h
    rw [h]; dsimp only [X₂]
    have ha : (√(2 * π * (N : ℝ)) * ‖wtdH1DCLM hP r U.1‖) ^ 2 = (2 * π * (N : ℝ)) * ‖wtdH1DCLM hP r U.1‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hb : (√(π * (N : ℝ)) * ‖V_O‖) ^ 2 = (π * (N : ℝ)) * ‖V_O‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hpiN.le]
    have hc : (√(π * (N : ℝ)) * ‖V_H‖) ^ 2 = (π * (N : ℝ)) * ‖V_H‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hpiN.le]
    nlinarith [mul_nonneg (show 0 ≤ √(2 * π * (N : ℝ)) * ‖wtdH1DCLM hP r U.1‖ by positivity)
        (show 0 ≤ √(π * (N : ℝ)) * ‖V_O‖ by positivity),
      mul_nonneg (show 0 ≤ √(2 * π * (N : ℝ)) * ‖wtdH1DCLM hP r U.1‖ by positivity)
        (show 0 ≤ √(π * (N : ℝ)) * ‖V_H‖ by positivity),
      mul_nonneg (show 0 ≤ √(π * (N : ℝ)) * ‖V_O‖ by positivity) (show 0 ≤ √(π * (N : ℝ)) * ‖V_H‖ by positivity)]
  · rw [cylL2_eq_band_sq_sum hP hN hr1 hμ0 hμ hK U]
    dsimp only [X₁, X₂]
    have h1 : (√(π * (N : ℝ)) * ‖V_T‖) ^ 2 = (π * (N : ℝ)) * ‖V_T‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hpiN.le]
    have h2 : (√(2 * π * (N : ℝ)) * ‖wtdH1DCLM hP r U.1‖) ^ 2 = (2 * π * (N : ℝ)) * ‖wtdH1DCLM hP r U.1‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h3 : (√(π * (N : ℝ)) * ‖V_O‖) ^ 2 = (π * (N : ℝ)) * ‖V_O‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hpiN.le]
    have h4 : (√(π * (N : ℝ)) * ‖V_H‖) ^ 2 = (π * (N : ℝ)) * ‖V_H‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hpiN.le]
    nlinarith [mul_nonneg (show 0 ≤ √(π * (N : ℝ)) * ‖V_T‖ by positivity)
        (show 0 ≤ √(2 * π * (N : ℝ)) * ‖wtdH1DCLM hP r U.1‖ by positivity),
      mul_nonneg (show 0 ≤ √(π * (N : ℝ)) * ‖V_T‖ by positivity) (show 0 ≤ √(π * (N : ℝ)) * ‖V_O‖ by positivity),
      mul_nonneg (show 0 ≤ √(π * (N : ℝ)) * ‖V_T‖ by positivity) (show 0 ≤ √(π * (N : ℝ)) * ‖V_H‖ by positivity),
      mul_nonneg (show 0 ≤ √(2 * π * (N : ℝ)) * ‖wtdH1DCLM hP r U.1‖ by positivity)
        (show 0 ≤ √(π * (N : ℝ)) * ‖V_O‖ by positivity),
      mul_nonneg (show 0 ≤ √(2 * π * (N : ℝ)) * ‖wtdH1DCLM hP r U.1‖ by positivity)
        (show 0 ≤ √(π * (N : ℝ)) * ‖V_H‖ by positivity),
      mul_nonneg (show 0 ≤ √(π * (N : ℝ)) * ‖V_O‖ by positivity) (show 0 ≤ √(π * (N : ℝ)) * ‖V_H‖ by positivity)]
  · intro p hp
    rw [dxFn_fullGalSynth hlo hr1 U₀ hp]
    have h0 : fullGalDxCLM N K r U₀ = 0 := by
      apply Prod.ext
      · rfl
      · funext n; apply Prod.ext <;> simp [U₀, fullGalMode0Restrict, fullGalDxCLM]
    rw [h0]; exact fullGalSynth_zero hlo hr1 hp

private lemma cmLe_zero_fun (P : Profile) (m : ℕ) : CmLe P m (fun _ : ℝ × ℝ => (0 : ℝ)) 0 :=
  ⟨contDiffOn_const, fun r _ p _ => by
    cases r with
    | zero => simp
    | succ k => simp [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero k)]⟩

private lemma low_band_transport_L2_sq {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (hr1 : 1 ≤ r) {c_tr : ℝ × ℝ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hc_c : ContinuousOn c_tr (univ ×ˢ P.E)) (hc_b : ∀ p : ℝ × ℝ, p.2 ∈ P.E → |c_tr p| ≤ M)
    (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K) (hBrat : ∀ n ∈ B, (n : ℝ) / (N : ℝ) ≤ 3 / 2)
    (U_B : FullGalH P.lo P.hi K r)
    (hUB_supp : U_B.1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ B → U_B.2 n = 0) :
    (∫ p, wtdFn P (fun q => -c_tr q * dxFn (fullGalSynth N K r U_B) q) p ^ 2 ∂(cylMeasure (N : ℝ) P)) ≤
      ((3 / 2 : ℝ) * M * (√(π * (N : ℝ)) * ‖fullGalToModeVec hP K r B hB U_B‖)) ^ 2 := by
  have hlo := hP.lo_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hpiN : (0 : ℝ) < π * (N : ℝ) := by positivity
  have hdx_c : ContinuousOn (dxFn (fullGalSynth N K r U_B)) (univ ×ˢ P.E) :=
    (fullGalSynth_continuousOn hP hr1 _).congr fun p hp => dxFn_fullGalSynth hlo hr1 U_B hp.2
  have hpt_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      wtdFn P (fun r' => -c_tr r' * dxFn (fullGalSynth N K r U_B) r') q =
        -c_tr q * dxFn (wtdFn P (fullGalSynth N K r U_B)) q := fun q _ => by
    dsimp only [wtdFn, dxFn]; rw [deriv_const_mul_field (Real.sign q.2 * P.φ q.2)]; ring
  have hcyl : cylMeasure (N : ℝ) P = volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ P.E) := by
    unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hdx_w_c : ContinuousOn (dxFn (wtdFn P (fullGalSynth N K r U_B))) (univ ×ˢ P.E) := by
    have h1 : ContinuousOn (wtdFn P (dxFn (fullGalSynth N K r U_B))) (univ ×ˢ P.E) :=
      ((continuousOn_sign_snd hP).mul (hP.φ_smooth.continuous.comp continuous_snd).continuousOn).mul hdx_c
    exact h1.congr fun q _ => by dsimp only [wtdFn, dxFn]; rw [deriv_const_mul_field (Real.sign q.2 * P.φ q.2)]
  have hint1 : Integrable (fun q => wtdFn P (fun r' => -c_tr r' * dxFn (fullGalSynth N K r U_B) r') q ^ 2)
      (cylMeasure (N : ℝ) P) :=
    integrable_cylMeasure_of_continuousOn hP hN
      ((((continuousOn_sign_snd hP).mul (hP.φ_smooth.continuous.comp continuous_snd).continuousOn).mul
        (hc_c.neg.mul hdx_c)).pow 2)
  have hint2 : Integrable (fun q => dxFn (wtdFn P (fullGalSynth N K r U_B)) q ^ 2) (cylMeasure (N : ℝ) P) :=
    integrable_cylMeasure_of_continuousOn hP hN (hdx_w_c.pow 2)
  have hmono : (∫ p, wtdFn P (fun q => -c_tr q * dxFn (fullGalSynth N K r U_B) q) p ^ 2 ∂(cylMeasure (N : ℝ) P)) ≤
      M ^ 2 * ∫ p, dxFn (wtdFn P (fullGalSynth N K r U_B)) p ^ 2 ∂(cylMeasure (N : ℝ) P) := by
    rw [← integral_const_mul]
    refine integral_mono_ae hint1 (hint2.const_mul _) ?_
    rw [hcyl]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
    rw [hpt_eq q hq.2, mul_pow, neg_sq]
    exact mul_le_mul_of_nonneg_right
      (by rw [← sq_abs (c_tr q)]; exact pow_le_pow_left₀ (abs_nonneg _) (hc_b q hq.2) 2) (sq_nonneg _)
  calc _ ≤ M ^ 2 * ((3 / 2 : ℝ) ^ 2 * ((π * (N : ℝ)) * ‖fullGalToModeVec hP K r B hB U_B‖ ^ 2)) :=
        hmono.trans (mul_le_mul_of_nonneg_left (band_low_dx_wtdFn_L2_le hP hN hr1 B hB hBrat U_B hUB_supp) (sq_nonneg _))
    _ = ((3 / 2 : ℝ) * M * (√(π * (N : ℝ)) * ‖fullGalToModeVec hP K r B hB U_B‖)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hpiN.le]; ring

private lemma projB_le_of_sq {P : Profile} (hP : P.IsStrip) {N K : ℕ} (hN : 1 ≤ N)
    (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K) {g : ℝ × ℝ → ℝ}
    (hg_c : ContinuousOn g (univ ×ˢ P.E)) {M : ℝ} (hM : 0 ≤ M)
    (hsq : (∫ p, wtdFn P g p ^ 2 ∂(cylMeasure (N : ℝ) P)) ≤ M ^ 2) :
    √(π * (N : ℝ)) * ‖modeProjB hP hN B hg_c‖ ≤ M := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hpiN : (0 : ℝ) < π * (N : ℝ) := by positivity
  refine (sq_le_sq₀ (by positivity) hM).1 ?_
  rw [mul_pow, Real.sq_sqrt hpiN.le]
  exact (modeProjB_norm_le_L2 hP hN B hB hg_c).trans hsq

private lemma proj0_le_of_sq {P : Profile} (hP : P.IsStrip) {N : ℕ} (hN : 1 ≤ N)
    {g : ℝ × ℝ → ℝ} (hg_c : ContinuousOn g (univ ×ˢ P.E)) {M : ℝ} (hM : 0 ≤ M)
    (hsq : (∫ p, wtdFn P g p ^ 2 ∂(cylMeasure (N : ℝ) P)) ≤ M ^ 2) :
    √(2 * π * (N : ℝ)) * ‖modeProj0 hP hN hg_c‖ ≤ M := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  refine (sq_le_sq₀ (by positivity) hM).1 ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact (modeProj0_norm_le_L2 hP hN hg_c).trans hsq

private lemma late_rem_R0_cont_and_L2 (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {N K r : ℕ} (hN : 1 ≤ N) (hr : 2 ≤ r) {k : Option ℝ} {lamf lam Bhat : ℝ}
    {Φ : ℝ × ℝ → ℝ × ℝ} {Z : ℝ × ℝ → ℝ} {C_R : ℝ} (hCR : 0 ≤ C_R)
    (hmMult_c : ContinuousOn (mMultOp ϱ k P lam Bhat Φ Z) (univ ×ˢ P.E))
    (hDxC1 : ∀ q : ℝ × ℝ → ℝ, PerX (N : ℝ) q → ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E) →
      ContinuousOn (dxT ϱ k lam P Z q) (univ ×ˢ P.E))
    (hDxC0 : ∀ q : ℝ × ℝ → ℝ, PerX (N : ℝ) q → ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E) →
      ContinuousOn (dxT ϱ none lamf P (fun _ => 0) q) (univ ×ˢ P.E))
    (hRv0 : ∀ (v : ℝ × ℝ → ℝ) (A : ℝ), PerX (N : ℝ) v → ContDiffOn ℝ (1 : ℕ) v (univ ×ˢ P.E) →
      0 ≤ A → HmLeJ (N : ℝ) P 0 0 v A → HmLeJ (N : ℝ) P 0 0 (RvOp ϱ k P lamf lam Bhat Φ Z v) (C_R * A))
    (U' : FullGalH P.lo P.hi K r) :
    ContinuousOn (R0Op ϱ k P lamf lam Bhat Φ Z (fullGalSynth N K r U')) (univ ×ˢ P.E) ∧
    (∫ p, (wtdFn P (R0Op ϱ k P lamf lam Bhat Φ Z (fullGalSynth N K r U')) p) ^ 2 ∂(cylMeasure (N : ℝ) P)) ≤
      C_R ^ 2 * ∫ p, (wtdFn P (fullGalSynth N K r U') p) ^ 2 ∂(cylMeasure (N : ℝ) P) := by
  have hlo := hP.lo_pos
  have hr1 : 1 ≤ r := by omega
  let f' := fullGalSynth N K r U'
  let w' := wtdFn P f'
  have hf'_cd : ContDiffOn ℝ (1 : ℕ) f' (univ ×ˢ P.E) :=
    (fullGalSynth_contDiffOn hP (N := N) (K := K) (r := r) hr U').of_le
      (by exact_mod_cast (show 1 ≤ r - 1 by omega))
  have hpf'_per : PerX (N : ℝ) (fun q => P.p q.2 * f' q) := fun p => by
    dsimp only [f']; rw [fullGalSynth_perX hN U' p]
  have hpf'_cd : ContDiffOn ℝ (1 : ℕ) (fun q => P.p q.2 * f' q) (univ ×ˢ P.E) := by
    have hp_sm : ContDiff ℝ ∞ P.p := by
      have : P.p = fun y => -deriv P.b y := funext fun y => by rw [hP.b_deriv]; ring
      rw [this]; exact (contDiff_infty_iff_deriv.1 hP.b_smooth).2.neg
    exact ((hp_sm.comp contDiff_snd).of_le (by simp)).contDiffOn.mul hf'_cd
  have hR0_c : ContinuousOn (R0Op ϱ k P lamf lam Bhat Φ Z f') (univ ×ˢ P.E) :=
    (hmMult_c.mul (fullGalSynth_continuousOn hP hr1 U')).add
      ((continuousOn_const.mul (hDxC1 _ hpf'_per hpf'_cd)).sub
        (continuousOn_const.mul (hDxC0 _ hpf'_per hpf'_cd)))
  refine ⟨hR0_c, ?_⟩
  have hw'_per : PerX (N : ℝ) w' := fun p => by dsimp only [w', wtdFn, f']; rw [fullGalSynth_perX hN U' p]
  have hw'_cd : ContDiffOn ℝ (1 : ℕ) w' (univ ×ˢ P.E) := by
    have hsg_cd : ContDiffOn ℝ (1 : ℕ) (fun q : ℝ × ℝ => Real.sign q.2) (univ ×ˢ P.E) := by
      intro p hp
      have hne : p.2 ≠ 0 := by intro h0; have := hp.2.1; rw [h0, abs_zero] at this; linarith
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact (contDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq (by
          filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds h1] with q hq
          exact Real.sign_of_neg hq) |>.contDiffWithinAt
      · exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq (by
          filter_upwards [((isOpen_Ioi (a := (0 : ℝ))).preimage continuous_snd).mem_nhds h2] with q hq
          exact Real.sign_of_pos hq) |>.contDiffWithinAt
    exact (hsg_cd.mul ((hP.φ_smooth.of_le (by simp)).comp contDiff_snd).contDiffOn).mul hf'_cd
  let Aw' : ℝ := √(∫ p, w' p ^ 2 ∂(cylMeasure (N : ℝ) P))
  have hAw'_nn : 0 ≤ Aw' := Real.sqrt_nonneg _
  have hw'_m : MemLp w' 2 (cylMeasure (N : ℝ) P) := by
    have hK' : IsCompact (Icc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ P.E) := isCompact_Icc.prod (isCompact_symE hlo)
    obtain ⟨M0, hM0⟩ := hK'.exists_bound_of_continuousOn
      (hw'_cd.continuousOn.mono (Set.prod_mono (subset_univ _) subset_rfl))
    have hcyl : cylMeasure (N : ℝ) P = volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ P.E) := by
      unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ P.E)) := by
      rw [← hcyl]; exact isFiniteMeasure_cylMeas hlo
    rw [hcyl]
    refine MemLp.of_bound
      ((hw'_cd.continuousOn.mono (Set.prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
        (measurableSet_Ioc.prod (measurableSet_symE hlo))) (max M0 0) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
    exact (hM0 q ⟨⟨hq.1.1.le, hq.1.2⟩, hq.2⟩).trans (le_max_left _ _)
  have hw'_hm0 : HmLeJ (N : ℝ) P 0 0 w' Aw' :=
    hmLe0_of_L2_sq hP hN hAw'_nn hw'_m (le_of_eq (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm)
  have hRv_sq := (L2_sq_of_hmLe0 hP hN (mul_nonneg hCR hAw'_nn) (hRv0 w' Aw' hw'_per hw'_cd hAw'_nn hw'_hm0)).2
  have hEq_int : (∫ p, wtdFn P (R0Op ϱ k P lamf lam Bhat Φ Z f') p ^ 2 ∂(cylMeasure (N : ℝ) P)) =
      ∫ p, RvOp ϱ k P lamf lam Bhat Φ Z w' p ^ 2 ∂(cylMeasure (N : ℝ) P) :=
    integral_congr_ae (Eventually.of_forall fun p => by dsimp only [w']; rw [wtdFn_R0Op_eq_RvOp])
  rw [hEq_int]
  refine hRv_sq.trans ?_
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private lemma late_rem_T_self_shift_bounds (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {N K r : ℕ} (hN : 1 ≤ N) (hK : 3 * N / 2 ≤ K) (hr : 2 ≤ r)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ < 1 / 4)
    {k : Option ℝ} {lamf lam Bhat : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {Z : ℝ × ℝ → ℝ}
    {M_cT M_RvT : ℝ} (hMcT : 0 ≤ M_cT) (hMRvT : 0 ≤ M_RvT)
    (hcT_bd : ∀ cs ss : ℕ → ℝ → ℝ,
      (∀ n ∈ bandTFinset N μ, ContDiffOn ℝ (1 : ℕ) (cs n) P.E ∧ ContDiffOn ℝ (1 : ℕ) (ss n) P.E) →
      let v : ℝ × ℝ → ℝ := fun p => ∑ n ∈ bandTFinset N μ,
        (cs n p.2 * cos ((n : ℝ) * p.1 / (N : ℝ)) + ss n p.2 * sin ((n : ℝ) * p.1 / (N : ℝ)))
      (∫ p, cylProj N (bandTFinset N μ : Set ℕ)
          (fun q => cSmOp ϱ k P lamf lam Bhat Φ Z q * dxFn v q) p ^ 2 ∂(cylMeasure (N : ℝ) P)) ≤
        M_cT ^ 2 * ∫ p, v p ^ 2 ∂(cylMeasure (N : ℝ) P))
    (hRvT_bd : ∀ cs ss : ℕ → ℝ → ℝ,
      (∀ n ∈ bandTFinset N μ, ContDiffOn ℝ (1 : ℕ) (cs n) P.E ∧ ContDiffOn ℝ (1 : ℕ) (ss n) P.E) →
      let v : ℝ × ℝ → ℝ := fun p => ∑ n ∈ bandTFinset N μ,
        (cs n p.2 * cos ((n : ℝ) * p.1 / (N : ℝ)) + ss n p.2 * sin ((n : ℝ) * p.1 / (N : ℝ)))
      (∫ p, cylProj N (bandTFinset N μ : Set ℕ)
          (RvOp ϱ k P lamf lam Bhat Φ Z v) p ^ 2 ∂(cylMeasure (N : ℝ) P)) ≤
        M_RvT ^ 2 * ∫ p, v p ^ 2 ∂(cylMeasure (N : ℝ) P))
    (U : FullGalH P.lo P.hi K r)
    (hcT_c : ContinuousOn (fun p => -cSmOp ϱ k P lamf lam Bhat Φ Z p *
      dxFn (fullGalSynth N K r (fullGalBandRestrict (bandTFinset N μ) U)) p) (univ ×ˢ P.E))
    (hRT_c : ContinuousOn (fun p => R0Op ϱ k P lamf lam Bhat Φ Z
      (fullGalSynth N K r (fullGalBandRestrict (bandTFinset N μ) U)) p) (univ ×ˢ P.E)) :
    let T := bandTFinset N μ
    let X₁ : ℝ := √(π * (N : ℝ)) * ‖fullGalToModeVec hP K r T (bandTFinset_subset_Icc hN hμ0 hμ hK) U‖
    √(π * (N : ℝ)) * ‖modeProjB hP hN T hcT_c‖ ≤ M_cT * X₁ ∧
    √(π * (N : ℝ)) * ‖modeProjB hP hN T hRT_c‖ ≤ M_RvT * X₁ := by
  intro T X₁
  have hlo := hP.lo_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hpiN : (0 : ℝ) < π * (N : ℝ) := by positivity
  have hr1 : 1 ≤ r := by omega
  let U_T := fullGalBandRestrict T U
  let cs : ℕ → ℝ → ℝ := fun n y => if hn : n ∈ Finset.Icc 1 K then
      Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (U.2 ⟨n, hn⟩).1 0 y else 0
  let ss : ℕ → ℝ → ℝ := fun n y => if hn : n ∈ Finset.Icc 1 K then
      Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (U.2 ⟨n, hn⟩).2 0 y else 0
  have hcd_cs : ∀ n ∈ T, ContDiffOn ℝ (1 : ℕ) (cs n) P.E ∧ ContDiffOn ℝ (1 : ℕ) (ss n) P.E := fun n hn => by
    have hnI := bandTFinset_subset_Icc hN hμ0 hμ hK hn
    have hsg1 : ContDiffOn ℝ (1 : ℕ) (fun y : ℝ => Real.sign y) P.E := by
      intro y hy
      have hne : y ≠ 0 := by intro h0; have := hy.1; rw [h0, abs_zero] at this; linarith
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact (contDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq (by
          filter_upwards [isOpen_Iio.mem_nhds h1] with z hz; exact Real.sign_of_neg hz) |>.contDiffWithinAt
      · exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq (by
          filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds h2] with z hz; exact Real.sign_of_pos hz) |>.contDiffWithinAt
    have h1d : ∀ u : H1D P.lo P.hi r, ContDiffOn ℝ (1 : ℕ) (H1D.derivRep P.lo P.hi r u 0) P.E := fun u => by
      have hle : ((1 : ℕ) : WithTop ℕ∞) ≤ ((r - 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast (show 1 ≤ r - 1 by omega)
      have h := (fullGalSynth_contDiffOn hP (N := N) (K := 0) (r := r) hr (u, fun _ => (0, 0))).of_le hle
      have hmap : ContDiffOn ℝ (1 : ℕ) (fun y : ℝ => ((0 : ℝ), y)) P.E :=
        ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contDiffOn
      exact (h.comp hmap fun y hy => ⟨trivial, hy⟩).congr fun y _ => by
        simp [fullGalSynth, trigSumH1D]
    have hcs_eq : ∀ y ∈ P.E, cs n y = Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (U.2 ⟨n, hnI⟩).1 0 y :=
      fun _ _ => by dsimp only [cs]; rw [dite_eq_left hnI]
    have hss_eq : ∀ y ∈ P.E, ss n y = Real.sign y * P.φ y * H1D.derivRep P.lo P.hi r (U.2 ⟨n, hnI⟩).2 0 y :=
      fun _ _ => by dsimp only [ss]; rw [dite_eq_left hnI]
    exact ⟨((hsg1.mul (hP.φ_smooth.of_le (by simp)).contDiffOn).mul (h1d _)).congr hcs_eq,
           ((hsg1.mul (hP.φ_smooth.of_le (by simp)).contDiffOn).mul (h1d _)).congr hss_eq⟩
  let vT : ℝ × ℝ → ℝ := fun p => ∑ n ∈ T, (cs n p.2 * cos ((n : ℝ) * p.1 / (N : ℝ)) +
    ss n p.2 * sin ((n : ℝ) * p.1 / (N : ℝ)))
  have hvT_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → vT p = wtdFn P (fullGalSynth N K r U_T) p := fun p hp => by
    have h0 : H1D.derivRep P.lo P.hi r (0 : H1D P.lo P.hi r) 0 p.2 = 0 := by
      have hz := fullGalSynth_zero hlo (N := N) (K := 0) (r := r) hr1 (show ((0, p.2) : ℝ × ℝ).2 ∈ P.E from hp)
      simpa [fullGalSynth, trigSumH1D] using hz
    dsimp only [vT, wtdFn, fullGalSynth, trigSumH1D, U_T, fullGalBandRestrict]
    rw [h0, zero_add, Finset.mul_sum]; symm
    have hsum_sub : (∑ i ∈ Finset.Icc 1 K, Real.sign p.2 * P.φ p.2 *
        (H1D.derivRep P.lo P.hi r (if h : i ∈ Finset.Icc 1 K then (if i ∈ T then U.2 ⟨i, h⟩ else 0).1 else 0) 0 p.2 *
            cos ((i : ℝ) * p.1 / (N : ℝ)) +
         H1D.derivRep P.lo P.hi r (if h : i ∈ Finset.Icc 1 K then (if i ∈ T then U.2 ⟨i, h⟩ else 0).2 else 0) 0 p.2 *
            sin ((i : ℝ) * p.1 / (N : ℝ)))) =
        ∑ i ∈ T, Real.sign p.2 * P.φ p.2 *
          (H1D.derivRep P.lo P.hi r (if h : i ∈ Finset.Icc 1 K then (if i ∈ T then U.2 ⟨i, h⟩ else 0).1 else 0) 0 p.2 *
              cos ((i : ℝ) * p.1 / (N : ℝ)) +
           H1D.derivRep P.lo P.hi r (if h : i ∈ Finset.Icc 1 K then (if i ∈ T then U.2 ⟨i, h⟩ else 0).2 else 0) 0 p.2 *
              sin ((i : ℝ) * p.1 / (N : ℝ))) := by
      symm
      refine Finset.sum_subset (bandTFinset_subset_Icc hN hμ0 hμ hK) fun i hi hnot => ?_
      simp only [hi, hnot, ↓reduceDIte, ↓reduceIte, Prod.fst_zero, Prod.snd_zero, h0]; ring
    rw [hsum_sub]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnI := bandTFinset_subset_Icc hN hμ0 hμ hK hn
    dsimp only [cs, ss]; simp only [hnI, hn, ↓reduceDIte, ↓reduceIte]; ring
  have hcyl : cylMeasure (N : ℝ) P = volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ P.E) := by
    unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hvT_sq : (∫ p, vT p ^ 2 ∂(cylMeasure (N : ℝ) P)) = X₁ ^ 2 := by
    rw [← (fullGal_band_L2_sq_bounds hP hN hr1 hμ0 hμ hK U).1]
    refine integral_congr_ae ?_
    rw [hcyl]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with p hp
    rw [hvT_eq p hp.2]
  constructor
  · refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt hpiN.le, modeProjB_norm_sq_eq_cylProj hP hN T (bandTFinset_subset_Icc hN hμ0 hμ hK) hcT_c]
    have hproj_eq : (∫ p, cylProj N (T : Set ℕ) (wtdFn P (fun q => -cSmOp ϱ k P lamf lam Bhat Φ Z q *
          dxFn (fullGalSynth N K r U_T) q)) p ^ 2 ∂(cylMeasure (N : ℝ) P)) =
        ∫ p, cylProj N (T : Set ℕ) (fun q => cSmOp ϱ k P lamf lam Bhat Φ Z q * dxFn vT q) p ^ 2
          ∂(cylMeasure (N : ℝ) P) := by
      refine integral_congr_ae ?_
      rw [hcyl]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with p hp
      have hslice : ∀ x : ℝ, wtdFn P (fun q => -cSmOp ϱ k P lamf lam Bhat Φ Z q *
            dxFn (fullGalSynth N K r U_T) q) (x, p.2) =
          -(cSmOp ϱ k P lamf lam Bhat Φ Z (x, p.2) * dxFn vT (x, p.2)) := fun x => by
        have hdx_eq : dxFn vT (x, p.2) = Real.sign p.2 * P.φ p.2 * dxFn (fullGalSynth N K r U_T) (x, p.2) := by
          have heq_x : (fun t => vT (t, p.2)) = fun t => Real.sign p.2 * P.φ p.2 * fullGalSynth N K r U_T (t, p.2) :=
            funext fun t => hvT_eq (t, p.2) hp.2
          dsimp only [dxFn]; rw [heq_x, deriv_const_mul_field]
        dsimp only [wtdFn]; rw [hdx_eq]; ring
      have hcp_neg : cylProj N (T : Set ℕ) (wtdFn P (fun q => -cSmOp ϱ k P lamf lam Bhat Φ Z q *
            dxFn (fullGalSynth N K r U_T) q)) p =
          -cylProj N (T : Set ℕ) (fun q => cSmOp ϱ k P lamf lam Bhat Φ Z q * dxFn vT q) p := by
        unfold cylProj cylMode0 cylModeC cylModeS
        rw [← tsum_neg]; refine tsum_congr fun n => ?_; simp_rw [hslice]; split_ifs
        · simp only [intervalIntegral.integral_neg, mul_neg]
        · simp only [neg_mul, intervalIntegral.integral_neg, mul_neg]; ring
        · simp
      rw [hcp_neg, neg_sq]
    rw [hproj_eq]
    calc _ ≤ M_cT ^ 2 * ∫ p, vT p ^ 2 ∂(cylMeasure (N : ℝ) P) := hcT_bd cs ss hcd_cs
      _ = (M_cT * X₁) ^ 2 := by rw [hvT_sq, ← mul_pow]
  · refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt hpiN.le, modeProjB_norm_sq_eq_cylProj hP hN T (bandTFinset_subset_Icc hN hμ0 hμ hK) hRT_c]
    have hproj_eq : (∫ p, cylProj N (T : Set ℕ) (wtdFn P (fun q => R0Op ϱ k P lamf lam Bhat Φ Z
          (fullGalSynth N K r U_T) q)) p ^ 2 ∂(cylMeasure (N : ℝ) P)) =
        ∫ p, cylProj N (T : Set ℕ) (RvOp ϱ k P lamf lam Bhat Φ Z vT) p ^ 2 ∂(cylMeasure (N : ℝ) P) := by
      refine integral_congr_ae ?_
      rw [hcyl]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with p hp
      have hslice : ∀ x : ℝ, wtdFn P (fun q => R0Op ϱ k P lamf lam Bhat Φ Z (fullGalSynth N K r U_T) q) (x, p.2) =
          RvOp ϱ k P lamf lam Bhat Φ Z vT (x, p.2) := fun x => by
        rw [wtdFn_R0Op_eq_RvOp]
        have hφ_eq : (fun q : ℝ × ℝ => P.φ q.2 * wtdFn P (fullGalSynth N K r U_T) q) =
            fun q : ℝ × ℝ => P.φ q.2 * vT q := by
          funext q
          by_cases hqE : q.2 ∈ P.E
          · rw [hvT_eq q hqE]
          · rw [profile_φ_zero_of_not_mem_E hP hqE, zero_mul, zero_mul]
        dsimp only [RvOp]; rw [hvT_eq (x, p.2) hp.2, hφ_eq]
      have hcp : cylProj N (T : Set ℕ) (wtdFn P (fun q => R0Op ϱ k P lamf lam Bhat Φ Z
            (fullGalSynth N K r U_T) q)) p =
          cylProj N (T : Set ℕ) (RvOp ϱ k P lamf lam Bhat Φ Z vT) p := by
        unfold cylProj cylMode0 cylModeC cylModeS
        refine tsum_congr fun n => ?_
        split_ifs
        · simp_rw [hslice]
        · simp_rw [hslice]
        · rfl
      rw [hcp]
    rw [hproj_eq]
    calc _ ≤ M_RvT ^ 2 * ∫ p, vT p ^ 2 ∂(cylMeasure (N : ℝ) P) := hRvT_bd cs ss hcd_cs
      _ = (M_RvT * X₁) ^ 2 := by rw [hvT_sq, ← mul_pow]

/-- Modular final assembly of the 5 band bounds in `late_rem_band_bounds` (keeps the proof
context lean and well below Lean's heartbeat budget). -/
private lemma late_rem_band_assemble {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N K r : ℕ} (hN : 1 ≤ N) (hK : 3 * N / 2 ≤ K) (hr : 2 ≤ r)
    {L lamf μ Mφ M_c M_R M_T M_cr C_blk C_U C_nl : ℝ}
    (_hLpos : 0 < L) (hμ0 : 0 < μ) (hμ : μ < 1 / 4)
    (hMφ : 0 ≤ Mφ) (hMc : 0 ≤ M_c) (hMR : 0 ≤ M_R) (_hMT : 0 ≤ M_T) (hMcr : 0 ≤ M_cr)
    (_hCU : 0 ≤ C_U) (hCnl : 0 ≤ C_nl) (hlamf_ge : (2 / 3 : ℝ) * S.lamC ≤ lamf)
    (hCblk_Mφ : Mφ ≤ C_blk)
    (hCblk_T1 : M_T + (3 / 2 : ℝ) * M_cr ≤ C_blk * L ^ (-28 : ℝ))
    (hCblk_22 : (5 / 2 : ℝ) * M_c + M_R ≤ C_blk * L ^ (-22 : ℝ))
    (hCblk_self : (C_U + C_nl / ((2 / 3 : ℝ) * S.lamC)) * M_c ≤ C_blk * L ^ (-22 : ℝ))
    (hSelf : ∀ {N K r : ℕ} (hN : 1 ≤ N), 2 ≤ r → ∀ {lamf : ℝ} (hlamf : 0 < lamf)
      {c_tr : ℝ × ℝ → ℝ} {M_c M_c2 : ℝ}, 0 ≤ M_c → 0 ≤ M_c2 → PerX (N : ℝ) c_tr →
      CmLe S.P 2 c_tr M_c2 → (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → |c_tr p| ≤ M_c ∧ |dxFn c_tr p| ≤ M_c) →
      ∀ U_H : FullGalH S.P.lo S.P.hi K r,
      (U_H.1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ bandHFinset N K → U_H.2 n = 0) →
      ∀ hg_c : ContinuousOn (fun p => -c_tr p * dxFn (fullGalSynth N K r U_H) p) (univ ×ˢ S.P.E),
      let B := bandHFinset N K
      have hB := bandHFinset_subset_Icc N K
      let V_H := fullGalToModeVec hS.strip K r B hB U_H
      |⟪modeProjB hS.strip hN B hg_c, bandCoercOpH hS (K := K) hN hlamf V_H⟫| ≤
        (C_U + C_nl / lamf) * M_c * ‖V_H‖ ^ 2)
    (U : FullGalH S.P.lo S.P.hi K r)
    {c_sm c_cr c_tot c_tot_Zs R_f R_T R_2 Fs : ℝ × ℝ → ℝ} {A_F : ℝ}
    (hAF : 0 ≤ A_F)
    (hcsm_c : ContinuousOn c_sm (univ ×ˢ S.P.E))
    (hccr_c : ContinuousOn c_cr (univ ×ˢ S.P.E))
    (hccr_bd : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → |c_cr p| ≤ M_cr)
    (hctot_eq : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → c_tot p = c_tot_Zs p)
    (hctot_sum : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → c_tot p = c_sm p + c_cr p)
    (hctot_per : PerX (N : ℝ) c_tot_Zs)
    (hctot_cm2 : CmLe S.P 2 c_tot_Zs M_c)
    (hctot_bd : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → |c_tot_Zs p| ≤ M_c ∧ |dxFn c_tot_Zs p| ≤ M_c)
    (hRf_c : ContinuousOn R_f (univ ×ˢ S.P.E))
    (hRT_c : ContinuousOn R_T (univ ×ˢ S.P.E))
    (hR2_c : ContinuousOn R_2 (univ ×ˢ S.P.E))
    (hR_split : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → R_f p = R_T p + R_2 p)
    (hRf_sq : (∫ p, wtdFn S.P R_f p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤
      M_R ^ 2 * ∫ p, wtdFn S.P (fullGalSynth N K r U) p ^ 2 ∂(cylMeasure (N : ℝ) S.P))
    (hR2_sq : (∫ p, wtdFn S.P R_2 p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤
      M_R ^ 2 * ∫ p, wtdFn S.P (fullGalSynth N K r (fullGalMode0Restrict U +
        fullGalBandRestrict (bandOposFinset N μ) U + fullGalBandRestrict (bandHFinset N K) U)) p ^ 2
        ∂(cylMeasure (N : ℝ) S.P))
    (hFs_c : ContinuousOn Fs (univ ×ˢ S.P.E))
    (hwFs_L2 : (∫ p, wtdFn S.P Fs p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤ (Mφ * A_F) ^ 2)
    (hT_self : ∀ (hcT_c : ContinuousOn (fun p => -c_sm p *
        dxFn (fullGalSynth N K r (fullGalBandRestrict (bandTFinset N μ) U)) p) (univ ×ˢ S.P.E)),
      √(π * (N : ℝ)) * ‖modeProjB hS.strip hN (bandTFinset N μ) hcT_c‖ +
      √(π * (N : ℝ)) * ‖modeProjB hS.strip hN (bandTFinset N μ) hRT_c‖ ≤
        M_T * (√(π * (N : ℝ)) * ‖fullGalToModeVec hS.strip K r (bandTFinset N μ)
          (bandTFinset_subset_Icc hN hμ0 hμ hK) U‖)) :
    let T := bandTFinset N μ
    let O := bandOposFinset N μ
    let H := bandHFinset N K
    let f := fullGalSynth N K r U
    let rem_full : ℝ × ℝ → ℝ := fun p => -c_tot p * dxFn f p + R_f p + Fs p
    let g_self : ℝ × ℝ → ℝ := fun p => -c_tot p * dxFn (fullGalSynth N K r (fullGalBandRestrict H U)) p
    let g_ext : ℝ × ℝ → ℝ := fun p =>
      -c_tot p * dxFn (fullGalSynth N K r
        (fullGalMode0Restrict U + fullGalBandRestrict T U + fullGalBandRestrict O U)) p + R_f p + Fs p
    let V_T := fullGalToModeVec hS.strip K r T (bandTFinset_subset_Icc hN hμ0 hμ hK) U
    let V_O := fullGalToModeVec hS.strip K r O (bandOposFinset_subset_Icc hK) U
    let V_H := fullGalToModeVec hS.strip K r H (bandHFinset_subset_Icc N K) U
    let X₁ : ℝ := √(π * (N : ℝ)) * ‖V_T‖
    let X₂ : ℝ := √(2 * π * (N : ℝ)) * ‖wtdH1DCLM hS.strip r U.1‖ +
      √(π * (N : ℝ)) * ‖V_O‖ + √(π * (N : ℝ)) * ‖V_H‖
    ∃ (hrem_c : ContinuousOn rem_full (univ ×ˢ S.P.E))
      (hself_c : ContinuousOn g_self (univ ×ˢ S.P.E))
      (hext_c : ContinuousOn g_ext (univ ×ˢ S.P.E)),
      (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → rem_full p = g_self p + g_ext p) ∧
      √(π * (N : ℝ)) * ‖modeProjB hS.strip hN T hrem_c‖ ≤
        C_blk * (A_F + L ^ (-28 : ℝ) * X₁ + L ^ (-22 : ℝ) * X₂) ∧
      √(π * (N : ℝ)) * ‖modeProjB hS.strip hN O hrem_c‖ ≤
        C_blk * (A_F + L ^ (-22 : ℝ) * X₁ + L ^ (-22 : ℝ) * X₂) ∧
      √(2 * π * (N : ℝ)) * ‖modeProj0 hS.strip hN hrem_c‖ ≤
        C_blk * (A_F + L ^ (-22 : ℝ) * X₁ + L ^ (-22 : ℝ) * X₂) ∧
      (∀ (hlamf : 0 < lamf),
        |⟪modeProjB hS.strip hN H hself_c, bandCoercOpH hS (K := K) hN hlamf V_H⟫| ≤
          (C_blk * L ^ (-22 : ℝ)) * ‖V_H‖ ^ 2) ∧
      √(π * (N : ℝ)) * ‖modeProjB hS.strip hN H hext_c‖ ≤
        C_blk * (A_F + L ^ (-22 : ℝ) * X₁ + L ^ (-22 : ℝ) * X₂) := by
  intro T O H f rem_full g_self g_ext V_T V_O V_H X₁ X₂
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hσ : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hr1 : 1 ≤ r := by omega
  let U₀ := fullGalMode0Restrict U
  let U_T := fullGalBandRestrict T U
  let U_O := fullGalBandRestrict O U
  let U_H := fullGalBandRestrict H U
  have hdx_c : ∀ U' : FullGalH S.P.lo S.P.hi K r, ContinuousOn (dxFn (fullGalSynth N K r U')) (univ ×ˢ S.P.E) := fun U' =>
    (fullGalSynth_continuousOn hP hr1 _).congr fun p hp => dxFn_fullGalSynth hlo hr1 U' hp.2
  have hctot_c : ContinuousOn c_tot (univ ×ˢ S.P.E) :=
    hctot_cm2.1.continuousOn.congr fun p hp => hctot_eq p hp.2
  have hrem_c : ContinuousOn rem_full (univ ×ˢ S.P.E) := ((hctot_c.neg).mul (hdx_c U)).add hRf_c |>.add hFs_c
  have hself_c : ContinuousOn g_self (univ ×ˢ S.P.E) := (hctot_c.neg).mul (hdx_c U_H)
  have hext_c : ContinuousOn g_ext (univ ×ˢ S.P.E) :=
    ((hctot_c.neg).mul (hdx_c (U₀ + U_T + U_O))).add hRf_c |>.add hFs_c
  have hU_decomp : U = (U₀ + U_T + U_O) + U_H := fullGal_band_decomp hN hμ0 hμ hK U
  have hrem_split : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → rem_full p = g_self p + g_ext p := fun p hp => by
    have hdx_add : dxFn f p = dxFn (fullGalSynth N K r (U₀ + U_T + U_O)) p + dxFn (fullGalSynth N K r U_H) p := by
      dsimp only [f]
      rw [hU_decomp, dxFn_fullGalSynth hlo hr1 _ hp, dxFn_fullGalSynth hlo hr1 _ hp, dxFn_fullGalSynth hlo hr1 _ hp,
        map_add, fullGalSynth_add hlo hlt hr1 _ _ hp]
    dsimp only [rem_full, g_self, g_ext]; rw [hdx_add]; ring
  obtain ⟨_, hX2_sq_le, hXall_sq_le, hdx_U0⟩ := fullGal_band_L2_sq_bounds hP hN hr1 hμ0 hμ hK U
  have hdx_all : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      dxFn f p = dxFn (fullGalSynth N K r U_T) p + dxFn (fullGalSynth N K r U_O) p +
        dxFn (fullGalSynth N K r U_H) p := fun p hp => by
    dsimp only [f]
    rw [hU_decomp, dxFn_fullGalSynth hlo hr1 _ hp, dxFn_fullGalSynth hlo hr1 _ hp,
      dxFn_fullGalSynth hlo hr1 _ hp, dxFn_fullGalSynth hlo hr1 _ hp, map_add, map_add, map_add,
      fullGalSynth_add hlo hlt hr1 _ _ hp, fullGalSynth_add hlo hlt hr1 _ _ hp,
      fullGalSynth_add hlo hlt hr1 _ _ hp, ← dxFn_fullGalSynth hlo hr1 U₀ hp, hdx_U0 p hp, zero_add]
  have hgself_Zs_c : ContinuousOn (fun p => -c_tot_Zs p * dxFn (fullGalSynth N K r U_H) p) (univ ×ˢ S.P.E) :=
    (hctot_cm2.1.continuousOn.neg).mul (hdx_c U_H)
  have hlow_H_T := modeProj_low_of_high_transport_le hP hN hr T (bandTFinset_subset_Icc hN hμ0 hμ hK)
    (fun _ hn => bandT_rat_le hμ hn) hMc hctot_per (hctot_cm2.1.of_le (by norm_num)) hctot_bd U_H
    (fullGalBandRestrict_supp H U) hgself_Zs_c
  have hlow_H_O := modeProj_low_of_high_transport_le hP hN hr O (bandOposFinset_subset_Icc hK)
    (fun _ hn => bandOpos_rat_le hN hn) hMc hctot_per (hctot_cm2.1.of_le (by norm_num)) hctot_bd U_H
    (fullGalBandRestrict_supp H U) hgself_Zs_c
  have hX1_nn : 0 ≤ X₁ := by dsimp only [X₁]; positivity
  have hX2_nn : 0 ≤ X₂ := by dsimp only [X₂]; positivity
  have hVO_nn : 0 ≤ √(π * (N : ℝ)) * ‖V_O‖ := by positivity
  have hVH_nn : 0 ≤ √(π * (N : ℝ)) * ‖V_H‖ := by positivity
  have hsum_OH : √(π * (N : ℝ)) * ‖V_O‖ + √(π * (N : ℝ)) * ‖V_H‖ ≤ X₂ := by
    dsimp only [X₂]; linarith [show 0 ≤ √(2 * π * (N : ℝ)) * ‖wtdH1DCLM hP r U.1‖ by positivity]
  let g_T : ℝ × ℝ → ℝ := fun p => -c_tot_Zs p * dxFn (fullGalSynth N K r U_T) p
  let g_O : ℝ × ℝ → ℝ := fun p => -c_tot_Zs p * dxFn (fullGalSynth N K r U_O) p
  have hgT_c : ContinuousOn g_T (univ ×ˢ S.P.E) := (hctot_cm2.1.continuousOn.neg).mul (hdx_c U_T)
  have hgO_c : ContinuousOn g_O (univ ×ˢ S.P.E) := (hctot_cm2.1.continuousOn.neg).mul (hdx_c U_O)
  have hgT_sq : (∫ p, wtdFn S.P g_T p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤ ((3 / 2 : ℝ) * M_c * X₁) ^ 2 := by
    have h1 := low_band_transport_L2_sq hP hN hr1 hMc hctot_cm2.1.continuousOn
      (fun p hp => (hctot_bd p hp).1) T (bandTFinset_subset_Icc hN hμ0 hμ hK) (fun _ hn => bandT_rat_le hμ hn)
      U_T (fullGalBandRestrict_supp T U)
    rwa [fullGalToModeVec_bandRestrict_self] at h1
  have hgO_sq : (∫ p, wtdFn S.P g_O p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤
      ((3 / 2 : ℝ) * M_c * (√(π * (N : ℝ)) * ‖V_O‖)) ^ 2 := by
    have h1 := low_band_transport_L2_sq hP hN hr1 hMc hctot_cm2.1.continuousOn
      (fun p hp => (hctot_bd p hp).1) O (bandOposFinset_subset_Icc hK) (fun _ hn => bandOpos_rat_le hN hn)
      U_O (fullGalBandRestrict_supp O U)
    rwa [fullGalToModeVec_bandRestrict_self] at h1
  have hgRf_sq : (∫ p, wtdFn S.P R_f p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤ (M_R * (X₁ + X₂)) ^ 2 := by
    calc _ ≤ M_R ^ 2 * ∫ p, wtdFn S.P f p ^ 2 ∂(cylMeasure (N : ℝ) S.P) := hRf_sq
      _ ≤ M_R ^ 2 * (X₁ + X₂) ^ 2 := mul_le_mul_of_nonneg_left hXall_sq_le (sq_nonneg _)
      _ = (M_R * (X₁ + X₂)) ^ 2 := by ring
  have h1' : Mφ * A_F ≤ C_blk * A_F := mul_le_mul_of_nonneg_right hCblk_Mφ hAF
  have h2' : ((5 / 2 : ℝ) * M_c + M_R) * X₁ ≤ C_blk * L ^ (-22 : ℝ) * X₁ :=
    mul_le_mul_of_nonneg_right hCblk_22 hX1_nn
  have h3' : ((5 / 2 : ℝ) * M_c + M_R) * X₂ ≤ C_blk * L ^ (-22 : ℝ) * X₂ :=
    mul_le_mul_of_nonneg_right hCblk_22 hX2_nn
  have hVO_H_52 : (3 / 2 : ℝ) * M_c * (√(π * (N : ℝ)) * ‖V_O‖) + (5 / 2 : ℝ) * M_c * (√(π * (N : ℝ)) * ‖V_H‖) ≤
      (5 / 2 : ℝ) * M_c * X₂ := by
    have hA : (3 / 2 : ℝ) * M_c * (√(π * (N : ℝ)) * ‖V_O‖) ≤ (5 / 2 : ℝ) * M_c * (√(π * (N : ℝ)) * ‖V_O‖) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hMc) hVO_nn
    have hB : (5 / 2 : ℝ) * M_c * (√(π * (N : ℝ)) * ‖V_O‖ + √(π * (N : ℝ)) * ‖V_H‖) ≤ (5 / 2 : ℝ) * M_c * X₂ :=
      mul_le_mul_of_nonneg_left hsum_OH (by positivity)
    linarith
  have hT_32_52 : (3 / 2 : ℝ) * M_c * X₁ ≤ (5 / 2 : ℝ) * M_c * X₁ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hMc) hX1_nn
  refine ⟨hrem_c, hself_c, hext_c, hrem_split, ?_, ?_, ?_, ?_, ?_⟩
  · -- **(b) Band `T`:**
    let g_cT : ℝ × ℝ → ℝ := fun p => -c_sm p * dxFn (fullGalSynth N K r U_T) p
    let g_crT : ℝ × ℝ → ℝ := fun p => -c_cr p * dxFn (fullGalSynth N K r U_T) p
    have hcT_c : ContinuousOn g_cT (univ ×ˢ S.P.E) := (hcsm_c.neg).mul (hdx_c U_T)
    have hcrT_c : ContinuousOn g_crT (univ ×ˢ S.P.E) := (hccr_c.neg).mul (hdx_c U_T)
    have hsum_eq : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        rem_full p = (((((g_cT p + g_crT p) + g_O p) + (-c_tot_Zs p * dxFn (fullGalSynth N K r U_H) p)) + R_T p) + R_2 p) + Fs p := fun p hp => by
      have h1 := hctot_eq p hp
      have h2 := hctot_sum p hp
      dsimp only [rem_full, g_cT, g_crT, g_O]
      rw [hdx_all p hp, hR_split p hp]
      calc -c_tot p * (dxFn (fullGalSynth N K r U_T) p + dxFn (fullGalSynth N K r U_O) p +
              dxFn (fullGalSynth N K r U_H) p) + (R_T p + R_2 p) + Fs p
          = -(c_sm p + c_cr p) * dxFn (fullGalSynth N K r U_T) p +
            -c_tot_Zs p * dxFn (fullGalSynth N K r U_O) p +
            -c_tot_Zs p * dxFn (fullGalSynth N K r U_H) p + R_T p + R_2 p + Fs p := by
              rw [← h2, ← h1]; ring
        _ = _ := by ring
    rw [modeProjB_congr hP hN T hrem_c ((((((hcT_c.add hcrT_c).add hgO_c).add hgself_Zs_c).add hRT_c).add hR2_c).add hFs_c) hsum_eq,
      modeProjB_add hP hN T (((((hcT_c.add hcrT_c).add hgO_c).add hgself_Zs_c).add hRT_c).add hR2_c) hFs_c,
      modeProjB_add hP hN T ((((hcT_c.add hcrT_c).add hgO_c).add hgself_Zs_c).add hRT_c) hR2_c,
      modeProjB_add hP hN T (((hcT_c.add hcrT_c).add hgO_c).add hgself_Zs_c) hRT_c,
      modeProjB_add hP hN T ((hcT_c.add hcrT_c).add hgO_c) hgself_Zs_c,
      modeProjB_add hP hN T (hcT_c.add hcrT_c) hgO_c,
      modeProjB_add hP hN T hcT_c hcrT_c]
    have htri : ‖modeProjB hP hN T hcT_c + modeProjB hP hN T hcrT_c + modeProjB hP hN T hgO_c +
        modeProjB hP hN T hgself_Zs_c + modeProjB hP hN T hRT_c + modeProjB hP hN T hR2_c + modeProjB hP hN T hFs_c‖ ≤
        ‖modeProjB hP hN T hcT_c‖ + ‖modeProjB hP hN T hcrT_c‖ + ‖modeProjB hP hN T hgO_c‖ +
        ‖modeProjB hP hN T hgself_Zs_c‖ + ‖modeProjB hP hN T hRT_c‖ + ‖modeProjB hP hN T hR2_c‖ + ‖modeProjB hP hN T hFs_c‖ := by
      have h1 := norm_add_le (modeProjB hP hN T hcT_c + modeProjB hP hN T hcrT_c + modeProjB hP hN T hgO_c +
          modeProjB hP hN T hgself_Zs_c + modeProjB hP hN T hRT_c + modeProjB hP hN T hR2_c) (modeProjB hP hN T hFs_c)
      have h2 := norm_add_le (modeProjB hP hN T hcT_c + modeProjB hP hN T hcrT_c + modeProjB hP hN T hgO_c +
          modeProjB hP hN T hgself_Zs_c + modeProjB hP hN T hRT_c) (modeProjB hP hN T hR2_c)
      have h3 := norm_add_le (modeProjB hP hN T hcT_c + modeProjB hP hN T hcrT_c + modeProjB hP hN T hgO_c +
          modeProjB hP hN T hgself_Zs_c) (modeProjB hP hN T hRT_c)
      have h4 := norm_add_le (modeProjB hP hN T hcT_c + modeProjB hP hN T hcrT_c + modeProjB hP hN T hgO_c)
          (modeProjB hP hN T hgself_Zs_c)
      have h5 := norm_add_le (modeProjB hP hN T hcT_c + modeProjB hP hN T hcrT_c) (modeProjB hP hN T hgO_c)
      have h6 := norm_add_le (modeProjB hP hN T hcT_c) (modeProjB hP hN T hcrT_c)
      linarith
    have hb_self := hT_self hcT_c
    have hb_crT : √(π * (N : ℝ)) * ‖modeProjB hP hN T hcrT_c‖ ≤ (3 / 2 : ℝ) * M_cr * X₁ := by
      refine projB_le_of_sq hP hN T (bandTFinset_subset_Icc hN hμ0 hμ hK) hcrT_c (by positivity) ?_
      have h1 := low_band_transport_L2_sq hP hN hr1 hMcr hccr_c hccr_bd T
        (bandTFinset_subset_Icc hN hμ0 hμ hK) (fun _ hn => bandT_rat_le hμ hn) U_T (fullGalBandRestrict_supp T U)
      rwa [fullGalToModeVec_bandRestrict_self] at h1
    have hb_O : √(π * (N : ℝ)) * ‖modeProjB hP hN T hgO_c‖ ≤ (3 / 2 : ℝ) * M_c * (√(π * (N : ℝ)) * ‖V_O‖) :=
      projB_le_of_sq hP hN T (bandTFinset_subset_Icc hN hμ0 hμ hK) hgO_c (by positivity) hgO_sq
    have hb_H : √(π * (N : ℝ)) * ‖modeProjB hP hN T hgself_Zs_c‖ ≤
        (5 / 2 : ℝ) * M_c * (√(π * (N : ℝ)) * ‖V_H‖) := by
      have := hlow_H_T.1; rwa [fullGalToModeVec_bandRestrict_self] at this
    have hb_R2 : √(π * (N : ℝ)) * ‖modeProjB hP hN T hR2_c‖ ≤ M_R * X₂ := by
      refine projB_le_of_sq hP hN T (bandTFinset_subset_Icc hN hμ0 hμ hK) hR2_c (by positivity) ?_
      calc _ ≤ M_R ^ 2 * ∫ p, wtdFn S.P (fullGalSynth N K r (U₀ + U_O + U_H)) p ^ 2 ∂(cylMeasure (N : ℝ) S.P) := hR2_sq
        _ ≤ M_R ^ 2 * X₂ ^ 2 := mul_le_mul_of_nonneg_left hX2_sq_le (sq_nonneg _)
        _ = (M_R * X₂) ^ 2 := by ring
    have hb_Fs : √(π * (N : ℝ)) * ‖modeProjB hP hN T hFs_c‖ ≤ Mφ * A_F :=
      projB_le_of_sq hP hN T (bandTFinset_subset_Icc hN hμ0 hμ hK) hFs_c (by positivity) hwFs_L2
    have hmul_tri := mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg (π * (N : ℝ)))
    have h2T : (M_T + (3 / 2 : ℝ) * M_cr) * X₁ ≤ C_blk * L ^ (-28 : ℝ) * X₁ :=
      mul_le_mul_of_nonneg_right hCblk_T1 hX1_nn
    have hcomb : √(π * (N : ℝ)) * (‖modeProjB hP hN T hcT_c‖ + ‖modeProjB hP hN T hcrT_c‖ +
        ‖modeProjB hP hN T hgO_c‖ + ‖modeProjB hP hN T hgself_Zs_c‖ + ‖modeProjB hP hN T hRT_c‖ +
        ‖modeProjB hP hN T hR2_c‖ + ‖modeProjB hP hN T hFs_c‖) ≤
        Mφ * A_F + (M_T + (3 / 2 : ℝ) * M_cr) * X₁ + ((5 / 2 : ℝ) * M_c + M_R) * X₂ := by
      have hb_self' : √(π * (N : ℝ)) * ‖modeProjB hP hN T hcT_c‖ +
          √(π * (N : ℝ)) * ‖modeProjB hP hN T hRT_c‖ ≤ M_T * X₁ := hb_self
      calc √(π * (N : ℝ)) * (‖modeProjB hP hN T hcT_c‖ + ‖modeProjB hP hN T hcrT_c‖ +
              ‖modeProjB hP hN T hgO_c‖ + ‖modeProjB hP hN T hgself_Zs_c‖ + ‖modeProjB hP hN T hRT_c‖ +
              ‖modeProjB hP hN T hR2_c‖ + ‖modeProjB hP hN T hFs_c‖)
          = (√(π * (N : ℝ)) * ‖modeProjB hP hN T hcT_c‖ + √(π * (N : ℝ)) * ‖modeProjB hP hN T hRT_c‖) +
            √(π * (N : ℝ)) * ‖modeProjB hP hN T hcrT_c‖ +
            (√(π * (N : ℝ)) * ‖modeProjB hP hN T hgO_c‖ + √(π * (N : ℝ)) * ‖modeProjB hP hN T hgself_Zs_c‖) +
            √(π * (N : ℝ)) * ‖modeProjB hP hN T hR2_c‖ + √(π * (N : ℝ)) * ‖modeProjB hP hN T hFs_c‖ := by ring
        _ ≤ M_T * X₁ + (3 / 2 : ℝ) * M_cr * X₁ +
            ((3 / 2 : ℝ) * M_c * (√(π * (N : ℝ)) * ‖V_O‖) + (5 / 2 : ℝ) * M_c * (√(π * (N : ℝ)) * ‖V_H‖)) +
            M_R * X₂ + Mφ * A_F := by linarith
        _ ≤ M_T * X₁ + (3 / 2 : ℝ) * M_cr * X₁ + (5 / 2 : ℝ) * M_c * X₂ + M_R * X₂ + Mφ * A_F := by linarith [hVO_H_52]
        _ = Mφ * A_F + (M_T + (3 / 2 : ℝ) * M_cr) * X₁ + ((5 / 2 : ℝ) * M_c + M_R) * X₂ := by ring
    calc _ ≤ Mφ * A_F + (M_T + (3 / 2 : ℝ) * M_cr) * X₁ + ((5 / 2 : ℝ) * M_c + M_R) * X₂ := hmul_tri.trans hcomb
      _ ≤ C_blk * A_F + C_blk * L ^ (-28 : ℝ) * X₁ + C_blk * L ^ (-22 : ℝ) * X₂ :=
            add_le_add (add_le_add h1' h2T) h3'
      _ = C_blk * (A_F + L ^ (-28 : ℝ) * X₁ + L ^ (-22 : ℝ) * X₂) := by ring
  · -- **(c) Band `Opos`:**
    have hsum_eq : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        rem_full p = (((g_T p + g_O p) + (-c_tot_Zs p * dxFn (fullGalSynth N K r U_H) p)) + R_f p) + Fs p := fun p hp => by
      dsimp only [rem_full, g_T, g_O]; rw [hdx_all p hp, hctot_eq p hp]; ring
    rw [modeProjB_congr hP hN O hrem_c ((((hgT_c.add hgO_c).add hgself_Zs_c).add hRf_c).add hFs_c) hsum_eq,
      modeProjB_add hP hN O (((hgT_c.add hgO_c).add hgself_Zs_c).add hRf_c) hFs_c,
      modeProjB_add hP hN O ((hgT_c.add hgO_c).add hgself_Zs_c) hRf_c,
      modeProjB_add hP hN O (hgT_c.add hgO_c) hgself_Zs_c,
      modeProjB_add hP hN O hgT_c hgO_c]
    have htri : ‖modeProjB hP hN O hgT_c + modeProjB hP hN O hgO_c + modeProjB hP hN O hgself_Zs_c +
        modeProjB hP hN O hRf_c + modeProjB hP hN O hFs_c‖ ≤
        ‖modeProjB hP hN O hgT_c‖ + ‖modeProjB hP hN O hgO_c‖ + ‖modeProjB hP hN O hgself_Zs_c‖ +
        ‖modeProjB hP hN O hRf_c‖ + ‖modeProjB hP hN O hFs_c‖ := by
      have h1 := norm_add_le (modeProjB hP hN O hgT_c + modeProjB hP hN O hgO_c + modeProjB hP hN O hgself_Zs_c +
          modeProjB hP hN O hRf_c) (modeProjB hP hN O hFs_c)
      have h2 := norm_add_le (modeProjB hP hN O hgT_c + modeProjB hP hN O hgO_c + modeProjB hP hN O hgself_Zs_c)
          (modeProjB hP hN O hRf_c)
      have h3 := norm_add_le (modeProjB hP hN O hgT_c + modeProjB hP hN O hgO_c) (modeProjB hP hN O hgself_Zs_c)
      have h4 := norm_add_le (modeProjB hP hN O hgT_c) (modeProjB hP hN O hgO_c)
      linarith
    have hb_T : √(π * (N : ℝ)) * ‖modeProjB hP hN O hgT_c‖ ≤ (3 / 2 : ℝ) * M_c * X₁ :=
      projB_le_of_sq hP hN O (bandOposFinset_subset_Icc hK) hgT_c (by positivity) hgT_sq
    have hb_O : √(π * (N : ℝ)) * ‖modeProjB hP hN O hgO_c‖ ≤ (3 / 2 : ℝ) * M_c * (√(π * (N : ℝ)) * ‖V_O‖) :=
      projB_le_of_sq hP hN O (bandOposFinset_subset_Icc hK) hgO_c (by positivity) hgO_sq
    have hb_H : √(π * (N : ℝ)) * ‖modeProjB hP hN O hgself_Zs_c‖ ≤
        (5 / 2 : ℝ) * M_c * (√(π * (N : ℝ)) * ‖V_H‖) := by
      have := hlow_H_O.1; rwa [fullGalToModeVec_bandRestrict_self] at this
    have hb_Rf : √(π * (N : ℝ)) * ‖modeProjB hP hN O hRf_c‖ ≤ M_R * (X₁ + X₂) :=
      projB_le_of_sq hP hN O (bandOposFinset_subset_Icc hK) hRf_c (by positivity) hgRf_sq
    have hb_Fs : √(π * (N : ℝ)) * ‖modeProjB hP hN O hFs_c‖ ≤ Mφ * A_F :=
      projB_le_of_sq hP hN O (bandOposFinset_subset_Icc hK) hFs_c (by positivity) hwFs_L2
    have hmul_tri := mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg (π * (N : ℝ)))
    have hcomb : √(π * (N : ℝ)) * (‖modeProjB hP hN O hgT_c‖ + ‖modeProjB hP hN O hgO_c‖ +
        ‖modeProjB hP hN O hgself_Zs_c‖ + ‖modeProjB hP hN O hRf_c‖ + ‖modeProjB hP hN O hFs_c‖) ≤
        Mφ * A_F + ((5 / 2 : ℝ) * M_c + M_R) * X₁ + ((5 / 2 : ℝ) * M_c + M_R) * X₂ := by
      calc _ = √(π * (N : ℝ)) * ‖modeProjB hP hN O hgT_c‖ +
            (√(π * (N : ℝ)) * ‖modeProjB hP hN O hgO_c‖ + √(π * (N : ℝ)) * ‖modeProjB hP hN O hgself_Zs_c‖) +
            √(π * (N : ℝ)) * ‖modeProjB hP hN O hRf_c‖ + √(π * (N : ℝ)) * ‖modeProjB hP hN O hFs_c‖ := by ring
        _ ≤ (5 / 2 : ℝ) * M_c * X₁ + (5 / 2 : ℝ) * M_c * X₂ + M_R * (X₁ + X₂) + Mφ * A_F := by
            linarith [hb_T, hb_O, hb_H, hb_Rf, hb_Fs, hVO_H_52, hT_32_52]
        _ = Mφ * A_F + ((5 / 2 : ℝ) * M_c + M_R) * X₁ + ((5 / 2 : ℝ) * M_c + M_R) * X₂ := by ring
    calc _ ≤ Mφ * A_F + ((5 / 2 : ℝ) * M_c + M_R) * X₁ + ((5 / 2 : ℝ) * M_c + M_R) * X₂ := hmul_tri.trans hcomb
      _ ≤ C_blk * A_F + C_blk * L ^ (-22 : ℝ) * X₁ + C_blk * L ^ (-22 : ℝ) * X₂ :=
            add_le_add (add_le_add h1' h2') h3'
      _ = C_blk * (A_F + L ^ (-22 : ℝ) * X₁ + L ^ (-22 : ℝ) * X₂) := by ring
  · -- **(d) Mode `0`:**
    have hsum_eq : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        rem_full p = (((g_T p + g_O p) + (-c_tot_Zs p * dxFn (fullGalSynth N K r U_H) p)) + R_f p) + Fs p := fun p hp => by
      dsimp only [rem_full, g_T, g_O]; rw [hdx_all p hp, hctot_eq p hp]; ring
    rw [modeProj0_congr hP hN hrem_c ((((hgT_c.add hgO_c).add hgself_Zs_c).add hRf_c).add hFs_c) hsum_eq,
      modeProj0_add hP hN (((hgT_c.add hgO_c).add hgself_Zs_c).add hRf_c) hFs_c,
      modeProj0_add hP hN ((hgT_c.add hgO_c).add hgself_Zs_c) hRf_c,
      modeProj0_add hP hN (hgT_c.add hgO_c) hgself_Zs_c,
      modeProj0_add hP hN hgT_c hgO_c]
    have htri : ‖modeProj0 hP hN hgT_c + modeProj0 hP hN hgO_c + modeProj0 hP hN hgself_Zs_c +
        modeProj0 hP hN hRf_c + modeProj0 hP hN hFs_c‖ ≤
        ‖modeProj0 hP hN hgT_c‖ + ‖modeProj0 hP hN hgO_c‖ + ‖modeProj0 hP hN hgself_Zs_c‖ +
        ‖modeProj0 hP hN hRf_c‖ + ‖modeProj0 hP hN hFs_c‖ := by
      have h1 := norm_add_le (modeProj0 hP hN hgT_c + modeProj0 hP hN hgO_c + modeProj0 hP hN hgself_Zs_c +
          modeProj0 hP hN hRf_c) (modeProj0 hP hN hFs_c)
      have h2 := norm_add_le (modeProj0 hP hN hgT_c + modeProj0 hP hN hgO_c + modeProj0 hP hN hgself_Zs_c)
          (modeProj0 hP hN hRf_c)
      have h3 := norm_add_le (modeProj0 hP hN hgT_c + modeProj0 hP hN hgO_c) (modeProj0 hP hN hgself_Zs_c)
      have h4 := norm_add_le (modeProj0 hP hN hgT_c) (modeProj0 hP hN hgO_c)
      linarith
    have hb_T : √(2 * π * (N : ℝ)) * ‖modeProj0 hP hN hgT_c‖ ≤ (3 / 2 : ℝ) * M_c * X₁ :=
      proj0_le_of_sq hP hN hgT_c (by positivity) hgT_sq
    have hb_O : √(2 * π * (N : ℝ)) * ‖modeProj0 hP hN hgO_c‖ ≤ (3 / 2 : ℝ) * M_c * (√(π * (N : ℝ)) * ‖V_O‖) :=
      proj0_le_of_sq hP hN hgO_c (by positivity) hgO_sq
    have hb_H : √(2 * π * (N : ℝ)) * ‖modeProj0 hP hN hgself_Zs_c‖ ≤
        (5 / 2 : ℝ) * M_c * (√(π * (N : ℝ)) * ‖V_H‖) := by
      have := hlow_H_T.2; rw [fullGalToModeVec_bandRestrict_self] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hMc (by norm_num)) hVH_nn)
    have hb_Rf : √(2 * π * (N : ℝ)) * ‖modeProj0 hP hN hRf_c‖ ≤ M_R * (X₁ + X₂) :=
      proj0_le_of_sq hP hN hRf_c (by positivity) hgRf_sq
    have hb_Fs : √(2 * π * (N : ℝ)) * ‖modeProj0 hP hN hFs_c‖ ≤ Mφ * A_F :=
      proj0_le_of_sq hP hN hFs_c (by positivity) hwFs_L2
    have hmul_tri := mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg (2 * π * (N : ℝ)))
    have hcomb : √(2 * π * (N : ℝ)) * (‖modeProj0 hP hN hgT_c‖ + ‖modeProj0 hP hN hgO_c‖ +
        ‖modeProj0 hP hN hgself_Zs_c‖ + ‖modeProj0 hP hN hRf_c‖ + ‖modeProj0 hP hN hFs_c‖) ≤
        Mφ * A_F + ((5 / 2 : ℝ) * M_c + M_R) * X₁ + ((5 / 2 : ℝ) * M_c + M_R) * X₂ := by
      calc _ = √(2 * π * (N : ℝ)) * ‖modeProj0 hP hN hgT_c‖ +
            (√(2 * π * (N : ℝ)) * ‖modeProj0 hP hN hgO_c‖ + √(2 * π * (N : ℝ)) * ‖modeProj0 hP hN hgself_Zs_c‖) +
            √(2 * π * (N : ℝ)) * ‖modeProj0 hP hN hRf_c‖ + √(2 * π * (N : ℝ)) * ‖modeProj0 hP hN hFs_c‖ := by ring
        _ ≤ (5 / 2 : ℝ) * M_c * X₁ + (5 / 2 : ℝ) * M_c * X₂ + M_R * (X₁ + X₂) + Mφ * A_F := by
            linarith [hb_T, hb_O, hb_H, hb_Rf, hb_Fs, hVO_H_52, hT_32_52]
        _ = Mφ * A_F + ((5 / 2 : ℝ) * M_c + M_R) * X₁ + ((5 / 2 : ℝ) * M_c + M_R) * X₂ := by ring
    calc _ ≤ Mφ * A_F + ((5 / 2 : ℝ) * M_c + M_R) * X₁ + ((5 / 2 : ℝ) * M_c + M_R) * X₂ := hmul_tri.trans hcomb
      _ ≤ C_blk * A_F + C_blk * L ^ (-22 : ℝ) * X₁ + C_blk * L ^ (-22 : ℝ) * X₂ :=
            add_le_add (add_le_add h1' h2') h3'
      _ = C_blk * (A_F + L ^ (-22 : ℝ) * X₁ + L ^ (-22 : ℝ) * X₂) := by ring
  · -- **(e) Band `H` self-transport:**
    intro hlamf'
    rw [modeProjB_congr hP hN H hself_c hgself_Zs_c (fun p hp => by dsimp only [g_self]; rw [hctot_eq p hp])]
    have hbd := hSelf hN hr hlamf' hMc hMc hctot_per hctot_cm2 hctot_bd
      U_H (fullGalBandRestrict_supp H U) hgself_Zs_c
    dsimp only at hbd; rw [fullGalToModeVec_bandRestrict_self] at hbd
    refine hbd.trans ?_
    have hinv : C_nl / lamf ≤ C_nl / ((2 / 3 : ℝ) * S.lamC) :=
      div_le_div_of_nonneg_left hCnl (by positivity) hlamf_ge
    have hcoef : (C_U + C_nl / lamf) * M_c ≤ C_blk * L ^ (-22 : ℝ) :=
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hinv) hMc).trans hCblk_self
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  · -- **(f) Band `H` external forcing:**
    have hsum_eq : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → g_ext p = ((g_T p + g_O p) + R_f p) + Fs p := fun p hp => by
      have hdx_low : dxFn (fullGalSynth N K r (U₀ + U_T + U_O)) p =
          dxFn (fullGalSynth N K r U_T) p + dxFn (fullGalSynth N K r U_O) p := by
        rw [dxFn_fullGalSynth hlo hr1 _ hp, dxFn_fullGalSynth hlo hr1 _ hp, dxFn_fullGalSynth hlo hr1 _ hp,
          map_add, map_add, fullGalSynth_add hlo hlt hr1 _ _ hp, fullGalSynth_add hlo hlt hr1 _ _ hp,
          ← dxFn_fullGalSynth hlo hr1 U₀ hp, hdx_U0 p hp, zero_add]
      dsimp only [g_ext, g_T, g_O]; rw [hdx_low, hctot_eq p hp]; ring
    rw [modeProjB_congr hP hN H hext_c (((hgT_c.add hgO_c).add hRf_c).add hFs_c) hsum_eq,
      modeProjB_add hP hN H ((hgT_c.add hgO_c).add hRf_c) hFs_c,
      modeProjB_add hP hN H (hgT_c.add hgO_c) hRf_c,
      modeProjB_add hP hN H hgT_c hgO_c]
    have htri : ‖modeProjB hP hN H hgT_c + modeProjB hP hN H hgO_c + modeProjB hP hN H hRf_c +
        modeProjB hP hN H hFs_c‖ ≤
        ‖modeProjB hP hN H hgT_c‖ + ‖modeProjB hP hN H hgO_c‖ + ‖modeProjB hP hN H hRf_c‖ +
        ‖modeProjB hP hN H hFs_c‖ := by
      have h1 := norm_add_le (modeProjB hP hN H hgT_c + modeProjB hP hN H hgO_c + modeProjB hP hN H hRf_c)
          (modeProjB hP hN H hFs_c)
      have h2 := norm_add_le (modeProjB hP hN H hgT_c + modeProjB hP hN H hgO_c) (modeProjB hP hN H hRf_c)
      have h3 := norm_add_le (modeProjB hP hN H hgT_c) (modeProjB hP hN H hgO_c)
      linarith
    have hb_T : √(π * (N : ℝ)) * ‖modeProjB hP hN H hgT_c‖ ≤ (3 / 2 : ℝ) * M_c * X₁ :=
      projB_le_of_sq hP hN H (bandHFinset_subset_Icc N K) hgT_c (by positivity) hgT_sq
    have hb_O : √(π * (N : ℝ)) * ‖modeProjB hP hN H hgO_c‖ ≤ (3 / 2 : ℝ) * M_c * (√(π * (N : ℝ)) * ‖V_O‖) :=
      projB_le_of_sq hP hN H (bandHFinset_subset_Icc N K) hgO_c (by positivity) hgO_sq
    have hb_Rf : √(π * (N : ℝ)) * ‖modeProjB hP hN H hRf_c‖ ≤ M_R * (X₁ + X₂) :=
      projB_le_of_sq hP hN H (bandHFinset_subset_Icc N K) hRf_c (by positivity) hgRf_sq
    have hb_Fs : √(π * (N : ℝ)) * ‖modeProjB hP hN H hFs_c‖ ≤ Mφ * A_F :=
      projB_le_of_sq hP hN H (bandHFinset_subset_Icc N K) hFs_c (by positivity) hwFs_L2
    have hmul_tri := mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg (π * (N : ℝ)))
    have hO_52 : (3 / 2 : ℝ) * M_c * (√(π * (N : ℝ)) * ‖V_O‖) ≤ (5 / 2 : ℝ) * M_c * X₂ :=
      (le_add_of_nonneg_right (by positivity : 0 ≤ (5 / 2 : ℝ) * M_c * (√(π * (N : ℝ)) * ‖V_H‖))).trans hVO_H_52
    have hcomb : √(π * (N : ℝ)) * (‖modeProjB hP hN H hgT_c‖ + ‖modeProjB hP hN H hgO_c‖ +
        ‖modeProjB hP hN H hRf_c‖ + ‖modeProjB hP hN H hFs_c‖) ≤
        Mφ * A_F + ((5 / 2 : ℝ) * M_c + M_R) * X₁ + ((5 / 2 : ℝ) * M_c + M_R) * X₂ := by
      calc _ = √(π * (N : ℝ)) * ‖modeProjB hP hN H hgT_c‖ + √(π * (N : ℝ)) * ‖modeProjB hP hN H hgO_c‖ +
            √(π * (N : ℝ)) * ‖modeProjB hP hN H hRf_c‖ + √(π * (N : ℝ)) * ‖modeProjB hP hN H hFs_c‖ := by ring
        _ ≤ (5 / 2 : ℝ) * M_c * X₁ + (5 / 2 : ℝ) * M_c * X₂ + M_R * (X₁ + X₂) + Mφ * A_F := by
            linarith [hb_T, hb_O, hb_Rf, hb_Fs, hO_52, hT_32_52]
        _ = Mφ * A_F + ((5 / 2 : ℝ) * M_c + M_R) * X₁ + ((5 / 2 : ℝ) * M_c + M_R) * X₂ := by ring
    calc _ ≤ Mφ * A_F + ((5 / 2 : ℝ) * M_c + M_R) * X₁ + ((5 / 2 : ℝ) * M_c + M_R) * X₂ := hmul_tri.trans hcomb
      _ ≤ C_blk * A_F + C_blk * L ^ (-22 : ℝ) * X₁ + C_blk * L ^ (-22 : ℝ) * X₂ :=
            add_le_add (add_le_add h1' h2') h3'
      _ = C_blk * (A_F + L ^ (-22 : ℝ) * X₁ + L ^ (-22 : ℝ) * X₂) := by ring

private lemma late_rem_R0_split (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {N K r : ℕ} (hN : 1 ≤ N) (hr : 2 ≤ r) {k : Option ℝ} {lamf lam Bhat : ℝ}
    {Φ : ℝ × ℝ → ℝ × ℝ} {Z : ℝ × ℝ → ℝ}
    (hDxL1 : ∀ q₁ q₂ : ℝ × ℝ → ℝ, PerX (N : ℝ) q₁ → ContDiffOn ℝ (1 : ℕ) q₁ (univ ×ˢ P.E) →
      PerX (N : ℝ) q₂ → ContDiffOn ℝ (1 : ℕ) q₂ (univ ×ˢ P.E) →
      ∀ a : ℝ × ℝ, a.2 ∈ P.E →
        dxT ϱ k lam P Z (fun q => q₁ q + 1 * q₂ q) a = dxT ϱ k lam P Z q₁ a + 1 * dxT ϱ k lam P Z q₂ a)
    (hDxL0 : ∀ q₁ q₂ : ℝ × ℝ → ℝ, PerX (N : ℝ) q₁ → ContDiffOn ℝ (1 : ℕ) q₁ (univ ×ˢ P.E) →
      PerX (N : ℝ) q₂ → ContDiffOn ℝ (1 : ℕ) q₂ (univ ×ˢ P.E) →
      ∀ a : ℝ × ℝ, a.2 ∈ P.E →
        dxT ϱ none lamf P (fun _ => 0) (fun q => q₁ q + 1 * q₂ q) a =
          dxT ϱ none lamf P (fun _ => 0) q₁ a + 1 * dxT ϱ none lamf P (fun _ => 0) q₂ a)
    (U₁ U₂ : FullGalH P.lo P.hi K r) :
    ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      R0Op ϱ k P lamf lam Bhat Φ Z (fullGalSynth N K r (U₁ + U₂)) p =
        R0Op ϱ k P lamf lam Bhat Φ Z (fullGalSynth N K r U₁) p +
        R0Op ϱ k P lamf lam Bhat Φ Z (fullGalSynth N K r U₂) p := by
  intro p hp
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hr1 : 1 ≤ r := by omega
  have hf_add : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      fullGalSynth N K r (U₁ + U₂) q = fullGalSynth N K r U₁ q + 1 * fullGalSynth N K r U₂ q := fun q hq => by
    rw [fullGalSynth_add hlo hlt hr1 _ _ hq, one_mul]
  have hpf_cd : ∀ U' : FullGalH P.lo P.hi K r,
      PerX (N : ℝ) (fun q => P.p q.2 * fullGalSynth N K r U' q) ∧
      ContDiffOn ℝ (1 : ℕ) (fun q => P.p q.2 * fullGalSynth N K r U' q) (univ ×ˢ P.E) := fun U' => by
    refine ⟨fun q => by dsimp only; rw [fullGalSynth_perX hN U' q], ?_⟩
    have hp_sm : ContDiff ℝ ∞ P.p := by
      have : P.p = fun y => -deriv P.b y := funext fun y => by rw [hP.b_deriv]; ring
      rw [this]; exact (contDiff_infty_iff_deriv.1 hP.b_smooth).2.neg
    have hle : ((1 : ℕ) : WithTop ℕ∞) ≤ ((r - 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (show 1 ≤ r - 1 by omega)
    exact ((hp_sm.comp contDiff_snd).of_le (by simp)).contDiffOn.mul
      ((fullGalSynth_contDiffOn hP (N := N) (K := K) (r := r) hr U').of_le hle)
  have hpf_eq : (fun q => P.p q.2 * fullGalSynth N K r (U₁ + U₂) q) =
      fun q => P.p q.2 * fullGalSynth N K r U₁ q + 1 * (P.p q.2 * fullGalSynth N K r U₂ q) := by
    funext q
    by_cases hqE : q.2 ∈ P.E
    · rw [hf_add q hqE]; ring
    · have hp0 : P.p q.2 = 0 := by unfold Profile.p; rw [profile_φ_zero_of_not_mem_E hP hqE]; ring
      rw [hp0]; ring
  have hlin1 := hDxL1 _ _ (hpf_cd U₁).1 (hpf_cd U₁).2 (hpf_cd U₂).1 (hpf_cd U₂).2 p hp
  have hlin0 := hDxL0 _ _ (hpf_cd U₁).1 (hpf_cd U₁).2 (hpf_cd U₂).1 (hpf_cd U₂).2 p hp
  dsimp only [R0Op]; rw [hf_add p hp, hpf_eq, hlin1, hlin0]; ring

/-- Extract all pointwise-in-`s` reference-data bounds from `rf.OK` (keeps `late_rem_band_bounds`
well within Lean's kernel `whnf` heartbeat budget). -/
private lemma late_rem_rf_params {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {m : ℕ} (hm : 8 ≤ m) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {N : ℕ} {rf : LateRefData} {ε : ℝ}
    {L_lam L_gap w_gap C₁_gap d_max ε_min K_rem K_tot : ℝ}
    (hw_gap : 0 < w_gap) (hεmin : 0 < ε_min)
    (hKrem_eq : K_rem = C₀ ^ 2 + 3) (hKtot_eq : K_tot = C₀ + K_rem)
    (hL2 : 2 ≤ lv.L) (hL_lam : L_lam ≤ lv.L) (hL_gap : L_gap ≤ lv.L)
    (hL_d : d_max + 1 ≤ lv.L) (hL_eps : (C₀ + 1) / ε_min + 1 ≤ lv.L) (hL_lam4 : 4 / S.lamC + 1 ≤ lv.L)
    (hLam : ∀ {L lamf : ℝ} {q Pv : ℝ → ℝ}, L_lam ≤ L → Tuned S L lamf q Pv → (2 / 3 : ℝ) * S.lamC ≤ lamf)
    (hGap : ∀ (L lamf : ℝ) (q Pv : ℝ → ℝ), L_gap ≤ L → Tuned S L lamf q Pv →
      w_gap * (L ^ 12)⁻¹ ^ 2 ≤ S.lamC - lamf ∧ S.lamC - lamf ≤ C₁_gap * (L ^ 12)⁻¹ ^ 2 ∧
      (5 / 6 : ℝ) * S.lamC ≤ lamf ∧ (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lamf)
    (hT : Tuned S lv.L lamf q Pv) (_hN : 1 ≤ N)
    (hOK : rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ ε)
    {s : ℝ} (hs : s ∈ Icc (lv.se lamf) 0) :
    let δ₁ : ℝ := C₀ / lv.L ^ 22
    let δ₂ : ℝ := 1 / lv.L ^ 28
    let dInv : ℝ := match rf.k with | some d => d⁻¹ | none => 0
    (2 / 3 : ℝ) * S.lamC ≤ lamf ∧
    (S.lamC / 2 ≤ lamf ∧ lamf ≤ 2 * S.lamC) ∧
    (S.lamC / 2 ≤ rf.lam s ∧ rf.lam s ≤ 2 * S.lamC) ∧
    KindOK d_max rf.k ∧
    0 ≤ δ₁ ∧ 0 ≤ δ₂ ∧ δ₁ + δ₂ ≤ ε_min ∧
    ∃ (Z₁ Z₂ : ℝ × ℝ → ℝ) (aZ bZ : ℝ → ℝ) (bΦ : ℝ),
      (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → rf.Z s p = Z₁ p + Z₂ p) ∧
      (∀ p : ℝ × ℝ, Z₁ p = aZ p.2 * cos p.1 + bZ p.2 * sin p.1) ∧
      CmLe S.P (m + 2) Z₁ δ₁ ∧ PerX (N : ℝ) Z₂ ∧ CmLe S.P (m + 2) Z₂ δ₂ ∧
      PerX (N : ℝ) (rf.Φ s) ∧ FieldCmLe (m + 2) (rf.Φ s) bΦ ∧ 0 ≤ bΦ ∧
      PerX (N : ℝ) (fun p => Z₁ p + Z₂ p) ∧ CmLe S.P 2 (fun p => Z₁ p + Z₂ p) (δ₁ + δ₂) ∧
      0 ≤ δ₁ ^ 2 + δ₂ + dInv + |rf.lam s - lamf| + |rf.Bhat s| + bΦ ∧
      δ₁ ^ 2 + δ₂ + dInv + |rf.lam s - lamf| + |rf.Bhat s| + bΦ ≤ K_rem * lv.L ^ (-28 : ℝ) ∧
      δ₁ + (δ₁ ^ 2 + δ₂ + dInv + |rf.lam s - lamf| + |rf.Bhat s| + bΦ) ≤ K_tot * lv.L ^ (-22 : ℝ) := by
  intro δ₁ δ₂ dInv
  have hP := hS.strip
  have hσ : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hL1 : 1 ≤ lv.L := by linarith
  have hLpos : 0 < lv.L := by linarith
  have hL22_pos : 0 < lv.L ^ (22 : ℕ) := pow_pos hLpos 22
  have hL28_pos : 0 < lv.L ^ (28 : ℕ) := pow_pos hLpos 28
  have hL_pow22 : (1 / lv.L ^ 22 : ℝ) = lv.L ^ (-22 : ℝ) := by
    rw [one_div, show (-22 : ℝ) = -((22 : ℕ) : ℝ) by norm_num, Real.rpow_neg hLpos.le, Real.rpow_natCast]
  have hL_pow28 : (1 / lv.L ^ 28 : ℝ) = lv.L ^ (-28 : ℝ) := by
    rw [one_div, show (-28 : ℝ) = -((28 : ℕ) : ℝ) by norm_num, Real.rpow_neg hLpos.le, Real.rpow_natCast]
  have hL28_le_22 : lv.L ^ (-28 : ℝ) ≤ lv.L ^ (-22 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hL44_le_28 : (lv.L ^ (-22 : ℝ)) ^ 2 ≤ lv.L ^ (-28 : ℝ) := by
    rw [← Real.rpow_natCast (lv.L ^ (-22 : ℝ)) 2, ← Real.rpow_mul hLpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hlamf_ge23 : (2 / 3 : ℝ) * S.lamC ≤ lamf := hLam hL_lam hT
  have hgap_res := hGap lv.L lamf q Pv hL_gap hT
  have hlamf_le_lamC : lamf ≤ S.lamC := by
    have : 0 ≤ w_gap * ((lv.L ^ 12)⁻¹) ^ 2 := mul_nonneg hw_gap.le (sq_nonneg _)
    linarith [hgap_res.1]
  have hlamf_rng : S.lamC / 2 ≤ lamf ∧ lamf ≤ 2 * S.lamC :=
    ⟨by linarith [hgap_res.2.2.1], by linarith⟩
  obtain ⟨Z₁, Z₂, hsplit⟩ := hOK.split
  obtain ⟨hZ_eq, ⟨aZ, bZ, hZ₁⟩, hZ₁_cm, hZ₂_per, hZ₂_cm⟩ := hsplit s hs
  obtain ⟨hΦ_per, bΦ, hΦ_cm, hcoef_bd⟩ := hOK.coef s hs
  have hbΦ_nn : 0 ≤ bΦ := le_trans (norm_nonneg _) (hΦ_cm.2 0 (Nat.zero_le _) (0, 0))
  have hlam_diff : |rf.lam s - lamf| ≤ 1 / lv.L ^ 28 := by linarith [abs_nonneg (rf.Bhat s)]
  have h1_L28_small : 1 / lv.L ^ 28 ≤ S.lamC / 4 := by
    have hL28_ge : lv.L ≤ lv.L ^ 28 := le_self_pow₀ hL1 (by norm_num)
    rw [div_le_div_iff₀ hL28_pos (by norm_num)]
    have : 4 ≤ lv.L * S.lamC := (div_le_iff₀ hσ).1 (by linarith)
    calc (1 : ℝ) * 4 = 4 := one_mul 4
      _ ≤ lv.L * S.lamC := this
      _ = S.lamC * lv.L := mul_comm _ _
      _ ≤ S.lamC * lv.L ^ 28 := mul_le_mul_of_nonneg_left hL28_ge hσ.le
  have hlam_rng : S.lamC / 2 ≤ rf.lam s ∧ rf.lam s ≤ 2 * S.lamC := by
    have h1 := (abs_le.1 hlam_diff).1; have h2 := (abs_le.1 hlam_diff).2
    exact ⟨by linarith [hgap_res.2.2.1, h1_L28_small], by linarith [hlamf_le_lamC, h1_L28_small]⟩
  have hk_dmax : KindOK d_max rf.k := by
    have hd_le : d_max ≤ lv.L ^ 28 := by
      have h2 : lv.L ≤ lv.L ^ 28 := le_self_pow₀ hL1 (by norm_num)
      linarith
    cases hk_eq : rf.k with
    | none => trivial
    | some d => have hk' := hOK.kind; rw [hk_eq] at hk'; exact hd_le.trans hk'
  have hδ₁_nn : 0 ≤ δ₁ := by positivity
  have hδ₂_nn : 0 ≤ δ₂ := by positivity
  have hδ_sum_le : δ₁ + δ₂ ≤ ε_min := by
    have hL22_ge : lv.L ≤ lv.L ^ 22 := le_self_pow₀ hL1 (by norm_num)
    have hL28_ge : lv.L ≤ lv.L ^ 28 := le_self_pow₀ hL1 (by norm_num)
    have hsum_le : δ₁ + δ₂ ≤ (C₀ + 1) / lv.L := by
      dsimp only [δ₁, δ₂]
      calc C₀ / lv.L ^ 22 + 1 / lv.L ^ 28 ≤ C₀ / lv.L + 1 / lv.L :=
            add_le_add (div_le_div_of_nonneg_left hC₀ hLpos hL22_ge) (div_le_div_of_nonneg_left zero_le_one hLpos hL28_ge)
        _ = (C₀ + 1) / lv.L := by ring
    refine hsum_le.trans ((div_le_iff₀ hLpos).2 ?_)
    have : C₀ + 1 ≤ lv.L * ε_min := (div_le_iff₀ hεmin).1 (by linarith)
    linarith
  have hdInv_nn : 0 ≤ dInv := by
    dsimp only [dInv]
    cases hk_eq : rf.k with
    | none => exact le_rfl
    | some d => have hk' := hOK.kind; rw [hk_eq] at hk'; exact inv_nonneg.2 (hL28_pos.le.trans hk')
  have hdInv_le : dInv ≤ lv.L ^ (-28 : ℝ) := by
    dsimp only [dInv]; rw [← hL_pow28]
    cases hk_eq : rf.k with
    | none => positivity
    | some d => have hk' := hOK.kind; rw [hk_eq] at hk'; rw [one_div]; exact inv_anti₀ hL28_pos hk'
  have hKrem_nn : 0 ≤ K_rem := by rw [hKrem_eq]; positivity
  have hrem_nn : 0 ≤ δ₁ ^ 2 + δ₂ + dInv + |rf.lam s - lamf| + |rf.Bhat s| + bΦ := by positivity
  have hrem_le : δ₁ ^ 2 + δ₂ + dInv + |rf.lam s - lamf| + |rf.Bhat s| + bΦ ≤ K_rem * lv.L ^ (-28 : ℝ) := by
    rw [hKrem_eq]; dsimp only [δ₁, δ₂]
    have h1 : (C₀ / lv.L ^ 22) ^ 2 ≤ C₀ ^ 2 * lv.L ^ (-28 : ℝ) := by
      rw [show C₀ / lv.L ^ 22 = C₀ * lv.L ^ (-22 : ℝ) by rw [← hL_pow22]; ring, mul_pow]
      exact mul_le_mul_of_nonneg_left hL44_le_28 (sq_nonneg C₀)
    linarith [hcoef_bd, hdInv_le, hL_pow28]
  have hδ₁_rem_le : δ₁ + (δ₁ ^ 2 + δ₂ + dInv + |rf.lam s - lamf| + |rf.Bhat s| + bΦ) ≤ K_tot * lv.L ^ (-22 : ℝ) := by
    rw [hKtot_eq]; dsimp only [δ₁]
    have h1 : C₀ / lv.L ^ 22 = C₀ * lv.L ^ (-22 : ℝ) := by rw [← hL_pow22]; ring
    have h2 : K_rem * lv.L ^ (-28 : ℝ) ≤ K_rem * lv.L ^ (-22 : ℝ) :=
      mul_le_mul_of_nonneg_left hL28_le_22 hKrem_nn
    linarith
  have hZs_per : PerX (N : ℝ) (fun q => Z₁ s q + Z₂ s q) := fun p => by
    dsimp only; rw [hZ₁ (p.1 + 2 * π * (N : ℝ), p.2), hZ₁ p, hZ₂_per p]
    have harg : p.1 + 2 * π * (N : ℝ) = p.1 + (N : ℕ) * (2 * π) := by ring
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have hZs_cm2 : CmLe S.P 2 (fun q => Z₁ s q + Z₂ s q) (δ₁ + δ₂) := by
    have h1 := cmLe_add hP hZ₁_cm hZ₂_cm
    exact ⟨h1.1.of_le (Nat.cast_le.2 (by omega)), fun j hj p hp => h1.2 j (by omega) p hp⟩
  exact ⟨hlamf_ge23, hlamf_rng, hlam_rng, hk_dmax, hδ₁_nn, hδ₂_nn, hδ_sum_le,
    Z₁ s, Z₂ s, aZ, bZ, bΦ, hZ_eq, hZ₁, hZ₁_cm, hZ₂_per, hZ₂_cm, hΦ_per, hΦ_cm, hbΦ_nn,
    hZs_per, hZs_cm2, hrem_nn, hrem_le, hδ₁_rem_le⟩

/-- **Pointwise-in-time 9-block coupling bounds** for the late-time remainder
`rem = -(cSmOp + cr) * dxFn f + R0Op f + Fs` on any `U : FullGalH S.P.lo S.P.hi K r` (`2 ≤ r`),
splitting `bandHFinset` into zero-loss self-transport `g_self` + external coupling `g_ext`. -/
theorem late_rem_band_bounds (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (m : ℕ) (hm : 8 ≤ m) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C_blk L_blk : ℝ, 1 ≤ C_blk ∧ 2 ≤ L_blk ∧
      ∀ {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {N K r : ℕ} {rf : LateRefData} {ε : ℝ}
        (_hL : L_blk ≤ lv.L), LevelOK lv → Tuned S lv.L lamf q Pv →
        ∀ (hN : 1 ≤ N) (hK : 3 * N / 2 ≤ K), 2 ≤ r → 0 ≤ ε → ε ≤ 1 / lv.L ^ 28 →
        rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ ε →
        ∀ {s : ℝ}, s ∈ Icc (lv.se lamf) 0 →
        ∀ (U : FullGalH S.P.lo S.P.hi K r) {Fs : ℝ × ℝ → ℝ} {A_F : ℝ},
          0 ≤ A_F → ContinuousOn Fs (univ ×ˢ S.P.E) → HmLe (N : ℝ) S.P 0 (wtdFn S.P Fs) A_F →
          ∀ (hμ0 : 0 < (lv.L ^ 12)⁻¹) (hμ : (lv.L ^ 12)⁻¹ < 1 / 4),
          let T := bandTFinset N (lv.L ^ 12)⁻¹
          let O := bandOposFinset N (lv.L ^ 12)⁻¹
          let H := bandHFinset N K
          let f := fullGalSynth N K r U
          let c_tot : ℝ × ℝ → ℝ := fun p =>
            cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) p + rf.cr s p
          let rem_full : ℝ × ℝ → ℝ := fun p =>
            -c_tot p * dxFn f p + R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) f p + Fs p
          let g_self : ℝ × ℝ → ℝ := fun p =>
            -c_tot p * dxFn (fullGalSynth N K r (fullGalBandRestrict H U)) p
          let g_ext : ℝ × ℝ → ℝ := fun p =>
            -c_tot p * dxFn (fullGalSynth N K r
              (fullGalMode0Restrict U + fullGalBandRestrict T U + fullGalBandRestrict O U)) p +
              R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) f p + Fs p
          let V_T := fullGalToModeVec hS.strip K r T (bandTFinset_subset_Icc hN hμ0 hμ hK) U
          let V_O := fullGalToModeVec hS.strip K r O (bandOposFinset_subset_Icc hK) U
          let V_H := fullGalToModeVec hS.strip K r H (bandHFinset_subset_Icc N K) U
          let X₁ : ℝ := √(π * (N : ℝ)) * ‖V_T‖
          let X₂ : ℝ := √(2 * π * (N : ℝ)) * ‖wtdH1DCLM hS.strip r U.1‖ +
            √(π * (N : ℝ)) * ‖V_O‖ + √(π * (N : ℝ)) * ‖V_H‖
          ∃ (hrem_c : ContinuousOn rem_full (univ ×ˢ S.P.E))
            (hself_c : ContinuousOn g_self (univ ×ˢ S.P.E))
            (hext_c : ContinuousOn g_ext (univ ×ˢ S.P.E)),
            (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → rem_full p = g_self p + g_ext p) ∧
            √(π * (N : ℝ)) * ‖modeProjB hS.strip hN T hrem_c‖ ≤
              C_blk * (A_F + lv.L ^ (-28 : ℝ) * X₁ + lv.L ^ (-22 : ℝ) * X₂) ∧
            √(π * (N : ℝ)) * ‖modeProjB hS.strip hN O hrem_c‖ ≤
              C_blk * (A_F + lv.L ^ (-22 : ℝ) * X₁ + lv.L ^ (-22 : ℝ) * X₂) ∧
            √(2 * π * (N : ℝ)) * ‖modeProj0 hS.strip hN hrem_c‖ ≤
              C_blk * (A_F + lv.L ^ (-22 : ℝ) * X₁ + lv.L ^ (-22 : ℝ) * X₂) ∧
            (∀ (hlamf : 0 < lamf),
              |⟪modeProjB hS.strip hN H hself_c, bandCoercOpH hS (K := K) hN hlamf V_H⟫| ≤
                (C_blk * lv.L ^ (-22 : ℝ)) * ‖V_H‖ ^ 2) ∧
            √(π * (N : ℝ)) * ‖modeProjB hS.strip hN H hext_c‖ ≤
              C_blk * (A_F + lv.L ^ (-22 : ℝ) * X₁ + lv.L ^ (-22 : ℝ) * X₂) := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hσ : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨L_lam, hLam⟩ := tuned_lamf_ge_two_thirds hS
  obtain ⟨w_gap, C₁_gap, L_gap, hw_gap, hC₁_gap, hL_gap, hGap⟩ := Terminal.tuned_gap hS
  obtain ⟨C_dec, ε_dec, d_dec, hC_dec, hε_dec, hd_dec, hDec⟩ :=
    cSmOp_and_mMultOp_shift_decomp_anyLam ϱ hP hσ m (by omega) 1 zero_lt_one
  obtain ⟨C_cT, ε_cT, d_cT, hC_cT, hε_cT, hd_cT, hcT⟩ :=
    cSmOp_dx_projT_L2_bound_anyLam ϱ hP hσ m (by omega) 1 zero_lt_one
  obtain ⟨C_RvT, ε_RvT, d_RvT, hC_RvT, hε_RvT, hd_RvT, hRvT⟩ :=
    RvOp_projT_L2_bound_anyLam ϱ hP hσ m (by omega) 1 zero_lt_one
  obtain ⟨C_RvH, ε_RvH, d_RvH, hC_RvH, hε_RvH, hd_RvH, hRvH⟩ :=
    RvOp_hmLe_horiz_bound_anyLam ϱ hP hσ m (by omega) 1 zero_lt_one
  obtain ⟨ε_dxC, hε_dxC, hDxC⟩ := dxT_continuousOn_anyLam ϱ hP hσ
  obtain ⟨ε_dxL, hε_dxL, hDxL⟩ := dxT_add_smul_anyLam ϱ hP hσ
  obtain ⟨C_sob2, hCsob2, hSob2⟩ := cyl_sobolev_Ck_embedding hlo hlt 2
  obtain ⟨C_U, C_nl, hCU_pos, hCnl_pos, hSelf⟩ := high_self_transport_modeProjB_le hS
  obtain ⟨Mφ0, hMφ0⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn hP.φ_smooth.continuous.continuousOn
  obtain ⟨Mφ, hMφ_eq⟩ : ∃ x : ℝ, x = max Mφ0 1 := ⟨_, rfl⟩
  have hMφ_pos : 0 < Mφ := by rw [hMφ_eq]; exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ_bd : ∀ y ∈ S.P.E, |S.P.φ y| ≤ Mφ := fun y hy => by
    rw [hMφ_eq]; exact (show |S.P.φ y| ≤ Mφ0 by simpa [Real.norm_eq_abs] using hMφ0 y hy).trans (le_max_left _ _)
  let ε_min : ℝ := min (min (min ε_dec ε_cT) (min ε_RvT ε_RvH)) (min ε_dxC ε_dxL)
  have hεmin : 0 < ε_min := by dsimp only [ε_min]; positivity
  let d_max : ℝ := max (max d_dec d_cT) (max d_RvT d_RvH)
  have hd_ge : max (4 * (S.P.hi + 1)) 12 ≤ d_max :=
    hd_cT.trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨K_rem, hKrem_eq⟩ : ∃ x : ℝ, x = C₀ ^ 2 + 3 := ⟨_, rfl⟩
  obtain ⟨K_tot, hKtot_eq⟩ : ∃ x : ℝ, x = C₀ + K_rem := ⟨_, rfl⟩
  obtain ⟨M_c_coef, hMccoef_eq⟩ : ∃ x : ℝ, x = C_dec * K_tot + C_sob2 := ⟨_, rfl⟩
  obtain ⟨C_blk, hCblk_eq⟩ : ∃ x : ℝ, x = max 1 (max Mφ
      (max ((C_cT + C_RvT) * K_rem + (3 / 2 : ℝ) * C_sob2 + (5 / 2 : ℝ) * M_c_coef + C_RvH * K_tot)
        ((C_U + C_nl / ((2 / 3 : ℝ) * S.lamC)) * M_c_coef))) := ⟨_, rfl⟩
  obtain ⟨L_blk, hLblk_eq⟩ : ∃ x : ℝ, x = max (max (max L_lam L_gap) 2)
      (max (max (d_max + 1) ((C₀ + 1) / ε_min + 1)) (max (4 / S.lamC + 1) (2 * C₁_gap / S.lamC + 1))) := ⟨_, rfl⟩
  have hKrem_nn : 0 ≤ K_rem := by rw [hKrem_eq]; positivity
  have hKtot_nn : 0 ≤ K_tot := by rw [hKtot_eq]; positivity
  have hMccoef_nn : 0 ≤ M_c_coef := by rw [hMccoef_eq]; positivity
  have hCblk1 : 1 ≤ C_blk := by rw [hCblk_eq]; exact le_max_left _ _
  have hCblk_Mφ : Mφ ≤ C_blk := by rw [hCblk_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hCblk_coupl : (C_cT + C_RvT) * K_rem + (3 / 2 : ℝ) * C_sob2 + (5 / 2 : ℝ) * M_c_coef + C_RvH * K_tot ≤ C_blk := by
    rw [hCblk_eq]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCblk_self0 : (C_U + C_nl / ((2 / 3 : ℝ) * S.lamC)) * M_c_coef ≤ C_blk := by
    rw [hCblk_eq]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hLblk2 : 2 ≤ L_blk := by rw [hLblk_eq]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hLblk_lam : L_lam ≤ L_blk := by
    rw [hLblk_eq]; exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hLblk_gap : L_gap ≤ L_blk := by
    rw [hLblk_eq]; exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hLblk_d : d_max + 1 ≤ L_blk := by
    rw [hLblk_eq]; exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hLblk_eps : (C₀ + 1) / ε_min + 1 ≤ L_blk := by
    rw [hLblk_eq]; exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hLblk_lam4 : 4 / S.lamC + 1 ≤ L_blk := by
    rw [hLblk_eq]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨C_blk, L_blk, hCblk1, hLblk2, ?_⟩
  intro lv lamf q Pv N K r rf ε hL hLv hT hN hK hr hε0 hε28 hOK s hs U Fs A_F hAF hFs_c hFs_hm hμ0 hμ
    T O H f c_tot rem_full g_self g_ext V_T V_O V_H X₁ X₂
  let U₀ := fullGalMode0Restrict U
  let U_T := fullGalBandRestrict T U
  let U_O := fullGalBandRestrict O U
  let U_H := fullGalBandRestrict H U
  have hL2 : 2 ≤ lv.L := hLblk2.trans hL
  have hL1 : 1 ≤ lv.L := by linarith
  have hLpos : 0 < lv.L := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL_pow28 : (1 / lv.L ^ 28 : ℝ) = lv.L ^ (-28 : ℝ) := by
    rw [one_div, show (-28 : ℝ) = -((28 : ℕ) : ℝ) by norm_num, Real.rpow_neg hLpos.le, Real.rpow_natCast]
  have hL28_le_22 : lv.L ^ (-28 : ℝ) ≤ lv.L ^ (-22 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  obtain ⟨hlamf_ge23, hlamf_rng, hlam_rng, hk_dmax, hδ₁_nn, hδ₂_nn, hδ_sum_le,
      Z₁s, Z₂s, aZ, bZ, bΦ, hZ_eq, hZ₁, hZ₁_cm, hZ₂_per, hZ₂_cm, hΦ_per, hΦ_cm, hbΦ_nn,
      hZs_per, hZs_cm2, hrem_nn, hrem_le, hδ₁_rem_le⟩ :=
    late_rem_rf_params hS hm hC₀ hw_gap hεmin hKrem_eq hKtot_eq hL2
      (hLblk_lam.trans hL) (hLblk_gap.trans hL) (hLblk_d.trans hL) (hLblk_eps.trans hL) (hLblk_lam4.trans hL)
      (fun hL' hT' => hLam.2 hL' hT') hGap hT hN hOK hs
  have hk_ok_of : ∀ {d' : ℝ}, d' ≤ d_max → KindOK d' rf.k := fun {d'} hd' => by
    cases hk_eq : rf.k with
    | none => trivial
    | some d => rw [hk_eq] at hk_dmax; exact hd'.trans hk_dmax
  let δ₁ : ℝ := C₀ / lv.L ^ 22
  let δ₂ : ℝ := 1 / lv.L ^ 28
  let dInv : ℝ := match rf.k with | some d => d⁻¹ | none => 0
  let rem : ℝ := δ₁ ^ 2 + δ₂ + dInv + |rf.lam s - lamf| + |rf.Bhat s| + bΦ
  let Zs : ℝ × ℝ → ℝ := fun q => Z₁s q + Z₂s q
  have hDec_res := hDec N rf.k lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) Z₁s Z₂s aZ bZ δ₁ δ₂ bΦ
    hN hN1 (hk_ok_of ((le_max_left _ _).trans (le_max_left _ _))) hlamf_rng hlam_rng hZ_eq hZ₁ hZ₁_cm
    hZ₂_per hZ₂_cm hΦ_per hΦ_cm hδ₁_nn hδ₂_nn hbΦ_nn
    (hδ_sum_le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  obtain ⟨hc_eq_Zs, ⟨_, _, hcSm_per_Zs, _, hcSm_cm, _, _⟩, ⟨_, _, _, _, hmMult_cm, _, _⟩⟩ := hDec_res
  let c_sm_Zs : ℝ × ℝ → ℝ := cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) Zs
  have hcSm_cm2 : CmLe S.P 2 c_sm_Zs (C_dec * (δ₁ + rem)) :=
    cmLe_congr (fun p hp => (hc_eq_Zs p hp.2).1.symm)
      ⟨hcSm_cm.1.of_le (Nat.cast_le.2 (by omega)), fun j hj p hp => hcSm_cm.2 j (by omega) p hp⟩
  have hcr_ok := hOK.cr_bd s hs
  obtain ⟨hcr_cd2, hcr_bd2⟩ := hSob2 N (rf.cr s) ε hN hε0 hcr_ok.per hcr_ok.c1.continuousOn
    (hmLeRaw_mono_order (by omega) hcr_ok.bound)
  have hcr_cm2 : CmLe S.P 2 (rf.cr s) (C_sob2 * ε) := ⟨hcr_cd2, hcr_bd2⟩
  let c_tot_Zs : ℝ × ℝ → ℝ := fun p => c_sm_Zs p + rf.cr s p
  have hctot_eq : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → c_tot p = c_tot_Zs p := fun p hp => by
    dsimp only [c_tot, c_tot_Zs, c_sm_Zs]; rw [(hc_eq_Zs p hp).1]
  have hctot_per : PerX (N : ℝ) c_tot_Zs := fun p => by
    dsimp only [c_tot_Zs, c_sm_Zs]; rw [hcSm_per_Zs p, hcr_ok.per p]
  have hctot_cm2 : CmLe S.P 2 c_tot_Zs (M_c_coef * lv.L ^ (-22 : ℝ)) := by
    refine cmLe_mono (cmLe_add hP hcSm_cm2 hcr_cm2) ?_
    have h1 : C_dec * (δ₁ + rem) ≤ C_dec * (K_tot * lv.L ^ (-22 : ℝ)) := mul_le_mul_of_nonneg_left hδ₁_rem_le hC_dec.le
    have h2 : C_sob2 * ε ≤ C_sob2 * lv.L ^ (-22 : ℝ) :=
      mul_le_mul_of_nonneg_left ((hε28.trans hL_pow28.le).trans hL28_le_22) hCsob2.le
    rw [hMccoef_eq]; linarith
  have hctot_bd := abs_and_abs_dxFn_le_of_cmLe hP (by omega) hctot_cm2
  have hcr_bd_pt : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → |rf.cr s p| ≤ C_sob2 * lv.L ^ (-28 : ℝ) := fun p hp =>
    ((abs_and_abs_dxFn_le_of_cmLe hP (by omega) hcr_cm2 p hp).1).trans
      (mul_le_mul_of_nonneg_left (hε28.trans hL_pow28.le) hCsob2.le)
  -- `R0Op` continuity and L² bound via `late_rem_R0_cont_and_L2`:
  have hR0_props : ∀ U' : FullGalH S.P.lo S.P.hi K r,
      ContinuousOn (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K r U'))
        (univ ×ˢ S.P.E) ∧
      (∫ p, (wtdFn S.P (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s)
          (fullGalSynth N K r U')) p) ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤
        (C_RvH * (K_tot * lv.L ^ (-22 : ℝ))) ^ 2 *
          ∫ p, (wtdFn S.P (fullGalSynth N K r U') p) ^ 2 ∂(cylMeasure (N : ℝ) S.P) := fun U' => by
    have hres := late_rem_R0_cont_and_L2 ϱ hP hN hr (C_R := C_RvH * (K_tot * lv.L ^ (-22 : ℝ)))
      (by positivity) hmMult_cm.1.continuousOn
      (fun q hqp hqc => hDxC hN (hk_ok_of hd_ge) hlam_rng hZ_eq hZs_per (add_nonneg hδ₁_nn hδ₂_nn)
        (hδ_sum_le.trans ((min_le_right _ _).trans (min_le_left _ _))) hZs_cm2 hqp hqc)
      (fun q hqp hqc => hDxC (k := none) (Z := fun _ => 0) (Zs := fun _ => 0) (δ := 0) hN trivial hlamf_rng
        (fun _ _ => rfl) (fun _ => rfl) le_rfl (by positivity) (cmLe_zero_fun S.P 2) hqp hqc)
      (fun v A hvp hvc hA hvhm => by
        have h1 := hRvH (i := 0) (Bhat := rf.Bhat s) hN hN1 (hk_ok_of ((le_max_right _ _).trans (le_max_right _ _)))
          hlamf_rng hlam_rng hZ_eq hZ₁ hZ₁_cm hZ₂_per hZ₂_cm hΦ_per hΦ_cm hδ₁_nn hδ₂_nn hbΦ_nn
          (hδ_sum_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
          hvp hvc hA (Nat.zero_le m) hvhm
        exact ⟨h1.1, h1.2.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ₁_rem_le hC_RvH.le) hA) 2))⟩)
      U'
    exact hres
  have hwFs_L2 : (∫ p, wtdFn S.P Fs p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤ (Mφ * A_F) ^ 2 := by
    have hMφ1 : 1 ≤ Mφ := by rw [hMφ_eq]; exact le_max_right _ _
    have hFs_sq := (L2_sq_of_hmLe0 hP hN hAF hFs_hm).2
    exact hFs_sq.trans (pow_le_pow_left₀ hAF (le_mul_of_one_le_left hAF hMφ1) 2)
  have hU_eq2 : U = U_T + (U₀ + U_O + U_H) := by rw [fullGal_band_decomp hN hμ0 hμ hK U]; abel
  have hR0_split : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) f p =
        R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K r U_T) p +
        R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K r (U₀ + U_O + U_H)) p := by
    intro p hp; dsimp only [f]; rw [hU_eq2]
    exact late_rem_R0_split ϱ hP hN hr
      (fun q₁ q₂ h1p h1c h2p h2c => hDxL 1 hN (hk_ok_of hd_ge) hlam_rng hZ_eq hZs_per (add_nonneg hδ₁_nn hδ₂_nn)
        (hδ_sum_le.trans ((min_le_right _ _).trans (min_le_right _ _))) hZs_cm2 h1p h1c h2p h2c)
      (fun q₁ q₂ h1p h1c h2p h2c => hDxL (k := none) (Z := fun _ => 0) (Zs := fun _ => 0) (δ := 0) 1 hN trivial hlamf_rng
        (fun _ _ => rfl) (fun _ => rfl) le_rfl (by positivity) (cmLe_zero_fun S.P 2) h1p h1c h2p h2c)
      U_T (U₀ + U_O + U_H) p hp
  have hT_band : ∀ n ∈ T, Terminal.inBandT (lv.L ^ 12)⁻¹ ((n : ℝ) / (N : ℝ)) := fun _ hn => (Finset.mem_filter.1 hn).2.2
  have hR0_props_f := hR0_props U
  have hR0_props_T := hR0_props U_T
  have hR0_props_2 := hR0_props (U₀ + U_O + U_H)
  exact late_rem_band_assemble hS hN hK hr
    (M_c := M_c_coef * lv.L ^ (-22 : ℝ))
    (M_R := C_RvH * (K_tot * lv.L ^ (-22 : ℝ)))
    (M_T := (C_cT + C_RvT) * (K_rem * lv.L ^ (-28 : ℝ)))
    (M_cr := C_sob2 * lv.L ^ (-28 : ℝ))
    hLpos hμ0 hμ hMφ_pos.le (by positivity) (by positivity) (by positivity)
    (by positivity) hCU_pos.le hCnl_pos.le hlamf_ge23 hCblk_Mφ
    (by
      have h1 : (C_cT + C_RvT) * K_rem + (3 / 2 : ℝ) * C_sob2 ≤ C_blk :=
        (le_add_of_nonneg_right (by positivity : 0 ≤ (5 / 2 : ℝ) * M_c_coef + C_RvH * K_tot)).trans
          (by convert hCblk_coupl using 1; ring)
      calc (C_cT + C_RvT) * (K_rem * lv.L ^ (-28 : ℝ)) + (3 / 2 : ℝ) * (C_sob2 * lv.L ^ (-28 : ℝ))
          = ((C_cT + C_RvT) * K_rem + (3 / 2 : ℝ) * C_sob2) * lv.L ^ (-28 : ℝ) := by ring
        _ ≤ C_blk * lv.L ^ (-28 : ℝ) := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hLpos (-28 : ℝ)).le)
    (by
      have h1 : (5 / 2 : ℝ) * M_c_coef + C_RvH * K_tot ≤ C_blk :=
        (le_add_of_nonneg_left (by positivity : 0 ≤ (C_cT + C_RvT) * K_rem + (3 / 2 : ℝ) * C_sob2)).trans
          (by convert hCblk_coupl using 1; ring)
      calc (5 / 2 : ℝ) * (M_c_coef * lv.L ^ (-22 : ℝ)) + C_RvH * (K_tot * lv.L ^ (-22 : ℝ))
          = ((5 / 2 : ℝ) * M_c_coef + C_RvH * K_tot) * lv.L ^ (-22 : ℝ) := by ring
        _ ≤ C_blk * lv.L ^ (-22 : ℝ) := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hLpos (-22 : ℝ)).le)
    (by
      calc (C_U + C_nl / ((2 / 3 : ℝ) * S.lamC)) * (M_c_coef * lv.L ^ (-22 : ℝ))
          = ((C_U + C_nl / ((2 / 3 : ℝ) * S.lamC)) * M_c_coef) * lv.L ^ (-22 : ℝ) := by ring
        _ ≤ C_blk * lv.L ^ (-22 : ℝ) := mul_le_mul_of_nonneg_right hCblk_self0 (Real.rpow_pos_of_pos hLpos (-22 : ℝ)).le)
    hSelf U hAF hcSm_cm.1.continuousOn hcr_ok.c1.continuousOn hcr_bd_pt hctot_eq (fun _ _ => rfl)
    hctot_per hctot_cm2 hctot_bd hR0_props_f.1 hR0_props_T.1 hR0_props_2.1
    hR0_split hR0_props_f.2 hR0_props_2.2 hFs_c hwFs_L2
    (fun hcT_c => by
      obtain ⟨hb1, hb2⟩ := late_rem_T_self_shift_bounds ϱ hP hN hK hr hμ0 hμ
        (M_cT := C_cT * (K_rem * lv.L ^ (-28 : ℝ))) (M_RvT := C_RvT * (K_rem * lv.L ^ (-28 : ℝ)))
        (by positivity) (by positivity)
        (fun cs ss hcd => ((hcT (Bhat := rf.Bhat s) hN hN1 (hk_ok_of ((le_max_right _ _).trans (le_max_left _ _)))
          hlamf_rng hlam_rng hμ0 hμ hT_band hZ_eq hZ₁ hZ₁_cm hZ₂_per hZ₂_cm hΦ_per hΦ_cm
          hδ₁_nn hδ₂_nn hbΦ_nn
          (hδ_sum_le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))) hcd).2).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hrem_le hC_cT.le) 2)
            (integral_nonneg fun _ => sq_nonneg _)))
        (fun cs ss hcd => ((hRvT (Bhat := rf.Bhat s) hN hN1 (hk_ok_of ((le_max_left _ _).trans (le_max_right _ _)))
          hlamf_rng hlam_rng hμ0 hμ hT_band hZ_eq hZ₁ hZ₁_cm hZ₂_per hZ₂_cm hΦ_per hΦ_cm
          hδ₁_nn hδ₂_nn hbΦ_nn
          (hδ_sum_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hcd).2).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hrem_le hC_RvT.le) 2)
            (integral_nonneg fun _ => sq_nonneg _)))
        U hcT_c hR0_props_T.1
      linarith)

private lemma mode_apriori_band_bcs {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {lv : Level} {lamf : ℝ} {N K r : ℕ} {Ap B : Finset ℕ}
    (hN : 1 ≤ N) (hr1 : 1 ≤ r) (hlamf : 0 < lamf) (hB : B ⊆ Finset.Icc 1 K)
    (hAp : ApStrict S lv lamf N Ap)
    {se : ℝ} (hse : se ≤ 0)
    (U : C(Icc se 0, FullGalH S.P.lo S.P.hi K r)) (U_I U_lift : FullGalH S.P.lo S.P.hi K r)
    (α β : ℕ → ℝ)
    (hUI_proj0 : ProjEq S lamf N Ap (fullGalSynth N K r U_I) (fun _ => 0) (fun _ => 0))
    (hU0_proj0 : ProjEq S lamf N Ap (fullGalSynth N K r (U ⟨0, right_mem_Icc.mpr hse⟩)) (fun _ => 0) (fun _ => 0))
    (hUlift_eq : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → fullGalSynth N K r U_lift p = liftZ S lamf N Ap α β p) :
    let V_I := fullGalToModeVec hS.strip K r B hB U_I
    let V_lift := fullGalToModeVec hS.strip K r B hB U_lift
    let W0 := fullGalToModeVec hS.strip K r B hB (U ⟨0, right_mem_Icc.mpr hse⟩)
    (∀ (n : B) {z qk Pk} (hcr : S.IsCritical (lamf * (n.1 : ℝ) / (N : ℝ)) 0 z qk Pk),
      lv.h lamf < S.sigma (lamf * (n.1 : ℝ) / (N : ℝ)) 0 →
      growCoordCLM hcr (toPair12CLM hS.strip (V_I n)).ofLp.1 = 0 ∧
      growCoordCLM hcr (toPair12CLM hS.strip (V_I n)).ofLp.2 = 0) ∧
    (∀ (n : B), S.sigma (lamf * (n.1 : ℝ) / (N : ℝ)) 0 ≤ lv.h lamf → V_lift n = 0) ∧
    (∀ (n : B) {z qk Pk} (hcr : S.IsCritical (lamf * (n.1 : ℝ) / (N : ℝ)) 0 z qk Pk),
      lv.h lamf < S.sigma (lamf * (n.1 : ℝ) / (N : ℝ)) 0 →
      projPlusCLM hcr (toPair12CLM hS.strip (V_lift n)).ofLp.1 = (toPair12CLM hS.strip (V_lift n)).ofLp.1 ∧
      projPlusCLM hcr (toPair12CLM hS.strip (V_lift n)).ofLp.2 = (toPair12CLM hS.strip (V_lift n)).ofLp.2) ∧
    (∀ (n : B) {z qk Pk} (hcr : S.IsCritical (lamf * (n.1 : ℝ) / (N : ℝ)) 0 z qk Pk),
      lv.h lamf < S.sigma (lamf * (n.1 : ℝ) / (N : ℝ)) 0 →
      growCoordCLM hcr (toPair12CLM hS.strip (W0 n)).ofLp.1 = 0 ∧
      growCoordCLM hcr (toPair12CLM hS.strip (W0 n)).ofLp.2 = 0) := by
  intro V_I V_lift W0
  have hlift := liftZ_fullGalToModeVec_projPlus hS hN hr1 hlamf hB hAp α β U_lift hUlift_eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n z qk Pk hcr hgt
    have hnAp : n.1 ∈ Ap := (hAp n.1).2 ⟨(Finset.mem_Icc.1 (hB n.2)).1, hgt⟩
    have hgr := growCoordCLM_fullGalToModeVec_eq_growReIm hS hN hr1 B hB U_I n hlamf hcr
    have hp := hUI_proj0 n.1 hnAp
    exact ⟨by rw [hgr.1, hp.2, neg_zero], by rw [hgr.2, hp.1]⟩
  · intro n hle
    have hnotAp : n.1 ∉ Ap := fun hmem => not_lt_of_ge hle ((hAp n.1).1 hmem).2
    exact hlift.1 n hnotAp
  · intro n z qk Pk hcr hgt
    have hnAp : n.1 ∈ Ap := (hAp n.1).2 ⟨(Finset.mem_Icc.1 (hB n.2)).1, hgt⟩
    have h := hlift.2 n hnAp hcr
    exact ⟨h.2.2.1, h.2.2.2⟩
  · intro n z qk Pk hcr hgt
    have hnAp : n.1 ∈ Ap := (hAp n.1).2 ⟨(Finset.mem_Icc.1 (hB n.2)).1, hgt⟩
    have hgr := growCoordCLM_fullGalToModeVec_eq_growReIm hS hN hr1 B hB (U ⟨0, right_mem_Icc.mpr hse⟩) n hlamf hcr
    have hp := hU0_proj0 n.1 hnAp
    exact ⟨by rw [hgr.1, hp.2, neg_zero], by rw [hgr.2, hp.1]⟩

private lemma fullGal_mild_mode0_proj {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N K r : ℕ} (hN : 1 ≤ N) {lamf se M_rhs : ℝ} (hlamf : 0 < lamf) (hse : se ≤ 0) (_hM : 0 ≤ M_rhs)
    (U : C(Icc se 0, FullGalH S.P.lo S.P.hi K r)) (U₀ : FullGalH S.P.lo S.P.hi K r)
    (rem : ℝ → FullGalH S.P.lo S.P.hi K r)
    (hrem_m : AEStronglyMeasurable rem (volume.restrict (Icc se 0)))
    (hrem_bd : ∀ τ ∈ Icc se 0, ‖rem τ‖ ≤ M_rhs)
    (hmild : ∀ s : Icc se 0, U s = U₀ + ∫ τ in se..(s : ℝ),
      (fullGalFlatOp hS N K r hN hlamf 0 (U (Set.projIcc se 0 hse τ)) + rem τ)) :
    let w₀ : C(Icc se 0, L2E S.P.lo S.P.hi) :=
      ⟨fun s => wtdH1DCLM hS.strip r (U s).1,
        (wtdH1DCLM hS.strip r).continuous.comp (continuous_fst.comp U.continuous)⟩
    ∀ s : Icc se 0, w₀ s = w₀ ⟨se, left_mem_Icc.mpr hse⟩ +
      ∫ τ in se..(s : ℝ), wtdH1DCLM hS.strip r (rem τ).1 := by
  intro w₀ s
  let rhs : ℝ → FullGalH S.P.lo S.P.hi K r := fun τ =>
    fullGalFlatOp hS N K r hN hlamf 0 (U (Set.projIcc se 0 hse τ)) + rem τ
  let L0 : FullGalH S.P.lo S.P.hi K r →L[ℝ] L2E S.P.lo S.P.hi :=
    (wtdH1DCLM hS.strip r).comp (ContinuousLinearMap.fst ℝ _ _)
  obtain ⟨MU, hMU⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc se 0)
    (f := fun τ => U (Set.projIcc se 0 hse τ)) (U.continuous.comp continuous_projIcc).continuousOn
  have hrhs_m : AEStronglyMeasurable rhs (volume.restrict (Icc se 0)) :=
    ((fullGalFlatOp hS N K r hN hlamf 0).continuous.comp (U.continuous.comp continuous_projIcc)).aestronglyMeasurable.add hrem_m
  have hrhs_int : IntegrableOn rhs (Icc se 0) volume := by
    refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
      (C := ‖fullGalFlatOp hS N K r hN hlamf 0‖ * max MU 0 + M_rhs)).mono' hrhs_m ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    calc ‖rhs τ‖ ≤ ‖fullGalFlatOp hS N K r hN hlamf 0 (U (Set.projIcc se 0 hse τ))‖ + ‖rem τ‖ := norm_add_le _ _
      _ ≤ ‖fullGalFlatOp hS N K r hN hlamf 0‖ * ‖U (Set.projIcc se 0 hse τ)‖ + M_rhs :=
            add_le_add (ContinuousLinearMap.le_opNorm _ _) (hrem_bd τ hτ)
      _ ≤ ‖fullGalFlatOp hS N K r hN hlamf 0‖ * max MU 0 + M_rhs :=
            add_le_add (mul_le_mul_of_nonneg_left ((hMU τ hτ).trans (le_max_left _ _)) (norm_nonneg _)) le_rfl
  have hii : IntervalIntegrable rhs volume se (s : ℝ) :=
    (hrhs_int.mono_set (by rw [uIcc_of_le s.2.1]; exact Icc_subset_Icc le_rfl s.2.2)).intervalIntegrable
  have hse_eq : w₀ ⟨se, left_mem_Icc.mpr hse⟩ = L0 U₀ := by
    change L0 (U ⟨se, left_mem_Icc.mpr hse⟩) = L0 U₀
    rw [hmild ⟨se, left_mem_Icc.mpr hse⟩, intervalIntegral.integral_same, add_zero]
  rw [hse_eq]
  change L0 (U s) = L0 U₀ + _
  rw [hmild s, map_add, ← L0.intervalIntegral_comp_comm hii]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ => ?_
  change wtdH1DCLM hS.strip r ((fullGalFlatOp hS N K r hN hlamf 0 (U (Set.projIcc se 0 hse τ))).1 + (rem τ).1) =
    wtdH1DCLM hS.strip r (rem τ).1
  have h0 : (fullGalFlatOp hS N K r hN hlamf 0 (U (Set.projIcc se 0 hse τ))).1 = 0 := rfl
  rw [h0, zero_add]

private lemma band_weighted_L2_from_mild {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {lv : Level} {lamf : ℝ} {N K r : ℕ} {Ap B : Finset ℕ}
    (hN : 1 ≤ N) (hr1 : 1 ≤ r) (hlamf : 0 < lamf) (hB : B ⊆ Finset.Icc 1 K)
    (hAp : ApStrict S lv lamf N Ap)
    {se K_F K_B M_g_sc : ℝ} (hse : se ≤ 0) (hh0 : 0 ≤ lv.h lamf)
    (hKF : 0 ≤ K_F) (hKB : 0 ≤ K_B) (hMg : 0 ≤ M_g_sc)
    (U : C(Icc se 0, FullGalH S.P.lo S.P.hi K r)) (U_I U_lift : FullGalH S.P.lo S.P.hi K r)
    (α β : ℕ → ℝ) (g : ℝ → ModeVec S.P B)
    (hg_m : AEStronglyMeasurable g (volume.restrict (Icc se 0)))
    (hW_mild : ∀ s : Icc se 0,
      fullGalToModeVec hS.strip K r B hB (U s) =
        (fullGalToModeVec hS.strip K r B hB U_I + fullGalToModeVec hS.strip K r B hB U_lift) +
          ∫ τ in se..(s : ℝ),
            (bandFlatOpCLM hS hN hlamf B hB (fullGalToModeVec hS.strip K r B hB (U (Set.projIcc se 0 hse τ))) + g τ))
    (hUI_proj0 : ProjEq S lamf N Ap (fullGalSynth N K r U_I) (fun _ => 0) (fun _ => 0))
    (hU0_proj0 : ProjEq S lamf N Ap (fullGalSynth N K r (U ⟨0, right_mem_Icc.mpr hse⟩)) (fun _ => 0) (fun _ => 0))
    (hUlift_eq : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → fullGalSynth N K r U_lift p = liftZ S lamf N Ap α β p)
    (hg_bd : ∀ τ ∈ Icc se 0, exp (-lv.h lamf * (τ - se)) * (√(π * (N : ℝ)) * ‖g τ‖) ≤ M_g_sc)
    (hF_bd : ∀ n ∈ B, ∀ dt : ℝ, 0 ≤ dt → dt ≤ -se →
      exp (-lv.h lamf * dt) * ‖modeKernelFwd hS hlamf hN (lv.h lamf) n dt‖ ≤ K_F)
    (hB_bd : ∀ n ∈ B, ∀ dt : ℝ, se ≤ dt → dt ≤ 0 →
      exp (-lv.h lamf * dt) * ‖modeKernelBwd hS hlamf hN (lv.h lamf) n dt‖ ≤ K_B) :
    let V_I := fullGalToModeVec hS.strip K r B hB U_I
    let V_lift := fullGalToModeVec hS.strip K r B hB U_lift
    (∀ s : Icc se 0,
      exp (-lv.h lamf * ((s : ℝ) - se)) * (√(π * (N : ℝ)) * ‖fullGalToModeVec hS.strip K r B hB (U s)‖) ≤
        K_F * (√(π * (N : ℝ)) * ‖V_I‖) + (K_F + K_B) * (-se) * M_g_sc) ∧
    √(π * (N : ℝ)) * ‖V_lift‖ ≤ K_B * (-se) * M_g_sc := by
  intro V_I V_lift
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hsq_pos : 0 < √(π * (N : ℝ)) := Real.sqrt_pos.2 (by positivity)
  let W : C(Icc se 0, ModeVec S.P B) :=
    ⟨fun s => fullGalToModeVec hS.strip K r B hB (U s),
      (fullGalToModeVec hS.strip K r B hB).continuous.comp U.continuous⟩
  obtain ⟨hVI_o, hVl_sub, hVl_gr, hW0_o⟩ :=
    mode_apriori_band_bcs hS hN hr1 hlamf hB hAp hse U U_I U_lift α β hUI_proj0 hU0_proj0 hUlift_eq
  have hgw_bd : ∀ τ ∈ Icc se 0, ‖exp (-lv.h lamf * (τ - se)) • g τ‖ ≤ M_g_sc / √(π * (N : ℝ)) := fun τ hτ => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _), le_div_iff₀ hsq_pos]
    have := hg_bd τ hτ; linarith
  have heq := band_mild_eq_bandSolveWeighted hS hN hlamf hh0 hse (div_nonneg hMg hsq_pos.le) B hB
    W V_I V_lift g hg_m hgw_bd hW_mild hVI_o hVl_sub hVl_gr hW0_o
  have hgw_m : AEStronglyMeasurable (fun τ => exp (-lv.h lamf * (τ - se)) • g τ) (volume.restrict (Icc se 0)) :=
    (by fun_prop : Continuous fun τ : ℝ => exp (-lv.h lamf * (τ - se))).aestronglyMeasurable.smul hg_m
  have hgw_ae : ∀ᵐ τ ∂(volume.restrict (Icc se 0)), ‖exp (-lv.h lamf * (τ - se)) • g τ‖ ≤ M_g_sc / √(π * (N : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact hgw_bd τ hτ
  have hnorm := bandSolveWeighted_norm_le hS hlamf hN hse hKF hKB (div_nonneg hMg hsq_pos.le) B V_I
    (fun τ => exp (-lv.h lamf * (τ - se)) • g τ) hgw_m hgw_ae hF_bd hB_bd
  constructor
  · intro s
    have h1 := hnorm.1 (s : ℝ) s.2
    rw [← heq.1 s, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hsq_pos.le
    have hmul : √(π * (N : ℝ)) * ((K_F + K_B) * -se * (M_g_sc / √(π * (N : ℝ)))) = (K_F + K_B) * -se * M_g_sc := by
      field_simp [hsq_pos.ne']
    have hord : exp (-lv.h lamf * ((s : ℝ) - se)) * (√(π * (N : ℝ)) * ‖fullGalToModeVec hS.strip K r B hB (U s)‖) =
        √(π * (N : ℝ)) * (exp (-lv.h lamf * ((s : ℝ) - se)) * ‖W s‖) := by
      change exp (-lv.h lamf * ((s : ℝ) - se)) * (√(π * (N : ℝ)) * ‖W s‖) = _; ring
    linarith [h2, hmul, hord]
  · have h1 := hnorm.2
    rw [← heq.2] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hsq_pos.le
    have hmul : √(π * (N : ℝ)) * (K_B * -se * (M_g_sc / √(π * (N : ℝ)))) = K_B * -se * M_g_sc := by
      field_simp [hsq_pos.ne']
    linarith [h2, hmul]

private lemma mode_apriori_bandH {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {lv : Level} {lamf : ℝ} {N K r : ℕ} {Ap : Finset ℕ}
    (hN : 1 ≤ N) (hK : 3 * N / 2 ≤ K) (hL2 : 2 ≤ lv.L) (hlamf : 0 < lamf)
    (hlamf_ge23 : (2 / 3 : ℝ) * S.lamC ≤ lamf)
    (_hlamf_54 : (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lamf)
    (hAp : ApStrict S lv lamf N Ap)
    {se c₀ C₀_c C_blk M_2_sc M_H : ℝ} (hse : se ≤ 0) (hh_pos : 0 < lv.h lamf)
    (hc₀_pos : 0 < c₀) (hC₀c_pos : 0 < C₀_c) (hCblk : 0 ≤ C_blk) (hM2sc : 0 ≤ M_2_sc) (_hMH : 0 ≤ M_H)
    (hLγ_ge : 3 * C_blk / (c₀ * S.lamC) ≤ lv.L)
    (hcoerc : ∀ V : ModeVec S.P (bandHFinset N K),
      c₀ * ‖V‖ ^ 2 ≤ ⟪V, bandCoercOpH hS (K := K) hN hlamf V⟫ ∧
      ⟪V, bandCoercOpH hS (K := K) hN hlamf V⟫ ≤ C₀_c * ‖V‖ ^ 2)
    (U : C(Icc se 0, FullGalH S.P.lo S.P.hi K r)) (U_I U_lift : FullGalH S.P.lo S.P.hi K r)
    (gH : ℝ → ModeVec S.P (bandHFinset N K))
    (hUlift_supp : U_lift.1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ Ap → U_lift.2 n = 0)
    (hgH_m : AEStronglyMeasurable gH (volume.restrict (Icc se 0)))
    (hgH_bd : ∀ τ ∈ Icc se 0, ‖gH τ‖ ≤ M_H)
    (hH_mild_pt : ∀ s : Icc se 0,
      fullGalToModeVec hS.strip K r (bandHFinset N K) (bandHFinset_subset_Icc N K) (U s) =
        (fullGalToModeVec hS.strip K r (bandHFinset N K) (bandHFinset_subset_Icc N K) U_I +
          fullGalToModeVec hS.strip K r (bandHFinset N K) (bandHFinset_subset_Icc N K) U_lift) +
          ∫ τ in se..(s : ℝ),
            (bandFlatOpCLM hS hN hlamf (bandHFinset N K) (bandHFinset_subset_Icc N K)
              (fullGalToModeVec hS.strip K r (bandHFinset N K) (bandHFinset_subset_Icc N K)
                (U (Set.projIcc se 0 hse τ))) + gH τ))
    (hH_pt : ∀ τ ∈ Icc se 0, ∃ Gs Ge : ModeVec S.P (bandHFinset N K),
      gH τ = Gs + Ge ∧
      |⟪Gs, bandCoercOpH hS (K := K) hN hlamf
        (fullGalToModeVec hS.strip K r (bandHFinset N K) (bandHFinset_subset_Icc N K)
          (U (Set.projIcc se 0 hse τ)))⟫| ≤
        (C_blk * lv.L ^ (-22 : ℝ)) *
          ‖fullGalToModeVec hS.strip K r (bandHFinset N K) (bandHFinset_subset_Icc N K)
            (U (Set.projIcc se 0 hse τ))‖ ^ 2 ∧
      ‖Ge‖ ≤ (M_2_sc / √(π * (N : ℝ))) * exp (lv.h lamf * (τ - se)))
    (s : Icc se 0) :
    let H := bandHFinset N K
    let hH_sub := bandHFinset_subset_Icc N K
    exp (-lv.h lamf * ((s : ℝ) - se)) * (√(π * (N : ℝ)) * ‖fullGalToModeVec hS.strip K r H hH_sub (U s)‖) ≤
      √(C₀_c / c₀) * (√(π * (N : ℝ)) * ‖fullGalToModeVec hS.strip K r H hH_sub U_I‖) +
      (2 * C₀_c / c₀) * (1 / lv.h lamf) * M_2_sc := by
  intro H hH_sub
  have hP := hS.strip
  have hL1 : 1 ≤ lv.L := by linarith
  have hLpos : 0 < lv.L := by linarith
  have hσ : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hsq_pos : 0 < √(π * (N : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hμ := inv_L12_bounds hL2
  let W_H : C(Icc se 0, ModeVec S.P H) :=
    ⟨fun t => fullGalToModeVec hP K r H hH_sub (U t), (fullGalToModeVec hP K r H hH_sub).continuous.comp U.continuous⟩
  let G_self : ℝ → ModeVec S.P H := fun τ => if hτ : τ ∈ Icc se 0 then (hH_pt τ hτ).choose else 0
  let G_ext : ℝ → ModeVec S.P H := fun τ => if hτ : τ ∈ Icc se 0 then (hH_pt τ hτ).choose_spec.choose else 0
  have hG_spec : ∀ τ ∈ Icc se 0,
      gH τ = G_self τ + G_ext τ ∧
      |⟪G_self τ, bandCoercOpH hS (K := K) hN hlamf (W_H (Set.projIcc se 0 hse τ))⟫| ≤
        (C_blk * lv.L ^ (-22 : ℝ)) * ‖W_H (Set.projIcc se 0 hse τ)‖ ^ 2 ∧
      ‖G_ext τ‖ ≤ (M_2_sc / √(π * (N : ℝ))) * exp (lv.h lamf * (τ - se)) := fun τ hτ => by
    dsimp only [G_self, G_ext]; rw [dite_eq_left hτ, dite_eq_left hτ]
    exact (hH_pt τ hτ).choose_spec.choose_spec
  obtain ⟨MW, hMW⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc se 0)
    (f := fun τ => W_H (Set.projIcc se 0 hse τ)) (W_H.continuous.comp continuous_projIcc).continuousOn
  have hH_sum_eq : ∀ τ ∈ Icc se 0,
      bandFlatOpCLM hS hN hlamf H hH_sub (W_H (Set.projIcc se 0 hse τ)) + G_self τ + G_ext τ =
        bandFlatOpCLM hS hN hlamf H hH_sub (W_H (Set.projIcc se 0 hse τ)) + gH τ := fun τ hτ => by
    rw [add_assoc, (hG_spec τ hτ).1]
  have : SecondCountableTopologyEither ℝ (ModeVec S.P H) := ⟨Or.inl inferInstance⟩
  have hG_m0 : AEStronglyMeasurable (fun τ =>
      bandFlatOpCLM hS hN hlamf H hH_sub (W_H (Set.projIcc se 0 hse τ)) + gH τ) (volume.restrict (Icc se 0)) :=
    ((bandFlatOpCLM hS hN hlamf H hH_sub).continuous.comp (W_H.continuous.comp continuous_projIcc)).aestronglyMeasurable.add hgH_m
  have hG_m : AEStronglyMeasurable (fun τ =>
      bandFlatOpCLM hS hN hlamf H hH_sub (W_H (Set.projIcc se 0 hse τ)) + G_self τ + G_ext τ)
      (volume.restrict (Icc se 0)) := by
    refine hG_m0.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact (hH_sum_eq τ hτ).symm
  let C_Hrhs : ℝ := ‖bandFlatOpCLM hS hN hlamf H hH_sub‖ * max MW 0 + M_H
  have hG_bd0 : ∀ τ ∈ Icc se 0,
      ‖bandFlatOpCLM hS hN hlamf H hH_sub (W_H (Set.projIcc se 0 hse τ)) + gH τ‖ ≤ C_Hrhs := fun τ hτ => by
    calc _ ≤ ‖bandFlatOpCLM hS hN hlamf H hH_sub (W_H (Set.projIcc se 0 hse τ))‖ + ‖gH τ‖ := norm_add_le _ _
      _ ≤ ‖bandFlatOpCLM hS hN hlamf H hH_sub‖ * ‖W_H (Set.projIcc se 0 hse τ)‖ + M_H :=
            add_le_add (ContinuousLinearMap.le_opNorm _ _) (hgH_bd τ hτ)
      _ ≤ C_Hrhs := add_le_add (mul_le_mul_of_nonneg_left ((hMW τ hτ).trans (le_max_left _ _)) (norm_nonneg _)) le_rfl
  have hG_bd : ∀ τ ∈ Icc se 0,
      ‖bandFlatOpCLM hS hN hlamf H hH_sub (W_H (Set.projIcc se 0 hse τ)) + G_self τ + G_ext τ‖ ≤ C_Hrhs := fun τ hτ => by
    rw [hH_sum_eq τ hτ]; exact hG_bd0 τ hτ
  have hH_mild : ∀ s₁' s₂' : Icc se 0, W_H s₂' - W_H s₁' = ∫ τ in (s₁' : ℝ)..(s₂' : ℝ),
      (bandFlatOpCLM hS hN hlamf H hH_sub (W_H (Set.projIcc se 0 hse τ)) + G_self τ + G_ext τ) := fun s₁' s₂' => by
    have hint_all : IntegrableOn (fun τ => bandFlatOpCLM hS hN hlamf H hH_sub (W_H (Set.projIcc se 0 hse τ)) + gH τ)
        (Icc se 0) volume := by
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := C_Hrhs)).mono' hG_m0 ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact hG_bd0 τ hτ
    have hii1 : IntervalIntegrable (fun τ => bandFlatOpCLM hS hN hlamf H hH_sub (W_H (Set.projIcc se 0 hse τ)) + gH τ) volume se (s₁' : ℝ) :=
      (hint_all.mono_set (uIcc_subset_Icc (left_mem_Icc.mpr hse) s₁'.2)).intervalIntegrable
    have hii12 : IntervalIntegrable (fun τ => bandFlatOpCLM hS hN hlamf H hH_sub (W_H (Set.projIcc se 0 hse τ)) + gH τ) volume (s₁' : ℝ) (s₂' : ℝ) :=
      (hint_all.mono_set (uIcc_subset_Icc s₁'.2 s₂'.2)).intervalIntegrable
    have hdiff : W_H s₂' - W_H s₁' = ∫ τ in (s₁' : ℝ)..(s₂' : ℝ),
        (bandFlatOpCLM hS hN hlamf H hH_sub (W_H (Set.projIcc se 0 hse τ)) + gH τ) := by
      change fullGalToModeVec hP K r H hH_sub (U s₂') - fullGalToModeVec hP K r H hH_sub (U s₁') = _
      rw [hH_mild_pt s₂', hH_mild_pt s₁', add_sub_add_left_eq_sub, sub_eq_iff_eq_add']
      exact (intervalIntegral.integral_add_adjacent_intervals hii1 hii12).symm
    rw [hdiff]
    refine intervalIntegral.integral_congr fun τ hτ => (hH_sum_eq τ (uIcc_subset_Icc s₁'.2 s₂'.2 hτ)).symm
  have hγ_small : 2 * (C_blk * lv.L ^ (-22 : ℝ)) / c₀ ≤ lv.h lamf := by
    have hL10 : lv.L ≤ lv.L ^ (10 : ℕ) := le_self_pow₀ hL1 (by norm_num)
    have h22_12 : lv.L ^ (-22 : ℝ) * lv.L ^ (12 : ℕ) = (lv.L ^ (10 : ℕ))⁻¹ := by
      rw [← Real.rpow_natCast lv.L 12, ← Real.rpow_add hLpos,
        show (-22 : ℝ) + ((12 : ℕ) : ℝ) = -((10 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hLpos.le, Real.rpow_natCast]
    have hprod : 3 * C_blk ≤ lv.L ^ (10 : ℕ) * (c₀ * S.lamC) :=
      ((div_le_iff₀ (by positivity)).1 hLγ_ge).trans (mul_le_mul_of_nonneg_right hL10 (by positivity))
    change 2 * (C_blk * lv.L ^ (-22 : ℝ)) / c₀ ≤ lamf / lv.L ^ (12 : ℕ)
    rw [div_le_div_iff₀ hc₀_pos (pow_pos hLpos 12)]
    calc 2 * (C_blk * lv.L ^ (-22 : ℝ)) * lv.L ^ (12 : ℕ)
        = 2 * C_blk * (lv.L ^ (-22 : ℝ) * lv.L ^ (12 : ℕ)) := by ring
      _ = 2 * C_blk / lv.L ^ (10 : ℕ) := by rw [h22_12, div_eq_mul_inv]
      _ ≤ (2 / 3 : ℝ) * S.lamC * c₀ := by rw [div_le_iff₀ (pow_pos hLpos 10)]; linarith
      _ ≤ lamf * c₀ := mul_le_mul_of_nonneg_right hlamf_ge23 hc₀_pos.le
  have hH_en := bandH_weighted_energy_bound hS hN hlamf hh_pos hse hc₀_pos hC₀c_pos
    (by positivity) (div_nonneg hM2sc hsq_pos.le) (by positivity)
    hcoerc hγ_small W_H G_self G_ext hG_m hG_bd hH_mild
    (fun τ hτ => (hG_spec τ hτ).2.1) (fun τ hτ => (hG_spec τ hτ).2.2) s
  have hWH_se : W_H ⟨se, left_mem_Icc.mpr hse⟩ = fullGalToModeVec hP K r H hH_sub U_I := by
    have hAp_notH : ∀ n ∈ Ap, n ∉ H := (apStrict_subset_T_union_Opos hS hN hLpos hlamf_ge23 hμ.1 hμ.2 hK hAp).2.1
    have hVlH : fullGalToModeVec hP K r H hH_sub U_lift = 0 := by
      apply WithLp.ofLp_injective; funext n
      have hnotAp : n.1 ∉ Ap := fun hmem => hAp_notH n.1 hmem n.2
      have hz := hUlift_supp.2 ⟨n.1, hH_sub n.2⟩ hnotAp
      apply WithLp.ofLp_injective; apply Prod.ext
      · change wtdH1DCLM hP r (U_lift.2 ⟨n.1, hH_sub n.2⟩).1 = 0; rw [hz, Prod.fst_zero, map_zero]
      · change wtdH1DCLM hP r (U_lift.2 ⟨n.1, hH_sub n.2⟩).2 = 0; rw [hz, Prod.snd_zero, map_zero]
    change fullGalToModeVec hP K r H hH_sub (U ⟨se, left_mem_Icc.mpr hse⟩) = _
    rw [hH_mild_pt ⟨se, left_mem_Icc.mpr hse⟩, intervalIntegral.integral_same, add_zero, hVlH, add_zero]
  rw [hWH_se] at hH_en
  have hmul := mul_le_mul_of_nonneg_left hH_en hsq_pos.le
  have hsimp : √(π * (N : ℝ)) * (2 * C₀_c / (c₀ * lv.h lamf) * (M_2_sc / √(π * (N : ℝ)))) =
      (2 * C₀_c / c₀) * (1 / lv.h lamf) * M_2_sc := by field_simp [hsq_pos.ne']
  have hord : exp (-lv.h lamf * ((s : ℝ) - se)) * (√(π * (N : ℝ)) * ‖fullGalToModeVec hP K r H hH_sub (U s)‖) =
      √(π * (N : ℝ)) * (exp (-lv.h lamf * ((s : ℝ) - se)) * ‖W_H s‖) := by
    change exp (-lv.h lamf * ((s : ℝ) - se)) * (√(π * (N : ℝ)) * ‖W_H s‖) = _; ring
  linarith [hmul, hsimp, hord]

private lemma mode_apriori_blk_pt (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {lv : Level} {lamf : ℝ} {N K r : ℕ} {rf : LateRefData}
    (hN : 1 ≤ N) (hK : 3 * N / 2 ≤ K) (hLpos : 0 < lv.L) (hlamf : 0 < lamf)
    (hse : lv.se lamf ≤ 0) (hμ0 : 0 < (lv.L ^ 12)⁻¹) (hμ : (lv.L ^ 12)⁻¹ < 1 / 4)
    {C_blk A₁_w A₂ T₁ T₂ : ℝ} (hCblk1 : 1 ≤ C_blk) (hA1w : 0 ≤ A₁_w) (_hA2 : 0 ≤ A₂)
    (U : C(Icc (lv.se lamf) 0, FullGalH S.P.lo S.P.hi K r))
    (F : ℝ → ℝ × ℝ → ℝ)
    (g₀ : ℝ → L2E S.P.lo S.P.hi)
    (g_B : ∀ (B : Finset ℕ), B ⊆ Finset.Icc 1 K → ℝ → ModeVec S.P B)
    (hT₁_ge : ∀ s : Icc (lv.se lamf) 0,
      exp (-lv.h lamf * ((s : ℝ) - lv.se lamf)) *
        (√(π * (N : ℝ)) * ‖fullGalToModeVec hS.strip K r (bandTFinset N (lv.L ^ 12)⁻¹)
          (bandTFinset_subset_Icc hN hμ0 hμ hK) (U s)‖) ≤ T₁)
    (hT₂_ge : ∀ s : Icc (lv.se lamf) 0,
      exp (-lv.h lamf * ((s : ℝ) - lv.se lamf)) * (√(2 * π * (N : ℝ)) * ‖wtdH1DCLM hS.strip r (U s).1‖) +
      exp (-lv.h lamf * ((s : ℝ) - lv.se lamf)) * (√(π * (N : ℝ)) *
        ‖fullGalToModeVec hS.strip K r (bandOposFinset N (lv.L ^ 12)⁻¹)
          (bandOposFinset_subset_Icc hK) (U s)‖) +
      exp (-lv.h lamf * ((s : ℝ) - lv.se lamf)) * (√(π * (N : ℝ)) *
        ‖fullGalToModeVec hS.strip K r (bandHFinset N K) (bandHFinset_subset_Icc N K) (U s)‖) ≤ T₂)
    (hblk_at : ∀ τ ∈ Icc (lv.se lamf) 0,
      let Uτ := U (Set.projIcc (lv.se lamf) 0 hse τ)
      let T := bandTFinset N (lv.L ^ 12)⁻¹
      let O := bandOposFinset N (lv.L ^ 12)⁻¹
      let H := bandHFinset N K
      let fτ := fullGalSynth N K r Uτ
      let c_tot : ℝ × ℝ → ℝ := fun p =>
        cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) p + rf.cr τ p
      let rem_full : ℝ × ℝ → ℝ := fun p =>
        -c_tot p * dxFn fτ p + R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) fτ p + F τ p
      let g_self : ℝ × ℝ → ℝ := fun p => -c_tot p * dxFn (fullGalSynth N K r (fullGalBandRestrict H Uτ)) p
      let g_ext : ℝ × ℝ → ℝ := fun p =>
        -c_tot p * dxFn (fullGalSynth N K r (fullGalMode0Restrict Uτ + fullGalBandRestrict T Uτ + fullGalBandRestrict O Uτ)) p +
          R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) fτ p + F τ p
      let X₁ := √(π * (N : ℝ)) * ‖fullGalToModeVec hS.strip K r T (bandTFinset_subset_Icc hN hμ0 hμ hK) Uτ‖
      let X₂ := √(2 * π * (N : ℝ)) * ‖wtdH1DCLM hS.strip r Uτ.1‖ +
        √(π * (N : ℝ)) * ‖fullGalToModeVec hS.strip K r O (bandOposFinset_subset_Icc hK) Uτ‖ +
        √(π * (N : ℝ)) * ‖fullGalToModeVec hS.strip K r H (bandHFinset_subset_Icc N K) Uτ‖
      ∃ (hrem_c : ContinuousOn rem_full (univ ×ˢ S.P.E))
        (hself_c : ContinuousOn g_self (univ ×ˢ S.P.E))
        (hext_c : ContinuousOn g_ext (univ ×ˢ S.P.E)),
        (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → rem_full p = g_self p + g_ext p) ∧
        √(π * (N : ℝ)) * ‖modeProjB hS.strip hN T hrem_c‖ ≤
          C_blk * (A₂ * lv.Omega lamf (lv.se lamf) τ + lv.L ^ (-28 : ℝ) * X₁ + lv.L ^ (-22 : ℝ) * X₂) ∧
        √(π * (N : ℝ)) * ‖modeProjB hS.strip hN O hrem_c‖ ≤
          C_blk * (A₂ * lv.Omega lamf (lv.se lamf) τ + lv.L ^ (-22 : ℝ) * X₁ + lv.L ^ (-22 : ℝ) * X₂) ∧
        √(2 * π * (N : ℝ)) * ‖modeProj0 hS.strip hN hrem_c‖ ≤
          C_blk * (A₂ * lv.Omega lamf (lv.se lamf) τ + lv.L ^ (-22 : ℝ) * X₁ + lv.L ^ (-22 : ℝ) * X₂) ∧
        (∀ (hlamf' : 0 < lamf),
          |⟪modeProjB hS.strip hN H hself_c, bandCoercOpH hS (K := K) hN hlamf'
            (fullGalToModeVec hS.strip K r H (bandHFinset_subset_Icc N K) Uτ)⟫| ≤
            (C_blk * lv.L ^ (-22 : ℝ)) * ‖fullGalToModeVec hS.strip K r H (bandHFinset_subset_Icc N K) Uτ‖ ^ 2) ∧
        √(π * (N : ℝ)) * ‖modeProjB hS.strip hN H hext_c‖ ≤
          C_blk * (A₂ * lv.Omega lamf (lv.se lamf) τ + lv.L ^ (-22 : ℝ) * X₁ + lv.L ^ (-22 : ℝ) * X₂))
    (hrem_proj : ∀ τ ∈ Icc (lv.se lamf) 0,
      let Uτ := U (Set.projIcc (lv.se lamf) 0 hse τ)
      let fτ := fullGalSynth N K r Uτ
      let rem_full : ℝ × ℝ → ℝ := fun p =>
        -(cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) p + rf.cr τ p) * dxFn fτ p +
          R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) fτ p + F τ p
      ∀ (hrem_c : ContinuousOn rem_full (univ ×ˢ S.P.E)),
        g₀ τ = modeProj0 hS.strip hN hrem_c ∧
        ∀ (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K),
          g_B B hB τ = modeProjB hS.strip hN B hrem_c) :
    let T := bandTFinset N (lv.L ^ 12)⁻¹
    let O := bandOposFinset N (lv.L ^ 12)⁻¹
    let H := bandHFinset N K
    let I := A₁_w + A₂
    let M_T_sc := C_blk * (I + lv.L ^ (-28 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂)
    let M_2_sc := C_blk * (I + lv.L ^ (-22 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂)
    ∀ τ ∈ Icc (lv.se lamf) 0,
      exp (-lv.h lamf * (τ - lv.se lamf)) *
        (√(π * (N : ℝ)) * ‖g_B T (bandTFinset_subset_Icc hN hμ0 hμ hK) τ‖) ≤ M_T_sc ∧
      exp (-lv.h lamf * (τ - lv.se lamf)) *
        (√(π * (N : ℝ)) * ‖g_B O (bandOposFinset_subset_Icc hK) τ‖) ≤ M_2_sc ∧
      ‖g₀ τ‖ ≤ (M_2_sc / √(2 * π * (N : ℝ))) * exp (lv.h lamf * (τ - lv.se lamf)) ∧
      ∃ Gs Ge : ModeVec S.P H,
        g_B H (bandHFinset_subset_Icc N K) τ = Gs + Ge ∧
        |⟪Gs, bandCoercOpH hS (K := K) hN hlamf
          (fullGalToModeVec hS.strip K r H (bandHFinset_subset_Icc N K) (U (Set.projIcc (lv.se lamf) 0 hse τ)))⟫| ≤
          (C_blk * lv.L ^ (-22 : ℝ)) *
            ‖fullGalToModeVec hS.strip K r H (bandHFinset_subset_Icc N K) (U (Set.projIcc (lv.se lamf) 0 hse τ))‖ ^ 2 ∧
        ‖Ge‖ ≤ (M_2_sc / √(π * (N : ℝ))) * exp (lv.h lamf * (τ - lv.se lamf)) := by
  intro T O H I M_T_sc M_2_sc τ hτ
  have hP := hS.strip
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hsq_pos : 0 < √(π * (N : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hsq2_pos : 0 < √(2 * π * (N : ℝ)) := Real.sqrt_pos.2 (by positivity)
  let se := lv.se lamf
  let h := lv.h lamf
  let sτ : Icc se 0 := Set.projIcc se 0 hse τ
  have hsτ_val : (sτ : ℝ) = τ := congrArg Subtype.val (Set.projIcc_of_mem hse hτ)
  obtain ⟨hrem_c, hself_c, hext_c, hsplit_pt, hbT, hbO, hb0, hbHs, hbHe⟩ := hblk_at τ hτ
  obtain ⟨hp0, hpB⟩ := hrem_proj τ hτ hrem_c
  have hexp_mul : exp (-h * (τ - se)) * lv.Omega lamf se τ = 1 := by
    unfold Level.Omega; rw [← exp_add]; simp [h, se]
  have hexp_pos : 0 < exp (-h * (τ - se)) := exp_pos _
  have hcancel : exp (-h * (τ - se)) * exp (h * (τ - se)) = 1 := by rw [← exp_add]; simp
  have hX1_le : exp (-h * (τ - se)) *
      (√(π * (N : ℝ)) * ‖fullGalToModeVec hP K r T (bandTFinset_subset_Icc hN hμ0 hμ hK) (U sτ)‖) ≤ T₁ := by
    have := hT₁_ge sτ; rwa [hsτ_val] at this
  have hX2_le : exp (-h * (τ - se)) * (√(2 * π * (N : ℝ)) * ‖wtdH1DCLM hP r (U sτ).1‖ +
      √(π * (N : ℝ)) * ‖fullGalToModeVec hP K r O (bandOposFinset_subset_Icc hK) (U sτ)‖ +
      √(π * (N : ℝ)) * ‖fullGalToModeVec hP K r H (bandHFinset_subset_Icc N K) (U sτ)‖) ≤ T₂ := by
    have := hT₂_ge sτ; rw [hsτ_val] at this; linarith
  have hA2_le : exp (-h * (τ - se)) * (A₂ * lv.Omega lamf se τ) ≤ I := by
    have : exp (-h * (τ - se)) * (A₂ * lv.Omega lamf se τ) = A₂ := by
      calc _ = A₂ * (exp (-h * (τ - se)) * lv.Omega lamf se τ) := by ring
        _ = A₂ := by rw [hexp_mul, mul_one]
    rw [this]; dsimp only [I]; linarith
  have hscale22 : ∀ y : ℝ, y ≤ C_blk * (A₂ * lv.Omega lamf se τ +
      lv.L ^ (-22 : ℝ) * (√(π * (N : ℝ)) * ‖fullGalToModeVec hP K r T (bandTFinset_subset_Icc hN hμ0 hμ hK) (U sτ)‖) +
      lv.L ^ (-22 : ℝ) * (√(2 * π * (N : ℝ)) * ‖wtdH1DCLM hP r (U sτ).1‖ +
        √(π * (N : ℝ)) * ‖fullGalToModeVec hP K r O (bandOposFinset_subset_Icc hK) (U sτ)‖ +
        √(π * (N : ℝ)) * ‖fullGalToModeVec hP K r H (bandHFinset_subset_Icc N K) (U sτ)‖)) →
      exp (-h * (τ - se)) * y ≤ M_2_sc := fun y hy => by
    calc exp (-h * (τ - se)) * y
        ≤ exp (-h * (τ - se)) * (C_blk * (A₂ * lv.Omega lamf se τ +
            lv.L ^ (-22 : ℝ) * (√(π * (N : ℝ)) * ‖fullGalToModeVec hP K r T (bandTFinset_subset_Icc hN hμ0 hμ hK) (U sτ)‖) +
            lv.L ^ (-22 : ℝ) * (√(2 * π * (N : ℝ)) * ‖wtdH1DCLM hP r (U sτ).1‖ +
              √(π * (N : ℝ)) * ‖fullGalToModeVec hP K r O (bandOposFinset_subset_Icc hK) (U sτ)‖ +
              √(π * (N : ℝ)) * ‖fullGalToModeVec hP K r H (bandHFinset_subset_Icc N K) (U sτ)‖))) :=
          mul_le_mul_of_nonneg_left hy hexp_pos.le
      _ = C_blk * (exp (-h * (τ - se)) * (A₂ * lv.Omega lamf se τ) +
            lv.L ^ (-22 : ℝ) * (exp (-h * (τ - se)) * (√(π * (N : ℝ)) * ‖fullGalToModeVec hP K r T (bandTFinset_subset_Icc hN hμ0 hμ hK) (U sτ)‖)) +
            lv.L ^ (-22 : ℝ) * (exp (-h * (τ - se)) * (√(2 * π * (N : ℝ)) * ‖wtdH1DCLM hP r (U sτ).1‖ +
              √(π * (N : ℝ)) * ‖fullGalToModeVec hP K r O (bandOposFinset_subset_Icc hK) (U sτ)‖ +
              √(π * (N : ℝ)) * ‖fullGalToModeVec hP K r H (bandHFinset_subset_Icc N K) (U sτ)‖))) := by ring
      _ ≤ M_2_sc := by
          dsimp only [M_2_sc]
          exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hA2_le
            (mul_le_mul_of_nonneg_left hX1_le (Real.rpow_pos_of_pos hLpos _).le))
            (mul_le_mul_of_nonneg_left hX2_le (Real.rpow_pos_of_pos hLpos _).le)) (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpB T (bandTFinset_subset_Icc hN hμ0 hμ hK)]
    calc exp (-h * (τ - se)) * (√(π * (N : ℝ)) * ‖modeProjB hP hN T hrem_c‖)
        ≤ exp (-h * (τ - se)) * (C_blk * (A₂ * lv.Omega lamf se τ +
            lv.L ^ (-28 : ℝ) * (√(π * (N : ℝ)) * ‖fullGalToModeVec hP K r T (bandTFinset_subset_Icc hN hμ0 hμ hK) (U sτ)‖) +
            lv.L ^ (-22 : ℝ) * (√(2 * π * (N : ℝ)) * ‖wtdH1DCLM hP r (U sτ).1‖ +
              √(π * (N : ℝ)) * ‖fullGalToModeVec hP K r O (bandOposFinset_subset_Icc hK) (U sτ)‖ +
              √(π * (N : ℝ)) * ‖fullGalToModeVec hP K r H (bandHFinset_subset_Icc N K) (U sτ)‖))) :=
          mul_le_mul_of_nonneg_left hbT hexp_pos.le
      _ = C_blk * (exp (-h * (τ - se)) * (A₂ * lv.Omega lamf se τ) +
            lv.L ^ (-28 : ℝ) * (exp (-h * (τ - se)) * (√(π * (N : ℝ)) * ‖fullGalToModeVec hP K r T (bandTFinset_subset_Icc hN hμ0 hμ hK) (U sτ)‖)) +
            lv.L ^ (-22 : ℝ) * (exp (-h * (τ - se)) * (√(2 * π * (N : ℝ)) * ‖wtdH1DCLM hP r (U sτ).1‖ +
              √(π * (N : ℝ)) * ‖fullGalToModeVec hP K r O (bandOposFinset_subset_Icc hK) (U sτ)‖ +
              √(π * (N : ℝ)) * ‖fullGalToModeVec hP K r H (bandHFinset_subset_Icc N K) (U sτ)‖))) := by ring
      _ ≤ M_T_sc := by
          dsimp only [M_T_sc]
          exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hA2_le
            (mul_le_mul_of_nonneg_left hX1_le (Real.rpow_pos_of_pos hLpos _).le))
            (mul_le_mul_of_nonneg_left hX2_le (Real.rpow_pos_of_pos hLpos _).le)) (by linarith)
  · rw [hpB O (bandOposFinset_subset_Icc hK)]; exact hscale22 _ hbO
  · rw [hp0]
    have hsc := hscale22 _ hb0
    have h1 := mul_le_mul_of_nonneg_right hsc (exp_pos (h * (τ - se))).le
    have h2 : √(2 * π * (N : ℝ)) * ‖modeProj0 hP hN hrem_c‖ ≤ M_2_sc * exp (h * (τ - se)) := by
      calc √(2 * π * (N : ℝ)) * ‖modeProj0 hP hN hrem_c‖
          = (exp (-h * (τ - se)) * exp (h * (τ - se))) * (√(2 * π * (N : ℝ)) * ‖modeProj0 hP hN hrem_c‖) := by
            rw [hcancel, one_mul]
        _ = exp (-h * (τ - se)) * (√(2 * π * (N : ℝ)) * ‖modeProj0 hP hN hrem_c‖) * exp (h * (τ - se)) := by ring
        _ ≤ M_2_sc * exp (h * (τ - se)) := h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hsq2_pos]; linarith
  · refine ⟨modeProjB hP hN H hself_c, modeProjB hP hN H hext_c, ?_, hbHs hlamf, ?_⟩
    · rw [hpB H (bandHFinset_subset_Icc N K), modeProjB_congr hP hN H hrem_c (hself_c.add hext_c) hsplit_pt,
        modeProjB_add hP hN H hself_c hext_c]
    · have hsc := hscale22 _ hbHe
      have h1 := mul_le_mul_of_nonneg_right hsc (exp_pos (h * (τ - se))).le
      have h2 : √(π * (N : ℝ)) * ‖modeProjB hP hN H hext_c‖ ≤ M_2_sc * exp (h * (τ - se)) := by
        calc √(π * (N : ℝ)) * ‖modeProjB hP hN H hext_c‖
            = (exp (-h * (τ - se)) * exp (h * (τ - se))) * (√(π * (N : ℝ)) * ‖modeProjB hP hN H hext_c‖) := by
              rw [hcancel, one_mul]
          _ = exp (-h * (τ - se)) * (√(π * (N : ℝ)) * ‖modeProjB hP hN H hext_c‖) * exp (h * (τ - se)) := by ring
          _ ≤ M_2_sc * exp (h * (τ - se)) := h1
      rw [div_mul_eq_mul_div, le_div_iff₀ hsq_pos]; linarith

private lemma fullGal_UI_band_bounds {P : Profile} (hP : P.IsStrip) {N K r : ℕ}
    (hN : 1 ≤ N) (hr1 : 1 ≤ r) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ < 1 / 4) (hK : 3 * N / 2 ≤ K)
    (U_I : FullGalH P.lo P.hi K r) {A₁_w : ℝ} (hA1w : 0 ≤ A₁_w)
    (hUI_L2 : (∫ p, wtdFn P (fullGalSynth N K r U_I) p ^ 2 ∂(cylMeasure (N : ℝ) P)) ≤ A₁_w ^ 2) :
    let T := bandTFinset N μ
    let O := bandOposFinset N μ
    let H := bandHFinset N K
    √(2 * π * (N : ℝ)) * ‖wtdH1DCLM hP r U_I.1‖ ≤ A₁_w ∧
    √(π * (N : ℝ)) * ‖fullGalToModeVec hP K r T (bandTFinset_subset_Icc hN hμ0 hμ hK) U_I‖ ≤ A₁_w ∧
    √(π * (N : ℝ)) * ‖fullGalToModeVec hP K r O (bandOposFinset_subset_Icc hK) U_I‖ ≤ A₁_w ∧
    √(π * (N : ℝ)) * ‖fullGalToModeVec hP K r H (bandHFinset_subset_Icc N K) U_I‖ ≤ A₁_w := by
  intro T O H
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hpiN : 0 < π * (N : ℝ) := by positivity
  have hUI_decomp := cylL2_eq_band_sq_sum hP hN hr1 hμ0 hμ hK U_I
  have h0_nn : 0 ≤ (2 * π * (N : ℝ)) * ‖wtdH1DCLM hP r U_I.1‖ ^ 2 := by positivity
  have hT_nn : 0 ≤ (π * (N : ℝ)) * ‖fullGalToModeVec hP K r T (bandTFinset_subset_Icc hN hμ0 hμ hK) U_I‖ ^ 2 := by positivity
  have hO_nn : 0 ≤ (π * (N : ℝ)) * ‖fullGalToModeVec hP K r O (bandOposFinset_subset_Icc hK) U_I‖ ^ 2 := by positivity
  have hH_nn : 0 ≤ (π * (N : ℝ)) * ‖fullGalToModeVec hP K r H (bandHFinset_subset_Icc N K) U_I‖ ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (sq_le_sq₀ (by positivity) hA1w).1 ?_; rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
  · refine (sq_le_sq₀ (by positivity) hA1w).1 ?_; rw [mul_pow, Real.sq_sqrt hpiN.le]; linarith
  · refine (sq_le_sq₀ (by positivity) hA1w).1 ?_; rw [mul_pow, Real.sq_sqrt hpiN.le]; linarith
  · refine (sq_le_sq₀ (by positivity) hA1w).1 ?_; rw [mul_pow, Real.sq_sqrt hpiN.le]; linarith

private lemma mode_apriori_ranP_algebra {L C_blk C_tb C_low se S_lamf I T₁ T₂ M_T_sc M_2_sc vT vO r_ran : ℝ}
    (hL1 : 1 ≤ L) (hLpos : 0 < L) (hCblk1 : 1 ≤ C_blk) (hCtb_pos : 0 < C_tb)
    (hClow_ran : C_blk * (4 * C_tb + 7) ≤ C_low)
    (hI_nn : 0 ≤ I) (_hT₁_nn : 0 ≤ T₁) (hT₂_nn : 0 ≤ T₂) (hMTsc_nn : 0 ≤ M_T_sc) (hM2sc_nn : 0 ≤ M_2_sc)
    (hS_div_le : (-se) / (1 + S_lamf) ≤ 1)
    (hMTsc_eq : M_T_sc = C_blk * (I + L ^ (-28 : ℝ) * T₁ + L ^ (-22 : ℝ) * T₂))
    (hM2sc_eq : M_2_sc = C_blk * (I + L ^ (-22 : ℝ) * T₁ + L ^ (-22 : ℝ) * T₂))
    (hT_sum : T₁ + T₂ ≤ (4 * C_tb + 2) * L ^ (24.5 : ℝ) * I)
    (hrem1 : L ^ (-28 : ℝ) * T₁ ≤ I) (hrem2 : L ^ (-22 : ℝ) * T₂ ≤ I)
    (hsqrt_ran : r_ran ≤ vT + vO)
    (hT_bd : vT ≤ L ^ (24.5 : ℝ) / (1 + S_lamf) * -se * M_T_sc)
    (hO_bd : vO ≤ L ^ (18.5 : ℝ) / (1 + S_lamf) * -se * M_2_sc) :
    r_ran ≤ C_low * L ^ (24.5 : ℝ) * I := by
  have hL185_le_245 : L ^ (18.5 : ℝ) ≤ L ^ (24.5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hVlT : vT ≤ 3 * C_blk * L ^ (24.5 : ℝ) * I := by
    have hKB : L ^ (24.5 : ℝ) / (1 + S_lamf) * -se ≤ L ^ (24.5 : ℝ) := by
      calc _ = L ^ (24.5 : ℝ) * ((-se) / (1 + S_lamf)) := by ring
        _ ≤ L ^ (24.5 : ℝ) * 1 := mul_le_mul_of_nonneg_left hS_div_le (by positivity)
        _ = L ^ (24.5 : ℝ) := mul_one _
    have hMT3 : M_T_sc ≤ 3 * C_blk * I := by
      calc M_T_sc = C_blk * (I + L ^ (-28 : ℝ) * T₁ + L ^ (-22 : ℝ) * T₂) := hMTsc_eq
        _ ≤ C_blk * (I + I + I) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = 3 * C_blk * I := by ring
    calc vT ≤ L ^ (24.5 : ℝ) * M_T_sc := hT_bd.trans (mul_le_mul_of_nonneg_right hKB hMTsc_nn)
      _ ≤ L ^ (24.5 : ℝ) * (3 * C_blk * I) := mul_le_mul_of_nonneg_left hMT3 (by positivity)
      _ = 3 * C_blk * L ^ (24.5 : ℝ) * I := by ring
  have hVlO : vO ≤ C_blk * (4 * C_tb + 4) * L ^ (24.5 : ℝ) * I := by
    have hKB : L ^ (18.5 : ℝ) / (1 + S_lamf) * -se ≤ L ^ (18.5 : ℝ) := by
      calc _ = L ^ (18.5 : ℝ) * ((-se) / (1 + S_lamf)) := by ring
        _ ≤ L ^ (18.5 : ℝ) * 1 := mul_le_mul_of_nonneg_left hS_div_le (by positivity)
        _ = L ^ (18.5 : ℝ) := mul_one _
    have hT1_le : T₁ ≤ (4 * C_tb + 2) * L ^ (24.5 : ℝ) * I := by linarith
    have hexp21 : L ^ (18.5 : ℝ) * (L ^ (-22 : ℝ) * L ^ (24.5 : ℝ)) ≤ L ^ (24.5 : ℝ) := by
      rw [← mul_assoc, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hL18_T1 : L ^ (18.5 : ℝ) * (L ^ (-22 : ℝ) * T₁) ≤ (4 * C_tb + 2) * L ^ (24.5 : ℝ) * I := by
      calc _ ≤ L ^ (18.5 : ℝ) * (L ^ (-22 : ℝ) * ((4 * C_tb + 2) * L ^ (24.5 : ℝ) * I)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT1_le (Real.rpow_pos_of_pos hLpos _).le) (by positivity)
        _ = (4 * C_tb + 2) * (L ^ (18.5 : ℝ) * (L ^ (-22 : ℝ) * L ^ (24.5 : ℝ))) * I := by ring
        _ ≤ (4 * C_tb + 2) * L ^ (24.5 : ℝ) * I :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp21 (by positivity)) hI_nn
    have h18_I : L ^ (18.5 : ℝ) * (I + L ^ (-22 : ℝ) * T₂) ≤ L ^ (24.5 : ℝ) * (2 * I) :=
      mul_le_mul hL185_le_245 (by linarith) (by positivity) (by positivity)
    calc vO ≤ L ^ (18.5 : ℝ) * M_2_sc := hO_bd.trans (mul_le_mul_of_nonneg_right hKB hM2sc_nn)
      _ = C_blk * (L ^ (18.5 : ℝ) * (I + L ^ (-22 : ℝ) * T₂) + L ^ (18.5 : ℝ) * (L ^ (-22 : ℝ) * T₁)) := by
          rw [hM2sc_eq]; ring
      _ ≤ C_blk * (L ^ (24.5 : ℝ) * (2 * I) + (4 * C_tb + 2) * L ^ (24.5 : ℝ) * I) :=
          mul_le_mul_of_nonneg_left (add_le_add h18_I hL18_T1) (by linarith)
      _ = C_blk * (4 * C_tb + 4) * L ^ (24.5 : ℝ) * I := by ring
  calc r_ran ≤ 3 * C_blk * L ^ (24.5 : ℝ) * I + C_blk * (4 * C_tb + 4) * L ^ (24.5 : ℝ) * I := by linarith
    _ = C_blk * (4 * C_tb + 7) * L ^ (24.5 : ℝ) * I := by ring
    _ ≤ C_low * L ^ (24.5 : ℝ) * I :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hClow_ran (Real.rpow_pos_of_pos hLpos _).le) hI_nn

/-- **Band-level two-band weighted `L²` a priori bound (`sqg.tex` §10.2, `(e:terminallow)`):**
Holds at ANY smoothness order `r ≥ 2` and takes only band-projected mild ODEs in `L2E` (mode `0`)
and `ModeVec S.P B` (`B ⊆ Icc 1 K`), requiring NO `H^2_y` regularity of the forcing `rem_full`
(so it directly yields BOTH `galerkin_apriori_L2` at `r = m - 1, m` AND `isTerminalSol_unique` at
`r = 2` via `K → ∞`!). -/
theorem mode_apriori_L2_bands (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (m : ℕ) (hm : 8 ≤ m) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C_low L_low : ℝ, 1 ≤ C_low ∧ 2 ≤ L_low ∧
      ∀ {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {N K r : ℕ} {Ap : Finset ℕ} {rf : LateRefData} {ε : ℝ},
        L_low ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv →
        ∀ (hN : 1 ≤ N), 3 * N / 2 ≤ K → 2 ≤ r → ApStrict S lv lamf N Ap →
        0 ≤ ε → ε ≤ 1 / lv.L ^ 28 →
        rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ ε →
        ∀ (hse : lv.se lamf ≤ 0) (hlamf : 0 < lamf)
          (U : C(Icc (lv.se lamf) 0, FullGalH S.P.lo S.P.hi K r))
          (U_I U_lift : FullGalH S.P.lo S.P.hi K r) (α β : ℕ → ℝ)
          (F : ℝ → ℝ × ℝ → ℝ)
          (g₀ : ℝ → L2E S.P.lo S.P.hi)
          (g_B : ∀ (B : Finset ℕ), B ⊆ Finset.Icc 1 K → ℝ → ModeVec S.P B)
          {A₁_w A₂ M_H : ℝ}, 0 ≤ A₁_w → 0 ≤ A₂ → 0 ≤ M_H →
          (∫ p, wtdFn S.P (fullGalSynth N K r U_I) p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤ A₁_w ^ 2 →
          ProjEq S lamf N Ap (fullGalSynth N K r U_I) (fun _ => 0) (fun _ => 0) →
          (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → fullGalSynth N K r U_lift p = liftZ S lamf N Ap α β p) →
          (U_lift.1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ Ap → U_lift.2 n = 0) →
          ProjEq S lamf N Ap (fullGalSynth N K r (U ⟨0, right_mem_Icc.mpr hse⟩)) (fun _ => 0) (fun _ => 0) →
          (∀ s ∈ Icc (lv.se lamf) 0, ContinuousOn (F s) (univ ×ˢ S.P.E) ∧
            HmLe (N : ℝ) S.P 0 (wtdFn S.P (F s)) (A₂ * lv.Omega lamf (lv.se lamf) s)) →
          AEStronglyMeasurable g₀ (volume.restrict (Icc (lv.se lamf) 0)) →
          (∀ s : Icc (lv.se lamf) 0,
            wtdH1DCLM hS.strip r (U s).1 = wtdH1DCLM hS.strip r U_I.1 + ∫ τ in (lv.se lamf)..(s : ℝ), g₀ τ) →
          (∀ (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K),
            AEStronglyMeasurable (g_B B hB) (volume.restrict (Icc (lv.se lamf) 0)) ∧
            (∀ τ ∈ Icc (lv.se lamf) 0, ‖g_B B hB τ‖ ≤ M_H) ∧
            ∀ s : Icc (lv.se lamf) 0,
              fullGalToModeVec hS.strip K r B hB (U s) =
                (fullGalToModeVec hS.strip K r B hB U_I + fullGalToModeVec hS.strip K r B hB U_lift) +
                  ∫ τ in (lv.se lamf)..(s : ℝ),
                    (bandFlatOpCLM hS hN hlamf B hB
                      (fullGalToModeVec hS.strip K r B hB (U (Set.projIcc (lv.se lamf) 0 hse τ))) + g_B B hB τ)) →
          (∀ τ ∈ Icc (lv.se lamf) 0,
            let Uτ := U (Set.projIcc (lv.se lamf) 0 hse τ)
            let fτ := fullGalSynth N K r Uτ
            let rem_full : ℝ × ℝ → ℝ := fun p =>
              -(cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) p + rf.cr τ p) * dxFn fτ p +
                R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) fτ p + F τ p
            ∀ (hrem_c : ContinuousOn rem_full (univ ×ˢ S.P.E)),
              g₀ τ = modeProj0 hS.strip hN hrem_c ∧
              ∀ (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K),
                g_B B hB τ = modeProjB hS.strip hN B hrem_c) →
          (∀ s : Icc (lv.se lamf) 0,
            exp (-lv.h lamf * ((s : ℝ) - lv.se lamf)) *
              √(∫ p, wtdFn S.P (fullGalSynth N K r (U s)) p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤
              C_low * lv.L ^ (24.5 : ℝ) * (A₁_w + A₂)) ∧
          √(∫ p, ranP S lamf N Ap α β p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤
            C_low * lv.L ^ (24.5 : ℝ) * (A₁_w + A₂) := by
  have hP := hS.strip
  have hσ : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨C_blk, L_blk, hCblk1, hLblk2, hBlk⟩ := late_rem_band_bounds ϱ hS m hm C₀ hC₀
  obtain ⟨K_flat, L_fr, hKflat1, hLfr2, hFr⟩ := bandT_bandO_frozen_bounds hS
  obtain ⟨c₀, C₀_c, hc₀_pos, hC₀c_pos, hCoerc⟩ := bandCoercOpH_coercive hS
  obtain ⟨_, _, L_gap, _, _, hLgap1, hGap⟩ := Terminal.tuned_gap hS
  obtain ⟨C_tb, hCtb_eq⟩ : ∃ x : ℝ, x =
      max ((K_flat + 1) * C_blk + K_flat)
        (((K_flat + 1) * C_blk + K_flat) + (1 + (3 / (2 * S.lamC)) * C_blk) +
          (√(C₀_c / c₀) + (3 * C₀_c / (c₀ * S.lamC)) * C_blk)) := ⟨_, rfl⟩
  have hCtb_pos : 0 < C_tb := by
    rw [hCtb_eq]
    exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hCtb_T : (K_flat + 1) * C_blk + K_flat ≤ C_tb := by rw [hCtb_eq]; exact le_max_left _ _
  have hCtb_2 : ((K_flat + 1) * C_blk + K_flat) + (1 + (3 / (2 * S.lamC)) * C_blk) +
      (√(C₀_c / c₀) + (3 * C₀_c / (c₀ * S.lamC)) * C_blk) ≤ C_tb := by rw [hCtb_eq]; exact le_max_right _ _
  obtain ⟨L_tb, hLtb2, hTB⟩ := twoBand_apriori_with_rem C_tb hCtb_pos
  obtain ⟨C_low, hClow_eq⟩ : ∃ x : ℝ, x = max (4 * C_tb + 2) (C_blk * (4 * C_tb + 7)) := ⟨_, rfl⟩
  have hClow1 : 1 ≤ C_low := by
    rw [hClow_eq]; exact le_trans (by linarith) (le_max_left _ _)
  have hClow_sol : 4 * C_tb + 2 ≤ C_low := by rw [hClow_eq]; exact le_max_left _ _
  have hClow_ran : C_blk * (4 * C_tb + 7) ≤ C_low := by rw [hClow_eq]; exact le_max_right _ _
  obtain ⟨L_low, hLlow_eq⟩ : ∃ x : ℝ, x =
      max (max (max L_blk L_fr) (max L_tb L_gap)) (3 * C_blk / (c₀ * S.lamC) + 2) := ⟨_, rfl⟩
  have hLlow_blk : L_blk ≤ L_low := by
    rw [hLlow_eq]; exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hLlow_fr : L_fr ≤ L_low := by
    rw [hLlow_eq]; exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hLlow_tb : L_tb ≤ L_low := by
    rw [hLlow_eq]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hLlow_gap : L_gap ≤ L_low := by
    rw [hLlow_eq]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hLlow_γ : 3 * C_blk / (c₀ * S.lamC) + 2 ≤ L_low := by rw [hLlow_eq]; exact le_max_right _ _
  have hLlow2 : 2 ≤ L_low := hLblk2.trans hLlow_blk
  refine ⟨C_low, L_low, hClow1, hLlow2, ?_⟩
  intro lv lamf q Pv N K r Ap rf ε hL hLv hT hN hK hr hAp hε0 hε28 hOK hse hlamf U U_I U_lift α β F g₀ g_B
    A₁_w A₂ M_H hA1w hA2 hMH hUI_L2 hUI_proj0 hUlift_eq hUlift_supp hU0_proj0 hF_ok hg0_m hm0_eq hgB_ok hrem_proj
  have hL2 : 2 ≤ lv.L := hLlow2.trans hL
  have hL1 : 1 ≤ lv.L := by linarith
  have hLpos : 0 < lv.L := by linarith
  have hr1 : 1 ≤ r := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hpiN : 0 < π * (N : ℝ) := by positivity
  have hsq_pos : 0 < √(π * (N : ℝ)) := Real.sqrt_pos.2 hpiN
  have hsq2_pos : 0 < √(2 * π * (N : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hgap := hGap lv.L lamf q Pv (hLlow_gap.trans hL) hT
  have hlamf_ge23 : (2 / 3 : ℝ) * S.lamC ≤ lamf := by linarith [hgap.2.2.1]
  have hfr := hFr lv lamf q Pv N (hLlow_fr.trans hL) hLv hT hN
  obtain ⟨_, hh_pos, hse_lt, hμ0, hμ, hFT, hBT, hFO, hBO⟩ := hfr
  let se := lv.se lamf
  let h := lv.h lamf
  let μ := (lv.L ^ 12)⁻¹
  let T := bandTFinset N μ
  let O := bandOposFinset N μ
  let H := bandHFinset N K
  have hT_sub := bandTFinset_subset_Icc (μ := μ) hN hμ0 hμ hK
  have hO_sub := bandOposFinset_subset_Icc (μ := μ) hK
  have hH_sub := bandHFinset_subset_Icc N K
  have hS_pos : 0 < lv.S lamf := by
    have : -lv.se lamf = lv.S lamf := by unfold Level.se; ring
    linarith [hse_lt]
  have h1S_pos : 0 < 1 + lv.S lamf := by linarith
  have hS_div_le : (-se) / (1 + lv.S lamf) ≤ 1 := by
    have hneg : -se = lv.S lamf := by dsimp only [se]; unfold Level.se; ring
    rw [hneg, div_le_one h1S_pos]; linarith
  have h1_div_le : (1 : ℝ) / (1 + lv.S lamf) ≤ 1 := by rw [div_le_one h1S_pos]; linarith
  have hinv_h : 1 / h ≤ (3 / (2 * S.lamC)) * lv.L ^ (18.5 : ℝ) := by
    have hh_eq : h = lamf / lv.L ^ 12 := rfl
    have hL12_le : lv.L ^ (12 : ℕ) ≤ lv.L ^ (18.5 : ℝ) := by
      rw [← Real.rpow_natCast lv.L 12]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hinv_lam : 1 / lamf ≤ 3 / (2 * S.lamC) := by
      rw [div_le_div_iff₀ hlamf (by positivity)]; linarith
    calc 1 / h = (1 / lamf) * lv.L ^ (12 : ℕ) := by rw [hh_eq]; field_simp [hlamf.ne']
      _ ≤ (3 / (2 * S.lamC)) * lv.L ^ (18.5 : ℝ) :=
            mul_le_mul hinv_lam hL12_le (pow_pos hLpos 12).le (by positivity)
  have hL185_ge1 : 1 ≤ lv.L ^ (18.5 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hL245_ge1 : 1 ≤ lv.L ^ (24.5 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hL185_le_245 : lv.L ^ (18.5 : ℝ) ≤ lv.L ^ (24.5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  -- Weighted norm functions on `Icc se 0` and their compact maxima `T₁, T₂`:
  let x₁ : Icc se 0 → ℝ := fun s =>
    exp (-h * ((s : ℝ) - se)) * (√(π * (N : ℝ)) * ‖fullGalToModeVec hP K r T hT_sub (U s)‖)
  let x₀ : Icc se 0 → ℝ := fun s =>
    exp (-h * ((s : ℝ) - se)) * (√(2 * π * (N : ℝ)) * ‖wtdH1DCLM hP r (U s).1‖)
  let x_O : Icc se 0 → ℝ := fun s =>
    exp (-h * ((s : ℝ) - se)) * (√(π * (N : ℝ)) * ‖fullGalToModeVec hP K r O hO_sub (U s)‖)
  let x_H : Icc se 0 → ℝ := fun s =>
    exp (-h * ((s : ℝ) - se)) * (√(π * (N : ℝ)) * ‖fullGalToModeVec hP K r H hH_sub (U s)‖)
  have hx₁_c : Continuous x₁ :=
    (continuous_exp.comp (continuous_const.mul (continuous_subtypeVal.sub continuous_const))).mul
      (continuous_const.mul ((fullGalToModeVec hP K r T hT_sub).continuous.comp U.continuous).norm)
  have hx₀_c : Continuous x₀ :=
    (continuous_exp.comp (continuous_const.mul (continuous_subtypeVal.sub continuous_const))).mul
      (continuous_const.mul ((wtdH1DCLM hP r).continuous.comp (continuous_fst.comp U.continuous)).norm)
  have hxO_c : Continuous x_O :=
    (continuous_exp.comp (continuous_const.mul (continuous_subtypeVal.sub continuous_const))).mul
      (continuous_const.mul ((fullGalToModeVec hP K r O hO_sub).continuous.comp U.continuous).norm)
  have hxH_c : Continuous x_H :=
    (continuous_exp.comp (continuous_const.mul (continuous_subtypeVal.sub continuous_const))).mul
      (continuous_const.mul ((fullGalToModeVec hP K r H hH_sub).continuous.comp U.continuous).norm)
  have hne_J : (univ : Set (Icc se 0)).Nonempty := ⟨⟨se, left_mem_Icc.mpr hse⟩, trivial⟩
  have hcomp_J : IsCompact (univ : Set (Icc se 0)) := isCompact_univ
  obtain ⟨s₁, _, hs₁_max⟩ := hcomp_J.exists_isMaxOn hne_J hx₁_c.continuousOn
  obtain ⟨s₂, _, hs₂_max⟩ := hcomp_J.exists_isMaxOn hne_J ((hx₀_c.add hxO_c).add hxH_c).continuousOn
  obtain ⟨T₁, hT₁_eq⟩ : ∃ x : ℝ, x = x₁ s₁ := ⟨_, rfl⟩
  obtain ⟨T₂, hT₂_eq⟩ : ∃ x : ℝ, x = x₀ s₂ + x_O s₂ + x_H s₂ := ⟨_, rfl⟩
  have hT₁_nn : 0 ≤ T₁ := by rw [hT₁_eq]; dsimp only [x₁]; positivity
  have hT₂_nn : 0 ≤ T₂ := by rw [hT₂_eq]; dsimp only [x₀, x_O, x_H]; positivity
  have hT₁_ge : ∀ s : Icc se 0, x₁ s ≤ T₁ := fun s => by rw [hT₁_eq]; exact hs₁_max trivial
  have hT₂_ge : ∀ s : Icc se 0, x₀ s + x_O s + x_H s ≤ T₂ := fun s => by rw [hT₂_eq]; exact hs₂_max trivial
  obtain ⟨I, hI_eq⟩ : ∃ x : ℝ, x = A₁_w + A₂ := ⟨_, rfl⟩
  have hI_nn : 0 ≤ I := by rw [hI_eq]; exact add_nonneg hA1w hA2
  obtain ⟨hUI_0_le, hUI_T_le, hUI_O_le, hUI_H_le⟩ :=
    fullGal_UI_band_bounds hP hN hr1 hμ0 hμ hK U_I hA1w hUI_L2
  -- Pointwise-in-`τ` 9-block coupling via `mode_apriori_blk_pt`:
  obtain ⟨M_T_sc, hMTsc_eq⟩ : ∃ x : ℝ, x = C_blk * (I + lv.L ^ (-28 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂) := ⟨_, rfl⟩
  obtain ⟨M_2_sc, hM2sc_eq⟩ : ∃ x : ℝ, x = C_blk * (I + lv.L ^ (-22 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂) := ⟨_, rfl⟩
  have hMTsc_nn : 0 ≤ M_T_sc := by rw [hMTsc_eq]; positivity
  have hM2sc_nn : 0 ≤ M_2_sc := by rw [hM2sc_eq]; positivity
  have hblk_pt0 := mode_apriori_blk_pt ϱ hS hN hK hLpos hlamf hse hμ0 hμ hCblk1 hA1w hA2 U F g₀ g_B hT₁_ge hT₂_ge
    (fun τ hτ => hBlk (hLlow_blk.trans hL) hLv hT hN hK hr hε0 hε28 hOK hτ (U (Set.projIcc se 0 hse τ))
      (mul_nonneg hA2 (exp_pos _).le) (hF_ok τ hτ).1 (hF_ok τ hτ).2 hμ0 hμ)
    hrem_proj
  have hblk_pt : ∀ τ ∈ Icc se 0,
      exp (-h * (τ - se)) * (√(π * (N : ℝ)) * ‖g_B T hT_sub τ‖) ≤ M_T_sc ∧
      exp (-h * (τ - se)) * (√(π * (N : ℝ)) * ‖g_B O hO_sub τ‖) ≤ M_2_sc ∧
      ‖g₀ τ‖ ≤ (M_2_sc / √(2 * π * (N : ℝ))) * exp (h * (τ - se)) ∧
      ∃ Gs Ge : ModeVec S.P H,
        g_B H hH_sub τ = Gs + Ge ∧
        |⟪Gs, bandCoercOpH hS (K := K) hN hlamf
          (fullGalToModeVec hP K r H hH_sub (U (Set.projIcc se 0 hse τ)))⟫| ≤
          (C_blk * lv.L ^ (-22 : ℝ)) * ‖fullGalToModeVec hP K r H hH_sub (U (Set.projIcc se 0 hse τ))‖ ^ 2 ∧
        ‖Ge‖ ≤ (M_2_sc / √(π * (N : ℝ))) * exp (h * (τ - se)) := fun τ hτ => by
    rw [hMTsc_eq, hM2sc_eq, hI_eq]; exact hblk_pt0 τ hτ
  -- **Band `T` bound** (`band_weighted_L2_from_mild`):
  have hT_res := band_weighted_L2_from_mild hS hN hr1 hlamf hT_sub hAp hse hh_pos.le
    (div_nonneg (mul_nonneg (by linarith) (Real.rpow_pos_of_pos hLpos _).le) h1S_pos.le)
    (div_nonneg (Real.rpow_pos_of_pos hLpos _).le h1S_pos.le) hMTsc_nn
    U U_I U_lift α β (g_B T hT_sub) (hgB_ok T hT_sub).1 (hgB_ok T hT_sub).2.2 hUI_proj0 hU0_proj0 hUlift_eq
    (fun τ hτ => (hblk_pt τ hτ).1) hFT hBT
  have hT₁_ineq : T₁ ≤ C_tb * lv.L ^ (24.5 : ℝ) * (I + lv.L ^ (-28 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂) := by
    have h1 := hT_res.1 s₁
    have hKF_le : K_flat * lv.L ^ (24.5 : ℝ) / (1 + lv.S lamf) ≤ K_flat * lv.L ^ (24.5 : ℝ) :=
      div_le_self (by positivity) (by linarith)
    have hKB_sum : (K_flat * lv.L ^ (24.5 : ℝ) / (1 + lv.S lamf) + lv.L ^ (24.5 : ℝ) / (1 + lv.S lamf)) * -se ≤
        (K_flat + 1) * lv.L ^ (24.5 : ℝ) := by
      calc _ = ((K_flat + 1) * lv.L ^ (24.5 : ℝ)) * ((-se) / (1 + lv.S lamf)) := by ring
        _ ≤ ((K_flat + 1) * lv.L ^ (24.5 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hS_div_le (by positivity)
        _ = (K_flat + 1) * lv.L ^ (24.5 : ℝ) := mul_one _
    have hA1_le : √(π * (N : ℝ)) * ‖fullGalToModeVec hP K r T hT_sub U_I‖ ≤
        I + lv.L ^ (-28 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂ := by
      have : 0 ≤ lv.L ^ (-28 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂ := by positivity
      rw [hI_eq]; linarith [hUI_T_le]
    calc T₁ = x₁ s₁ := hT₁_eq
      _ ≤ K_flat * lv.L ^ (24.5 : ℝ) / (1 + lv.S lamf) * (√(π * (N : ℝ)) * ‖fullGalToModeVec hP K r T hT_sub U_I‖) +
            (K_flat * lv.L ^ (24.5 : ℝ) / (1 + lv.S lamf) + lv.L ^ (24.5 : ℝ) / (1 + lv.S lamf)) * -se * M_T_sc := h1
      _ ≤ (K_flat * lv.L ^ (24.5 : ℝ)) * (I + lv.L ^ (-28 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂) +
            ((K_flat + 1) * lv.L ^ (24.5 : ℝ)) * M_T_sc :=
          add_le_add (mul_le_mul hKF_le hA1_le (by positivity) (by positivity))
            (mul_le_mul_of_nonneg_right hKB_sum hMTsc_nn)
      _ = ((K_flat + 1) * C_blk + K_flat) * lv.L ^ (24.5 : ℝ) * (I + lv.L ^ (-28 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂) := by
          rw [hMTsc_eq]; ring
      _ ≤ C_tb * lv.L ^ (24.5 : ℝ) * (I + lv.L ^ (-28 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCtb_T (Real.rpow_pos_of_pos hLpos _).le) (by positivity)
  -- **Band `Opos` bound** (`O ⊆ bandOFinset N μ`):
  have hO_res := band_weighted_L2_from_mild hS hN hr1 hlamf hO_sub hAp hse hh_pos.le
    (div_nonneg (mul_nonneg (by linarith) (Real.rpow_pos_of_pos hLpos _).le) h1S_pos.le)
    (div_nonneg (Real.rpow_pos_of_pos hLpos _).le h1S_pos.le) hM2sc_nn
    U U_I U_lift α β (g_B O hO_sub) (hgB_ok O hO_sub).1 (hgB_ok O hO_sub).2.2 hUI_proj0 hU0_proj0 hUlift_eq
    (fun τ hτ => (hblk_pt τ hτ).2.1)
    (fun n hn => hFO n (Finset.erase_subset 0 _ hn))
    (fun n hn => hBO n (Finset.erase_subset 0 _ hn))
  have hxO_s2 : x_O s₂ ≤ ((K_flat + 1) * C_blk + K_flat) * lv.L ^ (18.5 : ℝ) *
      (I + lv.L ^ (-22 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂) := by
    have h1 := hO_res.1 s₂
    have hKF_le : K_flat * lv.L ^ (18.5 : ℝ) / (1 + lv.S lamf) ≤ K_flat * lv.L ^ (18.5 : ℝ) :=
      div_le_self (by positivity) (by linarith)
    have hKB_sum : (K_flat * lv.L ^ (18.5 : ℝ) / (1 + lv.S lamf) + lv.L ^ (18.5 : ℝ) / (1 + lv.S lamf)) * -se ≤
        (K_flat + 1) * lv.L ^ (18.5 : ℝ) := by
      calc _ = ((K_flat + 1) * lv.L ^ (18.5 : ℝ)) * ((-se) / (1 + lv.S lamf)) := by ring
        _ ≤ ((K_flat + 1) * lv.L ^ (18.5 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hS_div_le (by positivity)
        _ = (K_flat + 1) * lv.L ^ (18.5 : ℝ) := mul_one _
    have hA1_le : √(π * (N : ℝ)) * ‖fullGalToModeVec hP K r O hO_sub U_I‖ ≤
        I + lv.L ^ (-22 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂ := by
      have : 0 ≤ lv.L ^ (-22 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂ := by positivity
      rw [hI_eq]; linarith [hUI_O_le]
    calc x_O s₂ ≤ K_flat * lv.L ^ (18.5 : ℝ) / (1 + lv.S lamf) * (√(π * (N : ℝ)) * ‖fullGalToModeVec hP K r O hO_sub U_I‖) +
            (K_flat * lv.L ^ (18.5 : ℝ) / (1 + lv.S lamf) + lv.L ^ (18.5 : ℝ) / (1 + lv.S lamf)) * -se * M_2_sc := h1
      _ ≤ (K_flat * lv.L ^ (18.5 : ℝ)) * (I + lv.L ^ (-22 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂) +
            ((K_flat + 1) * lv.L ^ (18.5 : ℝ)) * M_2_sc :=
          add_le_add (mul_le_mul hKF_le hA1_le (by positivity) (by positivity))
            (mul_le_mul_of_nonneg_right hKB_sum hM2sc_nn)
      _ = ((K_flat + 1) * C_blk + K_flat) * lv.L ^ (18.5 : ℝ) * (I + lv.L ^ (-22 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂) := by
          rw [hM2sc_eq]; ring
  -- **Mode `0` bound** (`mode0_weighted_L2_bound`):
  have hx0_s2 : x₀ s₂ ≤ (1 + (3 / (2 * S.lamC)) * C_blk) * lv.L ^ (18.5 : ℝ) *
      (I + lv.L ^ (-22 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂) := by
    let w₀ : C(Icc se 0, L2E S.P.lo S.P.hi) :=
      ⟨fun s => wtdH1DCLM hP r (U s).1, (wtdH1DCLM hP r).continuous.comp (continuous_fst.comp U.continuous)⟩
    have h0_bd := mode0_weighted_L2_bound hh_pos hse (div_nonneg hM2sc_nn hsq2_pos.le) w₀
      g₀ hg0_m (fun τ hτ => (hblk_pt τ hτ).2.2.1) (fun s => by
        change wtdH1DCLM hP r (U s).1 = wtdH1DCLM hP r (U ⟨se, left_mem_Icc.mpr hse⟩).1 + ∫ τ in se..(s : ℝ), g₀ τ
        rw [hm0_eq ⟨se, left_mem_Icc.mpr hse⟩, intervalIntegral.integral_same, add_zero]; exact hm0_eq s) s₂
    have hw0_se : w₀ ⟨se, left_mem_Icc.mpr hse⟩ = wtdH1DCLM hP r U_I.1 := by
      change wtdH1DCLM hP r (U ⟨se, left_mem_Icc.mpr hse⟩).1 = _
      rw [hm0_eq ⟨se, left_mem_Icc.mpr hse⟩, intervalIntegral.integral_same, add_zero]
    rw [hw0_se] at h0_bd
    have hmul := mul_le_mul_of_nonneg_left h0_bd hsq2_pos.le
    have hsimp : √(2 * π * (N : ℝ)) * (1 / h * (M_2_sc / √(2 * π * (N : ℝ)))) = (1 / h) * M_2_sc := by
      field_simp [hsq2_pos.ne']
    have hx0_1 : x₀ s₂ ≤ √(2 * π * (N : ℝ)) * ‖wtdH1DCLM hP r U_I.1‖ + (1 / h) * M_2_sc := by
      have hord : x₀ s₂ = √(2 * π * (N : ℝ)) * (exp (-h * ((s₂ : ℝ) - se)) * ‖w₀ s₂‖) := by
        change exp (-h * ((s₂ : ℝ) - se)) * (√(2 * π * (N : ℝ)) * ‖w₀ s₂‖) = _; ring
      calc x₀ s₂ = √(2 * π * (N : ℝ)) * (exp (-h * ((s₂ : ℝ) - se)) * ‖w₀ s₂‖) := hord
        _ ≤ √(2 * π * (N : ℝ)) * (‖wtdH1DCLM hP r U_I.1‖ + 1 / h * (M_2_sc / √(2 * π * (N : ℝ)))) := hmul
        _ = √(2 * π * (N : ℝ)) * ‖wtdH1DCLM hP r U_I.1‖ +
            √(2 * π * (N : ℝ)) * (1 / h * (M_2_sc / √(2 * π * (N : ℝ)))) := mul_add _ _ _
        _ = √(2 * π * (N : ℝ)) * ‖wtdH1DCLM hP r U_I.1‖ + (1 / h) * M_2_sc := by rw [hsimp]
    have hA1_le : √(2 * π * (N : ℝ)) * ‖wtdH1DCLM hP r U_I.1‖ ≤
        lv.L ^ (18.5 : ℝ) * (I + lv.L ^ (-22 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂) := by
      have h1 : √(2 * π * (N : ℝ)) * ‖wtdH1DCLM hP r U_I.1‖ ≤ I + lv.L ^ (-22 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂ := by
        have : 0 ≤ lv.L ^ (-22 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂ := by positivity
        rw [hI_eq]; linarith [hUI_0_le]
      exact h1.trans (le_mul_of_one_le_left (by positivity) hL185_ge1)
    have hM2_le : (1 / h) * M_2_sc ≤ ((3 / (2 * S.lamC)) * lv.L ^ (18.5 : ℝ)) * M_2_sc :=
      mul_le_mul_of_nonneg_right hinv_h hM2sc_nn
    calc x₀ s₂ ≤ lv.L ^ (18.5 : ℝ) * (I + lv.L ^ (-22 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂) +
            ((3 / (2 * S.lamC)) * lv.L ^ (18.5 : ℝ)) * M_2_sc := by linarith
      _ = (1 + (3 / (2 * S.lamC)) * C_blk) * lv.L ^ (18.5 : ℝ) *
            (I + lv.L ^ (-22 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂) := by rw [hM2sc_eq]; ring
  -- **Band `H` bound** (`mode_apriori_bandH`):
  have hxH_s2 : x_H s₂ ≤ (√(C₀_c / c₀) + (3 * C₀_c / (c₀ * S.lamC)) * C_blk) * lv.L ^ (18.5 : ℝ) *
      (I + lv.L ^ (-22 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂) := by
    have hLγ_le : 3 * C_blk / (c₀ * S.lamC) ≤ lv.L :=
      le_trans (by linarith : 3 * C_blk / (c₀ * S.lamC) ≤ 3 * C_blk / (c₀ * S.lamC) + 2) (hLlow_γ.trans hL)
    have hxH_1 := mode_apriori_bandH hS hN hK hL2 hlamf hlamf_ge23 hgap.2.2.2 hAp hse hh_pos
      hc₀_pos hC₀c_pos (C_blk := C_blk) (M_2_sc := M_2_sc) (zero_le_one.trans hCblk1) hM2sc_nn hMH hLγ_le
      (hCoerc hN hlamf hgap.2.2.2) U U_I U_lift (g_B H hH_sub) hUlift_supp
      (hgB_ok H hH_sub).1 (hgB_ok H hH_sub).2.1 (hgB_ok H hH_sub).2.2
      (fun τ hτ => (hblk_pt τ hτ).2.2.2) s₂
    have hA1_le : √(π * (N : ℝ)) * ‖fullGalToModeVec hP K r H hH_sub U_I‖ ≤
        lv.L ^ (18.5 : ℝ) * (I + lv.L ^ (-22 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂) := by
      have h1 : √(π * (N : ℝ)) * ‖fullGalToModeVec hP K r H hH_sub U_I‖ ≤ I + lv.L ^ (-22 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂ := by
        have : 0 ≤ lv.L ^ (-22 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂ := by positivity
        rw [hI_eq]; linarith [hUI_H_le]
      exact h1.trans (le_mul_of_one_le_left (by positivity) hL185_ge1)
    have hcoef2 : (2 * C₀_c / c₀) * (1 / h) ≤ (3 * C₀_c / (c₀ * S.lamC)) * lv.L ^ (18.5 : ℝ) := by
      calc (2 * C₀_c / c₀) * (1 / h)
          ≤ (2 * C₀_c / c₀) * ((3 / (2 * S.lamC)) * lv.L ^ (18.5 : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv_h (by positivity)
        _ = (3 * C₀_c / (c₀ * S.lamC)) * lv.L ^ (18.5 : ℝ) := by ring
    calc x_H s₂ ≤ √(C₀_c / c₀) * (lv.L ^ (18.5 : ℝ) * (I + lv.L ^ (-22 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂)) +
            ((3 * C₀_c / (c₀ * S.lamC)) * lv.L ^ (18.5 : ℝ)) * M_2_sc :=
          hxH_1.trans (add_le_add (mul_le_mul_of_nonneg_left hA1_le (Real.sqrt_nonneg _))
            (mul_le_mul_of_nonneg_right hcoef2 hM2sc_nn))
      _ = (√(C₀_c / c₀) + (3 * C₀_c / (c₀ * S.lamC)) * C_blk) * lv.L ^ (18.5 : ℝ) *
            (I + lv.L ^ (-22 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂) := by rw [hM2sc_eq]; ring
  -- **Combine `T₂ = x₀ s₂ + x_O s₂ + x_H s₂` and apply `twoBand_apriori_with_rem`!**
  have hT₂_ineq : T₂ ≤ C_tb * lv.L ^ (18.5 : ℝ) * (I + lv.L ^ (-22 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂) := by
    calc T₂ = x₀ s₂ + x_O s₂ + x_H s₂ := hT₂_eq
      _ ≤ (((K_flat + 1) * C_blk + K_flat) + (1 + (3 / (2 * S.lamC)) * C_blk) +
            (√(C₀_c / c₀) + (3 * C₀_c / (c₀ * S.lamC)) * C_blk)) * lv.L ^ (18.5 : ℝ) *
            (I + lv.L ^ (-22 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂) := by linarith [hx0_s2, hxO_s2, hxH_s2]
      _ ≤ C_tb * lv.L ^ (18.5 : ℝ) * (I + lv.L ^ (-22 : ℝ) * T₁ + lv.L ^ (-22 : ℝ) * T₂) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCtb_2 (Real.rpow_pos_of_pos hLpos _).le) (by positivity)
  obtain ⟨hT_sum, hrem1, hrem2⟩ := hTB lv.L T₁ T₂ I (hLlow_tb.trans hL) hT₁_nn hT₂_nn hI_nn hT₁_ineq hT₂_ineq
  constructor
  · -- **(1) Uniform weighted `L²` bound on `wtdFn (fullGalSynth (U s))`:**
    intro s
    have hL2_sq := (fullGal_band_L2_sq_bounds hP hN hr1 hμ0 hμ hK (U s)).2.2.1
    have hsqrt_le : √(∫ p, wtdFn S.P (fullGalSynth N K r (U s)) p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤
        √(π * (N : ℝ)) * ‖fullGalToModeVec hP K r T hT_sub (U s)‖ +
        (√(2 * π * (N : ℝ)) * ‖wtdH1DCLM hP r (U s).1‖ +
          √(π * (N : ℝ)) * ‖fullGalToModeVec hP K r O hO_sub (U s)‖ +
          √(π * (N : ℝ)) * ‖fullGalToModeVec hP K r H hH_sub (U s)‖) := by
      refine (Real.sqrt_le_iff.2 ⟨by positivity, hL2_sq⟩)
    calc exp (-h * ((s : ℝ) - se)) * √(∫ p, wtdFn S.P (fullGalSynth N K r (U s)) p ^ 2 ∂(cylMeasure (N : ℝ) S.P))
        ≤ x₁ s + (x₀ s + x_O s + x_H s) := by
          have h1 := mul_le_mul_of_nonneg_left hsqrt_le (exp_pos (-h * ((s : ℝ) - se))).le
          dsimp only [x₁, x₀, x_O, x_H]; linarith
      _ ≤ T₁ + T₂ := add_le_add (hT₁_ge s) (hT₂_ge s)
      _ ≤ (4 * C_tb + 2) * lv.L ^ (24.5 : ℝ) * I := hT_sum
      _ ≤ C_low * lv.L ^ (24.5 : ℝ) * (A₁_w + A₂) := by
          rw [← hI_eq]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hClow_sol (Real.rpow_pos_of_pos hLpos _).le) hI_nn
  · -- **(2) Uniform `L²` bound on `ranP S lamf N Ap α β`:**
    have hran := (ranP_L2_sq_and_hmLe0 hS hN hr1 hlamf hLpos hlamf_ge23 hμ0 hμ hK hAp α β U_lift hUlift_eq hUlift_supp).1
    have hsqrt_ran : √(∫ p, ranP S lamf N Ap α β p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤
        √(π * (N : ℝ)) * ‖fullGalToModeVec hP K r T hT_sub U_lift‖ +
        √(π * (N : ℝ)) * ‖fullGalToModeVec hP K r O hO_sub U_lift‖ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [hran]
      have h1 : (√(π * (N : ℝ)) * ‖fullGalToModeVec hP K r T hT_sub U_lift‖) ^ 2 =
          (π * (N : ℝ)) * ‖fullGalToModeVec hP K r T hT_sub U_lift‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hpiN.le]
      have h2 : (√(π * (N : ℝ)) * ‖fullGalToModeVec hP K r O hO_sub U_lift‖) ^ 2 =
          (π * (N : ℝ)) * ‖fullGalToModeVec hP K r O hO_sub U_lift‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hpiN.le]
      have hprod_nn : 0 ≤ (√(π * (N : ℝ)) * ‖fullGalToModeVec hP K r T hT_sub U_lift‖) *
          (√(π * (N : ℝ)) * ‖fullGalToModeVec hP K r O hO_sub U_lift‖) := by positivity
      calc (π * (N : ℝ)) * (‖fullGalToModeVec hP K r T hT_sub U_lift‖ ^ 2 +
              ‖fullGalToModeVec hP K r O hO_sub U_lift‖ ^ 2)
          = (√(π * (N : ℝ)) * ‖fullGalToModeVec hP K r T hT_sub U_lift‖) ^ 2 +
            (√(π * (N : ℝ)) * ‖fullGalToModeVec hP K r O hO_sub U_lift‖) ^ 2 := by rw [h1, h2]; ring
        _ ≤ (√(π * (N : ℝ)) * ‖fullGalToModeVec hP K r T hT_sub U_lift‖ +
            √(π * (N : ℝ)) * ‖fullGalToModeVec hP K r O hO_sub U_lift‖) ^ 2 := by
            rw [add_sq]; linarith [hprod_nn]
    rw [← hI_eq]
    exact mode_apriori_ranP_algebra hL1 hLpos hCblk1 hCtb_pos hClow_ran hI_nn hT₁_nn hT₂_nn
      hMTsc_nn hM2sc_nn hS_div_le hMTsc_eq hM2sc_eq hT_sum hrem1 hrem2 hsqrt_ran hT_res.2 hO_res.2

/-- **Master two-band weighted `L²` a priori bound (`sqg.tex` §10.2, `(e:terminallow)`):**
Given any `FullGalH` mild solution `U`, projects to `mode_apriori_L2_bands`! -/
theorem mode_apriori_L2 (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (m : ℕ) (hm : 8 ≤ m) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C_low L_low : ℝ, 1 ≤ C_low ∧ 2 ≤ L_low ∧
      ∀ {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {N K r : ℕ} {Ap : Finset ℕ} {rf : LateRefData} {ε : ℝ},
        L_low ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv →
        ∀ (hN : 1 ≤ N), 3 * N / 2 ≤ K → 2 ≤ r → ApStrict S lv lamf N Ap →
        0 ≤ ε → ε ≤ 1 / lv.L ^ 28 →
        rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ ε →
        ∀ (hse : lv.se lamf ≤ 0) (hlamf : 0 < lamf)
          (U : C(Icc (lv.se lamf) 0, FullGalH S.P.lo S.P.hi K r))
          (U_I U_lift : FullGalH S.P.lo S.P.hi K r) (α β : ℕ → ℝ)
          (F : ℝ → ℝ × ℝ → ℝ) (rem_gal : ℝ → FullGalH S.P.lo S.P.hi K r)
          {A₁_w A₂ M_rhs : ℝ}, 0 ≤ A₁_w → 0 ≤ A₂ → 0 ≤ M_rhs →
          (∫ p, wtdFn S.P (fullGalSynth N K r U_I) p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤ A₁_w ^ 2 →
          ProjEq S lamf N Ap (fullGalSynth N K r U_I) (fun _ => 0) (fun _ => 0) →
          (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → fullGalSynth N K r U_lift p = liftZ S lamf N Ap α β p) →
          (U_lift.1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ Ap → U_lift.2 n = 0) →
          ProjEq S lamf N Ap (fullGalSynth N K r (U ⟨0, right_mem_Icc.mpr hse⟩)) (fun _ => 0) (fun _ => 0) →
          (∀ s ∈ Icc (lv.se lamf) 0, ContinuousOn (F s) (univ ×ˢ S.P.E) ∧
            HmLe (N : ℝ) S.P 0 (wtdFn S.P (F s)) (A₂ * lv.Omega lamf (lv.se lamf) s)) →
          AEStronglyMeasurable rem_gal (volume.restrict (Icc (lv.se lamf) 0)) →
          (∀ τ ∈ Icc (lv.se lamf) 0, ‖rem_gal τ‖ ≤ M_rhs) →
          (∀ s : Icc (lv.se lamf) 0, U s = (U_I + U_lift) + ∫ τ in (lv.se lamf)..(s : ℝ),
            (fullGalFlatOp hS N K r hN hlamf 0 (U (Set.projIcc (lv.se lamf) 0 hse τ)) + rem_gal τ)) →
          (∀ τ ∈ Icc (lv.se lamf) 0,
            let Uτ := U (Set.projIcc (lv.se lamf) 0 hse τ)
            let fτ := fullGalSynth N K r Uτ
            let rem_full : ℝ × ℝ → ℝ := fun p =>
              -(cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) p + rf.cr τ p) * dxFn fτ p +
                R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) fτ p + F τ p
            ∀ (hrem_c : ContinuousOn rem_full (univ ×ˢ S.P.E)),
              wtdH1DCLM hS.strip r (rem_gal τ).1 = modeProj0 hS.strip hN hrem_c ∧
              ∀ (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K),
                fullGalToModeVec hS.strip K r B hB (rem_gal τ) = modeProjB hS.strip hN B hrem_c) →
          (∀ s : Icc (lv.se lamf) 0,
            exp (-lv.h lamf * ((s : ℝ) - lv.se lamf)) *
              √(∫ p, wtdFn S.P (fullGalSynth N K r (U s)) p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤
              C_low * lv.L ^ (24.5 : ℝ) * (A₁_w + A₂)) ∧
          √(∫ p, ranP S lamf N Ap α β p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤
            C_low * lv.L ^ (24.5 : ℝ) * (A₁_w + A₂) := by
  obtain ⟨C_low, L_low, hClow1, hLlow2, hBands⟩ := mode_apriori_L2_bands ϱ hS m hm C₀ hC₀
  refine ⟨C_low, L_low, hClow1, hLlow2, ?_⟩
  intro lv lamf q Pv N K r Ap rf ε hL hLv hT hN hK hr hAp hε0 hε28 hOK hse hlamf U U_I U_lift α β F rem_gal
    A₁_w A₂ M_rhs hA1w hA2 hMrhs hUI_L2 hUI_proj0 hUlift_eq hUlift_supp hU0_proj0 hF_ok hrem_m hrem_bd hmild hrem_proj
  have hP := hS.strip
  let se := lv.se lamf
  let rhs : ℝ → FullGalH S.P.lo S.P.hi K r := fun τ =>
    fullGalFlatOp hS N K r hN hlamf 0 (U (Set.projIcc se 0 hse τ)) + rem_gal τ
  obtain ⟨MU, hMU⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc se 0)
    (f := fun τ => U (Set.projIcc se 0 hse τ)) (U.continuous.comp continuous_projIcc).continuousOn
  have hrhs_m : AEStronglyMeasurable rhs (volume.restrict (Icc se 0)) :=
    ((fullGalFlatOp hS N K r hN hlamf 0).continuous.comp (U.continuous.comp continuous_projIcc)).aestronglyMeasurable.add hrem_m
  let C_r0 : ℝ := ‖fullGalFlatOp hS N K r hN hlamf 0‖ * max MU 0 + M_rhs
  have hrhs_bd : ∀ τ ∈ Icc se 0, ‖rhs τ‖ ≤ C_r0 := fun τ hτ => by
    calc ‖rhs τ‖ ≤ ‖fullGalFlatOp hS N K r hN hlamf 0 (U (Set.projIcc se 0 hse τ))‖ + ‖rem_gal τ‖ := norm_add_le _ _
      _ ≤ ‖fullGalFlatOp hS N K r hN hlamf 0‖ * ‖U (Set.projIcc se 0 hse τ)‖ + M_rhs :=
            add_le_add (ContinuousLinearMap.le_opNorm _ _) (hrem_bd τ hτ)
      _ ≤ C_r0 := add_le_add (mul_le_mul_of_nonneg_left ((hMU τ hτ).trans (le_max_left _ _)) (norm_nonneg _)) le_rfl
  let M_all : ℝ := (∑ B ∈ (Finset.Icc 1 K).powerset,
    if hB : B ⊆ Finset.Icc 1 K then ‖fullGalToModeVec hP K r B hB‖ else 0) * M_rhs + M_rhs
  have hMall_nn : 0 ≤ M_all := by
    have hsum : 0 ≤ ∑ B ∈ (Finset.Icc 1 K).powerset,
        if hB : B ⊆ Finset.Icc 1 K then ‖fullGalToModeVec hP K r B hB‖ else 0 :=
      Finset.sum_nonneg fun B _ => by split_ifs; exact norm_nonneg _; exact le_rfl
    dsimp only [M_all]; positivity
  refine hBands hL hLv hT hN hK hr hAp hε0 hε28 hOK hse hlamf U U_I U_lift α β F
    (fun τ => wtdH1DCLM hP r (rem_gal τ).1) (fun B hB τ => fullGalToModeVec hP K r B hB (rem_gal τ))
    hA1w hA2 hMall_nn hUI_L2 hUI_proj0 hUlift_eq hUlift_supp hU0_proj0 hF_ok
    (((wtdH1DCLM hP r).continuous.comp continuous_fst).comp_aestronglyMeasurable hrem_m)
    (fun s => by
      have hm0 := fullGal_mild_mode0_proj hS hN hlamf hse hMrhs U (U_I + U_lift) rem_gal hrem_m hrem_bd hmild s
      have hw0_se : wtdH1DCLM hP r (U ⟨se, left_mem_Icc.mpr hse⟩).1 = wtdH1DCLM hP r U_I.1 := by
        rw [hmild ⟨se, left_mem_Icc.mpr hse⟩, intervalIntegral.integral_same, add_zero, Prod.fst_add, hUlift_supp.1, add_zero]
      rw [← hw0_se]; exact hm0)
    (fun B hB => ⟨(fullGalToModeVec hP K r B hB).continuous.comp_aestronglyMeasurable hrem_m,
      fun τ hτ => by
        have hle1 : ‖fullGalToModeVec hP K r B hB‖ ≤
            ∑ B' ∈ (Finset.Icc 1 K).powerset, if hB' : B' ⊆ Finset.Icc 1 K then ‖fullGalToModeVec hP K r B' hB'‖ else 0 := by
          have hmem : B ∈ (Finset.Icc 1 K).powerset := Finset.mem_powerset.2 hB
          have h1 := Finset.single_le_sum (f := fun B' => if hB' : B' ⊆ Finset.Icc 1 K then ‖fullGalToModeVec hP K r B' hB'‖ else 0)
            (fun B' _ => by split_ifs; exact norm_nonneg _; exact le_rfl) hmem
          simpa [dite_eq_left hB] using h1
        calc ‖fullGalToModeVec hP K r B hB (rem_gal τ)‖
            ≤ ‖fullGalToModeVec hP K r B hB‖ * ‖rem_gal τ‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (∑ B' ∈ (Finset.Icc 1 K).powerset, if hB' : B' ⊆ Finset.Icc 1 K then ‖fullGalToModeVec hP K r B' hB'‖ else 0) * M_rhs :=
                mul_le_mul hle1 (hrem_bd τ hτ) (norm_nonneg _) (by
                  exact Finset.sum_nonneg fun B' _ => by split_ifs; exact norm_nonneg _; exact le_rfl)
          _ ≤ M_all := by dsimp only [M_all]; linarith,
      fun s => by
        have hband := fullGal_mild_band_proj hS hN hlamf B hB hse U (U_I + U_lift) rhs rem_gal C_r0
          (by positivity) hrhs_m hrhs_bd hmild (fun _ _ => rfl) ⟨se, left_mem_Icc.mpr hse⟩ s
        have hW_se : fullGalToModeVec hP K r B hB (U ⟨se, left_mem_Icc.mpr hse⟩) =
            fullGalToModeVec hP K r B hB U_I + fullGalToModeVec hP K r B hB U_lift := by
          rw [hmild ⟨se, left_mem_Icc.mpr hse⟩, intervalIntegral.integral_same, add_zero, map_add]
        change fullGalToModeVec hP K r B hB (U s) - fullGalToModeVec hP K r B hB (U ⟨se, left_mem_Icc.mpr hse⟩) = _ at hband
        rw [hW_se, sub_eq_iff_eq_add'] at hband; exact hband⟩)
    hrem_proj

/-- Converting `HmLe N P 0 g A` into `HmLe N P 0 (wtdFn P g) (Mφ * A)` where `|P.φ| ≤ Mφ` on `P.E`. -/
lemma wtdFn_hmLe0_of_hmLe0 {P : Profile} (hP : P.IsStrip) {N : ℕ} (hN : 1 ≤ N)
    {Mφ A : ℝ} (hMφ : 0 ≤ Mφ) (hA : 0 ≤ A)
    (hφ_bd : ∀ y ∈ P.E, |P.φ y| ≤ Mφ) {g : ℝ × ℝ → ℝ} (hg : HmLe (N : ℝ) P 0 g A) :
    HmLe (N : ℝ) P 0 (wtdFn P g) (Mφ * A) := by
  have hlo := hP.lo_pos
  have hcyl : cylMeasure (N : ℝ) P = volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ P.E) := by
    unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  obtain ⟨hg_m, hg_sq⟩ := L2_sq_of_hmLe0 hP hN hA hg
  have hmeas_sgφ : AEStronglyMeasurable (fun q : ℝ × ℝ => Real.sign q.2 * P.φ q.2) (cylMeasure (N : ℝ) P) := by
    rw [hcyl]
    exact (((continuousOn_sign_snd hP).mul (hP.φ_smooth.continuous.comp continuous_snd).continuousOn).mono
      (Set.prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
      (measurableSet_Ioc.prod (measurableSet_symE hlo))
  have hw_m : MemLp (wtdFn P g) 2 (cylMeasure (N : ℝ) P) := by
    refine MemLp.mono' (hg_m.norm.const_mul Mφ) (hmeas_sgφ.mul hg_m.aestronglyMeasurable) ?_
    rw [hcyl]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
    dsimp only [wtdFn]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    have hsg : |Real.sign q.2| ≤ 1 := by
      rcases lt_trichotomy q.2 0 with h | h | h
      · rw [Real.sign_of_neg h]; norm_num
      · rw [h, Real.sign_zero]; norm_num
      · rw [Real.sign_of_pos h]; norm_num
    calc |Real.sign q.2| * |P.φ q.2| * |g q|
        ≤ 1 * Mφ * |g q| := mul_le_mul_of_nonneg_right (mul_le_mul hsg (hφ_bd q.2 hq.2) (abs_nonneg _) zero_le_one) (abs_nonneg _)
      _ = Mφ * |g q| := by ring
  refine hmLe0_of_L2_sq hP hN (mul_nonneg hMφ hA) hw_m ?_
  calc ∫ q, wtdFn P g q ^ 2 ∂(cylMeasure (N : ℝ) P)
      ≤ Mφ ^ 2 * ∫ q, g q ^ 2 ∂(cylMeasure (N : ℝ) P) := wtdFn_L2_sq_le hP hMφ hφ_bd hg_m
    _ ≤ Mφ ^ 2 * A ^ 2 := mul_le_mul_of_nonneg_left hg_sq (sq_nonneg _)
    _ = (Mφ * A) ^ 2 := by ring

private lemma hmLe_add_hl {N : ℝ} {P : Profile} (hP : P.IsStrip) {m : ℕ}
    {f g : ℝ × ℝ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : HmLe N P m f A) (hg : HmLe N P m g B) :
    HmLe N P m (fun p => f p + g p) (((m + 1 : ℕ) : ℝ) * (A + B)) := by
  have hcyl : cylMeasure N P = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
    unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; rfl
  have hfi : IntegrableOn f (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) volume := by
    rw [IntegrableOn, ← hcyl]; exact hf.1
  have hgi : IntegrableOn g (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) volume := by
    rw [IntegrableOn, ← hcyl]; exact hg.1
  exact hmLeRaw_add hP.lo_pos hA hB hfi hgi hf hg

private lemma fullGalProj_zero_hl {P : Profile} (hP : P.IsStrip) {N K r : ℕ} (hr : 1 ≤ r) :
    fullGalProj P.lo P.hi N K r (fun _ => (0 : ℝ)) = 0 := by
  have hlo := hP.lo_pos; have hlt := hP.lo_lt_hi
  have hz_rep : ∀ y ∈ P.E, H1D.derivRep P.lo P.hi r (0 : H1D P.lo P.hi r) 0 y = 0 := fun y hy => by
    simpa using H1D.derivRep_smul_pt hlo r 0 (0 : H1D P.lo P.hi r) hr hy
  unfold fullGalProj
  apply Prod.ext
  · exact extractH1D_eq_unique hlo hlt fun y hy => by
      simp only [Prod.fst_zero]; rw [hz_rep y hy]; simp [fMode0Raw]
  · funext n; apply Prod.ext
    · exact extractH1D_eq_unique hlo hlt fun y hy => by
        simp only [Prod.snd_zero, Pi.zero_apply, Prod.fst_zero]; rw [hz_rep y hy]; simp [fModeCosRaw]
    · exact extractH1D_eq_unique hlo hlt fun y hy => by
        simp only [Prod.snd_zero, Pi.zero_apply]; rw [hz_rep y hy]; simp [fModeSinRaw]

/-- Pointwise differentiability, continuity, and `HmLe i` regularity of the unweighted remainder
`rem₀ = -(cSmOp + cr) * dxFn f + R0Op f` for `f = fullGalSynth N K i U` (`i = m - 1 ∨ i = m`, `8 ≤ m`). -/
private lemma late_rem0_cont_and_hm (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (m : ℕ) (hm : 8 ≤ m) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ L_rem : ℝ, 2 ≤ L_rem ∧
      ∀ {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {N K i : ℕ} {rf : LateRefData} {ε : ℝ},
        L_rem ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → 1 ≤ N →
        (i = m - 1 ∨ i = m) → 0 ≤ ε →
        rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ ε →
        ∀ {s : ℝ}, s ∈ Icc (lv.se lamf) 0 →
        ∀ (U : FullGalH S.P.lo S.P.hi K i),
          let f := fullGalSynth N K i U
          let rem₀ : ℝ × ℝ → ℝ := fun p =>
            -(cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) p + rf.cr s p) * dxFn f p +
              R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) f p
          (∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
            DifferentiableAt ℝ (fun x => graphAZ ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2)) p.1) ∧
          (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → DifferentiableAt ℝ (fun x => f (x, p.2)) p.1) ∧
          ContinuousOn rem₀ (univ ×ˢ S.P.E) ∧
          ∃ A_rem : ℝ, 0 ≤ A_rem ∧ HmLe (N : ℝ) S.P i rem₀ A_rem := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hσ : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨L_lam, hLam⟩ := tuned_lamf_ge_two_thirds hS
  obtain ⟨c₁, C₁, L_gap, hc₁, _hC₁, _hLgap1, hGap⟩ := Terminal.tuned_gap hS
  obtain ⟨C_dec, ε_dec, d_dec, hC_dec, hε_dec, hd_dec, hDec⟩ :=
    cSmOp_and_mMultOp_shift_decomp_anyLam ϱ hP hσ m (by omega) 1 zero_lt_one
  obtain ⟨C_R0_1, ε_R0_1, d_R0_1, hCR0_1, hεR0_1, hdR0_1, hR0_1⟩ :=
    R0Op_hmLeJ_bound_anyLam ϱ hP hσ (m - 1) (by omega) 1 zero_lt_one
  obtain ⟨C_R0_2, ε_R0_2, d_R0_2, hCR0_2, hεR0_2, hdR0_2, hR0_2⟩ :=
    R0Op_hmLeJ_bound_anyLam ϱ hP hσ m (by omega) 1 zero_lt_one
  obtain ⟨ε_cR0, d_cR0, hε_cR0, hd_cR0, hContR0⟩ :=
    R0Op_RvOp_continuousOn_anyLam ϱ hP hσ m (by omega) 1 zero_lt_one
  let ε_all : ℝ := min (min ε_dec (min ε_R0_1 ε_R0_2)) ε_cR0
  have hε_all : 0 < ε_all := lt_min (lt_min hε_dec (lt_min hεR0_1 hεR0_2)) hε_cR0
  let d_all : ℝ := max (max d_dec (max d_R0_1 d_R0_2)) d_cR0
  let L_rem : ℝ := max (max (max L_lam L_gap) 2)
    (max (max ((C₀ + 1) / ε_all + 1) (d_all + 1)) (6 / S.lamC + 1))
  refine ⟨L_rem, (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro lv lamf q Pv N K i rf ε hL _hlv hT hN hi hε hrf s hs U
  have hL2 : 2 ≤ lv.L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL1 : 1 ≤ lv.L := by linarith
  have hL_pos : 0 < lv.L := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hi2 : 2 ≤ i := by omega
  have hi1 : 1 ≤ i := by omega
  have hlamf_ge : 2 / 3 * S.lamC ≤ lamf := hLam.2
    ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL) hT
  have hgap := hGap lv.L lamf q Pv
    ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL) hT
  have hlamf_le : lamf ≤ S.lamC := by
    have : 0 ≤ c₁ * (lv.L ^ 12)⁻¹ ^ 2 := by positivity
    linarith [hgap.1]
  have hlamf_band : S.lamC / 2 ≤ lamf ∧ lamf ≤ 2 * S.lamC := ⟨by linarith, by linarith⟩
  have hL28_ge : max d_all (6 / S.lamC) ≤ lv.L ^ (28 : ℕ) := by
    have h1 : lv.L ≤ lv.L ^ (28 : ℕ) := by
      simpa using pow_le_pow_right₀ hL1 (show 1 ≤ 28 by omega)
    have h2 : d_all ≤ lv.L := by
      have := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL); linarith
    have h3 : 6 / S.lamC ≤ lv.L := by
      have := (le_max_right _ _).trans ((le_max_right _ _).trans hL); linarith
    exact (max_le h2 h3).trans h1
  have hk_of : ∀ {d₀ : ℝ}, d₀ ≤ d_all → KindOK d₀ rf.k := fun {d₀} hd₀ => by
    cases hk : rf.k with
    | none => trivial
    | some d =>
      have hd := hrf.kind; rw [hk] at hd
      exact (hd₀.trans ((le_max_left _ _).trans hL28_ge)).trans (by simpa [KindOK] using hd)
  obtain ⟨Z₁, Z₂, hZsp⟩ := hrf.split
  obtain ⟨hZeq, ⟨as, bs, hZ1⟩, hZ1c, hZ2p, hZ2c⟩ := hZsp s hs
  obtain ⟨hΦp, bΦ, hΦc, hb_le⟩ := hrf.coef s hs
  have hbΦ_nn : 0 ≤ bΦ := (norm_nonneg _).trans (hΦc.2 0 (Nat.zero_le _) (0, 0))
  have hδ1_nn : 0 ≤ C₀ / lv.L ^ 22 := by positivity
  have hδ2_nn : 0 ≤ 1 / lv.L ^ 28 := by positivity
  have hδ_sum_le : C₀ / lv.L ^ 22 + 1 / lv.L ^ 28 ≤ ε_all := by
    have hL22 : lv.L ≤ lv.L ^ 22 := by simpa using pow_le_pow_right₀ hL1 (show 1 ≤ 22 by omega)
    have hL28 : lv.L ≤ lv.L ^ 28 := by simpa using pow_le_pow_right₀ hL1 (show 1 ≤ 28 by omega)
    have h1 : C₀ / lv.L ^ 22 ≤ C₀ / lv.L := div_le_div_of_nonneg_left hC₀ hL_pos hL22
    have h2 : 1 / lv.L ^ 28 ≤ 1 / lv.L := div_le_div_of_nonneg_left zero_le_one hL_pos hL28
    have hL_ge : (C₀ + 1) / ε_all ≤ lv.L := by
      have := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL); linarith
    have h3 : (C₀ + 1) / lv.L ≤ ε_all := by
      rw [div_le_iff₀ hL_pos]; have := (div_le_iff₀ hε_all).1 hL_ge; linarith
    have hadd : C₀ / lv.L + 1 / lv.L = (C₀ + 1) / lv.L := by ring
    linarith
  have hlam_band : S.lamC / 2 ≤ rf.lam s ∧ rf.lam s ≤ 2 * S.lamC := by
    have hdiff : |rf.lam s - lamf| ≤ 1 / lv.L ^ 28 := by linarith [abs_nonneg (rf.Bhat s)]
    have hinv_le : 1 / lv.L ^ 28 ≤ S.lamC / 6 := by
      have h6 : 6 / S.lamC ≤ lv.L ^ 28 := (le_max_right _ _).trans hL28_ge
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := (div_le_iff₀ hσ).1 h6; linarith
    have hab := abs_le.1 (hdiff.trans hinv_le)
    exact ⟨by linarith [hlamf_ge], by linarith [hlamf_le]⟩
  have hlam_pos : 0 < rf.lam s := by linarith [hlam_band.1]
  -- `cSmOp` smooth bounds:
  have hdec := hDec N rf.k lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (Z₁ s) (Z₂ s) as bs
    (C₀ / lv.L ^ 22) (1 / lv.L ^ 28) bΦ hN hN1
    (hk_of ((le_max_left _ _).trans (le_max_left _ _))) hlamf_band hlam_band
    hZeq hZ1 hZ1c hZ2p hZ2c hΦp hΦc hδ1_nn hδ2_nn hbΦ_nn
    (hδ_sum_le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨hcongrZ, ⟨_, _, hcsm_per, _, hcsm_cm, _, _⟩, _⟩ := hdec
  have hcsm_cm_s : CmLe S.P (m + 1) (cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (fun q => Z₁ s q + Z₂ s q)) _ :=
    cmLe_congr (fun p hp => (hcongrZ p hp.2).1.symm) hcsm_cm
  -- Differentiability of `graphAZ` and `fullGalSynth U`:
  have hAZ_diff : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      DifferentiableAt ℝ (fun x => graphAZ ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2)) p.1 := fun p hp => by
    have h1d : ContDiffOn ℝ (1 : ℕ) (fun x : ℝ => cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2)) univ :=
      (hcsm_cm.1.of_le (by exact_mod_cast (show 1 ≤ m + 1 by omega))).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn fun x _ => ⟨trivial, hp⟩
    have hd := (h1d.differentiableOn (by simp) p.1 trivial).differentiableAt Filter.univ_mem
    have hfun : (fun x => graphAZ ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2)) =
        fun x => (rf.lam s)⁻¹ * (cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, p.2) + lamf * stripU S.P p.2) := by
      funext x; unfold cSmOp; field_simp [hlam_pos.ne']; ring
    rw [hfun]; exact (hd.add (differentiableAt_const _)).const_mul _
  have hf_cd1 : ContDiffOn ℝ (1 : ℕ) (fullGalSynth N K i U) (univ ×ˢ S.P.E) :=
    (fullGalSynth_contDiffOn hP hi2 U).of_le (by exact_mod_cast (show 1 ≤ i - 1 by omega))
  have hf_diff : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → DifferentiableAt ℝ (fun x => fullGalSynth N K i U (x, p.2)) p.1 := fun p hp =>
    ((hf_cd1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x _ => ⟨trivial, hp⟩).differentiableOn
      (by simp) p.1 trivial).differentiableAt Filter.univ_mem
  -- Continuity and `HmLe i` of `rem₀`:
  let g_dx := fullGalSynth N K i (fullGalDxCLM N K i U)
  have hg_dx_c : ContinuousOn g_dx (univ ×ˢ S.P.E) := fullGalSynth_continuousOn hP hi1 _
  have hg_R0_c : ContinuousOn (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K i U))
      (univ ×ˢ S.P.E) :=
    (hContR0 hN hN1 (hk_of (le_max_right _ _)) hlamf_band hlam_band hZeq hZ1 hZ1c hZ2p hZ2c hΦp hΦc
      hδ1_nn hδ2_nn hbΦ_nn (hδ_sum_le.trans (min_le_right _ _)) (fullGalSynth_perX hN U) hf_cd1).1
  have hrem_c : ContinuousOn (fun p =>
      -(cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) p + rf.cr s p) * dxFn (fullGalSynth N K i U) p +
        R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K i U) p) (univ ×ˢ S.P.E) := by
    refine (((hcsm_cm.1.continuousOn.add (hrf.cr_bd s hs).c1.continuousOn).neg.mul hg_dx_c).add hg_R0_c).congr fun p hp => ?_
    dsimp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply, g_dx]
    rw [dxFn_fullGalSynth hlo hi1 U hp.2]
  obtain ⟨C_synK, hCsynK_pos, hSynK⟩ := exists_fullGalSynth_hmLe_bound hP (N := N) (K := K) (r := i) hN hi1
  obtain ⟨C_hmi, hChmi_pos, hMulHmi⟩ := hmLeRaw_mul_hm hlo hlt (m := i) (by omega)
  have hg_dx_hm : HmLe (N : ℝ) S.P i g_dx (C_synK * ‖fullGalDxCLM (lo := S.P.lo) (hi := S.P.hi) N K i U‖) := hSynK _
  have hg_dx_int : IntegrableOn g_dx (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume :=
    ((hg_dx_c.mono (Set.prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (Set.prod_mono Ioc_subset_Icc_self subset_rfl)
  have hopt_nn : 0 ≤ (match rf.k with | some d => d⁻¹ | none => 0) := by
    cases hk : rf.k with
    | none => exact le_rfl
    | some d =>
      have hd := hrf.kind; rw [hk] at hd
      exact inv_nonneg.2 (lt_of_lt_of_le (by positivity) hd).le
  have hMdec_nn : 0 ≤ C_dec * (C₀ / lv.L ^ 22 + ((C₀ / lv.L ^ 22) ^ 2 + 1 / lv.L ^ 28 +
      (match rf.k with | some d => d⁻¹ | none => 0) + |rf.lam s - lamf| + |rf.Bhat s| + bΦ)) := by
    have : 0 ≤ C₀ / lv.L ^ 22 + ((C₀ / lv.L ^ 22) ^ 2 + 1 / lv.L ^ 28 +
        (match rf.k with | some d => d⁻¹ | none => 0) + |rf.lam s - lamf| + |rf.Bhat s| + bΦ) := by
      linarith [hδ1_nn, sq_nonneg (C₀ / lv.L ^ 22), hδ2_nn, hopt_nn, abs_nonneg (rf.lam s - lamf), abs_nonneg (rf.Bhat s), hbΦ_nn]
    exact mul_nonneg hC_dec.le this
  have hg_csm_hm := hmLeRaw_smul (-1 : ℝ) (by positivity)
    (hmLeRaw_mul_cm hN1 hlo hlt hMdec_nn (by positivity) hcsm_per (cmLe_of_le (by omega) hcsm_cm_s).1
      (cmLe_of_le (by omega) hcsm_cm_s).2 hg_dx_int hg_dx_hm)
  have hcr_i : HmLe (N : ℝ) S.P i (rf.cr s) ε := hmLeRaw_mono_order (by omega) (hrf.cr_bd s hs).bound
  have hg_cr_hm := hmLeRaw_smul (-1 : ℝ) (by positivity)
    (hMulHmi N hN (rf.cr s) g_dx ε _ hε (by positivity) (hrf.cr_bd s hs).per (hrf.cr_bd s hs).c1.continuousOn hcr_i
      (fullGalSynth_perX hN _) hg_dx_c hg_dx_hm)
  have hR0_hm : ∃ A_R0 : ℝ, 0 ≤ A_R0 ∧ HmLe (N : ℝ) S.P i
      (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K i U)) A_R0 := by
    have hZ1c' : CmLe S.P (i + 2) (Z₁ s) (C₀ / lv.L ^ 22) := cmLe_of_le (by omega) hZ1c
    have hZ2c' : CmLe S.P (i + 2) (Z₂ s) (1 / lv.L ^ 28) := cmLe_of_le (by omega) hZ2c
    have hΦc' : FieldCmLe (i + 2) (rf.Φ s) bΦ := ⟨hΦc.1.of_le (Nat.cast_le.2 (by omega)), fun j hj q => hΦc.2 j (by omega) q⟩
    rcases hi with rfl | rfl
    · exact ⟨_, by
        have : 0 ≤ C₀ / lv.L ^ 22 + ((C₀ / lv.L ^ 22) ^ 2 + 1 / lv.L ^ 28 +
            (match rf.k with | some d => d⁻¹ | none => 0) + |rf.lam s - lamf| + |rf.Bhat s| + bΦ) := by
          linarith [hδ1_nn, sq_nonneg (C₀ / lv.L ^ 22), hδ2_nn, hopt_nn, abs_nonneg (rf.lam s - lamf), abs_nonneg (rf.Bhat s), hbΦ_nn]
        exact mul_nonneg (mul_nonneg hCR0_1.le this) (by positivity),
        hR0_1 (Bhat := rf.Bhat s) (J := m - 1) hN hN1
          (hk_of (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)))
          hlamf_band hlam_band hZeq hZ1 hZ1c' hZ2p hZ2c' hΦp hΦc' hδ1_nn hδ2_nn hbΦ_nn
          (hδ_sum_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
          (fullGalSynth_perX hN U) (fullGalSynth_contDiffOn hP hi2 U) (by positivity) le_rfl (hSynK U)⟩
    · exact ⟨_, by
        have : 0 ≤ C₀ / lv.L ^ 22 + ((C₀ / lv.L ^ 22) ^ 2 + 1 / lv.L ^ 28 +
            (match rf.k with | some d => d⁻¹ | none => 0) + |rf.lam s - lamf| + |rf.Bhat s| + bΦ) := by
          linarith [hδ1_nn, sq_nonneg (C₀ / lv.L ^ 22), hδ2_nn, hopt_nn, abs_nonneg (rf.lam s - lamf), abs_nonneg (rf.Bhat s), hbΦ_nn]
        exact mul_nonneg (mul_nonneg hCR0_2.le this) (by positivity),
        hR0_2 (Bhat := rf.Bhat s) (J := i) hN hN1
          (hk_of (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)))
          hlamf_band hlam_band hZeq hZ1 hZ1c' hZ2p hZ2c' hΦp hΦc' hδ1_nn hδ2_nn hbΦ_nn
          (hδ_sum_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
          (fullGalSynth_perX hN U) (fullGalSynth_contDiffOn hP hi2 U) (by positivity) le_rfl (hSynK U)⟩
  obtain ⟨A_R0, hAR0_nn, hR0_bd⟩ := hR0_hm
  have hsum := hmLe_add_hl hP (by positivity) hAR0_nn (hmLe_add_hl hP (by positivity) (by positivity) hg_csm_hm hg_cr_hm) hR0_bd
  have hcyl : cylMeasure (N : ℝ) S.P = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ S.P.E) := by
    unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hae : (fun p => (-1 : ℝ) * (cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (fun q => Z₁ s q + Z₂ s q) p * g_dx p) +
        (-1 : ℝ) * (rf.cr s p * g_dx p) +
        R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K i U) p)
      =ᵐ[cylMeasure (N : ℝ) S.P]
      (fun p => -(cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) p + rf.cr s p) * dxFn (fullGalSynth N K i U) p +
        R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K i U) p) := by
    rw [hcyl]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with p hp
    dsimp only [g_dx]; rw [dxFn_fullGalSynth hlo hi1 U hp.2, ← (hcongrZ p hp.2).1]; ring
  have hweq : ∀ p' q' : ℕ, weakL2Raw (N : ℝ) S.P.lo S.P.hi p' q'
      (fun p => -(cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) p + rf.cr s p) * dxFn (fullGalSynth N K i U) p +
        R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K i U) p) =
      weakL2Raw (N : ℝ) S.P.lo S.P.hi p' q'
        (fun p => (-1 : ℝ) * (cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (fun q => Z₁ s q + Z₂ s q) p * g_dx p) +
          (-1 : ℝ) * (rf.cr s p * g_dx p) +
          R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K i U) p) := fun p' q' => by
    unfold weakL2Raw
    refine iSup_congr fun ψ => congrArg ENNReal.ofReal (congrArg abs (integral_congr_ae ?_))
    filter_upwards [hae] with p hp; rw [hp]
  have hsum_bd : ∃ A_sum : ℝ, 0 ≤ A_sum ∧ HmLe (N : ℝ) S.P i
      (fun p => (-1 : ℝ) * (cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (fun q => Z₁ s q + Z₂ s q) p * g_dx p) +
        (-1 : ℝ) * (rf.cr s p * g_dx p) +
        R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K i U) p) A_sum :=
    ⟨_, by positivity, hsum⟩
  obtain ⟨A_sum, hAsum_nn, hsum'⟩ := hsum_bd
  refine ⟨hAZ_diff, hf_diff, hrem_c, A_sum, hAsum_nn, hsum'.1.congr hae, ?_⟩
  unfold hmSq; simp_rw [weakL2_eq_raw, hweq]; exact hsum'.2

/-- **Galerkin-level uniform-in-`K` weighted `L²` a priori bound (`sqg.tex` `(e:terminallow)`):**
specializes `mode_apriori_L2` to any `FullGalH` mild ODE solution from `fullGal_lateIVP_exists_unique`
(`i = m - 1 ∨ i = m`, `8 ≤ m`). -/
theorem galerkin_apriori_L2 (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (m : ℕ) (hm : 8 ≤ m) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C_gal L_gal : ℝ, 1 ≤ C_gal ∧ 2 ≤ L_gal ∧
      ∀ {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {N K i : ℕ} {Ap : Finset ℕ} {rf : LateRefData} {ε : ℝ},
        L_gal ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv →
        1 ≤ N → 3 * N / 2 ≤ K → (i = m - 1 ∨ i = m) → ApStrict S lv lamf N Ap →
        0 ≤ ε → ε ≤ 1 / lv.L ^ 28 →
        rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ ε →
        ∀ (hse : lv.se lamf ≤ 0)
          (Aop : ℝ → FullGalH S.P.lo S.P.hi K i →L[ℝ] FullGalH S.P.lo S.P.hi K i) {M_A : ℝ},
          0 ≤ M_A →
          (∀ s ∈ Icc (lv.se lamf) 0, ‖Aop s‖ ≤ M_A) →
          (∀ V : FullGalH S.P.lo S.P.hi K i,
            AEStronglyMeasurable (fun s => Aop s V) (volume.restrict (Icc (lv.se lamf) 0))) →
          (∀ s ∈ Icc (lv.se lamf) 0, ∀ V : FullGalH S.P.lo S.P.hi K i,
            Aop s V = fullGalProj S.P.lo S.P.hi N K i
              (fun p => linF ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (fullGalSynth N K i V) p -
                rf.cr s p * dxFn (fullGalSynth N K i V) p)) →
          ∀ (U : C(Icc (lv.se lamf) 0, FullGalH S.P.lo S.P.hi K i))
            (U_I U_lift : FullGalH S.P.lo S.P.hi K i) (α β : ℕ → ℝ) (F : ℝ → ℝ × ℝ → ℝ)
            {A₁ A₂ : ℝ}, 0 ≤ A₁ → 0 ≤ A₂ →
            HmLe (N : ℝ) S.P 0 (fullGalSynth N K i U_I) A₁ →
            ProjEq S lamf N Ap (fullGalSynth N K i U_I) (fun _ => 0) (fun _ => 0) →
            (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → fullGalSynth N K i U_lift p = liftZ S lamf N Ap α β p) →
            (U_lift.1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ Ap → U_lift.2 n = 0) →
            ProjEq S lamf N Ap (fullGalSynth N K i (U ⟨0, right_mem_Icc.mpr hse⟩)) (fun _ => 0) (fun _ => 0) →
            Src N S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F →
            (∀ s ∈ Icc (lv.se lamf) 0, HmLe (N : ℝ) S.P 0 (F s) (A₂ * lv.Omega lamf (lv.se lamf) s)) →
            (∀ s : Icc (lv.se lamf) 0, U s = (U_I + U_lift) + ∫ τ in (lv.se lamf)..(s : ℝ),
              (Aop τ (U (Set.projIcc (lv.se lamf) 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ))) →
            (∀ s : Icc (lv.se lamf) 0,
              HmLe (N : ℝ) S.P 0 (wtdFn S.P (fullGalSynth N K i (U s)))
                (C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂) * lv.Omega lamf (lv.se lamf) s)) ∧
            HmLe (N : ℝ) S.P 0 (ranP S lamf N Ap α β) (C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂)) := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hσ : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨C_low, L_low, hClow1, hLlow2, hMode⟩ := mode_apriori_L2 ϱ hS m hm C₀ hC₀
  obtain ⟨L_rem, hLrem2, hRem0⟩ := late_rem0_cont_and_hm ϱ hS m hm C₀ hC₀
  obtain ⟨L_lam, hLam⟩ := tuned_lamf_ge_two_thirds hS
  obtain ⟨Mφ0, hMφ0⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn hP.φ_smooth.continuous.continuousOn
  obtain ⟨Mφ, hMφ_eq⟩ : ∃ x : ℝ, x = max Mφ0 1 := ⟨_, rfl⟩
  have hMφ1 : 1 ≤ Mφ := by rw [hMφ_eq]; exact le_max_right _ _
  have hMφ_pos : 0 < Mφ := by linarith
  have hφ_bd : ∀ y ∈ S.P.E, |S.P.φ y| ≤ Mφ := fun y hy => by
    rw [hMφ_eq]; exact (show |S.P.φ y| ≤ Mφ0 by simpa [Real.norm_eq_abs] using hMφ0 y hy).trans (le_max_left _ _)
  obtain ⟨C_gal, hCgal_eq⟩ : ∃ x : ℝ, x = C_low * Mφ := ⟨_, rfl⟩
  have hCgal1 : 1 ≤ C_gal := by rw [hCgal_eq]; exact one_le_mul_of_one_le_of_one_le hClow1 hMφ1
  let L_gal : ℝ := max (max L_low L_rem) (max L_lam 2)
  have hLgal2 : 2 ≤ L_gal := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C_gal, L_gal, hCgal1, hLgal2, ?_⟩
  intro lv lamf q Pv N K i Ap rf ε hL hLv hT hN hK hi hAp hε0 hε28 hOK hse
    Aop M_A hMA hAop_bd hAop_sot hAop_eq U U_I U_lift α β F A₁ A₂ hA1 hA2 hUI_hm0 hUI_proj0
    hUlift_eq hUlift_supp hU0_proj0 hF_src hF_hm0 hmild
  have hi2 : 2 ≤ i := by omega
  have hi1 : 1 ≤ i := by omega
  have hLpos : 0 < lv.L := lt_of_lt_of_le (by norm_num) (hLgal2.trans hL)
  have hlamf_ge23 : (2 / 3 : ℝ) * S.lamC ≤ lamf := hLam.2 (((le_max_left _ _).trans (le_max_right _ _)).trans hL) hT
  have hlamf : 0 < lamf := by linarith
  have hh_pos : 0 < lv.h lamf := by unfold Level.h; positivity
  let se := lv.se lamf
  let J := Icc se 0
  have hJ_meas : MeasurableSet J := measurableSet_Icc
  -- Unpack `F` uniform `HmLe i` bound on `J` to bound `fullGalProj (F τ)` and prove measurability:
  obtain ⟨B_F, hBF_hm⟩ := hF_src.bdd
  have hΩ_le : ∀ s ∈ J, lv.Omega lamf se s ≤ lv.Omega lamf se 0 := fun s hs => by
    unfold Level.Omega; exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hh_pos.le)
  have hF_unif : ∀ s ∈ J, HmLe (N : ℝ) S.P i (F s) (|B_F| * lv.Omega lamf se 0) := fun s hs => by
    have hΩ_nn : 0 ≤ lv.Omega lamf se s := (exp_pos _).le
    refine hmLeRaw_mono_bound (abs_nonneg (B_F * lv.Omega lamf se s))
      (by rw [abs_mul, abs_of_nonneg hΩ_nn]; exact mul_le_mul_of_nonneg_left (hΩ_le s hs) (abs_nonneg B_F))
      ⟨(hBF_hm s hs).1, by rw [sq_abs]; exact (hBF_hm s hs).2⟩
  have hBFΩ_nn : 0 ≤ |B_F| * lv.Omega lamf se 0 := mul_nonneg (abs_nonneg _) (exp_pos _).le
  obtain ⟨C_ext, hCext_pos, hExt⟩ := fullGalProj_props hP i hi1
  let M_F : ℝ := (√C_ext / √(π * (N : ℝ))) * (|B_F| * lv.Omega lamf se 0)
  have hMF_nn : 0 ≤ M_F := mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hBFΩ_nn
  have hF_proj_m : AEStronglyMeasurable (fun τ => fullGalProj S.P.lo S.P.hi N K i (F τ)) (volume.restrict J) :=
    aestronglyMeasurable_fullGalProj hP hN hi1 hJ_meas hBFΩ_nn
      (fun s hs => hF_src.cont s hs) hF_unif (fun p hp => hF_src.meas p hp)
  have hF_proj_bd : ∀ τ ∈ J, ‖fullGalProj S.P.lo S.P.hi N K i (F τ)‖ ≤ M_F := fun τ hτ =>
    (hExt (K := K) hN hBFΩ_nn (hF_src.cont τ hτ) (hF_unif τ hτ)).2.2.2
  -- Define `rem_gal τ := (Aop τ (Uτ) - fullGalFlatOp (Uτ)) + fullGalProj (F τ)`:
  let flatOp := fullGalFlatOp hS N K i hN hlamf 0
  let rem_gal : ℝ → FullGalH S.P.lo S.P.hi K i := fun τ =>
    (Aop τ (U (Set.projIcc se 0 hse τ)) - flatOp (U (Set.projIcc se 0 hse τ))) +
      fullGalProj S.P.lo S.P.hi N K i (F τ)
  have hrem_m : AEStronglyMeasurable rem_gal (volume.restrict J) := by
    have hA_m := aestronglyMeasurable_sot_apply hse hMA Aop hAop_sot hAop_bd U
    have hfl_m : AEStronglyMeasurable (fun τ => flatOp (U (Set.projIcc se 0 hse τ))) (volume.restrict J) :=
      (flatOp.continuous.comp (U.continuous.comp continuous_projIcc)).aestronglyMeasurable
    exact (hA_m.sub hfl_m).add hF_proj_m
  let M_rhs : ℝ := (M_A + ‖flatOp‖) * ‖U‖ + M_F
  have hMrhs_nn : 0 ≤ M_rhs := by dsimp only [M_rhs]; positivity
  have hrem_bd : ∀ τ ∈ J, ‖rem_gal τ‖ ≤ M_rhs := fun τ hτ => by
    dsimp only [rem_gal, M_rhs]
    have h1 : ‖Aop τ (U (Set.projIcc se 0 hse τ))‖ ≤ M_A * ‖U‖ :=
      ((Aop τ).le_opNorm _).trans (mul_le_mul (hAop_bd τ hτ) (ContinuousMap.norm_coe_le_norm U _) (norm_nonneg _) hMA)
    have h2 : ‖flatOp (U (Set.projIcc se 0 hse τ))‖ ≤ ‖flatOp‖ * ‖U‖ :=
      (flatOp.le_opNorm _).trans (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm U _) (norm_nonneg _))
    have h3 : ‖Aop τ (U (Set.projIcc se 0 hse τ)) - flatOp (U (Set.projIcc se 0 hse τ))‖ ≤ (M_A + ‖flatOp‖) * ‖U‖ := by
      calc _ ≤ ‖Aop τ (U (Set.projIcc se 0 hse τ))‖ + ‖flatOp (U (Set.projIcc se 0 hse τ))‖ := norm_sub_le _ _
        _ ≤ M_A * ‖U‖ + ‖flatOp‖ * ‖U‖ := add_le_add h1 h2
        _ = (M_A + ‖flatOp‖) * ‖U‖ := by ring
    exact (norm_add_le _ _).trans (add_le_add h3 (hF_proj_bd τ hτ))
  have hmild' : ∀ s : Icc se 0, U s = (U_I + U_lift) + ∫ τ in se..(s : ℝ),
      (flatOp (U (Set.projIcc se 0 hse τ)) + rem_gal τ) := fun s => by
    rw [hmild s]; congr 1; refine intervalIntegral.integral_congr fun τ _ => ?_
    dsimp only [rem_gal]; abel
  -- Exact `modeProj0` / `modeProjB` match for `rem_gal τ` via `fullGalProj_lateRHS_split`:
  have hrem_proj : ∀ τ ∈ J,
      let Uτ := U (Set.projIcc se 0 hse τ)
      let fτ := fullGalSynth N K i Uτ
      let rem_full : ℝ × ℝ → ℝ := fun p =>
        -(cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) p + rf.cr τ p) * dxFn fτ p +
          R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) fτ p + F τ p
      ∀ (hrem_c : ContinuousOn rem_full (univ ×ˢ S.P.E)),
        wtdH1DCLM hP i (rem_gal τ).1 = modeProj0 hP hN hrem_c ∧
        ∀ (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K),
          fullGalToModeVec hP K i B hB (rem_gal τ) = modeProjB hP hN B hrem_c := by
    intro τ hτ Uτ fτ rem_full hrem_c
    obtain ⟨hAZ_diff, hf_diff, hrem0_c, A_rem0, hArem0_nn, hrem0_hm⟩ :=
      hRem0 (((le_max_right _ _).trans (le_max_left _ _)).trans hL) hLv hT hN hi hε0 hOK hτ Uτ
    have hsplit := fullGalProj_lateRHS_split ϱ hS hN hi1 rf.k hlamf rf.lam rf.Bhat rf.Φ rf.Z rf.cr τ Uτ
      hAZ_diff hf_diff hArem0_nn hrem0_c hrem0_hm
    have hrem_eq : rem_gal τ = fullGalProj S.P.lo S.P.hi N K i rem_full := by
      dsimp only [rem_gal]
      rw [hAop_eq τ hτ Uτ, hsplit, add_sub_cancel_left]
      have hadd := fullGalProj_add_smul hP (K := K) hN hi1 hArem0_nn hBFΩ_nn hrem0_c (hF_src.cont τ hτ)
        hrem0_hm (hF_unif τ hτ) 1
      rw [one_smul] at hadd
      rw [← hadd]
      congr 1; funext p; dsimp only [rem_full]; ring
    have hrem_hm : HmLe (N : ℝ) S.P i rem_full (((i + 1 : ℕ) : ℝ) * (A_rem0 + |B_F| * lv.Omega lamf se 0)) :=
      hmLe_add_hl hP hArem0_nn hBFΩ_nn hrem0_hm (hF_unif τ hτ)
    rw [hrem_eq]
    exact ⟨(modeProj0_eq_fullGalProj hP hN hi1 (by positivity) hrem_c hrem_hm).symm,
      fun B hB => (modeProjB_eq_fullGalProj hP hN hi1 B hB (by positivity) hrem_c hrem_hm).symm⟩
  -- Weighted `L²` bounds on `U_I` and `F`:
  have hUI_w_L2 : (∫ p, wtdFn S.P (fullGalSynth N K i U_I) p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤ (Mφ * A₁) ^ 2 := by
    obtain ⟨hm, hsq⟩ := L2_sq_of_hmLe0 hP hN hA1 hUI_hm0
    calc _ ≤ Mφ ^ 2 * ∫ p, fullGalSynth N K i U_I p ^ 2 ∂(cylMeasure (N : ℝ) S.P) := wtdFn_L2_sq_le hP hMφ_pos.le hφ_bd hm
      _ ≤ Mφ ^ 2 * A₁ ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = (Mφ * A₁) ^ 2 := by ring
  have hF_w : ∀ s ∈ J, ContinuousOn (F s) (univ ×ˢ S.P.E) ∧
      HmLe (N : ℝ) S.P 0 (wtdFn S.P (F s)) ((Mφ * A₂) * lv.Omega lamf se s) := fun s hs => by
    refine ⟨hF_src.cont s hs, ?_⟩
    have h := wtdFn_hmLe0_of_hmLe0 hP hN hMφ_pos.le (mul_nonneg hA2 (exp_pos _).le) hφ_bd (hF_hm0 s hs)
    rw [← mul_assoc] at h; exact h
  -- Apply `mode_apriori_L2`:
  obtain ⟨hsol_bd, hran_bd⟩ := hMode (((le_max_left _ _).trans (le_max_left _ _)).trans hL) hLv hT hN hK hi2 hAp
    hε0 hε28 hOK hse hlamf U U_I U_lift α β F rem_gal (mul_nonneg hMφ_pos.le hA1) (mul_nonneg hMφ_pos.le hA2) hMrhs_nn
    hUI_w_L2 hUI_proj0 hUlift_eq hUlift_supp hU0_proj0 hF_w hrem_m hrem_bd hmild' hrem_proj
  have hCeq : C_low * lv.L ^ (24.5 : ℝ) * (Mφ * A₁ + Mφ * A₂) = C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂) := by
    rw [hCgal_eq]; ring
  constructor
  · intro s
    have h1 := hsol_bd s
    rw [hCeq] at h1
    have h2 : √(∫ p, wtdFn S.P (fullGalSynth N K i (U s)) p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤
        C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂) * lv.Omega lamf se s := by
      have hmul := mul_le_mul_of_nonneg_left h1 (exp_pos (lv.h lamf * ((s : ℝ) - se))).le
      have hcancel : exp (lv.h lamf * ((s : ℝ) - se)) * exp (-lv.h lamf * ((s : ℝ) - se)) = 1 := by
        rw [← exp_add, show lv.h lamf * ((s : ℝ) - se) + -lv.h lamf * ((s : ℝ) - se) = 0 by ring, exp_zero]
      calc _ = (exp (lv.h lamf * ((s : ℝ) - se)) * exp (-lv.h lamf * ((s : ℝ) - se))) *
            √(∫ p, wtdFn S.P (fullGalSynth N K i (U s)) p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) := by rw [hcancel, one_mul]
        _ = exp (lv.h lamf * ((s : ℝ) - se)) * (exp (-lv.h lamf * ((s : ℝ) - se)) *
            √(∫ p, wtdFn S.P (fullGalSynth N K i (U s)) p ^ 2 ∂(cylMeasure (N : ℝ) S.P))) := by ring
        _ ≤ exp (lv.h lamf * ((s : ℝ) - se)) * (C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂)) := hmul
        _ = C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂) * lv.Omega lamf se s := by unfold Level.Omega; ring
    have hw_c : ContinuousOn (wtdFn S.P (fullGalSynth N K i (U s))) (univ ×ˢ S.P.E) :=
      ((continuousOn_sign_snd hP).mul (hP.φ_smooth.continuous.comp continuous_snd).continuousOn).mul
        (fullGalSynth_continuousOn hP hi1 (U s))
    have hw_m : MemLp (wtdFn S.P (fullGalSynth N K i (U s))) 2 (cylMeasure (N : ℝ) S.P) := by
      have hK_c : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ S.P.E) := isCompact_Icc.prod (isCompact_symE hlo)
      obtain ⟨M0, hM0⟩ := hK_c.exists_bound_of_continuousOn (hw_c.mono (Set.prod_mono (subset_univ _) subset_rfl))
      have hcyl : cylMeasure (N : ℝ) S.P = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ S.P.E) := by
        unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have : IsFiniteMeasure (cylMeasure (N : ℝ) S.P) := isFiniteMeasure_cylMeas hlo
      refine MemLp.of_bound ?_ (max M0 0) ?_
      · rw [hcyl]; exact (hw_c.mono (Set.prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
          (measurableSet_Ioc.prod (measurableSet_symE hlo))
      · rw [hcyl]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
        exact (hM0 q ⟨⟨hq.1.1.le, hq.1.2⟩, hq.2⟩).trans (le_max_left _ _)
    have hΩs_nn : 0 ≤ lv.Omega lamf se s := (exp_pos _).le
    refine hmLe0_of_L2_sq hP hN (mul_nonneg (by positivity) hΩs_nn) hw_m ?_
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rwa [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq
  · rw [hCeq] at hran_bd
    have hL2_ran : (∫ p, ranP S lamf N Ap α β p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤
        (C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂)) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hran_bd 2
      rwa [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq
    have hran_hm := (ranP_L2_sq_and_hmLe0 hS hN hi1 hlamf hLpos hlamf_ge23
      (by positivity : 0 < (lv.L ^ 12)⁻¹)
      (by
        have hL2 : 2 ≤ lv.L := hLgal2.trans hL
        have h4 : (4 : ℝ) < lv.L ^ 12 := by
          have : (2 : ℝ) ^ 12 ≤ lv.L ^ 12 := pow_le_pow_left₀ (by norm_num) hL2 12
          norm_num at this; linarith
        rw [inv_lt_iff_one_lt_mul₀ (by positivity)]; linarith)
      hK hAp α β U_lift hUlift_eq hUlift_supp).2
    have hran_mem := (L2_sq_of_hmLe0 hP hN (by positivity) hran_hm).1
    exact hmLe0_of_L2_sq hP hN (by positivity) hran_mem hL2_ran

/-! ### Part 4: Finite-dimensional Galerkin shooting (`galerkin_terminal_exists_unique`)
and full-system uniqueness (`isTerminalSol_unique`) -/

/-- If `HmLe N S.P 0 (ranP S lamf N Ap α β) 0`, then `α n = 0 ∧ β n = 0` for every `n ∈ Ap`. -/
lemma ranP_zero_implies_coeff_zero {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {lv : Level} {lamf : ℝ} {N K r : ℕ} {Ap : Finset ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (hlamf : 0 < lamf) (hLpos : 0 < lv.L)
    (hlamf_ge : (2 / 3 : ℝ) * S.lamC ≤ lamf)
    (hμ0 : 0 < (lv.L ^ 12)⁻¹) (hμ : (lv.L ^ 12)⁻¹ < 1 / 4) (hK : 3 * N / 2 ≤ K)
    (hAp : ApStrict S lv lamf N Ap)
    (α β : ℕ → ℝ) (U_lift : FullGalH S.P.lo S.P.hi K r)
    (hUlift_eq : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → fullGalSynth N K r U_lift p = liftZ S lamf N Ap α β p)
    (hUlift_supp : U_lift.1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ Ap → U_lift.2 n = 0)
    (hran0 : HmLe (N : ℝ) S.P 0 (ranP S lamf N Ap α β) 0) :
    ∀ n ∈ Ap, α n = 0 ∧ β n = 0 := by
  have hP := hS.strip
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hpiN : 0 < π * (N : ℝ) := by positivity
  have hL2_0 : (∫ q, ranP S lamf N Ap α β q ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤ 0 := by
    simpa using (L2_sq_of_hmLe0 hP hN le_rfl hran0).2
  have hran_eq := (ranP_L2_sq_and_hmLe0 hS hN hr hlamf hLpos hlamf_ge hμ0 hμ hK hAp α β U_lift hUlift_eq hUlift_supp).1
  rw [hran_eq] at hL2_0
  let T := bandTFinset N (lv.L ^ 12)⁻¹
  let O := bandOposFinset N (lv.L ^ 12)⁻¹
  have hT_sub := bandTFinset_subset_Icc hN hμ0 hμ hK
  have hO_sub := bandOposFinset_subset_Icc (μ := (lv.L ^ 12)⁻¹) hK
  have hsum_le0 : ‖fullGalToModeVec hP K r T hT_sub U_lift‖ ^ 2 + ‖fullGalToModeVec hP K r O hO_sub U_lift‖ ^ 2 ≤ 0 := by
    nlinarith
  have hVT0 : fullGalToModeVec hP K r T hT_sub U_lift = 0 :=
    norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg ‖fullGalToModeVec hP K r O hO_sub U_lift‖]) (sq_nonneg _)))
  have hVO0 : fullGalToModeVec hP K r O hO_sub U_lift = 0 :=
    norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg ‖fullGalToModeVec hP K r T hT_sub U_lift‖]) (sq_nonneg _)))
  have hAp_TO := (apStrict_subset_T_union_Opos hS hN hLpos hlamf_ge hμ0 hμ hK hAp).1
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
  have hfromB : ∀ (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K), n ∈ B →
      fullGalToModeVec hP K r B hB U_lift = 0 → α n = 0 ∧ β n = 0 := fun B hB hnB hVB0 => by
    have hlift := (liftZ_fullGalToModeVec_projPlus hS hN hr hlamf hB hAp α β U_lift hUlift_eq).2 ⟨n, hnB⟩ hn hcr
    have hVn0 : fullGalToModeVec hP K r B hB U_lift ⟨n, hnB⟩ = 0 := by rw [hVB0]; rfl
    have h1 := hlift.1; have h2 := hlift.2.1
    rw [hVn0, map_zero] at h1 h2
    have hg1 : growCoordCLM hcr ((-β n) • critVecPlus hcr) = 0 := by rw [← h1]; simp
    have hg2 : growCoordCLM hcr ((α n) • critVecPlus hcr) = 0 := by rw [← h2]; simp
    rw [map_smul, smul_eq_mul, hgp, mul_one] at hg1 hg2
    exact ⟨hg2, by linarith⟩
  rcases Finset.mem_union.1 (hAp_TO hn) with hnT | hnO
  · exact hfromB T hT_sub hnT hVT0
  · exact hfromB O hO_sub hnO hVO0

private lemma galerkin_shooting_solve {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {lv : Level} {lamf : ℝ} {N K i : ℕ} {Ap : Finset ℕ}
    (hN : 1 ≤ N) (hi1 : 1 ≤ i) (hK : 3 * N / 2 ≤ K) (hLpos : 0 < lv.L)
    (hlamf : 0 < lamf) (hlamf_ge23 : (2 / 3 : ℝ) * S.lamC ≤ lamf)
    (hμ0 : 0 < (lv.L ^ 12)⁻¹) (hμ : (lv.L ^ 12)⁻¹ < 1 / 4)
    (hAp : ApStrict S lv lamf N Ap) (hse : lv.se lamf ≤ 0)
    (Aop : ℝ → FullGalH S.P.lo S.P.hi K i →L[ℝ] FullGalH S.P.lo S.P.hi K i)
    {M_A : ℝ} (hMA : 0 ≤ M_A)
    (hAop_bd : ∀ s ∈ Icc (lv.se lamf) 0, ‖Aop s‖ ≤ M_A)
    (hAop_sot : ∀ V : FullGalH S.P.lo S.P.hi K i,
      AEStronglyMeasurable (fun s => Aop s V) (volume.restrict (Icc (lv.se lamf) 0)))
    (liftMap : (ℕ → ℝ) → (ℕ → ℝ) → FullGalH S.P.lo S.P.hi K i)
    (hlift_lin : ∀ α β α' β' t,
      liftMap (fun n => α n + t * α' n) (fun n => β n + t * β' n) = liftMap α β + t • liftMap α' β')
    (hlift_eq : ∀ α β, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → fullGalSynth N K i (liftMap α β) p = liftZ S lamf N Ap α β p)
    (hlift_supp : ∀ α β, (liftMap α β).1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ Ap → (liftMap α β).2 n = 0)
    (hHom_zero : ∀ (U : C(Icc (lv.se lamf) 0, FullGalH S.P.lo S.P.hi K i)) (α β : ℕ → ℝ),
      (∀ s : Icc (lv.se lamf) 0, U s = liftMap α β + ∫ τ in (lv.se lamf)..(s : ℝ),
        (Aop τ (U (Set.projIcc (lv.se lamf) 0 hse τ)) + (0 : FullGalH S.P.lo S.P.hi K i))) →
      ProjEq S lamf N Ap (fullGalSynth N K i (U ⟨0, right_mem_Icc.mpr hse⟩)) (fun _ => 0) (fun _ => 0) →
      HmLe (N : ℝ) S.P 0 (ranP S lamf N Ap α β) 0)
    (U_I : FullGalH S.P.lo S.P.hi K i) (F : ℝ → ℝ × ℝ → ℝ)
    (hF_src : Src N S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F)
    (U_inh : C(Icc (lv.se lamf) 0, FullGalH S.P.lo S.P.hi K i))
    (hUinh_eq : ∀ s : Icc (lv.se lamf) 0, U_inh s = U_I + ∫ τ in (lv.se lamf)..(s : ℝ),
      (Aop τ (U_inh (Set.projIcc (lv.se lamf) 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ))) :
    ∃ (U : C(Icc (lv.se lamf) 0, FullGalH S.P.lo S.P.hi K i)) (α β : ℕ → ℝ),
      (∀ n ∉ Ap, α n = 0 ∧ β n = 0) ∧
      (∀ s : Icc (lv.se lamf) 0, U s = (U_I + liftMap α β) + ∫ τ in (lv.se lamf)..(s : ℝ),
        (Aop τ (U (Set.projIcc (lv.se lamf) 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ))) ∧
      ProjEq S lamf N Ap (fullGalSynth N K i (U ⟨0, right_mem_Icc.mpr hse⟩)) (fun _ => 0) (fun _ => 0) := by
  have hP := hS.strip
  let se := lv.se lamf
  let J := Icc se 0
  let extA : (Ap → ℝ × ℝ) → (ℕ → ℝ) := fun v n => if h : n ∈ Ap then (v ⟨n, h⟩).1 else 0
  let extB : (Ap → ℝ × ℝ) → (ℕ → ℝ) := fun v n => if h : n ∈ Ap then (v ⟨n, h⟩).2 else 0
  have hAp_sub : Ap ⊆ Finset.Icc 1 K := (apStrict_subset_T_union_Opos hS hN hLpos hlamf_ge23 hμ0 hμ hK hAp).2.2
  have hcr_Ap : ∀ n : Ap, S.IsCritical (lamf * (n.1 : ℝ) / (N : ℝ)) 0
      (S.zOf (lamf * (n.1 : ℝ) / (N : ℝ)) 0)
      (S.qOf (lamf * (n.1 : ℝ) / (N : ℝ)) 0)
      (S.pOf (lamf * (n.1 : ℝ) / (N : ℝ)) 0) := fun n => by
    have hh_pos : 0 < lv.h lamf := by unfold Level.h; positivity
    have hsig_pos : 0 < S.sigma (lamf * (n.1 : ℝ) / (N : ℝ)) 0 := lt_trans hh_pos ((hAp n.1).1 n.2).2
    have hcrit_ex : ∃ z' q' P', S.IsCritical (lamf * (n.1 : ℝ) / (N : ℝ)) 0 z' q' P' := by
      by_contra hno
      have hz0 : S.zOf (lamf * (n.1 : ℝ) / (N : ℝ)) 0 = 0 := by
        unfold Shear.zOf; exact dite_eq_right_iff.2 fun h => absurd h hno
      have hs0 : S.sigma (lamf * (n.1 : ℝ) / (N : ℝ)) 0 = 0 := by unfold Shear.sigma; rw [hz0, mul_zero]
      linarith
    exact S.isCritical_choice (lamf * (n.1 : ℝ) / (N : ℝ)) 0 hcrit_ex
  let evalProj : FullGalH S.P.lo S.P.hi K i →ₗ[ℝ] (Ap → ℝ × ℝ) :=
    { toFun := fun V n =>
        let Vn := fullGalToModeVec hP K i Ap hAp_sub V n
        (growCoordCLM (hcr_Ap n) (toPair12CLM hP Vn).ofLp.2,
         -growCoordCLM (hcr_Ap n) (toPair12CLM hP Vn).ofLp.1)
      map_add' := fun V W => by
        funext n; apply Prod.ext
        · change growCoordCLM (hcr_Ap n) (toPair12CLM hP (fullGalToModeVec hP K i Ap hAp_sub (V + W) n)).ofLp.2 = _
          rw [map_add, PiLp.add_apply, map_add, WithLp.ofLp_add, Prod.snd_add, map_add]; rfl
        · change -growCoordCLM (hcr_Ap n) (toPair12CLM hP (fullGalToModeVec hP K i Ap hAp_sub (V + W) n)).ofLp.1 = _
          rw [map_add, PiLp.add_apply, map_add, WithLp.ofLp_add, Prod.fst_add, map_add]; change _ = -_ + -_; ring
      map_smul' := fun t V => by
        funext n; apply Prod.ext
        · change growCoordCLM (hcr_Ap n) (toPair12CLM hP (fullGalToModeVec hP K i Ap hAp_sub (t • V) n)).ofLp.2 = _
          rw [map_smul, PiLp.smul_apply, map_smul, WithLp.ofLp_smul, Prod.smul_snd, map_smul]; rfl
        · change -growCoordCLM (hcr_Ap n) (toPair12CLM hP (fullGalToModeVec hP K i Ap hAp_sub (t • V) n)).ofLp.1 = _
          rw [map_smul, PiLp.smul_apply, map_smul, WithLp.ofLp_smul, Prod.smul_fst, map_smul]
          change -(t * _) = t * -_; ring }
  have hevalProj_eq : ∀ (V : FullGalH S.P.lo S.P.hi K i) (n : Ap),
      evalProj V n =
        (S.growRe (lamf * (n.1 : ℝ) / (N : ℝ)) (fcos N n.1 (fullGalSynth N K i V)) (fsin N n.1 (fullGalSynth N K i V)),
         S.growIm (lamf * (n.1 : ℝ) / (N : ℝ)) (fcos N n.1 (fullGalSynth N K i V)) (fsin N n.1 (fullGalSynth N K i V))) :=
    fun V n => by
      have hgr := growCoordCLM_fullGalToModeVec_eq_growReIm hS hN hi1 Ap hAp_sub V n hlamf (hcr_Ap n)
      apply Prod.ext
      · exact hgr.2
      · change -growCoordCLM (hcr_Ap n) (toPair12CLM hP (fullGalToModeVec hP K i Ap hAp_sub V n)).ofLp.1 = _
        rw [hgr.1, neg_neg]
  have hhom_ex : ∀ v : Ap → ℝ × ℝ,
      ∃! U : C(Icc se 0, FullGalH S.P.lo S.P.hi K i),
        ∀ s : Icc se 0, U s = liftMap (extA v) (extB v) + ∫ τ in se..(s : ℝ),
          (Aop τ (U (Set.projIcc se 0 hse τ)) + (0 : FullGalH S.P.lo S.P.hi K i)) := fun v =>
    linear_banach_ode_sot_exists_unique hse (left_mem_Icc.mpr hse) hMA le_rfl Aop (fun _ => 0)
      hAop_sot aestronglyMeasurable_const hAop_bd (fun _ _ => by simp) (liftMap (extA v) (extB v))
  let Uhom : (Ap → ℝ × ℝ) → C(Icc se 0, FullGalH S.P.lo S.P.hi K i) := fun v => (hhom_ex v).choose
  have hUhom_eq : ∀ v (s : Icc se 0), Uhom v s = liftMap (extA v) (extB v) + ∫ τ in se..(s : ℝ),
      (Aop τ (Uhom v (Set.projIcc se 0 hse τ)) + (0 : FullGalH S.P.lo S.P.hi K i)) := fun v => (hhom_ex v).choose_spec.1
  have hUhom_lin : ∀ v w (t : ℝ), Uhom (v + t • w) = Uhom v + t • Uhom w := fun v w t => by
    have hinit : liftMap (extA (v + t • w)) (extB (v + t • w)) =
        liftMap (extA v) (extB v) + t • liftMap (extA w) (extB w) := by
      have ha : extA (v + t • w) = fun n => extA v n + t * extA w n := by
        funext n; dsimp only [extA]; split_ifs <;> simp
      have hb : extB (v + t • w) = fun n => extB v n + t * extB w n := by
        funext n; dsimp only [extB]; split_ifs <;> simp
      rw [ha, hb, hlift_lin]
    refine linear_banach_ode_sot_linear hse (left_mem_Icc.mpr hse) hMA le_rfl le_rfl Aop
      (fun _ => 0) (fun _ => 0) t hAop_sot aestronglyMeasurable_const aestronglyMeasurable_const
      hAop_bd (fun _ _ => by simp) (fun _ _ => by simp)
      (liftMap (extA v) (extB v)) (liftMap (extA w) (extB w)) (Uhom v) (Uhom w) (Uhom (v + t • w))
      (hUhom_eq v) (hUhom_eq w) (fun s => by rw [← hinit]; simpa using hUhom_eq (v + t • w) s)
  let Ψ : (Ap → ℝ × ℝ) →ₗ[ℝ] (Ap → ℝ × ℝ) :=
    { toFun := fun v => evalProj (Uhom v ⟨0, right_mem_Icc.mpr hse⟩)
      map_add' := fun v w => by
        have h := hUhom_lin v w 1; rw [one_smul, one_smul] at h
        change evalProj (Uhom (v + w) ⟨0, right_mem_Icc.mpr hse⟩) = _
        rw [h]; exact map_add evalProj _ _
      map_smul' := fun t v => by
        have h0 : Uhom 0 = 0 := by
          have h1 := hUhom_lin 0 0 1; rw [one_smul, one_smul, add_zero] at h1
          have h2 : Uhom 0 + (0 : C(Icc se 0, FullGalH S.P.lo S.P.hi K i)) = Uhom 0 + Uhom 0 := by
            rw [add_zero]; exact h1
          exact (add_left_cancel h2).symm
        have h := hUhom_lin 0 v t; rw [zero_add, h0, zero_add] at h
        change evalProj (Uhom (t • v) ⟨0, right_mem_Icc.mpr hse⟩) = _
        rw [h]; exact map_smul evalProj t _ }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro v hv0
    have hU0_proj : ProjEq S lamf N Ap (fullGalSynth N K i (Uhom v ⟨0, right_mem_Icc.mpr hse⟩))
        (fun _ => 0) (fun _ => 0) := fun n hn => by
      have h1 : evalProj (Uhom v ⟨0, right_mem_Icc.mpr hse⟩) ⟨n, hn⟩ = (0, 0) := congrFun hv0 ⟨n, hn⟩
      rw [hevalProj_eq] at h1
      exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
    have hran0 := hHom_zero (Uhom v) (extA v) (extB v) (hUhom_eq v) hU0_proj
    have hcoeff0 := ranP_zero_implies_coeff_zero hS hN hi1 hlamf hLpos hlamf_ge23 hμ0 hμ hK hAp
      (extA v) (extB v) (liftMap (extA v) (extB v)) (hlift_eq _ _) (hlift_supp _ _) hran0
    funext ⟨n, hn⟩
    obtain ⟨ha0, hb0⟩ := hcoeff0 n hn
    dsimp only [extA, extB] at ha0 hb0
    rw [dite_eq_left hn] at ha0 hb0
    exact Prod.ext ha0 hb0
  have hΨ_surj : Function.Surjective Ψ := LinearMap.injective_iff_surjective.1 hΨ_inj
  obtain ⟨v, hv_eq⟩ := hΨ_surj (-evalProj (U_inh ⟨0, right_mem_Icc.mpr hse⟩))
  let U : C(Icc se 0, FullGalH S.P.lo S.P.hi K i) := U_inh + Uhom v
  let α : ℕ → ℝ := extA v
  let β : ℕ → ℝ := extB v
  obtain ⟨B_F, hBF_hm⟩ := hF_src.bdd
  have hh_pos : 0 < lv.h lamf := by unfold Level.h; positivity
  have hΩ_le : ∀ s ∈ J, lv.Omega lamf se s ≤ lv.Omega lamf se 0 := fun s hs => by
    unfold Level.Omega; exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hh_pos.le)
  have hF_unif : ∀ s ∈ J, HmLe (N : ℝ) S.P i (F s) (|B_F| * lv.Omega lamf se 0) := fun s hs => by
    have hΩ_nn : 0 ≤ lv.Omega lamf se s := (exp_pos _).le
    refine hmLeRaw_mono_bound (abs_nonneg (B_F * lv.Omega lamf se s))
      (by rw [abs_mul, abs_of_nonneg hΩ_nn]; exact mul_le_mul_of_nonneg_left (hΩ_le s hs) (abs_nonneg B_F))
      ⟨(hBF_hm s hs).1, by rw [sq_abs]; exact (hBF_hm s hs).2⟩
  have hBFΩ_nn : 0 ≤ |B_F| * lv.Omega lamf se 0 := mul_nonneg (abs_nonneg _) (exp_pos _).le
  obtain ⟨C_ext, hCext_pos, hExt⟩ := fullGalProj_props hP i hi1
  let M_F : ℝ := (√C_ext / √(π * (N : ℝ))) * (|B_F| * lv.Omega lamf se 0)
  have hF_proj_m : AEStronglyMeasurable (fun τ => fullGalProj S.P.lo S.P.hi N K i (F τ)) (volume.restrict J) :=
    aestronglyMeasurable_fullGalProj hP hN hi1 measurableSet_Icc hBFΩ_nn
      (fun s hs => hF_src.cont s hs) hF_unif (fun p hp => hF_src.meas p hp)
  have hF_proj_bd : ∀ τ ∈ J, ‖fullGalProj S.P.lo S.P.hi N K i (F τ)‖ ≤ M_F := fun τ hτ =>
    (hExt (K := K) hN hBFΩ_nn (hF_src.cont τ hτ) (hF_unif τ hτ)).2.2.2
  have hU_mild : ∀ s : Icc se 0, U s = (U_I + liftMap α β) + ∫ τ in se..(s : ℝ),
      (Aop τ (U (Set.projIcc se 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ)) := by
    intro s
    have hint1 : IntervalIntegrable (fun τ => Aop τ (U_inh (Set.projIcc se 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ))
        volume se (s : ℝ) := by
      have h1 := aestronglyMeasurable_sot_apply hse hMA Aop hAop_sot hAop_bd U_inh
      have hiA : IntegrableOn (fun τ => Aop τ (U_inh (Set.projIcc se 0 hse τ))) J volume := by
        refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_A * ‖U_inh‖)).mono' h1 ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
        exact ((Aop τ).le_opNorm _).trans (mul_le_mul (hAop_bd τ hτ) (ContinuousMap.norm_coe_le_norm U_inh _) (norm_nonneg _) hMA)
      have hiF : IntegrableOn (fun τ => fullGalProj S.P.lo S.P.hi N K i (F τ)) J volume := by
        refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_F)).mono' hF_proj_m ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact hF_proj_bd τ hτ
      exact ((hiA.add hiF).mono_set (uIcc_subset_Icc (left_mem_Icc.mpr hse) s.2)).intervalIntegrable
    have hint2 : IntervalIntegrable (fun τ => Aop τ (Uhom v (Set.projIcc se 0 hse τ)) + (0 : FullGalH S.P.lo S.P.hi K i))
        volume se (s : ℝ) := by
      have h1 := aestronglyMeasurable_sot_apply hse hMA Aop hAop_sot hAop_bd (Uhom v)
      have hiA : IntegrableOn (fun τ => Aop τ (Uhom v (Set.projIcc se 0 hse τ)) + 0) J volume := by
        refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_A * ‖Uhom v‖)).mono' (by simpa using h1) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
        rw [add_zero]
        exact ((Aop τ).le_opNorm _).trans (mul_le_mul (hAop_bd τ hτ) (ContinuousMap.norm_coe_le_norm (Uhom v) _) (norm_nonneg _) hMA)
      exact (hiA.mono_set (uIcc_subset_Icc (left_mem_Icc.mpr hse) s.2)).intervalIntegrable
    change U_inh s + Uhom v s = _
    rw [hUinh_eq s, hUhom_eq v s, add_add_add_comm, ← intervalIntegral.integral_add hint1 hint2]
    congr 1; refine intervalIntegral.integral_congr fun τ _ => ?_
    change (Aop τ (U_inh (Set.projIcc se 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ)) +
        (Aop τ (Uhom v (Set.projIcc se 0 hse τ)) + 0) =
      Aop τ (U_inh (Set.projIcc se 0 hse τ) + Uhom v (Set.projIcc se 0 hse τ)) + fullGalProj S.P.lo S.P.hi N K i (F τ)
    rw [map_add]; abel
  have hU0_proj : ProjEq S lamf N Ap (fullGalSynth N K i (U ⟨0, right_mem_Icc.mpr hse⟩))
      (fun _ => 0) (fun _ => 0) := fun n hn => by
    have hev : evalProj (U ⟨0, right_mem_Icc.mpr hse⟩) = 0 := by
      change evalProj (U_inh ⟨0, right_mem_Icc.mpr hse⟩ + Uhom v ⟨0, right_mem_Icc.mpr hse⟩) = 0
      rw [map_add]
      change evalProj (U_inh ⟨0, right_mem_Icc.mpr hse⟩) + Ψ v = 0
      rw [hv_eq, add_neg_cancel]
    have h1 := congrFun hev ⟨n, hn⟩
    rw [hevalProj_eq] at h1
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  exact ⟨U, α, β, fun n hn => by dsimp only [α, β, extA, extB]; rw [dite_eq_right hn, dite_eq_right hn]; exact ⟨rfl, rfl⟩,
    hU_mild, hU0_proj⟩

/-- **Finite-dimensional Galerkin two-point BVP existence, uniqueness, and uniform-in-`K`
`(e:terminallow)` bounds (`sqg.tex` §10.2, lines 1963–2075):**
for every `K ≥ 3 N / 2`, `i ∈ {m - 1, m}` (`8 ≤ m`), initial datum `U_I` with `ProjEq ... 0 0`,
and source `F` (`Src N S.P i J Ω F`), constructs the unique `(U, α, β)` (with `α, β = 0` outside `Ap`)
solving the Galerkin mild ODE with initial datum `U_I + liftMap α β` and terminal condition
`ProjEq S lamf N Ap (fullGalSynth (U 0)) 0 0`, satisfying the uniform-in-`K` `(e:terminallow)` bounds! -/
theorem galerkin_terminal_exists_unique (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (m : ℕ) (hm : 8 ≤ m) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C_gal L_gal : ℝ, 1 ≤ C_gal ∧ 2 ≤ L_gal ∧
      ∀ {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {N K i : ℕ} {Ap : Finset ℕ} {rf : LateRefData} {ε : ℝ},
        L_gal ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv →
        1 ≤ N → 3 * N / 2 ≤ K → (i = m - 1 ∨ i = m) → ApStrict S lv lamf N Ap →
        0 ≤ ε → ε ≤ 1 / lv.L ^ 28 →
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
                HmLe (N : ℝ) S.P 0 (ranP S lamf N Ap α β) (C_gal * lv.L ^ (24.5 : ℝ) * (A₁ + A₂))) := by
  have hP := hS.strip
  have hσ : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨C_gal, L_ap, hCgal1, hLap2, hApriori⟩ := galerkin_apriori_L2 ϱ hS m hm C₀ hC₀
  obtain ⟨L_ivp, hLivp2, hIVP⟩ := fullGal_lateIVP_exists_unique ϱ hS m hm C₀
  obtain ⟨L_lift1, hLift1⟩ := exists_liftZGal hS (m - 1) (by omega)
  obtain ⟨L_lift2, hLift2⟩ := exists_liftZGal hS m (by omega)
  obtain ⟨L_lam, hLam⟩ := tuned_lamf_ge_two_thirds hS
  obtain ⟨L_gal, hLgal_eq⟩ : ∃ x : ℝ, x = max (max (max L_ap L_ivp) (max L_lift1 L_lift2)) (max L_lam 2) := ⟨_, rfl⟩
  have hLgal2 : 2 ≤ L_gal := by rw [hLgal_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hLgal_ap : L_ap ≤ L_gal := by rw [hLgal_eq]; exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hLgal_ivp : L_ivp ≤ L_gal := by rw [hLgal_eq]; exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hLgal_l1 : L_lift1 ≤ L_gal := by rw [hLgal_eq]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hLgal_l2 : L_lift2 ≤ L_gal := by rw [hLgal_eq]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hLgal_lam : L_lam ≤ L_gal := by rw [hLgal_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨C_gal, L_gal, hCgal1, hLgal2, ?_⟩
  intro lv lamf q Pv N K i Ap rf ε hL hLv hT hN hK hi hAp hε0 hε28 hOK
  have hi1 : 1 ≤ i := by omega
  have hL2 : 2 ≤ lv.L := hLgal2.trans hL
  have hLpos : 0 < lv.L := by linarith
  have hlamf_ge23 : (2 / 3 : ℝ) * S.lamC ≤ lamf := hLam.2 (hLgal_lam.trans hL) hT
  have hlamf : 0 < lamf := by linarith
  have hμ0 : 0 < (lv.L ^ 12)⁻¹ := by positivity
  have hμ : (lv.L ^ 12)⁻¹ < 1 / 4 := by
    have h4 : (4 : ℝ) < lv.L ^ 12 := by
      have : (2 : ℝ) ^ 12 ≤ lv.L ^ 12 := pow_le_pow_left₀ (by norm_num) hL2 12
      norm_num at this; linarith
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)]; linarith
  obtain ⟨Aop, M_A, hMA, hAop_bd, hAop_sot, hAop_eq, hSolve⟩ :=
    hIVP (hLgal_ivp.trans hL) hLv hT hN hK hi hε0 hOK
  have hlift_ex : ∃ liftMap : (ℕ → ℝ) → (ℕ → ℝ) → FullGalH S.P.lo S.P.hi K i,
      (∀ α β α' β' t,
        liftMap (fun n => α n + t * α' n) (fun n => β n + t * β' n) = liftMap α β + t • liftMap α' β') ∧
      (∀ α β, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → fullGalSynth N K i (liftMap α β) p = liftZ S lamf N Ap α β p) ∧
      (∀ α β, (liftMap α β).1 = 0 ∧ ∀ n : {n : ℕ // n ∈ Finset.Icc 1 K}, n.1 ∉ Ap → (liftMap α β).2 n = 0) := by
    rcases hi with rfl | rfl
    · exact hLift1 (hLgal_l1.trans hL) hLv hT hN hAp hK
    · exact hLift2 (hLgal_l2.trans hL) hLv hT hN hAp hK
  obtain ⟨liftMap, hlift_lin, hlift_eq, hlift_supp⟩ := hlift_ex
  have hF0_src : Src N S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) (fun _ _ => 0) :=
    { per := fun _ _ _ => rfl
      cont := fun _ _ => continuousOn_const
      meas := fun _ _ => aestronglyMeasurable_const
      bdd := ⟨0, fun _ _ => ⟨integrable_zero _ _ _, by unfold hmSq weakL2; simp⟩⟩ }
  obtain ⟨hse, _⟩ := hSolve 0 (fun _ _ => 0) hF0_src
  have hF0_proj : fullGalProj S.P.lo S.P.hi N K i (fun _ => (0 : ℝ)) = 0 := fullGalProj_zero_hl hP hi1
  have h0_hm : HmLe (N : ℝ) S.P 0 (fullGalSynth N K i (0 : FullGalH S.P.lo S.P.hi K i)) 0 := by
    have hae : fullGalSynth N K i (0 : FullGalH S.P.lo S.P.hi K i) =ᵐ[cylMeasure (N : ℝ) S.P] fun _ => 0 := by
      have hcyl : cylMeasure (N : ℝ) S.P = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ S.P.E) := by
        unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      rw [hcyl]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hP.lo_pos))] with p hp
      exact fullGalSynth_zero hP.lo_pos hi1 hp.2
    refine ⟨(integrable_zero _ _ _).congr hae.symm, ?_⟩
    unfold hmSq
    have h0 : ∀ p' q' : ℕ, weakL2Raw (N : ℝ) S.P.lo S.P.hi p' q'
        (fullGalSynth N K i (0 : FullGalH S.P.lo S.P.hi K i)) = 0 := fun p' q' => by
      unfold weakL2Raw
      have hi0 : ∀ ψ : ℝ × ℝ → ℝ,
          (∫ q, fullGalSynth N K i (0 : FullGalH S.P.lo S.P.hi K i) q * dxyRaw p' q' ψ q ∂cylMeas (N : ℝ) S.P.lo S.P.hi) = 0 :=
        fun ψ => by rw [integral_congr_ae (by filter_upwards [hae] with q hq; rw [hq, zero_mul]), integral_zero]
      simp [hi0]
    simp_rw [weakL2_eq_raw, h0]; simp
  have h0_proj : ProjEq S lamf N Ap (fullGalSynth N K i (0 : FullGalH S.P.lo S.P.hi K i))
      (fun _ => 0) (fun _ => 0) := fun n hn => by
    have hfc0 : ∀ y ∈ S.P.E, fcos N n (fullGalSynth N K i (0 : FullGalH S.P.lo S.P.hi K i)) y = 0 := fun y hy => by
      unfold fcos; rw [show (fun x => fullGalSynth N K i (0 : FullGalH S.P.lo S.P.hi K i) (x, y) * cos ((n : ℝ) * x / N)) = fun _ => 0 from
        funext fun x => by rw [fullGalSynth_zero hP.lo_pos hi1 (q := (x, y)) hy, zero_mul], intervalIntegral.integral_zero, mul_zero]
    have hfs0 : ∀ y ∈ S.P.E, fsin N n (fullGalSynth N K i (0 : FullGalH S.P.lo S.P.hi K i)) y = 0 := fun y hy => by
      unfold fsin; rw [show (fun x => fullGalSynth N K i (0 : FullGalH S.P.lo S.P.hi K i) (x, y) * sin ((n : ℝ) * x / N)) = fun _ => 0 from
        funext fun x => by rw [fullGalSynth_zero hP.lo_pos hi1 (q := (x, y)) hy, zero_mul], intervalIntegral.integral_zero, mul_zero]
    have hzero_int : ∀ (w g : ℝ → ℝ), (∀ y ∈ S.P.E, g y = 0) → (∫ y in S.P.E, w y * g y) = 0 := fun w g hg => by
      change (∫ y in symE S.P.lo S.P.hi, w y * g y) = 0
      rw [setIntegral_congr_fun (measurableSet_symE hP.lo_pos) fun y hy => by rw [hg y hy, mul_zero], integral_zero]
    unfold Shear.growRe Shear.growIm Shear.pairP Shear.pairQ
    rw [hzero_int _ _ hfc0, hzero_int _ _ hfs0, hzero_int _ _ hfs0, hzero_int _ _ hfc0]; simp
  refine ⟨hse, Aop, M_A, liftMap, hMA, hAop_bd, hAop_sot, hAop_eq, hlift_lin, hlift_eq, hlift_supp, ?_⟩
  intro U_I F hUI_proj0 hF_src
  obtain ⟨_, U_inh, hUinh_eq, _⟩ := hSolve U_I F hF_src
  obtain ⟨U, α, β, hsupp, hU_mild, hU0_proj⟩ := galerkin_shooting_solve hS hN hi1 hK hLpos hlamf hlamf_ge23 hμ0 hμ hAp
    hse Aop hMA hAop_bd hAop_sot liftMap hlift_lin hlift_eq hlift_supp
    (fun U' α' β' hU'_m hU'_p => by
      have hres := hApriori (hLgal_ap.trans hL) hLv hT hN hK hi hAp hε0 hε28 hOK hse Aop hMA hAop_bd hAop_sot hAop_eq
        U' 0 (liftMap α' β') α' β' (fun _ _ => 0) le_rfl le_rfl h0_hm h0_proj (hlift_eq α' β') (hlift_supp α' β')
        hU'_p hF0_src (fun _ _ => ⟨integrable_zero _ _ _, by unfold hmSq weakL2; simp⟩)
        (fun s => by rw [zero_add, hU'_m s]; congr 1; exact intervalIntegral.integral_congr fun τ _ => by rw [hF0_proj])
      simpa using hres.2)
    U_I F hF_src U_inh hUinh_eq
  refine ⟨U, α, β, hsupp, hU_mild, hU0_proj, ?_⟩
  intro A₁ A₂ hA1 hA2 hUI_hm0 hF_hm0
  exact hApriori (hLgal_ap.trans hL) hLv hT hN hK hi hAp hε0 hε28 hOK hse Aop hMA hAop_bd hAop_sot hAop_eq
    U U_I (liftMap α β) α β F hA1 hA2 hUI_hm0 hUI_proj0 (hlift_eq α β) (hlift_supp α β)
    hU0_proj hF_src hF_hm0 hU_mild

/-! ### Part 5: Full-system uniqueness (`isTerminalSol_unique`) via `K → ∞` Galerkin projection -/

private lemma tsum_compl_range_eq (K : ℕ) (f : ℕ → ℝ) (hf : Summable f) :
    (∑' n : ℕ, f n) - (∑ n ∈ Finset.range (K + 1), f n) =
      ∑' n : ℕ, if n ∈ Finset.range (K + 1) then (0 : ℝ) else f n := by
  have h1 : Summable (fun n : ℕ => if n ∈ Finset.range (K + 1) then f n else 0) :=
    summable_of_ne_finset_zero (s := Finset.range (K + 1)) fun n hn => by simp [hn]
  have h2 : Summable (fun n : ℕ => if n ∈ Finset.range (K + 1) then 0 else f n) :=
    (hf.sub h1).congr fun n => by by_cases hn : n ∈ Finset.range (K + 1) <;> simp [hn]
  have hsplit : (∑' n : ℕ, f n) =
      (∑' n : ℕ, if n ∈ Finset.range (K + 1) then f n else 0) +
      (∑' n : ℕ, if n ∈ Finset.range (K + 1) then 0 else f n) := by
    rw [← h1.tsum_add h2]
    exact tsum_congr fun n => by by_cases hn : n ∈ Finset.range (K + 1) <;> simp [hn]
  have hfin : (∑' n : ℕ, if n ∈ Finset.range (K + 1) then f n else 0) = ∑ n ∈ Finset.range (K + 1), f n :=
    (tsum_eq_sum (s := Finset.range (K + 1)) fun n hn => by simp [hn]).trans
      (Finset.sum_congr rfl fun n hn => by simp [hn])
  linarith

private lemma cyl_fourier_gNorm_bound {P : Profile} (hP : P.IsStrip) {N : ℕ} (hN : 1 ≤ N)
    {g : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hg_c : ContinuousOn g (univ ×ˢ P.E)) (hg_hm : HmLe (N : ℝ) P 3 g A)
    {y : ℝ} (hy : y ∈ P.E) :
    let c1 : ℝ := (P.hi - P.lo)⁻¹ * √(P.hi - P.lo) + √(P.hi - P.lo)
    ∃ gNorm : ℕ → ℝ, (∀ n : ℕ, 0 ≤ gNorm n) ∧ gNorm 0 = 0 ∧
      (∀ n : ℕ, 1 ≤ n → |cylModeC N g n y| + |cylModeS N g n y| ≤ gNorm n) ∧
      (∀ d : ℕ, d ≤ 1 →
        Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ d * gNorm n) ∧
        (∑' n : ℕ, if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ d * gNorm n) ≤ 2 * √2 * c1 * A) := by
  intro c1
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hLpos : 0 < P.hi - P.lo := sub_pos.2 hlt
  have hc1_nn : 0 ≤ c1 := by dsimp only [c1]; positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  obtain ⟨u₀, u, v, _, _, huv_info, hi0_bd, hi1_bd⟩ :=
    exists_H1D_modes_of_hmLeJ (N := N) (m := 3) (J := 3) hN hlo hlt hA hg_c hg_hm
  let gNorm : ℕ → ℝ := fun n =>
    if n = 0 then 0
    else c1 * ((‖H1D.derivL2CLM hlo hlt (min 3 3) 0 (u n)‖ + ‖H1D.derivL2CLM hlo hlt (min 3 3) 0 (v n)‖) +
               (‖H1D.derivL2CLM hlo hlt (min 3 3) 1 (u n)‖ + ‖H1D.derivL2CLM hlo hlt (min 3 3) 1 (v n)‖))
  have hpart : ∀ d j : ℕ, d + j ≤ 2 →
      Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ d *
        (‖H1D.derivL2CLM hlo hlt (min 3 3) j (u n)‖ + ‖H1D.derivL2CLM hlo hlt (min 3 3) j (v n)‖)) ∧
      (∑' n : ℕ, if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ d *
        (‖H1D.derivL2CLM hlo hlt (min 3 3) j (u n)‖ + ‖H1D.derivL2CLM hlo hlt (min 3 3) j (v n)‖)) ≤ √2 * A := fun d j hdj => by
    have h0_s : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ (2 * d) *
        (‖H1D.derivL2CLM hlo hlt (min 3 3) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min 3 3) j (v n)‖ ^ 2)) ∧
        (π * N) * (∑' n : ℕ, if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ (2 * d) *
          (‖H1D.derivL2CLM hlo hlt (min 3 3) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min 3 3) j (v n)‖ ^ 2)) ≤ A ^ 2 := by
      cases d with
      | zero =>
        obtain ⟨hs, hle⟩ := hi0_bd j (by omega)
        have hnn : 0 ≤ (2 * π * N) * ‖H1D.derivL2CLM hlo hlt (min 3 3) j u₀‖ ^ 2 := by positivity
        exact ⟨by simpa using hs, by simpa using (show (π * N) * _ ≤ A ^ 2 by linarith)⟩
      | succ d' => exact hi1_bd (d' + 1) j (by omega) (by omega) (by omega)
    have h1_s := hi1_bd (d + 1) j (by omega) (by omega) (by omega)
    exact weighted_l1_of_weighted_l2 hN d hA (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      h0_s.1 h1_s.1 h0_s.2 h1_s.2
  refine ⟨gNorm, fun n => by dsimp only [gNorm]; split_ifs; exact le_rfl; positivity, by simp [gNorm], ?_, ?_⟩
  · intro n hn
    have hn0 : n ≠ 0 := by omega
    obtain ⟨hc_eq, hs_eq⟩ := (huv_info n hn).2.2 (by omega) y hy
    have hbu := H1D_abs_derivRep_le_L2 hlo hlt (min 3 3) (u n) (by omega : 0 < min 3 3) hy
    have hbv := H1D_abs_derivRep_le_L2 hlo hlt (min 3 3) (v n) (by omega : 0 < min 3 3) hy
    rw [hc_eq] at hbu; rw [hs_eq] at hbv
    dsimp only [gNorm]; rw [ite_eq_right hn0]
    have hc1_1 : (P.hi - P.lo)⁻¹ * √(P.hi - P.lo) ≤ c1 := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hc1_2 : √(P.hi - P.lo) ≤ c1 := le_add_of_nonneg_left (by positivity)
    have hu1 : |cylModeC N g n y| ≤ c1 * (‖H1D.derivL2CLM hlo hlt (min 3 3) 0 (u n)‖ +
        ‖H1D.derivL2CLM hlo hlt (min 3 3) 1 (u n)‖) := by
      calc |cylModeC N g n y| ≤ _ := hbu
        _ ≤ c1 * ‖H1D.derivL2CLM hlo hlt (min 3 3) 0 (u n)‖ + c1 * ‖H1D.derivL2CLM hlo hlt (min 3 3) 1 (u n)‖ :=
            add_le_add (mul_le_mul_of_nonneg_right hc1_1 (norm_nonneg _)) (mul_le_mul_of_nonneg_right hc1_2 (norm_nonneg _))
        _ = _ := by ring
    have hv1 : |cylModeS N g n y| ≤ c1 * (‖H1D.derivL2CLM hlo hlt (min 3 3) 0 (v n)‖ +
        ‖H1D.derivL2CLM hlo hlt (min 3 3) 1 (v n)‖) := by
      calc |cylModeS N g n y| ≤ _ := hbv
        _ ≤ c1 * ‖H1D.derivL2CLM hlo hlt (min 3 3) 0 (v n)‖ + c1 * ‖H1D.derivL2CLM hlo hlt (min 3 3) 1 (v n)‖ :=
            add_le_add (mul_le_mul_of_nonneg_right hc1_1 (norm_nonneg _)) (mul_le_mul_of_nonneg_right hc1_2 (norm_nonneg _))
        _ = _ := by ring
    linarith
  · intro d hd
    obtain ⟨hs0, hb0⟩ := hpart d 0 (by omega)
    obtain ⟨hs1, hb1⟩ := hpart d 1 (by omega)
    have heq : (fun n : ℕ => if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ d * gNorm n) =
        fun n : ℕ => c1 * ((if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ d *
          (‖H1D.derivL2CLM hlo hlt (min 3 3) 0 (u n)‖ + ‖H1D.derivL2CLM hlo hlt (min 3 3) 0 (v n)‖)) +
          (if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ d *
          (‖H1D.derivL2CLM hlo hlt (min 3 3) 1 (u n)‖ + ‖H1D.derivL2CLM hlo hlt (min 3 3) 1 (v n)‖))) := by
      ext n; dsimp only [gNorm]; split_ifs <;> ring
    rw [heq]
    refine ⟨(hs0.add hs1).mul_left c1, ?_⟩
    rw [tsum_mul_left, hs0.tsum_add hs1]
    calc c1 * ((∑' n, _) + (∑' n, _)) ≤ c1 * (√2 * A + √2 * A) := mul_le_mul_of_nonneg_left (add_le_add hb0 hb1) hc1_nn
      _ = 2 * √2 * c1 * A := by ring

/-- Uniform pointwise `O(N / K)` Fourier tail bound for any `PerX N`, `ContinuousOn`, `HmLe 3` function:
`|g p - fullGalSynth N K 2 (fullGalProj N K 2 g) p| ≤ 2 √2 c₁ * ((N : ℝ) / K) * A` for `p.2 ∈ P.E`. -/
lemma fullGal_tail_abs_le {P : Profile} (hP : P.IsStrip) {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    {g : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hg_per : PerX (N : ℝ) g) (hg_c : ContinuousOn g (univ ×ˢ P.E)) (hg_hm : HmLe (N : ℝ) P 3 g A) :
    let c1 : ℝ := (P.hi - P.lo)⁻¹ * √(P.hi - P.lo) + √(P.hi - P.lo)
    ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      |g p - fullGalSynth N K 2 (fullGalProj P.lo P.hi N K 2 g) p| ≤
        2 * √2 * c1 * ((N : ℝ) / (K : ℝ)) * A := by
  intro c1 p hp
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (by omega)
  obtain ⟨gNorm, hgN_nn, hgN0, hpt_mode, hgN_sum⟩ := cyl_fourier_gNorm_bound hP hN hA hg_c hg_hm hp
  have hg_y_c : Continuous (fun x => g (x, p.2)) :=
    continuousOn_univ.1 (hg_c.comp ((continuous_id.prodMk continuous_const).continuousOn (s := univ)) fun x _ => ⟨trivial, hp⟩)
  have hg_y_per : Function.Periodic (fun x => g (x, p.2)) (2 * π * N) := fun x => hg_per (x, p.2)
  have hgNorm_sum0 : Summable gNorm :=
    (hgN_sum 0 (by omega)).1.congr fun n => by by_cases hn : n = 0 <;> simp [hn, hgN0]
  have hsum_abs : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else |cylModeC N g n p.2| + |cylModeS N g n p.2|) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by
      by_cases hn : n = 0
      · simp [hn, hgN0]
      · simp only [hn, ↓reduceIte]; exact hpt_mode n (by omega)) hgNorm_sum0
  have ha_sum : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else |cylModeC N g n p.2|) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by
      split_ifs; exact le_rfl; linarith [abs_nonneg (cylModeS N g n p.2)]) hsum_abs
  have hb_sum : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else |cylModeS N g n p.2|) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by
      split_ifs; exact le_rfl; linarith [abs_nonneg (cylModeC N g n p.2)]) hsum_abs
  have hhas := hasSum_cyl_fourier_of_summable hN hg_y_c hg_y_per ha_sum hb_sum p.1
  obtain ⟨_, _, hExt2⟩ := fullGalProj_props hP 2 (by omega)
  obtain ⟨he0, hecs, _, _⟩ := hExt2 (K := K) hN hA hg_c (hmLeRaw_mono_order (by omega) hg_hm)
  have hsyn_eq : fullGalSynth N K 2 (fullGalProj P.lo P.hi N K 2 g) p =
      ∑ n ∈ Finset.range (K + 1),
        (if n = 0 then cylMode0 N g p.2
         else cylModeC N g n p.2 * cos ((n : ℝ) * p.1 / N) + cylModeS N g n p.2 * sin ((n : ℝ) * p.1 / N)) := by
    have hsplit : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), ite_eq_left rfl]
    unfold fullGalSynth trigSumH1D
    have h0_eq : H1D.derivRep P.lo P.hi 2 (fullGalProj P.lo P.hi N K 2 g).1 0 p.2 = cylMode0 N g p.2 := by
      rw [he0 p.2 hp]; rfl
    rw [h0_eq]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
    have hc_eq : H1D.derivRep P.lo P.hi 2 ((fullGalProj P.lo P.hi N K 2 g).2 ⟨n, hn⟩).1 0 p.2 = cylModeC N g n p.2 := by
      rw [(hecs ⟨n, hn⟩ p.2 hp).1]; rfl
    have hs_eq : H1D.derivRep P.lo P.hi 2 ((fullGalProj P.lo P.hi N K 2 g).2 ⟨n, hn⟩).2 0 p.2 = cylModeS N g n p.2 := by
      rw [(hecs ⟨n, hn⟩ p.2 hp).2]; rfl
    simp only [dite_eq_left hn, ite_eq_right hn0, hc_eq, hs_eq]
  let term : ℕ → ℝ := fun n =>
    if n = 0 then cylMode0 N g p.2
    else cylModeC N g n p.2 * cos ((n : ℝ) * p.1 / N) + cylModeS N g n p.2 * sin ((n : ℝ) * p.1 / N)
  have hhas' : HasSum term (g p) := by
    have hfun : (fun n : ℕ =>
        if n = 0 then (2 * π * (N : ℝ))⁻¹ * ∫ t in (0 : ℝ)..(2 * π * N), g (t, p.2)
        else ((π * (N : ℝ))⁻¹ * ∫ t in (0 : ℝ)..(2 * π * N), g (t, p.2) * cos ((n : ℝ) * t / N)) * cos ((n : ℝ) * p.1 / N) +
             ((π * (N : ℝ))⁻¹ * ∫ t in (0 : ℝ)..(2 * π * N), g (t, p.2) * sin ((n : ℝ) * t / N)) * sin ((n : ℝ) * p.1 / N)) =
        term := funext fun n => by dsimp only [term, cylMode0, cylModeC, cylModeS]
    exact hfun ▸ hhas
  have hterm_sum : Summable term := hhas'.summable
  have hsub_eq : g p - fullGalSynth N K 2 (fullGalProj P.lo P.hi N K 2 g) p =
      ∑' n : ℕ, if n ∈ Finset.range (K + 1) then (0 : ℝ) else term n := by
    rw [← hhas'.tsum_eq, hsyn_eq]
    exact tsum_compl_range_eq K term hterm_sum
  rw [hsub_eq]
  have hdom_sum : Summable (fun n : ℕ => ((N : ℝ) / (K : ℝ)) *
      (if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ 1 * gNorm n)) := (hgN_sum 1 le_rfl).1.mul_left _
  have htail_le : ∀ n : ℕ, |if n ∈ Finset.range (K + 1) then (0 : ℝ) else term n| ≤
      ((N : ℝ) / (K : ℝ)) * (if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ 1 * gNorm n) := fun n => by
    by_cases hn : n ∈ Finset.range (K + 1)
    · simp only [hn, ↓reduceIte, abs_zero]
      refine mul_nonneg (by positivity) ?_
      by_cases hn0 : n = 0
      · simp [hn0]
      · simp only [hn0, ↓reduceIte]; exact mul_nonneg (by positivity) (hgN_nn n)
    · simp only [hn, ↓reduceIte]
      have hn_gt : K < n := by simp only [Finset.mem_range, not_lt] at hn; omega
      have hn0 : n ≠ 0 := by omega
      simp only [term, hn0, ↓reduceIte, pow_one]
      have h1 : |cylModeC N g n p.2 * cos ((n : ℝ) * p.1 / N) + cylModeS N g n p.2 * sin ((n : ℝ) * p.1 / N)| ≤
          |cylModeC N g n p.2| + |cylModeS N g n p.2| := by
        calc _ ≤ |cylModeC N g n p.2 * cos ((n : ℝ) * p.1 / N)| + |cylModeS N g n p.2 * sin ((n : ℝ) * p.1 / N)| := abs_add_le _ _
          _ = |cylModeC N g n p.2| * |cos ((n : ℝ) * p.1 / N)| + |cylModeS N g n p.2| * |sin ((n : ℝ) * p.1 / N)| := by rw [abs_mul, abs_mul]
          _ ≤ |cylModeC N g n p.2| * 1 + |cylModeS N g n p.2| * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
                (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
          _ = _ := by ring
      have hratio : (1 : ℝ) ≤ ((N : ℝ) / (K : ℝ)) * ((n : ℝ) / (N : ℝ)) := by
        have hKn : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_gt.le
        rw [show ((N : ℝ) / (K : ℝ)) * ((n : ℝ) / (N : ℝ)) = (n : ℝ) / (K : ℝ) by field_simp [hNpos.ne']]
        exact (one_le_div hKpos).2 hKn
      calc _ ≤ gNorm n := h1.trans (hpt_mode n (by omega))
        _ = 1 * gNorm n := (one_mul _).symm
        _ ≤ (((N : ℝ) / (K : ℝ)) * ((n : ℝ) / (N : ℝ))) * gNorm n := mul_le_mul_of_nonneg_right hratio (hgN_nn n)
        _ = ((N : ℝ) / (K : ℝ)) * (((n : ℝ) / (N : ℝ)) * gNorm n) := by ring
  have htail_abs_sum : Summable (fun n : ℕ => |if n ∈ Finset.range (K + 1) then (0 : ℝ) else term n|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) htail_le hdom_sum
  have hnorm_ts : |∑' n : ℕ, if n ∈ Finset.range (K + 1) then (0 : ℝ) else term n| ≤
      ∑' n : ℕ, |if n ∈ Finset.range (K + 1) then (0 : ℝ) else term n| := by
    have h1 := norm_tsum_le_tsum_norm
      (f := fun n : ℕ => if n ∈ Finset.range (K + 1) then (0 : ℝ) else term n)
      (by simpa only [Real.norm_eq_abs] using htail_abs_sum)
    simpa only [Real.norm_eq_abs] using h1
  calc |∑' n : ℕ, if n ∈ Finset.range (K + 1) then (0 : ℝ) else term n|
      ≤ ∑' n : ℕ, |if n ∈ Finset.range (K + 1) then (0 : ℝ) else term n| := hnorm_ts
    _ ≤ ∑' n : ℕ, ((N : ℝ) / (K : ℝ)) * (if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ 1 * gNorm n) :=
        htail_abs_sum.tsum_le_tsum htail_le hdom_sum
    _ = ((N : ℝ) / (K : ℝ)) * ∑' n : ℕ, (if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ 1 * gNorm n) := tsum_mul_left
    _ ≤ ((N : ℝ) / (K : ℝ)) * (2 * √2 * c1 * A) := mul_le_mul_of_nonneg_left (hgN_sum 1 le_rfl).2 (by positivity)
    _ = 2 * √2 * c1 * ((N : ℝ) / (K : ℝ)) * A := by ring

/-- Exact Fourier orthogonality of `flatL` on high-frequency tails: if `g` is `PerX N`, `ContDiffOn ℝ 1`,
and all Fourier modes `0 ≤ n ≤ K` of `g` vanish on `S.P.E`, then all Fourier modes `0 ≤ n ≤ K` of
`flatL ϱ S.P lamf 0 g` vanish on `S.P.E`! -/
lemma flatL_tail_modes_zero (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N K : ℕ} (hN : 1 ≤ N) {lamf : ℝ} (hlamf : 0 < lamf) {g : ℝ × ℝ → ℝ}
    (hg_per : PerX (N : ℝ) g) (hg_cd1 : ContDiffOn ℝ (1 : ℕ) g (univ ×ˢ S.P.E))
    (hmodes0 : ∀ y ∈ S.P.E, fMode0Raw N g y = 0 ∧
      ∀ n ∈ Finset.Icc 1 K, fModeCosRaw N n g y = 0 ∧ fModeSinRaw N n g y = 0) :
    ∀ y ∈ S.P.E, fMode0Raw N (flatL ϱ S.P lamf 0 g) y = 0 ∧
      ∀ n ∈ Finset.Icc 1 K,
        fModeCosRaw N n (flatL ϱ S.P lamf 0 g) y = 0 ∧
        fModeSinRaw N n (flatL ϱ S.P lamf 0 g) y = 0 := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have h2piN : 0 < 2 * π * (N : ℝ) := by positivity
  have hpiN : 0 < π * (N : ℝ) := by positivity
  have hE_meas : MeasurableSet S.P.E := measurableSet_symE hlo
  have hp_sm : ContDiff ℝ ∞ S.P.p := profileP_contDiff hP
  have hdx_modes0 : ∀ (H : ℝ × ℝ → ℝ) (y : ℝ),
      (∀ x, H (x + 2 * π * (N : ℝ), y) = H (x, y)) →
      ContDiff ℝ (1 : ℕ) (fun x => H (x, y)) →
      (∀ n ∈ Finset.Icc 1 K, fModeCosRaw N n H y = 0 ∧ fModeSinRaw N n H y = 0) →
      fMode0Raw N (dxFn H) y = 0 ∧
      ∀ n ∈ Finset.Icc 1 K, fModeCosRaw N n (dxFn H) y = 0 ∧ fModeSinRaw N n (dxFn H) y = 0 := by
    intro H y hH_per hH_cd hHm0
    constructor
    · unfold fMode0Raw
      have hderiv : ∀ x : ℝ, HasDerivAt (fun t => H (t, y)) (dxFn H (x, y)) x := fun x =>
        (hH_cd.differentiable one_ne_zero x).hasDerivAt
      have hcont_d : Continuous (fun x => dxFn H (x, y)) := (contDiff_one_iff_deriv.1 hH_cd).2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) (hcont_d.intervalIntegrable _ _)]
      have h0 := hH_per 0; rw [zero_add] at h0; rw [h0, sub_self, mul_zero]
    · intro n hn
      have hc := cylMode_dxFn hN n H y hH_per hH_cd
      refine ⟨?_, ?_⟩
      · change cylModeC N (dxFn H) n y = 0; rw [hc.1]; change _ * fModeSinRaw N n H y = 0
        rw [(hHm0 n hn).2, mul_zero]
      · change cylModeS N (dxFn H) n y = 0; rw [hc.2]; change _ * fModeCosRaw N n H y = 0
        rw [(hHm0 n hn).1, mul_zero]
  let q : ℝ × ℝ → ℝ := fun p => S.P.p p.2 * g p
  have hq_per : PerX (N : ℝ) q := fun p => by dsimp only [q]; rw [hg_per p]
  have hq_cd1 : ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ S.P.E) :=
    (((hp_sm.of_le (by simp)).comp contDiff_snd).contDiffOn).mul hg_cd1
  have hTcut_modes0 : ∀ (d : ℝ), 4 * (S.P.hi + 1) ≤ d → ∀ y ∈ S.P.E,
      ∀ n ∈ Finset.Icc 1 K,
        fModeCosRaw N n (Tcut ϱ d lamf S.P (fun _ => 0) q) y = 0 ∧
        fModeSinRaw N n (Tcut ϱ d lamf S.P (fun _ => 0) q) y = 0 := by
    intro d hd y hy n hn
    have hd_pos : 0 < d := by linarith [hlo.trans hlt]
    obtain ⟨Mq0, hMq0⟩ := (isCompact_Icc.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
      (hq_cd1.continuousOn.mono (Set.prod_mono (subset_univ _) subset_rfl))
    have hq_bdd : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → |q p| ≤ max Mq0 0 := fun p hp => by
      have hper : Function.Periodic (fun u => q (u, p.2)) (2 * π * (N : ℝ)) := fun u => hq_per (u, p.2)
      let k0 : ℤ := -⌊p.1 / (2 * π * (N : ℝ))⌋
      have hp0 : (p.1 + k0 * (2 * π * (N : ℝ)), p.2) ∈ Icc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ S.P.E := ⟨⟨by
        dsimp only [k0]; push_cast
        have := (le_div_iff₀ h2piN).1 (Int.floor_le (p.1 / (2 * π * (N : ℝ)))); linarith, by
        dsimp only [k0]; push_cast
        have := (div_lt_iff₀ h2piN).1 (Int.lt_floor_add_one (p.1 / (2 * π * (N : ℝ)))); linarith⟩, hp⟩
      have heq_p : q p = q (p.1 + k0 * (2 * π * (N : ℝ)), p.2) := (hper.int_mul k0 p.1).symm
      rw [heq_p]
      exact (show |q _| ≤ Mq0 by simpa [Real.norm_eq_abs] using hMq0 _ hp0).trans (le_max_left _ _)
    have hT_sub : ∀ x : ℝ, Tcut ϱ d lamf S.P (fun _ => 0) q (x, y) =
        lamf⁻¹ * ∫ u : ℝ, ∫ y' in S.P.E, Gcut ϱ d (u / lamf, y - y') * q (x - u, y') := fun x => by
      unfold Tcut
      have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) x
      have h1 := hmp.integral_comp (Homeomorph.subLeft x).measurableEmbedding
        (fun x' => ∫ y' in S.P.E, Gcut ϱ d ((x - x') / lamf, y - y') * q (x', y') / lamf)
      change (∫ x' : ℝ, ∫ y' in S.P.E, Gcut ϱ d ((x - x') / lamf, y - y' + 0 - 0) * q (x', y') / lamf) = _
      simp only [add_zero, sub_zero]
      rw [← h1, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      rw [sub_sub_cancel, ← integral_const_mul]
      refine setIntegral_congr_fun hE_meas fun y' _ => by ring
    let μx : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)))
    let μuy : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume.restrict S.P.E)
    have hG_int : Integrable (fun w : ℝ × ℝ => Gcut ϱ d (w.1 / lamf, y - w.2)) μuy := by
      let R : ℝ := max 1 (max (lamf * d) (2 * S.P.hi))
      obtain ⟨henv, _⟩ := SmoothVel.integrable_strip_env (le_max_left 1 (max (lamf * d) (2 * S.P.hi)))
      have h1 : Integrable ((univ ×ˢ Icc (-R) R).indicator (fun z : ℝ × ℝ =>
          if √(z.1 ^ 2 + z.2 ^ 2) ≤ 1 then (√(z.1 ^ 2 + z.2 ^ 2))⁻¹
          else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹)) volume :=
        (integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Icc)).2 henv
      have hbox : Integrable (fun z : ℝ × ℝ => if |z.1| ≤ lamf * d ∧ |z.2| ≤ 2 * S.P.hi then (√(z.1 ^ 2 + z.2 ^ 2))⁻¹ else 0) volume := by
        have hmeas : Measurable (fun z : ℝ × ℝ => if |z.1| ≤ lamf * d ∧ |z.2| ≤ 2 * S.P.hi then (√(z.1 ^ 2 + z.2 ^ 2))⁻¹ else 0) :=
          Measurable.ite ((measurableSet_le (continuous_abs.comp continuous_fst).measurable measurable_const).inter
            (measurableSet_le (continuous_abs.comp continuous_snd).measurable measurable_const))
            ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt.measurable.inv measurable_const
        refine (h1.const_mul (max 1 ((lamf * d) ^ 2))).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
        have hnn : 0 ≤ (if |z.1| ≤ lamf * d ∧ |z.2| ≤ 2 * S.P.hi then (√(z.1 ^ 2 + z.2 ^ 2))⁻¹ else 0) := by
          split_ifs; exact inv_nonneg.2 (Real.sqrt_nonneg _); exact le_rfl
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        by_cases hz : |z.1| ≤ lamf * d ∧ |z.2| ≤ 2 * S.P.hi
        · simp only [hz, and_self, ite_true]
          have hmem : z ∈ (univ : Set ℝ) ×ˢ Icc (-R) R :=
            ⟨trivial, abs_le.1 (hz.2.trans ((le_max_right _ _).trans (le_max_right _ _)))⟩
          rw [Set.indicator_of_mem hmem]
          by_cases hr : √(z.1 ^ 2 + z.2 ^ 2) ≤ 1
          · simp only [hr, ite_true]; exact le_mul_of_one_le_left (inv_nonneg.2 (Real.sqrt_nonneg _)) (le_max_left _ _)
          · simp only [hr, ite_false]
            have hinv1 : (√(z.1 ^ 2 + z.2 ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_not_ge hr)
            by_cases hx1 : |z.1| ≤ 1
            · simp only [hx1, ite_true]; linarith [le_max_left (1 : ℝ) ((lamf * d) ^ 2)]
            · simp only [hx1, ite_false]
              have hxpos : 0 < |z.1| := lt_of_lt_of_le zero_lt_one (le_of_not_ge hx1)
              have hsq : |z.1| ^ 2 ≤ (lamf * d) ^ 2 := pow_le_pow_left₀ hxpos.le hz.1 2
              calc (√(z.1 ^ 2 + z.2 ^ 2))⁻¹ ≤ 1 := hinv1
                _ = |z.1| ^ 2 * (|z.1| ^ 2)⁻¹ := by field_simp [hxpos.ne']
                _ ≤ (lamf * d) ^ 2 * (|z.1| ^ 2)⁻¹ := by gcongr
                _ ≤ max 1 ((lamf * d) ^ 2) * (|z.1| ^ 2)⁻¹ := by gcongr; exact le_max_right _ _
        · simp only [hz, ite_false]
          refine mul_nonneg (by positivity) ?_
          by_cases hmem : z ∈ (univ : Set ℝ) ×ˢ Icc (-R) R
          · rw [Set.indicator_of_mem hmem]; split_ifs; exact inv_nonneg.2 (Real.sqrt_nonneg _); exact zero_le_one; positivity
          · rw [Set.indicator_of_notMem hmem]
      have hmp2 : MeasurePreserving (fun w : ℝ × ℝ => (w.1, y - w.2)) volume volume := by
        rw [Measure.volume_eq_prod]
        exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_sub_left volume y)
      have hdom : Integrable (fun w : ℝ × ℝ => ((2 * π)⁻¹ * max 1 lamf) *
          (if |w.1| ≤ lamf * d ∧ |y - w.2| ≤ 2 * S.P.hi then (√(w.1 ^ 2 + (y - w.2) ^ 2))⁻¹ else 0)) μuy := by
        have hcomp := (hmp2.integrable_comp_emb ((Homeomorph.refl ℝ).prodCongr (Homeomorph.subLeft y)).measurableEmbedding).2 hbox
        have hle_m : μuy ≤ (volume : Measure (ℝ × ℝ)) := by
          dsimp only [μuy]; rw [Measure.volume_eq_prod]; exact Measure.prod_mono le_rfl Measure.restrict_le_self
        exact (hcomp.mono_measure hle_m).const_mul _
      have hG_m : AEStronglyMeasurable (fun w : ℝ × ℝ => Gcut ϱ d (w.1 / lamf, y - w.2)) μuy :=
        ((NearPot.Gcut_measurable ϱ d).comp ((measurable_fst.div_const lamf).prodMk (measurable_const.sub measurable_snd))).aestronglyMeasurable
      refine hdom.mono' hG_m ?_
      have hμeq : μuy = volume.restrict (univ ×ˢ S.P.E) := by
        dsimp only [μuy]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      rw [hμeq]
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hE_meas)] with w hw
      rw [Real.norm_eq_abs, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d _)]
      by_cases hu : |w.1| ≤ lamf * d
      · have hyv : |y - w.2| ≤ 2 * S.P.hi := (abs_sub _ _).trans (by linarith [hy.2, hw.2.2])
        simp only [hu, hyv, and_self, ite_true]
        unfold Gcut
        have hϱ1 : ϱ.toFun (w.1 / lamf / d) ≤ 1 := (ϱ.range _).2
        have hϱ2 : ϱ.toFun ((y - w.2) / d) ≤ 1 := (ϱ.range _).2
        have hrad_le : √(w.1 ^ 2 + (y - w.2) ^ 2) ≤ max 1 lamf * √((w.1 / lamf) ^ 2 + (y - w.2) ^ 2) := by
          have h1 : w.1 ^ 2 + (y - w.2) ^ 2 ≤ (max 1 lamf) ^ 2 * ((w.1 / lamf) ^ 2 + (y - w.2) ^ 2) := by
            have hl1 : lamf ^ 2 ≤ (max 1 lamf) ^ 2 := pow_le_pow_left₀ hlamf.le (le_max_right _ _) 2
            have hl2 : (1 : ℝ) ≤ (max 1 lamf) ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one (le_max_left 1 lamf) 2
            have hw1 : w.1 ^ 2 = lamf ^ 2 * (w.1 / lamf) ^ 2 := by field_simp [hlamf.ne']
            nlinarith [sq_nonneg (w.1 / lamf), sq_nonneg (y - w.2)]
          calc √(w.1 ^ 2 + (y - w.2) ^ 2)
              ≤ √((max 1 lamf) ^ 2 * ((w.1 / lamf) ^ 2 + (y - w.2) ^ 2)) := Real.sqrt_le_sqrt h1
            _ = max 1 lamf * √((w.1 / lamf) ^ 2 + (y - w.2) ^ 2) := by
                rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        by_cases hrz : √(w.1 ^ 2 + (y - w.2) ^ 2) = 0
        · have hw0 : w.1 = 0 ∧ y - w.2 = 0 := by
            have hsq0 : w.1 ^ 2 + (y - w.2) ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).1 hrz
            exact ⟨sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (y - w.2)]), sq_eq_zero_iff.1 (by nlinarith [sq_nonneg w.1])⟩
          simp [hw0.1, hw0.2]
        · have hrpos : 0 < √(w.1 ^ 2 + (y - w.2) ^ 2) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hrz)
          have hr2pos : 0 < √((w.1 / lamf) ^ 2 + (y - w.2) ^ 2) := by
            by_contra hle; push Not at hle
            have h0 : √((w.1 / lamf) ^ 2 + (y - w.2) ^ 2) = 0 := le_antisymm hle (Real.sqrt_nonneg _)
            rw [h0, mul_zero] at hrad_le; linarith
          have hinv : (√((w.1 / lamf) ^ 2 + (y - w.2) ^ 2))⁻¹ ≤ max 1 lamf * (√(w.1 ^ 2 + (y - w.2) ^ 2))⁻¹ := by
            rw [inv_le_comm₀ hr2pos (by positivity), mul_inv, inv_inv, mul_comm]
            calc √(w.1 ^ 2 + (y - w.2) ^ 2) * (max 1 lamf)⁻¹
                ≤ (max 1 lamf * √((w.1 / lamf) ^ 2 + (y - w.2) ^ 2)) * (max 1 lamf)⁻¹ :=
                  mul_le_mul_of_nonneg_right hrad_le (by positivity)
              _ = √((w.1 / lamf) ^ 2 + (y - w.2) ^ 2) := by field_simp [(lt_of_lt_of_le zero_lt_one (le_max_left 1 lamf)).ne']
          rw [div_eq_mul_inv, mul_inv]
          have h1 : ϱ.toFun (w.1 / lamf / d) * ϱ.toFun ((y - w.2) / d) ≤ 1 :=
            (mul_le_mul hϱ1 hϱ2 (ϱ.range _).1 zero_le_one).trans (by norm_num)
          calc ϱ.toFun (w.1 / lamf / d) * ϱ.toFun ((y - w.2) / d) * ((2 * π)⁻¹ * (√((w.1 / lamf) ^ 2 + (y - w.2) ^ 2))⁻¹)
              ≤ 1 * ((2 * π)⁻¹ * (max 1 lamf * (√(w.1 ^ 2 + (y - w.2) ^ 2))⁻¹)) := by
                refine mul_le_mul h1 (mul_le_mul_of_nonneg_left hinv (by positivity)) (by positivity) zero_le_one
            _ = (2 * π)⁻¹ * max 1 lamf * (√(w.1 ^ 2 + (y - w.2) ^ 2))⁻¹ := by ring
      · obtain ⟨r0, hr0, hsupp⟩ := ϱ.support
        have h0 : ϱ.toFun (w.1 / lamf / d) = 0 := hsupp _ (le_of_lt (by
          rw [abs_div, abs_div, abs_of_pos hlamf, abs_of_pos hd_pos, div_div]
          exact lt_of_lt_of_le hr0 ((one_le_div (by positivity)).2 (le_of_not_ge hu))))
        simp [Gcut, h0, hu]
    have hfub_zero : ∀ (w : ℝ → ℝ), Continuous w → (∀ x, |w x| ≤ 1) →
        (∀ u : ℝ, ∀ y' ∈ S.P.E, (∫ x in (0 : ℝ)..(2 * π * N), q (x - u, y') * w x) = 0) →
        (∫ x in (0 : ℝ)..(2 * π * N), Tcut ϱ d lamf S.P (fun _ => 0) q (x, y) * w x) = 0 := by
      intro w hw_c hw_bd hw0
      let Φ : ℝ × (ℝ × ℝ) → ℝ := fun z => Gcut ϱ d (z.2.1 / lamf, y - z.2.2) * q (z.1 - z.2.1, z.2.2) * w z.1
      have hΦ_int : Integrable Φ (μx.prod μuy) := by
        have hdom_x : Integrable (fun _ : ℝ => max Mq0 0) μx := integrableOn_const (hs := by simp)
        have hdom_prod : Integrable (fun z : ℝ × (ℝ × ℝ) => (max Mq0 0) * Gcut ϱ d (z.2.1 / lamf, y - z.2.2)) (μx.prod μuy) :=
          hdom_x.mul_prod hG_int
        have hΦ_m : AEStronglyMeasurable Φ (μx.prod μuy) := by
          have hG_m : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) => Gcut ϱ d (z.2.1 / lamf, y - z.2.2)) (μx.prod μuy) :=
            ((NearPot.Gcut_measurable ϱ d).comp
              (((measurable_fst.comp measurable_snd).div_const lamf).prodMk
                (measurable_const.sub (measurable_snd.comp measurable_snd)))).aestronglyMeasurable
          have hq_m : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) => q (z.1 - z.2.1, z.2.2)) (μx.prod μuy) := by
            have hμeq : μx.prod μuy = (volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)))).prod
                (volume.restrict (univ ×ˢ S.P.E)) := by
              dsimp only [μx, μuy]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
            rw [hμeq, Measure.prod_restrict]
            have hcont : ContinuousOn (fun z : ℝ × (ℝ × ℝ) => q (z.1 - z.2.1, z.2.2))
                (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ (univ ×ˢ S.P.E)) :=
              hq_cd1.continuousOn.comp
                ((continuous_fst.sub (continuous_fst.comp continuous_snd)).prodMk
                  (continuous_snd.comp continuous_snd)).continuousOn
                (fun z hz => ⟨trivial, hz.2.2⟩)
            exact hcont.aestronglyMeasurable (measurableSet_Ioc.prod (MeasurableSet.univ.prod hE_meas))
          have hw_m : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) => w z.1) (μx.prod μuy) :=
            (hw_c.comp continuous_fst).aestronglyMeasurable
          exact (hG_m.mul hq_m).mul hw_m
        refine hdom_prod.mono' hΦ_m ?_
        have hmem_uy : ∀ᵐ z : ℝ × (ℝ × ℝ) ∂(μx.prod μuy), z.2.2 ∈ S.P.E := by
          have hμeq : μx.prod μuy = (volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)))).prod
              (volume.restrict (univ ×ˢ S.P.E)) := by
            dsimp only [μx, μuy]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
          rw [hμeq, Measure.prod_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (MeasurableSet.univ.prod hE_meas))] with z hz
          exact hz.2.2
        filter_upwards [hmem_uy] with z hz
        dsimp only [Φ]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d _)]
        calc Gcut ϱ d (z.2.1 / lamf, y - z.2.2) * |q (z.1 - z.2.1, z.2.2)| * |w z.1|
            ≤ Gcut ϱ d (z.2.1 / lamf, y - z.2.2) * max Mq0 0 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hq_bdd _ hz) (NearPot.Gcut_nonneg ϱ d _))
                (hw_bd z.1) (abs_nonneg _) (mul_nonneg (NearPot.Gcut_nonneg ϱ d _) (le_max_right _ _))
          _ = max Mq0 0 * Gcut ϱ d (z.2.1 / lamf, y - z.2.2) := by ring
      have hlhs : (∫ x in (0 : ℝ)..(2 * π * N), Tcut ϱ d lamf S.P (fun _ => 0) q (x, y) * w x) =
          lamf⁻¹ * ∫ z, Φ z ∂(μx.prod μuy) := by
        rw [intervalIntegral.integral_of_le h2piN.le, integral_prod Φ hΦ_int, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [hT_sub x]
        have hslice_int : Integrable (fun p : ℝ × ℝ => Gcut ϱ d (p.1 / lamf, y - p.2) * q (x - p.1, p.2)) μuy := by
          refine (hG_int.const_mul (max Mq0 0)).mono' ?_ ?_
          · have hG_m : AEStronglyMeasurable (fun p : ℝ × ℝ => Gcut ϱ d (p.1 / lamf, y - p.2)) μuy :=
              ((NearPot.Gcut_measurable ϱ d).comp ((measurable_fst.div_const lamf).prodMk (measurable_const.sub measurable_snd))).aestronglyMeasurable
            have hq_m : AEStronglyMeasurable (fun p : ℝ × ℝ => q (x - p.1, p.2)) μuy := by
              have hμeq : μuy = volume.restrict (univ ×ˢ S.P.E) := by
                dsimp only [μuy]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
              rw [hμeq]
              exact (hq_cd1.continuousOn.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
                fun p (hp : p ∈ (univ : Set ℝ) ×ˢ S.P.E) => ⟨trivial, hp.2⟩).aestronglyMeasurable (MeasurableSet.univ.prod hE_meas)
            exact hG_m.mul hq_m
          · have hμeq : μuy = volume.restrict (univ ×ˢ S.P.E) := by
              dsimp only [μuy]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
            rw [hμeq]
            filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hE_meas)] with p hp
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d _)]
            calc Gcut ϱ d (p.1 / lamf, y - p.2) * |q (x - p.1, p.2)|
                ≤ Gcut ϱ d (p.1 / lamf, y - p.2) * max Mq0 0 := mul_le_mul_of_nonneg_left (hq_bdd _ hp.2) (NearPot.Gcut_nonneg ϱ d _)
              _ = max Mq0 0 * Gcut ϱ d (p.1 / lamf, y - p.2) := mul_comm _ _
        dsimp only [Φ]
        rw [integral_mul_const, integral_prod _ hslice_int, mul_assoc]
      rw [hlhs, integral_prod_symm Φ hΦ_int]
      have hμeq : μuy = volume.restrict (univ ×ˢ S.P.E) := by
        dsimp only [μuy]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      rw [hμeq]
      have hz_int : (∫ p in univ ×ˢ S.P.E, ∫ x, Φ (x, p) ∂μx) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero (t := (univ : Set ℝ) ×ˢ S.P.E) fun p hp => ?_
        dsimp only [Φ]
        have hpull : (∫ x, Gcut ϱ d (p.1 / lamf, y - p.2) * q (x - p.1, p.2) * w x ∂μx) =
            Gcut ϱ d (p.1 / lamf, y - p.2) * ∫ x in (0 : ℝ)..(2 * π * N), q (x - p.1, p.2) * w x := by
          rw [intervalIntegral.integral_of_le h2piN.le, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun x => by ring)
        rw [hpull, hw0 p.1 p.2 hp.2, mul_zero]
      rw [hz_int, mul_zero]
    have hshift_trig : ∀ (u y' : ℝ), y' ∈ S.P.E →
        (∫ x in (0 : ℝ)..(2 * π * N), q (x - u, y') * cos ((n : ℝ) * x / N)) = 0 ∧
        (∫ x in (0 : ℝ)..(2 * π * N), q (x - u, y') * sin ((n : ℝ) * x / N)) = 0 := fun u y' hy' => by
      have h1 : ∀ (w : ℝ → ℝ), Function.Periodic (fun t => g (t, y') * w t) (2 * π * (N : ℝ)) →
          (∫ x in (0 : ℝ)..(2 * π * N), q (x - u, y') * w (x - u)) =
            S.P.p y' * ∫ t in (0 : ℝ)..(2 * π * N), g (t, y') * w t := fun w hper => by
        dsimp only [q]
        have hpull : (fun x => S.P.p y' * g (x - u, y') * w (x - u)) = fun x => S.P.p y' * (g (x - u, y') * w (x - u)) := by
          funext x; ring
        rw [hpull, intervalIntegral.integral_const_mul]
        congr 1
        rw [intervalIntegral.integral_comp_sub_right (fun t => g (t, y') * w t) u]
        have h2 := hper.intervalIntegral_add_eq (-u) 0
        simpa [sub_eq_add_neg, add_comm] using h2
      have hper_c : Function.Periodic (fun t => g (t, y') * cos ((n : ℝ) * t / N)) (2 * π * (N : ℝ)) := fun t => by
        dsimp only; rw [hg_per (t, y'), show (n : ℝ) * (t + 2 * π * (N : ℝ)) / (N : ℝ) = (n : ℝ) * t / (N : ℝ) + (n : ℕ) * (2 * π) by
          field_simp [hNpos.ne'], Real.cos_add_nat_mul_two_pi]
      have hper_s : Function.Periodic (fun t => g (t, y') * sin ((n : ℝ) * t / N)) (2 * π * (N : ℝ)) := fun t => by
        dsimp only; rw [hg_per (t, y'), show (n : ℝ) * (t + 2 * π * (N : ℝ)) / (N : ℝ) = (n : ℝ) * t / (N : ℝ) + (n : ℕ) * (2 * π) by
          field_simp [hNpos.ne'], Real.sin_add_nat_mul_two_pi]
      have hc0 : (∫ t in (0 : ℝ)..(2 * π * N), g (t, y') * cos ((n : ℝ) * t / N)) = 0 := by
        have h := ((hmodes0 y' hy').2 n hn).1; unfold fModeCosRaw at h
        exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hpiN.ne')
      have hs0 : (∫ t in (0 : ℝ)..(2 * π * N), g (t, y') * sin ((n : ℝ) * t / N)) = 0 := by
        have h := ((hmodes0 y' hy').2 n hn).2; unfold fModeSinRaw at h
        exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hpiN.ne')
      have hq_y_c : Continuous (fun x => q (x - u, y')) :=
        continuousOn_univ.1 (hq_cd1.continuousOn.comp
          (((continuous_id.sub continuous_const).prodMk continuous_const).continuousOn (s := univ)) fun x _ => ⟨trivial, hy'⟩)
      have hI_c : IntervalIntegrable (fun x => q (x - u, y') * cos ((n : ℝ) * (x - u) / N)) volume 0 (2 * π * N) :=
        (hq_y_c.mul (by fun_prop)).intervalIntegrable _ _
      have hI_s : IntervalIntegrable (fun x => q (x - u, y') * sin ((n : ℝ) * (x - u) / N)) volume 0 (2 * π * N) :=
        (hq_y_c.mul (by fun_prop)).intervalIntegrable _ _
      have hqc0 : (∫ x in (0 : ℝ)..(2 * π * N), q (x - u, y') * cos ((n : ℝ) * (x - u) / N)) = 0 := by
        rw [h1 _ hper_c, hc0, mul_zero]
      have hqs0 : (∫ x in (0 : ℝ)..(2 * π * N), q (x - u, y') * sin ((n : ℝ) * (x - u) / N)) = 0 := by
        rw [h1 _ hper_s, hs0, mul_zero]
      constructor
      · have hexp : (fun x => q (x - u, y') * cos ((n : ℝ) * x / N)) =
            fun x => cos ((n : ℝ) * u / N) * (q (x - u, y') * cos ((n : ℝ) * (x - u) / N)) -
              sin ((n : ℝ) * u / N) * (q (x - u, y') * sin ((n : ℝ) * (x - u) / N)) := funext fun x => by
          have ha : (n : ℝ) * x / N = (n : ℝ) * (x - u) / N + (n : ℝ) * u / N := by ring
          rw [ha, Real.cos_add]; ring
        rw [hexp, intervalIntegral.integral_sub (hI_c.const_mul _) (hI_s.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hqc0, hqs0]; ring
      · have hexp : (fun x => q (x - u, y') * sin ((n : ℝ) * x / N)) =
            fun x => sin ((n : ℝ) * u / N) * (q (x - u, y') * cos ((n : ℝ) * (x - u) / N)) +
              cos ((n : ℝ) * u / N) * (q (x - u, y') * sin ((n : ℝ) * (x - u) / N)) := funext fun x => by
          have ha : (n : ℝ) * x / N = (n : ℝ) * (x - u) / N + (n : ℝ) * u / N := by ring
          rw [ha, Real.sin_add]; ring
        rw [hexp, intervalIntegral.integral_add (hI_c.const_mul _) (hI_s.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hqc0, hqs0]; ring
    exact ⟨by unfold fModeCosRaw; rw [hfub_zero _ (by fun_prop) (fun _ => Real.abs_cos_le_one _) (fun u y' hy' => (hshift_trig u y' hy').1), mul_zero],
      by unfold fModeSinRaw; rw [hfub_zero _ (by fun_prop) (fun _ => Real.abs_sin_le_one _) (fun u y' hy' => (hshift_trig u y' hy').2), mul_zero]⟩
  obtain ⟨ε_c, hεc, hCont1⟩ := dxT_some_continuousOn_and_diff ϱ hP
  obtain ⟨ε_t, hεt, hTend1⟩ := dxT_tendsto_scale1 ϱ hP
  let qsc : ℝ × ℝ → ℝ := fun w => q (lamf * w.1, w.2)
  have hqsc_per : PerX ((N : ℝ) / lamf) qsc := fun w => by
    dsimp only [qsc]; rw [show lamf * (w.1 + 2 * π * ((N : ℝ) / lamf)) = lamf * w.1 + 2 * π * (N : ℝ) by field_simp [hlamf.ne']]
    exact hq_per (lamf * w.1, w.2)
  have hqsc_cd1 : ContDiffOn ℝ (1 : ℕ) qsc (univ ×ˢ S.P.E) :=
    hq_cd1.comp ((lamf • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.contDiffOn
      fun w hw => ⟨trivial, hw.2⟩
  obtain ⟨ht_lim, C_c, hCc_nn, hCauchy⟩ :=
    hTend1 (div_pos hNpos hlamf) (Z := fun _ => 0) (δ := 0) (fun _ => rfl) le_rfl hεt.le (cmLe_zero_fun S.P 2) hqsc_per hqsc_cd1
  let d₀ : ℝ := max (4 * (S.P.hi + 1)) 12
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hdxT_modes0 : ∀ y ∈ S.P.E,
      fMode0Raw N (dxT ϱ none lamf S.P (fun _ => 0) q) y = 0 ∧
      ∀ n ∈ Finset.Icc 1 K,
        fModeCosRaw N n (dxT ϱ none lamf S.P (fun _ => 0) q) y = 0 ∧
        fModeSinRaw N n (dxT ϱ none lamf S.P (fun _ => 0) q) y = 0 := by
    intro y hy
    have hdxT_d_modes0 : ∀ d : ℝ, d₀ ≤ d →
        fMode0Raw N (dxT ϱ (some d) lamf S.P (fun _ => 0) q) y = 0 ∧
        ∀ n ∈ Finset.Icc 1 K,
          fModeCosRaw N n (dxT ϱ (some d) lamf S.P (fun _ => 0) q) y = 0 ∧
          fModeSinRaw N n (dxT ϱ (some d) lamf S.P (fun _ => 0) q) y = 0 := fun d hd => by
      have hd4 : 4 * (S.P.hi + 1) ≤ d := (le_max_left _ _).trans hd
      have hcd_sc := hCont1 (div_pos hNpos hlamf) hd4 le_rfl hεc.le (cmLe_zero_fun S.P 2) hqsc_per hqsc_cd1
      have hT_cd1 : ContDiff ℝ (1 : ℕ) (fun x => Tcut ϱ d lamf S.P (fun _ => 0) q (x, y)) := by
        rw [show ((1 : ℕ) : WithTop ℕ∞) = 1 from rfl, contDiff_one_iff_deriv]
        have hsc_eq : ∀ x : ℝ, Tcut ϱ d lamf S.P (fun _ => 0) q (x, y) =
            Tcut ϱ d 1 S.P (fun _ => 0) qsc (x / lamf, y) := fun x =>
          Tcut_scaleX ϱ d hlamf S.P (fun _ => 0) q (x, y)
        have hdiff_x : ∀ x : ℝ, HasDerivAt (fun t => Tcut ϱ d lamf S.P (fun _ => 0) q (t, y))
            (lamf⁻¹ * dxT ϱ (some d) 1 S.P (fun _ => 0) qsc (x / lamf, y)) x := fun x => by
          have h1 : HasDerivAt (fun t => Tcut ϱ d 1 S.P (fun _ => 0) qsc (t, y))
              (dxT ϱ (some d) 1 S.P (fun _ => 0) qsc (x / lamf, y)) (x / lamf) := (hcd_sc.2 (x / lamf, y) hy).hasDerivAt
          have h2 : HasDerivAt (fun t : ℝ => t / lamf) (1 / lamf) x := (hasDerivAt_id x).div_const lamf
          have hcomp := h1.comp x h2
          simpa [Function.comp_def, hsc_eq, mul_comm, one_div] using hcomp
        refine ⟨fun x => (hdiff_x x).differentiableAt, ?_⟩
        have hderiv_eq : deriv (fun t => Tcut ϱ d lamf S.P (fun _ => 0) q (t, y)) =
            fun x => lamf⁻¹ * dxT ϱ (some d) 1 S.P (fun _ => 0) qsc (x / lamf, y) :=
          funext fun x => (hdiff_x x).deriv
        rw [hderiv_eq]
        exact continuous_const.mul (continuousOn_univ.1 (hcd_sc.1.comp
          ((continuous_id.div_const lamf).prodMk continuous_const).continuousOn fun x _ => ⟨trivial, hy⟩))
      have hT_per : ∀ x : ℝ, Tcut ϱ d lamf S.P (fun _ => 0) q (x + 2 * π * (N : ℝ), y) =
          Tcut ϱ d lamf S.P (fun _ => 0) q (x, y) := fun x => by
        unfold Tcut
        have hmp := measurePreserving_add_right (volume : Measure ℝ) (2 * π * (N : ℝ))
        rw [← hmp.integral_comp (Homeomorph.addRight (2 * π * (N : ℝ))).measurableEmbedding]
        refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
        refine setIntegral_congr_fun hE_meas fun y' _ => ?_
        simp only [add_sub_add_right_eq_sub]; rw [hq_per (x', y')]
      exact hdx_modes0 _ y hT_per hT_cd1 (hTcut_modes0 d hd4 y hy)
    have hcont_d0 := (hCont1 (div_pos hNpos hlamf) (d := d₀) (le_max_left _ _) le_rfl hεc.le (cmLe_zero_fun S.P 2) hqsc_per hqsc_cd1).1
    obtain ⟨M0, hM0⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * π * (N : ℝ))).prod (isCompact_symE (hi := S.P.hi) hlo)).exists_bound_of_continuousOn
      ((hcont_d0.comp ((continuous_fst.div_const lamf).prodMk continuous_snd).continuousOn
        fun p (hp : p ∈ (univ : Set ℝ) ×ˢ S.P.E) => ⟨trivial, hp.2⟩).mono (Set.prod_mono (subset_univ _) subset_rfl))
    have hlim_pt : ∀ x : ℝ, Tendsto (fun d : ℝ => dxT ϱ (some d) lamf S.P (fun _ => 0) q (x, y)) atTop
        (𝓝 (dxT ϱ none lamf S.P (fun _ => 0) q (x, y))) := fun x => by
      have h1 : Tendsto (fun d : ℝ => lamf⁻¹ * dxT ϱ (some d) 1 S.P (fun _ => 0) qsc (x / lamf, y)) atTop
          (𝓝 (lamf⁻¹ * dxT ϱ none 1 S.P (fun _ => 0) qsc (x / lamf, y))) := (ht_lim (x / lamf, y) hy).const_mul _
      have hcongr : ∀ d : ℝ, lamf⁻¹ * dxT ϱ (some d) 1 S.P (fun _ => 0) qsc (x / lamf, y) =
          dxT ϱ (some d) lamf S.P (fun _ => 0) q (x, y) := fun d => by
        have h := dxT_scaleX_cut ϱ d hlamf S.P (fun _ => 0) q (x, y)
        change lamf * dxT ϱ (some d) lamf S.P (fun _ => 0) q (x, y) = dxT ϱ (some d) 1 S.P (fun _ => 0) qsc (x / lamf, y) at h
        rw [← h, inv_mul_cancel_left₀ hlamf.ne']
      have hlim_val : dxT ϱ none lamf S.P (fun _ => 0) q (x, y) =
          lamf⁻¹ * dxT ϱ none 1 S.P (fun _ => 0) qsc (x / lamf, y) :=
        (h1.congr hcongr).limUnder_eq
      rw [hlim_val]; exact h1.congr hcongr
    have hint_lim : ∀ (w : ℝ → ℝ), Continuous w → (∀ x, |w x| ≤ 1) →
        (∀ d : ℝ, d₀ ≤ d → (∫ x in (0 : ℝ)..(2 * π * N), dxT ϱ (some d) lamf S.P (fun _ => 0) q (x, y) * w x) = 0) →
        (∫ x in (0 : ℝ)..(2 * π * N), dxT ϱ none lamf S.P (fun _ => 0) q (x, y) * w x) = 0 := by
      intro w hw_c hw_bd hzd
      have ht := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
        (F := fun (d : ℝ) (x : ℝ) => dxT ϱ (some d) lamf S.P (fun _ => 0) q (x, y) * w x)
        (f := fun x => dxT ϱ none lamf S.P (fun _ => 0) q (x, y) * w x)
        (bound := fun _ => lamf⁻¹ * (max M0 0 + C_c / d₀)) (l := atTop) (a := 0) (b := 2 * π * N)
        (by
          filter_upwards [Filter.eventually_ge_atTop d₀] with d hd
          have hc := (hCont1 (div_pos hNpos hlamf) ((le_max_left _ _).trans hd) le_rfl hεc.le (cmLe_zero_fun S.P 2) hqsc_per hqsc_cd1).1
          have hcx : Continuous (fun x => dxT ϱ (some d) lamf S.P (fun _ => 0) q (x, y) * w x) := by
            have heq : (fun x => dxT ϱ (some d) lamf S.P (fun _ => 0) q (x, y) * w x) =
                fun x => (lamf⁻¹ * dxT ϱ (some d) 1 S.P (fun _ => 0) qsc (x / lamf, y)) * w x := funext fun x => by
              have h := dxT_scaleX_cut ϱ d hlamf S.P (fun _ => 0) q (x, y)
              change lamf * dxT ϱ (some d) lamf S.P (fun _ => 0) q (x, y) = dxT ϱ (some d) 1 S.P (fun _ => 0) qsc (x / lamf, y) at h
              rw [← h, inv_mul_cancel_left₀ hlamf.ne']
            rw [heq]
            exact (continuous_const.mul (continuousOn_univ.1 (hc.comp
              ((continuous_id.div_const lamf).prodMk continuous_const).continuousOn fun x _ => ⟨trivial, hy⟩))).mul hw_c
          exact hcx.aestronglyMeasurable)
        (by
          filter_upwards [Filter.eventually_ge_atTop d₀] with d hd
          filter_upwards with x hx
          rw [uIoc_of_le h2piN.le] at hx
          rw [Real.norm_eq_abs, abs_mul]
          have hsc : dxT ϱ (some d) lamf S.P (fun _ => 0) q (x, y) =
              lamf⁻¹ * dxT ϱ (some d) 1 S.P (fun _ => 0) qsc (x / lamf, y) := by
            have h := dxT_scaleX_cut ϱ d hlamf S.P (fun _ => 0) q (x, y)
            change lamf * dxT ϱ (some d) lamf S.P (fun _ => 0) q (x, y) = dxT ϱ (some d) 1 S.P (fun _ => 0) qsc (x / lamf, y) at h
            rw [← h, inv_mul_cancel_left₀ hlamf.ne']
          have hbd1 : |dxT ϱ (some d₀) 1 S.P (fun _ => 0) qsc (x / lamf, y)| ≤ max M0 0 :=
            (show |dxT ϱ (some d₀) 1 S.P (fun _ => 0) qsc (x / lamf, y)| ≤ M0 by
              simpa [Real.norm_eq_abs] using hM0 (x, y) ⟨⟨hx.1.le, hx.2⟩, hy⟩).trans (le_max_left _ _)
          have hbd2 : |dxT ϱ (some d) 1 S.P (fun _ => 0) qsc (x / lamf, y) -
              dxT ϱ (some d₀) 1 S.P (fun _ => 0) qsc (x / lamf, y)| ≤ C_c / d₀ := by
            rw [abs_sub_comm]; exact hCauchy d₀ d le_rfl hd (x / lamf, y) hy
          have hbd3 : |dxT ϱ (some d) 1 S.P (fun _ => 0) qsc (x / lamf, y)| ≤ max M0 0 + C_c / d₀ := by
            have := abs_sub_abs_le_abs_sub (dxT ϱ (some d) 1 S.P (fun _ => 0) qsc (x / lamf, y))
              (dxT ϱ (some d₀) 1 S.P (fun _ => 0) qsc (x / lamf, y))
            linarith
          rw [hsc, abs_mul, abs_of_pos (inv_pos.2 hlamf)]
          calc lamf⁻¹ * |dxT ϱ (some d) 1 S.P (fun _ => 0) qsc (x / lamf, y)| * |w x|
              ≤ lamf⁻¹ * (max M0 0 + C_c / d₀) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hbd3 (inv_pos.2 hlamf).le) (hw_bd x) (abs_nonneg _) (by positivity)
            _ = lamf⁻¹ * (max M0 0 + C_c / d₀) := mul_one _)
        intervalIntegrable_const
        (Eventually.of_forall fun x _ => (hlim_pt x).mul_const (w x))
      have ht0 : Tendsto (fun d : ℝ => ∫ x in (0 : ℝ)..(2 * π * N), dxT ϱ (some d) lamf S.P (fun _ => 0) q (x, y) * w x)
          atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.congr' (by filter_upwards [Filter.eventually_ge_atTop d₀] with d hd; exact (hzd d hd).symm)
      exact tendsto_nhds_unique ht ht0
    refine ⟨?_, fun n hn => ⟨?_, ?_⟩⟩
    · unfold fMode0Raw
      rw [show (∫ x in (0 : ℝ)..(2 * π * N), dxT ϱ none lamf S.P (fun _ => 0) q (x, y)) =
          ∫ x in (0 : ℝ)..(2 * π * N), dxT ϱ none lamf S.P (fun _ => 0) q (x, y) * (1 : ℝ) from by simp,
        hint_lim (fun _ => 1) continuous_const (fun _ => by simp) fun d hd => by
          have h := (hdxT_d_modes0 d hd).1; unfold fMode0Raw at h
          simpa using (mul_eq_zero.1 h).resolve_left (inv_ne_zero h2piN.ne'), mul_zero]
    · unfold fModeCosRaw
      rw [hint_lim _ (by fun_prop) (fun _ => Real.abs_cos_le_one _) fun d hd => by
        have h := ((hdxT_d_modes0 d hd).2 n hn).1; unfold fModeCosRaw at h
        exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hpiN.ne'), mul_zero]
    · unfold fModeSinRaw
      rw [hint_lim _ (by fun_prop) (fun _ => Real.abs_sin_le_one _) fun d hd => by
        have h := ((hdxT_d_modes0 d hd).2 n hn).2; unfold fModeSinRaw at h
        exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hpiN.ne'), mul_zero]
  intro y hy
  have hflat_eq : ∀ x : ℝ, flatL ϱ S.P lamf 0 g (x, y) =
      -(lamf * stripU S.P y) * dxFn g (x, y) + lamf * dxT ϱ none lamf S.P (fun _ => 0) q (x, y) := fun x => by
    unfold flatL linF divΦ dxFn
    have hAZ0 : (fun t => graphAZ ϱ none S.P lamf 0 (fun _ => 0) (fun _ => 0) (t, y) * g (t, y)) =
        fun t => stripU S.P y * g (t, y) := funext fun t => by
      have h0 := graphAZ_flat_B ϱ hS (lam := lamf) 0 (t, y)
      simp only [Shear.UB, zero_mul, add_zero, hS.hU] at h0; rw [h0]
    rw [hAZ0, deriv_const_mul_field]; dsimp only [q]; simp; ring
  have hg_cd_x : ContDiff ℝ (1 : ℕ) (fun x => g (x, y)) :=
    contDiffOn_univ.1 (hg_cd1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x _ => ⟨trivial, hy⟩)
  have hdx_g_c : Continuous (fun x => dxFn g (x, y)) := (contDiff_one_iff_deriv.1 hg_cd_x).2
  have hdxT_c : Continuous (fun x => dxT ϱ none lamf S.P (fun _ => 0) q (x, y)) := by
    obtain ⟨ε_dx, hεdx, hDxC⟩ := dxT_continuousOn_anyLam ϱ hP hlamf
    have hc := hDxC (k := none) (lam := lamf) (Z := fun _ => 0) (Zs := fun _ => 0) (δ := 0) hN trivial
      ⟨by linarith, by linarith⟩ (fun _ _ => rfl) (fun _ => rfl) le_rfl hεdx.le (cmLe_zero_fun S.P 2) hq_per hq_cd1
    exact continuousOn_univ.1 (hc.comp ((continuous_id.prodMk continuous_const).continuousOn (s := univ)) fun x _ => ⟨trivial, hy⟩)
  have h1 := hdx_modes0 g y (fun x => hg_per (x, y)) hg_cd_x (hmodes0 y hy).2
  have h2 := hdxT_modes0 y hy
  have hlin_int : ∀ (w : ℝ → ℝ), Continuous w →
      (∫ x in (0 : ℝ)..(2 * π * N), dxFn g (x, y) * w x) = 0 →
      (∫ x in (0 : ℝ)..(2 * π * N), dxT ϱ none lamf S.P (fun _ => 0) q (x, y) * w x) = 0 →
      (∫ x in (0 : ℝ)..(2 * π * N), flatL ϱ S.P lamf 0 g (x, y) * w x) = 0 := fun w hw hz1 hz2 => by
    have heq : (fun x => flatL ϱ S.P lamf 0 g (x, y) * w x) =
        fun x => (-(lamf * stripU S.P y)) * (dxFn g (x, y) * w x) +
          lamf * (dxT ϱ none lamf S.P (fun _ => 0) q (x, y) * w x) := funext fun x => by rw [hflat_eq x]; ring
    have hi1 : IntervalIntegrable (fun x => (-(lamf * stripU S.P y)) * (dxFn g (x, y) * w x)) volume 0 (2 * π * N) :=
      (continuous_const.mul (hdx_g_c.mul hw)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x => lamf * (dxT ϱ none lamf S.P (fun _ => 0) q (x, y) * w x)) volume 0 (2 * π * N) :=
      (continuous_const.mul (hdxT_c.mul hw)).intervalIntegrable _ _
    rw [heq, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hz1, hz2]; ring
  refine ⟨?_, fun n hn => ⟨?_, ?_⟩⟩
  · unfold fMode0Raw
    have hz1 : (∫ x in (0 : ℝ)..(2 * π * N), dxFn g (x, y) * (1 : ℝ)) = 0 := by
      have h := h1.1; unfold fMode0Raw at h; simpa using (mul_eq_zero.1 h).resolve_left (inv_ne_zero h2piN.ne')
    have hz2 : (∫ x in (0 : ℝ)..(2 * π * N), dxT ϱ none lamf S.P (fun _ => 0) q (x, y) * (1 : ℝ)) = 0 := by
      have h := h2.1; unfold fMode0Raw at h; simpa using (mul_eq_zero.1 h).resolve_left (inv_ne_zero h2piN.ne')
    simpa using congrArg ((2 * π * (N : ℝ))⁻¹ * ·) (hlin_int (fun _ => 1) continuous_const hz1 hz2)
  · unfold fModeCosRaw
    have hz1 : (∫ x in (0 : ℝ)..(2 * π * N), dxFn g (x, y) * cos ((n : ℝ) * x / N)) = 0 := by
      have h := (h1.2 n hn).1; unfold fModeCosRaw at h; exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hpiN.ne')
    have hz2 : (∫ x in (0 : ℝ)..(2 * π * N), dxT ϱ none lamf S.P (fun _ => 0) q (x, y) * cos ((n : ℝ) * x / N)) = 0 := by
      have h := (h2.2 n hn).1; unfold fModeCosRaw at h; exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hpiN.ne')
    rw [hlin_int _ (by fun_prop) hz1 hz2, mul_zero]
  · unfold fModeSinRaw
    have hz1 : (∫ x in (0 : ℝ)..(2 * π * N), dxFn g (x, y) * sin ((n : ℝ) * x / N)) = 0 := by
      have h := (h1.2 n hn).2; unfold fModeSinRaw at h; exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hpiN.ne')
    have hz2 : (∫ x in (0 : ℝ)..(2 * π * N), dxT ϱ none lamf S.P (fun _ => 0) q (x, y) * sin ((n : ℝ) * x / N)) = 0 := by
      have h := (h2.2 n hn).2; unfold fModeSinRaw at h; exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hpiN.ne')
    rw [hlin_int _ (by fun_prop) hz1 hz2, mul_zero]

/-- Projecting a pointwise `MildSol` onto `FullGalH P.lo P.hi K 2` yields an exact `FullGalH` mild ODE!
Allows replacing the pointwise RHS `G_s` by any mode-equivalent `H_s` (`HmLe 2`) whose Fourier modes
`0 ≤ n ≤ K` agree with `G_s` on `P.E`. -/
lemma mildSol_to_fullGal_mild {P : Profile} (hP : P.IsStrip) {N K : ℕ} (hN : 1 ≤ N)
    {a b : ℝ} (hab : a ≤ b) {f G_s H_s : ℝ → ℝ × ℝ → ℝ} {B_f M_G B_H : ℝ}
    (hBf : 0 ≤ B_f) (hMG : 0 ≤ M_G) (hBH : 0 ≤ B_H)
    (hf_c : ∀ s ∈ Icc a b, ContinuousOn (f s) (univ ×ˢ P.E))
    (hf_hm : ∀ s ∈ Icc a b, HmLe (N : ℝ) P 2 (f s) B_f)
    (hf_cont : HmContOnData (N : ℝ) P 2 (Icc a b) f)
    (hG_c : ∀ s ∈ Icc a b, ContinuousOn (G_s s) (univ ×ˢ P.E))
    (hG_bd : ∀ s ∈ Icc a b, ∀ p : ℝ × ℝ, p.2 ∈ P.E → |G_s s p| ≤ M_G)
    (hG_m : ∀ p : ℝ × ℝ, p.2 ∈ P.E → AEStronglyMeasurable (fun τ => G_s τ p) (volume.restrict (Icc a b)))
    (hH_c : ∀ s ∈ Icc a b, ContinuousOn (H_s s) (univ ×ˢ P.E))
    (hH_hm : ∀ s ∈ Icc a b, HmLe (N : ℝ) P 2 (H_s s) B_H)
    (hH_m : ∀ p : ℝ × ℝ, p.2 ∈ P.E → AEStronglyMeasurable (fun τ => H_s τ p) (volume.restrict (Icc a b)))
    (hmodes_eq : ∀ τ ∈ Icc a b, ∀ y ∈ P.E,
      fMode0Raw N (G_s τ) y = fMode0Raw N (H_s τ) y ∧
      ∀ n ∈ Finset.Icc 1 K,
        fModeCosRaw N n (G_s τ) y = fModeCosRaw N n (H_s τ) y ∧
        fModeSinRaw N n (G_s τ) y = fModeSinRaw N n (H_s τ) y)
    (hmild_pt : ∀ s ∈ Icc a b, ∀ p : ℝ × ℝ, p.2 ∈ P.E → f s p - f a p = ∫ τ in a..s, G_s τ p) :
    ∃ (U : C(Icc a b, FullGalH P.lo P.hi K 2)),
      (∀ s : Icc a b, U s = fullGalProj P.lo P.hi N K 2 (f s)) ∧
      AEStronglyMeasurable (fun τ => fullGalProj P.lo P.hi N K 2 (H_s τ)) (volume.restrict (Icc a b)) ∧
      (∃ M_H : ℝ, 0 ≤ M_H ∧ ∀ τ ∈ Icc a b, ‖fullGalProj P.lo P.hi N K 2 (H_s τ)‖ ≤ M_H) ∧
      ∀ s : Icc a b, U s = U ⟨a, left_mem_Icc.mpr hab⟩ +
        ∫ τ in a..(s : ℝ), fullGalProj P.lo P.hi N K 2 (H_s τ) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have h2piN : 0 < 2 * π * (N : ℝ) := by positivity
  obtain ⟨C_ext, hCext_pos, hExt⟩ := fullGalProj_props hP 2 (by omega)
  let C_proj : ℝ := √C_ext / √(π * (N : ℝ))
  have hCproj_pos : 0 < C_proj := div_pos (Real.sqrt_pos.2 hCext_pos) (Real.sqrt_pos.2 (by positivity))
  have hU_cont : Continuous (fun s : Icc a b => fullGalProj P.lo P.hi N K 2 (f s)) := by
    rw [Metric.continuous_iff]
    intro s₁ ε hε
    obtain ⟨δ, hδ, hclose⟩ := hf_cont s₁.1 s₁.2 (ε / (2 * C_proj)) (by positivity)
    refine ⟨δ, hδ, fun s hs => ?_⟩
    have hdiff : fullGalProj P.lo P.hi N K 2 (f s) - fullGalProj P.lo P.hi N K 2 (f s₁) =
        fullGalProj P.lo P.hi N K 2 (fun p => f s p - f s₁ p) := by
      have h1 := fullGalProj_add_smul hP (K := K) hN (by omega) hBf hBf (hf_c s.1 s.2) (hf_c s₁.1 s₁.2)
        (hf_hm s.1 s.2) (hf_hm s₁.1 s₁.2) (-1)
      rw [neg_one_smul, ← sub_eq_add_neg] at h1
      rw [← h1]; congr 1; funext p; ring
    rw [dist_eq_norm, hdiff]
    have hbd := (hExt (K := K) hN (by positivity) ((hf_c s.1 s.2).sub (hf_c s₁.1 s₁.2))
      (hclose s.1 s.2 (by simpa [Subtype.dist_eq, Real.dist_eq] using hs))).2.2.2
    have hsimp : C_proj * (ε / (2 * C_proj)) = ε / 2 := by field_simp [hCproj_pos.ne']
    calc ‖fullGalProj P.lo P.hi N K 2 (fun p => f s p - f s₁ p)‖
        ≤ C_proj * (ε / (2 * C_proj)) := hbd
      _ = ε / 2 := hsimp
      _ < ε := half_lt_self hε
  let U : C(Icc a b, FullGalH P.lo P.hi K 2) := ⟨fun s => fullGalProj P.lo P.hi N K 2 (f s), hU_cont⟩
  have hH_proj_m : AEStronglyMeasurable (fun τ => fullGalProj P.lo P.hi N K 2 (H_s τ)) (volume.restrict (Icc a b)) :=
    aestronglyMeasurable_fullGalProj hP hN (by omega) measurableSet_Icc hBH hH_c hH_hm hH_m
  let M_H : ℝ := C_proj * B_H
  have hMH_nn : 0 ≤ M_H := mul_nonneg hCproj_pos.le hBH
  have hH_proj_bd : ∀ τ ∈ Icc a b, ‖fullGalProj P.lo P.hi N K 2 (H_s τ)‖ ≤ M_H := fun τ hτ =>
    (hExt (K := K) hN hBH (hH_c τ hτ) (hH_hm τ hτ)).2.2.2
  refine ⟨U, fun _ => rfl, hH_proj_m, ⟨M_H, hMH_nn, hH_proj_bd⟩, ?_⟩
  intro s
  have hH_ii : IntervalIntegrable (fun τ => fullGalProj P.lo P.hi N K 2 (H_s τ)) volume a (s : ℝ) := by
    have hi : IntegrableOn (fun τ => fullGalProj P.lo P.hi N K 2 (H_s τ)) (Icc a b) volume := by
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_H)).mono' hH_proj_m ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact hH_proj_bd τ hτ
    exact (hi.mono_set (uIcc_subset_Icc (left_mem_Icc.mpr hab) s.2)).intervalIntegrable
  have hfub_w : ∀ (y : ℝ) (hy : y ∈ P.E) (w : ℝ → ℝ), Continuous w → (∀ x, |w x| ≤ 1) →
      (∫ x in (0 : ℝ)..(2 * π * N), (f s (x, y) - f a (x, y)) * w x) =
        ∫ τ in a..(s : ℝ), (∫ x in (0 : ℝ)..(2 * π * N), G_s τ (x, y) * w x) := by
    intro y hy w hw_c hw_bd
    let μτ : Measure ℝ := volume.restrict (Ioc a (s : ℝ))
    let μx : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π * N))
    let H : ℝ × ℝ → ℝ := fun z => G_s z.1 (z.2, y) * w z.2
    have hH_m : AEStronglyMeasurable H (μτ.prod μx) := by
      let xn : ℕ → ℝ → ℝ := fun k x => ((⌊(2 : ℝ) ^ k * x⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k
      let Hk : ℕ → ℝ × ℝ → ℝ := fun k z => G_s z.1 (xn k z.2, y) * w (xn k z.2)
      have hHk_m : ∀ k : ℕ, AEStronglyMeasurable (Hk k) (μτ.prod μx) := fun k => by
        have hpart : ∀ z : ℝ × ℝ, Hk k z =
            ∑' m : ℤ, ({z : ℝ × ℝ | ⌊(2 : ℝ) ^ k * z.2⌋ = m}).indicator
              (fun z => G_s z.1 (((m : ℝ) / (2 : ℝ) ^ k), y) * w ((m : ℝ) / (2 : ℝ) ^ k)) z := fun z => by
          rw [tsum_eq_single (⌊(2 : ℝ) ^ k * z.2⌋)]
          · simp [Hk, xn]
          · intro m hm; rw [Set.indicator_of_notMem]; simp [Ne.symm hm]
        have hsum_m : AEStronglyMeasurable (fun z : ℝ × ℝ =>
            ∑' m : ℤ, ({z : ℝ × ℝ | ⌊(2 : ℝ) ^ k * z.2⌋ = m}).indicator
              (fun z => G_s z.1 (((m : ℝ) / (2 : ℝ) ^ k), y) * w ((m : ℝ) / (2 : ℝ) ^ k)) z) (μτ.prod μx) := by
          refine AEStronglyMeasurable.tsum fun m => ?_
          have hset_m : MeasurableSet {z : ℝ × ℝ | ⌊(2 : ℝ) ^ k * z.2⌋ = m} :=
            (Int.measurable_floor.comp (measurable_const.mul measurable_snd)) (measurableSet_singleton m)
          have hslice : AEStronglyMeasurable (fun τ : ℝ => G_s τ (((m : ℝ) / (2 : ℝ) ^ k), y) * w ((m : ℝ) / (2 : ℝ) ^ k)) μτ :=
            ((hG_m (_, y) hy).mono_measure (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl s.2.2)) le_rfl)).mul_const _
          exact (hslice.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).indicator hset_m
        exact hsum_m.congr (Eventually.of_forall fun z => (hpart z).symm)
      refine aestronglyMeasurable_of_tendsto_ae atTop hHk_m ?_
      have hmem : ∀ᵐ z : ℝ × ℝ ∂(μτ.prod μx), z.1 ∈ Ioc a (s : ℝ) := by
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz; exact hz.1
      filter_upwards [hmem] with z hz
      have hτJ : z.1 ∈ Icc a b := ⟨hz.1.le, hz.2.trans s.2.2⟩
      have hxc : Continuous (fun x => G_s z.1 (x, y) * w x) :=
        (continuousOn_univ.1 ((hG_c z.1 hτJ).comp
          ((continuous_id.prodMk continuous_const).continuousOn (s := univ)) fun x _ => ⟨trivial, hy⟩)).mul hw_c
      have hxn : Tendsto (fun k => xn k z.2) atTop (𝓝 z.2) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
        refine ⟨M, fun k hk => ?_⟩
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hfl1 : ((⌊(2 : ℝ) ^ k * z.2⌋ : ℤ) : ℝ) ≤ (2 : ℝ) ^ k * z.2 := Int.floor_le _
        have hfl2 : (2 : ℝ) ^ k * z.2 < ((⌊(2 : ℝ) ^ k * z.2⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
        rw [Real.dist_eq, abs_lt]
        have h1 : (1 : ℝ) / (2 : ℝ) ^ k < ε := by
          have hk2 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
          have hMk : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have : 1 / ε < (2 : ℝ) ^ k := hM.trans (hMk.trans_lt hk2)
          exact (div_lt_iff₀ h2pos).2 ((div_lt_iff₀ hε).1 this |>.trans_eq (mul_comm _ _))
        constructor <;> dsimp only [xn]
        · rw [div_sub' h2pos.ne', lt_div_iff₀ h2pos]; linarith [(div_lt_iff₀ h2pos).1 h1]
        · rw [div_sub' h2pos.ne', div_lt_iff₀ h2pos]; linarith [mul_pos hε h2pos]
      exact (hxc.tendsto z.2).comp hxn
    have hH_int : Integrable H (μτ.prod μx) := by
      have : IsFiniteMeasure μτ := ⟨by simp [μτ]⟩
      have : IsFiniteMeasure μx := ⟨by simp [μx]⟩
      refine (integrable_const M_G).mono' hH_m ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
      have hτJ : z.1 ∈ Icc a b := ⟨hz.1.1.le, hz.1.2.trans s.2.2⟩
      dsimp only [H]; rw [Real.norm_eq_abs, abs_mul]
      calc |G_s z.1 (z.2, y)| * |w z.2| ≤ M_G * 1 :=
            mul_le_mul (hG_bd z.1 hτJ (z.2, y) hy) (hw_bd z.2) (abs_nonneg _) hMG
        _ = M_G := mul_one _
    have hlhs : (∫ x in (0 : ℝ)..(2 * π * N), (f s (x, y) - f a (x, y)) * w x) = ∫ z, H z ∂(μτ.prod μx) := by
      rw [intervalIntegral.integral_of_le h2piN.le, integral_prod_symm H hH_int]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [H]
      rw [hmild_pt s.1 s.2 (x, y) hy, intervalIntegral.integral_of_le s.2.1, ← integral_mul_const]
    rw [hlhs, integral_prod H hH_int, intervalIntegral.integral_of_le s.2.1]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    exact (intervalIntegral.integral_of_le h2piN.le).symm
  have hcomp_eq : ∀ {u₁ u₂ : H1D P.lo P.hi 2},
      (∀ y ∈ P.E, H1D.derivRep P.lo P.hi 2 u₁ 0 y = H1D.derivRep P.lo P.hi 2 u₂ 0 y) → u₁ = u₂ := fun {u₁ u₂} h => by
    refine H1D.ext_of_derivL2_zero hlo hlt 2 ?_
    ext1
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt 2 0 (Nat.zero_le 2) u₁,
      H1D.derivL2CLM_coeFn hlo hlt 2 0 (Nat.zero_le 2) u₂,
      ae_restrict_mem (measurableSet_symE hlo)] with y h1 h2 hy
    rw [h1, h2, h y hy]
  obtain ⟨hs0, hscs, _, _⟩ := hExt (K := K) hN hBf (hf_c s.1 s.2) (hf_hm s.1 s.2)
  obtain ⟨ha0, hacs, _, _⟩ := hExt (K := K) hN hBf (hf_c a (left_mem_Icc.mpr hab)) (hf_hm a (left_mem_Icc.mpr hab))
  rw [eq_add_of_sub_eq' (a := U s) (b := U ⟨a, left_mem_Icc.mpr hab⟩)]
  apply Prod.ext
  · refine hcomp_eq fun y hy => ?_
    have hy' : y ∈ symE P.lo P.hi := hy
    let ev : FullGalH P.lo P.hi K 2 →L[ℝ] ℝ := (H1D.evalCLM hlo hlt 2 0 (by omega) y hy').comp (ContinuousLinearMap.fst ℝ _ _)
    have hL : H1D.derivRep P.lo P.hi 2 (U s - U ⟨a, left_mem_Icc.mpr hab⟩).1 0 y =
        fMode0Raw N (f s) y - fMode0Raw N (f a) y := by
      have := map_sub ev (U s) (U ⟨a, left_mem_Icc.mpr hab⟩)
      change H1D.evalCLM hlo hlt 2 0 (by omega) y hy' (U s - U ⟨a, left_mem_Icc.mpr hab⟩).1 =
        H1D.evalCLM hlo hlt 2 0 (by omega) y hy' (fullGalProj P.lo P.hi N K 2 (f s)).1 -
        H1D.evalCLM hlo hlt 2 0 (by omega) y hy' (fullGalProj P.lo P.hi N K 2 (f a)).1 at this
      rw [H1D.evalCLM_apply, H1D.evalCLM_apply, H1D.evalCLM_apply] at this
      rw [this, hs0 y hy, ha0 y hy]
    have hR : H1D.derivRep P.lo P.hi 2 (∫ τ in a..(s : ℝ), fullGalProj P.lo P.hi N K 2 (H_s τ)).1 0 y =
        ∫ τ in a..(s : ℝ), fMode0Raw N (G_s τ) y := by
      have hcomm := ev.intervalIntegral_comp_comm hH_ii
      change ∫ τ in a..(s : ℝ), H1D.evalCLM hlo hlt 2 0 (by omega) y hy' (fullGalProj P.lo P.hi N K 2 (H_s τ)).1 =
        H1D.evalCLM hlo hlt 2 0 (by omega) y hy' (∫ τ in a..(s : ℝ), fullGalProj P.lo P.hi N K 2 (H_s τ)).1 at hcomm
      rw [H1D.evalCLM_apply] at hcomm
      rw [← hcomm]
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      have hτJ : τ ∈ Icc a b := uIcc_subset_Icc (left_mem_Icc.mpr hab) s.2 hτ
      rw [H1D.evalCLM_apply, (hExt (K := K) hN hBH (hH_c τ hτJ) (hH_hm τ hτJ)).1 y hy, (hmodes_eq τ hτJ y hy).1]
    rw [hL, hR]; unfold fMode0Raw
    have h1_c : Continuous (fun x => f s (x, y)) :=
      continuousOn_univ.1 ((hf_c s.1 s.2).comp ((continuous_id.prodMk continuous_const).continuousOn (s := univ)) fun x _ => ⟨trivial, hy⟩)
    have h2_c : Continuous (fun x => f a (x, y)) :=
      continuousOn_univ.1 ((hf_c a (left_mem_Icc.mpr hab)).comp ((continuous_id.prodMk continuous_const).continuousOn (s := univ)) fun x _ => ⟨trivial, hy⟩)
    rw [← mul_sub, ← intervalIntegral.integral_sub (h1_c.intervalIntegrable _ _) (h2_c.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    congr 1
    simpa using hfub_w y hy (fun _ => 1) continuous_const (fun _ => by simp)
  · funext n; apply Prod.ext
    · refine hcomp_eq fun y hy => ?_
      have hy' : y ∈ symE P.lo P.hi := hy
      let ev : FullGalH P.lo P.hi K 2 →L[ℝ] ℝ :=
        (H1D.evalCLM hlo hlt 2 0 (by omega) y hy').comp
          ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.proj n).comp (ContinuousLinearMap.snd ℝ _ _)))
      have hL : H1D.derivRep P.lo P.hi 2 ((U s - U ⟨a, left_mem_Icc.mpr hab⟩).2 n).1 0 y =
          fModeCosRaw N n.1 (f s) y - fModeCosRaw N n.1 (f a) y := by
        have := map_sub ev (U s) (U ⟨a, left_mem_Icc.mpr hab⟩)
        change H1D.evalCLM hlo hlt 2 0 (by omega) y hy' ((U s - U ⟨a, left_mem_Icc.mpr hab⟩).2 n).1 =
          H1D.evalCLM hlo hlt 2 0 (by omega) y hy' ((fullGalProj P.lo P.hi N K 2 (f s)).2 n).1 -
          H1D.evalCLM hlo hlt 2 0 (by omega) y hy' ((fullGalProj P.lo P.hi N K 2 (f a)).2 n).1 at this
        rw [H1D.evalCLM_apply, H1D.evalCLM_apply, H1D.evalCLM_apply] at this
        rw [this, (hscs n y hy).1, (hacs n y hy).1]
      have hR : H1D.derivRep P.lo P.hi 2 ((∫ τ in a..(s : ℝ), fullGalProj P.lo P.hi N K 2 (H_s τ)).2 n).1 0 y =
          ∫ τ in a..(s : ℝ), fModeCosRaw N n.1 (G_s τ) y := by
        have hcomm := ev.intervalIntegral_comp_comm hH_ii
        change ∫ τ in a..(s : ℝ), H1D.evalCLM hlo hlt 2 0 (by omega) y hy' ((fullGalProj P.lo P.hi N K 2 (H_s τ)).2 n).1 =
          H1D.evalCLM hlo hlt 2 0 (by omega) y hy' ((∫ τ in a..(s : ℝ), fullGalProj P.lo P.hi N K 2 (H_s τ)).2 n).1 at hcomm
        rw [H1D.evalCLM_apply] at hcomm; rw [← hcomm]
        refine intervalIntegral.integral_congr fun τ hτ => ?_
        have hτJ : τ ∈ Icc a b := uIcc_subset_Icc (left_mem_Icc.mpr hab) s.2 hτ
        rw [H1D.evalCLM_apply, ((hExt (K := K) hN hBH (hH_c τ hτJ) (hH_hm τ hτJ)).2.1 n y hy).1,
          ((hmodes_eq τ hτJ y hy).2 n.1 n.2).1]
      rw [hL, hR]; unfold fModeCosRaw
      have h1_c : Continuous (fun x => f s (x, y) * cos ((n.1 : ℝ) * x / N)) :=
        (continuousOn_univ.1 ((hf_c s.1 s.2).comp ((continuous_id.prodMk continuous_const).continuousOn (s := univ)) fun x _ => ⟨trivial, hy⟩)).mul (by fun_prop)
      have h2_c : Continuous (fun x => f a (x, y) * cos ((n.1 : ℝ) * x / N)) :=
        (continuousOn_univ.1 ((hf_c a (left_mem_Icc.mpr hab)).comp ((continuous_id.prodMk continuous_const).continuousOn (s := univ)) fun x _ => ⟨trivial, hy⟩)).mul (by fun_prop)
      rw [← mul_sub, ← intervalIntegral.integral_sub (h1_c.intervalIntegrable _ _) (h2_c.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]
      congr 1
      have hsub : (fun x => f s (x, y) * cos ((n.1 : ℝ) * x / N) - f a (x, y) * cos ((n.1 : ℝ) * x / N)) =
          fun x => (f s (x, y) - f a (x, y)) * cos ((n.1 : ℝ) * x / N) := funext fun x => by ring
      rw [hsub]; exact hfub_w y hy _ (by fun_prop) (fun _ => Real.abs_cos_le_one _)
    · refine hcomp_eq fun y hy => ?_
      have hy' : y ∈ symE P.lo P.hi := hy
      let ev : FullGalH P.lo P.hi K 2 →L[ℝ] ℝ :=
        (H1D.evalCLM hlo hlt 2 0 (by omega) y hy').comp
          ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.proj n).comp (ContinuousLinearMap.snd ℝ _ _)))
      have hL : H1D.derivRep P.lo P.hi 2 ((U s - U ⟨a, left_mem_Icc.mpr hab⟩).2 n).2 0 y =
          fModeSinRaw N n.1 (f s) y - fModeSinRaw N n.1 (f a) y := by
        have := map_sub ev (U s) (U ⟨a, left_mem_Icc.mpr hab⟩)
        change H1D.evalCLM hlo hlt 2 0 (by omega) y hy' ((U s - U ⟨a, left_mem_Icc.mpr hab⟩).2 n).2 =
          H1D.evalCLM hlo hlt 2 0 (by omega) y hy' ((fullGalProj P.lo P.hi N K 2 (f s)).2 n).2 -
          H1D.evalCLM hlo hlt 2 0 (by omega) y hy' ((fullGalProj P.lo P.hi N K 2 (f a)).2 n).2 at this
        rw [H1D.evalCLM_apply, H1D.evalCLM_apply, H1D.evalCLM_apply] at this
        rw [this, (hscs n y hy).2, (hacs n y hy).2]
      have hR : H1D.derivRep P.lo P.hi 2 ((∫ τ in a..(s : ℝ), fullGalProj P.lo P.hi N K 2 (H_s τ)).2 n).2 0 y =
          ∫ τ in a..(s : ℝ), fModeSinRaw N n.1 (G_s τ) y := by
        have hcomm := ev.intervalIntegral_comp_comm hH_ii
        change ∫ τ in a..(s : ℝ), H1D.evalCLM hlo hlt 2 0 (by omega) y hy' ((fullGalProj P.lo P.hi N K 2 (H_s τ)).2 n).2 =
          H1D.evalCLM hlo hlt 2 0 (by omega) y hy' ((∫ τ in a..(s : ℝ), fullGalProj P.lo P.hi N K 2 (H_s τ)).2 n).2 at hcomm
        rw [H1D.evalCLM_apply] at hcomm; rw [← hcomm]
        refine intervalIntegral.integral_congr fun τ hτ => ?_
        have hτJ : τ ∈ Icc a b := uIcc_subset_Icc (left_mem_Icc.mpr hab) s.2 hτ
        rw [H1D.evalCLM_apply, ((hExt (K := K) hN hBH (hH_c τ hτJ) (hH_hm τ hτJ)).2.1 n y hy).2,
          ((hmodes_eq τ hτJ y hy).2 n.1 n.2).2]
      rw [hL, hR]; unfold fModeSinRaw
      have h1_c : Continuous (fun x => f s (x, y) * sin ((n.1 : ℝ) * x / N)) :=
        (continuousOn_univ.1 ((hf_c s.1 s.2).comp ((continuous_id.prodMk continuous_const).continuousOn (s := univ)) fun x _ => ⟨trivial, hy⟩)).mul (by fun_prop)
      have h2_c : Continuous (fun x => f a (x, y) * sin ((n.1 : ℝ) * x / N)) :=
        (continuousOn_univ.1 ((hf_c a (left_mem_Icc.mpr hab)).comp ((continuous_id.prodMk continuous_const).continuousOn (s := univ)) fun x _ => ⟨trivial, hy⟩)).mul (by fun_prop)
      rw [← mul_sub, ← intervalIntegral.integral_sub (h1_c.intervalIntegrable _ _) (h2_c.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]
      congr 1
      have hsub : (fun x => f s (x, y) * sin ((n.1 : ℝ) * x / N) - f a (x, y) * sin ((n.1 : ℝ) * x / N)) =
          fun x => (f s (x, y) - f a (x, y)) * sin ((n.1 : ℝ) * x / N) := funext fun x => by ring
      rw [hsub]; exact hfub_w y hy _ (by fun_prop) (fun _ => Real.abs_sin_le_one _)

private def boxInvFn (Xbox Rbox : ℝ) (z : ℝ × ℝ) : ℝ :=
  if |z.1| ≤ Xbox ∧ |z.2| ≤ Rbox then (√(z.1 ^ 2 + z.2 ^ 2))⁻¹ else 0

private lemma boxInvFn_nonneg (Xbox Rbox : ℝ) (z : ℝ × ℝ) : 0 ≤ boxInvFn Xbox Rbox z := by
  unfold boxInvFn; split_ifs; exact inv_nonneg.2 (Real.sqrt_nonneg _); exact le_rfl

private lemma integrable_boxInv (Xbox Rbox : ℝ) :
    Integrable (boxInvFn Xbox Rbox) (volume : Measure (ℝ × ℝ)) := by
  let R : ℝ := max 1 (max Xbox Rbox)
  obtain ⟨henv, _⟩ := SmoothVel.integrable_strip_env (le_max_left 1 (max Xbox Rbox))
  have h1 : Integrable ((univ ×ˢ Icc (-R) R).indicator (fun z : ℝ × ℝ =>
      if √(z.1 ^ 2 + z.2 ^ 2) ≤ 1 then (√(z.1 ^ 2 + z.2 ^ 2))⁻¹
      else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹)) volume :=
    (integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Icc)).2 henv
  have hmeas : Measurable (boxInvFn Xbox Rbox) :=
    Measurable.ite ((measurableSet_le (continuous_abs.comp continuous_fst).measurable measurable_const).inter
      (measurableSet_le (continuous_abs.comp continuous_snd).measurable measurable_const))
      ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt.measurable.inv measurable_const
  refine (h1.const_mul (max 1 (Xbox ^ 2))).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (boxInvFn_nonneg Xbox Rbox z)]
  unfold boxInvFn
  by_cases hz : |z.1| ≤ Xbox ∧ |z.2| ≤ Rbox
  · simp only [hz, and_self, ↓reduceIte]
    have hmem : z ∈ (univ : Set ℝ) ×ˢ Icc (-R) R :=
      ⟨trivial, abs_le.1 (hz.2.trans ((le_max_right Xbox Rbox).trans (le_max_right 1 _)))⟩
    rw [Set.indicator_of_mem hmem]
    by_cases hr1 : √(z.1 ^ 2 + z.2 ^ 2) ≤ 1
    · simp only [hr1, ↓reduceIte]
      calc (√(z.1 ^ 2 + z.2 ^ 2))⁻¹ = 1 * (√(z.1 ^ 2 + z.2 ^ 2))⁻¹ := (one_mul _).symm
        _ ≤ max 1 (Xbox ^ 2) * (√(z.1 ^ 2 + z.2 ^ 2))⁻¹ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.2 (Real.sqrt_nonneg _))
    · simp only [hr1, ↓reduceIte]
      have hinv1 : (√(z.1 ^ 2 + z.2 ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_not_ge hr1)
      by_cases hx1 : |z.1| ≤ 1
      · simp only [hx1, ↓reduceIte, mul_one]; exact hinv1.trans (le_max_left _ _)
      · simp only [hx1, ↓reduceIte]
        have hxpos : 0 < |z.1| := lt_of_lt_of_le zero_lt_one (le_of_not_ge hx1)
        have hsq : |z.1| ^ 2 ≤ Xbox ^ 2 := pow_le_pow_left₀ hxpos.le hz.1 2
        calc (√(z.1 ^ 2 + z.2 ^ 2))⁻¹ ≤ 1 := hinv1
          _ = |z.1| ^ 2 * (|z.1| ^ 2)⁻¹ := by field_simp [hxpos.ne']
          _ ≤ Xbox ^ 2 * (|z.1| ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hsq (by positivity)
          _ ≤ max 1 (Xbox ^ 2) * (|z.1| ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · simp only [hz, ↓reduceIte]
    refine mul_nonneg (by positivity) ?_
    by_cases hmem : z ∈ (univ : Set ℝ) ×ˢ Icc (-R) R
    · rw [Set.indicator_of_mem hmem]; split_ifs; exact inv_nonneg.2 (Real.sqrt_nonneg _); exact zero_le_one; positivity
    · rw [Set.indicator_of_notMem hmem]

private lemma Gcut_le_boxInv (ϱ : GevreyBump) {P : Profile}
    {σ lamf d₀ : ℝ} (hσ : 0 < σ) (hd₀ : 0 < d₀) (hlam_lo : σ / 2 ≤ lamf) (hlam_hi : lamf ≤ 2 * σ)
    {y : ℝ} (hy : y ∈ P.E) {w : ℝ × ℝ} (hw : w.2 ∈ P.E) :
    Gcut ϱ d₀ (w.1 / lamf, y - w.2) ≤
      ((2 * π)⁻¹ * max 1 (2 * σ)) * boxInvFn (2 * σ * d₀) (2 * P.hi) (w.1, y - w.2) := by
  have hlamf : 0 < lamf := by linarith
  unfold boxInvFn
  by_cases hu : |w.1| ≤ lamf * d₀
  · have huX : |w.1| ≤ 2 * σ * d₀ := hu.trans (mul_le_mul_of_nonneg_right hlam_hi hd₀.le)
    have hyv : |y - w.2| ≤ 2 * P.hi := (abs_sub _ _).trans (by linarith [hy.2, hw.2])
    simp only [huX, hyv, and_self, ↓reduceIte]; unfold Gcut
    have hrad_le : √(w.1 ^ 2 + (y - w.2) ^ 2) ≤ max 1 (2 * σ) * √((w.1 / lamf) ^ 2 + (y - w.2) ^ 2) := by
      have h1 : w.1 ^ 2 + (y - w.2) ^ 2 ≤ (max 1 (2 * σ)) ^ 2 * ((w.1 / lamf) ^ 2 + (y - w.2) ^ 2) := by
        have hl1 : lamf ^ 2 ≤ (max 1 (2 * σ)) ^ 2 := pow_le_pow_left₀ hlamf.le (hlam_hi.trans (le_max_right _ _)) 2
        have hl2 : (1 : ℝ) ≤ (max 1 (2 * σ)) ^ 2 := by nlinarith [le_max_left (1 : ℝ) (2 * σ)]
        have hw1 : w.1 ^ 2 = lamf ^ 2 * (w.1 / lamf) ^ 2 := by field_simp [hlamf.ne']
        nlinarith [sq_nonneg (w.1 / lamf), sq_nonneg (y - w.2)]
      calc √(w.1 ^ 2 + (y - w.2) ^ 2)
          ≤ √((max 1 (2 * σ)) ^ 2 * ((w.1 / lamf) ^ 2 + (y - w.2) ^ 2)) := Real.sqrt_le_sqrt h1
        _ = max 1 (2 * σ) * √((w.1 / lamf) ^ 2 + (y - w.2) ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    by_cases hrz : √(w.1 ^ 2 + (y - w.2) ^ 2) = 0
    · have hsq0 : w.1 ^ 2 + (y - w.2) ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).1 hrz
      have hw0 : w.1 = 0 ∧ y - w.2 = 0 :=
        ⟨sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (y - w.2)]), sq_eq_zero_iff.1 (by nlinarith [sq_nonneg w.1])⟩
      simp [hw0.1, hw0.2]
    · have hrpos : 0 < √(w.1 ^ 2 + (y - w.2) ^ 2) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hrz)
      have hr2pos : 0 < √((w.1 / lamf) ^ 2 + (y - w.2) ^ 2) := by
        by_contra hle; push Not at hle
        rw [le_antisymm hle (Real.sqrt_nonneg _), mul_zero] at hrad_le; linarith
      have hinv : (√((w.1 / lamf) ^ 2 + (y - w.2) ^ 2))⁻¹ ≤ max 1 (2 * σ) * (√(w.1 ^ 2 + (y - w.2) ^ 2))⁻¹ := by
        rw [inv_le_comm₀ hr2pos (by positivity), mul_inv, inv_inv, mul_comm]
        calc √(w.1 ^ 2 + (y - w.2) ^ 2) * (max 1 (2 * σ))⁻¹
            ≤ (max 1 (2 * σ) * √((w.1 / lamf) ^ 2 + (y - w.2) ^ 2)) * (max 1 (2 * σ))⁻¹ :=
              mul_le_mul_of_nonneg_right hrad_le (by positivity)
          _ = √((w.1 / lamf) ^ 2 + (y - w.2) ^ 2) := by field_simp [(lt_of_lt_of_le zero_lt_one (le_max_left 1 _)).ne']
      have h1 : ϱ.toFun (w.1 / lamf / d₀) * ϱ.toFun ((y - w.2) / d₀) ≤ 1 :=
        (mul_le_mul (ϱ.range _).2 (ϱ.range _).2 (ϱ.range _).1 zero_le_one).trans (by norm_num)
      rw [div_eq_mul_inv, mul_inv]
      calc ϱ.toFun (w.1 / lamf / d₀) * ϱ.toFun ((y - w.2) / d₀) * ((2 * π)⁻¹ * (√((w.1 / lamf) ^ 2 + (y - w.2) ^ 2))⁻¹)
          ≤ 1 * ((2 * π)⁻¹ * (max 1 (2 * σ) * (√(w.1 ^ 2 + (y - w.2) ^ 2))⁻¹)) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_left hinv (by positivity)) (by positivity) zero_le_one
        _ = (2 * π)⁻¹ * max 1 (2 * σ) * (√(w.1 ^ 2 + (y - w.2) ^ 2))⁻¹ := by ring
  · obtain ⟨r0, hr0, hsupp⟩ := ϱ.support
    have h0 : ϱ.toFun (w.1 / lamf / d₀) = 0 := hsupp _ (le_of_lt (by
      rw [abs_div, abs_div, abs_of_pos hlamf, abs_of_pos hd₀, div_div]
      exact lt_of_lt_of_le hr0 ((one_le_div (by positivity)).2 (le_of_not_ge hu))))
    have hnon : 0 ≤ ((2 * π)⁻¹ * max 1 (2 * σ)) *
        (if |w.1| ≤ 2 * σ * d₀ ∧ |y - w.2| ≤ 2 * P.hi then (√(w.1 ^ 2 + (y - w.2) ^ 2))⁻¹ else 0) := by
      refine mul_nonneg (by positivity) ?_; split_ifs; exact inv_nonneg.2 (Real.sqrt_nonneg _); exact le_rfl
    simpa [Gcut, h0] using hnon

private lemma flatL_cut_pt_bound (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {σ d₀ M_p : ℝ} (hσ : 0 < σ) (hd₀_4 : 4 * (P.hi + 1) ≤ d₀) (hMp : 0 < M_p)
    (hp_sm : ContDiff ℝ ∞ P.p) (hp_bd : ∀ y ∈ P.E, |P.p y| ≤ M_p)
    {N : ℕ} {lamf : ℝ} {g : ℝ × ℝ → ℝ} {B : ℝ}
    (hN : 1 ≤ N) (hlam_lo : σ / 2 ≤ lamf) (hlam_hi : lamf ≤ 2 * σ) (hB : 0 ≤ B)
    (hg_per : PerX (N : ℝ) g) (hg_cd1 : ContDiffOn ℝ (1 : ℕ) g (univ ×ˢ P.E))
    (hg_pt : ∀ r : ℝ × ℝ, r.2 ∈ P.E → |g r| ≤ B ∧ |dxFn g r| ≤ B)
    {p : ℝ × ℝ} (hp : p.2 ∈ P.E) :
    |lamf * dxT ϱ (some d₀) lamf P (fun _ => 0) (fun r => P.p r.2 * g r) p| ≤
      ((2 * π)⁻¹ * max 1 (2 * σ) * (∫ z : ℝ × ℝ, boxInvFn (2 * σ * d₀) (2 * P.hi) z) * M_p) * B := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hE_meas : MeasurableSet P.E := measurableSet_symE hlo
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hlamf : 0 < lamf := by linarith
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le (by linarith) hd₀_4
  obtain ⟨ε_c, hεc, hCont1⟩ := dxT_some_continuousOn_and_diff ϱ hP
  let q : ℝ × ℝ → ℝ := fun r => P.p r.2 * g r
  have hq_per : PerX (N : ℝ) q := fun r => by dsimp only [q]; rw [hg_per r]
  have hq_cd1 : ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E) :=
    ((hp_sm.of_le (by simp)).comp contDiff_snd).contDiffOn.mul hg_cd1
  let μuy : Measure (ℝ × ℝ) := volume.prod (volume.restrict P.E)
  have hμeq : μuy = volume.restrict (univ ×ˢ P.E) := by
    dsimp only [μuy]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hbox_int : Integrable (boxInvFn (2 * σ * d₀) (2 * P.hi)) (volume : Measure (ℝ × ℝ)) :=
    integrable_boxInv (2 * σ * d₀) (2 * P.hi)
  have hmp2 : MeasurePreserving (fun w : ℝ × ℝ => (w.1, p.2 - w.2)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_sub_left volume p.2)
  have hcomp_box : Integrable (fun w : ℝ × ℝ => boxInvFn (2 * σ * d₀) (2 * P.hi) (w.1, p.2 - w.2)) volume :=
    (hmp2.integrable_comp_emb ((Homeomorph.refl ℝ).prodCongr (Homeomorph.subLeft p.2)).measurableEmbedding).2 hbox_int
  have hdom_G : Integrable (fun w : ℝ × ℝ => ((2 * π)⁻¹ * max 1 (2 * σ)) * boxInvFn (2 * σ * d₀) (2 * P.hi) (w.1, p.2 - w.2)) μuy := by
    rw [hμeq]; exact hcomp_box.integrableOn.const_mul _
  have hdiff_int : ∀ x : ℝ, Integrable (fun w : ℝ × ℝ => Gcut ϱ d₀ (w.1 / lamf, p.2 - w.2) * q (x - w.1, w.2)) μuy := fun x => by
    refine (hdom_G.const_mul (M_p * B)).mono' ?_ ?_
    · have hGm : AEStronglyMeasurable (fun w : ℝ × ℝ => Gcut ϱ d₀ (w.1 / lamf, p.2 - w.2)) μuy :=
        ((NearPot.Gcut_measurable ϱ d₀).comp ((measurable_fst.div_const lamf).prodMk (measurable_const.sub measurable_snd))).aestronglyMeasurable
      have hqm : AEStronglyMeasurable (fun w : ℝ × ℝ => q (x - w.1, w.2)) μuy := by
        rw [hμeq]
        exact (hq_cd1.continuousOn.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
          fun w (hw : w ∈ (univ : Set ℝ) ×ˢ P.E) => ⟨trivial, hw.2⟩).aestronglyMeasurable (MeasurableSet.univ.prod hE_meas)
      exact hGm.mul hqm
    · rw [hμeq]; filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hE_meas)] with w hw
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d₀ _)]
      have hq_le : |q (x - w.1, w.2)| ≤ M_p * B := by
        dsimp only [q]; rw [abs_mul]; exact mul_le_mul (hp_bd w.2 hw.2) (hg_pt (x - w.1, w.2) hw.2).1 (abs_nonneg _) hMp.le
      have hG_le := Gcut_le_boxInv ϱ hσ hd₀_pos hlam_lo hlam_hi hp hw.2
      calc Gcut ϱ d₀ (w.1 / lamf, p.2 - w.2) * |q (x - w.1, w.2)|
          ≤ (((2 * π)⁻¹ * max 1 (2 * σ)) * boxInvFn (2 * σ * d₀) (2 * P.hi) (w.1, p.2 - w.2)) * (M_p * B) :=
            mul_le_mul hG_le hq_le (abs_nonneg _) (mul_nonneg (by positivity) (boxInvFn_nonneg _ _ _))
        _ = M_p * B * ((2 * π)⁻¹ * max 1 (2 * σ) * boxInvFn (2 * σ * d₀) (2 * P.hi) (w.1, p.2 - w.2)) := by ring
  let Φ : ℝ → ℝ := fun t => lamf * Tcut ϱ d₀ lamf P (fun _ => 0) q (t, p.2)
  have hT_sub : ∀ x : ℝ, Φ x = ∫ w : ℝ × ℝ, Gcut ϱ d₀ (w.1 / lamf, p.2 - w.2) * q (x - w.1, w.2) ∂μuy := fun x => by
    dsimp only [Φ]; unfold Tcut
    have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) x
    have h1 := hmp.integral_comp (Homeomorph.subLeft x).measurableEmbedding
      (fun x' => ∫ y' in P.E, Gcut ϱ d₀ ((x - x') / lamf, p.2 - y') * q (x', y') / lamf)
    change lamf * (∫ x' : ℝ, ∫ y' in P.E, Gcut ϱ d₀ ((x - x') / lamf, p.2 - y' + 0 - 0) * q (x', y') / lamf) = _
    simp only [add_zero, sub_zero]
    rw [← h1, ← integral_const_mul, integral_prod _ (hdiff_int x)]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [sub_sub_cancel, ← integral_const_mul]
    refine setIntegral_congr_fun hE_meas fun y' _ => by field_simp [hlamf.ne']
  let qsc : ℝ × ℝ → ℝ := fun w => q (lamf * w.1, w.2)
  have hqsc_per : PerX ((N : ℝ) / lamf) qsc := fun w => by
    dsimp only [qsc]; rw [show lamf * (w.1 + 2 * π * ((N : ℝ) / lamf)) = lamf * w.1 + 2 * π * (N : ℝ) by field_simp [hlamf.ne']]
    exact hq_per (lamf * w.1, w.2)
  have hqsc_cd1 : ContDiffOn ℝ (1 : ℕ) qsc (univ ×ˢ P.E) :=
    hq_cd1.comp ((lamf • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.contDiffOn
      fun w hw => ⟨trivial, hw.2⟩
  have hdiff_sc := (hCont1 (div_pos hNpos hlamf) hd₀_4 le_rfl hεc.le (cmLe_zero_fun P 2) hqsc_per hqsc_cd1).2 (p.1 / lamf, p.2) hp
  have hhas : HasDerivAt Φ (lamf * dxT ϱ (some d₀) lamf P (fun _ => 0) q p) p.1 := by
    have h1 : HasDerivAt (fun t => Tcut ϱ d₀ lamf P (fun _ => 0) q (t, p.2))
        (dxT ϱ (some d₀) lamf P (fun _ => 0) q p) p.1 := by
      have hcomp := hdiff_sc.hasDerivAt.comp p.1 ((hasDerivAt_id p.1).div_const lamf)
      change HasDerivAt (fun t => Tcut ϱ d₀ 1 P (fun _ => 0) qsc (t / lamf, p.2))
        (dxT ϱ (some d₀) 1 P (fun _ => 0) qsc (p.1 / lamf, p.2) * (1 / lamf)) p.1 at hcomp
      have hfun : (fun t => Tcut ϱ d₀ 1 P (fun _ => 0) qsc (t / lamf, p.2)) =
          fun t => Tcut ϱ d₀ lamf P (fun _ => 0) q (t, p.2) :=
        funext fun t => (Tcut_scaleX ϱ d₀ hlamf P (fun _ => 0) q (t, p.2)).symm
      have hd_eq : dxT ϱ (some d₀) 1 P (fun _ => 0) qsc (p.1 / lamf, p.2) * (1 / lamf) =
          dxT ϱ (some d₀) lamf P (fun _ => 0) q p := by
        have h := dxT_scaleX_cut ϱ d₀ hlamf P (fun _ => 0) q p
        change lamf * dxT ϱ (some d₀) lamf P (fun _ => 0) q p = dxT ϱ (some d₀) 1 P (fun _ => 0) qsc (p.1 / lamf, p.2) at h
        rw [← h]; field_simp [hlamf.ne']
      rwa [hfun, hd_eq] at hcomp
    exact h1.const_mul lamf
  have hdom_int_le : ∫ w : ℝ × ℝ, ((2 * π)⁻¹ * max 1 (2 * σ)) * boxInvFn (2 * σ * d₀) (2 * P.hi) (w.1, p.2 - w.2) ∂μuy ≤
      (2 * π)⁻¹ * max 1 (2 * σ) * (∫ z : ℝ × ℝ, boxInvFn (2 * σ * d₀) (2 * P.hi) z) := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hset_le : ∫ w in (univ : Set ℝ) ×ˢ P.E, boxInvFn (2 * σ * d₀) (2 * P.hi) (w.1, p.2 - w.2) ∂volume ≤
        ∫ w : ℝ × ℝ, boxInvFn (2 * σ * d₀) (2 * P.hi) (w.1, p.2 - w.2) ∂volume :=
      setIntegral_le_integral hcomp_box (Eventually.of_forall fun w => boxInvFn_nonneg _ _ _)
    rw [hμeq]
    exact hset_le.trans_eq
      (hmp2.integral_comp ((Homeomorph.refl ℝ).prodCongr (Homeomorph.subLeft p.2)).measurableEmbedding
        (boxInvFn (2 * σ * d₀) (2 * P.hi)))
  have hslope_bd : ∀ h : ℝ, h ≠ 0 → |h⁻¹ • (Φ (p.1 + h) - Φ p.1)| ≤
      ((2 * π)⁻¹ * max 1 (2 * σ) * (∫ z : ℝ × ℝ, boxInvFn (2 * σ * d₀) (2 * P.hi) z) * M_p) * B := fun h hh => by
    rw [smul_eq_mul, hT_sub (p.1 + h), hT_sub p.1, ← integral_sub (hdiff_int (p.1 + h)) (hdiff_int p.1), ← integral_const_mul]
    have hnorm_le := norm_integral_le_integral_norm
      (f := fun w : ℝ × ℝ => h⁻¹ * (Gcut ϱ d₀ (w.1 / lamf, p.2 - w.2) * q (p.1 + h - w.1, w.2) -
        Gcut ϱ d₀ (w.1 / lamf, p.2 - w.2) * q (p.1 - w.1, w.2))) (μ := μuy)
    rw [Real.norm_eq_abs] at hnorm_le
    refine hnorm_le.trans ?_
    have hint_norm : Integrable (fun w : ℝ × ℝ => ‖h⁻¹ * (Gcut ϱ d₀ (w.1 / lamf, p.2 - w.2) * q (p.1 + h - w.1, w.2) -
        Gcut ϱ d₀ (w.1 / lamf, p.2 - w.2) * q (p.1 - w.1, w.2))‖) μuy :=
      (((hdiff_int (p.1 + h)).sub (hdiff_int p.1)).const_mul h⁻¹).norm
    have hmono : (∫ w, ‖h⁻¹ * (Gcut ϱ d₀ (w.1 / lamf, p.2 - w.2) * q (p.1 + h - w.1, w.2) -
          Gcut ϱ d₀ (w.1 / lamf, p.2 - w.2) * q (p.1 - w.1, w.2))‖ ∂μuy) ≤
        ∫ w, (M_p * B) * (((2 * π)⁻¹ * max 1 (2 * σ)) * boxInvFn (2 * σ * d₀) (2 * P.hi) (w.1, p.2 - w.2)) ∂μuy := by
      refine integral_mono_ae hint_norm (hdom_G.const_mul _) ?_
      rw [hμeq]; filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hE_meas)] with w hw
      have hg_diff_x : ∀ t : ℝ, DifferentiableAt ℝ (fun u => g (u, w.2)) t := fun t => by
        have hcd_x : ContDiff ℝ (1 : ℕ) (fun u => g (u, w.2)) :=
          contDiffOn_univ.1 (hg_cd1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun u _ => ⟨trivial, hw.2⟩)
        exact (contDiff_one_iff_deriv.1 hcd_x).1 t
      have hmvt : |g (p.1 + h - w.1, w.2) - g (p.1 - w.1, w.2)| ≤ B * |h| := by
        have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (s := (univ : Set ℝ)) (f := fun u => g (u, w.2))
          (C := B) (fun t _ => hg_diff_x t) (fun t _ => by simpa [Real.norm_eq_abs, dxFn] using (hg_pt (t, w.2) hw.2).2)
          convex_univ trivial trivial (x := p.1 - w.1) (y := p.1 + h - w.1)
        simpa [Real.norm_eq_abs, show (p.1 + h - w.1) - (p.1 - w.1) = h by ring] using h1
      have hq_lip : |h⁻¹ * (q (p.1 + h - w.1, w.2) - q (p.1 - w.1, w.2))| ≤ M_p * B := by
        dsimp only [q]; rw [← mul_sub, abs_mul, abs_mul, abs_inv]
        have h1 : |h|⁻¹ * (|P.p w.2| * |g (p.1 + h - w.1, w.2) - g (p.1 - w.1, w.2)|) ≤
            |h|⁻¹ * (M_p * (B * |h|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hp_bd w.2 hw.2) hmvt (abs_nonneg _) hMp.le) (by positivity)
        exact h1.trans_eq (by field_simp [abs_ne_zero.2 hh])
      have hG_le := Gcut_le_boxInv ϱ hσ hd₀_pos hlam_lo hlam_hi hp hw.2
      rw [Real.norm_eq_abs, show h⁻¹ * (Gcut ϱ d₀ (w.1 / lamf, p.2 - w.2) * q (p.1 + h - w.1, w.2) -
            Gcut ϱ d₀ (w.1 / lamf, p.2 - w.2) * q (p.1 - w.1, w.2)) =
          Gcut ϱ d₀ (w.1 / lamf, p.2 - w.2) * (h⁻¹ * (q (p.1 + h - w.1, w.2) - q (p.1 - w.1, w.2))) by ring,
        abs_mul, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d₀ _)]
      calc Gcut ϱ d₀ (w.1 / lamf, p.2 - w.2) * |h⁻¹ * (q (p.1 + h - w.1, w.2) - q (p.1 - w.1, w.2))|
          ≤ (((2 * π)⁻¹ * max 1 (2 * σ)) * boxInvFn (2 * σ * d₀) (2 * P.hi) (w.1, p.2 - w.2)) * (M_p * B) :=
            mul_le_mul hG_le hq_lip (abs_nonneg _) (mul_nonneg (by positivity) (boxInvFn_nonneg _ _ _))
        _ = M_p * B * ((2 * π)⁻¹ * max 1 (2 * σ) * boxInvFn (2 * σ * d₀) (2 * P.hi) (w.1, p.2 - w.2)) := by ring
    refine hmono.trans ?_
    rw [integral_const_mul]
    calc (M_p * B) * ∫ w, ((2 * π)⁻¹ * max 1 (2 * σ)) * boxInvFn (2 * σ * d₀) (2 * P.hi) (w.1, p.2 - w.2) ∂μuy
        ≤ (M_p * B) * ((2 * π)⁻¹ * max 1 (2 * σ) * (∫ z : ℝ × ℝ, boxInvFn (2 * σ * d₀) (2 * P.hi) z)) :=
          mul_le_mul_of_nonneg_left hdom_int_le (mul_nonneg hMp.le hB)
      _ = ((2 * π)⁻¹ * max 1 (2 * σ) * (∫ z : ℝ × ℝ, boxInvFn (2 * σ * d₀) (2 * P.hi) z) * M_p) * B := by ring
  have htend_abs : Tendsto (fun h : ℝ => |h⁻¹ • (Φ (p.1 + h) - Φ p.1)|) (𝓝[≠] 0)
      (𝓝 |lamf * dxT ϱ (some d₀) lamf P (fun _ => 0) q p|) :=
    (hasDerivAt_iff_tendsto_slope_zero.1 hhas).abs
  exact le_of_tendsto htend_abs (by filter_upwards [self_mem_nhdsWithin] with h hh; exact hslope_bd h hh)

private lemma flatL_tail_pt_bound (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {σ M_p : ℝ} (hσ : 0 < σ) (hMp : 0 < M_p)
    (hp_sm : ContDiff ℝ ∞ P.p) (hp_bd : ∀ y ∈ P.E, |P.p y| ≤ M_p) :
    ∃ M_tail d₀ : ℝ, 0 < M_tail ∧ max (4 * (P.hi + 1)) 12 ≤ d₀ ∧
      ∀ {N : ℕ} {lamf : ℝ} {g : ℝ × ℝ → ℝ} {A : ℝ},
        1 ≤ N → (σ / 2 ≤ lamf ∧ lamf ≤ 2 * σ) → 0 ≤ A →
        PerX (N : ℝ) g → ContDiffOn ℝ (1 : ℕ) g (univ ×ˢ P.E) → HmLe (N : ℝ) P 0 g A →
        ∀ p : ℝ × ℝ, p.2 ∈ P.E →
          |lamf * dxT ϱ (some d₀) lamf P (fun _ => 0) (fun r => P.p r.2 * g r) p -
           lamf * dxT ϱ none lamf P (fun _ => 0) (fun r => P.p r.2 * g r) p| ≤ M_tail * A := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hPσ := scaleProfile_isStrip hP hσ
  have hE_meas : MeasurableSet P.E := measurableSet_symE hlo
  obtain ⟨C_sob0, hCsob0, hSob0⟩ := cyl_sobolev_Ck_embedding hlo hlt 0
  obtain ⟨C_t, ε_t, d₁, hCt, hεt, hd₁, hTail⟩ := dxT_cut_vs_full_hmLe ϱ hPσ 2
  obtain ⟨ε_td, hεtd, hTend1⟩ := dxT_tendsto_scale1 ϱ hP
  obtain ⟨ε_dx, hεdx, hDxC⟩ := dxT_continuousOn_anyLam ϱ hP hσ
  let d₀ : ℝ := max (max (4 * (P.hi + 1)) 12) (d₁ / σ)
  have hd₀_ge : max (4 * (P.hi + 1)) 12 ≤ d₀ := le_max_left _ _
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hd₀_ge)
  have hd₀_σ : d₁ ≤ σ * d₀ := by
    have h1 := mul_le_mul_of_nonneg_left (le_max_right (max (4 * (P.hi + 1)) 12) (d₁ / σ)) hσ.le
    rwa [mul_div_cancel₀ _ hσ.ne'] at h1
  let M_tail : ℝ := C_sob0 * ((√σ)⁻¹ * (max 1 σ) ^ 2 * (C_t * (√σ * M_p) / (σ * d₀)))
  refine ⟨M_tail, d₀, by dsimp only [M_tail]; positivity, hd₀_ge, ?_⟩
  intro N lamf g A hN ⟨hlam_lo, hlam_hi⟩ hA hg_per hg_cd1 hg_hm0 p hp
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hlamf : 0 < lamf := by linarith
  let q : ℝ × ℝ → ℝ := fun r => P.p r.2 * g r
  have hq_per : PerX (N : ℝ) q := fun r => by dsimp only [q]; rw [hg_per r]
  have hq_cd1 : ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E) :=
    ((hp_sm.of_le (by simp)).comp contDiff_snd).contDiffOn.mul hg_cd1
  let qY : ℝ × ℝ → ℝ := scaleY σ q
  have hqY_per : PerX (N : ℝ) qY := perX_scaleY hq_per
  have hqY_cd1 : ContDiffOn ℝ (1 : ℕ) qY (univ ×ˢ (scaleProfile P σ).E) :=
    hq_cd1.comp (contDiff_fst.prodMk (contDiff_snd.div_const σ)).contDiffOn
      fun w hw => ⟨trivial, (mem_scaleProfile_E_iff P hσ w.2).1 hw.2⟩
  obtain ⟨hg_m, hg_L2⟩ := L2_sq_of_hmLe0 hP hN hA hg_hm0
  have hμ : cylMeasure (N : ℝ) P = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ P.E) := by
    rw [cylMeasure_eq_cylMeas]; unfold cylMeas; rw [Measure.prod_restrict]; rfl
  have hq_m : MemLp q 2 (cylMeasure (N : ℝ) P) := by
    refine MemLp.mono' (hg_m.norm.const_mul M_p) ?_ ?_
    · rw [hμ]; exact (hq_cd1.continuousOn.mono (Set.prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
        (measurableSet_Ioc.prod hE_meas)
    · rw [hμ]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with r hr
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; dsimp only [q]; rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hp_bd r.2 hr.2) (abs_nonneg _)
  have hq_L2 : ∫ r, q r ^ 2 ∂(cylMeasure (N : ℝ) P) ≤ (M_p * A) ^ 2 := by
    have hle : ∫ r, q r ^ 2 ∂(cylMeasure (N : ℝ) P) ≤ M_p ^ 2 * ∫ r, g r ^ 2 ∂(cylMeasure (N : ℝ) P) := by
      rw [← integral_const_mul]
      refine integral_mono_ae hq_m.integrable_sq (hg_m.integrable_sq.const_mul _) ?_
      rw [hμ]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with r hr
      dsimp only [q]; rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by rw [← sq_abs (P.p r.2)]; exact pow_le_pow_left₀ (abs_nonneg _) (hp_bd r.2 hr.2) 2) (sq_nonneg _)
    exact hle.trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hg_L2 (sq_nonneg _))
  have hq_hm0 : HmLe (N : ℝ) P 0 q (M_p * A) := hmLe0_of_L2_sq hP hN (by positivity) hq_m hq_L2
  have hqY_hm0 : HmLe (N : ℝ) (scaleProfile P σ) 0 qY (√σ * M_p * A) := by
    have h1 := hmLeJ_scaleY hσ P (by positivity) hq_hm0
    have h2 : √σ * (max 1 σ⁻¹) ^ 0 * (M_p * A) = √σ * M_p * A := by rw [pow_zero, mul_one, mul_assoc]
    rwa [h2] at h1
  have hqY_L2 : ∫ r, qY r ^ 2 ∂(cylMeasure (N : ℝ) (scaleProfile P σ)) ≤ (√σ * M_p * A) ^ 2 :=
    (L2_sq_of_hmLe0 hPσ hN (by positivity) hqY_hm0).2
  have hlam_sc : 1 / 2 ≤ lamf / σ ∧ lamf / σ ≤ 2 :=
    ⟨by rw [le_div_iff₀ hσ]; linarith, by rw [div_le_iff₀ hσ]; linarith⟩
  have hT_res := hTail hNpos hd₀_σ hlam_sc (Z := fun _ => 0) (q := qY) (δ := 0) (A := √σ * M_p * A)
    (fun _ => rfl) le_rfl hεt.le (cmLe_zero_fun (scaleProfile P σ) 4) hqY_per hqY_cd1 (by positivity) hqY_L2
  have hback := hmLeJ_of_scaleY hσ P (by positivity) hT_res.2
  have htend_all : ∀ a : ℝ × ℝ, a.2 ∈ P.E →
      ∃ L : ℝ, Tendsto (fun d : ℝ => deriv (fun x => Tcut ϱ d lamf P (fun _ => 0) q (x, a.2)) a.1) atTop (𝓝 L) := by
    let qsc : ℝ × ℝ → ℝ := fun w => q (lamf * w.1, w.2)
    have hqsc_per : PerX ((N : ℝ) / lamf) qsc := fun w => by
      dsimp only [qsc]; rw [show lamf * (w.1 + 2 * π * ((N : ℝ) / lamf)) = lamf * w.1 + 2 * π * (N : ℝ) by field_simp [hlamf.ne']]
      exact hq_per (lamf * w.1, w.2)
    have hqsc_cd1 : ContDiffOn ℝ (1 : ℕ) qsc (univ ×ˢ P.E) :=
      hq_cd1.comp ((lamf • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.contDiffOn
        fun w hw => ⟨trivial, hw.2⟩
    have ht1 := (hTend1 (div_pos hNpos hlamf) (Z := fun _ => 0) (δ := 0) (fun _ => rfl) le_rfl hεtd.le
      (cmLe_zero_fun P 2) hqsc_per hqsc_cd1).1
    intro a ha
    refine ⟨lamf⁻¹ * dxT ϱ none 1 P (fun _ => 0) qsc (a.1 / lamf, a.2), ((ht1 (a.1 / lamf, a.2) ha).const_mul lamf⁻¹).congr fun d => ?_⟩
    have h := dxT_scaleX_cut ϱ d hlamf P (fun _ => 0) q a
    change lamf * dxT ϱ (some d) lamf P (fun _ => 0) q a = dxT ϱ (some d) 1 P (fun _ => 0) qsc (a.1 / lamf, a.2) at h
    rw [← h, inv_mul_cancel_left₀ hlamf.ne']; rfl
  let fTail : ℝ × ℝ → ℝ := fun a =>
    lamf * dxT ϱ (some d₀) lamf P (fun _ => 0) q a - lamf * dxT ϱ none lamf P (fun _ => 0) q a
  have hcongr_ae : (fun r => lamf / σ * dxT ϱ (some (σ * d₀)) (lamf / σ) (scaleProfile P σ) (fun _ => 0) qY (r.1, σ * r.2) -
        lamf / σ * dxT ϱ none (lamf / σ) (scaleProfile P σ) (fun _ => 0) qY (r.1, σ * r.2)) =ᵐ[cylMeasure (N : ℝ) P] fTail := by
    rw [hμ]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with a ha
    have h1 := dxT_scaleY ϱ hσ (some d₀) hlamf P (fun _ => 0) q a (fun h => by cases h)
    have h2 := dxT_scaleY ϱ hσ none hlamf P (fun _ => 0) q a (fun _ => htend_all a ha.2)
    dsimp only [scaleKind, scaleY_Z] at h1 h2
    have hz0 : scaleY_Z σ (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := funext fun _ => mul_zero _
    rw [hz0] at h1 h2
    exact congrArg₂ (· - ·) h1 h2
  have hcongr_tail : HmLe (N : ℝ) P 2 fTail ((√σ)⁻¹ * (max 1 σ) ^ 2 * (C_t * (√σ * M_p * A) / (σ * d₀))) := by
    refine ⟨hback.1.congr hcongr_ae, ?_⟩
    have hweq : ∀ p' q' : ℕ, weakL2Raw (N : ℝ) P.lo P.hi p' q' fTail =
        weakL2Raw (N : ℝ) P.lo P.hi p' q' (fun r =>
          lamf / σ * dxT ϱ (some (σ * d₀)) (lamf / σ) (scaleProfile P σ) (fun _ => 0) qY (r.1, σ * r.2) -
          lamf / σ * dxT ϱ none (lamf / σ) (scaleProfile P σ) (fun _ => 0) qY (r.1, σ * r.2)) := fun p' q' => by
      unfold weakL2Raw
      have hi : ∀ ψ : ℝ × ℝ → ℝ, (∫ r, fTail r * dxyRaw p' q' ψ r ∂cylMeas (N : ℝ) P.lo P.hi) =
          ∫ r, (lamf / σ * dxT ϱ (some (σ * d₀)) (lamf / σ) (scaleProfile P σ) (fun _ => 0) qY (r.1, σ * r.2) -
            lamf / σ * dxT ϱ none (lamf / σ) (scaleProfile P σ) (fun _ => 0) qY (r.1, σ * r.2)) *
            dxyRaw p' q' ψ r ∂cylMeas (N : ℝ) P.lo P.hi := fun ψ =>
        integral_congr_ae (by filter_upwards [hcongr_ae] with r hr; rw [hr])
      simp_rw [hi]
    unfold hmSq; simp_rw [weakL2_eq_raw, hweq]; exact hback.2
  have hdxT_per : ∀ d : ℝ, PerX (N : ℝ) (dxT ϱ (some d) lamf P (fun _ => 0) q) := fun d a => by
    have hT_per : ∀ x : ℝ, Tcut ϱ d lamf P (fun _ => 0) q (x + 2 * π * (N : ℝ), a.2) =
        Tcut ϱ d lamf P (fun _ => 0) q (x, a.2) := fun x => by
      unfold Tcut
      have hmp := measurePreserving_add_right (volume : Measure ℝ) (2 * π * (N : ℝ))
      rw [← hmp.integral_comp (Homeomorph.addRight (2 * π * (N : ℝ))).measurableEmbedding]
      refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
      refine setIntegral_congr_fun hE_meas fun y' _ => ?_
      simp only [add_sub_add_right_eq_sub]; rw [hq_per (x', y')]
    dsimp only [dxT]
    have hfun : (fun x => Tcut ϱ d lamf P (fun _ => 0) q (x + 2 * π * (N : ℝ), a.2)) =
        fun x => Tcut ϱ d lamf P (fun _ => 0) q (x, a.2) := funext hT_per
    rw [← deriv_comp_add_const (fun x => Tcut ϱ d lamf P (fun _ => 0) q (x, a.2)) (2 * π * (N : ℝ)) a.1]
    exact congrArg (fun F : ℝ → ℝ => deriv F a.1) hfun
  have htail_per : PerXRaw (N : ℝ) fTail := fun a => by
    dsimp only [fTail]
    have h1 := hdxT_per d₀ a
    have h2 : dxT ϱ none lamf P (fun _ => 0) q (a.1 + 2 * π * (N : ℝ), a.2) = dxT ϱ none lamf P (fun _ => 0) q a := by
      dsimp only [dxT]; congr 1; funext d; exact hdxT_per d a
    rw [h1, h2]
  have htail_cont : ContinuousOn fTail (univ ×ˢ P.E) := by
    have hc1 := hDxC (k := some d₀) (lam := lamf) (Z := fun _ => 0) (Zs := fun _ => 0) (δ := 0) hN
      hd₀_ge ⟨hlam_lo, hlam_hi⟩ (fun _ _ => rfl) (fun _ => rfl) le_rfl hεdx.le (cmLe_zero_fun P 2) hq_per hq_cd1
    have hc2 := hDxC (k := none) (lam := lamf) (Z := fun _ => 0) (Zs := fun _ => 0) (δ := 0) hN trivial
      ⟨hlam_lo, hlam_hi⟩ (fun _ _ => rfl) (fun _ => rfl) le_rfl hεdx.le (cmLe_zero_fun P 2) hq_per hq_cd1
    exact (continuousOn_const.mul hc1).sub (continuousOn_const.mul hc2)
  obtain ⟨_, hbd0⟩ := hSob0 N fTail _ hN (by positivity) htail_per htail_cont hcongr_tail
  have hpt0 := hbd0 0 le_rfl p ⟨trivial, hp⟩
  rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at hpt0
  exact hpt0.trans_eq (by dsimp only [M_tail]; ring)

/-- Uniform pointwise `C^0` bound for `flatL ϱ S.P lamf 0 g` on `univ ×ˢ S.P.E`
for any `PerX N`, `ContinuousOn`, `HmLe 3` function `g` with `S.lamC / 2 ≤ lamf ≤ 2 * S.lamC`. -/
lemma flatL_pt_bound_of_hmLe (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ M_flat : ℝ, 0 < M_flat ∧
      ∀ {N : ℕ} {lamf : ℝ} {g : ℝ × ℝ → ℝ} {A : ℝ},
        1 ≤ N → (S.lamC / 2 ≤ lamf ∧ lamf ≤ 2 * S.lamC) → 0 ≤ A →
        PerX (N : ℝ) g → ContinuousOn g (univ ×ˢ S.P.E) → HmLe (N : ℝ) S.P 3 g A →
        ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → |flatL ϱ S.P lamf 0 g p| ≤ M_flat * A := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hσ : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hp_sm : ContDiff ℝ ∞ S.P.p := by
    have heq : S.P.p = fun y => -deriv S.P.b y := funext fun y => by rw [hP.b_deriv]; ring
    rw [heq]; exact (contDiff_infty_iff_deriv.1 hP.b_smooth).2.neg
  obtain ⟨M_U0, hMU0⟩ := (isCompact_symE (hi := S.P.hi) hlo).exists_bound_of_continuousOn
    (stripU_contDiff hP).continuous.continuousOn
  have hU_bd : ∀ y ∈ S.P.E, |stripU S.P y| ≤ max M_U0 1 := fun y hy =>
    (show |stripU S.P y| ≤ M_U0 by simpa [Real.norm_eq_abs] using hMU0 y hy).trans (le_max_left _ _)
  obtain ⟨M_p0, hMp0⟩ := (isCompact_symE (hi := S.P.hi) hlo).exists_bound_of_continuousOn hp_sm.continuous.continuousOn
  let M_p : ℝ := max M_p0 1
  have hMp : 0 < M_p := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hp_bd : ∀ y ∈ S.P.E, |S.P.p y| ≤ M_p := fun y hy =>
    (show |S.P.p y| ≤ M_p0 by simpa [Real.norm_eq_abs] using hMp0 y hy).trans (le_max_left _ _)
  obtain ⟨C_sob1, hCsob1, hSob1⟩ := cyl_sobolev_Ck_embedding hlo hlt 1
  obtain ⟨M_tail, d₀, hMtail, hd₀_ge, hTailBd⟩ := flatL_tail_pt_bound ϱ hP hσ hMp hp_sm hp_bd
  have hIbox_nn : 0 ≤ ∫ z : ℝ × ℝ, boxInvFn (2 * S.lamC * d₀) (2 * S.P.hi) z :=
    integral_nonneg fun z => boxInvFn_nonneg _ _ z
  let M_cut : ℝ := (2 * π)⁻¹ * max 1 (2 * S.lamC) * (∫ z : ℝ × ℝ, boxInvFn (2 * S.lamC * d₀) (2 * S.P.hi) z) * M_p * C_sob1
  let M_flat : ℝ := 2 * S.lamC * max M_U0 1 * C_sob1 + M_cut + M_tail + 1
  refine ⟨M_flat, by dsimp only [M_flat, M_cut]; positivity, ?_⟩
  intro N lamf g A hN ⟨hlam_lo, hlam_hi⟩ hA hg_per hg_c hg_hm p hp
  have hlamf : 0 < lamf := by linarith
  obtain ⟨hg_cd1, hg_bd1⟩ := hSob1 N g A hN hA hg_per hg_c hg_hm
  have hg_pt := abs_and_abs_dxFn_le_of_cmLe hP le_rfl ⟨hg_cd1, hg_bd1⟩
  have hflat_eq : flatL ϱ S.P lamf 0 g p =
      -(lamf * stripU S.P p.2) * dxFn g p +
      lamf * dxT ϱ (some d₀) lamf S.P (fun _ => 0) (fun r => S.P.p r.2 * g r) p -
      (lamf * dxT ϱ (some d₀) lamf S.P (fun _ => 0) (fun r => S.P.p r.2 * g r) p -
       lamf * dxT ϱ none lamf S.P (fun _ => 0) (fun r => S.P.p r.2 * g r) p) := by
    unfold flatL linF divΦ dxFn
    have hAZ0 : (fun t => graphAZ ϱ none S.P lamf 0 (fun _ => 0) (fun _ => 0) (t, p.2) * g (t, p.2)) =
        fun t => stripU S.P p.2 * g (t, p.2) := funext fun t => by
      have h0 := graphAZ_flat_B ϱ hS (lam := lamf) 0 (t, p.2)
      simp only [Shear.UB, zero_mul, add_zero, hS.hU] at h0; rw [h0]
    rw [hAZ0, deriv_const_mul_field]; simp; ring
  have hB1 : |-(lamf * stripU S.P p.2) * dxFn g p| ≤ 2 * S.lamC * max M_U0 1 * C_sob1 * A := by
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos hlamf]
    calc lamf * |stripU S.P p.2| * |dxFn g p|
        ≤ (2 * S.lamC) * max M_U0 1 * (C_sob1 * A) :=
          mul_le_mul (mul_le_mul hlam_hi (hU_bd p.2 hp) (abs_nonneg _) (by positivity))
            (hg_pt p hp).2 (abs_nonneg _) (by positivity)
      _ = 2 * S.lamC * max M_U0 1 * C_sob1 * A := by ring
  have hB2 : |lamf * dxT ϱ (some d₀) lamf S.P (fun _ => 0) (fun r => S.P.p r.2 * g r) p| ≤ M_cut * A := by
    have h := flatL_cut_pt_bound ϱ hP hσ ((le_max_left _ _).trans hd₀_ge) hMp hp_sm hp_bd
      hN hlam_lo hlam_hi (mul_nonneg hCsob1.le hA) hg_per hg_cd1 hg_pt hp
    exact h.trans_eq (by dsimp only [M_cut]; ring)
  have hB3 := hTailBd hN ⟨hlam_lo, hlam_hi⟩ hA hg_per hg_cd1 (hmLeRaw_mono_order (Nat.zero_le 3) hg_hm) p hp
  rw [hflat_eq]
  have htri : |-(lamf * stripU S.P p.2) * dxFn g p +
      lamf * dxT ϱ (some d₀) lamf S.P (fun _ => 0) (fun r => S.P.p r.2 * g r) p -
      (lamf * dxT ϱ (some d₀) lamf S.P (fun _ => 0) (fun r => S.P.p r.2 * g r) p -
       lamf * dxT ϱ none lamf S.P (fun _ => 0) (fun r => S.P.p r.2 * g r) p)| ≤
      |-(lamf * stripU S.P p.2) * dxFn g p| +
      |lamf * dxT ϱ (some d₀) lamf S.P (fun _ => 0) (fun r => S.P.p r.2 * g r) p| +
      |lamf * dxT ϱ (some d₀) lamf S.P (fun _ => 0) (fun r => S.P.p r.2 * g r) p -
       lamf * dxT ϱ none lamf S.P (fun _ => 0) (fun r => S.P.p r.2 * g r) p| :=
    (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  refine htri.trans ?_; dsimp only [M_flat]; linarith [hB1, hB2, hB3, hA]

private lemma continuousOn_dxFn_of_contDiffOn {P : Profile} (hP : P.IsStrip) {g : ℝ × ℝ → ℝ}
    (hg_cd1 : ContDiffOn ℝ (1 : ℕ) g (univ ×ˢ P.E)) :
    ContinuousOn (dxFn g) (univ ×ˢ P.E) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  rw [profile_E_eq_symE] at hg_cd1 ⊢
  have hcd' : ContDiffOn ℝ ((1 + 0 : ℕ) : WithTop ℕ∞) g (univ ×ˢ symE P.lo P.hi) := by simpa using hg_cd1
  have hcont10 := continuousOn_dxyWithinRaw hlo hlt hcd'
  refine hcont10.congr fun q hq => ?_
  have hfd := (hg_cd1.differentiableOn (by simp) q hq).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) univ q.1 :=
    (hasDerivWithinAt_id q.1 univ).prodMk (hasDerivWithinAt_const q.1 univ q.2)
  have hcomp : HasDerivAt (fun x => g (x, q.2)) (fderivWithin ℝ g (univ ×ˢ symE P.lo P.hi) q (1, 0)) q.1 :=
    (show HasDerivWithinAt (fun x => g (x, q.2)) (fderivWithin ℝ g (univ ×ˢ symE P.lo P.hi) q (1, 0)) univ q.1 from by
      simpa [Function.comp_def] using
        HasFDerivWithinAt.comp_hasDerivWithinAt q.1 hfd hline (fun x _ => Set.mk_mem_prod (mem_univ x) hq.2)).hasDerivAt
      Filter.univ_mem
  rw [dxFn, hcomp.deriv, dxyWithinRaw]
  have h1 := iteratedFDerivWithin_one_apply (𝕜 := ℝ) (f := g) (s := (univ : Set ℝ) ×ˢ symE P.lo P.hi) (x := q)
    (uniqueDiffOn_univ_prod_E hP q hq) (m := fun _k : Fin 1 => ((1 : ℝ), (0 : ℝ)))
  simpa using h1.symm

private lemma contDiffOn_sign_snd {P : Profile} (hP : P.IsStrip) :
    ContDiffOn ℝ (1 : ℕ) (fun r : ℝ × ℝ => Real.sign r.2) (univ ×ˢ P.E) := by
  intro q hq
  have hne : q.2 ≠ 0 := fun hz => by
    have h1 := hq.2.1; rw [hz, abs_zero] at h1; linarith [hP.lo_pos]
  rcases lt_or_gt_of_ne hne with hlt0 | hgt0
  · have hmem : Prod.snd ⁻¹' Iio (0 : ℝ) ∈ 𝓝[univ ×ˢ P.E] q :=
      nhdsWithin_le_nhds ((isOpen_Iio.preimage continuous_snd).mem_nhds hlt0)
    exact (contDiffWithinAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq
      (Filter.mem_of_superset hmem fun r hr => Real.sign_of_neg hr) (Real.sign_of_neg hlt0)
  · have hmem : Prod.snd ⁻¹' Ioi (0 : ℝ) ∈ 𝓝[univ ×ˢ P.E] q :=
      nhdsWithin_le_nhds ((isOpen_Ioi.preimage continuous_snd).mem_nhds hgt0)
    exact (contDiffWithinAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      (Filter.mem_of_superset hmem fun r hr => Real.sign_of_pos hr) (Real.sign_of_pos hgt0)

/-- Pointwise `O(N / K)` tail bound for the horizontal derivative `dxFn (g - fullGalSynth (fullGalProj g))`:
since `dxFn (fullGalSynth (fullGalProj g)) = fullGalSynth (fullGalProj (dxFn g))` on `P.E`, applying
`fullGal_tail_abs_le` to `dxFn g` gives the exact `O(N / K)` bound from `HmLe 4 g A`! -/
lemma fullGal_tail_dxFn_abs_le {P : Profile} (hP : P.IsStrip) {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    {g : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hg_per : PerX (N : ℝ) g) (hg_cd1 : ContDiffOn ℝ (1 : ℕ) g (univ ×ˢ P.E)) (hg_hm : HmLe (N : ℝ) P 4 g A) :
    let c1 : ℝ := (P.hi - P.lo)⁻¹ * √(P.hi - P.lo) + √(P.hi - P.lo)
    ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      |dxFn (fun r => g r - fullGalSynth N K 2 (fullGalProj P.lo P.hi N K 2 g) r) p| ≤
        2 * √2 * c1 * ((N : ℝ) / (K : ℝ)) * A := by
  intro c1 p hp
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hdx_per : PerX (N : ℝ) (dxFn g) := fun r => perXRaw_dxRaw hg_per r
  have hdx_hm3 : HmLe (N : ℝ) P 3 (dxFn g) A :=
    hmLeRaw_dxRaw hNpos hlo hlt (m := 3) hg_per hg_cd1 hg_hm
  have hdx_cont : ContinuousOn (dxFn g) (univ ×ˢ P.E) := continuousOn_dxFn_of_contDiffOn hP hg_cd1
  let U := fullGalProj P.lo P.hi N K 2 g
  have hsyn_dx : dxFn (fullGalSynth N K 2 U) p =
      fullGalSynth N K 2 (fullGalProj P.lo P.hi N K 2 (dxFn g)) p := by
    rw [dxFn_fullGalSynth hlo (by omega) U hp]
    obtain ⟨_, _, hExt2⟩ := fullGalProj_props hP 2 (by omega)
    obtain ⟨_, hecs_g, _, _⟩ := hExt2 (K := K) hN hA hg_cd1.continuousOn (hmLeRaw_mono_order (by omega) hg_hm)
    obtain ⟨he0_dx, hecs_dx, _, _⟩ := hExt2 (K := K) hN hA hdx_cont (hmLeRaw_mono_order (by omega) hdx_hm3)
    have hcd_x : ContDiff ℝ (1 : ℕ) (fun t => g (t, p.2)) :=
      contDiffOn_univ.1 (hg_cd1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun t _ => ⟨trivial, hp⟩)
    have hmode0_dx : fMode0Raw N (dxFn g) p.2 = 0 := by
      unfold fMode0Raw
      have hderiv : ∀ x : ℝ, HasDerivAt (fun t => g (t, p.2)) (dxFn g (x, p.2)) x := fun x =>
        (hcd_x.differentiable one_ne_zero x).hasDerivAt
      have hcont_d : Continuous (fun x => dxFn g (x, p.2)) := (contDiff_one_iff_deriv.1 hcd_x).2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) (hcont_d.intervalIntegrable _ _)]
      have h0 := hg_per (0, p.2); rw [zero_add] at h0; rw [h0, sub_self, mul_zero]
    unfold fullGalSynth trigSumH1D
    have h0_L : H1D.derivRep P.lo P.hi 2 (fullGalDxCLM N K 2 U).1 0 p.2 = 0 := by
      change H1D.derivRep P.lo P.hi 2 (0 : H1D P.lo P.hi 2) 0 p.2 = 0
      rw [← H1D.evalCLM_apply hlo hlt 2 0 (by omega) p.2 hp, map_zero]
    rw [h0_L, he0_dx p.2 hp, hmode0_dx, zero_add, zero_add]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [dite_eq_left hn]
    have hibp := cylMode_dxFn hN n g p.2 (fun x => hg_per (x, p.2)) hcd_x
    have hc_L : H1D.derivRep P.lo P.hi 2 ((fullGalDxCLM N K 2 U).2 ⟨n, hn⟩).1 0 p.2 =
        ((n : ℝ) / (N : ℝ)) * fModeSinRaw N n g p.2 := by
      change H1D.derivRep P.lo P.hi 2 (((n : ℝ) / (N : ℝ)) • (U.2 ⟨n, hn⟩).2) 0 p.2 = _
      rw [← H1D.evalCLM_apply hlo hlt 2 0 (by omega) p.2 hp, map_smul, smul_eq_mul,
        H1D.evalCLM_apply hlo hlt 2 0 (by omega) p.2 hp, (hecs_g ⟨n, hn⟩ p.2 hp).2]
    have hs_L : H1D.derivRep P.lo P.hi 2 ((fullGalDxCLM N K 2 U).2 ⟨n, hn⟩).2 0 p.2 =
        -(((n : ℝ) / (N : ℝ)) * fModeCosRaw N n g p.2) := by
      change H1D.derivRep P.lo P.hi 2 ((-((n : ℝ) / (N : ℝ))) • (U.2 ⟨n, hn⟩).1) 0 p.2 = _
      rw [← H1D.evalCLM_apply hlo hlt 2 0 (by omega) p.2 hp, map_smul, smul_eq_mul, neg_mul,
        H1D.evalCLM_apply hlo hlt 2 0 (by omega) p.2 hp, (hecs_g ⟨n, hn⟩ p.2 hp).1]
    have hc_R : H1D.derivRep P.lo P.hi 2 ((fullGalProj P.lo P.hi N K 2 (dxFn g)).2 ⟨n, hn⟩).1 0 p.2 =
        ((n : ℝ) / (N : ℝ)) * fModeSinRaw N n g p.2 := by
      rw [(hecs_dx ⟨n, hn⟩ p.2 hp).1]; exact hibp.1
    have hs_R : H1D.derivRep P.lo P.hi 2 ((fullGalProj P.lo P.hi N K 2 (dxFn g)).2 ⟨n, hn⟩).2 0 p.2 =
        -(((n : ℝ) / (N : ℝ)) * fModeCosRaw N n g p.2) := by
      rw [(hecs_dx ⟨n, hn⟩ p.2 hp).2]
      change cylModeS N (dxFn g) n p.2 = -(((n : ℝ) / (N : ℝ)) * cylModeC N g n p.2)
      rw [hibp.2]; ring
    rw [hc_L, hs_L, hc_R, hs_R]
  have hdx_sub : dxFn (fun r => g r - fullGalSynth N K 2 U r) p = dxFn g p - dxFn (fullGalSynth N K 2 U) p := by
    unfold dxFn
    have hd1 : DifferentiableAt ℝ (fun t => g (t, p.2)) p.1 := by
      have hcd_x : ContDiff ℝ (1 : ℕ) (fun t => g (t, p.2)) :=
        contDiffOn_univ.1 (hg_cd1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun t _ => ⟨trivial, hp⟩)
      exact (contDiff_one_iff_deriv.1 hcd_x).1 p.1
    have hd2 : DifferentiableAt ℝ (fun t => fullGalSynth N K 2 U (t, p.2)) p.1 := by
      have hcd2 := (fullGalSynth_contDiffOn (N := N) hP (by omega) U).of_le (Nat.cast_le.2 (by omega : 1 ≤ 2 - 1))
      have hcd_x : ContDiff ℝ (1 : ℕ) (fun t => fullGalSynth N K 2 U (t, p.2)) :=
        contDiffOn_univ.1 (hcd2.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun t _ => ⟨trivial, hp⟩)
      exact (contDiff_one_iff_deriv.1 hcd_x).1 p.1
    exact (hd1.hasDerivAt.sub hd2.hasDerivAt).deriv
  rw [hdx_sub, hsyn_dx]
  exact fullGal_tail_abs_le hP hN hK hA hdx_per hdx_cont hdx_hm3 p hp

/-- Weighted `L²` bound `O(N / K)` for the Galerkin truncation forcing
`F_tail(τ) = -(cSmOp + cr) * dxFn (f_tail τ) + R0Op (f_tail τ)` of any `HmLe 4` function `f_s`,
with constant `C_u` completely independent of `K` and `τ`! -/
lemma unique_tail_wtd_hmLe0 (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (m : ℕ) (hm : 8 ≤ m) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C_u L_u : ℝ, 0 < C_u ∧ 2 ≤ L_u ∧
      ∀ {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {N K : ℕ} {rf : LateRefData} {ε : ℝ},
        L_u ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv →
        1 ≤ N → 1 ≤ K → 0 ≤ ε → ε ≤ 1 / lv.L ^ 28 →
        rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ ε →
        ∀ {s : ℝ}, s ∈ Icc (lv.se lamf) 0 →
        ∀ {fs : ℝ × ℝ → ℝ} {B : ℝ}, 0 ≤ B →
          PerX (N : ℝ) fs → ContinuousOn fs (univ ×ˢ S.P.E) → HmLe (N : ℝ) S.P 4 fs B →
          let f_tail : ℝ × ℝ → ℝ := fun p => fs p - fullGalSynth N K 2 (fullGalProj S.P.lo S.P.hi N K 2 fs) p
          let F_tail : ℝ × ℝ → ℝ := fun p =>
            -(cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) p + rf.cr s p) * dxFn f_tail p +
            R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) f_tail p
          ContinuousOn F_tail (univ ×ˢ S.P.E) ∧
          HmLe (N : ℝ) S.P 0 (wtdFn S.P F_tail) (C_u * √(N : ℝ) * ((N : ℝ) / (K : ℝ)) * B) := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hσ : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hE_meas : MeasurableSet S.P.E := measurableSet_symE hlo
  obtain ⟨L_lam, hLam⟩ := tuned_lamf_ge_two_thirds hS
  obtain ⟨w_gap, C₁_gap, L_gap, hw_gap, hC₁_gap, hL_gap, hGap⟩ := Terminal.tuned_gap hS
  obtain ⟨C_dec, ε_dec, d_dec, hC_dec, hε_dec, hd_dec, hDec⟩ :=
    cSmOp_and_mMultOp_shift_decomp_anyLam ϱ hP hσ m (by omega) 1 zero_lt_one
  obtain ⟨C_Rv, ε_Rv, d_Rv, hC_Rv, hε_Rv, hd_Rv, hRv⟩ :=
    RvOp_hmLe_horiz_bound_anyLam ϱ hP hσ m (by omega) 1 zero_lt_one
  obtain ⟨ε_dxC, hε_dxC, hDxC⟩ := dxT_continuousOn_anyLam ϱ hP hσ
  obtain ⟨C_sob2, hCsob2, hSob2⟩ := cyl_sobolev_Ck_embedding hlo hlt 2
  obtain ⟨Mφ0, hMφ0⟩ := (isCompact_symE (hi := S.P.hi) hlo).exists_bound_of_continuousOn hP.φ_smooth.continuous.continuousOn
  let Mφ : ℝ := max Mφ0 1
  have hMφ_pos : 0 < Mφ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ_bd : ∀ y ∈ S.P.E, |S.P.φ y| ≤ Mφ := fun y hy =>
    (show |S.P.φ y| ≤ Mφ0 by simpa [Real.norm_eq_abs] using hMφ0 y hy).trans (le_max_left _ _)
  have hp_sm : ContDiff ℝ ∞ S.P.p := by
    have heq : S.P.p = fun y => -deriv S.P.b y := funext fun y => by rw [hP.b_deriv]; ring
    rw [heq]; exact (contDiff_infty_iff_deriv.1 hP.b_smooth).2.neg
  let c1 : ℝ := (S.P.hi - S.P.lo)⁻¹ * √(S.P.hi - S.P.lo) + √(S.P.hi - S.P.lo)
  have hc1_nn : 0 ≤ c1 := by dsimp only [c1]; positivity
  let volE : ℝ := (volume S.P.E).toReal
  have hvolE_nn : 0 ≤ volE := ENNReal.toReal_nonneg
  let ε_min : ℝ := min (min ε_dec ε_Rv) ε_dxC
  have hεmin : 0 < ε_min := by dsimp only [ε_min]; positivity
  let d_max : ℝ := max d_dec d_Rv
  have hd_ge : max (4 * (S.P.hi + 1)) 12 ≤ d_max := hd_Rv.trans (le_max_right _ _)
  obtain ⟨K_rem, hKrem_eq⟩ : ∃ x : ℝ, x = C₀ ^ 2 + 3 := ⟨_, rfl⟩
  obtain ⟨K_tot, hKtot_eq⟩ : ∃ x : ℝ, x = C₀ + K_rem := ⟨_, rfl⟩
  have hKtot_nn : 0 ≤ K_tot := by rw [hKtot_eq, hKrem_eq]; positivity
  let M_c : ℝ := C_dec * K_tot + C_sob2
  have hMc_pos : 0 < M_c := by dsimp only [M_c]; positivity
  let C_tail : ℝ := 2 * √2 * c1
  have hCtail_nn : 0 ≤ C_tail := by dsimp only [C_tail]; positivity
  let C_u : ℝ := (M_c * Mφ + C_Rv * K_tot * Mφ) * √(2 * π * volE) * C_tail + 1
  let L_u : ℝ := max (max (max L_lam L_gap) 2)
    (max (max (d_max + 1) ((C₀ + 1) / ε_min + 1)) (4 / S.lamC + 1))
  refine ⟨C_u, L_u, by dsimp only [C_u]; positivity, (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro lv lamf q Pv N K rf ε hL _hLv hT hN hK hε0 hε28 hOK s hs fs B hB hfs_per hfs_c hfs_hm f_tail F_tail
  have hL2 : 2 ≤ lv.L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL1 : 1 ≤ lv.L := by linarith
  have hLpos : 0 < lv.L := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (by omega)
  have hL_pow22 : lv.L ^ (-22 : ℝ) ≤ 1 := by
    rw [← Real.rpow_zero lv.L]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hL_pow28 : (1 / lv.L ^ 28 : ℝ) = lv.L ^ (-28 : ℝ) := by
    rw [one_div, show (-28 : ℝ) = -((28 : ℕ) : ℝ) by norm_num, Real.rpow_neg hLpos.le, Real.rpow_natCast]
  have hL28_le_22 : lv.L ^ (-28 : ℝ) ≤ lv.L ^ (-22 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  obtain ⟨_, hlamf_rng, hlam_rng, hk_dmax, hδ₁_nn, hδ₂_nn, hδ_sum_le,
      Z₁s, Z₂s, aZ, bZ, bΦ, hZ_eq, hZ₁, hZ₁_cm, hZ₂_per, hZ₂_cm, hΦ_per, hΦ_cm, hbΦ_nn,
      hZs_per, hZs_cm2, hrem_nn, _, hδ₁_rem_le⟩ :=
    late_rem_rf_params hS hm hC₀ hw_gap hεmin hKrem_eq hKtot_eq hL2
      ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL)
      ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL)
      ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL)
      ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL)
      (((le_max_right _ _).trans (le_max_right _ _)).trans hL)
      (fun hL' hT' => hLam.2 hL' hT') hGap hT hN hOK hs
  have hk_ok_of : ∀ {d' : ℝ}, d' ≤ d_max → KindOK d' rf.k := fun {d'} hd' => by
    cases hk_eq : rf.k with
    | none => trivial
    | some d => rw [hk_eq] at hk_dmax; exact hd'.trans hk_dmax
  let δ₁ : ℝ := C₀ / lv.L ^ 22
  let δ₂ : ℝ := 1 / lv.L ^ 28
  let Zs : ℝ × ℝ → ℝ := fun r => Z₁s r + Z₂s r
  obtain ⟨hc_eq_Zs, ⟨_, _, _, _, hcSm_cm, _, _⟩, ⟨_, _, _, _, hmMult_cm, _, _⟩⟩ :=
    hDec N rf.k lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) Z₁s Z₂s aZ bZ δ₁ δ₂ bΦ
      hN hN1 (hk_ok_of (le_max_left _ _)) hlamf_rng hlam_rng hZ_eq hZ₁ hZ₁_cm
      hZ₂_per hZ₂_cm hΦ_per hΦ_cm hδ₁_nn hδ₂_nn hbΦ_nn
      (hδ_sum_le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hcr_ok := hOK.cr_bd s hs
  obtain ⟨hcr_cd2, hcr_bd2⟩ := hSob2 N (rf.cr s) ε hN hε0 hcr_ok.per hcr_ok.c1.continuousOn
    (hmLeRaw_mono_order (by omega) hcr_ok.bound)
  have hc_tot_bd : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      |cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) p + rf.cr s p| ≤ M_c := fun p hp => by
    have h1 : |cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) p| ≤ C_dec * K_tot := by
      have ha := (abs_and_abs_dxFn_le_of_cmLe hP (by omega) hcSm_cm p hp).1
      calc _ ≤ C_dec * (K_tot * lv.L ^ (-22 : ℝ)) := ha.trans (mul_le_mul_of_nonneg_left hδ₁_rem_le hC_dec.le)
        _ ≤ C_dec * (K_tot * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL_pow22 hKtot_nn) hC_dec.le
        _ = C_dec * K_tot := by ring
    have h2 : |rf.cr s p| ≤ C_sob2 := by
      have ha := (abs_and_abs_dxFn_le_of_cmLe hP (by omega) ⟨hcr_cd2, hcr_bd2⟩ p hp).1
      calc _ ≤ C_sob2 * (lv.L ^ (-22 : ℝ)) := ha.trans (mul_le_mul_of_nonneg_left ((hε28.trans hL_pow28.le).trans hL28_le_22) hCsob2.le)
        _ ≤ C_sob2 * 1 := mul_le_mul_of_nonneg_left hL_pow22 hCsob2.le
        _ = C_sob2 := mul_one _
    exact (abs_add_le _ _).trans (by dsimp only [M_c]; linarith)
  -- Smoothness and periodicity of `fs`, `f_K`, `f_tail`:
  obtain ⟨hfs_cd2, _⟩ := hSob2 N fs B hN hB hfs_per hfs_c hfs_hm
  have hfs_cd1 : ContDiffOn ℝ (1 : ℕ) fs (univ ×ˢ S.P.E) := hfs_cd2.of_le (Nat.cast_le.2 (by omega))
  let U := fullGalProj S.P.lo S.P.hi N K 2 fs
  have hfK_cd1 : ContDiffOn ℝ (1 : ℕ) (fullGalSynth N K 2 U) (univ ×ˢ S.P.E) :=
    (fullGalSynth_contDiffOn hP (by omega) U).of_le (Nat.cast_le.2 (by omega : 1 ≤ 2 - 1))
  have hfK_per : PerX (N : ℝ) (fullGalSynth N K 2 U) := fullGalSynth_perX hN U
  have hftail_per : PerX (N : ℝ) f_tail := fun r => by dsimp only [f_tail]; rw [hfs_per r, hfK_per r]
  have hftail_cd1 : ContDiffOn ℝ (1 : ℕ) f_tail (univ ×ˢ S.P.E) := hfs_cd1.sub hfK_cd1
  have hdx_ftail_cont : ContinuousOn (dxFn f_tail) (univ ×ˢ S.P.E) := continuousOn_dxFn_of_contDiffOn hP hftail_cd1
  -- Continuity of `F_tail` on `univ ×ˢ S.P.E`:
  have hcSm_cont : ContinuousOn (cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s)) (univ ×ˢ S.P.E) :=
    hcSm_cm.1.continuousOn
  have hmMult_cont : ContinuousOn (mMultOp ϱ rf.k S.P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s)) (univ ×ˢ S.P.E) :=
    hmMult_cm.1.continuousOn
  have hp_ftail_per : PerX (N : ℝ) (fun r => S.P.p r.2 * f_tail r) := fun r => by dsimp only; rw [hftail_per r]
  have hp_ftail_cd1 : ContDiffOn ℝ (1 : ℕ) (fun r => S.P.p r.2 * f_tail r) (univ ×ˢ S.P.E) :=
    ((hp_sm.of_le (by simp)).comp contDiff_snd).contDiffOn.mul hftail_cd1
  have hR0_cont : ContinuousOn (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) f_tail) (univ ×ˢ S.P.E) := by
    have hc1 := hDxC (k := rf.k) (lam := rf.lam s) (Z := rf.Z s) (Zs := Zs) (δ := δ₁ + δ₂) hN
      (hk_ok_of hd_ge) hlam_rng hZ_eq hZs_per (add_nonneg hδ₁_nn hδ₂_nn)
      (hδ_sum_le.trans (min_le_right _ _)) hZs_cm2 hp_ftail_per hp_ftail_cd1
    have hc2 := hDxC (k := none) (lam := lamf) (Z := fun _ => 0) (Zs := fun _ => 0) (δ := 0) hN trivial
      hlamf_rng (fun _ _ => rfl) (fun _ => rfl) le_rfl hε_dxC.le (cmLe_zero_fun S.P 2) hp_ftail_per hp_ftail_cd1
    exact (hmMult_cont.mul hftail_cd1.continuousOn).add ((continuousOn_const.mul hc1).sub (continuousOn_const.mul hc2))
  have hFtail_cont : ContinuousOn F_tail (univ ×ˢ S.P.E) :=
    ((hcSm_cont.add hcr_ok.c1.continuousOn).neg.mul hdx_ftail_cont).add hR0_cont
  -- Pointwise tail bounds on `f_tail` and `dxFn f_tail`:
  have hftail_bd : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → |f_tail p| ≤ C_tail * ((N : ℝ) / (K : ℝ)) * B := fun p hp =>
    fullGal_tail_abs_le hP hN hK hB hfs_per hfs_c (hmLeRaw_mono_order (by omega) hfs_hm) p hp
  have hdx_ftail_bd : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → |dxFn f_tail p| ≤ C_tail * ((N : ℝ) / (K : ℝ)) * B := fun p hp =>
    fullGal_tail_dxFn_abs_le hP hN hK hB hfs_per hfs_cd1 hfs_hm p hp
  -- Measure of cylinder `cylMeasure N S.P univ = 2 π N * volE`:
  have hμ : cylMeasure (N : ℝ) S.P = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ S.P.E) := by
    rw [cylMeasure_eq_cylMeas]; unfold cylMeas; rw [Measure.prod_restrict]; rfl
  have hvol_cyl : (cylMeasure (N : ℝ) S.P univ).toReal = 2 * π * (N : ℝ) * volE := by
    rw [hμ, Measure.restrict_apply MeasurableSet.univ, univ_inter, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hfin_cyl : cylMeasure (N : ℝ) S.P univ ≠ ⊤ := by
    rw [hμ, Measure.restrict_apply MeasurableSet.univ, univ_inter, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) (isCompact_symE (hi := S.P.hi) hlo).measure_lt_top.ne
  -- Helper: pointwise bound `|g p| ≤ M` on `S.P.E` + continuity gives `HmLe 0 g (√(2 π N * volE) * M)`:
  have hpt_to_hm0 : ∀ (g : ℝ × ℝ → ℝ) (M : ℝ), 0 ≤ M → ContinuousOn g (univ ×ˢ S.P.E) →
      (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → |g p| ≤ M) →
      HmLe (N : ℝ) S.P 0 g (√(2 * π * (N : ℝ) * volE) * M) := fun g M hM hg_c hg_bd => by
    have : IsFiniteMeasure (cylMeasure (N : ℝ) S.P) := ⟨lt_top_iff_ne_top.2 hfin_cyl⟩
    have hg_m : AEStronglyMeasurable g (cylMeasure (N : ℝ) S.P) := by
      rw [hμ]; exact (hg_c.mono (Set.prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable (measurableSet_Ioc.prod hE_meas)
    have hg_lp : MemLp g 2 (cylMeasure (N : ℝ) S.P) := by
      refine MemLp.mono' (memLp_const M) hg_m ?_
      rw [hμ]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with p hp
      rw [Real.norm_eq_abs]; exact hg_bd p hp.2
    have hsq : ∫ p, g p ^ 2 ∂(cylMeasure (N : ℝ) S.P) ≤ (√(2 * π * (N : ℝ) * volE) * M) ^ 2 := by
      have h1 : ∫ p, g p ^ 2 ∂(cylMeasure (N : ℝ) S.P) ≤ ∫ _ : ℝ × ℝ, M ^ 2 ∂(cylMeasure (N : ℝ) S.P) := by
        refine integral_mono_ae hg_lp.integrable_sq (integrable_const _) ?_
        rw [hμ]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with p hp
        rw [← sq_abs (g p)]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd p hp.2) 2
      rw [integral_const, Measure.real, smul_eq_mul, hvol_cyl] at h1
      rw [mul_pow, Real.sq_sqrt (by positivity)]; exact h1
    exact hmLe0_of_L2_sq hP hN (by positivity) hg_lp hsq
  -- Term 1: `wtdFn (-(cSmOp + cr) * dxFn f_tail)`:
  let T1 : ℝ × ℝ → ℝ := fun p =>
    wtdFn S.P (fun r => -(cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) r + rf.cr s r) * dxFn f_tail r) p
  have hT1_c : ContinuousOn T1 (univ ×ˢ S.P.E) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => Real.sign p.2 * S.P.φ p.2) (univ ×ˢ S.P.E) :=
      (continuousOn_sign_snd hP).mul (hP.φ_smooth.continuous.comp continuous_snd).continuousOn
    exact h1.mul ((hcSm_cont.add hcr_ok.c1.continuousOn).neg.mul hdx_ftail_cont)
  have hT1_hm0 : HmLe (N : ℝ) S.P 0 T1 (√(2 * π * (N : ℝ) * volE) * (M_c * Mφ * C_tail * ((N : ℝ) / (K : ℝ)) * B)) := by
    refine hpt_to_hm0 T1 _ (by positivity) hT1_c fun p hp => ?_
    dsimp only [T1, wtdFn]
    rw [abs_mul, abs_mul, abs_mul, abs_neg]
    have hsg : |Real.sign p.2| ≤ 1 := by
      rcases lt_trichotomy p.2 0 with h | h | h
      · rw [Real.sign_of_neg h]; norm_num
      · rw [h, Real.sign_zero]; norm_num
      · rw [Real.sign_of_pos h]; norm_num
    calc |Real.sign p.2| * |S.P.φ p.2| * (|cSmOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) p + rf.cr s p| * |dxFn f_tail p|)
        ≤ (1 * Mφ) * (M_c * (C_tail * ((N : ℝ) / (K : ℝ)) * B)) :=
          mul_le_mul (mul_le_mul hsg (hφ_bd p.2 hp) (abs_nonneg _) zero_le_one)
            (mul_le_mul (hc_tot_bd p hp) (hdx_ftail_bd p hp) (abs_nonneg _) hMc_pos.le)
            (by positivity) (by positivity)
      _ = M_c * Mφ * C_tail * ((N : ℝ) / (K : ℝ)) * B := by ring
  -- Term 2: `wtdFn (R0Op f_tail) = RvOp (wtdFn f_tail)` via `RvOp_hmLe_horiz_bound_anyLam` at `i = 0`:
  have hw_ftail_per : PerX (N : ℝ) (wtdFn S.P f_tail) := fun r => by dsimp only [wtdFn]; rw [hftail_per r]
  have hw_ftail_cd1 : ContDiffOn ℝ (1 : ℕ) (wtdFn S.P f_tail) (univ ×ˢ S.P.E) := by
    have hsg_cd : ContDiffOn ℝ (1 : ℕ) (fun r : ℝ × ℝ => Real.sign r.2 * S.P.φ r.2) (univ ×ˢ S.P.E) :=
      (contDiffOn_sign_snd hP).mul ((hP.φ_smooth.of_le (by simp)).comp contDiff_snd).contDiffOn
    exact hsg_cd.mul hftail_cd1
  have hw_ftail_hm0 : HmLe (N : ℝ) S.P 0 (wtdFn S.P f_tail)
      (√(2 * π * (N : ℝ) * volE) * (Mφ * C_tail * ((N : ℝ) / (K : ℝ)) * B)) := by
    refine hpt_to_hm0 _ _ (by positivity) hw_ftail_cd1.continuousOn fun p hp => ?_
    dsimp only [wtdFn]; rw [abs_mul, abs_mul]
    have hsg : |Real.sign p.2| ≤ 1 := by
      rcases lt_trichotomy p.2 0 with h | h | h
      · rw [Real.sign_of_neg h]; norm_num
      · rw [h, Real.sign_zero]; norm_num
      · rw [Real.sign_of_pos h]; norm_num
    calc |Real.sign p.2| * |S.P.φ p.2| * |f_tail p|
        ≤ (1 * Mφ) * (C_tail * ((N : ℝ) / (K : ℝ)) * B) :=
          mul_le_mul (mul_le_mul hsg (hφ_bd p.2 hp) (abs_nonneg _) zero_le_one) (hftail_bd p hp) (abs_nonneg _) (by positivity)
      _ = Mφ * C_tail * ((N : ℝ) / (K : ℝ)) * B := by ring
  have hRv_res := hRv (k := rf.k) (lamf := lamf) (lam := rf.lam s) (Bhat := rf.Bhat s)
    (Φ := rf.Φ s) (Z := rf.Z s) (Z₁ := Z₁s) (Z₂ := Z₂s) (v := wtdFn S.P f_tail) (a := aZ) (b := bZ)
    (δ₁ := δ₁) (δ₂ := δ₂) (bΦ := bΦ) (A := √(2 * π * (N : ℝ) * volE) * (Mφ * C_tail * ((N : ℝ) / (K : ℝ)) * B)) (i := 0)
    hN hN1 (hk_ok_of (le_max_right _ _)) hlamf_rng hlam_rng hZ_eq hZ₁ hZ₁_cm hZ₂_per hZ₂_cm hΦ_per hΦ_cm
    hδ₁_nn hδ₂_nn hbΦ_nn (hδ_sum_le.trans ((min_le_left _ _).trans (min_le_right _ _)))
    hw_ftail_per hw_ftail_cd1 (by positivity) (Nat.zero_le m) hw_ftail_hm0
  have hT2_eq : ∀ p : ℝ × ℝ, wtdFn S.P (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) f_tail) p =
      RvOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (wtdFn S.P f_tail) p := fun p => by
    unfold R0Op RvOp
    have hpq : (fun r => S.P.p r.2 * f_tail r) = fun r => S.P.φ r.2 * wtdFn S.P f_tail r :=
      funext fun r => p_mul_eq_phi_mul_wtd S.P f_tail r
    rw [hpq]; unfold wtdFn; ring
  have hT2_hm0 : HmLe (N : ℝ) S.P 0
      (wtdFn S.P (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) f_tail))
      (C_Rv * K_tot * (√(2 * π * (N : ℝ) * volE) * (Mφ * C_tail * ((N : ℝ) / (K : ℝ)) * B))) := by
    let rem_s : ℝ := δ₁ ^ 2 + δ₂ + (match rf.k with | some d => d⁻¹ | none => 0) + |rf.lam s - lamf| + |rf.Bhat s| + bΦ
    have hcongr : HmLe (N : ℝ) S.P 0
        (wtdFn S.P (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) f_tail))
        (C_Rv * (δ₁ + rem_s) * (√(2 * π * (N : ℝ) * volE) * (Mφ * C_tail * ((N : ℝ) / (K : ℝ)) * B))) := by
      have hfun : wtdFn S.P (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) f_tail) =
          RvOp ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (wtdFn S.P f_tail) := funext hT2_eq
      rw [hfun]; exact hRv_res
    refine hmLeRaw_mono_bound (by positivity) ?_ hcongr
    have h1 : δ₁ + rem_s ≤ K_tot := hδ₁_rem_le.trans (by
      calc K_tot * lv.L ^ (-22 : ℝ) ≤ K_tot * 1 := mul_le_mul_of_nonneg_left hL_pow22 hKtot_nn
        _ = K_tot := mul_one _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC_Rv.le) (by positivity)
  have hsum := hmLe_add_hl hP (by positivity) (by positivity) hT1_hm0 hT2_hm0
  have hF_split : wtdFn S.P F_tail = fun p => T1 p +
      wtdFn S.P (R0Op ϱ rf.k S.P lamf (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) f_tail) p :=
    funext fun p => by dsimp only [F_tail, T1, wtdFn]; ring
  refine ⟨hFtail_cont, ?_⟩
  rw [hF_split]
  refine hmLeRaw_mono_bound (by positivity) ?_ hsum
  have hsqrtN : √(2 * π * (N : ℝ) * volE) = √(2 * π * volE) * √(N : ℝ) := by
    rw [show 2 * π * (N : ℝ) * volE = (2 * π * volE) * (N : ℝ) by ring, Real.sqrt_mul (by positivity)]
  rw [hsqrtN]
  have hB_le : (√(2 * π * volE) * √(N : ℝ)) * (M_c * Mφ * C_tail * ((N : ℝ) / (K : ℝ)) * B) +
      C_Rv * K_tot * ((√(2 * π * volE) * √(N : ℝ)) * (Mφ * C_tail * ((N : ℝ) / (K : ℝ)) * B)) ≤
      C_u * √(N : ℝ) * ((N : ℝ) / (K : ℝ)) * B := by
    have h1 : (√(2 * π * volE) * √(N : ℝ)) * (M_c * Mφ * C_tail * ((N : ℝ) / (K : ℝ)) * B) +
        C_Rv * K_tot * ((√(2 * π * volE) * √(N : ℝ)) * (Mφ * C_tail * ((N : ℝ) / (K : ℝ)) * B)) =
        ((M_c * Mφ + C_Rv * K_tot * Mφ) * √(2 * π * volE) * C_tail) * (√(N : ℝ) * ((N : ℝ) / (K : ℝ)) * B) := by ring
    rw [h1]
    have hCu : (M_c * Mφ + C_Rv * K_tot * Mφ) * √(2 * π * volE) * C_tail ≤ C_u := by dsimp only [C_u]; linarith
    calc _ ≤ C_u * (√(N : ℝ) * ((N : ℝ) / (K : ℝ)) * B) := mul_le_mul_of_nonneg_right hCu (by positivity)
      _ = C_u * √(N : ℝ) * ((N : ℝ) / (K : ℝ)) * B := by ring
  simpa using hB_le

/-- Direct projection of a pointwise `MildSol` `f s p - f a p = ∫_a^s G_s τ p dτ` onto
`L2E` (mode `0`) and `ModeVec S.P B` (`B ⊆ Icc 1 K`), requiring ONLY `ContinuousOn (G_s τ)` and
uniform pointwise bound `|G_s τ p| ≤ M_G` (NO `H^2_y` regularity of `G_s τ` needed!). -/
lemma mildSol_to_mode0_and_band_mild {P : Profile} (hP : P.IsStrip) {N K : ℕ} (hN : 1 ≤ N)
    {a b : ℝ} (hab : a ≤ b) {f G_s : ℝ → ℝ × ℝ → ℝ} {B_f M_G : ℝ}
    (hBf : 0 ≤ B_f) (hMG : 0 ≤ M_G)
    (hf_c : ∀ s ∈ Icc a b, ContinuousOn (f s) (univ ×ˢ P.E))
    (hf_hm : ∀ s ∈ Icc a b, HmLe (N : ℝ) P 2 (f s) B_f)
    (hf_cont : HmContOnData (N : ℝ) P 2 (Icc a b) f)
    (hG_c : ∀ s ∈ Icc a b, ContinuousOn (G_s s) (univ ×ˢ P.E))
    (hG_bd : ∀ s ∈ Icc a b, ∀ p : ℝ × ℝ, p.2 ∈ P.E → |G_s s p| ≤ M_G)
    (hG_m : ∀ p : ℝ × ℝ, p.2 ∈ P.E → AEStronglyMeasurable (fun τ => G_s τ p) (volume.restrict (Icc a b)))
    (hmild_pt : ∀ s ∈ Icc a b, ∀ p : ℝ × ℝ, p.2 ∈ P.E → f s p - f a p = ∫ τ in a..s, G_s τ p) :
    let G₀ : ℝ → L2E P.lo P.hi := fun τ => if hτ : τ ∈ Icc a b then modeProj0 hP hN (hG_c τ hτ) else 0
    let G_B : ∀ (B : Finset ℕ), B ⊆ Finset.Icc 1 K → ℝ → ModeVec P B :=
      fun B _ τ => if hτ : τ ∈ Icc a b then modeProjB hP hN B (hG_c τ hτ) else 0
    ∃ (U : C(Icc a b, FullGalH P.lo P.hi K 2)) (M_B : ℝ),
      (∀ s : Icc a b, U s = fullGalProj P.lo P.hi N K 2 (f s)) ∧
      0 ≤ M_B ∧
      AEStronglyMeasurable G₀ (volume.restrict (Icc a b)) ∧
      (∀ s : Icc a b, wtdH1DCLM hP 2 (U s).1 =
        wtdH1DCLM hP 2 (U ⟨a, left_mem_Icc.mpr hab⟩).1 + ∫ τ in a..(s : ℝ), G₀ τ) ∧
      ∀ (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K),
        AEStronglyMeasurable (G_B B hB) (volume.restrict (Icc a b)) ∧
        (∀ τ ∈ Icc a b, ‖G_B B hB τ‖ ≤ M_B) ∧
        ∀ s : Icc a b, fullGalToModeVec hP K 2 B hB (U s) =
          fullGalToModeVec hP K 2 B hB (U ⟨a, left_mem_Icc.mpr hab⟩) + ∫ τ in a..(s : ℝ), G_B B hB τ := by
  intro G₀ G_B
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have h2piN : 0 < 2 * π * (N : ℝ) := by positivity
  have hE_meas : MeasurableSet P.E := measurableSet_symE hlo
  obtain ⟨Mφ0, hMφ0⟩ := (isCompact_symE (hi := P.hi) hlo).exists_bound_of_continuousOn hP.φ_smooth.continuous.continuousOn
  let Mφ : ℝ := max Mφ0 1
  have hMφ_pos : 0 < Mφ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ_bd : ∀ y ∈ P.E, |P.φ y| ≤ Mφ := fun y hy =>
    (show |P.φ y| ≤ Mφ0 by simpa [Real.norm_eq_abs] using hMφ0 y hy).trans (le_max_left _ _)
  have hsg_bd : ∀ y : ℝ, |Real.sign y| ≤ 1 := fun y => by
    rcases lt_trichotomy y 0 with h | h | h
    · rw [Real.sign_of_neg h]; norm_num
    · rw [h, Real.sign_zero]; norm_num
    · rw [Real.sign_of_pos h]; norm_num
  -- Continuity of `U : C(Icc a b, FullGalH P.lo P.hi K 2)`:
  obtain ⟨C_ext, hCext_pos, hExt⟩ := fullGalProj_props hP 2 (by omega)
  let C_proj : ℝ := √C_ext / √(π * (N : ℝ))
  have hCproj_pos : 0 < C_proj := div_pos (Real.sqrt_pos.2 hCext_pos) (Real.sqrt_pos.2 (by positivity))
  have hU_cont : Continuous (fun s : Icc a b => fullGalProj P.lo P.hi N K 2 (f s)) := by
    rw [Metric.continuous_iff]
    intro s₁ ε hε
    obtain ⟨δ, hδ, hclose⟩ := hf_cont s₁.1 s₁.2 (ε / (2 * C_proj)) (by positivity)
    refine ⟨δ, hδ, fun s hs => ?_⟩
    have hdiff : fullGalProj P.lo P.hi N K 2 (f s) - fullGalProj P.lo P.hi N K 2 (f s₁) =
        fullGalProj P.lo P.hi N K 2 (fun p => f s p - f s₁ p) := by
      have h1 := fullGalProj_add_smul hP (K := K) hN (by omega) hBf hBf (hf_c s.1 s.2) (hf_c s₁.1 s₁.2)
        (hf_hm s.1 s.2) (hf_hm s₁.1 s₁.2) (-1)
      rw [neg_one_smul, ← sub_eq_add_neg] at h1
      rw [← h1]; congr 1; funext p; ring
    rw [dist_eq_norm, hdiff]
    have hbd := (hExt (K := K) hN (by positivity) ((hf_c s.1 s.2).sub (hf_c s₁.1 s₁.2))
      (hclose s.1 s.2 (by simpa [Subtype.dist_eq, Real.dist_eq] using hs))).2.2.2
    have hsimp : C_proj * (ε / (2 * C_proj)) = ε / 2 := by field_simp [hCproj_pos.ne']
    calc ‖fullGalProj P.lo P.hi N K 2 (fun p => f s p - f s₁ p)‖
        ≤ C_proj * (ε / (2 * C_proj)) := hbd
      _ = ε / 2 := hsimp
      _ < ε := half_lt_self hε
  let U : C(Icc a b, FullGalH P.lo P.hi K 2) := ⟨fun s => fullGalProj P.lo P.hi N K 2 (f s), hU_cont⟩
  -- Pointwise-in-`y` Fubini for `∫_x (f s - f a) w = ∫_τ ∫_x G_s τ w`:
  have hfub_w : ∀ (s : Icc a b) (y : ℝ) (hy : y ∈ P.E) (w : ℝ → ℝ), Continuous w → (∀ x, |w x| ≤ 1) →
      (∫ x in (0 : ℝ)..(2 * π * N), (f s (x, y) - f a (x, y)) * w x) =
        ∫ τ in a..(s : ℝ), (∫ x in (0 : ℝ)..(2 * π * N), G_s τ (x, y) * w x) := by
    intro s y hy w hw_c hw_bd
    let μτ : Measure ℝ := volume.restrict (Ioc a (s : ℝ))
    let μx : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π * N))
    let H : ℝ × ℝ → ℝ := fun z => G_s z.1 (z.2, y) * w z.2
    have hH_m : AEStronglyMeasurable H (μτ.prod μx) := by
      let xn : ℕ → ℝ → ℝ := fun k x => ((⌊(2 : ℝ) ^ k * x⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k
      let Hk : ℕ → ℝ × ℝ → ℝ := fun k z => G_s z.1 (xn k z.2, y) * w (xn k z.2)
      have hHk_m : ∀ k : ℕ, AEStronglyMeasurable (Hk k) (μτ.prod μx) := fun k => by
        have hpart : ∀ z : ℝ × ℝ, Hk k z =
            ∑' m : ℤ, ({z : ℝ × ℝ | ⌊(2 : ℝ) ^ k * z.2⌋ = m}).indicator
              (fun z => G_s z.1 (((m : ℝ) / (2 : ℝ) ^ k), y) * w ((m : ℝ) / (2 : ℝ) ^ k)) z := fun z => by
          rw [tsum_eq_single (⌊(2 : ℝ) ^ k * z.2⌋)]
          · simp [Hk, xn]
          · intro m hm; rw [Set.indicator_of_notMem]; simp [Ne.symm hm]
        have hsum_m : AEStronglyMeasurable (fun z : ℝ × ℝ =>
            ∑' m : ℤ, ({z : ℝ × ℝ | ⌊(2 : ℝ) ^ k * z.2⌋ = m}).indicator
              (fun z => G_s z.1 (((m : ℝ) / (2 : ℝ) ^ k), y) * w ((m : ℝ) / (2 : ℝ) ^ k)) z) (μτ.prod μx) := by
          refine AEStronglyMeasurable.tsum fun m => ?_
          have hset_m : MeasurableSet {z : ℝ × ℝ | ⌊(2 : ℝ) ^ k * z.2⌋ = m} :=
            (Int.measurable_floor.comp (measurable_const.mul measurable_snd)) (measurableSet_singleton m)
          have hslice : AEStronglyMeasurable (fun τ : ℝ => G_s τ (((m : ℝ) / (2 : ℝ) ^ k), y) * w ((m : ℝ) / (2 : ℝ) ^ k)) μτ :=
            ((hG_m (_, y) hy).mono_measure (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl s.2.2)) le_rfl)).mul_const _
          exact (hslice.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).indicator hset_m
        exact hsum_m.congr (Eventually.of_forall fun z => (hpart z).symm)
      refine aestronglyMeasurable_of_tendsto_ae atTop hHk_m ?_
      have hmem : ∀ᵐ z : ℝ × ℝ ∂(μτ.prod μx), z.1 ∈ Ioc a (s : ℝ) := by
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz; exact hz.1
      filter_upwards [hmem] with z hz
      have hτJ : z.1 ∈ Icc a b := ⟨hz.1.le, hz.2.trans s.2.2⟩
      have hxc : Continuous (fun x => G_s z.1 (x, y) * w x) :=
        (continuousOn_univ.1 ((hG_c z.1 hτJ).comp
          ((continuous_id.prodMk continuous_const).continuousOn (s := univ)) fun x _ => ⟨trivial, hy⟩)).mul hw_c
      have hxn : Tendsto (fun k => xn k z.2) atTop (𝓝 z.2) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
        refine ⟨M, fun k hk => ?_⟩
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hfl1 : ((⌊(2 : ℝ) ^ k * z.2⌋ : ℤ) : ℝ) ≤ (2 : ℝ) ^ k * z.2 := Int.floor_le _
        have hfl2 : (2 : ℝ) ^ k * z.2 < ((⌊(2 : ℝ) ^ k * z.2⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
        rw [Real.dist_eq, abs_lt]
        have h1 : (1 : ℝ) / (2 : ℝ) ^ k < ε := by
          have hk2 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
          have hMk : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have : 1 / ε < (2 : ℝ) ^ k := hM.trans (hMk.trans_lt hk2)
          exact (div_lt_iff₀ h2pos).2 ((div_lt_iff₀ hε).1 this |>.trans_eq (mul_comm _ _))
        constructor <;> dsimp only [xn]
        · rw [div_sub' h2pos.ne', lt_div_iff₀ h2pos]; linarith [(div_lt_iff₀ h2pos).1 h1]
        · rw [div_sub' h2pos.ne', div_lt_iff₀ h2pos]; linarith [mul_pos hε h2pos]
      exact (hxc.tendsto z.2).comp hxn
    have hH_int : Integrable H (μτ.prod μx) := by
      have : IsFiniteMeasure μτ := ⟨by simp [μτ]⟩
      have : IsFiniteMeasure μx := ⟨by simp [μx]⟩
      refine (integrable_const M_G).mono' hH_m ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
      have hτJ : z.1 ∈ Icc a b := ⟨hz.1.1.le, hz.1.2.trans s.2.2⟩
      dsimp only [H]; rw [Real.norm_eq_abs, abs_mul]
      calc |G_s z.1 (z.2, y)| * |w z.2| ≤ M_G * 1 :=
            mul_le_mul (hG_bd z.1 hτJ (z.2, y) hy) (hw_bd z.2) (abs_nonneg _) hMG
        _ = M_G := mul_one _
    have hlhs : (∫ x in (0 : ℝ)..(2 * π * N), (f s (x, y) - f a (x, y)) * w x) = ∫ z, H z ∂(μτ.prod μx) := by
      rw [intervalIntegral.integral_of_le h2piN.le, integral_prod_symm H hH_int]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [H]
      rw [hmild_pt s.1 s.2 (x, y) hy, intervalIntegral.integral_of_le s.2.1, ← integral_mul_const]
    rw [hlhs, integral_prod H hH_int, intervalIntegral.integral_of_le s.2.1]
    exact integral_congr_ae (Eventually.of_forall fun τ => (intervalIntegral.integral_of_le h2piN.le).symm)
  -- Core 1D `L2E` projection helper for ANY continuous `|w| ≤ 1` and scaling `c_w ≥ 0`:
  have hL2E_core : ∀ (c_w : ℝ) (w : ℝ → ℝ) (hw_c : Continuous w) (hw_bd : ∀ x, |w x| ≤ 1)
      (g_L2 : ℝ → L2E P.lo P.hi) (u_L2 : Icc a b → L2E P.lo P.hi),
      0 ≤ c_w →
      (∀ τ ∈ Icc a b, (g_L2 τ : ℝ → ℝ) =ᵐ[volume.restrict P.E]
        fun y => Real.sign y * P.φ y * (c_w * ∫ x in (0 : ℝ)..(2 * π * N), G_s τ (x, y) * w x)) →
      (∀ s : Icc a b, (u_L2 s : ℝ → ℝ) =ᵐ[volume.restrict P.E]
        fun y => Real.sign y * P.φ y * (c_w * ∫ x in (0 : ℝ)..(2 * π * N), f s (x, y) * w x)) →
      AEStronglyMeasurable g_L2 (volume.restrict (Icc a b)) ∧
      (∀ τ ∈ Icc a b, ‖g_L2 τ‖ ≤ Mφ * c_w * (2 * π * (N : ℝ)) * M_G * √(volume P.E).toReal) ∧
      ∀ s : Icc a b, u_L2 s = u_L2 ⟨a, left_mem_Icc.mpr hab⟩ + ∫ τ in a..(s : ℝ), g_L2 τ := by
    intro c_w w hw_c hw_bd g_L2 u_L2 hcw hg_ae hu_ae
    have hG_mode_c : ∀ τ ∈ Icc a b, ContinuousOn (fun y => ∫ x in (0 : ℝ)..(2 * π * N), G_s τ (x, y) * w x) P.E := by
      intro τ hτ y₀ hy₀
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hcomp : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) :=
        isCompact_Icc.prod (isCompact_symE (hi := P.hi) hlo)
      have hfw : ContinuousOn (fun q : ℝ × ℝ => G_s τ q * w q.1) (Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) :=
        ((hG_c τ hτ).mono (Set.prod_mono (subset_univ _) subset_rfl)).mul (hw_c.comp continuous_fst).continuousOn
      have huc := hcomp.uniformContinuousOn_of_continuous hfw
      have hden : 0 < 2 * π * (N : ℝ) + 1 := by positivity
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / (2 * π * (N : ℝ) + 1)) (by positivity)
      refine ⟨δ, hδ_pos, fun y hy hdy => ?_⟩
      rw [Real.dist_eq]
      have hint1 : IntervalIntegrable (fun x => G_s τ (x, y) * w x) volume 0 (2 * π * N) :=
        (hfw.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx, hy⟩)).intervalIntegrable_of_Icc h2piN.le
      have hint2 : IntervalIntegrable (fun x => G_s τ (x, y₀) * w x) volume 0 (2 * π * N) :=
        (hfw.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx, hy₀⟩)).intervalIntegrable_of_Icc h2piN.le
      rw [← intervalIntegral.integral_sub hint1 hint2]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π * N)
        (C := ε / (2 * π * (N : ℝ) + 1)) (f := fun x => G_s τ (x, y) * w x - G_s τ (x, y₀) * w x) (fun x hx => by
          rw [uIoc_of_le h2piN.le] at hx
          have hdp : dist (x, y) (x, y₀) < δ := by
            simpa [Prod.dist_eq, max_eq_right dist_nonneg] using hdy
          exact (hδ (x, y) ⟨⟨hx.1.le, hx.2⟩, hy⟩ (x, y₀) ⟨⟨hx.1.le, hx.2⟩, hy₀⟩ hdp).le)
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos h2piN] at hbd
      have hlt2 : ε / (2 * π * (N : ℝ) + 1) * (2 * π * (N : ℝ)) < ε := by
        calc ε / (2 * π * (N : ℝ) + 1) * (2 * π * (N : ℝ))
            < ε / (2 * π * (N : ℝ) + 1) * (2 * π * (N : ℝ) + 1) :=
              mul_lt_mul_of_pos_left (by linarith) (by positivity)
          _ = ε := div_mul_cancel₀ ε hden.ne'
      exact hbd.trans_lt hlt2
    have hG_mode_m : ∀ y ∈ P.E, AEStronglyMeasurable (fun τ => ∫ x in (0 : ℝ)..(2 * π * N), G_s τ (x, y) * w x)
        (volume.restrict (Icc a b)) := fun y hy =>
      aestronglyMeasurable_intervalIntegral_Icc (F := fun τ x => G_s τ (x, y) * w x) measurableSet_Icc h2piN.le
        (fun τ hτ => (((hG_c τ hτ).comp (continuous_id.prodMk continuous_const).continuousOn
          fun x _ => ⟨trivial, hy⟩).mul hw_c.continuousOn).mono (subset_univ _))
        (fun x _ => (hG_m (x, y) hy).mul aestronglyMeasurable_const)
    have hG_mode_bd : ∀ τ ∈ Icc a b, ∀ y ∈ P.E, |∫ x in (0 : ℝ)..(2 * π * N), G_s τ (x, y) * w x| ≤ (2 * π * (N : ℝ)) * M_G :=
      fun τ hτ y hy => by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π * (N : ℝ)) (C := M_G)
          (f := fun x => G_s τ (x, y) * w x) fun x _ => by
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul (hG_bd τ hτ (x, y) hy) (hw_bd x) (abs_nonneg _) hMG).trans (by rw [mul_one])
        rw [Real.norm_eq_abs, sub_zero, abs_of_pos h2piN] at h1; linarith
    have hg_meas : AEStronglyMeasurable g_L2 (volume.restrict (Icc a b)) := by
      refine PassageAux.aestronglyMeasurable_L2E_of_test1D hlo hlt fun φ hφ => ?_
      have hE_u : symE P.lo P.hi = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := symE_eq_union hlo
      have hdisj : Disjoint (Icc (-P.hi) (-P.lo)) (Icc P.lo P.hi) := Set.disjoint_left.2 fun y h1 h2 => by linarith [h1.2, h2.1]
      have hcongr_int : ∀ τ ∈ Icc a b, (∫ y in symE P.lo P.hi, (g_L2 τ : ℝ → ℝ) y * φ y) =
          (∫ y in (-P.hi)..(-P.lo), Real.sign y * P.φ y * (c_w * ∫ x in (0 : ℝ)..(2 * π * N), G_s τ (x, y) * w x) * φ y) +
          (∫ y in P.lo..P.hi, Real.sign y * P.φ y * (c_w * ∫ x in (0 : ℝ)..(2 * π * N), G_s τ (x, y) * w x) * φ y) := fun τ hτ => by
        have h1 : (∫ y in symE P.lo P.hi, (g_L2 τ : ℝ → ℝ) y * φ y) =
            ∫ y in symE P.lo P.hi, (Real.sign y * P.φ y * (c_w * ∫ x in (0 : ℝ)..(2 * π * N), G_s τ (x, y) * w x)) * φ y :=
          integral_congr_ae (by filter_upwards [hg_ae τ hτ] with y hy; rw [hy])
        rw [h1, hE_u]
        have hcont_y : ContinuousOn (fun y => Real.sign y * P.φ y *
            (c_w * ∫ x in (0 : ℝ)..(2 * π * N), G_s τ (x, y) * w x) * φ y) P.E := by
          have hsg_c : ContinuousOn Real.sign P.E := fun y hy => by
            have hne : y ≠ 0 := fun hz => by have := hy.1; rw [hz, abs_zero] at this; linarith
            rcases lt_or_gt_of_ne hne with hn | hp
            · exact (continuousWithinAt_const (b := (-1 : ℝ))).congr_of_eventuallyEq
                (Filter.mem_of_superset (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hn)) fun t ht => Real.sign_of_neg ht)
                (Real.sign_of_neg hn)
            · exact (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq
                (Filter.mem_of_superset (nhdsWithin_le_nhds ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds hp)) fun t ht => Real.sign_of_pos ht)
                (Real.sign_of_pos hp)
          exact ((hsg_c.mul hP.φ_smooth.continuous.continuousOn).mul (continuousOn_const.mul (hG_mode_c τ hτ))).mul
            hφ.1.continuous.continuousOn
        have hint1 : IntegrableOn (fun y => Real.sign y * P.φ y *
            (c_w * ∫ x in (0 : ℝ)..(2 * π * N), G_s τ (x, y) * w x) * φ y) (Icc (-P.hi) (-P.lo)) volume :=
          (hcont_y.mono (by rw [profile_E_eq_union hP]; exact subset_union_left)).integrableOn_compact isCompact_Icc
        have hint2 : IntegrableOn (fun y => Real.sign y * P.φ y *
            (c_w * ∫ x in (0 : ℝ)..(2 * π * N), G_s τ (x, y) * w x) * φ y) (Icc P.lo P.hi) volume :=
          (hcont_y.mono (by rw [profile_E_eq_union hP]; exact subset_union_right)).integrableOn_compact isCompact_Icc
        rw [setIntegral_union hdisj measurableSet_Icc hint1 hint2,
          intervalIntegral.integral_of_le (by linarith : -P.hi ≤ -P.lo),
          intervalIntegral.integral_of_le hlt.le,
          Measure.restrict_congr_set Ioc_ae_eq_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      have hm_neg : AEStronglyMeasurable (fun τ => ∫ y in (-P.hi)..(-P.lo),
          Real.sign y * P.φ y * (c_w * ∫ x in (0 : ℝ)..(2 * π * N), G_s τ (x, y) * w x) * φ y) (volume.restrict (Icc a b)) := by
        refine aestronglyMeasurable_intervalIntegral_Icc
          (F := fun τ y => Real.sign y * P.φ y * (c_w * ∫ x in (0 : ℝ)..(2 * π * N), G_s τ (x, y) * w x) * φ y)
          measurableSet_Icc (by linarith) (fun τ hτ => ?_) (fun y hy => ?_)
        · have hsg : ContinuousOn Real.sign (Icc (-P.hi) (-P.lo)) :=
            continuousOn_const.congr fun y hy => Real.sign_of_neg (by linarith [hy.2])
          exact ((hsg.mul hP.φ_smooth.continuous.continuousOn).mul
            (continuousOn_const.mul ((hG_mode_c τ hτ).mono (by rw [profile_E_eq_union hP]; exact subset_union_left)))).mul
            hφ.1.continuous.continuousOn
        · have hyE : y ∈ P.E := by rw [profile_E_eq_union hP]; exact Or.inl hy
          exact (aestronglyMeasurable_const.mul ((hG_mode_m y hyE).const_mul c_w)).mul aestronglyMeasurable_const
      have hm_pos : AEStronglyMeasurable (fun τ => ∫ y in P.lo..P.hi,
          Real.sign y * P.φ y * (c_w * ∫ x in (0 : ℝ)..(2 * π * N), G_s τ (x, y) * w x) * φ y) (volume.restrict (Icc a b)) := by
        refine aestronglyMeasurable_intervalIntegral_Icc
          (F := fun τ y => Real.sign y * P.φ y * (c_w * ∫ x in (0 : ℝ)..(2 * π * N), G_s τ (x, y) * w x) * φ y)
          measurableSet_Icc hlt.le (fun τ hτ => ?_) (fun y hy => ?_)
        · have hsg : ContinuousOn Real.sign (Icc P.lo P.hi) :=
            continuousOn_const.congr fun y hy => Real.sign_of_pos (by linarith [hy.1])
          exact ((hsg.mul hP.φ_smooth.continuous.continuousOn).mul
            (continuousOn_const.mul ((hG_mode_c τ hτ).mono (by rw [profile_E_eq_union hP]; exact subset_union_right)))).mul
            hφ.1.continuous.continuousOn
        · have hyE : y ∈ P.E := by rw [profile_E_eq_union hP]; exact Or.inr hy
          exact (aestronglyMeasurable_const.mul ((hG_mode_m y hyE).const_mul c_w)).mul aestronglyMeasurable_const
      exact (hm_neg.add hm_pos).congr (by filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact (hcongr_int τ hτ).symm)
    have hg_bd : ∀ τ ∈ Icc a b, ‖g_L2 τ‖ ≤ Mφ * c_w * (2 * π * (N : ℝ)) * M_G * √(volume P.E).toReal := fun τ hτ => by
      have : IsFiniteMeasure (volume.restrict (symE P.lo P.hi)) := isFiniteMeasure_symE hlo
      have hsq : ‖g_L2 τ‖ ^ 2 ≤ (Mφ * c_w * (2 * π * (N : ℝ)) * M_G * √(volume P.E).toReal) ^ 2 := by
        rw [L2E_norm_sq_eq_symE hlo (g_L2 τ)]
        have h1 : (∫ y in symE P.lo P.hi, ((g_L2 τ : ℝ → ℝ) y) ^ 2) ≤
            ∫ _ in symE P.lo P.hi, (Mφ * c_w * (2 * π * (N : ℝ)) * M_G) ^ 2 := by
          refine integral_mono_ae ((Lp.memLp (g_L2 τ)).integrable_sq) (integrable_const _) ?_
          filter_upwards [hg_ae τ hτ, ae_restrict_mem hE_meas] with y hy hyE
          rw [hy, ← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hcw]
          calc |Real.sign y| * |P.φ y| * (c_w * |∫ x in (0 : ℝ)..(2 * π * N), G_s τ (x, y) * w x|)
              ≤ (1 * Mφ) * (c_w * ((2 * π * (N : ℝ)) * M_G)) :=
                mul_le_mul (mul_le_mul (hsg_bd y) (hφ_bd y hyE) (abs_nonneg _) zero_le_one)
                  (mul_le_mul_of_nonneg_left (hG_mode_bd τ hτ y hyE) hcw) (by positivity) (by positivity)
            _ = Mφ * c_w * (2 * π * (N : ℝ)) * M_G := by ring
        rw [setIntegral_const, Measure.real, smul_eq_mul] at h1
        change (∫ y in symE P.lo P.hi, ((g_L2 τ : ℝ → ℝ) y) ^ 2) ≤
          (Mφ * c_w * (2 * π * (N : ℝ)) * M_G * √(volume (symE P.lo P.hi)).toReal) ^ 2
        rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]; linarith
      exact le_of_sq_le_sq hsq (by positivity)
    refine ⟨hg_meas, hg_bd, fun s => ?_⟩
    rw [eq_add_of_sub_eq' (a := u_L2 s) (b := u_L2 ⟨a, left_mem_Icc.mpr hab⟩)]
    have hg_ii : IntervalIntegrable g_L2 volume a (s : ℝ) := by
      have hi : IntegrableOn g_L2 (Icc a b) volume := by
        refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
          (C := Mφ * c_w * (2 * π * (N : ℝ)) * M_G * √(volume P.E).toReal)).mono' hg_meas ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact hg_bd τ hτ
      exact (hi.mono_set (uIcc_subset_Icc (left_mem_Icc.mpr hab) s.2)).intervalIntegrable
    refine ext_inner_left ℝ fun ψ => ?_
    have hcomm := (innerSL ℝ ψ).intervalIntegral_comp_comm hg_ii
    change ⟪ψ, u_L2 s - u_L2 ⟨a, left_mem_Icc.mpr hab⟩⟫ = (innerSL ℝ ψ) (∫ τ in a..(s : ℝ), g_L2 τ)
    rw [← hcomm]
    -- Rewrite both sides as integrals over `P.E` and `Ioc a s` and apply Fubini:
    have hLHS : ⟪ψ, u_L2 s - u_L2 ⟨a, left_mem_Icc.mpr hab⟩⟫ =
        ∫ y in P.E, (ψ : ℝ → ℝ) y * (Real.sign y * P.φ y *
          (c_w * ∫ τ in a..(s : ℝ), ∫ x in (0 : ℝ)..(2 * π * N), G_s τ (x, y) * w x)) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (u_L2 s) (u_L2 ⟨a, left_mem_Icc.mpr hab⟩),
        hu_ae s, hu_ae ⟨a, left_mem_Icc.mpr hab⟩, ae_restrict_mem hE_meas] with y hsub hs_y ha_y hyE
      simp only [RCLike.inner_apply, conj_trivial]
      rw [hsub, Pi.sub_apply, hs_y, ha_y]
      have h1_c : Continuous (fun x => f s (x, y) * w x) :=
        (continuousOn_univ.1 ((hf_c s.1 s.2).comp ((continuous_id.prodMk continuous_const).continuousOn (s := univ)) fun x _ => ⟨trivial, hyE⟩)).mul hw_c
      have h2_c : Continuous (fun x => f a (x, y) * w x) :=
        (continuousOn_univ.1 ((hf_c a (left_mem_Icc.mpr hab)).comp ((continuous_id.prodMk continuous_const).continuousOn (s := univ)) fun x _ => ⟨trivial, hyE⟩)).mul hw_c
      have hsub_i : (∫ x in (0 : ℝ)..(2 * π * N), f s (x, y) * w x) -
          (∫ x in (0 : ℝ)..(2 * π * N), f a (x, y) * w x) =
          ∫ x in (0 : ℝ)..(2 * π * N), (f s (x, y) - f a (x, y)) * w x := by
        rw [← intervalIntegral.integral_sub (h1_c.intervalIntegrable _ _) (h2_c.intervalIntegrable _ _)]
        exact intervalIntegral.integral_congr fun x _ => by ring
      rw [← mul_sub, ← mul_sub, hsub_i, hfub_w s y hyE w hw_c hw_bd, mul_comm]
    have hRHS : (∫ τ in a..(s : ℝ), (innerSL ℝ ψ) (g_L2 τ)) =
        ∫ τ in a..(s : ℝ), ∫ y in P.E, (ψ : ℝ → ℝ) y * (Real.sign y * P.φ y *
          (c_w * ∫ x in (0 : ℝ)..(2 * π * N), G_s τ (x, y) * w x)) := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      have hτJ : τ ∈ Icc a b := uIcc_subset_Icc (left_mem_Icc.mpr hab) s.2 hτ
      change ⟪ψ, g_L2 τ⟫ = _
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg_ae τ hτJ] with y hy
      simp only [RCLike.inner_apply, conj_trivial]; rw [hy, mul_comm]
    rw [hLHS, hRHS]
    -- 2D Fubini on `(τ, y) ∈ Ioc a s × P.E`:
    let μτ : Measure ℝ := volume.restrict (Ioc a (s : ℝ))
    let μy : Measure ℝ := volume.restrict P.E
    let K_ty : ℝ × ℝ → ℝ := fun z =>
      (ψ : ℝ → ℝ) z.2 * (Real.sign z.2 * P.φ z.2 * (c_w * ∫ x in (0 : ℝ)..(2 * π * N), G_s z.1 (x, z.2) * w x))
    have hK_m : AEStronglyMeasurable K_ty (μτ.prod μy) := by
      have hψ_m : AEStronglyMeasurable (fun z : ℝ × ℝ => (ψ : ℝ → ℝ) z.2) (μτ.prod μy) :=
        (Lp.aestronglyMeasurable ψ).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have hsgφ_m : AEStronglyMeasurable (fun z : ℝ × ℝ => Real.sign z.2 * P.φ z.2) (μτ.prod μy) := by
        have hsg_c : ContinuousOn Real.sign P.E :=
          (contDiffOn_sign_snd hP).continuousOn.comp
            (f := fun y : ℝ => ((0 : ℝ), y))
            ((continuous_const.prodMk continuous_id).continuousOn (s := P.E))
            fun y hy => ⟨trivial, hy⟩
        have h1 : AEStronglyMeasurable (fun y : ℝ => Real.sign y * P.φ y) μy :=
          (hsg_c.aestronglyMeasurable hE_meas).mul hP.φ_smooth.continuous.aestronglyMeasurable
        exact h1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have hM_m : AEStronglyMeasurable (fun z : ℝ × ℝ => ∫ x in (0 : ℝ)..(2 * π * N), G_s z.1 (x, z.2) * w x) (μτ.prod μy) := by
        -- Approximate in `y` by dyadic step functions `yn k` using `hG_mode_c` and `hG_mode_m`!
        let yn : ℕ → ℝ → ℝ := fun k y =>
          if P.lo ≤ |(((⌊(2 : ℝ) ^ k * y⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k)| ∧
             |(((⌊(2 : ℝ) ^ k * y⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k)| ≤ P.hi
          then ((⌊(2 : ℝ) ^ k * y⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k
          else if 0 ≤ y then P.lo else -P.lo
        let Mk : ℕ → ℝ × ℝ → ℝ := fun k z => ∫ x in (0 : ℝ)..(2 * π * N), G_s z.1 (x, yn k z.2) * w x
        have hyn_mem : ∀ k y, yn k y ∈ P.E := fun k y => by
          dsimp only [yn]; split_ifs with h1 h2
          · exact h1
          · exact ⟨by rw [abs_of_pos hlo], by rw [abs_of_pos hlo]; exact hlt.le⟩
          · exact ⟨by rw [abs_neg, abs_of_pos hlo], by rw [abs_neg, abs_of_pos hlo]; exact hlt.le⟩
        have hMk_m : ∀ k : ℕ, AEStronglyMeasurable (Mk k) (μτ.prod μy) := fun k => by
          let qm : ℤ → ℝ := fun m =>
            if P.lo ≤ |((m : ℝ) / (2 : ℝ) ^ k)| ∧ |((m : ℝ) / (2 : ℝ) ^ k)| ≤ P.hi
            then (m : ℝ) / (2 : ℝ) ^ k else if 0 ≤ m then P.lo else -P.lo
          have hqm_mem : ∀ m : ℤ, qm m ∈ P.E := fun m => by
            dsimp only [qm]; split_ifs with h1 h2
            · exact h1
            · exact ⟨by rw [abs_of_pos hlo], by rw [abs_of_pos hlo]; exact hlt.le⟩
            · exact ⟨by rw [abs_neg, abs_of_pos hlo], by rw [abs_neg, abs_of_pos hlo]; exact hlt.le⟩
          have hyn_eq : ∀ y : ℝ, yn k y = qm (⌊(2 : ℝ) ^ k * y⌋) := fun y => by
            dsimp only [yn, qm]
            have h0iff : (0 : ℝ) ≤ y ↔ (0 : ℤ) ≤ ⌊(2 : ℝ) ^ k * y⌋ := by
              rw [Int.floor_nonneg]; exact ⟨fun h => mul_nonneg (by positivity) h,
                fun h => nonneg_of_mul_nonneg_right h (by positivity)⟩
            by_cases h1 : P.lo ≤ |((⌊(2 : ℝ) ^ k * y⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k| ∧
                |((⌊(2 : ℝ) ^ k * y⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k| ≤ P.hi
            · rw [ite_eq_left_iff.2 fun hn => absurd h1 hn, ite_eq_left_iff.2 fun hn => absurd h1 hn]
            · rw [ite_eq_right_iff.2 fun hp => absurd hp h1, ite_eq_right_iff.2 fun hp => absurd hp h1]
              by_cases h2 : 0 ≤ y
              · rw [ite_eq_left_iff.2 fun hn => absurd h2 hn, ite_eq_left_iff.2 fun hn => absurd (h0iff.1 h2) hn]
              · rw [ite_eq_right_iff.2 fun hp => absurd hp h2,
                  ite_eq_right_iff.2 fun hp => absurd (h0iff.2 hp) h2]
          have hpart : ∀ z : ℝ × ℝ, Mk k z =
              ∑' m : ℤ, ({z : ℝ × ℝ | ⌊(2 : ℝ) ^ k * z.2⌋ = m}).indicator
                (fun z => ∫ x in (0 : ℝ)..(2 * π * N), G_s z.1 (x, qm m) * w x) z := fun z => by
            rw [tsum_eq_single (⌊(2 : ℝ) ^ k * z.2⌋)]
            · simp [Mk, hyn_eq]
            · intro m hm; rw [Set.indicator_of_notMem]; simp [Ne.symm hm]
          have hsum_m : AEStronglyMeasurable (fun z : ℝ × ℝ =>
              ∑' m : ℤ, ({z : ℝ × ℝ | ⌊(2 : ℝ) ^ k * z.2⌋ = m}).indicator
                (fun z => ∫ x in (0 : ℝ)..(2 * π * N), G_s z.1 (x, qm m) * w x) z) (μτ.prod μy) := by
            refine AEStronglyMeasurable.tsum fun m => ?_
            have hset_m : MeasurableSet {z : ℝ × ℝ | ⌊(2 : ℝ) ^ k * z.2⌋ = m} :=
              (Int.measurable_floor.comp (measurable_const.mul measurable_snd)) (measurableSet_singleton m)
            have hslice : AEStronglyMeasurable (fun τ => ∫ x in (0 : ℝ)..(2 * π * N), G_s τ (x, qm m) * w x) μτ :=
              (hG_mode_m (qm m) (hqm_mem m)).mono_measure
                (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl s.2.2)) le_rfl)
            exact (hslice.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).indicator hset_m
          exact hsum_m.congr (Eventually.of_forall fun z => (hpart z).symm)
        refine aestronglyMeasurable_of_tendsto_ae atTop hMk_m ?_
        have hmem_int : ∀ᵐ z : ℝ × ℝ ∂(μτ.prod μy), z.1 ∈ Ioc a (s : ℝ) ∧ P.lo < |z.2| ∧ |z.2| < P.hi := by
          rw [Measure.prod_restrict]
          have hbd_null : (volume : Measure (ℝ × ℝ)) ({z : ℝ × ℝ | z.2 = P.lo ∨ z.2 = -P.lo ∨ z.2 = P.hi ∨ z.2 = -P.hi}) = 0 := by
            rw [Measure.volume_eq_prod]
            have hs : ({P.lo, -P.lo, P.hi, -P.hi} : Set ℝ).Countable := by simp
            have hpre : {z : ℝ × ℝ | z.2 = P.lo ∨ z.2 = -P.lo ∨ z.2 = P.hi ∨ z.2 = -P.hi} =
                (univ : Set ℝ) ×ˢ ({P.lo, -P.lo, P.hi, -P.hi} : Set ℝ) := by ext z; simp
            rw [hpre, Measure.prod_prod, hs.measure_zero, mul_zero]
          have hbd_ae : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict (Ioc a (s : ℝ) ×ˢ P.E)),
              ¬ (z.2 = P.lo ∨ z.2 = -P.lo ∨ z.2 = P.hi ∨ z.2 = -P.hi) :=
            ae_restrict_of_ae (by rw [ae_iff]; simpa only [not_not] using hbd_null)
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas), hbd_ae] with z hz hne
          refine ⟨hz.1, lt_of_le_of_ne hz.2.1 ?_, lt_of_le_of_ne hz.2.2 ?_⟩
          · intro heq; rcases (abs_eq hlo.le).1 heq.symm with h1 | h1 <;> tauto
          · intro heq; rcases (abs_eq (hlo.trans hlt).le).1 heq with h1 | h1 <;> tauto
        filter_upwards [hmem_int] with z ⟨hz1, hlo_lt, hhi_lt⟩
        have hτJ : z.1 ∈ Icc a b := ⟨hz1.1.le, hz1.2.trans s.2.2⟩
        have hzE : z.2 ∈ P.E := ⟨hlo_lt.le, hhi_lt.le⟩
        have hyn_lim : Tendsto (fun k => yn k z.2) atTop (𝓝 z.2) := by
          have hbase : Tendsto (fun k : ℕ => ((⌊(2 : ℝ) ^ k * z.2⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 z.2) := by
            rw [Metric.tendsto_atTop]; intro ε hε
            obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
            refine ⟨M, fun k hk => ?_⟩
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            have hfl1 : ((⌊(2 : ℝ) ^ k * z.2⌋ : ℤ) : ℝ) ≤ (2 : ℝ) ^ k * z.2 := Int.floor_le _
            have hfl2 : (2 : ℝ) ^ k * z.2 < ((⌊(2 : ℝ) ^ k * z.2⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
            rw [Real.dist_eq, abs_lt]
            have h1 : (1 : ℝ) / (2 : ℝ) ^ k < ε := by
              have hk2 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
              have hMk : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
              have : 1 / ε < (2 : ℝ) ^ k := hM.trans (hMk.trans_lt hk2)
              exact (div_lt_iff₀ h2pos).2 ((div_lt_iff₀ hε).1 this |>.trans_eq (mul_comm _ _))
            constructor
            · rw [div_sub' h2pos.ne', lt_div_iff₀ h2pos]; linarith [(div_lt_iff₀ h2pos).1 h1]
            · rw [div_sub' h2pos.ne', div_lt_iff₀ h2pos]; linarith [mul_pos hε h2pos]
          have hev_in : ∀ᶠ k in atTop, P.lo ≤ |((⌊(2 : ℝ) ^ k * z.2⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k| ∧
              |((⌊(2 : ℝ) ^ k * z.2⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k| ≤ P.hi := by
            have h1 := hbase.abs.eventually (isOpen_Ioo.mem_nhds (show |z.2| ∈ Ioo P.lo P.hi from ⟨hlo_lt, hhi_lt⟩))
            filter_upwards [h1] with k hk; exact ⟨hk.1.le, hk.2.le⟩
          refine hbase.congr' ?_
          filter_upwards [hev_in] with k hk; dsimp only [yn]; simp only [hk, and_self, ↓reduceIte]
        have hcont_at : ContinuousWithinAt (fun y => ∫ x in (0 : ℝ)..(2 * π * N), G_s z.1 (x, y) * w x) P.E z.2 :=
          hG_mode_c z.1 hτJ z.2 hzE
        exact hcont_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hyn_lim
          (Eventually.of_forall fun k => hyn_mem k z.2))
      exact hψ_m.mul (hsgφ_m.mul (hM_m.const_mul c_w))
    have hK_int : Integrable K_ty (μτ.prod μy) := by
      have : IsFiniteMeasure μτ := ⟨by simp [μτ]⟩
      have : IsFiniteMeasure (volume.restrict (symE P.lo P.hi)) := isFiniteMeasure_symE hlo
      have : IsFiniteMeasure μy := isFiniteMeasure_symE hlo
      have hψ_L1 : Integrable (fun y : ℝ => |(ψ : ℝ → ℝ) y|) μy :=
        ((Lp.memLp ψ).integrable one_le_two).norm
      have hdom : Integrable (fun z : ℝ × ℝ => (Mφ * c_w * (2 * π * (N : ℝ)) * M_G) * |(ψ : ℝ → ℝ) z.2|) (μτ.prod μy) :=
        (integrable_const (Mφ * c_w * (2 * π * (N : ℝ)) * M_G)).mul_prod hψ_L1
      refine hdom.mono' hK_m ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with z hz
      have hτJ : z.1 ∈ Icc a b := ⟨hz.1.1.le, hz.1.2.trans s.2.2⟩
      dsimp only [K_ty]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hcw]
      calc |(ψ : ℝ → ℝ) z.2| * (|Real.sign z.2| * |P.φ z.2| * (c_w * |∫ x in (0 : ℝ)..(2 * π * N), G_s z.1 (x, z.2) * w x|))
          ≤ |(ψ : ℝ → ℝ) z.2| * ((1 * Mφ) * (c_w * ((2 * π * (N : ℝ)) * M_G))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (hsg_bd z.2) (hφ_bd z.2 hz.2) (abs_nonneg _) zero_le_one)
              (mul_le_mul_of_nonneg_left (hG_mode_bd z.1 hτJ z.2 hz.2) hcw) (by positivity) (by positivity)) (abs_nonneg _)
        _ = Mφ * c_w * (2 * π * (N : ℝ)) * M_G * |(ψ : ℝ → ℝ) z.2| := by ring
    have hL_fub : (∫ y in P.E, (ψ : ℝ → ℝ) y * (Real.sign y * P.φ y *
        (c_w * ∫ τ in a..(s : ℝ), ∫ x in (0 : ℝ)..(2 * π * N), G_s τ (x, y) * w x))) =
        ∫ z, K_ty z ∂(μτ.prod μy) := by
      rw [integral_prod_symm K_ty hK_int]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only [K_ty]
      rw [intervalIntegral.integral_of_le s.2.1, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    rw [hL_fub, integral_prod K_ty hK_int, intervalIntegral.integral_of_le s.2.1]
  -- Apply `hL2E_core` to mode `0` and each `(cos, sin)` mode in `B`:
  have hmode0 := hL2E_core (2 * π * (N : ℝ))⁻¹ (fun _ => 1) continuous_const (fun _ => by simp)
    G₀ (fun s => wtdH1DCLM hP 2 (U s).1) (by positivity)
    (fun τ hτ => by
      dsimp only [G₀]; rw [dite_eq_left hτ]
      filter_upwards [modeProj0_coeFn hP hN (hG_c τ hτ)] with y hy
      rw [hy]; unfold fMode0Raw wtdFn
      simp_rw [mul_one, intervalIntegral.integral_const_mul]; ring)
    (fun s => by
      obtain ⟨he0, _, _, _⟩ := hExt (K := K) hN hBf (hf_c s.1 s.2) (hf_hm s.1 s.2)
      filter_upwards [wtdH1DCLM_coeFn hP 2 (U s).1, ae_restrict_mem hE_meas] with y h1 hyE
      dsimp only [U, ContinuousMap.coe_mk] at h1 ⊢
      rw [h1, he0 y hyE]; unfold fMode0Raw; simp)
  let M_1 : ℝ := Mφ * (π * (N : ℝ))⁻¹ * (2 * π * (N : ℝ)) * M_G * √(volume P.E).toReal
  let M_B : ℝ := √(2 * (K : ℝ)) * M_1 + 1
  refine ⟨U, M_B, fun _ => rfl, by dsimp only [M_B, M_1]; positivity, hmode0.1, hmode0.2.2, ?_⟩
  intro B hB
  have hcoord : ∀ n : B,
      let gC : ℝ → L2E P.lo P.hi := fun τ => (G_B B hB τ n).ofLp.1
      let gS : ℝ → L2E P.lo P.hi := fun τ => (G_B B hB τ n).ofLp.2
      (AEStronglyMeasurable gC (volume.restrict (Icc a b)) ∧ (∀ τ ∈ Icc a b, ‖gC τ‖ ≤ M_1) ∧
        ∀ s : Icc a b, (fullGalToModeVec hP K 2 B hB (U s) n).ofLp.1 =
          (fullGalToModeVec hP K 2 B hB (U ⟨a, left_mem_Icc.mpr hab⟩) n).ofLp.1 + ∫ τ in a..(s : ℝ), gC τ) ∧
      (AEStronglyMeasurable gS (volume.restrict (Icc a b)) ∧ (∀ τ ∈ Icc a b, ‖gS τ‖ ≤ M_1) ∧
        ∀ s : Icc a b, (fullGalToModeVec hP K 2 B hB (U s) n).ofLp.2 =
          (fullGalToModeVec hP K 2 B hB (U ⟨a, left_mem_Icc.mpr hab⟩) n).ofLp.2 + ∫ τ in a..(s : ℝ), gS τ) := by
    intro n
    constructor
    · exact hL2E_core (π * (N : ℝ))⁻¹ (fun x => cos ((n.1 : ℝ) * x / N)) (by fun_prop) (fun _ => Real.abs_cos_le_one _)
        (fun τ => (G_B B hB τ n).ofLp.1) (fun s => (fullGalToModeVec hP K 2 B hB (U s) n).ofLp.1) (by positivity)
        (fun τ hτ => by
          dsimp only [G_B]; rw [dite_eq_left hτ]
          filter_upwards [(modeProjB_coeFn hP hN B (hG_c τ hτ) n).1] with y hy
          rw [hy]; unfold fModeCosRaw wtdFn
          simp_rw [mul_assoc, intervalIntegral.integral_const_mul]; ring)
        (fun s => by
          obtain ⟨_, hecs, _, _⟩ := hExt (K := K) hN hBf (hf_c s.1 s.2) (hf_hm s.1 s.2)
          have hmem : n.1 ∈ Finset.Icc 1 K := hB n.2
          change (wtdH1DCLM hP 2 ((U s).2 ⟨n.1, hmem⟩).1 : ℝ → ℝ) =ᵐ[volume.restrict P.E] _
          filter_upwards [wtdH1DCLM_coeFn hP 2 ((U s).2 ⟨n.1, hmem⟩).1, ae_restrict_mem hE_meas] with y h1 hyE
          dsimp only [U, ContinuousMap.coe_mk] at h1 ⊢
          rw [h1, (hecs ⟨n.1, hmem⟩ y hyE).1]; rfl)
    · exact hL2E_core (π * (N : ℝ))⁻¹ (fun x => sin ((n.1 : ℝ) * x / N)) (by fun_prop) (fun _ => Real.abs_sin_le_one _)
        (fun τ => (G_B B hB τ n).ofLp.2) (fun s => (fullGalToModeVec hP K 2 B hB (U s) n).ofLp.2) (by positivity)
        (fun τ hτ => by
          dsimp only [G_B]; rw [dite_eq_left hτ]
          filter_upwards [(modeProjB_coeFn hP hN B (hG_c τ hτ) n).2] with y hy
          rw [hy]; unfold fModeSinRaw wtdFn
          simp_rw [mul_assoc, intervalIntegral.integral_const_mul]; ring)
        (fun s => by
          obtain ⟨_, hecs, _, _⟩ := hExt (K := K) hN hBf (hf_c s.1 s.2) (hf_hm s.1 s.2)
          have hmem : n.1 ∈ Finset.Icc 1 K := hB n.2
          change (wtdH1DCLM hP 2 ((U s).2 ⟨n.1, hmem⟩).2 : ℝ → ℝ) =ᵐ[volume.restrict P.E] _
          filter_upwards [wtdH1DCLM_coeFn hP 2 ((U s).2 ⟨n.1, hmem⟩).2, ae_restrict_mem hE_meas] with y h1 hyE
          dsimp only [U, ContinuousMap.coe_mk] at h1 ⊢
          rw [h1, (hecs ⟨n.1, hmem⟩ y hyE).2]; rfl)
  have hGB_m : AEStronglyMeasurable (G_B B hB) (volume.restrict (Icc a b)) := by
    let eProd : (L2E P.lo P.hi × L2E P.lo P.hi) →L[ℝ] ModeH P :=
      (WithLp.linearEquiv 2 ℝ (L2E P.lo P.hi × L2E P.lo P.hi)).symm.toLinearMap.mkContinuous (√2) fun p => by
        have hsq : ‖WithLp.toLp 2 p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 p)
        have h1 : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ (√2 * ‖p‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt two_pos.le]
          have ha : ‖p.1‖ ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2
          have hb : ‖p.2‖ ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2
          linarith
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (hsq.trans_le h1)
    let ePi : (∀ _ : B, ModeH P) →L[ℝ] ModeVec P B :=
      (WithLp.linearEquiv 2 ℝ (∀ _ : B, ModeH P)).symm.toLinearMap.mkContinuous (√(B.card : ℝ)) fun v => by
        have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ n : B, ‖v n‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (β := fun _ : B => ModeH P) (WithLp.toLp 2 v)
        have hle : (∑ n : B, ‖v n‖ ^ 2) ≤ ∑ _ : B, ‖v‖ ^ 2 :=
          Finset.sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v n) 2
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hle
        have h1 : (B.card : ℝ) * ‖v‖ ^ 2 = (√(B.card : ℝ) * ‖v‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (hsq.trans_le (hle.trans_eq h1))
    have h1 : AEStronglyMeasurable (fun τ => WithLp.ofLp (G_B B hB τ)) (volume.restrict (Icc a b)) :=
      aestronglyMeasurable_finPi fun n =>
        eProd.continuous.comp_aestronglyMeasurable ((hcoord n).1.1.prodMk (hcoord n).2.1)
    exact ePi.continuous.comp_aestronglyMeasurable h1
  have hGB_bd : ∀ τ ∈ Icc a b, ‖G_B B hB τ‖ ≤ M_B := fun τ hτ => by
    have hsq : ‖G_B B hB τ‖ ^ 2 ≤ (√(2 * (K : ℝ)) * M_1) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hle_sum : (∑ n : B, ‖G_B B hB τ n‖ ^ 2) ≤ ∑ _ : B, (2 * M_1 ^ 2) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [WithLp.prod_norm_sq_eq_of_L2 (G_B B hB τ n)]
        have hc : ‖(G_B B hB τ n).ofLp.1‖ ^ 2 ≤ M_1 ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((hcoord n).1.2.1 τ hτ) 2
        have hs : ‖(G_B B hB τ n).ofLp.2‖ ^ 2 ≤ M_1 ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((hcoord n).2.2.1 τ hτ) 2
        exact (add_le_add hc hs).trans_eq (by ring)
      have hcard : (B.card : ℝ) ≤ (K : ℝ) := by
        have h1 : B.card ≤ (Finset.Icc 1 K).card := Finset.card_le_card hB
        rw [Nat.card_Icc] at h1; exact_mod_cast (show B.card ≤ K by omega)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hle_sum
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc (∑ n : B, ‖G_B B hB τ n‖ ^ 2) ≤ (B.card : ℝ) * (2 * M_1 ^ 2) := hle_sum
        _ ≤ (K : ℝ) * (2 * M_1 ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 2 * (K : ℝ) * M_1 ^ 2 := by ring
    exact (le_of_sq_le_sq hsq (by positivity)).trans (by dsimp only [M_B]; linarith)
  refine ⟨hGB_m, hGB_bd, fun s => ?_⟩
  have hGB_ii : IntervalIntegrable (G_B B hB) volume a (s : ℝ) := by
    have hi : IntegrableOn (G_B B hB) (Icc a b) volume := by
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_B)).mono' hGB_m ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact hGB_bd τ hτ
    exact (hi.mono_set (uIcc_subset_Icc (left_mem_Icc.mpr hab) s.2)).intervalIntegrable
  let ofPi : ModeVec P B →L[ℝ] (∀ _ : B, ModeH P) :=
    (WithLp.linearEquiv 2 ℝ (∀ _ : B, ModeH P)).toLinearMap.mkContinuous 1 fun v => by
      rw [one_mul]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun n => ?_
      exact PiLp.norm_apply_le v n
  let ofProd : ModeH P →L[ℝ] (L2E P.lo P.hi × L2E P.lo P.hi) :=
    (WithLp.linearEquiv 2 ℝ (L2E P.lo P.hi × L2E P.lo P.hi)).toLinearMap.mkContinuous 1 fun v => by
      rw [one_mul, Prod.norm_def]
      change max ‖v.ofLp.1‖ ‖v.ofLp.2‖ ≤ ‖v‖
      have hsq : ‖v.ofLp.1‖ ^ 2 + ‖v.ofLp.2‖ ^ 2 = ‖v‖ ^ 2 := (WithLp.prod_norm_sq_eq_of_L2 v).symm
      exact max_le
        (le_of_sq_le_sq (by linarith [sq_nonneg ‖v.ofLp.2‖]) (norm_nonneg v))
        (le_of_sq_le_sq (by linarith [sq_nonneg ‖v.ofLp.1‖]) (norm_nonneg v))
  apply WithLp.ofLp_injective; funext n; apply WithLp.ofLp_injective; apply Prod.ext
  · let evC : ModeVec P B →L[ℝ] L2E P.lo P.hi :=
      (ContinuousLinearMap.fst ℝ _ _).comp (ofProd.comp ((ContinuousLinearMap.proj n).comp ofPi))
    have hcomm := evC.intervalIntegral_comp_comm hGB_ii
    change (fullGalToModeVec hP K 2 B hB (U s) n).ofLp.1 =
      (fullGalToModeVec hP K 2 B hB (U ⟨a, left_mem_Icc.mpr hab⟩) n).ofLp.1 + evC (∫ τ in a..(s : ℝ), G_B B hB τ)
    rw [← hcomm]; exact (hcoord n).1.2.2 s
  · let evS : ModeVec P B →L[ℝ] L2E P.lo P.hi :=
      (ContinuousLinearMap.snd ℝ _ _).comp (ofProd.comp ((ContinuousLinearMap.proj n).comp ofPi))
    have hcomm := evS.intervalIntegral_comp_comm hGB_ii
    change (fullGalToModeVec hP K 2 B hB (U s) n).ofLp.2 =
      (fullGalToModeVec hP K 2 B hB (U ⟨a, left_mem_Icc.mpr hab⟩) n).ofLp.2 + evS (∫ τ in a..(s : ℝ), G_B B hB τ)
    rw [← hcomm]; exact (hcoord n).2.2.2 s

/-- If a `PerX N`, `ContinuousOn` function `g` has vanishing cylinder `L²` integral
`∫ p, g p ^ 2 ∂(cylMeasure N P) = 0`, then `g p = 0` everywhere on `univ ×ˢ P.E`! -/
lemma eq_zero_of_L2_sq_eq_zero {P : Profile} (hP : P.IsStrip) {N : ℕ} (hN : 1 ≤ N)
    {g : ℝ × ℝ → ℝ} (hg_per : PerX (N : ℝ) g) (hg_c : ContinuousOn g (univ ×ˢ P.E))
    (hsq0 : ∫ p, g p ^ 2 ∂(cylMeasure (N : ℝ) P) = 0) :
    ∀ p : ℝ × ℝ, p.2 ∈ P.E → g p = 0 := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have h2piN : 0 < 2 * π * (N : ℝ) := by positivity
  have hE_meas : MeasurableSet P.E := measurableSet_symE hlo
  have hμ : cylMeasure (N : ℝ) P = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ P.E) := by
    rw [cylMeasure_eq_cylMeas]; unfold cylMeas; rw [Measure.prod_restrict]; rfl
  have hint_sq : Integrable (fun p => g p ^ 2) (cylMeasure (N : ℝ) P) := by
    rw [hμ]
    exact (((hg_c.pow 2).mono (Set.prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE (hi := P.hi) hlo))).mono_set (Set.prod_mono Ioc_subset_Icc_self subset_rfl)
  have hae0 : (fun p => g p ^ 2) =ᵐ[cylMeasure (N : ℝ) P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hint_sq).1 hsq0
  intro p hp
  by_contra hne
  -- Shift `p.1` by an integer multiple of `2 * π * N` into `Icc 0 (2 * π * N)`:
  let k0 : ℤ := -⌊p.1 / (2 * π * (N : ℝ))⌋
  let x1 : ℝ := p.1 + k0 * (2 * π * (N : ℝ))
  have hx1_mem : x1 ∈ Icc (0 : ℝ) (2 * π * (N : ℝ)) := ⟨by
    dsimp only [x1, k0]; push_cast
    have := (le_div_iff₀ h2piN).1 (Int.floor_le (p.1 / (2 * π * (N : ℝ)))); linarith, by
    dsimp only [x1, k0]; push_cast
    have := (div_lt_iff₀ h2piN).1 (Int.lt_floor_add_one (p.1 / (2 * π * (N : ℝ)))); linarith⟩
  have hg_eq : g (x1, p.2) = g p := by
    have hper : Function.Periodic (fun u => g (u, p.2)) (2 * π * (N : ℝ)) := fun u => hg_per (u, p.2)
    exact hper.int_mul k0 p.1
  have hne1 : g (x1, p.2) ≠ 0 := by rw [hg_eq]; exact hne
  have hcont_at : ContinuousWithinAt g (univ ×ˢ P.E) (x1, p.2) := hg_c (x1, p.2) ⟨trivial, hp⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hcont_at (isOpen_ne.mem_nhds hne1))
  -- Construct an open rectangle `Ioo ax bx ×ˢ Ioo ay by ⊆ Ioc 0 (2πN) ×ˢ P.E ∩ B((x1, p.2), δ)`:
  let r : ℝ := min (δ / 4) (min (π * (N : ℝ)) ((P.hi - P.lo) / 2))
  have hr_pos : 0 < r := lt_min (by positivity) (lt_min (by positivity) (by linarith))
  have hr_d : r ≤ δ / 4 := min_le_left _ _
  have hr_x : r ≤ π * (N : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have hr_y : r ≤ (P.hi - P.lo) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hx_box : ∃ ax bx : ℝ, ax < bx ∧ Ioo ax bx ⊆ Ioc 0 (2 * π * (N : ℝ)) ∧ ∀ x ∈ Ioo ax bx, |x - x1| < δ / 2 := by
    by_cases hx : x1 ≤ π * (N : ℝ)
    · refine ⟨x1, x1 + r, by linarith, fun x hx' => ⟨by linarith [hx1_mem.1, hx'.1],
        by linarith [hx'.2]⟩, fun x hx' => ?_⟩
      rw [abs_lt]; constructor <;> linarith [hx'.1, hx'.2]
    · refine ⟨x1 - r, x1, by linarith, fun x hx' => ⟨by linarith [hx'.1],
        by linarith [hx1_mem.2, hx'.2]⟩, fun x hx' => ?_⟩
      rw [abs_lt]; constructor <;> linarith [hx'.1, hx'.2]
  have hy_box : ∃ ay by_ : ℝ, ay < by_ ∧ Ioo ay by_ ⊆ P.E ∧ ∀ y ∈ Ioo ay by_, |y - p.2| < δ / 2 := by
    rw [profile_E_eq_union hP] at hp ⊢
    rcases hp with hneg | hpos
    · by_cases hy : p.2 ≤ (-P.hi + -P.lo) / 2
      · refine ⟨p.2, p.2 + r, by linarith, fun y hy' => Or.inl ⟨by linarith [hneg.1, hy'.1],
          by linarith [hy'.2]⟩, fun y hy' => ?_⟩
        rw [abs_lt]; constructor <;> linarith [hy'.1, hy'.2]
      · refine ⟨p.2 - r, p.2, by linarith, fun y hy' => Or.inl ⟨by linarith [hy'.1],
          by linarith [hneg.2, hy'.2]⟩, fun y hy' => ?_⟩
        rw [abs_lt]; constructor <;> linarith [hy'.1, hy'.2]
    · by_cases hy : p.2 ≤ (P.lo + P.hi) / 2
      · refine ⟨p.2, p.2 + r, by linarith, fun y hy' => Or.inr ⟨by linarith [hpos.1, hy'.1],
          by linarith [hy'.2]⟩, fun y hy' => ?_⟩
        rw [abs_lt]; constructor <;> linarith [hy'.1, hy'.2]
      · refine ⟨p.2 - r, p.2, by linarith, fun y hy' => Or.inr ⟨by linarith [hy'.1],
          by linarith [hpos.2, hy'.2]⟩, fun y hy' => ?_⟩
        rw [abs_lt]; constructor <;> linarith [hy'.1, hy'.2]
  obtain ⟨ax, bx, hax, hx_sub, hx_d⟩ := hx_box
  obtain ⟨ay, by_, hay, hy_sub, hy_d⟩ := hy_box
  have hbox_sub : Ioo ax bx ×ˢ Ioo ay by_ ⊆ {q : ℝ × ℝ | g q ^ 2 ≠ 0} := fun q hq => by
    have hdist : dist q (x1, p.2) < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨(hx_d q.1 hq.1).trans (by linarith), (hy_d q.2 hq.2).trans (by linarith)⟩
    have hgq : g q ≠ 0 := hball ⟨hdist, ⟨trivial, hy_sub hq.2⟩⟩
    exact pow_ne_zero 2 hgq
  have hzero_m : cylMeasure (N : ℝ) P (Ioo ax bx ×ˢ Ioo ay by_) = 0 :=
    measure_mono_null hbox_sub (by rw [Filter.EventuallyEq, ae_iff] at hae0; simpa using hae0)
  have hpos_m : 0 < cylMeasure (N : ℝ) P (Ioo ax bx ×ˢ Ioo ay by_) := by
    rw [hμ, Measure.restrict_apply (measurableSet_Ioo.prod measurableSet_Ioo),
      Set.inter_eq_left.2 (Set.prod_mono hx_sub hy_sub), Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (sub_pos.2 hax)).ne' (ENNReal.ofReal_pos.2 (sub_pos.2 hay)).ne'
  exact hpos_m.ne' hzero_m

/-- Uniform pointwise bound on `dxT ϱ (some d) 1 P Z q` at fixed `d ≥ max (4 * (P.hi + 1)) 12`,
for `PerX N` `C²`-small `Z` and `PerX N` `C¹` `q` with `C¹` bound `Mq`. -/
private lemma dxT_cut_pt_bound_scale1 (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {d : ℝ} (hd : max (4 * (P.hi + 1)) 12 ≤ d) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      ∀ {N : ℝ}, 0 < N → ∀ {Z q : ℝ × ℝ → ℝ} {δ Mq : ℝ},
        PerX N Z → 0 ≤ δ → δ ≤ ε → CmLe P 2 Z δ →
        PerX N q → ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E) → 0 ≤ Mq →
        (∀ i ≤ 1, ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, ‖iteratedFDerivWithin ℝ i q (univ ×ˢ P.E) p‖ ≤ Mq) →
        ∀ p : ℝ × ℝ, p.2 ∈ P.E → |dxT ϱ (some d) 1 P Z q p| ≤ C * Mq := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hhi_pos : 0 < P.hi := hlo.trans hlt
  have hd_hi : 4 * (P.hi + 1) ≤ d := (le_max_left _ _).trans hd
  have hd_pos : 0 < d := by linarith
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := measurableSet_symE hlo
  obtain ⟨C_ext2, hC2_pos, hExt2⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt 2
  obtain ⟨C_ext1, hC1_pos, hExt1⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt 1
  obtain ⟨ε_d, hε_d, hDiff⟩ := dxT_some_continuousOn_and_diff ϱ hP
  have hbox_int : Integrable (boxInvFn d (2 * P.hi)) volume := integrable_boxInv d (2 * P.hi)
  let I_box : ℝ := ∫ z, boxInvFn d (2 * P.hi) z
  have hIbox_nn : 0 ≤ I_box := integral_nonneg fun z => boxInvFn_nonneg d (2 * P.hi) z
  let C_out : ℝ := 4 * (2 * π)⁻¹ * C_ext1 * I_box + 1
  refine ⟨C_out, min (4 * C_ext2)⁻¹ ε_d, by dsimp only [C_out]; positivity, by positivity, ?_⟩
  intro N hN Z q δ Mq _hZ_per hδ0 hδε hZ_cm hq_per hq_cd1 hMq0 hq_bd p hp
  have hδ_e2 : δ ≤ (4 * C_ext2)⁻¹ := hδε.trans (min_le_left _ _)
  have hδ_ed : δ ≤ ε_d := hδε.trans (min_le_right _ _)
  have hdiff_at : DifferentiableAt ℝ (fun x => Tcut ϱ d 1 P Z q (x, p.2)) p.1 :=
    (hDiff hN hd_hi hδ0 hδ_ed hZ_cm hq_per hq_cd1).2 p hp
  -- Extend `Z` (`C²`) and `q` (`C¹`) globally on `ℝ²` via `StripExt.stripExtOp`:
  let Ze : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hlo hlt 2 Z
  have hZe_res := hExt2 Z δ hδ0 (by rw [← hE]; exact hZ_cm.1) (by rw [← hE]; exact hZ_cm.2)
  have hZe_bd : ∀ i ≤ 2, ∀ w : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze w‖ ≤ 1 / 4 := fun i hi w => by
    calc ‖iteratedFDeriv ℝ i Ze w‖ ≤ C_ext2 * δ := hZe_res.2 i hi w
      _ ≤ C_ext2 * (4 * C_ext2)⁻¹ := by gcongr
      _ = 1 / 4 := by field_simp [hC2_pos.ne']
  have hZe_eq : ∀ w ∈ (univ : Set ℝ) ×ˢ P.E, Ze w = Z w := fun w hw =>
    StripExt.stripExtOp_eq_of_mem hlo hlt 2 Z (by rw [← hE]; exact hw.2)
  let qe : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hlo hlt 1 q
  have hqe_res := hExt1 q Mq hMq0 (by rw [← hE]; exact hq_cd1) (by rw [← hE]; exact hq_bd)
  have hqe_eq : ∀ w ∈ (univ : Set ℝ) ×ˢ P.E, qe w = q w := fun w hw =>
    StripExt.stripExtOp_eq_of_mem hlo hlt 1 q (by rw [← hE]; exact hw.2)
  have hZe_lip : ∀ p₁ p₂ : ℝ × ℝ, |Ze p₁ - Ze p₂| ≤ (1 / 4) * ‖p₁ - p₂‖ := fun p₁ p₂ => by
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := Ze) (f' := fderiv ℝ Ze)
      (s := univ) (C := 1 / 4) (x := p₂) (y := p₁)
      (fun w _ => (hZe_res.1.differentiable (by simp) w).hasFDerivAt.hasFDerivWithinAt)
      (fun w _ => by rw [← norm_iteratedFDeriv_one]; exact hZe_bd 1 (by omega) w)
      convex_univ trivial trivial
    simpa [Real.norm_eq_abs] using h
  have hZe_d2_lip : ∀ p₁ p₂ : ℝ × ℝ, ‖fderiv ℝ Ze p₁ - fderiv ℝ Ze p₂‖ ≤ (1 / 4) * ‖p₁ - p₂‖ := fun p₁ p₂ =>
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fderiv ℝ Ze) (f' := fderiv ℝ (fderiv ℝ Ze))
      (s := univ) (C := 1 / 4) (x := p₂) (y := p₁)
      (fun w _ => ((hZe_res.1.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) w).hasFDerivAt.hasFDerivWithinAt)
      (fun w _ => by rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hZe_bd 2 le_rfl w)
      convex_univ trivial trivial
  have hqe_lip : ∀ p₁ p₂ : ℝ × ℝ, |qe p₁ - qe p₂| ≤ (C_ext1 * Mq) * ‖p₁ - p₂‖ := fun p₁ p₂ => by
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := qe) (f' := fderiv ℝ qe)
      (s := univ) (C := C_ext1 * Mq) (x := p₂) (y := p₁)
      (fun w _ => (hqe_res.1.differentiable (by simp) w).hasFDerivAt.hasFDerivWithinAt)
      (fun w _ => by rw [← norm_iteratedFDeriv_one]; exact hqe_res.2 1 le_rfl w)
      convex_univ trivial trivial
    simpa [Real.norm_eq_abs] using h
  have hqe_bd0 : ∀ w : ℝ × ℝ, |qe w| ≤ C_ext1 * Mq := fun w => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hqe_res.2 0 (Nat.zero_le 1) w
  set y := p.2
  let μE : Measure (ℝ × ℝ) := volume.prod (volume.restrict P.E)
  let Ed : ℝ × ℝ → ℝ := fun z => boxInvFn d (2 * P.hi) (z.1, y - z.2)
  have hEd_nn : ∀ z, 0 ≤ Ed z := fun z => boxInvFn_nonneg d (2 * P.hi) _
  have hEd_int_all : Integrable Ed volume := by
    have h1 := hbox_int.comp_sub_left (0, y)
    have h2 : Integrable (fun z : ℝ × ℝ => boxInvFn d (2 * P.hi) (-z.1, y - z.2)) volume := by
      simpa [Prod.sub_def, zero_sub] using h1
    have h3 : (fun z : ℝ × ℝ => boxInvFn d (2 * P.hi) (-z.1, y - z.2)) = Ed := by
      funext z; dsimp only [Ed, boxInvFn, Legendre.rad]; simp only [abs_neg, neg_sq]
    rwa [h3] at h2
  have hEd_int : Integrable Ed μE := by
    have hμE : μE = volume.restrict ((univ : Set ℝ) ×ˢ P.E) := by
      dsimp only [μE]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [hμE]; exact hEd_int_all.integrableOn
  have hEd_int_le : (∫ z, Ed z ∂μE) ≤ I_box := by
    have hμE : μE = volume.restrict ((univ : Set ℝ) ×ˢ P.E) := by
      dsimp only [μE]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hshift : (∫ z, Ed z) = I_box := by
      have h1 := integral_sub_left_eq_self (boxInvFn d (2 * P.hi)) volume (0, y)
      have h2 : (fun z : ℝ × ℝ => boxInvFn d (2 * P.hi) ((0, y) - z)) = Ed := by
        funext z; dsimp only [Ed, boxInvFn, Legendre.rad]; simp only [Prod.sub_def, zero_sub, abs_neg, neg_sq]
      rw [h2] at h1; exact h1
    rw [hμE, ← hshift]
    exact setIntegral_le_integral hEd_int_all (Eventually.of_forall hEd_nn)
  have hnorm_le_rad : ∀ (u : ℝ) (z : ℝ × ℝ), ‖(u, y) - (u - z.1, z.2)‖ ≤ Legendre.rad (z.1, y - z.2) := fun u z => by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, show u - (u - z.1) = z.1 by ring, Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp only [Legendre.rad]; refine max_le ?_ ?_
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (y - z.2)])
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1])
  have hh_half : ∀ (u : ℝ) (z : ℝ × ℝ), |Ze (u, y) - Ze (u - z.1, z.2)| ≤ Legendre.rad (z.1, y - z.2) / 2 := fun u z => by
    have h1 := hZe_lip (u, y) (u - z.1, z.2); have h2 := hnorm_le_rad u z; have hr0 : 0 ≤ Legendre.rad (z.1, y - z.2) := Real.sqrt_nonneg _
    linarith
  have hGcut_le : ∀ (u : ℝ) (z : ℝ × ℝ), z.2 ∈ P.E →
      |Gcut ϱ d (z.1, y - z.2 + (Ze (u, y) - Ze (u - z.1, z.2)))| ≤ 2 * (2 * π)⁻¹ * Ed z := fun u z hzE => by
    have hyz : |y - z.2| ≤ 2 * P.hi := (abs_sub y z.2).trans (by linarith [hp.2, hzE.2])
    dsimp only [Gcut, Ed, boxInvFn]
    by_cases hx : |z.1| ≤ d
    · simp only [hx, hyz, and_self, ↓reduceIte]
      have hϱ1 : |ϱ.toFun (z.1 / d)| ≤ 1 := by rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2
      have hϱ2 : |ϱ.toFun ((y - z.2 + (Ze (u, y) - Ze (u - z.1, z.2))) / d)| ≤ 1 := by
        rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2
      have hinv_le : (Legendre.rad (z.1, y - z.2 + (Ze (u, y) - Ze (u - z.1, z.2))))⁻¹ ≤ 2 * (Legendre.rad (z.1, y - z.2))⁻¹ := by
        by_cases hr0 : Legendre.rad (z.1, y - z.2) = 0
        · have hsq0 : z.1 ^ 2 + (y - z.2) ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).1 hr0
          have hz1 : z.1 = 0 := by nlinarith [sq_nonneg (y - z.2)]
          have hz2 : z.2 = y := by nlinarith [sq_nonneg z.1]
          simp [hz1, hz2, Legendre.rad]
        · have hrpos : 0 < Legendre.rad (z.1, y - z.2) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
          simpa [div_eq_mul_inv, mul_comm] using inv_anti₀ (div_pos hrpos two_pos) (rad_add_ge_half (hh_half u z))
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * π),
        abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv, mul_inv_rev, mul_comm _ (2 * π)⁻¹]
      have hinv_nn : 0 ≤ (Legendre.rad (z.1, y - z.2 + (Ze (u, y) - Ze (u - z.1, z.2))))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
      calc |ϱ.toFun (z.1 / d)| * |ϱ.toFun ((y - z.2 + (Ze (u, y) - Ze (u - z.1, z.2))) / d)| *
            ((2 * π)⁻¹ * (Legendre.rad (z.1, y - z.2 + (Ze (u, y) - Ze (u - z.1, z.2))))⁻¹)
          ≤ 1 * 1 * ((2 * π)⁻¹ * (2 * (Legendre.rad (z.1, y - z.2))⁻¹)) :=
            mul_le_mul (mul_le_mul hϱ1 hϱ2 (abs_nonneg _) zero_le_one)
              (mul_le_mul_of_nonneg_left hinv_le (by positivity))
              (mul_nonneg (by positivity) hinv_nn) (by norm_num)
        _ = 2 * (2 * π)⁻¹ * (Legendre.rad (z.1, y - z.2))⁻¹ := by ring
    · have hnot : ¬ (|z.1| ≤ d ∧ |y - z.2| ≤ 2 * P.hi) := fun h => hx h.1
      simp only [hnot, ↓reduceIte, mul_zero]
      obtain ⟨r0, hr0, hsupp⟩ := ϱ.support
      have h0 : ϱ.toFun (z.1 / d) = 0 := hsupp _ (le_of_lt (by
        rw [abs_div, abs_of_pos hd_pos]; exact lt_of_lt_of_le hr0 ((one_le_div hd_pos).2 (le_of_not_ge hx))))
      simp [h0]
  let Gf : ℝ → ℝ × ℝ → ℝ := fun u z =>
    Gcut ϱ d (z.1, y - z.2 + (Ze (u, y) - Ze (u - z.1, z.2))) * qe (u - z.1, z.2)
  have hGf_int : ∀ u : ℝ, Integrable (Gf u) μE := fun u => by
    have hmeas : AEStronglyMeasurable (Gf u) μE := by
      have hG_meas : Measurable (Gcut ϱ d) := by
        unfold Gcut
        exact ((ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const d)).mul
          (ϱ.smooth.continuous.measurable.comp (measurable_snd.div_const d))).div
          (measurable_const.mul ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt.measurable)
      have hc : Continuous (fun z : ℝ × ℝ => (z.1, y - z.2 + (Ze (u, y) - Ze (u - z.1, z.2)))) :=
        continuous_fst.prodMk ((continuous_const.sub continuous_snd).add (continuous_const.sub
          (hZe_res.1.continuous.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd))))
      exact ((hG_meas.comp hc.measurable).mul
        (hqe_res.1.continuous.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)).measurable).aestronglyMeasurable
    refine (hEd_int.const_mul (2 * (2 * π)⁻¹ * (C_ext1 * Mq))).mono' hmeas ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with z hzE
    dsimp only [Gf]; rw [Real.norm_eq_abs, abs_mul]
    calc |Gcut ϱ d _| * |qe _|
        ≤ (2 * (2 * π)⁻¹ * Ed z) * (C_ext1 * Mq) :=
          mul_le_mul (hGcut_le u z hzE) (hqe_bd0 _) (abs_nonneg _) (mul_nonneg (by positivity) (hEd_nn z))
      _ = 2 * (2 * π)⁻¹ * (C_ext1 * Mq) * Ed z := by ring
  have hT1_eq : ∀ u : ℝ, Tcut ϱ d 1 P Z q (u, y) = ∫ z, Gf u z ∂μE := fun u => by
    rw [integral_prod _ (hGf_int u)]; dsimp only [Tcut]; simp_rw [div_one]
    have hsub := integral_sub_left_eq_self
      (fun x' => ∫ y' in P.E, Gcut ϱ d (x', y - y' + (Ze (u, y) - Ze (u - x', y'))) * qe (u - x', y')) volume u
    rw [← hsub]; congr 1; funext x'
    refine setIntegral_congr_ae hE_meas (Eventually.of_forall fun y' hy' => ?_)
    rw [sub_sub_cancel, hZe_eq (u, y) ⟨trivial, hp⟩, hZe_eq (x', y') ⟨trivial, hy'⟩, hqe_eq (x', y') ⟨trivial, hy'⟩,
      add_sub_assoc]
  -- Lipschitz bound `|Tcut(u₁, y) - Tcut(u₂, y)| ≤ C_out * Mq * |u₁ - u₂|`:
  have hlip : ∀ u₁ u₂ : ℝ, |Tcut ϱ d 1 P Z q (u₁, y) - Tcut ϱ d 1 P Z q (u₂, y)| ≤ (C_out * Mq) * |u₁ - u₂| := by
    intro u₁ u₂
    rw [hT1_eq u₁, hT1_eq u₂, ← integral_sub (hGf_int u₁) (hGf_int u₂)]
    have hh_diff : ∀ z : ℝ × ℝ,
        |(Ze (u₁, y) - Ze (u₁ - z.1, z.2)) - (Ze (u₂, y) - Ze (u₂ - z.1, z.2))| ≤
          (1 / 4) * Legendre.rad (z.1, y - z.2) * |u₁ - u₂| := fun z => by
      let φ : ℝ → ℝ := fun u => Ze (u, y) - Ze (u - z.1, z.2)
      let φ' : ℝ → ℝ := fun u => fderiv ℝ Ze (u, y) (1, 0) - fderiv ℝ Ze (u - z.1, z.2) (1, 0)
      have hφ_hd : ∀ u : ℝ, HasDerivAt φ (φ' u) u := fun u => by
        have ha : HasDerivAt (fun t : ℝ => Ze (t, y)) (fderiv ℝ Ze (u, y) (1, 0)) u := by
          have h0 := (hZe_res.1.differentiable (by simp) (u, y)).hasFDerivAt.comp_hasDerivAt u
            ((hasDerivAt_id u).prodMk (hasDerivAt_const u y))
          exact h0
        have hb : HasDerivAt (fun t : ℝ => Ze (t - z.1, z.2)) (fderiv ℝ Ze (u - z.1, z.2) (1, 0)) u := by
          have h0 := (hZe_res.1.differentiable (by simp) (u - z.1, z.2)).hasFDerivAt.comp_hasDerivAt u
            (((hasDerivAt_id u).sub_const z.1).prodMk (hasDerivAt_const u z.2))
          exact h0
        exact ha.sub hb
      have hφ'_bd : ∀ u : ℝ, ‖φ' u‖ ≤ (1 / 4) * Legendre.rad (z.1, y - z.2) := fun u => by
        rw [Real.norm_eq_abs]
        calc |φ' u| = ‖(fderiv ℝ Ze (u, y) - fderiv ℝ Ze (u - z.1, z.2)) (1, 0)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ Ze (u, y) - fderiv ℝ Ze (u - z.1, z.2)‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ Ze (u, y) - fderiv ℝ Ze (u - z.1, z.2)‖ := by simp [Prod.norm_def]
          _ ≤ (1 / 4) * ‖(u, y) - (u - z.1, z.2)‖ := hZe_d2_lip _ _
          _ ≤ (1 / 4) * Legendre.rad (z.1, y - z.2) := by gcongr; exact hnorm_le_rad u z
      simpa [φ, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := φ) (f' := φ') (s := univ) (C := (1 / 4) * Legendre.rad (z.1, y - z.2)) (x := u₂) (y := u₁)
        (fun u _ => (hφ_hd u).hasDerivWithinAt) (fun u _ => hφ'_bd u) convex_univ trivial trivial
    let C_lip : ℝ := 4 * (2 * π)⁻¹ * (C_ext1 * Mq)
    have hpt : ∀ᵐ z ∂μE, ‖Gf u₁ z - Gf u₂ z‖ ≤ (C_lip * |u₁ - u₂|) * Ed z := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with z hzE
      rw [Real.norm_eq_abs]
      have hsplit : Gf u₁ z - Gf u₂ z =
          Gcut ϱ d (z.1, y - z.2 + (Ze (u₁, y) - Ze (u₁ - z.1, z.2))) * (qe (u₁ - z.1, z.2) - qe (u₂ - z.1, z.2)) +
          (Gcut ϱ d (z.1, y - z.2 + (Ze (u₁, y) - Ze (u₁ - z.1, z.2))) -
            Gcut ϱ d (z.1, y - z.2 + (Ze (u₂, y) - Ze (u₂ - z.1, z.2)))) * qe (u₂ - z.1, z.2) := by
        dsimp only [Gf]; ring
      rw [hsplit]
      have hT1 : |Gcut ϱ d (z.1, y - z.2 + (Ze (u₁, y) - Ze (u₁ - z.1, z.2))) *
            (qe (u₁ - z.1, z.2) - qe (u₂ - z.1, z.2))| ≤ 2 * (2 * π)⁻¹ * (C_ext1 * Mq) * |u₁ - u₂| * Ed z := by
        rw [abs_mul]
        have hq_d : |qe (u₁ - z.1, z.2) - qe (u₂ - z.1, z.2)| ≤ (C_ext1 * Mq) * |u₁ - u₂| := by
          have h := hqe_lip (u₁ - z.1, z.2) (u₂ - z.1, z.2)
          have hn : ‖(u₁ - z.1, z.2) - (u₂ - z.1, z.2)‖ = |u₁ - u₂| := by
            rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, max_eq_left (norm_nonneg _),
              show u₁ - z.1 - (u₂ - z.1) = u₁ - u₂ by ring, Real.norm_eq_abs]
          rwa [hn] at h
        calc |Gcut ϱ d _| * |qe _ - qe _|
            ≤ (2 * (2 * π)⁻¹ * Ed z) * ((C_ext1 * Mq) * |u₁ - u₂|) :=
              mul_le_mul (hGcut_le u₁ z hzE) hq_d (abs_nonneg _) (mul_nonneg (by positivity) (hEd_nn z))
          _ = 2 * (2 * π)⁻¹ * (C_ext1 * Mq) * |u₁ - u₂| * Ed z := by ring
      have hT2 : |(Gcut ϱ d (z.1, y - z.2 + (Ze (u₁, y) - Ze (u₁ - z.1, z.2))) -
            Gcut ϱ d (z.1, y - z.2 + (Ze (u₂, y) - Ze (u₂ - z.1, z.2)))) * qe (u₂ - z.1, z.2)| ≤
          2 * (2 * π)⁻¹ * (C_ext1 * Mq) * |u₁ - u₂| * Ed z := by
        rw [abs_mul]
        have hGdiff : |Gcut ϱ d (z.1, y - z.2 + (Ze (u₁, y) - Ze (u₁ - z.1, z.2))) -
              Gcut ϱ d (z.1, y - z.2 + (Ze (u₂, y) - Ze (u₂ - z.1, z.2)))| ≤ (2 * π)⁻¹ * |u₁ - u₂| * Ed z := by
          have hyz : |y - z.2| ≤ 2 * P.hi := (abs_sub y z.2).trans (by linarith [hp.2, hzE.2])
          dsimp only [Ed, boxInvFn]
          by_cases hx : |z.1| ≤ d
          · simp only [hx, hyz, and_self, ↓reduceIte]
            have hv_bd : ∀ u : ℝ, |y - z.2 + (Ze (u, y) - Ze (u - z.1, z.2))| ≤ 2 * P.hi + 1 / 2 := fun u => by
              have hza : |Ze (u, y)| ≤ 1 / 4 := by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hZe_bd 0 (Nat.zero_le 2) _
              have hzb : |Ze (u - z.1, z.2)| ≤ 1 / 4 := by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hZe_bd 0 (Nat.zero_le 2) _
              have := abs_add_le (y - z.2) (Ze (u, y) - Ze (u - z.1, z.2))
              have := abs_sub (Ze (u, y)) (Ze (u - z.1, z.2)); linarith
            have hϱ_1 : ϱ.toFun ((y - z.2 + (Ze (u₁, y) - Ze (u₁ - z.1, z.2))) / d) = 1 :=
              ϱ.one _ (by rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]; linarith [hv_bd u₁])
            have hϱ_2 : ϱ.toFun ((y - z.2 + (Ze (u₂, y) - Ze (u₂ - z.1, z.2))) / d) = 1 :=
              ϱ.one _ (by rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]; linarith [hv_bd u₂])
            have hG1 : Gcut ϱ d (z.1, y - z.2 + (Ze (u₁, y) - Ze (u₁ - z.1, z.2))) =
                ϱ.toFun (z.1 / d) / (2 * π * Legendre.rad (z.1, y - z.2 + (Ze (u₁, y) - Ze (u₁ - z.1, z.2)))) := by
              unfold Gcut Legendre.rad; rw [hϱ_1, mul_one]
            have hG2 : Gcut ϱ d (z.1, y - z.2 + (Ze (u₂, y) - Ze (u₂ - z.1, z.2))) =
                ϱ.toFun (z.1 / d) / (2 * π * Legendre.rad (z.1, y - z.2 + (Ze (u₂, y) - Ze (u₂ - z.1, z.2)))) := by
              unfold Gcut Legendre.rad; rw [hϱ_2, mul_one]
            rw [hG1, hG2]
            have hfac : ϱ.toFun (z.1 / d) / (2 * π * Legendre.rad (z.1, y - z.2 + (Ze (u₁, y) - Ze (u₁ - z.1, z.2)))) -
                ϱ.toFun (z.1 / d) / (2 * π * Legendre.rad (z.1, y - z.2 + (Ze (u₂, y) - Ze (u₂ - z.1, z.2)))) =
                (2 * π)⁻¹ * ϱ.toFun (z.1 / d) *
                  ((Legendre.rad (z.1, y - z.2 + (Ze (u₁, y) - Ze (u₁ - z.1, z.2))))⁻¹ -
                   (Legendre.rad (z.1, y - z.2 + (Ze (u₂, y) - Ze (u₂ - z.1, z.2))))⁻¹) := by ring
            rw [hfac, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (2 * π)⁻¹)]
            have hϱx : |ϱ.toFun (z.1 / d)| ≤ 1 := by rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2
            have hinv_d : |(Legendre.rad (z.1, y - z.2 + (Ze (u₁, y) - Ze (u₁ - z.1, z.2))))⁻¹ -
                (Legendre.rad (z.1, y - z.2 + (Ze (u₂, y) - Ze (u₂ - z.1, z.2))))⁻¹| ≤ |u₁ - u₂| * (Legendre.rad (z.1, y - z.2))⁻¹ := by
              have h1 := invRad_sub_le_of_half (hh_half u₁ z) (hh_half u₂ z)
              have h2 := hh_diff z
              calc _ ≤ 4 * (Legendre.rad (z.1, y - z.2))⁻¹ ^ 2 * ((1 / 4) * Legendre.rad (z.1, y - z.2) * |u₁ - u₂|) :=
                    h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
                _ = |u₁ - u₂| * ((Legendre.rad (z.1, y - z.2))⁻¹ * ((Legendre.rad (z.1, y - z.2))⁻¹ * Legendre.rad (z.1, y - z.2))) := by ring
                _ ≤ |u₁ - u₂| * ((Legendre.rad (z.1, y - z.2))⁻¹ * 1) := by
                    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))) (abs_nonneg _)
                    by_cases hr0 : Legendre.rad (z.1, y - z.2) = 0
                    · simp [hr0]
                    · rw [inv_mul_cancel₀ hr0]
                _ = |u₁ - u₂| * (Legendre.rad (z.1, y - z.2))⁻¹ := by ring
            calc (2 * π)⁻¹ * |ϱ.toFun (z.1 / d)| * |(Legendre.rad _)⁻¹ - (Legendre.rad _)⁻¹|
                ≤ (2 * π)⁻¹ * 1 * (|u₁ - u₂| * (Legendre.rad (z.1, y - z.2))⁻¹) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hϱx (by positivity)) hinv_d (abs_nonneg _) (by positivity)
              _ = (2 * π)⁻¹ * |u₁ - u₂| * (Legendre.rad (z.1, y - z.2))⁻¹ := by ring
          · have hnot : ¬ (|z.1| ≤ d ∧ |y - z.2| ≤ 2 * P.hi) := fun h => hx h.1
            simp only [hnot, ↓reduceIte, mul_zero]
            obtain ⟨r0, hr0, hsupp⟩ := ϱ.support
            have h0 : ϱ.toFun (z.1 / d) = 0 := hsupp _ (le_of_lt (by
              rw [abs_div, abs_of_pos hd_pos]; exact lt_of_lt_of_le hr0 ((one_le_div hd_pos).2 (le_of_not_ge hx))))
            simp [Gcut, h0]
        calc |Gcut ϱ d _ - Gcut ϱ d _| * |qe _|
            ≤ ((2 * π)⁻¹ * |u₁ - u₂| * Ed z) * (C_ext1 * Mq) :=
              mul_le_mul hGdiff (hqe_bd0 _) (abs_nonneg _) (mul_nonneg (by positivity) (hEd_nn z))
          _ ≤ 2 * (2 * π)⁻¹ * (C_ext1 * Mq) * |u₁ - u₂| * Ed z := by
              have hnn : 0 ≤ (2 * π)⁻¹ * (C_ext1 * Mq) * |u₁ - u₂| * Ed z :=
                mul_nonneg (by positivity) (hEd_nn z)
              linarith
      calc |Gcut ϱ d _ * (qe _ - qe _) + (Gcut ϱ d _ - Gcut ϱ d _) * qe _|
          ≤ |Gcut ϱ d _ * (qe _ - qe _)| + |(Gcut ϱ d _ - Gcut ϱ d _) * qe _| := abs_add_le _ _
        _ ≤ 2 * (2 * π)⁻¹ * (C_ext1 * Mq) * |u₁ - u₂| * Ed z +
            2 * (2 * π)⁻¹ * (C_ext1 * Mq) * |u₁ - u₂| * Ed z := add_le_add hT1 hT2
        _ = (C_lip * |u₁ - u₂|) * Ed z := by dsimp only [C_lip]; ring
    have hnorm := norm_integral_le_of_norm_le (hEd_int.const_mul (C_lip * |u₁ - u₂|)) hpt
    rw [Real.norm_eq_abs, integral_const_mul] at hnorm
    calc |∫ z, (Gf u₁ z - Gf u₂ z) ∂μE|
        ≤ (C_lip * |u₁ - u₂|) * ∫ z, Ed z ∂μE := hnorm
      _ ≤ (C_lip * |u₁ - u₂|) * I_box := mul_le_mul_of_nonneg_left hEd_int_le (by dsimp only [C_lip]; positivity)
      _ = (4 * (2 * π)⁻¹ * C_ext1 * I_box) * Mq * |u₁ - u₂| := by dsimp only [C_lip]; ring
      _ ≤ (C_out * Mq) * |u₁ - u₂| := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hMq0) (abs_nonneg _)
          dsimp only [C_out]; linarith
  -- Convert the Lipschitz bound into `|deriv (fun x => Tcut ϱ d 1 P Z q (x, y)) p.1| ≤ C_out * Mq`:
  change |deriv (fun x => Tcut ϱ d 1 P Z q (x, y)) p.1| ≤ C_out * Mq
  have hlim := (hasDerivAt_iff_tendsto_slope.1 hdiff_at.hasDerivAt).norm
  have hle_ev : ∀ᶠ x in 𝓝[≠] p.1, ‖slope (fun u => Tcut ϱ d 1 P Z q (u, y)) p.1 x‖ ≤ C_out * Mq := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hne : x - p.1 ≠ 0 := sub_ne_zero.2 hx
    rw [slope_def_field, Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.2 hne)]
    exact hlip x p.1
  simpa [Real.norm_eq_abs] using le_of_tendsto hlim hle_ev

/-- Uniform pointwise bound on `lam * dxT ϱ k lam P Z q` for ANY `σ > 0`, `lam ∈ [σ/2, 2σ]`,
and both `k = some d` (`d ≥ d₀`) and `k = none`, whenever `CmLe P 4 Z δ` (`δ ≤ ε`) and `HmLe 3 q B`. -/
lemma dxT_pt_bound_anyLam (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C ε d₀ : ℝ, 0 < C ∧ 0 < ε ∧ max (4 * (P.hi + 1)) 12 ≤ d₀ ∧
      ∀ {N : ℕ} {k : Option ℝ} {lam : ℝ} {Z Zs q : ℝ × ℝ → ℝ} {δ B : ℝ},
        1 ≤ N → KindOK d₀ k → (σ / 2 ≤ lam ∧ lam ≤ 2 * σ) →
        (∀ p : ℝ × ℝ, p.2 ∈ P.E → Z p = Zs p) →
        PerX (N : ℝ) Zs → 0 ≤ δ → δ ≤ ε → CmLe P 4 Zs δ →
        PerX (N : ℝ) q → ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E) →
        0 ≤ B → HmLe (N : ℝ) P 3 q B →
        ∀ p : ℝ × ℝ, p.2 ∈ P.E → |lam * dxT ϱ k lam P Z q p| ≤ C * B := by
  have hPσ := scaleProfile_isStrip hP hσ
  have hloσ := hPσ.lo_pos
  have hltσ := hPσ.lo_lt_hi
  obtain ⟨C_t, ε_t, d₁, hCt_pos, hεt_pos, hd₁_ge, hTail⟩ := dxT_cut_vs_full_hmLe ϱ hPσ 2
  have hd₁_pos : 0 < d₁ := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hd₁_ge)
  obtain ⟨C_cut, ε_cut, hCcut_pos, hεcut_pos, hCut⟩ := dxT_cut_pt_bound_scale1 ϱ hPσ hd₁_ge
  obtain ⟨ε_c, hεc_pos, hCont⟩ := dxT_continuousOn_anyLam ϱ hPσ one_pos
  obtain ⟨ε_td, hεtd_pos, hTend1⟩ := dxT_tendsto_scale1 ϱ hP
  obtain ⟨C_scP, hCscP_pos, hScP⟩ := cmLe_scaleX hP 2
  obtain ⟨C_sob0, hCsob0_pos, hSob0⟩ := cyl_sobolev_Ck_embedding hloσ hltσ 0
  obtain ⟨C_sob1, hCsob1_pos, hSob1⟩ := cyl_sobolev_Ck_embedding hloσ hltσ 1
  obtain ⟨C_sc2, hCsc2_pos, hSc2⟩ := cmLe_scaleX hPσ 2
  obtain ⟨C_sc1, hCsc1_pos, hSc1⟩ := cmLe_scaleX hPσ 1
  let Kz : ℝ := σ * (max 1 σ⁻¹) ^ 4
  have hKz_pos : 0 < Kz := by dsimp only [Kz]; positivity
  let Ksc2 : ℝ := C_sc2 * (2 : ℝ) ^ 2
  have hKsc2_pos : 0 < Ksc2 := by dsimp only [Ksc2]; positivity
  let Ksc1 : ℝ := C_sc1 * (2 : ℝ) ^ 1
  have hKsc1_pos : 0 < Ksc1 := by dsimp only [Ksc1]; positivity
  let KscP : ℝ := C_scP * (max 1 (2 * σ)) ^ 2
  have hKscP_pos : 0 < KscP := by dsimp only [KscP]; positivity
  let Kq3 : ℝ := √σ * (max 1 σ⁻¹) ^ 3
  have hKq3_pos : 0 < Kq3 := by dsimp only [Kq3]; positivity
  let ε_out : ℝ := min (min (min ε_t ε_c) (ε_cut / Ksc2) / Kz) (ε_td / KscP)
  let d₀ : ℝ := max (max (4 * (P.hi + 1)) 12) (d₁ / σ)
  let C_out : ℝ := C_cut * (Ksc1 * C_sob1 * Kq3) + 2 * C_sob0 * (C_t * √σ / d₁)
  refine ⟨C_out, ε_out, d₀, by dsimp only [C_out]; positivity, by dsimp only [ε_out]; positivity, le_max_left _ _, ?_⟩
  intro N k lam Z Zs q δ B hN hk ⟨hlam_lo, hlam_hi⟩ hZ_eq hZs_per hδ0 hδε hZs_cm hq_per hq_cd1 hB0 hq_hm p hp
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hlam_pos : 0 < lam := by linarith
  have hlam'_rng : (1 / 2 : ℝ) ≤ lam / σ ∧ lam / σ ≤ 2 :=
    ⟨(le_div_iff₀ hσ).2 (by linarith), (div_le_iff₀ hσ).2 (by linarith)⟩
  have hlam'_pos : 0 < lam / σ := by linarith [hlam'_rng.1]
  have hkσ : KindOK d₁ (scaleKind σ k) := scaleKind_ok hσ (by
    cases k with | none => trivial | some d => exact (le_max_right _ _).trans hk)
  -- Replace `Z` with `Zs` on `P.E` and rescale vertically by `σ`:
  have hcongr : dxT ϱ k lam P Z q p = dxT ϱ k lam P Zs q p :=
    dxT_congr_Z ϱ k lam P hZ_eq hp
  have htend_p : k = none → ∃ L : ℝ,
      Tendsto (fun d : ℝ => deriv (fun x => Tcut ϱ d lam P Zs q (x, p.2)) p.1) atTop (𝓝 L) := fun _ => by
    let Zsc : ℝ × ℝ → ℝ := fun w => Zs (lam * w.1, w.2)
    let qsc : ℝ × ℝ → ℝ := fun w => q (lam * w.1, w.2)
    have hZsc_per : PerX ((N : ℝ) / lam) Zsc := fun w => by
      dsimp only [Zsc]; rw [show lam * (w.1 + 2 * π * ((N : ℝ) / lam)) = lam * w.1 + 2 * π * (N : ℝ) by field_simp]
      exact hZs_per (lam * w.1, w.2)
    have hqsc_per : PerX ((N : ℝ) / lam) qsc := fun w => by
      dsimp only [qsc]; rw [show lam * (w.1 + 2 * π * ((N : ℝ) / lam)) = lam * w.1 + 2 * π * (N : ℝ) by field_simp]
      exact hq_per (lam * w.1, w.2)
    have hqsc_cd1 : ContDiffOn ℝ (1 : ℕ) qsc (univ ×ˢ P.E) := by
      let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (lam • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
      exact hq_cd1.comp L.contDiff.contDiffOn fun w hw => ⟨trivial, hw.2⟩
    have hZsc_cm2 : CmLe P 2 Zsc (KscP * δ) :=
      cmLe_mono (hScP hlam_pos hδ0 (cmLe_of_le (by omega) hZs_cm)) (by
        have hp2 : (max 1 lam) ^ 2 ≤ (max 1 (2 * σ)) ^ 2 :=
          pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) (max_le_max_left 1 hlam_hi) 2
        dsimp only [KscP]; gcongr)
    have hδ_td : KscP * δ ≤ ε_td := by
      have h1 : δ ≤ ε_td / KscP := hδε.trans (min_le_right _ _)
      rw [mul_comm]; exact (le_div_iff₀ hKscP_pos).1 h1
    have hL1 := (hTend1 (div_pos hNpos hlam_pos) hZsc_per (by positivity) hδ_td hZsc_cm2 hqsc_per hqsc_cd1).1 (p.1 / lam, p.2) hp
    refine ⟨dxT ϱ none 1 P Zsc qsc (p.1 / lam, p.2) / lam, ?_⟩
    refine (hL1.div_const lam).congr fun d => ?_
    have h1 := dxT_scaleX_cut ϱ d hlam_pos P Zs q p
    dsimp only [dxT] at h1
    change dxT ϱ (some d) 1 P Zsc qsc (p.1 / lam, p.2) / lam = deriv (fun x => Tcut ϱ d lam P Zs q (x, p.2)) p.1
    rw [div_eq_iff hlam_pos.ne']
    exact (h1.symm.trans (mul_comm _ _))
  have hscY := dxT_scaleY ϱ hσ k hlam_pos P Zs q p htend_p
  rw [hcongr, ← hscY]
  set Zσ := scaleY_Z σ Zs
  set qσ := scaleY σ q
  set lam' := lam / σ
  set pσ : ℝ × ℝ := (p.1, σ * p.2)
  have hpσ : pσ.2 ∈ (scaleProfile P σ).E := by
    change σ * P.lo ≤ |σ * p.2| ∧ |σ * p.2| ≤ σ * P.hi
    rw [abs_mul, abs_of_pos hσ]; exact ⟨mul_le_mul_of_nonneg_left hp.1 hσ.le, mul_le_mul_of_nonneg_left hp.2 hσ.le⟩
  have hZσ_per : PerX (N : ℝ) Zσ := fun w => by dsimp only [Zσ, scaleY_Z]; rw [hZs_per (w.1, w.2 / σ)]
  have hqσ_per : PerX (N : ℝ) qσ := fun w => by dsimp only [qσ, scaleY]; exact hq_per (w.1, w.2 / σ)
  have hZσ_cm4 : CmLe (scaleProfile P σ) 4 Zσ (Kz * δ) := by
    have h1 := cmLe_scaleY hP hσ hδ0 hZs_cm
    have h2 := cmLe_const_mul hPσ σ h1
    rw [abs_of_pos hσ] at h2
    exact cmLe_mono h2 (by dsimp only [Kz]; ring_nf; exact le_rfl)
  have hZσ_cm2 : CmLe (scaleProfile P σ) 2 Zσ (Kz * δ) := cmLe_of_le (by omega) hZσ_cm4
  have hδε_L : δ ≤ min (min ε_t ε_c) (ε_cut / Ksc2) / Kz := hδε.trans (min_le_left _ _)
  have hδσ_t : Kz * δ ≤ ε_t := by
    have h1 : δ ≤ ε_t / Kz := hδε_L.trans (div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hKz_pos.le)
    rw [mul_comm]; exact (le_div_iff₀ hKz_pos).1 h1
  have hδσ_c : Kz * δ ≤ ε_c := by
    have h1 : δ ≤ ε_c / Kz := hδε_L.trans (div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hKz_pos.le)
    rw [mul_comm]; exact (le_div_iff₀ hKz_pos).1 h1
  have hδσ_cut : Ksc2 * (Kz * δ) ≤ ε_cut := by
    have h1 : δ ≤ (ε_cut / Ksc2) / Kz := hδε_L.trans (div_le_div_of_nonneg_right (min_le_right _ _) hKz_pos.le)
    have h2 : Kz * δ ≤ ε_cut / Ksc2 := by rw [mul_comm]; exact (le_div_iff₀ hKz_pos).1 h1
    rw [mul_comm]; exact (le_div_iff₀ hKsc2_pos).1 h2
  have hqσ_cd1 : ContDiffOn ℝ (1 : ℕ) qσ (univ ×ˢ (scaleProfile P σ).E) := by
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (σ⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hcomp : qσ = q ∘ L := funext fun w => by dsimp only [qσ, scaleY, L, Function.comp]; simp [div_eq_inv_mul]
    rw [hcomp]
    exact hq_cd1.comp L.contDiff.contDiffOn fun w hw => ⟨trivial, by
      change P.lo ≤ |σ⁻¹ * w.2| ∧ |σ⁻¹ * w.2| ≤ P.hi
      rw [abs_mul, abs_of_pos (inv_pos.2 hσ), ← div_eq_inv_mul]
      exact ⟨(le_div_iff₀' hσ).2 hw.2.1, (div_le_iff₀' hσ).2 hw.2.2⟩⟩
  have hqσ_hm3 : HmLe (N : ℝ) (scaleProfile P σ) 3 qσ (Kq3 * B) :=
    hmLeJ_scaleY hσ P hB0 hq_hm
  have hqσ_L2 : ∫ w, qσ w ^ 2 ∂(cylMeasure (N : ℝ) (scaleProfile P σ)) ≤ (√σ * B) ^ 2 := by
    have h1 := hmLeJ_scaleY hσ P hB0 (hmLeRaw_mono_order (Nat.zero_le 3) hq_hm)
    have h0 : HmLe (N : ℝ) (scaleProfile P σ) 0 qσ (√σ * B) := by
      change HmLeJ (N : ℝ) (scaleProfile P σ) 0 0 qσ (√σ * B)
      simpa [pow_zero, mul_one] using h1
    exact (L2_sq_of_hmLe0 hPσ hN (by positivity) h0).2
  -- Step 1: Bound `|lam' * dxT (some d₁) lam' Pσ Zσ qσ pσ|` via `dxT_scaleX_cut` + `dxT_cut_pt_bound_scale1`:
  have hcut_bd : |lam' * dxT ϱ (some d₁) lam' (scaleProfile P σ) Zσ qσ pσ| ≤ C_cut * (Ksc1 * C_sob1 * Kq3) * B := by
    rw [dxT_scaleX_cut ϱ d₁ hlam'_pos (scaleProfile P σ) Zσ qσ pσ]
    let Zσs : ℝ × ℝ → ℝ := fun w => Zσ (lam' * w.1, w.2)
    let qσs : ℝ × ℝ → ℝ := fun w => qσ (lam' * w.1, w.2)
    have hZσs_per : PerX ((N : ℝ) / lam') Zσs := fun w => by
      dsimp only [Zσs]; rw [show lam' * (w.1 + 2 * π * ((N : ℝ) / lam')) = lam' * w.1 + 2 * π * (N : ℝ) by field_simp]
      exact hZσ_per (lam' * w.1, w.2)
    have hqσs_per : PerX ((N : ℝ) / lam') qσs := fun w => by
      dsimp only [qσs]; rw [show lam' * (w.1 + 2 * π * ((N : ℝ) / lam')) = lam' * w.1 + 2 * π * (N : ℝ) by field_simp]
      exact hqσ_per (lam' * w.1, w.2)
    have hZσs_cm2 : CmLe (scaleProfile P σ) 2 Zσs (Ksc2 * (Kz * δ)) :=
      cmLe_mono (hSc2 hlam'_pos (mul_nonneg hKz_pos.le hδ0) hZσ_cm2) (by
        have hp2 : (max 1 lam') ^ 2 ≤ (2 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) (max_le (by norm_num) hlam'_rng.2) 2
        dsimp only [Ksc2]; gcongr)
    have hqσ_c1 : CmLe (scaleProfile P σ) 1 qσ (C_sob1 * (Kq3 * B)) := by
      have ⟨hcd, hbd⟩ := hSob1 (N := N) (f := qσ) (A := Kq3 * B) hN (by positivity)
        hqσ_per hqσ_cd1.continuousOn hqσ_hm3
      exact ⟨hcd, hbd⟩
    have hqσs_cm1 : CmLe (scaleProfile P σ) 1 qσs (Ksc1 * (C_sob1 * (Kq3 * B))) :=
      cmLe_mono (hSc1 hlam'_pos (by positivity) hqσ_c1) (by
        have hp1 : (max 1 lam') ^ 1 ≤ (2 : ℝ) ^ 1 :=
          pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) (max_le (by norm_num) hlam'_rng.2) 1
        dsimp only [Ksc1]; gcongr)
    have h1 := hCut (div_pos hNpos hlam'_pos) hZσs_per (by positivity) hδσ_cut hZσs_cm2
      hqσs_per hqσs_cm1.1 (by positivity) hqσs_cm1.2 (pσ.1 / lam', pσ.2) hpσ
    exact h1.trans_eq (by ring)
  -- Step 2: Bound `|lam' * dxT (scaleKind σ k) - lam' * dxT (some d₁)|` via `dxT_cut_vs_full_hmLe` (`m = 2`) + Sobolev `C⁰`:
  have htail_bd : |lam' * dxT ϱ (scaleKind σ k) lam' (scaleProfile P σ) Zσ qσ pσ -
      lam' * dxT ϱ (some d₁) lam' (scaleProfile P σ) Zσ qσ pσ| ≤ 2 * C_sob0 * (C_t * √σ / d₁) * B := by
    have hTcut_per : ∀ (d'' : ℝ) (a : ℝ × ℝ),
        Tcut ϱ d'' lam' (scaleProfile P σ) Zσ qσ (a.1 + 2 * π * (N : ℝ), a.2) =
        Tcut ϱ d'' lam' (scaleProfile P σ) Zσ qσ a := fun d'' a => by
      dsimp only [Tcut]
      have hsh := integral_add_right_eq_self (μ := volume)
        (fun x' => ∫ y' in (scaleProfile P σ).E,
          Gcut ϱ d'' ((a.1 + 2 * π * (N : ℝ) - x') / lam',
            a.2 - y' + Zσ (a.1 + 2 * π * (N : ℝ), a.2) - Zσ (x', y')) * qσ (x', y') / lam')
        (2 * π * (N : ℝ))
      rw [← hsh]; congr 1; funext x'; congr 1; funext y'
      have h1 : a.1 + 2 * π * (N : ℝ) - (x' + 2 * π * (N : ℝ)) = a.1 - x' := by ring
      rw [h1, hZσ_per (a.1, a.2), hZσ_per (x', y'), hqσ_per (x', y')]
    have hdxT_per : ∀ (k' : Option ℝ) (a : ℝ × ℝ),
        dxT ϱ k' lam' (scaleProfile P σ) Zσ qσ (a.1 + 2 * π * (N : ℝ), a.2) =
        dxT ϱ k' lam' (scaleProfile P σ) Zσ qσ a := fun k' a => by
      have hder : ∀ d'' : ℝ,
          deriv (fun x => Tcut ϱ d'' lam' (scaleProfile P σ) Zσ qσ (x, a.2)) (a.1 + 2 * π * (N : ℝ)) =
          deriv (fun x => Tcut ϱ d'' lam' (scaleProfile P σ) Zσ qσ (x, a.2)) a.1 := fun d'' => by
        rw [← deriv_comp_add_const (f := fun x => Tcut ϱ d'' lam' (scaleProfile P σ) Zσ qσ (x, a.2)) (2 * π * (N : ℝ)) a.1]
        congr 1; funext x; exact hTcut_per d'' (x, a.2)
      cases k' with
      | some d'' => exact hder d''
      | none => dsimp only [dxT]; simp_rw [hder]
    have hdiff_d : ∀ {d' : ℝ}, d₁ ≤ d' →
        |lam' * dxT ϱ (some d') lam' (scaleProfile P σ) Zσ qσ pσ -
          lam' * dxT ϱ none lam' (scaleProfile P σ) Zσ qσ pσ| ≤ C_sob0 * (C_t * √σ / d₁) * B := by
      intro d' hd'
      have hres := (hTail hNpos hd' hlam'_rng hZσ_per (by positivity) hδσ_t hZσ_cm4
        hqσ_per hqσ_cd1 (by positivity) hqσ_L2).2
      have hhm2 : HmLe (N : ℝ) (scaleProfile P σ) 2
          (fun a => lam' * dxT ϱ (some d') lam' (scaleProfile P σ) Zσ qσ a -
            lam' * dxT ϱ none lam' (scaleProfile P σ) Zσ qσ a) (C_t * (√σ * B) / d₁) :=
        hmLeRaw_mono_bound (div_nonneg (by positivity) (lt_of_lt_of_le hd₁_pos hd').le)
          (div_le_div_of_nonneg_left (by positivity) hd₁_pos hd') hres
      have hper_d : PerX (N : ℝ) (fun a => lam' * dxT ϱ (some d') lam' (scaleProfile P σ) Zσ qσ a -
          lam' * dxT ϱ none lam' (scaleProfile P σ) Zσ qσ a) := fun a => by
        dsimp only; rw [hdxT_per (some d') a, hdxT_per none a]
      have hlam'_1 : (1 : ℝ) / 2 ≤ lam' ∧ lam' ≤ 2 * 1 := ⟨hlam'_rng.1, by linarith [hlam'_rng.2]⟩
      have hcont_d : ContinuousOn (fun a => lam' * dxT ϱ (some d') lam' (scaleProfile P σ) Zσ qσ a -
          lam' * dxT ϱ none lam' (scaleProfile P σ) Zσ qσ a) (univ ×ˢ (scaleProfile P σ).E) :=
        (continuousOn_const.mul (hCont (k := some d') hN (hd₁_ge.trans hd') hlam'_1 (fun _ _ => rfl) hZσ_per
          (by positivity) hδσ_c hZσ_cm2 hqσ_per hqσ_cd1)).sub
        (continuousOn_const.mul (hCont (k := none) hN trivial hlam'_1 (fun _ _ => rfl) hZσ_per
          (by positivity) hδσ_c hZσ_cm2 hqσ_per hqσ_cd1))
      have hpt := (hSob0 N (fun a => lam' * dxT ϱ (some d') lam' (scaleProfile P σ) Zσ qσ a -
          lam' * dxT ϱ none lam' (scaleProfile P σ) Zσ qσ a) (C_t * (√σ * B) / d₁) hN (by positivity) hper_d hcont_d hhm2).2
        0 le_rfl pσ ⟨trivial, hpσ⟩
      rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at hpt
      exact hpt.trans_eq (by ring)
    cases hk_eq : scaleKind σ k with
    | none =>
      rw [abs_sub_comm]
      exact (hdiff_d le_rfl).trans (by
        have hnn : 0 ≤ C_sob0 * (C_t * √σ / d₁) * B := by positivity
        linarith)
    | some d' =>
      rw [hk_eq] at hkσ
      have h1 := hdiff_d hkσ
      have h2 := hdiff_d le_rfl
      calc |lam' * dxT ϱ (some d') lam' (scaleProfile P σ) Zσ qσ pσ -
              lam' * dxT ϱ (some d₁) lam' (scaleProfile P σ) Zσ qσ pσ|
          = |(lam' * dxT ϱ (some d') lam' (scaleProfile P σ) Zσ qσ pσ -
              lam' * dxT ϱ none lam' (scaleProfile P σ) Zσ qσ pσ) -
             (lam' * dxT ϱ (some d₁) lam' (scaleProfile P σ) Zσ qσ pσ -
              lam' * dxT ϱ none lam' (scaleProfile P σ) Zσ qσ pσ)| := by ring_nf
        _ ≤ |lam' * dxT ϱ (some d') lam' (scaleProfile P σ) Zσ qσ pσ -
              lam' * dxT ϱ none lam' (scaleProfile P σ) Zσ qσ pσ| +
            |lam' * dxT ϱ (some d₁) lam' (scaleProfile P σ) Zσ qσ pσ -
              lam' * dxT ϱ none lam' (scaleProfile P σ) Zσ qσ pσ| := abs_sub _ _
        _ ≤ C_sob0 * (C_t * √σ / d₁) * B + C_sob0 * (C_t * √σ / d₁) * B := add_le_add h1 h2
        _ = 2 * C_sob0 * (C_t * √σ / d₁) * B := by ring
  -- Combine Step 1 and Step 2:
  have htri : |lam' * dxT ϱ (scaleKind σ k) lam' (scaleProfile P σ) Zσ qσ pσ| ≤
      |lam' * dxT ϱ (some d₁) lam' (scaleProfile P σ) Zσ qσ pσ| +
      |lam' * dxT ϱ (scaleKind σ k) lam' (scaleProfile P σ) Zσ qσ pσ -
        lam' * dxT ϱ (some d₁) lam' (scaleProfile P σ) Zσ qσ pσ| := by
    have := abs_add_le (lam' * dxT ϱ (some d₁) lam' (scaleProfile P σ) Zσ qσ pσ)
      (lam' * dxT ϱ (scaleKind σ k) lam' (scaleProfile P σ) Zσ qσ pσ -
        lam' * dxT ϱ (some d₁) lam' (scaleProfile P σ) Zσ qσ pσ)
    simpa using this
  dsimp only [C_out]; linarith [htri, hcut_bd, htail_bd]

lemma flatL_eq_unweighted (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (lamf : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    flatL ϱ S.P lamf 0 f p =
      -(lamf * stripU S.P p.2 * dxFn f p) +
        lamf * dxT ϱ none lamf S.P (fun _ => 0) (fun q => S.P.p q.2 * f q) p := by
  unfold flatL linF divΦ dxFn
  have hAZ0 : (fun x => graphAZ ϱ none S.P lamf 0 (fun _ => 0) (fun _ => 0) (x, p.2) * f (x, p.2)) =
      fun x => stripU S.P p.2 * f (x, p.2) := by
    funext x
    have h0 := graphAZ_flat_B ϱ hS (lam := lamf) 0 (x, p.2)
    simp only [Shear.UB, zero_mul, add_zero, hS.hU] at h0
    rw [h0]
  rw [hAZ0, deriv_const_mul_field]; simp; ring

private lemma kindOK_mono_hl {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂) {k : Option ℝ} (hk : KindOK d₂ k) :
    KindOK d₁ k := by
  cases k with
  | none => trivial
  | some d => exact hd.trans hk

/-- Uniform continuity, pointwise `C⁰` bound, and horizontal `graphAZ` differentiability
for the homogeneous terminal RHS `lateRHSFn ... 0 τ (f τ)` of any `HmLe 3` family `f`. -/
lemma lateRHSFn_c_and_bd_of_hmLe (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (m : ℕ) (hm : 8 ≤ m) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C_rhs L_rhs : ℝ, 0 < C_rhs ∧ 2 ≤ L_rhs ∧
      ∀ {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {N : ℕ} {rf : LateRefData} {ε B_f : ℝ}
        {f : ℝ → ℝ × ℝ → ℝ},
        L_rhs ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv →
        1 ≤ N → 0 ≤ ε → ε ≤ 1 / lv.L ^ 28 → 0 ≤ B_f →
        rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ ε →
        (∀ τ ∈ Icc (lv.se lamf) 0, PerX (N : ℝ) (f τ) ∧ ContinuousOn (f τ) (univ ×ˢ S.P.E) ∧
          HmLe (N : ℝ) S.P 3 (f τ) B_f) →
        ∀ τ ∈ Icc (lv.se lamf) 0,
          (∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
            DifferentiableAt ℝ (fun x => graphAZ ϱ rf.k S.P (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (x, p.2)) p.1) ∧
          ContinuousOn (lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr (fun _ _ => 0) τ (f τ)) (univ ×ˢ S.P.E) ∧
          ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
            |lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr (fun _ _ => 0) τ (f τ) p| ≤ C_rhs * B_f := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hσ : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨L_lam, hLam⟩ := tuned_lamf_ge_two_thirds hS
  obtain ⟨w_gap, C₁_gap, L_gap, hw_gap, hC₁_gap, hL_gap, hGap⟩ := Terminal.tuned_gap hS
  obtain ⟨ε_dxC, hε_dxC, hDxC⟩ := dxT_continuousOn_anyLam ϱ hP hσ
  obtain ⟨ε_r0C, d_r0C, hε_r0C, hd_r0C, hR0C⟩ := R0Op_RvOp_continuousOn_anyLam ϱ hP hσ m (by omega) 1 zero_lt_one
  obtain ⟨C_dxB, ε_dxB, d_dxB, hCdxB, hε_dxB, hd_dxB, hDxB⟩ := dxT_pt_bound_anyLam ϱ hP hσ
  obtain ⟨M_flat, hMflat_pos, hFlatPt⟩ := flatL_pt_bound_of_hmLe ϱ hS
  obtain ⟨C_dec, ε_dec, d_dec, hC_dec, hε_dec, hd_dec, hDec⟩ :=
    cSmOp_and_mMultOp_shift_decomp_anyLam ϱ hP hσ m (by omega) 1 zero_lt_one
  obtain ⟨C_sob0, hCsob0, hSob0⟩ := cyl_sobolev_Ck_embedding hlo hlt 0
  obtain ⟨C_sob1, hCsob1, hSob1⟩ := cyl_sobolev_Ck_embedding hlo hlt 1
  obtain ⟨C_sob2, hCsob2, hSob2⟩ := cyl_sobolev_Ck_embedding hlo hlt 2
  have hp_sm : ContDiff ℝ ∞ S.P.p := profileP_contDiff hP
  have hp_cm3_ex : ∃ M_p3 : ℝ, 0 ≤ M_p3 ∧ CmLe S.P 3 (fun r : ℝ × ℝ => S.P.p r.2) M_p3 := by
    have hcd : ContDiff ℝ (3 : ℕ) (fun r : ℝ × ℝ => S.P.p r.2) := (hp_sm.comp contDiff_snd).of_le (by simp)
    have hbd_k : ∀ k : Fin 4, ∃ Mk : ℝ, 0 ≤ Mk ∧
        ∀ q ∈ (univ : Set ℝ) ×ˢ S.P.E, ‖iteratedFDerivWithin ℝ k.1 (fun r : ℝ × ℝ => S.P.p r.2) (univ ×ˢ S.P.E) q‖ ≤ Mk := by
      intro k
      obtain ⟨Mk0, hMk0⟩ := (isCompact_symE (hi := S.P.hi) hlo).exists_bound_of_continuousOn
        ((hcd.continuous_iteratedFDeriv (by exact_mod_cast (Nat.lt_succ_iff.1 k.2))).norm.comp
          (continuous_const (y := (0 : ℝ)) |>.prodMk continuous_id)).continuousOn
      refine ⟨max Mk0 0, le_max_right _ _, fun q hq => ?_⟩
      rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_univ_prod_E hP) (hcd.contDiffAt.of_le (by exact_mod_cast (Nat.lt_succ_iff.1 k.2))) hq]
      have hsh : iteratedFDeriv ℝ k.1 (fun r : ℝ × ℝ => S.P.p r.2) q =
          iteratedFDeriv ℝ k.1 (fun r : ℝ × ℝ => S.P.p r.2) (0, q.2) := by
        have hc := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (n := k.1) (f := fun r : ℝ × ℝ => S.P.p r.2) (a := (q.1, (0 : ℝ))) (x := (0, q.2))
        simpa using hc.symm
      rw [hsh]
      have h1 := hMk0 q.2 hq.2; dsimp only [Function.comp] at h1
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
    choose Mk hMk_nn hMk using hbd_k
    refine ⟨∑ k : Fin 4, Mk k, Finset.sum_nonneg fun k _ => hMk_nn k, hcd.contDiffOn, fun k hk q hq => ?_⟩
    exact (hMk ⟨k, Nat.lt_succ_of_le hk⟩ q hq).trans
      (Finset.single_le_sum (fun j _ => hMk_nn j) (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin 4)))
  obtain ⟨M_p3, hMp3_nn, hp_cm3⟩ := hp_cm3_ex
  let Mp_hm : ℝ := ((3 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 3 * M_p3
  obtain ⟨K_rem, hKrem_eq⟩ : ∃ x : ℝ, x = C₀ ^ 2 + 3 := ⟨_, rfl⟩
  obtain ⟨K_tot, hKtot_eq⟩ : ∃ x : ℝ, x = C₀ + K_rem := ⟨_, rfl⟩
  have hKtot_nn : 0 ≤ K_tot := by rw [hKtot_eq, hKrem_eq]; positivity
  obtain ⟨M_c_dec, hMc_dec_eq⟩ : ∃ x : ℝ, x = C_dec * K_tot + C_sob2 := ⟨_, rfl⟩
  let C_rhs : ℝ := M_flat + M_c_dec * C_sob1 + C_dec * K_tot * C_sob0 + 2 * C_dxB * Mp_hm + 1
  let ε_min : ℝ := min (min ε_dxC ε_r0C) (min ε_dxB ε_dec)
  have hεmin : 0 < ε_min := by dsimp only [ε_min]; positivity
  let d_max : ℝ := max (max d_dxB d_dec) (max d_r0C (max (4 * (S.P.hi + 1)) 12))
  let L_rhs : ℝ := max (max (max L_lam L_gap) 2) (max (max (d_max + 1) ((C₀ + 1) / ε_min + 1)) (4 / S.lamC + 1))
  refine ⟨C_rhs, L_rhs, by dsimp only [C_rhs, Mp_hm]; rw [hMc_dec_eq]; positivity,
    (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro lv lamf q Pv N rf ε B_f f hL _hLv hT hN hε0 hε28 hBf0 hOK hf_all τ hτ
  have hL2 : 2 ≤ lv.L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL1 : 1 ≤ lv.L := by linarith
  have hLpos : 0 < lv.L := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL_pow22 : lv.L ^ (-22 : ℝ) ≤ 1 := by
    rw [← Real.rpow_zero lv.L]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hL_pow28 : (1 / lv.L ^ 28 : ℝ) = lv.L ^ (-28 : ℝ) := by
    rw [one_div, show (-28 : ℝ) = -((28 : ℕ) : ℝ) by norm_num, Real.rpow_neg hLpos.le, Real.rpow_natCast]
  have hL28_le_22 : lv.L ^ (-28 : ℝ) ≤ lv.L ^ (-22 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  obtain ⟨_, hlamf_rng, hlam_r, hk_r, hδ₁_nn, hδ₂_nn, hδ_sum,
      Z₁s, Z₂s, aZ, bZ, bΦ, hZ_eq, hZ₁, hZ₁_cm, hZ₂_per, hZ₂_cm, hΦ_per, hΦ_cm, hbΦ_nn,
      hZs_per, _, _, _, hδ₁_rem_le⟩ :=
    late_rem_rf_params hS hm hC₀ hw_gap hεmin hKrem_eq hKtot_eq hL2
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _) |>.trans hL)
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _) |>.trans hL)
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _) |>.trans hL)
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _) |>.trans hL)
      ((le_max_right _ _).trans (le_max_right _ _) |>.trans hL)
      (fun hL' hT' => hLam.2 hL' hT') hGap hT hN hOK hτ
  have hlam_pos : 0 < rf.lam τ := by linarith [hlam_r.1]
  let Zs : ℝ × ℝ → ℝ := fun p => Z₁s p + Z₂s p
  have hZs_cm4 : CmLe S.P 4 Zs (C₀ / lv.L ^ 22 + 1 / lv.L ^ 28) :=
    cmLe_of_le (by omega) (cmLe_add hP hZ₁_cm hZ₂_cm)
  obtain ⟨_, ⟨_, _, _, _, hcSm_cm, _, _⟩, ⟨_, _, _, _, hmMult_cm, _, _⟩⟩ :=
    hDec N rf.k lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) Z₁s Z₂s aZ bZ (C₀ / lv.L ^ 22) (1 / lv.L ^ 28) bΦ
      hN hN1 (kindOK_mono_hl ((le_max_right _ _).trans (le_max_left _ _)) hk_r)
      hlamf_rng hlam_r hZ_eq hZ₁ hZ₁_cm hZ₂_per hZ₂_cm hΦ_per hΦ_cm hδ₁_nn hδ₂_nn hbΦ_nn
      (hδ_sum.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hA_diff : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      DifferentiableAt ℝ (fun x => graphAZ ϱ rf.k S.P (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (x, p.2)) p.1 := fun p hp => by
    have hcd1 : ContDiffOn ℝ (1 : ℕ) (cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ)) (univ ×ˢ S.P.E) :=
      hcSm_cm.1.of_le (Nat.cast_le.2 (by omega))
    have hc_d : DifferentiableAt ℝ (fun x => cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (x, p.2)) p.1 :=
      (contDiff_one_iff_deriv.1 (contDiffOn_univ.1 (hcd1.comp
        (contDiff_id.prodMk contDiff_const).contDiffOn fun x _ => ⟨trivial, hp⟩))).1 p.1
    have heq : (fun x => graphAZ ϱ rf.k S.P (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (x, p.2)) =
        fun x => (rf.lam τ)⁻¹ * (cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (x, p.2) + lamf * stripU S.P p.2) := by
      funext x; unfold cSmOp; field_simp [hlam_pos.ne']; ring
    rw [heq]; exact (hc_d.add (differentiableAt_const _)).const_mul _
  obtain ⟨hf_per, hf_c, hf_hm3⟩ := hf_all τ hτ
  have hf_hm2 : HmLe (N : ℝ) S.P 2 (f τ) B_f := hmLeRaw_mono_order (by omega) hf_hm3
  have hf_sob1 := hSob1 N (f τ) B_f hN hBf0 hf_per hf_c hf_hm3
  have hf_cd1 : ContDiffOn ℝ (1 : ℕ) (f τ) (univ ×ˢ S.P.E) := hf_sob1.1
  have hf_diff : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → DifferentiableAt ℝ (fun x => f τ (x, p.2)) p.1 := fun p hp =>
    (contDiff_one_iff_deriv.1 (contDiffOn_univ.1 (hf_cd1.comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun x _ => ⟨trivial, hp⟩))).1 p.1
  have hcr_ok := hOK.cr_bd τ hτ
  have hcr_c2 := hSob2 N (rf.cr τ) 1 hN zero_le_one hcr_ok.per hcr_ok.c1.continuousOn
    (hmLeRaw_mono_bound hε0 (hε28.trans (by rw [hL_pow28]; exact hL28_le_22.trans hL_pow22))
      (hmLeRaw_mono_order (by omega) hcr_ok.bound))
  have hq_per : PerX (N : ℝ) (fun r => S.P.p r.2 * f τ r) := fun r => by dsimp; rw [hf_per r]
  have hq_cd1 : ContDiffOn ℝ (1 : ℕ) (fun r => S.P.p r.2 * f τ r) (univ ×ˢ S.P.E) :=
    ((hp_sm.comp contDiff_snd).of_le (by simp)).contDiffOn.mul hf_cd1
  have hq_hm3 : HmLe (N : ℝ) S.P 3 (fun r => S.P.p r.2 * f τ r) (Mp_hm * B_f) := by
    have hf_int : IntegrableOn (f τ) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume :=
      ((hf_c.mono (Set.prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE (hi := S.P.hi) hlo))).mono_set (Set.prod_mono Ioc_subset_Icc_self subset_rfl)
    exact hmLeRaw_mul_cm hN1 hlo hlt hMp3_nn hBf0 (fun _ => rfl) hp_cm3.1 hp_cm3.2 hf_int hf_hm3
  have hflat_c : ContinuousOn (flatL ϱ S.P lamf 0 (f τ)) (univ ×ˢ S.P.E) := by
    have h1 := hDxC (k := none) hN trivial hlamf_rng (fun _ _ => rfl) (fun _ => rfl) le_rfl hε_dxC.le
      (cmLe_zero_fun S.P 2) hq_per hq_cd1
    have h2 : ContinuousOn (dxFn (f τ)) (univ ×ˢ S.P.E) := continuousOn_dxFn_of_contDiffOn hP hf_cd1
    have hc : ContinuousOn (fun p => -(lamf * stripU S.P p.2 * dxFn (f τ) p) +
        lamf * dxT ϱ none lamf S.P (fun _ => 0) (fun r => S.P.p r.2 * f τ r) p) (univ ×ˢ S.P.E) :=
      ((continuousOn_const.mul ((stripU_contDiff hP).continuous.comp continuous_snd).continuousOn).mul h2).neg.add
        (continuousOn_const.mul h1)
    exact hc.congr fun p _ => flatL_eq_unweighted ϱ hS lamf (f τ) p
  have hr0_c : ContinuousOn (R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (f τ)) (univ ×ˢ S.P.E) :=
    (hR0C hN hN1 (kindOK_mono_hl ((le_max_left _ _).trans (le_max_right _ _)) hk_r) hlamf_rng hlam_r
      hZ_eq hZ₁ hZ₁_cm hZ₂_per hZ₂_cm hΦ_per hΦ_cm hδ₁_nn hδ₂_nn hbΦ_nn
      (hδ_sum.trans ((min_le_left _ _).trans (min_le_right _ _))) hf_per hf_cd1).1
  have hdecomp : ∀ p ∈ (univ : Set ℝ) ×ˢ S.P.E,
      lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr (fun _ _ => 0) τ (f τ) p =
        flatL ϱ S.P lamf 0 (f τ) p -
        (cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) p + rf.cr τ p) * dxFn (f τ) p +
        R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (f τ) p := fun p hp => by
    have hd := lateRHSFn_decomp_unweighted ϱ hS rf.k lamf rf.lam rf.Bhat rf.Φ rf.Z rf.cr (fun _ _ => 0) τ (f τ) p
      (hA_diff p hp.2) (hf_diff p hp.2)
    linarith
  have hG_cont : ContinuousOn (lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr (fun _ _ => 0) τ (f τ)) (univ ×ˢ S.P.E) := by
    have h2 : ContinuousOn (dxFn (f τ)) (univ ×ˢ S.P.E) := continuousOn_dxFn_of_contDiffOn hP hf_cd1
    have hrhs_c : ContinuousOn (fun p => flatL ϱ S.P lamf 0 (f τ) p -
        (cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) p + rf.cr τ p) * dxFn (f τ) p +
        R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (f τ) p) (univ ×ˢ S.P.E) :=
      (hflat_c.sub ((hcSm_cm.1.continuousOn.add hcr_ok.c1.continuousOn).mul h2)).add hr0_c
    exact hrhs_c.congr hdecomp
  refine ⟨hA_diff, hG_cont, fun p hp => ?_⟩
  rw [hdecomp p ⟨trivial, hp⟩]
  have h1_bd : |flatL ϱ S.P lamf 0 (f τ) p| ≤ M_flat * B_f := hFlatPt hN hlamf_rng hBf0 hf_per hf_c hf_hm3 p hp
  have hcSm_bd : |cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) p| ≤ C_dec * K_tot := by
    have ha := (abs_and_abs_dxFn_le_of_cmLe hP (by omega) hcSm_cm p hp).1
    calc _ ≤ C_dec * (K_tot * lv.L ^ (-22 : ℝ)) := ha.trans (mul_le_mul_of_nonneg_left hδ₁_rem_le hC_dec.le)
      _ ≤ C_dec * (K_tot * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL_pow22 hKtot_nn) hC_dec.le
      _ = C_dec * K_tot := by ring
  have hmMult_bd : |mMultOp ϱ rf.k S.P (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) p| ≤ C_dec * K_tot := by
    have ha := (abs_and_abs_dxFn_le_of_cmLe hP (by omega) hmMult_cm p hp).1
    calc _ ≤ C_dec * (K_tot * lv.L ^ (-22 : ℝ)) := ha.trans (mul_le_mul_of_nonneg_left hδ₁_rem_le hC_dec.le)
      _ ≤ C_dec * (K_tot * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL_pow22 hKtot_nn) hC_dec.le
      _ = C_dec * K_tot := by ring
  have hcr_bd : |rf.cr τ p| ≤ C_sob2 := by
    have h1 := hcr_c2.2 0 (Nat.zero_le _) p ⟨trivial, hp⟩
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1; linarith
  have hf0_bd : |f τ p| ≤ C_sob0 * B_f := by
    have h1 := (hSob0 N (f τ) B_f hN hBf0 hf_per hf_c hf_hm2).2 0 le_rfl p ⟨trivial, hp⟩
    rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1
  have hdx_bd : |dxFn (f τ) p| ≤ C_sob1 * B_f :=
    (abs_and_abs_dxFn_le_of_cmLe hP (by omega) ⟨hf_cd1, hf_sob1.2⟩ p hp).2
  have hdxT1_bd : |rf.lam τ * dxT ϱ rf.k (rf.lam τ) S.P (rf.Z τ) (fun r => S.P.p r.2 * f τ r) p| ≤ C_dxB * (Mp_hm * B_f) :=
    hDxB hN (kindOK_mono_hl ((le_max_left _ _).trans (le_max_left _ _)) hk_r) hlam_r hZ_eq hZs_per
      (by positivity) (hδ_sum.trans ((min_le_right _ _).trans (min_le_left _ _)))
      hZs_cm4 hq_per hq_cd1 (by dsimp only [Mp_hm]; positivity) hq_hm3 p hp
  have hdxT2_bd : |lamf * dxT ϱ none lamf S.P (fun _ => 0) (fun r => S.P.p r.2 * f τ r) p| ≤ C_dxB * (Mp_hm * B_f) :=
    hDxB (k := none) hN trivial hlamf_rng (fun _ _ => rfl) (fun _ => rfl) le_rfl hε_dxB.le
      (cmLe_zero_fun S.P 4) hq_per hq_cd1 (by dsimp only [Mp_hm]; positivity) hq_hm3 p hp
  have hr0_bd : |R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (f τ) p| ≤
      C_dec * K_tot * (C_sob0 * B_f) + 2 * C_dxB * (Mp_hm * B_f) := by
    unfold R0Op
    calc |mMultOp _ _ _ _ _ _ _ p * f τ p + (_ - _)|
        ≤ |mMultOp _ _ _ _ _ _ _ p * f τ p| + |_ - _| := abs_add_le _ _
      _ ≤ |mMultOp _ _ _ _ _ _ _ p| * |f τ p| + (|rf.lam τ * dxT _ _ _ _ _ _ p| + |lamf * dxT _ _ _ _ _ _ p|) := by
          rw [abs_mul]; exact add_le_add le_rfl (abs_sub _ _)
      _ ≤ C_dec * K_tot * (C_sob0 * B_f) + (C_dxB * (Mp_hm * B_f) + C_dxB * (Mp_hm * B_f)) :=
          add_le_add (mul_le_mul hmMult_bd hf0_bd (abs_nonneg _) (by positivity)) (add_le_add hdxT1_bd hdxT2_bd)
      _ = C_dec * K_tot * (C_sob0 * B_f) + 2 * C_dxB * (Mp_hm * B_f) := by ring
  have hmid_bd : |(cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) p + rf.cr τ p) * dxFn (f τ) p| ≤
      M_c_dec * (C_sob1 * B_f) := by
    rw [abs_mul]
    refine mul_le_mul ((abs_add_le _ _).trans (by rw [hMc_dec_eq]; linarith)) hdx_bd (abs_nonneg _) (by rw [hMc_dec_eq]; positivity)
  calc |flatL ϱ S.P lamf 0 (f τ) p -
          (cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) p + rf.cr τ p) * dxFn (f τ) p +
          R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (f τ) p|
      ≤ |flatL ϱ S.P lamf 0 (f τ) p -
          (cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) p + rf.cr τ p) * dxFn (f τ) p| +
        |R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (f τ) p| := abs_add_le _ _
    _ ≤ (|flatL ϱ S.P lamf 0 (f τ) p| +
          |(cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) p + rf.cr τ p) * dxFn (f τ) p|) +
        |R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (f τ) p| :=
        add_le_add (abs_sub _ _) le_rfl
    _ ≤ C_rhs * B_f := by dsimp only [C_rhs]; nlinarith [hBf0]

/-- Core `O(1/K)` Galerkin a priori bound on the difference `f₁ - f₂` of two `IsTerminalSolData`
solutions with the same initial data and forcing. Split out from `isTerminalSol_unique` to keep
both proofs concise and fast to elaborate. -/
private lemma isTerminalSol_diff_K_bound (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (m : ℕ) (hm : 8 ≤ m) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C_low C_u L_k : ℝ, 1 ≤ C_low ∧ 0 < C_u ∧ 2 ≤ L_k ∧
      ∀ {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {N i : ℕ} {Ap : Finset ℕ} {rf : LateRefData}
        {ε : ℝ} {fI : ℝ × ℝ → ℝ} {F : ℝ → ℝ × ℝ → ℝ}
        {f₁ f₂ : ℝ → ℝ × ℝ → ℝ} {α₁ β₁ α₂ β₂ : ℕ → ℝ},
        L_k ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv →
        1 ≤ N → (i = m - 1 ∨ i = m) → ApStrict S lv lamf N Ap →
        0 ≤ ε → ε ≤ 1 / lv.L ^ 28 →
        rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ ε →
        IsTerminalSolData ϱ S lv lamf N Ap rf i fI F f₁ α₁ β₁ →
        IsTerminalSolData ϱ S lv lamf N Ap rf i fI F f₂ α₂ β₂ →
        ∃ A_f B_f : ℝ, 0 < A_f ∧ 0 < B_f ∧
          (∀ s ∈ Icc (lv.se lamf) 0, HmLe (N : ℝ) S.P 3 (fun p => f₁ s p - f₂ s p) B_f) ∧
          ∀ K : ℕ, max (3 * N / 2) 1 ≤ K →
            √(∫ p, ranP S lamf N Ap (fun n => α₁ n - α₂ n) (fun n => β₁ n - β₂ n) p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤
              C_low * lv.L ^ (24.5 : ℝ) * (C_u * √(N : ℝ) * ((N : ℝ) / (K : ℝ)) * A_f) ∧
            ∀ s ∈ Icc (lv.se lamf) 0,
              exp (-lv.h lamf * (s - lv.se lamf)) *
                √(∫ p, wtdFn S.P (fullGalSynth N K 2 (fullGalProj S.P.lo S.P.hi N K 2 (fun p => f₁ s p - f₂ s p))) p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤
                C_low * lv.L ^ (24.5 : ℝ) * (C_u * √(N : ℝ) * ((N : ℝ) / (K : ℝ)) * A_f) := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hσ : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hE_meas : MeasurableSet S.P.E := measurableSet_symE hlo
  obtain ⟨C_low, L_low, hClow1, hLlow2, hLow⟩ := mode_apriori_L2_bands ϱ hS m hm C₀ hC₀
  obtain ⟨C_u, L_u, hCu_pos, hLu2, hUniqTail⟩ := unique_tail_wtd_hmLe0 ϱ hS m hm C₀ hC₀
  obtain ⟨L_lift, hLiftGal⟩ := exists_liftZGal hS 2 (by omega)
  obtain ⟨C_rhs, L_rhs, hCrhs_pos, hLrhs2, hRhsProps⟩ := lateRHSFn_c_and_bd_of_hmLe ϱ hS m hm C₀ hC₀
  obtain ⟨L_lam, hLam⟩ := tuned_lamf_ge_two_thirds hS
  obtain ⟨w_gap, C₁_gap, L_gap, hw_gap, hC₁_gap, hL_gap, hGap⟩ := Terminal.tuned_gap hS
  obtain ⟨L_Sbd, hL_Sbd, hS_bd⟩ := Terminal.level_S_bound hS 1 zero_lt_one
  obtain ⟨ε_add, hε_add, hDxAdd⟩ := dxT_add_smul_anyLam ϱ hP hσ
  obtain ⟨ε_dxC, hε_dxC, hDxC⟩ := dxT_continuousOn_anyLam ϱ hP hσ
  obtain ⟨C_sob1, hCsob1, hSob1⟩ := cyl_sobolev_Ck_embedding hlo hlt 1
  obtain ⟨C_sob2, hCsob2, hSob2⟩ := cyl_sobolev_Ck_embedding hlo hlt 2
  obtain ⟨C_ext2, hCext2_pos, hExt2⟩ := fullGalProj_props hP 2 (by omega)
  have hp_sm : ContDiff ℝ ∞ S.P.p := profileP_contDiff hP
  let ε_min : ℝ := min ε_add ε_dxC
  have hεmin : 0 < ε_min := by dsimp only [ε_min]; positivity
  let d_max : ℝ := max (4 * (S.P.hi + 1)) 12
  have hd_ge : max (4 * (S.P.hi + 1)) 12 ≤ d_max := le_rfl
  let L_k : ℝ := max (max (max (max L_low L_u) L_rhs) (max L_lift (max L_lam (max L_gap L_Sbd))))
    (max (max 2 (d_max + 1)) (max ((C₀ + 1) / ε_min + 1) (4 / S.lamC + 1)))
  refine ⟨C_low, C_u, L_k, hClow1, hCu_pos, (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro lv lamf q Pv N i Ap rf ε fI F f₁ f₂ α₁ β₁ α₂ β₂ hL hLv hT hN hi hAp hε0 hε28 hOK hsol₁ hsol₂
  have hL2 : 2 ≤ lv.L := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hL
  have hL1 : 1 ≤ lv.L := by linarith
  have hLpos : 0 < lv.L := by linarith
  have hL_low : L_low ≤ lv.L := (((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hL
  have hL_u : L_u ≤ lv.L := (((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hL
  have hL_rhs : L_rhs ≤ lv.L := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hL
  have hL_lift : L_lift ≤ lv.L := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL
  have hL_lam : L_lam ≤ lv.L := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans hL
  have hL_gap : L_gap ≤ lv.L := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))))).trans hL
  have hL_S : L_Sbd ≤ lv.L := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))))).trans hL
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hi7 : 7 ≤ i := by omega
  have hlamf_ge : (2 / 3 : ℝ) * S.lamC ≤ lamf := hLam.2 hL_lam hT
  have hlamf_pos : 0 < lamf := by linarith
  have hlamf_rng : S.lamC / 2 ≤ lamf ∧ lamf ≤ 2 * S.lamC := by
    have hgap := hGap lv.L lamf q Pv hL_gap hT
    have hpos_g : 0 ≤ w_gap * ((lv.L ^ 12)⁻¹) ^ 2 := by positivity
    exact ⟨by linarith, by linarith [hgap.1]⟩
  have hSbd := hS_bd lv lamf q Pv hL_S hLv.Q_eq hT
  have hse_neg : lv.se lamf < 0 := by unfold Level.se; linarith [hSbd.2.1]
  have hse : lv.se lamf ≤ 0 := hse_neg.le
  set se := lv.se lamf
  set J : Set ℝ := Icc se 0
  set Ω : ℝ → ℝ := lv.Omega lamf se
  have hΩ_pos : ∀ s : ℝ, 0 < Ω s := fun s => by unfold Ω Level.Omega; positivity
  have hΩ_bdd : ∃ M_Ω : ℝ, 1 ≤ M_Ω ∧ ∀ s ∈ J, Ω s ≤ M_Ω := by
    have hc : Continuous Ω := by unfold Ω Level.Omega; fun_prop
    obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max M0 1, le_max_right _ _, fun s hs => ?_⟩
    have h1 := hM0 s hs; rw [Real.norm_eq_abs, abs_of_pos (hΩ_pos s)] at h1
    exact h1.trans (le_max_left _ _)
  obtain ⟨M_Ω, hMΩ1, hΩ_le⟩ := hΩ_bdd
  have hL_eps : (C₀ + 1) / lv.L ^ 22 ≤ ε_min := by
    have h1 : (C₀ + 1) / ε_min + 1 ≤ lv.L := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL
    have h2 : (C₀ + 1) / ε_min ≤ lv.L ^ 22 := by linarith [le_self_pow₀ hL1 (show (22 : ℕ) ≠ 0 by norm_num)]
    exact (div_le_iff₀ (pow_pos hLpos 22)).2 (by linarith [(div_le_iff₀ hεmin).1 h2])
  have hL_lam4 : 4 / S.lamC + 1 ≤ lv.L := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL
  let f : ℝ → ℝ × ℝ → ℝ := fun s p => f₁ s p - f₂ s p
  let α : ℕ → ℝ := fun n => α₁ n - α₂ n
  let β : ℕ → ℝ := fun n => β₁ n - β₂ n
  obtain ⟨A₁_s, hA₁_s⟩ := hsol₁.src.bdd
  obtain ⟨A₂_s, hA₂_s⟩ := hsol₂.src.bdd
  let A_f : ℝ := ((i + 1 : ℕ) : ℝ) * (|A₁_s| + |A₂_s|) + 1
  have hAf_pos : 0 < A_f := by dsimp only [A_f]; positivity
  have hf_per : ∀ s ∈ J, PerX (N : ℝ) (f s) := fun s hs p => by
    dsimp only [f]; rw [hsol₁.src.per s hs p, hsol₂.src.per s hs p]
  have hf_c : ∀ s ∈ J, ContinuousOn (f s) (univ ×ˢ S.P.E) := fun s hs =>
    (hsol₁.src.cont s hs).sub (hsol₂.src.cont s hs)
  have hf1_hm : ∀ s ∈ J, HmLe (N : ℝ) S.P i (f₁ s) (|A₁_s| * Ω s) := fun s hs => by
    have h := hA₁_s s hs
    refine ⟨h.1, ?_⟩
    have hsq : (|A₁_s| * Ω s) ^ 2 = (A₁_s * Ω s) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
    rw [hsq]; exact h.2
  have hf2_hm : ∀ s ∈ J, HmLe (N : ℝ) S.P i (f₂ s) (|A₂_s| * Ω s) := fun s hs => by
    have h := hA₂_s s hs
    refine ⟨h.1, ?_⟩
    have hsq : (|A₂_s| * Ω s) ^ 2 = (A₂_s * Ω s) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
    rw [hsq]; exact h.2
  have hhm_sub : ∀ {m' : ℕ} {g₁ g₂ : ℝ × ℝ → ℝ} {B₁ B₂ : ℝ},
      0 ≤ B₁ → 0 ≤ B₂ → HmLe (N : ℝ) S.P m' g₁ B₁ → HmLe (N : ℝ) S.P m' g₂ B₂ →
      HmLe (N : ℝ) S.P m' (fun p => g₁ p - g₂ p) (((m' + 1 : ℕ) : ℝ) * (B₁ + B₂)) := by
    intro m' g₁ g₂ B₁ B₂ hB1 hB2 hg1 hg2
    have hneg : HmLe (N : ℝ) S.P m' (fun p => (-1 : ℝ) * g₂ p) B₂ := by
      have h1 := hmLeRaw_smul (N := (N : ℝ)) (lo := S.P.lo) (hi := S.P.hi) (-1 : ℝ) hB2 hg2
      change HmLeRaw (N : ℝ) S.P.lo S.P.hi m' (fun p => (-1 : ℝ) * g₂ p) B₂
      simpa [abs_of_nonneg hB2] using h1
    have hadd := hmLe_add_hl hP hB1 hB2 hg1 hneg
    have heq : (fun p => g₁ p + (-1 : ℝ) * g₂ p) = (fun p => g₁ p - g₂ p) := funext fun p => by ring
    rwa [heq] at hadd
  have hf_hm : ∀ s ∈ J, HmLe (N : ℝ) S.P i (f s) (A_f * Ω s) := fun s hs => by
    have h1 := hhm_sub (mul_nonneg (abs_nonneg A₁_s) (hΩ_pos s).le)
      (mul_nonneg (abs_nonneg A₂_s) (hΩ_pos s).le) (hf1_hm s hs) (hf2_hm s hs)
    exact hmLeRaw_mono_bound (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (abs_nonneg _) (hΩ_pos s).le)
      (mul_nonneg (abs_nonneg _) (hΩ_pos s).le)))
      (by dsimp only [A_f]; nlinarith [hΩ_pos s]) h1
  let B_f : ℝ := A_f * M_Ω
  have hBf_pos : 0 < B_f := mul_pos hAf_pos (by linarith)
  have hf_hm4 : ∀ s ∈ J, HmLe (N : ℝ) S.P 4 (f s) (A_f * Ω s) := fun s hs =>
    hmLeRaw_mono_order (by omega) (hf_hm s hs)
  have hf_hm3_unif : ∀ s ∈ J, HmLe (N : ℝ) S.P 3 (f s) B_f := fun s hs =>
    hmLeRaw_mono_bound (mul_nonneg hAf_pos.le (hΩ_pos s).le) (mul_le_mul_of_nonneg_left (hΩ_le s hs) hAf_pos.le)
      (hmLeRaw_mono_order (by omega) (hf_hm s hs))
  have hf_hm2_unif : ∀ s ∈ J, HmLe (N : ℝ) S.P 2 (f s) B_f := fun s hs =>
    hmLeRaw_mono_order (by omega) (hf_hm3_unif s hs)
  have hf1_cd1 : ∀ s ∈ J, ContDiffOn ℝ (1 : ℕ) (f₁ s) (univ ×ˢ S.P.E) := fun s hs =>
    (hSob1 N (f₁ s) (|A₁_s| * Ω s) hN (mul_nonneg (abs_nonneg A₁_s) (hΩ_pos s).le) (hsol₁.src.per s hs) (hsol₁.src.cont s hs)
      (hmLeRaw_mono_order (by omega) (hf1_hm s hs))).1
  have hf2_cd1 : ∀ s ∈ J, ContDiffOn ℝ (1 : ℕ) (f₂ s) (univ ×ˢ S.P.E) := fun s hs =>
    (hSob1 N (f₂ s) (|A₂_s| * Ω s) hN (mul_nonneg (abs_nonneg A₂_s) (hΩ_pos s).le) (hsol₂.src.per s hs) (hsol₂.src.cont s hs)
      (hmLeRaw_mono_order (by omega) (hf2_hm s hs))).1
  have hf_cd2 : ∀ s ∈ J, ContDiffOn ℝ (2 : ℕ) (f s) (univ ×ˢ S.P.E) := fun s hs =>
    (hSob2 N (f s) (A_f * Ω s) hN (mul_nonneg hAf_pos.le (hΩ_pos s).le) (hf_per s hs) (hf_c s hs) (hf_hm4 s hs)).1
  have hf_cd1 : ∀ s ∈ J, ContDiffOn ℝ (1 : ℕ) (f s) (univ ×ˢ S.P.E) := fun s hs =>
    (hf_cd2 s hs).of_le (Nat.cast_le.2 (by omega : 1 ≤ 2))
  have hf_cont2 : HmContOnData (N : ℝ) S.P 2 J f := fun s₁ hs₁ ε' hε' => by
    obtain ⟨δ₁, hδ₁, h1⟩ := hsol₁.cont s₁ hs₁ (ε' / 6) (by positivity)
    obtain ⟨δ₂, hδ₂, h2⟩ := hsol₂.cont s₁ hs₁ (ε' / 6) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hdist => ?_⟩
    have ha := hmLeRaw_mono_order (show 2 ≤ i - 1 by omega) (h1 s hs (lt_of_lt_of_le hdist (min_le_left _ _)))
    have hb := hmLeRaw_mono_order (show 2 ≤ i - 1 by omega) (h2 s hs (lt_of_lt_of_le hdist (min_le_right _ _)))
    have hsub := hhm_sub (by positivity) (by positivity) ha hb
    have heq : (fun p => (f₁ s p - f₁ s₁ p) - (f₂ s p - f₂ s₁ p)) = (fun p => f s p - f s₁ p) :=
      funext fun p => by dsimp only [f]; ring
    rw [heq] at hsub
    exact hmLeRaw_mono_bound (by positivity) (by push_cast; linarith) hsub
  have hf_init : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → f se p = liftZ S lamf N Ap α β p := fun p hp => by
    dsimp only [f]; rw [hsol₁.init p hp, hsol₂.init p hp]
    have hsub : (fI p + liftZ S lamf N Ap α₁ β₁ p) - (fI p + liftZ S lamf N Ap α₂ β₂ p) =
        liftZ S lamf N Ap α₁ β₁ p - liftZ S lamf N Ap α₂ β₂ p := by ring
    rw [hsub]; unfold liftZ; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_; dsimp only [α, β]; ring
  let G_s : ℝ → ℝ × ℝ → ℝ := fun τ p =>
    lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr (fun _ _ => 0) τ (f τ) p
  obtain ⟨K_rem, hKrem_eq⟩ : ∃ x : ℝ, x = C₀ ^ 2 + 3 := ⟨_, rfl⟩
  obtain ⟨K_tot, hKtot_eq⟩ : ∃ x : ℝ, x = C₀ + K_rem := ⟨_, rfl⟩
  have hRhs := hRhsProps hL_rhs hLv hT hN hε0 hε28 hBf_pos.le hOK
    (fun τ hτ => ⟨hf_per τ hτ, hf_c τ hτ, hf_hm3_unif τ hτ⟩)
  have hA_diff : ∀ τ ∈ J, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      DifferentiableAt ℝ (fun x => graphAZ ϱ rf.k S.P (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (x, p.2)) p.1 :=
    fun τ hτ => (hRhs τ hτ).1
  have hGs_c : ∀ τ ∈ J, ContinuousOn (G_s τ) (univ ×ˢ S.P.E) := fun τ hτ => (hRhs τ hτ).2.1
  let M_G : ℝ := C_rhs * B_f
  have hMG_nn : 0 ≤ M_G := by dsimp only [M_G]; positivity
  have hGs_bd : ∀ τ ∈ J, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → |G_s τ p| ≤ M_G := fun τ hτ => (hRhs τ hτ).2.2
  have hRefAt : ∀ τ ∈ J,
      (S.lamC / 2 ≤ rf.lam τ ∧ rf.lam τ ≤ 2 * S.lamC) ∧
      KindOK d_max rf.k ∧
      ∃ Zs : ℝ × ℝ → ℝ, (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → rf.Z τ p = Zs p) ∧
        PerX (N : ℝ) Zs ∧ CmLe S.P (m + 2) Zs ((C₀ + 1) / lv.L ^ 22) := by
    intro τ hτ
    obtain ⟨_, _, hlam_r, hk_r, _, _, _,
        Z₁s, Z₂s, _, _, _, hZ_eq, _, hZ₁_cm, _, hZ₂_cm, _, _, _,
        hZs_per, _, _, _, _⟩ :=
      late_rem_rf_params hS hm hC₀ hw_gap hεmin hKrem_eq hKtot_eq hL2
        hL_lam hL_gap ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)) |>.trans hL)
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)) |>.trans hL)
        hL_lam4 (fun hL' hT' => hLam.2 hL' hT') hGap hT hN hOK hτ
    refine ⟨hlam_r, hk_r, fun p => Z₁s p + Z₂s p, hZ_eq, hZs_per, ?_⟩
    have hadd := cmLe_add hP hZ₁_cm hZ₂_cm
    exact cmLe_mono hadd (by rw [add_div]; gcongr; norm_num)
  have hGs_sub : ∀ τ ∈ J, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      G_s τ p = lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ (f₁ τ) p -
        lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ (f₂ τ) p := by
    intro τ hτ p hp
    obtain ⟨hlam_r, hk_r, Zs, hZ_eq, hZs_per, hZs_cm⟩ := hRefAt τ hτ
    have hd1 : DifferentiableAt ℝ (fun t => f₁ τ (t, p.2)) p.1 :=
      (contDiff_one_iff_deriv.1 (contDiffOn_univ.1 ((hf1_cd1 τ hτ).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn fun t _ => ⟨trivial, hp⟩))).1 p.1
    have hd2 : DifferentiableAt ℝ (fun t => f₂ τ (t, p.2)) p.1 :=
      (contDiff_one_iff_deriv.1 (contDiffOn_univ.1 ((hf2_cd1 τ hτ).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn fun t _ => ⟨trivial, hp⟩))).1 p.1
    have hdf : DifferentiableAt ℝ (fun t => f τ (t, p.2)) p.1 := hd1.sub hd2
    have hdx_sub : dxFn (f τ) p = dxFn (f₁ τ) p - dxFn (f₂ τ) p := (hd1.hasDerivAt.sub hd2.hasDerivAt).deriv
    have hq1_per : PerX (N : ℝ) (fun r => S.P.p r.2 * f₁ τ r) := fun r => by dsimp; rw [hsol₁.src.per τ hτ r]
    have hq2_per : PerX (N : ℝ) (fun r => S.P.p r.2 * f₂ τ r) := fun r => by dsimp; rw [hsol₂.src.per τ hτ r]
    have hq1_cd : ContDiffOn ℝ (1 : ℕ) (fun r => S.P.p r.2 * f₁ τ r) (univ ×ˢ S.P.E) :=
      ((hp_sm.comp contDiff_snd).of_le (by simp)).contDiffOn.mul (hf1_cd1 τ hτ)
    have hq2_cd : ContDiffOn ℝ (1 : ℕ) (fun r => S.P.p r.2 * f₂ τ r) (univ ×ˢ S.P.E) :=
      ((hp_sm.comp contDiff_snd).of_le (by simp)).contDiffOn.mul (hf2_cd1 τ hτ)
    have heq_q : (fun r => S.P.p r.2 * f₁ τ r + (-1 : ℝ) * (S.P.p r.2 * f₂ τ r)) =
        (fun r => S.P.p r.2 * f τ r) := funext fun r => by dsimp only [f]; ring
    have hdxT_sub : dxT ϱ rf.k (rf.lam τ) S.P (rf.Z τ) (fun r => S.P.p r.2 * f τ r) p =
        dxT ϱ rf.k (rf.lam τ) S.P (rf.Z τ) (fun r => S.P.p r.2 * f₁ τ r) p -
        dxT ϱ rf.k (rf.lam τ) S.P (rf.Z τ) (fun r => S.P.p r.2 * f₂ τ r) p := by
      have hε_ok : (C₀ + 1) / lv.L ^ 22 ≤ ε_add := hL_eps.trans (min_le_left _ _)
      have hadd := hDxAdd (t := (-1 : ℝ)) hN (kindOK_mono_hl hd_ge hk_r) hlam_r hZ_eq hZs_per (by positivity) hε_ok
        (cmLe_of_le (by omega) hZs_cm) hq1_per hq1_cd hq2_per hq2_cd p hp
      rw [heq_q] at hadd; linarith
    have hdxT0_sub : dxT ϱ none lamf S.P (fun _ => 0) (fun r => S.P.p r.2 * f τ r) p =
        dxT ϱ none lamf S.P (fun _ => 0) (fun r => S.P.p r.2 * f₁ τ r) p -
        dxT ϱ none lamf S.P (fun _ => 0) (fun r => S.P.p r.2 * f₂ τ r) p := by
      have hadd := hDxAdd (k := none) (t := (-1 : ℝ)) hN trivial hlamf_rng (fun _ _ => rfl) (fun _ => rfl) le_rfl hε_add.le
        (cmLe_zero_fun S.P 2) hq1_per hq1_cd hq2_per hq2_cd p hp
      rw [heq_q] at hadd; linarith
    dsimp only [G_s]
    rw [lateRHSFn_decomp_unweighted ϱ hS rf.k lamf rf.lam rf.Bhat rf.Φ rf.Z rf.cr (fun _ _ => 0) τ (f τ) p (hA_diff τ hτ p hp) hdf,
      lateRHSFn_decomp_unweighted ϱ hS rf.k lamf rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ (f₁ τ) p (hA_diff τ hτ p hp) hd1,
      lateRHSFn_decomp_unweighted ϱ hS rf.k lamf rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ (f₂ τ) p (hA_diff τ hτ p hp) hd2,
      flatL_eq_unweighted ϱ hS lamf (f τ) p, flatL_eq_unweighted ϱ hS lamf (f₁ τ) p, flatL_eq_unweighted ϱ hS lamf (f₂ τ) p]
    unfold R0Op; rw [hdx_sub, hdxT_sub, hdxT0_sub]; dsimp only [f]; ring
  have hGs_m : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → AEStronglyMeasurable (fun τ => G_s τ p) (volume.restrict J) := fun p hp => by
    have hii1 := (hsol₁.eqn se (left_mem_Icc.mpr hse) 0 (right_mem_Icc.mpr hse) p hp).1
    have hii2 := (hsol₂.eqn se (left_mem_Icc.mpr hse) 0 (right_mem_Icc.mpr hse) p hp).1
    have hm_ioc : AEStronglyMeasurable (fun τ => lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ (f₁ τ) p -
        lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ (f₂ τ) p) (volume.restrict (Ioc se 0)) :=
      (hii1.1.sub hii2.1).aestronglyMeasurable
    have hm_icc : AEStronglyMeasurable (fun τ => lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ (f₁ τ) p -
        lateRHSFn ϱ rf.k S.P rf.lam rf.Bhat rf.Φ rf.Z rf.cr F τ (f₂ τ) p) (volume.restrict J) := by
      rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine hm_icc.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact (hGs_sub τ hτ p hp).symm
  have hmild_pt : ∀ s ∈ J, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → f s p - f se p = ∫ τ in se..s, G_s τ p := fun s hs p hp => by
    have h1 := hsol₁.eqn se (left_mem_Icc.mpr hse) s hs p hp
    have h2 := hsol₂.eqn se (left_mem_Icc.mpr hse) s hs p hp
    have hsub : f s p - f se p = (f₁ s p - f₁ se p) - (f₂ s p - f₂ se p) := by dsimp only [f]; ring
    rw [hsub, h1.2, h2.2, ← intervalIntegral.integral_sub h1.1 h2.1]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    exact (hGs_sub τ (uIcc_subset_Icc (left_mem_Icc.mpr hse) hs hτ) p hp).symm
  have hcomp_eq : ∀ {u₁ u₂ : H1D S.P.lo S.P.hi 2},
      (∀ y ∈ S.P.E, H1D.derivRep S.P.lo S.P.hi 2 u₁ 0 y = H1D.derivRep S.P.lo S.P.hi 2 u₂ 0 y) → u₁ = u₂ := fun {u₁ u₂} h => by
    refine H1D.ext_of_derivL2_zero hlo hlt 2 ?_
    ext1
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt 2 0 (Nat.zero_le 2) u₁,
      H1D.derivL2CLM_coeFn hlo hlt 2 0 (Nat.zero_le 2) u₂,
      ae_restrict_mem hE_meas] with y h1 h2 hy
    rw [h1, h2, h y hy]
  refine ⟨A_f, B_f, hAf_pos, hBf_pos, hf_hm3_unif, ?_⟩
  intro K hK_ge
  have hK_32 : 3 * N / 2 ≤ K := (le_max_left _ _).trans hK_ge
  have hK1 : 1 ≤ K := (le_max_right _ _).trans hK_ge
  obtain ⟨U, M_B, hU_eq, hMB_nn, hG0_m, hG0_mild, hGB_all⟩ :=
    mildSol_to_mode0_and_band_mild hP (K := K) hN hse (f := f) (G_s := G_s) (B_f := B_f) (M_G := M_G)
      hBf_pos.le hMG_nn hf_c hf_hm2_unif hf_cont2 hGs_c hGs_bd hGs_m hmild_pt
  obtain ⟨liftMap, _, hlift_syn, hlift_supp⟩ := hLiftGal hL_lift hLv hT hN hAp hK_32
  obtain ⟨C_synK, hCsynK, hSynK⟩ := exists_fullGalSynth_hmLe_bound (K := K) (r := 2) hP hN (by omega)
  let U_lift : FullGalH S.P.lo S.P.hi K 2 := liftMap α β
  have hU_se : U ⟨se, left_mem_Icc.mpr hse⟩ = U_lift := by
    rw [hU_eq]
    have hsyn_c : ContinuousOn (fullGalSynth N K 2 U_lift) (univ ×ˢ S.P.E) :=
      fullGalSynth_continuousOn hP (by omega) U_lift
    have hsyn_hm : HmLe (N : ℝ) S.P 2 (fullGalSynth N K 2 U_lift) (C_synK * ‖U_lift‖) := hSynK U_lift
    have heq_proj : fullGalProj S.P.lo S.P.hi N K 2 (f se) =
        fullGalProj S.P.lo S.P.hi N K 2 (fullGalSynth N K 2 U_lift) := by
      obtain ⟨he0_1, hecs_1, _, _⟩ := hExt2 (K := K) hN hBf_pos.le (hf_c se (left_mem_Icc.mpr hse))
        (hf_hm2_unif se (left_mem_Icc.mpr hse))
      obtain ⟨he0_2, hecs_2, _, _⟩ := hExt2 (K := K) hN (mul_nonneg hCsynK.le (norm_nonneg _)) hsyn_c hsyn_hm
      have h0_eq : (fullGalProj S.P.lo S.P.hi N K 2 (f se)).1 =
          (fullGalProj S.P.lo S.P.hi N K 2 (fullGalSynth N K 2 U_lift)).1 :=
        hcomp_eq fun y hy => by
          rw [he0_1 y hy, he0_2 y hy]; unfold fMode0Raw
          congr 1; exact intervalIntegral.integral_congr fun x _ => by rw [hf_init (x, y) hy, hlift_syn α β (x, y) hy]
      have hpi_eq : (fullGalProj S.P.lo S.P.hi N K 2 (f se)).2 =
          (fullGalProj S.P.lo S.P.hi N K 2 (fullGalSynth N K 2 U_lift)).2 := by
        funext n; apply Prod.ext
        · exact hcomp_eq fun y hy => by
            rw [(hecs_1 n y hy).1, (hecs_2 n y hy).1]; unfold fModeCosRaw
            congr 1; exact intervalIntegral.integral_congr fun x _ => by rw [hf_init (x, y) hy, hlift_syn α β (x, y) hy]
        · exact hcomp_eq fun y hy => by
            rw [(hecs_1 n y hy).2, (hecs_2 n y hy).2]; unfold fModeSinRaw
            congr 1; exact intervalIntegral.integral_congr fun x _ => by rw [hf_init (x, y) hy, hlift_syn α β (x, y) hy]
      exact Prod.ext h0_eq hpi_eq
    rw [heq_proj]; exact fullGalProj_fullGalSynth hP hN (by omega) U_lift
  have hProj0 : ProjEq S lamf N Ap (fullGalSynth N K 2 (U ⟨0, right_mem_Icc.mpr hse⟩)) (fun _ => 0) (fun _ => 0) := by
    have hAp_sub : Ap ⊆ Finset.Icc 1 K := fun n hn => by
      have hn1 : 1 ≤ n := ((hAp n).1 hn).1
      have h2n := apOK_le_three_halves hS hN hLpos hlamf_ge hn1 ((hAp n).1 hn).2.le
      exact Finset.mem_Icc.2 ⟨hn1, by omega⟩
    have hproj_one : ∀ (g : ℝ × ℝ → ℝ) (Ag : ℝ), 0 ≤ Ag → ContinuousOn g (univ ×ˢ S.P.E) →
        HmLe (N : ℝ) S.P 2 g Ag → ProjEq S lamf N Ap g (fun _ => 0) (fun _ => 0) →
        ProjEq S lamf N Ap (fullGalSynth N K 2 (fullGalProj S.P.lo S.P.hi N K 2 g)) (fun _ => 0) (fun _ => 0) := by
      intro g Ag hAg hg_c hg_hm hpg n hn
      have hmem : n ∈ Finset.Icc 1 K := hAp_sub hn
      obtain ⟨_, hecs_g, _, _⟩ := hExt2 (K := K) hN hAg hg_c hg_hm
      have hf_eq : ∀ y ∈ S.P.E,
          fcos N n (fullGalSynth N K 2 (fullGalProj S.P.lo S.P.hi N K 2 g)) y = fcos N n g y ∧
          fsin N n (fullGalSynth N K 2 (fullGalProj S.P.lo S.P.hi N K 2 g)) y = fsin N n g y := fun y hy => by
        have h1 := fullGalProj_fullGalSynth hP hN (by omega) (fullGalProj S.P.lo S.P.hi N K 2 g)
        obtain ⟨_, hecs_s, _, _⟩ := hExt2 (K := K) hN (mul_nonneg hCsynK.le (norm_nonneg _))
          (fullGalSynth_continuousOn hP (by omega) _) (hSynK (fullGalProj S.P.lo S.P.hi N K 2 g))
        have hcs := hecs_s ⟨n, hmem⟩ y hy
        rw [h1] at hcs
        exact ⟨hcs.1.symm.trans (hecs_g ⟨n, hmem⟩ y hy).1, hcs.2.symm.trans (hecs_g ⟨n, hmem⟩ y hy).2⟩
      have hpP : ∀ (Pv : ℝ → ℝ) (a b : ℝ → ℝ), (∀ y ∈ S.P.E, a y = b y) → S.pairP Pv a = S.pairP Pv b :=
        fun Pv a b hab => setIntegral_congr_fun hE_meas fun y hy => by rw [hab y hy]
      have hpQ : ∀ (q' : ℝ → ℝ) (a b : ℝ → ℝ), (∀ y ∈ S.P.E, a y = b y) → S.pairQ q' a = S.pairQ q' b :=
        fun q' a b hab => setIntegral_congr_fun hE_meas fun y hy => by rw [hab y hy]
      obtain ⟨hre, him⟩ := hpg n hn
      constructor
      · unfold Shear.growRe; rw [hpP _ _ _ (fun y hy => (hf_eq y hy).1), hpQ _ _ _ (fun y hy => (hf_eq y hy).2)]; exact hre
      · unfold Shear.growIm; rw [hpP _ _ _ (fun y hy => (hf_eq y hy).2), hpQ _ _ _ (fun y hy => (hf_eq y hy).1)]; exact him
    have hp1 := hproj_one (f₁ 0) (|A₁_s| * Ω 0) (mul_nonneg (abs_nonneg _) (hΩ_pos 0).le)
      (hsol₁.src.cont 0 (right_mem_Icc.mpr hse)) (hmLeRaw_mono_order (by omega) (hf1_hm 0 (right_mem_Icc.mpr hse))) hsol₁.final
    have hp2 := hproj_one (f₂ 0) (|A₂_s| * Ω 0) (mul_nonneg (abs_nonneg _) (hΩ_pos 0).le)
      (hsol₂.src.cont 0 (right_mem_Icc.mpr hse)) (hmLeRaw_mono_order (by omega) (hf2_hm 0 (right_mem_Icc.mpr hse))) hsol₂.final
    have hU0_eq : U ⟨0, right_mem_Icc.mpr hse⟩ =
        fullGalProj S.P.lo S.P.hi N K 2 (f₁ 0) + (-1 : ℝ) • fullGalProj S.P.lo S.P.hi N K 2 (f₂ 0) := by
      rw [hU_eq]
      have heq_f : f 0 = fun p => f₁ 0 p + (-1 : ℝ) * f₂ 0 p := funext fun p => by dsimp only [f]; ring
      rw [heq_f]
      exact fullGalProj_add_smul hP hN (by omega) (mul_nonneg (abs_nonneg _) (hΩ_pos 0).le)
        (mul_nonneg (abs_nonneg _) (hΩ_pos 0).le)
        (hsol₁.src.cont 0 (right_mem_Icc.mpr hse)) (hsol₂.src.cont 0 (right_mem_Icc.mpr hse))
        (hmLeRaw_mono_order (by omega) (hf1_hm 0 (right_mem_Icc.mpr hse)))
        (hmLeRaw_mono_order (by omega) (hf2_hm 0 (right_mem_Icc.mpr hse))) (-1)
    intro n hn
    have hcrit_ex : ∃ z qk Pk, S.IsCritical (lamf * (n : ℝ) / (N : ℝ)) 0 z qk Pk := by
      by_contra hno
      have hz0 : S.zOf (lamf * (n : ℝ) / (N : ℝ)) 0 = 0 := by
        unfold Shear.zOf; exact dite_eq_right_iff.2 fun h => absurd h hno
      have hs0 : S.sigma (lamf * (n : ℝ) / (N : ℝ)) 0 = 0 := by unfold Shear.sigma; rw [hz0, mul_zero]
      have hgt := ((hAp n).1 hn).2
      have hh_pos : 0 < lv.h lamf := by unfold Level.h; positivity
      linarith
    have hcr : S.IsCritical (lamf * (n : ℝ) / (N : ℝ)) 0
        (S.zOf (lamf * (n : ℝ) / (N : ℝ)) 0) (S.qOf (lamf * (n : ℝ) / (N : ℝ)) 0)
        (S.pOf (lamf * (n : ℝ) / (N : ℝ)) 0) := S.isCritical_choice _ _ hcrit_ex
    have hlin := fun (W : FullGalH S.P.lo S.P.hi K 2) =>
      growCoordCLM_fullGalToModeVec_eq_growReIm hS hN (by omega) Ap hAp_sub W ⟨n, hn⟩ hlamf_pos hcr
    have h1 := hlin (fullGalProj S.P.lo S.P.hi N K 2 (f₁ 0))
    have h2 := hlin (fullGalProj S.P.lo S.P.hi N K 2 (f₂ 0))
    have h0 := hlin (U ⟨0, right_mem_Icc.mpr hse⟩)
    dsimp only at h1 h2 h0
    rw [(hp1 n hn).1, (hp1 n hn).2, neg_zero] at h1
    rw [(hp2 n hn).1, (hp2 n hn).2, neg_zero] at h2
    have hpair_eq : toPair12CLM hP (fullGalToModeVec hP K 2 Ap hAp_sub (U ⟨0, right_mem_Icc.mpr hse⟩) ⟨n, hn⟩) =
        toPair12CLM hP (fullGalToModeVec hP K 2 Ap hAp_sub (fullGalProj S.P.lo S.P.hi N K 2 (f₁ 0)) ⟨n, hn⟩) +
        (-1 : ℝ) • toPair12CLM hP (fullGalToModeVec hP K 2 Ap hAp_sub (fullGalProj S.P.lo S.P.hi N K 2 (f₂ 0)) ⟨n, hn⟩) := by
      have hm : fullGalToModeVec hP K 2 Ap hAp_sub (U ⟨0, right_mem_Icc.mpr hse⟩) ⟨n, hn⟩ =
          fullGalToModeVec hP K 2 Ap hAp_sub (fullGalProj S.P.lo S.P.hi N K 2 (f₁ 0)) ⟨n, hn⟩ +
          (-1 : ℝ) • fullGalToModeVec hP K 2 Ap hAp_sub (fullGalProj S.P.lo S.P.hi N K 2 (f₂ 0)) ⟨n, hn⟩ := by
        rw [hU0_eq, map_add, map_smul]; rfl
      rw [hm, map_add, map_smul]
    have hcomb1 : growCoordCLM hcr (toPair12CLM hP (fullGalToModeVec hP K 2 Ap hAp_sub (U ⟨0, right_mem_Icc.mpr hse⟩) ⟨n, hn⟩)).ofLp.1 = 0 := by
      have hp1_eq : (toPair12CLM hP (fullGalToModeVec hP K 2 Ap hAp_sub (U ⟨0, right_mem_Icc.mpr hse⟩) ⟨n, hn⟩)).ofLp.1 =
          (toPair12CLM hP (fullGalToModeVec hP K 2 Ap hAp_sub (fullGalProj S.P.lo S.P.hi N K 2 (f₁ 0)) ⟨n, hn⟩)).ofLp.1 +
          (-1 : ℝ) • (toPair12CLM hP (fullGalToModeVec hP K 2 Ap hAp_sub (fullGalProj S.P.lo S.P.hi N K 2 (f₂ 0)) ⟨n, hn⟩)).ofLp.1 := by
        rw [hpair_eq]; rfl
      rw [hp1_eq, map_add, map_smul, h1.1, h2.1]; simp
    have hcomb2 : growCoordCLM hcr (toPair12CLM hP (fullGalToModeVec hP K 2 Ap hAp_sub (U ⟨0, right_mem_Icc.mpr hse⟩) ⟨n, hn⟩)).ofLp.2 = 0 := by
      have hp2_eq : (toPair12CLM hP (fullGalToModeVec hP K 2 Ap hAp_sub (U ⟨0, right_mem_Icc.mpr hse⟩) ⟨n, hn⟩)).ofLp.2 =
          (toPair12CLM hP (fullGalToModeVec hP K 2 Ap hAp_sub (fullGalProj S.P.lo S.P.hi N K 2 (f₁ 0)) ⟨n, hn⟩)).ofLp.2 +
          (-1 : ℝ) • (toPair12CLM hP (fullGalToModeVec hP K 2 Ap hAp_sub (fullGalProj S.P.lo S.P.hi N K 2 (f₂ 0)) ⟨n, hn⟩)).ofLp.2 := by
        rw [hpair_eq]; rfl
      rw [hp2_eq, map_add, map_smul, h1.2, h2.2]; simp
    exact ⟨by linarith [h0.2, hcomb2], by linarith [h0.1, hcomb1]⟩
  let f_tail : ℝ → ℝ × ℝ → ℝ := fun τ p => f τ p - fullGalSynth N K 2 (fullGalProj S.P.lo S.P.hi N K 2 (f τ)) p
  let F_tail : ℝ → ℝ × ℝ → ℝ := fun τ p =>
    -(cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) p + rf.cr τ p) * dxFn (f_tail τ) p +
    R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) (f_tail τ) p
  have hFtail_ok : ∀ τ ∈ J, ContinuousOn (F_tail τ) (univ ×ˢ S.P.E) ∧
      HmLe (N : ℝ) S.P 0 (wtdFn S.P (F_tail τ)) ((C_u * √(N : ℝ) * ((N : ℝ) / (K : ℝ)) * A_f) * Ω τ) := fun τ hτ => by
    have h := hUniqTail hL_u hLv hT hN hK1 hε0 hε28 hOK hτ (mul_nonneg hAf_pos.le (hΩ_pos τ).le)
      (hf_per τ hτ) (hf_c τ hτ) (hf_hm4 τ hτ)
    have hnn : 0 ≤ C_u * √(N : ℝ) * ((N : ℝ) / (K : ℝ)) * (A_f * Ω τ) :=
      mul_nonneg (mul_nonneg (mul_nonneg hCu_pos.le (Real.sqrt_nonneg _)) (div_nonneg hNpos.le (Nat.cast_nonneg _)))
        (mul_nonneg hAf_pos.le (hΩ_pos τ).le)
    exact ⟨h.1, hmLeRaw_mono_bound hnn (by ring_nf; exact le_rfl) h.2⟩
  let g₀ : ℝ → L2E S.P.lo S.P.hi := fun τ =>
    if hτ : τ ∈ J then modeProj0 hP hN (hGs_c τ hτ) else 0
  let g_B : ∀ (B : Finset ℕ), B ⊆ Finset.Icc 1 K → ℝ → ModeVec S.P B := fun B hB τ =>
    (if hτ : τ ∈ J then modeProjB hP hN B (hGs_c τ hτ) else 0) -
    bandFlatOpCLM hS hN hlamf_pos B hB (fullGalToModeVec hP K 2 B hB (U (Set.projIcc se 0 hse τ)))
  obtain ⟨M_U0, hMU0⟩ := isCompact_univ.exists_bound_of_continuousOn U.continuous.continuousOn
  let M_U : ℝ := max M_U0 0
  let M_H : ℝ := M_B + ‖bandFlatOpCLM hS hN hlamf_pos (Finset.Icc 1 K) subset_rfl‖ *
    ‖fullGalToModeVec hP K 2 (Finset.Icc 1 K) subset_rfl‖ * M_U
  have hMH_nn : 0 ≤ M_H := by dsimp only [M_H, M_U]; positivity
  have hgB_props : ∀ (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K),
      AEStronglyMeasurable (g_B B hB) (volume.restrict J) ∧
      (∀ τ ∈ J, ‖g_B B hB τ‖ ≤ M_H) ∧
      ∀ s : J, fullGalToModeVec hP K 2 B hB (U s) =
        (fullGalToModeVec hP K 2 B hB 0 + fullGalToModeVec hP K 2 B hB U_lift) +
          ∫ τ in se..(s : ℝ),
            (bandFlatOpCLM hS hN hlamf_pos B hB (fullGalToModeVec hP K 2 B hB (U (Set.projIcc se 0 hse τ))) +
              g_B B hB τ) := by
    intro B hB
    obtain ⟨hGB_m, hGB_bd, hGB_mild⟩ := hGB_all B hB
    have hflat_cont : Continuous (fun τ : ℝ =>
        bandFlatOpCLM hS hN hlamf_pos B hB (fullGalToModeVec hP K 2 B hB (U (Set.projIcc se 0 hse τ)))) :=
      (bandFlatOpCLM hS hN hlamf_pos B hB).continuous.comp
        ((fullGalToModeVec hP K 2 B hB).continuous.comp (U.continuous.comp continuous_projIcc))
    have : SecondCountableTopologyEither ℝ (ModeVec S.P B) := ⟨Or.inl inferInstance⟩
    refine ⟨hGB_m.sub hflat_cont.aestronglyMeasurable, fun τ hτ => ?_, fun s => ?_⟩
    · have hnorm_sub : ‖bandFlatOpCLM hS hN hlamf_pos B hB (fullGalToModeVec hP K 2 B hB (U (Set.projIcc se 0 hse τ)))‖ ≤
          ‖bandFlatOpCLM hS hN hlamf_pos (Finset.Icc 1 K) subset_rfl
            (fullGalToModeVec hP K 2 (Finset.Icc 1 K) subset_rfl (U (Set.projIcc se 0 hse τ)))‖ := by
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        have h1 : (∑ n : B, ‖bandFlatOpCLM hS hN hlamf_pos B hB (fullGalToModeVec hP K 2 B hB (U (Set.projIcc se 0 hse τ))) n‖ ^ 2) =
            ∑ n ∈ B, ‖if h : n ∈ Finset.Icc 1 K then
              bandFlatOpCLM hS hN hlamf_pos (Finset.Icc 1 K) subset_rfl
                (fullGalToModeVec hP K 2 (Finset.Icc 1 K) subset_rfl (U (Set.projIcc se 0 hse τ))) ⟨n, h⟩ else 0‖ ^ 2 := by
          rw [← Finset.sum_coe_sort B]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [dite_eq_left (hB n.2)]; rfl
        have h2 : (∑ n : Finset.Icc 1 K, ‖bandFlatOpCLM hS hN hlamf_pos (Finset.Icc 1 K) subset_rfl
              (fullGalToModeVec hP K 2 (Finset.Icc 1 K) subset_rfl (U (Set.projIcc se 0 hse τ))) n‖ ^ 2) =
            ∑ n ∈ Finset.Icc 1 K, ‖if h : n ∈ Finset.Icc 1 K then
              bandFlatOpCLM hS hN hlamf_pos (Finset.Icc 1 K) subset_rfl
                (fullGalToModeVec hP K 2 (Finset.Icc 1 K) subset_rfl (U (Set.projIcc se 0 hse τ))) ⟨n, h⟩ else 0‖ ^ 2 := by
          rw [← Finset.sum_coe_sort (Finset.Icc 1 K)]
          refine Finset.sum_congr rfl fun n _ => by rw [dite_eq_left n.2]
        rw [h1, h2]
        exact Finset.sum_le_sum_of_subset_of_nonneg hB fun _ _ _ => sq_nonneg _
      have hfull_bd : ‖bandFlatOpCLM hS hN hlamf_pos (Finset.Icc 1 K) subset_rfl
          (fullGalToModeVec hP K 2 (Finset.Icc 1 K) subset_rfl (U (Set.projIcc se 0 hse τ)))‖ ≤
          ‖bandFlatOpCLM hS hN hlamf_pos (Finset.Icc 1 K) subset_rfl‖ *
            ‖fullGalToModeVec hP K 2 (Finset.Icc 1 K) subset_rfl‖ * M_U := by
        calc _ ≤ ‖bandFlatOpCLM hS hN hlamf_pos (Finset.Icc 1 K) subset_rfl‖ *
              ‖fullGalToModeVec hP K 2 (Finset.Icc 1 K) subset_rfl (U (Set.projIcc se 0 hse τ))‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖bandFlatOpCLM hS hN hlamf_pos (Finset.Icc 1 K) subset_rfl‖ *
              (‖fullGalToModeVec hP K 2 (Finset.Icc 1 K) subset_rfl‖ * ‖U (Set.projIcc se 0 hse τ)‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ ‖bandFlatOpCLM hS hN hlamf_pos (Finset.Icc 1 K) subset_rfl‖ *
              (‖fullGalToModeVec hP K 2 (Finset.Icc 1 K) subset_rfl‖ * M_U) := by
            gcongr; exact (hMU0 _ trivial).trans (le_max_left _ _)
          _ = _ := by ring
      calc ‖g_B B hB τ‖ ≤ ‖(if hτ' : τ ∈ J then modeProjB hP hN B (hGs_c τ hτ') else 0)‖ +
            ‖bandFlatOpCLM hS hN hlamf_pos B hB (fullGalToModeVec hP K 2 B hB (U (Set.projIcc se 0 hse τ)))‖ :=
          norm_sub_le _ _
        _ ≤ M_B + ‖bandFlatOpCLM hS hN hlamf_pos (Finset.Icc 1 K) subset_rfl‖ *
            ‖fullGalToModeVec hP K 2 (Finset.Icc 1 K) subset_rfl‖ * M_U :=
          add_le_add (hGB_bd τ hτ) (hnorm_sub.trans hfull_bd)
    · rw [map_zero, zero_add, ← hU_se]
      have hadd_cancel : ∀ τ, bandFlatOpCLM hS hN hlamf_pos B hB (fullGalToModeVec hP K 2 B hB (U (Set.projIcc se 0 hse τ))) +
          g_B B hB τ = (if hτ' : τ ∈ J then modeProjB hP hN B (hGs_c τ hτ') else 0) := fun τ => by
        dsimp only [g_B]; abel
      simp_rw [hadd_cancel]; exact hGB_mild s
  have hmatch : ∀ τ ∈ J,
      let Uτ := U (Set.projIcc se 0 hse τ)
      let fτ := fullGalSynth N K 2 Uτ
      let rem_full : ℝ × ℝ → ℝ := fun p =>
        -(cSmOp ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) p + rf.cr τ p) * dxFn fτ p +
          R0Op ϱ rf.k S.P lamf (rf.lam τ) (rf.Bhat τ) (rf.Φ τ) (rf.Z τ) fτ p + F_tail τ p
      ∀ (hrem_c : ContinuousOn rem_full (univ ×ˢ S.P.E)),
        g₀ τ = modeProj0 hP hN hrem_c ∧
        ∀ (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 K), g_B B hB τ = modeProjB hP hN B hrem_c := by
    intro τ hτ Uτ fτ rem_full hrem_c
    have hproj_τ : (Set.projIcc se 0 hse τ : ℝ) = τ := congrArg Subtype.val (Set.projIcc_of_mem hse hτ)
    have hUτ_eq : Uτ = fullGalProj S.P.lo S.P.hi N K 2 (f τ) := by
      dsimp only [Uτ]; rw [hU_eq, hproj_τ]
    have hfτ_eq : fτ = fullGalSynth N K 2 (fullGalProj S.P.lo S.P.hi N K 2 (f τ)) := by
      dsimp only [fτ]; rw [hUτ_eq]
    have hfτ_per : PerX (N : ℝ) fτ := fullGalSynth_perX hN Uτ
    have hfτ_cd1 : ContDiffOn ℝ (1 : ℕ) fτ (univ ×ˢ S.P.E) :=
      (fullGalSynth_contDiffOn (N := N) hP (by omega) Uτ).of_le (Nat.cast_le.2 (by omega : 1 ≤ 2 - 1))
    have hftail_per : PerX (N : ℝ) (f_tail τ) := fun p => by
      dsimp only [f_tail]; rw [hf_per τ hτ p, fullGalSynth_perX hN _ p]
    have hftail_cd1 : ContDiffOn ℝ (1 : ℕ) (f_tail τ) (univ ×ˢ S.P.E) :=
      (hf_cd1 τ hτ).sub (by rw [← hfτ_eq]; exact hfτ_cd1)
    have hftail_modes0 : ∀ y ∈ S.P.E, fMode0Raw N (f_tail τ) y = 0 ∧
        ∀ n ∈ Finset.Icc 1 K, fModeCosRaw N n (f_tail τ) y = 0 ∧ fModeSinRaw N n (f_tail τ) y = 0 := by
      obtain ⟨he0_f, hecs_f, _, _⟩ := hExt2 (K := K) hN hBf_pos.le (hf_c τ hτ) (hf_hm2_unif τ hτ)
      obtain ⟨he0_s, hecs_s, _, _⟩ := hExt2 (K := K) hN (mul_nonneg hCsynK.le (norm_nonneg _))
        (fullGalSynth_continuousOn hP (by omega) Uτ) (hSynK Uτ)
      have hproj_s := fullGalProj_fullGalSynth hP hN (by omega) Uτ
      intro y hy
      have h1_c : Continuous (fun x => f τ (x, y)) :=
        continuousOn_univ.1 ((hf_c τ hτ).comp ((continuous_id.prodMk continuous_const).continuousOn (s := univ)) fun x _ => ⟨trivial, hy⟩)
      have h2_c : Continuous (fun x => fullGalSynth N K 2 (fullGalProj S.P.lo S.P.hi N K 2 (f τ)) (x, y)) :=
        continuousOn_univ.1 ((fullGalSynth_continuousOn hP (by omega) _).comp
          ((continuous_id.prodMk continuous_const).continuousOn (s := univ)) fun x _ => ⟨trivial, hy⟩)
      constructor
      · unfold fMode0Raw; dsimp only [f_tail]
        rw [intervalIntegral.integral_sub (h1_c.intervalIntegrable _ _) (h2_c.intervalIntegrable _ _)]
        have h0_s := he0_s y hy; rw [hproj_s, hUτ_eq] at h0_s
        have heq0 : fMode0Raw N (f τ) y = fMode0Raw N (fullGalSynth N K 2 (fullGalProj S.P.lo S.P.hi N K 2 (f τ))) y := by
          rw [← he0_f y hy, h0_s]
        unfold fMode0Raw at heq0
        have h2piN_ne : (2 * π * (N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (by positivity)
        have hint_eq := mul_left_cancel₀ h2piN_ne heq0
        rw [hint_eq, sub_self, mul_zero]
      · intro n hn
        have hc_s := (hecs_s ⟨n, hn⟩ y hy).1; rw [hproj_s, hUτ_eq] at hc_s
        have hs_s := (hecs_s ⟨n, hn⟩ y hy).2; rw [hproj_s, hUτ_eq] at hs_s
        have hpiN_ne : (π * (N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (by positivity)
        constructor
        · unfold fModeCosRaw; dsimp only [f_tail]
          have hsub : (fun x => (f τ (x, y) - fullGalSynth N K 2 (fullGalProj S.P.lo S.P.hi N K 2 (f τ)) (x, y)) *
              cos ((n : ℝ) * x / (N : ℝ))) =
              fun x => f τ (x, y) * cos ((n : ℝ) * x / (N : ℝ)) -
                fullGalSynth N K 2 (fullGalProj S.P.lo S.P.hi N K 2 (f τ)) (x, y) * cos ((n : ℝ) * x / (N : ℝ)) :=
            funext fun x => by ring
          have hi1 : IntervalIntegrable (fun x => f τ (x, y) * cos ((n : ℝ) * x / (N : ℝ))) volume 0 (2 * π * (N : ℝ)) :=
            (show Continuous (fun x => f τ (x, y) * cos ((n : ℝ) * x / (N : ℝ))) from h1_c.mul (by fun_prop)).intervalIntegrable _ _
          have hi2 : IntervalIntegrable (fun x => fullGalSynth N K 2 (fullGalProj S.P.lo S.P.hi N K 2 (f τ)) (x, y) * cos ((n : ℝ) * x / (N : ℝ))) volume 0 (2 * π * (N : ℝ)) :=
            (show Continuous (fun x => fullGalSynth N K 2 (fullGalProj S.P.lo S.P.hi N K 2 (f τ)) (x, y) * cos ((n : ℝ) * x / (N : ℝ))) from h2_c.mul (by fun_prop)).intervalIntegrable _ _
          rw [hsub, intervalIntegral.integral_sub hi1 hi2]
          have heqc : fModeCosRaw N n (f τ) y = fModeCosRaw N n (fullGalSynth N K 2 (fullGalProj S.P.lo S.P.hi N K 2 (f τ))) y := by
            rw [← (hecs_f ⟨n, hn⟩ y hy).1, hc_s]
          unfold fModeCosRaw at heqc
          rw [mul_left_cancel₀ hpiN_ne heqc, sub_self, mul_zero]
        · unfold fModeSinRaw; dsimp only [f_tail]
          have hsub : (fun x => (f τ (x, y) - fullGalSynth N K 2 (fullGalProj S.P.lo S.P.hi N K 2 (f τ)) (x, y)) *
              sin ((n : ℝ) * x / (N : ℝ))) =
              fun x => f τ (x, y) * sin ((n : ℝ) * x / (N : ℝ)) -
                fullGalSynth N K 2 (fullGalProj S.P.lo S.P.hi N K 2 (f τ)) (x, y) * sin ((n : ℝ) * x / (N : ℝ)) :=
            funext fun x => by ring
          have hi1 : IntervalIntegrable (fun x => f τ (x, y) * sin ((n : ℝ) * x / (N : ℝ))) volume 0 (2 * π * (N : ℝ)) :=
            (show Continuous (fun x => f τ (x, y) * sin ((n : ℝ) * x / (N : ℝ))) from h1_c.mul (by fun_prop)).intervalIntegrable _ _
          have hi2 : IntervalIntegrable (fun x => fullGalSynth N K 2 (fullGalProj S.P.lo S.P.hi N K 2 (f τ)) (x, y) * sin ((n : ℝ) * x / (N : ℝ))) volume 0 (2 * π * (N : ℝ)) :=
            (show Continuous (fun x => fullGalSynth N K 2 (fullGalProj S.P.lo S.P.hi N K 2 (f τ)) (x, y) * sin ((n : ℝ) * x / (N : ℝ))) from h2_c.mul (by fun_prop)).intervalIntegrable _ _
          rw [hsub, intervalIntegral.integral_sub hi1 hi2]
          have heqs : fModeSinRaw N n (f τ) y = fModeSinRaw N n (fullGalSynth N K 2 (fullGalProj S.P.lo S.P.hi N K 2 (f τ))) y := by
            rw [← (hecs_f ⟨n, hn⟩ y hy).2, hs_s]
          unfold fModeSinRaw at heqs
          rw [mul_left_cancel₀ hpiN_ne heqs, sub_self, mul_zero]
    have hG_split : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        G_s τ p = flatL ϱ S.P lamf 0 fτ p + flatL ϱ S.P lamf 0 (f_tail τ) p + rem_full p := by
      intro p hp
      obtain ⟨hlam_r, hk_r, Zs, hZ_eq, hZs_per, hZs_cm⟩ := hRefAt τ hτ
      have hdx_add : dxFn (f τ) p = dxFn fτ p + dxFn (f_tail τ) p := by
        unfold dxFn
        have hd1 : DifferentiableAt ℝ (fun t => fτ (t, p.2)) p.1 :=
          (contDiff_one_iff_deriv.1 (contDiffOn_univ.1 (hfτ_cd1.comp
            (contDiff_id.prodMk contDiff_const).contDiffOn fun t _ => ⟨trivial, hp⟩))).1 p.1
        have hd2 : DifferentiableAt ℝ (fun t => f_tail τ (t, p.2)) p.1 :=
          (contDiff_one_iff_deriv.1 (contDiffOn_univ.1 (hftail_cd1.comp
            (contDiff_id.prodMk contDiff_const).contDiffOn fun t _ => ⟨trivial, hp⟩))).1 p.1
        have hfeq : (fun t => f τ (t, p.2)) = fun t => fτ (t, p.2) + f_tail τ (t, p.2) :=
          funext fun t => by dsimp only [f_tail]; rw [← hfτ_eq]; ring
        rw [hfeq]; exact (hd1.hasDerivAt.add hd2.hasDerivAt).deriv
      have hq1_per : PerX (N : ℝ) (fun r => S.P.p r.2 * fτ r) := fun r => by dsimp; rw [hfτ_per r]
      have hq2_per : PerX (N : ℝ) (fun r => S.P.p r.2 * f_tail τ r) := fun r => by dsimp; rw [hftail_per r]
      have hq1_cd : ContDiffOn ℝ (1 : ℕ) (fun r => S.P.p r.2 * fτ r) (univ ×ˢ S.P.E) :=
        ((hp_sm.comp contDiff_snd).of_le (by simp)).contDiffOn.mul hfτ_cd1
      have hq2_cd : ContDiffOn ℝ (1 : ℕ) (fun r => S.P.p r.2 * f_tail τ r) (univ ×ˢ S.P.E) :=
        ((hp_sm.comp contDiff_snd).of_le (by simp)).contDiffOn.mul hftail_cd1
      have hq_sum : (fun r => S.P.p r.2 * fτ r + (1 : ℝ) * (S.P.p r.2 * f_tail τ r)) =
          (fun r => S.P.p r.2 * f τ r) := funext fun r => by dsimp only [f_tail]; rw [← hfτ_eq]; ring
      have hdxT_z : dxT ϱ rf.k (rf.lam τ) S.P (rf.Z τ) (fun r => S.P.p r.2 * f τ r) p =
          dxT ϱ rf.k (rf.lam τ) S.P (rf.Z τ) (fun r => S.P.p r.2 * fτ r) p +
          dxT ϱ rf.k (rf.lam τ) S.P (rf.Z τ) (fun r => S.P.p r.2 * f_tail τ r) p := by
        have h := hDxAdd (t := (1 : ℝ)) hN (kindOK_mono_hl hd_ge hk_r) hlam_r hZ_eq hZs_per (by positivity)
          (hL_eps.trans (min_le_left _ _))
          (cmLe_of_le (by omega) hZs_cm) hq1_per hq1_cd hq2_per hq2_cd p hp
        rw [hq_sum, one_mul] at h; exact h
      have hdxT_0 : dxT ϱ none lamf S.P (fun _ => 0) (fun r => S.P.p r.2 * f τ r) p =
          dxT ϱ none lamf S.P (fun _ => 0) (fun r => S.P.p r.2 * fτ r) p +
          dxT ϱ none lamf S.P (fun _ => 0) (fun r => S.P.p r.2 * f_tail τ r) p := by
        have h := hDxAdd (k := none) (t := (1 : ℝ)) hN trivial hlamf_rng (fun _ _ => rfl) (fun _ => rfl) le_rfl hε_add.le
          (cmLe_zero_fun S.P 2) hq1_per hq1_cd hq2_per hq2_cd p hp
        rw [hq_sum, one_mul] at h; exact h
      have hdf : DifferentiableAt ℝ (fun t => f τ (t, p.2)) p.1 :=
        (contDiff_one_iff_deriv.1 (contDiffOn_univ.1 ((hf_cd1 τ hτ).comp
          (contDiff_id.prodMk contDiff_const).contDiffOn fun t _ => ⟨trivial, hp⟩))).1 p.1
      have hd := lateRHSFn_decomp_unweighted ϱ hS rf.k lamf rf.lam rf.Bhat rf.Φ rf.Z rf.cr (fun _ _ => 0) τ (f τ) p
        (hA_diff τ hτ p hp) hdf
      have hfeq_p : f τ p = fτ p + f_tail τ p := by dsimp only [f_tail]; rw [← hfτ_eq]; ring
      dsimp only [G_s, rem_full, F_tail]; rw [hd, flatL_eq_unweighted ϱ hS lamf (f τ) p,
        flatL_eq_unweighted ϱ hS lamf fτ p, flatL_eq_unweighted ϱ hS lamf (f_tail τ) p]
      unfold R0Op; rw [hdx_add, hdxT_z, hdxT_0, hfeq_p]; ring
    have hflat_fτ_c : ContinuousOn (flatL ϱ S.P lamf 0 fτ) (univ ×ˢ S.P.E) := by
      have h1 : ContinuousOn (fullGalSynth N K 2 (fullGalFlatOp hS N K 2 hN hlamf_pos 0 Uτ)) (univ ×ˢ S.P.E) :=
        fullGalSynth_continuousOn hP (by omega) _
      exact h1.congr fun p hp => flatL_fullGalSynth ϱ hS hN (by omega) hlamf_pos 0 Uτ hp.2
    have hflat_tail_c : ContinuousOn (flatL ϱ S.P lamf 0 (f_tail τ)) (univ ×ˢ S.P.E) := by
      have hq2_per : PerX (N : ℝ) (fun r => S.P.p r.2 * f_tail τ r) := fun r => by dsimp; rw [hftail_per r]
      have hq2_cd : ContDiffOn ℝ (1 : ℕ) (fun r => S.P.p r.2 * f_tail τ r) (univ ×ˢ S.P.E) :=
        ((hp_sm.comp contDiff_snd).of_le (by simp)).contDiffOn.mul hftail_cd1
      have h1 := hDxC (k := none) hN trivial hlamf_rng (fun _ _ => rfl) (fun _ => rfl) le_rfl hε_dxC.le
        (cmLe_zero_fun S.P 2) hq2_per hq2_cd
      have hc : ContinuousOn (fun p => -(lamf * stripU S.P p.2 * dxFn (f_tail τ) p) +
          lamf * dxT ϱ none lamf S.P (fun _ => 0) (fun r => S.P.p r.2 * f_tail τ r) p) (univ ×ˢ S.P.E) :=
        ((continuousOn_const.mul ((stripU_contDiff hP).continuous.comp continuous_snd).continuousOn).mul
          (continuousOn_dxFn_of_contDiffOn hP hftail_cd1)).neg.add (continuousOn_const.mul h1)
      exact hc.congr fun p _ => flatL_eq_unweighted ϱ hS lamf (f_tail τ) p
    have htail_0 := flatL_tail_modes_zero ϱ hS hN hlamf_pos hftail_per hftail_cd1 hftail_modes0
    have hmp0_tail : modeProj0 hP hN hflat_tail_c = 0 := by
      apply Lp.ext
      filter_upwards [modeProj0_coeFn hP hN hflat_tail_c, Lp.coeFn_zero ℝ 2 (volume.restrict (symE S.P.lo S.P.hi)),
        ae_restrict_mem hE_meas] with y hy h0 hyE
      rw [hy, h0]; unfold fMode0Raw wtdFn; simp_rw [intervalIntegral.integral_const_mul]
      have h := (htail_0 y hyE).1; unfold fMode0Raw at h
      have h2piN_ne : (2 * π * (N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (by positivity)
      rw [show (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), flatL ϱ S.P lamf 0 (f_tail τ) (x, y)) = 0 from
        mul_left_cancel₀ h2piN_ne (by rw [mul_zero]; exact h)]
      simp
    have hmp0_fτ : modeProj0 hP hN hflat_fτ_c = 0 := by
      have hcon := modeProj0_congr hP hN hflat_fτ_c (fullGalSynth_continuousOn hP (by omega) _)
        (fun p hp => flatL_fullGalSynth ϱ hS hN (by omega) hlamf_pos 0 Uτ hp)
      rw [hcon, modeProj0_eq_fullGalProj hP hN (by omega) (mul_nonneg hCsynK.le (norm_nonneg _))
        (fullGalSynth_continuousOn hP (by omega) _) (hSynK (fullGalFlatOp hS N K 2 hN hlamf_pos 0 Uτ)),
        fullGalProj_fullGalSynth hP hN (by omega)]
      change wtdH1DCLM hP 2 (0 : H1D S.P.lo S.P.hi 2) = 0; exact map_zero _
    constructor
    · dsimp only [g₀]; rw [dite_eq_left hτ]
      have h1 := modeProj0_congr hP hN (hGs_c τ hτ) ((hflat_fτ_c.add hflat_tail_c).add hrem_c) hG_split
      rw [h1, modeProj0_add hP hN (hflat_fτ_c.add hflat_tail_c) hrem_c,
        modeProj0_add hP hN hflat_fτ_c hflat_tail_c, hmp0_fτ, hmp0_tail, zero_add, zero_add]
    · intro B hB
      have hmpB_tail : modeProjB hP hN B hflat_tail_c = 0 := by
        apply WithLp.ofLp_injective; funext n; apply WithLp.ofLp_injective; apply Prod.ext
        · apply Lp.ext
          have h0_1 : (WithLp.ofLp (0 : ModeVec S.P B) n).ofLp.1 = (0 : L2E S.P.lo S.P.hi) := rfl
          rw [h0_1]
          filter_upwards [(modeProjB_coeFn hP hN B hflat_tail_c n).1,
            Lp.coeFn_zero ℝ 2 (volume.restrict (symE S.P.lo S.P.hi)), ae_restrict_mem hE_meas] with y hy h0 hyE
          rw [hy, h0]; unfold fModeCosRaw wtdFn; simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
          rw [← mul_assoc (2 : ℝ) π]
          have h := ((htail_0 y hyE).2 n.1 (hB n.2)).1; unfold fModeCosRaw at h
          have hpiN_ne : (π * (N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (by positivity)
          rw [show (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), flatL ϱ S.P lamf 0 (f_tail τ) (x, y) * cos ((n.1 : ℝ) * x / (N : ℝ))) = 0 from
            mul_left_cancel₀ hpiN_ne (by rw [mul_zero]; exact h)]
          simp
        · apply Lp.ext
          have h0_2 : (WithLp.ofLp (0 : ModeVec S.P B) n).ofLp.2 = (0 : L2E S.P.lo S.P.hi) := rfl
          rw [h0_2]
          filter_upwards [(modeProjB_coeFn hP hN B hflat_tail_c n).2,
            Lp.coeFn_zero ℝ 2 (volume.restrict (symE S.P.lo S.P.hi)), ae_restrict_mem hE_meas] with y hy h0 hyE
          rw [hy, h0]; unfold fModeSinRaw wtdFn; simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
          rw [← mul_assoc (2 : ℝ) π]
          have h := ((htail_0 y hyE).2 n.1 (hB n.2)).2; unfold fModeSinRaw at h
          have hpiN_ne : (π * (N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (by positivity)
          rw [show (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), flatL ϱ S.P lamf 0 (f_tail τ) (x, y) * sin ((n.1 : ℝ) * x / (N : ℝ))) = 0 from
            mul_left_cancel₀ hpiN_ne (by rw [mul_zero]; exact h)]
          simp
      have hmpB_fτ : modeProjB hP hN B hflat_fτ_c =
          bandFlatOpCLM hS hN hlamf_pos B hB (fullGalToModeVec hP K 2 B hB Uτ) := by
        have hcon := modeProjB_congr hP hN B hflat_fτ_c (fullGalSynth_continuousOn hP (by omega) _)
          (fun p hp => flatL_fullGalSynth ϱ hS hN (by omega) hlamf_pos 0 Uτ hp)
        rw [hcon, modeProjB_eq_fullGalProj hP hN (by omega) B hB (mul_nonneg hCsynK.le (norm_nonneg _))
          (fullGalSynth_continuousOn hP (by omega) _) (hSynK (fullGalFlatOp hS N K 2 hN hlamf_pos 0 Uτ)),
          fullGalProj_fullGalSynth hP hN (by omega), fullGalToModeVec_comp_flatOp hS hN hlamf_pos B hB Uτ]
      dsimp only [g_B]; rw [dite_eq_left hτ]
      have h1 := modeProjB_congr hP hN B (hGs_c τ hτ) ((hflat_fτ_c.add hflat_tail_c).add hrem_c) hG_split
      rw [h1, modeProjB_add hP hN B (hflat_fτ_c.add hflat_tail_c) hrem_c,
        modeProjB_add hP hN B hflat_fτ_c hflat_tail_c, hmpB_fτ, hmpB_tail, add_zero, add_sub_cancel_left]
  have h0_L2 : (∫ p, wtdFn S.P (fullGalSynth N K 2 (0 : FullGalH S.P.lo S.P.hi K 2)) p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤ (0 : ℝ) ^ 2 := by
    have hcyl : cylMeasure (N : ℝ) S.P = volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ S.P.E) := by
      unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [hcyl]
    have hae : (fun p => wtdFn S.P (fullGalSynth N K 2 (0 : FullGalH S.P.lo S.P.hi K 2)) p ^ 2) =ᵐ[volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ S.P.E)] fun _ => (0 : ℝ) := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with p hp
      unfold wtdFn; rw [fullGalSynth_zero hlo (by omega) hp.2]; simp
    rw [integral_congr_ae hae]; simp
  have h0_proj : ProjEq S lamf N Ap (fullGalSynth N K 2 (0 : FullGalH S.P.lo S.P.hi K 2)) (fun _ => 0) (fun _ => 0) := fun n _ => by
    have hfc : ∀ y ∈ S.P.E, fcos N n (fullGalSynth N K 2 (0 : FullGalH S.P.lo S.P.hi K 2)) y = 0 := fun y hy => by
      unfold fcos; rw [intervalIntegral.integral_congr fun x _ => by rw [fullGalSynth_zero (q := (x, y)) hlo (by omega) hy, zero_mul]]; simp
    have hfs : ∀ y ∈ S.P.E, fsin N n (fullGalSynth N K 2 (0 : FullGalH S.P.lo S.P.hi K 2)) y = 0 := fun y hy => by
      unfold fsin; rw [intervalIntegral.integral_congr fun x _ => by rw [fullGalSynth_zero (q := (x, y)) hlo (by omega) hy, zero_mul]]; simp
    have hpP0 : ∀ Pv (g : ℝ → ℝ), (∀ y ∈ S.P.E, g y = 0) → S.pairP Pv g = 0 := fun Pv g hg => by
      unfold Shear.pairP; rw [setIntegral_congr_fun hE_meas fun y hy => by rw [hg y hy, mul_zero]]; simp
    have hpQ0 : ∀ q' (g : ℝ → ℝ), (∀ y ∈ S.P.E, g y = 0) → S.pairQ q' g = 0 := fun q' g hg => by
      unfold Shear.pairQ; rw [setIntegral_congr_fun hE_meas fun y hy => by rw [hg y hy, mul_zero]]; simp
    constructor
    · unfold Shear.growRe; rw [hpP0 _ _ hfc, hpQ0 _ _ hfs]; ring
    · unfold Shear.growIm; rw [hpP0 _ _ hfs, hpQ0 _ _ hfc]; ring
  have h0_mild' : ∀ s : J, wtdH1DCLM hP 2 (U s).1 = wtdH1DCLM hP 2 (0 : FullGalH S.P.lo S.P.hi K 2).1 + ∫ τ in se..(s : ℝ), g₀ τ := by
    intro s; rw [hG0_mild s, hU_se, (hlift_supp α β).1]; rfl
  have hres := hLow hL_low hLv hT hN hK_32 (by omega) hAp hε0 hε28 hOK hse hlamf_pos
    U 0 U_lift α β F_tail g₀ g_B (A₁_w := 0) (A₂ := C_u * √(N : ℝ) * ((N : ℝ) / (K : ℝ)) * A_f) (M_H := M_H)
    le_rfl (by positivity) hMH_nn h0_L2 h0_proj (hlift_syn α β) (hlift_supp α β) hProj0
    hFtail_ok hG0_m h0_mild' hgB_props hmatch
  refine ⟨by simpa only [zero_add] using hres.2, fun s hs => ?_⟩
  have hss := hres.1 ⟨s, hs⟩; rw [zero_add, hU_eq ⟨s, hs⟩] at hss; exact hss

/-- **Full-system uniqueness for the terminal problem (`sqg.tex` §10.2, Proposition 10.2):**
Any two `IsTerminalSolData` solutions `(f₁, α₁, β₁)` and `(f₂, α₂, β₂)` at `i ∈ {m - 1, m}`
(`8 ≤ m`) with the same initial data `fI` and forcing `F` agree everywhere on `J × (ℝ × S.P.E)`
and on `Ap`! Proved by applying `isTerminalSol_diff_K_bound` and passing to `K → ∞`. -/
theorem isTerminalSol_unique (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (m : ℕ) (hm : 8 ≤ m) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ L_uniq : ℝ, 2 ≤ L_uniq ∧
      ∀ {lv : Level} {lamf : ℝ} {q Pv : ℝ → ℝ} {N i : ℕ} {Ap : Finset ℕ} {rf : LateRefData}
        {ε : ℝ} {fI : ℝ × ℝ → ℝ} {F : ℝ → ℝ × ℝ → ℝ}
        {f₁ f₂ : ℝ → ℝ × ℝ → ℝ} {α₁ β₁ α₂ β₂ : ℕ → ℝ},
        L_uniq ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv →
        1 ≤ N → (i = m - 1 ∨ i = m) → ApStrict S lv lamf N Ap →
        0 ≤ ε → ε ≤ 1 / lv.L ^ 28 →
        rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ ε →
        IsTerminalSolData ϱ S lv lamf N Ap rf i fI F f₁ α₁ β₁ →
        IsTerminalSolData ϱ S lv lamf N Ap rf i fI F f₂ α₂ β₂ →
        (∀ s ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → f₁ s p = f₂ s p) ∧
        (∀ n ∈ Ap, α₁ n = α₂ n ∧ β₁ n = β₂ n) := by
  have hP := hS.strip
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hσ : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hE_meas : MeasurableSet S.P.E := measurableSet_symE hlo
  obtain ⟨C_low, C_u, L_k, hClow1, hCu_pos, hLk2, hKall⟩ := isTerminalSol_diff_K_bound ϱ hS m hm C₀ hC₀
  obtain ⟨L_lift, hLiftGal⟩ := exists_liftZGal hS 2 (by omega)
  obtain ⟨L_lam, hLam⟩ := tuned_lamf_ge_two_thirds hS
  obtain ⟨L_Sbd, hL_Sbd, hS_bd⟩ := Terminal.level_S_bound hS 1 zero_lt_one
  obtain ⟨Mφ0, hMφ0⟩ := (isCompact_symE (hi := S.P.hi) hlo).exists_bound_of_continuousOn hP.φ_smooth.continuous.continuousOn
  let Mφ : ℝ := max Mφ0 1
  have hMφ_pos : 0 < Mφ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ_bd : ∀ y ∈ S.P.E, |S.P.φ y| ≤ Mφ := fun y hy =>
    (show |S.P.φ y| ≤ Mφ0 by simpa [Real.norm_eq_abs] using hMφ0 y hy).trans (le_max_left _ _)
  let L_uniq : ℝ := max (max L_k L_lift) (max L_lam (max L_Sbd 2))
  refine ⟨L_uniq, (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro lv lamf q Pv N i Ap rf ε fI F f₁ f₂ α₁ β₁ α₂ β₂ hL hLv hT hN hi hAp hε0 hε28 hOK hsol₁ hsol₂
  have hL2 : 2 ≤ lv.L := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL
  have hLpos : 0 < lv.L := by linarith
  have hL_k : L_k ≤ lv.L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL_lift : L_lift ≤ lv.L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL_lam : L_lam ≤ lv.L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL_S : L_Sbd ≤ lv.L := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hlamf_ge : (2 / 3 : ℝ) * S.lamC ≤ lamf := hLam.2 hL_lam hT
  have hlamf_pos : 0 < lamf := by linarith
  have hSbd := hS_bd lv lamf q Pv hL_S hLv.Q_eq hT
  have hse : lv.se lamf ≤ 0 := by unfold Level.se; linarith [hSbd.2.1]
  set se := lv.se lamf
  set J : Set ℝ := Icc se 0
  have hμ0 : 0 < (lv.L ^ 12)⁻¹ := by positivity
  have hμ_lt : (lv.L ^ 12)⁻¹ < 1 / 4 := by
    have h1 : (4 : ℝ) < lv.L ^ 12 := by
      have : (2 : ℝ) ^ 12 ≤ lv.L ^ 12 := pow_le_pow_left₀ two_pos.le hL2 12
      linarith [show (2 : ℝ) ^ 12 = 4096 by norm_num]
    rw [one_div]; exact inv_strictAnti₀ (by norm_num) h1
  let f : ℝ → ℝ × ℝ → ℝ := fun s p => f₁ s p - f₂ s p
  let α : ℕ → ℝ := fun n => α₁ n - α₂ n
  let β : ℕ → ℝ := fun n => β₁ n - β₂ n
  have hf_per : ∀ s ∈ J, PerX (N : ℝ) (f s) := fun s hs p => by
    dsimp only [f]; rw [hsol₁.src.per s hs p, hsol₂.src.per s hs p]
  have hf_c : ∀ s ∈ J, ContinuousOn (f s) (univ ×ˢ S.P.E) := fun s hs =>
    (hsol₁.src.cont s hs).sub (hsol₂.src.cont s hs)
  obtain ⟨A_f, B_f, hAf_pos, hBf_pos, hf_hm3_unif, hK_bound⟩ :=
    hKall hL_k hLv hT hN hi hAp hε0 hε28 hOK hsol₁ hsol₂
  have hK0 : 1 ≤ max (3 * N / 2) 1 := le_max_right _ _
  have hran0 : ∫ p, ranP S lamf N Ap α β p ^ 2 ∂(cylMeasure (N : ℝ) S.P) = 0 := by
    have hsq_le0 : √(∫ p, ranP S lamf N Ap α β p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤ 0 := by
      by_contra hgt; push Not at hgt
      set M_ran : ℝ := C_low * lv.L ^ (24.5 : ℝ) * (C_u * √(N : ℝ) * (N : ℝ) * A_f)
      obtain ⟨K₀, hK₀⟩ := exists_nat_gt (M_ran / √(∫ p, ranP S lamf N Ap α β p ^ 2 ∂(cylMeasure (N : ℝ) S.P)))
      let K : ℕ := max (max (3 * N / 2) 1) (K₀ + 1)
      have hK_ge : max (3 * N / 2) 1 ≤ K := le_max_left _ _
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (by omega) hK_ge)
      have hK_gt : M_ran / √(∫ p, ranP S lamf N Ap α β p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) < (K : ℝ) :=
        hK₀.trans_le (by exact_mod_cast (show K₀ ≤ K by omega))
      have h1 := (hK_bound K hK_ge).1
      have h2 : C_low * lv.L ^ (24.5 : ℝ) * (C_u * √(N : ℝ) * ((N : ℝ) / (K : ℝ)) * A_f) = M_ran / (K : ℝ) := by
        dsimp only [M_ran]; ring
      rw [h2] at h1
      have h3 : M_ran / (K : ℝ) < √(∫ p, ranP S lamf N Ap α β p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) :=
        (div_lt_iff₀ hK_pos).2 ((div_lt_iff₀ hgt).1 hK_gt |>.trans_eq (mul_comm _ _))
      linarith
    have hsq_eq0 : √(∫ p, ranP S lamf N Ap α β p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) = 0 :=
      le_antisymm hsq_le0 (Real.sqrt_nonneg _)
    exact (Real.sqrt_eq_zero (integral_nonneg fun _ => sq_nonneg _)).1 hsq_eq0
  have hαβ_eq : ∀ n ∈ Ap, α₁ n = α₂ n ∧ β₁ n = β₂ n := by
    let K_ref : ℕ := max (3 * N / 2) 1
    obtain ⟨liftMap, _, hlift_syn, hlift_supp⟩ := hLiftGal hL_lift hLv hT hN hAp (le_max_left _ _)
    have hran_hm0 : HmLe (N : ℝ) S.P 0 (ranP S lamf N Ap α β) 0 := by
      have hpair := ranP_L2_sq_and_hmLe0 hS hN (by omega) hlamf_pos hLpos hlamf_ge hμ0 hμ_lt (le_max_left _ _) hAp α β
        (liftMap α β) (hlift_syn α β) (hlift_supp α β)
      have hsum0 : ‖fullGalToModeVec hP K_ref 2 (bandTFinset N (lv.L ^ 12)⁻¹)
            (bandTFinset_subset_Icc hN hμ0 hμ_lt (le_max_left _ _)) (liftMap α β)‖ ^ 2 +
          ‖fullGalToModeVec hP K_ref 2 (bandOposFinset N (lv.L ^ 12)⁻¹)
            (bandOposFinset_subset_Icc (le_max_left _ _)) (liftMap α β)‖ ^ 2 = 0 := by
        have h1 := hpair.1; rw [hran0] at h1
        exact (mul_eq_zero.1 h1.symm).resolve_left (by positivity)
      have hT0 : ‖fullGalToModeVec hP K_ref 2 (bandTFinset N (lv.L ^ 12)⁻¹)
          (bandTFinset_subset_Icc hN hμ0 hμ_lt (le_max_left _ _)) (liftMap α β)‖ = 0 := by
        nlinarith [sq_nonneg ‖fullGalToModeVec hP K_ref 2 (bandOposFinset N (lv.L ^ 12)⁻¹)
          (bandOposFinset_subset_Icc (le_max_left _ _)) (liftMap α β)‖,
          norm_nonneg (fullGalToModeVec hP K_ref 2 (bandTFinset N (lv.L ^ 12)⁻¹)
          (bandTFinset_subset_Icc hN hμ0 hμ_lt (le_max_left _ _)) (liftMap α β))]
      have hO0 : ‖fullGalToModeVec hP K_ref 2 (bandOposFinset N (lv.L ^ 12)⁻¹)
          (bandOposFinset_subset_Icc (le_max_left _ _)) (liftMap α β)‖ = 0 := by
        nlinarith [sq_nonneg ‖fullGalToModeVec hP K_ref 2 (bandTFinset N (lv.L ^ 12)⁻¹)
          (bandTFinset_subset_Icc hN hμ0 hμ_lt (le_max_left _ _)) (liftMap α β)‖,
          norm_nonneg (fullGalToModeVec hP K_ref 2 (bandOposFinset N (lv.L ^ 12)⁻¹)
          (bandOposFinset_subset_Icc (le_max_left _ _)) (liftMap α β))]
      have h2 := hpair.2; rw [hT0, hO0, add_zero, mul_zero] at h2; exact h2
    have h0 := ranP_zero_implies_coeff_zero hS hN (by omega) hlamf_pos hLpos hlamf_ge hμ0 hμ_lt (le_max_left _ _) hAp α β
      (liftMap α β) (hlift_syn α β) (hlift_supp α β) hran_hm0
    intro n hn; exact ⟨sub_eq_zero.1 (h0 n hn).1, sub_eq_zero.1 (h0 n hn).2⟩
  refine ⟨?_, hαβ_eq⟩
  intro s hs
  let c1 : ℝ := (S.P.hi - S.P.lo)⁻¹ * √(S.P.hi - S.P.lo) + √(S.P.hi - S.P.lo)
  have hc1_nn : 0 ≤ c1 := by dsimp only [c1]; positivity
  have hμ : cylMeasure (N : ℝ) S.P = volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ S.P.E) := by
    unfold cylMeasure; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hfin_cyl : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ S.P.E)) :=
    ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_zero]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_symE (hi := S.P.hi) hlo).measure_lt_top⟩
  have hwtd_sq0 : ∫ p, wtdFn S.P (f s) p ^ 2 ∂(cylMeasure (N : ℝ) S.P) = 0 := by
    have hsq_le0 : √(∫ p, wtdFn S.P (f s) p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤ 0 := by
      by_contra hgt; push Not at hgt
      set M_s : ℝ := exp (lv.h lamf * (s - se)) * (C_low * lv.L ^ (24.5 : ℝ) * (C_u * √(N : ℝ) * (N : ℝ) * A_f)) +
        Mφ * (2 * √2 * c1 * (N : ℝ) * B_f) * √(2 * π * (N : ℝ) * (volume S.P.E).toReal)
      obtain ⟨K₀, hK₀⟩ := exists_nat_gt (M_s / √(∫ p, wtdFn S.P (f s) p ^ 2 ∂(cylMeasure (N : ℝ) S.P)))
      let K : ℕ := max (max (3 * N / 2) 1) (K₀ + 1)
      have hK_ge : max (3 * N / 2) 1 ≤ K := le_max_left _ _
      have hK1 : 1 ≤ K := (le_max_right _ _).trans hK_ge
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (by omega)
      have hK_gt : M_s / √(∫ p, wtdFn S.P (f s) p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) < (K : ℝ) :=
        hK₀.trans_le (by exact_mod_cast (show K₀ ≤ K by omega))
      have h1 := (hK_bound K hK_ge).2 s hs
      have hmain : √(∫ p, wtdFn S.P (fullGalSynth N K 2 (fullGalProj S.P.lo S.P.hi N K 2 (f s))) p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤
          exp (lv.h lamf * (s - se)) * (C_low * lv.L ^ (24.5 : ℝ) * (C_u * √(N : ℝ) * (N : ℝ) * A_f)) / (K : ℝ) := by
        have hexp_pos : 0 < exp (lv.h lamf * (s - se)) := Real.exp_pos _
        have hmul := mul_le_mul_of_nonneg_left h1 hexp_pos.le
        rw [← mul_assoc, ← Real.exp_add, show lv.h lamf * (s - se) + -lv.h lamf * (s - se) = 0 by ring,
          Real.exp_zero, one_mul] at hmul
        exact hmul.trans_eq (by ring)
      let g_tail : ℝ × ℝ → ℝ := fun p => f s p - fullGalSynth N K 2 (fullGalProj S.P.lo S.P.hi N K 2 (f s)) p
      have hgt_c : ContinuousOn g_tail (univ ×ˢ S.P.E) :=
        (hf_c s hs).sub (fullGalSynth_continuousOn hP (by omega) _)
      have htail_L2 : √(∫ p, wtdFn S.P g_tail p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤
          Mφ * (2 * √2 * c1 * (N : ℝ) * B_f) * √(2 * π * (N : ℝ) * (volume S.P.E).toReal) / (K : ℝ) := by
        have hwt_c : ContinuousOn (wtdFn S.P g_tail) (univ ×ˢ S.P.E) :=
          ((continuousOn_sign_snd hP).mul (hP.φ_smooth.continuous.comp continuous_snd).continuousOn).mul hgt_c
        have hint : Integrable (fun p => wtdFn S.P g_tail p ^ 2) (cylMeasure (N : ℝ) S.P) := by
          rw [hμ]
          exact (((hwt_c.pow 2).mono (Set.prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
            (isCompact_Icc.prod (isCompact_symE (hi := S.P.hi) hlo))).mono_set (Set.prod_mono Ioc_subset_Icc_self subset_rfl)
        let B_pt : ℝ := Mφ * (2 * √2 * c1 * ((N : ℝ) / (K : ℝ)) * B_f)
        have hpt : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → wtdFn S.P g_tail p ^ 2 ≤ B_pt ^ 2 := fun p hp => by
          rw [← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          unfold wtdFn; rw [abs_mul, abs_mul]
          have h1 := fullGal_tail_abs_le hP hN hK1 hBf_pos.le (hf_per s hs) (hf_c s hs) (hf_hm3_unif s hs) p hp
          have hsg : |Real.sign p.2| ≤ 1 := by rcases Real.sign_apply_eq p.2 with h | h | h <;> simp [h]
          calc |Real.sign p.2| * |S.P.φ p.2| * |g_tail p|
              ≤ (1 * Mφ) * (2 * √2 * c1 * ((N : ℝ) / (K : ℝ)) * B_f) :=
                mul_le_mul (mul_le_mul hsg (hφ_bd p.2 hp) (abs_nonneg _) zero_le_one) h1 (abs_nonneg _) (by positivity)
            _ = B_pt := by dsimp only [B_pt]; ring
        have hle_int : (∫ p, wtdFn S.P g_tail p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤
            B_pt ^ 2 * (2 * π * (N : ℝ) * (volume S.P.E).toReal) := by
          have hvol_eq : (volume (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ S.P.E)).toReal = 2 * π * (N : ℝ) * (volume S.P.E).toReal := by
            rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
          rw [hμ]
          have h1 : (∫ p, wtdFn S.P g_tail p ^ 2 ∂(volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ S.P.E))) ≤
              ∫ _, B_pt ^ 2 ∂(volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ S.P.E)) := by
            refine integral_mono_ae (by rwa [← hμ]) (integrable_const _) ?_
            filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with p hp
            exact hpt p hp.2
          rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, hvol_eq] at h1
          linarith
        have hsq := Real.sqrt_le_sqrt hle_int
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by dsimp only [B_pt]; positivity)] at hsq
        exact hsq.trans_eq (by dsimp only [B_pt]; ring)
      have htri : √(∫ p, wtdFn S.P (f s) p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤
          √(∫ p, wtdFn S.P (fullGalSynth N K 2 (fullGalProj S.P.lo S.P.hi N K 2 (f s))) p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) +
          √(∫ p, wtdFn S.P g_tail p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) := by
        have hmem_L2 : ∀ {g : ℝ × ℝ → ℝ}, ContinuousOn g (univ ×ˢ S.P.E) →
            MemLp (wtdFn S.P g) 2 (cylMeasure (N : ℝ) S.P) := fun {g} hg_c => by
          have hwc : ContinuousOn (wtdFn S.P g) (univ ×ˢ S.P.E) :=
            ((continuousOn_sign_snd hP).mul (hP.φ_smooth.continuous.comp continuous_snd).continuousOn).mul hg_c
          obtain ⟨Mg, hMg⟩ := (isCompact_Icc.prod (isCompact_symE (hi := S.P.hi) hlo)).exists_bound_of_continuousOn
            (hwc.mono (Set.prod_mono (subset_univ _) subset_rfl))
          rw [hμ]
          refine MemLp.of_bound ((hwc.mono (Set.prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
            (measurableSet_Ioc.prod hE_meas)) Mg ?_
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with p hp
          exact hMg p ⟨Ioc_subset_Icc_self hp.1, hp.2⟩
        have hfk_c : ContinuousOn (fullGalSynth N K 2 (fullGalProj S.P.lo S.P.hi N K 2 (f s))) (univ ×ˢ S.P.E) :=
          fullGalSynth_continuousOn (N := N) hP (by omega) (fullGalProj S.P.lo S.P.hi N K 2 (f s))
        let u1 := (hmem_L2 hfk_c).toLp (wtdFn S.P (fullGalSynth N K 2 (fullGalProj S.P.lo S.P.hi N K 2 (f s))))
        let u2 := (hmem_L2 hgt_c).toLp (wtdFn S.P g_tail)
        have hnorm_eq : ∀ {g : ℝ × ℝ → ℝ} (hg : MemLp (wtdFn S.P g) 2 (cylMeasure (N : ℝ) S.P)),
            ‖hg.toLp (wtdFn S.P g)‖ = √(∫ p, wtdFn S.P g p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) := fun {g} hg => by
          have hsq : ‖hg.toLp (wtdFn S.P g)‖ ^ 2 = ∫ p, wtdFn S.P g p ^ 2 ∂(cylMeasure (N : ℝ) S.P) := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hg.coeFn_toLp] with p hp; simp only [RCLike.inner_apply, conj_trivial]; rw [hp, sq]
          rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
        have hsum_eq : u1 + u2 = (hmem_L2 (hf_c s hs)).toLp (wtdFn S.P (f s)) := by
          apply Lp.ext
          filter_upwards [Lp.coeFn_add u1 u2, (hmem_L2 hfk_c).coeFn_toLp,
            (hmem_L2 hgt_c).coeFn_toLp, (hmem_L2 (hf_c s hs)).coeFn_toLp] with p hadd h1 h2 h3
          rw [hadd, Pi.add_apply, h1, h2, h3]; unfold wtdFn; dsimp only [g_tail]; ring
        have hle := norm_add_le u1 u2
        rw [hsum_eq, hnorm_eq, hnorm_eq, hnorm_eq] at hle; exact hle
      have htot : √(∫ p, wtdFn S.P (f s) p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤ M_s / (K : ℝ) :=
        htri.trans ((add_le_add hmain htail_L2).trans_eq (by dsimp only [M_s]; ring))
      have hlt' : M_s / (K : ℝ) < √(∫ p, wtdFn S.P (f s) p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) :=
        (div_lt_iff₀ hK_pos).2 ((div_lt_iff₀ hgt).1 hK_gt |>.trans_eq (mul_comm _ _))
      linarith
    exact (Real.sqrt_eq_zero (integral_nonneg fun _ => sq_nonneg _)).1 (le_antisymm hsq_le0 (Real.sqrt_nonneg _))
  have hwtd_per : PerX (N : ℝ) (wtdFn S.P (f s)) := fun p => by unfold wtdFn; dsimp; rw [hf_per s hs p]
  have hwtd_c : ContinuousOn (wtdFn S.P (f s)) (univ ×ˢ S.P.E) :=
    ((continuousOn_sign_snd hP).mul (hP.φ_smooth.continuous.comp continuous_snd).continuousOn).mul (hf_c s hs)
  have hwtd_0 : ∀ p ∈ (univ : Set ℝ) ×ˢ S.P.E, wtdFn S.P (f s) p = 0 := fun p hp =>
    eq_zero_of_L2_sq_eq_zero hP hN hwtd_per hwtd_c hwtd_sq0 p hp.2
  intro p hp
  exact sub_eq_zero.1 (eq_zero_of_wtdFn_eq_zero hP (hf_c s hs) hwtd_0 p ⟨trivial, hp⟩)

end GalerkinApriori

end SQG.TermClose
