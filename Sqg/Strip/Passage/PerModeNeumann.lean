/-
`sqg.tex`, Section 9 (`s:passage`, §9.7, lines 1881–1886):
1. Unified smooth-center per-mode `H1D j` graph solver `center_graph_solver` for ALL `0 < k ≤ 3/2`
   (combining `very_small_k_graph_solver` and `mid_freq_graph_solver`),
2. Affine-rescaled `[0, 1]` mode-0 solver `modeZeroRescaled` with quantitative continuity,
3. Plain sup-norm `[0, 1]` continuous-residual Neumann perturbation solver
   `neumann_perturbed_graph_solver` around any smooth center `D : SmoothCoeffsData`,
   with uniform positive radius `r_fun D.L D.Q D.lamf k` independent of `(D.s₀, D.lam, D.B, D.dB)`,
   exact linearity, `inclPairCLM` consistency, exact `s`-time mild ODE on `[s0, D.s_e]`,
   weighted `H1D j` bound, exact frozen projection & sharp supercritical alignment,
   and quantitative Lipschitz continuity in `(s0, lam, B, f, α, β)` in `C(Icc 0 1, H1D j × H1D j)`.
-/
import Sqg.Strip.Passage.PerModeMid
import Sqg.Strip.Passage.CompactGluing

open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal BigOperators

noncomputable section

namespace SQG.PassageAux

/-! ### Part 1: Affine rescaling `[0, 1] ↔ [s₀, s_e]` and `C(Icc 0 1, E)` CLM helpers -/

lemma quasiMeasurePreserving_affine {a b : ℝ} (ha : a ≠ 0) :
    QuasiMeasurePreserving (fun x : ℝ => a * x + b) volume volume := by
  have h1 : QuasiMeasurePreserving (fun x : ℝ => a * x) volume volume :=
    ⟨(measurable_const_mul a).aemeasurable, by
      rw [Real.map_volume_mul_left ha]
      exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _⟩
  have h2 : QuasiMeasurePreserving (fun x : ℝ => b + x) volume volume :=
    (measurePreserving_add_left volume b).quasiMeasurePreserving
  have hcomp : (fun x : ℝ => b + x) ∘ (fun x : ℝ => a * x) = fun x : ℝ => a * x + b := by
    ext x; simp [add_comm]
  rw [← hcomp]
  exact h2.comp h1

lemma histTimeI_eq_mul_add (s0 se τ : ℝ) : histTimeI s0 se τ = (se - s0) * τ + s0 := by
  unfold histTimeI; ring

lemma histTimeI_mapsTo_Icc {s0 se : ℝ} (h : s0 ≤ se) :
    MapsTo (histTimeI s0 se) (Icc (0 : ℝ) 1) (Icc s0 se) := fun τ hτ => by
  unfold histTimeI
  exact ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩

lemma histTimeI_inv_mapsTo_Icc {s0 se : ℝ} (h : s0 < se) :
    MapsTo (fun σ => (σ - s0) / (se - s0)) (Icc s0 se) (Icc (0 : ℝ) 1) := fun σ hσ => by
  have hL : 0 < se - s0 := sub_pos.2 h
  exact ⟨div_nonneg (sub_nonneg.2 hσ.1) hL.le, (div_le_one hL).2 (sub_le_sub_right hσ.2 s0)⟩

lemma histTimeI_left_inv {s0 se : ℝ} (h : s0 < se) (τ : ℝ) :
    (histTimeI s0 se τ - s0) / (se - s0) = τ := by
  have hL : se - s0 ≠ 0 := (sub_pos.2 h).ne'
  unfold histTimeI; field_simp [hL]; ring

lemma histTimeI_right_inv {s0 se : ℝ} (h : s0 < se) (σ : ℝ) :
    histTimeI s0 se ((σ - s0) / (se - s0)) = σ := by
  have hL : se - s0 ≠ 0 := (sub_pos.2 h).ne'
  unfold histTimeI; field_simp [hL]; ring

lemma aestronglyMeasurable_comp_histTimeI {E : Type*} [TopologicalSpace E]
    {s0 se : ℝ} (h : s0 < se) {F : ℝ → E}
    (hFm : AEStronglyMeasurable F (volume.restrict (Icc s0 se))) :
    AEStronglyMeasurable (fun τ => F (histTimeI s0 se τ)) (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hqmp : QuasiMeasurePreserving (histTimeI s0 se)
      (volume.restrict (Icc (0 : ℝ) 1)) (volume.restrict (Icc s0 se)) := by
    have hq := (quasiMeasurePreserving_affine (a := se - s0) (b := s0) (sub_pos.2 h).ne').restrict
      (s := Icc (0 : ℝ) 1) (t := Icc s0 se) (by simpa only [← histTimeI_eq_mul_add] using histTimeI_mapsTo_Icc h.le)
    simpa only [← histTimeI_eq_mul_add] using hq
  exact hFm.comp_quasiMeasurePreserving hqmp

lemma aestronglyMeasurable_comp_histTimeI_inv {E : Type*} [TopologicalSpace E]
    {s0 se : ℝ} (h : s0 < se) {f : ℝ → E}
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1))) :
    AEStronglyMeasurable (fun σ => f ((σ - s0) / (se - s0))) (volume.restrict (Icc s0 se)) := by
  have hinv_eq : (fun σ => (σ - s0) / (se - s0)) = fun σ => (se - s0)⁻¹ * σ + (-s0 / (se - s0)) := by
    ext σ; ring
  have hqmp : QuasiMeasurePreserving (fun σ => (σ - s0) / (se - s0))
      (volume.restrict (Icc s0 se)) (volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [hinv_eq]
    exact (quasiMeasurePreserving_affine (a := (se - s0)⁻¹) (b := -s0 / (se - s0))
      (inv_ne_zero (sub_pos.2 h).ne')).restrict (by simpa only [← hinv_eq] using histTimeI_inv_mapsTo_Icc h)
  exact hfm.comp_quasiMeasurePreserving hqmp

lemma intervalIntegral_histTimeI {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s0 se a b : ℝ) (g : ℝ → E) :
    (∫ u in a..b, (se - s0) • g (histTimeI s0 se u)) =
      ∫ σ in histTimeI s0 se a..histTimeI s0 se b, g σ := by
  rw [intervalIntegral.integral_smul]
  simp_rw [histTimeI_eq_mul_add]
  exact intervalIntegral.smul_integral_comp_mul_add g (se - s0) s0

lemma intervalIntegral_histTimeI_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s0 se : ℝ} (h : s0 < se) (a b : ℝ) (f : ℝ → E) :
    (∫ u in a..b, f u) =
      ∫ σ in histTimeI s0 se a..histTimeI s0 se b, (se - s0)⁻¹ • f ((σ - s0) / (se - s0)) := by
  have hL : se - s0 ≠ 0 := (sub_pos.2 h).ne'
  rw [← intervalIntegral_histTimeI s0 se a b (fun σ => (se - s0)⁻¹ • f ((σ - s0) / (se - s0)))]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [histTimeI_left_inv h, smul_smul, mul_inv_cancel₀ hL, one_smul]

/-- Pointwise operator multiplication on `C(Icc 0 1, E)` induced by a continuous operator family
`A : ℝ → (E →L[ℝ] E)` on `Icc 0 1`. -/
def pointwiseOpCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → (E →L[ℝ] E)) (hA : ContinuousOn A (Icc (0 : ℝ) 1)) :
    C(Icc (0 : ℝ) 1, E) →L[ℝ] C(Icc (0 : ℝ) 1, E) :=
  let M : ℝ := max (isCompact_Icc.exists_bound_of_continuousOn hA).choose 0
  LinearMap.mkContinuous
    { toFun := fun z =>
        ⟨fun τ => A τ.1 (z τ),
          (hA.comp_continuous continuous_subtypeVal fun τ => τ.2).clm_apply z.continuous⟩
      map_add' := fun z₁ z₂ => by ext τ; exact map_add (A τ.1) (z₁ τ) (z₂ τ)
      map_smul' := fun c z => by ext τ; exact map_smul (A τ.1) c (z τ) }
    M
    (fun z => by
      refine (ContinuousMap.norm_le _ (mul_nonneg (le_max_right _ _) (norm_nonneg z))).2 fun τ => ?_
      change ‖A τ.1 (z τ)‖ ≤ M * ‖z‖
      exact ((A τ.1).le_opNorm (z τ)).trans
        (mul_le_mul (((isCompact_Icc.exists_bound_of_continuousOn hA).choose_spec τ.1 τ.2).trans (le_max_left _ _))
          (ContinuousMap.norm_coe_le_norm z τ) (norm_nonneg _) (le_max_right _ _)))

@[simp] lemma pointwiseOpCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → (E →L[ℝ] E)) (hA : ContinuousOn A (Icc (0 : ℝ) 1))
    (z : C(Icc (0 : ℝ) 1, E)) (τ : Icc (0 : ℝ) 1) :
    pointwiseOpCLM A hA z τ = A τ.1 (z τ) := rfl

lemma pointwiseOpCLM_opNorm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → (E →L[ℝ] E)) (hA : ContinuousOn A (Icc (0 : ℝ) 1))
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ τ ∈ Icc (0 : ℝ) 1, ‖A τ‖ ≤ M) :
    ‖pointwiseOpCLM A hA‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun z => ?_
  refine (ContinuousMap.norm_le _ (mul_nonneg hM (norm_nonneg z))).2 fun τ => ?_
  rw [pointwiseOpCLM_apply]
  exact ((A τ.1).le_opNorm (z τ)).trans
    (mul_le_mul (hbd τ.1 τ.2) (ContinuousMap.norm_coe_le_norm z τ) (norm_nonneg _) hM)

lemma pointwiseOpCLM_sub_opNorm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A₁ A₂ : ℝ → (E →L[ℝ] E)) (hA₁ : ContinuousOn A₁ (Icc (0 : ℝ) 1)) (hA₂ : ContinuousOn A₂ (Icc (0 : ℝ) 1))
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ τ ∈ Icc (0 : ℝ) 1, ‖A₁ τ - A₂ τ‖ ≤ M) :
    ‖pointwiseOpCLM A₁ hA₁ - pointwiseOpCLM A₂ hA₂‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun z => ?_
  refine (ContinuousMap.norm_le _ (mul_nonneg hM (norm_nonneg z))).2 fun τ => ?_
  change ‖(A₁ τ.1 - A₂ τ.1) (z τ)‖ ≤ M * ‖z‖
  exact ((A₁ τ.1 - A₂ τ.1).le_opNorm (z τ)).trans
    (mul_le_mul (hbd τ.1 τ.2) (ContinuousMap.norm_coe_le_norm z τ) (norm_nonneg _) hM)

/-- Lift a continuous linear map `ι : E →L[ℝ] F` to `C(Icc 0 1, E) →L[ℝ] C(Icc 0 1, F)`. -/
def postcompC01CLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ι : E →L[ℝ] F) :
    C(Icc (0 : ℝ) 1, E) →L[ℝ] C(Icc (0 : ℝ) 1, F) :=
  LinearMap.mkContinuous
    { toFun := fun z => ⟨fun τ => ι (z τ), ι.continuous.comp z.continuous⟩
      map_add' := fun z₁ z₂ => by ext τ; exact map_add ι (z₁ τ) (z₂ τ)
      map_smul' := fun c z => by ext τ; exact map_smul ι c (z τ) }
    ‖ι‖
    (fun z => by
      refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg ι) (norm_nonneg z))).2 fun τ => ?_
      change ‖ι (z τ)‖ ≤ ‖ι‖ * ‖z‖
      exact (ι.le_opNorm (z τ)).trans (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm z τ) (norm_nonneg ι)))

@[simp] lemma postcompC01CLM_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ι : E →L[ℝ] F)
    (z : C(Icc (0 : ℝ) 1, E)) (τ : Icc (0 : ℝ) 1) :
    postcompC01CLM ι z τ = ι (z τ) := rfl

/-- Intertwining of `neumannInv`: if `ι ∘ B₁ = B₂ ∘ ι` and `‖B₁‖ ≤ 1/2`, `‖B₂‖ ≤ 1/2`, then
`ι (neumannInv B₁ y) = neumannInv B₂ (ι y)`. -/
lemma neumannInv_intertwine {Y₁ Y₂ : Type*}
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂]
    (ι : Y₁ →L[ℝ] Y₂) {B₁ : Y₁ →L[ℝ] Y₁} {B₂ : Y₂ →L[ℝ] Y₂}
    (hB₁ : ‖B₁‖ ≤ 1 / 2) (hB₂ : ‖B₂‖ ≤ 1 / 2)
    (hcomm : ι.comp B₁ = B₂.comp ι) (y : Y₁) :
    ι (neumannInv B₁ y) = neumannInv B₂ (ι y) := by
  have hpow : ∀ n : ℕ, ι (((-B₁) ^ n) y) = ((-B₂) ^ n) (ι y) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change ι (-(B₁ (((-B₁) ^ n) y))) = -(B₂ (((-B₂) ^ n) (ι y)))
      rw [map_neg]
      have hc := congrArg (fun T : Y₁ →L[ℝ] Y₂ => T (((-B₁) ^ n) y)) hcomm
      change ι (B₁ (((-B₁) ^ n) y)) = B₂ (ι (((-B₁) ^ n) y)) at hc
      rw [hc, ih]
  have heval1 : HasSum (fun n : ℕ => ((-B₁) ^ n) y) (neumannInv B₁ y) :=
    (neumannInv_summable hB₁).hasSum.map (ContinuousLinearMap.apply ℝ Y₁ y).toLinearMap.toAddMonoidHom
      (ContinuousLinearMap.apply ℝ Y₁ y).continuous
  have hLHS : HasSum (fun n : ℕ => ι (((-B₁) ^ n) y)) (ι (neumannInv B₁ y)) :=
    heval1.map ι.toLinearMap.toAddMonoidHom ι.continuous
  have hRHS : HasSum (fun n : ℕ => ((-B₂) ^ n) (ι y)) (neumannInv B₂ (ι y)) :=
    (neumannInv_summable hB₂).hasSum.map (ContinuousLinearMap.apply ℝ Y₂ (ι y)).toLinearMap.toAddMonoidHom
      (ContinuousLinearMap.apply ℝ Y₂ (ι y)).continuous
  simp_rw [hpow] at hLHS
  exact hLHS.unique hRHS

/-- Weight comparison under `histTimeI` perturbation: when `|s0 - D.s₀| ≤ log 2 / D.h`,
`(1 / 2) * D.wt (histTimeI D.s₀ D.s_e τ) ≤ D.wt (histTimeI s0 D.s_e τ) ≤ 2 * D.wt (histTimeI D.s₀ D.s_e τ)`. -/
lemma wt_histTimeI_ratio {S : Shear} {c C cr Cr α₀ C_fr : ℝ} (hS : GoodShear S c C)
    (D : SmoothCoeffsData S cr Cr α₀ C_fr) {s0 : ℝ}
    (hs0_close : |s0 - D.s₀| ≤ log 2 / D.h) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) * D.wt (histTimeI D.s₀ D.s_e τ) ≤ D.wt (histTimeI s0 D.s_e τ) ∧
    D.wt (histTimeI s0 D.s_e τ) ≤ 2 * D.wt (histTimeI D.s₀ D.s_e τ) := by
  have hh_pos : 0 < D.h := D.h_pos hS
  have hs_diff : |histTimeI s0 D.s_e τ - histTimeI D.s₀ D.s_e τ| ≤ |s0 - D.s₀| := by
    have heq : histTimeI s0 D.s_e τ - histTimeI D.s₀ D.s_e τ = (1 - τ) * (s0 - D.s₀) := by
      unfold histTimeI; ring
    rw [heq, abs_mul, abs_of_nonneg (sub_nonneg.2 hτ.2)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hτ.1])
  set a := min (α₀ * D.L) (D.h * (D.s_e - histTimeI s0 D.s_e τ))
  set b := min (α₀ * D.L) (D.h * (D.s_e - histTimeI D.s₀ D.s_e τ))
  have hab : |a - b| ≤ log 2 := by
    have hmin_lip : |a - b| ≤ |D.h * (D.s_e - histTimeI s0 D.s_e τ) - D.h * (D.s_e - histTimeI D.s₀ D.s_e τ)| := by
      dsimp only [a, b]
      rw [abs_le]
      constructor
      · have h1 : min (α₀ * D.L) (D.h * (D.s_e - histTimeI D.s₀ D.s_e τ)) ≤ α₀ * D.L := min_le_left _ _
        have h2 : min (α₀ * D.L) (D.h * (D.s_e - histTimeI D.s₀ D.s_e τ)) ≤ D.h * (D.s_e - histTimeI D.s₀ D.s_e τ) := min_le_right _ _
        have h3 := abs_nonneg (D.h * (D.s_e - histTimeI s0 D.s_e τ) - D.h * (D.s_e - histTimeI D.s₀ D.s_e τ))
        have h4 := neg_abs_le (D.h * (D.s_e - histTimeI s0 D.s_e τ) - D.h * (D.s_e - histTimeI D.s₀ D.s_e τ))
        rcases min_cases (α₀ * D.L) (D.h * (D.s_e - histTimeI s0 D.s_e τ)) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> linarith
      · have h1 : min (α₀ * D.L) (D.h * (D.s_e - histTimeI s0 D.s_e τ)) ≤ α₀ * D.L := min_le_left _ _
        have h2 : min (α₀ * D.L) (D.h * (D.s_e - histTimeI s0 D.s_e τ)) ≤ D.h * (D.s_e - histTimeI s0 D.s_e τ) := min_le_right _ _
        have h3 := abs_nonneg (D.h * (D.s_e - histTimeI s0 D.s_e τ) - D.h * (D.s_e - histTimeI D.s₀ D.s_e τ))
        have h4 := le_abs_self (D.h * (D.s_e - histTimeI s0 D.s_e τ) - D.h * (D.s_e - histTimeI D.s₀ D.s_e τ))
        rcases min_cases (α₀ * D.L) (D.h * (D.s_e - histTimeI D.s₀ D.s_e τ)) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> linarith
    have heq2 : D.h * (D.s_e - histTimeI s0 D.s_e τ) - D.h * (D.s_e - histTimeI D.s₀ D.s_e τ) =
        -(D.h * (histTimeI s0 D.s_e τ - histTimeI D.s₀ D.s_e τ)) := by ring
    rw [heq2, abs_neg, abs_mul, abs_of_pos hh_pos] at hmin_lip
    calc |a - b| ≤ D.h * |histTimeI s0 D.s_e τ - histTimeI D.s₀ D.s_e τ| := hmin_lip
      _ ≤ D.h * |s0 - D.s₀| := mul_le_mul_of_nonneg_left hs_diff hh_pos.le
      _ ≤ D.h * (log 2 / D.h) := mul_le_mul_of_nonneg_left hs0_close hh_pos.le
      _ = log 2 := mul_div_cancel₀ _ hh_pos.ne'
  have hba : -log 2 ≤ a - b ∧ a - b ≤ log 2 := abs_le.1 hab
  change (1 / 2 : ℝ) * exp (-b) ≤ exp (-a) ∧ exp (-a) ≤ 2 * exp (-b)
  constructor
  · calc (1 / 2 : ℝ) * exp (-b) = exp (-log 2) * exp (-b) := by rw [exp_neg (log 2), exp_log two_pos, one_div]
      _ = exp (-(log 2 + b)) := by rw [← exp_add]; congr 1; ring
      _ ≤ exp (-a) := exp_le_exp.2 (by linarith only [hba.2])
  · calc exp (-a) ≤ exp (log 2 - b) := exp_le_exp.2 (by linarith only [hba.1])
      _ = exp (log 2) * exp (-b) := by rw [sub_eq_add_neg, exp_add]
      _ = 2 * exp (-b) := by rw [exp_log two_pos]

/-! ### Part 2: Unified smooth-center `H1D j` graph solver for ALL `0 < k ≤ 3 / 2` -/

/-- Unified smooth-center `H1D j` graph solver for ALL `0 < k ≤ 3 / 2` (`sqg.tex` §§9.1–9.6):
dispatches `very_small_k_graph_solver` when `0 < k < D.Q ^ (-3010 : ℝ)` (where `D.h ≤ S.sigma κ_f 0`
is impossible for `L ≥ L₀`) and `mid_freq_graph_solver` when `D.Q ^ (-3010 : ℝ) ≤ k ≤ 3 / 2`. -/
theorem center_graph_solver {S : Shear} {c C cr Cr α₀ C_fr : ℝ} (hS : GoodShear S c C)
    (hcr : 0 < cr) (hCr : 0 ≤ Cr) (hα₀ : 0 < α₀) (hCfr : 0 ≤ C_fr) (m : ℕ) :
    ∃ C_ctr L₀ : ℝ, 0 < C_ctr ∧ 1 ≤ L₀ ∧
      ∀ (D : SmoothCoeffsData S cr Cr α₀ C_fr), L₀ ≤ D.L →
        ∀ {k : ℝ} (hk : 0 < k), k ≤ 3 / 2 →
          let κ_f := k * D.lamf
          ∃ (ZSol : ∀ (j : ℕ), j ≤ m →
              (ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) → ℝ → ℝ →
              C(Icc D.s₀ D.s_e, H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j)),
            (∀ (j : ℕ) (hj : j ≤ m) (F₁ F₂ : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j)
              (α₁ α₂ β₁ β₂ t M₁ M₂ : ℝ),
              AEStronglyMeasurable F₁ (volume.restrict (Icc D.s₀ D.s_e)) → (∀ τ ∈ Icc D.s₀ D.s_e, ‖F₁ τ‖ ≤ M₁) →
              AEStronglyMeasurable F₂ (volume.restrict (Icc D.s₀ D.s_e)) → (∀ τ ∈ Icc D.s₀ D.s_e, ‖F₂ τ‖ ≤ M₂) →
              ∀ s : Icc D.s₀ D.s_e,
                ZSol j hj (fun τ => F₁ τ + t • F₂ τ) (α₁ + t * α₂) (β₁ + t * β₂) s =
                  ZSol j hj F₁ α₁ β₁ s + t • ZSol j hj F₂ α₂ β₂ s) ∧
            (∀ {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) (F : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j)
              (α β M : ℝ),
              AEStronglyMeasurable F (volume.restrict (Icc D.s₀ D.s_e)) → (∀ τ ∈ Icc D.s₀ D.s_e, ‖F τ‖ ≤ M) →
              ∀ s : Icc D.s₀ D.s_e,
                inclPairCLM hS hij (ZSol j hj F α β s) =
                  ZSol i (hij.trans hj) (fun τ => inclPairCLM hS hij (F τ)) α β s) ∧
            (∀ (j : ℕ) (hj : j ≤ m) (F : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) (α β M : ℝ),
              AEStronglyMeasurable F (volume.restrict (Icc D.s₀ D.s_e)) → (∀ τ ∈ Icc D.s₀ D.s_e, ‖F τ‖ ≤ M) →
              (∀ t : Icc D.s₀ D.s_e,
                ZSol j hj F α β t = ZSol j hj F α β ⟨D.s₀, left_mem_Icc.2 (D.s0_lt_se hS).le⟩ +
                  ∫ τ in D.s₀..(t : ℝ),
                    ((if h : 0 < k * D.lam τ then graphOpPair hS j h (D.B τ) else 0)
                      (ZSol j hj F α β (Set.projIcc D.s₀ D.s_e (D.s0_lt_se hS).le τ)) + F τ)) ∧
              (∀ s : Icc D.s₀ D.s_e,
                ‖ZSol j hj F α β s‖ / D.wt s ≤
                  D.Q ^ C_ctr * ((if D.h ≤ S.sigma κ_f 0 then |α| + |β| else 0) +
                    ∫ τ in D.s₀..D.s_e, ‖F τ‖ / D.wt τ)) ∧
              (D.h ≤ S.sigma κ_f 0 →
                frozenGrowCoord hS κ_f (toPair2CLM hS j (ZSol j hj F α β ⟨D.s_e, right_mem_Icc.2 (D.s0_lt_se hS).le⟩)) = α ∧
                -frozenGrowCoord hS κ_f (toPair1CLM hS j (ZSol j hj F α β ⟨D.s_e, right_mem_Icc.2 (D.s0_lt_se hS).le⟩)) = β ∧
                ∀ (W_re_f W_im_f : H1D S.P.lo S.P.hi j),
                  graphOpSingle hS j (mul_pos hk (D.lamf_pos hS)) 0 W_re_f = (-S.zOf κ_f 0) • W_im_f →
                  graphOpSingle hS j (mul_pos hk (D.lamf_pos hS)) 0 W_im_f = S.zOf κ_f 0 • W_re_f →
                  evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_re_f) = qOfL2 hS κ_f 0 →
                  oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_re_f) = 0 →
                  evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_im_f) = 0 →
                  oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_im_f) = pOfL2 hS κ_f 0 →
                  ‖ZSol j hj F α β ⟨D.s_e, right_mem_Icc.2 (D.s0_lt_se hS).le⟩ -
                      (α • W_re_f - β • W_im_f, -(β • W_re_f + α • W_im_f))‖ ≤
                    D.Q ^ C_ctr * (∫ τ in D.s₀..D.s_e, ‖F τ‖ / D.wt τ) +
                      (D.L ^ C_ctr / D.Q) * (|α| + |β|))) := by
  classical
  obtain ⟨C_sm, L_sm, hCsm_pos, hLsm1, hsm⟩ :=
    very_small_k_graph_solver (S := S) (cr := cr) (Cr := Cr) (α₀ := α₀) (C_fr := C_fr) hS hCr m
  obtain ⟨C_mid, L_mid, hCmid_pos, hLmid1, hmid⟩ :=
    mid_freq_graph_solver (S := S) (c := c) (C := C) (cr := cr) (Cr := Cr) (α₀ := α₀) (C_fr := C_fr)
      hS hcr hCr hα₀ hCfr m
  obtain ⟨C_qp, hCqp_pos, hCqp⟩ := crit_qP_norm_le hS
  have hlamC_pos : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  set C_ctr : ℝ := max C_sm C_mid
  set K_sub : ℝ := 18 * C_qp * S.lamC⁻¹ + S.lamC + 10
  set L₀ : ℝ := max (max L_sm L_mid) (max (exp 2) (exp (|(25 : ℝ)| + |log (1 / K_sub)| + 1)))
  have hL0_ge1 : 1 ≤ L₀ := hLsm1.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C_ctr, L₀, lt_of_lt_of_le hCsm_pos (le_max_left _ _), hL0_ge1, fun D hL {k} hk hk_hi => ?_⟩
  have hL_sm : L_sm ≤ D.L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL_mid : L_mid ≤ D.L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL_e2 : exp 2 ≤ D.L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL_Ksub : exp (|(25 : ℝ)| + |log (1 / K_sub)| + 1) ≤ D.L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hQpos : 0 < D.Q := D.Q_pos
  have hQ1 : 1 ≤ D.Q := D.Q_ge_one
  have hLpos : 0 < D.L := D.L_pos
  have hL1 : 1 ≤ D.L := D.hL_ge
  rcases le_or_gt (D.Q ^ (-3010 : ℝ)) k with hk_mid | hk_small
  · obtain ⟨ZSol, hlin, hinc, hprops⟩ := hmid D hL_mid hk_mid hk_hi
    refine ⟨ZSol, hlin, hinc, fun j hj F α β M hFm hFb => ?_⟩
    obtain ⟨hmild, hbd, hsup⟩ := hprops j hj F α β M hFm hFb
    have hQC : D.Q ^ C_mid ≤ D.Q ^ C_ctr := rpow_le_rpow_of_exponent_le hQ1 (le_max_right _ _)
    have hLC : D.L ^ C_mid ≤ D.L ^ C_ctr := rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)
    have hIF_nn : 0 ≤ ∫ τ in D.s₀..D.s_e, ‖F τ‖ / D.wt τ :=
      intervalIntegral.integral_nonneg (D.s0_lt_se hS).le fun τ _ => div_nonneg (norm_nonneg _) (D.wt_pos τ).le
    refine ⟨hmild, fun s => (hbd s).trans (mul_le_mul_of_nonneg_right hQC (by split_ifs <;> positivity)), fun hs => ?_⟩
    obtain ⟨hp1, hp2, hal⟩ := hsup hs
    refine ⟨hp1, hp2, fun Wre Wim h1 h2 h3 h4 h5 h6 => (hal Wre Wim h1 h2 h3 h4 h5 h6).trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_right hQC hIF_nn)
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hLC hQpos.le) (by positivity))
  · -- Very-small-`k` regime: `0 < k < D.Q ^ (-3010)` ⇒ `¬ (D.h ≤ S.sigma (k * D.lamf) 0)`!
    have hno_sup : ¬ (D.h ≤ S.sigma (k * D.lamf) 0) := by
      intro hsup
      set κ_f := k * D.lamf
      have hκf_pos : 0 < κ_f := mul_pos hk (D.lamf_pos hS)
      have hσ_pos : 0 < S.sigma κ_f 0 := lt_of_lt_of_le (D.h_pos hS) hsup
      have hz_pos : 0 < S.zOf κ_f 0 := pos_of_mul_pos_right hσ_pos hκf_pos.le
      have hΔf : S.Delta κ_f 0 < 0 := by
        have hex : ∃ z q Pv, S.IsCritical κ_f 0 z q Pv := by
          by_contra hno
          unfold Shear.zOf at hz_pos
          rw [dite_eq_right_iff.2 fun h => absurd h hno] at hz_pos
          linarith
        exact (critical_iff hS κ_f 0 hκf_pos le_rfl).1 hex
      have hL25_Q : K_sub * D.L ^ (25 : ℝ) ≤ D.Q := by
        have h1 := rpow_le_mul_Q (L := D.L) (p := 25) (ε := 1 / K_sub) (by positivity) hL_Ksub
        rw [← D.hQ_eq, one_div_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < K_sub)] at h1
        linarith only [h1]
      have hκf_hi : κ_f < D.Q ^ (-3009 : ℝ) := by
        have hlam_Q : D.lamf ≤ D.Q := by
          have h1 : D.lamf ≤ K_sub * D.L ^ (25 : ℝ) := by
            have hL25 : 1 ≤ D.L ^ (25 : ℝ) := one_le_rpow hL1 (by norm_num)
            have hKlam : S.lamC ≤ K_sub := by dsimp [K_sub]; linarith [mul_pos (by positivity : (0 : ℝ) < 18 * C_qp) (inv_pos.2 hlamC_pos)]
            calc D.lamf ≤ S.lamC := D.hlamf_lt.le
              _ ≤ K_sub := hKlam
              _ ≤ K_sub * D.L ^ (25 : ℝ) := le_mul_of_one_le_right (by positivity) hL25
          exact h1.trans hL25_Q
        calc κ_f = k * D.lamf := rfl
          _ < D.Q ^ (-3010 : ℝ) * D.Q := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hk_small hlam_Q hk.le hQpos
          _ = D.Q ^ (-3009 : ℝ) := by rw [← rpow_add_one hQpos.ne']; norm_num
      have hκf_lt1 : κ_f < 1 := hκf_hi.trans_le (by
        rw [rpow_neg hQpos.le]; exact inv_le_one_of_one_le₀ (one_le_rpow hQ1 (by norm_num)))
      have hκ78 : κ_f * ellRaw κ_f ≤ 9 * κ_f ^ (7 / 8 : ℝ) := by
        have hlog : log (1 / κ_f) ≤ (1 / κ_f) ^ (1 / 8 : ℝ) / (1 / 8) :=
          log_le_rpow_div (one_div_pos.2 hκf_pos) (by norm_num)
        have hpow : (1 / κ_f) ^ (1 / 8 : ℝ) = κ_f ^ (-(1 / 8 : ℝ)) := by
          rw [one_div, inv_rpow hκf_pos.le, rpow_neg hκf_pos.le]
        rw [hpow] at hlog
        have hge1' : 1 ≤ κ_f ^ (-(1 / 8 : ℝ)) := by
          rw [rpow_neg hκf_pos.le]
          exact (one_le_inv₀ (rpow_pos_of_pos hκf_pos _)).2
            ((rpow_le_rpow hκf_pos.le hκf_lt1.le (by norm_num)).trans_eq (one_rpow _))
        have hell : ellRaw κ_f ≤ 9 * κ_f ^ (-(1 / 8 : ℝ)) := by
          unfold ellRaw; linarith [max_le (by linarith : log (1 / κ_f) ≤ 8 * κ_f ^ (-(1 / 8 : ℝ))) (by positivity : (0 : ℝ) ≤ 8 * κ_f ^ (-(1 / 8 : ℝ)))]
        calc κ_f * ellRaw κ_f ≤ κ_f * (9 * κ_f ^ (-(1 / 8 : ℝ))) := mul_le_mul_of_nonneg_left hell hκf_pos.le
          _ = 9 * (κ_f ^ (1 : ℝ) * κ_f ^ (-(1 / 8 : ℝ))) := by rw [rpow_one]; ring
          _ = 9 * κ_f ^ (7 / 8 : ℝ) := by rw [← rpow_add hκf_pos]; congr 2; norm_num
      have h78_hi : κ_f ^ (7 / 8 : ℝ) < D.Q ^ (-2000 : ℝ) := by
        calc κ_f ^ (7 / 8 : ℝ) < (D.Q ^ (-3009 : ℝ)) ^ (7 / 8 : ℝ) :=
              rpow_lt_rpow hκf_pos.le hκf_hi (by norm_num)
          _ = D.Q ^ (-3009 * (7 / 8 : ℝ)) := by rw [← rpow_mul hQpos.le]
          _ ≤ D.Q ^ (-2000 : ℝ) := rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
      have hz_hi := (hCqp hκf_pos le_rfl hΔf).2
      rw [add_zero, mul_one] at hz_hi
      have hsup_bd : (S.lamC / 2) / D.L ^ 12 < (9 * C_qp) * D.Q ^ (-2000 : ℝ) := by
        calc (S.lamC / 2) / D.L ^ 12 ≤ D.h := by rw [D.hh_eq]; exact div_le_div_of_nonneg_right D.hlamf_lo (by positivity)
          _ ≤ κ_f * S.zOf κ_f 0 := hsup
          _ ≤ κ_f * (C_qp * ellRaw κ_f) := mul_le_mul_of_nonneg_left hz_hi hκf_pos.le
          _ = C_qp * (κ_f * ellRaw κ_f) := by ring
          _ ≤ C_qp * (9 * κ_f ^ (7 / 8 : ℝ)) := mul_le_mul_of_nonneg_left hκ78 hCqp_pos.le
          _ < C_qp * (9 * D.Q ^ (-2000 : ℝ)) := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h78_hi (by norm_num)) hCqp_pos
          _ = (9 * C_qp) * D.Q ^ (-2000 : ℝ) := by ring
      have hL12_le : D.L ^ 12 ≤ D.L ^ (25 : ℝ) := by
        rw [← rpow_natCast D.L 12]; exact rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      have hK18_le : 18 * C_qp * S.lamC⁻¹ ≤ K_sub := by dsimp [K_sub]; linarith
      have hQ_ge_18 : (18 * C_qp * S.lamC⁻¹) * D.L ^ 12 ≤ D.Q :=
        (mul_le_mul hK18_le hL12_le (pow_pos hLpos 12).le (by positivity)).trans hL25_Q
      have hQ2000_le : D.Q ≤ D.Q ^ (2000 : ℝ) :=
        (rpow_one D.Q).symm.trans_le (rpow_le_rpow_of_exponent_le hQ1 (by norm_num))
      have hcontra : (9 * C_qp) * D.Q ^ (-2000 : ℝ) ≤ (S.lamC / 2) / D.L ^ 12 := by
        rw [rpow_neg hQpos.le, ← div_eq_mul_inv, div_le_div_iff₀ (rpow_pos_of_pos hQpos _) (pow_pos hLpos 12)]
        have h1 : (9 * C_qp) * D.L ^ 12 = (S.lamC / 2) * ((18 * C_qp * S.lamC⁻¹) * D.L ^ 12) := by
          field_simp [hlamC_pos.ne']; ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left (hQ_ge_18.trans hQ2000_le) (by positivity)
      linarith
    obtain ⟨ZSol0, hlin0, hinc0, hprops0⟩ := hsm D hL_sm hk hk_small.le
    refine ⟨fun j hj F _ _ => ZSol0 j hj F,
      fun j hj F₁ F₂ _ _ _ _ t M₁ M₂ h1m h1b h2m h2b s => hlin0 j hj F₁ F₂ t M₁ M₂ h1m h1b h2m h2b s,
      fun hij hj F _ _ M hFm hFb s => hinc0 hij hj F M hFm hFb s,
      fun j hj F α β M hFm hFb => ?_⟩
    obtain ⟨hz0, hmild0, hbd0⟩ := hprops0 j hj F M hFm hFb
    have hQC : D.Q ^ C_sm ≤ D.Q ^ C_ctr := rpow_le_rpow_of_exponent_le hQ1 (le_max_left _ _)
    have hIF_nn : 0 ≤ ∫ τ in D.s₀..D.s_e, ‖F τ‖ / D.wt τ :=
      intervalIntegral.integral_nonneg (D.s0_lt_se hS).le fun τ _ => div_nonneg (norm_nonneg _) (D.wt_pos τ).le
    refine ⟨fun t => by rw [hz0, zero_add]; exact hmild0 t,
      fun s => by
        rw [ite_eq_right_iff.2 fun h => absurd h hno_sup, zero_add]
        exact (hbd0 s).trans (mul_le_mul_of_nonneg_right hQC hIF_nn),
      fun hs => absurd hs hno_sup⟩

/-! ### Part 3: Affine-rescaled `[0, 1]` Mode-0 solver with quantitative continuity -/

open Classical in
/-- Rescaled mode-0 solver on `Icc 0 1`: for bounded `AEStronglyMeasurable` `f : ℝ → H1D lo hi j`
on `Icc 0 1`, `modeZeroRescaled j s0 s_e f τ = ∫ u in 0..τ, (s_e - s0) • f u`. -/
def modeZeroRescaled {lo hi : ℝ} (j : ℕ) (s0 s_e : ℝ) (f : ℝ → H1D lo hi j) :
    C(Icc (0 : ℝ) 1, H1D lo hi j) :=
  if h : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)) ∧ ∃ M, ∀ τ ∈ Icc (0 : ℝ) 1, ‖f τ‖ ≤ M then
    ⟨fun τ => ∫ u in (0 : ℝ)..τ.1, (s_e - s0) • f u, by
      have hM_nn : 0 ≤ max h.2.choose 0 := le_max_right _ _
      have hfb : ∀ u ∈ Icc (0 : ℝ) 1, ‖(s_e - s0) • f u‖ ≤ |s_e - s0| * max h.2.choose 0 := fun u hu => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((h.2.choose_spec u hu).trans (le_max_left _ _)) (abs_nonneg _)
      have hint : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
          IntervalIntegrable (fun u => (s_e - s0) • f u) volume a b := fun a b ha hb => by
        rw [intervalIntegrable_iff]
        exact IntegrableOn.mono_set (memLp_one_iff_integrable.1 (memLp_one_Icc_of_bdd (h.1.const_smul (s_e - s0)) hfb))
          (Ioc_subset_Icc_self.trans (uIcc_subset_Icc ha hb))
      rw [Metric.continuous_iff]
      intro τ ε hε
      set C_lip := |s_e - s0| * max h.2.choose 0 + 1
      refine ⟨ε / C_lip, div_pos hε (by positivity), fun σ hσ => ?_⟩
      rw [dist_eq_norm]
      have hsub : (∫ u in (0 : ℝ)..σ.1, (s_e - s0) • f u) - (∫ u in (0 : ℝ)..τ.1, (s_e - s0) • f u) =
          ∫ u in τ.1..σ.1, (s_e - s0) • f u :=
        (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
          (hint 0 τ.1 (left_mem_Icc.2 zero_le_one) τ.2) (hint τ.1 σ.1 τ.2 σ.2))).symm
      rw [hsub]
      have hnbd : ‖∫ u in τ.1..σ.1, (s_e - s0) • f u‖ ≤ (|s_e - s0| * max h.2.choose 0) * |σ.1 - τ.1| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun u hu =>
          hfb u ((uIcc_subset_Icc τ.2 σ.2) (uIoc_subset_uIcc hu))
      have hd : |σ.1 - τ.1| < ε / C_lip := by simpa [Subtype.dist_eq, Real.dist_eq] using hσ
      calc ‖∫ u in τ.1..σ.1, (s_e - s0) • f u‖
          ≤ (|s_e - s0| * max h.2.choose 0) * |σ.1 - τ.1| := hnbd
        _ ≤ C_lip * |σ.1 - τ.1| := mul_le_mul_of_nonneg_right (by dsimp [C_lip]; linarith) (abs_nonneg _)
        _ < C_lip * (ε / C_lip) := mul_lt_mul_of_pos_left hd (by positivity)
        _ = ε := mul_div_cancel₀ _ (by positivity)⟩
  else 0

lemma modeZeroRescaled_apply {lo hi : ℝ} (j : ℕ) (s0 s_e : ℝ) {f : ℝ → H1D lo hi j} {M : ℝ}
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)))
    (hfb : ∀ τ ∈ Icc (0 : ℝ) 1, ‖f τ‖ ≤ M) (τ : Icc (0 : ℝ) 1) :
    modeZeroRescaled j s0 s_e f τ = ∫ u in (0 : ℝ)..τ.1, (s_e - s0) • f u := by
  have hcond : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)) ∧ ∃ M', ∀ τ ∈ Icc (0 : ℝ) 1, ‖f τ‖ ≤ M' :=
    ⟨hfm, ⟨M, hfb⟩⟩
  unfold modeZeroRescaled
  rw [dite_eq_left hcond]; rfl

theorem modeZeroRescaled_props {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {s0 s_e : ℝ} (hs0e : s0 < s_e) {wt : ℝ → ℝ}
    (hwt_cont : ContinuousOn wt (Icc s0 s_e)) (hwt_pos : ∀ t ∈ Icc s0 s_e, 0 < wt t)
    (hwt_mono : MonotoneOn wt (Icc s0 s_e)) :
    -- 1. Linearity
    (∀ (j : ℕ) (f₁ f₂ : ℝ → H1D lo hi j) (t M₁ M₂ : ℝ),
      AEStronglyMeasurable f₁ (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖f₁ τ‖ ≤ M₁) →
      AEStronglyMeasurable f₂ (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖f₂ τ‖ ≤ M₂) →
      ∀ τ : Icc (0 : ℝ) 1,
        modeZeroRescaled j s0 s_e (fun u => f₁ u + t • f₂ u) τ =
          modeZeroRescaled j s0 s_e f₁ τ + t • modeZeroRescaled j s0 s_e f₂ τ) ∧
    -- 2. `H1D.inclCLM` consistency
    (∀ {i j : ℕ} (hij : i ≤ j) (f : ℝ → H1D lo hi j) (M : ℝ),
      AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖f τ‖ ≤ M) →
      ∀ τ : Icc (0 : ℝ) 1,
        H1D.inclCLM hlo hlt hij (modeZeroRescaled j s0 s_e f τ) =
          modeZeroRescaled i s0 s_e (fun u => H1D.inclCLM hlo hlt hij (f u)) τ) ∧
    -- 3. Exact `s`-time mild ODE and weighted bound
    (∀ (j : ℕ) (f : ℝ → H1D lo hi j) (M : ℝ),
      AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖f τ‖ ≤ M) →
      let F : ℝ → H1D lo hi j := fun σ => f ((σ - s0) / (s_e - s0))
      let z_s : ℝ → H1D lo hi j := fun σ =>
        modeZeroRescaled j s0 s_e f (Set.projIcc (0 : ℝ) 1 zero_le_one ((σ - s0) / (s_e - s0)))
      (∀ s₁ ∈ Icc s0 s_e, ∀ s₂ ∈ Icc s0 s_e,
        IntervalIntegrable F volume s₁ s₂ ∧ z_s s₂ - z_s s₁ = ∫ σ in s₁..s₂, F σ) ∧
      (∀ τ : Icc (0 : ℝ) 1,
        ‖modeZeroRescaled j s0 s_e f τ‖ / wt (histTimeI s0 s_e τ.1) ≤
          ∫ σ in s0..s_e, ‖F σ‖ / wt σ)) := by
  have hm0 := modeZeroSol_props hlo hlt hs0e.le hwt_cont hwt_pos hwt_mono
  have heq_m0 : ∀ (j : ℕ) (f : ℝ → H1D lo hi j) (M : ℝ),
      AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖f τ‖ ≤ M) →
      ∀ τ : Icc (0 : ℝ) 1,
        modeZeroRescaled j s0 s_e f τ =
          modeZeroSol j s0 (fun σ => f ((σ - s0) / (s_e - s0))) (histTimeI s0 s_e τ.1) := by
    intro j f M hfm hfb τ
    rw [modeZeroRescaled_apply j s0 s_e hfm hfb τ]
    unfold modeZeroSol
    have h0 : histTimeI s0 s_e 0 = s0 := by unfold histTimeI; ring
    have h1 := intervalIntegral_histTimeI s0 s_e 0 τ.1 (fun σ => f ((σ - s0) / (s_e - s0)))
    rw [h0] at h1
    rw [← h1]
    exact intervalIntegral.integral_congr fun u _ => by rw [histTimeI_left_inv hs0e]
  refine ⟨?_, ?_, ?_⟩
  · intro j f₁ f₂ t M₁ M₂ h1m h1b h2m h2b τ
    have hcm : AEStronglyMeasurable (fun u => f₁ u + t • f₂ u) (volume.restrict (Icc (0 : ℝ) 1)) :=
      h1m.add (h2m.const_smul t)
    have hcb : ∀ u ∈ Icc (0 : ℝ) 1, ‖f₁ u + t • f₂ u‖ ≤ max M₁ 0 + |t| * max M₂ 0 := fun u hu => by
      refine (norm_add_le _ _).trans (add_le_add ((h1b u hu).trans (le_max_left _ _)) ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((h2b u hu).trans (le_max_left _ _)) (abs_nonneg _)
    rw [heq_m0 j _ _ hcm hcb τ, heq_m0 j f₁ M₁ h1m h1b τ, heq_m0 j f₂ M₂ h2m h2b τ]
    exact hm0.1 j (fun σ => f₁ ((σ - s0) / (s_e - s0))) (fun σ => f₂ ((σ - s0) / (s_e - s0))) t M₁ M₂
      (aestronglyMeasurable_comp_histTimeI_inv hs0e h1m)
      (fun σ hσ => h1b _ (histTimeI_inv_mapsTo_Icc hs0e hσ))
      (aestronglyMeasurable_comp_histTimeI_inv hs0e h2m)
      (fun σ hσ => h2b _ (histTimeI_inv_mapsTo_Icc hs0e hσ))
      (histTimeI s0 s_e τ.1) (histTimeI_mapsTo_Icc hs0e.le τ.2)
  · intro i j hij f M hfm hfb τ
    have him : AEStronglyMeasurable (fun u => H1D.inclCLM hlo hlt hij (f u)) (volume.restrict (Icc (0 : ℝ) 1)) :=
      (H1D.inclCLM hlo hlt hij).continuous.comp_aestronglyMeasurable hfm
    have hib : ∀ u ∈ Icc (0 : ℝ) 1, ‖H1D.inclCLM hlo hlt hij (f u)‖ ≤ ‖H1D.inclCLM hlo hlt hij‖ * max M 0 := fun u hu =>
      ((H1D.inclCLM hlo hlt hij).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hfb u hu).trans (le_max_left _ _)) (norm_nonneg _))
    rw [heq_m0 j f M hfm hfb τ, heq_m0 i _ _ him hib τ]
    exact hm0.2.1 hij (fun σ => f ((σ - s0) / (s_e - s0))) M
      (aestronglyMeasurable_comp_histTimeI_inv hs0e hfm)
      (fun σ hσ => hfb _ (histTimeI_inv_mapsTo_Icc hs0e hσ))
      (histTimeI s0 s_e τ.1) (histTimeI_mapsTo_Icc hs0e.le τ.2)
  · intro j f M hfm hfb
    have hFm := aestronglyMeasurable_comp_histTimeI_inv hs0e hfm
    have hFb : ∀ σ ∈ Icc s0 s_e, ‖f ((σ - s0) / (s_e - s0))‖ ≤ M := fun σ hσ =>
      hfb _ (histTimeI_inv_mapsTo_Icc hs0e hσ)
    have h3 := hm0.2.2 j (fun σ => f ((σ - s0) / (s_e - s0))) M hFm hFb
    have hz_eq : ∀ σ ∈ Icc s0 s_e,
        modeZeroRescaled j s0 s_e f (Set.projIcc (0 : ℝ) 1 zero_le_one ((σ - s0) / (s_e - s0))) =
          modeZeroSol j s0 (fun u => f ((u - s0) / (s_e - s0))) σ := fun σ hσ => by
      rw [heq_m0 j f M hfm hfb]
      have hmem := histTimeI_inv_mapsTo_Icc hs0e hσ
      have hp : (Set.projIcc (0 : ℝ) 1 zero_le_one ((σ - s0) / (s_e - s0)) : ℝ) = (σ - s0) / (s_e - s0) := by
        simp [Set.projIcc_of_mem zero_le_one hmem]
      rw [hp, histTimeI_right_inv hs0e]
    refine ⟨fun s₁ hs₁ s₂ hs₂ => ?_, fun τ => ?_⟩
    · dsimp only; rw [hz_eq s₂ hs₂, hz_eq s₁ hs₁]
      exact h3.2.1 s₁ hs₁ s₂ hs₂
    · rw [heq_m0 j f M hfm hfb τ]
      exact h3.2.2 (histTimeI s0 s_e τ.1) (histTimeI_mapsTo_Icc hs0e.le τ.2)

/-- Quantitative continuity of `modeZeroRescaled` in `(s0, f)` in `C(Icc 0 1, H1D lo hi j)`. -/
lemma modeZeroRescaled_sub_norm_le {lo hi : ℝ} (j : ℕ) {s0₁ s0₂ s_e : ℝ}
    (hs1 : s0₁ < s_e) (hs2 : s0₂ < s_e)
    {f₁ f₂ : ℝ → H1D lo hi j} {M₁ M₂ δ_f : ℝ}
    (h1m : AEStronglyMeasurable f₁ (volume.restrict (Icc (0 : ℝ) 1))) (h1b : ∀ τ ∈ Icc (0 : ℝ) 1, ‖f₁ τ‖ ≤ M₁)
    (h2m : AEStronglyMeasurable f₂ (volume.restrict (Icc (0 : ℝ) 1))) (h2b : ∀ τ ∈ Icc (0 : ℝ) 1, ‖f₂ τ‖ ≤ M₂)
    (hM2 : 0 ≤ M₂) (hδf : 0 ≤ δ_f) (hdiff : ∀ τ ∈ Icc (0 : ℝ) 1, ‖f₁ τ - f₂ τ‖ ≤ δ_f) :
    ‖modeZeroRescaled j s0₁ s_e f₁ - modeZeroRescaled j s0₂ s_e f₂‖ ≤
      |s0₁ - s0₂| * M₂ + (s_e - s0₁) * δ_f := by
  have hL1 : 0 < s_e - s0₁ := sub_pos.2 hs1
  have hL2 : 0 < s_e - s0₂ := sub_pos.2 hs2
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun τ => ?_
  change ‖modeZeroRescaled j s0₁ s_e f₁ τ - modeZeroRescaled j s0₂ s_e f₂ τ‖ ≤ _
  rw [modeZeroRescaled_apply j s0₁ s_e h1m h1b τ, modeZeroRescaled_apply j s0₂ s_e h2m h2b τ]
  have hint1 : IntervalIntegrable (fun u => (s_e - s0₁) • f₁ u) volume 0 τ.1 := by
    rw [intervalIntegrable_iff]
    exact IntegrableOn.mono_set (memLp_one_iff_integrable.1 (memLp_one_Icc_of_bdd (h1m.const_smul (s_e - s0₁))
      (fun u hu => by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left ((h1b u hu).trans (le_max_left M₁ 0)) (abs_nonneg _))))
      (Ioc_subset_Icc_self.trans (uIcc_subset_Icc (left_mem_Icc.2 zero_le_one) τ.2))
  have hint2 : IntervalIntegrable (fun u => (s_e - s0₂) • f₂ u) volume 0 τ.1 := by
    rw [intervalIntegrable_iff]
    exact IntegrableOn.mono_set (memLp_one_iff_integrable.1 (memLp_one_Icc_of_bdd (h2m.const_smul (s_e - s0₂))
      (fun u hu => by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left ((h2b u hu).trans (le_max_left M₂ 0)) (abs_nonneg _))))
      (Ioc_subset_Icc_self.trans (uIcc_subset_Icc (left_mem_Icc.2 zero_le_one) τ.2))
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hbd : ∀ u ∈ uIoc (0 : ℝ) τ.1,
      ‖(s_e - s0₁) • f₁ u - (s_e - s0₂) • f₂ u‖ ≤ |s0₁ - s0₂| * M₂ + (s_e - s0₁) * δ_f := fun u hu => by
    have huI : u ∈ Icc (0 : ℝ) 1 := (uIcc_subset_Icc (left_mem_Icc.2 zero_le_one) τ.2) (uIoc_subset_uIcc hu)
    have hsp : (s_e - s0₁) • f₁ u - (s_e - s0₂) • f₂ u =
        (s0₂ - s0₁) • f₂ u + (s_e - s0₁) • (f₁ u - f₂ u) := by module
    rw [hsp]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (h2b u huI) (abs_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL1]
      exact mul_le_mul_of_nonneg_left (hdiff u huI) hL1.le
  calc ‖∫ u in (0 : ℝ)..τ.1, ((s_e - s0₁) • f₁ u - (s_e - s0₂) • f₂ u)‖
      ≤ (|s0₁ - s0₂| * M₂ + (s_e - s0₁) * δ_f) * |τ.1 - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ ≤ (|s0₁ - s0₂| * M₂ + (s_e - s0₁) * δ_f) * 1 := by
        rw [sub_zero, abs_of_nonneg τ.2.1]
        exact mul_le_mul_of_nonneg_left τ.2.2 (by positivity)
    _ = _ := mul_one _

/-! ### Part 4: Lipschitz operator bound & continuous-residual Neumann perturbation solver -/

/-- Explicit Lipschitz and norm bound for the rescaled graph operator `(s_e - s0) • graphOpPair hS j`
on any safe parameter box depending ONLY on `(S, Cr, m, Q, lamf, k)`. -/
private lemma graphOpPair_rescaled_lip_box {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (Cr : ℝ) (hCr : 0 ≤ Cr) (m : ℕ) :
    ∃ C_box : ℝ, 0 < C_box ∧
      ∀ {Q lamf k : ℝ}, 1 ≤ Q → 0 < lamf → 0 < k → k ≤ 3 / 2 →
        let κ_lo := k * lamf / 2
        let κ_hi := (3 / 2 : ℝ) * (Q ^ (3000 : ℝ) + 1)
        let B_hi := Cr * Q ^ (1500 : ℝ) + 1
        let M_G := C_box * (1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi)
        ∀ (j : ℕ), j ≤ m →
          ∀ {L₁ L₂ lam₁ lam₂ B₁ B₂ : ℝ},
            0 ≤ L₁ → L₁ ≤ 2 * Q ^ (2 : ℕ) →
            0 ≤ L₂ → L₂ ≤ 2 * Q ^ (2 : ℕ) →
            lamf / 2 ≤ lam₁ → lam₁ ≤ Q ^ (3000 : ℝ) + 1 →
            lamf / 2 ≤ lam₂ → lam₂ ≤ Q ^ (3000 : ℝ) + 1 →
            |B₁| ≤ B_hi → |B₂| ≤ B_hi →
            ∀ (hκ₁ : 0 < k * lam₁) (hκ₂ : 0 < k * lam₂),
              ‖L₁ • graphOpPair hS j hκ₁ B₁ - L₂ • graphOpPair hS j hκ₂ B₂‖ ≤
                (M_G * (1 + 2 * Q ^ (2 : ℕ))) * (|L₁ - L₂| + |lam₁ - lam₂| + |B₁ - B₂|) := by
  have hlip_all : ∀ j : Fin (m + 1), ∃ C_l : ℝ, 0 ≤ C_l ∧
      ∀ {κ' κ : ℝ} (hκ' : 0 < κ') (hκ : 0 < κ) (B' B : ℝ),
        ‖graphOpPair hS j.1 hκ B - graphOpPair hS j.1 hκ' B'‖ ≤
          C_l * (|κ - κ'| * (1 + |B| + (min κ' κ)⁻¹) + κ' * |B - B'| +
            max κ' κ * log (max κ' κ / min κ' κ)) :=
    fun j => graphOpPair_sub_opNorm_le hS j.1
  choose C_lip hClip_nn hClip using hlip_all
  set G_base : ℝ := (∑ j : Fin (m + 1), ‖graphOpPair hS j.1 zero_lt_one 0‖) + 1
  set Lip_sum : ℝ := (∑ j : Fin (m + 1), C_lip j) + 1
  have hGbase_pos : 0 < G_base := by
    dsimp [G_base]; linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (m + 1)))) fun r _ => norm_nonneg (graphOpPair hS r.1 zero_lt_one 0)]
  have hLip_pos : 0 < Lip_sum := by
    dsimp [Lip_sum]; linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (m + 1)))) fun r _ => hClip_nn r]
  set C_box : ℝ := 8 * (G_base + Lip_sum)
  refine ⟨C_box, by positivity, fun {Q lamf k} hQ1 hlamf hk hk_hi => ?_⟩
  intro κ_lo κ_hi B_hi M_G j hj L₁ L₂ lam₁ lam₂ B₁ B₂ hL1_nn hL1_hi hL2_nn hL2_hi hlam1_lo hlam1_hi hlam2_lo hlam2_hi hB1 hB2 hκ₁ hκ₂
  have hκlo_pos : 0 < κ_lo := by dsimp [κ_lo]; positivity
  have hQpos_b : 0 < Q := by linarith only [hQ1]
  have hκhi_ge1 : 1 ≤ κ_hi := by
    have h1 : (1 : ℝ) ≤ Q ^ (3000 : ℝ) := one_le_rpow hQ1 (by norm_num)
    dsimp only [κ_hi]; linarith only [h1]
  have hBhi_ge1 : 1 ≤ B_hi := by
    have h1 : (0 : ℝ) ≤ Cr * Q ^ (1500 : ℝ) := mul_nonneg hCr (rpow_pos_of_pos hQpos_b _).le
    dsimp only [B_hi]; linarith only [h1]
  have hκ1_lo : κ_lo ≤ k * lam₁ := by dsimp only [κ_lo]; nlinarith only [hk, hlam1_lo]
  have hκ2_lo : κ_lo ≤ k * lam₂ := by dsimp only [κ_lo]; nlinarith only [hk, hlam2_lo]
  have hκ1_hi : k * lam₁ ≤ κ_hi := by
    dsimp [κ_hi]; exact mul_le_mul hk_hi hlam1_hi (by linarith) (by norm_num)
  have hκ2_hi : k * lam₂ ≤ κ_hi := by
    dsimp [κ_hi]; exact mul_le_mul hk_hi hlam2_hi (by linarith) (by norm_num)
  have hCl_le : C_lip ⟨j, Nat.lt_succ_of_le hj⟩ ≤ Lip_sum := by
    have h := Finset.single_le_sum (f := fun r : Fin (m + 1) => C_lip r)
      (fun r _ => hClip_nn r) (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m + 1)))
    dsimp [Lip_sum]; linarith only [h]
  have hGb_le : ‖graphOpPair hS j zero_lt_one 0‖ ≤ G_base := by
    have h := Finset.single_le_sum (f := fun r : Fin (m + 1) => ‖graphOpPair hS r.1 zero_lt_one 0‖)
      (fun r _ => norm_nonneg _) (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m + 1)))
    dsimp [G_base]; linarith only [h]
  have hmax_log : ∀ {a b : ℝ}, 0 < a → 0 < b →
      max a b * log (max a b / min a b) ≤ max a b * (|a - b| * (min a b)⁻¹) := fun {a b} ha hb => by
    have hmin_pos : 0 < min a b := lt_min ha hb
    have h1 := Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le ha (le_max_left a b)) hmin_pos)
    have hdiff : max a b - min a b = |a - b| := by
      rcases le_total a b with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.2 h), neg_sub]
      · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]
    rw [div_sub_one hmin_pos.ne', hdiff, div_eq_mul_inv] at h1
    exact mul_le_mul_of_nonneg_left h1 (le_trans ha.le (le_max_left a b))
  have hfac_ge1 : 1 ≤ (1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi) :=
    one_le_mul_of_one_le_of_one_le (by linarith [inv_pos.2 hκlo_pos]) (by linarith)
  -- 1. Operator norm bound `‖graphOpPair hS j hκ₁ B₁‖ ≤ M_G`
  have hG1_norm : ‖graphOpPair hS j hκ₁ B₁‖ ≤ M_G := by
    have hsub := hClip ⟨j, Nat.lt_succ_of_le hj⟩ zero_lt_one hκ₁ 0 B₁
    have hmin_inv : (min 1 (k * lam₁))⁻¹ ≤ 1 + κ_lo⁻¹ := by
      rcases le_total 1 (k * lam₁) with h | h
      · rw [min_eq_left h, inv_one]; linarith [inv_pos.2 hκlo_pos]
      · rw [min_eq_right h]
        have : (k * lam₁)⁻¹ ≤ κ_lo⁻¹ := inv_anti₀ hκlo_pos hκ1_lo
        linarith
    have hmax_le : max 1 (k * lam₁) ≤ κ_hi := max_le hκhi_ge1 hκ1_hi
    have hdiff_le : |k * lam₁ - 1| ≤ 1 + κ_hi := by
      rw [abs_le]; constructor <;> linarith
    have ht1 : |k * lam₁ - 1| * (1 + |B₁| + (min 1 (k * lam₁))⁻¹) ≤
        2 * (1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi) := by
      have hmid : 1 + |B₁| + (min 1 (k * lam₁))⁻¹ ≤ 2 * (1 + B_hi + κ_lo⁻¹ + κ_hi) := by
        linarith only [hB1, hmin_inv, hBhi_ge1, hκhi_ge1, inv_pos.2 hκlo_pos]
      calc _ ≤ (1 + κ_hi) * (2 * (1 + B_hi + κ_lo⁻¹ + κ_hi)) :=
            mul_le_mul hdiff_le hmid (by positivity) (by positivity)
        _ = 2 * (1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi) := by ring
    have ht2 : (1 : ℝ) * |B₁ - 0| ≤ (1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi) := by
      rw [one_mul, sub_zero]
      exact (hB1.trans (by linarith only [hκhi_ge1, inv_pos.2 hκlo_pos] : B_hi ≤ 1 + B_hi + κ_lo⁻¹ + κ_hi)).trans
        (le_mul_of_one_le_right (by linarith only [hBhi_ge1, hκhi_ge1, inv_pos.2 hκlo_pos]) (by linarith only [hκhi_ge1]))
    have ht3 : max 1 (k * lam₁) * log (max 1 (k * lam₁) / min 1 (k * lam₁)) ≤
        (1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi) := by
      have hlog_le : log (max 1 (k * lam₁) / min 1 (k * lam₁)) ≤ (1 + κ_hi) * (1 + κ_lo⁻¹) := by
        have hpos : 0 < max 1 (k * lam₁) / min 1 (k * lam₁) := div_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (lt_min zero_lt_one hκ₁)
        have h1 := (Real.log_le_sub_one_of_pos hpos).trans (by linarith : _ - 1 ≤ max 1 (k * lam₁) / min 1 (k * lam₁))
        rw [div_eq_mul_inv] at h1
        exact h1.trans (mul_le_mul (by linarith : max 1 (k * lam₁) ≤ 1 + κ_hi) hmin_inv (inv_nonneg.2 (lt_min zero_lt_one hκ₁).le) (by linarith))
      -- Actually `log (max / min) = log max - log min ≤ max + min⁻¹ ≤ (1 + κ_hi) + (1 + κ_lo⁻¹)`!
      have hlog_add : log (max 1 (k * lam₁) / min 1 (k * lam₁)) ≤ (1 + B_hi + κ_lo⁻¹ + κ_hi) := by
        have hmp : 0 < max 1 (k * lam₁) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have hnp : 0 < min 1 (k * lam₁) := lt_min zero_lt_one hκ₁
        rw [log_div hmp.ne' hnp.ne']
        have h1 : log (max 1 (k * lam₁)) ≤ max 1 (k * lam₁) := (Real.log_le_sub_one_of_pos hmp).trans (by linarith)
        have h2 : -log (min 1 (k * lam₁)) ≤ (min 1 (k * lam₁))⁻¹ := by
          rw [← log_inv]; exact (Real.log_le_sub_one_of_pos (inv_pos.2 hnp)).trans (by linarith)
        linarith
      calc max 1 (k * lam₁) * log (max 1 (k * lam₁) / min 1 (k * lam₁))
          ≤ (1 + κ_hi) * (1 + B_hi + κ_lo⁻¹ + κ_hi) :=
            mul_le_mul (by linarith) hlog_add (log_nonneg ((one_le_div (lt_min zero_lt_one hκ₁)).2 (le_trans (min_le_left _ _) (le_max_left _ _)))) (by linarith)
        _ = (1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi) := by ring
    have hdiff_bd : ‖graphOpPair hS j hκ₁ B₁ - graphOpPair hS j zero_lt_one 0‖ ≤
        4 * Lip_sum * (1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi) := by
      calc _ ≤ C_lip ⟨j, Nat.lt_succ_of_le hj⟩ * (4 * (1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi)) :=
            hsub.trans (mul_le_mul_of_nonneg_left (by linarith) (hClip_nn _))
        _ ≤ Lip_sum * (4 * (1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi)) :=
            mul_le_mul_of_nonneg_right hCl_le (by positivity)
        _ = 4 * Lip_sum * (1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi) := by ring
    have htri : ‖graphOpPair hS j hκ₁ B₁‖ ≤ ‖graphOpPair hS j zero_lt_one 0‖ +
        ‖graphOpPair hS j hκ₁ B₁ - graphOpPair hS j zero_lt_one 0‖ := by
      have heq : graphOpPair hS j hκ₁ B₁ = graphOpPair hS j zero_lt_one 0 +
          (graphOpPair hS j hκ₁ B₁ - graphOpPair hS j zero_lt_one 0) := by abel
      conv_lhs => rw [heq]
      exact norm_add_le _ _
    have hGb_mul : ‖graphOpPair hS j zero_lt_one 0‖ ≤ G_base * (1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi) := by
      rw [mul_assoc]; exact hGb_le.trans (le_mul_of_one_le_right hGbase_pos.le hfac_ge1)
    calc ‖graphOpPair hS j hκ₁ B₁‖
        ≤ (G_base + 4 * Lip_sum) * (1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi) := by linarith
      _ ≤ M_G := by
          dsimp [M_G, C_box]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
  -- 2. Difference bound `‖graphOpPair hS j hκ₁ B₁ - graphOpPair hS j hκ₂ B₂‖ ≤ M_G * (|lam₁ - lam₂| + |B₁ - B₂|)`
  have hG_diff : ‖graphOpPair hS j hκ₁ B₁ - graphOpPair hS j hκ₂ B₂‖ ≤ M_G * (|lam₁ - lam₂| + |B₁ - B₂|) := by
    have hsub := hClip ⟨j, Nat.lt_succ_of_le hj⟩ hκ₂ hκ₁ B₂ B₁
    have hmin_ge : κ_lo ≤ min (k * lam₂) (k * lam₁) := le_min hκ2_lo hκ1_lo
    have hmin_inv : (min (k * lam₂) (k * lam₁))⁻¹ ≤ κ_lo⁻¹ := inv_anti₀ hκlo_pos hmin_ge
    have hmax_le : max (k * lam₂) (k * lam₁) ≤ κ_hi := max_le hκ2_hi hκ1_hi
    have hκ_diff : |k * lam₁ - k * lam₂| ≤ (3 / 2 : ℝ) * |lam₁ - lam₂| := by
      rw [← mul_sub, abs_mul, abs_of_pos hk]
      exact mul_le_mul_of_nonneg_right hk_hi (abs_nonneg _)
    have ht1 : |k * lam₁ - k * lam₂| * (1 + |B₁| + (min (k * lam₂) (k * lam₁))⁻¹) ≤
        2 * (1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi) * |lam₁ - lam₂| := by
      have h1 : 1 + |B₁| + (min (k * lam₂) (k * lam₁))⁻¹ ≤ (1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi) :=
        (by linarith only [hB1, hmin_inv, hκhi_ge1] : 1 + |B₁| + (min (k * lam₂) (k * lam₁))⁻¹ ≤ 1 + B_hi + κ_lo⁻¹ + κ_hi).trans
          (le_mul_of_one_le_right (by linarith only [hBhi_ge1, hκhi_ge1, inv_pos.2 hκlo_pos]) (by linarith only [hκhi_ge1]))
      calc _ ≤ ((3 / 2 : ℝ) * |lam₁ - lam₂|) * ((1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi)) :=
            mul_le_mul hκ_diff h1 (by positivity) (by positivity)
        _ ≤ (2 * |lam₁ - lam₂|) * ((1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi)) :=
            mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (lam₁ - lam₂)]) (by positivity)
        _ = 2 * (1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi) * |lam₁ - lam₂| := by ring
    have ht2 : (k * lam₂) * |B₁ - B₂| ≤ (1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi) * |B₁ - B₂| := by
      have h1 : k * lam₂ ≤ (1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi) :=
        (hκ2_hi.trans (by linarith only [hBhi_ge1, inv_pos.2 hκlo_pos] : κ_hi ≤ 1 + B_hi + κ_lo⁻¹ + κ_hi)).trans
          (le_mul_of_one_le_right (by linarith only [hBhi_ge1, hκhi_ge1, inv_pos.2 hκlo_pos]) (by linarith only [hκhi_ge1]))
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have ht3 : max (k * lam₂) (k * lam₁) * log (max (k * lam₂) (k * lam₁) / min (k * lam₂) (k * lam₁)) ≤
        2 * (1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi) * |lam₁ - lam₂| := by
      have h1 := hmax_log hκ₂ hκ₁
      have hκ_diff' : |k * lam₂ - k * lam₁| ≤ (3 / 2 : ℝ) * |lam₁ - lam₂| := by
        rw [abs_sub_comm]; exact hκ_diff
      calc _ ≤ κ_hi * ((3 / 2 : ℝ) * |lam₁ - lam₂| * κ_lo⁻¹) :=
            h1.trans (mul_le_mul hmax_le
              (mul_le_mul hκ_diff' hmin_inv (inv_nonneg.2 (lt_min hκ₂ hκ₁).le) (by positivity))
              (by positivity) (by linarith))
        _ = (3 / 2 : ℝ) * (κ_lo⁻¹ * κ_hi) * |lam₁ - lam₂| := by ring
        _ ≤ 2 * ((1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi)) * |lam₁ - lam₂| := by
            have h2 : κ_lo⁻¹ * κ_hi ≤ (1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi) :=
              mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith [inv_pos.2 hκlo_pos])
            have h3 : (3 / 2 : ℝ) * (κ_lo⁻¹ * κ_hi) ≤ 2 * ((1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi)) := by
              have : 0 ≤ κ_lo⁻¹ * κ_hi := by positivity
              linarith
            exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
        _ = 2 * (1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi) * |lam₁ - lam₂| := by ring
    calc ‖graphOpPair hS j hκ₁ B₁ - graphOpPair hS j hκ₂ B₂‖
        ≤ C_lip ⟨j, Nat.lt_succ_of_le hj⟩ * (4 * (1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi) * (|lam₁ - lam₂| + |B₁ - B₂|)) := by
          refine hsub.trans (mul_le_mul_of_nonneg_left ?_ (hClip_nn _))
          have hnn1 : 0 ≤ (1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi) * |B₁ - B₂| := by positivity
          linarith
      _ ≤ Lip_sum * (4 * (1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi) * (|lam₁ - lam₂| + |B₁ - B₂|)) :=
          mul_le_mul_of_nonneg_right hCl_le (by positivity)
      _ = (4 * Lip_sum * (1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi)) * (|lam₁ - lam₂| + |B₁ - B₂|) := by ring
      _ ≤ M_G * (|lam₁ - lam₂| + |B₁ - B₂|) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp [M_G, C_box]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
  -- 3. Combine: `L₁ • G₁ - L₂ • G₂ = (L₁ - L₂) • G₁ + L₂ • (G₁ - G₂)`
  have hsp : L₁ • graphOpPair hS j hκ₁ B₁ - L₂ • graphOpPair hS j hκ₂ B₂ =
      (L₁ - L₂) • graphOpPair hS j hκ₁ B₁ + L₂ • (graphOpPair hS j hκ₁ B₁ - graphOpPair hS j hκ₂ B₂) := by module
  rw [hsp]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hL2_nn]
  have h1 : |L₁ - L₂| * ‖graphOpPair hS j hκ₁ B₁‖ ≤ M_G * |L₁ - L₂| := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hG1_norm (abs_nonneg _)
  have h2 : L₂ * ‖graphOpPair hS j hκ₁ B₁ - graphOpPair hS j hκ₂ B₂‖ ≤
      (2 * Q ^ (2 : ℕ)) * (M_G * (|lam₁ - lam₂| + |B₁ - B₂|)) :=
    mul_le_mul hL2_hi hG_diff (norm_nonneg _) (by positivity)
  have hM_nn : 0 ≤ M_G := by dsimp [M_G, C_box]; positivity
  have hQ2_nn : (0 : ℝ) ≤ 2 * Q ^ (2 : ℕ) := by positivity
  calc |L₁ - L₂| * ‖graphOpPair hS j hκ₁ B₁‖ + L₂ * ‖graphOpPair hS j hκ₁ B₁ - graphOpPair hS j hκ₂ B₂‖
      ≤ M_G * |L₁ - L₂| + (2 * Q ^ (2 : ℕ)) * (M_G * (|lam₁ - lam₂| + |B₁ - B₂|)) := add_le_add h1 h2
    _ ≤ (M_G * (1 + 2 * Q ^ (2 : ℕ))) * |L₁ - L₂| + (M_G * (1 + 2 * Q ^ (2 : ℕ))) * (|lam₁ - lam₂| + |B₁ - B₂|) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hM_nn (by linarith)) (abs_nonneg _)
        · have : (2 * Q ^ (2 : ℕ)) * (M_G * (|lam₁ - lam₂| + |B₁ - B₂|)) =
              (M_G * (2 * Q ^ (2 : ℕ))) * (|lam₁ - lam₂| + |B₁ - B₂|) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hM_nn) (by positivity)
    _ = (M_G * (1 + 2 * Q ^ (2 : ℕ))) * (|L₁ - L₂| + |lam₁ - lam₂| + |B₁ - B₂|) := by ring

/-- Helper for `neumann_perturbed_graph_solver`: rescales `center_graph_solver` from `[D.s₀, D.s_e]`
onto `[0, 1]` and packages the opaque rescaled solver `R₀` and continuous-forcing CLM `R0CLM`. -/
private theorem neumann_rescaled_center_ops {S : Shear} {c C cr Cr α₀ C_fr : ℝ} (hS : GoodShear S c C)
    (hcr : 0 < cr) (hCr : 0 ≤ Cr) (hα₀ : 0 < α₀) (hCfr : 0 ≤ C_fr) (m : ℕ)
    {C_ctr : ℝ} (hCctr_pos : 0 < C_ctr)
    (D : SmoothCoeffsData S cr Cr α₀ C_fr) {k : ℝ} (hk : 0 < k)
    (Z_D : ∀ (j : ℕ), j ≤ m →
      (ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) → ℝ → ℝ →
      C(Icc D.s₀ D.s_e, H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j))
    (hZD_lin : ∀ (j : ℕ) (hj : j ≤ m)
      (F₁ F₂ : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) (α₁ α₂ β₁ β₂ t M₁ M₂ : ℝ),
      AEStronglyMeasurable F₁ (volume.restrict (Icc D.s₀ D.s_e)) → (∀ s ∈ Icc D.s₀ D.s_e, ‖F₁ s‖ ≤ M₁) →
      AEStronglyMeasurable F₂ (volume.restrict (Icc D.s₀ D.s_e)) → (∀ s ∈ Icc D.s₀ D.s_e, ‖F₂ s‖ ≤ M₂) →
      ∀ s : Icc D.s₀ D.s_e,
        Z_D j hj (fun σ => F₁ σ + t • F₂ σ) (α₁ + t * α₂) (β₁ + t * β₂) s =
          Z_D j hj F₁ α₁ β₁ s + t • Z_D j hj F₂ α₂ β₂ s)
    (hZD_inc : ∀ {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m)
      (F : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) (α β M : ℝ),
      AEStronglyMeasurable F (volume.restrict (Icc D.s₀ D.s_e)) → (∀ s ∈ Icc D.s₀ D.s_e, ‖F s‖ ≤ M) →
      ∀ s : Icc D.s₀ D.s_e,
        inclPairCLM hS hij (Z_D j hj F α β s) =
          Z_D i (hij.trans hj) (fun σ => inclPairCLM hS hij (F σ)) α β s)
    (hZD_props : ∀ (j : ℕ) (hj : j ≤ m)
      (F : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) (α β M : ℝ),
      AEStronglyMeasurable F (volume.restrict (Icc D.s₀ D.s_e)) → (∀ s ∈ Icc D.s₀ D.s_e, ‖F s‖ ≤ M) →
      (∀ s : Icc D.s₀ D.s_e,
        Z_D j hj F α β s = Z_D j hj F α β ⟨D.s₀, left_mem_Icc.2 (D.s0_lt_se hS).le⟩ +
          ∫ σ in D.s₀..s.1,
            ((if h : 0 < k * D.lam σ then graphOpPair hS j h (D.B σ) else 0)
              (Z_D j hj F α β (Set.projIcc D.s₀ D.s_e (D.s0_lt_se hS).le σ)) + F σ)) ∧
      (∀ s : Icc D.s₀ D.s_e,
        ‖Z_D j hj F α β s‖ / D.wt s.1 ≤
          D.Q ^ C_ctr * ((if D.h ≤ S.sigma (k * D.lamf) 0 then |α| + |β| else 0) +
            ∫ σ in D.s₀..D.s_e, ‖F σ‖ / D.wt σ)) ∧
      (D.h ≤ S.sigma (k * D.lamf) 0 →
        frozenGrowCoord hS (k * D.lamf) (toPair2CLM hS j (Z_D j hj F α β ⟨D.s_e, right_mem_Icc.2 (D.s0_lt_se hS).le⟩)) = α ∧
        -frozenGrowCoord hS (k * D.lamf) (toPair1CLM hS j (Z_D j hj F α β ⟨D.s_e, right_mem_Icc.2 (D.s0_lt_se hS).le⟩)) = β ∧
        ∀ (W_re_f W_im_f : H1D S.P.lo S.P.hi j),
          graphOpSingle hS j (mul_pos hk (D.lamf_pos hS)) 0 W_re_f = (-S.zOf (k * D.lamf) 0) • W_im_f →
          graphOpSingle hS j (mul_pos hk (D.lamf_pos hS)) 0 W_im_f = S.zOf (k * D.lamf) 0 • W_re_f →
          evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_re_f) = qOfL2 hS (k * D.lamf) 0 →
          oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_re_f) = 0 →
          evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_im_f) = 0 →
          oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_im_f) = pOfL2 hS (k * D.lamf) 0 →
          ‖Z_D j hj F α β ⟨D.s_e, right_mem_Icc.2 (D.s0_lt_se hS).le⟩ -
              (α • W_re_f - β • W_im_f, -(β • W_re_f + α • W_im_f))‖ ≤
            D.Q ^ C_ctr * (∫ σ in D.s₀..D.s_e, ‖F σ‖ / D.wt σ) +
              (D.L ^ C_ctr / D.Q) * (|α| + |β|))) :
    let E_j := fun j => H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j
    let Y_j := fun j => C(Icc (0 : ℝ) 1, E_j j)
    let w_lo := exp (-(α₀ * D.L))
    ∃ (R₀ : ∀ (j : ℕ), j ≤ m → (ℝ → E_j j) → ℝ → ℝ → Y_j j)
      (R0CLM : ∀ (j : ℕ), j ≤ m → (Y_j j →L[ℝ] Y_j j)),
      (∀ (j : ℕ) (hj : j ≤ m) (h : Y_j j),
        R0CLM j hj h = R₀ j hj (fun u => h (Set.projIcc (0 : ℝ) 1 zero_le_one u)) 0 0) ∧
      (∀ (j : ℕ) (hj : j ≤ m) (h₁ h₂ : ℝ → E_j j) (α₁ α₂ β₁ β₂ t M₁ M₂ : ℝ),
        AEStronglyMeasurable h₁ (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖h₁ τ‖ ≤ M₁) →
        AEStronglyMeasurable h₂ (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖h₂ τ‖ ≤ M₂) →
        R₀ j hj (fun u => h₁ u + t • h₂ u) (α₁ + t * α₂) (β₁ + t * β₂) =
          R₀ j hj h₁ α₁ β₁ + t • R₀ j hj h₂ α₂ β₂) ∧
      (∀ {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) (h : ℝ → E_j j) (α β M : ℝ),
        AEStronglyMeasurable h (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖h τ‖ ≤ M) →
        postcompC01CLM (inclPairCLM hS hij) (R₀ j hj h α β) =
          R₀ i (hij.trans hj) (fun u => inclPairCLM hS hij (h u)) α β) ∧
      (∀ (j : ℕ) (hj : j ≤ m) (h : ℝ → E_j j) (α β M : ℝ),
        AEStronglyMeasurable h (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖h τ‖ ≤ M) →
        ∀ τ : Icc (0 : ℝ) 1,
          ‖R₀ j hj h α β τ‖ / D.wt (histTimeI D.s₀ D.s_e τ.1) ≤
            D.Q ^ C_ctr * ((if D.h ≤ S.sigma (k * D.lamf) 0 then |α| + |β| else 0) +
              ∫ u in (0 : ℝ)..1, ‖h u‖ / D.wt (histTimeI D.s₀ D.s_e u))) ∧
      (∀ (j : ℕ) (hj : j ≤ m) (h : ℝ → E_j j) (α β M : ℝ),
        AEStronglyMeasurable h (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖h τ‖ ≤ M) →
        0 ≤ M →
        ‖R₀ j hj h α β‖ ≤ (D.Q ^ C_ctr / w_lo) * (|α| + |β| + M)) ∧
      (∀ (j : ℕ) (hj : j ≤ m), ‖R0CLM j hj‖ ≤ D.Q ^ C_ctr / w_lo) ∧
      (∀ {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m),
        (postcompC01CLM (inclPairCLM hS hij)).comp (R0CLM j hj) =
          (R0CLM i (hij.trans hj)).comp (postcompC01CLM (inclPairCLM hS hij))) ∧
      (∀ (j : ℕ) (hj : j ≤ m) (h : ℝ → E_j j) (α β M : ℝ),
        AEStronglyMeasurable h (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖h τ‖ ≤ M) →
        ∀ τ : Icc (0 : ℝ) 1,
          R₀ j hj h α β τ = R₀ j hj h α β ⟨0, left_mem_Icc.2 zero_le_one⟩ +
            ∫ u in (0 : ℝ)..τ.1,
              (((D.s_e - D.s₀) • (if hκ : 0 < k * D.lam (histTimeI D.s₀ D.s_e u) then
                  graphOpPair hS j hκ (D.B (histTimeI D.s₀ D.s_e u)) else 0))
                (R₀ j hj h α β (Set.projIcc (0 : ℝ) 1 zero_le_one u)) + h u)) ∧
      (∀ (j : ℕ) (hj : j ≤ m) (h : ℝ → E_j j) (α β M : ℝ),
        AEStronglyMeasurable h (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖h τ‖ ≤ M) →
        D.h ≤ S.sigma (k * D.lamf) 0 →
        frozenGrowCoord hS (k * D.lamf) (toPair2CLM hS j (R₀ j hj h α β ⟨1, right_mem_Icc.2 zero_le_one⟩)) = α ∧
        -frozenGrowCoord hS (k * D.lamf) (toPair1CLM hS j (R₀ j hj h α β ⟨1, right_mem_Icc.2 zero_le_one⟩)) = β ∧
        ∀ (W_re_f W_im_f : H1D S.P.lo S.P.hi j),
          graphOpSingle hS j (mul_pos hk (D.lamf_pos hS)) 0 W_re_f = (-S.zOf (k * D.lamf) 0) • W_im_f →
          graphOpSingle hS j (mul_pos hk (D.lamf_pos hS)) 0 W_im_f = S.zOf (k * D.lamf) 0 • W_re_f →
          evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_re_f) = qOfL2 hS (k * D.lamf) 0 →
          oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_re_f) = 0 →
          evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_im_f) = 0 →
          oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_im_f) = pOfL2 hS (k * D.lamf) 0 →
          ‖R₀ j hj h α β ⟨1, right_mem_Icc.2 zero_le_one⟩ -
              (α • W_re_f - β • W_im_f, -(β • W_re_f + α • W_im_f))‖ ≤
            D.Q ^ C_ctr * (∫ u in (0 : ℝ)..1, ‖h u‖ / D.wt (histTimeI D.s₀ D.s_e u)) +
              (D.L ^ C_ctr / D.Q) * (|α| + |β|)) := by
  let _ := hcr; let _ := hCr; let _ := hCfr; let _ := hCctr_pos
  have hs0e_D : D.s₀ < D.s_e := D.s0_lt_se hS
  have hLpos : 0 < D.L := D.L_pos
  have hQpos : 0 < D.Q := D.Q_pos
  set L_D : ℝ := D.s_e - D.s₀
  have hLD_pos : 0 < L_D := sub_pos.2 hs0e_D
  set w_lo : ℝ := exp (-(α₀ * D.L))
  have hwlo_pos : 0 < w_lo := exp_pos _
  have hwlo_le_wt : ∀ s : ℝ, w_lo ≤ D.wt s := fun s => exp_le_exp.2 (neg_le_neg (min_le_left _ _))
  have hwt_le1 : ∀ s : ℝ, s ≤ D.s_e → D.wt s ≤ 1 := fun s hs => by
    unfold SmoothCoeffsData.wt
    rw [← exp_zero]
    exact exp_le_exp.2 (neg_nonpos.2 (le_min (mul_nonneg hα₀.le hLpos.le) (mul_nonneg (D.h_pos hS).le (sub_nonneg.2 hs))))
  let E_j := fun j => H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j
  let Y_j := fun j => C(Icc (0 : ℝ) 1, E_j j)
  let sD_map : C(Icc (0 : ℝ) 1, Icc D.s₀ D.s_e) :=
    ⟨fun τ => ⟨histTimeI D.s₀ D.s_e τ.1, histTimeI_mapsTo_Icc hs0e_D.le τ.2⟩,
      ((continuous_const.add (continuous_subtypeVal.mul continuous_const)).subtype_mk _)⟩
  let liftF : ∀ j, (ℝ → E_j j) → (ℝ → E_j j) := fun _ h σ => L_D⁻¹ • h ((σ - D.s₀) / L_D)
  let R₀ : ∀ (j : ℕ), j ≤ m → (ℝ → E_j j) → ℝ → ℝ → Y_j j := fun j hj h α β =>
    (Z_D j hj (liftF j h) α β).comp sD_map
  have hlift_meas : ∀ j (h : ℝ → E_j j) (M : ℝ),
      AEStronglyMeasurable h (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖h τ‖ ≤ M) →
      AEStronglyMeasurable (liftF j h) (volume.restrict (Icc D.s₀ D.s_e)) ∧
      (∀ σ ∈ Icc D.s₀ D.s_e, ‖liftF j h σ‖ ≤ L_D⁻¹ * max M 0) := fun j h M hm hb => by
    refine ⟨(aestronglyMeasurable_comp_histTimeI_inv hs0e_D hm).const_smul L_D⁻¹, fun σ hσ => ?_⟩
    dsimp only [liftF]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hLD_pos)]
    exact mul_le_mul_of_nonneg_left ((hb _ (histTimeI_inv_mapsTo_Icc hs0e_D hσ)).trans (le_max_left _ _)) (inv_pos.2 hLD_pos).le
  have hlift_wint : ∀ j (h : ℝ → E_j j),
      (∫ σ in D.s₀..D.s_e, ‖liftF j h σ‖ / D.wt σ) =
        ∫ u in (0 : ℝ)..1, ‖h u‖ / D.wt (histTimeI D.s₀ D.s_e u) := fun j h => by
    have h0 : histTimeI D.s₀ D.s_e 0 = D.s₀ := by unfold histTimeI; ring
    have h1 : histTimeI D.s₀ D.s_e 1 = D.s_e := by unfold histTimeI; ring
    have hcov := intervalIntegral_histTimeI D.s₀ D.s_e 0 1 (fun σ => ‖liftF j h σ‖ / D.wt σ)
    rw [h0, h1] at hcov
    rw [← hcov]
    refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp only [liftF]
    rw [smul_eq_mul, histTimeI_left_inv hs0e_D, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hLD_pos)]
    dsimp only [L_D]; field_simp [(sub_pos.2 hs0e_D).ne']
  have hR0_lin : ∀ (j : ℕ) (hj : j ≤ m) (h₁ h₂ : ℝ → E_j j) (α₁ α₂ β₁ β₂ t M₁ M₂ : ℝ),
      AEStronglyMeasurable h₁ (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖h₁ τ‖ ≤ M₁) →
      AEStronglyMeasurable h₂ (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖h₂ τ‖ ≤ M₂) →
      R₀ j hj (fun u => h₁ u + t • h₂ u) (α₁ + t * α₂) (β₁ + t * β₂) =
        R₀ j hj h₁ α₁ β₁ + t • R₀ j hj h₂ α₂ β₂ := fun j hj h₁ h₂ α₁ α₂ β₁ β₂ t M₁ M₂ h1m h1b h2m h2b => by
    refine ContinuousMap.ext fun τ => ?_
    have heq_f : liftF j (fun u => h₁ u + t • h₂ u) = fun σ => liftF j h₁ σ + t • liftF j h₂ σ := by
      funext σ; dsimp only [liftF]; rw [smul_add, smul_comm]
    have h1 := hlift_meas j h₁ M₁ h1m h1b
    have h2 := hlift_meas j h₂ M₂ h2m h2b
    change Z_D j hj (liftF j (fun u => h₁ u + t • h₂ u)) (α₁ + t * α₂) (β₁ + t * β₂) (sD_map τ) =
      Z_D j hj (liftF j h₁) α₁ β₁ (sD_map τ) + t • Z_D j hj (liftF j h₂) α₂ β₂ (sD_map τ)
    rw [heq_f]
    exact hZD_lin j hj (liftF j h₁) (liftF j h₂) α₁ α₂ β₁ β₂ t _ _ h1.1 h1.2 h2.1 h2.2 (sD_map τ)
  have hR0_inc : ∀ {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) (h : ℝ → E_j j) (α β M : ℝ),
      AEStronglyMeasurable h (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖h τ‖ ≤ M) →
      postcompC01CLM (inclPairCLM hS hij) (R₀ j hj h α β) =
        R₀ i (hij.trans hj) (fun u => inclPairCLM hS hij (h u)) α β := fun {i j} hij hj h α β M hm hb => by
    refine ContinuousMap.ext fun τ => ?_
    have h1 := hlift_meas j h M hm hb
    have heq : (fun σ => inclPairCLM hS hij (liftF j h σ)) = liftF i (fun u => inclPairCLM hS hij (h u)) := by
      funext σ; dsimp only [liftF]; exact map_smul (inclPairCLM hS hij) _ _
    change inclPairCLM hS hij (Z_D j hj (liftF j h) α β (sD_map τ)) = _
    rw [hZD_inc hij hj (liftF j h) α β _ h1.1 h1.2 (sD_map τ), heq]; rfl
  have hR0_wt_bd : ∀ (j : ℕ) (hj : j ≤ m) (h : ℝ → E_j j) (α β M : ℝ),
      AEStronglyMeasurable h (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖h τ‖ ≤ M) →
      ∀ τ : Icc (0 : ℝ) 1,
        ‖R₀ j hj h α β τ‖ / D.wt (histTimeI D.s₀ D.s_e τ.1) ≤
          D.Q ^ C_ctr * ((if D.h ≤ S.sigma (k * D.lamf) 0 then |α| + |β| else 0) +
            ∫ u in (0 : ℝ)..1, ‖h u‖ / D.wt (histTimeI D.s₀ D.s_e u)) := fun j hj h α β M hm hb τ => by
    have h1 := hlift_meas j h M hm hb
    have hbd := (hZD_props j hj (liftF j h) α β _ h1.1 h1.2).2.1 (sD_map τ)
    rwa [hlift_wint j h] at hbd
  have hR0_sup_bd : ∀ (j : ℕ) (hj : j ≤ m) (h : ℝ → E_j j) (α β M : ℝ),
      AEStronglyMeasurable h (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖h τ‖ ≤ M) →
      0 ≤ M →
      ‖R₀ j hj h α β‖ ≤ (D.Q ^ C_ctr / w_lo) * (|α| + |β| + M) := fun j hj h α β M hm hb hM => by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun τ => ?_
    have hbd := hR0_wt_bd j hj h α β M hm hb τ
    have hwt_pos : 0 < D.wt (histTimeI D.s₀ D.s_e τ.1) := D.wt_pos _
    have hwt1 : D.wt (histTimeI D.s₀ D.s_e τ.1) ≤ 1 := hwt_le1 _ (histTimeI_mapsTo_Icc hs0e_D.le τ.2).2
    have hnr : ‖R₀ j hj h α β τ‖ ≤ D.Q ^ C_ctr * ((|α| + |β|) + ∫ u in (0 : ℝ)..1, ‖h u‖ / D.wt (histTimeI D.s₀ D.s_e u)) := by
      have h1 := (div_le_iff₀ hwt_pos).1 hbd
      have h2 : (if D.h ≤ S.sigma (k * D.lamf) 0 then |α| + |β| else 0) ≤ |α| + |β| := by
        split_ifs
        · exact le_rfl
        · positivity
      have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..1, ‖h u‖ / D.wt (histTimeI D.s₀ D.s_e u) :=
        intervalIntegral.integral_nonneg zero_le_one fun _ _ => div_nonneg (norm_nonneg _) (D.wt_pos _).le
      calc ‖R₀ j hj h α β τ‖ ≤ D.Q ^ C_ctr * ((if D.h ≤ S.sigma (k * D.lamf) 0 then |α| + |β| else 0) +
              ∫ u in (0 : ℝ)..1, ‖h u‖ / D.wt (histTimeI D.s₀ D.s_e u)) * D.wt (histTimeI D.s₀ D.s_e τ.1) := h1
        _ ≤ D.Q ^ C_ctr * ((|α| + |β|) + ∫ u in (0 : ℝ)..1, ‖h u‖ / D.wt (histTimeI D.s₀ D.s_e u)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add h2 le_rfl) (by positivity)) hwt1 hwt_pos.le (by positivity)
        _ = _ := mul_one _
    have hint_le : (∫ u in (0 : ℝ)..1, ‖h u‖ / D.wt (histTimeI D.s₀ D.s_e u)) ≤ M / w_lo := by
      have hint_w : IntervalIntegrable (fun u => ‖h u‖ / D.wt (histTimeI D.s₀ D.s_e u)) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
        refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M / w_lo)).mono'
          (aestronglyMeasurable_norm_div_Icc hm
            (D.wt_continuous.comp (continuous_const.add (continuous_id.mul continuous_const))).continuousOn
            fun u _ => D.wt_pos _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (D.wt_pos _).le)]
        exact div_le_div₀ hM (hb u hu) hwlo_pos (hwlo_le_wt _)
      have hm_int := intervalIntegral.integral_mono_on zero_le_one hint_w (intervalIntegrable_const (μ := volume) (c := M / w_lo))
        fun u hu => div_le_div₀ hM (hb u hu) hwlo_pos (hwlo_le_wt _)
      simpa [intervalIntegral.integral_const] using hm_int
    have hwlo_le1 : w_lo ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hα₀.le hLpos.le))
    have h1_inv : 1 ≤ w_lo⁻¹ := (one_le_inv₀ hwlo_pos).2 hwlo_le1
    calc ‖R₀ j hj h α β τ‖
        ≤ D.Q ^ C_ctr * ((|α| + |β|) + M / w_lo) := hnr.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hint_le) (by positivity))
      _ ≤ D.Q ^ C_ctr * (w_lo⁻¹ * (|α| + |β|) + w_lo⁻¹ * M) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ (by rw [div_eq_inv_mul])) (by positivity)
          exact le_mul_of_one_le_left (by positivity) h1_inv
      _ = (D.Q ^ C_ctr / w_lo) * (|α| + |β| + M) := by rw [div_eq_mul_inv]; ring
  let extC01 : ∀ j, Y_j j → (ℝ → E_j j) := fun _ h u => h (Set.projIcc (0 : ℝ) 1 zero_le_one u)
  have hext_meas : ∀ j (h : Y_j j),
      AEStronglyMeasurable (extC01 j h) (volume.restrict (Icc (0 : ℝ) 1)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ‖extC01 j h u‖ ≤ ‖h‖) := fun j h =>
    ⟨(h.continuous.comp continuous_projIcc).aestronglyMeasurable, fun u _ => ContinuousMap.norm_coe_le_norm h _⟩
  let R0CLM : ∀ (j : ℕ), j ≤ m → (Y_j j →L[ℝ] Y_j j) := fun j hj =>
    LinearMap.mkContinuous
      { toFun := fun h => R₀ j hj (extC01 j h) 0 0
        map_add' := fun h₁ h₂ => by
          have heq : extC01 j (h₁ + h₂) = fun u => extC01 j h₁ u + (1 : ℝ) • extC01 j h₂ u := by
            funext u; simp [extC01]
          rw [heq]
          have hlin := hR0_lin j hj (extC01 j h₁) (extC01 j h₂) 0 0 0 0 1 ‖h₁‖ ‖h₂‖
            (hext_meas j h₁).1 (hext_meas j h₁).2 (hext_meas j h₂).1 (hext_meas j h₂).2
          simpa using hlin
        map_smul' := fun t h => by
          have heq : extC01 j (t • h) = fun u => (0 : ℝ → E_j j) u + t • extC01 j h u := by
            funext u; simp [extC01]
          rw [heq]
          have h0 : R₀ j hj (fun _ => 0) 0 0 = 0 := by
            have hlin' := hR0_lin j hj (fun _ => 0) (fun _ => 0) 0 0 0 0 (-1) 0 0
              aestronglyMeasurable_const (fun _ _ => by simp) aestronglyMeasurable_const (fun _ _ => by simp)
            have hzero_f : (fun _ : ℝ => (0 : E_j j) + (-1 : ℝ) • (0 : E_j j)) = fun _ => 0 := by funext _; simp
            rw [hzero_f] at hlin'
            simp only [mul_zero, add_zero, neg_one_smul, add_neg_cancel] at hlin'
            exact hlin'
          have hlin := hR0_lin j hj (fun _ => 0) (extC01 j h) 0 0 0 0 t 0 ‖h‖
            aestronglyMeasurable_const (fun _ _ => by simp) (hext_meas j h).1 (hext_meas j h).2
          simpa [h0] using hlin }
      (D.Q ^ C_ctr / w_lo)
      (fun h => by
        have hbd := hR0_sup_bd j hj (extC01 j h) 0 0 ‖h‖ (hext_meas j h).1 (hext_meas j h).2 (norm_nonneg h)
        simpa using hbd)
  have hR0CLM_norm : ∀ (j : ℕ) (hj : j ≤ m), ‖R0CLM j hj‖ ≤ D.Q ^ C_ctr / w_lo := fun j hj =>
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  have hR0CLM_inc : ∀ {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m),
      (postcompC01CLM (inclPairCLM hS hij)).comp (R0CLM j hj) =
        (R0CLM i (hij.trans hj)).comp (postcompC01CLM (inclPairCLM hS hij)) := fun {i j} hij hj => by
    refine ContinuousLinearMap.ext fun h => ContinuousMap.ext fun τ => ?_
    have heq : (fun u => inclPairCLM hS hij (extC01 j h u)) = extC01 i (postcompC01CLM (inclPairCLM hS hij) h) := by
      funext u; rfl
    have h1 := hR0_inc hij hj (extC01 j h) 0 0 ‖h‖ (hext_meas j h).1 (hext_meas j h).2
    rw [heq] at h1
    exact congrArg (fun z : Y_j i => z τ) h1
  have hR0_mild01 : ∀ (j : ℕ) (hj : j ≤ m) (h : ℝ → E_j j) (α β M : ℝ),
      AEStronglyMeasurable h (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖h τ‖ ≤ M) →
      ∀ τ : Icc (0 : ℝ) 1,
        R₀ j hj h α β τ = R₀ j hj h α β ⟨0, left_mem_Icc.2 zero_le_one⟩ +
          ∫ u in (0 : ℝ)..τ.1,
            (((D.s_e - D.s₀) • (if hκ : 0 < k * D.lam (histTimeI D.s₀ D.s_e u) then
                graphOpPair hS j hκ (D.B (histTimeI D.s₀ D.s_e u)) else 0))
              (R₀ j hj h α β (Set.projIcc (0 : ℝ) 1 zero_le_one u)) + h u) := by
    intro j hj h α β M hm hb τ
    have h1 := hlift_meas j h M hm hb
    have hmild := (hZD_props j hj (liftF j h) α β _ h1.1 h1.2).1 (sD_map τ)
    change Z_D j hj (liftF j h) α β (sD_map τ) = Z_D j hj (liftF j h) α β (sD_map ⟨0, left_mem_Icc.2 zero_le_one⟩) + _
    have h0_eq : sD_map ⟨0, left_mem_Icc.2 zero_le_one⟩ = ⟨D.s₀, left_mem_Icc.2 hs0e_D.le⟩ := by
      apply Subtype.ext; change histTimeI D.s₀ D.s_e 0 = D.s₀; unfold histTimeI; ring
    rw [h0_eq, hmild]
    congr 1
    have h0' : histTimeI D.s₀ D.s_e 0 = D.s₀ := by unfold histTimeI; ring
    have hcov := intervalIntegral_histTimeI D.s₀ D.s_e 0 τ.1
      (fun σ => (if hκ : 0 < k * D.lam σ then graphOpPair hS j hκ (D.B σ) else 0)
        (Z_D j hj (liftF j h) α β (Set.projIcc D.s₀ D.s_e hs0e_D.le σ)) + liftF j h σ)
    rw [h0'] at hcov
    change (∫ σ in D.s₀..histTimeI D.s₀ D.s_e τ.1,
      ((if hκ : 0 < k * D.lam σ then graphOpPair hS j hκ (D.B σ) else 0)
        (Z_D j hj (liftF j h) α β (Set.projIcc D.s₀ D.s_e hs0e_D.le σ)) + liftF j h σ)) = _
    rw [← hcov]
    refine intervalIntegral.integral_congr fun u hu => ?_
    have huI : u ∈ Icc (0 : ℝ) 1 := (uIcc_subset_Icc (left_mem_Icc.2 zero_le_one) τ.2) hu
    have hp1 : Set.projIcc (0 : ℝ) 1 zero_le_one u = ⟨u, huI⟩ := Set.projIcc_of_mem zero_le_one huI
    have hp2 : Set.projIcc D.s₀ D.s_e hs0e_D.le (histTimeI D.s₀ D.s_e u) = sD_map ⟨u, huI⟩ :=
      Set.projIcc_of_mem hs0e_D.le (histTimeI_mapsTo_Icc hs0e_D.le huI)
    rw [hp1, hp2, smul_add]
    dsimp only [liftF, R₀]
    change (D.s_e - D.s₀) • _ + (D.s_e - D.s₀) • (L_D⁻¹ • h ((histTimeI D.s₀ D.s_e u - D.s₀) / L_D)) =
      (D.s_e - D.s₀) • _ + h u
    rw [histTimeI_left_inv hs0e_D, smul_smul, mul_inv_cancel₀ hLD_pos.ne', one_smul]
    rfl
  have hR0_proj : ∀ (j : ℕ) (hj : j ≤ m) (h : ℝ → E_j j) (α β M : ℝ),
      AEStronglyMeasurable h (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖h τ‖ ≤ M) →
      D.h ≤ S.sigma (k * D.lamf) 0 →
      frozenGrowCoord hS (k * D.lamf) (toPair2CLM hS j (R₀ j hj h α β ⟨1, right_mem_Icc.2 zero_le_one⟩)) = α ∧
      -frozenGrowCoord hS (k * D.lamf) (toPair1CLM hS j (R₀ j hj h α β ⟨1, right_mem_Icc.2 zero_le_one⟩)) = β ∧
      ∀ (W_re_f W_im_f : H1D S.P.lo S.P.hi j),
        graphOpSingle hS j (mul_pos hk (D.lamf_pos hS)) 0 W_re_f = (-S.zOf (k * D.lamf) 0) • W_im_f →
        graphOpSingle hS j (mul_pos hk (D.lamf_pos hS)) 0 W_im_f = S.zOf (k * D.lamf) 0 • W_re_f →
        evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_re_f) = qOfL2 hS (k * D.lamf) 0 →
        oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_re_f) = 0 →
        evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_im_f) = 0 →
        oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_im_f) = pOfL2 hS (k * D.lamf) 0 →
        ‖R₀ j hj h α β ⟨1, right_mem_Icc.2 zero_le_one⟩ -
            (α • W_re_f - β • W_im_f, -(β • W_re_f + α • W_im_f))‖ ≤
          D.Q ^ C_ctr * (∫ u in (0 : ℝ)..1, ‖h u‖ / D.wt (histTimeI D.s₀ D.s_e u)) +
            (D.L ^ C_ctr / D.Q) * (|α| + |β|) := by
    intro j hj h α β M hm hb hsup
    have h1 := hlift_meas j h M hm hb
    have h1_sD : sD_map ⟨1, right_mem_Icc.2 zero_le_one⟩ = ⟨D.s_e, right_mem_Icc.2 hs0e_D.le⟩ := by
      apply Subtype.ext; change histTimeI D.s₀ D.s_e 1 = D.s_e; unfold histTimeI; ring
    have hp := (hZD_props j hj (liftF j h) α β _ h1.1 h1.2).2.2 hsup
    change frozenGrowCoord hS (k * D.lamf) (toPair2CLM hS j (Z_D j hj (liftF j h) α β (sD_map ⟨1, right_mem_Icc.2 zero_le_one⟩))) = α ∧
      -frozenGrowCoord hS (k * D.lamf) (toPair1CLM hS j (Z_D j hj (liftF j h) α β (sD_map ⟨1, right_mem_Icc.2 zero_le_one⟩))) = β ∧
      ∀ (W_re_f W_im_f : H1D S.P.lo S.P.hi j), _ → _ → _ → _ → _ → _ →
        ‖Z_D j hj (liftF j h) α β (sD_map ⟨1, right_mem_Icc.2 zero_le_one⟩) - _‖ ≤ _
    rw [h1_sD, ← hlift_wint j h]
    exact hp
  exact ⟨R₀, R0CLM, fun _ _ _ => rfl, hR0_lin, hR0_inc, hR0_wt_bd, hR0_sup_bd, hR0CLM_norm, hR0CLM_inc, hR0_mild01, hR0_proj⟩

private noncomputable def neumannMLip (Cr C_box Q lamf k : ℝ) : ℝ :=
  let κ_lo := k * lamf / 2
  let κ_hi := (3 / 2 : ℝ) * (Q ^ (3000 : ℝ) + 1)
  let B_hi := Cr * Q ^ (1500 : ℝ) + 1
  C_box * (1 + B_hi + κ_lo⁻¹ + κ_hi) * (1 + κ_hi) * (1 + 2 * Q ^ (2 : ℕ))

private noncomputable def neumannEps (α₀ C_ctr L Q : ℝ) : ℝ :=
  (1 / 4 : ℝ) * exp (-(α₀ * L)) / (Q ^ (2 * C_ctr + 2) + 1)

private noncomputable def neumannRadius (Cr α₀ C_ctr C_box L Q lamf k : ℝ) : ℝ :=
  let h_val := lamf / L ^ (12 : ℕ)
  min (min (α₀ * L / (2 * h_val)) (log 2 / h_val))
      (min (min (lamf / 2) 1) (neumannEps α₀ C_ctr L Q / (3 * neumannMLip Cr C_box Q lamf k + 1)))

private noncomputable def neumannBop {lo hi : ℝ} {m : ℕ}
    (R0CLM : ∀ (j : ℕ), j ≤ m →
      (C(Icc (0 : ℝ) 1, H1D lo hi j × H1D lo hi j) →L[ℝ] C(Icc (0 : ℝ) 1, H1D lo hi j × H1D lo hi j)))
    (ΔCLM : ∀ (j : ℕ), ℝ → (ℝ → ℝ) → (ℝ → ℝ) →
      (C(Icc (0 : ℝ) 1, H1D lo hi j × H1D lo hi j) →L[ℝ] C(Icc (0 : ℝ) 1, H1D lo hi j × H1D lo hi j)))
    (j : ℕ) (hj : j ≤ m) (s0 : ℝ) (lam B : ℝ → ℝ) :
    C(Icc (0 : ℝ) 1, H1D lo hi j × H1D lo hi j) →L[ℝ] C(Icc (0 : ℝ) 1, H1D lo hi j × H1D lo hi j) :=
  -((ΔCLM j s0 lam B).comp (R0CLM j hj))

private noncomputable def neumannZPert {lo hi : ℝ} {m : ℕ} (s_e : ℝ)
    (R₀ : ∀ (j : ℕ), j ≤ m →
      (ℝ → H1D lo hi j × H1D lo hi j) → ℝ → ℝ → C(Icc (0 : ℝ) 1, H1D lo hi j × H1D lo hi j))
    (R0CLM : ∀ (j : ℕ), j ≤ m →
      (C(Icc (0 : ℝ) 1, H1D lo hi j × H1D lo hi j) →L[ℝ] C(Icc (0 : ℝ) 1, H1D lo hi j × H1D lo hi j)))
    (ΔCLM : ∀ (j : ℕ), ℝ → (ℝ → ℝ) → (ℝ → ℝ) →
      (C(Icc (0 : ℝ) 1, H1D lo hi j × H1D lo hi j) →L[ℝ] C(Icc (0 : ℝ) 1, H1D lo hi j × H1D lo hi j)))
    (j : ℕ) (hj : j ≤ m) (s0 : ℝ) (lam B : ℝ → ℝ)
    (f : ℝ → H1D lo hi j × H1D lo hi j) (α β : ℝ) :
    C(Icc (0 : ℝ) 1, H1D lo hi j × H1D lo hi j) :=
  let z₀ := R₀ j hj (fun u => (s_e - s0) • f u) α β
  z₀ + R0CLM j hj (neumannInv (neumannBop R0CLM ΔCLM j hj s0 lam B) (ΔCLM j s0 lam B z₀))

/-- Quantitative Lipschitz continuity of `neumannZPert` in `(s0, lam, B, f, α, β)`. -/
private theorem neumann_pert_cont {lo hi : ℝ} {m : ℕ} {s_e R_bd L_max M_lip ε_D : ℝ}
    (hRbd_pos : 0 < R_bd) (hLmax_ge1 : 1 ≤ L_max) (hMlip_nn : 0 ≤ M_lip) (hεD_pos : 0 < ε_D)
    (InBall : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → Prop)
    (R₀ : ∀ (j : ℕ), j ≤ m →
      (ℝ → H1D lo hi j × H1D lo hi j) → ℝ → ℝ → C(Icc (0 : ℝ) 1, H1D lo hi j × H1D lo hi j))
    (R0CLM : ∀ (j : ℕ), j ≤ m →
      (C(Icc (0 : ℝ) 1, H1D lo hi j × H1D lo hi j) →L[ℝ] C(Icc (0 : ℝ) 1, H1D lo hi j × H1D lo hi j)))
    (ΔCLM : ∀ (j : ℕ), ℝ → (ℝ → ℝ) → (ℝ → ℝ) →
      (C(Icc (0 : ℝ) 1, H1D lo hi j × H1D lo hi j) →L[ℝ] C(Icc (0 : ℝ) 1, H1D lo hi j × H1D lo hi j)))
    (hInBall_len : ∀ {s0 lam B}, InBall s0 lam B → s0 < s_e ∧ s_e - s0 ≤ L_max)
    (hR0_lin : ∀ (j : ℕ) (hj : j ≤ m)
      (h₁ h₂ : ℝ → H1D lo hi j × H1D lo hi j) (α₁ α₂ β₁ β₂ t M₁ M₂ : ℝ),
      AEStronglyMeasurable h₁ (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖h₁ τ‖ ≤ M₁) →
      AEStronglyMeasurable h₂ (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖h₂ τ‖ ≤ M₂) →
      R₀ j hj (fun u => h₁ u + t • h₂ u) (α₁ + t * α₂) (β₁ + t * β₂) =
        R₀ j hj h₁ α₁ β₁ + t • R₀ j hj h₂ α₂ β₂)
    (hR0_sup_bd : ∀ (j : ℕ) (hj : j ≤ m) (h : ℝ → H1D lo hi j × H1D lo hi j) (α β M : ℝ),
      AEStronglyMeasurable h (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖h τ‖ ≤ M) →
      0 ≤ M → ‖R₀ j hj h α β‖ ≤ R_bd * (|α| + |β| + M))
    (hR0CLM_norm : ∀ (j : ℕ) (hj : j ≤ m), ‖R0CLM j hj‖ ≤ R_bd)
    (hΔ_norm : ∀ {s0 lam B}, InBall s0 lam B → ∀ (j : ℕ) (hj : j ≤ m),
      ‖ΔCLM j s0 lam B‖ ≤ ε_D ∧ ‖neumannBop R0CLM ΔCLM j hj s0 lam B‖ ≤ 1 / 2)
    (hΔ_diff : ∀ {s0₁ s0₂ lam₁ lam₂ B₁ B₂}, InBall s0₁ lam₁ B₁ → InBall s0₂ lam₂ B₂ →
      ∀ (j : ℕ), j ≤ m → ∀ {δ_lam δ_B : ℝ}, 0 ≤ δ_lam → 0 ≤ δ_B →
      (∀ τ ∈ Icc (0 : ℝ) 1, |lam₁ (histTimeI s0₁ s_e τ) - lam₂ (histTimeI s0₂ s_e τ)| ≤ δ_lam) →
      (∀ τ ∈ Icc (0 : ℝ) 1, |B₁ (histTimeI s0₁ s_e τ) - B₂ (histTimeI s0₂ s_e τ)| ≤ δ_B) →
      ‖ΔCLM j s0₁ lam₁ B₁ - ΔCLM j s0₂ lam₂ B₂‖ ≤ M_lip * (|s0₁ - s0₂| + δ_lam + δ_B)) :
    ∃ C_cont : ℝ, 0 < C_cont ∧
      ∀ (j : ℕ) (hj : j ≤ m)
        (s0₁ s0₂ : ℝ) (lam₁ lam₂ B₁ B₂ : ℝ → ℝ),
        InBall s0₁ lam₁ B₁ → InBall s0₂ lam₂ B₂ →
        ∀ (f₁ f₂ : ℝ → H1D lo hi j × H1D lo hi j)
          (α₁ α₂ β₁ β₂ M₁ M₂ δ_lam δ_B δ_f : ℝ),
          AEStronglyMeasurable f₁ (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖f₁ τ‖ ≤ M₁) →
          AEStronglyMeasurable f₂ (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖f₂ τ‖ ≤ M₂) →
          0 ≤ M₂ → 0 ≤ δ_lam → 0 ≤ δ_B → 0 ≤ δ_f →
          (∀ τ ∈ Icc (0 : ℝ) 1, |lam₁ (histTimeI s0₁ s_e τ) - lam₂ (histTimeI s0₂ s_e τ)| ≤ δ_lam) →
          (∀ τ ∈ Icc (0 : ℝ) 1, |B₁ (histTimeI s0₁ s_e τ) - B₂ (histTimeI s0₂ s_e τ)| ≤ δ_B) →
          (∀ τ ∈ Icc (0 : ℝ) 1, ‖f₁ τ - f₂ τ‖ ≤ δ_f) →
          ‖neumannZPert s_e R₀ R0CLM ΔCLM j hj s0₁ lam₁ B₁ f₁ α₁ β₁ -
            neumannZPert s_e R₀ R0CLM ΔCLM j hj s0₂ lam₂ B₂ f₂ α₂ β₂‖ ≤
            C_cont * ((|s0₁ - s0₂| + δ_lam + δ_B) * (M₂ + |α₂| + |β₂|) +
              |α₁ - α₂| + |β₁ - β₂| + δ_f) := by
  set C_cont : ℝ := 16 * (R_bd + 1) ^ 3 * (M_lip + 1) * (ε_D + 1) * L_max ^ 2
  refine ⟨C_cont, by positivity, fun j hj s0₁ s0₂ lam₁ lam₂ B₁ B₂ hB1 hB2
      f₁ f₂ α₁ α₂ β₁ β₂ M₁ M₂ δ_lam δ_B δ_f h1m h1b h2m h2b hM2 hδl hδB hδf hdl hdB hdf => ?_⟩
  obtain ⟨hs1, hL1_hi⟩ := hInBall_len hB1
  obtain ⟨hs2, hL2_hi⟩ := hInBall_len hB2
  have hLc1_pos : 0 < s_e - s0₁ := sub_pos.2 hs1
  have hLc2_pos : 0 < s_e - s0₂ := sub_pos.2 hs2
  let h₁ : ℝ → H1D lo hi j × H1D lo hi j := fun u => (s_e - s0₁) • f₁ u
  let h₂ : ℝ → H1D lo hi j × H1D lo hi j := fun u => (s_e - s0₂) • f₂ u
  let z₀₁ := R₀ j hj h₁ α₁ β₁
  let z₀₂ := R₀ j hj h₂ α₂ β₂
  have h1m' : AEStronglyMeasurable h₁ (volume.restrict (Icc (0 : ℝ) 1)) := h1m.const_smul (s_e - s0₁)
  have h2m' : AEStronglyMeasurable h₂ (volume.restrict (Icc (0 : ℝ) 1)) := h2m.const_smul (s_e - s0₂)
  have h1b' : ∀ u ∈ Icc (0 : ℝ) 1, ‖h₁ u‖ ≤ (s_e - s0₁) * max M₁ 0 := fun u hu => by
    dsimp only [h₁]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hLc1_pos]
    exact mul_le_mul_of_nonneg_left ((h1b u hu).trans (le_max_left _ _)) hLc1_pos.le
  have h2b' : ∀ u ∈ Icc (0 : ℝ) 1, ‖h₂ u‖ ≤ L_max * M₂ := fun u hu => by
    dsimp only [h₂]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hLc2_pos]
    exact mul_le_mul hL2_hi (h2b u hu) (norm_nonneg _) (by positivity)
  have hz02_bd : ‖z₀₂‖ ≤ R_bd * L_max * (M₂ + |α₂| + |β₂|) := by
    have h1 := hR0_sup_bd j hj h₂ α₂ β₂ (L_max * M₂) h2m' h2b' (by positivity)
    calc ‖z₀₂‖ ≤ R_bd * (|α₂| + |β₂| + L_max * M₂) := h1
      _ ≤ R_bd * (L_max * (|α₂| + |β₂|) + L_max * M₂) :=
          mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left (by positivity) hLmax_ge1) le_rfl) hRbd_pos.le
      _ = R_bd * L_max * (M₂ + |α₂| + |β₂|) := by ring
  have hdiff_h : ∀ u ∈ Icc (0 : ℝ) 1, ‖h₁ u - h₂ u‖ ≤ |s0₁ - s0₂| * M₂ + L_max * δ_f := fun u hu => by
    have hsp : h₁ u - h₂ u = (s0₂ - s0₁) • f₂ u + (s_e - s0₁) • (f₁ u - f₂ u) := by
      dsimp only [h₁, h₂]; module
    rw [hsp]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (h2b u hu) (abs_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hLc1_pos]
      exact mul_le_mul hL1_hi (hdf u hu) (norm_nonneg _) (by positivity)
  have hz0_diff : ‖z₀₁ - z₀₂‖ ≤ R_bd * (|α₁ - α₂| + |β₁ - β₂| + |s0₁ - s0₂| * M₂ + L_max * δ_f) := by
    have hlin := hR0_lin j hj h₁ h₂ α₁ α₂ β₁ β₂ (-1) _ _ h1m' h1b' h2m' h2b'
    have heq_f : (fun u => h₁ u + (-1 : ℝ) • h₂ u) = fun u => h₁ u - h₂ u := by funext u; simp [sub_eq_add_neg]
    have heq_z : z₀₁ - z₀₂ = R₀ j hj (fun u => h₁ u - h₂ u) (α₁ - α₂) (β₁ - β₂) := by
      rw [← heq_f, show α₁ - α₂ = α₁ + (-1) * α₂ by ring, show β₁ - β₂ = β₁ + (-1) * β₂ by ring, hlin]
      simp [z₀₁, z₀₂, sub_eq_add_neg]
    rw [heq_z]
    have hbd := hR0_sup_bd j hj (fun u => h₁ u - h₂ u) (α₁ - α₂) (β₁ - β₂)
      (|s0₁ - s0₂| * M₂ + L_max * δ_f) (h1m'.sub h2m') hdiff_h (by positivity)
    linarith only [hbd]
  set Δ₁ := ΔCLM j s0₁ lam₁ B₁
  set Δ₂ := ΔCLM j s0₂ lam₂ B₂
  set B₁_op := neumannBop R0CLM ΔCLM j hj s0₁ lam₁ B₁
  set B₂_op := neumannBop R0CLM ΔCLM j hj s0₂ lam₂ B₂
  set N₁ := neumannInv B₁_op
  set N₂ := neumannInv B₂_op
  have hΔ12 : ‖Δ₁ - Δ₂‖ ≤ M_lip * (|s0₁ - s0₂| + δ_lam + δ_B) := hΔ_diff hB1 hB2 j hj hδl hδB hdl hdB
  have hB12 : ‖B₁_op - B₂_op‖ ≤ R_bd * M_lip * (|s0₁ - s0₂| + δ_lam + δ_B) := by
    have hsp : B₁_op - B₂_op = -((Δ₁ - Δ₂).comp (R0CLM j hj)) := by
      refine ContinuousLinearMap.ext fun x => ?_
      change -Δ₁ (R0CLM j hj x) - (-Δ₂ (R0CLM j hj x)) = -(Δ₁ (R0CLM j hj x) - Δ₂ (R0CLM j hj x))
      abel
    rw [hsp, norm_neg]
    calc ‖(Δ₁ - Δ₂).comp (R0CLM j hj)‖ ≤ ‖Δ₁ - Δ₂‖ * ‖R0CLM j hj‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (M_lip * (|s0₁ - s0₂| + δ_lam + δ_B)) * R_bd :=
          mul_le_mul hΔ12 (hR0CLM_norm j hj) (norm_nonneg _) (by positivity)
      _ = R_bd * M_lip * (|s0₁ - s0₂| + δ_lam + δ_B) := by ring
  have hN12 : ‖N₁ - N₂‖ ≤ 4 * R_bd * M_lip * (|s0₁ - s0₂| + δ_lam + δ_B) := by
    calc ‖N₁ - N₂‖ ≤ 4 * ‖B₁_op - B₂_op‖ := neumannInv_sub_norm_le (hΔ_norm hB1 j hj).2 (hΔ_norm hB2 j hj).2
      _ ≤ 4 * (R_bd * M_lip * (|s0₁ - s0₂| + δ_lam + δ_B)) := mul_le_mul_of_nonneg_left hB12 (by norm_num)
      _ = 4 * R_bd * M_lip * (|s0₁ - s0₂| + δ_lam + δ_B) := by ring
  have hH_sp : N₁ (Δ₁ z₀₁) - N₂ (Δ₂ z₀₂) =
      N₁ (Δ₁ (z₀₁ - z₀₂)) + N₁ ((Δ₁ - Δ₂) z₀₂) + (N₁ - N₂) (Δ₂ z₀₂) := by
    change N₁ (Δ₁ z₀₁) - N₂ (Δ₂ z₀₂) =
      N₁ (Δ₁ (z₀₁ - z₀₂)) + N₁ (Δ₁ z₀₂ - Δ₂ z₀₂) + (N₁ (Δ₂ z₀₂) - N₂ (Δ₂ z₀₂))
    rw [Δ₁.map_sub, N₁.map_sub, N₁.map_sub]; abel
  have hN1_bd : ‖N₁‖ ≤ 2 := neumannInv_norm_le (hΔ_norm hB1 j hj).2
  have hH_t1 : ‖N₁ (Δ₁ (z₀₁ - z₀₂))‖ ≤ 2 * ε_D * ‖z₀₁ - z₀₂‖ := by
    calc ‖N₁ (Δ₁ (z₀₁ - z₀₂))‖ ≤ ‖N₁‖ * (‖Δ₁‖ * ‖z₀₁ - z₀₂‖) :=
          (N₁.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Δ₁.le_opNorm _) (norm_nonneg _))
      _ ≤ 2 * (ε_D * ‖z₀₁ - z₀₂‖) :=
          mul_le_mul hN1_bd (mul_le_mul_of_nonneg_right (hΔ_norm hB1 j hj).1 (norm_nonneg _)) (by positivity) two_pos.le
      _ = 2 * ε_D * ‖z₀₁ - z₀₂‖ := by ring
  have hH_t2 : ‖N₁ ((Δ₁ - Δ₂) z₀₂)‖ ≤ 2 * (M_lip * (|s0₁ - s0₂| + δ_lam + δ_B)) * ‖z₀₂‖ := by
    calc ‖N₁ ((Δ₁ - Δ₂) z₀₂)‖ ≤ ‖N₁‖ * (‖Δ₁ - Δ₂‖ * ‖z₀₂‖) :=
          (N₁.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((Δ₁ - Δ₂).le_opNorm _) (norm_nonneg _))
      _ ≤ 2 * ((M_lip * (|s0₁ - s0₂| + δ_lam + δ_B)) * ‖z₀₂‖) :=
          mul_le_mul hN1_bd (mul_le_mul_of_nonneg_right hΔ12 (norm_nonneg _)) (by positivity) two_pos.le
      _ = 2 * (M_lip * (|s0₁ - s0₂| + δ_lam + δ_B)) * ‖z₀₂‖ := by ring
  have hH_t3 : ‖(N₁ - N₂) (Δ₂ z₀₂)‖ ≤ (4 * R_bd * M_lip * (|s0₁ - s0₂| + δ_lam + δ_B)) * (ε_D * ‖z₀₂‖) := by
    calc ‖(N₁ - N₂) (Δ₂ z₀₂)‖ ≤ ‖N₁ - N₂‖ * (‖Δ₂‖ * ‖z₀₂‖) :=
          ((N₁ - N₂).le_opNorm _).trans (mul_le_mul_of_nonneg_left (Δ₂.le_opNorm _) (norm_nonneg _))
      _ ≤ _ := mul_le_mul hN12 (mul_le_mul_of_nonneg_right (hΔ_norm hB2 j hj).1 (norm_nonneg _)) (by positivity) (by positivity)
  have hH_diff : ‖N₁ (Δ₁ z₀₁) - N₂ (Δ₂ z₀₂)‖ ≤
      2 * ε_D * ‖z₀₁ - z₀₂‖ + (2 + 4 * R_bd * ε_D) * M_lip * (|s0₁ - s0₂| + δ_lam + δ_B) * ‖z₀₂‖ := by
    rw [hH_sp]
    calc _ ≤ ‖N₁ (Δ₁ (z₀₁ - z₀₂))‖ + ‖N₁ ((Δ₁ - Δ₂) z₀₂)‖ + ‖(N₁ - N₂) (Δ₂ z₀₂)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by linarith only [hH_t1, hH_t2, hH_t3]
  have hZ_sp : neumannZPert s_e R₀ R0CLM ΔCLM j hj s0₁ lam₁ B₁ f₁ α₁ β₁ -
      neumannZPert s_e R₀ R0CLM ΔCLM j hj s0₂ lam₂ B₂ f₂ α₂ β₂ =
      (z₀₁ - z₀₂) + R0CLM j hj (N₁ (Δ₁ z₀₁) - N₂ (Δ₂ z₀₂)) := by
    dsimp only [neumannZPert, z₀₁, z₀₂, h₁, h₂, N₁, N₂, B₁_op, B₂_op, Δ₁, Δ₂]
    rw [(R0CLM j hj).map_sub]; abel
  rw [hZ_sp]
  have hZ_tri : ‖(z₀₁ - z₀₂) + R0CLM j hj (N₁ (Δ₁ z₀₁) - N₂ (Δ₂ z₀₂))‖ ≤
      (1 + 2 * R_bd * ε_D) * ‖z₀₁ - z₀₂‖ +
        R_bd * (2 + 4 * R_bd * ε_D) * M_lip * (|s0₁ - s0₂| + δ_lam + δ_B) * ‖z₀₂‖ := by
    have h1 : ‖R0CLM j hj (N₁ (Δ₁ z₀₁) - N₂ (Δ₂ z₀₂))‖ ≤ R_bd * ‖N₁ (Δ₁ z₀₁) - N₂ (Δ₂ z₀₂)‖ :=
      ((R0CLM j hj).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hR0CLM_norm j hj) (norm_nonneg _))
    have h2 := mul_le_mul_of_nonneg_left hH_diff hRbd_pos.le
    calc ‖(z₀₁ - z₀₂) + R0CLM j hj (N₁ (Δ₁ z₀₁) - N₂ (Δ₂ z₀₂))‖
        ≤ ‖z₀₁ - z₀₂‖ + ‖R0CLM j hj (N₁ (Δ₁ z₀₁) - N₂ (Δ₂ z₀₂))‖ := norm_add_le _ _
      _ ≤ _ := by linarith only [h1, h2]
  set P_diff : ℝ := |s0₁ - s0₂| + δ_lam + δ_B
  set D_fαβ : ℝ := |α₁ - α₂| + |β₁ - β₂| + δ_f
  set N2_val : ℝ := M₂ + |α₂| + |β₂|
  have hP_nn : 0 ≤ P_diff := by positivity
  have hD_nn : 0 ≤ D_fαβ := by positivity
  have hN2_nn : 0 ≤ N2_val := by positivity
  have hz0_simp : ‖z₀₁ - z₀₂‖ ≤ R_bd * L_max * (P_diff * N2_val + D_fαβ) := by
    have h1 : |α₁ - α₂| + |β₁ - β₂| + |s0₁ - s0₂| * M₂ + L_max * δ_f ≤
        L_max * (P_diff * N2_val + D_fαβ) := by
      have hSM : |s0₁ - s0₂| * M₂ ≤ P_diff * N2_val :=
        mul_le_mul (by dsimp [P_diff]; linarith) (by dsimp [N2_val]; linarith [abs_nonneg α₂, abs_nonneg β₂]) hM2 hP_nn
      have hPN : P_diff * N2_val ≤ L_max * (P_diff * N2_val) := le_mul_of_one_le_left (mul_nonneg hP_nn hN2_nn) hLmax_ge1
      have hαβ : |α₁ - α₂| + |β₁ - β₂| ≤ L_max * (|α₁ - α₂| + |β₁ - β₂|) := le_mul_of_one_le_left (by positivity) hLmax_ge1
      dsimp [D_fαβ]; nlinarith only [hSM, hPN, hαβ]
    calc ‖z₀₁ - z₀₂‖ ≤ R_bd * (L_max * (P_diff * N2_val + D_fαβ)) :=
          hz0_diff.trans (mul_le_mul_of_nonneg_left h1 hRbd_pos.le)
      _ = R_bd * L_max * (P_diff * N2_val + D_fαβ) := by ring
  have hC1_le : (1 + 2 * R_bd * ε_D) * (R_bd * L_max) ≤ C_cont / 2 := by
    have ha : 1 + 2 * R_bd * ε_D ≤ 2 * (R_bd + 1) * (ε_D + 1) := by nlinarith only [hRbd_pos, hεD_pos]
    have hb : R_bd * L_max ≤ (R_bd + 1) ^ 2 * (M_lip + 1) * L_max ^ 2 := by
      have h1 : R_bd ≤ (R_bd + 1) ^ 2 := by nlinarith only [hRbd_pos]
      have h2 : L_max ≤ L_max ^ 2 := by nlinarith only [hLmax_ge1]
      have h3 : (R_bd + 1) ^ 2 ≤ (R_bd + 1) ^ 2 * (M_lip + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
      exact mul_le_mul (h1.trans h3) h2 (by positivity) (by positivity)
    calc (1 + 2 * R_bd * ε_D) * (R_bd * L_max)
        ≤ (2 * (R_bd + 1) * (ε_D + 1)) * ((R_bd + 1) ^ 2 * (M_lip + 1) * L_max ^ 2) :=
          mul_le_mul ha hb (by positivity) (by positivity)
      _ = 2 * (R_bd + 1) ^ 3 * (M_lip + 1) * (ε_D + 1) * L_max ^ 2 := by ring
      _ ≤ C_cont / 2 := by dsimp [C_cont]; linarith [show (0 : ℝ) ≤ (R_bd + 1) ^ 3 * (M_lip + 1) * (ε_D + 1) * L_max ^ 2 by positivity]
  have hC2_le : R_bd * (2 + 4 * R_bd * ε_D) * M_lip * (R_bd * L_max) ≤ C_cont / 2 := by
    have ha : 2 + 4 * R_bd * ε_D ≤ 4 * (R_bd + 1) * (ε_D + 1) := by nlinarith only [hRbd_pos, hεD_pos]
    have hb : R_bd * M_lip * (R_bd * L_max) ≤ (R_bd + 1) ^ 2 * (M_lip + 1) * L_max ^ 2 := by
      have h1 : R_bd * R_bd ≤ (R_bd + 1) ^ 2 := by nlinarith only [hRbd_pos]
      have h2 : M_lip * L_max ≤ (M_lip + 1) * L_max ^ 2 :=
        mul_le_mul (by linarith) (by nlinarith only [hLmax_ge1]) (by positivity) (by positivity)
      calc R_bd * M_lip * (R_bd * L_max)
          = (R_bd * R_bd) * (M_lip * L_max) := by ring
        _ ≤ (R_bd + 1) ^ 2 * ((M_lip + 1) * L_max ^ 2) := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (R_bd + 1) ^ 2 * (M_lip + 1) * L_max ^ 2 := by ring
    calc R_bd * (2 + 4 * R_bd * ε_D) * M_lip * (R_bd * L_max)
        = (2 + 4 * R_bd * ε_D) * (R_bd * M_lip * (R_bd * L_max)) := by ring
      _ ≤ (4 * (R_bd + 1) * (ε_D + 1)) * ((R_bd + 1) ^ 2 * (M_lip + 1) * L_max ^ 2) :=
          mul_le_mul ha hb (by positivity) (by positivity)
      _ = 4 * (R_bd + 1) ^ 3 * (M_lip + 1) * (ε_D + 1) * L_max ^ 2 := by ring
      _ ≤ C_cont / 2 := by dsimp [C_cont]; linarith [show (0 : ℝ) ≤ (R_bd + 1) ^ 3 * (M_lip + 1) * (ε_D + 1) * L_max ^ 2 by positivity]
  have hterm1 : (1 + 2 * R_bd * ε_D) * ‖z₀₁ - z₀₂‖ ≤ (C_cont / 2) * (P_diff * N2_val + D_fαβ) := by
    calc (1 + 2 * R_bd * ε_D) * ‖z₀₁ - z₀₂‖
        ≤ (1 + 2 * R_bd * ε_D) * (R_bd * L_max * (P_diff * N2_val + D_fαβ)) :=
          mul_le_mul_of_nonneg_left hz0_simp (by positivity)
      _ = ((1 + 2 * R_bd * ε_D) * (R_bd * L_max)) * (P_diff * N2_val + D_fαβ) := by ring
      _ ≤ (C_cont / 2) * (P_diff * N2_val + D_fαβ) := mul_le_mul_of_nonneg_right hC1_le (by positivity)
  have hterm2 : R_bd * (2 + 4 * R_bd * ε_D) * M_lip * P_diff * ‖z₀₂‖ ≤ (C_cont / 2) * (P_diff * N2_val + D_fαβ) := by
    calc R_bd * (2 + 4 * R_bd * ε_D) * M_lip * P_diff * ‖z₀₂‖
        ≤ R_bd * (2 + 4 * R_bd * ε_D) * M_lip * P_diff * (R_bd * L_max * N2_val) :=
          mul_le_mul_of_nonneg_left hz02_bd (by positivity)
      _ = (R_bd * (2 + 4 * R_bd * ε_D) * M_lip * (R_bd * L_max)) * (P_diff * N2_val) := by ring
      _ ≤ (C_cont / 2) * (P_diff * N2_val) := mul_le_mul_of_nonneg_right hC2_le (mul_nonneg hP_nn hN2_nn)
      _ ≤ (C_cont / 2) * (P_diff * N2_val + D_fαβ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc ‖(z₀₁ - z₀₂) + R0CLM j hj (N₁ (Δ₁ z₀₁) - N₂ (Δ₂ z₀₂))‖
      ≤ (1 + 2 * R_bd * ε_D) * ‖z₀₁ - z₀₂‖ + R_bd * (2 + 4 * R_bd * ε_D) * M_lip * P_diff * ‖z₀₂‖ := hZ_tri
    _ ≤ (C_cont / 2) * (P_diff * N2_val + D_fαβ) + (C_cont / 2) * (P_diff * N2_val + D_fαβ) := add_le_add hterm1 hterm2
    _ = C_cont * ((|s0₁ - s0₂| + δ_lam + δ_B) * (M₂ + |α₂| + |β₂|) + |α₁ - α₂| + |β₁ - β₂| + δ_f) := by
        dsimp [P_diff, N2_val, D_fαβ]; ring

set_option maxHeartbeats 1200000 in
/-- **Plain sup-norm `[0, 1]` continuous-residual Neumann perturbation solver (`sqg.tex` §9.7):**
around ANY smooth center `D : SmoothCoeffsData S cr Cr α₀ C_fr` (`L ≥ L₀`) and ANY frequency
`0 < k ≤ 3 / 2`, produces a uniform positive radius `r = r_fun D.L D.Q D.lamf k` (**INDEPENDENT of
`D.s₀, D.lam, D.B, D.dB`**!) such that for every continuous triple `(s0, lam, B)` within `r` of
`(D.s₀, D.lam, D.B)` on `[0, 1]` (via `histTimeI`), there exists a linear, `inclPairCLM`-consistent
family `ZPert j hj s0 lam B f α β ∈ C(Icc 0 1, H1D j × H1D j)` satisfying:
1. Exact linearity in `(f, α, β)`,
2. Exact `inclPairCLM` consistency across `i ≤ j ≤ m`,
3. Exact `s`-time mild ODE on `[s0, D.s_e]`,
4. Uniform weighted `H1D j` bound with exponent `C_neu`,
5. Exact frozen projection & sharp supercritical `H1D j` alignment at `τ = 1` (`s = D.s_e`),
6. Quantitative continuity in `(s0, lam, B, f, α, β)` in `C(Icc 0 1, H1D j × H1D j)`! -/
theorem neumann_perturbed_graph_solver {S : Shear} {c C cr Cr α₀ C_fr : ℝ} (hS : GoodShear S c C)
    (hcr : 0 < cr) (hCr : 0 ≤ Cr) (hα₀ : 0 < α₀) (hCfr : 0 ≤ C_fr) (m : ℕ) :
    ∃ (C_neu L₀ : ℝ) (r_fun : ℝ → ℝ → ℝ → ℝ → ℝ),
      0 < C_neu ∧ 1 ≤ L₀ ∧
      (∀ L Q lamf k, 1 ≤ L → 1 ≤ Q → 0 < lamf → 0 < k → k ≤ 3 / 2 → 0 < r_fun L Q lamf k) ∧
      ∀ (D : SmoothCoeffsData S cr Cr α₀ C_fr), L₀ ≤ D.L →
        ∀ {k : ℝ} (hk : 0 < k), k ≤ 3 / 2 →
          let κ_f := k * D.lamf
          let r := r_fun D.L D.Q D.lamf k
          let InBall := fun (s0 : ℝ) (lam B : ℝ → ℝ) =>
            ContinuousOn lam (Icc s0 D.s_e) ∧ ContinuousOn B (Icc s0 D.s_e) ∧
            |s0 - D.s₀| ≤ r ∧
            (∀ τ ∈ Icc (0 : ℝ) 1,
              |lam (histTimeI s0 D.s_e τ) - D.lam (histTimeI D.s₀ D.s_e τ)| ≤ r ∧
              |B (histTimeI s0 D.s_e τ) - D.B (histTimeI D.s₀ D.s_e τ)| ≤ r)
          ∃ (ZPert : ∀ (j : ℕ), j ≤ m →
              ℝ → (ℝ → ℝ) → (ℝ → ℝ) →
              (ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) → ℝ → ℝ →
              C(Icc (0 : ℝ) 1, H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j)),
            -- 0. Safe domain properties
            (∀ s0 lam B, InBall s0 lam B → s0 < D.s_e ∧ ∀ s ∈ Icc s0 D.s_e, 0 < lam s) ∧
            -- 1. Linearity in `(f, α, β)`
            (∀ s0 lam B, InBall s0 lam B →
              ∀ (j : ℕ) (hj : j ≤ m) (f₁ f₂ : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j)
                (α₁ α₂ β₁ β₂ t M₁ M₂ : ℝ),
                AEStronglyMeasurable f₁ (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖f₁ τ‖ ≤ M₁) →
                AEStronglyMeasurable f₂ (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖f₂ τ‖ ≤ M₂) →
                ∀ τ : Icc (0 : ℝ) 1,
                  ZPert j hj s0 lam B (fun u => f₁ u + t • f₂ u) (α₁ + t * α₂) (β₁ + t * β₂) τ =
                    ZPert j hj s0 lam B f₁ α₁ β₁ τ + t • ZPert j hj s0 lam B f₂ α₂ β₂ τ) ∧
            -- 2. Exact `inclPairCLM` consistency
            (∀ s0 lam B, InBall s0 lam B →
              ∀ {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m)
                (f : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) (α β M : ℝ),
                AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖f τ‖ ≤ M) →
                ∀ τ : Icc (0 : ℝ) 1,
                  inclPairCLM hS hij (ZPert j hj s0 lam B f α β τ) =
                    ZPert i (hij.trans hj) s0 lam B (fun u => inclPairCLM hS hij (f u)) α β τ) ∧
            -- 3. Exact mild ODE, weighted bound, exact projection & sharp alignment
            (∀ s0 lam B, InBall s0 lam B →
              ∀ (j : ℕ) (hj : j ≤ m) (f : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j) (α β M : ℝ),
                AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖f τ‖ ≤ M) →
                let F : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j := fun σ => f ((σ - s0) / (D.s_e - s0))
                let z_s : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j := fun σ =>
                  ZPert j hj s0 lam B f α β (Set.projIcc (0 : ℝ) 1 zero_le_one ((σ - s0) / (D.s_e - s0)))
                (∀ s₁ ∈ Icc s0 D.s_e, ∀ s₂ ∈ Icc s0 D.s_e,
                  IntervalIntegrable (fun σ => (if h : 0 < k * lam σ then graphOpPair hS j h (B σ) else 0) (z_s σ) + F σ) volume s₁ s₂ ∧
                  z_s s₂ - z_s s₁ = ∫ σ in s₁..s₂,
                    ((if h : 0 < k * lam σ then graphOpPair hS j h (B σ) else 0) (z_s σ) + F σ)) ∧
                (∀ τ : Icc (0 : ℝ) 1,
                  ‖ZPert j hj s0 lam B f α β τ‖ / D.wt (histTimeI s0 D.s_e τ.1) ≤
                    D.Q ^ C_neu * ((if D.h ≤ S.sigma κ_f 0 then |α| + |β| else 0) +
                      ∫ σ in s0..D.s_e, ‖F σ‖ / D.wt σ)) ∧
                (D.h ≤ S.sigma κ_f 0 →
                  frozenGrowCoord hS κ_f (toPair2CLM hS j (ZPert j hj s0 lam B f α β ⟨1, right_mem_Icc.2 zero_le_one⟩)) = α ∧
                  -frozenGrowCoord hS κ_f (toPair1CLM hS j (ZPert j hj s0 lam B f α β ⟨1, right_mem_Icc.2 zero_le_one⟩)) = β ∧
                  ∀ (W_re_f W_im_f : H1D S.P.lo S.P.hi j),
                    graphOpSingle hS j (mul_pos hk (D.lamf_pos hS)) 0 W_re_f = (-S.zOf κ_f 0) • W_im_f →
                    graphOpSingle hS j (mul_pos hk (D.lamf_pos hS)) 0 W_im_f = S.zOf κ_f 0 • W_re_f →
                    evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_re_f) = qOfL2 hS κ_f 0 →
                    oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_re_f) = 0 →
                    evenSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_im_f) = 0 →
                    oddSignL2CLM hS (H1D.derivL2CLM hS.strip.lo_pos hS.strip.lo_lt_hi j 0 W_im_f) = pOfL2 hS κ_f 0 →
                    ‖ZPert j hj s0 lam B f α β ⟨1, right_mem_Icc.2 zero_le_one⟩ -
                        (α • W_re_f - β • W_im_f, -(β • W_re_f + α • W_im_f))‖ ≤
                      D.Q ^ C_neu * (∫ σ in s0..D.s_e, ‖F σ‖ / D.wt σ) +
                        (D.L ^ C_neu / D.Q) * (|α| + |β|))) ∧
            -- 4. Quantitative continuity in `(s0, lam, B, f, α, β)`
            ∃ C_cont : ℝ, 0 < C_cont ∧
              ∀ (j : ℕ) (hj : j ≤ m)
                (s0₁ s0₂ : ℝ) (lam₁ lam₂ B₁ B₂ : ℝ → ℝ),
                InBall s0₁ lam₁ B₁ → InBall s0₂ lam₂ B₂ →
                ∀ (f₁ f₂ : ℝ → H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j)
                  (α₁ α₂ β₁ β₂ M₁ M₂ δ_lam δ_B δ_f : ℝ),
                  AEStronglyMeasurable f₁ (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖f₁ τ‖ ≤ M₁) →
                  AEStronglyMeasurable f₂ (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖f₂ τ‖ ≤ M₂) →
                  0 ≤ M₂ → 0 ≤ δ_lam → 0 ≤ δ_B → 0 ≤ δ_f →
                  (∀ τ ∈ Icc (0 : ℝ) 1, |lam₁ (histTimeI s0₁ D.s_e τ) - lam₂ (histTimeI s0₂ D.s_e τ)| ≤ δ_lam) →
                  (∀ τ ∈ Icc (0 : ℝ) 1, |B₁ (histTimeI s0₁ D.s_e τ) - B₂ (histTimeI s0₂ D.s_e τ)| ≤ δ_B) →
                  (∀ τ ∈ Icc (0 : ℝ) 1, ‖f₁ τ - f₂ τ‖ ≤ δ_f) →
                  ‖ZPert j hj s0₁ lam₁ B₁ f₁ α₁ β₁ - ZPert j hj s0₂ lam₂ B₂ f₂ α₂ β₂‖ ≤
                    C_cont * ((|s0₁ - s0₂| + δ_lam + δ_B) * (M₂ + |α₂| + |β₂|) +
                      |α₁ - α₂| + |β₁ - β₂| + δ_f) := by
  classical
  obtain ⟨C_ctr, L_ctr, hCctr_pos, hLctr1, hctr⟩ :=
    center_graph_solver (S := S) (c := c) (C := C) (cr := cr) (Cr := Cr) (α₀ := α₀) (C_fr := C_fr)
      hS hcr hCr hα₀ hCfr m
  obtain ⟨C_box, hCbox_pos, hbox⟩ := graphOpPair_rescaled_lip_box hS Cr hCr m
  set C_neu : ℝ := C_ctr + 4
  set L₀ : ℝ := max L_ctr (exp 2)
  have hL0_ge1 : 1 ≤ L₀ := hLctr1.trans (le_max_left _ _)
  have hr_pos : ∀ L Q lamf k, 1 ≤ L → 1 ≤ Q → 0 < lamf → 0 < k → k ≤ 3 / 2 →
      0 < neumannRadius Cr α₀ C_ctr C_box L Q lamf k := by
    intro L Q lamf k hL1 hQ1 hlamf hk _
    have hLpos : 0 < L := by linarith
    have hQpos : 0 < Q := by linarith
    have hh : 0 < lamf / L ^ (12 : ℕ) := div_pos hlamf (pow_pos hLpos 12)
    have hlog2 : 0 < log 2 := log_pos one_lt_two
    have hM_nn : 0 ≤ neumannMLip Cr C_box Q lamf k := by unfold neumannMLip; positivity
    have hε : 0 < neumannEps α₀ C_ctr L Q := by unfold neumannEps; positivity
    unfold neumannRadius
    exact lt_min (lt_min (div_pos (mul_pos hα₀ hLpos) (mul_pos two_pos hh)) (div_pos hlog2 hh))
      (lt_min (lt_min (half_pos hlamf) zero_lt_one) (div_pos hε (by linarith)))
  refine ⟨C_neu, L₀, neumannRadius Cr α₀ C_ctr C_box, by dsimp [C_neu]; linarith, hL0_ge1, hr_pos,
    fun D hL {k} hk hk_hi => ?_⟩
  have hL_ctr : L_ctr ≤ D.L := (le_max_left _ _).trans hL
  have hL_e2 : exp 2 ≤ D.L := (le_max_right _ _).trans hL
  have hLpos : 0 < D.L := D.L_pos
  have hL1 : 1 ≤ D.L := D.hL_ge
  have hQpos : 0 < D.Q := D.Q_pos
  have hQ1 : 1 ≤ D.Q := D.Q_ge_one
  have hL_ge4 : (4 : ℝ) ≤ D.L := by
    have h2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4 : (4 : ℝ) ≤ exp 2 := by rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]; nlinarith only [h2]
    exact h4.trans hL_e2
  have hQ_ge2 : (2 : ℝ) ≤ D.Q := by
    have hlog2 : 2 ≤ log D.L := by
      calc (2 : ℝ) = log (exp 2) := (log_exp 2).symm
        _ ≤ log D.L := log_le_log (exp_pos 2) hL_e2
    rw [D.hQ_eq]
    have h2e : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact h2e.trans (exp_le_exp.2 (by nlinarith only [hlog2]))
  have hs0e_D : D.s₀ < D.s_e := D.s0_lt_se hS
  set L_D : ℝ := D.s_e - D.s₀
  have hLD_pos : 0 < L_D := sub_pos.2 hs0e_D
  set κ_f : ℝ := k * D.lamf
  set r : ℝ := neumannRadius Cr α₀ C_ctr C_box D.L D.Q D.lamf k
  set ε_D : ℝ := neumannEps α₀ C_ctr D.L D.Q
  set M_lip : ℝ := neumannMLip Cr C_box D.Q D.lamf k
  set w_lo : ℝ := exp (-(α₀ * D.L))
  have hwlo_pos : 0 < w_lo := exp_pos _
  have hwlo_le_wt : ∀ s : ℝ, w_lo ≤ D.wt s := fun s =>
    exp_le_exp.2 (neg_le_neg (min_le_left _ _))
  have hwt_le1 : ∀ s : ℝ, s ≤ D.s_e → D.wt s ≤ 1 := fun s hs => by
    unfold SmoothCoeffsData.wt
    rw [← exp_zero]
    exact exp_le_exp.2 (neg_nonpos.2 (le_min (mul_nonneg hα₀.le hLpos.le) (mul_nonneg (D.h_pos hS).le (sub_nonneg.2 hs))))
  have hMlip_nn : 0 ≤ M_lip := by have := D.lamf_pos hS; unfold M_lip neumannMLip; positivity
  have hεD_pos : 0 < ε_D := by unfold ε_D neumannEps; positivity
  have hr_bounds :
      r ≤ α₀ * D.L / (2 * D.h) ∧
      r ≤ log 2 / D.h ∧
      r ≤ D.lamf / 2 ∧
      r ≤ 1 ∧
      3 * M_lip * r ≤ ε_D := by
    have hhh : D.lamf / D.L ^ (12 : ℕ) = D.h := D.hh_eq.symm
    have h1 : r ≤ α₀ * D.L / (2 * D.h) := by
      unfold r neumannRadius; rw [← hhh]; exact (min_le_left _ _).trans (min_le_left _ _)
    have h2 : r ≤ log 2 / D.h := by
      unfold r neumannRadius; rw [← hhh]; exact (min_le_left _ _).trans (min_le_right _ _)
    have h3 : r ≤ D.lamf / 2 := by unfold r neumannRadius; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have h4 : r ≤ 1 := by unfold r neumannRadius; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have h5 : r ≤ ε_D / (3 * M_lip + 1) := by unfold r neumannRadius; exact (min_le_right _ _).trans (min_le_right _ _)
    have h5' : 3 * M_lip * r ≤ ε_D := by
      have hmul := (le_div_iff₀ (by linarith : (0 : ℝ) < 3 * M_lip + 1)).1 h5
      have hr_nn : 0 ≤ r := (hr_pos D.L D.Q D.lamf k hL1 hQ1 (D.lamf_pos hS) hk hk_hi).le
      nlinarith only [hmul, hr_nn]
    exact ⟨h1, h2, h3, h4, h5'⟩
  -- Center solver `Z_D` on `[D.s₀, D.s_e]`, packaged opaquely on `[0, 1]` as `R₀, R0CLM`
  obtain ⟨Z_D, hZD_lin, hZD_inc, hZD_props⟩ := hctr D hL_ctr hk hk_hi
  let E_j := fun j => H1D S.P.lo S.P.hi j × H1D S.P.lo S.P.hi j
  let Y_j := fun j => C(Icc (0 : ℝ) 1, E_j j)
  let extC01 : ∀ j, Y_j j → (ℝ → E_j j) := fun _ h u => h (Set.projIcc (0 : ℝ) 1 zero_le_one u)
  have hext_meas : ∀ j (h : Y_j j),
      AEStronglyMeasurable (extC01 j h) (volume.restrict (Icc (0 : ℝ) 1)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ‖extC01 j h u‖ ≤ ‖h‖) := fun j h =>
    ⟨(h.continuous.comp continuous_projIcc).aestronglyMeasurable, fun u _ => ContinuousMap.norm_coe_le_norm h _⟩
  obtain ⟨R₀, R0CLM, hR0CLM_apply, hR0_lin, hR0_inc, hR0_wt_bd, hR0_sup_bd, hR0CLM_norm,
      hR0CLM_inc, hR0_mild01, hR0_proj⟩ :=
    neumann_rescaled_center_ops hS hcr hCr hα₀ hCfr m hCctr_pos D hk Z_D hZD_lin hZD_inc hZD_props
  -- Center rescaled operator `A_op`
  let A_op : ∀ (j : ℕ) (s0 : ℝ) (lam B : ℝ → ℝ), ℝ → (E_j j →L[ℝ] E_j j) := fun j s0 lam B τ =>
    (D.s_e - s0) • (if h : 0 < k * lam (histTimeI s0 D.s_e τ) then graphOpPair hS j h (B (histTimeI s0 D.s_e τ)) else 0)
  have hAD_cont : ∀ j : ℕ, ContinuousOn (A_op j D.s₀ D.lam D.B) (Icc (0 : ℝ) 1) := fun j => by
    have hmap : ContinuousOn (histTimeI D.s₀ D.s_e) (Icc (0 : ℝ) 1) :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
    have hlam_c : ContinuousOn D.lam (Icc D.s₀ D.s_e) := fun s hs => (D.hlam_deriv s hs).continuousWithinAt
    have hB_c0 : ContinuousOn D.B (Icc D.s₀ D.s_e) := fun s hs => (D.hB_deriv s hs).continuousWithinAt
    have hκ_c : ContinuousOn (fun τ => k * D.lam (histTimeI D.s₀ D.s_e τ)) (Icc (0 : ℝ) 1) :=
      continuousOn_const.mul (hlam_c.comp hmap (histTimeI_mapsTo_Icc hs0e_D.le))
    have hB_c : ContinuousOn (fun τ => D.B (histTimeI D.s₀ D.s_e τ)) (Icc (0 : ℝ) 1) :=
      hB_c0.comp hmap (histTimeI_mapsTo_Icc hs0e_D.le)
    exact (continuousOn_graphOpPair_path hS j hκ_c hB_c
      fun τ hτ => mul_pos hk (D.hlam_pos _ (histTimeI_mapsTo_Icc hs0e_D.le hτ))).const_smul (D.s_e - D.s₀)
  -- Safe ball properties for any `(s0, lam, B)` in `InBall`
  let InBall := fun (s0 : ℝ) (lam B : ℝ → ℝ) =>
    ContinuousOn lam (Icc s0 D.s_e) ∧ ContinuousOn B (Icc s0 D.s_e) ∧
    |s0 - D.s₀| ≤ r ∧
    (∀ τ ∈ Icc (0 : ℝ) 1,
      |lam (histTimeI s0 D.s_e τ) - D.lam (histTimeI D.s₀ D.s_e τ)| ≤ r ∧
      |B (histTimeI s0 D.s_e τ) - D.B (histTimeI D.s₀ D.s_e τ)| ≤ r)
  have hD_inBall : InBall D.s₀ D.lam D.B := by
    have hr_nn : 0 ≤ r := (hr_pos D.L D.Q D.lamf k hL1 hQ1 (D.lamf_pos hS) hk hk_hi).le
    exact ⟨fun s hs => (D.hlam_deriv s hs).continuousWithinAt, fun s hs => (D.hB_deriv s hs).continuousWithinAt,
      by rw [sub_self, abs_zero]; exact hr_nn, fun τ _ => ⟨by rw [sub_self, abs_zero]; exact hr_nn, by rw [sub_self, abs_zero]; exact hr_nn⟩⟩
  have hInBall_box : ∀ {s0 lam B}, InBall s0 lam B →
      s0 < D.s_e ∧ D.s_e - s0 ≤ 2 * D.Q ^ (2 : ℕ) ∧ |s0 - D.s₀| ≤ log 2 / D.h ∧
      (∀ τ ∈ Icc (0 : ℝ) 1,
        D.lamf / 2 ≤ lam (histTimeI s0 D.s_e τ) ∧
        lam (histTimeI s0 D.s_e τ) ≤ D.Q ^ (3000 : ℝ) + 1 ∧
        |B (histTimeI s0 D.s_e τ)| ≤ Cr * D.Q ^ (1500 : ℝ) + 1) := by
    intro s0 lam B ⟨_, _, hs0r, hτr⟩
    have hLD_gt : α₀ * D.L / D.h < L_D := by
      dsimp only [L_D]; linarith [D.hs_b_eq, D.hs0_lt_sb]
    have hs0_half : |s0 - D.s₀| ≤ L_D / 2 := by
      calc |s0 - D.s₀| ≤ r := hs0r
        _ ≤ α₀ * D.L / (2 * D.h) := hr_bounds.1
        _ = (α₀ * D.L / D.h) / 2 := by ring
        _ ≤ L_D / 2 := by linarith
    have hs0_lt : s0 < D.s_e := by
      have := (abs_le.1 hs0_half).2
      dsimp only [L_D] at this; linarith
    have hLc_le : D.s_e - s0 ≤ 2 * D.Q ^ (2 : ℕ) := by
      have := (abs_le.1 hs0_half).1
      have hLD_Q2 : L_D ≤ D.Q ^ (2 : ℕ) := D.se_sub_s0_le hS
      dsimp only [L_D] at this hLD_Q2; linarith
    refine ⟨hs0_lt, hLc_le, hs0r.trans hr_bounds.2.1, fun τ hτ => ?_⟩
    have hD_mem := histTimeI_mapsTo_Icc hs0e_D.le hτ
    have hlamD_lo : D.lamf ≤ D.lam (histTimeI D.s₀ D.s_e τ) := D.hlam_ge _ hD_mem
    have hlamD_hi : D.lam (histTimeI D.s₀ D.s_e τ) ≤ D.Q ^ (3000 : ℝ) := by
      calc D.lam (histTimeI D.s₀ D.s_e τ) ≤ D.lam D.s₀ := D.lam_antitone (left_mem_Icc.2 hs0e_D.le) hD_mem hD_mem.1
        _ = D.Q ^ (3000 : ℕ) := D.hlam_s0
        _ = D.Q ^ (3000 : ℝ) := by rw [show (3000 : ℝ) = (3000 : ℕ) by norm_num, rpow_natCast]
    have hBD_hi : |D.B (histTimeI D.s₀ D.s_e τ)| ≤ Cr * D.Q ^ (1500 : ℝ) := by
      rw [abs_of_pos (D.hB_pos _ hD_mem)]
      have hsq : √(D.lam (histTimeI D.s₀ D.s_e τ)) ≤ D.Q ^ (1500 : ℝ) := by
        rw [sqrt_eq_rpow]
        calc D.lam (histTimeI D.s₀ D.s_e τ) ^ (1 / 2 : ℝ) ≤ (D.Q ^ (3000 : ℝ)) ^ (1 / 2 : ℝ) :=
              rpow_le_rpow (D.hlam_pos _ hD_mem).le hlamD_hi (by norm_num)
          _ = D.Q ^ (1500 : ℝ) := by rw [← rpow_mul hQpos.le]; norm_num
      calc D.B (histTimeI D.s₀ D.s_e τ) ≤ Cr * √(D.lam (histTimeI D.s₀ D.s_e τ)) / D.Q := (D.hB_bd _ hD_mem).2
        _ ≤ Cr * D.Q ^ (1500 : ℝ) / 1 := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsq hCr) zero_lt_one hQ1
        _ = Cr * D.Q ^ (1500 : ℝ) := div_one _
    have hdl := (abs_le.1 ((hτr τ hτ).1.trans hr_bounds.2.2.1))
    have hdl1 := (abs_le.1 ((hτr τ hτ).1.trans hr_bounds.2.2.2.1))
    have hdb := (abs_le.1 ((hτr τ hτ).2.trans hr_bounds.2.2.2.1))
    refine ⟨by linarith, by linarith, ?_⟩
    have htri : |B (histTimeI s0 D.s_e τ)| ≤ |D.B (histTimeI D.s₀ D.s_e τ)| + |B (histTimeI s0 D.s_e τ) - D.B (histTimeI D.s₀ D.s_e τ)| := by
      have : B (histTimeI s0 D.s_e τ) = D.B (histTimeI D.s₀ D.s_e τ) + (B (histTimeI s0 D.s_e τ) - D.B (histTimeI D.s₀ D.s_e τ)) := by ring
      conv_lhs => rw [this]
      exact abs_add_le _ _
    linarith [((hτr τ hτ).2.trans hr_bounds.2.2.2.1)]
  have hA_cont_ball : ∀ {s0 lam B}, InBall s0 lam B → ∀ j : ℕ, ContinuousOn (A_op j s0 lam B) (Icc (0 : ℝ) 1) := by
    intro s0 lam B hB j
    obtain ⟨hs0_lt, _, _, hbox_c⟩ := hInBall_box hB
    have hmap : ContinuousOn (histTimeI s0 D.s_e) (Icc (0 : ℝ) 1) :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
    have hκ_c : ContinuousOn (fun τ => k * lam (histTimeI s0 D.s_e τ)) (Icc (0 : ℝ) 1) :=
      continuousOn_const.mul (hB.1.comp hmap (histTimeI_mapsTo_Icc hs0_lt.le))
    have hB_c : ContinuousOn (fun τ => B (histTimeI s0 D.s_e τ)) (Icc (0 : ℝ) 1) :=
      hB.2.1.comp hmap (histTimeI_mapsTo_Icc hs0_lt.le)
    have hκ_pos : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < k * lam (histTimeI s0 D.s_e τ) := fun τ hτ =>
      mul_pos hk (lt_of_lt_of_le (half_pos (D.lamf_pos hS)) (hbox_c τ hτ).1)
    exact (continuousOn_graphOpPair_path hS j hκ_c hB_c hκ_pos).const_smul (D.s_e - s0)
  have hA_diff_ball : ∀ {s0₁ s0₂ lam₁ lam₂ B₁ B₂}, InBall s0₁ lam₁ B₁ → InBall s0₂ lam₂ B₂ →
      ∀ (j : ℕ), j ≤ m → ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖A_op j s0₁ lam₁ B₁ τ - A_op j s0₂ lam₂ B₂ τ‖ ≤
          M_lip * (|s0₁ - s0₂| +
            |lam₁ (histTimeI s0₁ D.s_e τ) - lam₂ (histTimeI s0₂ D.s_e τ)| +
            |B₁ (histTimeI s0₁ D.s_e τ) - B₂ (histTimeI s0₂ D.s_e τ)|) := by
    intro s0₁ s0₂ lam₁ lam₂ B₁ B₂ hB1 hB2 j hj τ hτ
    obtain ⟨hs1, hL1_hi, _, hbox1⟩ := hInBall_box hB1
    obtain ⟨hs2, hL2_hi, _, hbox2⟩ := hInBall_box hB2
    have hκ1 : 0 < k * lam₁ (histTimeI s0₁ D.s_e τ) := mul_pos hk (lt_of_lt_of_le (half_pos (D.lamf_pos hS)) (hbox1 τ hτ).1)
    have hκ2 : 0 < k * lam₂ (histTimeI s0₂ D.s_e τ) := mul_pos hk (lt_of_lt_of_le (half_pos (D.lamf_pos hS)) (hbox2 τ hτ).1)
    dsimp only [A_op]; rw [dite_eq_left hκ1, dite_eq_left hκ2]
    have hres := hbox hQ1 (D.lamf_pos hS) hk hk_hi j hj (sub_pos.2 hs1).le hL1_hi (sub_pos.2 hs2).le hL2_hi
      (hbox1 τ hτ).1 (hbox1 τ hτ).2.1 (hbox2 τ hτ).1 (hbox2 τ hτ).2.1 (hbox1 τ hτ).2.2 (hbox2 τ hτ).2.2 hκ1 hκ2
    have hs_eq : |(D.s_e - s0₁) - (D.s_e - s0₂)| = |s0₁ - s0₂| := by
      rw [show (D.s_e - s0₁) - (D.s_e - s0₂) = -(s0₁ - s0₂) by ring, abs_neg]
    rwa [hs_eq] at hres
  -- Package `ΔCLM` opaquely via existential so the kernel never unfolds `pointwiseOpCLM`!
  obtain ⟨ΔCLM, hΔ_pt, hΔ_norm, hΔ_diff⟩ :
      ∃ ΔCLM : ∀ (j : ℕ) (s0 : ℝ) (lam B : ℝ → ℝ), Y_j j →L[ℝ] Y_j j,
        (∀ {s0 lam B}, InBall s0 lam B → ∀ (j : ℕ) (z : Y_j j) (τ : Icc (0 : ℝ) 1),
          ΔCLM j s0 lam B z τ = (A_op j s0 lam B τ.1 - A_op j D.s₀ D.lam D.B τ.1) (z τ)) ∧
        (∀ {s0 lam B}, InBall s0 lam B → ∀ (j : ℕ), j ≤ m → ‖ΔCLM j s0 lam B‖ ≤ ε_D) ∧
        (∀ {s0₁ s0₂ lam₁ lam₂ B₁ B₂}, InBall s0₁ lam₁ B₁ → InBall s0₂ lam₂ B₂ →
          ∀ (j : ℕ), j ≤ m → ∀ {δ_lam δ_B : ℝ}, 0 ≤ δ_lam → 0 ≤ δ_B →
          (∀ τ ∈ Icc (0 : ℝ) 1, |lam₁ (histTimeI s0₁ D.s_e τ) - lam₂ (histTimeI s0₂ D.s_e τ)| ≤ δ_lam) →
          (∀ τ ∈ Icc (0 : ℝ) 1, |B₁ (histTimeI s0₁ D.s_e τ) - B₂ (histTimeI s0₂ D.s_e τ)| ≤ δ_B) →
          ‖ΔCLM j s0₁ lam₁ B₁ - ΔCLM j s0₂ lam₂ B₂‖ ≤ M_lip * (|s0₁ - s0₂| + δ_lam + δ_B)) := by
    let Δ₀ : ∀ (j : ℕ) (s0 : ℝ) (lam B : ℝ → ℝ), Y_j j →L[ℝ] Y_j j := fun j s0 lam B =>
      if h : InBall s0 lam B then
        pointwiseOpCLM (fun τ => A_op j s0 lam B τ - A_op j D.s₀ D.lam D.B τ)
          ((hA_cont_ball h j).sub (hAD_cont j))
      else 0
    refine ⟨Δ₀, ?_, ?_, ?_⟩
    · intro s0 lam B hB j z τ
      have hΔeq : Δ₀ j s0 lam B = pointwiseOpCLM (fun τ => A_op j s0 lam B τ - A_op j D.s₀ D.lam D.B τ)
          ((hA_cont_ball hB j).sub (hAD_cont j)) := by dsimp only [Δ₀]; rw [dite_eq_left hB]
      rw [hΔeq]; rfl
    · intro s0 lam B hB j hj
      have hΔeq : Δ₀ j s0 lam B = pointwiseOpCLM (fun τ => A_op j s0 lam B τ - A_op j D.s₀ D.lam D.B τ)
          ((hA_cont_ball hB j).sub (hAD_cont j)) := by dsimp only [Δ₀]; rw [dite_eq_left hB]
      rw [hΔeq]
      refine pointwiseOpCLM_opNorm_le _ _ hεD_pos.le fun τ hτ => ?_
      have h1 := hA_diff_ball hB hD_inBall j hj τ hτ
      have h2 : |s0 - D.s₀| + |lam (histTimeI s0 D.s_e τ) - D.lam (histTimeI D.s₀ D.s_e τ)| +
          |B (histTimeI s0 D.s_e τ) - D.B (histTimeI D.s₀ D.s_e τ)| ≤ 3 * r := by
        linarith [hB.2.2.1, (hB.2.2.2 τ hτ).1, (hB.2.2.2 τ hτ).2]
      calc _ ≤ M_lip * (3 * r) := h1.trans (mul_le_mul_of_nonneg_left h2 hMlip_nn)
        _ = 3 * M_lip * r := by ring
        _ ≤ ε_D := hr_bounds.2.2.2.2
    · intro s0₁ s0₂ lam₁ lam₂ B₁ B₂ hB1 hB2 j hj δ_lam δ_B hδl hδB hdl hdB
      have h1 : Δ₀ j s0₁ lam₁ B₁ = pointwiseOpCLM (fun τ => A_op j s0₁ lam₁ B₁ τ - A_op j D.s₀ D.lam D.B τ)
          ((hA_cont_ball hB1 j).sub (hAD_cont j)) := by dsimp only [Δ₀]; rw [dite_eq_left hB1]
      have h2 : Δ₀ j s0₂ lam₂ B₂ = pointwiseOpCLM (fun τ => A_op j s0₂ lam₂ B₂ τ - A_op j D.s₀ D.lam D.B τ)
          ((hA_cont_ball hB2 j).sub (hAD_cont j)) := by dsimp only [Δ₀]; rw [dite_eq_left hB2]
      rw [h1, h2]
      refine pointwiseOpCLM_sub_opNorm_le _ _ _ _ (by positivity) fun τ hτ => ?_
      have hsub : (A_op j s0₁ lam₁ B₁ τ - A_op j D.s₀ D.lam D.B τ) -
          (A_op j s0₂ lam₂ B₂ τ - A_op j D.s₀ D.lam D.B τ) =
          A_op j s0₁ lam₁ B₁ τ - A_op j s0₂ lam₂ B₂ τ := by abel
      rw [hsub]
      exact (hA_diff_ball hB1 hB2 j hj τ hτ).trans
        (mul_le_mul_of_nonneg_left (by linarith [hdl τ hτ, hdB τ hτ]) hMlip_nn)
  let B_op := neumannBop R0CLM ΔCLM
  let ZPert := neumannZPert D.s_e R₀ R0CLM ΔCLM
  have hΔ_spec : ∀ {s0 lam B} (hB : InBall s0 lam B) (j : ℕ) (hj : j ≤ m),
      (∀ z τ, ΔCLM j s0 lam B z τ = (A_op j s0 lam B τ.1 - A_op j D.s₀ D.lam D.B τ.1) (z τ)) ∧
      ‖ΔCLM j s0 lam B‖ ≤ ε_D ∧ ‖B_op j hj s0 lam B‖ ≤ 1 / 2 := by
    intro s0 lam B hB j hj
    have hB_norm : ‖B_op j hj s0 lam B‖ ≤ 1 / 2 := by
      dsimp only [B_op, neumannBop]; rw [norm_neg]
      calc ‖(ΔCLM j s0 lam B).comp (R0CLM j hj)‖
          ≤ ‖ΔCLM j s0 lam B‖ * ‖R0CLM j hj‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ε_D * (D.Q ^ C_ctr / w_lo) := mul_le_mul (hΔ_norm hB j hj) (hR0CLM_norm j hj) (norm_nonneg _) hεD_pos.le
        _ = (1 / 4 : ℝ) * (D.Q ^ C_ctr / (D.Q ^ (2 * C_ctr + 2) + 1)) := by
            unfold ε_D neumannEps w_lo; field_simp [(exp_pos _).ne', (by positivity : (0 : ℝ) < D.Q ^ (2 * C_ctr + 2) + 1).ne']
        _ ≤ (1 / 4 : ℝ) * 1 := by
            refine mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 ?_) (by norm_num)
            have h1 : D.Q ^ C_ctr ≤ D.Q ^ (2 * C_ctr + 2) := rpow_le_rpow_of_exponent_le hQ1 (by linarith)
            linarith
        _ ≤ 1 / 2 := by norm_num
    exact ⟨hΔ_pt hB j, hΔ_norm hB j hj, hB_norm⟩
  -- Helper: `2 * ε_D * (D.Q ^ (2 * C_ctr) / w_lo) ≤ D.Q ^ (-2 : ℝ)`
  have hpert_small : 2 * ε_D * (D.Q ^ (2 * C_ctr) / w_lo) ≤ D.Q ^ (-2 : ℝ) := by
    have heq : 2 * ε_D * (D.Q ^ (2 * C_ctr) / w_lo) =
        (1 / 2 : ℝ) * (D.Q ^ (2 * C_ctr) / (D.Q ^ (2 * C_ctr + 2) + 1)) := by
      unfold ε_D neumannEps w_lo; field_simp [(exp_pos _).ne', (by positivity : (0 : ℝ) < D.Q ^ (2 * C_ctr + 2) + 1).ne']; ring
    rw [heq]
    have hdiv : D.Q ^ (2 * C_ctr) / (D.Q ^ (2 * C_ctr + 2) + 1) ≤ D.Q ^ (-2 : ℝ) := by
      have h1 : D.Q ^ (2 * C_ctr) / (D.Q ^ (2 * C_ctr + 2) + 1) ≤ D.Q ^ (2 * C_ctr) / D.Q ^ (2 * C_ctr + 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have h2 : D.Q ^ (2 * C_ctr) / D.Q ^ (2 * C_ctr + 2) = D.Q ^ (-2 : ℝ) := by
        rw [← rpow_sub hQpos]; congr 1; ring
      exact h1.trans_eq h2
    linarith [rpow_pos_of_pos hQpos (-2 : ℝ)]
  refine ⟨ZPert, ?_, ?_, ?_, ?_, ?_⟩
  · -- 0. Safe domain properties
    intro s0 lam B hB
    obtain ⟨hs0_lt, _, _, hbox_c⟩ := hInBall_box hB
    refine ⟨hs0_lt, fun s hs => ?_⟩
    have hmem := histTimeI_inv_mapsTo_Icc hs0_lt hs
    have h1 := (hbox_c _ hmem).1
    rw [histTimeI_right_inv hs0_lt] at h1
    exact lt_of_lt_of_le (half_pos (D.lamf_pos hS)) h1
  · -- 1. Exact linearity in `(f, α, β)`
    intro s0 lam B hB j hj f₁ f₂ α₁ α₂ β₁ β₂ t M₁ M₂ h1m h1b h2m h2b τ
    have h1m' : AEStronglyMeasurable (fun u => (D.s_e - s0) • f₁ u) (volume.restrict (Icc (0 : ℝ) 1)) :=
      h1m.const_smul (D.s_e - s0)
    have h2m' : AEStronglyMeasurable (fun u => (D.s_e - s0) • f₂ u) (volume.restrict (Icc (0 : ℝ) 1)) :=
      h2m.const_smul (D.s_e - s0)
    have h1b' : ∀ u ∈ Icc (0 : ℝ) 1, ‖(D.s_e - s0) • f₁ u‖ ≤ |D.s_e - s0| * max M₁ 0 := fun u hu => by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left ((h1b u hu).trans (le_max_left _ _)) (abs_nonneg _)
    have h2b' : ∀ u ∈ Icc (0 : ℝ) 1, ‖(D.s_e - s0) • f₂ u‖ ≤ |D.s_e - s0| * max M₂ 0 := fun u hu => by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left ((h2b u hu).trans (le_max_left _ _)) (abs_nonneg _)
    have hlin0 : R₀ j hj (fun u => (D.s_e - s0) • (f₁ u + t • f₂ u)) (α₁ + t * α₂) (β₁ + t * β₂) =
        R₀ j hj (fun u => (D.s_e - s0) • f₁ u) α₁ β₁ + t • R₀ j hj (fun u => (D.s_e - s0) • f₂ u) α₂ β₂ := by
      have heq : (fun u => (D.s_e - s0) • (f₁ u + t • f₂ u)) =
          fun u => (D.s_e - s0) • f₁ u + t • ((D.s_e - s0) • f₂ u) := by
        funext u; rw [smul_add, smul_comm]
      rw [heq]
      exact hR0_lin j hj (fun u => (D.s_e - s0) • f₁ u) (fun u => (D.s_e - s0) • f₂ u)
        α₁ α₂ β₁ β₂ t (|D.s_e - s0| * max M₁ 0) (|D.s_e - s0| * max M₂ 0) h1m' h1b' h2m' h2b'
    have hT_lin : ∀ (x y : Y_j j),
        R0CLM j hj (neumannInv (B_op j hj s0 lam B) (ΔCLM j s0 lam B (x + t • y))) =
          R0CLM j hj (neumannInv (B_op j hj s0 lam B) (ΔCLM j s0 lam B x)) +
            t • R0CLM j hj (neumannInv (B_op j hj s0 lam B) (ΔCLM j s0 lam B y)) := by
      intro x y
      generalize ΔCLM j s0 lam B = A₁
      generalize neumannInv (B_op j hj s0 lam B) = A₂
      generalize R0CLM j hj = A₃
      rw [map_add A₁, map_smul A₁, map_add A₂, map_smul A₂, map_add A₃, map_smul A₃]
    dsimp only [ZPert, neumannZPert]
    rw [hlin0, hT_lin]
    change (R₀ j hj (fun u => (D.s_e - s0) • f₁ u) α₁ β₁ τ +
        t • R₀ j hj (fun u => (D.s_e - s0) • f₂ u) α₂ β₂ τ) +
        (R0CLM j hj (neumannInv (B_op j hj s0 lam B) (ΔCLM j s0 lam B (R₀ j hj (fun u => (D.s_e - s0) • f₁ u) α₁ β₁))) τ +
          t • R0CLM j hj (neumannInv (B_op j hj s0 lam B) (ΔCLM j s0 lam B (R₀ j hj (fun u => (D.s_e - s0) • f₂ u) α₂ β₂))) τ) =
      (R₀ j hj (fun u => (D.s_e - s0) • f₁ u) α₁ β₁ τ +
        R0CLM j hj (neumannInv (B_op j hj s0 lam B) (ΔCLM j s0 lam B (R₀ j hj (fun u => (D.s_e - s0) • f₁ u) α₁ β₁))) τ) +
        t • (R₀ j hj (fun u => (D.s_e - s0) • f₂ u) α₂ β₂ τ +
          R0CLM j hj (neumannInv (B_op j hj s0 lam B) (ΔCLM j s0 lam B (R₀ j hj (fun u => (D.s_e - s0) • f₂ u) α₂ β₂))) τ)
    rw [smul_add]; abel
  · -- 2. Exact `inclPairCLM` consistency across `i ≤ j ≤ m`
    intro s0 lam B hB i j hij hj f α β M hfm hfb τ
    have hfm' : AEStronglyMeasurable (fun u => (D.s_e - s0) • f u) (volume.restrict (Icc (0 : ℝ) 1)) :=
      hfm.const_smul (D.s_e - s0)
    have hfb' : ∀ u ∈ Icc (0 : ℝ) 1, ‖(D.s_e - s0) • f u‖ ≤ |D.s_e - s0| * max M 0 := fun u hu => by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left ((hfb u hu).trans (le_max_left _ _)) (abs_nonneg _)
    let ιY : Y_j j →L[ℝ] Y_j i := postcompC01CLM (inclPairCLM hS hij)
    have hΔ_comm : ιY.comp (ΔCLM j s0 lam B) = (ΔCLM i s0 lam B).comp ιY := by
      refine ContinuousLinearMap.ext fun z => ContinuousMap.ext fun u => ?_
      change inclPairCLM hS hij (ΔCLM j s0 lam B z u) = ΔCLM i s0 lam B (ιY z) u
      rw [(hΔ_spec hB j hj).1 z u, (hΔ_spec hB i (hij.trans hj)).1 (ιY z) u]
      have hcommA : ∀ s0' lam' B', InBall s0' lam' B' →
          inclPairCLM hS hij (A_op j s0' lam' B' u.1 (z u)) = A_op i s0' lam' B' u.1 (inclPairCLM hS hij (z u)) := by
        intro s0' lam' B' hB'
        obtain ⟨_, _, _, hbox'⟩ := hInBall_box hB'
        have hκ' : 0 < k * lam' (histTimeI s0' D.s_e u.1) := mul_pos hk (lt_of_lt_of_le (half_pos (D.lamf_pos hS)) (hbox' u.1 u.2).1)
        dsimp only [A_op]; rw [dite_eq_left hκ', dite_eq_left hκ']
        change inclPairCLM hS hij ((D.s_e - s0') • graphOpPair hS j hκ' (B' (histTimeI s0' D.s_e u.1)) (z u)) =
          (D.s_e - s0') • graphOpPair hS i hκ' (B' (histTimeI s0' D.s_e u.1)) (inclPairCLM hS hij (z u))
        rw [map_smul, inclPairCLM_graphOpPair]
      change inclPairCLM hS hij (A_op j s0 lam B u.1 (z u) - A_op j D.s₀ D.lam D.B u.1 (z u)) =
        A_op i s0 lam B u.1 (inclPairCLM hS hij (z u)) - A_op i D.s₀ D.lam D.B u.1 (inclPairCLM hS hij (z u))
      rw [map_sub, hcommA s0 lam B hB, hcommA D.s₀ D.lam D.B hD_inBall]
    have hB_comm : ιY.comp (B_op j hj s0 lam B) = (B_op i (hij.trans hj) s0 lam B).comp ιY := by
      dsimp only [B_op, neumannBop]
      rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp]
      congr 1
      calc ιY.comp ((ΔCLM j s0 lam B).comp (R0CLM j hj))
          = (ιY.comp (ΔCLM j s0 lam B)).comp (R0CLM j hj) := (ContinuousLinearMap.comp_assoc _ _ _).symm
        _ = ((ΔCLM i s0 lam B).comp ιY).comp (R0CLM j hj) := by rw [hΔ_comm]
        _ = (ΔCLM i s0 lam B).comp (ιY.comp (R0CLM j hj)) := ContinuousLinearMap.comp_assoc _ _ _
        _ = (ΔCLM i s0 lam B).comp ((R0CLM i (hij.trans hj)).comp ιY) := by rw [hR0CLM_inc hij hj]
        _ = ((ΔCLM i s0 lam B).comp (R0CLM i (hij.trans hj))).comp ιY := (ContinuousLinearMap.comp_assoc _ _ _).symm
    have hz0_inc : ιY (R₀ j hj (fun u => (D.s_e - s0) • f u) α β) =
        R₀ i (hij.trans hj) (fun u => (D.s_e - s0) • inclPairCLM hS hij (f u)) α β := by
      have heq : (fun u => inclPairCLM hS hij ((D.s_e - s0) • f u)) =
          fun u => (D.s_e - s0) • inclPairCLM hS hij (f u) := by funext u; exact map_smul _ _ _
      rw [← heq]
      exact hR0_inc hij hj (fun u => (D.s_e - s0) • f u) α β _ hfm' hfb'
    have htot_inc : ιY (ZPert j hj s0 lam B f α β) =
        ZPert i (hij.trans hj) s0 lam B (fun u => inclPairCLM hS hij (f u)) α β := by
      dsimp only [ZPert, neumannZPert]
      rw [map_add, hz0_inc]
      congr 1
      have h1 := congrArg (fun T : Y_j j →L[ℝ] Y_j i =>
        T (neumannInv (B_op j hj s0 lam B) (ΔCLM j s0 lam B (R₀ j hj (fun u => (D.s_e - s0) • f u) α β))))
        (hR0CLM_inc hij hj)
      change ιY (R0CLM j hj _) = R0CLM i (hij.trans hj) (ιY _) at h1
      rw [h1, neumannInv_intertwine ιY (hΔ_spec hB j hj).2.2 (hΔ_spec hB i (hij.trans hj)).2.2 hB_comm]
      have h2 := congrArg (fun T : Y_j j →L[ℝ] Y_j i => T (R₀ j hj (fun u => (D.s_e - s0) • f u) α β)) hΔ_comm
      change ιY (ΔCLM j s0 lam B _) = ΔCLM i s0 lam B (ιY _) at h2
      rw [h2, hz0_inc]
    exact congrArg (fun z : Y_j i => z τ) htot_inc
  · -- 3. Exact `s`-time mild ODE, weighted bound, exact projection & sharp alignment
    intro s0 lam B hB j hj f α β M hfm hfb
    obtain ⟨hs0_lt, _, hs0_log2, hbox_c⟩ := hInBall_box hB
    have hLc_pos : 0 < D.s_e - s0 := sub_pos.2 hs0_lt
    let F : ℝ → E_j j := fun σ => f ((σ - s0) / (D.s_e - s0))
    let z : Y_j j := ZPert j hj s0 lam B f α β
    let z₀ : Y_j j := R₀ j hj (fun u => (D.s_e - s0) • f u) α β
    let H : Y_j j := neumannInv (B_op j hj s0 lam B) (ΔCLM j s0 lam B z₀)
    have hz_eq : z = z₀ + R0CLM j hj H := rfl
    have hH_eq : H = ΔCLM j s0 lam B z := by
      have hinv := congrArg (fun T : Y_j j →L[ℝ] Y_j j => T (ΔCLM j s0 lam B z₀))
        (neumannInv_left_inv (hΔ_spec hB j hj).2.2)
      change H + -(ΔCLM j s0 lam B (R0CLM j hj H)) = ΔCLM j s0 lam B z₀ at hinv
      rw [← sub_eq_add_neg] at hinv
      have h1 : H = ΔCLM j s0 lam B z₀ + ΔCLM j s0 lam B (R0CLM j hj H) := eq_add_of_sub_eq hinv
      rw [← map_add] at h1
      exact h1
    have hfm' : AEStronglyMeasurable (fun u => (D.s_e - s0) • f u) (volume.restrict (Icc (0 : ℝ) 1)) :=
      hfm.const_smul (D.s_e - s0)
    have hfb' : ∀ u ∈ Icc (0 : ℝ) 1, ‖(D.s_e - s0) • f u‖ ≤ |D.s_e - s0| * max M 0 := fun u hu => by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left ((hfb u hu).trans (le_max_left _ _)) (abs_nonneg _)
    -- 3a. Exact `[0, 1]` mild ODE, then change variables to `[s0, D.s_e]`
    have hmild01 : ∀ τ : Icc (0 : ℝ) 1,
        z τ = z ⟨0, left_mem_Icc.2 zero_le_one⟩ +
          ∫ u in (0 : ℝ)..τ.1, (A_op j s0 lam B u (z (Set.projIcc (0 : ℝ) 1 zero_le_one u)) + (D.s_e - s0) • f u) := by
      intro τ
      have h1 := hR0_mild01 j hj (fun u => (D.s_e - s0) • f u) α β _ hfm' hfb' τ
      have h2 := hR0_mild01 j hj (extC01 j H) 0 0 ‖H‖ (hext_meas j H).1 (hext_meas j H).2 τ
      have hint1 : IntervalIntegrable (fun u => A_op j D.s₀ D.lam D.B u (z₀ (Set.projIcc (0 : ℝ) 1 zero_le_one u)) +
          (D.s_e - s0) • f u) volume 0 τ.1 := by
        have ha : IntervalIntegrable (fun u => A_op j D.s₀ D.lam D.B u (z₀ (Set.projIcc (0 : ℝ) 1 zero_le_one u))) volume 0 τ.1 :=
          (((hAD_cont j).clm_apply (z₀.continuous.comp continuous_projIcc).continuousOn).mono
            (uIcc_subset_Icc (left_mem_Icc.2 zero_le_one) τ.2)).intervalIntegrable
        have hf : IntervalIntegrable (fun u => (D.s_e - s0) • f u) volume 0 τ.1 := by
          rw [intervalIntegrable_iff]
          exact IntegrableOn.mono_set (memLp_one_iff_integrable.1 (memLp_one_Icc_of_bdd hfm' hfb'))
            (Ioc_subset_Icc_self.trans (uIcc_subset_Icc (left_mem_Icc.2 zero_le_one) τ.2))
        exact ha.add hf
      have hint2 : IntervalIntegrable (fun u => A_op j D.s₀ D.lam D.B u (R0CLM j hj H (Set.projIcc (0 : ℝ) 1 zero_le_one u)) +
          extC01 j H u) volume 0 τ.1 :=
        ((((hAD_cont j).clm_apply ((R0CLM j hj H).continuous.comp continuous_projIcc).continuousOn).add
          (H.continuous.comp continuous_projIcc).continuousOn).mono
          (uIcc_subset_Icc (left_mem_Icc.2 zero_le_one) τ.2)).intervalIntegrable
      have hsum : z τ = z ⟨0, left_mem_Icc.2 zero_le_one⟩ +
          ∫ u in (0 : ℝ)..τ.1,
            ((A_op j D.s₀ D.lam D.B u (z₀ (Set.projIcc (0 : ℝ) 1 zero_le_one u)) + (D.s_e - s0) • f u) +
             (A_op j D.s₀ D.lam D.B u (R0CLM j hj H (Set.projIcc (0 : ℝ) 1 zero_le_one u)) + extC01 j H u)) := by
        rw [intervalIntegral.integral_add hint1 hint2]
        have hR0_eq : R0CLM j hj H = R₀ j hj (extC01 j H) 0 0 := hR0CLM_apply j hj H
        change z₀ τ + R0CLM j hj H τ = (z₀ ⟨0, _⟩ + R0CLM j hj H ⟨0, _⟩) + _
        rw [hR0_eq, h1, h2]; abel
      rw [hsum]; congr 1
      refine intervalIntegral.integral_congr fun u hu => ?_
      have huI : u ∈ Icc (0 : ℝ) 1 := (uIcc_subset_Icc (left_mem_Icc.2 zero_le_one) τ.2) hu
      have hp : Set.projIcc (0 : ℝ) 1 zero_le_one u = ⟨u, huI⟩ := Set.projIcc_of_mem zero_le_one huI
      have hHu : extC01 j H u = (A_op j s0 lam B u - A_op j D.s₀ D.lam D.B u) (z ⟨u, huI⟩) := by
        dsimp only [extC01]; rw [hp, hH_eq, (hΔ_spec hB j hj).1 z ⟨u, huI⟩]
      rw [hHu, hp]
      change A_op j D.s₀ D.lam D.B u (z₀ ⟨u, huI⟩) + (D.s_e - s0) • f u +
          (A_op j D.s₀ D.lam D.B u (R0CLM j hj H ⟨u, huI⟩) +
            (A_op j s0 lam B u (z ⟨u, huI⟩) - A_op j D.s₀ D.lam D.B u (z ⟨u, huI⟩))) =
        A_op j s0 lam B u (z ⟨u, huI⟩) + (D.s_e - s0) • f u
      have hz_pt : z ⟨u, huI⟩ = z₀ ⟨u, huI⟩ + R0CLM j hj H ⟨u, huI⟩ := rfl
      rw [hz_pt, map_add, map_add]; abel
    let z_s : ℝ → E_j j := fun σ => z (Set.projIcc (0 : ℝ) 1 zero_le_one ((σ - s0) / (D.s_e - s0)))
    have hint_s : ∀ s₁ ∈ Icc s0 D.s_e, ∀ s₂ ∈ Icc s0 D.s_e,
        IntervalIntegrable (fun σ => (if h : 0 < k * lam σ then graphOpPair hS j h (B σ) else 0) (z_s σ) + F σ) volume s₁ s₂ := by
      intro s₁ hs₁ s₂ hs₂
      have hκ_c : ContinuousOn (fun σ => k * lam σ) (Icc s0 D.s_e) := continuousOn_const.mul hB.1
      have hκ_pos : ∀ σ ∈ Icc s0 D.s_e, 0 < k * lam σ := fun σ hσ => by
        have h1 := (hbox_c _ (histTimeI_inv_mapsTo_Icc hs0_lt hσ)).1
        rw [histTimeI_right_inv hs0_lt] at h1
        exact mul_pos hk (lt_of_lt_of_le (half_pos (D.lamf_pos hS)) h1)
      have hA_c := continuousOn_graphOpPair_path hS j hκ_c hB.2.1 hκ_pos
      have hzs_c : ContinuousOn z_s (Icc s0 D.s_e) :=
        (z.continuous.comp (continuous_projIcc.comp ((continuous_id.sub continuous_const).div_const _))).continuousOn
      have ha : IntervalIntegrable (fun σ => (if h : 0 < k * lam σ then graphOpPair hS j h (B σ) else 0) (z_s σ)) volume s₁ s₂ :=
        ((hA_c.clm_apply hzs_c).mono (uIcc_subset_Icc hs₁ hs₂)).intervalIntegrable
      have hf : IntervalIntegrable F volume s₁ s₂ := by
        rw [intervalIntegrable_iff]
        have hFm := aestronglyMeasurable_comp_histTimeI_inv hs0_lt hfm
        have hFb : ∀ σ ∈ Icc s0 D.s_e, ‖F σ‖ ≤ max M 0 := fun σ hσ =>
          (hfb _ (histTimeI_inv_mapsTo_Icc hs0_lt hσ)).trans (le_max_left _ _)
        exact IntegrableOn.mono_set (memLp_one_iff_integrable.1 (memLp_one_Icc_of_bdd hFm hFb))
          (Ioc_subset_Icc_self.trans (uIcc_subset_Icc hs₁ hs₂))
      exact ha.add hf
    have hmild_s0 : ∀ s ∈ Icc s0 D.s_e,
        z_s s = z ⟨0, left_mem_Icc.2 zero_le_one⟩ +
          ∫ σ in s0..s, ((if h : 0 < k * lam σ then graphOpPair hS j h (B σ) else 0) (z_s σ) + F σ) := by
      intro s hs
      have hτ : (s - s0) / (D.s_e - s0) ∈ Icc (0 : ℝ) 1 := histTimeI_inv_mapsTo_Icc hs0_lt hs
      have hp : Set.projIcc (0 : ℝ) 1 zero_le_one ((s - s0) / (D.s_e - s0)) = ⟨(s - s0) / (D.s_e - s0), hτ⟩ :=
        Set.projIcc_of_mem zero_le_one hτ
      change z (Set.projIcc (0 : ℝ) 1 zero_le_one ((s - s0) / (D.s_e - s0))) = _
      rw [hp, hmild01 ⟨(s - s0) / (D.s_e - s0), hτ⟩]
      congr 1
      have h0' : histTimeI s0 D.s_e 0 = s0 := by unfold histTimeI; ring
      have h1' : histTimeI s0 D.s_e ((s - s0) / (D.s_e - s0)) = s := histTimeI_right_inv hs0_lt s
      have hcov := intervalIntegral_histTimeI s0 D.s_e 0 ((s - s0) / (D.s_e - s0))
        (fun σ => (if h : 0 < k * lam σ then graphOpPair hS j h (B σ) else 0) (z_s σ) + F σ)
      rw [h0', h1'] at hcov
      rw [← hcov]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [smul_add]; dsimp only [A_op, z_s, F]
      rw [histTimeI_left_inv hs0_lt]; rfl
    have hmild_s : ∀ s₁ ∈ Icc s0 D.s_e, ∀ s₂ ∈ Icc s0 D.s_e,
        IntervalIntegrable (fun σ => (if h : 0 < k * lam σ then graphOpPair hS j h (B σ) else 0) (z_s σ) + F σ) volume s₁ s₂ ∧
        z_s s₂ - z_s s₁ = ∫ σ in s₁..s₂,
          ((if h : 0 < k * lam σ then graphOpPair hS j h (B σ) else 0) (z_s σ) + F σ) := fun s₁ hs₁ s₂ hs₂ => by
      refine ⟨hint_s s₁ hs₁ s₂ hs₂, ?_⟩
      rw [hmild_s0 s₂ hs₂, hmild_s0 s₁ hs₁, add_sub_add_left_eq_sub]
      exact (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
        (hint_s s0 (left_mem_Icc.2 hs0_lt.le) s₁ hs₁) (hint_s s₁ hs₁ s₂ hs₂))).symm
    -- Common weighted integral estimates for 3b and 3c!
    set A_αβ : ℝ := if D.h ≤ S.sigma κ_f 0 then |α| + |β| else 0
    have hA_nn : 0 ≤ A_αβ := by dsimp [A_αβ]; split_ifs <;> positivity
    set IF_c : ℝ := ∫ σ in s0..D.s_e, ‖F σ‖ / D.wt σ
    have hIFc_nn : 0 ≤ IF_c := intervalIntegral.integral_nonneg hs0_lt.le fun σ _ => div_nonneg (norm_nonneg _) (D.wt_pos σ).le
    have hIF_D_le : (∫ u in (0 : ℝ)..1, ‖(D.s_e - s0) • f u‖ / D.wt (histTimeI D.s₀ D.s_e u)) ≤ 2 * IF_c := by
      have h0' : histTimeI s0 D.s_e 0 = s0 := by unfold histTimeI; ring
      have h1' : histTimeI s0 D.s_e 1 = D.s_e := by unfold histTimeI; ring
      have hIFc_eq : IF_c = ∫ u in (0 : ℝ)..1, ‖(D.s_e - s0) • f u‖ / D.wt (histTimeI s0 D.s_e u) := by
        dsimp only [IF_c]
        have hcov := intervalIntegral_histTimeI s0 D.s_e 0 1 (fun σ => ‖F σ‖ / D.wt σ)
        rw [h0', h1'] at hcov
        rw [← hcov]
        refine intervalIntegral.integral_congr fun u _ => ?_
        dsimp only [F]
        rw [smul_eq_mul, histTimeI_left_inv hs0_lt, norm_smul, Real.norm_eq_abs, abs_of_pos hLc_pos, mul_div_assoc]
      rw [hIFc_eq, ← intervalIntegral.integral_const_mul]
      have hint_D : IntervalIntegrable (fun u => ‖(D.s_e - s0) • f u‖ / D.wt (histTimeI D.s₀ D.s_e u)) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
        refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := |D.s_e - s0| * max M 0 / w_lo)).mono'
          (aestronglyMeasurable_norm_div_Icc hfm'
            (D.wt_continuous.comp (continuous_const.add (continuous_id.mul continuous_const))).continuousOn
            fun u _ => D.wt_pos _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (D.wt_pos _).le)]
        exact div_le_div₀ (by positivity) (hfb' u hu) hwlo_pos (hwlo_le_wt _)
      have hint_c : IntervalIntegrable (fun u => ‖(D.s_e - s0) • f u‖ / D.wt (histTimeI s0 D.s_e u)) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
        refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := |D.s_e - s0| * max M 0 / w_lo)).mono'
          (aestronglyMeasurable_norm_div_Icc hfm'
            (D.wt_continuous.comp (continuous_const.add (continuous_id.mul continuous_const))).continuousOn
            fun u _ => D.wt_pos _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (D.wt_pos _).le)]
        exact div_le_div₀ (by positivity) (hfb' u hu) hwlo_pos (hwlo_le_wt _)
      refine intervalIntegral.integral_mono_on zero_le_one hint_D (hint_c.const_mul 2) fun u hu => ?_
      have hrat := (wt_histTimeI_ratio hS D hs0_log2 hu).2
      have h1 : ‖(D.s_e - s0) • f u‖ / (2 * D.wt (histTimeI D.s₀ D.s_e u)) ≤
          ‖(D.s_e - s0) • f u‖ / D.wt (histTimeI s0 D.s_e u) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (D.wt_pos _) hrat
      have h2 : 2 * (‖(D.s_e - s0) • f u‖ / (2 * D.wt (histTimeI D.s₀ D.s_e u))) =
          ‖(D.s_e - s0) • f u‖ / D.wt (histTimeI D.s₀ D.s_e u) := by ring
      linarith
    have hz0_wt : ∀ τ : Icc (0 : ℝ) 1,
        ‖z₀ τ‖ / D.wt (histTimeI D.s₀ D.s_e τ.1) ≤ D.Q ^ C_ctr * (A_αβ + 2 * IF_c) := fun τ =>
      (hR0_wt_bd j hj _ α β _ hfm' hfb' τ).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hIF_D_le) (by positivity))
    have hz0_sup : ‖z₀‖ ≤ D.Q ^ C_ctr * (A_αβ + 2 * IF_c) := by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun τ => ?_
      have h1 := (div_le_iff₀ (D.wt_pos (histTimeI D.s₀ D.s_e τ.1))).1 (hz0_wt τ)
      have hwt1 := hwt_le1 _ (histTimeI_mapsTo_Icc hs0e_D.le τ.2).2
      exact h1.trans (mul_le_of_le_one_right (by positivity) hwt1)
    have hH_norm : ‖H‖ ≤ 2 * ε_D * D.Q ^ C_ctr * (A_αβ + 2 * IF_c) := by
      dsimp only [H]
      calc ‖neumannInv (B_op j hj s0 lam B) (ΔCLM j s0 lam B z₀)‖
          ≤ ‖neumannInv (B_op j hj s0 lam B)‖ * ‖ΔCLM j s0 lam B z₀‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 2 * (‖ΔCLM j s0 lam B‖ * ‖z₀‖) :=
            mul_le_mul (neumannInv_norm_le (hΔ_spec hB j hj).2.2) (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) two_pos.le
        _ ≤ 2 * (ε_D * (D.Q ^ C_ctr * (A_αβ + 2 * IF_c))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hΔ_spec hB j hj).2.1 hz0_sup (norm_nonneg _) hεD_pos.le) two_pos.le
        _ = 2 * ε_D * D.Q ^ C_ctr * (A_αβ + 2 * IF_c) := by ring
    have hR0H_wt : ∀ τ : Icc (0 : ℝ) 1,
        ‖R0CLM j hj H τ‖ / D.wt (histTimeI D.s₀ D.s_e τ.1) ≤ D.Q ^ (-2 : ℝ) * (A_αβ + 2 * IF_c) := fun τ => by
      have h1 := hR0_wt_bd j hj (extC01 j H) 0 0 ‖H‖ (hext_meas j H).1 (hext_meas j H).2 τ
      rw [← hR0CLM_apply j hj H] at h1
      simp only [abs_zero, add_zero, ite_self, zero_add] at h1
      have hint_H : (∫ u in (0 : ℝ)..1, ‖extC01 j H u‖ / D.wt (histTimeI D.s₀ D.s_e u)) ≤ ‖H‖ / w_lo := by
        have hcont : ContinuousOn (fun u => ‖extC01 j H u‖ / D.wt (histTimeI D.s₀ D.s_e u)) (Icc (0 : ℝ) 1) :=
          ((H.continuous.comp continuous_projIcc).norm.continuousOn).div
            (D.wt_continuous.comp (continuous_const.add (continuous_id.mul continuous_const))).continuousOn
            fun u _ => (D.wt_pos _).ne'
        have hm_int := intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable_of_Icc zero_le_one)
          (intervalIntegrable_const (μ := volume) (c := ‖H‖ / w_lo))
          fun u _ => div_le_div₀ (norm_nonneg H) (ContinuousMap.norm_coe_le_norm H _) hwlo_pos (hwlo_le_wt _)
        simpa [intervalIntegral.integral_const] using hm_int
      calc ‖R0CLM j hj H τ‖ / D.wt (histTimeI D.s₀ D.s_e τ.1)
          ≤ D.Q ^ C_ctr * (‖H‖ / w_lo) := h1.trans (mul_le_mul_of_nonneg_left hint_H (by positivity))
        _ ≤ D.Q ^ C_ctr * ((2 * ε_D * D.Q ^ C_ctr * (A_αβ + 2 * IF_c)) / w_lo) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hH_norm hwlo_pos.le) (by positivity)
        _ = (2 * ε_D * ((D.Q ^ C_ctr * D.Q ^ C_ctr) / w_lo)) * (A_αβ + 2 * IF_c) := by ring
        _ = (2 * ε_D * (D.Q ^ (2 * C_ctr) / w_lo)) * (A_αβ + 2 * IF_c) := by
            rw [← rpow_add hQpos, show C_ctr + C_ctr = 2 * C_ctr by ring]
        _ ≤ D.Q ^ (-2 : ℝ) * (A_αβ + 2 * IF_c) := mul_le_mul_of_nonneg_right hpert_small (by positivity)
    refine ⟨hmild_s, ?_, ?_⟩
    · -- 3b. Weighted `H1D j` bound on `[0, 1]`
      intro τ
      have hrat := (wt_histTimeI_ratio hS D hs0_log2 τ.2).1
      have hwt_div : ‖z τ‖ / D.wt (histTimeI s0 D.s_e τ.1) ≤ 2 * (‖z τ‖ / D.wt (histTimeI D.s₀ D.s_e τ.1)) := by
        have h1 : ‖z τ‖ / D.wt (histTimeI s0 D.s_e τ.1) ≤ ‖z τ‖ / ((1 / 2 : ℝ) * D.wt (histTimeI D.s₀ D.s_e τ.1)) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos (by norm_num) (D.wt_pos _)) hrat
        have h2 : ‖z τ‖ / ((1 / 2 : ℝ) * D.wt (histTimeI D.s₀ D.s_e τ.1)) =
            2 * (‖z τ‖ / D.wt (histTimeI D.s₀ D.s_e τ.1)) := by ring
        exact h1.trans_eq h2
      have hQneg_le : D.Q ^ (-2 : ℝ) ≤ D.Q ^ C_ctr := rpow_le_rpow_of_exponent_le hQ1 (by linarith)
      have h8Q : 8 * D.Q ^ C_ctr ≤ D.Q ^ C_neu := by
        have h8 : (8 : ℝ) ≤ D.Q ^ (4 : ℝ) := by
          have : (8 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
          calc (8 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := this
            _ ≤ D.Q ^ (4 : ℕ) := pow_le_pow_left₀ two_pos.le hQ_ge2 4
            _ = D.Q ^ (4 : ℝ) := by rw [show (4 : ℝ) = (4 : ℕ) by norm_num, rpow_natCast]
        calc 8 * D.Q ^ C_ctr ≤ D.Q ^ (4 : ℝ) * D.Q ^ C_ctr := mul_le_mul_of_nonneg_right h8 (by positivity)
          _ = D.Q ^ C_neu := by rw [← rpow_add hQpos]; dsimp [C_neu]; congr 1; ring
      have htri : ‖z τ‖ / D.wt (histTimeI D.s₀ D.s_e τ.1) ≤
          ‖z₀ τ‖ / D.wt (histTimeI D.s₀ D.s_e τ.1) + ‖R0CLM j hj H τ‖ / D.wt (histTimeI D.s₀ D.s_e τ.1) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (norm_add_le _ _) (D.wt_pos _).le
      calc ‖z τ‖ / D.wt (histTimeI s0 D.s_e τ.1)
          ≤ 2 * (‖z₀ τ‖ / D.wt (histTimeI D.s₀ D.s_e τ.1) + ‖R0CLM j hj H τ‖ / D.wt (histTimeI D.s₀ D.s_e τ.1)) :=
            hwt_div.trans (mul_le_mul_of_nonneg_left htri two_pos.le)
        _ ≤ 2 * (D.Q ^ C_ctr * (A_αβ + 2 * IF_c) + D.Q ^ (-2 : ℝ) * (A_αβ + 2 * IF_c)) :=
            mul_le_mul_of_nonneg_left (add_le_add (hz0_wt τ) (hR0H_wt τ)) two_pos.le
        _ ≤ 2 * (2 * D.Q ^ C_ctr * (2 * (A_αβ + IF_c))) := by
            have h1 : D.Q ^ C_ctr + D.Q ^ (-2 : ℝ) ≤ 2 * D.Q ^ C_ctr := by linarith
            have h2 : A_αβ + 2 * IF_c ≤ 2 * (A_αβ + IF_c) := by linarith
            have h3 : (D.Q ^ C_ctr + D.Q ^ (-2 : ℝ)) * (A_αβ + 2 * IF_c) ≤
                (2 * D.Q ^ C_ctr) * (2 * (A_αβ + IF_c)) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
            linarith
        _ = (8 * D.Q ^ C_ctr) * (A_αβ + IF_c) := by ring
        _ ≤ D.Q ^ C_neu * (A_αβ + IF_c) := mul_le_mul_of_nonneg_right h8Q (by positivity)
    · -- 3c. Exact frozen projection & sharp supercritical alignment at `τ = 1`
      intro hsup
      have h0_proj := hR0_proj j hj (extC01 j H) 0 0 ‖H‖ (hext_meas j H).1 (hext_meas j H).2 hsup
      have hz0_proj := hR0_proj j hj (fun u => (D.s_e - s0) • f u) α β _ hfm' hfb' hsup
      have hp_R0H_2 : frozenGrowCoord hS κ_f (toPair2CLM hS j (R0CLM j hj H ⟨1, right_mem_Icc.2 zero_le_one⟩)) = 0 := by
        rw [hR0CLM_apply j hj H]; exact h0_proj.1
      have hp_R0H_1 : -frozenGrowCoord hS κ_f (toPair1CLM hS j (R0CLM j hj H ⟨1, right_mem_Icc.2 zero_le_one⟩)) = 0 := by
        rw [hR0CLM_apply j hj H]; exact h0_proj.2.1
      refine ⟨?_, ?_, ?_⟩
      · change frozenGrowCoord hS κ_f (toPair2CLM hS j (z₀ ⟨1, right_mem_Icc.2 zero_le_one⟩ + R0CLM j hj H ⟨1, right_mem_Icc.2 zero_le_one⟩)) = α
        rw [map_add, map_add, hp_R0H_2, add_zero]
        exact hz0_proj.1
      · change -frozenGrowCoord hS κ_f (toPair1CLM hS j (z₀ ⟨1, right_mem_Icc.2 zero_le_one⟩ + R0CLM j hj H ⟨1, right_mem_Icc.2 zero_le_one⟩)) = β
        rw [map_add, map_add, neg_add, hp_R0H_1, add_zero]
        exact hz0_proj.2.1
      · intro Wre Wim hMre hMim hev_re hodd_re hev_im hodd_im
        have hal0 := hz0_proj.2.2 Wre Wim hMre hMim hev_re hodd_re hev_im hodd_im
        have hR0H_1 := hR0H_wt ⟨1, right_mem_Icc.2 zero_le_one⟩
        have hsD1 : histTimeI D.s₀ D.s_e 1 = D.s_e := by unfold histTimeI; ring
        rw [hsD1, D.wt_se, div_one] at hR0H_1
        have hA_eq : A_αβ = |α| + |β| := by dsimp only [A_αβ]; rw [ite_eq_left hsup]
        rw [hA_eq] at hR0H_1
        have hsplit : z ⟨1, right_mem_Icc.2 zero_le_one⟩ - (α • Wre - β • Wim, -(β • Wre + α • Wim)) =
            (z₀ ⟨1, right_mem_Icc.2 zero_le_one⟩ - (α • Wre - β • Wim, -(β • Wre + α • Wim))) +
              R0CLM j hj H ⟨1, right_mem_Icc.2 zero_le_one⟩ := by
          change (z₀ ⟨1, _⟩ + R0CLM j hj H ⟨1, _⟩) - _ = _; abel
        rw [hsplit]
        have hz0_al : ‖z₀ ⟨1, right_mem_Icc.2 zero_le_one⟩ - (α • Wre - β • Wim, -(β • Wre + α • Wim))‖ ≤
            D.Q ^ C_ctr * (2 * IF_c) + (D.L ^ C_ctr / D.Q) * (|α| + |β|) :=
          hal0.trans (add_le_add (mul_le_mul_of_nonneg_left hIF_D_le (by positivity)) le_rfl)
        have hQneg_1 : D.Q ^ (-2 : ℝ) ≤ 1 / D.Q := by
          rw [one_div, ← rpow_neg_one]; exact rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
        have hQneg_L : D.Q ^ (-2 : ℝ) ≤ D.L ^ C_ctr / D.Q :=
          hQneg_1.trans (div_le_div_of_nonneg_right (one_le_rpow hL1 hCctr_pos.le) hQpos.le)
        have h4Q : 4 * D.Q ^ C_ctr ≤ D.Q ^ C_neu := by
          have h4 : (4 : ℝ) ≤ D.Q ^ (4 : ℝ) := by
            calc (4 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
              _ ≤ D.Q ^ (4 : ℕ) := pow_le_pow_left₀ two_pos.le hQ_ge2 4
              _ = D.Q ^ (4 : ℝ) := by rw [show (4 : ℝ) = (4 : ℕ) by norm_num, rpow_natCast]
          calc 4 * D.Q ^ C_ctr ≤ D.Q ^ (4 : ℝ) * D.Q ^ C_ctr := mul_le_mul_of_nonneg_right h4 (by positivity)
            _ = D.Q ^ C_neu := by rw [← rpow_add hQpos]; dsimp [C_neu]; congr 1; ring
        have h2L : 2 * D.L ^ C_ctr ≤ D.L ^ C_neu := by
          have h2 : (2 : ℝ) ≤ D.L ^ (4 : ℝ) := by
            calc (2 : ℝ) ≤ D.L := by linarith only [hL_ge4]
              _ = D.L ^ (1 : ℝ) := (rpow_one D.L).symm
              _ ≤ D.L ^ (4 : ℝ) := rpow_le_rpow_of_exponent_le hL1 (by norm_num)
          calc 2 * D.L ^ C_ctr ≤ D.L ^ (4 : ℝ) * D.L ^ C_ctr := mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = D.L ^ C_neu := by rw [← rpow_add hLpos]; dsimp [C_neu]; congr 1; ring
        have hQneg_Q : D.Q ^ (-2 : ℝ) ≤ D.Q ^ C_ctr := rpow_le_rpow_of_exponent_le hQ1 (by linarith)
        calc ‖(z₀ ⟨1, right_mem_Icc.2 zero_le_one⟩ - (α • Wre - β • Wim, -(β • Wre + α • Wim))) +
                R0CLM j hj H ⟨1, right_mem_Icc.2 zero_le_one⟩‖
            ≤ (D.Q ^ C_ctr * (2 * IF_c) + (D.L ^ C_ctr / D.Q) * (|α| + |β|)) +
                D.Q ^ (-2 : ℝ) * ((|α| + |β|) + 2 * IF_c) :=
              (norm_add_le _ _).trans (add_le_add hz0_al hR0H_1)
          _ = (2 * (D.Q ^ C_ctr + D.Q ^ (-2 : ℝ))) * IF_c +
                (D.L ^ C_ctr / D.Q + D.Q ^ (-2 : ℝ)) * (|α| + |β|) := by ring
          _ ≤ (4 * D.Q ^ C_ctr) * IF_c + (2 * (D.L ^ C_ctr / D.Q)) * (|α| + |β|) :=
              add_le_add (mul_le_mul_of_nonneg_right (by linarith) hIFc_nn)
                (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          _ ≤ D.Q ^ C_neu * IF_c + (D.L ^ C_neu / D.Q) * (|α| + |β|) := by
              refine add_le_add (mul_le_mul_of_nonneg_right h4Q hIFc_nn) ?_
              rw [show 2 * (D.L ^ C_ctr / D.Q) = (2 * D.L ^ C_ctr) / D.Q by ring]
              exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2L hQpos.le) (by positivity)
  · -- 4. Quantitative continuity in `(s0, lam, B, f, α, β)` in `C(Icc 0 1, E_j j)`!
    exact neumann_pert_cont (s_e := D.s_e) (R_bd := D.Q ^ C_ctr / w_lo) (L_max := 2 * D.Q ^ (2 : ℕ) + 1)
      (M_lip := M_lip) (ε_D := ε_D) (by positivity) (by linarith [sq_nonneg D.Q]) hMlip_nn hεD_pos
      InBall R₀ R0CLM ΔCLM
      (fun hB => ⟨(hInBall_box hB).1, by linarith [(hInBall_box hB).2.1]⟩)
      hR0_lin hR0_sup_bd hR0CLM_norm
      (fun hB j hj => ⟨(hΔ_spec hB j hj).2.1, (hΔ_spec hB j hj).2.2⟩)
      hΔ_diff

end SQG.PassageAux
