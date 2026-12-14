/-
Periodic rotated far-field kernel `perRotFarKernel` and exact convolution representation for
both `velOf f - Kd ϱ d f` (`Vfirst_ok`) and `lv.farXY ϱ F t dd f` (`V1_ok`, `V0o_ok`).

Key algebraic identity: for `O = !![c, -s; s, c] ∈ SO(2)` (`c² + s² = 1`) and `δ > 0`,
`Oᵗ (euclidKernel y) = (δ²)⁻¹ • euclidKernel (δ⁻¹ • Oᵗ y)`. Hence on the open square
`(-3π/2, 3π/2)² ⊃ cell` (whenever `δ * dd < 1/8`):
  `perRotFarKernel ϱ c s δ dd y = (δ²)⁻¹ • euclidFar ϱ dd (δ⁻¹ • Oᵗ y) + Oᵗ (kernelTail y)`.
This is globally `C^∞`, `Periodic2`, odd, yields `farXY ϱ F t dd f p = ∫_{cell} f y • perRotFarKernel ... (δ O p - y)`,
gives the exact `C_ϱ(1 + |log(δ dd)|)` (`n = 0`) and `C_ϱ^{n+1} (n!)² dd^{-n}` (`n ≥ 1`) bounds
of `sqg.tex` lines 887–889, and gives joint continuity in `(c, s, δ, f)` on compact squares.
-/
import Sqg.Choice.Kernel
import Sqg.Choice.ChartInt
import Sqg.Choice.NearStep
import Sqg.Choice.Telescope
import Sqg.Torus.ParamIntegral

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace SQG

namespace ChoiceAux

open FarKernelAux KernelAux PeriodizeAux _root_.SQG.Repr

/-! ### 1. Rotation matrix `rotMat c s` and scaling of `euclidKernel` / `nearKernel` -/

/-- The `2 × 2` rotation matrix `!![c, -s; s, c]`. -/
def rotMat (c s : ℝ) : Mat2 := !![c, -s; s, c]

/-- Linear map `v ↦ mulP A v`. -/
def mulPCLM (A : Mat2) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  { toFun := mulP A
    map_add' := fun u v => by ext <;> simp [mulP] <;> ring
    map_smul' := fun r v => by ext <;> simp [mulP] <;> ring
    cont := by
      unfold mulP
      exact ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).prodMk
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)) }

lemma mulPCLM_apply (A : Mat2) (v : ℝ × ℝ) : mulPCLM A v = mulP A v := rfl

lemma continuous_mulPCLM : Continuous (fun A : Mat2 => mulPCLM A) := by
  rw [continuous_iff_continuousAt]
  intro A
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hentry : Continuous (fun B : Mat2 =>
      |B 0 0 - A 0 0| + |B 0 1 - A 0 1| + |B 1 0 - A 1 0| + |B 1 1 - A 1 1|) := by
    have h00 : Continuous (fun B : Mat2 => B 0 0) := by fun_prop
    have h01 : Continuous (fun B : Mat2 => B 0 1) := by fun_prop
    have h10 : Continuous (fun B : Mat2 => B 1 0) := by fun_prop
    have h11 : Continuous (fun B : Mat2 => B 1 1) := by fun_prop
    fun_prop
  have h0 : ∀ᶠ B in 𝓝 A,
      |B 0 0 - A 0 0| + |B 0 1 - A 0 1| + |B 1 0 - A 1 0| + |B 1 1 - A 1 1| < ε := by
    have hlim := (hentry.continuousAt (x := A)).tendsto
    have hA : |A 0 0 - A 0 0| + |A 0 1 - A 0 1| + |A 1 0 - A 1 0| + |A 1 1 - A 1 1| = 0 := by simp
    rw [hA] at hlim
    exact hlim (Iio_mem_nhds hε)
  filter_upwards [h0] with B hsum'
  rw [dist_eq_norm]
  have hle : ‖mulPCLM B - mulPCLM A‖ ≤
      |B 0 0 - A 0 0| + |B 0 1 - A 0 1| + |B 1 0 - A 1 0| + |B 1 1 - A 1 1| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    change ‖mulP B v - mulP A v‖ ≤ _
    rw [Prod.norm_def, max_le_iff]
    have hv1 : |v.1| ≤ ‖v‖ := norm_fst_le v
    have hv2 : |v.2| ≤ ‖v‖ := norm_snd_le v
    constructor
    · show |(B 0 0 * v.1 + B 0 1 * v.2) - (A 0 0 * v.1 + A 0 1 * v.2)| ≤ _
      have heq : (B 0 0 * v.1 + B 0 1 * v.2) - (A 0 0 * v.1 + A 0 1 * v.2) =
          (B 0 0 - A 0 0) * v.1 + (B 0 1 - A 0 1) * v.2 := by ring
      rw [heq]
      calc |(B 0 0 - A 0 0) * v.1 + (B 0 1 - A 0 1) * v.2|
          ≤ |B 0 0 - A 0 0| * |v.1| + |B 0 1 - A 0 1| * |v.2| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ |B 0 0 - A 0 0| * ‖v‖ + |B 0 1 - A 0 1| * ‖v‖ :=
            add_le_add (mul_le_mul_of_nonneg_left hv1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hv2 (abs_nonneg _))
        _ ≤ (|B 0 0 - A 0 0| + |B 0 1 - A 0 1| + |B 1 0 - A 1 0| + |B 1 1 - A 1 1|) * ‖v‖ := by
            nlinarith [abs_nonneg (B 1 0 - A 1 0), abs_nonneg (B 1 1 - A 1 1), norm_nonneg v]
    · show |(B 1 0 * v.1 + B 1 1 * v.2) - (A 1 0 * v.1 + A 1 1 * v.2)| ≤ _
      have heq : (B 1 0 * v.1 + B 1 1 * v.2) - (A 1 0 * v.1 + A 1 1 * v.2) =
          (B 1 0 - A 1 0) * v.1 + (B 1 1 - A 1 1) * v.2 := by ring
      rw [heq]
      calc |(B 1 0 - A 1 0) * v.1 + (B 1 1 - A 1 1) * v.2|
          ≤ |B 1 0 - A 1 0| * |v.1| + |B 1 1 - A 1 1| * |v.2| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ |B 1 0 - A 1 0| * ‖v‖ + |B 1 1 - A 1 1| * ‖v‖ :=
            add_le_add (mul_le_mul_of_nonneg_left hv1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hv2 (abs_nonneg _))
        _ ≤ (|B 0 0 - A 0 0| + |B 0 1 - A 0 1| + |B 1 0 - A 1 0| + |B 1 1 - A 1 1|) * ‖v‖ := by
            nlinarith [abs_nonneg (B 0 0 - A 0 0), abs_nonneg (B 0 1 - A 0 1), norm_nonneg v]
  exact hle.trans_lt hsum'

lemma continuous_rotMat : Continuous (fun p : ℝ × ℝ => rotMat p.1 p.2) := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [rotMat] <;> fun_prop

lemma rotMat_transpose (c s : ℝ) : (rotMat c s).transpose = rotMat c (-s) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat]

lemma frame_O_eq_rotMat (F : ℝ → Mat2) (t : ℝ) :
    Frame.O F t = rotMat (Frame.e F t 0) (Frame.e F t 1) := rfl

lemma mulP_rotMat_transpose_mulP {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (v : ℝ × ℝ) :
    mulP (rotMat c s).transpose (mulP (rotMat c s) v) = v := by
  ext
  · simp [mulP, rotMat]; linear_combination v.1 * hcs
  · simp [mulP, rotMat]; linear_combination v.2 * hcs

lemma mulP_rotMat_mulP_transpose {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (v : ℝ × ℝ) :
    mulP (rotMat c s) (mulP (rotMat c s).transpose v) = v := by
  ext
  · simp [mulP, rotMat]; linear_combination v.1 * hcs
  · simp [mulP, rotMat]; linear_combination v.2 * hcs

lemma elen_mulP_rotMat {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (v : ℝ × ℝ) :
    elen (mulP (rotMat c s) v) = elen v := by
  unfold elen mulP rotMat
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  congr 1; linear_combination (v.1 ^ 2 + v.2 ^ 2) * hcs

lemma elen_mulP_rotMat_transpose {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (v : ℝ × ℝ) :
    elen (mulP (rotMat c s).transpose v) = elen v := by
  rw [rotMat_transpose]
  exact elen_mulP_rotMat (by linarith [neg_sq s]) v

lemma norm_mulPCLM_rotMat_le {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ‖mulPCLM (rotMat c s)‖ ≤ 2 := by
  have hc1 : |c| ≤ 1 := by rw [← Real.sqrt_sq (abs_nonneg c), sq_abs]; exact (Real.sqrt_le_sqrt (by nlinarith)).trans_eq Real.sqrt_one
  have hs1 : |s| ≤ 1 := by rw [← Real.sqrt_sq (abs_nonneg s), sq_abs]; exact (Real.sqrt_le_sqrt (by nlinarith)).trans_eq Real.sqrt_one
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  change ‖mulP (rotMat c s) v‖ ≤ 2 * ‖v‖
  rw [Prod.norm_def, max_le_iff]
  have hv1 : |v.1| ≤ ‖v‖ := norm_fst_le v
  have hv2 : |v.2| ≤ ‖v‖ := norm_snd_le v
  constructor
  · show |c * v.1 + -s * v.2| ≤ 2 * ‖v‖
    calc |c * v.1 + -s * v.2| ≤ |c * v.1| + |-s * v.2| := abs_add_le _ _
      _ = |c| * |v.1| + |s| * |v.2| := by rw [abs_mul, abs_mul, abs_neg]
      _ ≤ 1 * ‖v‖ + 1 * ‖v‖ := add_le_add (mul_le_mul hc1 hv1 (abs_nonneg _) zero_le_one)
          (mul_le_mul hs1 hv2 (abs_nonneg _) zero_le_one)
      _ = 2 * ‖v‖ := by ring
  · show |s * v.1 + c * v.2| ≤ 2 * ‖v‖
    calc |s * v.1 + c * v.2| ≤ |s * v.1| + |c * v.2| := abs_add_le _ _
      _ = |s| * |v.1| + |c| * |v.2| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * ‖v‖ + 1 * ‖v‖ := add_le_add (mul_le_mul hs1 hv1 (abs_nonneg _) zero_le_one)
          (mul_le_mul hc1 hv2 (abs_nonneg _) zero_le_one)
      _ = 2 * ‖v‖ := by ring

lemma norm_mulPCLM_rotMat_transpose_le {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ‖mulPCLM (rotMat c s).transpose‖ ≤ 2 := by
  rw [rotMat_transpose]; exact norm_mulPCLM_rotMat_le (by linarith [neg_sq s])

lemma det_mulPCLM_rotMat {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    LinearMap.det (mulPCLM (rotMat c s)).toLinearMap = 1 := by
  let hb : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
    (Pi.basisFun ℝ (Fin 2)).map (LinearEquiv.finTwoArrow ℝ ℝ)
  rw [← LinearMap.det_toMatrix hb]
  have hmat : LinearMap.toMatrix hb hb (mulPCLM (rotMat c s)).toLinearMap = rotMat c s := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hb, LinearMap.toMatrix_apply, LinearEquiv.finTwoArrow, mulPCLM, mulP, rotMat]
  rw [hmat, Matrix.det_fin_two]
  simp only [rotMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linarith

lemma measurePreserving_mulP_rotMat {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    MeasurePreserving (mulP (rotMat c s)) volume volume := by
  have hmp := Measure.addHaar_preimage_linearMap volume (f := (mulPCLM (rotMat c s)).toLinearMap)
    (by rw [det_mulPCLM_rotMat hcs]; norm_num)
  refine ⟨(mulPCLM (rotMat c s)).continuous.measurable, ?_⟩
  ext t ht
  change (Measure.map (mulPCLM (rotMat c s)) volume) t = volume t
  rw [Measure.map_apply (mulPCLM (rotMat c s)).continuous.measurable ht]
  have h1 := hmp t
  rw [det_mulPCLM_rotMat hcs, inv_one, abs_one, ENNReal.ofReal_one, one_mul] at h1
  exact h1

lemma mulP_rotMat_transpose_euclidKernel {c s δ : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hδ : 0 < δ)
    (y : ℝ × ℝ) :
    mulP (rotMat c s).transpose (euclidKernel y) =
      (δ ^ 2)⁻¹ • euclidKernel (δ⁻¹ • mulP (rotMat c s).transpose y) := by
  have helen : elen (δ⁻¹ • mulP (rotMat c s).transpose y) = δ⁻¹ * elen y := by
    rw [← elen_mulP_rotMat_transpose hcs y]
    unfold elen
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have : (δ⁻¹ * (mulP (rotMat c s).transpose y).1) ^ 2 +
        (δ⁻¹ * (mulP (rotMat c s).transpose y).2) ^ 2 =
        (δ⁻¹) ^ 2 * ((mulP (rotMat c s).transpose y).1 ^ 2 + (mulP (rotMat c s).transpose y).2 ^ 2) := by
      ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_nonneg.2 hδ.le)]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [euclidKernel, mulP, elen]
  have hy_pos : 0 < elen y := SQG.elen_pos hy
  ext
  · simp only [euclidKernel, helen]
    simp only [mulP, rotMat, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp [hδ.ne', hy_pos.ne', pi_pos.ne']
    ring
  · simp only [euclidKernel, helen]
    simp only [mulP, rotMat, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp [hδ.ne', hy_pos.ne', pi_pos.ne']
    ring

lemma nearKernel_scale (ϱ : GevreyBump) {dd δ : ℝ} (hdd : 0 < dd) (hδ : 0 < δ) (w : ℝ × ℝ) :
    nearKernel ϱ (δ * dd) w = (δ ^ 2)⁻¹ • nearKernel ϱ dd (δ⁻¹ • w) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [nearKernel_zero ϱ (mul_pos hδ hdd), nearKernel_zero ϱ hdd]
  have hw' : δ⁻¹ • w ≠ 0 := smul_ne_zero (inv_ne_zero hδ.ne') hw
  have h1 : Gcut ϱ (δ * dd) = fun z => δ⁻¹ * Gcut ϱ dd (δ⁻¹ • z) := by
    funext z
    have hs := Gcut_scale ϱ (d := δ * dd) hδ (δ⁻¹ • z)
    rw [smul_inv_smul₀ hδ.ne', mul_div_cancel_left₀ dd hδ.ne'] at hs
    exact hs
  have hS : HasFDerivAt (fun z : ℝ × ℝ => δ⁻¹ • z) (δ⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) w :=
    (hasFDerivAt_id w).const_smul δ⁻¹
  have hG_diff : DifferentiableAt ℝ (Gcut ϱ dd) (δ⁻¹ • w) :=
    ((Gcut_contDiffOn_compl_zero ϱ (d := dd)).differentiableOn (by simp) _ hw').differentiableAt
      (isOpen_compl_singleton.mem_nhds hw')
  have hfd : fderiv ℝ (Gcut ϱ (δ * dd)) w =
      δ⁻¹ • ((fderiv ℝ (Gcut ϱ dd) (δ⁻¹ • w)).comp (δ⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ))) := by
    rw [h1]
    have hcomp := (hG_diff.hasFDerivAt.comp w hS).const_mul δ⁻¹
    exact hcomp.fderiv
  unfold nearKernel
  rw [hfd]
  ext <;> simp [smul_eq_mul, pow_two] <;> ring

/-! ### 2. Periodic rotated far kernel `perRotFarKernel` -/

/-- The periodic rotated far kernel `Oᵗ k(y) - δ⁻² k_dd(δ⁻¹ Oᵗ wrap(y))`. -/
def perRotFarKernel (ϱ : GevreyBump) (c s δ dd : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  mulP (rotMat c s).transpose (velKernel y) -
    (δ ^ 2)⁻¹ • nearKernel ϱ dd (δ⁻¹ • mulP (rotMat c s).transpose (wrap y.1, wrap y.2))

lemma perRotFarKernel_periodic (ϱ : GevreyBump) (c s δ dd : ℝ) :
    Periodic2 (perRotFarKernel ϱ c s δ dd) := by
  intro a b
  constructor
  · simp only [perRotFarKernel, PeriodizeAux.wrap_add_two_pi, (velKernel_periodic a b).1]
  · simp only [perRotFarKernel, PeriodizeAux.wrap_add_two_pi, (velKernel_periodic a b).2]

private lemma perRotFarKernel_sub_int_mul (ϱ : GevreyBump) (c s δ dd : ℝ) (k1 k2 : ℤ) (w : ℝ × ℝ) :
    perRotFarKernel ϱ c s δ dd w =
      perRotFarKernel ϱ c s δ dd (w - (2 * π * (k1 : ℝ), 2 * π * (k2 : ℝ))) := by
  rcases w with ⟨a, b⟩
  have hp := perRotFarKernel_periodic ϱ c s δ dd
  have h1 : Function.Periodic (fun x => perRotFarKernel ϱ c s δ dd (x, b - 2 * π * (k2 : ℝ))) (2 * π) :=
    fun x => (hp x (b - 2 * π * (k2 : ℝ))).1
  have h2 : Function.Periodic (fun y => perRotFarKernel ϱ c s δ dd (a, y)) (2 * π) :=
    fun y => (hp a y).2
  have e1 := h1.int_mul k1 (a - 2 * π * (k1 : ℝ))
  have e2 := h2.int_mul k2 (b - 2 * π * (k2 : ℝ))
  have hr1 : a - 2 * π * (k1 : ℝ) + (k1 : ℝ) * (2 * π) = a := by ring
  have hr2 : b - 2 * π * (k2 : ℝ) + (k2 : ℝ) * (2 * π) = b := by ring
  rw [hr1] at e1
  rw [hr2] at e2
  change perRotFarKernel ϱ c s δ dd (a, b) =
    perRotFarKernel ϱ c s δ dd (a - 2 * π * (k1 : ℝ), b - 2 * π * (k2 : ℝ))
  exact e2.trans e1

lemma perRotFarKernel_eq_on_bigSquare (ϱ : GevreyBump) {c s δ dd : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (hδ : 0 < δ) (hdd : 0 < dd) (hsmall : δ * dd < 1 / 8)
    {y : ℝ × ℝ} (hy1 : |y.1| < 3 * π / 2) (hy2 : |y.2| < 3 * π / 2) :
    perRotFarKernel ϱ c s δ dd y =
      (δ ^ 2)⁻¹ • euclidFar ϱ dd (δ⁻¹ • mulP (rotMat c s).transpose y) +
        mulP (rotMat c s).transpose (kernelTail y) := by
  have hvk : velKernel y = euclidKernel y + kernelTail y := congr_fun velKernel_eq_add y
  have hlin : mulP (rotMat c s).transpose (euclidKernel y + kernelTail y) =
      mulP (rotMat c s).transpose (euclidKernel y) + mulP (rotMat c s).transpose (kernelTail y) :=
    (mulPCLM (rotMat c s).transpose).map_add _ _
  have hnear_eq : nearKernel ϱ dd (δ⁻¹ • mulP (rotMat c s).transpose (wrap y.1, wrap y.2)) =
      nearKernel ϱ dd (δ⁻¹ • mulP (rotMat c s).transpose y) := by
    by_cases hpi : |y.1| < π ∧ |y.2| < π
    · rw [SQG.wrap_eq_self hpi.1, SQG.wrap_eq_self hpi.2]
    · have hge_y : π / 2 ≤ elen y := by
        have h1 : π ≤ |y.1| ∨ π ≤ |y.2| := by
          by_contra hc; push Not at hc; exact hpi hc
        rcases h1 with h | h
        · exact (by linarith [pi_pos] : π / 2 ≤ |y.1|).trans ((norm_fst_le y).trans (norm_le_elen y))
        · exact (by linarith [pi_pos] : π / 2 ≤ |y.2|).trans ((norm_snd_le y).trans (norm_le_elen y))
      have hge_w : π / 2 ≤ elen (wrap y.1, wrap y.2) := by
        have h1 : π ≤ |y.1| ∨ π ≤ |y.2| := by
          by_contra hc; push Not at hc; exact hpi hc
        have hwrap_ge : ∀ t : ℝ, π ≤ |t| → |t| < 3 * π / 2 → π / 2 ≤ |wrap t| := by
          intro t ht1 ht2
          unfold wrap
          set k : ℤ := round (t / (2 * π))
          by_cases hk0 : k = 0
          · rw [hk0]; simp; linarith [pi_pos]
          · by_cases hk1 : k = 1
            · rw [hk1]; norm_num
              rcases le_or_gt 0 t with hnn | hneg
              · rw [abs_of_nonneg hnn] at ht1 ht2
                rw [abs_of_nonpos (by linarith [pi_pos])]; linarith
              · rw [abs_of_neg hneg] at ht1 ht2
                rw [abs_of_nonpos (by linarith [pi_pos])]; linarith
            · by_cases hkm1 : k = -1
              · rw [hkm1]; norm_num
                rcases le_or_gt 0 t with hnn | hneg
                · rw [abs_of_nonneg hnn] at ht1 ht2
                  rw [abs_of_nonneg (by linarith [pi_pos])]; linarith
                · rw [abs_of_neg hneg] at ht1 ht2
                  rw [abs_of_nonneg (by linarith [pi_pos])]; linarith
              · have hk2 : (2 : ℝ) ≤ |(k : ℝ)| := by
                  have hki : (2 : ℤ) ≤ |k| := by
                    rcases le_or_gt 0 k with hnn | hneg
                    · rw [abs_of_nonneg hnn]; omega
                    · rw [abs_of_neg hneg]; omega
                  exact_mod_cast hki
                have h2pik : 4 * π ≤ |2 * π * (k : ℝ)| := by
                  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
                  nlinarith [pi_pos]
                have htri := abs_sub_abs_le_abs_sub (2 * π * (k : ℝ)) t
                rw [abs_sub_comm] at htri
                linarith [le_abs_self (|2 * π * (k : ℝ)| - |t|)]
        rcases h1 with h | h
        · exact (hwrap_ge y.1 h hy1).trans
            ((norm_fst_le (wrap y.1, wrap y.2)).trans (norm_le_elen _))
        · exact (hwrap_ge y.2 h hy2).trans
            ((norm_snd_le (wrap y.1, wrap y.2)).trans (norm_le_elen _))
      have hout : ∀ u : ℝ × ℝ, π / 2 ≤ elen u →
          δ⁻¹ • mulP (rotMat c s).transpose u ∉ sqr dd := by
        intro u hu hmem
        have hel : elen (δ⁻¹ • mulP (rotMat c s).transpose u) = δ⁻¹ * elen u := by
          rw [← elen_mulP_rotMat_transpose hcs u]
          unfold elen; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          have : (δ⁻¹ * (mulP (rotMat c s).transpose u).1) ^ 2 +
              (δ⁻¹ * (mulP (rotMat c s).transpose u).2) ^ 2 =
              (δ⁻¹) ^ 2 * ((mulP (rotMat c s).transpose u).1 ^ 2 +
                (mulP (rotMat c s).transpose u).2 ^ 2) := by ring
          rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_nonneg.2 hδ.le)]
        have hle2 : elen (δ⁻¹ • mulP (rotMat c s).transpose u) ≤ 2 * dd := by
          calc elen (δ⁻¹ • mulP (rotMat c s).transpose u)
              ≤ 2 * ‖δ⁻¹ • mulP (rotMat c s).transpose u‖ := elen_le _
            _ ≤ 2 * dd := mul_le_mul_of_nonneg_left (max_le hmem.1 hmem.2) (by norm_num)
        rw [hel] at hle2
        have hmul := mul_le_mul_of_nonneg_left hle2 hδ.le
        rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] at hmul
        linarith [pi_gt_three]
      rw [nearKernel_zero_outside_sqr ϱ hdd (hout _ hge_w),
        nearKernel_zero_outside_sqr ϱ hdd (hout _ hge_y)]
  unfold perRotFarKernel euclidFar
  rw [hvk, hlin, mulP_rotMat_transpose_euclidKernel hcs hδ y, hnear_eq, smul_sub]
  abel

lemma perRotFarKernel_contDiff (ϱ : GevreyBump) {c s δ dd : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (hδ : 0 < δ) (hdd : 0 < dd) (hsmall : δ * dd < 1 / 8) :
    ContDiff ℝ ∞ (perRotFarKernel ϱ c s δ dd) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  set k1 : ℤ := round (y.1 / (2 * π))
  set k2 : ℤ := round (y.2 / (2 * π))
  set shift : ℝ × ℝ := (2 * π * k1, 2 * π * k2)
  have hshift_eq : ∀ w : ℝ × ℝ, perRotFarKernel ϱ c s δ dd w =
      perRotFarKernel ϱ c s δ dd (w - shift) :=
    fun w => perRotFarKernel_sub_int_mul ϱ c s δ dd k1 k2 w
  have hy_wrap : y - shift = (wrap y.1, wrap y.2) := by
    ext <;> simp [shift, wrap, k1, k2]
  have hball_mem : Metric.ball y (π / 4) ∈ 𝓝 y := Metric.ball_mem_nhds y (by positivity)
  have hev : perRotFarKernel ϱ c s δ dd =ᶠ[𝓝 y]
      fun w => (δ ^ 2)⁻¹ • euclidFar ϱ dd (δ⁻¹ • mulP (rotMat c s).transpose (w - shift)) +
        mulP (rotMat c s).transpose (kernelTail (w - shift)) := by
    filter_upwards [hball_mem] with w hw
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def] at hw
    have hw1 : |(w - shift).1| < 3 * π / 2 := by
      have h1 : (w - shift).1 = (w.1 - y.1) + wrap y.1 := by simp [shift, wrap, k1]
      have h2 : |w.1 - y.1| < π / 4 := (le_max_left _ _).trans_lt hw
      rw [h1]
      exact (abs_add_le _ _).trans_lt (by linarith [PeriodizeAux.abs_wrap_le_pi y.1, pi_pos])
    have hw2 : |(w - shift).2| < 3 * π / 2 := by
      have h1 : (w - shift).2 = (w.2 - y.2) + wrap y.2 := by simp [shift, wrap, k2]
      have h2 : |w.2 - y.2| < π / 4 := (le_max_right _ _).trans_lt hw
      rw [h1]
      exact (abs_add_le _ _).trans_lt (by linarith [PeriodizeAux.abs_wrap_le_pi y.2, pi_pos])
    rw [hshift_eq w, perRotFarKernel_eq_on_bigSquare ϱ hcs hδ hdd hsmall hw1 hw2]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hU_open : IsOpen (Ioo (-(2 * π)) (2 * π) ×ˢ Ioo (-(2 * π)) (2 * π)) :=
    isOpen_Ioo.prod isOpen_Ioo
  have hy_in : y - shift ∈ Ioo (-(2 * π)) (2 * π) ×ˢ Ioo (-(2 * π)) (2 * π) := by
    rw [hy_wrap]
    exact ⟨⟨by linarith [(abs_le.1 (abs_wrap_le_pi y.1)).1, pi_pos],
            by linarith [(abs_le.1 (abs_wrap_le_pi y.1)).2, pi_pos]⟩,
           ⟨by linarith [(abs_le.1 (abs_wrap_le_pi y.2)).1, pi_pos],
            by linarith [(abs_le.1 (abs_wrap_le_pi y.2)).2, pi_pos]⟩⟩
  have h1 : ContDiffAt ℝ ∞ (fun w => (δ ^ 2)⁻¹ •
      euclidFar ϱ dd (δ⁻¹ • mulP (rotMat c s).transpose (w - shift))) y := by
    have hc1 : ContDiff ℝ ∞ (fun w => (δ ^ 2)⁻¹ •
        euclidFar ϱ dd (δ⁻¹ • (mulPCLM (rotMat c s).transpose) (w - shift))) :=
      ((euclidFar_contDiff ϱ hdd).comp
        (((mulPCLM (rotMat c s).transpose).contDiff.comp (contDiff_id.sub contDiff_const)).const_smul δ⁻¹)).const_smul _
    exact hc1.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun w => mulP (rotMat c s).transpose (kernelTail (w - shift))) y := by
    have hkt : ContDiffAt ℝ ∞ kernelTail (y - shift) :=
      kernelTail_contDiffOn.contDiffAt (hU_open.mem_nhds hy_in)
    have hcomp : ContDiffAt ℝ ∞ (fun w => kernelTail (w - shift)) y :=
      hkt.comp y (contDiff_id.sub contDiff_const).contDiffAt
    exact (mulPCLM (rotMat c s).transpose).contDiff.contDiffAt.comp y hcomp
  exact h1.add h2

lemma perRotFarKernel_odd (ϱ : GevreyBump) {c s δ dd : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (hδ : 0 < δ) (hdd : 0 < dd) (hsmall : δ * dd < 1 / 8)
    (y : ℝ × ℝ) : perRotFarKernel ϱ c s δ dd (-y) = -perRotFarKernel ϱ c s δ dd y := by
  have hcont : Continuous (fun w => perRotFarKernel ϱ c s δ dd (-w) + perRotFarKernel ϱ c s δ dd w) :=
    ((perRotFarKernel_contDiff ϱ hcs hδ hdd hsmall).continuous.comp continuous_neg).add
      (perRotFarKernel_contDiff ϱ hcs hδ hdd hsmall).continuous
  -- First prove on dense set `{w | |wrap w.1| < π ∧ |wrap w.2| < π}` where `wrap (-w) = -wrap w`
  have hzero_dense : ∀ w : ℝ × ℝ, |wrap w.1| < π → |wrap w.2| < π →
      perRotFarKernel ϱ c s δ dd (-w) + perRotFarKernel ϱ c s δ dd w = 0 := by
    intro w hw1 hw2
    have hvk_odd : velKernel (-w) = -velKernel w := velKernel_odd w
    have hnk_odd : ∀ u, nearKernel ϱ dd (-u) = -nearKernel ϱ dd u := nearKernel_odd ϱ hdd
    have hwrap_neg : (wrap (-w).1, wrap (-w).2) = -(wrap w.1, wrap w.2) := by
      ext
      · exact wrap_neg_of_abs_lt hw1
      · exact wrap_neg_of_abs_lt hw2
    unfold perRotFarKernel
    rw [hvk_odd, hwrap_neg,
      show mulP (rotMat c s).transpose (-velKernel w) = -mulP (rotMat c s).transpose (velKernel w) from
        (mulPCLM (rotMat c s).transpose).map_neg _,
      show mulP (rotMat c s).transpose (-(wrap w.1, wrap w.2)) =
        -mulP (rotMat c s).transpose (wrap w.1, wrap w.2) from
        (mulPCLM (rotMat c s).transpose).map_neg _, smul_neg, hnk_odd, smul_neg]
    abel
  -- Every `y` is a limit of points with `|wrap w.i| < π`
  have hlim : ∃ seq : ℕ → ℝ × ℝ, Tendsto seq atTop (𝓝 y) ∧
      ∀ n, |wrap (seq n).1| < π ∧ |wrap (seq n).2| < π := by
    have h1 : ∀ a : ℝ, ∃ sn : ℕ → ℝ, Tendsto sn atTop (𝓝 a) ∧ ∀ n, |wrap (sn n)| < π := by
      intro a
      by_cases ha : |wrap a| < π
      · exact ⟨fun _ => a, tendsto_const_nhds, fun _ => ha⟩
      · refine ⟨fun n => a + 1 / ((n : ℝ) + 2), ?_, fun n => ?_⟩
        · have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.add h0
        · have hwa : wrap a = -π ∨ wrap a = π := by
            have hle := PeriodizeAux.abs_wrap_le_pi a
            have heq : |wrap a| = π := le_antisymm hle (not_lt.1 ha)
            rcases abs_eq (pi_pos.le) |>.1 heq with h | h
            · exact Or.inr h
            · exact Or.inl h
          set k : ℤ := round (a / (2 * π))
          have hε : 0 < 1 / ((n : ℝ) + 2) ∧ 1 / ((n : ℝ) + 2) < 1 :=
            ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
          rcases hwa with h | h
          · have hsub : |(a + 1 / ((n : ℝ) + 2)) - 2 * π * (k : ℝ)| < π := by
              have : (a + 1 / ((n : ℝ) + 2)) - 2 * π * (k : ℝ) = wrap a + 1 / ((n : ℝ) + 2) := by
                simp [wrap, k]; ring
              rw [this, h, abs_lt]; constructor <;> linarith [pi_gt_three]
            rw [wrap_eq_sub_of_abs_sub_lt_pi hsub]; exact hsub
          · have hsub : |(a + 1 / ((n : ℝ) + 2)) - 2 * π * ((k + 1 : ℤ) : ℝ)| < π := by
              have : (a + 1 / ((n : ℝ) + 2)) - 2 * π * ((k + 1 : ℤ) : ℝ) =
                  wrap a - 2 * π + 1 / ((n : ℝ) + 2) := by
                simp [wrap, k]; ring
              rw [this, h, abs_lt]; constructor <;> linarith [pi_gt_three]
            rw [wrap_eq_sub_of_abs_sub_lt_pi hsub]; exact hsub
    obtain ⟨s1, hs1t, hs1w⟩ := h1 y.1
    obtain ⟨s2, hs2t, hs2w⟩ := h1 y.2
    exact ⟨fun n => (s1 n, s2 n), hs1t.prodMk_nhds hs2t, fun n => ⟨hs1w n, hs2w n⟩⟩
  obtain ⟨seq, hseq_t, hseq_w⟩ := hlim
  have ht1 : Tendsto (fun n => perRotFarKernel ϱ c s δ dd (-(seq n)) + perRotFarKernel ϱ c s δ dd (seq n))
      atTop (𝓝 (perRotFarKernel ϱ c s δ dd (-y) + perRotFarKernel ϱ c s δ dd y)) :=
    (hcont.tendsto y).comp hseq_t
  have ht2 : Tendsto (fun n => perRotFarKernel ϱ c s δ dd (-(seq n)) + perRotFarKernel ϱ c s δ dd (seq n))
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n => (hzero_dense (seq n) (hseq_w n).1 (hseq_w n).2).symm
  have hsum0 := tendsto_nhds_unique ht1 ht2
  exact eq_neg_of_add_eq_zero_left hsum0

/-! ### 3. Exact convolution representation of `farXY` and `velOf - Kd` -/

/-- Exact scaling identity: `Kd ϱ dd (fun q => g (δ • q)) p = Kd ϱ (δ * dd) g (δ • p)`. -/
private lemma Kd_comp_smul (ϱ : GevreyBump) {dd δ : ℝ} (hδ : 0 < δ)
    {g : ℝ × ℝ → ℝ} (p : ℝ × ℝ) :
    Kd ϱ dd (fun q => g (δ • q)) p = Kd ϱ (δ * dd) g (δ • p) := by
  have hpot : nearPotential ϱ dd (fun q => g (δ • q)) =
      fun x => δ⁻¹ * nearPotential ϱ (δ * dd) g (δ • x) := by
    funext x
    unfold nearPotential
    have hsm := Measure.integral_comp_smul volume
      (fun w : ℝ × ℝ => Gcut ϱ (δ * dd) (δ • x - w) * g w) δ
    -- `∫ q, Gcut ϱ (δ*dd) (δ • x - δ • q) * g (δ • q) = |δ|⁻² * ∫ w, Gcut ϱ (δ*dd) (δ • x - w) * g w`
    have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
    rw [hdim, abs_of_pos (inv_pos.2 (pow_pos hδ 2))] at hsm
    have h1 : (fun q => Gcut ϱ dd (x - q) * g (δ • q)) =
        fun q => δ * (Gcut ϱ (δ * dd) (δ • x - δ • q) * g (δ • q)) := by
      funext q
      have hs := Gcut_scale ϱ (d := δ * dd) hδ (x - q)
      rw [smul_sub, mul_div_cancel_left₀ dd hδ.ne'] at hs
      have : Gcut ϱ dd (x - q) = δ * Gcut ϱ (δ * dd) (δ • x - δ • q) := by
        rw [hs, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
      rw [this]; ring
    rw [h1, integral_const_mul, hsm]
    simp only [smul_eq_mul]
    field_simp [hδ.ne']
  unfold Kd
  rw [hpot]
  by_cases hdiff : DifferentiableAt ℝ (nearPotential ϱ (δ * dd) g) (δ • p)
  · have hS : HasFDerivAt (fun x : ℝ × ℝ => δ • x) (δ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
      (hasFDerivAt_id p).const_smul δ
    have hcomp : HasFDerivAt (fun x : ℝ × ℝ => δ⁻¹ * nearPotential ϱ (δ * dd) g (δ • x))
        (δ⁻¹ • ((fderiv ℝ (nearPotential ϱ (δ * dd) g) (δ • p)).comp
          (δ • ContinuousLinearMap.id ℝ (ℝ × ℝ)))) p :=
      (hdiff.hasFDerivAt.comp p hS).const_mul δ⁻¹
    rw [hcomp.fderiv]
    ext <;> simp [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hδ.ne']
  · have hnd : ¬ DifferentiableAt ℝ (fun x => δ⁻¹ * nearPotential ϱ (δ * dd) g (δ • x)) p := by
      intro hd
      apply hdiff
      have hS : HasFDerivAt (fun w : ℝ × ℝ => δ⁻¹ • w) (δ⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) (δ • p) :=
        (hasFDerivAt_id (δ • p)).const_smul δ⁻¹
      have hd' : DifferentiableAt ℝ (fun x => δ⁻¹ * nearPotential ϱ (δ * dd) g (δ • x)) (δ⁻¹ • (δ • p)) := by
        rwa [inv_smul_smul₀ hδ.ne']
      have hcomp := (hd'.hasFDerivAt.comp (δ • p) hS).const_mul δ
      have heq : (fun w => δ * (δ⁻¹ * nearPotential ϱ (δ * dd) g (δ • (δ⁻¹ • w)))) =
          nearPotential ϱ (δ * dd) g := by
        funext w; rw [smul_inv_smul₀ hδ.ne', ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
      rw [show (fun x => δ * ((fun x => δ⁻¹ * nearPotential ϱ (δ * dd) g (δ • x)) ∘ fun w => δ⁻¹ • w) x) =
        nearPotential ϱ (δ * dd) g from heq] at hcomp
      exact hcomp.differentiableAt
    rw [fderiv_zero_of_not_differentiableAt hdiff, fderiv_zero_of_not_differentiableAt hnd]

/-- Local agreement for `Kd`: if `g₁ = g₂` on `sqr (2 * s)` shifted to `w₀`, then `Kd ϱ s g₁ w₀ = Kd ϱ s g₂ w₀`. -/
private lemma Kd_eq_of_eq_near (ϱ : GevreyBump) {s : ℝ} (hs : 0 < s)
    {g₁ g₂ : ℝ × ℝ → ℝ} {w₀ : ℝ × ℝ}
    (heq : ∀ w, |w.1 - w₀.1| ≤ 2 * s → |w.2 - w₀.2| ≤ 2 * s → g₁ w = g₂ w) :
    Kd ϱ s g₁ w₀ = Kd ϱ s g₂ w₀ := by
  have hev : nearPotential ϱ s g₁ =ᶠ[𝓝 w₀] nearPotential ϱ s g₂ := by
    filter_upwards [Metric.ball_mem_nhds w₀ hs] with w hw
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def] at hw
    have hw1 : |w.1 - w₀.1| < s := (le_max_left _ _).trans_lt hw
    have hw2 : |w.2 - w₀.2| < s := (le_max_right _ _).trans_lt hw
    unfold nearPotential
    refine integral_congr_ae (Eventually.of_forall fun z' => ?_)
    by_cases hz : w - z' ∈ sqr s
    · have hz1 : |w.1 - z'.1| ≤ s := hz.1
      have hz2 : |w.2 - z'.2| ≤ s := hz.2
      have h1 : |z'.1 - w₀.1| ≤ 2 * s := by
        have : z'.1 - w₀.1 = (w.1 - w₀.1) + -(w.1 - z'.1) := by ring
        rw [this]; exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
      have h2 : |z'.2 - w₀.2| ≤ 2 * s := by
        have : z'.2 - w₀.2 = (w.2 - w₀.2) + -(w.2 - z'.2) := by ring
        rw [this]; exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
      show Gcut ϱ s (w - z') * g₁ z' = Gcut ϱ s (w - z') * g₂ z'
      rw [heq z' h1 h2]
    · show Gcut ϱ s (w - z') * g₁ z' = Gcut ϱ s (w - z') * g₂ z'
      rw [Gcut_zero_outside_sqr ϱ hs hz, zero_mul, zero_mul]
  unfold Kd; rw [hev.fderiv_eq]

/-- `Kd ϱ dd (f ∘ chart)` written as a `cell`-integral against `δ⁻² • nearKernel ϱ dd (δ⁻¹ Oᵗ y)`. -/
private lemma Kd_comp_chart_eq_cell_integral (ϱ : GevreyBump) {c s δ dd : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (hδ : 0 < δ) (hdd : 0 < dd) (hsmall : δ * dd < 1 / 8)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    IntegrableOn (fun y => (f (δ • mulP (rotMat c s) p - y) - f (δ • mulP (rotMat c s) p)) •
        ((δ ^ 2)⁻¹ • nearKernel ϱ dd (δ⁻¹ • mulP (rotMat c s).transpose y))) cell ∧
    Kd ϱ dd (fun q => f (δ • mulP (rotMat c s) q)) p =
      ∫ y in cell, (f (δ • mulP (rotMat c s) p - y) - f (δ • mulP (rotMat c s) p)) •
        ((δ ^ 2)⁻¹ • nearKernel ϱ dd (δ⁻¹ • mulP (rotMat c s).transpose y)) := by
  set d₀ : ℝ := δ * dd
  have hd₀_pos : 0 < d₀ := mul_pos hδ hdd
  have hd₀_lt : d₀ < 1 / 4 := by linarith
  let g : ℝ × ℝ → ℝ := fun w => f (mulP (rotMat c s) w)
  have hg_sm : ContDiff ℝ ∞ g := hf.comp (mulPCLM (rotMat c s)).contDiff
  have hstep1 : Kd ϱ dd (fun q => f (δ • mulP (rotMat c s) q)) p = Kd ϱ d₀ g (δ • p) := by
    have heq : (fun q => f (δ • mulP (rotMat c s) q)) = fun q => g (δ • q) := by
      funext q
      show f (δ • mulP (rotMat c s) q) = f (mulP (rotMat c s) (δ • q))
      rw [← mulPCLM_apply, ← mulPCLM_apply, map_smul]
    rw [heq]; exact Kd_comp_smul ϱ hδ p
  -- Cut off and periodize `g` near `w₀ = δ • p` so we can apply `Kd_repr_cell`
  set w₀ : ℝ × ℝ := δ • p
  let χ : ℝ × ℝ → ℝ := fun u => ϱ.toFun (u.1 / 2) * ϱ.toFun (u.2 / 2)
  let raw : ℝ × ℝ → ℝ := fun u => χ u * g (w₀ + u)
  let g_per : ℝ × ℝ → ℝ := fun w => periodize raw (w - w₀)
  have hraw_sm : ContDiff ℝ ∞ raw :=
    ((ϱ.smooth.comp (contDiff_fst.div_const 2)).mul (ϱ.smooth.comp (contDiff_snd.div_const 2))).mul
      (hg_sm.comp (contDiff_const.add contDiff_id))
  have hraw_supp : ∀ u : ℝ × ℝ, 2 < |u.1| ∨ 2 < |u.2| → raw u = 0 := by
    intro u hu
    obtain ⟨rsupp, hrsupp, hsupp⟩ := ϱ.support
    rcases hu with h1 | h2
    · have : rsupp ≤ |u.1 / 2| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      simp [raw, χ, hsupp _ this]
    · have : rsupp ≤ |u.2 / 2| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      simp [raw, χ, hsupp _ this]
  have hgper_sm : ContDiff ℝ ∞ g_per :=
    (periodize_contDiff (R := 2) (by linarith [pi_gt_three]) hraw_supp hraw_sm).comp
      (contDiff_id.sub contDiff_const)
  have hgper_per : Periodic2 g_per := fun a b => by
    have h1 := periodize_periodic raw (a - w₀.1) (b - w₀.2)
    constructor
    · show periodize raw ((a + 2 * π, b) - w₀) = periodize raw ((a, b) - w₀)
      have ha : ((a + 2 * π, b) - w₀) = ((a - w₀.1) + 2 * π, b - w₀.2) := by
        ext <;> simp; ring
      rw [ha]; exact h1.1
    · show periodize raw ((a, b + 2 * π) - w₀) = periodize raw ((a, b) - w₀)
      have hb : ((a, b + 2 * π) - w₀) = (a - w₀.1, (b - w₀.2) + 2 * π) := by
        ext <;> simp; ring
      rw [hb]; exact h1.2
  have hgper_eq : ∀ w : ℝ × ℝ, |w.1 - w₀.1| ≤ 1 → |w.2 - w₀.2| ≤ 1 → g_per w = g w := by
    intro w h1 h2
    have hpe := periodize_eq_self_of_abs_le_pi (R := 2) (by linarith [pi_gt_three]) hraw_supp (z := w - w₀)
      (by show |w.1 - w₀.1| ≤ π; linarith [pi_gt_three])
      (by show |w.2 - w₀.2| ≤ π; linarith [pi_gt_three])
    simp only [g_per]
    rw [hpe]
    have hχ1 : ϱ.toFun ((w.1 - w₀.1) / 2) = 1 :=
      ϱ.one _ (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
    have hχ2 : ϱ.toFun ((w.2 - w₀.2) / 2) = 1 :=
      ϱ.one _ (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
    simp only [raw, χ, Prod.fst_sub, Prod.snd_sub, hχ1, hχ2, mul_one, one_mul, add_sub_cancel]
  have hstep2 : Kd ϱ d₀ g w₀ = Kd ϱ d₀ g_per w₀ :=
    Kd_eq_of_eq_near ϱ hd₀_pos fun w h1 h2 => (hgper_eq w (by linarith) (by linarith)).symm
  obtain ⟨hint_u, hKd_u⟩ := Kd_repr_cell ϱ hd₀_pos hd₀_lt hgper_sm hgper_per w₀
  -- On `cell`, `nearKernel ϱ d₀ u = 0` outside `sqr d₀ ⊆ [-1, 1]²`, so `g_per = g` inside the integrand
  have hcongr_u : EqOn (fun u => (g_per (w₀ - u) - g_per w₀) • nearKernel ϱ d₀ u)
      (fun u => (g (w₀ - u) - g w₀) • nearKernel ϱ d₀ u) cell := by
    intro u _
    by_cases hu : u ∈ sqr d₀
    · have h1 : |(w₀ - u).1 - w₀.1| ≤ 1 := by simp only [Prod.fst_sub, sub_sub_cancel_left, abs_neg]; linarith [hu.1]
      have h2 : |(w₀ - u).2 - w₀.2| ≤ 1 := by simp only [Prod.snd_sub, sub_sub_cancel_left, abs_neg]; linarith [hu.2]
      dsimp only
      rw [hgper_eq (w₀ - u) h1 h2, hgper_eq w₀ (by simp) (by simp)]
    · dsimp only
      rw [nearKernel_zero_outside_sqr ϱ hd₀_pos hu, smul_zero, smul_zero]
  have hint_g : IntegrableOn (fun u => (g (w₀ - u) - g w₀) • nearKernel ϱ d₀ u) cell :=
    hint_u.congr_fun hcongr_u Repr.measurableSet_cell
  -- Change variable `y = mulP (rotMat c s) u` (rotation preserves Lebesgue measure, `disk (1/2) ⊆ cell`)
  have hmp := measurePreserving_mulP_rotMat hcs
  have hsupp_in_disk : ∀ u : ℝ × ℝ, u ∈ sqr d₀ → elen u < 1 / 2 := fun u hu =>
    (elen_le u).trans_lt (by have : ‖u‖ ≤ d₀ := max_le hu.1 hu.2; linarith)
  have hdisk_sub_cell : ∀ w : ℝ × ℝ, elen w < 1 / 2 → w ∈ cell := fun w hw => by
    have h1 : |w.1| < 1 / 2 := (norm_fst_le w).trans_lt ((norm_le_elen w).trans_lt hw)
    have h2 : |w.2| < 1 / 2 := (norm_snd_le w).trans_lt ((norm_le_elen w).trans_lt hw)
    exact ⟨⟨by linarith [(abs_lt.1 h1).1, pi_gt_three], by linarith [(abs_lt.1 h1).2, pi_gt_three]⟩,
           ⟨by linarith [(abs_lt.1 h2).1, pi_gt_three], by linarith [(abs_lt.1 h2).2, pi_gt_three]⟩⟩
  let F_y : ℝ × ℝ → ℝ × ℝ := fun y =>
    (f (δ • mulP (rotMat c s) p - y) - f (δ • mulP (rotMat c s) p)) •
      ((δ ^ 2)⁻¹ • nearKernel ϱ dd (δ⁻¹ • mulP (rotMat c s).transpose y))
  have hFy_eq : ∀ u : ℝ × ℝ, F_y (mulP (rotMat c s) u) =
      (g (w₀ - u) - g w₀) • nearKernel ϱ d₀ u := fun u => by
    simp only [F_y, g, w₀]
    rw [mulP_rotMat_transpose_mulP hcs u, ← nearKernel_scale ϱ hdd hδ u]
    have h1 : mulP (rotMat c s) (δ • p - u) = δ • mulP (rotMat c s) p - mulP (rotMat c s) u := by
      rw [← mulPCLM_apply, map_sub, map_smul]; rfl
    have h2 : mulP (rotMat c s) (δ • p) = δ • mulP (rotMat c s) p := by
      rw [← mulPCLM_apply, map_smul]; rfl
    rw [h1, h2]
  have hFy_zero_off : ∀ y : ℝ × ℝ, ¬ elen y < 1 / 2 → F_y y = 0 := by
    intro y hy
    have hout : mulP (rotMat c s).transpose y ∉ sqr d₀ := fun hmem =>
      hy (by rw [← elen_mulP_rotMat_transpose hcs y]; exact hsupp_in_disk _ hmem)
    simp only [F_y]
    rw [← nearKernel_scale ϱ hdd hδ (mulP (rotMat c s).transpose y),
      nearKernel_zero_outside_sqr ϱ hd₀_pos hout, smul_zero]
  have hdisk_meas : MeasurableSet (disk (1 / 2)) := measurableSet_disk (1 / 2)
  have hdisk_inv : mulP (rotMat c s) ⁻¹' disk (1 / 2) = disk (1 / 2) := by
    ext u; simp [disk, elen_mulP_rotMat hcs]
  have hemb : MeasurableEmbedding (mulP (rotMat c s)) := by
    refine ⟨fun u₁ u₂ h => by
      have := congrArg (mulP (rotMat c s).transpose) h
      rwa [mulP_rotMat_transpose_mulP hcs, mulP_rotMat_transpose_mulP hcs] at this,
      (mulPCLM (rotMat c s)).continuous.measurable, fun U hU => ?_⟩
    have himg : mulP (rotMat c s) '' U = mulP (rotMat c s).transpose ⁻¹' U := by
      ext y; constructor
      · rintro ⟨u, hu, rfl⟩
        change mulP (rotMat c s).transpose (mulP (rotMat c s) u) ∈ U
        rwa [mulP_rotMat_transpose_mulP hcs]
      · intro hy
        exact ⟨mulP (rotMat c s).transpose y, hy, mulP_rotMat_mulP_transpose hcs y⟩
    rw [himg]
    exact (mulPCLM (rotMat c s).transpose).continuous.measurable hU
  have hint_disk_u : IntegrableOn (fun u => F_y (mulP (rotMat c s) u)) (disk (1 / 2)) := by
    have hsub : disk (1 / 2) ⊆ cell := fun u hu => hdisk_sub_cell u hu
    refine (hint_g.mono_set hsub).congr_fun (fun u _ => (hFy_eq u).symm) hdisk_meas
  have hint_disk_y : IntegrableOn F_y (disk (1 / 2)) := by
    have h1 := (hmp.integrableOn_comp_preimage hemb (f := F_y) (s := disk (1 / 2))).1
    rw [hdisk_inv] at h1; exact h1 hint_disk_u
  have hint_cell_y : IntegrableOn F_y cell := by
    have hsub : disk (1 / 2) ⊆ cell := fun y hy => hdisk_sub_cell y hy
    have h1 : IntegrableOn F_y (cell \ disk (1 / 2)) :=
      (integrableOn_zero (μ := volume) (s := cell \ disk (1 / 2))).congr_fun
        (fun y hy => (hFy_zero_off y hy.2).symm) (Repr.measurableSet_cell.diff hdisk_meas)
    have hunion : cell = disk (1 / 2) ∪ (cell \ disk (1 / 2)) := (union_sdiff_cancel hsub).symm
    rw [hunion]; exact hint_disk_y.union h1
  refine ⟨hint_cell_y, ?_⟩
  rw [hstep1, hstep2, hKd_u, setIntegral_congr_fun Repr.measurableSet_cell hcongr_u]
  have hsub : disk (1 / 2) ⊆ cell := fun y hy => hdisk_sub_cell y hy
  have hcell_eq_disk_u : ∫ u in cell, (g (w₀ - u) - g w₀) • nearKernel ϱ d₀ u =
      ∫ u in disk (1 / 2), F_y (mulP (rotMat c s) u) := by
    rw [setIntegral_congr_fun hdisk_meas (fun u _ => hFy_eq u)]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero Repr.measurableSet_cell.nullMeasurableSet hsub ?_
    refine Eventually.of_forall fun u hu => ?_
    rw [← hFy_eq u]
    exact hFy_zero_off _ (by rw [elen_mulP_rotMat hcs]; exact hu.2)
  have hcell_eq_disk_y : ∫ y in cell, F_y y = ∫ y in disk (1 / 2), F_y y :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero Repr.measurableSet_cell.nullMeasurableSet hsub
      (Eventually.of_forall fun y hy => hFy_zero_off y hy.2)
  rw [hcell_eq_disk_u, hcell_eq_disk_y]
  have hchg := hmp.setIntegral_preimage_emb hemb F_y (disk (1 / 2))
  rw [hdisk_inv] at hchg
  exact hchg

/-- **Exact periodic convolution formula for `farXY`:**
`lv.farXY ϱ F t dd f p = ∫ y in cell, f y • perRotFarKernel ϱ (e₀) (e₁) δ dd (chart p - y)`. -/
private lemma farXY_eq_centered_integral (ϱ : GevreyBump) (lv : Level) (F : ℝ → Mat2) (t : ℝ)
    {dd : ℝ} (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2)
    (hδ : 0 < lv.delta F t) (hdd : 0 < dd) (hsmall : lv.delta F t * dd < 1 / 8)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic2 f) (p : ℝ × ℝ) :
    lv.farXY ϱ F t dd f p =
      ∫ y in cell, (f (lv.chart F t p - y) - f (lv.chart F t p)) •
        perRotFarKernel ϱ (Frame.e F t 0) (Frame.e F t 1) (lv.delta F t) dd y := by
  set c := Frame.e F t 0
  set s := Frame.e F t 1
  set δ := lv.delta F t
  set z := lv.chart F t p
  have hcs : c ^ 2 + s ^ 2 = 1 := frame_e_sq_sum hpos
  have hz_eq : z = δ • mulP (rotMat c s) p := rfl
  obtain ⟨hIv_c, huv_c⟩ := Repr.velKernel_repr_centered hf hper (velOf_spec hf hper) z
  have hcell_neg : Neg.neg ⁻¹' cell = cell := by
    ext ⟨x, y⟩; simp only [mem_preimage, cell, mem_prod, mem_Icc, Prod.fst_neg, Prod.snd_neg]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hmp_neg := Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))
  have hIv : IntegrableOn (fun y => (f (z - y) - f z) • velKernel y) cell := by
    have h1 := (hmp_neg.integrableOn_comp_preimage (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
      (f := fun y => (f (z + y) - f z) • velKernel (-y)) (s := cell)).mpr hIv_c
    rw [hcell_neg] at h1
    exact h1.congr_fun (fun y _ => by simp [sub_eq_add_neg]) Repr.measurableSet_cell
  have huv : velOf f z = ∫ y in cell, (f (z - y) - f z) • velKernel y := by
    rw [huv_c]
    have h1 := hmp_neg.setIntegral_preimage_emb (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
      (fun y => (f (z + y) - f z) • velKernel (-y)) cell
    rw [hcell_neg] at h1
    simpa [sub_eq_add_neg] using h1.symm
  have hframeV : lv.frameV F t (velOf f) p =
      ∫ y in cell, (f (z - y) - f z) • mulP (rotMat c s).transpose (velKernel y) := by
    change mulP (rotMat c s).transpose (velOf f z) = _
    rw [huv, ← mulPCLM_apply, ← (mulPCLM (rotMat c s).transpose).integral_comp_comm hIv]
    refine setIntegral_congr_fun Repr.measurableSet_cell fun y _ => ?_
    rw [ContinuousLinearMap.map_smul]; rfl
  have hI_frameV : IntegrableOn (fun y => (f (z - y) - f z) • mulP (rotMat c s).transpose (velKernel y)) cell := by
    have h1 : IntegrableOn (fun y => mulPCLM (rotMat c s).transpose ((f (z - y) - f z) • velKernel y)) cell :=
      (mulPCLM (rotMat c s).transpose).integrable_comp hIv
    refine h1.congr_fun (fun y _ => ?_) Repr.measurableSet_cell
    exact (mulPCLM (rotMat c s).transpose).map_smul (f (z - y) - f z) (velKernel y)
  obtain ⟨hI_Kd, hKd_eq⟩ := Kd_comp_chart_eq_cell_integral ϱ hcs hδ hdd hsmall hf p
  rw [← hz_eq] at hI_Kd hKd_eq
  have hch : (fun p' => f (lv.chart F t p')) = fun q => f (δ • mulP (rotMat c s) q) := rfl
  unfold Level.farXY
  rw [hframeV, hch, hKd_eq, ← integral_sub hI_frameV hI_Kd]
  refine setIntegral_congr_fun Repr.measurableSet_cell fun y hy => ?_
  rw [← smul_sub]
  refine congrArg ((f (z - y) - f z) • ·) ?_
  have hwrap_eq : (wrap y.1, wrap y.2) = y ∨
      (nearKernel ϱ dd (δ⁻¹ • mulP (rotMat c s).transpose y) = 0 ∧
       nearKernel ϱ dd (δ⁻¹ • mulP (rotMat c s).transpose (wrap y.1, wrap y.2)) = 0) := by
    by_cases hpi : |y.1| < π ∧ |y.2| < π
    · left; exact Prod.ext (SQG.wrap_eq_self hpi.1) (SQG.wrap_eq_self hpi.2)
    · right
      have h1 : π ≤ |y.1| ∨ π ≤ |y.2| := by by_contra hc; push Not at hc; exact hpi hc
      have hge_y : π / 2 ≤ elen y := by
        rcases h1 with h | h
        · exact (by linarith [pi_pos] : π / 2 ≤ |y.1|).trans ((norm_fst_le y).trans (norm_le_elen y))
        · exact (by linarith [pi_pos] : π / 2 ≤ |y.2|).trans ((norm_snd_le y).trans (norm_le_elen y))
      have hge_w : π / 2 ≤ elen (wrap y.1, wrap y.2) := by
        rcases h1 with h | h
        · have : |wrap y.1| = |y.1| := PeriodizeAux.abs_wrap_eq_of_abs_le_pi (abs_le.2 hy.1)
          exact (by linarith [pi_pos] : π / 2 ≤ |wrap y.1|).trans
            ((norm_fst_le (wrap y.1, wrap y.2)).trans (norm_le_elen _))
        · have : |wrap y.2| = |y.2| := PeriodizeAux.abs_wrap_eq_of_abs_le_pi (abs_le.2 hy.2)
          exact (by linarith [pi_pos] : π / 2 ≤ |wrap y.2|).trans
            ((norm_snd_le (wrap y.1, wrap y.2)).trans (norm_le_elen _))
      have hout : ∀ u : ℝ × ℝ, π / 2 ≤ elen u →
          δ⁻¹ • mulP (rotMat c s).transpose u ∉ sqr dd := fun u hu hmem => by
        have hel : elen (δ⁻¹ • mulP (rotMat c s).transpose u) = δ⁻¹ * elen u := by
          rw [← elen_mulP_rotMat_transpose hcs u]
          unfold elen; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          have : (δ⁻¹ * (mulP (rotMat c s).transpose u).1) ^ 2 +
              (δ⁻¹ * (mulP (rotMat c s).transpose u).2) ^ 2 =
              (δ⁻¹) ^ 2 * ((mulP (rotMat c s).transpose u).1 ^ 2 +
                (mulP (rotMat c s).transpose u).2 ^ 2) := by ring
          rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_nonneg.2 hδ.le)]
        have hle2 : δ⁻¹ * elen u ≤ 2 * dd := by
          rw [← hel]; exact (elen_le _).trans (mul_le_mul_of_nonneg_left (max_le hmem.1 hmem.2) (by norm_num))
        have hmul := mul_le_mul_of_nonneg_left hle2 hδ.le
        rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] at hmul
        linarith [pi_gt_three]
      exact ⟨nearKernel_zero_outside_sqr ϱ hdd (hout _ hge_y),
             nearKernel_zero_outside_sqr ϱ hdd (hout _ hge_w)⟩
  rcases hwrap_eq with h | ⟨h1, h2⟩
  · unfold perRotFarKernel; rw [h]
  · unfold perRotFarKernel; rw [h1, h2]

private def rotScaleCLE {c s δ : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hδ : 0 < δ) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  { toLinearEquiv :=
      { toFun := fun p => δ • mulP (rotMat c s) p
        map_add' := fun u v => by
          rw [← mulPCLM_apply, map_add, smul_add]; rfl
        map_smul' := fun r v => by
          rw [← mulPCLM_apply, map_smul, smul_comm]; rfl
        invFun := fun p => δ⁻¹ • mulP (rotMat c s).transpose p
        left_inv := fun p => by
          dsimp only
          rw [← mulPCLM_apply, map_smul, mulPCLM_apply, mulP_rotMat_transpose_mulP hcs,
            inv_smul_smul₀ hδ.ne']
        right_inv := fun p => by
          dsimp only
          rw [← mulPCLM_apply, map_smul, mulPCLM_apply, mulP_rotMat_mulP_transpose hcs,
            smul_inv_smul₀ hδ.ne'] }
    continuous_toFun := (continuous_const (y := δ)).smul (mulPCLM (rotMat c s)).continuous
    continuous_invFun := (continuous_const (y := δ⁻¹)).smul (mulPCLM (rotMat c s).transpose).continuous }

private lemma rotScaleCLE_toCLM {c s δ : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hδ : 0 < δ) :
    (rotScaleCLE hcs hδ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = δ • mulPCLM (rotMat c s) := by
  apply ContinuousLinearMap.ext; intro p; rfl

private lemma integral_cell_centered_eq_conv_aux {K : ℝ × ℝ → ℝ × ℝ}
    (hK_sm : ContDiff ℝ ∞ K) (hK_per : Periodic2 K) (hK_odd : ∀ y, K (-y) = -K y)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic2 f) (z : ℝ × ℝ) :
    ∫ y in cell, (f (z - y) - f z) • K y =
      ∫ y in cell, f y • K (z - y) := by
  have hI1 : IntegrableOn (fun y => f (z - y) • K y) cell :=
    ((hf.continuous.comp ((continuous_const (y := z)).sub continuous_id)).smul hK_sm.continuous).continuousOn.integrableOn_compact
      Repr.isCompact_cell
  have hI2 : IntegrableOn (fun y => f z • K y) cell :=
    ((continuous_const (y := f z)).smul hK_sm.continuous).continuousOn.integrableOn_compact Repr.isCompact_cell
  have hodd0 : ∫ y in cell, K y = 0 := integral_cell_odd hK_odd
  have hstep3 : ∫ y in cell, (f (z - y) - f z) • K y = ∫ y in cell, f (z - y) • K y := by
    have hrew : (fun y => (f (z - y) - f z) • K y) = fun y => f (z - y) • K y - f z • K y := by
      funext y; rw [sub_smul]
    rw [hrew, integral_sub hI1 hI2, integral_smul, hodd0, smul_zero, sub_zero]
  rw [hstep3]
  have hcell_neg : Neg.neg ⁻¹' cell = cell := by
    ext ⟨x, y⟩; simp only [mem_preimage, cell, mem_prod, mem_Icc, Prod.fst_neg, Prod.snd_neg]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hmp_neg := Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))
  have hper_prod : Periodic2 (fun w => f w • K (z - w)) := by
    intro a b
    have h1 : ∀ u v, K (u - 2 * π, v) = K (u, v) := fun u v => by
      have := (hK_per (u - 2 * π) v).1; rw [sub_add_cancel] at this; exact this.symm
    have h2 : ∀ u v, K (u, v - 2 * π) = K (u, v) := fun u v => by
      have := (hK_per u (v - 2 * π)).2; rw [sub_add_cancel] at this; exact this.symm
    constructor
    · show f (a + 2 * π, b) • K (z - (a + 2 * π, b)) = f (a, b) • K (z - (a, b))
      rw [(hper a b).1, show z - (a + 2 * π, b) = ((z.1 - a) - 2 * π, z.2 - b) by ext <;> simp; ring, h1]; rfl
    · show f (a, b + 2 * π) • K (z - (a, b + 2 * π)) = f (a, b) • K (z - (a, b))
      rw [(hper a b).2, show z - (a, b + 2 * π) = (z.1 - a, (z.2 - b) - 2 * π) by ext <;> simp; ring, h2]; rfl
  have hcont_sh : Continuous (fun y : ℝ × ℝ => f (z + y) • K (z - (z + y))) :=
    (hf.continuous.comp ((continuous_const (y := z)).add continuous_id)).smul
      (hK_sm.continuous.comp ((continuous_const (y := z)).sub ((continuous_const (y := z)).add continuous_id)))
  have h1 := hmp_neg.setIntegral_preimage_emb (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
    (fun y => f (z - y) • K y) cell
  rw [hcell_neg] at h1
  have h2 := (Repr.integral_cell_shift (F := fun w => f w • K (z - w)) hper_prod z
    (hcont_sh.continuousOn.integrableOn_compact Repr.isCompact_cell)).2
  have h3 : ∫ y in cell, f (z - -y) • K (-y) = ∫ y in cell, f (z + y) • K (z - (z + y)) := by
    refine setIntegral_congr_fun Repr.measurableSet_cell fun y _ => ?_
    rw [sub_neg_eq_add, sub_add_cancel_left]
  exact h1.symm.trans (h3.trans h2.symm)

theorem farXY_eq_integral_perRotFarKernel (ϱ : GevreyBump) (lv : Level) (F : ℝ → Mat2) (t : ℝ)
    {dd : ℝ} (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2)
    (hδ : 0 < lv.delta F t) (hdd : 0 < dd) (hsmall : lv.delta F t * dd < 1 / 8)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic2 f) (p : ℝ × ℝ) :
    lv.farXY ϱ F t dd f p =
      ∫ y in cell, f y • perRotFarKernel ϱ (Frame.e F t 0) (Frame.e F t 1) (lv.delta F t) dd
        (lv.chart F t p - y) :=
  (farXY_eq_centered_integral ϱ lv F t hpos hδ hdd hsmall hf hper p).trans
    (integral_cell_centered_eq_conv_aux
      (perRotFarKernel_contDiff ϱ (frame_e_sq_sum hpos) hδ hdd hsmall)
      (perRotFarKernel_periodic ϱ _ _ _ _)
      (perRotFarKernel_odd ϱ (frame_e_sq_sum hpos) hδ hdd hsmall)
      hf hper (lv.chart F t p))

/-- Special case `O = I, δ = 1`: exact periodic convolution formula for `velOf f - Kd ϱ d f`. -/
theorem velOf_sub_Kd_eq_integral (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 8)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic2 f) (z : ℝ × ℝ) :
    velOf f z - Kd ϱ d f z =
      ∫ y in cell, f y • perRotFarKernel ϱ 1 0 1 d (z - y) := by
  have hcs : (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 := by norm_num
  have hsmall : (1 : ℝ) * d < 1 / 8 := by linarith
  have h1 := far_repr ϱ hd (by linarith) hf hper (velOf_spec hf hper) z
  rw [h1]
  have hker_eq : ∀ y ∈ cell, farKernel ϱ d y = perRotFarKernel ϱ 1 0 1 d y := by
    intro y hy
    have hmulI : ∀ w : ℝ × ℝ, mulP (rotMat 1 0).transpose w = w := fun w => by
      ext <;> simp [mulP, rotMat]
    have hy1 : |y.1| < 3 * π / 2 := (abs_le.2 hy.1).trans_lt (by linarith [pi_pos])
    have hy2 : |y.2| < 3 * π / 2 := (abs_le.2 hy.2).trans_lt (by linarith [pi_pos])
    rw [perRotFarKernel_eq_on_bigSquare ϱ hcs one_pos hd hsmall hy1 hy2, hmulI, hmulI]
    simp only [one_pow, inv_one, one_smul, farKernel, euclidFar]
    rw [congr_fun velKernel_eq_add y]; simp only [Pi.add_apply]; abel
  rw [setIntegral_congr_fun Repr.measurableSet_cell fun y hy => by rw [hker_eq y hy]]
  have hker_sm := perRotFarKernel_contDiff ϱ hcs one_pos hd hsmall
  have hper_prod : Periodic2 (fun w => f w • perRotFarKernel ϱ 1 0 1 d (z - w)) := by
    intro a b
    have hk := perRotFarKernel_periodic ϱ 1 0 1 d
    have h1' : ∀ u v, perRotFarKernel ϱ 1 0 1 d (u - 2 * π, v) = perRotFarKernel ϱ 1 0 1 d (u, v) :=
      fun u v => by simpa using (hk (u - 2 * π) v).1.symm
    have h2' : ∀ u v, perRotFarKernel ϱ 1 0 1 d (u, v - 2 * π) = perRotFarKernel ϱ 1 0 1 d (u, v) :=
      fun u v => by simpa using (hk u (v - 2 * π)).2.symm
    constructor
    · dsimp only
      rw [(hper a b).1]
      refine congrArg (f (a, b) • ·) ?_
      have heq : z - (a + 2 * π, b) = ((z.1 - a) - 2 * π, z.2 - b) := by ext <;> simp; ring
      rw [heq, h1']; exact congrArg (perRotFarKernel ϱ 1 0 1 d) (by ext <;> simp)
    · dsimp only
      rw [(hper a b).2]
      refine congrArg (f (a, b) • ·) ?_
      have heq : z - (a, b + 2 * π) = (z.1 - a, (z.2 - b) - 2 * π) := by ext <;> simp; ring
      rw [heq, h2']; exact congrArg (perRotFarKernel ϱ 1 0 1 d) (by ext <;> simp)
  have hcell_neg : Neg.neg ⁻¹' cell = cell := by
    ext ⟨x, y⟩; simp only [mem_preimage, cell, mem_prod, mem_Icc, Prod.fst_neg, Prod.snd_neg]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hmp_neg := Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))
  have hneg := hmp_neg.setIntegral_preimage_emb (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
    (fun y => f (z - y) • perRotFarKernel ϱ 1 0 1 d y) cell
  rw [hcell_neg] at hneg
  rw [← hneg]
  have hcont_prod : Continuous (fun w => f w • perRotFarKernel ϱ 1 0 1 d (z - w)) :=
    hf.continuous.smul (hker_sm.continuous.comp (continuous_const.sub continuous_id))
  have hshift := (Repr.integral_cell_shift hper_prod z
    ((hcont_prod.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact Repr.isCompact_cell)).2
  refine (setIntegral_congr_fun Repr.measurableSet_cell fun y _ => ?_).trans hshift.symm
  show f (z - -y) • perRotFarKernel ϱ 1 0 1 d (-y) = f (z + y) • perRotFarKernel ϱ 1 0 1 d (z - (z + y))
  rw [sub_neg_eq_add, sub_add_cancel_left]

/-! ### 4. Differentiating `farXY` / `velOf - Kd` under the integral + Gevrey/log bounds -/

/-- Exact `iteratedFDeriv` of `p ↦ ∫ y in cell, f y • perRotFarKernel ϱ c s δ dd (δ O p - y)`. -/
lemma contDiff_and_iteratedFDeriv_rotConv (ϱ : GevreyBump) {c s δ dd : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (hδ : 0 < δ) (hdd : 0 < dd) (hsmall : δ * dd < 1 / 8)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ContDiff ℝ ∞ (fun p => ∫ y in cell, f y • perRotFarKernel ϱ c s δ dd (δ • mulP (rotMat c s) p - y)) ∧
    ∀ (n : ℕ) (p : ℝ × ℝ),
      iteratedFDeriv ℝ n (fun p => ∫ y in cell, f y • perRotFarKernel ϱ c s δ dd (δ • mulP (rotMat c s) p - y)) p =
        ∫ y in cell, f y • iteratedFDeriv ℝ n
          (fun q => perRotFarKernel ϱ c s δ dd (δ • mulP (rotMat c s) q - y)) p := by
  have hker_sm := perRotFarKernel_contDiff ϱ hcs hδ hdd hsmall
  let Φ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ × ℝ := fun p y =>
    f y • perRotFarKernel ϱ c s δ dd (δ • mulP (rotMat c s) p - y)
  have hΦ_sm : ∀ n : ℕ, ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      iteratedFDeriv ℝ n (fun p => Φ p q.2) q.1) (univ ×ˢ cell) := by
    intro n
    have hsm_all : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        perRotFarKernel ϱ c s δ dd (δ • mulP (rotMat c s) q.1 - q.2)) :=
      hker_sm.comp ((((mulPCLM (rotMat c s)).contDiff.comp contDiff_fst).const_smul δ).sub contDiff_snd)
    -- `iteratedFDeriv ℝ n (fun p => perRotFarKernel (δ O p - y)) p = (D^n perRotFarKernel (δ O p - y)) ∘ (δ O, ..., δ O)`
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := δ • mulPCLM (rotMat c s)
    have hfd_eq : ∀ p y : ℝ × ℝ, iteratedFDeriv ℝ n (fun p' => Φ p' y) p =
        f y • ((iteratedFDeriv ℝ n (perRotFarKernel ϱ c s δ dd) (L p - y)).compContinuousLinearMap
          fun _ => L) := by
      intro p y
      have h1 : (fun p' => perRotFarKernel ϱ c s δ dd (L p' - y)) =
          (fun w => perRotFarKernel ϱ c s δ dd (w - y)) ∘ L := rfl
      have hcd_tr : ContDiff ℝ ∞ (fun w => perRotFarKernel ϱ c s δ dd (w - y)) :=
        hker_sm.comp (contDiff_id.sub contDiff_const)
      have hcomp := L.iteratedFDeriv_comp_right hcd_tr p (i := n) (mod_cast le_top)
      have hshift : iteratedFDeriv ℝ n (fun w => perRotFarKernel ϱ c s δ dd (w - y)) (L p) =
          iteratedFDeriv ℝ n (perRotFarKernel ϱ c s δ dd) (L p - y) := by
        simpa [sub_eq_add_neg] using
          iteratedFDeriv_comp_add_right (f := perRotFarKernel ϱ c s δ dd) n (-y) (L p)
      have hsmul := iteratedFDeriv_const_smul_apply (x := p) (a := f y) (i := n)
        ((hcd_tr.comp L.contDiff).contDiffAt.of_le (mod_cast le_top))
      change iteratedFDeriv ℝ n (f y • ((fun w => perRotFarKernel ϱ c s δ dd (w - y)) ∘ L)) p = _
      rw [hsmul, hcomp, hshift]
    have hcont_rhs : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        f q.2 • ((iteratedFDeriv ℝ n (perRotFarKernel ϱ c s δ dd) (L q.1 - q.2)).compContinuousLinearMap
          fun _ => L)) := by
      have h1 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
          iteratedFDeriv ℝ n (perRotFarKernel ϱ c s δ dd) (L q.1 - q.2)) :=
        (hker_sm.continuous_iteratedFDeriv (mod_cast le_top)).comp
          ((L.continuous.comp continuous_fst).sub continuous_snd)
      have h2 : Continuous (fun M : (ℝ × ℝ) [×n]→L[ℝ] (ℝ × ℝ) =>
          M.compContinuousLinearMap fun _ => L) :=
        (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin n => L)).continuous
      exact (hf.comp continuous_snd).smul (h2.comp h1)
    exact hcont_rhs.continuousOn.congr fun q _ => hfd_eq q.1 q.2
  -- Use `contDiffOn_setIntegral` and `iteratedFDerivWithin_setIntegral` on `univ`
  have hF_sm : ∀ y ∈ cell, ContDiffOn ℝ ∞ (fun p => Φ p y) univ := fun y _ =>
    ((hker_sm.comp ((((mulPCLM (rotMat c s)).contDiff.comp contDiff_id).const_smul δ).sub
      contDiff_const)).const_smul (f y)).contDiffOn
  have hc_within : ∀ m : ℕ, ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      iteratedFDerivWithin ℝ m (fun p => Φ p q.2) univ q.1) (univ ×ˢ cell) := fun m =>
    (hΦ_sm m).congr fun q _ => congrFun iteratedFDerivWithin_univ q.1
  have h1 := contDiffOn_setIntegral (μ := volume) convex_univ uniqueDiffOn_univ Repr.isCompact_cell
    hF_sm hc_within
  refine ⟨contDiffOn_univ.1 h1, fun n p => ?_⟩
  have heq := iteratedFDerivWithin_setIntegral (μ := volume) convex_univ uniqueDiffOn_univ
    Repr.isCompact_cell hF_sm hc_within n (mem_univ p)
  rw [iteratedFDerivWithin_univ] at heq
  rw [heq]
  refine setIntegral_congr_fun Repr.measurableSet_cell fun y _ => ?_
  rw [iteratedFDerivWithin_univ]
  exact iteratedFDeriv_const_smul_apply (a := f y) (i := n)
    ((hker_sm.comp ((((mulPCLM (rotMat c s)).contDiff.comp contDiff_id).const_smul δ).sub
      contDiff_const)).contDiffAt.of_le (mod_cast le_top))

/-- Uniform bound on all derivatives of `euclidFar ϱ dd` across all of `ℝ × ℝ`. -/
lemma norm_iteratedFDeriv_euclidFar_le (ϱ : GevreyBump) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (dd : ℝ), 0 < dd → ∀ (n : ℕ) (q : ℝ × ℝ),
      ‖iteratedFDeriv ℝ n (euclidFar ϱ dd) q‖ ≤
        C ^ (n + 1) * (n.factorial : ℝ) ^ 2 / (dd + elen q) ^ (n + 2) := by
  obtain ⟨CE, hCE1, hCE⟩ := euclidKernel_bound
  obtain ⟨C1, hC1, h1⟩ := euclidFar_unit_bound ϱ
  set C : ℝ := 4 * CE + 9 * C1
  refine ⟨C, by linarith, fun dd hdd n q => ?_⟩
  have hde_pos : 0 < dd + elen q := add_pos_of_pos_of_nonneg hdd (SQG.elen_nonneg q)
  by_cases hsmall : ‖q‖ < dd / 2
  · have hev : euclidFar ϱ dd =ᶠ[𝓝 q] fun _ => 0 := by
      have hopen : IsOpen (osqr (dd / 2)) :=
        (isOpen_lt continuous_fst.abs continuous_const).inter
          (isOpen_lt continuous_snd.abs continuous_const)
      have hmem : q ∈ osqr (dd / 2) := ⟨(norm_fst_le q).trans_lt hsmall, (norm_snd_le q).trans_lt hsmall⟩
      filter_upwards [hopen.mem_nhds hmem] with w hw using euclidFar_eq_zero_of_mem_osqr ϱ hdd hw
    rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds]
    have hzero : ‖iteratedFDeriv ℝ n (fun _ : ℝ × ℝ => (0 : ℝ × ℝ)) q‖ = 0 := by
      cases n with
      | zero => rw [norm_iteratedFDeriv_zero, norm_zero]
      | succ k => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]
    rw [hzero]; positivity
  · push Not at hsmall
    by_cases hmid : ‖q‖ < dd
    · -- `dd / 2 ≤ ‖q‖ < dd`: use `euclidFar_unit_bound` + `norm_iteratedFDeriv_euclidFar_scale`
      have hsc := norm_iteratedFDeriv_euclidFar_scale ϱ hdd n q
      have hnorm1 : 1 / 2 ≤ ‖dd⁻¹ • q‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hdd.le)]
        have := mul_le_mul_of_nonneg_left hsmall (inv_nonneg.2 hdd.le)
        rwa [inv_mul_eq_div, div_div, mul_comm, ← div_div, div_self hdd.ne'] at this
      have hb1 := h1 n (dd⁻¹ • q) hnorm1
      have hde_le : dd + elen q ≤ 3 * dd := by
        have : elen q ≤ 2 * ‖q‖ := elen_le q
        linarith
      have hpow : (dd + elen q) ^ (n + 2) ≤ (3 * dd) ^ (n + 2) :=
        pow_le_pow_left₀ hde_pos.le hde_le (n + 2)
      have h3C : 3 ^ (n + 2) * C1 ^ (n + 1) ≤ C ^ (n + 1) := by
        have h3 : (3 : ℝ) ^ (n + 2) = 9 * 3 ^ n := by ring
        rw [h3]
        have h3n : (3 : ℝ) ^ n ≤ 9 ^ (n + 1) := by
          calc (3 : ℝ) ^ n ≤ 9 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
            _ ≤ 9 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
        have : 9 * 3 ^ n * C1 ^ (n + 1) ≤ (9 * C1) ^ (n + 1) := by
          rw [mul_pow]
          have h9 : (9 : ℝ) * 3 ^ n ≤ 9 ^ (n + 1) := by
            rw [pow_succ']
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) n) (by norm_num)
          exact mul_le_mul_of_nonneg_right h9 (by positivity)
        exact this.trans (pow_le_pow_left₀ (by positivity) (by linarith) (n + 1))
      rw [le_div_iff₀ (pow_pos hde_pos (n + 2))]
      calc ‖iteratedFDeriv ℝ n (euclidFar ϱ dd) q‖ * (dd + elen q) ^ (n + 2)
          ≤ ((dd ^ (n + 2))⁻¹ * (C1 ^ (n + 1) * (n.factorial : ℝ) ^ 2)) * (3 * dd) ^ (n + 2) :=
            mul_le_mul (hsc.trans (mul_le_mul_of_nonneg_left hb1 (by positivity))) hpow
              (pow_nonneg hde_pos.le _) (by positivity)
        _ = 3 ^ (n + 2) * C1 ^ (n + 1) * (n.factorial : ℝ) ^ 2 := by
            rw [mul_pow]; field_simp [hdd.ne']
        _ ≤ C ^ (n + 1) * (n.factorial : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right h3C (sq_nonneg _)
    · -- `dd ≤ ‖q‖`: `euclidFar ϱ dd = euclidKernel` in a neighborhood of `q`!
      push Not at hmid
      obtain ⟨r, hr1, hfar⟩ := euclidFar_eq_euclidKernel_of_far ϱ hdd
      have hopen : IsOpen {w : ℝ × ℝ | r * dd < |w.1| ∨ r * dd < |w.2|} :=
        (isOpen_lt continuous_const continuous_fst.abs).union
          (isOpen_lt continuous_const continuous_snd.abs)
      have hq_in : r * dd < |q.1| ∨ r * dd < |q.2| := by
        have hlt : r * dd < ‖q‖ := by nlinarith
        rw [Prod.norm_def, lt_max_iff] at hlt
        exact hlt
      have hev : euclidFar ϱ dd =ᶠ[𝓝 q] euclidKernel := by
        filter_upwards [hopen.mem_nhds hq_in] with w hw using hfar w hw
      rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds]
      have hq0 : q ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hdd hmid)
      have hEK := hCE n q hq0
      have helen_ge : dd ≤ elen q := hmid.trans (norm_le_elen q)
      have hde_le : dd + elen q ≤ 2 * elen q := by linarith
      have h2CE : 2 ^ (n + 2) * CE ^ (n + 1) ≤ C ^ (n + 1) := by
        have h2 : (2 : ℝ) ^ (n + 2) ≤ 4 ^ (n + 1) := by
          calc (2 : ℝ) ^ (n + 2) = 4 * 2 ^ n := by ring
            _ ≤ 4 * 4 ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) n) (by norm_num)
            _ = 4 ^ (n + 1) := (pow_succ' 4 n).symm
        calc 2 ^ (n + 2) * CE ^ (n + 1) ≤ 4 ^ (n + 1) * CE ^ (n + 1) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = (4 * CE) ^ (n + 1) := (mul_pow 4 CE (n + 1)).symm
          _ ≤ C ^ (n + 1) := pow_le_pow_left₀ (by positivity) (by linarith) (n + 1)
      have hfac_le : (n.factorial : ℝ) ≤ (n.factorial : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
        nlinarith
      rw [le_div_iff₀ (pow_pos hde_pos (n + 2))]
      calc ‖iteratedFDeriv ℝ n euclidKernel q‖ * (dd + elen q) ^ (n + 2)
          ≤ (CE ^ (n + 1) * (n.factorial : ℝ) / elen q ^ (n + 2)) * (2 * elen q) ^ (n + 2) :=
            mul_le_mul hEK (pow_le_pow_left₀ hde_pos.le hde_le (n + 2))
              (pow_nonneg hde_pos.le _) (div_nonneg (by positivity) (pow_nonneg (SQG.elen_nonneg q) _))
        _ = 2 ^ (n + 2) * CE ^ (n + 1) * (n.factorial : ℝ) := by
            rw [mul_pow]; field_simp [(SQG.elen_pos hq0).ne']
        _ ≤ C ^ (n + 1) * (n.factorial : ℝ) ^ 2 :=
            mul_le_mul h2CE hfac_le (Nat.cast_nonneg _) (by positivity)

/-- Elementary 2D radial-box integral bound for `(dd + elen q) ^ (-(n + 2))` on `sqr R`:
* for `n = 0`: `≤ 16 * (1 + max (log (R / dd)) 0)`,
* for `n ≥ 1`: `≤ 16 / dd ^ n`. -/
private lemma integral_inv_add_elen_pow_le {dd R : ℝ} (hdd : 0 < dd) (hR : 0 < R) :
    (∫ q in sqr R, (dd + elen q) ^ (-2 : ℤ)) ≤ 16 * (1 + max (log (R / dd)) 0) ∧
    ∀ n : ℕ, 1 ≤ n → (∫ q in sqr R, (dd + elen q) ^ (-((n + 2 : ℕ) : ℤ))) ≤ 16 / dd ^ n := by
  have hsqr_eq : sqr R = Icc (-R) R ×ˢ Icc (-R) R := by
    ext ⟨x, y⟩; simp only [sqr, mem_ofPred_eq, abs_le, mem_prod, mem_Icc]
  have hsqr_comp : IsCompact (sqr R) := by rw [hsqr_eq]; exact isCompact_Icc.prod isCompact_Icc
  have hsqr_meas : MeasurableSet (sqr R) := by rw [hsqr_eq]; exact measurableSet_Icc.prod measurableSet_Icc
  have helen_c : Continuous elen := by
    unfold elen; fun_prop
  -- Step 1: compare `(dd + elen q)^(-k)` with `((dd + |q.1|) + (dd + |q.2|))`? Even simpler:
  -- on `sqr R`, `dd + elen q ≥ max (dd + |q.1|) (dd + |q.2|)` AND `dd + elen q ≥ (1/2) * (dd + |q.1|) + (1/2) * (dd + |q.2|)`!
  -- Wait: for `k ≥ 2`, use `1 / (dd + elen q)^k ≤ 2 / ((dd + |q.1|)^k + (dd + |q.2|)^k)`? No, split `sqr R` into
  -- `{|q.2| ≤ |q.1|}` and `{|q.1| ≤ |q.2|}`! On `{|q.2| ≤ |q.1|}`, for fixed `x`, `y ∈ [-|x|, |x|]` has length `2|x|`,
  -- so `∫_{|y| ≤ |x|} (dd + |x|)^{-k} dy = 2|x| / (dd + |x|)^k ≤ 2 / (dd + |x|)^{k-1}`!!
  -- Integrating over `x ∈ [-R, R]` is a 1D integral `∫_{-R}^R 2 / (dd + |x|)^{k-1} dx = 4 ∫_0^R (dd + x)^{-(k-1)} dx`!!
  have h1D_dom : ∀ k : ℕ, 2 ≤ k →
      ∫ q in sqr R, (dd + elen q) ^ (-(k : ℤ)) ≤
        8 * ∫ x in (0 : ℝ)..R, (dd + x) ^ (-((k - 1 : ℕ) : ℤ)) := by
    intro k hk
    have hpt : ∀ q ∈ sqr R, (dd + elen q) ^ (-(k : ℤ)) ≤
        (if |q.2| ≤ |q.1| then (dd + |q.1|) ^ (-(k : ℤ)) else 0) +
        (if |q.1| ≤ |q.2| then (dd + |q.2|) ^ (-(k : ℤ)) else 0) := by
      intro q _
      have h1 : dd + |q.1| ≤ dd + elen q := add_le_add le_rfl ((norm_fst_le q).trans (norm_le_elen q))
      have h2 : dd + |q.2| ≤ dd + elen q := add_le_add le_rfl ((norm_snd_le q).trans (norm_le_elen q))
      have hpos1 : 0 < dd + |q.1| := add_pos_of_pos_of_nonneg hdd (abs_nonneg _)
      have hpos2 : 0 < dd + |q.2| := add_pos_of_pos_of_nonneg hdd (abs_nonneg _)
      have hposE : 0 < dd + elen q := add_pos_of_pos_of_nonneg hdd (SQG.elen_nonneg q)
      have hinv : ∀ {a b : ℝ}, 0 < a → a ≤ b → b ^ (-(k : ℤ)) ≤ a ^ (-(k : ℤ)) := fun ha hab => by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos ha k) (pow_le_pow_left₀ ha.le hab k)
      rcases le_total |q.2| |q.1| with hle | hle
      · have hnn : 0 ≤ (if |q.1| ≤ |q.2| then (dd + |q.2|) ^ (-(k : ℤ)) else 0) := by
          split_ifs
          · exact zpow_nonneg hpos2.le _
          · exact le_rfl
        simp only [hle, ↓reduceIte]; linarith [hinv hpos1 h1]
      · have hnn : 0 ≤ (if |q.2| ≤ |q.1| then (dd + |q.1|) ^ (-(k : ℤ)) else 0) := by
          split_ifs
          · exact zpow_nonneg hpos1.le _
          · exact le_rfl
        simp only [hle, ↓reduceIte]; linarith [hinv hpos2 h2]
    have hI_L : IntegrableOn (fun q : ℝ × ℝ => (dd + elen q) ^ (-(k : ℤ))) (sqr R) := by
      have hc : Continuous (fun q : ℝ × ℝ => ((dd + elen q) ^ k)⁻¹) :=
        ((continuous_const.add helen_c).pow k).inv₀ fun q =>
          (pow_pos (add_pos_of_pos_of_nonneg hdd (SQG.elen_nonneg q)) k).ne'
      exact (hc.continuousOn.integrableOn_compact hsqr_comp).congr_fun
        (fun q _ => by rw [zpow_neg, zpow_natCast]) hsqr_meas
    let A1 : Set (ℝ × ℝ) := {q | |q.2| ≤ |q.1|}
    let A2 : Set (ℝ × ℝ) := {q | |q.1| ≤ |q.2|}
    have hA1_m : MeasurableSet A1 := measurableSet_le continuous_snd.abs.measurable continuous_fst.abs.measurable
    have hA2_m : MeasurableSet A2 := measurableSet_le continuous_fst.abs.measurable continuous_snd.abs.measurable
    have hf1_c : Continuous (fun q : ℝ × ℝ => (dd + |q.1|) ^ (-(k : ℤ))) := by
      have : (fun q : ℝ × ℝ => (dd + |q.1|) ^ (-(k : ℤ))) = fun q => ((dd + |q.1|) ^ k)⁻¹ := by
        funext q; rw [zpow_neg, zpow_natCast]
      rw [this]; exact ((continuous_const.add continuous_fst.abs).pow k).inv₀ fun q =>
        (pow_pos (add_pos_of_pos_of_nonneg hdd (abs_nonneg _)) k).ne'
    have hf2_c : Continuous (fun q : ℝ × ℝ => (dd + |q.2|) ^ (-(k : ℤ))) := by
      have : (fun q : ℝ × ℝ => (dd + |q.2|) ^ (-(k : ℤ))) = fun q => ((dd + |q.2|) ^ k)⁻¹ := by
        funext q; rw [zpow_neg, zpow_natCast]
      rw [this]; exact ((continuous_const.add continuous_snd.abs).pow k).inv₀ fun q =>
        (pow_pos (add_pos_of_pos_of_nonneg hdd (abs_nonneg _)) k).ne'
    have hI1 : IntegrableOn (fun q : ℝ × ℝ => if |q.2| ≤ |q.1| then (dd + |q.1|) ^ (-(k : ℤ)) else 0) (sqr R) :=
      (hf1_c.continuousOn.integrableOn_compact hsqr_comp).indicator hA1_m |>.congr_fun
        (fun q _ => by simp [indicator, A1]) hsqr_meas
    have hI2 : IntegrableOn (fun q : ℝ × ℝ => if |q.1| ≤ |q.2| then (dd + |q.2|) ^ (-(k : ℤ)) else 0) (sqr R) :=
      (hf2_c.continuousOn.integrableOn_compact hsqr_comp).indicator hA2_m |>.congr_fun
        (fun q _ => by simp [indicator, A2]) hsqr_meas
    have hmono := setIntegral_mono_on hI_L (hI1.add hI2) hsqr_meas hpt
    change (∫ q in sqr R, (dd + elen q) ^ (-(k : ℤ))) ≤
      ∫ q in sqr R, ((if |q.2| ≤ |q.1| then (dd + |q.1|) ^ (-(k : ℤ)) else 0) +
        (if |q.1| ≤ |q.2| then (dd + |q.2|) ^ (-(k : ℤ)) else 0)) at hmono
    rw [integral_add hI1 hI2] at hmono
    -- Both halves equal by swapping coordinates, and each half is `≤ 4 * ∫_0^R (dd + x)^{-(k-1)} dx`
    have hhalf1 : ∫ q in sqr R, (if |q.2| ≤ |q.1| then (dd + |q.1|) ^ (-(k : ℤ)) else 0) ≤
        4 * ∫ x in (0 : ℝ)..R, (dd + x) ^ (-((k - 1 : ℕ) : ℤ)) := by
      have hI1' : IntegrableOn (fun q : ℝ × ℝ => if |q.2| ≤ |q.1| then (dd + |q.1|) ^ (-(k : ℤ)) else 0)
          (Icc (-R) R ×ˢ Icc (-R) R) (volume.prod volume) := by
        rwa [← Measure.volume_eq_prod, ← hsqr_eq]
      rw [hsqr_eq, Measure.volume_eq_prod, setIntegral_prod _ hI1']
      have hinner : ∀ x ∈ Icc (-R) R,
          ∫ y in Icc (-R) R, (if |y| ≤ |x| then (dd + |x|) ^ (-(k : ℤ)) else 0) ≤
            2 * (dd + |x|) ^ (-((k - 1 : ℕ) : ℤ)) := by
        intro x hx
        have hsub : Icc (-|x|) |x| ⊆ Icc (-R) R := by
          have habs : |x| ≤ R := abs_le.2 hx
          exact Icc_subset_Icc (by linarith) habs
        have heq : ∫ y in Icc (-R) R, (if |y| ≤ |x| then (dd + |x|) ^ (-(k : ℤ)) else 0) =
            ∫ y in Icc (-|x|) |x|, (dd + |x|) ^ (-(k : ℤ)) := by
          have hind : (fun y : ℝ => if |y| ≤ |x| then (dd + |x|) ^ (-(k : ℤ)) else 0) =
              (Icc (-|x|) |x|).indicator (fun _ => (dd + |x|) ^ (-(k : ℤ))) := by
            funext y; simp [indicator, abs_le]
          rw [hind, setIntegral_indicator measurableSet_Icc, inter_eq_self_of_subset_right hsub]
        rw [heq, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith [abs_nonneg x])]
        have h2x : |x| - -|x| = 2 * |x| := by ring
        rw [h2x]
        have hpos : 0 < dd + |x| := add_pos_of_pos_of_nonneg hdd (abs_nonneg _)
        have hstep : 2 * |x| * (dd + |x|) ^ (-(k : ℤ)) ≤ 2 * (dd + |x|) * (dd + |x|) ^ (-(k : ℤ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (zpow_nonneg hpos.le _)
        refine hstep.trans_eq ?_
        rw [mul_assoc, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
        conv_lhs => rw [hk1, pow_succ']
        field_simp [hpos.ne']
      have hint_L : IntegrableOn (fun x => ∫ y in Icc (-R) R,
          if |y| ≤ |x| then (dd + |x|) ^ (-(k : ℤ)) else 0) (Icc (-R) R) := by
        have hI1p : Integrable (fun q : ℝ × ℝ => if |q.2| ≤ |q.1| then (dd + |q.1|) ^ (-(k : ℤ)) else 0)
            ((volume.restrict (Icc (-R) R)).prod (volume.restrict (Icc (-R) R))) := by
          rwa [Measure.prod_restrict]
        exact hI1p.integral_prod_left
      have hcR : Continuous (fun x : ℝ => 2 * (dd + |x|) ^ (-((k - 1 : ℕ) : ℤ))) := by
        have : (fun x : ℝ => 2 * (dd + |x|) ^ (-((k - 1 : ℕ) : ℤ))) =
            fun x => 2 * ((dd + |x|) ^ (k - 1))⁻¹ := by
          funext x; rw [zpow_neg, zpow_natCast]
        rw [this]
        exact continuous_const.mul (((continuous_const.add continuous_abs).pow (k - 1)).inv₀
          fun x => (pow_pos (add_pos_of_pos_of_nonneg hdd (abs_nonneg x)) _).ne')
      have hm1 := setIntegral_mono_on hint_L (hcR.continuousOn.integrableOn_compact isCompact_Icc)
        measurableSet_Icc hinner
      refine hm1.trans_eq ?_
      rw [integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
        ← intervalIntegral.integral_add_adjacent_intervals
          (a := -R) (b := 0) (c := R)
          ((hcR.div_const 2).congr (fun x => by simp) |>.intervalIntegrable (-R) 0)
          ((hcR.div_const 2).congr (fun x => by simp) |>.intervalIntegrable 0 R)]
      have heven : ∫ x in (-R)..0, (dd + |x|) ^ (-((k - 1 : ℕ) : ℤ)) =
          ∫ x in (0 : ℝ)..R, (dd + |x|) ^ (-((k - 1 : ℕ) : ℤ)) := by
        have hneg := intervalIntegral.integral_comp_neg (f := fun x => (dd + |x|) ^ (-((k - 1 : ℕ) : ℤ)))
          (a := -R) (b := 0)
        simp only [neg_zero, neg_neg, abs_neg] at hneg
        exact hneg
      rw [heven]
      have hpos_int : ∫ x in (0 : ℝ)..R, (dd + |x|) ^ (-((k - 1 : ℕ) : ℤ)) =
          ∫ x in (0 : ℝ)..R, (dd + x) ^ (-((k - 1 : ℕ) : ℤ)) :=
        intervalIntegral.integral_congr fun x hx => by
          rw [uIcc_of_le hR.le] at hx; rw [abs_of_nonneg hx.1]
      rw [hpos_int]; ring
    have hhalf2 : ∫ q in sqr R, (if |q.1| ≤ |q.2| then (dd + |q.2|) ^ (-(k : ℤ)) else 0) =
        ∫ q in sqr R, (if |q.2| ≤ |q.1| then (dd + |q.1|) ^ (-(k : ℤ)) else 0) := by
      rw [hsqr_eq, Measure.volume_eq_prod, ← setIntegral_prod_swap]
      rfl
    linarith
  constructor
  · -- `n = 0`, `k = 2`: `8 * ∫_0^R (dd + x)⁻¹ dx = 8 * log (1 + R / dd) ≤ 16 * (1 + max (log (R / dd)) 0)`
    have h1 := h1D_dom 2 le_rfl
    have heval : ∫ x in (0 : ℝ)..R, (dd + x) ^ (-(1 : ℤ)) = log ((dd + R) / dd) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R)
        (f := fun x => log (dd + x)) (f' := fun x => (dd + x) ^ (-(1 : ℤ)))
        (fun x hx => by
          rw [uIcc_of_le hR.le] at hx
          have hpos : dd + x ≠ 0 := by linarith [hx.1]
          have hd := ((hasDerivAt_id x).const_add dd).log hpos
          simpa [zpow_neg_one, one_div] using hd)
        (by
          have hc : ContinuousOn (fun x => (dd + x)⁻¹) (uIcc 0 R) :=
            (continuous_const.add continuous_id).continuousOn.inv₀ fun x hx => by
              rw [uIcc_of_le hR.le] at hx; exact (add_pos_of_pos_of_nonneg hdd hx.1).ne'
          exact (hc.congr fun x _ => zpow_neg_one (dd + x)).intervalIntegrable)
      rw [hftc, add_zero, Real.log_div (by positivity) hdd.ne']
    rw [show (2 - 1 : ℕ) = 1 from rfl, Nat.cast_one, heval] at h1
    have hlog_le : log ((dd + R) / dd) ≤ 2 * (1 + max (log (R / dd)) 0) := by
      have h2 : (dd + R) / dd ≤ 2 * max (R / dd) 1 := by
        rw [add_div, div_self hdd.ne']
        linarith [le_max_left (R / dd) 1, le_max_right (R / dd) 1]
      have hlog2 : log 2 ≤ 1 := by
        have := Real.log_le_log (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ exp 1)
        rwa [Real.log_exp] at this
      calc log ((dd + R) / dd) ≤ log (2 * max (R / dd) 1) :=
            Real.log_le_log (by positivity) h2
        _ = log 2 + log (max (R / dd) 1) :=
            Real.log_mul (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne'
        _ ≤ 1 + max (log (R / dd)) 0 := by
            have hmax : log (max (R / dd) 1) = max (log (R / dd)) 0 := by
              rcases le_total (R / dd) 1 with hle | hle
              · rw [max_eq_right hle, Real.log_one, max_eq_right (Real.log_nonpos (by positivity) hle)]
              · rw [max_eq_left hle, max_eq_left (Real.log_nonneg hle)]
            linarith
        _ ≤ 2 * (1 + max (log (R / dd)) 0) := by linarith [le_max_right (log (R / dd)) 0]
    linarith
  · -- `n ≥ 1`, `k = n + 2`: `8 * ∫_0^R (dd + x)^{-(n+1)} dx = 8/n * (dd^{-n} - (dd + R)^{-n}) ≤ 16 / dd^n`
    intro n hn
    have h1 := h1D_dom (n + 2) (by omega)
    have hsub : n + 2 - 1 = n + 1 := by omega
    rw [hsub] at h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    have heval : ∫ x in (0 : ℝ)..R, (dd + x) ^ (-((n + 1 : ℕ) : ℤ)) =
        (n : ℝ)⁻¹ * (dd ^ (-(n : ℤ)) - (dd + R) ^ (-(n : ℤ))) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R)
        (f := fun x => -((n : ℝ)⁻¹ * (dd + x) ^ (-(n : ℤ))))
        (f' := fun x => (dd + x) ^ (-((n + 1 : ℕ) : ℤ)))
        (fun x hx => by
          rw [uIcc_of_le hR.le] at hx
          have hpos : dd + x ≠ 0 := (add_pos_of_pos_of_nonneg hdd hx.1).ne'
          have hd1 := (hasDerivAt_zpow (-(n : ℤ)) (dd + x) (Or.inl hpos)).comp x ((hasDerivAt_id x).const_add dd)
          have hd2 := (hd1.const_mul (n : ℝ)⁻¹).neg
          refine hd2.congr_deriv ?_
          have hexp : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [hexp]
          simp only [Int.cast_neg, Int.cast_natCast, mul_one]
          field_simp [hn_pos.ne'])
        (by
          have hc : ContinuousOn (fun x => ((dd + x) ^ (n + 1))⁻¹) (uIcc 0 R) :=
            (((continuous_const.add continuous_id).pow (n + 1)).continuousOn).inv₀ fun x hx => by
              rw [uIcc_of_le hR.le] at hx
              exact (pow_pos (add_pos_of_pos_of_nonneg hdd hx.1) _).ne'
          exact (hc.congr fun x _ => by rw [zpow_neg, zpow_natCast]).intervalIntegrable)
      rw [hftc, add_zero]; ring
    rw [heval] at h1
    have hle : (n : ℝ)⁻¹ * (dd ^ (-(n : ℤ)) - (dd + R) ^ (-(n : ℤ))) ≤ 1 / dd ^ n := by
      have hinv1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
      have hnn : 0 ≤ (dd + R) ^ (-(n : ℤ)) := zpow_nonneg (by linarith) _
      have hdd_nn : 0 ≤ dd ^ (-(n : ℤ)) := zpow_nonneg hdd.le _
      calc (n : ℝ)⁻¹ * (dd ^ (-(n : ℤ)) - (dd + R) ^ (-(n : ℤ)))
          ≤ (n : ℝ)⁻¹ * dd ^ (-(n : ℤ)) := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hn_pos.le)
        _ ≤ 1 * dd ^ (-(n : ℤ)) := mul_le_mul_of_nonneg_right hinv1 hdd_nn
        _ = 1 / dd ^ n := by rw [one_mul, zpow_neg, zpow_natCast, one_div]
    calc ∫ q in sqr R, (dd + elen q) ^ (-((n + 2 : ℕ) : ℤ))
        ≤ 8 * ((n : ℝ)⁻¹ * (dd ^ (-(n : ℤ)) - (dd + R) ^ (-(n : ℤ)))) := h1
      _ ≤ 8 * (1 / dd ^ n) := mul_le_mul_of_nonneg_left hle (by norm_num)
      _ ≤ 16 / dd ^ n := by
        have : 0 ≤ 1 / dd ^ n := by positivity
        linarith [show 8 * (1 / dd ^ n) = 8 / dd ^ n by ring, show 16 / dd ^ n = 2 * (8 / dd ^ n) by ring]

/-- **Main Gevrey/log derivative bound for `farXY`** (`sqg.tex` lines 887–889):
there is a universal `C_f ≥ 1` (depending only on `ϱ`) such that for `0 < δ ≤ 1`, `0 < dd`,
`δ * dd < 1 / 8`, and any smooth periodic `f` with `|f y| ≤ B` on `cell`:
* `‖farXY ϱ F t dd f p‖ ≤ B * C_f * (1 + |log (δ * dd)|)`,
* `‖iteratedFDeriv ℝ n (farXY ϱ F t dd f) p‖ ≤ B * C_f^(n+1) * (n!)² / dd^n` for `n ≥ 1`. -/
theorem farXY_gevrey_bound (ϱ : GevreyBump) :
    ∃ C_f : ℝ, 1 ≤ C_f ∧ ∀ (lv : Level) (F : ℝ → Mat2) (t : ℝ) {dd B : ℝ},
      0 < F t 0 0 ^ 2 + F t 1 0 ^ 2 → 0 < lv.delta F t → lv.delta F t ≤ 1 →
      0 < dd → dd ≤ 1 → lv.delta F t * dd < 1 / 8 → 0 ≤ B →
      ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → Periodic2 f → (∀ y ∈ cell, |f y| ≤ B) →
      ContDiff ℝ ∞ (lv.farXY ϱ F t dd f) ∧
      (∀ p, ‖lv.farXY ϱ F t dd f p‖ ≤ B * C_f * (1 + |log (lv.delta F t * dd)|)) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ p, ‖iteratedFDeriv ℝ n (lv.farXY ϱ F t dd f) p‖ ≤
        B * C_f ^ (n + 1) * (n.factorial : ℝ) ^ 2 / dd ^ n) := by
  obtain ⟨Ce, hCe1, hCe⟩ := norm_iteratedFDeriv_euclidFar_le ϱ
  obtain ⟨Ct, hCt1, hCt⟩ := kernelTail_bound_aux
  set C_f : ℝ := 320 * Ce + 320 * Ct + 32
  refine ⟨C_f, by linarith, fun lv F t dd B hpos hδ_pos hδ_le1 hdd hdd1 hsmall hB f hf hper hfB => ?_⟩
  set c := Frame.e F t 0
  set s := Frame.e F t 1
  set δ := lv.delta F t
  have hcs : c ^ 2 + s ^ 2 = 1 := frame_e_sq_sum hpos
  have hfar_eq : lv.farXY ϱ F t dd f =
      fun p => ∫ y in cell, f y • perRotFarKernel ϱ c s δ dd (δ • mulP (rotMat c s) p - y) :=
    funext (farXY_eq_integral_perRotFarKernel ϱ lv F t hpos hδ_pos hdd hsmall hf hper)
  obtain ⟨hsm, hfd_int⟩ := contDiff_and_iteratedFDeriv_rotConv ϱ hcs hδ_pos hdd hsmall hf.continuous
  rw [hfar_eq]
  -- For any `n` and `p`, bound `‖iteratedFDeriv ℝ n (...) p‖` by `B * ∫_{w ∈ cell} ‖D_h^n(perRotFarKernel (w + δ O h)) 0‖`
  have hgen : ∀ (n : ℕ) (p : ℝ × ℝ),
      ‖iteratedFDeriv ℝ n (fun q => ∫ y in cell, f y • perRotFarKernel ϱ c s δ dd (δ • mulP (rotMat c s) q - y)) p‖ ≤
        B * ((Ce ^ (n + 1) * (n.factorial : ℝ) ^ 2) *
              (∫ q in sqr (8 / δ), (dd + elen q) ^ (-((n + 2 : ℕ) : ℤ))) +
             80 * (2 * Ct) ^ (n + 1) * (n.factorial : ℝ)) := by
    intro n p
    rw [hfd_int n p]
    have hker_sm := perRotFarKernel_contDiff ϱ hcs hδ_pos hdd hsmall
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := δ • mulPCLM (rotMat c s)
    let ψ : ℝ × ℝ → ℝ := fun w => ‖iteratedFDeriv ℝ n (fun h => perRotFarKernel ϱ c s δ dd (w + L h)) 0‖
    have hψ_eq : ∀ y : ℝ × ℝ,
        ‖iteratedFDeriv ℝ n (fun q => perRotFarKernel ϱ c s δ dd (δ • mulP (rotMat c s) q - y)) p‖ =
          ψ (L p - y) := fun y => by
      have h1 : (fun q => perRotFarKernel ϱ c s δ dd (δ • mulP (rotMat c s) q - y)) =
          fun q => perRotFarKernel ϱ c s δ dd ((L p - y) + L (q + (-p))) := by
        funext q
        refine congrArg (perRotFarKernel ϱ c s δ dd) ?_
        show δ • mulP (rotMat c s) q - y = (L p - y) + L (q + (-p))
        rw [map_add, map_neg]
        change δ • mulP (rotMat c s) q - y =
          (δ • mulP (rotMat c s) p - y) + (δ • mulP (rotMat c s) q + -(δ • mulP (rotMat c s) p))
        abel
      rw [h1]
      have hsh := iteratedFDeriv_comp_add_right (𝕜 := ℝ)
        (f := fun h => perRotFarKernel ϱ c s δ dd ((L p - y) + L h)) n (-p) p
      rw [add_neg_cancel] at hsh
      exact congrArg norm hsh
    have hψ_cont : Continuous ψ := by
      have h1 : ∀ w, iteratedFDeriv ℝ n (fun h => perRotFarKernel ϱ c s δ dd (w + L h)) 0 =
          (iteratedFDeriv ℝ n (perRotFarKernel ϱ c s δ dd) w).compContinuousLinearMap fun _ => L := by
        intro w
        have hcomp := L.iteratedFDeriv_comp_right (hker_sm.comp (contDiff_const (c := w).add contDiff_id))
          0 (i := n) (WithTop.coe_le_coe.2 le_top)
        have hsh := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := perRotFarKernel ϱ c s δ dd) n w (0 : ℝ × ℝ)
        rw [add_zero] at hsh
        rw [map_zero] at hcomp
        change iteratedFDeriv ℝ n ((perRotFarKernel ϱ c s δ dd ∘ fun x => w + id x) ∘ ⇑L) 0 = _
        rw [hcomp]
        exact congrArg (fun M => M.compContinuousLinearMap fun _ => L) hsh
      have h2 : Continuous (fun w => (iteratedFDeriv ℝ n (perRotFarKernel ϱ c s δ dd) w).compContinuousLinearMap
          fun _ => L) :=
        (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin n => L)).continuous.comp
          (hker_sm.continuous_iteratedFDeriv (mod_cast le_top))
      exact h2.norm.congr fun w => by simp [ψ, h1 w]
    have hψ_per : Periodic2 ψ := fun a b => by
      have hk := perRotFarKernel_periodic ϱ c s δ dd
      constructor
      · have heq : (fun h => perRotFarKernel ϱ c s δ dd ((a + 2 * π, b) + L h)) =
            fun h => perRotFarKernel ϱ c s δ dd ((a, b) + L h) := by
          funext h
          have hpair : (a + 2 * π, b) + L h = ((a + (L h).1) + 2 * π, b + (L h).2) := by ext <;> simp; ring
          rw [hpair]; exact (hk (a + (L h).1) (b + (L h).2)).1
        exact congrArg (fun g => ‖iteratedFDeriv ℝ n g 0‖) heq
      · have heq : (fun h => perRotFarKernel ϱ c s δ dd ((a, b + 2 * π) + L h)) =
            fun h => perRotFarKernel ϱ c s δ dd ((a, b) + L h) := by
          funext h
          have hpair : (a, b + 2 * π) + L h = (a + (L h).1, (b + (L h).2) + 2 * π) := by ext <;> simp; ring
          rw [hpair]; exact (hk (a + (L h).1) (b + (L h).2)).2
        exact congrArg (fun g => ‖iteratedFDeriv ℝ n g 0‖) heq
    have hstep_norm : ‖∫ y in cell, f y • iteratedFDeriv ℝ n
          (fun q => perRotFarKernel ϱ c s δ dd (δ • mulP (rotMat c s) q - y)) p‖ ≤
        B * ∫ w in cell, ψ w := by
      have h1 := norm_integral_le_integral_norm
        (f := fun y => f y • iteratedFDeriv ℝ n
          (fun q => perRotFarKernel ϱ c s δ dd (δ • mulP (rotMat c s) q - y)) p)
        (μ := volume.restrict cell)
      have hpt : ∀ y ∈ cell,
          ‖f y • iteratedFDeriv ℝ n (fun q => perRotFarKernel ϱ c s δ dd (δ • mulP (rotMat c s) q - y)) p‖ ≤
            B * ψ (L p - y) := fun y hy => by
        rw [norm_smul, Real.norm_eq_abs, hψ_eq y]
        exact mul_le_mul_of_nonneg_right (hfB y hy) (norm_nonneg _)
      have hint_L : IntegrableOn (fun y => ‖f y • iteratedFDeriv ℝ n
          (fun q => perRotFarKernel ϱ c s δ dd (δ • mulP (rotMat c s) q - y)) p‖) cell := by
        refine ((hf.continuous.abs.mul (hψ_cont.comp (continuous_const (y := L p).sub continuous_id))).continuousOn.integrableOn_compact
          Repr.isCompact_cell).congr_fun (fun y _ => ?_) Repr.measurableSet_cell
        rw [norm_smul, Real.norm_eq_abs, hψ_eq y]; rfl
      have hint_R : IntegrableOn (fun y => B * ψ (L p - y)) cell :=
        (continuous_const.mul (hψ_cont.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
          Repr.isCompact_cell
      have hm := h1.trans (setIntegral_mono_on hint_L hint_R Repr.measurableSet_cell hpt)
      rw [integral_const_mul] at hm
      -- Shift `y ↦ L p - y` by periodicity of `ψ`
      have hcell_neg : Neg.neg ⁻¹' cell = cell := by
        ext ⟨x, y⟩; simp only [mem_preimage, cell, mem_prod, mem_Icc, Prod.fst_neg, Prod.snd_neg]
        constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hneg := (Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))).setIntegral_preimage_emb
        (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding (fun y => ψ (L p - y)) cell
      rw [hcell_neg] at hneg
      have hsh := (Repr.integral_cell_shift hψ_per (L p)
        ((hψ_cont.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact Repr.isCompact_cell)).2
      have heq_int : ∫ y in cell, ψ (L p - y) = ∫ w in cell, ψ w := by
        rw [← hneg]
        refine (setIntegral_congr_fun Repr.measurableSet_cell fun y _ => ?_).trans hsh.symm
        simp [sub_eq_add_neg]
      rwa [heq_int] at hm
    refine hstep_norm.trans (mul_le_mul_of_nonneg_left ?_ hB)
    -- Bound `ψ w` for `w ∈ cell` using the exact formula on `(-3π/2, 3π/2)²`
    have hψ_bd : ∀ w ∈ cell, ψ w ≤
        (δ ^ 2)⁻¹ * (Ce ^ (n + 1) * (n.factorial : ℝ) ^ 2 / (dd + elen (δ⁻¹ • mulP (rotMat c s).transpose w)) ^ (n + 2)) +
        2 * (2 * Ct) ^ (n + 1) * (n.factorial : ℝ) := by
      intro w hw
      have hev : (fun h => perRotFarKernel ϱ c s δ dd (w + L h)) =ᶠ[𝓝 (0 : ℝ × ℝ)]
          fun h => (δ ^ 2)⁻¹ • euclidFar ϱ dd (δ⁻¹ • mulP (rotMat c s).transpose w + h) +
            mulP (rotMat c s).transpose (kernelTail (w + L h)) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) (by positivity : (0 : ℝ) < π / 8)] with h hh
        rw [Metric.mem_ball, dist_zero_right] at hh
        have hLh : ‖L h‖ ≤ 2 * ‖h‖ := by
          calc ‖L h‖ ≤ ‖L‖ * ‖h‖ := L.le_opNorm h
            _ ≤ 2 * ‖h‖ := by
                gcongr
                calc ‖L‖ = |δ| * ‖mulPCLM (rotMat c s)‖ := norm_smul δ _
                  _ ≤ 1 * 2 := mul_le_mul (by rwa [abs_of_pos hδ_pos]) (norm_mulPCLM_rotMat_le hcs) (norm_nonneg _) zero_le_one
                  _ = 2 := one_mul 2
        have hw1 : |(w + L h).1| < 3 * π / 2 := by
          have hLh1 : |(L h).1| ≤ 2 * ‖h‖ := (norm_fst_le (L h)).trans hLh
          have hw1' : |w.1| ≤ π := abs_le.2 hw.1
          change |w.1 + (L h).1| < 3 * π / 2
          exact (abs_add_le _ _).trans_lt (by linarith [pi_pos])
        have hw2 : |(w + L h).2| < 3 * π / 2 := by
          have hLh2 : |(L h).2| ≤ 2 * ‖h‖ := (norm_snd_le (L h)).trans hLh
          have hw2' : |w.2| ≤ π := abs_le.2 hw.2
          change |w.2 + (L h).2| < 3 * π / 2
          exact (abs_add_le _ _).trans_lt (by linarith [pi_pos])
        rw [perRotFarKernel_eq_on_bigSquare ϱ hcs hδ_pos hdd hsmall hw1 hw2]
        congr 2
        rw [← mulPCLM_apply, map_add, smul_add, mulPCLM_apply]
        refine congrArg (euclidFar ϱ dd) (congrArg (δ⁻¹ • mulP (rotMat c s).transpose w + ·) ?_)
        show δ⁻¹ • mulP (rotMat c s).transpose (δ • mulP (rotMat c s) h) = h
        rw [← mulPCLM_apply, map_smul, mulPCLM_apply, mulP_rotMat_transpose_mulP hcs h, inv_smul_smul₀ hδ_pos.ne']
      have hfd_add : iteratedFDeriv ℝ n (fun h => perRotFarKernel ϱ c s δ dd (w + L h)) 0 =
          (δ ^ 2)⁻¹ • iteratedFDeriv ℝ n (euclidFar ϱ dd) (δ⁻¹ • mulP (rotMat c s).transpose w) +
          (mulPCLM (rotMat c s).transpose).compContinuousMultilinearMap
            ((iteratedFDeriv ℝ n kernelTail w).compContinuousLinearMap fun _ => L) := by
        rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds]
        have hcd1 : ContDiffAt ℝ n (fun h => (δ ^ 2)⁻¹ •
            euclidFar ϱ dd (δ⁻¹ • mulP (rotMat c s).transpose w + h)) 0 :=
          (((euclidFar_contDiff ϱ hdd).comp (contDiff_const.add contDiff_id)).const_smul _).contDiffAt.of_le
            (mod_cast le_top)
        have hkt_at : ContDiffAt ℝ ∞ kernelTail w :=
          kernelTail_contDiffOn.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
            ⟨⟨by linarith [hw.1.1, pi_pos], by linarith [hw.1.2, pi_pos]⟩,
             ⟨by linarith [hw.2.1, pi_pos], by linarith [hw.2.2, pi_pos]⟩⟩)
        have hkt_comp0 : ContDiffAt ℝ ∞ (fun h => kernelTail (w + L h)) 0 := by
          have hkt0 : ContDiffAt ℝ ∞ kernelTail ((fun h => w + L h) 0) := by
            simpa [map_zero, add_zero] using hkt_at
          exact hkt0.comp (0 : ℝ × ℝ) (contDiff_const.add L.contDiff).contDiffAt
        have hcd2 : ContDiffAt ℝ n (fun h => mulP (rotMat c s).transpose (kernelTail (w + L h))) 0 :=
          ((mulPCLM (rotMat c s).transpose).contDiff.contDiffAt.comp 0 hkt_comp0).of_le (mod_cast le_top)
        change iteratedFDeriv ℝ n ((fun h => (δ ^ 2)⁻¹ •
            euclidFar ϱ dd (δ⁻¹ • mulP (rotMat c s).transpose w + h)) +
          fun h => mulP (rotMat c s).transpose (kernelTail (w + L h))) 0 = _
        rw [iteratedFDeriv_add_apply hcd1 hcd2]
        congr 1
        · have hcd_ef : ContDiffAt ℝ n (fun h =>
              euclidFar ϱ dd (δ⁻¹ • mulP (rotMat c s).transpose w + h)) 0 :=
            ((euclidFar_contDiff ϱ hdd).comp (contDiff_const.add contDiff_id)).contDiffAt.of_le
              (WithTop.coe_le_coe.2 le_top)
          change iteratedFDeriv ℝ n ((δ ^ 2)⁻¹ • fun h =>
              euclidFar ϱ dd (δ⁻¹ • mulP (rotMat c s).transpose w + h)) 0 = _
          rw [iteratedFDeriv_const_smul_apply hcd_ef]
          congr 1
          simpa [add_zero] using iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := euclidFar ϱ dd) n
            (δ⁻¹ • mulP (rotMat c s).transpose w) (0 : ℝ × ℝ)
        · have hcomp1 := (mulPCLM (rotMat c s).transpose).iteratedFDeriv_comp_left
            hkt_comp0 (i := n) (WithTop.coe_le_coe.2 le_top)
          have hcomp2 := (rotScaleCLE hcs hδ_pos).iteratedFDeriv_comp_right
            (fun h => kernelTail (w + h)) 0 n
          rw [rotScaleCLE_toCLM hcs hδ_pos] at hcomp2
          have he0 : (rotScaleCLE hcs hδ_pos) 0 = 0 := map_zero _
          rw [he0] at hcomp2
          have hsh : iteratedFDeriv ℝ n (fun h => kernelTail (w + h)) 0 = iteratedFDeriv ℝ n kernelTail w := by
            simpa [add_zero] using iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := kernelTail) n w (0 : ℝ × ℝ)
          rw [hsh] at hcomp2
          have hf_eq : (fun h => kernelTail (w + L h)) =
              (fun h => kernelTail (w + h)) ∘ ⇑(rotScaleCLE hcs hδ_pos) :=
            funext fun h => rfl
          have hgoal_eq : (fun h => mulP (rotMat c s).transpose (kernelTail (w + L h))) =
              (mulPCLM (rotMat c s).transpose) ∘ (fun h => kernelTail (w + L h)) :=
            funext fun h => rfl
          rw [hgoal_eq, hcomp1, hf_eq, hcomp2]
      show ‖iteratedFDeriv ℝ n (fun h => perRotFarKernel ϱ c s δ dd (w + L h)) 0‖ ≤ _
      rw [hfd_add]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hCe dd hdd n _) (by positivity)
      · have hnormO : ‖mulPCLM (rotMat c s).transpose‖ ≤ 2 := norm_mulPCLM_rotMat_transpose_le hcs
        have hnormL : ‖L‖ ≤ 2 := by
          calc ‖L‖ = |δ| * ‖mulPCLM (rotMat c s)‖ := norm_smul δ _
            _ ≤ 1 * 2 := mul_le_mul (by rwa [abs_of_pos hδ_pos]) (norm_mulPCLM_rotMat_le hcs) (norm_nonneg _) zero_le_one
            _ = 2 := one_mul 2
        have hw4 : ‖w‖ < 4 := (norm_le_pi_of_mem_cell hw).trans_lt pi_lt_four
        calc ‖(mulPCLM (rotMat c s).transpose).compContinuousMultilinearMap
              ((iteratedFDeriv ℝ n kernelTail w).compContinuousLinearMap fun _ => L)‖
            ≤ ‖mulPCLM (rotMat c s).transpose‖ *
              ‖(iteratedFDeriv ℝ n kernelTail w).compContinuousLinearMap fun _ => L‖ :=
              ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
          _ ≤ 2 * (‖iteratedFDeriv ℝ n kernelTail w‖ * ∏ _i : Fin n, ‖L‖) :=
              mul_le_mul hnormO (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
                (norm_nonneg _) (by norm_num)
          _ ≤ 2 * (Ct ^ (n + 1) * (n.factorial : ℝ) * 2 ^ n) := by
              gcongr
              · exact hCt n w hw4
              · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                exact pow_le_pow_left₀ (norm_nonneg _) hnormL n
          _ ≤ 2 * (2 * Ct) ^ (n + 1) * (n.factorial : ℝ) := by
              rw [mul_pow]
              have h2n : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
              have hCnn : 0 ≤ Ct ^ (n + 1) * (n.factorial : ℝ) :=
                mul_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
              calc 2 * (Ct ^ (n + 1) * (n.factorial : ℝ) * 2 ^ n)
                  = 2 * ((Ct ^ (n + 1) * (n.factorial : ℝ)) * 2 ^ n) := rfl
                _ ≤ 2 * ((Ct ^ (n + 1) * (n.factorial : ℝ)) * 2 ^ (n + 1)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2n hCnn) (by norm_num)
                _ = 2 * (2 ^ (n + 1) * Ct ^ (n + 1)) * (n.factorial : ℝ) := by ring
    -- Integrate `hψ_bd` over `cell` and change variable `q = δ⁻¹ Oᵗ w`!
    have hint_R1 : IntegrableOn (fun w : ℝ × ℝ =>
        (δ ^ 2)⁻¹ * (Ce ^ (n + 1) * (n.factorial : ℝ) ^ 2 /
          (dd + elen (δ⁻¹ • mulP (rotMat c s).transpose w)) ^ (n + 2))) cell := by
      have helen_c : Continuous elen := by unfold elen; fun_prop
      have hc : Continuous (fun w : ℝ × ℝ =>
          (δ ^ 2)⁻¹ * (Ce ^ (n + 1) * (n.factorial : ℝ) ^ 2 /
            (dd + elen (δ⁻¹ • mulP (rotMat c s).transpose w)) ^ (n + 2))) :=
        continuous_const.mul (continuous_const.div
          ((continuous_const.add (helen_c.comp ((mulPCLM (rotMat c s).transpose).continuous.const_smul δ⁻¹))).pow (n + 2))
          fun w => (pow_pos (add_pos_of_pos_of_nonneg hdd
            (SQG.elen_nonneg (δ⁻¹ • mulP (rotMat c s).transpose w))) (n + 2)).ne')
      exact hc.continuousOn.integrableOn_compact Repr.isCompact_cell
    have hint_R2 : IntegrableOn (fun _ : ℝ × ℝ => 2 * (2 * Ct) ^ (n + 1) * (n.factorial : ℝ)) cell :=
      continuousOn_const.integrableOn_compact Repr.isCompact_cell
    have hmono_cell := setIntegral_mono_on (hψ_cont.continuousOn.integrableOn_compact Repr.isCompact_cell)
      (hint_R1.add hint_R2) Repr.measurableSet_cell hψ_bd
    change (∫ w in cell, ψ w) ≤
      ∫ w in cell, ((δ ^ 2)⁻¹ * (Ce ^ (n + 1) * (n.factorial : ℝ) ^ 2 /
          (dd + elen (δ⁻¹ • mulP (rotMat c s).transpose w)) ^ (n + 2)) +
        2 * (2 * Ct) ^ (n + 1) * (n.factorial : ℝ)) at hmono_cell
    rw [integral_add hint_R1 hint_R2, setIntegral_const, smul_eq_mul] at hmono_cell
    have hvol_cell : volume.real cell ≤ 40 := by
      have h1 : volume.real cell = (2 * π) ^ 2 := by
        rw [show cell = Icc (-π) π ×ˢ Icc (-π) π from rfl, Measure.real, Measure.volume_eq_prod,
          Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [pi_pos])]
        ring
      rw [h1]; nlinarith [pi_lt_d2, pi_pos]
    have hterm2_cell : volume.real cell * (2 * (2 * Ct) ^ (n + 1) * (n.factorial : ℝ)) ≤
        80 * (2 * Ct) ^ (n + 1) * (n.factorial : ℝ) := by
      have hnn : 0 ≤ 2 * (2 * Ct) ^ (n + 1) * (n.factorial : ℝ) := by positivity
      calc volume.real cell * (2 * (2 * Ct) ^ (n + 1) * (n.factorial : ℝ))
          ≤ 40 * (2 * (2 * Ct) ^ (n + 1) * (n.factorial : ℝ)) := mul_le_mul_of_nonneg_right hvol_cell hnn
        _ = 80 * (2 * Ct) ^ (n + 1) * (n.factorial : ℝ) := by ring
    -- Change variable `w = lv.chart F t q` using `integral_chart_image`!
    have hterm1_cell : ∫ w in cell, (δ ^ 2)⁻¹ * (Ce ^ (n + 1) * (n.factorial : ℝ) ^ 2 /
          (dd + elen (δ⁻¹ • mulP (rotMat c s).transpose w)) ^ (n + 2)) ≤
        Ce ^ (n + 1) * (n.factorial : ℝ) ^ 2 *
          ∫ q in sqr (8 / δ), (dd + elen q) ^ (-((n + 2 : ℕ) : ℤ)) := by
      have hpull : (fun w : ℝ × ℝ => (δ ^ 2)⁻¹ * (Ce ^ (n + 1) * (n.factorial : ℝ) ^ 2 /
            (dd + elen (δ⁻¹ • mulP (rotMat c s).transpose w)) ^ (n + 2))) =
          fun w => (Ce ^ (n + 1) * (n.factorial : ℝ) ^ 2) *
            ((δ ^ 2)⁻¹ * (dd + elen (lv.chartInv F t w)) ^ (-((n + 2 : ℕ) : ℤ))) := by
        funext w
        rw [zpow_neg, zpow_natCast]
        have hci : lv.chartInv F t w = δ⁻¹ • mulP (rotMat c s).transpose w := rfl
        rw [hci]; ring
      rw [hpull, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [integral_const_mul]
      set S_pre : Set (ℝ × ℝ) := lv.chart F t ⁻¹' cell
      have hS_meas : MeasurableSet S_pre :=
        (chartCLM lv F t).continuous.measurable Repr.measurableSet_cell
      have hS_img : lv.chart F t '' S_pre = cell := by
        ext w; constructor
        · rintro ⟨q, hq, rfl⟩; exact hq
        · intro hw; exact ⟨lv.chartInv F t w, by simpa [S_pre, chart_chartInv hpos hδ_pos.ne'] using hw,
            chart_chartInv hpos hδ_pos.ne' w⟩
      have hchg := integral_chart_image hpos hδ_pos hS_meas
        (fun w => (dd + elen (lv.chartInv F t w)) ^ (-((n + 2 : ℕ) : ℤ)))
      rw [hS_img] at hchg
      rw [hchg, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hδ_pos.ne'), one_mul]
      have hcongr_q : ∫ q in S_pre, (dd + elen (lv.chartInv F t (lv.chart F t q))) ^ (-((n + 2 : ℕ) : ℤ)) =
          ∫ q in S_pre, (dd + elen q) ^ (-((n + 2 : ℕ) : ℤ)) :=
        setIntegral_congr_fun hS_meas fun q _ => by rw [chartInv_chart hpos hδ_pos.ne' q]
      rw [hcongr_q]
      have hpre_sub : S_pre ⊆ sqr (8 / δ) := by
        intro q hq
        have heq_elen : elen (lv.chart F t q) = δ * elen q := elen_chart hpos hδ_pos.le q
        have h1 : elen (lv.chart F t q) ≤ 2 * π := by
          have := elen_le (lv.chart F t q)
          have := norm_le_pi_of_mem_cell hq
          linarith
        have h2 : δ * ‖q‖ ≤ 8 := by
          calc δ * ‖q‖ ≤ δ * elen q := mul_le_mul_of_nonneg_left (norm_le_elen q) hδ_pos.le
            _ = elen (lv.chart F t q) := heq_elen.symm
            _ ≤ 2 * π := h1
            _ ≤ 8 := by linarith [pi_lt_d2]
        have hnorm_q : ‖q‖ ≤ 8 / δ := (le_div_iff₀ hδ_pos).2 (by linarith)
        exact ⟨(norm_fst_le q).trans hnorm_q, (norm_snd_le q).trans hnorm_q⟩
      have hsqr_comp : IsCompact (sqr (8 / δ)) := by
        rw [show sqr (8 / δ) = Icc (-(8 / δ)) (8 / δ) ×ˢ Icc (-(8 / δ)) (8 / δ) by
          ext ⟨x, y⟩; simp only [sqr, mem_ofPred_eq, abs_le, mem_prod, mem_Icc]]
        exact isCompact_Icc.prod isCompact_Icc
      have helen_c : Continuous elen := by unfold elen; fun_prop
      have hint_sqr : IntegrableOn (fun q : ℝ × ℝ => (dd + elen q) ^ (-((n + 2 : ℕ) : ℤ))) (sqr (8 / δ)) := by
        have hc : Continuous (fun q : ℝ × ℝ => ((dd + elen q) ^ (n + 2))⁻¹) :=
          ((continuous_const.add helen_c).pow (n + 2)).inv₀ fun q =>
            (pow_pos (add_pos_of_pos_of_nonneg hdd (SQG.elen_nonneg q)) _).ne'
        exact (hc.continuousOn.integrableOn_compact hsqr_comp).congr_fun
          (fun q _ => by rw [zpow_neg, zpow_natCast])
          (by rw [show sqr (8 / δ) = Icc (-(8 / δ)) (8 / δ) ×ˢ Icc (-(8 / δ)) (8 / δ) by
            ext ⟨x, y⟩; simp only [sqr, mem_ofPred_eq, abs_le, mem_prod, mem_Icc]]; exact measurableSet_Icc.prod measurableSet_Icc)
      exact setIntegral_mono_set hint_sqr
        (ae_of_all _ fun q => zpow_nonneg (add_pos_of_pos_of_nonneg hdd (SQG.elen_nonneg q)).le _)
        (Eventually.of_forall hpre_sub)
    linarith
  -- Apply `hgen` + `integral_inv_add_elen_pow_le` for `n = 0` and `n ≥ 1`
  obtain ⟨hI0, hIn⟩ := integral_inv_add_elen_pow_le hdd (by positivity : (0 : ℝ) < 8 / δ)
  refine ⟨hsm, ?_, ?_⟩
  · intro p
    have h0 := hgen 0 p
    rw [norm_iteratedFDeriv_zero] at h0
    simp only [zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one,
      Nat.cast_ofNat] at h0
    have hlog8 : max (log ((8 / δ) / dd)) 0 ≤ 3 + |log (δ * dd)| := by
      have hdiv : (8 / δ) / dd = 8 * (δ * dd)⁻¹ := by field_simp [hδ_pos.ne', hdd.ne']
      rw [hdiv, Real.log_mul (by norm_num) (inv_ne_zero (mul_pos hδ_pos hdd).ne'), Real.log_inv]
      have hl8 : log 8 ≤ 3 := by
        have h23 : (8 : ℝ) ≤ exp 3 := by
          have he : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
          calc (8 : ℝ) = 2 ^ 3 := by norm_num
            _ ≤ (exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
            _ = exp 3 := by rw [← exp_natCast_mul]; norm_num
        have := Real.log_le_log (by norm_num) h23
        rwa [Real.log_exp] at this
      exact max_le (by linarith [neg_le_abs (log (δ * dd))]) (by positivity)
    refine h0.trans ?_
    have hbound : Ce * (∫ q in sqr (8 / δ), (dd + elen q) ^ (-2 : ℤ)) + 80 * (2 * Ct) ≤
        C_f * (1 + |log (δ * dd)|) := by
      have h1 : Ce * (∫ q in sqr (8 / δ), (dd + elen q) ^ (-2 : ℤ)) ≤
          Ce * (16 * (4 + |log (δ * dd)|)) := by
        refine mul_le_mul_of_nonneg_left (hI0.trans ?_) (by linarith)
        linarith
      simp only [C_f]
      nlinarith [abs_nonneg (log (δ * dd))]
    calc B * (Ce * (∫ q in sqr (8 / δ), (dd + elen q) ^ (-2 : ℤ)) + 80 * (2 * Ct))
        ≤ B * (C_f * (1 + |log (δ * dd)|)) := mul_le_mul_of_nonneg_left hbound hB
      _ = B * C_f * (1 + |log (δ * dd)|) := by ring
  · intro n hn p
    have h1 := hgen n p
    have h2 := hIn n hn
    refine h1.trans ?_
    have hfac_le : (n.factorial : ℝ) ≤ (n.factorial : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      nlinarith
    have hdd_pow_le1 : dd ^ n ≤ 1 := pow_le_one₀ hdd.le hdd1
    have h1_le_inv : 1 ≤ 1 / dd ^ n := (one_le_div (pow_pos hdd n)).2 hdd_pow_le1
    have h16Ce : 16 * Ce ^ (n + 1) ≤ (16 * Ce) ^ (n + 1) := by
      rw [mul_pow]
      have : (16 : ℝ) ≤ 16 ^ (n + 1) := by
        calc (16 : ℝ) = 16 ^ 1 := (pow_one 16).symm
          _ ≤ 16 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h80Ct : 80 * (2 * Ct) ^ (n + 1) ≤ (160 * Ct) ^ (n + 1) := by
      have : 80 * (2 * Ct) ^ (n + 1) ≤ 80 ^ (n + 1) * (2 * Ct) ^ (n + 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (80 : ℝ) = 80 ^ 1 := (pow_one 80).symm
          _ ≤ 80 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      refine this.trans_eq ?_
      rw [← mul_pow]; congr 1; ring
    have hsum_C : (16 * Ce) ^ (n + 1) + (160 * Ct) ^ (n + 1) ≤ C_f ^ (n + 1) := by
      have hsub1 : 16 * Ce + 160 * Ct ≤ C_f := by simp only [C_f]; linarith
      calc (16 * Ce) ^ (n + 1) + (160 * Ct) ^ (n + 1)
          ≤ ((1 / 2 : ℝ) * C_f) ^ (n + 1) + ((1 / 2 : ℝ) * C_f) ^ (n + 1) :=
            add_le_add
              (pow_le_pow_left₀ (by positivity) (by linarith : 16 * Ce ≤ (1 / 2 : ℝ) * C_f) (n + 1))
              (pow_le_pow_left₀ (by positivity) (by linarith : 160 * Ct ≤ (1 / 2 : ℝ) * C_f) (n + 1))
        _ ≤ C_f ^ (n + 1) := by
            rw [mul_pow, ← two_mul]
            have h2 : (2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := by
              have hle : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
              linarith [pow_one (1 / 2 : ℝ)]
            nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ C_f) (n + 1)]
    have hbound : Ce ^ (n + 1) * (n.factorial : ℝ) ^ 2 *
          (∫ q in sqr (8 / δ), (dd + elen q) ^ (-((n + 2 : ℕ) : ℤ))) +
        80 * (2 * Ct) ^ (n + 1) * (n.factorial : ℝ) ≤
        C_f ^ (n + 1) * (n.factorial : ℝ) ^ 2 / dd ^ n := by
      have ht1 : Ce ^ (n + 1) * (n.factorial : ℝ) ^ 2 *
            (∫ q in sqr (8 / δ), (dd + elen q) ^ (-((n + 2 : ℕ) : ℤ))) ≤
          (16 * Ce) ^ (n + 1) * (n.factorial : ℝ) ^ 2 / dd ^ n := by
        calc Ce ^ (n + 1) * (n.factorial : ℝ) ^ 2 *
              (∫ q in sqr (8 / δ), (dd + elen q) ^ (-((n + 2 : ℕ) : ℤ)))
            ≤ Ce ^ (n + 1) * (n.factorial : ℝ) ^ 2 * (16 / dd ^ n) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (16 * Ce ^ (n + 1)) * (n.factorial : ℝ) ^ 2 / dd ^ n := by ring
          _ ≤ (16 * Ce) ^ (n + 1) * (n.factorial : ℝ) ^ 2 / dd ^ n := by gcongr
      have ht2 : 80 * (2 * Ct) ^ (n + 1) * (n.factorial : ℝ) ≤
          (160 * Ct) ^ (n + 1) * (n.factorial : ℝ) ^ 2 / dd ^ n := by
        calc 80 * (2 * Ct) ^ (n + 1) * (n.factorial : ℝ)
            ≤ (160 * Ct) ^ (n + 1) * (n.factorial : ℝ) ^ 2 :=
              mul_le_mul h80Ct hfac_le (Nat.cast_nonneg _) (by positivity)
          _ = (160 * Ct) ^ (n + 1) * (n.factorial : ℝ) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (160 * Ct) ^ (n + 1) * (n.factorial : ℝ) ^ 2 * (1 / dd ^ n) :=
              mul_le_mul_of_nonneg_left h1_le_inv (by positivity)
          _ = (160 * Ct) ^ (n + 1) * (n.factorial : ℝ) ^ 2 / dd ^ n := by ring
      calc Ce ^ (n + 1) * (n.factorial : ℝ) ^ 2 *
            (∫ q in sqr (8 / δ), (dd + elen q) ^ (-((n + 2 : ℕ) : ℤ))) +
            80 * (2 * Ct) ^ (n + 1) * (n.factorial : ℝ)
          ≤ (16 * Ce) ^ (n + 1) * (n.factorial : ℝ) ^ 2 / dd ^ n +
            (160 * Ct) ^ (n + 1) * (n.factorial : ℝ) ^ 2 / dd ^ n := add_le_add ht1 ht2
        _ = ((16 * Ce) ^ (n + 1) + (160 * Ct) ^ (n + 1)) * (n.factorial : ℝ) ^ 2 / dd ^ n := by ring
        _ ≤ C_f ^ (n + 1) * (n.factorial : ℝ) ^ 2 / dd ^ n := by gcongr
    calc B * (Ce ^ (n + 1) * (n.factorial : ℝ) ^ 2 *
            (∫ q in sqr (8 / δ), (dd + elen q) ^ (-((n + 2 : ℕ) : ℤ))) +
            80 * (2 * Ct) ^ (n + 1) * (n.factorial : ℝ))
        ≤ B * (C_f ^ (n + 1) * (n.factorial : ℝ) ^ 2 / dd ^ n) := mul_le_mul_of_nonneg_left hbound hB
      _ = B * C_f ^ (n + 1) * (n.factorial : ℝ) ^ 2 / dd ^ n := by ring

/-! ### 5. `velOf_sub_Kd_props` (for `Vfirst_ok`) -/

/-- Uniform `C^∞` regularity, periodicity, oddness, and `C^k`-from-`C^0` bounds for
`z ↦ velOf f z - Kd ϱ d f z` (`0 < d < 1 / 8`). Used to prove `Vfirst_ok` cleanly! -/
theorem velOf_sub_Kd_props (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 8) :
    ∃ C_d : ℕ → ℝ, (∀ n, 0 < C_d n) ∧
      ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → Periodic2 f →
        let V : ℝ × ℝ → ℝ × ℝ := fun z => velOf f z - Kd ϱ d f z
        ContDiff ℝ ∞ V ∧ Periodic2 V ∧
        ((∀ z, f (-z) = f z) → ∀ z, V (-z) = -V z) ∧
        ∀ (B : ℝ), 0 ≤ B → (∀ y ∈ cell, |f y| ≤ B) →
          ∀ (n : ℕ) (z : ℝ × ℝ), ‖iteratedFDeriv ℝ n V z‖ ≤ C_d n * B := by
  have hcs : (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 := by norm_num
  have hsmall : (1 : ℝ) * d < 1 / 8 := by linarith
  have hker_sm := perRotFarKernel_contDiff ϱ hcs one_pos hd hsmall
  have hker_per := perRotFarKernel_periodic ϱ 1 0 1 d
  have hker_odd := perRotFarKernel_odd ϱ hcs one_pos hd hsmall
  let C_d : ℕ → ℝ := fun n => (∫ w in cell, ‖iteratedFDeriv ℝ n (perRotFarKernel ϱ 1 0 1 d) w‖) + 1
  refine ⟨C_d, fun n => by
    have : 0 ≤ ∫ w in cell, ‖iteratedFDeriv ℝ n (perRotFarKernel ϱ 1 0 1 d) w‖ :=
      setIntegral_nonneg Repr.measurableSet_cell fun _ _ => norm_nonneg _
    linarith, fun {f} hf hper => ?_⟩
  have hmulI : ∀ z : ℝ × ℝ, (1 : ℝ) • mulP (rotMat 1 0) z = z := fun z => by
    ext <;> simp [mulP, rotMat]
  have hV_eq : (fun z => velOf f z - Kd ϱ d f z) =
      fun z => ∫ y in cell, f y • perRotFarKernel ϱ 1 0 1 d ((1 : ℝ) • mulP (rotMat 1 0) z - y) := by
    funext z; rw [hmulI z]; exact velOf_sub_Kd_eq_integral ϱ hd hd' hf hper z
  obtain ⟨hsm, hfd_int⟩ := contDiff_and_iteratedFDeriv_rotConv ϱ hcs one_pos hd hsmall hf.continuous
  refine ⟨by rwa [hV_eq], ?_, ?_, ?_⟩
  · -- Periodic2
    intro a b
    constructor
    · dsimp only
      rw [velOf_sub_Kd_eq_integral ϱ hd hd' hf hper, velOf_sub_Kd_eq_integral ϱ hd hd' hf hper]
      refine setIntegral_congr_fun Repr.measurableSet_cell fun y _ => ?_
      refine congrArg (f y • ·) ?_
      rw [show (a + 2 * π, b) - y = ((a - y.1) + 2 * π, b - y.2) by ext <;> simp; ring]
      exact (hker_per (a - y.1) (b - y.2)).1
    · dsimp only
      rw [velOf_sub_Kd_eq_integral ϱ hd hd' hf hper, velOf_sub_Kd_eq_integral ϱ hd hd' hf hper]
      refine setIntegral_congr_fun Repr.measurableSet_cell fun y _ => ?_
      refine congrArg (f y • ·) ?_
      rw [show (a, b + 2 * π) - y = (a - y.1, (b - y.2) + 2 * π) by ext <;> simp; ring]
      exact (hker_per (a - y.1) (b - y.2)).2
  · -- Odd when `f` is even
    intro heven z
    dsimp only
    rw [velOf_sub_Kd_eq_integral ϱ hd hd' hf hper (-z), velOf_sub_Kd_eq_integral ϱ hd hd' hf hper z,
      ← integral_neg]
    have hcell_neg : Neg.neg ⁻¹' cell = cell := by
      ext ⟨x, y⟩; simp only [mem_preimage, cell, mem_prod, mem_Icc, Prod.fst_neg, Prod.snd_neg]
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hneg := (Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))).setIntegral_preimage_emb
      (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
      (fun y => f y • perRotFarKernel ϱ 1 0 1 d (-z - y)) cell
    rw [hcell_neg] at hneg
    rw [← hneg]
    refine setIntegral_congr_fun Repr.measurableSet_cell fun y _ => ?_
    rw [heven y, show -z - -y = -(z - y) by abel, hker_odd (z - y), smul_neg]
  · -- `C^n` bound by `C_d n * B`
    intro B hB hfB n z
    rw [hV_eq, hfd_int n z]
    have hfd_shift : ∀ y : ℝ × ℝ,
        iteratedFDeriv ℝ n (fun q => perRotFarKernel ϱ 1 0 1 d ((1 : ℝ) • mulP (rotMat 1 0) q - y)) z =
          iteratedFDeriv ℝ n (perRotFarKernel ϱ 1 0 1 d) (z - y) := fun y => by
      have heq : (fun q => perRotFarKernel ϱ 1 0 1 d ((1 : ℝ) • mulP (rotMat 1 0) q - y)) =
          fun q => perRotFarKernel ϱ 1 0 1 d (q + (-y)) := by
        funext q; rw [hmulI q, sub_eq_add_neg]
      rw [heq]
      simpa [sub_eq_add_neg] using iteratedFDeriv_comp_add_right (f := perRotFarKernel ϱ 1 0 1 d) n (-y) z
    have h1 := norm_integral_le_integral_norm
      (f := fun y => f y • iteratedFDeriv ℝ n
        (fun q => perRotFarKernel ϱ 1 0 1 d ((1 : ℝ) • mulP (rotMat 1 0) q - y)) z)
      (μ := volume.restrict cell)
    have hψ_c : Continuous (fun w => ‖iteratedFDeriv ℝ n (perRotFarKernel ϱ 1 0 1 d) w‖) :=
      (hker_sm.continuous_iteratedFDeriv (mod_cast le_top)).norm
    have hψ_per : Periodic2 (fun w => ‖iteratedFDeriv ℝ n (perRotFarKernel ϱ 1 0 1 d) w‖) := fun a b => by
      have h1' : (fun q => perRotFarKernel ϱ 1 0 1 d (q + (2 * π, 0))) = perRotFarKernel ϱ 1 0 1 d := by
        funext ⟨x, y⟩
        change perRotFarKernel ϱ 1 0 1 d (x + 2 * π, y + 0) = perRotFarKernel ϱ 1 0 1 d (x, y)
        rw [add_zero]; exact (hker_per x y).1
      have h2' : (fun q => perRotFarKernel ϱ 1 0 1 d (q + (0, 2 * π))) = perRotFarKernel ϱ 1 0 1 d := by
        funext ⟨x, y⟩
        change perRotFarKernel ϱ 1 0 1 d (x + 0, y + 2 * π) = perRotFarKernel ϱ 1 0 1 d (x, y)
        rw [add_zero]; exact (hker_per x y).2
      constructor
      · have hsh := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := perRotFarKernel ϱ 1 0 1 d) n (2 * π, 0) (a, b)
        rw [h1'] at hsh
        have heq : ((a, b) + (2 * π, 0) : ℝ × ℝ) = (a + 2 * π, b) := by ext <;> simp
        rw [heq] at hsh
        exact congrArg norm hsh.symm
      · have hsh := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := perRotFarKernel ϱ 1 0 1 d) n (0, 2 * π) (a, b)
        rw [h2'] at hsh
        have heq : ((a, b) + (0, 2 * π) : ℝ × ℝ) = (a, b + 2 * π) := by ext <;> simp
        rw [heq] at hsh
        exact congrArg norm hsh.symm
    have hpt : ∀ y ∈ cell,
        ‖f y • iteratedFDeriv ℝ n (fun q => perRotFarKernel ϱ 1 0 1 d ((1 : ℝ) • mulP (rotMat 1 0) q - y)) z‖ ≤
          B * ‖iteratedFDeriv ℝ n (perRotFarKernel ϱ 1 0 1 d) (z - y)‖ := fun y hy => by
      rw [hfd_shift y, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hfB y hy) (norm_nonneg _)
    have hint_L : IntegrableOn (fun y => ‖f y • iteratedFDeriv ℝ n
        (fun q => perRotFarKernel ϱ 1 0 1 d ((1 : ℝ) • mulP (rotMat 1 0) q - y)) z‖) cell := by
      refine ((hf.continuous.abs.mul (hψ_c.comp (continuous_const (y := z).sub continuous_id))).continuousOn.integrableOn_compact
        Repr.isCompact_cell).congr_fun (fun y _ => ?_) Repr.measurableSet_cell
      rw [hfd_shift y, norm_smul, Real.norm_eq_abs]; rfl
    have hint_R : IntegrableOn (fun y => B * ‖iteratedFDeriv ℝ n (perRotFarKernel ϱ 1 0 1 d) (z - y)‖) cell :=
      (continuous_const.mul (hψ_c.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
        Repr.isCompact_cell
    have hm := h1.trans (setIntegral_mono_on hint_L hint_R Repr.measurableSet_cell hpt)
    rw [integral_const_mul] at hm
    have hcell_neg : Neg.neg ⁻¹' cell = cell := by
      ext ⟨x, y⟩; simp only [mem_preimage, cell, mem_prod, mem_Icc, Prod.fst_neg, Prod.snd_neg]
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hneg := (Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))).setIntegral_preimage_emb
      (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
      (fun y => ‖iteratedFDeriv ℝ n (perRotFarKernel ϱ 1 0 1 d) (z - y)‖) cell
    rw [hcell_neg] at hneg
    have hsh := (Repr.integral_cell_shift hψ_per z
      ((hψ_c.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact Repr.isCompact_cell)).2
    have heq_int : ∫ y in cell, ‖iteratedFDeriv ℝ n (perRotFarKernel ϱ 1 0 1 d) (z - y)‖ =
        ∫ w in cell, ‖iteratedFDeriv ℝ n (perRotFarKernel ϱ 1 0 1 d) w‖ := by
      rw [← hneg]
      refine (setIntegral_congr_fun Repr.measurableSet_cell fun y _ => ?_).trans hsh.symm
      simp [sub_eq_add_neg]
    rw [heq_int] at hm
    refine hm.trans ?_
    simp only [C_d]; nlinarith

/-! ### 6. Joint continuity of `iteratedFDeriv ℝ n (farXY ...)` in `(c, s, δ, p, y)` -/

/-- Joint continuity of `(M, L) ↦ M.compContinuousLinearMap (fun _ : Fin n => L)` at a point,
proved by elementary `n`-step telescoping on `Fin n`. -/
private lemma continuousAt_compContinuousLinearMap_const {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {M : X → E [×n]→L[ℝ] F} {L : X → E →L[ℝ] E} {x₀ : X}
    (hM : ContinuousAt M x₀) (hL : ContinuousAt L x₀) :
    ContinuousAt (fun x => (M x).compContinuousLinearMap fun _ : Fin n => L x) x₀ := by
  -- Norm bound for replacing all `n` copies of `L₁` by `L₂`:
  have htele : ∀ (A : E [×n]→L[ℝ] F) (L₁ L₂ : E →L[ℝ] E),
      ‖A.compContinuousLinearMap (fun _ => L₁) - A.compContinuousLinearMap (fun _ => L₂)‖ ≤
        ‖A‖ * (n : ℝ) * (max ‖L₁‖ ‖L₂‖) ^ (n - 1) * ‖L₁ - L₂‖ := by
    intro A L₁ L₂
    set R : ℝ := max ‖L₁‖ ‖L₂‖
    have hR1 : ‖L₁‖ ≤ R := le_max_left _ _
    have hR2 : ‖L₂‖ ≤ R := le_max_right _ _
    have hRnn : 0 ≤ R := (norm_nonneg _).trans hR1
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
    change ‖A (fun i => L₁ (v i)) - A (fun i => L₂ (v i))‖ ≤ _
    -- Interpolate `w k i := if i.val < k then L₁ (v i) else L₂ (v i)` for `k = 0, ..., n`
    let w : ℕ → (Fin n → E) := fun k i => if i.val < k then L₁ (v i) else L₂ (v i)
    have hstep : ∀ k : Fin n, ‖A (w (k.val + 1)) - A (w k.val)‖ ≤
        ‖A‖ * R ^ (n - 1) * ‖L₁ - L₂‖ * ∏ i : Fin n, ‖v i‖ := by
      intro k
      have hupd1 : w (k.val + 1) = Function.update (w k.val) k (L₁ (v k)) := by
        ext i; by_cases hi : i = k
        · subst hi; simp [w]
        · have hne : i.val ≠ k.val := fun h => hi (Fin.ext h)
          have hiff : (i.val < k.val + 1) ↔ (i.val < k.val) := by omega
          simp [w, Function.update, hi, hiff]
      have hupd2 : w k.val = Function.update (w k.val) k (L₂ (v k)) := by
        ext i; by_cases hi : i = k
        · subst hi; simp [w]
        · simp [w, Function.update, hi]
      have hdiff : A (w (k.val + 1)) - A (w k.val) =
          A (Function.update (w k.val) k ((L₁ - L₂) (v k))) := by
        conv_lhs => rw [hupd1]; arg 2; rw [hupd2]
        rw [← ContinuousMultilinearMap.map_update_sub]
        rfl
      rw [hdiff]
      have hle := A.le_opNorm (Function.update (w k.val) k ((L₁ - L₂) (v k)))
      refine hle.trans ?_
      have hprod : ∏ i : Fin n, ‖Function.update (w k.val) k ((L₁ - L₂) (v k)) i‖ ≤
          R ^ (n - 1) * ‖L₁ - L₂‖ * ∏ i : Fin n, ‖v i‖ := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        rw [← Finset.mul_prod_erase Finset.univ (fun i => ‖v i‖) (Finset.mem_univ k)]
        simp only [Function.update_self]
        have hrest : ∏ i ∈ Finset.univ.erase k, ‖Function.update (w k.val) k ((L₁ - L₂) (v k)) i‖ ≤
            ∏ i ∈ Finset.univ.erase k, (R * ‖v i‖) := by
          gcongr with i hi
          have hne : i ≠ k := Finset.ne_of_mem_erase hi
          rw [Function.update_of_ne hne]
          dsimp only [w]
          split_ifs
          · exact (L₁.le_opNorm (v i)).trans (mul_le_mul_of_nonneg_right hR1 (norm_nonneg _))
          · exact (L₂.le_opNorm (v i)).trans (mul_le_mul_of_nonneg_right hR2 (norm_nonneg _))
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_univ, Fintype.card_fin] at hrest
        have hk_le : ‖(L₁ - L₂) (v k)‖ ≤ ‖L₁ - L₂‖ * ‖v k‖ := (L₁ - L₂).le_opNorm (v k)
        calc ‖(L₁ - L₂) (v k)‖ * ∏ i ∈ Finset.univ.erase k, ‖Function.update (w k.val) k ((L₁ - L₂) (v k)) i‖
            ≤ (‖L₁ - L₂‖ * ‖v k‖) * (R ^ (n - 1) * ∏ i ∈ Finset.univ.erase k, ‖v i‖) :=
              mul_le_mul hk_le hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
          _ = R ^ (n - 1) * ‖L₁ - L₂‖ * (‖v k‖ * ∏ i ∈ Finset.univ.erase k, ‖v i‖) := by ring
      calc ‖A‖ * ∏ i : Fin n, ‖Function.update (w k.val) k ((L₁ - L₂) (v k)) i‖
          ≤ ‖A‖ * (R ^ (n - 1) * ‖L₁ - L₂‖ * ∏ i : Fin n, ‖v i‖) :=
            mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
        _ = ‖A‖ * R ^ (n - 1) * ‖L₁ - L₂‖ * ∏ i : Fin n, ‖v i‖ := by ring
    have htelesc : A (w n) - A (w 0) = ∑ k : Fin n, (A (w (k.val + 1)) - A (w k.val)) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => A (w (k + 1)) - A (w k)) n]
      exact (Finset.sum_range_sub (fun k => A (w k)) n).symm
    have hwn : w n = fun i => L₁ (v i) := by ext i; simp [w, i.isLt]
    have hw0 : w 0 = fun i => L₂ (v i) := by ext i; simp [w]
    rw [← hwn, ← hw0, htelesc]
    calc ‖∑ k : Fin n, (A (w (k.val + 1)) - A (w k.val))‖
        ≤ ∑ k : Fin n, ‖A (w (k.val + 1)) - A (w k.val)‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin n, (‖A‖ * R ^ (n - 1) * ‖L₁ - L₂‖ * ∏ i : Fin n, ‖v i‖) :=
          Finset.sum_le_sum fun k _ => hstep k
      _ = (n : ℝ) * (‖A‖ * R ^ (n - 1) * ‖L₁ - L₂‖ * ∏ i : Fin n, ‖v i‖) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ‖A‖ * (n : ℝ) * R ^ (n - 1) * ‖L₁ - L₂‖ * ∏ i : Fin n, ‖v i‖ := by ring
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  set B : ℝ := ‖L x₀‖ + 1
  have hB : 0 < B := by positivity
  have hB1 : ∀ᶠ x in 𝓝 x₀, ‖L x - L x₀‖ < 1 := by
    have := (Metric.tendsto_nhds.1 hL.tendsto) 1 one_pos
    filter_upwards [this] with x hx; rwa [dist_eq_norm] at hx
  have hM_small : ∀ᶠ x in 𝓝 x₀, ‖M x - M x₀‖ < ε / (2 * (B ^ n + 1)) := by
    have := (Metric.tendsto_nhds.1 hM.tendsto) (ε / (2 * (B ^ n + 1))) (by positivity)
    filter_upwards [this] with x hx; rwa [dist_eq_norm] at hx
  have hL_small : ∀ᶠ x in 𝓝 x₀,
      ‖L x - L x₀‖ < ε / (2 * (‖M x₀‖ * (n : ℝ) * B ^ (n - 1) + 1)) := by
    have := (Metric.tendsto_nhds.1 hL.tendsto)
      (ε / (2 * (‖M x₀‖ * (n : ℝ) * B ^ (n - 1) + 1))) (by positivity)
    filter_upwards [this] with x hx; rwa [dist_eq_norm] at hx
  filter_upwards [hB1, hM_small, hL_small] with x hx1 hxM hxL
  rw [dist_eq_norm]
  have hLx_le : ‖L x‖ ≤ B := by
    have := norm_sub_norm_le (L x) (L x₀); linarith
  have hmax_le : max ‖L x‖ ‖L x₀‖ ≤ B := max_le hLx_le (by linarith)
  have hsplit : (M x).compContinuousLinearMap (fun _ : Fin n => L x) -
      (M x₀).compContinuousLinearMap (fun _ : Fin n => L x₀) =
      (M x - M x₀).compContinuousLinearMap (fun _ : Fin n => L x) +
      ((M x₀).compContinuousLinearMap (fun _ : Fin n => L x) -
        (M x₀).compContinuousLinearMap (fun _ : Fin n => L x₀)) := by
    ext v; simp [sub_add_sub_cancel]
  rw [hsplit]
  have ht1 : ‖(M x - M x₀).compContinuousLinearMap (fun _ : Fin n => L x)‖ < ε / 2 := by
    calc ‖(M x - M x₀).compContinuousLinearMap (fun _ : Fin n => L x)‖
        ≤ ‖M x - M x₀‖ * ∏ _i : Fin n, ‖L x‖ := ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ ‖M x - M x₀‖ * B ^ n := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hLx_le n) (norm_nonneg _)
      _ ≤ ‖M x - M x₀‖ * (B ^ n + 1) := by nlinarith [norm_nonneg (M x - M x₀)]
      _ < (ε / (2 * (B ^ n + 1))) * (B ^ n + 1) :=
          mul_lt_mul_of_pos_right hxM (by positivity)
      _ = ε / 2 := by field_simp
  have ht2 : ‖(M x₀).compContinuousLinearMap (fun _ : Fin n => L x) -
      (M x₀).compContinuousLinearMap (fun _ : Fin n => L x₀)‖ < ε / 2 := by
    calc ‖(M x₀).compContinuousLinearMap (fun _ : Fin n => L x) -
          (M x₀).compContinuousLinearMap (fun _ : Fin n => L x₀)‖
        ≤ ‖M x₀‖ * (n : ℝ) * (max ‖L x‖ ‖L x₀‖) ^ (n - 1) * ‖L x - L x₀‖ := htele (M x₀) (L x) (L x₀)
      _ ≤ (‖M x₀‖ * (n : ℝ) * B ^ (n - 1) + 1) * ‖L x - L x₀‖ := by
          have hpow : (max ‖L x‖ ‖L x₀‖) ^ (n - 1) ≤ B ^ (n - 1) :=
            pow_le_pow_left₀ (le_max_of_le_right (norm_nonneg _)) hmax_le (n - 1)
          have hcoef : ‖M x₀‖ * (n : ℝ) * (max ‖L x‖ ‖L x₀‖) ^ (n - 1) ≤
              ‖M x₀‖ * (n : ℝ) * B ^ (n - 1) + 1 := by
            have := mul_le_mul_of_nonneg_left hpow (mul_nonneg (norm_nonneg (M x₀)) (Nat.cast_nonneg n))
            linarith
          exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
      _ < (‖M x₀‖ * (n : ℝ) * B ^ (n - 1) + 1) *
          (ε / (2 * (‖M x₀‖ * (n : ℝ) * B ^ (n - 1) + 1))) :=
          mul_lt_mul_of_pos_left hxL (by positivity)
      _ = ε / 2 := by field_simp
  linarith [norm_add_le ((M x - M x₀).compContinuousLinearMap fun _ : Fin n => L x)
    ((M x₀).compContinuousLinearMap (fun _ : Fin n => L x) -
      (M x₀).compContinuousLinearMap (fun _ : Fin n => L x₀))]

/-- Joint continuity of the differentiated rotated far kernel
`((c, s), δ, p, y) ↦ iteratedFDeriv ℝ n (fun q => perRotFarKernel ϱ c s δ dd (δ O q - y)) p`
on `{(c, s, δ) | c² + s² = 1 ∧ 0 < δ ∧ δ * dd < 1 / 8} × ℝ² × ℝ²`. -/
theorem continuousOn_iteratedFDeriv_perRotFarKernel (ϱ : GevreyBump) {dd δ_min δ_max : ℝ}
    (hdd : 0 < dd) (hδ_min : 0 < δ_min) (hsmall : δ_max * dd < 1 / 8) (n : ℕ) :
    ContinuousOn
      (fun q : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) =>
        iteratedFDeriv ℝ n
          (fun p' => perRotFarKernel ϱ q.1.1.1 q.1.1.2 q.1.2 dd
            (q.1.2 • mulP (rotMat q.1.1.1 q.1.1.2) p' - q.2.2)) q.2.1)
      (({cs : ℝ × ℝ | cs.1 ^ 2 + cs.2 ^ 2 = 1} ×ˢ Icc δ_min δ_max) ×ˢ (univ ×ˢ cell)) := by
  set D_dom := ({cs : ℝ × ℝ | cs.1 ^ 2 + cs.2 ^ 2 = 1} ×ˢ Icc δ_min δ_max) ×ˢ (univ ×ˢ cell)
  intro q₀ hq₀
  have hcs₀ : q₀.1.1.1 ^ 2 + q₀.1.1.2 ^ 2 = 1 := hq₀.1.1
  have hδ₀_lo : δ_min ≤ q₀.1.2 := hq₀.1.2.1
  have hδ₀_hi : q₀.1.2 ≤ δ_max := hq₀.1.2.2
  set c₀ := q₀.1.1.1; set s₀ := q₀.1.1.2; set δ₀ := q₀.1.2; set p₀ := q₀.2.1; set y₀ := q₀.2.2
  set z₀ : ℝ × ℝ := δ₀ • mulP (rotMat c₀ s₀) p₀ - y₀
  set k1 : ℤ := round (z₀.1 / (2 * π))
  set k2 : ℤ := round (z₀.2 / (2 * π))
  set shift : ℝ × ℝ := (2 * π * k1, 2 * π * k2)
  have hz₀_wrap : z₀ - shift = (wrap z₀.1, wrap z₀.2) := by ext <;> simp [shift, wrap, k1, k2]
  -- Explicit jointly continuous formula valid on an open neighborhood of `q₀` in `D_dom`
  let z_of : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ := fun q =>
    q.1.2 • mulP (rotMat q.1.1.1 q.1.1.2) q.2.1 - q.2.2 - shift
  have hz_cont : Continuous z_of := by
    have hO : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) =>
        mulPCLM (rotMat q.1.1.1 q.1.1.2)) :=
      continuous_mulPCLM.comp (continuous_rotMat.comp (continuous_fst.comp continuous_fst))
    exact ((continuous_snd.comp continuous_fst).smul
      (hO.clm_apply (continuous_fst.comp continuous_snd))).sub
      (continuous_snd.comp continuous_snd) |>.sub continuous_const
  let U_open : Set (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
    z_of ⁻¹' (Ioo (-(3 * π / 2)) (3 * π / 2) ×ˢ Ioo (-(3 * π / 2)) (3 * π / 2))
  have hU_open : IsOpen U_open := (isOpen_Ioo.prod isOpen_Ioo).preimage hz_cont
  have hq₀_U : q₀ ∈ U_open := by
    change z_of q₀ ∈ Ioo (-(3 * π / 2)) (3 * π / 2) ×ˢ Ioo (-(3 * π / 2)) (3 * π / 2)
    have : z_of q₀ = (wrap z₀.1, wrap z₀.2) := hz₀_wrap
    rw [this]
    exact ⟨⟨by linarith [(abs_le.1 (PeriodizeAux.abs_wrap_le_pi z₀.1)).1, pi_pos],
            by linarith [(abs_le.1 (PeriodizeAux.abs_wrap_le_pi z₀.1)).2, pi_pos]⟩,
           ⟨by linarith [(abs_le.1 (PeriodizeAux.abs_wrap_le_pi z₀.2)).1, pi_pos],
            by linarith [(abs_le.1 (PeriodizeAux.abs_wrap_le_pi z₀.2)).2, pi_pos]⟩⟩
  let G : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) [×n]→L[ℝ] (ℝ × ℝ) := fun q =>
    (q.1.2 ^ 2)⁻¹ • iteratedFDeriv ℝ n (euclidFar ϱ dd)
        (q.1.2⁻¹ • mulP (rotMat q.1.1.1 q.1.1.2).transpose (z_of q)) +
      (mulPCLM (rotMat q.1.1.1 q.1.1.2).transpose).compContinuousMultilinearMap
        ((iteratedFDeriv ℝ n kernelTail (z_of q)).compContinuousLinearMap
          fun _ => q.1.2 • mulPCLM (rotMat q.1.1.1 q.1.1.2))
  -- Show `G` agrees with our target on `D_dom ∩ U_open`
  have hagree : ∀ q ∈ D_dom ∩ U_open,
      iteratedFDeriv ℝ n
        (fun p' => perRotFarKernel ϱ q.1.1.1 q.1.1.2 q.1.2 dd
          (q.1.2 • mulP (rotMat q.1.1.1 q.1.1.2) p' - q.2.2)) q.2.1 = G q := by
    rintro q ⟨⟨⟨hcs, hδ_lo, hδ_hi⟩, _, _⟩, hqU⟩
    have hδ_pos : 0 < q.1.2 := lt_of_lt_of_le hδ_min hδ_lo
    have hsm_q : q.1.2 * dd < 1 / 8 := (mul_le_mul_of_nonneg_right hδ_hi hdd.le).trans_lt hsmall
    set L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := q.1.2 • mulPCLM (rotMat q.1.1.1 q.1.1.2)
    have hshift_per : ∀ w : ℝ × ℝ,
        perRotFarKernel ϱ q.1.1.1 q.1.1.2 q.1.2 dd w =
          perRotFarKernel ϱ q.1.1.1 q.1.1.2 q.1.2 dd (w - shift) :=
      fun w => perRotFarKernel_sub_int_mul ϱ q.1.1.1 q.1.1.2 q.1.2 dd k1 k2 w
    have hball_open : IsOpen ((fun p' => L p' - q.2.2 - shift) ⁻¹'
        (Ioo (-(3 * π / 2)) (3 * π / 2) ×ˢ Ioo (-(3 * π / 2)) (3 * π / 2))) :=
      (isOpen_Ioo.prod isOpen_Ioo).preimage ((L.continuous.sub continuous_const).sub continuous_const)
    have hev : (fun p' => perRotFarKernel ϱ q.1.1.1 q.1.1.2 q.1.2 dd (L p' - q.2.2)) =ᶠ[𝓝 q.2.1]
        fun p' => (q.1.2 ^ 2)⁻¹ • euclidFar ϱ dd (q.1.2⁻¹ • mulP (rotMat q.1.1.1 q.1.1.2).transpose (z_of q) + (p' - q.2.1)) +
          mulP (rotMat q.1.1.1 q.1.1.2).transpose (kernelTail (L p' - q.2.2 - shift)) := by
      filter_upwards [hball_open.mem_nhds hqU] with p' hp'
      have h1 : |(L p' - q.2.2 - shift).1| < 3 * π / 2 := abs_lt.2 hp'.1
      have h2 : |(L p' - q.2.2 - shift).2| < 3 * π / 2 := abs_lt.2 hp'.2
      rw [hshift_per (L p' - q.2.2), perRotFarKernel_eq_on_bigSquare ϱ hcs hδ_pos hdd hsm_q h1 h2]
      congr 2
      have hdiff : L p' - q.2.2 - shift = z_of q + L (p' - q.2.1) := by
        rw [map_sub]
        change q.1.2 • mulP (rotMat q.1.1.1 q.1.1.2) p' - q.2.2 - shift =
          (q.1.2 • mulP (rotMat q.1.1.1 q.1.1.2) q.2.1 - q.2.2 - shift) +
            (q.1.2 • mulP (rotMat q.1.1.1 q.1.1.2) p' - q.1.2 • mulP (rotMat q.1.1.1 q.1.1.2) q.2.1)
        abel
      rw [hdiff, ← mulPCLM_apply, map_add, smul_add, mulPCLM_apply]
      refine congrArg (euclidFar ϱ dd)
        (congrArg (q.1.2⁻¹ • mulP (rotMat q.1.1.1 q.1.1.2).transpose (z_of q) + ·) ?_)
      show q.1.2⁻¹ • mulP (rotMat q.1.1.1 q.1.1.2).transpose
        (q.1.2 • mulP (rotMat q.1.1.1 q.1.1.2) (p' - q.2.1)) = p' - q.2.1
      rw [← mulPCLM_apply, map_smul, mulPCLM_apply, mulP_rotMat_transpose_mulP hcs, inv_smul_smul₀ hδ_pos.ne']
    change iteratedFDeriv ℝ n (fun p' => perRotFarKernel ϱ q.1.1.1 q.1.1.2 q.1.2 dd (L p' - q.2.2)) q.2.1 = G q
    rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds]
    have hcd1 : ContDiffAt ℝ n (fun p' => (q.1.2 ^ 2)⁻¹ •
        euclidFar ϱ dd (q.1.2⁻¹ • mulP (rotMat q.1.1.1 q.1.1.2).transpose (z_of q) + (p' - q.2.1))) q.2.1 :=
      (((euclidFar_contDiff ϱ hdd).comp (contDiff_const.add (contDiff_id.sub contDiff_const))).const_smul _).contDiffAt.of_le
        (mod_cast le_top)
    have hkt_at : ContDiffAt ℝ ∞ kernelTail (z_of q) :=
      kernelTail_contDiffOn.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        ⟨⟨by linarith [hqU.1.1, pi_pos], by linarith [hqU.1.2, pi_pos]⟩,
         ⟨by linarith [hqU.2.1, pi_pos], by linarith [hqU.2.2, pi_pos]⟩⟩)
    have hcomp_kt : ContDiffAt ℝ ∞ (fun p' => kernelTail (L p' - q.2.2 - shift)) q.2.1 :=
      hkt_at.comp q.2.1 ((L.contDiff.sub contDiff_const).sub contDiff_const).contDiffAt
    have hcd2 : ContDiffAt ℝ n (fun p' => mulP (rotMat q.1.1.1 q.1.1.2).transpose (kernelTail (L p' - q.2.2 - shift))) q.2.1 :=
      ((mulPCLM (rotMat q.1.1.1 q.1.1.2).transpose).contDiff.contDiffAt.comp q.2.1 hcomp_kt).of_le
        (mod_cast le_top)
    change iteratedFDeriv ℝ n ((fun p' => (q.1.2 ^ 2)⁻¹ •
        euclidFar ϱ dd (q.1.2⁻¹ • mulP (rotMat q.1.1.1 q.1.1.2).transpose (z_of q) + (p' - q.2.1))) +
      fun p' => mulP (rotMat q.1.1.1 q.1.1.2).transpose (kernelTail (L p' - q.2.2 - shift))) q.2.1 = G q
    rw [iteratedFDeriv_add_apply hcd1 hcd2]
    congr 1
    · have hcd_ef : ContDiffAt ℝ n (fun p' =>
          euclidFar ϱ dd (q.1.2⁻¹ • mulP (rotMat q.1.1.1 q.1.1.2).transpose (z_of q) + (p' - q.2.1))) q.2.1 :=
        ((euclidFar_contDiff ϱ hdd).comp (contDiff_const.add (contDiff_id.sub contDiff_const))).contDiffAt.of_le
          (WithTop.coe_le_coe.2 le_top)
      change iteratedFDeriv ℝ n ((q.1.2 ^ 2)⁻¹ • fun p' =>
          euclidFar ϱ dd (q.1.2⁻¹ • mulP (rotMat q.1.1.1 q.1.1.2).transpose (z_of q) + (p' - q.2.1))) q.2.1 = _
      rw [iteratedFDeriv_const_smul_apply hcd_ef]
      congr 1
      have heq1 : (fun p' => euclidFar ϱ dd (q.1.2⁻¹ • mulP (rotMat q.1.1.1 q.1.1.2).transpose (z_of q) + (p' - q.2.1))) =
          fun p' => euclidFar ϱ dd (p' + (q.1.2⁻¹ • mulP (rotMat q.1.1.1 q.1.1.2).transpose (z_of q) - q.2.1)) := by
        funext p'; congr 1; abel
      rw [heq1]
      simpa [add_sub_cancel] using iteratedFDeriv_comp_add_right (f := euclidFar ϱ dd) n
        (q.1.2⁻¹ • mulP (rotMat q.1.1.1 q.1.1.2).transpose (z_of q) - q.2.1) q.2.1
    · have h1 := (mulPCLM (rotMat q.1.1.1 q.1.1.2).transpose).iteratedFDeriv_comp_left
        hcomp_kt (i := n) (WithTop.coe_le_coe.2 le_top)
      have h2 := (rotScaleCLE hcs hδ_pos).iteratedFDeriv_comp_right
        (fun w => kernelTail (w - q.2.2 - shift)) q.2.1 n
      rw [rotScaleCLE_toCLM hcs hδ_pos] at h2
      have he_eq : (rotScaleCLE hcs hδ_pos) q.2.1 = L q.2.1 := rfl
      rw [he_eq] at h2
      have h3 : iteratedFDeriv ℝ n (fun w => kernelTail (w - q.2.2 - shift)) (L q.2.1) =
          iteratedFDeriv ℝ n kernelTail (z_of q) := by
        have heq2 : (fun w => kernelTail (w - q.2.2 - shift)) = fun w => kernelTail (w + (-q.2.2 - shift)) := by
          funext w; congr 1; abel
        rw [heq2]
        simpa [z_of, L, mulPCLM_apply, sub_eq_add_neg, add_assoc] using
          iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := kernelTail) n (-q.2.2 - shift) (L q.2.1)
      rw [h3] at h2
      have hf_eq : (fun p' => kernelTail (L p' - q.2.2 - shift)) =
          (fun w => kernelTail (w - q.2.2 - shift)) ∘ ⇑(rotScaleCLE hcs hδ_pos) :=
        funext fun _ => rfl
      have hgoal_eq : (fun p' => mulP (rotMat q.1.1.1 q.1.1.2).transpose (kernelTail (L p' - q.2.2 - shift))) =
          (mulPCLM (rotMat q.1.1.1 q.1.1.2).transpose) ∘ fun p' => kernelTail (L p' - q.2.2 - shift) :=
        funext fun _ => rfl
      rw [hgoal_eq, h1, hf_eq, h2]
  -- Show `G` is `ContinuousWithinAt` `D_dom` at `q₀`
  have hG_cont : ContinuousWithinAt G D_dom q₀ := by
    have hδ_pos₀ : 0 < δ₀ := lt_of_lt_of_le hδ_min hδ₀_lo
    have hOt : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) =>
        mulPCLM (rotMat q.1.1.1 q.1.1.2).transpose) := by
      have htr : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) =>
          rotMat q.1.1.1 (-q.1.1.2)) :=
        continuous_rotMat.comp ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
          (continuous_snd.comp (continuous_fst.comp continuous_fst)).neg)
      exact (continuous_mulPCLM.comp htr).congr fun q => by
        change mulPCLM (rotMat q.1.1.1 (-q.1.1.2)) = mulPCLM (rotMat q.1.1.1 q.1.1.2).transpose
        rw [rotMat_transpose]
    have hL : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) =>
        q.1.2 • mulPCLM (rotMat q.1.1.1 q.1.1.2)) :=
      (continuous_snd.comp continuous_fst).smul
        (continuous_mulPCLM.comp (continuous_rotMat.comp (continuous_fst.comp continuous_fst)))
    have h1 : ContinuousWithinAt (fun q : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) =>
        (q.1.2 ^ 2)⁻¹ • iteratedFDeriv ℝ n (euclidFar ϱ dd)
          (q.1.2⁻¹ • mulP (rotMat q.1.1.1 q.1.1.2).transpose (z_of q))) D_dom q₀ := by
      have hinv2 : ContinuousAt (fun q : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) => (q.1.2 ^ 2)⁻¹) q₀ :=
        ((continuous_snd.comp continuous_fst).pow 2).continuousAt.inv₀ (pow_ne_zero 2 hδ_pos₀.ne')
      have hinv1 : ContinuousAt (fun q : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) => q.1.2⁻¹) q₀ :=
        (continuous_snd.comp continuous_fst).continuousAt.inv₀ hδ_pos₀.ne'
      have harg : ContinuousAt (fun q => q.1.2⁻¹ • mulP (rotMat q.1.1.1 q.1.1.2).transpose (z_of q)) q₀ :=
        hinv1.smul (hOt.continuousAt.clm_apply hz_cont.continuousAt)
      exact (hinv2.smul (((euclidFar_contDiff ϱ hdd).continuous_iteratedFDeriv (mod_cast le_top)).continuousAt.comp
        harg)).continuousWithinAt
    have h2 : ContinuousWithinAt (fun q : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) =>
        (mulPCLM (rotMat q.1.1.1 q.1.1.2).transpose).compContinuousMultilinearMap
          ((iteratedFDeriv ℝ n kernelTail (z_of q)).compContinuousLinearMap
            fun _ => q.1.2 • mulPCLM (rotMat q.1.1.1 q.1.1.2))) D_dom q₀ := by
      have hkt_c : ContinuousAt (fun q => iteratedFDeriv ℝ n kernelTail (z_of q)) q₀ := by
        have hopen : IsOpen (Ioo (-(2 * π)) (2 * π) ×ˢ Ioo (-(2 * π)) (2 * π)) := isOpen_Ioo.prod isOpen_Ioo
        have hmem : z_of q₀ ∈ Ioo (-(2 * π)) (2 * π) ×ˢ Ioo (-(2 * π)) (2 * π) :=
          ⟨⟨by linarith [hq₀_U.1.1, pi_pos], by linarith [hq₀_U.1.2, pi_pos]⟩,
           ⟨by linarith [hq₀_U.2.1, pi_pos], by linarith [hq₀_U.2.2, pi_pos]⟩⟩
        have hcd := kernelTail_contDiffOn.continuousOn_iteratedFDerivWithin (m := n)
          (WithTop.coe_le_coe.2 le_top) hopen.uniqueDiffOn
        have hca : ContinuousAt (iteratedFDeriv ℝ n kernelTail) (z_of q₀) := by
          have hev : iteratedFDerivWithin ℝ n kernelTail (Ioo (-(2 * π)) (2 * π) ×ˢ Ioo (-(2 * π)) (2 * π)) =ᶠ[𝓝 (z_of q₀)]
              iteratedFDeriv ℝ n kernelTail :=
            Filter.Eventually.mono (hopen.mem_nhds hmem) fun w hw => iteratedFDerivWithin_of_isOpen n hopen hw
          exact (hcd.continuousAt (hopen.mem_nhds hmem)).congr hev
        exact hca.comp hz_cont.continuousAt
      have hcomp_R : ContinuousAt (fun q => (iteratedFDeriv ℝ n kernelTail (z_of q)).compContinuousLinearMap
          fun _ => q.1.2 • mulPCLM (rotMat q.1.1.1 q.1.1.2)) q₀ :=
        continuousAt_compContinuousLinearMap_const hkt_c hL.continuousAt
      have hcomp_L : ContinuousAt (fun q => (mulPCLM (rotMat q.1.1.1 q.1.1.2).transpose).compContinuousMultilinearMap
          ((iteratedFDeriv ℝ n kernelTail (z_of q)).compContinuousLinearMap
            fun _ => q.1.2 • mulPCLM (rotMat q.1.1.1 q.1.1.2))) q₀ :=
        ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin n => ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ)).continuous.continuousAt.comp
          hOt.continuousAt).clm_apply hcomp_R
      exact hcomp_L.continuousWithinAt
    exact h1.add h2
  refine hG_cont.congr_of_eventuallyEq ?_ (hagree q₀ ⟨hq₀, hq₀_U⟩)
  filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hU_open.mem_nhds hq₀_U))] with q hq
  exact hagree q hq

end ChoiceAux

end SQG

