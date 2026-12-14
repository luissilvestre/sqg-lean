/-
Category B2c (`SQG.CZ_Kd_Lp_bound`): Uniform-in-`d` `L^p(ℝ²)` Calderón–Zygmund bound for the
cut-off near-field operator `K_d` (`sqg.tex` §4, Lemma 4.3, line 784), with explicit `O(p)`
constant for all `p ≥ 2`.

Strategy (using `Sqg.CZ.KdL2` + precompiled `TauCeti` Calderón–Zygmund & Marcinkiewicz modules):
1. Reduce `d > 0` to `d = 1` via `Kd_Lp_of_unit` (`Sqg.CZ.KdL2`).
2. By coordinate-swap symmetry of `Gcut ϱ 1`, reduce to the single scalar directional operator
   `KdDir1 ϱ f z = ∫ y, Gcut ϱ 1 y * fderiv ℝ f (z - y) (1, 0)`.
3. Transfer to `P2 := Fin 2 → ℝ` (isometrically and measure-preservingly equivalent to `ℝ × ℝ`),
   define the explicit off-diagonal kernel `k1 ϱ w = ∂₁(Gcut ϱ 1)(w)`, prove its `O(|w|⁻³)`
   gradient bound and standard Calderón–Zygmund smoothness estimate, and deduce Hörmander's
   condition via `TauCeti.setLIntegral_enorm_sub_le_of_norm_sub_le_mul_rpow_pi`.
4. Extend `KdDir1` from `C¹_c(P2)` to `T : Lp ℝ 2 →L[ℝ] Lp ℝ 2` via `LinearMap.extendOfNorm`
   using `Kd_L2_bound_proved` and mollifier density (`TauCeti.tendsto_eLpNorm_normed_convolution_sub`).
5. Prove `adjoint T = -T` (Fubini + 1D IBP + evenness of `Gcut ϱ 1`) and the off-ball integral
   representation (mollification + 1D IBP + `TauCeti.tendsto_integral_smul_normed_convolution`).
6. Deduce the `O(p)` bound on `L^p`:
   - `p = 2`: `T.le_opENorm`
   - `p ≥ 3`: `T.eLpNorm_le_of_hormander_adjoint` (explicit `O(p)` constant since `p / (p - 2) ≤ 3`)
   - `2 < p < 3`: `exists_strongTypeExtension_of_setLIntegral_compl_closedBall_le` at `p = 4` +
     `T.eLpNorm_le_of_hormander` at `p = 3/2` + Marcinkiewicz interpolation
     `eLpNorm_le_of_rpow_mul_meas_lt_le` between `p₀ = 3/2` and `p₁ = 4`.
-/
import Sqg.CZ.KdL2
import TauCeti.MeasureTheory.Integral.CalderonZygmund.StrongType
import TauCeti.MeasureTheory.Integral.CalderonZygmund.StandardKernel
import TauCeti.MeasureTheory.Integral.CalderonZygmund.Extension
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.General
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic

open Real Set MeasureTheory Filter Topology Metric
open ContinuousLinearMap (adjoint lsmul)
open scoped ContDiff ENNReal NNReal Convolution

noncomputable section

namespace SQG.CZ

/-! ### 1. Isometric & measure-preserving bridge `P2 := Fin 2 → ℝ` ↔ `ℝ × ℝ` -/

abbrev P2 : Type := Fin 2 → ℝ

def p2Prod : P2 ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow

lemma p2Prod_apply (x : P2) : p2Prod x = (x 0, x 1) := rfl

lemma p2Prod_symm_apply (z : ℝ × ℝ) : p2Prod.symm z = ![z.1, z.2] := rfl

lemma mp_p2Prod : MeasurePreserving p2Prod volume volume :=
  MeasureTheory.volume_preserving_finTwoArrow ℝ

lemma mp_p2Prod_symm : MeasurePreserving p2Prod.symm volume volume :=
  mp_p2Prod.symm p2Prod

def p2Equiv : P2 ≃ₗᵢ[ℝ] ℝ × ℝ where
  toFun x := (x 0, x 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := ![z.1, z.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  norm_map' x := by
    rw [Prod.norm_def]
    apply le_antisymm
    · exact max_le (norm_le_pi_norm x 0) (norm_le_pi_norm x 1)
    · rw [pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _) (le_max_left _ _))]
      intro i; fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _

lemma p2Equiv_apply (x : P2) : p2Equiv x = (x 0, x 1) := rfl

lemma p2Equiv_symm_apply (z : ℝ × ℝ) : p2Equiv.symm z = ![z.1, z.2] := rfl

lemma p2Equiv_eq_p2Prod (x : P2) : p2Equiv x = p2Prod x := rfl

lemma p2Equiv_symm_eq_p2Prod_symm (z : ℝ × ℝ) : p2Equiv.symm z = p2Prod.symm z := rfl

/-! ### 2. Explicit off-diagonal kernel `k1 ϱ = ∂₁(Gcut ϱ 1)` and Hörmander's condition -/

/-- Explicit first partial derivative of `Gcut ϱ 1` off the origin, set to `0` at `0`. -/
def k1 (ϱ : GevreyBump) (w : ℝ × ℝ) : ℝ :=
  if w = 0 then 0
  else (deriv ϱ.toFun w.1 * ϱ.toFun w.2) / (2 * π * √(w.1 ^ 2 + w.2 ^ 2)) -
    (ϱ.toFun w.1 * ϱ.toFun w.2 * w.1) / (2 * π * √(w.1 ^ 2 + w.2 ^ 2) ^ 3)

lemma k1_zero (ϱ : GevreyBump) : k1 ϱ 0 = 0 := by simp [k1]

lemma k1_eq_zero_of_gt_one (ϱ : GevreyBump) {w : ℝ × ℝ} (hw : 1 < ‖w‖) :
    k1 ϱ w = 0 := by
  have hne : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; linarith
  simp only [k1, hne, ↓reduceIte]
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lt_max_iff] at hw
  obtain ⟨r₀, hr₀, hsupp⟩ := ϱ.support
  rcases hw with h1 | h2
  · have hϱ0 : ϱ.toFun w.1 = 0 := hsupp w.1 (by linarith)
    have hd0 : deriv ϱ.toFun w.1 = 0 := by
      have hev : ϱ.toFun =ᶠ[𝓝 w.1] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {t : ℝ | r₀ < |t|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds (by linarith : r₀ < |w.1|)] with t ht
        exact hsupp t ht.le
      rw [hev.deriv_eq, deriv_const]
    simp [hϱ0, hd0]
  · have hϱ0 : ϱ.toFun w.2 = 0 := hsupp w.2 (by linarith)
    simp [hϱ0]

lemma hasDerivAt_Gcut_one_fst (ϱ : GevreyBump) {w : ℝ × ℝ} (hw : w ≠ 0) :
    HasDerivAt (fun t : ℝ => Gcut ϱ 1 (t, w.2)) (k1 ϱ w) w.1 := by
  have hsq_pos : 0 < w.1 ^ 2 + w.2 ^ 2 := by
    rcases not_and_or.mp (fun ⟨h1, h2⟩ => hw (Prod.ext h1 h2)) with h1 | h2
    · linarith [sq_pos_of_ne_zero h1, sq_nonneg w.2]
    · linarith [sq_pos_of_ne_zero h2, sq_nonneg w.1]
  have hp := (inv_sqrt_deriv12 (x := w.1) (y := w.2) hsq_pos).1
  have hb : HasDerivAt (fun t : ℝ => ϱ.toFun t * ϱ.toFun w.2)
      (deriv ϱ.toFun w.1 * ϱ.toFun w.2) w.1 :=
    ((ϱ.smooth.differentiable (by simp) w.1).hasDerivAt).mul_const (ϱ.toFun w.2)
  have hmul := hb.mul hp
  have heq : (fun t : ℝ => Gcut ϱ 1 (t, w.2)) =
      fun t : ℝ => (ϱ.toFun t * ϱ.toFun w.2) * (2 * π * √(t ^ 2 + w.2 ^ 2))⁻¹ := by
    funext t; simp [Gcut, div_eq_mul_inv]
  rw [heq]
  refine hmul.congr_deriv ?_
  simp only [k1, hw, ↓reduceIte]
  ring

lemma measurable_k1 (ϱ : GevreyBump) : Measurable (k1 ϱ) := by
  have hϱ : Continuous ϱ.toFun := ϱ.smooth.continuous
  have hdϱ : Continuous (deriv ϱ.toFun) := ϱ.smooth.continuous_deriv (by simp)
  have h1 : Measurable (fun w : ℝ × ℝ =>
      (deriv ϱ.toFun w.1 * ϱ.toFun w.2) / (2 * π * √(w.1 ^ 2 + w.2 ^ 2)) -
      (ϱ.toFun w.1 * ϱ.toFun w.2 * w.1) / (2 * π * √(w.1 ^ 2 + w.2 ^ 2) ^ 3)) := by
    fun_prop
  have hset : MeasurableSet ({(0 : ℝ × ℝ)} : Set (ℝ × ℝ)) := measurableSet_singleton 0
  exact Measurable.ite hset measurable_const h1

lemma continuousOn_k1_compl_zero (ϱ : GevreyBump) :
    ContinuousOn (k1 ϱ) ({0}ᶜ : Set (ℝ × ℝ)) := by
  have hdϱ : Continuous (deriv ϱ.toFun) := ϱ.smooth.continuous_deriv (by simp)
  intro w hw
  have hne : w ≠ 0 := hw
  have hsq_pos : 0 < w.1 ^ 2 + w.2 ^ 2 := by
    rcases not_and_or.mp (fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)) with h1 | h2
    · linarith [sq_pos_of_ne_zero h1, sq_nonneg w.2]
    · linarith [sq_pos_of_ne_zero h2, sq_nonneg w.1]
  have hden_ne : 2 * π * √(w.1 ^ 2 + w.2 ^ 2) ≠ 0 := by positivity
  have hden3_ne : 2 * π * √(w.1 ^ 2 + w.2 ^ 2) ^ 3 ≠ 0 := by positivity
  have hc : ContinuousAt (fun z : ℝ × ℝ =>
      (deriv ϱ.toFun z.1 * ϱ.toFun z.2) / (2 * π * √(z.1 ^ 2 + z.2 ^ 2)) -
      (ϱ.toFun z.1 * ϱ.toFun z.2 * z.1) / (2 * π * √(z.1 ^ 2 + z.2 ^ 2) ^ 3)) w := by
    refine ContinuousAt.sub ?_ ?_
    · exact ((hdϱ.comp continuous_fst).mul (ϱ.smooth.continuous.comp continuous_snd)).continuousAt.div
        (continuousAt_const.mul (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add
          (continuous_snd.pow 2))).continuousAt) hden_ne
    · exact (((ϱ.smooth.continuous.comp continuous_fst).mul
          (ϱ.smooth.continuous.comp continuous_snd)).mul continuous_fst).continuousAt.div
        (continuousAt_const.mul ((Real.continuous_sqrt.comp ((continuous_fst.pow 2).add
          (continuous_snd.pow 2))).pow 3).continuousAt) hden3_ne
  have hev : k1 ϱ =ᶠ[𝓝 w] fun z : ℝ × ℝ =>
      (deriv ϱ.toFun z.1 * ϱ.toFun z.2) / (2 * π * √(z.1 ^ 2 + z.2 ^ 2)) -
      (ϱ.toFun z.1 * ϱ.toFun z.2 * z.1) / (2 * π * √(z.1 ^ 2 + z.2 ^ 2) ^ 3) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hne] with z hz
    simp only [k1, Set.mem_compl_iff, Set.mem_singleton_iff] at hz ⊢
    simp [hz]
  exact (hc.congr hev.symm).continuousWithinAt

set_option maxHeartbeats 400000 in
/-- Pointwise size and gradient bounds for `k1 ϱ` off the origin:
`‖fderiv ℝ (k1 ϱ) w‖ ≤ C₁ * (‖w‖ ^ 3)⁻¹` and `DifferentiableAt ℝ (k1 ϱ) w` for all `w ≠ 0`. -/
lemma exists_k1_fderiv_bound (ϱ : GevreyBump) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ w : ℝ × ℝ, w ≠ 0 →
      DifferentiableAt ℝ (k1 ϱ) w ∧ ‖fderiv ℝ (k1 ϱ) w‖ ≤ C₁ * (‖w‖ ^ (3 : ℕ))⁻¹ := by
  obtain ⟨B, hB1, _, hB1', hB2'⟩ := bump_deriv_bounds ϱ
  set C₁ : ℝ := B ^ 2 + 5 * B + 3 with hC₁def
  refine ⟨C₁, by positivity, fun w hw => ?_⟩
  have hsq_pos : 0 < w.1 ^ 2 + w.2 ^ 2 := by
    rcases not_and_or.mp (fun ⟨h1, h2⟩ => hw (Prod.ext h1 h2)) with h1 | h2
    · linarith [sq_pos_of_ne_zero h1, sq_nonneg w.2]
    · linarith [sq_pos_of_ne_zero h2, sq_nonneg w.1]
  set s : ℝ := √(w.1 ^ 2 + w.2 ^ 2) with hsdef
  have hs_pos : 0 < s := Real.sqrt_pos.2 hsq_pos
  have hsq_eq : w.1 ^ 2 + w.2 ^ 2 = s ^ 2 := (Real.sq_sqrt hsq_pos.le).symm
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hnorm_le_s : ‖w‖ ≤ s := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le ?_ ?_
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.2])
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.1])
  have hw1_le : |w.1| ≤ s := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.2])
  have hw2_le : |w.2| ≤ s := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.1])
  -- Compute explicit `HasFDerivAt` for `k1 ϱ` at `w ≠ 0`
  have hdϱ : ContDiff ℝ ∞ (deriv ϱ.toFun) := (contDiff_infty_iff_deriv.mp ϱ.smooth).2
  have h1_fst : HasFDerivAt (fun z : ℝ × ℝ => ϱ.toFun z.1)
      (deriv ϱ.toFun w.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) w :=
    (((ϱ.smooth.differentiable (by simp) w.1).hasDerivAt.hasFDerivAt).comp w
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp [mul_comm])
  have h1_snd : HasFDerivAt (fun z : ℝ × ℝ => ϱ.toFun z.2)
      (deriv ϱ.toFun w.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) w :=
    (((ϱ.smooth.differentiable (by simp) w.2).hasDerivAt.hasFDerivAt).comp w
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))).congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp [mul_comm])
  have hd1_fst : HasFDerivAt (fun z : ℝ × ℝ => deriv ϱ.toFun z.1)
      (deriv (deriv ϱ.toFun) w.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) w :=
    (((hdϱ.differentiable (by simp) w.1).hasDerivAt.hasFDerivAt).comp w
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp [mul_comm])
  have hq : HasFDerivAt (fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2)
      ((2 * w.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * w.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) w := by
    have ha := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := w)).pow 2
    have hb := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := w)).pow 2
    exact (ha.add hb).congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
  have hs_fd : HasFDerivAt (fun z : ℝ × ℝ => √(z.1 ^ 2 + z.2 ^ 2))
      ((w.1 / s) • ContinuousLinearMap.fst ℝ ℝ ℝ + (w.2 / s) • ContinuousLinearMap.snd ℝ ℝ ℝ) w := by
    refine (hq.sqrt hsq_pos.ne').congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [← hsdef]; field_simp
  have hinv1 : HasFDerivAt (fun z : ℝ × ℝ => (2 * π * √(z.1 ^ 2 + z.2 ^ 2))⁻¹)
      ((-w.1 / (2 * π * s ^ 3)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (-w.2 / (2 * π * s ^ 3)) • ContinuousLinearMap.snd ℝ ℝ ℝ) w := by
    have h := (hasDerivAt_inv (by rw [← hsdef]; positivity : 2 * π * √(w.1 ^ 2 + w.2 ^ 2) ≠ 0)).comp_hasFDerivAt w
      (hs_fd.const_mul (2 * π))
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [← hsdef]; field_simp
  have hinv3 : HasFDerivAt (fun z : ℝ × ℝ => (2 * π * √(z.1 ^ 2 + z.2 ^ 2) ^ 3)⁻¹)
      ((-3 * w.1 / (2 * π * s ^ 5)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (-3 * w.2 / (2 * π * s ^ 5)) • ContinuousLinearMap.snd ℝ ℝ ℝ) w := by
    have hpow := hs_fd.pow 3
    have h := (hasDerivAt_inv (by rw [← hsdef]; positivity : 2 * π * √(w.1 ^ 2 + w.2 ^ 2) ^ 3 ≠ 0)).comp_hasFDerivAt w
      (hpow.const_mul (2 * π))
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [← hsdef]; field_simp
  have hterm1 := (hd1_fst.mul h1_snd).mul hinv1
  have hterm2 := ((h1_fst.mul h1_snd).mul (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).mul hinv3
  have hdiff_expr := hterm1.sub hterm2
  have hev : k1 ϱ =ᶠ[𝓝 w] fun z : ℝ × ℝ =>
      (deriv ϱ.toFun z.1 * ϱ.toFun z.2) * (2 * π * √(z.1 ^ 2 + z.2 ^ 2))⁻¹ -
      (ϱ.toFun z.1 * ϱ.toFun z.2 * z.1) * (2 * π * √(z.1 ^ 2 + z.2 ^ 2) ^ 3)⁻¹ := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hw] with z hz
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
    simp only [k1, hz, ↓reduceIte, div_eq_mul_inv]
  have hfd_k1 := hdiff_expr.congr_of_eventuallyEq hev
  refine ⟨hfd_k1.differentiableAt, ?_⟩
  -- If `1 < ‖w‖`, `k1 ϱ = 0` on a neighborhood so `fderiv = 0`
  by_cases hw1 : 1 < ‖w‖
  · have hev0 : k1 ϱ =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {z : ℝ × ℝ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hw1] with z hz using k1_eq_zero_of_gt_one ϱ hz
    rw [((hasFDerivAt_const (0 : ℝ) w).congr_of_eventuallyEq hev0).fderiv, norm_zero]
    positivity
  · push Not at hw1
    -- For `0 < ‖w‖ ≤ 1`, bound `‖L‖ ≤ |L (1, 0)| + |L (0, 1)|` directly from `hfd_k1.fderiv`
    rw [hfd_k1.fderiv]
    clear hfd_k1 hdiff_expr hterm1 hterm2 h1_fst h1_snd hd1_fst hq hs_fd hinv1 hinv3 hev hdϱ hsq_eq hsq_pos hw
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv1 : |v.1| ≤ ‖v‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
    have hv2 : |v.2| ≤ ‖v‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
    have h1_inv : 1 ≤ ‖w‖⁻¹ := (one_le_inv₀ hnorm_pos).2 hw1
    have hinv_le1 : s⁻¹ ≤ ‖w‖⁻¹ := inv_anti₀ hnorm_pos hnorm_le_s
    have hinv_le2 : (s ^ 2)⁻¹ ≤ (‖w‖ ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hnorm_pos) (pow_le_pow_left₀ hnorm_pos.le hnorm_le_s 2)
    have hinv_le3 : (s ^ 3)⁻¹ ≤ (‖w‖ ^ 3)⁻¹ :=
      inv_anti₀ (pow_pos hnorm_pos 3) (pow_le_pow_left₀ hnorm_pos.le hnorm_le_s 3)
    have hmono13 : ‖w‖⁻¹ ≤ (‖w‖ ^ 3)⁻¹ := by
      calc ‖w‖⁻¹ = ‖w‖⁻¹ * 1 * 1 := by ring
        _ ≤ ‖w‖⁻¹ * ‖w‖⁻¹ * ‖w‖⁻¹ := by gcongr
        _ = (‖w‖ ^ 3)⁻¹ := by field_simp
    have hmono23 : (‖w‖ ^ 2)⁻¹ ≤ (‖w‖ ^ 3)⁻¹ := by
      calc (‖w‖ ^ 2)⁻¹ = (‖w‖ ^ 2)⁻¹ * 1 := by ring
        _ ≤ (‖w‖ ^ 2)⁻¹ * ‖w‖⁻¹ := by gcongr
        _ = (‖w‖ ^ 3)⁻¹ := by field_simp
    have hϱ1 : |ϱ.toFun w.1| ≤ 1 := by
      have r := ϱ.range w.1; rw [abs_of_nonneg r.1]; exact r.2
    have hϱ2 : |ϱ.toFun w.2| ≤ 1 := by
      have r := ϱ.range w.2; rw [abs_of_nonneg r.1]; exact r.2
    have hd1 : |deriv ϱ.toFun w.1| ≤ B := hB1' w.1
    have hd2 : |deriv ϱ.toFun w.2| ≤ B := hB1' w.2
    have hdd1 : |deriv (deriv ϱ.toFun) w.1| ≤ B := hB2' w.1
    have hp0 : |(2 * π * s)⁻¹| ≤ (‖w‖ ^ 3)⁻¹ := by
      rw [abs_of_pos (by positivity)]
      calc (2 * π * s)⁻¹ ≤ s⁻¹ := inv_anti₀ hs_pos (by nlinarith [pi_gt_three])
        _ ≤ ‖w‖⁻¹ := hinv_le1
        _ ≤ (‖w‖ ^ 3)⁻¹ := hmono13
    have hp1x : |-w.1 / (2 * π * s ^ 3)| ≤ (‖w‖ ^ 3)⁻¹ := by
      rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * π * s ^ 3)]
      calc |w.1| / (2 * π * s ^ 3) ≤ s / (2 * π * s ^ 3) := by gcongr
        _ = (2 * π * s ^ 2)⁻¹ := by field_simp
        _ ≤ (s ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hs_pos) (by nlinarith [pi_gt_three, sq_pos_of_pos hs_pos])
        _ ≤ (‖w‖ ^ 2)⁻¹ := hinv_le2
        _ ≤ (‖w‖ ^ 3)⁻¹ := hmono23
    have hp1y : |-w.2 / (2 * π * s ^ 3)| ≤ (‖w‖ ^ 3)⁻¹ := by
      rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * π * s ^ 3)]
      calc |w.2| / (2 * π * s ^ 3) ≤ s / (2 * π * s ^ 3) := by gcongr
        _ = (2 * π * s ^ 2)⁻¹ := by field_simp
        _ ≤ (s ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hs_pos) (by nlinarith [pi_gt_three, sq_pos_of_pos hs_pos])
        _ ≤ (‖w‖ ^ 2)⁻¹ := hinv_le2
        _ ≤ (‖w‖ ^ 3)⁻¹ := hmono23
    have hq0 : |(2 * π * s ^ 3)⁻¹| ≤ (‖w‖ ^ 3)⁻¹ := by
      rw [abs_of_pos (by positivity)]
      calc (2 * π * s ^ 3)⁻¹ ≤ (s ^ 3)⁻¹ := inv_anti₀ (pow_pos hs_pos 3)
            (by nlinarith [pi_gt_three, pow_pos hs_pos 3])
        _ ≤ (‖w‖ ^ 3)⁻¹ := hinv_le3
    have hq1x : |w.1 * (-3 * w.1 / (2 * π * s ^ 5))| ≤ (‖w‖ ^ 3)⁻¹ := by
      rw [abs_mul, abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos (by positivity : 0 < 2 * π * s ^ 5)]
      calc |w.1| * (3 * |w.1| / (2 * π * s ^ 5))
          ≤ s * (3 * s / (2 * π * s ^ 5)) := by gcongr
        _ = 3 / (2 * π) * (s ^ 3)⁻¹ := by field_simp
        _ ≤ 1 * (s ^ 3)⁻¹ := by
            gcongr; rw [div_le_one (by positivity)]; linarith [pi_gt_three]
        _ = (s ^ 3)⁻¹ := one_mul _
        _ ≤ (‖w‖ ^ 3)⁻¹ := hinv_le3
    have hq1y : |w.1 * (-3 * w.2 / (2 * π * s ^ 5))| ≤ (‖w‖ ^ 3)⁻¹ := by
      rw [abs_mul, abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos (by positivity : 0 < 2 * π * s ^ 5)]
      calc |w.1| * (3 * |w.2| / (2 * π * s ^ 5))
          ≤ s * (3 * s / (2 * π * s ^ 5)) := by gcongr
        _ = 3 / (2 * π) * (s ^ 3)⁻¹ := by field_simp
        _ ≤ 1 * (s ^ 3)⁻¹ := by
            gcongr; rw [div_le_one (by positivity)]; linarith [pi_gt_three]
        _ = (s ^ 3)⁻¹ := one_mul _
        _ ≤ (‖w‖ ^ 3)⁻¹ := hinv_le3
    have hwx_inv : |w.1 * (2 * π * s ^ 3)⁻¹| ≤ (‖w‖ ^ 3)⁻¹ := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * π * s ^ 3)⁻¹)]
      calc |w.1| * (2 * π * s ^ 3)⁻¹ ≤ s * (2 * π * s ^ 3)⁻¹ := by gcongr
        _ = (2 * π * s ^ 2)⁻¹ := by field_simp
        _ ≤ (s ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hs_pos) (by nlinarith [pi_gt_three, sq_pos_of_pos hs_pos])
        _ ≤ (‖w‖ ^ 2)⁻¹ := hinv_le2
        _ ≤ (‖w‖ ^ 3)⁻¹ := hmono23
    -- Expand linear map applied to `v` and bound term by term
    simp [Real.norm_eq_abs, ← hsdef]
    set t1 := deriv ϱ.toFun w.1 * ϱ.toFun w.2 * (-w.1 / (2 * π * s ^ 3) * v.1 + -w.2 / (2 * π * s ^ 3) * v.2)
    set t2 := (2 * π * s)⁻¹ * (deriv ϱ.toFun w.1 * (deriv ϱ.toFun w.2 * v.2) + ϱ.toFun w.2 * (deriv (deriv ϱ.toFun) w.1 * v.1))
    set t3 := ϱ.toFun w.1 * ϱ.toFun w.2 * w.1 * (-3 * w.1 / (2 * π * s ^ 5) * v.1 + -3 * w.2 / (2 * π * s ^ 5) * v.2)
    set t4 := (2 * π * s ^ 3)⁻¹ * (ϱ.toFun w.1 * ϱ.toFun w.2 * v.1 + w.1 * (ϱ.toFun w.1 * (deriv ϱ.toFun w.2 * v.2) + ϱ.toFun w.2 * (deriv ϱ.toFun w.1 * v.1)))
    have hval : deriv ϱ.toFun w.1 * ϱ.toFun w.2 * (-w.1 / (2 * π * s ^ 3) * v.1) +
            deriv ϱ.toFun w.1 * ϱ.toFun w.2 * (-w.2 / (2 * π * s ^ 3) * v.2) +
          (s⁻¹ * (π⁻¹ * 2⁻¹) * (deriv ϱ.toFun w.1 * (deriv ϱ.toFun w.2 * v.2)) +
            s⁻¹ * (π⁻¹ * 2⁻¹) * (ϱ.toFun w.2 * (deriv (deriv ϱ.toFun) w.1 * v.1))) -
        (ϱ.toFun w.1 * ϱ.toFun w.2 * w.1 * (-(3 * w.1) / (2 * π * s ^ 5) * v.1) +
            ϱ.toFun w.1 * ϱ.toFun w.2 * w.1 * (-(3 * w.2) / (2 * π * s ^ 5) * v.2) +
          ((s ^ 3)⁻¹ * (π⁻¹ * 2⁻¹) * (ϱ.toFun w.1 * ϱ.toFun w.2 * v.1) +
            ((s ^ 3)⁻¹ * (π⁻¹ * 2⁻¹) * (w.1 * (ϱ.toFun w.1 * (deriv ϱ.toFun w.2 * v.2))) +
              (s ^ 3)⁻¹ * (π⁻¹ * 2⁻¹) * (w.1 * (ϱ.toFun w.2 * (deriv ϱ.toFun w.1 * v.1)))))) =
        (t1 + t2) - (t3 + t4) := by
      dsimp only [t1, t2, t3, t4]; field_simp
    rw [hval]
    have htri : |(t1 + t2) - (t3 + t4)| ≤ |t1| + |t2| + |t3| + |t4| := by
      calc |(t1 + t2) - (t3 + t4)| ≤ |t1 + t2| + |t3 + t4| := abs_sub _ _
        _ ≤ (|t1| + |t2|) + (|t3| + |t4|) := add_le_add (abs_add_le _ _) (abs_add_le _ _)
        _ = _ := by ring
    refine htri.trans ?_
    have ht1 : |t1| ≤ 2 * B * (‖w‖ ^ 3)⁻¹ * ‖v‖ := by
      dsimp only [t1]
      rw [abs_mul, abs_mul]
      have ha : |-w.1 / (2 * π * s ^ 3) * v.1 + -w.2 / (2 * π * s ^ 3) * v.2| ≤
          2 * (‖w‖ ^ 3)⁻¹ * ‖v‖ := by
        calc _ ≤ |-w.1 / (2 * π * s ^ 3) * v.1| + |-w.2 / (2 * π * s ^ 3) * v.2| := abs_add_le _ _
          _ = |-w.1 / (2 * π * s ^ 3)| * |v.1| + |-w.2 / (2 * π * s ^ 3)| * |v.2| := by rw [abs_mul, abs_mul]
          _ ≤ (‖w‖ ^ 3)⁻¹ * ‖v‖ + (‖w‖ ^ 3)⁻¹ * ‖v‖ := by gcongr
          _ = 2 * (‖w‖ ^ 3)⁻¹ * ‖v‖ := by ring
      calc |deriv ϱ.toFun w.1| * |ϱ.toFun w.2| * |-w.1 / (2 * π * s ^ 3) * v.1 + -w.2 / (2 * π * s ^ 3) * v.2|
          ≤ B * 1 * (2 * (‖w‖ ^ 3)⁻¹ * ‖v‖) := by gcongr
        _ = 2 * B * (‖w‖ ^ 3)⁻¹ * ‖v‖ := by ring
    have ht2 : |t2| ≤ (B ^ 2 + B) * (‖w‖ ^ 3)⁻¹ * ‖v‖ := by
      dsimp only [t2]
      rw [abs_mul]
      have ha : |deriv ϱ.toFun w.1 * (deriv ϱ.toFun w.2 * v.2) + ϱ.toFun w.2 * (deriv (deriv ϱ.toFun) w.1 * v.1)| ≤
          (B ^ 2 + B) * ‖v‖ := by
        have h1 : |deriv ϱ.toFun w.1| * (|deriv ϱ.toFun w.2| * |v.2|) ≤ B * (B * ‖v‖) :=
          mul_le_mul hd1 (mul_le_mul hd2 hv2 (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
        have h2 : |ϱ.toFun w.2| * (|deriv (deriv ϱ.toFun) w.1| * |v.1|) ≤ 1 * (B * ‖v‖) :=
          mul_le_mul hϱ2 (mul_le_mul hdd1 hv1 (abs_nonneg _) (by positivity)) (by positivity) zero_le_one
        have h3 := abs_add_le (deriv ϱ.toFun w.1 * (deriv ϱ.toFun w.2 * v.2))
          (ϱ.toFun w.2 * (deriv (deriv ϱ.toFun) w.1 * v.1))
        simp only [abs_mul] at h3
        linarith
      have hm := mul_le_mul hp0 ha (abs_nonneg _) (by positivity)
      linarith
    have ht3 : |t3| ≤ 2 * (‖w‖ ^ 3)⁻¹ * ‖v‖ := by
      have heq : t3 = ϱ.toFun w.1 * ϱ.toFun w.2 *
          ((w.1 * (-3 * w.1 / (2 * π * s ^ 5))) * v.1 + (w.1 * (-3 * w.2 / (2 * π * s ^ 5))) * v.2) := by
        dsimp only [t3]; ring
      rw [heq, abs_mul, abs_mul]
      have ha : |(w.1 * (-3 * w.1 / (2 * π * s ^ 5))) * v.1 + (w.1 * (-3 * w.2 / (2 * π * s ^ 5))) * v.2| ≤
          2 * (‖w‖ ^ 3)⁻¹ * ‖v‖ := by
        have h1 := mul_le_mul hq1x hv1 (abs_nonneg _) (by positivity)
        have h2 := mul_le_mul hq1y hv2 (abs_nonneg _) (by positivity)
        have h3 := abs_add_le ((w.1 * (-3 * w.1 / (2 * π * s ^ 5))) * v.1)
          ((w.1 * (-3 * w.2 / (2 * π * s ^ 5))) * v.2)
        rw [abs_mul (w.1 * (-3 * w.1 / (2 * π * s ^ 5))),
          abs_mul (w.1 * (-3 * w.2 / (2 * π * s ^ 5)))] at h3
        linarith
      have h12 : |ϱ.toFun w.1| * |ϱ.toFun w.2| ≤ 1 :=
        (mul_le_mul hϱ1 hϱ2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      have hm := mul_le_mul h12 ha (abs_nonneg _) zero_le_one
      linarith
    have ht4 : |t4| ≤ (2 * B + 1) * (‖w‖ ^ 3)⁻¹ * ‖v‖ := by
      have heq : t4 = (2 * π * s ^ 3)⁻¹ * (ϱ.toFun w.1 * ϱ.toFun w.2 * v.1) +
          (w.1 * (2 * π * s ^ 3)⁻¹) * (ϱ.toFun w.1 * (deriv ϱ.toFun w.2 * v.2) +
            ϱ.toFun w.2 * (deriv ϱ.toFun w.1 * v.1)) := by
        dsimp only [t4]; ring
      rw [heq]
      have ha : |(2 * π * s ^ 3)⁻¹ * (ϱ.toFun w.1 * ϱ.toFun w.2 * v.1)| ≤ (‖w‖ ^ 3)⁻¹ * ‖v‖ := by
        rw [abs_mul, abs_mul, abs_mul]
        have h12 : |ϱ.toFun w.1| * |ϱ.toFun w.2| * |v.1| ≤ ‖v‖ := by
          have h1 : |ϱ.toFun w.1| * |ϱ.toFun w.2| ≤ 1 :=
            (mul_le_mul hϱ1 hϱ2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
          have hm := mul_le_mul h1 hv1 (abs_nonneg _) zero_le_one
          linarith
        exact mul_le_mul hq0 h12 (by positivity) (by positivity)
      have hb : |(w.1 * (2 * π * s ^ 3)⁻¹) * (ϱ.toFun w.1 * (deriv ϱ.toFun w.2 * v.2) +
            ϱ.toFun w.2 * (deriv ϱ.toFun w.1 * v.1))| ≤ 2 * B * (‖w‖ ^ 3)⁻¹ * ‖v‖ := by
        rw [abs_mul]
        have hinner : |ϱ.toFun w.1 * (deriv ϱ.toFun w.2 * v.2) + ϱ.toFun w.2 * (deriv ϱ.toFun w.1 * v.1)| ≤
            2 * B * ‖v‖ := by
          have h1 := mul_le_mul hϱ1 (mul_le_mul hd2 hv2 (abs_nonneg _) (by positivity)) (by positivity) zero_le_one
          have h2 := mul_le_mul hϱ2 (mul_le_mul hd1 hv1 (abs_nonneg _) (by positivity)) (by positivity) zero_le_one
          have h3 := abs_add_le (ϱ.toFun w.1 * (deriv ϱ.toFun w.2 * v.2))
            (ϱ.toFun w.2 * (deriv ϱ.toFun w.1 * v.1))
          simp only [abs_mul] at h3
          linarith
        have hm := mul_le_mul hwx_inv hinner (abs_nonneg _) (by positivity)
        linarith
      have h3 := abs_add_le ((2 * π * s ^ 3)⁻¹ * (ϱ.toFun w.1 * ϱ.toFun w.2 * v.1))
        ((w.1 * (2 * π * s ^ 3)⁻¹) * (ϱ.toFun w.1 * (deriv ϱ.toFun w.2 * v.2) +
          ϱ.toFun w.2 * (deriv ϱ.toFun w.1 * v.1)))
      linarith
    have hsum : |t1| + |t2| + |t3| + |t4| ≤
        2 * B * (‖w‖ ^ 3)⁻¹ * ‖v‖ + (B ^ 2 + B) * (‖w‖ ^ 3)⁻¹ * ‖v‖ +
          2 * (‖w‖ ^ 3)⁻¹ * ‖v‖ + (2 * B + 1) * (‖w‖ ^ 3)⁻¹ * ‖v‖ := by linarith
    refine hsum.trans_eq ?_
    rw [hC₁def]; ring

/-- The kernel `K_op ϱ x y : ℝ →L[ℝ] ℝ` on `P2 = Fin 2 → ℝ`, given by multiplication by
`k1 ϱ (p2Prod (x - y))`. -/
def K_op (ϱ : GevreyBump) (x y : P2) : ℝ →L[ℝ] ℝ :=
  k1 ϱ (p2Prod (x - y)) • ContinuousLinearMap.id ℝ ℝ

lemma K_op_apply (ϱ : GevreyBump) (x y : P2) (c : ℝ) :
    K_op ϱ x y c = k1 ϱ (p2Prod (x - y)) * c := by
  simp [K_op, smul_eq_mul]

lemma stronglyMeasurable_K_op (ϱ : GevreyBump) :
    StronglyMeasurable (Function.uncurry (K_op ϱ)) := by
  have hm : Measurable (fun p : P2 × P2 => k1 ϱ (p2Prod (p.1 - p.2))) :=
    (measurable_k1 ϱ).comp (p2Prod.measurable.comp (measurable_fst.sub measurable_snd))
  exact (hm.smul_const (ContinuousLinearMap.id ℝ ℝ)).stronglyMeasurable

/-- Standard Calderón–Zygmund smoothness estimate and Hörmander condition for `K_op ϱ`
(and identically for `-K_op ϱ`). -/
lemma exists_hormander_K_op (ϱ : GevreyBump) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      (∀ y y' : P2, ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖K_op ϱ x y - K_op ϱ x y'‖ₑ ≤ B) ∧
      (∀ y y' : P2, ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖(-K_op ϱ x y) - (-K_op ϱ x y')‖ₑ ≤ B) := by
  obtain ⟨C₁, hC₁pos, hfd⟩ := exists_k1_fderiv_bound ϱ
  set C : ℝ≥0 := ⟨8 * C₁, by positivity⟩
  set B : ℝ≥0∞ := C * ENNReal.ofReal (4 ^ Fintype.card (Fin 2) / (2 ^ (1 : ℝ) - 1))
  have hB_ne : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hsmooth : ∀ (x y y' : P2), 2 * dist y y' < dist x y' →
      ‖K_op ϱ x y - K_op ϱ x y'‖ ≤
        C * (dist y y' ^ (1 : ℝ) * dist x y' ^ (-(Fintype.card (Fin 2) + (1 : ℝ)))) := by
    intro x y y' hdist
    have hnorm_sub : ‖K_op ϱ x y - K_op ϱ x y'‖ =
        |k1 ϱ (p2Equiv (x - y)) - k1 ϱ (p2Equiv (x - y'))| := by
      have : K_op ϱ x y - K_op ϱ x y' =
          (k1 ϱ (p2Equiv (x - y)) - k1 ϱ (p2Equiv (x - y'))) • ContinuousLinearMap.id ℝ ℝ := by
        ext; simp [K_op, p2Equiv_eq_p2Prod]
      rw [this, norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one]
    rw [hnorm_sub]
    set a : ℝ × ℝ := p2Equiv (x - y')
    set b : ℝ × ℝ := p2Equiv (x - y)
    have ha_norm : ‖a‖ = dist x y' := by rw [p2Equiv.norm_map, dist_eq_norm]
    have hab_norm : ‖b - a‖ = dist y y' := by
      rw [← map_sub, p2Equiv.norm_map]
      have : (x - y) - (x - y') = -(y - y') := by abel
      rw [this, norm_neg, dist_eq_norm]
    have hpos : 0 < dist x y' := lt_of_le_of_lt (by positivity) hdist
    have hseg : ∀ w ∈ segment ℝ a b, dist x y' / 2 ≤ ‖w‖ := by
      intro w hw
      rw [segment_eq_image] at hw
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hw
      dsimp only
      have heq : (1 - t) • a + t • b = a + t • (b - a) := by module
      rw [heq]
      have htri : ‖a‖ ≤ ‖a + t • (b - a)‖ + ‖t • (b - a)‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (a + t • (b - a)) (t • (b - a))
      have htb : ‖t • (b - a)‖ ≤ dist y y' := by
        rw [norm_smul, Real.norm_of_nonneg ht0, hab_norm]
        exact mul_le_of_le_one_left dist_nonneg ht1
      linarith [ha_norm]
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (s := segment ℝ a b) (f := k1 ϱ)
      (C := C₁ * ((dist x y' / 2) ^ (3 : ℕ))⁻¹)
      (fun w hw => (hfd w (by
        intro h0; have := hseg w hw; rw [h0, norm_zero] at this; linarith)).1)
      (fun w hw => by
        have hw_pos : 0 < dist x y' / 2 := half_pos hpos
        have hw_ge := hseg w hw
        have hne : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw_ge; linarith
        refine (hfd w hne).2.trans ?_
        gcongr)
      (convex_segment a b) (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
    rw [Real.norm_eq_abs, hab_norm] at hmvt
    refine hmvt.trans_eq ?_
    have hCval : (C : ℝ) = 8 * C₁ := rfl
    rw [hCval, Fintype.card_fin, Nat.cast_ofNat, Real.rpow_one]
    have hpow3 : dist x y' ^ (-(2 + 1 : ℝ)) = (dist x y' ^ (3 : ℕ))⁻¹ := by
      rw [show -(2 + 1 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg dist_nonneg,
        Real.rpow_natCast]
    rw [hpow3]
    field_simp
    ring
  refine ⟨B, hB_ne, ?_, ?_⟩
  · intro y y'
    exact TauCeti.setLIntegral_enorm_sub_le_of_norm_sub_le_mul_rpow_pi
      (K := K_op ϱ) (C := C) (δ := 1) zero_lt_one (fun x hx => hsmooth x y y' hx)
  · intro y y'
    refine (lintegral_congr fun x => ?_).trans_le
      (TauCeti.setLIntegral_enorm_sub_le_of_norm_sub_le_mul_rpow_pi
        (K := K_op ϱ) (C := C) (δ := 1) zero_lt_one (fun x hx => hsmooth x y y' hx))
    have : (-K_op ϱ x y) - (-K_op ϱ x y') = -(K_op ϱ x y - K_op ϱ x y') := by abel
    rw [this, eNorm_neg]

/-! ### 3. The bounded `L²` operator `T_kd ϱ`, skew-adjointness, and off-ball representation -/

/-- Directional singular integral operator `f ↦ ∫ Gcut ϱ 1 y * ∂₁f(z - y) dy` on `ℝ × ℝ`. -/
def KdDir1 (ϱ : GevreyBump) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ y : ℝ × ℝ, Gcut ϱ 1 y * fderiv ℝ f (z - y) (1, 0)

/-- Transfer of `KdDir1` to `P2 = Fin 2 → ℝ`. -/
def KdDir1P (ϱ : GevreyBump) (f : P2 → ℝ) (x : P2) : ℝ :=
  KdDir1 ϱ (f ∘ p2Equiv.symm) (p2Equiv x)

lemma KdDir1_eq_Kd_snd (ϱ : GevreyBump) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) (z : ℝ × ℝ) :
    KdDir1 ϱ f z = (Kd ϱ 1 f z).2 := by
  rw [Kd_one_apply ϱ hf hsupp z]; rfl

lemma KdDir1_continuous (ϱ : GevreyBump) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) :
    Continuous (KdDir1 ϱ f) := by
  have hg'c : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  obtain ⟨M1, hM1⟩ := hg'c.bounded_above_of_compact_support (hsupp.fderiv ℝ)
  refine continuous_of_dominated (bound := fun y => |Gcut ϱ 1 y| * M1) ?_ ?_ ?_ ?_
  · intro z
    have h2 : Continuous fun y : ℝ × ℝ => fderiv ℝ f (z - y) (1, 0) :=
      (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
        (hg'c.comp (continuous_const.sub continuous_id))
    exact ((measurable_Gcut ϱ 1).mul h2.measurable).aestronglyMeasurable
  · intro z
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hle : |fderiv ℝ f (z - y) (1, 0)| ≤ M1 := by
      have h1 : ‖fderiv ℝ f (z - y) (1, 0)‖ ≤ ‖fderiv ℝ f (z - y)‖ * ‖((1, 0) : ℝ × ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have hnorm : ‖((1, 0) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
      rw [hnorm, mul_one, Real.norm_eq_abs] at h1
      exact h1.trans (hM1 (z - y))
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  · exact (integrable_Gcut_one ϱ).norm.mul_const M1
  · refine Eventually.of_forall fun y => ?_
    have h2 : Continuous fun z : ℝ × ℝ => fderiv ℝ f (z - y) (1, 0) :=
      (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
        (hg'c.comp (continuous_id.sub continuous_const))
    exact continuous_const.mul h2

lemma KdDir1_integrand_integrable (ϱ : GevreyBump) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) (z : ℝ × ℝ) :
    Integrable (fun y : ℝ × ℝ => Gcut ϱ 1 y * fderiv ℝ f (z - y) (1, 0)) := by
  have hg'c : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  obtain ⟨M1, hM1⟩ := hg'c.bounded_above_of_compact_support (hsupp.fderiv ℝ)
  refine ((integrable_Gcut_one ϱ).norm.mul_const M1).mono' ?_ (Eventually.of_forall fun y => ?_)
  · have h2 : Continuous fun y : ℝ × ℝ => fderiv ℝ f (z - y) (1, 0) :=
      (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
        (hg'c.comp (continuous_const.sub continuous_id))
    exact ((measurable_Gcut ϱ 1).mul h2.measurable).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    have hle : |fderiv ℝ f (z - y) (1, 0)| ≤ M1 := by
      have h1 : ‖fderiv ℝ f (z - y) (1, 0)‖ ≤ ‖fderiv ℝ f (z - y)‖ * ‖((1, 0) : ℝ × ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have hnorm : ‖((1, 0) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
      rw [hnorm, mul_one, Real.norm_eq_abs] at h1
      exact h1.trans (hM1 (z - y))
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)

lemma KdDir1_add (ϱ : GevreyBump) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) (z : ℝ × ℝ) :
    KdDir1 ϱ (f + g) z = KdDir1 ϱ f z + KdDir1 ϱ g z := by
  simp only [KdDir1]
  rw [← integral_add (KdDir1_integrand_integrable ϱ hf hfs z) (KdDir1_integrand_integrable ϱ hg hgs z)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  have hfd : fderiv ℝ (f + g) (z - y) = fderiv ℝ f (z - y) + fderiv ℝ g (z - y) :=
    fderiv_add (hf.differentiable (by simp) _) (hg.differentiable (by simp) _)
  simp [hfd, mul_add]

lemma KdDir1_smul (ϱ : GevreyBump) (c : ℝ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (z : ℝ × ℝ) :
    KdDir1 ϱ (c • f) z = c * KdDir1 ϱ f z := by
  simp only [KdDir1, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  have hfd : fderiv ℝ (c • f) (z - y) = c • fderiv ℝ f (z - y) :=
    fderiv_const_smul (hf.differentiable (by simp) _) c
  simp [hfd]; ring

/-- `L²` boundedness of `KdDir1` on `C¹_c(ℝ²)`, directly from `Kd_L2_bound_proved`. -/
lemma exists_KdDir1_L2_bound (ϱ : GevreyBump) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ 1 f → HasCompactSupport f →
      MemLp (KdDir1 ϱ f) 2 volume ∧
      eLpNorm (KdDir1 ϱ f) 2 volume ≤ ENNReal.ofReal C₂ * eLpNorm f 2 volume := by
  obtain ⟨C, hC⟩ := Kd_L2_bound_proved ϱ
  set C₂ : ℝ := √(max C 0)
  refine ⟨C₂, Real.sqrt_nonneg _, fun {f} hf hsupp => ?_⟩
  obtain ⟨hint, hbd⟩ := hC 1 zero_lt_one f hf hsupp
  have hle_pt : ∀ z : ℝ × ℝ, |KdDir1 ϱ f z| ≤ ‖Kd ϱ 1 f z‖ := fun z => by
    rw [KdDir1_eq_Kd_snd ϱ hf hsupp z, Prod.norm_def, Real.norm_eq_abs]
    exact le_max_right _ _
  have hsq_int : Integrable (fun z => KdDir1 ϱ f z ^ 2) := by
    refine hint.mono' ((KdDir1_continuous ϱ hf hsupp).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hle_pt z) 2
  have hmem : MemLp (KdDir1 ϱ f) 2 volume := by
    rw [memLp_two_iff_integrable_sq (KdDir1_continuous ϱ hf hsupp).aestronglyMeasurable]
    exact hsq_int
  refine ⟨hmem, ?_⟩
  have hf_mem : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hsupp
  have hsq_bd : ∫ z, KdDir1 ϱ f z ^ 2 ≤ C₂ ^ 2 * ∫ z, f z ^ 2 := by
    have h1 : ∫ z, KdDir1 ϱ f z ^ 2 ≤ ∫ z, ‖Kd ϱ 1 f z‖ ^ 2 :=
      integral_mono hsq_int hint fun z => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hle_pt z) 2
    have h2 : C * ∫ z, f z ^ 2 ≤ max C 0 * ∫ z, f z ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (integral_nonneg fun _ => sq_nonneg _)
    have h3 : C₂ ^ 2 = max C 0 := Real.sq_sqrt (le_max_right _ _)
    rw [h3]; linarith
  have hsq_eq : ∀ {g : ℝ × ℝ → ℝ}, MemLp g 2 volume →
      (eLpNorm g 2 volume).toReal ^ 2 = ∫ z : ℝ × ℝ, g z ^ 2 := fun {g} hg => by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      (hg.integrable_sq.aestronglyMeasurable)]
    congr 1
    refine lintegral_congr fun z => ?_
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hreal_sq : (eLpNorm (KdDir1 ϱ f) 2 volume).toReal ^ 2 ≤
      (C₂ * (eLpNorm f 2 volume).toReal) ^ 2 := by
    rw [mul_pow, hsq_eq hmem, hsq_eq hf_mem]
    exact hsq_bd
  have hC₂_nn : 0 ≤ C₂ := Real.sqrt_nonneg _
  have hreal : (eLpNorm (KdDir1 ϱ f) 2 volume).toReal ≤ C₂ * (eLpNorm f 2 volume).toReal := by
    have hprod_nn : 0 ≤ C₂ * (eLpNorm f 2 volume).toReal := mul_nonneg hC₂_nn ENNReal.toReal_nonneg
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (KdDir1 ϱ f) 2 volume), hprod_nn]
  rw [← ENNReal.ofReal_toReal hmem.eLpNorm_lt_top.ne, ← ENNReal.ofReal_toReal hf_mem.eLpNorm_lt_top.ne,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The subspace `C¹_c(P2)` of compactly supported `C¹` real functions on `P2 = Fin 2 → ℝ`. -/
def Cc1P2 : Submodule ℝ (P2 → ℝ) where
  carrier := {f | ContDiff ℝ 1 f ∧ HasCompactSupport f}
  add_mem' := fun ⟨hf1, hf2⟩ ⟨hg1, hg2⟩ => ⟨hf1.add hg1, hf2.add hg2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' := fun _ _ ⟨hf1, hf2⟩ => ⟨contDiff_const.smul hf1, hf2.smul_left⟩

/-- Embedding `C¹_c(P2) →ₗ[ℝ] L²(P2)`. -/
def embedCc1 : Cc1P2 →ₗ[ℝ] Lp ℝ 2 (volume : Measure P2) where
  toFun f := (f.2.1.continuous.memLp_of_hasCompactSupport f.2.2).toLp f.1
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(f.2.1.continuous.memLp_of_hasCompactSupport f.2.2).coeFn_toLp,
      (g.2.1.continuous.memLp_of_hasCompactSupport g.2.2).coeFn_toLp,
      ((f + g).2.1.continuous.memLp_of_hasCompactSupport (f + g).2.2).coeFn_toLp,
      Lp.coeFn_add ((f.2.1.continuous.memLp_of_hasCompactSupport f.2.2).toLp f.1)
        ((g.2.1.continuous.memLp_of_hasCompactSupport g.2.2).toLp g.1)] with x h1 h2 h3 h4
    rw [h3, h4, Pi.add_apply, h1, h2]; rfl
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(f.2.1.continuous.memLp_of_hasCompactSupport f.2.2).coeFn_toLp,
      ((c • f).2.1.continuous.memLp_of_hasCompactSupport (c • f).2.2).coeFn_toLp,
      Lp.coeFn_smul c ((f.2.1.continuous.memLp_of_hasCompactSupport f.2.2).toLp f.1)] with x h1 h2 h3
    rw [RingHom.id_apply, h2, h3, Pi.smul_apply, h1]; rfl

lemma KdDir1P_memLp_two (ϱ : GevreyBump) (f : Cc1P2) :
    MemLp (KdDir1P ϱ f.1) 2 (volume : Measure P2) := by
  obtain ⟨_, _, hbd⟩ := exists_KdDir1_L2_bound ϱ
  have h1 : ContDiff ℝ 1 (f.1 ∘ p2Equiv.symm) := f.2.1.comp p2Equiv.symm.contDiff
  have h2 : HasCompactSupport (f.1 ∘ p2Equiv.symm) := f.2.2.comp_homeomorph p2Equiv.symm.toHomeomorph
  have hm := (hbd h1 h2).1
  have heq : KdDir1P ϱ f.1 = KdDir1 ϱ (f.1 ∘ p2Equiv.symm) ∘ p2Prod := rfl
  rw [heq]
  exact hm.comp_measurePreserving mp_p2Prod

/-- The linear map `KdDir1P ϱ : C¹_c(P2) →ₗ[ℝ] L²(P2)`. -/
def kdDir1Lin (ϱ : GevreyBump) : Cc1P2 →ₗ[ℝ] Lp ℝ 2 (volume : Measure P2) where
  toFun f := (KdDir1P_memLp_two ϱ f).toLp (KdDir1P ϱ f.1)
  map_add' f g := by
    apply Lp.ext
    have hf1 : ContDiff ℝ 1 (f.1 ∘ p2Equiv.symm) := f.2.1.comp p2Equiv.symm.contDiff
    have hf2 : HasCompactSupport (f.1 ∘ p2Equiv.symm) := f.2.2.comp_homeomorph p2Equiv.symm.toHomeomorph
    have hg1 : ContDiff ℝ 1 (g.1 ∘ p2Equiv.symm) := g.2.1.comp p2Equiv.symm.contDiff
    have hg2 : HasCompactSupport (g.1 ∘ p2Equiv.symm) := g.2.2.comp_homeomorph p2Equiv.symm.toHomeomorph
    filter_upwards [(KdDir1P_memLp_two ϱ f).coeFn_toLp, (KdDir1P_memLp_two ϱ g).coeFn_toLp,
      (KdDir1P_memLp_two ϱ (f + g)).coeFn_toLp,
      Lp.coeFn_add ((KdDir1P_memLp_two ϱ f).toLp (KdDir1P ϱ f.1))
        ((KdDir1P_memLp_two ϱ g).toLp (KdDir1P ϱ g.1))] with x h1 h2 h3 h4
    rw [h3, h4, Pi.add_apply, h1, h2]
    exact KdDir1_add ϱ hf1 hf2 hg1 hg2 (p2Equiv x)
  map_smul' c f := by
    apply Lp.ext
    have hf1 : ContDiff ℝ 1 (f.1 ∘ p2Equiv.symm) := f.2.1.comp p2Equiv.symm.contDiff
    filter_upwards [(KdDir1P_memLp_two ϱ f).coeFn_toLp,
      (KdDir1P_memLp_two ϱ (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((KdDir1P_memLp_two ϱ f).toLp (KdDir1P ϱ f.1))] with x h1 h2 h3
    rw [RingHom.id_apply, h2, h3, Pi.smul_apply, h1, smul_eq_mul]
    exact KdDir1_smul ϱ c hf1 (p2Equiv x)

lemma exists_norm_kdDir1Lin_le (ϱ : GevreyBump) :
    ∃ C : ℝ, ∀ f : Cc1P2, ‖kdDir1Lin ϱ f‖ ≤ C * ‖embedCc1 f‖ := by
  obtain ⟨C₂, hC₂0, hbd⟩ := exists_KdDir1_L2_bound ϱ
  refine ⟨C₂, fun f => ?_⟩
  have h1 : ContDiff ℝ 1 (f.1 ∘ p2Equiv.symm) := f.2.1.comp p2Equiv.symm.contDiff
  have h2 : HasCompactSupport (f.1 ∘ p2Equiv.symm) := f.2.2.comp_homeomorph p2Equiv.symm.toHomeomorph
  have hle := (hbd h1 h2).2
  have hlhs : ‖kdDir1Lin ϱ f‖ = (eLpNorm (KdDir1 ϱ (f.1 ∘ p2Equiv.symm)) 2 volume).toReal := by
    rw [Lp.norm_def]
    congr 1
    rw [show eLpNorm (kdDir1Lin ϱ f) 2 volume = eLpNorm (KdDir1P ϱ f.1) 2 volume from
      eLpNorm_congr_ae (KdDir1P_memLp_two ϱ f).coeFn_toLp]
    have heq : KdDir1P ϱ f.1 = KdDir1 ϱ (f.1 ∘ p2Equiv.symm) ∘ p2Prod := rfl
    rw [heq]
    exact eLpNorm_comp_measurePreserving (KdDir1_continuous ϱ h1 h2).aestronglyMeasurable mp_p2Prod
  have hrhs : ‖embedCc1 f‖ = (eLpNorm (f.1 ∘ p2Equiv.symm) 2 volume).toReal := by
    rw [Lp.norm_def]
    congr 1
    rw [show eLpNorm (embedCc1 f) 2 volume = eLpNorm f.1 2 volume from
      eLpNorm_congr_ae (f.2.1.continuous.memLp_of_hasCompactSupport f.2.2).coeFn_toLp]
    have heq : f.1 = (f.1 ∘ p2Equiv.symm) ∘ p2Prod := by
      funext x; simp [Function.comp_apply, p2Equiv_symm_eq_p2Prod_symm]
    rw [heq]
    exact eLpNorm_comp_measurePreserving h1.continuous.aestronglyMeasurable mp_p2Prod
  rw [hlhs, hrhs]
  have hne : ENNReal.ofReal C₂ * eLpNorm (f.1 ∘ p2Equiv.symm) 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (h1.continuous.memLp_of_hasCompactSupport h2).eLpNorm_lt_top.ne
  have h := ENNReal.toReal_mono hne hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₂0] at h

/-- If `b : P2 → ℝ` vanishes a.e. outside `closedBall y r`, then its mollification by `φ`
vanishes everywhere outside `closedBall y (r + φ.rOut)`. -/
lemma mollify_eq_zero_of_notMem_closedBall {b : P2 → ℝ} {y : P2} {r : ℝ}
    (hb : ∀ᵐ x, x ∉ closedBall y r → b x = 0) (φ : ContDiffBump (0 : P2))
    {x : P2} (hx : x ∉ closedBall y (r + φ.rOut)) :
    (φ.normed volume ⋆[lsmul ℝ ℝ, volume] b) x = 0 := by
  change ∫ t : P2, φ.normed volume t • b (x - t) = 0
  have hae : ∀ᵐ t : P2, φ.normed volume t • b (x - t) = 0 := by
    have hshift : ∀ᵐ t : P2, x - t ∉ closedBall y r → b (x - t) = 0 :=
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hb
    filter_upwards [hshift] with t ht
    by_cases hball : t ∈ closedBall (0 : P2) φ.rOut
    · have hout : x - t ∉ closedBall y r := by
        intro hin
        apply hx
        rw [mem_closedBall] at hball hin ⊢
        have hd : dist x y ≤ dist (x - t) y + dist t 0 := by
          rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, sub_zero]
          have : x - y = (x - t - y) + t := by abel
          rw [this]; exact norm_add_le _ _
        linarith
      rw [ht hout, smul_zero]
    · have hzero : φ.normed volume t = 0 := by
        have hnot : t ∉ ball (0 : P2) φ.rOut := fun h => hball (ball_subset_closedBall h)
        have hφ0 : φ t = 0 := Function.notMem_support.1 (by rwa [φ.support_eq])
        rw [ContDiffBump.normed_def, hφ0, zero_div]
      rw [hzero, zero_smul]
  rw [integral_congr_ae hae, integral_zero]

/-- Smooth compactly supported mollification of an `L²` function supported a.e. in a closed ball. -/
lemma mollify_mem_Cc1P2 {b : P2 → ℝ} (hb_mem : MemLp b 2 (volume : Measure P2))
    {y : P2} {r : ℝ} (hb : ∀ᵐ x, x ∉ closedBall y r → b x = 0) (φ : ContDiffBump (0 : P2)) :
    ContDiff ℝ 1 (φ.normed volume ⋆[lsmul ℝ ℝ, volume] b) ∧
    HasCompactSupport (φ.normed volume ⋆[lsmul ℝ ℝ, volume] b) := by
  refine ⟨φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (φ.contDiff_normed (n := (1 : ℕ∞))) (hb_mem.locallyIntegrable one_le_two), ?_⟩
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y (r + φ.rOut)) ?_
  intro x hx
  by_contra hnot
  exact hx (mollify_eq_zero_of_notMem_closedBall hb φ hnot)

/-- Density of `C¹_c(P2)` in `L²(P2)` via ball truncation + `TauCeti` mollification. -/
lemma denseRange_embedCc1 : DenseRange embedCc1 := by
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
  intro g
  rw [Metric.mem_closure_iff]
  intro ε hε
  -- Step 1: truncate `g` to `closedBall 0 R` for large `R`
  have htrunc : Tendsto (fun n : ℕ =>
      eLpNorm (Set.indicator (closedBall (0 : P2) (n : ℝ)) (g : P2 → ℝ) - (g : P2 → ℝ)) 2 volume)
      atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ =>
        ∫ x : P2, (Set.indicator (closedBall (0 : P2) (n : ℝ)) (g : P2 → ℝ) x - g x) ^ 2)
        atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ : P2, (0 : ℝ) by simp]
      refine tendsto_integral_of_dominated_convergence (bound := fun x => (g x) ^ 2) ?_ ?_ ?_ ?_
      · intro n
        exact (((Lp.aestronglyMeasurable g).indicator measurableSet_closedBall).sub
          (Lp.aestronglyMeasurable g)).pow 2
      · exact (Lp.memLp g).integrable_sq
      · intro n
        refine Eventually.of_forall fun x => ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hx : x ∈ closedBall (0 : P2) (n : ℝ)
        · rw [Set.indicator_of_mem hx, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
        · rw [Set.indicator_of_notMem hx, zero_sub, neg_sq]
      · refine Eventually.of_forall fun x => ?_
        obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have hx : x ∈ closedBall (0 : P2) (n : ℝ) := by
          rw [mem_closedBall, dist_zero_right]
          exact hN.le.trans (Nat.cast_le.2 hn)
        rw [Set.indicator_of_mem hx, sub_self, zero_pow two_ne_zero]
    have hconv : ∀ n : ℕ, eLpNorm (Set.indicator (closedBall (0 : P2) (n : ℝ)) (g : P2 → ℝ) -
        (g : P2 → ℝ)) 2 volume =
        ENNReal.ofReal (√(∫ x : P2, (Set.indicator (closedBall (0 : P2) (n : ℝ)) (g : P2 → ℝ) x - g x) ^ 2)) := by
      intro n
      have hmem : MemLp (Set.indicator (closedBall (0 : P2) (n : ℝ)) (g : P2 → ℝ) - (g : P2 → ℝ)) 2 volume :=
        (MemLp.indicator (measurableSet_closedBall (x := (0 : P2))).nullMeasurableSet (Lp.memLp g)).sub (Lp.memLp g)
      rw [← ENNReal.ofReal_toReal hmem.eLpNorm_lt_top.ne]
      congr 1
      have hsq_eq : (eLpNorm (Set.indicator (closedBall (0 : P2) (n : ℝ)) (g : P2 → ℝ) - (g : P2 → ℝ)) 2 volume).toReal ^ 2 =
          ∫ x : P2, (Set.indicator (closedBall (0 : P2) (n : ℝ)) (g : P2 → ℝ) x - g x) ^ 2 := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmem.aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat, one_div]
        rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
        norm_num
        have hasm : AEStronglyMeasurable (fun x : P2 => (Set.indicator (closedBall (0 : P2) (n : ℝ)) (g : P2 → ℝ) x - g x) ^ 2) volume :=
          hmem.integrable_sq.aestronglyMeasurable
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hasm]
        congr 1
        refine lintegral_congr fun x => ?_
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [← hsq_eq, Real.sqrt_sq ENNReal.toReal_nonneg]
    simp_rw [hconv]
    have h0 : ENNReal.ofReal (√(0 : ℝ)) = 0 := by simp
    rw [← h0]
    exact (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.tendsto.comp hsq
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (half_pos hε)
  obtain ⟨N, hN⟩ := (htrunc.eventually (gt_mem_nhds hε2)).exists
  set b : P2 → ℝ := Set.indicator (closedBall (0 : P2) (N : ℝ)) (g : P2 → ℝ)
  have hb_mem : MemLp b 2 volume :=
    MemLp.indicator (measurableSet_closedBall (x := (0 : P2))).nullMeasurableSet (Lp.memLp g)
  have hb_supp : ∀ᵐ x, x ∉ closedBall (0 : P2) (N : ℝ) → b x = 0 :=
    Eventually.of_forall fun x hx => Set.indicator_of_notMem hx _
  -- Step 2: mollify `b` via `TauCeti.tendsto_eLpNorm_normed_convolution_sub`
  let phi : ℕ → ContDiffBump (0 : P2) := fun m =>
    ⟨1 / (2 * ((m : ℝ) + 2)), 1 / ((m : ℝ) + 2), by positivity, by
      have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      rw [div_lt_div_iff₀ (by positivity) hm]; linarith⟩
  have hphi_tendsto : Tendsto (fun m => (phi m).rOut) atTop (𝓝 0) := by
    change Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0)
    refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun m => ?_
    dsimp only [Function.comp_apply]; push_cast; ring_nf
  have hmoll := TauCeti.tendsto_eLpNorm_normed_convolution_sub (p := 2) ENNReal.ofNat_ne_top hphi_tendsto hb_mem
  obtain ⟨m, hm⟩ := (hmoll.eventually (gt_mem_nhds hε2)).exists
  set h : P2 → ℝ := (phi m).normed volume ⋆[lsmul ℝ ℝ, volume] b
  have hh_cc1 : h ∈ Cc1P2 := mollify_mem_Cc1P2 hb_mem hb_supp (phi m)
  set hLp : Lp ℝ 2 (volume : Measure P2) := embedCc1 ⟨h, hh_cc1⟩
  refine ⟨hLp, ⟨⟨h, hh_cc1⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm, Lp.norm_def]
  have hhLp_ae : (hLp : P2 → ℝ) =ᵐ[volume] h :=
    (hh_cc1.1.continuous.memLp_of_hasCompactSupport hh_cc1.2).coeFn_toLp
  have hdiff : eLpNorm (g - hLp) 2 volume = eLpNorm (h - (g : P2 → ℝ)) 2 volume := by
    rw [← eLpNorm_neg]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub g hLp, hhLp_ae] with x h1 h2
    simp only [Pi.neg_apply, Pi.sub_apply, h1, h2]
    ring
  rw [hdiff]
  have htri : eLpNorm (h - (g : P2 → ℝ)) 2 volume ≤
      eLpNorm (h - b) 2 volume + eLpNorm (b - (g : P2 → ℝ)) 2 volume := by
    have heq : h - (g : P2 → ℝ) = (h - b) + (b - (g : P2 → ℝ)) := by funext x; simp
    rw [heq]
    exact eLpNorm_add_le one_le_two
  have hlt : eLpNorm (h - (g : P2 → ℝ)) 2 volume < ENNReal.ofReal ε := by
    calc eLpNorm (h - (g : P2 → ℝ)) 2 volume
        ≤ eLpNorm (h - b) 2 volume + eLpNorm (b - (g : P2 → ℝ)) 2 volume := htri
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hm hN
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  have hle_toReal := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
  rwa [ENNReal.toReal_ofReal hε.le] at hle_toReal

/-- The unique bounded linear extension `T_kd ϱ : L²(P2) →L[ℝ] L²(P2)` of `KdDir1P ϱ`. -/
def T_kd (ϱ : GevreyBump) : Lp ℝ 2 (volume : Measure P2) →L[ℝ] Lp ℝ 2 (volume : Measure P2) :=
  (kdDir1Lin ϱ).extendOfNorm embedCc1

lemma T_kd_apply_embed (ϱ : GevreyBump) (f : Cc1P2) :
    T_kd ϱ (embedCc1 f) = kdDir1Lin ϱ f :=
  LinearMap.extendOfNorm_eq denseRange_embedCc1 (exists_norm_kdDir1Lin_le ϱ) f

/-- 1D integration by parts: `∫ deriv h = 0` for any `h ∈ C¹_c(ℝ)`. -/
lemma integral_deriv_eq_zero_of_cc1 {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hsupp : HasCompactSupport h) :
    ∫ t : ℝ, deriv h t = 0 := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set M : ℝ := max R 0 + 2
  have hM : 0 < M := by positivity
  have hzero_out : ∀ t, max R 0 + 1 ≤ |t| → h t = 0 := fun t ht => by
    by_contra hne
    have hmem : t ∈ closedBall (0 : ℝ) R := hR (subset_tsupport h hne)
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    linarith [le_max_left R 0]
  have hdzero_out : ∀ t, M ≤ |t| → deriv h t = 0 := fun t ht => by
    have hev : h =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {s : ℝ | max R 0 + 1 < |s|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds (by linarith : max R 0 + 1 < |t|)] with s hs using
        hzero_out s hs.le
    rw [hev.deriv_eq, deriv_const]
  have heq : ∫ t : ℝ, deriv h t = ∫ t in (-M)..M, deriv h t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Ioc (-M) M
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      have hge : M ≤ |t| := by
        rw [mem_Ioc] at ht; push Not at ht
        rcases le_or_gt t (-M) with h1 | h1
        · rw [abs_of_neg (by linarith)]; linarith
        · have := ht h1; rw [abs_of_nonneg (by linarith)]; linarith
      exact hdzero_out t hge
  rw [heq, intervalIntegral.integral_deriv_eq_sub
    (fun t _ => hh.differentiable (by simp) t)
    ((hh.continuous_deriv (by simp)).intervalIntegrable _ _)]
  rw [hzero_out M (by rw [abs_of_pos hM]; linarith),
    hzero_out (-M) (by rw [abs_neg, abs_of_pos hM]; linarith), sub_self]

/-- 2D horizontal integration by parts on `C¹_c(ℝ²)`:
`∫ z, ∂₁f(z - y) * g(z) = -∫ z, f(z - y) * ∂₁g(z)`. -/
private lemma integral_fderiv_fst_mul_eq_neg {f g : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) (y : ℝ × ℝ) :
    ∫ z : ℝ × ℝ, fderiv ℝ f (z - y) (1, 0) * g z =
      -(∫ z : ℝ × ℝ, f (z - y) * fderiv ℝ g z (1, 0)) := by
  have hf'c : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hg'c : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  have hi1 : Integrable (fun z : ℝ × ℝ => fderiv ℝ f (z - y) (1, 0) * g z) := by
    have hc : Continuous fun z : ℝ × ℝ => fderiv ℝ f (z - y) (1, 0) * g z :=
      ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
        (hf'c.comp (continuous_id.sub continuous_const))).mul hg.continuous
    exact hc.integrable_of_hasCompactSupport hgs.mul_left
  have hi2 : Integrable (fun z : ℝ × ℝ => f (z - y) * fderiv ℝ g z (1, 0)) := by
    have hc : Continuous fun z : ℝ × ℝ => f (z - y) * fderiv ℝ g z (1, 0) :=
      (hf.continuous.comp (continuous_id.sub continuous_const)).mul
        ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp hg'c)
    exact hc.integrable_of_hasCompactSupport
      (((hgs.fderiv ℝ).comp_left (g := fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) rfl).mul_left)
  have hprod_int : Integrable (fun z : ℝ × ℝ =>
      fderiv ℝ f (z - y) (1, 0) * g z + f (z - y) * fderiv ℝ g z (1, 0)) := hi1.add hi2
  have hsum0 : ∫ z : ℝ × ℝ, (fderiv ℝ f (z - y) (1, 0) * g z + f (z - y) * fderiv ℝ g z (1, 0)) = 0 := by
    rw [Measure.volume_eq_prod, integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z2 => ?_)
    set h : ℝ → ℝ := fun z1 => f (z1 - y.1, z2 - y.2) * g (z1, z2)
    have hh_cd : ContDiff ℝ 1 h :=
      (hf.comp ((contDiff_id.sub contDiff_const).prodMk contDiff_const)).mul
        (hg.comp (contDiff_id.prodMk contDiff_const))
    have hh_supp : HasCompactSupport h := by
      have hgs_slice : HasCompactSupport (fun z1 : ℝ => g (z1, z2)) := by
        obtain ⟨R, hR⟩ := hgs.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun z1 hz1 => ?_
        have hmem : (z1, z2) ∈ closedBall (0 : ℝ × ℝ) R := hR (subset_tsupport g hz1)
        rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff] at hmem
        exact abs_le.1 hmem.1
      exact hgs_slice.mul_left
    have hder : ∀ z1 : ℝ, deriv h z1 =
        fderiv ℝ f ((z1, z2) - y) (1, 0) * g (z1, z2) +
          f ((z1, z2) - y) * fderiv ℝ g (z1, z2) (1, 0) := fun z1 => by
      have hfa : HasDerivAt (fun t : ℝ => f (t - y.1, z2 - y.2))
          (fderiv ℝ f ((z1, z2) - y) (1, 0)) z1 := by
        have hline : HasDerivAt (fun t : ℝ => (t - y.1, z2 - y.2)) (1, 0) z1 :=
          ((hasDerivAt_id z1).sub_const y.1).prodMk (hasDerivAt_const z1 (z2 - y.2))
        exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z1 hline
      have hga : HasDerivAt (fun t : ℝ => g (t, z2)) (fderiv ℝ g (z1, z2) (1, 0)) z1 := by
        have hline : HasDerivAt (fun t : ℝ => (t, z2)) (1, 0) z1 :=
          (hasDerivAt_id z1).prodMk (hasDerivAt_const z1 z2)
        exact (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z1 hline
      exact (hfa.mul hga).deriv
    simp_rw [← hder]
    exact integral_deriv_eq_zero_of_cc1 hh_cd hh_supp
  rw [integral_add hi1 hi2] at hsum0
  linarith

/-- Skew-symmetry of `KdDir1 ϱ` on `C¹_c(ℝ²)`: `∫ z, KdDir1 ϱ f z * g z = -∫ z, f z * KdDir1 ϱ g z`. -/
lemma integral_KdDir1_mul_eq_neg (ϱ : GevreyBump) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) :
    ∫ z : ℝ × ℝ, KdDir1 ϱ f z * g z = -(∫ z : ℝ × ℝ, f z * KdDir1 ϱ g z) := by
  have hf'c : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hg'c : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  obtain ⟨Mf, hMf⟩ := hf'c.bounded_above_of_compact_support (hfs.fderiv ℝ)
  set μ2 : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := (volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))
  have hF_int : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      Gcut ϱ 1 p.2 * fderiv ℝ f (p.1 - p.2) (1, 0) * g p.1) μ2 := by
    have hmeas : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        Gcut ϱ 1 p.2 * fderiv ℝ f (p.1 - p.2) (1, 0) * g p.1) μ2 := by
      have h1 : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => Gcut ϱ 1 p.2 :=
        (measurable_Gcut ϱ 1).comp measurable_snd
      have h2 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => fderiv ℝ f (p.1 - p.2) (1, 0) :=
        (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
          (hf'c.comp (continuous_fst.sub continuous_snd))
      have h3 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => g p.1 := hg.continuous.comp continuous_fst
      exact ((h1.mul h2.measurable).mul h3.measurable).aestronglyMeasurable
    have hdom : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Mf * |g p.1| * |Gcut ϱ 1 p.2|) μ2 := by
      have h1 : Integrable (fun z : ℝ × ℝ => Mf * |g z|) :=
        (hg.continuous.integrable_of_hasCompactSupport hgs).norm.const_mul Mf
      have h2 : Integrable (fun y : ℝ × ℝ => |Gcut ϱ 1 y|) := (integrable_Gcut_one ϱ).norm
      exact h1.mul_prod h2
    refine hdom.mono' hmeas (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hle : |fderiv ℝ f (p.1 - p.2) (1, 0)| ≤ Mf := by
      have h1 : ‖fderiv ℝ f (p.1 - p.2) (1, 0)‖ ≤ ‖fderiv ℝ f (p.1 - p.2)‖ * ‖((1, 0) : ℝ × ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have hnorm : ‖((1, 0) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
      rw [hnorm, mul_one, Real.norm_eq_abs] at h1
      exact h1.trans (hMf (p.1 - p.2))
    calc |Gcut ϱ 1 p.2| * |fderiv ℝ f (p.1 - p.2) (1, 0)| * |g p.1|
        ≤ |Gcut ϱ 1 p.2| * Mf * |g p.1| := by gcongr
      _ = Mf * |g p.1| * |Gcut ϱ 1 p.2| := by ring
  have h1 : ∫ z : ℝ × ℝ, KdDir1 ϱ f z * g z =
      ∫ y : ℝ × ℝ, Gcut ϱ 1 y * ∫ z : ℝ × ℝ, fderiv ℝ f (z - y) (1, 0) * g z := by
    have hleft : ∫ z : ℝ × ℝ, KdDir1 ϱ f z * g z =
        ∫ z : ℝ × ℝ, ∫ y : ℝ × ℝ, Gcut ϱ 1 y * fderiv ℝ f (z - y) (1, 0) * g z := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [KdDir1, ← integral_mul_const]
    rw [hleft, ← integral_prod (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
          Gcut ϱ 1 p.2 * fderiv ℝ f (p.1 - p.2) (1, 0) * g p.1) hF_int,
        integral_prod_symm _ hF_int]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => by ring)
  rw [h1]
  simp_rw [integral_fderiv_fst_mul_eq_neg hf hg hgs, mul_neg, integral_neg]
  congr 1
  -- Change variable `w = z - y` (so `z = w + y`), then `y' = -y` and use `Gcut ϱ 1 (-y) = Gcut ϱ 1 y`
  have hshift : ∀ y : ℝ × ℝ,
      ∫ z : ℝ × ℝ, f (z - y) * fderiv ℝ g z (1, 0) =
        ∫ w : ℝ × ℝ, f w * fderiv ℝ g (w + y) (1, 0) := fun y => by
    have h := integral_sub_right_eq_self (μ := (volume : Measure (ℝ × ℝ)))
      (fun z : ℝ × ℝ => f z * fderiv ℝ g (z + y) (1, 0)) y
    simpa [sub_add_cancel] using h
  simp_rw [hshift]
  have hG_even : ∀ y : ℝ × ℝ, Gcut ϱ 1 (-y) = Gcut ϱ 1 y := fun y => by
    simp [Gcut, ϱ.even]
  have hF2_int : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      Gcut ϱ 1 p.1 * (f p.2 * fderiv ℝ g (p.2 + p.1) (1, 0))) μ2 := by
    obtain ⟨Mg, hMg⟩ := hg'c.bounded_above_of_compact_support (hgs.fderiv ℝ)
    have hmeas : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        Gcut ϱ 1 p.1 * (f p.2 * fderiv ℝ g (p.2 + p.1) (1, 0))) μ2 := by
      have h1 : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => Gcut ϱ 1 p.1 :=
        (measurable_Gcut ϱ 1).comp measurable_fst
      have h2 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => f p.2 := hf.continuous.comp continuous_snd
      have h3 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => fderiv ℝ g (p.2 + p.1) (1, 0) :=
        (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
          (hg'c.comp (continuous_snd.add continuous_fst))
      exact (h1.mul (h2.measurable.mul h3.measurable)).aestronglyMeasurable
    have hdom : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => |Gcut ϱ 1 p.1| * (Mg * |f p.2|)) μ2 := by
      have h1 : Integrable (fun y : ℝ × ℝ => |Gcut ϱ 1 y|) := (integrable_Gcut_one ϱ).norm
      have h2 : Integrable (fun w : ℝ × ℝ => Mg * |f w|) :=
        (hf.continuous.integrable_of_hasCompactSupport hfs).norm.const_mul Mg
      exact h1.mul_prod h2
    refine hdom.mono' hmeas (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hle : |fderiv ℝ g (p.2 + p.1) (1, 0)| ≤ Mg := by
      have h1 : ‖fderiv ℝ g (p.2 + p.1) (1, 0)‖ ≤ ‖fderiv ℝ g (p.2 + p.1)‖ * ‖((1, 0) : ℝ × ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have hnorm : ‖((1, 0) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
      rw [hnorm, mul_one, Real.norm_eq_abs] at h1
      exact h1.trans (hMg (p.2 + p.1))
    calc |Gcut ϱ 1 p.1| * (|f p.2| * |fderiv ℝ g (p.2 + p.1) (1, 0)|)
        ≤ |Gcut ϱ 1 p.1| * (|f p.2| * Mg) := by gcongr
      _ = |Gcut ϱ 1 p.1| * (Mg * |f p.2|) := by ring
  have hswap : ∫ y : ℝ × ℝ, Gcut ϱ 1 y * ∫ w : ℝ × ℝ, f w * fderiv ℝ g (w + y) (1, 0) =
      ∫ w : ℝ × ℝ, f w * ∫ y : ℝ × ℝ, Gcut ϱ 1 y * fderiv ℝ g (w + y) (1, 0) := by
    have h1 : ∫ y : ℝ × ℝ, Gcut ϱ 1 y * ∫ w : ℝ × ℝ, f w * fderiv ℝ g (w + y) (1, 0) =
        ∫ y : ℝ × ℝ, ∫ w : ℝ × ℝ, Gcut ϱ 1 y * (f w * fderiv ℝ g (w + y) (1, 0)) :=
      integral_congr_ae (Eventually.of_forall fun y => (integral_const_mul _ _).symm)
    rw [h1, ← integral_prod (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
          Gcut ϱ 1 p.1 * (f p.2 * fderiv ℝ g (p.2 + p.1) (1, 0))) hF2_int,
        integral_prod_symm _ hF2_int]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => by ring)
  rw [hswap]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only [KdDir1]
  refine congrArg (f w * ·) ?_
  have hneg := integral_neg_eq_self (fun y : ℝ × ℝ => Gcut ϱ 1 y * fderiv ℝ g (w - y) (1, 0)) volume
  rw [← hneg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [hG_even y, sub_neg_eq_add]

/-- `T_kd ϱ` is skew-adjoint on `L²(P2)`: `adjoint (T_kd ϱ) = -T_kd ϱ`. -/
lemma adjoint_T_kd (ϱ : GevreyBump) : adjoint (T_kd ϱ) = -T_kd ϱ := by
  refine ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  -- Prove `inner ℝ u (T_kd ϱ v) = inner ℝ (-T_kd ϱ u) v` by density of `embedCc1`
  have hinner_cc1 : ∀ f g : Cc1P2,
      inner ℝ (embedCc1 f) (T_kd ϱ (embedCc1 g)) = inner ℝ (-(T_kd ϱ) (embedCc1 f)) (embedCc1 g) := by
    intro f g
    rw [T_kd_apply_embed, T_kd_apply_embed, inner_neg_left]
    rw [L2.inner_def, L2.inner_def]
    have hf1 : ContDiff ℝ 1 (f.1 ∘ p2Equiv.symm) := f.2.1.comp p2Equiv.symm.contDiff
    have hf2 : HasCompactSupport (f.1 ∘ p2Equiv.symm) := f.2.2.comp_homeomorph p2Equiv.symm.toHomeomorph
    have hg1 : ContDiff ℝ 1 (g.1 ∘ p2Equiv.symm) := g.2.1.comp p2Equiv.symm.contDiff
    have hg2 : HasCompactSupport (g.1 ∘ p2Equiv.symm) := g.2.2.comp_homeomorph p2Equiv.symm.toHomeomorph
    have hlhs : ∫ x : P2, inner ℝ (embedCc1 f x) (kdDir1Lin ϱ g x) =
        ∫ z : ℝ × ℝ, (f.1 ∘ p2Equiv.symm) z * KdDir1 ϱ (g.1 ∘ p2Equiv.symm) z := by
      have h1 : ∫ x : P2, inner ℝ (embedCc1 f x) (kdDir1Lin ϱ g x) =
          ∫ x : P2, f.1 x * KdDir1P ϱ g.1 x := by
        refine integral_congr_ae ?_
        filter_upwards [(f.2.1.continuous.memLp_of_hasCompactSupport f.2.2).coeFn_toLp,
          (KdDir1P_memLp_two ϱ g).coeFn_toLp] with x h1 h2
        rw [show (embedCc1 f : P2 → ℝ) x = f.1 x from h1,
            show (kdDir1Lin ϱ g : P2 → ℝ) x = KdDir1P ϱ g.1 x from h2,
            RCLike.inner_apply, conj_trivial, mul_comm]
      rw [h1]
      have h2 := mp_p2Prod.integral_comp p2Prod.measurableEmbedding
        (fun z : ℝ × ℝ => (f.1 ∘ p2Equiv.symm) z * KdDir1 ϱ (g.1 ∘ p2Equiv.symm) z)
      rw [← h2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [Function.comp_apply, KdDir1P, p2Equiv_eq_p2Prod, p2Equiv_symm_eq_p2Prod_symm]
    have hrhs : ∫ x : P2, inner ℝ (kdDir1Lin ϱ f x) (embedCc1 g x) =
        ∫ z : ℝ × ℝ, KdDir1 ϱ (f.1 ∘ p2Equiv.symm) z * (g.1 ∘ p2Equiv.symm) z := by
      have h1 : ∫ x : P2, inner ℝ (kdDir1Lin ϱ f x) (embedCc1 g x) =
          ∫ x : P2, KdDir1P ϱ f.1 x * g.1 x := by
        refine integral_congr_ae ?_
        filter_upwards [(KdDir1P_memLp_two ϱ f).coeFn_toLp,
          (g.2.1.continuous.memLp_of_hasCompactSupport g.2.2).coeFn_toLp] with x h1 h2
        rw [show (kdDir1Lin ϱ f : P2 → ℝ) x = KdDir1P ϱ f.1 x from h1,
            show (embedCc1 g : P2 → ℝ) x = g.1 x from h2,
            RCLike.inner_apply, conj_trivial, mul_comm]
      rw [h1]
      have h2 := mp_p2Prod.integral_comp p2Prod.measurableEmbedding
        (fun z : ℝ × ℝ => KdDir1 ϱ (f.1 ∘ p2Equiv.symm) z * (g.1 ∘ p2Equiv.symm) z)
      rw [← h2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [Function.comp_apply, KdDir1P, p2Equiv_eq_p2Prod, p2Equiv_symm_eq_p2Prod_symm]
    rw [hlhs, hrhs, integral_KdDir1_mul_eq_neg ϱ hf1 hf2 hg1 hg2, neg_neg]
  have hfor_u : ∀ f : Cc1P2, inner ℝ (embedCc1 f) (T_kd ϱ v) =
      inner ℝ (-(T_kd ϱ) (embedCc1 f)) v := fun f => by
    refine denseRange_embedCc1.induction_on v ?_ (fun g => hinner_cc1 f g)
    exact isClosed_eq (continuous_const.inner (T_kd ϱ).continuous) (continuous_const.inner continuous_id)
  refine denseRange_embedCc1.induction_on u ?_ hfor_u
  exact isClosed_eq (continuous_id.inner continuous_const)
    ((-(T_kd ϱ)).continuous.inner continuous_const)

/-- Off-support kernel representation on `C¹_c(ℝ²)`: if `z ∉ tsupport f`, then
`KdDir1 ϱ f z = ∫ w, k1 ϱ (z - w) * f w`. -/
lemma KdDir1_eq_integral_k1_of_notMem_tsupport (ϱ : GevreyBump) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f) {z : ℝ × ℝ} (hz : z ∉ tsupport f) :
    KdDir1 ϱ f z = ∫ w : ℝ × ℝ, k1 ϱ (z - w) * f w := by
  -- Change variable `w = z - y`
  have hsub : KdDir1 ϱ f z = ∫ w : ℝ × ℝ, Gcut ϱ 1 (z - w) * fderiv ℝ f w (1, 0) := by
    simp only [KdDir1]
    have h1 := integral_sub_left_eq_self
      (fun w : ℝ × ℝ => Gcut ϱ 1 (z - w) * fderiv ℝ f w (1, 0)) volume z
    refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans h1
    simp only [sub_sub_cancel]
  rw [hsub]
  -- `tsupport f` is compact and does not contain `z`, so `w ↦ Gcut ϱ 1 (z - w)` and `k1 ϱ (z - w)` are
  -- bounded on `tsupport f`
  have hpos_dist : ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ tsupport f, δ ≤ ‖z - w‖ := by
    have hopen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen z hz
    refine ⟨δ, hδ, fun w hw => ?_⟩
    by_contra hlt; push Not at hlt
    exact hball (by rw [mem_ball, dist_comm, dist_eq_norm]; exact hlt) hw
  obtain ⟨δ, hδ, hdist⟩ := hpos_dist
  have h1_int : Integrable (fun w : ℝ × ℝ => Gcut ϱ 1 (z - w) * fderiv ℝ f w (1, 0)) := by
    have := (Measure.measurePreserving_sub_left volume z).integrable_comp_emb
      (MeasurableEquiv.subLeft z).measurableEmbedding |>.2 (KdDir1_integrand_integrable ϱ hf hfs z)
    refine this.congr (Eventually.of_forall fun w => by simp)
  have h2_int : Integrable (fun w : ℝ × ℝ => k1 ϱ (z - w) * f w) := by
    have hK_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ tsupport f, |k1 ϱ (z - w)| ≤ M := by
      have hcont : ContinuousOn (fun w => k1 ϱ (z - w)) (tsupport f) := by
        refine (continuousOn_k1_compl_zero ϱ).comp (continuous_const.sub continuous_id).continuousOn ?_
        intro w hw
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h0; have := hdist w hw; rw [h0, norm_zero] at this; linarith
      obtain ⟨M, hM⟩ := hfs.isCompact.exists_bound_of_continuousOn hcont
      exact ⟨max M 0, le_max_right _ _, fun w hw => (hM w hw).trans (le_max_left _ _)⟩
    obtain ⟨M, hM0, hM⟩ := hK_bd
    have hmeas : AEStronglyMeasurable (fun w : ℝ × ℝ => k1 ϱ (z - w) * f w) volume :=
      (((measurable_k1 ϱ).comp (measurable_const.sub measurable_id)).mul hf.continuous.measurable).aestronglyMeasurable
    refine ((hf.continuous.integrable_of_hasCompactSupport hfs).norm.const_mul M).mono' hmeas
      (Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ tsupport f
    · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM w hw) (abs_nonneg _)
    · have hf0 : f w = 0 := image_eq_zero_of_notMem_tsupport hw
      simp [hf0]
  have hdiff_int : Integrable (fun w : ℝ × ℝ =>
      Gcut ϱ 1 (z - w) * fderiv ℝ f w (1, 0) - k1 ϱ (z - w) * f w) := h1_int.sub h2_int
  have hdiff0 : ∫ w : ℝ × ℝ, (Gcut ϱ 1 (z - w) * fderiv ℝ f w (1, 0) - k1 ϱ (z - w) * f w) = 0 := by
    rw [Measure.volume_eq_prod, integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun w2 => ?_)
    set h : ℝ → ℝ := fun w1 => Gcut ϱ 1 (z.1 - w1, z.2 - w2) * f (w1, w2)
    have hh_cd : ContDiff ℝ 1 h := by
      rw [contDiff_iff_contDiffAt]
      intro w1
      by_cases hmem : (w1, w2) ∈ tsupport f
      · have hne : (z.1 - w1, z.2 - w2) ≠ (0 : ℝ × ℝ) := by
          intro h0; have := hdist (w1, w2) hmem; rw [show z - (w1, w2) = (z.1 - w1, z.2 - w2) from rfl, h0, norm_zero] at this; linarith
        have hsq_pos : 0 < (z.1 - w1) ^ 2 + (z.2 - w2) ^ 2 := by
          rcases not_and_or.mp (fun ⟨a, b⟩ => hne (Prod.ext a b)) with a | b
          · linarith [sq_pos_of_ne_zero a, sq_nonneg (z.2 - w2)]
          · linarith [sq_pos_of_ne_zero b, sq_nonneg (z.1 - w1)]
        have hG : ContDiffAt ℝ 1 (fun t : ℝ => Gcut ϱ 1 (z.1 - t, z.2 - w2)) w1 := by
          have hb : ContDiffAt ℝ 1 (fun t : ℝ => ϱ.toFun ((z.1 - t) / 1) * ϱ.toFun ((z.2 - w2) / 1)) w1 :=
            (((ϱ.smooth.of_le (by simp)).comp ((contDiff_const.sub contDiff_id).div_const 1)).contDiffAt).mul
              contDiffAt_const
          have hden : ContDiffAt ℝ 1 (fun t : ℝ => 2 * π * √((z.1 - t) ^ 2 + (z.2 - w2) ^ 2)) w1 :=
            contDiffAt_const.mul ((contDiffAt_sqrt hsq_pos.ne').comp w1
              (((contDiffAt_const.sub contDiffAt_id).pow 2).add contDiffAt_const))
          exact hb.div hden (by positivity)
        exact hG.mul (hf.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
      · have hev : h =ᶠ[𝓝 w1] fun _ => (0 : ℝ) := by
          have hopen : IsOpen {t : ℝ | (t, w2) ∈ (tsupport f)ᶜ} :=
            (isClosed_tsupport f).isOpen_compl.preimage (continuous_id.prodMk continuous_const)
          filter_upwards [hopen.mem_nhds hmem] with t ht
          simp only [h, image_eq_zero_of_notMem_tsupport ht, mul_zero]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hh_supp : HasCompactSupport h := by
      obtain ⟨R, hR⟩ := hfs.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun w1 hw1 => ?_
      have hfne : f (w1, w2) ≠ 0 := fun h0 => hw1 (by simp [h, h0])
      have hmem : (w1, w2) ∈ closedBall (0 : ℝ × ℝ) R := hR (subset_tsupport f hfne)
      rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff] at hmem
      exact abs_le.1 hmem.1
    have hder : ∀ w1 : ℝ, deriv h w1 =
        Gcut ϱ 1 (z - (w1, w2)) * fderiv ℝ f (w1, w2) (1, 0) - k1 ϱ (z - (w1, w2)) * f (w1, w2) := by
      intro w1
      by_cases hmem : (w1, w2) ∈ tsupport f
      · have hne : (z.1 - w1, z.2 - w2) ≠ (0 : ℝ × ℝ) := by
          intro h0; have := hdist (w1, w2) hmem; rw [show z - (w1, w2) = (z.1 - w1, z.2 - w2) from rfl, h0, norm_zero] at this; linarith
        have hG : HasDerivAt (fun t : ℝ => Gcut ϱ 1 (z.1 - t, z.2 - w2))
            (-k1 ϱ (z - (w1, w2))) w1 := by
          have h1 := (hasDerivAt_Gcut_one_fst ϱ hne).comp w1 ((hasDerivAt_const w1 z.1).sub (hasDerivAt_id w1))
          exact h1.congr_deriv (by simp; rfl)
        have hf1 : HasDerivAt (fun t : ℝ => f (t, w2)) (fderiv ℝ f (w1, w2) (1, 0)) w1 :=
          (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt w1
            ((hasDerivAt_id w1).prodMk (hasDerivAt_const w1 w2))
        have hmul := hG.mul hf1
        change deriv ((fun t => Gcut ϱ 1 (z.1 - t, z.2 - w2)) * (fun t => f (t, w2))) w1 = _
        rw [hmul.deriv]
        change -k1 ϱ (z - (w1, w2)) * f (w1, w2) + Gcut ϱ 1 (z - (w1, w2)) * fderiv ℝ f (w1, w2) (1, 0) = _
        ring
      · have hev0 : (fun t : ℝ => f (t, w2)) =ᶠ[𝓝 w1] fun _ => (0 : ℝ) := by
          have hopen : IsOpen {t : ℝ | (t, w2) ∈ (tsupport f)ᶜ} :=
            (isClosed_tsupport f).isOpen_compl.preimage (continuous_id.prodMk continuous_const)
          filter_upwards [hopen.mem_nhds hmem] with t ht
          exact image_eq_zero_of_notMem_tsupport ht
        have hev_h : h =ᶠ[𝓝 w1] fun _ => (0 : ℝ) := by
          filter_upwards [hev0] with t ht; simp [h, ht]
        have hdf0 : fderiv ℝ f (w1, w2) (1, 0) = 0 := by
          have h1 : HasDerivAt (fun t : ℝ => f (t, w2)) (fderiv ℝ f (w1, w2) (1, 0)) w1 :=
            (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt w1
              ((hasDerivAt_id w1).prodMk (hasDerivAt_const w1 w2))
          rw [← h1.deriv, hev0.deriv_eq, deriv_const]
        rw [hev_h.deriv_eq, deriv_const, hdf0, image_eq_zero_of_notMem_tsupport hmem]
        ring
    simp_rw [← hder]
    exact integral_deriv_eq_zero_of_cc1 hh_cd hh_supp
  rw [integral_sub h1_int h2_int] at hdiff0
  linarith

/-- Off-ball kernel representation for `T_kd ϱ` on arbitrary `b : L²(P2)` vanishing a.e. outside
`closedBall y r`. -/
lemma T_kd_off_ball (ϱ : GevreyBump) (b : Lp ℝ 2 (volume : Measure P2)) (y : P2) (r : ℝ)
    (hb : ∀ᵐ x, x ∉ closedBall y r → b x = 0) :
    ∀ᵐ x, x ∉ closedBall y r → T_kd ϱ b x = ∫ z, K_op ϱ x z (b z) := by
  by_cases hr : r < 0
  · have hb0 : (b : P2 → ℝ) =ᵐ[volume] 0 := by
      filter_upwards [hb] with x hx
      exact hx (by rw [closedBall_eq_empty.2 hr]; exact notMem_empty x)
    have hb_eq : b = 0 := by
      apply Lp.ext
      exact hb0.trans (Lp.coeFn_zero ℝ 2 volume).symm
    rw [hb_eq, map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 volume] with x hx _
    rw [hx, Pi.zero_apply]
    symm
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 volume] with z hz
    rw [hz, Pi.zero_apply, map_zero]
  · push Not at hr
    -- Mollify `b` with shrinking smooth bumps `phi m` (`rOut = 1 / (m + 2)`)
    let phi : ℕ → ContDiffBump (0 : P2) := fun m =>
      ⟨1 / (2 * ((m : ℝ) + 2)), 1 / ((m : ℝ) + 2), by positivity, by
        have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        rw [div_lt_div_iff₀ (by positivity) hm]; linarith⟩
    have hphi_tendsto : Tendsto (fun m => (phi m).rOut) atTop (𝓝 0) := by
      change Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0)
      refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun m => ?_
      dsimp only [Function.comp_apply]; push_cast; ring_nf
    let bm : ℕ → P2 → ℝ := fun m => (phi m).normed volume ⋆[lsmul ℝ ℝ, volume] (b : P2 → ℝ)
    have hbm_cc1 : ∀ m, bm m ∈ Cc1P2 := fun m =>
      mollify_mem_Cc1P2 (Lp.memLp b) hb (phi m)
    let bmLp : ℕ → Lp ℝ 2 (volume : Measure P2) := fun m => embedCc1 ⟨bm m, hbm_cc1 m⟩
    have hbm_tendsto : Tendsto bmLp atTop (𝓝 b) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      have hmoll := TauCeti.tendsto_eLpNorm_normed_convolution_sub (p := 2) ENNReal.ofNat_ne_top
        hphi_tendsto (Lp.memLp b)
      refine hmoll.congr fun m => eLpNorm_congr_ae ?_
      filter_upwards [( (hbm_cc1 m).1.continuous.memLp_of_hasCompactSupport (hbm_cc1 m).2).coeFn_toLp] with x hx
      rw [Pi.sub_apply, Pi.sub_apply]
      exact congrArg (fun t => t - b x) hx.symm
    have hT_tendsto : Tendsto (fun m => T_kd ϱ (bmLp m)) atTop (𝓝 (T_kd ϱ b)) :=
      (T_kd ϱ).continuous.continuousAt.tendsto.comp hbm_tendsto
    obtain ⟨ns, hns_mono, hns_ae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp hT_tendsto).exists_seq_tendsto_ae
    -- Also collect a.e. equality `T_kd ϱ (bmLp (ns j)) x = KdDir1P ϱ (bm (ns j)) x` for all `j`
    have hT_eq_all : ∀ᵐ x, ∀ j : ℕ, T_kd ϱ (bmLp (ns j)) x = KdDir1P ϱ (bm (ns j)) x := by
      rw [ae_all_iff]
      intro j
      have h1 : T_kd ϱ (bmLp (ns j)) = kdDir1Lin ϱ ⟨bm (ns j), hbm_cc1 (ns j)⟩ :=
        T_kd_apply_embed ϱ ⟨bm (ns j), hbm_cc1 (ns j)⟩
      rw [h1]
      exact (KdDir1P_memLp_two ϱ ⟨bm (ns j), hbm_cc1 (ns j)⟩).coeFn_toLp
    filter_upwards [hns_ae, hT_eq_all] with x hx_lim hx_eq hx_out
    rw [mem_closedBall] at hx_out; push Not at hx_out
    set ε : ℝ := (dist x y - r) / 3
    have hε : 0 < ε := by dsimp only [ε]; linarith
    -- For `m` large enough (`1 / (m + 2) < ε`), `tsupport (bm m) ⊆ closedBall y (r + ε)`
    -- and `x ∉ closedBall y (r + 2 * ε)`
    set a : P2 → ℝ := Set.indicator (closedBall y (r + ε)) (fun z => k1 ϱ (p2Prod (x - z)))
    have ha_mem : MemLp a 2 (volume : Measure P2) := by
      have hcont : ContinuousOn (fun z : P2 => k1 ϱ (p2Prod (x - z))) (closedBall y (r + ε)) := by
        refine (continuousOn_k1_compl_zero ϱ).comp
          (p2Equiv.continuous.comp (continuous_const.sub continuous_id)).continuousOn ?_
        intro z hz
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h0
        have hxz : x = z := by
          have : p2Equiv (x - z) = 0 := h0
          exact sub_eq_zero.1 (p2Equiv.injective (by simpa using this))
        rw [← hxz, mem_closedBall] at hz
        dsimp only [ε] at hz
        linarith
      obtain ⟨M, hM⟩ := (isCompact_closedBall y (r + ε)).exists_bound_of_continuousOn hcont
      have hmeas : AEStronglyMeasurable a volume :=
        (((measurable_k1 ϱ).comp (p2Prod.measurable.comp (measurable_const.sub measurable_id))).indicator
          (measurableSet_closedBall (x := y))).aestronglyMeasurable
      -- Bounded + supported on compact `closedBall y (r + ε)` implies `MemLp a 2`
      rw [memLp_two_iff_integrable_sq hmeas]
      refine ⟨(hmeas.pow 2), ?_⟩
      rw [hasFiniteIntegral_def]
      have hle : ∀ z : P2, ‖a z ^ 2‖ₑ ≤
          Set.indicator (closedBall y (r + ε)) (fun _ => ENNReal.ofReal ((max M 0) ^ 2)) z := fun z => by
        by_cases hz : z ∈ closedBall y (r + ε)
        · rw [Set.indicator_of_mem hz, show a z = k1 ϱ (p2Prod (x - z)) from Set.indicator_of_mem hz _,
            Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((hM z hz).trans (le_max_left _ _)) 2
        · rw [Set.indicator_of_notMem hz, show a z = 0 from Set.indicator_of_notMem hz _]
          simp
      calc ∫⁻ z : P2, ‖a z ^ 2‖ₑ
          ≤ ∫⁻ z : P2, Set.indicator (closedBall y (r + ε)) (fun _ => ENNReal.ofReal ((max M 0) ^ 2)) z :=
            lintegral_mono hle
        _ = ENNReal.ofReal ((max M 0) ^ 2) * volume (closedBall y (r + ε)) := by
            rw [lintegral_indicator (measurableSet_closedBall (x := y)), setLIntegral_const]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top
    have hint_lim : Tendsto (fun m => ∫ z : P2, a z * bm m z) atTop (𝓝 (∫ z : P2, a z * b z)) := by
      simpa only [smul_eq_mul] using
        TauCeti.tendsto_integral_smul_normed_convolution (p := 2) (q := 2) hphi_tendsto ha_mem (Lp.memLp b)
    have hint_lim_sub : Tendsto (fun j => ∫ z : P2, a z * bm (ns j) z) atTop (𝓝 (∫ z : P2, a z * b z)) :=
      hint_lim.comp hns_mono.tendsto_atTop
    have hev_eq : ∀ᶠ j in atTop, T_kd ϱ (bmLp (ns j)) x = ∫ z : P2, a z * bm (ns j) z := by
      have hsmall : ∀ᶠ j in atTop, (phi (ns j)).rOut < ε :=
        (hphi_tendsto.comp hns_mono.tendsto_atTop).eventually (gt_mem_nhds hε)
      filter_upwards [hsmall] with j hj
      rw [hx_eq j]
      have htsupp : tsupport (bm (ns j)) ⊆ closedBall y (r + (phi (ns j)).rOut) := by
        refine closure_minimal (fun z hz => ?_) isClosed_closedBall
        by_contra hnot
        exact hz (mollify_eq_zero_of_notMem_closedBall hb (phi (ns j)) hnot)
      have htsupp_comp : tsupport (bm (ns j) ∘ p2Equiv.symm) ⊆
          p2Equiv '' closedBall y (r + (phi (ns j)).rOut) := by
        intro w hw
        have hw' : p2Equiv.symm w ∈ tsupport (bm (ns j)) := by
          rw [tsupport, show Function.support (bm (ns j) ∘ p2Equiv.symm) =
              p2Equiv.symm.toHomeomorph ⁻¹' Function.support (bm (ns j)) from rfl,
            ← p2Equiv.symm.toHomeomorph.preimage_closure] at hw
          exact hw
        exact ⟨p2Equiv.symm w, htsupp hw', by simp⟩
      have hx_not : p2Equiv x ∉ tsupport (bm (ns j) ∘ p2Equiv.symm) := by
        intro hx_in
        obtain ⟨z, hz_ball, hzx⟩ := htsupp_comp hx_in
        have hEq : z = x := p2Equiv.injective hzx
        rw [hEq, mem_closedBall] at hz_ball
        dsimp only [ε] at hj
        linarith
      have h1 : ContDiff ℝ 1 (bm (ns j) ∘ p2Equiv.symm) := (hbm_cc1 (ns j)).1.comp p2Equiv.symm.contDiff
      have h2 : HasCompactSupport (bm (ns j) ∘ p2Equiv.symm) :=
        (hbm_cc1 (ns j)).2.comp_homeomorph p2Equiv.symm.toHomeomorph
      change KdDir1 ϱ (bm (ns j) ∘ p2Equiv.symm) (p2Equiv x) = _
      rw [KdDir1_eq_integral_k1_of_notMem_tsupport ϱ h1 h2 hx_not]
      have hmp := mp_p2Prod.integral_comp p2Prod.measurableEmbedding
        (fun w : ℝ × ℝ => k1 ϱ (p2Equiv x - w) * (bm (ns j) ∘ p2Equiv.symm) w)
      rw [← hmp]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      by_cases hz : z ∈ closedBall y (r + ε)
      · rw [show a z = k1 ϱ (p2Prod (x - z)) from Set.indicator_of_mem hz _]
        simp only [Function.comp_apply, p2Equiv_eq_p2Prod, p2Equiv_symm_eq_p2Prod_symm,
          MeasurableEquiv.symm_apply_apply]
        congr 2
      · rw [show a z = 0 from Set.indicator_of_notMem hz _, zero_mul]
        have hnot : z ∉ closedBall y (r + (phi (ns j)).rOut) := fun h =>
          hz (closedBall_subset_closedBall (by linarith) h)
        have hbm0 : bm (ns j) z = 0 := mollify_eq_zero_of_notMem_closedBall hb (phi (ns j)) hnot
        simp [Function.comp_apply, p2Equiv_symm_eq_p2Prod_symm, hbm0]
    have heq_lim : T_kd ϱ b x = ∫ z : P2, a z * b z :=
      tendsto_nhds_unique hx_lim (hint_lim_sub.congr' (hev_eq.mono fun _ h => h.symm))
    rw [heq_lim]
    refine integral_congr_ae ?_
    filter_upwards [hb] with z hbz
    rw [K_op_apply]
    by_cases hz : z ∈ closedBall y r
    · have hz' : z ∈ closedBall y (r + ε) := closedBall_subset_closedBall (by linarith) hz
      rw [show a z = k1 ϱ (p2Prod (x - z)) from Set.indicator_of_mem hz' _]
    · rw [hbz hz, mul_zero, mul_zero]

/-! ### 4. Strong-type `O(p)` Calderón–Zygmund bound for `T_kd ϱ` (`2 ≤ p < ∞`) -/

/-- Off-ball kernel representation for `adjoint (T_kd ϱ) = -T_kd ϱ`. -/
lemma adjoint_T_kd_off_ball (ϱ : GevreyBump) (b : Lp ℝ 2 (volume : Measure P2)) (y : P2) (r : ℝ)
    (hb : ∀ᵐ x, x ∉ closedBall y r → b x = 0) :
    ∀ᵐ x, x ∉ closedBall y r → adjoint (T_kd ϱ) b x = ∫ z, (-K_op ϱ x z) (b z) := by
  rw [adjoint_T_kd ϱ]
  have hneg : ((-(T_kd ϱ)) b : P2 → ℝ) =ᵐ[volume] fun x => -(T_kd ϱ b x) := Lp.coeFn_neg (T_kd ϱ b)
  filter_upwards [T_kd_off_ball ϱ b y r hb, hneg] with x hx hnx hnot
  rw [hnx, hx hnot, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp

/-- Uniform `O(p)` strong-type `L^p(P2)` bound for `T_kd ϱ` over all `2 ≤ p < ∞`, combining:
* `p = 2`: `L²` operator norm;
* `p ≥ 3`: `ContinuousLinearMap.eLpNorm_le_of_hormander_adjoint` (`O(p)` constant);
* `2 < p < 3`: `L⁴` extension + `L^{3/2}` strong type + Marcinkiewicz interpolation (`O(1)`). -/
lemma exists_T_kd_eLpNorm_le (ϱ : GevreyBump) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, 2 ≤ p → ∀ f : Cc1P2,
      eLpNorm (T_kd ϱ (embedCc1 f)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * p) * eLpNorm (embedCc1 f) (ENNReal.ofReal p) volume := by
  set T := T_kd ϱ
  obtain ⟨B, hB_ne, hB, hB_neg⟩ := exists_hormander_K_op ϱ
  have hK_meas : StronglyMeasurable (Function.uncurry (K_op ϱ)) := stronglyMeasurable_K_op ϱ
  have hK_neg_meas : StronglyMeasurable (Function.uncurry (fun x y => -K_op ϱ x y)) := hK_meas.neg
  have hrep := T_kd_off_ball ϱ
  have hrep_adj := adjoint_T_kd_off_ball ϱ
  -- Constant for `p ≥ 3`
  set M_hi : ℝ := 2 * (4 * (4 * ‖T‖ ^ 2 + 1) + 4 * B.toReal) + 4 * ‖T‖ ^ 2 + 1
  have hM_hi_ge1 : 1 ≤ M_hi := by
    have h0 : 0 ≤ 2 * (4 * (4 * ‖T‖ ^ 2 + 1) + 4 * B.toReal) + 4 * ‖T‖ ^ 2 := by positivity
    dsimp only [M_hi]; linarith
  have hT_enorm : ‖T‖ₑ = ENNReal.ofReal ‖T‖ := by
    rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal, ← eNorm_eq_nnNorm]
  have hB_eq : B = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hB_ne).symm
  -- Constant for `2 < p < 3` via `L⁴` extension + `L^{3/2}` weak type + Marcinkiewicz
  have hT_canc : ∀ (b : Lp ℝ 2 (volume : Measure P2)) (y : P2) (r : ℝ),
      (∀ᵐ x, x ∉ closedBall y r → b x = 0) → ∫ x, b x = 0 →
        ∫⁻ x in (closedBall y (2 * r))ᶜ, ‖T b x‖ₑ ≤ B * ∫⁻ x, ‖b x‖ₑ :=
    fun b y r hs hm =>
      ContinuousLinearMap.setLIntegral_compl_closedBall_enorm_apply_le_of_hormander T
        hK_meas hB hrep b y r hs hm
  have hT'_canc : ∀ (b : Lp ℝ 2 (volume : Measure P2)) (y : P2) (r : ℝ),
      (∀ᵐ x, x ∉ closedBall y r → b x = 0) → ∫ x, b x = 0 →
        ∫⁻ x in (closedBall y (2 * r))ᶜ, ‖adjoint T b x‖ₑ ≤ B * ∫⁻ x, ‖b x‖ₑ :=
    fun b y r hs hm =>
      ContinuousLinearMap.setLIntegral_compl_closedBall_enorm_apply_le_of_hormander (adjoint T)
        hK_neg_meas hB_neg hrep_adj b y r hs hm
  obtain ⟨_, S, _, hS_eq⟩ :=
    ContinuousLinearMap.exists_strongTypeExtension_of_setLIntegral_compl_closedBall_le T
      hB_ne hB_ne hT_canc hT'_canc (p := 4) (by norm_num) ENNReal.ofNat_ne_top
  -- Strong `(3/2, 3/2)` bound on `T`
  set p0 : ℝ≥0∞ := ENNReal.ofReal (3 / 2)
  have hp0_toReal : p0.toReal = 3 / 2 := ENNReal.toReal_ofReal (by norm_num)
  have hp0_gt1 : 1 < p0 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 (by norm_num)
  have hp0_lt2 : p0 < 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 (by norm_num)
  have h32 := fun g : Lp ℝ 2 (volume : Measure P2) =>
    T.eLpNorm_le_of_hormander hK_meas hB hrep hp0_gt1 hp0_lt2 g
  set D₀ : ℝ≥0∞ :=
    (ENNReal.ofReal (p0.toReal / (p0.toReal - 1)) *
        (2 * (2 ^ Fintype.card (Fin 2) * (4 * ‖T‖ₑ ^ 2 + 1) + 4 * B)) +
      ENNReal.ofReal (p0.toReal / (2 - p0.toReal)) * (4 * ‖T‖ₑ ^ 2)) ^ (1 / p0.toReal)
  set D : ℝ≥0∞ := max D₀ 1
  have hD_ne : D ≠ ⊤ := by
    have hD0_ne : D₀ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (by finiteness)
    exact max_ne_top hD0_ne ENNReal.one_ne_top
  have hD_ge1 : 1 ≤ D := le_max_right _ _
  set A : ℝ≥0∞ := D ^ (3 / 2 : ℝ)
  have hA_ne : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD_ne
  have hA_pos : A ≠ 0 := by
    intro h0
    have h1 : (1 : ℝ≥0∞) ≤ A := by
      simpa using ENNReal.rpow_le_rpow hD_ge1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [h0] at h1; exact not_le_of_gt zero_lt_one h1
  -- Weak `(3/2, 3/2)` bound on `S : Lp ℝ 4 →L Lp ℝ 4`
  have hweak_S : ∀ (g : Lp ℝ 4 (volume : Measure P2)) (s : ℝ≥0∞),
      s ^ p0.toReal * volume {y | s < ‖S g y‖ₑ} ≤ A * ∫⁻ x, ‖g x‖ₑ ^ p0.toReal := by
    intro g s
    rw [hp0_toReal]
    by_cases htop : ∫⁻ x, ‖g x‖ₑ ^ (3 / 2 : ℝ) = ⊤
    · rw [htop, ENNReal.mul_top hA_pos]; exact le_top
    · have hfin32 : ∫⁻ x, ‖g x‖ₑ ^ (3 / 2 : ℝ) < ⊤ := lt_top_iff_ne_top.2 htop
      have hfin4 : ∫⁻ x, ‖g x‖ₑ ^ (4 : ℝ) < ⊤ := by
        have h4 := (Lp.memLp g).eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
          (Lp.aestronglyMeasurable g)] at h4
        simp only [ENNReal.toReal_ofNat, one_div] at h4
        by_contra hnot
        rw [not_lt, top_le_iff] at hnot
        rw [hnot, ENNReal.top_rpow_of_pos (by norm_num)] at h4
        exact lt_irrefl ⊤ h4
      -- `g ∈ L^{3/2} ∩ L⁴ ⇒ g ∈ L²` via `t^2 ≤ t^(3/2) + t^4`
      have hg2 : MemLp (g : P2 → ℝ) 2 volume := by
        rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top
          (Lp.aestronglyMeasurable g), ENNReal.toReal_ofNat]
        have hpt : ∀ x : P2, ‖g x‖ₑ ^ (2 : ℝ) ≤ ‖g x‖ₑ ^ (3 / 2 : ℝ) + ‖g x‖ₑ ^ (4 : ℝ) := fun x => by
          rcases le_total ‖g x‖ₑ 1 with hx | hx
          · exact (ENNReal.rpow_le_rpow_of_exponent_ge hx (by norm_num : (3 / 2 : ℝ) ≤ 2)).trans le_self_add
          · exact (ENNReal.rpow_le_rpow_of_exponent_le hx (by norm_num : (2 : ℝ) ≤ 4)).trans le_add_self
        calc ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ)
            ≤ ∫⁻ x, (‖g x‖ₑ ^ (3 / 2 : ℝ) + ‖g x‖ₑ ^ (4 : ℝ)) := lintegral_mono hpt
          _ = (∫⁻ x, ‖g x‖ₑ ^ (3 / 2 : ℝ)) + ∫⁻ x, ‖g x‖ₑ ^ (4 : ℝ) :=
              lintegral_add_left' ((Lp.aestronglyMeasurable g).eNorm.pow_const _) _
          _ < ⊤ := ENNReal.add_lt_top.2 ⟨hfin32, hfin4⟩
      have hSg_eq : (S g : P2 → ℝ) =ᵐ[volume] T (hg2.toLp g) := by
        have hmem4 : MemLp (hg2.toLp g : P2 → ℝ) 4 volume :=
          (Lp.memLp g).ae_eq hg2.coeFn_toLp.symm
        have htoLp_eq : hmem4.toLp (hg2.toLp g) = g := by
          apply Lp.ext
          exact hmem4.coeFn_toLp.trans hg2.coeFn_toLp
        have h := hS_eq (hg2.toLp g) hmem4
        rwa [htoLp_eq] at h
      -- Markov + strong `(3/2, 3/2)` bound on `T (hg2.toLp g)`
      have hmarkov : s ^ (3 / 2 : ℝ) * volume {y | s < ‖S g y‖ₑ} ≤ ∫⁻ y, ‖S g y‖ₑ ^ (3 / 2 : ℝ) := by
        have hsub : {y : P2 | s < ‖S g y‖ₑ} ⊆ {y : P2 | s ^ (3 / 2 : ℝ) ≤ ‖S g y‖ₑ ^ (3 / 2 : ℝ)} :=
          fun y hy => ENNReal.rpow_le_rpow hy.le (by norm_num)
        calc s ^ (3 / 2 : ℝ) * volume {y | s < ‖S g y‖ₑ}
            ≤ s ^ (3 / 2 : ℝ) * volume {y | s ^ (3 / 2 : ℝ) ≤ ‖S g y‖ₑ ^ (3 / 2 : ℝ)} := by
              gcongr
          _ ≤ ∫⁻ y, ‖S g y‖ₑ ^ (3 / 2 : ℝ) :=
              mul_meas_ge_le_lintegral₀ ((Lp.aestronglyMeasurable (S g)).eNorm.pow_const _) _
      refine hmarkov.trans ?_
      have hlhs_eq : ∫⁻ y, ‖S g y‖ₑ ^ (3 / 2 : ℝ) =
          eLpNorm (T (hg2.toLp g)) p0 volume ^ (3 / 2 : ℝ) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top
          (Lp.aestronglyMeasurable _), hp0_toReal, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num),
          ENNReal.rpow_one]
        exact lintegral_congr_ae (hSg_eq.mono fun y hy => by dsimp only; rw [hy])
      have hrhs_eq : ∫⁻ x, ‖g x‖ₑ ^ (3 / 2 : ℝ) =
          eLpNorm (hg2.toLp g) p0 volume ^ (3 / 2 : ℝ) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top
          (Lp.aestronglyMeasurable _), hp0_toReal, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num),
          ENNReal.rpow_one]
        exact lintegral_congr_ae (hg2.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])
      rw [hlhs_eq, hrhs_eq]
      have hbd : eLpNorm (T (hg2.toLp g)) p0 volume ≤ D * eLpNorm (hg2.toLp g) p0 volume := by
        calc eLpNorm (T (hg2.toLp g)) p0 volume
            ≤ D₀ * eLpNorm (hg2.toLp g) p0 volume := h32 (hg2.toLp g)
          _ ≤ D * eLpNorm (hg2.toLp g) p0 volume := by gcongr; exact le_max_left D₀ 1
      calc eLpNorm (T (hg2.toLp g)) p0 volume ^ (3 / 2 : ℝ)
          ≤ (D * eLpNorm (hg2.toLp g) p0 volume) ^ (3 / 2 : ℝ) := ENNReal.rpow_le_rpow hbd (by norm_num)
        _ = A * eLpNorm (hg2.toLp g) p0 volume ^ (3 / 2 : ℝ) := ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
  set M_mid : ℝ := 6 * (2 ^ (3 / 2 : ℝ) * A.toReal) + 3 * (2 ^ (4 : ℝ) * ‖S‖ ^ 4) + 1
  have hM_mid_ge1 : 1 ≤ M_mid := by
    have h0 : 0 ≤ 6 * (2 ^ (3 / 2 : ℝ) * A.toReal) + 3 * (2 ^ (4 : ℝ) * ‖S‖ ^ 4) := by positivity
    dsimp only [M_mid]; linarith
  set C : ℝ := max (max ‖T‖ M_hi) M_mid + 1
  refine ⟨C, by positivity, fun p hp f => ?_⟩
  have hC_ge_T : ‖T‖ ≤ C := by dsimp only [C]; linarith [le_max_left ‖T‖ M_hi, le_max_left (max ‖T‖ M_hi) M_mid]
  have hC_ge_hi : M_hi ≤ C := by dsimp only [C]; linarith [le_max_right ‖T‖ M_hi, le_max_left (max ‖T‖ M_hi) M_mid]
  have hC_ge_mid : M_mid ≤ C := by dsimp only [C]; linarith [le_max_right (max ‖T‖ M_hi) M_mid]
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq_toReal : q.toReal = p := ENNReal.toReal_ofReal (by linarith)
  -- Case split: `p = 2`, `2 < p < 3`, or `3 ≤ p`
  rcases eq_or_lt_of_le hp with rfl | hp2
  · have hq2 : q = 2 := by simp [q]
    rw [hq2]
    have hle : eLpNorm (T (embedCc1 f)) 2 volume ≤ ‖T‖ₑ * eLpNorm (embedCc1 f) 2 volume := by
      rw [← Lp.eNorm_def, ← Lp.eNorm_def]; exact T.le_opENorm (embedCc1 f)
    refine hle.trans (mul_le_mul_left ?_ _)
    rw [hT_enorm]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg T])
  · rcases lt_or_ge p 3 with hp3 | hp3
    · -- `2 < p < 3`: Marcinkiewicz interpolation on `S` between `p0 = 3/2` and `p1 = 4`
      have hf4 : MemLp (embedCc1 f : P2 → ℝ) 4 volume :=
        (f.2.1.continuous.memLp_of_hasCompactSupport f.2.2).ae_eq
          (f.2.1.continuous.memLp_of_hasCompactSupport f.2.2).coeFn_toLp.symm
      have hST_eq : (S (hf4.toLp (embedCc1 f)) : P2 → ℝ) =ᵐ[volume] T (embedCc1 f) :=
        hS_eq (embedCc1 f) hf4
      have hq_gt : p0 < q := ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.2 (by linarith)
      have hq_lt : q < 4 := by
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
        exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 (by linarith)
      have hinterp := S.eLpNorm_le_of_rpow_mul_meas_lt_le (by positivity : (0 : ℝ≥0∞) < p0)
        hq_gt hq_lt ENNReal.ofNat_ne_top hweak_S (hf4.toLp (embedCc1 f))
      rw [eLpNorm_congr_ae hST_eq, eLpNorm_congr_ae hf4.coeFn_toLp] at hinterp
      refine hinterp.trans (mul_le_mul_left ?_ _)
      rw [hq_toReal, hp0_toReal, ENNReal.toReal_ofNat]
      have h1 : p / (p - 3 / 2) ≤ 6 := by rw [div_le_iff₀ (by linarith)]; linarith
      have h2 : p / (4 - p) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hS_enorm : ‖S‖ₑ = ENNReal.ofReal ‖S‖ := by
        rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal, ← eNorm_eq_nnNorm]
      have hA_eq : A = ENNReal.ofReal A.toReal := (ENNReal.ofReal_toReal hA_ne).symm
      have hbase_le : ENNReal.ofReal (p / (p - 3 / 2)) * (2 ^ (3 / 2 : ℝ) * A) +
          ENNReal.ofReal (p / (4 - p)) * (2 ^ (4 : ℝ) * ‖S‖ₑ ^ (4 : ℝ)) ≤ ENNReal.ofReal M_mid := by
        have hp32 : 0 ≤ p / (p - 3 / 2) := div_nonneg (by linarith) (by linarith)
        have hp4p : 0 ≤ p / (4 - p) := div_nonneg (by linarith) (by linarith)
        have ht1 : ENNReal.ofReal (p / (p - 3 / 2)) * (2 ^ (3 / 2 : ℝ) * A) =
            ENNReal.ofReal (p / (p - 3 / 2) * (2 ^ (3 / 2 : ℝ) * A.toReal)) := by
          conv_lhs => rw [hA_eq]
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ENNReal.ofReal_rpow_of_pos zero_lt_two,
            ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ (3 / 2 : ℝ)),
            ← ENNReal.ofReal_mul hp32]
        have ht2 : ENNReal.ofReal (p / (4 - p)) * (2 ^ (4 : ℝ) * ‖S‖ₑ ^ (4 : ℝ)) =
            ENNReal.ofReal (p / (4 - p) * (2 ^ (4 : ℝ) * ‖S‖ ^ (4 : ℝ))) := by
          rw [hS_enorm, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ENNReal.ofReal_rpow_of_pos zero_lt_two,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg S) (by norm_num),
            ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ (4 : ℝ)),
            ← ENNReal.ofReal_mul hp4p]
        rw [ht1, ht2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        dsimp only [M_mid]
        have h4eq : ‖S‖ ^ (4 : ℝ) = ‖S‖ ^ (4 : ℕ) := Real.rpow_natCast ‖S‖ 4
        rw [h4eq]
        have ha : p / (p - 3 / 2) * (2 ^ (3 / 2 : ℝ) * A.toReal) ≤ 6 * (2 ^ (3 / 2 : ℝ) * A.toReal) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        have hb : p / (4 - p) * (2 ^ (4 : ℝ) * ‖S‖ ^ 4) ≤ 3 * (2 ^ (4 : ℝ) * ‖S‖ ^ 4) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
        linarith
      calc (ENNReal.ofReal (p / (p - 3 / 2)) * (2 ^ (3 / 2 : ℝ) * A) +
            ENNReal.ofReal (p / (4 - p)) * (2 ^ (4 : ℝ) * ‖S‖ₑ ^ (4 : ℝ))) ^ (1 / p)
          ≤ (ENNReal.ofReal M_mid) ^ (1 / p) := ENNReal.rpow_le_rpow hbase_le (by positivity)
        _ = ENNReal.ofReal (M_mid ^ (1 / p)) := ENNReal.ofReal_rpow_of_pos (by linarith)
        _ ≤ ENNReal.ofReal (M_mid ^ (1 : ℝ)) := by
            apply ENNReal.ofReal_le_ofReal
            exact Real.rpow_le_rpow_of_exponent_le hM_mid_ge1 (by rw [div_le_one (by linarith)]; linarith)
        _ = ENNReal.ofReal M_mid := by rw [Real.rpow_one]
        _ ≤ ENNReal.ofReal (C * p) := ENNReal.ofReal_le_ofReal (by nlinarith)
    · -- `3 ≤ p`: explicit `O(p)` bound from `eLpNorm_le_of_hormander_adjoint`
      have hq_gt2 : 2 < q := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
        exact ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.2 (by linarith)
      have hbd := T.eLpNorm_le_of_hormander_adjoint hK_neg_meas hB_neg hrep_adj hq_gt2
        ENNReal.ofReal_ne_top (embedCc1 f)
      refine hbd.trans (mul_le_mul_left ?_ _)
      rw [hq_toReal, Fintype.card_fin]
      have hfrac : p / (p - 2) ≤ p := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have hbase_le : ENNReal.ofReal p * (2 * (2 ^ 2 * (4 * ‖T‖ₑ ^ 2 + 1) + 4 * B)) +
          ENNReal.ofReal (p / (p - 2)) * (4 * ‖T‖ₑ ^ 2) ≤ ENNReal.ofReal (M_hi * p) := by
        rw [hT_enorm, hB_eq]
        have h1 : (2 : ℝ≥0∞) * (2 ^ 2 * (4 * ENNReal.ofReal ‖T‖ ^ 2 + 1) + 4 * ENNReal.ofReal B.toReal) =
            ENNReal.ofReal (2 * (4 * (4 * ‖T‖ ^ 2 + 1) + 4 * B.toReal)) := by
          symm
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_pow (norm_nonneg T)]
          simp only [ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
          norm_num
        have h2 : (4 : ℝ≥0∞) * ENNReal.ofReal ‖T‖ ^ 2 = ENNReal.ofReal (4 * ‖T‖ ^ 2) := by
          symm
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (norm_nonneg T),
            ENNReal.ofReal_ofNat]
        rw [h1, h2, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        dsimp only [M_hi]
        have hterm : p / (p - 2) * (4 * ‖T‖ ^ 2) ≤ p * (4 * ‖T‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hfrac (by positivity)
        nlinarith
      have hexp_nn : 0 ≤ 1 - 1 / p := by
        have : 1 / p ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      have hexp_le1 : 1 - 1 / p ≤ 1 := by linarith [show (0 : ℝ) < 1 / p by positivity]
      calc (ENNReal.ofReal p * (2 * (2 ^ 2 * (4 * ‖T‖ₑ ^ 2 + 1) + 4 * B)) +
            ENNReal.ofReal (p / (p - 2)) * (4 * ‖T‖ₑ ^ 2)) ^ (1 - 1 / p)
          ≤ (ENNReal.ofReal (M_hi * p)) ^ (1 - 1 / p) := ENNReal.rpow_le_rpow hbase_le hexp_nn
        _ = ENNReal.ofReal ((M_hi * p) ^ (1 - 1 / p)) := ENNReal.ofReal_rpow_of_pos (by nlinarith)
        _ ≤ ENNReal.ofReal ((M_hi * p) ^ (1 : ℝ)) := by
            apply ENNReal.ofReal_le_ofReal
            exact Real.rpow_le_rpow_of_exponent_le (by nlinarith) hexp_le1
        _ = ENNReal.ofReal (M_hi * p) := by rw [Real.rpow_one]
        _ ≤ ENNReal.ofReal (C * p) := ENNReal.ofReal_le_ofReal (by nlinarith)

/-! ### 5. Closure of `Kd_Lp_bound_proved` (Category B2c) -/

/-- Real-valued `L^p(ℝ²)` bound for `KdDir1 ϱ` over all `p ≥ 2` and `f ∈ C¹_c(ℝ²)`. -/
lemma exists_KdDir1_Lp_bound (ϱ : GevreyBump) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ p : ℝ, 2 ≤ p →
      ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
        Integrable (fun z => |KdDir1 ϱ f z| ^ p) ∧
        ∫ z, |KdDir1 ϱ f z| ^ p ≤ (C₁ * p) ^ p * ∫ z, |f z| ^ p := by
  obtain ⟨C₁, hC₁pos, hT⟩ := exists_T_kd_eLpNorm_le ϱ
  refine ⟨C₁, hC₁pos, fun p hp f hf hsupp => ?_⟩
  set fP : P2 → ℝ := f ∘ p2Equiv
  have hfP_cc1 : fP ∈ Cc1P2 := ⟨hf.comp p2Equiv.contDiff, hsupp.comp_homeomorph p2Equiv.toHomeomorph⟩
  have hbound := hT p hp ⟨fP, hfP_cc1⟩
  have hT_eq : (T_kd ϱ (embedCc1 ⟨fP, hfP_cc1⟩) : P2 → ℝ) =ᵐ[volume] KdDir1P ϱ fP := by
    rw [T_kd_apply_embed ϱ ⟨fP, hfP_cc1⟩]
    exact (KdDir1P_memLp_two ϱ ⟨fP, hfP_cc1⟩).coeFn_toLp
  have hf_eq : (embedCc1 ⟨fP, hfP_cc1⟩ : P2 → ℝ) =ᵐ[volume] fP :=
    (hfP_cc1.1.continuous.memLp_of_hasCompactSupport hfP_cc1.2).coeFn_toLp
  rw [eLpNorm_congr_ae hT_eq, eLpNorm_congr_ae hf_eq] at hbound
  have hKdP : KdDir1P ϱ fP = KdDir1 ϱ f ∘ p2Prod := by
    funext x
    simp only [KdDir1P, fP, Function.comp_apply, p2Equiv_eq_p2Prod]
    have hcomp : (f ∘ p2Equiv) ∘ p2Equiv.symm = f := by funext z; simp
    rw [hcomp]
  have hfP_eq : fP = f ∘ p2Prod := rfl
  rw [hKdP, hfP_eq,
    eLpNorm_comp_measurePreserving (KdDir1_continuous ϱ hf hsupp).aestronglyMeasurable mp_p2Prod,
    eLpNorm_comp_measurePreserving hf.continuous.aestronglyMeasurable mp_p2Prod] at hbound
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hq_top : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_toReal : q.toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hf_mem_q : MemLp f q volume := hf.continuous.memLp_of_hasCompactSupport hsupp
  have hKd_mem_q : MemLp (KdDir1 ϱ f) q volume :=
    (memLp_iff_eLpNorm_of_ne_zero hq0).2
      (lt_of_le_of_lt hbound (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_mem_q.eLpNorm_lt_top))
  have hpow_int : ∀ {g : ℝ × ℝ → ℝ}, MemLp g q volume →
      Integrable (fun z => |g z| ^ p) ∧
      ∫ z, |g z| ^ p = (eLpNorm g q volume).toReal ^ p := by
    intro g hg
    have hmeas : AEStronglyMeasurable (fun z => |g z| ^ p) volume :=
      (hg.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable
    have hlint : ∫⁻ z, ‖|g z| ^ p‖ₑ = eLpNorm g q volume ^ p := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hg.aestronglyMeasurable, hq_toReal,
        ← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one]
      refine lintegral_congr fun z => ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith)]
    have hint : Integrable (fun z => |g z| ^ p) := by
      refine ⟨hmeas, ?_⟩
      rw [hasFiniteIntegral_def, hlint]
      exact ENNReal.rpow_lt_top_of_nonneg (by linarith) hg.eLpNorm_lt_top.ne
    refine ⟨hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _) hmeas]
    have h1 : ∫⁻ z, ENNReal.ofReal (|g z| ^ p) = ∫⁻ z, ‖|g z| ^ p‖ₑ :=
      lintegral_congr fun z => by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [h1, hlint, ENNReal.toReal_rpow]
  obtain ⟨hi_Kd, heq_Kd⟩ := hpow_int hKd_mem_q
  obtain ⟨_, heq_f⟩ := hpow_int hf_mem_q
  refine ⟨hi_Kd, ?_⟩
  rw [heq_Kd, heq_f, ← Real.mul_rpow (by positivity) ENNReal.toReal_nonneg]
  refine Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ (by linarith)
  have hne : ENNReal.ofReal (C₁ * p) * eLpNorm f q volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_mem_q.eLpNorm_lt_top.ne
  have h := ENNReal.toReal_mono hne hbound
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h

/-- **Category B2c (`CZ_Kd_Lp_bound`):** Uniform-in-`d` `L^p(ℝ²)` Calderón–Zygmund bound for `K_d`
with explicit `O(p)` constant over all `p ≥ 2`, proved unconditionally with zero `sorry` and
strictly standard Lean axioms. -/
theorem Kd_Lp_bound_proved (ϱ : GevreyBump) :
    ∃ C : ℝ, ∀ d : ℝ, 0 < d → ∀ p : ℝ, 2 ≤ p →
      ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
        Integrable (fun z => ‖Kd ϱ d f z‖ ^ p) ∧
        ∫ z, ‖Kd ϱ d f z‖ ^ p ≤ (C * p) ^ p * ∫ z, |f z| ^ p := by
  obtain ⟨C₁, hC₁pos, hDir1⟩ := exists_KdDir1_Lp_bound ϱ
  refine ⟨2 * C₁, fun d hd p hp f hf hsupp => ?_⟩
  refine Kd_Lp_of_unit ϱ (fun g hg hgsupp => ?_) hd hf hsupp
  -- Component 2: `KdDir1 ϱ g`
  obtain ⟨hi2, hb2⟩ := hDir1 p hp g hg hgsupp
  -- Component 1: `-KdDir2 ϱ g`, reduced to `KdDir1 ϱ (g ∘ Prod.swap)` via coordinate-swap symmetry
  set swapCLM : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  set gS : ℝ × ℝ → ℝ := g ∘ Prod.swap
  have hgS_cd : ContDiff ℝ 1 gS := hg.comp swapCLM.contDiff
  have hgS_supp : HasCompactSupport gS := hgsupp.comp_homeomorph swapCLM.toHomeomorph
  obtain ⟨hi1S, hb1S⟩ := hDir1 p hp gS hgS_cd hgS_supp
  have hswap_eq : ∀ z : ℝ × ℝ, (Kd ϱ 1 g z).1 = -KdDir1 ϱ gS (Prod.swap z) := fun z => by
    rw [Kd_one_apply ϱ hg hgsupp z]
    dsimp only
    congr 1
    simp only [KdDir1]
    have hmp := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).integral_comp MeasurableEquiv.prodComm.measurableEmbedding
      (fun y : ℝ × ℝ => Gcut ϱ 1 y * fderiv ℝ gS (Prod.swap z - y) (1, 0))
    rw [← Measure.volume_eq_prod] at hmp
    rw [← hmp]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hG_swap : Gcut ϱ 1 (y.2, y.1) = Gcut ϱ 1 y := by
      simp only [Gcut]; ring_nf
    have hfd_swap : fderiv ℝ gS (Prod.swap z - (y.2, y.1)) (1, 0) = fderiv ℝ g (z - y) (0, 1) := by
      have h1 : HasFDerivAt gS ((fderiv ℝ g (z - y)).comp swapCLM.toContinuousLinearMap)
          (Prod.swap z - (y.2, y.1)) := by
        have heq : swapCLM (Prod.swap z - (y.2, y.1)) = z - y := by ext <;> simp [swapCLM]
        rw [← heq]
        exact (hg.differentiable (by simp) _).hasFDerivAt.comp _ swapCLM.hasFDerivAt
      rw [h1.fderiv]
      simp [swapCLM]
    change Gcut ϱ 1 y * fderiv ℝ g (z - y) (0, 1) =
      Gcut ϱ 1 (y.2, y.1) * fderiv ℝ gS (Prod.swap z - (y.2, y.1)) (1, 0)
    rw [hG_swap, hfd_swap]
  have hmp_swap : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have hi1 : Integrable (fun z => |(Kd ϱ 1 g z).1| ^ p) := by
    have h1 := (hmp_swap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).2 hi1S
    refine h1.congr (Eventually.of_forall fun z => ?_)
    simp only [Function.comp_apply, hswap_eq z, abs_neg]; rfl
  have hb1 : ∫ z, |(Kd ϱ 1 g z).1| ^ p ≤ (C₁ * p) ^ p * ∫ z, |g z| ^ p := by
    have h1 : ∫ z, |(Kd ϱ 1 g z).1| ^ p = ∫ z, |KdDir1 ϱ gS z| ^ p := by
      have h := hmp_swap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
        (fun z => |KdDir1 ϱ gS z| ^ p)
      rw [← h]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [hswap_eq z, abs_neg]; rfl
    have h2 : ∫ z, |gS z| ^ p = ∫ z, |g z| ^ p := by
      have h := hmp_swap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
        (fun z => |g z| ^ p)
      exact h
    rw [h1, ← h2]
    exact hb1S
  have hi2' : Integrable (fun z => |(Kd ϱ 1 g z).2| ^ p) :=
    hi2.congr (Eventually.of_forall fun z => by dsimp only; rw [KdDir1_eq_Kd_snd ϱ hg hgsupp z])
  have hb2' : ∫ z, |(Kd ϱ 1 g z).2| ^ p ≤ (C₁ * p) ^ p * ∫ z, |g z| ^ p := by
    have heq : ∫ z, |(Kd ϱ 1 g z).2| ^ p = ∫ z, |KdDir1 ϱ g z| ^ p :=
      integral_congr_ae (Eventually.of_forall fun z => by dsimp only; rw [KdDir1_eq_Kd_snd ϱ hg hgsupp z])
    rw [heq]; exact hb2
  have hpt : ∀ z : ℝ × ℝ, ‖Kd ϱ 1 g z‖ ^ p ≤ |(Kd ϱ 1 g z).1| ^ p + |(Kd ϱ 1 g z).2| ^ p := fun z => by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total |(Kd ϱ 1 g z).1| |(Kd ϱ 1 g z).2| with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg (Kd ϱ 1 g z).1) p]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg (Kd ϱ 1 g z).2) p]
  have hcont_Kd : Continuous (Kd ϱ 1 g) := by
    have hc1 : Continuous (fun z => (Kd ϱ 1 g z).1) := by
      have heq : (fun z => (Kd ϱ 1 g z).1) = fun z => -KdDir1 ϱ gS (Prod.swap z) := funext hswap_eq
      rw [heq]; exact ((KdDir1_continuous ϱ hgS_cd hgS_supp).comp continuous_swap).neg
    have hc2 : Continuous (fun z => (Kd ϱ 1 g z).2) := by
      have heq : (fun z => (Kd ϱ 1 g z).2) = KdDir1 ϱ g := funext fun z => (KdDir1_eq_Kd_snd ϱ hg hgsupp z).symm
      rw [heq]; exact KdDir1_continuous ϱ hg hgsupp
    exact hc1.prodMk hc2
  have hi_tot : Integrable (fun z => ‖Kd ϱ 1 g z‖ ^ p) := by
    refine (hi1.add hi2').mono' ((hcont_Kd.norm.rpow_const fun _ => Or.inr (by linarith)).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hpt z
  refine ⟨hi_tot, ?_⟩
  have h2le : (2 : ℝ) ≤ 2 ^ p := by
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ 2 ^ p := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  calc ∫ z, ‖Kd ϱ 1 g z‖ ^ p
      ≤ ∫ z, (|(Kd ϱ 1 g z).1| ^ p + |(Kd ϱ 1 g z).2| ^ p) := integral_mono hi_tot (hi1.add hi2') hpt
    _ = (∫ z, |(Kd ϱ 1 g z).1| ^ p) + ∫ z, |(Kd ϱ 1 g z).2| ^ p := integral_add hi1 hi2'
    _ ≤ (C₁ * p) ^ p * (∫ z, |g z| ^ p) + (C₁ * p) ^ p * ∫ z, |g z| ^ p := add_le_add hb1 hb2'
    _ = 2 * (C₁ * p) ^ p * ∫ z, |g z| ^ p := by ring
    _ ≤ 2 ^ p * (C₁ * p) ^ p * ∫ z, |g z| ^ p := by gcongr
    _ = ((2 * C₁) * p) ^ p * ∫ z, |g z| ^ p := by
        rw [← Real.mul_rpow zero_le_two (by positivity)]; congr 2; ring

end SQG.CZ
