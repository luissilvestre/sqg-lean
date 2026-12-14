/-
`sqg.tex`, Section 2.1: the kernel facts (e:kfar) and (e:riesz) in the form used in
Sections 4 and 5.

These are *library nodes*: they are not used in the wiring of `Sqg/Choice/Main.lean`, which
is purely logical, but in the proofs of the leaves listed in `NOTES.md` (the automatic bounds
for the far fields, Lemmas 4.1–4.3, Lemma 5.1).
-/
import Sqg.Choice.Basic
import Sqg.Torus.KernelRepr
import Sqg.ExternalResults

open Real Set MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace SQG

/-- The kernel `k_d = J∇G_d^cut` of the near-field operator `K_d`, (e:near). -/
def nearKernel (ϱ : GevreyBump) (d : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-(fderiv ℝ (Gcut ϱ d) z (0, 1)), fderiv ℝ (Gcut ϱ d) z (1, 0))

/-- The kernel `k - k_d` of `𝒰 - K_d` on the torus.

At `z = 0` both `velKernel` and `nearKernel` are singular; with the conventions of Lean
(`x / 0 = 0`, `fderiv` of a non-differentiable function is `0`) one gets
`farKernel ϱ d 0 = kernelTail 0`, which is the value of the smooth extension. The node
`farKernel_bound` relies on this. -/
def farKernel (ϱ : GevreyBump) (d : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := velKernel z - nearKernel ϱ d z

namespace FarKernelAux

open KernelAux

/-- The Euclidean potential `G(z) = (2π|z|)⁻¹`. -/
def euclidPot (z : ℝ × ℝ) : ℝ := (2 * π * elen z)⁻¹

/-- The product bump `φ_d(z) = ϱ(z₁/d) ϱ(z₂/d)`. -/
def bumpProd (ϱ : GevreyBump) (d : ℝ) (z : ℝ × ℝ) : ℝ :=
  ϱ.toFun (z.1 / d) * ϱ.toFun (z.2 / d)

/-- `J ∇ φ_d(z) = (-∂₂ φ_d, ∂₁ φ_d)`. -/
def gradBump (ϱ : GevreyBump) (d : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-(ϱ.toFun (z.1 / d) * (deriv ϱ.toFun (z.2 / d) / d)),
    (deriv ϱ.toFun (z.1 / d) / d) * ϱ.toFun (z.2 / d))

/-- The Euclidean part of the far kernel: `euclidKernel - nearKernel`. -/
def euclidFar (ϱ : GevreyBump) (d : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  euclidKernel z - nearKernel ϱ d z

lemma Gcut_eq_mul (ϱ : GevreyBump) (d : ℝ) (z : ℝ × ℝ) :
    Gcut ϱ d z = bumpProd ϱ d z * euclidPot z := by
  simp only [Gcut, bumpProd, euclidPot, elen, div_eq_mul_inv]

lemma euclidPot_analyticAt {z : ℝ × ℝ} (hz : z ≠ 0) : AnalyticAt ℝ euclidPot z := by
  have hpos : 0 < z.1 ^ 2 + z.2 ^ 2 := by
    have := elen_pos hz; rw [elen] at this; exact Real.sqrt_pos.1 this
  have hq : AnalyticAt ℝ (fun w : ℝ × ℝ => w.1 ^ 2 + w.2 ^ 2) z :=
    (analyticAt_fst.pow 2).add (analyticAt_snd.pow 2)
  have he : AnalyticAt ℝ elen z :=
    AnalyticAt.comp (g := Real.sqrt) (f := fun w : ℝ × ℝ => w.1 ^ 2 + w.2 ^ 2)
      (analyticAt_sqrt hpos) hq
  have hden : AnalyticAt ℝ (fun w => 2 * π * elen w) z := analyticAt_const.mul he
  have hne : 2 * π * elen z ≠ 0 := by have := elen_pos hz; positivity
  exact hden.inv hne

lemma euclidPot_contDiffAt {z : ℝ × ℝ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ euclidPot z :=
  (euclidPot_analyticAt hz).contDiffAt

lemma euclidPot_rotMap (a b : ℝ) (h : (a, b) ≠ (0 : ℝ × ℝ)) (w : ℝ × ℝ) :
    euclidPot (rotMap a b w) = (elen (a, b))⁻¹ * euclidPot w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [euclidPot, elen]
  have hr := elen_pos h
  have he := elen_pos hw
  rw [euclidPot, elen_rotMap, euclidPot]
  field_simp

lemma euclidPot_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (z : ℝ × ℝ), z ≠ 0 →
      ‖iteratedFDeriv ℝ n euclidPot z‖ ≤ C ^ (n + 1) * (n.factorial : ℝ) / elen z ^ (n + 1) := by
  obtain ⟨C₀, hC₀, hb⟩ := exists_iteratedFDeriv_bound_of_analyticAt
    (euclidPot_analyticAt (z := (1, 0)) (by simp))
  refine ⟨2 * C₀, by linarith, fun n z hz => ?_⟩
  set r := elen z with hr
  have hrpos : 0 < r := elen_pos hz
  have hr2 : z.1 ^ 2 + z.2 ^ 2 = r ^ 2 := by
    rw [hr, elen, Real.sq_sqrt (by positivity)]
  have hz1 : |z.1| ≤ r := (norm_fst_le z).trans (norm_le_elen z)
  have hz2 : |z.2| ≤ r := (norm_snd_le z).trans (norm_le_elen z)
  set A := rotMap z.1 z.2 with hA
  set B := (r ^ 2)⁻¹ • rotMap z.1 (-z.2) with hB
  have hBz : B z = (1, 0) := by
    rw [hB, smul_apply, rotMap_apply]
    ext
    · simp only [Prod.smul_mk, smul_eq_mul]; field_simp; linarith
    · simp only [Prod.smul_mk, smul_eq_mul]; ring
  have hAB : ∀ w, A (B w) = w := by
    intro w
    rw [hB, smul_apply, map_smul, hA, rotMap_apply, rotMap_apply]
    ext
    · simp only [Prod.smul_mk, smul_eq_mul]; field_simp; linear_combination w.1 * hr2
    · simp only [Prod.smul_mk, smul_eq_mul]; field_simp; linear_combination w.2 * hr2
  have hfun : euclidPot = fun w => r⁻¹ * (euclidPot ∘ B) w := by
    funext w
    simp only [Function.comp_apply]
    have h1 := euclidPot_rotMap z.1 z.2 hz (B w)
    rw [← hA, hAB] at h1
    exact h1
  have h0 : IsOpen ({0}ᶜ : Set (ℝ × ℝ)) := isOpen_compl_singleton
  have hK : ContDiffOn ℝ ∞ euclidPot {0}ᶜ := fun w hw =>
    (euclidPot_contDiffAt hw).contDiffWithinAt
  have hpre : IsOpen (B ⁻¹' {0}ᶜ) := h0.preimage B.continuous
  have hzpre : z ∈ B ⁻¹' {0}ᶜ := by simp [hBz]
  have h1 : iteratedFDeriv ℝ n (euclidPot ∘ B) z
      = (iteratedFDeriv ℝ n euclidPot (1, 0)).compContinuousLinearMap fun _ => B := by
    have := B.iteratedFDerivWithin_comp_right hK h0.uniqueDiffOn hpre.uniqueDiffOn (x := z)
      (by simp [hBz]) (i := n) (by exact_mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen n hpre hzpre,
      iteratedFDerivWithin_of_isOpen n h0 (by simp [hBz]), hBz] at this
    exact this
  have hcd : ContDiffAt ℝ n (euclidPot ∘ B) z :=
    ((hK.comp_continuousLinearMap B).contDiffAt (hpre.mem_nhds hzpre)).of_le
      (by exact_mod_cast le_top)
  have h2 : iteratedFDeriv ℝ n euclidPot z =
      r⁻¹ • ((iteratedFDeriv ℝ n euclidPot (1, 0)).compContinuousLinearMap fun _ => B) := by
    conv_lhs => rw [hfun]
    rw [show (fun w => r⁻¹ * (euclidPot ∘ B) w) = r⁻¹ • (euclidPot ∘ B) from rfl,
      iteratedFDeriv_const_smul_apply hcd, h1]
  have hnB : ‖B‖ ≤ 2 / r := by
    rw [hB, norm_smul, norm_inv, norm_pow, Real.norm_of_nonneg hrpos.le]
    have : ‖rotMap z.1 (-z.2)‖ ≤ 2 * r :=
      (norm_rotMap_le _ _).trans (by rw [abs_neg]; linarith)
    calc (r ^ 2)⁻¹ * ‖rotMap z.1 (-z.2)‖ ≤ (r ^ 2)⁻¹ * (2 * r) := by gcongr
      _ = 2 / r := by field_simp
  rw [h2, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrpos.le)]
  calc r⁻¹ * ‖(iteratedFDeriv ℝ n euclidPot (1, 0)).compContinuousLinearMap fun _ => B‖
      ≤ r⁻¹ * (C₀ ^ (n + 1) * (n.factorial : ℝ) * (2 / r) ^ n) := by
        gcongr
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        gcongr
        exact hb n
    _ ≤ (2 * C₀) ^ (n + 1) * (n.factorial : ℝ) / r ^ (n + 1) := by
        have h2le : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
        rw [div_pow, mul_pow]
        have hpos : 0 < r ^ (n + 1) := pow_pos hrpos (n + 1)
        rw [le_div_iff₀ hpos]
        have hr_eq : r⁻¹ * (C₀ ^ (n + 1) * (n.factorial : ℝ) * (2 ^ n / r ^ n)) * r ^ (n + 1) =
            2 ^ n * C₀ ^ (n + 1) * (n.factorial : ℝ) := by
          field_simp; ring
        rw [hr_eq]
        gcongr

lemma hasFDerivAt_euclidPot {z : ℝ × ℝ} (hz : z ≠ 0) :
    HasFDerivAt euclidPot
      ((-z.1 / (2 * π * elen z ^ 3)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-z.2 / (2 * π * elen z ^ 3)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have he : 0 < elen z := elen_pos hz
  have hsq : 0 < z.1 ^ 2 + z.2 ^ 2 := by
    rw [elen] at he; exact Real.sqrt_pos.1 he
  have hq : HasFDerivAt (fun w : ℝ × ℝ => w.1 ^ 2 + w.2 ^ 2)
      ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have h1 : HasFDerivAt (fun w : ℝ × ℝ => w.1 ^ 2) ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
      have := (hasDerivAt_pow 2 z.1).comp_hasFDerivAt z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
      simpa [Function.comp_def, mul_comm] using this
    have h2 : HasFDerivAt (fun w : ℝ × ℝ => w.2 ^ 2) ((2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
      have := (hasDerivAt_pow 2 z.2).comp_hasFDerivAt z (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
      simpa [Function.comp_def, mul_comm] using this
    exact h1.add h2
  have hsqrt : HasDerivAt Real.sqrt (2 * √(z.1 ^ 2 + z.2 ^ 2))⁻¹ (z.1 ^ 2 + z.2 ^ 2) := by
    simpa [one_div] using Real.hasDerivAt_sqrt hsq.ne'
  have helen : HasFDerivAt elen
      ((2 * elen z)⁻¹ • ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    hsqrt.comp_hasFDerivAt z hq
  have hmul := helen.const_mul (2 * π)
  have hden_ne : 2 * π * elen z ≠ 0 := by positivity
  have hinv := (hasDerivAt_inv hden_ne).comp_hasFDerivAt z hmul
  refine hinv.congr_fderiv ?_
  ext
  · simp; field_simp
  · simp; field_simp

lemma hasFDerivAt_bumpProd (ϱ : GevreyBump) {d : ℝ} (z : ℝ × ℝ) :
    HasFDerivAt (bumpProd ϱ d)
      (((deriv ϱ.toFun (z.1 / d) / d) * ϱ.toFun (z.2 / d)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (ϱ.toFun (z.1 / d) * (deriv ϱ.toFun (z.2 / d) / d)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have hd1 : HasDerivAt (fun t : ℝ => ϱ.toFun (t / d)) (deriv ϱ.toFun (z.1 / d) / d) z.1 := by
    have h1 : HasDerivAt (fun t : ℝ => t / d) (1 / d) z.1 := (hasDerivAt_id z.1).div_const d
    have h2 : HasDerivAt ϱ.toFun (deriv ϱ.toFun (z.1 / d)) (z.1 / d) :=
      (ϱ.smooth.differentiable (by simp) _).hasDerivAt
    have h3 : HasDerivAt (fun t : ℝ => ϱ.toFun (t / d)) (deriv ϱ.toFun (z.1 / d) * (1 / d)) z.1 :=
      h2.comp z.1 h1
    simpa [div_eq_mul_inv] using h3
  have hd2 : HasDerivAt (fun t : ℝ => ϱ.toFun (t / d)) (deriv ϱ.toFun (z.2 / d) / d) z.2 := by
    have h1 : HasDerivAt (fun t : ℝ => t / d) (1 / d) z.2 := (hasDerivAt_id z.2).div_const d
    have h2 : HasDerivAt ϱ.toFun (deriv ϱ.toFun (z.2 / d)) (z.2 / d) :=
      (ϱ.smooth.differentiable (by simp) _).hasDerivAt
    have h3 : HasDerivAt (fun t : ℝ => ϱ.toFun (t / d)) (deriv ϱ.toFun (z.2 / d) * (1 / d)) z.2 :=
      h2.comp z.2 h1
    simpa [div_eq_mul_inv] using h3
  have hf1 : HasFDerivAt (fun w : ℝ × ℝ => ϱ.toFun (w.1 / d))
      ((deriv ϱ.toFun (z.1 / d) / d) • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hd1.comp_hasFDerivAt z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have hf2 : HasFDerivAt (fun w : ℝ × ℝ => ϱ.toFun (w.2 / d))
      ((deriv ϱ.toFun (z.2 / d) / d) • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hd2.comp_hasFDerivAt z (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  have hmul := hf1.mul hf2
  refine hmul.congr_fderiv ?_
  ext <;> simp [mul_comm, mul_left_comm, add_comm]

lemma nearKernel_eq_of_ne_zero (ϱ : GevreyBump) {d : ℝ} {z : ℝ × ℝ} (hz : z ≠ 0) :
    nearKernel ϱ d z = bumpProd ϱ d z • euclidKernel z + euclidPot z • gradBump ϱ d z := by
  have hG : Gcut ϱ d = bumpProd ϱ d * euclidPot := funext (Gcut_eq_mul ϱ d)
  have hfd := (hasFDerivAt_bumpProd ϱ (d := d) z).mul (hasFDerivAt_euclidPot hz)
  unfold nearKernel
  rw [hG, hfd.fderiv]
  ext
  · simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, Prod.fst_add, Prod.smul_fst, euclidKernel, gradBump]
    ring
  · simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, Prod.snd_add, Prod.smul_snd, euclidKernel, gradBump]
    ring

lemma Gcut_not_differentiableAt_zero (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) :
    ¬ DifferentiableAt ℝ (Gcut ϱ d) 0 := by
  intro hdiff
  have hcont : ContinuousAt (fun t : ℝ => Gcut ϱ d (t, 0)) 0 := by
    have h2 : ContinuousAt (fun t : ℝ => (t, (0 : ℝ))) 0 :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact ContinuousAt.comp (g := Gcut ϱ d) (f := fun t : ℝ => (t, (0 : ℝ))) hdiff.continuousAt h2
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont 1 zero_lt_one
  set M := |Gcut ϱ d 0| + 2 with hM
  have hMpos : 0 < M := by positivity
  set t := min (min (δ / 2) (d / 4)) (1 / (2 * π * M)) with ht
  have htpos : 0 < t := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have htδ : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos htpos]
    exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have htd : |t / d| ≤ 1 / 2 := by
    rw [abs_of_pos (div_pos htpos hd), div_le_iff₀ hd]
    have : t ≤ d / 4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hval : Gcut ϱ d (t, 0) = (2 * π * t)⁻¹ := by
    rw [Gcut_eq_mul, bumpProd, euclidPot, elen]
    have h0 : |(0 : ℝ) / d| ≤ 1 / 2 := by simp
    rw [ϱ.one _ htd, ϱ.one _ h0]
    simp [Real.sqrt_sq htpos.le]
  have hbig : M ≤ (2 * π * t)⁻¹ := by
    rw [le_inv_comm₀ hMpos (by positivity)]
    have htM : t ≤ 1 / (2 * π * M) := min_le_right _ _
    have hpi : 0 < 2 * π := by positivity
    have h1 : 2 * π * t ≤ 2 * π * (1 / (2 * π * M)) := by gcongr
    have h2 : 2 * π * (1 / (2 * π * M)) = M⁻¹ := by field_simp
    linarith
  have hnear := hball htδ
  rw [Real.dist_eq, show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, hval] at hnear
  have h1 : (2 * π * t)⁻¹ - |Gcut ϱ d 0| ≤ |(2 * π * t)⁻¹ - Gcut ϱ d 0| := by
    calc (2 * π * t)⁻¹ - |Gcut ϱ d 0| ≤ |(2 * π * t)⁻¹| - |Gcut ϱ d 0| := by
          gcongr; exact le_abs_self _
      _ ≤ |(2 * π * t)⁻¹ - Gcut ϱ d 0| := abs_sub_abs_le_abs_sub _ _
  linarith

lemma nearKernel_zero (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) : nearKernel ϱ d 0 = 0 := by
  unfold nearKernel
  rw [fderiv_zero_of_not_differentiableAt (Gcut_not_differentiableAt_zero ϱ hd)]
  simp

lemma euclidFar_eq_of_ne_zero (ϱ : GevreyBump) {d : ℝ} {z : ℝ × ℝ} (hz : z ≠ 0) :
    euclidFar ϱ d z = (1 - bumpProd ϱ d z) • euclidKernel z - euclidPot z • gradBump ϱ d z := by
  rw [euclidFar, nearKernel_eq_of_ne_zero ϱ hz, sub_smul, one_smul]
  abel

lemma deriv_bump_zero_of_lt_half (ϱ : GevreyBump) {t : ℝ} (ht : |t| < 1 / 2) :
    deriv ϱ.toFun t = 0 := by
  have hev : ϱ.toFun =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    have hmem : Metric.ball t (1 / 2 - |t|) ∈ 𝓝 t := Metric.ball_mem_nhds t (by linarith)
    filter_upwards [hmem] with s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hle : |s| ≤ 1 / 2 := by
      have := abs_sub_abs_le_abs_sub s t
      linarith
    exact ϱ.one s hle
  rw [hev.deriv_eq, deriv_const]

lemma deriv_bump_zero_of_support (ϱ : GevreyBump) {r t : ℝ} (hr : ∀ x, r ≤ |x| → ϱ.toFun x = 0)
    (ht : r < |t|) : deriv ϱ.toFun t = 0 := by
  have hev : ϱ.toFun =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    have hmem : Metric.ball t (|t| - r) ∈ 𝓝 t := Metric.ball_mem_nhds t (by linarith)
    filter_upwards [hmem] with s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hge : r ≤ |s| := by
      have := abs_sub_abs_le_abs_sub t s
      rw [abs_sub_comm] at this
      linarith
    exact hr s hge
  rw [hev.deriv_eq, deriv_const]

lemma euclidFar_eq_zero_of_mem_osqr (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {z : ℝ × ℝ}
    (hz : z ∈ osqr (d / 2)) : euclidFar ϱ d z = 0 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [euclidFar, euclidKernel_zero, nearKernel_zero ϱ hd]
  rw [euclidFar_eq_of_ne_zero ϱ hz0]
  have h1 : |z.1 / d| < 1 / 2 := by
    rw [abs_div, abs_of_pos hd, div_lt_iff₀ hd]; linarith [hz.1]
  have h2 : |z.2 / d| < 1 / 2 := by
    rw [abs_div, abs_of_pos hd, div_lt_iff₀ hd]; linarith [hz.2]
  have hb : bumpProd ϱ d z = 1 := by
    simp [bumpProd, ϱ.one _ h1.le, ϱ.one _ h2.le]
  have hg : gradBump ϱ d z = 0 := by
    simp [gradBump, deriv_bump_zero_of_lt_half ϱ h1, deriv_bump_zero_of_lt_half ϱ h2]
  simp [hb, hg]

lemma euclidFar_eq_euclidKernel_of_far (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) :
    ∃ r < 1, ∀ z : ℝ × ℝ, r * d < |z.1| ∨ r * d < |z.2| →
      euclidFar ϱ d z = euclidKernel z := by
  obtain ⟨r, hr, hsupp⟩ := ϱ.support
  refine ⟨max r (1 / 2), max_lt hr (by norm_num), fun z hz => ?_⟩
  have hrpos : 0 < max r (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rcases hz with h | h <;> simp at h <;> nlinarith
  rw [euclidFar_eq_of_ne_zero ϱ hz0]
  have hcase : r < |z.1 / d| ∨ r < |z.2 / d| := by
    rcases hz with h | h
    · left; rw [abs_div, abs_of_pos hd, lt_div_iff₀ hd]
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le).trans_lt h
    · right; rw [abs_div, abs_of_pos hd, lt_div_iff₀ hd]
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le).trans_lt h
  rcases hcase with h1 | h2
  · have hb : bumpProd ϱ d z = 0 := by simp [bumpProd, hsupp _ h1.le]
    have hg : gradBump ϱ d z = 0 := by
      simp [gradBump, hsupp _ h1.le, deriv_bump_zero_of_support ϱ hsupp h1]
    simp [hb, hg]
  · have hb : bumpProd ϱ d z = 0 := by simp [bumpProd, hsupp _ h2.le]
    have hg : gradBump ϱ d z = 0 := by
      simp [gradBump, hsupp _ h2.le, deriv_bump_zero_of_support ϱ hsupp h2]
    simp [hb, hg]

lemma euclidFar_contDiff (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) :
    ContDiff ℝ ∞ (euclidFar ϱ d) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  rcases eq_or_ne z 0 with rfl | hz0
  · have hopen : IsOpen (osqr (d / 2)) :=
      (isOpen_lt continuous_fst.abs continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const)
    have h0 : (0 : ℝ × ℝ) ∈ osqr (d / 2) := by simp [osqr, hd]
    have hev : euclidFar ϱ d =ᶠ[𝓝 (0 : ℝ × ℝ)] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds h0] with w hw using euclidFar_eq_zero_of_mem_osqr ϱ hd hw
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hev : euclidFar ϱ d =ᶠ[𝓝 z]
        fun w => (1 - bumpProd ϱ d w) • euclidKernel w - euclidPot w • gradBump ϱ d w := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz0] with w hw using
        euclidFar_eq_of_ne_zero ϱ hw
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have h1 : ContDiff ℝ ∞ (fun w : ℝ × ℝ => ϱ.toFun (w.1 / d)) :=
      ϱ.smooth.comp (contDiff_fst.div_const d)
    have h2 : ContDiff ℝ ∞ (fun w : ℝ × ℝ => ϱ.toFun (w.2 / d)) :=
      ϱ.smooth.comp (contDiff_snd.div_const d)
    have h1' : ContDiff ℝ ∞ (fun w : ℝ × ℝ => deriv ϱ.toFun (w.1 / d) / d) :=
      ((contDiff_infty_iff_deriv.mp ϱ.smooth).2.comp (contDiff_fst.div_const d)).div_const d
    have h2' : ContDiff ℝ ∞ (fun w : ℝ × ℝ => deriv ϱ.toFun (w.2 / d) / d) :=
      ((contDiff_infty_iff_deriv.mp ϱ.smooth).2.comp (contDiff_snd.div_const d)).div_const d
    have hbp : ContDiff ℝ ∞ (bumpProd ϱ d) := h1.mul h2
    have hgb : ContDiff ℝ ∞ (gradBump ϱ d) := (h1.mul h2').neg.prodMk (h1'.mul h2)
    exact ((contDiffAt_const.sub hbp.contDiffAt).smul (euclidKernel_contDiffAt hz0)).sub
      ((euclidPot_contDiffAt hz0).smul hgb.contDiffAt)

lemma euclidFar_scale (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (z : ℝ × ℝ) :
    euclidFar ϱ d z = (d ^ 2)⁻¹ • euclidFar ϱ 1 (d⁻¹ • z) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [euclidFar, euclidKernel_zero, nearKernel_zero ϱ hd, nearKernel_zero ϱ one_pos]
  have hz1 : d⁻¹ • z ≠ 0 := smul_ne_zero (inv_ne_zero hd.ne') hz0
  rw [euclidFar_eq_of_ne_zero ϱ hz0, euclidFar_eq_of_ne_zero ϱ hz1]
  have helen : elen (d⁻¹ • z) = d⁻¹ * elen z := by
    rw [elen, elen, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul]
    have : (d⁻¹ * z.1) ^ 2 + (d⁻¹ * z.2) ^ 2 = (d⁻¹) ^ 2 * (z.1 ^ 2 + z.2 ^ 2) := by ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_nonneg.mpr hd.le)]
  have hbp : bumpProd ϱ d z = bumpProd ϱ 1 (d⁻¹ • z) := by
    simp [bumpProd, div_eq_mul_inv, mul_comm]
  have hK : euclidKernel z = (d ^ 2)⁻¹ • euclidKernel (d⁻¹ • z) := by
    have he := elen_pos hz0
    ext <;> simp only [euclidKernel, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, helen] <;>
      field_simp
  have hP : euclidPot z = d⁻¹ * euclidPot (d⁻¹ • z) := by
    have he := elen_pos hz0
    simp only [euclidPot, helen]
    field_simp
  have hG : gradBump ϱ d z = d⁻¹ • gradBump ϱ 1 (d⁻¹ • z) := by
    ext
    · simp only [gradBump, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_eq_mul_inv, inv_one,
        mul_one]
      rw [mul_comm z.1 d⁻¹, mul_comm z.2 d⁻¹]; ring
    · simp only [gradBump, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_eq_mul_inv, inv_one,
        mul_one]
      rw [mul_comm z.1 d⁻¹, mul_comm z.2 d⁻¹]; ring
  rw [hbp, hK, hP, hG, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  · congr 1; ring
  · congr 1; ring

/-! ### Gevrey-2 Leibniz algebra for the `d = 1` bound -/

lemma gevrey2_leibniz_sum {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * (A ^ (i + 1) * (i.factorial : ℝ) ^ 2) *
        (B ^ (n - i + 1) * ((n - i).factorial : ℝ) ^ 2)
      ≤ ((A + B) ^ 2) ^ (n + 1) * (n.factorial : ℝ) ^ 2 := by
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * (A ^ (i + 1) * (i.factorial : ℝ) ^ 2) *
        (B ^ (n - i + 1) * ((n - i).factorial : ℝ) ^ 2)
      ≤ A * B * ((n.choose i : ℝ) * A ^ i * B ^ (n - i)) * (n.factorial : ℝ) ^ 2 := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hch_pos : (1 : ℝ) ≤ n.choose i := by exact_mod_cast Nat.choose_pos hin
    have hfac : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
    have hfac2 : (i.factorial : ℝ) * ((n - i).factorial : ℝ) ≤ n.factorial := by
      nlinarith [show (0 : ℝ) ≤ (i.factorial : ℝ) * ((n - i).factorial : ℝ) by positivity]
    have hsq : (n.choose i : ℝ) * (i.factorial : ℝ) ^ 2 * ((n - i).factorial : ℝ) ^ 2 ≤
        (n.choose i : ℝ) * (n.factorial : ℝ) ^ 2 := by
      calc (n.choose i : ℝ) * (i.factorial : ℝ) ^ 2 * ((n - i).factorial : ℝ) ^ 2
          = ((n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ)) *
              ((i.factorial : ℝ) * ((n - i).factorial : ℝ)) := by ring
        _ = (n.factorial : ℝ) * ((i.factorial : ℝ) * ((n - i).factorial : ℝ)) := by rw [hfac]
        _ ≤ (n.factorial : ℝ) * (n.factorial : ℝ) := by gcongr
        _ = 1 * (n.factorial : ℝ) ^ 2 := by ring
        _ ≤ (n.choose i : ℝ) * (n.factorial : ℝ) ^ 2 := by gcongr
    have hpow : A ^ (i + 1) * B ^ (n - i + 1) = A * B * (A ^ i * B ^ (n - i)) := by ring
    calc (n.choose i : ℝ) * (A ^ (i + 1) * (i.factorial : ℝ) ^ 2) *
          (B ^ (n - i + 1) * ((n - i).factorial : ℝ) ^ 2)
        = (A ^ (i + 1) * B ^ (n - i + 1)) *
            ((n.choose i : ℝ) * (i.factorial : ℝ) ^ 2 * ((n - i).factorial : ℝ) ^ 2) := by ring
      _ ≤ (A ^ (i + 1) * B ^ (n - i + 1)) * ((n.choose i : ℝ) * (n.factorial : ℝ) ^ 2) := by
          gcongr
      _ = A * B * ((n.choose i : ℝ) * A ^ i * B ^ (n - i)) * (n.factorial : ℝ) ^ 2 := by
          rw [hpow]; ring
  calc ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * (A ^ (i + 1) * (i.factorial : ℝ) ^ 2) *
          (B ^ (n - i + 1) * ((n - i).factorial : ℝ) ^ 2)
      ≤ ∑ i ∈ Finset.range (n + 1),
          A * B * ((n.choose i : ℝ) * A ^ i * B ^ (n - i)) * (n.factorial : ℝ) ^ 2 :=
        Finset.sum_le_sum hterm
    _ = A * B * (∑ i ∈ Finset.range (n + 1), A ^ i * B ^ (n - i) * (n.choose i : ℝ)) *
          (n.factorial : ℝ) ^ 2 := by
        rw [← Finset.sum_mul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    _ = A * B * (A + B) ^ n * (n.factorial : ℝ) ^ 2 := by
        rw [add_pow]
    _ ≤ ((A + B) ^ 2) ^ (n + 1) * (n.factorial : ℝ) ^ 2 := by
        gcongr
        have hAB : 1 ≤ A + B := by linarith
        have h1 : A * B ≤ (A + B) ^ 2 := by nlinarith
        have h2 : (A + B) ^ n ≤ ((A + B) ^ 2) ^ n := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ hAB (by omega)
        calc A * B * (A + B) ^ n ≤ (A + B) ^ 2 * ((A + B) ^ 2) ^ n := by gcongr
          _ = ((A + B) ^ 2) ^ (n + 1) := by ring

lemma gevrey2_smul_on {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : ℝ × ℝ → ℝ} {g : ℝ × ℝ → F}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) {x : ℝ × ℝ} (hx : x ∈ U)
    (hfb : ∀ k, ‖iteratedFDeriv ℝ k f x‖ ≤ A ^ (k + 1) * (k.factorial : ℝ) ^ 2)
    (hgb : ∀ k, ‖iteratedFDeriv ℝ k g x‖ ≤ B ^ (k + 1) * (k.factorial : ℝ) ^ 2) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f y • g y) x‖ ≤
      ((A + B) ^ 2) ^ (n + 1) * (n.factorial : ℝ) ^ 2 := by
  rw [← iteratedFDerivWithin_of_isOpen n hU hx]
  refine (norm_iteratedFDerivWithin_smul_le hf hg hU.uniqueDiffOn hx
    (by exact_mod_cast le_top)).trans ?_
  refine (Finset.sum_le_sum fun i _ => ?_).trans (gevrey2_leibniz_sum hA hB n)
  rw [iteratedFDerivWithin_of_isOpen i hU hx, iteratedFDerivWithin_of_isOpen (n - i) hU hx]
  have h1 := hfb i
  have h2 := hgb (n - i)
  gcongr

lemma gevrey2_mul_on {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) {x : ℝ × ℝ} (hx : x ∈ U)
    (hfb : ∀ k, ‖iteratedFDeriv ℝ k f x‖ ≤ A ^ (k + 1) * (k.factorial : ℝ) ^ 2)
    (hgb : ∀ k, ‖iteratedFDeriv ℝ k g x‖ ≤ B ^ (k + 1) * (k.factorial : ℝ) ^ 2) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤
      ((A + B) ^ 2) ^ (n + 1) * (n.factorial : ℝ) ^ 2 :=
  gevrey2_smul_on hU hf hg hA hB hx hfb hgb n

lemma norm_iteratedFDeriv_comp_fst_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (w : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ n (fun z : ℝ × ℝ => f z.1) w‖ ≤ |iteratedDeriv n f w.1| := by
  have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_right hf w
    (i := n) (by exact_mod_cast le_top)
  change ‖iteratedFDeriv ℝ n (f ∘ ContinuousLinearMap.fst ℝ ℝ ℝ) w‖ ≤ _
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  have hfst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simpa using norm_fst_le v
  have hprod : ∏ _i : Fin n, ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hfst
  calc |iteratedDeriv n f w.1| * ∏ _i : Fin n, ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖
      ≤ |iteratedDeriv n f w.1| * 1 := by gcongr
    _ = |iteratedDeriv n f w.1| := mul_one _

lemma norm_iteratedFDeriv_comp_snd_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (w : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ n (fun z : ℝ × ℝ => f z.2) w‖ ≤ |iteratedDeriv n f w.2| := by
  have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_right hf w
    (i := n) (by exact_mod_cast le_top)
  change ‖iteratedFDeriv ℝ n (f ∘ ContinuousLinearMap.snd ℝ ℝ ℝ) w‖ ≤ _
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  have hsnd : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simpa using norm_snd_le v
  have hprod : ∏ _i : Fin n, ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hsnd
  calc |iteratedDeriv n f w.2| * ∏ _i : Fin n, ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖
      ≤ |iteratedDeriv n f w.2| * 1 := by gcongr
    _ = |iteratedDeriv n f w.2| := mul_one _

lemma norm_iteratedFDeriv_prodMk_le {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (n : ℕ) (w : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ n (fun z => (f z, g z)) w‖ ≤
      max ‖iteratedFDeriv ℝ n f w‖ ‖iteratedFDeriv ℝ n g w‖ := by
  have h1 : iteratedFDeriv ℝ n f w =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).compContinuousMultilinearMap
        (iteratedFDeriv ℝ n (fun z => (f z, g z)) w) := by
    have := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_left
      ((hf.prodMk hg).contDiffAt (x := w)) (i := n) (by exact_mod_cast le_top)
    exact this
  have h2 : iteratedFDeriv ℝ n g w =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).compContinuousMultilinearMap
        (iteratedFDeriv ℝ n (fun z => (f z, g z)) w) := by
    have := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_left
      ((hf.prodMk hg).contDiffAt (x := w)) (i := n) (by exact_mod_cast le_top)
    exact this
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [Prod.norm_def]
  have hf1 : (iteratedFDeriv ℝ n (fun z => (f z, g z)) w v).1 = iteratedFDeriv ℝ n f w v := by
    rw [h1]; rfl
  have hg1 : (iteratedFDeriv ℝ n (fun z => (f z, g z)) w v).2 = iteratedFDeriv ℝ n g w v := by
    rw [h2]; rfl
  rw [hf1, hg1]
  refine max_le ?_ ?_
  · exact ((iteratedFDeriv ℝ n f w).le_opNorm v).trans (by gcongr; exact le_max_left _ _)
  · exact ((iteratedFDeriv ℝ n g w).le_opNorm v).trans (by gcongr; exact le_max_right _ _)

lemma euclidFar_unit_bound (ϱ : GevreyBump) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (w : ℝ × ℝ), 1 / 2 ≤ ‖w‖ →
      ‖iteratedFDeriv ℝ n (euclidFar ϱ 1) w‖ ≤ C ^ (n + 1) * (n.factorial : ℝ) ^ 2 := by
  obtain ⟨Cϱ₀, hϱ₀⟩ := ϱ.gevrey
  have hCϱ₀ : 0 ≤ Cϱ₀ := by
    have := hϱ₀ 0 0
    simp only [iteratedDeriv_zero, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, one_pow,
      mul_one] at this
    exact (abs_nonneg _).trans this
  set Cϱ : ℝ := max 1 Cϱ₀ with hCϱ
  have hCϱ1 : 1 ≤ Cϱ := le_max_left _ _
  have hϱ : ∀ k x, |iteratedDeriv k ϱ.toFun x| ≤ Cϱ ^ (k + 1) * (k.factorial : ℝ) ^ 2 := fun k x =>
    (hϱ₀ k x).trans (by gcongr; exact le_max_right (1 : ℝ) Cϱ₀)
  have hϱ' : ∀ k x, |iteratedDeriv k (deriv ϱ.toFun) x| ≤
      (4 * Cϱ ^ 2) ^ (k + 1) * (k.factorial : ℝ) ^ 2 := by
    intro k x
    rw [← iteratedDeriv_succ']
    refine (hϱ (k + 1) x).trans ?_
    have hfac : (((k + 1).factorial : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    have hk4_nat : ∀ m : ℕ, (m + 1) ^ 2 ≤ 4 ^ (m + 1) := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ih =>
        have h1 : (m + 2) ^ 2 ≤ 4 * (m + 1) ^ 2 := by rw [sq, sq]; nlinarith
        calc (m + 2) ^ 2 ≤ 4 * (m + 1) ^ 2 := h1
          _ ≤ 4 * 4 ^ (m + 1) := Nat.mul_le_mul_left 4 ih
          _ = 4 ^ (m + 2) := by ring
    have hk4 : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 4 ^ (k + 1) := by exact_mod_cast hk4_nat k
    have hCpow : Cϱ ^ (k + 2) ≤ (Cϱ ^ 2) ^ (k + 1) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hCϱ1 (by omega)
    rw [hfac, mul_pow, mul_pow]
    calc Cϱ ^ (k + 2) * (((k + 1 : ℕ) : ℝ) ^ 2 * (k.factorial : ℝ) ^ 2)
        = Cϱ ^ (k + 2) * ((k + 1 : ℕ) : ℝ) ^ 2 * (k.factorial : ℝ) ^ 2 := by ring
      _ ≤ (Cϱ ^ 2) ^ (k + 1) * 4 ^ (k + 1) * (k.factorial : ℝ) ^ 2 := by gcongr
      _ = 4 ^ (k + 1) * (Cϱ ^ 2) ^ (k + 1) * (k.factorial : ℝ) ^ 2 := by ring
  obtain ⟨CE, hCE1, hCE⟩ := euclidKernel_bound
  obtain ⟨CP, hCP1, hCP⟩ := euclidPot_bound
  have hdϱ : ContDiff ℝ ∞ (deriv ϱ.toFun) := (contDiff_infty_iff_deriv.mp ϱ.smooth).2
  have hU : IsOpen ({0}ᶜ : Set (ℝ × ℝ)) := isOpen_compl_singleton
  have h1sm : ContDiff ℝ ∞ (fun w : ℝ × ℝ => ϱ.toFun w.1) := ϱ.smooth.comp contDiff_fst
  have h2sm : ContDiff ℝ ∞ (fun w : ℝ × ℝ => ϱ.toFun w.2) := ϱ.smooth.comp contDiff_snd
  have h1'sm : ContDiff ℝ ∞ (fun w : ℝ × ℝ => deriv ϱ.toFun w.1) := hdϱ.comp contDiff_fst
  have h2'sm : ContDiff ℝ ∞ (fun w : ℝ × ℝ => deriv ϱ.toFun w.2) := hdϱ.comp contDiff_snd
  set C1 := (Cϱ + Cϱ) ^ 2 with hC1
  have hC1_ge : 1 ≤ C1 := by nlinarith
  set Cbp := 1 + C1 with hCbp
  have hCbp_ge : 1 ≤ Cbp := by linarith
  set Cgb := (Cϱ + 4 * Cϱ ^ 2) ^ 2 with hCgb
  have hCgb_ge : 1 ≤ Cgb := by nlinarith
  set CE' := 4 * CE with hCE'
  have hCE'_ge : 1 ≤ CE' := by linarith
  set CP' := 2 * CP with hCP'
  have hCP'_ge : 1 ≤ CP' := by linarith
  set A1 := (Cbp + CE') ^ 2 with hA1
  set A2 := (CP' + Cgb) ^ 2 with hA2
  have hA1_ge : 1 ≤ A1 := by nlinarith
  have hA2_ge : 1 ≤ A2 := by nlinarith
  refine ⟨A1 + A2, by linarith, fun n w hw => ?_⟩
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
  have hew : 1 / 2 ≤ elen w := hw.trans (norm_le_elen w)
  have hev : euclidFar ϱ 1 =ᶠ[𝓝 w]
      fun z => (1 - bumpProd ϱ 1 z) • euclidKernel z - euclidPot z • gradBump ϱ 1 z := by
    filter_upwards [hU.mem_nhds hw0] with z hz using euclidFar_eq_of_ne_zero ϱ hz
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev n).eq_of_nhds]
  have hbp_eq : bumpProd ϱ 1 = fun z : ℝ × ℝ => ϱ.toFun z.1 * ϱ.toFun z.2 := by
    funext z; simp [bumpProd]
  have hgb_eq : gradBump ϱ 1 =
      fun z : ℝ × ℝ => (-(ϱ.toFun z.1 * deriv ϱ.toFun z.2), deriv ϱ.toFun z.1 * ϱ.toFun z.2) := by
    funext z; simp [gradBump]
  have hbp_sm : ContDiff ℝ ∞ (bumpProd ϱ 1) := by rw [hbp_eq]; exact h1sm.mul h2sm
  have hgb_sm : ContDiff ℝ ∞ (gradBump ϱ 1) := by
    rw [hgb_eq]; exact (h1sm.mul h2'sm).neg.prodMk (h1'sm.mul h2sm)
  have hsub1 : ContDiffAt ℝ ∞ (fun z => (1 - bumpProd ϱ 1 z) • euclidKernel z) w :=
    (contDiffAt_const.sub hbp_sm.contDiffAt).smul (euclidKernel_contDiffAt hw0)
  have hsub2 : ContDiffAt ℝ ∞ (fun z => euclidPot z • gradBump ϱ 1 z) w :=
    (euclidPot_contDiffAt hw0).smul hgb_sm.contDiffAt
  have hsplit : iteratedFDeriv ℝ n
      (fun z => (1 - bumpProd ϱ 1 z) • euclidKernel z - euclidPot z • gradBump ϱ 1 z) w =
      iteratedFDeriv ℝ n (fun z => (1 - bumpProd ϱ 1 z) • euclidKernel z) w -
      iteratedFDeriv ℝ n (fun z => euclidPot z • gradBump ϱ 1 z) w :=
    iteratedFDeriv_sub_apply (hsub1.of_le (by exact_mod_cast le_top))
      (hsub2.of_le (by exact_mod_cast le_top))
  rw [hsplit]
  have hb_bp : ∀ k, ‖iteratedFDeriv ℝ k (fun z => 1 - bumpProd ϱ 1 z) w‖ ≤
      Cbp ^ (k + 1) * (k.factorial : ℝ) ^ 2 := by
    intro k
    have hbp_k : ‖iteratedFDeriv ℝ k (bumpProd ϱ 1) w‖ ≤ C1 ^ (k + 1) * (k.factorial : ℝ) ^ 2 := by
      rw [hbp_eq]
      exact gevrey2_mul_on hU h1sm.contDiffOn h2sm.contDiffOn hCϱ1 hCϱ1 hw0
        (fun j => (norm_iteratedFDeriv_comp_fst_le ϱ.smooth j w).trans (hϱ j w.1))
        (fun j => (norm_iteratedFDeriv_comp_snd_le ϱ.smooth j w).trans (hϱ j w.2)) k
    have hdiff := iteratedFDeriv_sub_apply (f := fun _ : ℝ × ℝ => (1 : ℝ)) (g := bumpProd ϱ 1)
      contDiffAt_const (hbp_sm.contDiffAt.of_le (by exact_mod_cast le_top)) (i := k) (x := w)
    change ‖iteratedFDeriv ℝ k ((fun _ : ℝ × ℝ => (1 : ℝ)) - bumpProd ϱ 1) w‖ ≤ _
    rw [hdiff]
    refine (norm_sub_le _ _).trans ?_
    rcases k with _ | k
    · simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_one, zero_add, pow_one,
        Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] at hbp_k ⊢
      linarith
    · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero, zero_add]
      refine hbp_k.trans ?_
      gcongr; linarith
  have hb_K : ∀ k, ‖iteratedFDeriv ℝ k euclidKernel w‖ ≤
      CE' ^ (k + 1) * (k.factorial : ℝ) ^ 2 := by
    intro k
    refine (hCE k w hw0).trans ?_
    have h1 : (1 / 2 : ℝ) ^ (k + 2) ≤ elen w ^ (k + 2) := by gcongr
    have hfac : (k.factorial : ℝ) ≤ (k.factorial : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
      nlinarith
    have h2 : (2 : ℝ) ^ (k + 2) ≤ 4 ^ (k + 1) := by
      calc (2 : ℝ) ^ (k + 2) ≤ 2 ^ (2 * (k + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 4 ^ (k + 1) := by rw [pow_mul]; norm_num
    calc CE ^ (k + 1) * (k.factorial : ℝ) / elen w ^ (k + 2)
        ≤ CE ^ (k + 1) * (k.factorial : ℝ) / (1 / 2) ^ (k + 2) := by gcongr
      _ = 2 ^ (k + 2) * CE ^ (k + 1) * (k.factorial : ℝ) := by
          rw [one_div, inv_pow, div_inv_eq_mul]; ring
      _ ≤ 4 ^ (k + 1) * CE ^ (k + 1) * (k.factorial : ℝ) ^ 2 := by gcongr
      _ = CE' ^ (k + 1) * (k.factorial : ℝ) ^ 2 := by rw [hCE', mul_pow]
  have hb_P : ∀ k, ‖iteratedFDeriv ℝ k euclidPot w‖ ≤
      CP' ^ (k + 1) * (k.factorial : ℝ) ^ 2 := by
    intro k
    refine (hCP k w hw0).trans ?_
    have h1 : (1 / 2 : ℝ) ^ (k + 1) ≤ elen w ^ (k + 1) := by gcongr
    have hfac : (k.factorial : ℝ) ≤ (k.factorial : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
      nlinarith
    calc CP ^ (k + 1) * (k.factorial : ℝ) / elen w ^ (k + 1)
        ≤ CP ^ (k + 1) * (k.factorial : ℝ) / (1 / 2) ^ (k + 1) := by gcongr
      _ = 2 ^ (k + 1) * CP ^ (k + 1) * (k.factorial : ℝ) := by
          rw [one_div, inv_pow, div_inv_eq_mul]; ring
      _ ≤ 2 ^ (k + 1) * CP ^ (k + 1) * (k.factorial : ℝ) ^ 2 := by gcongr
      _ = CP' ^ (k + 1) * (k.factorial : ℝ) ^ 2 := by rw [hCP', mul_pow]
  have hb_gb : ∀ k, ‖iteratedFDeriv ℝ k (gradBump ϱ 1) w‖ ≤
      Cgb ^ (k + 1) * (k.factorial : ℝ) ^ 2 := by
    intro k
    rw [hgb_eq]
    refine (norm_iteratedFDeriv_prodMk_le (h1sm.mul h2'sm).neg (h1'sm.mul h2sm) k w).trans ?_
    have h4C : 1 ≤ 4 * Cϱ ^ 2 := by nlinarith
    refine max_le ?_ ?_
    · change ‖iteratedFDeriv ℝ k (-(fun x : ℝ × ℝ => ϱ.toFun x.1 * deriv ϱ.toFun x.2)) w‖ ≤ _
      rw [iteratedFDeriv_neg_apply, norm_neg]
      exact gevrey2_mul_on hU h1sm.contDiffOn h2'sm.contDiffOn hCϱ1 h4C hw0
        (fun j => (norm_iteratedFDeriv_comp_fst_le ϱ.smooth j w).trans (hϱ j w.1))
        (fun j => (norm_iteratedFDeriv_comp_snd_le hdϱ j w).trans (hϱ' j w.2)) k
    · have hcomm : ((4 * Cϱ ^ 2 + Cϱ) ^ 2) = Cgb := by rw [hCgb]; ring
      rw [← hcomm]
      exact gevrey2_mul_on hU h1'sm.contDiffOn h2sm.contDiffOn h4C hCϱ1 hw0
        (fun j => (norm_iteratedFDeriv_comp_fst_le hdϱ j w).trans (hϱ' j w.1))
        (fun j => (norm_iteratedFDeriv_comp_snd_le ϱ.smooth j w).trans (hϱ j w.2)) k
  have hterm1 := gevrey2_smul_on hU (contDiffOn_const.sub hbp_sm.contDiffOn)
    (fun z hz => (euclidKernel_contDiffAt hz).contDiffWithinAt) hCbp_ge hCE'_ge hw0 hb_bp hb_K n
  have hterm2 := gevrey2_smul_on hU (fun z hz => (euclidPot_contDiffAt hz).contDiffWithinAt)
    hgb_sm.contDiffOn hCP'_ge hCgb_ge hw0 hb_P hb_gb n
  have hpow : A1 ^ (n + 1) + A2 ^ (n + 1) ≤ (A1 + A2) ^ (n + 1) :=
    pow_add_pow_le (by positivity) (by positivity) (by omega)
  calc ‖iteratedFDeriv ℝ n (fun z => (1 - bumpProd ϱ 1 z) • euclidKernel z) w -
        iteratedFDeriv ℝ n (fun z => euclidPot z • gradBump ϱ 1 z) w‖
      ≤ ‖iteratedFDeriv ℝ n (fun z => (1 - bumpProd ϱ 1 z) • euclidKernel z) w‖ +
        ‖iteratedFDeriv ℝ n (fun z => euclidPot z • gradBump ϱ 1 z) w‖ := norm_sub_le _ _
    _ ≤ A1 ^ (n + 1) * (n.factorial : ℝ) ^ 2 + A2 ^ (n + 1) * (n.factorial : ℝ) ^ 2 :=
        add_le_add hterm1 hterm2
    _ = (A1 ^ (n + 1) + A2 ^ (n + 1)) * (n.factorial : ℝ) ^ 2 := by ring
    _ ≤ (A1 + A2) ^ (n + 1) * (n.factorial : ℝ) ^ 2 := by gcongr

lemma norm_iteratedFDeriv_euclidFar_scale (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d)
    (n : ℕ) (z : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ n (euclidFar ϱ d) z‖ ≤
      (d ^ (n + 2))⁻¹ * ‖iteratedFDeriv ℝ n (euclidFar ϱ 1) (d⁻¹ • z)‖ := by
  set S : ℝ × ℝ →L[ℝ] ℝ × ℝ := d⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)
  have hfun : euclidFar ϱ d = (d ^ 2)⁻¹ • (euclidFar ϱ 1 ∘ S) := by
    funext w
    simp only [Pi.smul_apply, Function.comp_apply, S, smul_apply,
      ContinuousLinearMap.id_apply]
    exact euclidFar_scale ϱ hd w
  have hcd : ContDiff ℝ ∞ (euclidFar ϱ 1) := euclidFar_contDiff ϱ one_pos
  have hcomp : iteratedFDeriv ℝ n (euclidFar ϱ 1 ∘ S) z =
      (iteratedFDeriv ℝ n (euclidFar ϱ 1) (S z)).compContinuousLinearMap fun _ => S :=
    S.iteratedFDeriv_comp_right hcd z (i := n) (by exact_mod_cast le_top)
  rw [hfun, iteratedFDeriv_const_smul_apply ((hcd.comp S.contDiff).contDiffAt.of_le
    (by exact_mod_cast le_top)), hcomp, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hS : ‖S‖ ≤ d⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp [S, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
  have hSz : S z = d⁻¹ • z := by simp [S]
  rw [hSz]
  calc (d ^ 2)⁻¹ * ‖(iteratedFDeriv ℝ n (euclidFar ϱ 1) (d⁻¹ • z)).compContinuousLinearMap
        fun _ => S‖
      ≤ (d ^ 2)⁻¹ * (‖iteratedFDeriv ℝ n (euclidFar ϱ 1) (d⁻¹ • z)‖ *
          ∏ _i : Fin n, ‖S‖) := by
        gcongr
        exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ (d ^ 2)⁻¹ * (‖iteratedFDeriv ℝ n (euclidFar ϱ 1) (d⁻¹ • z)‖ * (d⁻¹) ^ n) := by
        gcongr
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_pow_left₀ (norm_nonneg _) hS n
    _ = (d ^ (n + 2))⁻¹ * ‖iteratedFDeriv ℝ n (euclidFar ϱ 1) (d⁻¹ • z)‖ := by
        rw [inv_pow]; field_simp; ring

end FarKernelAux

open FarKernelAux KernelAux

/-- **Estimate (e:kfar)** (`sqg.tex` lines 240–245).
`|∂^α(k - k_d)(z)| ≤ C^{n+1} (n!)² (d + |z|)^{-2-n}` for `d < 1/4`, where `|z|` is the distance
to zero on the torus; the difference is smooth across the origin. From (e:k)
(`velKernel_bound`), `kernelTail_bound` and (e:gevrey). -/
theorem farKernel_bound (ϱ : GevreyBump) :
    ∃ C : ℝ, ∀ d : ℝ, 0 < d → d < 1 / 4 →
      ContDiffOn ℝ ∞ (farKernel ϱ d) (Ioo (-(2 * π)) (2 * π) ×ˢ Ioo (-(2 * π)) (2 * π)) ∧
      ∀ (n : ℕ) (z : ℝ × ℝ), z ∈ cell →
        ‖iteratedFDeriv ℝ n (farKernel ϱ d) z‖ ≤
          C ^ (n + 1) * (n.factorial : ℝ) ^ 2 / (d + elen z) ^ (n + 2) := by
  obtain ⟨CE, hCE1, hCE⟩ := euclidKernel_bound
  obtain ⟨CT, hCT1, hCT⟩ := kernelTail_bound_aux
  obtain ⟨C1, hC1, h1⟩ := euclidFar_unit_bound ϱ
  set C := 4 * CE + 9 * C1 + 64 * CT with hCdef
  refine ⟨C, fun d hd hd' => ?_⟩
  have hfeq : farKernel ϱ d = fun z => euclidFar ϱ d z + kernelTail z := by
    funext z; simp only [farKernel, euclidFar, velKernel_eq_add, Pi.add_apply]; abel
  have hsm_ef : ContDiff ℝ ∞ (euclidFar ϱ d) := euclidFar_contDiff ϱ hd
  refine ⟨?_, fun n z hz => ?_⟩
  · rw [hfeq]
    exact hsm_ef.contDiffOn.add kernelTail_contDiffOn
  · have hzn : ‖z‖ ≤ π := norm_le_pi_of_mem_cell hz
    have hz4 : ‖z‖ < 4 := hzn.trans_lt pi_lt_four
    have hz2pi : ‖z‖ < 2 * π := hzn.trans_lt (by linarith [pi_gt_three])
    have he7 : elen z ≤ 7 := (elen_le z).trans (by linarith [pi_lt_d2])
    have hde_pos : 0 < d + elen z := add_pos_of_pos_of_nonneg hd (elen_nonneg z)
    have hde8 : d + elen z ≤ 8 := by linarith
    have hsplit : iteratedFDeriv ℝ n (farKernel ϱ d) z =
        iteratedFDeriv ℝ n (euclidFar ϱ d) z + iteratedFDeriv ℝ n kernelTail z := by
      rw [hfeq]
      exact iteratedFDeriv_add_apply (hsm_ef.contDiffAt.of_le (by exact_mod_cast le_top))
        ((kernelTail_contDiffAt hz2pi).of_le (by exact_mod_cast le_top))
    rw [hsplit]
    have htail : ‖iteratedFDeriv ℝ n kernelTail z‖ ≤
        (64 * CT) ^ (n + 1) * (n.factorial : ℝ) ^ 2 / (d + elen z) ^ (n + 2) := by
      refine (hCT n z hz4).trans ?_
      rw [le_div_iff₀ (pow_pos hde_pos _)]
      have hfac : (n.factorial : ℝ) ≤ (n.factorial : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
        nlinarith
      have h8 : (d + elen z) ^ (n + 2) ≤ 64 ^ (n + 1) := by
        calc (d + elen z) ^ (n + 2) ≤ 8 ^ (n + 2) := by gcongr
          _ ≤ 8 ^ (2 * (n + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = 64 ^ (n + 1) := by rw [pow_mul]; norm_num
      calc CT ^ (n + 1) * (n.factorial : ℝ) * (d + elen z) ^ (n + 2)
          ≤ CT ^ (n + 1) * (n.factorial : ℝ) ^ 2 * 64 ^ (n + 1) := by gcongr
        _ = (64 * CT) ^ (n + 1) * (n.factorial : ℝ) ^ 2 := by rw [mul_pow]; ring
    have hef : ‖iteratedFDeriv ℝ n (euclidFar ϱ d) z‖ ≤
        (4 * CE + 9 * C1) ^ (n + 1) * (n.factorial : ℝ) ^ 2 / (d + elen z) ^ (n + 2) := by
      by_cases hsmall : ‖z‖ < d / 2
      · have hopen : IsOpen (osqr (d / 2)) :=
          (isOpen_lt continuous_fst.abs continuous_const).inter
            (isOpen_lt continuous_snd.abs continuous_const)
        have hmem : z ∈ osqr (d / 2) := by
          rw [Prod.norm_def] at hsmall
          exact ⟨(le_max_left _ _).trans_lt hsmall, (le_max_right _ _).trans_lt hsmall⟩
        have hev : euclidFar ϱ d =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [hopen.mem_nhds hmem] with w hw using euclidFar_eq_zero_of_mem_osqr ϱ hd hw
        have h0 : iteratedFDeriv ℝ n (fun _ : ℝ × ℝ => (0 : ℝ × ℝ)) = 0 := iteratedFDeriv_zero
        rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev n).eq_of_nhds, h0, Pi.zero_apply, norm_zero]
        positivity
      · push Not at hsmall
        by_cases hmid : ‖z‖ ≤ d
        · have hw : 1 / 2 ≤ ‖d⁻¹ • z‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← div_eq_inv_mul,
              le_div_iff₀ hd]
            linarith
          have hde3 : d + elen z ≤ 3 * d := by
            have := elen_le z; linarith
          refine (norm_iteratedFDeriv_euclidFar_scale ϱ hd n z).trans ?_
          refine (mul_le_mul_of_nonneg_left (h1 n (d⁻¹ • z) hw) (by positivity)).trans ?_
          rw [inv_mul_eq_div, div_le_div_iff₀ (pow_pos hd _) (pow_pos hde_pos _)]
          have h3 : (d + elen z) ^ (n + 2) ≤ 9 ^ (n + 1) * d ^ (n + 2) := by
            have h9 : (3 : ℝ) ^ (n + 2) ≤ 9 ^ (n + 1) := by
              calc (3 : ℝ) ^ (n + 2) ≤ 3 ^ (2 * (n + 1)) :=
                    pow_le_pow_right₀ (by norm_num) (by omega)
                _ = 9 ^ (n + 1) := by rw [pow_mul]; norm_num
            calc (d + elen z) ^ (n + 2) ≤ (3 * d) ^ (n + 2) := by gcongr
              _ = 3 ^ (n + 2) * d ^ (n + 2) := by rw [mul_pow]
              _ ≤ 9 ^ (n + 1) * d ^ (n + 2) := by gcongr
          calc C1 ^ (n + 1) * (n.factorial : ℝ) ^ 2 * (d + elen z) ^ (n + 2)
              ≤ C1 ^ (n + 1) * (n.factorial : ℝ) ^ 2 * (9 ^ (n + 1) * d ^ (n + 2)) := by gcongr
            _ = (9 * C1) ^ (n + 1) * (n.factorial : ℝ) ^ 2 * d ^ (n + 2) := by rw [mul_pow]; ring
            _ ≤ (4 * CE + 9 * C1) ^ (n + 1) * (n.factorial : ℝ) ^ 2 * d ^ (n + 2) := by
                gcongr; linarith
        · push Not at hmid
          obtain ⟨r, hr, hfar⟩ := euclidFar_eq_euclidKernel_of_far ϱ hd
          have hopen : IsOpen {w : ℝ × ℝ | r * d < |w.1| ∨ r * d < |w.2|} :=
            (isOpen_lt continuous_const continuous_fst.abs).union
              (isOpen_lt continuous_const continuous_snd.abs)
          have hmem : z ∈ {w : ℝ × ℝ | r * d < |w.1| ∨ r * d < |w.2|} := by
            have hrd : r * d < d := by nlinarith
            have hlt : r * d < ‖z‖ := hrd.trans hmid
            rw [Prod.norm_def, lt_max_iff] at hlt
            exact hlt
          have hev : euclidFar ϱ d =ᶠ[𝓝 z] euclidKernel := by
            filter_upwards [hopen.mem_nhds hmem] with w hw using hfar w hw
          rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev n).eq_of_nhds]
          have hz0 : z ≠ 0 := norm_pos_iff.1 (hd.trans hmid)
          have hez_pos : 0 < elen z := elen_pos hz0
          refine (hCE n z hz0).trans ?_
          have hde2 : d + elen z ≤ 2 * elen z := by
            have := norm_le_elen z; linarith
          have hfac : (n.factorial : ℝ) ≤ (n.factorial : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
            nlinarith
          have h4 : (2 : ℝ) ^ (n + 2) ≤ 4 ^ (n + 1) := by
            calc (2 : ℝ) ^ (n + 2) ≤ 2 ^ (2 * (n + 1)) :=
                  pow_le_pow_right₀ (by norm_num) (by omega)
              _ = 4 ^ (n + 1) := by rw [pow_mul]; norm_num
          rw [div_le_div_iff₀ (pow_pos hez_pos _) (pow_pos hde_pos _)]
          have hez_pow : 0 ≤ elen z ^ (n + 2) := (pow_pos hez_pos _).le
          calc CE ^ (n + 1) * (n.factorial : ℝ) * (d + elen z) ^ (n + 2)
              ≤ CE ^ (n + 1) * (n.factorial : ℝ) ^ 2 * (2 * elen z) ^ (n + 2) := by gcongr
            _ = (2 ^ (n + 2) * CE ^ (n + 1)) * (n.factorial : ℝ) ^ 2 * elen z ^ (n + 2) := by
                rw [mul_pow]; ring
            _ ≤ (4 ^ (n + 1) * CE ^ (n + 1)) * (n.factorial : ℝ) ^ 2 * elen z ^ (n + 2) := by
                gcongr
            _ = (4 * CE) ^ (n + 1) * (n.factorial : ℝ) ^ 2 * elen z ^ (n + 2) := by
                rw [mul_pow]
            _ ≤ (4 * CE + 9 * C1) ^ (n + 1) * (n.factorial : ℝ) ^ 2 * elen z ^ (n + 2) := by
                gcongr; linarith
    have hpow : (4 * CE + 9 * C1) ^ (n + 1) + (64 * CT) ^ (n + 1) ≤ C ^ (n + 1) := by
      rw [hCdef]
      exact pow_add_pow_le (by positivity) (by positivity) (by omega)
    calc ‖iteratedFDeriv ℝ n (euclidFar ϱ d) z + iteratedFDeriv ℝ n kernelTail z‖
        ≤ ‖iteratedFDeriv ℝ n (euclidFar ϱ d) z‖ + ‖iteratedFDeriv ℝ n kernelTail z‖ :=
          norm_add_le _ _
      _ ≤ (4 * CE + 9 * C1) ^ (n + 1) * (n.factorial : ℝ) ^ 2 / (d + elen z) ^ (n + 2) +
          (64 * CT) ^ (n + 1) * (n.factorial : ℝ) ^ 2 / (d + elen z) ^ (n + 2) :=
          add_le_add hef htail
      _ = ((4 * CE + 9 * C1) ^ (n + 1) + (64 * CT) ^ (n + 1)) *
          (n.factorial : ℝ) ^ 2 / (d + elen z) ^ (n + 2) := by ring
      _ ≤ C ^ (n + 1) * (n.factorial : ℝ) ^ 2 / (d + elen z) ^ (n + 2) := by gcongr

namespace FarKernelAux

lemma deriv_bump_odd (ϱ : GevreyBump) (t : ℝ) : deriv ϱ.toFun (-t) = -deriv ϱ.toFun t := by
  have h1 : HasDerivAt ϱ.toFun (deriv ϱ.toFun (-t)) (-t) :=
    (ϱ.smooth.differentiable (by simp) _).hasDerivAt
  have h2 : HasDerivAt (fun s => ϱ.toFun (-s)) (-deriv ϱ.toFun (-t)) t := by
    have hcomp := h1.comp t (hasDerivAt_neg t)
    simpa [Function.comp_def] using hcomp
  have h3 : (fun s => ϱ.toFun (-s)) = ϱ.toFun := funext ϱ.even
  rw [h3] at h2
  have h4 := h2.deriv
  linarith

lemma nearKernel_odd (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (z : ℝ × ℝ) :
    nearKernel ϱ d (-z) = -nearKernel ϱ d z := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [nearKernel_zero ϱ hd]
  have hnz : -z ≠ 0 := neg_ne_zero.mpr hz0
  rw [nearKernel_eq_of_ne_zero ϱ hnz, nearKernel_eq_of_ne_zero ϱ hz0]
  have hbp : bumpProd ϱ d (-z) = bumpProd ϱ d z := by
    simp [bumpProd, neg_div, ϱ.even]
  have hP : euclidPot (-z) = euclidPot z := by simp [euclidPot, elen_neg]
  have hG : gradBump ϱ d (-z) = -gradBump ϱ d z := by
    ext <;> simp [gradBump, neg_div, ϱ.even, deriv_bump_odd]
  rw [hbp, hP, hG, euclidKernel_neg, smul_neg, smul_neg, neg_add]

lemma farKernel_odd (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (z : ℝ × ℝ) :
    farKernel ϱ d (-z) = -farKernel ϱ d z := by
  simp [farKernel, velKernel_odd, nearKernel_odd ϱ hd, sub_eq_add_neg]
  abel

lemma integral_cell_odd {F : ℝ × ℝ → ℝ × ℝ} (hodd : ∀ z, F (-z) = -F z) :
    ∫ y in cell, F y = 0 := by
  have hcell_neg : Neg.neg ⁻¹' cell = cell := by
    ext ⟨x, y⟩
    simp only [mem_preimage, cell, mem_prod, mem_Icc, Prod.fst_neg, Prod.snd_neg]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hmp := Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))
  have h1 : ∫ y in cell, F y = ∫ y in cell, F (-y) := by
    have := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding F cell
    rw [hcell_neg] at this
    exact this.symm
  have h2 : ∫ y in cell, F (-y) = - ∫ y in cell, F y := by
    simp_rw [hodd]
    exact integral_neg F
  have h3 : (2 : ℝ) • ∫ y in cell, F y = 0 := by
    rw [two_smul]
    calc (∫ y in cell, F y) + ∫ y in cell, F y
        = (∫ y in cell, F y) + -(∫ y in cell, F y) := by rw [← h2, ← h1]
      _ = 0 := add_neg_cancel _
  exact (smul_eq_zero.mp h3).resolve_left (by norm_num)

lemma Gcut_zero_of_not_mem_cell (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {y : ℝ × ℝ} (hy : y ∉ cell) : Gcut ϱ d y = 0 := by
  obtain ⟨r, hr, hsupp⟩ := ϱ.support
  have hpi : (3 : ℝ) < π := pi_gt_three
  have hfar : π < |y.1| ∨ π < |y.2| := by
    by_contra hcon
    push Not at hcon
    exact hy ⟨abs_le.mp hcon.1, abs_le.mp hcon.2⟩
  rw [Gcut_eq_mul, bumpProd]
  rcases hfar with h1 | h2
  · have : r ≤ |y.1 / d| := by
      rw [abs_div, abs_of_pos hd, le_div_iff₀ hd]; nlinarith
    simp [hsupp _ this]
  · have : r ≤ |y.2 / d| := by
      rw [abs_div, abs_of_pos hd, le_div_iff₀ hd]; nlinarith
    simp [hsupp _ this]

lemma integrableOn_Gcut_cell (ϱ : GevreyBump) {d : ℝ} :
    IntegrableOn (Gcut ϱ d) cell := by
  refine Integrable.mono' (Repr.integrableOn_inv_norm_cell.const_mul (2 * π)⁻¹) ?_ ?_
  · have hmeas : Measurable (Gcut ϱ d) := by
      unfold Gcut
      have hϱm : Measurable ϱ.toFun := ϱ.smooth.continuous.measurable
      fun_prop
    exact hmeas.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem Repr.measurableSet_cell] with y _
    rcases eq_or_ne y 0 with rfl | hy0
    · simp [Gcut]
    rw [Real.norm_eq_abs, Gcut_eq_mul, bumpProd, euclidPot, abs_mul, abs_mul,
      abs_of_nonneg (ϱ.range _).1, abs_of_nonneg (ϱ.range _).1,
      abs_of_pos (inv_pos.mpr (by have := elen_pos hy0; positivity))]
    have h1 : ϱ.toFun (y.1 / d) * ϱ.toFun (y.2 / d) ≤ 1 := by
      have := ϱ.range (y.1 / d); have := ϱ.range (y.2 / d); nlinarith
    have h2 : (2 * π * elen y)⁻¹ ≤ (2 * π)⁻¹ * ‖y‖⁻¹ := by
      rw [mul_inv]
      have hinv : (elen y)⁻¹ ≤ ‖y‖⁻¹ := inv_anti₀ (norm_pos_iff.mpr hy0) (norm_le_elen y)
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    calc ϱ.toFun (y.1 / d) * ϱ.toFun (y.2 / d) * (2 * π * elen y)⁻¹
        ≤ 1 * (2 * π * elen y)⁻¹ := mul_le_mul_of_nonneg_right h1 (by have := elen_pos hy0; positivity)
      _ = (2 * π * elen y)⁻¹ := one_mul _
      _ ≤ (2 * π)⁻¹ * ‖y‖⁻¹ := h2

lemma periodic2_continuous_bdd {E : Type*} [NormedAddCommGroup E] {g : ℝ × ℝ → E}
    (hg : Continuous g) (hper : Periodic2 g) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖g z‖ ≤ M := by
  obtain ⟨M, hM⟩ := Repr.isCompact_cell.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun z => ?_⟩
  have heq : g z = g (wrap z.1, wrap z.2) := by
    have h1 : ∀ y, Function.Periodic (fun x => g (x, y)) (2 * π) := fun y x => (hper x y).1
    have h2 : ∀ x, Function.Periodic (fun y => g (x, y)) (2 * π) := fun x y => (hper x y).2
    set k1 : ℤ := round (z.1 / (2 * π))
    set k2 : ℤ := round (z.2 / (2 * π))
    have e1 : z.1 = wrap z.1 + k1 * (2 * π) := by unfold wrap; ring
    have e2 : z.2 = wrap z.2 + k2 * (2 * π) := by unfold wrap; ring
    calc g z = g (wrap z.1 + k1 * (2 * π), z.2) := by rw [← e1]
      _ = g (wrap z.1, z.2) := (h1 z.2).int_mul k1 (wrap z.1)
      _ = g (wrap z.1, wrap z.2 + k2 * (2 * π)) := by rw [← e2]
      _ = g (wrap z.1, wrap z.2) := (h2 (wrap z.1)).int_mul k2 (wrap z.2)
  rw [heq]
  have hmem : (wrap z.1, wrap z.2) ∈ cell :=
    ⟨abs_le.mp (abs_wrap_le_pi z.1), abs_le.mp (abs_wrap_le_pi z.2)⟩
  exact (hM _ hmem).trans (le_max_left _ _)

lemma periodic2_fderiv {f : ℝ × ℝ → ℝ} (hper : Periodic2 f) : Periodic2 (fderiv ℝ f) := by
  intro x y
  constructor
  · have h : (fun w : ℝ × ℝ => f (w + (2 * π, 0))) = f := by
      funext ⟨a, b⟩; simpa using (hper a b).1
    have := congrArg (fun g => fderiv ℝ g (x, y)) h
    simpa [fderiv_comp_add_right] using this
  · have h : (fun w : ℝ × ℝ => f (w + (0, 2 * π))) = f := by
      funext ⟨a, b⟩; simpa using (hper a b).2
    have := congrArg (fun g => fderiv ℝ g (x, y)) h
    simpa [fderiv_comp_add_right] using this

lemma nearPotential_eq_cell (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    nearPotential ϱ d f z = ∫ y in cell, Gcut ϱ d y * f (z - y) := by
  unfold nearPotential
  have hsh := MeasureTheory.integral_sub_left_eq_self (fun y => Gcut ϱ d y * f (z - y)) volume z
  simp_rw [sub_sub_cancel] at hsh
  rw [hsh]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
    rw [Gcut_zero_of_not_mem_cell ϱ hd hd' hy, zero_mul]).symm

lemma hasFDerivAt_nearPotential (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic2 f) (z : ℝ × ℝ) :
    HasFDerivAt (nearPotential ϱ d f)
      (∫ y in cell, Gcut ϱ d y • fderiv ℝ f (z - y)) z := by
  have heq : nearPotential ϱ d f = fun w => ∫ y in cell, Gcut ϱ d y * f (w - y) :=
    funext (nearPotential_eq_cell ϱ hd hd' f)
  rw [heq]
  obtain ⟨M0, hM0, hfbdd⟩ := periodic2_continuous_bdd hf.continuous hper
  obtain ⟨M1, hM1, hf'bdd⟩ := periodic2_continuous_bdd (hf.continuous_fderiv (by simp))
    (periodic2_fderiv hper)
  have hGint := integrableOn_Gcut_cell ϱ (d := d)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F := fun w y => Gcut ϱ d y * f (w - y)) (F' := fun w y => Gcut ϱ d y • fderiv ℝ f (w - y))
    (s := univ) (bound := fun y => M1 * ‖Gcut ϱ d y‖) univ_mem ?_ ?_ ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun w => ?_
    exact hGint.aestronglyMeasurable.mul
      (hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · refine Integrable.mono' (hGint.norm.const_mul M0) ?_ ?_
    · exact hGint.aestronglyMeasurable.mul
        (hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun y => ?_
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hfbdd _) (norm_nonneg _)
  · exact hGint.aestronglyMeasurable.smul
      ((hf.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y w _ => ?_
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hf'bdd _) (norm_nonneg _)
  · exact hGint.norm.const_mul M1
  · refine Filter.Eventually.of_forall fun y w _ => ?_
    have h1 : HasFDerivAt f (fderiv ℝ f (w - y)) (w - y) :=
      (hf.differentiable (by simp) _).hasFDerivAt
    have h2 : HasFDerivAt (fun x => x - y) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) w :=
      (hasFDerivAt_id w).sub_const y
    simpa using (h1.comp w h2).const_mul (Gcut ϱ d y)

lemma fderiv_nearPotential_apply (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic2 f) (z v : ℝ × ℝ) :
    fderiv ℝ (nearPotential ϱ d f) z v =
      ∫ y in cell, Gcut ϱ d y * fderiv ℝ f (z - y) v := by
  rw [(hasFDerivAt_nearPotential ϱ hd hd' hf hper z).fderiv]
  obtain ⟨M1, hM1, hf'bdd⟩ := periodic2_continuous_bdd (hf.continuous_fderiv (by simp))
    (periodic2_fderiv hper)
  have hGint := integrableOn_Gcut_cell ϱ (d := d)
  have hint : IntegrableOn (fun y => Gcut ϱ d y • fderiv ℝ f (z - y)) cell := by
    refine Integrable.mono' (hGint.norm.const_mul M1) ?_ ?_
    · exact hGint.aestronglyMeasurable.smul
        ((hf.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun y => ?_
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hf'bdd _) (norm_nonneg _)
  let ev : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  exact (ev.integral_comp_comm hint).symm

lemma integrableOn_diff_fderiv_Gcut (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic2 f) (z v : ℝ × ℝ) :
    IntegrableOn (fun y => (f (z - y) - f z) * fderiv ℝ (Gcut ϱ d) y v) cell := by
  obtain ⟨M1, hM1, hf'bdd⟩ := periodic2_continuous_bdd (hf.continuous_fderiv (by simp))
    (periodic2_fderiv hper)
  obtain ⟨Cϱ, hϱ⟩ := ϱ.gevrey
  set B1 := Cϱ ^ 2 with hB1
  have hderiv_bdd : ∀ t : ℝ, |deriv ϱ.toFun t| ≤ |B1| := by
    intro t
    have h := hϱ 1 t
    simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_pow, mul_one] at h
    exact h.trans (le_abs_self _)
  have hlip : ∀ y : ℝ × ℝ, |f (z - y) - f z| ≤ M1 * ‖y‖ := by
    intro y
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ) (f := f) (C := M1)
      (fun w _ => (hf.differentiable (by simp) w).hasFDerivAt.differentiableAt)
      (fun w _ => hf'bdd w) convex_univ (mem_univ z) (mem_univ (z - y))
    rw [Real.norm_eq_abs, sub_sub_cancel_left, norm_neg] at h
    exact h
  set K : ℝ := 1 + π * |B1| / d with hK
  refine Integrable.mono' (Repr.integrableOn_inv_norm_cell.const_mul (M1 * ‖v‖ * (2 * K))) ?_ ?_
  · have hmeas : AEStronglyMeasurable (fun y => fderiv ℝ (Gcut ϱ d) y v) (volume.restrict cell) := by
      have hae : ∀ᵐ y ∂(volume.restrict cell), y ≠ 0 :=
        ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0))
      have hcont : ContinuousOn (fun y => bumpProd ϱ d y *
          ((-y.1 / (2 * π * elen y ^ 3)) * v.1 + (-y.2 / (2 * π * elen y ^ 3)) * v.2) +
          euclidPot y * (((deriv ϱ.toFun (y.1 / d) / d) * ϱ.toFun (y.2 / d)) * v.1 +
            (ϱ.toFun (y.1 / d) * (deriv ϱ.toFun (y.2 / d) / d)) * v.2)) ({0}ᶜ) := by
        intro y hy
        have h1 : ContinuousAt (bumpProd ϱ d) y :=
          (ϱ.smooth.continuous.comp (continuous_fst.div_const d)).mul
            (ϱ.smooth.continuous.comp (continuous_snd.div_const d)) |>.continuousAt
        have h2 : ContinuousAt (fun w : ℝ × ℝ => (-w.1 / (2 * π * elen w ^ 3)) * v.1 +
            (-w.2 / (2 * π * elen w ^ 3)) * v.2) y := by
          have he : ContinuousAt elen y := (elen_pos hy |> fun _ => by unfold elen; fun_prop)
          have hne : 2 * π * elen y ^ 3 ≠ 0 := by have := elen_pos hy; positivity
          exact (((continuousAt_fst.neg.div (continuousAt_const.mul (he.pow 3)) hne).mul
            continuousAt_const).add
            ((continuousAt_snd.neg.div (continuousAt_const.mul (he.pow 3)) hne).mul
            continuousAt_const))
        have h3 : ContinuousAt euclidPot y := (euclidPot_contDiffAt hy).continuousAt
        have h4 : ContinuousAt (fun w : ℝ × ℝ => ((deriv ϱ.toFun (w.1 / d) / d) * ϱ.toFun (w.2 / d)) * v.1 +
            (ϱ.toFun (w.1 / d) * (deriv ϱ.toFun (w.2 / d) / d)) * v.2) y := by
          have hdcont : Continuous (deriv ϱ.toFun) := (contDiff_infty_iff_deriv.mp ϱ.smooth).2.continuous
          have hc1 : Continuous (fun w : ℝ × ℝ => ϱ.toFun (w.1 / d)) :=
            ϱ.smooth.continuous.comp (continuous_fst.div_const d)
          have hc2 : Continuous (fun w : ℝ × ℝ => ϱ.toFun (w.2 / d)) :=
            ϱ.smooth.continuous.comp (continuous_snd.div_const d)
          have hd1 : Continuous (fun w : ℝ × ℝ => deriv ϱ.toFun (w.1 / d) / d) :=
            (hdcont.comp (continuous_fst.div_const d)).div_const d
          have hd2 : Continuous (fun w : ℝ × ℝ => deriv ϱ.toFun (w.2 / d) / d) :=
            (hdcont.comp (continuous_snd.div_const d)).div_const d
          exact (((hd1.mul hc2).mul continuous_const).add ((hc1.mul hd2).mul continuous_const)).continuousAt
        exact ((h1.mul h2).add (h3.mul h4)).continuousWithinAt
      have hmeas_rhs : AEStronglyMeasurable (fun y => bumpProd ϱ d y *
          ((-y.1 / (2 * π * elen y ^ 3)) * v.1 + (-y.2 / (2 * π * elen y ^ 3)) * v.2) +
          euclidPot y * (((deriv ϱ.toFun (y.1 / d) / d) * ϱ.toFun (y.2 / d)) * v.1 +
            (ϱ.toFun (y.1 / d) * (deriv ϱ.toFun (y.2 / d) / d)) * v.2)) (volume.restrict cell) := by
        refine (hcont.aestronglyMeasurable (μ := volume) isOpen_compl_singleton.measurableSet).mono_measure ?_
        have hzero : volume ({0} : Set (ℝ × ℝ)) = 0 := measure_singleton 0
        refine Measure.le_iff.mpr fun s hs => ?_
        rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
        calc volume (s ∩ cell) ≤ volume (s ∩ {0}ᶜ) + volume ({0} : Set (ℝ × ℝ)) := by
              have hsub : s ∩ cell ⊆ (s ∩ {0}ᶜ) ∪ {0} := by
                intro x hx; by_cases hx0 : x = 0 <;> simp_all
              exact (measure_mono hsub).trans (measure_union_le _ _)
          _ = volume (s ∩ {0}ᶜ) := by rw [hzero, add_zero]
      refine hmeas_rhs.congr ?_
      filter_upwards [hae] with y hy
      have hG : Gcut ϱ d = bumpProd ϱ d * euclidPot := funext (Gcut_eq_mul ϱ d)
      have hfd := (hasFDerivAt_bumpProd ϱ (d := d) y).mul (hasFDerivAt_euclidPot hy)
      rw [hG, hfd.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul]
    exact ((hf.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const).aestronglyMeasurable.mul hmeas
  · have hae : ∀ᵐ y ∂(volume.restrict cell), y ∈ cell ∧ y ≠ 0 :=
      (ae_restrict_mem Repr.measurableSet_cell).and
        (ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0)))
    filter_upwards [hae] with y ⟨hyc, hy0⟩
    have hyn_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hyn_pi : ‖y‖ ≤ π := norm_le_pi_of_mem_cell hyc
    have he_ge : ‖y‖ ≤ elen y := norm_le_elen y
    have he_pos : 0 < elen y := elen_pos hy0
    have hG : Gcut ϱ d = bumpProd ϱ d * euclidPot := funext (Gcut_eq_mul ϱ d)
    have hfd := (hasFDerivAt_bumpProd ϱ (d := d) y).mul (hasFDerivAt_euclidPot hy0)
    have hbd_fd : |fderiv ℝ (Gcut ϱ d) y v| ≤ ‖v‖ * (2 * K) / ‖y‖ ^ 2 := by
      rw [hG, hfd.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul]
      have hbp1 : |bumpProd ϱ d y| ≤ 1 := by
        rw [bumpProd, abs_mul, abs_of_nonneg (ϱ.range _).1, abs_of_nonneg (ϱ.range _).1]
        have := ϱ.range (y.1 / d); have := ϱ.range (y.2 / d); nlinarith
      have hK1 : |-y.1 / (2 * π * elen y ^ 3)| ≤ 1 / elen y ^ 2 := by
        have := norm_euclidKernel_le y
        rw [euclidKernel, Prod.norm_def] at this
        exact (le_max_right _ _).trans this
      have hK2 : |-y.2 / (2 * π * elen y ^ 3)| ≤ 1 / elen y ^ 2 := by
        have := norm_euclidKernel_le y
        rw [euclidKernel, Prod.norm_def] at this
        rw [neg_div, abs_neg]
        exact (le_max_left _ _).trans this
      have hP : |euclidPot y| ≤ 1 / elen y := by
        rw [euclidPot, abs_of_pos (by positivity), one_div, inv_le_inv₀ (by positivity) he_pos]
        nlinarith [pi_gt_three]
      have hgb1 : |(deriv ϱ.toFun (y.1 / d) / d) * ϱ.toFun (y.2 / d)| ≤ |B1| / d := by
        rw [abs_mul, abs_div, abs_of_pos hd, abs_of_nonneg (ϱ.range _).1]
        have h0 := (ϱ.range (y.2 / d)).1
        have h1 := (ϱ.range (y.2 / d)).2
        have h2 := hderiv_bdd (y.1 / d)
        calc |deriv ϱ.toFun (y.1 / d)| / d * ϱ.toFun (y.2 / d)
            ≤ |B1| / d * 1 := by gcongr
          _ = |B1| / d := mul_one _
      have hgb2 : |ϱ.toFun (y.1 / d) * (deriv ϱ.toFun (y.2 / d) / d)| ≤ |B1| / d := by
        rw [abs_mul, abs_div, abs_of_pos hd, abs_of_nonneg (ϱ.range _).1]
        have h0 := (ϱ.range (y.1 / d)).1
        have h1 := (ϱ.range (y.1 / d)).2
        have h2 := hderiv_bdd (y.2 / d)
        calc ϱ.toFun (y.1 / d) * (|deriv ϱ.toFun (y.2 / d)| / d)
            ≤ 1 * (|B1| / d) := by gcongr
          _ = |B1| / d := one_mul _
      have hv1 : |v.1| ≤ ‖v‖ := norm_fst_le v
      have hv2 : |v.2| ≤ ‖v‖ := norm_snd_le v
      have h1e : 1 / elen y ^ 2 ≤ 1 / ‖y‖ ^ 2 := by gcongr
      have h1e' : 1 / elen y ≤ π / ‖y‖ ^ 2 := by
        rw [div_le_div_iff₀ he_pos (sq_pos_of_pos hyn_pos)]
        nlinarith
      calc |bumpProd ϱ d y * (-y.1 / (2 * π * elen y ^ 3) * v.1 + -y.2 / (2 * π * elen y ^ 3) * v.2) +
            euclidPot y * (deriv ϱ.toFun (y.1 / d) / d * ϱ.toFun (y.2 / d) * v.1 +
              ϱ.toFun (y.1 / d) * (deriv ϱ.toFun (y.2 / d) / d) * v.2)|
          ≤ |bumpProd ϱ d y| * (|-y.1 / (2 * π * elen y ^ 3)| * |v.1| + |-y.2 / (2 * π * elen y ^ 3)| * |v.2|) +
            |euclidPot y| * (|(deriv ϱ.toFun (y.1 / d) / d) * ϱ.toFun (y.2 / d)| * |v.1| +
              |ϱ.toFun (y.1 / d) * (deriv ϱ.toFun (y.2 / d) / d)| * |v.2|) := by
              refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [abs_mul]; gcongr
                refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
              · rw [abs_mul]; gcongr
                refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
        _ ≤ 1 * ((1 / ‖y‖ ^ 2) * ‖v‖ + (1 / ‖y‖ ^ 2) * ‖v‖) +
            (π / ‖y‖ ^ 2) * ((|B1| / d) * ‖v‖ + (|B1| / d) * ‖v‖) := by
              gcongr <;> linarith
        _ = ‖v‖ * (2 * K) / ‖y‖ ^ 2 := by rw [hK]; ring
    rw [Real.norm_eq_abs, abs_mul]
    calc |f (z - y) - f z| * |fderiv ℝ (Gcut ϱ d) y v|
        ≤ (M1 * ‖y‖) * (‖v‖ * (2 * K) / ‖y‖ ^ 2) := by
          gcongr; exact hlip y
      _ = M1 * ‖v‖ * (2 * K) * ‖y‖⁻¹ := by field_simp

lemma fderiv_nearPotential_ibp_fst (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic2 f) (z : ℝ × ℝ) :
    ∫ y in cell, Gcut ϱ d y * fderiv ℝ f (z - y) (1, 0) =
      ∫ y in cell, (f (z - y) - f z) * fderiv ℝ (Gcut ϱ d) y (1, 0) := by
  obtain ⟨M1, hM1, hf'bdd⟩ := periodic2_continuous_bdd (hf.continuous_fderiv (by simp))
    (periodic2_fderiv hper)
  have hGint := integrableOn_Gcut_cell ϱ (d := d)
  have hI1 : IntegrableOn (fun y => Gcut ϱ d y * fderiv ℝ f (z - y) (1, 0)) cell := by
    refine Integrable.mono' (hGint.norm.const_mul (M1 * ‖((1 : ℝ), (0 : ℝ))‖)) ?_ ?_
    · exact hGint.aestronglyMeasurable.mul
        ((((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp
          ((hf.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)))).aestronglyMeasurable)
    · refine Filter.Eventually.of_forall fun y => ?_
      rw [norm_mul]
      have h1 : ‖fderiv ℝ f (z - y) (1, 0)‖ ≤ M1 * ‖((1 : ℝ), (0 : ℝ))‖ :=
        ((fderiv ℝ f (z - y)).le_opNorm _).trans (by gcongr; exact hf'bdd _)
      calc ‖Gcut ϱ d y‖ * ‖fderiv ℝ f (z - y) (1, 0)‖
          ≤ ‖Gcut ϱ d y‖ * (M1 * ‖((1 : ℝ), (0 : ℝ))‖) := by gcongr
        _ = M1 * ‖((1 : ℝ), (0 : ℝ))‖ * ‖Gcut ϱ d y‖ := by ring
  have hI2 := integrableOn_diff_fderiv_Gcut ϱ hd hf hper z (1, 0)
  have hswap1 : ∫ y in cell, Gcut ϱ d y * fderiv ℝ f (z - y) (1, 0) =
      ∫ y2 in Icc (-π) π, ∫ y1 in Icc (-π) π, Gcut ϱ d (y1, y2) * fderiv ℝ f (z - (y1, y2)) (1, 0) := by
    rw [cell, Measure.volume_eq_prod] at hI1 ⊢
    simp only [← Measure.prod_restrict, IntegrableOn] at hI1 ⊢
    exact integral_prod_symm _ hI1
  have hswap2 : ∫ y in cell, (f (z - y) - f z) * fderiv ℝ (Gcut ϱ d) y (1, 0) =
      ∫ y2 in Icc (-π) π, ∫ y1 in Icc (-π) π, (f (z - (y1, y2)) - f z) * fderiv ℝ (Gcut ϱ d) (y1, y2) (1, 0) := by
    rw [cell, Measure.volume_eq_prod] at hI2 ⊢
    simp only [← Measure.prod_restrict, IntegrableOn] at hI2 ⊢
    exact integral_prod_symm _ hI2
  rw [hswap1, hswap2]
  refine setIntegral_congr_ae measurableSet_Icc ?_
  have hae : ∀ᵐ y2 : ℝ ∂volume, y2 ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0)
  filter_upwards [hae] with y2 hy2 _
  have hle : (-π : ℝ) ≤ π := by linarith [pi_pos]
  rw [← MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc,
    ← MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_of_le hle]
  have hu : ∀ x ∈ uIcc (-π) π,
      HasDerivAt (fun t => Gcut ϱ d (t, y2)) (fderiv ℝ (Gcut ϱ d) (x, y2) (1, 0)) x := by
    intro x _
    have hne : (x, y2) ≠ (0 : ℝ × ℝ) := fun h => hy2 (congrArg Prod.snd h)
    have hG : Gcut ϱ d = fun w => bumpProd ϱ d w * euclidPot w := funext (Gcut_eq_mul ϱ d)
    have hdiff : DifferentiableAt ℝ (Gcut ϱ d) (x, y2) := by
      rw [hG]
      exact ((hasFDerivAt_bumpProd ϱ (d := d) (x, y2)).mul (hasFDerivAt_euclidPot hne)).differentiableAt
    have hline : HasDerivAt (fun t : ℝ => (t, y2)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y2)
    exact hdiff.hasFDerivAt.comp_hasDerivAt x hline
  have hv : ∀ x ∈ uIcc (-π) π,
      HasDerivAt (fun t => f (z - (t, y2)) - f z) (-fderiv ℝ f (z - (x, y2)) (1, 0)) x := by
    intro x _
    have hline : HasDerivAt (fun t : ℝ => z - (t, y2)) (-((1 : ℝ), (0 : ℝ))) x := by
      have h1 : HasDerivAt (fun t : ℝ => z.1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub z.1
      have h2 : HasDerivAt (fun _ : ℝ => z.2 - y2) 0 x := hasDerivAt_const x _
      have h3 := h1.prodMk h2
      have heq : (fun t : ℝ => z - (t, y2)) = fun t : ℝ => (z.1 - t, z.2 - y2) := by
        funext t; ext <;> rfl
      rw [heq]
      simpa using h3
    have hc := ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x hline).sub_const (f z)
    rw [map_neg] at hc
    exact hc
  have hu'_cont : ContinuousOn (fun x => fderiv ℝ (Gcut ϱ d) (x, y2) (1, 0)) (uIcc (-π) π) := by
    have hne : ∀ x : ℝ, (x, y2) ≠ (0 : ℝ × ℝ) := fun x h => hy2 (congrArg Prod.snd h)
    have hG : Gcut ϱ d = bumpProd ϱ d * euclidPot := funext (Gcut_eq_mul ϱ d)
    have hsm : ContDiff ℝ ∞ (fun t : ℝ => Gcut ϱ d (t, y2)) := by
      rw [contDiff_iff_contDiffAt]
      intro x
      have hbp : ContDiff ℝ ∞ (bumpProd ϱ d) :=
        (ϱ.smooth.comp (contDiff_fst.div_const d)).mul (ϱ.smooth.comp (contDiff_snd.div_const d))
      have hGa : ContDiffAt ℝ ∞ (Gcut ϱ d) (x, y2) := by
        rw [hG]
        exact hbp.contDiffAt.mul (euclidPot_contDiffAt (hne x))
      have hline : ContDiffAt ℝ ∞ (fun t : ℝ => (t, y2)) x := contDiffAt_id.prodMk contDiffAt_const
      exact ContDiffAt.comp (g := Gcut ϱ d) (f := fun t : ℝ => (t, y2)) x hGa hline
    have heq : (fun x => fderiv ℝ (Gcut ϱ d) (x, y2) (1, 0)) =
        deriv (fun t => Gcut ϱ d (t, y2)) := by
      funext x
      have hline : HasDerivAt (fun t : ℝ => (t, y2)) (1, 0) x :=
        (hasDerivAt_id x).prodMk (hasDerivAt_const x y2)
      have hdiff : DifferentiableAt ℝ (Gcut ϱ d) (x, y2) := by
        rw [hG]
        exact ((hasFDerivAt_bumpProd ϱ (d := d) (x, y2)).mul (hasFDerivAt_euclidPot (hne x))).differentiableAt
      exact (hdiff.hasFDerivAt.comp_hasDerivAt x hline).deriv.symm
    rw [heq]
    exact (contDiff_infty_iff_deriv.mp hsm).2.continuous.continuousOn
  have hv'_cont : ContinuousOn (fun x => -fderiv ℝ f (z - (x, y2)) (1, 0)) (uIcc (-π) π) := by
    have : Continuous (fun x : ℝ => -fderiv ℝ f (z - (x, y2)) (1, 0)) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp
        ((hf.continuous_fderiv (by simp)).comp
          (continuous_const.sub (continuous_id.prodMk continuous_const)))).neg
    exact this.continuousOn
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hu'_cont.intervalIntegrable) (hv'_cont.intervalIntegrable)
  have hbdy_pos : Gcut ϱ d (π, y2) = 0 := by
    obtain ⟨r, hr, hsupp⟩ := ϱ.support
    rw [Gcut_eq_mul, bumpProd]
    have : r ≤ |π / d| := by
      rw [abs_of_pos (div_pos pi_pos hd), le_div_iff₀ hd]; nlinarith [pi_gt_three]
    simp [hsupp _ this]
  have hbdy_neg : Gcut ϱ d (-π, y2) = 0 := by
    obtain ⟨r, hr, hsupp⟩ := ϱ.support
    rw [Gcut_eq_mul, bumpProd]
    have : r ≤ |-π / d| := by
      rw [neg_div, abs_neg, abs_of_pos (div_pos pi_pos hd), le_div_iff₀ hd]; nlinarith [pi_gt_three]
    simp [hsupp _ this]
  rw [hbdy_pos, hbdy_neg] at hibp
  simp only [zero_mul, sub_zero, zero_sub, mul_neg, intervalIntegral.integral_neg] at hibp
  have hibp' : ∫ x in (-π)..π, Gcut ϱ d (x, y2) * fderiv ℝ f (z - (x, y2)) (1, 0) =
      ∫ x in (-π)..π, fderiv ℝ (Gcut ϱ d) (x, y2) (1, 0) * (f (z - (x, y2)) - f z) :=
    neg_inj.mp hibp
  rw [hibp']
  refine intervalIntegral.integral_congr fun x _ => mul_comm _ _

lemma fderiv_nearPotential_ibp_snd (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic2 f) (z : ℝ × ℝ) :
    ∫ y in cell, Gcut ϱ d y * fderiv ℝ f (z - y) (0, 1) =
      ∫ y in cell, (f (z - y) - f z) * fderiv ℝ (Gcut ϱ d) y (0, 1) := by
  obtain ⟨M1, hM1, hf'bdd⟩ := periodic2_continuous_bdd (hf.continuous_fderiv (by simp))
    (periodic2_fderiv hper)
  have hGint := integrableOn_Gcut_cell ϱ (d := d)
  have hI1 : IntegrableOn (fun y => Gcut ϱ d y * fderiv ℝ f (z - y) (0, 1)) cell := by
    refine Integrable.mono' (hGint.norm.const_mul (M1 * ‖((0 : ℝ), (1 : ℝ))‖)) ?_ ?_
    · exact hGint.aestronglyMeasurable.mul
        ((((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp
          ((hf.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)))).aestronglyMeasurable)
    · refine Filter.Eventually.of_forall fun y => ?_
      rw [norm_mul]
      have h1 : ‖fderiv ℝ f (z - y) (0, 1)‖ ≤ M1 * ‖((0 : ℝ), (1 : ℝ))‖ :=
        ((fderiv ℝ f (z - y)).le_opNorm _).trans (by gcongr; exact hf'bdd _)
      calc ‖Gcut ϱ d y‖ * ‖fderiv ℝ f (z - y) (0, 1)‖
          ≤ ‖Gcut ϱ d y‖ * (M1 * ‖((0 : ℝ), (1 : ℝ))‖) := by gcongr
        _ = M1 * ‖((0 : ℝ), (1 : ℝ))‖ * ‖Gcut ϱ d y‖ := by ring
  have hI2 := integrableOn_diff_fderiv_Gcut ϱ hd hf hper z (0, 1)
  rw [cell, Measure.volume_eq_prod, setIntegral_prod _ hI1, setIntegral_prod _ hI2]
  refine setIntegral_congr_ae measurableSet_Icc ?_
  have hae : ∀ᵐ y1 : ℝ ∂volume, y1 ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0)
  filter_upwards [hae] with y1 hy1 _
  have hle : (-π : ℝ) ≤ π := by linarith [pi_pos]
  rw [← MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc,
    ← MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_of_le hle]
  have hu : ∀ y ∈ uIcc (-π) π,
      HasDerivAt (fun t => Gcut ϱ d (y1, t)) (fderiv ℝ (Gcut ϱ d) (y1, y) (0, 1)) y := by
    intro y _
    have hne : (y1, y) ≠ (0 : ℝ × ℝ) := fun h => hy1 (congrArg Prod.fst h)
    have hG : Gcut ϱ d = fun w => bumpProd ϱ d w * euclidPot w := funext (Gcut_eq_mul ϱ d)
    have hdiff : DifferentiableAt ℝ (Gcut ϱ d) (y1, y) := by
      rw [hG]
      exact ((hasFDerivAt_bumpProd ϱ (d := d) (y1, y)).mul (hasFDerivAt_euclidPot hne)).differentiableAt
    have hline : HasDerivAt (fun t : ℝ => (y1, t)) (0, 1) y :=
      (hasDerivAt_const y y1).prodMk (hasDerivAt_id y)
    exact hdiff.hasFDerivAt.comp_hasDerivAt y hline
  have hv : ∀ y ∈ uIcc (-π) π,
      HasDerivAt (fun t => f (z - (y1, t)) - f z) (-fderiv ℝ f (z - (y1, y)) (0, 1)) y := by
    intro y _
    have hline : HasDerivAt (fun t : ℝ => z - (y1, t)) (-((0 : ℝ), (1 : ℝ))) y := by
      have h1 : HasDerivAt (fun _ : ℝ => z.1 - y1) 0 y := hasDerivAt_const y _
      have h2 : HasDerivAt (fun t : ℝ => z.2 - t) (-1) y := by
        simpa using (hasDerivAt_id y).const_sub z.2
      have h3 := h1.prodMk h2
      have heq : (fun t : ℝ => z - (y1, t)) = fun t : ℝ => (z.1 - y1, z.2 - t) := by
        funext t; ext <;> rfl
      rw [heq]
      simpa using h3
    have hc := ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y hline).sub_const (f z)
    rw [map_neg] at hc
    exact hc
  have hu'_cont : ContinuousOn (fun y => fderiv ℝ (Gcut ϱ d) (y1, y) (0, 1)) (uIcc (-π) π) := by
    have hne : ∀ y : ℝ, (y1, y) ≠ (0 : ℝ × ℝ) := fun y h => hy1 (congrArg Prod.fst h)
    have hG : Gcut ϱ d = bumpProd ϱ d * euclidPot := funext (Gcut_eq_mul ϱ d)
    have hsm : ContDiff ℝ ∞ (fun t : ℝ => Gcut ϱ d (y1, t)) := by
      rw [contDiff_iff_contDiffAt]
      intro y
      have hbp : ContDiff ℝ ∞ (bumpProd ϱ d) :=
        (ϱ.smooth.comp (contDiff_fst.div_const d)).mul (ϱ.smooth.comp (contDiff_snd.div_const d))
      have hGa : ContDiffAt ℝ ∞ (Gcut ϱ d) (y1, y) := by
        rw [hG]
        exact hbp.contDiffAt.mul (euclidPot_contDiffAt (hne y))
      have hline : ContDiffAt ℝ ∞ (fun t : ℝ => (y1, t)) y := contDiffAt_const.prodMk contDiffAt_id
      exact ContDiffAt.comp (g := Gcut ϱ d) (f := fun t : ℝ => (y1, t)) y hGa hline
    have heq : (fun y => fderiv ℝ (Gcut ϱ d) (y1, y) (0, 1)) =
        deriv (fun t => Gcut ϱ d (y1, t)) := by
      funext y
      have hline : HasDerivAt (fun t : ℝ => (y1, t)) (0, 1) y :=
        (hasDerivAt_const y y1).prodMk (hasDerivAt_id y)
      have hdiff : DifferentiableAt ℝ (Gcut ϱ d) (y1, y) := by
        rw [hG]
        exact ((hasFDerivAt_bumpProd ϱ (d := d) (y1, y)).mul (hasFDerivAt_euclidPot (hne y))).differentiableAt
      exact (hdiff.hasFDerivAt.comp_hasDerivAt y hline).deriv.symm
    rw [heq]
    exact (contDiff_infty_iff_deriv.mp hsm).2.continuous.continuousOn
  have hv'_cont : ContinuousOn (fun y => -fderiv ℝ f (z - (y1, y)) (0, 1)) (uIcc (-π) π) := by
    have : Continuous (fun y : ℝ => -fderiv ℝ f (z - (y1, y)) (0, 1)) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp
        ((hf.continuous_fderiv (by simp)).comp
          (continuous_const.sub (continuous_const.prodMk continuous_id)))).neg
    exact this.continuousOn
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hu'_cont.intervalIntegrable) (hv'_cont.intervalIntegrable)
  have hbdy_pos : Gcut ϱ d (y1, π) = 0 := by
    obtain ⟨r, hr, hsupp⟩ := ϱ.support
    rw [Gcut_eq_mul, bumpProd]
    have : r ≤ |π / d| := by
      rw [abs_of_pos (div_pos pi_pos hd), le_div_iff₀ hd]; nlinarith [pi_gt_three]
    simp [hsupp _ this]
  have hbdy_neg : Gcut ϱ d (y1, -π) = 0 := by
    obtain ⟨r, hr, hsupp⟩ := ϱ.support
    rw [Gcut_eq_mul, bumpProd]
    have : r ≤ |-π / d| := by
      rw [neg_div, abs_neg, abs_of_pos (div_pos pi_pos hd), le_div_iff₀ hd]; nlinarith [pi_gt_three]
    simp [hsupp _ this]
  rw [hbdy_pos, hbdy_neg] at hibp
  simp only [zero_mul, sub_zero, zero_sub, mul_neg, intervalIntegral.integral_neg] at hibp
  have hibp' : ∫ y in (-π)..π, Gcut ϱ d (y1, y) * fderiv ℝ f (z - (y1, y)) (0, 1) =
      ∫ y in (-π)..π, fderiv ℝ (Gcut ϱ d) (y1, y) (0, 1) * (f (z - (y1, y)) - f z) :=
    neg_inj.mp hibp
  rw [hibp']
  refine intervalIntegral.integral_congr fun y _ => mul_comm _ _

lemma Kd_repr_cell (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic2 f) (z : ℝ × ℝ) :
    IntegrableOn (fun y => (f (z - y) - f z) • nearKernel ϱ d y) cell ∧
      Kd ϱ d f z = ∫ y in cell, (f (z - y) - f z) • nearKernel ϱ d y := by
  have h1 := integrableOn_diff_fderiv_Gcut ϱ hd hf hper z (0, 1)
  have h2 := integrableOn_diff_fderiv_Gcut ϱ hd hf hper z (1, 0)
  have hint : IntegrableOn (fun y => (f (z - y) - f z) • nearKernel ϱ d y) cell := by
    have heq : (fun y => (f (z - y) - f z) • nearKernel ϱ d y) =
        fun y => (-((f (z - y) - f z) * fderiv ℝ (Gcut ϱ d) y (0, 1)),
          (f (z - y) - f z) * fderiv ℝ (Gcut ϱ d) y (1, 0)) := by
      funext y; simp [nearKernel, mul_neg]
    rw [heq]
    exact h1.neg.prodMk h2
  refine ⟨hint, ?_⟩
  unfold Kd
  rw [fderiv_nearPotential_apply ϱ hd hd' hf hper z (0, 1),
    fderiv_nearPotential_apply ϱ hd hd' hf hper z (1, 0),
    fderiv_nearPotential_ibp_snd ϱ hd hd' hf hper z,
    fderiv_nearPotential_ibp_fst ϱ hd hd' hf hper z]
  refine Prod.ext ?_ ?_
  · rw [fst_integral hint]
    simp only [Prod.smul_fst, nearKernel, smul_eq_mul, mul_neg, integral_neg]
  · rw [snd_integral hint]
    simp only [Prod.smul_snd, nearKernel, smul_eq_mul]

end FarKernelAux

/-- **The far field is a convolution with `k - k_d`** (`sqg.tex` lines 238–245).
For a smooth periodic scalar `f` with velocity `u` and `d < 1/4`,
`(𝒰 - K_d) f (z) = ∫ f(z - y) (k - k_d)(y) dy` over a period square, an absolutely convergent
integral with a bounded kernel. (The mean value of `k - k_d` vanishes by oddness, so no
subtraction of `f(z)` is needed.) Uses `velKernel_repr`. -/
theorem far_repr (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4) {f : ℝ × ℝ → ℝ}
    {u : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic2 f) (hu : IsSQGVelocity f u)
    (z : ℝ × ℝ) :
    u z - Kd ϱ d f z = ∫ y in cell, f (z - y) • farKernel ϱ d y := by
  obtain ⟨hIv_c, huv_c⟩ := Repr.velKernel_repr_centered hf hper hu z
  have hcell_neg : Neg.neg ⁻¹' cell = cell := by
    ext ⟨x, y⟩
    simp only [mem_preimage, cell, mem_prod, mem_Icc, Prod.fst_neg, Prod.snd_neg]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hmp := Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))
  have hIv : IntegrableOn (fun y => (f (z - y) - f z) • velKernel y) cell := by
    have h1 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
      (f := fun y => (f (z + y) - f z) • velKernel (-y)) (s := cell)).mpr hIv_c
    rw [hcell_neg] at h1
    exact h1.congr_fun (fun y _ => by simp [sub_eq_add_neg]) Repr.measurableSet_cell
  have huv : u z = ∫ y in cell, (f (z - y) - f z) • velKernel y := by
    rw [huv_c]
    have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
      (fun y => (f (z + y) - f z) • velKernel (-y)) cell
    rw [hcell_neg] at h1
    simpa [sub_eq_add_neg] using h1.symm
  obtain ⟨hIk, hKd⟩ := Kd_repr_cell ϱ hd hd' hf hper z
  rw [huv, hKd, ← integral_sub hIv hIk]
  have hsub : (fun y => (f (z - y) - f z) • velKernel y - (f (z - y) - f z) • nearKernel ϱ d y) =
      fun y => f (z - y) • farKernel ϱ d y - f z • farKernel ϱ d y := by
    funext y
    rw [← smul_sub, ← farKernel, sub_smul]
  rw [hsub]
  obtain ⟨_, hfk_bd⟩ := farKernel_bound ϱ
  have hfk_sm : ContinuousOn (farKernel ϱ d) cell := by
    refine ((hfk_bd d hd hd').1.continuousOn).mono ?_
    intro y hy
    exact ⟨⟨by linarith [hy.1.1, pi_pos], by linarith [hy.1.2, pi_pos]⟩,
      ⟨by linarith [hy.2.1, pi_pos], by linarith [hy.2.2, pi_pos]⟩⟩
  have hfk_int : IntegrableOn (farKernel ϱ d) cell :=
    hfk_sm.integrableOn_compact Repr.isCompact_cell
  have h1 : IntegrableOn (fun y => f (z - y) • farKernel ϱ d y) cell :=
    ((hf.continuous.comp (continuous_const.sub continuous_id)).continuousOn.smul
      hfk_sm).integrableOn_compact Repr.isCompact_cell
  have h2 : IntegrableOn (fun y => f z • farKernel ϱ d y) cell := hfk_int.smul (f z)
  rw [integral_sub h1 h2, integral_smul, integral_cell_odd (farKernel_odd ϱ hd), smul_zero, sub_zero]

/-- **Category B2a: (e:riesz), first inequality** (`sqg.tex` lines 247–252).
`‖K_d f‖₂ ≤ C ‖f‖₂` in the plane, with a constant independent of `d`. Stated for `C¹` functions
with compact support, for which `Kd ϱ d f` is defined pointwise; the proofs of Lemma 4.3 and of
Section 5.4 apply it to truncations and use density. Wired to `SQG.CZ_Kd_L2_bound` in
`Sqg/ExternalResults.lean`. -/
theorem Kd_L2_bound (ϱ : GevreyBump) :
    ∃ C : ℝ, ∀ d : ℝ, 0 < d → ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      Integrable (fun z => ‖Kd ϱ d f z‖ ^ 2) ∧
      ∫ z, ‖Kd ϱ d f z‖ ^ 2 ≤ C * ∫ z, f z ^ 2 :=
  CZ_Kd_L2_bound ϱ

/-- **Category B2b: (e:riesz), second inequality** (`sqg.tex` lines 247–252).
`‖𝒰 f‖_p ≤ C p ‖f‖_p` on the torus for `3 ≤ p < ∞` (the Riesz transform bound).
Wired to `SQG.CZ_velocity_Lp_bound` in `Sqg/ExternalResults.lean`. -/
theorem velocity_Lp_bound :
    ∃ C : ℝ, ∀ p : ℝ, 3 ≤ p → ∀ (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ × ℝ), ContDiff ℝ ∞ f →
      Periodic2 f → IsSQGVelocity f u →
      ∫ z in cell, ‖u z‖ ^ p ≤ (C * p) ^ p * ∫ z in cell, |f z| ^ p :=
  CZ_velocity_Lp_bound

end SQG
