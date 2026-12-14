/-
Helper lemmas for `Sqg/Strip/Graphs.lean` (`Vgraph_cut`, `fullVel_flat`, `variation_cut`):
* integrability of the cut-off potential kernel `Gcut ϱ d`;
* differentiation under the integral sign for `nearPotential ϱ d f`, `Kd ϱ d f`, and parametric
  integrals against `Gcut ϱ d`;
* 1D logarithmic limit `∫ ϱ(u/d) (1/√(u² + v²) - 1/√(u² + 1)) du → -2 log|v|` with uniform
  logarithmic bound for Dominated Convergence.
-/
import Sqg.Skeleton.Strip
import Sqg.Strip.Graphs.ClampInv

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.NearPot

/-! ### Integrability of `Gcut` -/

lemma Gcut_nonneg (ϱ : GevreyBump) (d : ℝ) (z : ℝ × ℝ) : 0 ≤ Gcut ϱ d z := by
  unfold Gcut
  have h1 := (ϱ.range (z.1 / d)).1
  have h2 := (ϱ.range (z.2 / d)).1
  positivity

lemma Gcut_eq_zero_of_abs_ge (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {z : ℝ × ℝ}
    (hz : d ≤ |z.1| ∨ d ≤ |z.2|) : Gcut ϱ d z = 0 := by
  obtain ⟨r, hr, hsupp⟩ := ϱ.support
  unfold Gcut
  rcases hz with h1 | h2
  · have : r ≤ |z.1 / d| := by
      rw [abs_div, abs_of_pos hd]
      have : 1 ≤ |z.1| / d := (one_le_div hd).2 h1
      linarith
    rw [hsupp _ this]; simp
  · have : r ≤ |z.2 / d| := by
      rw [abs_div, abs_of_pos hd]
      have : 1 ≤ |z.2| / d := (one_le_div hd).2 h2
      linarith
    rw [hsupp _ this]; simp

lemma Gcut_le_factorized_of_ne_zero (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {z : ℝ × ℝ}
    (hz1 : z.1 ≠ 0) (hz2 : z.2 ≠ 0) :
    Gcut ϱ d z ≤
      (1 / (2 * π * √2)) *
        ((Icc (-d) d).indicator (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) z.1 *
         (Icc (-d) d).indicator (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) z.2) := by
  by_cases h1 : d ≤ |z.1| ∨ d ≤ |z.2|
  · rw [Gcut_eq_zero_of_abs_ge ϱ hd h1]
    have hi1 : 0 ≤ (Icc (-d) d).indicator (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) z.1 :=
      indicator_nonneg (fun _ _ => by positivity) _
    have hi2 : 0 ≤ (Icc (-d) d).indicator (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) z.2 :=
      indicator_nonneg (fun _ _ => by positivity) _
    positivity
  · push Not at h1
    have hmem1 : z.1 ∈ Icc (-d) d := abs_le.1 h1.1.le
    have hmem2 : z.2 ∈ Icc (-d) d := abs_le.1 h1.2.le
    rw [indicator_of_mem hmem1, indicator_of_mem hmem2]
    have ha1 : 0 < |z.1| := abs_pos.2 hz1
    have ha2 : 0 < |z.2| := abs_pos.2 hz2
    have hamgm : 2 * |z.1| * |z.2| ≤ z.1 ^ 2 + z.2 ^ 2 := by
      have hsq : 0 ≤ (|z.1| - |z.2|) ^ 2 := sq_nonneg _
      have h1sq : |z.1| ^ 2 = z.1 ^ 2 := sq_abs z.1
      have h2sq : |z.2| ^ 2 = z.2 ^ 2 := sq_abs z.2
      nlinarith
    have hsqrt : √2 * (|z.1| ^ (1 / 2 : ℝ) * |z.2| ^ (1 / 2 : ℝ)) ≤ √(z.1 ^ 2 + z.2 ^ 2) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity),
        ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      linarith
    have hnum : ϱ.toFun (z.1 / d) * ϱ.toFun (z.2 / d) ≤ 1 := by
      have r1 := ϱ.range (z.1 / d)
      have r2 := ϱ.range (z.2 / d)
      nlinarith
    have hden_pos : 0 < 2 * π * (√2 * (|z.1| ^ (1 / 2 : ℝ) * |z.2| ^ (1 / 2 : ℝ))) := by
      positivity
    have hden_le : 2 * π * (√2 * (|z.1| ^ (1 / 2 : ℝ) * |z.2| ^ (1 / 2 : ℝ))) ≤
        2 * π * √(z.1 ^ 2 + z.2 ^ 2) := by
      nlinarith [Real.pi_pos]
    unfold Gcut
    calc ϱ.toFun (z.1 / d) * ϱ.toFun (z.2 / d) / (2 * π * √(z.1 ^ 2 + z.2 ^ 2))
        ≤ 1 / (2 * π * √(z.1 ^ 2 + z.2 ^ 2)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ 1 / (2 * π * (√2 * (|z.1| ^ (1 / 2 : ℝ) * |z.2| ^ (1 / 2 : ℝ)))) :=
          one_div_le_one_div_of_le hden_pos hden_le
      _ = (1 / (2 * π * √2)) * (|z.1| ^ (-(1 / 2 : ℝ)) * |z.2| ^ (-(1 / 2 : ℝ))) := by
          rw [rpow_neg ha1.le, rpow_neg ha2.le]
          field_simp

private lemma integrable_indicator_abs_rpow_neg_half {d : ℝ} (hd : 0 < d) :
    Integrable ((Icc (-d) d).indicator (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ)))) volume := by
  rw [integrable_indicator_iff measurableSet_Icc]
  have h1 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 d :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hpos : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Icc 0 d) volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    have h1' : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioc 0 d) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le).1 h1
    refine h1'.congr_fun (fun t ht => ?_) measurableSet_Ioc
    rw [abs_of_pos ht.1]
  have hneg : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Icc (-d) 0) volume := by
    have hcomp : IntegrableOn (fun t : ℝ => |(-t)| ^ (-(1 / 2 : ℝ))) (Neg.neg ⁻¹' Icc 0 d) volume :=
      hpos.comp_neg
    have hpre : Neg.neg ⁻¹' Icc (0 : ℝ) d = Icc (-d) 0 := by
      ext t; simp
    rw [hpre] at hcomp
    simpa only [abs_neg] using hcomp
  have hunion : Icc (-d) d = Icc (-d) 0 ∪ Icc 0 d := (Icc_union_Icc_eq_Icc (by linarith) hd.le).symm
  rw [hunion]
  exact hneg.union hpos

lemma Gcut_measurable (ϱ : GevreyBump) (d : ℝ) : Measurable (Gcut ϱ d) := by
  unfold Gcut
  have hcont : Continuous ϱ.toFun := ϱ.smooth.continuous
  refine (((hcont.comp (continuous_fst.div_const d)).mul
    (hcont.comp (continuous_snd.div_const d))).measurable).div ?_
  exact (continuous_const.mul (Real.continuous_sqrt.comp
    ((continuous_fst.pow 2).add (continuous_snd.pow 2)))).measurable

lemma Gcut_integrable (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) :
    Integrable (Gcut ϱ d) volume := by
  let g : ℝ → ℝ := (Icc (-d) d).indicator (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ)))
  have hg : Integrable g volume := integrable_indicator_abs_rpow_neg_half hd
  have hprod : Integrable (fun z : ℝ × ℝ => (1 / (2 * π * √2)) * (g z.1 * g z.2)) volume :=
    (hg.mul_prod hg).const_mul _
  have hae1 : ∀ᵐ z : ℝ × ℝ ∂volume, z.1 ≠ 0 := by
    have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
      rw [ae_iff]; simp
    exact Measure.quasiMeasurePreserving_fst.ae h0
  have hae2 : ∀ᵐ z : ℝ × ℝ ∂volume, z.2 ≠ 0 := by
    have h0 : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
      rw [ae_iff]; simp
    exact Measure.quasiMeasurePreserving_snd.ae h0
  refine hprod.mono' (Gcut_measurable ϱ d).aestronglyMeasurable ?_
  filter_upwards [hae1, hae2] with z hz1 hz2
  rw [Real.norm_eq_abs, abs_of_nonneg (Gcut_nonneg ϱ d z)]
  exact Gcut_le_factorized_of_ne_zero ϱ hd hz1 hz2

/-! ### Change of variables & differentiation under the integral sign for `nearPotential` -/

lemma nearPotential_eq_sub (ϱ : GevreyBump) (d : ℝ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    nearPotential ϱ d f z = ∫ w : ℝ × ℝ, Gcut ϱ d w * f (z - w) := by
  unfold nearPotential
  have := MeasureTheory.integral_sub_left_eq_self
    (fun w : ℝ × ℝ => Gcut ϱ d w * f (z - w)) volume z
  simpa only [sub_sub_cancel] using this

/-- Generic differentiation under the integral sign for `p ↦ ∫ w, Gcut ϱ d w • F p w` into any
Banach space `E`. -/
lemma hasFDerivAt_integral_Gcut_smul {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {F : H → ℝ × ℝ → E} {F' : H → ℝ × ℝ → (H →L[ℝ] E)}
    {p₀ : H} {s : Set H} (hs : s ∈ 𝓝 p₀) (M : ℝ)
    (hF_meas : ∀ᶠ p in 𝓝 p₀, AEStronglyMeasurable (F p) volume)
    (hF_bdd : ∀ w, ‖F p₀ w‖ ≤ M)
    (hF'_meas : AEStronglyMeasurable (F' p₀) volume)
    (hF'_bdd : ∀ p ∈ s, ∀ w, ‖F' p w‖ ≤ M)
    (hdiff : ∀ p ∈ s, ∀ w, HasFDerivAt (fun q => F q w) (F' p w) p) :
    HasFDerivAt (fun p => ∫ w : ℝ × ℝ, Gcut ϱ d w • F p w)
      (∫ w : ℝ × ℝ, Gcut ϱ d w • F' p₀ w) p₀ := by
  have hGint := Gcut_integrable ϱ hd
  have hGmeas : AEStronglyMeasurable (Gcut ϱ d) volume :=
    (Gcut_measurable ϱ d).aestronglyMeasurable
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (E := E)
    (F := fun p w => Gcut ϱ d w • F p w) (F' := fun p w => Gcut ϱ d w • F' p w)
    (bound := fun w => Gcut ϱ d w * M) hs ?_ ?_ ?_ ?_ (hGint.mul_const M) ?_
  · filter_upwards [hF_meas] with p hp
    exact hGmeas.smul hp
  · refine (hGint.mul_const M).mono' (hGmeas.smul hF_meas.self_of_nhds)
      (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Gcut_nonneg ϱ d w)]
    exact mul_le_mul_of_nonneg_left (hF_bdd w) (Gcut_nonneg ϱ d w)
  · exact hGmeas.smul hF'_meas
  · refine Filter.Eventually.of_forall fun w p hp => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Gcut_nonneg ϱ d w)]
    exact mul_le_mul_of_nonneg_left (hF'_bdd p hp w) (Gcut_nonneg ϱ d w)
  · refine Filter.Eventually.of_forall fun w p hp => ?_
    exact (hdiff p hp w).const_smul (Gcut ϱ d w)

/-- Generic differentiation under the integral sign for `p ↦ ∫ w, Gcut ϱ d w * F p w`. -/
lemma hasFDerivAt_integral_Gcut {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {F : H → ℝ × ℝ → ℝ} {F' : H → ℝ × ℝ → (H →L[ℝ] ℝ)}
    {p₀ : H} {s : Set H} (hs : s ∈ 𝓝 p₀) (M : ℝ)
    (hF_meas : ∀ᶠ p in 𝓝 p₀, AEStronglyMeasurable (F p) volume)
    (hF_bdd : ∀ w, |F p₀ w| ≤ M)
    (hF'_meas : AEStronglyMeasurable (F' p₀) volume)
    (hF'_bdd : ∀ p ∈ s, ∀ w, ‖F' p w‖ ≤ M)
    (hdiff : ∀ p ∈ s, ∀ w, HasFDerivAt (fun q => F q w) (F' p w) p) :
    HasFDerivAt (fun p => ∫ w : ℝ × ℝ, Gcut ϱ d w * F p w)
      (∫ w : ℝ × ℝ, Gcut ϱ d w • F' p₀ w) p₀ :=
  hasFDerivAt_integral_Gcut_smul ϱ hd hs M hF_meas (fun w => by simpa [Real.norm_eq_abs] using hF_bdd w)
    hF'_meas hF'_bdd hdiff

/-- Differentiation of `nearPotential ϱ d f` for a `C¹` bounded function `f` with bounded
derivative: `fderiv (nearPotential ϱ d f) z v = ∫ z', Gcut ϱ d (z - z') * f' z' v`. -/
lemma hasFDerivAt_nearPotential (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d)
    {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ)} (M : ℝ)
    (hf_cont : Continuous f) (hf'_cont : Continuous f')
    (hf_bdd : ∀ z, |f z| ≤ M) (hf'_bdd : ∀ z, ‖f' z‖ ≤ M)
    (hdiff : ∀ z, HasFDerivAt f (f' z) z) (z : ℝ × ℝ) :
    HasFDerivAt (nearPotential ϱ d f) (∫ w : ℝ × ℝ, Gcut ϱ d w • f' (z - w)) z := by
  have heq : nearPotential ϱ d f = fun x => ∫ w : ℝ × ℝ, Gcut ϱ d w * f (x - w) :=
    funext (nearPotential_eq_sub ϱ d f)
  rw [heq]
  refine hasFDerivAt_integral_Gcut ϱ hd univ_mem M ?_ (fun w => hf_bdd (z - w)) ?_
    (fun x _ w => hf'_bdd (x - w)) ?_
  · exact Filter.Eventually.of_forall fun x =>
      (hf_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact (hf'_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · intro x _ w
    have hsub : HasFDerivAt (fun q : ℝ × ℝ => q - w) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) x :=
      (hasFDerivAt_id x).sub_const w
    have hcomp : HasFDerivAt (fun q : ℝ × ℝ => f (q - w))
        ((f' (x - w)).comp (ContinuousLinearMap.id ℝ (ℝ × ℝ))) x :=
      (hdiff (x - w)).comp x hsub
    simpa only [ContinuousLinearMap.comp_id] using hcomp

lemma fderiv_nearPotential_apply (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d)
    {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ)} (M : ℝ)
    (hf_cont : Continuous f) (hf'_cont : Continuous f')
    (hf_bdd : ∀ z, |f z| ≤ M) (hf'_bdd : ∀ z, ‖f' z‖ ≤ M)
    (hdiff : ∀ z, HasFDerivAt f (f' z) z) (z v : ℝ × ℝ) :
    fderiv ℝ (nearPotential ϱ d f) z v = ∫ z' : ℝ × ℝ, Gcut ϱ d (z - z') * f' z' v := by
  have hfd := hasFDerivAt_nearPotential ϱ hd M hf_cont hf'_cont hf_bdd hf'_bdd hdiff z
  rw [hfd.fderiv]
  have hGint := Gcut_integrable ϱ hd
  have hint : Integrable (fun w : ℝ × ℝ => Gcut ϱ d w • f' (z - w)) volume := by
    have hM : 0 ≤ M := le_trans (abs_nonneg _) (hf_bdd 0)
    refine (hGint.mul_const M).mono'
      ((Gcut_measurable ϱ d).aestronglyMeasurable.smul
        (hf'_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Gcut_nonneg ϱ d w)]
    exact mul_le_mul_of_nonneg_left (hf'_bdd (z - w)) (Gcut_nonneg ϱ d w)
  have happ := ContinuousLinearMap.integral_apply hint v
  rw [happ]
  simp only [smul_apply, smul_eq_mul]
  have hsub := MeasureTheory.integral_sub_left_eq_self
    (fun w : ℝ × ℝ => Gcut ϱ d w * f' (z - w) v) volume z
  simpa only [sub_sub_cancel] using hsub.symm

lemma Kd_eq_integral_fderiv (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d)
    {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ)} (M : ℝ)
    (hf_cont : Continuous f) (hf'_cont : Continuous f')
    (hf_bdd : ∀ z, |f z| ≤ M) (hf'_bdd : ∀ z, ‖f' z‖ ≤ M)
    (hdiff : ∀ z, HasFDerivAt f (f' z) z) (z : ℝ × ℝ) :
    Kd ϱ d f z =
      (-(∫ z' : ℝ × ℝ, Gcut ϱ d (z - z') * f' z' (0, 1)),
        ∫ z' : ℝ × ℝ, Gcut ϱ d (z - z') * f' z' (1, 0)) := by
  unfold Kd
  rw [fderiv_nearPotential_apply ϱ hd M hf_cont hf'_cont hf_bdd hf'_bdd hdiff z (0, 1),
    fderiv_nearPotential_apply ϱ hd M hf_cont hf'_cont hf_bdd hf'_bdd hdiff z (1, 0)]

/-! ### 1D logarithmic kernel limit for `fullVel_flat` -/

/-- Antiderivative of `u ↦ 1 / √(u² + a²)` for `a ≠ 0`: `log (u + √(u² + a²))`. -/
lemma hasDerivAt_log_add_sqrt_sq_add {a : ℝ} (ha : a ≠ 0) (u : ℝ) :
    HasDerivAt (fun t => log (t + √(t ^ 2 + a ^ 2))) (1 / √(u ^ 2 + a ^ 2)) u := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hu2 : 0 < u ^ 2 + a ^ 2 := by positivity
  have hsqrt_pos : 0 < √(u ^ 2 + a ^ 2) := Real.sqrt_pos.2 hu2
  have harg_pos : 0 < u + √(u ^ 2 + a ^ 2) := by
    have hlt : |u| < √(u ^ 2 + a ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
    linarith [(abs_lt.1 hlt).1]
  have hinner : HasDerivAt (fun t => t ^ 2 + a ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).add_const (a ^ 2)
  have hsq : HasDerivAt (fun t => √(t ^ 2 + a ^ 2)) (2 * u / (2 * √(u ^ 2 + a ^ 2))) u := by
    simpa [mul_comm, div_eq_mul_inv] using hinner.sqrt hu2.ne'
  have hsum : HasDerivAt (fun t => t + √(t ^ 2 + a ^ 2))
      (1 + 2 * u / (2 * √(u ^ 2 + a ^ 2))) u := (hasDerivAt_id u).add hsq
  have hlog := hsum.log harg_pos.ne'
  convert hlog using 1
  field_simp [hsqrt_pos.ne', harg_pos.ne']
  ring

/-- Pointwise tail bound for `1 / √(u² + v²) - 1 / √(u² + 1)`. -/
lemma abs_inv_sqrt_sub_le (v u : ℝ) (hu : u ≠ 0) :
    |1 / √(u ^ 2 + v ^ 2) - 1 / √(u ^ 2 + 1)| ≤ |1 - v ^ 2| / (2 * |u| ^ 3) := by
  have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
  have hs1 : 0 < √(u ^ 2 + v ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs2 : 0 < √(u ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  have hle1 : |u| ≤ √(u ^ 2 + v ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg v])
  have hle2 : |u| ≤ √(u ^ 2 + 1) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hdiff : 1 / √(u ^ 2 + v ^ 2) - 1 / √(u ^ 2 + 1) =
      (1 - v ^ 2) / (√(u ^ 2 + v ^ 2) * √(u ^ 2 + 1) * (√(u ^ 2 + v ^ 2) + √(u ^ 2 + 1))) := by
    have hsq1 : √(u ^ 2 + v ^ 2) ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
    have hsq2 : √(u ^ 2 + 1) ^ 2 = u ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hsum_pos : 0 < √(u ^ 2 + v ^ 2) + √(u ^ 2 + 1) := by positivity
    field_simp [hs1.ne', hs2.ne', hsum_pos.ne']
    nlinarith [hsq1, hsq2]
  have hden_pos : 0 < √(u ^ 2 + v ^ 2) * √(u ^ 2 + 1) * (√(u ^ 2 + v ^ 2) + √(u ^ 2 + 1)) :=
    mul_pos (mul_pos hs1 hs2) (add_pos hs1 hs2)
  rw [hdiff, abs_div, abs_of_pos hden_pos]
  refine div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) ?_
  have habs_pos : 0 < |u| := abs_pos.2 hu
  have hprod : |u| * |u| ≤ √(u ^ 2 + v ^ 2) * √(u ^ 2 + 1) :=
    mul_le_mul hle1 hle2 habs_pos.le hs1.le
  have hsum : 2 * |u| ≤ √(u ^ 2 + v ^ 2) + √(u ^ 2 + 1) := by linarith
  calc 2 * |u| ^ 3 = (|u| * |u|) * (2 * |u|) := by ring
    _ ≤ (√(u ^ 2 + v ^ 2) * √(u ^ 2 + 1)) * (√(u ^ 2 + v ^ 2) + √(u ^ 2 + 1)) :=
      mul_le_mul hprod hsum (by positivity) (by positivity)

lemma integrable_inv_sqrt_sub_inv_sqrt_one {v : ℝ} (hv : v ≠ 0) :
    Integrable (fun u : ℝ => 1 / √(u ^ 2 + v ^ 2) - 1 / √(u ^ 2 + 1)) volume := by
  have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  have hcont : Continuous (fun u : ℝ => 1 / √(u ^ 2 + v ^ 2) - 1 / √(u ^ 2 + 1)) := by
    refine (continuous_const.div (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const))
      (fun u => (Real.sqrt_pos.2 (show 0 < u ^ 2 + v ^ 2 by linarith [sq_nonneg u, hv2])).ne')).sub
      (continuous_const.div (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const))
        (fun u => (Real.sqrt_pos.2 (show 0 < u ^ 2 + 1 by linarith [sq_nonneg u])).ne'))
  have h1 : IntegrableOn (fun u : ℝ => 1 / √(u ^ 2 + v ^ 2) - 1 / √(u ^ 2 + 1)) (Icc (-1) 1) volume :=
    hcont.integrableOn_Icc
  have htail_pos : IntegrableOn (fun u : ℝ => |1 - v ^ 2| / 2 * u ^ (-3 : ℝ)) (Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul _
  have h2 : IntegrableOn (fun u : ℝ => 1 / √(u ^ 2 + v ^ 2) - 1 / √(u ^ 2 + 1)) (Ioi 1) volume := by
    refine htail_pos.mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := by linarith [mem_Ioi.1 hu]
    rw [Real.norm_eq_abs]
    refine (abs_inv_sqrt_sub_le v u hu_pos.ne').trans ?_
    rw [abs_of_pos hu_pos, rpow_neg hu_pos.le]
    norm_cast
    rw [div_eq_mul_inv, mul_inv, ← div_eq_mul_inv]
    ring_nf; rfl
  have h3 : IntegrableOn (fun u : ℝ => 1 / √(u ^ 2 + v ^ 2) - 1 / √(u ^ 2 + 1)) (Iio (-1)) volume := by
    have hcomp := h2.comp_neg
    rw [Set.neg_Ioi] at hcomp
    simpa only [neg_sq] using hcomp
  have hunion : (univ : Set ℝ) = Iio (-1) ∪ Icc (-1) 1 ∪ Ioi 1 := by
    ext u; simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
    rcases lt_or_ge u (-1) with h | h
    · exact Or.inl (Or.inl h)
    · rcases le_or_gt u 1 with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr h'
  rw [← integrableOn_univ, hunion]
  exact (h3.union h1).union h2

lemma integral_inv_sqrt_sub_inv_sqrt_one {v : ℝ} (hv : v ≠ 0) :
    ∫ u : ℝ, (1 / √(u ^ 2 + v ^ 2) - 1 / √(u ^ 2 + 1)) = -2 * log |v| := by
  let f : ℝ → ℝ := fun u => 1 / √(u ^ 2 + v ^ 2) - 1 / √(u ^ 2 + 1)
  have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  have hint : Integrable f volume := integrable_inv_sqrt_sub_inv_sqrt_one hv
  have hcont : Continuous f := by
    refine (continuous_const.div (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const))
      (fun u => (Real.sqrt_pos.2 (show 0 < u ^ 2 + v ^ 2 by linarith [sq_nonneg u, hv2])).ne')).sub
      (continuous_const.div (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const))
        (fun u => (Real.sqrt_pos.2 (show 0 < u ^ 2 + 1 by linarith [sq_nonneg u])).ne'))
  have hF : ∀ u, HasDerivAt
      (fun t => log (t + √(t ^ 2 + v ^ 2)) - log (t + √(t ^ 2 + 1))) (f u) u :=
    fun u => (hasDerivAt_log_add_sqrt_sq_add hv u).sub
      (by simpa only [one_pow] using hasDerivAt_log_add_sqrt_sq_add one_ne_zero u)
  -- `∫_{-R}^R f → ∫ f` as `R → ∞`
  have hlim1 : Tendsto (fun R : ℝ => ∫ u in (-R)..R, f u) atTop (𝓝 (∫ u : ℝ, f u)) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  -- Compute `∫_{-R}^R f = 2 * ∫_0^R f = 2 * (log((R + √(R²+v²))/(R + √(R²+1))) - log|v|)`
  have heval : ∀ R : ℝ, 0 < R →
      ∫ u in (-R)..R, f u =
        2 * (log ((R + √(R ^ 2 + v ^ 2)) / (R + √(R ^ 2 + 1))) - log |v|) := by
    intro R hR
    have heven : ∀ u, f (-u) = f u := fun u => by simp [f]
    have hsplit : ∫ u in (-R)..R, f u = (∫ u in (-R)..0, f u) + ∫ u in (0 : ℝ)..R, f u :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-R) 0) (hcont.intervalIntegrable 0 R)).symm
    have hneg : ∫ u in (-R)..0, f u = ∫ u in (0 : ℝ)..R, f u := by
      have := intervalIntegral.integral_comp_neg (a := -R) (b := 0) f
      simpa only [neg_zero, neg_neg, heven] using this
    rw [hsplit, hneg]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hF u) (hcont.intervalIntegrable 0 R)
    rw [hftc]
    have h1 : 0 < R + √(R ^ 2 + v ^ 2) := by positivity
    have h2 : 0 < R + √(R ^ 2 + 1) := by positivity
    rw [Real.log_div h1.ne' h2.ne']
    simp only [zero_add, zero_pow (by norm_num : 2 ≠ 0), Real.sqrt_sq_eq_abs, Real.sqrt_one,
      Real.log_one, sub_zero]
    ring
  -- Show `(R + √(R² + v²)) / (R + √(R² + 1)) → 1` as `R → ∞`
  have hratio : Tendsto (fun R : ℝ => (R + √(R ^ 2 + v ^ 2)) / (R + √(R ^ 2 + 1))) atTop (𝓝 1) := by
    have hsq_atTop : Tendsto (fun R : ℝ => R ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have h1 : Tendsto (fun R : ℝ => √(1 + v ^ 2 / R ^ 2)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun R : ℝ => 1 + v ^ 2 / R ^ 2) atTop (𝓝 1) := by
        simpa only [add_zero] using
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsq_atTop (a := v ^ 2))
      have h := (Real.continuous_sqrt.tendsto 1).comp h0
      rw [Real.sqrt_one] at h
      exact h
    have h2 : Tendsto (fun R : ℝ => √(1 + 1 / R ^ 2)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun R : ℝ => 1 + 1 / R ^ 2) atTop (𝓝 1) := by
        simpa only [add_zero] using
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsq_atTop (a := (1 : ℝ)))
      have h := (Real.continuous_sqrt.tendsto 1).comp h0
      rw [Real.sqrt_one] at h
      exact h
    have hq : Tendsto (fun R : ℝ => (1 + √(1 + v ^ 2 / R ^ 2)) / (1 + √(1 + 1 / R ^ 2)))
        atTop (𝓝 ((1 + 1) / (1 + 1))) :=
      (tendsto_const_nhds.add h1).div (tendsto_const_nhds.add h2) (by norm_num)
    simp only [div_self (by norm_num : (1 + 1 : ℝ) ≠ 0)] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hsqv : √(R ^ 2 + v ^ 2) = R * √(1 + v ^ 2 / R ^ 2) := by
      rw [← Real.sqrt_sq hR.le, ← Real.sqrt_mul (sq_nonneg R)]
      congr 1; rw [Real.sq_sqrt (sq_nonneg R)]; field_simp [hR.ne']
    have hsq1 : √(R ^ 2 + 1) = R * √(1 + 1 / R ^ 2) := by
      rw [← Real.sqrt_sq hR.le, ← Real.sqrt_mul (sq_nonneg R)]
      congr 1; rw [Real.sq_sqrt (sq_nonneg R)]; field_simp [hR.ne']
    rw [hsqv, hsq1]
    have hden1 : 1 + √(1 + 1 / R ^ 2) ≠ 0 := by positivity
    have hden2 : R + R * √(1 + 1 / R ^ 2) ≠ 0 := by positivity
    field_simp [hR.ne', hden1, hden2]
  have hlim2 : Tendsto (fun R : ℝ => ∫ u in (-R)..R, f u) atTop (𝓝 (-2 * log |v|)) := by
    have hlog : Tendsto (fun R : ℝ => 2 * (log ((R + √(R ^ 2 + v ^ 2)) / (R + √(R ^ 2 + 1))) - log |v|))
        atTop (𝓝 (2 * (log 1 - log |v|))) :=
      ((Real.continuousAt_log one_ne_zero).tendsto.comp hratio |>.sub tendsto_const_nhds).const_mul 2
    have hval : 2 * (log 1 - log |v|) = -2 * log |v| := by simp
    rw [hval] at hlog
    refine hlog.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (heval R hR).symm
  exact tendsto_nhds_unique hlim1 hlim2

lemma tendsto_bump_inv_sqrt_sub (ϱ : GevreyBump) {v : ℝ} (hv : v ≠ 0) :
    Tendsto (fun d : ℝ => ∫ u : ℝ, ϱ.toFun (u / d) * (1 / √(u ^ 2 + v ^ 2) - 1 / √(u ^ 2 + 1)))
      atTop (𝓝 (-2 * log |v|)) := by
  let f : ℝ → ℝ := fun u => 1 / √(u ^ 2 + v ^ 2) - 1 / √(u ^ 2 + 1)
  have hint : Integrable f volume := integrable_inv_sqrt_sub_inv_sqrt_one hv
  rw [← integral_inv_sqrt_sub_inv_sqrt_one hv]
  refine tendsto_integral_filter_of_dominated_convergence (fun u => |f u|) ?_ ?_ hint.abs ?_
  · refine Filter.Eventually.of_forall fun d => ?_
    exact ((ϱ.smooth.continuous.comp (continuous_id.div_const d)).aestronglyMeasurable).mul
      hint.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun d => Filter.Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ϱ.range _).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (ϱ.range _).2
  · refine Filter.Eventually.of_forall fun u => ?_
    have hev : ∀ᶠ d : ℝ in atTop, ϱ.toFun (u / d) * f u = f u := by
      filter_upwards [eventually_ge_atTop (max 1 (2 * |u|))] with d hd
      have hdpos : 0 < d := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hd)
      have habs : |u / d| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hdpos, div_le_iff₀ hdpos]
        have := le_trans (le_max_right _ _) hd
        linarith
      rw [ϱ.one _ habs, one_mul]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)

/-- Uniform logarithmic bound on `∫ ϱ(u/d) (1/√(u²+v²) - 1/√(u²+1)) du` for `0 < |v| ≤ R`. -/
lemma abs_integral_bump_inv_sqrt_sub_le (ϱ : GevreyBump) {v R : ℝ} (hv : v ≠ 0)
    (hR : |v| ≤ R) (hR1 : 1 ≤ R) (d : ℝ) :
    |∫ u : ℝ, ϱ.toFun (u / d) * (1 / √(u ^ 2 + v ^ 2) - 1 / √(u ^ 2 + 1))| ≤
      2 * |log (|v|)| + 2 * log (3 * R) + R ^ 2 + 4 := by
  let f : ℝ → ℝ := fun u => 1 / √(u ^ 2 + v ^ 2) - 1 / √(u ^ 2 + 1)
  have hint : Integrable f volume := integrable_inv_sqrt_sub_inv_sqrt_one hv
  have h1 : |∫ u : ℝ, ϱ.toFun (u / d) * f u| ≤ ∫ u : ℝ, |f u| := by
    calc |∫ u : ℝ, ϱ.toFun (u / d) * f u|
        ≤ ∫ u : ℝ, |ϱ.toFun (u / d) * f u| := abs_integral_le_integral_abs
      _ ≤ ∫ u : ℝ, |f u| := by
          refine integral_mono ?_ hint.abs fun u => ?_
          · exact (hint.abs.mono'
              (((ϱ.smooth.continuous.comp (continuous_id.div_const d)).aestronglyMeasurable).mul
                hint.aestronglyMeasurable)
              (Filter.Eventually.of_forall fun u => by
                change |ϱ.toFun (u / d) * f u| ≤ |f u|
                rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
                exact mul_le_of_le_one_left (abs_nonneg _) (ϱ.range _).2)).abs
          · rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
            exact mul_le_of_le_one_left (abs_nonneg _) (ϱ.range _).2
  -- Split `∫ |f|` into `[-1, 1]` and `|u| > 1`
  have hsplit : ∫ u : ℝ, |f u| =
      (∫ u in Icc (-1 : ℝ) 1, |f u|) + (∫ u in Ioi (1 : ℝ), |f u|) +
        (∫ u in Iio (-1 : ℝ), |f u|) := by
    have hunion : (univ : Set ℝ) = (Icc (-1) 1 ∪ Ioi 1) ∪ Iio (-1) := by
      ext u; simp only [mem_univ, mem_union, mem_Icc, mem_Ioi, mem_Iio, true_iff]
      rcases lt_or_ge u (-1) with h | h
      · exact Or.inr h
      · rcases le_or_gt u 1 with h' | h'
        · exact Or.inl (Or.inl ⟨h, h'⟩)
        · exact Or.inl (Or.inr h')
    have hdisj1 : Disjoint (Icc (-1 : ℝ) 1) (Ioi 1) :=
      disjoint_left.2 fun u hu1 hu2 => not_lt.2 hu1.2 hu2
    have hdisj2 : Disjoint (Icc (-1 : ℝ) 1 ∪ Ioi 1) (Iio (-1)) :=
      disjoint_left.2 fun u hu1 hu2 => by
        rcases hu1 with h | h
        · exact not_lt.2 h.1 hu2
        · linarith [mem_Ioi.1 h, mem_Iio.1 hu2]
    rw [← setIntegral_univ, hunion,
      setIntegral_union hdisj2 measurableSet_Iio (hint.abs.integrableOn) (hint.abs.integrableOn),
      setIntegral_union hdisj1 measurableSet_Ioi (hint.abs.integrableOn) (hint.abs.integrableOn)]
  -- Bound the `[-1, 1]` integral
  have hinner : ∫ u in Icc (-1 : ℝ) 1, |f u| ≤ 2 * |log (|v|)| + 2 * log (3 * R) + 2 := by
    have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
    have hg1 : Continuous (fun u : ℝ => 1 / √(u ^ 2 + v ^ 2)) :=
      continuous_const.div (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const))
        (fun u => (Real.sqrt_pos.2 (by positivity)).ne')
    have hg2 : Continuous (fun u : ℝ => 1 / √(u ^ 2 + 1)) :=
      continuous_const.div (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const))
        (fun u => (Real.sqrt_pos.2 (by positivity)).ne')
    have hle : ∫ u in Icc (-1 : ℝ) 1, |f u| ≤
        (∫ u in Icc (-1 : ℝ) 1, 1 / √(u ^ 2 + v ^ 2)) + ∫ u in Icc (-1 : ℝ) 1, 1 / √(u ^ 2 + 1) := by
      rw [← integral_add hg1.integrableOn_Icc hg2.integrableOn_Icc]
      refine setIntegral_mono_on hint.abs.integrableOn (hg1.add hg2).integrableOn_Icc measurableSet_Icc
        fun u _ => ?_
      calc |1 / √(u ^ 2 + v ^ 2) - 1 / √(u ^ 2 + 1)|
          ≤ |1 / √(u ^ 2 + v ^ 2)| + |1 / √(u ^ 2 + 1)| := abs_sub _ _
        _ = 1 / √(u ^ 2 + v ^ 2) + 1 / √(u ^ 2 + 1) := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hpart1 : ∫ u in Icc (-1 : ℝ) 1, 1 / √(u ^ 2 + v ^ 2) ≤ 2 * |log (|v|)| + 2 * log (3 * R) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ => hasDerivAt_log_add_sqrt_sq_add hv u) (hg1.intervalIntegrable (-1) 1)
      rw [hftc]
      have hpos1 : 0 < 1 + √(1 + v ^ 2) := by positivity
      have hneg1 : (-1 : ℝ) + √((-1) ^ 2 + v ^ 2) = v ^ 2 / (1 + √(1 + v ^ 2)) := by
        have hsq : √(1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
        have : (-1 : ℝ) ^ 2 + v ^ 2 = 1 + v ^ 2 := by ring
        rw [this]
        field_simp [hpos1.ne']
        nlinarith [hsq]
      have h1sq : (1 : ℝ) ^ 2 + v ^ 2 = 1 + v ^ 2 := by ring
      rw [h1sq, hneg1, Real.log_div (sq_pos_of_ne_zero hv).ne' hpos1.ne', Real.log_pow,
        ← Real.log_abs v]
      have hle_arg : 1 + √(1 + v ^ 2) ≤ 3 * R := by
        have hv2' : v ^ 2 ≤ R ^ 2 := by
          rw [← sq_abs v]; exact sq_le_sq' (by linarith [abs_nonneg v]) hR
        have hsq : √(1 + v ^ 2) ≤ 2 * R := by
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith
        linarith
      have hlog_le : log (1 + √(1 + v ^ 2)) ≤ log (3 * R) :=
        Real.log_le_log hpos1 hle_arg
      have hlog_abs : -log (|v|) ≤ |log (|v|)| := neg_le_abs _
      push_cast
      linarith
    have hpart2 : ∫ u in Icc (-1 : ℝ) 1, 1 / √(u ^ 2 + 1) ≤ 2 := by
      have hle1 : ∫ u in Icc (-1 : ℝ) 1, 1 / √(u ^ 2 + 1) ≤ ∫ _u in Icc (-1 : ℝ) 1, (1 : ℝ) := by
        refine setIntegral_mono_on hg2.integrableOn_Icc
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun u _ => ?_
        rw [div_le_one (Real.sqrt_pos.2 (by linarith [sq_nonneg u]))]
        exact Real.one_le_sqrt.2 (by linarith [sq_nonneg u])
      simpa [Real.volume_Icc] using hle1.trans_eq (by norm_num [Real.volume_Icc])
    linarith
  -- Bound the tail integrals `Ioi 1` and `Iio (-1)`
  have htail_pos : ∫ u in Ioi (1 : ℝ), |f u| ≤ (1 + R ^ 2) / 4 := by
    have hint_rpow : IntegrableOn (fun u : ℝ => |1 - v ^ 2| / 2 * u ^ (-3 : ℝ)) (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul _
    have hle : ∫ u in Ioi (1 : ℝ), |f u| ≤ ∫ u in Ioi (1 : ℝ), |1 - v ^ 2| / 2 * u ^ (-3 : ℝ) := by
      refine setIntegral_mono_on hint.abs.integrableOn hint_rpow measurableSet_Ioi fun u hu => ?_
      have hu_pos : 0 < u := by linarith [mem_Ioi.1 hu]
      refine (abs_inv_sqrt_sub_le v u hu_pos.ne').trans ?_
      rw [abs_of_pos hu_pos, rpow_neg hu_pos.le]
      norm_cast
      rw [div_eq_mul_inv, mul_inv, ← div_eq_mul_inv]
      ring_nf; rfl
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one] at hle
    norm_num at hle
    have hv2 : v ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs v]; exact sq_le_sq' (by linarith [abs_nonneg v]) hR
    have habs : |1 - v ^ 2| ≤ 1 + R ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg v]
    linarith
  have htail_neg : ∫ u in Iio (-1 : ℝ), |f u| = ∫ u in Ioi (1 : ℝ), |f u| := by
    rw [← MeasureTheory.integral_indicator measurableSet_Iio,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_neg_eq_self (fun u => (Iio (-1 : ℝ)).indicator (fun t => |f t|) u)]
    congr 1; ext u
    by_cases hu : (1 : ℝ) < u
    · have h1 : -u ∈ Iio (-1 : ℝ) := by simp [mem_Iio]; linarith
      rw [indicator_of_mem h1, indicator_of_mem hu]
      simp [f]
    · have h1 : -u ∉ Iio (-1 : ℝ) := by simp [mem_Iio]; linarith
      rw [indicator_of_notMem h1, indicator_of_notMem hu]
  dsimp only [f] at h1
  linarith [h1, hsplit, hinner, htail_pos, htail_neg, sq_nonneg R]

lemma integrableOn_abs_log_sub (c a b : ℝ) (hab : a ≤ b) :
    IntegrableOn (fun y : ℝ => |log (|c - y|)|) (Icc a b) volume := by
  have h1 : IntervalIntegrable (fun t : ℝ => log t) volume (c - b) (c - a) :=
    intervalIntegral.intervalIntegrable_log'
  have h2 : IntervalIntegrable (fun y : ℝ => log (c - y)) volume a b := by
    simpa using (h1.comp_sub_left c).symm
  have h3 : IntegrableOn (fun y : ℝ => |log (c - y)|) (Icc a b) volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 h2.abs
  simpa only [Real.log_abs] using h3

/-! ### Second derivative of `ClampInv.L` when `b' = 0 → b'' = 0` -/

private lemma norm_inl_le_one (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ‖ContinuousLinearMap.inl ℝ F ℝ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  simp [Prod.norm_def]

/-- When `W` is open, `G` is `C²` with bounded 1st and 2nd derivatives on `W × [α, β]`, and `b'`
vanishes together with `b''` whenever `b' = 0`, the derivative `ClampInv.L G' b' c` of `b ∘ c`
is everywhere differentiable on `W × ℝ` with a uniformly bounded derivative. -/
lemma clampInv_L_differentiable_and_bdd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set F} (hW : IsOpen W) {α β : ℝ} {G : F × ℝ → ℝ} {G' : F × ℝ → (F × ℝ →L[ℝ] ℝ)}
    {G'' : F × ℝ → (F × ℝ →L[ℝ] (F × ℝ →L[ℝ] ℝ))} {b b' b'' : ℝ → ℝ}
    (H : ClampInv.Hyp W α β G G' b b')
    {c : F × ℝ → ℝ} (hc : ∀ a ∈ W ×ˢ (univ : Set ℝ), ClampInv.IsClampInv G α β a.1 a.2 (c a))
    (hG'' : ∀ p ∈ W ×ˢ Ioo α β, HasFDerivAt G' (G'' p) p)
    (hb'' : ∀ y, HasDerivAt b' (b'' y) y)
    (hflat : ∀ y, b' y = 0 → b'' y = 0)
    (M : ℝ) (hM : 1 ≤ M)
    (hb'M : ∀ y ∈ Icc α β, |b' y| ≤ M) (hb''M : ∀ y ∈ Icc α β, |b'' y| ≤ M)
    (hG'M : ∀ p ∈ W ×ˢ Icc α β, ‖G' p‖ ≤ M) (hG''M : ∀ p ∈ W ×ˢ Ioo α β, ‖G'' p‖ ≤ M) :
    ∃ K : ℝ, ∀ a₀ ∈ W ×ˢ (univ : Set ℝ),
      DifferentiableAt ℝ (ClampInv.L G' b' c) a₀ ∧
      ‖fderiv ℝ (ClampInv.L G' b' c) a₀‖ ≤ K := by
  let U : Set (F × ℝ) := W ×ˢ (univ : Set ℝ)
  have hU : IsOpen U := hW.prod isOpen_univ
  -- Explicit uniform bound `K`
  let K : ℝ := 100 * M ^ 5
  refine ⟨K, fun a₀ ha₀ => ?_⟩
  have hU_nhds : U ∈ 𝓝 a₀ := hU.mem_nhds ha₀
  by_cases hb0 : b' (c a₀) = 0
  · -- At points where `b'(c a₀) = 0`, we also have `b''(c a₀) = 0`, so `L a = o(a - a₀)`!
    have hb''0 : b'' (c a₀) = 0 := hflat (c a₀) hb0
    have hbigO : (fun a => c a - c a₀) =O[𝓝 a₀] (fun a => a - a₀) := by
      have h := H.isBigO hc ha₀
      rwa [nhdsWithin_eq_nhds.2 hU_nhds] at h
    have htend : Tendsto c (𝓝 a₀) (𝓝 (c a₀)) := by
      have h := H.tendsto hc ha₀
      rwa [nhdsWithin_eq_nhds.2 hU_nhds] at h
    have hb'o : (fun a => b' (c a)) =o[𝓝 a₀] (fun a => a - a₀) := by
      have h1 := ((hasDerivAt_iff_isLittleO.1 (hb'' (c a₀))).comp_tendsto htend).trans_isBigO hbigO
      refine h1.congr_left fun a => ?_
      simp [hb0, hb''0]
    have hL0 : ClampInv.L G' b' c a₀ = 0 := by simp [ClampInv.L, hb0]
    have hfd : HasFDerivAt (ClampInv.L G' b' c) (0 : F × ℝ →L[ℝ] F × ℝ →L[ℝ] ℝ) a₀ := by
      rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      have hpos : 0 < 2 * (1 + M) := by positivity
      have hε' : 0 < ε / (2 * (1 + M)) := div_pos hε hpos
      have hb'ev := (Asymptotics.isLittleO_iff.1 hb'o) hε'
      filter_upwards [hb'ev, hU_nhds] with a ha haU
      have hp : (a.1, c a) ∈ W ×ˢ Icc α β := ⟨haU.1, (hc a haU).1⟩
      have hdy : 1 / 2 ≤ G' (a.1, c a) (0, 1) := H.half_le_dy hp
      have hinv : |(G' (a.1, c a) (0, 1))⁻¹| ≤ 2 := by
        rw [abs_inv, abs_of_pos (by linarith)]
        exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
      have hsub_le : ‖ContinuousLinearMap.snd ℝ F ℝ -
          (G' (a.1, c a)).comp ((ContinuousLinearMap.inl ℝ F ℝ).comp (ContinuousLinearMap.fst ℝ F ℝ))‖
          ≤ 1 + M := by
        calc _ ≤ ‖ContinuousLinearMap.snd ℝ F ℝ‖ +
              ‖(G' (a.1, c a)).comp ((ContinuousLinearMap.inl ℝ F ℝ).comp (ContinuousLinearMap.fst ℝ F ℝ))‖ :=
              norm_sub_le _ _
          _ ≤ 1 + ‖G' (a.1, c a)‖ * (‖ContinuousLinearMap.inl ℝ F ℝ‖ * ‖ContinuousLinearMap.fst ℝ F ℝ‖) := by
              gcongr
              · exact ContinuousLinearMap.norm_snd_le ℝ F ℝ
              · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                  (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
          _ ≤ 1 + M * (1 * 1) := by
              gcongr
              · exact hG'M _ hp
              · exact norm_inl_le_one F
              · exact ContinuousLinearMap.norm_fst_le ℝ F ℝ
          _ = 1 + M := by ring
      rw [hL0, sub_zero, zero_apply, sub_zero]
      simp only [ClampInv.L, div_eq_mul_inv, norm_smul, Real.norm_eq_abs]
      rw [Real.norm_eq_abs] at ha
      calc |b' (c a) * (G' (a.1, c a) (0, 1))⁻¹| *
            ‖ContinuousLinearMap.snd ℝ F ℝ -
              (G' (a.1, c a)).comp ((ContinuousLinearMap.inl ℝ F ℝ).comp (ContinuousLinearMap.fst ℝ F ℝ))‖
          = |b' (c a)| * |(G' (a.1, c a) (0, 1))⁻¹| *
            ‖ContinuousLinearMap.snd ℝ F ℝ -
              (G' (a.1, c a)).comp ((ContinuousLinearMap.inl ℝ F ℝ).comp (ContinuousLinearMap.fst ℝ F ℝ))‖ := by
            rw [abs_mul]
        _ ≤ (ε / (2 * (1 + M)) * ‖a - a₀‖) * 2 * (1 + M) := by
            gcongr
        _ = ε * ‖a - a₀‖ := by field_simp [hpos.ne']
    refine ⟨hfd.differentiableAt, ?_⟩
    rw [hfd.fderiv]
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by simp; positivity
  · -- Interior point: `c a₀ ∈ Ioo α β`, so `c` is differentiable at `a₀`!
    have hc₀ := hc a₀ ha₀
    have hcα : c a₀ ≠ α := fun h => hb0 (h ▸ H.b'α)
    have hcβ : c a₀ ≠ β := fun h => hb0 (h ▸ H.b'β)
    have hcIoo : c a₀ ∈ Ioo α β :=
      ⟨lt_of_le_of_ne hc₀.1.1 (Ne.symm hcα), lt_of_le_of_ne hc₀.1.2 hcβ⟩
    have hp₀_Ioo : (a₀.1, c a₀) ∈ W ×ˢ Ioo α β := ⟨ha₀.1, hcIoo⟩
    have hp₀_Icc : (a₀.1, c a₀) ∈ W ×ˢ Icc α β := ⟨ha₀.1, hc₀.1⟩
    -- Obtain `HasFDerivAt c c' a₀` by repeating the interior step of `ClampInv`
    set A := G' (a₀.1, c a₀)
    set κ := A (0, 1)
    have hκ : 1 / 2 ≤ κ := H.half_le_dy hp₀_Icc
    have hκpos : 0 < κ := by linarith
    let c' : F × ℝ →L[ℝ] ℝ :=
      κ⁻¹ • (ContinuousLinearMap.snd ℝ F ℝ -
        A.comp ((ContinuousLinearMap.inl ℝ F ℝ).comp (ContinuousLinearMap.fst ℝ F ℝ)))
    have hc_fd : HasFDerivAt c c' a₀ := by
      have hex₀ : a₀.2 = G (a₀.1, c a₀) := by
        obtain h | ⟨h, -⟩ | ⟨h, -⟩ := hc₀.2
        · exact h
        · exact absurd h hcα
        · exact absurd h hcβ
      have htend : Tendsto c (𝓝 a₀) (𝓝 (c a₀)) := by
        have h := H.tendsto hc ha₀; rwa [nhdsWithin_eq_nhds.2 hU_nhds] at h
      have hbigO : (fun a => c a - c a₀) =O[𝓝 a₀] (fun a => a - a₀) := by
        have h := H.isBigO hc ha₀; rwa [nhdsWithin_eq_nhds.2 hU_nhds] at h
      have hev : ∀ᶠ a in 𝓝 a₀, a.2 = G (a.1, c a) := by
        filter_upwards [htend (Ioo_mem_nhds hcIoo.1 hcIoo.2), hU_nhds] with a ha haU
        obtain h | ⟨h, -⟩ | ⟨h, -⟩ := (hc a haU).2
        · exact h
        · exact absurd h ha.1.ne'
        · exact absurd h ha.2.ne
      have hGA : HasFDerivAt G A (a₀.1, c a₀) := by
        have h1 := H.hG _ hp₀_Icc
        have hopen : W ×ˢ Ioo α β ∈ 𝓝 (a₀.1, c a₀) := (hW.prod isOpen_Ioo).mem_nhds hp₀_Ioo
        have hsub_s : W ×ˢ Ioo α β ⊆ W ×ˢ Icc α β := Set.prod_mono_right Ioo_subset_Icc_self
        exact h1.hasFDerivAt (Filter.mem_of_superset hopen hsub_s)
      have hφ : Tendsto (fun a : F × ℝ => (a.1, c a)) (𝓝 a₀) (𝓝 (a₀.1, c a₀)) :=
        continuous_fst.continuousAt.tendsto.prodMk_nhds htend
      have hφO : (fun a : F × ℝ => (a.1, c a) - (a₀.1, c a₀)) =O[𝓝 a₀] (fun a => a - a₀) :=
        (Asymptotics.isBigO_fst_prod' (f' := fun a : F × ℝ => a - a₀)).prod_left hbigO
      have hr := ((hasFDerivAt_iff_isLittleO.1 hGA).comp_tendsto hφ).trans_isBigO hφO
      rw [hasFDerivAt_iff_isLittleO]
      refine (hr.const_mul_left (-κ⁻¹)).congr' ?_ Filter.EventuallyEq.rfl
      filter_upwards [hev] with a ha
      have hsplit : A ((a.1, c a) - (a₀.1, c a₀)) = A (a.1 - a₀.1, 0) + (c a - c a₀) * κ := by
        have : (((a.1, c a) : F × ℝ) - (a₀.1, c a₀)) =
            (a.1 - a₀.1, 0) + (c a - c a₀) • ((0 : F), (1 : ℝ)) := by ext <;> simp
        rw [this, map_add, map_smul, smul_eq_mul]
      simp only [Function.comp_apply, hsplit, c', smul_apply, sub_apply,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.inl_apply, Prod.snd_sub, Prod.fst_sub,
        smul_eq_mul]
      rw [ha, hex₀]
      field_simp [hκpos.ne']
      ring
    -- Bound `‖c'‖ ≤ 2 * (1 + M)`
    have hc'_norm : ‖c'‖ ≤ 2 * (1 + M) := by
      have hinv : |κ⁻¹| ≤ 2 := by
        rw [abs_inv, abs_of_pos hκpos]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
      have hsub_le : ‖ContinuousLinearMap.snd ℝ F ℝ -
          A.comp ((ContinuousLinearMap.inl ℝ F ℝ).comp (ContinuousLinearMap.fst ℝ F ℝ))‖ ≤ 1 + M := by
        calc _ ≤ ‖ContinuousLinearMap.snd ℝ F ℝ‖ +
              ‖A.comp ((ContinuousLinearMap.inl ℝ F ℝ).comp (ContinuousLinearMap.fst ℝ F ℝ))‖ :=
              norm_sub_le _ _
          _ ≤ 1 + ‖A‖ * (‖ContinuousLinearMap.inl ℝ F ℝ‖ * ‖ContinuousLinearMap.fst ℝ F ℝ‖) := by
              gcongr
              · exact ContinuousLinearMap.norm_snd_le ℝ F ℝ
              · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                  (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
          _ ≤ 1 + M * (1 * 1) := by
              gcongr
              · exact hG'M _ hp₀_Icc
              · exact norm_inl_le_one F
              · exact ContinuousLinearMap.norm_fst_le ℝ F ℝ
          _ = 1 + M := by ring
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hinv hsub_le (norm_nonneg _) (by norm_num)
    -- Differentiate `φ(a) = (a.1, c a)`, `G' ∘ φ`, `b' ∘ c`, `κ(a) = (G' ∘ φ)(0, 1)`, and `L`
    let φ' : F × ℝ →L[ℝ] F × ℝ := (ContinuousLinearMap.fst ℝ F ℝ).prod c'
    have hφ_fd : HasFDerivAt (fun a : F × ℝ => (a.1, c a)) φ' a₀ :=
      hasFDerivAt_fst.prodMk hc_fd
    have hφ'_norm : ‖φ'‖ ≤ 2 * (1 + M) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · calc ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
          _ ≤ 2 * (1 + M) * ‖v‖ := by nlinarith [norm_nonneg v]
      · exact (c'.le_opNorm v).trans (mul_le_mul_of_nonneg_right hc'_norm (norm_nonneg v))
    have hG'φ_fd : HasFDerivAt (fun a : F × ℝ => G' (a.1, c a))
        ((G'' (a₀.1, c a₀)).comp φ') a₀ :=
      (hG'' _ hp₀_Ioo).comp a₀ hφ_fd
    have hG'φ'_norm : ‖(G'' (a₀.1, c a₀)).comp φ'‖ ≤ M * (2 * (1 + M)) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hG''M _ hp₀_Ioo) hφ'_norm (norm_nonneg _) (by positivity))
    -- Derivative of scalar `b'(c a) / G'(a.1, c a)(0, 1)`
    have hb'c_fd : HasFDerivAt (fun a : F × ℝ => b' (c a)) (b'' (c a₀) • c') a₀ :=
      (hb'' (c a₀)).comp_hasFDerivAt a₀ hc_fd
    let ev01 : (F × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : F), (1 : ℝ))
    have hκa_fd : HasFDerivAt (fun a : F × ℝ => G' (a.1, c a) (0, 1))
        (ev01.comp ((G'' (a₀.1, c a₀)).comp φ')) a₀ :=
      ev01.hasFDerivAt.comp a₀ hG'φ_fd
    have hev01_norm : ‖ev01‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
      simpa [ev01, Prod.norm_def] using T.le_opNorm ((0 : F), (1 : ℝ))
    have hscal_fd : HasFDerivAt (fun a : F × ℝ => b' (c a) / G' (a.1, c a) (0, 1))
        (b' (c a₀) • (-(κ ^ 2)⁻¹ • ev01.comp ((G'' (a₀.1, c a₀)).comp φ')) +
          κ⁻¹ • (b'' (c a₀) • c')) a₀ := by
      have hinv_fd : HasFDerivAt (fun a : F × ℝ => (G' (a.1, c a) (0, 1))⁻¹)
          (-(κ ^ 2)⁻¹ • ev01.comp ((G'' (a₀.1, c a₀)).comp φ')) a₀ :=
        (hasDerivAt_inv hκpos.ne').comp_hasFDerivAt a₀ hκa_fd
      have hmul := hb'c_fd.mul hinv_fd
      convert hmul using 1
      ext a; exact div_eq_mul_inv _ _
    -- Derivative of operator `snd - G'(a.1, c a) ∘ inl ∘ fst`
    let pre : F × ℝ →L[ℝ] F × ℝ :=
      (ContinuousLinearMap.inl ℝ F ℝ).comp (ContinuousLinearMap.fst ℝ F ℝ)
    let postComp : (F × ℝ →L[ℝ] ℝ) →L[ℝ] (F × ℝ →L[ℝ] ℝ) :=
      ContinuousLinearMap.compL ℝ (F × ℝ) (F × ℝ) ℝ |>.flip pre
    have hpostComp_norm : ‖postComp‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
      have hpre_norm : ‖pre‖ ≤ 1 :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (by nlinarith [norm_inl_le_one F,
            ContinuousLinearMap.norm_fst_le ℝ F ℝ,
            norm_nonneg (ContinuousLinearMap.inl ℝ F ℝ),
            norm_nonneg (ContinuousLinearMap.fst ℝ F ℝ)])
      calc ‖T.comp pre‖ ≤ ‖T‖ * ‖pre‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hpre_norm (norm_nonneg T)
        _ = 1 * ‖T‖ := by ring
    have hop_fd : HasFDerivAt
        (fun a : F × ℝ => ContinuousLinearMap.snd ℝ F ℝ - (G' (a.1, c a)).comp pre)
        (-(postComp.comp ((G'' (a₀.1, c a₀)).comp φ'))) a₀ := by
      have h1 : HasFDerivAt (fun a : F × ℝ => (G' (a.1, c a)).comp pre)
          (postComp.comp ((G'' (a₀.1, c a₀)).comp φ')) a₀ :=
        postComp.hasFDerivAt.comp a₀ hG'φ_fd
      have h2 := h1.neg.const_add (ContinuousLinearMap.snd ℝ F ℝ)
      convert h2 using 1
    have hL_fd : HasFDerivAt (ClampInv.L G' b' c) _ a₀ := hscal_fd.smul hop_fd
    refine ⟨hL_fd.differentiableAt, ?_⟩
    rw [hL_fd.fderiv]
    -- Bound the operator norm of the product-rule derivative by `K = 100 * M ^ 5` via `opNorm_le_bound`
    have h1_norm : |b' (c a₀) / κ| ≤ 2 * M := by
      rw [abs_div, abs_of_pos hκpos, div_le_iff₀ hκpos]
      have := hb'M (c a₀) hc₀.1
      nlinarith
    have h2_norm : ‖ContinuousLinearMap.snd ℝ F ℝ - A.comp pre‖ ≤ 1 + M := by
      calc _ ≤ ‖ContinuousLinearMap.snd ℝ F ℝ‖ + ‖A.comp pre‖ := norm_sub_le _ _
        _ ≤ 1 + ‖A‖ * (‖ContinuousLinearMap.inl ℝ F ℝ‖ * ‖ContinuousLinearMap.fst ℝ F ℝ‖) := by
            gcongr
            · exact ContinuousLinearMap.norm_snd_le ℝ F ℝ
            · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ 1 + M * (1 * 1) := by
            gcongr
            · exact hG'M _ hp₀_Icc
            · exact norm_inl_le_one F
            · exact ContinuousLinearMap.norm_fst_le ℝ F ℝ
        _ = 1 + M := by ring
    have hκa'_norm : ‖ev01.comp ((G'' (a₀.1, c a₀)).comp φ')‖ ≤ M * (2 * (1 + M)) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by nlinarith [hev01_norm, hG'φ'_norm, norm_nonneg ((G'' (a₀.1, c a₀)).comp φ')])
    have hscal'_norm : ‖b' (c a₀) • (-(κ ^ 2)⁻¹ • ev01.comp ((G'' (a₀.1, c a₀)).comp φ')) +
          κ⁻¹ • (b'' (c a₀) • c')‖
        ≤ 4 * M * (M * (2 * (1 + M))) + 2 * M * (2 * (1 + M)) := by
      have hinv2 : |κ⁻¹| ≤ 2 := by
        rw [abs_inv, abs_of_pos hκpos]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
      have hinv4 : |(κ ^ 2)⁻¹| ≤ 4 := by
        rw [abs_inv, abs_of_pos (sq_pos_of_pos hκpos)]
        exact inv_le_of_inv_le₀ (by norm_num) (by nlinarith)
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
        have h1' : |(κ ^ 2)⁻¹| * ‖ev01.comp ((G'' (a₀.1, c a₀)).comp φ')‖ ≤
            4 * (M * (2 * (1 + M))) :=
          mul_le_mul hinv4 hκa'_norm (norm_nonneg _) (by norm_num)
        have h2' := mul_le_mul (hb'M (c a₀) hc₀.1) h1' (by positivity) (by positivity)
        linarith
      · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        have h1' : |b'' (c a₀)| * ‖c'‖ ≤ M * (2 * (1 + M)) :=
          mul_le_mul (hb''M (c a₀) hc₀.1) hc'_norm (norm_nonneg _) (by positivity)
        have h2' := mul_le_mul hinv2 h1' (by positivity) (by norm_num)
        linarith
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.smulRight_apply]
    refine (norm_add_le _ _).trans ?_
    have hv1 : ‖(b' (c a₀) / κ) • -postComp (((G'' (a₀.1, c a₀)).comp φ') v)‖
        ≤ (2 * M) * (M * (2 * (1 + M))) * ‖v‖ := by
      rw [norm_smul, norm_neg, Real.norm_eq_abs]
      have hgv : ‖((G'' (a₀.1, c a₀)).comp φ') v‖ ≤ M * (2 * (1 + M)) * ‖v‖ :=
        (((G'' (a₀.1, c a₀)).comp φ').le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hG'φ'_norm (norm_nonneg v))
      have hpv : ‖postComp (((G'' (a₀.1, c a₀)).comp φ') v)‖ ≤ M * (2 * (1 + M)) * ‖v‖ :=
        (postComp.le_opNorm _).trans
          ((mul_le_mul hpostComp_norm hgv (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      calc |b' (c a₀) / κ| * ‖postComp (((G'' (a₀.1, c a₀)).comp φ') v)‖
          ≤ (2 * M) * (M * (2 * (1 + M)) * ‖v‖) :=
            mul_le_mul h1_norm hpv (norm_nonneg _) (by positivity)
        _ = (2 * M) * (M * (2 * (1 + M))) * ‖v‖ := by ring
    have hv2 : ‖(b' (c a₀) • (-(κ ^ 2)⁻¹ • ev01.comp ((G'' (a₀.1, c a₀)).comp φ')) +
            κ⁻¹ • (b'' (c a₀) • c')) v •
          (ContinuousLinearMap.snd ℝ F ℝ - A.comp pre)‖
        ≤ (4 * M * (M * (2 * (1 + M))) + 2 * M * (2 * (1 + M))) * (1 + M) * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hsv : |(b' (c a₀) • (-(κ ^ 2)⁻¹ • ev01.comp ((G'' (a₀.1, c a₀)).comp φ')) +
            κ⁻¹ • (b'' (c a₀) • c')) v| ≤
          (4 * M * (M * (2 * (1 + M))) + 2 * M * (2 * (1 + M))) * ‖v‖ := by
        simpa [Real.norm_eq_abs] using
          ((b' (c a₀) • (-(κ ^ 2)⁻¹ • ev01.comp ((G'' (a₀.1, c a₀)).comp φ')) +
            κ⁻¹ • (b'' (c a₀) • c')).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right hscal'_norm (norm_nonneg v))
      calc _ ≤ ((4 * M * (M * (2 * (1 + M))) + 2 * M * (2 * (1 + M))) * ‖v‖) * (1 + M) :=
            mul_le_mul hsv h2_norm (norm_nonneg _) (by positivity)
        _ = (4 * M * (M * (2 * (1 + M))) + 2 * M * (2 * (1 + M))) * (1 + M) * ‖v‖ := by ring
    have hM2 : M ≤ M ^ 2 := by nlinarith
    have hM3 : M ^ 2 ≤ M ^ 3 := by nlinarith
    have hM4 : M ^ 3 ≤ M ^ 4 := by nlinarith
    have hM5 : M ^ 4 ≤ M ^ 5 := by nlinarith
    have hcoeff : (2 * M) * (M * (2 * (1 + M))) +
        (4 * M * (M * (2 * (1 + M))) + 2 * M * (2 * (1 + M))) * (1 + M) ≤ K := by
      dsimp only [K]; nlinarith
    have hsum : ‖(b' (c a₀) / κ) • -postComp (((G'' (a₀.1, c a₀)).comp φ') v)‖ +
        ‖(b' (c a₀) • (-(κ ^ 2)⁻¹ • ev01.comp ((G'' (a₀.1, c a₀)).comp φ')) +
            κ⁻¹ • (b'' (c a₀) • c')) v •
          (ContinuousLinearMap.snd ℝ F ℝ - A.comp pre)‖
        ≤ ((2 * M) * (M * (2 * (1 + M))) +
          (4 * M * (M * (2 * (1 + M))) + 2 * M * (2 * (1 + M))) * (1 + M)) * ‖v‖ := by
      have := add_le_add hv1 hv2
      linarith
    calc _ ≤ ((2 * M) * (M * (2 * (1 + M))) +
          (4 * M * (M * (2 * (1 + M))) + 2 * M * (2 * (1 + M))) * (1 + M)) * ‖v‖ := by
          simpa only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply] using hsum
      _ ≤ K * ‖v‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg v)

end SQG.NearPot
