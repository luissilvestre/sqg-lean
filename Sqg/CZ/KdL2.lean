/-
Category B2a: Uniform `L²(ℝ²)` bound for the cut-off near-field operator `K_d`
(`sqg.tex` §2.1, eq. `(e:riesz)`, first inequality).

Proof architecture (zero `sorry`, standard Lean axioms only):
1. Dilation invariance (`Kd_scale`, `Kd_Lp_scale_reduction`) reduces any `L^p` bound (`p > 0`)
   uniformly in `d > 0` to the unit scale `d = 1`.
2. Elementary square-annulus `L¹` bounds (`setIntegral_inv_max_le`, `setIntegral_inv_max_cube_le`)
   give `Integrable (Gcut ϱ 1)` without polar coordinates.
3. Differentiation under the integral sign gives `Kd ϱ 1 f = (-Gcut ϱ 1 ★ ∂₂ f, Gcut ϱ 1 ★ ∂₁ f)`
   for `f ∈ C¹_c(ℝ²)`.
4. Splitting `Gcut ϱ 1` at radius `r = ‖ξ‖⁻¹` via `ϱ` and applying 1D `Real.fourier_deriv`
   twice along the dominant coordinate proves the uniform multiplier bound
   `‖ξ‖ * ‖𝓕 (GcutC ϱ) ξ‖ ≤ M`.
5. `Real.fourier_mul_convolution_eq`, `Real.fourier_fderiv`, TauCeti's Young inequality
   (`MemLp.memLp_convolution`), and TauCeti's `L¹ ∩ L²` Plancherel theorem
   (`Integrable.eLpNorm_fourier_two_eq`) immediately close `CZ_Kd_L2_bound`.
-/
import Sqg.Skeleton.Strip
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Young

open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal FourierTransform Convolution

noncomputable section

namespace SQG.CZ

/-! ### 1. Dilation scaling of `Gcut`, `nearPotential`, and `Kd` -/

lemma Gcut_scale (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (w : ℝ × ℝ) :
    Gcut ϱ d (d • w) = d⁻¹ * Gcut ϱ 1 w := by
  unfold Gcut
  have h1 : (d • w).1 / d = w.1 := by simp [smul_eq_mul, mul_div_cancel_left₀ _ hd.ne']
  have h2 : (d • w).2 / d = w.2 := by simp [smul_eq_mul, mul_div_cancel_left₀ _ hd.ne']
  have hsq : √((d • w).1 ^ 2 + (d • w).2 ^ 2) = d * √(w.1 ^ 2 + w.2 ^ 2) := by
    have : (d • w).1 ^ 2 + (d • w).2 ^ 2 = d ^ 2 * (w.1 ^ 2 + w.2 ^ 2) := by
      simp [smul_eq_mul]; ring
    rw [this, Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd.le]
  rw [h1, h2, hsq, div_one, div_one]
  ring

lemma integral_comp_smul_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℝ} (hd : 0 < d) (g : ℝ × ℝ → E) :
    ∫ z : ℝ × ℝ, g (d • z) = (d ^ 2)⁻¹ • ∫ z : ℝ × ℝ, g z := by
  have h1 := Measure.integral_comp_smul (μ := (volume : Measure (ℝ × ℝ))) (f := g) d
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  rw [hdim, abs_of_pos (inv_pos.2 (sq_pos_of_pos hd))] at h1
  simpa [smul_eq_mul] using h1

lemma nearPotential_scale (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    nearPotential ϱ d f (d • x) = d * nearPotential ϱ 1 (fun w => f (d • w)) x := by
  unfold nearPotential
  have hsub := integral_comp_smul_prod hd (fun z' => Gcut ϱ d (d • x - z') * f z')
  have hmul : ∫ z' : ℝ × ℝ, Gcut ϱ d (d • x - z') * f z' =
      d ^ 2 * ∫ w : ℝ × ℝ, Gcut ϱ d (d • x - d • w) * f (d • w) := by
    rw [hsub, smul_eq_mul]
    field_simp
  rw [hmul]
  have hcongr : (fun w : ℝ × ℝ => Gcut ϱ d (d • x - d • w) * f (d • w)) =
      fun w => d⁻¹ * (Gcut ϱ 1 (x - w) * f (d • w)) := by
    funext w
    rw [← smul_sub, Gcut_scale ϱ hd (x - w)]
    ring
  rw [hcongr, integral_const_mul]
  field_simp

lemma Kd_scale (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    Kd ϱ d f (d • x) = Kd ϱ 1 (fun w => f (d • w)) x := by
  set g : ℝ × ℝ → ℝ := fun w => f (d • w)
  have hfun : (fun y : ℝ × ℝ => nearPotential ϱ d f (d • y)) =
      fun y => d * nearPotential ϱ 1 g y :=
    funext (nearPotential_scale ϱ hd f)
  have hfderiv : fderiv ℝ (nearPotential ϱ d f) (d • x) =
      fderiv ℝ (nearPotential ϱ 1 g) x := by
    by_cases hdiff : DifferentiableAt ℝ (nearPotential ϱ 1 g) x
    · have h1 : HasFDerivAt (fun y : ℝ × ℝ => nearPotential ϱ d f (d • y))
          (d • fderiv ℝ (nearPotential ϱ 1 g) x) x := by
        rw [hfun]
        exact hdiff.hasFDerivAt.const_mul d
      have hcomp : HasFDerivAt (fun y : ℝ × ℝ => d • y) (d • ContinuousLinearMap.id ℝ (ℝ × ℝ)) x :=
        (hasFDerivAt_id x).const_smul d
      have h2 : DifferentiableAt ℝ (nearPotential ϱ d f) (d • x) := by
        have heq : nearPotential ϱ d f =
            (fun y => nearPotential ϱ d f (d • y)) ∘ (fun y => d⁻¹ • y) := by
          funext z; simp [Function.comp, smul_smul, mul_inv_cancel₀ hd.ne']
        rw [heq]
        have hd1 : DifferentiableAt ℝ (fun y : ℝ × ℝ => nearPotential ϱ d f (d • y)) (d⁻¹ • (d • x)) := by
          simpa [smul_smul, inv_mul_cancel₀ hd.ne'] using h1.differentiableAt
        exact hd1.comp (d • x) (differentiableAt_id.const_smul d⁻¹)
      have h3 : HasFDerivAt (fun y : ℝ × ℝ => nearPotential ϱ d f (d • y))
          ((fderiv ℝ (nearPotential ϱ d f) (d • x)).comp (d • ContinuousLinearMap.id ℝ (ℝ × ℝ))) x :=
        h2.hasFDerivAt.comp x hcomp
      have heq := h1.unique h3
      refine ContinuousLinearMap.ext fun v => ?_
      have hv := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L v) heq
      simp [smul_eq_mul] at hv
      exact (hv.resolve_right hd.ne').symm
    · have hnd : ¬ DifferentiableAt ℝ (nearPotential ϱ d f) (d • x) := by
        intro hdiff2
        apply hdiff
        have hcomp : DifferentiableAt ℝ (fun y : ℝ × ℝ => nearPotential ϱ d f (d • y)) x :=
          hdiff2.comp x (differentiableAt_id.const_smul d)
        rw [hfun] at hcomp
        have : nearPotential ϱ 1 g = fun y => d⁻¹ * (d * nearPotential ϱ 1 g y) := by
          funext y; field_simp
        rw [this]
        exact hcomp.const_mul d⁻¹
      rw [fderiv_zero_of_not_differentiableAt hdiff, fderiv_zero_of_not_differentiableAt hnd]
  unfold Kd
  rw [hfderiv]

/-- General scaling reduction: any uniform `L^p` bound for `Kd ϱ 1` on `C¹_c(ℝ²)` implies the
same bound for `Kd ϱ d` with the exact same constant for every `d > 0`. -/
theorem Kd_Lp_of_unit (ϱ : GevreyBump) {p C : ℝ}
    (h1 : ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      Integrable (fun z => ‖Kd ϱ 1 g z‖ ^ p) ∧
      ∫ z, ‖Kd ϱ 1 g z‖ ^ p ≤ C * ∫ z, |g z| ^ p)
    {d : ℝ} (hd : 0 < d) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) :
    Integrable (fun z => ‖Kd ϱ d f z‖ ^ p) ∧
    ∫ z, ‖Kd ϱ d f z‖ ^ p ≤ C * ∫ z, |f z| ^ p := by
  set g : ℝ × ℝ → ℝ := fun w => f (d • w)
  have hg_cd : ContDiff ℝ 1 g := hf.comp (contDiff_id.const_smul d)
  have hg_supp : HasCompactSupport g := by
    let hsm : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := Homeomorph.smul (Units.mk0 d hd.ne')
    exact hsupp.comp_homeomorph hsm
  obtain ⟨hint1, hbd1⟩ := h1 g hg_cd hg_supp
  have hcomp_eq : (fun w : ℝ × ℝ => ‖Kd ϱ d f (d • w)‖ ^ p) = fun w => ‖Kd ϱ 1 g w‖ ^ p := by
    funext w; rw [Kd_scale ϱ hd f w]
  have hint_d : Integrable (fun z : ℝ × ℝ => ‖Kd ϱ d f z‖ ^ p) := by
    have h := (integrable_comp_smul_iff (μ := (volume : Measure (ℝ × ℝ)))
      (f := fun z : ℝ × ℝ => ‖Kd ϱ d f z‖ ^ p) hd.ne').mp
    rw [hcomp_eq] at h
    exact h hint1
  refine ⟨hint_d, ?_⟩
  have hI1 : ∫ z : ℝ × ℝ, ‖Kd ϱ d f z‖ ^ p = d ^ 2 * ∫ w : ℝ × ℝ, ‖Kd ϱ 1 g w‖ ^ p := by
    have h := integral_comp_smul_prod hd (fun z : ℝ × ℝ => ‖Kd ϱ d f z‖ ^ p)
    rw [hcomp_eq, smul_eq_mul] at h
    field_simp [hd.ne'] at h ⊢
    linarith
  have hI2 : ∫ z : ℝ × ℝ, |f z| ^ p = d ^ 2 * ∫ w : ℝ × ℝ, |g w| ^ p := by
    have h := integral_comp_smul_prod hd (fun z : ℝ × ℝ => |f z| ^ p)
    rw [smul_eq_mul] at h
    field_simp [hd.ne'] at h ⊢
    linarith
  rw [hI1, hI2]
  have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
  calc d ^ 2 * ∫ w, ‖Kd ϱ 1 g w‖ ^ p
      ≤ d ^ 2 * (C * ∫ w, |g w| ^ p) := mul_le_mul_of_nonneg_left hbd1 hd2
    _ = C * (d ^ 2 * ∫ w, |g w| ^ p) := by ring

/-! ### 2. Elementary square-annulus `L¹` bounds and integrability of `Gcut ϱ 1` -/

lemma lintegral_inv_max_on_box {a : ℝ} (ha : 0 < a) :
    ∫⁻ z : ℝ × ℝ in Icc (-a) a ×ˢ Icc (-a) a, ENNReal.ofReal (‖z‖⁻¹) ≤ ENNReal.ofReal (8 * a) := by
  have hle : ∀ z : ℝ × ℝ, ENNReal.ofReal (‖z‖⁻¹) ≤
      Set.indicator {z : ℝ × ℝ | |z.2| ≤ |z.1|} (fun z => ENNReal.ofReal (|z.1|⁻¹)) z +
      Set.indicator {z : ℝ × ℝ | |z.1| ≤ |z.2|} (fun z => ENNReal.ofReal (|z.2|⁻¹)) z := by
    intro z
    rcases le_total |z.2| |z.1| with h | h
    · have hnorm : ‖z‖ = |z.1| := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_eq_left h]
      rw [hnorm, Set.indicator_of_mem (s := {z : ℝ × ℝ | |z.2| ≤ |z.1|}) h]
      exact le_self_add
    · have hnorm : ‖z‖ = |z.2| := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_eq_right h]
      rw [hnorm, Set.indicator_of_mem (s := {z : ℝ × ℝ | |z.1| ≤ |z.2|}) h]
      exact le_add_self
  have h1 : MeasurableSet {z : ℝ × ℝ | |z.2| ≤ |z.1|} :=
    measurableSet_le (continuous_snd.abs.measurable) (continuous_fst.abs.measurable)
  have h2 : MeasurableSet {z : ℝ × ℝ | |z.1| ≤ |z.2|} :=
    measurableSet_le (continuous_fst.abs.measurable) (continuous_snd.abs.measurable)
  have hm1 : Measurable (Set.indicator {z : ℝ × ℝ | |z.2| ≤ |z.1|}
      (fun z => ENNReal.ofReal (|z.1|⁻¹))) :=
    (ENNReal.continuous_ofReal.measurable.comp (continuous_fst.abs.measurable.inv)).indicator h1
  have hm2 : Measurable (Set.indicator {z : ℝ × ℝ | |z.1| ≤ |z.2|}
      (fun z => ENNReal.ofReal (|z.2|⁻¹))) :=
    (ENNReal.continuous_ofReal.measurable.comp (continuous_snd.abs.measurable.inv)).indicator h2
  refine (setLIntegral_mono' (measurableSet_Icc.prod measurableSet_Icc)
    (fun z _ => hle z)).trans ?_
  rw [lintegral_add_left hm1]
  have hbox1 : ∫⁻ z : ℝ × ℝ in Icc (-a) a ×ˢ Icc (-a) a,
      Set.indicator {z : ℝ × ℝ | |z.2| ≤ |z.1|} (fun z => ENNReal.ofReal (|z.1|⁻¹)) z ≤
      ENNReal.ofReal (4 * a) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ hm1.aemeasurable]
    have hinner : ∀ x : ℝ, ∫⁻ y in Icc (-a) a,
        Set.indicator {z : ℝ × ℝ | |z.2| ≤ |z.1|} (fun z => ENNReal.ofReal (|z.1|⁻¹)) (x, y) ≤
        ENNReal.ofReal 2 := by
      intro x
      by_cases hx : x = 0
      · subst hx
        have hzero : ∫⁻ y in Icc (-a) a,
            Set.indicator {z : ℝ × ℝ | |z.2| ≤ |z.1|} (fun z => ENNReal.ofReal (|z.1|⁻¹)) (0, y) = 0 := by
          refine lintegral_eq_zero_iff (by fun_prop) |>.2 (Eventually.of_forall fun y => ?_)
          by_cases hy : |y| ≤ |(0 : ℝ)|
          · simp [Set.indicator_of_mem (show ((0 : ℝ), y) ∈ {z : ℝ × ℝ | |z.2| ≤ |z.1|} from hy)]
          · simp [Set.indicator_of_notMem (show ((0 : ℝ), y) ∉ {z : ℝ × ℝ | |z.2| ≤ |z.1|} from hy)]
        rw [hzero]; exact zero_le
      · have hxpos : 0 < |x| := abs_pos.2 hx
        calc ∫⁻ y in Icc (-a) a,
              Set.indicator {z : ℝ × ℝ | |z.2| ≤ |z.1|} (fun z => ENNReal.ofReal (|z.1|⁻¹)) (x, y)
            ≤ ∫⁻ y : ℝ, Set.indicator (Icc (-|x|) |x|) (fun _ => ENNReal.ofReal (|x|⁻¹)) y := by
              refine (setLIntegral_le_lintegral _ _).trans ?_
              refine lintegral_mono fun y => ?_
              by_cases hy : |y| ≤ |x|
              · have hm : (x, y) ∈ {z : ℝ × ℝ | |z.2| ≤ |z.1|} := hy
                have hy' : y ∈ Icc (-|x|) |x| := abs_le.1 hy
                rw [Set.indicator_of_mem hm, Set.indicator_of_mem hy']
              · have hm : (x, y) ∉ {z : ℝ × ℝ | |z.2| ≤ |z.1|} := hy
                have hy' : y ∉ Icc (-|x|) |x| := fun h => hy (abs_le.2 h)
                rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hy']
          _ = ENNReal.ofReal (|x|⁻¹) * volume (Icc (-|x|) |x|) := by
              rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
          _ = ENNReal.ofReal 2 := by
              rw [Real.volume_Icc, sub_neg_eq_add, ← two_mul,
                ← ENNReal.ofReal_mul (inv_nonneg.2 hxpos.le)]
              congr 1; field_simp
    calc ∫⁻ x in Icc (-a) a, ∫⁻ y in Icc (-a) a,
          Set.indicator {z : ℝ × ℝ | |z.2| ≤ |z.1|} (fun z => ENNReal.ofReal (|z.1|⁻¹)) (x, y)
        ≤ ∫⁻ _ in Icc (-a) a, ENNReal.ofReal 2 := setLIntegral_mono' measurableSet_Icc (fun x _ => hinner x)
      _ = ENNReal.ofReal 2 * volume (Icc (-a) a) := setLIntegral_const (Icc (-a) a) (ENNReal.ofReal 2)
      _ = ENNReal.ofReal (4 * a) := by
          rw [Real.volume_Icc, sub_neg_eq_add, ← two_mul, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  have hbox2 : ∫⁻ z : ℝ × ℝ in Icc (-a) a ×ˢ Icc (-a) a,
      Set.indicator {z : ℝ × ℝ | |z.1| ≤ |z.2|} (fun z => ENNReal.ofReal (|z.2|⁻¹)) z ≤
      ENNReal.ofReal (4 * a) := by
    have hswap := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).lintegral_comp_emb MeasurableEquiv.prodComm.measurableEmbedding
    have hpre : Prod.swap ⁻¹' (Icc (-a) a ×ˢ Icc (-a) a) = Icc (-a) a ×ˢ Icc (-a) a := by
      ext ⟨x, y⟩; simp [and_comm]
    have hcomp := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).setLIntegral_comp_preimage_emb
      MeasurableEquiv.prodComm.measurableEmbedding
      (Set.indicator {z : ℝ × ℝ | |z.1| ≤ |z.2|} (fun z => ENNReal.ofReal (|z.2|⁻¹)))
      (Icc (-a) a ×ˢ Icc (-a) a)
    rw [hpre] at hcomp
    rw [← Measure.volume_eq_prod] at hcomp
    rw [← hcomp]
    convert hbox1 using 2
    ext ⟨x, y⟩
    by_cases h : |y| ≤ |x| <;> simp [h]
  calc _ ≤ ENNReal.ofReal (4 * a) + ENNReal.ofReal (4 * a) := add_le_add hbox1 hbox2
    _ = ENNReal.ofReal (8 * a) := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

lemma lintegral_inv_max_cube_on_annulus {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∫⁻ z : ℝ × ℝ in {z : ℝ × ℝ | a ≤ ‖z‖ ∧ ‖z‖ ≤ 1}, ENNReal.ofReal (‖z‖ ^ (3 : ℕ))⁻¹ ≤
      ENNReal.ofReal (8 / a) := by
  set S : Set (ℝ × ℝ) := {z | a ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hle : ∀ z ∈ S, ENNReal.ofReal ((‖z‖ ^ (3 : ℕ))⁻¹) ≤
      Set.indicator {z : ℝ × ℝ | a ≤ |z.1| ∧ |z.1| ≤ 1 ∧ |z.2| ≤ |z.1|}
        (fun z => ENNReal.ofReal ((|z.1| ^ (3 : ℕ))⁻¹)) z +
      Set.indicator {z : ℝ × ℝ | a ≤ |z.2| ∧ |z.2| ≤ 1 ∧ |z.1| ≤ |z.2|}
        (fun z => ENNReal.ofReal ((|z.2| ^ (3 : ℕ))⁻¹)) z := by
    intro z hz
    rcases le_total |z.2| |z.1| with h | h
    · have hnorm : ‖z‖ = |z.1| := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_eq_left h]
      have hm : z ∈ {z : ℝ × ℝ | a ≤ |z.1| ∧ |z.1| ≤ 1 ∧ |z.2| ≤ |z.1|} :=
        ⟨hnorm ▸ hz.1, hnorm ▸ hz.2, h⟩
      rw [hnorm, Set.indicator_of_mem hm]
      exact le_self_add
    · have hnorm : ‖z‖ = |z.2| := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_eq_right h]
      have hm : z ∈ {z : ℝ × ℝ | a ≤ |z.2| ∧ |z.2| ≤ 1 ∧ |z.1| ≤ |z.2|} :=
        ⟨hnorm ▸ hz.1, hnorm ▸ hz.2, h⟩
      rw [hnorm, Set.indicator_of_mem hm]
      exact le_add_self
  have hA1 : MeasurableSet {z : ℝ × ℝ | a ≤ |z.1| ∧ |z.1| ≤ 1 ∧ |z.2| ≤ |z.1|} :=
    (measurableSet_le measurable_const continuous_fst.abs.measurable).inter
      ((measurableSet_le continuous_fst.abs.measurable measurable_const).inter
        (measurableSet_le continuous_snd.abs.measurable continuous_fst.abs.measurable))
  have hA2 : MeasurableSet {z : ℝ × ℝ | a ≤ |z.2| ∧ |z.2| ≤ 1 ∧ |z.1| ≤ |z.2|} :=
    (measurableSet_le measurable_const continuous_snd.abs.measurable).inter
      ((measurableSet_le continuous_snd.abs.measurable measurable_const).inter
        (measurableSet_le continuous_fst.abs.measurable continuous_snd.abs.measurable))
  have hm1 : Measurable (Set.indicator {z : ℝ × ℝ | a ≤ |z.1| ∧ |z.1| ≤ 1 ∧ |z.2| ≤ |z.1|}
      (fun z => ENNReal.ofReal ((|z.1| ^ (3 : ℕ))⁻¹))) :=
    (ENNReal.continuous_ofReal.measurable.comp
      ((continuous_fst.abs.measurable.pow_const 3).inv)).indicator hA1
  have hm2 : Measurable (Set.indicator {z : ℝ × ℝ | a ≤ |z.2| ∧ |z.2| ≤ 1 ∧ |z.1| ≤ |z.2|}
      (fun z => ENNReal.ofReal ((|z.2| ^ (3 : ℕ))⁻¹))) :=
    (ENNReal.continuous_ofReal.measurable.comp
      ((continuous_snd.abs.measurable.pow_const 3).inv)).indicator hA2
  refine (setLIntegral_mono' hS hle).trans ?_
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [lintegral_add_left hm1]
  have hpart1 : ∫⁻ z : ℝ × ℝ,
      Set.indicator {z : ℝ × ℝ | a ≤ |z.1| ∧ |z.1| ≤ 1 ∧ |z.2| ≤ |z.1|}
        (fun z => ENNReal.ofReal ((|z.1| ^ (3 : ℕ))⁻¹)) z ≤ ENNReal.ofReal (4 / a) := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hm1.aemeasurable]
    have hinner : ∀ x : ℝ, ∫⁻ y : ℝ,
        Set.indicator {z : ℝ × ℝ | a ≤ |z.1| ∧ |z.1| ≤ 1 ∧ |z.2| ≤ |z.1|}
          (fun z => ENNReal.ofReal ((|z.1| ^ (3 : ℕ))⁻¹)) (x, y) =
        Set.indicator {x : ℝ | a ≤ |x| ∧ |x| ≤ 1} (fun x => ENNReal.ofReal (2 / |x| ^ 2)) x := by
      intro x
      by_cases hx : a ≤ |x| ∧ |x| ≤ 1
      · have hxpos : 0 < |x| := ha.trans_le hx.1
        rw [Set.indicator_of_mem hx]
        have heq : (fun y : ℝ => Set.indicator {z : ℝ × ℝ | a ≤ |z.1| ∧ |z.1| ≤ 1 ∧ |z.2| ≤ |z.1|}
            (fun z => ENNReal.ofReal ((|z.1| ^ (3 : ℕ))⁻¹)) (x, y)) =
            Set.indicator (Icc (-|x|) |x|) (fun _ => ENNReal.ofReal ((|x| ^ (3 : ℕ))⁻¹)) := by
          funext y
          by_cases hy : |y| ≤ |x|
          · have hy' : y ∈ Icc (-|x|) |x| := abs_le.1 hy
            have hm : (x, y) ∈ {z : ℝ × ℝ | a ≤ |z.1| ∧ |z.1| ≤ 1 ∧ |z.2| ≤ |z.1|} :=
              ⟨hx.1, hx.2, hy⟩
            simp [Set.indicator_of_mem hm, Set.indicator_of_mem hy']
          · have hy' : y ∉ Icc (-|x|) |x| := fun h => hy (abs_le.2 h)
            have hnot : (x, y) ∉ {z : ℝ × ℝ | a ≤ |z.1| ∧ |z.1| ≤ 1 ∧ |z.2| ≤ |z.1|} := fun h => hy h.2.2
            simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hy']
        rw [heq, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
          sub_neg_eq_add, ← two_mul, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp
      · rw [Set.indicator_of_notMem hx]
        have heq : (fun y : ℝ => Set.indicator {z : ℝ × ℝ | a ≤ |z.1| ∧ |z.1| ≤ 1 ∧ |z.2| ≤ |z.1|}
            (fun z => ENNReal.ofReal ((|z.1| ^ (3 : ℕ))⁻¹)) (x, y)) = 0 := by
          funext y
          have hnot : (x, y) ∉ {z : ℝ × ℝ | a ≤ |z.1| ∧ |z.1| ≤ 1 ∧ |z.2| ≤ |z.1|} :=
            fun h => hx ⟨h.1, h.2.1⟩
          simp [Set.indicator_of_notMem hnot]
        rw [heq]; exact lintegral_zero
    simp_rw [hinner]
    have hsplit : {x : ℝ | a ≤ |x| ∧ |x| ≤ 1} = Icc a 1 ∪ Icc (-1) (-a) := by
      ext x
      simp only [mem_ofPred_eq, mem_union, mem_Icc]
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]; constructor
        · intro h; left; exact h
        · rintro (h | h); exact h; linarith
      · rw [abs_of_neg hx]; constructor
        · intro h; right; constructor <;> linarith
        · rintro (h | h); linarith; constructor <;> linarith
    have hIpos : ∫⁻ x in Icc a 1, ENNReal.ofReal (2 / |x| ^ 2) = ENNReal.ofReal (2 * (a⁻¹ - 1)) := by
      have hcongr : ∀ x ∈ Icc a 1, ENNReal.ofReal (2 / |x| ^ 2) = ENNReal.ofReal (2 * x ^ (-2 : ℤ)) := by
        intro x hx
        have hxp : 0 < x := ha.trans_le hx.1
        rw [abs_of_pos hxp, zpow_neg, zpow_ofNat, div_eq_mul_inv]
      rw [setLIntegral_congr_fun measurableSet_Icc hcongr]
      have hint : IntegrableOn (fun x : ℝ => 2 * x ^ (-2 : ℤ)) (Icc a 1) := by
        refine ContinuousOn.integrableOn_Icc ?_
        intro x hx
        have hxp : x ≠ 0 := (ha.trans_le hx.1).ne'
        exact (continuousAt_const.mul (continuousAt_zpow₀ x (-2) (Or.inl hxp))).continuousWithinAt
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Icc fun x hx => by
          have hxp : 0 < x := ha.trans_le hx.1
          positivity)]
      congr 1
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha1,
        intervalIntegral.integral_const_mul]
      have hftc : ∫ x in a..1, x ^ (-2 : ℤ) = (1 ^ (-1 : ℤ) - a ^ (-1 : ℤ)) / (-2 + 1 : ℝ) := by
        have h0 : (0 : ℝ) ∉ uIcc a 1 := by
          rw [uIcc_of_le ha1]; intro h; linarith [h.1]
        have h := integral_zpow (a := a) (b := 1) (n := -2) (Or.inr ⟨by norm_num, h0⟩)
        simpa using h
      rw [hftc]
      simp
      ring
    have hIneg : ∫⁻ x in Icc (-1) (-a), ENNReal.ofReal (2 / |x| ^ 2) = ENNReal.ofReal (2 * (a⁻¹ - 1)) := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : Neg.neg ⁻¹' Icc (-1) (-a) = Icc a 1 := by
        ext x; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      have h := hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun x => ENNReal.ofReal (2 / |x| ^ 2)) (Icc (-1) (-a))
      rw [hpre] at h
      rw [← h]
      convert hIpos using 2
      ext x
      simp [abs_neg]
    have hmeas_set : MeasurableSet {x : ℝ | a ≤ |x| ∧ |x| ≤ 1} :=
      (measurableSet_le measurable_const continuous_abs.measurable).inter
        (measurableSet_le continuous_abs.measurable measurable_const)
    rw [lintegral_indicator hmeas_set, hsplit]
    calc ∫⁻ x in Icc a 1 ∪ Icc (-1) (-a), ENNReal.ofReal (2 / |x| ^ 2)
        ≤ (∫⁻ x in Icc a 1, ENNReal.ofReal (2 / |x| ^ 2)) +
          ∫⁻ x in Icc (-1) (-a), ENNReal.ofReal (2 / |x| ^ 2) := lintegral_union_le _ _ _
      _ = ENNReal.ofReal (2 * (a⁻¹ - 1)) + ENNReal.ofReal (2 * (a⁻¹ - 1)) := by rw [hIpos, hIneg]
      _ ≤ ENNReal.ofReal (4 / a) := by
          have ha_inv : 1 ≤ a⁻¹ := one_le_inv₀ ha |>.2 ha1
          rw [← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
          apply ENNReal.ofReal_le_ofReal
          rw [div_eq_mul_inv]; linarith
  have hpart2 : ∫⁻ z : ℝ × ℝ,
      Set.indicator {z : ℝ × ℝ | a ≤ |z.2| ∧ |z.2| ≤ 1 ∧ |z.1| ≤ |z.2|}
        (fun z => ENNReal.ofReal ((|z.2| ^ (3 : ℕ))⁻¹)) z ≤ ENNReal.ofReal (4 / a) := by
    have h := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).lintegral_comp_emb MeasurableEquiv.prodComm.measurableEmbedding
      (Set.indicator {z : ℝ × ℝ | a ≤ |z.2| ∧ |z.2| ≤ 1 ∧ |z.1| ≤ |z.2|}
        (fun z => ENNReal.ofReal ((|z.2| ^ (3 : ℕ))⁻¹)))
    rw [← Measure.volume_eq_prod] at h
    rw [← h]
    convert hpart1 using 2
    ext ⟨x, y⟩
    by_cases h1 : a ≤ |x| ∧ |x| ≤ 1 ∧ |y| ≤ |x|
    · have hm1 : (y, x) ∈ {z : ℝ × ℝ | a ≤ |z.2| ∧ |z.2| ≤ 1 ∧ |z.1| ≤ |z.2|} := h1
      have hm2 : (x, y) ∈ {z : ℝ × ℝ | a ≤ |z.1| ∧ |z.1| ≤ 1 ∧ |z.2| ≤ |z.1|} := h1
      simp [Prod.swap, Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
    · have hm1 : (y, x) ∉ {z : ℝ × ℝ | a ≤ |z.2| ∧ |z.2| ≤ 1 ∧ |z.1| ≤ |z.2|} := h1
      have hm2 : (x, y) ∉ {z : ℝ × ℝ | a ≤ |z.1| ∧ |z.1| ≤ 1 ∧ |z.2| ≤ |z.1|} := h1
      simp [Prod.swap, Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
  calc _ ≤ ENNReal.ofReal (4 / a) + ENNReal.ofReal (4 / a) := add_le_add hpart1 hpart2
    _ = ENNReal.ofReal (8 / a) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

lemma Gcut_nonneg (ϱ : GevreyBump) (d : ℝ) (z : ℝ × ℝ) : 0 ≤ Gcut ϱ d z := by
  unfold Gcut
  have h1 := (ϱ.range (z.1 / d)).1
  have h2 := (ϱ.range (z.2 / d)).1
  positivity

lemma Gcut_one_eq_zero_of_gt_one (ϱ : GevreyBump) {z : ℝ × ℝ} (hz : 1 < ‖z‖) :
    Gcut ϱ 1 z = 0 := by
  obtain ⟨r, hr, hsupp⟩ := ϱ.support
  unfold Gcut
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lt_max_iff] at hz
  rcases hz with h1 | h2
  · rw [div_one, div_one, hsupp _ (hr.le.trans h1.le)]; simp
  · rw [div_one, div_one, hsupp _ (hr.le.trans h2.le)]; simp

lemma Gcut_one_le_inv_norm (ϱ : GevreyBump) (z : ℝ × ℝ) :
    Gcut ϱ 1 z ≤ (2 * π)⁻¹ * ‖z‖⁻¹ := by
  by_cases hz : z = 0
  · subst hz; simp [Gcut]
  unfold Gcut
  have h1 := (ϱ.range (z.1 / 1)).2
  have h2 := (ϱ.range (z.2 / 1)).2
  have h1' := (ϱ.range (z.1 / 1)).1
  have h2' := (ϱ.range (z.2 / 1)).1
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hle_sqrt : ‖z‖ ≤ √(z.1 ^ 2 + z.2 ^ 2) := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le ?_ ?_
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1])
  have hprod_le : ϱ.toFun (z.1 / 1) * ϱ.toFun (z.2 / 1) ≤ 1 := by nlinarith
  have hden_pos : 0 < 2 * π * ‖z‖ := by positivity
  calc ϱ.toFun (z.1 / 1) * ϱ.toFun (z.2 / 1) / (2 * π * √(z.1 ^ 2 + z.2 ^ 2))
      ≤ 1 / (2 * π * √(z.1 ^ 2 + z.2 ^ 2)) := by gcongr
    _ ≤ 1 / (2 * π * ‖z‖) := by gcongr
    _ = (2 * π)⁻¹ * ‖z‖⁻¹ := by field_simp

lemma measurable_Gcut (ϱ : GevreyBump) (d : ℝ) : Measurable (Gcut ϱ d) := by
  unfold Gcut
  have h1 : Measurable fun z : ℝ × ℝ => ϱ.toFun (z.1 / d) :=
    ϱ.smooth.continuous.measurable.comp (continuous_fst.measurable.div_const d)
  have h2 : Measurable fun z : ℝ × ℝ => ϱ.toFun (z.2 / d) :=
    ϱ.smooth.continuous.measurable.comp (continuous_snd.measurable.div_const d)
  have h3 : Measurable fun z : ℝ × ℝ => 2 * π * √(z.1 ^ 2 + z.2 ^ 2) := by fun_prop
  exact (h1.mul h2).div h3

lemma integrable_Gcut_one (ϱ : GevreyBump) : Integrable (Gcut ϱ 1) := by
  refine ⟨(measurable_Gcut ϱ 1).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  simp_rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
  set B : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1
  have hzero : ∀ z ∉ B, ENNReal.ofReal ‖Gcut ϱ 1 z‖ = 0 := by
    intro z hz
    have hgt : 1 < ‖z‖ := by
      by_contra hle
      push Not at hle
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hle
      exact hz ⟨abs_le.1 hle.1, abs_le.1 hle.2⟩
    simp [Gcut_one_eq_zero_of_gt_one ϱ hgt]
  calc ∫⁻ z, ENNReal.ofReal ‖Gcut ϱ 1 z‖
      = ∫⁻ z in B, ENNReal.ofReal ‖Gcut ϱ 1 z‖ := by
        rw [← lintegral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
        refine lintegral_congr fun z => ?_
        by_cases hz : z ∈ B
        · rw [Set.indicator_of_mem hz]
        · rw [Set.indicator_of_notMem hz, hzero z hz]
    _ ≤ ∫⁻ z in B, ENNReal.ofReal ((2 * π)⁻¹ * ‖z‖⁻¹) := by
        refine setLIntegral_mono' (measurableSet_Icc.prod measurableSet_Icc) fun z _ => ?_
        apply ENNReal.ofReal_le_ofReal
        rw [Real.norm_of_nonneg (Gcut_nonneg ϱ 1 z)]
        exact Gcut_one_le_inv_norm ϱ z
    _ = ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ z in B, ENNReal.ofReal (‖z‖⁻¹) := by
        simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹)]
        exact lintegral_const_mul _ (ENNReal.continuous_ofReal.measurable.comp continuous_norm.measurable.inv)
    _ ≤ ENNReal.ofReal (2 * π)⁻¹ * ENNReal.ofReal (8 * 1) := by
        gcongr; exact lintegral_inv_max_on_box one_pos
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma setIntegral_Gcut_one_box_le (ϱ : GevreyBump) {a : ℝ} (ha : 0 < a) :
    ∫ z in Icc (-a) a ×ˢ Icc (-a) a, |Gcut ϱ 1 z| ≤ 4 * a / π := by
  set B : Set (ℝ × ℝ) := Icc (-a) a ×ˢ Icc (-a) a
  have hint : IntegrableOn (fun z => |Gcut ϱ 1 z|) B :=
    (integrable_Gcut_one ϱ).norm.integrableOn
  rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * a / π)]
  rw [← ENNReal.toReal_ofReal (setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc)
    fun z _ => abs_nonneg _)]
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => abs_nonneg _)]
  calc ∫⁻ z in B, ENNReal.ofReal |Gcut ϱ 1 z|
      ≤ ∫⁻ z in B, ENNReal.ofReal ((2 * π)⁻¹ * ‖z‖⁻¹) := by
        refine setLIntegral_mono' (measurableSet_Icc.prod measurableSet_Icc) fun z _ => ?_
        apply ENNReal.ofReal_le_ofReal
        rw [abs_of_nonneg (Gcut_nonneg ϱ 1 z)]
        exact Gcut_one_le_inv_norm ϱ z
    _ = ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ z in B, ENNReal.ofReal (‖z‖⁻¹) := by
        simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹)]
        exact lintegral_const_mul _ (ENNReal.continuous_ofReal.measurable.comp continuous_norm.measurable.inv)
    _ ≤ ENNReal.ofReal (2 * π)⁻¹ * ENNReal.ofReal (8 * a) := by
        gcongr; exact lintegral_inv_max_on_box ha
    _ = ENNReal.ofReal (4 * a / π) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-! ### 3. Differentiation under the integral sign for `nearPotential ϱ 1` -/

lemma nearPotential_eq_sub (ϱ : GevreyBump) (d : ℝ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    nearPotential ϱ d f z = ∫ y : ℝ × ℝ, Gcut ϱ d y * f (z - y) := by
  unfold nearPotential
  simpa using MeasureTheory.integral_sub_left_eq_self (fun y => Gcut ϱ d y * f (z - y)) volume z

lemma hasFDerivAt_nearPotential_one (ϱ : GevreyBump) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) (z : ℝ × ℝ) :
    HasFDerivAt (nearPotential ϱ 1 f)
      (∫ y : ℝ × ℝ, Gcut ϱ 1 y • fderiv ℝ f (z - y)) z := by
  have hf_cont : Continuous f := hf.continuous
  have hf'_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hsupp' : HasCompactSupport (fderiv ℝ f) := hsupp.fderiv ℝ
  obtain ⟨M0, hM0⟩ := hf_cont.bounded_above_of_compact_support hsupp
  obtain ⟨M1, hM1⟩ := hf'_cont.bounded_above_of_compact_support hsupp'
  set M1' : ℝ := max M1 0
  have hM1' : ∀ w, ‖fderiv ℝ f w‖ ≤ M1' := fun w => (hM1 w).trans (le_max_left _ _)
  have hG := integrable_Gcut_one ϱ
  have hfun : nearPotential ϱ 1 f = fun x => ∫ y : ℝ × ℝ, Gcut ϱ 1 y * f (x - y) :=
    funext (nearPotential_eq_sub ϱ 1 f)
  rw [hfun]
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℝ) (μ := (volume : Measure (ℝ × ℝ))) (s := Metric.ball z 1)
    (F := fun x y => Gcut ϱ 1 y * f (x - y))
    (F' := fun x y => Gcut ϱ 1 y • fderiv ℝ f (x - y))
    (bound := fun y => M1' * ‖Gcut ϱ 1 y‖)
    (Metric.ball_mem_nhds z one_pos)
    (Eventually.of_forall fun x =>
      (hG.aestronglyMeasurable).mul
        ((hf_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable))
    (by
      refine (hG.norm.const_mul (max M0 0)).mono'
        (hG.aestronglyMeasurable.mul
          ((hf_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)) ?_
      refine Eventually.of_forall fun y => ?_
      rw [norm_mul]
      calc ‖Gcut ϱ 1 y‖ * ‖f (z - y)‖
          ≤ ‖Gcut ϱ 1 y‖ * max M0 0 := by gcongr; exact (hM0 _).trans (le_max_left _ _)
        _ = max M0 0 * ‖Gcut ϱ 1 y‖ := mul_comm _ _)
    ((hG.aestronglyMeasurable).smul
      ((hf'_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable))
    (Eventually.of_forall fun y x _ => by
      rw [norm_smul]
      calc ‖Gcut ϱ 1 y‖ * ‖fderiv ℝ f (x - y)‖
          ≤ ‖Gcut ϱ 1 y‖ * M1' := by gcongr; exact hM1' _
        _ = M1' * ‖Gcut ϱ 1 y‖ := mul_comm _ _)
    (hG.norm.const_mul M1')
    (Eventually.of_forall fun y x _ => by
      have hsub : HasFDerivAt (fun w : ℝ × ℝ => w - y) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) x :=
        (hasFDerivAt_id x).sub_const y
      have hfd := ((hf.differentiable (by simp) (x - y)).hasFDerivAt.comp x hsub).const_mul (Gcut ϱ 1 y)
      simpa [ContinuousLinearMap.comp_id] using hfd)
  exact hmain

lemma Kd_one_apply (ϱ : GevreyBump) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) (z : ℝ × ℝ) :
    Kd ϱ 1 f z =
      (-(∫ y : ℝ × ℝ, Gcut ϱ 1 y * fderiv ℝ f (z - y) (0, 1)),
       ∫ y : ℝ × ℝ, Gcut ϱ 1 y * fderiv ℝ f (z - y) (1, 0)) := by
  have hfd := hasFDerivAt_nearPotential_one ϱ hf hsupp z
  have hf'_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  obtain ⟨M1, hM1⟩ := hf'_cont.bounded_above_of_compact_support (hsupp.fderiv ℝ)
  have hint : Integrable (fun y : ℝ × ℝ => Gcut ϱ 1 y • fderiv ℝ f (z - y)) := by
    refine ((integrable_Gcut_one ϱ).norm.const_mul (max M1 0)).mono'
      ((integrable_Gcut_one ϱ).aestronglyMeasurable.smul
        ((hf'_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)) ?_
    refine Eventually.of_forall fun y => ?_
    rw [norm_smul]
    calc ‖Gcut ϱ 1 y‖ * ‖fderiv ℝ f (z - y)‖
        ≤ ‖Gcut ϱ 1 y‖ * max M1 0 := by gcongr; exact (hM1 _).trans (le_max_left _ _)
      _ = max M1 0 * ‖Gcut ϱ 1 y‖ := mul_comm _ _
  unfold Kd
  rw [hfd.fderiv]
  have heval : ∀ v : ℝ × ℝ,
      (∫ y : ℝ × ℝ, Gcut ϱ 1 y • fderiv ℝ f (z - y)) v =
        ∫ y : ℝ × ℝ, Gcut ϱ 1 y * fderiv ℝ f (z - y) v := by
    intro v
    have h := ContinuousLinearMap.integral_apply hint v
    simpa [smul_eq_mul] using h
  rw [heval (0, 1), heval (1, 0)]

/-! ### 4. Uniform Fourier multiplier bound on `E2 := EuclideanSpace ℝ (Fin 2)` -/

/-- The 2D Euclidean inner product space `ℝ²` used for Plancherel / Fourier analysis. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The canonical measurable equivalence `E2 ≃ᵐ ℝ × ℝ`, preserving Lebesgue measure. -/
def eProd : E2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)

/-- The canonical continuous linear equivalence `E2 ≃L[ℝ] ℝ × ℝ`. -/
def eProdCLM : E2 ≃L[ℝ] ℝ × ℝ :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.trans
    (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv

lemma eProd_apply (x : E2) : eProd x = (x 0, x 1) := rfl

lemma eProdCLM_apply (x : E2) : eProdCLM x = (x 0, x 1) := rfl

lemma mp_eProd : MeasurePreserving eProd volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

/-- The `ℂ`-valued lift of `Gcut ϱ 1` to `E2`. -/
def GcutE (ϱ : GevreyBump) (z : E2) : ℂ :=
  ((Gcut ϱ 1 (z 0, z 1) : ℝ) : ℂ)

lemma integrable_GcutE (ϱ : GevreyBump) : Integrable (GcutE ϱ) := by
  have h1 : Integrable (fun z : ℝ × ℝ => ((Gcut ϱ 1 z : ℝ) : ℂ)) :=
    (integrable_Gcut_one ϱ).ofReal
  have heq : GcutE ϱ = (fun z : ℝ × ℝ => ((Gcut ϱ 1 z : ℝ) : ℂ)) ∘ eProd := rfl
  rw [heq]
  exact (mp_eProd.integrable_comp_emb eProd.measurableEmbedding).2 h1

private lemma deriv_bump_zero_of_gt_one (ϱ : GevreyBump) {t : ℝ} (ht : 1 < |t|) :
    deriv ϱ.toFun t = 0 := by
  obtain ⟨r, hr, hsupp⟩ := ϱ.support
  have hev : ϱ.toFun =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds t (show 0 < |t| - r by linarith)] with s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hge : r ≤ |s| := by
      have := abs_sub_abs_le_abs_sub t s
      rw [abs_sub_comm] at this
      linarith
    exact hsupp s hge
  rw [hev.deriv_eq, deriv_const]

private lemma deriv2_bump_zero_of_gt_one (ϱ : GevreyBump) {t : ℝ} (ht : 1 < |t|) :
    deriv (deriv ϱ.toFun) t = 0 := by
  have hev : deriv ϱ.toFun =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds t (show 0 < |t| - 1 by linarith)] with s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hgt : 1 < |s| := by
      have := abs_sub_abs_le_abs_sub t s
      rw [abs_sub_comm] at this
      linarith
    exact deriv_bump_zero_of_gt_one ϱ hgt
  rw [hev.deriv_eq, deriv_const]

lemma bump_deriv_bounds (ϱ : GevreyBump) :
    ∃ B : ℝ, 1 ≤ B ∧
      (∀ t, |ϱ.toFun t| ≤ B) ∧
      (∀ t, |deriv ϱ.toFun t| ≤ B) ∧
      (∀ t, |deriv (deriv ϱ.toFun) t| ≤ B) := by
  obtain ⟨C, hC⟩ := ϱ.gevrey
  have hC0 : 0 ≤ C := by
    have := hC 0 0
    simp only [iteratedDeriv_zero, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, one_pow,
      mul_one] at this
    exact (abs_nonneg _).trans this
  set B : ℝ := max 1 (4 * (max 1 C) ^ 3) with hBdef
  have hB1 : 1 ≤ B := le_max_left _ _
  have hC1 : 1 ≤ max 1 C := le_max_left _ _
  have hCle : C ≤ max 1 C := le_max_right _ _
  refine ⟨B, hB1, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · have h := ϱ.range t
    rw [abs_of_nonneg h.1]; exact h.2.trans hB1
  · have h := hC 1 t
    rw [iteratedDeriv_one] at h
    have hfac : ((1 : ℕ).factorial : ℝ) ^ 2 = 1 := by norm_num
    rw [hfac, mul_one] at h
    have h2 : C ^ 2 ≤ (max 1 C) ^ 3 := by
      calc C ^ 2 ≤ (max 1 C) ^ 2 := pow_le_pow_left₀ hC0 hCle 2
        _ ≤ (max 1 C) ^ 3 := pow_le_pow_right₀ hC1 (by norm_num)
    have h3 : (max 1 C) ^ 3 ≤ 4 * (max 1 C) ^ 3 := by
      nlinarith [pow_pos (by linarith : (0 : ℝ) < max 1 C) 3]
    exact h.trans ((h2.trans h3).trans (le_max_right _ _))
  · have h := hC 2 t
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h
    have hfac : ((2 : ℕ).factorial : ℝ) ^ 2 = 4 := by norm_num
    rw [hfac] at h
    have h2 : C ^ 3 * 4 ≤ 4 * (max 1 C) ^ 3 := by
      nlinarith [pow_le_pow_left₀ hC0 hCle 3]
    exact h.trans (h2.trans (le_max_right _ _))

/-- First and second `x`-derivatives of `p(x) = (2π √(x² + y²))⁻¹` away from `(0, 0)`. -/
lemma inv_sqrt_deriv12 {x y : ℝ} (hxy : 0 < x ^ 2 + y ^ 2) :
    let p : ℝ → ℝ := fun t => (2 * π * √(t ^ 2 + y ^ 2))⁻¹
    HasDerivAt p (-x / (2 * π * √(x ^ 2 + y ^ 2) ^ 3)) x ∧
    HasDerivAt (deriv p) ((2 * x ^ 2 - y ^ 2) / (2 * π * √(x ^ 2 + y ^ 2) ^ 5)) x := by
  set p : ℝ → ℝ := fun t => (2 * π * √(t ^ 2 + y ^ 2))⁻¹
  have hp1 : ∀ t, 0 < t ^ 2 + y ^ 2 →
      HasDerivAt p (-t / (2 * π * √(t ^ 2 + y ^ 2) ^ 3)) t := by
    intro t ht
    have hst : 0 < √(t ^ 2 + y ^ 2) := Real.sqrt_pos.2 ht
    have hq : HasDerivAt (fun w : ℝ => w ^ 2 + y ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).add_const (y ^ 2)
    have hsq : HasDerivAt (fun w : ℝ => √(w ^ 2 + y ^ 2)) (t / √(t ^ 2 + y ^ 2)) t := by
      have h := hq.sqrt ht.ne'
      refine h.congr_deriv ?_
      field_simp
    have hden : HasDerivAt (fun w : ℝ => 2 * π * √(w ^ 2 + y ^ 2))
        (2 * π * (t / √(t ^ 2 + y ^ 2))) t := hsq.const_mul (2 * π)
    have hinv := hden.inv (by positivity : 2 * π * √(t ^ 2 + y ^ 2) ≠ 0)
    refine hinv.congr_deriv ?_
    have hsq2 : √(t ^ 2 + y ^ 2) ^ 2 = t ^ 2 + y ^ 2 := Real.sq_sqrt ht.le
    field_simp
  refine ⟨hp1 x hxy, ?_⟩
  have hU : IsOpen {t : ℝ | 0 < t ^ 2 + y ^ 2} :=
    isOpen_lt continuous_const ((continuous_id.pow 2).add continuous_const)
  have hev : deriv p =ᶠ[𝓝 x] fun t => -t / (2 * π * √(t ^ 2 + y ^ 2) ^ 3) := by
    filter_upwards [hU.mem_nhds hxy] with t ht using (hp1 t ht).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  set s : ℝ := √(x ^ 2 + y ^ 2) with hsdef
  have hs_pos : 0 < s := Real.sqrt_pos.2 hxy
  have hsq_eq : x ^ 2 + y ^ 2 = s ^ 2 := (Real.sq_sqrt hxy.le).symm
  have hq : HasDerivAt (fun w : ℝ => w ^ 2 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
  have hsq : HasDerivAt (fun w : ℝ => √(w ^ 2 + y ^ 2)) (x / s) x := by
    have h := hq.sqrt hxy.ne'
    refine h.congr_deriv ?_
    rw [← hsdef]; field_simp
  have hpow : HasDerivAt (fun w : ℝ => √(w ^ 2 + y ^ 2) ^ 3) (3 * s ^ 2 * (x / s)) x := by
    have h := hsq.pow 3
    refine h.congr_deriv ?_
    rw [← hsdef]; ring
  have hden : HasDerivAt (fun w : ℝ => 2 * π * √(w ^ 2 + y ^ 2) ^ 3)
      (2 * π * (3 * s ^ 2 * (x / s))) x := hpow.const_mul (2 * π)
  have hnum : HasDerivAt (fun w : ℝ => -w) (-1) x := (hasDerivAt_id x).neg
  have hdiv := hnum.div hden (by rw [← hsdef]; positivity)
  refine hdiv.congr_deriv ?_
  rw [← hsdef]
  have hne : 2 * π * s ^ 5 ≠ 0 := by positivity
  have hne2 : (2 * π * s ^ 3) ^ 2 ≠ 0 := by positivity
  field_simp
  linear_combination hsq_eq

set_option maxHeartbeats 400000 in
/-- For `r ∈ (0, 1)`, the smooth outer cutoff `h(x) = (1 - ϱ(x/r) ϱ(y/r)) Gcut ϱ 1 (x, y)`
is `C²` in `x`, vanishes for `|x| > 1`, and satisfies `|h''(x)| ≤ K ‖(x, y)‖⁻³` on
`r/2 ≤ ‖(x, y)‖ ≤ 1` (and `0` elsewhere). -/
private lemma outer_x_deriv2_bound (ϱ : GevreyBump) :
    ∃ K : ℝ, 0 < K ∧ ∀ {r : ℝ}, 0 < r → r < 1 → ∀ (y : ℝ),
      let h : ℝ → ℝ := fun x => (1 - ϱ.toFun (x / r) * ϱ.toFun (y / r)) * Gcut ϱ 1 (x, y)
      ContDiff ℝ 2 h ∧
      (∀ x, 1 < |x| → h x = 0) ∧
      (∀ x, |deriv (deriv h) x| ≤
        if r / 2 ≤ ‖(x, y)‖ ∧ ‖(x, y)‖ ≤ 1 then K * (‖(x, y)‖ ^ (3 : ℕ))⁻¹ else 0) := by
  obtain ⟨B, hB1, _, hB1', hB2'⟩ := bump_deriv_bounds ϱ
  set K : ℝ := 4 * B ^ 2 + 8 * B + 2 with hKdef
  refine ⟨K, by positivity, fun {r} hr0 hr1 y => ?_⟩
  set h : ℝ → ℝ := fun x => (1 - ϱ.toFun (x / r) * ϱ.toFun (y / r)) * Gcut ϱ 1 (x, y) with hhdef
  have hvanish_out : ∀ x, 1 < ‖(x, y)‖ → h x = 0 := fun x hx => by
    simp [hhdef, Gcut_one_eq_zero_of_gt_one ϱ hx]
  have hvanish_in : ∀ x, ‖(x, y)‖ < r / 2 → h x = 0 := fun x hx => by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at hx
    have h1 : |x / r| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0]; linarith [hx.1]
    have h2 : |y / r| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0]; linarith [hx.2]
    simp [hhdef, ϱ.one _ h1, ϱ.one _ h2]
  have hvanish_x : ∀ x, 1 < |x| → h x = 0 := fun x hx =>
    hvanish_out x (hx.trans_le (by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _))
  have hcd : ContDiff ℝ 2 h := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hsmall : ‖(x, y)‖ < r / 2
    · have hev : h =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {t : ℝ | ‖(t, y)‖ < r / 2} :=
          isOpen_lt (continuous_id.prodMk continuous_const).norm continuous_const
        filter_upwards [hopen.mem_nhds hsmall] with t ht using hvanish_in t ht
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · push Not at hsmall
      have hne : (x, y) ≠ (0 : ℝ × ℝ) := by
        intro h0; rw [h0, norm_zero] at hsmall; linarith
      have hsq_pos : 0 < x ^ 2 + y ^ 2 := by
        rcases not_and_or.mp (fun ⟨hx, hy⟩ => hne (Prod.ext hx hy)) with hx | hy
        · linarith [sq_pos_of_ne_zero hx, sq_nonneg y]
        · linarith [sq_pos_of_ne_zero hy, sq_nonneg x]
      have ha : ContDiffAt ℝ 2 (fun t : ℝ => 1 - ϱ.toFun (t / r) * ϱ.toFun (y / r)) x :=
        contDiffAt_const.sub (((ϱ.smooth.of_le (by simp)).comp
          (contDiff_id.div_const r)).contDiffAt.mul contDiffAt_const)
      have hb : ContDiffAt ℝ 2 (fun t : ℝ => ϱ.toFun (t / 1) * ϱ.toFun (y / 1)) x :=
        ((ϱ.smooth.of_le (by simp)).comp (contDiff_id.div_const 1)).contDiffAt.mul contDiffAt_const
      have hden : ContDiffAt ℝ 2 (fun t : ℝ => 2 * π * √(t ^ 2 + y ^ 2)) x :=
        contDiffAt_const.mul ((contDiffAt_sqrt hsq_pos.ne').comp x
          ((contDiffAt_id.pow 2).add contDiffAt_const))
      have hden_ne : 2 * π * √(x ^ 2 + y ^ 2) ≠ 0 := by positivity
      have hG : ContDiffAt ℝ 2 (fun t : ℝ => Gcut ϱ 1 (t, y)) x := hb.div hden hden_ne
      exact ha.mul hG
  refine ⟨hcd, hvanish_x, fun x => ?_⟩
  by_cases hann : r / 2 ≤ ‖(x, y)‖ ∧ ‖(x, y)‖ ≤ 1
  · simp only [hann, and_self, ↓reduceIte]
    have hnorm_pos : 0 < ‖(x, y)‖ := lt_of_lt_of_le (half_pos hr0) hann.1
    set ρ : ℝ := ‖(x, y)‖
    set s : ℝ := √(x ^ 2 + y ^ 2) with hsdef
    have hnorm_le_s : ρ ≤ s := by
      change ‖(x, y)‖ ≤ √(x ^ 2 + y ^ 2)
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      refine max_le ?_ ?_
      · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
      · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg x])
    have hs_pos : 0 < s := hnorm_pos.trans_le hnorm_le_s
    have hsq_pos : 0 < x ^ 2 + y ^ 2 := by
      rw [← Real.sqrt_pos]; exact hs_pos
    have hsq_eq : x ^ 2 + y ^ 2 = s ^ 2 := (Real.sq_sqrt hsq_pos.le).symm
    set a : ℝ → ℝ := fun t => 1 - ϱ.toFun (t / r) * ϱ.toFun (y / r)
    set b : ℝ → ℝ := fun t => ϱ.toFun t * ϱ.toFun y
    set p : ℝ → ℝ := fun t => (2 * π * √(t ^ 2 + y ^ 2))⁻¹
    have hh_eq : h = fun t => (a t * b t) * p t := by
      funext t; simp [hhdef, Gcut, a, b, p, div_eq_mul_inv]; ring
    have ha_d1 : ∀ t, HasDerivAt a (-(deriv ϱ.toFun (t / r) / r * ϱ.toFun (y / r))) t := fun t => by
      have h1 : HasDerivAt (fun w => ϱ.toFun (w / r)) (deriv ϱ.toFun (t / r) / r) t := by
        have h0 : HasDerivAt (fun w => ϱ.toFun (w / r)) (deriv ϱ.toFun (t / r) * (1 / r)) t :=
          ((ϱ.smooth.differentiable (by simp) _).hasDerivAt).comp t ((hasDerivAt_id t).div_const r)
        exact h0.congr_deriv (by ring)
      have h2 := (hasDerivAt_const t (1 : ℝ)).sub (h1.mul_const (ϱ.toFun (y / r)))
      exact h2.congr_deriv (by ring)
    have ha_d2 : HasDerivAt (deriv a) (-(deriv (deriv ϱ.toFun) (x / r) / r ^ 2 * ϱ.toFun (y / r))) x := by
      have heq : deriv a = fun t => -(deriv ϱ.toFun (t / r) / r * ϱ.toFun (y / r)) :=
        funext fun t => (ha_d1 t).deriv
      rw [heq]
      have hdϱ : ContDiff ℝ ∞ (deriv ϱ.toFun) := (contDiff_infty_iff_deriv.mp ϱ.smooth).2
      have h1 : HasDerivAt (fun w => deriv ϱ.toFun (w / r))
          (deriv (deriv ϱ.toFun) (x / r) / r) x := by
        have h0 : HasDerivAt (fun w => deriv ϱ.toFun (w / r))
            (deriv (deriv ϱ.toFun) (x / r) * (1 / r)) x :=
          ((hdϱ.differentiable (by simp) _).hasDerivAt).comp x ((hasDerivAt_id x).div_const r)
        exact h0.congr_deriv (by ring)
      have h2 := ((h1.div_const r).mul_const (ϱ.toFun (y / r))).neg
      exact h2.congr_deriv (by ring)
    have hb_d1 : ∀ t, HasDerivAt b (deriv ϱ.toFun t * ϱ.toFun y) t := fun t =>
      ((ϱ.smooth.differentiable (by simp) t).hasDerivAt).mul_const (ϱ.toFun y)
    have hb_d2 : HasDerivAt (deriv b) (deriv (deriv ϱ.toFun) x * ϱ.toFun y) x := by
      have heq : deriv b = fun t => deriv ϱ.toFun t * ϱ.toFun y := funext fun t => (hb_d1 t).deriv
      rw [heq]
      have hdϱ : ContDiff ℝ ∞ (deriv ϱ.toFun) := (contDiff_infty_iff_deriv.mp ϱ.smooth).2
      exact ((hdϱ.differentiable (by simp) x).hasDerivAt).mul_const (ϱ.toFun y)
    have hU : IsOpen {t : ℝ | 0 < t ^ 2 + y ^ 2} :=
      isOpen_lt continuous_const ((continuous_id.pow 2).add continuous_const)
    have hp_d1 : ∀ t ∈ {t : ℝ | 0 < t ^ 2 + y ^ 2},
        HasDerivAt p (-t / (2 * π * √(t ^ 2 + y ^ 2) ^ 3)) t := fun t ht => (inv_sqrt_deriv12 ht).1
    have hp_d2 : HasDerivAt (deriv p) ((2 * x ^ 2 - y ^ 2) / (2 * π * s ^ 5)) x :=
      (inv_sqrt_deriv12 hsq_pos).2
    set u : ℝ → ℝ := fun t => a t * b t
    have hu_d1 : ∀ t, HasDerivAt u (deriv a t * b t + a t * deriv b t) t := fun t => by
      have h1 := (ha_d1 t).mul (hb_d1 t)
      rw [← (ha_d1 t).deriv, ← (hb_d1 t).deriv] at h1
      exact h1
    have hu_d2 : HasDerivAt (deriv u)
        (deriv (deriv a) x * b x + 2 * deriv a x * deriv b x + a x * deriv (deriv b) x) x := by
      have heq : deriv u = fun t => deriv a t * b t + a t * deriv b t :=
        funext fun t => (hu_d1 t).deriv
      rw [heq]
      have h1 := ha_d2.mul (hb_d1 x)
      have h2 := (ha_d1 x).mul hb_d2
      rw [← (hb_d1 x).deriv, ← ha_d2.deriv] at h1
      rw [← (ha_d1 x).deriv, ← hb_d2.deriv] at h2
      exact (h1.add h2).congr_deriv (by ring)
    have hh_d1 : ∀ t ∈ {t : ℝ | 0 < t ^ 2 + y ^ 2},
        HasDerivAt h (deriv u t * p t + u t * deriv p t) t := fun t ht => by
      rw [hh_eq]
      have h1 := (hu_d1 t).mul (hp_d1 t ht)
      rw [← (hu_d1 t).deriv, ← (hp_d1 t ht).deriv] at h1
      exact h1
    have hh_d2 : deriv (deriv h) x =
        deriv (deriv u) x * p x + 2 * deriv u x * deriv p x + u x * deriv (deriv p) x := by
      have hev : deriv h =ᶠ[𝓝 x] fun t => deriv u t * p t + u t * deriv p t := by
        filter_upwards [hU.mem_nhds hsq_pos] with t ht using (hh_d1 t ht).deriv
      have h1 := hu_d2.mul (hp_d1 x hsq_pos)
      have h2 := (hu_d1 x).mul hp_d2
      rw [← (hp_d1 x hsq_pos).deriv, ← hu_d2.deriv] at h1
      rw [← (hu_d1 x).deriv, ← hp_d2.deriv] at h2
      have hsum : HasDerivAt (deriv h)
          (deriv (deriv u) x * p x + 2 * deriv u x * deriv p x + u x * deriv (deriv p) x) x :=
        ((h1.add h2).congr_deriv (by ring)).congr_of_eventuallyEq hev
      exact hsum.deriv
    have hρ_pos : 0 < ρ := hnorm_pos
    have hinv1 : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ_pos).2 hann.2
    have ha0 : |a x| ≤ 1 := by
      have h1 := ϱ.range (x / r); have h2 := ϱ.range (y / r)
      rw [abs_le]; constructor <;> nlinarith
    have ha1 : |deriv a x| ≤ B * ρ⁻¹ := by
      rw [(ha_d1 x).deriv, abs_neg, abs_mul, abs_div, abs_of_pos hr0]
      by_cases hxr : ‖(x, y)‖ ≤ r
      · have hle : r⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ_pos hxr
        have hyr := ϱ.range (y / r)
        rw [abs_of_nonneg hyr.1, div_eq_mul_inv]
        have hB1x := hB1' (x / r)
        have h1 : |deriv ϱ.toFun (x / r)| * r⁻¹ ≤ B * r⁻¹ :=
          mul_le_mul_of_nonneg_right hB1x (inv_nonneg.2 hr0.le)
        have h2 : |deriv ϱ.toFun (x / r)| * r⁻¹ * ϱ.toFun (y / r) ≤ B * r⁻¹ * 1 :=
          mul_le_mul h1 hyr.2 hyr.1 (by positivity)
        have h3 : B * r⁻¹ ≤ B * ρ⁻¹ := mul_le_mul_of_nonneg_left hle (by linarith)
        linarith
      · push Not at hxr
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lt_max_iff] at hxr
        rcases hxr with hx1 | hy1
        · have hgt : 1 < |x / r| := by rw [abs_div, abs_of_pos hr0, one_lt_div hr0]; exact hx1
          rw [deriv_bump_zero_of_gt_one ϱ hgt]; simp; positivity
        · obtain ⟨r₀, hr₀, hsupp⟩ := ϱ.support
          have hge : r₀ ≤ |y / r| := by
            rw [abs_div, abs_of_pos hr0, le_div_iff₀ hr0]; nlinarith
          rw [hsupp _ hge]; simp; positivity
    have ha2 : |deriv (deriv a) x| ≤ B * (ρ ^ 2)⁻¹ := by
      rw [ha_d2.deriv, abs_neg, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hr0)]
      by_cases hxr : ‖(x, y)‖ ≤ r
      · have hle : (r ^ 2)⁻¹ ≤ (ρ ^ 2)⁻¹ :=
          inv_anti₀ (sq_pos_of_pos hρ_pos) (pow_le_pow_left₀ hρ_pos.le hxr 2)
        have hyr := ϱ.range (y / r)
        rw [abs_of_nonneg hyr.1, div_eq_mul_inv]
        have hB2x := hB2' (x / r)
        have h1 : |deriv (deriv ϱ.toFun) (x / r)| * (r ^ 2)⁻¹ ≤ B * (r ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hB2x (inv_nonneg.2 (sq_nonneg r))
        have h2 : |deriv (deriv ϱ.toFun) (x / r)| * (r ^ 2)⁻¹ * ϱ.toFun (y / r) ≤ B * (r ^ 2)⁻¹ * 1 :=
          mul_le_mul h1 hyr.2 hyr.1 (by positivity)
        have h3 : B * (r ^ 2)⁻¹ ≤ B * (ρ ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hle (by linarith)
        linarith
      · push Not at hxr
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lt_max_iff] at hxr
        rcases hxr with hx1 | hy1
        · have hgt : 1 < |x / r| := by rw [abs_div, abs_of_pos hr0, one_lt_div hr0]; exact hx1
          rw [deriv2_bump_zero_of_gt_one ϱ hgt]; simp; positivity
        · obtain ⟨r₀, hr₀, hsupp⟩ := ϱ.support
          have hge : r₀ ≤ |y / r| := by
            rw [abs_div, abs_of_pos hr0, le_div_iff₀ hr0]; nlinarith
          rw [hsupp _ hge]; simp; positivity
    have hb0 : |b x| ≤ 1 := by
      have h1 := ϱ.range x; have h2 := ϱ.range y
      rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]; nlinarith
    have hb1 : |deriv b x| ≤ B * ρ⁻¹ := by
      rw [(hb_d1 x).deriv, abs_mul]
      have hy := ϱ.range y
      rw [abs_of_nonneg hy.1]
      have h1 : |deriv ϱ.toFun x| * ϱ.toFun y ≤ B * 1 :=
        mul_le_mul (hB1' x) hy.2 hy.1 (by linarith)
      have h2 : B * 1 ≤ B * ρ⁻¹ := mul_le_mul_of_nonneg_left hinv1 (by linarith)
      linarith
    have hb2 : |deriv (deriv b) x| ≤ B * (ρ ^ 2)⁻¹ := by
      rw [hb_d2.deriv, abs_mul]
      have hy := ϱ.range y
      rw [abs_of_nonneg hy.1]
      have hinv2 : 1 ≤ (ρ ^ 2)⁻¹ := by rw [← inv_pow]; exact one_le_pow₀ hinv1
      have h1 : |deriv (deriv ϱ.toFun) x| * ϱ.toFun y ≤ B * 1 :=
        mul_le_mul (hB2' x) hy.2 hy.1 (by linarith)
      have h2 : B * 1 ≤ B * (ρ ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv2 (by linarith)
      linarith
    have hu0 : |u x| ≤ 1 := by
      change |a x * b x| ≤ 1; rw [abs_mul]; nlinarith [abs_nonneg (a x), abs_nonneg (b x)]
    have hu1 : |deriv u x| ≤ 2 * B * ρ⁻¹ := by
      rw [(hu_d1 x).deriv]
      calc |deriv a x * b x + a x * deriv b x|
          ≤ |deriv a x| * |b x| + |a x| * |deriv b x| := by
            simpa [abs_mul] using abs_add_le (deriv a x * b x) (a x * deriv b x)
        _ ≤ (B * ρ⁻¹) * 1 + 1 * (B * ρ⁻¹) := by gcongr
        _ = 2 * B * ρ⁻¹ := by ring
    have hu2 : |deriv (deriv u) x| ≤ (2 * B ^ 2 + 2 * B) * (ρ ^ 2)⁻¹ := by
      rw [hu_d2.deriv]
      have htri : |deriv (deriv a) x * b x + 2 * deriv a x * deriv b x + a x * deriv (deriv b) x| ≤
          |deriv (deriv a) x| * |b x| + 2 * |deriv a x| * |deriv b x| + |a x| * |deriv (deriv b) x| := by
        calc _ ≤ |deriv (deriv a) x * b x + 2 * deriv a x * deriv b x| + |a x * deriv (deriv b) x| :=
              abs_add_le _ _
          _ ≤ |deriv (deriv a) x * b x| + |2 * deriv a x * deriv b x| + |a x * deriv (deriv b) x| := by
              gcongr; exact abs_add_le _ _
          _ = _ := by simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine htri.trans ?_
      calc |deriv (deriv a) x| * |b x| + 2 * |deriv a x| * |deriv b x| + |a x| * |deriv (deriv b) x|
          ≤ (B * (ρ ^ 2)⁻¹) * 1 + 2 * (B * ρ⁻¹) * (B * ρ⁻¹) + 1 * (B * (ρ ^ 2)⁻¹) := by gcongr
        _ = (2 * B ^ 2 + 2 * B) * (ρ ^ 2)⁻¹ := by field_simp; ring
    have hp0 : |p x| ≤ ρ⁻¹ := by
      change |(2 * π * s)⁻¹| ≤ ρ⁻¹
      rw [abs_of_pos (by positivity)]
      calc (2 * π * s)⁻¹ ≤ s⁻¹ := inv_anti₀ hs_pos (by nlinarith [pi_gt_three])
        _ ≤ ρ⁻¹ := inv_anti₀ hρ_pos hnorm_le_s
    have hp1 : |deriv p x| ≤ (ρ ^ 2)⁻¹ := by
      rw [(hp_d1 x hsq_pos).deriv, abs_div, abs_neg,
        abs_of_pos (by positivity : 0 < 2 * π * √(x ^ 2 + y ^ 2) ^ 3), ← hsdef]
      have hx_le : |x| ≤ s := by
        rw [hsdef, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
      calc |x| / (2 * π * s ^ 3) ≤ s / (2 * π * s ^ 3) := by gcongr
        _ = (2 * π * s ^ 2)⁻¹ := by field_simp
        _ ≤ (s ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hs_pos) (by nlinarith [pi_gt_three, sq_pos_of_pos hs_pos])
        _ ≤ (ρ ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hρ_pos) (pow_le_pow_left₀ hρ_pos.le hnorm_le_s 2)
    have hp2 : |deriv (deriv p) x| ≤ (ρ ^ 3)⁻¹ := by
      rw [hp_d2.deriv, abs_div, abs_of_pos (by positivity : 0 < 2 * π * s ^ 5)]
      have hnum : |2 * x ^ 2 - y ^ 2| ≤ 2 * s ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg x, sq_nonneg y, hsq_eq]
      calc |2 * x ^ 2 - y ^ 2| / (2 * π * s ^ 5) ≤ (2 * s ^ 2) / (2 * π * s ^ 5) := by gcongr
        _ = (π * s ^ 3)⁻¹ := by field_simp
        _ ≤ (s ^ 3)⁻¹ := inv_anti₀ (pow_pos hs_pos 3) (by nlinarith [pi_gt_three, pow_pos hs_pos 3])
        _ ≤ (ρ ^ 3)⁻¹ := inv_anti₀ (pow_pos hρ_pos 3) (pow_le_pow_left₀ hρ_pos.le hnorm_le_s 3)
    rw [hh_d2]
    have htri : |deriv (deriv u) x * p x + 2 * deriv u x * deriv p x + u x * deriv (deriv p) x| ≤
        |deriv (deriv u) x| * |p x| + 2 * |deriv u x| * |deriv p x| + |u x| * |deriv (deriv p) x| := by
      calc _ ≤ |deriv (deriv u) x * p x + 2 * deriv u x * deriv p x| + |u x * deriv (deriv p) x| :=
            abs_add_le _ _
        _ ≤ |deriv (deriv u) x * p x| + |2 * deriv u x * deriv p x| + |u x * deriv (deriv p) x| := by
            gcongr; exact abs_add_le _ _
        _ = _ := by simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine htri.trans ?_
    have ht1 : |deriv (deriv u) x| * |p x| ≤ ((2 * B ^ 2 + 2 * B) * (ρ ^ 2)⁻¹) * ρ⁻¹ :=
      mul_le_mul hu2 hp0 (abs_nonneg _) (by positivity)
    have ht2 : 2 * |deriv u x| * |deriv p x| ≤ 2 * (2 * B * ρ⁻¹) * (ρ ^ 2)⁻¹ := by
      have := mul_le_mul hu1 hp1 (abs_nonneg _) (by positivity)
      linarith
    have ht3 : |u x| * |deriv (deriv p) x| ≤ 1 * (ρ ^ 3)⁻¹ :=
      mul_le_mul hu0 hp2 (abs_nonneg _) zero_le_one
    have hsum_eq : ((2 * B ^ 2 + 2 * B) * (ρ ^ 2)⁻¹) * ρ⁻¹ + 2 * (2 * B * ρ⁻¹) * (ρ ^ 2)⁻¹ +
        1 * (ρ ^ 3)⁻¹ = (2 * B ^ 2 + 6 * B + 1) * (ρ ^ 3)⁻¹ := by
      have h3a : (ρ ^ 2)⁻¹ * ρ⁻¹ = (ρ ^ 3)⁻¹ := by field_simp
      have h3b : ρ⁻¹ * (ρ ^ 2)⁻¹ = (ρ ^ 3)⁻¹ := by field_simp
      calc ((2 * B ^ 2 + 2 * B) * (ρ ^ 2)⁻¹) * ρ⁻¹ + 2 * (2 * B * ρ⁻¹) * (ρ ^ 2)⁻¹ + 1 * (ρ ^ 3)⁻¹
          = (2 * B ^ 2 + 2 * B) * ((ρ ^ 2)⁻¹ * ρ⁻¹) + 4 * B * (ρ⁻¹ * (ρ ^ 2)⁻¹) + 1 * (ρ ^ 3)⁻¹ := by ring
        _ = (2 * B ^ 2 + 2 * B) * (ρ ^ 3)⁻¹ + 4 * B * (ρ ^ 3)⁻¹ + 1 * (ρ ^ 3)⁻¹ := by rw [h3a, h3b]
        _ = (2 * B ^ 2 + 6 * B + 1) * (ρ ^ 3)⁻¹ := by ring
    have hKge : (2 * B ^ 2 + 6 * B + 1) * (ρ ^ 3)⁻¹ ≤ K * (ρ ^ 3)⁻¹ := by
      rw [hKdef]; exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg B]) (by positivity)
    linarith
  · simp only [hann, ↓reduceIte]
    have hzero_nhds : h =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      by_cases hlt : ‖(x, y)‖ < r / 2
      · have hopen : IsOpen {t : ℝ | ‖(t, y)‖ < r / 2} :=
          isOpen_lt (continuous_id.prodMk continuous_const).norm continuous_const
        filter_upwards [hopen.mem_nhds hlt] with t ht using hvanish_in t ht
      · have hgt : 1 < ‖(x, y)‖ := by
          push Not at hlt
          by_contra hle; push Not at hle; exact hann ⟨hlt, hle⟩
        have hopen : IsOpen {t : ℝ | 1 < ‖(t, y)‖} :=
          isOpen_lt continuous_const (continuous_id.prodMk continuous_const).norm
        filter_upwards [hopen.mem_nhds hgt] with t ht using hvanish_out t ht
    have hderiv_nhds : deriv h =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      (hzero_nhds.deriv).trans (Eventually.of_forall fun _ => deriv_const _ _)
    rw [hderiv_nhds.deriv_eq, deriv_const, abs_zero]

private lemma inner_E2_eq (z η : E2) : inner ℝ z η = z 0 * η 0 + z 1 * η 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_E2_le_abs_add (ξ : E2) : ‖ξ‖ ≤ |ξ 0| + |ξ 1| := by
  have h1 : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have h2 : 0 ≤ |ξ 0| + |ξ 1| := by positivity
  nlinarith [sq_abs (ξ 0), sq_abs (ξ 1), norm_nonneg ξ, abs_nonneg (ξ 0), abs_nonneg (ξ 1)]

/-- **Key uniform Fourier multiplier bound:** `‖ξ‖ * ‖𝓕 (GcutE ϱ) ξ‖ ≤ M` for all `ξ : E2`. -/
theorem exists_fourier_GcutE_bound (ϱ : GevreyBump) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : E2, ‖ξ‖ * ‖𝓕 (GcutE ϱ) ξ‖ ≤ M := by
  obtain ⟨K, hKpos, hK⟩ := outer_x_deriv2_bound ϱ
  set M₀ : ℝ := ∫ z : E2, ‖GcutE ϱ z‖
  set M : ℝ := max M₀ (4 / π + 16 * K / π ^ 2)
  refine ⟨M, le_trans (integral_nonneg fun _ => norm_nonneg _) (le_max_left _ _), fun ξ => ?_⟩
  by_cases hξ1 : ‖ξ‖ ≤ 1
  · have hF : ‖𝓕 (GcutE ϱ) ξ‖ ≤ M₀ := by
      rw [Real.fourier_eq]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp [Circle.smul_def]
    calc ‖ξ‖ * ‖𝓕 (GcutE ϱ) ξ‖ ≤ 1 * M₀ := by gcongr
      _ = M₀ := one_mul _
      _ ≤ M := le_max_left _ _
  · push Not at hξ1
    have hmain_0 : ∀ η : E2, 1 < ‖η‖ → ‖η‖ / 2 ≤ |η 0| →
        ‖η‖ * ‖𝓕 (GcutE ϱ) η‖ ≤ 4 / π + 16 * K / π ^ 2 := by
      intro η hη1 hη0
      have hηpos : 0 < ‖η‖ := zero_lt_one.trans hη1
      set r : ℝ := ‖η‖⁻¹ with hrdef
      have hr0 : 0 < r := inv_pos.2 hηpos
      have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hη1
      set Hin : ℝ × ℝ → ℝ := fun z => (ϱ.toFun (z.1 / r) * ϱ.toFun (z.2 / r)) * Gcut ϱ 1 z
      set Hout : ℝ × ℝ → ℝ := fun z => (1 - ϱ.toFun (z.1 / r) * ϱ.toFun (z.2 / r)) * Gcut ϱ 1 z
      set HinE : E2 → ℂ := fun z => ((Hin (z 0, z 1) : ℝ) : ℂ)
      set HoutE : E2 → ℂ := fun z => ((Hout (z 0, z 1) : ℝ) : ℂ)
      have hsplit : GcutE ϱ = HinE + HoutE := by
        funext z
        simp only [GcutE, HinE, HoutE, Hin, Hout, Pi.add_apply]
        push_cast; ring
      have hHin_int : Integrable Hin := by
        refine (integrable_Gcut_one ϱ).norm.mono' ?_ (Eventually.of_forall fun z => ?_)
        · have h1 : Measurable fun z : ℝ × ℝ => ϱ.toFun (z.1 / r) :=
            ϱ.smooth.continuous.measurable.comp (continuous_fst.measurable.div_const r)
          have h2 : Measurable fun z : ℝ × ℝ => ϱ.toFun (z.2 / r) :=
            ϱ.smooth.continuous.measurable.comp (continuous_snd.measurable.div_const r)
          exact ((h1.mul h2).mul (measurable_Gcut ϱ 1)).aestronglyMeasurable
        · have r1 := ϱ.range (z.1 / r); have r2 := ϱ.range (z.2 / r)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg r1.1 r2.1), ← Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith)
      have hHout_int : Integrable Hout := by
        have : Hout = Gcut ϱ 1 - Hin := by funext z; simp [Hout, Hin]; ring
        rw [this]; exact (integrable_Gcut_one ϱ).sub hHin_int
      have hHinE_int : Integrable HinE := by
        have heq : HinE = (fun z : ℝ × ℝ => (Hin z : ℂ)) ∘ eProd := rfl
        rw [heq]; exact (mp_eProd.integrable_comp_emb eProd.measurableEmbedding).2 hHin_int.ofReal
      have hHoutE_int : Integrable HoutE := by
        have heq : HoutE = (fun z : ℝ × ℝ => (Hout z : ℂ)) ∘ eProd := rfl
        rw [heq]; exact (mp_eProd.integrable_comp_emb eProd.measurableEmbedding).2 hHout_int.ofReal
      -- 1) Inner bound
      have hIn_bd : ‖𝓕 HinE η‖ ≤ 4 / (π * ‖η‖) := by
        have h1 : ‖𝓕 HinE η‖ ≤ ∫ z : E2, ‖HinE z‖ := by
          rw [Real.fourier_eq]
          refine (norm_integral_le_integral_norm _).trans_eq ?_
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          simp [Circle.smul_def]
        have h2 : ∫ z : E2, ‖HinE z‖ = ∫ z : ℝ × ℝ, |Hin z| := by
          have := mp_eProd.integral_comp eProd.measurableEmbedding (fun z : ℝ × ℝ => |Hin z|)
          simpa [HinE, Function.comp_def, eProd_apply, Complex.norm_real] using this
        have h3 : ∫ z : ℝ × ℝ, |Hin z| ≤ ∫ z in Icc (-r) r ×ˢ Icc (-r) r, |Gcut ϱ 1 z| := by
          have hsupp_in : ∀ z ∉ Icc (-r) r ×ˢ Icc (-r) r, |Hin z| = 0 := by
            intro z hz
            obtain ⟨r₀, hr₀, hsupp⟩ := ϱ.support
            have hgt : r < |z.1| ∨ r < |z.2| := by
              by_contra hle; push Not at hle
              exact hz ⟨abs_le.1 hle.1, abs_le.1 hle.2⟩
            rcases hgt with h1 | h2
            · have : r₀ ≤ |z.1 / r| := by
                rw [abs_div, abs_of_pos hr0, le_div_iff₀ hr0]; nlinarith
              simp [Hin, hsupp _ this]
            · have : r₀ ≤ |z.2 / r| := by
                rw [abs_div, abs_of_pos hr0, le_div_iff₀ hr0]; nlinarith
              simp [Hin, hsupp _ this]
          rw [← integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
          have heq : (fun z => |Hin z|) = Set.indicator (Icc (-r) r ×ˢ Icc (-r) r) (fun z => |Hin z|) := by
            funext z
            by_cases hz : z ∈ Icc (-r) r ×ˢ Icc (-r) r
            · rw [Set.indicator_of_mem hz]
            · rw [Set.indicator_of_notMem hz, hsupp_in z hz]
          rw [heq]
          refine integral_mono (hHin_int.norm.indicator (measurableSet_Icc.prod measurableSet_Icc))
            ((integrable_Gcut_one ϱ).norm.indicator (measurableSet_Icc.prod measurableSet_Icc))
            fun z => ?_
          by_cases hz : z ∈ Icc (-r) r ×ˢ Icc (-r) r
          · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
            have r1 := ϱ.range (z.1 / r); have r2 := ϱ.range (z.2 / r)
            rw [abs_mul, abs_of_nonneg (mul_nonneg r1.1 r2.1)]
            exact mul_le_of_le_one_left (abs_nonneg _) (by nlinarith)
          · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
        refine h1.trans (h2.le.trans (h3.trans ?_))
        have h4 := setIntegral_Gcut_one_box_le ϱ hr0
        rw [hrdef] at h4
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h4
      -- 2) Outer bound
      have hOut_bd : ‖𝓕 HoutE η‖ ≤ (16 * K / π ^ 2) / ‖η‖ := by
        have hint_prod : Integrable (fun p : ℝ × ℝ =>
            (Real.fourierChar (-(p.1 * η 0 + p.2 * η 1)) : ℂ) * (Hout p : ℂ)) := by
          refine hHout_int.norm.mono' ?_ (Eventually.of_forall fun p => ?_)
          · have hc : Continuous fun p : ℝ × ℝ =>
                (Real.fourierChar (-(p.1 * η 0 + p.2 * η 1)) : ℂ) := by fun_prop
            exact hc.aestronglyMeasurable.mul hHout_int.ofReal.aestronglyMeasurable
          · rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real]
        have hF_eq : 𝓕 HoutE η = ∫ y : ℝ,
            (Real.fourierChar (-(y * η 1)) : ℂ) *
              𝓕 (fun x : ℝ => (Hout (x, y) : ℂ)) (η 0) := by
          rw [Real.fourier_eq]
          have h1 := mp_eProd.integral_comp eProd.measurableEmbedding
            (fun p : ℝ × ℝ => (Real.fourierChar (-(p.1 * η 0 + p.2 * η 1)) : ℂ) * (Hout p : ℂ))
          have hcomp : ∫ z : E2, Real.fourierChar (-inner ℝ z η) • HoutE z =
              ∫ z : E2, (Real.fourierChar (-((eProd z).1 * η 0 + (eProd z).2 * η 1)) : ℂ) *
                (Hout (eProd z) : ℂ) :=
            integral_congr_ae (Eventually.of_forall fun z => by
              simp only [eProd_apply, inner_E2_eq, HoutE, Circle.smul_def, smul_eq_mul])
          rw [hcomp, h1]
          have hsymm : ∫ p : ℝ × ℝ, (Real.fourierChar (-(p.1 * η 0 + p.2 * η 1)) : ℂ) *
              (Hout p : ℂ) = ∫ y : ℝ, ∫ x : ℝ, (Real.fourierChar (-(x * η 0 + y * η 1)) : ℂ) *
                (Hout (x, y) : ℂ) := by
            rw [Measure.volume_eq_prod]
            exact integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])
          rw [hsymm]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp only
          rw [Real.fourier_eq, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          have hix : inner ℝ x (η 0) = x * η 0 := by simp [RCLike.inner_apply, mul_comm]
          simp only [hix, Circle.smul_def, smul_eq_mul, neg_add, AddChar.map_add_eq_mul,
            Circle.coe_mul]
          ring
        have h1d : ∀ y : ℝ, (2 * π * |η 0|) ^ 2 * ‖𝓕 (fun x : ℝ => (Hout (x, y) : ℂ)) (η 0)‖ ≤
            ∫ x : ℝ, |deriv (deriv (fun t => Hout (t, y))) x| := by
          intro y
          obtain ⟨hcd, hsupp0, _⟩ := hK hr0 hr1 y
          set hy : ℝ → ℝ := fun x => Hout (x, y)
          set hyC : ℝ → ℂ := fun x => (hy x : ℂ)
          have hcdC : ContDiff ℝ 2 hyC := Complex.ofRealCLM.contDiff.comp hcd
          have hsuppC0 : HasCompactSupport hyC := by
            refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1)) fun x hx => ?_
            by_contra hnot
            apply hx
            have hgt : 1 < |x| := by
              rw [mem_Icc] at hnot; push Not at hnot
              rcases lt_or_ge x (-1) with h1 | h1
              · rw [abs_of_neg (by linarith)]; linarith
              · have := hnot h1; rw [abs_of_nonneg (by linarith)]; linarith
            simp [hyC, hy, hsupp0 x hgt]
          have hsuppC1 : HasCompactSupport (deriv hyC) := hsuppC0.deriv
          have hsuppC2 : HasCompactSupport (deriv (deriv hyC)) := hsuppC1.deriv
          have hint0 : Integrable hyC := hcdC.continuous.integrable_of_hasCompactSupport hsuppC0
          have hint1 : Integrable (deriv hyC) :=
            (hcdC.continuous_deriv (by simp)).integrable_of_hasCompactSupport hsuppC1
          have hcd1C : ContDiff ℝ 1 (deriv hyC) :=
            (contDiff_succ_iff_deriv (n := 1)).mp hcdC |>.2.2
          have hint2 : Integrable (deriv (deriv hyC)) :=
            (hcd1C.continuous_deriv (by simp)).integrable_of_hasCompactSupport hsuppC2
          have hdiff0 : Differentiable ℝ hyC := hcdC.differentiable (by simp)
          have hdiff1 : Differentiable ℝ (deriv hyC) := hcd1C.differentiable (by simp)
          have hf1 := congrFun (Real.fourier_deriv hint0 hdiff0 hint1) (η 0)
          have hf2 := congrFun (Real.fourier_deriv hint1 hdiff1 hint2) (η 0)
          rw [hf1] at hf2
          have hnorm_eq : ‖𝓕 (deriv (deriv hyC)) (η 0)‖ =
              (2 * π * |η 0|) ^ 2 * ‖𝓕 hyC (η 0)‖ := by
            rw [hf2]
            simp [smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg pi_pos.le]
            ring
          rw [← hnorm_eq]
          have hle : ‖𝓕 (deriv (deriv hyC)) (η 0)‖ ≤ ∫ x : ℝ, ‖deriv (deriv hyC) x‖ := by
            rw [Real.fourier_eq]
            refine (norm_integral_le_integral_norm _).trans_eq ?_
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            simp [Circle.smul_def]
          have hd2_eq : ∀ x, ‖deriv (deriv hyC) x‖ = |deriv (deriv hy) x| := fun x => by
            have h1 : deriv hyC = fun t => ((deriv hy t : ℝ) : ℂ) := by
              funext t
              exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
                ((hcd.differentiable (by simp) t).hasDerivAt)).deriv
            have h2 : deriv (deriv hyC) x = ((deriv (deriv hy) x : ℝ) : ℂ) := by
              rw [h1]
              have hcd1 : ContDiff ℝ 1 (deriv hy) :=
                (contDiff_succ_iff_deriv (n := 1)).mp hcd |>.2.2
              exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
                ((hcd1.differentiable (by simp) x).hasDerivAt)).deriv
            rw [h2, Complex.norm_real, Real.norm_eq_abs]
          simpa only [hd2_eq] using hle
        have hF_norm : (2 * π * |η 0|) ^ 2 * ‖𝓕 HoutE η‖ ≤ 16 * K * ‖η‖ := by
          rw [hF_eq]
          have hbd_int : Integrable (fun y : ℝ => ‖𝓕 (fun x : ℝ => (Hout (x, y) : ℂ)) (η 0)‖) := by
            have hdom : Integrable (fun y : ℝ => ∫ x : ℝ, |Hout (x, y)|) :=
              hHout_int.norm.integral_prod_right
            refine hdom.mono' ?_ (Eventually.of_forall fun y => ?_)
            · have hmeas : AEStronglyMeasurable (fun y : ℝ =>
                  (Real.fourierChar (-(y * η 1)) : ℂ) *
                    𝓕 (fun x : ℝ => (Hout (x, y) : ℂ)) (η 0)) volume := by
                have h := hint_prod.integral_prod_right.aestronglyMeasurable
                refine h.congr (Eventually.of_forall fun y => ?_)
                dsimp only
                rw [Real.fourier_eq, ← integral_const_mul]
                refine integral_congr_ae (Eventually.of_forall fun x => ?_)
                have hix : inner ℝ x (η 0) = x * η 0 := by simp [RCLike.inner_apply, mul_comm]
                simp only [hix, Circle.smul_def, smul_eq_mul, neg_add, AddChar.map_add_eq_mul,
                  Circle.coe_mul]
                ring
              refine hmeas.norm.congr (Eventually.of_forall fun y => ?_)
              dsimp only
              rw [norm_mul, Circle.norm_coe, one_mul]
            · rw [Real.norm_of_nonneg (norm_nonneg _)]
              rw [Real.fourier_eq]
              refine (norm_integral_le_integral_norm _).trans_eq ?_
              refine integral_congr_ae (Eventually.of_forall fun x => ?_)
              simp [Circle.smul_def, Complex.norm_real, Real.norm_eq_abs]
          have htri : ‖∫ y : ℝ, (Real.fourierChar (-(y * η 1)) : ℂ) *
              𝓕 (fun x : ℝ => (Hout (x, y) : ℂ)) (η 0)‖ ≤
              ∫ y : ℝ, ‖𝓕 (fun x : ℝ => (Hout (x, y) : ℂ)) (η 0)‖ := by
            refine (norm_integral_le_integral_norm _).trans_eq ?_
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            dsimp only
            rw [norm_mul, Circle.norm_coe, one_mul]
          set S : Set (ℝ × ℝ) := {z | r / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
          have hS : MeasurableSet S :=
            (measurableSet_le measurable_const continuous_norm.measurable).inter
              (measurableSet_le continuous_norm.measurable measurable_const)
          set G : ℝ × ℝ → ℝ := Set.indicator S (fun z => K * (‖z‖ ^ (3 : ℕ))⁻¹)
          have hG_nn : ∀ z, 0 ≤ G z := fun z =>
            Set.indicator_nonneg (fun _ _ => by positivity) z
          have hG_meas : Measurable G :=
            (measurable_const.mul (continuous_norm.measurable.pow_const 3).inv).indicator hS
          have hG_lint : ∫⁻ z, ENNReal.ofReal (G z) ≤ ENNReal.ofReal (16 * K * ‖η‖) := by
            calc ∫⁻ z, ENNReal.ofReal (G z)
                = ∫⁻ z in S, ENNReal.ofReal (K * (‖z‖ ^ (3 : ℕ))⁻¹) := by
                  rw [← lintegral_indicator hS]
                  refine lintegral_congr fun z => ?_
                  by_cases hz : z ∈ S
                  · rw [Set.indicator_of_mem hz]; simp only [G, Set.indicator_of_mem hz]
                  · rw [Set.indicator_of_notMem hz]; simp only [G, Set.indicator_of_notMem hz, ENNReal.ofReal_zero]
              _ = ENNReal.ofReal K * ∫⁻ z in S, ENNReal.ofReal ((‖z‖ ^ (3 : ℕ))⁻¹) := by
                  simp_rw [ENNReal.ofReal_mul hKpos.le]
                  exact lintegral_const_mul _
                    (ENNReal.continuous_ofReal.measurable.comp (continuous_norm.measurable.pow_const 3).inv)
              _ ≤ ENNReal.ofReal K * ENNReal.ofReal (8 / (r / 2)) := by
                  gcongr; exact lintegral_inv_max_cube_on_annulus (half_pos hr0) (by linarith)
              _ = ENNReal.ofReal (16 * K * ‖η‖) := by
                  rw [← ENNReal.ofReal_mul hKpos.le, hrdef]
                  congr 1; field_simp; ring
          have hG_int : Integrable G := by
            refine ⟨hG_meas.aestronglyMeasurable, ?_⟩
            rw [hasFiniteIntegral_def]
            simp_rw [Real.eNorm_eq_ofReal_abs]
            have heq : (fun z => ENNReal.ofReal |G z|) = fun z => ENNReal.ofReal (G z) := by
              funext z; rw [abs_of_nonneg (hG_nn z)]
            rw [heq]
            exact hG_lint.trans_lt ENNReal.ofReal_lt_top
          have hG_int_le : ∫ z, G z ≤ 16 * K * ‖η‖ := by
            rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ 16 * K * ‖η‖),
              ← ENNReal.toReal_ofReal (integral_nonneg hG_nn)]
            apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
            rw [ofReal_integral_eq_lintegral_ofReal hG_int (Eventually.of_forall hG_nn)]
            exact hG_lint
          have hG_y_int : Integrable (fun y : ℝ => ∫ x : ℝ, G (x, y)) :=
            hG_int.integral_prod_right
          have hstep : ∀ y : ℝ, (2 * π * |η 0|) ^ 2 * ‖𝓕 (fun x : ℝ => (Hout (x, y) : ℂ)) (η 0)‖ ≤
              ∫ x : ℝ, G (x, y) := by
            intro y
            refine (h1d y).trans ?_
            obtain ⟨hcd, hsupp0, hbd2⟩ := hK hr0 hr1 y
            have hsupp2 : HasCompactSupport (deriv (deriv fun t => Hout (t, y))) := by
              have h0 : HasCompactSupport (fun t => Hout (t, y)) := by
                refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1)) fun x hx => ?_
                by_contra hnot; apply hx
                have hgt : 1 < |x| := by
                  rw [mem_Icc] at hnot; push Not at hnot
                  rcases lt_or_ge x (-1) with h1 | h1
                  · rw [abs_of_neg (by linarith)]; linarith
                  · have := hnot h1; rw [abs_of_nonneg (by linarith)]; linarith
                exact hsupp0 x hgt
              exact h0.deriv.deriv
            have hint_lhs : Integrable (fun x : ℝ => |deriv (deriv (fun t => Hout (t, y))) x|) := by
              have hcd1 : ContDiff ℝ 1 (deriv (fun t => Hout (t, y))) :=
                (contDiff_succ_iff_deriv (n := 1)).mp hcd |>.2.2
              exact (hcd1.continuous_deriv (by simp)).norm.integrable_of_hasCompactSupport hsupp2.norm
            have hint_rhs : Integrable (fun x : ℝ => G (x, y)) := by
              have hmeas_x : Measurable (fun x : ℝ => G (x, y)) :=
                hG_meas.comp (measurable_id.prodMk measurable_const)
              refine ⟨hmeas_x.aestronglyMeasurable, ?_⟩
              rw [hasFiniteIntegral_def]
              simp_rw [Real.eNorm_eq_ofReal_abs]
              have hle_c : ∀ x : ℝ, ENNReal.ofReal |G (x, y)| ≤
                  Set.indicator (Icc (-1) 1) (fun _ => ENNReal.ofReal (K * ((r / 2) ^ (3 : ℕ))⁻¹)) x := by
                intro x
                rw [abs_of_nonneg (hG_nn (x, y))]
                by_cases hx : (x, y) ∈ S
                · have hxI : x ∈ Icc (-1) 1 := by
                    have h1 : |x| ≤ ‖(x, y)‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
                    exact abs_le.1 (h1.trans hx.2)
                  rw [Set.indicator_of_mem hxI]
                  simp only [G, Set.indicator_of_mem hx]
                  apply ENNReal.ofReal_le_ofReal
                  have hr2 : 0 < r / 2 := half_pos hr0
                  gcongr
                  exact hx.1
                · simp only [G, Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
                  exact zero_le
              calc ∫⁻ x, ENNReal.ofReal |G (x, y)|
                  ≤ ∫⁻ x, Set.indicator (Icc (-1) 1)
                      (fun _ => ENNReal.ofReal (K * ((r / 2) ^ (3 : ℕ))⁻¹)) x := lintegral_mono hle_c
                _ = ENNReal.ofReal (K * ((r / 2) ^ (3 : ℕ))⁻¹) * volume (Icc (-1 : ℝ) 1) := by
                    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
                _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
            refine integral_mono hint_lhs hint_rhs fun x => ?_
            refine (hbd2 x).trans_eq ?_
            by_cases hx : (x, y) ∈ S
            · rw [show G (x, y) = K * (‖(x, y)‖ ^ (3 : ℕ))⁻¹ from Set.indicator_of_mem hx _]
              have hx' : r / 2 ≤ ‖(x, y)‖ ∧ ‖(x, y)‖ ≤ 1 := hx
              simp only [hx', and_self, ↓reduceIte]
            · rw [show G (x, y) = 0 from Set.indicator_of_notMem hx _]
              have hx' : ¬(r / 2 ≤ ‖(x, y)‖ ∧ ‖(x, y)‖ ≤ 1) := hx
              simp only [hx', ↓reduceIte]
          calc (2 * π * |η 0|) ^ 2 * ‖∫ y : ℝ, (Real.fourierChar (-(y * η 1)) : ℂ) *
                𝓕 (fun x : ℝ => (Hout (x, y) : ℂ)) (η 0)‖
              ≤ (2 * π * |η 0|) ^ 2 * ∫ y : ℝ, ‖𝓕 (fun x : ℝ => (Hout (x, y) : ℂ)) (η 0)‖ := by
                gcongr
            _ = ∫ y : ℝ, (2 * π * |η 0|) ^ 2 * ‖𝓕 (fun x : ℝ => (Hout (x, y) : ℂ)) (η 0)‖ :=
                (integral_const_mul _ _).symm
            _ ≤ ∫ y : ℝ, ∫ x : ℝ, G (x, y) :=
                integral_mono (hbd_int.const_mul _) hG_y_int hstep
            _ = ∫ z : ℝ × ℝ, G z := (integral_prod_symm _ hG_int).symm
            _ ≤ 16 * K * ‖η‖ := hG_int_le
        have hden_ge : π ^ 2 * ‖η‖ ^ 2 ≤ (2 * π * |η 0|) ^ 2 := by
          have h1 : π * ‖η‖ ≤ 2 * π * |η 0| := by nlinarith [pi_pos]
          calc π ^ 2 * ‖η‖ ^ 2 = (π * ‖η‖) ^ 2 := by ring
            _ ≤ (2 * π * |η 0|) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        have hle1 : (π ^ 2 * ‖η‖ ^ 2) * ‖𝓕 HoutE η‖ ≤ 16 * K * ‖η‖ :=
          (mul_le_mul_of_nonneg_right hden_ge (norm_nonneg _)).trans hF_norm
        have hle2 : ‖𝓕 HoutE η‖ * ‖η‖ * π ^ 2 ≤ 16 * K := by
          have hmul : ‖η‖ * (‖𝓕 HoutE η‖ * ‖η‖ * π ^ 2) ≤ ‖η‖ * (16 * K) := by
            calc ‖η‖ * (‖𝓕 HoutE η‖ * ‖η‖ * π ^ 2)
                = (π ^ 2 * ‖η‖ ^ 2) * ‖𝓕 HoutE η‖ := by ring
              _ ≤ 16 * K * ‖η‖ := hle1
              _ = ‖η‖ * (16 * K) := by ring
          exact le_of_mul_le_mul_left hmul hηpos
        have hpi2 : (0 : ℝ) < π ^ 2 := by positivity
        rw [le_div_iff₀ hηpos, le_div_iff₀ hpi2]
        exact hle2
      -- Combine inner + outer
      have hF_add : 𝓕 (GcutE ϱ) η = 𝓕 HinE η + 𝓕 HoutE η := by
        rw [hsplit, Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
        have h1 : Integrable (fun z : E2 => Real.fourierChar (-inner ℝ z η) • HinE z) := by
          refine hHinE_int.norm.mono' ?_ (Eventually.of_forall fun z => by simp [Circle.smul_def])
          have hc : Continuous fun z : E2 => (Real.fourierChar (-inner ℝ z η) : ℂ) := by fun_prop
          have heq : (fun z : E2 => Real.fourierChar (-inner ℝ z η) • HinE z) =
              fun z => (Real.fourierChar (-inner ℝ z η) : ℂ) * HinE z := by
            funext z; simp [Circle.smul_def]
          rw [heq]; exact hc.aestronglyMeasurable.mul hHinE_int.aestronglyMeasurable
        have h2 : Integrable (fun z : E2 => Real.fourierChar (-inner ℝ z η) • HoutE z) := by
          refine hHoutE_int.norm.mono' ?_ (Eventually.of_forall fun z => by simp [Circle.smul_def])
          have hc : Continuous fun z : E2 => (Real.fourierChar (-inner ℝ z η) : ℂ) := by fun_prop
          have heq : (fun z : E2 => Real.fourierChar (-inner ℝ z η) • HoutE z) =
              fun z => (Real.fourierChar (-inner ℝ z η) : ℂ) * HoutE z := by
            funext z; simp [Circle.smul_def]
          rw [heq]; exact hc.aestronglyMeasurable.mul hHoutE_int.aestronglyMeasurable
        rw [← integral_add h1 h2]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [Pi.add_apply, smul_add]
      have htri : ‖𝓕 (GcutE ϱ) η‖ ≤ ‖𝓕 HinE η‖ + ‖𝓕 HoutE η‖ := by
        rw [hF_add]; exact norm_add_le _ _
      calc ‖η‖ * ‖𝓕 (GcutE ϱ) η‖
          ≤ ‖η‖ * (4 / (π * ‖η‖) + (16 * K / π ^ 2) / ‖η‖) := by gcongr; linarith
        _ = 4 / π + 16 * K / π ^ 2 := by field_simp
    -- Reduce general `ξ` to `|ξ 0| ≥ ‖ξ‖ / 2` using coordinate-swap symmetry of `GcutE ϱ`
    have hnorm_sum := norm_E2_le_abs_add ξ
    rcases le_or_gt (‖ξ‖ / 2) |ξ 0| with h0 | h0
    · exact (hmain_0 ξ hξ1 h0).trans (le_max_right _ _)
    · have h1 : ‖ξ‖ / 2 ≤ |ξ 1| := by linarith
      set ξ' : E2 := WithLp.toLp 2 ![ξ 1, ξ 0]
      have hξ'0 : ξ' 0 = ξ 1 := rfl
      have hξ'1 : ξ' 1 = ξ 0 := rfl
      have hnorm_eq : ‖ξ'‖ = ‖ξ‖ := by
        have hsq : ‖ξ'‖ ^ 2 = ‖ξ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [hξ'0, hξ'1, add_comm]
        nlinarith [norm_nonneg ξ', norm_nonneg ξ]
      have hF_swap : 𝓕 (GcutE ϱ) ξ' = 𝓕 (GcutE ϱ) ξ := by
        rw [Real.fourier_eq, Real.fourier_eq]
        have ha := mp_eProd.integral_comp eProd.measurableEmbedding
          (fun p : ℝ × ℝ => (Real.fourierChar (-(p.1 * ξ' 0 + p.2 * ξ' 1)) : ℂ) * (Gcut ϱ 1 p : ℂ))
        have hb := mp_eProd.integral_comp eProd.measurableEmbedding
          (fun p : ℝ × ℝ => (Real.fourierChar (-(p.1 * ξ 0 + p.2 * ξ 1)) : ℂ) * (Gcut ϱ 1 p : ℂ))
        have hc1 : ∫ z : E2, Real.fourierChar (-inner ℝ z ξ') • GcutE ϱ z =
            ∫ z : E2, (Real.fourierChar (-((eProd z).1 * ξ' 0 + (eProd z).2 * ξ' 1)) : ℂ) *
              (Gcut ϱ 1 (eProd z) : ℂ) :=
          integral_congr_ae (Eventually.of_forall fun z => by
            simp only [eProd_apply, inner_E2_eq, GcutE, Circle.smul_def, smul_eq_mul])
        have hc2 : ∫ z : E2, Real.fourierChar (-inner ℝ z ξ) • GcutE ϱ z =
            ∫ z : E2, (Real.fourierChar (-((eProd z).1 * ξ 0 + (eProd z).2 * ξ 1)) : ℂ) *
              (Gcut ϱ 1 (eProd z) : ℂ) :=
          integral_congr_ae (Eventually.of_forall fun z => by
            simp only [eProd_apply, inner_E2_eq, GcutE, Circle.smul_def, smul_eq_mul])
        rw [hc1, hc2, ha, hb]
        have hswap := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
          (ν := (volume : Measure ℝ))).integral_comp MeasurableEquiv.prodComm.measurableEmbedding
          (fun p : ℝ × ℝ => (Real.fourierChar (-(p.1 * ξ 0 + p.2 * ξ 1)) : ℂ) * (Gcut ϱ 1 p : ℂ))
        rw [← Measure.volume_eq_prod] at hswap
        rw [← hswap]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        change (Real.fourierChar (-(p.1 * ξ' 0 + p.2 * ξ' 1)) : ℂ) * (Gcut ϱ 1 p : ℂ) =
          (Real.fourierChar (-(p.2 * ξ 0 + p.1 * ξ 1)) : ℂ) * (Gcut ϱ 1 (p.2, p.1) : ℂ)
        rw [hξ'0, hξ'1]
        congr 1
        · congr 2; ring
        · congr 1; simp only [Gcut]; ring_nf
      rw [← hnorm_eq, ← hF_swap]
      exact (hmain_0 ξ' (hnorm_eq.symm ▸ hξ1) (by rw [hξ'0, hnorm_eq]; exact h1)).trans
        (le_max_right _ _)

/-! ### 5. Plancherel closure for `CZ_Kd_L2_bound` (Category B2a) -/

private lemma L2_conv_dir_unit (ϱ : GevreyBump) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ ξ : E2, ‖ξ‖ * ‖𝓕 (GcutE ϱ) ξ‖ ≤ M)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f)
    {v : ℝ × ℝ} (hv : v.1 ^ 2 + v.2 ^ 2 = 1) :
    Integrable (fun z : ℝ × ℝ => (∫ y : ℝ × ℝ, Gcut ϱ 1 y * fderiv ℝ f (z - y) v) ^ 2) ∧
    ∫ z : ℝ × ℝ, (∫ y : ℝ × ℝ, Gcut ϱ 1 y * fderiv ℝ f (z - y) v) ^ 2 ≤
      (2 * π * M) ^ 2 * ∫ z : ℝ × ℝ, f z ^ 2 := by
  set fE : E2 → ℂ := fun z => (f (z 0, z 1) : ℂ)
  set vE : E2 := WithLp.toLp 2 ![v.1, v.2]
  have hvE0 : vE 0 = v.1 := rfl
  have hvE1 : vE 1 = v.2 := rfl
  have hvE_norm : ‖vE‖ = 1 := by
    have hsq : ‖vE‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [hvE0, hvE1, Real.norm_eq_abs, sq_abs, hv]
    nlinarith [norm_nonneg vE]
  set dfE : E2 → ℂ := fun z => (fderiv ℝ f (z 0, z 1) v : ℂ)
  have hcdE : ContDiff ℝ 1 fE :=
    Complex.ofRealCLM.contDiff.comp (hf.comp eProdCLM.contDiff)
  have hsuppE : HasCompactSupport fE :=
    (hsupp.comp_homeomorph eProdCLM.toHomeomorph).comp_left Complex.ofReal_zero
  have hfE_int : Integrable fE := hcdE.continuous.integrable_of_hasCompactSupport hsuppE
  have hfE_L2 : MemLp fE 2 volume := hcdE.continuous.memLp_of_hasCompactSupport hsuppE
  have hdfE_eq : ∀ z : E2, dfE z = fderiv ℝ fE z vE := fun z => by
    have h1 : HasFDerivAt fE
        ((Complex.ofRealCLM.comp (fderiv ℝ f (z 0, z 1))).comp
          eProdCLM.toContinuousLinearMap) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z
        ((hf.differentiable (by simp) _).hasFDerivAt.comp z eProdCLM.hasFDerivAt)
    rw [h1.fderiv]
    simp only [dfE, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      ContinuousLinearEquiv.coe_coe, eProdCLM_apply, hvE0, hvE1, Prod.mk.eta]
  have hdfE_cont : Continuous dfE := by
    have heq : dfE = fun z => fderiv ℝ fE z vE := funext hdfE_eq
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℂ vE).continuous.comp (hcdE.continuous_fderiv (by simp))
  have hdfE_supp : HasCompactSupport dfE := by
    have heq : dfE = fun z => fderiv ℝ fE z vE := funext hdfE_eq
    rw [heq]
    exact (hsuppE.fderiv ℝ).comp_left (g := fun L : E2 →L[ℝ] ℂ => L vE) rfl
  have hdfE_int : Integrable dfE := hdfE_cont.integrable_of_hasCompactSupport hdfE_supp
  have hdfE_L2 : MemLp dfE 2 volume := hdfE_cont.memLp_of_hasCompactSupport hdfE_supp
  set convE : E2 → ℂ := convolution (GcutE ϱ) dfE (ContinuousLinearMap.mul ℂ ℂ) volume
  have hG_int : Integrable (GcutE ϱ) := integrable_GcutE ϱ
  have hconv_int : Integrable convE :=
    hG_int.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hdfE_int
  have hconv_L2 : MemLp convE 2 volume :=
    (memLp_one_iff_integrable.2 hG_int).memLp_convolution (ContinuousLinearMap.mul ℂ ℂ)
      hdfE_L2 le_rfl (by norm_num) (by norm_num)
  have hconv_eq : ∀ z : E2,
      convE z = ((∫ y : ℝ × ℝ, Gcut ϱ 1 y * fderiv ℝ f ((z 0, z 1) - y) v : ℝ) : ℂ) := by
    intro z
    rw [show convE z = ∫ w : E2, GcutE ϱ w * dfE (z - w) from rfl]
    have h1 := mp_eProd.integral_comp eProd.measurableEmbedding
      (fun y : ℝ × ℝ => ((Gcut ϱ 1 y * fderiv ℝ f ((z 0, z 1) - y) v : ℝ) : ℂ))
    have hc : ∫ w : E2, GcutE ϱ w * dfE (z - w) =
        ∫ w : E2, ((Gcut ϱ 1 (eProd w) * fderiv ℝ f ((z 0, z 1) - eProd w) v : ℝ) : ℂ) :=
      integral_congr_ae (Eventually.of_forall fun w => by
        simp only [eProd_apply, GcutE, dfE, Complex.ofReal_mul, PiLp.sub_apply, Prod.mk_sub_mk])
    rw [hc, h1]
    exact integral_ofReal
  have hF_dfE : ∀ ξ : E2, 𝓕 dfE ξ = (2 * π * Complex.I * inner ℝ ξ vE) * 𝓕 fE ξ := by
    intro ξ
    have hf'_int : Integrable (fderiv ℝ fE) :=
      (hcdE.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hsuppE.fderiv ℝ)
    have hfd := congrFun (Real.fourier_fderiv hfE_int (hcdE.differentiable (by simp)) hf'_int) ξ
    have heval := congrArg (fun L : E2 →L[ℝ] ℂ => L vE) hfd
    have hL : (𝓕 (fderiv ℝ fE) ξ) vE = 𝓕 dfE ξ := by
      rw [Real.fourier_eq, Real.fourier_eq]
      have hint : Integrable (fun z : E2 => Real.fourierChar (-inner ℝ z ξ) • fderiv ℝ fE z) := by
        refine hf'_int.norm.mono' ?_ (Eventually.of_forall fun z => ?_)
        · have hc : Continuous fun z : E2 => (Real.fourierChar (-inner ℝ z ξ) : ℂ) := by fun_prop
          have heq : (fun z : E2 => Real.fourierChar (-inner ℝ z ξ) • fderiv ℝ fE z) =
              fun z => (Real.fourierChar (-inner ℝ z ξ) : ℂ) • fderiv ℝ fE z := by
            funext z; ext u; simp [Circle.smul_def]
          rw [heq]; exact hc.aestronglyMeasurable.smul hf'_int.aestronglyMeasurable
        · rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
      have h := ContinuousLinearMap.integral_apply hint vE
      rw [h]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp [hdfE_eq z, Circle.smul_def]
    rw [← hL, heval]
    change (-(2 * π * Complex.I) • (((-innerSL ℝ) ξ).smulRight (𝓕 fE ξ))) vE = _
    simp [Complex.real_smul]
    ring
  have hF_conv_bd : ∀ ξ : E2, ‖𝓕 convE ξ‖ ≤ (2 * π * M) * ‖𝓕 fE ξ‖ := by
    intro ξ
    rw [Real.fourier_mul_convolution_eq hG_int hdfE_int ξ, hF_dfE ξ, norm_mul, norm_mul]
    have h1 : ‖(2 * π * Complex.I * (inner ℝ ξ vE : ℂ))‖ = 2 * π * |inner ℝ ξ vE| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_of_nonneg pi_pos.le, Real.norm_eq_abs]
    rw [h1]
    have hcs : |inner ℝ ξ vE| ≤ ‖ξ‖ := by
      simpa [hvE_norm] using abs_real_inner_le_norm ξ vE
    calc ‖𝓕 (GcutE ϱ) ξ‖ * (2 * π * |inner ℝ ξ vE| * ‖𝓕 fE ξ‖)
        ≤ ‖𝓕 (GcutE ϱ) ξ‖ * (2 * π * ‖ξ‖ * ‖𝓕 fE ξ‖) := by gcongr
      _ = 2 * π * (‖ξ‖ * ‖𝓕 (GcutE ϱ) ξ‖) * ‖𝓕 fE ξ‖ := by ring
      _ ≤ 2 * π * M * ‖𝓕 fE ξ‖ := by gcongr; exact hM ξ
  have heLp : eLpNorm convE 2 volume ≤ ENNReal.ofReal (2 * π * M) * eLpNorm fE 2 volume := by
    rw [← hconv_int.eLpNorm_fourier_two_eq hconv_L2, ← hfE_int.eLpNorm_fourier_two_eq hfE_L2]
    have hmono : eLpNorm (𝓕 convE) 2 volume ≤
        eLpNorm ((2 * π * M) • 𝓕 fE) 2 volume := by
      refine eLpNorm_mono (hconv_int.continuous_fourier.aestronglyMeasurable) fun ξ => ?_
      simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * π * M)]
      exact hF_conv_bd ξ
    refine hmono.trans ?_
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * π * M)]
  have hconv_sq_E : Integrable (fun z : E2 => ‖convE z‖ ^ 2) := hconv_L2.norm.integrable_sq
  have hfE_sq_E : Integrable (fun z : E2 => ‖fE z‖ ^ 2) := hfE_L2.norm.integrable_sq
  have hconv_sq_prod : Integrable (fun z : ℝ × ℝ =>
      (∫ y : ℝ × ℝ, Gcut ϱ 1 y * fderiv ℝ f (z - y) v) ^ 2) := by
    refine (mp_eProd.integrable_comp_emb eProd.measurableEmbedding).1 ?_
    refine hconv_sq_E.congr (Eventually.of_forall fun z => ?_)
    simp only [Function.comp_apply, eProd_apply]
    rw [hconv_eq z, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨hconv_sq_prod, ?_⟩
  have hI_lhs : ∫ z : ℝ × ℝ, (∫ y : ℝ × ℝ, Gcut ϱ 1 y * fderiv ℝ f (z - y) v) ^ 2 =
      ∫ z : E2, ‖convE z‖ ^ 2 := by
    have h1 := mp_eProd.integral_comp eProd.measurableEmbedding
      (fun z : ℝ × ℝ => (∫ y : ℝ × ℝ, Gcut ϱ 1 y * fderiv ℝ f (z - y) v) ^ 2)
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [eProd_apply]
    rw [hconv_eq z, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hI_rhs : ∫ z : ℝ × ℝ, f z ^ 2 = ∫ z : E2, ‖fE z‖ ^ 2 := by
    have h1 := mp_eProd.integral_comp eProd.measurableEmbedding (fun z : ℝ × ℝ => f z ^ 2)
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp [fE, eProd_apply, Complex.norm_real, sq_abs]
  rw [hI_lhs, hI_rhs]
  have hsq_eq : ∀ {g : E2 → ℂ}, MemLp g 2 volume →
      (∫ z : E2, ‖g z‖ ^ 2) = (eLpNorm g 2 volume).toReal ^ 2 := by
    intro g hg
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      hg.norm.integrable_sq.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal,
      ← eNorm_eq_nnNorm]
  rw [hsq_eq hconv_L2, hsq_eq hfE_L2]
  have hle_real : (eLpNorm convE 2 volume).toReal ≤ (2 * π * M) * (eLpNorm fE 2 volume).toReal := by
    have hne : ENNReal.ofReal (2 * π * M) * eLpNorm fE 2 volume ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfE_L2.eLpNorm_lt_top.ne
    have h := ENNReal.toReal_mono hne heLp
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
  have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hle_real 2
  simpa [mul_pow] using hsq

/-- **Category B2a (`CZ_Kd_L2_bound`):** Uniform `L²(ℝ²)` bound for `K_d`, proved unconditionally
with zero `sorry` and strictly standard Lean axioms. -/
theorem Kd_L2_bound_proved (ϱ : GevreyBump) :
    ∃ C : ℝ, ∀ d : ℝ, 0 < d → ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      Integrable (fun z => ‖Kd ϱ d f z‖ ^ 2) ∧
      ∫ z, ‖Kd ϱ d f z‖ ^ 2 ≤ C * ∫ z, f z ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := exists_fourier_GcutE_bound ϱ
  refine ⟨2 * (2 * π * M) ^ 2, fun d hd f hf hsupp => ?_⟩
  have hunit : ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      Integrable (fun z => ‖Kd ϱ 1 g z‖ ^ (2 : ℝ)) ∧
      ∫ z, ‖Kd ϱ 1 g z‖ ^ (2 : ℝ) ≤ (2 * (2 * π * M) ^ 2) * ∫ z, |g z| ^ (2 : ℝ) := by
    intro g hg hgsupp
    simp_rw [Real.rpow_two]
    obtain ⟨hi1, hb1⟩ := L2_conv_dir_unit ϱ hM0 hM hg hgsupp (v := (0, 1)) (by norm_num)
    obtain ⟨hi2, hb2⟩ := L2_conv_dir_unit ϱ hM0 hM hg hgsupp (v := (1, 0)) (by norm_num)
    have hpt : ∀ z : ℝ × ℝ, ‖Kd ϱ 1 g z‖ ^ 2 ≤
        (∫ y : ℝ × ℝ, Gcut ϱ 1 y * fderiv ℝ g (z - y) (0, 1)) ^ 2 +
        (∫ y : ℝ × ℝ, Gcut ϱ 1 y * fderiv ℝ g (z - y) (1, 0)) ^ 2 := by
      intro z
      rw [Kd_one_apply ϱ hg hgsupp z, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
      rcases le_total |∫ y, Gcut ϱ 1 y * fderiv ℝ g (z - y) (0, 1)|
        |∫ y, Gcut ϱ 1 y * fderiv ℝ g (z - y) (1, 0)| with h | h
      · rw [max_eq_right h, sq_abs]; linarith [sq_nonneg (∫ y, Gcut ϱ 1 y * fderiv ℝ g (z - y) (0, 1))]
      · rw [max_eq_left h, sq_abs]; linarith [sq_nonneg (∫ y, Gcut ϱ 1 y * fderiv ℝ g (z - y) (1, 0))]
    have hcont_dir : ∀ v : ℝ × ℝ, ‖v‖ = 1 →
        Continuous (fun z : ℝ × ℝ => ∫ y : ℝ × ℝ, Gcut ϱ 1 y * fderiv ℝ g (z - y) v) := by
      intro v hv
      have hg'c : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
      obtain ⟨M1, hM1⟩ := hg'c.bounded_above_of_compact_support (hgsupp.fderiv ℝ)
      refine continuous_of_dominated (bound := fun y => max M1 0 * ‖Gcut ϱ 1 y‖) ?_ ?_
        ((integrable_Gcut_one ϱ).norm.const_mul (max M1 0)) ?_
      · intro z
        exact (integrable_Gcut_one ϱ).aestronglyMeasurable.mul
          (((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
            (hg'c.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      · intro z
        refine Eventually.of_forall fun y => ?_
        rw [norm_mul]
        have hle : ‖fderiv ℝ g (z - y) v‖ ≤ max M1 0 := by
          have := (fderiv ℝ g (z - y)).le_opNorm v
          rw [hv, mul_one] at this
          exact this.trans ((hM1 _).trans (le_max_left _ _))
        calc ‖Gcut ϱ 1 y‖ * ‖fderiv ℝ g (z - y) v‖
            ≤ ‖Gcut ϱ 1 y‖ * max M1 0 := by gcongr
          _ = max M1 0 * ‖Gcut ϱ 1 y‖ := mul_comm _ _
      · refine Eventually.of_forall fun y => ?_
        exact continuous_const.mul ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
          (hg'c.comp (continuous_id.sub continuous_const)))
    have hcont_Kd : Continuous (Kd ϱ 1 g) := by
      have heq : Kd ϱ 1 g = fun z =>
          (-(∫ y, Gcut ϱ 1 y * fderiv ℝ g (z - y) (0, 1)),
           ∫ y, Gcut ϱ 1 y * fderiv ℝ g (z - y) (1, 0)) := funext (Kd_one_apply ϱ hg hgsupp)
      rw [heq]
      exact (hcont_dir (0, 1) (by simp [Prod.norm_def])).neg.prodMk
        (hcont_dir (1, 0) (by simp [Prod.norm_def]))
    have hiKd : Integrable (fun z => ‖Kd ϱ 1 g z‖ ^ 2) :=
      (hi1.add hi2).mono' (hcont_Kd.norm.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt z)
    refine ⟨hiKd, ?_⟩
    calc ∫ z, ‖Kd ϱ 1 g z‖ ^ 2
        ≤ ∫ z, ((∫ y, Gcut ϱ 1 y * fderiv ℝ g (z - y) (0, 1)) ^ 2 +
            (∫ y, Gcut ϱ 1 y * fderiv ℝ g (z - y) (1, 0)) ^ 2) :=
          integral_mono hiKd (hi1.add hi2) hpt
      _ = (∫ z, (∫ y, Gcut ϱ 1 y * fderiv ℝ g (z - y) (0, 1)) ^ 2) +
          (∫ z, (∫ y, Gcut ϱ 1 y * fderiv ℝ g (z - y) (1, 0)) ^ 2) := integral_add hi1 hi2
      _ ≤ ((2 * π * M) ^ 2 * ∫ z, g z ^ 2) + ((2 * π * M) ^ 2 * ∫ z, g z ^ 2) :=
          add_le_add hb1 hb2
      _ = (2 * (2 * π * M) ^ 2) * ∫ z, |g z| ^ 2 := by simp_rw [sq_abs]; ring
  have hscaled := Kd_Lp_of_unit ϱ hunit hd hf hsupp
  simpa only [Real.rpow_two, sq_abs] using hscaled

end SQG.CZ
