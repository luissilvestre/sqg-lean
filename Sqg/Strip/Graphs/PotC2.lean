/-
Helper for `Sqg/Strip/Graphs.lean` (`variation_cut`, Lemma `l:variation`):
second-order differentiability and Schwarz symmetry of mixed partials for the cut-off potential
`P_pot (ε, z) = nearPotential ϱ d (fun w => θ (ε, w)) z` evaluated along a curve
`(ε, x) ↦ (ε, (x / lam, y + z₀ x + ε * f₀ x))`.
-/
import Sqg.Strip.Graphs.NearPot

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.PotC2

/-- First and second Fréchet derivatives of `P_pot (ε, z) = ∫ w, Gcut ϱ d w * θ (ε, z - w)`
on `Ioo (-δ₀) δ₀ ×ˢ univ`. -/
lemma nearPotential_param_c2 (ϱ : GevreyBump) {d δ₀ M K : ℝ} (hd : 0 < d)
    {θ : ℝ × (ℝ × ℝ) → ℝ} {θ' : ℝ × (ℝ × ℝ) → (ℝ × (ℝ × ℝ) →L[ℝ] ℝ)}
    (hθ_cont : ContinuousOn θ (Ioo (-δ₀) δ₀ ×ˢ univ))
    (hθ'_cont : ContinuousOn θ' (Ioo (-δ₀) δ₀ ×ˢ univ))
    (hθ_bdd : ∀ p ∈ Ioo (-δ₀) δ₀ ×ˢ (univ : Set (ℝ × ℝ)), |θ p| ≤ M)
    (hθ'_bdd : ∀ p ∈ Ioo (-δ₀) δ₀ ×ˢ (univ : Set (ℝ × ℝ)), ‖θ' p‖ ≤ M)
    (hθ_fd : ∀ p ∈ Ioo (-δ₀) δ₀ ×ˢ (univ : Set (ℝ × ℝ)), HasFDerivAt θ (θ' p) p)
    (hθ'_diff : ∀ p ∈ Ioo (-δ₀) δ₀ ×ˢ (univ : Set (ℝ × ℝ)), DifferentiableAt ℝ θ' p)
    (hθ''_bdd : ∀ p ∈ Ioo (-δ₀) δ₀ ×ˢ (univ : Set (ℝ × ℝ)), ‖fderiv ℝ θ' p‖ ≤ K) :
    let P_pot : ℝ × (ℝ × ℝ) → ℝ := fun p => nearPotential ϱ d (fun w => θ (p.1, w)) p.2
    let P_pot' : ℝ × (ℝ × ℝ) → (ℝ × (ℝ × ℝ) →L[ℝ] ℝ) :=
      fun p => ∫ w : ℝ × ℝ, Gcut ϱ d w • θ' (p.1, p.2 - w)
    (∀ p ∈ Ioo (-δ₀) δ₀ ×ˢ (univ : Set (ℝ × ℝ)), HasFDerivAt P_pot (P_pot' p) p) ∧
    (∀ p ∈ Ioo (-δ₀) δ₀ ×ˢ (univ : Set (ℝ × ℝ)), ∀ v : ℝ × (ℝ × ℝ),
      P_pot' p v = ∫ z' : ℝ × ℝ, Gcut ϱ d (p.2 - z') * θ' (p.1, z') v) ∧
    (∀ p ∈ Ioo (-δ₀) δ₀ ×ˢ (univ : Set (ℝ × ℝ)), DifferentiableAt ℝ P_pot' p) := by
  intro P_pot P_pot'
  let U : Set (ℝ × (ℝ × ℝ)) := Ioo (-δ₀) δ₀ ×ˢ (univ : Set (ℝ × ℝ))
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hP_eq : P_pot = fun p => ∫ w : ℝ × ℝ, Gcut ϱ d w * θ (p.1, p.2 - w) := by
    ext p; exact NearPot.nearPotential_eq_sub ϱ d (fun w => θ (p.1, w)) p.2
  have hGint := NearPot.Gcut_integrable ϱ hd
  -- 1. First derivative of `P_pot`
  have hP_fd : ∀ p₀ ∈ U, HasFDerivAt P_pot (P_pot' p₀) p₀ := by
    intro p₀ hp₀
    rw [hP_eq]
    have hU_nhds : U ∈ 𝓝 p₀ := hU_open.mem_nhds hp₀
    refine NearPot.hasFDerivAt_integral_Gcut ϱ hd hU_nhds M ?_
      (fun w => hθ_bdd (p₀.1, p₀.2 - w) ⟨hp₀.1, trivial⟩) ?_
      (fun p hp w => hθ'_bdd (p.1, p.2 - w) ⟨hp.1, trivial⟩) ?_
    · filter_upwards [hU_nhds] with p hp
      have hc : Continuous (fun w : ℝ × ℝ => θ (p.1, p.2 - w)) :=
        hθ_cont.comp_continuous (continuous_const.prodMk (continuous_const.sub continuous_id))
          (fun w => ⟨hp.1, trivial⟩)
      exact hc.aestronglyMeasurable
    · have hc : Continuous (fun w : ℝ × ℝ => θ' (p₀.1, p₀.2 - w)) :=
        hθ'_cont.comp_continuous (continuous_const.prodMk (continuous_const.sub continuous_id))
          (fun w => ⟨hp₀.1, trivial⟩)
      exact hc.aestronglyMeasurable
    · intro p hp w
      have hsub : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) => (q.1, q.2 - w))
          (ContinuousLinearMap.id ℝ (ℝ × (ℝ × ℝ))) p := by
        have h1 : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) => q - (0, w))
            (ContinuousLinearMap.id ℝ (ℝ × (ℝ × ℝ))) p :=
          (hasFDerivAt_id p).sub_const (0, w)
        convert h1 using 1
        ext q <;> simp
      have hcomp := (hθ_fd (p.1, p.2 - w) ⟨hp.1, trivial⟩).comp p hsub
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hcomp
  -- 2. Pointwise evaluation formula for `P_pot'`
  have hP'_eval : ∀ p₀ ∈ U, ∀ v : ℝ × (ℝ × ℝ),
      P_pot' p₀ v = ∫ z' : ℝ × ℝ, Gcut ϱ d (p₀.2 - z') * θ' (p₀.1, z') v := by
    intro p₀ hp₀ v
    have hc : Continuous (fun w : ℝ × ℝ => θ' (p₀.1, p₀.2 - w)) :=
      hθ'_cont.comp_continuous (continuous_const.prodMk (continuous_const.sub continuous_id))
        (fun w => ⟨hp₀.1, trivial⟩)
    have hint : Integrable (fun w : ℝ × ℝ => Gcut ϱ d w • θ' (p₀.1, p₀.2 - w)) volume := by
      refine (hGint.mul_const M).mono'
        ((NearPot.Gcut_measurable ϱ d).aestronglyMeasurable.smul hc.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun w => ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d w)]
      exact mul_le_mul_of_nonneg_left (hθ'_bdd (p₀.1, p₀.2 - w) ⟨hp₀.1, trivial⟩)
        (NearPot.Gcut_nonneg ϱ d w)
    have happ := ContinuousLinearMap.integral_apply hint v
    rw [show P_pot' p₀ v = (∫ w : ℝ × ℝ, Gcut ϱ d w • θ' (p₀.1, p₀.2 - w)) v from rfl, happ]
    simp only [smul_apply, smul_eq_mul]
    have hsub := MeasureTheory.integral_sub_left_eq_self
      (fun w : ℝ × ℝ => Gcut ϱ d w * θ' (p₀.1, p₀.2 - w) v) volume p₀.2
    simpa only [sub_sub_cancel] using hsub.symm
  -- 3. Differentiability of `P_pot'` on `U`
  have hP'_diff : ∀ p₀ ∈ U, DifferentiableAt ℝ P_pot' p₀ := by
    intro p₀ hp₀
    have hU_nhds : U ∈ 𝓝 p₀ := hU_open.mem_nhds hp₀
    have hmeas_fderiv : AEStronglyMeasurable (fun w : ℝ × ℝ => fderiv ℝ θ' (p₀.1, p₀.2 - w)) volume := by
      have hm1 : Measurable (fderiv ℝ θ') := measurable_fderiv ℝ θ'
      have hm2 : Measurable (fun w : ℝ × ℝ => (p₀.1, p₀.2 - w)) :=
        (continuous_const.prodMk (continuous_const.sub continuous_id)).measurable
      exact (hm1.comp hm2).aestronglyMeasurable
    have hfd := NearPot.hasFDerivAt_integral_Gcut_smul ϱ hd hU_nhds (max M K)
      (F := fun p w => θ' (p.1, p.2 - w)) (F' := fun p w => fderiv ℝ θ' (p.1, p.2 - w))
      ?_ (fun w => (hθ'_bdd (p₀.1, p₀.2 - w) ⟨hp₀.1, trivial⟩).trans (le_max_left _ _))
      hmeas_fderiv
      (fun p hp w => (hθ''_bdd (p.1, p.2 - w) ⟨hp.1, trivial⟩).trans (le_max_right _ _)) ?_
    · exact hfd.differentiableAt
    · filter_upwards [hU_nhds] with p hp
      have hc : Continuous (fun w : ℝ × ℝ => θ' (p.1, p.2 - w)) :=
        hθ'_cont.comp_continuous (continuous_const.prodMk (continuous_const.sub continuous_id))
          (fun w => ⟨hp.1, trivial⟩)
      exact hc.aestronglyMeasurable
    · intro p hp w
      have hsub : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) => (q.1, q.2 - w))
          (ContinuousLinearMap.id ℝ (ℝ × (ℝ × ℝ))) p := by
        have h1 : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) => q - (0, w))
            (ContinuousLinearMap.id ℝ (ℝ × (ℝ × ℝ))) p :=
          (hasFDerivAt_id p).sub_const (0, w)
        convert h1 using 1
        ext q <;> simp
      have hcomp := (hθ'_diff (p.1, p.2 - w) ⟨hp.1, trivial⟩).hasFDerivAt.comp p hsub
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hcomp
  exact ⟨hP_fd, hP'_eval, hP'_diff⟩

/-- Schwarz symmetry along a `C²` curve `γ(ε, x) = (ε, (x / lam, y + z₀ x + ε * f₀ x))`:
if `P_pot` is differentiable with derivative `P_pot'` near `γ(0, x₀)` and `P_pot'` is
differentiable at `γ(0, x₀)`, then for `Ψ(ε, x) = P_pot (γ(ε, x))`:
`HasDerivAt (fun ε => deriv (fun x => Ψ(ε, x)) x₀) (deriv (fun x => deriv (fun ε => Ψ(ε, x)) 0) x₀) 0`. -/
lemma hasDerivAt_dx_of_c2_pot {δ₀ lam y x₀ : ℝ} (hδ₀ : 0 < δ₀)
    {P_pot : ℝ × (ℝ × ℝ) → ℝ} {P_pot' : ℝ × (ℝ × ℝ) → (ℝ × (ℝ × ℝ) →L[ℝ] ℝ)}
    (hP_fd : ∀ p ∈ Ioo (-δ₀) δ₀ ×ˢ (univ : Set (ℝ × ℝ)), HasFDerivAt P_pot (P_pot' p) p)
    (hP'_diff : ∀ p ∈ Ioo (-δ₀) δ₀ ×ˢ (univ : Set (ℝ × ℝ)), DifferentiableAt ℝ P_pot' p)
    {z₀ f₀ : ℝ → ℝ} (hz₀ : ContDiff ℝ 2 z₀) (hf₀ : ContDiff ℝ 2 f₀) :
    let Ψ : ℝ × ℝ → ℝ := fun q => P_pot (q.1, (q.2 / lam, y + z₀ q.2 + q.1 * f₀ q.2))
    HasDerivAt (fun ε => deriv (fun x => Ψ (ε, x)) x₀)
      (deriv (fun x => deriv (fun ε => Ψ (ε, x)) 0) x₀) 0 ∧
    (∀ ε ∈ Ioo (-δ₀) δ₀,
      deriv (fun x => Ψ (ε, x)) x₀ =
        lam⁻¹ * P_pot' (ε, (x₀ / lam, y + z₀ x₀ + ε * f₀ x₀)) (0, (1, 0)) +
          P_pot' (ε, (x₀ / lam, y + z₀ x₀ + ε * f₀ x₀)) (0, (0, 1)) *
            (deriv z₀ x₀ + ε * deriv f₀ x₀)) ∧
    (∀ x : ℝ,
      deriv (fun ε => Ψ (ε, x)) 0 =
        P_pot' (0, (x / lam, y + z₀ x)) (1, (0, 0)) +
          P_pot' (0, (x / lam, y + z₀ x)) (0, (0, 1)) * f₀ x) ∧
    DifferentiableAt ℝ (fun x => P_pot' (0, (x / lam, y + z₀ x)) (1, (0, 0))) x₀ ∧
    DifferentiableAt ℝ (fun x => P_pot' (0, (x / lam, y + z₀ x)) (0, (0, 1)) * f₀ x) x₀ := by
  intro Ψ
  let γ : ℝ × ℝ → ℝ × (ℝ × ℝ) := fun q => (q.1, (q.2 / lam, y + z₀ q.2 + q.1 * f₀ q.2))
  have hγ_cd : ContDiff ℝ 2 γ := by
    refine contDiff_fst.prodMk ((contDiff_snd.div_const lam).prodMk ?_)
    exact (contDiff_const.add (hz₀.comp contDiff_snd)).add (contDiff_fst.mul (hf₀.comp contDiff_snd))
  let γ' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × (ℝ × ℝ)) := fderiv ℝ γ
  have hγ_fd : ∀ q, HasFDerivAt γ (γ' q) q := fun q =>
    (hγ_cd.differentiable (by simp) q).hasFDerivAt
  have hγ'_diff : ∀ q, DifferentiableAt ℝ γ' q := fun q => by
    have hcd1 : ContDiff ℝ 1 γ' := by
      have := hγ_cd.fderiv_right (m := 1) (by norm_num)
      exact this
    exact hcd1.differentiable (by simp) q
  -- Derivative `Ψ' q = (P_pot' (γ q)).comp (γ' q)` on `Ioo (-δ₀) δ₀ ×ˢ univ`
  let Ψ' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun q => (P_pot' (γ q)).comp (γ' q)
  have hΨ_fd : ∀ q : ℝ × ℝ, q.1 ∈ Ioo (-δ₀) δ₀ → HasFDerivAt Ψ (Ψ' q) q := fun q hq =>
    (hP_fd (γ q) ⟨hq, trivial⟩).comp q (hγ_fd q)
  -- `Ψ'` is differentiable at `(0, x₀)`
  have hΨ'_diff : DifferentiableAt ℝ Ψ' (0, x₀) := by
    have h0mem : γ (0, x₀) ∈ Ioo (-δ₀) δ₀ ×ˢ (univ : Set (ℝ × ℝ)) :=
      ⟨⟨by linarith, hδ₀⟩, trivial⟩
    have h1 : DifferentiableAt ℝ (fun q => P_pot' (γ q)) (0, x₀) :=
      (hP'_diff (γ (0, x₀)) h0mem).comp (0, x₀) (hγ_fd (0, x₀)).differentiableAt
    exact h1.clm_comp (hγ'_diff (0, x₀))
  -- Identify `γ' (ε, x) (0, 1)` and `γ' (ε, x) (1, 0)`
  have hγ'_01 : ∀ ε x : ℝ, γ' (ε, x) (0, 1) = (0, (lam⁻¹, deriv z₀ x + ε * deriv f₀ x)) := by
    intro ε x
    have hpath : HasDerivAt (fun t : ℝ => (ε, t)) (0, 1) x :=
      (hasDerivAt_const x ε).prodMk (hasDerivAt_id x)
    have h1 : HasDerivAt (fun t : ℝ => γ (ε, t)) (γ' (ε, x) (0, 1)) x :=
      (hγ_fd (ε, x)).comp_hasDerivAt x hpath
    have h2 : HasDerivAt (fun t : ℝ => γ (ε, t)) (0, (lam⁻¹, deriv z₀ x + ε * deriv f₀ x)) x := by
      have hz' : HasDerivAt z₀ (deriv z₀ x) x := (hz₀.differentiable (by simp) x).hasDerivAt
      have hf' : HasDerivAt f₀ (deriv f₀ x) x := (hf₀.differentiable (by simp) x).hasDerivAt
      have hdiv : HasDerivAt (fun t : ℝ => t / lam) lam⁻¹ x := by
        simpa [one_div] using (hasDerivAt_id x).div_const lam
      have hy' : HasDerivAt (fun t : ℝ => y + z₀ t + ε * f₀ t) (deriv z₀ x + ε * deriv f₀ x) x := by
        have ha := (hasDerivAt_const x y).add hz'
        rw [zero_add] at ha
        exact ha.add (hf'.const_mul ε)
      exact (hasDerivAt_const x ε).prodMk (hdiv.prodMk hy')
    exact h1.unique h2
  have hγ'_10 : ∀ ε x : ℝ, γ' (ε, x) (1, 0) = (1, (0, f₀ x)) := by
    intro ε x
    have hpath : HasDerivAt (fun t : ℝ => (t, x)) (1, 0) ε :=
      (hasDerivAt_id ε).prodMk (hasDerivAt_const ε x)
    have h1 : HasDerivAt (fun t : ℝ => γ (t, x)) (γ' (ε, x) (1, 0)) ε :=
      (hγ_fd (ε, x)).comp_hasDerivAt ε hpath
    have h2 : HasDerivAt (fun t : ℝ => γ (t, x)) (1, (0, f₀ x)) ε := by
      have hy' : HasDerivAt (fun t : ℝ => y + z₀ x + t * f₀ x) (f₀ x) ε := by
        have hm : HasDerivAt (fun t : ℝ => t * f₀ x) (f₀ x) ε := by
          simpa using (hasDerivAt_id ε).mul_const (f₀ x)
        have ha := (hasDerivAt_const ε (y + z₀ x)).add hm
        rwa [zero_add] at ha
      exact (hasDerivAt_id ε).prodMk ((hasDerivAt_const ε (x / lam)).prodMk hy')
    exact h1.unique h2
  -- Partial derivatives of `Ψ`
  have hdx : ∀ ε ∈ Ioo (-δ₀) δ₀, deriv (fun x => Ψ (ε, x)) x₀ = Ψ' (ε, x₀) (0, 1) := by
    intro ε hε
    have hpath : HasDerivAt (fun t : ℝ => (ε, t)) (0, 1) x₀ :=
      (hasDerivAt_const x₀ ε).prodMk (hasDerivAt_id x₀)
    exact ((hΨ_fd (ε, x₀) hε).comp_hasDerivAt x₀ hpath).deriv
  have hdε : ∀ x : ℝ, deriv (fun ε => Ψ (ε, x)) 0 = Ψ' (0, x) (1, 0) := by
    intro x
    have hpath : HasDerivAt (fun t : ℝ => (t, x)) (1, 0) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 x)
    exact ((hΨ_fd (0, x) ⟨by linarith, hδ₀⟩).comp_hasDerivAt 0 hpath).deriv
  -- Apply Schwarz symmetry to `Ψ` at `(0, x₀)`
  have hsymm : fderiv ℝ Ψ' (0, x₀) (1, 0) (0, 1) = fderiv ℝ Ψ' (0, x₀) (0, 1) (1, 0) := by
    have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, x₀), HasFDerivAt Ψ (Ψ' q) q := by
      have hopen : IsOpen (Ioo (-δ₀) δ₀ ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
      filter_upwards [hopen.mem_nhds ⟨⟨by linarith, hδ₀⟩, trivial⟩] with q hq
      exact hΨ_fd q hq.1
    exact second_derivative_symmetric_of_eventually hev hΨ'_diff.hasFDerivAt (1, 0) (0, 1)
  have hd1 : HasDerivAt (fun ε => Ψ' (ε, x₀) (0, 1)) (fderiv ℝ Ψ' (0, x₀) (1, 0) (0, 1)) 0 := by
    have hpath : HasDerivAt (fun ε : ℝ => (ε, x₀)) ((1 : ℝ), (0 : ℝ)) (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x₀)
    have h1 := hΨ'_diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpath
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have hd2 : HasDerivAt (fun x => Ψ' (0, x) (1, 0)) (fderiv ℝ Ψ' (0, x₀) (0, 1) (1, 0)) x₀ := by
    have hpath : HasDerivAt (fun x : ℝ => ((0 : ℝ), x)) ((0 : ℝ), (1 : ℝ)) x₀ :=
      (hasDerivAt_const x₀ (0 : ℝ)).prodMk (hasDerivAt_id x₀)
    have h1 := hΨ'_diff.hasFDerivAt.comp_hasDerivAt x₀ hpath
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt x₀ h1
  have hschwarz : HasDerivAt (fun ε => deriv (fun x => Ψ (ε, x)) x₀)
      (deriv (fun x => deriv (fun ε => Ψ (ε, x)) 0) x₀) 0 := by
    have heq1 : (fun ε => deriv (fun x => Ψ (ε, x)) x₀) =ᶠ[𝓝 0] (fun ε => Ψ' (ε, x₀) (0, 1)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ₀, hδ₀⟩] with ε hε
      exact hdx ε hε
    have heq2 : (fun x => deriv (fun ε => Ψ (ε, x)) 0) = (fun x => Ψ' (0, x) (1, 0)) :=
      funext hdε
    rw [heq2, hd2.deriv, ← hsymm]
    exact hd1.congr_of_eventuallyEq heq1
  -- Expand the two formulas
  have hdx_form : ∀ ε ∈ Ioo (-δ₀) δ₀,
      deriv (fun x => Ψ (ε, x)) x₀ =
        lam⁻¹ * P_pot' (ε, (x₀ / lam, y + z₀ x₀ + ε * f₀ x₀)) (0, (1, 0)) +
          P_pot' (ε, (x₀ / lam, y + z₀ x₀ + ε * f₀ x₀)) (0, (0, 1)) *
            (deriv z₀ x₀ + ε * deriv f₀ x₀) := by
    intro ε hε
    rw [hdx ε hε]
    simp only [Ψ', ContinuousLinearMap.comp_apply, hγ'_01]
    have hvec : ((0 : ℝ), (lam⁻¹, deriv z₀ x₀ + ε * deriv f₀ x₀)) =
        lam⁻¹ • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) +
          (deriv z₀ x₀ + ε * deriv f₀ x₀) • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by
      ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hdε_form : ∀ x : ℝ,
      deriv (fun ε => Ψ (ε, x)) 0 =
        P_pot' (0, (x / lam, y + z₀ x)) (1, (0, 0)) +
          P_pot' (0, (x / lam, y + z₀ x)) (0, (0, 1)) * f₀ x := by
    intro x
    rw [hdε x]
    simp only [Ψ', ContinuousLinearMap.comp_apply, hγ'_10]
    have hγ0 : γ (0, x) = (0, (x / lam, y + z₀ x)) := by simp [γ]
    rw [hγ0]
    have hvec : ((1 : ℝ), ((0 : ℝ), f₀ x)) =
        ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) + f₀ x • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by
      ext <;> simp
    rw [hvec, map_add, map_smul, smul_eq_mul]
    ring
  -- Differentiability of both summands of `x ↦ deriv (fun ε => Ψ (ε, x)) 0` at `x₀`
  have hcurve0 : DifferentiableAt ℝ (fun x : ℝ => ((0 : ℝ), (x / lam, y + z₀ x))) x₀ := by
    have h1 : DifferentiableAt ℝ (fun x : ℝ => γ (0, x)) x₀ :=
      (hγ_fd (0, x₀)).differentiableAt.comp x₀ ((differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id)
    simpa [γ] using h1
  have hP'curve : DifferentiableAt ℝ (fun x : ℝ => P_pot' (0, (x / lam, y + z₀ x))) x₀ :=
    (hP'_diff (0, (x₀ / lam, y + z₀ x₀)) ⟨⟨neg_lt_zero.2 hδ₀, hδ₀⟩, trivial⟩).comp x₀ hcurve0
  have hdiff1 : DifferentiableAt ℝ (fun x => P_pot' (0, (x / lam, y + z₀ x)) (1, (0, 0))) x₀ :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), ((0 : ℝ), (0 : ℝ)))).differentiableAt.comp x₀ hP'curve
  have hdiff2 : DifferentiableAt ℝ (fun x => P_pot' (0, (x / lam, y + z₀ x)) (0, (0, 1)) * f₀ x) x₀ :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), ((0 : ℝ), (1 : ℝ)))).differentiableAt.comp x₀ hP'curve).mul
      (hf₀.differentiable (by simp) x₀)
  exact ⟨hschwarz, hdx_form, hdε_form, hdiff1, hdiff2⟩

/-- Explicit `C²` data for `G ((ε, X), y) = y + Z (lam * X, y) + ε * f (lam * X, y)` on
`(Ioo (-δ₀) δ₀ ×ˢ univ) ×ˢ Icc α β`, for feeding into `NearPot.clampInv_L_differentiable_and_bdd`. -/
lemma param_G_c2 {E : Set ℝ} {α β lam δ₀ C_Z C_f : ℝ} (hαβ : α < β) (hsub : Icc α β ⊆ E)
    (hlam : 0 < lam) (hδ₀ : 0 < δ₀) {Z f : ℝ × ℝ → ℝ}
    (hZ_cd : ContDiffOn ℝ 2 Z (univ ×ˢ E))
    (hZ_bdd : ∀ k ≤ 2, ∀ q ∈ (univ : Set ℝ) ×ˢ E, ‖iteratedFDerivWithin ℝ k Z (univ ×ˢ E) q‖ ≤ C_Z)
    (hf_cd : ContDiffOn ℝ 2 f (univ ×ˢ E))
    (hf_bdd : ∀ k ≤ 2, ∀ q ∈ (univ : Set ℝ) ×ˢ E, ‖iteratedFDerivWithin ℝ k f (univ ×ˢ E) q‖ ≤ C_f) :
    let W : Set (ℝ × ℝ) := Ioo (-δ₀) δ₀ ×ˢ (univ : Set ℝ)
    let G : (ℝ × ℝ) × ℝ → ℝ := fun p => p.2 + Z (lam * p.1.2, p.2) + p.1.1 * f (lam * p.1.2, p.2)
    let proj : (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℝ :=
      (lam • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))).prod
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
    let e₁ : (ℝ × ℝ) × ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
    let e₃ : (ℝ × ℝ) × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
    let G' : (ℝ × ℝ) × ℝ → ((ℝ × ℝ) × ℝ →L[ℝ] ℝ) := fun p =>
      e₃ + (fderivWithin ℝ Z (univ ×ˢ E) (proj p)).comp proj +
        p.1.1 • ((fderivWithin ℝ f (univ ×ˢ E) (proj p)).comp proj) + (f (proj p)) • e₁
    (∀ p ∈ W ×ˢ Icc α β, HasFDerivWithinAt G (G' p) (W ×ˢ Icc α β) p) ∧
    ContinuousOn G' (W ×ˢ Icc α β) ∧
    ∃ (G'' : (ℝ × ℝ) × ℝ → ((ℝ × ℝ) × ℝ →L[ℝ] ((ℝ × ℝ) × ℝ →L[ℝ] ℝ))) (M_G : ℝ),
      1 ≤ M_G ∧
      (∀ p ∈ W ×ˢ Ioo α β, HasFDerivAt G' (G'' p) p) ∧
      (∀ p ∈ W ×ˢ Icc α β, ‖G' p‖ ≤ M_G) ∧
      (∀ p ∈ W ×ˢ Ioo α β, ‖G'' p‖ ≤ M_G) := by
  intro W G proj e₁ e₃ G'
  have hπ_apply : ∀ p : (ℝ × ℝ) × ℝ, proj p = (lam * p.1.2, p.2) := fun p => by
    simp [proj]
  have he₁_apply : ∀ p : (ℝ × ℝ) × ℝ, e₁ p = p.1.1 := fun p => rfl
  have he₃_apply : ∀ p : (ℝ × ℝ) × ℝ, e₃ p = p.2 := fun p => rfl
  have hπ_maps : MapsTo proj (W ×ˢ Icc α β) (univ ×ˢ E) := fun p hp => by
    rw [hπ_apply]; exact ⟨trivial, hsub hp.2⟩
  have huniq_band : ∀ q ∈ (univ : Set ℝ) ×ˢ Icc α β, UniqueDiffWithinAt ℝ ((univ : Set ℝ) ×ˢ E) q :=
    fun q hq => ((uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hαβ)) q hq).mono
      (Set.prod_mono Subset.rfl hsub)
  -- Norm bounds on `proj`, `e₁`, `e₃`
  have hπ_norm : ‖proj‖ ≤ max lam 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [hπ_apply, Prod.norm_def]
    refine max_le ?_ ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos hlam]
      have hv : |v.1.2| ≤ ‖v‖ :=
        (show |v.1.2| ≤ ‖v.1‖ by simpa [Real.norm_eq_abs] using norm_snd_le v.1).trans
          (norm_fst_le v)
      exact mul_le_mul (le_max_left _ _) hv (abs_nonneg _) (by positivity)
    · calc ‖v.2‖ ≤ 1 * ‖v‖ := by simpa using norm_snd_le v
        _ ≤ max lam 1 * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)
  have he₁_norm : ‖e₁‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      calc ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ * ‖ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ‖
          ≤ 1 * 1 := mul_le_mul (ContinuousLinearMap.norm_fst_le _ _ _)
            (ContinuousLinearMap.norm_fst_le _ _ _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
  have he₃_norm : ‖e₃‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ (ℝ × ℝ) ℝ
  -- 1. `HasFDerivWithinAt G (G' p)` on `W ×ˢ Icc α β`
  have hG_fd : ∀ p ∈ W ×ˢ Icc α β, HasFDerivWithinAt G (G' p) (W ×ˢ Icc α β) p := by
    intro p hp
    have hZ_p : HasFDerivWithinAt Z (fderivWithin ℝ Z (univ ×ˢ E) (proj p)) (univ ×ˢ E) (proj p) :=
      (hZ_cd.differentiableOn (by simp) (proj p) (hπ_maps hp)).hasFDerivWithinAt
    have hf_p : HasFDerivWithinAt f (fderivWithin ℝ f (univ ×ˢ E) (proj p)) (univ ×ˢ E) (proj p) :=
      (hf_cd.differentiableOn (by simp) (proj p) (hπ_maps hp)).hasFDerivWithinAt
    have h1 : HasFDerivWithinAt (fun q => Z (proj q)) ((fderivWithin ℝ Z (univ ×ˢ E) (proj p)).comp proj)
        (W ×ˢ Icc α β) p :=
      hZ_p.comp p proj.hasFDerivAt.hasFDerivWithinAt hπ_maps
    have h2 : HasFDerivWithinAt (fun q => f (proj q)) ((fderivWithin ℝ f (univ ×ˢ E) (proj p)).comp proj)
        (W ×ˢ Icc α β) p :=
      hf_p.comp p proj.hasFDerivAt.hasFDerivWithinAt hπ_maps
    have h3 := e₁.hasFDerivAt.hasFDerivWithinAt.mul h2
    have h4 := (e₃.hasFDerivAt.hasFDerivWithinAt.add h1).add h3
    have hfun : (fun q => e₃ q + Z (proj q) + e₁ q * f (proj q)) = G := by
      ext q; simp [G, hπ_apply, he₁_apply, he₃_apply]
    have hder : e₃ + (fderivWithin ℝ Z (univ ×ˢ E) (proj p)).comp proj +
        (e₁ p • (fderivWithin ℝ f (univ ×ˢ E) (proj p)).comp proj + f (proj p) • e₁) = G' p := by
      dsimp only [G']; rw [he₁_apply]; abel
    rw [← hfun, ← hder]
    exact h4
  -- 2. Continuity of `G'` on `W ×ˢ Icc α β`
  have hG'_cont : ContinuousOn G' (W ×ˢ Icc α β) := by
    have hZ1_cont : ContinuousOn (fderivWithin ℝ Z (univ ×ˢ E)) (univ ×ˢ Icc α β) := by
      have hcd1 : ContDiffOn ℝ 2 Z (univ ×ˢ Icc α β) :=
        hZ_cd.mono (Set.prod_mono Subset.rfl hsub)
      have hc := hcd1.continuousOn_fderivWithin (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hαβ))
        (by simp)
      refine hc.congr fun q hq => ?_
      have hfd : HasFDerivWithinAt Z (fderivWithin ℝ Z (univ ×ˢ E) q) (univ ×ˢ Icc α β) q :=
        ((hZ_cd.differentiableOn (by simp) q ⟨trivial, hsub hq.2⟩).hasFDerivWithinAt).mono
          (Set.prod_mono Subset.rfl hsub)
      exact (hfd.fderivWithin ((uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hαβ)) q hq)).symm
    have hf1_cont : ContinuousOn (fderivWithin ℝ f (univ ×ˢ E)) (univ ×ˢ Icc α β) := by
      have hcd1 : ContDiffOn ℝ 2 f (univ ×ˢ Icc α β) :=
        hf_cd.mono (Set.prod_mono Subset.rfl hsub)
      have hc := hcd1.continuousOn_fderivWithin (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hαβ))
        (by simp)
      refine hc.congr fun q hq => ?_
      have hfd : HasFDerivWithinAt f (fderivWithin ℝ f (univ ×ˢ E) q) (univ ×ˢ Icc α β) q :=
        ((hf_cd.differentiableOn (by simp) q ⟨trivial, hsub hq.2⟩).hasFDerivWithinAt).mono
          (Set.prod_mono Subset.rfl hsub)
      exact (hfd.fderivWithin ((uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hαβ)) q hq)).symm
    have hπ_maps' : MapsTo proj (W ×ˢ Icc α β) (univ ×ˢ Icc α β) := fun p hp => by
      rw [hπ_apply]; exact ⟨trivial, hp.2⟩
    have hpre : Continuous (proj.precomp ℝ : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ →L[ℝ] ℝ)) :=
      (proj.precomp ℝ).continuous
    have h1 : ContinuousOn (fun p => (fderivWithin ℝ Z (univ ×ˢ E) (proj p)).comp proj) (W ×ˢ Icc α β) :=
      hpre.comp_continuousOn (hZ1_cont.comp proj.continuous.continuousOn hπ_maps')
    have h2 : ContinuousOn (fun p => (fderivWithin ℝ f (univ ×ˢ E) (proj p)).comp proj) (W ×ˢ Icc α β) :=
      hpre.comp_continuousOn (hf1_cont.comp proj.continuous.continuousOn hπ_maps')
    have h3 : ContinuousOn (fun p => f (proj p)) (W ×ˢ Icc α β) :=
      hf_cd.continuousOn.comp proj.continuous.continuousOn hπ_maps
    exact ((continuousOn_const.add h1).add (e₁.continuous.continuousOn.smul h2)).add
      (h3.smul continuousOn_const)
  -- 3. `G''` on the open set `W ×ˢ Ioo α β` and uniform bounds
  let pre : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ →L[ℝ] ℝ) := proj.precomp ℝ
  have hpre_norm : ‖pre‖ ≤ max lam 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun L => ?_
    exact (ContinuousLinearMap.opNorm_comp_le L proj).trans
      (mul_le_mul_of_nonneg_left hπ_norm (norm_nonneg L)) |>.trans (by rw [mul_comm])
  let G'' : (ℝ × ℝ) × ℝ → ((ℝ × ℝ) × ℝ →L[ℝ] ((ℝ × ℝ) × ℝ →L[ℝ] ℝ)) := fun p =>
    (pre.comp (fderiv ℝ (fderiv ℝ Z) (proj p))).comp proj +
      (p.1.1 • ((pre.comp (fderiv ℝ (fderiv ℝ f) (proj p))).comp proj) +
        e₁.smulRight (pre (fderivWithin ℝ f (univ ×ˢ E) (proj p)))) +
      ((fderivWithin ℝ f (univ ×ˢ E) (proj p)).comp proj).smulRight e₁
  have hG''_fd : ∀ p ∈ W ×ˢ Ioo α β, HasFDerivAt G' (G'' p) p := by
    intro p hp
    have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioo α β) := isOpen_univ.prod isOpen_Ioo
    have hmem_nhds : (univ : Set ℝ) ×ˢ E ∈ 𝓝 (proj p) :=
      Filter.mem_of_superset (hopen.mem_nhds ⟨trivial, by rw [hπ_apply]; exact hp.2⟩)
        (Set.prod_mono Subset.rfl (Ioo_subset_Icc_self.trans hsub))
    have hZ_cd_at : ContDiffAt ℝ 2 Z (proj p) := hZ_cd.contDiffAt hmem_nhds
    have hf_cd_at : ContDiffAt ℝ 2 f (proj p) := hf_cd.contDiffAt hmem_nhds
    have hZ1_eq : fderivWithin ℝ Z (univ ×ˢ E) =ᶠ[𝓝 (proj p)] fderiv ℝ Z := by
      filter_upwards [hopen.mem_nhds ⟨trivial, by rw [hπ_apply]; exact hp.2⟩] with q hq
      have hq_nhds : (univ : Set ℝ) ×ˢ E ∈ 𝓝 q :=
        Filter.mem_of_superset (hopen.mem_nhds hq)
          (Set.prod_mono Subset.rfl (Ioo_subset_Icc_self.trans hsub))
      exact fderivWithin_of_mem_nhds hq_nhds
    have hf1_eq : fderivWithin ℝ f (univ ×ˢ E) =ᶠ[𝓝 (proj p)] fderiv ℝ f := by
      filter_upwards [hopen.mem_nhds ⟨trivial, by rw [hπ_apply]; exact hp.2⟩] with q hq
      have hq_nhds : (univ : Set ℝ) ×ˢ E ∈ 𝓝 q :=
        Filter.mem_of_superset (hopen.mem_nhds hq)
          (Set.prod_mono Subset.rfl (Ioo_subset_Icc_self.trans hsub))
      exact fderivWithin_of_mem_nhds hq_nhds
    have hZ1_fd : HasFDerivAt (fderivWithin ℝ Z (univ ×ˢ E)) (fderiv ℝ (fderiv ℝ Z) (proj p)) (proj p) := by
      have h1 : ContDiffAt ℝ 1 (fderiv ℝ Z) (proj p) := hZ_cd_at.fderiv_right (m := 1) (by norm_num)
      exact (h1.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq hZ1_eq
    have hf1_fd : HasFDerivAt (fderivWithin ℝ f (univ ×ˢ E)) (fderiv ℝ (fderiv ℝ f) (proj p)) (proj p) := by
      have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) (proj p) := hf_cd_at.fderiv_right (m := 1) (by norm_num)
      exact (h1.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq hf1_eq
    have hf_fd : HasFDerivAt f (fderivWithin ℝ f (univ ×ˢ E) (proj p)) (proj p) := by
      rw [fderivWithin_of_mem_nhds hmem_nhds]
      exact (hf_cd_at.differentiableAt (by simp)).hasFDerivAt
    have hterm1 : HasFDerivAt (fun q => pre (fderivWithin ℝ Z (univ ×ˢ E) (proj q)))
        ((pre.comp (fderiv ℝ (fderiv ℝ Z) (proj p))).comp proj) p :=
      (pre.hasFDerivAt.comp (proj p) hZ1_fd).comp p proj.hasFDerivAt
    have hterm2_inner : HasFDerivAt (fun q => pre (fderivWithin ℝ f (univ ×ˢ E) (proj q)))
        ((pre.comp (fderiv ℝ (fderiv ℝ f) (proj p))).comp proj) p :=
      (pre.hasFDerivAt.comp (proj p) hf1_fd).comp p proj.hasFDerivAt
    have hterm2 : HasFDerivAt (fun q => e₁ q • pre (fderivWithin ℝ f (univ ×ˢ E) (proj q)))
        (p.1.1 • ((pre.comp (fderiv ℝ (fderiv ℝ f) (proj p))).comp proj) +
          e₁.smulRight (pre (fderivWithin ℝ f (univ ×ˢ E) (proj p)))) p :=
      e₁.hasFDerivAt.smul hterm2_inner
    have hterm3 : HasFDerivAt (fun q => f (proj q) • e₁)
        (((fderivWithin ℝ f (univ ×ˢ E) (proj p)).comp proj).smulRight e₁) p :=
      (hf_fd.comp p proj.hasFDerivAt).smul_const e₁
    have htot := ((hasFDerivAt_const e₃ p).add hterm1).add hterm2 |>.add hterm3
    rw [zero_add] at htot
    exact htot
  -- Helper bounds on `0, 1, 2` derivatives of `Z` and `f`
  let CZ : ℝ := max C_Z 0
  let Cf : ℝ := max C_f 0
  let L : ℝ := max lam 1
  have hCZ : 0 ≤ CZ := le_max_right _ _
  have hCf : 0 ≤ Cf := le_max_right _ _
  have hL : 1 ≤ L := le_max_right _ _
  have hf0_le : ∀ q ∈ (univ : Set ℝ) ×ˢ Icc α β, |f q| ≤ Cf := fun q hq => by
    have h := hf_bdd 0 (by norm_num) q ⟨trivial, hsub hq.2⟩
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have hZ1_le : ∀ q ∈ (univ : Set ℝ) ×ˢ Icc α β, ‖fderivWithin ℝ Z (univ ×ˢ E) q‖ ≤ CZ := fun q hq => by
    have h := hZ_bdd 1 (by norm_num) q ⟨trivial, hsub hq.2⟩
    rw [norm_iteratedFDerivWithin_one (f := Z) (huniq_band q hq)] at h
    exact h.trans (le_max_left _ _)
  have hf1_le : ∀ q ∈ (univ : Set ℝ) ×ˢ Icc α β, ‖fderivWithin ℝ f (univ ×ˢ E) q‖ ≤ Cf := fun q hq => by
    have h := hf_bdd 1 (by norm_num) q ⟨trivial, hsub hq.2⟩
    rw [norm_iteratedFDerivWithin_one (f := f) (huniq_band q hq)] at h
    exact h.trans (le_max_left _ _)
  have h2_le : ∀ (g : ℝ × ℝ → ℝ) (Cg : ℝ),
      (∀ q ∈ (univ : Set ℝ) ×ˢ E, ‖iteratedFDerivWithin ℝ 2 g (univ ×ˢ E) q‖ ≤ Cg) →
      ∀ q ∈ (univ : Set ℝ) ×ˢ Ioo α β, ‖fderiv ℝ (fderiv ℝ g) q‖ ≤ max Cg 0 := by
    intro g Cg hg q hq
    have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioo α β) := isOpen_univ.prod isOpen_Ioo
    have hq_nhds : (univ : Set ℝ) ×ˢ E ∈ 𝓝 q :=
      Filter.mem_of_superset (hopen.mem_nhds hq)
        (Set.prod_mono Subset.rfl (Ioo_subset_Icc_self.trans hsub))
    have heq : iteratedFDerivWithin ℝ 2 g (univ ×ˢ E) q = iteratedFDeriv ℝ 2 g q := by
      have hset : ((univ : Set ℝ) ×ˢ E : Set (ℝ × ℝ)) =ᶠ[𝓝 q] (univ : Set (ℝ × ℝ)) := by
        filter_upwards [hq_nhds] with x hx
        simp [hx]
      rw [iteratedFDerivWithin_congr_set hset, iteratedFDerivWithin_univ]
    have hle : ‖iteratedFDeriv ℝ 2 g q‖ ≤ max Cg 0 := by
      rw [← heq]
      exact (hg q ⟨trivial, hsub (Ioo_subset_Icc_self hq.2)⟩).trans (le_max_left _ _)
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun v => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (le_max_right _ _) (norm_nonneg v)) fun w => ?_
    have happ : fderiv ℝ (fderiv ℝ g) q v w = iteratedFDeriv ℝ 2 g q ![v, w] := by
      simpa using (iteratedFDeriv_two_apply g q ![v, w]).symm
    rw [happ]
    refine (ContinuousMultilinearMap.le_opNorm _ ![v, w]).trans ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc ‖iteratedFDeriv ℝ 2 g q‖ * (‖v‖ * ‖w‖)
        ≤ max Cg 0 * (‖v‖ * ‖w‖) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = max Cg 0 * ‖v‖ * ‖w‖ := by ring
  let M_G : ℝ := 1 + L * CZ + δ₀ * L * Cf + Cf + L ^ 2 * CZ + δ₀ * L ^ 2 * Cf + 2 * L * Cf
  refine ⟨hG_fd, hG'_cont, G'', M_G, by linarith [show 0 ≤ L * CZ + δ₀ * L * Cf + Cf + L ^ 2 * CZ + δ₀ * L ^ 2 * Cf + 2 * L * Cf by positivity], hG''_fd, ?_, ?_⟩
  · -- Bound `‖G' p‖ ≤ M_G` on `W ×ˢ Icc α β`
    intro p hp
    have hπp : proj p ∈ (univ : Set ℝ) ×ˢ Icc α β := by rw [hπ_apply]; exact ⟨trivial, hp.2⟩
    have hε : |p.1.1| ≤ δ₀ := (abs_lt.2 hp.1.1).le
    have h1 : ‖(fderivWithin ℝ Z (univ ×ˢ E) (proj p)).comp proj‖ ≤ L * CZ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      calc ‖fderivWithin ℝ Z (univ ×ˢ E) (proj p)‖ * ‖proj‖
          ≤ CZ * L := mul_le_mul (hZ1_le _ hπp) hπ_norm (norm_nonneg _) hCZ
        _ = L * CZ := mul_comm _ _
    have h2 : ‖p.1.1 • ((fderivWithin ℝ f (univ ×ˢ E) (proj p)).comp proj)‖ ≤ δ₀ * L * Cf := by
      rw [norm_smul, Real.norm_eq_abs]
      have h2' : ‖(fderivWithin ℝ f (univ ×ˢ E) (proj p)).comp proj‖ ≤ L * Cf := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        calc ‖fderivWithin ℝ f (univ ×ˢ E) (proj p)‖ * ‖proj‖
            ≤ Cf * L := mul_le_mul (hf1_le _ hπp) hπ_norm (norm_nonneg _) hCf
          _ = L * Cf := mul_comm _ _
      calc |p.1.1| * ‖(fderivWithin ℝ f (univ ×ˢ E) (proj p)).comp proj‖
          ≤ δ₀ * (L * Cf) := mul_le_mul hε h2' (norm_nonneg _) hδ₀.le
        _ = δ₀ * L * Cf := by ring
    have h3 : ‖f (proj p) • e₁‖ ≤ Cf := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |f (proj p)| * ‖e₁‖ ≤ Cf * 1 := mul_le_mul (hf0_le _ hπp) he₁_norm (norm_nonneg _) hCf
        _ = Cf := mul_one Cf
    have htot := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add he₃_norm h1)) h2)) h3)
    linarith [show 0 ≤ L ^ 2 * CZ + δ₀ * L ^ 2 * Cf + 2 * L * Cf by positivity]
  · -- Bound `‖G'' p‖ ≤ M_G` on `W ×ˢ Ioo α β` using `opNorm_le_bound` (avoids depth-3 synth)
    intro p hp
    have hπp_Ioo : proj p ∈ (univ : Set ℝ) ×ˢ Ioo α β := by rw [hπ_apply]; exact ⟨trivial, hp.2⟩
    have hπp_Icc : proj p ∈ (univ : Set ℝ) ×ˢ Icc α β :=
      ⟨trivial, Ioo_subset_Icc_self hπp_Ioo.2⟩
    have hε : |p.1.1| ≤ δ₀ := (abs_lt.2 hp.1.1).le
    have hZ2 : ‖fderiv ℝ (fderiv ℝ Z) (proj p)‖ ≤ CZ := h2_le Z C_Z (hZ_bdd 2 le_rfl) _ hπp_Ioo
    have hf2 : ‖fderiv ℝ (fderiv ℝ f) (proj p)‖ ≤ Cf := h2_le f C_f (hf_bdd 2 le_rfl) _ hπp_Ioo
    have hf1 : ‖fderivWithin ℝ f (univ ×ˢ E) (proj p)‖ ≤ Cf := hf1_le _ hπp_Icc
    have hMpos : 0 ≤ M_G := by positivity
    refine ContinuousLinearMap.opNorm_le_bound _ hMpos fun v => ?_
    simp only [G'', add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply]
    have ht1 : ‖pre ((fderiv ℝ (fderiv ℝ Z) (proj p)) (proj v))‖ ≤ L ^ 2 * CZ * ‖v‖ := by
      calc ‖pre ((fderiv ℝ (fderiv ℝ Z) (proj p)) (proj v))‖
          ≤ ‖pre‖ * ‖(fderiv ℝ (fderiv ℝ Z) (proj p)) (proj v)‖ := pre.le_opNorm _
        _ ≤ L * (‖fderiv ℝ (fderiv ℝ Z) (proj p)‖ * ‖proj v‖) :=
            mul_le_mul hpre_norm ((fderiv ℝ (fderiv ℝ Z) (proj p)).le_opNorm _) (norm_nonneg _) (by positivity)
        _ ≤ L * (CZ * (‖proj‖ * ‖v‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hZ2 (proj.le_opNorm v) (norm_nonneg _) hCZ) (by positivity)
        _ ≤ L * (CZ * (L * ‖v‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hπ_norm (norm_nonneg v)) hCZ) (by positivity)
        _ = L ^ 2 * CZ * ‖v‖ := by ring
    have ht2 : ‖p.1.1 • pre ((fderiv ℝ (fderiv ℝ f) (proj p)) (proj v))‖ ≤ δ₀ * L ^ 2 * Cf * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hinner : ‖pre ((fderiv ℝ (fderiv ℝ f) (proj p)) (proj v))‖ ≤ L ^ 2 * Cf * ‖v‖ := by
        calc ‖pre ((fderiv ℝ (fderiv ℝ f) (proj p)) (proj v))‖
            ≤ ‖pre‖ * ‖(fderiv ℝ (fderiv ℝ f) (proj p)) (proj v)‖ := pre.le_opNorm _
          _ ≤ L * (‖fderiv ℝ (fderiv ℝ f) (proj p)‖ * ‖proj v‖) :=
              mul_le_mul hpre_norm ((fderiv ℝ (fderiv ℝ f) (proj p)).le_opNorm _) (norm_nonneg _) (by positivity)
          _ ≤ L * (Cf * (‖proj‖ * ‖v‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hf2 (proj.le_opNorm v) (norm_nonneg _) hCf) (by positivity)
          _ ≤ L * (Cf * (L * ‖v‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hπ_norm (norm_nonneg v)) hCf) (by positivity)
          _ = L ^ 2 * Cf * ‖v‖ := by ring
      calc |p.1.1| * ‖pre ((fderiv ℝ (fderiv ℝ f) (proj p)) (proj v))‖
          ≤ δ₀ * (L ^ 2 * Cf * ‖v‖) := mul_le_mul hε hinner (norm_nonneg _) hδ₀.le
        _ = δ₀ * L ^ 2 * Cf * ‖v‖ := by ring
    have ht3 : ‖e₁ v • pre (fderivWithin ℝ f (univ ×ˢ E) (proj p))‖ ≤ L * Cf * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have he1v : |e₁ v| ≤ ‖v‖ := by
        calc |e₁ v| = ‖e₁ v‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖e₁‖ * ‖v‖ := e₁.le_opNorm v
          _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right he₁_norm (norm_nonneg v)
          _ = ‖v‖ := one_mul _
      have hpf : ‖pre (fderivWithin ℝ f (univ ×ˢ E) (proj p))‖ ≤ L * Cf :=
        (pre.le_opNorm _).trans (mul_le_mul hpre_norm hf1 (norm_nonneg _) (by positivity))
      calc |e₁ v| * ‖pre (fderivWithin ℝ f (univ ×ˢ E) (proj p))‖
          ≤ ‖v‖ * (L * Cf) := mul_le_mul he1v hpf (norm_nonneg _) (norm_nonneg v)
        _ = L * Cf * ‖v‖ := by ring
    have ht4 : ‖(fderivWithin ℝ f (univ ×ˢ E) (proj p)) (proj v) • e₁‖ ≤ L * Cf * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hfv : |(fderivWithin ℝ f (univ ×ˢ E) (proj p)) (proj v)| ≤ L * Cf * ‖v‖ := by
        calc |(fderivWithin ℝ f (univ ×ˢ E) (proj p)) (proj v)|
            = ‖(fderivWithin ℝ f (univ ×ˢ E) (proj p)) (proj v)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderivWithin ℝ f (univ ×ˢ E) (proj p)‖ * ‖proj v‖ :=
              (fderivWithin ℝ f (univ ×ˢ E) (proj p)).le_opNorm _
          _ ≤ Cf * (‖proj‖ * ‖v‖) := mul_le_mul hf1 (proj.le_opNorm v) (norm_nonneg _) hCf
          _ ≤ Cf * (L * ‖v‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hπ_norm (norm_nonneg v)) hCf
          _ = L * Cf * ‖v‖ := by ring
      calc |(fderivWithin ℝ f (univ ×ˢ E) (proj p)) (proj v)| * ‖e₁‖
          ≤ (L * Cf * ‖v‖) * 1 := mul_le_mul hfv he₁_norm (norm_nonneg _) (by positivity)
        _ = L * Cf * ‖v‖ := mul_one _
    have hsum := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ht1 ((norm_add_le _ _).trans (add_le_add ht2 ht3)))) ht4)
    have hrem : 0 ≤ (1 + L * CZ + δ₀ * L * Cf + Cf) * ‖v‖ := by positivity
    calc _ ≤ (L ^ 2 * CZ + δ₀ * L ^ 2 * Cf + 2 * L * Cf) * ‖v‖ := by linarith
      _ ≤ M_G * ‖v‖ := by dsimp only [M_G]; linarith

end SQG.PotC2
