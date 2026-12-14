/-
`sqg.tex`, Section 12 (`s:slow`, lines 2280–2369): Banach-algebra convolution, exponential
composition `exp(i w Z)`, real/odd symmetry subspaces, band-limited horizontal derivatives,
`C^m(ℝ × E)` embeddings, and Fatou closedness of weighted balls on `WienerLine ρ (JetC i lo hi)`
and `WienerPer N ρ (JetC i lo hi)`.

Flat minimal imports (`Sqg.Strip.Slow.WienerSpace` + `Sqg.Strip.Slow.VerticalJet`).
-/
import Sqg.Strip.Slow.WienerSpace
import Sqg.Strip.Slow.VerticalJet

open Real Set Filter Topology Finset MeasureTheory
open Complex (I)
open scoped ContDiff ENNReal

noncomputable section

namespace SQG.Slow

/-! ### 1. Convolution Banach algebra on `WienerLine ρ (JetC i lo hi)` -/

section LineConv

variable {i : ℕ} {lo hi ρ : ℝ}

/-- Measure-preserving shear equivalence `(ξ, η) ↦ (ξ - η, η)` on `ℝ × ℝ`. -/
private def shearEquiv : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun := fun p => (p.1 - p.2, p.2)
  invFun := fun q => (q.1 + q.2, q.2)
  left_inv := fun p => by simp
  right_inv := fun q => by simp
  measurable_toFun := (continuous_fst.sub continuous_snd).measurable.prodMk continuous_snd.measurable
  measurable_invFun := (continuous_fst.add continuous_snd).measurable.prodMk continuous_snd.measurable

private lemma measurePreserving_shear :
    MeasurePreserving shearEquiv (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
  refine ⟨shearEquiv.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply shearEquiv.measurable hs, Measure.volume_eq_prod,
    Measure.prod_apply_symm (shearEquiv.measurable hs), Measure.prod_apply_symm hs]
  refine lintegral_congr fun y => ?_
  have hpre : (fun x : ℝ => (x, y)) ⁻¹' (shearEquiv ⁻¹' s) =
      (fun x : ℝ => x - y) ⁻¹' ((fun u : ℝ => (u, y)) ⁻¹' s) := rfl
  rw [hpre]
  exact (measurePreserving_sub_right (volume : Measure ℝ) y).measure_preimage
    (measurable_prodMk_right hs).nullMeasurableSet

/-- Generic Fubini/shear integrability lemma for Banach-algebra convolution on `WienerLine ρ A`,
abstracting over `(A, mul)` to avoid unfolding `JetC` during measure-theory elaboration. -/
private lemma wienerLineConv_prod_integrable_gen {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A] [CompleteSpace A]
    (mul : A →L[ℂ] A →L[ℂ] A) (hmul : ∀ a b, ‖mul a b‖ ≤ ‖a‖ * ‖b‖)
    (hρ : 0 ≤ ρ) (f g : WienerLine ρ A) :
    Integrable (fun p : ℝ × ℝ => exp (ρ * |p.1|) * ‖mul (f (p.1 - p.2)) (g p.2)‖) volume ∧
    (∫ p : ℝ × ℝ, exp (ρ * |p.1|) * ‖mul (f (p.1 - p.2)) (g p.2)‖) ≤ ‖f‖ * ‖g‖ ∧
    AEStronglyMeasurable (fun p : ℝ × ℝ => mul (f (p.1 - p.2)) (g p.2)) volume := by
  obtain ⟨hf_m, hf_i⟩ := wienerLine_integrable_weight f
  obtain ⟨hg_m, hg_i⟩ := wienerLine_integrable_weight g
  have hshear_mp : MeasurePreserving shearEquiv (volume : Measure (ℝ × ℝ)) volume :=
    measurePreserving_shear
  let Φ : ℝ × ℝ → ℝ := fun q => (exp (ρ * |q.1|) * ‖f q.1‖) * (exp (ρ * |q.2|) * ‖g q.2‖)
  have hΦ_int : Integrable Φ volume := by
    rw [Measure.volume_eq_prod]; exact hf_i.mul_prod hg_i
  have hΦ_shear_int : Integrable (fun p : ℝ × ℝ => Φ (shearEquiv p)) volume :=
    hshear_mp.integrable_comp_of_integrable hΦ_int
  have hΦ_shear_val : ∫ p : ℝ × ℝ, Φ (shearEquiv p) = ‖f‖ * ‖g‖ := by
    rw [hshear_mp.integral_comp' Φ, Measure.volume_eq_prod]
    dsimp only [Φ]
    rw [MeasureTheory.integral_prod_mul (f := fun x : ℝ => exp (ρ * |x|) * ‖f x‖)
      (g := fun y : ℝ => exp (ρ * |y|) * ‖g y‖), wienerLine_norm_eq, wienerLine_norm_eq]
  have hmeas_f_shear : AEStronglyMeasurable (fun p : ℝ × ℝ => f (p.1 - p.2)) volume := by
    have h1 : AEStronglyMeasurable (fun q : ℝ × ℝ => f q.1) volume := by
      rw [Measure.volume_eq_prod]
      exact hf_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact h1.comp_measurePreserving hshear_mp
  have hmeas_g_snd : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.2) volume := by
    rw [Measure.volume_eq_prod]
    exact hg_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hmeas_mul : AEStronglyMeasurable (fun p : ℝ × ℝ => mul (f (p.1 - p.2)) (g p.2)) volume :=
    mul.continuous₂.comp_aestronglyMeasurable (hmeas_f_shear.prodMk hmeas_g_snd)
  have hmeas_lhs : AEStronglyMeasurable
      (fun p : ℝ × ℝ => exp (ρ * |p.1|) * ‖mul (f (p.1 - p.2)) (g p.2)‖) volume :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp continuous_fst))).aestronglyMeasurable.mul
      hmeas_mul.norm
  have hdom : ∀ p : ℝ × ℝ, exp (ρ * |p.1|) * ‖mul (f (p.1 - p.2)) (g p.2)‖ ≤ Φ (shearEquiv p) := by
    intro p
    have htri : |p.1| ≤ |p.1 - p.2| + |p.2| := by simpa using abs_add_le (p.1 - p.2) p.2
    have hexp : exp (ρ * |p.1|) ≤ exp (ρ * |p.1 - p.2|) * exp (ρ * |p.2|) := by
      rw [← exp_add, ← mul_add]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htri hρ)
    calc exp (ρ * |p.1|) * ‖mul (f (p.1 - p.2)) (g p.2)‖
        ≤ (exp (ρ * |p.1 - p.2|) * exp (ρ * |p.2|)) * (‖f (p.1 - p.2)‖ * ‖g p.2‖) :=
          mul_le_mul hexp (hmul _ _) (norm_nonneg _) (by positivity)
      _ = Φ (shearEquiv p) := by dsimp only [Φ, shearEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]; ring
  have hint : Integrable (fun p : ℝ × ℝ => exp (ρ * |p.1|) * ‖mul (f (p.1 - p.2)) (g p.2)‖) volume :=
    hΦ_shear_int.mono' hmeas_lhs (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hdom p)
  refine ⟨hint, ?_, hmeas_mul⟩
  calc ∫ p : ℝ × ℝ, exp (ρ * |p.1|) * ‖mul (f (p.1 - p.2)) (g p.2)‖
      ≤ ∫ p : ℝ × ℝ, Φ (shearEquiv p) := integral_mono hint hΦ_shear_int hdom
    _ = ‖f‖ * ‖g‖ := hΦ_shear_val

/-- Helper: integrability of the uncurried weighted convolution kernel `(ξ, η) ↦ mulJet (f (ξ - η)) (g η)`. -/
private lemma wienerLineConv_prod_integrable (hρ : 0 ≤ ρ)
    (f g : WienerLine ρ (JetC i lo hi)) :
    Integrable (fun p : ℝ × ℝ =>
        exp (ρ * |p.1|) * ‖JetC.mulJet (f (p.1 - p.2)) (g p.2)‖)
      volume ∧
    (∫ p : ℝ × ℝ, exp (ρ * |p.1|) * ‖JetC.mulJet (f (p.1 - p.2)) (g p.2)‖) ≤ ‖f‖ * ‖g‖ := by
  have h := wienerLineConv_prod_integrable_gen (A := JetC i lo hi) JetC.mulCLM JetC.mulJet_norm_le hρ f g
  exact ⟨h.1, h.2.1⟩

private lemma wienerLineConv_integrable_prod_mul (hρ : 0 ≤ ρ)
    (f g : WienerLine ρ (JetC i lo hi)) :
    Integrable (fun p : ℝ × ℝ => JetC.mulJet (f (p.1 - p.2)) (g p.2)) volume := by
  obtain ⟨hprod_int, _, hmeas_mul⟩ :=
    wienerLineConv_prod_integrable_gen (A := JetC i lo hi) JetC.mulCLM JetC.mulJet_norm_le hρ f g
  refine hprod_int.mono' hmeas_mul (ae_of_all _ fun p => ?_)
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg p.1)))

/-- Raw Fourier convolution `(f ★ g)(ξ) = ∫ η, mulJet (f (ξ - η)) (g η) dη`. -/
def wienerLineConvFun (f g : WienerLine ρ (JetC i lo hi)) (ξ : ℝ) : JetC i lo hi :=
  ∫ η : ℝ, JetC.mulJet (f (ξ - η)) (g η)

/-- Convolution product on `WienerLine ρ (JetC i lo hi)` (`ρ ≥ 0`), forming a Banach algebra
with exact submultiplicativity `‖f ★ g‖ ≤ ‖f‖ * ‖g‖`. -/
def wienerLineConv (hρ : 0 ≤ ρ) (f g : WienerLine ρ (JetC i lo hi)) :
    WienerLine ρ (JetC i lo hi) :=
  wienerLineOf (wienerLineConvFun f g)
    (by
      have hm := (wienerLineConv_integrable_prod_mul hρ f g).aestronglyMeasurable
      rw [Measure.volume_eq_prod] at hm
      exact hm.integral_prod_right')
    (by
      obtain ⟨hprod_int, _⟩ := wienerLineConv_prod_integrable hρ f g
      rw [Measure.volume_eq_prod] at hprod_int
      have hsec_int : Integrable (fun ξ : ℝ => ∫ η : ℝ, exp (ρ * |ξ|) * ‖JetC.mulJet (f (ξ - η)) (g η)‖) volume :=
        hprod_int.integral_prod_left
      have hmeas_conv : AEStronglyMeasurable (wienerLineConvFun f g) volume := by
        have hm := (wienerLineConv_integrable_prod_mul hρ f g).aestronglyMeasurable
        rw [Measure.volume_eq_prod] at hm
        exact hm.integral_prod_right'
      refine hsec_int.mono'
        ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable.mul
          hmeas_conv.norm)
        (ae_of_all _ fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), wienerLineConvFun,
        MeasureTheory.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (exp_pos _).le)

theorem wienerLineConv_ae_eq (hρ : 0 ≤ ρ) (f g : WienerLine ρ (JetC i lo hi)) :
    ∀ᵐ ξ ∂volume, (wienerLineConv hρ f g : ℝ → JetC i lo hi) ξ = wienerLineConvFun f g ξ :=
  wienerLineOf_coeFn_ae _ _

/-- Exact Banach-algebra submultiplicativity on `WienerLine ρ (JetC i lo hi)`:
`‖wienerLineConv hρ f g‖ ≤ ‖f‖ * ‖g‖`. -/
theorem wienerLineConv_norm_le (hρ : 0 ≤ ρ) (f g : WienerLine ρ (JetC i lo hi)) :
    ‖wienerLineConv hρ f g‖ ≤ ‖f‖ * ‖g‖ := by
  obtain ⟨hprod_int, hprod_le⟩ := wienerLineConv_prod_integrable hρ f g
  have hprod_int' : Integrable (fun p : ℝ × ℝ =>
      exp (ρ * |p.1|) * ‖JetC.mulJet (f (p.1 - p.2)) (g p.2)‖) (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod]
  rw [wienerLine_norm_eq]
  have hsec_int : Integrable (fun ξ : ℝ => ∫ η : ℝ, exp (ρ * |ξ|) * ‖JetC.mulJet (f (ξ - η)) (g η)‖) volume :=
    hprod_int'.integral_prod_left
  calc ∫ ξ : ℝ, exp (ρ * |ξ|) * ‖(wienerLineConv hρ f g : ℝ → JetC i lo hi) ξ‖
      = ∫ ξ : ℝ, exp (ρ * |ξ|) * ‖wienerLineConvFun f g ξ‖ :=
        integral_congr_ae (by filter_upwards [wienerLineConv_ae_eq hρ f g] with ξ hξ; rw [hξ])
    _ ≤ ∫ ξ : ℝ, ∫ η : ℝ, exp (ρ * |ξ|) * ‖JetC.mulJet (f (ξ - η)) (g η)‖ := by
        refine integral_mono ?_ hsec_int fun ξ => ?_
        · exact (wienerLine_integrable_weight (wienerLineConv hρ f g)).2.congr
            (by filter_upwards [wienerLineConv_ae_eq hρ f g] with ξ hξ; rw [hξ])
        · rw [wienerLineConvFun, MeasureTheory.integral_const_mul]
          exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (exp_pos _).le
    _ = ∫ p : ℝ × ℝ, exp (ρ * |p.1|) * ‖JetC.mulJet (f (p.1 - p.2)) (g p.2)‖ := by
        rw [Measure.volume_eq_prod]
        exact (MeasureTheory.integral_prod _ hprod_int').symm
    _ ≤ ‖f‖ * ‖g‖ := hprod_le

/-- Evaluation homomorphism: `wienerLineEval (f ★ g) x = mulJet (wienerLineEval f x) (wienerLineEval g x)`. -/
theorem wienerLineEval_conv (hρ : 0 ≤ ρ) (f g : WienerLine ρ (JetC i lo hi)) (x : ℝ) :
    wienerLineEval (wienerLineConv hρ f g) x =
      JetC.mulJet (wienerLineEval f x) (wienerLineEval g x) := by
  obtain ⟨hf_m, hf_i⟩ := wienerLine_integrable_weight f
  obtain ⟨hg_m, hg_i⟩ := wienerLine_integrable_weight g
  have h1_le : ∀ ξ : ℝ, 1 ≤ exp (ρ * |ξ|) := fun ξ => Real.one_le_exp (mul_nonneg hρ (abs_nonneg ξ))
  have hf_int : Integrable (fun ξ : ℝ => Complex.exp (↑(2 * π * x * ξ) * I) • f ξ) volume := by
    refine hf_i.mono' ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable.smul hf_m)
      (ae_of_all _ fun ξ => ?_)
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (h1_le ξ)
  have hg_int : Integrable (fun η : ℝ => Complex.exp (↑(2 * π * x * η) * I) • g η) volume := by
    refine hg_i.mono' ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable.smul hg_m)
      (ae_of_all _ fun η => ?_)
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (h1_le η)
  obtain ⟨hprod_int, _⟩ := wienerLineConv_prod_integrable hρ f g
  let H : ℝ × ℝ → JetC i lo hi := fun p =>
    Complex.exp (↑(2 * π * x * p.1) * I) • JetC.mulJet (f (p.1 - p.2)) (g p.2)
  have hH_meas : AEStronglyMeasurable H volume :=
    ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_fst)).mul continuous_const)).aestronglyMeasurable).smul
      (wienerLineConv_integrable_prod_mul hρ f g).aestronglyMeasurable
  have hH_int : Integrable H (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    refine hprod_int.mono' hH_meas (ae_of_all _ fun p => ?_)
    dsimp only [H]
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (h1_le p.1)
  have hlhs : wienerLineEval (wienerLineConv hρ f g) x = ∫ p : ℝ × ℝ, H p ∂(volume.prod volume) := by
    unfold wienerLineEval
    have hcongr : (∫ ξ : ℝ, Complex.exp (↑(2 * π * x * ξ) * I) • (wienerLineConv hρ f g : ℝ → JetC i lo hi) ξ) =
        ∫ ξ : ℝ, Complex.exp (↑(2 * π * x * ξ) * I) • wienerLineConvFun f g ξ :=
      integral_congr_ae (by filter_upwards [wienerLineConv_ae_eq hρ f g] with ξ hξ; rw [hξ])
    rw [hcongr]
    have hpull : (∫ ξ : ℝ, Complex.exp (↑(2 * π * x * ξ) * I) • wienerLineConvFun f g ξ) =
        ∫ ξ : ℝ, ∫ η : ℝ, H (ξ, η) :=
      integral_congr_ae (ae_of_all _ fun ξ => by
        dsimp only [wienerLineConvFun, H]; rw [← MeasureTheory.integral_smul])
    rw [hpull, ← MeasureTheory.integral_prod H hH_int]
  rw [hlhs, MeasureTheory.integral_prod_symm H hH_int]
  have hinner : ∀ η : ℝ, (∫ ξ : ℝ, H (ξ, η)) =
      JetC.mulJet (wienerLineEval f x) (Complex.exp (↑(2 * π * x * η) * I) • g η) := by
    intro η
    have hshift : (∫ ξ : ℝ, H (ξ, η)) = ∫ u : ℝ, H (u + η, η) :=
      (MeasureTheory.integral_add_right_eq_self (fun u => H (u, η)) η).symm
    rw [hshift]
    have hrew : (fun u : ℝ => H (u + η, η)) =
        fun u : ℝ => ((JetC.mulCLM.flip (Complex.exp (↑(2 * π * x * η) * I) • g η)).restrictScalars ℝ)
          (Complex.exp (↑(2 * π * x * u) * I) • f u) := by
      ext u
      dsimp only [H]
      have hlhs : ((JetC.mulCLM.flip (Complex.exp (↑(2 * π * x * η) * I) • g η)).restrictScalars ℝ)
          (Complex.exp (↑(2 * π * x * u) * I) • f u) =
          JetC.mulJet (Complex.exp (↑(2 * π * x * u) * I) • f u)
            (Complex.exp (↑(2 * π * x * η) * I) • g η) := rfl
      rw [hlhs, add_sub_cancel_right, JetC.mulJet_smul_left, JetC.mulJet_smul_right, smul_smul,
        ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hrew, ContinuousLinearMap.integral_comp_comm _ hf_int]
    rfl
  simp_rw [hinner]
  have hrew2 : (fun η : ℝ => JetC.mulJet (wienerLineEval f x) (Complex.exp (↑(2 * π * x * η) * I) • g η)) =
      fun η : ℝ => ((JetC.mulCLM (wienerLineEval f x)).restrictScalars ℝ)
        (Complex.exp (↑(2 * π * x * η) * I) • g η) := rfl
  rw [hrew2, ContinuousLinearMap.integral_comp_comm _ hg_int]
  rfl

private lemma ae_sub_left {p : ℝ → Prop} (hp : ∀ᵐ u ∂volume, p u) (ξ : ℝ) :
    ∀ᵐ η ∂volume, p (ξ - η) := by
  have hmp : MeasurePreserving (fun η : ℝ => ξ - η) volume volume :=
    Measure.measurePreserving_sub_left volume ξ
  exact hmp.quasiMeasurePreserving.ae hp

lemma wienerLineConv_add_left (hρ : 0 ≤ ρ) (f₁ f₂ g : WienerLine ρ (JetC i lo hi)) :
    wienerLineConv hρ (f₁ + f₂) g = wienerLineConv hρ f₁ g + wienerLineConv hρ f₂ g := by
  apply Lp.ext
  have h1i := wienerLineConv_integrable_prod_mul hρ f₁ g
  have h2i := wienerLineConv_integrable_prod_mul hρ f₂ g
  rw [Measure.volume_eq_prod] at h1i h2i
  have hae1 := h1i.prod_right_ae
  have hae2 := h2i.prod_right_ae
  have hfadd := (ae_lineWeight_iff _).1 (Lp.coeFn_add f₁ f₂)
  refine (ae_lineWeight_iff _).2 ?_
  filter_upwards [wienerLineConv_ae_eq hρ (f₁ + f₂) g, wienerLineConv_ae_eq hρ f₁ g,
    wienerLineConv_ae_eq hρ f₂ g, (ae_lineWeight_iff _).1 (Lp.coeFn_add (wienerLineConv hρ f₁ g)
      (wienerLineConv hρ f₂ g)), hae1, hae2] with ξ h12 h1 h2 hadd hint1 hint2
  rw [h12, hadd, Pi.add_apply, h1, h2]
  dsimp only [wienerLineConvFun]
  rw [← integral_add hint1 hint2]
  refine integral_congr_ae ?_
  filter_upwards [ae_sub_left hfadd ξ] with η hη
  rw [hη, Pi.add_apply, JetC.mulJet_add_left]

lemma wienerLineConv_add_right (hρ : 0 ≤ ρ) (f g₁ g₂ : WienerLine ρ (JetC i lo hi)) :
    wienerLineConv hρ f (g₁ + g₂) = wienerLineConv hρ f g₁ + wienerLineConv hρ f g₂ := by
  apply Lp.ext
  have h1i := wienerLineConv_integrable_prod_mul hρ f g₁
  have h2i := wienerLineConv_integrable_prod_mul hρ f g₂
  rw [Measure.volume_eq_prod] at h1i h2i
  have hae1 := h1i.prod_right_ae
  have hae2 := h2i.prod_right_ae
  have hgadd := (ae_lineWeight_iff _).1 (Lp.coeFn_add g₁ g₂)
  refine (ae_lineWeight_iff _).2 ?_
  filter_upwards [wienerLineConv_ae_eq hρ f (g₁ + g₂), wienerLineConv_ae_eq hρ f g₁,
    wienerLineConv_ae_eq hρ f g₂, (ae_lineWeight_iff _).1 (Lp.coeFn_add (wienerLineConv hρ f g₁)
      (wienerLineConv hρ f g₂)), hae1, hae2] with ξ h12 h1 h2 hadd hint1 hint2
  rw [h12, hadd, Pi.add_apply, h1, h2]
  dsimp only [wienerLineConvFun]
  rw [← integral_add hint1 hint2]
  refine integral_congr_ae ?_
  filter_upwards [hgadd] with η hη
  rw [hη, Pi.add_apply, JetC.mulJet_add_right]

lemma wienerLineConv_smul_left (hρ : 0 ≤ ρ) (c : ℂ) (f g : WienerLine ρ (JetC i lo hi)) :
    wienerLineConv hρ (c • f) g = c • wienerLineConv hρ f g := by
  apply Lp.ext
  have hf := (ae_lineWeight_iff _).1 (Lp.coeFn_smul c f)
  refine (ae_lineWeight_iff _).2 ?_
  filter_upwards [wienerLineConv_ae_eq hρ (c • f) g, wienerLineConv_ae_eq hρ f g,
    (ae_lineWeight_iff _).1 (Lp.coeFn_smul c (wienerLineConv hρ f g))] with ξ hcf hf' hsm
  rw [hcf, hsm, Pi.smul_apply, hf']
  dsimp only [wienerLineConvFun]
  rw [← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [ae_sub_left hf ξ] with η hη
  rw [hη, Pi.smul_apply, JetC.mulJet_smul_left]

lemma wienerLineConv_smul_right (hρ : 0 ≤ ρ) (c : ℂ) (f g : WienerLine ρ (JetC i lo hi)) :
    wienerLineConv hρ f (c • g) = c • wienerLineConv hρ f g := by
  apply Lp.ext
  have hg := (ae_lineWeight_iff _).1 (Lp.coeFn_smul c g)
  refine (ae_lineWeight_iff _).2 ?_
  filter_upwards [wienerLineConv_ae_eq hρ f (c • g), wienerLineConv_ae_eq hρ f g,
    (ae_lineWeight_iff _).1 (Lp.coeFn_smul c (wienerLineConv hρ f g))] with ξ hcg hg' hsm
  rw [hcg, hsm, Pi.smul_apply, hg']
  dsimp only [wienerLineConvFun]
  rw [← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [hg] with η hη
  rw [hη, Pi.smul_apply, JetC.mulJet_smul_right]

lemma wienerLineConv_sub_left (hρ : 0 ≤ ρ) (f₁ f₂ g : WienerLine ρ (JetC i lo hi)) :
    wienerLineConv hρ (f₁ - f₂) g = wienerLineConv hρ f₁ g - wienerLineConv hρ f₂ g := by
  rw [sub_eq_add_neg, wienerLineConv_add_left, ← neg_one_smul ℂ f₂, wienerLineConv_smul_left,
    neg_one_smul, ← sub_eq_add_neg]

lemma wienerLineConv_sub_right (hρ : 0 ≤ ρ) (f g₁ g₂ : WienerLine ρ (JetC i lo hi)) :
    wienerLineConv hρ f (g₁ - g₂) = wienerLineConv hρ f g₁ - wienerLineConv hρ f g₂ := by
  rw [sub_eq_add_neg, wienerLineConv_add_right, ← neg_one_smul ℂ g₂, wienerLineConv_smul_right,
    neg_one_smul, ← sub_eq_add_neg]

/-- Iterated convolution `F ★ Z^{★ n}` in `WienerLine ρ (JetC i lo hi)`. -/
def powConvLine (hρ : 0 ≤ ρ) (F Z : WienerLine ρ (JetC i lo hi)) : ℕ → WienerLine ρ (JetC i lo hi)
  | 0 => F
  | n + 1 => wienerLineConv hρ (powConvLine hρ F Z n) Z

lemma powConvLine_norm_le (hρ : 0 ≤ ρ) (F Z : WienerLine ρ (JetC i lo hi)) :
    ∀ n : ℕ, ‖powConvLine hρ F Z n‖ ≤ ‖F‖ * ‖Z‖ ^ n
  | 0 => by simp [powConvLine]
  | n + 1 => by
    dsimp only [powConvLine]
    calc ‖wienerLineConv hρ (powConvLine hρ F Z n) Z‖
        ≤ ‖powConvLine hρ F Z n‖ * ‖Z‖ := wienerLineConv_norm_le hρ _ _
      _ ≤ (‖F‖ * ‖Z‖ ^ n) * ‖Z‖ := mul_le_mul_of_nonneg_right (powConvLine_norm_le hρ F Z n) (norm_nonneg _)
      _ = ‖F‖ * ‖Z‖ ^ (n + 1) := by rw [pow_succ]; ring

lemma powConvLine_sub_norm_le (hρ : 0 ≤ ρ) (F Z₁ Z₂ : WienerLine ρ (JetC i lo hi))
    {R : ℝ} (hZ₁ : ‖Z₁‖ ≤ R) (hZ₂ : ‖Z₂‖ ≤ R) :
    ∀ n : ℕ, ‖powConvLine hρ F Z₁ n - powConvLine hρ F Z₂ n‖ ≤
      (n : ℝ) * ‖F‖ * R ^ (n - 1) * ‖Z₁ - Z₂‖
  | 0 => by simp [powConvLine]
  | n + 1 => by
    have hR : 0 ≤ R := (norm_nonneg Z₁).trans hZ₁
    dsimp only [powConvLine]
    have hsplit : wienerLineConv hρ (powConvLine hρ F Z₁ n) Z₁ -
        wienerLineConv hρ (powConvLine hρ F Z₂ n) Z₂ =
        wienerLineConv hρ (powConvLine hρ F Z₁ n - powConvLine hρ F Z₂ n) Z₁ +
        wienerLineConv hρ (powConvLine hρ F Z₂ n) (Z₁ - Z₂) := by
      rw [wienerLineConv_sub_left, wienerLineConv_sub_right]; abel
    rw [hsplit]
    have h1 : ‖wienerLineConv hρ (powConvLine hρ F Z₁ n - powConvLine hρ F Z₂ n) Z₁‖ ≤
        (n : ℝ) * ‖F‖ * R ^ n * ‖Z₁ - Z₂‖ := by
      calc ‖wienerLineConv hρ (powConvLine hρ F Z₁ n - powConvLine hρ F Z₂ n) Z₁‖
          ≤ ‖powConvLine hρ F Z₁ n - powConvLine hρ F Z₂ n‖ * ‖Z₁‖ := wienerLineConv_norm_le hρ _ _
        _ ≤ ((n : ℝ) * ‖F‖ * R ^ (n - 1) * ‖Z₁ - Z₂‖) * R :=
            mul_le_mul (powConvLine_sub_norm_le hρ F Z₁ Z₂ hZ₁ hZ₂ n) hZ₁ (norm_nonneg _) (by positivity)
        _ = (n : ℝ) * ‖F‖ * R ^ n * ‖Z₁ - Z₂‖ := by
            cases n with
            | zero => simp
            | succ m => simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
    have h2 : ‖wienerLineConv hρ (powConvLine hρ F Z₂ n) (Z₁ - Z₂)‖ ≤
        ‖F‖ * R ^ n * ‖Z₁ - Z₂‖ := by
      calc ‖wienerLineConv hρ (powConvLine hρ F Z₂ n) (Z₁ - Z₂)‖
          ≤ ‖powConvLine hρ F Z₂ n‖ * ‖Z₁ - Z₂‖ := wienerLineConv_norm_le hρ _ _
        _ ≤ (‖F‖ * ‖Z₂‖ ^ n) * ‖Z₁ - Z₂‖ :=
            mul_le_mul_of_nonneg_right (powConvLine_norm_le hρ F Z₂ n) (norm_nonneg _)
        _ ≤ (‖F‖ * R ^ n) * ‖Z₁ - Z₂‖ := by gcongr
        _ = ‖F‖ * R ^ n * ‖Z₁ - Z₂‖ := by ring
    calc ‖_ + _‖ ≤ ‖wienerLineConv hρ (powConvLine hρ F Z₁ n - powConvLine hρ F Z₂ n) Z₁‖ +
            ‖wienerLineConv hρ (powConvLine hρ F Z₂ n) (Z₁ - Z₂)‖ := norm_add_le _ _
      _ ≤ (n : ℝ) * ‖F‖ * R ^ n * ‖Z₁ - Z₂‖ + ‖F‖ * R ^ n * ‖Z₁ - Z₂‖ := add_le_add h1 h2
      _ = ((n + 1 : ℕ) : ℝ) * ‖F‖ * R ^ ((n + 1) - 1) * ‖Z₁ - Z₂‖ := by
          simp only [Nat.add_sub_cancel]; push_cast; ring

lemma powConvLine_eval_zero (hρ : 0 ≤ ρ) (F Z : WienerLine ρ (JetC i lo hi)) (x : ℝ)
    (y : Eset lo hi) :
    ∀ n : ℕ, (wienerLineEval (powConvLine hρ F Z n) x).val 0 y =
      (wienerLineEval F x).val 0 y * ((wienerLineEval Z x).val 0 y) ^ n
  | 0 => by simp [powConvLine]
  | n + 1 => by
    dsimp only [powConvLine]
    rw [wienerLineEval_conv hρ, JetC.mulJet_val_zero, powConvLine_eval_zero hρ F Z x y n, pow_succ]
    ring

lemma powConvLine_add_left (hρ : 0 ≤ ρ) (F₁ F₂ Z : WienerLine ρ (JetC i lo hi)) :
    ∀ n : ℕ, powConvLine hρ (F₁ + F₂) Z n = powConvLine hρ F₁ Z n + powConvLine hρ F₂ Z n
  | 0 => rfl
  | n + 1 => by
    dsimp only [powConvLine]
    rw [powConvLine_add_left hρ F₁ F₂ Z n, wienerLineConv_add_left]

lemma powConvLine_smul_left (hρ : 0 ≤ ρ) (c : ℂ) (F Z : WienerLine ρ (JetC i lo hi)) :
    ∀ n : ℕ, powConvLine hρ (c • F) Z n = c • powConvLine hρ F Z n
  | 0 => rfl
  | n + 1 => by
    dsimp only [powConvLine]
    rw [powConvLine_smul_left hρ c F Z n, wienerLineConv_smul_left]

/-- Exponential composition `F ★ exp(I * w * Z) = ∑' n, ((I * w)^n / n!) • (F ★ Z^{★ n})`
in `WienerLine ρ (JetC i lo hi)`. -/
def expCompLine (hρ : 0 ≤ ρ) (w : ℝ) (F Z : WienerLine ρ (JetC i lo hi)) :
    WienerLine ρ (JetC i lo hi) :=
  ∑' n : ℕ, ((I * (w : ℂ)) ^ n / (n.factorial : ℂ)) • powConvLine hρ F Z n

lemma expCompLine_summable (hρ : 0 ≤ ρ) (w : ℝ) (F Z : WienerLine ρ (JetC i lo hi)) :
    Summable (fun n : ℕ => ‖((I * (w : ℂ)) ^ n / (n.factorial : ℂ)) • powConvLine hρ F Z n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((Real.summable_pow_div_factorial (|w| * ‖Z‖)).mul_left ‖F‖)
  rw [norm_smul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_natCast]
  calc |w| ^ n / (n.factorial : ℝ) * ‖powConvLine hρ F Z n‖
      ≤ |w| ^ n / (n.factorial : ℝ) * (‖F‖ * ‖Z‖ ^ n) :=
        mul_le_mul_of_nonneg_left (powConvLine_norm_le hρ F Z n) (by positivity)
    _ = ‖F‖ * ((|w| * ‖Z‖) ^ n / (n.factorial : ℝ)) := by rw [mul_pow]; ring

theorem expCompLine_norm_le (hρ : 0 ≤ ρ) (w : ℝ) (F Z : WienerLine ρ (JetC i lo hi)) :
    ‖expCompLine hρ w F Z‖ ≤ ‖F‖ * exp (|w| * ‖Z‖) := by
  calc ‖expCompLine hρ w F Z‖
      ≤ ∑' n : ℕ, ‖((I * (w : ℂ)) ^ n / (n.factorial : ℂ)) • powConvLine hρ F Z n‖ :=
        norm_tsum_le_tsum_norm (expCompLine_summable hρ w F Z)
    _ ≤ ∑' n : ℕ, ‖F‖ * ((|w| * ‖Z‖) ^ n / (n.factorial : ℝ)) := by
        refine (expCompLine_summable hρ w F Z).tsum_le_tsum (fun n => ?_)
          ((Real.summable_pow_div_factorial _).mul_left ‖F‖)
        rw [norm_smul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_natCast]
        calc |w| ^ n / (n.factorial : ℝ) * ‖powConvLine hρ F Z n‖
            ≤ |w| ^ n / (n.factorial : ℝ) * (‖F‖ * ‖Z‖ ^ n) :=
              mul_le_mul_of_nonneg_left (powConvLine_norm_le hρ F Z n) (by positivity)
          _ = ‖F‖ * ((|w| * ‖Z‖) ^ n / (n.factorial : ℝ)) := by rw [mul_pow]; ring
    _ = ‖F‖ * exp (|w| * ‖Z‖) := by
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

theorem expCompLine_lip (hρ : 0 ≤ ρ) (w : ℝ) (F Z₁ Z₂ : WienerLine ρ (JetC i lo hi))
    {R : ℝ} (hZ₁ : ‖Z₁‖ ≤ R) (hZ₂ : ‖Z₂‖ ≤ R) :
    ‖expCompLine hρ w F Z₁ - expCompLine hρ w F Z₂‖ ≤
      ‖F‖ * |w| * exp (|w| * R) * ‖Z₁ - Z₂‖ := by
  have h1 := (expCompLine_summable hρ w F Z₁).of_norm
  have h2 := (expCompLine_summable hρ w F Z₂).of_norm
  rw [expCompLine, expCompLine, ← h1.tsum_sub h2]
  have hdom_sum : Summable (fun n : ℕ =>
      ‖F‖ * |w| * ‖Z₁ - Z₂‖ * (if n = 0 then 0 else (|w| * R) ^ (n - 1) / ((n - 1).factorial : ℝ))) := by
    have hs : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (|w| * R) ^ (n - 1) / ((n - 1).factorial : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      simpa using Real.summable_pow_div_factorial (|w| * R)
    exact hs.mul_left _
  have hterm : ∀ n : ℕ,
      ‖((I * (w : ℂ)) ^ n / (n.factorial : ℂ)) • powConvLine hρ F Z₁ n -
        ((I * (w : ℂ)) ^ n / (n.factorial : ℂ)) • powConvLine hρ F Z₂ n‖ ≤
      ‖F‖ * |w| * ‖Z₁ - Z₂‖ * (if n = 0 then 0 else (|w| * R) ^ (n - 1) / ((n - 1).factorial : ℝ)) := by
    intro n
    rw [← smul_sub, norm_smul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    cases n with
    | zero => simp [powConvLine]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        simp [Nat.factorial_succ]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      calc |w| ^ (m + 1) / ((m + 1).factorial : ℝ) * ‖powConvLine hρ F Z₁ (m + 1) - powConvLine hρ F Z₂ (m + 1)‖
          ≤ |w| ^ (m + 1) / ((m + 1).factorial : ℝ) *
              (((m + 1 : ℕ) : ℝ) * ‖F‖ * R ^ m * ‖Z₁ - Z₂‖) := by
            have hle := powConvLine_sub_norm_le hρ F Z₁ Z₂ hZ₁ hZ₂ (m + 1)
            simpa only [Nat.add_sub_cancel] using mul_le_mul_of_nonneg_left hle (by positivity)
        _ = ‖F‖ * |w| * ‖Z₁ - Z₂‖ * ((|w| * R) ^ m / (m.factorial : ℝ)) := by
            rw [hfac, pow_succ, mul_pow]
            field_simp [hm1]
  have hnorm_sum : Summable (fun n : ℕ =>
      ‖((I * (w : ℂ)) ^ n / (n.factorial : ℂ)) • powConvLine hρ F Z₁ n -
        ((I * (w : ℂ)) ^ n / (n.factorial : ℂ)) • powConvLine hρ F Z₂ n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hdom_sum
  calc ‖∑' n : ℕ, (((I * (w : ℂ)) ^ n / (n.factorial : ℂ)) • powConvLine hρ F Z₁ n -
          ((I * (w : ℂ)) ^ n / (n.factorial : ℂ)) • powConvLine hρ F Z₂ n)‖
      ≤ ∑' n : ℕ, ‖((I * (w : ℂ)) ^ n / (n.factorial : ℂ)) • powConvLine hρ F Z₁ n -
          ((I * (w : ℂ)) ^ n / (n.factorial : ℂ)) • powConvLine hρ F Z₂ n‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, ‖F‖ * |w| * ‖Z₁ - Z₂‖ *
          (if n = 0 then 0 else (|w| * R) ^ (n - 1) / ((n - 1).factorial : ℝ)) :=
        hnorm_sum.tsum_le_tsum hterm hdom_sum
    _ = ‖F‖ * |w| * ‖Z₁ - Z₂‖ *
          ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (|w| * R) ^ (n - 1) / ((n - 1).factorial : ℝ)) :=
        tsum_mul_left
    _ = ‖F‖ * |w| * exp (|w| * R) * ‖Z₁ - Z₂‖ := by
        have hshift : (∑' n : ℕ, (if n = 0 then (0 : ℝ) else (|w| * R) ^ (n - 1) / ((n - 1).factorial : ℝ))) =
            ∑' m : ℕ, (|w| * R) ^ m / (m.factorial : ℝ) := by
          have hs : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (|w| * R) ^ (n - 1) / ((n - 1).factorial : ℝ)) := by
            rw [← summable_nat_add_iff 1]; simpa using Real.summable_pow_div_factorial (|w| * R)
          rw [hs.tsum_eq_zero_add]
          simp only [↓reduceIte, zero_add, Nat.succ_ne_zero, Nat.add_sub_cancel]
        rw [hshift, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]; ring

lemma expCompLine_sub_left (hρ : 0 ≤ ρ) (w : ℝ) (F₁ F₂ Z : WienerLine ρ (JetC i lo hi)) :
    expCompLine hρ w (F₁ - F₂) Z = expCompLine hρ w F₁ Z - expCompLine hρ w F₂ Z := by
  have h1 := (expCompLine_summable hρ w F₁ Z).of_norm
  have h2 := (expCompLine_summable hρ w F₂ Z).of_norm
  rw [expCompLine, expCompLine, expCompLine, ← h1.tsum_sub h2]
  refine tsum_congr fun n => ?_
  rw [sub_eq_add_neg, powConvLine_add_left, ← neg_one_smul ℂ F₂, powConvLine_smul_left,
    neg_one_smul, ← sub_eq_add_neg, smul_sub]

/-- Continuous linear evaluation `WienerLine ρ (JetC i lo hi) →L[ℂ] ℂ` at `(x, y)` (order `0`). -/
def wienerLinePtCLM (hρ : 0 ≤ ρ) (x : ℝ) (y : Eset lo hi) :
    WienerLine ρ (JetC i lo hi) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun f => (wienerLineEval f x).val 0 y
       map_add' := fun f g => by
         have h1 := wienerLineEval_add hρ f g x
         rw [h1]; rfl
       map_smul' := fun c f => by
         have h1 : wienerLineEval (c • f) x = c • wienerLineEval f x := by
           unfold wienerLineEval
           rw [← integral_smul]
           refine integral_congr_ae ?_
           filter_upwards [(ae_lineWeight_iff _).1 (Lp.coeFn_smul c f)] with ξ hξ
           rw [hξ, Pi.smul_apply, smul_comm]
         rw [h1]; rfl } : WienerLine ρ (JetC i lo hi) →ₗ[ℂ] ℂ)
    1 (fun f => by
      rw [one_mul]
      have h0 : ‖(wienerLineEval f x).val 0 y‖ ≤ ‖wienerLineEval f x‖ := by
        simpa using JetC.apply_norm_le (wienerLineEval f x) 0 y
      have hev : ‖wienerLineEval f x‖ ≤ ‖f‖ := by
        unfold wienerLineEval
        calc ‖∫ ξ : ℝ, Complex.exp (↑(2 * π * x * ξ) * I) • f ξ‖
            ≤ ∫ ξ : ℝ, ‖Complex.exp (↑(2 * π * x * ξ) * I) • f ξ‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ ξ : ℝ, exp (ρ * |ξ|) * ‖f ξ‖ := by
              refine integral_mono ?_ (wienerLine_integrable_weight f).2 fun ξ => ?_
              · exact (wienerLine_integrable_weight f).2.mono'
                  (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
                    (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable.smul
                    (wienerLine_integrable_weight f).1).norm)
                  (ae_of_all _ fun ξ => by
                    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_smul,
                      Complex.norm_exp_ofReal_mul_I, one_mul]
                    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _))))
              · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
                exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))
          _ = ‖f‖ := (wienerLine_norm_eq f).symm
      exact h0.trans hev)
where
  wienerLineEval_add (hρ : 0 ≤ ρ) (f g : WienerLine ρ (JetC i lo hi)) (x : ℝ) :
      wienerLineEval (f + g) x = wienerLineEval f x + wienerLineEval g x := by
    have hint : ∀ h : WienerLine ρ (JetC i lo hi),
        Integrable (fun ξ : ℝ => Complex.exp (↑(2 * π * x * ξ) * I) • h ξ) volume := fun h => by
      obtain ⟨hm, hi'⟩ := wienerLine_integrable_weight h
      refine hi'.mono' ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable.smul hm)
        (ae_of_all _ fun ξ => ?_)
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))
    unfold wienerLineEval
    rw [← integral_add (hint f) (hint g)]
    refine integral_congr_ae ?_
    filter_upwards [(ae_lineWeight_iff _).1 (Lp.coeFn_add f g)] with ξ hξ
    rw [hξ, Pi.add_apply, smul_add]

/-- Exact evaluation formula for `expCompLine`:
`((wienerLineEval (expCompLine hρ w F Z) x).val 0 y) = (wienerLineEval F x).val 0 y * exp(I * w * (wienerLineEval Z x).val 0 y)`. -/
theorem expCompLine_eval_zero (hρ : 0 ≤ ρ) (w : ℝ) (F Z : WienerLine ρ (JetC i lo hi))
    (x : ℝ) (y : Eset lo hi) :
    (wienerLineEval (expCompLine hρ w F Z) x).val 0 y =
      (wienerLineEval F x).val 0 y * Complex.exp (I * (w : ℂ) * (wienerLineEval Z x).val 0 y) := by
  have hsum := (expCompLine_summable hρ w F Z).of_norm
  have hL := (wienerLinePtCLM hρ x y).map_tsum hsum
  change wienerLinePtCLM hρ x y (expCompLine hρ w F Z) = _
  rw [expCompLine, hL]
  have hterm : ∀ n : ℕ,
      wienerLinePtCLM hρ x y (((I * (w : ℂ)) ^ n / (n.factorial : ℂ)) • powConvLine hρ F Z n) =
      (wienerLineEval F x).val 0 y * ((I * (w : ℂ) * (wienerLineEval Z x).val 0 y) ^ n / (n.factorial : ℂ)) := by
    intro n
    rw [map_smul, smul_eq_mul]
    change ((I * (w : ℂ)) ^ n / (n.factorial : ℂ)) * (wienerLineEval (powConvLine hρ F Z n) x).val 0 y = _
    rw [powConvLine_eval_zero hρ F Z x y n, mul_pow]
    ring
  simp_rw [hterm, tsum_mul_left]
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]

end LineConv

/-! ### 2. Convolution Banach algebra on `WienerPer N ρ (JetC i lo hi)` -/

section PerConv

variable {i N : ℕ} {lo hi ρ : ℝ}

/-- Raw periodic Fourier convolution `(a ★ b)(k) = ∑' j : ℤ, mulJet (a (k - j)) (b j)`. -/
def wienerPerConvFun (a b : WienerPer N ρ (JetC i lo hi)) (k : ℤ) : JetC i lo hi :=
  ∑' j : ℤ, JetC.mulJet (a (k - j)) (b j)

private lemma wienerPerConv_summable_prod_gen {A : Type*} [NormedAddCommGroup A]
    (mul : A → A → A) (hmul : ∀ a b, ‖mul a b‖ ≤ ‖a‖ * ‖b‖)
    (hρ : 0 ≤ ρ) (a b : WienerPer N ρ A) :
    Summable (fun p : ℤ × ℤ =>
        exp (ρ * |((p.1 : ℝ) / N)|) * ‖mul (a (p.1 - p.2)) (b p.2)‖) ∧
    (∑' p : ℤ × ℤ, exp (ρ * |((p.1 : ℝ) / N)|) * ‖mul (a (p.1 - p.2)) (b p.2)‖) ≤ ‖a‖ * ‖b‖ := by
  have ha := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a))
  have hb := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp b))
  let Φ : ℤ × ℤ → ℝ := fun q =>
    (exp (ρ * |(q.1 : ℝ) / N|) * ‖a q.1‖) * (exp (ρ * |(q.2 : ℝ) / N|) * ‖b q.2‖)
  have hΦ_sum : Summable Φ := ha.mul_of_nonneg hb (fun _ => by positivity) (fun _ => by positivity)
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.1 - p.2, p.2)
      invFun := fun q => (q.1 + q.2, q.2)
      left_inv := fun p => by simp
      right_inv := fun q => by simp }
  have hΦe_sum : Summable (Φ ∘ e) := hΦ_sum.comp_injective e.injective
  have hdom : ∀ p : ℤ × ℤ,
      exp (ρ * |(p.1 : ℝ) / N|) * ‖mul (a (p.1 - p.2)) (b p.2)‖ ≤ (Φ ∘ e) p := by
    intro p
    have htri : |(p.1 : ℝ) / N| ≤ |((p.1 - p.2 : ℤ) : ℝ) / N| + |(p.2 : ℝ) / N| := by
      have heq : (p.1 : ℝ) / N = ((p.1 - p.2 : ℤ) : ℝ) / N + (p.2 : ℝ) / N := by
        push_cast; ring
      rw [heq]; exact abs_add_le _ _
    have hexp : exp (ρ * |(p.1 : ℝ) / N|) ≤
        exp (ρ * |((p.1 - p.2 : ℤ) : ℝ) / N|) * exp (ρ * |(p.2 : ℝ) / N|) := by
      rw [← exp_add, ← mul_add]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htri hρ)
    calc exp (ρ * |(p.1 : ℝ) / N|) * ‖mul (a (p.1 - p.2)) (b p.2)‖
        ≤ (exp (ρ * |((p.1 - p.2 : ℤ) : ℝ) / N|) * exp (ρ * |(p.2 : ℝ) / N|)) *
            (‖a (p.1 - p.2)‖ * ‖b p.2‖) :=
          mul_le_mul hexp (hmul _ _) (norm_nonneg _) (by positivity)
      _ = (Φ ∘ e) p := by simp only [Φ, e, Function.comp_def, Equiv.coe_fn_mk]; ring
  have hsum : Summable (fun p : ℤ × ℤ =>
      exp (ρ * |(p.1 : ℝ) / N|) * ‖mul (a (p.1 - p.2)) (b p.2)‖) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hdom hΦe_sum
  refine ⟨hsum, ?_⟩
  calc ∑' p : ℤ × ℤ, exp (ρ * |(p.1 : ℝ) / N|) * ‖mul (a (p.1 - p.2)) (b p.2)‖
      ≤ ∑' p : ℤ × ℤ, (Φ ∘ e) p := hsum.tsum_le_tsum hdom hΦe_sum
    _ = ∑' q : ℤ × ℤ, Φ q := e.tsum_eq Φ
    _ = ∑' k : ℤ, ∑' j : ℤ, Φ (k, j) := hΦ_sum.tsum_prod
    _ = (∑' k : ℤ, exp (ρ * |(k : ℝ) / N|) * ‖a k‖) *
        (∑' j : ℤ, exp (ρ * |(j : ℝ) / N|) * ‖b j‖) := by
        dsimp only [Φ]
        simp_rw [tsum_mul_left, tsum_mul_right]
    _ = ‖a‖ * ‖b‖ := by rw [wienerPer_norm_eq, wienerPer_norm_eq, perNorm, perNorm]

private lemma wienerPerConv_summable_prod (hρ : 0 ≤ ρ) (a b : WienerPer N ρ (JetC i lo hi)) :
    Summable (fun p : ℤ × ℤ =>
        exp (ρ * |((p.1 : ℝ) / N)|) * ‖JetC.mulJet (a (p.1 - p.2)) (b p.2)‖) ∧
    (∑' p : ℤ × ℤ, exp (ρ * |((p.1 : ℝ) / N)|) * ‖JetC.mulJet (a (p.1 - p.2)) (b p.2)‖) ≤ ‖a‖ * ‖b‖ :=
  wienerPerConv_summable_prod_gen JetC.mulJet JetC.mulJet_norm_le hρ a b

/-- Outer summability of a product-summable nonneg double series on `ℤ × ℤ`. -/
private lemma summable_tsum_of_prod {f : ℤ × ℤ → ℝ} (hf : Summable f) :
    Summable (fun k : ℤ => ∑' j : ℤ, f (k, j)) :=
  (hf.hasSum.prod_fiberwise fun k => (hf.prod_factor k).hasSum).summable

private lemma wienerPerConv_summable_gen {A : Type*} [NormedAddCommGroup A] [CompleteSpace A]
    (mul : A → A → A) (hmul : ∀ a b, ‖mul a b‖ ≤ ‖a‖ * ‖b‖)
    (hρ : 0 ≤ ρ) (a b : WienerPer N ρ A) :
    Summable (fun k : ℤ => exp (ρ * |(k : ℝ) / N|) * ‖∑' j : ℤ, mul (a (k - j)) (b j)‖) := by
  obtain ⟨hprod, _⟩ := wienerPerConv_summable_prod_gen mul hmul hρ a b
  have houter := summable_tsum_of_prod hprod
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) houter
  have hsec : Summable (fun j : ℤ => ‖mul (a (k - j)) (b j)‖) := by
    have h1 : Summable (fun j : ℤ => exp (ρ * |(k : ℝ) / N|) * ‖mul (a (k - j)) (b j)‖) :=
      hprod.prod_factor k
    exact (h1.mul_left (exp (ρ * |(k : ℝ) / N|))⁻¹).congr fun j => by
      rw [← mul_assoc, inv_mul_cancel₀ (exp_pos _).ne', one_mul]
  dsimp only
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsec) (exp_pos _).le

/-- Convolution product on `WienerPer N ρ (JetC i lo hi)` (`ρ ≥ 0`), forming a Banach algebra
with exact submultiplicativity `‖a ★ b‖ ≤ ‖a‖ * ‖b‖`. -/
def wienerPerConv (hρ : 0 ≤ ρ) (a b : WienerPer N ρ (JetC i lo hi)) :
    WienerPer N ρ (JetC i lo hi) :=
  wienerPerOf (wienerPerConvFun a b)
    (wienerPerConv_summable_gen JetC.mulJet JetC.mulJet_norm_le hρ a b)

lemma wienerPerConv_apply (hρ : 0 ≤ ρ) (a b : WienerPer N ρ (JetC i lo hi)) (k : ℤ) :
    (wienerPerConv hρ a b : ℤ → JetC i lo hi) k = wienerPerConvFun a b k :=
  wienerPerOf_apply _ k

private lemma wienerPerConv_sec_summable_gen {A : Type*} [NormedAddCommGroup A] [CompleteSpace A]
    (mul : A → A → A) (hmul : ∀ a b, ‖mul a b‖ ≤ ‖a‖ * ‖b‖)
    (hρ : 0 ≤ ρ) (a b : WienerPer N ρ A) (k : ℤ) :
    Summable (fun j : ℤ => ‖mul (a (k - j)) (b j)‖) := by
  obtain ⟨hprod, _⟩ := wienerPerConv_summable_prod_gen mul hmul hρ a b
  have h1 : Summable (fun j : ℤ => exp (ρ * |(k : ℝ) / N|) * ‖mul (a (k - j)) (b j)‖) :=
    hprod.prod_factor k
  exact (h1.mul_left (exp (ρ * |(k : ℝ) / N|))⁻¹).congr fun j => by
    rw [← mul_assoc, inv_mul_cancel₀ (exp_pos _).ne', one_mul]

private lemma wienerPerConv_norm_le_gen {A : Type*} [NormedAddCommGroup A] [CompleteSpace A]
    (mul : A → A → A) (hmul : ∀ a b, ‖mul a b‖ ≤ ‖a‖ * ‖b‖)
    (hρ : 0 ≤ ρ) (a b : WienerPer N ρ A) :
    (∑' k : ℤ, exp (ρ * |(k : ℝ) / N|) * ‖∑' j : ℤ, mul (a (k - j)) (b j)‖) ≤ ‖a‖ * ‖b‖ := by
  obtain ⟨hprod, hprod_le⟩ := wienerPerConv_summable_prod_gen mul hmul hρ a b
  have houter := summable_tsum_of_prod hprod
  have hlhs := wienerPerConv_summable_gen mul hmul hρ a b
  calc ∑' k : ℤ, exp (ρ * |(k : ℝ) / N|) * ‖∑' j : ℤ, mul (a (k - j)) (b j)‖
      ≤ ∑' k : ℤ, ∑' j : ℤ, exp (ρ * |(k : ℝ) / N|) * ‖mul (a (k - j)) (b j)‖ := by
        refine hlhs.tsum_le_tsum (fun k => ?_) houter
        have hsec := wienerPerConv_sec_summable_gen mul hmul hρ a b k
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsec) (exp_pos _).le
    _ = ∑' p : ℤ × ℤ, exp (ρ * |(p.1 : ℝ) / N|) * ‖mul (a (p.1 - p.2)) (b p.2)‖ :=
        (hprod.tsum_prod).symm
    _ ≤ ‖a‖ * ‖b‖ := hprod_le

/-- Exact Banach-algebra submultiplicativity on `WienerPer N ρ (JetC i lo hi)`:
`‖wienerPerConv hρ a b‖ ≤ ‖a‖ * ‖b‖`. -/
theorem wienerPerConv_norm_le (hρ : 0 ≤ ρ) (a b : WienerPer N ρ (JetC i lo hi)) :
    ‖wienerPerConv hρ a b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [wienerPer_norm_eq, perNorm]
  have heq : (∑' k : ℤ, exp (ρ * |(k : ℝ) / N|) * ‖(wienerPerConv hρ a b : ℤ → JetC i lo hi) k‖) =
      ∑' k : ℤ, exp (ρ * |(k : ℝ) / N|) * ‖∑' j : ℤ, JetC.mulJet (a (k - j)) (b j)‖ :=
    tsum_congr fun k => by rw [wienerPerConv_apply hρ a b k]; rfl
  rw [heq]
  exact wienerPerConv_norm_le_gen JetC.mulJet JetC.mulJet_norm_le hρ a b

private lemma wienerPerEval_conv_gen {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℂ A] [CompleteSpace A]
    (mul : A →L[ℂ] A →L[ℂ] A) (hmul : ∀ a b, ‖mul a b‖ ≤ ‖a‖ * ‖b‖)
    (hρ : 0 ≤ ρ) (a b : WienerPer N ρ A) (x : ℝ) :
    (∑' k : ℤ, Complex.exp (↑(x * (k : ℝ) / N) * I) • (∑' j : ℤ, mul (a (k - j)) (b j))) =
      mul (wienerPerEval a x) (wienerPerEval b x) := by
  obtain ⟨hprod, _⟩ := wienerPerConv_summable_prod_gen (fun u v => mul u v) hmul hρ a b
  have ha := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a))
  have hb := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp b))
  have ha_norm : Summable (fun k : ℤ => ‖Complex.exp (↑(x * (k : ℝ) / N) * I) • a k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))) ha
  have ha_s : Summable (fun k : ℤ => Complex.exp (↑(x * (k : ℝ) / N) * I) • a k) := ha_norm.of_norm
  have hb_norm : Summable (fun j : ℤ => ‖Complex.exp (↑(x * (j : ℝ) / N) * I) • b j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))) hb
  have hb_s : Summable (fun j : ℤ => Complex.exp (↑(x * (j : ℝ) / N) * I) • b j) := hb_norm.of_norm
  let H : ℤ × ℤ → A := fun p =>
    Complex.exp (↑(x * (p.1 : ℝ) / N) * I) • mul (a (p.1 - p.2)) (b p.2)
  have hH_norm : Summable (fun p : ℤ × ℤ => ‖H p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => by
      dsimp only [H]
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))) hprod
  have hH_sum : Summable H := hH_norm.of_norm
  have hlhs : (∑' k : ℤ, Complex.exp (↑(x * (k : ℝ) / N) * I) • (∑' j : ℤ, mul (a (k - j)) (b j))) =
      ∑' p : ℤ × ℤ, H p := by
    have hpull : ∀ k : ℤ,
        Complex.exp (↑(x * (k : ℝ) / N) * I) • (∑' j : ℤ, mul (a (k - j)) (b j)) =
        ∑' j : ℤ, H (k, j) := fun k => by
      have hsec : Summable (fun j : ℤ => mul (a (k - j)) (b j)) :=
        (wienerPerConv_sec_summable_gen (fun u v => mul u v) hmul hρ a b k).of_norm
      exact (Complex.exp (↑(x * (k : ℝ) / N) * I) • ContinuousLinearMap.id ℂ A).map_tsum hsec
    simp_rw [hpull]
    exact hH_sum.tsum_prod.symm
  rw [hlhs, hH_sum.tsum_prod, ← Summable.tsum_comm' (f := fun k j => H (k, j)) hH_sum
    (fun k => hH_sum.prod_factor k) (fun j => hH_sum.prod_symm.prod_factor j)]
  have hinner : ∀ j : ℤ, (∑' k : ℤ, H (k, j)) =
      mul (wienerPerEval a x) (Complex.exp (↑(x * (j : ℝ) / N) * I) • b j) := by
    intro j
    let shift : ℤ ≃ ℤ := Equiv.addRight j
    rw [← shift.tsum_eq (fun k => H (k, j))]
    have hrew : (∑' u : ℤ, H (shift u, j)) =
        ∑' u : ℤ, (mul.flip (Complex.exp (↑(x * (j : ℝ) / N) * I) • b j))
          (Complex.exp (↑(x * (u : ℝ) / N) * I) • a u) := by
      refine tsum_congr fun u => ?_
      dsimp only [H, shift, ContinuousLinearMap.flip_apply]
      rw [Equiv.coe_addRight, add_sub_cancel_right, map_smul, map_smul]
      change Complex.exp (↑(x * ((u + j : ℤ) : ℝ) / N) * I) • (mul (a u)) (b j) =
        Complex.exp (↑(x * (j : ℝ) / N) * I) • (Complex.exp (↑(x * (u : ℝ) / N) * I) • (mul (a u)) (b j))
      rw [smul_smul, ← Complex.exp_add]
      have harg : (x * ((u + j : ℤ) : ℝ) / (N : ℝ) : ℝ) =
          x * (j : ℝ) / (N : ℝ) + x * (u : ℝ) / (N : ℝ) := by push_cast; ring
      congr 1; rw [harg]; push_cast; ring
    rw [hrew, ← (mul.flip (Complex.exp (↑(x * (j : ℝ) / N) * I) • b j)).map_tsum ha_s]
    rfl
  simp_rw [hinner]
  exact (mul (wienerPerEval a x)).map_tsum hb_s |>.symm

/-- Evaluation homomorphism on `WienerPer N ρ (JetC i lo hi)`:
`wienerPerEval (a ★ b) x = mulJet (wienerPerEval a x) (wienerPerEval b x)`. -/
theorem wienerPerEval_conv (hρ : 0 ≤ ρ) (a b : WienerPer N ρ (JetC i lo hi)) (x : ℝ) :
    wienerPerEval (wienerPerConv hρ a b) x =
      JetC.mulJet (wienerPerEval a x) (wienerPerEval b x) := by
  have heq : wienerPerEval (wienerPerConv hρ a b) x =
      ∑' k : ℤ, Complex.exp (↑(x * (k : ℝ) / N) * I) •
        (∑' j : ℤ, JetC.mulCLM (a (k - j)) (b j)) := by
    unfold wienerPerEval
    refine tsum_congr fun k => by rw [wienerPerConv_apply hρ a b k]; rfl
  rw [heq]
  exact wienerPerEval_conv_gen JetC.mulCLM JetC.mulJet_norm_le hρ a b x

lemma wienerPerConv_add_left (hρ : 0 ≤ ρ) (a₁ a₂ b : WienerPer N ρ (JetC i lo hi)) :
    wienerPerConv hρ (a₁ + a₂) b = wienerPerConv hρ a₁ b + wienerPerConv hρ a₂ b := by
  apply Lp.ext
  refine (ae_perWeight_iff _).2 fun k => ?_
  have ha := (ae_perWeight_iff _).1 (Lp.coeFn_add a₁ a₂)
  have hc := (ae_perWeight_iff _).1 (Lp.coeFn_add (wienerPerConv hρ a₁ b) (wienerPerConv hρ a₂ b)) k
  rw [wienerPerConv_apply hρ (a₁ + a₂) b k, hc, Pi.add_apply,
    wienerPerConv_apply hρ a₁ b k, wienerPerConv_apply hρ a₂ b k]
  dsimp only [wienerPerConvFun]
  have hs : ∀ u : WienerPer N ρ (JetC i lo hi), Summable (fun j : ℤ => JetC.mulJet (u (k - j)) (b j)) := fun u =>
    (wienerPerConv_sec_summable_gen JetC.mulJet JetC.mulJet_norm_le hρ u b k).of_norm
  rw [← (hs a₁).tsum_add (hs a₂)]
  refine tsum_congr fun j => by rw [ha (k - j), Pi.add_apply, JetC.mulJet_add_left]

lemma wienerPerConv_add_right (hρ : 0 ≤ ρ) (a b₁ b₂ : WienerPer N ρ (JetC i lo hi)) :
    wienerPerConv hρ a (b₁ + b₂) = wienerPerConv hρ a b₁ + wienerPerConv hρ a b₂ := by
  apply Lp.ext
  refine (ae_perWeight_iff _).2 fun k => ?_
  have hb := (ae_perWeight_iff _).1 (Lp.coeFn_add b₁ b₂)
  have hc := (ae_perWeight_iff _).1 (Lp.coeFn_add (wienerPerConv hρ a b₁) (wienerPerConv hρ a b₂)) k
  rw [wienerPerConv_apply hρ a (b₁ + b₂) k, hc, Pi.add_apply,
    wienerPerConv_apply hρ a b₁ k, wienerPerConv_apply hρ a b₂ k]
  dsimp only [wienerPerConvFun]
  have hs : ∀ v : WienerPer N ρ (JetC i lo hi), Summable (fun j : ℤ => JetC.mulJet (a (k - j)) (v j)) := fun v =>
    (wienerPerConv_sec_summable_gen JetC.mulJet JetC.mulJet_norm_le hρ a v k).of_norm
  rw [← (hs b₁).tsum_add (hs b₂)]
  refine tsum_congr fun j => by rw [hb j, Pi.add_apply, JetC.mulJet_add_right]

lemma wienerPerConv_smul_left (hρ : 0 ≤ ρ) (c : ℂ) (a b : WienerPer N ρ (JetC i lo hi)) :
    wienerPerConv hρ (c • a) b = c • wienerPerConv hρ a b := by
  apply Lp.ext
  refine (ae_perWeight_iff _).2 fun k => ?_
  have ha := (ae_perWeight_iff _).1 (Lp.coeFn_smul c a)
  have hc := (ae_perWeight_iff _).1 (Lp.coeFn_smul c (wienerPerConv hρ a b)) k
  rw [wienerPerConv_apply hρ (c • a) b k, hc, Pi.smul_apply, wienerPerConv_apply hρ a b k]
  dsimp only [wienerPerConvFun]
  have hs : Summable (fun j : ℤ => JetC.mulJet (a (k - j)) (b j)) :=
    (wienerPerConv_sec_summable_gen JetC.mulJet JetC.mulJet_norm_le hρ a b k).of_norm
  have hsc := (c • ContinuousLinearMap.id ℂ (JetC i lo hi)).map_tsum hs
  change ∑' j : ℤ, JetC.mulJet ((c • a) (k - j)) (b j) = c • ∑' j : ℤ, JetC.mulJet (a (k - j)) (b j)
  rw [show c • ∑' j : ℤ, JetC.mulJet (a (k - j)) (b j) =
      ∑' j : ℤ, c • JetC.mulJet (a (k - j)) (b j) from hsc]
  refine tsum_congr fun j => by rw [ha (k - j), Pi.smul_apply, JetC.mulJet_smul_left]

lemma wienerPerConv_smul_right (hρ : 0 ≤ ρ) (c : ℂ) (a b : WienerPer N ρ (JetC i lo hi)) :
    wienerPerConv hρ a (c • b) = c • wienerPerConv hρ a b := by
  apply Lp.ext
  refine (ae_perWeight_iff _).2 fun k => ?_
  have hb := (ae_perWeight_iff _).1 (Lp.coeFn_smul c b)
  have hc := (ae_perWeight_iff _).1 (Lp.coeFn_smul c (wienerPerConv hρ a b)) k
  rw [wienerPerConv_apply hρ a (c • b) k, hc, Pi.smul_apply, wienerPerConv_apply hρ a b k]
  dsimp only [wienerPerConvFun]
  have hs : Summable (fun j : ℤ => JetC.mulJet (a (k - j)) (b j)) :=
    (wienerPerConv_sec_summable_gen JetC.mulJet JetC.mulJet_norm_le hρ a b k).of_norm
  have hsc := (c • ContinuousLinearMap.id ℂ (JetC i lo hi)).map_tsum hs
  change ∑' j : ℤ, JetC.mulJet (a (k - j)) ((c • b) j) = c • ∑' j : ℤ, JetC.mulJet (a (k - j)) (b j)
  rw [show c • ∑' j : ℤ, JetC.mulJet (a (k - j)) (b j) =
      ∑' j : ℤ, c • JetC.mulJet (a (k - j)) (b j) from hsc]
  refine tsum_congr fun j => by rw [hb j, Pi.smul_apply, JetC.mulJet_smul_right]

lemma wienerPerConv_sub_left (hρ : 0 ≤ ρ) (a₁ a₂ b : WienerPer N ρ (JetC i lo hi)) :
    wienerPerConv hρ (a₁ - a₂) b = wienerPerConv hρ a₁ b - wienerPerConv hρ a₂ b := by
  rw [sub_eq_add_neg, wienerPerConv_add_left, ← neg_one_smul ℂ a₂, wienerPerConv_smul_left,
    neg_one_smul, ← sub_eq_add_neg]

lemma wienerPerConv_sub_right (hρ : 0 ≤ ρ) (a b₁ b₂ : WienerPer N ρ (JetC i lo hi)) :
    wienerPerConv hρ a (b₁ - b₂) = wienerPerConv hρ a b₁ - wienerPerConv hρ a b₂ := by
  rw [sub_eq_add_neg, wienerPerConv_add_right, ← neg_one_smul ℂ b₂, wienerPerConv_smul_right,
    neg_one_smul, ← sub_eq_add_neg]

/-- Iterated periodic convolution `F ★ Z^{★ n}` in `WienerPer N ρ (JetC i lo hi)`. -/
def powConvPer (hρ : 0 ≤ ρ) (F Z : WienerPer N ρ (JetC i lo hi)) :
    ℕ → WienerPer N ρ (JetC i lo hi)
  | 0 => F
  | n + 1 => wienerPerConv hρ (powConvPer hρ F Z n) Z

lemma powConvPer_norm_le (hρ : 0 ≤ ρ) (F Z : WienerPer N ρ (JetC i lo hi)) :
    ∀ n : ℕ, ‖powConvPer hρ F Z n‖ ≤ ‖F‖ * ‖Z‖ ^ n
  | 0 => by simp [powConvPer]
  | n + 1 => by
    dsimp only [powConvPer]
    calc ‖wienerPerConv hρ (powConvPer hρ F Z n) Z‖
        ≤ ‖powConvPer hρ F Z n‖ * ‖Z‖ := wienerPerConv_norm_le hρ _ _
      _ ≤ (‖F‖ * ‖Z‖ ^ n) * ‖Z‖ := mul_le_mul_of_nonneg_right (powConvPer_norm_le hρ F Z n) (norm_nonneg _)
      _ = ‖F‖ * ‖Z‖ ^ (n + 1) := by rw [pow_succ]; ring

lemma powConvPer_sub_norm_le (hρ : 0 ≤ ρ) (F Z₁ Z₂ : WienerPer N ρ (JetC i lo hi))
    {R : ℝ} (hZ₁ : ‖Z₁‖ ≤ R) (hZ₂ : ‖Z₂‖ ≤ R) :
    ∀ n : ℕ, ‖powConvPer hρ F Z₁ n - powConvPer hρ F Z₂ n‖ ≤
      (n : ℝ) * ‖F‖ * R ^ (n - 1) * ‖Z₁ - Z₂‖
  | 0 => by simp [powConvPer]
  | n + 1 => by
    have hR : 0 ≤ R := (norm_nonneg Z₁).trans hZ₁
    dsimp only [powConvPer]
    have hsplit : wienerPerConv hρ (powConvPer hρ F Z₁ n) Z₁ -
        wienerPerConv hρ (powConvPer hρ F Z₂ n) Z₂ =
        wienerPerConv hρ (powConvPer hρ F Z₁ n - powConvPer hρ F Z₂ n) Z₁ +
        wienerPerConv hρ (powConvPer hρ F Z₂ n) (Z₁ - Z₂) := by
      rw [wienerPerConv_sub_left, wienerPerConv_sub_right]; abel
    rw [hsplit]
    have h1 : ‖wienerPerConv hρ (powConvPer hρ F Z₁ n - powConvPer hρ F Z₂ n) Z₁‖ ≤
        (n : ℝ) * ‖F‖ * R ^ n * ‖Z₁ - Z₂‖ := by
      calc ‖wienerPerConv hρ (powConvPer hρ F Z₁ n - powConvPer hρ F Z₂ n) Z₁‖
          ≤ ‖powConvPer hρ F Z₁ n - powConvPer hρ F Z₂ n‖ * ‖Z₁‖ := wienerPerConv_norm_le hρ _ _
        _ ≤ ((n : ℝ) * ‖F‖ * R ^ (n - 1) * ‖Z₁ - Z₂‖) * R :=
            mul_le_mul (powConvPer_sub_norm_le hρ F Z₁ Z₂ hZ₁ hZ₂ n) hZ₁ (norm_nonneg _) (by positivity)
        _ = (n : ℝ) * ‖F‖ * R ^ n * ‖Z₁ - Z₂‖ := by
            cases n with
            | zero => simp
            | succ m => simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
    have h2 : ‖wienerPerConv hρ (powConvPer hρ F Z₂ n) (Z₁ - Z₂)‖ ≤
        ‖F‖ * R ^ n * ‖Z₁ - Z₂‖ := by
      calc ‖wienerPerConv hρ (powConvPer hρ F Z₂ n) (Z₁ - Z₂)‖
          ≤ ‖powConvPer hρ F Z₂ n‖ * ‖Z₁ - Z₂‖ := wienerPerConv_norm_le hρ _ _
        _ ≤ (‖F‖ * ‖Z₂‖ ^ n) * ‖Z₁ - Z₂‖ :=
            mul_le_mul_of_nonneg_right (powConvPer_norm_le hρ F Z₂ n) (norm_nonneg _)
        _ ≤ (‖F‖ * R ^ n) * ‖Z₁ - Z₂‖ := by gcongr
        _ = ‖F‖ * R ^ n * ‖Z₁ - Z₂‖ := by ring
    calc ‖_ + _‖ ≤ ‖wienerPerConv hρ (powConvPer hρ F Z₁ n - powConvPer hρ F Z₂ n) Z₁‖ +
            ‖wienerPerConv hρ (powConvPer hρ F Z₂ n) (Z₁ - Z₂)‖ := norm_add_le _ _
      _ ≤ (n : ℝ) * ‖F‖ * R ^ n * ‖Z₁ - Z₂‖ + ‖F‖ * R ^ n * ‖Z₁ - Z₂‖ := add_le_add h1 h2
      _ = ((n + 1 : ℕ) : ℝ) * ‖F‖ * R ^ ((n + 1) - 1) * ‖Z₁ - Z₂‖ := by
          simp only [Nat.add_sub_cancel]; push_cast; ring

lemma powConvPer_eval_zero (hρ : 0 ≤ ρ) (F Z : WienerPer N ρ (JetC i lo hi)) (x : ℝ)
    (y : Eset lo hi) :
    ∀ n : ℕ, (wienerPerEval (powConvPer hρ F Z n) x).val 0 y =
      (wienerPerEval F x).val 0 y * ((wienerPerEval Z x).val 0 y) ^ n
  | 0 => by simp [powConvPer]
  | n + 1 => by
    dsimp only [powConvPer]
    rw [wienerPerEval_conv hρ, JetC.mulJet_val_zero, powConvPer_eval_zero hρ F Z x y n, pow_succ]
    ring

lemma powConvPer_add_left (hρ : 0 ≤ ρ) (F₁ F₂ Z : WienerPer N ρ (JetC i lo hi)) :
    ∀ n : ℕ, powConvPer hρ (F₁ + F₂) Z n = powConvPer hρ F₁ Z n + powConvPer hρ F₂ Z n
  | 0 => rfl
  | n + 1 => by
    dsimp only [powConvPer]
    rw [powConvPer_add_left hρ F₁ F₂ Z n, wienerPerConv_add_left]

lemma powConvPer_smul_left (hρ : 0 ≤ ρ) (c : ℂ) (F Z : WienerPer N ρ (JetC i lo hi)) :
    ∀ n : ℕ, powConvPer hρ (c • F) Z n = c • powConvPer hρ F Z n
  | 0 => rfl
  | n + 1 => by
    dsimp only [powConvPer]
    rw [powConvPer_smul_left hρ c F Z n, wienerPerConv_smul_left]

/-- Exponential composition `F ★ exp(I * w * Z)` in `WienerPer N ρ (JetC i lo hi)`. -/
def expCompPer (hρ : 0 ≤ ρ) (w : ℝ) (F Z : WienerPer N ρ (JetC i lo hi)) :
    WienerPer N ρ (JetC i lo hi) :=
  ∑' n : ℕ, ((I * (w : ℂ)) ^ n / (n.factorial : ℂ)) • powConvPer hρ F Z n

lemma expCompPer_summable (hρ : 0 ≤ ρ) (w : ℝ) (F Z : WienerPer N ρ (JetC i lo hi)) :
    Summable (fun n : ℕ => ‖((I * (w : ℂ)) ^ n / (n.factorial : ℂ)) • powConvPer hρ F Z n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((Real.summable_pow_div_factorial (|w| * ‖Z‖)).mul_left ‖F‖)
  rw [norm_smul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_natCast]
  calc |w| ^ n / (n.factorial : ℝ) * ‖powConvPer hρ F Z n‖
      ≤ |w| ^ n / (n.factorial : ℝ) * (‖F‖ * ‖Z‖ ^ n) :=
        mul_le_mul_of_nonneg_left (powConvPer_norm_le hρ F Z n) (by positivity)
    _ = ‖F‖ * ((|w| * ‖Z‖) ^ n / (n.factorial : ℝ)) := by rw [mul_pow]; ring

theorem expCompPer_norm_le (hρ : 0 ≤ ρ) (w : ℝ) (F Z : WienerPer N ρ (JetC i lo hi)) :
    ‖expCompPer hρ w F Z‖ ≤ ‖F‖ * exp (|w| * ‖Z‖) := by
  calc ‖expCompPer hρ w F Z‖
      ≤ ∑' n : ℕ, ‖((I * (w : ℂ)) ^ n / (n.factorial : ℂ)) • powConvPer hρ F Z n‖ :=
        norm_tsum_le_tsum_norm (expCompPer_summable hρ w F Z)
    _ ≤ ∑' n : ℕ, ‖F‖ * ((|w| * ‖Z‖) ^ n / (n.factorial : ℝ)) := by
        refine (expCompPer_summable hρ w F Z).tsum_le_tsum (fun n => ?_)
          ((Real.summable_pow_div_factorial _).mul_left ‖F‖)
        rw [norm_smul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_natCast]
        calc |w| ^ n / (n.factorial : ℝ) * ‖powConvPer hρ F Z n‖
            ≤ |w| ^ n / (n.factorial : ℝ) * (‖F‖ * ‖Z‖ ^ n) :=
              mul_le_mul_of_nonneg_left (powConvPer_norm_le hρ F Z n) (by positivity)
          _ = ‖F‖ * ((|w| * ‖Z‖) ^ n / (n.factorial : ℝ)) := by rw [mul_pow]; ring
    _ = ‖F‖ * exp (|w| * ‖Z‖) := by
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

theorem expCompPer_lip (hρ : 0 ≤ ρ) (w : ℝ) (F Z₁ Z₂ : WienerPer N ρ (JetC i lo hi))
    {R : ℝ} (hZ₁ : ‖Z₁‖ ≤ R) (hZ₂ : ‖Z₂‖ ≤ R) :
    ‖expCompPer hρ w F Z₁ - expCompPer hρ w F Z₂‖ ≤
      ‖F‖ * |w| * exp (|w| * R) * ‖Z₁ - Z₂‖ := by
  have h1 := (expCompPer_summable hρ w F Z₁).of_norm
  have h2 := (expCompPer_summable hρ w F Z₂).of_norm
  rw [expCompPer, expCompPer, ← h1.tsum_sub h2]
  have hdom_sum : Summable (fun n : ℕ =>
      ‖F‖ * |w| * ‖Z₁ - Z₂‖ * (if n = 0 then 0 else (|w| * R) ^ (n - 1) / ((n - 1).factorial : ℝ))) := by
    have hs : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (|w| * R) ^ (n - 1) / ((n - 1).factorial : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      simpa using Real.summable_pow_div_factorial (|w| * R)
    exact hs.mul_left _
  have hterm : ∀ n : ℕ,
      ‖((I * (w : ℂ)) ^ n / (n.factorial : ℂ)) • powConvPer hρ F Z₁ n -
        ((I * (w : ℂ)) ^ n / (n.factorial : ℂ)) • powConvPer hρ F Z₂ n‖ ≤
      ‖F‖ * |w| * ‖Z₁ - Z₂‖ * (if n = 0 then 0 else (|w| * R) ^ (n - 1) / ((n - 1).factorial : ℝ)) := by
    intro n
    rw [← smul_sub, norm_smul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    cases n with
    | zero => simp [powConvPer]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        simp [Nat.factorial_succ]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      calc |w| ^ (m + 1) / ((m + 1).factorial : ℝ) * ‖powConvPer hρ F Z₁ (m + 1) - powConvPer hρ F Z₂ (m + 1)‖
          ≤ |w| ^ (m + 1) / ((m + 1).factorial : ℝ) *
              (((m + 1 : ℕ) : ℝ) * ‖F‖ * R ^ m * ‖Z₁ - Z₂‖) := by
            have hle := powConvPer_sub_norm_le hρ F Z₁ Z₂ hZ₁ hZ₂ (m + 1)
            simpa only [Nat.add_sub_cancel] using mul_le_mul_of_nonneg_left hle (by positivity)
        _ = ‖F‖ * |w| * ‖Z₁ - Z₂‖ * ((|w| * R) ^ m / (m.factorial : ℝ)) := by
            rw [hfac, pow_succ, mul_pow]
            field_simp [hm1]
  have hnorm_sum : Summable (fun n : ℕ =>
      ‖((I * (w : ℂ)) ^ n / (n.factorial : ℂ)) • powConvPer hρ F Z₁ n -
        ((I * (w : ℂ)) ^ n / (n.factorial : ℂ)) • powConvPer hρ F Z₂ n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hdom_sum
  calc ‖∑' n : ℕ, (((I * (w : ℂ)) ^ n / (n.factorial : ℂ)) • powConvPer hρ F Z₁ n -
          ((I * (w : ℂ)) ^ n / (n.factorial : ℂ)) • powConvPer hρ F Z₂ n)‖
      ≤ ∑' n : ℕ, ‖((I * (w : ℂ)) ^ n / (n.factorial : ℂ)) • powConvPer hρ F Z₁ n -
          ((I * (w : ℂ)) ^ n / (n.factorial : ℂ)) • powConvPer hρ F Z₂ n‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, ‖F‖ * |w| * ‖Z₁ - Z₂‖ *
          (if n = 0 then 0 else (|w| * R) ^ (n - 1) / ((n - 1).factorial : ℝ)) :=
        hnorm_sum.tsum_le_tsum hterm hdom_sum
    _ = ‖F‖ * |w| * ‖Z₁ - Z₂‖ *
          ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (|w| * R) ^ (n - 1) / ((n - 1).factorial : ℝ)) :=
        tsum_mul_left
    _ = ‖F‖ * |w| * exp (|w| * R) * ‖Z₁ - Z₂‖ := by
        have hshift : (∑' n : ℕ, (if n = 0 then (0 : ℝ) else (|w| * R) ^ (n - 1) / ((n - 1).factorial : ℝ))) =
            ∑' m : ℕ, (|w| * R) ^ m / (m.factorial : ℝ) := by
          have hs : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (|w| * R) ^ (n - 1) / ((n - 1).factorial : ℝ)) := by
            rw [← summable_nat_add_iff 1]; simpa using Real.summable_pow_div_factorial (|w| * R)
          rw [hs.tsum_eq_zero_add]
          simp only [↓reduceIte, zero_add, Nat.succ_ne_zero, Nat.add_sub_cancel]
        rw [hshift, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]; ring

lemma expCompPer_sub_left (hρ : 0 ≤ ρ) (w : ℝ) (F₁ F₂ Z : WienerPer N ρ (JetC i lo hi)) :
    expCompPer hρ w (F₁ - F₂) Z = expCompPer hρ w F₁ Z - expCompPer hρ w F₂ Z := by
  have h1 := (expCompPer_summable hρ w F₁ Z).of_norm
  have h2 := (expCompPer_summable hρ w F₂ Z).of_norm
  rw [expCompPer, expCompPer, expCompPer, ← h1.tsum_sub h2]
  refine tsum_congr fun n => ?_
  rw [sub_eq_add_neg, powConvPer_add_left, ← neg_one_smul ℂ F₂, powConvPer_smul_left,
    neg_one_smul, ← sub_eq_add_neg, smul_sub]

/-- Continuous linear evaluation `WienerPer N ρ (JetC i lo hi) →L[ℂ] ℂ` at `(x, y)` (order `0`). -/
def wienerPerPtCLM (hρ : 0 ≤ ρ) (x : ℝ) (y : Eset lo hi) :
    WienerPer N ρ (JetC i lo hi) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun a => (wienerPerEval a x).val 0 y
       map_add' := fun a b => by
         have ha_s : ∀ u : WienerPer N ρ (JetC i lo hi),
             Summable (fun k : ℤ => Complex.exp (↑(x * (k : ℝ) / N) * I) • u k) := fun u =>
           (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
             rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
             exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _))))
             (integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp u)))).of_norm
         have h1 : wienerPerEval (a + b) x = wienerPerEval a x + wienerPerEval b x := by
           unfold wienerPerEval
           rw [← (ha_s a).tsum_add (ha_s b)]
           refine tsum_congr fun k => by
             rw [(ae_perWeight_iff _).1 (Lp.coeFn_add a b) k, Pi.add_apply, smul_add]
         rw [h1]; rfl
       map_smul' := fun c a => by
         have ha_s : Summable (fun k : ℤ => Complex.exp (↑(x * (k : ℝ) / N) * I) • a k) :=
           (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
             rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
             exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _))))
             (integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a)))).of_norm
         have h1 : wienerPerEval (c • a) x = c • wienerPerEval a x := by
           unfold wienerPerEval
           have hsc := (c • ContinuousLinearMap.id ℂ (JetC i lo hi)).map_tsum ha_s
           change ∑' k : ℤ, Complex.exp (↑(x * (k : ℝ) / N) * I) • (c • a) k = _
           rw [show c • ∑' k : ℤ, Complex.exp (↑(x * (k : ℝ) / N) * I) • a k =
               ∑' k : ℤ, c • (Complex.exp (↑(x * (k : ℝ) / N) * I) • a k) from hsc]
           refine tsum_congr fun k => by
             rw [(ae_perWeight_iff _).1 (Lp.coeFn_smul c a) k, Pi.smul_apply, smul_comm]
         rw [h1]; rfl } : WienerPer N ρ (JetC i lo hi) →ₗ[ℂ] ℂ)
    1 (fun a => by
      rw [one_mul]
      have h0 : ‖(wienerPerEval a x).val 0 y‖ ≤ ‖wienerPerEval a x‖ := by
        simpa using JetC.apply_norm_le (wienerPerEval a x) 0 y
      have ha_w := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a))
      have ha_n : Summable (fun k : ℤ => ‖Complex.exp (↑(x * (k : ℝ) / N) * I) • a k‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
          rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
          exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))) ha_w
      have hev : ‖wienerPerEval a x‖ ≤ ‖a‖ := by
        unfold wienerPerEval
        calc ‖∑' k : ℤ, Complex.exp (↑(x * (k : ℝ) / N) * I) • a k‖
            ≤ ∑' k : ℤ, ‖Complex.exp (↑(x * (k : ℝ) / N) * I) • a k‖ := norm_tsum_le_tsum_norm ha_n
          _ ≤ ∑' k : ℤ, exp (ρ * |(k : ℝ) / N|) * ‖a k‖ :=
              ha_n.tsum_le_tsum (fun k => by
                rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
                exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))) ha_w
          _ = ‖a‖ := by rw [wienerPer_norm_eq, perNorm]
      exact h0.trans hev)

theorem expCompPer_eval_zero (hρ : 0 ≤ ρ) (w : ℝ) (F Z : WienerPer N ρ (JetC i lo hi))
    (x : ℝ) (y : Eset lo hi) :
    (wienerPerEval (expCompPer hρ w F Z) x).val 0 y =
      (wienerPerEval F x).val 0 y * Complex.exp (I * (w : ℂ) * (wienerPerEval Z x).val 0 y) := by
  have hsum := (expCompPer_summable hρ w F Z).of_norm
  have hL := (wienerPerPtCLM hρ x y).map_tsum hsum
  change wienerPerPtCLM hρ x y (expCompPer hρ w F Z) = _
  rw [expCompPer, hL]
  have hterm : ∀ n : ℕ,
      wienerPerPtCLM hρ x y (((I * (w : ℂ)) ^ n / (n.factorial : ℂ)) • powConvPer hρ F Z n) =
      (wienerPerEval F x).val 0 y * ((I * (w : ℂ) * (wienerPerEval Z x).val 0 y) ^ n / (n.factorial : ℂ)) := by
    intro n
    rw [map_smul, smul_eq_mul]
    change ((I * (w : ℂ)) ^ n / (n.factorial : ℂ)) * (wienerPerEval (powConvPer hρ F Z n) x).val 0 y = _
    rw [powConvPer_eval_zero hρ F Z x y n, mul_pow]
    ring
  simp_rw [hterm, tsum_mul_left]
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]

end PerConv

/-! ### 3. Real & Odd/Even symmetry subspaces on `WienerLine` and `WienerPer` -/

section Symmetry

variable {i N : ℕ} {lo hi ρ : ℝ}

/-- Reality condition on `WienerLine`: `f(-ξ) = conjJet (f ξ)` a.e., ensuring real-valued physical evaluation. -/
def IsRealLine (f : WienerLine ρ (JetC i lo hi)) : Prop :=
  ∀ᵐ ξ ∂volume, f (-ξ) = JetC.conjJet (f ξ)

/-- Oddness condition on `WienerLine`: `f(-ξ) = -negJet (f ξ)` a.e., ensuring `Z(-x, -y) = -Z(x, y)`. -/
def IsOddLine (f : WienerLine ρ (JetC i lo hi)) : Prop :=
  ∀ᵐ ξ ∂volume, f (-ξ) = -JetC.negJet (f ξ)

/-- Evenness condition on `WienerLine`: `f(-ξ) = negJet (f ξ)` a.e., ensuring `Z(-x, -y) = Z(x, y)`. -/
def IsEvenLine (f : WienerLine ρ (JetC i lo hi)) : Prop :=
  ∀ᵐ ξ ∂volume, f (-ξ) = JetC.negJet (f ξ)

/-- Reality condition on `WienerPer`: `a(-k) = conjJet (a k)`. -/
def IsRealPer (a : WienerPer N ρ (JetC i lo hi)) : Prop :=
  ∀ k : ℤ, a (-k) = JetC.conjJet (a k)

/-- Oddness condition on `WienerPer`: `a(-k) = -negJet (a k)`. -/
def IsOddPer (a : WienerPer N ρ (JetC i lo hi)) : Prop :=
  ∀ k : ℤ, a (-k) = -JetC.negJet (a k)

/-- Evenness condition on `WienerPer`: `a(-k) = negJet (a k)`. -/
def IsEvenPer (a : WienerPer N ρ (JetC i lo hi)) : Prop :=
  ∀ k : ℤ, a (-k) = JetC.negJet (a k)

lemma isRealLine_zero : IsRealLine (0 : WienerLine ρ (JetC i lo hi)) := by
  have h0 := (ae_lineWeight_iff _).1 (Lp.coeFn_zero (JetC i lo hi) 1 (lineWeightMeasure ρ))
  have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h0
  filter_upwards [h0, hneg] with ξ hξ hξn
  rw [hξ, hξn]; ext k y; simp [JetC.conjJet]

lemma isOddLine_zero : IsOddLine (0 : WienerLine ρ (JetC i lo hi)) := by
  have h0 := (ae_lineWeight_iff _).1 (Lp.coeFn_zero (JetC i lo hi) 1 (lineWeightMeasure ρ))
  have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h0
  filter_upwards [h0, hneg] with ξ hξ hξn
  rw [hξ, hξn]; ext k y; simp [JetC.negJet]

lemma isRealLine_eval_im_zero (hρ : 0 ≤ ρ) {f : WienerLine ρ (JetC i lo hi)} (hf : IsRealLine f)
    (x : ℝ) (y : Eset lo hi) :
    ((wienerLineEval f x).val 0 y).im = 0 := by
  have hconj : starRingEnd ℂ ((wienerLineEval f x).val 0 y) = (wienerLineEval f x).val 0 y := by
    have hint : Integrable (fun ξ : ℝ => Complex.exp (↑(2 * π * x * ξ) * I) • f ξ) volume := by
      obtain ⟨hm, hi'⟩ := wienerLine_integrable_weight f
      refine hi'.mono' ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable.smul hm)
        (ae_of_all _ fun ξ => ?_)
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))
    have hev : (wienerLineEval f x).val 0 y =
        ∫ ξ : ℝ, Complex.exp (↑(2 * π * x * ξ) * I) * (f ξ).val 0 y := by
      unfold wienerLineEval
      exact ((JetC.evalCLM 0 y).restrictScalars ℝ).integral_comp_comm hint |>.symm
    have hint_c : Integrable (fun ξ : ℝ => Complex.exp (↑(2 * π * x * ξ) * I) * (f ξ).val 0 y) volume := by
      have h1 := ((JetC.evalCLM 0 y).restrictScalars ℝ).integrable_comp hint
      exact h1.congr (ae_of_all _ fun ξ => rfl)
    have hconj_int := (Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm hint_c
    have hneg_mp : MeasurePreserving (MeasurableEquiv.neg ℝ) (volume : Measure ℝ) volume :=
      Measure.measurePreserving_neg volume
    rw [hev]
    change (Complex.conjCLE : ℂ →L[ℝ] ℂ) (∫ ξ : ℝ, Complex.exp (↑(2 * π * x * ξ) * I) * (f ξ).val 0 y) = _
    rw [← hconj_int, ← hneg_mp.integral_comp'
      (fun ξ => Complex.exp (↑(2 * π * x * ξ) * I) * (f ξ).val 0 y)]
    refine integral_congr_ae ?_
    filter_upwards [hf] with ξ hξ
    change starRingEnd ℂ (Complex.exp (↑(2 * π * x * ξ) * I) * (f ξ).val 0 y) =
      Complex.exp (↑(2 * π * x * -ξ) * I) * (f (-ξ)).val 0 y
    rw [hξ]
    change starRingEnd ℂ (Complex.exp (↑(2 * π * x * ξ) * I) * (f ξ).val 0 y) =
      Complex.exp (↑(2 * π * x * -ξ) * I) * starRingEnd ℂ ((f ξ).val 0 y)
    rw [map_mul, ← Complex.exp_conj]
    congr 1; simp [Complex.conj_I, map_ofNat]
  exact Complex.conj_eq_iff_im.1 hconj

lemma isOddLine_eval_odd (hρ : 0 ≤ ρ) {f : WienerLine ρ (JetC i lo hi)} (hf : IsOddLine f)
    (x : ℝ) (y : Eset lo hi) :
    (wienerLineEval f (-x)).val 0 ⟨-y.1, neg_mem_Eset y.2⟩ = -((wienerLineEval f x).val 0 y) := by
  have hint : ∀ t : ℝ, Integrable (fun ξ : ℝ => Complex.exp (↑(2 * π * t * ξ) * I) • f ξ) volume := fun t => by
    obtain ⟨hm, hi'⟩ := wienerLine_integrable_weight f
    refine hi'.mono' ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable.smul hm)
      (ae_of_all _ fun ξ => ?_)
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))
  have hev1 : (wienerLineEval f (-x)).val 0 ⟨-y.1, neg_mem_Eset y.2⟩ =
      ∫ ξ : ℝ, Complex.exp (↑(2 * π * (-x) * ξ) * I) * (f ξ).val 0 ⟨-y.1, neg_mem_Eset y.2⟩ := by
    unfold wienerLineEval
    exact ((JetC.evalCLM 0 ⟨-y.1, neg_mem_Eset y.2⟩).restrictScalars ℝ).integral_comp_comm (hint (-x)) |>.symm
  have hev2 : (wienerLineEval f x).val 0 y =
      ∫ ξ : ℝ, Complex.exp (↑(2 * π * x * ξ) * I) * (f ξ).val 0 y := by
    unfold wienerLineEval
    exact ((JetC.evalCLM 0 y).restrictScalars ℝ).integral_comp_comm (hint x) |>.symm
  have hneg_mp : MeasurePreserving (MeasurableEquiv.neg ℝ) (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg volume
  rw [hev1, hev2, ← integral_neg,
    ← hneg_mp.integral_comp'
      (fun ξ => Complex.exp (↑(2 * π * (-x) * ξ) * I) * (f ξ).val 0 ⟨-y.1, neg_mem_Eset y.2⟩)]
  refine integral_congr_ae ?_
  filter_upwards [hf] with ξ hξ
  change Complex.exp (↑(2 * π * -x * -ξ) * I) * (f (-ξ)).val 0 ⟨-y.1, neg_mem_Eset y.2⟩ = _
  rw [hξ]
  simp only [JetC.neg_val, JetC.negJet, FunLike.coe_neg, Pi.neg_apply, ContinuousMap.coe_mk,
    Fin.val_zero, pow_zero, one_mul, neg_neg]
  have hph : (2 * π * -x * -ξ : ℝ) = 2 * π * x * ξ := by ring
  rw [hph]; ring

lemma isRealPer_zero : IsRealPer (0 : WienerPer N ρ (JetC i lo hi)) := fun k => by
  have h0 := (ae_perWeight_iff _).1 (Lp.coeFn_zero (JetC i lo hi) 1 (perWeightMeasure N ρ))
  rw [h0 (-k), h0 k]; ext j y; simp [JetC.conjJet]

lemma isOddPer_zero : IsOddPer (0 : WienerPer N ρ (JetC i lo hi)) := fun k => by
  have h0 := (ae_perWeight_iff _).1 (Lp.coeFn_zero (JetC i lo hi) 1 (perWeightMeasure N ρ))
  rw [h0 (-k), h0 k]; ext j y; simp [JetC.negJet]

lemma isRealPer_add {a b : WienerPer N ρ (JetC i lo hi)} (ha : IsRealPer a) (hb : IsRealPer b) :
    IsRealPer (a + b) := fun k => by
  have h := (ae_perWeight_iff _).1 (Lp.coeFn_add a b)
  rw [h (-k), h k, Pi.add_apply, Pi.add_apply, ha k, hb k, JetC.conjJet_add]

lemma isOddPer_add {a b : WienerPer N ρ (JetC i lo hi)} (ha : IsOddPer a) (hb : IsOddPer b) :
    IsOddPer (a + b) := fun k => by
  have h := (ae_perWeight_iff _).1 (Lp.coeFn_add a b)
  rw [h (-k), h k, Pi.add_apply, Pi.add_apply, ha k, hb k, JetC.negJet_add]; abel

lemma isRealPer_rsmul (c : ℝ) {a : WienerPer N ρ (JetC i lo hi)} (ha : IsRealPer a) :
    IsRealPer (c • a) := fun k => by
  have h := (ae_perWeight_iff _).1 (Lp.coeFn_smul c a)
  rw [h (-k), h k, Pi.smul_apply, Pi.smul_apply, ha k]
  ext j y; simp [JetC.conjJet, Complex.real_smul]

lemma isOddPer_rsmul (c : ℝ) {a : WienerPer N ρ (JetC i lo hi)} (ha : IsOddPer a) :
    IsOddPer (c • a) := fun k => by
  have h := (ae_perWeight_iff _).1 (Lp.coeFn_smul c a)
  rw [h (-k), h k, Pi.smul_apply, Pi.smul_apply, ha k]
  ext j y; simp [JetC.negJet, Complex.real_smul]; ring

lemma isClosed_realOddPer :
    IsClosed {a : WienerPer N ρ (JetC i lo hi) | IsRealPer a ∧ IsOddPer a} := by
  have hpt : ∀ k : ℤ, Continuous (fun a : WienerPer N ρ (JetC i lo hi) => a k) := by
    intro k
    rw [continuous_iff_continuousAt]
    intro a
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hexp : 0 < exp (ρ * |(k : ℝ) / N|) := exp_pos _
    refine ⟨ε * exp (ρ * |(k : ℝ) / N|), by positivity, fun b hb => ?_⟩
    rw [dist_eq_norm] at hb ⊢
    have hle : exp (ρ * |(k : ℝ) / N|) * ‖(b - a : WienerPer N ρ (JetC i lo hi)) k‖ ≤ ‖b - a‖ := by
      rw [wienerPer_norm_eq, perNorm]
      have hs := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp (b - a)))
      exact hs.le_tsum k (fun j _ => by positivity)
    have hsub := (ae_perWeight_iff _).1 (Lp.coeFn_sub b a) k
    rw [hsub, Pi.sub_apply] at hle
    nlinarith
  have hconj_cont : Continuous (JetC.conjJet (i := i) (lo := lo) (hi := hi)) := by
    rw [continuous_iff_continuousAt]
    intro f; rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε, hε, fun g hg => ?_⟩
    rw [dist_eq_norm] at hg ⊢
    have heq : JetC.conjJet g - JetC.conjJet f = JetC.conjJet (g - f) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, JetC.conjJet_add, JetC.conjJet_neg]
    rwa [heq, JetC.conjJet_norm]
  have hreal : IsClosed {a : WienerPer N ρ (JetC i lo hi) | IsRealPer a} := by
    have : {a : WienerPer N ρ (JetC i lo hi) | IsRealPer a} =
        ⋂ k : ℤ, {a | a (-k) = JetC.conjJet (a k)} := by ext a; simp [IsRealPer]
    rw [this]
    exact isClosed_iInter fun k => isClosed_eq (hpt (-k)) (hconj_cont.comp (hpt k))
  have hodd : IsClosed {a : WienerPer N ρ (JetC i lo hi) | IsOddPer a} := by
    have : {a : WienerPer N ρ (JetC i lo hi) | IsOddPer a} =
        ⋂ k : ℤ, {a | a (-k) = -JetC.negJet (a k)} := by ext a; simp [IsOddPer]
    rw [this]
    exact isClosed_iInter fun k =>
      isClosed_eq (hpt (-k)) ((JetC.negJetCLM.continuous.comp (hpt k)).neg)
  exact hreal.inter hodd

lemma isRealPer_eval_im_zero (hρ : 0 ≤ ρ) {a : WienerPer N ρ (JetC i lo hi)} (ha : IsRealPer a)
    (x : ℝ) (y : Eset lo hi) :
    ((wienerPerEval a x).val 0 y).im = 0 := by
  have hsum : Summable (fun k : ℤ => Complex.exp (↑(x * (k : ℝ) / N) * I) • a k) :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _))))
      (integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a)))).of_norm
  have hconj : starRingEnd ℂ ((wienerPerEval a x).val 0 y) = (wienerPerEval a x).val 0 y := by
    have hev : (wienerPerEval a x).val 0 y =
        ∑' k : ℤ, Complex.exp (↑(x * (k : ℝ) / N) * I) * (a k).val 0 y :=
      (JetC.evalCLM 0 y).map_tsum hsum
    rw [hev, Complex.conj_tsum, ← (Equiv.neg ℤ).tsum_eq
      (fun k => Complex.exp (↑(x * (k : ℝ) / N) * I) * (a k).val 0 y)]
    refine tsum_congr fun k => ?_
    change starRingEnd ℂ (Complex.exp (↑(x * (k : ℝ) / N) * I) * (a k).val 0 y) =
      Complex.exp (↑(x * ((-k : ℤ) : ℝ) / N) * I) * (a (-k)).val 0 y
    rw [ha k, map_mul, ← Complex.exp_conj]
    congr 1
    · simp [Complex.conj_I]; ring
  exact Complex.conj_eq_iff_im.1 hconj

lemma isOddPer_eval_odd (hρ : 0 ≤ ρ) {a : WienerPer N ρ (JetC i lo hi)} (ha : IsOddPer a)
    (x : ℝ) (y : Eset lo hi) :
    (wienerPerEval a (-x)).val 0 ⟨-y.1, neg_mem_Eset y.2⟩ = -((wienerPerEval a x).val 0 y) := by
  have hsum : ∀ t : ℝ, Summable (fun k : ℤ => Complex.exp (↑(t * (k : ℝ) / N) * I) • a k) := fun t =>
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _))))
      (integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a)))).of_norm
  have hev1 : (wienerPerEval a (-x)).val 0 ⟨-y.1, neg_mem_Eset y.2⟩ =
      ∑' k : ℤ, Complex.exp (↑((-x) * (k : ℝ) / N) * I) * (a k).val 0 ⟨-y.1, neg_mem_Eset y.2⟩ :=
    (JetC.evalCLM 0 ⟨-y.1, neg_mem_Eset y.2⟩).map_tsum (hsum (-x))
  have hev2 : (wienerPerEval a x).val 0 y =
      ∑' k : ℤ, Complex.exp (↑(x * (k : ℝ) / N) * I) * (a k).val 0 y :=
    (JetC.evalCLM 0 y).map_tsum (hsum x)
  rw [hev1, hev2, ← tsum_neg, ← (Equiv.neg ℤ).tsum_eq
    (fun k => Complex.exp (↑((-x) * (k : ℝ) / N) * I) * (a k).val 0 ⟨-y.1, neg_mem_Eset y.2⟩)]
  refine tsum_congr fun k => ?_
  change Complex.exp (↑((-x) * ((-k : ℤ) : ℝ) / N) * I) * (a (-k)).val 0 ⟨-y.1, neg_mem_Eset y.2⟩ = _
  rw [ha k]
  simp only [JetC.neg_val, JetC.negJet, FunLike.coe_neg, Pi.neg_apply, ContinuousMap.coe_mk,
    Fin.val_zero, pow_zero, one_mul, neg_neg, Int.cast_neg]
  have hph : ((-x) * -(k : ℝ) / N : ℝ) = x * (k : ℝ) / N := by ring
  rw [hph]; ring

/-- Generic subsequence a.e.-convergence extraction from norm convergence in `WienerLine ρ F`. -/
private lemma wienerLine_exists_subseq_tendsto_ae {F : Type*} [NormedAddCommGroup F] {ρ : ℝ}
    {u : ℕ → WienerLine ρ F} {f : WienerLine ρ F} (htend : Tendsto u atTop (𝓝 f)) :
    ∃ ns : ℕ → ℕ,
      ∀ᵐ ξ ∂volume, Tendsto (fun n => (u (ns n) : ℝ → F) ξ) atTop (𝓝 (f ξ)) := by
  have h0 : Tendsto (fun n => ‖u n - f‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 htend
  have h1 : Tendsto (fun n => ENNReal.ofReal ‖u n - f‖) atTop (𝓝 0) := by
    have hcomp := (ENNReal.continuous_ofReal.continuousAt.tendsto).comp h0
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using hcomp
  have hsn : Tendsto (fun n => eLpNorm (fun ξ => (u n : ℝ → F) ξ - f ξ) 1 (lineWeightMeasure ρ))
      atTop (𝓝 0) := by
    refine h1.congr fun n => ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (Lp.coeFn_sub (u n) f)
  have hmeas_tend : TendstoInMeasure (lineWeightMeasure ρ) (fun n => (u n : ℝ → F)) atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hsn
  obtain ⟨ns, _, hae⟩ := hmeas_tend.exists_seq_tendsto_ae'
  exact ⟨ns, (ae_lineWeight_iff _).1 hae⟩

private lemma isClosed_neg_eq_map {F : Type*} [NormedAddCommGroup F] {ρ : ℝ}
    (T : F → F) (hT : Continuous T) :
    IsClosed {f : WienerLine ρ F | ∀ᵐ ξ ∂volume, f (-ξ) = T (f ξ)} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu htend
  obtain ⟨ns, hae_vol⟩ := wienerLine_exists_subseq_tendsto_ae htend
  have hae_neg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hae_vol
  have hae_eq : ∀ᵐ ξ ∂volume, ∀ n, (u (ns n) : ℝ → F) (-ξ) = T (u (ns n) ξ) :=
    ae_all_iff.2 fun n => hu (ns n)
  filter_upwards [hae_vol, hae_neg, hae_eq] with ξ h1 h2 h3
  exact tendsto_nhds_unique (h2.congr h3) (hT.continuousAt.tendsto.comp h1)

/-- Closedness of `IsRealLine ∩ IsOddLine` in `WienerLine ρ (JetC i lo hi)` via sequential limits. -/
lemma isClosed_realOddLine :
    IsClosed {f : WienerLine ρ (JetC i lo hi) | IsRealLine f ∧ IsOddLine f} := by
  have hconj_cont : Continuous (JetC.conjJet (i := i) (lo := lo) (hi := hi)) := by
    rw [continuous_iff_continuousAt]; intro g; rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε, hε, fun g' hg' => ?_⟩
    rw [dist_eq_norm] at hg' ⊢
    have heq : JetC.conjJet g' - JetC.conjJet g = JetC.conjJet (g' - g) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, JetC.conjJet_add, JetC.conjJet_neg]
    rwa [heq, JetC.conjJet_norm]
  exact (isClosed_neg_eq_map _ hconj_cont).inter
    (isClosed_neg_eq_map _ JetC.negJetCLM.continuous.neg)

end Symmetry

/-! ### 4. Band-limited support, horizontal derivatives, and `C^m(ℝ × E)` embeddings -/

section BandDeriv

variable {i N : ℕ} {lo hi ρ : ℝ}

/-- Band-limited frequency support on `WienerLine`: `f ξ = 0` for `|ξ| > Λ` a.e. -/
def HasFreqSupportLine {F : Type*} [NormedAddCommGroup F] (Λ : ℝ) (f : WienerLine ρ F) : Prop :=
  ∀ᵐ ξ ∂volume, Λ < |ξ| → f ξ = 0

/-- Band-limited frequency support on `WienerPer`: `a k = 0` for `|k / N| > Λ`. -/
def HasFreqSupportPer {F : Type*} [NormedAddCommGroup F] (N : ℕ) (Λ : ℝ)
    (a : WienerPer N ρ F) : Prop :=
  ∀ k : ℤ, Λ < |(k : ℝ) / N| → a k = 0

/-- Truncated horizontal derivative on `WienerLine`: `(D_Λ f)(ξ) = 1_{|ξ| ≤ Λ} (2π i ξ) • f ξ`. -/
def wienerLineDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Λ : ℝ) (f : WienerLine ρ F) : WienerLine ρ F :=
  wienerLineOf (fun ξ => if |ξ| ≤ Λ then (↑(2 * π * ξ) * I) • f ξ else 0)
    (by
      obtain ⟨hm, _⟩ := wienerLine_integrable_weight f
      have hset : MeasurableSet {ξ : ℝ | |ξ| ≤ Λ} := isClosed_le continuous_abs continuous_const |>.measurableSet
      have h1 : AEStronglyMeasurable (fun ξ : ℝ => (↑(2 * π * ξ) * I) • f ξ) volume :=
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const).aestronglyMeasurable.smul hm
      exact h1.restrict.piecewise hset.nullMeasurableSet aestronglyMeasurable_const)
    (by
      obtain ⟨hm, hi'⟩ := wienerLine_integrable_weight f
      have hset : MeasurableSet {ξ : ℝ | |ξ| ≤ Λ} := isClosed_le continuous_abs continuous_const |>.measurableSet
      have h1 : AEStronglyMeasurable (fun ξ : ℝ => (↑(2 * π * ξ) * I) • f ξ) volume :=
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const).aestronglyMeasurable.smul hm
      have hm' : AEStronglyMeasurable
          (fun ξ : ℝ => exp (ρ * |ξ|) * ‖if |ξ| ≤ Λ then (↑(2 * π * ξ) * I) • f ξ else 0‖) volume :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable.mul
          (h1.restrict.piecewise hset.nullMeasurableSet aestronglyMeasurable_const).norm
      refine (hi'.const_mul (2 * π * max Λ 0)).mono' hm' (ae_of_all _ fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      split_ifs with hle
      · rw [norm_smul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
          abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        have hξ : |ξ| ≤ max Λ 0 := hle.trans (le_max_left _ _)
        calc exp (ρ * |ξ|) * (2 * π * |ξ| * ‖f ξ‖)
            ≤ exp (ρ * |ξ|) * (2 * π * max Λ 0 * ‖f ξ‖) := by gcongr
          _ = 2 * π * max Λ 0 * (exp (ρ * |ξ|) * ‖f ξ‖) := by ring
      · rw [norm_zero, mul_zero]; positivity)

lemma wienerLineDeriv_ae_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Λ : ℝ) (f : WienerLine ρ F) :
    ∀ᵐ ξ ∂volume, (wienerLineDeriv Λ f : ℝ → F) ξ =
      if |ξ| ≤ Λ then (↑(2 * π * ξ) * I) • f ξ else 0 :=
  wienerLineOf_coeFn_ae _ _

lemma wienerLineDeriv_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (f : WienerLine ρ F) :
    ‖wienerLineDeriv Λ f‖ ≤ (2 * π * Λ) * ‖f‖ := by
  dsimp only [wienerLineDeriv]
  rw [wienerLineOf_norm_eq, wienerLine_norm_eq, ← integral_const_mul]
  refine integral_mono ?_ ((wienerLine_integrable_weight f).2.const_mul _) fun ξ => ?_
  · exact (wienerLine_integrable_weight (wienerLineDeriv Λ f)).2.congr
      (by filter_upwards [wienerLineDeriv_ae_eq Λ f] with ξ hξ; rw [hξ])
  · split_ifs with hle
    · rw [norm_smul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      calc exp (ρ * |ξ|) * (2 * π * |ξ| * ‖f ξ‖)
          ≤ exp (ρ * |ξ|) * (2 * π * Λ * ‖f ξ‖) := by gcongr
        _ = 2 * π * Λ * (exp (ρ * |ξ|) * ‖f ξ‖) := by ring
    · rw [norm_zero, mul_zero]; positivity

/-- On band-limited `f` (`|ξ| ≤ Λ` a.e.), `wienerLineEval f` is `C^∞` (even at `ρ = 0`!) with
exact derivative bounds `‖iteratedDeriv k (wienerLineEval f) x‖ ≤ (2π Λ)^k ‖f‖` and
`deriv (wienerLineEval f) x = wienerLineEval (wienerLineDeriv Λ f) x`. -/
theorem wienerLineEval_bandLimited_contDiff_and_deriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    (hρ : 0 ≤ ρ) {Λ : ℝ} (hΛ : 0 ≤ Λ) (f : WienerLine ρ F) (hsupp : HasFreqSupportLine Λ f) :
    ContDiff ℝ (⊤ : ℕ∞) (wienerLineEval f) ∧
    (∀ (k : ℕ) (x : ℝ), ‖iteratedDeriv k (wienerLineEval f) x‖ ≤ (2 * π * Λ) ^ k * ‖f‖) ∧
    ∀ x : ℝ, HasDerivAt (wienerLineEval f) (wienerLineEval (wienerLineDeriv Λ f) x) x := by
  obtain ⟨hm, hi'⟩ := wienerLine_integrable_weight f
  have hpoly : ∀ j : ℕ, Integrable (fun ξ : ℝ => (2 * π * ‖ξ‖) ^ j * ‖f ξ‖) volume ∧
      (∫ ξ : ℝ, (2 * π * ‖ξ‖) ^ j * ‖f ξ‖) ≤ (2 * π * Λ) ^ j * ‖f‖ := by
    intro j
    have hdom : ∀ᵐ ξ ∂volume, (2 * π * ‖ξ‖) ^ j * ‖f ξ‖ ≤ (2 * π * Λ) ^ j * (exp (ρ * |ξ|) * ‖f ξ‖) := by
      filter_upwards [hsupp] with ξ hξ
      by_cases hle : |ξ| ≤ Λ
      · rw [Real.norm_eq_abs]
        have h1 : 1 ≤ exp (ρ * |ξ|) := Real.one_le_exp (mul_nonneg hρ (abs_nonneg _))
        calc (2 * π * |ξ|) ^ j * ‖f ξ‖
            ≤ (2 * π * Λ) ^ j * ‖f ξ‖ := by gcongr
          _ ≤ (2 * π * Λ) ^ j * (exp (ρ * |ξ|) * ‖f ξ‖) := by
              exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) h1) (by positivity)
      · push Not at hle
        rw [hξ hle, norm_zero, mul_zero]; positivity
    have hmj : AEStronglyMeasurable (fun ξ : ℝ => (2 * π * ‖ξ‖) ^ j * ‖f ξ‖) volume :=
      ((continuous_const.mul continuous_norm).pow j).aestronglyMeasurable.mul hm.norm
    have hintj : Integrable (fun ξ : ℝ => (2 * π * ‖ξ‖) ^ j * ‖f ξ‖) volume :=
      (hi'.const_mul _).mono' hmj (by
        filter_upwards [hdom] with ξ hξ
        rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
    refine ⟨hintj, ?_⟩
    calc ∫ ξ : ℝ, (2 * π * ‖ξ‖) ^ j * ‖f ξ‖
        ≤ ∫ ξ : ℝ, (2 * π * Λ) ^ j * (exp (ρ * |ξ|) * ‖f ξ‖) :=
          integral_mono_ae hintj (hi'.const_mul _) hdom
      _ = (2 * π * Λ) ^ j * ‖f‖ := by rw [integral_const_mul, wienerLine_norm_eq]
  have heval_eq : wienerLineEval f =
      fun x : ℝ => ∫ ξ : ℝ, Complex.exp (↑(2 * π * inner ℝ x ξ) * I) • f ξ := by
    ext x; unfold wienerLineEval
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    have hinner : inner ℝ x ξ = x * ξ := by simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    dsimp only; rw [hinner, mul_assoc]
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (wienerLineEval f) := by
    rw [heval_eq]
    exact contDiff_infty.2 fun n => (fourierIntegral_contDiff_and_bound (V := ℝ) (F := F)
      (μ := volume) (g := fun ξ => f ξ) (n := n) hm (fun j _ => (hpoly j).1)).1
  refine ⟨hcd, fun k x => ?_, fun x => ?_⟩
  · rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, heval_eq]
    exact ((fourierIntegral_contDiff_and_bound (V := ℝ) (F := F) (μ := volume)
      (g := fun ξ => f ξ) (n := k) hm (fun j _ => (hpoly j).1)).2 k le_rfl x).2.trans (hpoly k).2
  · -- Direct differentiation under the integral sign for `HasDerivAt`:
    have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := F)
      (F := fun t ξ => Complex.exp (↑(2 * π * t * ξ) * I) • f ξ)
      (F' := fun t ξ => Complex.exp (↑(2 * π * t * ξ) * I) • ((↑(2 * π * ξ) * I) • f ξ))
      (bound := fun ξ => (2 * π * ‖ξ‖) ^ 1 * ‖f ξ‖) (x₀ := x) (s := univ) univ_mem
      (Eventually.of_forall fun t =>
        ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable.smul hm))
      ((hpoly 0).1.mono'
        (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable.smul hm))
        (ae_of_all _ fun ξ => by
          rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]; simp))
      (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable.smul
        (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const).aestronglyMeasurable.smul hm)))
      (ae_of_all _ fun ξ t _ => by
        rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_smul, norm_mul,
          Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, pow_one, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * π), Real.norm_eq_abs])
      (hpoly 1).1
      (ae_of_all _ fun ξ t _ => by
        have hph : HasDerivAt (fun s : ℝ => (↑(2 * π * s * ξ) : ℂ) * I) (↑(2 * π * ξ) * I) t := by
          have hlin : HasDerivAt (fun s : ℝ => 2 * π * s * ξ) (2 * π * ξ) t := by
            simpa using ((hasDerivAt_id t).const_mul (2 * π)).mul_const ξ
          exact (hlin.ofReal_comp).mul_const I
        have hexp := hph.cexp.smul_const (f ξ)
        convert hexp using 1
        rw [smul_smul])
    refine h1.2.congr_deriv ?_
    unfold wienerLineEval
    refine integral_congr_ae ?_
    filter_upwards [wienerLineDeriv_ae_eq Λ f, hsupp] with ξ hξ hs
    rw [hξ]
    by_cases hle : |ξ| ≤ Λ
    · simp [hle]
    · push Not at hle
      simp [hs hle]

/-- Truncated horizontal derivative on `WienerPer N ρ F`: `(D_Λ a)(k) = 1_{|k/N| ≤ Λ} (i k / N) • a k`. -/
def wienerPerDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (N : ℕ) (Λ : ℝ) (a : WienerPer N ρ F) : WienerPer N ρ F :=
  wienerPerOf (fun k : ℤ => if |(k : ℝ) / N| ≤ Λ then (↑((k : ℝ) / N) * I) • a k else 0)
    (by
      have ha := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a))
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (ha.mul_left (max Λ 0))
      split_ifs with hle
      · rw [norm_smul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
        have hk : |(k : ℝ) / N| ≤ max Λ 0 := hle.trans (le_max_left _ _)
        calc exp (ρ * |(k : ℝ) / N|) * (|(k : ℝ) / N| * ‖a k‖)
            ≤ exp (ρ * |(k : ℝ) / N|) * (max Λ 0 * ‖a k‖) := by gcongr
          _ = max Λ 0 * (exp (ρ * |(k : ℝ) / N|) * ‖a k‖) := by ring
      · rw [norm_zero, mul_zero]; positivity)

lemma wienerPerDeriv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (N : ℕ) (Λ : ℝ) (a : WienerPer N ρ F) (k : ℤ) :
    (wienerPerDeriv N Λ a : ℤ → F) k =
      if |(k : ℝ) / N| ≤ Λ then (↑((k : ℝ) / N) * I) • a k else 0 :=
  wienerPerOf_apply _ k

lemma wienerPerDeriv_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (a : WienerPer N ρ F) :
    ‖wienerPerDeriv N Λ a‖ ≤ Λ * ‖a‖ := by
  dsimp only [wienerPerDeriv]
  rw [wienerPerOf_norm_eq, wienerPer_norm_eq, perNorm, perNorm, ← tsum_mul_left]
  have ha := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a))
  have hlhs := (integrable_perWeight_iff.1 (memLp_one_iff_integrable.1
    (Lp.memLp (wienerPerDeriv N Λ a)))).congr fun k => by rw [wienerPerDeriv_apply N Λ a k]
  refine hlhs.tsum_le_tsum (fun k => ?_) (ha.mul_left Λ)
  split_ifs with hle
  · rw [norm_smul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    calc exp (ρ * |(k : ℝ) / N|) * (|(k : ℝ) / N| * ‖a k‖)
        ≤ exp (ρ * |(k : ℝ) / N|) * (Λ * ‖a k‖) := by gcongr
      _ = Λ * (exp (ρ * |(k : ℝ) / N|) * ‖a k‖) := by ring
  · rw [norm_zero, mul_zero]; positivity

lemma wienerPerEval_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    (hρ : 0 ≤ ρ) {Λ : ℝ} (hΛ : 0 ≤ Λ) (a : WienerPer N ρ F) (hsupp : HasFreqSupportPer N Λ a)
    (x : ℝ) :
    HasDerivAt (wienerPerEval a) (wienerPerEval (wienerPerDeriv N Λ a) x) x := by
  have ha := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a))
  have hbound : Summable (fun k : ℤ => Λ * (exp (ρ * |(k : ℝ) / N|) * ‖a k‖)) := ha.mul_left Λ
  have h1 := hasDerivAt_tsum_of_isPreconnected (α := ℤ) (𝕜 := ℝ) (F := F)
    (g := fun (k : ℤ) (t : ℝ) => Complex.exp (↑(t * (k : ℝ) / N) * I) • a k)
    (g' := fun (k : ℤ) (t : ℝ) => Complex.exp (↑(t * (k : ℝ) / N) * I) • ((↑((k : ℝ) / N) * I) • a k))
    (u := fun (k : ℤ) => Λ * (exp (ρ * |(k : ℝ) / N|) * ‖a k‖))
    (t := univ) (y₀ := (0 : ℝ)) (y := x)
    hbound isOpen_univ isPreconnected_univ
    (fun k t _ => by
      have hph : HasDerivAt (fun s : ℝ => (↑(s * (k : ℝ) / N) : ℂ) * I) (↑((k : ℝ) / N) * I) t := by
        have hlin : HasDerivAt (fun s : ℝ => s * ((k : ℝ) / N)) ((k : ℝ) / N) t := by
          simpa using (hasDerivAt_id t).mul_const ((k : ℝ) / N)
        exact ((hlin.congr_of_eventuallyEq (Eventually.of_forall fun s => by ring)).ofReal_comp).mul_const I
      have hexp := hph.cexp.smul_const (a k)
      convert hexp using 1
      rw [smul_smul])
    (fun k t _ => by
      by_cases hle : |(k : ℝ) / N| ≤ Λ
      · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_smul, norm_mul,
          Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
        have h1 : 1 ≤ exp (ρ * |(k : ℝ) / N|) := Real.one_le_exp (mul_nonneg hρ (abs_nonneg _))
        calc |(k : ℝ) / N| * ‖a k‖ ≤ Λ * ‖a k‖ := by gcongr
          _ ≤ Λ * (exp (ρ * |(k : ℝ) / N|) * ‖a k‖) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) h1) hΛ
      · push Not at hle
        rw [hsupp k hle, smul_zero, smul_zero, norm_zero]; positivity)
    (mem_univ 0)
    ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))) ha).of_norm)
    (mem_univ x)
  refine h1.congr_deriv ?_
  unfold wienerPerEval
  refine tsum_congr fun k => ?_
  rw [wienerPerDeriv_apply N Λ a k]
  by_cases hle : |(k : ℝ) / N| ≤ Λ
  · simp [hle]
  · push Not at hle
    simp [hsupp k hle]

/-- `C^m(ℝ × E)` embedding for a band-limited `f : WienerLine ρ (JetC i lo hi)` (`ρ ≥ 0`, `m ≤ i`). -/
theorem wienerLineEval_bandLimited_cm_bound {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (hρ : 0 ≤ ρ) {Λ : ℝ} (hΛ : 0 ≤ Λ) {i m : ℕ} (hmi : m ≤ i)
    (f : WienerLine ρ (JetC i lo hi)) (hsupp : HasFreqSupportLine Λ f) :
    ContDiffOn ℝ m (fun q : ℝ × ℝ => (jetFun ((wienerLineEval f q.1).val 0) q.2).re)
      ((univ : Set ℝ) ×ˢ Eset lo hi) ∧
    ∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ Eset lo hi,
      ‖iteratedFDerivWithin ℝ k (fun q : ℝ × ℝ => (jetFun ((wienerLineEval f q.1).val 0) q.2).re)
          ((univ : Set ℝ) ×ˢ Eset lo hi) q‖ ≤
        ((m + 1).factorial : ℝ) * ((m + 1 : ℕ) : ℝ) * (max (2 * π * Λ) 1) ^ m * ‖f‖ := by
  obtain ⟨hcd, hbd, _⟩ := wienerLineEval_bandLimited_contDiff_and_deriv hρ hΛ f hsupp
  obtain ⟨hcm_cd, hcm_bd⟩ := JetC.curve_contDiffOn_and_bound hlo hlt hmi (wienerLineEval f)
    (hcd.of_le (by simp))
  refine ⟨hcm_cd, fun k hk q hq => (hcm_bd k hk q hq).trans ?_⟩
  have h1 : 1 ≤ max (2 * π * Λ) 1 := le_max_right _ _
  have hsum : ∑ a ∈ Finset.range (k + 1), ‖iteratedDeriv a (wienerLineEval f) q.1‖ ≤
      ((m + 1 : ℕ) : ℝ) * (max (2 * π * Λ) 1) ^ m * ‖f‖ := by
    calc ∑ a ∈ Finset.range (k + 1), ‖iteratedDeriv a (wienerLineEval f) q.1‖
        ≤ ∑ _a ∈ Finset.range (k + 1), (max (2 * π * Λ) 1) ^ m * ‖f‖ := by
          refine Finset.sum_le_sum fun a ha => (hbd a q.1).trans ?_
          have ham : a ≤ m := (Nat.le_of_lt_succ (Finset.mem_range.1 ha)).trans hk
          have hpow : (2 * π * Λ) ^ a ≤ (max (2 * π * Λ) 1) ^ m :=
            (pow_le_pow_left₀ (by positivity) (le_max_left _ _) a).trans
              (pow_le_pow_right₀ h1 ham)
          exact mul_le_mul_of_nonneg_right hpow (norm_nonneg f)
      _ = ((k + 1 : ℕ) : ℝ) * ((max (2 * π * Λ) 1) ^ m * ‖f‖) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((m + 1 : ℕ) : ℝ) * (max (2 * π * Λ) 1) ^ m * ‖f‖ := by
          have hkm : ((k + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hk 1
          calc ((k + 1 : ℕ) : ℝ) * ((max (2 * π * Λ) 1) ^ m * ‖f‖)
              ≤ ((m + 1 : ℕ) : ℝ) * ((max (2 * π * Λ) 1) ^ m * ‖f‖) :=
                mul_le_mul_of_nonneg_right hkm (by positivity)
            _ = _ := by ring
  have hfac : ((k + 1).factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.add_le_add_right hk 1)
  calc ((k + 1).factorial : ℝ) * ∑ a ∈ Finset.range (k + 1), ‖iteratedDeriv a (wienerLineEval f) q.1‖
      ≤ ((m + 1).factorial : ℝ) * (((m + 1 : ℕ) : ℝ) * (max (2 * π * Λ) 1) ^ m * ‖f‖) :=
        mul_le_mul hfac hsum (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)
    _ = ((m + 1).factorial : ℝ) * ((m + 1 : ℕ) : ℝ) * (max (2 * π * Λ) 1) ^ m * ‖f‖ := by ring

/-- `C^m(ℝ × E)` embedding for `a : WienerPer N ρ (JetC i lo hi)` (`ρ > 0`, `m ≤ i`). -/
theorem wienerPerEval_cm_bound {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (hN : 0 < N) (hρ : 0 < ρ) {i m : ℕ} (hmi : m ≤ i) (a : WienerPer N ρ (JetC i lo hi)) :
    ContDiffOn ℝ m (fun q : ℝ × ℝ => (jetFun ((wienerPerEval a q.1).val 0) q.2).re)
      ((univ : Set ℝ) ×ˢ Eset lo hi) ∧
    ∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ Eset lo hi,
      ‖iteratedFDerivWithin ℝ k (fun q : ℝ × ℝ => (jetFun ((wienerPerEval a q.1).val 0) q.2).re)
          ((univ : Set ℝ) ×ˢ Eset lo hi) q‖ ≤
        ((m + 1).factorial : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) *
          (max (ρ⁻¹) 1) ^ m * ‖a‖ := by
  obtain ⟨hcd, hbd⟩ := wienerPerEval_contDiff_and_bound hN hρ a
  obtain ⟨hcm_cd, hcm_bd⟩ := JetC.curve_contDiffOn_and_bound hlo hlt hmi (wienerPerEval a)
    (hcd.of_le (by simp))
  refine ⟨hcm_cd, fun k hk q hq => (hcm_bd k hk q hq).trans ?_⟩
  have h1 : 1 ≤ max ρ⁻¹ 1 := le_max_right _ _
  have hsum : ∑ j ∈ Finset.range (k + 1), ‖iteratedDeriv j (wienerPerEval a) q.1‖ ≤
      ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) * (max ρ⁻¹ 1) ^ m * ‖a‖ := by
    calc ∑ j ∈ Finset.range (k + 1), ‖iteratedDeriv j (wienerPerEval a) q.1‖
        ≤ ∑ _j ∈ Finset.range (k + 1), (m.factorial : ℝ) * (max ρ⁻¹ 1) ^ m * ‖a‖ := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
          refine (hbd j q.1).trans ?_
          have hjm : j ≤ m := (Nat.le_of_lt_succ (Finset.mem_range.1 hj)).trans hk
          have hfj : (j.factorial : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hjm
          have hρj : (ρ ^ j)⁻¹ ≤ (max ρ⁻¹ 1) ^ m := by
            rw [← inv_pow]
            exact (pow_le_pow_left₀ (by positivity) (le_max_left _ _) j).trans
              (pow_le_pow_right₀ h1 hjm)
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hfj hρj (by positivity) (Nat.cast_nonneg _)) (norm_nonneg a)
      _ = ((k + 1 : ℕ) : ℝ) * ((m.factorial : ℝ) * (max ρ⁻¹ 1) ^ m * ‖a‖) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) * (max ρ⁻¹ 1) ^ m * ‖a‖ := by
          have hkm : ((k + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hk 1
          calc ((k + 1 : ℕ) : ℝ) * ((m.factorial : ℝ) * (max ρ⁻¹ 1) ^ m * ‖a‖)
              ≤ ((m + 1 : ℕ) : ℝ) * ((m.factorial : ℝ) * (max ρ⁻¹ 1) ^ m * ‖a‖) :=
                mul_le_mul_of_nonneg_right hkm (by positivity)
            _ = _ := by ring
  have hfac : ((k + 1).factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.add_le_add_right hk 1)
  calc ((k + 1).factorial : ℝ) * ∑ j ∈ Finset.range (k + 1), ‖iteratedDeriv j (wienerPerEval a) q.1‖
      ≤ ((m + 1).factorial : ℝ) * (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) * (max ρ⁻¹ 1) ^ m * ‖a‖) :=
        mul_le_mul hfac hsum (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)
    _ = ((m + 1).factorial : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) * (max ρ⁻¹ 1) ^ m * ‖a‖ := by ring

end BandDeriv

/-! ### 5. Fatou closedness of weighted balls inside `WienerLine 0 F` -/

section WeightLift

variable {F : Type*} [NormedAddCommGroup F]

/-- Extended-real weighted `L¹` norm `∫⁻ ξ, exp(ρ |ξ|) * ‖f ξ‖ₑ` of an element `f : WienerLine 0 F`. -/
def lineWeightENorm (ρ : ℝ) (f : WienerLine 0 F) : ℝ≥0∞ :=
  ∫⁻ ξ : ℝ, ENNReal.ofReal (exp (ρ * |ξ|)) * ‖f ξ‖ₑ

/-- Fatou closedness: `{f : WienerLine 0 F | lineWeightENorm ρ f ≤ R}` is closed in `WienerLine 0 F`. -/
theorem isClosed_lineWeightENorm_le (ρ : ℝ) (R : ℝ≥0∞) :
    IsClosed {f : WienerLine 0 F | lineWeightENorm ρ f ≤ R} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu htend
  obtain ⟨ns, hae_vol⟩ := wienerLine_exists_subseq_tendsto_ae htend
  have hlim : ∀ᵐ ξ ∂volume,
      ENNReal.ofReal (exp (ρ * |ξ|)) * ‖f ξ‖ₑ =
      liminf (fun n => ENNReal.ofReal (exp (ρ * |ξ|)) * ‖(u (ns n) : ℝ → F) ξ‖ₑ) atTop := by
    filter_upwards [hae_vol] with ξ hξ
    have hcont : Tendsto (fun n => ENNReal.ofReal (exp (ρ * |ξ|)) * ‖(u (ns n) : ℝ → F) ξ‖ₑ)
        atTop (𝓝 (ENNReal.ofReal (exp (ρ * |ξ|)) * ‖f ξ‖ₑ)) :=
      (ENNReal.Tendsto.const_mul (continuous_eNorm.continuousAt.tendsto.comp hξ)
        (Or.inr ENNReal.ofReal_ne_top))
    exact hcont.liminf_eq.symm
  calc lineWeightENorm ρ f
      = ∫⁻ ξ : ℝ, liminf (fun n => ENNReal.ofReal (exp (ρ * |ξ|)) * ‖(u (ns n) : ℝ → F) ξ‖ₑ) atTop :=
        lintegral_congr_ae hlim
    _ ≤ liminf (fun n => ∫⁻ ξ : ℝ, ENNReal.ofReal (exp (ρ * |ξ|)) * ‖(u (ns n) : ℝ → F) ξ‖ₑ) atTop :=
        MeasureTheory.lintegral_liminf_le' fun n =>
          (lineWeightDensity_measurable ρ).aemeasurable.mul
            (aestronglyMeasurable_lineWeight_iff.1 (Lp.aestronglyMeasurable (u (ns n)))).eNorm
    _ ≤ R := liminf_le_of_frequently_le' (Frequently.of_forall fun n => hu (ns n))

private lemma ofReal_norm_eq_eNorm' {E : Type*} [NormedAddCommGroup E] (x : E) :
    ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
  rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal, eNorm_eq_nnNorm]

/-- Lifting an element `f : WienerLine 0 F` with `lineWeightENorm ρ f ≤ ENNReal.ofReal R` (`R ≥ 0`)
into `WienerLine ρ F` with norm `≤ R` and identical physical evaluation. -/
theorem wienerLine_lift_of_weightENorm_le [NormedSpace ℂ F] {ρ R : ℝ} (hR : 0 ≤ R)
    (f : WienerLine 0 F) (hle : lineWeightENorm ρ f ≤ ENNReal.ofReal R) :
    ∃ g : WienerLine ρ F, ‖g‖ ≤ R ∧ (∀ᵐ ξ ∂volume, g ξ = f ξ) ∧
      ∀ x : ℝ, wienerLineEval g x = wienerLineEval f x := by
  have hm : AEStronglyMeasurable (f : ℝ → F) volume :=
    aestronglyMeasurable_lineWeight_iff.1 (Lp.aestronglyMeasurable f)
  have hfin : ∫⁻ ξ : ℝ, ‖(f : ℝ → F) ξ‖ₑ ∂lineWeightMeasure ρ < ⊤ := by
    rw [lintegral_enorm_lineWeight hm]
    have heq : (∫⁻ ξ : ℝ, ENNReal.ofReal (exp (ρ * |ξ|) * ‖(f : ℝ → F) ξ‖)) = lineWeightENorm ρ f := by
      refine lintegral_congr fun ξ => ?_
      rw [ENNReal.ofReal_mul (exp_pos _).le, ofReal_norm_eq_eNorm']
    rw [heq]
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  have hint_w : Integrable (f : ℝ → F) (lineWeightMeasure ρ) :=
    ⟨aestronglyMeasurable_lineWeight_iff.2 hm, hfin⟩
  let g : WienerLine ρ F := (memLp_one_iff_integrable.2 hint_w).toLp f
  have hgf : ∀ᵐ ξ ∂volume, (g : ℝ → F) ξ = f ξ :=
    (ae_lineWeight_iff _).1 (MemLp.coeFn_toLp (memLp_one_iff_integrable.2 hint_w))
  have hgnorm : ‖g‖ ≤ R := by
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)]
    have heq1 : (∫⁻ ξ : ℝ, ‖(g : ℝ → F) ξ‖ₑ ∂lineWeightMeasure ρ) = lineWeightENorm ρ f := by
      rw [lintegral_enorm_lineWeight (aestronglyMeasurable_lineWeight_iff.1 (Lp.aestronglyMeasurable g))]
      refine lintegral_congr_ae ?_
      filter_upwards [hgf] with ξ hξ
      rw [hξ, ENNReal.ofReal_mul (exp_pos _).le, ofReal_norm_eq_eNorm']
    rw [heq1]
    exact (ENNReal.toReal_le_of_le_ofReal hR hle)
  refine ⟨g, hgnorm, hgf, fun x => ?_⟩
  unfold wienerLineEval
  exact integral_congr_ae (by filter_upwards [hgf] with ξ hξ; rw [hξ])

/-- Closedness of the band-limited frequency-support subspace in `WienerLine ρ F`. -/
lemma isClosed_hasFreqSupportLine (Λ : ℝ) :
    IsClosed {f : WienerLine ρ F | HasFreqSupportLine Λ f} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu htend
  obtain ⟨ns, hae_vol⟩ := wienerLine_exists_subseq_tendsto_ae htend
  have hae_s : ∀ᵐ ξ ∂volume, ∀ n, Λ < |ξ| → (u (ns n) : ℝ → F) ξ = 0 :=
    ae_all_iff.2 fun n => hu (ns n)
  filter_upwards [hae_vol, hae_s] with ξ h1 h2 hgt
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => (h2 n hgt).symm)

end WeightLift

end SQG.Slow
