/-
Shared infrastructure for `sqg.tex` Section 4 (Lemmas 4.1, 4.2, 4.3):

1. Orthogonal frame `O`, `chart` / `chartInv` identities, change-of-variables formula
   `∫_{Ω_ξ} f = δ² ∫_{OmegaXY} f ∘ chart`, and the `(e:affine)` material derivative identity.
2. Scale bounds and `OldHyp` consequences: `1 ≤ B_* ≤ Q^{500}`, `Ḃ_* = 2χ B_* - (2 + 2 Q^{100})`,
   `δ` lower/upper bounds, `ν ≤ Q^4`, inclusion `Ω_{2 D_*} ⊆ disk (r_*/2) ⊆ cell`.
3. Smooth monotone step `monoStep` and product rectangle cutoff `rectCutoff` on `Ω_ξ(t)` with
   `C¹`/`C²` bounds and nonpositive material derivative along `M z`.
4. Divergence-free integration by parts on `cell`, transport testing identity
   `transport_test_integral`, `velOf` linearity & Parseval `L²` bound `velOf_L2_le`.
5. Elementary 2D integral bounds (ball `‖z‖⁻¹`, exterior `‖z‖^{-(n+2)}`, line `(d + |x-x₀|)^{-(n+2)}`).
-/
import Sqg.Local.Defs
import Sqg.Choice.Kernel
import Sqg.WellPosed.Sobolev
import Sqg.Skeleton.TransportMore

open Real Set MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace SQG

namespace Local

open KernelAux

/-! ### 1. Matrix / Frame / Chart algebra and Jacobian -/

lemma mulP_zero (A : Mat2) : mulP A 0 = 0 := by simp [mulP]

lemma mulP_add (A : Mat2) (p q : ℝ × ℝ) : mulP A (p + q) = mulP A p + mulP A q := by
  ext <;> simp [mulP] <;> ring

lemma mulP_sub (A : Mat2) (p q : ℝ × ℝ) : mulP A (p - q) = mulP A p - mulP A q := by
  ext <;> simp [mulP] <;> ring

lemma mulP_neg (A : Mat2) (p : ℝ × ℝ) : mulP A (-p) = -mulP A p := by
  ext <;> simp [mulP] <;> ring

lemma mulP_smul (A : Mat2) (c : ℝ) (p : ℝ × ℝ) : mulP A (c • p) = c • mulP A p := by
  ext <;> simp [mulP] <;> ring

lemma mulP_mul (A B : Mat2) (p : ℝ × ℝ) : mulP (A * B) p = mulP A (mulP B p) := by
  ext <;> simp [mulP, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma mulP_one (p : ℝ × ℝ) : mulP (1 : Mat2) p = p := by
  ext <;> simp [mulP]

/-- `mulP A` as a continuous linear map `ℝ × ℝ →L[ℝ] ℝ × ℝ`. -/
def mulPCLM (A : Mat2) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (A 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + A 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (A 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + A 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma mulPCLM_apply (A : Mat2) (p : ℝ × ℝ) : mulPCLM A p = mulP A p := by
  ext <;> simp [mulPCLM, mulP]

lemma det_mulPCLM (A : Mat2) : (mulPCLM A).toLinearMap.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
    Module.Basis.ofEquivFun (LinearEquiv.finTwoArrow ℝ ℝ).symm
  rw [← LinearMap.det_toMatrix b]
  rw [Matrix.det_fin_two]
  have h0 : b 0 = (1, 0) := by
    ext <;> simp [b, LinearEquiv.finTwoArrow]
  have h1 : b 1 = (0, 1) := by
    ext <;> simp [b, LinearEquiv.finTwoArrow]
  have hrep : ∀ i j : Fin 2, LinearMap.toMatrix b b (mulPCLM A).toLinearMap i j = A i j := by
    intro i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;>
      simp [b, mulPCLM, LinearEquiv.finTwoArrow]
  simp [hrep]

lemma O_transpose_mul_O {F : ℝ → Mat2} {t : ℝ} (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) :
    (Frame.O F t).transpose * Frame.O F t = 1 := by
  have hsq := Frame.e_sq h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Frame.O, Matrix.mul_apply, Fin.sum_univ_two]
  · nlinarith
  · ring
  · ring
  · nlinarith

lemma O_mul_O_transpose {F : ℝ → Mat2} {t : ℝ} (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) :
    Frame.O F t * (Frame.O F t).transpose = 1 := by
  have hsq := Frame.e_sq h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Frame.O, Matrix.mul_apply, Fin.sum_univ_two]
  · nlinarith
  · ring
  · ring
  · nlinarith

lemma det_O {F : ℝ → Mat2} {t : ℝ} (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) :
    Frame.O F t 0 0 * Frame.O F t 1 1 - Frame.O F t 0 1 * Frame.O F t 1 0 = 1 := by
  have hsq := Frame.e_sq h
  simp only [Frame.O, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith

lemma elen_mulP_O {F : ℝ → Mat2} {t : ℝ} (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) (p : ℝ × ℝ) :
    elen (mulP (Frame.O F t) p) = elen p := by
  have hsq := Frame.e_sq h
  simp only [elen, mulP, Frame.O, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  congr 1
  linear_combination (p.1 ^ 2 + p.2 ^ 2) * hsq

lemma elen_mulP_O_transpose {F : ℝ → Mat2} {t : ℝ} (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2)
    (z : ℝ × ℝ) : elen (mulP (Frame.O F t).transpose z) = elen z := by
  have hsq := Frame.e_sq h
  simp only [elen, mulP, Matrix.transpose_apply, Frame.O, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  congr 1
  linear_combination (z.1 ^ 2 + z.2 ^ 2) * hsq

lemma norm_mulP_O_le {F : ℝ → Mat2} {t : ℝ} (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) (p : ℝ × ℝ) :
    ‖mulP (Frame.O F t) p‖ ≤ 2 * ‖p‖ := by
  calc ‖mulP (Frame.O F t) p‖ ≤ elen (mulP (Frame.O F t) p) := norm_le_elen _
    _ = elen p := elen_mulP_O h p
    _ ≤ 2 * ‖p‖ := elen_le p

lemma norm_mulP_O_transpose_le {F : ℝ → Mat2} {t : ℝ} (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2)
    (z : ℝ × ℝ) : ‖mulP (Frame.O F t).transpose z‖ ≤ 2 * ‖z‖ := by
  calc ‖mulP (Frame.O F t).transpose z‖ ≤ elen (mulP (Frame.O F t).transpose z) := norm_le_elen _
    _ = elen z := elen_mulP_O_transpose h z
    _ ≤ 2 * ‖z‖ := elen_le z

lemma chart_chartInv (lv : Level) {F : ℝ → Mat2} {t : ℝ}
    (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) (hδ : lv.delta F t ≠ 0) (z : ℝ × ℝ) :
    lv.chart F t (lv.chartInv F t z) = z := by
  simp only [Level.chart, Level.chartInv, mulP_smul, smul_smul, mul_inv_cancel₀ hδ, one_smul,
    ← mulP_mul, O_mul_O_transpose h, mulP_one]

lemma chartInv_chart (lv : Level) {F : ℝ → Mat2} {t : ℝ}
    (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) (hδ : lv.delta F t ≠ 0) (p : ℝ × ℝ) :
    lv.chartInv F t (lv.chart F t p) = p := by
  simp only [Level.chart, Level.chartInv, mulP_smul, smul_smul, inv_mul_cancel₀ hδ, one_smul,
    ← mulP_mul, O_transpose_mul_O h, mulP_one]

lemma elen_chart (lv : Level) {F : ℝ → Mat2} {t : ℝ}
    (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) (hδ : 0 ≤ lv.delta F t) (p : ℝ × ℝ) :
    elen (lv.chart F t p) = lv.delta F t * elen p := by
  unfold Level.chart
  have h1 : elen (lv.delta F t • mulP (Frame.O F t) p) =
      lv.delta F t * elen (mulP (Frame.O F t) p) := by
    rw [elen, elen, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul]
    have : (lv.delta F t * (mulP (Frame.O F t) p).1) ^ 2 +
        (lv.delta F t * (mulP (Frame.O F t) p).2) ^ 2 =
        lv.delta F t ^ 2 * ((mulP (Frame.O F t) p).1 ^ 2 + (mulP (Frame.O F t) p).2 ^ 2) := by ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hδ]
  rw [h1, elen_mulP_O h]

lemma elen_chartInv (lv : Level) {F : ℝ → Mat2} {t : ℝ}
    (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) (hδ : 0 < lv.delta F t) (z : ℝ × ℝ) :
    elen (lv.chartInv F t z) = (lv.delta F t)⁻¹ * elen z := by
  have := elen_chart lv h hδ.le (lv.chartInv F t z)
  rw [chart_chartInv lv h hδ.ne' z] at this
  have hne : lv.delta F t ≠ 0 := hδ.ne'
  rw [this]; field_simp

lemma chart_zero_eq (lv : Level) {M F : ℝ → Mat2} {T : ℝ} (hF : IsLinearFlow M T F) (p : ℝ × ℝ) :
    lv.chart F 0 p = lv.w • p := by
  have hg0 : Frame.g F 0 = 1 := IsLinearFlow.g_zero hF
  have hO0 : Frame.O F 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Frame.O, Frame.e, hF.init, hg0]
  simp [Level.chart, Level.delta, hg0, hO0, mulP_one]

lemma chartInv_zero_eq (lv : Level) {M F : ℝ → Mat2} {T : ℝ} (hF : IsLinearFlow M T F)
    (z : ℝ × ℝ) : lv.chartInv F 0 z = lv.w⁻¹ • z := by
  have hg0 : Frame.g F 0 = 1 := IsLinearFlow.g_zero hF
  have hO0 : Frame.O F 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Frame.O, Frame.e, hF.init, hg0]
  simp [Level.chartInv, Level.delta, hg0, hO0, mulP_one]

/-- Exact formula for `chartInv`: `g` cancels, leaving a polynomial in `(F t 0 0, F t 1 0, z)`! -/
lemma chartInv_eq (lv : Level) {F : ℝ → Mat2} {t : ℝ} (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2)
    (z : ℝ × ℝ) :
    lv.chartInv F t z =
      ((F t 0 0 * z.1 + F t 1 0 * z.2) / lv.w,
       (-F t 1 0 * z.1 + F t 0 0 * z.2) / lv.w) := by
  have hg : Frame.g F t ≠ 0 := (Frame.g_pos h).ne'
  ext <;>
    simp only [Level.chartInv, Level.delta, mulP, Matrix.transpose_apply, Frame.O, Frame.e,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp

/-- Change of variables along `lv.chart F t`: Jacobian is `δ(t)²`. -/
lemma integral_image_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lv : Level) {F : ℝ → Mat2} {t : ℝ} (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2)
    (hδ : 0 < lv.delta F t) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (f : ℝ × ℝ → E) :
    ∫ z in lv.chart F t '' S, f z = (lv.delta F t ^ 2) • ∫ p in S, f (lv.chart F t p) := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := mulPCLM (lv.delta F t • Frame.O F t)
  have hL : ∀ p, L p = lv.chart F t p := fun p => by
    rw [mulPCLM_apply]
    ext <;> simp [Level.chart, mulP] <;> ring
  have hdet : L.toLinearMap.det = lv.delta F t ^ 2 := by
    rw [det_mulPCLM]
    have hd := det_O h
    simp only [Matrix.smul_apply, smul_eq_mul]
    linear_combination lv.delta F t ^ 2 * hd
  have hinj : InjOn (lv.chart F t) S := fun p _ q _ hpq => by
    have := congrArg (lv.chartInv F t) hpq
    rwa [chartInv_chart lv h hδ.ne', chartInv_chart lv h hδ.ne'] at this
  have hf' : ∀ p ∈ S, HasFDerivWithinAt (lv.chart F t) L S p := fun p _ => by
    have heq : lv.chart F t = L := funext fun q => (hL q).symm
    rw [heq]
    exact L.hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS hf' hinj f]
  simp_rw [hdet, abs_of_pos (sq_pos_of_pos hδ)]
  exact integral_smul _ _

lemma OmegaPhys_eq_image (lv : Level) {F : ℝ → Mat2} {t : ℝ}
    (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) (hδ : lv.delta F t ≠ 0) (ξ : ℝ) :
    lv.OmegaPhys F t ξ = lv.chart F t '' lv.OmegaXY F ξ t := by
  ext z
  simp only [Level.OmegaPhys, mem_ofPred_eq, mem_image]
  constructor
  · intro hz
    exact ⟨lv.chartInv F t z, hz, chart_chartInv lv h hδ z⟩
  · rintro ⟨p, hp, rfl⟩
    rwa [chartInv_chart lv h hδ p]

lemma measurableSet_OmegaXY (lv : Level) (F : ℝ → Mat2) (ξ t : ℝ) :
    MeasurableSet (lv.OmegaXY F ξ t) := by
  unfold Level.OmegaXY
  exact ((isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)).measurableSet

lemma integral_OmegaPhys_eq (lv : Level) {F : ℝ → Mat2} {t : ℝ}
    (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) (hδ : 0 < lv.delta F t) (ξ : ℝ) (f : ℝ × ℝ → ℝ) :
    ∫ z in lv.OmegaPhys F t ξ, f z =
      lv.delta F t ^ 2 * ∫ p in lv.OmegaXY F ξ t, f (lv.chart F t p) := by
  rw [OmegaPhys_eq_image lv h hδ.ne' ξ]
  simpa [smul_eq_mul] using integral_image_chart lv h hδ (measurableSet_OmegaXY lv F ξ t) f

/-- **(e:affine)**: Along any curve `γ` with `γ'(t) = M(t) γ(t) + r`, its chart coordinates
`P(t) = chartInv F t (γ t)` satisfy `X' = 2χ X + b_* Y + (Oᵗ r / δ).1`, `Y' = (Oᵗ r / δ).2`. -/
lemma hasDerivWithinAt_chartInv_comp (lv : Level) {M F : ℝ → Mat2} {T : ℝ}
    (hF : IsLinearFlow M T F) (htr : ∀ t ∈ Icc 0 T, (M t).trace = 0) (hw : lv.w ≠ 0)
    {s : Set ℝ} (hs : s ⊆ Icc 0 T) {t : ℝ} (ht : t ∈ s)
    {γ : ℝ → ℝ × ℝ} {r : ℝ × ℝ}
    (hγ : HasDerivWithinAt γ (mulP (M t) (γ t) + r) s t) :
    HasDerivWithinAt (fun u => lv.chartInv F u (γ u))
      ((2 * Frame.chi M F t * (lv.chartInv F t (γ t)).1 +
          Frame.bStar M F t * (lv.chartInv F t (γ t)).2 +
          (lv.chartInv F t r).1,
        (lv.chartInv F t r).2)) s t := by
  have htI : t ∈ Icc 0 T := hs ht
  have hpos : ∀ u ∈ Icc 0 T, 0 < F u 0 0 ^ 2 + F u 1 0 ^ 2 :=
    fun u hu => IsLinearFlow.pos hF htr hu
  have hpos_t := hpos t htI
  have hF00 : HasDerivWithinAt (fun u => F u 0 0) (M t 0 0 * F t 0 0 + M t 0 1 * F t 1 0) s t :=
    (hF.entry htI 0 0).mono hs
  have hF10 : HasDerivWithinAt (fun u => F u 1 0) (M t 1 0 * F t 0 0 + M t 1 1 * F t 1 0) s t :=
    (hF.entry htI 1 0).mono hs
  have hγ1 : HasDerivWithinAt (fun u => (γ u).1) ((mulP (M t) (γ t) + r).1) s t := hγ.fst
  have hγ2 : HasDerivWithinAt (fun u => (γ u).2) ((mulP (M t) (γ t) + r).2) s t := hγ.snd
  have heq : EqOn (fun u => lv.chartInv F u (γ u))
      (fun u => ((F u 0 0 * (γ u).1 + F u 1 0 * (γ u).2) / lv.w,
        (-F u 1 0 * (γ u).1 + F u 0 0 * (γ u).2) / lv.w)) s :=
    fun u hu => chartInv_eq lv (hpos u (hs hu)) (γ u)
  have hd1 := (((hF00.mul hγ1).add (hF10.mul hγ2)).div_const lv.w)
  have hd2 := (((hF10.neg.mul hγ1).add (hF00.mul hγ2)).div_const lv.w)
  have hd := (hd1.prodMk hd2).congr heq (heq ht)
  have htr_t : M t 0 0 + M t 1 1 = 0 := by
    have := htr t htI
    simpa [Matrix.trace, Fin.sum_univ_two] using this
  have hg2 : Frame.g F t ^ 2 = F t 0 0 ^ 2 + F t 1 0 ^ 2 := Frame.g_sq F t
  have hg_pos : 0 < Frame.g F t := Frame.g_pos hpos_t
  have hchi : Frame.chi M F t =
      (M t 0 0 * F t 0 0 ^ 2 + (M t 0 1 + M t 1 0) * F t 0 0 * F t 1 0 + M t 1 1 * F t 1 0 ^ 2) /
        (F t 0 0 ^ 2 + F t 1 0 ^ 2) := by
    unfold Frame.chi Frame.e
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hg0 : Frame.g F t ≠ 0 := hg_pos.ne'
    have hden : F t 0 0 ^ 2 + F t 1 0 ^ 2 ≠ 0 := hpos_t.ne'
    field_simp
    linear_combination (M t 0 0 * F t 0 0 ^ 2 + (M t 0 1 + M t 1 0) * F t 0 0 * F t 1 0 +
      M t 1 1 * F t 1 0 ^ 2) * hg2.symm
  have hbStar : Frame.bStar M F t =
      (2 * (M t 1 1 - M t 0 0) * F t 0 0 * F t 1 0 +
        (M t 0 1 + M t 1 0) * (F t 0 0 ^ 2 - F t 1 0 ^ 2)) / (F t 0 0 ^ 2 + F t 1 0 ^ 2) := by
    unfold Frame.bStar Frame.ePerp Frame.e
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hg0 : Frame.g F t ≠ 0 := hg_pos.ne'
    have hden : F t 0 0 ^ 2 + F t 1 0 ^ 2 ≠ 0 := hpos_t.ne'
    field_simp
    linear_combination (2 * (M t 1 1 - M t 0 0) * F t 0 0 * F t 1 0 +
      (M t 0 1 + M t 1 0) * (F t 0 0 ^ 2 - F t 1 0 ^ 2)) * hg2.symm
  refine hd.congr_deriv ?_
  ext
  · simp only [Prod.fst_add, Prod.snd_add, mulP,
      chartInv_eq lv hpos_t (γ t), chartInv_eq lv hpos_t r, hchi, hbStar]
    have hden : F t 0 0 ^ 2 + F t 1 0 ^ 2 ≠ 0 := hpos_t.ne'
    field_simp
    ring
  · simp only [Prod.fst_add, Prod.snd_add, mulP, Pi.neg_apply,
      chartInv_eq lv hpos_t r]
    field_simp
    linear_combination (F t 0 0 * (γ t).2 - F t 1 0 * (γ t).1) * htr_t

/-! ### 2. Scale bounds and `OldHyp` consequences -/

lemma lv_g_pos {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (h : OldHyp K τ lv M F b0) {t : ℝ} (ht : t ∈ Icc 0 lv.T) : 0 < Frame.g F t :=
  IsLinearFlow.g_pos h.flow h.trace ht

lemma lv_pos {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (h : OldHyp K τ lv M F b0) {t : ℝ} (ht : t ∈ Icc 0 lv.T) : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2 :=
  IsLinearFlow.pos h.flow h.trace ht

lemma lv_R_pos {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (h : OldHyp K τ lv M F b0) : 0 < lv.R F :=
  (exp_pos _).trans_le h.R_lower

lemma lv_delta_pos {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (h : OldHyp K τ lv M F b0) (hw : 0 < lv.w) {t : ℝ} (ht : t ∈ Icc 0 lv.T) :
    0 < lv.delta F t :=
  div_pos hw (lv_g_pos h ht)

lemma lv_g_ge_inv_L {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (h : OldHyp K τ lv M F b0) (hL : 0 < lv.L) {t : ℝ} (ht : t ∈ Icc 0 lv.T) :
    lv.L⁻¹ ≤ Frame.g F t := by
  have hg := lv_g_pos h ht
  have hr := h.ratio 0 t le_rfl ht.1 ht.2
  rw [IsLinearFlow.g_zero h.flow, one_div] at hr
  exact (inv_le_comm₀ hg hL).mp hr

lemma lv_g_le_L_mul_R {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (h : OldHyp K τ lv M F b0) {t : ℝ} (ht : t ∈ Icc 0 lv.T) :
    Frame.g F t ≤ lv.L * lv.R F := by
  have hR := lv_R_pos h
  have hr := h.ratio t lv.T ht.1 ht.2 le_rfl
  exact (div_le_iff₀ hR).mp hr

lemma lv_Bstar_T {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (h : OldHyp K τ lv M F b0) : lv.Bstar F lv.T = 1 := by
  have hR : Frame.g F lv.T ≠ 0 := (lv_R_pos h).ne'
  simp [Level.Bstar, Level.R, hR]

lemma lv_Bstar_hasDerivWithinAt {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (h : OldHyp K τ lv M F b0) {t : ℝ} (ht : t ∈ Icc 0 lv.T) :
    HasDerivWithinAt (lv.Bstar F)
      (2 * Frame.chi M F t * lv.Bstar F t - (2 + 2 * lv.Q ^ 100)) (Icc 0 lv.T) t := by
  have hT0 : 0 ≤ lv.T := ht.1.trans ht.2
  have hg_cont : ContinuousOn (Frame.g F) (Icc 0 lv.T) := fun u hu =>
    (IsLinearFlow.g_hasDeriv h.flow h.trace hu).continuousWithinAt
  have hg_pos : ∀ u ∈ Icc 0 lv.T, 0 < Frame.g F u := fun u hu => lv_g_pos h hu
  set cB : ℝ := 2 + 2 * lv.Q ^ 100
  let hfun : ℝ → ℝ := fun u => (Frame.g F u ^ 2)⁻¹ * cB
  have hh_cont : ContinuousOn hfun (Icc 0 lv.T) :=
    ((hg_cont.pow 2).inv₀ fun u hu => pow_ne_zero 2 (hg_pos u hu).ne').mul continuousOn_const
  have hBeq : EqOn (lv.Bstar F)
      (fun u => Frame.g F u ^ 2 * ((lv.R F ^ 2)⁻¹ + ∫ s in u..lv.T, hfun s)) (Icc 0 lv.T) := by
    intro u hu
    simp only [Level.Bstar, hfun, cB, div_eq_mul_inv, mul_add]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => by ring
  have hg2_d : HasDerivWithinAt (fun u => Frame.g F u ^ 2)
      (2 * Frame.chi M F t * Frame.g F t ^ 2) (Icc 0 lv.T) t := by
    have hd := (IsLinearFlow.g_hasDeriv h.flow h.trace ht).pow 2
    convert hd using 1
    ring
  have hint_d : HasDerivWithinAt (fun u => ∫ s in u..lv.T, hfun s) (-hfun t) (Icc 0 lv.T) t := by
    let gext : ℝ → ℝ := fun u => hfun (max 0 (min lv.T u))
    have hgext_cont : Continuous gext := by
      refine hh_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        fun u => ⟨le_max_left _ _, max_le hT0 (min_le_left _ _)⟩
    have hgext_eq : ∀ u ∈ Icc 0 lv.T, gext u = hfun u := fun u hu => by
      simp [gext, min_eq_right hu.2, max_eq_right hu.1]
    have h1 : HasDerivAt (fun u => ∫ s in lv.T..u, gext s) (gext t) t :=
      intervalIntegral.integral_hasDerivAt_right (hgext_cont.intervalIntegrable _ _)
        (hgext_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hgext_cont.continuousAt
    have h2 : HasDerivWithinAt (fun u => -(∫ s in lv.T..u, gext s)) (-gext t) (Icc 0 lv.T) t :=
      h1.neg.hasDerivWithinAt
    have heq2 : EqOn (fun u => ∫ s in u..lv.T, hfun s) (fun u => -(∫ s in lv.T..u, gext s)) (Icc 0 lv.T) := by
      intro u hu
      dsimp only
      rw [intervalIntegral.integral_symm lv.T u]
      exact congrArg Neg.neg (intervalIntegral.integral_congr fun s hs => by
        rw [Set.uIcc_of_ge hu.2] at hs
        exact (hgext_eq s ⟨hu.1.trans hs.1, hs.2⟩).symm)
    rw [hgext_eq t ht] at h2
    exact h2.congr heq2 (heq2 ht)
  have hprod := hg2_d.mul ((hasDerivWithinAt_const t (Icc 0 lv.T) (lv.R F ^ 2)⁻¹).add hint_d)
  have hfin := hprod.congr hBeq (hBeq ht)
  refine hfin.congr_deriv ?_
  have hgt_ne : Frame.g F t ≠ 0 := (hg_pos t ht).ne'
  rw [hBeq ht]
  simp only [Pi.add_apply, hfun, zero_add]
  have hcancel : Frame.g F t ^ 2 * -((Frame.g F t ^ 2)⁻¹ * cB) = -cB := by
    field_simp
  rw [hcancel]
  ring

lemma lv_Bstar_ge_one {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (h : OldHyp K τ lv M F b0) (hQ1 : 1 ≤ lv.Q) (hQ : 2 * K.C * lv.Hp < 2 + 2 * lv.Q ^ 10)
    {t : ℝ} (ht : t ∈ Icc 0 lv.T) : 1 ≤ lv.Bstar F t := by
  by_contra hlt
  push Not at hlt
  have hQpow : lv.Q ^ 10 ≤ lv.Q ^ 100 := by
    have hle : (10 : ℕ) ≤ 100 := by decide
    generalize (100 : ℕ) = N at hle ⊢
    exact pow_le_pow_right₀ hQ1 hle
  have hcont : ContinuousOn (lv.Bstar F) (Icc 0 lv.T) := fun u hu =>
    (lv_Bstar_hasDerivWithinAt h hu).continuousWithinAt
  let S : Set ℝ := {s ∈ Icc t lv.T | 1 ≤ lv.Bstar F s}
  have hTmem : lv.T ∈ S := ⟨⟨ht.2, le_rfl⟩, by rw [lv_Bstar_T h]⟩
  have hne : S.Nonempty := ⟨lv.T, hTmem⟩
  have hbdd : BddBelow S := ⟨t, fun s hs => hs.1.1⟩
  obtain ⟨t1, ht1_def⟩ : ∃ t1, t1 = sInf S := ⟨sInf S, rfl⟩
  have ht1_ge : t ≤ t1 := ht1_def ▸ le_csInf hne fun s hs => hs.1.1
  have ht1_le : t1 ≤ lv.T := ht1_def ▸ csInf_le hbdd hTmem
  have hSclosed : IsClosed S := by
    have h2 : ContinuousOn (lv.Bstar F) (Icc t lv.T) :=
      hcont.mono (Icc_subset_Icc_left ht.1)
    exact h2.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have ht1_mem : t1 ∈ S := ht1_def ▸ hSclosed.csInf_mem hne hbdd
  have ht_lt_t1 : t < t1 := lt_of_le_of_ne ht1_ge fun heq => by
    rw [← heq] at ht1_mem; linarith [ht1_mem.2]
  have hle1 : ∀ s ∈ Ioo t t1, lv.Bstar F s < 1 := by
    intro s hs
    by_contra hge
    push Not at hge
    have hsS : s ∈ S := ⟨⟨hs.1.le, hs.2.le.trans ht1_le⟩, hge⟩
    exact not_le_of_gt hs.2 (ht1_def ▸ csInf_le hbdd hsS)
  have hsub : Icc t t1 ⊆ Icc 0 lv.T := Icc_subset_Icc ht.1 ht1_le
  have hder : ∀ s ∈ Ioo t t1, HasDerivAt (lv.Bstar F)
      (2 * Frame.chi M F s * lv.Bstar F s - (2 + 2 * lv.Q ^ 100)) s := fun s hs =>
    (lv_Bstar_hasDerivWithinAt h (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
      (Icc_mem_nhds (ht.1.trans_lt hs.1) (hs.2.trans_le ht1_le))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (lv.Bstar F)
    (fun s => 2 * Frame.chi M F s * lv.Bstar F s - (2 + 2 * lv.Q ^ 100))
    ht_lt_t1 (hcont.mono hsub) hder
  have hcI : c ∈ Icc 0 lv.T := hsub (Ioo_subset_Icc_self hc)
  have hBc_le : lv.Bstar F c ≤ 1 := (hle1 c hc).le
  have hBc_nn : 0 ≤ lv.Bstar F c := by
    unfold Level.Bstar
    have h1 : 0 ≤ Frame.g F c ^ 2 / lv.R F ^ 2 := by positivity
    have h2 : 0 ≤ ∫ u in c..lv.T, Frame.g F c ^ 2 / Frame.g F u ^ 2 * (2 + 2 * lv.Q ^ 100) := by
      refine intervalIntegral.integral_nonneg hcI.2 fun u _ => ?_
      have hQ0 : 0 ≤ lv.Q ^ 100 := by
        have hnn : 0 ≤ lv.Q := zero_le_one.trans hQ1
        generalize (100 : ℕ) = N
        exact pow_nonneg hnn N
      positivity
    linarith only [h1, h2]
  have hchi_le : |Frame.chi M F c| ≤ K.C * lv.Hp :=
    (Frame.abs_chi_le M (lv_pos h hcI)).trans (h.bound c hcI)
  have h3 : 2 * Frame.chi M F c * lv.Bstar F c ≤ 2 * K.C * lv.Hp := by
    have h1 : Frame.chi M F c ≤ K.C * lv.Hp := (le_abs_self _).trans hchi_le
    have h2 : 0 ≤ K.C * lv.Hp := (abs_nonneg _).trans hchi_le
    have ha : 2 * Frame.chi M F c ≤ 2 * K.C * lv.Hp := by linarith only [h1]
    have hb := mul_le_mul_of_nonneg_right ha hBc_nn
    have hc' := mul_le_mul_of_nonneg_left hBc_le (by linarith only [h2] : (0 : ℝ) ≤ 2 * K.C * lv.Hp)
    exact hb.trans (hc'.trans_eq (mul_one _))
  have hpos_slope : 0 < (lv.Bstar F t1 - lv.Bstar F t) / (t1 - t) :=
    div_pos (by linarith only [hlt, ht1_mem.2]) (sub_pos.mpr ht_lt_t1)
  have hstep : ∀ q100 : ℝ, lv.Q ^ 10 ≤ q100 →
      2 * Frame.chi M F c * lv.Bstar F c - (2 + 2 * q100) = (lv.Bstar F t1 - lv.Bstar F t) / (t1 - t) →
      False := fun q100 hq hs => by linarith only [h3, hQ, hq, hs, hpos_slope]
  exact hstep (lv.Q ^ 100) hQpow hslope

lemma lv_Bstar_le {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (h : OldHyp K τ lv M F b0) {t : ℝ} (ht : t ∈ Icc 0 lv.T) :
    lv.Bstar F t ≤ lv.L ^ 2 * (1 + lv.T * (2 + 2 * lv.Q ^ 100)) := by
  unfold Level.Bstar
  have h1 : Frame.g F t ^ 2 / lv.R F ^ 2 ≤ lv.L ^ 2 := by
    rw [← div_pow]
    have hr := h.ratio t lv.T ht.1 ht.2 le_rfl
    have hnn : 0 ≤ Frame.g F t / lv.R F := div_nonneg (lv_g_pos h ht).le (lv_R_pos h).le
    exact pow_le_pow_left₀ hnn hr 2
  have h2 : ∫ u in t..lv.T, Frame.g F t ^ 2 / Frame.g F u ^ 2 * (2 + 2 * lv.Q ^ 100) ≤
      lv.T * (lv.L ^ 2 * (2 + 2 * lv.Q ^ 100)) := by
    have hcont : ContinuousOn (fun u => Frame.g F t ^ 2 / Frame.g F u ^ 2 * (2 + 2 * lv.Q ^ 100))
        (Icc t lv.T) := by
      have hg : ContinuousOn (Frame.g F) (Icc 0 lv.T) := fun u hu =>
        (IsLinearFlow.g_hasDeriv h.flow h.trace hu).continuousWithinAt
      exact (continuousOn_const.div ((hg.mono (Icc_subset_Icc_left ht.1)).pow 2)
        fun u hu => pow_ne_zero 2 (lv_g_pos h ⟨ht.1.trans hu.1, hu.2⟩).ne').mul continuousOn_const
    have hle : ∫ u in t..lv.T, Frame.g F t ^ 2 / Frame.g F u ^ 2 * (2 + 2 * lv.Q ^ 100) ≤
        ∫ _u in t..lv.T, lv.L ^ 2 * (2 + 2 * lv.Q ^ 100) := by
      refine intervalIntegral.integral_mono_on ht.2
        (hcont.intervalIntegrable_of_Icc ht.2)
        intervalIntegrable_const fun u hu => ?_
      have hr := h.ratio t u ht.1 hu.1 hu.2
      have hnn : 0 ≤ Frame.g F t / Frame.g F u :=
        div_nonneg (lv_g_pos h ht).le (lv_g_pos h ⟨ht.1.trans hu.1, hu.2⟩).le
      have hsq : Frame.g F t ^ 2 / Frame.g F u ^ 2 ≤ lv.L ^ 2 := by
        rw [← div_pow]; exact pow_le_pow_left₀ hnn hr 2
      have hQpos : 0 ≤ 2 + 2 * lv.Q ^ 100 := by positivity
      exact mul_le_mul_of_nonneg_right hsq hQpos
    refine hle.trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hnn : 0 ≤ lv.L ^ 2 * (2 + 2 * lv.Q ^ 100) := by positivity
    nlinarith [ht.1]
  linarith

/-! ### 3. Smooth monotone cutoff `monoStep` and product cutoff `rectCutoff` -/

private def bumpKer (t : ℝ) : ℝ := expNegInvGlue t * expNegInvGlue (1 - t)

private lemma contDiff_bumpKer : ContDiff ℝ ∞ bumpKer :=
  expNegInvGlue.contDiff.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

private lemma bumpKer_nonneg (t : ℝ) : 0 ≤ bumpKer t :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

private lemma bumpKer_of_nonpos {t : ℝ} (ht : t ≤ 0) : bumpKer t = 0 := by
  simp [bumpKer, expNegInvGlue.zero_of_nonpos ht]

private lemma bumpKer_of_one_le {t : ℝ} (ht : 1 ≤ t) : bumpKer t = 0 := by
  simp [bumpKer, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 ht)]

private def bumpKerInt : ℝ := ∫ t in (0 : ℝ)..1, bumpKer t

private lemma bumpKerInt_pos : 0 < bumpKerInt :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    (contDiff_bumpKer.continuous.intervalIntegrable 0 1)
    (fun _ hx => mul_pos (expNegInvGlue.pos_of_pos hx.1)
      (expNegInvGlue.pos_of_pos (by linarith [hx.2]))) zero_lt_one

/-- Smooth non-increasing step: `1` on `(-∞, 0]`, `0` on `[1, ∞)`, values in `[0, 1]`,
`deriv monoStep ≤ 0`. -/
def monoStep (y : ℝ) : ℝ := 1 - (∫ t in (0 : ℝ)..y, bumpKer t) / bumpKerInt

lemma hasDerivAt_monoStep (y : ℝ) : HasDerivAt monoStep (-(bumpKer y / bumpKerInt)) y :=
  ((contDiff_bumpKer.continuous.integral_hasStrictDerivAt 0 y).hasDerivAt.div_const
    bumpKerInt).const_sub 1

lemma deriv_monoStep (y : ℝ) : deriv monoStep y = -(bumpKer y / bumpKerInt) :=
  (hasDerivAt_monoStep y).deriv

lemma contDiff_monoStep : ContDiff ℝ ∞ monoStep := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun y => (hasDerivAt_monoStep y).differentiableAt, ?_⟩
  rw [show deriv monoStep = fun y => -(bumpKer y / bumpKerInt) from funext deriv_monoStep]
  exact (contDiff_bumpKer.div_const _).neg

lemma deriv_monoStep_nonpos (y : ℝ) : deriv monoStep y ≤ 0 := by
  rw [deriv_monoStep]
  have := bumpKer_nonneg y
  have := bumpKerInt_pos
  linarith [div_nonneg ‹0 ≤ bumpKer y› bumpKerInt_pos.le]

lemma monoStep_of_nonpos {y : ℝ} (hy : y ≤ 0) : monoStep y = 1 := by
  have h : ∫ t in (0 : ℝ)..y, bumpKer t = ∫ _t in (0 : ℝ)..y, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_ge hy] at ht
    exact bumpKer_of_nonpos ht.2
  simp [monoStep, h]

lemma monoStep_of_one_le {y : ℝ} (hy : 1 ≤ y) : monoStep y = 0 := by
  have h : ∫ t in (1 : ℝ)..y, bumpKer t = ∫ _t in (1 : ℝ)..y, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hy] at ht
    exact bumpKer_of_one_le ht.1
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (contDiff_bumpKer.continuous.intervalIntegrable (μ := volume) 0 1)
    (contDiff_bumpKer.continuous.intervalIntegrable (μ := volume) 1 y)
  rw [h, intervalIntegral.integral_zero, add_zero] at h2
  rw [monoStep, ← h2]
  change 1 - bumpKerInt / bumpKerInt = 0
  rw [div_self bumpKerInt_pos.ne', sub_self]

lemma monoStep_range (y : ℝ) : 0 ≤ monoStep y ∧ monoStep y ≤ 1 := by
  rcases le_total y 0 with h | h
  · simp [monoStep_of_nonpos h]
  rcases le_total 1 y with h' | h'
  · simp [monoStep_of_one_le h']
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..y, bumpKer t :=
    intervalIntegral.integral_nonneg h fun t _ => bumpKer_nonneg t
  have h2 : 0 ≤ ∫ t in y..1, bumpKer t :=
    intervalIntegral.integral_nonneg h' fun t _ => bumpKer_nonneg t
  have h3 : (∫ t in (0 : ℝ)..y, bumpKer t) + ∫ t in y..1, bumpKer t = bumpKerInt :=
    intervalIntegral.integral_add_adjacent_intervals
      (contDiff_bumpKer.continuous.intervalIntegrable 0 y)
      (contDiff_bumpKer.continuous.intervalIntegrable y 1)
  have hle : (∫ t in (0 : ℝ)..y, bumpKer t) / bumpKerInt ≤ 1 := by
    rw [div_le_one bumpKerInt_pos]; linarith
  have hge : 0 ≤ (∫ t in (0 : ℝ)..y, bumpKer t) / bumpKerInt :=
    div_nonneg h1 bumpKerInt_pos.le
  unfold monoStep
  constructor <;> linarith

lemma monoStep_deriv_bounds :
    ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧
      (∀ y, |deriv monoStep y| ≤ C1) ∧ (∀ y, |deriv (deriv monoStep) y| ≤ C2) := by
  have hd1 : Continuous (deriv monoStep) :=
    (contDiff_infty_iff_deriv.mp contDiff_monoStep).2.continuous
  have hd2 : Continuous (deriv (deriv monoStep)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp contDiff_monoStep).2).2.continuous
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hd1.continuousOn
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hd2.continuousOn
  refine ⟨max M1 1, max M2 1, by positivity, by positivity, fun y => ?_, fun y => ?_⟩
  · by_cases hy : y ∈ Icc (0 : ℝ) 1
    · exact (hM1 y hy).trans (le_max_left _ _)
    · rw [deriv_monoStep]
      have h0 : bumpKer y = 0 := by
        rcases lt_or_ge y 0 with h | h
        · exact bumpKer_of_nonpos h.le
        · exact bumpKer_of_one_le (le_of_not_ge fun hle => hy ⟨h, hle⟩)
      simp [h0]
  · by_cases hy : y ∈ Icc (0 : ℝ) 1
    · exact (hM2 y hy).trans (le_max_left _ _)
    · have hzero : deriv monoStep =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        rcases lt_or_ge y 0 with h | h
        · filter_upwards [Iio_mem_nhds h] with s hs
          rw [deriv_monoStep, bumpKer_of_nonpos hs.le, zero_div, neg_zero]
        · have hgt : 1 < y := lt_of_not_ge fun hle => hy ⟨h, hle⟩
          filter_upwards [Ioi_mem_nhds hgt] with s hs
          rw [deriv_monoStep, bumpKer_of_one_le hs.le, zero_div, neg_zero]
      rw [hzero.deriv_eq, deriv_const, abs_zero]
      positivity

/-- The product cutoff of `sqg.tex` line 629: `1` on `Ω_{ξ - b}(t)`, `0` outside `Ω_ξ(t)`. -/
def rectCutoff (lv : Level) (F : ℝ → Mat2) (ξ b : ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  let p := lv.chartInv F t z
  monoStep ((|p.1| / lv.Bstar F t - (ξ - b)) / b) * monoStep ((|p.2| - (ξ - b)) / b)

lemma rectCutoff_range (lv : Level) (F : ℝ → Mat2) (ξ b t : ℝ) (z : ℝ × ℝ) :
    0 ≤ rectCutoff lv F ξ b t z ∧ rectCutoff lv F ξ b t z ≤ 1 := by
  unfold rectCutoff
  have h1 := monoStep_range ((|(lv.chartInv F t z).1| / lv.Bstar F t - (ξ - b)) / b)
  have h2 := monoStep_range ((|(lv.chartInv F t z).2| - (ξ - b)) / b)
  exact ⟨mul_nonneg h1.1 h2.1, by nlinarith⟩

lemma rectCutoff_eq_one (lv : Level) {F : ℝ → Mat2} {ξ b t : ℝ} (hb : 0 < b)
    (hB : 0 < lv.Bstar F t) {z : ℝ × ℝ} (hz : z ∈ lv.OmegaPhys F t (ξ - b)) :
    rectCutoff lv F ξ b t z = 1 := by
  dsimp only [rectCutoff]
  have h1 : (|(lv.chartInv F t z).1| / lv.Bstar F t - (ξ - b)) / b ≤ 0 := by
    rw [div_nonpos_iff]; right
    exact ⟨by rw [sub_nonpos, div_le_iff₀ hB]; exact hz.1.le, hb.le⟩
  have h2 : (|(lv.chartInv F t z).2| - (ξ - b)) / b ≤ 0 := by
    rw [div_nonpos_iff]; right
    exact ⟨by linarith [hz.2], hb.le⟩
  rw [monoStep_of_nonpos h1, monoStep_of_nonpos h2, mul_one]

lemma rectCutoff_eq_zero (lv : Level) {F : ℝ → Mat2} {ξ b t : ℝ} (hb : 0 < b)
    (hB : 0 < lv.Bstar F t) {z : ℝ × ℝ} (hz : z ∉ lv.OmegaPhys F t ξ) :
    rectCutoff lv F ξ b t z = 0 := by
  dsimp only [rectCutoff]
  simp only [Level.OmegaPhys, Level.OmegaXY, mem_ofPred_eq, not_and_or, not_lt] at hz
  rcases hz with h1 | h2
  · have hge : 1 ≤ (|(lv.chartInv F t z).1| / lv.Bstar F t - (ξ - b)) / b := by
      rw [one_le_div hb]
      have : ξ ≤ |(lv.chartInv F t z).1| / lv.Bstar F t := (le_div_iff₀ hB).mpr h1
      linarith
    rw [monoStep_of_one_le hge, zero_mul]
  · have hge : 1 ≤ (|(lv.chartInv F t z).2| - (ξ - b)) / b := by
      rw [one_le_div hb]; linarith
    rw [monoStep_of_one_le hge, mul_zero]

/-- Smooth 1D even cutoff `r ↦ monoStep ((|r| - (ξ - b)) / b)` when `0 < b < ξ`. -/
def symStep (ξ b r : ℝ) : ℝ := monoStep ((|r| - (ξ - b)) / b)

lemma contDiff_symStep {ξ b : ℝ} (hb : 0 < b) (hξ : b < ξ) :
    ContDiff ℝ ∞ (symStep ξ b) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases hr : |r| < ξ - b
  · have hev : symStep ξ b =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
      have hopen : IsOpen {s : ℝ | |s| < ξ - b} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds hr] with s hs
      unfold symStep
      refine monoStep_of_nonpos ?_
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at hr
    have hr0 : r ≠ 0 := by
      rintro rfl; simp at hr; linarith
    rcases lt_or_gt_of_ne hr0 with hneg | hpos
    · have hev : symStep ξ b =ᶠ[𝓝 r] fun s => monoStep ((-s - (ξ - b)) / b) := by
        filter_upwards [Iio_mem_nhds hneg] with s hs
        simp [symStep, abs_of_neg (mem_Iio.mp hs)]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      exact (contDiff_monoStep.comp ((contDiff_id.neg.sub contDiff_const).div_const b)).contDiffAt
    · have hev : symStep ξ b =ᶠ[𝓝 r] fun s => monoStep ((s - (ξ - b)) / b) := by
        filter_upwards [Ioi_mem_nhds hpos] with s hs
        simp [symStep, abs_of_pos (mem_Ioi.mp hs)]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      exact (contDiff_monoStep.comp ((contDiff_id.sub contDiff_const).div_const b)).contDiffAt

lemma hasDerivAt_symStep {ξ b : ℝ} (hb : 0 < b) (hξ : b < ξ) (r : ℝ) :
    HasDerivAt (symStep ξ b)
      (if r = 0 then 0 else (if 0 < r then 1 else -1) * deriv monoStep ((|r| - (ξ - b)) / b) / b) r := by
  by_cases hr : |r| < ξ - b
  · have hopen : IsOpen {s : ℝ | |s| < ξ - b} := isOpen_lt continuous_abs continuous_const
    have hev : symStep ξ b =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
      filter_upwards [hopen.mem_nhds hr] with s hs
      exact monoStep_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [mem_ofPred_eq.mp hs]) hb.le)
    have hd0 : deriv monoStep ((|r| - (ξ - b)) / b) = 0 := by
      rw [deriv_monoStep, bumpKer_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le),
        zero_div, neg_zero]
    have hval : (if r = 0 then 0 else (if 0 < r then 1 else -1) *
        deriv monoStep ((|r| - (ξ - b)) / b) / b) = 0 := by
      split_ifs <;> simp [hd0]
    rw [hval]
    exact (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq hev
  · push Not at hr
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr; linarith
    rcases lt_or_gt_of_ne hr0 with hneg | hpos
    · have hev : symStep ξ b =ᶠ[𝓝 r] fun s => monoStep ((-s - (ξ - b)) / b) := by
        filter_upwards [Iio_mem_nhds hneg] with s hs
        simp [symStep, abs_of_neg (mem_Iio.mp hs)]
      have h1 : HasDerivAt (fun s => (-s - (ξ - b)) / b) (-1 / b) r :=
        ((hasDerivAt_neg r).sub_const _).div_const b
      have h2 := (contDiff_monoStep.differentiable (by simp) _).hasDerivAt.comp r h1
      have hval : (if r = 0 then 0 else (if 0 < r then 1 else -1) *
          deriv monoStep ((|r| - (ξ - b)) / b) / b) =
          deriv monoStep ((-r - (ξ - b)) / b) * (-1 / b) := by
        have hnot : ¬ (0 < r) := not_lt.mpr hneg.le
        simp only [hr0, ↓reduceIte, hnot, abs_of_neg hneg]
        ring
      rw [hval]
      exact h2.congr_of_eventuallyEq hev
    · have hev : symStep ξ b =ᶠ[𝓝 r] fun s => monoStep ((s - (ξ - b)) / b) := by
        filter_upwards [Ioi_mem_nhds hpos] with s hs
        simp [symStep, abs_of_pos (mem_Ioi.mp hs)]
      have h1 : HasDerivAt (fun s => (s - (ξ - b)) / b) (1 / b) r :=
        ((hasDerivAt_id r).sub_const _).div_const b
      have h2 := (contDiff_monoStep.differentiable (by simp) _).hasDerivAt.comp r h1
      have hval : (if r = 0 then 0 else (if 0 < r then 1 else -1) *
          deriv monoStep ((|r| - (ξ - b)) / b) / b) =
          deriv monoStep ((r - (ξ - b)) / b) * (1 / b) := by
        simp only [hr0, ↓reduceIte, hpos, abs_of_pos hpos]
        ring
      rw [hval]
      exact h2.congr_of_eventuallyEq hev

lemma symStep_deriv_bounds :
    ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧
      ∀ {ξ b : ℝ}, 0 < b → b < ξ →
        (∀ r, |deriv (symStep ξ b) r| ≤ C1 / b) ∧
        (∀ r, |deriv (deriv (symStep ξ b)) r| ≤ C2 / b ^ 2) := by
  obtain ⟨C1, C2, hC1, hC2, hb1, hb2⟩ := monoStep_deriv_bounds
  refine ⟨C1, C2, hC1, hC2, fun {ξ b} hb hξ => ⟨fun r => ?_, fun r => ?_⟩⟩
  · rw [(hasDerivAt_symStep hb hξ r).deriv]
    split_ifs with h0 hpos
    · rw [abs_zero]; positivity
    · rw [one_mul, abs_div, abs_of_pos hb]; exact div_le_div_of_nonneg_right (hb1 _) hb.le
    · rw [neg_one_mul, abs_div, abs_neg, abs_of_pos hb]
      exact div_le_div_of_nonneg_right (hb1 _) hb.le
  · by_cases hr : |r| < ξ - b
    · have hopen : IsOpen {s : ℝ | |s| < ξ - b} := isOpen_lt continuous_abs continuous_const
      have hev : symStep ξ b =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
        filter_upwards [hopen.mem_nhds hr] with s hs
        exact monoStep_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le)
      have hev2 : deriv (symStep ξ b) =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
        have := hev.deriv
        simpa [deriv_const] using this
      rw [hev2.deriv_eq, deriv_const, abs_zero]; positivity
    · push Not at hr
      have hr0 : r ≠ 0 := by rintro rfl; simp at hr; linarith
      rcases lt_or_gt_of_ne hr0 with hneg | hpos
      · have hev : deriv (symStep ξ b) =ᶠ[𝓝 r]
            fun s => -deriv monoStep ((-s - (ξ - b)) / b) / b := by
          filter_upwards [Iio_mem_nhds hneg] with s hs
          have hs' : s < 0 := mem_Iio.mp hs
          rw [(hasDerivAt_symStep hb hξ s).deriv]
          have hs0 : s ≠ 0 := hs'.ne
          have hnot : ¬ (0 < s) := not_lt.mpr hs'.le
          simp [hs0, hnot, abs_of_neg hs']
        have h1 : HasDerivAt (fun s => (-s - (ξ - b)) / b) (-1 / b) r :=
          ((hasDerivAt_neg r).sub_const _).div_const b
        have h2 := ((contDiff_infty_iff_deriv.mp contDiff_monoStep).2.differentiable
          (by simp) _).hasDerivAt.comp r h1
        have h3 : HasDerivAt (fun s => -deriv monoStep ((-s - (ξ - b)) / b) / b)
            (-(deriv (deriv monoStep) ((-r - (ξ - b)) / b) * (-1 / b)) / b) r := (h2.neg).div_const b
        rw [hev.deriv_eq, h3.deriv]
        have heq : -(deriv (deriv monoStep) ((-r - (ξ - b)) / b) * (-1 / b)) / b =
            deriv (deriv monoStep) ((-r - (ξ - b)) / b) / b ^ 2 := by field_simp
        rw [heq, abs_div, abs_of_pos (sq_pos_of_pos hb)]
        exact div_le_div_of_nonneg_right (hb2 _) (sq_nonneg b)
      · have hev : deriv (symStep ξ b) =ᶠ[𝓝 r]
            fun s => deriv monoStep ((s - (ξ - b)) / b) / b := by
          filter_upwards [Ioi_mem_nhds hpos] with s hs
          have hs' : 0 < s := mem_Ioi.mp hs
          rw [(hasDerivAt_symStep hb hξ s).deriv]
          simp [hs'.ne', hs', abs_of_pos hs']
        have h1 : HasDerivAt (fun s => (s - (ξ - b)) / b) (1 / b) r :=
          ((hasDerivAt_id r).sub_const _).div_const b
        have h2 := ((contDiff_infty_iff_deriv.mp contDiff_monoStep).2.differentiable
          (by simp) _).hasDerivAt.comp r h1
        have h3 : HasDerivAt (fun s => deriv monoStep ((s - (ξ - b)) / b) / b)
            (deriv (deriv monoStep) ((r - (ξ - b)) / b) * (1 / b) / b) r := h2.div_const b
        rw [hev.deriv_eq, h3.deriv]
        have heq : deriv (deriv monoStep) ((r - (ξ - b)) / b) * (1 / b) / b =
            deriv (deriv monoStep) ((r - (ξ - b)) / b) / b ^ 2 := by field_simp
        rw [heq, abs_div, abs_of_pos (sq_pos_of_pos hb)]
        exact div_le_div_of_nonneg_right (hb2 _) (sq_nonneg b)

lemma rectCutoff_eq_symStep (lv : Level) {F : ℝ → Mat2} {ξ b t : ℝ} (hB : 0 ≤ lv.Bstar F t)
    (z : ℝ × ℝ) :
    rectCutoff lv F ξ b t z =
      symStep ξ b ((lv.chartInv F t z).1 / lv.Bstar F t) * symStep ξ b (lv.chartInv F t z).2 := by
  dsimp only [rectCutoff, symStep]
  rw [abs_div, abs_of_nonneg hB]

/-! ### 4. Divergence-free integration by parts & Transport testing -/

lemma div_free_ibp_cell {g φ : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ}
    (hg : ContDiff ℝ 1 g) (hφ : ContDiff ℝ 1 φ) (hu : ContDiff ℝ 1 u)
    (hdiv : ∀ z, (fderiv ℝ u z (1, 0)).1 + (fderiv ℝ u z (0, 1)).2 = 0)
    (hbdy1 : ∀ y ∈ Icc (-π) π, g (π, y) * φ (π, y) * (u (π, y)).1 =
      g (-π, y) * φ (-π, y) * (u (-π, y)).1)
    (hbdy2 : ∀ x ∈ Icc (-π) π, g (x, π) * φ (x, π) * (u (x, π)).2 =
      g (x, -π) * φ (x, -π) * (u (x, -π)).2) :
    ∫ z in cell, φ z * fderiv ℝ g z (u z) = - ∫ z in cell, g z * fderiv ℝ φ z (u z) := by
  have hcont_g := hg.continuous
  have hcont_φ := hφ.continuous
  have hcont_u := hu.continuous
  have hcont_dg := hg.continuous_fderiv one_ne_zero
  have hcont_dφ := hφ.continuous_fderiv one_ne_zero
  have hcont_du := hu.continuous_fderiv one_ne_zero
  -- Let H₁(z) = ∂₁(g φ u₁)(z), H₂(z) = ∂₂(g φ u₂)(z).
  let H1 : ℝ × ℝ → ℝ := fun z =>
    fderiv ℝ g z (1, 0) * φ z * (u z).1 + g z * fderiv ℝ φ z (1, 0) * (u z).1 +
      g z * φ z * (fderiv ℝ u z (1, 0)).1
  let H2 : ℝ × ℝ → ℝ := fun z =>
    fderiv ℝ g z (0, 1) * φ z * (u z).2 + g z * fderiv ℝ φ z (0, 1) * (u z).2 +
      g z * φ z * (fderiv ℝ u z (0, 1)).2
  have hH1_cont : Continuous H1 := by
    have c1 : Continuous (fun z => fderiv ℝ g z (1, 0)) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp hcont_dg
    have c2 : Continuous (fun z => fderiv ℝ φ z (1, 0)) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp hcont_dφ
    have c3 : Continuous (fun z => (fderiv ℝ u z (1, 0)).1) :=
      continuous_fst.comp
        ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((1 : ℝ), (0 : ℝ))).continuous.comp hcont_du)
    exact ((c1.mul hcont_φ).mul (continuous_fst.comp hcont_u)).add
      ((hcont_g.mul c2).mul (continuous_fst.comp hcont_u)) |>.add
      ((hcont_g.mul hcont_φ).mul c3)
  have hH2_cont : Continuous H2 := by
    have c1 : Continuous (fun z => fderiv ℝ g z (0, 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp hcont_dg
    have c2 : Continuous (fun z => fderiv ℝ φ z (0, 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp hcont_dφ
    have c3 : Continuous (fun z => (fderiv ℝ u z (0, 1)).2) :=
      continuous_snd.comp
        ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((0 : ℝ), (1 : ℝ))).continuous.comp hcont_du)
    exact ((c1.mul hcont_φ).mul (continuous_snd.comp hcont_u)).add
      ((hcont_g.mul c2).mul (continuous_snd.comp hcont_u)) |>.add
      ((hcont_g.mul hcont_φ).mul c3)
  have hI1 : IntegrableOn H1 cell := hH1_cont.continuousOn.integrableOn_compact Repr.isCompact_cell
  have hI2 : IntegrableOn H2 cell := hH2_cont.continuousOn.integrableOn_compact Repr.isCompact_cell
  have hint1 : ∫ z in cell, H1 z = 0 := by
    have hswap : ∫ z in cell, H1 z = ∫ y in Icc (-π) π, ∫ x in Icc (-π) π, H1 (x, y) := by
      rw [cell, Measure.volume_eq_prod] at hI1 ⊢
      simp only [← Measure.prod_restrict, IntegrableOn] at hI1 ⊢
      exact integral_prod_symm _ hI1
    rw [hswap]
    have hzero : ∀ y ∈ Icc (-π) π, ∫ x in Icc (-π) π, H1 (x, y) = 0 := by
      intro y hy
      have hle : (-π : ℝ) ≤ π := by linarith [pi_pos]
      rw [← MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le hle]
      have hderiv : ∀ x ∈ uIcc (-π) π,
          HasDerivAt (fun t => g (t, y) * φ (t, y) * (u (t, y)).1) (H1 (x, y)) x := by
        intro x _
        have hline : HasDerivAt (fun t : ℝ => (t, y)) (1, 0) x :=
          (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
        have hgd : HasDerivAt (fun t => g (t, y)) (fderiv ℝ g (x, y) (1, 0)) x :=
          ((hg.differentiable one_ne_zero) (x, y)).hasFDerivAt.comp_hasDerivAt x hline
        have hφd : HasDerivAt (fun t => φ (t, y)) (fderiv ℝ φ (x, y) (1, 0)) x :=
          ((hφ.differentiable one_ne_zero) (x, y)).hasFDerivAt.comp_hasDerivAt x hline
        have hud : HasDerivAt (fun t => (u (t, y)).1) ((fderiv ℝ u (x, y) (1, 0)).1) x := by
          have := ((hasFDerivAt_fst (𝕜 := ℝ) (p := u (x, y))).comp (x, y)
            ((hu.differentiable one_ne_zero) (x, y)).hasFDerivAt).comp_hasDerivAt x hline
          simpa [Function.comp_def] using this
        refine ((hgd.mul hφd).mul hud).congr_deriv ?_
        dsimp only [H1]; simp only [Pi.mul_apply]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((hH1_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
      linarith [hbdy1 y hy]
    exact setIntegral_eq_zero_of_forall_eq_zero hzero
  have hint2 : ∫ z in cell, H2 z = 0 := by
    rw [cell, Measure.volume_eq_prod, setIntegral_prod _ hI2]
    have hzero : ∀ x ∈ Icc (-π) π, ∫ y in Icc (-π) π, H2 (x, y) = 0 := by
      intro x hx
      have hle : (-π : ℝ) ≤ π := by linarith [pi_pos]
      rw [← MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le hle]
      have hderiv : ∀ y ∈ uIcc (-π) π,
          HasDerivAt (fun t => g (x, t) * φ (x, t) * (u (x, t)).2) (H2 (x, y)) y := by
        intro y _
        have hline : HasDerivAt (fun t : ℝ => (x, t)) (0, 1) y :=
          (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
        have hgd : HasDerivAt (fun t => g (x, t)) (fderiv ℝ g (x, y) (0, 1)) y :=
          ((hg.differentiable one_ne_zero) (x, y)).hasFDerivAt.comp_hasDerivAt y hline
        have hφd : HasDerivAt (fun t => φ (x, t)) (fderiv ℝ φ (x, y) (0, 1)) y :=
          ((hφ.differentiable one_ne_zero) (x, y)).hasFDerivAt.comp_hasDerivAt y hline
        have hud : HasDerivAt (fun t => (u (x, t)).2) ((fderiv ℝ u (x, y) (0, 1)).2) y := by
          have := ((hasFDerivAt_snd (𝕜 := ℝ) (p := u (x, y))).comp (x, y)
            ((hu.differentiable one_ne_zero) (x, y)).hasFDerivAt).comp_hasDerivAt y hline
          simpa [Function.comp_def] using this
        refine ((hgd.mul hφd).mul hud).congr_deriv ?_
        dsimp only [H2]; simp only [Pi.mul_apply]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((hH2_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
      linarith [hbdy2 x hx]
    exact setIntegral_eq_zero_of_forall_eq_zero hzero
  have hsum : ∀ z, H1 z + H2 z = φ z * fderiv ℝ g z (u z) + g z * fderiv ℝ φ z (u z) := by
    intro z
    have hbasis : ∀ (L : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ), L v = v.1 * L (1, 0) + v.2 * L (0, 1) := by
      intro L v
      have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hbasis (fderiv ℝ g z) (u z), hbasis (fderiv ℝ φ z) (u z)]
    simp only [H1, H2]
    linear_combination g z * φ z * hdiv z
  have hI_lhs : IntegrableOn (fun z => φ z * fderiv ℝ g z (u z)) cell := by
    have hc : Continuous (fun z => φ z * fderiv ℝ g z (u z)) :=
      hcont_φ.mul ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).continuous.comp
        (hcont_dg.prodMk hcont_u))
    exact hc.continuousOn.integrableOn_compact Repr.isCompact_cell
  have hI_rhs : IntegrableOn (fun z => g z * fderiv ℝ φ z (u z)) cell := by
    have hc : Continuous (fun z => g z * fderiv ℝ φ z (u z)) :=
      hcont_g.mul ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).continuous.comp
        (hcont_dφ.prodMk hcont_u))
    exact hc.continuousOn.integrableOn_compact Repr.isCompact_cell
  have htot : ∫ z in cell, (φ z * fderiv ℝ g z (u z) + g z * fderiv ℝ φ z (u z)) = 0 := by
    simp_rw [← hsum]
    rw [integral_add hI1 hI2, hint1, hint2, add_zero]
  rw [integral_add hI_lhs hI_rhs] at htot
  linarith

/-! ### 5. Parseval `L²` velocity bound (`‖𝒰 f‖₂ ≤ ‖f‖₂`) -/

lemma velOf_L2_le {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic2 f) :
    ∫ z in cell, ‖velOf f z‖ ^ 2 ≤ ∫ z in cell, f z ^ 2 := by
  obtain ⟨u, hu_sm, hu_spec⟩ := exists_velocity hf hper
  rw [velOf_eq hu_spec]
  obtain ⟨hc, hp, h10, h20, h3⟩ := hu_spec
  have hnorm : ∀ z, ‖u z‖ ^ 2 ≤ (u z).1 ^ 2 + (u z).2 ^ 2 := fun z => norm_sq_le_sq_add_sq (u z)
  have hcell_eq_Q : ∀ g : ℝ × ℝ → ℝ, Periodic2 g → Continuous g →
      ∫ z in cell, g z = ∫ z in Q, g z := by
    intro g hg_per hg_cont
    have hI : IntegrableOn g cell := hg_cont.continuousOn.integrableOn_compact Repr.isCompact_cell
    have hIQ : IntegrableOn g Q := hg_cont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
    rw [cell, Measure.volume_eq_prod, setIntegral_prod _ hI]
    rw [Q, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
    have hle1 : (-π : ℝ) ≤ π := by linarith [pi_pos]
    have hle2 : (0 : ℝ) ≤ 2 * π := by positivity
    have hinner : ∀ x, ∫ y in Icc (-π) π, g (x, y) = ∫ y in Icc (0 : ℝ) (2 * π), g (x, y) := by
      intro x
      rw [← MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc,
        ← MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le hle1, ← intervalIntegral.integral_of_le hle2]
      have hp2 : Function.Periodic (fun y => g (x, y)) (2 * π) := fun y => (hg_per x y).2
      have h1 := hp2.intervalIntegral_add_eq (-π) 0
      simpa [show (-π : ℝ) + 2 * π = π by ring] using h1
    simp_rw [hinner]
    rw [← MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc,
      ← MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le hle1, ← intervalIntegral.integral_of_le hle2]
    have hp1 : Function.Periodic (fun x => ∫ y in Icc (0 : ℝ) (2 * π), g (x, y)) (2 * π) := by
      intro x
      refine setIntegral_congr_fun measurableSet_Icc fun y _ => (hg_per x y).1
    have h2 := hp1.intervalIntegral_add_eq (-π) 0
    simpa [show (-π : ℝ) + 2 * π = π by ring] using h2
  have hsp1 : SP (fun z => (u z).1) := ⟨contDiff_fst.comp hu_sm, hp.comp Prod.fst⟩
  have hsp2 : SP (fun z => (u z).2) := ⟨contDiff_snd.comp hu_sm, hp.comp Prod.snd⟩
  have hspf : SP f := ⟨hf, hper⟩
  have hsum_u := hsp1.parseval.add hsp2.parseval
  have hpt : ∀ k : ℤ × ℤ,
      ‖fourierCoeff (fun z => ((u z).1 : ℂ)) k‖ ^ 2 +
        ‖fourierCoeff (fun z => ((u z).2 : ℂ)) k‖ ^ 2 ≤
      ‖fourierCoeff (fun z => (f z : ℂ)) k‖ ^ 2 := by
    intro k
    by_cases hk : k = 0
    · subst hk; rw [h10, h20]; simp
    · rw [(h3 k hk).1, (h3 k hk).2]
      have hkpos : 0 < (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
        by_contra hcon
        push Not at hcon
        have h1 : (k.1 : ℝ) = 0 := by nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
        have h2 : (k.2 : ℝ) = 0 := by nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
        exact hk (Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2))
      have hsq : √((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2 = (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 :=
        Real.sq_sqrt hkpos.le
      simp only [norm_mul, norm_div, Complex.norm_I, one_mul, norm_neg,
        Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      rw [mul_pow, mul_pow, div_pow, div_pow, hsq]
      have hne : (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 ≠ 0 := hkpos.ne'
      simp only [sq_abs]
      field_simp
      ring_nf; exact le_rfl
  have hN2 : N2 (fun z => (u z).1) + N2 (fun z => (u z).2) ≤ N2 f := by
    have hle := hasSum_le hpt hsum_u hspf.parseval
    rw [← mul_add] at hle
    exact le_of_mul_le_mul_left hle (by positivity : (0 : ℝ) < ((2 * π) ^ 2 : ℝ)⁻¹)
  have hI_n : IntegrableOn (fun z => ‖u z‖ ^ 2) cell :=
    (hc.norm.pow 2).continuousOn.integrableOn_compact Repr.isCompact_cell
  have hI_1 : IntegrableOn (fun z => (u z).1 ^ 2) cell :=
    ((continuous_fst.comp hc).pow 2).continuousOn.integrableOn_compact Repr.isCompact_cell
  have hI_2 : IntegrableOn (fun z => (u z).2 ^ 2) cell :=
    ((continuous_snd.comp hc).pow 2).continuousOn.integrableOn_compact Repr.isCompact_cell
  have hstep1 : ∫ z in cell, ‖u z‖ ^ 2 ≤
      (∫ z in cell, (u z).1 ^ 2) + ∫ z in cell, (u z).2 ^ 2 := by
    rw [← integral_add hI_1 hI_2]
    exact setIntegral_mono_on hI_n (hI_1.add hI_2) Repr.measurableSet_cell fun z _ => hnorm z
  rw [hcell_eq_Q (fun z => (u z).1 ^ 2) (hsp1.per.comp (· ^ 2)) (hsp1.smooth.continuous.pow 2),
    hcell_eq_Q (fun z => (u z).2 ^ 2) (hsp2.per.comp (· ^ 2)) (hsp2.smooth.continuous.pow 2)] at hstep1
  rw [hcell_eq_Q (fun z => f z ^ 2) (hper.comp (· ^ 2)) (hf.continuous.pow 2)]
  exact hstep1.trans hN2

/-! ### 6. Elementary 1D/2D integral bounds -/

/-- `∫_{a}^{b} (d + |x - x₀|)^{-(n+2)} dx ≤ 2 / d^{n+1}`. -/
lemma integral_line_inv_pow_le {d : ℝ} (hd : 0 < d) (n : ℕ) {a b : ℝ} (hab : a ≤ b) (x0 : ℝ) :
    ∫ x in Icc a b, ((d + |x - x0|) ^ (n + 2))⁻¹ ≤ 2 / d ^ (n + 1) := by
  have hcont : Continuous (fun x => ((d + |x - x0|) ^ (n + 2))⁻¹) :=
    Continuous.inv₀ ((continuous_const.add (continuous_id.sub continuous_const).abs).pow (n + 2))
      fun x => pow_ne_zero (n + 2) (add_pos_of_pos_of_nonneg hd (abs_nonneg _)).ne'
  rw [← MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hab]
  have hright : ∀ u v : ℝ, x0 ≤ u → u ≤ v →
      ∫ x in u..v, ((d + |x - x0|) ^ (n + 2))⁻¹ ≤ 1 / d ^ (n + 1) := by
    intro u v hu huv
    have heq : EqOn (fun x => ((d + |x - x0|) ^ (n + 2))⁻¹)
        (fun x => ((d + (x - x0)) ^ (n + 2))⁻¹) (uIcc u v) := by
      intro x hx
      rw [Set.uIcc_of_le huv] at hx
      dsimp only
      rw [abs_of_nonneg (by linarith [hx.1])]
    rw [intervalIntegral.integral_congr heq]
    let F : ℝ → ℝ := fun x => -(((n + 1 : ℝ) * (d + (x - x0)) ^ (n + 1))⁻¹)
    have hF : ∀ x ∈ uIcc u v, HasDerivAt F (((d + (x - x0)) ^ (n + 2))⁻¹) x := by
      intro x hx
      rw [Set.uIcc_of_le huv] at hx
      have hpos : 0 < d + (x - x0) := by linarith [hx.1]
      have h1 : HasDerivAt (fun t => d + (t - x0)) 1 x :=
        ((hasDerivAt_id x).sub_const x0).const_add d
      have h2 := h1.pow (n + 1)
      have h3 := h2.const_mul ((n + 1 : ℝ))
      have hne : (n + 1 : ℝ) * (d + (x - x0)) ^ (n + 1) ≠ 0 := by positivity
      have h4 := (h3.inv hne).neg
      refine h4.congr_deriv ?_
      simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one]
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hdx : d + (x - x0) ≠ 0 := hpos.ne'
      have hpow1 : (d + (x - x0)) ^ (n + 2) = (d + (x - x0)) ^ n * (d + (x - x0)) ^ 2 := by ring
      have hpow2 : (d + (x - x0)) ^ (n + 1) = (d + (x - x0)) ^ n * (d + (x - x0)) := by ring
      field_simp
      rw [hpow1, hpow2]
      ring
    have hint : IntervalIntegrable (fun x => ((d + (x - x0)) ^ (n + 2))⁻¹) volume u v := by
      refine ContinuousOn.intervalIntegrable ?_
      intro x hx
      rw [Set.uIcc_of_le huv] at hx
      have hne : (d + (x - x0)) ^ (n + 2) ≠ 0 := pow_ne_zero (n + 2) (by linarith [hx.1])
      exact ((continuousAt_const.add (continuousAt_id.sub continuousAt_const)).pow (n + 2)).inv₀ hne
        |>.continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    have hFv : F v ≤ 0 := by
      simp only [F, neg_nonpos, inv_nonneg]
      have : 0 ≤ d + (v - x0) := by linarith
      positivity
    have hFu : -F u ≤ 1 / d ^ (n + 1) := by
      simp only [F, neg_neg, one_div]
      refine inv_anti₀ (pow_pos hd _) ?_
      have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : d ^ (n + 1) ≤ (d + (u - x0)) ^ (n + 1) := by gcongr; linarith
      calc d ^ (n + 1) = 1 * d ^ (n + 1) := (one_mul _).symm
        _ ≤ (n + 1 : ℝ) * (d + (u - x0)) ^ (n + 1) := by gcongr
    linarith
  have hleft : ∀ u v : ℝ, u ≤ v → v ≤ x0 →
      ∫ x in u..v, ((d + |x - x0|) ^ (n + 2))⁻¹ ≤ 1 / d ^ (n + 1) := by
    intro u v huv hv
    have h1 := hright (2 * x0 - v) (2 * x0 - u) (by linarith) (by linarith)
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun x => ((d + |x - x0|) ^ (n + 2))⁻¹) (2 * x0) (a := u) (b := v)
    have heq : (fun x => ((d + |2 * x0 - x - x0|) ^ (n + 2))⁻¹) =
        fun x => ((d + |x - x0|) ^ (n + 2))⁻¹ := by
      funext x
      have : 2 * x0 - x - x0 = -(x - x0) := by ring
      rw [this, abs_neg]
    rw [heq] at hsub
    linarith
  rcases le_total x0 a with hxa | hax
  · exact (hright a b hxa hab).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  rcases le_total b x0 with hbx | hxb
  · exact (hleft a b hab hbx).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable a x0) (hcont.intervalIntegrable x0 b)]
  calc (∫ x in a..x0, ((d + |x - x0|) ^ (n + 2))⁻¹) + ∫ x in x0..b, ((d + |x - x0|) ^ (n + 2))⁻¹
      ≤ 1 / d ^ (n + 1) + 1 / d ^ (n + 1) := add_le_add (hleft a x0 hax le_rfl) (hright x0 b le_rfl hxb)
    _ = 2 / d ^ (n + 1) := by ring

/-- `∫_{‖z‖ ≤ r} ‖z‖⁻¹ dz ≤ 8 r` (sup-norm ball, no polar coordinates!). -/
lemma integral_inv_norm_sqr_le {r : ℝ} (hr : 0 < r) :
    ∫ z in sqr r, ‖z‖⁻¹ ≤ 8 * r := by
  have hsqr_eq : sqr r = Icc (-r) r ×ˢ Icc (-r) r := by
    ext ⟨x, y⟩; simp only [sqr, mem_ofPred_eq, mem_prod, mem_Icc, abs_le]
  have hsqr_meas : MeasurableSet (sqr r) := by
    rw [hsqr_eq]; exact measurableSet_Icc.prod measurableSet_Icc
  let A : Set (ℝ × ℝ) := {z ∈ sqr r | |z.2| ≤ |z.1|}
  let B : Set (ℝ × ℝ) := {z ∈ sqr r | |z.1| ≤ |z.2|}
  have hA_meas : MeasurableSet A :=
    hsqr_meas.inter (measurableSet_le continuous_snd.abs.measurable continuous_fst.abs.measurable)
  have hB_meas : MeasurableSet B :=
    hsqr_meas.inter (measurableSet_le continuous_fst.abs.measurable continuous_snd.abs.measurable)
  have hsub : sqr r ⊆ A ∪ B := by
    intro z hz
    rcases le_total |z.2| |z.1| with h | h
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h⟩
  have hA_sub : A ⊆ sqr r := fun _ hz => hz.1
  have hB_sub : B ⊆ sqr r := fun _ hz => hz.1
  have hAe : ∀ z ∈ A, ‖z‖⁻¹ = |z.1|⁻¹ := fun z hz => by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_eq_left hz.2]
  have hA_ind_int : Integrable (A.indicator fun z : ℝ × ℝ => |z.1|⁻¹) := by
    rw [Measure.volume_eq_prod, integrable_prod_iff]
    · constructor
      · have hae : ∀ᵐ x : ℝ ∂volume, x ≠ 0 :=
          measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0)
        filter_upwards [hae] with x hx
        have hsub' : {y : ℝ | (x, y) ∈ A} ⊆ Icc (-r) r := fun y hy => abs_le.mp hy.1.2
        have hdom : Integrable ((Icc (-r) r).indicator fun _ : ℝ => |x|⁻¹) :=
          (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
        refine Integrable.mono' hdom ?_ ?_
        · exact ((continuous_fst.abs.measurable.inv.indicator hA_meas).comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        · filter_upwards with y
          by_cases hy : (x, y) ∈ A
          · have hyI : y ∈ Icc (-r) r := hsub' hy
            simp [Set.indicator_of_mem hy, Set.indicator_of_mem hyI]
          · simp [Set.indicator_of_notMem hy]
            by_cases hyI : y ∈ Icc (-r) r <;> simp [hyI]
      · refine Integrable.mono'
          (g := (Icc (-r) r).indicator fun _ => (2 : ℝ))
          ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
          ((continuous_fst.abs.measurable.inv.indicator hA_meas).aestronglyMeasurable.norm.integral_prod_right')
          ?_
        have hae : ∀ᵐ x : ℝ ∂volume, x ≠ 0 :=
          measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0)
        filter_upwards [hae] with x hx
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        by_cases hxI : x ∈ Icc (-r) r
        · rw [Set.indicator_of_mem hxI]
          have hle : ∫ y, ‖A.indicator (fun z : ℝ × ℝ => |z.1|⁻¹) (x, y)‖ ≤
              ∫ _y in Icc (-|x|) |x|, |x|⁻¹ := by
            rw [← MeasureTheory.integral_indicator measurableSet_Icc]
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
              (Filter.Eventually.of_forall fun y => ?_)
            by_cases hy : (x, y) ∈ A
            · have hyx : y ∈ Icc (-|x|) |x| := abs_le.mp hy.2
              simp [Set.indicator_of_mem hy, Set.indicator_of_mem hyx]
            · simp [Set.indicator_of_notMem hy]
              by_cases hyx : y ∈ Icc (-|x|) |x| <;> simp [hyx]
          refine hle.trans ?_
          rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith [abs_nonneg x]), smul_eq_mul]
          have hxpos : 0 < |x| := abs_pos.mpr hx
          have : (|x| - -|x|) * |x|⁻¹ = 2 := by field_simp; ring
          linarith
        · rw [Set.indicator_of_notMem hxI]
          have hzero : ∀ y, A.indicator (fun z : ℝ × ℝ => |z.1|⁻¹) (x, y) = 0 := fun y =>
            Set.indicator_of_notMem (fun (hy : (x, y) ∈ A) => hxI (abs_le.mp hy.1.1)) _
          simp [hzero]
    · exact (continuous_fst.abs.measurable.inv.indicator hA_meas).aestronglyMeasurable
  have hA_int : IntegrableOn (fun z : ℝ × ℝ => ‖z‖⁻¹) A := by
    have h1 : IntegrableOn (fun z : ℝ × ℝ => |z.1|⁻¹) A :=
      (MeasureTheory.integrable_indicator_iff hA_meas).mp hA_ind_int
    exact h1.congr_fun (fun z hz => (hAe z hz).symm) hA_meas
  have hB_int : IntegrableOn (fun z : ℝ × ℝ => ‖z‖⁻¹) B := by
    have hmp := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    have hBA : Prod.swap ⁻¹' A = B := by ext ⟨x, y⟩; simp [A, B, sqr, and_comm]
    have h1 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding
      (f := fun z : ℝ × ℝ => ‖z‖⁻¹) (s := A)).mpr (by rwa [Measure.volume_eq_prod] at hA_int)
    rw [hBA, ← Measure.volume_eq_prod] at h1
    exact h1.congr_fun (fun z _ => by simp [Prod.norm_def, max_comm]) hB_meas
  have hI_sqr : IntegrableOn (fun z : ℝ × ℝ => ‖z‖⁻¹) (sqr r) :=
    (hA_int.union hB_int).mono_set hsub
  have hA_le : ∫ z in A, ‖z‖⁻¹ ≤ 4 * r := by
    rw [setIntegral_congr_fun hA_meas hAe, ← MeasureTheory.integral_indicator hA_meas]
    rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
    have hle : ∫ x, (∫ y, A.indicator (fun z : ℝ × ℝ => |z.1|⁻¹) (x, y)) ≤
        ∫ _x in Icc (-r) r, (2 : ℝ) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Icc]
      refine integral_mono_ae (by
          have h' : Integrable (A.indicator fun z : ℝ × ℝ => |z.1|⁻¹) (volume.prod volume) := by
            rwa [← Measure.volume_eq_prod]
          exact h'.integral_prod_left)
        ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc) ?_
      have hae : ∀ᵐ x : ℝ ∂volume, x ≠ 0 :=
        measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0)
      filter_upwards [hae] with x hx
      by_cases hxI : x ∈ Icc (-r) r
      · rw [Set.indicator_of_mem hxI]
        have h1 : ∫ y, A.indicator (fun z : ℝ × ℝ => |z.1|⁻¹) (x, y) ≤
            ∫ _y in Icc (-|x|) |x|, |x|⁻¹ := by
          rw [← MeasureTheory.integral_indicator measurableSet_Icc]
          refine integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun y => by
              by_cases hy : (x, y) ∈ A <;> simp [hy])
            ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
            (Filter.Eventually.of_forall fun y => ?_)
          by_cases hy : (x, y) ∈ A
          · have hyx : y ∈ Icc (-|x|) |x| := abs_le.mp hy.2
            simp [Set.indicator_of_mem hy, Set.indicator_of_mem hyx]
          · simp [Set.indicator_of_notMem hy]
            by_cases hyx : y ∈ Icc (-|x|) |x| <;> simp [hyx]
        refine h1.trans ?_
        rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith [abs_nonneg x]), smul_eq_mul]
        have hxpos : 0 < |x| := abs_pos.mpr hx
        have : (|x| - -|x|) * |x|⁻¹ = 2 := by field_simp; ring
        linarith
      · rw [Set.indicator_of_notMem hxI]
        have hzero : ∀ y, A.indicator (fun z : ℝ × ℝ => |z.1|⁻¹) (x, y) = 0 := fun y =>
          Set.indicator_of_notMem (fun (hy : (x, y) ∈ A) => hxI (abs_le.mp hy.1.1)) _
        simp [hzero]
    refine hle.trans ?_
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    linarith
  have hB_le : ∫ z in B, ‖z‖⁻¹ ≤ 4 * r := by
    have hmp := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    have hBA : Prod.swap ⁻¹' A = B := by ext ⟨x, y⟩; simp [A, B, sqr, and_comm]
    have heq := hmp.setIntegral_preimage_emb
      (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding
      (fun z : ℝ × ℝ => ‖z‖⁻¹) A
    rw [hBA, ← Measure.volume_eq_prod] at heq
    have hcongr : ∫ z in B, ‖z.swap‖⁻¹ = ∫ z in B, ‖z‖⁻¹ :=
      setIntegral_congr_fun hB_meas fun z _ => by simp [Prod.norm_def, max_comm]
    rw [← hcongr, heq]
    exact hA_le
  have hunion : ∫ z in A ∪ B, ‖z‖⁻¹ ≤ (∫ z in A, ‖z‖⁻¹) + ∫ z in B, ‖z‖⁻¹ := by
    rw [← MeasureTheory.integral_indicator (hA_meas.union hB_meas),
      ← MeasureTheory.integral_indicator hA_meas, ← MeasureTheory.integral_indicator hB_meas,
      ← integral_add ((MeasureTheory.integrable_indicator_iff hA_meas).mpr hA_int)
        ((MeasureTheory.integrable_indicator_iff hB_meas).mpr hB_int)]
    refine integral_mono ((MeasureTheory.integrable_indicator_iff (hA_meas.union hB_meas)).mpr (hA_int.union hB_int))
      (((MeasureTheory.integrable_indicator_iff hA_meas).mpr hA_int).add
        ((MeasureTheory.integrable_indicator_iff hB_meas).mpr hB_int)) fun z => ?_
    by_cases h1 : z ∈ A <;> by_cases h2 : z ∈ B <;> simp [h1, h2]
  calc ∫ z in sqr r, ‖z‖⁻¹ ≤ ∫ z in A ∪ B, ‖z‖⁻¹ :=
        setIntegral_mono_set (hA_int.union hB_int)
          (Filter.Eventually.of_forall fun _ => by positivity)
          (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub]; simp))
    _ ≤ (∫ z in A, ‖z‖⁻¹) + ∫ z in B, ‖z‖⁻¹ := hunion
    _ ≤ 4 * r + 4 * r := add_le_add hA_le hB_le
    _ = 8 * r := by ring

end Local

end SQG
