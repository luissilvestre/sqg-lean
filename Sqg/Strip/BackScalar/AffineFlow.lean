/-
Explicit affine flow `Φ_aff(t)` removing `𝒜 = ∂_t + (2 χ X + b_* Y) ∂_X`,
`OldHyp` coefficient bounds/continuity on `[0, T]`, and global `C^∞` / `L²` / joint-continuity
properties of the truncated field `cutField ϱ ρ (V t)`.

Imports only `BackScalarCore` and `Mollify` (keeps `.trace` tiny).
-/
import Sqg.Strip.Finish.BackScalarCore
import Sqg.Strip.Finish.Mollify

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.BackScalar

/-! ### Exact definitions matching `Sqg/Strip/Finish.lean` (definitionally equal by `rfl`) -/

/-- `u ∈ C^k(ℝ²)` and its derivatives of order at most `k` have `L²(ℝ²)` norm at most `A`.
Definitionally identical to `SQG.HkPlaneLe` in `Sqg/Strip/Finish.lean`. -/
def HkPlaneLe (k : ℕ) (u : ℝ × ℝ → ℝ) (A : ℝ) : Prop :=
  ContDiff ℝ k u ∧ ∀ i ≤ k, Integrable (fun z => ‖iteratedFDeriv ℝ i u z‖ ^ 2) ∧
    ∫ z, ‖iteratedFDeriv ℝ i u z‖ ^ 2 ≤ A ^ 2

/-- The field `V¹`: `V₁` multiplied by `ϱ(X/ρ) ϱ(Y/ρ)` and extended by zero.
Definitionally identical to `SQG.cutField` in `Sqg/Strip/Finish.lean`. -/
def cutField (ϱ : GevreyBump) (ρ : ℝ) (V : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  open Classical in
  if p ∈ sqr ρ then (ϱ.toFun (p.1 / ρ) * ϱ.toFun (p.2 / ρ)) • V p else 0

/-! ### Part 1: Continuity and bounds on `Frame.chi` and `Frame.bStar` from `OldHyp` -/

lemma continuousOn_mat_entry {T : ℝ} {M : ℝ → Mat2} (hM : ContinuousOn M (Icc 0 T))
    (i j : Fin 2) : ContinuousOn (fun t => M t i j) (Icc 0 T) := by
  have h1 : Continuous (fun A : Mat2 => A i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact h1.comp_continuousOn hM

lemma continuousOn_flow_entry {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) (i j : Fin 2) :
    ContinuousOn (fun t => F t i j) (Icc 0 lv.T) :=
  fun _ ht => (hold.flow.entry ht i j).continuousWithinAt

lemma frame_bStar_formula {M F : ℝ → Mat2} {t : ℝ} (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) :
    Frame.bStar M F t =
      ((F t 0 0 * (-(M t 0 0 * F t 1 0) + M t 0 1 * F t 0 0) +
        F t 1 0 * (-(M t 1 0 * F t 1 0) + M t 1 1 * F t 0 0)) +
       (-F t 1 0 * (M t 0 0 * F t 0 0 + M t 0 1 * F t 1 0) +
        F t 0 0 * (M t 1 0 * F t 0 0 + M t 1 1 * F t 1 0))) / (F t 0 0 ^ 2 + F t 1 0 ^ 2) := by
  have hg : 0 < Frame.g F t := Frame.g_pos hpos
  have h2 : Frame.g F t ^ 2 = F t 0 0 ^ 2 + F t 1 0 ^ 2 := Frame.g_sq F t
  rw [Frame.bStar_eq]
  simp only [Frame.m12, Frame.om, Frame.e, Frame.ePerp, dotProduct, Matrix.mulVec,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← h2]
  field_simp [hg.ne']

lemma continuousOn_frame_chi {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) :
    ContinuousOn (Frame.chi M F) (Icc 0 lv.T) := by
  have hcongr : EqOn (Frame.chi M F)
      (fun t => (F t 0 0 * (M t 0 0 * F t 0 0 + M t 0 1 * F t 1 0) +
          F t 1 0 * (M t 1 0 * F t 0 0 + M t 1 1 * F t 1 0)) / (F t 0 0 ^ 2 + F t 1 0 ^ 2))
      (Icc 0 lv.T) := by
    intro t ht
    rw [Frame.chi_eq M (hold.flow.pos hold.trace ht)]
    unfold Stretch.chiR; ring
  refine ContinuousOn.congr ?_ hcongr
  have hM00 := continuousOn_mat_entry hold.cont 0 0
  have hM01 := continuousOn_mat_entry hold.cont 0 1
  have hM10 := continuousOn_mat_entry hold.cont 1 0
  have hM11 := continuousOn_mat_entry hold.cont 1 1
  have hF00 := continuousOn_flow_entry hold 0 0
  have hF10 := continuousOn_flow_entry hold 1 0
  refine ((hF00.mul ((hM00.mul hF00).add (hM01.mul hF10))).add
    (hF10.mul ((hM10.mul hF00).add (hM11.mul hF10)))).div
    ((hF00.pow 2).add (hF10.pow 2)) fun t ht => (hold.flow.pos hold.trace ht).ne'

lemma continuousOn_frame_bStar {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) :
    ContinuousOn (Frame.bStar M F) (Icc 0 lv.T) := by
  have hcongr : EqOn (Frame.bStar M F)
      (fun t =>
        ((F t 0 0 * (-(M t 0 0 * F t 1 0) + M t 0 1 * F t 0 0) +
          F t 1 0 * (-(M t 1 0 * F t 1 0) + M t 1 1 * F t 0 0)) +
         (-F t 1 0 * (M t 0 0 * F t 0 0 + M t 0 1 * F t 1 0) +
          F t 0 0 * (M t 1 0 * F t 0 0 + M t 1 1 * F t 1 0))) / (F t 0 0 ^ 2 + F t 1 0 ^ 2))
      (Icc 0 lv.T) :=
    fun t ht => frame_bStar_formula (hold.flow.pos hold.trace ht)
  refine ContinuousOn.congr ?_ hcongr
  have hM00 := continuousOn_mat_entry hold.cont 0 0
  have hM01 := continuousOn_mat_entry hold.cont 0 1
  have hM10 := continuousOn_mat_entry hold.cont 1 0
  have hM11 := continuousOn_mat_entry hold.cont 1 1
  have hF00 := continuousOn_flow_entry hold 0 0
  have hF10 := continuousOn_flow_entry hold 1 0
  have hnum : ContinuousOn (fun t =>
      (F t 0 0 * (-(M t 0 0 * F t 1 0) + M t 0 1 * F t 0 0) +
       F t 1 0 * (-(M t 1 0 * F t 1 0) + M t 1 1 * F t 0 0)) +
      (-F t 1 0 * (M t 0 0 * F t 0 0 + M t 0 1 * F t 1 0) +
       F t 0 0 * (M t 1 0 * F t 0 0 + M t 1 1 * F t 1 0))) (Icc 0 lv.T) := by
    fun_prop (disch := assumption)
  exact hnum.div ((hF00.pow 2).add (hF10.pow 2)) fun t ht => (hold.flow.pos hold.trace ht).ne'

lemma abs_frame_chi_le {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) {t : ℝ} (ht : t ∈ Icc 0 lv.T) :
    |Frame.chi M F t| ≤ 2 * K.C * lv.Hp := by
  have hpos := hold.flow.pos hold.trace ht
  rw [Frame.chi_eq M hpos]
  unfold Stretch.chiR
  set x := F t 0 0
  set y := F t 1 0
  set C := frob (M t)
  have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
  have h00 : |M t 0 0| ≤ C := abs_entry_le_frob (M t) 0 0
  have h01 : |M t 0 1| ≤ C := abs_entry_le_frob (M t) 0 1
  have h10 : |M t 1 0| ≤ C := abs_entry_le_frob (M t) 1 0
  have h11 : |M t 1 1| ≤ C := abs_entry_le_frob (M t) 1 1
  have hnum : |x * (M t 0 0 * x + M t 0 1 * y) + y * (M t 1 0 * x + M t 1 1 * y)| ≤
      2 * C * (x ^ 2 + y ^ 2) := by
    have hrew : x * (M t 0 0 * x + M t 0 1 * y) + y * (M t 1 0 * x + M t 1 1 * y) =
        M t 0 0 * x ^ 2 + (M t 0 1 + M t 1 0) * (x * y) + M t 1 1 * y ^ 2 := by ring
    rw [hrew]
    have h1 : |M t 0 0 * x ^ 2| ≤ C * x ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
      exact mul_le_mul_of_nonneg_right h00 (sq_nonneg x)
    have h2 : |M t 1 1 * y ^ 2| ≤ C * y ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
      exact mul_le_mul_of_nonneg_right h11 (sq_nonneg y)
    have hxy : 2 * |x * y| ≤ x ^ 2 + y ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
    have h3 : |(M t 0 1 + M t 1 0) * (x * y)| ≤ C * (x ^ 2 + y ^ 2) := by
      rw [abs_mul]
      have hsum : |M t 0 1 + M t 1 0| ≤ 2 * C := by
        linarith [abs_add_le (M t 0 1) (M t 1 0)]
      calc |M t 0 1 + M t 1 0| * |x * y| ≤ (2 * C) * |x * y| :=
            mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
        _ = C * (2 * |x * y|) := by ring
        _ ≤ C * (x ^ 2 + y ^ 2) := mul_le_mul_of_nonneg_left hxy hC_nn
    have htri := (abs_add_le (M t 0 0 * x ^ 2 + (M t 0 1 + M t 1 0) * (x * y)) (M t 1 1 * y ^ 2)).trans
      (add_le_add (abs_add_le (M t 0 0 * x ^ 2) ((M t 0 1 + M t 1 0) * (x * y))) le_rfl)
    linarith
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc |x * (M t 0 0 * x + M t 0 1 * y) + y * (M t 1 0 * x + M t 1 1 * y)|
      ≤ 2 * C * (x ^ 2 + y ^ 2) := hnum
    _ ≤ 2 * (K.C * lv.Hp) * (x ^ 2 + y ^ 2) := by
        have hb := hold.bound t ht
        nlinarith
    _ = 2 * K.C * lv.Hp * (x ^ 2 + y ^ 2) := by ring

lemma abs_frame_bStar_le {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) {t : ℝ} (ht : t ∈ Icc 0 lv.T) :
    |Frame.bStar M F t| ≤ 2 * K.C * lv.Hp := by
  have hpos := hold.flow.pos hold.trace ht
  rw [frame_bStar_formula hpos]
  set x := F t 0 0
  set y := F t 1 0
  set C := frob (M t)
  have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
  have h00 : |M t 0 0| ≤ C := abs_entry_le_frob (M t) 0 0
  have h01 : |M t 0 1| ≤ C := abs_entry_le_frob (M t) 0 1
  have h10 : |M t 1 0| ≤ C := abs_entry_le_frob (M t) 1 0
  have h11 : |M t 1 1| ≤ C := abs_entry_le_frob (M t) 1 1
  have hnum : |(x * (-(M t 0 0 * y) + M t 0 1 * x) + y * (-(M t 1 0 * y) + M t 1 1 * x)) +
      (-y * (M t 0 0 * x + M t 0 1 * y) + x * (M t 1 0 * x + M t 1 1 * y))| ≤
      2 * C * (x ^ 2 + y ^ 2) := by
    have hrew : (x * (-(M t 0 0 * y) + M t 0 1 * x) + y * (-(M t 1 0 * y) + M t 1 1 * x)) +
        (-y * (M t 0 0 * x + M t 0 1 * y) + x * (M t 1 0 * x + M t 1 1 * y)) =
        (M t 0 1 + M t 1 0) * (x ^ 2 - y ^ 2) + 2 * (M t 1 1 - M t 0 0) * (x * y) := by ring
    rw [hrew]
    have hdiff_le : |x ^ 2 - y ^ 2| ≤ x ^ 2 + y ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
    have hxy : 2 * |x * y| ≤ x ^ 2 + y ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
    have h1 : |(M t 0 1 + M t 1 0) * (x ^ 2 - y ^ 2)| ≤ 2 * C * (x ^ 2 + y ^ 2) := by
      rw [abs_mul]
      have hs : |M t 0 1 + M t 1 0| ≤ 2 * C := by linarith [abs_add_le (M t 0 1) (M t 1 0)]
      exact mul_le_mul hs hdiff_le (abs_nonneg _) (by positivity)
    -- Wait: sharper bound using Cauchy-Schwarz: `|(M 01 + M 10)(x²-y²) + 2(M 11 - M 00)(xy)| ≤ 2 C (x² + y²)`!
    -- Even easier: `|bStar| = |m12 + om| ≤ |e · M e⊥| + |e⊥ · M e| ≤ 2 ‖M‖_op ≤ 2 frob M`!
    -- Directly: `|a (x²-y²) + b (2xy)| ≤ √(a² + b²) √((x²-y²)² + (2xy)²) = √(a² + b²) (x² + y²)`!
    set a := M t 0 1 + M t 1 0
    set b := M t 1 1 - M t 0 0
    have hcs : (a * (x ^ 2 - y ^ 2) + 2 * b * (x * y)) ^ 2 ≤ (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) ^ 2 := by
      have hid : (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) ^ 2 - (a * (x ^ 2 - y ^ 2) + 2 * b * (x * y)) ^ 2 =
          (a * (2 * x * y) - b * (x ^ 2 - y ^ 2)) ^ 2 := by ring
      nlinarith [sq_nonneg (a * (2 * x * y) - b * (x ^ 2 - y ^ 2))]
    have hab : a ^ 2 + b ^ 2 ≤ 4 * C ^ 2 := by
      have hCsq : C ^ 2 = M t 0 0 ^ 2 + M t 0 1 ^ 2 + M t 1 0 ^ 2 + M t 1 1 ^ 2 :=
        Real.sq_sqrt (by positivity)
      dsimp only [a, b]
      nlinarith [sq_nonneg (M t 0 1 - M t 1 0), sq_nonneg (M t 1 1 + M t 0 0)]
    have hsq : (a * (x ^ 2 - y ^ 2) + 2 * b * (x * y)) ^ 2 ≤ (2 * C * (x ^ 2 + y ^ 2)) ^ 2 := by
      calc (a * (x ^ 2 - y ^ 2) + 2 * b * (x * y)) ^ 2
          ≤ (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) ^ 2 := hcs
        _ ≤ (4 * C ^ 2) * (x ^ 2 + y ^ 2) ^ 2 := mul_le_mul_of_nonneg_right hab (sq_nonneg _)
        _ = (2 * C * (x ^ 2 + y ^ 2)) ^ 2 := by ring
    exact abs_le_of_sq_le_sq hsq (by positivity)
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have hb := hold.bound t ht
  calc |(x * (-(M t 0 0 * y) + M t 0 1 * x) + y * (-(M t 1 0 * y) + M t 1 1 * x)) +
        (-y * (M t 0 0 * x + M t 0 1 * y) + x * (M t 1 0 * x + M t 1 1 * y))|
      ≤ 2 * C * (x ^ 2 + y ^ 2) := hnum
    _ ≤ 2 * (K.C * lv.Hp) * (x ^ 2 + y ^ 2) := by nlinarith
    _ = 2 * K.C * lv.Hp * (x ^ 2 + y ^ 2) := by ring

/-! ### Part 2: Explicit invertible affine flow `Φ_aff(t)` removing `𝒜` -/

/-- The integrated shear coefficient `β(t) = ∫_0^t g(s)⁻² b_*(s) ds`. -/
def betaAff (M F : ℝ → Mat2) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, (Frame.g F s ^ 2)⁻¹ * Frame.bStar M F s

/-- The linear affine flow map `Φ_aff(t) (x, y) = (g(t)² (x + β(t) y), y)` as a CLM. -/
def phiAffCLM (M F : ℝ → Mat2) (t : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (Frame.g F t ^ 2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (Frame.g F t ^ 2 * betaAff M F t) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The inverse linear affine flow map `Φ_aff(t)⁻¹ (X, Y) = (g(t)⁻² X - β(t) Y, Y)` as a CLM. -/
def phiAffInvCLM (M F : ℝ → Mat2) (t : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((Frame.g F t ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ -
    betaAff M F t • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The linear vector field `L_aff(t) (X, Y) = (2 χ(t) X + b_*(t) Y, 0)` as a CLM. -/
def affFieldCLM (M F : ℝ → Mat2) (t : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((2 * Frame.chi M F t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    Frame.bStar M F t • ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0

@[simp] lemma phiAffCLM_apply (M F : ℝ → Mat2) (t : ℝ) (q : ℝ × ℝ) :
    phiAffCLM M F t q = (Frame.g F t ^ 2 * q.1 + Frame.g F t ^ 2 * betaAff M F t * q.2, q.2) := by
  simp [phiAffCLM]

@[simp] lemma phiAffInvCLM_apply (M F : ℝ → Mat2) (t : ℝ) (p : ℝ × ℝ) :
    phiAffInvCLM M F t p = ((Frame.g F t ^ 2)⁻¹ * p.1 - betaAff M F t * p.2, p.2) := by
  simp [phiAffInvCLM]

@[simp] lemma affFieldCLM_apply (M F : ℝ → Mat2) (t : ℝ) (p : ℝ × ℝ) :
    affFieldCLM M F t p = (2 * Frame.chi M F t * p.1 + Frame.bStar M F t * p.2, 0) := by
  simp [affFieldCLM]

lemma phiAffCLM_phiAffInvCLM {M F : ℝ → Mat2} {t : ℝ} (hg : Frame.g F t ≠ 0) (p : ℝ × ℝ) :
    phiAffCLM M F t (phiAffInvCLM M F t p) = p := by
  ext <;> simp [phiAffCLM_apply, phiAffInvCLM_apply]
  have hg2 : Frame.g F t ^ 2 ≠ 0 := pow_ne_zero 2 hg
  field_simp [hg2]; ring

lemma phiAffInvCLM_phiAffCLM {M F : ℝ → Mat2} {t : ℝ} (hg : Frame.g F t ≠ 0) (q : ℝ × ℝ) :
    phiAffInvCLM M F t (phiAffCLM M F t q) = q := by
  ext <;> simp [phiAffCLM_apply, phiAffInvCLM_apply]
  have hg2 : Frame.g F t ^ 2 ≠ 0 := pow_ne_zero 2 hg
  field_simp [hg2]; ring

lemma hasDerivWithinAt_g_sq {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) {t : ℝ} (ht : t ∈ Icc 0 lv.T) :
    HasDerivWithinAt (fun s => Frame.g F s ^ 2)
      (2 * Frame.chi M F t * Frame.g F t ^ 2) (Icc 0 lv.T) t := by
  have hpos_sq : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2 := hold.flow.pos hold.trace ht
  have h00 := hold.flow.entry ht 0 0
  have h10 := hold.flow.entry ht 1 0
  have hsq_deriv : HasDerivWithinAt (fun s => F s 0 0 ^ 2 + F s 1 0 ^ 2)
      (2 * F t 0 0 * (M t 0 0 * F t 0 0 + M t 0 1 * F t 1 0) +
       2 * F t 1 0 * (M t 1 0 * F t 0 0 + M t 1 1 * F t 1 0)) (Icc 0 lv.T) t := by
    have h1 := h00.pow 2
    have h2 := h10.pow 2
    convert h1.add h2 using 1; ring
  have hchi_eq : 2 * F t 0 0 * (M t 0 0 * F t 0 0 + M t 0 1 * F t 1 0) +
      2 * F t 1 0 * (M t 1 0 * F t 0 0 + M t 1 1 * F t 1 0) =
      2 * Frame.chi M F t * Frame.g F t ^ 2 := by
    rw [Frame.chi_eq M hpos_sq, Frame.g_sq]
    unfold Stretch.chiR; field_simp [hpos_sq.ne']
  have heq : (fun s => Frame.g F s ^ 2) = fun s => F s 0 0 ^ 2 + F s 1 0 ^ 2 :=
    funext fun s => Frame.g_sq F s
  rw [heq, ← hchi_eq]
  exact hsq_deriv

lemma continuousOn_betaAff {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) (hT : 0 ≤ lv.T) :
    ContinuousOn (betaAff M F) (Icc 0 lv.T) := by
  have hf : ContinuousOn (fun s => (Frame.g F s ^ 2)⁻¹ * Frame.bStar M F s) (Icc 0 lv.T) :=
    (((SQG.FinishAux.continuousOn_frame_g hold).pow 2).inv₀ fun t ht =>
      pow_ne_zero 2 (hold.flow.g_pos hold.trace ht).ne').mul (continuousOn_frame_bStar hold)
  have hint : IntegrableOn (fun s => (Frame.g F s ^ 2)⁻¹ * Frame.bStar M F s)
      (uIcc 0 lv.T) volume := by
    rw [uIcc_of_le hT]; exact hf.integrableOn_Icc
  have h := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := lv.T) hint
  rwa [uIcc_of_le hT] at h

lemma hasDerivWithinAt_betaAff {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) (hT : 0 < lv.T) {t : ℝ} (ht : t ∈ Icc 0 lv.T) :
    HasDerivWithinAt (betaAff M F) ((Frame.g F t ^ 2)⁻¹ * Frame.bStar M F t) (Icc 0 lv.T) t := by
  set f : ℝ → ℝ := fun s => (Frame.g F s ^ 2)⁻¹ * Frame.bStar M F s
  have hf : ContinuousOn f (Icc 0 lv.T) :=
    (((SQG.FinishAux.continuousOn_frame_g hold).pow 2).inv₀ fun s hs =>
      pow_ne_zero 2 (hold.flow.g_pos hold.trace hs).ne').mul (continuousOn_frame_bStar hold)
  -- Continuously extend `f` to `ℝ` via `projIcc 0 lv.T hT.le`
  set fext : ℝ → ℝ := fun s => f (projIcc 0 lv.T hT.le s)
  have hfext : Continuous fext :=
    hf.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      (fun s => (projIcc 0 lv.T hT.le s).2)
  have hd_ext : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, fext s) (fext t) t :=
    intervalIntegral.integral_hasDerivAt_right (hfext.intervalIntegrable 0 t)
      (hfext.stronglyMeasurableAtFilter _ _) hfext.continuousAt
  have hval : fext t = f t := by
    dsimp only [fext]; rw [projIcc_of_mem hT.le ht]
  rw [hval] at hd_ext
  refine hd_ext.hasDerivWithinAt.congr (fun u hu => ?_) ?_
  · refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hu.1] at hs
    dsimp only [fext]; rw [projIcc_of_mem hT.le ⟨hs.1, hs.2.trans hu.2⟩]
  · refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    dsimp only [fext]; rw [projIcc_of_mem hT.le ⟨hs.1, hs.2.trans ht.2⟩]

/-- Exact ODE of the affine flow: `d/dt (Φ_aff(t) q) = L_aff(t) (Φ_aff(t) q)` on `[0, T]`. -/
lemma hasDerivWithinAt_phiAff {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) (hT : 0 < lv.T) {t : ℝ} (ht : t ∈ Icc 0 lv.T) (q : ℝ × ℝ) :
    HasDerivWithinAt (fun s => phiAffCLM M F s q)
      (affFieldCLM M F t (phiAffCLM M F t q)) (Icc 0 lv.T) t := by
  have hg2 := hasDerivWithinAt_g_sq hold ht
  have hbeta := hasDerivWithinAt_betaAff hold hT ht
  have hgt_ne : Frame.g F t ^ 2 ≠ 0 := pow_ne_zero 2 (hold.flow.g_pos hold.trace ht).ne'
  have h1 : HasDerivWithinAt (fun s => Frame.g F s ^ 2 * q.1)
      (2 * Frame.chi M F t * Frame.g F t ^ 2 * q.1) (Icc 0 lv.T) t := hg2.mul_const q.1
  have h2 : HasDerivWithinAt (fun s => Frame.g F s ^ 2 * betaAff M F s * q.2)
      ((2 * Frame.chi M F t * Frame.g F t ^ 2 * betaAff M F t +
        Frame.g F t ^ 2 * ((Frame.g F t ^ 2)⁻¹ * Frame.bStar M F t)) * q.2) (Icc 0 lv.T) t :=
    (hg2.mul hbeta).mul_const q.2
  have hfst := h1.add h2
  have hsnd : HasDerivWithinAt (fun _ : ℝ => q.2) 0 (Icc 0 lv.T) t := hasDerivWithinAt_const t _ q.2
  have hprod := hfst.prodMk hsnd
  have hfun : (fun s => phiAffCLM M F s q) =
      fun s => (Frame.g F s ^ 2 * q.1 + Frame.g F s ^ 2 * betaAff M F s * q.2, q.2) :=
    funext fun s => phiAffCLM_apply M F s q
  have hder : (2 * Frame.chi M F t * Frame.g F t ^ 2 * q.1 +
      (2 * Frame.chi M F t * Frame.g F t ^ 2 * betaAff M F t +
        Frame.g F t ^ 2 * ((Frame.g F t ^ 2)⁻¹ * Frame.bStar M F t)) * q.2, (0 : ℝ)) =
      affFieldCLM M F t (phiAffCLM M F t q) := by
    ext
    · simp only [affFieldCLM_apply, phiAffCLM_apply]
      have hg_ne : Frame.g F t ≠ 0 := (hold.flow.g_pos hold.trace ht).ne'
      field_simp [hg_ne]
      ring
    · simp [affFieldCLM_apply]
  rw [hfun, ← hder]
  exact hprod

/-- Exact ODE of the inverse affine flow: `d/dt (Φ_aff(t)⁻¹ p) = -Φ_aff(t)⁻¹ (L_aff(t) p)`. -/
lemma hasDerivWithinAt_phiAffInv {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) (hT : 0 < lv.T) {t : ℝ} (ht : t ∈ Icc 0 lv.T) (p : ℝ × ℝ) :
    HasDerivWithinAt (fun s => phiAffInvCLM M F s p)
      (-(phiAffInvCLM M F t (affFieldCLM M F t p))) (Icc 0 lv.T) t := by
  have hg2 := hasDerivWithinAt_g_sq hold ht
  have hbeta := hasDerivWithinAt_betaAff hold hT ht
  have hgt_ne : Frame.g F t ^ 2 ≠ 0 := pow_ne_zero 2 (hold.flow.g_pos hold.trace ht).ne'
  have hinv := hg2.inv hgt_ne
  have hfst := (hinv.mul_const p.1).sub (hbeta.mul_const p.2)
  have hsnd : HasDerivWithinAt (fun _ : ℝ => p.2) 0 (Icc 0 lv.T) t := hasDerivWithinAt_const t _ p.2
  have hprod := hfst.prodMk hsnd
  have hfun : (fun s => phiAffInvCLM M F s p) =
      fun s => ((Frame.g F s ^ 2)⁻¹ * p.1 - betaAff M F s * p.2, p.2) :=
    funext fun s => phiAffInvCLM_apply M F s p
  have hder : (-(2 * Frame.chi M F t * Frame.g F t ^ 2) / (Frame.g F t ^ 2) ^ 2 * p.1 -
      (Frame.g F t ^ 2)⁻¹ * Frame.bStar M F t * p.2, (0 : ℝ)) =
      -(phiAffInvCLM M F t (affFieldCLM M F t p)) := by
    ext
    · simp only [affFieldCLM_apply, phiAffInvCLM_apply, Prod.fst_neg, mul_zero, sub_zero]
      field_simp [hgt_ne]; ring
    · simp [affFieldCLM_apply, phiAffInvCLM_apply]
  rw [hfun, ← hder]
  exact hprod

private lemma continuousOn_clm_prod_2d {S : Set ℝ} {f g : ℝ → (ℝ × ℝ) →L[ℝ] ℝ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun t => (f t).prod (g t)) S := by
  have heq : (fun t => (f t).prod (g t)) =
      fun t => (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (f t) +
        (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (g t) := by
    funext t; apply ContinuousLinearMap.ext; intro p; ext <;> simp
  rw [heq]
  exact (continuousOn_const.clm_comp hf).add (continuousOn_const.clm_comp hg)

lemma continuousOn_phiAffCLM {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) (hT : 0 ≤ lv.T) :
    ContinuousOn (phiAffCLM M F) (Icc 0 lv.T) := by
  have hg2 : ContinuousOn (fun t => Frame.g F t ^ 2) (Icc 0 lv.T) :=
    (SQG.FinishAux.continuousOn_frame_g hold).pow 2
  have hbeta := continuousOn_betaAff hold hT
  have h1 : ContinuousOn (fun t => Frame.g F t ^ 2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (Frame.g F t ^ 2 * betaAff M F t) • ContinuousLinearMap.snd ℝ ℝ ℝ) (Icc 0 lv.T) :=
    (hg2.smul continuousOn_const).add ((hg2.mul hbeta).smul continuousOn_const)
  exact continuousOn_clm_prod_2d h1 continuousOn_const

lemma continuousOn_phiAffInvCLM {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) (hT : 0 ≤ lv.T) :
    ContinuousOn (phiAffInvCLM M F) (Icc 0 lv.T) := by
  have hinv : ContinuousOn (fun t => (Frame.g F t ^ 2)⁻¹) (Icc 0 lv.T) :=
    ((SQG.FinishAux.continuousOn_frame_g hold).pow 2).inv₀ fun t ht =>
      pow_ne_zero 2 (hold.flow.g_pos hold.trace ht).ne'
  have hbeta := continuousOn_betaAff hold hT
  have h1 : ContinuousOn (fun t => (Frame.g F t ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ -
      betaAff M F t • ContinuousLinearMap.snd ℝ ℝ ℝ) (Icc 0 lv.T) :=
    (hinv.smul continuousOn_const).sub (hbeta.smul continuousOn_const)
  exact continuousOn_clm_prod_2d h1 continuousOn_const

lemma continuousOn_affFieldCLM {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) :
    ContinuousOn (affFieldCLM M F) (Icc 0 lv.T) := by
  have hchi := continuousOn_frame_chi hold
  have hb := continuousOn_frame_bStar hold
  have h1 : ContinuousOn (fun t => (2 * Frame.chi M F t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Frame.bStar M F t • ContinuousLinearMap.snd ℝ ℝ ℝ) (Icc 0 lv.T) :=
    ((continuousOn_const.mul hchi).smul continuousOn_const).add (hb.smul continuousOn_const)
  exact continuousOn_clm_prod_2d h1 continuousOn_const

lemma norm_affFieldCLM_le {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) {t : ℝ} (ht : t ∈ Icc 0 lv.T) :
    ‖affFieldCLM M F t‖ ≤ 6 * K.C * lv.Hp := by
  have hchi := abs_frame_chi_le hold ht
  have hb := abs_frame_bStar_le hold ht
  have hC_nn : 0 ≤ 6 * K.C * lv.Hp := by
    have : 0 ≤ 2 * K.C * lv.Hp := le_trans (abs_nonneg _) hchi
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ hC_nn fun p => ?_
  rw [affFieldCLM_apply, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs]
  have hp1 : |p.1| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_fst_le p
  have hp2 : |p.2| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_snd_le p
  calc |2 * Frame.chi M F t * p.1 + Frame.bStar M F t * p.2|
      ≤ |2 * Frame.chi M F t * p.1| + |Frame.bStar M F t * p.2| := abs_add_le _ _
    _ = 2 * |Frame.chi M F t| * |p.1| + |Frame.bStar M F t| * |p.2| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
    _ ≤ 2 * (2 * K.C * lv.Hp) * ‖p‖ + (2 * K.C * lv.Hp) * ‖p‖ := by
        have h1 : 2 * |Frame.chi M F t| * |p.1| ≤ 2 * (2 * K.C * lv.Hp) * ‖p‖ := by
          have : 2 * |Frame.chi M F t| ≤ 2 * (2 * K.C * lv.Hp) := by linarith
          exact mul_le_mul this hp1 (abs_nonneg _) (by linarith)
        have h2 : |Frame.bStar M F t| * |p.2| ≤ (2 * K.C * lv.Hp) * ‖p‖ :=
          mul_le_mul hb hp2 (abs_nonneg _) (by linarith)
        linarith
    _ = 6 * K.C * lv.Hp * ‖p‖ := by ring

/-- Pullback of `𝒜` along `Φ_aff`: for `W` which is `C¹` on `[0, t0] × ℝ²`,
`d/dt W(t, Φ_aff(t) q) = ∂_t W(t, p) + (2 χ(t) p.1 + b_*(t) p.2) ∂_X W(t, p)` at `p = Φ_aff(t) q`. -/
lemma hasDerivAt_comp_phiAff {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) {t0 : ℝ} (ht0_pos : 0 < t0) (ht0_le : t0 ≤ lv.T)
    {W : ℝ → ℝ × ℝ → ℝ} (hW : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => W a.1 a.2) (Icc 0 t0 ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioo 0 t0) (q : ℝ × ℝ) :
    HasDerivAt (fun s => W s (phiAffCLM M F s q))
      (deriv (fun s => W s (phiAffCLM M F t q)) t +
        (2 * Frame.chi M F t * (phiAffCLM M F t q).1 + Frame.bStar M F t * (phiAffCLM M F t q).2) *
          fderiv ℝ (W t) (phiAffCLM M F t q) (1, 0)) t := by
  have hT : 0 < lv.T := ht0_pos.trans_le ht0_le
  set p := phiAffCLM M F t q
  have hmem : (t, p) ∈ Ioo 0 t0 ×ˢ (univ : Set (ℝ × ℝ)) := ⟨ht, mem_univ _⟩
  have hopen : IsOpen (Ioo 0 t0 ×ˢ (univ : Set (ℝ × ℝ))) := isOpen_Ioo.prod isOpen_univ
  have hW_at : DifferentiableAt ℝ (fun a : ℝ × (ℝ × ℝ) => W a.1 a.2) (t, p) :=
    (hW.differentiableOn (by simp)).differentiableAt
      (Filter.mem_of_superset (hopen.mem_nhds hmem) (prod_mono Ioo_subset_Icc_self subset_rfl))
  have hphi_at : HasDerivAt (fun s => phiAffCLM M F s q) (affFieldCLM M F t p) t :=
    (hasDerivWithinAt_phiAff hold hT ⟨ht.1.le, ht.2.le.trans ht0_le⟩ q).hasDerivAt
      (Icc_mem_nhds ht.1 (ht.2.trans_le ht0_le))
  have hpair : HasDerivAt (fun s => (s, phiAffCLM M F s q)) (1, affFieldCLM M F t p) t :=
    (hasDerivAt_id t).prodMk hphi_at
  have hcomp := hW_at.hasFDerivAt.comp_hasDerivAt t hpair
  have ht_slice : HasDerivAt (fun s => W s p)
      (fderiv ℝ (fun a : ℝ × (ℝ × ℝ) => W a.1 a.2) (t, p) (1, 0)) t := by
    have h0 := hW_at.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))
    exact h0
  have hx_slice : HasFDerivAt (W t)
      ((fderiv ℝ (fun a : ℝ × (ℝ × ℝ) => W a.1 a.2) (t, p)).comp
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) p :=
    hW_at.hasFDerivAt.comp p (hasFDerivAt_prodMk_right t p)
  have hsplit : (1, affFieldCLM M F t p) = ((1 : ℝ), (0 : ℝ × ℝ)) + (0, affFieldCLM M F t p) := by
    ext <;> simp
  have hval : fderiv ℝ (fun a : ℝ × (ℝ × ℝ) => W a.1 a.2) (t, p) (1, affFieldCLM M F t p) =
      deriv (fun s => W s p) t +
        (2 * Frame.chi M F t * p.1 + Frame.bStar M F t * p.2) * fderiv ℝ (W t) p (1, 0) := by
    rw [hsplit, map_add, ht_slice.deriv, hx_slice.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    have hvec : affFieldCLM M F t p =
        (2 * Frame.chi M F t * p.1 + Frame.bStar M F t * p.2) • ((1 : ℝ), (0 : ℝ)) := by
      ext <;> simp [affFieldCLM_apply]
    have hsmul : (0, affFieldCLM M F t p) =
        (2 * Frame.chi M F t * p.1 + Frame.bStar M F t * p.2) • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) := by
      rw [hvec]; ext <;> simp
    rw [hsmul, map_smul, smul_eq_mul]
  rwa [hval] at hcomp

/-! ### Part 3: Smoothness, bounds, joint continuity, and `L²` bounds of `cutField ϱ ρ (V t)` -/

/-- The smooth 2D cutoff `χ_ρ(p) = ϱ(p.1 / ρ) * ϱ(p.2 / ρ)`. -/
def sqrCutoff (ϱ : GevreyBump) (ρ : ℝ) (p : ℝ × ℝ) : ℝ :=
  ϱ.toFun (p.1 / ρ) * ϱ.toFun (p.2 / ρ)

lemma sqrCutoff_contDiff (ϱ : GevreyBump) (ρ : ℝ) : ContDiff ℝ ∞ (sqrCutoff ϱ ρ) :=
  (ϱ.smooth.comp (contDiff_fst.div_const ρ)).mul (ϱ.smooth.comp (contDiff_snd.div_const ρ))

lemma sqrCutoff_eq_zero_of_notMem_osqr (ϱ : GevreyBump) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ p : ℝ × ℝ, r * ρ ≤ |p.1| ∨ r * ρ ≤ |p.2| → sqrCutoff ϱ ρ p = 0 := by
  obtain ⟨r, hr, hsupp⟩ := ϱ.support
  refine ⟨max r (1 / 2), by positivity, max_lt hr (by norm_num), fun p hp => ?_⟩
  rcases hp with h1 | h2
  · have hr1 : r ≤ |p.1 / ρ| := by
      rw [abs_div, abs_of_pos hρ, le_div_iff₀ hρ]
      exact (mul_le_mul_of_nonneg_right (le_max_left r (1 / 2)) hρ.le).trans h1
    simp [sqrCutoff, hsupp _ hr1]
  · have hr2 : r ≤ |p.2 / ρ| := by
      rw [abs_div, abs_of_pos hρ, le_div_iff₀ hρ]
      exact (mul_le_mul_of_nonneg_right (le_max_left r (1 / 2)) hρ.le).trans h2
    simp [sqrCutoff, hsupp _ hr2]

lemma sqrCutoff_deriv_bound (ϱ : GevreyBump) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ρ : ℝ, 1 ≤ ρ → ∀ r ≤ n, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ r (sqrCutoff ϱ ρ) p‖ ≤ M := by
  have h1d : ∀ k : ℕ, ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ ρ : ℝ, 1 ≤ ρ → ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (fun z : ℝ × ℝ => ϱ.toFun (z.1 / ρ)) p‖ ≤ Mk ∧
      ‖iteratedFDeriv ℝ k (fun z : ℝ × ℝ => ϱ.toFun (z.2 / ρ)) p‖ ≤ Mk := by
    intro k
    obtain ⟨Mk, hMk_nn, hMk⟩ := SQG.FinishAux.gevreyBump_deriv_bound ϱ k
    refine ⟨Mk, hMk_nn, fun ρ hρ p => ?_⟩
    have hρpos : 0 < ρ := by linarith
    have hL : ∀ (L : (ℝ × ℝ) →L[ℝ] ℝ), ‖L‖ ≤ 1 →
        ‖iteratedFDeriv ℝ k (ϱ.toFun ∘ L) p‖ ≤ Mk := by
      intro L hLnorm
      rw [L.iteratedFDeriv_comp_right (ϱ.smooth.of_le (by simp : (k : WithTop ℕ∞) ≤ ∞)) p le_rfl]
      calc ‖(iteratedFDeriv ℝ k ϱ.toFun (L p)).compContinuousLinearMap fun _ => L‖
          ≤ ‖iteratedFDeriv ℝ k ϱ.toFun (L p)‖ * ∏ _ : Fin k, ‖L‖ :=
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ = ‖iteratedFDeriv ℝ k ϱ.toFun (L p)‖ * ‖L‖ ^ k := by simp
        _ ≤ ‖iteratedFDeriv ℝ k ϱ.toFun (L p)‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg L) hLnorm) (norm_nonneg _)
        _ = ‖iteratedDeriv k ϱ.toFun (L p)‖ := by
            simp [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        _ ≤ Mk := hMk (L p)
    let L1 : (ℝ × ℝ) →L[ℝ] ℝ := (1 / ρ) • ContinuousLinearMap.fst ℝ ℝ ℝ
    let L2 : (ℝ × ℝ) →L[ℝ] ℝ := (1 / ρ) • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hL1 : ‖L1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      change ‖(1 / ρ) * v.1‖ ≤ 1 * ‖v‖
      rw [one_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hρpos), Prod.norm_def]
      calc (1 / ρ) * ‖v.1‖ ≤ 1 * ‖v.1‖ := mul_le_mul_of_nonneg_right ((div_le_one hρpos).mpr hρ) (norm_nonneg _)
        _ = ‖v.1‖ := one_mul _
        _ ≤ max ‖v.1‖ ‖v.2‖ := le_max_left _ _
    have hL2 : ‖L2‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      change ‖(1 / ρ) * v.2‖ ≤ 1 * ‖v‖
      rw [one_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hρpos), Prod.norm_def]
      calc (1 / ρ) * ‖v.2‖ ≤ 1 * ‖v.2‖ := mul_le_mul_of_nonneg_right ((div_le_one hρpos).mpr hρ) (norm_nonneg _)
        _ = ‖v.2‖ := one_mul _
        _ ≤ max ‖v.1‖ ‖v.2‖ := le_max_right _ _
    have hfun1 : (fun z : ℝ × ℝ => ϱ.toFun (z.1 / ρ)) = ϱ.toFun ∘ L1 := by
      funext z; simp [L1, div_eq_inv_mul]
    have hfun2 : (fun z : ℝ × ℝ => ϱ.toFun (z.2 / ρ)) = ϱ.toFun ∘ L2 := by
      funext z; simp [L2, div_eq_inv_mul]
    rw [hfun1, hfun2]
    exact ⟨hL L1 hL1, hL L2 hL2⟩
  choose M1 hM1_nn hM1 using h1d
  let B : ℝ := ∑ r ∈ Finset.range (n + 1),
    ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * M1 k * M1 (r - k)
  refine ⟨B, Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun k _ => by
    have := hM1_nn k; have := hM1_nn (r - k); positivity, fun ρ hρ r hr p => ?_⟩
  have hle := SQG.FinishAux.mul_iteratedFDeriv_le (r := r)
    (f := fun z : ℝ × ℝ => ϱ.toFun (z.1 / ρ)) (g := fun z : ℝ × ℝ => ϱ.toFun (z.2 / ρ))
    ((ϱ.smooth.comp (contDiff_fst.div_const ρ)).of_le (by simp))
    ((ϱ.smooth.comp (contDiff_snd.div_const ρ)).of_le (by simp))
    (fun k _ => hM1_nn k) (fun k _ => hM1_nn k)
    (fun k _ q => (hM1 k ρ hρ q).1) (fun k _ q => (hM1 k ρ hρ q).2) p
  refine hle.trans ?_
  exact Finset.single_le_sum (f := fun r => ∑ k ∈ Finset.range (r + 1),
      (r.choose k : ℝ) * M1 k * M1 (r - k))
    (fun r' _ => Finset.sum_nonneg fun k _ => by have := hM1_nn k; have := hM1_nn (r' - k); positivity)
    (Finset.mem_range.mpr (by omega))

/-- For a field `V` smooth on `sqr (2 * ρ)` with `0 < ρ`, `cutField ϱ ρ V` is globally `C^∞` on `ℝ²`. -/
lemma cutField_contDiff {ϱ : GevreyBump} {ρ : ℝ} (hρ : 0 < ρ) {V : ℝ × ℝ → ℝ × ℝ}
    (hV : ContDiffOn ℝ ∞ V (sqr (2 * ρ))) :
    ContDiff ℝ ∞ (cutField ϱ ρ V) := by
  obtain ⟨r, hr0, hr1, hzero⟩ := sqrCutoff_eq_zero_of_notMem_osqr ϱ hρ
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : |p.1| < ρ ∧ |p.2| < ρ
  · have hopen : IsOpen (osqr ρ) :=
      (isOpen_lt continuous_fst.abs continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const)
    have hsub1 : osqr ρ ⊆ sqr ρ := fun q hq => ⟨hq.1.le, hq.2.le⟩
    have hsub2 : osqr ρ ⊆ sqr (2 * ρ) := fun q hq => ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have hV_at : ContDiffAt ℝ ∞ V p := hV.contDiffAt (Filter.mem_of_superset (hopen.mem_nhds hp) hsub2)
    have hchi_at : ContDiffAt ℝ ∞ (sqrCutoff ϱ ρ) p := (sqrCutoff_contDiff ϱ ρ).contDiffAt
    have hev : cutField ϱ ρ V =ᶠ[𝓝 p] fun q => sqrCutoff ϱ ρ q • V q := by
      filter_upwards [hopen.mem_nhds hp] with q hq
      simp [cutField, sqrCutoff, hsub1 hq]
    exact (hchi_at.smul hV_at).congr_of_eventuallyEq hev
  · have hgt : r * ρ < |p.1| ∨ r * ρ < |p.2| := by
      rw [not_and_or, not_lt, not_lt] at hp
      rcases hp with h1 | h2
      · left; nlinarith
      · right; nlinarith
    have hopen : IsOpen {q : ℝ × ℝ | r * ρ < |q.1| ∨ r * ρ < |q.2|} :=
      (isOpen_lt continuous_const continuous_fst.abs).union
        (isOpen_lt continuous_const continuous_snd.abs)
    have hev : cutField ϱ ρ V =ᶠ[𝓝 p] fun _ => (0 : ℝ × ℝ) := by
      filter_upwards [hopen.mem_nhds hgt] with q hq
      by_cases hqm : q ∈ sqr ρ
      · have hz : sqrCutoff ϱ ρ q = 0 := hzero q (hq.imp le_of_lt le_of_lt)
        have h1 : cutField ϱ ρ V q = sqrCutoff ϱ ρ q • V q := by simp [cutField, sqrCutoff, hqm]
        rw [h1, hz, zero_smul]
      · simp [cutField, hqm]
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma cutField_eq_zero_of_notMem_sqr (ϱ : GevreyBump) (ρ : ℝ) (V : ℝ × ℝ → ℝ × ℝ)
    {p : ℝ × ℝ} (hp : p ∉ sqr ρ) : cutField ϱ ρ V p = 0 := by
  simp [cutField, hp]

lemma cutField_iteratedFDeriv_eq_zero_outside {ϱ : GevreyBump} {ρ : ℝ} (hρ : 0 < ρ)
    (V : ℝ × ℝ → ℝ × ℝ) (k : ℕ) {p : ℝ × ℝ} (hp : p ∉ osqr ρ) :
    iteratedFDeriv ℝ k (cutField ϱ ρ V) p = 0 := by
  obtain ⟨r, hr0, hr1, hzero⟩ := sqrCutoff_eq_zero_of_notMem_osqr ϱ hρ
  have hgt : r * ρ < |p.1| ∨ r * ρ < |p.2| := by
    change ¬ (|p.1| < ρ ∧ |p.2| < ρ) at hp
    rw [not_and_or, not_lt, not_lt] at hp
    rcases hp with h1 | h2
    · left; nlinarith
    · right; nlinarith
  have hopen : IsOpen {q : ℝ × ℝ | r * ρ < |q.1| ∨ r * ρ < |q.2|} :=
    (isOpen_lt continuous_const continuous_fst.abs).union
      (isOpen_lt continuous_const continuous_snd.abs)
  have hev : cutField ϱ ρ V =ᶠ[𝓝 p] fun _ => (0 : ℝ × ℝ) := by
    filter_upwards [hopen.mem_nhds hgt] with q hq
    by_cases hqm : q ∈ sqr ρ
    · have hz : sqrCutoff ϱ ρ q = 0 := hzero q (hq.imp le_of_lt le_of_lt)
      have h1 : cutField ϱ ρ V q = sqrCutoff ϱ ρ q • V q := by simp [cutField, sqrCutoff, hqm]
      rw [h1, hz, zero_smul]
    · simp [cutField, hqm]
  have heq : iteratedFDeriv ℝ k (cutField ϱ ρ V) p = iteratedFDeriv ℝ k (fun _ : ℝ × ℝ => (0 : ℝ × ℝ)) p := by
    rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
    exact Filter.EventuallyEq.iteratedFDerivWithin_eq (by rwa [nhdsWithin_univ]) hev.self_of_nhds k
  rw [heq]
  cases k with
  | zero =>
    ext v <;> simp
  | succ k => simp

/-- Complete `C^n`, joint-continuity, and `L²` package for `cutField ϱ ρ (V t)` when
`V` satisfies `GevreyField T (2 * ρ) size CV 1 V` with `1 ≤ ρ`. -/
theorem cutField_gevrey_package (ϱ : GevreyBump) (CV : ℝ) (hCV : 0 < CV) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T ρ size : ℝ) (V : ℝ → ℝ × ℝ → ℝ × ℝ),
      1 ≤ ρ → 0 ≤ size → GevreyField T (2 * ρ) size CV 1 V →
      (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (cutField ϱ ρ (V t))) ∧
      (∀ t ∈ Icc 0 T, ∀ r ≤ n, ∀ p : ℝ × ℝ,
        ‖iteratedFDeriv ℝ r (cutField ϱ ρ (V t)) p‖ ≤ C * size) ∧
      (∀ r ≤ n, ContinuousOn
        (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (cutField ϱ ρ (V a.1)) a.2)
        (Icc 0 T ×ˢ univ)) ∧
      (∀ t ∈ Icc 0 T, ∀ r ≤ n,
        Integrable (fun p : ℝ × ℝ => ‖iteratedFDeriv ℝ r (cutField ϱ ρ (V t)) p‖ ^ 2) volume ∧
        ∫ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r (cutField ϱ ρ (V t)) p‖ ^ 2 ≤ (2 * ρ * C * size) ^ 2) := by
  obtain ⟨M, hM_nn, hM⟩ := sqrCutoff_deriv_bound ϱ n
  let Kgev : ℝ := ∑ k ∈ Finset.range (n + 1), CV ^ (k + 1) * (k.factorial : ℝ) ^ 2
  have hKgev_pos : 0 < Kgev := by
    have h0 : 0 < CV ^ (0 + 1) * ((0 : ℕ).factorial : ℝ) ^ 2 := by simp [hCV]
    have hle : CV ^ (0 + 1) * ((0 : ℕ).factorial : ℝ) ^ 2 ≤ Kgev :=
      Finset.single_le_sum (f := fun k : ℕ => CV ^ (k + 1) * (k.factorial : ℝ) ^ 2)
        (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.zero_lt_succ n))
    linarith
  let C : ℝ := max 1 ((2 : ℝ) ^ n * M * Kgev)
  refine ⟨C, by positivity, fun T ρ size V hρ hsize hG => ?_⟩
  have hρpos : 0 < ρ := by linarith
  have hsm : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (cutField ϱ ρ (V t)) :=
    fun t ht => cutField_contDiff hρpos (hG.smooth t ht)
  -- Helper: Lipschitz bound on `cutField ϱ ρ V₁ - cutField ϱ ρ V₂` with constant `2^n * M`
  have hdiff_le : ∀ (V₁ V₂ : ℝ × ℝ → ℝ × ℝ) (B : ℝ), 0 ≤ B →
      ContDiffOn ℝ ∞ V₁ (sqr (2 * ρ)) → ContDiffOn ℝ ∞ V₂ (sqr (2 * ρ)) →
      (∀ k ≤ n, ∀ p ∈ sqr (2 * ρ),
        ‖iteratedFDerivWithin ℝ k V₁ (sqr (2 * ρ)) p -
          iteratedFDerivWithin ℝ k V₂ (sqr (2 * ρ)) p‖ ≤ B) →
      ∀ r ≤ n, ∀ p : ℝ × ℝ,
        ‖iteratedFDeriv ℝ r (cutField ϱ ρ V₁) p -
          iteratedFDeriv ℝ r (cutField ϱ ρ V₂) p‖ ≤ ((2 : ℝ) ^ n * M) * B := by
    intro V₁ V₂ B hB hV₁ hV₂ hdiff r hr p
    by_cases hp : p ∈ osqr ρ
    · have hopen : IsOpen (osqr ρ) :=
        (isOpen_lt continuous_fst.abs continuous_const).inter
          (isOpen_lt continuous_snd.abs continuous_const)
      have hsub1 : osqr ρ ⊆ sqr ρ := fun q hq => ⟨hq.1.le, hq.2.le⟩
      have hsub2 : osqr ρ ⊆ sqr (2 * ρ) := fun q hq => ⟨by linarith [hq.1], by linarith [hq.2]⟩
      have hnhds : sqr (2 * ρ) ∈ 𝓝 p := Filter.mem_of_superset (hopen.mem_nhds hp) hsub2
      have hV1_at : ContDiffAt ℝ ∞ V₁ p := hV₁.contDiffAt hnhds
      have hV2_at : ContDiffAt ℝ ∞ V₂ p := hV₂.contDiffAt hnhds
      have hchi_at : ContDiffAt ℝ ∞ (sqrCutoff ϱ ρ) p := (sqrCutoff_contDiff ϱ ρ).contDiffAt
      have hsub_ev : (fun q => cutField ϱ ρ V₁ q - cutField ϱ ρ V₂ q) =ᶠ[𝓝 p]
          fun q => sqrCutoff ϱ ρ q • (V₁ q - V₂ q) := by
        filter_upwards [hopen.mem_nhds hp] with q hq
        simp [cutField, sqrCutoff, hsub1 hq, smul_sub]
      have hlin : iteratedFDeriv ℝ r (cutField ϱ ρ V₁) p - iteratedFDeriv ℝ r (cutField ϱ ρ V₂) p =
          iteratedFDeriv ℝ r (fun q => cutField ϱ ρ V₁ q - cutField ϱ ρ V₂ q) p := by
        have h1 : ContDiffAt ℝ r (cutField ϱ ρ V₁) p :=
          ((cutField_contDiff (ϱ := ϱ) hρpos hV₁).contDiffAt (x := p)).of_le (by simp)
        have h2 : ContDiffAt ℝ r (cutField ϱ ρ V₂) p :=
          ((cutField_contDiff (ϱ := ϱ) hρpos hV₂).contDiffAt (x := p)).of_le (by simp)
        exact (iteratedFDeriv_sub_apply h1 h2).symm
      have hcongr : iteratedFDeriv ℝ r (fun q => cutField ϱ ρ V₁ q - cutField ϱ ρ V₂ q) p =
          iteratedFDerivWithin ℝ r (fun q => sqrCutoff ϱ ρ q • (V₁ q - V₂ q)) (sqr (2 * ρ)) p := by
        rw [← iteratedFDerivWithin_univ]
        have h1 : iteratedFDerivWithin ℝ r (fun q => cutField ϱ ρ V₁ q - cutField ϱ ρ V₂ q) univ p =
            iteratedFDerivWithin ℝ r (fun q => sqrCutoff ϱ ρ q • (V₁ q - V₂ q)) univ p :=
          Filter.EventuallyEq.iteratedFDerivWithin_eq (by rwa [nhdsWithin_univ]) hsub_ev.self_of_nhds r
        rw [h1]
        have hset_eq : sqr (2 * ρ) =ᶠ[𝓝 p] univ := eventuallyEqSet_univ.mpr hnhds
        exact (iteratedFDerivWithin_congr_set hset_eq r).symm
      rw [hlin, hcongr]
      have hsq_eq : sqr (2 * ρ) = Icc (-(2 * ρ)) (2 * ρ) ×ˢ Icc (-(2 * ρ)) (2 * ρ) := by
        ext z; simp only [sqr, mem_prod, mem_Icc, abs_le]; change (-(2 * ρ) ≤ z.1 ∧ z.1 ≤ 2 * ρ) ∧ (-(2 * ρ) ≤ z.2 ∧ z.2 ≤ 2 * ρ) ↔ _; tauto
      have hud : UniqueDiffOn ℝ (sqr (2 * ρ)) := by
        rw [hsq_eq]; exact (uniqueDiffOn_Icc (by linarith)).prod (uniqueDiffOn_Icc (by linarith))
      have hsmul_le := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) (n := r)
        (f := sqrCutoff ϱ ρ) (g := fun q => V₁ q - V₂ q) (s := sqr (2 * ρ)) (x := p)
        ((sqrCutoff_contDiff ϱ ρ).contDiffOn.of_le (by simp))
        ((hV₁.sub hV₂).of_le (by simp)) hud (hsub2 hp) le_rfl
      have hchi_eq : ∀ k ≤ r,
          iteratedFDerivWithin ℝ k (sqrCutoff ϱ ρ) (sqr (2 * ρ)) p =
            iteratedFDeriv ℝ k (sqrCutoff ϱ ρ) p := fun k _ => by
        rw [← iteratedFDerivWithin_univ]
        have hset_eq : sqr (2 * ρ) =ᶠ[𝓝 p] univ := eventuallyEqSet_univ.mpr hnhds
        exact iteratedFDerivWithin_congr_set hset_eq k
      have hg_bd : ∀ k ≤ r, ‖iteratedFDerivWithin ℝ k (fun q => V₁ q - V₂ q) (sqr (2 * ρ)) p‖ ≤ B := by
        intro k hk
        have hsub_k := iteratedFDerivWithin_sub_apply (x := p) (i := k) (s := sqr (2 * ρ))
          (hV₁.of_le (by simp : (k : WithTop ℕ∞) ≤ ∞) p (hsub2 hp))
          (hV₂.of_le (by simp : (k : WithTop ℕ∞) ≤ ∞) p (hsub2 hp)) hud (hsub2 hp)
        change ‖iteratedFDerivWithin ℝ k (V₁ - V₂) (sqr (2 * ρ)) p‖ ≤ B
        rw [hsub_k]
        exact hdiff k (hk.trans hr) p (hsub2 hp)
      calc ‖iteratedFDerivWithin ℝ r (fun q => sqrCutoff ϱ ρ q • (V₁ q - V₂ q)) (sqr (2 * ρ)) p‖
          ≤ ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) *
              ‖iteratedFDerivWithin ℝ k (sqrCutoff ϱ ρ) (sqr (2 * ρ)) p‖ *
              ‖iteratedFDerivWithin ℝ (r - k) (fun q => V₁ q - V₂ q) (sqr (2 * ρ)) p‖ := hsmul_le
        _ ≤ ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * M * B := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [hchi_eq k hkr]
            have h3 : ‖iteratedFDeriv ℝ k (sqrCutoff ϱ ρ) p‖ *
                ‖iteratedFDerivWithin ℝ (r - k) (fun q => V₁ q - V₂ q) (sqr (2 * ρ)) p‖ ≤ M * B :=
              mul_le_mul (hM ρ hρ k (hkr.trans hr) p) (hg_bd (r - k) (Nat.sub_le r k)) (norm_nonneg _) hM_nn
            calc (r.choose k : ℝ) * ‖iteratedFDeriv ℝ k (sqrCutoff ϱ ρ) p‖ *
                  ‖iteratedFDerivWithin ℝ (r - k) (fun q => V₁ q - V₂ q) (sqr (2 * ρ)) p‖
                = (r.choose k : ℝ) * (‖iteratedFDeriv ℝ k (sqrCutoff ϱ ρ) p‖ *
                  ‖iteratedFDerivWithin ℝ (r - k) (fun q => V₁ q - V₂ q) (sqr (2 * ρ)) p‖) := by ring
              _ ≤ (r.choose k : ℝ) * (M * B) := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
              _ = (r.choose k : ℝ) * M * B := by ring
        _ = (∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ)) * (M * B) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = (2 : ℝ) ^ r * (M * B) := by
            have hcast : (∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ)) = (2 : ℝ) ^ r := by
              exact_mod_cast Nat.sum_range_choose r
            rw [hcast]
        _ ≤ (2 : ℝ) ^ n * (M * B) := by gcongr; norm_num
        _ = (2 : ℝ) ^ n * M * B := by ring
    · rw [cutField_iteratedFDeriv_eq_zero_outside hρpos V₁ r hp,
        cutField_iteratedFDeriv_eq_zero_outside hρpos V₂ r hp, sub_self, norm_zero]
      positivity
  have hbd : ∀ t ∈ Icc 0 T, ∀ r ≤ n, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ r (cutField ϱ ρ (V t)) p‖ ≤ C * size := by
    intro t ht r hr p
    have hzero_sm : ContDiffOn ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℝ × ℝ)) (sqr (2 * ρ)) := contDiffOn_const
    have hzero_cut : cutField ϱ ρ (fun _ => 0) = fun _ => 0 := by
      ext q <;> simp [cutField]
    have hzero_it : iteratedFDeriv ℝ r (cutField ϱ ρ (fun _ => 0)) p = 0 := by
      rw [hzero_cut]
      cases r with
      | zero => ext v <;> simp
      | succ r => simp
    have hle := hdiff_le (V t) (fun _ => 0) (Kgev * size) (by positivity) (hG.smooth t ht) hzero_sm
      (fun k hk q hq => by
        have hz : iteratedFDerivWithin ℝ k (fun _ : ℝ × ℝ => (0 : ℝ × ℝ)) (sqr (2 * ρ)) q = 0 := by
          cases k with
          | zero => ext v <;> simp
          | succ k => simp
        rw [hz, sub_zero]
        have hg := hG.bound t ht k q hq
        rw [one_pow, div_one] at hg
        have hk_le : CV ^ (k + 1) * (k.factorial : ℝ) ^ 2 ≤ Kgev :=
          Finset.single_le_sum (f := fun j : ℕ => CV ^ (j + 1) * (j.factorial : ℝ) ^ 2)
            (fun j _ => by positivity) (Finset.mem_range.mpr (by omega))
        calc ‖iteratedFDerivWithin ℝ k (V t) (sqr (2 * ρ)) q‖
            ≤ size * CV ^ (k + 1) * (k.factorial : ℝ) ^ 2 := hg
          _ = (CV ^ (k + 1) * (k.factorial : ℝ) ^ 2) * size := by ring
          _ ≤ Kgev * size := mul_le_mul_of_nonneg_right hk_le hsize)
      r hr p
    rw [hzero_it, sub_zero] at hle
    calc ‖iteratedFDeriv ℝ r (cutField ϱ ρ (V t)) p‖
        ≤ (2 : ℝ) ^ n * M * (Kgev * size) := hle
      _ = ((2 : ℝ) ^ n * M * Kgev) * size := by ring
      _ ≤ C * size := mul_le_mul_of_nonneg_right (le_max_right _ _) hsize
  have hcont : ∀ r ≤ n, ContinuousOn
      (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (cutField ϱ ρ (V a.1)) a.2) (Icc 0 T ×ˢ univ) := by
    intro r hr
    rw [Metric.continuousOn_iff]
    rintro ⟨t₀, p₀⟩ ⟨ht₀, -⟩ ε hε
    have hsp : ContinuousAt (iteratedFDeriv ℝ r (cutField ϱ ρ (V t₀))) p₀ :=
      ((hsm t₀ ht₀).continuous_iteratedFDeriv (by simp)).continuousAt
    obtain ⟨δ₁, hδ₁, hsp_close⟩ := Metric.continuousAt_iff.mp hsp (ε / 2) (half_pos hε)
    have hKpos : 0 < (2 : ℝ) ^ n * M + 1 := by positivity
    let η_val : ℝ := (ε / 2) / ((2 : ℝ) ^ n * M + 1)
    have hη_pos : 0 < η_val := by positivity
    have htime : ∀ k ≤ n, ∃ δ > 0, ∀ t ∈ Icc 0 T, |t - t₀| < δ →
        ∀ q ∈ sqr (2 * ρ), ‖iteratedFDerivWithin ℝ k (V t) (sqr (2 * ρ)) q -
          iteratedFDerivWithin ℝ k (V t₀) (sqr (2 * ρ)) q‖ ≤ η_val :=
      fun k _ => hG.cont k t₀ ht₀ η_val hη_pos
    choose δt hδt_pos hδt using htime
    let δ₂ : ℝ := (Finset.range (n + 1)).fold min 1 (fun k => if h : k ≤ n then δt k h else 1)
    have hδ₂_pos : 0 < δ₂ := by
      have : ∀ s : Finset ℕ, 0 < s.fold min 1 (fun k => if h : k ≤ n then δt k h else 1) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.fold_insert ha]
          refine lt_min ?_ ih
          split_ifs with h
          · exact hδt_pos a h
          · exact one_pos
      exact this _
    have hδ₂_le : ∀ k (hk : k ≤ n), δ₂ ≤ δt k hk := by
      intro k hk
      have hle := Finset.fold_min_le (s := Finset.range (n + 1)) (b := (1 : ℝ))
        (f := fun j => if h : j ≤ n then δt j h else 1) (c := δt k hk)
      exact hle.mpr (Or.inr ⟨k, Finset.mem_range.mpr (by omega), by simp [hk]⟩)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂_pos, ?_⟩
    rintro ⟨t, p⟩ ⟨ht, -⟩ hdist
    have hd_t : |t - t₀| < δ₂ := by
      have h1 : dist t t₀ < min δ₁ δ₂ := (le_max_left (dist t t₀) (dist p p₀)).trans_lt hdist
      rw [Real.dist_eq] at h1
      exact h1.trans_le (min_le_right _ _)
    have hd_p : dist p p₀ < δ₁ :=
      ((le_max_right (dist t t₀) (dist p p₀)).trans_lt hdist).trans_le (min_le_left _ _)
    have hterm1 : dist (iteratedFDeriv ℝ r (cutField ϱ ρ (V t)) p)
        (iteratedFDeriv ℝ r (cutField ϱ ρ (V t₀)) p) < ε / 2 := by
      rw [dist_eq_norm]
      have hle := hdiff_le (V t) (V t₀) η_val hη_pos.le (hG.smooth t ht) (hG.smooth t₀ ht₀)
        (fun k hk q hq => hδt k hk t ht (hd_t.trans_le (hδ₂_le k hk)) q hq) r hr p
      have hlt : ((2 : ℝ) ^ n * M) * η_val < ε / 2 := by
        dsimp only [η_val]
        rw [mul_div_assoc', div_lt_iff₀ hKpos]
        nlinarith [half_pos hε]
      exact hle.trans_lt hlt
    have hterm2 := hsp_close hd_p
    exact (dist_triangle _ (iteratedFDeriv ℝ r (cutField ϱ ρ (V t₀)) p) _).trans_lt
      (by linarith)
  have hL2 : ∀ t ∈ Icc 0 T, ∀ r ≤ n,
      Integrable (fun p : ℝ × ℝ => ‖iteratedFDeriv ℝ r (cutField ϱ ρ (V t)) p‖ ^ 2) volume ∧
      ∫ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r (cutField ϱ ρ (V t)) p‖ ^ 2 ≤ (2 * ρ * C * size) ^ 2 := by
    intro t ht r hr
    let S : Set (ℝ × ℝ) := Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ
    have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
    have hS_vol : volume.real S = (2 * ρ) ^ 2 := by
      rw [Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ ρ - -ρ)]
      ring
    have hcont_f : Continuous (fun p : ℝ × ℝ => ‖iteratedFDeriv ℝ r (cutField ϱ ρ (V t)) p‖ ^ 2) :=
      (((hsm t ht).continuous_iteratedFDeriv (by simp)).norm).pow 2
    have hind_le : ∀ p : ℝ × ℝ,
        ‖iteratedFDeriv ℝ r (cutField ϱ ρ (V t)) p‖ ^ 2 ≤
          S.indicator (fun _ => (C * size) ^ 2) p := by
      intro p
      by_cases hp : p ∈ osqr ρ
      · have hpS : p ∈ S := ⟨abs_le.mp hp.1.le, abs_le.mp hp.2.le⟩
        rw [indicator_of_mem hpS]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbd t ht r hr p) 2
      · rw [cutField_iteratedFDeriv_eq_zero_outside hρpos (V t) r hp, norm_zero, zero_pow two_ne_zero]
        exact indicator_nonneg (fun _ _ => sq_nonneg _) p
    have hind_int : Integrable (S.indicator (fun _ : ℝ × ℝ => (C * size) ^ 2)) volume :=
      (integrableOn_const (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)).integrable_indicator hS_meas
    have hint : Integrable (fun p : ℝ × ℝ => ‖iteratedFDeriv ℝ r (cutField ϱ ρ (V t)) p‖ ^ 2) volume :=
      hind_int.mono' hcont_f.aestronglyMeasurable (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hind_le p)
    refine ⟨hint, ?_⟩
    calc ∫ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r (cutField ϱ ρ (V t)) p‖ ^ 2
        ≤ ∫ p : ℝ × ℝ, S.indicator (fun _ => (C * size) ^ 2) p := integral_mono hint hind_int hind_le
      _ = volume.real S * (C * size) ^ 2 := by
          rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul]
      _ = (2 * ρ * C * size) ^ 2 := by rw [hS_vol]; ring
  exact ⟨hsm, hbd, hcont, hL2⟩

end SQG.BackScalar
