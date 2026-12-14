import Sqg.Strip.Slow.PotentialKernel
import Sqg.Strip.Slow.Params

/-!
# Gevrey-2 Field Truncation `(e:fieldfourier)` and Early Vertical-Fourier Composition

Provides the concrete Category C/D field-preparation machinery for `sqg.tex` §12 (lines 2266–2342):

1. **Section 1 (`GevreyCutoff2D`):**
   * `e2ProdCLE : E2 ≃L[ℝ] ℝ × ℝ` with exact norm bounds `‖e2ProdCLE‖ ≤ 1` and `‖e2ProdCLE.symm‖ ≤ √2`.
   * `cutField2D ϱ Rb f : E2 → ℝ` multiplying `f : ℝ × ℝ → ℝ` by `ϱ(X/(2 Rb)) ϱ(Y/(2 Rb))` and
     extending by zero, with `ContDiff ℝ ∞`, oddness, Leibniz Gevrey-2 coordinate derivative bounds,
     and exact 2D Gevrey-2 Fourier decay `(e:fieldfourier)` (`cutField2D_fourier_decay`).
   * `truncField2D ϱ Rb Λ₀ f : ℝ × ℝ → ℝ` restricting `cutField2D ϱ Rb f` in Fourier space to
     `[-Λ₀, Λ₀]^2`, with `ContDiff ℝ ∞`, oddness, global `C^m` bound `O((Rb/d)^2 * size)`,
     exponentially small `C^m` error on `[-Rb/2, Rb/2]^2`, and `C^0 → C^m` continuity in `f`.
2. **Section 2 (`FieldCompLine`):**
   * `fieldSliceLine` and `fieldCompLine` realizing `truncField2D ϱ Rb Λ₀ f (X, y + Z(X, y))`
     directly in `WienerLine ρ (JetC i lo hi)` via `expCompLine` and Bochner integration over
     `η ∈ [-Λ₀, Λ₀]`, with norm, Lipschitz-in-`Z`, `C^0`-in-`f`, `IsRealLine`, `IsOddLine`,
     `wienerLineForget`, and exact physical evaluation `fieldCompLine_eval_zero`.
-/

open MeasureTheory Filter Topology Real
open Complex (I)
open scoped ContDiff ENNReal Classical FourierTransform RealInnerProductSpace

noncomputable section

namespace SQG.Slow

/-! ### 1. Gevrey-2 cutoff and 2D Fourier truncation (`cutField2D`, `truncField2D`) -/

section GevreyCutoff2D

/-- The closed square `[-ρ, ρ] × [-ρ, ρ]` in `ℝ × ℝ` (matches `SQG.sqr`). -/
def sqrSet (ρ : ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| ≤ ρ ∧ |p.2| ≤ ρ}

/-- Coordinate projection `E2 →L[ℝ] ℝ`. -/
def e2Coord (j : Fin 2) : E2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) j).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toContinuousLinearMap

lemma e2Coord_apply (j : Fin 2) (v : E2) : e2Coord j v = v j := rfl

/-- Frequency box `[-Λ₀, Λ₀] × [-Λ₀, Λ₀]` in `E2`. -/
def freqBox2D (Λ₀ : ℝ) : Set E2 := {w : E2 | |w 0| ≤ Λ₀ ∧ |w 1| ≤ Λ₀}

lemma measurableSet_freqBox2D (Λ₀ : ℝ) : MeasurableSet (freqBox2D Λ₀) :=
  ((isClosed_le (continuous_abs.comp (e2Coord 0).continuous) continuous_const).inter
    (isClosed_le (continuous_abs.comp (e2Coord 1).continuous) continuous_const)).measurableSet

lemma freqBox2D_eq_preimage (Λ₀ : ℝ) :
    freqBox2D Λ₀ = e2ProdEquiv ⁻¹' (Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀) := by
  ext w
  simp only [freqBox2D, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_Icc, abs_le]
  change (-Λ₀ ≤ w 0 ∧ w 0 ≤ Λ₀) ∧ -Λ₀ ≤ w 1 ∧ w 1 ≤ Λ₀ ↔ _
  tauto

/-- Continuous linear equivalence `E2 ≃L[ℝ] ℝ × ℝ` underlying `e2ProdEquiv`. -/
def e2ProdCLE : E2 ≃L[ℝ] ℝ × ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    { toFun := fun f => (f 0, f 1)
      invFun := fun p => ![p.1, p.2]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl
      continuous_toFun := (continuous_apply (0 : Fin 2)).prodMk (continuous_apply (1 : Fin 2))
      continuous_invFun := continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_snd] }

lemma e2ProdCLE_apply (v : E2) : e2ProdCLE v = (v 0, v 1) := rfl

lemma e2ProdCLE_symm_eq (p : ℝ × ℝ) : e2ProdCLE.symm p = e2ProdEquiv.symm p := by
  ext i; fin_cases i <;> rfl

lemma e2ProdCLE_eq (v : E2) : e2ProdCLE v = e2ProdEquiv v := rfl

lemma e2ProdCLE_symm_neg_swap (a b : ℝ) : e2ProdCLE.symm (-a, b) = -(e2ProdCLE.symm (a, -b)) := by
  ext j; fin_cases j <;> change _ = -_ <;> simp [e2ProdCLE_symm_eq, e2ProdEquiv]

lemma norm_e2ProdCLE_le : ‖(e2ProdCLE : E2 →L[ℝ] ℝ × ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  change ‖(v 0, v 1)‖ ≤ ‖v‖
  rw [Prod.norm_def, max_le_iff]
  constructor
  · simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (0 : Fin 2)
  · simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (1 : Fin 2)

lemma norm_e2ProdCLE_symm_le : ‖(e2ProdCLE.symm : ℝ × ℝ →L[ℝ] E2)‖ ≤ √2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun p => ?_
  change ‖e2ProdCLE.symm p‖ ≤ √2 * ‖p‖
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : e2ProdCLE.symm p 0 = p.1 := rfl
  have h1 : e2ProdCLE.symm p 1 = p.2 := rfl
  rw [h0, h1, Prod.norm_def]
  have hp1 : ‖p.1‖ ≤ max ‖p.1‖ ‖p.2‖ := le_max_left _ _
  have hp2 : ‖p.2‖ ≤ max ‖p.1‖ ‖p.2‖ := le_max_right _ _
  have hsq : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ 2 * (max ‖p.1‖ ‖p.2‖) ^ 2 := by
    have h1' : ‖p.1‖ ^ 2 ≤ (max ‖p.1‖ ‖p.2‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp1 2
    have h2' : ‖p.2‖ ^ 2 ≤ (max ‖p.1‖ ‖p.2‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp2 2
    linarith
  calc √(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)
      ≤ √(2 * (max ‖p.1‖ ‖p.2‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √2 * √((max ‖p.1‖ ‖p.2‖) ^ 2) := Real.sqrt_mul (by norm_num) _
    _ = √2 * max ‖p.1‖ ‖p.2‖ := by rw [Real.sqrt_sq (le_trans (norm_nonneg _) hp1)]

lemma uniqueDiffOn_sqrSet {ρ : ℝ} (hρ : 0 < ρ) : UniqueDiffOn ℝ (sqrSet ρ) := by
  have heq : sqrSet ρ = Set.Icc (-ρ) ρ ×ˢ Set.Icc (-ρ) ρ := by
    ext ⟨x, y⟩; simp only [sqrSet, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]
  rw [heq]
  exact (uniqueDiffOn_Icc (by linarith : -ρ < ρ)).prod (uniqueDiffOn_Icc (by linarith : -ρ < ρ))

/-- Cutoff field on `E2`: multiplies `f : ℝ × ℝ → ℝ` by `ϱ(X/(2 Rb)) ϱ(Y/(2 Rb))` on `sqrSet (2 Rb)`
and extends by zero outside. -/
def cutField2D (ϱ : GevreyBump) (Rb : ℝ) (f : ℝ × ℝ → ℝ) (v : E2) : ℝ :=
  if |v 0| ≤ 2 * Rb ∧ |v 1| ≤ 2 * Rb then
    ϱ.toFun (v 0 / (2 * Rb)) * ϱ.toFun (v 1 / (2 * Rb)) * f (v 0, v 1)
  else 0

lemma cutField2D_zero_of_gt (ϱ : GevreyBump) {Rb : ℝ} (f : ℝ × ℝ → ℝ) {v : E2}
    (hv : 2 * Rb < |v 0| ∨ 2 * Rb < |v 1|) :
    cutField2D ϱ Rb f v = 0 := by
  unfold cutField2D
  have hnot : ¬ (|v 0| ≤ 2 * Rb ∧ |v 1| ≤ 2 * Rb) := by
    rintro ⟨h1, h2⟩; rcases hv with h | h <;> linarith
  simp [hnot]

lemma cutField2D_eq_zero_outside_inner (ϱ : GevreyBump) {Rb : ℝ} (hRb : 0 < Rb) (f : ℝ × ℝ → ℝ) :
    ∃ r < 1, 0 < r ∧ ∀ v : E2, (r * (2 * Rb) ≤ |v 0| ∨ r * (2 * Rb) ≤ |v 1|) →
      cutField2D ϱ Rb f v = 0 := by
  obtain ⟨r₀, hr₀_lt, hr₀⟩ := ϱ.support
  refine ⟨max r₀ (1 / 2), max_lt hr₀_lt (by norm_num), lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro v hv
  unfold cutField2D
  split_ifs with hmem
  · rcases hv with h0 | h1
    · have hge : r₀ ≤ |v 0 / (2 * Rb)| := by
        rw [abs_div, abs_of_pos (by linarith : 0 < 2 * Rb), le_div_iff₀ (by linarith)]
        exact (mul_le_mul_of_nonneg_right (le_max_left r₀ (1 / 2)) (by linarith)).trans h0
      rw [hr₀ _ hge, zero_mul, zero_mul]
    · have hge : r₀ ≤ |v 1 / (2 * Rb)| := by
        rw [abs_div, abs_of_pos (by linarith : 0 < 2 * Rb), le_div_iff₀ (by linarith)]
        exact (mul_le_mul_of_nonneg_right (le_max_left r₀ (1 / 2)) (by linarith)).trans h1
      rw [hr₀ _ hge, mul_zero, zero_mul]
  · rfl

lemma cutField2D_odd (ϱ : GevreyBump) (Rb : ℝ) {f : ℝ × ℝ → ℝ}
    (hodd : ∀ p ∈ sqrSet (2 * Rb), f (-p) = -f p) (v : E2) :
    cutField2D ϱ Rb f (-v) = -cutField2D ϱ Rb f v := by
  unfold cutField2D
  have h0 : (-v) 0 = -(v 0) := rfl
  have h1 : (-v) 1 = -(v 1) := rfl
  rw [h0, h1, abs_neg, abs_neg]
  split_ifs with hmem
  · rw [neg_div, neg_div, ϱ.even, ϱ.even]
    have hp : (-(v 0), -(v 1)) = -((v 0, v 1) : ℝ × ℝ) := rfl
    rw [hp, hodd (v 0, v 1) hmem]; ring
  · ring

lemma cutField2D_sub (ϱ : GevreyBump) (Rb : ℝ) (f₁ f₂ : ℝ × ℝ → ℝ) (v : E2) :
    cutField2D ϱ Rb (fun p => f₁ p - f₂ p) v =
      cutField2D ϱ Rb f₁ v - cutField2D ϱ Rb f₂ v := by
  unfold cutField2D
  split_ifs with hmem <;> ring

lemma cutField2D_eq_on_half (ϱ : GevreyBump) {Rb : ℝ} (hRb : 0 < Rb) (f : ℝ × ℝ → ℝ)
    {v : E2} (hv0 : |v 0| ≤ Rb) (hv1 : |v 1| ≤ Rb) :
    cutField2D ϱ Rb f v = f (v 0, v 1) := by
  unfold cutField2D
  have h0' : |v 0| ≤ 2 * Rb := by linarith
  have h1' : |v 1| ≤ 2 * Rb := by linarith
  simp only [h0', h1', and_self, ↓reduceIte]
  have h0 : |v 0 / (2 * Rb)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < 2 * Rb), div_le_iff₀ (by linarith)]; linarith
  have h1 : |v 1 / (2 * Rb)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < 2 * Rb), div_le_iff₀ (by linarith)]; linarith
  rw [ϱ.one _ h0, ϱ.one _ h1, one_mul, one_mul]

/-- `cutField2D ϱ Rb f` is `C^∞` on all of `E2` whenever `f` is `C^∞` on `sqrSet (2 * Rb)`. -/
theorem cutField2D_contDiff (ϱ : GevreyBump) {Rb : ℝ} (hRb : 0 < Rb) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (sqrSet (2 * Rb))) :
    ContDiff ℝ ∞ (cutField2D ϱ Rb f) := by
  obtain ⟨r, hr_lt, _, hr_zero⟩ := cutField2D_eq_zero_outside_inner ϱ hRb f
  rw [contDiff_iff_contDiffAt]
  intro v
  by_cases hlt : |v 0| < 2 * Rb ∧ |v 1| < 2 * Rb
  · let U : Set E2 := {w : E2 | |w 0| < 2 * Rb ∧ |w 1| < 2 * Rb}
    have hU_open : IsOpen U :=
      (isOpen_lt (continuous_abs.comp (e2Coord 0).continuous) continuous_const).inter
        (isOpen_lt (continuous_abs.comp (e2Coord 1).continuous) continuous_const)
    have hf_at : ContDiffAt ℝ ∞ (fun w : E2 => f (w 0, w 1)) v := by
      have hcd_on : ContDiffOn ℝ ∞ (fun w : E2 => f (e2ProdCLE w)) U :=
        hf.comp e2ProdCLE.contDiff.contDiffOn fun w hw => ⟨hw.1.le, hw.2.le⟩
      exact hcd_on.contDiffAt (hU_open.mem_nhds hlt)
    have hbump_at : ContDiffAt ℝ ∞ (fun w : E2 =>
        ϱ.toFun (w 0 / (2 * Rb)) * ϱ.toFun (w 1 / (2 * Rb))) v := by
      have h0 : ContDiff ℝ ∞ (fun w : E2 => ϱ.toFun (w 0 / (2 * Rb))) :=
        ϱ.smooth.comp ((e2Coord 0).contDiff.div_const _)
      have h1 : ContDiff ℝ ∞ (fun w : E2 => ϱ.toFun (w 1 / (2 * Rb))) :=
        ϱ.smooth.comp ((e2Coord 1).contDiff.div_const _)
      exact (h0.mul h1).contDiffAt
    refine (hbump_at.mul hf_at).congr_of_eventuallyEq ?_
    filter_upwards [hU_open.mem_nhds hlt] with w hw
    unfold cutField2D
    simp only [hw.1.le, hw.2.le, and_self, ↓reduceIte]
  · let V : Set E2 := {w : E2 | r * (2 * Rb) < |w 0| ∨ r * (2 * Rb) < |w 1|}
    have hV_open : IsOpen V :=
      (isOpen_lt continuous_const (continuous_abs.comp (e2Coord 0).continuous)).union
        (isOpen_lt continuous_const (continuous_abs.comp (e2Coord 1).continuous))
    have hv_mem : v ∈ V := by
      have hr2 : r * (2 * Rb) < 2 * Rb := by nlinarith
      by_cases h0 : |v 0| < 2 * Rb
      · exact Or.inr (lt_of_lt_of_le hr2 (le_of_not_gt fun h => hlt ⟨h0, h⟩))
      · exact Or.inl (lt_of_lt_of_le hr2 (le_of_not_gt h0))
    refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hV_open.mem_nhds hv_mem] with w hw
    exact hr_zero w (hw.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le))

lemma cutField2D_continuous (ϱ : GevreyBump) {Rb : ℝ} (hRb : 0 < Rb) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (sqrSet (2 * Rb))) :
    Continuous (cutField2D ϱ Rb f) := by
  obtain ⟨r, hr_lt, _, hr_zero⟩ := cutField2D_eq_zero_outside_inner ϱ hRb f
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hlt : |v 0| < 2 * Rb ∧ |v 1| < 2 * Rb
  · let U : Set E2 := {w : E2 | |w 0| < 2 * Rb ∧ |w 1| < 2 * Rb}
    have hU_open : IsOpen U :=
      (isOpen_lt (continuous_abs.comp (e2Coord 0).continuous) continuous_const).inter
        (isOpen_lt (continuous_abs.comp (e2Coord 1).continuous) continuous_const)
    have hf_at : ContinuousAt (fun w : E2 => f (w 0, w 1)) v := by
      have hcd_on : ContinuousOn (fun w : E2 => f (e2ProdCLE w)) U :=
        hf.comp e2ProdCLE.continuous.continuousOn fun w hw => ⟨hw.1.le, hw.2.le⟩
      exact hcd_on.continuousAt (hU_open.mem_nhds hlt)
    have hbump_at : ContinuousAt (fun w : E2 =>
        ϱ.toFun (w 0 / (2 * Rb)) * ϱ.toFun (w 1 / (2 * Rb))) v :=
      ((ϱ.smooth.continuous.comp ((e2Coord 0).continuous.div_const _)).mul
        (ϱ.smooth.continuous.comp ((e2Coord 1).continuous.div_const _))).continuousAt
    refine (hbump_at.mul hf_at).congr ?_
    filter_upwards [hU_open.mem_nhds hlt] with w hw
    show ϱ.toFun (w 0 / (2 * Rb)) * ϱ.toFun (w 1 / (2 * Rb)) * f (w 0, w 1) = cutField2D ϱ Rb f w
    unfold cutField2D
    simp only [hw.1.le, hw.2.le, and_self, ↓reduceIte]
  · let V : Set E2 := {w : E2 | r * (2 * Rb) < |w 0| ∨ r * (2 * Rb) < |w 1|}
    have hV_open : IsOpen V :=
      (isOpen_lt continuous_const (continuous_abs.comp (e2Coord 0).continuous)).union
        (isOpen_lt continuous_const (continuous_abs.comp (e2Coord 1).continuous))
    have hv_mem : v ∈ V := by
      have hr2 : r * (2 * Rb) < 2 * Rb := by nlinarith
      by_cases h0 : |v 0| < 2 * Rb
      · exact Or.inr (lt_of_lt_of_le hr2 (le_of_not_gt fun h => hlt ⟨h0, h⟩))
      · exact Or.inl (lt_of_lt_of_le hr2 (le_of_not_gt h0))
    refine continuousAt_const (y := (0 : ℝ)).congr ?_
    filter_upwards [hV_open.mem_nhds hv_mem] with w hw
    exact (hr_zero w (hw.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le))).symm

lemma cutField2D_integrable (ϱ : GevreyBump) {Rb : ℝ} (hRb : 0 < Rb) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (sqrSet (2 * Rb))) :
    Integrable (cutField2D ϱ Rb f) volume := by
  have hcont := cutField2D_continuous ϱ hRb hf
  have hbox_comp : IsCompact (e2ProdCLE ⁻¹' sqrSet (2 * Rb)) := by
    have hsq_comp : IsCompact (sqrSet (2 * Rb)) := by
      have heq : sqrSet (2 * Rb) = Set.Icc (-(2 * Rb)) (2 * Rb) ×ˢ Set.Icc (-(2 * Rb)) (2 * Rb) := by
        ext ⟨x, y⟩; simp only [sqrSet, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]
      rw [heq]; exact isCompact_Icc.prod isCompact_Icc
    have himg : e2ProdCLE ⁻¹' sqrSet (2 * Rb) = e2ProdCLE.symm '' sqrSet (2 * Rb) := by
      ext v; constructor
      · intro hv; exact ⟨e2ProdCLE v, hv, e2ProdCLE.symm_apply_apply v⟩
      · rintro ⟨p, hp, rfl⟩; simpa using hp
    rw [himg]; exact hsq_comp.image e2ProdCLE.symm.continuous
  have hcs : HasCompactSupport (cutField2D ϱ Rb f) :=
    HasCompactSupport.of_support_subset_isCompact hbox_comp fun v hv => by
      by_contra hnot
      simp only [Set.mem_preimage, sqrSet, e2ProdCLE_apply, Set.mem_ofPred_eq, not_and_or, not_le] at hnot
      exact hv (cutField2D_zero_of_gt ϱ f hnot)
  exact hcont.integrable_of_hasCompactSupport hcs

/-- Elementary `L¹` bound on `𝓕 (cutField2D ϱ Rb f)` from `sup_{sqr (2Rb)} |f|`. -/
lemma norm_fourier_cutField2D_le_sup (ϱ : GevreyBump) {Rb M : ℝ} (hRb : 0 < Rb) (hM : 0 ≤ M)
    {f : ℝ × ℝ → ℝ} (hf_sup : ∀ p ∈ sqrSet (2 * Rb), |f p| ≤ M) (w : E2) :
    ‖𝓕 (fun v : E2 => (cutField2D ϱ Rb f v : ℂ)) w‖ ≤ 16 * Rb ^ 2 * M := by
  rw [Real.fourier_eq']
  let box : Set E2 := e2ProdEquiv ⁻¹' (Set.Icc (-(2 * Rb)) (2 * Rb) ×ˢ Set.Icc (-(2 * Rb)) (2 * Rb))
  have hbox_vol : volume.real box = 16 * Rb ^ 2 := by
    have h1 := volume_preserving_e2Prod.measure_preimage
      (s := Set.Icc (-(2 * Rb)) (2 * Rb) ×ˢ Set.Icc (-(2 * Rb)) (2 * Rb))
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
    rw [Measure.real, h1, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hzero_out : ∀ v : E2, v ∉ box →
      Complex.exp (↑(-2 * π * ⟪v, w⟫) * I) • (cutField2D ϱ Rb f v : ℂ) = 0 := by
    intro v hv
    simp only [box, Set.mem_preimage, Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hv
    have hgt : 2 * Rb < |v 0| ∨ 2 * Rb < |v 1| := by
      have h0 : (e2ProdEquiv v).1 = v 0 := rfl
      have h1 : (e2ProdEquiv v).2 = v 1 := rfl
      rw [h0, h1] at hv
      rcases hv with (h | h) | (h | h)
      · left; exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
      · left; exact lt_of_lt_of_le h (le_abs_self _)
      · right; exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
      · right; exact lt_of_lt_of_le h (le_abs_self _)
    simp [cutField2D_zero_of_gt ϱ f hgt]
  have hset_eq : (∫ v : E2, Complex.exp (↑(-2 * π * ⟪v, w⟫) * I) • (cutField2D ϱ Rb f v : ℂ)) =
      ∫ v in box, Complex.exp (↑(-2 * π * ⟪v, w⟫) * I) • (cutField2D ϱ Rb f v : ℂ) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out).symm
  rw [hset_eq]
  have hpt : ∀ v ∈ box, ‖Complex.exp (↑(-2 * π * ⟪v, w⟫) * I) • (cutField2D ϱ Rb f v : ℂ)‖ ≤ M := by
    intro v _
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    unfold cutField2D
    split_ifs with hmem
    · rw [abs_mul, abs_mul, abs_of_nonneg (ϱ.range _).1, abs_of_nonneg (ϱ.range _).1]
      calc ϱ.toFun (v 0 / (2 * Rb)) * ϱ.toFun (v 1 / (2 * Rb)) * |f (v 0, v 1)|
          ≤ 1 * 1 * M :=
            mul_le_mul (mul_le_mul (ϱ.range _).2 (ϱ.range _).2 (ϱ.range _).1 zero_le_one)
              (hf_sup _ hmem) (abs_nonneg _) (by positivity)
        _ = M := by ring
    · simpa using hM
  have hfin : volume box < ⊤ := by
    have h1 := volume_preserving_e2Prod.measure_preimage
      (s := Set.Icc (-(2 * Rb)) (2 * Rb) ×ˢ Set.Icc (-(2 * Rb)) (2 * Rb))
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
    rw [h1, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  calc ‖∫ v in box, Complex.exp (↑(-2 * π * ⟪v, w⟫) * I) • (cutField2D ϱ Rb f v : ℂ)‖
      ≤ M * volume.real box := norm_setIntegral_le_of_norm_le_const hfin hpt
    _ = 16 * Rb ^ 2 * M := by rw [hbox_vol]; ring

private lemma sum_choose_factorial_sq_le (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) ^ 2 *
      (Nat.factorial (n - k) : ℝ) ^ 2 ≤ (2 : ℝ) ^ n * (Nat.factorial n : ℝ) ^ 2 := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) ^ 2 * (Nat.factorial (n - k) : ℝ) ^ 2 ≤
        (Nat.factorial n : ℝ) ^ 2 := by
    intro k hk
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
    have hch : (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ) =
        (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hprod_le : (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ) ≤ (Nat.factorial n : ℝ) := by
      have h1 : 1 ≤ (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
      have hnn : 0 ≤ (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ) := by positivity
      calc (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ)
          ≤ (Nat.choose n k : ℝ) * ((Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ)) :=
            le_mul_of_one_le_left hnn h1
        _ = (Nat.factorial n : ℝ) := by linarith
    calc (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) ^ 2 * (Nat.factorial (n - k) : ℝ) ^ 2
        = ((Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ)) *
            ((Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ)) := by ring
      _ = (Nat.factorial n : ℝ) * ((Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ)) := by rw [hch]
      _ ≤ (Nat.factorial n : ℝ) * (Nat.factorial n : ℝ) :=
            mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
      _ = (Nat.factorial n : ℝ) ^ 2 := by ring
  have hsum_le : ∑ k ∈ Finset.range (n + 1),
      (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) ^ 2 * (Nat.factorial (n - k) : ℝ) ^ 2 ≤
      ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) ^ 2 := by
    calc _ ≤ ∑ _k ∈ Finset.range (n + 1), (Nat.factorial n : ℝ) ^ 2 :=
          Finset.sum_le_sum hterm
      _ = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) ^ 2 := by simp
  have hnp1 : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
    clear hterm hsum_le
    induction n with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ, Nat.cast_succ]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      linarith
  exact hsum_le.trans (mul_le_mul_of_nonneg_right hnp1 (sq_nonneg _))

private lemma iteratedDeriv_comp_affine_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (a u : E) : ∀ (n : ℕ) (x : ℝ), a + x • u ∈ U →
    iteratedDeriv n (fun t : ℝ => f (a + t • u)) x =
      iteratedFDeriv ℝ n f (a + x • u) (fun _ => u) := by
  intro n
  induction n with
  | zero =>
    intro x _
    simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have hopen_t : IsOpen {t : ℝ | a + t • u ∈ U} :=
      hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have hev : (fun t : ℝ => iteratedDeriv k (fun s => f (a + s • u)) t) =ᶠ[𝓝 x]
        fun t => iteratedFDeriv ℝ k f (a + t • u) (fun _ => u) := by
      filter_upwards [hopen_t.mem_nhds hx] with t ht
      exact ih t ht
    rw [hev.deriv_eq]
    have hcd_k : ContDiffAt ℝ 1 (iteratedFDeriv ℝ k f) (a + x • u) := by
      have hcd_all : ContDiffAt ℝ ∞ f (a + x • u) := hf.contDiffAt (hU.mem_nhds hx)
      have hcd_k1 : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f (a + x • u) :=
        hcd_all.of_le (by exact_mod_cast le_top)
      exact hcd_k1.iteratedFDeriv_right (m := 1) (by norm_cast; omega)
    have hdiff_k : HasFDerivAt (iteratedFDeriv ℝ k f)
        (fderiv ℝ (iteratedFDeriv ℝ k f) (a + x • u)) (a + x • u) :=
      (hcd_k.differentiableAt (by norm_num)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => a + t • u) u x := by
      simpa using ((hasDerivAt_id x).smul_const u).const_add a
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ (fun _ => u)
    have hev_clm : HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ k f (a + t • u) (fun _ => u))
        ((fderiv ℝ (iteratedFDeriv ℝ k f) (a + x • u) u) (fun _ => u)) x := by
      change HasDerivAt ((fun z => ev (iteratedFDeriv ℝ k f z)) ∘ fun t : ℝ => a + t • u) _ x
      exact (ev.hasFDerivAt.comp (a + x • u) hdiff_k).comp_hasDerivAt x hline
    rw [hev_clm.deriv, iteratedFDeriv_succ_apply_left]
    rfl

/-- Gevrey-2 constant for `cutField2D`: `Ctot = 2 * (max 1 (max Cϱ CV))^2`. -/
def cutGevreyConst (Cϱ CV : ℝ) : ℝ := 2 * (max 1 (max Cϱ CV)) ^ 2

lemma cutGevreyConst_pos (Cϱ CV : ℝ) : 0 < cutGevreyConst Cϱ CV := by
  unfold cutGevreyConst
  have h1 : (1 : ℝ) ≤ max 1 (max Cϱ CV) := le_max_left _ _
  positivity

/-- Coordinate-0 and coordinate-1 `iteratedDeriv n` bounds for `cutField2D ϱ Rb f`. -/
theorem cutField2D_gevrey_derivs (ϱ : GevreyBump) {Rb size CV d Cϱ : ℝ}
    (hRb : 0 < Rb) (hsize : 0 ≤ size) (hCV : 0 < CV) (hd : 0 < d) (hdRb : d ≤ 2 * Rb)
    (hCϱ : 0 < Cϱ)
    (hϱ_gev : ∀ (n : ℕ) (x : ℝ), |iteratedDeriv n ϱ.toFun x| ≤ Cϱ ^ (n + 1) * (n.factorial : ℝ) ^ 2)
    {f : ℝ × ℝ → ℝ} (hf_cd : ContDiffOn ℝ ∞ f (sqrSet (2 * Rb)))
    (hf_bd : ∀ (n : ℕ), ∀ p ∈ sqrSet (2 * Rb),
      ‖iteratedFDerivWithin ℝ n f (sqrSet (2 * Rb)) p‖ ≤
        size * CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n) :
    (∀ (n : ℕ) (v : E2),
      |iteratedDeriv n (fun t : ℝ => cutField2D ϱ Rb f (e2ProdEquiv.symm (t, v 1))) (v 0)| ≤
        size * cutGevreyConst Cϱ CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n) ∧
    (∀ (n : ℕ) (v : E2),
      |iteratedDeriv n (fun t : ℝ => cutField2D ϱ Rb f (e2ProdEquiv.symm (v 0, t))) (v 1)| ≤
        size * cutGevreyConst Cϱ CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n) := by
  set M := max 1 (max Cϱ CV)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hCϱ_le : Cϱ ≤ M := (le_max_left Cϱ CV).trans (le_max_right _ _)
  have hCV_le : CV ≤ M := (le_max_right Cϱ CV).trans (le_max_right _ _)
  obtain ⟨r, hr_lt, _, hr_zero⟩ := cutField2D_eq_zero_outside_inner ϱ hRb f
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| < 2 * Rb ∧ |p.2| < 2 * Rb}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  have hU_sub : U ⊆ sqrSet (2 * Rb) := fun p hp => ⟨hp.1.le, hp.2.le⟩
  have hf_U : ContDiffOn ℝ ∞ f U := hf_cd.mono hU_sub
  have hϱ_scale : ∀ (k : ℕ) (t₀ : ℝ),
      |iteratedDeriv k (fun t : ℝ => ϱ.toFun (t / (2 * Rb))) t₀| ≤
        Cϱ ^ (k + 1) * (k.factorial : ℝ) ^ 2 / d ^ k := by
    intro k t₀
    have hfun : (fun t : ℝ => ϱ.toFun (t / (2 * Rb))) = fun t => ϱ.toFun ((2 * Rb)⁻¹ * t) := by
      ext t; rw [div_eq_inv_mul]
    rw [hfun, iteratedDeriv_comp_const_mul (ϱ.smooth.of_le (by exact_mod_cast le_top)) _,
      abs_mul, abs_pow, abs_inv, abs_of_pos (by linarith : 0 < 2 * Rb)]
    have hinv_le : (2 * Rb)⁻¹ ^ k ≤ (d⁻¹) ^ k :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ hd hdRb) k
    calc (2 * Rb)⁻¹ ^ k * |iteratedDeriv k ϱ.toFun ((2 * Rb)⁻¹ * t₀)|
        ≤ d⁻¹ ^ k * (Cϱ ^ (k + 1) * (k.factorial : ℝ) ^ 2) :=
          mul_le_mul hinv_le (hϱ_gev k _) (abs_nonneg _) (by positivity)
      _ = Cϱ ^ (k + 1) * (k.factorial : ℝ) ^ 2 / d ^ k := by rw [div_eq_mul_inv, inv_pow]; ring
  have hcomb : ∀ (g h : ℝ → ℝ) (t₀ : ℝ),
      ContDiffAt ℝ ∞ g t₀ → ContDiffAt ℝ ∞ h t₀ →
      (∀ k : ℕ, |iteratedDeriv k g t₀| ≤ Cϱ ^ (k + 1) * (k.factorial : ℝ) ^ 2 / d ^ k) →
      (∀ k : ℕ, |iteratedDeriv k h t₀| ≤ size * CV ^ (k + 1) * (k.factorial : ℝ) ^ 2 / d ^ k) →
      ∀ n : ℕ, |iteratedDeriv n (fun t => g t * h t) t₀| ≤
        size * cutGevreyConst Cϱ CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n := by
    intro g h t₀ hg_cd hh_cd hg_bd hh_bd n
    have hmul := iteratedDeriv_mul (n := n) (hg_cd.of_le (by exact_mod_cast le_top))
      (hh_cd.of_le (by exact_mod_cast le_top))
    change |iteratedDeriv n (g * h) t₀| ≤ _
    rw [hmul]
    calc |∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * iteratedDeriv k g t₀ * iteratedDeriv (n - k) h t₀|
        ≤ ∑ k ∈ Finset.range (n + 1), |(Nat.choose n k : ℝ) * iteratedDeriv k g t₀ * iteratedDeriv (n - k) h t₀| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            (size * M ^ (n + 2) / d ^ n) *
              ((Nat.choose n k : ℝ) * (k.factorial : ℝ) ^ 2 * ((n - k).factorial : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have hg' : |iteratedDeriv k g t₀| ≤ M ^ (k + 1) * (k.factorial : ℝ) ^ 2 / d ^ k :=
            (hg_bd k).trans (by gcongr)
          have hh' : |iteratedDeriv (n - k) h t₀| ≤ size * M ^ (n - k + 1) * ((n - k).factorial : ℝ) ^ 2 / d ^ (n - k) :=
            (hh_bd (n - k)).trans (by gcongr)
          have hpowM : M ^ (k + 1) * M ^ (n - k + 1) = M ^ (n + 2) := by
            rw [← pow_add]; congr 1; omega
          have hpowd : d ^ k * d ^ (n - k) = d ^ n := by
            rw [← pow_add]; congr 1; omega
          calc (Nat.choose n k : ℝ) * |iteratedDeriv k g t₀| * |iteratedDeriv (n - k) h t₀|
              ≤ (Nat.choose n k : ℝ) * (M ^ (k + 1) * (k.factorial : ℝ) ^ 2 / d ^ k) *
                  (size * M ^ (n - k + 1) * ((n - k).factorial : ℝ) ^ 2 / d ^ (n - k)) := by gcongr
            _ = (size * (M ^ (k + 1) * M ^ (n - k + 1)) / (d ^ k * d ^ (n - k))) *
                  ((Nat.choose n k : ℝ) * (k.factorial : ℝ) ^ 2 * ((n - k).factorial : ℝ) ^ 2) := by ring
            _ = (size * M ^ (n + 2) / d ^ n) *
                  ((Nat.choose n k : ℝ) * (k.factorial : ℝ) ^ 2 * ((n - k).factorial : ℝ) ^ 2) := by
                rw [hpowM, hpowd]
      _ = (size * M ^ (n + 2) / d ^ n) *
            ∑ k ∈ Finset.range (n + 1),
              (Nat.choose n k : ℝ) * (k.factorial : ℝ) ^ 2 * ((n - k).factorial : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (size * M ^ (n + 2) / d ^ n) * ((2 : ℝ) ^ n * (n.factorial : ℝ) ^ 2) := by
          gcongr; exact sum_choose_factorial_sq_le n
      _ ≤ size * cutGevreyConst Cϱ CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n := by
          have hpow_le : M ^ (n + 2) * (2 : ℝ) ^ n ≤ cutGevreyConst Cϱ CV ^ (n + 1) := by
            unfold cutGevreyConst
            rw [mul_pow, ← pow_mul]
            have hMpow : M ^ (n + 2) ≤ M ^ (2 * (n + 1)) :=
              pow_le_pow_right₀ hM1 (by omega)
            have h2pow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) :=
              pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
            calc M ^ (n + 2) * (2 : ℝ) ^ n
                ≤ M ^ (2 * (n + 1)) * (2 : ℝ) ^ (n + 1) := by gcongr
              _ = (2 : ℝ) ^ (n + 1) * M ^ (2 * (n + 1)) := mul_comm _ _
          have hnn : 0 ≤ size * (n.factorial : ℝ) ^ 2 / d ^ n := by positivity
          calc (size * M ^ (n + 2) / d ^ n) * ((2 : ℝ) ^ n * (n.factorial : ℝ) ^ 2)
              = (size * (n.factorial : ℝ) ^ 2 / d ^ n) * (M ^ (n + 2) * (2 : ℝ) ^ n) := by ring
            _ ≤ (size * (n.factorial : ℝ) ^ 2 / d ^ n) * cutGevreyConst Cϱ CV ^ (n + 1) :=
                mul_le_mul_of_nonneg_left hpow_le hnn
            _ = size * cutGevreyConst Cϱ CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n := by ring
  constructor
  · intro n v
    by_cases hlt : |v 0| < 2 * Rb ∧ |v 1| < 2 * Rb
    · have hopen_t : IsOpen {t : ℝ | |t| < 2 * Rb} := isOpen_lt continuous_abs continuous_const
      have hev : (fun t : ℝ => cutField2D ϱ Rb f (e2ProdEquiv.symm (t, v 1))) =ᶠ[𝓝 (v 0)]
          fun t => ϱ.toFun (v 1 / (2 * Rb)) * (ϱ.toFun (t / (2 * Rb)) * f (t, v 1)) := by
        filter_upwards [hopen_t.mem_nhds hlt.1] with t ht
        unfold cutField2D
        have h0 : e2ProdEquiv.symm (t, v 1) 0 = t := rfl
        have h1 : e2ProdEquiv.symm (t, v 1) 1 = v 1 := rfl
        rw [h0, h1]
        simp only [ht.le, hlt.2.le, and_self, ↓reduceIte]
        ring
      rw [hev.iteratedDeriv_eq, iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg (ϱ.range _).1]
      refine (mul_le_of_le_one_left (abs_nonneg _) (ϱ.range _).2).trans ?_
      refine hcomb (fun t => ϱ.toFun (t / (2 * Rb))) (fun t => f (t, v 1)) (v 0) ?_ ?_
        (fun k => hϱ_scale k (v 0)) ?_ n
      · exact (ϱ.smooth.comp (contDiff_id.div_const _)).contDiffAt
      · have haff : Continuous (fun t : ℝ => ((0, v 1) : ℝ × ℝ) + t • (1, 0)) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have hcd_aff : ContDiffOn ℝ ∞ (fun t : ℝ => f ((0, v 1) + t • (1, 0))) {t | |t| < 2 * Rb} :=
          hf_U.comp (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn fun t ht => by
            simpa [U] using And.intro ht hlt.2
        have heq_f : (fun t : ℝ => f (t, v 1)) = fun t => f ((0, v 1) + t • (1, 0)) := by
          ext t; simp
        rw [heq_f]; exact hcd_aff.contDiffAt (hopen_t.mem_nhds hlt.1)
      · intro k
        have heq_f : (fun t : ℝ => f (t, v 1)) = fun t => f ((0, v 1) + t • (1, 0)) := by
          ext t; simp
        rw [heq_f, iteratedDeriv_comp_affine_open hU_open hf_U (0, v 1) (1, 0) k (v 0) (by simpa [U] using hlt)]
        have hfw_eq : iteratedFDeriv ℝ k f (v 0, v 1) = iteratedFDerivWithin ℝ k f (sqrSet (2 * Rb)) (v 0, v 1) :=
          (iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_sqrSet (by linarith))
            ((hf_U.contDiffAt (hU_open.mem_nhds hlt)).of_le (by exact_mod_cast le_top))
            ⟨hlt.1.le, hlt.2.le⟩).symm
        have hpt : ((0, v 1) : ℝ × ℝ) + v 0 • (1, 0) = (v 0, v 1) := by ext <;> simp
        rw [hpt, hfw_eq]
        have hnorm1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
        calc |iteratedFDerivWithin ℝ k f (sqrSet (2 * Rb)) (v 0, v 1) (fun _ => (1, 0))|
            = ‖iteratedFDerivWithin ℝ k f (sqrSet (2 * Rb)) (v 0, v 1) (fun _ => (1, 0))‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ‖iteratedFDerivWithin ℝ k f (sqrSet (2 * Rb)) (v 0, v 1)‖ * ∏ _j : Fin k, ‖((1 : ℝ), (0 : ℝ))‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ = ‖iteratedFDerivWithin ℝ k f (sqrSet (2 * Rb)) (v 0, v 1)‖ := by simp [hnorm1]
          _ ≤ size * CV ^ (k + 1) * (k.factorial : ℝ) ^ 2 / d ^ k := hf_bd k (v 0, v 1) ⟨hlt.1.le, hlt.2.le⟩
    · -- Outside open square: vanishes on a neighborhood of `v 0`!
      have hev0 : (fun t : ℝ => cutField2D ϱ Rb f (e2ProdEquiv.symm (t, v 1))) =ᶠ[𝓝 (v 0)] 0 := by
        have hr2 : r * (2 * Rb) < 2 * Rb := by nlinarith
        by_cases h1 : |v 1| < 2 * Rb
        · have h0 : 2 * Rb ≤ |v 0| := le_of_not_gt fun h => hlt ⟨h, h1⟩
          have hopen : IsOpen {t : ℝ | r * (2 * Rb) < |t|} := isOpen_lt continuous_const continuous_abs
          filter_upwards [hopen.mem_nhds (lt_of_lt_of_le hr2 h0)] with t ht
          exact hr_zero (e2ProdEquiv.symm (t, v 1)) (Or.inl ht.le)
        · have h1ge : r * (2 * Rb) ≤ |v 1| := (lt_of_lt_of_le hr2 (le_of_not_gt h1)).le
          exact Eventually.of_forall fun t => hr_zero (e2ProdEquiv.symm (t, v 1)) (Or.inr h1ge)
      rw [hev0.iteratedDeriv_eq, iteratedDeriv_const_zero, abs_zero]
      have hC := (cutGevreyConst_pos Cϱ CV).le
      positivity
  · intro n v
    by_cases hlt : |v 0| < 2 * Rb ∧ |v 1| < 2 * Rb
    · have hopen_t : IsOpen {t : ℝ | |t| < 2 * Rb} := isOpen_lt continuous_abs continuous_const
      have hev : (fun t : ℝ => cutField2D ϱ Rb f (e2ProdEquiv.symm (v 0, t))) =ᶠ[𝓝 (v 1)]
          fun t => ϱ.toFun (v 0 / (2 * Rb)) * (ϱ.toFun (t / (2 * Rb)) * f (v 0, t)) := by
        filter_upwards [hopen_t.mem_nhds hlt.2] with t ht
        unfold cutField2D
        have h0 : e2ProdEquiv.symm (v 0, t) 0 = v 0 := rfl
        have h1 : e2ProdEquiv.symm (v 0, t) 1 = t := rfl
        rw [h0, h1]
        simp only [hlt.1.le, ht.le, and_self, ↓reduceIte]
        ring
      rw [hev.iteratedDeriv_eq, iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg (ϱ.range _).1]
      refine (mul_le_of_le_one_left (abs_nonneg _) (ϱ.range _).2).trans ?_
      refine hcomb (fun t => ϱ.toFun (t / (2 * Rb))) (fun t => f (v 0, t)) (v 1) ?_ ?_
        (fun k => hϱ_scale k (v 1)) ?_ n
      · exact (ϱ.smooth.comp (contDiff_id.div_const _)).contDiffAt
      · have hcd_aff : ContDiffOn ℝ ∞ (fun t : ℝ => f ((v 0, 0) + t • (0, 1))) {t | |t| < 2 * Rb} :=
          hf_U.comp (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn fun t ht => by
            simpa [U] using And.intro hlt.1 ht
        have heq_f : (fun t : ℝ => f (v 0, t)) = fun t => f ((v 0, 0) + t • (0, 1)) := by
          ext t; simp
        rw [heq_f]; exact hcd_aff.contDiffAt (hopen_t.mem_nhds hlt.2)
      · intro k
        have heq_f : (fun t : ℝ => f (v 0, t)) = fun t => f ((v 0, 0) + t • (0, 1)) := by
          ext t; simp
        rw [heq_f, iteratedDeriv_comp_affine_open hU_open hf_U (v 0, 0) (0, 1) k (v 1) (by simpa [U] using hlt)]
        have hfw_eq : iteratedFDeriv ℝ k f (v 0, v 1) = iteratedFDerivWithin ℝ k f (sqrSet (2 * Rb)) (v 0, v 1) :=
          (iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_sqrSet (by linarith))
            ((hf_U.contDiffAt (hU_open.mem_nhds hlt)).of_le (by exact_mod_cast le_top))
            ⟨hlt.1.le, hlt.2.le⟩).symm
        have hpt : ((v 0, 0) : ℝ × ℝ) + v 1 • (0, 1) = (v 0, v 1) := by ext <;> simp
        rw [hpt, hfw_eq]
        have hnorm1 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
        calc |iteratedFDerivWithin ℝ k f (sqrSet (2 * Rb)) (v 0, v 1) (fun _ => (0, 1))|
            = ‖iteratedFDerivWithin ℝ k f (sqrSet (2 * Rb)) (v 0, v 1) (fun _ => (0, 1))‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ‖iteratedFDerivWithin ℝ k f (sqrSet (2 * Rb)) (v 0, v 1)‖ * ∏ _j : Fin k, ‖((0 : ℝ), (1 : ℝ))‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ = ‖iteratedFDerivWithin ℝ k f (sqrSet (2 * Rb)) (v 0, v 1)‖ := by simp [hnorm1]
          _ ≤ size * CV ^ (k + 1) * (k.factorial : ℝ) ^ 2 / d ^ k := hf_bd k (v 0, v 1) ⟨hlt.1.le, hlt.2.le⟩
    · have hev0 : (fun t : ℝ => cutField2D ϱ Rb f (e2ProdEquiv.symm (v 0, t))) =ᶠ[𝓝 (v 1)] 0 := by
        have hr2 : r * (2 * Rb) < 2 * Rb := by nlinarith
        by_cases h0 : |v 0| < 2 * Rb
        · have h1 : 2 * Rb ≤ |v 1| := le_of_not_gt fun h => hlt ⟨h0, h⟩
          have hopen : IsOpen {t : ℝ | r * (2 * Rb) < |t|} := isOpen_lt continuous_const continuous_abs
          filter_upwards [hopen.mem_nhds (lt_of_lt_of_le hr2 h1)] with t ht
          exact hr_zero (e2ProdEquiv.symm (v 0, t)) (Or.inr ht.le)
        · have h0ge : r * (2 * Rb) ≤ |v 0| := (lt_of_lt_of_le hr2 (le_of_not_gt h0)).le
          exact Eventually.of_forall fun t => hr_zero (e2ProdEquiv.symm (v 0, t)) (Or.inl h0ge)
      rw [hev0.iteratedDeriv_eq, iteratedDeriv_const_zero, abs_zero]
      have hC := (cutGevreyConst_pos Cϱ CV).le
      positivity

/-- **Exact 2D Gevrey-2 Fourier decay `(e:fieldfourier)`** for `cutField2D ϱ Rb f`. -/
theorem cutField2D_fourier_decay (ϱ : GevreyBump) {Rb size CV d Cϱ : ℝ}
    (hRb : 0 < Rb) (hsize : 0 ≤ size) (hCV : 0 < CV) (hd : 0 < d) (hdRb : d ≤ 2 * Rb)
    (hCϱ : 0 < Cϱ)
    (hϱ_gev : ∀ (n : ℕ) (x : ℝ), |iteratedDeriv n ϱ.toFun x| ≤ Cϱ ^ (n + 1) * (n.factorial : ℝ) ^ 2)
    {f : ℝ × ℝ → ℝ} (hf_cd : ContDiffOn ℝ ∞ f (sqrSet (2 * Rb)))
    (hf_bd : ∀ (n : ℕ), ∀ p ∈ sqrSet (2 * Rb),
      ‖iteratedFDerivWithin ℝ n f (sqrSet (2 * Rb)) p‖ ≤
        size * CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n) (w : E2) :
    ‖𝓕 (fun v : E2 => (cutField2D ϱ Rb f v : ℂ)) w‖ ≤
      (16 * Rb ^ 2 * size * cutGevreyConst Cϱ CV * exp 2) *
        exp (-(2 / exp 1) * √(π * d * (|w 0| + |w 1|) / cutGevreyConst Cϱ CV)) := by
  have hderivs := cutField2D_gevrey_derivs ϱ hRb hsize hCV hd hdRb hCϱ hϱ_gev hf_cd hf_bd
  exact gevrey_2d_fourier_decay hRb hsize (cutGevreyConst_pos Cϱ CV) hd (cutField2D_contDiff ϱ hRb hf_cd)
    (fun v hv => cutField2D_zero_of_gt ϱ f hv) hderivs.1 hderivs.2 w

/-- The Fourier-truncated scalar field `truncField2D ϱ Rb Λ₀ f : ℝ × ℝ → ℝ` on frequency box
`freqBox2D Λ₀ = [-Λ₀, Λ₀]^2`. -/
def truncField2D (ϱ : GevreyBump) (Rb Λ₀ : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fourierTrunc2D (freqBox2D Λ₀) (cutField2D ϱ Rb f) (e2ProdCLE.symm p)

lemma truncField2D_sub (ϱ : GevreyBump) {Rb Λ₀ : ℝ} (hRb : 0 < Rb) (_hΛ₀ : 0 ≤ Λ₀)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : ContinuousOn f₁ (sqrSet (2 * Rb)))
    (hf₂ : ContinuousOn f₂ (sqrSet (2 * Rb))) (p : ℝ × ℝ) :
    truncField2D ϱ Rb Λ₀ f₁ p - truncField2D ϱ Rb Λ₀ f₂ p =
      truncField2D ϱ Rb Λ₀ (fun q => f₁ q - f₂ q) p := by
  unfold truncField2D fourierTrunc2D
  set v := e2ProdCLE.symm p
  have hint1 : Integrable (fun u : E2 => (cutField2D ϱ Rb f₁ u : ℂ)) volume :=
    (cutField2D_integrable ϱ hRb hf₁).ofReal
  have hint2 : Integrable (fun u : E2 => (cutField2D ϱ Rb f₂ u : ℂ)) volume :=
    (cutField2D_integrable ϱ hRb hf₂).ofReal
  have hfhat_sub : ∀ w : E2, 𝓕 (fun u : E2 => (cutField2D ϱ Rb (fun q => f₁ q - f₂ q) u : ℂ)) w =
      𝓕 (fun u : E2 => (cutField2D ϱ Rb f₁ u : ℂ)) w -
        𝓕 (fun u : E2 => (cutField2D ϱ Rb f₂ u : ℂ)) w := fun w => by
    have hfun : (fun u : E2 => (cutField2D ϱ Rb (fun q => f₁ q - f₂ q) u : ℂ)) =
        (fun u => (cutField2D ϱ Rb f₁ u : ℂ)) - (fun u => (cutField2D ϱ Rb f₂ u : ℂ)) := by
      ext u; simp [cutField2D_sub]
    rw [hfun]
    simp only [Real.fourier_eq', Pi.sub_apply, smul_sub]
    have hcont_exp : Continuous (fun u : E2 => Complex.exp (↑(-2 * π * ⟪u, w⟫) * I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
    have h1 : Integrable (fun u : E2 => Complex.exp (↑(-2 * π * ⟪u, w⟫) * I) • (cutField2D ϱ Rb f₁ u : ℂ)) volume :=
      hint1.norm.mono' (hcont_exp.aestronglyMeasurable.smul hint1.aestronglyMeasurable)
        (ae_of_all _ fun u => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
    have h2 : Integrable (fun u : E2 => Complex.exp (↑(-2 * π * ⟪u, w⟫) * I) • (cutField2D ϱ Rb f₂ u : ℂ)) volume :=
      hint2.norm.mono' (hcont_exp.aestronglyMeasurable.smul hint2.aestronglyMeasurable)
        (ae_of_all _ fun u => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
    exact integral_sub h1 h2
  have hbox_comp : IsCompact (freqBox2D Λ₀) := by
    have himg : freqBox2D Λ₀ = e2ProdCLE.symm '' (Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀) := by
      ext w; constructor
      · intro hw; exact ⟨e2ProdCLE w, ⟨abs_le.1 hw.1, abs_le.1 hw.2⟩, e2ProdCLE.symm_apply_apply w⟩
      · rintro ⟨q, ⟨h1, h2⟩, rfl⟩; exact ⟨abs_le.2 h1, abs_le.2 h2⟩
    rw [himg]; exact (isCompact_Icc.prod isCompact_Icc).image e2ProdCLE.symm.continuous
  have hcont_hat : ∀ {g : ℝ × ℝ → ℝ}, ContinuousOn g (sqrSet (2 * Rb)) →
      Continuous (𝓕 (fun u : E2 => (cutField2D ϱ Rb g u : ℂ))) := fun hg =>
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_fst.inner continuous_snd) (cutField2D_integrable ϱ hRb hg).ofReal
  have hint_box : ∀ {g : ℝ × ℝ → ℝ}, ContinuousOn g (sqrSet (2 * Rb)) →
      IntegrableOn (fun w : E2 => Complex.exp (↑(2 * π * ⟪v, w⟫) * I) *
        𝓕 (fun u : E2 => (cutField2D ϱ Rb g u : ℂ)) w) (freqBox2D Λ₀) volume := fun hg =>
    ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_const.inner continuous_id))).mul continuous_const)).mul
      (hcont_hat hg)).continuousOn.integrableOn_compact hbox_comp
  rw [← Complex.sub_re, ← integral_sub (hint_box hf₁) (hint_box hf₂)]
  congr 1
  refine setIntegral_congr_fun (measurableSet_freqBox2D Λ₀) fun w _ => ?_
  rw [hfhat_sub w, mul_sub]

/-- `C^∞` smoothness, oddness, and `C^0 → C^k` bound for `truncField2D ϱ Rb Λ₀ f` from `sup_{sqr (2Rb)} |f|`. -/
theorem truncField2D_smooth_odd_and_sup_bound (ϱ : GevreyBump) {Rb Λ₀ M : ℝ}
    (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) (hM : 0 ≤ M)
    {f : ℝ × ℝ → ℝ} (hf_cont : ContinuousOn f (sqrSet (2 * Rb)))
    (hf_sup : ∀ p ∈ sqrSet (2 * Rb), |f p| ≤ M) :
    ContDiff ℝ ∞ (truncField2D ϱ Rb Λ₀ f) ∧
    (∀ k : ℕ, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (truncField2D ϱ Rb Λ₀ f) p‖ ≤
        (√2) ^ k * (4 * Λ₀ ^ 2) * (2 * π * √2 * Λ₀) ^ k * (16 * Rb ^ 2 * M)) := by
  let Fhat : E2 → ℂ := 𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ))
  have hFhat_cont : Continuous Fhat :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_fst.inner continuous_snd) (cutField2D_integrable ϱ hRb hf_cont).ofReal
  have hbox_comp : IsCompact (freqBox2D Λ₀) := by
    have himg : freqBox2D Λ₀ = e2ProdCLE.symm '' (Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀) := by
      ext w; constructor
      · intro hw; exact ⟨e2ProdCLE w, ⟨abs_le.1 hw.1, abs_le.1 hw.2⟩, e2ProdCLE.symm_apply_apply w⟩
      · rintro ⟨q, ⟨h1, h2⟩, rfl⟩; exact ⟨abs_le.2 h1, abs_le.2 h2⟩
    rw [himg]; exact (isCompact_Icc.prod isCompact_Icc).image e2ProdCLE.symm.continuous
  have hbox_vol : volume.real (freqBox2D Λ₀) = 4 * Λ₀ ^ 2 := by
    have hpre : freqBox2D Λ₀ = e2ProdEquiv ⁻¹' (Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀) := by
      ext w; simp only [freqBox2D, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_Icc,
        abs_le]; change (-Λ₀ ≤ w 0 ∧ w 0 ≤ Λ₀) ∧ -Λ₀ ≤ w 1 ∧ w 1 ≤ Λ₀ ↔ _; tauto
    rw [hpre]
    have h1 := volume_preserving_e2Prod.measure_preimage
      (s := Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀)
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
    rw [Measure.real, h1, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hbox_fin : volume (freqBox2D Λ₀) < ⊤ := hbox_comp.measure_lt_top
  have hpoly_int : ∀ j : ℕ, IntegrableOn (fun w : E2 => (2 * π * ‖w‖) ^ j * ‖Fhat w‖) (freqBox2D Λ₀) volume :=
    fun j => ((continuous_const.mul continuous_norm).pow j |>.mul hFhat_cont.norm).continuousOn.integrableOn_compact hbox_comp
  have hfour_cd : ∀ m : ℕ, ContDiff ℝ m (fourierTrunc2D (freqBox2D Λ₀) (cutField2D ϱ Rb f)) ∧
      ∀ k ≤ m, ∀ v : E2, ‖iteratedFDeriv ℝ k (fourierTrunc2D (freqBox2D Λ₀) (cutField2D ϱ Rb f)) v‖ ≤
        ∫ w in freqBox2D Λ₀, (2 * π * ‖w‖) ^ k * ‖Fhat w‖ := by
    intro m
    have hS := fourierIntegral_contDiff_and_bound (μ := volume.restrict (freqBox2D Λ₀)) (g := Fhat)
      (n := m) hFhat_cont.aestronglyMeasurable (fun j _ => hpoly_int j)
    have htrunc_eq : fourierTrunc2D (freqBox2D Λ₀) (cutField2D ϱ Rb f) =
        Complex.reCLM ∘ (fun v : E2 => ∫ w in freqBox2D Λ₀, Complex.exp (↑(2 * π * ⟪v, w⟫) * I) • Fhat w) := by
      ext v; rfl
    have hnorm_re : ‖Complex.reCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
        simpa [Complex.reCLM_apply] using Complex.abs_re_le_norm z
    refine ⟨by rw [htrunc_eq]; exact Complex.reCLM.contDiff.comp hS.1, fun k hk v => ?_⟩
    rw [htrunc_eq, Complex.reCLM.iteratedFDeriv_comp_left hS.1.contDiffAt (by exact_mod_cast hk)]
    calc ‖Complex.reCLM.compContinuousMultilinearMap
          (iteratedFDeriv ℝ k (fun x => ∫ w in freqBox2D Λ₀, Complex.exp (↑(2 * π * ⟪x, w⟫) * I) • Fhat w) v)‖
        ≤ ‖Complex.reCLM‖ *
          ‖iteratedFDeriv ℝ k (fun x => ∫ w in freqBox2D Λ₀, Complex.exp (↑(2 * π * ⟪x, w⟫) * I) • Fhat w) v‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 1 * ∫ w in freqBox2D Λ₀, (2 * π * ‖w‖) ^ k * ‖Fhat w‖ :=
          mul_le_mul hnorm_re (hS.2 k hk v).2 (norm_nonneg _) zero_le_one
      _ = ∫ w in freqBox2D Λ₀, (2 * π * ‖w‖) ^ k * ‖Fhat w‖ := one_mul _
  refine ⟨contDiff_infty.2 fun m => (hfour_cd m).1.comp e2ProdCLE.symm.contDiff, fun k p => ?_⟩
  have hcomp : truncField2D ϱ Rb Λ₀ f =
      (fourierTrunc2D (freqBox2D Λ₀) (cutField2D ϱ Rb f)) ∘ (e2ProdCLE.symm : ℝ × ℝ →L[ℝ] E2) := rfl
  rw [hcomp, (e2ProdCLE.symm : ℝ × ℝ →L[ℝ] E2).iteratedFDeriv_comp_right (hfour_cd k).1 p le_rfl]
  have hnorm_comp : ‖(iteratedFDeriv ℝ k (fourierTrunc2D (freqBox2D Λ₀) (cutField2D ϱ Rb f))
      (e2ProdCLE.symm p)).compContinuousLinearMap (fun _ => e2ProdCLE.symm.toContinuousLinearMap)‖ ≤
      ‖iteratedFDeriv ℝ k (fourierTrunc2D (freqBox2D Λ₀) (cutField2D ϱ Rb f)) (e2ProdCLE.symm p)‖ *
        (√2) ^ k := by
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : ∏ _j : Fin k, ‖(e2ProdCLE.symm : ℝ × ℝ →L[ℝ] E2)‖ ≤ (√2) ^ k := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg _) norm_e2ProdCLE_symm_le k
    exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
  refine hnorm_comp.trans ?_
  have hint_le : (∫ w in freqBox2D Λ₀, (2 * π * ‖w‖) ^ k * ‖Fhat w‖) ≤
      (4 * Λ₀ ^ 2) * (2 * π * √2 * Λ₀) ^ k * (16 * Rb ^ 2 * M) := by
    have hpt : ∀ w ∈ freqBox2D Λ₀,
        ‖(2 * π * ‖w‖) ^ k * ‖Fhat w‖‖ ≤ (2 * π * √2 * Λ₀) ^ k * (16 * Rb ^ 2 * M) := by
      intro w hw
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hw_norm : ‖w‖ ≤ √2 * Λ₀ := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        have h0 : ‖w 0‖ ^ 2 ≤ Λ₀ ^ 2 := by rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw.1 2
        have h1 : ‖w 1‖ ^ 2 ≤ Λ₀ ^ 2 := by rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw.2 2
        calc √(‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) ≤ √(2 * Λ₀ ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = √2 * √(Λ₀ ^ 2) := Real.sqrt_mul (by norm_num) _
          _ = √2 * Λ₀ := by rw [Real.sqrt_sq hΛ₀]
      have h1 : (2 * π * ‖w‖) ^ k ≤ (2 * π * √2 * Λ₀) ^ k :=
        pow_le_pow_left₀ (by positivity) (by nlinarith [pi_pos]) k
      exact mul_le_mul h1 (norm_fourier_cutField2D_le_sup ϱ hRb hM hf_sup w) (norm_nonneg _) (by positivity)
    calc (∫ w in freqBox2D Λ₀, (2 * π * ‖w‖) ^ k * ‖Fhat w‖)
        ≤ ‖∫ w in freqBox2D Λ₀, (2 * π * ‖w‖) ^ k * ‖Fhat w‖‖ := le_abs_self _
      _ ≤ ((2 * π * √2 * Λ₀) ^ k * (16 * Rb ^ 2 * M)) * volume.real (freqBox2D Λ₀) :=
          norm_setIntegral_le_of_norm_le_const hbox_fin hpt
      _ = (4 * Λ₀ ^ 2) * (2 * π * √2 * Λ₀) ^ k * (16 * Rb ^ 2 * M) := by rw [hbox_vol]; ring
  calc ‖iteratedFDeriv ℝ k (fourierTrunc2D (freqBox2D Λ₀) (cutField2D ϱ Rb f)) (e2ProdCLE.symm p)‖ * (√2) ^ k
      ≤ (∫ w in freqBox2D Λ₀, (2 * π * ‖w‖) ^ k * ‖Fhat w‖) * (√2) ^ k :=
        mul_le_mul_of_nonneg_right ((hfour_cd k).2 k le_rfl _) (by positivity)
    _ ≤ ((4 * Λ₀ ^ 2) * (2 * π * √2 * Λ₀) ^ k * (16 * Rb ^ 2 * M)) * (√2) ^ k :=
        mul_le_mul_of_nonneg_right hint_le (by positivity)
    _ = (√2) ^ k * (4 * Λ₀ ^ 2) * (2 * π * √2 * Λ₀) ^ k * (16 * Rb ^ 2 * M) := by ring

lemma truncField2D_odd (ϱ : GevreyBump) {Rb Λ₀ : ℝ} (hRb : 0 < Rb)
    {f : ℝ × ℝ → ℝ} (hf_cont : ContinuousOn f (sqrSet (2 * Rb)))
    (hodd : ∀ p ∈ sqrSet (2 * Rb), f (-p) = -f p) (p : ℝ × ℝ) :
    truncField2D ϱ Rb Λ₀ f (-p) = -truncField2D ϱ Rb Λ₀ f p := by
  let _ := hRb; let _ := hf_cont
  unfold truncField2D
  rw [map_neg]
  have hsymm : ∀ w : E2, -w ∈ freqBox2D Λ₀ ↔ w ∈ freqBox2D Λ₀ := fun w => by
    simp [freqBox2D, abs_neg]
  exact (fourierTrunc2D_real_and_odd (measurableSet_freqBox2D Λ₀) hsymm
    (cutField2D_odd ϱ Rb hodd) (e2ProdCLE.symm p)).2

/-- **Global `C^m` bound AND exponentially small `C^m` truncation error on `sqrSet (Rb / 2)`**
for `truncField2D ϱ Rb Λ₀ f` (`(e:earlyfield)`, `sqg.tex` l.2275–2279). -/
theorem truncField2D_gevrey_cm_and_err (ϱ : GevreyBump) {Rb size CV d Cϱ Λ₀ : ℝ}
    (hRb : 0 < Rb) (hsize : 0 ≤ size) (hCV : 0 < CV) (hd : 0 < d) (hdRb : d ≤ 2 * Rb)
    (hCϱ : 0 < Cϱ) (_hΛ₀ : 0 ≤ Λ₀)
    (hϱ_gev : ∀ (n : ℕ) (x : ℝ), |iteratedDeriv n ϱ.toFun x| ≤ Cϱ ^ (n + 1) * (n.factorial : ℝ) ^ 2)
    {f : ℝ × ℝ → ℝ} (hf_cd : ContDiffOn ℝ ∞ f (sqrSet (2 * Rb)))
    (hf_bd : ∀ (n : ℕ), ∀ p ∈ sqrSet (2 * Rb),
      ‖iteratedFDerivWithin ℝ n f (sqrSet (2 * Rb)) p‖ ≤
        size * CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n) (k : ℕ) :
    let Ctot := cutGevreyConst Cϱ CV
    let α := (2 / exp 1) * √(π * d / Ctot)
    let K_int := (16 * Rb ^ 2 * size * Ctot * exp 2) * (2 * π * √2) ^ k *
      (((Nat.factorial (2 * k) : ℝ) / (α / 4) ^ (2 * k)) * (16384 / α ^ 4))
    (∫ w : E2, (2 * π * ‖w‖) ^ k * ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) w‖) ≤
      (16 * Rb ^ 2 * size * Ctot * exp 2) * (2 * π) ^ k *
        (((Nat.factorial (2 * k) : ℝ) / (α / 4) ^ (2 * k)) * (16384 / α ^ 4)) ∧
    (∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ k (truncField2D ϱ Rb Λ₀ f) p‖ ≤ K_int) ∧
    (∀ p ∈ sqrSet (Rb / 2),
      ‖iteratedFDerivWithin ℝ k (fun q => truncField2D ϱ Rb Λ₀ f q - f q) (sqrSet (Rb / 2)) p‖ ≤
        K_int * exp (-(α / 2) * √Λ₀)) := by
  intro Ctot α K_int
  have hCtot : 0 < Ctot := cutGevreyConst_pos Cϱ CV
  have hα : 0 < α := by positivity
  let Fhat : E2 → ℂ := 𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ))
  have hFhat_cont : Continuous Fhat :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_fst.inner continuous_snd) (cutField2D_integrable ϱ hRb hf_cd.continuousOn).ofReal
  have hdec : ∀ w : E2, ‖Fhat w‖ ≤ (16 * Rb ^ 2 * size * Ctot * exp 2) *
      exp (-α * √(|w 0| + |w 1|)) := fun w => by
    have h1 := cutField2D_fourier_decay ϱ hRb hsize hCV hd hdRb hCϱ hϱ_gev hf_cd hf_bd w
    refine h1.trans_eq ?_
    congr 2
    have hsq : √(π * d * (|w 0| + |w 1|) / Ctot) = √(π * d / Ctot) * √(|w 0| + |w 1|) := by
      rw [show π * d * (|w 0| + |w 1|) / Ctot = (π * d / Ctot) * (|w 0| + |w 1|) by ring,
        Real.sqrt_mul (by positivity)]
    rw [hsq]; dsimp only [α]; ring
  have hw_le : ∀ w : E2, ‖w‖ ≤ |w 0| + |w 1| := fun w => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
    have hsq : |w 0| ^ 2 + |w 1| ^ 2 ≤ (|w 0| + |w 1|) ^ 2 := by
      nlinarith [abs_nonneg (w 0), abs_nonneg (w 1)]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hhat_int : ∀ j : ℕ, Integrable (fun w : E2 => (2 * π * ‖w‖) ^ j * ‖Fhat w‖) volume ∧
      (∫ w in (freqBox2D Λ₀)ᶜ, (2 * π * ‖w‖) ^ j * ‖Fhat w‖) ≤
        (16 * Rb ^ 2 * size * Ctot * exp 2) * (2 * π) ^ j *
          (((Nat.factorial (2 * j) : ℝ) / (α / 4) ^ (2 * j)) * (16384 / α ^ 4)) *
          exp (-(α / 2) * √Λ₀) := by
    intro j
    obtain ⟨htail_int, htail_bd⟩ := gevrey_2d_tail_integral_bound (Λ := Λ₀) hα j
    set A := (16 * Rb ^ 2 * size * Ctot * exp 2) * (2 * π) ^ j
    have hA_nn : 0 ≤ A := by positivity
    have hdom : ∀ w : E2, (2 * π * ‖w‖) ^ j * ‖Fhat w‖ ≤
        A * ((|w 0| + |w 1|) ^ j * exp (-α * √(|w 0| + |w 1|))) := fun w => by
      have h1 : (2 * π * ‖w‖) ^ j ≤ (2 * π) ^ j * (|w 0| + |w 1|) ^ j := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hw_le w) j) (by positivity)
      calc (2 * π * ‖w‖) ^ j * ‖Fhat w‖
          ≤ ((2 * π) ^ j * (|w 0| + |w 1|) ^ j) *
              ((16 * Rb ^ 2 * size * Ctot * exp 2) * exp (-α * √(|w 0| + |w 1|))) :=
            mul_le_mul h1 (hdec w) (norm_nonneg _) (by positivity)
        _ = A * ((|w 0| + |w 1|) ^ j * exp (-α * √(|w 0| + |w 1|))) := by dsimp only [A]; ring
    have hint_j : Integrable (fun w : E2 => (2 * π * ‖w‖) ^ j * ‖Fhat w‖) volume :=
      (htail_int.const_mul A).mono'
        (((continuous_const.mul continuous_norm).pow j |>.mul hFhat_cont.norm).aestronglyMeasurable)
        (ae_of_all _ fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hdom w)
    refine ⟨hint_j, ?_⟩
    have hmono : (∫ w in (freqBox2D Λ₀)ᶜ, (2 * π * ‖w‖) ^ j * ‖Fhat w‖) ≤
        ∫ w in (freqBox2D Λ₀)ᶜ, A * ((|w 0| + |w 1|) ^ j * exp (-α * √(|w 0| + |w 1|))) :=
      setIntegral_mono_on hint_j.integrableOn (htail_int.const_mul A).integrableOn
        (measurableSet_freqBox2D Λ₀).compl fun w _ => hdom w
    refine hmono.trans ?_
    rw [integral_const_mul]
    calc A * (∫ w in (freqBox2D Λ₀)ᶜ, (|w 0| + |w 1|) ^ j * exp (-α * √(|w 0| + |w 1|)))
        ≤ A * ((((Nat.factorial (2 * j) : ℝ) / (α / 4) ^ (2 * j)) * (16384 / α ^ 4)) *
            exp (-(α / 2) * √Λ₀)) := mul_le_mul_of_nonneg_left htail_bd hA_nn
      _ = _ := by dsimp only [A]; ring
  -- Also full-plane integral bound (using `Λ = 0` in `gevrey_2d_tail_integral_bound`, plus `w = 0` has measure 0!)
  have hfull_bd : (∫ w : E2, (2 * π * ‖w‖) ^ k * ‖Fhat w‖) ≤
      (16 * Rb ^ 2 * size * Ctot * exp 2) * (2 * π) ^ k *
        (((Nat.factorial (2 * k) : ℝ) / (α / 4) ^ (2 * k)) * (16384 / α ^ 4)) := by
    have h0 := (gevrey_2d_tail_integral_bound (Λ := 0) hα k)
    have hzero : volume ({w : E2 | |w 0| ≤ (0 : ℝ) ∧ |w 1| ≤ (0 : ℝ)}) = 0 := by
      have heq : {w : E2 | |w 0| ≤ (0 : ℝ) ∧ |w 1| ≤ (0 : ℝ)} = {(0 : E2)} := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, abs_nonpos_iff]
        constructor
        · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption
        · rintro rfl; simp
      rw [heq]
      have hpre : ({(0 : E2)} : Set E2) = e2ProdEquiv ⁻¹' ({(0 : ℝ × ℝ)} : Set (ℝ × ℝ)) := by
        ext w; simp only [Set.mem_singleton_iff, Set.mem_preimage]
        constructor
        · rintro rfl; rfl
        · intro h; exact e2ProdEquiv.injective h
      rw [hpre, volume_preserving_e2Prod.measure_preimage (measurableSet_singleton _).nullMeasurableSet]
      exact volume_singleton_prod_zero
    have huniv : ({w : E2 | |w 0| ≤ (0 : ℝ) ∧ |w 1| ≤ (0 : ℝ)})ᶜ =ᵐ[volume] (Set.univ : Set E2) :=
      ae_eq_univ.2 (by rw [compl_compl]; exact hzero)
    have hfull_tail : (∫ w : E2, (|w 0| + |w 1|) ^ k * exp (-α * √(|w 0| + |w 1|))) ≤
        ((Nat.factorial (2 * k) : ℝ) / (α / 4) ^ (2 * k)) * (16384 / α ^ 4) := by
      have h1 := h0.2
      rw [setIntegral_congr_set huniv, Measure.restrict_univ, Real.sqrt_zero, mul_zero, exp_zero, mul_one] at h1
      exact h1
    set A := (16 * Rb ^ 2 * size * Ctot * exp 2) * (2 * π) ^ k
    have hA_nn : 0 ≤ A := by positivity
    have hmono : (∫ w : E2, (2 * π * ‖w‖) ^ k * ‖Fhat w‖) ≤
        ∫ w : E2, A * ((|w 0| + |w 1|) ^ k * exp (-α * √(|w 0| + |w 1|))) :=
      integral_mono (hhat_int k).1 (h0.1.const_mul A) fun w => by
        have h1 : (2 * π * ‖w‖) ^ k ≤ (2 * π) ^ k * (|w 0| + |w 1|) ^ k := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hw_le w) k) (by positivity)
        calc (2 * π * ‖w‖) ^ k * ‖Fhat w‖
            ≤ ((2 * π) ^ k * (|w 0| + |w 1|) ^ k) *
                ((16 * Rb ^ 2 * size * Ctot * exp 2) * exp (-α * √(|w 0| + |w 1|))) :=
              mul_le_mul h1 (hdec w) (norm_nonneg _) (by positivity)
          _ = A * ((|w 0| + |w 1|) ^ k * exp (-α * √(|w 0| + |w 1|))) := by dsimp only [A]; ring
    rw [integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left hfull_tail hA_nn)
  have hcm := fourierTrunc2D_cm_bounds (measurableSet_freqBox2D Λ₀)
    (cutField2D_continuous ϱ hRb hf_cd.continuousOn)
    (cutField2D_integrable ϱ hRb hf_cd.continuousOn) (m := k) (fun j _ => (hhat_int j).1)
  refine ⟨hfull_bd, fun p => ?_, fun p hp => ?_⟩
  · have hcomp : truncField2D ϱ Rb Λ₀ f =
        (fourierTrunc2D (freqBox2D Λ₀) (cutField2D ϱ Rb f)) ∘ (e2ProdCLE.symm : ℝ × ℝ →L[ℝ] E2) := rfl
    rw [hcomp, (e2ProdCLE.symm : ℝ × ℝ →L[ℝ] E2).iteratedFDeriv_comp_right hcm.1 p le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : ∏ _j : Fin k, ‖(e2ProdCLE.symm : ℝ × ℝ →L[ℝ] E2)‖ ≤ (√2) ^ k := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg _) norm_e2ProdCLE_symm_le k
    have hleS : (∫ w in freqBox2D Λ₀, (2 * π * ‖w‖) ^ k * ‖Fhat w‖) ≤
        ∫ w : E2, (2 * π * ‖w‖) ^ k * ‖Fhat w‖ :=
      setIntegral_le_integral (hhat_int k).1 (ae_of_all _ fun _ => by positivity)
    calc ‖iteratedFDeriv ℝ k (fourierTrunc2D (freqBox2D Λ₀) (cutField2D ϱ Rb f)) (e2ProdCLE.symm p)‖ *
          ∏ _j : Fin k, ‖(e2ProdCLE.symm : ℝ × ℝ →L[ℝ] E2)‖
        ≤ (∫ w : E2, (2 * π * ‖w‖) ^ k * ‖Fhat w‖) * (√2) ^ k :=
          mul_le_mul ((hcm.2.1 k le_rfl _).trans hleS) hprod (by positivity) (integral_nonneg fun _ => by positivity)
      _ ≤ ((16 * Rb ^ 2 * size * Ctot * exp 2) * (2 * π) ^ k *
            (((Nat.factorial (2 * k) : ℝ) / (α / 4) ^ (2 * k)) * (16384 / α ^ 4))) * (√2) ^ k :=
          mul_le_mul_of_nonneg_right hfull_bd (by positivity)
      _ = K_int := by dsimp only [K_int]; rw [mul_pow]; ring
  · -- On `sqrSet (Rb / 2)`, `cutField2D ϱ Rb f (e2ProdCLE.symm q) = f q` on an open neighborhood `|q.1| < Rb ∧ |q.2| < Rb`!
    let V : Set (ℝ × ℝ) := {q : ℝ × ℝ | |q.1| < Rb ∧ |q.2| < Rb}
    have hV_open : IsOpen V :=
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
    have hpV : p ∈ V := ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have hdiff_cd : ContDiff ℝ k (fun q : ℝ × ℝ =>
        fourierTrunc2D (freqBox2D Λ₀) (cutField2D ϱ Rb f) (e2ProdCLE.symm q) -
          cutField2D ϱ Rb f (e2ProdCLE.symm q)) :=
      (hcm.1.sub ((cutField2D_contDiff ϱ hRb hf_cd).of_le (by exact_mod_cast le_top))).comp e2ProdCLE.symm.contDiff
    have hev : (fun q : ℝ × ℝ => truncField2D ϱ Rb Λ₀ f q - f q) =ᶠ[𝓝 p]
        fun q => fourierTrunc2D (freqBox2D Λ₀) (cutField2D ϱ Rb f) (e2ProdCLE.symm q) -
          cutField2D ϱ Rb f (e2ProdCLE.symm q) := by
      filter_upwards [hV_open.mem_nhds hpV] with q hq
      unfold truncField2D
      have hcut : cutField2D ϱ Rb f (e2ProdCLE.symm q) = f q :=
        cutField2D_eq_on_half ϱ hRb f hq.1.le hq.2.le
      rw [hcut]
    have hfw_eq : iteratedFDerivWithin ℝ k (fun q => truncField2D ϱ Rb Λ₀ f q - f q) (sqrSet (Rb / 2)) p =
        iteratedFDeriv ℝ k (fun q => fourierTrunc2D (freqBox2D Λ₀) (cutField2D ϱ Rb f) (e2ProdCLE.symm q) -
          cutField2D ϱ Rb f (e2ProdCLE.symm q)) p := by
      have h1 : iteratedFDerivWithin ℝ k (fun q => truncField2D ϱ Rb Λ₀ f q - f q) (sqrSet (Rb / 2)) p =
          iteratedFDerivWithin ℝ k (fun q => fourierTrunc2D (freqBox2D Λ₀) (cutField2D ϱ Rb f) (e2ProdCLE.symm q) -
            cutField2D ϱ Rb f (e2ProdCLE.symm q)) (sqrSet (Rb / 2)) p :=
        (hev.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq (by
          have hcut : cutField2D ϱ Rb f (e2ProdCLE.symm p) = f p :=
            cutField2D_eq_on_half ϱ hRb f (v := e2ProdCLE.symm p)
              (by change |p.1| ≤ Rb; linarith [hp.1]) (by change |p.2| ≤ Rb; linarith [hp.2])
          unfold truncField2D
          rw [hcut]) k
      rw [h1]
      exact iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_sqrSet (by linarith))
        hdiff_cd.contDiffAt hp
    rw [hfw_eq]
    have hcomp_diff : (fun q : ℝ × ℝ =>
        fourierTrunc2D (freqBox2D Λ₀) (cutField2D ϱ Rb f) (e2ProdCLE.symm q) -
          cutField2D ϱ Rb f (e2ProdCLE.symm q)) =
        (fun x : E2 => fourierTrunc2D (freqBox2D Λ₀) (cutField2D ϱ Rb f) x - cutField2D ϱ Rb f x) ∘
          (e2ProdCLE.symm : ℝ × ℝ →L[ℝ] E2) := rfl
    rw [hcomp_diff, (e2ProdCLE.symm : ℝ × ℝ →L[ℝ] E2).iteratedFDeriv_comp_right
      (hcm.1.sub ((cutField2D_contDiff ϱ hRb hf_cd).of_le (by exact_mod_cast le_top))) p le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : ∏ _j : Fin k, ‖(e2ProdCLE.symm : ℝ × ℝ →L[ℝ] E2)‖ ≤ (√2) ^ k := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg _) norm_e2ProdCLE_symm_le k
    calc ‖iteratedFDeriv ℝ k (fun x : E2 => fourierTrunc2D (freqBox2D Λ₀) (cutField2D ϱ Rb f) x -
            cutField2D ϱ Rb f x) (e2ProdCLE.symm p)‖ *
          ∏ _j : Fin k, ‖(e2ProdCLE.symm : ℝ × ℝ →L[ℝ] E2)‖
        ≤ (∫ w in (freqBox2D Λ₀)ᶜ, (2 * π * ‖w‖) ^ k * ‖Fhat w‖) * (√2) ^ k :=
          mul_le_mul (hcm.2.2 k le_rfl _) hprod (by positivity) (setIntegral_nonneg (measurableSet_freqBox2D Λ₀).compl fun _ _ => by positivity)
      _ ≤ ((16 * Rb ^ 2 * size * Ctot * exp 2) * (2 * π) ^ k *
            (((Nat.factorial (2 * k) : ℝ) / (α / 4) ^ (2 * k)) * (16384 / α ^ 4)) *
            exp (-(α / 2) * √Λ₀)) * (√2) ^ k :=
          mul_le_mul_of_nonneg_right (hhat_int k).2 (by positivity)
      _ = K_int * exp (-(α / 2) * √Λ₀) := by dsimp only [K_int]; rw [mul_pow]; ring

end GevreyCutoff2D

/-! ### 2. Early vertical-Fourier field composition `fieldCompLine` -/

section FieldCompLine

private lemma cont_uncurry2_fp {α β γ δ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] [TopologicalSpace δ] {G : β × γ → δ} (hG : Continuous G)
    {a : α → β} (ha : Continuous a) {b : α → γ} (hb : Continuous b) :
    Continuous (fun x => G (a x, b x)) :=
  hG.comp (ha.prodMk hb)

variable {i : ℕ} {lo hi ρ : ℝ}

/-- Fixed vertical-frequency slice `ξ ↦ 1_{|ξ| ≤ Λ₀} 𝓕(cutField2D)(ξ, η) • expJet (2π η)`
in `WienerLine ρ (JetC i lo hi)`. -/
def fieldSliceLine (ϱ : GevreyBump) {Rb Λ₀ : ℝ} (hRb : 0 < Rb) (_hΛ₀ : 0 ≤ Λ₀)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb))) (η : ℝ) :
    WienerLine ρ (JetC i lo hi) :=
  let Fhat : E2 → ℂ := 𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ))
  have hFhat_cont : Continuous Fhat :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_fst.inner continuous_snd) (cutField2D_integrable ϱ hRb hf).ofReal
  let g : ℝ → JetC i lo hi :=
    (Set.Icc (-Λ₀) Λ₀).indicator
      (fun ξ => Fhat (e2ProdCLE.symm (ξ, η)) • (JetC.expJet (2 * π * η) : JetC i lo hi))
  have hcont_inner : Continuous (fun ξ : ℝ =>
      Fhat (e2ProdCLE.symm (ξ, η)) • (JetC.expJet (2 * π * η) : JetC i lo hi)) :=
    (hFhat_cont.comp (e2ProdCLE.symm.continuous.comp (continuous_id.prodMk continuous_const))).smul
      continuous_const
  have hmeas : AEStronglyMeasurable g volume :=
    hcont_inner.aestronglyMeasurable.indicator measurableSet_Icc
  have hint : Integrable (fun ξ : ℝ => exp (ρ * |ξ|) * ‖g ξ‖) volume := by
    have hcont_w : Continuous (fun ξ : ℝ =>
        exp (ρ * |ξ|) * ‖Fhat (e2ProdCLE.symm (ξ, η)) • (JetC.expJet (2 * π * η) : JetC i lo hi)‖) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul hcont_inner.norm
    have h1 : IntegrableOn (fun ξ : ℝ =>
        exp (ρ * |ξ|) * ‖Fhat (e2ProdCLE.symm (ξ, η)) • (JetC.expJet (2 * π * η) : JetC i lo hi)‖)
        (Set.Icc (-Λ₀) Λ₀) volume := hcont_w.continuousOn.integrableOn_Icc
    have heq : (fun ξ : ℝ => exp (ρ * |ξ|) * ‖g ξ‖) =
        (Set.Icc (-Λ₀) Λ₀).indicator (fun ξ =>
          exp (ρ * |ξ|) * ‖Fhat (e2ProdCLE.symm (ξ, η)) • (JetC.expJet (2 * π * η) : JetC i lo hi)‖) := by
      ext ξ
      by_cases hξ : ξ ∈ Set.Icc (-Λ₀) Λ₀
      · simp [g, hξ]
      · simp [g, hξ]
    rw [heq]
    exact (integrable_indicator_iff measurableSet_Icc).2 h1
  wienerLineOf g hmeas hint

lemma fieldSliceLine_ae_eq (ϱ : GevreyBump) {Rb Λ₀ : ℝ} (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb))) (η : ℝ) :
    ∀ᵐ ξ ∂volume, (fieldSliceLine (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf η : ℝ → JetC i lo hi) ξ =
      (Set.Icc (-Λ₀) Λ₀).indicator
        (fun ξ => 𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) (e2ProdCLE.symm (ξ, η)) •
          JetC.expJet (2 * π * η)) ξ := by
  unfold fieldSliceLine
  exact wienerLineOf_coeFn_ae _ _

lemma fieldSliceLine_norm_le (hρ : 0 ≤ ρ) (ϱ : GevreyBump) {Rb Λ₀ : ℝ} (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb))) (η : ℝ) :
    ‖fieldSliceLine (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf η‖ ≤
      exp (ρ * Λ₀ + 2 * π * |η|) *
        ∫ ξ in Set.Icc (-Λ₀) Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) (e2ProdCLE.symm (ξ, η))‖ := by
  let Fhat : E2 → ℂ := 𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ))
  have hFhat_cont : Continuous Fhat :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_fst.inner continuous_snd) (cutField2D_integrable ϱ hRb hf).ofReal
  have hint_F : IntegrableOn (fun ξ : ℝ => ‖Fhat (e2ProdCLE.symm (ξ, η))‖) (Set.Icc (-Λ₀) Λ₀) volume :=
    (hFhat_cont.comp (e2ProdCLE.symm.continuous.comp (continuous_id.prodMk continuous_const))).norm.continuousOn.integrableOn_Icc
  rw [wienerLine_norm_eq]
  have h1 : (∫ ξ : ℝ, exp (ρ * |ξ|) * ‖(fieldSliceLine (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf η : ℝ → JetC i lo hi) ξ‖) =
      ∫ ξ in Set.Icc (-Λ₀) Λ₀, exp (ρ * |ξ|) * ‖Fhat (e2ProdCLE.symm (ξ, η)) • (JetC.expJet (2 * π * η) : JetC i lo hi)‖ := by
    have hae := fieldSliceLine_ae_eq (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf η
    have h2 : (∫ ξ : ℝ, exp (ρ * |ξ|) * ‖(fieldSliceLine (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf η : ℝ → JetC i lo hi) ξ‖) =
        ∫ ξ : ℝ, (Set.Icc (-Λ₀) Λ₀).indicator
          (fun ξ => exp (ρ * |ξ|) * ‖Fhat (e2ProdCLE.symm (ξ, η)) • (JetC.expJet (2 * π * η) : JetC i lo hi)‖) ξ := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with ξ hξ
      rw [hξ]
      by_cases hm : ξ ∈ Set.Icc (-Λ₀) Λ₀ <;> simp [hm, Fhat]
    rw [h2, integral_indicator measurableSet_Icc]
  rw [h1, ← integral_const_mul]
  have hint_L : IntegrableOn (fun ξ : ℝ => exp (ρ * |ξ|) *
      ‖Fhat (e2ProdCLE.symm (ξ, η)) • (JetC.expJet (2 * π * η) : JetC i lo hi)‖) (Set.Icc (-Λ₀) Λ₀) volume :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
      ((hFhat_cont.comp (e2ProdCLE.symm.continuous.comp (continuous_id.prodMk continuous_const))).smul
        continuous_const).norm).continuousOn.integrableOn_Icc
  refine setIntegral_mono_on hint_L (hint_F.const_mul _) measurableSet_Icc fun ξ hξ => ?_
  rw [norm_smul]
  have hξ_abs : |ξ| ≤ Λ₀ := abs_le.2 hξ
  have hexp_w : exp (ρ * |ξ|) ≤ exp (ρ * Λ₀) := exp_le_exp.2 (mul_le_mul_of_nonneg_left hξ_abs hρ)
  have hexp_j : ‖(JetC.expJet (2 * π * η) : JetC i lo hi)‖ ≤ exp (2 * π * |η|) := by
    have h := JetC.expJet_norm_le (i := i) (lo := lo) (hi := hi) (2 * π * η)
    rwa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h
  calc exp (ρ * |ξ|) * (‖Fhat (e2ProdCLE.symm (ξ, η))‖ * ‖(JetC.expJet (2 * π * η) : JetC i lo hi)‖)
      ≤ exp (ρ * Λ₀) * (‖Fhat (e2ProdCLE.symm (ξ, η))‖ * exp (2 * π * |η|)) := by gcongr
    _ = exp (ρ * Λ₀ + 2 * π * |η|) * ‖Fhat (e2ProdCLE.symm (ξ, η))‖ := by rw [exp_add]; ring

lemma fieldSliceLine_continuous_eta (ϱ : GevreyBump) {Rb Λ₀ : ℝ} (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb))) :
    Continuous (fun η : ℝ => fieldSliceLine (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf η) := by
  let Fhat : E2 → ℂ := 𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ))
  have hFhat_cont : Continuous Fhat :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_fst.inner continuous_snd) (cutField2D_integrable ϱ hRb hf).ofReal
  rw [continuous_iff_continuousAt]
  intro η₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  -- On `|η - η₀| ≤ 1`, `Fhat(ξ, η) • expJet(2π η)` is continuous on compact `[-Λ₀, Λ₀] × [η₀ - 1, η₀ + 1]`
  let Kset : Set (ℝ × ℝ) := Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (η₀ - 1) (η₀ + 1)
  have hK_comp : IsCompact Kset := isCompact_Icc.prod isCompact_Icc
  let Φ : ℝ × ℝ → JetC i lo hi := fun p =>
    Fhat (e2ProdCLE.symm p) • (JetC.expJet (2 * π * p.2) : JetC i lo hi)
  have hΦ_cont : Continuous Φ :=
    (hFhat_cont.comp e2ProdCLE.symm.continuous).smul
      (JetC.expJet_continuous.comp (continuous_const.mul continuous_snd))
  have hΦ_unif : UniformContinuousOn Φ Kset := hK_comp.uniformContinuousOn_of_continuous hΦ_cont.continuousOn
  set W : ℝ := exp (|ρ| * Λ₀) * (2 * Λ₀ + 1)
  have hW_pos : 0 < W := by positivity
  rw [Metric.uniformContinuousOn_iff] at hΦ_unif
  obtain ⟨δ, hδ_pos, hδ⟩ := hΦ_unif (ε / (2 * W)) (by positivity)
  have hopen : IsOpen {η : ℝ | |η - η₀| < min 1 δ} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  filter_upwards [hopen.mem_nhds (by simp [hδ_pos])] with η hη
  have hη1 : |η - η₀| ≤ 1 := (lt_of_lt_of_le hη (min_le_left _ _)).le
  have hηδ : |η - η₀| < δ := lt_of_lt_of_le hη (min_le_right _ _)
  rw [dist_eq_norm, wienerLine_norm_eq]
  have hdiff : (∫ ξ : ℝ, exp (ρ * |ξ|) *
        ‖((fieldSliceLine (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf η -
          fieldSliceLine (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf η₀ :
          WienerLine ρ (JetC i lo hi)) : ℝ → JetC i lo hi) ξ‖) =
      ∫ ξ in Set.Icc (-Λ₀) Λ₀, exp (ρ * |ξ|) * ‖Φ (ξ, η) - Φ (ξ, η₀)‖ := by
    have hsub_ae := (ae_lineWeight_iff _).1
      (Lp.coeFn_sub (fieldSliceLine (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf η)
        (fieldSliceLine (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf η₀))
    have h1 := fieldSliceLine_ae_eq (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf η
    have h2 := fieldSliceLine_ae_eq (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf η₀
    have heq : (∫ ξ : ℝ, exp (ρ * |ξ|) *
          ‖((fieldSliceLine (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf η -
            fieldSliceLine (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf η₀ :
            WienerLine ρ (JetC i lo hi)) : ℝ → JetC i lo hi) ξ‖) =
        ∫ ξ : ℝ, (Set.Icc (-Λ₀) Λ₀).indicator
          (fun ξ => exp (ρ * |ξ|) * ‖Φ (ξ, η) - Φ (ξ, η₀)‖) ξ := by
      refine integral_congr_ae ?_
      filter_upwards [hsub_ae, h1, h2] with ξ hs ha hb
      rw [hs, Pi.sub_apply, ha, hb]
      by_cases hm : ξ ∈ Set.Icc (-Λ₀) Λ₀ <;> simp [hm, Φ, Fhat]
    rw [heq, integral_indicator measurableSet_Icc]
  rw [hdiff]
  have hpt : ∀ ξ ∈ Set.Icc (-Λ₀) Λ₀,
      ‖exp (ρ * |ξ|) * ‖Φ (ξ, η) - Φ (ξ, η₀)‖‖ ≤ exp (|ρ| * Λ₀) * (ε / (2 * W)) := by
    intro ξ hξ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hdist_p : dist (ξ, η) (ξ, η₀) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa using hδ_pos, by simpa [Real.dist_eq] using hηδ⟩
    have hmem1 : (ξ, η) ∈ Kset := ⟨hξ, by rw [Set.mem_Icc]; rw [abs_le] at hη1; constructor <;> linarith⟩
    have hmem0 : (ξ, η₀) ∈ Kset := ⟨hξ, by simp⟩
    have hΦ_lt : ‖Φ (ξ, η) - Φ (ξ, η₀)‖ < ε / (2 * W) := by
      simpa [dist_eq_norm] using hδ (ξ, η) hmem1 (ξ, η₀) hmem0 hdist_p
    have hexp_le : exp (ρ * |ξ|) ≤ exp (|ρ| * Λ₀) := by
      apply exp_le_exp.2
      calc ρ * |ξ| ≤ |ρ| * |ξ| := mul_le_mul_of_nonneg_right (le_abs_self ρ) (abs_nonneg _)
        _ ≤ |ρ| * Λ₀ := mul_le_mul_of_nonneg_left (abs_le.2 hξ) (abs_nonneg ρ)
    exact mul_le_mul hexp_le hΦ_lt.le (norm_nonneg _) (exp_pos _).le
  have hfin : volume (Set.Icc (-Λ₀) Λ₀) < ⊤ := by simp
  have hvol : volume.real (Set.Icc (-Λ₀) Λ₀) = 2 * Λ₀ := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  calc (∫ ξ in Set.Icc (-Λ₀) Λ₀, exp (ρ * |ξ|) * ‖Φ (ξ, η) - Φ (ξ, η₀)‖)
      ≤ ‖∫ ξ in Set.Icc (-Λ₀) Λ₀, exp (ρ * |ξ|) * ‖Φ (ξ, η) - Φ (ξ, η₀)‖‖ := le_abs_self _
    _ ≤ (exp (|ρ| * Λ₀) * (ε / (2 * W))) * volume.real (Set.Icc (-Λ₀) Λ₀) :=
        norm_setIntegral_le_of_norm_le_const hfin hpt
    _ = (exp (|ρ| * Λ₀) * (2 * Λ₀)) * (ε / (2 * W)) := by rw [hvol]; ring
    _ ≤ W * (ε / (2 * W)) := by
        gcongr; dsimp only [W]; nlinarith [exp_pos (|ρ| * Λ₀)]
    _ = ε / 2 := by field_simp [hW_pos.ne']
    _ < ε := by linarith

lemma fieldSliceLine_sub_f (ϱ : GevreyBump) {Rb Λ₀ : ℝ} (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : ContinuousOn f₁ (sqrSet (2 * Rb)))
    (hf₂ : ContinuousOn f₂ (sqrSet (2 * Rb))) (η : ℝ) :
    fieldSliceLine (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf₁ η -
      fieldSliceLine (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf₂ η =
    fieldSliceLine (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ (hf₁.sub hf₂) η := by
  have hint1 : Integrable (fun u : E2 => (cutField2D ϱ Rb f₁ u : ℂ)) volume :=
    (cutField2D_integrable ϱ hRb hf₁).ofReal
  have hint2 : Integrable (fun u : E2 => (cutField2D ϱ Rb f₂ u : ℂ)) volume :=
    (cutField2D_integrable ϱ hRb hf₂).ofReal
  have hfhat_sub : ∀ w : E2, 𝓕 (fun u : E2 => (cutField2D ϱ Rb (fun q => f₁ q - f₂ q) u : ℂ)) w =
      𝓕 (fun u : E2 => (cutField2D ϱ Rb f₁ u : ℂ)) w -
        𝓕 (fun u : E2 => (cutField2D ϱ Rb f₂ u : ℂ)) w := fun w => by
    have hfun : (fun u : E2 => (cutField2D ϱ Rb (fun q => f₁ q - f₂ q) u : ℂ)) =
        (fun u => (cutField2D ϱ Rb f₁ u : ℂ)) - (fun u => (cutField2D ϱ Rb f₂ u : ℂ)) := by
      ext u; simp [cutField2D_sub]
    rw [hfun]
    simp only [Real.fourier_eq', Pi.sub_apply, smul_sub]
    have hcont_exp : Continuous (fun u : E2 => Complex.exp (↑(-2 * π * ⟪u, w⟫) * I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
    have h1 : Integrable (fun u : E2 => Complex.exp (↑(-2 * π * ⟪u, w⟫) * I) • (cutField2D ϱ Rb f₁ u : ℂ)) volume :=
      hint1.norm.mono' (hcont_exp.aestronglyMeasurable.smul hint1.aestronglyMeasurable)
        (ae_of_all _ fun u => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
    have h2 : Integrable (fun u : E2 => Complex.exp (↑(-2 * π * ⟪u, w⟫) * I) • (cutField2D ϱ Rb f₂ u : ℂ)) volume :=
      hint2.norm.mono' (hcont_exp.aestronglyMeasurable.smul hint2.aestronglyMeasurable)
        (ae_of_all _ fun u => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
    exact integral_sub h1 h2
  apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
  filter_upwards [(ae_lineWeight_iff _).1 (Lp.coeFn_sub
      (fieldSliceLine (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf₁ η)
      (fieldSliceLine (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf₂ η)),
    fieldSliceLine_ae_eq (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf₁ η,
    fieldSliceLine_ae_eq (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf₂ η,
    fieldSliceLine_ae_eq (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ (hf₁.sub hf₂) η]
    with ξ hsub h1 h2 h12
  rw [hsub, Pi.sub_apply, h1, h2, h12]
  by_cases hm : ξ ∈ Set.Icc (-Λ₀) Λ₀
  · simp only [Set.indicator_of_mem hm, ← sub_smul]
    congr 1
    exact (hfhat_sub (e2ProdCLE.symm (ξ, η))).symm
  · simp [hm]

/-- Continuity of `w ↦ expCompLine hρ w (F w) Z` when `F : ℝ → WienerLine ρ (JetC i lo hi)` is continuous. -/
private lemma expCompLine_continuous_param (hρ : 0 ≤ ρ)
    {F : ℝ → WienerLine ρ (JetC i lo hi)} (hF : Continuous F)
    (Z : WienerLine ρ (JetC i lo hi)) :
    Continuous (fun η : ℝ => expCompLine hρ (2 * π * η) (F η) Z) := by
  rw [continuous_iff_continuousAt]
  intro η₀
  -- Weierstrass M-test on `Set.Icc (η₀ - 1) (η₀ + 1)`
  let K : Set ℝ := Set.Icc (η₀ - 1) (η₀ + 1)
  have hK_mem : K ∈ 𝓝 η₀ := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨MF, hMF_nn, hMF⟩ : ∃ MF ≥ 0, ∀ η ∈ K, ‖F η‖ ≤ MF := by
    obtain ⟨η₁, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 (by linarith : η₀ - 1 ≤ η₀ + 1))
      hF.norm.continuousOn
    exact ⟨‖F η₁‖, norm_nonneg _, fun η hη => hmax hη⟩
  set W : ℝ := 2 * π * (|η₀| + 1)
  have hW_nn : 0 ≤ W := by positivity
  let term : ℕ → ℝ → WienerLine ρ (JetC i lo hi) := fun n η =>
    ((I * ((2 * π * η : ℝ) : ℂ)) ^ n / (Nat.factorial n : ℂ)) • powConvLine hρ (F η) Z n
  have hterm_cont : ∀ n : ℕ, ContinuousOn (term n) K := fun n => by
    have hsc : Continuous (fun η : ℝ => (I * ((2 * π * η : ℝ) : ℂ)) ^ n / (Nat.factorial n : ℂ)) :=
      ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).pow n).div_const _
    have hpow : Continuous (fun η : ℝ => powConvLine hρ (F η) Z n) :=
      cont_uncurry2_fp (powConvLine_continuous hρ n) hF continuous_const
    exact (hsc.smul hpow).continuousOn
  let u : ℕ → ℝ := fun n => MF * (W * ‖Z‖) ^ n / (Nat.factorial n : ℝ)
  have hu_sum : Summable u := by
    have h1 := Real.summable_pow_div_factorial (W * ‖Z‖)
    exact (h1.mul_left MF).congr fun n => by dsimp only [u]; ring
  have hu_bd : ∀ n : ℕ, ∀ η ∈ K, ‖term n η‖ ≤ u n := fun n η hη => by
    dsimp only [term, u]
    rw [norm_smul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_natCast]
    have hη_abs : |2 * π * η| ≤ W := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      have hle : |η| ≤ |η₀| + 1 := by
        rw [Set.mem_Icc] at hη
        have : |η - η₀| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        linarith [abs_sub_abs_le_abs_sub η η₀]
      dsimp only [W]; gcongr
    calc |2 * π * η| ^ n / (Nat.factorial n : ℝ) * ‖powConvLine hρ (F η) Z n‖
        ≤ W ^ n / (Nat.factorial n : ℝ) * (‖F η‖ * ‖Z‖ ^ n) :=
          mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hη_abs n) (Nat.cast_nonneg _))
            (powConvLine_norm_le hρ (F η) Z n) (norm_nonneg _) (by positivity)
      _ ≤ W ^ n / (Nat.factorial n : ℝ) * (MF * ‖Z‖ ^ n) := by gcongr; exact hMF η hη
      _ = MF * (W * ‖Z‖) ^ n / (Nat.factorial n : ℝ) := by rw [mul_pow W ‖Z‖]; ring
  have hcontOn : ContinuousOn (fun η : ℝ => ∑' n : ℕ, term n η) K :=
    continuousOn_tsum hterm_cont hu_sum hu_bd
  exact hcontOn.continuousAt hK_mem

/-- Vertical-Fourier composition `truncField2D ϱ Rb Λ₀ f (X, y + Z(X, y))` directly in
`WienerLine ρ (JetC i lo hi)`. -/
def fieldCompLine (hρ : 0 ≤ ρ) (ϱ : GevreyBump) {Rb Λ₀ : ℝ} (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb)))
    (Z : WienerLine ρ (JetC i lo hi)) : WienerLine ρ (JetC i lo hi) :=
  ∫ η in Set.Icc (-Λ₀) Λ₀,
    expCompLine hρ (2 * π * η) (fieldSliceLine ϱ hRb hΛ₀ hf η) Z

lemma fieldCompLine_integrableOn (hρ : 0 ≤ ρ) (ϱ : GevreyBump) {Rb Λ₀ : ℝ}
    (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb)))
    (Z : WienerLine ρ (JetC i lo hi)) :
    IntegrableOn (fun η : ℝ => expCompLine hρ (2 * π * η) (fieldSliceLine ϱ hRb hΛ₀ hf η) Z)
      (Set.Icc (-Λ₀) Λ₀) volume :=
  (expCompLine_continuous_param hρ (fieldSliceLine_continuous_eta ϱ hRb hΛ₀ hf) Z).continuousOn.integrableOn_Icc

/-- Norm bound for `fieldCompLine` in terms of `∫_{freqBox2D Λ₀} ‖𝓕(cutField2D f)‖`. -/
theorem fieldCompLine_norm_le (hρ : 0 ≤ ρ) (ϱ : GevreyBump) {Rb Λ₀ : ℝ}
    (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb)))
    (Z : WienerLine ρ (JetC i lo hi)) :
    ‖fieldCompLine hρ ϱ hRb hΛ₀ hf Z‖ ≤
      exp (ρ * Λ₀ + 2 * π * Λ₀ * (1 + ‖Z‖)) *
        ∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) w‖ := by
  let Fhat : E2 → ℂ := 𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ))
  have hFhat_cont : Continuous Fhat :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_fst.inner continuous_snd) (cutField2D_integrable ϱ hRb hf).ofReal
  have hint_prod : IntegrableOn (fun q : ℝ × ℝ => ‖Fhat (e2ProdCLE.symm q)‖)
      (Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀) volume :=
    (hFhat_cont.comp e2ProdCLE.symm.continuous).norm.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hfub : (∫ η in Set.Icc (-Λ₀) Λ₀, ∫ ξ in Set.Icc (-Λ₀) Λ₀, ‖Fhat (e2ProdCLE.symm (ξ, η))‖) =
      ∫ w in freqBox2D Λ₀, ‖Fhat w‖ := by
    have hmp : MeasurePreserving e2ProdEquiv (volume.restrict (freqBox2D Λ₀))
        (volume.restrict (Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀)) := by
      rw [freqBox2D_eq_preimage]
      exact volume_preserving_e2Prod.restrict_preimage (measurableSet_Icc.prod measurableSet_Icc)
    have h1 : (∫ w in freqBox2D Λ₀, ‖Fhat w‖) =
        ∫ q in Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀, ‖Fhat (e2ProdCLE.symm q)‖ := by
      have heq : (fun w : E2 => ‖Fhat w‖) = fun w => ‖Fhat (e2ProdCLE.symm (e2ProdEquiv w))‖ := by
        ext w; rw [e2ProdCLE_symm_eq, e2ProdEquiv.symm_apply_apply]
      rw [heq]
      exact hmp.integral_comp e2ProdEquiv.measurableEmbedding (fun q => ‖Fhat (e2ProdCLE.symm q)‖)
    have hint_p : Integrable (fun q : ℝ × ℝ => ‖Fhat (e2ProdCLE.symm q)‖)
        ((volume.restrict (Set.Icc (-Λ₀) Λ₀)).prod (volume.restrict (Set.Icc (-Λ₀) Λ₀))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_prod
    rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict,
      MeasureTheory.integral_prod_symm (fun q : ℝ × ℝ => ‖Fhat (e2ProdCLE.symm q)‖) hint_p]
  unfold fieldCompLine
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint_iter : IntegrableOn (fun η : ℝ => ∫ ξ in Set.Icc (-Λ₀) Λ₀, ‖Fhat (e2ProdCLE.symm (ξ, η))‖)
      (Set.Icc (-Λ₀) Λ₀) volume := by
    have h1 : Integrable (fun q : ℝ × ℝ => ‖Fhat (e2ProdCLE.symm q)‖)
        ((volume.restrict (Set.Icc (-Λ₀) Λ₀)).prod (volume.restrict (Set.Icc (-Λ₀) Λ₀))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_prod
    exact h1.integral_prod_right
  have hmono : (∫ η in Set.Icc (-Λ₀) Λ₀, ‖expCompLine hρ (2 * π * η) (fieldSliceLine ϱ hRb hΛ₀ hf η) Z‖) ≤
      ∫ η in Set.Icc (-Λ₀) Λ₀, exp (ρ * Λ₀ + 2 * π * Λ₀ * (1 + ‖Z‖)) *
        ∫ ξ in Set.Icc (-Λ₀) Λ₀, ‖Fhat (e2ProdCLE.symm (ξ, η))‖ := by
    refine setIntegral_mono_on (fieldCompLine_integrableOn hρ ϱ hRb hΛ₀ hf Z).norm
      (hint_iter.const_mul _) measurableSet_Icc fun η hη => ?_
    have hη_abs : |η| ≤ Λ₀ := abs_le.2 hη
    have h1 := expCompLine_norm_le hρ (2 * π * η) (fieldSliceLine ϱ hRb hΛ₀ hf η) Z
    have h2 := fieldSliceLine_norm_le (i := i) (lo := lo) (hi := hi) hρ ϱ hRb hΛ₀ hf η
    have h3 : |2 * π * η| = 2 * π * |η| := by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    rw [h3] at h1
    calc ‖expCompLine hρ (2 * π * η) (fieldSliceLine ϱ hRb hΛ₀ hf η) Z‖
        ≤ ‖fieldSliceLine (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf η‖ * exp (2 * π * |η| * ‖Z‖) := h1
      _ ≤ (exp (ρ * Λ₀ + 2 * π * |η|) * ∫ ξ in Set.Icc (-Λ₀) Λ₀, ‖Fhat (e2ProdCLE.symm (ξ, η))‖) *
            exp (2 * π * |η| * ‖Z‖) := mul_le_mul_of_nonneg_right h2 (exp_pos _).le
      _ = exp (ρ * Λ₀ + 2 * π * |η| * (1 + ‖Z‖)) *
            ∫ ξ in Set.Icc (-Λ₀) Λ₀, ‖Fhat (e2ProdCLE.symm (ξ, η))‖ := by
          rw [mul_right_comm, ← exp_add]; congr 2; ring
      _ ≤ exp (ρ * Λ₀ + 2 * π * Λ₀ * (1 + ‖Z‖)) *
            ∫ ξ in Set.Icc (-Λ₀) Λ₀, ‖Fhat (e2ProdCLE.symm (ξ, η))‖ := by
          have hint_nn : 0 ≤ ∫ ξ in Set.Icc (-Λ₀) Λ₀, ‖Fhat (e2ProdCLE.symm (ξ, η))‖ :=
            setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _
          gcongr
  refine hmono.trans ?_
  rw [integral_const_mul, hfub]

/-- Lipschitz bound in `Z` for `fieldCompLine`. -/
theorem fieldCompLine_lip_Z (hρ : 0 ≤ ρ) (ϱ : GevreyBump) {Rb Λ₀ R : ℝ}
    (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb)))
    {Z₁ Z₂ : WienerLine ρ (JetC i lo hi)} (hZ1 : ‖Z₁‖ ≤ R) (hZ2 : ‖Z₂‖ ≤ R) :
    ‖fieldCompLine hρ ϱ hRb hΛ₀ hf Z₁ - fieldCompLine hρ ϱ hRb hΛ₀ hf Z₂‖ ≤
      (2 * π * Λ₀) * exp (ρ * Λ₀ + 2 * π * Λ₀ * (1 + R)) *
        (∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) w‖) *
        ‖Z₁ - Z₂‖ := by
  have hR_nn : 0 ≤ R := (norm_nonneg Z₁).trans hZ1
  let Fhat : E2 → ℂ := 𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ))
  have hFhat_cont : Continuous Fhat :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_fst.inner continuous_snd) (cutField2D_integrable ϱ hRb hf).ofReal
  have hint_prod : IntegrableOn (fun q : ℝ × ℝ => ‖Fhat (e2ProdCLE.symm q)‖)
      (Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀) volume :=
    (hFhat_cont.comp e2ProdCLE.symm.continuous).norm.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hfub : (∫ η in Set.Icc (-Λ₀) Λ₀, ∫ ξ in Set.Icc (-Λ₀) Λ₀, ‖Fhat (e2ProdCLE.symm (ξ, η))‖) =
      ∫ w in freqBox2D Λ₀, ‖Fhat w‖ := by
    have hmp : MeasurePreserving e2ProdEquiv (volume.restrict (freqBox2D Λ₀))
        (volume.restrict (Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀)) := by
      rw [freqBox2D_eq_preimage]
      exact volume_preserving_e2Prod.restrict_preimage (measurableSet_Icc.prod measurableSet_Icc)
    have h1 : (∫ w in freqBox2D Λ₀, ‖Fhat w‖) =
        ∫ q in Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀, ‖Fhat (e2ProdCLE.symm q)‖ := by
      have heq : (fun w : E2 => ‖Fhat w‖) = fun w => ‖Fhat (e2ProdCLE.symm (e2ProdEquiv w))‖ := by
        ext w; rw [e2ProdCLE_symm_eq, e2ProdEquiv.symm_apply_apply]
      rw [heq]
      exact hmp.integral_comp e2ProdEquiv.measurableEmbedding (fun q => ‖Fhat (e2ProdCLE.symm q)‖)
    have hint_p : Integrable (fun q : ℝ × ℝ => ‖Fhat (e2ProdCLE.symm q)‖)
        ((volume.restrict (Set.Icc (-Λ₀) Λ₀)).prod (volume.restrict (Set.Icc (-Λ₀) Λ₀))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_prod
    rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict,
      MeasureTheory.integral_prod_symm (fun q : ℝ × ℝ => ‖Fhat (e2ProdCLE.symm q)‖) hint_p]
  have hint_iter : IntegrableOn (fun η : ℝ => ∫ ξ in Set.Icc (-Λ₀) Λ₀, ‖Fhat (e2ProdCLE.symm (ξ, η))‖)
      (Set.Icc (-Λ₀) Λ₀) volume := by
    have h1 : Integrable (fun q : ℝ × ℝ => ‖Fhat (e2ProdCLE.symm q)‖)
        ((volume.restrict (Set.Icc (-Λ₀) Λ₀)).prod (volume.restrict (Set.Icc (-Λ₀) Λ₀))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_prod
    exact h1.integral_prod_right
  have hi1 := fieldCompLine_integrableOn hρ ϱ hRb hΛ₀ hf Z₁
  have hi2 := fieldCompLine_integrableOn hρ ϱ hRb hΛ₀ hf Z₂
  unfold fieldCompLine
  rw [← integral_sub hi1 hi2]
  refine (norm_integral_le_integral_norm _).trans ?_
  set C := (2 * π * Λ₀) * exp (ρ * Λ₀ + 2 * π * Λ₀ * (1 + R)) * ‖Z₁ - Z₂‖
  have hmono : (∫ η in Set.Icc (-Λ₀) Λ₀,
        ‖expCompLine hρ (2 * π * η) (fieldSliceLine ϱ hRb hΛ₀ hf η) Z₁ -
          expCompLine hρ (2 * π * η) (fieldSliceLine ϱ hRb hΛ₀ hf η) Z₂‖) ≤
      ∫ η in Set.Icc (-Λ₀) Λ₀, C * ∫ ξ in Set.Icc (-Λ₀) Λ₀, ‖Fhat (e2ProdCLE.symm (ξ, η))‖ := by
    refine setIntegral_mono_on (hi1.sub hi2).norm (hint_iter.const_mul C) measurableSet_Icc fun η hη => ?_
    have hη_abs : |η| ≤ Λ₀ := abs_le.2 hη
    have h1 := expCompLine_lip hρ (2 * π * η) (fieldSliceLine ϱ hRb hΛ₀ hf η) Z₁ Z₂ hZ1 hZ2
    have h2 := fieldSliceLine_norm_le (i := i) (lo := lo) (hi := hi) hρ ϱ hRb hΛ₀ hf η
    have h3 : |2 * π * η| = 2 * π * |η| := by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    rw [h3] at h1
    have hint_nn : 0 ≤ ∫ ξ in Set.Icc (-Λ₀) Λ₀, ‖Fhat (e2ProdCLE.symm (ξ, η))‖ :=
      setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _
    calc ‖expCompLine hρ (2 * π * η) (fieldSliceLine ϱ hRb hΛ₀ hf η) Z₁ -
            expCompLine hρ (2 * π * η) (fieldSliceLine ϱ hRb hΛ₀ hf η) Z₂‖
        ≤ ‖fieldSliceLine (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf η‖ *
            ((2 * π * |η|) * exp (2 * π * |η| * R)) * ‖Z₁ - Z₂‖ := h1.trans_eq (by ring)
      _ ≤ (exp (ρ * Λ₀ + 2 * π * |η|) * ∫ ξ in Set.Icc (-Λ₀) Λ₀, ‖Fhat (e2ProdCLE.symm (ξ, η))‖) *
            ((2 * π * |η|) * exp (2 * π * |η| * R)) * ‖Z₁ - Z₂‖ := by gcongr
      _ = ((2 * π * |η|) * exp (ρ * Λ₀ + 2 * π * |η| * (1 + R)) * ‖Z₁ - Z₂‖) *
            ∫ ξ in Set.Icc (-Λ₀) Λ₀, ‖Fhat (e2ProdCLE.symm (ξ, η))‖ := by
          have : exp (ρ * Λ₀ + 2 * π * |η|) * exp (2 * π * |η| * R) = exp (ρ * Λ₀ + 2 * π * |η| * (1 + R)) := by
            rw [← exp_add]; congr 1; ring
          calc _ = (2 * π * |η|) * (exp (ρ * Λ₀ + 2 * π * |η|) * exp (2 * π * |η| * R)) *
                ‖Z₁ - Z₂‖ * ∫ ξ in Set.Icc (-Λ₀) Λ₀, ‖Fhat (e2ProdCLE.symm (ξ, η))‖ := by ring
            _ = _ := by rw [this]
      _ ≤ C * ∫ ξ in Set.Icc (-Λ₀) Λ₀, ‖Fhat (e2ProdCLE.symm (ξ, η))‖ := by
          dsimp only [C]; gcongr
  refine hmono.trans ?_
  rw [integral_const_mul, hfub]
  dsimp only [C]; ring_nf; exact le_rfl

/-- Difference bound in `f` for `fieldCompLine` from `sup_{sqr (2Rb)} |f₁ - f₂|`. -/
theorem fieldCompLine_sub_f_norm_le (hρ : 0 ≤ ρ) (ϱ : GevreyBump) {Rb Λ₀ M : ℝ}
    (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) (hM : 0 ≤ M)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : ContinuousOn f₁ (sqrSet (2 * Rb)))
    (hf₂ : ContinuousOn f₂ (sqrSet (2 * Rb)))
    (hsup : ∀ p ∈ sqrSet (2 * Rb), |f₁ p - f₂ p| ≤ M)
    (Z : WienerLine ρ (JetC i lo hi)) :
    ‖fieldCompLine hρ ϱ hRb hΛ₀ hf₁ Z - fieldCompLine hρ ϱ hRb hΛ₀ hf₂ Z‖ ≤
      exp (ρ * Λ₀ + 2 * π * Λ₀ * (1 + ‖Z‖)) * (4 * Λ₀ ^ 2) * (16 * Rb ^ 2 * M) := by
  have heq : fieldCompLine hρ ϱ hRb hΛ₀ hf₁ Z - fieldCompLine hρ ϱ hRb hΛ₀ hf₂ Z =
      fieldCompLine hρ ϱ hRb hΛ₀ (hf₁.sub hf₂) Z := by
    unfold fieldCompLine
    rw [← integral_sub (fieldCompLine_integrableOn hρ ϱ hRb hΛ₀ hf₁ Z)
      (fieldCompLine_integrableOn hρ ϱ hRb hΛ₀ hf₂ Z)]
    refine setIntegral_congr_fun measurableSet_Icc fun η _ => ?_
    rw [← expCompLine_sub_left, fieldSliceLine_sub_f]
  rw [heq]
  refine (fieldCompLine_norm_le hρ ϱ hRb hΛ₀ (hf₁.sub hf₂) Z).trans ?_
  have hbox_vol : volume.real (freqBox2D Λ₀) = 4 * Λ₀ ^ 2 := by
    rw [freqBox2D_eq_preimage]
    have h1 := volume_preserving_e2Prod.measure_preimage
      (s := Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀)
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
    rw [Measure.real, h1, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hbox_fin : volume (freqBox2D Λ₀) < ⊤ := by
    rw [freqBox2D_eq_preimage, volume_preserving_e2Prod.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hint_le : (∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb (fun q => f₁ q - f₂ q) u : ℂ)) w‖) ≤
      (4 * Λ₀ ^ 2) * (16 * Rb ^ 2 * M) := by
    calc _ ≤ ‖∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb (fun q => f₁ q - f₂ q) u : ℂ)) w‖‖ :=
          le_abs_self _
      _ ≤ (16 * Rb ^ 2 * M) * volume.real (freqBox2D Λ₀) :=
          norm_setIntegral_le_of_norm_le_const hbox_fin fun w _ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
            exact norm_fourier_cutField2D_le_sup ϱ hRb hM hsup w
      _ = (4 * Λ₀ ^ 2) * (16 * Rb ^ 2 * M) := by rw [hbox_vol]; ring
  calc exp (ρ * Λ₀ + 2 * π * Λ₀ * (1 + ‖Z‖)) *
        ∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb (fun q => f₁ q - f₂ q) u : ℂ)) w‖
      ≤ exp (ρ * Λ₀ + 2 * π * Λ₀ * (1 + ‖Z‖)) * ((4 * Λ₀ ^ 2) * (16 * Rb ^ 2 * M)) :=
        mul_le_mul_of_nonneg_left hint_le (exp_pos _).le
    _ = exp (ρ * Λ₀ + 2 * π * Λ₀ * (1 + ‖Z‖)) * (4 * Λ₀ ^ 2) * (16 * Rb ^ 2 * M) := by ring

/-- `fieldCompLine` preserves `IsRealLine`. -/
theorem fieldCompLine_isReal (hρ : 0 ≤ ρ) (ϱ : GevreyBump) {Rb Λ₀ : ℝ}
    (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb)))
    {Z : WienerLine ρ (JetC i lo hi)} (hZ : IsRealLine Z) :
    IsRealLine (fieldCompLine hρ ϱ hRb hΛ₀ hf Z) := by
  rw [isRealLine_iff_conjFlipLine]
  unfold fieldCompLine
  rw [← conjFlipLine.integral_comp_comm (fieldCompLine_integrableOn hρ ϱ hRb hΛ₀ hf Z)]
  -- Change of variable `η ↦ -η` on symmetric `Icc (-Λ₀) Λ₀`
  have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) (volume.restrict (Set.Icc (-Λ₀) Λ₀))
      (volume.restrict (Set.Icc (-Λ₀) Λ₀)) := by
    have hpre : (MeasurableEquiv.neg ℝ) ⁻¹' Set.Icc (-Λ₀) Λ₀ = Set.Icc (-Λ₀) Λ₀ := by
      ext η; simp only [Set.mem_preimage, Set.mem_Icc, MeasurableEquiv.neg_apply]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    conv_lhs => rw [← hpre]
    exact (Measure.measurePreserving_neg volume).restrict_preimage measurableSet_Icc
  have hstep : (∫ η in Set.Icc (-Λ₀) Λ₀, expCompLine hρ (2 * π * η) (fieldSliceLine ϱ hRb hΛ₀ hf η) Z) =
      ∫ η in Set.Icc (-Λ₀) Λ₀, expCompLine hρ (2 * π * (-η)) (fieldSliceLine ϱ hRb hΛ₀ hf (-η)) Z :=
    (hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun η => expCompLine hρ (2 * π * η) (fieldSliceLine ϱ hRb hΛ₀ hf η) Z)).symm
  rw [hstep]
  refine setIntegral_congr_fun measurableSet_Icc fun η _ => ?_
  have hslice : conjFlipLine (fieldSliceLine (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf η) =
      fieldSliceLine ϱ hRb hΛ₀ hf (-η) := by
    apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
    filter_upwards [conjFlipLine_ae_eq (fieldSliceLine ϱ hRb hΛ₀ hf η),
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
        (fieldSliceLine_ae_eq (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf η),
      fieldSliceLine_ae_eq (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf (-η)]
      with ξ h1 h2 h3
    rw [h1, h2, h3]
    by_cases hξ : ξ ∈ Set.Icc (-Λ₀) Λ₀
    · have hξn : -ξ ∈ Set.Icc (-Λ₀) Λ₀ := ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
      rw [Set.indicator_of_mem hξn, Set.indicator_of_mem hξ, JetC.conjJet_smul, JetC.conjJet_expJet,
        e2ProdCLE_symm_neg_swap, fourier2D_real_conj (cutField2D ϱ Rb f) (e2ProdCLE.symm (ξ, -η)),
        Complex.conj_conj]
      have harg : -(2 * π * η) = 2 * π * -η := by ring
      rw [harg]
    · have hξn : -ξ ∉ Set.Icc (-Λ₀) Λ₀ := fun h => hξ ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [Set.indicator_of_notMem hξn, Set.indicator_of_notMem hξ]
      ext k y; simp [JetC.conjJet]
  unfold expCompLine
  rw [conjFlipLine.map_tsum (expCompLine_summable hρ (2 * π * η) (fieldSliceLine ϱ hRb hΛ₀ hf η) Z).of_norm]
  refine tsum_congr fun n => ?_
  -- `conjFlipLine (c • v) = (conj c) • conjFlipLine v`
  have hcf_smul : ∀ (c : ℂ) (v : WienerLine ρ (JetC i lo hi)),
      conjFlipLine (c • v) = (starRingEnd ℂ c) • conjFlipLine v := fun c v => by
    apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
    filter_upwards [conjFlipLine_ae_eq (c • v), conjFlipLine_ae_eq v,
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae ((ae_lineWeight_iff _).1 (Lp.coeFn_smul c v)),
      (ae_lineWeight_iff _).1 (Lp.coeFn_smul (starRingEnd ℂ c) (conjFlipLine v))] with ξ h1 h2 h3 h4
    rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, JetC.conjJet_smul]
  rw [hcf_smul, conjFlipLine_powConv, hslice, (isRealLine_iff_conjFlipLine Z).1 hZ]
  congr 1
  rw [map_div₀, map_pow, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  have harg : (2 * π * (-η) : ℝ) = -(2 * π * η) := by ring
  rw [harg, Complex.ofReal_neg]; ring

/-- `fieldCompLine` produces an `IsOddLine` output when `f` is odd and `Z` is `IsOddLine`. -/
theorem fieldCompLine_isOdd (hρ : 0 ≤ ρ) (ϱ : GevreyBump) {Rb Λ₀ : ℝ}
    (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb)))
    (hodd : ∀ p ∈ sqrSet (2 * Rb), f (-p) = -f p)
    {Z : WienerLine ρ (JetC i lo hi)} (hZ : IsOddLine Z) :
    IsOddLine (fieldCompLine hρ ϱ hRb hΛ₀ hf Z) := by
  rw [isOddLine_iff_negFlipLine]
  unfold fieldCompLine
  rw [← negFlipLine.integral_comp_comm (fieldCompLine_integrableOn hρ ϱ hRb hΛ₀ hf Z), ← integral_neg]
  have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) (volume.restrict (Set.Icc (-Λ₀) Λ₀))
      (volume.restrict (Set.Icc (-Λ₀) Λ₀)) := by
    have hpre : (MeasurableEquiv.neg ℝ) ⁻¹' Set.Icc (-Λ₀) Λ₀ = Set.Icc (-Λ₀) Λ₀ := by
      ext η; simp only [Set.mem_preimage, Set.mem_Icc, MeasurableEquiv.neg_apply]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    conv_lhs => rw [← hpre]
    exact (Measure.measurePreserving_neg volume).restrict_preimage measurableSet_Icc
  have hstep : (∫ η in Set.Icc (-Λ₀) Λ₀, -(expCompLine hρ (2 * π * η) (fieldSliceLine ϱ hRb hΛ₀ hf η) Z)) =
      ∫ η in Set.Icc (-Λ₀) Λ₀, -(expCompLine hρ (2 * π * (-η)) (fieldSliceLine ϱ hRb hΛ₀ hf (-η)) Z) :=
    (hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun η => -(expCompLine hρ (2 * π * η) (fieldSliceLine ϱ hRb hΛ₀ hf η) Z))).symm
  rw [hstep]
  refine setIntegral_congr_fun measurableSet_Icc fun η _ => ?_
  have hFhat_odd : ∀ w : E2, 𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) (-w) =
      -(𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) w) := fun w => by
    have h1 := fourier2D_odd_imag (cutField2D_odd ϱ Rb hodd) w
    have h2 := fourier2D_real_conj (cutField2D ϱ Rb f) w
    -- Since `Fhat w` is purely imaginary (`re = 0`), `conj (Fhat w) = -(Fhat w)`!
    rw [h2]
    exact Complex.ext (by simp [h1]) (by simp)
  have hslice : negFlipLine (fieldSliceLine (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf η) =
      -(fieldSliceLine ϱ hRb hΛ₀ hf (-η)) := by
    apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
    filter_upwards [negFlipLine_ae_eq (fieldSliceLine ϱ hRb hΛ₀ hf η),
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
        (fieldSliceLine_ae_eq (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf η),
      fieldSliceLine_ae_eq (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf (-η),
      (ae_lineWeight_iff _).1 (Lp.coeFn_neg (fieldSliceLine (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf (-η)))]
      with ξ h1 h2 h3 hneg
    rw [h1, h2, hneg, Pi.neg_apply, h3]
    by_cases hξ : ξ ∈ Set.Icc (-Λ₀) Λ₀
    · have hξn : -ξ ∈ Set.Icc (-Λ₀) Λ₀ := ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
      rw [Set.indicator_of_mem hξn, Set.indicator_of_mem hξ, JetC.negJet_smul, JetC.negJet_expJet,
        e2ProdCLE_symm_neg_swap, hFhat_odd (e2ProdCLE.symm (ξ, -η)), neg_smul]
      have harg : -(2 * π * η) = 2 * π * -η := by ring
      rw [harg]
    · have hξn : -ξ ∉ Set.Icc (-Λ₀) Λ₀ := fun h => hξ ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [Set.indicator_of_notMem hξn, Set.indicator_of_notMem hξ, neg_zero]
      ext k y; simp [JetC.negJet]
  have hnf_smul : ∀ (c : ℂ) (v : WienerLine ρ (JetC i lo hi)),
      negFlipLine (c • v) = c • negFlipLine v := fun c v => by
    apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
    filter_upwards [negFlipLine_ae_eq (c • v), negFlipLine_ae_eq v,
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae ((ae_lineWeight_iff _).1 (Lp.coeFn_smul c v)),
      (ae_lineWeight_iff _).1 (Lp.coeFn_smul c (negFlipLine v))] with ξ h1 h2 h3 h4
    rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, JetC.negJet_smul]
  have hpow_neg_l : ∀ (A B : WienerLine ρ (JetC i lo hi)) (n : ℕ),
      powConvLine hρ (-A) (-B) n = -(((-1 : ℂ) ^ n) • powConvLine hρ A B n) := fun A B n => by
    induction n with
    | zero => simp [powConvLine]
    | succ k ih =>
      simp only [powConvLine]
      rw [ih, show -B = (-1 : ℂ) • B by simp,
        show -(((-1 : ℂ) ^ k) • powConvLine hρ A B k) = (-((-1 : ℂ) ^ k)) • powConvLine hρ A B k by simp [neg_smul],
        wienerLineConv_smul_left, wienerLineConv_smul_right, smul_smul, pow_succ, ← neg_smul]
      congr 1; ring
  unfold expCompLine
  rw [negFlipLine.map_tsum (expCompLine_summable hρ (2 * π * η) (fieldSliceLine ϱ hRb hΛ₀ hf η) Z).of_norm,
    ← tsum_neg]
  refine tsum_congr fun n => ?_
  rw [hnf_smul, negFlipLine_powConv, hslice, (isOddLine_iff_negFlipLine Z).1 hZ, hpow_neg_l,
    smul_neg, smul_smul]
  congr 2
  have harg : (2 * π * (-η) : ℝ) = -(2 * π * η) := by ring
  rw [harg, Complex.ofReal_neg,
    show I * -↑(2 * π * η) = (I * ↑(2 * π * η)) * (-1) by ring, mul_pow]
  ring

/-- `wienerLineForget hρ` commutes with `fieldCompLine`. -/
theorem wienerLineForget_fieldCompLine (hρ : 0 ≤ ρ) (ϱ : GevreyBump) {Rb Λ₀ : ℝ}
    (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb)))
    (Z : WienerLine ρ (JetC i lo hi)) :
    wienerLineForget hρ (fieldCompLine hρ ϱ hRb hΛ₀ hf Z) =
      fieldCompLine le_rfl ϱ hRb hΛ₀ hf (wienerLineForget hρ Z) := by
  unfold fieldCompLine
  change ((wienerLineForget hρ).restrictScalars ℝ)
    (∫ η in Set.Icc (-Λ₀) Λ₀, expCompLine hρ (2 * π * η) (fieldSliceLine ϱ hRb hΛ₀ hf η) Z) = _
  rw [← ((wienerLineForget hρ).restrictScalars ℝ).integral_comp_comm
    (fieldCompLine_integrableOn hρ ϱ hRb hΛ₀ hf Z)]
  refine setIntegral_congr_fun measurableSet_Icc fun η _ => ?_
  change wienerLineForget hρ (expCompLine hρ (2 * π * η) (fieldSliceLine ϱ hRb hΛ₀ hf η) Z) = _
  unfold expCompLine
  rw [(wienerLineForget hρ).map_tsum (expCompLine_summable hρ (2 * π * η) (fieldSliceLine ϱ hRb hΛ₀ hf η) Z).of_norm]
  refine tsum_congr fun n => ?_
  rw [(wienerLineForget hρ).map_smul, wienerLineForget_powConv]
  congr 2
  apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
  filter_upwards [wienerLineForget_ae_eq hρ (fieldSliceLine ϱ hRb hΛ₀ hf η),
    fieldSliceLine_ae_eq (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf η,
    fieldSliceLine_ae_eq (i := i) (lo := lo) (hi := hi) (ρ := 0) ϱ hRb hΛ₀ hf η] with ξ h1 h2 h3
  rw [h1, h2, h3]

/-- **Exact physical-space evaluation identity for `fieldCompLine`**:
for real `Z : WienerLine ρ (JetC i lo hi)`,
`((wienerLineEval (fieldCompLine hρ ϱ hRb hΛ₀ hf Z) X).val 0 y).re = truncField2D ϱ Rb Λ₀ f (X, y + Z(X, y))`. -/
theorem fieldCompLine_eval_zero (hρ : 0 ≤ ρ) (ϱ : GevreyBump) {Rb Λ₀ : ℝ}
    (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb)))
    {Z : WienerLine ρ (JetC i lo hi)} (hZ : IsRealLine Z) (X : ℝ) (y : Eset lo hi) :
    ((wienerLineEval (fieldCompLine hρ ϱ hRb hΛ₀ hf Z) X).val 0 y).re =
      truncField2D ϱ Rb Λ₀ f (X, y.1 + ((wienerLineEval Z X).val 0 y).re) := by
  let Fhat : E2 → ℂ := 𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ))
  have hFhat_cont : Continuous Fhat :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_fst.inner continuous_snd) (cutField2D_integrable ϱ hRb hf).ofReal
  let evC : WienerLine ρ (JetC i lo hi) →L[ℂ] ℂ := wienerLinePtCLM hρ X y
  let evR : WienerLine ρ (JetC i lo hi) →L[ℝ] ℝ := Complex.reCLM.comp (evC.restrictScalars ℝ)
  change evR (fieldCompLine hρ ϱ hRb hΛ₀ hf Z) = _
  unfold fieldCompLine
  rw [← evR.integral_comp_comm (fieldCompLine_integrableOn hρ ϱ hRb hΛ₀ hf Z)]
  set zR : ℝ := ((wienerLineEval Z X).val 0 y).re
  have hzC : (wienerLineEval Z X).val 0 y = (zR : ℂ) :=
    Complex.ext rfl (by simp [isRealLine_eval_im_zero hρ hZ X y])
  -- Compute `evC (expCompLine ... η)` for each `η`
  have hslice_ev : ∀ η : ℝ,
      evC (expCompLine hρ (2 * π * η) (fieldSliceLine ϱ hRb hΛ₀ hf η) Z) =
        ∫ ξ in Set.Icc (-Λ₀) Λ₀,
          Complex.exp (↑(2 * π * (X * ξ + (y.1 + zR) * η)) * I) * Fhat (e2ProdCLE.symm (ξ, η)) := by
    intro η
    change (wienerLineEval (expCompLine hρ (2 * π * η) (fieldSliceLine ϱ hRb hΛ₀ hf η) Z) X).val 0 y = _
    rw [expCompLine_eval_zero hρ (2 * π * η) (fieldSliceLine ϱ hRb hΛ₀ hf η) Z X y, hzC]
    let ev0 : JetC i lo hi →L[ℂ] ℂ := JetC.evalCLM 0 y
    have hint_sl : Integrable (fun ξ : ℝ => Complex.exp (↑(2 * π * X * ξ) * I) •
        (fieldSliceLine (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf η : ℝ → JetC i lo hi) ξ) volume := by
      obtain ⟨hm, hi'⟩ := wienerLine_integrable_weight (fieldSliceLine (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf η)
      refine hi'.mono'
        (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable).smul hm)
        (ae_of_all _ fun ξ => by
          rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
          exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _))))
    have hL : (wienerLineEval (fieldSliceLine (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf η) X).val 0 y =
        ∫ ξ in Set.Icc (-Λ₀) Λ₀,
          Complex.exp (↑(2 * π * X * ξ) * I) *
            (Fhat (e2ProdCLE.symm (ξ, η)) * Complex.exp (↑(2 * π * η * y.1) * I)) := by
      change ev0 (∫ ξ : ℝ, Complex.exp (↑(2 * π * X * ξ) * I) •
        (fieldSliceLine (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf η : ℝ → JetC i lo hi) ξ) = _
      rw [← ev0.integral_comp_comm hint_sl]
      have hcongr : (∫ ξ : ℝ, ev0 (Complex.exp (↑(2 * π * X * ξ) * I) •
            (fieldSliceLine (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf η : ℝ → JetC i lo hi) ξ)) =
          ∫ ξ : ℝ, (Set.Icc (-Λ₀) Λ₀).indicator
            (fun ξ => Complex.exp (↑(2 * π * X * ξ) * I) *
              (Fhat (e2ProdCLE.symm (ξ, η)) * Complex.exp (↑(2 * π * η * y.1) * I))) ξ := by
        refine integral_congr_ae ?_
        filter_upwards [fieldSliceLine_ae_eq (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf η] with ξ hξ
        rw [ev0.map_smul, hξ]
        by_cases hm : ξ ∈ Set.Icc (-Λ₀) Λ₀
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, ev0.map_smul]
          change Complex.exp (↑(2 * π * X * ξ) * I) *
            (Fhat (e2ProdCLE.symm (ξ, η)) * (JetC.expJet (i := i) (lo := lo) (hi := hi) (2 * π * η)).val 0 y) = _
          have hexp0 : (JetC.expJet (i := i) (lo := lo) (hi := hi) (2 * π * η)).val 0 y =
              Complex.exp (↑(2 * π * η * y.1) * I) := by
            change (I * ↑(2 * π * η)) ^ (0 : ℕ) * Complex.exp (I * ↑(2 * π * η) * ↑y.1) = _
            rw [pow_zero, one_mul]
            congr 1; push_cast; ring
          rw [hexp0]
        · simp [hm]
      rw [hcongr, integral_indicator measurableSet_Icc]
    rw [hL, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Icc fun ξ _ => ?_
    have hexp_comb : Complex.exp (↑(2 * π * X * ξ) * I) *
        Complex.exp (↑(2 * π * η * y.1) * I) * Complex.exp (I * ↑(2 * π * η) * (zR : ℂ)) =
        Complex.exp (↑(2 * π * (X * ξ + (y.1 + zR) * η)) * I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc Complex.exp (↑(2 * π * X * ξ) * I) *
          (Fhat (e2ProdCLE.symm (ξ, η)) * Complex.exp (↑(2 * π * η * y.1) * I)) *
          Complex.exp (I * ↑(2 * π * η) * (zR : ℂ))
        = (Complex.exp (↑(2 * π * X * ξ) * I) * Complex.exp (↑(2 * π * η * y.1) * I) *
            Complex.exp (I * ↑(2 * π * η) * (zR : ℂ))) * Fhat (e2ProdCLE.symm (ξ, η)) := by ring
      _ = Complex.exp (↑(2 * π * (X * ξ + (y.1 + zR) * η)) * I) * Fhat (e2ProdCLE.symm (ξ, η)) := by
          rw [hexp_comb]
  have hL_eq : (∫ η in Set.Icc (-Λ₀) Λ₀,
        evR (expCompLine hρ (2 * π * η) (fieldSliceLine ϱ hRb hΛ₀ hf η) Z)) =
      (∫ η in Set.Icc (-Λ₀) Λ₀, ∫ ξ in Set.Icc (-Λ₀) Λ₀,
        Complex.exp (↑(2 * π * (X * ξ + (y.1 + zR) * η)) * I) * Fhat (e2ProdCLE.symm (ξ, η))).re := by
    have hint_outer : IntegrableOn (fun η : ℝ =>
        evC (expCompLine hρ (2 * π * η) (fieldSliceLine ϱ hRb hΛ₀ hf η) Z)) (Set.Icc (-Λ₀) Λ₀) volume :=
      (evC.restrictScalars ℝ).integrable_comp (fieldCompLine_integrableOn hρ ϱ hRb hΛ₀ hf Z)
    have hre := Complex.reCLM.integral_comp_comm hint_outer
    change (∫ η in Set.Icc (-Λ₀) Λ₀,
      Complex.reCLM (evC (expCompLine hρ (2 * π * η) (fieldSliceLine ϱ hRb hΛ₀ hf η) Z))) = _
    rw [hre, Complex.reCLM_apply]
    congr 1
    exact setIntegral_congr_fun measurableSet_Icc fun η _ => hslice_ev η
  rw [hL_eq]
  -- Fubini + `e2ProdEquiv` matches `truncField2D`
  unfold truncField2D fourierTrunc2D
  congr 1
  have hint_2d : IntegrableOn (fun q : ℝ × ℝ =>
      Complex.exp (↑(2 * π * (X * q.1 + (y.1 + zR) * q.2)) * I) * Fhat (e2ProdCLE.symm q))
      (Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀) volume :=
    ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)))).mul continuous_const)).mul
      (hFhat_cont.comp e2ProdCLE.symm.continuous)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hint_2d_p : Integrable (fun q : ℝ × ℝ =>
      Complex.exp (↑(2 * π * (X * q.1 + (y.1 + zR) * q.2)) * I) * Fhat (e2ProdCLE.symm q))
      ((volume.restrict (Set.Icc (-Λ₀) Λ₀)).prod (volume.restrict (Set.Icc (-Λ₀) Λ₀))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_2d
  rw [← MeasureTheory.integral_prod_symm
    (fun q : ℝ × ℝ => Complex.exp (↑(2 * π * (X * q.1 + (y.1 + zR) * q.2)) * I) * Fhat (e2ProdCLE.symm q))
    hint_2d_p, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hmp : MeasurePreserving e2ProdEquiv (volume.restrict (freqBox2D Λ₀))
      (volume.restrict (Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀)) := by
    rw [freqBox2D_eq_preimage]
    exact volume_preserving_e2Prod.restrict_preimage (measurableSet_Icc.prod measurableSet_Icc)
  symm
  have hinner : ∀ w : E2, ⟪e2ProdCLE.symm (X, y.1 + zR), w⟫ = X * (e2ProdEquiv w).1 + (y.1 + zR) * (e2ProdEquiv w).2 := by
    intro w
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have h0 : e2ProdCLE.symm (X, y.1 + zR) 0 = X := rfl
    have h1 : e2ProdCLE.symm (X, y.1 + zR) 1 = y.1 + zR := rfl
    have hw0 : (e2ProdEquiv w).1 = w 0 := rfl
    have hw1 : (e2ProdEquiv w).2 = w 1 := rfl
    simp only [star_trivial, h0, h1, hw0, hw1, mul_comm]
  have heq_w : (fun w : E2 => Complex.exp (↑(2 * π * ⟪e2ProdCLE.symm (X, y.1 + zR), w⟫) * I) * Fhat w) =
      fun w => Complex.exp (↑(2 * π * (X * (e2ProdEquiv w).1 + (y.1 + zR) * (e2ProdEquiv w).2)) * I) *
        Fhat (e2ProdCLE.symm (e2ProdEquiv w)) := by
    ext w
    rw [hinner w, e2ProdCLE_symm_eq, e2ProdEquiv.symm_apply_apply]
  rw [heq_w]
  exact hmp.integral_comp e2ProdEquiv.measurableEmbedding
    (fun q : ℝ × ℝ => Complex.exp (↑(2 * π * (X * q.1 + (y.1 + zR) * q.2)) * I) * Fhat (e2ProdCLE.symm q))

end FieldCompLine

end SQG.Slow
