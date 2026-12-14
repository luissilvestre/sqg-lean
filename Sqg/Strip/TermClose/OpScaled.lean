/-
`sqg.tex`, Section 10.2 (`p:terminal`, lines 1998–2110):
Exact vertical rescaling `y' = σ y` (`σ > 0`, to be taken `σ = S.lamC`) lifting all five
operator decomposition and Sobolev/L² bounds from `lamf, lam ∈ [1/2, 2]` (`ShiftOp.lean` &
`OpClosure.lean`) to arbitrary positive frequency ranges `lamf, lam ∈ [σ / 2, 2 * σ]`.

Strictly upstream of `Sqg/Strip/Terminal.lean`; zero local `sorry`s.
-/
import Sqg.Strip.TermClose.OpClosure

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal BigOperators Classical Pointwise

noncomputable section

namespace SQG.TermClose

open SQG SQG.Cyl SQG.PassageAux

/-! ### Part 1: Vertical profile & function rescaling (`y' = σ * y`, `σ > 0`) -/

/-- Vertically rescaled strip profile `P_σ` with `b_σ(y') = b(y'/σ)`, `φ_σ(y') = (√σ)⁻¹ φ(y'/σ)`,
`lo_σ = σ * lo`, `hi_σ = σ * hi`. -/
def scaleProfile (P : Profile) (σ : ℝ) : Profile where
  b := fun y => P.b (y / σ)
  φ := fun y => (√σ)⁻¹ * P.φ (y / σ)
  lo := σ * P.lo
  hi := σ * P.hi

/-- Vertical rescaling of a scalar function `f` on `ℝ × ℝ`: `(scaleY σ f)(x, y') = f(x, y' / σ)`. -/
def scaleY (σ : ℝ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := f (q.1, q.2 / σ)

/-- Vertical rescaling of a graph displacement `Z`: `(scaleY_Z σ Z)(x, y') = σ * Z(x, y' / σ)`. -/
def scaleY_Z (σ : ℝ) (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := σ * Z (q.1, q.2 / σ)

/-- Vertical rescaling of a prescribed vector field `Φ`:
`(scaleY_Φ σ Φ)(x, Y') = Φ(x, Y' / σ)`. -/
def scaleY_Φ (σ : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  Φ (q.1, q.2 / σ)

/-- Rescaled velocity operator cutoff `k_σ`: multiplies `some d` by `σ`, preserves `none`. -/
def scaleKind (σ : ℝ) : Option ℝ → Option ℝ
  | some d => some (σ * d)
  | none => none

/-- Helper returning `d⁻¹` for `some d` and `0` for `none` (avoids dependent `match` capture). -/
def optInv : Option ℝ → ℝ
  | some d => d⁻¹
  | none => 0

lemma scaleKind_ok {σ d₀ : ℝ} (hσ : 0 < σ) {k : Option ℝ} (hk : KindOK (d₀ / σ) k) :
    KindOK d₀ (scaleKind σ k) := by
  cases k with
  | none => trivial
  | some d =>
    dsimp only [KindOK, scaleKind] at hk ⊢
    have h1 := mul_le_mul_of_nonneg_left hk hσ.le
    rwa [mul_div_cancel₀ _ hσ.ne'] at h1

lemma optInv_scaleKind (σ : ℝ) (k : Option ℝ) :
    optInv (scaleKind σ k) = σ⁻¹ * optInv k := by
  cases k with
  | none => simp [scaleKind, optInv]
  | some d => simp [scaleKind, optInv, mul_comm]

lemma optInv_nonneg {d₀ : ℝ} (hd₀ : 0 < d₀) {k : Option ℝ} (hk : KindOK d₀ k) :
    0 ≤ optInv k := by
  cases k with
  | none => exact le_rfl
  | some d => exact (inv_pos.2 (lt_of_lt_of_le hd₀ hk)).le

lemma scaleProfile_p (P : Profile) {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    (scaleProfile P σ).p y = σ⁻¹ * P.p (y / σ) := by
  unfold Profile.p scaleProfile
  dsimp only
  have hsg : Real.sign (y / σ) = Real.sign y := by
    rcases lt_trichotomy y 0 with h | rfl | h
    · rw [Real.sign_of_neg h, Real.sign_of_neg (div_neg_of_neg_of_pos h hσ)]
    · simp
    · rw [Real.sign_of_pos h, Real.sign_of_pos (div_pos h hσ)]
  rw [hsg, mul_pow, inv_pow, Real.sq_sqrt hσ.le]
  ring

lemma mem_scaleProfile_E_iff (P : Profile) {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    y ∈ (scaleProfile P σ).E ↔ y / σ ∈ P.E := by
  unfold Profile.E scaleProfile
  simp only [mem_ofPred_eq]
  rw [abs_div, abs_of_pos hσ, le_div_iff₀ hσ, div_le_iff₀ hσ, mul_comm P.lo σ, mul_comm P.hi σ]

lemma scaleProfile_isStrip {P : Profile} (hP : P.IsStrip) {σ : ℝ} (hσ : 0 < σ) :
    (scaleProfile P σ).IsStrip where
  lo_pos := mul_pos hσ hP.lo_pos
  lo_lt_hi := mul_lt_mul_of_pos_left hP.lo_lt_hi hσ
  b_smooth := hP.b_smooth.comp (contDiff_id.div_const σ)
  φ_smooth := contDiff_const.mul (hP.φ_smooth.comp (contDiff_id.div_const σ))
  φ_even := fun y => by
    dsimp only [scaleProfile]
    rw [neg_div, hP.φ_even]
  φ_pos := fun y hy => by
    dsimp only [scaleProfile] at hy ⊢
    refine mul_pos (inv_pos.2 (Real.sqrt_pos.2 hσ)) (hP.φ_pos (y / σ) ⟨?_, ?_⟩)
    · rw [lt_div_iff₀ hσ]; linarith [hy.1]
    · rw [div_lt_iff₀ hσ]; linarith [hy.2]
  φ_zero := fun y hy0 hnot => by
    dsimp only [scaleProfile] at hnot ⊢
    have hnot' : y / σ ∉ Ioo P.lo P.hi := fun h => hnot ⟨by
      have := (lt_div_iff₀ hσ).1 h.1; linarith, by
      have := (div_lt_iff₀ hσ).1 h.2; linarith⟩
    rw [hP.φ_zero (y / σ) (div_nonneg hy0 hσ.le) hnot', mul_zero]
  b_deriv := fun y => by
    have hfun : (scaleProfile P σ).b = fun t => P.b (σ⁻¹ * t) :=
      funext fun t => by dsimp only [scaleProfile]; rw [div_eq_inv_mul]
    rw [hfun, deriv_comp_mul_left (f := P.b) σ⁻¹ y, hP.b_deriv, scaleProfile_p P hσ,
      div_eq_inv_mul, smul_eq_mul]
    ring
  b_top := fun y hy => by
    dsimp only [scaleProfile] at hy ⊢
    refine hP.b_top (y / σ) ?_
    rw [le_div_iff₀ hσ]; linarith
  b_zero := by
    dsimp only [scaleProfile]
    rw [zero_div, hP.b_zero]

/-! ### Part 2: Exact operator equivariance under `y' = σ * y` -/

lemma Gcut_scale2D (ϱ : GevreyBump) {σ : ℝ} (hσ : 0 < σ) (d : ℝ) (z : ℝ × ℝ) :
    Gcut ϱ (σ * d) (σ * z.1, σ * z.2) = σ⁻¹ * Gcut ϱ d z := by
  unfold Gcut
  rw [mul_div_mul_left _ _ hσ.ne', mul_div_mul_left _ _ hσ.ne']
  have hsq : (σ * z.1) ^ 2 + (σ * z.2) ^ 2 = σ ^ 2 * (z.1 ^ 2 + z.2 ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  field_simp [hσ.ne']

lemma nearPotential_scale2D (ϱ : GevreyBump) {σ : ℝ} (hσ : 0 < σ) (d : ℝ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    nearPotential ϱ (σ * d) (fun w => f (w.1 / σ, w.2 / σ)) (σ * z.1, σ * z.2) =
      σ * nearPotential ϱ d f z := by
  unfold nearPotential
  let e : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.mulLeft₀ σ hσ.ne').prodCongr (Homeomorph.mulLeft₀ σ hσ.ne')
  have hmp1 : MeasurePreserving (fun t : ℝ => σ * t) volume (ENNReal.ofReal σ⁻¹ • volume) :=
    ⟨measurable_const_mul σ, by rw [Real.map_volume_mul_left hσ.ne', abs_of_pos (inv_pos.2 hσ)]⟩
  have hmp : MeasurePreserving e (volume : Measure (ℝ × ℝ))
      (ENNReal.ofReal (σ⁻¹ * σ⁻¹) • (volume : Measure (ℝ × ℝ))) := by
    have h1 := hmp1.prod hmp1
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul (inv_pos.2 hσ).le] at h1
    exact h1
  have hcomp := hmp.integral_comp e.measurableEmbedding
    (fun w : ℝ × ℝ => Gcut ϱ (σ * d) ((σ * z.1, σ * z.2) - w) * f (w.1 / σ, w.2 / σ))
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hcomp
  have hinv_s : ∫ w : ℝ × ℝ, Gcut ϱ (σ * d) ((σ * z.1, σ * z.2) - w) * f (w.1 / σ, w.2 / σ) =
      σ ^ 2 * ∫ u : ℝ × ℝ, Gcut ϱ (σ * d) ((σ * z.1, σ * z.2) - e u) * f ((e u).1 / σ, (e u).2 / σ) := by
    have h2 : σ ^ 2 * (σ⁻¹ * σ⁻¹ * ∫ w : ℝ × ℝ, Gcut ϱ (σ * d) ((σ * z.1, σ * z.2) - w) * f (w.1 / σ, w.2 / σ)) =
        ∫ w : ℝ × ℝ, Gcut ϱ (σ * d) ((σ * z.1, σ * z.2) - w) * f (w.1 / σ, w.2 / σ) := by
      field_simp [hσ.ne']
    rw [← h2, ← hcomp]
  rw [hinv_s, ← integral_const_mul, ← integral_const_mul]
  congr 1; funext u
  have he : ∀ u : ℝ × ℝ, e u = (σ * u.1, σ * u.2) := fun _ => rfl
  have hsub : (σ * z.1, σ * z.2) - e u = (σ * (z - u).1, σ * (z - u).2) := by
    rw [he]; ext <;> simp [mul_sub]
  rw [hsub, Gcut_scale2D ϱ hσ d (z - u), he]
  rw [mul_div_cancel_left₀ _ hσ.ne', mul_div_cancel_left₀ _ hσ.ne']
  have hu : (u.1, u.2) = u := Prod.eta u
  rw [hu]; field_simp [hσ.ne']

lemma Kd_scale2D (ϱ : GevreyBump) {σ : ℝ} (hσ : 0 < σ) (d : ℝ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    Kd ϱ (σ * d) (fun w => f (w.1 / σ, w.2 / σ)) (σ * z.1, σ * z.2) = Kd ϱ d f z := by
  let F : ℝ × ℝ → ℝ := nearPotential ϱ (σ * d) (fun w => f (w.1 / σ, w.2 / σ))
  let H : ℝ × ℝ → ℝ := nearPotential ϱ d f
  have hcomp_eq : (fun w : ℝ × ℝ => F (σ • w)) = fun w : ℝ × ℝ => σ * H w :=
    funext fun w => nearPotential_scale2D ϱ hσ d f w
  have hfderiv_eq : ∀ v : ℝ × ℝ, fderiv ℝ F (σ • z) v = fderiv ℝ H z v := fun v => by
    by_cases hd : DifferentiableAt ℝ H z
    · have hF_at : HasFDerivAt (fun w : ℝ × ℝ => F (σ • w)) (σ • fderiv ℝ H z) z := by
        rw [hcomp_eq]
        exact hd.hasFDerivAt.const_mul σ
      have hF_diff : DifferentiableAt ℝ F (σ • z) := by
        have hinv : F = (fun u => F (σ • u)) ∘ (fun w : ℝ × ℝ => σ⁻¹ • w) :=
          funext fun w => by simp [smul_smul, mul_inv_cancel₀ hσ.ne']
        rw [hinv]
        have h1 : DifferentiableAt ℝ (fun u : ℝ × ℝ => F (σ • u)) (σ⁻¹ • (σ • z)) := by
          simpa [smul_smul, inv_mul_cancel₀ hσ.ne'] using hF_at.differentiableAt
        exact h1.comp (σ • z) (differentiableAt_id.const_smul σ⁻¹)
      have hchain : HasFDerivAt (fun w : ℝ × ℝ => F (σ • w))
          ((fderiv ℝ F (σ • z)).comp (σ • ContinuousLinearMap.id ℝ (ℝ × ℝ))) z :=
        hF_diff.hasFDerivAt.comp z (hasFDerivAt_id z |>.const_smul σ)
      have heq := hchain.unique hF_at
      have hap := congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ => T v) heq
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul,
        smul_eq_mul] at hap
      exact mul_left_cancel₀ hσ.ne' hap
    · have hF_nd : ¬ DifferentiableAt ℝ F (σ • z) := fun hFd => by
        have h1 : DifferentiableAt ℝ (fun w : ℝ × ℝ => F (σ • w)) z :=
          hFd.comp z (differentiableAt_id.const_smul σ)
        rw [hcomp_eq] at h1
        have h2 : DifferentiableAt ℝ (fun w : ℝ × ℝ => σ⁻¹ * (σ * H w)) z := h1.const_mul σ⁻¹
        have h3 : (fun w : ℝ × ℝ => σ⁻¹ * (σ * H w)) = H :=
          funext fun w => by field_simp [hσ.ne']
        rw [h3] at h2
        exact hd h2
      rw [fderiv_zero_of_not_differentiableAt hF_nd, fderiv_zero_of_not_differentiableAt hd]
  unfold Kd
  have hsz : (σ * z.1, σ * z.2) = σ • z := rfl
  rw [hsz]
  exact Prod.ext (by simp [F, H, hfderiv_eq]) (by simp [F, H, hfderiv_eq])

lemma fullVel_scale2D (ϱ : GevreyBump) {σ : ℝ} (hσ : 0 < σ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    fullVel ϱ (fun w => f (w.1 / σ, w.2 / σ)) (σ * z.1, σ * z.2) = fullVel ϱ f z := by
  unfold fullVel
  have hmap : Filter.map (fun d : ℝ => σ * d) atTop = atTop := by
    refine le_antisymm (tendsto_id.const_mul_atTop hσ) ?_
    intro s hs
    rw [Filter.mem_map, Filter.mem_atTop_sets] at hs
    obtain ⟨a, ha⟩ := hs
    rw [Filter.mem_atTop_sets]
    refine ⟨σ * a, fun x hx => ?_⟩
    have h1 := ha (x / σ) (by rw [le_div_iff₀ hσ]; linarith)
    simpa [mul_div_cancel₀ _ hσ.ne'] using h1
  have hlim : limUnder atTop (fun d : ℝ => Kd ϱ d (fun w => f (w.1 / σ, w.2 / σ)) (σ * z.1, σ * z.2)) =
      limUnder atTop (fun d : ℝ => Kd ϱ (σ * d) (fun w => f (w.1 / σ, w.2 / σ)) (σ * z.1, σ * z.2)) := by
    unfold limUnder
    have hcomp : (fun d : ℝ => Kd ϱ (σ * d) (fun w => f (w.1 / σ, w.2 / σ)) (σ * z.1, σ * z.2)) =
        (fun d : ℝ => Kd ϱ d (fun w => f (w.1 / σ, w.2 / σ)) (σ * z.1, σ * z.2)) ∘ (fun d : ℝ => σ * d) := rfl
    rw [hcomp, ← Filter.map_map, hmap]
  rw [hlim]
  congr 1; funext d
  exact Kd_scale2D ϱ hσ d f z

lemma selfVel_scale2D (ϱ : GevreyBump) {σ : ℝ} (hσ : 0 < σ) (k : Option ℝ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    selfVel ϱ (scaleKind σ k) (fun w => f (w.1 / σ, w.2 / σ)) (σ * z.1, σ * z.2) = selfVel ϱ k f z := by
  cases k with
  | some d => exact Kd_scale2D ϱ hσ d f z
  | none => exact fullVel_scale2D ϱ hσ f z

lemma graphScalar_scaleY (P : Profile) {σ : ℝ} (hσ : 0 < σ) (Z : ℝ × ℝ → ℝ) (x Y : ℝ) :
    graphScalar (scaleProfile P σ) (scaleY_Z σ Z) (x, σ * Y) = graphScalar P Z (x, Y) := by
  unfold graphScalar
  have hset : {y' | y' ∈ (scaleProfile P σ).E ∧ y' + scaleY_Z σ Z (x, y') ≤ σ * Y} =
      (fun y => σ * y) '' {y | y ∈ P.E ∧ y + Z (x, y) ≤ Y} := by
    ext y'
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · intro ⟨hE, hle⟩
      refine ⟨y' / σ, ⟨(mem_scaleProfile_E_iff P hσ y').1 hE, ?_⟩, mul_div_cancel₀ _ hσ.ne'⟩
      dsimp only [scaleY_Z] at hle
      have h1 : σ * (y' / σ + Z (x, y' / σ)) ≤ σ * Y := by
        rw [mul_add, mul_div_cancel₀ _ hσ.ne']; exact hle
      exact le_of_mul_le_mul_left h1 hσ
    · rintro ⟨y, ⟨hE, hle⟩, rfl⟩
      refine ⟨(mem_scaleProfile_E_iff P hσ _).2 (by rwa [mul_div_cancel_left₀ _ hσ.ne']), ?_⟩
      dsimp only [scaleY_Z]
      rw [mul_div_cancel_left₀ _ hσ.ne', ← mul_add]
      exact mul_le_mul_of_nonneg_left hle hσ.le
  have hex : (∃ y' ∈ (scaleProfile P σ).E, y' + scaleY_Z σ Z (x, y') ≤ σ * Y) ↔
      (∃ y ∈ P.E, y + Z (x, y) ≤ Y) := by
    constructor
    · rintro ⟨y', h1, h2⟩
      have hm : y' ∈ (fun y => σ * y) '' {y | y ∈ P.E ∧ y + Z (x, y) ≤ Y} := hset ▸ ⟨h1, h2⟩
      obtain ⟨y, hy, _⟩ := hm; exact ⟨y, hy.1, hy.2⟩
    · rintro ⟨y, h1, h2⟩
      have hm : σ * y ∈ {y' | y' ∈ (scaleProfile P σ).E ∧ y' + scaleY_Z σ Z (x, y') ≤ σ * Y} :=
        hset.symm ▸ ⟨y, ⟨h1, h2⟩, rfl⟩
      exact ⟨σ * y, hm.1, hm.2⟩
  by_cases h : ∃ y ∈ P.E, y + Z (x, y) ≤ Y
  · have h' := hex.2 h
    simp only [h, h', ↓reduceIte]
    rw [hset]
    have hbdd : BddAbove {y | y ∈ P.E ∧ y + Z (x, y) ≤ Y} :=
      ⟨P.hi, fun y hy => (abs_le.1 hy.1.2).2⟩
    have hne : {y | y ∈ P.E ∧ y + Z (x, y) ≤ Y}.Nonempty := by
      obtain ⟨y, h1, h2⟩ := h; exact ⟨y, h1, h2⟩
    have hsup : sSup ((fun y => σ * y) '' {y | y ∈ P.E ∧ y + Z (x, y) ≤ Y}) =
        σ * sSup {y | y ∈ P.E ∧ y + Z (x, y) ≤ Y} :=
      ((OrderIso.mulLeft₀ σ hσ).map_csSup' hne hbdd).symm
    rw [hsup]; dsimp only [scaleProfile]; rw [mul_div_cancel_left₀ _ hσ.ne']
  · have h' : ¬ ∃ y' ∈ (scaleProfile P σ).E, y' + scaleY_Z σ Z (x, y') ≤ σ * Y := fun hc => h (hex.1 hc)
    simp only [h, h', ↓reduceIte]
    dsimp only [scaleProfile]; rw [mul_div_cancel_left₀ _ hσ.ne']

lemma physScalar_scaleY (P : Profile) {σ : ℝ} (hσ : 0 < σ) (lam : ℝ) (Z : ℝ × ℝ → ℝ) (w : ℝ × ℝ) :
    physScalar (scaleProfile P σ) (lam / σ) (scaleY_Z σ Z) w =
      physScalar P lam Z (w.1 / σ, w.2 / σ) := by
  unfold physScalar
  have h1 : (lam / σ) * w.1 = lam * (w.1 / σ) := by ring
  have h2 : w.2 = σ * (w.2 / σ) := (mul_div_cancel₀ _ hσ.ne').symm
  rw [h1]
  conv_lhs => rw [h2]
  exact graphScalar_scaleY P hσ Z (lam * (w.1 / σ)) (w.2 / σ)

lemma graphVel_scaleY (ϱ : GevreyBump) {σ : ℝ} (hσ : 0 < σ) (k : Option ℝ) (P : Profile) (lam : ℝ)
    (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    graphVel ϱ (scaleKind σ k) (scaleProfile P σ) (lam / σ) (scaleY_Z σ Z) (q.1, σ * q.2) =
      graphVel ϱ k P lam Z q := by
  unfold graphVel
  have hph : physScalar (scaleProfile P σ) (lam / σ) (scaleY_Z σ Z) =
      fun w => physScalar P lam Z (w.1 / σ, w.2 / σ) :=
    funext fun w => physScalar_scaleY P hσ lam Z w
  rw [hph]
  have hpt : (q.1 / (lam / σ), σ * q.2 + scaleY_Z σ Z (q.1, σ * q.2)) =
      (σ * (q.1 / lam), σ * (q.2 + Z q)) := by
    dsimp only [scaleY_Z]
    rw [mul_div_cancel_left₀ _ hσ.ne']
    have hq : (q.1, q.2) = q := Prod.eta q
    rw [hq]; ext
    · field_simp [hσ.ne']
    · ring
  rw [hpt]
  exact selfVel_scale2D ϱ hσ k (physScalar P lam Z) (q.1 / lam, q.2 + Z q)

lemma stripU_scaleProfile {P : Profile} (hP : P.IsStrip) {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    stripU (scaleProfile P σ) (σ * y) = stripU P y := by
  unfold stripU
  have hcomp := Measure.integral_comp_mul_left
    (g := fun z : ℝ => log |σ * y - z| * (scaleProfile P σ).p z) σ
  rw [smul_eq_mul, abs_of_pos (inv_pos.2 hσ)] at hcomp
  have hrew : ∫ z : ℝ, log |σ * y - z| * (scaleProfile P σ).p z =
      ∫ u : ℝ, (log σ * P.p u + log |y - u| * P.p u) := by
    have hmul : ∫ z : ℝ, log |σ * y - z| * (scaleProfile P σ).p z =
        σ * ∫ u : ℝ, log |σ * y - σ * u| * (scaleProfile P σ).p (σ * u) := by
      have : σ * (σ⁻¹ * ∫ z : ℝ, log |σ * y - z| * (scaleProfile P σ).p z) =
          ∫ z : ℝ, log |σ * y - z| * (scaleProfile P σ).p z := by field_simp [hσ.ne']
      rw [← this, ← hcomp]
    rw [hmul, ← integral_const_mul]
    have hae : ∀ᵐ u : ℝ ∂volume,
        σ * (log |σ * y - σ * u| * (scaleProfile P σ).p (σ * u)) =
        log σ * P.p u + log |y - u| * P.p u := by
      filter_upwards [ae_iff.2 (show volume {u : ℝ | ¬ u ≠ y} = 0 by simp)] with u hu
      have hne : y - u ≠ 0 := sub_ne_zero.2 (Ne.symm hu)
      rw [scaleProfile_p P hσ, mul_div_cancel_left₀ _ hσ.ne', ← mul_sub, abs_mul, abs_of_pos hσ,
        Real.log_mul hσ.ne' (abs_ne_zero.2 hne)]
      field_simp [hσ.ne']
    exact integral_congr_ae hae
  -- `∫ P.p u du = 0` because `P.p` is odd and compactly supported!
  have hp_int : Integrable P.p volume := by
    have hcont : Continuous P.p := by
      have heq : P.p = fun t => -deriv P.b t := funext fun t => by rw [hP.b_deriv]; ring
      rw [heq]; exact (contDiff_infty_iff_deriv.1 hP.b_smooth).2.continuous.neg
    have hsupp : HasCompactSupport P.p := HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -P.hi) (b := P.hi)) fun t ht => by
        by_contra hnot
        have hgt : P.hi < |t| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with h1 | h2
          · rw [abs_of_neg (by linarith [hP.lo_pos, hP.lo_lt_hi])]; linarith
          · rw [abs_of_pos (by linarith [hP.lo_pos, hP.lo_lt_hi])]; linarith
        have hzero : P.φ |t| = 0 := hP.φ_zero |t| (abs_nonneg t) (fun h => not_lt_of_ge h.2.le hgt)
        have hφ0 : P.φ t = 0 := by
          rcases le_total 0 t with h | h
          · rwa [abs_of_nonneg h] at hzero
          · rw [← hP.φ_even t]; rwa [abs_of_nonpos h] at hzero
        exact ht (by unfold Profile.p; rw [hφ0]; simp)
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hp_zero : ∫ u : ℝ, P.p u = 0 := by
    have hodd : ∀ u : ℝ, P.p (-u) = -P.p u := fun u => by
      unfold Profile.p; rw [Real.sign_neg, hP.φ_even]; ring
    have hneg := (Measure.measurePreserving_neg volume).integral_comp (Homeomorph.neg ℝ).measurableEmbedding P.p
    change ∫ u : ℝ, P.p (-u) = ∫ u : ℝ, P.p u at hneg
    simp_rw [hodd, integral_neg] at hneg
    linarith
  have hlog_int : Integrable (fun u : ℝ => log |y - u| * P.p u) volume := by
    have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ u, |P.p u| ≤ M := by
      have hcont : Continuous P.p := by
        have heq : P.p = fun t => -deriv P.b t := funext fun t => by rw [hP.b_deriv]; ring
        rw [heq]; exact (contDiff_infty_iff_deriv.1 hP.b_smooth).2.continuous.neg
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-P.hi) P.hi) hcont.continuousOn
      refine ⟨max M 0, le_max_right _ _, fun u => ?_⟩
      by_cases hu : u ∈ Icc (-P.hi) P.hi
      · exact (hM u hu).trans (le_max_left _ _)
      · have hgt : P.hi < |u| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hu
          rcases hu with h1' | h2'
          · rw [abs_of_neg (by linarith [hP.lo_pos, hP.lo_lt_hi])]; linarith
          · rw [abs_of_pos (by linarith [hP.lo_pos, hP.lo_lt_hi])]; linarith
        have hzero : P.φ |u| = 0 := hP.φ_zero |u| (abs_nonneg u) (fun h => not_lt_of_ge h.2.le hgt)
        have hφ0 : P.φ u = 0 := by
          rcases le_total 0 u with h | h
          · rwa [abs_of_nonneg h] at hzero
          · rw [← hP.φ_even u]; rwa [abs_of_nonpos h] at hzero
        unfold Profile.p; rw [hφ0]; simp
    obtain ⟨M, hM0, hM⟩ := hM
    have hdom : Integrable (fun u : ℝ => M * (Icc (-P.hi) P.hi).indicator (fun t => |log (|y - t|)|) u) volume := by
      have htr : IntegrableOn (fun t : ℝ => |log (|y - t|)|) (Icc (-P.hi) P.hi) volume := by
        have h2 : Integrable (fun t : ℝ => |log (|t|)|) (volume.restrict (Icc (y - P.hi) (y + P.hi))) := by
          have hi : IntervalIntegrable (fun t : ℝ => |log t|) volume (y - P.hi) (y + P.hi) :=
            (intervalIntegral.intervalIntegrable_log' (a := y - P.hi) (b := y + P.hi)).norm
          have h2' : Integrable (fun t : ℝ => |log t|) (volume.restrict (Icc (y - P.hi) (y + P.hi))) :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hP.lo_pos, hP.lo_lt_hi])).1 hi
          simpa only [Real.log_abs] using h2'
        have hmp := (Measure.measurePreserving_sub_left volume y).restrict_preimage_emb
          (Homeomorph.subLeft y).measurableEmbedding (Icc (y - P.hi) (y + P.hi))
        have hpre : (fun t => y - t) ⁻¹' Icc (y - P.hi) (y + P.hi) = Icc (-P.hi) P.hi := by
          ext t; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
        rw [hpre] at hmp
        exact (hmp.integrable_comp_emb (Homeomorph.subLeft y).measurableEmbedding (g := fun t => |log (|t|)|)).2 h2
      exact (integrable_indicator_iff measurableSet_Icc |>.2 htr).const_mul M
    have hmeas : AEStronglyMeasurable (fun u : ℝ => log |y - u| * P.p u) volume :=
      ((Real.measurable_log.comp (continuous_abs.comp (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable).mul
        hp_int.aestronglyMeasurable
    refine hdom.mono' hmeas (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hu : u ∈ Icc (-P.hi) P.hi
    · rw [Set.indicator_of_mem hu]; rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hM u) (abs_nonneg _)
    · rw [Set.indicator_of_notMem hu, mul_zero]
      have hgt : P.hi < |u| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hu
        rcases hu with h1' | h2'
        · rw [abs_of_neg (by linarith [hP.lo_pos, hP.lo_lt_hi])]; linarith
        · rw [abs_of_pos (by linarith [hP.lo_pos, hP.lo_lt_hi])]; linarith
      have hzero : P.φ |u| = 0 := hP.φ_zero |u| (abs_nonneg u) (fun h => not_lt_of_ge h.2.le hgt)
      have hφ0 : P.φ u = 0 := by
        rcases le_total 0 u with h | h
        · rwa [abs_of_nonneg h] at hzero
        · rw [← hP.φ_even u]; rwa [abs_of_nonpos h] at hzero
      unfold Profile.p; rw [hφ0]; simp
  rw [hrew, integral_add (hp_int.const_mul (log σ)) hlog_int, integral_const_mul, hp_zero, mul_zero, zero_add]

lemma Tcut_scaleY (ϱ : GevreyBump) {σ : ℝ} (hσ : 0 < σ) (d lam : ℝ) (P : Profile)
    (Z q : ℝ × ℝ → ℝ) (a : ℝ × ℝ) :
    (lam / σ) * Tcut ϱ (σ * d) (lam / σ) (scaleProfile P σ) (scaleY_Z σ Z) (scaleY σ q) (a.1, σ * a.2) =
      lam * Tcut ϱ d lam P Z q a := by
  unfold Tcut
  rw [← integral_const_mul, ← integral_const_mul]
  congr 1; funext x'
  rw [← integral_const_mul, ← integral_const_mul]
  have hpre : (fun y' : ℝ => σ * y') ⁻¹' (scaleProfile P σ).E = P.E := by
    ext y'; simp only [mem_preimage, mem_scaleProfile_E_iff P hσ, mul_div_cancel_left₀ _ hσ.ne']
  have hcomp : ∫ y' in (scaleProfile P σ).E,
        (lam / σ) * (Gcut ϱ (σ * d) ((a.1 - x') / (lam / σ),
          σ * a.2 - y' + scaleY_Z σ Z (a.1, σ * a.2) - scaleY_Z σ Z (x', y')) *
          scaleY σ q (x', y') / (lam / σ)) =
      σ * ∫ y' in P.E,
        (lam / σ) * (Gcut ϱ (σ * d) ((a.1 - x') / (lam / σ),
          σ * a.2 - σ * y' + scaleY_Z σ Z (a.1, σ * a.2) - scaleY_Z σ Z (x', σ * y')) *
          scaleY σ q (x', σ * y') / (lam / σ)) := by
    have h1 := Measure.integral_comp_mul_left
      (g := (scaleProfile P σ).E.indicator fun y' =>
        (lam / σ) * (Gcut ϱ (σ * d) ((a.1 - x') / (lam / σ),
          σ * a.2 - y' + scaleY_Z σ Z (a.1, σ * a.2) - scaleY_Z σ Z (x', y')) *
          scaleY σ q (x', y') / (lam / σ))) σ
    rw [smul_eq_mul, abs_of_pos (inv_pos.2 hσ)] at h1
    have hmeasE : MeasurableSet P.E := by
      have : P.E = {y | P.lo ≤ |y|} ∩ {y | |y| ≤ P.hi} := rfl
      rw [this]
      exact (measurableSet_le measurable_const continuous_abs.measurable).inter
        (measurableSet_le continuous_abs.measurable measurable_const)
    have hmeasEσ : MeasurableSet (scaleProfile P σ).E := by
      have : (scaleProfile P σ).E = {y | σ * P.lo ≤ |y|} ∩ {y | |y| ≤ σ * P.hi} := rfl
      rw [this]
      exact (measurableSet_le measurable_const continuous_abs.measurable).inter
        (measurableSet_le continuous_abs.measurable measurable_const)
    rw [← integral_indicator hmeasEσ, ← integral_indicator hmeasE]
    let g_ind : ℝ → ℝ := (scaleProfile P σ).E.indicator fun y' =>
      (lam / σ) * (Gcut ϱ (σ * d) ((a.1 - x') / (lam / σ),
        σ * a.2 - y' + scaleY_Z σ Z (a.1, σ * a.2) - scaleY_Z σ Z (x', y')) *
        scaleY σ q (x', y') / (lam / σ))
    have hmul : σ * (σ⁻¹ * ∫ y' : ℝ, g_ind y') = ∫ y' : ℝ, g_ind y' := by field_simp [hσ.ne']
    change ∫ y' : ℝ, g_ind y' = _
    rw [← hmul]
    have h1' : ∫ x : ℝ, g_ind (σ * x) = σ⁻¹ * ∫ y : ℝ, g_ind y := h1
    rw [← h1']
    congr 1; refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
    by_cases hy : y' ∈ P.E
    · have hy' : σ * y' ∈ (scaleProfile P σ).E := (mem_scaleProfile_E_iff P hσ _).2 (by rwa [mul_div_cancel_left₀ _ hσ.ne'])
      simp [g_ind, hy, hy']
    · have hy' : σ * y' ∉ (scaleProfile P σ).E := fun hc => hy (by
        have := (mem_scaleProfile_E_iff P hσ _).1 hc; rwa [mul_div_cancel_left₀ _ hσ.ne'] at this)
      simp [g_ind, hy, hy']
  rw [hcomp, ← integral_const_mul]
  refine setIntegral_congr_fun (by
    have : P.E = {y | P.lo ≤ |y|} ∩ {y | |y| ≤ P.hi} := rfl
    rw [this]
    exact (measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)) fun y' _ => ?_
  dsimp only [scaleY_Z, scaleY]
  rw [mul_div_cancel_left₀ _ hσ.ne', mul_div_cancel_left₀ _ hσ.ne']
  have ha : (a.1, a.2) = a := Prod.eta a
  rw [ha]
  have harg : ((a.1 - x') / (lam / σ), σ * a.2 - σ * y' + σ * Z a - σ * Z (x', y')) =
      (σ * ((a.1 - x') / lam), σ * (a.2 - y' + Z a - Z (x', y'))) := by
    ext
    · field_simp [hσ.ne']
    · ring
  rw [harg, Gcut_scale2D ϱ hσ d ((a.1 - x') / lam, a.2 - y' + Z a - Z (x', y'))]
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp
  · field_simp [hσ.ne', hlam]

lemma dxT_scaleY (ϱ : GevreyBump) {σ : ℝ} (hσ : 0 < σ) (k : Option ℝ) {lam : ℝ} (hlam : 0 < lam)
    (P : Profile) (Z q : ℝ × ℝ → ℝ) (a : ℝ × ℝ)
    (htend : k = none → ∃ L : ℝ, Tendsto (fun d : ℝ => deriv (fun x => Tcut ϱ d lam P Z q (x, a.2)) a.1) atTop (𝓝 L)) :
    (lam / σ) * dxT ϱ (scaleKind σ k) (lam / σ) (scaleProfile P σ) (scaleY_Z σ Z) (scaleY σ q) (a.1, σ * a.2) =
      lam * dxT ϱ k lam P Z q a := by
  have hcut : ∀ d : ℝ,
      (lam / σ) * deriv (fun x => Tcut ϱ (σ * d) (lam / σ) (scaleProfile P σ) (scaleY_Z σ Z) (scaleY σ q) (x, σ * a.2)) a.1 =
      lam * deriv (fun x => Tcut ϱ d lam P Z q (x, a.2)) a.1 := fun d => by
    have hfun : (fun x => (lam / σ) * Tcut ϱ (σ * d) (lam / σ) (scaleProfile P σ) (scaleY_Z σ Z) (scaleY σ q) (x, σ * a.2)) =
        fun x => lam * Tcut ϱ d lam P Z q (x, a.2) :=
      funext fun x => Tcut_scaleY ϱ hσ d lam P Z q (x, a.2)
    have h1 := congrArg (fun g : ℝ → ℝ => deriv g a.1) hfun
    simpa only [deriv_const_mul_field] using h1
  cases k with
  | some d => exact hcut d
  | none =>
    obtain ⟨L, hL⟩ := htend rfl
    have hL_sc : Tendsto (fun d : ℝ => deriv (fun x => Tcut ϱ (σ * d) (lam / σ) (scaleProfile P σ) (scaleY_Z σ Z) (scaleY σ q) (x, σ * a.2)) a.1)
        atTop (𝓝 (σ * L)) := by
      have h1 := hL.const_mul σ
      refine h1.congr fun d => ?_
      have h2 := hcut d
      have h3 : deriv (fun x => Tcut ϱ (σ * d) (lam / σ) (scaleProfile P σ) (scaleY_Z σ Z) (scaleY σ q) (x, σ * a.2)) a.1 =
          σ * deriv (fun x => Tcut ϱ d lam P Z q (x, a.2)) a.1 := by
        have h4 : (lam / σ) * (σ * deriv (fun x => Tcut ϱ d lam P Z q (x, a.2)) a.1) =
            lam * deriv (fun x => Tcut ϱ d lam P Z q (x, a.2)) a.1 := by field_simp [hσ.ne']
        exact mul_left_cancel₀ (div_ne_zero hlam.ne' hσ.ne') (h2.trans h4.symm)
      exact h3.symm
    have hL_unsc : Tendsto (fun d : ℝ => deriv (fun x => Tcut ϱ d (lam / σ) (scaleProfile P σ) (scaleY_Z σ Z) (scaleY σ q) (x, σ * a.2)) a.1)
        atTop (𝓝 (σ * L)) := by
      have h1 := hL_sc.comp (tendsto_id.const_mul_atTop (inv_pos.2 hσ))
      refine h1.congr fun d => ?_
      simp [Function.comp, mul_inv_cancel_left₀ hσ.ne']
    dsimp only [dxT, scaleKind]
    rw [hL.limUnder_eq, hL_unsc.limUnder_eq]
    field_simp [hσ.ne']

lemma graphAZ_scaleY (ϱ : GevreyBump) {σ : ℝ} (hσ : 0 < σ) (k : Option ℝ) (P : Profile)
    (lam Bhat : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    graphAZ ϱ (scaleKind σ k) (scaleProfile P σ) (lam / σ) (Bhat / σ) (scaleY_Φ σ Φ) (scaleY_Z σ Z) (q.1, σ * q.2) =
      graphAZ ϱ k P lam Bhat Φ Z q := by
  unfold graphAZ graphA
  have hv := congrArg Prod.fst (graphVel_scaleY ϱ hσ k P lam Z q)
  unfold graphVel at hv
  have hph : physScalar (scaleProfile P σ) (lam / σ) (scaleY_Z σ Z) =
      fun w => physScalar P lam Z (w.1 / σ, w.2 / σ) :=
    funext fun w => physScalar_scaleY P hσ lam Z w
  rw [hv]
  dsimp only [scaleY_Z, scaleY_Φ]
  rw [mul_div_cancel_left₀ _ hσ.ne']
  have hq : (q.1, q.2) = q := Prod.eta q
  rw [hq]
  have h1 : (Bhat / σ) * (σ * q.2 + σ * Z q) = Bhat * (q.2 + Z q) := by field_simp [hσ.ne']
  have h2 : (σ * q.2 + σ * Z q) / σ = q.2 + Z q := by field_simp [hσ.ne']
  rw [h1, h2]

lemma divΦ_scaleY {σ : ℝ} (hσ : 0 < σ) (lam : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    divΦ (lam / σ) (scaleY_Φ σ Φ) (z.1, σ * z.2) = σ⁻¹ * divΦ lam Φ z := by
  unfold divΦ
  let D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (σ⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hEq : scaleY_Φ σ Φ = fun w => Φ (D w) := funext fun w => by
    dsimp only [scaleY_Φ, D]; simp [div_eq_inv_mul]
  have hDz : D (z.1, σ * z.2) = z := by
    ext <;> simp [D, inv_mul_cancel_left₀ hσ.ne']
  by_cases hd : DifferentiableAt ℝ Φ z
  · have hfd : HasFDerivAt (scaleY_Φ σ Φ) ((fderiv ℝ Φ z).comp D) (z.1, σ * z.2) := by
      rw [hEq]
      have h1 : HasFDerivAt Φ (fderiv ℝ Φ z) (D (z.1, σ * z.2)) := by rw [hDz]; exact hd.hasFDerivAt
      exact h1.comp (z.1, σ * z.2) D.hasFDerivAt
    rw [hfd.fderiv]
    have hD10 : D (1, 0) = (1, 0) := by ext <;> simp [D]
    have hD01 : D (0, 1) = σ⁻¹ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp [D]
    simp only [ContinuousLinearMap.comp_apply, hD10, hD01, map_smul, Prod.smul_snd, smul_eq_mul]
    field_simp [hσ.ne']
  · have hnd : ¬ DifferentiableAt ℝ (scaleY_Φ σ Φ) (z.1, σ * z.2) := fun h1 => by
      let Dinv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (σ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      have hΦ : Φ = fun w => scaleY_Φ σ Φ (Dinv w) := funext fun w => by
        dsimp only [scaleY_Φ, Dinv]; simp [mul_div_cancel_left₀ _ hσ.ne']
      have hDz' : Dinv z = (z.1, σ * z.2) := by ext <;> simp [Dinv]
      have h2 : DifferentiableAt ℝ Φ z := by
        rw [hΦ]
        exact (hDz'.symm ▸ h1).comp z Dinv.differentiableAt
      exact hd h2
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd]
    simp

lemma cSmOp_scaleY (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) {σ : ℝ} (hσ : 0 < σ)
    (k : Option ℝ) (lamf lam Bhat : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    cSmOp ϱ (scaleKind σ k) (scaleProfile P σ) (lamf / σ) (lam / σ) (Bhat / σ) (scaleY_Φ σ Φ) (scaleY_Z σ Z) (q.1, σ * q.2) =
      σ⁻¹ * cSmOp ϱ k P lamf lam Bhat Φ Z q := by
  unfold cSmOp
  rw [graphAZ_scaleY ϱ hσ k P lam Bhat Φ Z q, stripU_scaleProfile hP hσ q.2]
  ring

lemma mMultOp_scaleY (ϱ : GevreyBump) {σ : ℝ} (hσ : 0 < σ) (k : Option ℝ) (P : Profile)
    (lam Bhat : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    mMultOp ϱ (scaleKind σ k) (scaleProfile P σ) (lam / σ) (Bhat / σ) (scaleY_Φ σ Φ) (scaleY_Z σ Z) (q.1, σ * q.2) =
      σ⁻¹ * mMultOp ϱ k P lam Bhat Φ Z q := by
  unfold mMultOp dxFn
  have hdx : deriv (fun x => graphAZ ϱ (scaleKind σ k) (scaleProfile P σ) (lam / σ) (Bhat / σ)
        (scaleY_Φ σ Φ) (scaleY_Z σ Z) (x, σ * q.2)) q.1 =
      deriv (fun x => graphAZ ϱ k P lam Bhat Φ Z (x, q.2)) q.1 := by
    congr 1; funext x; exact graphAZ_scaleY ϱ hσ k P lam Bhat Φ Z (x, q.2)
  rw [hdx]
  dsimp only [scaleY_Z]
  rw [mul_div_cancel_left₀ _ hσ.ne']
  have hq : (q.1, q.2) = q := Prod.eta q
  rw [hq, show σ * q.2 + σ * Z q = σ * (q.2 + Z q) by ring, divΦ_scaleY hσ lam Φ (q.1, q.2 + Z q)]
  ring

lemma dxT_const_mul (ϱ : GevreyBump) (k' : Option ℝ) (lam' : ℝ) (P : Profile)
    (Z' g : ℝ × ℝ → ℝ) (c : ℝ) (a : ℝ × ℝ)
    (htend : k' = none → ∃ L : ℝ, Tendsto (fun d : ℝ => deriv (fun x => Tcut ϱ d lam' P Z' g (x, a.2)) a.1) atTop (𝓝 L)) :
    dxT ϱ k' lam' P Z' (fun p => c * g p) a = c * dxT ϱ k' lam' P Z' g a := by
  have hTc : ∀ d x, Tcut ϱ d lam' P Z' (fun p => c * g p) (x, a.2) =
      c * Tcut ϱ d lam' P Z' g (x, a.2) := fun d x => by
    unfold Tcut
    rw [← integral_const_mul]
    congr 1; funext x'
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (by
      have : P.E = {y | P.lo ≤ |y|} ∩ {y | |y| ≤ P.hi} := rfl
      rw [this]
      exact (measurableSet_le measurable_const continuous_abs.measurable).inter
        (measurableSet_le continuous_abs.measurable measurable_const)) fun y' _ => by ring
  cases k' with
  | some d =>
    dsimp only [dxT]
    have hfun : (fun x => Tcut ϱ d lam' P Z' (fun p => c * g p) (x, a.2)) =
        fun x => c * Tcut ϱ d lam' P Z' g (x, a.2) := funext fun x => hTc d x
    rw [hfun, deriv_const_mul_field]
  | none =>
    dsimp only [dxT]
    obtain ⟨L, hL⟩ := htend rfl
    have hfun : (fun d => deriv (fun x => Tcut ϱ d lam' P Z' (fun p => c * g p) (x, a.2)) a.1) =
        fun d => c * deriv (fun x => Tcut ϱ d lam' P Z' g (x, a.2)) a.1 :=
      funext fun d => by
        have hf : (fun x => Tcut ϱ d lam' P Z' (fun p => c * g p) (x, a.2)) =
            fun x => c * Tcut ϱ d lam' P Z' g (x, a.2) := funext fun x => hTc d x
        rw [hf, deriv_const_mul_field]
    rw [hfun, hL.limUnder_eq, (hL.const_mul c).limUnder_eq]

lemma dxT_tendsto_of_scaleY (ϱ : GevreyBump) {σ : ℝ} (hσ : 0 < σ) {lam : ℝ} (hlam : 0 < lam)
    (P : Profile) (Z q : ℝ × ℝ → ℝ) (a : ℝ × ℝ)
    (ht : ∃ L : ℝ, Tendsto (fun d : ℝ => deriv (fun x => Tcut ϱ d lam P Z q (x, a.2)) a.1) atTop (𝓝 L)) :
    ∃ L' : ℝ, Tendsto (fun d : ℝ => deriv (fun x => Tcut ϱ d (lam / σ) (scaleProfile P σ)
      (scaleY_Z σ Z) (scaleY σ q) (x, σ * a.2)) a.1) atTop (𝓝 L') := by
  obtain ⟨L, hL⟩ := ht
  refine ⟨σ * L, ?_⟩
  have hcut : ∀ d : ℝ,
      deriv (fun x => Tcut ϱ (σ * d) (lam / σ) (scaleProfile P σ) (scaleY_Z σ Z) (scaleY σ q) (x, σ * a.2)) a.1 =
      σ * deriv (fun x => Tcut ϱ d lam P Z q (x, a.2)) a.1 := fun d => by
    have hfun : (fun x => (lam / σ) * Tcut ϱ (σ * d) (lam / σ) (scaleProfile P σ) (scaleY_Z σ Z) (scaleY σ q) (x, σ * a.2)) =
        fun x => lam * Tcut ϱ d lam P Z q (x, a.2) := funext fun x => Tcut_scaleY ϱ hσ d lam P Z q (x, a.2)
    have h1 := congrArg (fun g : ℝ → ℝ => deriv g a.1) hfun
    simp only [deriv_const_mul_field] at h1
    have h2 : (lam / σ) * (σ * deriv (fun x => Tcut ϱ d lam P Z q (x, a.2)) a.1) =
        lam * deriv (fun x => Tcut ϱ d lam P Z q (x, a.2)) a.1 := by field_simp [hσ.ne']
    exact mul_left_cancel₀ (div_ne_zero hlam.ne' hσ.ne') (h1.trans h2.symm)
  have h1 := (hL.const_mul σ).congr fun d => (hcut d).symm
  have h2 := h1.comp (tendsto_id.const_mul_atTop (inv_pos.2 hσ))
  refine h2.congr fun d => ?_
  simp [Function.comp, mul_inv_cancel_left₀ hσ.ne']

lemma RvOp_scaleY (ϱ : GevreyBump) {σ : ℝ} (hσ : 0 < σ) (k : Option ℝ) (P : Profile)
    {lamf lam : ℝ} (hlamf : 0 < lamf) (hlam : 0 < lam) (Bhat : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (Z v : ℝ × ℝ → ℝ) (q : ℝ × ℝ)
    (htk : k = none → ∃ L, Tendsto (fun d => deriv (fun x => Tcut ϱ d lam P Z (fun r => P.φ r.2 * v r) (x, q.2)) q.1) atTop (𝓝 L))
    (htf : ∃ L, Tendsto (fun d => deriv (fun x => Tcut ϱ d lamf P (fun _ => 0) (fun r => P.φ r.2 * v r) (x, q.2)) q.1) atTop (𝓝 L)) :
    RvOp ϱ (scaleKind σ k) (scaleProfile P σ) (lamf / σ) (lam / σ) (Bhat / σ) (scaleY_Φ σ Φ)
      (scaleY_Z σ Z) (scaleY σ v) (q.1, σ * q.2) =
      σ⁻¹ * RvOp ϱ k P lamf lam Bhat Φ Z v q := by
  unfold RvOp
  rw [mMultOp_scaleY ϱ hσ k P lam Bhat Φ Z q]
  have hv_at : scaleY σ v (q.1, σ * q.2) = v q := by
    dsimp only [scaleY]; rw [mul_div_cancel_left₀ _ hσ.ne']
  have hsg : Real.sign (σ * q.2) = Real.sign q.2 := by
    rcases lt_trichotomy q.2 0 with h | h | h
    · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_pos_of_neg hσ h)]
    · rw [h, mul_zero]
    · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos hσ h)]
  have hφ_at : (scaleProfile P σ).φ (σ * q.2) = (√σ)⁻¹ * P.φ q.2 := by
    dsimp only [scaleProfile]; rw [mul_div_cancel_left₀ _ hσ.ne']
  have hφv : (fun p : ℝ × ℝ => (scaleProfile P σ).φ p.2 * scaleY σ v p) =
      fun p => (√σ)⁻¹ * scaleY σ (fun r => P.φ r.2 * v r) p :=
    funext fun p => by dsimp only [scaleProfile, scaleY]; ring
  have hZ0 : scaleY_Z σ (fun _ => (0 : ℝ)) = fun _ => (0 : ℝ) := funext fun _ => by simp [scaleY_Z]
  have htk_sc : scaleKind σ k = none → ∃ L', Tendsto (fun d => deriv (fun x =>
      Tcut ϱ d (lam / σ) (scaleProfile P σ) (scaleY_Z σ Z) (scaleY σ (fun r => P.φ r.2 * v r)) (x, σ * q.2)) q.1) atTop (𝓝 L') := by
    intro hkn
    have hk0 : k = none := by cases k with | none => rfl | some d => simp [scaleKind] at hkn
    exact dxT_tendsto_of_scaleY ϱ hσ hlam P Z (fun r => P.φ r.2 * v r) q (htk hk0)
  have htf_sc : (none : Option ℝ) = none → ∃ L', Tendsto (fun d => deriv (fun x =>
      Tcut ϱ d (lamf / σ) (scaleProfile P σ) (fun _ => 0) (scaleY σ (fun r => P.φ r.2 * v r)) (x, σ * q.2)) q.1) atTop (𝓝 L') := fun _ => by
    simpa [hZ0] using dxT_tendsto_of_scaleY ϱ hσ hlamf P (fun _ => 0) (fun r => P.φ r.2 * v r) q htf
  rw [hv_at, hsg, hφ_at, hφv,
    dxT_const_mul ϱ (scaleKind σ k) (lam / σ) (scaleProfile P σ) (scaleY_Z σ Z) _ _ (q.1, σ * q.2) htk_sc,
    dxT_const_mul ϱ none (lamf / σ) (scaleProfile P σ) (fun _ => 0) _ _ (q.1, σ * q.2) htf_sc]
  have h1 := dxT_scaleY ϱ hσ k hlam P Z (fun r => P.φ r.2 * v r) q htk
  have h2 := dxT_scaleY ϱ hσ none hlamf P (fun _ => 0) (fun r => P.φ r.2 * v r) q (fun _ => htf)
  dsimp only [scaleKind] at h2
  rw [hZ0] at h2
  have hsq : (√σ)⁻¹ * (√σ)⁻¹ = σ⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hσ.le]
  calc σ⁻¹ * mMultOp ϱ k P lam Bhat Φ Z q * v q +
        Real.sign q.2 * ((√σ)⁻¹ * P.φ q.2) *
          (lam / σ * ((√σ)⁻¹ * dxT ϱ (scaleKind σ k) (lam / σ) (scaleProfile P σ) (scaleY_Z σ Z)
              (scaleY σ (fun r => P.φ r.2 * v r)) (q.1, σ * q.2)) -
            lamf / σ * ((√σ)⁻¹ * dxT ϱ none (lamf / σ) (scaleProfile P σ) (fun _ => 0)
              (scaleY σ (fun r => P.φ r.2 * v r)) (q.1, σ * q.2)))
      = σ⁻¹ * mMultOp ϱ k P lam Bhat Φ Z q * v q +
        ((√σ)⁻¹ * (√σ)⁻¹) * (Real.sign q.2 * P.φ q.2 *
          ((lam / σ) * dxT ϱ (scaleKind σ k) (lam / σ) (scaleProfile P σ) (scaleY_Z σ Z)
              (scaleY σ (fun r => P.φ r.2 * v r)) (q.1, σ * q.2) -
            (lamf / σ) * dxT ϱ none (lamf / σ) (scaleProfile P σ) (fun _ => 0)
              (scaleY σ (fun r => P.φ r.2 * v r)) (q.1, σ * q.2))) := by ring
    _ = σ⁻¹ * (mMultOp ϱ k P lam Bhat Φ Z q * v q +
          Real.sign q.2 * P.φ q.2 *
            (lam * dxT ϱ k lam P Z (fun r => P.φ r.2 * v r) q -
              lamf * dxT ϱ none lamf P (fun _ => 0) (fun r => P.φ r.2 * v r) q)) := by
        rw [h1, h2, hsq]; ring

lemma R0Op_scaleY (ϱ : GevreyBump) {σ : ℝ} (hσ : 0 < σ) (k : Option ℝ) (P : Profile)
    {lamf lam : ℝ} (hlamf : 0 < lamf) (hlam : 0 < lam) (Bhat : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (Z f : ℝ × ℝ → ℝ) (q : ℝ × ℝ)
    (htk : k = none → ∃ L, Tendsto (fun d => deriv (fun x => Tcut ϱ d lam P Z (fun r => P.p r.2 * f r) (x, q.2)) q.1) atTop (𝓝 L))
    (htf : ∃ L, Tendsto (fun d => deriv (fun x => Tcut ϱ d lamf P (fun _ => 0) (fun r => P.p r.2 * f r) (x, q.2)) q.1) atTop (𝓝 L)) :
    R0Op ϱ (scaleKind σ k) (scaleProfile P σ) (lamf / σ) (lam / σ) (Bhat / σ) (scaleY_Φ σ Φ)
      (scaleY_Z σ Z) (scaleY σ f) (q.1, σ * q.2) =
      σ⁻¹ * R0Op ϱ k P lamf lam Bhat Φ Z f q := by
  unfold R0Op
  rw [mMultOp_scaleY ϱ hσ k P lam Bhat Φ Z q]
  have hf_at : scaleY σ f (q.1, σ * q.2) = f q := by
    dsimp only [scaleY]; rw [mul_div_cancel_left₀ _ hσ.ne']
  have hpf : (fun p : ℝ × ℝ => (scaleProfile P σ).p p.2 * scaleY σ f p) =
      fun p => σ⁻¹ * scaleY σ (fun r => P.p r.2 * f r) p :=
    funext fun p => by rw [scaleProfile_p P hσ]; dsimp only [scaleY]; ring
  have hZ0 : scaleY_Z σ (fun _ => (0 : ℝ)) = fun _ => (0 : ℝ) := funext fun _ => by simp [scaleY_Z]
  have htk_sc : scaleKind σ k = none → ∃ L', Tendsto (fun d => deriv (fun x =>
      Tcut ϱ d (lam / σ) (scaleProfile P σ) (scaleY_Z σ Z) (scaleY σ (fun r => P.p r.2 * f r)) (x, σ * q.2)) q.1) atTop (𝓝 L') := by
    intro hkn
    have hk0 : k = none := by cases k with | none => rfl | some d => simp [scaleKind] at hkn
    exact dxT_tendsto_of_scaleY ϱ hσ hlam P Z (fun r => P.p r.2 * f r) q (htk hk0)
  have htf_sc : (none : Option ℝ) = none → ∃ L', Tendsto (fun d => deriv (fun x =>
      Tcut ϱ d (lamf / σ) (scaleProfile P σ) (fun _ => 0) (scaleY σ (fun r => P.p r.2 * f r)) (x, σ * q.2)) q.1) atTop (𝓝 L') := fun _ => by
    simpa [hZ0] using dxT_tendsto_of_scaleY ϱ hσ hlamf P (fun _ => 0) (fun r => P.p r.2 * f r) q htf
  rw [hf_at, hpf,
    dxT_const_mul ϱ (scaleKind σ k) (lam / σ) (scaleProfile P σ) (scaleY_Z σ Z) _ _ (q.1, σ * q.2) htk_sc,
    dxT_const_mul ϱ none (lamf / σ) (scaleProfile P σ) (fun _ => 0) _ _ (q.1, σ * q.2) htf_sc]
  have h1 := dxT_scaleY ϱ hσ k hlam P Z (fun r => P.p r.2 * f r) q htk
  have h2 := dxT_scaleY ϱ hσ none hlamf P (fun _ => 0) (fun r => P.p r.2 * f r) q (fun _ => htf)
  dsimp only [scaleKind] at h2
  rw [hZ0] at h2
  calc σ⁻¹ * mMultOp ϱ k P lam Bhat Φ Z q * f q +
        (lam / σ * (σ⁻¹ * dxT ϱ (scaleKind σ k) (lam / σ) (scaleProfile P σ) (scaleY_Z σ Z)
            (scaleY σ (fun r => P.p r.2 * f r)) (q.1, σ * q.2)) -
          lamf / σ * (σ⁻¹ * dxT ϱ none (lamf / σ) (scaleProfile P σ) (fun _ => 0)
            (scaleY σ (fun r => P.p r.2 * f r)) (q.1, σ * q.2)))
      = σ⁻¹ * (mMultOp ϱ k P lam Bhat Φ Z q * f q +
          ((lam / σ) * dxT ϱ (scaleKind σ k) (lam / σ) (scaleProfile P σ) (scaleY_Z σ Z)
              (scaleY σ (fun r => P.p r.2 * f r)) (q.1, σ * q.2) -
            (lamf / σ) * dxT ϱ none (lamf / σ) (scaleProfile P σ) (fun _ => 0)
              (scaleY σ (fun r => P.p r.2 * f r)) (q.1, σ * q.2))) := by ring
    _ = σ⁻¹ * (mMultOp ϱ k P lam Bhat Φ Z q * f q +
          (lam * dxT ϱ k lam P Z (fun r => P.p r.2 * f r) q -
            lamf * dxT ϱ none lamf P (fun _ => 0) (fun r => P.p r.2 * f r) q)) := by rw [h1, h2]

/-! ### Part 3: Norm, periodicity, and projection rescaling under `y' = σ * y` -/

lemma perX_scaleY {N σ : ℝ} {f : ℝ × ℝ → ℝ} (hf : PerX N f) : PerX N (scaleY σ f) :=
  fun q => hf (q.1, q.2 / σ)

lemma perX_scaleY_Z {N σ : ℝ} {Z : ℝ × ℝ → ℝ} (hZ : PerX N Z) : PerX N (scaleY_Z σ Z) :=
  fun q => by dsimp only [scaleY_Z]; rw [hZ (q.1, q.2 / σ)]

lemma perX_scaleY_Φ {N σ : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} (hΦ : PerX N Φ) : PerX N (scaleY_Φ σ Φ) :=
  fun q => by dsimp only [scaleY_Φ]; rw [hΦ (q.1, q.2 / σ)]

lemma cylProj_scaleY (N : ℕ) (S : Set ℕ) {σ : ℝ} (hσ : 0 < σ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    cylProj N S (scaleY σ f) (q.1, σ * q.2) = cylProj N S f q := by
  unfold cylProj cylMode0 cylModeC cylModeS scaleY
  simp only [mul_div_cancel_left₀ _ hσ.ne']

lemma cmLe_scaleY {P : Profile} (hP : P.IsStrip) {σ : ℝ} (hσ : 0 < σ) {m : ℕ}
    {f : ℝ × ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : CmLe P m f C) :
    CmLe (scaleProfile P σ) m (scaleY σ f) ((max 1 σ⁻¹) ^ m * C) := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (σ⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL_norm : ‖L‖ ≤ max 1 σ⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (le_trans zero_le_one (le_max_left _ _)) fun p => ?_
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · change ‖p.1‖ ≤ max 1 σ⁻¹ * ‖p‖
      calc ‖p.1‖ ≤ 1 * ‖p‖ := by rw [one_mul]; exact norm_fst_le p
        _ ≤ max 1 σ⁻¹ * ‖p‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg p)
    · change ‖σ⁻¹ * p.2‖ ≤ max 1 σ⁻¹ * ‖p‖
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hσ)]
      exact mul_le_mul (le_max_right _ _) (norm_snd_le p) (abs_nonneg _) (le_trans zero_le_one (le_max_left _ _))
  have hEq : scaleY σ f = f ∘ L := funext fun q => by
    dsimp only [Function.comp, scaleY, L]; simp [div_eq_inv_mul]
  have hpre : L ⁻¹' ((univ : Set ℝ) ×ˢ P.E) = (univ : Set ℝ) ×ˢ (scaleProfile P σ).E := by
    ext q; simp only [mem_preimage, mem_prod, mem_univ, true_and]
    change (σ⁻¹ * q.2) ∈ P.E ↔ q.2 ∈ (scaleProfile P σ).E
    rw [mem_scaleProfile_E_iff P hσ, div_eq_inv_mul]
  have hmaps : MapsTo L ((univ : Set ℝ) ×ˢ (scaleProfile P σ).E) ((univ : Set ℝ) ×ˢ P.E) := fun q hq => by
    rw [← hpre] at hq; exact hq
  have hUσ : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ (scaleProfile P σ).E) :=
    uniqueDiffOn_univ_prod_E (scaleProfile_isStrip hP hσ)
  have hUP : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := uniqueDiffOn_univ_prod_E hP
  refine ⟨?_, fun i hi q hq => ?_⟩
  · rw [hEq]
    exact hf.1.comp L.contDiff.contDiffOn hmaps
  · rw [hEq]
    have hcomp := L.iteratedFDerivWithin_comp_right hf.1 hUP (hpre.symm ▸ hUσ) (hmaps hq) (i := i) (by exact_mod_cast hi)
    rw [hpre] at hcomp
    rw [hcomp]
    calc ‖(iteratedFDerivWithin ℝ i f ((univ : Set ℝ) ×ˢ P.E) (L q)).compContinuousLinearMap fun _ => L‖
        ≤ ‖iteratedFDerivWithin ℝ i f ((univ : Set ℝ) ×ˢ P.E) (L q)‖ * ∏ _ : Fin i, ‖L‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖iteratedFDerivWithin ℝ i f ((univ : Set ℝ) ×ˢ P.E) (L q)‖ * ‖L‖ ^ i := by simp
      _ ≤ C * (max 1 σ⁻¹) ^ i := mul_le_mul (hf.2 i hi (L q) (hmaps hq))
            (pow_le_pow_left₀ (norm_nonneg _) hL_norm i) (by positivity) hC
      _ ≤ C * (max 1 σ⁻¹) ^ m := mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (le_max_left _ _) hi) hC
      _ = (max 1 σ⁻¹) ^ m * C := mul_comm _ _

lemma cmLe_of_scaleY {P : Profile} (hP : P.IsStrip) {σ : ℝ} (hσ : 0 < σ) {m : ℕ}
    {g : ℝ × ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hg : CmLe (scaleProfile P σ) m g C) :
    CmLe P m (fun q => g (q.1, σ * q.2)) ((max 1 σ) ^ m * C) := by
  have h1 := cmLe_scaleY (scaleProfile_isStrip hP hσ) (inv_pos.2 hσ) hC hg
  have hPback : scaleProfile (scaleProfile P σ) σ⁻¹ = P := by
    cases P with | mk b φ lo hi =>
    unfold scaleProfile; congr 1
    · funext y; simp [div_inv_eq_mul, mul_div_cancel_right₀ _ hσ.ne']
    · funext y; simp only [div_inv_eq_mul, mul_div_cancel_right₀ _ hσ.ne', Real.sqrt_inv, inv_inv]
      rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 hσ).ne', one_mul]
    · field_simp [hσ.ne']
    · field_simp [hσ.ne']
  rw [hPback, inv_inv] at h1
  exact cmLe_congr (fun q _ => by dsimp only [scaleY]; rw [div_inv_eq_mul, mul_comm]) h1

lemma fieldCmLe_scaleY_Φ {σ : ℝ} (hσ : 0 < σ) {m : ℕ} {Φ : ℝ × ℝ → ℝ × ℝ} {bΦ : ℝ}
    (hbΦ : 0 ≤ bΦ) (hΦ : FieldCmLe m Φ bΦ) :
    FieldCmLe m (scaleY_Φ σ Φ) ((max 1 σ⁻¹) ^ m * bΦ) := by
  let D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (σ⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hD_norm : ‖D‖ ≤ max 1 σ⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (le_trans zero_le_one (le_max_left _ _)) fun p => ?_
    rw [Prod.norm_def]; refine max_le ?_ ?_
    · change ‖p.1‖ ≤ max 1 σ⁻¹ * ‖p‖
      calc ‖p.1‖ ≤ 1 * ‖p‖ := by rw [one_mul]; exact norm_fst_le p
        _ ≤ max 1 σ⁻¹ * ‖p‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg p)
    · change ‖σ⁻¹ * p.2‖ ≤ max 1 σ⁻¹ * ‖p‖
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hσ)]
      exact mul_le_mul (le_max_right _ _) (norm_snd_le p) (abs_nonneg _) (le_trans zero_le_one (le_max_left _ _))
  have hEq : scaleY_Φ σ Φ = Φ ∘ ⇑D := funext fun q => by
    dsimp only [Function.comp, scaleY_Φ, D]; simp [div_eq_inv_mul]
  refine ⟨by rw [hEq]; exact hΦ.1.comp D.contDiff, fun i hi q => ?_⟩
  rw [hEq, D.iteratedFDeriv_comp_right hΦ.1 q (by exact_mod_cast hi)]
  calc ‖(iteratedFDeriv ℝ i Φ (D q)).compContinuousLinearMap fun _ => D‖
      ≤ ‖iteratedFDeriv ℝ i Φ (D q)‖ * ∏ _ : Fin i, ‖D‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ i Φ (D q)‖ * ‖D‖ ^ i := by simp
    _ ≤ bΦ * (max 1 σ⁻¹) ^ i :=
        mul_le_mul (hΦ.2 i hi (D q)) (pow_le_pow_left₀ (norm_nonneg _) hD_norm i) (by positivity) hbΦ
    _ ≤ bΦ * (max 1 σ⁻¹) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) hi) hbΦ
    _ = (max 1 σ⁻¹) ^ m * bΦ := mul_comm _ _

lemma integral_cylMeasure_scaleY {N σ : ℝ} (hσ : 0 < σ) (P : Profile) (g : ℝ × ℝ → ℝ) :
    ∫ p, scaleY σ g p ∂(cylMeasure N (scaleProfile P σ)) =
      σ * ∫ p, g p ∂(cylMeasure N P) := by
  unfold cylMeasure
  let e : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.refl ℝ).prodCongr (Homeomorph.mulLeft₀ σ hσ.ne')
  have hmp : MeasurePreserving e
      ((volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict P.E))
      ((volume.restrict (Ioc 0 (2 * π * N))).prod (ENNReal.ofReal σ⁻¹ • volume.restrict (scaleProfile P σ).E)) := by
    refine (MeasurePreserving.id _).prod ?_
    have hsm : MeasurePreserving (fun y : ℝ => σ * y) volume (ENNReal.ofReal σ⁻¹ • volume) :=
      ⟨measurable_const_mul σ, by rw [Real.map_volume_mul_left hσ.ne', abs_of_pos (inv_pos.2 hσ)]⟩
    have hpre : (fun y : ℝ => σ * y) ⁻¹' (scaleProfile P σ).E = P.E := by
      ext y; simp only [mem_preimage, mem_scaleProfile_E_iff P hσ, mul_div_cancel_left₀ _ hσ.ne']
    have h1 := hsm.restrict_preimage_emb (Homeomorph.mulLeft₀ σ hσ.ne').measurableEmbedding (scaleProfile P σ).E
    rwa [hpre, Measure.restrict_smul] at h1
  have hcomp_prod := hmp.integral_comp e.measurableEmbedding (scaleY σ g)
  rw [Measure.prod_smul_right, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.2 hσ).le, smul_eq_mul] at hcomp_prod
  have hsimp : (fun p : ℝ × ℝ => scaleY σ g (e p)) = g := funext fun p => by
    dsimp only [scaleY, e]; simp [mul_div_cancel_left₀ _ hσ.ne']
  rw [hsimp] at hcomp_prod
  have hmul : σ * (σ⁻¹ * ∫ p, scaleY σ g p ∂((volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict (scaleProfile P σ).E))) =
      ∫ p, scaleY σ g p ∂((volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict (scaleProfile P σ).E)) := by
    field_simp [hσ.ne']
  rw [← hmul, ← hcomp_prod]

lemma integrable_cylMeasure_scaleY_iff {N σ : ℝ} (hσ : 0 < σ) (P : Profile) (g : ℝ × ℝ → ℝ) :
    Integrable (scaleY σ g) (cylMeasure N (scaleProfile P σ)) ↔ Integrable g (cylMeasure N P) := by
  let e : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.refl ℝ).prodCongr (Homeomorph.mulLeft₀ σ hσ.ne')
  have hmp : MeasurePreserving e
      (cylMeasure N P)
      (ENNReal.ofReal σ⁻¹ • cylMeasure N (scaleProfile P σ)) := by
    unfold cylMeasure
    rw [← Measure.prod_smul_right]
    refine (MeasurePreserving.id _).prod ?_
    have hsm : MeasurePreserving (fun y : ℝ => σ * y) volume (ENNReal.ofReal σ⁻¹ • volume) :=
      ⟨measurable_const_mul σ, by rw [Real.map_volume_mul_left hσ.ne', abs_of_pos (inv_pos.2 hσ)]⟩
    have hpre : (fun y : ℝ => σ * y) ⁻¹' (scaleProfile P σ).E = P.E := by
      ext y; simp only [mem_preimage, mem_scaleProfile_E_iff P hσ, mul_div_cancel_left₀ _ hσ.ne']
    have h1 := hsm.restrict_preimage_emb (Homeomorph.mulLeft₀ σ hσ.ne').measurableEmbedding (scaleProfile P σ).E
    rwa [hpre, Measure.restrict_smul] at h1
  have h1 := hmp.integrable_comp_emb e.measurableEmbedding (g := scaleY σ g)
  have hsimp : (scaleY σ g ∘ e) = g := funext fun p => by
    dsimp only [Function.comp, scaleY, e]; simp [mul_div_cancel_left₀ _ hσ.ne']
  rw [hsimp, integrable_smul_measure (ENNReal.ofReal_pos.2 (inv_pos.2 hσ)).ne' ENNReal.ofReal_ne_top] at h1
  exact h1.symm

lemma dxy_const_mul (i j : ℕ) (c : ℝ) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (q : ℝ × ℝ) :
    dxy i j (fun r => c * ψ r) q = c * dxy i j ψ q := by
  unfold dxy
  have hsm : (fun r => c * ψ r) = c • ψ := rfl
  rw [hsm, iteratedFDeriv_const_smul_apply (hψ.of_le (by simp)).contDiffAt]
  rfl

lemma dxy_scaleY (i j : ℕ) {σ : ℝ} (_hσ : 0 < σ) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (q : ℝ × ℝ) :
    dxy i j (scaleY σ ψ) q = (σ⁻¹) ^ j * dxy i j ψ (q.1, q.2 / σ) := by
  let D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (σ⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hEq : scaleY σ ψ = ψ ∘ ⇑D := funext fun p => by
    dsimp only [Function.comp, scaleY, D]; simp [div_eq_inv_mul]
  unfold dxy
  rw [hEq, D.iteratedFDeriv_comp_right (hψ.of_le (by simp)) q le_rfl]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hDq : D q = (q.1, q.2 / σ) := by ext <;> simp [D, div_eq_inv_mul]
  rw [hDq]
  let v : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then ((1 : ℝ), 0) else (0, 1)
  let s : Fin (i + j) → ℝ := fun l => if (l : ℕ) < i then 1 else σ⁻¹
  have hDv : (fun l : Fin (i + j) => D (v l)) = fun l => s l • v l := funext fun l => by
    dsimp only [v, s]
    split_ifs
    · ext <;> simp [D]
    · ext <;> simp [D]
  change (iteratedFDeriv ℝ (i + j) ψ (q.1, q.2 / σ)) (fun l => D (v l)) =
      (σ⁻¹) ^ j * (iteratedFDeriv ℝ (i + j) ψ (q.1, q.2 / σ)) v
  rw [hDv, (iteratedFDeriv ℝ (i + j) ψ (q.1, q.2 / σ)).map_smul_univ s v, smul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter fun l : Fin (i + j) => ¬ ((l : ℕ) < i)).card = j := by
    let emb : Fin j ↪ Fin (i + j) :=
      ⟨fun k => ⟨i + k.1, by omega⟩, fun a b h => Fin.ext (by
        have hv : i + a.1 = i + b.1 := congrArg Fin.val h
        omega)⟩
    have hemb : ∀ k : Fin j, (emb k : ℕ) = i + k.1 := fun _ => rfl
    have hbij : (Finset.univ.filter fun l : Fin (i + j) => ¬ ((l : ℕ) < i)) = Finset.univ.map emb := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hge
        have hlt : l.1 - i < j := by omega
        exact ⟨⟨l.1 - i, hlt⟩, Fin.ext (by rw [hemb]; dsimp only; omega)⟩
      · rintro ⟨k, rfl⟩; rw [hemb]; omega
    rw [hbij, Finset.card_map, Finset.card_fin]
  calc ∏ l : Fin (i + j), s l
      = ∏ l : Fin (i + j), (if (l : ℕ) < i then (1 : ℝ) else σ⁻¹) := rfl
    _ = ∏ l ∈ Finset.univ.filter (fun l : Fin (i + j) => ¬ ((l : ℕ) < i)), σ⁻¹ := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun l : Fin (i + j) => (l : ℕ) < i)]
        have h1 : ∏ l ∈ Finset.univ.filter (fun l : Fin (i + j) => (l : ℕ) < i),
            (if (l : ℕ) < i then (1 : ℝ) else σ⁻¹) = 1 :=
          Finset.prod_eq_one fun l hl => by rw [ite_eq_left (Finset.mem_filter.1 hl).2]
        have h2 : ∏ l ∈ Finset.univ.filter (fun l : Fin (i + j) => ¬ ((l : ℕ) < i)),
            (if (l : ℕ) < i then (1 : ℝ) else σ⁻¹) =
            ∏ l ∈ Finset.univ.filter (fun l : Fin (i + j) => ¬ ((l : ℕ) < i)), σ⁻¹ :=
          Finset.prod_congr rfl fun l hl => by rw [ite_eq_right (Finset.mem_filter.1 hl).2]
        rw [h1, one_mul, h2]
    _ = (σ⁻¹) ^ j := by rw [Finset.prod_const, hcard]

lemma isTest_scaleY_iff {N σ : ℝ} (hσ : 0 < σ) (P : Profile) (ψ : ℝ × ℝ → ℝ) :
    IsTest N (scaleProfile P σ) (scaleY σ ψ) ↔ IsTest N P ψ := by
  have hcont_iff : ContDiff ℝ ∞ (scaleY σ ψ) ↔ ContDiff ℝ ∞ ψ := by
    constructor
    · intro h
      have hback : ψ = fun q => scaleY σ ψ (q.1, σ * q.2) := funext fun q => by
        dsimp only [scaleY]; rw [mul_div_cancel_left₀ _ hσ.ne']
      rw [hback]; exact h.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
    · intro h
      exact h.comp (contDiff_fst.prodMk (contDiff_snd.div_const σ))
  have hper_iff : PerX N (scaleY σ ψ) ↔ PerX N ψ :=
    ⟨fun h q => by have := h (q.1, σ * q.2); dsimp only [scaleY] at this; rwa [mul_div_cancel_left₀ _ hσ.ne'] at this,
     fun h => perX_scaleY h⟩
  constructor
  · rintro ⟨hc, hp, δ, hδ, hsupp⟩
    refine ⟨hcont_iff.1 hc, hper_iff.1 hp, δ / σ, div_pos hδ hσ, fun q hq => ?_⟩
    have hq' : |σ * q.2| ≤ (scaleProfile P σ).lo + δ ∨ (scaleProfile P σ).hi - δ ≤ |σ * q.2| := by
      dsimp only [scaleProfile]; rw [abs_mul, abs_of_pos hσ]
      rcases hq with h1 | h2
      · left; have := mul_le_mul_of_nonneg_left h1 hσ.le; rw [mul_add, mul_div_cancel₀ _ hσ.ne'] at this; linarith
      · right; have := mul_le_mul_of_nonneg_left h2 hσ.le; rw [mul_sub, mul_div_cancel₀ _ hσ.ne'] at this; linarith
    have hz := hsupp (q.1, σ * q.2) hq'
    dsimp only [scaleY] at hz; rwa [mul_div_cancel_left₀ _ hσ.ne'] at hz
  · rintro ⟨hc, hp, δ, hδ, hsupp⟩
    refine ⟨hcont_iff.2 hc, hper_iff.2 hp, σ * δ, mul_pos hσ hδ, fun q hq => ?_⟩
    have hq' : |q.2 / σ| ≤ P.lo + δ ∨ P.hi - δ ≤ |q.2 / σ| := by
      dsimp only [scaleProfile] at hq; rw [abs_div, abs_of_pos hσ]
      rcases hq with h1 | h2
      · left; rw [div_le_iff₀ hσ]; linarith
      · right; rw [le_div_iff₀ hσ]; linarith
    exact hsupp (q.1, q.2 / σ) hq'

lemma weakL2_scaleY {N σ : ℝ} (hσ : 0 < σ) (P : Profile) (i j : ℕ) (f : ℝ × ℝ → ℝ) :
    weakL2 N (scaleProfile P σ) i j (scaleY σ f) =
      ENNReal.ofReal (√σ * (σ⁻¹) ^ j) * weakL2 N P i j f := by
  unfold weakL2
  rw [ENNReal.mul_iSup]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ⟨ψ, hψ_t, hψ_l2⟩ => ?_
    let φ : ℝ × ℝ → ℝ := fun q => √σ * ψ (q.1, σ * q.2)
    have hφ_sc : scaleY σ φ = fun q => √σ * ψ q := funext fun q => by
      dsimp only [scaleY, φ]; rw [mul_div_cancel₀ _ hσ.ne']
    have hφ_t : IsTest N P φ := by
      have hsc : IsTest N (scaleProfile P σ) (scaleY σ φ) := by
        rw [hφ_sc]
        refine ⟨contDiff_const.mul hψ_t.1, fun q => by dsimp only; rw [hψ_t.2.1 q], ?_⟩
        obtain ⟨δ, hδ, hs⟩ := hψ_t.2.2
        exact ⟨δ, hδ, fun q hq => by dsimp only; rw [hs q hq, mul_zero]⟩
      exact (isTest_scaleY_iff hσ P φ).1 hsc
    have hφ_l2 : ∫ q, φ q ^ 2 ∂(cylMeasure N P) ≤ 1 := by
      have h1 := integral_cylMeasure_scaleY (N := N) hσ P (fun q => φ q ^ 2)
      have h2 : scaleY σ (fun q => φ q ^ 2) = fun q => σ * ψ q ^ 2 := funext fun q => by
        dsimp only [scaleY, φ]; rw [mul_div_cancel₀ _ hσ.ne', mul_pow, Real.sq_sqrt hσ.le]
      rw [h2, integral_const_mul] at h1
      have h3 : ∫ q, φ q ^ 2 ∂(cylMeasure N P) = ∫ q, ψ q ^ 2 ∂(cylMeasure N (scaleProfile P σ)) :=
        mul_left_cancel₀ hσ.ne' h1.symm
      rw [h3]; exact hψ_l2
    have hint_eq : ∫ q, scaleY σ f q * dxy i j ψ q ∂(cylMeasure N (scaleProfile P σ)) =
        √σ * (σ⁻¹) ^ j * ∫ q, f q * dxy i j φ q ∂(cylMeasure N P) := by
      have hfun : (fun q => scaleY σ f q * dxy i j ψ q) =
          scaleY σ (fun q => (√σ)⁻¹ * (σ⁻¹) ^ j * (f q * dxy i j φ q)) := by
        funext q
        have hψ_eq : ψ = fun p => (√σ)⁻¹ * scaleY σ φ p := funext fun p => by
          rw [hφ_sc]; field_simp [(Real.sqrt_pos.2 hσ).ne']
        have hsc_cd : ContDiff ℝ ∞ (scaleY σ φ) := ((isTest_scaleY_iff hσ P φ).2 hφ_t).1
        rw [hψ_eq, dxy_const_mul i j _ hsc_cd, dxy_scaleY i j hσ hφ_t.1]
        dsimp only [scaleY]; ring
      rw [hfun, integral_cylMeasure_scaleY hσ P, integral_const_mul]
      have hsq : σ * ((√σ)⁻¹ * (σ⁻¹) ^ j) = √σ * (σ⁻¹) ^ j := by
        rw [← mul_assoc]; congr 1
        have h1 : σ * (√σ)⁻¹ = √σ := by
          have h2 : √σ * √σ * (√σ)⁻¹ = √σ := by rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 hσ).ne', mul_one]
          rwa [Real.mul_self_sqrt hσ.le] at h2
        exact h1
      rw [← mul_assoc, hsq]
    rw [hint_eq, abs_mul, abs_of_pos (by positivity : 0 < √σ * (σ⁻¹) ^ j),
      ENNReal.ofReal_mul (by positivity)]
    exact le_iSup_of_le ⟨φ, hφ_t, hφ_l2⟩ le_rfl
  · refine iSup_le fun ⟨φ, hφ_t, hφ_l2⟩ => ?_
    let ψ : ℝ × ℝ → ℝ := fun q => (√σ)⁻¹ * scaleY σ φ q
    have hψ_t : IsTest N (scaleProfile P σ) ψ := by
      have h1 := (isTest_scaleY_iff hσ P φ).2 hφ_t
      refine ⟨contDiff_const.mul h1.1, fun q => by dsimp only [ψ]; rw [h1.2.1 q], ?_⟩
      obtain ⟨δ, hδ, hs⟩ := h1.2.2
      exact ⟨δ, hδ, fun q hq => by dsimp only [ψ]; rw [hs q hq, mul_zero]⟩
    have hψ_l2 : ∫ q, ψ q ^ 2 ∂(cylMeasure N (scaleProfile P σ)) ≤ 1 := by
      have hfun : (fun q => ψ q ^ 2) = fun q => σ⁻¹ * scaleY σ (fun r => φ r ^ 2) q := funext fun q => by
        dsimp only [ψ, scaleY]; rw [mul_pow, inv_pow, Real.sq_sqrt hσ.le]
      rw [hfun, integral_const_mul, integral_cylMeasure_scaleY hσ P, inv_mul_cancel_left₀ hσ.ne']
      exact hφ_l2
    have hint_eq : ∫ q, scaleY σ f q * dxy i j ψ q ∂(cylMeasure N (scaleProfile P σ)) =
        √σ * (σ⁻¹) ^ j * ∫ q, f q * dxy i j φ q ∂(cylMeasure N P) := by
      have hsc_cd : ContDiff ℝ ∞ (scaleY σ φ) := ((isTest_scaleY_iff hσ P φ).2 hφ_t).1
      have hfun : (fun q => scaleY σ f q * dxy i j ψ q) =
          scaleY σ (fun q => (√σ)⁻¹ * (σ⁻¹) ^ j * (f q * dxy i j φ q)) := funext fun q => by
        dsimp only [ψ]; rw [dxy_const_mul i j _ hsc_cd, dxy_scaleY i j hσ hφ_t.1]; dsimp only [scaleY]; ring
      rw [hfun, integral_cylMeasure_scaleY hσ P, integral_const_mul]
      have hsq : σ * ((√σ)⁻¹ * (σ⁻¹) ^ j) = √σ * (σ⁻¹) ^ j := by
        rw [← mul_assoc]; congr 1
        have h1 : σ * (√σ)⁻¹ = √σ := by
          have h2 : √σ * √σ * (√σ)⁻¹ = √σ := by rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 hσ).ne', mul_one]
          rwa [Real.mul_self_sqrt hσ.le] at h2
        exact h1
      rw [← mul_assoc, hsq]
    refine le_iSup_of_le ⟨ψ, hψ_t, hψ_l2⟩ ?_
    rw [hint_eq, abs_mul, abs_of_pos (by positivity : 0 < √σ * (σ⁻¹) ^ j),
      ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg σ) (pow_nonneg (inv_pos.2 hσ).le j))]

lemma hmLeJ_scaleY {N σ : ℝ} (hσ : 0 < σ) (P : Profile) {m J : ℕ} {f : ℝ × ℝ → ℝ} {A : ℝ}
    (_hA : 0 ≤ A) (hf : HmLeJ N P m J f A) :
    HmLeJ N (scaleProfile P σ) m J (scaleY σ f) (√σ * (max 1 σ⁻¹) ^ J * A) := by
  refine ⟨(integrable_cylMeasure_scaleY_iff hσ P f).2 hf.1, ?_⟩
  unfold hmSq
  have hle : ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (min J (m - i) + 1),
      weakL2 N (scaleProfile P σ) i j (scaleY σ f) ^ 2 ≤
        ENNReal.ofReal ((√σ * (max 1 σ⁻¹) ^ J) ^ 2) * weakL2 N P i j f ^ 2 := fun i _ j hj => by
    have hjJ : j ≤ J := le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) (min_le_left _ _)
    rw [weakL2_scaleY hσ P i j f, mul_pow, ← ENNReal.ofReal_pow (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg σ)
    calc (σ⁻¹) ^ j ≤ (max 1 σ⁻¹) ^ j := pow_le_pow_left₀ (inv_pos.2 hσ).le (le_max_right _ _) j
      _ ≤ (max 1 σ⁻¹) ^ J := pow_le_pow_right₀ (le_max_left _ _) hjJ
  calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
          weakL2 N (scaleProfile P σ) i j (scaleY σ f) ^ 2
      ≤ ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
          ENNReal.ofReal ((√σ * (max 1 σ⁻¹) ^ J) ^ 2) * weakL2 N P i j f ^ 2 :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hle i hi j hj
    _ = ENNReal.ofReal ((√σ * (max 1 σ⁻¹) ^ J) ^ 2) * hmSq N P m J f := by
        unfold hmSq; simp_rw [← Finset.mul_sum]
    _ ≤ ENNReal.ofReal ((√σ * (max 1 σ⁻¹) ^ J) ^ 2) * ENNReal.ofReal (A ^ 2) :=
        mul_le_mul' le_rfl hf.2
    _ = ENNReal.ofReal ((√σ * (max 1 σ⁻¹) ^ J * A) ^ 2) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]

lemma hmLeJ_of_scaleY {N σ : ℝ} (hσ : 0 < σ) (P : Profile) {m J : ℕ} {g : ℝ × ℝ → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hg : HmLeJ N (scaleProfile P σ) m J g A) :
    HmLeJ N P m J (fun q => g (q.1, σ * q.2)) ((√σ)⁻¹ * (max 1 σ) ^ J * A) := by
  have h1 := hmLeJ_scaleY (inv_pos.2 hσ) (scaleProfile P σ) hA hg
  have hPback : scaleProfile (scaleProfile P σ) σ⁻¹ = P := by
    cases P with | mk b φ lo hi =>
    unfold scaleProfile; congr 1
    · funext y; simp [div_inv_eq_mul, mul_div_cancel_right₀ _ hσ.ne']
    · funext y; simp only [div_inv_eq_mul, mul_div_cancel_right₀ _ hσ.ne', Real.sqrt_inv, inv_inv]
      rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 hσ).ne', one_mul]
    · field_simp [hσ.ne']
    · field_simp [hσ.ne']
  rw [hPback, Real.sqrt_inv, inv_inv] at h1
  have hfun : scaleY σ⁻¹ g = fun q => g (q.1, σ * q.2) :=
    funext fun q => by dsimp only [scaleY]; rw [div_inv_eq_mul, mul_comm]
  rwa [hfun] at h1

/-! ### Part 4: Arbitrary-`σ` (`σ / 2 ≤ lamf, lam ≤ 2 * σ`) master operator bounds -/

private lemma rem_scale_aux {σ Kz KΦ Krem δ₁ δ₂ lamf lam Bhat bΦ d₀ : ℝ} {k : Option ℝ}
    (hσ : 0 < σ) (hd₀ : 0 < d₀) (hk : KindOK d₀ k)
    (hδ₂ : 0 ≤ δ₂) (hbΦ : 0 ≤ bΦ)
    (h1 : Kz ^ 2 ≤ Krem) (h2 : Kz ≤ Krem) (h3 : σ⁻¹ ≤ Krem) (h4 : KΦ ≤ Krem) :
    0 ≤ optInv k ∧ 0 ≤ optInv (scaleKind σ k) ∧
    (Kz * δ₁) ^ 2 + Kz * δ₂ + optInv (scaleKind σ k) + |lam / σ - lamf / σ| + |Bhat / σ| + KΦ * bΦ ≤
      Krem * (δ₁ ^ 2 + δ₂ + optInv k + |lam - lamf| + |Bhat| + bΦ) := by
  have hd_nn : 0 ≤ optInv k := optInv_nonneg hd₀ hk
  have hdσ_eq : optInv (scaleKind σ k) = σ⁻¹ * optInv k := optInv_scaleKind σ k
  have hdσ_nn : 0 ≤ optInv (scaleKind σ k) := by rw [hdσ_eq]; exact mul_nonneg (inv_pos.2 hσ).le hd_nn
  refine ⟨hd_nn, hdσ_nn, ?_⟩
  rw [hdσ_eq, ← sub_div, abs_div, abs_div, abs_of_pos hσ]
  have hmul1 : (Kz * δ₁) ^ 2 ≤ Krem * δ₁ ^ 2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hmul2 : Kz * δ₂ ≤ Krem * δ₂ := mul_le_mul_of_nonneg_right h2 hδ₂
  have hmul3 : σ⁻¹ * optInv k ≤ Krem * optInv k := mul_le_mul_of_nonneg_right h3 hd_nn
  have hmul4 : |lam - lamf| / σ ≤ Krem * |lam - lamf| := by
    rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
  have hmul5 : |Bhat| / σ ≤ Krem * |Bhat| := by
    rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
  have hmul6 : KΦ * bΦ ≤ Krem * bΦ := mul_le_mul_of_nonneg_right h4 hbΦ
  linarith

private lemma ae_mem_E_cylMeasure (N : ℝ) {P : Profile} (hP : P.IsStrip) :
    ∀ᵐ p : ℝ × ℝ ∂(cylMeasure N P), p.2 ∈ P.E := by
  unfold cylMeasure
  have hE : MeasurableSet P.E := by
    rw [profile_E_eq_union hP]; exact measurableSet_Icc.union measurableSet_Icc
  exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE)

private lemma hmLeJ_congr_E {N : ℝ} {P : Profile} (hP : P.IsStrip) {m J : ℕ} {f g : ℝ × ℝ → ℝ} {A : ℝ}
    (hfg : ∀ p : ℝ × ℝ, p.2 ∈ P.E → f p = g p) (hf : HmLeJ N P m J f A) :
    HmLeJ N P m J g A := by
  have hae : f =ᵐ[cylMeasure N P] g := by
    filter_upwards [ae_mem_E_cylMeasure N hP] with p hp using hfg p hp
  refine ⟨hf.1.congr hae, ?_⟩
  have hwl : ∀ r s, weakL2 N P r s g = weakL2 N P r s f := fun r s => by
    unfold weakL2
    refine iSup_congr fun ψ => ?_
    have hint : ∫ q, g q * dxy r s ψ.1 q ∂(cylMeasure N P) =
        ∫ q, f q * dxy r s ψ.1 q ∂(cylMeasure N P) := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with q hq; rw [hq]
    rw [hint]
  have h2 : hmSq N P m J f ≤ ENNReal.ofReal (A ^ 2) := hf.2
  unfold hmSq at h2 ⊢
  simpa only [hwl] using h2

private lemma hmLeJ_smul_inv {N σ : ℝ} (hσ : 0 < σ) (P : Profile) {m J : ℕ} {g : ℝ × ℝ → ℝ} {B : ℝ}
    (hg : HmLeJ N P m J (fun q => σ⁻¹ * g q) B) :
    HmLeJ N P m J g (σ * B) := by
  refine ⟨by
    have h1 := hg.1.const_mul σ
    exact h1.congr (Eventually.of_forall fun q => by dsimp only; field_simp [hσ.ne']), ?_⟩
  have hwl : ∀ r s, weakL2 N P r s g = ENNReal.ofReal σ * weakL2 N P r s (fun q => σ⁻¹ * g q) := fun r s => by
    unfold weakL2
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun ψ => ?_
    have h1 : ∫ q, (σ⁻¹ * g q) * dxy r s ψ.1 q ∂(cylMeasure N P) =
        σ⁻¹ * ∫ q, g q * dxy r s ψ.1 q ∂(cylMeasure N P) := by
      rw [← integral_const_mul]; congr 1; funext q; ring
    rw [h1, abs_mul, abs_of_pos (inv_pos.2 hσ), ← ENNReal.ofReal_mul hσ.le,
      mul_inv_cancel_left₀ hσ.ne']
  have h2 : hmSq N P m J (fun q => σ⁻¹ * g q) ≤ ENNReal.ofReal (B ^ 2) := hg.2
  unfold hmSq at h2 ⊢
  simp_rw [hwl, mul_pow, ← Finset.mul_sum, ← ENNReal.ofReal_pow hσ.le]
  calc ENNReal.ofReal (σ ^ 2) * ∑ r ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (min J (m - r) + 1),
          weakL2 N P r s (fun q => σ⁻¹ * g q) ^ 2
      ≤ ENNReal.ofReal (σ ^ 2) * ENNReal.ofReal (B ^ 2) := mul_le_mul' le_rfl h2
    _ = ENNReal.ofReal (σ ^ 2 * B ^ 2) := (ENNReal.ofReal_mul (sq_nonneg σ)).symm

private lemma cmLe_zero_fn (P : Profile) (n : ℕ) : CmLe P n (fun _ : ℝ × ℝ => (0 : ℝ)) 0 := by
  refine ⟨contDiff_const.contDiffOn, fun i _ p _ => ?_⟩
  cases i with
  | zero => simp
  | succ k => rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero k)]; simp

private lemma dxT_tendsto_anyLam (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ ε_t : ℝ, 0 < ε_t ∧
      ∀ {N : ℕ} {lam : ℝ} {Z Zs q : ℝ × ℝ → ℝ} {δ : ℝ},
        1 ≤ N → (σ / 2 ≤ lam ∧ lam ≤ 2 * σ) →
        (∀ p : ℝ × ℝ, p.2 ∈ P.E → Z p = Zs p) →
        PerX (N : ℝ) Zs → 0 ≤ δ → δ ≤ ε_t → CmLe P 2 Zs δ →
        PerX (N : ℝ) q → ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E) →
        ∀ a : ℝ × ℝ, a.2 ∈ P.E →
          ∃ L : ℝ, Tendsto (fun d : ℝ => deriv (fun x => Tcut ϱ d lam P Z q (x, a.2)) a.1) atTop (𝓝 L) := by
  obtain ⟨ε₁, hε₁, hTend1⟩ := dxT_tendsto_scale1 ϱ hP
  obtain ⟨C_sc, hC_sc, hSc⟩ := cmLe_scaleX hP 2
  let K_sc : ℝ := C_sc * (max 1 (2 * σ)) ^ 2
  have hK_sc : 0 < K_sc := by dsimp only [K_sc]; positivity
  refine ⟨ε₁ / K_sc, div_pos hε₁ hK_sc, ?_⟩
  intro N lam Z Zs q δ hN ⟨hlam_lo, hlam_hi⟩ hZ_eq hZs_per hδ0 hδε hZs_cm hq_per hq_cd a ha
  have hlam_pos : 0 < lam := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.1 hN)
  let Zsc : ℝ × ℝ → ℝ := fun w => Zs (lam * w.1, w.2)
  let qsc : ℝ × ℝ → ℝ := fun w => q (lam * w.1, w.2)
  have hZsc_per : PerX ((N : ℝ) / lam) Zsc := fun w => by
    dsimp only [Zsc]; have hm : lam * (w.1 + 2 * π * ((N : ℝ) / lam)) = lam * w.1 + 2 * π * (N : ℝ) := by
      field_simp [hlam_pos.ne']
    rw [hm]; exact hZs_per (lam * w.1, w.2)
  have hqsc_per : PerX ((N : ℝ) / lam) qsc := fun w => by
    dsimp only [qsc]; have hm : lam * (w.1 + 2 * π * ((N : ℝ) / lam)) = lam * w.1 + 2 * π * (N : ℝ) := by
      field_simp [hlam_pos.ne']
    rw [hm]; exact hq_per (lam * w.1, w.2)
  have hZsc_cm : CmLe P 2 Zsc (K_sc * δ) := cmLe_mono (hSc hlam_pos hδ0 hZs_cm) (by
    have hpow : (max 1 lam) ^ 2 ≤ (max 1 (2 * σ)) ^ 2 :=
      pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) (max_le_max_left 1 hlam_hi) 2
    dsimp only [K_sc]; gcongr)
  have hqsc_cd : ContDiffOn ℝ (1 : ℕ) qsc (univ ×ˢ P.E) := by
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (lam • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    exact hq_cd.comp L.contDiff.contDiffOn fun w hw => ⟨trivial, hw.2⟩
  have hδs : K_sc * δ ≤ ε₁ := by
    have h1 := mul_le_mul_of_nonneg_left hδε hK_sc.le
    rwa [mul_div_cancel₀ _ hK_sc.ne'] at h1
  have ht1 := (hTend1 (div_pos hN_pos hlam_pos) hZsc_per (mul_nonneg hK_sc.le hδ0) hδs hZsc_cm hqsc_per hqsc_cd).1
    (a.1 / lam, a.2) ha
  refine ⟨lam⁻¹ * dxT ϱ none 1 P Zsc qsc (a.1 / lam, a.2), ?_⟩
  refine (ht1.const_mul lam⁻¹).congr fun d => ?_
  have hsc := dxT_scaleX_cut ϱ d hlam_pos P Zs q a
  have hT_eq : ∀ x, Tcut ϱ d lam P Z q (x, a.2) = Tcut ϱ d lam P Zs q (x, a.2) := fun x => by
    unfold Tcut
    congr 1; funext x'
    refine setIntegral_congr_fun (by
      rw [profile_E_eq_union hP]; exact measurableSet_Icc.union measurableSet_Icc) fun y' hy' => ?_
    rw [hZ_eq (x, a.2) ha, hZ_eq (x', y') hy']
  have hderiv_eq : deriv (fun x => Tcut ϱ d lam P Z q (x, a.2)) a.1 =
      deriv (fun x => Tcut ϱ d lam P Zs q (x, a.2)) a.1 := by
    congr 1; funext x; exact hT_eq x
  rw [hderiv_eq]
  change lam⁻¹ * dxT ϱ (some d) 1 P Zsc qsc (a.1 / lam, a.2) = dxT ϱ (some d) lam P Zs q a
  rw [← hsc, inv_mul_cancel_left₀ hlam_pos.ne']

private lemma perX_harm_add {N : ℕ} {a b : ℝ → ℝ} {Z₁ Z₂ : ℝ × ℝ → ℝ}
    (hZ₁ : ∀ p : ℝ × ℝ, Z₁ p = a p.2 * cos p.1 + b p.2 * sin p.1) (hZ₂ : PerX (N : ℝ) Z₂) :
    PerX (N : ℝ) (fun p => Z₁ p + Z₂ p) := fun p => by
  dsimp only
  have h1 : Z₁ (p.1 + 2 * π * (N : ℝ), p.2) = Z₁ p := by
    rw [hZ₁, hZ₁]
    have hc : cos (p.1 + (N : ℕ) * (2 * π)) = cos p.1 := Real.cos_add_nat_mul_two_pi p.1 N
    have hs : sin (p.1 + (N : ℕ) * (2 * π)) = sin p.1 := Real.sin_add_nat_mul_two_pi p.1 N
    rw [show p.1 + 2 * π * (N : ℝ) = p.1 + (N : ℕ) * (2 * π) by ring, hc, hs]
  rw [h1, hZ₂ p]

/-- Master `cSmOp` and `mMultOp` shift decomposition for ANY positive scale `σ > 0`
and `σ / 2 ≤ lamf, lam ≤ 2 * σ`. -/
theorem cSmOp_and_mMultOp_shift_decomp_anyLam (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {σ : ℝ} (hσ : 0 < σ) (m : ℕ) (hm : 7 ≤ m) (N₀ : ℝ) (hN₀ : 0 < N₀) :
    ∃ C ε d₀ : ℝ, 0 < C ∧ 0 < ε ∧ 4 * (P.hi + 1) ≤ d₀ ∧
      ∀ (N : ℕ) (k : Option ℝ) (lamf lam Bhat : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (Z Z₁ Z₂ : ℝ × ℝ → ℝ)
        (a b : ℝ → ℝ) (δ₁ δ₂ bΦ : ℝ),
        1 ≤ N → N₀ ≤ (N : ℝ) → KindOK d₀ k →
        (σ / 2 ≤ lamf ∧ lamf ≤ 2 * σ) → (σ / 2 ≤ lam ∧ lam ≤ 2 * σ) →
        (∀ p : ℝ × ℝ, p.2 ∈ P.E → Z p = Z₁ p + Z₂ p) →
        (∀ p : ℝ × ℝ, Z₁ p = a p.2 * cos p.1 + b p.2 * sin p.1) →
        CmLe P (m + 2) Z₁ δ₁ → PerX (N : ℝ) Z₂ → CmLe P (m + 2) Z₂ δ₂ →
        PerX (N : ℝ) Φ → FieldCmLe (m + 2) Φ bΦ →
        0 ≤ δ₁ → 0 ≤ δ₂ → 0 ≤ bΦ → δ₁ + δ₂ ≤ ε →
        let dInv : ℝ := match k with | some d => d⁻¹ | none => 0
        let rem : ℝ := δ₁ ^ 2 + δ₂ + dInv + |lam - lamf| + |Bhat| + bΦ
        let Zs : ℝ × ℝ → ℝ := fun q => Z₁ q + Z₂ q
        (∀ p : ℝ × ℝ, p.2 ∈ P.E →
          cSmOp ϱ k P lamf lam Bhat Φ Z p = cSmOp ϱ k P lamf lam Bhat Φ Zs p ∧
          mMultOp ϱ k P lam Bhat Φ Z p = mMultOp ϱ k P lam Bhat Φ Zs p) ∧
        (∃ Ac Bc : ℝ → ℝ,
          let c_harm : ℝ × ℝ → ℝ := fun p => Ac p.2 * cos p.1 + Bc p.2 * sin p.1
          let c_rem : ℝ × ℝ → ℝ := fun p => cSmOp ϱ k P lamf lam Bhat Φ Zs p - c_harm p
          PerX (N : ℝ) (cSmOp ϱ k P lamf lam Bhat Φ Zs) ∧
          PerX (N : ℝ) c_rem ∧
          CmLe P (m + 1) (cSmOp ϱ k P lamf lam Bhat Φ Z) (C * (δ₁ + rem)) ∧
          CmLe P (m + 1) c_harm (C * δ₁) ∧
          CmLe P (m + 1) c_rem (C * rem)) ∧
        (∃ Am Bm : ℝ → ℝ,
          let m_harm : ℝ × ℝ → ℝ := fun p => Am p.2 * cos p.1 + Bm p.2 * sin p.1
          let m_rem : ℝ × ℝ → ℝ := fun p => mMultOp ϱ k P lam Bhat Φ Zs p - m_harm p
          PerX (N : ℝ) (mMultOp ϱ k P lam Bhat Φ Zs) ∧
          PerX (N : ℝ) m_rem ∧
          CmLe P m (mMultOp ϱ k P lam Bhat Φ Z) (C * (δ₁ + rem)) ∧
          CmLe P m m_harm (C * δ₁) ∧
          CmLe P m m_rem (C * rem)) := by
  have hPσ := scaleProfile_isStrip hP hσ
  obtain ⟨C₁, ε₁, d₁, hC₁, hε₁, hd₁, hDec⟩ := cSmOp_and_mMultOp_shift_decomp ϱ hPσ m hm N₀ hN₀
  let Kz : ℝ := σ * (max 1 σ⁻¹) ^ (m + 2)
  let KΦ : ℝ := (max 1 σ⁻¹) ^ (m + 2)
  let Krem : ℝ := max (max (Kz ^ 2) Kz) (max σ⁻¹ KΦ)
  let Kback : ℝ := σ * (max 1 σ) ^ (m + 1)
  have hKz_pos : 0 < Kz := by dsimp only [Kz]; positivity
  have hKΦ_pos : 0 < KΦ := by dsimp only [KΦ]; positivity
  have hKrem_pos : 0 < Krem := lt_of_lt_of_le (inv_pos.2 hσ) ((le_max_left _ _).trans (le_max_right _ _))
  have hKback_pos : 0 < Kback := by dsimp only [Kback]; positivity
  let C_tot : ℝ := Kback * C₁ * (Kz + Krem)
  refine ⟨C_tot, ε₁ / Kz, max (4 * (P.hi + 1)) (d₁ / σ), by positivity, div_pos hε₁ hKz_pos, le_max_left _ _, ?_⟩
  intro N k lamf lam Bhat Φ Z Z₁ Z₂ a b δ₁ δ₂ bΦ hN hN₀_le hk hlamf hlam
    hZ_eq hZ₁ hZ₁_cm hZ₂_per hZ₂_cm hΦ_per hΦ_cm hδ₁ hδ₂ hbΦ hδ_sum
  have hkσ : KindOK d₁ (scaleKind σ k) := scaleKind_ok hσ (by
    cases k with
    | none => trivial
    | some d => exact (le_max_right _ _).trans hk)
  have hlamfσ : 1 / 2 ≤ lamf / σ ∧ lamf / σ ≤ 2 :=
    ⟨by rw [le_div_iff₀ hσ]; linarith [hlamf.1], by rw [div_le_iff₀ hσ]; linarith [hlamf.2]⟩
  have hlamσ : 1 / 2 ≤ lam / σ ∧ lam / σ ≤ 2 :=
    ⟨by rw [le_div_iff₀ hσ]; linarith [hlam.1], by rw [div_le_iff₀ hσ]; linarith [hlam.2]⟩
  have hZ₁_cmσ : CmLe (scaleProfile P σ) (m + 2) (scaleY_Z σ Z₁) (Kz * δ₁) := by
    have h1 := cmLe_const_mul hPσ σ (cmLe_scaleY hP hσ hδ₁ hZ₁_cm)
    refine cmLe_mono h1 (le_of_eq ?_); dsimp only [Kz]; rw [abs_of_pos hσ]; ring
  have hZ₂_cmσ : CmLe (scaleProfile P σ) (m + 2) (scaleY_Z σ Z₂) (Kz * δ₂) := by
    have h1 := cmLe_const_mul hPσ σ (cmLe_scaleY hP hσ hδ₂ hZ₂_cm)
    refine cmLe_mono h1 (le_of_eq ?_); dsimp only [Kz]; rw [abs_of_pos hσ]; ring
  have hΦ_cmσ : FieldCmLe (m + 2) (scaleY_Φ σ Φ) (KΦ * bΦ) := fieldCmLe_scaleY_Φ hσ hbΦ hΦ_cm
  have hsumσ : Kz * δ₁ + Kz * δ₂ ≤ ε₁ := by
    have h1 : Kz * (δ₁ + δ₂) ≤ Kz * (ε₁ / Kz) := mul_le_mul_of_nonneg_left hδ_sum hKz_pos.le
    rw [mul_div_cancel₀ _ hKz_pos.ne'] at h1; linarith
  have haux := rem_scale_aux (Kz := Kz) (KΦ := KΦ) (Krem := Krem) (δ₁ := δ₁) (lamf := lamf) (lam := lam) (Bhat := Bhat)
    hσ (show 0 < max (4 * (P.hi + 1)) (d₁ / σ) by
      exact lt_of_lt_of_le (by linarith [hP.lo_pos, hP.lo_lt_hi]) (le_max_left _ _)) hk hδ₂ hbΦ
    ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨hd_nn, hdσ_nn, hrem_le⟩ := haux
  let rem_orig : ℝ := δ₁ ^ 2 + δ₂ + optInv k + |lam - lamf| + |Bhat| + bΦ
  let rem_sc : ℝ := (Kz * δ₁) ^ 2 + Kz * δ₂ + optInv (scaleKind σ k) + |lam / σ - lamf / σ| + |Bhat / σ| + KΦ * bΦ
  have hrem_le' : rem_sc ≤ Krem * rem_orig := hrem_le
  have hremσ_nn : 0 ≤ rem_sc := by
    dsimp only [rem_sc]
    linarith [sq_nonneg (Kz * δ₁), mul_nonneg hKz_pos.le hδ₂, abs_nonneg (lam / σ - lamf / σ),
      abs_nonneg (Bhat / σ), mul_nonneg hKΦ_pos.le hbΦ]
  have hrem_nn : 0 ≤ rem_orig := by
    dsimp only [rem_orig]
    linarith [sq_nonneg δ₁, abs_nonneg (lam - lamf), abs_nonneg Bhat]
  have hres := hDec N (scaleKind σ k) (lamf / σ) (lam / σ) (Bhat / σ) (scaleY_Φ σ Φ)
    (scaleY_Z σ Z) (scaleY_Z σ Z₁) (scaleY_Z σ Z₂) (fun y => σ * a (y / σ)) (fun y => σ * b (y / σ))
    (Kz * δ₁) (Kz * δ₂) (KΦ * bΦ) hN hN₀_le hkσ hlamfσ hlamσ
    (fun p hp => by
      dsimp only [scaleY_Z]; rw [hZ_eq (p.1, p.2 / σ) ((mem_scaleProfile_E_iff P hσ p.2).1 hp)]; ring)
    (fun p => by dsimp only [scaleY_Z]; rw [hZ₁ (p.1, p.2 / σ)]; ring)
    hZ₁_cmσ (perX_scaleY_Z hZ₂_per) hZ₂_cmσ (perX_scaleY_Φ hΦ_per) hΦ_cmσ
    (by positivity) (by positivity) (by positivity) hsumσ
  obtain ⟨hZeqσ, ⟨Acσ, Bcσ, hc_perσ, hcrem_perσ, hc_cmσ, hch_cmσ, hcr_cmσ⟩,
    ⟨Amσ, Bmσ, hm_perσ, hmrem_perσ, hm_cmσ, hmh_cmσ, hmr_cmσ⟩⟩ := hres
  have hZs_eq : (fun q => scaleY_Z σ Z₁ q + scaleY_Z σ Z₂ q) = scaleY_Z σ (fun q => Z₁ q + Z₂ q) :=
    funext fun q => by dsimp only [scaleY_Z]; ring
  have hc_pull : ∀ p : ℝ × ℝ, cSmOp ϱ k P lamf lam Bhat Φ Z p =
      σ * cSmOp ϱ (scaleKind σ k) (scaleProfile P σ) (lamf / σ) (lam / σ) (Bhat / σ)
        (scaleY_Φ σ Φ) (scaleY_Z σ Z) (p.1, σ * p.2) := fun p => by
    rw [cSmOp_scaleY ϱ hP hσ]; field_simp [hσ.ne']
  have hcs_pull : ∀ p : ℝ × ℝ, cSmOp ϱ k P lamf lam Bhat Φ (fun q => Z₁ q + Z₂ q) p =
      σ * cSmOp ϱ (scaleKind σ k) (scaleProfile P σ) (lamf / σ) (lam / σ) (Bhat / σ)
        (scaleY_Φ σ Φ) (fun q => scaleY_Z σ Z₁ q + scaleY_Z σ Z₂ q) (p.1, σ * p.2) := fun p => by
    rw [hZs_eq, cSmOp_scaleY ϱ hP hσ]; field_simp [hσ.ne']
  have hm_pull : ∀ p : ℝ × ℝ, mMultOp ϱ k P lam Bhat Φ Z p =
      σ * mMultOp ϱ (scaleKind σ k) (scaleProfile P σ) (lam / σ) (Bhat / σ)
        (scaleY_Φ σ Φ) (scaleY_Z σ Z) (p.1, σ * p.2) := fun p => by
    rw [mMultOp_scaleY ϱ hσ]; field_simp [hσ.ne']
  have hms_pull : ∀ p : ℝ × ℝ, mMultOp ϱ k P lam Bhat Φ (fun q => Z₁ q + Z₂ q) p =
      σ * mMultOp ϱ (scaleKind σ k) (scaleProfile P σ) (lam / σ) (Bhat / σ)
        (scaleY_Φ σ Φ) (fun q => scaleY_Z σ Z₁ q + scaleY_Z σ Z₂ q) (p.1, σ * p.2) := fun p => by
    rw [hZs_eq, mMultOp_scaleY ϱ hσ]; field_simp [hσ.ne']
  have hback_le_m : σ * (max 1 σ) ^ m ≤ Kback := by
    dsimp only [Kback]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) (Nat.le_succ m)) hσ.le
  have hstep_tot : Kz * δ₁ + rem_sc ≤ (Kz + Krem) * (δ₁ + rem_orig) := by nlinarith
  have hC1_tot_nn : 0 ≤ C₁ * (Kz * δ₁ + rem_sc) :=
    mul_nonneg hC₁.le (add_nonneg (mul_nonneg hKz_pos.le hδ₁) hremσ_nn)
  have hC1_rem_nn : 0 ≤ C₁ * rem_sc := mul_nonneg hC₁.le hremσ_nn
  change _ ∧ (∃ Ac Bc : ℝ → ℝ, _ ∧ _ ∧ CmLe P (m + 1) _ (C_tot * (δ₁ + rem_orig)) ∧
      CmLe P (m + 1) _ (C_tot * δ₁) ∧ CmLe P (m + 1) _ (C_tot * rem_orig)) ∧
    (∃ Am Bm : ℝ → ℝ, _ ∧ _ ∧ CmLe P m _ (C_tot * (δ₁ + rem_orig)) ∧
      CmLe P m _ (C_tot * δ₁) ∧ CmLe P m _ (C_tot * rem_orig))
  refine ⟨fun p hp => ?_, ?_, ?_⟩
  · have hpσ : σ * p.2 ∈ (scaleProfile P σ).E :=
      (mem_scaleProfile_E_iff P hσ _).2 (by rwa [mul_div_cancel_left₀ _ hσ.ne'])
    have h := hZeqσ (p.1, σ * p.2) hpσ
    exact ⟨by rw [hc_pull p, hcs_pull p, h.1], by rw [hm_pull p, hms_pull p, h.2]⟩
  · refine ⟨fun y => σ * Acσ (σ * y), fun y => σ * Bcσ (σ * y), ?_, ?_, ?_, ?_, ?_⟩
    · intro p; rw [hcs_pull, hcs_pull]; exact congrArg (σ * ·) (hc_perσ (p.1, σ * p.2))
    · intro p
      have h1 := hcrem_perσ (p.1, σ * p.2)
      dsimp only at h1 ⊢
      rw [hcs_pull, hcs_pull]
      linarith [congrArg (σ * ·) h1]
    · have h1 := cmLe_const_mul hP σ (cmLe_of_scaleY hP hσ hC1_tot_nn hc_cmσ)
      refine cmLe_mono (cmLe_congr (fun p _ => hc_pull p) h1) ?_
      rw [abs_of_pos hσ]
      calc σ * ((max 1 σ) ^ (m + 1) * (C₁ * (Kz * δ₁ + rem_sc)))
          = Kback * C₁ * (Kz * δ₁ + rem_sc) := by dsimp only [Kback]; ring
        _ ≤ Kback * C₁ * ((Kz + Krem) * (δ₁ + rem_orig)) :=
            mul_le_mul_of_nonneg_left hstep_tot (mul_pos hKback_pos hC₁).le
        _ = C_tot * (δ₁ + rem_orig) := by dsimp only [C_tot]; ring
    · have h1 := cmLe_const_mul hP σ (cmLe_of_scaleY hP hσ (by positivity) hch_cmσ)
      refine cmLe_mono (cmLe_congr (fun p _ => by dsimp only; ring) h1) ?_
      rw [abs_of_pos hσ]
      calc σ * ((max 1 σ) ^ (m + 1) * (C₁ * (Kz * δ₁)))
          = Kback * C₁ * (Kz * δ₁) := by dsimp only [Kback]; ring
        _ ≤ Kback * C₁ * ((Kz + Krem) * δ₁) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (mul_pos hKback_pos hC₁).le
        _ = C_tot * δ₁ := by dsimp only [C_tot]; ring
    · have h1 := cmLe_const_mul hP σ (cmLe_of_scaleY hP hσ hC1_rem_nn hcr_cmσ)
      refine cmLe_mono (cmLe_congr (fun p _ => by dsimp only; rw [hcs_pull p]; ring) h1) ?_
      rw [abs_of_pos hσ]
      calc σ * ((max 1 σ) ^ (m + 1) * (C₁ * rem_sc))
          = Kback * C₁ * rem_sc := by dsimp only [Kback]; ring
        _ ≤ Kback * C₁ * ((Kz + Krem) * rem_orig) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (mul_pos hKback_pos hC₁).le
        _ = C_tot * rem_orig := by dsimp only [C_tot]; ring
  · refine ⟨fun y => σ * Amσ (σ * y), fun y => σ * Bmσ (σ * y), ?_, ?_, ?_, ?_, ?_⟩
    · intro p; rw [hms_pull, hms_pull]; exact congrArg (σ * ·) (hm_perσ (p.1, σ * p.2))
    · intro p
      have h1 := hmrem_perσ (p.1, σ * p.2)
      dsimp only at h1 ⊢
      rw [hms_pull, hms_pull]
      linarith [congrArg (σ * ·) h1]
    · have h1 := cmLe_const_mul hP σ (cmLe_of_scaleY hP hσ hC1_tot_nn hm_cmσ)
      refine cmLe_mono (cmLe_congr (fun p _ => hm_pull p) h1) ?_
      rw [abs_of_pos hσ]
      calc σ * ((max 1 σ) ^ m * (C₁ * (Kz * δ₁ + rem_sc)))
          = (σ * (max 1 σ) ^ m) * (C₁ * (Kz * δ₁ + rem_sc)) := by ring
        _ ≤ Kback * (C₁ * ((Kz + Krem) * (δ₁ + rem_orig))) :=
            mul_le_mul hback_le_m (mul_le_mul_of_nonneg_left hstep_tot hC₁.le) hC1_tot_nn hKback_pos.le
        _ = C_tot * (δ₁ + rem_orig) := by dsimp only [C_tot]; ring
    · have h1 := cmLe_const_mul hP σ (cmLe_of_scaleY hP hσ (by positivity) hmh_cmσ)
      refine cmLe_mono (cmLe_congr (fun p _ => by dsimp only; ring) h1) ?_
      rw [abs_of_pos hσ]
      calc σ * ((max 1 σ) ^ m * (C₁ * (Kz * δ₁)))
          = (σ * (max 1 σ) ^ m) * (C₁ * (Kz * δ₁)) := by ring
        _ ≤ Kback * (C₁ * ((Kz + Krem) * δ₁)) :=
            mul_le_mul hback_le_m (mul_le_mul_of_nonneg_left (by nlinarith) hC₁.le) (by positivity) hKback_pos.le
        _ = C_tot * δ₁ := by dsimp only [C_tot]; ring
    · have h1 := cmLe_const_mul hP σ (cmLe_of_scaleY hP hσ hC1_rem_nn hmr_cmσ)
      refine cmLe_mono (cmLe_congr (fun p _ => by dsimp only; rw [hms_pull p]; ring) h1) ?_
      rw [abs_of_pos hσ]
      calc σ * ((max 1 σ) ^ m * (C₁ * rem_sc))
          = (σ * (max 1 σ) ^ m) * (C₁ * rem_sc) := by ring
        _ ≤ Kback * (C₁ * (Krem * rem_orig)) :=
            mul_le_mul hback_le_m (mul_le_mul_of_nonneg_left hrem_le' hC₁.le) hC1_rem_nn hKback_pos.le
        _ ≤ Kback * (C₁ * ((Kz + Krem) * rem_orig)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by linarith) hrem_nn) hC₁.le) hKback_pos.le
        _ = C_tot * rem_orig := by dsimp only [C_tot]; ring

/-- Master band-`𝒯` `L²` shift bound for `cSmOp * dxFn v` for ANY `σ > 0` and `lamf, lam ∈ [σ/2, 2σ]`. -/
theorem cSmOp_dx_projT_L2_bound_anyLam (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {σ : ℝ} (hσ : 0 < σ) (m : ℕ) (hm : 7 ≤ m) (N₀ : ℝ) (hN₀ : 0 < N₀) :
    ∃ C ε d₀ : ℝ, 0 < C ∧ 0 < ε ∧ max (4 * (P.hi + 1)) 12 ≤ d₀ ∧
      ∀ {N : ℕ} {k : Option ℝ} {lamf lam Bhat μ : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ}
        {Z Z₁ Z₂ : ℝ × ℝ → ℝ} {a b : ℝ → ℝ} {δ₁ δ₂ bΦ : ℝ} {T : Finset ℕ} {cs ss : ℕ → ℝ → ℝ},
        1 ≤ N → N₀ ≤ (N : ℝ) → KindOK d₀ k →
        (σ / 2 ≤ lamf ∧ lamf ≤ 2 * σ) → (σ / 2 ≤ lam ∧ lam ≤ 2 * σ) →
        0 < μ → μ < 1 / 4 →
        (∀ n ∈ T, Terminal.inBandT μ ((n : ℝ) / (N : ℝ))) →
        (∀ p : ℝ × ℝ, p.2 ∈ P.E → Z p = Z₁ p + Z₂ p) →
        (∀ p : ℝ × ℝ, Z₁ p = a p.2 * cos p.1 + b p.2 * sin p.1) →
        CmLe P (m + 2) Z₁ δ₁ → PerX (N : ℝ) Z₂ → CmLe P (m + 2) Z₂ δ₂ →
        PerX (N : ℝ) Φ → FieldCmLe (m + 2) Φ bΦ →
        0 ≤ δ₁ → 0 ≤ δ₂ → 0 ≤ bΦ → δ₁ + δ₂ ≤ ε →
        (∀ n ∈ T, ContDiffOn ℝ (1 : ℕ) (cs n) P.E ∧ ContDiffOn ℝ (1 : ℕ) (ss n) P.E) →
        let dInv : ℝ := match k with | some d => d⁻¹ | none => 0
        let rem : ℝ := δ₁ ^ 2 + δ₂ + dInv + |lam - lamf| + |Bhat| + bΦ
        let v : ℝ × ℝ → ℝ := fun p =>
          ∑ n ∈ T, (cs n p.2 * cos ((n : ℝ) * p.1 / (N : ℝ)) + ss n p.2 * sin ((n : ℝ) * p.1 / (N : ℝ)))
        Integrable (fun p => (cylProj N (T : Set ℕ) (fun q => cSmOp ϱ k P lamf lam Bhat Φ Z q * dxFn v q) p) ^ 2)
          (cylMeasure (N : ℝ) P) ∧
        ∫ p, (cylProj N (T : Set ℕ) (fun q => cSmOp ϱ k P lamf lam Bhat Φ Z q * dxFn v q) p) ^ 2
            ∂(cylMeasure (N : ℝ) P) ≤
          (C * rem) ^ 2 * ∫ p, v p ^ 2 ∂(cylMeasure (N : ℝ) P) := by
  have hPσ := scaleProfile_isStrip hP hσ
  obtain ⟨C₁, ε₁, d₁, hC₁, hε₁, hd₁, hBd⟩ := cSmOp_dx_projT_L2_bound ϱ hPσ m hm N₀ hN₀
  let Kz : ℝ := σ * (max 1 σ⁻¹) ^ (m + 2)
  let KΦ : ℝ := (max 1 σ⁻¹) ^ (m + 2)
  let Krem : ℝ := max (max (Kz ^ 2) Kz) (max σ⁻¹ KΦ)
  have hKz_pos : 0 < Kz := by dsimp only [Kz]; positivity
  have hKΦ_pos : 0 < KΦ := by dsimp only [KΦ]; positivity
  have hKrem_pos : 0 < Krem := lt_of_lt_of_le (inv_pos.2 hσ) ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨σ * C₁ * Krem, ε₁ / Kz, max (max (4 * (P.hi + 1)) 12) (d₁ / σ), by positivity,
    div_pos hε₁ hKz_pos, le_max_left _ _, ?_⟩
  intro N k lamf lam Bhat μ Φ Z Z₁ Z₂ a b δ₁ δ₂ bΦ T cs ss
    hN hN₀_le hk hlamf hlam hμ0 hμ_lt hT hZ_eq hZ₁ hZ₁_cm hZ₂_per hZ₂_cm hΦ_per hΦ_cm
    hδ₁ hδ₂ hbΦ hδ_sum hcd
  have hkσ : KindOK d₁ (scaleKind σ k) := scaleKind_ok hσ (by
    cases k with | none => trivial | some d => exact (le_max_right _ _).trans hk)
  have hlamfσ : 1 / 2 ≤ lamf / σ ∧ lamf / σ ≤ 2 :=
    ⟨by rw [le_div_iff₀ hσ]; linarith [hlamf.1], by rw [div_le_iff₀ hσ]; linarith [hlamf.2]⟩
  have hlamσ : 1 / 2 ≤ lam / σ ∧ lam / σ ≤ 2 :=
    ⟨by rw [le_div_iff₀ hσ]; linarith [hlam.1], by rw [div_le_iff₀ hσ]; linarith [hlam.2]⟩
  have hZ₁_cmσ : CmLe (scaleProfile P σ) (m + 2) (scaleY_Z σ Z₁) (Kz * δ₁) := by
    refine cmLe_mono (cmLe_const_mul hPσ σ (cmLe_scaleY hP hσ hδ₁ hZ₁_cm)) (le_of_eq ?_)
    dsimp only [Kz]; rw [abs_of_pos hσ]; ring
  have hZ₂_cmσ : CmLe (scaleProfile P σ) (m + 2) (scaleY_Z σ Z₂) (Kz * δ₂) := by
    refine cmLe_mono (cmLe_const_mul hPσ σ (cmLe_scaleY hP hσ hδ₂ hZ₂_cm)) (le_of_eq ?_)
    dsimp only [Kz]; rw [abs_of_pos hσ]; ring
  have hsumσ : Kz * δ₁ + Kz * δ₂ ≤ ε₁ := by
    have h1 : Kz * (δ₁ + δ₂) ≤ Kz * (ε₁ / Kz) := mul_le_mul_of_nonneg_left hδ_sum hKz_pos.le
    rw [mul_div_cancel₀ _ hKz_pos.ne'] at h1; linarith
  have hcdσ : ∀ n ∈ T, ContDiffOn ℝ (1 : ℕ) (fun y => cs n (y / σ)) (scaleProfile P σ).E ∧
      ContDiffOn ℝ (1 : ℕ) (fun y => ss n (y / σ)) (scaleProfile P σ).E := fun n hn =>
    ⟨(hcd n hn).1.comp (contDiff_id.div_const σ).contDiffOn fun y hy => (mem_scaleProfile_E_iff P hσ y).1 hy,
     (hcd n hn).2.comp (contDiff_id.div_const σ).contDiffOn fun y hy => (mem_scaleProfile_E_iff P hσ y).1 hy⟩
  have haux := rem_scale_aux (Kz := Kz) (KΦ := KΦ) (Krem := Krem) (δ₁ := δ₁) (lamf := lamf) (lam := lam) (Bhat := Bhat)
    hσ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 12) ((le_max_right _ _).trans (le_max_left _ _))) hk hδ₂ hbΦ
    ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨hd_nn, hdσ_nn, hrem_le⟩ := haux
  let rem_orig : ℝ := δ₁ ^ 2 + δ₂ + optInv k + |lam - lamf| + |Bhat| + bΦ
  let rem_sc : ℝ := (Kz * δ₁) ^ 2 + Kz * δ₂ + optInv (scaleKind σ k) + |lam / σ - lamf / σ| + |Bhat / σ| + KΦ * bΦ
  have hremσ_nn : 0 ≤ rem_sc := by
    dsimp only [rem_sc]
    linarith [sq_nonneg (Kz * δ₁), mul_nonneg hKz_pos.le hδ₂, abs_nonneg (lam / σ - lamf / σ),
      abs_nonneg (Bhat / σ), mul_nonneg hKΦ_pos.le hbΦ]
  have hres := hBd (Bhat := Bhat / σ) (Z := scaleY_Z σ Z) (Z₁ := scaleY_Z σ Z₁) (Z₂ := scaleY_Z σ Z₂)
    (a := fun y => σ * a (y / σ)) (b := fun y => σ * b (y / σ)) hN hN₀_le hkσ hlamfσ hlamσ hμ0 hμ_lt hT
    (fun p hp => by dsimp only [scaleY_Z]; rw [hZ_eq (p.1, p.2 / σ) ((mem_scaleProfile_E_iff P hσ p.2).1 hp)]; ring)
    (fun p => by dsimp only [scaleY_Z]; rw [hZ₁ (p.1, p.2 / σ)]; ring)
    hZ₁_cmσ (perX_scaleY_Z hZ₂_per) hZ₂_cmσ (perX_scaleY_Φ hΦ_per) (fieldCmLe_scaleY_Φ hσ hbΦ hΦ_cm)
    (by positivity) (by positivity) (by positivity) hsumσ hcdσ
  dsimp only at hres ⊢
  let v : ℝ × ℝ → ℝ := fun p =>
    ∑ n ∈ T, (cs n p.2 * cos ((n : ℝ) * p.1 / (N : ℝ)) + ss n p.2 * sin ((n : ℝ) * p.1 / (N : ℝ)))
  have hvσ_eq : (fun p : ℝ × ℝ => ∑ n ∈ T, (cs n (p.2 / σ) * cos ((n : ℝ) * p.1 / (N : ℝ)) +
      ss n (p.2 / σ) * sin ((n : ℝ) * p.1 / (N : ℝ)))) = scaleY σ v := rfl
  have hdx_eq : ∀ q : ℝ × ℝ, dxFn (scaleY σ v) q = scaleY σ (dxFn v) q := fun _ => rfl
  have hproj_eq : (fun p => (cylProj N (T : Set ℕ) (fun q =>
        cSmOp ϱ (scaleKind σ k) (scaleProfile P σ) (lamf / σ) (lam / σ) (Bhat / σ)
          (scaleY_Φ σ Φ) (scaleY_Z σ Z) q * dxFn (scaleY σ v) q) p) ^ 2) =
      fun p => σ⁻¹ ^ 2 * scaleY σ (fun q => (cylProj N (T : Set ℕ) (fun r =>
        cSmOp ϱ k P lamf lam Bhat Φ Z r * dxFn v r) q) ^ 2) p := by
    funext p
    have hfun : (fun q => cSmOp ϱ (scaleKind σ k) (scaleProfile P σ) (lamf / σ) (lam / σ) (Bhat / σ)
          (scaleY_Φ σ Φ) (scaleY_Z σ Z) q * dxFn (scaleY σ v) q) =
        fun q => σ⁻¹ * scaleY σ (fun r => cSmOp ϱ k P lamf lam Bhat Φ Z r * dxFn v r) q := by
      funext q
      have h1 := cSmOp_scaleY ϱ hP hσ k lamf lam Bhat Φ Z (q.1, q.2 / σ)
      rw [mul_div_cancel₀ _ hσ.ne'] at h1
      rw [h1, hdx_eq]; dsimp only [scaleY]; ring
    have hcp : cylProj N (T : Set ℕ) (fun q => σ⁻¹ * scaleY σ (fun r => cSmOp ϱ k P lamf lam Bhat Φ Z r * dxFn v r) q) p =
        σ⁻¹ * cylProj N (T : Set ℕ) (fun r => cSmOp ϱ k P lamf lam Bhat Φ Z r * dxFn v r) (p.1, p.2 / σ) := by
      have hcmul : ∀ (g : ℝ × ℝ → ℝ), cylProj N (T : Set ℕ) (fun q => σ⁻¹ * g q) p = σ⁻¹ * cylProj N (T : Set ℕ) g p := fun g => by
        unfold cylProj cylMode0 cylModeC cylModeS
        rw [← tsum_mul_left]
        refine tsum_congr fun n => ?_
        split_ifs <;> simp only [mul_assoc, intervalIntegral.integral_const_mul, mul_add, mul_zero] <;> ring
      rw [hcmul]
      have h2 := cylProj_scaleY N (T : Set ℕ) hσ (fun r => cSmOp ϱ k P lamf lam Bhat Φ Z r * dxFn v r) (p.1, p.2 / σ)
      rw [mul_div_cancel₀ _ hσ.ne'] at h2; rw [h2]
    rw [hfun, hcp, mul_pow]; rfl
  rw [hvσ_eq, hproj_eq] at hres
  have hint_sc : Integrable (scaleY σ (fun q => (cylProj N (T : Set ℕ) (fun r =>
      cSmOp ϱ k P lamf lam Bhat Φ Z r * dxFn v r) q) ^ 2)) (cylMeasure (N : ℝ) (scaleProfile P σ)) := by
    have h1 := hres.1.const_mul (σ ^ 2)
    refine h1.congr (Eventually.of_forall fun p => ?_)
    dsimp only; field_simp [hσ.ne']
  refine ⟨(integrable_cylMeasure_scaleY_iff hσ P _).1 hint_sc, ?_⟩
  have hbd2 : σ⁻¹ ^ 2 * (σ * ∫ p, (cylProj N (T : Set ℕ) (fun r =>
        cSmOp ϱ k P lamf lam Bhat Φ Z r * dxFn v r) p) ^ 2 ∂(cylMeasure (N : ℝ) P)) ≤
      (C₁ * rem_sc) ^ 2 * (σ * ∫ p, v p ^ 2 ∂(cylMeasure (N : ℝ) P)) := by
    have h := hres.2
    have hv_sq : (fun p : ℝ × ℝ => (∑ n ∈ T, (cs n (p.2 / σ) * cos ((n : ℝ) * p.1 / (N : ℝ)) +
        ss n (p.2 / σ) * sin ((n : ℝ) * p.1 / (N : ℝ)))) ^ 2) = scaleY σ (fun p => v p ^ 2) := rfl
    rw [integral_const_mul, integral_cylMeasure_scaleY hσ P, hv_sq, integral_cylMeasure_scaleY hσ P] at h
    exact h
  have hbd3 : σ⁻¹ ^ 2 * ∫ p, (cylProj N (T : Set ℕ) (fun r => cSmOp ϱ k P lamf lam Bhat Φ Z r * dxFn v r) p) ^ 2
        ∂(cylMeasure (N : ℝ) P) ≤
      (C₁ * rem_sc) ^ 2 * ∫ p, v p ^ 2 ∂(cylMeasure (N : ℝ) P) := by
    have hmul := mul_le_mul_of_nonneg_left hbd2 (inv_pos.2 hσ).le
    have hl : σ⁻¹ * (σ⁻¹ ^ 2 * (σ * ∫ p, (cylProj N (T : Set ℕ) (fun r =>
        cSmOp ϱ k P lamf lam Bhat Φ Z r * dxFn v r) p) ^ 2 ∂(cylMeasure (N : ℝ) P))) =
        σ⁻¹ ^ 2 * ∫ p, (cylProj N (T : Set ℕ) (fun r =>
          cSmOp ϱ k P lamf lam Bhat Φ Z r * dxFn v r) p) ^ 2 ∂(cylMeasure (N : ℝ) P) := by field_simp [hσ.ne']
    have hr : σ⁻¹ * ((C₁ * rem_sc) ^ 2 * (σ * ∫ p, v p ^ 2 ∂(cylMeasure (N : ℝ) P))) =
        (C₁ * rem_sc) ^ 2 * ∫ p, v p ^ 2 ∂(cylMeasure (N : ℝ) P) := by field_simp [hσ.ne']
    linarith
  have hbd4 := mul_le_mul_of_nonneg_left hbd3 (sq_nonneg σ)
  have hl4 : σ ^ 2 * (σ⁻¹ ^ 2 * ∫ p, (cylProj N (T : Set ℕ) (fun r =>
      cSmOp ϱ k P lamf lam Bhat Φ Z r * dxFn v r) p) ^ 2 ∂(cylMeasure (N : ℝ) P)) =
      ∫ p, (cylProj N (T : Set ℕ) (fun r =>
        cSmOp ϱ k P lamf lam Bhat Φ Z r * dxFn v r) p) ^ 2 ∂(cylMeasure (N : ℝ) P) := by field_simp [hσ.ne']
  rw [hl4] at hbd4
  change ∫ p, (cylProj N (T : Set ℕ) (fun r => cSmOp ϱ k P lamf lam Bhat Φ Z r * dxFn v r) p) ^ 2
      ∂(cylMeasure (N : ℝ) P) ≤ (σ * C₁ * Krem * rem_orig) ^ 2 * ∫ p, v p ^ 2 ∂(cylMeasure (N : ℝ) P)
  refine hbd4.trans ?_
  have hint_nn : 0 ≤ ∫ p, v p ^ 2 ∂(cylMeasure (N : ℝ) P) := integral_nonneg fun _ => sq_nonneg _
  have hcoef : σ ^ 2 * (C₁ * rem_sc) ^ 2 ≤ (σ * C₁ * Krem * rem_orig) ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have h1 : rem_sc ≤ Krem * rem_orig := hrem_le
    nlinarith [mul_pos hσ hC₁]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcoef hint_nn

/-- Master band-`𝒯` `L²` shift bound for `RvOp v` for ANY `σ > 0` and `lamf, lam ∈ [σ/2, 2σ]`. -/
theorem RvOp_projT_L2_bound_anyLam (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {σ : ℝ} (hσ : 0 < σ) (m : ℕ) (hm : 7 ≤ m) (N₀ : ℝ) (hN₀ : 0 < N₀) :
    ∃ C ε d₀ : ℝ, 0 < C ∧ 0 < ε ∧ max (4 * (P.hi + 1)) 12 ≤ d₀ ∧
      ∀ {N : ℕ} {k : Option ℝ} {lamf lam Bhat μ : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ}
        {Z Z₁ Z₂ : ℝ × ℝ → ℝ} {a b : ℝ → ℝ} {δ₁ δ₂ bΦ : ℝ} {T : Finset ℕ} {cs ss : ℕ → ℝ → ℝ},
        1 ≤ N → N₀ ≤ (N : ℝ) → KindOK d₀ k →
        (σ / 2 ≤ lamf ∧ lamf ≤ 2 * σ) → (σ / 2 ≤ lam ∧ lam ≤ 2 * σ) →
        0 < μ → μ < 1 / 4 →
        (∀ n ∈ T, Terminal.inBandT μ ((n : ℝ) / (N : ℝ))) →
        (∀ p : ℝ × ℝ, p.2 ∈ P.E → Z p = Z₁ p + Z₂ p) →
        (∀ p : ℝ × ℝ, Z₁ p = a p.2 * cos p.1 + b p.2 * sin p.1) →
        CmLe P (m + 2) Z₁ δ₁ → PerX (N : ℝ) Z₂ → CmLe P (m + 2) Z₂ δ₂ →
        PerX (N : ℝ) Φ → FieldCmLe (m + 2) Φ bΦ →
        0 ≤ δ₁ → 0 ≤ δ₂ → 0 ≤ bΦ → δ₁ + δ₂ ≤ ε →
        (∀ n ∈ T, ContDiffOn ℝ (1 : ℕ) (cs n) P.E ∧ ContDiffOn ℝ (1 : ℕ) (ss n) P.E) →
        let dInv : ℝ := match k with | some d => d⁻¹ | none => 0
        let rem : ℝ := δ₁ ^ 2 + δ₂ + dInv + |lam - lamf| + |Bhat| + bΦ
        let v : ℝ × ℝ → ℝ := fun p =>
          ∑ n ∈ T, (cs n p.2 * cos ((n : ℝ) * p.1 / (N : ℝ)) + ss n p.2 * sin ((n : ℝ) * p.1 / (N : ℝ)))
        Integrable (fun p => (cylProj N (T : Set ℕ) (RvOp ϱ k P lamf lam Bhat Φ Z v) p) ^ 2)
          (cylMeasure (N : ℝ) P) ∧
        ∫ p, (cylProj N (T : Set ℕ) (RvOp ϱ k P lamf lam Bhat Φ Z v) p) ^ 2
            ∂(cylMeasure (N : ℝ) P) ≤
          (C * rem) ^ 2 * ∫ p, v p ^ 2 ∂(cylMeasure (N : ℝ) P) := by
  have hPσ := scaleProfile_isStrip hP hσ
  obtain ⟨C₁, ε₁, d₁, hC₁, hε₁, hd₁, hBd⟩ := RvOp_projT_L2_bound ϱ hPσ m hm N₀ hN₀
  obtain ⟨ε_t, hε_t, hTend⟩ := dxT_tendsto_anyLam ϱ hP hσ
  let Kz : ℝ := σ * (max 1 σ⁻¹) ^ (m + 2)
  let KΦ : ℝ := (max 1 σ⁻¹) ^ (m + 2)
  let Krem : ℝ := max (max (Kz ^ 2) Kz) (max σ⁻¹ KΦ)
  have hKz_pos : 0 < Kz := by dsimp only [Kz]; positivity
  have hKΦ_pos : 0 < KΦ := by dsimp only [KΦ]; positivity
  have hKrem_pos : 0 < Krem := lt_of_lt_of_le (inv_pos.2 hσ) ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨σ * C₁ * Krem, min (ε₁ / Kz) ε_t, max (max (4 * (P.hi + 1)) 12) (d₁ / σ), by positivity,
    lt_min (div_pos hε₁ hKz_pos) hε_t, le_max_left _ _, ?_⟩
  intro N k lamf lam Bhat μ Φ Z Z₁ Z₂ a b δ₁ δ₂ bΦ T cs ss
    hN hN₀_le hk hlamf hlam hμ0 hμ_lt hT hZ_eq hZ₁ hZ₁_cm hZ₂_per hZ₂_cm hΦ_per hΦ_cm
    hδ₁ hδ₂ hbΦ hδ_sum hcd
  have hkσ : KindOK d₁ (scaleKind σ k) := scaleKind_ok hσ (by
    cases k with | none => trivial | some d => exact (le_max_right _ _).trans hk)
  have hlamf_pos : 0 < lamf := by linarith [hlamf.1]
  have hlam_pos : 0 < lam := by linarith [hlam.1]
  have hlamfσ : 1 / 2 ≤ lamf / σ ∧ lamf / σ ≤ 2 :=
    ⟨by rw [le_div_iff₀ hσ]; linarith [hlamf.1], by rw [div_le_iff₀ hσ]; linarith [hlamf.2]⟩
  have hlamσ : 1 / 2 ≤ lam / σ ∧ lam / σ ≤ 2 :=
    ⟨by rw [le_div_iff₀ hσ]; linarith [hlam.1], by rw [div_le_iff₀ hσ]; linarith [hlam.2]⟩
  have hZ₁_cmσ : CmLe (scaleProfile P σ) (m + 2) (scaleY_Z σ Z₁) (Kz * δ₁) := by
    refine cmLe_mono (cmLe_const_mul hPσ σ (cmLe_scaleY hP hσ hδ₁ hZ₁_cm)) (le_of_eq ?_)
    dsimp only [Kz]; rw [abs_of_pos hσ]; ring
  have hZ₂_cmσ : CmLe (scaleProfile P σ) (m + 2) (scaleY_Z σ Z₂) (Kz * δ₂) := by
    refine cmLe_mono (cmLe_const_mul hPσ σ (cmLe_scaleY hP hσ hδ₂ hZ₂_cm)) (le_of_eq ?_)
    dsimp only [Kz]; rw [abs_of_pos hσ]; ring
  have hsumσ : Kz * δ₁ + Kz * δ₂ ≤ ε₁ := by
    have h1 : Kz * (δ₁ + δ₂) ≤ Kz * (ε₁ / Kz) := mul_le_mul_of_nonneg_left (hδ_sum.trans (min_le_left _ _)) hKz_pos.le
    rw [mul_div_cancel₀ _ hKz_pos.ne'] at h1; linarith
  have hcdσ : ∀ n ∈ T, ContDiffOn ℝ (1 : ℕ) (fun y => cs n (y / σ)) (scaleProfile P σ).E ∧
      ContDiffOn ℝ (1 : ℕ) (fun y => ss n (y / σ)) (scaleProfile P σ).E := fun n hn =>
    ⟨(hcd n hn).1.comp (contDiff_id.div_const σ).contDiffOn fun y hy => (mem_scaleProfile_E_iff P hσ y).1 hy,
     (hcd n hn).2.comp (contDiff_id.div_const σ).contDiffOn fun y hy => (mem_scaleProfile_E_iff P hσ y).1 hy⟩
  have haux := rem_scale_aux (Kz := Kz) (KΦ := KΦ) (Krem := Krem) (δ₁ := δ₁) (lamf := lamf) (lam := lam) (Bhat := Bhat)
    hσ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 12) ((le_max_right _ _).trans (le_max_left _ _))) hk hδ₂ hbΦ
    ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨hd_nn, hdσ_nn, hrem_le⟩ := haux
  let rem_orig : ℝ := δ₁ ^ 2 + δ₂ + optInv k + |lam - lamf| + |Bhat| + bΦ
  let rem_sc : ℝ := (Kz * δ₁) ^ 2 + Kz * δ₂ + optInv (scaleKind σ k) + |lam / σ - lamf / σ| + |Bhat / σ| + KΦ * bΦ
  have hremσ_nn : 0 ≤ rem_sc := by
    dsimp only [rem_sc]
    linarith [sq_nonneg (Kz * δ₁), mul_nonneg hKz_pos.le hδ₂, abs_nonneg (lam / σ - lamf / σ),
      abs_nonneg (Bhat / σ), mul_nonneg hKΦ_pos.le hbΦ]
  have hres := hBd (Bhat := Bhat / σ) (Z := scaleY_Z σ Z) (Z₁ := scaleY_Z σ Z₁) (Z₂ := scaleY_Z σ Z₂)
    (a := fun y => σ * a (y / σ)) (b := fun y => σ * b (y / σ)) hN hN₀_le hkσ hlamfσ hlamσ hμ0 hμ_lt hT
    (fun p hp => by dsimp only [scaleY_Z]; rw [hZ_eq (p.1, p.2 / σ) ((mem_scaleProfile_E_iff P hσ p.2).1 hp)]; ring)
    (fun p => by dsimp only [scaleY_Z]; rw [hZ₁ (p.1, p.2 / σ)]; ring)
    hZ₁_cmσ (perX_scaleY_Z hZ₂_per) hZ₂_cmσ (perX_scaleY_Φ hΦ_per) (fieldCmLe_scaleY_Φ hσ hbΦ hΦ_cm)
    (by positivity) (by positivity) (by positivity) hsumσ hcdσ
  dsimp only at hres ⊢
  let v : ℝ × ℝ → ℝ := fun p =>
    ∑ n ∈ T, (cs n p.2 * cos ((n : ℝ) * p.1 / (N : ℝ)) + ss n p.2 * sin ((n : ℝ) * p.1 / (N : ℝ)))
  have hvσ_eq : (fun p : ℝ × ℝ => ∑ n ∈ T, (cs n (p.2 / σ) * cos ((n : ℝ) * p.1 / (N : ℝ)) +
      ss n (p.2 / σ) * sin ((n : ℝ) * p.1 / (N : ℝ)))) = scaleY σ v := rfl
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hφv_per : PerX (N : ℝ) (fun r => P.φ r.2 * v r) := fun p => by
    dsimp only [v]
    refine congrArg (P.φ p.2 * ·) (Finset.sum_congr rfl fun n _ => ?_)
    have harg : (n : ℝ) * (p.1 + 2 * π * (N : ℝ)) / (N : ℝ) = (n : ℝ) * p.1 / (N : ℝ) + (n : ℕ) * (2 * π) := by
      field_simp [hN_ne]
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have hφv_cd : ContDiffOn ℝ (1 : ℕ) (fun r => P.φ r.2 * v r) (univ ×ˢ P.E) := by
    refine ((hP.φ_smooth.of_le (by simp)).comp contDiff_snd).contDiffOn.mul ?_
    refine ContDiffOn.sum fun n hn => ?_
    refine (((hcd n hn).1.comp contDiff_snd.contDiffOn (fun (p : ℝ × ℝ) (hp : p ∈ (univ : Set ℝ) ×ˢ P.E) => hp.2)).mul
      (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_fst).div_const _)).contDiffOn).add
      (((hcd n hn).2.comp contDiff_snd.contDiffOn (fun (p : ℝ × ℝ) (hp : p ∈ (univ : Set ℝ) ×ˢ P.E) => hp.2)).mul
      (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_fst).div_const _)).contDiffOn)
  have hZs_cm2 : CmLe P 2 (fun p => Z₁ p + Z₂ p) (δ₁ + δ₂) := by
    have h1 := cmLe_add hP hZ₁_cm hZ₂_cm
    exact ⟨h1.1.of_le (Nat.cast_le.2 (by omega)), fun i hi p hp => h1.2 i (by omega) p hp⟩
  have hZ0_cm2 : CmLe P 2 (fun _ : ℝ × ℝ => (0 : ℝ)) 0 := cmLe_zero_fn P 2
  have hRv_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      RvOp ϱ (scaleKind σ k) (scaleProfile P σ) (lamf / σ) (lam / σ) (Bhat / σ)
        (scaleY_Φ σ Φ) (scaleY_Z σ Z) (scaleY σ v) (q.1, σ * q.2) =
        σ⁻¹ * RvOp ϱ k P lamf lam Bhat Φ Z v q := fun q hq =>
    RvOp_scaleY ϱ hσ k P hlamf_pos hlam_pos Bhat Φ Z v q
      (fun _ => hTend hN hlam hZ_eq (perX_harm_add hZ₁ hZ₂_per) (add_nonneg hδ₁ hδ₂)
        (hδ_sum.trans (min_le_right _ _)) hZs_cm2 hφv_per hφv_cd q hq)
      (hTend hN hlamf (fun _ _ => rfl) (fun _ => rfl) le_rfl hε_t.le hZ0_cm2 hφv_per hφv_cd q hq)
  have hproj_ae : (fun p => (cylProj N (T : Set ℕ) (RvOp ϱ (scaleKind σ k) (scaleProfile P σ)
        (lamf / σ) (lam / σ) (Bhat / σ) (scaleY_Φ σ Φ) (scaleY_Z σ Z) (scaleY σ v)) p) ^ 2) =ᵐ[cylMeasure (N : ℝ) (scaleProfile P σ)]
      fun p => σ⁻¹ ^ 2 * scaleY σ (fun q => (cylProj N (T : Set ℕ) (RvOp ϱ k P lamf lam Bhat Φ Z v) q) ^ 2) p := by
    filter_upwards [ae_mem_E_cylMeasure (N : ℝ) hPσ] with p hp
    have hpE : p.2 / σ ∈ P.E := (mem_scaleProfile_E_iff P hσ p.2).1 hp
    have hcp : cylProj N (T : Set ℕ) (RvOp ϱ (scaleKind σ k) (scaleProfile P σ)
          (lamf / σ) (lam / σ) (Bhat / σ) (scaleY_Φ σ Φ) (scaleY_Z σ Z) (scaleY σ v)) p =
        σ⁻¹ * cylProj N (T : Set ℕ) (RvOp ϱ k P lamf lam Bhat Φ Z v) (p.1, p.2 / σ) := by
      have hslice : ∀ x : ℝ, RvOp ϱ (scaleKind σ k) (scaleProfile P σ) (lamf / σ) (lam / σ) (Bhat / σ)
            (scaleY_Φ σ Φ) (scaleY_Z σ Z) (scaleY σ v) (x, p.2) =
          σ⁻¹ * RvOp ϱ k P lamf lam Bhat Φ Z v (x, p.2 / σ) := fun x => by
        have h1 := hRv_eq (x, p.2 / σ) hpE
        rwa [mul_div_cancel₀ _ hσ.ne'] at h1
      unfold cylProj cylMode0 cylModeC cylModeS
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      simp_rw [hslice]
      split_ifs <;> simp only [mul_assoc, intervalIntegral.integral_const_mul, mul_add, mul_zero] <;> ring
    rw [hcp, mul_pow]; rfl
  rw [hvσ_eq] at hres
  have hint_sc : Integrable (scaleY σ (fun q => (cylProj N (T : Set ℕ) (RvOp ϱ k P lamf lam Bhat Φ Z v) q) ^ 2))
      (cylMeasure (N : ℝ) (scaleProfile P σ)) := by
    have h1 := (hres.1.congr hproj_ae).const_mul (σ ^ 2)
    refine h1.congr (Eventually.of_forall fun p => ?_)
    dsimp only; field_simp [hσ.ne']
  refine ⟨(integrable_cylMeasure_scaleY_iff hσ P _).1 hint_sc, ?_⟩
  have hbd2 : σ⁻¹ ^ 2 * (σ * ∫ p, (cylProj N (T : Set ℕ) (RvOp ϱ k P lamf lam Bhat Φ Z v) p) ^ 2
        ∂(cylMeasure (N : ℝ) P)) ≤
      (C₁ * rem_sc) ^ 2 * (σ * ∫ p, v p ^ 2 ∂(cylMeasure (N : ℝ) P)) := by
    have h := hres.2
    have hv_sq : (fun p : ℝ × ℝ => (∑ n ∈ T, (cs n (p.2 / σ) * cos ((n : ℝ) * p.1 / (N : ℝ)) +
        ss n (p.2 / σ) * sin ((n : ℝ) * p.1 / (N : ℝ)))) ^ 2) = scaleY σ (fun p => v p ^ 2) := rfl
    rw [integral_congr_ae hproj_ae, integral_const_mul, integral_cylMeasure_scaleY hσ P, hv_sq,
      integral_cylMeasure_scaleY hσ P] at h
    exact h
  have hbd3 : σ⁻¹ ^ 2 * ∫ p, (cylProj N (T : Set ℕ) (RvOp ϱ k P lamf lam Bhat Φ Z v) p) ^ 2
        ∂(cylMeasure (N : ℝ) P) ≤
      (C₁ * rem_sc) ^ 2 * ∫ p, v p ^ 2 ∂(cylMeasure (N : ℝ) P) := by
    have hmul := mul_le_mul_of_nonneg_left hbd2 (inv_pos.2 hσ).le
    have hl : σ⁻¹ * (σ⁻¹ ^ 2 * (σ * ∫ p, (cylProj N (T : Set ℕ) (RvOp ϱ k P lamf lam Bhat Φ Z v) p) ^ 2
        ∂(cylMeasure (N : ℝ) P))) =
        σ⁻¹ ^ 2 * ∫ p, (cylProj N (T : Set ℕ) (RvOp ϱ k P lamf lam Bhat Φ Z v) p) ^ 2 ∂(cylMeasure (N : ℝ) P) := by
      field_simp [hσ.ne']
    have hr : σ⁻¹ * ((C₁ * rem_sc) ^ 2 * (σ * ∫ p, v p ^ 2 ∂(cylMeasure (N : ℝ) P))) =
        (C₁ * rem_sc) ^ 2 * ∫ p, v p ^ 2 ∂(cylMeasure (N : ℝ) P) := by field_simp [hσ.ne']
    linarith
  have hbd4 := mul_le_mul_of_nonneg_left hbd3 (sq_nonneg σ)
  have hl4 : σ ^ 2 * (σ⁻¹ ^ 2 * ∫ p, (cylProj N (T : Set ℕ) (RvOp ϱ k P lamf lam Bhat Φ Z v) p) ^ 2
      ∂(cylMeasure (N : ℝ) P)) =
      ∫ p, (cylProj N (T : Set ℕ) (RvOp ϱ k P lamf lam Bhat Φ Z v) p) ^ 2 ∂(cylMeasure (N : ℝ) P) := by
    field_simp [hσ.ne']
  rw [hl4] at hbd4
  change ∫ p, (cylProj N (T : Set ℕ) (RvOp ϱ k P lamf lam Bhat Φ Z v) p) ^ 2 ∂(cylMeasure (N : ℝ) P) ≤
    (σ * C₁ * Krem * rem_orig) ^ 2 * ∫ p, v p ^ 2 ∂(cylMeasure (N : ℝ) P)
  refine hbd4.trans ?_
  have hint_nn : 0 ≤ ∫ p, v p ^ 2 ∂(cylMeasure (N : ℝ) P) := integral_nonneg fun _ => sq_nonneg _
  have hcoef : σ ^ 2 * (C₁ * rem_sc) ^ 2 ≤ (σ * C₁ * Krem * rem_orig) ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have h1 : rem_sc ≤ Krem * rem_orig := hrem_le
    nlinarith [mul_pos hσ hC₁]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcoef hint_nn

/-- Master horizontal `H^i_x L²_y` bound for `RvOp v` for ANY `σ > 0` and `lamf, lam ∈ [σ/2, 2σ]`. -/
theorem RvOp_hmLe_horiz_bound_anyLam (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {σ : ℝ} (hσ : 0 < σ) (m : ℕ) (hm : 7 ≤ m) (N₀ : ℝ) (hN₀ : 0 < N₀) :
    ∃ C ε d₀ : ℝ, 0 < C ∧ 0 < ε ∧ max (4 * (P.hi + 1)) 12 ≤ d₀ ∧
      ∀ {N : ℕ} {k : Option ℝ} {lamf lam Bhat : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ}
        {Z Z₁ Z₂ v : ℝ × ℝ → ℝ} {a b : ℝ → ℝ} {δ₁ δ₂ bΦ A : ℝ} {i : ℕ},
        1 ≤ N → N₀ ≤ (N : ℝ) → KindOK d₀ k →
        (σ / 2 ≤ lamf ∧ lamf ≤ 2 * σ) → (σ / 2 ≤ lam ∧ lam ≤ 2 * σ) →
        (∀ p : ℝ × ℝ, p.2 ∈ P.E → Z p = Z₁ p + Z₂ p) →
        (∀ p : ℝ × ℝ, Z₁ p = a p.2 * cos p.1 + b p.2 * sin p.1) →
        CmLe P (m + 2) Z₁ δ₁ → PerX (N : ℝ) Z₂ → CmLe P (m + 2) Z₂ δ₂ →
        PerX (N : ℝ) Φ → FieldCmLe (m + 2) Φ bΦ →
        0 ≤ δ₁ → 0 ≤ δ₂ → 0 ≤ bΦ → δ₁ + δ₂ ≤ ε →
        PerX (N : ℝ) v → ContDiffOn ℝ (1 : ℕ) v ((univ : Set ℝ) ×ˢ P.E) →
        0 ≤ A → i ≤ m → HmLeJ (N : ℝ) P i 0 v A →
        let dInv : ℝ := match k with | some d => d⁻¹ | none => 0
        let rem : ℝ := δ₁ ^ 2 + δ₂ + dInv + |lam - lamf| + |Bhat| + bΦ
        HmLeJ (N : ℝ) P i 0 (RvOp ϱ k P lamf lam Bhat Φ Z v) (C * (δ₁ + rem) * A) := by
  have hPσ := scaleProfile_isStrip hP hσ
  obtain ⟨C₁, ε₁, d₁, hC₁, hε₁, hd₁, hBd⟩ := RvOp_hmLe_horiz_bound ϱ hPσ m hm N₀ hN₀
  obtain ⟨ε_t, hε_t, hTend⟩ := dxT_tendsto_anyLam ϱ hP hσ
  let Kz : ℝ := σ * (max 1 σ⁻¹) ^ (m + 2)
  let KΦ : ℝ := (max 1 σ⁻¹) ^ (m + 2)
  let Krem : ℝ := max (max (Kz ^ 2) Kz) (max σ⁻¹ KΦ)
  have hKz_pos : 0 < Kz := by dsimp only [Kz]; positivity
  have hKΦ_pos : 0 < KΦ := by dsimp only [KΦ]; positivity
  have hKrem_pos : 0 < Krem := lt_of_lt_of_le (inv_pos.2 hσ) ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨σ * C₁ * (Kz + Krem), min (ε₁ / Kz) ε_t, max (max (4 * (P.hi + 1)) 12) (d₁ / σ), by positivity,
    lt_min (div_pos hε₁ hKz_pos) hε_t, le_max_left _ _, ?_⟩
  intro N k lamf lam Bhat Φ Z Z₁ Z₂ v a b δ₁ δ₂ bΦ A i
    hN hN₀_le hk hlamf hlam hZ_eq hZ₁ hZ₁_cm hZ₂_per hZ₂_cm hΦ_per hΦ_cm
    hδ₁ hδ₂ hbΦ hδ_sum hv_per hv_cd hA hi hv_hm
  have hkσ : KindOK d₁ (scaleKind σ k) := scaleKind_ok hσ (by
    cases k with | none => trivial | some d => exact (le_max_right _ _).trans hk)
  have hlamf_pos : 0 < lamf := by linarith [hlamf.1]
  have hlam_pos : 0 < lam := by linarith [hlam.1]
  have hlamfσ : 1 / 2 ≤ lamf / σ ∧ lamf / σ ≤ 2 :=
    ⟨by rw [le_div_iff₀ hσ]; linarith [hlamf.1], by rw [div_le_iff₀ hσ]; linarith [hlamf.2]⟩
  have hlamσ : 1 / 2 ≤ lam / σ ∧ lam / σ ≤ 2 :=
    ⟨by rw [le_div_iff₀ hσ]; linarith [hlam.1], by rw [div_le_iff₀ hσ]; linarith [hlam.2]⟩
  have hZ₁_cmσ : CmLe (scaleProfile P σ) (m + 2) (scaleY_Z σ Z₁) (Kz * δ₁) := by
    refine cmLe_mono (cmLe_const_mul hPσ σ (cmLe_scaleY hP hσ hδ₁ hZ₁_cm)) (le_of_eq ?_)
    dsimp only [Kz]; rw [abs_of_pos hσ]; ring
  have hZ₂_cmσ : CmLe (scaleProfile P σ) (m + 2) (scaleY_Z σ Z₂) (Kz * δ₂) := by
    refine cmLe_mono (cmLe_const_mul hPσ σ (cmLe_scaleY hP hσ hδ₂ hZ₂_cm)) (le_of_eq ?_)
    dsimp only [Kz]; rw [abs_of_pos hσ]; ring
  have hsumσ : Kz * δ₁ + Kz * δ₂ ≤ ε₁ := by
    have h1 : Kz * (δ₁ + δ₂) ≤ Kz * (ε₁ / Kz) := mul_le_mul_of_nonneg_left (hδ_sum.trans (min_le_left _ _)) hKz_pos.le
    rw [mul_div_cancel₀ _ hKz_pos.ne'] at h1; linarith
  have hv_cdσ : ContDiffOn ℝ (1 : ℕ) (scaleY σ v) ((univ : Set ℝ) ×ˢ (scaleProfile P σ).E) :=
    hv_cd.comp (contDiff_fst.prodMk (contDiff_snd.div_const σ)).contDiffOn
      fun p hp => ⟨trivial, (mem_scaleProfile_E_iff P hσ p.2).1 hp.2⟩
  have hv_hmσ : HmLeJ (N : ℝ) (scaleProfile P σ) i 0 (scaleY σ v) (√σ * A) := by
    simpa [pow_zero, mul_one] using hmLeJ_scaleY hσ P hA hv_hm
  have haux := rem_scale_aux (Kz := Kz) (KΦ := KΦ) (Krem := Krem) (δ₁ := δ₁) (lamf := lamf) (lam := lam) (Bhat := Bhat)
    hσ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 12) ((le_max_right _ _).trans (le_max_left _ _))) hk hδ₂ hbΦ
    ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨hd_nn, hdσ_nn, hrem_le⟩ := haux
  let rem_orig : ℝ := δ₁ ^ 2 + δ₂ + optInv k + |lam - lamf| + |Bhat| + bΦ
  let rem_sc : ℝ := (Kz * δ₁) ^ 2 + Kz * δ₂ + optInv (scaleKind σ k) + |lam / σ - lamf / σ| + |Bhat / σ| + KΦ * bΦ
  have hremσ_nn : 0 ≤ rem_sc := by
    dsimp only [rem_sc]
    linarith [sq_nonneg (Kz * δ₁), mul_nonneg hKz_pos.le hδ₂, abs_nonneg (lam / σ - lamf / σ),
      abs_nonneg (Bhat / σ), mul_nonneg hKΦ_pos.le hbΦ]
  have hrem_nn : 0 ≤ rem_orig := by
    dsimp only [rem_orig]; linarith [sq_nonneg δ₁, abs_nonneg (lam - lamf), abs_nonneg Bhat]
  have hres := hBd (Bhat := Bhat / σ) (Z := scaleY_Z σ Z) (Z₁ := scaleY_Z σ Z₁) (Z₂ := scaleY_Z σ Z₂)
    (a := fun y => σ * a (y / σ)) (b := fun y => σ * b (y / σ)) hN hN₀_le hkσ hlamfσ hlamσ
    (fun p hp => by dsimp only [scaleY_Z]; rw [hZ_eq (p.1, p.2 / σ) ((mem_scaleProfile_E_iff P hσ p.2).1 hp)]; ring)
    (fun p => by dsimp only [scaleY_Z]; rw [hZ₁ (p.1, p.2 / σ)]; ring)
    hZ₁_cmσ (perX_scaleY_Z hZ₂_per) hZ₂_cmσ (perX_scaleY_Φ hΦ_per) (fieldCmLe_scaleY_Φ hσ hbΦ hΦ_cm)
    (by positivity) (by positivity) (by positivity) hsumσ (perX_scaleY hv_per) hv_cdσ (by positivity) hi hv_hmσ
  have hres' : HmLeJ (N : ℝ) (scaleProfile P σ) i 0
      (RvOp ϱ (scaleKind σ k) (scaleProfile P σ) (lamf / σ) (lam / σ) (Bhat / σ)
        (scaleY_Φ σ Φ) (scaleY_Z σ Z) (scaleY σ v)) (C₁ * (Kz * δ₁ + rem_sc) * (√σ * A)) := hres
  have hback := hmLeJ_of_scaleY hσ P (by positivity) hres'
  have hφv_per : PerX (N : ℝ) (fun r => P.φ r.2 * v r) := fun p => by dsimp only; rw [hv_per p]
  have hφv_cd : ContDiffOn ℝ (1 : ℕ) (fun r => P.φ r.2 * v r) (univ ×ˢ P.E) :=
    ((hP.φ_smooth.of_le (by simp)).comp contDiff_snd).contDiffOn.mul hv_cd
  have hZs_cm2 : CmLe P 2 (fun p => Z₁ p + Z₂ p) (δ₁ + δ₂) := by
    have h1 := cmLe_add hP hZ₁_cm hZ₂_cm
    exact ⟨h1.1.of_le (Nat.cast_le.2 (by omega)), fun i hi p hp => h1.2 i (by omega) p hp⟩
  have hZ0_cm2 : CmLe P 2 (fun _ : ℝ × ℝ => (0 : ℝ)) 0 := cmLe_zero_fn P 2
  have hback2 : HmLeJ (N : ℝ) P i 0 (fun q => σ⁻¹ * RvOp ϱ k P lamf lam Bhat Φ Z v q)
      ((√σ)⁻¹ * (max 1 σ) ^ 0 * (C₁ * (Kz * δ₁ + rem_sc) * (√σ * A))) :=
    hmLeJ_congr_E hP (fun q hq => RvOp_scaleY ϱ hσ k P hlamf_pos hlam_pos Bhat Φ Z v q
      (fun _ => hTend hN hlam hZ_eq (perX_harm_add hZ₁ hZ₂_per) (add_nonneg hδ₁ hδ₂)
        (hδ_sum.trans (min_le_right _ _)) hZs_cm2 hφv_per hφv_cd q hq)
      (hTend hN hlamf (fun _ _ => rfl) (fun _ => rfl) le_rfl hε_t.le hZ0_cm2 hφv_per hφv_cd q hq)) hback
  have hfin := hmLeJ_smul_inv hσ P hback2
  change HmLeJ (N : ℝ) P i 0 (RvOp ϱ k P lamf lam Bhat Φ Z v) (σ * C₁ * (Kz + Krem) * (δ₁ + rem_orig) * A)
  refine ⟨hfin.1, hfin.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hB_le : σ * ((√σ)⁻¹ * (max 1 σ) ^ 0 * (C₁ * (Kz * δ₁ + rem_sc) * (√σ * A))) ≤
      σ * C₁ * (Kz + Krem) * (δ₁ + rem_orig) * A := by
    rw [pow_zero, mul_one]
    have hsqrt : (√σ)⁻¹ * √σ = 1 := inv_mul_cancel₀ (Real.sqrt_pos.2 hσ).ne'
    have hre : σ * ((√σ)⁻¹ * (C₁ * (Kz * δ₁ + rem_sc) * (√σ * A))) = σ * C₁ * (Kz * δ₁ + rem_sc) * A := by
      calc _ = ((√σ)⁻¹ * √σ) * (σ * C₁ * (Kz * δ₁ + rem_sc) * A) := by ring
        _ = _ := by rw [hsqrt, one_mul]
    rw [hre]
    have hstep : Kz * δ₁ + rem_sc ≤ (Kz + Krem) * (δ₁ + rem_orig) := by nlinarith
    calc σ * C₁ * (Kz * δ₁ + rem_sc) * A
        ≤ σ * C₁ * ((Kz + Krem) * (δ₁ + rem_orig)) * A :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep (mul_pos hσ hC₁).le) hA
      _ = _ := by ring
  exact pow_le_pow_left₀ (by positivity) hB_le 2

/-- Master full `H^{m, J}` bound for `R0Op f` for ANY `σ > 0` and `lamf, lam ∈ [σ/2, 2σ]`. -/
theorem R0Op_hmLeJ_bound_anyLam (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {σ : ℝ} (hσ : 0 < σ) (m : ℕ) (hm : 7 ≤ m) (N₀ : ℝ) (hN₀ : 0 < N₀) :
    ∃ C ε d₀ : ℝ, 0 < C ∧ 0 < ε ∧ max (4 * (P.hi + 1)) 12 ≤ d₀ ∧
      ∀ {N : ℕ} {k : Option ℝ} {lamf lam Bhat : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ}
        {Z Z₁ Z₂ f : ℝ × ℝ → ℝ} {a b : ℝ → ℝ} {δ₁ δ₂ bΦ A : ℝ} {J : ℕ},
        1 ≤ N → N₀ ≤ (N : ℝ) → KindOK d₀ k →
        (σ / 2 ≤ lamf ∧ lamf ≤ 2 * σ) → (σ / 2 ≤ lam ∧ lam ≤ 2 * σ) →
        (∀ p : ℝ × ℝ, p.2 ∈ P.E → Z p = Z₁ p + Z₂ p) →
        (∀ p : ℝ × ℝ, Z₁ p = a p.2 * cos p.1 + b p.2 * sin p.1) →
        CmLe P (m + 2) Z₁ δ₁ → PerX (N : ℝ) Z₂ → CmLe P (m + 2) Z₂ δ₂ →
        PerX (N : ℝ) Φ → FieldCmLe (m + 2) Φ bΦ →
        0 ≤ δ₁ → 0 ≤ δ₂ → 0 ≤ bΦ → δ₁ + δ₂ ≤ ε →
        PerX (N : ℝ) f → ContDiffOn ℝ ((m - 1 : ℕ) : WithTop ℕ∞) f ((univ : Set ℝ) ×ˢ P.E) →
        0 ≤ A → J ≤ m → HmLeJ (N : ℝ) P m J f A →
        let dInv : ℝ := match k with | some d => d⁻¹ | none => 0
        let rem : ℝ := δ₁ ^ 2 + δ₂ + dInv + |lam - lamf| + |Bhat| + bΦ
        HmLeJ (N : ℝ) P m J (R0Op ϱ k P lamf lam Bhat Φ Z f) (C * (δ₁ + rem) * A) := by
  have hPσ := scaleProfile_isStrip hP hσ
  obtain ⟨C₁, ε₁, d₁, hC₁, hε₁, hd₁, hBd⟩ := R0Op_hmLeJ_bound ϱ hPσ m hm N₀ hN₀
  obtain ⟨ε_t, hε_t, hTend⟩ := dxT_tendsto_anyLam ϱ hP hσ
  let Kz : ℝ := σ * (max 1 σ⁻¹) ^ (m + 2)
  let KΦ : ℝ := (max 1 σ⁻¹) ^ (m + 2)
  let Krem : ℝ := max (max (Kz ^ 2) Kz) (max σ⁻¹ KΦ)
  let Ksob : ℝ := (max 1 σ) ^ m * (max 1 σ⁻¹) ^ m
  have hKz_pos : 0 < Kz := by dsimp only [Kz]; positivity
  have hKΦ_pos : 0 < KΦ := by dsimp only [KΦ]; positivity
  have hKrem_pos : 0 < Krem := lt_of_lt_of_le (inv_pos.2 hσ) ((le_max_left _ _).trans (le_max_right _ _))
  have hKsob_pos : 0 < Ksob := by dsimp only [Ksob]; positivity
  refine ⟨σ * Ksob * C₁ * (Kz + Krem), min (ε₁ / Kz) ε_t, max (max (4 * (P.hi + 1)) 12) (d₁ / σ), by positivity,
    lt_min (div_pos hε₁ hKz_pos) hε_t, le_max_left _ _, ?_⟩
  intro N k lamf lam Bhat Φ Z Z₁ Z₂ f a b δ₁ δ₂ bΦ A J
    hN hN₀_le hk hlamf hlam hZ_eq hZ₁ hZ₁_cm hZ₂_per hZ₂_cm hΦ_per hΦ_cm
    hδ₁ hδ₂ hbΦ hδ_sum hf_per hf_cd hA hJm hf_hm
  have hkσ : KindOK d₁ (scaleKind σ k) := scaleKind_ok hσ (by
    cases k with | none => trivial | some d => exact (le_max_right _ _).trans hk)
  have hlamf_pos : 0 < lamf := by linarith [hlamf.1]
  have hlam_pos : 0 < lam := by linarith [hlam.1]
  have hlamfσ : 1 / 2 ≤ lamf / σ ∧ lamf / σ ≤ 2 :=
    ⟨by rw [le_div_iff₀ hσ]; linarith [hlamf.1], by rw [div_le_iff₀ hσ]; linarith [hlamf.2]⟩
  have hlamσ : 1 / 2 ≤ lam / σ ∧ lam / σ ≤ 2 :=
    ⟨by rw [le_div_iff₀ hσ]; linarith [hlam.1], by rw [div_le_iff₀ hσ]; linarith [hlam.2]⟩
  have hZ₁_cmσ : CmLe (scaleProfile P σ) (m + 2) (scaleY_Z σ Z₁) (Kz * δ₁) := by
    refine cmLe_mono (cmLe_const_mul hPσ σ (cmLe_scaleY hP hσ hδ₁ hZ₁_cm)) (le_of_eq ?_)
    dsimp only [Kz]; rw [abs_of_pos hσ]; ring
  have hZ₂_cmσ : CmLe (scaleProfile P σ) (m + 2) (scaleY_Z σ Z₂) (Kz * δ₂) := by
    refine cmLe_mono (cmLe_const_mul hPσ σ (cmLe_scaleY hP hσ hδ₂ hZ₂_cm)) (le_of_eq ?_)
    dsimp only [Kz]; rw [abs_of_pos hσ]; ring
  have hsumσ : Kz * δ₁ + Kz * δ₂ ≤ ε₁ := by
    have h1 : Kz * (δ₁ + δ₂) ≤ Kz * (ε₁ / Kz) := mul_le_mul_of_nonneg_left (hδ_sum.trans (min_le_left _ _)) hKz_pos.le
    rw [mul_div_cancel₀ _ hKz_pos.ne'] at h1; linarith
  have hf_cdσ : ContDiffOn ℝ ((m - 1 : ℕ) : WithTop ℕ∞) (scaleY σ f) ((univ : Set ℝ) ×ˢ (scaleProfile P σ).E) :=
    hf_cd.comp (contDiff_fst.prodMk (contDiff_snd.div_const σ)).contDiffOn
      fun p hp => ⟨trivial, (mem_scaleProfile_E_iff P hσ p.2).1 hp.2⟩
  have hf_hmσ := hmLeJ_scaleY hσ P hA hf_hm
  have haux := rem_scale_aux (Kz := Kz) (KΦ := KΦ) (Krem := Krem) (δ₁ := δ₁) (lamf := lamf) (lam := lam) (Bhat := Bhat)
    hσ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 12) ((le_max_right _ _).trans (le_max_left _ _))) hk hδ₂ hbΦ
    ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨hd_nn, hdσ_nn, hrem_le⟩ := haux
  let rem_orig : ℝ := δ₁ ^ 2 + δ₂ + optInv k + |lam - lamf| + |Bhat| + bΦ
  let rem_sc : ℝ := (Kz * δ₁) ^ 2 + Kz * δ₂ + optInv (scaleKind σ k) + |lam / σ - lamf / σ| + |Bhat / σ| + KΦ * bΦ
  have hremσ_nn : 0 ≤ rem_sc := by
    dsimp only [rem_sc]
    linarith [sq_nonneg (Kz * δ₁), mul_nonneg hKz_pos.le hδ₂, abs_nonneg (lam / σ - lamf / σ),
      abs_nonneg (Bhat / σ), mul_nonneg hKΦ_pos.le hbΦ]
  have hrem_nn : 0 ≤ rem_orig := by
    dsimp only [rem_orig]; linarith [sq_nonneg δ₁, abs_nonneg (lam - lamf), abs_nonneg Bhat]
  have hres := hBd (Bhat := Bhat / σ) (Z := scaleY_Z σ Z) (Z₁ := scaleY_Z σ Z₁) (Z₂ := scaleY_Z σ Z₂)
    (a := fun y => σ * a (y / σ)) (b := fun y => σ * b (y / σ)) hN hN₀_le hkσ hlamfσ hlamσ
    (fun p hp => by dsimp only [scaleY_Z]; rw [hZ_eq (p.1, p.2 / σ) ((mem_scaleProfile_E_iff P hσ p.2).1 hp)]; ring)
    (fun p => by dsimp only [scaleY_Z]; rw [hZ₁ (p.1, p.2 / σ)]; ring)
    hZ₁_cmσ (perX_scaleY_Z hZ₂_per) hZ₂_cmσ (perX_scaleY_Φ hΦ_per) (fieldCmLe_scaleY_Φ hσ hbΦ hΦ_cm)
    (by positivity) (by positivity) (by positivity) hsumσ (perX_scaleY hf_per) hf_cdσ (by positivity) hJm hf_hmσ
  have hres' : HmLeJ (N : ℝ) (scaleProfile P σ) m J
      (R0Op ϱ (scaleKind σ k) (scaleProfile P σ) (lamf / σ) (lam / σ) (Bhat / σ)
        (scaleY_Φ σ Φ) (scaleY_Z σ Z) (scaleY σ f))
      (C₁ * (Kz * δ₁ + rem_sc) * (√σ * (max 1 σ⁻¹) ^ J * A)) := hres
  have hback := hmLeJ_of_scaleY hσ P (by positivity) hres'
  have hpf_per : PerX (N : ℝ) (fun r => P.p r.2 * f r) := fun p => by dsimp only; rw [hf_per p]
  have hp_sm : ContDiff ℝ ∞ P.p := by
    have heq : P.p = fun t => -deriv P.b t := funext fun t => by rw [hP.b_deriv]; ring
    rw [heq]; exact (contDiff_infty_iff_deriv.1 hP.b_smooth).2.neg
  have hpf_cd : ContDiffOn ℝ (1 : ℕ) (fun r => P.p r.2 * f r) (univ ×ˢ P.E) :=
    ((hp_sm.of_le (by simp)).comp contDiff_snd).contDiffOn.mul (hf_cd.of_le (Nat.cast_le.2 (by omega)))
  have hZs_cm2 : CmLe P 2 (fun p => Z₁ p + Z₂ p) (δ₁ + δ₂) := by
    have h1 := cmLe_add hP hZ₁_cm hZ₂_cm
    exact ⟨h1.1.of_le (Nat.cast_le.2 (by omega)), fun i hi p hp => h1.2 i (by omega) p hp⟩
  have hZ0_cm2 : CmLe P 2 (fun _ : ℝ × ℝ => (0 : ℝ)) 0 := cmLe_zero_fn P 2
  have hback2 : HmLeJ (N : ℝ) P m J (fun q => σ⁻¹ * R0Op ϱ k P lamf lam Bhat Φ Z f q)
      ((√σ)⁻¹ * (max 1 σ) ^ J * (C₁ * (Kz * δ₁ + rem_sc) * (√σ * (max 1 σ⁻¹) ^ J * A))) :=
    hmLeJ_congr_E hP (fun q hq => R0Op_scaleY ϱ hσ k P hlamf_pos hlam_pos Bhat Φ Z f q
      (fun _ => hTend hN hlam hZ_eq (perX_harm_add hZ₁ hZ₂_per) (add_nonneg hδ₁ hδ₂)
        (hδ_sum.trans (min_le_right _ _)) hZs_cm2 hpf_per hpf_cd q hq)
      (hTend hN hlamf (fun _ _ => rfl) (fun _ => rfl) le_rfl hε_t.le hZ0_cm2 hpf_per hpf_cd q hq)) hback
  have hfin := hmLeJ_smul_inv hσ P hback2
  change HmLeJ (N : ℝ) P m J (R0Op ϱ k P lamf lam Bhat Φ Z f)
    (σ * Ksob * C₁ * (Kz + Krem) * (δ₁ + rem_orig) * A)
  refine ⟨hfin.1, hfin.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hB_le : σ * ((√σ)⁻¹ * (max 1 σ) ^ J * (C₁ * (Kz * δ₁ + rem_sc) * (√σ * (max 1 σ⁻¹) ^ J * A))) ≤
      σ * Ksob * C₁ * (Kz + Krem) * (δ₁ + rem_orig) * A := by
    have hsqrt : (√σ)⁻¹ * √σ = 1 := inv_mul_cancel₀ (Real.sqrt_pos.2 hσ).ne'
    have hJ_le : (max 1 σ) ^ J * (max 1 σ⁻¹) ^ J ≤ Ksob :=
      mul_le_mul (pow_le_pow_right₀ (le_max_left _ _) hJm) (pow_le_pow_right₀ (le_max_left _ _) hJm)
        (by positivity) (by positivity)
    have hre : σ * ((√σ)⁻¹ * (max 1 σ) ^ J * (C₁ * (Kz * δ₁ + rem_sc) * (√σ * (max 1 σ⁻¹) ^ J * A))) =
        σ * ((max 1 σ) ^ J * (max 1 σ⁻¹) ^ J) * C₁ * (Kz * δ₁ + rem_sc) * A := by
      calc _ = ((√σ)⁻¹ * √σ) * (σ * ((max 1 σ) ^ J * (max 1 σ⁻¹) ^ J) * C₁ * (Kz * δ₁ + rem_sc) * A) := by ring
        _ = _ := by rw [hsqrt, one_mul]
    rw [hre]
    have hstep : Kz * δ₁ + rem_sc ≤ (Kz + Krem) * (δ₁ + rem_orig) := by nlinarith
    have ha : σ * ((max 1 σ) ^ J * (max 1 σ⁻¹) ^ J) * C₁ ≤ σ * Ksob * C₁ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ_le hσ.le) hC₁.le
    calc σ * ((max 1 σ) ^ J * (max 1 σ⁻¹) ^ J) * C₁ * (Kz * δ₁ + rem_sc) * A
        ≤ σ * Ksob * C₁ * ((Kz + Krem) * (δ₁ + rem_orig)) * A :=
          mul_le_mul_of_nonneg_right (mul_le_mul ha hstep (by positivity) (by positivity)) hA
      _ = _ := by ring
  exact pow_le_pow_left₀ (by positivity) hB_le 2

end SQG.TermClose
